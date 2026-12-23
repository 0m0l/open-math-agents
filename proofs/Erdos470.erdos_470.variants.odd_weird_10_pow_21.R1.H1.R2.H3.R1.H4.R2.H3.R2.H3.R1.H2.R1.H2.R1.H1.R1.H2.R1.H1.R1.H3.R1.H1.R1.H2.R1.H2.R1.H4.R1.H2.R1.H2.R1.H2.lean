import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private lemma z_1_1_1_1_11_55 : safe 61724065 60963840 1 55 48 :=
  scan_sound 61724065 60963840 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(388222951,63),(5,0),(3,0),(919356013,56),(7,0),(3,0),(5,0),(110458373,46),(3,0),(120570241,43),(65,0),(3,0),(670346479,38),(818901593,37),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(667698587,27),(3,0),(261609847,25),(7,0),(3,0),(115,0),(455321423,23),(3,0),(11,0),(5,0),(3,0),(777453073,20)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_151 : safe 61724065 60963840 1 151 6 :=
  scan_sound 61724065 60963840 1 151 [(95,0),(3,0),(5,0),(1635753449,18),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 61724065 60963840 1 := block (n:=54) (join z_1_1_1_1_11_55 z_1_1_1_1_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_55 : safe 61724065 60963840 2 55 48 :=
  scan_sound 61724065 60963840 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(70830858293,0),(7,0),(3,0),(5,0),(82362280997,0),(3,0),(113448863981,0),(9409098677,0),(3,0),(65,0),(15294783005,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(166875096293,0),(3,0),(137668772093,0),(7,0),(3,0),(211465793621,0),(65,0),(3,0),(11,0),(5,0),(3,0),(242466265229,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_151 : safe 61724065 60963840 2 151 6 :=
  scan_sound 61724065 60963840 2 151 [(37762375061,0),(3,0),(5,0),(63902930621,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 61724065 60963840 2 := block (n:=54) (join z_1_1_1_1_12_55 z_1_1_1_1_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_55 : safe 61724065 60963840 3 55 48 :=
  scan_sound 61724065 60963840 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(3445,0),(5,0),(3,0),(3955369182013,0),(7,0),(3,0),(5,0),(10614205775429,0),(3,0),(6025328604649,0),(65,0),(3,0),(13789590020839,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(15455775105179,0),(3,0),(20188721313919,0),(7,0),(3,0),(115,0),(9505318018823,0),(3,0),(11,0),(5,0),(3,0),(32543835483673,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_151 : safe 61724065 60963840 3 151 6 :=
  scan_sound 61724065 60963840 3 151 [(1235,0),(3,0),(5,0),(46672799920289,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 61724065 60963840 3 := block (n:=54) (join z_1_1_1_1_13_55 z_1_1_1_1_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_55 : safe 61724065 60963840 4 55 48 :=
  scan_sound 61724065 60963840 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(471373242361493,0),(5,0),(3,0),(48865169329541,0),(7,0),(3,0),(5,0),(3899770226789,0),(3,0),(58482884338997,0),(1341658131128453,0),(3,0),(348450917696117,0),(1262583518175125,0),(3,0),(1212687225618725,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1229619238770149,0),(3,0),(3456195396681557,0),(7,0),(3,0),(4029072148868549,0),(205,0),(3,0),(11,0),(5,0),(3,0),(663451965973109,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_151 : safe 61724065 60963840 4 151 6 :=
  scan_sound 61724065 60963840 4 151 [(6357743704567877,0),(3,0),(5,0),(576712681138901,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 61724065 60963840 4 := block (n:=54) (join z_1_1_1_1_14_55 z_1_1_1_1_14_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_55 : safe 61724065 60963840 5 55 39 :=
  scan_sound 61724065 60963840 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(62080918958434573,0),(7,0),(3,0),(5,0),(99350698723589765,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(160661108153380553,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65,0),(3,0),(336145986605762887,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 61724065 60963840 5 := block (n:=39) z_1_1_1_1_15_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_55 : safe 61724065 60963840 6 55 6 :=
  scan_sound 61724065 60963840 6 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 61724065 60963840 6 := block (n:=6) z_1_1_1_1_16_55 (by decide)
private lemma row_1_1_1_1_1 : certified 61724065 60963840 [] := by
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
private lemma z_1_1_1_1_21_55 : safe 3271375445 3232212480 1 55 48 :=
  scan_sound 3271375445 3232212480 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(3870055211,0),(5,0),(3,0),(40478165081,0),(7,0),(3,0),(5,0),(3964597393,0),(3,0),(37781016989,0),(65,0),(3,0),(11266802963,0),(29136739861,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(39218677903,0),(3,0),(35968335995,0),(7,0),(3,0),(115,0),(52054413811,0),(3,0),(11,0),(5,0),(3,0),(33289167341,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_151 : safe 3271375445 3232212480 1 151 8 :=
  scan_sound 3271375445 3232212480 1 151 [(95,0),(3,0),(5,0),(18664054117,0),(3,0),(7,0),(205,0),(3,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 3271375445 3232212480 1 := block (n:=56) (join z_1_1_1_1_21_55 z_1_1_1_1_21_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_55 : safe 3271375445 3232212480 2 55 48 :=
  scan_sound 3271375445 3232212480 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(1954418047489,0),(7,0),(3,0),(5,0),(3200237787697,0),(3,0),(544966670041,0),(4609158936961,0),(3,0),(65,0),(4961654159689,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5568138386929,0),(3,0),(2094590344873,0),(7,0),(3,0),(5264103097249,0),(65,0),(3,0),(11,0),(5,0),(3,0),(9477187549177,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_151 : safe 3271375445 3232212480 2 151 8 :=
  scan_sound 3271375445 3232212480 2 151 [(7625007146977,0),(3,0),(5,0),(10427088110953,0),(3,0),(7,0),(95,0),(3,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 3271375445 3232212480 2 := block (n:=56) (join z_1_1_1_1_22_55 z_1_1_1_1_22_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_55 : safe 3271375445 3232212480 3 55 48 :=
  scan_sound 3271375445 3232212480 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(320149617240041,0),(7,0),(3,0),(5,0),(468441852579793,0),(3,0),(507414617505125,0),(65,0),(3,0),(607909710430763,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(197379867826063,0),(3,0),(1148788164027491,0),(7,0),(3,0),(115,0),(841772513493451,0),(3,0),(11,0),(5,0),(3,0),(1434110019465941,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_151 : safe 3271375445 3232212480 3 151 8 :=
  scan_sound 3271375445 3232212480 3 151 [(1235,0),(3,0),(5,0),(199440718666813,0),(3,0),(7,0),(205,0),(3,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 3271375445 3232212480 3 := block (n:=56) (join z_1_1_1_1_23_55 z_1_1_1_1_23_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_55 : safe 3271375445 3232212480 4 55 48 :=
  scan_sound 3271375445 3232212480 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(3488766203514385,0),(7,0),(3,0),(5,0),(29544332303575921,0),(3,0),(25163091604109569,0),(29673428684302609,0),(3,0),(9567438932572993,0),(62096168946159073,0),(3,0),(84691824079648561,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(55436619686301937,0),(3,0),(102071710837818529,0),(7,0),(3,0),(216819382337939281,0),(205,0),(3,0),(11,0),(5,0),(3,0),(283208555329099585,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_151 : safe 3271375445 3232212480 4 151 5 :=
  scan_sound 3271375445 3232212480 4 151 [(94512129703973329,0),(3,0),(5,0),(34227447401050657,0),(3,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 3271375445 3232212480 4 := block (n:=53) (join z_1_1_1_1_24_55 z_1_1_1_1_24_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_25_55 : safe 3271375445 3232212480 5 55 7 :=
  scan_sound 3271375445 3232212480 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_1_1_1_1_25 : barrier 3271375445 3232212480 5 := block (n:=7) z_1_1_1_1_25_55 (by decide)
private lemma b_1_1_1_1_26 : barrier 3271375445 3232212480 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 3271375445 3232212480 [] := by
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

private lemma row_1_1_1_1 : certified 1164605 1128960 [53] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 7939105613 (by decide)) (takeCase (fun _ => quick 140365412281 (by decide)) (takeCase (fun _ => quick 14303764476917 (by decide)) (takeCase (fun _ => quick 1123294243209409 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_55 : safe 2530686665 2500968960 1 55 48 :=
  scan_sound 2530686665 2500968960 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19863922853,0),(7,0),(3,0),(5,0),(18658818685,0),(3,0),(9183797657,0),(65,0),(3,0),(47487596375,0),(28838734513,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(27122352163,0),(3,0),(24583602335,0),(7,0),(3,0),(115,0),(45968919223,0),(3,0),(11,0),(5,0),(3,0),(25259478953,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_151 : safe 2530686665 2500968960 1 151 10 :=
  scan_sound 2530686665 2500968960 1 151 [(95,0),(3,0),(5,0),(69537796033,0),(3,0),(7,0),(205,0),(3,0),(70465649243,0),(13,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 2530686665 2500968960 1 := block (n:=58) (join z_1_1_1_2_11_55 z_1_1_1_2_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_55 : safe 2530686665 2500968960 2 55 48 :=
  scan_sound 2530686665 2500968960 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(3984502789933,0),(7,0),(3,0),(5,0),(387589872541,0),(3,0),(1498414004005,0),(2819051542189,0),(3,0),(65,0),(1669232291029,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3775388790877,0),(3,0),(1069972360885,0),(7,0),(3,0),(3589998921805,0),(65,0),(3,0),(11,0),(5,0),(3,0),(459481707973,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_151 : safe 2530686665 2500968960 2 151 10 :=
  scan_sound 2530686665 2500968960 2 151 [(5713197750157,0),(3,0),(5,0),(4930595061877,0),(3,0),(7,0),(95,0),(3,0),(8159888592685,0),(13,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 2530686665 2500968960 2 := block (n:=58) (join z_1_1_1_2_12_55 z_1_1_1_2_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_55 : safe 2530686665 2500968960 3 55 48 :=
  scan_sound 2530686665 2500968960 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(235141005616373,0),(7,0),(3,0),(5,0),(228193259684029,0),(3,0),(491841405839297,0),(65,0),(3,0),(449730428353679,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(847145184568099,0),(3,0),(185516631586919,0),(7,0),(3,0),(115,0),(690947152128943,0),(3,0),(11,0),(5,0),(3,0),(1328846016445553,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_151 : safe 2530686665 2500968960 3 151 10 :=
  scan_sound 2530686665 2500968960 3 151 [(1235,0),(3,0),(5,0),(997762316467129,0),(3,0),(7,0),(205,0),(3,0),(1037861765803019,0),(13,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 2530686665 2500968960 3 := block (n:=58) (join z_1_1_1_2_13_55 z_1_1_1_2_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_55 : safe 2530686665 2500968960 4 55 48 :=
  scan_sound 2530686665 2500968960 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(12376264741083133,0),(7,0),(3,0),(5,0),(25140399152126941,0),(3,0),(10847056733143597,0),(20996177498158333,0),(3,0),(3849691044381037,0),(32766323811219853,0),(3,0),(71509764391069,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(21354843155526493,0),(3,0),(108180036837705037,0),(7,0),(3,0),(144412685958010429,0),(205,0),(3,0),(11,0),(5,0),(3,0),(171165333437684077,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_151 : safe 2530686665 2500968960 4 151 9 :=
  scan_sound 2530686665 2500968960 4 151 [(88656747803757757,0),(3,0),(5,0),(123276373780840141,0),(3,0),(7,0),(83606560367871949,0),(3,0),(229504134530664445,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 2530686665 2500968960 4 := block (n:=57) (join z_1_1_1_2_14_55 z_1_1_1_2_14_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_55 : safe 2530686665 2500968960 5 55 9 :=
  scan_sound 2530686665 2500968960 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 2530686665 2500968960 5 := block (n:=9) z_1_1_1_2_15_55 (by decide)
private lemma b_1_1_1_2_16 : barrier 2530686665 2500968960 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 2530686665 2500968960 [] := by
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

private lemma row_1_1_1_2 : certified 47748805 46314240 [53] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 12273632393 (by decide)) (takeCase (fun _ => quick 863142243973 (by decide)) (takeCase (fun _ => quick 28149395589137 (by decide)) (takeCase (fun _ => quick 3437418019758829 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_11_55 : safe 103758153265 102541178880 1 55 48 :=
  scan_sound 103758153265 102541178880 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(1134376223773,0),(7,0),(3,0),(5,0),(1197274004021,0),(3,0),(1772008047601,0),(65,0),(3,0),(2126890949503,0),(1439880436553,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1588479956843,0),(3,0),(474800903047,0),(7,0),(3,0),(115,0),(164195004383,0),(3,0),(11,0),(5,0),(3,0),(1726390876033,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_11_151 : safe 103758153265 102541178880 1 151 10 :=
  scan_sound 103758153265 102541178880 1 151 [(95,0),(3,0),(5,0),(94687325657,0),(3,0),(7,0),(205,0),(3,0),(2684598691555,0),(13,0)] (by decide)
private lemma b_1_1_1_3_11 : barrier 103758153265 102541178880 1 := block (n:=58) (join z_1_1_1_3_11_55 z_1_1_1_3_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_12_55 : safe 103758153265 102541178880 2 55 48 :=
  scan_sound 103758153265 102541178880 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(63064510189925,0),(7,0),(3,0),(5,0),(96122392881749,0),(3,0),(137133578514077,0),(3814670796005,0),(3,0),(65,0),(96563538009293,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(199369030640405,0),(3,0),(173428780624301,0),(7,0),(3,0),(186768388345733,0),(65,0),(3,0),(11,0),(5,0),(3,0),(381109525261373,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_12_151 : safe 103758153265 102541178880 2 151 10 :=
  scan_sound 103758153265 102541178880 2 151 [(357295108691141,0),(3,0),(5,0),(403854398910317,0),(3,0),(7,0),(95,0),(3,0),(372279237974885,0),(13,0)] (by decide)
private lemma b_1_1_1_3_12 : barrier 103758153265 102541178880 2 := block (n:=58) (join z_1_1_1_3_12_55 z_1_1_1_3_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_13_55 : safe 103758153265 102541178880 3 55 48 :=
  scan_sound 103758153265 102541178880 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(9269197671022573,0),(7,0),(3,0),(5,0),(7642973581164149,0),(3,0),(4454561152112089,0),(65,0),(3,0),(17852164223139319,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(42217956946494059,0),(3,0),(16088639663855119,0),(7,0),(3,0),(115,0),(43259706970490903,0),(3,0),(11,0),(5,0),(3,0),(11104810827821833,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_13_151 : safe 103758153265 102541178880 3 151 10 :=
  scan_sound 103758153265 102541178880 3 151 [(1235,0),(3,0),(5,0),(74560059839185169,0),(3,0),(7,0),(205,0),(3,0),(47104333442146579,0),(13,0)] (by decide)
private lemma b_1_1_1_3_13 : barrier 103758153265 102541178880 3 := block (n:=58) (join z_1_1_1_3_13_55 z_1_1_1_3_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_3_14_55 : safe 103758153265 102541178880 4 55 13 :=
  scan_sound 103758153265 102541178880 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0)] (by decide)
private lemma b_1_1_1_3_14 : barrier 103758153265 102541178880 4 := block (n:=13) z_1_1_1_3_14_55 (by decide)
private lemma b_1_1_1_3_15 : barrier 103758153265 102541178880 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_3_16 : barrier 103758153265 102541178880 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_3_1 : certified 103758153265 102541178880 [] := by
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

private lemma row_1_1_1_3 : certified 1957701005 1898910720 [53] := branch (takeCase row_1_1_1_3_1 (takeCase (fun _ => quick 225269979745 (by decide)) (takeCase (fun _ => quick 42551215306493 (by decide)) (takeCase (fun _ => quick 535238591972521 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 80265741205 77855366400 [53] := branch (takeCase (fun _ => quick 807441391117 (by decide)) (takeCase (fun _ => quick 14409369918329 (by decide)) (takeCase (fun _ => quick 971142983603893 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 3290895389405 3192070049280 [53] := branch (takeCase (fun _ => quick 15840306528581 (by decide)) (takeCase (fun _ => quick 503658206611153 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 134926710965605 130874872047360 [53] := branch (takeCase (fun _ => quick 1245003003643837 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [41, 53] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_55 : safe 1419653495 1404708480 1 55 48 :=
  scan_sound 1419653495 1404708480 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(2818858051,0),(3,0),(20203490087,0),(65,0),(3,0),(18991815401,0),(8622228751,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(29636605213,0),(3,0),(26707174817,0),(7,0),(3,0),(115,0),(8418669961,0),(3,0),(11,0),(5,0),(3,0),(31648854551,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_151 : safe 1419653495 1404708480 1 151 20 :=
  scan_sound 1419653495 1404708480 1 151 [(95,0),(3,0),(5,0),(37891804927,0),(3,0),(7,0),(205,0),(3,0),(38190002405,0),(13,0),(3,0),(19609502543,0),(5,0),(3,0),(4120362641,0),(65,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1419653495 1404708480 1 := block (n:=68) (join z_1_1_2_1_11_55 z_1_1_2_1_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_55 : safe 1419653495 1404708480 2 55 48 :=
  scan_sound 1419653495 1404708480 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(114667753891,0),(3,0),(897714178843,0),(2230196858515,0),(3,0),(65,0),(1122088068331,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4555492806499,0),(3,0),(4316559920011,0),(7,0),(3,0),(4099825087987,0),(65,0),(3,0),(11,0),(5,0),(3,0),(5792717319931,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_151 : safe 1419653495 1404708480 2 151 20 :=
  scan_sound 1419653495 1404708480 2 151 [(105068587315,0),(3,0),(5,0),(2362780279243,0),(3,0),(7,0),(95,0),(3,0),(2910316977811,0),(13,0),(3,0),(1828486779115,0),(5,0),(3,0),(7300429536427,0),(1423708651195,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1419653495 1404708480 2 := block (n:=68) (join z_1_1_2_1_12_55 z_1_1_2_1_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_55 : safe 1419653495 1404708480 3 55 48 :=
  scan_sound 1419653495 1404708480 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(179243997122563,0),(3,0),(269901623009279,0),(65,0),(3,0),(181885558159793,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(332034188808733,0),(3,0),(360605192216537,0),(7,0),(3,0),(115,0),(220057024114321,0),(3,0),(11,0),(5,0),(3,0),(559962291811151,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_151 : safe 1419653495 1404708480 3 151 20 :=
  scan_sound 1419653495 1404708480 3 151 [(1235,0),(3,0),(5,0),(509763487988743,0),(3,0),(7,0),(205,0),(3,0),(12969428033333,0),(13,0),(3,0),(205,0),(5,0),(3,0),(387456341602601,0),(65,0),(3,0),(5,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1419653495 1404708480 3 := block (n:=68) (join z_1_1_2_1_13_55 z_1_1_2_1_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_55 : safe 1419653495 1404708480 4 55 48 :=
  scan_sound 1419653495 1404708480 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(13410161592447331,0),(3,0),(2553879537388819,0),(22742634232165315,0),(3,0),(30518809167346387,0),(5001696716038963,0),(3,0),(23562134333438755,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(29168688500467171,0),(3,0),(81931139032798579,0),(7,0),(3,0),(3522171829458691,0),(205,0),(3,0),(11,0),(5,0),(3,0),(24975086925603667,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_151 : safe 1419653495 1404708480 4 151 19 :=
  scan_sound 1419653495 1404708480 4 151 [(28841109701439619,0),(3,0),(5,0),(39720136253134963,0),(3,0),(7,0),(11887393020635635,0),(3,0),(71594427327311299,0),(13,0),(3,0),(171857138214610099,0),(5,0),(3,0),(27599378786441395,0),(112396488456033619,0),(3,0),(5,0),(11,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1419653495 1404708480 4 := block (n:=67) (join z_1_1_2_1_14_55 z_1_1_2_1_14_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_55 : safe 1419653495 1404708480 5 55 12 :=
  scan_sound 1419653495 1404708480 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1419653495 1404708480 5 := block (n:=12) z_1_1_2_1_15_55 (by decide)
private lemma b_1_1_2_1_16 : barrier 1419653495 1404708480 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1419653495 1404708480 [] := by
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
private lemma z_1_1_2_1_21_55 : safe 75241635235 74475562560 1 55 48 :=
  scan_sound 75241635235 74475562560 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(1421799524587,0),(65,0),(3,0),(1504944239461,0),(1474324230707,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(51471863369,0),(3,0),(1109158739005,0),(7,0),(3,0),(115,0),(1386516784517,0),(3,0),(11,0),(5,0),(3,0),(284792938267,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_21_151 : safe 75241635235 74475562560 1 151 23 :=
  scan_sound 75241635235 74475562560 1 151 [(95,0),(3,0),(5,0),(930599559779,0),(3,0),(7,0),(205,0),(3,0),(1106596605937,0),(13,0),(3,0),(2295127089523,0),(5,0),(3,0),(1597593504877,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1686256492681,0),(2465863793399,0),(3,0)] (by decide)
private lemma b_1_1_2_1_21 : barrier 75241635235 74475562560 1 := block (n:=71) (join z_1_1_2_1_21_55 z_1_1_2_1_21_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_55 : safe 75241635235 74475562560 2 55 48 :=
  scan_sound 75241635235 74475562560 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(143075291417231,0),(90405440832167,0),(3,0),(65,0),(105548951020511,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(59851430334839,0),(3,0),(131828279638271,0),(7,0),(3,0),(114790684769927,0),(65,0),(3,0),(11,0),(5,0),(3,0),(293258685907823,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_22_151 : safe 75241635235 74475562560 2 151 23 :=
  scan_sound 75241635235 74475562560 2 151 [(201179350548167,0),(3,0),(5,0),(254768136857855,0),(3,0),(7,0),(95,0),(3,0),(131527080500903,0),(13,0),(3,0),(305178821445791,0),(5,0),(3,0),(432936452032607,0),(251957289704879,0),(3,0),(5,0),(11,0),(3,0),(65,0),(149386212785591,0),(3,0)] (by decide)
private lemma b_1_1_2_1_22 : barrier 75241635235 74475562560 2 := block (n:=71) (join z_1_1_2_1_22_55 z_1_1_2_1_22_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_23_55 : safe 75241635235 74475562560 3 55 48 :=
  scan_sound 75241635235 74475562560 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(7817717428201699,0),(65,0),(3,0),(10312794598464781,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(19153373861402441,0),(3,0),(5098552832209813,0),(7,0),(3,0),(115,0),(10560349768772717,0),(3,0),(11,0),(5,0),(3,0),(21177417943124467,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_23_151 : safe 75241635235 74475562560 3 151 23 :=
  scan_sound 75241635235 74475562560 3 151 [(1235,0),(3,0),(5,0),(11201487987453131,0),(3,0),(7,0),(205,0),(3,0),(46241111721419521,0),(13,0),(3,0),(205,0),(5,0),(3,0),(82894173112659877,0),(65,0),(3,0),(5,0),(11,0),(3,0),(66061610150424073,0),(58015859496748919,0),(3,0)] (by decide)
private lemma b_1_1_2_1_23 : barrier 75241635235 74475562560 3 := block (n:=71) (join z_1_1_2_1_23_55 z_1_1_2_1_23_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_24_55 : safe 75241635235 74475562560 4 55 15 :=
  scan_sound 75241635235 74475562560 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_2_1_24 : barrier 75241635235 74475562560 4 := block (n:=15) z_1_1_2_1_24_55 (by decide)
private lemma b_1_1_2_1_25 : barrier 75241635235 74475562560 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_1_26 : barrier 75241635235 74475562560 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_2 : certified 75241635235 74475562560 [] := by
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

private lemma row_1_1_2_1 : certified 26785915 26013120 [53] := branch (takeCase row_1_1_2_1_1 (takeCase row_1_1_2_1_2 (takeCase (fun _ => quick 95371680571 (by decide)) (takeCase (fun _ => quick 34283922933167 (by decide)) (takeCase (fun _ => quick 1450514482851283 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_55 : safe 58205793295 57626493120 1 55 48 :=
  scan_sound 58205793295 57626493120 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(494052510031,0),(65,0),(3,0),(773330884033,0),(626124577271,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(622869371861,0),(3,0),(929374161337,0),(7,0),(3,0),(115,0),(443727760481,0),(3,0),(11,0),(5,0),(3,0),(860262629311,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_151 : safe 58205793295 57626493120 1 151 25 :=
  scan_sound 58205793295 57626493120 1 151 [(95,0),(3,0),(5,0),(1644340443623,0),(3,0),(7,0),(205,0),(3,0),(539380206685,0),(13,0),(3,0),(379172024503,0),(5,0),(3,0),(826186549801,0),(65,0),(3,0),(5,0),(11,0),(3,0),(2121110249749,0),(1773077343083,0),(3,0),(849686282671,0),(2031206200061,0)] (by decide)
private lemma b_1_1_2_2_11 : barrier 58205793295 57626493120 1 := block (n:=73) (join z_1_1_2_2_11_55 z_1_1_2_2_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_55 : safe 58205793295 57626493120 2 55 48 :=
  scan_sound 58205793295 57626493120 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(55129139697059,0),(70599492168923,0),(3,0),(65,0),(24639748362419,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(82894852187051,0),(3,0),(118104454016147,0),(7,0),(3,0),(37128115834811,0),(65,0),(3,0),(11,0),(5,0),(3,0),(168487075218179,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_151 : safe 58205793295 57626493120 2 151 25 :=
  scan_sound 58205793295 57626493120 2 151 [(90868854441275,0),(3,0),(5,0),(243255351214163,0),(3,0),(7,0),(95,0),(3,0),(14210748391835,0),(13,0),(3,0),(175027841598131,0),(5,0),(3,0),(134967858455795,0),(273580398456899,0),(3,0),(5,0),(11,0),(3,0),(65,0),(283617883244459,0),(3,0),(95,0),(278117805758171,0)] (by decide)
private lemma b_1_1_2_2_12 : barrier 58205793295 57626493120 2 := block (n:=73) (join z_1_1_2_2_12_55 z_1_1_2_2_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_55 : safe 58205793295 57626493120 3 55 48 :=
  scan_sound 58205793295 57626493120 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(4852073274749671,0),(65,0),(3,0),(4337005028044873,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8027317169008853,0),(3,0),(6453774965412913,0),(7,0),(3,0),(115,0),(2932265890437161,0),(3,0),(11,0),(5,0),(3,0),(715644381219511,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_151 : safe 58205793295 57626493120 3 151 25 :=
  scan_sound 58205793295 57626493120 3 151 [(1235,0),(3,0),(5,0),(20240851171771823,0),(3,0),(7,0),(205,0),(3,0),(49920247952462893,0),(13,0),(3,0),(205,0),(5,0),(3,0),(55922750821251841,0),(65,0),(3,0),(5,0),(11,0),(3,0),(33768039347818645,0),(47799372978107627,0),(3,0),(56724699717430663,0),(38869135522075661,0)] (by decide)
private lemma b_1_1_2_2_13 : barrier 58205793295 57626493120 3 := block (n:=73) (join z_1_1_2_2_13_55 z_1_1_2_2_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_14_55 : safe 58205793295 57626493120 4 55 18 :=
  scan_sound 58205793295 57626493120 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)
private lemma b_1_1_2_2_14 : barrier 58205793295 57626493120 4 := block (n:=18) z_1_1_2_2_14_55 (by decide)
private lemma b_1_1_2_2_15 : barrier 58205793295 57626493120 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_16 : barrier 58205793295 57626493120 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1 : certified 58205793295 57626493120 [] := by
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

private lemma row_1_1_2_2 : certified 1098222515 1067157280 [53] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ => quick 591698244351 (by decide)) (takeCase (fun _ => quick 447478419011 (by decide)) (takeCase (fun _ => quick 312964541347159 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 45027123115 43754067840 [53] := branch (takeCase (fun _ => quick 361643536819 (by decide)) (takeCase (fun _ => quick 2771420111687 (by decide)) (takeCase (fun _ => quick 1110147808463371 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 1846112047715 1793917400800 [53] := branch (takeCase (fun _ => quick 15509875724219 (by decide)) (takeCase (fun _ => quick 450464364271023 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 75690593956315 73550614052160 [53] := branch (takeCase (fun _ => quick 243945264582787 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [41, 53] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_3_1 : certified 616076045 598348800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 25259117845 24546547200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 1035623831645 1006422681600 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 42460577097445 41263344192000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_5 : certified 1740883660995245 1691797126118400 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [41, 53] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase row_1_1_3_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 14169749035 13762069440 [53] := branch (takeCase (fun _ => quick 22274422579 (by decide)) (takeCase (fun _ => quick 7378914853127 (by decide)) (takeCase (fun _ => quick 231077396140939 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 580959710435 564572515360 [53] := branch (takeCase (fun _ => quick 2769193531451 (by decide)) (takeCase (fun _ => quick 15057095069199 (by decide)) (takeCase (fun _ => quick 8204649758882579 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_3 : certified 23819348127835 23147800798080 [53] := branch (takeCase (fun _ => quick 174540497057923 (by decide)) (takeCase (fun _ => quick 12202970389238999 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_4 : certified 976593273241235 949060160389600 [53] := branch (takeCase (fun _ => quick 3353969405270411 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [41, 53] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 325904227805 316527644160 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2 : certified 13362073340005 12985169783040 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 547845006940205 532399497477120 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [41, 53] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 7495797239515 7280135862720 [53] := branch (takeCase (fun _ => quick 34102408887427 (by decide)) (takeCase (fun _ => quick 1525323669017111 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 307327686820115 298658906939680 [53] := branch (takeCase (fun _ => quick 1906517671660043 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [41, 53] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 172403336508845 167443124889600 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [41, 53] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [41, 53] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 41, 53] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_55 : safe 1172757235 1161361152 1 55 48 :=
  scan_sound 1172757235 1161361152 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(19579646773,0),(1363127651,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(22588358029,0),(7,0),(3,0),(23,0),(29208958805,0),(3,0),(11,0),(5,0),(3,0),(31878481867,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_151 : safe 1172757235 1161361152 1 151 28 :=
  scan_sound 1172757235 1161361152 1 151 [(19,0),(3,0),(5,0),(152174829971,0),(3,0),(7,0),(41,0),(3,0),(140559031681,0),(13,0),(3,0),(45581323171,0),(5,0),(3,0),(31791040957,0),(13,0),(3,0),(5,0),(11,0),(3,0),(194840751001,0),(141842133479,0),(3,0),(109957537531,0),(1750427297,0),(3,0),(7,0),(5,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1172757235 1161361152 1 := block (n:=76) (join z_1_2_1_1_11_55 z_1_2_1_1_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_55 : safe 1172757235 1161361152 2 55 48 :=
  scan_sound 1172757235 1161361152 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(8893043813399,0),(3,0),(13,0),(9380912538383,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(15820961001647,0),(7,0),(3,0),(984810059255,0),(13,0),(3,0),(11,0),(5,0),(3,0),(22513636365791,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_151 : safe 1172757235 1161361152 2 151 28 :=
  scan_sound 1172757235 1161361152 2 151 [(19632735906743,0),(3,0),(5,0),(2307676622063,0),(3,0),(7,0),(19,0),(3,0),(21901484287895,0),(13,0),(3,0),(19807955943311,0),(5,0),(3,0),(22692681421775,0),(23158855162655,0),(3,0),(5,0),(11,0),(3,0),(13,0),(617273287079,0),(3,0),(19,0),(22242736066391,0),(3,0),(7,0),(5,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1172757235 1161361152 2 := block (n:=76) (join z_1_2_1_1_12_55 z_1_2_1_1_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_55 : safe 1172757235 1161361152 3 55 48 :=
  scan_sound 1172757235 1161361152 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(65,0),(3,0),(102301022860381,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(2599282100204389,0),(7,0),(3,0),(115,0),(533687022547901,0),(3,0),(11,0),(5,0),(3,0),(547537250502307,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_151 : safe 1172757235 1161361152 3 151 28 :=
  scan_sound 1172757235 1161361152 3 151 [(247,0),(3,0),(5,0),(287754403069691,0),(3,0),(7,0),(205,0),(3,0),(748610647900561,0),(13,0),(3,0),(205,0),(5,0),(3,0),(253617112331893,0),(13,0),(3,0),(5,0),(11,0),(3,0),(3572139264229657,0),(266566084969319,0),(3,0),(270244801176499,0),(1041787281143537,0),(3,0),(7,0),(5,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1172757235 1161361152 3 := block (n:=76) (join z_1_2_1_1_13_55 z_1_2_1_1_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_55 : safe 1172757235 1161361152 4 55 48 :=
  scan_sound 1172757235 1161361152 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(66769467400251911,0),(3,0),(145470137947093079,0),(88632885810728375,0),(3,0),(108690949004260583,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(19483161790654199,0),(7,0),(3,0),(44333970846288071,0),(41,0),(3,0),(11,0),(5,0),(3,0),(38167293767472983,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_151 : safe 1172757235 1161361152 4 151 23 :=
  scan_sound 1172757235 1161361152 4 151 [(113179395471804743,0),(3,0),(5,0),(599706504417510263,0),(3,0),(7,0),(427722157037787767,0),(3,0),(159602464125647111,0),(13,0),(3,0),(511549410680763575,0),(5,0),(3,0),(892356805610556983,0),(180458967890679767,0),(3,0),(5,0),(11,0),(3,0),(285064526521342247,0),(16030585213282343,0),(3,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1172757235 1161361152 4 := block (n:=71) (join z_1_2_1_1_14_55 z_1_2_1_1_14_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_55 : safe 1172757235 1161361152 5 55 14 :=
  scan_sound 1172757235 1161361152 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1172757235 1161361152 5 := block (n:=14) z_1_2_1_1_15_55 (by decide)
private lemma b_1_2_1_1_16 : barrier 1172757235 1161361152 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1172757235 1161361152 [] := by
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

private lemma row_1_2_1_1 : certified 22127495 21506688 [53] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 27853023979 (by decide)) (takeCase (fun _ => quick 138095696159 (by decide)) (takeCase (fun _ => quick 119066282973955 (by decide)) (takeCase (fun _ => quick 2064870427719383 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 907227295 882286272 [53] := branch (takeCase (fun _ => quick 13417261135 (by decide)) (takeCase (fun _ => quick 772852932659 (by decide)) (takeCase (fun _ => quick 21180380092423 (by decide)) (takeCase (fun _ => quick 6182512450666571 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 37196319095 36174249216 [53] := branch (takeCase (fun _ => quick 1535554296887 (by decide)) (takeCase (fun _ => quick 58054516064059 (by decide)) (takeCase (fun _ => quick 466904350052015 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 1525049082895 1483144729920 [53] := branch (takeCase (fun _ => quick 6959495478367 (by decide)) (takeCase (fun _ => quick 85812302444291 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 62527012398695 60808934438784 [53] := branch (takeCase (fun _ => quick 1028260246994759 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [41, 53] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_55 : safe 26973416405 26759696544 1 55 48 :=
  scan_sound 26973416405 26759696544 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(2888125926395,0),(7,0),(3,0),(23,0),(654283132915,0),(3,0),(11,0),(5,0),(3,0),(663172525229,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_151 : safe 26973416405 26759696544 1 151 48 :=
  scan_sound 26973416405 26759696544 1 151 [(19,0),(3,0),(5,0),(3138996676261,0),(3,0),(7,0),(41,0),(3,0),(2469358265639,0),(13,0),(3,0),(2739171173525,0),(5,0),(3,0),(301770805835,0),(13,0),(3,0),(5,0),(11,0),(3,0),(333248507855,0),(5160405661105,0),(3,0),(4968690795965,0),(834068063239,0),(3,0),(7,0),(5,0),(3,0),(11,0),(53,0),(3,0),(5,0),(7,0),(3,0),(13,0),(5780405780911,0),(3,0),(19,0),(115,0),(3,0),(13,0),(5,0),(3,0),(395303913887,0),(3834364098241,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_247 : safe 26973416405 26759696544 1 247 3 :=
  scan_sound 26973416405 26759696544 1 247 [(13,0),(3,0),(1454895321347,0)] (by decide)
private lemma b_1_2_2_1_11 : barrier 26973416405 26759696544 1 := block (n:=99) (join z_1_2_2_1_11_55 (join z_1_2_2_1_11_151 z_1_2_2_1_11_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_55 : safe 26973416405 26759696544 2 55 48 :=
  scan_sound 26973416405 26759696544 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(384674095785961,0),(7,0),(3,0),(380566085596897,0),(13,0),(3,0),(11,0),(5,0),(3,0),(337157769772441,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_151 : safe 26973416405 26759696544 2 151 48 :=
  scan_sound 26973416405 26759696544 2 151 [(52187104533505,0),(3,0),(5,0),(497697170822569,0),(3,0),(7,0),(19,0),(3,0),(318767318497153,0),(13,0),(3,0),(318798684476617,0),(5,0),(3,0),(720512345642569,0),(693961049613049,0),(3,0),(5,0),(11,0),(3,0),(13,0),(798115553401681,0),(3,0),(19,0),(692307393415873,0),(3,0),(7,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(7,0),(3,0),(13,0),(260732804675953,0),(3,0),(1252148186322121,0),(640097050578841,0),(3,0),(1088260843238305,0),(5,0),(3,0),(19,0),(749593095799153,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_247 : safe 26973416405 26759696544 2 247 3 :=
  scan_sound 26973416405 26759696544 2 247 [(13,0),(3,0),(438858956038777,0)] (by decide)
private lemma b_1_2_2_1_12 : barrier 26973416405 26759696544 2 := block (n:=99) (join z_1_2_2_1_12_55 (join z_1_2_2_1_12_151 z_1_2_2_1_12_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_55 : safe 26973416405 26759696544 3 55 48 :=
  scan_sound 26973416405 26759696544 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(1785939926745827,0),(7,0),(3,0),(115,0),(7203295811280715,0),(3,0),(11,0),(5,0),(3,0),(6950598504728789,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_151 : safe 26973416405 26759696544 3 151 48 :=
  scan_sound 26973416405 26759696544 3 151 [(247,0),(3,0),(5,0),(2701820673444157,0),(3,0),(7,0),(205,0),(3,0),(9592775031050903,0),(13,0),(3,0),(205,0),(5,0),(3,0),(2386953462560339,0),(13,0),(3,0),(5,0),(11,0),(3,0),(136177507537139279,0),(22999951177192753,0),(3,0),(31298676512904389,0),(23404679186832439,0),(3,0),(7,0),(5,0),(3,0),(11,0),(53,0),(3,0),(5,0),(7,0),(3,0),(13,0),(18600628766807023,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(65,0),(128824618285460257,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_247 : safe 26973416405 26759696544 3 247 3 :=
  scan_sound 26973416405 26759696544 3 247 [(13,0),(3,0),(328400105810391803,0)] (by decide)
private lemma b_1_2_2_1_13 : barrier 26973416405 26759696544 3 := block (n:=99) (join z_1_2_2_1_13_55 (join z_1_2_2_1_13_151 z_1_2_2_1_13_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_14_55 : safe 26973416405 26759696544 4 55 25 :=
  scan_sound 26973416405 26759696544 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_1_2_2_1_14 : barrier 26973416405 26759696544 4 := block (n:=25) z_1_2_2_1_14_55 (by decide)
private lemma b_1_2_2_1_15 : barrier 26973416405 26759696544 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_2_1_16 : barrier 26973416405 26759696544 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_2_1_1 : certified 26973416405 26759696544 [] := by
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

private lemma row_1_2_2_1 : certified 508932385 495549936 [53] := branch (takeCase row_1_2_2_1_1 (takeCase (fun _ => quick 22627921997 (by decide)) (takeCase (fun _ => quick 1511199746809 (by decide)) (takeCase (fun _ => quick 2476458768123173 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 20866227785 20329346184 [53] := branch (takeCase (fun _ => quick 69027675737 (by decide)) (takeCase (fun _ => quick 30752698879117 (by decide)) (takeCase (fun _ => quick 258345225610097 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 855515339185 833514992352 [53] := branch (takeCase (fun _ => quick 7324811776801 (by decide)) (takeCase (fun _ => quick 737248537798397 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 35076128906585 34174126485240 [53] := branch (takeCase (fun _ => quick 266601223017065 (by decide)) (takeCase (fun _ => quick 11403971299616677 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_5 : certified 1438121285169985 1401139197693648 [53] := branch (takeCase (fun _ => quick 15826608354161137 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [41, 53] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 11705444855 11398544640 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_3_2 : certified 479923239055 467611724160 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_3 : certified 19676852801255 19172352084480 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4 : certified 806750964851455 786066706857600 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [41, 53] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 269225231665 262167422832 [53] := branch (takeCase (fun _ => quick 8093703760417 (by decide)) (takeCase (fun _ => quick 85203780602525 (by decide)) (takeCase (fun _ => quick 2493889857266473 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 11038234498265 10755106417608 [53] := branch (takeCase (fun _ => quick 245725876906697 (by decide)) (takeCase (fun _ => quick 10894283048396317 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 452567614428865 440965605203424 [53] := branch (takeCase (fun _ => quick 19633891858562641 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [41, 53] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 6192180328295 6029851621248 [53] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 253879393460095 247367484366912 [53] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [41, 53] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 142420147550785 138686588184816 [53] := branch (takeCase (fun _ => quick 5740419432171505 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [41, 53] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [41, 53] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 41, 53] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_55 : safe 22282387465 22068910080 1 55 48 :=
  scan_sound 22282387465 22068910080 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(283522824343,0),(323916153713,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(69134101091,0),(3,0),(317699000287,0),(7,0),(3,0),(115,0),(357206131703,0),(3,0),(11,0),(5,0),(3,0),(445502591593,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_151 : safe 22282387465 22068910080 1 151 29 :=
  scan_sound 22282387465 22068910080 1 151 [(95,0),(3,0),(5,0),(328003905665,0),(3,0),(7,0),(205,0),(3,0),(351337860763,0),(13,0),(3,0),(358287625777,0),(5,0),(3,0),(725172814063,0),(11765,0),(3,0),(5,0),(11,0),(3,0),(423104467747,0),(666166190429,0),(3,0),(526231048825,0),(407869627643,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 22282387465 22068910080 1 := block (n:=77) (join z_1_3_1_1_11_55 z_1_3_1_1_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_55 : safe 22282387465 22068910080 2 55 48 :=
  scan_sound 22282387465 22068910080 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(46101523418261,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(40152476083229,0),(3,0),(49583314586741,0),(7,0),(3,0),(40251784629773,0),(65,0),(3,0),(11,0),(5,0),(3,0),(18780433176965,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_151 : safe 22282387465 22068910080 2 151 29 :=
  scan_sound 22282387465 22068910080 2 151 [(68093057912141,0),(3,0),(5,0),(74380838443061,0),(3,0),(7,0),(95,0),(3,0),(107210384583917,0),(13,0),(3,0),(114486519339029,0),(5,0),(3,0),(121286421982421,0),(905,0),(3,0),(5,0),(11,0),(3,0),(65,0),(88714181092253,0),(3,0),(95,0),(78318112785965,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 22282387465 22068910080 2 := block (n:=77) (join z_1_3_1_1_12_55 z_1_3_1_1_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_55 : safe 22282387465 22068910080 3 55 48 :=
  scan_sound 22282387465 22068910080 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(105372405966799,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(7872778913926499,0),(3,0),(6997426810873255,0),(7,0),(3,0),(115,0),(3753625915006703,0),(3,0),(11,0),(5,0),(3,0),(4547577136959793,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_151 : safe 22282387465 22068910080 3 151 29 :=
  scan_sound 22282387465 22068910080 3 151 [(1235,0),(3,0),(5,0),(13511874449417849,0),(3,0),(7,0),(205,0),(3,0),(6537876444243019,0),(13,0),(3,0),(205,0),(5,0),(3,0),(1505111010728023,0),(11765,0),(3,0),(5,0),(11,0),(3,0),(4012118726121379,0),(12334039740007901,0),(3,0),(14502499879308769,0),(24297606191252843,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 22282387465 22068910080 3 := block (n:=77) (join z_1_3_1_1_13_55 z_1_3_1_1_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_55 : safe 22282387465 22068910080 4 55 27 :=
  scan_sound 22282387465 22068910080 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(216026850390896429,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 22282387465 22068910080 4 := block (n:=27) z_1_3_1_1_14_55 (by decide)
private lemma b_1_3_1_1_15 : barrier 22282387465 22068910080 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 22282387465 22068910080 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 22282387465 22068910080 [] := by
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

private lemma row_1_3_1_1 : certified 420422405 408683520 [53] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 231829134409 (by decide)) (takeCase (fun _ => quick 157568766533 (by decide)) (takeCase (fun _ => quick 534182819883985 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 17237318605 16765754880 [53] := branch (takeCase (fun _ => quick 29250125269 (by decide)) (takeCase (fun _ => quick 9170723871521 (by decide)) (takeCase (fun _ => quick 122857108163773 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 706730062805 687405680640 [53] := branch (takeCase (fun _ => quick 2890177103309 (by decide)) (takeCase (fun _ => quick 159013852811833 (by decide)) (takeCase (fun _ => quick 19142558544667253 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_4 : certified 28975932575005 28183642636800 [53] := branch (takeCase (fun _ => quick 110883375041797 (by decide)) (takeCase (fun _ => quick 2053435909637009 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_5 : certified 1188013235575205 1155529357839360 [53] := branch (takeCase (fun _ => quick 1094246585741693 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [41, 53] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 9669715315 9416749440 [53] := branch (takeCase (fun _ => quick 25567452907 (by decide)) (takeCase (fun _ => quick 3188745020831 (by decide)) (takeCase (fun _ => quick 59256836912131 (by decide)) (takeCase (fun _ => quick 10521686070318167 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_2 : certified 396458327915 386310935360 [53] := branch (takeCase (fun _ => quick 2452607344499 (by decide)) (takeCase (fun _ => quick 58068720324231 (by decide)) (takeCase (fun _ => quick 1393500193872971 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3 : certified 16254791444515 15838972558080 [53] := branch (takeCase (fun _ => quick 66833898099643 (by decide)) (takeCase (fun _ => quick 7347854647044911 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 666446449225115 649398099089600 [53] := branch (takeCase (fun _ => quick 683617922334659 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [41, 53] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 222403452245 216602265600 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 9118541542045 8885850086400 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 373860203223845 364325010739200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [41, 53] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 5115279401635 4981869137280 [53] := branch (takeCase (fun _ => quick 44346252819259 (by decide)) (takeCase (fun _ => quick 678652917014063 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 209726455467035 204375250560320 [53] := branch (takeCase (fun _ => quick 741810915391043 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [41, 53] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 117651426237605 114583007185920 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [41, 53] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [41, 53] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 41, 53] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 7988025695 7765043328 [53] := branch (takeCase (fun _ => quick 63187111439 (by decide)) (takeCase (fun _ => quick 17787243717811 (by decide)) (takeCase (fun _ => quick 166384173959495 (by decide)) (takeCase (fun _ => quick 5600467810318987 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_2 : certified 327509053495 318551658432 [53] := branch (takeCase (fun _ => quick 16715106987127 (by decide)) (takeCase (fun _ => quick 415328086227515 (by decide)) (takeCase (fun _ => quick 3151442383791343 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3 : certified 13427871193295 13060802877696 [53] := branch (takeCase (fun _ => quick 111374483637407 (by decide)) (takeCase (fun _ => quick 18299546946274819 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 550542718925095 535493102867520 [53] := branch (takeCase (fun _ => quick 68982897687175 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [41, 53] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 183724590985 178919540016 [53] := branch (takeCase (fun _ => quick 2194261939753 (by decide)) (takeCase (fun _ => quick 508307928429221 (by decide)) (takeCase (fun _ => quick 2617353138885073 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 7532708230385 7339961129704 [53] := branch (takeCase (fun _ => quick 287423236370849 (by decide)) (takeCase (fun _ => quick 307192425245205 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 308841037445785 300942666306912 [53] := branch (takeCase (fun _ => quick 16097313131910649 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [41, 53] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 4225665592655 4115472963840 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 173252289298855 168832378968960 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [41, 53] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 97190308631065 94656201711792 [53] := branch (takeCase (fun _ => quick 1759602374763769 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [41, 53] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [41, 53] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 41, 53] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 151772488205 147535879680 [53] := branch (takeCase (fun _ => quick 1268822012309 (by decide)) (takeCase (fun _ => quick 27894302818273 (by decide)) (takeCase (fun _ => quick 505781578326653 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 6222672016405 6052483825920 [53] := branch (takeCase (fun _ => quick 48439576656781 (by decide)) (takeCase (fun _ => quick 1787789896180985 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 255129552672605 248155349621760 [53] := branch (takeCase (fun _ => quick 642990905936069 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [41, 53] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 3490767228715 3399472560960 [53] := branch (takeCase (fun _ => quick 3588329762611 (by decide)) (takeCase (fun _ => quick 10548342381575 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 143121456377315 139459314822240 [53] := branch (takeCase (fun _ => quick 270796877700539 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [41, 53] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 80287646260445 78194016230400 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [41, 53] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4_1 : certified 1846615863990235 1798468520627520 [53] := branch (takeCase (fun _ => quick 2688740885239939 (by decide)) (capEnd (by decide)))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [41, 53] := branch (takeCase row_1_5_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [41, 53] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 41, 53] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2883677275895 2803181770368 [53] := branch (takeCase (fun _ => quick 115038104937911 (by decide)) (takeCase (fun _ => quick 4348583200570555 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 118230768311695 114997195008192 [53] := branch (takeCase (fun _ => quick 3811450786819423 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [41, 53] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 66324577345585 64589979958896 [53] := branch (takeCase (fun _ => quick 1234349209878145 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [41, 53] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3_1 : certified 1525465278948455 1485686338295040 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [41, 53] := branch (takeCase row_1_6_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [41, 53] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 41, 53] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 54789868242005 53260453693440 [53] := branch (takeCase (fun _ => quick 321213233936717 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [41, 53] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_7_2_1 : certified 1260166969566115 1227209620519680 [53] := branch (takeCase (fun _ => quick 5617081304924731 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [41, 53] := branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [41, 53] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 41, 53] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 1041007496598095 1011948620231808 [53] := branch (takeCase (fun _ => quick 45851751489975839 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [41, 53] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [41, 53] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 41, 53] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [41, 53] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 41, 53] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [41, 53] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 41, 53] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 41, 53] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 41, 53] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_55 : safe 802412845 796884480 1 55 48 :=
  scan_sound 802412845 796884480 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(4280377621,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_151 : safe 802412845 796884480 1 151 48 :=
  scan_sound 802412845 796884480 1 151 [(95,0),(3,0),(5,0),(12065628749,0),(3,0),(7,0),(205,0),(3,0),(1173553951,0),(13,0),(3,0),(22048997437,0),(5,0),(3,0),(10721600611,0),(65,0),(3,0),(5,0),(11,0),(3,0),(21152640007,0),(11499650681,0),(3,0),(3640334821,0),(10492995071,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(26373435623,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(21033539671,0),(3441275081,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_247 : safe 802412845 796884480 1 247 22 :=
  scan_sound 802412845 796884480 1 247 [(13,0),(3,0),(19235512411,0),(11,0),(3,0),(576538681,0),(7,0),(3,0),(3886666687,0),(5,0),(3,0),(36568813021,0),(41246085431,0),(3,0),(5,0),(24275739797,0),(3,0),(12768123169,0),(24471779387,0),(3,0),(7,0),(17,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 802412845 796884480 1 := block (n:=118) (join z_2_1_1_1_11_55 (join z_2_1_1_1_11_151 z_2_1_1_1_11_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_55 : safe 802412845 796884480 2 55 48 :=
  scan_sound 802412845 796884480 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(1273443708545,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_151 : safe 802412845 796884480 2 151 48 :=
  scan_sound 802412845 796884480 2 151 [(948587607977,0),(3,0),(5,0),(2288367688049,0),(3,0),(7,0),(95,0),(3,0),(3358675650761,0),(13,0),(3,0),(3249300009425,0),(5,0),(3,0),(858626797457,0),(4666055374145,0),(3,0),(5,0),(11,0),(3,0),(845,0),(1221993161657,0),(3,0),(95,0),(6271262084873,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(6598116643577,0),(3,0),(1503272061041,0),(1007213379425,0),(3,0),(5635936735913,0),(5,0),(3,0),(95,0),(2843438302553,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_247 : safe 802412845 796884480 2 247 22 :=
  scan_sound 802412845 796884480 2 247 [(13,0),(3,0),(6490246088225,0),(11,0),(3,0),(8258008204601,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(3130955473241,0),(3,0),(5,0),(95,0),(3,0),(4343938173257,0),(3968564988257,0),(3,0),(7,0),(17,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 802412845 796884480 2 := block (n:=118) (join z_2_1_1_1_12_55 (join z_2_1_1_1_12_151 z_2_1_1_1_12_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_55 : safe 802412845 796884480 3 55 48 :=
  scan_sound 802412845 796884480 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(344304148412221,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_151 : safe 802412845 796884480 3 151 48 :=
  scan_sound 802412845 796884480 3 151 [(1235,0),(3,0),(5,0),(2807459770853,0),(3,0),(7,0),(205,0),(3,0),(553119840264463,0),(13,0),(3,0),(205,0),(5,0),(3,0),(629280303239851,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1102384577808007,0),(1002936552655097,0),(3,0),(707097285634093,0),(1201538141898671,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(301067079227687,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(1441673476548329,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_247 : safe 802412845 796884480 3 247 22 :=
  scan_sound 802412845 796884480 3 247 [(13,0),(3,0),(1741580509388947,0),(11,0),(3,0),(1113762963652153,0),(7,0),(3,0),(222663780697327,0),(5,0),(3,0),(241320045913621,0),(1031204315745047,0),(3,0),(5,0),(1215869491530173,0),(3,0),(65,0),(2832558542064947,0),(3,0),(7,0),(17,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 802412845 796884480 3 := block (n:=118) (join z_2_1_1_1_13_55 (join z_2_1_1_1_13_151 z_2_1_1_1_13_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_55 : safe 802412845 796884480 4 55 48 :=
  scan_sound 802412845 796884480 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(1580213961471497,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_151 : safe 802412845 796884480 4 151 30 :=
  scan_sound 802412845 796884480 4 151 [(44876293523271449,0),(3,0),(5,0),(85618597621044713,0),(3,0),(7,0),(90177906927457001,0),(3,0),(26621610908280665,0),(13,0),(3,0),(121769523383223977,0),(5,0),(3,0),(138327056239372841,0),(6995510309797769,0),(3,0),(5,0),(11,0),(3,0),(150786881998771769,0),(61271071171369529,0),(3,0),(121437038822242889,0),(175828278839806937,0),(3,0),(7,0),(5,0),(3,0),(11,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 802412845 796884480 4 := block (n:=78) (join z_2_1_1_1_14_55 z_2_1_1_1_14_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_55 : safe 802412845 796884480 5 55 16 :=
  scan_sound 802412845 796884480 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 802412845 796884480 5 := block (n:=16) z_2_1_1_1_15_55 (by decide)
private lemma b_2_1_1_1_16 : barrier 802412845 796884480 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 802412845 796884480 [] := by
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
private lemma z_2_1_1_1_21_55 : safe 42527880785 42249634560 1 55 48 :=
  scan_sound 42527880785 42249634560 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_151 : safe 42527880785 42249634560 1 151 48 :=
  scan_sound 42527880785 42249634560 1 151 [(0,0),(3,0),(5,0),(704615953081,0),(3,0),(7,0),(205,0),(3,0),(606461589635,0),(13,0),(3,0),(1350610638569,0),(5,0),(3,0),(773701472567,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1566545410763,0),(1039550912437,0),(3,0),(1575452167409,0),(1617366721507,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(46750992427,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(836146581467,0),(1537739236549,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_247 : safe 42527880785 42249634560 1 247 30 :=
  scan_sound 42527880785 42249634560 1 247 [(13,0),(3,0),(1619483846735,0),(11,0),(3,0),(600233958005,0),(7,0),(3,0),(162244838051,0),(5,0),(3,0),(42714357257,0),(1663350784315,0),(3,0),(5,0),(1006602706657,0),(3,0),(125148958397,0),(466202898607,0),(3,0),(7,0),(17,0),(3,0),(2214624740369,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_21 : barrier 42527880785 42249634560 1 := block (n:=126) (join z_2_1_1_1_21_55 (join z_2_1_1_1_21_151 z_2_1_1_1_21_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_55 : safe 42527880785 42249634560 2 55 48 :=
  scan_sound 42527880785 42249634560 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_151 : safe 42527880785 42249634560 2 151 48 :=
  scan_sound 42527880785 42249634560 2 151 [(0,0),(3,0),(5,0),(36222919949773,0),(3,0),(7,0),(95,0),(3,0),(121486611572677,0),(13,0),(3,0),(211377355915693,0),(5,0),(3,0),(153453862125421,0),(211907315020381,0),(3,0),(5,0),(11,0),(3,0),(845,0),(235926820273141,0),(3,0),(95,0),(33342282361861,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(171374276217397,0),(3,0),(416896048234957,0),(1904989188349,0),(3,0),(347005372955173,0),(5,0),(3,0),(95,0),(377778279911701,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_247 : safe 42527880785 42249634560 2 247 30 :=
  scan_sound 42527880785 42249634560 2 247 [(13,0),(3,0),(73606460142013,0),(11,0),(3,0),(485787384306037,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(415501048597525,0),(3,0),(5,0),(95,0),(3,0),(381495610558021,0),(263481774384637,0),(3,0),(7,0),(17,0),(3,0),(467861958136189,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_22 : barrier 42527880785 42249634560 2 := block (n:=126) (join z_2_1_1_1_22_55 (join z_2_1_1_1_22_151 z_2_1_1_1_22_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_55 : safe 42527880785 42249634560 3 55 48 :=
  scan_sound 42527880785 42249634560 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_151 : safe 42527880785 42249634560 3 151 48 :=
  scan_sound 42527880785 42249634560 3 151 [(0,0),(3,0),(5,0),(22135130841462001,0),(3,0),(7,0),(205,0),(3,0),(1594764939021491,0),(13,0),(3,0),(205,0),(5,0),(3,0),(35459173045162847,0),(65,0),(3,0),(5,0),(11,0),(3,0),(20842013144644427,0),(21223442312746549,0),(3,0),(34136265984791321,0),(54131233130167507,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(77561716233197419,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(65010331038723685,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_247 : safe 42527880785 42249634560 3 247 26 :=
  scan_sound 42527880785 42249634560 3 247 [(13,0),(3,0),(40998503332695719,0),(11,0),(3,0),(83928126398979701,0),(7,0),(3,0),(10156911870188819,0),(5,0),(3,0),(39731891816727137,0),(91493826117672859,0),(3,0),(5,0),(114772717067263081,0),(3,0),(65,0),(100412939783408839,0),(3,0),(7,0),(17,0),(3,0),(138084872350237049,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_1_1_23 : barrier 42527880785 42249634560 3 := block (n:=122) (join z_2_1_1_1_23_55 (join z_2_1_1_1_23_151 z_2_1_1_1_23_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_24_55 : safe 42527880785 42249634560 4 55 21 :=
  scan_sound 42527880785 42249634560 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_24 : barrier 42527880785 42249634560 4 := block (n:=21) z_2_1_1_1_24_55 (by decide)
private lemma b_2_1_1_1_25 : barrier 42527880785 42249634560 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_1_26 : barrier 42527880785 42249634560 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_2 : certified 42527880785 42249634560 [] := by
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

private lemma row_2_1_1_1 : certified 15139865 14757120 [53] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase (fun _ => quick 58215499841 (by decide)) (takeCase (fun _ => quick 8930506309981 (by decide)) (takeCase (fun _ => quick 1242715799349641 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_55 : safe 32898926645 32691237120 1 55 48 :=
  scan_sound 32898926645 32691237120 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_151 : safe 32898926645 32691237120 1 151 48 :=
  scan_sound 32898926645 32691237120 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(205,0),(3,0),(547476599303,0),(13,0),(3,0),(168167289845,0),(5,0),(3,0),(316160948651,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1029128851631,0),(477246475729,0),(3,0),(330883588445,0),(1281879405031,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(971520658063,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(112043521151,0),(251970880417,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_247 : safe 32898926645 32691237120 1 247 35 :=
  scan_sound 32898926645 32691237120 1 247 [(13,0),(3,0),(1283258809571,0),(11,0),(3,0),(519998122385,0),(7,0),(3,0),(88692801959,0),(5,0),(3,0),(490384461461,0),(1493124711007,0),(3,0),(5,0),(262701927565,0),(3,0),(424489416761,0),(1298400160195,0),(3,0),(7,0),(17,0),(3,0),(693492810749,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(1000876925227,0),(3,0),(65,0),(1926582428185,0),(3,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 32898926645 32691237120 1 := block (n:=131) (join z_2_1_1_2_11_55 (join z_2_1_1_2_11_151 z_2_1_1_2_11_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_55 : safe 32898926645 32691237120 2 55 48 :=
  scan_sound 32898926645 32691237120 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_151 : safe 32898926645 32691237120 2 151 48 :=
  scan_sound 32898926645 32691237120 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(95,0),(3,0),(70566041213089,0),(13,0),(3,0),(118793633645161,0),(5,0),(3,0),(56523965553193,0),(212881163560537,0),(3,0),(5,0),(11,0),(3,0),(845,0),(38077262176273,0),(3,0),(95,0),(35870272934881,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(178565535636049,0),(3,0),(284627470673161,0),(215323567751545,0),(3,0),(252315570440065,0),(5,0),(3,0),(95,0),(77595283911601,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_247 : safe 32898926645 32691237120 2 247 35 :=
  scan_sound 32898926645 32691237120 2 247 [(13,0),(3,0),(56570121978169,0),(11,0),(3,0),(268342560778129,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(85069652759473,0),(3,0),(5,0),(95,0),(3,0),(320486086587169,0),(316044593027449,0),(3,0),(7,0),(17,0),(3,0),(318578963530489,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(102078059510569,0),(3,0),(95,0),(129301773587425,0),(3,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 32898926645 32691237120 2 := block (n:=131) (join z_2_1_1_2_12_55 (join z_2_1_1_2_12_151 z_2_1_1_2_12_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_55 : safe 32898926645 32691237120 3 55 48 :=
  scan_sound 32898926645 32691237120 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_151 : safe 32898926645 32691237120 3 151 48 :=
  scan_sound 32898926645 32691237120 3 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(205,0),(3,0),(5810232593247863,0),(13,0),(3,0),(205,0),(5,0),(3,0),(16574044255545011,0),(65,0),(3,0),(5,0),(11,0),(3,0),(45404882895136559,0),(4726385262478417,0),(3,0),(22545700011559013,0),(27754355924292631,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(32617875313408207,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(78653399580583105,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_247 : safe 32898926645 32691237120 3 247 35 :=
  scan_sound 32898926645 32691237120 3 247 [(13,0),(3,0),(13248190011619931,0),(11,0),(3,0),(65477505630316433,0),(7,0),(3,0),(100828698732834647,0),(5,0),(3,0),(90975208828100621,0),(72101373418101055,0),(3,0),(5,0),(92546972622559093,0),(3,0),(65,0),(81768945082516987,0),(3,0),(7,0),(17,0),(3,0),(148810734706888517,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(131466517264212457,0),(3,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 32898926645 32691237120 3 := block (n:=131) (join z_2_1_1_2_13_55 (join z_2_1_1_2_13_151 z_2_1_1_2_13_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_55 : safe 32898926645 32691237120 4 55 23 :=
  scan_sound 32898926645 32691237120 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 32898926645 32691237120 4 := block (n:=23) z_2_1_1_2_14_55 (by decide)
private lemma b_2_1_1_2_15 : barrier 32898926645 32691237120 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 32898926645 32691237120 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 32898926645 32691237120 [] := by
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

private lemma row_2_1_1_2 : certified 620734465 605393280 [53] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 296593214189 (by decide)) (takeCase (fun _ => quick 12546395566681 (by decide)) (takeCase (fun _ => quick 455268167083157 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 25450113065 24821475840 [53] := branch (takeCase (fun _ => quick 189785902121 (by decide)) (takeCase (fun _ => quick 835802801317 (by decide)) (takeCase (fun _ => quick 449099679655601 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 1043454635665 1017680860800 [53] := branch (takeCase (fun _ => quick 2154965791489 (by decide)) (takeCase (fun _ => quick 454256589890333 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 42781640062265 41724915644160 [53] := branch (takeCase (fun _ => quick 72819071761433 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_6 : certified 1754047242552865 1710721541761920 [53] := branch (takeCase (fun _ => quick 2037319761422449 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [41, 53] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_55 : safe 18455495435 18361546560 1 55 48 :=
  scan_sound 18455495435 18361546560 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_151 : safe 18455495435 18361546560 1 151 48 :=
  scan_sound 18455495435 18361546560 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(562918095203,0),(511790425177,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(549587978161,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(234990655937,0),(187266180895,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_247 : safe 18455495435 18361546560 1 247 48 :=
  scan_sound 18455495435 18361546560 1 247 [(13,0),(3,0),(647227440221,0),(11,0),(3,0),(692645874479,0),(7,0),(3,0),(875064991385,0),(5,0),(3,0),(115405840427,0),(426659775457,0),(3,0),(5,0),(965851591219,0),(3,0),(29948046599,0),(678943590013,0),(3,0),(7,0),(17,0),(3,0),(330728212547,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(707016229141,0),(3,0),(65,0),(256798640167,0),(3,0),(265,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(638134003501,0),(3,0),(5,0),(845,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_343 : safe 18455495435 18361546560 1 343 25 :=
  scan_sound 18455495435 18361546560 1 343 [(7,0),(3,0),(238050126269,0),(972094818427,0),(3,0),(1202182810895,0),(5,0),(3,0),(1043934046457,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(283876232851,0),(3,0),(13,0),(95,0),(3,0),(900507608657,0),(5,0),(3,0),(65,0),(17,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 18455495435 18361546560 1 := block (n:=169) (join (join z_2_1_2_1_11_55 z_2_1_2_1_11_151) (join z_2_1_2_1_11_247 z_2_1_2_1_11_343)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_55 : safe 18455495435 18361546560 2 55 48 :=
  scan_sound 18455495435 18361546560 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_151 : safe 18455495435 18361546560 2 151 48 :=
  scan_sound 18455495435 18361546560 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(95,0),(124542760099423,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(158302445950063,0),(3,0),(154806390297847,0),(21090973112647,0),(3,0),(145781882390911,0),(5,0),(3,0),(95,0),(31545914028175,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_247 : safe 18455495435 18361546560 2 247 48 :=
  scan_sound 18455495435 18361546560 2 247 [(13,0),(3,0),(74757891897607,0),(11,0),(3,0),(227260513306159,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(29080843758607,0),(3,0),(5,0),(95,0),(3,0),(243009372788191,0),(135787216753735,0),(3,0),(7,0),(17,0),(3,0),(79601741941255,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(51649338176599,0),(3,0),(95,0),(253268941565791,0),(3,0),(176491496804599,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(231589346958631,0),(3,0),(5,0),(384644901170959,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_343 : safe 18455495435 18361546560 2 343 25 :=
  scan_sound 18455495435 18361546560 2 343 [(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(207399624613087,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(258058976268487,0),(3,0),(328433829154351,0),(5,0),(3,0),(374777569659655,0),(17,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 18455495435 18361546560 2 := block (n:=169) (join (join z_2_1_2_1_12_55 z_2_1_2_1_12_151) (join z_2_1_2_1_12_247 z_2_1_2_1_12_343)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_55 : safe 18455495435 18361546560 3 55 48 :=
  scan_sound 18455495435 18361546560 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_151 : safe 18455495435 18361546560 3 151 48 :=
  scan_sound 18455495435 18361546560 3 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(27460312690789211,0),(28987468850087977,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1547251596728689,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(28450428969496063,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_247 : safe 18455495435 18361546560 3 247 48 :=
  scan_sound 18455495435 18361546560 3 247 [(13,0),(3,0),(53648503900977893,0),(11,0),(3,0),(10306948358187311,0),(7,0),(3,0),(17746019841048809,0),(5,0),(3,0),(51840538740100787,0),(49554432374451457,0),(3,0),(5,0),(77893969282886731,0),(3,0),(65,0),(83008296945836869,0),(3,0),(7,0),(17,0),(3,0),(12724660897692539,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(97678952940015319,0),(3,0),(3445,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(34002216584818645,0),(3,0),(5,0),(34645,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_343 : safe 18455495435 18361546560 3 343 12 :=
  scan_sound 18455495435 18361546560 3 343 [(7,0),(3,0),(75984820472825861,0),(88746696222795427,0),(3,0),(122233634957777999,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 18455495435 18361546560 3 := block (n:=156) (join (join z_2_1_2_1_13_55 z_2_1_2_1_13_151) (join z_2_1_2_1_13_247 z_2_1_2_1_13_343)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_55 : safe 18455495435 18361546560 4 55 29 :=
  scan_sound 18455495435 18361546560 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 18455495435 18361546560 4 := block (n:=29) z_2_1_2_1_14_55 (by decide)
private lemma b_2_1_2_1_15 : barrier 18455495435 18361546560 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 18455495435 18361546560 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 18455495435 18361546560 [] := by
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

private lemma row_2_1_2_1 : certified 348216895 340028640 [53] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 187751592851 (by decide)) (takeCase (fun _ => quick 809795297767 (by decide)) (takeCase (fun _ => quick 514840371154475 (by decide)) (capEnd (by decide))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_55 : safe 756675312835 753260588640 1 55 48 :=
  scan_sound 756675312835 753260588640 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_151 : safe 756675312835 753260588640 1 151 48 :=
  scan_sound 756675312835 753260588640 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(97957267529,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(25930443851737,0),(546973097927,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_247 : safe 756675312835 753260588640 1 247 48 :=
  scan_sound 756675312835 753260588640 1 247 [(13,0),(3,0),(2154144876949,0),(11,0),(3,0),(19928871439639,0),(7,0),(3,0),(24760219400689,0),(5,0),(3,0),(28784634975667,0),(5541885148409,0),(3,0),(5,0),(30272373423995,0),(3,0),(16248447137263,0),(20478573252533,0),(3,0),(7,0),(17,0),(3,0),(851981135371,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(31921073353997,0),(3,0),(65,0),(15938801252879,0),(3,0),(265,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(17765571072101,0),(3,0),(5,0),(845,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_343 : safe 756675312835 753260588640 1 343 48 :=
  scan_sound 756675312835 753260588640 1 343 [(7,0),(3,0),(32504822235637,0),(46342576838147,0),(3,0),(24936126063223,0),(5,0),(3,0),(18924675394897,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(7844007217115,0),(3,0),(13,0),(95,0),(3,0),(54244595845609,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(26200186594163,0),(3,0),(37552200351847,0),(13,0),(3,0),(11,0),(205,0),(3,0),(7,0),(5,0),(3,0),(293753445757,0),(58337438019467,0),(3,0),(5,0),(7,0),(3,0),(61038575340697,0),(7025676967367,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_11_439 : safe 756675312835 753260588640 1 439 2 :=
  scan_sound 756675312835 753260588640 1 439 [(41076552276257,0),(3,0)] (by decide)
private lemma b_2_1_2_2_11 : barrier 756675312835 753260588640 1 := block (n:=194) (join (join z_2_1_2_2_11_55 z_2_1_2_2_11_151) (join z_2_1_2_2_11_247 (join z_2_1_2_2_11_343 z_2_1_2_2_11_439))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_12_55 : safe 756675312835 753260588640 2 55 48 :=
  scan_sound 756675312835 753260588640 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_12_151 : safe 756675312835 753260588640 2 151 48 :=
  scan_sound 756675312835 753260588640 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(3411083253688535,0),(3,0),(4039458572037503,0),(2973990327022319,0),(3,0),(1719772689538151,0),(5,0),(3,0),(95,0),(7412370888012887,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_12_247 : safe 756675312835 753260588640 2 247 48 :=
  scan_sound 756675312835 753260588640 2 247 [(13,0),(3,0),(5874765339839471,0),(11,0),(3,0),(2081937400545047,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(3011544608994071,0),(3,0),(5,0),(95,0),(3,0),(2755601396792039,0),(7042284312059471,0),(3,0),(7,0),(17,0),(3,0),(3315651378900719,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(11440703822740127,0),(3,0),(95,0),(4288448165549159,0),(3,0),(276468560186591,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(12298794182861231,0),(3,0),(5,0),(15864766404559511,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_12_343 : safe 756675312835 753260588640 2 343 48 :=
  scan_sound 756675312835 753260588640 2 343 [(7,0),(3,0),(65,0),(95,0),(3,0),(95,0),(5,0),(3,0),(5620760271776807,0),(19,0),(3,0),(5,0),(65,0),(3,0),(7,0),(65,0),(3,0),(13,0),(4698730948708655,0),(3,0),(19202801409312503,0),(5,0),(3,0),(11141382111497903,0),(17,0),(3,0),(5,0),(23549292761532191,0),(3,0),(18289213401489719,0),(13,0),(3,0),(11,0),(8985101044373159,0),(3,0),(7,0),(5,0),(3,0),(65,0),(16819532865055919,0),(3,0),(5,0),(7,0),(3,0),(190781913894263,0),(8586848055794615,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_12_439 : safe 756675312835 753260588640 2 439 2 :=
  scan_sound 756675312835 753260588640 2 439 [(10797353838486407,0),(3,0)] (by decide)
private lemma b_2_1_2_2_12 : barrier 756675312835 753260588640 2 := block (n:=194) (join (join z_2_1_2_2_12_55 z_2_1_2_2_12_151) (join z_2_1_2_2_12_247 (join z_2_1_2_2_12_343 z_2_1_2_2_12_439))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_2_13_55 : safe 756675312835 753260588640 3 55 45 :=
  scan_sound 756675312835 753260588640 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)
private lemma b_2_1_2_2_13 : barrier 756675312835 753260588640 3 := block (n:=45) z_2_1_2_2_13_55 (by decide)
private lemma b_2_1_2_2_14 : barrier 756675312835 753260588640 4 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_2_15 : barrier 756675312835 753260588640 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_2_16 : barrier 756675312835 753260588640 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_2_1 : certified 756675312835 753260588640 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_2_1_2_2_11
  · exact b_2_1_2_2_12
  · exact b_2_1_2_2_13
  · exact b_2_1_2_2_14
  · exact b_2_1_2_2_15
  · exact b_2_1_2_2_16

private lemma row_2_1_2_2 : certified 14276892695 13949270160 [53] := branch (takeCase row_2_1_2_2_1 (takeCase (fun _ => quick 7703838127051 (by decide)) (takeCase (fun _ => quick 300762391941647 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 585352600495 571928172480 [53] := branch (takeCase (fun _ => quick 700285099327 (by decide)) (takeCase (fun _ => quick 237533903847587 (by decide)) (takeCase (fun _ => quick 1427836177292407 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_4 : certified 23999456620295 23449063167600 [53] := branch (takeCase (fun _ => quick 165555328032743 (by decide)) (takeCase (fun _ => quick 4171659220387291 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5 : certified 983977721432095 961411597967520 [53] := branch (takeCase (fun _ => quick 1768946335391503 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [41, 53] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 8008988585 7821273600 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_2 : certified 328368531985 320858438400 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3 : certified 13463109811385 13155382195200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 551987502266785 539370856224000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [41, 53] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 184206737455 179889907680 [53] := branch (takeCase (fun _ => quick 1561515441343 (by decide)) (takeCase (fun _ => quick 16457823520643 (by decide)) (takeCase (fun _ => quick 2307972881012983 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 7552476235655 7379769307920 [53] := branch (takeCase (fun _ => quick 19074700174919 (by decide)) (takeCase (fun _ => quick 685007554475803 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 309651525661855 302574824717760 [53] := branch (takeCase (fun _ => quick 2693331033049423 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [41, 53] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 4236754961465 4137468491520 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 173706953420065 169734719306880 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [41, 53] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 97445364113695 95161775919840 [53] := branch (takeCase (fun _ => quick 535289202894223 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [41, 53] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [41, 53] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 41, 53] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_55 : safe 15245844055 15180649344 1 55 48 :=
  scan_sound 15245844055 15180649344 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_151 : safe 15245844055 15180649344 1 151 48 :=
  scan_sound 15245844055 15180649344 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(13,0),(5,0),(3,0),(148975234861,0),(1456676242739,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_247 : safe 15245844055 15180649344 1 247 48 :=
  scan_sound 15245844055 15180649344 1 247 [(13,0),(3,0),(35890770841,0),(11,0),(3,0),(2427688582915,0),(7,0),(3,0),(341791190821,0),(5,0),(3,0),(400194955087,0),(866329153229,0),(3,0),(5,0),(3616360890551,0),(3,0),(3352569447547,0),(3525849325625,0),(3,0),(7,0),(17,0),(3,0),(829362158599,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(1852801982705,0),(3,0),(13,0),(3062971266587,0),(3,0),(53,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(4290272813609,0),(3,0),(5,0),(169,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_343 : safe 15245844055 15180649344 1 343 48 :=
  scan_sound 15245844055 15180649344 1 343 [(7,0),(3,0),(1310585506681,0),(305936863199,0),(3,0),(4459731833827,0),(5,0),(3,0),(1066342320133,0),(19,0),(3,0),(5,0),(23,0),(3,0),(7,0),(1639568142743,0),(3,0),(13,0),(95,0),(3,0),(228043692157,0),(5,0),(3,0),(65,0),(17,0),(3,0),(5,0),(1128470028239,0),(3,0),(5102266421587,0),(13,0),(3,0),(11,0),(205,0),(3,0),(7,0),(5,0),(3,0),(331924551457,0),(3886874568071,0),(3,0),(5,0),(7,0),(3,0),(2731862650093,0),(4612513228787,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_439 : safe 15245844055 15180649344 1 439 15 :=
  scan_sound 15245844055 15180649344 1 439 [(268667250965,0),(3,0),(1843246966105,0),(5,0),(3,0),(1142890753219,0),(11,0),(3,0),(5,0),(5217938814059,0),(3,0),(2952996070159,0),(5291437479053,0),(3,0),(13,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 15245844055 15180649344 1 := block (n:=207) (join (join z_2_2_1_1_11_55 z_2_2_1_1_11_151) (join z_2_2_1_1_11_247 (join z_2_2_1_1_11_343 z_2_2_1_1_11_439))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_55 : safe 15245844055 15180649344 2 55 48 :=
  scan_sound 15245844055 15180649344 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_151 : safe 15245844055 15180649344 2 151 48 :=
  scan_sound 15245844055 15180649344 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(61058584585571,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_247 : safe 15245844055 15180649344 2 247 48 :=
  scan_sound 15245844055 15180649344 2 247 [(13,0),(3,0),(21564890431355,0),(11,0),(3,0),(23934090556547,0),(7,0),(3,0),(13,0),(5,0),(3,0),(13,0),(665171860526435,0),(3,0),(5,0),(19,0),(3,0),(200805083157299,0),(769290469650107,0),(3,0),(7,0),(17,0),(3,0),(154257501648059,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(1335326955611339,0),(3,0),(19,0),(1477819178725235,0),(3,0),(289046497131563,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(63373781501915,0),(3,0),(5,0),(1130836796251811,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_343 : safe 15245844055 15180649344 2 343 48 :=
  scan_sound 15245844055 15180649344 2 343 [(7,0),(3,0),(13,0),(19,0),(3,0),(19,0),(5,0),(3,0),(1685832897203507,0),(19,0),(3,0),(5,0),(13,0),(3,0),(7,0),(13,0),(3,0),(13,0),(710400938062331,0),(3,0),(1316982450422915,0),(5,0),(3,0),(461737853396987,0),(17,0),(3,0),(5,0),(250871829499595,0),(3,0),(2399423872921379,0),(13,0),(3,0),(11,0),(542830868154035,0),(3,0),(7,0),(5,0),(3,0),(13,0),(412380393760571,0),(3,0),(5,0),(7,0),(3,0),(2346992490966563,0),(2391128088197987,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_439 : safe 15245844055 15180649344 2 439 15 :=
  scan_sound 15245844055 15180649344 2 439 [(2532237596439827,0),(3,0),(1447791255723515,0),(5,0),(3,0),(1607656098822275,0),(11,0),(3,0),(5,0),(1728093195040019,0),(3,0),(2856871476889547,0),(19,0),(3,0),(19,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 15245844055 15180649344 2 := block (n:=207) (join (join z_2_2_1_1_12_55 z_2_2_1_1_12_151) (join z_2_2_1_1_12_247 (join z_2_2_1_1_12_343 z_2_2_1_1_12_439))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_55 : safe 15245844055 15180649344 3 55 48 :=
  scan_sound 15245844055 15180649344 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_151 : safe 15245844055 15180649344 3 151 48 :=
  scan_sound 15245844055 15180649344 3 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(845,0),(158715765310349459,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_247 : safe 15245844055 15180649344 3 247 48 :=
  scan_sound 15245844055 15180649344 3 247 [(13,0),(3,0),(35117004487966081,0),(11,0),(3,0),(30191100549528067,0),(7,0),(3,0),(35617705120957237,0),(5,0),(3,0),(30143435889822775,0),(212234359858372973,0),(3,0),(5,0),(52248758872653551,0),(3,0),(13,0),(57540404058792545,0),(3,0),(7,0),(17,0),(3,0),(2269914905646943,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(13,0),(9767508174744203,0),(3,0),(3445,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(360379019909744561,0),(3,0),(5,0),(34645,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_343 : safe 15245844055 15180649344 3 343 21 :=
  scan_sound 15245844055 15180649344 3 343 [(7,0),(3,0),(24228906157646881,0),(47666762979629159,0),(3,0),(43204462534302883,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0),(67067183827584911,0),(3,0),(13,0),(95,0),(3,0),(162262185058799485,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 15245844055 15180649344 3 := block (n:=165) (join (join z_2_2_1_1_13_55 z_2_2_1_1_13_151) (join z_2_2_1_1_13_247 z_2_2_1_1_13_343)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_55 : safe 15245844055 15180649344 4 55 31 :=
  scan_sound 15245844055 15180649344 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 15245844055 15180649344 4 := block (n:=31) z_2_2_1_1_14_55 (by decide)
private lemma b_2_2_1_1_15 : barrier 15245844055 15180649344 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 15245844055 15180649344 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 15245844055 15180649344 [] := by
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

private lemma row_2_2_1_1 : certified 287657435 281123136 [53] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 395943232471 (by decide)) (takeCase (fun _ => quick 2987153091803 (by decide)) (takeCase (fun _ => quick 412102307803471 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 11793954835 11532741984 [53] := branch (takeCase (fun _ => quick 90298137739 (by decide)) (takeCase (fun _ => quick 2127427444895 (by decide)) (takeCase (fun _ => quick 255409210694371 (by decide)) (takeCase (fun _ => quick 81177612234164087 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_3 : certified 483552148235 472849114752 [53] := branch (takeCase (fun _ => quick 9466579108691 (by decide)) (takeCase (fun _ => quick 1309863602386279 (by decide)) (takeCase (fun _ => quick 6761547414047915 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_4 : certified 19825638077635 19386820398240 [53] := branch (takeCase (fun _ => quick 200495851986715 (by decide)) (takeCase (fun _ => quick 146586991235087 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 812851161183035 794859643021248 [53] := branch (takeCase (fun _ => quick 35135113531011107 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [41, 53] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 6616121005 6477545592 [53] := branch (takeCase (fun _ => quick 73268922901 (by decide)) (takeCase (fun _ => quick 2761305726065 (by decide)) (takeCase (fun _ => quick 14163616506973 (by decide)) (takeCase (fun _ => quick 10044315212006921 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_2 : certified 271260961205 265733596548 [53] := branch (takeCase (fun _ => quick 11164110281549 (by decide)) (takeCase (fun _ => quick 116852650950457 (by decide)) (takeCase (fun _ => quick 5267380055220917 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 11121699409405 10895231685744 [53] := branch (takeCase (fun _ => quick 482316793628389 (by decide)) (takeCase (fun _ => quick 8540066726798465 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 455989675785605 446704653342780 [53] := branch (takeCase (fun _ => quick 318611320495637 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [41, 53] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 152170783115 148995262080 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 6239002107715 6112353251520 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 255799086416315 250610030818560 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [41, 53] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 3499928011645 3426902741304 [53] := branch (takeCase (fun _ => quick 136436841466693 (by decide)) (takeCase (fun _ => quick 757139468537441 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 143497048477445 140584605315876 [53] := branch (takeCase (fun _ => quick 832626250808549 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [41, 53] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 80498344267835 78818774763456 [53] := branch (takeCase (fun _ => quick 169 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [41, 53] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6_1 : certified 1851461918160205 1812831831272952 [53] := branch (takeCase (fun _ => quick 68995418085215317 (by decide)) (capEnd (by decide)))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [41, 53] := branch (takeCase row_2_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [41, 53] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 41, 53] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 5465491265 5342077440 [53] := branch (takeCase (fun _ => quick 33618232145 (by decide)) (takeCase (fun _ => quick 995026743853 (by decide)) (takeCase (fun _ => quick 70271527357721 (by decide)) (takeCase (fun _ => quick 4288548643059157 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 224085141865 219152367360 [53] := branch (takeCase (fun _ => quick 1244868804841 (by decide)) (takeCase (fun _ => quick 118332686862437 (by decide)) (takeCase (fun _ => quick 2947671935145841 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 9187490816465 8985374254080 [53] := branch (takeCase (fun _ => quick 91716772799681 (by decide)) (takeCase (fun _ => quick 3472526276453341 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 376687123475065 368400471609600 [53] := branch (takeCase (fun _ => quick 1838174405125849 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [41, 53] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 125706299095 123090367680 [53] := branch (takeCase (fun _ => quick 652405411543 (by decide)) (takeCase (fun _ => quick 65897706189659 (by decide)) (takeCase (fun _ => quick 3725972742686287 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 5153958262895 5049635797920 [53] := branch (takeCase (fun _ => quick 13599170288063 (by decide)) (takeCase (fun _ => quick 127221581784835 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 211312288778695 207037998437760 [53] := branch (takeCase (fun _ => quick 421514587254247 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [41, 53] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 2891244879185 2831301043200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 118541040046585 116150754700800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [41, 53] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 66498632221255 65120146580160 [53] := branch (takeCase (fun _ => quick 491196459152743 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [41, 53] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5_1 : certified 1529468541088865 1497763593930240 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [41, 53] := branch (takeCase row_2_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [41, 53] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 41, 53] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 103844334035 101500209216 [53] := branch (takeCase (fun _ => quick 3794799002123 (by decide)) (takeCase (fun _ => quick 107638840570687 (by decide)) (takeCase (fun _ => quick 2777196019152035 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 4257617695435 4163925249504 [53] := branch (takeCase (fun _ => quick 55064998652755 (by decide)) (takeCase (fun _ => quick 9588044743771271 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 174562325512835 170723351901312 [53] := branch (takeCase (fun _ => quick 2814199956468827 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [41, 53] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 2388419682805 2338733987352 [53] := branch (takeCase (fun _ => quick 29843873088349 (by decide)) (takeCase (fun _ => quick 5716031813526065 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 97925206995005 95943777623988 [53] := branch (takeCase (fun _ => quick 4244845578879005 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [41, 53] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 54933652704515 53795110884480 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [41, 53] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_4_1 : certified 1263474012203845 1237291779518424 [53] := branch (takeCase (fun _ => quick 37460062666456909 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [41, 53] := branch (takeCase row_2_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [41, 53] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 41, 53] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1973042346665 1928504712960 [53] := branch (takeCase (fun _ => quick 4002276557225 (by decide)) (takeCase (fun _ => quick 325672606586149 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 80894736213265 79114610010240 [53] := branch (takeCase (fun _ => quick 254059512753793 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [41, 53] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 45379973973295 44435962761120 [53] := branch (takeCase (fun _ => quick 469291168254847 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2_2 : certified 1860578932905095 1822932472319280 [53] := branch (takeCase (fun _ => quick 14635553714447399 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [41, 53] := branch (takeCase row_2_5_2_1 (takeCase row_2_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3_1 : certified 1043739401385785 1022107497868800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [41, 53] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [41, 53] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 41, 53] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 37487804586635 36641590284096 [53] := branch (takeCase (fun _ => quick 131110936056659 (by decide)) (takeCase (fun _ => quick 101843971556710759 (by decide)) (capEnd (by decide))))

private lemma row_2_6_1_2 : certified 1536999988052035 1503177620464224 [53] := branch (takeCase (fun _ => quick 15408369285722203 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [41, 53] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 862219505492605 844283309462712 [53] := branch (takeCase (fun _ => quick 19853095786647637 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [41, 53] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [41, 53] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 41, 53] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 712268287146065 696190216135680 [53] := branch (takeCase (fun _ => quick 4582164763270721 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [41, 53] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [41, 53] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 41, 53] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [41, 53] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 41, 53] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [41, 53] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 41, 53] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 41, 53] := branch (capEnd (by decide))

private lemma row_2_11 : certified 98434268768995055 90008140042023840 [23, 41, 53] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 41, 53] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (takeCase row_2_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_55 : safe 10431366985 10363852800 1 55 48 :=
  scan_sound 10431366985 10363852800 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_151 : safe 10431366985 10363852800 1 151 48 :=
  scan_sound 10431366985 10363852800 1 151 [(0,0),(3,0),(5,0),(70661647169,0),(3,0),(7,0),(205,0),(3,0),(151029237979,0),(13,0),(3,0),(320766612721,0),(5,0),(3,0),(257905902127,0),(65,0),(3,0),(5,0),(11,0),(3,0),(381565567843,0),(122585563421,0),(3,0),(204038463289,0),(36166180667,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(57927877571,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(441892117747,0),(125537633453,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_247 : safe 10431366985 10363852800 1 247 31 :=
  scan_sound 10431366985 10363852800 1 247 [(13,0),(3,0),(143493513223,0),(11,0),(3,0),(291560569309,0),(7,0),(3,0),(115383161851,0),(5,0),(3,0),(60658960657,0),(184975253843,0),(3,0),(5,0),(50196951209,0),(3,0),(64176207973,0),(149182336871,0),(3,0),(7,0),(17,0),(3,0),(33491148121,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(557232281519,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 10431366985 10363852800 1 := block (n:=127) (join z_3_1_1_1_11_55 (join z_3_1_1_1_11_151 z_3_1_1_1_11_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_55 : safe 10431366985 10363852800 2 55 48 :=
  scan_sound 10431366985 10363852800 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_151 : safe 10431366985 10363852800 2 151 48 :=
  scan_sound 10431366985 10363852800 2 151 [(0,0),(3,0),(5,0),(11556726850037,0),(3,0),(7,0),(95,0),(3,0),(2250766485677,0),(13,0),(3,0),(23322979115477,0),(5,0),(3,0),(46844828020373,0),(34895613097733,0),(3,0),(5,0),(11,0),(3,0),(845,0),(29904152355677,0),(3,0),(95,0),(45899154719213,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(85840278764957,0),(3,0),(15926837333237,0),(48849793480613,0),(3,0),(84620316035597,0),(5,0),(3,0),(95,0),(75183151581053,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_247 : safe 10431366985 10363852800 2 247 31 :=
  scan_sound 10431366985 10363852800 2 247 [(13,0),(3,0),(79694313791333,0),(11,0),(3,0),(77461699439837,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(1811213230973,0),(3,0),(5,0),(95,0),(3,0),(18606847954733,0),(12791806675877,0),(3,0),(7,0),(17,0),(3,0),(32312400152357,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(39215892895637,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 10431366985 10363852800 2 := block (n:=127) (join z_3_1_1_1_12_55 (join z_3_1_1_1_12_151 z_3_1_1_1_12_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_55 : safe 10431366985 10363852800 3 55 48 :=
  scan_sound 10431366985 10363852800 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_151 : safe 10431366985 10363852800 3 151 48 :=
  scan_sound 10431366985 10363852800 3 151 [(0,0),(3,0),(5,0),(6457688802861881,0),(3,0),(7,0),(205,0),(3,0),(5356215099966091,0),(13,0),(3,0),(205,0),(5,0),(3,0),(1616366563121047,0),(65,0),(3,0),(5,0),(11,0),(3,0),(13676359506634723,0),(796561066669469,0),(3,0),(2125438302709921,0),(14157920318487467,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(22985961800842499,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(10985,0),(11820270953039693,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_247 : safe 10431366985 10363852800 3 247 31 :=
  scan_sound 10431366985 10363852800 3 247 [(13,0),(3,0),(19639663666981663,0),(11,0),(3,0),(13033984214101981,0),(7,0),(3,0),(247118788533739,0),(5,0),(3,0),(8895497953412137,0),(35849989932255923,0),(3,0),(5,0),(24269834039436401,0),(3,0),(65,0),(3876529437303359,0),(3,0),(7,0),(17,0),(3,0),(3678321975725569,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 10431366985 10363852800 3 := block (n:=127) (join z_3_1_1_1_13_55 (join z_3_1_1_1_13_151 z_3_1_1_1_13_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_55 : safe 10431366985 10363852800 4 55 36 :=
  scan_sound 10431366985 10363852800 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 10431366985 10363852800 4 := block (n:=36) z_3_1_1_1_14_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_15_55 : safe 10431366985 10363852800 5 55 1 :=
  scan_sound 10431366985 10363852800 5 55 [(5,0)] (by decide)
private lemma b_3_1_1_1_15 : barrier 10431366985 10363852800 5 := block (n:=1) z_3_1_1_1_15_55 (by decide)
private lemma b_3_1_1_1_16 : barrier 10431366985 10363852800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 10431366985 10363852800 [] := by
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

private lemma row_3_1_1_1 : certified 196818245 191923200 [53] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 59644440841 (by decide)) (takeCase (fun _ => quick 4763839352837 (by decide)) (takeCase (fun _ => quick 83219213259409 (by decide)) (takeCase (fun _ => quick 182316241767533 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_2 : certified 8069548045 7873420800 [53] := branch (takeCase (fun _ => quick 55803893653 (by decide)) (takeCase (fun _ => quick 3969999762401 (by decide)) (takeCase (fun _ => quick 195517186706557 (by decide)) (takeCase (fun _ => quick 6172578821795369 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_3 : certified 330851469845 322814822400 [53] := branch (takeCase (fun _ => quick 2663992539533 (by decide)) (takeCase (fun _ => quick 44793616563961 (by decide)) (takeCase (fun _ => quick 2421997748327477 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4 : certified 13564910263645 13235412288000 [53] := branch (takeCase (fun _ => quick 69266938712773 (by decide)) (takeCase (fun _ => quick 4054489615477841 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 556161320809445 542651908377600 [53] := branch (takeCase (fun _ => quick 4431578471080253 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [41, 53] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 4526819635 4422230400 [53] := branch (takeCase (fun _ => quick 8004776491 (by decide)) (takeCase (fun _ => quick 615975820127 (by decide)) (takeCase (fun _ => quick 26248481521219 (by decide)) (takeCase (fun _ => quick 5038411549566743 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 185599605035 181416737600 [53] := branch (takeCase (fun _ => quick 1276071883571 (by decide)) (takeCase (fun _ => quick 79509253189447 (by decide)) (takeCase (fun _ => quick 4491704086846859 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 7609583806435 7438191532800 [53] := branch (takeCase (fun _ => quick 41510510793211 (by decide)) (takeCase (fun _ => quick 1566087470806127 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 311992936063835 304965958136000 [53] := branch (takeCase (fun _ => quick 172626291765251 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [41, 53] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 104116851605 101719296000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 4268790915805 4172913024000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 175020427548005 171091855872000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [41, 53] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 2394687586915 2339551804800 [53] := branch (takeCase (fun _ => quick 7190674648699 (by decide)) (takeCase (fun _ => quick 1130077395343343 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 98182191063515 95977327611200 [53] := branch (takeCase (fun _ => quick 134772161645699 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [41, 53] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 55077814499045 53809699507200 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [41, 53] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_6_1 : certified 1266789733478035 1237623096662400 [53] := branch (takeCase (fun _ => quick 2255217411220171 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [41, 53] := branch (takeCase row_3_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [41, 53] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 41, 53] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 3739546655 3656136960 [53] := branch (takeCase (fun _ => quick 21343872335 (by decide)) (takeCase (fun _ => quick 2039382008563 (by decide)) (takeCase (fun _ => quick 20728392401543 (by decide)) (takeCase (fun _ => quick 341510404704331 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 153321412855 149988666240 [53] := branch (takeCase (fun _ => quick 961124070583 (by decide)) (takeCase (fun _ => quick 3008851821755 (by decide)) (takeCase (fun _ => quick 1906739863790383 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 6286177927055 6149622366720 [53] := branch (takeCase (fun _ => quick 8874559812575 (by decide)) (takeCase (fun _ => quick 585588287714371 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 257733295009255 252134604086400 [53] := branch (takeCase (fun _ => quick 28096311053767 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [41, 53] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 86009573065 84243489120 [53] := branch (takeCase (fun _ => quick 831069787465 (by decide)) (takeCase (fun _ => quick 45971298626885 (by decide)) (takeCase (fun _ => quick 888552790148881 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 3526392495665 3455988851280 [53] := branch (takeCase (fun _ => quick 30848807924129 (by decide)) (takeCase (fun _ => quick 118998576638653 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 144582092322265 141697548699840 [53] := branch (takeCase (fun _ => quick 335353106993017 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [41, 53] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 1978220180495 1937752588800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 81107027400295 79493993107200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [41, 53] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 45499064151385 44568461881440 [53] := branch (takeCase (fun _ => quick 455586282563449 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4_2 : certified 1865461630206785 1828368090993360 [53] := branch (takeCase (fun _ => quick 9723433803959825 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [41, 53] := branch (takeCase row_3_2_4_1 (takeCase row_3_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_5_1 : certified 1046478475481855 1025074775612160 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [41, 53] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [41, 53] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 41, 53] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 71051386445 69476198400 [53] := branch (takeCase (fun _ => quick 186194499413 (by decide)) (takeCase (fun _ => quick 9784188792481 (by decide)) (takeCase (fun _ => quick 1397986467744317 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 2913106844245 2850178329600 [53] := branch (takeCase (fun _ => quick 14166501829453 (by decide)) (takeCase (fun _ => quick 1043905798277561 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 119437380614045 116858965708800 [53] := branch (takeCase (fun _ => quick 653634962706053 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [41, 53] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1634181888235 1600847404800 [53] := branch (takeCase (fun _ => quick 16534670589811 (by decide)) (takeCase (fun _ => quick 437379562028807 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 67001457417635 65672859011200 [53] := branch (takeCase (fun _ => quick 94690407858491 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [41, 53] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 37586183429405 36822385152000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_3_3_3_2 : certified 1541033520605605 1510594514688000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [41, 53] := branch (takeCase row_3_3_3_1 (takeCase row_3_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4_1 : certified 864482218876315 846917753337600 [53] := branch (takeCase (fun _ => quick 6799965475859779 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [41, 53] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [41, 53] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 41, 53] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1349976342455 1320057365760 [53] := branch (takeCase (fun _ => quick 1275678874103 (by decide)) (takeCase (fun _ => quick 398427345096187 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 55349030040655 54153781933440 [53] := branch (takeCase (fun _ => quick 199598950505503 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [41, 53] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_4_2_1 : certified 31049455876465 30416321802720 [53] := branch (takeCase (fun _ => quick 196962108231457 (by decide)) (takeCase (fun _ => quick 6865294129168157 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_2 : certified 1273027690935065 1247793392049680 [53] := branch (takeCase (fun _ => quick 10738543751673113 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [41, 53] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 714137485158695 699630403852800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [41, 53] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [41, 53] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 41, 53] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 25649550506645 25081099545600 [53] := branch (takeCase (fun _ => quick 239175914487053 (by decide)) (takeCase (fun _ => quick 7334345788231801 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_2 : certified 1051631570772445 1028922250406400 [53] := branch (takeCase (fun _ => quick 9587163147672133 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [41, 53] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 589939661652835 577910335363200 [53] := branch (takeCase (fun _ => quick 4902358370914171 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [41, 53] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [41, 53] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 41, 53] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 487341459626255 476540900962560 [53] := branch (takeCase (fun _ => quick 994002258018911 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [41, 53] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [41, 53] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 41, 53] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [41, 53] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 41, 53] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [41, 53] := branch (capEnd (by decide))

private lemma row_3_8_2 : certified 98692588762848665 94378263678563760 [41, 53] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 41, 53] := branch (takeCase row_3_8_1 (takeCase row_3_8_2 (capEnd (by decide))))

private lemma row_3_9_1 : certified 81528660282353245 77823667699008000 [41, 53] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 41, 53] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 41, 53] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 41, 53] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 2558637185 2495082240 [53] := branch (takeCase (fun _ => quick 19480320017 (by decide)) (takeCase (fun _ => quick 27163794925 (by decide)) (takeCase (fun _ => quick 45728722707929 (by decide)) (takeCase (fun _ => quick 2923665131082133 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 104904124585 102357778560 [53] := branch (takeCase (fun _ => quick 893024294569 (by decide)) (takeCase (fun _ => quick 23633685947045 (by decide)) (takeCase (fun _ => quick 1685220576937009 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 4301069107985 4196728327680 [53] := branch (takeCase (fun _ => quick 27536541296513 (by decide)) (takeCase (fun _ => quick 185302297486237 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 176343833427385 172065920841600 [53] := branch (takeCase (fun _ => quick 1433158857031321 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [41, 53] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 58848655255 57490853280 [53] := branch (takeCase (fun _ => quick 582841175191 (by decide)) (takeCase (fun _ => quick 10545490790363 (by decide)) (takeCase (fun _ => quick 448082223315343 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 2412794865455 2358493814320 [53] := branch (takeCase (fun _ => quick 2119582767839 (by decide)) (takeCase (fun _ => quick 760516297607699 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 98924589483655 96699615216960 [53] := branch (takeCase (fun _ => quick 980439932932903 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [41, 53] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1353519070865 1322393587200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 55494281905465 54249622636800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [41, 53] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_4_1 : certified 31130938629895 30415156467360 [53] := branch (takeCase (fun _ => quick 73439165814823 (by decide)) (takeCase (fun _ => quick 1546360819004555 (by decide)) (capEnd (by decide))))

private lemma row_4_1_4_2 : certified 1276368483825695 1247745585553840 [53] := branch (takeCase (fun _ => quick 2057580238356911 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [41, 53] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 716011588487585 699548702711040 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [41, 53] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [41, 53] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 41, 53] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 48614106515 47531316672 [53] := branch (takeCase (fun _ => quick 1568554131275 (by decide)) (takeCase (fun _ => quick 47918742133951 (by decide)) (takeCase (fun _ => quick 1298626555421411 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 1993178367115 1949915681568 [53] := branch (takeCase (fun _ => quick 61938440172691 (by decide)) (takeCase (fun _ => quick 2474434342143047 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 81720313051715 79947674642304 [53] := branch (takeCase (fun _ => quick 356890092957851 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [41, 53] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 1118124449845 1095200754984 [53] := branch (takeCase (fun _ => quick 26623221327709 (by decide)) (takeCase (fun _ => quick 1171354588669361 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 45843102443645 44929307162796 [53] := branch (takeCase (fun _ => quick 25583290182437 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_3 : certified 1879567200189445 1842127669883088 [53] := branch (takeCase (fun _ => quick 31189896092280925 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [41, 53] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase row_4_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 25716862346435 25191597836160 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_2 : certified 1054391356203835 1033455311231040 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [41, 53] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 591487833968005 579408730703208 [53] := branch (takeCase (fun _ => quick 29645196074175421 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [41, 53] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [41, 53] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 41, 53] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 923668023785 903219770880 [53] := branch (takeCase (fun _ => quick 1108310053481 (by decide)) (takeCase (fun _ => quick 478969384807909 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 37870388975185 37053515838720 [53] := branch (takeCase (fun _ => quick 393299620358209 (by decide)) (takeCase (fun _ => quick 5355012118315613 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_3 : certified 1552685947982585 1519215654620160 [53] := branch (takeCase (fun _ => quick 16094727045026393 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [41, 53] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 21244364547055 20811688887360 [53] := branch (takeCase (fun _ => quick 181748515997311 (by decide)) (takeCase (fun _ => quick 8968476512557283 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2 : certified 871018946429255 853774760783840 [53] := branch (takeCase (fun _ => quick 8299769040268583 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [41, 53] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 488620384582265 478706478566400 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [41, 53] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [41, 53] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 41, 53] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 17549692451915 17161300400832 [53] := branch (takeCase (fun _ => quick 815497051993235 (by decide)) (takeCase (fun _ => quick 19089362637052903 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 719537390528515 704021918824608 [53] := branch (takeCase (fun _ => quick 4145957111228443 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [41, 53] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 403642926394045 395424963402504 [53] := branch (takeCase (fun _ => quick 15930551282213797 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [41, 53] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [41, 53] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 41, 53] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 333444156586385 326064832369920 [53] := branch (takeCase (fun _ => quick 3007566833659649 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [41, 53] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [41, 53] := branch (capEnd (by decide))

private lemma row_4_5_4 : certified 98951586663086495 94636759348190640 [41, 53] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 41, 53] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (takeCase row_4_5_4 (capEnd (by decide))))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [41, 53] := branch (capEnd (by decide))

private lemma row_4_6_3 : certified 81742615069506235 78177926859161280 [41, 53] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 41, 53] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (takeCase row_4_6_3 (capEnd (by decide)))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [41, 53] := branch (capEnd (by decide))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [41, 53] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 41, 53] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [41, 53] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 41, 53] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 41, 53] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 41, 53] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 33262283405 32436149760 [53] := branch (takeCase (fun _ => quick 260927159573 (by decide)) (takeCase (fun _ => quick 17521178427745 (by decide)) (takeCase (fun _ => quick 471128694780413 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 1363753619605 1330654429440 [53] := branch (takeCase (fun _ => quick 11172152625421 (by decide)) (takeCase (fun _ => quick 88470844035449 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 55913898403805 54557603896320 [53] := branch (takeCase (fun _ => quick 256741013826629 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [41, 53] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_5_1_2_1 : certified 765032518315 747382950720 [53] := branch (takeCase (fun _ => quick 6672319552435 (by decide)) (takeCase (fun _ => quick 216167510901191 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 31366333250915 30660495811680 [53] := branch (takeCase (fun _ => quick 248699080489211 (by decide)) (takeCase (fun _ => quick 5428476294575023 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_3 : certified 1286019663287515 1257098123111040 [53] := branch (takeCase (fun _ => quick 11330205012447235 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [41, 53] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 17595747921245 17191159372800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 721425664771045 705246847603200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [41, 53] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 404702202188635 395398017080640 [53] := branch (takeCase (fun _ => quick 947885553569923 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [41, 53] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [41, 53] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 41, 53] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 631983384695 617908652928 [53] := branch (takeCase (fun _ => quick 24374135061047 (by decide)) (takeCase (fun _ => quick 213533446716475 (by decide)) (takeCase (fun _ => quick 4418205128320943 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_2 : certified 25911318772495 25348966880832 [53] := branch (takeCase (fun _ => quick 1054970564143711 (by decide)) (takeCase (fun _ => quick 54984117820931267 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_3 : certified 1062364069672295 1039322354224896 [53] := branch (takeCase (fun _ => quick 18062316634975559 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [41, 53] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 14535617847985 14237645211216 [53] := branch (takeCase (fun _ => quick 200657672695201 (by decide)) (takeCase (fun _ => quick 4707581609831837 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 595960331767385 584082445212504 [53] := branch (takeCase (fun _ => quick 11646327020362649 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [41, 53] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 334319210503655 327491586051840 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [41, 53] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [41, 53] := branch (capEnd (by decide))

private lemma row_5_2_6 : certified 99211264248730985 94871532503284488 [41, 53] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 41, 53] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (takeCase row_5_2_6 (capEnd (by decide))))))))

private lemma row_5_3_1_1 : certified 12007684309205 11741886213120 [53] := branch (takeCase (fun _ => quick 29625727590605 (by decide)) (takeCase (fun _ => quick 1473124434131257 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 492315056677405 481696903457280 [53] := branch (takeCase (fun _ => quick 4771504133356549 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [41, 53] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 276176739111715 270552628160640 [53] := branch (takeCase (fun _ => quick 693472267376059 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [41, 53] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [41, 53] := branch (capEnd (by decide))

private lemma row_5_3_5 : certified 81957131335908205 78382961415682560 [41, 53] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 41, 53] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (takeCase row_5_3_5 (capEnd (by decide)))))))

private lemma row_5_4_1_1 : certified 228146001874895 223097459856768 [53] := branch (takeCase (fun _ => quick 5648065367896991 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [41, 53] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [41, 53] := branch (capEnd (by decide))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [41, 53] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 41, 53] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [41, 53] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 41, 53] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [41, 53] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 41, 53] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [41, 53] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 41, 53] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 41, 53] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 41, 53] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 432409684265 421670027520 [53] := branch (takeCase (fun _ => quick 940669385513 (by decide)) (takeCase (fun _ => quick 127029534390949 (by decide)) (takeCase (fun _ => quick 4115049581775281 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_2 : certified 17728797054865 17298510890880 [53] := branch (takeCase (fun _ => quick 125005057772545 (by decide)) (takeCase (fun _ => quick 3516436838028701 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 726880679249465 709248986288640 [53] := branch (takeCase (fun _ => quick 5223553338825497 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [41, 53] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 9945422738095 9715980217440 [53] := branch (takeCase (fun _ => quick 35730683128639 (by decide)) (takeCase (fun _ => quick 2134816716650531 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 407762332261895 398586521777360 [53] := branch (takeCase (fun _ => quick 3729390737275271 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [41, 53] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 228744722976185 223485114585600 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [41, 53] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [41, 53] := branch (capEnd (by decide))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [41, 53] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 41, 53] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 8215784001035 8032814024256 [53] := branch (takeCase (fun _ => quick 189042015249491 (by decide)) (takeCase (fun _ => quick 5639419462400167 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 336847144042435 329536632471264 [53] := branch (takeCase (fun _ => quick 2469705074839963 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [41, 53] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 188963032023805 185089423142232 [53] := branch (takeCase (fun _ => quick 950415915182005 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [41, 53] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [41, 53] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 41, 53] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 156099896019665 152644549962240 [53] := branch (takeCase (fun _ => quick 954432739180481 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [41, 53] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [41, 53] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 41, 53] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [41, 53] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 41, 53] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [41, 53] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 41, 53] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [41, 53] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 41, 53] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 41, 53] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 41, 53] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 5621325895445 5481710438400 [53] := branch (takeCase (fun _ => quick 24068263089293 (by decide)) (takeCase (fun _ => quick 885160811529721 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 230474361713245 224880644889600 [53] := branch (takeCase (fun _ => quick 1674311757952453 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [41, 53] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 129290495595235 126307744684800 [53] := branch (takeCase (fun _ => quick 1020358585479931 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [41, 53] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [41, 53] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 41, 53] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 106805192013455 104426583851520 [53] := branch (takeCase (fun _ => quick 353677259441375 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [41, 53] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [41, 53] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 41, 53] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1_1 : certified 2029298648255645 1984379178700800 [53] := branch (takeCase (fun _ => quick 17016267698663813 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [41, 53] := branch (takeCase row_7_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [41, 53] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 41, 53] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [41, 53] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 41, 53] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [41, 53] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 41, 53] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 41, 53] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 41, 53] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 73077236640785 71262235779840 [53] := branch (takeCase (fun _ => quick 537970186059905 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [41, 53] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2_1 : certified 1680776442738055 1642000682760480 [53] := branch (takeCase (fun _ => quick 859946688983335 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [41, 53] := branch (takeCase row_8_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [41, 53] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 41, 53] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1_1 : certified 1388467496174915 1357545591605952 [53] := branch (takeCase (fun _ => quick 32990848912483355 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [41, 53] := branch (takeCase row_8_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [41, 53] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 41, 53] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [41, 53] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 41, 53] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [41, 53] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 41, 53] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 41, 53] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 41, 53] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 950004076330205 926409065218560 [53] := branch (takeCase (fun _ => quick 5150605983964997 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [41, 53] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [41, 53] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 41, 53] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [41, 53] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 41, 53] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [41, 53] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 41, 53] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 41, 53] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 41, 53] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [41, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [41, 53] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 41, 53] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [41, 53] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 41, 53] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3_1 : certified 108740710493113465 103801930022565120 [41, 53] := branch (capEnd (by decide))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 41, 53] := branch (takeCase row_10_3_1 (capEnd (by decide)))

private lemma row_10_4 : certified 89829282581267645 82177125321328732 [23, 41, 53] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 41, 53] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (takeCase row_10_4 (capEnd (by decide))))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [41, 53] := branch (capEnd (by decide))

private lemma row_11_1_2 : certified 90065020602329435 85892273818209600 [41, 53] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 41, 53] := branch (takeCase row_11_1_1 (takeCase row_11_1_2 (capEnd (by decide))))

private lemma row_11_2_1 : certified 74401538758446055 71012563453319040 [41, 53] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 41, 53] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 41, 53] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 41, 53] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [41, 53] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 41, 53] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 41, 53] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 41, 53] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 41, 53] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 41, 53] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 41, 53] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 41, 53] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 41, 53, 57, 65, 69, 95, 115, 123, 159, 195, 205, 247, 265, 285, 299, 345, 437, 533, 615, 689, 741, 779, 795, 897, 943, 1007, 1219, 1235, 1311, 1495, 1599, 2067, 2173, 2185, 2337, 2665, 2829, 3021, 3445, 3657, 3705, 3895, 4485, 4715, 5035, 5681, 6095, 6519, 6555, 7995, 10127, 10335, 10865, 11685, 12259, 13091, 14145, 15105, 15847, 17043, 17917, 18285, 23161, 28249, 28405, 30381, 32595, 36777, 39273, 41287, 47541, 49979, 50635, 53751, 61295, 65455, 69483, 79235, 84747, 85215, 89585, 115805, 123861, 141245, 149937, 151905, 183885, 196365, 206435, 232921, 237705, 249895, 268755, 301093, 347415, 423735, 536731, 619305, 649727, 698763, 749685, 903279, 949601, 1164605, 1505465, 1610193, 1949181, 2683655, 2848803, 3248635, 3493815, 4516395, 4748005, 8050965, 9745905, 12344813, 14244015, 37034439, 61724065]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 185172195 39 31 180610845 0 0 coinsK := by decide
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
    let n := 15*13^d*19^e*23^f*41^g*53^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*41^g*53^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 41 g*geomSum 53 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 185172195 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 41)) (Nat.le_self_pow hh.ne' 53))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 55^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 55^8 ≤ m := by
      rw [show 55^8=55^7*55 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 185172195*55^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 55 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 55) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=41) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=53) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*41^g*53^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*41^g) (53^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (41^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 41),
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
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 185172195 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*41^(g-1)*53^(h-1)*m
  have en : 3*N*m = 185172195*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 41) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 53) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (37034439*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 185172195*M = 37034439*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (37034439*M) := (show Odd 37034439 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 53 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (41, 1, false), (53, 1, false)] 55 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*41^e5*53^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := caseK
