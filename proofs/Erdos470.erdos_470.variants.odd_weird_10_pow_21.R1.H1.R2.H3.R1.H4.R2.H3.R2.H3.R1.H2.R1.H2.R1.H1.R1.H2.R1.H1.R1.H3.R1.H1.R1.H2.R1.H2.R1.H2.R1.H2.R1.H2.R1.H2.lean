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
private lemma z_1_1_1_1_11_55 : safe 64734995 63866880 1 55 47 :=
  scan_sound 64734995 63866880 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(849362761,64),(3,0),(982639997,58),(5,0),(3,0),(531471071,50),(7,0),(3,0),(5,0),(1174503655,43),(3,0),(1241557883,40),(65,0),(3,0),(388344917,35),(36689731,33),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(676394233,25),(3,0),(1008715181,23),(7,0),(3,0),(115,0),(1721473141,21),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 64734995 63866880 1 := block (n:=47) z_1_1_1_1_11_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_55 : safe 64734995 63866880 2 55 47 :=
  scan_sound 64734995 63866880 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(82030994935,0),(7,0),(3,0),(5,0),(87645632071,0),(3,0),(111371849311,0),(130479488119,0),(3,0),(65,0),(60889262191,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(176235269767,0),(3,0),(191508298255,0),(7,0),(3,0),(14245856599,0),(65,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 64734995 63866880 2 := block (n:=47) z_1_1_1_1_12_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_55 : safe 64734995 63866880 3 55 47 :=
  scan_sound 64734995 63866880 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(3638842650601,0),(3,0),(3445,0),(5,0),(3,0),(594481678031,0),(7,0),(3,0),(5,0),(2001983281063,0),(3,0),(7768391298419,0),(65,0),(3,0),(4298694624893,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(351943831033,0),(3,0),(7350833611397,0),(7,0),(3,0),(115,0),(2342541359581,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 64734995 63866880 3 := block (n:=47) z_1_1_1_1_13_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_55 : safe 64734995 63866880 4 55 47 :=
  scan_sound 64734995 63866880 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(331748704294471,0),(3,0),(514311029984791,0),(5,0),(3,0),(737177087435623,0),(7,0),(3,0),(5,0),(911998568563975,0),(3,0),(1304594987246839,0),(1388213361506407,0),(3,0),(1148720574719671,0),(1602051720322327,0),(3,0),(232261649754439,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1218453936522631,0),(3,0),(2822607038597719,0),(7,0),(3,0),(3075021096446503,0),(2701945681038391,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 64734995 63866880 4 := block (n:=47) z_1_1_1_1_14_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_55 : safe 64734995 63866880 5 55 39 :=
  scan_sound 64734995 63866880 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(51034081678168511,0),(7,0),(3,0),(5,0),(53138475214106215,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(8511702305448211,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65,0),(3,0),(464866237817370269,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 64734995 63866880 5 := block (n:=39) z_1_1_1_1_15_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_55 : safe 64734995 63866880 6 55 6 :=
  scan_sound 64734995 63866880 6 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 64734995 63866880 6 := block (n:=6) z_1_1_1_1_16_55 (by decide)
private lemma row_1_1_1_1_1 : certified 64734995 63866880 [] := by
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
private lemma z_1_1_1_1_21_55 : safe 3430954735 3386127360 1 55 48 :=
  scan_sound 3430954735 3386127360 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5935516997,0),(3,0),(49873107241,0),(5,0),(3,0),(49935049027,0),(7,0),(3,0),(5,0),(59975594027,0),(3,0),(28794772207,0),(65,0),(3,0),(6103842721,0),(50775709847,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8896676405,0),(3,0),(24278752921,0),(7,0),(3,0),(115,0),(40011808577,0),(3,0),(11,0),(5,0),(3,0),(88868310367,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_151 : safe 3430954735 3386127360 1 151 1 :=
  scan_sound 3430954735 3386127360 1 151 [(95,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 3430954735 3386127360 1 := block (n:=49) (join z_1_1_1_1_21_55 z_1_1_1_1_21_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_55 : safe 3430954735 3386127360 2 55 48 :=
  scan_sound 3430954735 3386127360 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(3761780028155,0),(7,0),(3,0),(5,0),(3105836728331,0),(3,0),(4155861286595,0),(3719884895099,0),(3,0),(65,0),(5306017932947,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4413020537675,0),(3,0),(5215907097011,0),(7,0),(3,0),(687996145883,0),(65,0),(3,0),(11,0),(5,0),(3,0),(11996518474019,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_151 : safe 3430954735 3386127360 2 151 1 :=
  scan_sound 3430954735 3386127360 2 151 [(2669489105819,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 3430954735 3386127360 2 := block (n:=49) (join z_1_1_1_1_22_55 z_1_1_1_1_22_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_55 : safe 3430954735 3386127360 3 55 48 :=
  scan_sound 3430954735 3386127360 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(7372077125477,0),(3,0),(3445,0),(5,0),(3,0),(472673541157747,0),(7,0),(3,0),(5,0),(232097590541291,0),(3,0),(677501167131655,0),(65,0),(3,0),(784130158691881,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(792718183266101,0),(3,0),(980211887735569,0),(7,0),(3,0),(115,0),(1441672308144137,0),(3,0),(11,0),(5,0),(3,0),(563963607959767,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_151 : safe 3430954735 3386127360 3 151 1 :=
  scan_sound 3430954735 3386127360 3 151 [(1235,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 3430954735 3386127360 3 := block (n:=49) (join z_1_1_1_1_23_55 z_1_1_1_1_23_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_55 : safe 3430954735 3386127360 4 55 48 :=
  scan_sound 3430954735 3386127360 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(15336552320538635,0),(3,0),(29986705247805083,0),(5,0),(3,0),(23314168702229675,0),(7,0),(3,0),(5,0),(16323370271580107,0),(3,0),(42501765058912763,0),(37405949266232747,0),(3,0),(19068350521253051,0),(52884692731253147,0),(3,0),(87111981030169355,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(94530060744800843,0),(3,0),(28278171729768923,0),(7,0),(3,0),(78443386724398187,0),(131250487043521595,0),(3,0),(11,0),(5,0),(3,0),(244814610163726523,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_151 : safe 3430954735 3386127360 4 151 1 :=
  scan_sound 3430954735 3386127360 4 151 [(261709823732493803,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 3430954735 3386127360 4 := block (n:=49) (join z_1_1_1_1_24_55 z_1_1_1_1_24_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_25_55 : safe 3430954735 3386127360 5 55 7 :=
  scan_sound 3430954735 3386127360 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_1_1_1_1_25 : barrier 3430954735 3386127360 5 := block (n:=7) z_1_1_1_1_25_55 (by decide)
private lemma b_1_1_1_1_26 : barrier 3430954735 3386127360 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 3430954735 3386127360 [] := by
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

private lemma row_1_1_1_1 : certified 1221415 1182720 [53] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 11743471231 (by decide)) (takeCase (fun _ => quick 863804126819 (by decide)) (takeCase (fun _ => quick 37938542906167 (by decide)) (takeCase (fun _ => quick 2810847733712699 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_55 : safe 2783604785 2747727360 1 55 48 :=
  scan_sound 2783604785 2747727360 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(2463707227,0),(3,0),(43792620791,0),(5,0),(3,0),(7867580957,0),(7,0),(3,0),(5,0),(40961933365,0),(3,0),(47479480817,0),(65,0),(3,0),(56095602047,0),(15549467977,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2571053419,0),(3,0),(7862152583,0),(7,0),(3,0),(115,0),(28917045727,0),(3,0),(11,0),(5,0),(3,0),(494851457,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_151 : safe 2783604785 2747727360 1 151 2 :=
  scan_sound 2783604785 2747727360 1 151 [(95,0),(3,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 2783604785 2747727360 1 := block (n:=50) (join z_1_1_1_2_11_55 z_1_1_1_2_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_55 : safe 2783604785 2747727360 2 55 48 :=
  scan_sound 2783604785 2747727360 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(3757522206565,0),(7,0),(3,0),(5,0),(3823757437525,0),(3,0),(2988653523613,0),(1885757810917,0),(3,0),(65,0),(2369167643341,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(365961276181,0),(3,0),(7536895779757,0),(7,0),(3,0),(8804203128709,0),(65,0),(3,0),(11,0),(5,0),(3,0),(10300307449405,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_151 : safe 2783604785 2747727360 2 151 2 :=
  scan_sound 2783604785 2747727360 2 151 [(252772435141,0),(3,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 2783604785 2747727360 2 := block (n:=50) (join z_1_1_1_2_12_55 z_1_1_1_2_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_55 : safe 2783604785 2747727360 3 55 48 :=
  scan_sound 2783604785 2747727360 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(257025423815227,0),(3,0),(3445,0),(5,0),(3,0),(356102881813997,0),(7,0),(3,0),(5,0),(385340939582581,0),(3,0),(543060168412121,0),(65,0),(3,0),(195540764456951,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1022218355201131,0),(3,0),(1047685104644111,0),(7,0),(3,0),(115,0),(3652227060247,0),(3,0),(11,0),(5,0),(3,0),(237253892104457,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_151 : safe 2783604785 2747727360 3 151 2 :=
  scan_sound 2783604785 2747727360 3 151 [(1235,0),(3,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 2783604785 2747727360 3 := block (n:=50) (join z_1_1_1_2_13_55 z_1_1_1_2_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_55 : safe 2783604785 2747727360 4 55 48 :=
  scan_sound 2783604785 2747727360 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(10242636238600789,0),(3,0),(24898909262330821,0),(5,0),(3,0),(25975332076126645,0),(7,0),(3,0),(5,0),(25763463976822933,0),(3,0),(20072677695629413,0),(7197419166208693,0),(3,0),(28137095235656101,0),(34379962000025797,0),(3,0),(83168448733791061,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65309547894802453,0),(3,0),(96335666505216133,0),(7,0),(3,0),(144448919733797365,0),(41227371032068645,0),(3,0),(11,0),(5,0),(3,0),(228965436333062053,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_151 : safe 2783604785 2747727360 4 151 2 :=
  scan_sound 2783604785 2747727360 4 151 [(225227833475385973,0),(3,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 2783604785 2747727360 4 := block (n:=50) (join z_1_1_1_2_14_55 z_1_1_1_2_14_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_55 : safe 2783604785 2747727360 5 55 8 :=
  scan_sound 2783604785 2747727360 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 2783604785 2747727360 5 := block (n:=8) z_1_1_1_2_15_55 (by decide)
private lemma b_1_1_1_2_16 : barrier 2783604785 2747727360 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 2783604785 2747727360 [] := by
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

private lemma row_1_1_1_2 : certified 52520845 50883840 [53] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 24911041121 (by decide)) (takeCase (fun _ => quick 96778727677 (by decide)) (takeCase (fun _ => quick 5977466539433 (by decide)) (takeCase (fun _ => quick 2155435191025957 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 2258396335 2188032000 [53] := branch (takeCase (fun _ => quick 11511465151 (by decide)) (takeCase (fun _ => quick 87977922467 (by decide)) (takeCase (fun _ => quick 60062915429239 (by decide)) (takeCase (fun _ => quick 807910209559163 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 97111042405 94085402880 [53] := branch (takeCase (fun _ => quick 1001659008445 (by decide)) (takeCase (fun _ => quick 52656309265001 (by decide)) (takeCase (fun _ => quick 2181832087275493 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 4175774823415 4045672350720 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 179558317406845 173963911107840 [53] := branch (takeCase (fun _ => quick 713211337635493 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [43, 53] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_55 : safe 1488904885 1471599360 1 55 48 :=
  scan_sound 1488904885 1471599360 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(14422312057,0),(7,0),(3,0),(5,0),(18603422129,0),(3,0),(10156055101,0),(65,0),(3,0),(23383832179,0),(4593531317,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(32957320559,0),(3,0),(28832547547,0),(7,0),(3,0),(115,0),(14909086547,0),(3,0),(11,0),(5,0),(3,0),(7962820237,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_151 : safe 1488904885 1471599360 1 151 11 :=
  scan_sound 1488904885 1471599360 1 151 [(95,0),(3,0),(5,0),(9240506117,0),(3,0),(7,0),(34872739259,0),(3,0),(32493606535,0),(13,0),(3,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1488904885 1471599360 1 := block (n:=59) (join z_1_1_2_1_11_55 z_1_1_2_1_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_55 : safe 1488904885 1471599360 2 55 48 :=
  scan_sound 1488904885 1471599360 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(628468835873,0),(7,0),(3,0),(5,0),(1786419091025,0),(3,0),(647604273401,0),(156644537249,0),(3,0),(65,0),(3330668420969,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1855130546705,0),(3,0),(785443047113,0),(7,0),(3,0),(915017935553,0),(65,0),(3,0),(11,0),(5,0),(3,0),(3311963850521,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_151 : safe 1488904885 1471599360 2 151 11 :=
  scan_sound 1488904885 1471599360 2 151 [(4441998383873,0),(3,0),(5,0),(3310244462729,0),(3,0),(7,0),(95,0),(3,0),(837092247329,0),(13,0),(3,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1488904885 1471599360 2 := block (n:=59) (join z_1_1_2_1_12_55 z_1_1_2_1_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_55 : safe 1488904885 1471599360 3 55 48 :=
  scan_sound 1488904885 1471599360 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(171461565142537,0),(7,0),(3,0),(5,0),(214804141688561,0),(3,0),(279687023302405,0),(65,0),(3,0),(254604101156491,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(190689831418991,0),(3,0),(169745500780483,0),(7,0),(3,0),(115,0),(154275850945067,0),(3,0),(11,0),(5,0),(3,0),(269705869381237,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_151 : safe 1488904885 1471599360 3 151 11 :=
  scan_sound 1488904885 1471599360 3 151 [(1235,0),(3,0),(5,0),(57104496645341,0),(3,0),(7,0),(487297316745059,0),(3,0),(825796683846391,0),(13,0),(3,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1488904885 1471599360 3 := block (n:=59) (join z_1_1_2_1_13_55 z_1_1_2_1_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_55 : safe 1488904885 1471599360 4 55 48 :=
  scan_sound 1488904885 1471599360 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(1230236895013169,0),(7,0),(3,0),(5,0),(2962382490090641,0),(3,0),(309655296734753,0),(3863309272826417,0),(3,0),(8969025749242721,0),(17268376934170625,0),(3,0),(4041320870806865,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(30014628839314961,0),(3,0),(78120388380110273,0),(7,0),(3,0),(82077773730512753,0),(71708045281012961,0),(3,0),(11,0),(5,0),(3,0),(34620230144495969,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_151 : safe 1488904885 1471599360 4 151 11 :=
  scan_sound 1488904885 1471599360 4 151 [(128614183335600113,0),(3,0),(5,0),(117963778946661953,0),(3,0),(7,0),(158064700102318913,0),(3,0),(11298080245709105,0),(13,0),(3,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1488904885 1471599360 4 := block (n:=59) (join z_1_1_2_1_14_55 z_1_1_2_1_14_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_55 : safe 1488904885 1471599360 5 55 12 :=
  scan_sound 1488904885 1471599360 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1488904885 1471599360 5 := block (n:=12) z_1_1_2_1_15_55 (by decide)
private lemma b_1_1_2_1_16 : barrier 1488904885 1471599360 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1488904885 1471599360 [] := by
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

private lemma row_1_1_2_1 : certified 28092545 27251840 [53] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 1415082477 (by decide)) (takeCase (fun _ => quick 618107480537 (by decide)) (takeCase (fun _ => quick 43253738979733 (by decide)) (takeCase (fun _ => quick 891895966359521 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_2 : certified 1207979435 1172448480 [53] := branch (takeCase (fun _ => quick 7388096627 (by decide)) (takeCase (fun _ => quick 190098173479 (by decide)) (takeCase (fun _ => quick 26574910541579 (by decide)) (takeCase (fun _ => quick 434981035478719 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 51943115705 50415904000 [53] := branch (takeCase (fun _ => quick 31323210137 (by decide)) (takeCase (fun _ => quick 24325789062229 (by decide)) (takeCase (fun _ => quick 249094234789793 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 2233553975315 2167884491360 [53] := branch (takeCase (fun _ => quick 12754283787275 (by decide)) (takeCase (fun _ => quick 974741538863103 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 96042820938545 93219033747840 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [43, 53] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_3_1 : certified 646128535 626841600 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 27783527005 26968435200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 1194691661215 1159656960000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 51371741432245 49865263526400 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [43, 53] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 14860956305 14417406080 [53] := branch (takeCase (fun _ => quick 30126596609 (by decide)) (takeCase (fun _ => quick 3815577291037 (by decide)) (takeCase (fun _ => quick 408110807445833 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 639021121115 620276129760 [53] := branch (takeCase (fun _ => quick 2922447398147 (by decide)) (takeCase (fun _ => quick 75251332760983 (by decide)) (takeCase (fun _ => quick 3366195477274331 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_3 : certified 27477908207945 26672201248000 [53] := branch (takeCase (fun _ => quick 134544852978953 (by decide)) (takeCase (fun _ => quick 4927636029936901 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_4 : certified 1181550052941635 1146904981332320 [53] := branch (takeCase (fun _ => quick 3686801484263195 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [43, 53] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 341801995015 331600389120 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2 : certified 14697485785645 14266353104640 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 631991888782735 613460719872000 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [43, 53] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 7861445885345 7626808999040 [53] := branch (takeCase (fun _ => quick 54197027036657 (by decide)) (takeCase (fun _ => quick 3711796138178893 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 338042173069835 328126123526880 [53] := branch (takeCase (fun _ => quick 1003408586552723 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [43, 53] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 180813255362935 175416607027200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [43, 53] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [43, 53] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 43, 53] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_55 : safe 1229964905 1216664064 1 55 48 :=
  scan_sound 1229964905 1216664064 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(104207520349,0),(3,0),(10625565689,0),(13,0),(3,0),(70339890935,0),(9109011985,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(89105034047,0),(7,0),(3,0),(23,0),(21620465239,0),(3,0),(11,0),(5,0),(3,0),(17393146889,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_151 : safe 1229964905 1216664064 1 151 17 :=
  scan_sound 1229964905 1216664064 1 151 [(19,0),(3,0),(5,0),(43087494433,0),(3,0),(7,0),(25662426271,0),(3,0),(58181818235,0),(13,0),(3,0),(105449395409,0),(5,0),(3,0),(2161919567,0),(13,0),(3,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1229964905 1216664064 1 := block (n:=65) (join z_1_2_1_1_11_55 z_1_2_1_1_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_55 : safe 1229964905 1216664064 2 55 48 :=
  scan_sound 1229964905 1216664064 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(8001844646269,0),(3,0),(12028588218373,0),(11868836744845,0),(3,0),(13,0),(2189844480949,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(8546314963861,0),(7,0),(3,0),(817422131245,0),(13,0),(3,0),(11,0),(5,0),(3,0),(18793118141605,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_151 : safe 1229964905 1216664064 2 151 17 :=
  scan_sound 1229964905 1216664064 2 151 [(27487078853485,0),(3,0),(5,0),(11356973290837,0),(3,0),(7,0),(19,0),(3,0),(27378021864205,0),(13,0),(3,0),(1077343165237,0),(5,0),(3,0),(8542203674101,0),(5939315405413,0),(3,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1229964905 1216664064 2 := block (n:=65) (join z_1_2_1_1_12_55 z_1_2_1_1_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_55 : safe 1229964905 1216664064 3 55 48 :=
  scan_sound 1229964905 1216664064 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(162722420069533,0),(3,0),(762251835713825,0),(65,0),(3,0),(28201009455407,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(453473148130823,0),(7,0),(3,0),(115,0),(264635629784143,0),(3,0),(11,0),(5,0),(3,0),(273647920377809,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_151 : safe 1229964905 1216664064 3 151 17 :=
  scan_sound 1229964905 1216664064 3 151 [(247,0),(3,0),(5,0),(233296438712857,0),(3,0),(7,0),(774417761713447,0),(3,0),(452258202180395,0),(13,0),(3,0),(1104082878408617,0),(5,0),(3,0),(1240248906593975,0),(13,0),(3,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1229964905 1216664064 3 := block (n:=65) (join z_1_2_1_1_13_55 z_1_2_1_1_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_55 : safe 1229964905 1216664064 4 55 48 :=
  scan_sound 1229964905 1216664064 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(40023865830281149,0),(3,0),(18905982629913613,0),(134703716534282461,0),(3,0),(100244817676589389,0),(117674421949559149,0),(3,0),(34240651478795389,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(62774826971332909,0),(7,0),(3,0),(64635414255517213,0),(260760968522758093,0),(3,0),(11,0),(5,0),(3,0),(169773527777926477,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_151 : safe 1229964905 1216664064 4 151 17 :=
  scan_sound 1229964905 1216664064 4 151 [(93107261520236701,0),(3,0),(5,0),(464073971509337773,0),(3,0),(7,0),(828945785309124013,0),(3,0),(627181501007400925,0),(13,0),(3,0),(697486236663836269,0),(5,0),(3,0),(205552876456134637,0),(23545954768080589,0),(3,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1229964905 1216664064 4 := block (n:=65) (join z_1_2_1_1_14_55 z_1_2_1_1_14_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_55 : safe 1229964905 1216664064 5 55 13 :=
  scan_sound 1229964905 1216664064 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1229964905 1216664064 5 := block (n:=13) z_1_2_1_1_15_55 (by decide)
private lemma b_1_2_1_1_16 : barrier 1229964905 1216664064 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1229964905 1216664064 [] := by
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

private lemma row_1_2_1_1 : certified 23206885 22530816 [53] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 22398074345 (by decide)) (takeCase (fun _ => quick 255270790501 (by decide)) (takeCase (fun _ => quick 140918681679473 (by decide)) (takeCase (fun _ => quick 8932878235929805 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 997896055 969337152 [53] := branch (takeCase (fun _ => quick 10041371191 (by decide)) (takeCase (fun _ => quick 1322785990907 (by decide)) (takeCase (fun _ => quick 29361581343919 (by decide)) (takeCase (fun _ => quick 13237311500243 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 42909530365 41682009600 [53] := branch (takeCase (fun _ => quick 312345149989 (by decide)) (takeCase (fun _ => quick 5968937327153 (by decide)) (takeCase (fun _ => quick 944153042410381 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 1845109805695 1792326924864 [53] := branch (takeCase (fun _ => quick 35055459884527 (by decide)) (takeCase (fun _ => quick 779681103793427 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 79339721644885 77070058281216 [53] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [43, 53] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_2_1 : certified 533758355 519147552 [53] := branch (takeCase (fun _ => quick 1416499979 (by decide)) (takeCase (fun _ => quick 716029152991 (by decide)) (takeCase (fun _ => quick 9251838624227 (by decide)) (takeCase (fun _ => quick 370820300576599 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 22951609265 22335143544 [53] := branch (takeCase (fun _ => quick 1040208720977 (by decide)) (takeCase (fun _ => quick 5301255901093 (by decide)) (takeCase (fun _ => quick 591863752045289 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 986919198395 960422971200 [53] := branch (takeCase (fun _ => quick 5086915083683 (by decide)) (takeCase (fun _ => quick 474186127777591 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 42437525530985 41298199560408 [53] := branch (takeCase (fun _ => quick 1049334056156777 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_5 : certified 1824813597832355 1775822592896352 [53] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [43, 53] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 12276442165 11941332480 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_3_2 : certified 527887013095 513748690560 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_3 : certified 22699141563085 22091465088000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4 : certified 976063087212655 949933270177920 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [43, 53] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 282358169795 274651585824 [53] := branch (takeCase (fun _ => quick 5146095505115 (by decide)) (takeCase (fun _ => quick 545057663470351 (by decide)) (takeCase (fun _ => quick 668577319129523 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 12141401301185 11816260271928 [53] := branch (takeCase (fun _ => quick 487416623670737 (by decide)) (takeCase (fun _ => quick 30029854924897957 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 522080255950955 508105433774400 [53] := branch (takeCase (fun _ => quick 996339214339187 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [43, 53] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 6494237905285 6316987412736 [53] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 279252229927255 271774026643392 [53] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [43, 53] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 149367471821555 145290711431712 [53] := branch (takeCase (fun _ => quick 2529212885489195 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [43, 53] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [43, 53] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 43, 53] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_55 : safe 23369333195 23119810560 1 55 48 :=
  scan_sound 23369333195 23119810560 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(124783568335,0),(3,0),(363583964483,0),(65,0),(3,0),(358494046733,0),(21196829131,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(440684336401,0),(3,0),(140330890661,0),(7,0),(3,0),(115,0),(270108242221,0),(3,0),(11,0),(5,0),(3,0),(303805787891,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_151 : safe 23369333195 23119810560 1 151 18 :=
  scan_sound 23369333195 23119810560 1 151 [(95,0),(3,0),(5,0),(725922875515,0),(3,0),(7,0),(58655380165,0),(3,0),(347314096121,0),(13,0),(3,0),(662260153355,0),(5,0),(3,0),(497002817621,0),(11765,0),(3,0),(5,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 23369333195 23119810560 1 := block (n:=66) (join z_1_3_1_1_11_55 z_1_3_1_1_11_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_55 : safe 23369333195 23119810560 2 55 48 :=
  scan_sound 23369333195 23119810560 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(42107419108399,0),(3,0),(14186573529223,0),(26408434248415,0),(3,0),(65,0),(6856554579991,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(36377813295727,0),(3,0),(58011993880759,0),(7,0),(3,0),(77379033755839,0),(65,0),(3,0),(11,0),(5,0),(3,0),(96675928606567,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_151 : safe 23369333195 23119810560 2 151 18 :=
  scan_sound 23369333195 23119810560 2 151 [(97461671163007,0),(3,0),(5,0),(52005583816183,0),(3,0),(7,0),(95,0),(3,0),(36670902236767,0),(13,0),(3,0),(118725712461463,0),(5,0),(3,0),(129347112122071,0),(905,0),(3,0),(5,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 23369333195 23119810560 2 := block (n:=66) (join z_1_3_1_1_12_55 z_1_3_1_1_12_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_55 : safe 23369333195 23119810560 3 55 48 :=
  scan_sound 23369333195 23119810560 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(259836512468623,0),(3,0),(3954270431363195,0),(65,0),(3,0),(1297260292417013,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(7546970241967633,0),(3,0),(6970935864277181,0),(7,0),(3,0),(115,0),(2018820780765781,0),(3,0),(11,0),(5,0),(3,0),(15307571444071691,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_151 : safe 23369333195 23119810560 3 151 18 :=
  scan_sound 23369333195 23119810560 3 151 [(1235,0),(3,0),(5,0),(10979721172953763,0),(3,0),(7,0),(14884183630416157,0),(3,0),(5592522069732233,0),(13,0),(3,0),(10833007883370707,0),(5,0),(3,0),(7749959206619981,0),(11765,0),(3,0),(5,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 23369333195 23119810560 3 := block (n:=66) (join z_1_3_1_1_13_55 z_1_3_1_1_13_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_55 : safe 23369333195 23119810560 4 55 27 :=
  scan_sound 23369333195 23119810560 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(100715659711149295,0),(3,0),(340123333053357919,0),(410523180139311439,0),(3,0),(597909333816724255,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 23369333195 23119810560 4 := block (n:=27) z_1_3_1_1_14_55 (by decide)
private lemma b_1_3_1_1_15 : barrier 23369333195 23119810560 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 23369333195 23119810560 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 23369333195 23119810560 [] := by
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

private lemma row_1_3_1_1 : certified 440930815 428144640 [53] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 129566538131 (by decide)) (takeCase (fun _ => quick 3570261181351 (by decide)) (takeCase (fun _ => quick 614162830235627 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 18960025045 18419950080 [53] := branch (takeCase (fun _ => quick 158132349901 (by decide)) (takeCase (fun _ => quick 7695224291897 (by decide)) (takeCase (fun _ => quick 502702529720437 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 815281076935 792067584000 [53] := branch (takeCase (fun _ => quick 4495895791591 (by decide)) (takeCase (fun _ => quick 332023913538347 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 35057086308205 34058915842560 [53] := branch (takeCase (fun _ => quick 1711323895093 (by decide)) (takeCase (fun _ => quick 8292157316791553 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_5 : certified 1507454711252815 1464533390960640 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [43, 53] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 10141408745 9865166080 [53] := branch (takeCase (fun _ => quick 36992333417 (by decide)) (takeCase (fun _ => quick 3936117466597 (by decide)) (takeCase (fun _ => quick 75172898991857 (by decide)) (takeCase (fun _ => quick 3993906909723469 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_2 : certified 436080576035 424426349760 [53] := branch (takeCase (fun _ => quick 1090569034811 (by decide)) (takeCase (fun _ => quick 56663075965231 (by decide)) (takeCase (fun _ => quick 4363287902079059 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3 : certified 18751464769505 18250557248000 [53] := branch (takeCase (fun _ => quick 55876102999217 (by decide)) (takeCase (fun _ => quick 159042108837389 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 806312985088715 784774185872320 [53] := branch (takeCase (fun _ => quick 4000960441187987 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [43, 53] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 233252401135 226916659200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 10029853248805 9762573542400 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 431283689698615 419795819520000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [43, 53] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 5364805226105 5219101000960 [53] := branch (takeCase (fun _ => quick 41449462972121 (by decide)) (takeCase (fun _ => quick 1718004157700245 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 230686624722515 224539958973120 [53] := branch (takeCase (fun _ => quick 1567124568854027 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [43, 53] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 123390520200415 120039340861440 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [43, 53] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [43, 53] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 43, 53] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 8377685485 8134807296 [53] := branch (takeCase (fun _ => quick 250633623733 (by decide)) (takeCase (fun _ => quick 11445184246145 (by decide)) (takeCase (fun _ => quick 235108814518429 (by decide)) (takeCase (fun _ => quick 35561310951499721 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_2 : certified 360240475855 349981595712 [53] := branch (takeCase (fun _ => quick 5096549818783 (by decide)) (takeCase (fun _ => quick 49985047272131 (by decide)) (takeCase (fun _ => quick 4411510234657111 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3 : certified 15490340461765 15049393497600 [53] := branch (takeCase (fun _ => quick 59628836175709 (by decide)) (takeCase (fun _ => quick 5851704572441993 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 666084639855895 647124105278784 [53] := branch (takeCase (fun _ => quick 22191252945593623 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [43, 53] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 192686766155 187439518112 [53] := branch (takeCase (fun _ => quick 5376952009427 (by decide)) (takeCase (fun _ => quick 343982235766599 (by decide)) (takeCase (fun _ => quick 330891451200491 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 8285530944665 8064159267864 [53] := branch (takeCase (fun _ => quick 275969045065817 (by decide)) (takeCase (fun _ => quick 14728992400698061 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 356277830620595 346763108507200 [53] := branch (takeCase (fun _ => quick 1372349094958763 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [43, 53] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 4431795621565 4311447866880 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 190567211727295 185490245727360 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [43, 53] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 101931299295995 99163639888544 [53] := branch (takeCase (fun _ => quick 851326855344227 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [43, 53] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [43, 53] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 43, 53] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 159176024215 154561397760 [53] := branch (takeCase (fun _ => quick 241069783831 (by decide)) (takeCase (fun _ => quick 34455409171355 (by decide)) (takeCase (fun _ => quick 3328368077593231 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 6844569041245 6649652862720 [53] := branch (takeCase (fun _ => quick 29266235540677 (by decide)) (takeCase (fun _ => quick 1583169574450769 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 294316468773535 285938585856000 [53] := branch (takeCase (fun _ => quick 1537984576206031 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [43, 53] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 3661048556945 3561352206720 [53] := branch (takeCase (fun _ => quick 30011856609281 (by decide)) (takeCase (fun _ => quick 1848813983278621 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 157425087948635 153219084711840 [53] := branch (takeCase (fun _ => quick 1566788653880003 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [43, 53] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 84204116809735 81917540812800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [43, 53] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4_1 : certified 1936694686623905 1884109878752640 [53] := branch (takeCase (fun _ => quick 7489455423485681 (by decide)) (capEnd (by decide)))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [43, 53] := branch (takeCase row_1_5_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [43, 53] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 43, 53] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 3024344460085 2936666616576 [53] := branch (takeCase (fun _ => quick 156121596093805 (by decide)) (takeCase (fun _ => quick 7932444234484313 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 130046811783655 126343406935872 [53] := branch (takeCase (fun _ => quick 4654751881674439 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [43, 53] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 69559922581955 67665693290272 [53] := branch (takeCase (fun _ => quick 2277756878485595 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [43, 53] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3_1 : certified 1599878219384965 1556433306785280 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [43, 53] := branch (takeCase row_1_6_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [43, 53] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 43, 53] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 57462544741615 55796665774080 [53] := branch (takeCase (fun _ => quick 71856309258367 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [43, 53] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_7_2_1 : certified 1321638529057145 1285648173877760 [53] := branch (takeCase (fun _ => quick 11417666439541721 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [43, 53] := branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [43, 53] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 43, 53] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 1091788350090685 1060136649766656 [53] := branch (takeCase (fun _ => quick 4202686363516261 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [43, 53] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [43, 53] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 43, 53] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [43, 53] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 43, 53] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [43, 53] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 43, 53] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 43, 53] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 43, 53] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_55 : safe 841554935 834831360 1 55 48 :=
  scan_sound 841554935 834831360 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(15054430621,0),(3,0),(7803941921,0),(7,0),(3,0),(115,0),(11746367497,0),(3,0),(11,0),(5,0),(3,0),(21289759127,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_151 : safe 841554935 834831360 1 151 48 :=
  scan_sound 841554935 834831360 1 151 [(95,0),(3,0),(5,0),(5871354751,0),(3,0),(7,0),(9381754561,0),(3,0),(18287197541,0),(13,0),(3,0),(6036739535,0),(5,0),(3,0),(15147191057,0),(65,0),(3,0),(5,0),(11,0),(3,0),(107428061,0),(25414249123,0),(3,0),(23984570759,0),(25924988677,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(35623633021,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(28823612237,0),(18614932243,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_247 : safe 841554935 834831360 1 247 2 :=
  scan_sound 841554935 834831360 1 247 [(13,0),(3,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 841554935 834831360 1 := block (n:=98) (join z_2_1_1_1_11_55 (join z_2_1_1_1_11_151 z_2_1_1_1_11_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_55 : safe 841554935 834831360 2 55 48 :=
  scan_sound 841554935 834831360 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1043853628387,0),(3,0),(2152024124299,0),(7,0),(3,0),(2140150926835,0),(65,0),(3,0),(11,0),(5,0),(3,0),(2713270846075,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_151 : safe 841554935 834831360 2 151 48 :=
  scan_sound 841554935 834831360 2 151 [(1653927841459,0),(3,0),(5,0),(2041824334795,0),(3,0),(7,0),(95,0),(3,0),(1122626750227,0),(13,0),(3,0),(531946006507,0),(5,0),(3,0),(2098246223659,0),(2954743005883,0),(3,0),(5,0),(11,0),(3,0),(845,0),(358909324387,0),(3,0),(95,0),(4089914572243,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(6758505201187,0),(3,0),(1579511810251,0),(3024140319259,0),(3,0),(9011351701939,0),(5,0),(3,0),(95,0),(7508115409987,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_247 : safe 841554935 834831360 2 247 2 :=
  scan_sound 841554935 834831360 2 247 [(13,0),(3,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 841554935 834831360 2 := block (n:=98) (join z_2_1_1_1_12_55 (join z_2_1_1_1_12_151 z_2_1_1_1_12_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_55 : safe 841554935 834831360 3 55 48 :=
  scan_sound 841554935 834831360 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(294760635416221,0),(3,0),(94688900150873,0),(7,0),(3,0),(115,0),(273376748698897,0),(3,0),(11,0),(5,0),(3,0),(188396375544527,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_151 : safe 841554935 834831360 3 151 48 :=
  scan_sound 841554935 834831360 3 151 [(1235,0),(3,0),(5,0),(296198097362311,0),(3,0),(7,0),(259237448987449,0),(3,0),(659710258988981,0),(13,0),(3,0),(819897955455479,0),(5,0),(3,0),(200972030403497,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1142595730961501,0),(813437222895139,0),(3,0),(1180098089367071,0),(975105460233877,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(833637856835389,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(880936525602931,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_247 : safe 841554935 834831360 3 247 2 :=
  scan_sound 841554935 834831360 3 247 [(13,0),(3,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 841554935 834831360 3 := block (n:=98) (join z_2_1_1_1_13_55 (join z_2_1_1_1_13_151 z_2_1_1_1_13_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_55 : safe 841554935 834831360 4 55 48 :=
  scan_sound 841554935 834831360 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(22692285582570211,0),(3,0),(12318187865858803,0),(7,0),(3,0),(54007882403284483,0),(62064553870739539,0),(3,0),(11,0),(5,0),(3,0),(7987669957533907,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_151 : safe 841554935 834831360 4 151 29 :=
  scan_sound 841554935 834831360 4 151 [(57568229086322563,0),(3,0),(5,0),(34474282891813747,0),(3,0),(7,0),(91875527897473651,0),(3,0),(55904775700899907,0),(13,0),(3,0),(99568204106746291,0),(5,0),(3,0),(69575904643443763,0),(53910113277267283,0),(3,0),(5,0),(11,0),(3,0),(9887926630528483,0),(33804945161674723,0),(3,0),(183386702947946899,0),(2684958106248643,0),(3,0),(7,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 841554935 834831360 4 := block (n:=77) (join z_2_1_1_1_14_55 z_2_1_1_1_14_151) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_55 : safe 841554935 834831360 5 55 16 :=
  scan_sound 841554935 834831360 5 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 841554935 834831360 5 := block (n:=16) z_2_1_1_1_15_55 (by decide)
private lemma b_2_1_1_1_16 : barrier 841554935 834831360 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 841554935 834831360 [] := by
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
private lemma z_2_1_1_1_21_55 : safe 44602411555 44261521920 1 55 48 :=
  scan_sound 44602411555 44261521920 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(1107992611261,0),(7,0),(3,0),(115,0),(246879001349,0),(3,0),(11,0),(5,0),(3,0),(189910162459,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_151 : safe 44602411555 44261521920 1 151 48 :=
  scan_sound 44602411555 44261521920 1 151 [(95,0),(3,0),(5,0),(1025205399395,0),(3,0),(7,0),(1261291818461,0),(3,0),(175801740913,0),(13,0),(3,0),(188739583603,0),(5,0),(3,0),(890993101549,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1039127296777,0),(136156936823,0),(3,0),(283027727947,0),(791659589009,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1029746300969,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(1971823956409,0),(2131992118055,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_21_247 : safe 44602411555 44261521920 1 247 8 :=
  scan_sound 44602411555 44261521920 1 247 [(13,0),(3,0),(1044237759349,0),(11,0),(3,0),(215,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_1_21 : barrier 44602411555 44261521920 1 := block (n:=104) (join z_2_1_1_1_21_55 (join z_2_1_1_1_21_151 z_2_1_1_1_21_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_55 : safe 44602411555 44261521920 2 55 48 :=
  scan_sound 44602411555 44261521920 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(22150706642111,0),(7,0),(3,0),(103120518542471,0),(65,0),(3,0),(11,0),(5,0),(3,0),(181731122435567,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_151 : safe 44602411555 44261521920 2 151 48 :=
  scan_sound 44602411555 44261521920 2 151 [(47777908151879,0),(3,0),(5,0),(33609595491839,0),(3,0),(7,0),(95,0),(3,0),(146554026235175,0),(13,0),(3,0),(69995545373087,0),(5,0),(3,0),(169231364908511,0),(105871566164783,0),(3,0),(5,0),(11,0),(3,0),(845,0),(176601425925431,0),(3,0),(95,0),(340918720004327,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(85808178054647,0),(3,0),(289501703375615,0),(349293240819983,0),(3,0),(361988110056263,0),(5,0),(3,0),(95,0),(6551984984471,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_247 : safe 44602411555 44261521920 2 247 8 :=
  scan_sound 44602411555 44261521920 2 247 [(13,0),(3,0),(215,0),(11,0),(3,0),(550059180966839,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_1_22 : barrier 44602411555 44261521920 2 := block (n:=104) (join z_2_1_1_1_22_55 (join z_2_1_1_1_22_151 z_2_1_1_1_22_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_55 : safe 44602411555 44261521920 3 55 48 :=
  scan_sound 44602411555 44261521920 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(14194875524373013,0),(7,0),(3,0),(115,0),(6875017549110509,0),(3,0),(11,0),(5,0),(3,0),(8767427137638259,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_151 : safe 44602411555 44261521920 3 151 48 :=
  scan_sound 44602411555 44261521920 3 151 [(1235,0),(3,0),(5,0),(19975791598925387,0),(3,0),(7,0),(6627090634370933,0),(3,0),(23267856233306497,0),(13,0),(3,0),(23863143114379003,0),(5,0),(3,0),(36400498442959909,0),(65,0),(3,0),(5,0),(11,0),(3,0),(2765155449829513,0),(29703498767900663,0),(3,0),(53042162881124227,0),(52873474356599009,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(61862430360964073,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(112625331120302855,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_247 : safe 44602411555 44261521920 3 247 8 :=
  scan_sound 44602411555 44261521920 3 247 [(13,0),(3,0),(45777076188554173,0),(11,0),(3,0),(215,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_1_23 : barrier 44602411555 44261521920 3 := block (n:=104) (join z_2_1_1_1_23_55 (join z_2_1_1_1_23_151 z_2_1_1_1_23_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_24_55 : safe 44602411555 44261521920 4 55 20 :=
  scan_sound 44602411555 44261521920 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_1_24 : barrier 44602411555 44261521920 4 := block (n:=20) z_2_1_1_1_24_55 (by decide)
private lemma b_2_1_1_1_25 : barrier 44602411555 44261521920 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_1_26 : barrier 44602411555 44261521920 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_2 : certified 44602411555 44261521920 [] := by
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

private lemma row_2_1_1_1 : certified 15878395 15459840 [53] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase (fun _ => quick 394742319547 (by decide)) (takeCase (fun _ => quick 15086563622447 (by decide)) (takeCase (fun _ => quick 652734400505683 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_55 : safe 36186862205 35916721920 1 55 48 :=
  scan_sound 36186862205 35916721920 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(90574390939,0),(3,0),(11,0),(5,0),(3,0),(919016990789,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_151 : safe 36186862205 35916721920 1 151 48 :=
  scan_sound 36186862205 35916721920 1 151 [(95,0),(3,0),(5,0),(1117062361597,0),(3,0),(7,0),(715013498563,0),(3,0),(389734856879,0),(13,0),(3,0),(442985773805,0),(5,0),(3,0),(706000085939,0),(65,0),(3,0),(5,0),(11,0),(3,0),(296534597399,0),(178230434665,0),(3,0),(162359747093,0),(772936637839,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(66378073591,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(1212231241319,0),(288783657145,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_247 : safe 36186862205 35916721920 1 247 11 :=
  scan_sound 36186862205 35916721920 1 247 [(13,0),(3,0),(1182436962347,0),(11,0),(3,0),(215,0),(7,0),(3,0),(1008526346063,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 36186862205 35916721920 1 := block (n:=107) (join z_2_1_1_2_11_55 (join z_2_1_1_2_11_151 z_2_1_1_2_11_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_55 : safe 36186862205 35916721920 2 55 48 :=
  scan_sound 36186862205 35916721920 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(79289240027737,0),(65,0),(3,0),(11,0),(5,0),(3,0),(86637590432497,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_151 : safe 36186862205 35916721920 2 151 48 :=
  scan_sound 36186862205 35916721920 2 151 [(140918823735961,0),(3,0),(5,0),(76679799558625,0),(3,0),(7,0),(95,0),(3,0),(2559045159865,0),(13,0),(3,0),(207470044610113,0),(5,0),(3,0),(220209125443585,0),(149636912912305,0),(3,0),(5,0),(11,0),(3,0),(845,0),(96285466673065,0),(3,0),(95,0),(184129821964537,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(199371766175977,0),(3,0),(157496059851745,0),(306889389283537,0),(3,0),(117664951360921,0),(5,0),(3,0),(95,0),(181392536725321,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_247 : safe 36186862205 35916721920 2 247 11 :=
  scan_sound 36186862205 35916721920 2 247 [(13,0),(3,0),(215,0),(11,0),(3,0),(9934430167081,0),(7,0),(3,0),(65,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 36186862205 35916721920 2 := block (n:=107) (join z_2_1_1_2_12_55 (join z_2_1_1_2_12_151 z_2_1_1_2_12_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_55 : safe 36186862205 35916721920 3 55 48 :=
  scan_sound 36186862205 35916721920 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(12252185875140019,0),(3,0),(11,0),(5,0),(3,0),(18802440415492589,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_151 : safe 36186862205 35916721920 3 151 48 :=
  scan_sound 36186862205 35916721920 3 151 [(1235,0),(3,0),(5,0),(8843801692320277,0),(3,0),(7,0),(23513809187497003,0),(3,0),(29284672430352287,0),(13,0),(3,0),(18822430138252133,0),(5,0),(3,0),(7508549012424059,0),(65,0),(3,0),(5,0),(11,0),(3,0),(24099430109591,0),(32297530260804073,0),(3,0),(41155681363812317,0),(38090346661528639,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(60502310707481143,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(11982981324235993,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_247 : safe 36186862205 35916721920 3 247 11 :=
  scan_sound 36186862205 35916721920 3 247 [(13,0),(3,0),(60111947778029795,0),(11,0),(3,0),(215,0),(7,0),(3,0),(27386808445271423,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 36186862205 35916721920 3 := block (n:=107) (join z_2_1_1_2_13_55 (join z_2_1_1_2_13_151 z_2_1_1_2_13_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_55 : safe 36186862205 35916721920 4 55 22 :=
  scan_sound 36186862205 35916721920 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 36186862205 35916721920 4 := block (n:=22) z_2_1_1_2_14_55 (by decide)
private lemma b_2_1_1_2_15 : barrier 36186862205 35916721920 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 36186862205 35916721920 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 36186862205 35916721920 [] := by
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

private lemma row_2_1_1_2 : certified 682770985 665124480 [53] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 304483288997 (by decide)) (takeCase (fun _ => quick 10316404260529 (by decide)) (takeCase (fun _ => quick 498268078608269 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 29359152355 28600704000 [53] := branch (takeCase (fun _ => quick 256409164027 (by decide)) (takeCase (fun _ => quick 11406481576559 (by decide)) (takeCase (fun _ => quick 779558066400403 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 1262443551265 1229830623360 [53] := branch (takeCase (fun _ => quick 6263114237041 (by decide)) (takeCase (fun _ => quick 635137733685965 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 54285072704395 52882717155840 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [43, 53] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_55 : safe 19355763505 19235905920 1 55 48 :=
  scan_sound 19355763505 19235905920 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_151 : safe 19355763505 19235905920 1 151 48 :=
  scan_sound 19355763505 19235905920 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(575538954983,0),(3,0),(595848370147,0),(13,0),(3,0),(593462778889,0),(5,0),(3,0),(479561398039,0),(65,0),(3,0),(5,0),(11,0),(3,0),(245430571819,0),(371259513173,0),(3,0),(164722384657,0),(139055832899,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(181504617611,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(583239549499,0),(845818388069,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_247 : safe 19355763505 19235905920 1 247 38 :=
  scan_sound 19355763505 19235905920 1 247 [(13,0),(3,0),(362965872943,0),(11,0),(3,0),(215,0),(7,0),(3,0),(226688605699,0),(5,0),(3,0),(801798718249,0),(513007095707,0),(3,0),(5,0),(710642801921,0),(3,0),(843954185821,0),(893372941199,0),(3,0),(7,0),(17,0),(3,0),(1026748681009,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(404829070487,0),(3,0),(65,0),(1193644226237,0),(3,0),(265,0),(11,0),(3,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 19355763505 19235905920 1 := block (n:=134) (join z_2_1_2_1_11_55 (join z_2_1_2_1_11_151 z_2_1_2_1_11_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_55 : safe 19355763505 19235905920 2 55 48 :=
  scan_sound 19355763505 19235905920 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_151 : safe 19355763505 19235905920 2 151 48 :=
  scan_sound 19355763505 19235905920 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(95,0),(3,0),(35454674491493,0),(13,0),(3,0),(58215796057037,0),(5,0),(3,0),(75925252310669,0),(64448915809661,0),(3,0),(5,0),(11,0),(3,0),(845,0),(37457960030357,0),(3,0),(95,0),(42674831085221,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(107465816624213,0),(3,0),(4686959997677,0),(137064167341853,0),(3,0),(115719315696197,0),(5,0),(3,0),(95,0),(2090565503669,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_247 : safe 19355763505 19235905920 2 247 38 :=
  scan_sound 19355763505 19235905920 2 247 [(13,0),(3,0),(215,0),(11,0),(3,0),(183252851690261,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(125454936561461,0),(3,0),(5,0),(95,0),(3,0),(85076282249957,0),(225568351524893,0),(3,0),(7,0),(17,0),(3,0),(259820115027485,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(215,0),(3,0),(95,0),(198321812257061,0),(3,0),(347025442002221,0),(11,0),(3,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 19355763505 19235905920 2 := block (n:=134) (join z_2_1_2_1_12_55 (join z_2_1_2_1_12_151 z_2_1_2_1_12_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_55 : safe 19355763505 19235905920 3 55 48 :=
  scan_sound 19355763505 19235905920 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_151 : safe 19355763505 19235905920 3 151 48 :=
  scan_sound 19355763505 19235905920 3 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(16681706176563503,0),(3,0),(2632177317523987,0),(13,0),(3,0),(17927178608876833,0),(5,0),(3,0),(7189278809268799,0),(65,0),(3,0),(5,0),(11,0),(3,0),(869615114593195,0),(4686826971803093,0),(3,0),(24589300991130937,0),(4608645877595699,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(11849458868233163,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(29242152153573893,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_247 : safe 19355763505 19235905920 3 247 38 :=
  scan_sound 19355763505 19235905920 3 247 [(13,0),(3,0),(49280799875733127,0),(11,0),(3,0),(215,0),(7,0),(3,0),(55685973544324723,0),(5,0),(3,0),(18282661170046849,0),(60247825050509819,0),(3,0),(5,0),(42607826190620297,0),(3,0),(65,0),(11158943301544103,0),(3,0),(7,0),(17,0),(3,0),(56065011194909593,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(102268402256920013,0),(3,0),(3445,0),(11,0),(3,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 19355763505 19235905920 3 := block (n:=134) (join z_2_1_2_1_13_55 (join z_2_1_2_1_13_151 z_2_1_2_1_13_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_55 : safe 19355763505 19235905920 4 55 29 :=
  scan_sound 19355763505 19235905920 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 19355763505 19235905920 4 := block (n:=29) z_2_1_2_1_14_55 (by decide)
private lemma b_2_1_2_1_15 : barrier 19355763505 19235905920 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 19355763505 19235905920 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 19355763505 19235905920 [] := by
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

private lemma row_2_1_2_1 : certified 365203085 356220480 [53] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 66899129377 (by decide)) (takeCase (fun _ => quick 4668967062269 (by decide)) (takeCase (fun _ => quick 145664248144105 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 15703732655 15325576560 [53] := branch (takeCase (fun _ => quick 139924768415 (by decide)) (takeCase (fun _ => quick 5296846054531 (by decide)) (takeCase (fun _ => quick 232541745697463 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 675260504165 659007888000 [53] := branch (takeCase (fun _ => quick 2210293660349 (by decide)) (takeCase (fun _ => quick 314027877008233 (by decide)) (takeCase (fun _ => quick 8644449132409061 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_4 : certified 29036201679095 28337347279920 [53] := branch (takeCase (fun _ => quick 121520241053783 (by decide)) (takeCase (fun _ => quick 15884894784895195 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5 : certified 1248556672201085 1218505941132480 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [43, 53] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 8399670955 8193715200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_2 : certified 361185851065 352515974400 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3 : certified 15530991595795 15158373120000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 667832638619185 651810230380800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [43, 53] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 193192431965 188456093760 [53] := branch (takeCase (fun _ => quick 241012639301 (by decide)) (takeCase (fun _ => quick 15806413081297 (by decide)) (takeCase (fun _ => quick 2478729126016301 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 8307274574495 8107895124720 [53] := branch (takeCase (fun _ => quick 28088152692527 (by decide)) (takeCase (fun _ => quick 1073250383891587 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 357212806703285 348643773456000 [53] := branch (takeCase (fun _ => quick 770067687974381 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [43, 53] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 4443425935195 4334490800640 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 191067315213385 186481615582080 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [43, 53] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 102198796509485 99693289058880 [53] := branch (takeCase (fun _ => quick 354465825073013 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [43, 53] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [43, 53] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 43, 53] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_55 : safe 15989543765 15903537408 1 55 48 :=
  scan_sound 15989543765 15903537408 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_151 : safe 15989543765 15903537408 1 151 48 :=
  scan_sound 15989543765 15903537408 1 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(1868200059215,0),(40122099505,0),(3,0),(2105314185533,0),(235029376903,0),(3,0),(7,0),(5,0),(3,0),(11,0),(53,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1006765829935,0),(3,0),(19,0),(115,0),(3,0),(13,0),(5,0),(3,0),(512433824543,0),(1559794424065,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_247 : safe 15989543765 15903537408 1 247 48 :=
  scan_sound 15989543765 15903537408 1 247 [(13,0),(3,0),(1550874213635,0),(11,0),(3,0),(43,0),(7,0),(3,0),(3632350308167,0),(5,0),(3,0),(769217352053,0),(1333603063039,0),(3,0),(5,0),(2303136987757,0),(3,0),(2722555905689,0),(4383582961123,0),(3,0),(7,0),(17,0),(3,0),(1023086413277,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(187366896715,0),(3,0),(13,0),(3902357591161,0),(3,0),(53,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(730741519411,0),(3,0),(5,0),(169,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_343 : safe 15989543765 15903537408 1 343 15 :=
  scan_sound 15989543765 15903537408 1 343 [(7,0),(3,0),(2062826679203,0),(1033087791013,0),(3,0),(3341766089873,0),(5,0),(3,0),(1100263791335,0),(19,0),(3,0),(5,0),(23,0),(3,0),(7,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 15989543765 15903537408 1 := block (n:=159) (join (join z_2_2_1_1_11_55 z_2_2_1_1_11_151) (join z_2_2_1_1_11_247 z_2_2_1_1_11_343)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_55 : safe 15989543765 15903537408 2 55 48 :=
  scan_sound 15989543765 15903537408 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_151 : safe 15989543765 15903537408 2 151 48 :=
  scan_sound 15989543765 15903537408 2 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(169,0),(81126706658929,0),(3,0),(19,0),(267693598484545,0),(3,0),(7,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(7,0),(3,0),(13,0),(136107772262065,0),(3,0),(181103447425897,0),(765261569868505,0),(3,0),(119418722904289,0),(5,0),(3,0),(19,0),(507282330766609,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_247 : safe 15989543765 15903537408 2 247 48 :=
  scan_sound 15989543765 15903537408 2 247 [(13,0),(3,0),(43,0),(11,0),(3,0),(550078804498417,0),(7,0),(3,0),(13,0),(5,0),(3,0),(13,0),(1075394198147089,0),(3,0),(5,0),(19,0),(3,0),(243420403367809,0),(815931415816153,0),(3,0),(7,0),(17,0),(3,0),(106533689898841,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(43,0),(3,0),(19,0),(941491008804673,0),(3,0),(621321639632425,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(936117331667641,0),(3,0),(5,0),(43,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_343 : safe 15989543765 15903537408 2 343 15 :=
  scan_sound 15989543765 15903537408 2 343 [(7,0),(3,0),(13,0),(19,0),(3,0),(19,0),(5,0),(3,0),(75657476938369,0),(19,0),(3,0),(5,0),(13,0),(3,0),(7,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 15989543765 15903537408 2 := block (n:=159) (join (join z_2_2_1_1_12_55 z_2_2_1_1_12_151) (join z_2_2_1_1_12_247 z_2_2_1_1_12_343)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_55 : safe 15989543765 15903537408 3 55 48 :=
  scan_sound 15989543765 15903537408 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_151 : safe 15989543765 15903537408 3 151 48 :=
  scan_sound 15989543765 15903537408 3 151 [(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(7738975785461711,0),(3383138844277681,0),(3,0),(8513241478182725,0),(10087942344221623,0),(3,0),(7,0),(5,0),(3,0),(11,0),(53,0),(3,0),(5,0),(7,0),(3,0),(13,0),(8305854427051375,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(166456690618029601,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_247 : safe 15989543765 15903537408 3 247 48 :=
  scan_sound 15989543765 15903537408 3 247 [(13,0),(3,0),(168537823610898299,0),(11,0),(3,0),(215,0),(7,0),(3,0),(31443749255816951,0),(5,0),(3,0),(5815201354510829,0),(91875812634136543,0),(3,0),(5,0),(49603422898298965,0),(3,0),(13,0),(42780785146228507,0),(3,0),(7,0),(17,0),(3,0),(25162308086854181,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(13,0),(67959207223417417,0),(3,0),(3445,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(459191815324194955,0),(3,0),(5,0),(845,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_343 : safe 15989543765 15903537408 3 343 15 :=
  scan_sound 15989543765 15903537408 3 343 [(7,0),(3,0),(88192294784661083,0),(99774020366607613,0),(3,0),(99779873522587601,0),(5,0),(3,0),(65,0),(19,0),(3,0),(5,0),(115,0),(3,0),(7,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 15989543765 15903537408 3 := block (n:=159) (join (join z_2_2_1_1_13_55 z_2_2_1_1_13_151) (join z_2_2_1_1_13_247 z_2_2_1_1_13_343)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_55 : safe 15989543765 15903537408 4 55 31 :=
  scan_sound 15989543765 15903537408 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 15989543765 15903537408 4 := block (n:=31) z_2_2_1_1_14_55 (by decide)
private lemma b_2_2_1_1_15 : barrier 15989543765 15903537408 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 15989543765 15903537408 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 15989543765 15903537408 [] := by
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

private lemma row_2_2_1_1 : certified 301689505 294509952 [53] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 177873181133 (by decide)) (takeCase (fun _ => quick 4832291304121 (by decide)) (takeCase (fun _ => quick 598239365258741 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 12972648715 12670621344 [53] := branch (takeCase (fun _ => quick 244949506963 (by decide)) (takeCase (fun _ => quick 30293622477479 (by decide)) (takeCase (fun _ => quick 280107957053995 (by decide)) (takeCase (fun _ => quick 45746765533233119 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_3 : certified 557823894745 544843411200 [53] := branch (takeCase (fun _ => quick 199640643193 (by decide)) (takeCase (fun _ => quick 138940892673461 (by decide)) (takeCase (fun _ => quick 14689235477425537 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_4 : certified 23986427474035 23428273375008 [53] := branch (takeCase (fun _ => quick 405261079521835 (by decide)) (takeCase (fun _ => quick 54729462396073343 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 1031416381383505 1007415761818752 [53] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [43, 53] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 6938858615 6786000144 [53] := branch (takeCase (fun _ => quick 126415849463 (by decide)) (takeCase (fun _ => quick 1729230184747 (by decide)) (takeCase (fun _ => quick 104937659286191 (by decide)) (takeCase (fun _ => quick 24230336774531203 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_2 : certified 298370920445 291952233468 [53] := branch (takeCase (fun _ => quick 9761932620077 (by decide)) (takeCase (fun _ => quick 499323353049481 (by decide)) (takeCase (fun _ => quick 6369429836927021 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 12829949579135 12554100266400 [53] := branch (takeCase (fun _ => quick 60631985061551 (by decide)) (takeCase (fun _ => quick 4399721741358547 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 551687831902805 539826465682476 [53] := branch (takeCase (fun _ => quick 521837234789165 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [43, 53] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 159593748145 156090274560 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 6862531170235 6715429312320 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 295088840320105 288767007936000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [43, 53] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 3670656207335 3590088586128 [53] := branch (takeCase (fun _ => quick 94842799381607 (by decide)) (takeCase (fun _ => quick 3373018144195963 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 157838216915405 154455402125916 [53] := branch (takeCase (fun _ => quick 5331437886287909 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [43, 53] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 84425092768705 82572049752192 [53] := branch (takeCase (fun _ => quick 169 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [43, 53] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6_1 : certified 1941777133680215 1899157156571664 [53] := branch (takeCase (fun _ => quick 98308893286813079 (by decide)) (capEnd (by decide)))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [43, 53] := branch (takeCase row_2_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [43, 53] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 43, 53] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 5732100595 5596462080 [53] := branch (takeCase (fun _ => quick 19979013739 (by decide)) (takeCase (fun _ => quick 47682906143 (by decide)) (takeCase (fun _ => quick 149769363067267 (by decide)) (takeCase (fun _ => quick 1386699086342615 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 246480325585 240775061760 [53] := branch (takeCase (fun _ => quick 1506366087361 (by decide)) (takeCase (fun _ => quick 105716862507485 (by decide)) (takeCase (fun _ => quick 5465967643847689 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 10598654000155 10353454848000 [53] := branch (takeCase (fun _ => quick 24598773479107 (by decide)) (takeCase (fun _ => quick 2764211457962519 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 455742122006665 445198685656320 [53] := branch (takeCase (fun _ => quick 917701289526217 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [43, 53] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 131838313685 128951813760 [53] := branch (takeCase (fun _ => quick 1243319733197 (by decide)) (takeCase (fun _ => quick 69857435257273 (by decide)) (takeCase (fun _ => quick 3503029871221109 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 5669047488455 5547858714720 [53] := branch (takeCase (fun _ => quick 29903805418343 (by decide)) (takeCase (fun _ => quick 2629579323412075 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 243769042003565 238560855456000 [53] := branch (takeCase (fun _ => quick 1311479282989109 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [43, 53] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 3032281214755 2966124902400 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 130388092234465 127610782732800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [43, 53] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 69742467939365 68221105941120 [53] := branch (takeCase (fun _ => quick 628792307244797 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [43, 53] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5_1 : certified 1604076762605395 1569085669831680 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [43, 53] := branch (takeCase row_2_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [43, 53] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 43, 53] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 108909911305 106333552512 [53] := branch (takeCase (fun _ => quick 2131200634441 (by decide)) (takeCase (fun _ => quick 12525375432389 (by decide)) (takeCase (fun _ => quick 1880500436212945 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 4683126186115 4574759429664 [53] := branch (takeCase (fun _ => quick 50547097125403 (by decide)) (takeCase (fun _ => quick 5184501417485615 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 201374426002945 196717072147200 [53] := branch (takeCase (fun _ => quick 2070190511175313 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [43, 53] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 2504927960015 2450102272464 [53] := branch (takeCase (fun _ => quick 59364370026719 (by decide)) (takeCase (fun _ => quick 4478797556243203 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 107711902280645 105410081858508 [53] := branch (takeCase (fun _ => quick 5005144667026373 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [43, 53] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 57613343080345 56356782831360 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [43, 53] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_4_1 : certified 1325106890847935 1296210435685968 [53] := branch (takeCase (fun _ => quick 14482354326514799 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [43, 53] := branch (takeCase row_2_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [43, 53] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 43, 53] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 2069288314795 2020338270720 [53] := branch (takeCase (fun _ => quick 13088323563187 (by decide)) (takeCase (fun _ => quick 341097075566663 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 88979397536185 86920462419840 [53] := branch (takeCase (fun _ => quick 557051516963737 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [43, 53] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 47593631240285 46551960987840 [53] := branch (takeCase (fun _ => quick 342766048169285 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2_2 : certified 2046526143332255 2002792321590480 [53] := branch (takeCase (fun _ => quick 4566569622716975 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [43, 53] := branch (takeCase row_2_5_2_1 (takeCase row_2_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3_1 : certified 1094653518526555 1070779283481600 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [43, 53] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [43, 53] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 43, 53] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 39316477981105 38386427916672 [53] := branch (takeCase (fun _ => quick 96527264191969 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1_2 : certified 1690608553187515 1651488819233184 [53] := branch (takeCase (fun _ => quick 46466459423209123 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [43, 53] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 904278993565415 884487276579984 [53] := branch (takeCase (fun _ => quick 44022581319672071 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [43, 53] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [43, 53] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 43, 53] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 747013081640995 729342131189760 [53] := branch (takeCase (fun _ => quick 7250019336469435 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [43, 53] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [43, 53] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 43, 53] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [43, 53] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 43, 53] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [43, 53] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 43, 53] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 43, 53] := branch (capEnd (by decide))

private lemma row_2_11 : certified 98434268768995055 90008140042023840 [23, 43, 53] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 43, 53] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (takeCase row_2_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_55 : safe 10940214155 10857369600 1 55 48 :=
  scan_sound 10940214155 10857369600 1 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(94502935789,0),(3,0),(11,0),(5,0),(3,0),(224715561779,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_151 : safe 10940214155 10857369600 1 151 48 :=
  scan_sound 10940214155 10857369600 1 151 [(95,0),(3,0),(5,0),(47790475963,0),(3,0),(7,0),(149489393797,0),(3,0),(69192066233,0),(13,0),(3,0),(255522294347,0),(5,0),(3,0),(66591523349,0),(65,0),(3,0),(5,0),(11,0),(3,0),(49583560721,0),(342657515887,0),(3,0),(310898904803,0),(54224704729,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(219769763377,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(399853799489,0),(313010352031,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_247 : safe 10940214155 10857369600 1 247 9 :=
  scan_sound 10940214155 10857369600 1 247 [(13,0),(3,0),(269862343901,0),(11,0),(3,0),(215,0),(7,0),(3,0),(480278056217,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 10940214155 10857369600 1 := block (n:=105) (join z_3_1_1_1_11_55 (join z_3_1_1_1_11_151 z_3_1_1_1_11_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_55 : safe 10940214155 10857369600 2 55 48 :=
  scan_sound 10940214155 10857369600 2 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13877403246079,0),(65,0),(3,0),(11,0),(5,0),(3,0),(43491423486631,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_151 : safe 10940214155 10857369600 2 151 48 :=
  scan_sound 10940214155 10857369600 2 151 [(1870239822271,0),(3,0),(5,0),(24172958440759,0),(3,0),(7,0),(95,0),(3,0),(31513754049439,0),(13,0),(3,0),(47735808314839,0),(5,0),(3,0),(62860393154071,0),(58907148379111,0),(3,0),(5,0),(11,0),(3,0),(845,0),(77589382426159,0),(3,0),(95,0),(43947030891871,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(98473909906159,0),(3,0),(13641596818999,0),(16593906358471,0),(3,0),(67042748791999,0),(5,0),(3,0),(95,0),(96721107884431,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_247 : safe 10940214155 10857369600 2 247 9 :=
  scan_sound 10940214155 10857369600 2 247 [(13,0),(3,0),(215,0),(11,0),(3,0),(23023068931759,0),(7,0),(3,0),(65,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 10940214155 10857369600 2 := block (n:=105) (join z_3_1_1_1_12_55 (join z_3_1_1_1_12_151 z_3_1_1_1_12_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_55 : safe 10940214155 10857369600 3 55 48 :=
  scan_sound 10940214155 10857369600 3 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(115,0),(4368822076607509,0),(3,0),(11,0),(5,0),(3,0),(1941843839707979,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_151 : safe 10940214155 10857369600 3 151 48 :=
  scan_sound 10940214155 10857369600 3 151 [(1235,0),(3,0),(5,0),(8124131062315747,0),(3,0),(7,0),(2649404872067293,0),(3,0),(3644372231148617,0),(13,0),(3,0),(1769234435724563,0),(5,0),(3,0),(9074185014136589,0),(65,0),(3,0),(5,0),(11,0),(3,0),(6978685702103441,0),(10645901931006703,0),(3,0),(13333136857380827,0),(6372578064668329,0),(3,0),(7,0),(5,0),(3,0),(11,0),(265,0),(3,0),(5,0),(7,0),(3,0),(13,0),(15345368936470513,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(10985,0),(17658795281416831,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_247 : safe 10940214155 10857369600 3 247 9 :=
  scan_sound 10940214155 10857369600 3 247 [(13,0),(3,0),(2217350861456741,0),(11,0),(3,0),(215,0),(7,0),(3,0),(18050144434105193,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 10940214155 10857369600 3 := block (n:=105) (join z_3_1_1_1_13_55 (join z_3_1_1_1_13_151 z_3_1_1_1_13_247)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_55 : safe 10940214155 10857369600 4 55 35 :=
  scan_sound 10940214155 10857369600 4 55 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 10940214155 10857369600 4 := block (n:=35) z_3_1_1_1_14_55 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_15_55 : safe 10940214155 10857369600 5 55 1 :=
  scan_sound 10940214155 10857369600 5 55 [(5,0)] (by decide)
private lemma b_3_1_1_1_15 : barrier 10940214155 10857369600 5 := block (n:=1) z_3_1_1_1_15_55 (by decide)
private lemma b_3_1_1_1_16 : barrier 10940214155 10857369600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 10940214155 10857369600 [] := by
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

private lemma row_3_1_1_1 : certified 206419135 201062400 [53] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 1131617747 (by decide)) (takeCase (fun _ => quick 4916374118119 (by decide)) (takeCase (fun _ => quick 281044761648683 (by decide)) (takeCase (fun _ => quick 14179416120312031 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_2 : certified 8876022805 8650252800 [53] := branch (takeCase (fun _ => quick 72267410317 (by decide)) (takeCase (fun _ => quick 4315391498489 (by decide)) (takeCase (fun _ => quick 55053485242933 (by decide)) (takeCase (fun _ => quick 4187629975429121 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_3 : certified 381668980615 371965440000 [53] := branch (takeCase (fun _ => quick 1271374263079 (by decide)) (takeCase (fun _ => quick 208399027681643 (by decide)) (takeCase (fun _ => quick 191311402080031 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4 : certified 16411766166445 15994518489600 [53] := branch (takeCase (fun _ => quick 20346411673333 (by decide)) (takeCase (fun _ => quick 1790562831924161 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 705705945157135 687764299622400 [53] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [43, 53] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 4747640105 4632812800 [53] := branch (takeCase (fun _ => quick 47458980137 (by decide)) (takeCase (fun _ => quick 550871519909 (by decide)) (takeCase (fun _ => quick 54157573458353 (by decide)) (takeCase (fun _ => quick 5032499178823181 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 204148524515 199316241600 [53] := branch (takeCase (fun _ => quick 68301030779 (by decide)) (takeCase (fun _ => quick 21337152191023 (by decide)) (takeCase (fun _ => quick 3404187720794771 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 8778386554145 8570703680000 [53] := branch (takeCase (fun _ => quick 25330328789873 (by decide)) (takeCase (fun _ => quick 2197197797332941 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 377470621828235 368540363531200 [53] := branch (takeCase (fun _ => quick 1088025094194131 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [43, 53] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 109195722415 106563072000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 4695416063845 4584633984000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 201902890745335 197141683200000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [43, 53] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 2511501615545 2450959033600 [53] := branch (takeCase (fun _ => quick 10689669682073 (by decide)) (takeCase (fun _ => quick 139924854600021 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 107994569468435 105446942059200 [53] := branch (takeCase (fun _ => quick 199559756504651 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [43, 53] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 57764537157535 56372066150400 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [43, 53] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_6_1 : certified 1328584354623305 1296557529836800 [53] := branch (takeCase (fun _ => quick 5021938098768137 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [43, 53] := branch (takeCase row_3_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [43, 53] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 43, 53] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 3921963565 3830238720 [53] := branch (takeCase (fun _ => quick 8063598709 (by decide)) (takeCase (fun _ => quick 184870825793 (by decide)) (takeCase (fun _ => quick 40161589854301 (by decide)) (takeCase (fun _ => quick 3588335874415241 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 168644433295 164787315840 [53] := branch (takeCase (fun _ => quick 983758818271 (by decide)) (takeCase (fun _ => quick 31027803294659 (by decide)) (takeCase (fun _ => quick 3048795703263127 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 7251710631685 7085941632000 [53] := branch (takeCase (fun _ => quick 25608019258141 (by decide)) (takeCase (fun _ => quick 3896307140045897 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 311823557162455 304695577226880 [53] := branch (takeCase (fun _ => quick 1304809320362455 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [43, 53] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 90205161995 88255083840 [53] := branch (takeCase (fun _ => quick 112310134355 (by decide)) (takeCase (fun _ => quick 33362873788711 (by decide)) (takeCase (fun _ => quick 2444051413427627 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 3878821965785 3796974402480 [53] := branch (takeCase (fun _ => quick 8206192455929 (by decide)) (takeCase (fun _ => quick 1053808066405477 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 166789344528755 163271905104000 [53] := branch (takeCase (fun _ => quick 658534733381867 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [43, 53] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 2074718725885 2030026521600 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 89212905213055 87337277395200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [43, 53] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 47718530695355 46690769590080 [53] := branch (takeCase (fun _ => quick 199856543108003 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4_2 : certified 2051896819900265 2008764246227760 [53] := branch (takeCase (fun _ => quick 403098759882761 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [43, 53] := branch (takeCase row_3_2_4_1 (takeCase row_3_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_5_1 : certified 1097526205993165 1073887860165120 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [43, 53] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [43, 53] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 43, 53] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 74517307735 72784588800 [53] := branch (takeCase (fun _ => quick 381946653271 (by decide)) (takeCase (fun _ => quick 27479955577307 (by decide)) (takeCase (fun _ => quick 877647766627279 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 3204244232605 3131391513600 [53] := branch (takeCase (fun _ => quick 23753123441797 (by decide)) (takeCase (fun _ => quick 821546293293329 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 137782502002015 134651489280000 [53] := branch (takeCase (fun _ => quick 1061219067457039 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [43, 53] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1713898077905 1677078233600 [53] := branch (takeCase (fun _ => quick 4737319869377 (by decide)) (takeCase (fun _ => quick 422111881535709 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 73697617349915 72152479459200 [53] := branch (takeCase (fun _ => quick 291986667720899 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [43, 53] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 39419655791815 38575832064000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3_2 : certified 1695045199048045 1659637502208000 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [43, 53] := branch (takeCase row_3_3_3_1 (takeCase row_3_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4_1 : certified 906652083211745 887247170163200 [53] := branch (takeCase (fun _ => quick 4376804245423793 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [43, 53] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [43, 53] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 43, 53] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1415828846965 1382917240320 [53] := branch (takeCase (fun _ => quick 3695070631213 (by decide)) (takeCase (fun _ => quick 163097396002841 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 60880640419495 59496871271040 [53] := branch (takeCase (fun _ => quick 305545452082951 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [43, 53] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_2_1 : certified 32564063480195 31864718079040 [53] := branch (takeCase (fun _ => quick 128140626810971 (by decide)) (takeCase (fun _ => quick 2939262556590671 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_2 : certified 1400254729648385 1370907075536880 [53] := branch (takeCase (fun _ => quick 1449746002995281 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [43, 53] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 748973460044485 732946137369600 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [43, 53] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [43, 53] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 43, 53] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 26900748092335 26275437619200 [53] := branch (takeCase (fun _ => quick 7271116617151 (by decide)) (takeCase (fun _ => quick 1379052326616227 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_2 : certified 1156732167970405 1130440986662400 [53] := branch (takeCase (fun _ => quick 3939868215920317 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [43, 53] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 618717206123705 605429875142400 [53] := branch (takeCase (fun _ => quick 4100655296497817 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [43, 53] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [43, 53] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 43, 53] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 511114213754365 499233324817920 [53] := branch (takeCase (fun _ => quick 2714612270849317 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [43, 53] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [43, 53] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 43, 53] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [43, 53] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 43, 53] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [43, 53] := branch (capEnd (by decide))

private lemma row_3_8_2 : certified 98692588762848665 94378263678563760 [43, 53] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 43, 53] := branch (takeCase row_3_8_1 (takeCase row_3_8_2 (capEnd (by decide))))

private lemma row_3_9_1 : certified 81528660282353245 77823667699008000 [43, 53] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 43, 53] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 43, 53] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 43, 53] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 2683448755 2613895680 [53] := branch (takeCase (fun _ => quick 16216778923 (by decide)) (takeCase (fun _ => quick 548010827615 (by decide)) (takeCase (fun _ => quick 45027334552003 (by decide)) (takeCase (fun _ => quick 3205444662527255 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 115388296465 112456920960 [53] := branch (takeCase (fun _ => quick 1033788804481 (by decide)) (takeCase (fun _ => quick 7856267559965 (by decide)) (takeCase (fun _ => quick 2439414808553161 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 4961696747995 4835707008000 [53] := branch (takeCase (fun _ => quick 1475652263683 (by decide)) (takeCase (fun _ => quick 2051079283975511 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 213352960163785 207935460750720 [53] := branch (takeCase (fun _ => quick 644446737628297 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [43, 53] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 61719321365 60228512960 [53] := branch (takeCase (fun _ => quick 152799711629 (by decide)) (takeCase (fun _ => quick 9107161398905 (by decide)) (takeCase (fun _ => quick 1037800927488821 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 2653930818695 2591194887120 [53] := branch (takeCase (fun _ => quick 15127620684167 (by decide)) (takeCase (fun _ => quick 867778362637483 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 114119025203885 111422748976000 [53] := branch (takeCase (fun _ => quick 145766113426421 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [43, 53] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1419544391395 1385364710400 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 61040408829985 59602168108800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [43, 53] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 32649521002085 31863497251520 [53] := branch (takeCase (fun _ => quick 83119085936957 (by decide)) (takeCase (fun _ => quick 6122485986851177 (by decide)) (capEnd (by decide))))

private lemma row_4_1_4_2 : certified 1403929403089655 1370854552207440 [53] := branch (takeCase (fun _ => quick 11584529819926487 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [43, 53] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 750938983047955 732860545697280 [53] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [43, 53] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [43, 53] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 43, 53] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 50985526345 49794712704 [53] := branch (takeCase (fun _ => quick 793524258313 (by decide)) (takeCase (fun _ => quick 23838453854597 (by decide)) (takeCase (fun _ => quick 444302000256913 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 2192377632835 2142304344288 [53] := branch (takeCase (fun _ => quick 63497869714459 (by decide)) (takeCase (fun _ => quick 5883884960754959 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 94272238211905 92120218502400 [53] := branch (takeCase (fun _ => quick 131741242191697 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [43, 53] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 1172667105935 1147353171888 [53] := branch (takeCase (fun _ => quick 11827729262399 (by decide)) (takeCase (fun _ => quick 2696806193062627 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 50424685555205 49362262599636 [53] := branch (takeCase (fun _ => quick 112367587254581 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [43, 53] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 26971343436505 26391197733120 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_2 : certified 1159767767769715 1135421302472640 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [43, 53] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 620340899039615 606999622641456 [53] := branch (takeCase (fun _ => quick 2626069702065167 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [43, 53] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [43, 53] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 43, 53] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 968725000555 946230236160 [53] := branch (takeCase (fun _ => quick 1510471145203 (by decide)) (takeCase (fun _ => quick 358753308684167 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 41655175023865 40709405387520 [53] := branch (takeCase (fun _ => quick 294606602186329 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_3 : certified 1791172526026195 1750525936896000 [53] := branch (takeCase (fun _ => quick 2898309864248203 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [43, 53] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 22280675012765 21802721691520 [53] := branch (takeCase (fun _ => quick 46848529747589 (by decide)) (takeCase (fun _ => quick 7891494600738321 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2 : certified 958069025548895 938012549137440 [53] := branch (takeCase (fun _ => quick 4556775112317263 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [43, 53] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 512455525293595 501502025164800 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [43, 53] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [43, 53] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 43, 53] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 18405775010545 17978505181824 [53] := branch (takeCase (fun _ => quick 694440126038689 (by decide)) (takeCase (fun _ => quick 42958324050002621 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 791448325453435 773484325208928 [53] := branch (takeCase (fun _ => quick 33514723081361827 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [43, 53] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 423332825242535 414254723564528 [53] := branch (takeCase (fun _ => quick 10602140351474471 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [43, 53] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [43, 53] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 43, 53] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 349709725200355 341591729149440 [53] := branch (takeCase (fun _ => quick 718901926150651 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [43, 53] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [43, 53] := branch (capEnd (by decide))

private lemma row_4_5_4 : certified 98951586663086495 94636759348190640 [43, 53] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 43, 53] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (takeCase row_4_5_4 (capEnd (by decide))))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [43, 53] := branch (capEnd (by decide))

private lemma row_4_6_3 : certified 81742615069506235 78177926859161280 [43, 53] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 43, 53] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (takeCase row_4_6_3 (capEnd (by decide)))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [43, 53] := branch (capEnd (by decide))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [43, 53] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 43, 53] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [43, 53] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 43, 53] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 43, 53] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 43, 53] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 34884833815 33980728320 [53] := branch (takeCase (fun _ => quick 222023106967 (by decide)) (takeCase (fun _ => quick 17446689305627 (by decide)) (takeCase (fun _ => quick 385989163207951 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 1500047854045 1461943607040 [53] := branch (takeCase (fun _ => quick 6210662150725 (by decide)) (takeCase (fun _ => quick 27678956873681 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 64502057723935 62864347392000 [53] := branch (takeCase (fun _ => quick 358875491411791 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [43, 53] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_2_1 : certified 802351177745 782972615040 [53] := branch (takeCase (fun _ => quick 8096106193793 (by decide)) (takeCase (fun _ => quick 144503360797597 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 34501100643035 33685617278880 [53] := branch (takeCase (fun _ => quick 348743356356803 (by decide)) (takeCase (fun _ => quick 18523754554833175 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_3 : certified 1483547327650505 1448499337824000 [53] := branch (takeCase (fun _ => quick 2540700123022217 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [43, 53] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 18454077088135 18009786009600 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 793525314789805 774830111731200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [43, 53] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 424443773027105 414226494084480 [53] := branch (takeCase (fun _ => quick 421438544858993 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [43, 53] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [43, 53] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 43, 53] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 662811842485 647332874496 [53] := branch (takeCase (fun _ => quick 31997923840237 (by decide)) (takeCase (fun _ => quick 1018589641782233 (by decide)) (takeCase (fun _ => quick 18832434155062933 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_2 : certified 28500909226855 27850025714112 [53] := branch (takeCase (fun _ => quick 451144118726215 (by decide)) (takeCase (fun _ => quick 54270346215756107 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_3 : certified 1225539096754765 1197565817817600 [53] := branch (takeCase (fun _ => quick 5489674558796629 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [43, 53] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 15244672377155 14915628316512 [53] := branch (takeCase (fun _ => quick 567652682272283 (by decide)) (takeCase (fun _ => quick 155082452993263 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 655520912217665 641711009162664 [53] := branch (takeCase (fun _ => quick 16892189779373537 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [43, 53] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 350627464674565 343086423482880 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [43, 53] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [43, 53] := branch (capEnd (by decide))

private lemma row_5_2_6 : certified 99211264248730985 94871532503284488 [43, 53] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 43, 53] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (takeCase row_5_2_6 (capEnd (by decide))))))))

private lemma row_5_3_1_1 : certified 12593425007215 12301023651840 [53] := branch (takeCase (fun _ => quick 9429561160447 (by decide)) (takeCase (fun _ => quick 2491669023753443 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 541517275310245 529223585748480 [53] := branch (takeCase (fun _ => quick 4749223220536957 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [43, 53] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 289648775165945 283436086644480 [53] := branch (takeCase (fun _ => quick 612680062512473 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [43, 53] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [43, 53] := branch (capEnd (by decide))

private lemma row_5_3_5 : certified 81957131335908205 78382961415682560 [43, 53] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 43, 53] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (takeCase row_5_3_5 (capEnd (by decide)))))))

private lemma row_5_4_1_1 : certified 239275075137085 233721148421376 [53] := branch (takeCase (fun _ => quick 2690406633047269 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [43, 53] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [43, 53] := branch (capEnd (by decide))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [43, 53] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 43, 53] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [43, 53] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 43, 53] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [43, 53] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 43, 53] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [43, 53] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 43, 53] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 43, 53] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 43, 53] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 453502839595 441749552640 [53] := branch (takeCase (fun _ => quick 3166370625331 (by decide)) (takeCase (fun _ => quick 190373785016519 (by decide)) (takeCase (fun _ => quick 7707435772558987 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_2 : certified 19500622102585 19005270526080 [53] := branch (takeCase (fun _ => quick 43231073528857 (by decide)) (takeCase (fun _ => quick 4944624429480917 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 838526750411155 817236672384000 [53] := branch (takeCase (fun _ => quick 3028967969487307 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [43, 53] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 10430565310685 10178645942080 [53] := branch (takeCase (fun _ => quick 57077264973125 (by decide)) (takeCase (fun _ => quick 4056326292821841 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 448514308359455 437913108371760 [53] := branch (takeCase (fun _ => quick 2738638567648079 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [43, 53] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 239903002145755 234127262899200 [53] := branch (takeCase (fun _ => quick 265 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [43, 53] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [43, 53] := branch (capEnd (by decide))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [43, 53] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 43, 53] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 8616553952305 8415328977792 [53] := branch (takeCase (fun _ => quick 92822457252961 (by decide)) (takeCase (fun _ => quick 11718747340461053 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 370511819949115 362050403521824 [53] := branch (takeCase (fun _ => quick 17824517769360739 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [43, 53] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 198180740903015 193903205196624 [53] := branch (takeCase (fun _ => quick 983689817186567 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [43, 53] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [43, 53] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 43, 53] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 163714525093795 159913338055680 [53] := branch (takeCase (fun _ => quick 156047439405115 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [43, 53] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [43, 53] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 43, 53] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [43, 53] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 43, 53] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [43, 53] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 43, 53] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [43, 53] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 43, 53] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 43, 53] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 43, 53] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 5895536914735 5742744268800 [53] := branch (takeCase (fun _ => quick 47075619586111 (by decide)) (takeCase (fun _ => quick 1320202449745187 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 253508087333605 247068520473600 [53] := branch (takeCase (fun _ => quick 994227735323197 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [43, 53] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 135597349038905 132322399193600 [53] := branch (takeCase (fun _ => quick 3057988429337 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [43, 53] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [43, 53] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 43, 53] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 112015201379965 109399278320640 [53] := branch (takeCase (fun _ => quick 1026650767074469 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [43, 53] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [43, 53] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 43, 53] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [43, 53] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 43, 53] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [43, 53] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 43, 53] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [43, 53] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 43, 53] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 43, 53] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 43, 53] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 76641979891555 74655675578880 [53] := branch (takeCase (fun _ => quick 324588732932731 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [43, 53] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2_1 : certified 1762765537505765 1720191191463360 [53] := branch (takeCase (fun _ => quick 3569345660629565 (by decide)) (capEnd (by decide)))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [43, 53] := branch (takeCase row_8_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [43, 53] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 43, 53] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1_1 : certified 1456197617939545 1422190619777664 [53] := branch (takeCase (fun _ => quick 52807290593173753 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [43, 53] := branch (takeCase row_8_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [43, 53] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 43, 53] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [43, 53] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 43, 53] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [43, 53] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 43, 53] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 43, 53] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 43, 53] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 996345738590215 970523782609920 [53] := branch (takeCase (fun _ => quick 2251848787538599 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [43, 53] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [43, 53] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 43, 53] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [43, 53] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 43, 53] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [43, 53] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 43, 53] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 43, 53] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 43, 53] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [43, 53] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [43, 53] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 43, 53] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [43, 53] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 43, 53] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3_1 : certified 108740710493113465 103801930022565120 [43, 53] := branch (capEnd (by decide))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 43, 53] := branch (takeCase row_10_3_1 (capEnd (by decide)))

private lemma row_10_4 : certified 89829282581267645 82177125321328732 [23, 43, 53] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 43, 53] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (takeCase row_10_4 (capEnd (by decide))))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [43, 53] := branch (capEnd (by decide))

private lemma row_11_1_2 : certified 90065020602329435 85892273818209600 [43, 53] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 43, 53] := branch (takeCase row_11_1_1 (takeCase row_11_1_2 (capEnd (by decide))))

private lemma row_11_2_1 : certified 74401538758446055 71012563453319040 [43, 53] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 43, 53] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 43, 53] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 43, 53] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [43, 53] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 43, 53] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 43, 53] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 43, 53] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 43, 53] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 43, 53] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 43, 53] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 43, 53] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 43, 53, 57, 65, 69, 95, 115, 129, 159, 195, 215, 247, 265, 285, 299, 345, 437, 559, 645, 689, 741, 795, 817, 897, 989, 1007, 1219, 1235, 1311, 1495, 1677, 2067, 2185, 2279, 2451, 2795, 2967, 3021, 3445, 3657, 3705, 4085, 4485, 4945, 5035, 5681, 6095, 6555, 6837, 8385, 10335, 10621, 11395, 12255, 12857, 13091, 14835, 15105, 15847, 17043, 18285, 18791, 23161, 28405, 29627, 31863, 34185, 38571, 39273, 43301, 47541, 52417, 53105, 56373, 64285, 65455, 69483, 79235, 85215, 88881, 93955, 115805, 129903, 148135, 157251, 159315, 192855, 196365, 216505, 237705, 244283, 262085, 281865, 301093, 347415, 444405, 562913, 649515, 681421, 732849, 786255, 903279, 995923, 1221415, 1505465, 1688739, 2044263, 2814565, 2987769, 3407105, 3664245, 4516395, 4979615, 8443695, 10221315, 12946999, 14938845, 38840997, 64734995]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 194204985 39 31 188996295 0 0 coinsK := by decide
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
    let n := 15*13^d*19^e*23^f*43^g*53^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*43^g*53^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 43 g*geomSum 53 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 194204985 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 53))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 55^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 55^8 ≤ m := by
      rw [show 55^8=55^7*55 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 194204985*55^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 55 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 55) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=53) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*43^g*53^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*43^g) (53^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (43^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 43),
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
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 194204985 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*43^(g-1)*53^(h-1)*m
  have en : 3*N*m = 194204985*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 53) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (38840997*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 194204985*M = 38840997*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (38840997*M) := (show Odd 38840997 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 43 by decide).pow).mul (show Odd 53 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (43, 1, false), (53, 1, false)] 55 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*43^e5*53^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := caseK
