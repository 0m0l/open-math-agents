import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private lemma z_1_1_1_1_11_49 : safe 77373985 75694080 1 49 22 :=
  scan_sound 77373985 75694080 1 49 [(7,0),(3,0),(778685041,100),(5,0),(3,0),(737985247,81),(155,0),(3,0),(5,0),(817072439,63),(3,0),(1014967027,56),(148510781,52),(3,0),(7,0),(593312267,45),(3,0),(1017059431,41),(5,0),(3,0),(586182637,35),(7,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 77373985 75694080 1 := block (n:=22) z_1_1_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_49 : safe 77373985 75694080 2 49 22 :=
  scan_sound 77373985 75694080 2 49 [(7,0),(3,0),(33126424781,0),(5,0),(3,0),(51298967981,0),(65,0),(3,0),(5,0),(155,0),(3,0),(196174325,0),(73852911701,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(111886178741,0),(7,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 77373985 75694080 2 := block (n:=22) z_1_1_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_49 : safe 77373985 75694080 3 49 22 :=
  scan_sound 77373985 75694080 3 49 [(7,0),(3,0),(1489666400569,0),(5,0),(3,0),(215193284407,0),(155,0),(3,0),(5,0),(818829972671,0),(3,0),(1949571171811,0),(65,0),(3,0),(7,0),(6011318532587,0),(3,0),(65,0),(5,0),(3,0),(7099191728317,0),(7,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 77373985 75694080 3 := block (n:=22) z_1_1_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_49 : safe 77373985 75694080 4 49 22 :=
  scan_sound 77373985 75694080 4 49 [(7,0),(3,0),(28781129319797,0),(5,0),(3,0),(87128924911925,0),(85654229822933,0),(3,0),(5,0),(96272349437909,0),(3,0),(387249961588613,0),(83457350116421,0),(3,0),(7,0),(20835057830309,0),(3,0),(546095563907093,0),(5,0),(3,0),(776543048691461,0),(7,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 77373985 75694080 4 := block (n:=22) z_1_1_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_49 : safe 77373985 75694080 5 49 22 :=
  scan_sound 77373985 75694080 5 49 [(7,0),(3,0),(1013059812939841,0),(5,0),(3,0),(4286670855652687,0),(2015,0),(3,0),(5,0),(155,0),(3,0),(16864101933349843,0),(14693566429805597,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(82502874251193997,0),(7,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 77373985 75694080 5 := block (n:=22) z_1_1_1_1_15_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_49 : safe 77373985 75694080 6 49 8 :=
  scan_sound 77373985 75694080 6 49 [(7,0),(3,0),(289193065843511645,0),(5,0),(3,0),(215,0),(109247604567224813,0),(3,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 77373985 75694080 6 := block (n:=8) z_1_1_1_1_16_49 (by decide)
private lemma row_1_1_1_1_1 : certified 77373985 75694080 [] := by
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
private lemma z_1_1_1_1_21_49 : safe 3636577295 3559198720 1 49 23 :=
  scan_sound 3636577295 3559198720 1 49 [(7,0),(3,0),(6930134879,0),(5,0),(3,0),(38294359121,0),(9455,0),(3,0),(5,0),(46811250041,0),(3,0),(36393888893,0),(974956371,0),(3,0),(7,0),(30762135781,0),(3,0),(59022517577,1),(5,0),(3,0),(40262799011,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 3636577295 3559198720 1 := block (n:=23) z_1_1_1_1_21_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_49 : safe 3636577295 3559198720 2 49 23 :=
  scan_sound 3636577295 3559198720 2 49 [(7,0),(3,0),(833010119619,0),(5,0),(3,0),(506670594275,0),(3965,0),(3,0),(5,0),(155,0),(3,0),(1640360764187,0),(1429104775867,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(4307554735963,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 3636577295 3559198720 2 := block (n:=23) z_1_1_1_1_22_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_49 : safe 3636577295 3559198720 3 49 23 :=
  scan_sound 3636577295 3559198720 3 49 [(7,0),(3,0),(29118922470167,0),(5,0),(3,0),(110446071904121,0),(9455,0),(3,0),(5,0),(178702914928753,0),(3,0),(154168621503629,0),(65,0),(3,0),(7,0),(149961802176261,0),(3,0),(65,0),(5,0),(3,0),(190968449789651,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 3636577295 3559198720 3 := block (n:=23) z_1_1_1_1_23_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_49 : safe 3636577295 3559198720 4 49 23 :=
  scan_sound 3636577295 3559198720 4 49 [(7,0),(3,0),(2589358618351515,0),(5,0),(3,0),(6241964817133531,0),(305,0),(3,0),(5,0),(6895588431321915,0),(3,0),(3703709885022859,0),(17288667362509259,0),(3,0),(7,0),(3279582147902059,0),(3,0),(25260429247577851,0),(5,0),(3,0),(13382831040283403,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 3636577295 3559198720 4 := block (n:=23) z_1_1_1_1_24_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_25_49 : safe 3636577295 3559198720 5 49 10 :=
  scan_sound 3636577295 3559198720 5 49 [(7,0),(3,0),(254097968491553423,0),(5,0),(3,0),(317933217958716641,0),(122915,0),(3,0),(5,0),(155,0)] (by decide)
private lemma b_1_1_1_1_25 : barrier 3636577295 3559198720 5 := block (n:=10) z_1_1_1_1_25_49 (by decide)
private lemma b_1_1_1_1_26 : barrier 3636577295 3559198720 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 3636577295 3559198720 [] := by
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

private lemma row_1_1_1_1 : certified 1646255 1576960 [47] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 36119581964069 (by decide)) (takeCase (fun _ => quick 215 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_49 : safe 3327081355 3256565760 1 49 23 :=
  scan_sound 3327081355 3256565760 1 49 [(7,0),(3,0),(24924517843,0),(5,0),(3,0),(22456056349,0),(155,0),(3,0),(5,0),(23624288549,0),(3,0),(20091720793,0),(25429847351,0),(3,0),(7,0),(17265647009,0),(3,0),(54476533429,1),(5,0),(3,0),(32889187399,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 3327081355 3256565760 1 := block (n:=23) z_1_1_1_2_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_49 : safe 3327081355 3256565760 2 49 23 :=
  scan_sound 3327081355 3256565760 2 49 [(7,0),(3,0),(1215710015207,0),(5,0),(3,0),(1429218156935,0),(65,0),(3,0),(5,0),(155,0),(3,0),(2881041053279,0),(3443939131775,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(458352459167,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 3327081355 3256565760 2 := block (n:=23) z_1_1_1_2_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_49 : safe 3327081355 3256565760 3 49 23 :=
  scan_sound 3327081355 3256565760 3 49 [(7,0),(3,0),(92482136378923,0),(5,0),(3,0),(10434559556389,0),(155,0),(3,0),(5,0),(123105438572477,0),(3,0),(218289496603945,0),(65,0),(3,0),(7,0),(232772974005569,0),(3,0),(65,0),(5,0),(3,0),(45239521701559,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 3327081355 3256565760 3 := block (n:=23) z_1_1_1_2_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_49 : safe 3327081355 3256565760 4 49 23 :=
  scan_sound 3327081355 3256565760 4 49 [(7,0),(3,0),(3479158756040927,0),(5,0),(3,0),(2238232367930399,0),(151006464625151,0),(3,0),(5,0),(4651461703950335,0),(3,0),(6576591307947791,0),(8151779898688847,0),(3,0),(7,0),(17438171906975087,0),(3,0),(28724615963984063,0),(5,0),(3,0),(6631831050945935,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 3327081355 3256565760 4 := block (n:=23) z_1_1_1_2_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_49 : safe 3327081355 3256565760 5 49 10 :=
  scan_sound 3327081355 3256565760 5 49 [(7,0),(3,0),(179035778993907523,0),(5,0),(3,0),(232473293565630829,0),(2015,0),(3,0),(5,0),(155,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 3327081355 3256565760 5 := block (n:=10) z_1_1_1_2_15_49 (by decide)
private lemma b_1_1_1_2_16 : barrier 3327081355 3256565760 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 3327081355 3256565760 [] := by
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

private lemma row_1_1_1_2 : certified 70788965 67845120 [47] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 9662603137 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 2482552010354159 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 3043925495 2917376000 [47] := branch (takeCase (fun _ => quick 8460920717 (by decide)) (takeCase (fun _ => quick 405322852611 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 130888796285 125447203840 [47] := branch (takeCase (fun _ => quick 364705784615 (by decide)) (takeCase (fun _ => quick 20004043989641 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 5628218240255 5394229800960 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 242013384330965 231951881477120 [47] := branch (takeCase (fun _ => quick 1437800958123359 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 38285 35840 [43, 47] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_49 : safe 2398593535 2348881920 1 49 24 :=
  scan_sound 2398593535 2348881920 1 49 [(7,0),(3,0),(15368827759,0),(5,0),(3,0),(8980735297,0),(155,0),(3,0),(5,0),(12816520169,0),(3,0),(17784711853,0),(10012707875,0),(3,0),(7,0),(37391259797,1),(3,0),(23635443385,0),(5,0),(3,0),(41265925747,1),(7,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 2398593535 2348881920 1 := block (n:=24) z_1_1_2_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_49 : safe 2398593535 2348881920 2 49 24 :=
  scan_sound 2398593535 2348881920 2 49 [(7,0),(3,0),(815617915283,0),(5,0),(3,0),(655362874547,0),(65,0),(3,0),(5,0),(155,0),(3,0),(602702310251,0),(1490441603339,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(951697499051,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 2398593535 2348881920 2 := block (n:=24) z_1_1_2_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_49 : safe 2398593535 2348881920 3 49 24 :=
  scan_sound 2398593535 2348881920 3 49 [(7,0),(3,0),(36309434938279,0),(5,0),(3,0),(89990555635177,0),(155,0),(3,0),(5,0),(99892598036321,0),(3,0),(140564709470653,0),(65,0),(3,0),(7,0),(112842873773237,0),(3,0),(65,0),(5,0),(3,0),(250746675420067,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 2398593535 2348881920 3 := block (n:=24) z_1_1_2_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_49 : safe 2398593535 2348881920 4 49 24 :=
  scan_sound 2398593535 2348881920 4 49 [(7,0),(3,0),(203680954701803,0),(5,0),(3,0),(4687694680118315,0),(5748814049223563,0),(3,0),(5,0),(1700136514056587,0),(3,0),(5106706638412763,0),(948724706862875,0),(3,0),(7,0),(10924580868781499,0),(3,0),(8816153097115979,0),(5,0),(3,0),(26084262861982811,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 2398593535 2348881920 4 := block (n:=24) z_1_1_2_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_49 : safe 2398593535 2348881920 5 49 12 :=
  scan_sound 2398593535 2348881920 5 49 [(7,0),(3,0),(126465942519606175,0),(5,0),(3,0),(85274878745720017,0),(2015,0),(3,0),(5,0),(155,0),(3,0),(367567402808819149,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 2398593535 2348881920 5 := block (n:=12) z_1_1_2_1_15_49 (by decide)
private lemma b_1_1_2_1_16 : barrier 2398593535 2348881920 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 2398593535 2348881920 [] := by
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

private lemma row_1_1_2_1 : certified 51033905 48935040 [47] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 10597552501 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 1668148877015099 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_2 : certified 2194457915 2105318880 [47] := branch (takeCase (fun _ => quick 1672732529 (by decide)) (takeCase (fun _ => quick 49398598687 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 94361690345 90529824000 [47] := branch (takeCase (fun _ => quick 809280119507 (by decide)) (takeCase (fun _ => quick 461777946781 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 4057552684835 3892783544160 [47] := branch (takeCase (fun _ => quick 28902660415481 (by decide)) (takeCase (fun _ => quick 985621707184951 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 174474765447905 167389693511040 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 1186835 1112160 [43, 47] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_3_1 : certified 1582051055 1517035520 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2015 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 68028195365 65267005440 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 2925212400695 2806515712000 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 125784133229885 120680210094080 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 36791885 34478080 [43, 47] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_4_1 : certified 49043582705 47028150400 [47] := branch (takeCase (fun _ => quick 393811388603 (by decide)) (takeCase (fun _ => quick 4911714034229 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 2108874056315 2023279288800 [47] := branch (takeCase (fun _ => quick 2850414320561 (by decide)) (takeCase (fun _ => quick 565631781076063 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 90681584421545 87002078240000 [47] := branch (takeCase (fun _ => quick 397146060573587 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 1140548435 1068821600 [43, 47] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_5_1 : certified 1520351063855 1457872711680 [47] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 65375095745765 62721660072960 [47] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_3 : certified 2811129117067895 2697064516608000 [47] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 35357001485 33133470720 [43, 47] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 47130882979505 45194054111360 [47] := branch (takeCase (fun _ => quick 26372953082747 (by decide)) (takeCase (fun _ => quick 3323766467275381 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 2026627968118715 1944371464381920 [47] := branch (takeCase (fun _ => quick 5154455351481329 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 1096067046035 1027137593440 [43, 47] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 1461057372364655 1401015677501440 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 33978078427085 31841265397760 [43, 47] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 1053320431239635 987079227331680 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 32652933368428685 30599456047283200 [43, 47] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [31, 43, 47] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_49 : safe 1470105715 1441972224 1 49 28 :=
  scan_sound 1470105715 1441972224 1 49 [(7,0),(3,0),(73056289771,0),(5,0),(3,0),(12542706565,0),(31,0),(3,0),(5,0),(8806784717,0),(3,0),(10666526113,0),(40912498799,0),(3,0),(7,0),(21560216873,1),(3,0),(117949847773,0),(5,0),(3,0),(11425599487,0),(7,0),(3,0),(5,0),(81362906375,0),(3,0),(5356708123,0),(13,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1470105715 1441972224 1 := block (n:=28) z_1_2_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_49 : safe 1470105715 1441972224 2 49 28 :=
  scan_sound 1470105715 1441972224 2 49 [(7,0),(3,0),(2204793599903,0),(5,0),(3,0),(516194242367,0),(13,0),(3,0),(5,0),(31,0),(3,0),(981828675287,0),(6946777684727,0),(3,0),(7,0),(43,0),(3,0),(19,0),(5,0),(3,0),(9623478355991,0),(7,0),(3,0),(5,0),(3991147578983,0),(3,0),(8133675828095,0),(7727399779991,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1470105715 1441972224 2 := block (n:=28) z_1_2_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_49 : safe 1470105715 1441972224 3 49 28 :=
  scan_sound 1470105715 1441972224 3 49 [(7,0),(3,0),(34439139900163,0),(5,0),(3,0),(22425600368845,0),(31,0),(3,0),(5,0),(66359263045157,0),(3,0),(144872327249137,0),(65,0),(3,0),(7,0),(116954894191049,0),(3,0),(65,0),(5,0),(3,0),(75077220810223,0),(7,0),(3,0),(5,0),(158604871310279,0),(3,0),(167216176843795,0),(65,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1470105715 1441972224 3 := block (n:=28) z_1_2_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_49 : safe 1470105715 1441972224 4 49 28 :=
  scan_sound 1470105715 1441972224 4 49 [(7,0),(3,0),(10576117372282199,0),(5,0),(3,0),(15843938238814871,0),(2692972379465591,0),(3,0),(5,0),(9161186805460343,0),(3,0),(4730488405748999,0),(4242818057962823,0),(3,0),(7,0),(46411208367814247,0),(3,0),(6956512398570551,0),(5,0),(3,0),(77473262016178055,0),(7,0),(3,0),(5,0),(31,0),(3,0),(155,0),(32359634736997511,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1470105715 1441972224 4 := block (n:=28) z_1_2_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_49 : safe 1470105715 1441972224 5 49 15 :=
  scan_sound 1470105715 1441972224 5 49 [(7,0),(3,0),(540045296619919579,0),(5,0),(3,0),(66805403262264661,0),(403,0),(3,0),(5,0),(31,0),(3,0),(2233254371666529601,0),(2272535037863213327,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1470105715 1441972224 5 := block (n:=15) z_1_2_1_1_15_49 (by decide)
private lemma b_1_2_1_1_16 : barrier 1470105715 1441972224 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1470105715 1441972224 [] := by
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

private lemma row_1_2_1_1 : certified 31278845 30041088 [47] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 37483342345 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 31 (by decide)) (takeCase (fun _ => quick 6833348376773351 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 1344990335 1292449536 [47] := branch (takeCase (fun _ => quick 48984212597 (by decide)) (takeCase (fun _ => quick 834644669083 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 31 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 57834584405 55576012800 [47] := branch (takeCase (fun _ => quick 344413154783 (by decide)) (takeCase (fun _ => quick 18513430720849 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 2486887129415 2389769233152 [47] := branch (takeCase (fun _ => quick 5311746546461 (by decide)) (takeCase (fun _ => quick 4939511790039667 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 106936146564845 102760077708288 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 727415 682752 [43, 47] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_2_1 : certified 969644195 932212512 [47] := branch (takeCase (fun _ => quick 34359334265 (by decide)) (takeCase (fun _ => quick 1620341200567 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 31 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 41694700385 40106324664 [47] := branch (takeCase (fun _ => quick 905064899435 (by decide)) (takeCase (fun _ => quick 63087732223213 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 1792872116555 1724593147200 [47] := branch (takeCase (fun _ => quick 11283538994753 (by decide)) (takeCase (fun _ => quick 85948685366479 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 77093501011865 74157526516248 [47] := branch (takeCase (fun _ => quick 1874482774089923 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 22549865 21186648 [43, 47] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_3_1 : certified 30058970045 28899526656 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 1292535711935 1243336453632 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_3 : certified 55579035613205 53464124313600 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4 : certified 2389898531367815 2298958002292224 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 699045815 656807424 [43, 47] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 931828071395 895886265120 [47] := branch (takeCase (fun _ => quick 5830436105657 (by decide)) (takeCase (fun _ => quick 163773880354615 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 40068607069985 38543470451640 [47] := branch (takeCase (fun _ => quick 267069544655531 (by decide)) (takeCase (fun _ => quick 8547571441892293 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 1722950104009355 1657389590472000 [47] := branch (takeCase (fun _ => quick 6236697218246273 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 21670420265 20361051480 [43, 47] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 28886670213245 27772475157504 [47] := branch (takeCase (fun _ => quick 19 (by decide)) (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 1242126819169535 1194847624389888 [47] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 671783028215 631192617216 [43, 47] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 895486776610595 860946730821408 [47] := branch (takeCase (fun _ => quick 33403124126654969 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 20825273874665 19566971155032 [43, 47] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 645583490114615 606576105827328 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 20013088193553065 18803859280668504 [43, 47] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [31, 43, 47] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_49 : safe 27932008585 27401256960 1 49 28 :=
  scan_sound 27932008585 27401256960 1 49 [(7,0),(3,0),(257699108809,0),(5,0),(3,0),(60397113607,0),(155,0),(3,0),(5,0),(101280858527,0),(3,0),(24254439931,0),(334387753397,0),(3,0),(7,0),(300389301587,0),(3,0),(225167753551,0),(5,0),(3,0),(209987904997,0),(7,0),(3,0),(5,0),(88262051261,0),(3,0),(460136614873,0),(65,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 27932008585 27401256960 1 := block (n:=28) z_1_3_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_49 : safe 27932008585 27401256960 2 49 28 :=
  scan_sound 27932008585 27401256960 2 49 [(7,0),(3,0),(9584651883461,0),(5,0),(3,0),(7337408352677,0),(65,0),(3,0),(5,0),(155,0),(3,0),(12273480384173,0),(17722308476429,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(37922066071661,0),(7,0),(3,0),(5,0),(16231154643677,0),(3,0),(10790178886757,0),(1495032741869,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 27932008585 27401256960 2 := block (n:=28) z_1_3_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_49 : safe 27932008585 27401256960 3 49 28 :=
  scan_sound 27932008585 27401256960 3 49 [(7,0),(3,0),(820473453123409,0),(5,0),(3,0),(302753411938207,0),(155,0),(3,0),(5,0),(1157724744923111,0),(3,0),(1359435604973419,0),(65,0),(3,0),(7,0),(2097472249750067,0),(3,0),(65,0),(5,0),(3,0),(2365209430367797,0),(7,0),(3,0),(5,0),(707118066136061,0),(3,0),(4169800978007041,0),(65,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 27932008585 27401256960 3 := block (n:=28) z_1_3_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_49 : safe 27932008585 27401256960 4 49 28 :=
  scan_sound 27932008585 27401256960 4 49 [(7,0),(3,0),(19852363862775341,0),(5,0),(3,0),(9935810528179181,0),(28716622332776333,0),(3,0),(5,0),(73123978310644109,0),(3,0),(121566826029073853,0),(24351934570189949,0),(3,0),(7,0),(97793236391133917,0),(3,0),(4461554587117517,0),(5,0),(3,0),(97031801587740989,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(376180899777962045,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 27932008585 27401256960 4 := block (n:=28) z_1_3_1_1_14_49 (by decide)
private lemma b_1_3_1_1_15 : barrier 27932008585 27401256960 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 27932008585 27401256960 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 27932008585 27401256960 [] := by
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

private lemma row_1_3_1_1 : certified 594298055 570859520 [47] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 253233504499 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 16892238716245085 (by decide)) (capEnd (by decide)))))))

private lemma row_1_3_1_2 : certified 25554816365 24559933440 [47] := branch (takeCase (fun _ => quick 155593857623 (by decide)) (takeCase (fun _ => quick 2562455572057 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_3 : certified 1098857103695 1056090112000 [47] := branch (takeCase (fun _ => quick 7543630449797 (by decide)) (takeCase (fun _ => quick 11773000007051 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_4 : certified 47250855458885 45411887790080 [47] := branch (takeCase (fun _ => quick 417693912161807 (by decide)) (takeCase (fun _ => quick 18064653689849889 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_5 : certified 2031786784732055 1952711187947520 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 13820885 12974080 [43, 47] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 18423239705 17714484480 [47] := branch (takeCase (fun _ => quick 27442105283 (by decide)) (takeCase (fun _ => quick 3630319434925 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_2_2 : certified 792199307315 762125434560 [47] := branch (takeCase (fun _ => quick 773903524553 (by decide)) (takeCase (fun _ => quick 5033521552711 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3 : certified 34064570214545 32771796288000 [47] := branch (takeCase (fun _ => quick 42115612487387 (by decide)) (takeCase (fun _ => quick 5719086438534421 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 1464776519225435 1409187642985920 [47] := branch (takeCase (fun _ => quick 2067995694766097 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 428447435 402601920 [43, 47] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 571120430855 549166858240 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 24558178526765 23626655969280 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 1056001676650895 1015958687744000 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 13281870485 12481064960 [43, 47] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 17704733356505 17024190444800 [47] := branch (takeCase (fun _ => quick 4833448292483 (by decide)) (takeCase (fun _ => quick 1306184241577709 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 761303534329715 732427102545600 [47] := branch (takeCase (fun _ => quick 5583586174760201 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 411737985035 386913419200 [43, 47] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 548846734051655 527749921628160 [47] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 12763877536085 11994316400640 [43, 47] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 395680203618635 371823808825280 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 12266086312177685 11526538073989120 [43, 47] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [31, 43, 47] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (capEnd (by decide)))))))))

private lemma row_1_4_1_1 : certified 11291663045 10846409728 [47] := branch (takeCase (fun _ => quick 363533883023 (by decide)) (takeCase (fun _ => quick 9669808859041 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 31 (by decide)) (capEnd (by decide))))))

private lemma row_1_4_1_2 : certified 485541510935 466642127616 [47] := branch (takeCase (fun _ => quick 502390144301 (by decide)) (takeCase (fun _ => quick 426392522566243 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3 : certified 20878284970205 20065857996800 [47] := branch (takeCase (fun _ => quick 135408723198983 (by decide)) (takeCase (fun _ => quick 7957243306484649 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 897766253718815 862832140371712 [47] := branch (takeCase (fun _ => quick 23658930907210133 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 262596815 246509312 [43, 47] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 350041554395 336577651872 [47] := branch (takeCase (fun _ => quick 7774432364945 (by decide)) (takeCase (fun _ => quick 398981286016351 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 15051786838985 14480488522584 [47] := branch (takeCase (fun _ => quick 421416626828723 (by decide)) (takeCase (fun _ => quick 17334408685230157 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 647226834076355 622668655963200 [47] := branch (takeCase (fun _ => quick 4703662509031193 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 8140501265 7649492088 [43, 47] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 10851288186245 10434246158336 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 466605392008535 448909726766592 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 252355539215 237141958144 [43, 47] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 336389933773595 323461969858720 [47] := branch (takeCase (fun _ => quick 2000384004026321 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 7823021715665 7351408405880 [43, 47] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 242513673185615 227893668285696 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 7517923868754065 7064703724559992 [43, 47] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [31, 43, 47] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (capEnd (by decide))))))))

private lemma row_1_5_1_1 : certified 214541597855 206081863680 [47] := branch (takeCase (fun _ => quick 485311887125 (by decide)) (takeCase (fun _ => quick 10743244634107 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 9225288707765 8866203816960 [47] := branch (takeCase (fun _ => quick 52009792456127 (by decide)) (takeCase (fun _ => quick 1986872146639729 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 396687414433895 381251447808000 [47] := branch (takeCase (fun _ => quick 257533890687677 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 4989339485 4683678720 [43, 47] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 6650789533505 6394977832320 [47] := branch (takeCase (fun _ => quick 44882336066123 (by decide)) (takeCase (fun _ => quick 2446857081817381 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 285983949940715 275129387195040 [47] := branch (takeCase (fun _ => quick 1871903328127073 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 154669524035 145340405280 [43, 47] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 206174475538655 198250752860160 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 4794755245085 4505698928640 [43, 47] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 148637412597635 139676813152800 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_5 : certified 4607759790526685 4329981354101760 [43, 47] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [31, 43, 47] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (capEnd (by decide)))))))

private lemma row_1_6_1_1 : certified 4076290359245 3915555488768 [47] := branch (takeCase (fun _ => quick 96878810210615 (by decide)) (takeCase (fun _ => quick 4042497967233401 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 175280485447535 168457875914496 [47] := branch (takeCase (fun _ => quick 7834026223522085 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 94797450215 88989897472 [43, 47] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 126365001136595 121504581260832 [47] := branch (takeCase (fun _ => quick 627782531610089 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 2938720956665 2761467755928 [43, 47] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 91100349656615 85608281368064 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_4 : certified 2824110839355065 2653859503344280 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 87547436020007015 82269647384606976 [43, 47] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [31, 43, 47] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 77449516825655 74395554365440 [47] := branch (takeCase (fun _ => quick 417875972990669 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1801151554085 1690808053760 [43, 47] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_2_1 : certified 2400935021595305 2308587046402560 [47] := branch (takeCase (fun _ => quick 5033019918830483 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2 : certified 55835698176635 52467887418240 [43, 47] := branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 1730906643475685 1626557347717120 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 53658105947746235 50423330616982400 [43, 47] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [31, 43, 47] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 1471540819687445 1413515533022208 [47] := branch (takeCase (fun _ => quick 34965203125148063 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 34221879527615 32125353023232 [43, 47] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 1060878265356065 996889861002168 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 32887226226038015 30904589608349184 [43, 47] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [31, 43, 47] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 650215711024685 610381707443200 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 20156687041765235 18940907359096800 [43, 47] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [31, 43, 47] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 12354098509469015 11597252441422592 [43, 47] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [31, 43, 47] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [31, 43, 47] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 31, 43, 47] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_49 : safe 1005861805 989429760 1 49 37 :=
  scan_sound 1005861805 989429760 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(9455,0),(3,0),(5,0),(1612667219,0),(3,0),(2815039231,0),(6419135729,0),(3,0),(7,0),(14252835959,1),(3,0),(14967843139,1),(5,0),(3,0),(17053800289,1),(7,0),(3,0),(5,0),(17891368793,1),(3,0),(17590327237,1),(65,0),(3,0),(20842781803,1),(15086561789,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 1005861805 989429760 1 := block (n:=37) z_2_1_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_49 : safe 1005861805 989429760 2 49 37 :=
  scan_sound 1005861805 989429760 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(155,0),(3,0),(358118459273,0),(32196962153,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(874204950089,0),(7,0),(3,0),(5,0),(25615852025,0),(3,0),(1044402656225,0),(613931009993,0),(3,0),(65,0),(511880558033,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 1005861805 989429760 2 := block (n:=37) z_2_1_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_49 : safe 1005861805 989429760 3 49 37 :=
  scan_sound 1005861805 989429760 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(26983395158267,0),(3,0),(3018629575087,0),(65,0),(3,0),(7,0),(23806157286359,0),(3,0),(65,0),(5,0),(3,0),(39094923927409,0),(7,0),(3,0),(5,0),(157477827160217,0),(3,0),(167010235598797,0),(65,0),(3,0),(163187117598787,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 1005861805 989429760 3 := block (n:=37) z_2_1_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_49 : safe 1005861805 989429760 4 49 37 :=
  scan_sound 1005861805 989429760 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(3453091005097193,0),(3,0),(3483688513527641,0),(4329363030437657,0),(3,0),(7,0),(6177228814496249,0),(3,0),(7997524054906409,0),(5,0),(3,0),(10257264408687833,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(11970721870714841,0),(3,0),(6315931495501193,0),(155,0),(3,0),(30127598067447545,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 1005861805 989429760 4 := block (n:=37) z_2_1_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_49 : safe 1005861805 989429760 5 49 18 :=
  scan_sound 1005861805 989429760 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(155,0),(3,0),(52291039263101791,0),(201664545876088913,0),(3,0),(7,0),(215,0),(3,0),(95,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 1005861805 989429760 5 := block (n:=18) z_2_1_1_1_15_49 (by decide)
private lemma b_2_1_1_1_16 : barrier 1005861805 989429760 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 1005861805 989429760 [] := by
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
private lemma z_2_1_1_1_21_49 : safe 47275504835 46523811840 1 49 39 :=
  scan_sound 47275504835 46523811840 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(458662022173,0),(3,0),(205838127665,0),(511207222495,0),(3,0),(7,0),(295237527097,0),(3,0),(458584436525,0),(5,0),(3,0),(111515807087,0),(7,0),(3,0),(5,0),(434028609271,0),(3,0),(752179308107,0),(65,0),(3,0),(446511029381,0),(537512055187,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_21 : barrier 47275504835 46523811840 1 := block (n:=39) z_2_1_1_1_21_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_49 : safe 47275504835 46523811840 2 49 39 :=
  scan_sound 47275504835 46523811840 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(155,0),(3,0),(30463152690631,0),(1990701698023,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(13397078907655,0),(7,0),(3,0),(5,0),(9259451614807,0),(3,0),(23507499880687,0),(84218202888583,0),(3,0),(65,0),(48595424766463,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_22 : barrier 47275504835 46523811840 2 := block (n:=39) z_2_1_1_1_22_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_49 : safe 47275504835 46523811840 3 49 39 :=
  scan_sound 47275504835 46523811840 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(694423186113781,0),(3,0),(3225007169259137,0),(65,0),(3,0),(7,0),(810353635753177,0),(3,0),(65,0),(5,0),(3,0),(3274578058179167,0),(7,0),(3,0),(5,0),(140377221261751,0),(3,0),(243338089659587,0),(65,0),(3,0),(9905486639538221,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_1_23 : barrier 47275504835 46523811840 3 := block (n:=39) z_2_1_1_1_23_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_24_49 : safe 47275504835 46523811840 4 49 23 :=
  scan_sound 47275504835 46523811840 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(5731039780972135,0),(3,0),(4518929854742263,0),(186917882090552119,0),(3,0),(7,0),(32191329156175447,0),(3,0),(52671516146614567,0),(5,0),(3,0),(43221158466052471,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_1_24 : barrier 47275504835 46523811840 4 := block (n:=23) z_2_1_1_1_24_49 (by decide)
private lemma b_2_1_1_1_25 : barrier 47275504835 46523811840 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_1_26 : barrier 47275504835 46523811840 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_2 : certified 47275504835 46523811840 [] := by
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

private lemma row_2_1_1_1 : certified 21401315 20613120 [47] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 823054364292473 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_49 : safe 43252057615 42567966720 1 49 39 :=
  scan_sound 43252057615 42567966720 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(22988509049,0),(3,0),(361757476477,0),(221226798419,0),(3,0),(7,0),(325123807973,0),(3,0),(354997786441,0),(5,0),(3,0),(38924743843,0),(7,0),(3,0),(5,0),(137877575819,0),(3,0),(731740331983,0),(65,0),(3,0),(497839469761,0),(468397146743,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 43252057615 42567966720 1 := block (n:=39) z_2_1_1_2_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_49 : safe 43252057615 42567966720 2 49 39 :=
  scan_sound 43252057615 42567966720 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(155,0),(3,0),(21703007045915,0),(23177381460155,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(52441302605147,0),(7,0),(3,0),(5,0),(11703048278123,0),(3,0),(44910633626147,0),(85981028485595,0),(3,0),(65,0),(77465655846899,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 43252057615 42567966720 2 := block (n:=39) z_2_1_1_2_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_49 : safe 43252057615 42567966720 3 49 39 :=
  scan_sound 43252057615 42567966720 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(618065390240369,0),(3,0),(1080781875351181,0),(65,0),(3,0),(7,0),(1317077524201733,0),(3,0),(65,0),(5,0),(3,0),(187188062549203,0),(7,0),(3,0),(5,0),(1371732069438539,0),(3,0),(6681076360930279,0),(65,0),(3,0),(9468424387777609,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 43252057615 42567966720 3 := block (n:=39) z_2_1_1_2_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_49 : safe 43252057615 42567966720 4 49 23 :=
  scan_sound 43252057615 42567966720 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(136594754266198331,0),(3,0),(217543047948433547,0),(16495015891757003,0),(3,0),(7,0),(262374884765270123,0),(3,0),(77333205696341243,0),(5,0),(3,0),(277552165028354315,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 43252057615 42567966720 4 := block (n:=23) z_2_1_1_2_14_49 (by decide)
private lemma b_2_1_1_2_15 : barrier 43252057615 42567966720 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 43252057615 42567966720 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 43252057615 42567966720 [] := by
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

private lemma row_2_1_1_2 : certified 920256545 886832640 [47] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 110287573573 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 39571031435 38134272000 [47] := branch (takeCase (fun _ => quick 103906715009 (by decide)) (takeCase (fun _ => quick 5754644007247 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 1701554351705 1639774164480 [47] := branch (takeCase (fun _ => quick 2879979294467 (by decide)) (takeCase (fun _ => quick 115103644877677 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 73166837123315 70510289541120 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 497705 468480 [43, 47] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_49 : safe 31181715955 30703242240 1 49 41 :=
  scan_sound 31181715955 30703242240 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(9235365965,0),(3,0),(102468062497,0),(234754984175,0),(3,0),(7,0),(89604198569,0),(3,0),(201292391005,0),(5,0),(3,0),(418306916479,0),(7,0),(3,0),(5,0),(32207774087,0),(3,0),(287258692507,0),(65,0),(3,0),(425412999733,0),(317892139619,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(17056794713,0),(3,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 31181715955 30703242240 1 := block (n:=41) z_2_1_2_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_49 : safe 31181715955 30703242240 2 49 41 :=
  scan_sound 31181715955 30703242240 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(155,0),(3,0),(19697616353111,0),(30391770858359,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(4911837144215,0),(7,0),(3,0),(5,0),(9120967542503,0),(3,0),(62127237307391,0),(59337862008599,0),(3,0),(65,0),(12732311665679,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(88739708761895,0),(3,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 31181715955 30703242240 2 := block (n:=41) z_2_1_2_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_49 : safe 31181715955 30703242240 3 49 41 :=
  scan_sound 31181715955 30703242240 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(709082901777317,0),(3,0),(412800053304433,0),(65,0),(3,0),(7,0),(1444562166758729,0),(3,0),(65,0),(5,0),(3,0),(2413565443767919,0),(7,0),(3,0),(5,0),(4601089906630727,0),(3,0),(308664094472851,0),(65,0),(3,0),(4563649071702877,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(303627224686937,0),(3,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 31181715955 30703242240 3 := block (n:=41) z_2_1_2_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_49 : safe 31181715955 30703242240 4 49 27 :=
  scan_sound 31181715955 30703242240 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(25211700716369399,0),(3,0),(991588034944391,0),(32476192594256327,0),(3,0),(7,0),(228727970147199719,0),(3,0),(147857597113969847,0),(5,0),(3,0),(111254354100865031,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 31181715955 30703242240 4 := block (n:=27) z_2_1_2_1_14_49 (by decide)
private lemma b_2_1_2_1_15 : barrier 31181715955 30703242240 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 31181715955 30703242240 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 31181715955 30703242240 [] := by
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

private lemma row_2_1_2_1 : certified 663440765 639650880 [47] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 113446235401 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 28527952895 27519525360 [47] := branch (takeCase (fun _ => quick 29001616373 (by decide)) (takeCase (fun _ => quick 400645560475 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 1226701974485 1183354128000 [47] := branch (takeCase (fun _ => quick 5868894918239 (by decide)) (takeCase (fun _ => quick 487273997981137 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_4 : certified 52748184902855 50884242041520 [47] := branch (takeCase (fun _ => quick 471205309607069 (by decide)) (takeCase (fun _ => quick 11980381188635683 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5 : certified 2268171950822765 2188022422322880 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 15428855 14537520 [43, 47] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 20566663715 19829821440 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 2015 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_3_2 : certified 884366539745 853132999680 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3 : certified 38027761209035 36685169664000 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 1635193731988505 1577462746229760 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 478294505 450677760 [43, 47] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 637566575165 614725108800 [47] := branch (takeCase (fun _ => quick 141920441831 (by decide)) (takeCase (fun _ => quick 69545432424073 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 27415362732095 26447150703600 [47] := branch (takeCase (fun _ => quick 49098132843317 (by decide)) (takeCase (fun _ => quick 3240089085380971 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 1178860597480085 1137241451280000 [47] := branch (takeCase (fun _ => quick 5698113650887199 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 14827129655 13971025200 [43, 47] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 19764563830115 19056479016960 [47] := branch (takeCase (fun _ => quick 95 (by decide)) (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 849876244694945 819861699525120 [47] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 459641019305 433101795840 [43, 47] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 612701478733565 590750850169920 [47] := branch (takeCase (fun _ => quick 5327576832071591 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 14248871598455 13426155685680 [43, 47] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 441715019552105 416210826270720 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 13693165606115255 12902535614406960 [43, 47] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [31, 43, 47] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (capEnd (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_49 : safe 19111374295 18848636928 1 49 48 :=
  scan_sound 19111374295 18848636928 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(651590932331,0),(3,0),(7,0),(79112986253,0),(3,0),(693898950673,0),(5,0),(3,0),(215083073851,0),(7,0),(3,0),(5,0),(860349925475,0),(3,0),(903910650823,0),(13,0),(3,0),(1130140495177,0),(157634269103,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(1998759104257,0),(7,0),(3,0),(2524559606443,0),(338405584361,0),(3,0),(11,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 19111374295 18848636928 1 := block (n:=48) z_2_2_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_49 : safe 19111374295 18848636928 2 49 48 :=
  scan_sound 19111374295 18848636928 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(52588360516115,0),(3,0),(7,0),(43,0),(3,0),(19,0),(5,0),(3,0),(108386314648499,0),(7,0),(3,0),(5,0),(157807909105475,0),(3,0),(184782697276091,0),(95318584896563,0),(3,0),(13,0),(180519683897099,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(175565418976043,0),(7,0),(3,0),(312431557735571,0),(13,0),(3,0),(11,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 19111374295 18848636928 2 := block (n:=48) z_2_2_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_49 : safe 19111374295 18848636928 3 49 48 :=
  scan_sound 19111374295 18848636928 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(65,0),(3,0),(7,0),(972773495408045,0),(3,0),(65,0),(5,0),(3,0),(110844461087467,0),(7,0),(3,0),(5,0),(3210925806322211,0),(3,0),(18184020087559327,0),(65,0),(3,0),(2190977870863633,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(5162730644443705,0),(7,0),(3,0),(5120143456390459,0),(6065093234829809,0),(3,0),(11,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 19111374295 18848636928 3 := block (n:=48) z_2_2_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_49 : safe 19111374295 18848636928 4 49 32 :=
  scan_sound 19111374295 18848636928 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(365777932719354275,0),(3,0),(7,0),(648058368970391363,0),(3,0),(329749061905895507,0),(5,0),(3,0),(747014327324200163,0),(7,0),(3,0),(5,0),(31,0),(3,0),(155,0),(878650971469061603,0),(3,0),(1824565636296009587,0),(31,0),(3,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 19111374295 18848636928 4 := block (n:=32) z_2_2_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_15_49 : safe 19111374295 18848636928 5 49 1 :=
  scan_sound 19111374295 18848636928 5 49 [(7,0)] (by decide)
private lemma b_2_2_1_1_15 : barrier 19111374295 18848636928 5 := block (n:=1) z_2_2_1_1_15_49 (by decide)
private lemma b_2_2_1_1_16 : barrier 19111374295 18848636928 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 19111374295 18848636928 [] := by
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

private lemma row_2_2_1_1 : certified 406624985 392679936 [47] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 272604106477 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 31 (by decide)) (takeCase (fun _ => quick 27639518045683139 (by decide)) (capEnd (by decide)))))))

private lemma row_2_2_1_2 : certified 17484874355 16894161792 [47] := branch (takeCase (fun _ => quick 655844314121 (by decide)) (takeCase (fun _ => quick 11620243285447 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 31 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_3 : certified 751849597265 726457881600 [47] := branch (takeCase (fun _ => quick 5508364648091 (by decide)) (takeCase (fun _ => quick 44016894467413 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_4 : certified 32329532682395 31237697833344 [47] := branch (takeCase (fun _ => quick 70368433658705 (by decide)) (takeCase (fun _ => quick 62318710482631039 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 1390169905342985 1343221015758336 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 9456395 8924544 [43, 47] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 12605374535 12185349264 [47] := branch (takeCase (fun _ => quick 532221685277 (by decide)) (takeCase (fun _ => quick 22979670177283 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 31 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_2 : certified 542031105005 524246958108 [47] := branch (takeCase (fun _ => quick 6585355583831 (by decide)) (takeCase (fun _ => quick 1077166449714385 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 23307337515215 22542896138400 [47] := branch (takeCase (fun _ => quick 211548811777541 (by decide)) (takeCase (fun _ => quick 6345673831453963 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 1002215513154245 969344810890956 [47] := branch (takeCase (fun _ => quick 11742102162613967 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 293148245 276939756 [43, 47] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 390766610585 377758098432 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 16802964255155 16252183643904 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 722527462971665 698852482099200 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 9087595595 8585411328 [43, 47] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 12113764928135 11710513322640 [47] := branch (takeCase (fun _ => quick 4417960382813 (by decide)) (takeCase (fun _ => quick 3938862865262563 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 520891891909805 503818220903580 [47] := branch (takeCase (fun _ => quick 2254879144385495 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 281715463445 266148030060 [43, 47] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 375526712772185 363025925273088 [47] := branch (takeCase (fun _ => quick 19 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 8733179366795 8250589210752 [43, 47] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 270728560370645 255768265812204 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_7 : certified 8392585371489995 7928816240457216 [43, 47] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [31, 43, 47] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (capEnd (by decide)))))))))

private lemma row_2_3_1_1 : certified 7725874715 7461949440 [47] := branch (takeCase (fun _ => quick 16658606801 (by decide)) (takeCase (fun _ => quick 558921045247 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 332212612745 321033415680 [47] := branch (takeCase (fun _ => quick 1082026166003 (by decide)) (takeCase (fun _ => quick 103750967588989 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 14285142348035 13804606464000 [47] := branch (takeCase (fun _ => quick 60686893639769 (by decide)) (takeCase (fun _ => quick 1593461651355127 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 614261120965505 593598247541760 [47] := branch (takeCase (fun _ => quick 264479476265867 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 179671505 169589760 [43, 47] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 239502116165 231553618560 [47] := branch (takeCase (fun _ => quick 1820434630415 (by decide)) (takeCase (fun _ => quick 21280574817313 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 10298590995095 9962068180320 [47] := branch (takeCase (fun _ => quick 6652334799533 (by decide)) (takeCase (fun _ => quick 3427389735524803 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 442839412789085 428374194336000 [47] := branch (takeCase (fun _ => quick 3647175306020999 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 5569816655 5262582240 [43, 47] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 7424565601115 7178395361280 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 319256320847945 308834145884160 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 172664316305 163145349120 [43, 47] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 230161533634565 222530489385600 [47] := branch (takeCase (fun _ => quick 835492530589391 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 5352593805455 5057511122400 [43, 47] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 165930407969105 156782850094080 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_6 : certified 5143842647042255 4860268358216160 [43, 47] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [31, 43, 47] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (capEnd (by decide))))))))

private lemma row_2_4_1_1 : certified 146791619585 141778070016 [47] := branch (takeCase (fun _ => quick 3463534628363 (by decide)) (takeCase (fun _ => quick 154889311574245 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 6312039642155 6099679239552 [47] := branch (takeCase (fun _ => quick 286915867234721 (by decide)) (takeCase (fun _ => quick 5275708334255407 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 271417704612665 262289429529600 [47] := branch (takeCase (fun _ => quick 987336684960611 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 3413758595 3222228864 [43, 47] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 4550540207135 4399550735184 [47] := branch (takeCase (fun _ => quick 166149854113685 (by decide)) (takeCase (fun _ => quick 2351397476468059 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 195673228906805 189280671402348 [47] := branch (takeCase (fun _ => quick 567080855205311 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 105826516445 99989789436 [43, 47] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 141066746421185 136390503355392 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 3280622009795 3099784167168 [43, 47] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4 : certified 101699282303645 96093409876860 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_5 : certified 3152677751412995 2978895806877312 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 97733010293802845 92345770113891324 [43, 47] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [31, 43, 47] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 2789040772115 2693784360960 [47] := branch (takeCase (fun _ => quick 5548549523753 (by decide)) (takeCase (fun _ => quick 1146776084864551 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 119928753200945 115893949893120 [47] := branch (takeCase (fun _ => quick 456703274311163 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 64861413305 61222371840 [43, 47] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 86460263935565 83591495951040 [47] := branch (takeCase (fun _ => quick 290847007643063 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 2010703812455 1899806726160 [43, 47] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_3_1 : certified 2680268182002515 2591420555243520 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 62331818186105 58895921710080 [43, 47] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 1932286363769255 1825775486211600 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 59900877276846905 56599041985758720 [43, 47] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [31, 43, 47] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 52991774670185 51181903888896 [47] := branch (takeCase (fun _ => quick 1887951524753747 (by decide)) (takeCase (fun _ => quick 31873135446914077 (by decide)) (capEnd (by decide))))

private lemma row_2_6_1_2 : certified 2278646310817955 2201985092310912 [47] := branch (takeCase (fun _ => quick 40721508465753977 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 1232366852795 1163225088384 [43, 47] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 1642745014775735 1588238455052304 [47] := branch (takeCase (fun _ => quick 25940783709135437 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 38203372436645 36096328523916 [43, 47] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 1184304545535995 1119022535025408 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 36713440911615845 34689734936571660 [43, 47] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [31, 43, 47] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 1006843718733515 972456174919680 [47] := branch (takeCase (fun _ => quick 1915741638119873 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 23414970203105 22101276702720 [43, 47] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 725864076296255 685830242681280 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 22501786365183905 21261428188016640 [43, 47] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [31, 43, 47] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 444884433858995 419924257375104 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 13791417449628845 13030774611671196 [43, 47] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [31, 43, 47] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 8452804243320905 7978560890150400 [43, 47] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [31, 43, 47] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [31, 43, 47] := branch (capEnd (by decide))

private lemma row_2_11 : certified 98434268768995055 90008140042023840 [31, 43, 47] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 31, 43, 47] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (takeCase row_2_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_49 : safe 13076203465 12867993600 1 49 39 :=
  scan_sound 13076203465 12867993600 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(138035005151,0),(3,0),(53847876667,0),(266031989,0),(3,0),(7,0),(69244334483,0),(3,0),(114154482319,0),(5,0),(3,0),(136647855013,0),(7,0),(3,0),(5,0),(190168939901,0),(3,0),(253577089177,0),(65,0),(3,0),(233152313431,0),(84186097073,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 13076203465 12867993600 1 := block (n:=39) z_3_1_1_1_11_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_49 : safe 13076203465 12867993600 2 49 39 :=
  scan_sound 13076203465 12867993600 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(155,0),(3,0),(11776060000877,0),(11989941768653,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(20253212613677,0),(7,0),(3,0),(5,0),(11609262178973,0),(3,0),(19931185093157,0),(11567503768493,0),(3,0),(65,0),(2749352171477,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 13076203465 12867993600 2 := block (n:=39) z_3_1_1_1_12_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_49 : safe 13076203465 12867993600 3 49 39 :=
  scan_sound 13076203465 12867993600 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(637702039520039,0),(3,0),(94414923648427,0),(65,0),(3,0),(7,0),(936993424834163,0),(3,0),(65,0),(5,0),(3,0),(158625972363253,0),(7,0),(3,0),(5,0),(2134985885899709,0),(3,0),(1376910695315137,0),(65,0),(3,0),(1385949836109199,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 13076203465 12867993600 3 := block (n:=39) z_3_1_1_1_13_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_49 : safe 13076203465 12867993600 4 49 36 :=
  scan_sound 13076203465 12867993600 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(34513183296595277,0),(3,0),(16028136997846397,0),(42175765457837117,0),(3,0),(7,0),(8901849380508317,0),(3,0),(79223371011197837,0),(5,0),(3,0),(22440298499344637,0),(7,0),(3,0),(5,0),(155,0),(3,0),(155,0),(43321123999447037,0),(3,0),(287381909847451757,0),(155,0),(3,0),(181419816592894877,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 13076203465 12867993600 4 := block (n:=36) z_3_1_1_1_14_49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_15_49 : safe 13076203465 12867993600 5 49 3 :=
  scan_sound 13076203465 12867993600 5 49 [(7,0),(3,0),(0,0)] (by decide)
private lemma b_3_1_1_1_15 : barrier 13076203465 12867993600 5 := block (n:=3) z_3_1_1_1_15_49 (by decide)
private lemma b_3_1_1_1_16 : barrier 13076203465 12867993600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 13076203465 12867993600 [] := by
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

private lemma row_3_1_1_1 : certified 278217095 268083200 [47] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 32449711411 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 9371413349434397 (by decide)) (capEnd (by decide)))))))

private lemma row_3_1_1_2 : certified 11963335085 11533670400 [47] := branch (takeCase (fun _ => quick 65186077079 (by decide)) (takeCase (fun _ => quick 3114594515737 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_3 : certified 514423408655 495953920000 [47] := branch (takeCase (fun _ => quick 2890385959493 (by decide)) (takeCase (fun _ => quick 137046080719819 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4 : certified 22120206572165 21326024652800 [47] := branch (takeCase (fun _ => quick 171211314157391 (by decide)) (takeCase (fun _ => quick 8233128834831073 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 951168882603095 917019066163200 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 6470165 6092800 [43, 47] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 8624729945 8318956800 [47] := branch (takeCase (fun _ => quick 40050258947 (by decide)) (takeCase (fun _ => quick 605622592621 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 370863387635 357904209600 [47] := branch (takeCase (fun _ => quick 2150155875209 (by decide)) (takeCase (fun _ => quick 124264399671367 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 15947125668305 15390070080000 [47] := branch (takeCase (fun _ => quick 12341700229403 (by decide)) (takeCase (fun _ => quick 2360509932699349 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 685726403737115 661773202507200 [47] := branch (takeCase (fun _ => quick 556972666962641 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 200575115 189067200 [43, 47] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 267366628295 257896038400 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 11496765016685 11095390924800 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 494360895717455 477107671040000 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 6217828565 5861273600 [43, 47] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 8288365477145 7994785568000 [47] := branch (takeCase (fun _ => quick 12381697759427 (by decide)) (takeCase (fun _ => quick 2342701591437741 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 356399715517235 343957479096000 [47] := branch (takeCase (fun _ => quick 2250497250015689 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 192752685515 181699672000 [43, 47] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 256939329791495 247838360985600 [47] := branch (takeCase (fun _ => quick 95 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 5975333250965 5632690022400 [43, 47] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6 : certified 185235330779915 174613390884800 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_7 : certified 5742295254177365 5413015117619200 [43, 47] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [31, 43, 47] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (capEnd (by decide)))))))))

private lemma row_3_2_1_1 : certified 5286124805 5106984960 [47] := branch (takeCase (fun _ => quick 22057906127 (by decide)) (takeCase (fun _ => quick 1761488122465 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 227303366615 219716421120 [47] := branch (takeCase (fun _ => quick 1494698006765 (by decide)) (takeCase (fun _ => quick 3698728909219 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 9774044764445 9447922176000 [47] := branch (takeCase (fun _ => quick 47726113810247 (by decide)) (takeCase (fun _ => quick 1665055869930601 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 420283924871135 406260769635840 [47] := branch (takeCase (fun _ => quick 701859990096725 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 122933135 116067840 [43, 47] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 163869868955 158476127040 [47] := branch (takeCase (fun _ => quick 883742193233 (by decide)) (takeCase (fun _ => quick 56991982246015 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 7046404365065 6818075192880 [47] := branch (takeCase (fun _ => quick 6578046347891 (by decide)) (takeCase (fun _ => quick 368345031934381 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 302995387697795 293180835024000 [47] := branch (takeCase (fun _ => quick 1058579180542937 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 3810927185 3601730160 [43, 47] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 5079965937605 4912919531520 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 218438535317015 211367197117440 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 118138742735 111657262080 [43, 47] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 157478944065755 152300665070400 [47] := branch (takeCase (fun _ => quick 402578993279633 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 3662301024785 3461378751600 [43, 47] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_5 : certified 113531331768335 107302744926720 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_6 : certified 3519471284818385 3326385096355440 [43, 47] := branch (capEnd (by decide))

private lemma row_3_2_7 : certified 109103609829369935 103117937990645760 [43, 47] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [31, 43, 47] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 100436371295 97046118400 [47] := branch (takeCase (fun _ => quick 919976321237 (by decide)) (takeCase (fun _ => quick 43754749348411 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 4318763965685 4175188684800 [47] := branch (takeCase (fun _ => quick 3819365425919 (by decide)) (takeCase (fun _ => quick 381871176488497 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 185706850524455 179535319040000 [47] := branch (takeCase (fun _ => quick 1665872436914813 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 2335729565 2205593600 [43, 47] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 3113527510145 3011462361600 [47] := branch (takeCase (fun _ => quick 19199728611467 (by decide)) (takeCase (fun _ => quick 980966279267941 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 133881682936235 129561323875200 [47] := branch (takeCase (fun _ => quick 425265160253729 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 72407616515 68442326400 [43, 47] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 96519352814495 93358365900800 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 2244636111965 2121781043200 [43, 47] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_4 : certified 69583719470915 65775281264000 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 2157095303598365 2039033788108800 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 66869954411549315 63210047500297600 [43, 47] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [31, 43, 47] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1908291054605 1843889653760 [47] := branch (takeCase (fun _ => quick 6345182840951 (by decide)) (takeCase (fun _ => quick 7879340436025 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 82056515348015 79329161694720 [47] := branch (takeCase (fun _ => quick 298609755260645 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 44378861735 41906583040 [43, 47] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_2_1 : certified 59157022692755 57218200818240 [47] := branch (takeCase (fun _ => quick 526302089722025 (by decide)) (takeCase (fun _ => quick 8286654127059367 (by decide)) (capEnd (by decide))))

private lemma row_3_4_2_2 : certified 2543751975788465 2461683048839280 [47] := branch (takeCase (fun _ => quick 2342677628139899 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 1375744713785 1300413654960 [43, 47] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 1833867703475405 1773821846917120 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 42648086127335 40314132884480 [43, 47] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 1322090669947385 1249739428999600 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 40984810768368935 38741923608568320 [43, 47] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [31, 43, 47] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 36257530037495 35033916825600 [47] := branch (takeCase (fun _ => quick 229343451531917 (by decide)) (takeCase (fun _ => quick 13420484504155651 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_2 : certified 1559073791612285 1507254648883200 [47] := branch (takeCase (fun _ => quick 2137765870914599 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 843198372965 796225382400 [43, 47] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 1123983431162345 1087146231494400 [47] := branch (takeCase (fun _ => quick 6548117434560467 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 26139149561915 24707868897600 [43, 47] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 810313636419365 765968817868800 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 25119722729000315 23745058235976000 [43, 47] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [31, 43, 47] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 688893070712405 665644433090560 [47] := branch (takeCase (fun _ => quick 3037746844507871 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 16020769086335 15128282570240 [43, 47] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 496643841676385 469449518507760 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 15395959091967935 14553407832570880 [43, 47] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [31, 43, 47] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 304394612640365 287437369139200 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 9436232991851315 8919540861100800 [43, 47] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [31, 43, 47] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 5783497640166935 5461310013949440 [43, 47] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [31, 43, 47] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9_1 : certified 109886455163171765 103764890265344000 [43, 47] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [31, 43, 47] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [31, 43, 47] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 31, 43, 47] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 3616822235 3485194240 [47] := branch (takeCase (fun _ => quick 2535954833 (by decide)) (takeCase (fun _ => quick 1002173360703 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 155523356105 149942561280 [47] := branch (takeCase (fun _ => quick 520371213107 (by decide)) (takeCase (fun _ => quick 16151271856189 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 6687504312515 6447609344000 [47] := branch (takeCase (fun _ => quick 16161905249561 (by decide)) (takeCase (fun _ => quick 2852354694577463 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 287562685438145 277247281000960 [47] := branch (takeCase (fun _ => quick 992895669174731 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 84112145 79208960 [43, 47] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 112121489285 108149933760 [47] := branch (takeCase (fun _ => quick 881554883663 (by decide)) (takeCase (fun _ => quick 32866882750945 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 4821224039255 4652905104720 [47] := branch (takeCase (fun _ => quick 25639551462509 (by decide)) (takeCase (fun _ => quick 1434986667166243 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 207312633687965 200077377456000 [47] := branch (takeCase (fun _ => quick 1314960110885831 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 2607476495 2457953040 [43, 47] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 3475766167835 3352756858880 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 149457945216905 144244743951360 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 80831771345 76199019520 [43, 47] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 107748751202885 103935571537600 [47] := branch (takeCase (fun _ => quick 201194375066639 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 2505784911695 2362172080400 [43, 47] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_5 : certified 77679332262545 73227336967680 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_6 : certified 2408059300138895 2270047448473360 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 74649838304305745 70371470905149440 [43, 47] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [31, 43, 47] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 68719622465 66392950272 [47] := branch (takeCase (fun _ => quick 1413728255051 (by decide)) (takeCase (fun _ => quick 95729160369829 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 2954943765995 2856405792384 [47] := branch (takeCase (fun _ => quick 95712838853729 (by decide)) (takeCase (fun _ => quick 588632798871151 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 127062581937785 122826958003200 [47] := branch (takeCase (fun _ => quick 780264791923619 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1598130755 1508930688 [43, 47] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 2130308296415 2060256238128 [47] := branch (takeCase (fun _ => quick 70291487233109 (by decide)) (takeCase (fun _ => quick 1818948412260811 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 91603256745845 88637842244916 [47] := branch (takeCase (fun _ => quick 1129801382842751 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 49542053405 46824005412 [43, 47] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_3_1 : certified 66039557188865 63870018161664 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_2 : certified 2839700959121195 2747862372273408 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 1535803655555 1451591321856 [43, 47] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 2047226272854815 1979972637791280 [47] := branch (takeCase (fun _ => quick 7911443108329109 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 47609913322205 44999378131620 [43, 47] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 1475907312988355 1394980769234304 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 45753126702639005 43244403893417508 [43, 47] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [31, 43, 47] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 1305672826835 1261640314880 [47] := branch (takeCase (fun _ => quick 8015807031785 (by decide)) (takeCase (fun _ => quick 406332831562087 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_4_3_1_2 : certified 56143931553905 54279207183360 [47] := branch (takeCase (fun _ => quick 276714498760763 (by decide)) (takeCase (fun _ => quick 1701708560144821 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_3 : certified 2414189056817915 2334034582528000 [47] := branch (takeCase (fun _ => quick 7704084208126001 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 30364484345 28673643520 [43, 47] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 40475857631885 39150276021120 [47] := branch (takeCase (fun _ => quick 182850486443255 (by decide)) (takeCase (fun _ => quick 1468443952910137 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2 : certified 1740461878171055 1684351647908640 [47] := branch (takeCase (fun _ => quick 12303166701184613 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 941299014695 889779000480 [43, 47] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 1254751586588435 1213697982914560 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 29180269455545 27584045066240 [43, 47] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 904588353121895 855106293104800 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 28042238946778745 26508295982300160 [43, 47] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [31, 43, 47] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 24807783709865 23971340242432 [47] := branch (takeCase (fun _ => quick 134835774383507 (by decide)) (takeCase (fun _ => quick 11583576325937117 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 1066734699524195 1031312433611904 [47] := branch (takeCase (fun _ => quick 9097446632858681 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 576925202555 544803187328 [43, 47] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 769041295005815 743860651897968 [47] := branch (takeCase (fun _ => quick 2839153842036749 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 17884681279205 16905923906772 [43, 47] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 554425119655355 524100666209536 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 17187178709316005 16247137677595220 [43, 47] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [31, 43, 47] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 471347890487435 455455638865920 [47] := branch (takeCase (fun _ => quick 2239890932028545 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 10961578848545 10351264519680 [43, 47] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 339808944304895 321212677126320 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 10534077273451745 9957916467932160 [43, 47] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [31, 43, 47] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 208269998122355 196674029834368 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 6456369941793005 6103040988297732 [43, 47] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [31, 43, 47] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1 : certified 3957129964324745 3736806570813440 [43, 47] := branch (capEnd (by decide))

private lemma row_4_7_2 : certified 122671028894067095 115957778900554560 [43, 47] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [31, 43, 47] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 75185469322170155 70999324849415808 [43, 47] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [31, 43, 47] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [31, 43, 47] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 31, 43, 47] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 47018689055 45307637760 [47] := branch (takeCase (fun _ => quick 97419877013 (by decide)) (takeCase (fun _ => quick 16206976003195 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 2021803629365 1949258142720 [47] := branch (takeCase (fun _ => quick 16429339897919 (by decide)) (takeCase (fun _ => quick 573688590563569 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 86937556062695 83819129856000 [47] := branch (takeCase (fun _ => quick 541666314727997 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 1093457885 1029719040 [43, 47] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_2_1 : certified 1457579360705 1405952634240 [47] := branch (takeCase (fun _ => quick 8811824279243 (by decide)) (takeCase (fun _ => quick 356348193150373 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 62675912510315 60487916741280 [47] := branch (takeCase (fun _ => quick 503872446663137 (by decide)) (takeCase (fun _ => quick 129379965323599 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_3 : certified 2695064237943545 2601012373344000 [47] := branch (takeCase (fun _ => quick 14322965114737187 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 33897194435 31953468960 [43, 47] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 45184960181855 43585947525120 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 1942953287819765 1875186333296640 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 1050813027485 990589716480 [43, 47] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 1400733765637505 1351165789142400 [47] := branch (takeCase (fun _ => quick 7212986279482763 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 32575203852035 30708313389600 [43, 47] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 1009831319413085 951957747256320 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 31304770901805635 29510690197124640 [43, 47] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [31, 43, 47] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 893355092045 863110499328 [47] := branch (takeCase (fun _ => quick 25850511630263 (by decide)) (takeCase (fun _ => quick 1938398358355705 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_5_2_1_2 : certified 38414268957935 37133367618816 [47] := branch (takeCase (fun _ => quick 1056172542061733 (by decide)) (takeCase (fun _ => quick 2229931950404971 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_3 : certified 1651813565191205 1596754423756800 [47] := branch (takeCase (fun _ => quick 9250377650826863 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 20775699815 19616147712 [43, 47] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 27694007853395 26783397682272 [47] := branch (takeCase (fun _ => quick 8810699022185 (by decide)) (takeCase (fun _ => quick 1914345606676039 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 1190842337695985 1152294813921384 [47] := branch (takeCase (fun _ => quick 8690936139459515 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 644046694265 608713583688 [43, 47] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 858514243455245 830312300353536 [47] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 19965447522215 18870734098944 [43, 47] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 618928873188665 584993370071880 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 19186795068848615 18134795085232896 [43, 47] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [31, 43, 47] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 16973746748855 16401364869120 [47] := branch (takeCase (fun _ => quick 99408189046349 (by decide)) (takeCase (fun _ => quick 1009438042984003 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 729871110200765 705631447664640 [47] := branch (takeCase (fun _ => quick 2040630447048551 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 394738296485 372758292480 [43, 47] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 526186149214505 508954853594880 [47] := branch (takeCase (fun _ => quick 526674793243667 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 12236887191035 11567155763520 [43, 47] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 379343502922085 358593477365760 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 11759648590584635 11116409447035200 [43, 47] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [31, 43, 47] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1 : certified 322501188228245 311628197895168 [47] := branch (takeCase (fun _ => quick 1496028799734815 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 7500027633215 7082459043072 [43, 47] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 232500856629665 219777557180328 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 7207526555519615 6813325599435264 [43, 47] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [31, 43, 47] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1 : certified 142500525031085 134566773304320 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 4417516275963635 4175775184099680 [43, 47] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 136943004554872685 129453235918755840 [43, 47] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [31, 43, 47] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2707509975590615 2556768744268032 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_6_2 : certified 83932809243309065 79339730095567368 [43, 47] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [31, 43, 47] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 51442689536221685 48578606192578560 [43, 47] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [31, 43, 47] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [31, 43, 47] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 31, 43, 47] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 611242957715 588999403520 [47] := branch (takeCase (fun _ => quick 2267246434985 (by decide)) (takeCase (fun _ => quick 157724632798375 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_2 : certified 26283447181745 25340360701440 [47] := branch (takeCase (fun _ => quick 65299415765627 (by decide)) (takeCase (fun _ => quick 1799584477174645 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 1130188228815035 1089648896512000 [47] := branch (takeCase (fun _ => quick 5937078516694769 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 14214952505 13386350080 [43, 47] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 18948531689165 18277387740480 [47] := branch (takeCase (fun _ => quick 6474230499383 (by decide)) (takeCase (fun _ => quick 743210781383161 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 814786862634095 786343068016560 [47] := branch (takeCase (fun _ => quick 2282003208004901 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 440663527655 415395175920 [43, 47] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 587404482364115 566617426186240 [47] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 13660569357305 12877668776960 [43, 47] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 423477650076455 399208150409200 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 13127807152370105 12375453081008640 [43, 47] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [31, 43, 47] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1 : certified 11613616196585 11220438637056 [47] := branch (takeCase (fun _ => quick 440194883094995 (by decide)) (takeCase (fun _ => quick 20578578464932765 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 499385496453155 482733871362432 [47] := branch (takeCase (fun _ => quick 14349815337316601 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 270084097595 255009969024 [43, 47] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 360022102094135 348184236456144 [47] := branch (takeCase (fun _ => quick 3417250288667597 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 8372607025445 7913278101276 [43, 47] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 259550817788795 245319590201088 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 8046075351452645 7604915265295260 [43, 47] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [31, 43, 47] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (capEnd (by decide))))))

private lemma row_6_3_1_1 : certified 220658707735115 213217784074240 [47] := branch (takeCase (fun _ => quick 523656444897089 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 5131597854305 4845858728960 [43, 47] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 159079533483455 150373053683040 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 4931465537987105 4661716097259520 [43, 47] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [31, 43, 47] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (capEnd (by decide)))))

private lemma row_6_4_1 : certified 97500359231795 92071985167744 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 3022511136185645 2857108789736556 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 93697845221754995 88573249731369728 [43, 47] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [31, 43, 47] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1852506825404105 1749368387504640 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 57427711587527255 54285087774753360 [43, 47] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [31, 43, 47] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 35197629682677995 33238000031905664 [43, 47] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [31, 43, 47] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [31, 43, 47] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 31, 43, 47] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 7946158450295 7656992358400 [47] := branch (takeCase (fun _ => quick 41381816041997 (by decide)) (takeCase (fun _ => quick 2158099583628931 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 341684813362685 329424693964800 [47] := branch (takeCase (fun _ => quick 2134145399173799 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 184794382565 174022553600 [43, 47] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 246330911959145 237606044121600 [47] := branch (takeCase (fun _ => quick 1463845137721427 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 5728625859515 5400137366400 [43, 47] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 177587401644965 167409696563200 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 5505209450993915 5189706031664000 [43, 47] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [31, 43, 47] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (capEnd (by decide))))))

private lemma row_7_2_1_1 : certified 150977010555605 145865704427520 [47] := branch (takeCase (fun _ => quick 24810447731039 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 3511093268735 3315129646080 [43, 47] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 108843891330785 102872616829920 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 3374160631254335 3189154719528960 [43, 47] := branch (capEnd (by decide))

private lemma row_7_2_4 : certified 104598979568884385 98863899903199200 [43, 47] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [31, 43, 47] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1_1 : certified 2868563200556495 2771831233740800 [47] := branch (takeCase (fun _ => quick 11572294745309957 (by decide)) (capEnd (by decide)))

private lemma row_7_3_1 : certified 66710772105965 62996164403200 [43, 47] := branch (takeCase row_7_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_3_2 : certified 2068033935284915 1954849726636800 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 64109051993832365 60602310155878400 [43, 47] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [31, 43, 47] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 1267504670013335 1196935824788480 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 39292644770413385 37142414812967520 [43, 47] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [31, 43, 47] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 24082588730253365 22741789372108800 [43, 47] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [31, 43, 47] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [31, 43, 47] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 31, 43, 47] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 103300059853835 99540900771840 [47] := branch (takeCase (fun _ => quick 73496695900673 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 2402326973345 2262293199360 [43, 47] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 74472136173695 70201785842640 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 2308636221384545 2176326057784320 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 71567722862920895 67466178487976400 [43, 47] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [31, 43, 47] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1_1 : certified 1962701137222865 1896254159703552 [47] := branch (takeCase (fun _ => quick 30343934802409499 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1 : certified 45644212493555 43096685447808 [43, 47] := branch (takeCase row_8_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 1414970587300205 1337344020302292 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 43864088206306355 41459011400791296 [43, 47] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [31, 43, 47] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 867240037377545 818950138168320 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 26884441158703895 25413046475035680 [43, 47] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [31, 43, 47] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 16477560710173355 15560165739858048 [43, 47] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [31, 43, 47] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [31, 43, 47] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 31, 43, 47] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 1342900778099855 1294031710146560 [47] := branch (takeCase (fun _ => quick 6897961762848965 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 31230250653485 29409811594240 [43, 47] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 968137770258035 912623216033760 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 30012270877999085 28292238753658880 [43, 47] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [31, 43, 47] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 593374762416215 560256910870272 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 18394617634902665 17385472265443128 [43, 47] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [31, 43, 47] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 11274120485908085 10646351797114880 [43, 47] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [31, 43, 47] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [31, 43, 47] := branch (capEnd (by decide))

private lemma row_9_5 : certified 131288951464929635 120105075267814560 [31, 43, 47] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 31, 43, 47] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (takeCase row_9_5 (capEnd (by decide)))))))

private lemma row_10_1_1 : certified 405993258495305 382327550727680 [43, 47] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 12585791013354455 11864101808518320 [43, 47] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [31, 43, 47] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 7713871911410795 7283339841362304 [43, 47] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [31, 43, 47] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [31, 43, 47] := branch (capEnd (by decide))

private lemma row_10_4 : certified 89829282581267645 82177125321328732 [31, 43, 47] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 31, 43, 47] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (takeCase row_10_4 (capEnd (by decide))))))

private lemma row_11_1_1 : certified 5277912360438965 4970258159462400 [43, 47] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [31, 43, 47] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2_1 : certified 100280334848340335 94683417937758720 [43, 47] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [31, 43, 47] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [31, 43, 47] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 31, 43, 47] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 68612860685706545 64613356073013760 [43, 47] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [31, 43, 47] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [31, 43, 47] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 31, 43, 47] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [31, 43, 47] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 31, 43, 47] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 31, 43, 47] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 31, 43, 47] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def start : Finset ℕ := {1,3,5,13,15,19,31,39,43}
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 169 at hi
  have u : i ≤ 138 := by omega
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
  · exact ⟨{1,3,5,13,19},by decide,by decide⟩
  · exact ⟨{3,39},by decide,by decide⟩
  · exact ⟨{43},by decide,by decide⟩
  · exact ⟨{1,43},by decide,by decide⟩
  · exact ⟨{1,5,39},by decide,by decide⟩
  · exact ⟨{3,43},by decide,by decide⟩
  · exact ⟨{1,3,43},by decide,by decide⟩
  · exact ⟨{5,43},by decide,by decide⟩
  · exact ⟨{1,5,43},by decide,by decide⟩
  · exact ⟨{19,31},by decide,by decide⟩
  · exact ⟨{1,19,31},by decide,by decide⟩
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
  · exact ⟨{1,3,19,43},by decide,by decide⟩
  · exact ⟨{5,19,43},by decide,by decide⟩
  · exact ⟨{1,5,19,43},by decide,by decide⟩
  · exact ⟨{1,3,15,19,31},by decide,by decide⟩
  · exact ⟨{31,39},by decide,by decide⟩
  · exact ⟨{1,31,39},by decide,by decide⟩
  · exact ⟨{1,13,15,43},by decide,by decide⟩
  · exact ⟨{3,31,39},by decide,by decide⟩
  · exact ⟨{31,43},by decide,by decide⟩
  · exact ⟨{1,31,43},by decide,by decide⟩
  · exact ⟨{1,5,31,39},by decide,by decide⟩
  · exact ⟨{3,31,43},by decide,by decide⟩
  · exact ⟨{1,3,31,43},by decide,by decide⟩
  · exact ⟨{5,31,43},by decide,by decide⟩
  · exact ⟨{1,5,31,43},by decide,by decide⟩
  · exact ⟨{1,3,15,19,43},by decide,by decide⟩
  · exact ⟨{39,43},by decide,by decide⟩
  · exact ⟨{1,39,43},by decide,by decide⟩
  · exact ⟨{1,13,31,39},by decide,by decide⟩
  · exact ⟨{3,39,43},by decide,by decide⟩
  · exact ⟨{1,3,39,43},by decide,by decide⟩
  · exact ⟨{5,39,43},by decide,by decide⟩
  · exact ⟨{1,5,39,43},by decide,by decide⟩
  · exact ⟨{15,31,43},by decide,by decide⟩
  · exact ⟨{1,15,31,43},by decide,by decide⟩
  · exact ⟨{1,3,5,39,43},by decide,by decide⟩
  · exact ⟨{3,15,31,43},by decide,by decide⟩
  · exact ⟨{19,31,43},by decide,by decide⟩
  · exact ⟨{1,19,31,43},by decide,by decide⟩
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
  · exact ⟨{1,3,19,39,43},by decide,by decide⟩
  · exact ⟨{5,19,39,43},by decide,by decide⟩
  · exact ⟨{1,5,19,39,43},by decide,by decide⟩
  · exact ⟨{15,19,31,43},by decide,by decide⟩
  · exact ⟨{1,15,19,31,43},by decide,by decide⟩
  · exact ⟨{13,15,39,43},by decide,by decide⟩
  · exact ⟨{1,13,15,39,43},by decide,by decide⟩
  · exact ⟨{1,3,15,19,31,43},by decide,by decide⟩
  · exact ⟨{31,39,43},by decide,by decide⟩
  · exact ⟨{1,31,39,43},by decide,by decide⟩
  · exact ⟨{1,13,19,39,43},by decide,by decide⟩
  · exact ⟨{3,31,39,43},by decide,by decide⟩
  · exact ⟨{1,3,31,39,43},by decide,by decide⟩
  · exact ⟨{5,31,39,43},by decide,by decide⟩
  · exact ⟨{1,5,31,39,43},by decide,by decide⟩
  · exact ⟨{1,3,15,19,39,43},by decide,by decide⟩
  · exact ⟨{3,5,31,39,43},by decide,by decide⟩
  · exact ⟨{1,3,5,31,39,43},by decide,by decide⟩
  · exact ⟨{1,3,5,13,19,39,43},by decide,by decide⟩
  · exact ⟨{3,5,15,19,39,43},by decide,by decide⟩
  · exact ⟨{1,3,5,15,19,39,43},by decide,by decide⟩
  · exact ⟨{13,31,39,43},by decide,by decide⟩
  · exact ⟨{1,13,31,39,43},by decide,by decide⟩
  · exact ⟨{15,31,39,43},by decide,by decide⟩
  · exact ⟨{1,15,31,39,43},by decide,by decide⟩
  · exact ⟨{1,3,13,31,39,43},by decide,by decide⟩
  · exact ⟨{3,15,31,39,43},by decide,by decide⟩
  · exact ⟨{19,31,39,43},by decide,by decide⟩
  · exact ⟨{1,19,31,39,43},by decide,by decide⟩
  · exact ⟨{1,5,15,31,39,43},by decide,by decide⟩
  · exact ⟨{3,19,31,39,43},by decide,by decide⟩
  · exact ⟨{1,3,19,31,39,43},by decide,by decide⟩
  · exact ⟨{5,19,31,39,43},by decide,by decide⟩
  · exact ⟨{1,5,19,31,39,43},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 31, 39, 43, 47, 57, 65, 93, 95, 129, 141, 155, 195, 215, 235, 247, 285, 403, 465, 559, 589, 611, 645, 705, 741, 817, 893, 1209, 1235, 1333, 1457, 1677, 1767, 1833, 2015, 2021, 2451, 2679, 2795, 2945, 3055, 3705, 3999, 4085, 4371, 4465, 6045, 6063, 6665, 7285, 7657, 8385, 8835, 9165, 10105, 10621, 11609, 12255, 13395, 17329, 18941, 19995, 21855, 22971, 25327, 26273, 27683, 30315, 31863, 34827, 38285, 38399, 51987, 53105, 56823, 58045, 62651, 75981, 78819, 83049, 86645, 94705, 114855, 115197, 126635, 131365, 138415, 159315, 174135, 187953, 191995, 259935, 284115, 313255, 329251, 359879, 379905, 394095, 415245, 499187, 575985, 814463, 939765, 987753, 1079637, 1190369, 1497561, 1646255, 1799395, 2443389, 2495935, 3571107, 4072315, 4938765, 5398185, 5951845, 7487805, 12216945, 15474797, 17855535, 46424391, 77373985]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 232121955 39 31 222042525 0 0 coinsK := by decide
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
    let n := 15*13^d*19^e*31^f*43^g*47^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*31^f*43^g*47^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 31 f*geomSum 43 g*geomSum 47 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 232121955 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 31)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 47))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 49^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 49^8 ≤ m := by
      rw [show 49^8=49^7*49 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 232121955*49^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 49 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 49) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=47) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*31^f*43^g*47^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*31^f*43^g) (47^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*31^f) (43^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (31^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 31),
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
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 232121955 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*31^(f-1)*43^(g-1)*47^(h-1)*m
  have en : 3*N*m = 232121955*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (46424391*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 232121955*M = 46424391*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (46424391*M) := (show Odd 46424391 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 31 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (31, 1, false), (43, 1, false), (47, 1, false)] 49 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*31^e4*43^e5*47^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := caseK
