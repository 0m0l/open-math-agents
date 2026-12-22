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

private def limit (N D : ℕ) := max 73 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*73*(3000000*73) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*73+1) ≤ N*u*(3000000*73) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*73+1) ≤ N*u^2*(3000000*73))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 73 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*73^3*(3000000*73)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*73 ≤ q := by omega
  have pp : 73 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*73 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 73^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<73) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 73^3 ≤ p^a*q^(b-1) := by
      have l : 73^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 73^3=73*73^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 73 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*73+1) ≤ N*p^a*(3000000*73) := by
    have t : D*(u+1)*(3000000*73+1) ≤ N*u*(3000000*73) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*73+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*73 ≤ q-3000000*73 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    73 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 73 n)
    (cap : 10^21 ≤ 3*(N*(73+2*n)^a)*(73+2*n) ∨
      D*(73+2*n)^2 ≤ N*(72+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 73+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (72+2*n) (by omega)
      rw [show 72+2*n+1 = 73+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (72+2*n)^2*x) eq
      have pos : 0 < (72+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-36) (by omega)
  rw [show 73+2*(k-36)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*73^2≤N*72^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*73^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*73^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*73^2) :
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
private lemma z_1_1_1_1_11_73 : safe 82686955 81285120 1 73 23 :=
  scan_sound 82686955 81285120 1 73 [(1102258007,46),(3,0),(7,0),(1181112449,40),(3,0),(1164931861,36),(5,0),(3,0),(1252985959,31),(7,0),(3,0),(5,0),(766852655,26),(3,0),(1246083619,24),(65,0),(3,0),(1736849197,22),(869458859,21),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 82686955 81285120 1 := block (n:=23) z_1_1_1_1_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_73 : safe 82686955 81285120 2 73 23 :=
  scan_sound 82686955 81285120 2 73 [(18335429279,0),(3,0),(7,0),(87856178735,0),(3,0),(95,0),(5,0),(3,0),(62045219519,0),(7,0),(3,0),(5,0),(142568933519,0),(3,0),(64045052903,0),(42591886655,0),(3,0),(65,0),(62210930039,0),(3,0),(65,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 82686955 81285120 2 := block (n:=23) z_1_1_1_1_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_73 : safe 82686955 81285120 3 73 23 :=
  scan_sound 82686955 81285120 3 73 [(2665,0),(3,0),(7,0),(7758251734049,0),(3,0),(65,0),(5,0),(3,0),(4911630454999,0),(7,0),(3,0),(5,0),(11407314022127,0),(3,0),(4259511152731,0),(65,0),(3,0),(9019476192277,0),(65,0),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 82686955 81285120 3 := block (n:=23) z_1_1_1_1_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_73 : safe 82686955 81285120 4 73 23 :=
  scan_sound 82686955 81285120 4 73 [(102115962420335,0),(3,0),(7,0),(447241215731855,0),(3,0),(714842269612511,0),(5,0),(3,0),(545008602109103,0),(7,0),(3,0),(5,0),(1375198064210255,0),(3,0),(1619927170372031,0),(721764928727471,0),(3,0),(1449257804313983,0),(118822744078559,0),(3,0),(1790411457375119,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 82686955 81285120 4 := block (n:=23) z_1_1_1_1_14_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_73 : safe 82686955 81285120 5 73 23 :=
  scan_sound 82686955 81285120 5 73 [(18532437134001911,0),(3,0),(7,0),(8685847638520769,0),(3,0),(95,0),(5,0),(3,0),(7871664848780359,0),(7,0),(3,0),(5,0),(89560462241828783,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(246155385729996539,0),(3,0),(1235,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 82686955 81285120 5 := block (n:=23) z_1_1_1_1_15_73 (by decide)
private lemma b_1_1_1_1_16 : barrier 82686955 81285120 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1 : certified 82686955 81285120 [] := by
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
private lemma z_1_1_1_1_21_73 : safe 5870773805 5772372480 1 73 23 :=
  scan_sound 5870773805 5772372480 1 73 [(50921240689,0),(3,0),(7,0),(19054144759,0),(3,0),(47679292355,0),(5,0),(3,0),(73728940769,0),(7,0),(3,0),(5,0),(53627884249,0),(3,0),(1530121541,0),(65,0),(3,0),(17045910251,0),(51939317629,0),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 5870773805 5772372480 1 := block (n:=23) z_1_1_1_1_21_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_73 : safe 5870773805 5772372480 2 73 23 :=
  scan_sound 5870773805 5772372480 2 73 [(59022235369,0),(3,0),(7,0),(6580351251673,0),(3,0),(95,0),(5,0),(3,0),(3761639344585,0),(7,0),(3,0),(5,0),(2072846486905,0),(3,0),(10154829968737,0),(8212559819593,0),(3,0),(65,0),(11594080099153,0),(3,0),(65,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 5870773805 5772372480 2 := block (n:=23) z_1_1_1_1_22_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_73 : safe 5870773805 5772372480 3 73 23 :=
  scan_sound 5870773805 5772372480 3 73 [(2665,0),(3,0),(7,0),(503579625014359,0),(3,0),(65,0),(5,0),(3,0),(462441289282289,0),(7,0),(3,0),(5,0),(916872093898777,0),(3,0),(953048061965645,0),(65,0),(3,0),(175807940782787,0),(65,0),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 5870773805 5772372480 3 := block (n:=23) z_1_1_1_1_23_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_73 : safe 5870773805 5772372480 4 73 23 :=
  scan_sound 5870773805 5772372480 4 73 [(18403637181119641,0),(3,0),(7,0),(14147687080583545,0),(3,0),(48997553132896681,0),(5,0),(3,0),(71403924484527193,0),(7,0),(3,0),(5,0),(1739848170738361,0),(3,0),(61149773735718601,0),(19290818393941849,0),(3,0),(42761099669052169,0),(17805251126503081,0),(3,0),(127284056287311481,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 5870773805 5772372480 4 := block (n:=23) z_1_1_1_1_24_73 (by decide)
private lemma b_1_1_1_1_25 : barrier 5870773805 5772372480 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_1_26 : barrier 5870773805 5772372480 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 5870773805 5772372480 [] := by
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

private lemma row_1_1_1_1 : certified 1164605 1128960 [71] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 5637241727 (by decide)) (takeCase (fun _ => quick 5359786331401 (by decide)) (takeCase (fun _ => quick 311690237849135 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_73 : safe 3390165155 3334625280 1 73 25 :=
  scan_sound 3390165155 3334625280 1 73 [(32464405375,0),(3,0),(7,0),(20425425049,0),(3,0),(34965154061,0),(5,0),(3,0),(30045161999,0),(7,0),(3,0),(5,0),(41084475031,0),(3,0),(28892217707,0),(65,0),(3,0),(66390052709,0),(22819086259,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 3390165155 3334625280 1 := block (n:=25) z_1_1_1_2_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_73 : safe 3390165155 3334625280 2 73 25 :=
  scan_sound 3390165155 3334625280 2 73 [(3418070191495,0),(3,0),(7,0),(2869952644759,0),(3,0),(95,0),(5,0),(3,0),(1111914315943,0),(7,0),(3,0),(5,0),(4531182356983,0),(3,0),(5957498377615,0),(670377266983,0),(3,0),(65,0),(3836655963295,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 3390165155 3334625280 2 := block (n:=25) z_1_1_1_2_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_73 : safe 3390165155 3334625280 3 73 25 :=
  scan_sound 3390165155 3334625280 3 73 [(2665,0),(3,0),(7,0),(286340729320249,0),(3,0),(65,0),(5,0),(3,0),(445091808610559,0),(7,0),(3,0),(5,0),(109705184876887,0),(3,0),(687271188188387,0),(65,0),(3,0),(205036874013197,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 3390165155 3334625280 3 := block (n:=25) z_1_1_1_2_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_73 : safe 3390165155 3334625280 4 73 25 :=
  scan_sound 3390165155 3334625280 4 73 [(12925875744129751,0),(3,0),(7,0),(12490410470832631,0),(3,0),(24780760727431879,0),(5,0),(3,0),(35614036345274647,0),(7,0),(3,0),(5,0),(21917696935920823,0),(3,0),(48080577457612711,0),(3929709141255703,0),(3,0),(78068387407478119,0),(23790258627977671,0),(3,0),(13960442482044151,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 3390165155 3334625280 4 := block (n:=25) z_1_1_1_2_14_73 (by decide)
private lemma b_1_1_1_2_15 : barrier 3390165155 3334625280 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_2_16 : barrier 3390165155 3334625280 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 3390165155 3334625280 [] := by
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

private lemma row_1_1_1_2 : certified 47748805 46314240 [71] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 43917146513 (by decide)) (takeCase (fun _ => quick 415689118567 (by decide)) (takeCase (fun _ => quick 221128086435041 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3 : certified 1957701005 1898910720 [71] := branch (takeCase (fun _ => quick 5694750815 (by decide)) (takeCase (fun _ => quick 1307424073513 (by decide)) (takeCase (fun _ => quick 100018706336015 (by decide)) (takeCase (fun _ => quick 6898915136960761 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 80265741205 77855366400 [71] := branch (takeCase (fun _ => quick 298773044551 (by decide)) (takeCase (fun _ => quick 58221161401601 (by decide)) (takeCase (fun _ => quick 4297744535086711 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 3290895389405 3192070049280 [71] := branch (takeCase (fun _ => quick 4379287969775 (by decide)) (takeCase (fun _ => quick 3117302414039833 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 134926710965605 130874872047360 [71] := branch (takeCase (fun _ => quick 650660261120599 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [41, 71] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_73 : safe 1901799965 1872944640 1 73 30 :=
  scan_sound 1901799965 1872944640 1 73 [(6991440577,0),(3,0),(7,0),(395,0),(3,0),(8207080883,0),(5,0),(3,0),(8562909233,0),(7,0),(3,0),(5,0),(22268709289,0),(3,0),(27862347221,0),(65,0),(3,0),(31698254171,0),(28779749773,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(23473730167,0),(3,0),(47096676995,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1901799965 1872944640 1 := block (n:=30) z_1_1_2_1_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_73 : safe 1901799965 1872944640 2 73 30 :=
  scan_sound 1901799965 1872944640 2 73 [(1360038310585,0),(3,0),(7,0),(395,0),(3,0),(95,0),(5,0),(3,0),(233204165017,0),(7,0),(3,0),(5,0),(1928903006281,0),(3,0),(2586230130865,0),(1905007901977,0),(3,0),(65,0),(2324303095201,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(870354912265,0),(3,0),(4567953931777,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1901799965 1872944640 2 := block (n:=30) z_1_1_2_1_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_73 : safe 1901799965 1872944640 3 73 30 :=
  scan_sound 1901799965 1872944640 3 73 [(2665,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(233355086800193,0),(7,0),(3,0),(5,0),(10952278908649,0),(3,0),(131476790491229,0),(65,0),(3,0),(434254889579699,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(133481739741559,0),(3,0),(481331098587179,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1901799965 1872944640 3 := block (n:=30) z_1_1_2_1_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_73 : safe 1901799965 1872944640 4 73 30 :=
  scan_sound 1901799965 1872944640 4 73 [(2912150950375273,0),(3,0),(7,0),(395,0),(3,0),(7952244846468985,0),(5,0),(3,0),(3920202386243881,0),(7,0),(3,0),(5,0),(20511000529144201,0),(3,0),(22007130342091417,0),(1986174051490345,0),(3,0),(41455476125588185,0),(27034256172136057,0),(3,0),(43191749989394761,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1368806502443785,0),(3,0),(70554089486529337,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1901799965 1872944640 4 := block (n:=30) z_1_1_2_1_14_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_73 : safe 1901799965 1872944640 5 73 1 :=
  scan_sound 1901799965 1872944640 5 73 [(159337492864509985,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1901799965 1872944640 5 := block (n:=1) z_1_1_2_1_15_73 (by decide)
private lemma b_1_1_2_1_16 : barrier 1901799965 1872944640 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1901799965 1872944640 [] := by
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

private lemma row_1_1_2_1 : certified 26785915 26013120 [71] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 9848022575 (by decide)) (takeCase (fun _ => quick 953716079833 (by decide)) (takeCase (fun _ => quick 90839361203807 (by decide)) (takeCase (fun _ => quick 7624820598131113 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_2 : certified 1098222515 1067157280 [71] := branch (takeCase (fun _ => quick 6261366497 (by decide)) (takeCase (fun _ => quick 132581025207 (by decide)) (takeCase (fun _ => quick 70097359792433 (by decide)) (takeCase (fun _ => quick 856474713873927 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 45027123115 43754067840 [71] := branch (takeCase (fun _ => quick 400851710713 (by decide)) (takeCase (fun _ => quick 21026455748927 (by decide)) (takeCase (fun _ => quick 1817889055943113 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 1846112047715 1793917400800 [71] := branch (takeCase (fun _ => quick 19673162656337 (by decide)) (takeCase (fun _ => quick 578585523931367 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 75690593956315 73550614052160 [71] := branch (takeCase (fun _ => quick 469258158283753 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [41, 71] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_73 : safe 43741399195 43081113600 1 73 30 :=
  scan_sound 43741399195 43081113600 1 73 [(210871665383,0),(3,0),(7,0),(470793355121,0),(3,0),(239654214853,0),(5,0),(3,0),(167153463031,0),(7,0),(3,0),(5,0),(190142004287,0),(3,0),(21377361139,0),(65,0),(3,0),(256440289117,0),(360979181051,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(869260655777,0),(3,0),(987681359989,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 43741399195 43081113600 1 := block (n:=30) z_1_1_3_1_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_73 : safe 43741399195 43081113600 2 73 30 :=
  scan_sound 43741399195 43081113600 2 73 [(11122419149231,0),(3,0),(7,0),(34175172064319,0),(3,0),(95,0),(5,0),(3,0),(64350249689039,0),(7,0),(3,0),(5,0),(58459655954591,0),(3,0),(53891443023479,0),(33600080538191,0),(3,0),(65,0),(88602190911239,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(96747554411231,0),(3,0),(9865090298279,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 43741399195 43081113600 2 := block (n:=30) z_1_1_3_1_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_73 : safe 43741399195 43081113600 3 73 30 :=
  scan_sound 43741399195 43081113600 3 73 [(2665,0),(3,0),(7,0),(3155794679595281,0),(3,0),(65,0),(5,0),(3,0),(4582831924804711,0),(7,0),(3,0),(5,0),(4865701582512383,0),(3,0),(6541242777903019,0),(65,0),(3,0),(9383039227971013,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(13316111388794273,0),(3,0),(15546033731655949,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 43741399195 43081113600 3 := block (n:=30) z_1_1_3_1_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_73 : safe 43741399195 43081113600 4 73 11 :=
  scan_sound 43741399195 43081113600 4 73 [(18806687697598079,0),(3,0),(7,0),(22549250246512799,0),(3,0),(118175728048696559,0),(5,0),(3,0),(224693307181337279,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 43741399195 43081113600 4 := block (n:=11) z_1_1_3_1_14_73 (by decide)
private lemma b_1_1_3_1_15 : barrier 43741399195 43081113600 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16 : barrier 43741399195 43081113600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 43741399195 43081113600 [] := by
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

private lemma row_1_1_3_1 : certified 616076045 598348800 [71] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 242884550569 (by decide)) (takeCase (fun _ => quick 35524812051599 (by decide)) (takeCase (fun _ => quick 1369075024366969 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 25259117845 24546547200 [71] := branch (takeCase (fun _ => quick 235188126919 (by decide)) (takeCase (fun _ => quick 15751132578689 (by decide)) (takeCase (fun _ => quick 1495083476919799 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 1035623831645 1006422681600 [71] := branch (takeCase (fun _ => quick 8466771938159 (by decide)) (takeCase (fun _ => quick 667414343124889 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 42460577097445 41263344192000 [71] := branch (takeCase (fun _ => quick 463015641899479 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [41, 71] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_4_1 : certified 14169749035 13762069440 [71] := branch (takeCase (fun _ => quick 73846581625 (by decide)) (takeCase (fun _ => quick 4231306406591 (by decide)) (takeCase (fun _ => quick 318747023792713 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 580959710435 564572515360 [71] := branch (takeCase (fun _ => quick 5015644307921 (by decide)) (takeCase (fun _ => quick 504887530935783 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 23819348127835 23147800798080 [71] := branch (takeCase (fun _ => quick 271133750547049 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [41, 71] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 325904227805 316527644160 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 13362073340005 12985169783040 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_3 : certified 547845006940205 532399497477120 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [41, 71] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 7495797239515 7280135862720 [71] := branch (takeCase (fun _ => quick 24349326812905 (by decide)) (takeCase (fun _ => quick 1052825012339663 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 307327686820115 298658906939680 [71] := branch (takeCase (fun _ => quick 1498891505956289 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [41, 71] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 172403336508845 167443124889600 [71] := branch (takeCase (fun _ => quick 919494526613759 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [41, 71] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [41, 71] := branch (capEnd (by decide))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [41, 71] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 41, 71] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_73 : safe 1571052145 1548481536 1 73 33 :=
  scan_sound 1571052145 1548481536 1 73 [(52025302061,0),(3,0),(7,0),(22161448859,1),(3,0),(87584851255,0),(5,0),(3,0),(3073068253,0),(7,0),(3,0),(5,0),(11024975093,0),(3,0),(89085624241,0),(13,0),(3,0),(165363741631,1),(18050842889,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(156486785479,0),(7,0),(3,0),(23,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1571052145 1548481536 1 := block (n:=33) z_1_2_1_1_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_73 : safe 1571052145 1548481536 2 73 33 :=
  scan_sound 1571052145 1548481536 2 73 [(8241434440901,0),(3,0),(7,0),(2199104704757,0),(3,0),(19,0),(5,0),(3,0),(1929372928037,0),(7,0),(3,0),(5,0),(11285989860629,0),(3,0),(2848600906589,0),(6054353737637,0),(3,0),(13,0),(5956577410445,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(21993154866797,0),(7,0),(3,0),(22486818159173,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1571052145 1548481536 2 := block (n:=33) z_1_2_1_1_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_73 : safe 1571052145 1548481536 3 73 33 :=
  scan_sound 1571052145 1548481536 3 73 [(2665,0),(3,0),(7,0),(40400690219387,0),(3,0),(65,0),(5,0),(3,0),(899058425005,0),(7,0),(3,0),(5,0),(149020218632501,0),(3,0),(1580639735293849,0),(65,0),(3,0),(141092952864823,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(3113728198445647,0),(7,0),(3,0),(115,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1571052145 1548481536 3 := block (n:=33) z_1_2_1_1_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_73 : safe 1571052145 1548481536 4 73 33 :=
  scan_sound 1571052145 1548481536 4 73 [(5480713603559861,0),(3,0),(7,0),(6166810204011797,0),(3,0),(3027801353712773,0),(5,0),(3,0),(49694460618438773,0),(7,0),(3,0),(5,0),(60594492217998677,0),(3,0),(27369375573132581,0),(83305191678977909,0),(3,0),(36446302213264997,0),(20332726605957509,0),(3,0),(170829186035752469,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(89946440286736709,0),(7,0),(3,0),(305910934311433397,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1571052145 1548481536 4 := block (n:=33) z_1_2_1_1_14_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_73 : safe 1571052145 1548481536 5 73 3 :=
  scan_sound 1571052145 1548481536 5 73 [(451930230834502157,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1571052145 1548481536 5 := block (n:=3) z_1_2_1_1_15_73 (by decide)
private lemma b_1_2_1_1_16 : barrier 1571052145 1548481536 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1571052145 1548481536 [] := by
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

private lemma row_1_2_1_1 : certified 22127495 21506688 [71] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 30372628483 (by decide)) (takeCase (fun _ => quick 4447056086117 (by decide)) (takeCase (fun _ => quick 80150123564659 (by decide)) (takeCase (fun _ => quick 4066854821468405 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 907227295 882286272 [71] := branch (takeCase (fun _ => quick 8897310925 (by decide)) (takeCase (fun _ => quick 2134176981131 (by decide)) (takeCase (fun _ => quick 250626760659421 (by decide)) (takeCase (fun _ => quick 3751173013958075 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 37196319095 36174249216 [71] := branch (takeCase (fun _ => quick 751908575237 (by decide)) (takeCase (fun _ => quick 57250480436563 (by decide)) (takeCase (fun _ => quick 10053449840171669 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 1525049082895 1483144729920 [71] := branch (takeCase (fun _ => quick 16174565216893 (by decide)) (takeCase (fun _ => quick 714151015674011 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 62527012398695 60808934438784 [71] := branch (takeCase (fun _ => quick 4020424311115829 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [41, 71] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_2_1 : certified 508932385 495549936 [71] := branch (takeCase (fun _ => quick 25190986867 (by decide)) (takeCase (fun _ => quick 2273505175253 (by decide)) (takeCase (fun _ => quick 175945701636835 (by decide)) (takeCase (fun _ => quick 1101898838089109 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 20866227785 20329346184 [71] := branch (takeCase (fun _ => quick 396840257915 (by decide)) (takeCase (fun _ => quick 55819952411989 (by decide)) (takeCase (fun _ => quick 828451431756203 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 855515339185 833514992352 [71] := branch (takeCase (fun _ => quick 55549154669635 (by decide)) (takeCase (fun _ => quick 2048094777688901 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 35076128906585 34174126485240 [71] := branch (takeCase (fun _ => quick 162623955741131 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [41, 71] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 11705444855 11398544640 [71] := branch (takeCase (fun _ => quick 132819984005 (by decide)) (takeCase (fun _ => quick 5880308880595 (by decide)) (takeCase (fun _ => quick 766923732828437 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 479923239055 467611724160 [71] := branch (takeCase (fun _ => quick 5122814418685 (by decide)) (takeCase (fun _ => quick 229184773344539 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 19676852801255 19172352084480 [71] := branch (takeCase (fun _ => quick 268899865057973 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_4 : certified 806750964851455 786066706857600 [71] := branch (takeCase (fun _ => quick 9207765387285421 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [41, 71] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 269225231665 262167422832 [71] := branch (takeCase (fun _ => quick 15745666007107 (by decide)) (takeCase (fun _ => quick 464634743245541 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2 : certified 11038234498265 10755106417608 [71] := branch (takeCase (fun _ => quick 126169595073227 (by decide)) (takeCase (fun _ => quick 1272394397548861 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 452567614428865 440965605203424 [71] := branch (takeCase (fun _ => quick 8619404228818195 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [41, 71] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 6192180328295 6029851621248 [71] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 253879393460095 247367484366912 [71] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [41, 71] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 142420147550785 138686588184816 [71] := branch (takeCase (fun _ => quick 1226183560671379 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [41, 71] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [41, 71] := branch (capEnd (by decide))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [41, 71] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 41, 71] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_73 : safe 29849990755 29425213440 1 73 34 :=
  scan_sound 29849990755 29425213440 1 73 [(184758231743,0),(3,0),(7,0),(219445175129,0),(3,0),(436046332621,0),(5,0),(3,0),(321746638159,0),(7,0),(3,0),(5,0),(492875462615,0),(3,0),(51380601259,0),(65,0),(3,0),(61699541797,0),(485694285299,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(86088522761,0),(3,0),(73037499901,0),(7,0),(3,0),(115,0),(310162991429,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 29849990755 29425213440 1 := block (n:=34) z_1_3_1_1_11_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_73 : safe 29849990755 29425213440 2 73 34 :=
  scan_sound 29849990755 29425213440 2 73 [(24933264718535,0),(3,0),(7,0),(33019431645143,0),(3,0),(95,0),(5,0),(3,0),(4406156053991,0),(7,0),(3,0),(5,0),(9318252249911,0),(3,0),(33787995484367,0),(42504689917031,0),(3,0),(65,0),(31680563200991,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(93305898090359,0),(3,0),(53855122263935,0),(7,0),(3,0),(84897776886599,0),(65,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 29849990755 29425213440 2 := block (n:=34) z_1_3_1_1_12_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_73 : safe 29849990755 29425213440 3 73 34 :=
  scan_sound 29849990755 29425213440 3 73 [(2665,0),(3,0),(7,0),(260880347106809,0),(3,0),(65,0),(5,0),(3,0),(2598887003355199,0),(7,0),(3,0),(5,0),(4779292272380567,0),(3,0),(93876064511779,0),(65,0),(3,0),(2846136898474957,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8016034706056457,0),(3,0),(2266006854184021,0),(7,0),(3,0),(115,0),(5492624067448109,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 29849990755 29425213440 3 := block (n:=34) z_1_3_1_1_13_73 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_73 : safe 29849990755 29425213440 4 73 15 :=
  scan_sound 29849990755 29425213440 4 73 [(111181012178082839,0),(3,0),(7,0),(166766713194337079,0),(3,0),(162913414844133383,0),(5,0),(3,0),(276788498342283863,0),(7,0),(3,0),(5,0),(255284929511624183,0),(3,0),(360468528092011751,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 29849990755 29425213440 4 := block (n:=15) z_1_3_1_1_14_73 (by decide)
private lemma b_1_3_1_1_15 : barrier 29849990755 29425213440 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 29849990755 29425213440 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 29849990755 29425213440 [] := by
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

private lemma row_1_3_1_1 : certified 420422405 408683520 [71] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 223379186257 (by decide)) (takeCase (fun _ => quick 7092397314215 (by decide)) (takeCase (fun _ => quick 419179934858401 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 17237318605 16765754880 [71] := branch (takeCase (fun _ => quick 174851631007 (by decide)) (takeCase (fun _ => quick 11589252282857 (by decide)) (takeCase (fun _ => quick 144864633848911 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 706730062805 687405680640 [71] := branch (takeCase (fun _ => quick 2262019265159 (by decide)) (takeCase (fun _ => quick 677184545477569 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 28975932575005 28183642636800 [71] := branch (takeCase (fun _ => quick 59907620582191 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [41, 71] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 9669715315 9416749440 [71] := branch (takeCase (fun _ => quick 87841097377 (by decide)) (takeCase (fun _ => quick 6287593864151 (by decide)) (takeCase (fun _ => quick 494203067129329 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 396458327915 386310935360 [71] := branch (takeCase (fun _ => quick 792676940729 (by decide)) (takeCase (fun _ => quick 3268146518975 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 16254791444515 15838972558080 [71] := branch (takeCase (fun _ => quick 171961723705105 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_4 : certified 666446449225115 649398099089600 [71] := branch (takeCase (fun _ => quick 3045702858470057 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [41, 71] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 222403452245 216602265600 [71] := branch (takeCase (fun _ => quick 1786603305479 (by decide)) (takeCase (fun _ => quick 134380192968769 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_2 : certified 9118541542045 8885850086400 [71] := branch (takeCase (fun _ => quick 123569357213359 (by decide)) (takeCase (fun _ => quick 8860732705113689 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 373860203223845 364325010739200 [71] := branch (takeCase (fun _ => quick 181922226107159 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [41, 71] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 5115279401635 4981869137280 [71] := branch (takeCase (fun _ => quick 61900147793809 (by decide)) (takeCase (fun _ => quick 2193932727600743 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 209726455467035 204375250560320 [71] := branch (takeCase (fun _ => quick 2719548127286057 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [41, 71] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 117651426237605 114583007185920 [71] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [41, 71] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [41, 71] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 41, 71] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 7988025695 7765043328 [71] := branch (takeCase (fun _ => quick 511758041741 (by decide)) (takeCase (fun _ => quick 2144891477899 (by decide)) (takeCase (fun _ => quick 2393988474355613 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 327509053495 318551658432 [71] := branch (takeCase (fun _ => quick 14900261491141 (by decide)) (takeCase (fun _ => quick 1396170529733075 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3 : certified 13427871193295 13060802877696 [71] := branch (takeCase (fun _ => quick 430813592558141 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_4 : certified 550542718925095 535493102867520 [71] := branch (takeCase (fun _ => quick 7599684379256821 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [41, 71] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 183724590985 178919540016 [71] := branch (takeCase (fun _ => quick 4858521900667 (by decide)) (takeCase (fun _ => quick 632027365183565 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_2 : certified 7532708230385 7339961129704 [71] := branch (takeCase (fun _ => quick 311318804859971 (by decide)) (takeCase (fun _ => quick 10703670365120781 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 308841037445785 300942666306912 [71] := branch (takeCase (fun _ => quick 20027313173398987 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [41, 71] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 4225665592655 4115472963840 [71] := branch (takeCase (fun _ => quick 8134622772413 (by decide)) (takeCase (fun _ => quick 818224225836763 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 173252289298855 168832378968960 [71] := branch (takeCase (fun _ => quick 64933217795701 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [41, 71] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 97190308631065 94656201711792 [71] := branch (takeCase (fun _ => quick 881553753631819 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [41, 71] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [41, 71] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 41, 71] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 151772488205 147535879680 [71] := branch (takeCase (fun _ => quick 2001926467295 (by decide)) (takeCase (fun _ => quick 32947814641321 (by decide)) (takeCase (fun _ => quick 3386110355525519 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 6222672016405 6052483825920 [71] := branch (takeCase (fun _ => quick 46593261733831 (by decide)) (takeCase (fun _ => quick 3858594680015489 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 255129552672605 248155349621760 [71] := branch (takeCase (fun _ => quick 2103124822238831 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [41, 71] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 3490767228715 3399472560960 [71] := branch (takeCase (fun _ => quick 25431138568825 (by decide)) (takeCase (fun _ => quick 1452191520014399 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 143121456377315 139459314822240 [71] := branch (takeCase (fun _ => quick 1467884746332113 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [41, 71] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 80287646260445 78194016230400 [71] := branch (takeCase (fun _ => quick 44554376782319 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [41, 71] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [41, 71] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 41, 71] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2883677275895 2803181770368 [71] := branch (takeCase (fun _ => quick 45365564300165 (by decide)) (takeCase (fun _ => quick 700289432633683 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 118230768311695 114997195008192 [71] := branch (takeCase (fun _ => quick 5731435115577853 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [41, 71] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 66324577345585 64589979958896 [71] := branch (takeCase (fun _ => quick 1658287209721795 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [41, 71] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [41, 71] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 41, 71] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 54789868242005 53260453693440 [71] := branch (takeCase (fun _ => quick 482826597117191 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [41, 71] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [41, 71] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 41, 71] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [41, 71] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 41, 71] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [41, 71] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 41, 71] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [41, 71] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 41, 71] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 41, 71] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 41, 71] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_73 : safe 1074930415 1062512640 1 73 48 :=
  scan_sound 1074930415 1062512640 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(18916121923,1),(7,0),(3,0),(5,0),(17767889963,1),(3,0),(19092453103,1),(65,0),(3,0),(15626726305,0),(18057690263,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(6633463349,0),(3,0),(17202035353,0),(7,0),(3,0),(115,0),(691661633,0),(3,0),(11,0),(5,0),(3,0),(25418187103,0),(95,0),(3,0),(5,0),(30286919687,0),(3,0),(7,0),(205,0),(3,0),(32428169149,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_169 : safe 1074930415 1062512640 1 169 2 :=
  scan_sound 1074930415 1062512640 1 169 [(13,0),(3,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 1074930415 1062512640 1 := block (n:=50) (join z_2_1_1_1_11_73 z_2_1_1_1_11_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_73 : safe 1074930415 1062512640 2 73 48 :=
  scan_sound 1074930415 1062512640 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(653801074427,0),(7,0),(3,0),(5,0),(592673083403,0),(3,0),(2002915953347,0),(1836756685691,0),(3,0),(65,0),(2306553081491,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(659979669323,0),(3,0),(2295888586163,0),(7,0),(3,0),(148012221659,0),(65,0),(3,0),(11,0),(5,0),(3,0),(2355423107363,0),(4263231238043,0),(3,0),(5,0),(4529611204595,0),(3,0),(7,0),(95,0),(3,0),(1835385099515,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_169 : safe 1074930415 1062512640 2 169 2 :=
  scan_sound 1074930415 1062512640 2 169 [(13,0),(3,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 1074930415 1062512640 2 := block (n:=50) (join z_2_1_1_1_12_73 z_2_1_1_1_12_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_73 : safe 1074930415 1062512640 3 73 48 :=
  scan_sound 1074930415 1062512640 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(124757444614003,0),(7,0),(3,0),(5,0),(175096571187179,0),(3,0),(14363290718215,0),(65,0),(3,0),(62660990079529,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(39288941089589,0),(3,0),(3942343741201,0),(7,0),(3,0),(115,0),(518340593460233,0),(3,0),(11,0),(5,0),(3,0),(192226595314903,0),(1235,0),(3,0),(5,0),(506252794172879,0),(3,0),(7,0),(205,0),(3,0),(917746562729869,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_169 : safe 1074930415 1062512640 3 169 2 :=
  scan_sound 1074930415 1062512640 3 169 [(13,0),(3,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 1074930415 1062512640 3 := block (n:=50) (join z_2_1_1_1_13_73 z_2_1_1_1_13_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_73 : safe 1074930415 1062512640 4 73 48 :=
  scan_sound 1074930415 1062512640 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(6509218633536683,0),(7,0),(3,0),(5,0),(193676554562507,0),(3,0),(1551597107763707,0),(9050275255186859,0),(3,0),(20593900306601147,0),(9311556488797595,0),(3,0),(16080854121852683,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(6231658347233867,0),(3,0),(11019469123935707,0),(7,0),(3,0),(50699682613444715,0),(205,0),(3,0),(11,0),(5,0),(3,0),(67269541245890747,0),(76574863344700907,0),(3,0),(5,0),(315826425863771,0),(3,0),(7,0),(41274471176890715,0),(3,0),(355,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_169 : safe 1074930415 1062512640 4 169 2 :=
  scan_sound 1074930415 1062512640 4 169 [(13,0),(3,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 1074930415 1062512640 4 := block (n:=50) (join z_2_1_1_1_14_73 z_2_1_1_1_14_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_73 : safe 1074930415 1062512640 5 73 5 :=
  scan_sound 1074930415 1062512640 5 73 [(0,0),(3,0),(7,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 1074930415 1062512640 5 := block (n:=5) z_2_1_1_1_15_73 (by decide)
private lemma b_2_1_1_1_16 : barrier 1074930415 1062512640 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 1074930415 1062512640 [] := by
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

private lemma row_2_1_1_1 : certified 15139865 14757120 [71] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ => quick 3971470813 (by decide)) (takeCase (fun _ => quick 451257166523 (by decide)) (takeCase (fun _ => quick 20205742005997 (by decide)) (takeCase (fun _ => quick 375877505938475 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_73 : safe 44072147015 43588316160 1 73 48 :=
  scan_sound 44072147015 43588316160 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(458516251699,0),(3,0),(160701460823,0),(65,0),(3,0),(329628262073,0),(676925322943,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5342805805,0),(3,0),(178201990385,0),(7,0),(3,0),(115,0),(441141019993,0),(3,0),(11,0),(5,0),(3,0),(874916070983,0),(95,0),(3,0),(5,0),(958378509487,0),(3,0),(7,0),(205,0),(3,0),(336482729333,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_169 : safe 44072147015 43588316160 1 169 7 :=
  scan_sound 44072147015 43588316160 1 169 [(13,0),(3,0),(1145684103167,0),(5,0),(3,0),(921142128353,0),(65,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 44072147015 43588316160 1 := block (n:=55) (join z_2_1_1_2_11_73 z_2_1_1_2_11_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_73 : safe 44072147015 43588316160 2 73 48 :=
  scan_sound 44072147015 43588316160 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(78071401214227,0),(3,0),(43083160720651,0),(40918070877955,0),(3,0),(65,0),(47662556049499,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(42767936883283,0),(3,0),(93951350783611,0),(7,0),(3,0),(84689751248227,0),(65,0),(3,0),(11,0),(5,0),(3,0),(5750402435179,0),(103416703279651,0),(3,0),(5,0),(40060379755195,0),(3,0),(7,0),(95,0),(3,0),(143106006527107,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_169 : safe 44072147015 43588316160 2 169 7 :=
  scan_sound 44072147015 43588316160 2 169 [(13,0),(3,0),(108081811529947,0),(5,0),(3,0),(104504457035803,0),(117451343313067,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 44072147015 43588316160 2 := block (n:=55) (join z_2_1_1_2_12_73 z_2_1_1_2_12_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_73 : safe 44072147015 43588316160 3 73 48 :=
  scan_sound 44072147015 43588316160 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(6915642124124659,0),(3,0),(7801317114139823,0),(65,0),(3,0),(777051628077569,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3571017480776749,0),(3,0),(19226176465269929,0),(7,0),(3,0),(115,0),(9054798028054753,0),(3,0),(11,0),(5,0),(3,0),(14577825278563583,0),(1235,0),(3,0),(5,0),(13675030688273719,0),(3,0),(7,0),(205,0),(3,0),(6206963099707589,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_169 : safe 44072147015 43588316160 3 169 7 :=
  scan_sound 44072147015 43588316160 3 169 [(13,0),(3,0),(205,0),(5,0),(3,0),(37866078768403193,0),(65,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 44072147015 43588316160 3 := block (n:=55) (join z_2_1_1_2_13_73 z_2_1_1_2_13_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_73 : safe 44072147015 43588316160 4 73 11 :=
  scan_sound 44072147015 43588316160 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 44072147015 43588316160 4 := block (n:=11) z_2_1_1_2_14_73 (by decide)
private lemma b_2_1_1_2_15 : barrier 44072147015 43588316160 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 44072147015 43588316160 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 44072147015 43588316160 [] := by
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

private lemma row_2_1_1_2 : certified 620734465 605393280 [71] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 587062816277 (by decide)) (takeCase (fun _ => quick 18877519245379 (by decide)) (takeCase (fun _ => quick 2008318705185317 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 25450113065 24821475840 [71] := branch (takeCase (fun _ => quick 121534307099 (by decide)) (takeCase (fun _ => quick 14632258727053 (by decide)) (takeCase (fun _ => quick 184197690043019 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 1043454635665 1017680860800 [71] := branch (takeCase (fun _ => quick 7852323519907 (by decide)) (takeCase (fun _ => quick 414364040584517 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 42781640062265 41724915644160 [71] := branch (takeCase (fun _ => quick 481715062813931 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [41, 71] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_73 : safe 24723399545 24482062080 1 73 48 :=
  scan_sound 24723399545 24482062080 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(65,0),(3,0),(167817280775,0),(325286486401,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(504726296467,0),(3,0),(304372450511,0),(7,0),(3,0),(115,0),(266705346151,0),(3,0),(11,0),(5,0),(3,0),(590568672761,0),(95,0),(3,0),(5,0),(323202717073,0),(3,0),(7,0),(205,0),(3,0),(194075799371,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_169 : safe 24723399545 24482062080 1 169 18 :=
  scan_sound 24723399545 24482062080 1 169 [(13,0),(3,0),(502017177665,0),(5,0),(3,0),(409527904991,0),(65,0),(3,0),(5,0),(11,0),(3,0),(18951588947,0),(252057834541,0),(3,0),(92491651337,0),(978575492011,0),(3,0),(7,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 24723399545 24482062080 1 := block (n:=66) (join z_2_1_2_1_11_73 z_2_1_2_1_11_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_73 : safe 24723399545 24482062080 2 73 48 :=
  scan_sound 24723399545 24482062080 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(2682207675709,0),(3,0),(65,0),(8372435498725,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(6625080442093,0),(3,0),(81964118429125,0),(7,0),(3,0),(923538479581,0),(65,0),(3,0),(11,0),(5,0),(3,0),(108845164979413,0),(87725378157085,0),(3,0),(5,0),(54631425503365,0),(3,0),(7,0),(95,0),(3,0),(23388480217789,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_169 : safe 24723399545 24482062080 2 169 18 :=
  scan_sound 24723399545 24482062080 2 169 [(13,0),(3,0),(22997388536677,0),(5,0),(3,0),(121918771822117,0),(87522823612309,0),(3,0),(5,0),(11,0),(3,0),(845,0),(172516325581933,0),(3,0),(95,0),(130023588421885,0),(3,0),(7,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 24723399545 24482062080 2 := block (n:=66) (join z_2_1_2_1_12_73 z_2_1_2_1_12_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_73 : safe 24723399545 24482062080 3 73 48 :=
  scan_sound 24723399545 24482062080 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(65,0),(3,0),(5805796551129023,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8564315382770323,0),(3,0),(1971992074003223,0),(7,0),(3,0),(115,0),(8269146989795551,0),(3,0),(11,0),(5,0),(3,0),(8390466538404161,0),(1235,0),(3,0),(5,0),(17610724238059273,0),(3,0),(7,0),(205,0),(3,0),(9145367780866043,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_169 : safe 24723399545 24482062080 3 169 18 :=
  scan_sound 24723399545 24482062080 3 169 [(13,0),(3,0),(205,0),(5,0),(3,0),(3815683560528071,0),(65,0),(3,0),(5,0),(11,0),(3,0),(13490274576701651,0),(12138015881160877,0),(3,0),(34409525080210673,0),(27510386714454811,0),(3,0),(7,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 24723399545 24482062080 3 := block (n:=66) (join z_2_1_2_1_13_73 z_2_1_2_1_13_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_73 : safe 24723399545 24482062080 4 73 17 :=
  scan_sound 24723399545 24482062080 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(344250802076620429,0),(3,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 24723399545 24482062080 4 := block (n:=17) z_2_1_2_1_14_73 (by decide)
private lemma b_2_1_2_1_15 : barrier 24723399545 24482062080 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 24723399545 24482062080 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 24723399545 24482062080 [] := by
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

private lemma row_2_1_2_1 : certified 348216895 340028640 [71] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 261798284651 (by decide)) (takeCase (fun _ => quick 2179964462845 (by decide)) (takeCase (fun _ => quick 874191535027259 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 14276892695 13949270160 [71] := branch (takeCase (fun _ => quick 137856448421 (by decide)) (takeCase (fun _ => quick 13507232071843 (by decide)) (takeCase (fun _ => quick 111821693724341 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 585352600495 571928172480 [71] := branch (takeCase (fun _ => quick 5133616847773 (by decide)) (takeCase (fun _ => quick 504606394375931 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 23999456620295 23449063167600 [71] := branch (takeCase (fun _ => quick 268637477872469 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [41, 71] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 8008988585 7821273600 [71] := branch (takeCase (fun _ => quick 50334747803 (by decide)) (takeCase (fun _ => quick 5078389920013 (by decide)) (takeCase (fun _ => quick 92721738826763 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 328368531985 320858438400 [71] := branch (takeCase (fun _ => quick 1802922092323 (by decide)) (takeCase (fun _ => quick 235536390881093 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3 : certified 13463109811385 13155382195200 [71] := branch (takeCase (fun _ => quick 54241639005803 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_4 : certified 551987502266785 539370856224000 [71] := branch (takeCase (fun _ => quick 6526023218900083 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [41, 71] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 184206737455 179889907680 [71] := branch (takeCase (fun _ => quick 964972362013 (by decide)) (takeCase (fun _ => quick 135334380698939 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_2 : certified 7552476235655 7379769307920 [71] := branch (takeCase (fun _ => quick 67747385197013 (by decide)) (takeCase (fun _ => quick 1716906463234483 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 309651525661855 302574824717760 [71] := branch (takeCase (fun _ => quick 4235078919074509 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [41, 71] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 4236754961465 4137468491520 [71] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 173706953420065 169734719306880 [71] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [41, 71] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 97445364113695 95161775919840 [71] := branch (takeCase (fun _ => quick 867617181754957 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [41, 71] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [41, 71] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 41, 71] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_73 : safe 20423677885 20240865792 1 73 48 :=
  scan_sound 20423677885 20240865792 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(636466878499,0),(7,0),(3,0),(23,0),(272487012827,0),(3,0),(11,0),(5,0),(3,0),(271859109637,0),(19,0),(3,0),(5,0),(2172508690109,0),(3,0),(7,0),(41,0),(3,0),(118202868463,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_169 : safe 20423677885 20240865792 1 169 27 :=
  scan_sound 20423677885 20240865792 1 169 [(13,0),(3,0),(490372852141,0),(5,0),(3,0),(243257749747,0),(13,0),(3,0),(5,0),(11,0),(3,0),(3501272250199,0),(334052810537,0),(3,0),(1711663036117,0),(121165357007,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1264646296787,0),(3,0),(5,0),(7,0),(3,0),(13,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 20423677885 20240865792 1 := block (n:=75) (join z_2_2_1_1_11_73 z_2_2_1_1_11_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_73 : safe 20423677885 20240865792 2 73 48 :=
  scan_sound 20423677885 20240865792 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(322585081757153,0),(7,0),(3,0),(247207317068057,0),(13,0),(3,0),(11,0),(5,0),(3,0),(54119922517169,0),(99572790762329,0),(3,0),(5,0),(395743391502497,0),(3,0),(7,0),(19,0),(3,0),(8176926756473,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_169 : safe 20423677885 20240865792 2 169 27 :=
  scan_sound 20423677885 20240865792 2 169 [(13,0),(3,0),(378760094157569,0),(5,0),(3,0),(325383792792257,0),(332773145629553,0),(3,0),(5,0),(11,0),(3,0),(169,0),(665405406387305,0),(3,0),(19,0),(803807600322233,0),(3,0),(7,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(7,0),(3,0),(13,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 20423677885 20240865792 2 := block (n:=75) (join z_2_2_1_1_12_73 z_2_2_1_1_12_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_73 : safe 20423677885 20240865792 3 73 48 :=
  scan_sound 20423677885 20240865792 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(21017110460506315,0),(7,0),(3,0),(115,0),(6725637153924851,0),(3,0),(11,0),(5,0),(3,0),(6913889308903597,0),(247,0),(3,0),(5,0),(4256288155079381,0),(3,0),(7,0),(205,0),(3,0),(15989740863688159,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_169 : safe 20423677885 20240865792 3 169 27 :=
  scan_sound 20423677885 20240865792 3 169 [(13,0),(3,0),(205,0),(5,0),(3,0),(12279117115192507,0),(13,0),(3,0),(5,0),(11,0),(3,0),(67568758868347351,0),(21860425596202409,0),(3,0),(11433314272065181,0),(25934771580981887,0),(3,0),(7,0),(5,0),(3,0),(11,0),(4546985455385435,0),(3,0),(5,0),(7,0),(3,0),(13,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 20423677885 20240865792 3 := block (n:=75) (join z_2_2_1_1_13_73 z_2_2_1_1_13_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_73 : safe 20423677885 20240865792 4 73 19 :=
  scan_sound 20423677885 20240865792 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 20423677885 20240865792 4 := block (n:=19) z_2_2_1_1_14_73 (by decide)
private lemma b_2_2_1_1_15 : barrier 20423677885 20240865792 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 20423677885 20240865792 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 20423677885 20240865792 [] := by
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

private lemma row_2_2_1_1 : certified 287657435 281123136 [71] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 20462239951 (by decide)) (takeCase (fun _ => quick 81805465713593 (by decide)) (takeCase (fun _ => quick 496532947609663 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 11793954835 11532741984 [71] := branch (takeCase (fun _ => quick 11853571009 (by decide)) (takeCase (fun _ => quick 34642087376855 (by decide)) (takeCase (fun _ => quick 2579847873278737 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 483552148235 472849114752 [71] := branch (takeCase (fun _ => quick 15098376410585 (by decide)) (takeCase (fun _ => quick 1121271305799007 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 19825638077635 19386820398240 [71] := branch (takeCase (fun _ => quick 259761213237553 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_5 : certified 812851161183035 794859643021248 [71] := branch (takeCase (fun _ => quick 22801886850409673 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [41, 71] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 6616121005 6477545592 [71] := branch (takeCase (fun _ => quick 189353664895 (by decide)) (takeCase (fun _ => quick 12119691463673 (by decide)) (takeCase (fun _ => quick 167731301855407 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 271260961205 265733596548 [71] := branch (takeCase (fun _ => quick 10759059373031 (by decide)) (takeCase (fun _ => quick 789013530577297 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3 : certified 11121699409405 10895231685744 [71] := branch (takeCase (fun _ => quick 89346498150031 (by decide)) (takeCase (fun _ => quick 9430390882540505 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 455989675785605 446704653342780 [71] := branch (takeCase (fun _ => quick 758782327930295 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [41, 71] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 152170783115 148995262080 [71] := branch (takeCase (fun _ => quick 1197970325081 (by decide)) (takeCase (fun _ => quick 29144397295711 (by decide)) (takeCase (fun _ => quick 672865134797609 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 6239002107715 6112353251520 [71] := branch (takeCase (fun _ => quick 48195285755569 (by decide)) (takeCase (fun _ => quick 3690680637939527 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 255799086416315 250610030818560 [71] := branch (takeCase (fun _ => quick 2930162773640009 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [41, 71] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 3499928011645 3426902741304 [71] := branch (takeCase (fun _ => quick 68833114403983 (by decide)) (takeCase (fun _ => quick 7968035691658433 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 143497048477445 140584605315876 [71] := branch (takeCase (fun _ => quick 2154108109962551 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [41, 71] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 80498344267835 78818774763456 [71] := branch (takeCase (fun _ => quick 169 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [41, 71] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [41, 71] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 41, 71] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 5465491265 5342077440 [71] := branch (takeCase (fun _ => quick 25907897747 (by decide)) (takeCase (fun _ => quick 5137848298069 (by decide)) (takeCase (fun _ => quick 294171754762883 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2 : certified 224085141865 219152367360 [71] := branch (takeCase (fun _ => quick 829260703579 (by decide)) (takeCase (fun _ => quick 36499622897741 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3 : certified 9187490816465 8985374254080 [71] := branch (takeCase (fun _ => quick 6047920792547 (by decide)) (takeCase (fun _ => quick 2041182548809093 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 376687123475065 368400471609600 [71] := branch (takeCase (fun _ => quick 1110645911303467 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [41, 71] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 125706299095 123090367680 [71] := branch (takeCase (fun _ => quick 212393979877 (by decide)) (takeCase (fun _ => quick 108895665382835 (by decide)) (takeCase (fun _ => quick 1123673036016757 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 5153958262895 5049635797920 [71] := branch (takeCase (fun _ => quick 9383379699293 (by decide)) (takeCase (fun _ => quick 2991280369093819 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 211312288778695 207037998437760 [71] := branch (takeCase (fun _ => quick 913020709914133 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [41, 71] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 2891244879185 2831301043200 [71] := branch (takeCase (fun _ => quick 13659124984163 (by decide)) (takeCase (fun _ => quick 1590027734018053 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 118541040046585 116150754700800 [71] := branch (takeCase (fun _ => quick 751229700624043 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [41, 71] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 66498632221255 65120146580160 [71] := branch (takeCase (fun _ => quick 558176041422997 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [41, 71] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [41, 71] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 41, 71] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 103844334035 101500209216 [71] := branch (takeCase (fun _ => quick 3424583573633 (by decide)) (takeCase (fun _ => quick 3219042924151 (by decide)) (takeCase (fun _ => quick 19002614296165841 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 4257617695435 4163925249504 [71] := branch (takeCase (fun _ => quick 217397242656409 (by decide)) (takeCase (fun _ => quick 17710476614100671 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 174562325512835 170723351901312 [71] := branch (takeCase (fun _ => quick 4264839639493361 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [41, 71] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 2388419682805 2338733987352 [71] := branch (takeCase (fun _ => quick 161613662537767 (by decide)) (takeCase (fun _ => quick 10503653010793025 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 97925206995005 95943777623988 [71] := branch (takeCase (fun _ => quick 4847027992810991 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [41, 71] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 54933652704515 53795110884480 [71] := branch (takeCase (fun _ => quick 674333186891633 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [41, 71] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [41, 71] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 41, 71] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1973042346665 1928504712960 [71] := branch (takeCase (fun _ => quick 17068415503259 (by decide)) (takeCase (fun _ => quick 1893385571835661 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 80894736213265 79114610010240 [71] := branch (takeCase (fun _ => quick 939790276547107 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [41, 71] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 45379973973295 44435962761120 [71] := branch (takeCase (fun _ => quick 618433779779869 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [41, 71] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [41, 71] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 41, 71] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 37487804586635 36641590284096 [71] := branch (takeCase (fun _ => quick 1500573549340505 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [41, 71] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_2_1 : certified 862219505492605 844283309462712 [71] := branch (takeCase (fun _ => quick 50904314642767 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [41, 71] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [41, 71] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 41, 71] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 712268287146065 696190216135680 [71] := branch (takeCase (fun _ => quick 808305054574691 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [41, 71] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [41, 71] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 41, 71] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [41, 71] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 41, 71] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [41, 71] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 41, 71] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 41, 71] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 41, 71] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_73 : safe 13974095395 13818470400 1 73 48 :=
  scan_sound 13974095395 13818470400 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(183582883471,0),(7,0),(3,0),(5,0),(141260953367,0),(3,0),(201338398699,0),(65,0),(3,0),(104348049637,0),(193254986291,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(12446852297,0),(3,0),(229027329469,0),(7,0),(3,0),(115,0),(104423298821,0),(3,0),(11,0),(5,0),(3,0),(59020079131,0),(95,0),(3,0),(5,0),(335656279907,0),(3,0),(7,0),(205,0),(3,0),(70233741937,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_169 : safe 13974095395 13818470400 1 169 6 :=
  scan_sound 13974095395 13818470400 1 169 [(13,0),(3,0),(405383920243,0),(5,0),(3,0),(132965646061,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 13974095395 13818470400 1 := block (n:=54) (join z_3_1_1_1_11_73 z_3_1_1_1_11_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_73 : safe 13974095395 13818470400 2 73 48 :=
  scan_sound 13974095395 13818470400 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(4134518057591,0),(3,0),(27547048262159,0),(3676193228711,0),(3,0),(65,0),(10921508616479,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(20155718932151,0),(3,0),(37832943910079,0),(7,0),(3,0),(39213080516231,0),(65,0),(3,0),(11,0),(5,0),(3,0),(25883967771119,0),(45470583917639,0),(3,0),(5,0),(51355499446271,0),(3,0),(7,0),(95,0),(3,0),(65023472989991,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_169 : safe 13974095395 13818470400 2 169 6 :=
  scan_sound 13974095395 13818470400 2 169 [(13,0),(3,0),(17703053011871,0),(5,0),(3,0),(63188423823839,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 13974095395 13818470400 2 := block (n:=54) (join z_3_1_1_1_12_73 z_3_1_1_1_12_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_73 : safe 13974095395 13818470400 3 73 48 :=
  scan_sound 13974095395 13818470400 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(2318844638738903,0),(3,0),(806341390309219,0),(65,0),(3,0),(331224763086733,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2196359478209993,0),(3,0),(4160496212674069,0),(7,0),(3,0),(115,0),(7024411739224301,0),(3,0),(11,0),(5,0),(3,0),(7546600289538931,0),(1235,0),(3,0),(5,0),(1106273280055883,0),(3,0),(7,0),(205,0),(3,0),(1171331972810113,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_169 : safe 13974095395 13818470400 3 169 6 :=
  scan_sound 13974095395 13818470400 3 169 [(13,0),(3,0),(205,0),(5,0),(3,0),(13722671619139621,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 13974095395 13818470400 3 := block (n:=54) (join z_3_1_1_1_13_73 z_3_1_1_1_13_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_73 : safe 13974095395 13818470400 4 73 23 :=
  scan_sound 13974095395 13818470400 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(147873360924607799,0),(3,0),(216965098641582119,0),(39253826282894999,0),(3,0),(124325012110001639,0),(89121042223508039,0),(3,0),(102758727304193399,0),(5,0),(3,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 13974095395 13818470400 4 := block (n:=23) z_3_1_1_1_14_73 (by decide)
private lemma b_3_1_1_1_15 : barrier 13974095395 13818470400 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 13974095395 13818470400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 13974095395 13818470400 [] := by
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

private lemma row_3_1_1_1 : certified 196818245 191923200 [71] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 61302348049 (by decide)) (takeCase (fun _ => quick 12017790741479 (by decide)) (takeCase (fun _ => quick 53580046117729 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 8069548045 7873420800 [71] := branch (takeCase (fun _ => quick 70399958239 (by decide)) (takeCase (fun _ => quick 6942421112489 (by decide)) (takeCase (fun _ => quick 303276423777679 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 330851469845 322814822400 [71] := branch (takeCase (fun _ => quick 3068907132359 (by decide)) (takeCase (fun _ => quick 302300652951169 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 13564910263645 13235412288000 [71] := branch (takeCase (fun _ => quick 109420160509039 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_5 : certified 556161320809445 542651908377600 [71] := branch (takeCase (fun _ => quick 3555712405615319 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [41, 71] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_2_1_11_73 : safe 321404194085 318400588800 1 73 48 :=
  scan_sound 321404194085 318400588800 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(5661578332259,0),(319568309317,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(6033565183519,0),(3,0),(191039752523,0),(7,0),(3,0),(115,0),(6549888956227,0),(3,0),(11,0),(5,0),(3,0),(5858142922397,0),(95,0),(3,0),(5,0),(2354541432469,0),(3,0),(7,0),(205,0),(3,0),(8825606268599,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_2_1_11_169 : safe 321404194085 318400588800 1 169 23 :=
  scan_sound 321404194085 318400588800 1 169 [(13,0),(3,0),(2510026845701,0),(5,0),(3,0),(1450412074907,0),(65,0),(3,0),(5,0),(11,0),(3,0),(939197973983,0),(1885656965281,0),(3,0),(9748876105709,0),(6930252420247,0),(3,0),(7,0),(5,0),(3,0),(11,0),(7144546677883,0),(3,0)] (by decide)
private lemma b_3_1_2_1_11 : barrier 321404194085 318400588800 1 := block (n:=71) (join z_3_1_2_1_11_73 z_3_1_2_1_11_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_2_1_12_73 : safe 321404194085 318400588800 2 73 48 :=
  scan_sound 321404194085 318400588800 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(520199971588153,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1013740716495457,0),(3,0),(117316762896793,0),(7,0),(3,0),(973310849504017,0),(65,0),(3,0),(11,0),(5,0),(3,0),(1323949392009193,0),(415339205777233,0),(3,0),(5,0),(798858143633497,0),(3,0),(7,0),(95,0),(3,0),(955653854361457,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_2_1_12_169 : safe 321404194085 318400588800 2 169 23 :=
  scan_sound 321404194085 318400588800 2 169 [(13,0),(3,0),(1911854341160377,0),(5,0),(3,0),(197783962674553,0),(1986909039312553,0),(3,0),(5,0),(11,0),(3,0),(845,0),(1483506412863457,0),(3,0),(95,0),(691310983726513,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0)] (by decide)
private lemma b_3_1_2_1_12 : barrier 321404194085 318400588800 2 := block (n:=71) (join z_3_1_2_1_12_73 z_3_1_2_1_12_169) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_2_1_13_73 : safe 321404194085 318400588800 3 73 48 :=
  scan_sound 321404194085 318400588800 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(63409722586287391,0),(3,0),(77023485468302003,0),(7,0),(3,0),(115,0),(95245364295372187,0),(3,0),(11,0),(5,0),(3,0),(148274624634868997,0),(1235,0),(3,0),(5,0),(169538309210915821,0),(3,0),(7,0),(205,0),(3,0),(135174515849825831,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_2_1_13_169 : safe 321404194085 318400588800 3 169 6 :=
  scan_sound 321404194085 318400588800 3 169 [(13,0),(3,0),(205,0),(5,0),(3,0),(69784486341403427,0)] (by decide)
private lemma b_3_1_2_1_13 : barrier 321404194085 318400588800 3 := block (n:=54) (join z_3_1_2_1_13_73 z_3_1_2_1_13_169) (by decide)
private lemma b_3_1_2_1_14 : barrier 321404194085 318400588800 4 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_2_1_15 : barrier 321404194085 318400588800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_2_1_16 : barrier 321404194085 318400588800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_2_1_1 : certified 321404194085 318400588800 [] := by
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

private lemma row_3_1_2_1 : certified 4526819635 4422230400 [71] := branch (takeCase row_3_1_2_1_1 (takeCase (fun _ => quick 342566035223 (by decide)) (takeCase (fun _ => quick 284413634507953 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2 : certified 185599605035 181416737600 [71] := branch (takeCase (fun _ => quick 474233754233 (by decide)) (takeCase (fun _ => quick 97643233983 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3 : certified 7609583806435 7438191532800 [71] := branch (takeCase (fun _ => quick 49844106309073 (by decide)) (takeCase (fun _ => quick 4338068657333543 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 311992936063835 304965958136000 [71] := branch (takeCase (fun _ => quick 2680267219666793 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [41, 71] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 104116851605 101719296000 [71] := branch (takeCase (fun _ => quick 973102275911 (by decide)) (takeCase (fun _ => quick 103067386909441 (by decide)) (takeCase (fun _ => quick 4778939650954871 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 4268790915805 4172913024000 [71] := branch (takeCase (fun _ => quick 13180185919471 (by decide)) (takeCase (fun _ => quick 3274253195051801 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 175020427548005 171091855872000 [71] := branch (takeCase (fun _ => quick 1738891229971031 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [41, 71] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 2394687586915 2339551804800 [71] := branch (takeCase (fun _ => quick 29448594582097 (by decide)) (takeCase (fun _ => quick 203876692514087 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 98182191063515 95977327611200 [71] := branch (takeCase (fun _ => quick 319595093524457 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [41, 71] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 55077814499045 53809699507200 [71] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [41, 71] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [41, 71] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 41, 71] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 3739546655 3656136960 [71] := branch (takeCase (fun _ => quick 47633002061 (by decide)) (takeCase (fun _ => quick 2574241141963 (by decide)) (takeCase (fun _ => quick 57727482206045 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2 : certified 153321412855 149988666240 [71] := branch (takeCase (fun _ => quick 1614855790981 (by decide)) (takeCase (fun _ => quick 33672596092883 (by decide)) (takeCase (fun _ => quick 8795273916064789 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 6286177927055 6149622366720 [71] := branch (takeCase (fun _ => quick 16602650235389 (by decide)) (takeCase (fun _ => quick 4944980617864603 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 257733295009255 252134604086400 [71] := branch (takeCase (fun _ => quick 1030932195605941 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [41, 71] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 86009573065 84243489120 [71] := branch (takeCase (fun _ => quick 18094417723 (by decide)) (takeCase (fun _ => quick 26520342531533 (by decide)) (takeCase (fun _ => quick 4816732556390059 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 3526392495665 3455988851280 [71] := branch (takeCase (fun _ => quick 23378449855043 (by decide)) (takeCase (fun _ => quick 2820348030327061 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 144582092322265 141697548699840 [71] := branch (takeCase (fun _ => quick 1486096293317899 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [41, 71] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 1978220180495 1937752588800 [71] := branch (takeCase (fun _ => quick 21772033158269 (by decide)) (takeCase (fun _ => quick 1234207453864219 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 81107027400295 79493993107200 [71] := branch (takeCase (fun _ => quick 1017004464720949 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [41, 71] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 45499064151385 44568461881440 [71] := branch (takeCase (fun _ => quick 19192609324939 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [41, 71] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [41, 71] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 41, 71] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 71051386445 69476198400 [71] := branch (takeCase (fun _ => quick 61490050079 (by decide)) (takeCase (fun _ => quick 61099213468009 (by decide)) (takeCase (fun _ => quick 4664400464464079 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 2913106844245 2850178329600 [71] := branch (takeCase (fun _ => quick 25320168199 (by decide)) (takeCase (fun _ => quick 1779258300728129 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 119437380614045 116858965708800 [71] := branch (takeCase (fun _ => quick 446447987148719 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [41, 71] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1634181888235 1600847404800 [71] := branch (takeCase (fun _ => quick 21271452303673 (by decide)) (takeCase (fun _ => quick 542711792959103 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 67001457417635 65672859011200 [71] := branch (takeCase (fun _ => quick 127292543492753 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [41, 71] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 37586183429405 36822385152000 [71] := branch (takeCase (fun _ => quick 214672901186351 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [41, 71] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_4_1 : certified 864482218876315 846917753337600 [71] := branch (takeCase (fun _ => quick 8769069107801257 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [41, 71] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [41, 71] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 41, 71] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1349976342455 1320057365760 [71] := branch (takeCase (fun _ => quick 3562634288453 (by decide)) (takeCase (fun _ => quick 1157733050776339 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 55349030040655 54153781933440 [71] := branch (takeCase (fun _ => quick 689924035549117 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [41, 71] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_2_1 : certified 31049455876465 30416321802720 [71] := branch (takeCase (fun _ => quick 362941097532931 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [41, 71] := branch (takeCase row_3_4_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 714137485158695 699630403852800 [71] := branch (takeCase (fun _ => quick 762048652241909 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [41, 71] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [41, 71] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 41, 71] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 25649550506645 25081099545600 [71] := branch (takeCase (fun _ => quick 300624668602439 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [41, 71] := branch (takeCase row_3_5_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 589939661652835 577910335363200 [71] := branch (takeCase (fun _ => quick 6677664028325713 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [41, 71] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [41, 71] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 41, 71] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 487341459626255 476540900962560 [71] := branch (takeCase (fun _ => quick 6347733523365245 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [41, 71] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [41, 71] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 41, 71] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [41, 71] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 41, 71] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [41, 71] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 41, 71] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 41, 71] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 41, 71] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (capEnd (by decide)))))))))))

private lemma row_4_1_1_1 : certified 2558637185 2495082240 [71] := branch (takeCase (fun _ => quick 25295100371 (by decide)) (takeCase (fun _ => quick 279074526229 (by decide)) (takeCase (fun _ => quick 78859268807363 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_2 : certified 104904124585 102357778560 [71] := branch (takeCase (fun _ => quick 568014303643 (by decide)) (takeCase (fun _ => quick 41202248597645 (by decide)) (takeCase (fun _ => quick 7203831943813387 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 4301069107985 4196728327680 [71] := branch (takeCase (fun _ => quick 55878894892067 (by decide)) (takeCase (fun _ => quick 2908871500602181 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 176343833427385 172065920841600 [71] := branch (takeCase (fun _ => quick 1026200462641003 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [41, 71] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 58848655255 57490853280 [71] := branch (takeCase (fun _ => quick 604150316197 (by decide)) (takeCase (fun _ => quick 9316683170579 (by decide)) (takeCase (fun _ => quick 3716120539990069 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 2412794865455 2358493814320 [71] := branch (takeCase (fun _ => quick 21792190469405 (by decide)) (takeCase (fun _ => quick 287930235649867 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 98924589483655 96699615216960 [71] := branch (takeCase (fun _ => quick 682846905600469 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [41, 71] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1353519070865 1322393587200 [71] := branch (takeCase (fun _ => quick 2127408703907 (by decide)) (takeCase (fun _ => quick 260530325024197 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 55494281905465 54249622636800 [71] := branch (takeCase (fun _ => quick 250600778652907 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [41, 71] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 31130938629895 30415156467360 [71] := branch (takeCase (fun _ => quick 304653451266901 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [41, 71] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 716011588487585 699548702711040 [71] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [41, 71] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [41, 71] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 41, 71] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 48614106515 47531316672 [71] := branch (takeCase (fun _ => quick 532232293697 (by decide)) (takeCase (fun _ => quick 225887024337463 (by decide)) (takeCase (fun _ => quick 14653865019111569 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 1993178367115 1949915681568 [71] := branch (takeCase (fun _ => quick 44752702568281 (by decide)) (takeCase (fun _ => quick 2492238070382303 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 81720313051715 79947674642304 [71] := branch (takeCase (fun _ => quick 915000500292017 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [41, 71] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 1118124449845 1095200754984 [71] := branch (takeCase (fun _ => quick 46806355613671 (by decide)) (takeCase (fun _ => quick 3966504581144297 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 45843102443645 44929307162796 [71] := branch (takeCase (fun _ => quick 201345842852879 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [41, 71] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_3_1 : certified 25716862346435 25191597836160 [71] := branch (takeCase (fun _ => quick 53430878315057 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [41, 71] := branch (takeCase row_4_2_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 591487833968005 579408730703208 [71] := branch (takeCase (fun _ => quick 25361144356193911 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [41, 71] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [41, 71] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 41, 71] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 923668023785 903219770880 [71] := branch (takeCase (fun _ => quick 1468488863195 (by decide)) (takeCase (fun _ => quick 379032053051341 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 37870388975185 37053515838720 [71] := branch (takeCase (fun _ => quick 451406522093155 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [41, 71] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_2_1 : certified 21244364547055 20811688887360 [71] := branch (takeCase (fun _ => quick 142002870814429 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2_2 : certified 871018946429255 853774760783840 [71] := branch (takeCase (fun _ => quick 611193806003093 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [41, 71] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 488620384582265 478706478566400 [71] := branch (takeCase (fun _ => quick 3116957177791787 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [41, 71] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [41, 71] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 41, 71] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 17549692451915 17161300400832 [71] := branch (takeCase (fun _ => quick 47504284857881 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 719537390528515 704021918824608 [71] := branch (takeCase (fun _ => quick 47894461354150513 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [41, 71] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 403642926394045 395424963402504 [71] := branch (takeCase (fun _ => quick 27129604476430735 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [41, 71] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [41, 71] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 41, 71] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 333444156586385 326064832369920 [71] := branch (takeCase (fun _ => quick 3055195473436835 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [41, 71] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [41, 71] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 41, 71] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [41, 71] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 41, 71] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [41, 71] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 41, 71] := branch (takeCase row_4_7_1 (capEnd (by decide)))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [41, 71] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 41, 71] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 41, 71] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 41, 71] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 33262283405 32436149760 [71] := branch (takeCase (fun _ => quick 383911344479 (by decide)) (takeCase (fun _ => quick 13235975634985 (by decide)) (takeCase (fun _ => quick 1645060946620943 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 1363753619605 1330654429440 [71] := branch (takeCase (fun _ => quick 985567479367 (by decide)) (takeCase (fun _ => quick 442001057857025 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 55913898403805 54557603896320 [71] := branch (takeCase (fun _ => quick 69934496839919 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [41, 71] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_2_1 : certified 765032518315 747382950720 [71] := branch (takeCase (fun _ => quick 4374418004473 (by decide)) (takeCase (fun _ => quick 724469378744831 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 31366333250915 30660495811680 [71] := branch (takeCase (fun _ => quick 344219511661649 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [41, 71] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 17595747921245 17191159372800 [71] := branch (takeCase (fun _ => quick 129766123148399 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 721425664771045 705246847603200 [71] := branch (takeCase (fun _ => quick 7522182800290519 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [41, 71] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 404702202188635 395398017080640 [71] := branch (takeCase (fun _ => quick 1549607246785897 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [41, 71] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [41, 71] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 41, 71] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 631983384695 617908652928 [71] := branch (takeCase (fun _ => quick 14278454428421 (by decide)) (takeCase (fun _ => quick 1829367370556755 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 25911318772495 25348966880832 [71] := branch (takeCase (fun _ => quick 1584399070107517 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [41, 71] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 14535617847985 14237645211216 [71] := branch (takeCase (fun _ => quick 532398362195011 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_2 : certified 595960331767385 584082445212504 [71] := branch (takeCase (fun _ => quick 105257172920651 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [41, 71] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 334319210503655 327491586051840 [71] := branch (takeCase (fun _ => quick 4411964857470389 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [41, 71] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [41, 71] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 41, 71] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 12007684309205 11741886213120 [71] := branch (takeCase (fun _ => quick 144759808140167 (by decide)) (takeCase (fun _ => quick 6332966235029185 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 492315056677405 481696903457280 [71] := branch (takeCase (fun _ => quick 2316199543565359 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [41, 71] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 276176739111715 270552628160640 [71] := branch (takeCase (fun _ => quick 2973213292361233 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [41, 71] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [41, 71] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 41, 71] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1 : certified 228146001874895 223097459856768 [71] := branch (takeCase (fun _ => quick 15980624707074365 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [41, 71] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [41, 71] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 41, 71] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [41, 71] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [41, 71] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 41, 71] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [41, 71] := branch (capEnd (by decide))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [41, 71] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 41, 71] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [41, 71] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 41, 71] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 41, 71] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 41, 71] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 432409684265 421670027520 [71] := branch (takeCase (fun _ => quick 787711631387 (by decide)) (takeCase (fun _ => quick 207128285230477 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 17728797054865 17298510890880 [71] := branch (takeCase (fun _ => quick 160850919449251 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_3 : certified 726880679249465 709248986288640 [71] := branch (takeCase (fun _ => quick 9904912922739179 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [41, 71] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 9945422738095 9715980217440 [71] := branch (takeCase (fun _ => quick 67068782619805 (by decide)) (takeCase (fun _ => quick 8953276172048699 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 407762332261895 398586521777360 [71] := branch (takeCase (fun _ => quick 1995720583352789 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [41, 71] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 228744722976185 223485114585600 [71] := branch (takeCase (fun _ => quick 863804895603563 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [41, 71] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [41, 71] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 41, 71] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1 : certified 8215784001035 8032814024256 [71] := branch (takeCase (fun _ => quick 283670034912473 (by decide)) (takeCase (fun _ => quick 18841849345290271 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 336847144042435 329536632471264 [71] := branch (takeCase (fun _ => quick 1008137677770289 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [41, 71] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 188963032023805 185089423142232 [71] := branch (takeCase (fun _ => quick 568693164154447 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [41, 71] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [41, 71] := branch (capEnd (by decide))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [41, 71] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 41, 71] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 156099896019665 152644549962240 [71] := branch (takeCase (fun _ => quick 565409126185187 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [41, 71] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [41, 71] := branch (capEnd (by decide))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [41, 71] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 41, 71] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [41, 71] := branch (capEnd (by decide))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [41, 71] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 41, 71] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [41, 71] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 41, 71] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [41, 71] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 41, 71] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 41, 71] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 41, 71] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 5621325895445 5481710438400 [71] := branch (takeCase (fun _ => quick 23525367539399 (by decide)) (takeCase (fun _ => quick 5090045440226689 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 230474361713245 224880644889600 [71] := branch (takeCase (fun _ => quick 303439246175599 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [41, 71] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 129290495595235 126307744684800 [71] := branch (takeCase (fun _ => quick 1632665870818513 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [41, 71] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [41, 71] := branch (capEnd (by decide))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [41, 71] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 41, 71] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 106805192013455 104426583851520 [71] := branch (takeCase (fun _ => quick 761730291911933 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [41, 71] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [41, 71] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 41, 71] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [41, 71] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 41, 71] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [41, 71] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 41, 71] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [41, 71] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 41, 71] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 41, 71] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 41, 71] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 73077236640785 71262235779840 [71] := branch (takeCase (fun _ => quick 246211630457123 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [41, 71] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [41, 71] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 41, 71] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [41, 71] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 41, 71] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [41, 71] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 41, 71] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [41, 71] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 41, 71] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 41, 71] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 41, 71] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [41, 71] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 41, 71] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [41, 71] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 41, 71] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [41, 71] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 41, 71] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 41, 71] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 41, 71] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [41, 71] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [41, 71] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 41, 71] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [41, 71] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 41, 71] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 41, 71] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 41, 71] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [41, 71] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 41, 71] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 41, 71] := branch (capEnd (by decide))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 41, 71] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 41, 71] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [41, 71] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 41, 71] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 41, 71] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 41, 71] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 41, 71] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 41, 71] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 41, 71] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 41, 71] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 41, 57, 65, 69, 71, 95, 115, 123, 195, 205, 213, 247, 285, 299, 345, 355, 437, 533, 615, 741, 779, 897, 923, 943, 1065, 1235, 1311, 1349, 1495, 1599, 1633, 2185, 2337, 2665, 2769, 2829, 2911, 3705, 3895, 4047, 4485, 4615, 4715, 4899, 5681, 6555, 6745, 7995, 8165, 8733, 10127, 11685, 12259, 13845, 14145, 14555, 17043, 17537, 17917, 20235, 21229, 24495, 28405, 30381, 31027, 36777, 37843, 43665, 50635, 52611, 53751, 55309, 61295, 63687, 66953, 85215, 87685, 89585, 93081, 106145, 113529, 151905, 155135, 165927, 183885, 189215, 200859, 232921, 263055, 268755, 276545, 318435, 334765, 403351, 465405, 567645, 698763, 719017, 829635, 870389, 1004295, 1164605, 1210053, 1272107, 2016755, 2157051, 2611167, 3493815, 3595085, 3816321, 4351945, 6050265, 6360535, 10785255, 13055835, 16537391, 19081605, 49612173, 82686955]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 248060865 39 31 239649855 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 73 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*41^g*71^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*41^g*71^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 41 g*geomSum 71 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 248060865 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 41)) (Nat.le_self_pow hh.ne' 71))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 73^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 73^8 ≤ m := by
      rw [show 73^8=73^7*73 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 248060865*73^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 73 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 73) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=41) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=71) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*41^g*71^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*41^g) (71^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (41^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 41),
      sigSum (by norm_num : Nat.Prime 71)]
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
  have lim : 3*N*73^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 248060865 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*41^(g-1)*71^(h-1)*m
  have en : 3*N*m = 248060865*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 41) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 71) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (49612173*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 248060865*M = 49612173*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (49612173*M) := (show Odd 49612173 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 71 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (41, 1, false), (71, 1, false)] 73 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*41^e5*71^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := caseK
