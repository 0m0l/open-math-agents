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

private def limit (N D : ℕ) := max 61 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*61*(3000000*61) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*61+1) ≤ N*u*(3000000*61) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*61+1) ≤ N*u^2*(3000000*61))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 61 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*61^3*(3000000*61)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*61 ≤ q := by omega
  have pp : 61 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*61 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 61^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<61) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 61^3 ≤ p^a*q^(b-1) := by
      have l : 61^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 61^3=61*61^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 61 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*61+1) ≤ N*p^a*(3000000*61) := by
    have t : D*(u+1)*(3000000*61+1) ≤ N*u*(3000000*61) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*61+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*61 ≤ q-3000000*61 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    61 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 61 n)
    (cap : 10^21 ≤ 3*(N*(61+2*n)^a)*(61+2*n) ∨
      D*(61+2*n)^2 ≤ N*(60+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 61+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (60+2*n) (by omega)
      rw [show 60+2*n+1 = 61+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (60+2*n)^2*x) eq
      have pos : 0 < (60+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-30) (by omega)
  rw [show 61+2*(k-30)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*61^2≤N*60^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*61^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*61^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*61^2) :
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
private lemma z_1_1_1_1_11_61 : safe 68711695 67737600 1 61 40 :=
  scan_sound 68711695 67737600 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(732817789,70),(204986963,66),(3,0),(7,0),(348558821,56),(3,0),(981388873,52),(5,0),(3,0),(801063331,45),(7,0),(3,0),(5,0),(423263627,37),(3,0),(42729679,34),(65,0),(3,0),(71480257,31),(531032951,30),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(561588437,22),(3,0),(1356464569,21),(7,0),(3,0),(115,0),(1363773281,19)] (by decide)
private lemma b_1_1_1_1_11 : barrier 68711695 67737600 1 := block (n:=40) z_1_1_1_1_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_61 : safe 68711695 67737600 2 61 40 :=
  scan_sound 68711695 67737600 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(19642967579,0),(3455198651,0),(3,0),(7,0),(58989456779,0),(3,0),(95,0),(5,0),(3,0),(61052451419,0),(7,0),(3,0),(5,0),(110442349931,0),(3,0),(74232248099,0),(35019249371,0),(3,0),(65,0),(51735766259,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(56581852331,0),(3,0),(187995535379,0),(7,0),(3,0),(83162207291,0),(65,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 68711695 67737600 2 := block (n:=40) z_1_1_1_1_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_61 : safe 68711695 67737600 3 61 40 :=
  scan_sound 68711695 67737600 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(2706426028429,0),(2665,0),(3,0),(7,0),(4979024894981,0),(3,0),(65,0),(5,0),(3,0),(6598203859411,0),(7,0),(3,0),(5,0),(5426844363083,0),(3,0),(7754219158759,0),(65,0),(3,0),(3130592029513,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(10755069820373,0),(3,0),(2166253282609,0),(7,0),(3,0),(115,0),(35123369867561,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 68711695 67737600 3 := block (n:=40) z_1_1_1_1_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_61 : safe 68711695 67737600 4 61 40 :=
  scan_sound 68711695 67737600 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(6502402182539,0),(386016703927499,0),(3,0),(7,0),(509218841118059,0),(3,0),(452115567215099,0),(5,0),(3,0),(253711365815819,0),(7,0),(3,0),(5,0),(151389408676139,0),(3,0),(665518393869659,0),(163940455849739,0),(3,0),(1604263470528539,0),(129904997864699,0),(3,0),(2063907634762859,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3314215198592939,0),(3,0),(1019543704024379,0),(7,0),(3,0),(131825805148619,0),(205,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 68711695 67737600 4 := block (n:=40) z_1_1_1_1_14_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_61 : safe 68711695 67737600 5 61 35 :=
  scan_sound 68711695 67737600 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(13332742628961949,0),(27224551293242483,0),(3,0),(7,0),(33638189131093541,0),(3,0),(95,0),(5,0),(3,0),(69383759206597891,0),(7,0),(3,0),(5,0),(93829656844436747,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(21663113021008391,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 68711695 67737600 5 := block (n:=35) z_1_1_1_1_15_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_61 : safe 68711695 67737600 6 61 2 :=
  scan_sound 68711695 67737600 6 61 [(0,0),(3,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 68711695 67737600 6 := block (n:=2) z_1_1_1_1_16_61 (by decide)
private lemma row_1_1_1_1_1 : certified 68711695 67737600 [] := by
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
private lemma z_1_1_1_1_21_61 : safe 4053990005 3997647360 1 61 42 :=
  scan_sound 4053990005 3997647360 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(3159394727,0),(51920800969,0),(3,0),(7,0),(53766447199,0),(3,0),(24549998411,0),(5,0),(3,0),(42784360889,0),(7,0),(3,0),(5,0),(32084716273,0),(3,0),(72278741117,0),(65,0),(3,0),(14201446451,0),(26058508789,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(59936766511,0),(3,0),(59278465691,0),(7,0),(3,0),(115,0),(40106246419,0),(3,0),(11,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 4053990005 3997647360 1 := block (n:=42) z_1_1_1_1_21_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_61 : safe 4053990005 3997647360 2 61 42 :=
  scan_sound 4053990005 3997647360 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(1678715508865,0),(3,0),(7,0),(1684479535345,0),(3,0),(95,0),(5,0),(3,0),(2536417522273,0),(7,0),(3,0),(5,0),(1166168379025,0),(3,0),(2408423432761,0),(476585776609,0),(3,0),(65,0),(5346435918505,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4354098783313,0),(3,0),(1355111770633,0),(7,0),(3,0),(6352669601281,0),(65,0),(3,0),(11,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 4053990005 3997647360 2 := block (n:=42) z_1_1_1_1_22_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_61 : safe 4053990005 3997647360 3 61 42 :=
  scan_sound 4053990005 3997647360 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(2665,0),(3,0),(7,0),(298239469949119,0),(3,0),(65,0),(5,0),(3,0),(462715027684169,0),(7,0),(3,0),(5,0),(667369274393137,0),(3,0),(314707104233285,0),(65,0),(3,0),(371204700626507,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(483270356691247,0),(3,0),(1049169347548547,0),(7,0),(3,0),(115,0),(461489850903019,0),(3,0),(11,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 4053990005 3997647360 3 := block (n:=42) z_1_1_1_1_23_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_61 : safe 4053990005 3997647360 4 61 42 :=
  scan_sound 4053990005 3997647360 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(6565213839892657,0),(3,0),(7,0),(10445348835281041,0),(3,0),(15674627868691777,0),(5,0),(3,0),(27373571188075633,0),(7,0),(3,0),(5,0),(17428835126942161,0),(3,0),(64359604598701921,0),(55528029166721905,0),(3,0),(12241892878935457,0),(12994054548727873,0),(3,0),(119924104764121489,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(173381614259047249,0),(3,0),(91399244482978561,0),(7,0),(3,0),(281534482406976433,0),(205,0),(3,0),(11,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 4053990005 3997647360 4 := block (n:=42) z_1_1_1_1_24_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_25_61 : safe 4053990005 3997647360 5 61 3 :=
  scan_sound 4053990005 3997647360 5 61 [(0,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_25 : barrier 4053990005 3997647360 5 := block (n:=3) z_1_1_1_1_25_61 (by decide)
private lemma b_1_1_1_1_26 : barrier 4053990005 3997647360 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 4053990005 3997647360 [] := by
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

private lemma row_1_1_1_1 : certified 1164605 1128960 [59] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 30664465379 (by decide)) (takeCase (fun _ => quick 205 (by decide)) (takeCase (fun _ => quick 130550625436379 (by decide)) (takeCase (fun _ => quick 8889018771365857 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_61 : safe 2817179495 2778854400 1 61 43 :=
  scan_sound 2817179495 2778854400 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(10905765403,0),(3,0),(7,0),(15536697181,0),(3,0),(24510583073,0),(5,0),(3,0),(10044230891,0),(7,0),(3,0),(5,0),(39101417107,0),(3,0),(10171500599,0),(65,0),(3,0),(9289488857,0),(38029322911,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(56436836557,0),(3,0),(12882269969,0),(7,0),(3,0),(115,0),(36019000441,0),(3,0),(11,0),(5,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 2817179495 2778854400 1 := block (n:=43) z_1_1_1_2_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_61 : safe 2817179495 2778854400 2 61 43 :=
  scan_sound 2817179495 2778854400 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(2524803477139,0),(3,0),(95,0),(5,0),(3,0),(3949064786659,0),(7,0),(3,0),(5,0),(3715422041971,0),(3,0),(2355380659819,0),(4278194444131,0),(3,0),(65,0),(6446837306299,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2059146632371,0),(3,0),(293282325979,0),(7,0),(3,0),(10242094372291,0),(65,0),(3,0),(11,0),(5,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 2817179495 2778854400 2 := block (n:=43) z_1_1_1_2_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_61 : safe 2817179495 2778854400 3 61 43 :=
  scan_sound 2817179495 2778854400 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(113147936393341,0),(3,0),(65,0),(5,0),(3,0),(139365434102171,0),(7,0),(3,0),(5,0),(449954729569363,0),(3,0),(515341101958799,0),(65,0),(3,0),(614834443957793,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1089675991995853,0),(3,0),(1141868750175689,0),(7,0),(3,0),(115,0),(579911043313921,0),(3,0),(11,0),(5,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 2817179495 2778854400 3 := block (n:=43) z_1_1_1_2_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_61 : safe 2817179495 2778854400 4 61 43 :=
  scan_sound 2817179495 2778854400 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(8341895486571379,0),(3,0),(17784365506773379,0),(5,0),(3,0),(28990038904216339,0),(7,0),(3,0),(5,0),(14241820928981299,0),(3,0),(16674212764758499,0),(18305020984339,0),(3,0),(42096540014593699,0),(12524955498672259,0),(3,0),(16799854512290419,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(42400890610016179,0),(3,0),(60557845926337219,0),(7,0),(3,0),(87273353038476499,0),(205,0),(3,0),(11,0),(5,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 2817179495 2778854400 4 := block (n:=43) z_1_1_1_2_14_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_61 : safe 2817179495 2778854400 5 61 5 :=
  scan_sound 2817179495 2778854400 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 2817179495 2778854400 5 := block (n:=5) z_1_1_1_2_15_61 (by decide)
private lemma b_1_1_1_2_16 : barrier 2817179495 2778854400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 2817179495 2778854400 [] := by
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

private lemma row_1_1_1_2 : certified 47748805 46314240 [59] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 23700604649 (by decide)) (takeCase (fun _ => quick 1744595041579 (by decide)) (takeCase (fun _ => quick 205 (by decide)) (takeCase (fun _ => quick 6618204352357219 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 1957701005 1898910720 [59] := branch (takeCase (fun _ => quick 55548539 (by decide)) (takeCase (fun _ => quick 305468088001 (by decide)) (takeCase (fun _ => quick 29350074699059 (by decide)) (takeCase (fun _ => quick 205 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 80265741205 77855366400 [59] := branch (takeCase (fun _ => quick 562228312579 (by decide)) (takeCase (fun _ => quick 10348194118361 (by decide)) (takeCase (fun _ => quick 2597571347633659 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 3290895389405 3192070049280 [59] := branch (takeCase (fun _ => quick 25136568948299 (by decide)) (takeCase (fun _ => quick 1488222842069809 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 134926710965605 130874872047360 [59] := branch (takeCase (fun _ => quick 266596751304019 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [41, 59] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_61 : safe 1580368985 1560787200 1 61 48 :=
  scan_sound 1580368985 1560787200 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(8365264031,0),(5,0),(3,0),(27351488597,1),(7,0),(3,0),(5,0),(6887584429,0),(3,0),(717814793,0),(65,0),(3,0),(432505319,0),(26485419937,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(16193480179,0),(3,0),(19940551343,0),(7,0),(3,0),(115,0),(13043807047,0),(3,0),(11,0),(5,0),(3,0),(44620187417,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_157 : safe 1580368985 1560787200 1 157 2 :=
  scan_sound 1580368985 1560787200 1 157 [(1018492849,0),(3,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1580368985 1560787200 1 := block (n:=50) (join z_1_1_2_1_11_61 z_1_1_2_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_61 : safe 1580368985 1560787200 2 61 48 :=
  scan_sound 1580368985 1560787200 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(1467405199453,0),(7,0),(3,0),(5,0),(1989244411597,0),(3,0),(909992404693,0),(1771007603677,0),(3,0),(65,0),(1617020920453,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4195437473677,0),(3,0),(2203249816933,0),(7,0),(3,0),(3072691004797,0),(65,0),(3,0),(11,0),(5,0),(3,0),(6575382658933,0),(167247541693,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_157 : safe 1580368985 1560787200 2 157 2 :=
  scan_sound 1580368985 1560787200 2 157 [(7543080268837,0),(3,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1580368985 1560787200 2 := block (n:=50) (join z_1_1_2_1_12_61 z_1_1_2_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_61 : safe 1580368985 1560787200 3 61 48 :=
  scan_sound 1580368985 1560787200 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(65,0),(5,0),(3,0),(98995291611557,0),(7,0),(3,0),(5,0),(217125141520621,0),(3,0),(63520964354993,0),(65,0),(3,0),(270033237193631,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(31732020779251,0),(3,0),(612788917217783,0),(7,0),(3,0),(115,0),(283550633302207,0),(3,0),(11,0),(5,0),(3,0),(846606287346017,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_157 : safe 1580368985 1560787200 3 157 2 :=
  scan_sound 1580368985 1560787200 3 157 [(882408682096681,0),(3,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1580368985 1560787200 3 := block (n:=50) (join z_1_1_2_1_13_61 z_1_1_2_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_61 : safe 1580368985 1560787200 4 61 48 :=
  scan_sound 1580368985 1560787200 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(10281283971921853,0),(5,0),(3,0),(1158802786409773,0),(7,0),(3,0),(5,0),(22978956896901133,0),(3,0),(9356237049015133,0),(12492363752190253,0),(3,0),(39246200152229533,0),(34040259671217853,0),(3,0),(7066252100587213,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(74896538556896653,0),(3,0),(16446532975528573,0),(7,0),(3,0),(97227960866260333,0),(205,0),(3,0),(11,0),(5,0),(3,0),(44488395549067933,0),(160755993718583533,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_157 : safe 1580368985 1560787200 4 157 2 :=
  scan_sound 1580368985 1560787200 4 157 [(44415723879417853,0),(3,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1580368985 1560787200 4 := block (n:=50) (join z_1_1_2_1_14_61 z_1_1_2_1_14_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_61 : safe 1580368985 1560787200 5 61 9 :=
  scan_sound 1580368985 1560787200 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1580368985 1560787200 5 := block (n:=9) z_1_1_2_1_15_61 (by decide)
private lemma b_1_1_2_1_16 : barrier 1580368985 1560787200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1580368985 1560787200 [] := by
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

private lemma row_1_1_2_1 : certified 26785915 26013120 [59] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 13392801047 (by decide)) (takeCase (fun _ => quick 886500608533 (by decide)) (takeCase (fun _ => quick 205 (by decide)) (takeCase (fun _ => quick 3669701638733533 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_2 : certified 1098222515 1067157280 [59] := branch (takeCase (fun _ => quick 4279130693 (by decide)) (takeCase (fun _ => quick 557794244543 (by decide)) (takeCase (fun _ => quick 4517683582733 (by decide)) (takeCase (fun _ => quick 205 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 45027123115 43754067840 [59] := branch (takeCase (fun _ => quick 338214926653 (by decide)) (takeCase (fun _ => quick 6932223873767 (by decide)) (takeCase (fun _ => quick 1206673737320773 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 1846112047715 1793917400800 [59] := branch (takeCase (fun _ => quick 15209626173173 (by decide)) (takeCase (fun _ => quick 691961934642927 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 75690593956315 73550614052160 [59] := branch (takeCase (fun _ => quick 253543999503853 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [41, 59] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_61 : safe 36348486655 35900928000 1 61 48 :=
  scan_sound 36348486655 35900928000 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(153458634937,0),(5,0),(3,0),(209913037939,0),(7,0),(3,0),(5,0),(386243566043,0),(3,0),(629006927071,0),(65,0),(3,0),(234994648753,0),(340691168519,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(295231075973,0),(3,0),(610256518441,0),(7,0),(3,0),(115,0),(461903863889,0),(3,0),(11,0),(5,0),(3,0),(603902707279,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_157 : safe 36348486655 35900928000 1 157 3 :=
  scan_sound 36348486655 35900928000 1 157 [(117531811703,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 36348486655 35900928000 1 := block (n:=51) (join z_1_1_3_1_11_61 z_1_1_3_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_61 : safe 36348486655 35900928000 2 61 48 :=
  scan_sound 36348486655 35900928000 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(57355018830251,0),(7,0),(3,0),(5,0),(15740135871419,0),(3,0),(15450522653171,0),(12012216280619,0),(3,0),(65,0),(67222376362691,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(13941552527099,0),(3,0),(83004479779811,0),(7,0),(3,0),(78965303614859,0),(65,0),(3,0),(11,0),(5,0),(3,0),(29573069311571,0),(53253455492171,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_157 : safe 36348486655 35900928000 2 157 3 :=
  scan_sound 36348486655 35900928000 2 157 [(116214202028579,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 36348486655 35900928000 2 := block (n:=51) (join z_1_1_3_1_12_61 z_1_1_3_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_61 : safe 36348486655 35900928000 3 61 48 :=
  scan_sound 36348486655 35900928000 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(65,0),(5,0),(3,0),(465019230986659,0),(7,0),(3,0),(5,0),(490860446652827,0),(3,0),(4655022015018871,0),(65,0),(3,0),(5181486002707897,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(14014371549608837,0),(3,0),(2442061322146081,0),(7,0),(3,0),(115,0),(7397520733466009,0),(3,0),(11,0),(5,0),(3,0),(2434156248113479,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_157 : safe 36348486655 35900928000 3 157 3 :=
  scan_sound 36348486655 35900928000 3 157 [(9187866903757247,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 36348486655 35900928000 3 := block (n:=51) (join z_1_1_3_1_13_61 z_1_1_3_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_61 : safe 36348486655 35900928000 4 61 19 :=
  scan_sound 36348486655 35900928000 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(201840869415800651,0),(5,0),(3,0),(441830418173002331,0),(7,0),(3,0),(5,0),(294897952853658491,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 36348486655 35900928000 4 := block (n:=19) z_1_1_3_1_14_61 (by decide)
private lemma b_1_1_3_1_15 : barrier 36348486655 35900928000 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16 : barrier 36348486655 35900928000 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 36348486655 35900928000 [] := by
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

private lemma row_1_1_3_1 : certified 616076045 598348800 [59] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 373152890689 (by decide)) (takeCase (fun _ => quick 21222227507891 (by decide)) (takeCase (fun _ => quick 205 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 25259117845 24546547200 [59] := branch (takeCase (fun _ => quick 279028985731 (by decide)) (takeCase (fun _ => quick 5441082236249 (by decide)) (takeCase (fun _ => quick 762813686288251 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 1035623831645 1006422681600 [59] := branch (takeCase (fun _ => quick 3720429266891 (by decide)) (takeCase (fun _ => quick 623785838939569 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 42460577097445 41263344192000 [59] := branch (takeCase (fun _ => quick 495083484925651 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [41, 59] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_4_1 : certified 14169749035 13762069440 [59] := branch (takeCase (fun _ => quick 87746599357 (by decide)) (takeCase (fun _ => quick 7360089085607 (by decide)) (takeCase (fun _ => quick 281161926652357 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 580959710435 564572515360 [59] := branch (takeCase (fun _ => quick 4956389256437 (by decide)) (takeCase (fun _ => quick 94744636274639 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 23819348127835 23147800798080 [59] := branch (takeCase (fun _ => quick 111593554103917 (by decide)) (takeCase (fun _ => quick 14026712350560503 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_4 : certified 976593273241235 949060160389600 [59] := branch (takeCase (fun _ => quick 10058453029321637 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [41, 59] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 325904227805 316527644160 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2 : certified 13362073340005 12985169783040 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 547845006940205 532399497477120 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [41, 59] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 7495797239515 7280135862720 [59] := branch (takeCase (fun _ => quick 9756418356973 (by decide)) (takeCase (fun _ => quick 2453867289879479 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 307327686820115 298658906939680 [59] := branch (takeCase (fun _ => quick 3067229832119333 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [41, 59] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 172403336508845 167443124889600 [59] := branch (takeCase (fun _ => quick 500309490053531 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [41, 59] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [41, 59] := branch (capEnd (by decide))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [41, 59] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 41, 59] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_61 : safe 1305522205 1290401280 1 61 48 :=
  scan_sound 1305522205 1290401280 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(23067241009,1),(7,0),(3,0),(5,0),(3407802281,0),(3,0),(16631687125,0),(65,0),(3,0),(22312677211,0),(8345769869,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(659640451,0),(7,0),(3,0),(115,0),(4743532859,0),(3,0),(11,0),(5,0),(3,0),(27652397989,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_157 : safe 1305522205 1290401280 1 157 8 :=
  scan_sound 1305522205 1290401280 1 157 [(4002429533,0),(3,0),(7,0),(205,0),(3,0),(7582969039,0),(13,0),(3,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1305522205 1290401280 1 := block (n:=56) (join z_1_2_1_1_11_61 z_1_2_1_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_61 : safe 1305522205 1290401280 2 61 48 :=
  scan_sound 1305522205 1290401280 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(44054531993,0),(7,0),(3,0),(5,0),(2062146929225,0),(3,0),(453501804209,0),(397143887129,0),(3,0),(65,0),(506740198817,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(4302717093377,0),(7,0),(3,0),(3986051875385,0),(65,0),(3,0),(11,0),(5,0),(3,0),(817032113873,0),(4031719819385,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_157 : safe 1305522205 1290401280 2 157 8 :=
  scan_sound 1305522205 1290401280 2 157 [(3863442542273,0),(3,0),(7,0),(95,0),(3,0),(651359612825,0),(13,0),(3,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1305522205 1290401280 2 := block (n:=56) (join z_1_2_1_1_12_61 z_1_2_1_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_61 : safe 1305522205 1290401280 3 61 48 :=
  scan_sound 1305522205 1290401280 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(26655641487169,0),(7,0),(3,0),(5,0),(140604569463017,0),(3,0),(181525222842973,0),(65,0),(3,0),(140580213775027,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(348126259963435,0),(7,0),(3,0),(115,0),(527927727534419,0),(3,0),(11,0),(5,0),(3,0),(121840059187789,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_157 : safe 1305522205 1290401280 3 157 8 :=
  scan_sound 1305522205 1290401280 3 157 [(294267597052277,0),(3,0),(7,0),(205,0),(3,0),(785206532961727,0),(13,0),(3,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1305522205 1290401280 3 := block (n:=56) (join z_1_2_1_1_13_61 z_1_2_1_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_61 : safe 1305522205 1290401280 4 61 48 :=
  scan_sound 1305522205 1290401280 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(14835716537526569,0),(7,0),(3,0),(5,0),(7183368595417481,0),(3,0),(1949741550384281,0),(3801236863140905,0),(3,0),(9132127381697753,0),(164288543455865,0),(3,0),(21362524518049097,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(38141981398256441,0),(7,0),(3,0),(39049297452485225,0),(205,0),(3,0),(11,0),(5,0),(3,0),(122193675606954713,0),(99380360501987561,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_157 : safe 1305522205 1290401280 4 157 8 :=
  scan_sound 1305522205 1290401280 4 157 [(138850504516297913,0),(3,0),(7,0),(127906622888826809,0),(3,0),(40688765821023017,0),(13,0),(3,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1305522205 1290401280 4 := block (n:=56) (join z_1_2_1_1_14_61 z_1_2_1_1_14_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_61 : safe 1305522205 1290401280 5 61 10 :=
  scan_sound 1305522205 1290401280 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1305522205 1290401280 5 := block (n:=10) z_1_2_1_1_15_61 (by decide)
private lemma b_1_2_1_1_16 : barrier 1305522205 1290401280 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1305522205 1290401280 [] := by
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

private lemma row_1_2_1_1 : certified 22127495 21506688 [59] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 44786749963 (by decide)) (takeCase (fun _ => quick 244924526321 (by decide)) (takeCase (fun _ => quick 41 (by decide)) (takeCase (fun _ => quick 2834694725565209 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_61 : safe 53526410405 52937176320 1 61 48 :=
  scan_sound 53526410405 52937176320 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(283845505921,0),(3,0),(861307430861,0),(65,0),(3,0),(121957033955,0),(608683961029,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(1354588529867,0),(7,0),(3,0),(115,0),(1151405423299,0),(3,0),(11,0),(5,0),(3,0),(686160787229,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_157 : safe 53526410405 52937176320 1 157 13 :=
  scan_sound 53526410405 52937176320 1 157 [(977317160725,0),(3,0),(7,0),(205,0),(3,0),(947704579127,0),(13,0),(3,0),(1340414390405,0),(5,0),(3,0),(1220603332379,0),(65,0)] (by decide)
private lemma b_1_2_1_2_11 : barrier 53526410405 52937176320 1 := block (n:=61) (join z_1_2_1_2_11_61 z_1_2_1_2_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_61 : safe 53526410405 52937176320 2 61 48 :=
  scan_sound 53526410405 52937176320 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(97332454582561,0),(3,0),(16865297128009,0),(90678559324273,0),(3,0),(65,0),(77363991300793,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(101512082246425,0),(7,0),(3,0),(83717856979345,0),(65,0),(3,0),(11,0),(5,0),(3,0),(49948663737193,0),(84093326734033,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_157 : safe 53526410405 52937176320 2 157 13 :=
  scan_sound 53526410405 52937176320 2 157 [(76939182654937,0),(3,0),(7,0),(95,0),(3,0),(209486450087665,0),(13,0),(3,0),(303622343945785,0),(5,0),(3,0),(20827690658041,0),(75196561246249,0)] (by decide)
private lemma b_1_2_1_2_12 : barrier 53526410405 52937176320 2 := block (n:=61) (join z_1_2_1_2_12_61 z_1_2_1_2_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_61 : safe 53526410405 52937176320 3 61 48 :=
  scan_sound 53526410405 52937176320 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(4413827016912577,0),(3,0),(6387312684290837,0),(65,0),(3,0),(3975097784033147,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(9519423042291251,0),(7,0),(3,0),(115,0),(22383775608063259,0),(3,0),(11,0),(5,0),(3,0),(12778447772145029,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_157 : safe 53526410405 52937176320 3 157 13 :=
  scan_sound 53526410405 52937176320 3 157 [(11148995529689197,0),(3,0),(7,0),(205,0),(3,0),(2261372030473127,0),(13,0),(3,0),(205,0),(5,0),(3,0),(28653016325172899,0),(65,0)] (by decide)
private lemma b_1_2_1_2_13 : barrier 53526410405 52937176320 3 := block (n:=61) (join z_1_2_1_2_13_61 z_1_2_1_2_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_14_61 : safe 53526410405 52937176320 4 61 15 :=
  scan_sound 53526410405 52937176320 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)
private lemma b_1_2_1_2_14 : barrier 53526410405 52937176320 4 := block (n:=15) z_1_2_1_2_14_61 (by decide)
private lemma b_1_2_1_2_15 : barrier 53526410405 52937176320 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_2_16 : barrier 53526410405 52937176320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_2_1 : certified 53526410405 52937176320 [] := by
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

private lemma row_1_2_1_2 : certified 907227295 882286272 [59] := branch (takeCase row_1_2_1_2_1 (takeCase (fun _ => quick 1980021476051 (by decide)) (takeCase (fun _ => quick 34752167511433 (by decide)) (takeCase (fun _ => quick 41 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 37196319095 36174249216 [59] := branch (takeCase (fun _ => quick 404530872569 (by decide)) (takeCase (fun _ => quick 122924502799963 (by decide)) (takeCase (fun _ => quick 885396093471329 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 1525049082895 1483144729920 [59] := branch (takeCase (fun _ => quick 13551838812241 (by decide)) (takeCase (fun _ => quick 688308294681059 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 62527012398695 60808934438784 [59] := branch (takeCase (fun _ => quick 509366126209001 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [41, 59] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_61 : safe 30027010715 29732996160 1 61 48 :=
  scan_sound 30027010715 29732996160 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(65,0),(3,0),(322869131357,0),(484104377083,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(93218094197,0),(7,0),(3,0),(115,0),(741551126653,0),(3,0),(11,0),(5,0),(3,0),(255565617443,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_157 : safe 30027010715 29732996160 1 157 24 :=
  scan_sound 30027010715 29732996160 1 157 [(391246022827,0),(3,0),(7,0),(205,0),(3,0),(499569118217,0),(13,0),(3,0),(891011565371,0),(5,0),(3,0),(347279351333,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1073424627425,0),(216589886623,0),(3,0),(631774504787,0),(19529303593,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_2_1_11 : barrier 30027010715 29732996160 1 := block (n:=72) (join z_1_2_2_1_11_61 z_1_2_2_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_61 : safe 30027010715 29732996160 2 61 48 :=
  scan_sound 30027010715 29732996160 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(40372529165071,0),(3,0),(65,0),(12378168651271,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(14392616577127,0),(7,0),(3,0),(27434991686959,0),(65,0),(3,0),(11,0),(5,0),(3,0),(24655517420119,0),(4081510764271,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_157 : safe 30027010715 29732996160 2 157 24 :=
  scan_sound 30027010715 29732996160 2 157 [(12032916776359,0),(3,0),(7,0),(95,0),(3,0),(94055829220303,0),(13,0),(3,0),(137708761354183,0),(5,0),(3,0),(166602694722439,0),(62254835644567,0),(3,0),(5,0),(11,0),(3,0),(65,0),(92375255771935,0),(3,0),(95,0),(52265207023375,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_2_1_12 : barrier 30027010715 29732996160 2 := block (n:=72) (join z_1_2_2_1_12_61 z_1_2_2_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_61 : safe 30027010715 29732996160 3 61 48 :=
  scan_sound 30027010715 29732996160 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(65,0),(3,0),(6678031013521349,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(11536571253253901,0),(7,0),(3,0),(115,0),(5434708080101413,0),(3,0),(11,0),(5,0),(3,0),(19569473047747643,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_157 : safe 30027010715 29732996160 3 157 24 :=
  scan_sound 30027010715 29732996160 3 157 [(17854121064866899,0),(3,0),(7,0),(205,0),(3,0),(7342156281952409,0),(13,0),(3,0),(205,0),(5,0),(3,0),(3597490731898013,0),(65,0),(3,0),(5,0),(11,0),(3,0),(38316528795424865,0),(4345762490680351,0),(3,0),(37719650253275339,0),(21743008423788793,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_2_1_13 : barrier 30027010715 29732996160 3 := block (n:=72) (join z_1_2_2_1_13_61 z_1_2_2_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_14_61 : safe 30027010715 29732996160 4 61 21 :=
  scan_sound 30027010715 29732996160 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_1_2_2_1_14 : barrier 30027010715 29732996160 4 := block (n:=21) z_1_2_2_1_14_61 (by decide)
private lemma b_1_2_2_1_15 : barrier 30027010715 29732996160 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_2_1_16 : barrier 30027010715 29732996160 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_2_1_1 : certified 30027010715 29732996160 [] := by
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

private lemma row_1_2_2_1 : certified 508932385 495549936 [59] := branch (takeCase row_1_2_2_1_1 (takeCase (fun _ => quick 960371255069 (by decide)) (takeCase (fun _ => quick 5404089563575 (by decide)) (takeCase (fun _ => quick 41 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 20866227785 20329346184 [59] := branch (takeCase (fun _ => quick 208792682855 (by decide)) (takeCase (fun _ => quick 36942305440549 (by decide)) (takeCase (fun _ => quick 716847613352735 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 855515339185 833514992352 [59] := branch (takeCase (fun _ => quick 900711817711 (by decide)) (takeCase (fun _ => quick 434177685708125 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 35076128906585 34174126485240 [59] := branch (takeCase (fun _ => quick 323592338738327 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_5 : certified 1438121285169985 1401139197693648 [59] := branch (takeCase (fun _ => quick 7520152356286975 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [41, 59] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_2_3_1 : certified 11705444855 11398544640 [59] := branch (takeCase (fun _ => quick 39743788409 (by decide)) (takeCase (fun _ => quick 3615944231131 (by decide)) (takeCase (fun _ => quick 265802899818209 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 479923239055 467611724160 [59] := branch (takeCase (fun _ => quick 1295240345809 (by decide)) (takeCase (fun _ => quick 133410178948451 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 19676852801255 19172352084480 [59] := branch (takeCase (fun _ => quick 143436244465769 (by decide)) (takeCase (fun _ => quick 7542949693125547 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_4 : certified 806750964851455 786066706857600 [59] := branch (takeCase (fun _ => quick 2862803350974529 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [41, 59] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 269225231665 262167422832 [59] := branch (takeCase (fun _ => quick 1351852408303 (by decide)) (takeCase (fun _ => quick 508605495468557 (by decide)) (takeCase (fun _ => quick 10598455786954951 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 11038234498265 10755106417608 [59] := branch (takeCase (fun _ => quick 33707326976087 (by decide)) (takeCase (fun _ => quick 19281013608551509 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 452567614428865 440965605203424 [59] := branch (takeCase (fun _ => quick 2659342299595903 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [41, 59] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 6192180328295 6029851621248 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 253879393460095 247367484366912 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [41, 59] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 142420147550785 138686588184816 [59] := branch (takeCase (fun _ => quick 8789860683775 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [41, 59] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [41, 59] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 41, 59] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_61 : safe 24804921895 24521011200 1 61 48 :=
  scan_sound 24804921895 24521011200 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(13137308971,0),(7,0),(3,0),(5,0),(91329995987,0),(3,0),(387403424119,0),(65,0),(3,0),(494380801177,0),(379666778591,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(237657330317,0),(3,0),(559693464529,0),(7,0),(3,0),(115,0),(685121003321,0),(3,0),(11,0),(5,0),(3,0),(194470115431,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_157 : safe 24804921895 24521011200 1 157 9 :=
  scan_sound 24804921895 24521011200 1 157 [(227667810767,0),(3,0),(7,0),(205,0),(3,0),(492957839317,0),(13,0),(3,0),(308834679583,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 24804921895 24521011200 1 := block (n:=57) (join z_1_3_1_1_11_61 z_1_3_1_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_61 : safe 24804921895 24521011200 2 61 48 :=
  scan_sound 24804921895 24521011200 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(25279050918179,0),(7,0),(3,0),(5,0),(44877779481011,0),(3,0),(5718736537259,0),(47943959273891,0),(3,0),(65,0),(52078102273019,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(60933379041011,0),(3,0),(51584350556699,0),(7,0),(3,0),(11012958599171,0),(65,0),(3,0),(11,0),(5,0),(3,0),(81709922462219,0),(79102608764099,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_157 : safe 24804921895 24521011200 2 157 9 :=
  scan_sound 24804921895 24521011200 2 157 [(116717308910171,0),(3,0),(7,0),(95,0),(3,0),(30074404052771,0),(13,0),(3,0),(58054017702011,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 24804921895 24521011200 2 := block (n:=57) (join z_1_3_1_1_12_61 z_1_3_1_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_61 : safe 24804921895 24521011200 3 61 48 :=
  scan_sound 24804921895 24521011200 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(2736329316812251,0),(7,0),(3,0),(5,0),(201637432019603,0),(3,0),(2292697945215439,0),(65,0),(3,0),(3178319190097633,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(7998889963511693,0),(3,0),(4233316897375369,0),(7,0),(3,0),(115,0),(1797938266571201,0),(3,0),(11,0),(5,0),(3,0),(9566176096819231,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_157 : safe 24804921895 24521011200 3 157 9 :=
  scan_sound 24804921895 24521011200 3 157 [(9353659936061783,0),(3,0),(7,0),(205,0),(3,0),(4393021158687013,0),(13,0),(3,0),(205,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 24804921895 24521011200 3 := block (n:=57) (join z_1_3_1_1_13_61 z_1_3_1_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_61 : safe 24804921895 24521011200 4 61 23 :=
  scan_sound 24804921895 24521011200 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(112609133509222739,0),(7,0),(3,0),(5,0),(264082021592575859,0),(3,0),(31918349555242019,0),(289329729928905299,0),(3,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 24804921895 24521011200 4 := block (n:=23) z_1_3_1_1_14_61 (by decide)
private lemma b_1_3_1_1_15 : barrier 24804921895 24521011200 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 24804921895 24521011200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 24804921895 24521011200 [] := by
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

private lemma row_1_3_1_1 : certified 420422405 408683520 [59] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 70559165353 (by decide)) (takeCase (fun _ => quick 566546533739 (by decide)) (takeCase (fun _ => quick 205 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 17237318605 16765754880 [59] := branch (takeCase (fun _ => quick 10589609659 (by decide)) (takeCase (fun _ => quick 9859977847169 (by decide)) (takeCase (fun _ => quick 679788702561139 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 706730062805 687405680640 [59] := branch (takeCase (fun _ => quick 6832543931459 (by decide)) (takeCase (fun _ => quick 180551641336729 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 28975932575005 28183642636800 [59] := branch (takeCase (fun _ => quick 280746714662539 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_5 : certified 1188013235575205 1155529357839360 [59] := branch (takeCase (fun _ => quick 11229966594336659 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [41, 59] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_3_2_1 : certified 9669715315 9416749440 [59] := branch (takeCase (fun _ => quick 52079493253 (by decide)) (takeCase (fun _ => quick 5697281927231 (by decide)) (takeCase (fun _ => quick 126520160111053 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 396458327915 386310935360 [59] := branch (takeCase (fun _ => quick 2871049231613 (by decide)) (takeCase (fun _ => quick 108387271998055 (by decide)) (takeCase (fun _ => quick 1674302826325253 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_3 : certified 16254791444515 15838972558080 [59] := branch (takeCase (fun _ => quick 139930081907893 (by decide)) (takeCase (fun _ => quick 8297912767875023 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 666446449225115 649398099089600 [59] := branch (takeCase (fun _ => quick 3163260163269293 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [41, 59] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 222403452245 216602265600 [59] := branch (takeCase (fun _ => quick 572822057411 (by decide)) (takeCase (fun _ => quick 40786737398809 (by decide)) (takeCase (fun _ => quick 8500190635596731 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 9118541542045 8885850086400 [59] := branch (takeCase (fun _ => quick 70988571484171 (by decide)) (takeCase (fun _ => quick 5706641868212849 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 373860203223845 364325010739200 [59] := branch (takeCase (fun _ => quick 2560483425862931 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [41, 59] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 5115279401635 4981869137280 [59] := branch (takeCase (fun _ => quick 47537251944757 (by decide)) (takeCase (fun _ => quick 2464753752973391 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 209726455467035 204375250560320 [59] := branch (takeCase (fun _ => quick 1917564729120557 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [41, 59] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 117651426237605 114583007185920 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [41, 59] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [41, 59] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 41, 59] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 7988025695 7765043328 [59] := branch (takeCase (fun _ => quick 1484723873 (by decide)) (takeCase (fun _ => quick 24553487000659 (by decide)) (takeCase (fun _ => quick 253397718928457 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 327509053495 318551658432 [59] := branch (takeCase (fun _ => quick 48736832953 (by decide)) (takeCase (fun _ => quick 711407667036443 (by decide)) (takeCase (fun _ => quick 7878631571059489 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3 : certified 13427871193295 13060802877696 [59] := branch (takeCase (fun _ => quick 72155702884625 (by decide)) (takeCase (fun _ => quick 37494360649074211 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 550542718925095 535493102867520 [59] := branch (takeCase (fun _ => quick 5790836273006761 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [41, 59] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 183724590985 178919540016 [59] := branch (takeCase (fun _ => quick 2098483109959 (by decide)) (takeCase (fun _ => quick 137103097835477 (by decide)) (takeCase (fun _ => quick 5467966987331743 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 7532708230385 7339961129704 [59] := branch (takeCase (fun _ => quick 56655838941263 (by decide)) (takeCase (fun _ => quick 22964712896400229 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 308841037445785 300942666306912 [59] := branch (takeCase (fun _ => quick 1453454184892183 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [41, 59] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 4225665592655 4115472963840 [59] := branch (takeCase (fun _ => quick 46284299517329 (by decide)) (takeCase (fun _ => quick 72658773584035 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 173252289298855 168832378968960 [59] := branch (takeCase (fun _ => quick 558883019157289 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [41, 59] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 97190308631065 94656201711792 [59] := branch (takeCase (fun _ => quick 21238945739287 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [41, 59] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [41, 59] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 41, 59] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 151772488205 147535879680 [59] := branch (takeCase (fun _ => quick 1736934486779 (by decide)) (takeCase (fun _ => quick 19511177388097 (by decide)) (takeCase (fun _ => quick 329967863343539 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 6222672016405 6052483825920 [59] := branch (takeCase (fun _ => quick 16677420236419 (by decide)) (takeCase (fun _ => quick 1272740454185561 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 255129552672605 248155349621760 [59] := branch (takeCase (fun _ => quick 865293964893899 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [41, 59] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 3490767228715 3399472560960 [59] := branch (takeCase (fun _ => quick 20647152200893 (by decide)) (takeCase (fun _ => quick 2319769747349927 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 143121456377315 139459314822240 [59] := branch (takeCase (fun _ => quick 597815792228213 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [41, 59] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 80287646260445 78194016230400 [59] := branch (takeCase (fun _ => quick 136316396005451 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [41, 59] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [41, 59] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 41, 59] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 2883677275895 2803181770368 [59] := branch (takeCase (fun _ => quick 9551504186489 (by decide)) (takeCase (fun _ => quick 783532415830747 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 118230768311695 114997195008192 [59] := branch (takeCase (fun _ => quick 698996831864017 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [41, 59] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 66324577345585 64589979958896 [59] := branch (takeCase (fun _ => quick 484817280457135 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [41, 59] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [41, 59] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 41, 59] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 54789868242005 53260453693440 [59] := branch (takeCase (fun _ => quick 39396884394179 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [41, 59] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_2_1 : certified 1260166969566115 1227209620519680 [59] := branch (takeCase (fun _ => quick 6768106198983733 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [41, 59] := branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [41, 59] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 41, 59] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 1041007496598095 1011948620231808 [59] := branch (takeCase (fun _ => quick 3626700858662033 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [41, 59] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [41, 59] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 41, 59] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [41, 59] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 41, 59] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [41, 59] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 41, 59] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 41, 59] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 41, 59] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_61 : safe 893252035 885427200 1 61 48 :=
  scan_sound 893252035 885427200 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1682002409,0),(3,0),(13093884253,0),(7,0),(3,0),(115,0),(23271164837,1),(3,0),(11,0),(5,0),(3,0),(11048560507,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_157 : safe 893252035 885427200 1 157 36 :=
  scan_sound 893252035 885427200 1 157 [(7613859779,0),(3,0),(7,0),(205,0),(3,0),(14114110609,0),(13,0),(3,0),(10823992531,0),(5,0),(3,0),(500863117,0),(65,0),(3,0),(5,0),(11,0),(3,0),(27760950313,0),(7768158551,0),(3,0),(25793598379,0),(28695207857,0),(3,0),(7,0),(5,0),(3,0),(11,0),(35194076333,0),(3,0),(5,0),(7,0),(3,0),(13,0),(37474041161,0),(3,0),(95,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 893252035 885427200 1 := block (n:=84) (join z_2_1_1_1_11_61 z_2_1_1_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_61 : safe 893252035 885427200 2 61 48 :=
  scan_sound 893252035 885427200 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(989390991767,0),(3,0),(489451910303,0),(7,0),(3,0),(1585476223847,0),(65,0),(3,0),(11,0),(5,0),(3,0),(3344341005263,0),(252758591783,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_157 : safe 893252035 885427200 2 157 36 :=
  scan_sound 893252035 885427200 2 157 [(1028146780127,0),(3,0),(7,0),(95,0),(3,0),(2174999111687,0),(13,0),(3,0),(379954850687,0),(5,0),(3,0),(568218531263,0),(5387949410063,0),(3,0),(5,0),(11,0),(3,0),(845,0),(3525200277527,0),(3,0),(95,0),(102479114183,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(4592732816087,0),(3,0),(8030272835807,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 893252035 885427200 2 := block (n:=84) (join z_2_1_1_1_12_61 z_2_1_1_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_61 : safe 893252035 885427200 3 61 48 :=
  scan_sound 893252035 885427200 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(42322384255721,0),(3,0),(212806813412533,0),(7,0),(3,0),(115,0),(34314977286797,0),(3,0),(11,0),(5,0),(3,0),(147359459057107,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_157 : safe 893252035 885427200 3 157 36 :=
  scan_sound 893252035 885427200 3 157 [(681695852507051,0),(3,0),(7,0),(205,0),(3,0),(63719330720161,0),(13,0),(3,0),(205,0),(5,0),(3,0),(49416936304837,0),(65,0),(3,0),(5,0),(11,0),(3,0),(414226222082473,0),(974688885763799,0),(3,0),(1274069311365091,0),(846375658214657,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1118958685989413,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1674707132606729,0),(3,0),(95,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 893252035 885427200 3 := block (n:=84) (join z_2_1_1_1_13_61 z_2_1_1_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_61 : safe 893252035 885427200 4 61 48 :=
  scan_sound 893252035 885427200 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(41340439258750103,0),(3,0),(19495796781153383,0),(7,0),(3,0),(23519583836939063,0),(205,0),(3,0),(11,0),(5,0),(3,0),(82440844527445703,0),(75184637913013943,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_157 : safe 893252035 885427200 4 157 25 :=
  scan_sound 893252035 885427200 4 157 [(83702191600082663,0),(3,0),(7,0),(72693110796906983,0),(3,0),(90379104600413303,0),(13,0),(3,0),(69905398062593063,0),(5,0),(3,0),(172599224364758183,0),(68478668419552583,0),(3,0),(5,0),(11,0),(3,0),(52330921439418263,0),(117832563361729943,0),(3,0),(97728357441072263,0),(176397405977587703,0),(3,0),(7,0),(5,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 893252035 885427200 4 := block (n:=73) (join z_2_1_1_1_14_61 z_2_1_1_1_14_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_61 : safe 893252035 885427200 5 61 12 :=
  scan_sound 893252035 885427200 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 893252035 885427200 5 := block (n:=12) z_2_1_1_1_15_61 (by decide)
private lemma b_2_1_1_1_16 : barrier 893252035 885427200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 893252035 885427200 [] := by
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

private lemma row_2_1_1_1 : certified 15139865 14757120 [59] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ => quick 768155221 (by decide)) (takeCase (fun _ => quick 241331400623 (by decide)) (takeCase (fun _ => quick 205 (by decide)) (takeCase (fun _ => quick 441312243135623 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_61 : safe 36623333435 36323596800 1 61 48 :=
  scan_sound 36623333435 36323596800 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(576968522689,0),(3,0),(337971318293,0),(7,0),(3,0),(115,0),(623951529757,0),(3,0),(11,0),(5,0),(3,0),(491388487427,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_157 : safe 36623333435 36323596800 1 157 44 :=
  scan_sound 36623333435 36323596800 1 157 [(449043819019,0),(3,0),(7,0),(205,0),(3,0),(727621191209,0),(13,0),(3,0),(1203021521051,0),(5,0),(3,0),(53508061637,0),(65,0),(3,0),(5,0),(11,0),(3,0),(692788698113,0),(495597606271,0),(3,0),(606859211699,0),(119682376777,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1237633388773,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1176116328481,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(156796926257,0),(1233507714223,0),(3,0)] (by decide)
private lemma b_2_1_1_2_11 : barrier 36623333435 36323596800 1 := block (n:=92) (join z_2_1_1_2_11_61 z_2_1_1_2_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_61 : safe 36623333435 36323596800 2 61 48 :=
  scan_sound 36623333435 36323596800 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(85496046500287,0),(3,0),(43219009009543,0),(7,0),(3,0),(61872588082447,0),(65,0),(3,0),(11,0),(5,0),(3,0),(865361687863,0),(60012745317583,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_157 : safe 36623333435 36323596800 2 157 44 :=
  scan_sound 36623333435 36323596800 2 157 [(64702589588167,0),(3,0),(7,0),(95,0),(3,0),(16060691838127,0),(13,0),(3,0),(130805874372967,0),(5,0),(3,0),(147183553746343,0),(214353136830583,0),(3,0),(5,0),(11,0),(3,0),(845,0),(252276346614847,0),(3,0),(95,0),(151800271009903,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(284651573182207,0),(3,0),(32631409298887,0),(236878598553943,0),(3,0),(12496902803407,0),(5,0),(3,0),(95,0),(175988362887583,0),(3,0)] (by decide)
private lemma b_2_1_1_2_12 : barrier 36623333435 36323596800 2 := block (n:=92) (join z_2_1_1_2_12_61 z_2_1_1_2_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_61 : safe 36623333435 36323596800 3 61 48 :=
  scan_sound 36623333435 36323596800 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(11161289084402881,0),(3,0),(12034827876768173,0),(7,0),(3,0),(115,0),(10163678584574917,0),(3,0),(11,0),(5,0),(3,0),(1304326734704027,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_157 : safe 36623333435 36323596800 3 157 44 :=
  scan_sound 36623333435 36323596800 3 157 [(7824354813938611,0),(3,0),(7,0),(205,0),(3,0),(25123515397672121,0),(13,0),(3,0),(205,0),(5,0),(3,0),(19717666747952957,0),(65,0),(3,0),(5,0),(11,0),(3,0),(16638127018790273,0),(21685913732714239,0),(3,0),(55640203729355051,0),(43364018590263577,0),(3,0),(7,0),(5,0),(3,0),(11,0),(56806117050460573,0),(3,0),(5,0),(7,0),(3,0),(13,0),(73192592592780769,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(100595994251767183,0),(3,0)] (by decide)
private lemma b_2_1_1_2_13 : barrier 36623333435 36323596800 3 := block (n:=92) (join z_2_1_1_2_13_61 z_2_1_1_2_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_61 : safe 36623333435 36323596800 4 61 19 :=
  scan_sound 36623333435 36323596800 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0)] (by decide)
private lemma b_2_1_1_2_14 : barrier 36623333435 36323596800 4 := block (n:=19) z_2_1_1_2_14_61 (by decide)
private lemma b_2_1_1_2_15 : barrier 36623333435 36323596800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16 : barrier 36623333435 36323596800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1 : certified 36623333435 36323596800 [] := by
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

private lemma row_2_1_1_2 : certified 620734465 605393280 [59] := branch (takeCase row_2_1_1_2_1 (takeCase (fun _ => quick 153566997581 (by decide)) (takeCase (fun _ => quick 18656772715543 (by decide)) (takeCase (fun _ => quick 205 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 25450113065 24821475840 [59] := branch (takeCase (fun _ => quick 129088467623 (by decide)) (takeCase (fun _ => quick 3119512883845 (by decide)) (takeCase (fun _ => quick 993622810595903 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 1043454635665 1017680860800 [59] := branch (takeCase (fun _ => quick 4067771887183 (by decide)) (takeCase (fun _ => quick 627905591321597 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 42781640062265 41724915644160 [59] := branch (takeCase (fun _ => quick 128213276484023 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [41, 59] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_61 : safe 20544796805 20401718400 1 61 48 :=
  scan_sound 20544796805 20401718400 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(194071330109,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_157 : safe 20544796805 20401718400 1 157 48 :=
  scan_sound 20544796805 20401718400 1 157 [(526619340853,0),(3,0),(7,0),(205,0),(3,0),(435712583063,0),(13,0),(3,0),(308096890277,0),(5,0),(3,0),(405682173179,0),(65,0),(3,0),(5,0),(11,0),(3,0),(237916335551,0),(110123019457,0),(3,0),(1756658573,0),(544117149559,0),(3,0),(7,0),(5,0),(3,0),(11,0),(120685580251,0),(3,0),(5,0),(7,0),(3,0),(13,0),(183868189087,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(108185650319,0),(359016266641,0),(3,0),(5,0),(13,0),(3,0),(748715623091,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_253 : safe 20544796805 20401718400 1 253 17 :=
  scan_sound 20544796805 20401718400 1 253 [(11,0),(3,0),(711421604993,0),(7,0),(3,0),(957698735927,0),(5,0),(3,0),(219440760389,0),(981462860911,0),(3,0),(5,0),(98588349373,0),(3,0),(723147431081,0),(505801304467,0),(3,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 20544796805 20401718400 1 := block (n:=113) (join z_2_1_2_1_11_61 (join z_2_1_2_1_11_157 z_2_1_2_1_11_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_61 : safe 20544796805 20401718400 2 61 48 :=
  scan_sound 20544796805 20401718400 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(37001037436681,0),(74772422991601,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_157 : safe 20544796805 20401718400 2 157 48 :=
  scan_sound 20544796805 20401718400 2 157 [(73634715335929,0),(3,0),(7,0),(95,0),(3,0),(26593158192529,0),(13,0),(3,0),(6023330403289,0),(5,0),(3,0),(118638578009881,0),(50645257492681,0),(3,0),(5,0),(11,0),(3,0),(845,0),(107131917796609,0),(3,0),(95,0),(51320806635601,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(134603622679489,0),(3,0),(208862245233529,0),(115840362294121,0),(3,0),(65723121343729,0),(5,0),(3,0),(95,0),(30757969053601,0),(3,0),(5,0),(13,0),(3,0),(24285547091881,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_253 : safe 20544796805 20401718400 2 253 17 :=
  scan_sound 20544796805 20401718400 2 253 [(11,0),(3,0),(45484612727809,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(210666390619681,0),(3,0),(5,0),(95,0),(3,0),(4016179579921,0),(79734009699049,0),(3,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 20544796805 20401718400 2 := block (n:=113) (join z_2_1_2_1_12_61 (join z_2_1_2_1_12_157 z_2_1_2_1_12_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_61 : safe 20544796805 20401718400 3 61 48 :=
  scan_sound 20544796805 20401718400 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(10603701950054309,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_157 : safe 20544796805 20401718400 3 157 48 :=
  scan_sound 20544796805 20401718400 3 157 [(1637677050647437,0),(3,0),(7,0),(205,0),(3,0),(4394967140396807,0),(13,0),(3,0),(205,0),(5,0),(3,0),(5628829881094019,0),(65,0),(3,0),(5,0),(11,0),(3,0),(9161485950123071,0),(28200588908104513,0),(3,0),(24295731095837717,0),(9771061233685159,0),(3,0),(7,0),(5,0),(3,0),(11,0),(5892669285591331,0),(3,0),(5,0),(7,0),(3,0),(13,0),(1312864874976223,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(13406174703007921,0),(3,0),(5,0),(13,0),(3,0),(48741720392038571,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_253 : safe 20544796805 20401718400 3 253 17 :=
  scan_sound 20544796805 20401718400 3 253 [(11,0),(3,0),(32004236021739137,0),(7,0),(3,0),(14678447208073703,0),(5,0),(3,0),(28192323996114749,0),(47830653869198671,0),(3,0),(5,0),(81036646078371877,0),(3,0),(65,0),(33824889092935243,0),(3,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 20544796805 20401718400 3 := block (n:=113) (join z_2_1_2_1_13_61 (join z_2_1_2_1_13_157 z_2_1_2_1_13_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_61 : safe 20544796805 20401718400 4 61 25 :=
  scan_sound 20544796805 20401718400 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 20544796805 20401718400 4 := block (n:=25) z_2_1_2_1_14_61 (by decide)
private lemma b_2_1_2_1_15 : barrier 20544796805 20401718400 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 20544796805 20401718400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 20544796805 20401718400 [] := by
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

private lemma row_2_1_2_1 : certified 348216895 340028640 [59] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 40000870739 (by decide)) (takeCase (fun _ => quick 74164509481 (by decide)) (takeCase (fun _ => quick 205 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 14276892695 13949270160 [59] := branch (takeCase (fun _ => quick 130147087961 (by decide)) (takeCase (fun _ => quick 8547292354555 (by decide)) (takeCase (fun _ => quick 272053122167681 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 585352600495 571928172480 [59] := branch (takeCase (fun _ => quick 2059859466481 (by decide)) (takeCase (fun _ => quick 198881736636419 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 23999456620295 23449063167600 [59] := branch (takeCase (fun _ => quick 171611837698121 (by decide)) (takeCase (fun _ => quick 4772050681756459 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_5 : certified 983977721432095 961411597967520 [59] := branch (takeCase (fun _ => quick 4228861604177761 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [41, 59] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_1_3_1 : certified 8008988585 7821273600 [59] := branch (takeCase (fun _ => quick 92705827367 (by decide)) (takeCase (fun _ => quick 4715572191493 (by decide)) (takeCase (fun _ => quick 228293579740607 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 328368531985 320858438400 [59] := branch (takeCase (fun _ => quick 1908580737487 (by decide)) (takeCase (fun _ => quick 81797955487613 (by decide)) (takeCase (fun _ => quick 11194338339234727 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3 : certified 13463109811385 13155382195200 [59] := branch (takeCase (fun _ => quick 70625178679607 (by decide)) (takeCase (fun _ => quick 3192692757482293 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 551987502266785 539370856224000 [59] := branch (takeCase (fun _ => quick 4255106432748127 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [41, 59] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 184206737455 179889907680 [59] := branch (takeCase (fun _ => quick 897805926769 (by decide)) (takeCase (fun _ => quick 35427917418083 (by decide)) (takeCase (fun _ => quick 3977358365073049 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 7552476235655 7379769307920 [59] := branch (takeCase (fun _ => quick 30793727418569 (by decide)) (takeCase (fun _ => quick 3320167307790091 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 309651525661855 302574824717760 [59] := branch (takeCase (fun _ => quick 2302505741492449 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [41, 59] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 4236754961465 4137468491520 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 173706953420065 169734719306880 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [41, 59] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 97445364113695 95161775919840 [59] := branch (takeCase (fun _ => quick 529240356457441 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [41, 59] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [41, 59] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 41, 59] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_61 : safe 16971788665 16867388160 1 61 48 :=
  scan_sound 16971788665 16867388160 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_157 : safe 16971788665 16867388160 1 157 48 :=
  scan_sound 16971788665 16867388160 1 157 [(0,0),(3,0),(7,0),(205,0),(3,0),(123032460619,0),(13,0),(3,0),(411029500993,0),(5,0),(3,0),(477989284063,0),(65,0),(3,0),(5,0),(11,0),(3,0),(327149187667,0),(401995755053,0),(3,0),(452192855305,0),(514032818603,0),(3,0),(7,0),(5,0),(3,0),(11,0),(309697648703,0),(3,0),(5,0),(7,0),(3,0),(13,0),(314090066099,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(261445585123,0),(464484136637,0),(3,0),(5,0),(13,0),(3,0),(824722217527,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_253 : safe 16971788665 16867388160 1 253 36 :=
  scan_sound 16971788665 16867388160 1 253 [(11,0),(3,0),(668743710445,0),(7,0),(3,0),(269295557227,0),(5,0),(3,0),(805653874273,0),(474957962051,0),(3,0),(5,0),(204632178041,0),(3,0),(28675468789,0),(793610135,0),(3,0),(7,0),(17,0),(3,0),(47396505385,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(739819860575,0),(3,0),(65,0),(202048414805,0),(3,0),(528758838385,0),(11,0),(3,0),(17,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 16971788665 16867388160 1 := block (n:=132) (join z_2_2_1_1_11_61 (join z_2_2_1_1_11_157 z_2_2_1_1_11_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_61 : safe 16971788665 16867388160 2 61 48 :=
  scan_sound 16971788665 16867388160 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_157 : safe 16971788665 16867388160 2 157 48 :=
  scan_sound 16971788665 16867388160 2 157 [(0,0),(3,0),(7,0),(95,0),(3,0),(19465419851453,0),(13,0),(3,0),(1394783660645,0),(5,0),(3,0),(61788440856101,0),(70825600919957,0),(3,0),(5,0),(11,0),(3,0),(845,0),(27877058636141,0),(3,0),(95,0),(79761087503357,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(157071086746541,0),(3,0),(172756494461573,0),(14305608742709,0),(3,0),(1407261183773,0),(5,0),(3,0),(95,0),(78192615839885,0),(3,0),(5,0),(13,0),(3,0),(80854967186933,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_253 : safe 16971788665 16867388160 2 253 36 :=
  scan_sound 16971788665 16867388160 2 253 [(11,0),(3,0),(190211819819501,0),(7,0),(3,0),(65,0),(5,0),(3,0),(65,0),(154980460266125,0),(3,0),(5,0),(95,0),(3,0),(64845677347901,0),(247588490369333,0),(3,0),(7,0),(17,0),(3,0),(261706519977653,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(207430703576357,0),(3,0),(95,0),(116511962180093,0),(3,0),(294235344167237,0),(11,0),(3,0),(17,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 16971788665 16867388160 2 := block (n:=132) (join z_2_2_1_1_12_61 (join z_2_2_1_1_12_157 z_2_2_1_1_12_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_61 : safe 16971788665 16867388160 3 61 48 :=
  scan_sound 16971788665 16867388160 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_157 : safe 16971788665 16867388160 3 157 48 :=
  scan_sound 16971788665 16867388160 3 157 [(0,0),(3,0),(7,0),(205,0),(3,0),(970652741819899,0),(13,0),(3,0),(205,0),(5,0),(3,0),(17744541136264903,0),(65,0),(3,0),(5,0),(11,0),(3,0),(1611475438763731,0),(23496895793192621,0),(3,0),(12879985512289009,0),(12641996619551003,0),(3,0),(7,0),(5,0),(3,0),(11,0),(6551156120208359,0),(3,0),(5,0),(7,0),(3,0),(13,0),(24678742202740211,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(845,0),(22023292568073053,0),(3,0),(5,0),(13,0),(3,0),(40623585577047247,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_253 : safe 16971788665 16867388160 3 253 36 :=
  scan_sound 16971788665 16867388160 3 253 [(11,0),(3,0),(44854126402466029,0),(7,0),(3,0),(52146947570661211,0),(5,0),(3,0),(34786135446821113,0),(62154572516336291,0),(3,0),(5,0),(69011021125732289,0),(3,0),(65,0),(3829104082421231,0),(3,0),(7,0),(17,0),(3,0),(8821912016842321,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(65,0),(3,0),(65,0),(58903709931200741,0),(3,0),(65,0),(11,0),(3,0),(17,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 16971788665 16867388160 3 := block (n:=132) (join z_2_2_1_1_13_61 (join z_2_2_1_1_13_157 z_2_2_1_1_13_253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_61 : safe 16971788665 16867388160 4 61 27 :=
  scan_sound 16971788665 16867388160 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 16971788665 16867388160 4 := block (n:=27) z_2_2_1_1_14_61 (by decide)
private lemma b_2_2_1_1_15 : barrier 16971788665 16867388160 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 16971788665 16867388160 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 16971788665 16867388160 [] := by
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

private lemma row_2_2_1_1 : certified 287657435 281123136 [59] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 288817850359 (by decide)) (takeCase (fun _ => quick 4650269213045 (by decide)) (takeCase (fun _ => quick 41 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 11793954835 11532741984 [59] := branch (takeCase (fun _ => quick 89325024805 (by decide)) (takeCase (fun _ => quick 32355351063263 (by decide)) (takeCase (fun _ => quick 81062963385709 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 483552148235 472849114752 [59] := branch (takeCase (fun _ => quick 1531355303837 (by decide)) (takeCase (fun _ => quick 564760071632263 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 19825638077635 19386820398240 [59] := branch (takeCase (fun _ => quick 56293664902357 (by decide)) (takeCase (fun _ => quick 7255436604899759 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_5 : certified 812851161183035 794859643021248 [59] := branch (takeCase (fun _ => quick 9332925528110669 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [41, 59] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 6616121005 6477545592 [59] := branch (takeCase (fun _ => quick 50008243195 (by decide)) (takeCase (fun _ => quick 3525510710657 (by decide)) (takeCase (fun _ => quick 3032398901011 (by decide)) (takeCase (fun _ => quick 41 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_2_2 : certified 271260961205 265733596548 [59] := branch (takeCase (fun _ => quick 300225023363 (by decide)) (takeCase (fun _ => quick 921654776614189 (by decide)) (takeCase (fun _ => quick 10873851835133339 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 11121699409405 10895231685744 [59] := branch (takeCase (fun _ => quick 72062998050667 (by decide)) (takeCase (fun _ => quick 36229528746339857 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 455989675785605 446704653342780 [59] := branch (takeCase (fun _ => quick 1421899965892979 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [41, 59] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 152170783115 148995262080 [59] := branch (takeCase (fun _ => quick 1429503658013 (by decide)) (takeCase (fun _ => quick 4358728330375 (by decide)) (takeCase (fun _ => quick 1619375597921573 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 6239002107715 6112353251520 [59] := branch (takeCase (fun _ => quick 15977878132693 (by decide)) (takeCase (fun _ => quick 3831369510497327 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 255799086416315 250610030818560 [59] := branch (takeCase (fun _ => quick 1201826238381773 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [41, 59] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 3499928011645 3426902741304 [59] := branch (takeCase (fun _ => quick 39619245477163 (by decide)) (takeCase (fun _ => quick 487988699068097 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 143497048477445 140584605315876 [59] := branch (takeCase (fun _ => quick 562094780986691 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [41, 59] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 80498344267835 78818774763456 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [41, 59] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [41, 59] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 41, 59] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 5465491265 5342077440 [59] := branch (takeCase (fun _ => quick 23571631103 (by decide)) (takeCase (fun _ => quick 1732464003853 (by decide)) (takeCase (fun _ => quick 111134216351063 (by decide)) (takeCase (fun _ => quick 205 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 224085141865 219152367360 [59] := branch (takeCase (fun _ => quick 1550633596903 (by decide)) (takeCase (fun _ => quick 137173319198021 (by decide)) (takeCase (fun _ => quick 2665845641922943 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 9187490816465 8985374254080 [59] := branch (takeCase (fun _ => quick 58448951282063 (by decide)) (takeCase (fun _ => quick 5090733062243005 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 376687123475065 368400471609600 [59] := branch (takeCase (fun _ => quick 2355573163885303 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [41, 59] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 125706299095 123090367680 [59] := branch (takeCase (fun _ => quick 861447717721 (by decide)) (takeCase (fun _ => quick 28689649412411 (by decide)) (takeCase (fun _ => quick 3142354548100801 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 5153958262895 5049635797920 [59] := branch (takeCase (fun _ => quick 21973127224241 (by decide)) (takeCase (fun _ => quick 1803177992790019 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 211312288778695 207037998437760 [59] := branch (takeCase (fun _ => quick 1258735646316361 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [41, 59] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 2891244879185 2831301043200 [59] := branch (takeCase (fun _ => quick 9526958028047 (by decide)) (takeCase (fun _ => quick 1929880288603453 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 118541040046585 116150754700800 [59] := branch (takeCase (fun _ => quick 266177359682167 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [41, 59] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 66498632221255 65120146580160 [59] := branch (takeCase (fun _ => quick 104826977245129 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [41, 59] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [41, 59] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 41, 59] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 103844334035 101500209216 [59] := branch (takeCase (fun _ => quick 74863417829 (by decide)) (takeCase (fun _ => quick 42679526333023 (by decide)) (takeCase (fun _ => quick 1336920305512493 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 4257617695435 4163925249504 [59] := branch (takeCase (fun _ => quick 31256817190237 (by decide)) (takeCase (fun _ => quick 11254067075878823 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 174562325512835 170723351901312 [59] := branch (takeCase (fun _ => quick 1000180811677205 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [41, 59] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 2388419682805 2338733987352 [59] := branch (takeCase (fun _ => quick 13727848438243 (by decide)) (takeCase (fun _ => quick 5082460188149585 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 97925206995005 95943777623988 [59] := branch (takeCase (fun _ => quick 407975344677227 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [41, 59] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 54933652704515 53795110884480 [59] := branch (takeCase (fun _ => quick 389148489959573 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [41, 59] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4_1 : certified 1263474012203845 1237291779518424 [59] := branch (takeCase (fun _ => quick 12134270432818867 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [41, 59] := branch (takeCase row_2_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [41, 59] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 41, 59] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 1973042346665 1928504712960 [59] := branch (takeCase (fun _ => quick 17166708717863 (by decide)) (takeCase (fun _ => quick 503258064912901 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 80894736213265 79114610010240 [59] := branch (takeCase (fun _ => quick 294196491329743 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [41, 59] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 45379973973295 44435962761120 [59] := branch (takeCase (fun _ => quick 120607138951921 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [41, 59] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_3_1 : certified 1043739401385785 1022107497868800 [59] := branch (takeCase (fun _ => quick 9486569513855927 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [41, 59] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [41, 59] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 41, 59] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 37487804586635 36641590284096 [59] := branch (takeCase (fun _ => quick 181124098643741 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [41, 59] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_6_2_1 : certified 862219505492605 844283309462712 [59] := branch (takeCase (fun _ => quick 4525942354101739 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [41, 59] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [41, 59] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 41, 59] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 712268287146065 696190216135680 [59] := branch (takeCase (fun _ => quick 916066878599183 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [41, 59] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [41, 59] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 41, 59] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [41, 59] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 41, 59] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [41, 59] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 41, 59] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 41, 59] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 41, 59] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_61 : safe 11612276455 11515392000 1 61 48 :=
  scan_sound 11612276455 11515392000 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(254810850893,0),(3,0),(252937499281,0),(7,0),(3,0),(115,0),(287423917049,0),(3,0),(11,0),(5,0),(3,0),(227945776039,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_157 : safe 11612276455 11515392000 1 157 42 :=
  scan_sound 11612276455 11515392000 1 157 [(316345918223,0),(3,0),(7,0),(205,0),(3,0),(291748784533,0),(13,0),(3,0),(172680077407,0),(5,0),(3,0),(140335751809,0),(65,0),(3,0),(5,0),(11,0),(3,0),(280555751821,0),(195692259827,0),(3,0),(384242138263,0),(170672967989,0),(3,0),(7,0),(5,0),(3,0),(11,0),(69585536801,0),(3,0),(5,0),(7,0),(3,0),(13,0),(331841414957,0),(3,0),(95,0),(115,0),(3,0),(65,0),(5,0),(3,0),(527175453949,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 11612276455 11515392000 1 := block (n:=90) (join z_3_1_1_1_11_61 z_3_1_1_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_61 : safe 11612276455 11515392000 2 61 48 :=
  scan_sound 11612276455 11515392000 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(25016702014259,0),(3,0),(11775970831451,0),(7,0),(3,0),(31985018110019,0),(65,0),(3,0),(11,0),(5,0),(3,0),(11081547278411,0),(48805399524611,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_157 : safe 11612276455 11515392000 2 157 42 :=
  scan_sound 11612276455 11515392000 2 157 [(16482051830939,0),(3,0),(7,0),(95,0),(3,0),(53715851513699,0),(13,0),(3,0),(35639618755259,0),(5,0),(3,0),(63211215294971,0),(67738937562251,0),(3,0),(5,0),(11,0),(3,0),(845,0),(79626668041139,0),(3,0),(95,0),(60496593394211,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0),(3,0),(13,0),(71845956799859,0),(3,0),(64613780584859,0),(82946482376171,0),(3,0),(28127712183299,0),(5,0),(3,0),(95,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 11612276455 11515392000 2 := block (n:=90) (join z_3_1_1_1_12_61 z_3_1_1_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_61 : safe 11612276455 11515392000 3 61 48 :=
  scan_sound 11612276455 11515392000 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(982846619063117,0),(3,0),(4511492070075721,0),(7,0),(3,0),(115,0),(5855507712803969,0),(3,0),(11,0),(5,0),(3,0),(1281561030950239,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_157 : safe 11612276455 11515392000 3 157 42 :=
  scan_sound 11612276455 11515392000 3 157 [(8294274871883927,0),(3,0),(7,0),(205,0),(3,0),(8323201736775397,0),(13,0),(3,0),(205,0),(5,0),(3,0),(2104890544573849,0),(65,0),(3,0),(5,0),(11,0),(3,0),(10508287507254541,0),(15384134432689523,0),(3,0),(10038249187775407,0),(18159604998043589,0),(3,0),(7,0),(5,0),(3,0),(11,0),(14715300824642681,0),(3,0),(5,0),(7,0),(3,0),(13,0),(4516076346020333,0),(3,0),(95,0),(1495,0),(3,0),(65,0),(5,0),(3,0),(10985,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 11612276455 11515392000 3 := block (n:=90) (join z_3_1_1_1_13_61 z_3_1_1_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_61 : safe 11612276455 11515392000 4 61 32 :=
  scan_sound 11612276455 11515392000 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 11612276455 11515392000 4 := block (n:=32) z_3_1_1_1_14_61 (by decide)
private lemma b_3_1_1_1_15 : barrier 11612276455 11515392000 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 11612276455 11515392000 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 11612276455 11515392000 [] := by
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

private lemma row_3_1_1_1 : certified 196818245 191923200 [59] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 92738612329 (by decide)) (takeCase (fun _ => quick 1886800905131 (by decide)) (takeCase (fun _ => quick 205 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 8069548045 7873420800 [59] := branch (takeCase (fun _ => quick 64221010171 (by decide)) (takeCase (fun _ => quick 3529315144769 (by decide)) (takeCase (fun _ => quick 296243897376691 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 330851469845 322814822400 [59] := branch (takeCase (fun _ => quick 3089044915331 (by decide)) (takeCase (fun _ => quick 168023304519769 (by decide)) (takeCase (fun _ => quick 8916758712163451 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_4 : certified 13564910263645 13235412288000 [59] := branch (takeCase (fun _ => quick 154825863462091 (by decide)) (takeCase (fun _ => quick 6816842534300849 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 556161320809445 542651908377600 [59] := branch (takeCase (fun _ => quick 2932395617156051 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [41, 59] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 4526819635 4422230400 [59] := branch (takeCase (fun _ => quick 4762252357 (by decide)) (takeCase (fun _ => quick 1161568287743 (by decide)) (takeCase (fun _ => quick 105945762125197 (by decide)) (takeCase (fun _ => quick 205 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 185599605035 181416737600 [59] := branch (takeCase (fun _ => quick 1345552786877 (by decide)) (takeCase (fun _ => quick 5790013319143 (by decide)) (takeCase (fun _ => quick 690513661701317 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 7609583806435 7438191532800 [59] := branch (takeCase (fun _ => quick 54535621588597 (by decide)) (takeCase (fun _ => quick 916805245238543 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 311992936063835 304965958136000 [59] := branch (takeCase (fun _ => quick 148868378199917 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [41, 59] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 104116851605 101719296000 [59] := branch (takeCase (fun _ => quick 1092404435459 (by decide)) (takeCase (fun _ => quick 36830900957401 (by decide)) (takeCase (fun _ => quick 1080807662431739 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 4268790915805 4172913024000 [59] := branch (takeCase (fun _ => quick 583796391499 (by decide)) (takeCase (fun _ => quick 480814348026161 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 175020427548005 171091855872000 [59] := branch (takeCase (fun _ => quick 380485519001939 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [41, 59] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 2394687586915 2339551804800 [59] := branch (takeCase (fun _ => quick 8124863257333 (by decide)) (takeCase (fun _ => quick 998721865308047 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 98182191063515 95977327611200 [59] := branch (takeCase (fun _ => quick 653984696485613 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [41, 59] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 55077814499045 53809699507200 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [41, 59] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6_1 : certified 1266789733478035 1237623096662400 [59] := branch (takeCase (fun _ => quick 12497423265229477 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [41, 59] := branch (takeCase row_3_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [41, 59] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 41, 59] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 3739546655 3656136960 [59] := branch (takeCase (fun _ => quick 28319848289 (by decide)) (takeCase (fun _ => quick 1496781934099 (by decide)) (takeCase (fun _ => quick 89599125920009 (by decide)) (takeCase (fun _ => quick 205 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 153321412855 149988666240 [59] := branch (takeCase (fun _ => quick 173943211129 (by decide)) (takeCase (fun _ => quick 101741531591003 (by decide)) (takeCase (fun _ => quick 3524455359357409 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 6286177927055 6149622366720 [59] := branch (takeCase (fun _ => quick 45995489990609 (by decide)) (takeCase (fun _ => quick 3584300037817699 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 257733295009255 252134604086400 [59] := branch (takeCase (fun _ => quick 1435483454819689 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [41, 59] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 86009573065 84243489120 [59] := branch (takeCase (fun _ => quick 186263620423 (by decide)) (takeCase (fun _ => quick 55420237580549 (by decide)) (takeCase (fun _ => quick 1006297412793823 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 3526392495665 3455988851280 [59] := branch (takeCase (fun _ => quick 8732990375663 (by decide)) (takeCase (fun _ => quick 574404496487869 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 144582092322265 141697548699840 [59] := branch (takeCase (fun _ => quick 479932411760983 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [41, 59] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 1978220180495 1937752588800 [59] := branch (takeCase (fun _ => quick 3735450567761 (by decide)) (takeCase (fun _ => quick 725347685077219 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 81107027400295 79493993107200 [59] := branch (takeCase (fun _ => quick 923123012434921 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [41, 59] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 45499064151385 44568461881440 [59] := branch (takeCase (fun _ => quick 356679797100247 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [41, 59] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_5_1 : certified 1046478475481855 1025074775612160 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [41, 59] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [41, 59] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 41, 59] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 71051386445 69476198400 [59] := branch (takeCase (fun _ => quick 497919067451 (by decide)) (takeCase (fun _ => quick 23389417436929 (by decide)) (takeCase (fun _ => quick 2610171379459571 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 2913106844245 2850178329600 [59] := branch (takeCase (fun _ => quick 8494050428611 (by decide)) (takeCase (fun _ => quick 842936868208409 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 119437380614045 116858965708800 [59] := branch (takeCase (fun _ => quick 998348717026571 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [41, 59] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1634181888235 1600847404800 [59] := branch (takeCase (fun _ => quick 10946025677437 (by decide)) (takeCase (fun _ => quick 75088904599463 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 67001457417635 65672859011200 [59] := branch (takeCase (fun _ => quick 99753785685557 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [41, 59] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 37586183429405 36822385152000 [59] := branch (takeCase (fun _ => quick 163970022868619 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [41, 59] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_4_1 : certified 864482218876315 846917753337600 [59] := branch (takeCase (fun _ => quick 8382202412699053 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [41, 59] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [41, 59] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 41, 59] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1349976342455 1320057365760 [59] := branch (takeCase (fun _ => quick 6811008565049 (by decide)) (takeCase (fun _ => quick 206934869257243 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 55349030040655 54153781933440 [59] := branch (takeCase (fun _ => quick 453557532517009 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [41, 59] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_2_1 : certified 31049455876465 30416321802720 [59] := branch (takeCase (fun _ => quick 142288388324143 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2_2 : certified 1273027690935065 1247793392049680 [59] := branch (takeCase (fun _ => quick 11499144406478423 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [41, 59] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 714137485158695 699630403852800 [59] := branch (takeCase (fun _ => quick 2653073651410601 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [41, 59] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [41, 59] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 41, 59] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 25649550506645 25081099545600 [59] := branch (takeCase (fun _ => quick 198528970258691 (by decide)) (takeCase (fun _ => quick 218977333216729 (by decide)) (capEnd (by decide))))

private lemma row_3_5_1_2 : certified 1051631570772445 1028922250406400 [59] := branch (takeCase (fun _ => quick 11165319733663051 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [41, 59] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 589939661652835 577910335363200 [59] := branch (takeCase (fun _ => quick 5120814071305717 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [41, 59] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [41, 59] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 41, 59] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 487341459626255 476540900962560 [59] := branch (takeCase (fun _ => quick 1997846015706449 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [41, 59] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [41, 59] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 41, 59] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [41, 59] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 41, 59] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [41, 59] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 41, 59] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9_1 : certified 81528660282353245 77823667699008000 [41, 59] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 41, 59] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 41, 59] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 41, 59] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 2558637185 2495082240 [59] := branch (takeCase (fun _ => quick 4254189887 (by decide)) (takeCase (fun _ => quick 1164971026381 (by decide)) (takeCase (fun _ => quick 10986511338647 (by decide)) (takeCase (fun _ => quick 205 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 104904124585 102357778560 [59] := branch (takeCase (fun _ => quick 516994386727 (by decide)) (takeCase (fun _ => quick 26775842173445 (by decide)) (takeCase (fun _ => quick 1618089790056127 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 4301069107985 4196728327680 [59] := branch (takeCase (fun _ => quick 9713350269647 (by decide)) (takeCase (fun _ => quick 370244940568189 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 176343833427385 172065920841600 [59] := branch (takeCase (fun _ => quick 464997114327607 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [41, 59] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 58848655255 57490853280 [59] := branch (takeCase (fun _ => quick 193825042969 (by decide)) (takeCase (fun _ => quick 32577212870171 (by decide)) (takeCase (fun _ => quick 1619066813589889 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 2412794865455 2358493814320 [59] := branch (takeCase (fun _ => quick 16822504715249 (by decide)) (takeCase (fun _ => quick 807481633873155 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 98924589483655 96699615216960 [59] := branch (takeCase (fun _ => quick 538515877765129 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [41, 59] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1353519070865 1322393587200 [59] := branch (takeCase (fun _ => quick 9176552625743 (by decide)) (takeCase (fun _ => quick 605995588023037 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 55494281905465 54249622636800 [59] := branch (takeCase (fun _ => quick 43379004202423 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [41, 59] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 31130938629895 30415156467360 [59] := branch (takeCase (fun _ => quick 307229983303561 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4_2 : certified 1276368483825695 1247745585553840 [59] := branch (takeCase (fun _ => quick 3294873740420321 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [41, 59] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 716011588487585 699548702711040 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [41, 59] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [41, 59] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 41, 59] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 48614106515 47531316672 [59] := branch (takeCase (fun _ => quick 321459177125 (by decide)) (takeCase (fun _ => quick 114708182976607 (by decide)) (takeCase (fun _ => quick 868634262766061 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 1993178367115 1949915681568 [59] := branch (takeCase (fun _ => quick 314889461149 (by decide)) (takeCase (fun _ => quick 2747436532438823 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 81720313051715 79947674642304 [59] := branch (takeCase (fun _ => quick 385638361179605 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [41, 59] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 1118124449845 1095200754984 [59] := branch (takeCase (fun _ => quick 12221258554723 (by decide)) (takeCase (fun _ => quick 1891748782905497 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 45843102443645 44929307162796 [59] := branch (takeCase (fun _ => quick 342817345560059 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [41, 59] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_3_1 : certified 25716862346435 25191597836160 [59] := branch (takeCase (fun _ => quick 73520862264917 (by decide)) (takeCase (fun _ => quick 1493357265432367 (by decide)) (capEnd (by decide))))

private lemma row_4_2_3_2 : certified 1054391356203835 1033455311231040 [59] := branch (takeCase (fun _ => quick 1328258092459597 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [41, 59] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 591487833968005 579408730703208 [59] := branch (takeCase (fun _ => quick 2825569978080019 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [41, 59] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [41, 59] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 41, 59] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 923668023785 903219770880 [59] := branch (takeCase (fun _ => quick 4118597730407 (by decide)) (takeCase (fun _ => quick 162906553502149 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 37870388975185 37053515838720 [59] := branch (takeCase (fun _ => quick 303563413975567 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [41, 59] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_3_2_1 : certified 21244364547055 20811688887360 [59] := branch (takeCase (fun _ => quick 245383602048049 (by decide)) (takeCase (fun _ => quick 14167677375566723 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2 : certified 871018946429255 853774760783840 [59] := branch (takeCase (fun _ => quick 4139026846823369 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [41, 59] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 488620384582265 478706478566400 [59] := branch (takeCase (fun _ => quick 4802446088905463 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [41, 59] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [41, 59] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 41, 59] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 17549692451915 17161300400832 [59] := branch (takeCase (fun _ => quick 46694871364061 (by decide)) (takeCase (fun _ => quick 36694851259958023 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 719537390528515 704021918824608 [59] := branch (takeCase (fun _ => quick 1504875423622549 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [41, 59] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 403642926394045 395424963402504 [59] := branch (takeCase (fun _ => quick 477323618551915 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [41, 59] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [41, 59] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 41, 59] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 333444156586385 326064832369920 [59] := branch (takeCase (fun _ => quick 2695080752290127 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [41, 59] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [41, 59] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 41, 59] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [41, 59] := branch (capEnd (by decide))

private lemma row_4_6_3 : certified 81742615069506235 78177926859161280 [41, 59] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 41, 59] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (takeCase row_4_6_3 (capEnd (by decide)))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [41, 59] := branch (capEnd (by decide))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [41, 59] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 41, 59] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [41, 59] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 41, 59] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 41, 59] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 41, 59] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 33262283405 32436149760 [59] := branch (takeCase (fun _ => quick 254843461499 (by decide)) (takeCase (fun _ => quick 10479986269633 (by decide)) (takeCase (fun _ => quick 953648034902579 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 1363753619605 1330654429440 [59] := branch (takeCase (fun _ => quick 13040123036419 (by decide)) (takeCase (fun _ => quick 698945404586969 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 55913898403805 54557603896320 [59] := branch (takeCase (fun _ => quick 492508256885579 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [41, 59] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_2_1 : certified 765032518315 747382950720 [59] := branch (takeCase (fun _ => quick 3227194912573 (by decide)) (takeCase (fun _ => quick 84101077904231 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 31366333250915 30660495811680 [59] := branch (takeCase (fun _ => quick 45057103446773 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_3 : certified 1286019663287515 1257098123111040 [59] := branch (takeCase (fun _ => quick 11302977060338413 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [41, 59] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 17595747921245 17191159372800 [59] := branch (takeCase (fun _ => quick 188327097259211 (by decide)) (takeCase (fun _ => quick 11740732853281969 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 721425664771045 705246847603200 [59] := branch (takeCase (fun _ => quick 2396500577545171 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [41, 59] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 404702202188635 395398017080640 [59] := branch (takeCase (fun _ => quick 513726682683757 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [41, 59] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [41, 59] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 41, 59] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 631983384695 617908652928 [59] := branch (takeCase (fun _ => quick 3106797201401 (by decide)) (takeCase (fun _ => quick 2040764058556507 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 25911318772495 25348966880832 [59] := branch (takeCase (fun _ => quick 246507219493201 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_3 : certified 1062364069672295 1039322354224896 [59] := branch (takeCase (fun _ => quick 1428339052623593 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [41, 59] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 14535617847985 14237645211216 [59] := branch (takeCase (fun _ => quick 712688401711 (by decide)) (takeCase (fun _ => quick 34791749339245229 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 595960331767385 584082445212504 [59] := branch (takeCase (fun _ => quick 4165744015662167 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [41, 59] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 334319210503655 327491586051840 [59] := branch (takeCase (fun _ => quick 2005534116310889 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [41, 59] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [41, 59] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 41, 59] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 12007684309205 11741886213120 [59] := branch (takeCase (fun _ => quick 20403673092419 (by decide)) (takeCase (fun _ => quick 4425405004145305 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 492315056677405 481696903457280 [59] := branch (takeCase (fun _ => quick 945412647003019 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [41, 59] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 276176739111715 270552628160640 [59] := branch (takeCase (fun _ => quick 1530905941470133 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [41, 59] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [41, 59] := branch (capEnd (by decide))

private lemma row_5_3_5 : certified 81957131335908205 78382961415682560 [41, 59] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 41, 59] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (takeCase row_5_3_5 (capEnd (by decide)))))))

private lemma row_5_4_1_1 : certified 228146001874895 223097459856768 [59] := branch (takeCase (fun _ => quick 263855856961553 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [41, 59] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [41, 59] := branch (capEnd (by decide))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [41, 59] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 41, 59] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [41, 59] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [41, 59] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 41, 59] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [41, 59] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 41, 59] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [41, 59] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 41, 59] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 41, 59] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 41, 59] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 432409684265 421670027520 [59] := branch (takeCase (fun _ => quick 4893040356263 (by decide)) (takeCase (fun _ => quick 188522265321349 (by decide)) (takeCase (fun _ => quick 10912573633913663 (by decide)) (capEnd (by decide)))))

private lemma row_6_1_1_2 : certified 17728797054865 17298510890880 [59] := branch (takeCase (fun _ => quick 174567318223183 (by decide)) (takeCase (fun _ => quick 1998737812753277 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 726880679249465 709248986288640 [59] := branch (takeCase (fun _ => quick 2773765910950583 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [41, 59] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 9945422738095 9715980217440 [59] := branch (takeCase (fun _ => quick 7197796558321 (by decide)) (takeCase (fun _ => quick 5582561938705091 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 407762332261895 398586521777360 [59] := branch (takeCase (fun _ => quick 3779793421366601 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [41, 59] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 228744722976185 223485114585600 [59] := branch (takeCase (fun _ => quick 312220433685047 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [41, 59] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [41, 59] := branch (capEnd (by decide))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [41, 59] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 41, 59] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 8215784001035 8032814024256 [59] := branch (takeCase (fun _ => quick 55451915726237 (by decide)) (takeCase (fun _ => quick 11420606118885127 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 336847144042435 329536632471264 [59] := branch (takeCase (fun _ => quick 341865431460565 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [41, 59] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 188963032023805 185089423142232 [59] := branch (takeCase (fun _ => quick 345551812806859 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [41, 59] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [41, 59] := branch (capEnd (by decide))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [41, 59] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 41, 59] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 156099896019665 152644549962240 [59] := branch (takeCase (fun _ => quick 1021917433121423 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [41, 59] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [41, 59] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 41, 59] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [41, 59] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 41, 59] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [41, 59] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 41, 59] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [41, 59] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 41, 59] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 41, 59] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 41, 59] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 5621325895445 5481710438400 [59] := branch (takeCase (fun _ => quick 23404521765251 (by decide)) (takeCase (fun _ => quick 1818875150954329 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 230474361713245 224880644889600 [59] := branch (takeCase (fun _ => quick 1810490288484811 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [41, 59] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 129290495595235 126307744684800 [59] := branch (takeCase (fun _ => quick 1492042827147637 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [41, 59] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [41, 59] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 41, 59] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 106805192013455 104426583851520 [59] := branch (takeCase (fun _ => quick 347445107781329 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [41, 59] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [41, 59] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 41, 59] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [41, 59] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 41, 59] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [41, 59] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 41, 59] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [41, 59] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 41, 59] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 41, 59] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 41, 59] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 73077236640785 71262235779840 [59] := branch (takeCase (fun _ => quick 832567092350927 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [41, 59] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [41, 59] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 41, 59] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1_1 : certified 1388467496174915 1357545591605952 [59] := branch (takeCase (fun _ => quick 2715027969197525 (by decide)) (capEnd (by decide)))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [41, 59] := branch (takeCase row_8_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [41, 59] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 41, 59] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [41, 59] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 41, 59] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [41, 59] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 41, 59] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 41, 59] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 41, 59] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 950004076330205 926409065218560 [59] := branch (takeCase (fun _ => quick 2554171534598219 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [41, 59] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [41, 59] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 41, 59] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [41, 59] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 41, 59] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [41, 59] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 41, 59] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 41, 59] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 41, 59] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [41, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [41, 59] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 41, 59] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [41, 59] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 41, 59] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 41, 59] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 41, 59] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [41, 59] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 41, 59] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2_1 : certified 74401538758446055 71012563453319040 [41, 59] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 41, 59] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 41, 59] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 41, 59] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [41, 59] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 41, 59] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 41, 59] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 41, 59] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 41, 59] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 41, 59] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 41, 59] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 41, 59] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 41, 57, 59, 65, 69, 95, 115, 123, 177, 195, 205, 247, 285, 295, 299, 345, 437, 533, 615, 741, 767, 779, 885, 897, 943, 1121, 1235, 1311, 1357, 1495, 1599, 2185, 2301, 2337, 2419, 2665, 2829, 3363, 3705, 3835, 3895, 4071, 4485, 4715, 5605, 5681, 6555, 6785, 7257, 7995, 10127, 11505, 11685, 12095, 12259, 14145, 14573, 16815, 17043, 17641, 17917, 20355, 25783, 28405, 30381, 31447, 36285, 36777, 43719, 45961, 50635, 52923, 53751, 55637, 61295, 72865, 77349, 85215, 88205, 89585, 94341, 128915, 137883, 151905, 157235, 166911, 183885, 218595, 229805, 232921, 264615, 268755, 278185, 335179, 386745, 471705, 597493, 689415, 698763, 723281, 834555, 1005537, 1057103, 1164605, 1675895, 1792479, 2169843, 2987465, 3171309, 3493815, 3616405, 5027685, 5285515, 8962395, 10849215, 13742339, 15856545, 41227017, 68711695]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 206135085 39 31 200290515 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 61 ≤ p) (hq : p+2 ≤ q)
    (d e f g h a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*41^g*59^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*41^g*59^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 41 g*geomSum 59 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 206135085 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 41)) (Nat.le_self_pow hh.ne' 59))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 61^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 61^8 ≤ m := by
      rw [show 61^8=61^7*61 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 206135085*61^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 61 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 61) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=41) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=59) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*41^g*59^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*41^g) (59^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (41^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 41),
      sigSum (by norm_num : Nat.Prime 59)]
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
  have lim : 3*N*61^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 206135085 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*41^(g-1)*59^(h-1)*m
  have en : 3*N*m = 206135085*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 41) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 59) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (41227017*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 206135085*M = 41227017*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (41227017*M) := (show Odd 41227017 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 41 by decide).pow).mul (show Odd 59 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (41, 1, false), (59, 1, false)] 61 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*41^e5*59^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := caseK
