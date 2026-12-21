import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private lemma z_1_1_1_1_11_61 : safe 78767065 77414400 1 61 28 :=
  scan_sound 78767065 77414400 1 61 [(247964177,72),(3,0),(5,0),(611674991,60),(3,0),(1024691467,54),(1007646629,51),(3,0),(7,0),(416065763,43),(3,0),(292297759,39),(5,0),(3,0),(858158293,34),(7,0),(3,0),(5,0),(1123855661,29),(3,0),(108677257,26),(65,0),(3,0),(1383176551,24),(1043025953,23),(3,0),(95,0),(5,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 78767065 77414400 1 := block (n:=28) z_1_1_1_1_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_61 : safe 78767065 77414400 2 61 28 :=
  scan_sound 78767065 77414400 2 61 [(65,0),(3,0),(5,0),(15864060773,0),(3,0),(50190521117,0),(54852891773,0),(3,0),(7,0),(65774581037,0),(3,0),(95,0),(5,0),(3,0),(13343533277,0),(7,0),(3,0),(5,0),(29009104973,0),(3,0),(150455425877,0),(17755689053,0),(3,0),(65,0),(140921390597,0),(3,0),(65,0),(5,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 78767065 77414400 2 := block (n:=28) z_1_1_1_1_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_61 : safe 78767065 77414400 3 61 28 :=
  scan_sound 78767065 77414400 3 61 [(2733568939337,0),(3,0),(5,0),(2502559969079,0),(3,0),(387715450747,0),(65,0),(3,0),(7,0),(3068524591043,0),(3,0),(65,0),(5,0),(3,0),(10541396868133,0),(7,0),(3,0),(5,0),(556980586349,0),(3,0),(10492256544817,0),(65,0),(3,0),(4767764260639,0),(65,0),(3,0),(95,0),(5,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 78767065 77414400 3 := block (n:=28) z_1_1_1_1_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_61 : safe 78767065 77414400 4 61 28 :=
  scan_sound 78767065 77414400 4 61 [(50186604531197,0),(3,0),(5,0),(139787146956797,0),(3,0),(315585781820717,0),(148224313245677,0),(3,0),(7,0),(213541126103117,0),(3,0),(87798643995197,0),(5,0),(3,0),(926819448029357,0),(7,0),(3,0),(5,0),(1097119361716877,0),(3,0),(1619239182925277,0),(737377363394477,0),(3,0),(162654461776157,0),(1967107900546877,0),(3,0),(79862172084557,0),(5,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 78767065 77414400 4 := block (n:=28) z_1_1_1_1_14_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_61 : safe 78767065 77414400 5 61 28 :=
  scan_sound 78767065 77414400 5 61 [(65,0),(3,0),(5,0),(3532595977013951,0),(3,0),(16679520496284907,0),(28682443641965189,0),(3,0),(7,0),(31140587335529123,0),(3,0),(95,0),(5,0),(3,0),(77502600614189173,0),(7,0),(3,0),(5,0),(124369129560093101,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(183233437624006673,0),(3,0),(1235,0),(5,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 78767065 77414400 5 := block (n:=28) z_1_1_1_1_15_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_61 : safe 78767065 77414400 6 61 2 :=
  scan_sound 78767065 77414400 6 61 [(724264700451260117,0),(3,0)] (by decide)
private lemma b_1_1_1_1_16 : barrier 78767065 77414400 6 := block (n:=2) z_1_1_1_1_16_61 (by decide)
private lemma row_1_1_1_1_1 : certified 78767065 77414400 [] := by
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
private lemma z_1_1_1_1_21_61 : safe 4647256835 4568739840 1 61 29 :=
  scan_sound 4647256835 4568739840 1 61 [(8820723235,0),(3,0),(5,0),(34843173469,0),(3,0),(39675373937,0),(8246938015,0),(3,0),(7,0),(5492365177,0),(3,0),(40808798573,0),(5,0),(3,0),(30542323247,0),(7,0),(3,0),(5,0),(66570344887,0),(3,0),(36032918027,0),(65,0),(3,0),(96113083589,0),(86888662867,0),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 4647256835 4568739840 1 := block (n:=29) z_1_1_1_1_21_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_61 : safe 4647256835 4568739840 2 61 29 :=
  scan_sound 4647256835 4568739840 2 61 [(65,0),(3,0),(5,0),(1519782881503,0),(3,0),(2775637126279,0),(361469000359,0),(3,0),(7,0),(2498638160311,0),(3,0),(95,0),(5,0),(3,0),(2387833143751,0),(7,0),(3,0),(5,0),(7278406254871,0),(3,0),(2451499256239,0),(5882995613767,0),(3,0),(65,0),(4430789803711,0),(3,0),(65,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 4647256835 4568739840 2 := block (n:=29) z_1_1_1_1_22_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_61 : safe 4647256835 4568739840 3 61 29 :=
  scan_sound 4647256835 4568739840 3 61 [(40253470526539,0),(3,0),(5,0),(251827661289781,0),(3,0),(251057822147009,0),(65,0),(3,0),(7,0),(64787200292377,0),(3,0),(65,0),(5,0),(3,0),(623694150029087,0),(7,0),(3,0),(5,0),(324450825454711,0),(3,0),(264416305921667,0),(65,0),(3,0),(915833688935021,0),(65,0),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 4647256835 4568739840 3 := block (n:=29) z_1_1_1_1_23_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_61 : safe 4647256835 4568739840 4 61 29 :=
  scan_sound 4647256835 4568739840 4 61 [(10988980915711783,0),(3,0),(5,0),(5515882849576231,0),(3,0),(1298933650459063,0),(8106128047539703,0),(3,0),(7,0),(7386253138370839,0),(3,0),(21845326865954791,0),(5,0),(3,0),(43617652907977783,0),(7,0),(3,0),(5,0),(30638086071800791,0),(3,0),(31879112983486663,0),(46782141323073847,0),(3,0),(109074097771923079,0),(106544678312754919,0),(3,0),(13466544404372503,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 4647256835 4568739840 4 := block (n:=29) z_1_1_1_1_24_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_25_61 : safe 4647256835 4568739840 5 61 2 :=
  scan_sound 4647256835 4568739840 5 61 [(65,0),(3,0)] (by decide)
private lemma b_1_1_1_1_25 : barrier 4647256835 4568739840 5 := block (n:=2) z_1_1_1_1_25_61 (by decide)
private lemma b_1_1_1_1_26 : barrier 4647256835 4568739840 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 4647256835 4568739840 [] := by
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

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_31_61 : safe 274188153265 269556940800 1 61 29 :=
  scan_sound 274188153265 269556940800 1 61 [(1520104559417,0),(3,0),(5,0),(1062116759111,0),(3,0),(2517872586307,0),(1917161015789,0),(3,0),(7,0),(2093657333723,0),(3,0),(3221678021239,0),(5,0),(3,0),(4232938999453,0),(7,0),(3,0),(5,0),(3682635550901,0),(3,0),(14933756017,0),(65,0),(3,0),(2378135912191,0),(2595649133513,0),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_31 : barrier 274188153265 269556940800 1 := block (n:=29) z_1_1_1_1_31_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_32_61 : safe 274188153265 269556940800 2 61 29 :=
  scan_sound 274188153265 269556940800 2 61 [(65,0),(3,0),(5,0),(199108999668653,0),(3,0),(146280354135077,0),(13250799846533,0),(3,0),(7,0),(183639136147637,0),(3,0),(95,0),(5,0),(3,0),(13727727294437,0),(7,0),(3,0),(5,0),(41934894940373,0),(3,0),(91253979625757,0),(233927336700773,0),(3,0),(65,0),(203648610174797,0),(3,0),(65,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_32 : barrier 274188153265 269556940800 2 := block (n:=29) z_1_1_1_1_32_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_33_61 : safe 274188153265 269556940800 3 61 29 :=
  scan_sound 274188153265 269556940800 3 61 [(5228969828086577,0),(3,0),(5,0),(8618047813223759,0),(3,0),(1396109314187827,0),(65,0),(3,0),(7,0),(21084720921539003,0),(3,0),(65,0),(5,0),(3,0),(26549504259408493,0),(7,0),(3,0),(5,0),(42100357217117429,0),(3,0),(52230643341844057,0),(65,0),(3,0),(50280261778054519,0),(65,0),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_33 : barrier 274188153265 269556940800 3 := block (n:=29) z_1_1_1_1_33_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_34_61 : safe 274188153265 269556940800 4 61 3 :=
  scan_sound 274188153265 269556940800 4 61 [(374583359872031237,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_34 : barrier 274188153265 269556940800 4 := block (n:=3) z_1_1_1_1_34_61 (by decide)
private lemma b_1_1_1_1_35 : barrier 274188153265 269556940800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_1_36 : barrier 274188153265 269556940800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_3 : certified 274188153265 269556940800 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_1_1_31
  · exact b_1_1_1_1_32
  · exact b_1_1_1_1_33
  · exact b_1_1_1_1_34
  · exact b_1_1_1_1_35
  · exact b_1_1_1_1_36

private lemma row_1_1_1_1 : certified 1335035 1290240 [59] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase row_1_1_1_1_3 (takeCase (fun _ => quick 1343032185199 (by decide)) (takeCase (fun _ => quick 126362351289437 (by decide)) (takeCase (fun _ => quick 6370216929741895 (by decide)) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_61 : safe 3702052055 3640089600 1 61 29 :=
  scan_sound 3702052055 3640089600 1 61 [(305,0),(3,0),(5,0),(41898240193,0),(3,0),(38676458981,0),(996531307,0),(3,0),(7,0),(25102098829,0),(3,0),(53399013137,0),(5,0),(3,0),(7884879419,0),(7,0),(3,0),(5,0),(50945676643,0),(3,0),(10148457671,0),(65,0),(3,0),(48933176393,0),(23002189999,0),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 3702052055 3640089600 1 := block (n:=29) z_1_1_1_2_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_61 : safe 3702052055 3640089600 2 61 29 :=
  scan_sound 3702052055 3640089600 2 61 [(3965,0),(3,0),(5,0),(1529821554859,0),(3,0),(1020795204211,0),(397930295059,0),(3,0),(7,0),(268495589731,0),(3,0),(95,0),(5,0),(3,0),(2429435313331,0),(7,0),(3,0),(5,0),(4117008725059,0),(3,0),(628978216891,0),(1291443259699,0),(3,0),(65,0),(8466111011851,0),(3,0),(65,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 3702052055 3640089600 2 := block (n:=29) z_1_1_1_2_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_61 : safe 3702052055 3640089600 3 61 29 :=
  scan_sound 3702052055 3640089600 3 61 [(305,0),(3,0),(5,0),(57714591496057,0),(3,0),(22944316911221,0),(65,0),(3,0),(7,0),(121007542839469,0),(3,0),(65,0),(5,0),(3,0),(73161825935339,0),(7,0),(3,0),(5,0),(540095007756067,0),(3,0),(164059674121631,0),(65,0),(3,0),(556170897054737,0),(65,0),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 3702052055 3640089600 3 := block (n:=29) z_1_1_1_2_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_61 : safe 3702052055 3640089600 4 61 29 :=
  scan_sound 3702052055 3640089600 4 61 [(305,0),(3,0),(5,0),(2731775818219411,0),(3,0),(12665052585440611,0),(13948422253260451,0),(3,0),(7,0),(4780679662362691,0),(3,0),(14991313350019411,0),(5,0),(3,0),(39819318053736931,0),(7,0),(3,0),(5,0),(15111862539785731,0),(3,0),(49692039485088691,0),(62080080730218211,0),(3,0),(35069096290185331,0),(18710735111702611,0),(3,0),(78664618133939011,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 3702052055 3640089600 4 := block (n:=29) z_1_1_1_2_14_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_61 : safe 3702052055 3640089600 5 61 3 :=
  scan_sound 3702052055 3640089600 5 61 [(3965,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_2_15 : barrier 3702052055 3640089600 5 := block (n:=3) z_1_1_1_2_15_61 (by decide)
private lemma b_1_1_1_2_16 : barrier 3702052055 3640089600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 3702052055 3640089600 [] := by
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

private lemma row_1_1_1_2 : certified 62746645 60668160 [59] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 9676975961 (by decide)) (takeCase (fun _ => quick 1181938436731 (by decide)) (takeCase (fun _ => quick 133310824169153 (by decide)) (takeCase (fun _ => quick 7659293580355891 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_1_3 : certified 2949092315 2851430400 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 138607338805 134017255680 [59] := branch (takeCase (fun _ => quick 1085848513699 (by decide)) (takeCase (fun _ => quick 85676782493369 (by decide)) (takeCase (fun _ => quick 20547109163419 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 6514544923835 6298811043840 [59] := branch (takeCase (fun _ => quick 11304226585037 (by decide)) (takeCase (fun _ => quick 2900719351092631 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 306183611420245 296044119087360 [59] := branch (takeCase (fun _ => quick 565535027877571 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [47, 59] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_61 : safe 1811642495 1783756800 1 61 35 :=
  scan_sound 1811642495 1783756800 1 61 [(0,0),(3,0),(5,0),(5191593577,0),(3,0),(17882849069,0),(2096582563,0),(3,0),(7,0),(395,0),(3,0),(3073270073,0),(5,0),(3,0),(16430651891,0),(7,0),(3,0),(5,0),(21629473627,0),(3,0),(24820752479,0),(65,0),(3,0),(17387500337,0),(12041215111,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(44852387077,1),(3,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 1811642495 1783756800 1 := block (n:=35) z_1_1_2_1_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_61 : safe 1811642495 1783756800 2 61 35 :=
  scan_sound 1811642495 1783756800 2 61 [(0,0),(3,0),(5,0),(1394544007651,0),(3,0),(392839156459,0),(1097615818891,0),(3,0),(7,0),(395,0),(3,0),(95,0),(5,0),(3,0),(413575263019,0),(7,0),(3,0),(5,0),(1726278010171,0),(3,0),(3355018977139,0),(3476189321131,0),(3,0),(65,0),(3242312650819,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(374377474171,0),(3,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 1811642495 1783756800 2 := block (n:=35) z_1_1_2_1_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_61 : safe 1811642495 1783756800 3 61 35 :=
  scan_sound 1811642495 1783756800 3 61 [(0,0),(3,0),(5,0),(15335292706273,0),(3,0),(28079412940349,0),(65,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(107328483438371,0),(7,0),(3,0),(5,0),(218281070215963,0),(3,0),(243005015506679,0),(65,0),(3,0),(163989944577593,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(495868857410053,0),(3,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 1811642495 1783756800 3 := block (n:=35) z_1_1_2_1_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_61 : safe 1811642495 1783756800 4 61 35 :=
  scan_sound 1811642495 1783756800 4 61 [(0,0),(3,0),(5,0),(2217986062262539,0),(3,0),(8174345232261979,0),(6939661221062299,0),(3,0),(7,0),(395,0),(3,0),(3864053769537739,0),(5,0),(3,0),(15400282742967259,0),(7,0),(3,0),(5,0),(3071041992117499,0),(3,0),(9757352594720299,0),(35484200448056539,0),(3,0),(39257747436709099,0),(2930651732523979,0),(3,0),(36131863803161659,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(41451827013112699,0),(3,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 1811642495 1783756800 4 := block (n:=35) z_1_1_2_1_14_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_61 : safe 1811642495 1783756800 5 61 8 :=
  scan_sound 1811642495 1783756800 5 61 [(0,0),(3,0),(5,0),(85804650175155097,0),(3,0),(601071833301238349,0),(604882708025606083,0),(3,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 1811642495 1783756800 5 := block (n:=8) z_1_1_2_1_15_61 (by decide)
private lemma b_1_1_2_1_16 : barrier 1811642495 1783756800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 1811642495 1783756800 [] := by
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

private lemma row_1_1_2_1 : certified 30705805 29729280 [59] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 4011709889 (by decide)) (takeCase (fun _ => quick 251338559539 (by decide)) (takeCase (fun _ => quick 7405284919913 (by decide)) (takeCase (fun _ => quick 935662431540139 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_61 : safe 85147197265 83873731200 1 61 37 :=
  scan_sound 85147197265 83873731200 1 61 [(0,0),(3,0),(5,0),(587812782311,0),(3,0),(707795661667,0),(835470268109,0),(3,0),(7,0),(395,0),(3,0),(789783862039,0),(5,0),(3,0),(354301968253,0),(7,0),(3,0),(5,0),(1610338033301,0),(3,0),(1203095188177,0),(65,0),(3,0),(1462974618271,0),(984905763113,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1963805349131,0),(3,0),(1726618553767,0),(7,0)] (by decide)
private lemma b_1_1_2_2_11 : barrier 85147197265 83873731200 1 := block (n:=37) z_1_1_2_2_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_61 : safe 85147197265 83873731200 2 61 37 :=
  scan_sound 85147197265 83873731200 2 61 [(0,0),(3,0),(5,0),(69687564035213,0),(3,0),(19141685171717,0),(10136038213733,0),(3,0),(7,0),(395,0),(3,0),(95,0),(5,0),(3,0),(103045215703877,0),(7,0),(3,0),(5,0),(69629896028213,0),(3,0),(48238809013757,0),(93025541606213,0),(3,0),(65,0),(122267079951917,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(192069268566773,0),(3,0),(158999487251597,0),(7,0)] (by decide)
private lemma b_1_1_2_2_12 : barrier 85147197265 83873731200 2 := block (n:=37) z_1_1_2_2_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_61 : safe 85147197265 83873731200 3 61 37 :=
  scan_sound 85147197265 83873731200 3 61 [(0,0),(3,0),(5,0),(1182356800734959,0),(3,0),(3140853658206547,0),(65,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(6034458226639693,0),(7,0),(3,0),(5,0),(4774109360316629,0),(3,0),(10814976475027897,0),(65,0),(3,0),(384614310980119,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(15437238253068299,0),(3,0),(6207632309815087,0),(7,0)] (by decide)
private lemma b_1_1_2_2_13 : barrier 85147197265 83873731200 3 := block (n:=37) z_1_1_2_2_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_14_61 : safe 85147197265 83873731200 4 61 11 :=
  scan_sound 85147197265 83873731200 4 61 [(0,0),(3,0),(5,0),(104394341702221157,0),(3,0),(308668315185374357,0),(383496928319285717,0),(3,0),(7,0),(395,0),(3,0)] (by decide)
private lemma b_1_1_2_2_14 : barrier 85147197265 83873731200 4 := block (n:=11) z_1_1_2_2_14_61 (by decide)
private lemma b_1_1_2_2_15 : barrier 85147197265 83873731200 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_16 : barrier 85147197265 83873731200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1 : certified 85147197265 83873731200 [] := by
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

private lemma row_1_1_2_2 : certified 1443172835 1397895520 [59] := branch (takeCase row_1_1_2_2_1 (takeCase (fun _ => quick 726625867087 (by decide)) (takeCase (fun _ => quick 49354492531517 (by decide)) (takeCase (fun _ => quick 1627682843241767 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 67829123245 65701708800 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 3187968792515 3087980932960 [59] := branch (takeCase (fun _ => quick 15508723324373 (by decide)) (takeCase (fun _ => quick 2080075590591791 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 149834533248205 145135104468480 [59] := branch (takeCase (fun _ => quick 265178482628539 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [47, 59] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_61 : safe 41667777385 41029632000 1 61 35 :=
  scan_sound 41667777385 41029632000 1 61 [(0,0),(3,0),(5,0),(159699834239,0),(3,0),(443342176603,0),(149046839381,0),(3,0),(7,0),(301222119347,0),(3,0),(86203960111,0),(5,0),(3,0),(234184426117,0),(7,0),(3,0),(5,0),(41784417629,0),(3,0),(288257304313,0),(65,0),(3,0),(586832800759,0),(808541379857,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(31267946819,0),(3,0)] (by decide)
private lemma b_1_1_3_1_11 : barrier 41667777385 41029632000 1 := block (n:=35) z_1_1_3_1_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_61 : safe 41667777385 41029632000 2 61 35 :=
  scan_sound 41667777385 41029632000 2 61 [(0,0),(3,0),(5,0),(21421688631317,0),(3,0),(40543867401293,0),(16975382241197,0),(3,0),(7,0),(33144018003293,0),(3,0),(95,0),(5,0),(3,0),(555009994253,0),(7,0),(3,0),(5,0),(68921329823357,0),(3,0),(30342276350213,0),(38768956841357,0),(3,0),(65,0),(74604182229173,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(9678199495997,0),(3,0)] (by decide)
private lemma b_1_1_3_1_12 : barrier 41667777385 41029632000 2 := block (n:=35) z_1_1_3_1_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_61 : safe 41667777385 41029632000 3 61 35 :=
  scan_sound 41667777385 41029632000 3 61 [(0,0),(3,0),(5,0),(492110571492551,0),(3,0),(1198380061844683,0),(65,0),(3,0),(7,0),(1091613202565267,0),(3,0),(65,0),(5,0),(3,0),(1634916379608277,0),(7,0),(3,0),(5,0),(528826948244381,0),(3,0),(6081991718855713,0),(65,0),(3,0),(6220257100588591,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2852975587001411,0),(3,0)] (by decide)
private lemma b_1_1_3_1_13 : barrier 41667777385 41029632000 3 := block (n:=35) z_1_1_3_1_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_61 : safe 41667777385 41029632000 4 61 18 :=
  scan_sound 41667777385 41029632000 4 61 [(0,0),(3,0),(5,0),(134244803232727853,0),(3,0),(54495450471783773,0),(18341009329112093,0),(3,0),(7,0),(297700379940699773,0),(3,0),(135187350726771053,0),(5,0),(3,0),(458824328301852893,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_3_1_14 : barrier 41667777385 41029632000 4 := block (n:=18) z_1_1_3_1_14_61 (by decide)
private lemma b_1_1_3_1_15 : barrier 41667777385 41029632000 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16 : barrier 41667777385 41029632000 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1 : certified 41667777385 41029632000 [] := by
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

private lemma row_1_1_3_1 : certified 706233515 683827200 [59] := branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 116861030887 (by decide)) (takeCase (fun _ => quick 19196936021573 (by decide)) (takeCase (fun _ => quick 341788232313727 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 33192975205 32154124800 [59] := branch (takeCase (fun _ => quick 97991933779 (by decide)) (takeCase (fun _ => quick 12457405848521 (by decide)) (takeCase (fun _ => quick 1041956391309259 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 1560069834635 1511258112000 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 73323282227845 71029145510400 [59] := branch (takeCase (fun _ => quick 153252937910131 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [47, 59] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_4_1 : certified 16243370845 15728079360 [59] := branch (takeCase (fun _ => quick 42411627211 (by decide)) (takeCase (fun _ => quick 2125022549681 (by decide)) (takeCase (fun _ => quick 121173364668931 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 763438429715 739547398240 [59] := branch (takeCase (fun _ => quick 7881506734373 (by decide)) (takeCase (fun _ => quick 288316403901535 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 35881606196605 34759055385600 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [47, 59] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_5_1 : certified 373597529435 361745879040 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_5_2 : certified 17559083883445 17009592687360 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_3 : certified 825276942521915 799458392678400 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [47, 59] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 8592743177005 8320155271680 [59] := branch (takeCase (fun _ => quick 13290581807899 (by decide)) (takeCase (fun _ => quick 4099495256664737 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 403858929319235 391220634337120 [59] := branch (takeCase (fun _ => quick 3454784693450837 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [47, 59] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 197633093071115 191363571302400 [59] := branch (takeCase (fun _ => quick 528050413755293 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [47, 59] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [47, 59] := branch (capEnd (by decide))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [47, 59] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 47, 59] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_61 : safe 1496574235 1474744320 1 61 38 :=
  scan_sound 1496574235 1474744320 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(1030819369,0),(8453066855,0),(3,0),(7,0),(9797299697,0),(3,0),(20540304709,0),(5,0),(3,0),(16451314807,0),(7,0),(3,0),(5,0),(19193382335,0),(3,0),(2266546291,0),(65,0),(3,0),(11500631005,0),(10645593467,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(14554124533,0),(7,0),(3,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1496574235 1474744320 1 := block (n:=38) z_1_2_1_1_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_61 : safe 1496574235 1474744320 2 61 38 :=
  scan_sound 1496574235 1474744320 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(1251557324303,0),(1265401977647,0),(3,0),(7,0),(1105241406911,0),(3,0),(95,0),(5,0),(3,0),(421762879823,0),(7,0),(3,0),(5,0),(881602378271,0),(3,0),(1818052195319,0),(959913987023,0),(3,0),(65,0),(940578649223,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(999679291175,0),(7,0),(3,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1496574235 1474744320 2 := block (n:=38) z_1_2_1_1_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_61 : safe 1496574235 1474744320 3 61 38 :=
  scan_sound 1496574235 1474744320 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(54392867231737,0),(65,0),(3,0),(7,0),(42868036763537,0),(3,0),(65,0),(5,0),(3,0),(108824001300967,0),(7,0),(3,0),(5,0),(229717282998911,0),(3,0),(68559911298859,0),(65,0),(3,0),(222547574298181,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(401422599257485,0),(7,0),(3,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1496574235 1474744320 3 := block (n:=38) z_1_2_1_1_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_61 : safe 1496574235 1474744320 4 61 38 :=
  scan_sound 1496574235 1474744320 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(3197591164630463,0),(2371678990209023,0),(3,0),(7,0),(11101916983962143,0),(3,0),(6357831935856239,0),(5,0),(3,0),(17322146316502079,0),(7,0),(3,0),(5,0),(6687357819487967,0),(3,0),(16293651403823183,0),(13657931871693119,0),(3,0),(24365762932576271,0),(37804807268187503,0),(3,0),(33088164023688479,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(41653380648045743,0),(7,0),(3,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1496574235 1474744320 4 := block (n:=38) z_1_2_1_1_14_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_61 : safe 1496574235 1474744320 5 61 9 :=
  scan_sound 1496574235 1474744320 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(250885783749214921,0),(135106820067249671,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1496574235 1474744320 5 := block (n:=9) z_1_2_1_1_15_61 (by decide)
private lemma b_1_2_1_1_16 : barrier 1496574235 1474744320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1496574235 1474744320 [] := by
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

private lemma row_1_2_1_1 : certified 25365665 24579072 [59] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 5968407853 (by decide)) (takeCase (fun _ => quick 792717491639 (by decide)) (takeCase (fun _ => quick 291195043028149 (by decide)) (takeCase (fun _ => quick 724369299407 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_61 : safe 70338989045 69343706880 1 61 40 :=
  scan_sound 70338989045 69343706880 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(577384333607,0),(947230584649,0),(3,0),(7,0),(896706571231,0),(3,0),(722490673355,0),(5,0),(3,0),(387682210361,0),(7,0),(3,0),(5,0),(408037897585,0),(3,0),(103518011645,0),(65,0),(3,0),(229142270387,0),(68437348981,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(1810757562395,0),(7,0),(3,0),(115,0),(1403624042131,0)] (by decide)
private lemma b_1_2_1_2_11 : barrier 70338989045 69343706880 1 := block (n:=40) z_1_2_1_2_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_61 : safe 70338989045 69343706880 2 61 40 :=
  scan_sound 70338989045 69343706880 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(55869469092385,0),(73504576209409,0),(3,0),(7,0),(13189814989681,0),(3,0),(95,0),(5,0),(3,0),(31406614683361,0),(7,0),(3,0),(5,0),(112559766096145,0),(3,0),(38227807534009,0),(48443882112865,0),(3,0),(65,0),(101411027821609,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(123368231128969,0),(7,0),(3,0),(245246655886465,0),(65,0)] (by decide)
private lemma b_1_2_1_2_12 : barrier 70338989045 69343706880 2 := block (n:=40) z_1_2_1_2_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_61 : safe 70338989045 69343706880 3 61 40 :=
  scan_sound 70338989045 69343706880 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(4587994992699479,0),(65,0),(3,0),(7,0),(1563863687646271,0),(3,0),(65,0),(5,0),(3,0),(4377632773886921,0),(7,0),(3,0),(5,0),(5332198220218033,0),(3,0),(12694084988862917,0),(65,0),(3,0),(109822354149323,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(5877559088108291,0),(7,0),(3,0),(115,0),(37503602915773291,0)] (by decide)
private lemma b_1_2_1_2_13 : barrier 70338989045 69343706880 3 := block (n:=40) z_1_2_1_2_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_14_61 : safe 70338989045 69343706880 4 61 13 :=
  scan_sound 70338989045 69343706880 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(85057213643227249,0),(162248564984478001,0),(3,0),(7,0),(290398183221260305,0),(3,0),(457539859381936321,0),(5,0)] (by decide)
private lemma b_1_2_1_2_14 : barrier 70338989045 69343706880 4 := block (n:=13) z_1_2_1_2_14_61 (by decide)
private lemma b_1_2_1_2_15 : barrier 70338989045 69343706880 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_2_16 : barrier 70338989045 69343706880 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_2_1 : certified 70338989045 69343706880 [] := by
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

private lemma row_1_2_1_2 : certified 1192186255 1155728448 [59] := branch (takeCase row_1_2_1_2_1 (takeCase (fun _ => quick 2182123416227 (by decide)) (takeCase (fun _ => quick 5565735385849 (by decide)) (takeCase (fun _ => quick 11104164546117275 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 56032753985 54319749120 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 2633539437295 2553028720704 [59] := branch (takeCase (fun _ => quick 30096765105457 (by decide)) (takeCase (fun _ => quick 1115967307244291 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 123776353552865 119992350385152 [59] := branch (takeCase (fun _ => quick 619204507073183 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [47, 59] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_61 : safe 34421207405 33980567040 1 61 48 :=
  scan_sound 34421207405 33980567040 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(225624855299,0),(5,0),(3,0),(225533634209,0),(7,0),(3,0),(5,0),(13558973593,0),(3,0),(531814404101,0),(65,0),(3,0),(236754067499,0),(664867227709,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(67002694355,0),(7,0),(3,0),(115,0),(348289829899,0),(3,0),(11,0),(5,0),(3,0),(583531875029,0),(95,0),(3,0),(5,0)] (by decide)
private lemma b_1_2_2_1_11 : barrier 34421207405 33980567040 1 := block (n:=48) z_1_2_2_1_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_61 : safe 34421207405 33980567040 2 61 48 :=
  scan_sound 34421207405 33980567040 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(95,0),(5,0),(3,0),(14717570469769,0),(7,0),(3,0),(5,0),(39442750175545,0),(3,0),(21262969923361,0),(16435993513225,0),(3,0),(65,0),(8197162146577,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(108513327954289,0),(7,0),(3,0),(41703115202089,0),(65,0),(3,0),(11,0),(5,0),(3,0),(10196307584833,0),(5219947592809,0),(3,0),(5,0)] (by decide)
private lemma b_1_2_2_1_12 : barrier 34421207405 33980567040 2 := block (n:=48) z_1_2_2_1_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_61 : safe 34421207405 33980567040 3 61 48 :=
  scan_sound 34421207405 33980567040 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(1637547165927089,0),(7,0),(3,0),(5,0),(685050103722457,0),(3,0),(2849821145582093,0),(65,0),(3,0),(1802289577593347,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(12111132180587003,0),(7,0),(3,0),(115,0),(1660612583610019,0),(3,0),(11,0),(5,0),(3,0),(1360502600229629,0),(1235,0),(3,0),(5,0)] (by decide)
private lemma b_1_2_2_1_13 : barrier 34421207405 33980567040 3 := block (n:=48) z_1_2_2_1_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_14_61 : safe 34421207405 33980567040 4 61 20 :=
  scan_sound 34421207405 33980567040 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(179333191454606185,0),(5,0),(3,0),(364563221203665433,0),(7,0),(3,0),(5,0),(35516693483730553,0),(3,0)] (by decide)
private lemma b_1_2_2_1_14 : barrier 34421207405 33980567040 4 := block (n:=20) z_1_2_2_1_14_61 (by decide)
private lemma b_1_2_2_1_15 : barrier 34421207405 33980567040 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_2_1_16 : barrier 34421207405 33980567040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_2_1_1 : certified 34421207405 33980567040 [] := by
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

private lemma row_1_2_2_1 : certified 583410295 566342784 [59] := branch (takeCase row_1_2_2_1_1 (takeCase (fun _ => quick 1632471599963 (by decide)) (takeCase (fun _ => quick 9182686504801 (by decide)) (takeCase (fun _ => quick 1562630183196947 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 27420283865 26629909656 [59] := branch (takeCase (fun _ => quick 211876120535 (by decide)) (takeCase (fun _ => quick 31418308781149 (by decide)) (takeCase (fun _ => quick 979883549659631 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 1288753341655 1251617552640 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 60571407057785 58826036772888 [59] := branch (takeCase (fun _ => quick 85947007158359 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [47, 59] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_3_1 : certified 13418436785 13026908160 [59] := branch (takeCase (fun _ => quick 64188532847 (by decide)) (takeCase (fun _ => quick 3129798009181 (by decide)) (takeCase (fun _ => quick 493895231306567 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 630666528895 612536077440 [59] := branch (takeCase (fun _ => quick 1115997865921 (by decide)) (takeCase (fun _ => quick 192116458283699 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 29641326858065 28789467033600 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_4 : certified 1393142362329055 1353105221973120 [59] := branch (takeCase (fun _ => quick 2340812617705249 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [47, 59] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 308624046055 299619911808 [59] := branch (takeCase (fun _ => quick 1753015761769 (by decide)) (takeCase (fun _ => quick 717380720642987 (by decide)) (takeCase (fun _ => quick 11975738315186257 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_4_2 : certified 14505330164585 14088377936472 [59] := branch (takeCase (fun _ => quick 129866749673735 (by decide)) (takeCase (fun _ => quick 20834136378058093 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 681750517735495 662160005095680 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [47, 59] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 7098353059265 6891258995712 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 333622593785455 324032740694208 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [47, 59] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 163262120363095 158498957925504 [59] := branch (takeCase (fun _ => quick 918193679317465 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [47, 59] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [47, 59] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 47, 59] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_61 : safe 28434910465 28024012800 1 61 39 :=
  scan_sound 28434910465 28024012800 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(353825675347,0),(348584952029,0),(3,0),(7,0),(422429016683,0),(3,0),(232981526599,0),(5,0),(3,0),(3410755213,0),(7,0),(3,0),(5,0),(117652328741,0),(3,0),(544729106977,0),(65,0),(3,0),(389411215951,0),(255772346873,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(415292046971,0),(3,0),(387893418967,0),(7,0),(3,0),(115,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 28434910465 28024012800 1 := block (n:=39) z_1_3_1_1_11_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_61 : safe 28434910465 28024012800 2 61 39 :=
  scan_sound 28434910465 28024012800 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(19222509443477,0),(1483214562293,0),(3,0),(7,0),(27419287886117,0),(3,0),(95,0),(5,0),(3,0),(17514164668757,0),(7,0),(3,0),(5,0),(24268621240133,0),(3,0),(29561570500877,0),(7329948615893,0),(3,0),(65,0),(48647199256637,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(7596012192773,0),(3,0),(20252599250717,0),(7,0),(3,0),(92466571832693,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 28434910465 28024012800 2 := block (n:=39) z_1_3_1_1_12_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_61 : safe 28434910465 28024012800 3 61 39 :=
  scan_sound 28434910465 28024012800 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(411632460529987,0),(65,0),(3,0),(7,0),(460837728869963,0),(3,0),(65,0),(5,0),(3,0),(888468632162653,0),(7,0),(3,0),(5,0),(4107359599972709,0),(3,0),(1410570445295497,0),(65,0),(3,0),(2256445549660999,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2484411097446779,0),(3,0),(6191777035878367,0),(7,0),(3,0),(115,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 28434910465 28024012800 3 := block (n:=39) z_1_3_1_1_13_61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_61 : safe 28434910465 28024012800 4 61 22 :=
  scan_sound 28434910465 28024012800 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(49704019272290597,0),(131463747833460197,0),(3,0),(7,0),(213653916155602757,0),(3,0),(249816565906045877,0),(5,0),(3,0),(347002111366879397,0),(7,0),(3,0),(5,0),(141031733996257157,0),(3,0),(457113040664745557,0),(267641600213680037,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 28434910465 28024012800 4 := block (n:=22) z_1_3_1_1_14_61 (by decide)
private lemma b_1_3_1_1_15 : barrier 28434910465 28024012800 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 28434910465 28024012800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 28434910465 28024012800 [] := by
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

private lemma row_1_3_1_1 : certified 481947635 467066880 [59] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 178555095487 (by decide)) (takeCase (fun _ => quick 10771223193677 (by decide)) (takeCase (fun _ => quick 892884352792855 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 22651538845 21961873920 [59] := branch (takeCase (fun _ => quick 226032270091 (by decide)) (takeCase (fun _ => quick 731625223025 (by decide)) (takeCase (fun _ => quick 645673328600131 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 1064622325715 1032217804800 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 50037249308605 48514246556160 [59] := branch (takeCase (fun _ => quick 577736918808619 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [47, 59] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_2_1 : certified 11084795605 10761999360 [59] := branch (takeCase (fun _ => quick 74282364739 (by decide)) (takeCase (fun _ => quick 4726725257369 (by decide)) (takeCase (fun _ => quick 300525622703419 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 520985393435 506038178240 [59] := branch (takeCase (fun _ => quick 4872472835117 (by decide)) (takeCase (fun _ => quick 80813685242999 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 24486313491445 23784018585600 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_4 : certified 1150856734097915 1117849097731520 [59] := branch (takeCase (fun _ => quick 66250640289293 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [47, 59] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 254950298915 247545446400 [59] := branch (takeCase (fun _ => quick 2593298282933 (by decide)) (takeCase (fun _ => quick 3874615099087 (by decide)) (takeCase (fun _ => quick 1142974606100093 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_3_2 : certified 11982664049005 11639793177600 [59] := branch (takeCase (fun _ => quick 110628987234139 (by decide)) (takeCase (fun _ => quick 782846004408161 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 563185210303235 547075436544000 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [47, 59] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 5863856875045 5693564728320 [59] := branch (takeCase (fun _ => quick 16574463363091 (by decide)) (takeCase (fun _ => quick 841789789953545 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 275601273127115 267716158162880 [59] := branch (takeCase (fun _ => quick 463711905301853 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [47, 59] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 134868708126035 130952008212480 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [47, 59] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [47, 59] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 47, 59] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 9157005065 8874335232 [59] := branch (takeCase (fun _ => quick 102405961607 (by decide)) (takeCase (fun _ => quick 4954818053413 (by decide)) (takeCase (fun _ => quick 326570773152287 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 430379238055 417278637888 [59] := branch (takeCase (fun _ => quick 6852037417 (by decide)) (takeCase (fun _ => quick 525580241854379 (by decide)) (takeCase (fun _ => quick 8616171183562513 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_3 : certified 20227824188585 19612280862720 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_4 : certified 950707736863495 921777385429824 [59] := branch (takeCase (fun _ => quick 9283992587330953 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [47, 59] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 210611116495 204479474304 [59] := branch (takeCase (fun _ => quick 9854202385 (by decide)) (takeCase (fun _ => quick 421934897862179 (by decide)) (takeCase (fun _ => quick 3406529123898169 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 9898722475265 9614795281336 [59] := branch (takeCase (fun _ => quick 113509158694943 (by decide)) (takeCase (fun _ => quick 4742017957744325 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 465239956337455 451899638211840 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [47, 59] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 4844055679385 4703397672960 [59] := branch (takeCase (fun _ => quick 53585207937047 (by decide)) (takeCase (fun _ => quick 1339064721122773 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 227670616931095 221157678080640 [59] := branch (takeCase (fun _ => quick 1816151251115161 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [47, 59] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 111413280625855 108178516242048 [59] := branch (takeCase (fun _ => quick 1116424447292929 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [47, 59] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [47, 59] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 47, 59] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 173983096235 168612433920 [59] := branch (takeCase (fun _ => quick 600386027837 (by decide)) (takeCase (fun _ => quick 95145883792615 (by decide)) (takeCase (fun _ => quick 5384445708939077 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 8177205523045 7928297153280 [59] := branch (takeCase (fun _ => quick 25427511085651 (by decide)) (takeCase (fun _ => quick 5008884102200777 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 384328659583115 372633478963200 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [47, 59] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 4001611213405 3885111498240 [59] := branch (takeCase (fun _ => quick 24210991544779 (by decide)) (takeCase (fun _ => quick 11275498114481 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 188075727030035 182681180240160 [59] := branch (takeCase (fun _ => quick 907172025151397 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [47, 59] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 92037057908315 89364589977600 [59] := branch (takeCase (fun _ => quick 506794650886253 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [47, 59] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [47, 59] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 47, 59] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 3305678828465 3203636308992 [59] := branch (takeCase (fun _ => quick 18249803289455 (by decide)) (takeCase (fun _ => quick 7320998377189981 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 155366904937855 150637648945728 [59] := branch (takeCase (fun _ => quick 36735933299137 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [47, 59] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 76030613054695 73817119953024 [59] := branch (takeCase (fun _ => quick 712697172980329 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [47, 59] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [47, 59] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 47, 59] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 62807897740835 60869089935360 [59] := branch (takeCase (fun _ => quick 325762074374837 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [47, 59] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_2_1 : certified 1444581648039205 1402525280593920 [59] := branch (takeCase (fun _ => quick 9305962471192339 (by decide)) (capEnd (by decide)))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [47, 59] := branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [47, 59] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 47, 59] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 1193350057075865 1156512708836352 [59] := branch (takeCase (fun _ => quick 4898486833576727 (by decide)) (capEnd (by decide)))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [47, 59] := branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [47, 59] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 47, 59] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [47, 59] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 47, 59] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [47, 59] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 47, 59] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 47, 59] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 47, 59] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_61 : safe 1023971845 1011916800 1 61 48 :=
  scan_sound 1023971845 1011916800 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(2508393961,0),(7,0),(3,0),(5,0),(770079137,0),(3,0),(4182101869,0),(65,0),(3,0),(21458480707,1),(5910132581,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2156243327,0),(3,0),(14264303659,0),(7,0),(3,0),(115,0),(2290411811,0),(3,0),(11,0),(5,0),(3,0),(8588511421,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_157 : safe 1023971845 1011916800 1 157 7 :=
  scan_sound 1023971845 1011916800 1 157 [(11064169397,0),(3,0),(7,0),(11141129483,0),(3,0),(29222084887,0),(13,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 1023971845 1011916800 1 := block (n:=55) (join z_2_1_1_1_11_61 z_2_1_1_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_61 : safe 1023971845 1011916800 2 61 48 :=
  scan_sound 1023971845 1011916800 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(1374934321169,0),(7,0),(3,0),(5,0),(1502495744321,0),(3,0),(1779441995369,0),(1240819707281,0),(3,0),(65,0),(1549126166489,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2350651897601,0),(3,0),(1981407994169,0),(7,0),(3,0),(1179539781041,0),(65,0),(3,0),(11,0),(5,0),(3,0),(102265312649,0),(1184145288689,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_157 : safe 1023971845 1011916800 2 157 7 :=
  scan_sound 1023971845 1011916800 2 157 [(82394093561,0),(3,0),(7,0),(95,0),(3,0),(4192810474001,0),(13,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 1023971845 1011916800 2 := block (n:=55) (join z_2_1_1_1_12_61 z_2_1_1_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_61 : safe 1023971845 1011916800 3 61 48 :=
  scan_sound 1023971845 1011916800 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(84755676434041,0),(7,0),(3,0),(5,0),(35267146984673,0),(3,0),(200962082642869,0),(65,0),(3,0),(30558724394203,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(314744513652863,0),(3,0),(196614146355859,0),(7,0),(3,0),(115,0),(226496919623291,0),(3,0),(11,0),(5,0),(3,0),(150058165469221,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_157 : safe 1023971845 1011916800 3 157 7 :=
  scan_sound 1023971845 1011916800 3 157 [(579996495523853,0),(3,0),(7,0),(317860142790707,0),(3,0),(50540951899783,0),(13,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 1023971845 1011916800 3 := block (n:=55) (join z_2_1_1_1_13_61 z_2_1_1_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_61 : safe 1023971845 1011916800 4 61 48 :=
  scan_sound 1023971845 1011916800 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11779955902159649,0),(7,0),(3,0),(5,0),(5160066762644609,0),(3,0),(3763553360531729,0),(3199036002653729,0),(3,0),(9231373261300049,0),(17312701503709169,0),(3,0),(19626304305544769,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(14186996817860609,0),(3,0),(44321656458832049,0),(7,0),(3,0),(35797700097429089,0),(73520232858628049,0),(3,0),(11,0),(5,0),(3,0),(6479588776349009,0),(46994673554876129,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_157 : safe 1023971845 1011916800 4 157 7 :=
  scan_sound 1023971845 1011916800 4 157 [(102967163094284849,0),(3,0),(7,0),(30534910235472689,0),(3,0),(147913830278479649,0),(13,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 1023971845 1011916800 4 := block (n:=55) (join z_2_1_1_1_14_61 z_2_1_1_1_14_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_61 : safe 1023971845 1011916800 5 61 11 :=
  scan_sound 1023971845 1011916800 5 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 1023971845 1011916800 5 := block (n:=11) z_2_1_1_1_15_61 (by decide)
private lemma b_2_1_1_1_16 : barrier 1023971845 1011916800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 1023971845 1011916800 [] := by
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

private lemma row_2_1_1_1 : certified 17355455 16865280 [59] := branch (takeCase row_2_1_1_1_1 (takeCase (fun _ => quick 1591304947 (by decide)) (takeCase (fun _ => quick 15606430889 (by decide)) (takeCase (fun _ => quick 278077869163 (by decide)) (takeCase (fun _ => quick 306685458936209 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_2 : certified 815706385 793019520 [59] := branch (takeCase (fun _ => quick 1131796687 (by decide)) (takeCase (fun _ => quick 392152550525 (by decide)) (takeCase (fun _ => quick 10955025758887 (by decide)) (takeCase (fun _ => quick 1428633658933637 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 38338200095 37272268800 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 1801895404465 1751796984960 [59] := branch (takeCase (fun _ => quick 110035716463 (by decide)) (takeCase (fun _ => quick 681397447507805 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 84689084009855 82334458644480 [59] := branch (takeCase (fun _ => quick 693185029083329 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [47, 59] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_61 : safe 23551352435 23316249600 1 61 48 :=
  scan_sound 23551352435 23316249600 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(111475079963,0),(65,0),(3,0),(171119784629,0),(140000472547,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(70441032409,0),(3,0),(132934908173,0),(7,0),(3,0),(115,0),(479154195157,0),(3,0),(11,0),(5,0),(3,0),(692051543627,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_157 : safe 23551352435 23316249600 1 157 22 :=
  scan_sound 23551352435 23316249600 1 157 [(618115468819,0),(3,0),(7,0),(646744327981,0),(3,0),(44633360129,0),(13,0),(3,0),(253659419171,0),(5,0),(3,0),(816001183037,0),(65,0),(3,0),(5,0),(11,0),(3,0),(371849183513,0),(413661846631,0),(3,0),(193072914299,0),(859125458977,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 23551352435 23316249600 1 := block (n:=70) (join z_2_1_2_1_11_61 z_2_1_2_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_61 : safe 23551352435 23316249600 2 61 48 :=
  scan_sound 23551352435 23316249600 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(30470778690943,0),(38927158219927,0),(3,0),(65,0),(14540099759503,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(59491726837927,0),(3,0),(22156542308143,0),(7,0),(3,0),(51666931889527,0),(65,0),(3,0),(11,0),(5,0),(3,0),(59997793019743,0),(17117932171063,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_157 : safe 23551352435 23316249600 2 157 22 :=
  scan_sound 23551352435 23316249600 2 157 [(44851777824367,0),(3,0),(7,0),(95,0),(3,0),(48252142828567,0),(13,0),(3,0),(35868704745487,0),(5,0),(3,0),(47946988214863,0),(33557146177183,0),(3,0),(5,0),(11,0),(3,0),(845,0),(18226293146407,0),(3,0),(95,0),(102523031261143,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 23551352435 23316249600 2 := block (n:=70) (join z_2_1_2_1_12_61 z_2_1_2_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_61 : safe 23551352435 23316249600 3 61 48 :=
  scan_sound 23551352435 23316249600 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(1725974445090323,0),(65,0),(3,0),(5241072767389661,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(8844524891960281,0),(3,0),(7894834425148133,0),(7,0),(3,0),(115,0),(4122764006029117,0),(3,0),(11,0),(5,0),(3,0),(12926026933992227,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_157 : safe 23551352435 23316249600 3 157 22 :=
  scan_sound 23551352435 23316249600 3 157 [(14228929070265211,0),(3,0),(7,0),(17785648226967109,0),(3,0),(8366568568437521,0),(13,0),(3,0),(15604478802040619,0),(5,0),(3,0),(18572635051437557,0),(65,0),(3,0),(5,0),(11,0),(3,0),(18677212550796953,0),(32308258135345639,0),(3,0),(25673421455283251,0),(21981320010481777,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 23551352435 23316249600 3 := block (n:=70) (join z_2_1_2_1_13_61 z_2_1_2_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_61 : safe 23551352435 23316249600 4 61 24 :=
  scan_sound 23551352435 23316249600 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(113029328918048023,0),(478592018391797383,0),(3,0),(507739354979199703,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 23551352435 23316249600 4 := block (n:=24) z_2_1_2_1_14_61 (by decide)
private lemma b_2_1_2_1_15 : barrier 23551352435 23316249600 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 23551352435 23316249600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 23551352435 23316249600 [] := by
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

private lemma row_2_1_2_1 : certified 399175465 388604160 [59] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 70759440005 (by decide)) (takeCase (fun _ => quick 13840606685503 (by decide)) (takeCase (fun _ => quick 482594249028557 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 18761246855 18272491440 [59] := branch (takeCase (fun _ => quick 175116887369 (by decide)) (takeCase (fun _ => quick 398583007675 (by decide)) (takeCase (fun _ => quick 234225842726129 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 881778602185 858815193600 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 41443594302695 40364322195120 [59] := branch (takeCase (fun _ => quick 216808702321961 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [47, 59] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_3_1 : certified 9181035695 8938598400 [59] := branch (takeCase (fun _ => quick 99413878001 (by decide)) (takeCase (fun _ => quick 4702842333379 (by decide)) (takeCase (fun _ => quick 56110843607321 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 431508677665 420300345600 [59] := branch (takeCase (fun _ => quick 679594383583 (by decide)) (takeCase (fun _ => quick 208905064552877 (by decide)) (takeCase (fun _ => quick 3335622064351543 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_3 : certified 20280907850255 19754302464000 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_4 : certified 953202668961985 928452402028800 [59] := branch (takeCase (fun _ => quick 10572495706825087 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [47, 59] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 211163820985 205588465920 [59] := branch (takeCase (fun _ => quick 1583675154487 (by decide)) (takeCase (fun _ => quick 70789695011381 (by decide)) (takeCase (fun _ => quick 865102072616527 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 9924699586295 9666940991280 [59] := branch (takeCase (fun _ => quick 99445560489401 (by decide)) (takeCase (fun _ => quick 6842406194902075 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 466460880555865 454350509683200 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [47, 59] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 4856767882655 4728535418880 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 228268090484785 222339675841920 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [47, 59] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 111705661301065 108756315336960 [59] := branch (takeCase (fun _ => quick 305485177223623 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [47, 59] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [47, 59] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 47, 59] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_61 : safe 19455465055 19277015040 1 61 48 :=
  scan_sound 19455465055 19277015040 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(172667120039,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(473880441481,0),(7,0),(3,0),(115,0),(161473344689,0),(3,0),(11,0),(5,0),(3,0),(557911666159,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_157 : safe 19455465055 19277015040 1 157 31 :=
  scan_sound 19455465055 19277015040 1 157 [(68406314519,0),(3,0),(7,0),(390404421161,0),(3,0),(221019562861,0),(13,0),(3,0),(5296095463,0),(5,0),(3,0),(450191465209,0),(65,0),(3,0),(5,0),(11,0),(3,0),(372008984485,0),(696802105307,0),(3,0),(382284674911,0),(524289220109,0),(3,0),(7,0),(5,0),(3,0),(11,0),(261466614425,0),(3,0),(5,0),(7,0)] (by decide)
private lemma b_2_2_1_1_11 : barrier 19455465055 19277015040 1 := block (n:=79) (join z_2_2_1_1_11_61 z_2_2_1_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_61 : safe 19455465055 19277015040 2 61 48 :=
  scan_sound 19455465055 19277015040 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(3327798856451,0),(7,0),(3,0),(1028766225323,0),(65,0),(3,0),(11,0),(5,0),(3,0),(3052773023603,0),(65084372617835,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_157 : safe 19455465055 19277015040 2 157 31 :=
  scan_sound 19455465055 19277015040 2 157 [(46721633648963,0),(3,0),(7,0),(95,0),(3,0),(60709191821771,0),(13,0),(3,0),(62333005311587,0),(5,0),(3,0),(78679465757603,0),(51312585961907,0),(3,0),(5,0),(11,0),(3,0),(845,0),(1666387760027,0),(3,0),(95,0),(76108561231499,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0)] (by decide)
private lemma b_2_2_1_1_12 : barrier 19455465055 19277015040 2 := block (n:=79) (join z_2_2_1_1_12_61 z_2_2_1_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_61 : safe 19455465055 19277015040 3 61 48 :=
  scan_sound 19455465055 19277015040 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(8335307525362561,0),(7,0),(3,0),(115,0),(10194736028626169,0),(3,0),(11,0),(5,0),(3,0),(8840809832297959,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_157 : safe 19455465055 19277015040 3 157 31 :=
  scan_sound 19455465055 19277015040 3 157 [(10636266921653087,0),(3,0),(7,0),(4799775942044513,0),(3,0),(9927067640434237,0),(13,0),(3,0),(6204475027432783,0),(5,0),(3,0),(5011675601344849,0),(65,0),(3,0),(5,0),(11,0),(3,0),(10958175970428709,0),(3158222016585563,0),(3,0),(3513962326868407,0),(12246329523886109,0),(3,0),(7,0),(5,0),(3,0),(11,0),(6101964419512625,0),(3,0),(5,0),(7,0)] (by decide)
private lemma b_2_2_1_1_13 : barrier 19455465055 19277015040 3 := block (n:=79) (join z_2_2_1_1_13_61 z_2_2_1_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_61 : safe 19455465055 19277015040 4 61 26 :=
  scan_sound 19455465055 19277015040 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma b_2_2_1_1_14 : barrier 19455465055 19277015040 4 := block (n:=26) z_2_2_1_1_14_61 (by decide)
private lemma b_2_2_1_1_15 : barrier 19455465055 19277015040 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16 : barrier 19455465055 19277015040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1 : certified 19455465055 19277015040 [] := by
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

private lemma row_2_2_1_1 : certified 329753645 321283584 [59] := branch (takeCase row_2_2_1_1_1 (takeCase (fun _ => quick 687649041313 (by decide)) (takeCase (fun _ => quick 10269025562579 (by decide)) (takeCase (fun _ => quick 996227095023433 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 15498421315 15107021856 [59] := branch (takeCase (fun _ => quick 34768780501 (by decide)) (takeCase (fun _ => quick 8600069454479 (by decide)) (takeCase (fun _ => quick 456538880156317 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 728425801805 710036720640 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 34236012684835 33371732563488 [59] := branch (takeCase (fun _ => quick 380219496962869 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [47, 59] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_2_2_2_1 : certified 7584333835 7402909248 [59] := branch (takeCase (fun _ => quick 1805650333 (by decide)) (takeCase (fun _ => quick 22317417999239 (by decide)) (takeCase (fun _ => quick 123577477027237 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 356463690245 348090961932 [59] := branch (takeCase (fun _ => quick 2707967492963 (by decide)) (takeCase (fun _ => quick 847458594960541 (by decide)) (takeCase (fun _ => quick 11856589325483531 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_3 : certified 16753793441515 16360429438080 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_4 : certified 787428291751205 768940337817036 [59] := branch (takeCase (fun _ => quick 1794664250152931 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [47, 59] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 174439678205 170280299520 [59] := branch (takeCase (fun _ => quick 747041886059 (by decide)) (takeCase (fun _ => quick 17272734663313 (by decide)) (takeCase (fun _ => quick 1318032542400419 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 8198664875635 8006721583680 [59] := branch (takeCase (fun _ => quick 28558676842117 (by decide)) (takeCase (fun _ => quick 3637706958688703 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 385337249154845 376319461939200 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [47, 59] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 4012112598715 3916460275776 [59] := branch (takeCase (fun _ => quick 27811825153741 (by decide)) (takeCase (fun _ => quick 3745204836652631 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 188569292139605 184155225883884 [59] := branch (takeCase (fun _ => quick 365759997205811 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [47, 59] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 92278589770445 90078599729664 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [47, 59] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [47, 59] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 47, 59] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 6265319255 6105231360 [59] := branch (takeCase (fun _ => quick 35176072409 (by decide)) (takeCase (fun _ => quick 2109260333563 (by decide)) (takeCase (fun _ => quick 137654473914689 (by decide)) (takeCase (fun _ => quick 4902198766727347 (by decide)) (capEnd (by decide))))))

private lemma row_2_3_1_2 : certified 294470004985 287073066240 [59] := branch (takeCase (fun _ => quick 745749026167 (by decide)) (takeCase (fun _ => quick 92949382339829 (by decide)) (takeCase (fun _ => quick 7980827730885007 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_3 : certified 13840090234295 13492561305600 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 650484241011865 634150508555520 [59] := branch (takeCase (fun _ => quick 1966884961683223 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [47, 59] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 144102342865 140674705920 [59] := branch (takeCase (fun _ => quick 1465324974223 (by decide)) (takeCase (fun _ => quick 65566373663165 (by decide)) (takeCase (fun _ => quick 5508217500610663 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 6772810114655 6614641901280 [59] := branch (takeCase (fun _ => quick 16089793423649 (by decide)) (takeCase (fun _ => quick 2690100020632435 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 318322075388785 310891100083200 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [47, 59] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 3314353885895 3235772620800 [59] := branch (takeCase (fun _ => quick 7691134586441 (by decide)) (takeCase (fun _ => quick 1451917330319179 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 155774632637065 152148725107200 [59] := branch (takeCase (fun _ => quick 825853640829703 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [47, 59] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 76230139375585 74423024663040 [59] := branch (takeCase (fun _ => quick 39190345812127 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [47, 59] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [47, 59] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 47, 59] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 119041065845 116000239104 [59] := branch (takeCase (fun _ => quick 154157632739 (by decide)) (takeCase (fun _ => quick 229500238432633 (by decide)) (takeCase (fun _ => quick 1359612154438619 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 5594930094715 5454427909536 [59] := branch (takeCase (fun _ => quick 48120549343501 (by decide)) (takeCase (fun _ => quick 9563537103115895 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 262961714451605 256360528419840 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [47, 59] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 2737944514435 2672838842688 [59] := branch (takeCase (fun _ => quick 715312662037 (by decide)) (takeCase (fun _ => quick 5566357572077615 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 128683392178445 125679109748892 [59] := branch (takeCase (fun _ => quick 495599349090779 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [47, 59] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 62972723832005 61480126725120 [59] := branch (takeCase (fun _ => quick 667145953893299 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [47, 59] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4_1 : certified 1448372648136115 1414047748021056 [59] := branch (takeCase (fun _ => quick 8238497093615557 (by decide)) (capEnd (by decide)))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [47, 59] := branch (takeCase row_2_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [47, 59] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 47, 59] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 2261780251055 2204005386240 [59] := branch (takeCase (fun _ => quick 2102884657649 (by decide)) (takeCase (fun _ => quick 414104748947395 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 106303671799585 103634169932160 [59] := branch (takeCase (fun _ => quick 482358495393247 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [47, 59] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 52020945774265 50783957441280 [59] := branch (takeCase (fun _ => quick 48483721943863 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [47, 59] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_3_1 : certified 1196481752808095 1168122854707200 [59] := branch (takeCase (fun _ => quick 9543055652301281 (by decide)) (capEnd (by decide)))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [47, 59] := branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [47, 59] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 47, 59] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 42973824770045 41876103181824 [59] := branch (takeCase (fun _ => quick 21681792714347 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [47, 59] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_2_1 : certified 988397969711035 964895210814528 [59] := branch (takeCase (fun _ => quick 1977312686808013 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [47, 59] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [47, 59] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 47, 59] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 816502670630855 795645961297920 [59] := branch (takeCase (fun _ => quick 7096575311178569 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [47, 59] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [47, 59] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 47, 59] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [47, 59] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 47, 59] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [47, 59] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 47, 59] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 47, 59] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 47, 59] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_61 : safe 13311633985 13160448000 1 61 48 :=
  scan_sound 13311633985 13160448000 1 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(187858219597,0),(7,0),(3,0),(5,0),(108706178789,0),(3,0),(234337604833,0),(65,0),(3,0),(125261202319,0),(103886218937,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(172104097979,0),(3,0),(9968433943,0),(7,0),(3,0),(115,0),(78245630447,0),(3,0),(11,0),(5,0),(3,0),(169445314417,0),(95,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_157 : safe 13311633985 13160448000 1 157 10 :=
  scan_sound 13311633985 13160448000 1 157 [(381034909769,0),(3,0),(7,0),(379991907191,0),(3,0),(339179141299,0),(13,0),(3,0),(301672953721,0),(5,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 13311633985 13160448000 1 := block (n:=58) (join z_3_1_1_1_11_61 z_3_1_1_1_11_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_61 : safe 13311633985 13160448000 2 61 48 :=
  scan_sound 13311633985 13160448000 2 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(20246872285973,0),(7,0),(3,0),(5,0),(22857318450437,0),(3,0),(7561577264333,0),(23727094169237,0),(3,0),(65,0),(22393708906493,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(34569002369477,0),(3,0),(25767710879453,0),(7,0),(3,0),(20622381506357,0),(65,0),(3,0),(11,0),(5,0),(3,0),(48938925543533,0),(1602423228533,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_157 : safe 13311633985 13160448000 2 157 10 :=
  scan_sound 13311633985 13160448000 2 157 [(56055138857117,0),(3,0),(7,0),(95,0),(3,0),(49608188370197,0),(13,0),(3,0),(30879152017277,0),(5,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 13311633985 13160448000 2 := block (n:=58) (join z_3_1_1_1_12_61 z_3_1_1_1_12_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_61 : safe 13311633985 13160448000 3 61 48 :=
  scan_sound 13311633985 13160448000 3 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(1376081501520157,0),(7,0),(3,0),(5,0),(1156014568970021,0),(3,0),(1831725692713033,0),(65,0),(3,0),(2701218528042631,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4803038193720251,0),(3,0),(2508316406936863,0),(7,0),(3,0),(115,0),(5960125297559207,0),(3,0),(11,0),(5,0),(3,0),(931454346257017,0),(1235,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_157 : safe 13311633985 13160448000 3 157 10 :=
  scan_sound 13311633985 13160448000 3 157 [(8734941816647681,0),(3,0),(7,0),(3319180612127039,0),(3,0),(9130251468165091,0),(13,0),(3,0),(5073203736876049,0),(5,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 13311633985 13160448000 3 := block (n:=58) (join z_3_1_1_1_13_61 z_3_1_1_1_13_157) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_61 : safe 13311633985 13160448000 4 61 30 :=
  scan_sound 13311633985 13160448000 4 61 [(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(83881643822157413,0),(7,0),(3,0),(5,0),(7283710871969093,0),(3,0),(65013572079398933,0),(105044691002357093,0),(3,0),(222671921929531733,0),(295062918058574453,0),(3,0),(158471004208117253,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 13311633985 13160448000 4 := block (n:=30) z_3_1_1_1_14_61 (by decide)
private lemma b_3_1_1_1_15 : barrier 13311633985 13160448000 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 13311633985 13160448000 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 13311633985 13160448000 [] := by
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

private lemma row_3_1_1_1 : certified 225620915 219340800 [59] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 109405660927 (by decide)) (takeCase (fun _ => quick 5594655124493 (by decide)) (takeCase (fun _ => quick 499577387346007 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 10604183005 10313587200 [59] := branch (takeCase (fun _ => quick 121626052939 (by decide)) (takeCase (fun _ => quick 6360685138481 (by decide)) (takeCase (fun _ => quick 181159020735619 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 498396601235 484743168000 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 23424640258045 22782933465600 [59] := branch (takeCase (fun _ => quick 25889994520171 (by decide)) (takeCase (fun _ => quick 10408146202250129 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 1100958092128115 1070797877452800 [59] := branch (takeCase (fun _ => quick 11693940040553093 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [47, 59] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 5189281045 5053977600 [59] := branch (takeCase (fun _ => quick 1412253571 (by decide)) (takeCase (fun _ => quick 3097992280409 (by decide)) (takeCase (fun _ => quick 30079097268091 (by decide)) (takeCase (fun _ => quick 1827097069901249 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_2_2 : certified 243896209115 237642238400 [59] := branch (takeCase (fun _ => quick 1542460998893 (by decide)) (takeCase (fun _ => quick 131128130147127 (by decide)) (takeCase (fun _ => quick 3573304649793653 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_3 : certified 11463121828405 11169290496000 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 538766725935035 524956758603200 [59] := branch (takeCase (fun _ => quick 648458131056077 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [47, 59] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 119353464035 116250624000 [59] := branch (takeCase (fun _ => quick 1134744738677 (by decide)) (takeCase (fun _ => quick 1255824345103 (by decide)) (takeCase (fun _ => quick 3281109634387517 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 5609612809645 5466201216000 [59] := branch (takeCase (fun _ => quick 23252007547291 (by decide)) (takeCase (fun _ => quick 3496113162185249 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 263651802053315 256913879040000 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [47, 59] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 2745129672805 2673773491200 [59] := branch (takeCase (fun _ => quick 4954316758099 (by decide)) (takeCase (fun _ => quick 1284184083806921 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 129021094621835 125723057700800 [59] := branch (takeCase (fun _ => quick 264183209849117 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [47, 59] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 63137982474515 61496799436800 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [47, 59] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6_1 : certified 1452173596913845 1414426396185600 [59] := branch (takeCase (fun _ => quick 16364100952810531 (by decide)) (capEnd (by decide)))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [47, 59] := branch (takeCase row_3_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [47, 59] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 47, 59] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 4286797385 4178442240 [59] := branch (takeCase (fun _ => quick 37373229767 (by decide)) (takeCase (fun _ => quick 432117803749 (by decide)) (takeCase (fun _ => quick 29405186418527 (by decide)) (takeCase (fun _ => quick 141554685218605 (by decide)) (capEnd (by decide))))))

private lemma row_3_2_1_2 : certified 201479477095 196473836160 [59] := branch (takeCase (fun _ => quick 1989867035881 (by decide)) (takeCase (fun _ => quick 126829948261547 (by decide)) (takeCase (fun _ => quick 3433262838770641 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 9469535423465 9234357350400 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 445068164902855 434014882519680 [59] := branch (takeCase (fun _ => quick 4392233460992329 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [47, 59] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 98596339855 96278273280 [59] := branch (takeCase (fun _ => quick 604955648209 (by decide)) (takeCase (fun _ => quick 36558138756707 (by decide)) (takeCase (fun _ => quick 3809409007917049 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 4634027973185 4527084641520 [59] := branch (takeCase (fun _ => quick 33798863540927 (by decide)) (takeCase (fun _ => quick 591073505894077 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 217799314739695 212774983948800 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [47, 59] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 2267715816665 2214574387200 [59] := branch (takeCase (fun _ => quick 78078768983 (by decide)) (takeCase (fun _ => quick 249002061840277 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 106582643383255 104131133164800 [59] := branch (takeCase (fun _ => quick 620400540243289 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [47, 59] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 52157463783295 50935385007360 [59] := branch (takeCase (fun _ => quick 34794649026241 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [47, 59] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_5_1 : certified 1199621667015785 1171514029271040 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [47, 59] := branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [47, 59] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 47, 59] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 81449150315 79401369600 [59] := branch (takeCase (fun _ => quick 429286758653 (by decide)) (takeCase (fun _ => quick 32816460279847 (by decide)) (takeCase (fun _ => quick 79859607575813 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 3828110064805 3733518566400 [59] := branch (takeCase (fun _ => quick 34559710577299 (by decide)) (takeCase (fun _ => quick 1850398663513481 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 179921173045835 175477026816000 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [47, 59] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1873330457245 1829539891200 [59] := branch (takeCase (fun _ => quick 8556037990411 (by decide)) (takeCase (fun _ => quick 344625672700529 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 88046531490515 86026490300800 [59] := branch (takeCase (fun _ => quick 343931179408613 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [47, 59] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 43086600516635 42082725888000 [59] := branch (takeCase (fun _ => quick 281373448666157 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [47, 59] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_4_1 : certified 990991811882605 967906003814400 [59] := branch (takeCase (fun _ => quick 11482367333895259 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [47, 59] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [47, 59] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 47, 59] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1547533855985 1508636989440 [59] := branch (takeCase (fun _ => quick 3582266647727 (by decide)) (takeCase (fun _ => quick 365217350136349 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 72734091231295 70937368440960 [59] := branch (takeCase (fun _ => quick 300648064590721 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [47, 59] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_2_1 : certified 35593278687655 34761510631680 [59] := branch (takeCase (fun _ => quick 110810994253609 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [47, 59] := branch (takeCase row_3_4_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_3_1 : certified 818645409816065 799577604403200 [59] := branch (takeCase (fun _ => quick 5555224539290303 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [47, 59] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [47, 59] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 47, 59] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 29403143263715 28664113766400 [59] := branch (takeCase (fun _ => quick 273814181958773 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1_2 : certified 1381947733394605 1347810516057600 [59] := branch (takeCase (fun _ => quick 122311913007259 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [47, 59] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 676272295065445 660468954700800 [59] := branch (takeCase (fun _ => quick 7839700554292051 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [47, 59] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [47, 59] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 47, 59] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 558659722010585 544618172528640 [59] := branch (takeCase (fun _ => quick 4715026551011927 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [47, 59] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [47, 59] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 47, 59] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [47, 59] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 47, 59] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [47, 59] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 47, 59] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9_1 : certified 81528660282353245 77823667699008000 [47, 59] := branch (capEnd (by decide))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 47, 59] := branch (takeCase row_3_9_1 (capEnd (by decide)))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 47, 59] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 47, 59] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 2933071895 2851522560 [59] := branch (takeCase (fun _ => quick 22458345881 (by decide)) (takeCase (fun _ => quick 1139781401659 (by decide)) (takeCase (fun _ => quick 64087858846721 (by decide)) (takeCase (fun _ => quick 4128517537955059 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 137854379065 134080967040 [59] := branch (takeCase (fun _ => quick 111338360503 (by decide)) (takeCase (fun _ => quick 86015509214645 (by decide)) (takeCase (fun _ => quick 3969320038207183 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 6479155816055 6301864857600 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 304520323354585 296187707713920 [59] := branch (takeCase (fun _ => quick 1690432233556567 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [47, 59] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 67460653585 65703832320 [59] := branch (takeCase (fun _ => quick 785579081167 (by decide)) (takeCase (fun _ => quick 6513985251965 (by decide)) (takeCase (fun _ => quick 1981895455773607 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 3170650718495 3089448948880 [59] := branch (takeCase (fun _ => quick 2257984005281 (by decide)) (takeCase (fun _ => quick 22146158139363 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 149020583769265 145205469427200 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [47, 59] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1551595032455 1511306956800 [59] := branch (takeCase (fun _ => quick 2458259736329 (by decide)) (takeCase (fun _ => quick 542867262780811 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 72924966525385 71062912531200 [59] := branch (takeCase (fun _ => quick 173322038222407 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [47, 59] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 35686685746465 34760178819840 [59] := branch (takeCase (fun _ => quick 114916431909343 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [47, 59] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_5_1 : certified 820793772168695 799484231669760 [59] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [47, 59] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [47, 59] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 47, 59] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 55728366005 54321504768 [59] := branch (takeCase (fun _ => quick 438185354531 (by decide)) (takeCase (fun _ => quick 133317003088441 (by decide)) (takeCase (fun _ => quick 926770189717019 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 2619233202235 2554242422112 [59] := branch (takeCase (fun _ => quick 26816407807309 (by decide)) (takeCase (fun _ => quick 2775747137622359 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 123103960505045 120050525537280 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [47, 59] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 1281752418115 1251658005696 [59] := branch (takeCase (fun _ => quick 13617141263317 (by decide)) (takeCase (fun _ => quick 2546103182590127 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 60242363651405 58854002476164 [59] := branch (takeCase (fun _ => quick 516512102939915 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [47, 59] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_3_1 : certified 29480305616645 28790397527040 [59] := branch (takeCase (fun _ => quick 107320816564211 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3_2 : certified 1385574363982315 1353748483719360 [59] := branch (takeCase (fun _ => quick 10022260603513213 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [47, 59] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 678047029182835 662181406517952 [59] := branch (takeCase (fun _ => quick 4557070382323333 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [47, 59] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [47, 59] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 47, 59] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 1058838954095 1032251166720 [59] := branch (takeCase (fun _ => quick 10181656531121 (by decide)) (takeCase (fun _ => quick 266542359654403 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 49765430842465 48537310068480 [59] := branch (takeCase (fun _ => quick 222738136488223 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [47, 59] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_2_1 : certified 24353295944185 23784787299840 [59] := branch (takeCase (fun _ => quick 250494305735287 (by decide)) (takeCase (fun _ => quick 5728800524083445 (by decide)) (capEnd (by decide))))

private lemma row_4_3_2_2 : certified 1144604909376695 1118380519494560 [59] := branch (takeCase (fun _ => quick 4555308870608441 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [47, 59] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 560125806716255 547093118361600 [59] := branch (takeCase (fun _ => quick 1395700877411489 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [47, 59] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [47, 59] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 47, 59] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 20117940127805 19612914743808 [59] := branch (takeCase (fun _ => quick 11314451840171 (by decide)) (takeCase (fun _ => quick 54729199307256913 (by decide)) (capEnd (by decide))))

private lemma row_4_4_1_2 : certified 945543186006835 922215595349472 [59] := branch (takeCase (fun _ => quick 492441433875781 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [47, 59] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 462712622939515 451914243888576 [59] := branch (takeCase (fun _ => quick 4541308063592077 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [47, 59] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [47, 59] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 47, 59] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 382240862428295 372645522708480 [59] := branch (takeCase (fun _ => quick 2303456121439241 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [47, 59] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [47, 59] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 47, 59] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [47, 59] := branch (capEnd (by decide))

private lemma row_4_6_3 : certified 81742615069506235 78177926859161280 [47, 59] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 47, 59] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (takeCase row_4_6_3 (capEnd (by decide)))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [47, 59] := branch (capEnd (by decide))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [47, 59] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 47, 59] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [47, 59] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 47, 59] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 47, 59] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 47, 59] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 38129934635 37069885440 [59] := branch (takeCase (fun _ => quick 327604502717 (by decide)) (takeCase (fun _ => quick 5930325597031 (by decide)) (takeCase (fun _ => quick 477629626145477 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 1792106927845 1743056904960 [59] := branch (takeCase (fun _ => quick 4117389627091 (by decide)) (takeCase (fun _ => quick 664617617115209 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 84229025608715 81924446822400 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [47, 59] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_2_1 : certified 876988496605 854151943680 [59] := branch (takeCase (fun _ => quick 6713416666699 (by decide)) (takeCase (fun _ => quick 288944542620977 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 41218459340435 40162936185120 [59] := branch (takeCase (fun _ => quick 265275236659877 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [47, 59] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_3_1 : certified 20170735421915 19647039283200 [59] := branch (takeCase (fun _ => quick 28846175741933 (by decide)) (takeCase (fun _ => quick 3728964173118967 (by decide)) (capEnd (by decide))))

private lemma row_5_1_3_2 : certified 948024564830005 923820159628800 [59] := branch (takeCase (fun _ => quick 5152945294911139 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [47, 59] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 463926914704045 451883448092160 [59] := branch (takeCase (fun _ => quick 4313190215384731 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [47, 59] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [47, 59] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 47, 59] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 724468758065 706181317632 [59] := branch (takeCase (fun _ => quick 7578328344047 (by decide)) (takeCase (fun _ => quick 1155093975817693 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 34050031629055 33205234039488 [59] := branch (takeCase (fun _ => quick 152027787155521 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [47, 59] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 16662781435495 16271594527104 [59] := branch (takeCase (fun _ => quick 156932875605481 (by decide)) (takeCase (fun _ => quick 1694629920328619 (by decide)) (capEnd (by decide))))

private lemma row_5_2_2_2 : certified 783150727468265 765103934326536 [59] := branch (takeCase (fun _ => quick 2061003296754215 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [47, 59] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 383243973016385 374276098344960 [59] := branch (takeCase (fun _ => quick 77211023751167 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [47, 59] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [47, 59] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 47, 59] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 13764906403235 13419298529280 [59] := branch (takeCase (fun _ => quick 20368601777717 (by decide)) (takeCase (fun _ => quick 1080166615243855 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 646950600952045 630986599595520 [59] := branch (takeCase (fun _ => quick 2086349124086491 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [47, 59] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 316592847274405 309203003612160 [59] := branch (takeCase (fun _ => quick 526280301191059 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [47, 59] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [47, 59] := branch (capEnd (by decide))

private lemma row_5_3_5 : certified 81957131335908205 78382961415682560 [47, 59] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 47, 59] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (takeCase row_5_3_5 (capEnd (by decide)))))))

private lemma row_5_4_1_1 : certified 261533221661465 254968525550592 [59] := branch (takeCase (fun _ => quick 2736458488080791 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [47, 59] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [47, 59] := branch (capEnd (by decide))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [47, 59] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 47, 59] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [47, 59] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [47, 59] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 47, 59] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [47, 59] := branch (capEnd (by decide))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [47, 59] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 47, 59] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [47, 59] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 47, 59] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 47, 59] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 47, 59] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 495689150255 481908602880 [59] := branch (takeCase (fun _ => quick 4883599378289 (by decide)) (takeCase (fun _ => quick 19226796318787 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 23297390061985 22659744097920 [59] := branch (takeCase (fun _ => quick 88595655245407 (by decide)) (takeCase (fun _ => quick 2912549017285421 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_3 : certified 1094977332913295 1065018012364800 [59] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [47, 59] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 11400850455865 11103977391360 [59] := branch (takeCase (fun _ => quick 67941441660343 (by decide)) (takeCase (fun _ => quick 4535263104463541 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 535839971425655 522118270256240 [59] := branch (takeCase (fun _ => quick 46215854411129 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [47, 59] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 262219560484895 255411559526400 [59] := branch (takeCase (fun _ => quick 1511380284108641 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [47, 59] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [47, 59] := branch (capEnd (by decide))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [47, 59] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 47, 59] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 9418093854845 9180358884864 [59] := branch (takeCase (fun _ => quick 104334071601899 (by decide)) (takeCase (fun _ => quick 32095525039063825 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 442650411177715 431668125065376 [59] := branch (takeCase (fun _ => quick 3923844563675269 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [47, 59] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 216616158661435 211530769305408 [59] := branch (takeCase (fun _ => quick 2319982433160781 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [47, 59] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [47, 59] := branch (capEnd (by decide))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [47, 59] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 47, 59] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 178943783242055 174450914242560 [59] := branch (takeCase (fun _ => quick 1520596696214729 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [47, 59] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [47, 59] := branch (capEnd (by decide))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [47, 59] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 47, 59] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [47, 59] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 47, 59] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [47, 59] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 47, 59] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [47, 59] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 47, 59] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 47, 59] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 47, 59] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 6443958953315 6264811929600 [59] := branch (takeCase (fun _ => quick 59205226891253 (by decide)) (takeCase (fun _ => quick 1421480564344207 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 302866070805805 294576677606400 [59] := branch (takeCase (fun _ => quick 1798827504393499 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [47, 59] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 148211055926245 144351708211200 [59] := branch (takeCase (fun _ => quick 1301569274745811 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [47, 59] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [47, 59] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 47, 59] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 122435220112985 119344667258880 [59] := branch (takeCase (fun _ => quick 1339103694907607 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [47, 59] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [47, 59] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 47, 59] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [47, 59] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 47, 59] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [47, 59] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 47, 59] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [47, 59] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 47, 59] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 47, 59] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 47, 59] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 83771466393095 81442555176960 [59] := branch (takeCase (fun _ => quick 125859689735561 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [47, 59] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [47, 59] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 47, 59] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [47, 59] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 47, 59] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [47, 59] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 47, 59] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [47, 59] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 47, 59] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 47, 59] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 47, 59] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 1089029063110235 1058753217392640 [59] := branch (takeCase (fun _ => quick 1450937168478317 (by decide)) (capEnd (by decide)))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [47, 59] := branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [47, 59] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 47, 59] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [47, 59] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 47, 59] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [47, 59] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 47, 59] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 47, 59] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 47, 59] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [47, 59] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [47, 59] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 47, 59] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [47, 59] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 47, 59] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 47, 59] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 47, 59] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [47, 59] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 47, 59] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2_1 : certified 74401538758446055 71012563453319040 [47, 59] := branch (capEnd (by decide))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 47, 59] := branch (takeCase row_11_2_1 (capEnd (by decide)))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 47, 59] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 47, 59] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [47, 59] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 47, 59] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 47, 59] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 47, 59] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 47, 59] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 47, 59] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 47, 59] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 47, 59] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def start : Finset ℕ := {1,3,5,13,15,19,23,39,47}
private lemma initial : band start 50 := by
  intro i lo hi
  change i+50 ≤ 165 at hi
  have u : i ≤ 115 := by omega
  interval_cases i
  · exact ⟨{3,47},by decide,by decide⟩
  · exact ⟨{1,3,47},by decide,by decide⟩
  · exact ⟨{5,47},by decide,by decide⟩
  · exact ⟨{1,5,47},by decide,by decide⟩
  · exact ⟨{15,39},by decide,by decide⟩
  · exact ⟨{1,15,39},by decide,by decide⟩
  · exact ⟨{1,3,5,47},by decide,by decide⟩
  · exact ⟨{3,15,39},by decide,by decide⟩
  · exact ⟨{19,39},by decide,by decide⟩
  · exact ⟨{1,19,39},by decide,by decide⟩
  · exact ⟨{13,47},by decide,by decide⟩
  · exact ⟨{1,13,47},by decide,by decide⟩
  · exact ⟨{15,47},by decide,by decide⟩
  · exact ⟨{1,15,47},by decide,by decide⟩
  · exact ⟨{1,3,13,47},by decide,by decide⟩
  · exact ⟨{3,15,47},by decide,by decide⟩
  · exact ⟨{19,47},by decide,by decide⟩
  · exact ⟨{1,19,47},by decide,by decide⟩
  · exact ⟨{1,5,15,47},by decide,by decide⟩
  · exact ⟨{3,19,47},by decide,by decide⟩
  · exact ⟨{23,47},by decide,by decide⟩
  · exact ⟨{1,23,47},by decide,by decide⟩
  · exact ⟨{1,5,19,47},by decide,by decide⟩
  · exact ⟨{3,23,47},by decide,by decide⟩
  · exact ⟨{1,3,23,47},by decide,by decide⟩
  · exact ⟨{5,23,47},by decide,by decide⟩
  · exact ⟨{1,5,23,47},by decide,by decide⟩
  · exact ⟨{15,23,39},by decide,by decide⟩
  · exact ⟨{1,15,23,39},by decide,by decide⟩
  · exact ⟨{13,19,47},by decide,by decide⟩
  · exact ⟨{1,13,19,47},by decide,by decide⟩
  · exact ⟨{15,19,47},by decide,by decide⟩
  · exact ⟨{1,15,19,47},by decide,by decide⟩
  · exact ⟨{13,23,47},by decide,by decide⟩
  · exact ⟨{1,13,23,47},by decide,by decide⟩
  · exact ⟨{15,23,47},by decide,by decide⟩
  · exact ⟨{39,47},by decide,by decide⟩
  · exact ⟨{1,39,47},by decide,by decide⟩
  · exact ⟨{3,15,23,47},by decide,by decide⟩
  · exact ⟨{3,39,47},by decide,by decide⟩
  · exact ⟨{1,3,39,47},by decide,by decide⟩
  · exact ⟨{5,39,47},by decide,by decide⟩
  · exact ⟨{1,5,39,47},by decide,by decide⟩
  · exact ⟨{1,3,19,23,47},by decide,by decide⟩
  · exact ⟨{3,5,39,47},by decide,by decide⟩
  · exact ⟨{1,3,5,39,47},by decide,by decide⟩
  · exact ⟨{15,19,23,39},by decide,by decide⟩
  · exact ⟨{1,15,19,23,39},by decide,by decide⟩
  · exact ⟨{13,15,23,47},by decide,by decide⟩
  · exact ⟨{13,39,47},by decide,by decide⟩
  · exact ⟨{1,13,39,47},by decide,by decide⟩
  · exact ⟨{15,39,47},by decide,by decide⟩
  · exact ⟨{1,15,39,47},by decide,by decide⟩
  · exact ⟨{1,3,13,39,47},by decide,by decide⟩
  · exact ⟨{3,15,39,47},by decide,by decide⟩
  · exact ⟨{19,39,47},by decide,by decide⟩
  · exact ⟨{1,19,39,47},by decide,by decide⟩
  · exact ⟨{1,5,15,39,47},by decide,by decide⟩
  · exact ⟨{3,19,39,47},by decide,by decide⟩
  · exact ⟨{23,39,47},by decide,by decide⟩
  · exact ⟨{1,23,39,47},by decide,by decide⟩
  · exact ⟨{1,5,19,39,47},by decide,by decide⟩
  · exact ⟨{3,23,39,47},by decide,by decide⟩
  · exact ⟨{1,3,23,39,47},by decide,by decide⟩
  · exact ⟨{5,23,39,47},by decide,by decide⟩
  · exact ⟨{1,5,23,39,47},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 47, 57, 59, 65, 69, 95, 115, 141, 177, 195, 235, 247, 285, 295, 299, 345, 437, 611, 705, 741, 767, 885, 893, 897, 1081, 1121, 1235, 1311, 1357, 1495, 1833, 2185, 2301, 2679, 2773, 3055, 3243, 3363, 3705, 3835, 4071, 4465, 4485, 5405, 5605, 5681, 6555, 6785, 8319, 9165, 11505, 11609, 13395, 13865, 14053, 14573, 16215, 16815, 17043, 17641, 20355, 20539, 25783, 28405, 34827, 36049, 41595, 42159, 43719, 52687, 52923, 58045, 61617, 63779, 70265, 72865, 77349, 85215, 88205, 102695, 108147, 128915, 158061, 174135, 180245, 191337, 210795, 218595, 263435, 264615, 267007, 308085, 318895, 335179, 386745, 540735, 684931, 790305, 801021, 829127, 956685, 1005537, 1211801, 1335035, 1675895, 2054793, 2487381, 3424655, 3635403, 4005105, 4145635, 5027685, 6059005, 10273965, 12436905, 15753413, 18177015, 47260239, 78767065]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 236301195 47 50 228185205 0 0 coinsK := by decide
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
    let n := 15*13^d*19^e*23^f*47^g*59^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*47^g*59^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 47 g*geomSum 59 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 236301195 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 47)) (Nat.le_self_pow hh.ne' 59))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 61^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 61^8 ≤ m := by
      rw [show 61^8=61^7*61 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 236301195*61^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 61 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 61) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=47) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=59) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*47^g*59^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*47^g) (59^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (47^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 47),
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
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 236301195 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*47^(g-1)*59^(h-1)*m
  have en : 3*N*m = 236301195*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 59) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (47260239*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 236301195*M = 47260239*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (47260239*M) := (show Odd 47260239 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 47 by decide).pow).mul (show Odd 59 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (47, 1, false), (59, 1, false)] 61 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*47^e5*59^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := caseK
