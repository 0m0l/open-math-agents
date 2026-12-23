import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private lemma z_1_1_1_1_11_69 : safe 89447345 87736320 1 69 18 :=
  scan_sound 89447345 87736320 1 69 [(3,0),(1033228355,42),(266012653,39),(3,0),(7,0),(79221211,33),(3,0),(120222839,30),(5,0),(3,0),(618425501,26),(7,0),(3,0),(5,0),(814530229,22),(3,0),(1247534705,21),(65,0)] (by decide)
private lemma b_1_1_1_1_11 : barrier 89447345 87736320 1 := block (n:=18) z_1_1_1_1_11_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_69 : safe 89447345 87736320 2 69 18 :=
  scan_sound 89447345 87736320 2 69 [(3,0),(5600266789,0),(14508741253,0),(3,0),(7,0),(22182299317,0),(3,0),(95,0),(5,0),(3,0),(101473904101,0),(7,0),(3,0),(5,0),(156776558293,0),(3,0),(27731121949,0),(63498041701,0)] (by decide)
private lemma b_1_1_1_1_12 : barrier 89447345 87736320 2 := block (n:=18) z_1_1_1_1_12_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_69 : safe 89447345 87736320 3 69 18 :=
  scan_sound 89447345 87736320 3 69 [(3,0),(1068471231539,0),(65,0),(3,0),(7,0),(5717815321531,0),(3,0),(65,0),(5,0),(3,0),(1099595333741,0),(7,0),(3,0),(5,0),(4567875097333,0),(3,0),(8197409449049,0),(65,0)] (by decide)
private lemma b_1_1_1_1_13 : barrier 89447345 87736320 3 := block (n:=18) z_1_1_1_1_13_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_69 : safe 89447345 87736320 4 69 18 :=
  scan_sound 89447345 87736320 4 69 [(3,0),(412911525232309,0),(168229800009589,0),(3,0),(7,0),(424459284037333,0),(3,0),(613852996441669,0),(5,0),(3,0),(262843217600053,0),(7,0),(3,0),(5,0),(620222994787093,0),(3,0),(135418385072869,0),(989014957241653,0)] (by decide)
private lemma b_1_1_1_1_14 : barrier 89447345 87736320 4 := block (n:=18) z_1_1_1_1_14_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_69 : safe 89447345 87736320 5 69 18 :=
  scan_sound 89447345 87736320 5 69 [(3,0),(5835406382949155,0),(10556697080217037,0),(3,0),(7,0),(21468767696896411,0),(3,0),(95,0),(5,0),(3,0),(48324466856423741,0),(7,0),(3,0),(5,0),(335,0),(3,0),(65,0),(1235,0)] (by decide)
private lemma b_1_1_1_1_15 : barrier 89447345 87736320 5 := block (n:=18) z_1_1_1_1_15_69 (by decide)
private lemma b_1_1_1_1_16 : barrier 89447345 87736320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1 : certified 89447345 87736320 [] := by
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
private lemma z_1_1_1_1_21_69 : safe 5992972115 5879623680 1 69 19 :=
  scan_sound 5992972115 5879623680 1 69 [(3,0),(27890151425,0),(64562326543,0),(3,0),(7,0),(535149193,0),(3,0),(84212531645,0),(5,0),(3,0),(37470405023,0),(7,0),(3,0),(5,0),(46090817959,0),(3,0),(80032179515,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_1_1_21 : barrier 5992972115 5879623680 1 := block (n:=19) z_1_1_1_1_21_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_69 : safe 5992972115 5879623680 2 69 19 :=
  scan_sound 5992972115 5879623680 2 69 [(3,0),(2999944948087,0),(1459562670487,0),(3,0),(7,0),(2740566354343,0),(3,0),(95,0),(5,0),(3,0),(9199112082103,0),(7,0),(3,0),(5,0),(6905856777991,0),(3,0),(4669353313567,0),(4157098772791,0),(3,0)] (by decide)
private lemma b_1_1_1_1_22 : barrier 5992972115 5879623680 2 := block (n:=19) z_1_1_1_1_22_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_69 : safe 5992972115 5879623680 3 69 19 :=
  scan_sound 5992972115 5879623680 3 69 [(3,0),(243581946447185,0),(65,0),(3,0),(7,0),(19952682513193,0),(3,0),(65,0),(5,0),(3,0),(640667405502863,0),(7,0),(3,0),(5,0),(459109502232679,0),(3,0),(493901182164275,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_1_1_23 : barrier 5992972115 5879623680 3 := block (n:=19) z_1_1_1_1_23_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_69 : safe 5992972115 5879623680 4 69 19 :=
  scan_sound 5992972115 5879623680 4 69 [(3,0),(16791283996770727,0),(3239724438725095,0),(3,0),(7,0),(45966227901017863,0),(3,0),(55350628061965015,0),(5,0),(3,0),(41022516459793447,0),(7,0),(3,0),(5,0),(12255528164646343,0),(3,0),(86964424815096247,0),(48177033951910183,0),(3,0)] (by decide)
private lemma b_1_1_1_1_24 : barrier 5992972115 5879623680 4 := block (n:=19) z_1_1_1_1_24_69 (by decide)
private lemma b_1_1_1_1_25 : barrier 5992972115 5879623680 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_1_26 : barrier 5992972115 5879623680 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2 : certified 5992972115 5879623680 [] := by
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

private lemma row_1_1_1_1 : certified 1335035 1290240 [67] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase (fun _ => quick 3796591021 (by decide)) (takeCase (fun _ => quick 2044031094607 (by decide)) (takeCase (fun _ => quick 108100365122053 (by decide)) (capEnd (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_69 : safe 4204025215 4125434880 1 69 19 :=
  scan_sound 4204025215 4125434880 1 69 [(3,0),(4277008429,0),(60808267427,1),(3,0),(7,0),(35259863573,0),(3,0),(64973542969,0),(5,0),(3,0),(1075794163,0),(7,0),(3,0),(5,0),(57144019547,0),(3,0),(23936043871,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_1_2_11 : barrier 4204025215 4125434880 1 := block (n:=19) z_1_1_1_2_11_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_69 : safe 4204025215 4125434880 2 69 19 :=
  scan_sound 4204025215 4125434880 2 69 [(3,0),(3224918495723,0),(3195829719947,0),(3,0),(7,0),(3927035246171,0),(3,0),(95,0),(5,0),(3,0),(293956275755,0),(7,0),(3,0),(5,0),(7289220326459,0),(3,0),(2218225996403,0),(2076255978155,0),(3,0)] (by decide)
private lemma b_1_1_1_2_12 : barrier 4204025215 4125434880 2 := block (n:=19) z_1_1_1_2_12_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_69 : safe 4204025215 4125434880 3 69 19 :=
  scan_sound 4204025215 4125434880 3 69 [(3,0),(111719339898685,0),(65,0),(3,0),(7,0),(156116487882293,0),(3,0),(65,0),(5,0),(3,0),(128986062714403,0),(7,0),(3,0),(5,0),(366718229545499,0),(3,0),(772393617078775,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_1_2_13 : barrier 4204025215 4125434880 3 := block (n:=19) z_1_1_1_2_13_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_69 : safe 4204025215 4125434880 4 69 19 :=
  scan_sound 4204025215 4125434880 4 69 [(3,0),(10648688025673307,0),(10614356060036507,0),(3,0),(7,0),(9031048596539,0),(3,0),(37142237910449099,0),(5,0),(3,0),(18654659114002139,0),(7,0),(3,0),(5,0),(2810140459746299,0),(3,0),(47641533444630827,0),(58537078027656155,0),(3,0)] (by decide)
private lemma b_1_1_1_2_14 : barrier 4204025215 4125434880 4 := block (n:=19) z_1_1_1_2_14_69 (by decide)
private lemma b_1_1_1_2_15 : barrier 4204025215 4125434880 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_2_16 : barrier 4204025215 4125434880 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1 : certified 4204025215 4125434880 [] := by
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

private lemma row_1_1_1_2 : certified 62746645 60668160 [67] := branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 21359345513 (by decide)) (takeCase (fun _ => quick 596258328803 (by decide)) (takeCase (fun _ => quick 85881571656161 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_3 : certified 2949092315 2851430400 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_4 : certified 138607338805 134017255680 [67] := branch (takeCase (fun _ => quick 928991457179 (by decide)) (takeCase (fun _ => quick 37377876427721 (by decide)) (takeCase (fun _ => quick 6552208650639107 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_5 : certified 6514544923835 6298811043840 [67] := branch (takeCase (fun _ => quick 34247196152917 (by decide)) (takeCase (fun _ => quick 2189695834704775 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 306183611420245 296044119087360 [67] := branch (takeCase (fun _ => quick 3170358953265851 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1 : certified 28405 26880 [47, 67] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_69 : safe 2057288935 2021591040 1 69 23 :=
  scan_sound 2057288935 2021591040 1 69 [(3,0),(4450812085,0),(13666961051,0),(3,0),(7,0),(395,0),(3,0),(25845099169,0),(5,0),(3,0),(34787636587,1),(7,0),(3,0),(5,0),(22873496339,0),(3,0),(6179189431,0),(65,0),(3,0),(10979247961,0),(14976768287,0),(3,0),(95,0)] (by decide)
private lemma b_1_1_2_1_11 : barrier 2057288935 2021591040 1 := block (n:=23) z_1_1_2_1_11_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_69 : safe 2057288935 2021591040 2 69 23 :=
  scan_sound 2057288935 2021591040 2 69 [(3,0),(2012098150691,0),(2082797076419,0),(3,0),(7,0),(395,0),(3,0),(95,0),(5,0),(3,0),(964217336675,0),(7,0),(3,0),(5,0),(1145556750323,0),(3,0),(3568849901291,0),(3730425828323,0),(3,0),(65,0),(3902275485755,0),(3,0),(65,0)] (by decide)
private lemma b_1_1_2_1_12 : barrier 2057288935 2021591040 2 := block (n:=23) z_1_1_2_1_12_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_69 : safe 2057288935 2021591040 3 69 23 :=
  scan_sound 2057288935 2021591040 3 69 [(3,0),(25757567062597,0),(65,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(143106638901787,0),(7,0),(3,0),(5,0),(364404920320211,0),(3,0),(85072401331471,0),(65,0),(3,0),(231323910291361,0),(65,0),(3,0),(95,0)] (by decide)
private lemma b_1_1_2_1_13 : barrier 2057288935 2021591040 3 := block (n:=23) z_1_1_2_1_13_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_69 : safe 2057288935 2021591040 4 69 23 :=
  scan_sound 2057288935 2021591040 4 69 [(3,0),(2065482760770323,0),(1593487872639059,0),(3,0),(7,0),(395,0),(3,0),(4852097088657923,0),(5,0),(3,0),(1217682273970067,0),(7,0),(3,0),(5,0),(23534426351191475,0),(3,0),(6801493110163043,0),(12890483198621843,0),(3,0),(52559435427896099,0),(55731672495994115,0),(3,0),(54357983190390515,0)] (by decide)
private lemma b_1_1_2_1_14 : barrier 2057288935 2021591040 4 := block (n:=23) z_1_1_2_1_14_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_69 : safe 2057288935 2021591040 5 69 3 :=
  scan_sound 2057288935 2021591040 5 69 [(3,0),(333120327228829909,0),(146917812137483195,0)] (by decide)
private lemma b_1_1_2_1_15 : barrier 2057288935 2021591040 5 := block (n:=3) z_1_1_2_1_15_69 (by decide)
private lemma b_1_1_2_1_16 : barrier 2057288935 2021591040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1 : certified 2057288935 2021591040 [] := by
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

private lemma row_1_1_2_1 : certified 30705805 29729280 [67] := branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 16869506897 (by decide)) (takeCase (fun _ => quick 718670217947 (by decide)) (takeCase (fun _ => quick 107796280606601 (by decide)) (takeCase (fun _ => quick 1771157001131075 (by decide)) (capEnd (by decide)))))))

private lemma row_1_1_2_2 : certified 1443172835 1397895520 [67] := branch (takeCase (fun _ => quick 4198729021 (by decide)) (takeCase (fun _ => quick 232818530911 (by decide)) (takeCase (fun _ => quick 19039052172821 (by decide)) (takeCase (fun _ => quick 5414012740710599 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_2_3 : certified 67829123245 65701708800 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_4 : certified 3187968792515 3087980932960 [67] := branch (takeCase (fun _ => quick 1083783248157 (by decide)) (takeCase (fun _ => quick 1004660814383935 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 149834533248205 145135104468480 [67] := branch (takeCase (fun _ => quick 668487454512755 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2 : certified 653315 619360 [47, 67] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_1_1_3_1 : certified 706233515 683827200 [67] := branch (takeCase (fun _ => quick 1339651141 (by decide)) (takeCase (fun _ => quick 571926115543 (by decide)) (takeCase (fun _ => quick 13252940204509 (by decide)) (takeCase (fun _ => quick 58000193461087 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_3_2 : certified 33192975205 32154124800 [67] := branch (takeCase (fun _ => quick 93202141643 (by decide)) (takeCase (fun _ => quick 25842653362649 (by decide)) (takeCase (fun _ => quick 12109489076147 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_3_3 : certified 1560069834635 1511258112000 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 73323282227845 71029145510400 [67] := branch (takeCase (fun _ => quick 50143159639787 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3 : certified 15026245 14246400 [47, 67] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_4_1 : certified 16243370845 15728079360 [67] := branch (takeCase (fun _ => quick 33967188995 (by decide)) (takeCase (fun _ => quick 9146079949121 (by decide)) (takeCase (fun _ => quick 84652164713003 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_4_2 : certified 763438429715 739547398240 [67] := branch (takeCase (fun _ => quick 167501698029 (by decide)) (takeCase (fun _ => quick 376235648958031 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 35881606196605 34759055385600 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4 : certified 345603635 327668320 [47, 67] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_5_1 : certified 373597529435 361745879040 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 17559083883445 17009592687360 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_3 : certified 825276942521915 799458392678400 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5 : certified 7948883605 7536372480 [47, 67] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 8592743177005 8320155271680 [67] := branch (takeCase (fun _ => quick 100120819106003 (by decide)) (takeCase (fun _ => quick 3701405299188785 (by decide)) (capEnd (by decide))))

private lemma row_1_1_6_2 : certified 403858929319235 391220634337120 [67] := branch (takeCase (fun _ => quick 3967188737202973 (by decide)) (capEnd (by decide)))

private lemma row_1_1_6 : certified 182824322915 173336568160 [47, 67] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 197633093071115 191363571302400 [67] := branch (takeCase (fun _ => quick 599810969806501 (by decide)) (capEnd (by decide)))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [47, 67] := branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [47, 67] := branch (capEnd (by decide))

private lemma row_1_1_10 : certified 51161741348856515 48506678584708960 [47, 67] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 47, 67] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_69 : safe 1699499555 1671376896 1 69 26 :=
  scan_sound 1699499555 1671376896 1 69 [(3,0),(119662073105,1),(61846403071,0),(3,0),(7,0),(14285795353,0),(3,0),(69981122189,0),(5,0),(3,0),(11290965647,0),(7,0),(3,0),(5,0),(70253629207,0),(3,0),(114402246635,0),(13,0),(3,0),(19794700517,0),(2595056179,0),(3,0),(19,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_1_1_11 : barrier 1699499555 1671376896 1 := block (n:=26) z_1_2_1_1_11_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_69 : safe 1699499555 1671376896 2 69 26 :=
  scan_sound 1699499555 1671376896 2 69 [(3,0),(6834297672679,0),(2192571815431,0),(3,0),(7,0),(1492699244311,0),(3,0),(19,0),(5,0),(3,0),(13102501060903,0),(7,0),(3,0),(5,0),(9607092204151,0),(3,0),(1328834785807,0),(5514236657575,0),(3,0),(13,0),(4840085958943,0),(3,0),(13,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_1_1_12 : barrier 1699499555 1671376896 2 := block (n:=26) z_1_2_1_1_12_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_69 : safe 1699499555 1671376896 3 69 26 :=
  scan_sound 1699499555 1671376896 3 69 [(3,0),(268437678067553,0),(65,0),(3,0),(7,0),(114396632027833,0),(3,0),(65,0),(5,0),(3,0),(146467721678207,0),(7,0),(3,0),(5,0),(35031146697175,0),(3,0),(49684724010851,0),(65,0),(3,0),(335698609815437,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_1_1_13 : barrier 1699499555 1671376896 3 := block (n:=26) z_1_2_1_1_13_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_69 : safe 1699499555 1671376896 4 69 26 :=
  scan_sound 1699499555 1671376896 4 69 [(3,0),(3080543163469591,0),(30269617269367639,0),(3,0),(7,0),(5724127162061431,0),(3,0),(35556921904216903,0),(5,0),(3,0),(66001316483219863,0),(7,0),(3,0),(5,0),(22296583008386359,0),(3,0),(19992811665547303,0),(71900141098372759,0),(3,0),(95432047553547751,0),(197189484727087687,0),(3,0),(238907948691058039,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_1_1_14 : barrier 1699499555 1671376896 4 := block (n:=26) z_1_2_1_1_14_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_69 : safe 1699499555 1671376896 5 69 4 :=
  scan_sound 1699499555 1671376896 5 69 [(3,0),(729647234519729,0),(856120191232763551,0),(3,0)] (by decide)
private lemma b_1_2_1_1_15 : barrier 1699499555 1671376896 5 := block (n:=4) z_1_2_1_1_15_69 (by decide)
private lemma b_1_2_1_1_16 : barrier 1699499555 1671376896 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1 : certified 1699499555 1671376896 [] := by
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

private lemma row_1_2_1_1 : certified 25365665 24579072 [67] := branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 17512115581 (by decide)) (takeCase (fun _ => quick 633607565119 (by decide)) (takeCase (fun _ => quick 241123904195413 (by decide)) (takeCase (fun _ => quick 4296335713546375 (by decide)) (capEnd (by decide)))))))

private lemma row_1_2_1_2 : certified 1192186255 1155728448 [67] := branch (takeCase (fun _ => quick 3736477433 (by decide)) (takeCase (fun _ => quick 2727212662355 (by decide)) (takeCase (fun _ => quick 64716355346417 (by decide)) (takeCase (fun _ => quick 18035737564955771 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_1_3 : certified 56032753985 54319749120 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_4 : certified 2633539437295 2553028720704 [67] := branch (takeCase (fun _ => quick 55615269908057 (by decide)) (takeCase (fun _ => quick 7886640433128371 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 123776353552865 119992350385152 [67] := branch (takeCase (fun _ => quick 7794956720543479 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1 : certified 539695 512064 [47, 67] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_69 : safe 39088489765 38511309312 1 69 33 :=
  scan_sound 39088489765 38511309312 1 69 [(3,0),(1600568280343,0),(1729754210393,0),(3,0),(7,0),(395,0),(3,0),(2510580347131,0),(5,0),(3,0),(147481242697,0),(7,0),(3,0),(5,0),(1264453549313,0),(3,0),(2365139859277,0),(13,0),(3,0),(2202282016867,0),(61063583813,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(3058218510667,0),(7,0)] (by decide)
private lemma b_1_2_2_1_11 : barrier 39088489765 38511309312 1 := block (n:=33) z_1_2_2_1_11_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_69 : safe 39088489765 38511309312 2 69 33 :=
  scan_sound 39088489765 38511309312 2 69 [(3,0),(153764571703985,0),(109278697124753,0),(3,0),(7,0),(79,0),(3,0),(19,0),(5,0),(3,0),(34358504823665,0),(7,0),(3,0),(5,0),(190634488126625,0),(3,0),(360465250480841,0),(82209131948273,0),(3,0),(13,0),(415490243514425,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(341131534811033,0),(7,0)] (by decide)
private lemma b_1_2_2_1_12 : barrier 39088489765 38511309312 2 := block (n:=33) z_1_2_2_1_12_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_69 : safe 39088489765 38511309312 3 69 33 :=
  scan_sound 39088489765 38511309312 3 69 [(3,0),(2311165489274695,0),(65,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(3259681670979289,0),(7,0),(3,0),(5,0),(247797681220673,0),(3,0),(12255620584511125,0),(65,0),(3,0),(8360523469492219,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(11201199213933235,0),(7,0)] (by decide)
private lemma b_1_2_2_1_13 : barrier 39088489765 38511309312 3 := block (n:=33) z_1_2_2_1_13_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_14_69 : safe 39088489765 38511309312 4 69 14 :=
  scan_sound 39088489765 38511309312 4 69 [(3,0),(186373635391451393,0),(374446690284490433,0),(3,0),(7,0),(79,0),(3,0),(770246018096898641,0),(5,0),(3,0),(1016180729873913473,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_1_2_2_1_14 : barrier 39088489765 38511309312 4 := block (n:=14) z_1_2_2_1_14_69 (by decide)
private lemma b_1_2_2_1_15 : barrier 39088489765 38511309312 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_2_1_16 : barrier 39088489765 38511309312 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_2_1_1 : certified 39088489765 38511309312 [] := by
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

private lemma row_1_2_2_1 : certified 583410295 566342784 [67] := branch (takeCase row_1_2_2_1_1 (takeCase (fun _ => quick 795563493131 (by decide)) (takeCase (fun _ => quick 20460948229913 (by decide)) (takeCase (fun _ => quick 583420987630835 (by decide)) (capEnd (by decide))))))

private lemma row_1_2_2_2 : certified 27420283865 26629909656 [67] := branch (takeCase (fun _ => quick 21233562607 (by decide)) (takeCase (fun _ => quick 43396735663333 (by decide)) (takeCase (fun _ => quick 390967465297975 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_2_3 : certified 1288753341655 1251617552640 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 60571407057785 58826036772888 [67] := branch (takeCase (fun _ => quick 1044997283874799 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2 : certified 12412985 11798808 [47, 67] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_3_1 : certified 13418436785 13026908160 [67] := branch (takeCase (fun _ => quick 154206598471 (by decide)) (takeCase (fun _ => quick 10856438128813 (by decide)) (takeCase (fun _ => quick 601452113636431 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_3_2 : certified 630666528895 612536077440 [67] := branch (takeCase (fun _ => quick 6336492552809 (by decide)) (takeCase (fun _ => quick 52721480130275 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 29641326858065 28789467033600 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3 : certified 285498655 271393920 [47, 67] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_2_4_1 : certified 308624046055 299619911808 [67] := branch (takeCase (fun _ => quick 20164854368849 (by decide)) (takeCase (fun _ => quick 232475096053979 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_2 : certified 14505330164585 14088377936472 [67] := branch (takeCase (fun _ => quick 804901065285439 (by decide)) (takeCase (fun _ => quick 15353836472958493 (by decide)) (capEnd (by decide))))

private lemma row_1_2_4_3 : certified 681750517735495 662160005095680 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4 : certified 6566469065 6242081496 [47, 67] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 7098353059265 6891258995712 [67] := branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))

private lemma row_1_2_5_2 : certified 333622593785455 324032740694208 [67] := branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))

private lemma row_1_2_5 : certified 151028788495 143567895744 [47, 67] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 163262120363095 158498957925504 [67] := branch (takeCase (fun _ => quick 2710546108236353 (by decide)) (capEnd (by decide)))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [47, 67] := branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [47, 67] := branch (capEnd (by decide))

private lemma row_1_2_9 : certified 42264047201229295 40176183784290624 [47, 67] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 47, 67] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_69 : safe 32290491545 31760547840 1 69 27 :=
  scan_sound 32290491545 31760547840 1 69 [(3,0),(111210324683,0),(401056628197,0),(3,0),(7,0),(240820620451,0),(3,0),(445951847135,0),(5,0),(3,0),(125974542101,0),(7,0),(3,0),(5,0),(130384649581,0),(3,0),(516661791689,0),(65,0),(3,0),(552517239335,0),(400068743521,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_1_3_1_1_11 : barrier 32290491545 31760547840 1 := block (n:=27) z_1_3_1_1_11_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_69 : safe 32290491545 31760547840 2 69 27 :=
  scan_sound 32290491545 31760547840 2 69 [(3,0),(24825878933341,0),(16613214914749,0),(3,0),(7,0),(33134526178669,0),(3,0),(95,0),(5,0),(3,0),(47634814514461,0),(7,0),(3,0),(5,0),(38973435455629,0),(3,0),(54359110761877,0),(38836803910813,0),(3,0),(65,0),(18898107679813,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_1_3_1_1_12 : barrier 32290491545 31760547840 2 := block (n:=27) z_1_3_1_1_12_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_69 : safe 32290491545 31760547840 3 69 27 :=
  scan_sound 32290491545 31760547840 3 69 [(3,0),(1801940970187067,0),(65,0),(3,0),(7,0),(3109940283011971,0),(3,0),(65,0),(5,0),(3,0),(356926111081061,0),(7,0),(3,0),(5,0),(3503784314259373,0),(3,0),(5519222763109745,0),(65,0),(3,0),(2138740384134623,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_1_3_1_1_13 : barrier 32290491545 31760547840 3 := block (n:=27) z_1_3_1_1_13_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_69 : safe 32290491545 31760547840 4 69 16 :=
  scan_sound 32290491545 31760547840 4 69 [(3,0),(75680249239706989,0),(38209192888557613,0),(3,0),(7,0),(158002138183481485,0),(3,0),(256421967211460221,0),(5,0),(3,0),(260625684031049965,0),(7,0),(3,0),(5,0),(245415944821455565,0),(3,0)] (by decide)
private lemma b_1_3_1_1_14 : barrier 32290491545 31760547840 4 := block (n:=16) z_1_3_1_1_14_69 (by decide)
private lemma b_1_3_1_1_15 : barrier 32290491545 31760547840 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16 : barrier 32290491545 31760547840 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1 : certified 32290491545 31760547840 [] := by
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

private lemma row_1_3_1_1 : certified 481947635 467066880 [67] := branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 306476449327 (by decide)) (takeCase (fun _ => quick 14719906714021 (by decide)) (takeCase (fun _ => quick 343723526708215 (by decide)) (capEnd (by decide))))))

private lemma row_1_3_1_2 : certified 22651538845 21961873920 [67] := branch (takeCase (fun _ => quick 232871183939 (by decide)) (takeCase (fun _ => quick 16468784250881 (by decide)) (takeCase (fun _ => quick 263462139572843 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_1_3 : certified 1064622325715 1032217804800 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 50037249308605 48514246556160 [67] := branch (takeCase (fun _ => quick 542930606674019 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1 : certified 10254205 9730560 [47, 67] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_2_1 : certified 11084795605 10761999360 [67] := branch (takeCase (fun _ => quick 1162086203 (by decide)) (takeCase (fun _ => quick 9628248103337 (by decide)) (takeCase (fun _ => quick 192433198691747 (by decide)) (capEnd (by decide)))))

private lemma row_1_3_2_2 : certified 520985393435 506038178240 [67] := branch (takeCase (fun _ => quick 4290685033909 (by decide)) (takeCase (fun _ => quick 267016550556583 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 24486313491445 23784018585600 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2 : certified 235846715 224208320 [47, 67] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_3_3_1 : certified 254950298915 247545446400 [67] := branch (takeCase (fun _ => quick 2664944608381 (by decide)) (takeCase (fun _ => quick 31669432867903 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_2 : certified 11982664049005 11639793177600 [67] := branch (takeCase (fun _ => quick 143561780817683 (by decide)) (takeCase (fun _ => quick 5540391052699889 (by decide)) (capEnd (by decide))))

private lemma row_1_3_3_3 : certified 563185210303235 547075436544000 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3 : certified 5424474445 5157196800 [47, 67] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 5863856875045 5693564728320 [67] := branch (takeCase (fun _ => quick 51238185810059 (by decide)) (takeCase (fun _ => quick 3901808348015129 (by decide)) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 275601273127115 267716158162880 [67] := branch (takeCase (fun _ => quick 88682235220581 (by decide)) (capEnd (by decide)))

private lemma row_1_3_4 : certified 124762912235 118615931840 [47, 67] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 134868708126035 130952008212480 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [47, 67] := branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [47, 67] := branch (capEnd (by decide))

private lemma row_1_3_8 : certified 34913778122754635 33193606139234240 [47, 67] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 47, 67] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))

private lemma row_1_4_1_1 : certified 9157005065 8874335232 [67] := branch (takeCase (fun _ => quick 427668028447 (by decide)) (takeCase (fun _ => quick 7707451747573 (by decide)) (takeCase (fun _ => quick 461460996263527 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_1_2 : certified 430379238055 417278637888 [67] := branch (takeCase (fun _ => quick 12785970673937 (by decide)) (takeCase (fun _ => quick 820909407675803 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_3 : certified 20227824188585 19612280862720 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_4 : certified 950707736863495 921777385429824 [67] := branch (takeCase (fun _ => quick 24960059296670321 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1 : certified 194829895 184881984 [47, 67] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_4_2_1 : certified 210611116495 204479474304 [67] := branch (takeCase (fun _ => quick 5941634268473 (by decide)) (takeCase (fun _ => quick 625328926813523 (by decide)) (takeCase (fun _ => quick 6192057054796337 (by decide)) (capEnd (by decide)))))

private lemma row_1_4_2_2 : certified 9898722475265 9614795281336 [67] := branch (takeCase (fun _ => quick 606813392487767 (by decide)) (takeCase (fun _ => quick 7962214666856869 (by decide)) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 465239956337455 451899638211840 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2 : certified 4481087585 4259989048 [47, 67] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 4844055679385 4703397672960 [67] := branch (takeCase (fun _ => quick 20847947184943 (by decide)) (takeCase (fun _ => quick 474596168734885 (by decide)) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 227670616931095 221157678080640 [67] := branch (takeCase (fun _ => quick 780683875399937 (by decide)) (capEnd (by decide)))

private lemma row_1_4_3 : certified 103065014455 97987451520 [47, 67] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 111413280625855 108178516242048 [67] := branch (takeCase (fun _ => quick 1034787386716841 (by decide)) (capEnd (by decide)))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [47, 67] := branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_7 : certified 28841816710101655 27421004408259840 [47, 67] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 47, 67] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))

private lemma row_1_5_1_1 : certified 173983096235 168612433920 [67] := branch (takeCase (fun _ => quick 470312942917 (by decide)) (takeCase (fun _ => quick 32564318963671 (by decide)) (takeCase (fun _ => quick 1926004294208221 (by decide)) (capEnd (by decide)))))

private lemma row_1_5_1_2 : certified 8177205523045 7928297153280 [67] := branch (takeCase (fun _ => quick 25231377398987 (by decide)) (takeCase (fun _ => quick 3065645599649753 (by decide)) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 384328659583115 372633478963200 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1 : certified 3701768005 3512759040 [47, 67] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 4001611213405 3885111498240 [67] := branch (takeCase (fun _ => quick 51009337137923 (by decide)) (takeCase (fun _ => quick 1494441737616449 (by decide)) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 188075727030035 182681180240160 [67] := branch (takeCase (fun _ => quick 157560237185773 (by decide)) (capEnd (by decide)))

private lemma row_1_5_2 : certified 85140664115 80939822880 [47, 67] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 92037057908315 89364589977600 [67] := branch (takeCase (fun _ => quick 1018215232607221 (by decide)) (capEnd (by decide)))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [47, 67] := branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_6 : certified 23825848586605715 22652142736853280 [47, 67] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 47, 67] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))

private lemma row_1_6_1_1 : certified 3305678828465 3203636308992 [67] := branch (takeCase (fun _ => quick 73449283057735 (by decide)) (takeCase (fun _ => quick 12174101369181613 (by decide)) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 155366904937855 150637648945728 [67] := branch (takeCase (fun _ => quick 3278928136451945 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1 : certified 70333592095 66742423104 [47, 67] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 76030613054695 73817119953024 [67] := branch (takeCase (fun _ => quick 464540290340177 (by decide)) (capEnd (by decide)))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [47, 67] := branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [47, 67] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 47, 67] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 62807897740835 60869089935360 [67] := branch (takeCase (fun _ => quick 15043741484413 (by decide)) (capEnd (by decide)))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [47, 67] := branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [47, 67] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 47, 67] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [47, 67] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 47, 67] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [47, 67] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 47, 67] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [47, 67] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 47, 67] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 47, 67] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 47, 67] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_69 : safe 1162815485 1146839040 1 69 39 :=
  scan_sound 1162815485 1146839040 1 69 [(3,0),(0,0),(10907864929,0),(3,0),(7,0),(5991446407,0),(3,0),(3248742803,0),(5,0),(3,0),(1375185617,0),(7,0),(3,0),(5,0),(15558240073,0),(3,0),(17876163317,0),(65,0),(3,0),(4346420795,0),(22039518637,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(6847809751,0),(3,0),(21997604963,0),(7,0),(3,0),(115,0),(22315678747,0),(3,0),(11,0),(5,0)] (by decide)
private lemma b_2_1_1_1_11 : barrier 1162815485 1146839040 1 := block (n:=39) z_2_1_1_1_11_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_69 : safe 1162815485 1146839040 2 69 39 :=
  scan_sound 1162815485 1146839040 2 69 [(3,0),(0,0),(1114327115353,0),(3,0),(7,0),(909147565897,0),(3,0),(95,0),(5,0),(3,0),(55692554041,0),(7,0),(3,0),(5,0),(582187118569,0),(3,0),(1185211449169,0),(1502557909177,0),(3,0),(65,0),(1687726393921,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1490518444969,0),(3,0),(2155745569441,0),(7,0),(3,0),(684608679385,0),(65,0),(3,0),(11,0),(5,0)] (by decide)
private lemma b_2_1_1_1_12 : barrier 1162815485 1146839040 2 := block (n:=39) z_2_1_1_1_12_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_69 : safe 1162815485 1146839040 3 69 39 :=
  scan_sound 1162815485 1146839040 3 69 [(3,0),(0,0),(65,0),(3,0),(7,0),(68950258825447,0),(3,0),(65,0),(5,0),(3,0),(96459360618977,0),(7,0),(3,0),(5,0),(59654769818761,0),(3,0),(232288646469245,0),(65,0),(3,0),(198237162205331,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(233923006390231,0),(3,0),(390286674343691,0),(7,0),(3,0),(115,0),(183110326848307,0),(3,0),(11,0),(5,0)] (by decide)
private lemma b_2_1_1_1_13 : barrier 1162815485 1146839040 3 := block (n:=39) z_2_1_1_1_13_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_69 : safe 1162815485 1146839040 4 69 39 :=
  scan_sound 1162815485 1146839040 4 69 [(3,0),(0,0),(2108822512040713,0),(3,0),(7,0),(5136894298718185,0),(3,0),(5373358161324313,0),(5,0),(3,0),(968499779568841,0),(7,0),(3,0),(5,0),(14631454662716713,0),(3,0),(4499406584897593,0),(20074090903156681,0),(3,0),(7116595659004537,0),(28700718204228121,0),(3,0),(34210794224817385,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(22208738827072681,0),(3,0),(33053363194362073,0),(7,0),(3,0),(45815665603500553,0),(27185178641001721,0),(3,0),(11,0),(5,0)] (by decide)
private lemma b_2_1_1_1_14 : barrier 1162815485 1146839040 4 := block (n:=39) z_2_1_1_1_14_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_69 : safe 1162815485 1146839040 5 69 7 :=
  scan_sound 1162815485 1146839040 5 69 [(3,0),(0,0),(111052658152670401,0),(3,0),(7,0),(522972715757221447,0),(3,0)] (by decide)
private lemma b_2_1_1_1_15 : barrier 1162815485 1146839040 5 := block (n:=7) z_2_1_1_1_15_69 (by decide)
private lemma b_2_1_1_1_16 : barrier 1162815485 1146839040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1 : certified 1162815485 1146839040 [] := by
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
private lemma z_2_1_1_1_21_69 : safe 77908637495 76855080960 1 69 40 :=
  scan_sound 77908637495 76855080960 1 69 [(3,0),(0,0),(272237226379,0),(3,0),(7,0),(408384260461,0),(3,0),(1204292914289,0),(5,0),(3,0),(502391906651,0),(7,0),(3,0),(5,0),(1128091318147,0),(3,0),(202548674663,0),(65,0),(3,0),(1444431414953,0),(693657084751,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1741270894045,0),(3,0),(50561080673,0),(7,0),(3,0),(115,0),(260854825801,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_1_1_21 : barrier 77908637495 76855080960 1 := block (n:=40) z_2_1_1_1_21_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_22_69 : safe 77908637495 76855080960 2 69 40 :=
  scan_sound 77908637495 76855080960 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(66209498148739,0),(3,0),(95,0),(5,0),(3,0),(119496988692691,0),(7,0),(3,0),(5,0),(121540271600227,0),(3,0),(26387648326363,0),(23923125502291,0),(3,0),(65,0),(118671736976683,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(13214751007651,0),(3,0),(258581476568395,0),(7,0),(3,0),(206396452818355,0),(65,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_1_1_22 : barrier 77908637495 76855080960 2 := block (n:=40) z_2_1_1_1_22_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_23_69 : safe 77908637495 76855080960 3 69 40 :=
  scan_sound 77908637495 76855080960 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(2130976867179661,0),(3,0),(65,0),(5,0),(3,0),(5632545359473931,0),(7,0),(3,0),(5,0),(10653042679101763,0),(3,0),(11810792640111167,0),(65,0),(3,0),(11709427883700593,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(12656721632748253,0),(3,0),(24218263423255961,0),(7,0),(3,0),(115,0),(10920537874240081,0),(3,0),(11,0),(5,0),(3,0)] (by decide)
private lemma b_2_1_1_1_23 : barrier 77908637495 76855080960 3 := block (n:=40) z_2_1_1_1_23_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_24_69 : safe 77908637495 76855080960 4 69 8 :=
  scan_sound 77908637495 76855080960 4 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(129960195842183779,0),(3,0),(492475383975108979,0)] (by decide)
private lemma b_2_1_1_1_24 : barrier 77908637495 76855080960 4 := block (n:=8) z_2_1_1_1_24_69 (by decide)
private lemma b_2_1_1_1_25 : barrier 77908637495 76855080960 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_1_26 : barrier 77908637495 76855080960 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_2 : certified 77908637495 76855080960 [] := by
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

private lemma row_2_1_1_1 : certified 17355455 16865280 [67] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase (fun _ => quick 847471058977 (by decide)) (takeCase (fun _ => quick 64053235044811 (by decide)) (takeCase (fun _ => quick 2967921374104537 (by decide)) (capEnd (by decide)))))))

private lemma row_2_1_1_2 : certified 815706385 793019520 [67] := branch (takeCase (fun _ => quick 864092327 (by decide)) (takeCase (fun _ => quick 485608339277 (by decide)) (takeCase (fun _ => quick 17856637766831 (by decide)) (takeCase (fun _ => quick 2484624157071269 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_1_3 : certified 38338200095 37272268800 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_4 : certified 1801895404465 1751796984960 [67] := branch (takeCase (fun _ => quick 9404952745031 (by decide)) (takeCase (fun _ => quick 269979859049645 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 84689084009855 82334458644480 [67] := branch (takeCase (fun _ => quick 895515091364713 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1 : certified 369265 351360 [47, 67] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_69 : safe 26744756155 26425082880 1 69 48 :=
  scan_sound 26744756155 26425082880 1 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(284886424549,0),(5,0),(3,0),(80051813719,0),(7,0),(3,0),(5,0),(220122433439,0),(3,0),(257661690067,0),(65,0),(3,0),(271959909757,0),(302946721499,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(34709550401,0),(3,0),(128699327893,0),(7,0),(3,0),(115,0),(221213205149,0),(3,0),(11,0),(5,0),(3,0),(596890389379,0),(95,0),(3,0),(5,0),(211470593675,0),(3,0),(7,0),(809226090677,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_165 : safe 26744756155 26425082880 1 165 1 :=
  scan_sound 26744756155 26425082880 1 165 [(3,0)] (by decide)
private lemma b_2_1_2_1_11 : barrier 26744756155 26425082880 1 := block (n:=49) (join z_2_1_2_1_11_69 z_2_1_2_1_11_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_69 : safe 26744756155 26425082880 2 69 48 :=
  scan_sound 26744756155 26425082880 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(5235203628335,0),(7,0),(3,0),(5,0),(48875487332351,0),(3,0),(49301499688151,0),(54858604110767,0),(3,0),(65,0),(56480454400871,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(19046723985983,0),(3,0),(69901943011847,0),(7,0),(3,0),(56288464546703,0),(65,0),(3,0),(11,0),(5,0),(3,0),(39766448908727,0),(102300006204239,0),(3,0),(5,0),(20043476303687,0),(3,0),(7,0),(6365,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_165 : safe 26744756155 26425082880 2 165 1 :=
  scan_sound 26744756155 26425082880 2 165 [(3,0)] (by decide)
private lemma b_2_1_2_1_12 : barrier 26744756155 26425082880 2 := block (n:=49) (join z_2_1_2_1_12_69 z_2_1_2_1_12_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_69 : safe 26744756155 26425082880 3 69 48 :=
  scan_sound 26744756155 26425082880 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(2320342381455559,0),(7,0),(3,0),(5,0),(1906642517793887,0),(3,0),(341745107547787,0),(65,0),(3,0),(891385393824997,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(9359587491558977,0),(3,0),(2631943476839725,0),(7,0),(3,0),(115,0),(3040563515360069,0),(3,0),(11,0),(5,0),(3,0),(11258998673546779,0),(1235,0),(3,0),(5,0),(6241035158122547,0),(3,0),(7,0),(8180986989201293,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_165 : safe 26744756155 26425082880 3 165 1 :=
  scan_sound 26744756155 26425082880 3 165 [(3,0)] (by decide)
private lemma b_2_1_2_1_13 : barrier 26744756155 26425082880 3 := block (n:=49) (join z_2_1_2_1_13_69 z_2_1_2_1_13_165) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_69 : safe 26744756155 26425082880 4 69 18 :=
  scan_sound 26744756155 26425082880 4 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(4181727955393055,0),(7,0),(3,0),(5,0),(170721473743094975,0),(3,0),(170733676670214191,0),(74970069255200543,0)] (by decide)
private lemma b_2_1_2_1_14 : barrier 26744756155 26425082880 4 := block (n:=18) z_2_1_2_1_14_69 (by decide)
private lemma b_2_1_2_1_15 : barrier 26744756155 26425082880 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16 : barrier 26744756155 26425082880 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1 : certified 26744756155 26425082880 [] := by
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

private lemma row_2_1_2_1 : certified 399175465 388604160 [67] := branch (takeCase row_2_1_2_1_1 (takeCase (fun _ => quick 117866847317 (by decide)) (takeCase (fun _ => quick 9331719363719 (by decide)) (takeCase (fun _ => quick 73785665216621 (by decide)) (capEnd (by decide))))))

private lemma row_2_1_2_2 : certified 18761246855 18272491440 [67] := branch (takeCase (fun _ => quick 99662657713 (by decide)) (takeCase (fun _ => quick 16195442132491 (by decide)) (takeCase (fun _ => quick 91046787410857 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_2_3 : certified 881778602185 858815193600 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 41443594302695 40364322195120 [67] := branch (takeCase (fun _ => quick 511425863355217 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2 : certified 8493095 8095920 [47, 67] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_3_1 : certified 9181035695 8938598400 [67] := branch (takeCase (fun _ => quick 83701301017 (by decide)) (takeCase (fun _ => quick 1598670195571 (by decide)) (takeCase (fun _ => quick 115507670379793 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_3_2 : certified 431508677665 420300345600 [67] := branch (takeCase (fun _ => quick 2630945979191 (by decide)) (takeCase (fun _ => quick 25174483145213 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_3 : certified 20280907850255 19754302464000 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_4 : certified 953202668961985 928452402028800 [67] := branch (takeCase (fun _ => quick 263933114302679 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3 : certified 195341185 186220800 [47, 67] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_4_1 : certified 211163820985 205588465920 [67] := branch (takeCase (fun _ => quick 996904013903 (by decide)) (takeCase (fun _ => quick 185950315136261 (by decide)) (takeCase (fun _ => quick 2993310616681751 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_4_2 : certified 9924699586295 9666940991280 [67] := branch (takeCase (fun _ => quick 28473269236513 (by decide)) (takeCase (fun _ => quick 4513789868565115 (by decide)) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 466460880555865 454350509683200 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4 : certified 4492847255 4283093040 [47, 67] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 4856767882655 4728535418880 [67] := branch (takeCase (fun _ => quick 845 (by decide)) (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 228268090484785 222339675841920 [67] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_2_1_5 : certified 103335486865 98511154560 [47, 67] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 111705661301065 108756315336960 [67] := branch (takeCase (fun _ => quick 704034596514911 (by decide)) (capEnd (by decide)))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [47, 67] := branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_9 : certified 28917505979788465 27567460189445760 [47, 67] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 47, 67] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))

private lemma row_2_2_1_1 : certified 329753645 321283584 [67] := branch (takeCase (fun _ => quick 1371423187 (by decide)) (takeCase (fun _ => quick 1048795583281 (by decide)) (takeCase (fun _ => quick 1293988298107 (by decide)) (takeCase (fun _ => quick 6286976359905385 (by decide)) (capEnd (by decide))))))

private lemma row_2_2_1_2 : certified 15498421315 15107021856 [67] := branch (takeCase (fun _ => quick 567254777117 (by decide)) (takeCase (fun _ => quick 68126478993791 (by decide)) (takeCase (fun _ => quick 839838260276597 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_1_3 : certified 728425801805 710036720640 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 34236012684835 33371732563488 [67] := branch (takeCase (fun _ => quick 1693597563492605 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1 : certified 7016035 6693408 [47, 67] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_2_1 : certified 7584333835 7402909248 [67] := branch (takeCase (fun _ => quick 500568231845 (by decide)) (takeCase (fun _ => quick 10710641554871 (by decide)) (takeCase (fun _ => quick 341324921857085 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_2_2 : certified 356463690245 348090961932 [67] := branch (takeCase (fun _ => quick 10468651027627 (by decide)) (takeCase (fun _ => quick 1537580510401597 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_3 : certified 16753793441515 16360429438080 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_4 : certified 787428291751205 768940337817036 [67] := branch (takeCase (fun _ => quick 49598978569932859 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2 : certified 161368805 154227276 [47, 67] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_2_3_1 : certified 174439678205 170280299520 [67] := branch (takeCase (fun _ => quick 300000076195 (by decide)) (takeCase (fun _ => quick 102731786666785 (by decide)) (takeCase (fun _ => quick 5553400992541387 (by decide)) (capEnd (by decide)))))

private lemma row_2_2_3_2 : certified 8198664875635 8006721583680 [67] := branch (takeCase (fun _ => quick 78208153982669 (by decide)) (takeCase (fun _ => quick 954947081457455 (by decide)) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 385337249154845 376319461939200 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3 : certified 3711482515 3547506240 [47, 67] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 4012112598715 3916460275776 [67] := branch (takeCase (fun _ => quick 130176983024981 (by decide)) (takeCase (fun _ => quick 12741311397679751 (by decide)) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 188569292139605 184155225883884 [67] := branch (takeCase (fun _ => quick 5104625863777627 (by decide)) (capEnd (by decide)))

private lemma row_2_2_4 : certified 85364097845 81592922412 [47, 67] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 92278589770445 90078599729664 [67] := branch (takeCase (fun _ => quick 169 (by decide)) (capEnd (by decide)))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [47, 67] := branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_8 : certified 23888374505042645 22833048548202732 [47, 67] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 47, 67] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))

private lemma row_2_3_1_1 : certified 6265319255 6105231360 [67] := branch (takeCase (fun _ => quick 49929498433 (by decide)) (takeCase (fun _ => quick 3190482570283 (by decide)) (takeCase (fun _ => quick 115686314269177 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_1_2 : certified 294470004985 287073066240 [67] := branch (takeCase (fun _ => quick 2425417228175 (by decide)) (takeCase (fun _ => quick 49547306371013 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_3 : certified 13840090234295 13492561305600 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 650484241011865 634150508555520 [67] := branch (takeCase (fun _ => quick 3503868476729903 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1 : certified 133304665 127192320 [47, 67] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_3_2_1 : certified 144102342865 140674705920 [67] := branch (takeCase (fun _ => quick 998093349479 (by decide)) (takeCase (fun _ => quick 35016443446541 (by decide)) (takeCase (fun _ => quick 531150983610479 (by decide)) (capEnd (by decide)))))

private lemma row_2_3_2_2 : certified 6772810114655 6614641901280 [67] := branch (takeCase (fun _ => quick 9745699325641 (by decide)) (takeCase (fun _ => quick 3950903231635939 (by decide)) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 318322075388785 310891100083200 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2 : certified 3066007295 2930723040 [47, 67] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_3_3_1 : certified 3314353885895 3235772620800 [67] := branch (takeCase (fun _ => quick 32890787670577 (by decide)) (takeCase (fun _ => quick 1535860186336891 (by decide)) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 155774632637065 152148725107200 [67] := branch (takeCase (fun _ => quick 1661028665269151 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3 : certified 70518167785 67411929600 [47, 67] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 76230139375585 74423024663040 [67] := branch (takeCase (fun _ => quick 156253640387831 (by decide)) (capEnd (by decide)))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [47, 67] := branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [47, 67] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 47, 67] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1 : certified 119041065845 116000239104 [67] := branch (takeCase (fun _ => quick 7241198233051 (by decide)) (takeCase (fun _ => quick 50365614014089 (by decide)) (takeCase (fun _ => quick 422570147288899 (by decide)) (capEnd (by decide)))))

private lemma row_2_4_1_2 : certified 5594930094715 5454427909536 [67] := branch (takeCase (fun _ => quick 7531600984853 (by decide)) (takeCase (fun _ => quick 17302371834721031 (by decide)) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 262961714451605 256360528419840 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1 : certified 2532788635 2416671648 [47, 67] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_4_2_1 : certified 2737944514435 2672838842688 [67] := branch (takeCase (fun _ => quick 129724028985053 (by decide)) (takeCase (fun _ => quick 11726483388897695 (by decide)) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 128683392178445 125679109748892 [67] := branch (takeCase (fun _ => quick 7587001909837795 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2 : certified 58254138605 55684142556 [47, 67] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 62972723832005 61480126725120 [67] := branch (takeCase (fun _ => quick 612445831740715 (by decide)) (capEnd (by decide)))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [47, 67] := branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [47, 67] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 47, 67] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1 : certified 2261780251055 2204005386240 [67] := branch (takeCase (fun _ => quick 16957454748697 (by decide)) (takeCase (fun _ => quick 728653849569907 (by decide)) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 106303671799585 103634169932160 [67] := branch (takeCase (fun _ => quick 1210527008264759 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1 : certified 48122984065 45916778880 [47, 67] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 52020945774265 50783957441280 [67] := branch (takeCase (fun _ => quick 18439596366671 (by decide)) (capEnd (by decide)))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [47, 67] := branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [47, 67] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 47, 67] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 42973824770045 41876103181824 [67] := branch (takeCase (fun _ => quick 379102406013091 (by decide)) (capEnd (by decide)))

private lemma row_2_6_1 : certified 914336697235 872418816288 [47, 67] := branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_2_1 : certified 988397969711035 964895210814528 [67] := branch (takeCase (fun _ => quick 65510708089677653 (by decide)) (capEnd (by decide)))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [47, 67] := branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [47, 67] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 47, 67] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 816502670630855 795645961297920 [67] := branch (takeCase (fun _ => quick 3285144946560817 (by decide)) (capEnd (by decide)))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [47, 67] := branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [47, 67] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 47, 67] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [47, 67] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 47, 67] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [47, 67] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 47, 67] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 47, 67] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 47, 67] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_69 : safe 15116601305 14915174400 1 69 41 :=
  scan_sound 15116601305 14915174400 1 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(164317617379,0),(3,0),(101338341407,0),(5,0),(3,0),(216576352469,0),(7,0),(3,0),(5,0),(11798034733,0),(3,0),(43937424521,0),(65,0),(3,0),(228819385703,0),(58063522849,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(323192786803,0),(3,0),(165037868591,0),(7,0),(3,0),(115,0),(98968926919,0),(3,0),(11,0),(5,0),(3,0),(390029594009,0)] (by decide)
private lemma b_3_1_1_1_11 : barrier 15116601305 14915174400 1 := block (n:=41) z_3_1_1_1_11_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_69 : safe 15116601305 14915174400 2 69 41 :=
  scan_sound 15116601305 14915174400 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(2069474181421,0),(3,0),(95,0),(5,0),(3,0),(5891279467741,0),(7,0),(3,0),(5,0),(27473227062349,0),(3,0),(17587020531541,0),(4143806504029,0),(3,0),(65,0),(21635499454981,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(7236897666829,0),(3,0),(43071592618981,0),(7,0),(3,0),(27716852557309,0),(65,0),(3,0),(11,0),(5,0),(3,0),(4460953469941,0)] (by decide)
private lemma b_3_1_1_1_12 : barrier 15116601305 14915174400 2 := block (n:=41) z_3_1_1_1_12_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_69 : safe 15116601305 14915174400 3 69 41 :=
  scan_sound 15116601305 14915174400 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(1204838149729219,0),(3,0),(65,0),(5,0),(3,0),(2096869096548389,0),(7,0),(3,0),(5,0),(1563814667735917,0),(3,0),(1326851867272241,0),(65,0),(3,0),(1504249808448287,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2607356776039027,0),(3,0),(5477914657043831,0),(7,0),(3,0),(115,0),(2400463371544639,0),(3,0),(11,0),(5,0),(3,0),(3332182804938209,0)] (by decide)
private lemma b_3_1_1_1_13 : barrier 15116601305 14915174400 3 := block (n:=41) z_3_1_1_1_13_69 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_69 : safe 15116601305 14915174400 4 69 25 :=
  scan_sound 15116601305 14915174400 4 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(40856355292458061,0),(3,0),(36862649651412541,0),(5,0),(3,0),(116908845813828781,0),(7,0),(3,0),(5,0),(57485505319329421,0),(3,0),(243876337381771741,0),(259786992813149101,0),(3,0),(17271953314241821,0),(103122996564683581,0),(3,0),(434238757446858061,0),(5,0),(3,0)] (by decide)
private lemma b_3_1_1_1_14 : barrier 15116601305 14915174400 4 := block (n:=25) z_3_1_1_1_14_69 (by decide)
private lemma b_3_1_1_1_15 : barrier 15116601305 14915174400 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16 : barrier 15116601305 14915174400 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1 : certified 15116601305 14915174400 [] := by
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

private lemma row_3_1_1_1 : certified 225620915 219340800 [67] := branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 89940512623 (by decide)) (takeCase (fun _ => quick 8724424525669 (by decide)) (takeCase (fun _ => quick 809065461633847 (by decide)) (capEnd (by decide))))))

private lemma row_3_1_1_2 : certified 10604183005 10313587200 [67] := branch (takeCase (fun _ => quick 1689441923 (by decide)) (takeCase (fun _ => quick 6361107145409 (by decide)) (takeCase (fun _ => quick 61360266746027 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_1_3 : certified 498396601235 484743168000 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 23424640258045 22782933465600 [67] := branch (takeCase (fun _ => quick 76933622155427 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1 : certified 4800445 4569600 [47, 67] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))

private lemma row_3_1_2_1 : certified 5189281045 5053977600 [67] := branch (takeCase (fun _ => quick 20856076667 (by decide)) (takeCase (fun _ => quick 3983584872041 (by decide)) (takeCase (fun _ => quick 16417944888803 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_2_2 : certified 243896209115 237642238400 [67] := branch (takeCase (fun _ => quick 2053478771061 (by decide)) (takeCase (fun _ => quick 18599375003623 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_3 : certified 11463121828405 11169290496000 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 538766725935035 524956758603200 [67] := branch (takeCase (fun _ => quick 182405589635669 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2 : certified 110410235 105291200 [47, 67] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_1_3_1 : certified 119353464035 116250624000 [67] := branch (takeCase (fun _ => quick 1555867757629 (by decide)) (takeCase (fun _ => quick 5560915810687 (by decide)) (takeCase (fun _ => quick 2538868230691861 (by decide)) (capEnd (by decide)))))

private lemma row_3_1_3_2 : certified 5609612809645 5466201216000 [67] := branch (takeCase (fun _ => quick 40904555668307 (by decide)) (takeCase (fun _ => quick 2137356729599921 (by decide)) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 263651802053315 256913879040000 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3 : certified 2539435405 2421888000 [47, 67] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_4_1 : certified 2745129672805 2673773491200 [67] := branch (takeCase (fun _ => quick 23645851338443 (by decide)) (takeCase (fun _ => quick 2279166171930329 (by decide)) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 129021094621835 125723057700800 [67] := branch (takeCase (fun _ => quick 661973805717029 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4 : certified 58407014315 55703614400 [47, 67] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 63137982474515 61496799436800 [67] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [47, 67] := branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [47, 67] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 47, 67] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1 : certified 4286797385 4178442240 [67] := branch (takeCase (fun _ => quick 43487826271 (by decide)) (takeCase (fun _ => quick 2851307097781 (by decide)) (takeCase (fun _ => quick 36904487385511 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_2 : certified 201479477095 196473836160 [67] := branch (takeCase (fun _ => quick 386924432849 (by decide)) (takeCase (fun _ => quick 152562137123675 (by decide)) (takeCase (fun _ => quick 11778624368743433 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_1_3 : certified 9469535423465 9234357350400 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 445068164902855 434014882519680 [67] := branch (takeCase (fun _ => quick 1338841254669617 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1 : certified 91208455 87050880 [47, 67] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_3_2_2_1 : certified 98596339855 96278273280 [67] := branch (takeCase (fun _ => quick 406267092473 (by decide)) (takeCase (fun _ => quick 83339363878163 (by decide)) (takeCase (fun _ => quick 2358528586433777 (by decide)) (capEnd (by decide)))))

private lemma row_3_2_2_2 : certified 4634027973185 4527084641520 [67] := branch (takeCase (fun _ => quick 53060772138967 (by decide)) (takeCase (fun _ => quick 56265630788461 (by decide)) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 217799314739695 212774983948800 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2 : certified 2097794465 2005797360 [47, 67] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_2_3_1 : certified 2267715816665 2214574387200 [67] := branch (takeCase (fun _ => quick 1047135063151 (by decide)) (takeCase (fun _ => quick 2003041971410533 (by decide)) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 106582643383255 104131133164800 [67] := branch (takeCase (fun _ => quick 960360682827713 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3 : certified 48249272695 46136966400 [47, 67] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 52157463783295 50935385007360 [67] := branch (takeCase (fun _ => quick 463058675891561 (by decide)) (capEnd (by decide)))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [47, 67] := branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [47, 67] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 47, 67] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1 : certified 81449150315 79401369600 [67] := branch (takeCase (fun _ => quick 896626240261 (by decide)) (takeCase (fun _ => quick 37696324417303 (by decide)) (takeCase (fun _ => quick 2319567801948829 (by decide)) (capEnd (by decide)))))

private lemma row_3_3_1_2 : certified 3828110064805 3733518566400 [67] := branch (takeCase (fun _ => quick 32439247648523 (by decide)) (takeCase (fun _ => quick 3257739503181209 (by decide)) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 179921173045835 175477026816000 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1 : certified 1732960645 1654195200 [47, 67] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_3_2_1 : certified 1873330457245 1829539891200 [67] := branch (takeCase (fun _ => quick 7075671212867 (by decide)) (takeCase (fun _ => quick 907661158017281 (by decide)) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 88046531490515 86026490300800 [67] := branch (takeCase (fun _ => quick 42987730570541 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2 : certified 39858094835 38115414400 [47, 67] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 43086600516635 42082725888000 [67] := branch (takeCase (fun _ => quick 229184847537589 (by decide)) (capEnd (by decide)))

private lemma row_3_3_3 : certified 916736181205 876723456000 [47, 67] := branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_4_1 : certified 990991811882605 967906003814400 [67] := branch (takeCase (fun _ => quick 5268919107779603 (by decide)) (capEnd (by decide)))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [47, 67] := branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [47, 67] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 47, 67] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1 : certified 1547533855985 1508636989440 [67] := branch (takeCase (fun _ => quick 4469524364167 (by decide)) (takeCase (fun _ => quick 464272059272557 (by decide)) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 72734091231295 70937368440960 [67] := branch (takeCase (fun _ => quick 238492374231593 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1 : certified 32926252255 31429937280 [47, 67] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_4_2_1 : certified 35593278687655 34761510631680 [67] := branch (takeCase (fun _ => quick 425894516249105 (by decide)) (capEnd (by decide)))

private lemma row_3_4_2 : certified 757303801865 724198138160 [47, 67] := branch (takeCase row_3_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_3_1 : certified 818645409816065 799577604403200 [67] := branch (takeCase (fun _ => quick 10725250460453911 (by decide)) (capEnd (by decide)))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [47, 67] := branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [47, 67] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 47, 67] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 29403143263715 28664113766400 [67] := branch (takeCase (fun _ => quick 387948665376061 (by decide)) (capEnd (by decide)))

private lemma row_3_5_1 : certified 625598792845 597169036800 [47, 67] := branch (takeCase row_3_5_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 676272295065445 660468954700800 [67] := branch (takeCase (fun _ => quick 1438482749509067 (by decide)) (capEnd (by decide)))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [47, 67] := branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [47, 67] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 47, 67] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 558659722010585 544618172528640 [67] := branch (takeCase (fun _ => quick 2162149819025263 (by decide)) (capEnd (by decide)))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [47, 67] := branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [47, 67] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 47, 67] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [47, 67] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 47, 67] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [47, 67] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 47, 67] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 47, 67] := branch (capEnd (by decide))

private lemma row_3_10 : certified 67349762841943985 61610403595057520 [23, 47, 67] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 47, 67] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))

private lemma row_4_1_1_1 : certified 2933071895 2851522560 [67] := branch (takeCase (fun _ => quick 26382070273 (by decide)) (takeCase (fun _ => quick 956981693035 (by decide)) (takeCase (fun _ => quick 77579552880313 (by decide)) (takeCase (fun _ => quick 2239572555266899 (by decide)) (capEnd (by decide))))))

private lemma row_4_1_1_2 : certified 137854379065 134080967040 [67] := branch (takeCase (fun _ => quick 1490885318351 (by decide)) (takeCase (fun _ => quick 39195907688453 (by decide)) (takeCase (fun _ => quick 6584222653520279 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_1_3 : certified 6479155816055 6301864857600 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 304520323354585 296187707713920 [67] := branch (takeCase (fun _ => quick 2390414838111599 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1 : certified 62405785 59406720 [47, 67] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_4_1_2_1 : certified 67460653585 65703832320 [67] := branch (takeCase (fun _ => quick 506631078311 (by decide)) (takeCase (fun _ => quick 50809176415181 (by decide)) (takeCase (fun _ => quick 504614362184111 (by decide)) (capEnd (by decide)))))

private lemma row_4_1_2_2 : certified 3170650718495 3089448948880 [67] := branch (takeCase (fun _ => quick 13645279859529 (by decide)) (takeCase (fun _ => quick 1802625066612691 (by decide)) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 149020583769265 145205469427200 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2 : certified 1435333055 1368829840 [47, 67] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_1_3_1 : certified 1551595032455 1511306956800 [67] := branch (takeCase (fun _ => quick 6712191148273 (by decide)) (takeCase (fun _ => quick 1186539302142139 (by decide)) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 72924966525385 71062912531200 [67] := branch (takeCase (fun _ => quick 287540339240159 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3 : certified 33012660265 31485561600 [47, 67] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 35686685746465 34760178819840 [67] := branch (takeCase (fun _ => quick 295021974473783 (by decide)) (capEnd (by decide)))

private lemma row_4_1_4 : certified 759291186095 724170392080 [47, 67] := branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_5_1 : certified 820793772168695 799484231669760 [67] := branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [47, 67] := branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [47, 67] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 47, 67] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1 : certified 55728366005 54321504768 [67] := branch (takeCase (fun _ => quick 3135992240155 (by decide)) (takeCase (fun _ => quick 22004044542793 (by decide)) (takeCase (fun _ => quick 2698902403215235 (by decide)) (capEnd (by decide)))))

private lemma row_4_2_1_2 : certified 2619233202235 2554242422112 [67] := branch (takeCase (fun _ => quick 17209781100245 (by decide)) (takeCase (fun _ => quick 11374832090366375 (by decide)) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 123103960505045 120050525537280 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1 : certified 1185709915 1131698016 [47, 67] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_4_2_2_1 : certified 1281752418115 1251658005696 [67] := branch (takeCase (fun _ => quick 68185053965213 (by decide)) (takeCase (fun _ => quick 1201899477255455 (by decide)) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 60242363651405 58854002476164 [67] := branch (takeCase (fun _ => quick 915130020462163 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2 : certified 27271328045 26076208452 [47, 67] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_3_1 : certified 29480305616645 28790397527040 [67] := branch (takeCase (fun _ => quick 93818858824555 (by decide)) (capEnd (by decide)))

private lemma row_4_2_3 : certified 627240545035 599799948480 [47, 67] := branch (takeCase row_4_2_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 678047029182835 662181406517952 [67] := branch (takeCase (fun _ => quick 494486146816205 (by decide)) (capEnd (by decide)))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [47, 67] := branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [47, 67] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 47, 67] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1 : certified 1058838954095 1032251166720 [67] := branch (takeCase (fun _ => quick 1274894819545 (by decide)) (takeCase (fun _ => quick 819872962397875 (by decide)) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 49765430842465 48537310068480 [67] := branch (takeCase (fun _ => quick 184551538682231 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1 : certified 22528488385 21505232640 [47, 67] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_2_1 : certified 24353295944185 23784787299840 [67] := branch (takeCase (fun _ => quick 97613637577871 (by decide)) (capEnd (by decide)))

private lemma row_4_3_2 : certified 518155232855 495516402080 [47, 67] := branch (takeCase row_4_3_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 560125806716255 547093118361600 [67] := branch (takeCase (fun _ => quick 3397825134389833 (by decide)) (capEnd (by decide)))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [47, 67] := branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [47, 67] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 47, 67] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 20117940127805 19612914743808 [67] := branch (takeCase (fun _ => quick 658653309415651 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 945543186006835 922215595349472 [67] := branch (takeCase (fun _ => quick 18657723773751821 (by decide)) (capEnd (by decide)))

private lemma row_4_4_1 : certified 428041279315 408602390496 [47, 67] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 462712622939515 451914243888576 [67] := branch (takeCase (fun _ => quick 4430741602400021 (by decide)) (capEnd (by decide)))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [47, 67] := branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [47, 67] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 47, 67] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 382240862428295 372645522708480 [67] := branch (takeCase (fun _ => quick 4137479005611505 (by decide)) (capEnd (by decide)))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [47, 67] := branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [47, 67] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 47, 67] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [47, 67] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 47, 67] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [47, 67] := branch (capEnd (by decide))

private lemma row_4_7_2 : certified 67526508100896455 64576688551869760 [47, 67] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 47, 67] := branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))

private lemma row_4_8_1 : certified 55782767561610115 53249493637061856 [47, 67] := branch (capEnd (by decide))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 47, 67] := branch (takeCase row_4_8_1 (capEnd (by decide)))

private lemma row_4_9 : certified 46081416681330095 42155849129464400 [23, 47, 67] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 47, 67] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))

private lemma row_5_1_1_1 : certified 38129934635 37069885440 [67] := branch (takeCase (fun _ => quick 224306849989 (by decide)) (takeCase (fun _ => quick 33451339511383 (by decide)) (takeCase (fun _ => quick 839481851427421 (by decide)) (capEnd (by decide)))))

private lemma row_5_1_1_2 : certified 1792106927845 1743056904960 [67] := branch (takeCase (fun _ => quick 15884394053963 (by decide)) (takeCase (fun _ => quick 1557510135174233 (by decide)) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 84229025608715 81924446822400 [67] := branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1 : certified 811275205 772289280 [47, 67] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_5_1_2_1 : certified 876988496605 854151943680 [67] := branch (takeCase (fun _ => quick 1189756767107 (by decide)) (takeCase (fun _ => quick 94670541459905 (by decide)) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 41218459340435 40162936185120 [67] := branch (takeCase (fun _ => quick 355887730517869 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2 : certified 18659329715 17794832160 [47, 67] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_3_1 : certified 20170735421915 19647039283200 [67] := branch (takeCase (fun _ => quick 156773103994741 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 948024564830005 923820159628800 [67] := branch (takeCase (fun _ => quick 11652462309973403 (by decide)) (capEnd (by decide)))

private lemma row_5_1_3 : certified 429164583445 409313318400 [47, 67] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 463926914704045 451883448092160 [67] := branch (takeCase (fun _ => quick 5022988908675155 (by decide)) (capEnd (by decide)))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [47, 67] := branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [47, 67] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 47, 67] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1 : certified 724468758065 706181317632 [67] := branch (takeCase (fun _ => quick 28343733751495 (by decide)) (takeCase (fun _ => quick 358731009353005 (by decide)) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 34050031629055 33205234039488 [67] := branch (takeCase (fun _ => quick 1156794664174313 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1 : certified 15414228895 14712110784 [47, 67] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_2_1 : certified 16662781435495 16271594527104 [67] := branch (takeCase (fun _ => quick 805572857032913 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2_2 : certified 783150727468265 765103934326536 [67] := branch (takeCase (fun _ => quick 34839996605684191 (by decide)) (capEnd (by decide)))

private lemma row_5_2_2 : certified 354527264585 338991552648 [47, 67] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 383243973016385 374276098344960 [67] := branch (takeCase (fun _ => quick 4027497744898903 (by decide)) (capEnd (by decide)))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [47, 67] := branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [47, 67] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 47, 67] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 13764906403235 13419298529280 [67] := branch (takeCase (fun _ => quick 121605618263293 (by decide)) (takeCase (fun _ => quick 9263213990023615 (by decide)) (capEnd (by decide))))

private lemma row_5_3_1_2 : certified 646950600952045 630986599595520 [67] := branch (takeCase (fun _ => quick 6470746348091027 (by decide)) (capEnd (by decide)))

private lemma row_5_3_1 : certified 292870349005 279568719360 [47, 67] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 316592847274405 309203003612160 [67] := branch (takeCase (fun _ => quick 2837381534751755 (by decide)) (capEnd (by decide)))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [47, 67] := branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [47, 67] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 47, 67] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1 : certified 261533221661465 254968525550592 [67] := branch (takeCase (fun _ => quick 12821566219450543 (by decide)) (capEnd (by decide)))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [47, 67] := branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [47, 67] := branch (capEnd (by decide))

private lemma row_5_4_4 : certified 67703717190532865 64751603128130856 [47, 67] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 47, 67] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [47, 67] := branch (capEnd (by decide))

private lemma row_5_5_3 : certified 55929157679135845 53490292388467200 [47, 67] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 47, 67] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [47, 67] := branch (capEnd (by decide))

private lemma row_5_6_2 : certified 46202347647981785 44184159861881928 [47, 67] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 47, 67] := branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))

private lemma row_5_7_1 : certified 38167156752680605 36433954644433920 [47, 67] := branch (capEnd (by decide))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 47, 67] := branch (takeCase row_5_7_1 (capEnd (by decide)))

private lemma row_5_8 : certified 31529390360910065 28843547428452456 [23, 47, 67] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 47, 67] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))

private lemma row_6_1_1_1 : certified 495689150255 481908602880 [67] := branch (takeCase (fun _ => quick 1981567608217 (by decide)) (takeCase (fun _ => quick 62533840696051 (by decide)) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 23297390061985 22659744097920 [67] := branch (takeCase (fun _ => quick 186513277105847 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1 : certified 10546577665 10039762560 [47, 67] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 11400850455865 11103977391360 [67] := branch (takeCase (fun _ => quick 108487654030799 (by decide)) (takeCase (fun _ => quick 777704372870021 (by decide)) (capEnd (by decide))))

private lemma row_6_1_2_2 : certified 535839971425655 522118270256240 [67] := branch (takeCase (fun _ => quick 5483196050107681 (by decide)) (capEnd (by decide)))

private lemma row_6_1_2 : certified 242571286295 231332862320 [47, 67] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 262219560484895 255411559526400 [67] := branch (takeCase (fun _ => quick 2157383027876617 (by decide)) (capEnd (by decide)))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [47, 67] := branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [47, 67] := branch (capEnd (by decide))

private lemma row_6_1_6 : certified 67881391328079095 64741740598647920 [47, 67] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 47, 67] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))

private lemma row_6_2_1_1 : certified 9418093854845 9180358884864 [67] := branch (takeCase (fun _ => quick 308916398479651 (by decide)) (takeCase (fun _ => quick 13740208847935393 (by decide)) (capEnd (by decide))))

private lemma row_6_2_1_2 : certified 442650411177715 431668125065376 [67] := branch (takeCase (fun _ => quick 28118394209061197 (by decide)) (capEnd (by decide)))

private lemma row_6_2_1 : certified 200384975635 191257476768 [47, 67] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 216616158661435 211530769305408 [67] := branch (takeCase (fun _ => quick 7751143200905429 (by decide)) (capEnd (by decide)))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [47, 67] := branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [47, 67] := branch (capEnd (by decide))

private lemma row_6_2_5 : certified 56075931966674035 53623050018920928 [47, 67] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 47, 67] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))

private lemma row_6_3_1_1 : certified 178943783242055 174450914242560 [67] := branch (takeCase (fun _ => quick 1959765716896945 (by decide)) (capEnd (by decide)))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [47, 67] := branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [47, 67] := branch (capEnd (by decide))

private lemma row_6_3_4 : certified 46323595972469855 44303414862602080 [47, 67] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 47, 67] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [47, 67] := branch (capEnd (by decide))

private lemma row_6_4_3 : certified 38267318412040315 36598614104178240 [47, 67] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 47, 67] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_5_2 : certified 31612132601250695 30231272446564560 [47, 67] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 47, 67] := branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))

private lemma row_6_6_1 : certified 26114370409728835 24928500023929248 [47, 67] := branch (capEnd (by decide))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 47, 67] := branch (takeCase row_6_6_1 (capEnd (by decide)))

private lemma row_6_7 : certified 21572740773254255 19735062539860160 [23, 47, 67] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 47, 67] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))

private lemma row_7_1_1_1 : certified 6443958953315 6264811929600 [67] := branch (takeCase (fun _ => quick 30442865953981 (by decide)) (takeCase (fun _ => quick 4365008585502463 (by decide)) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 302866070805805 294576677606400 [67] := branch (takeCase (fun _ => quick 1879498141706963 (by decide)) (capEnd (by decide)))

private lemma row_7_1_1 : certified 137105509645 130516915200 [47, 67] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 148211055926245 144351708211200 [67] := branch (takeCase (fun _ => quick 1795956155320907 (by decide)) (capEnd (by decide)))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [47, 67] := branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [47, 67] := branch (capEnd (by decide))

private lemma row_7_1_5 : certified 38367742924566445 36593158031539200 [47, 67] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 47, 67] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))

private lemma row_7_2_1_1 : certified 122435220112985 119344667258880 [67] := branch (takeCase (fun _ => quick 1190610804029935 (by decide)) (capEnd (by decide)))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [47, 67] := branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_4 : certified 31695091981163585 30308676387087840 [47, 67] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 47, 67] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_3_3 : certified 26182902071396005 25040975350272000 [47, 67] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 47, 67] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_4_2 : certified 21629353885066265 20684547222125920 [47, 67] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 47, 67] := branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [47, 67] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 47, 67] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 47, 67] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 47, 67] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 83771466393095 81442555176960 [67] := branch (takeCase (fun _ => quick 879065918899057 (by decide)) (capEnd (by decide)))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [47, 67] := branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_4 : certified 21686115566059295 20683086271811280 [47, 67] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 47, 67] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [47, 67] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 47, 67] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [47, 67] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 47, 67] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [47, 67] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 47, 67] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 47, 67] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 47, 67] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [47, 67] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 47, 67] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [47, 67] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 47, 67] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [47, 67] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 47, 67] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 47, 67] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 47, 67] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [47, 67] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [47, 67] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 47, 67] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [47, 67] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 47, 67] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 47, 67] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 47, 67] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [47, 67] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 47, 67] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 47, 67] := branch (capEnd (by decide))

private lemma row_11_3 : certified 61462140713498915 56226045428918400 [23, 47, 67] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 47, 67] := branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))

private lemma row_12_1_1 : certified 50906315992620985 48460017054760320 [47, 67] := branch (capEnd (by decide))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 47, 67] := branch (takeCase row_12_1_1 (capEnd (by decide)))

private lemma row_12_2 : certified 42053043646078205 38465138537216004 [23, 47, 67] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 47, 67] := branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))

private lemma row_13_1 : certified 28773135126264035 26249175904661920 [23, 47, 67] := branch (capEnd (by decide))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 47, 67] := branch (takeCase row_13_1 (capEnd (by decide)))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 47, 67] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 47, 67] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 47, 57, 65, 67, 69, 95, 115, 141, 195, 201, 235, 247, 285, 299, 335, 345, 437, 611, 705, 741, 871, 893, 897, 1005, 1081, 1235, 1273, 1311, 1495, 1541, 1833, 2185, 2613, 2679, 3055, 3149, 3243, 3705, 3819, 4355, 4465, 4485, 4623, 5405, 5681, 6365, 6555, 7705, 9165, 9447, 11609, 13065, 13395, 14053, 15745, 16215, 16549, 17043, 19095, 20033, 20539, 23115, 28405, 29279, 34827, 40937, 42159, 47235, 49647, 58045, 59831, 60099, 61617, 70265, 72427, 82745, 85215, 87837, 100165, 102695, 122811, 146395, 174135, 179493, 204685, 210795, 217281, 248235, 267007, 299155, 300495, 308085, 362135, 380627, 439185, 614055, 777803, 801021, 897465, 941551, 1086405, 1141881, 1335035, 1376113, 1903135, 2333409, 2824653, 3889015, 4005105, 4128339, 4707755, 5709405, 6880565, 11667045, 14123265, 17889469, 20641695, 53668407, 89447345]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 268342035 47 50 258075885 0 0 coinsK := by decide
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
    let n := 15*13^d*19^e*23^f*47^g*67^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*47^g*67^h
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 47 g*geomSum 67 h
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 268342035 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 47)) (Nat.le_self_pow hh.ne' 67))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 69^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 69^8 ≤ m := by
      rw [show 69^8=69^7*69 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 268342035*69^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 69 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 69) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=47) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=67) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*47^g*67^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*47^g) (67^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (47^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 47),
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
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 268342035 vl (by decide)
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*47^(g-1)*67^(h-1)*m
  have en : 3*N*m = 268342035*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 67) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (53668407*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 268342035*M = 53668407*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (53668407*M) := (show Odd 53668407 by decide).mul
    (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 47 by decide).pow).mul (show Odd 67 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (47, 1, false), (67, 1, false)] 69 2 (10 ^ 21) := by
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
  have en : n = 15*13^e2*19^e3*23^e4*47^e5*67^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := caseK
