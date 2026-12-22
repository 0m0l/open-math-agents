import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1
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

private def limit (N D : ℕ) := max 129 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 3*N*129*(3000000*129) ∨ N≤D ∨
  let u := limit N D
  D*(u+1)*(3000000*129+1) ≤ N*u*(3000000*129) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*129+1) ≤ N*u^2*(3000000*129))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 129 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 3*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 3*N) (sz : 10^21 ≤ B*129^3*(3000000*129)) :
    q ≤ 3000000*p := by
  by_contra! h
  have tq : 3000000*129 ≤ q := by omega
  have pp : 129 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 3000000*129 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 129^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<129) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 129^3 ≤ p^a*q^(b-1) := by
      have l : 129^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 129^3=129*129^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 129 ≤ u := le_max_left _ _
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
  have upper : D*geomSum p a*(3000000*129+1) ≤ N*p^a*(3000000*129) := by
    have t : D*(u+1)*(3000000*129+1) ≤ N*u*(3000000*129) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(3000000*129+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-3000000*129 ≤ q-3000000*129 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    129 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 129 n)
    (cap : 10^21 ≤ 3*(N*(129+2*n)^a)*(129+2*n) ∨
      D*(129+2*n)^2 ≤ N*(128+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 129+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (128+2*n) (by omega)
      rw [show 128+2*n+1 = 129+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (128+2*n)^2*x) eq
      have pos : 0 < (128+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-64) (by omega)
  rw [show 129+2*(k-64)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x : ℕ) (h : withinRange N D ∧
    (N≤D ∨ D*129^2≤N*128^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 3*N*129^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ 3*N*129^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil => exact fun h => False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ 3*(N*x^k)*129^2) :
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
private lemma z_1_1_1_1_1_11_129 : safe 7492642495 7486832640 1 129 48 :=
  scan_sound 7492642495 7486832640 1 129 [(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_225 : safe 7492642495 7486832640 1 225 48 :=
  scan_sound 7492642495 7486832640 1 225 [(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_321 : safe 7492642495 7486832640 1 321 48 :=
  scan_sound 7492642495 7486832640 1 321 [(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_417 : safe 7492642495 7486832640 1 417 48 :=
  scan_sound 7492642495 7486832640 1 417 [(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_513 : safe 7492642495 7486832640 1 513 48 :=
  scan_sound 7492642495 7486832640 1 513 [(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_609 : safe 7492642495 7486832640 1 609 48 :=
  scan_sound 7492642495 7486832640 1 609 [(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_705 : safe 7492642495 7486832640 1 705 48 :=
  scan_sound 7492642495 7486832640 1 705 [(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_801 : safe 7492642495 7486832640 1 801 48 :=
  scan_sound 7492642495 7486832640 1 801 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_897 : safe 7492642495 7486832640 1 897 48 :=
  scan_sound 7492642495 7486832640 1 897 [(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_993 : safe 7492642495 7486832640 1 993 48 :=
  scan_sound 7492642495 7486832640 1 993 [(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_1089 : safe 7492642495 7486832640 1 1089 48 :=
  scan_sound 7492642495 7486832640 1 1089 [(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_1185 : safe 7492642495 7486832640 1 1185 48 :=
  scan_sound 7492642495 7486832640 1 1185 [(3,0),(0,0),(29,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(11,0),(3,0),(29,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_1281 : safe 7492642495 7486832640 1 1281 48 :=
  scan_sound 7492642495 7486832640 1 1281 [(3,0),(0,0),(5,0),(3,0),(1348480257571,0),(95,0),(3,0),(5,0),(1888069570187,0),(3,0),(155,0),(964552318589,0),(3,0),(1426281196897,0),(7,0),(3,0),(13,0),(5,0),(3,0),(247811375821,0),(877855834307,0),(3,0),(5,0),(725104590005,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(286537254859,0),(29,0),(3,0),(95,0),(37,0),(3,0),(1527974801527,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_1377 : safe 7492642495 7486832640 1 1377 48 :=
  scan_sound 7492642495 7486832640 1 1377 [(3,0),(7,0),(394025384735,0),(3,0),(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0),(1944641412701,0),(3,0),(23,0),(5,0),(3,0),(861609617851,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(905259658901,0),(3,0),(1233372569017,0),(65,0),(3,0),(1938442899187,0),(5,0),(3,0),(537690946021,0),(11,0),(3,0),(5,0),(372294831437,0),(3,0),(1004434753969,0),(959905771655,0),(3,0),(31,0),(197081809241,0),(3,0),(7,0),(5,0),(3,0),(13,0),(115,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_1473 : safe 7492642495 7486832640 1 1473 48 :=
  scan_sound 7492642495 7486832640 1 1473 [(3,0),(5,0),(7,0),(3,0),(1235,0),(1125506755409,0),(3,0),(155,0),(1995873983051,0),(3,0),(428052306895,0),(5,0),(3,0),(339122100001,0),(19,0),(3,0),(5,0),(11,0),(3,0),(1665091445389,0),(17,0),(3,0),(37,0),(7,0),(3,0),(635,0),(5,0),(3,0),(11,0),(1992485340353,0),(3,0),(5,0),(29,0),(3,0),(23,0),(1302594414893,0),(3,0),(7,0),(155,0),(3,0),(2298763309963,0),(5,0),(3,0),(65,0),(7,0),(3,0),(5,0),(1367566777445,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_1569 : safe 7492642495 7486832640 1 1569 48 :=
  scan_sound 7492642495 7486832640 1 1569 [(3,0),(1807019302153,0),(11,0),(3,0),(19,0),(2108652470321,0),(3,0),(545851154869,0),(5,0),(3,0),(7,0),(37,0),(3,0),(5,0),(728715920855,0),(3,0),(103573663099,0),(7,0),(3,0),(335,0),(115,0),(3,0),(909815913127,0),(5,0),(3,0),(112660458361,0),(1310841442895,0),(3,0),(5,0),(2310122765729,0),(3,0),(7,0),(23,0),(3,0),(65,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(2111545294163,0),(3,0),(11,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_1665 : safe 7492642495 7486832640 1 1665 48 :=
  scan_sound 7492642495 7486832640 1 1665 [(3,0),(2022323334121,0),(958827797951,0),(3,0),(7,0),(5,0),(3,0),(23,0),(41,0),(3,0),(5,0),(7,0),(3,0),(19,0),(837101339831,0),(3,0),(415438517083,0),(1797626014601,0),(3,0),(13,0),(5,0),(3,0),(95,0),(29,0),(3,0),(5,0),(17,0),(3,0),(2093803938451,0),(1595853831809,0),(3,0),(11,0),(7,0),(3,0),(2587589374207,0),(5,0),(3,0),(37,0),(4355,0),(3,0),(5,0),(2185,0),(3,0),(17,0),(839562262835,0),(3,0),(7,0),(934557650981,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_1761 : safe 7492642495 7486832640 1 1761 48 :=
  scan_sound 7492642495 7486832640 1 1761 [(3,0),(41,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0),(635,0),(3,0),(13,0),(1764440321501,0),(3,0),(2523760628161,0),(863192923031,0),(3,0),(11,0),(5,0),(3,0),(7,0),(1043196426275,0),(3,0),(5,0),(13,0),(3,0),(535986149689,0),(7,0),(3,0),(23,0),(17,0),(3,0),(95,0),(5,0),(3,0),(31,0),(1108692413645,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(3609283357,0),(43,0),(3,0),(17,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_1857 : safe 7492642495 7486832640 1 1857 48 :=
  scan_sound 7492642495 7486832640 1 1857 [(3,0),(11,0),(95,0),(3,0),(5,0),(2650035629777,0),(3,0),(65,0),(961398886859,0),(3,0),(2031692676943,0),(2019533895101,0),(3,0),(7,0),(5,0),(3,0),(1508679649051,0),(31,0),(3,0),(5,0),(7,0),(3,0),(1740581108551,0),(11,0),(3,0),(186779040793,0),(23,0),(3,0),(249956143699,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(115,0),(1184608294631,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(65,0),(2527766561765,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_1953 : safe 7492642495 7486832640 1 1953 48 :=
  scan_sound 7492642495 7486832640 1 1953 [(3,0),(5,0),(19,0),(3,0),(37,0),(13,0),(3,0),(7,0),(11,0),(3,0),(2103591302191,0),(5,0),(3,0),(1333701905281,0),(7,0),(3,0),(5,0),(830127378473,0),(3,0),(11,0),(2278724423651,0),(3,0),(1255007630887,0),(2240051372501,0),(3,0),(1931517634297,0),(5,0),(3,0),(7,0),(1420930134305,0),(3,0),(5,0),(1918995876251,0),(3,0),(43,0),(7,0),(3,0),(65,0),(977570052551,0),(3,0),(19,0),(5,0),(3,0),(2704345326301,0),(13,0),(3,0),(5,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_2049 : safe 7492642495 7486832640 1 2049 48 :=
  scan_sound 7492642495 7486832640 1 2049 [(3,0),(7,0),(65,0),(3,0),(11,0),(29,0),(3,0),(2527534410517,0),(5,0),(3,0),(115,0),(19,0),(3,0),(5,0),(31,0),(3,0),(1285638503131,0),(1478567171849,0),(3,0),(757815296461,0),(95,0),(3,0),(7,0),(5,0),(3,0),(2349768317401,0),(11,0),(3,0),(5,0),(7,0),(3,0),(2822349388549,0),(2692368512891,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(1718843176651,0),(65,0),(3,0),(5,0),(1195020441779,0),(3,0),(2161826629495,0),(335,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_2145 : safe 7492642495 7486832640 1 2145 48 :=
  scan_sound 7492642495 7486832640 1 2145 [(3,0),(19,0),(7,0),(3,0),(3001194089731,0),(5,0),(3,0),(17,0),(115,0),(3,0),(5,0),(11,0),(3,0),(13,0),(41,0),(3,0),(7,0),(3223929808361,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(95,0),(3,0),(115,0),(47,0),(3,0),(1458026349919,0),(5,0),(3,0),(7,0),(1525796972423,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(441502936663,0),(998609083781,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_2241 : safe 7492642495 7486832640 1 2241 48 :=
  scan_sound 7492642495 7486832640 1 2241 [(3,0),(2091231604009,0),(5,0),(3,0),(13,0),(225966010961,0),(3,0),(5,0),(37,0),(3,0),(7,0),(31,0),(3,0),(808712699425,0),(2994153674231,0),(3,0),(402751442587,0),(5,0),(3,0),(43,0),(1603031664515,0),(3,0),(5,0),(65,0),(3,0),(29,0),(155,0),(3,0),(1722013258195,0),(11,0),(3,0),(7,0),(5,0),(3,0),(3063331798591,0),(376859519021,0),(3,0),(5,0),(7,0),(3,0),(11,0),(23,0),(3,0),(13,0),(17,0),(3,0),(2086775721271,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_2337 : safe 7492642495 7486832640 1 2337 48 :=
  scan_sound 7492642495 7486832640 1 2337 [(3,0),(65,0),(2083011488735,0),(3,0),(5,0),(2483990103857,0),(3,0),(2117909385397,0),(13,0),(3,0),(360050292655,0),(7,0),(3,0),(17,0),(5,0),(3,0),(23,0),(1421706288041,0),(3,0),(5,0),(2101573164899,0),(3,0),(1156939239847,0),(1310210193749,0),(3,0),(7,0),(2933968460111,0),(3,0),(95,0),(5,0),(3,0),(351585934501,0),(7,0),(3,0),(5,0),(29,0),(3,0),(335,0),(19,0),(3,0),(2015,0),(41,0),(3,0),(1471621493341,0),(5,0),(3,0),(7,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_2433 : safe 7492642495 7486832640 1 2433 48 :=
  scan_sound 7492642495 7486832640 1 2433 [(3,0),(5,0),(115,0),(3,0),(165120113827,0),(7,0),(3,0),(659587842709,0),(31,0),(3,0),(11,0),(5,0),(3,0),(353310328801,0),(23,0),(3,0),(5,0),(500786889353,0),(3,0),(7,0),(3150837026627,0),(3,0),(2781554517127,0),(37,0),(3,0),(13,0),(5,0),(3,0),(19,0),(47,0),(3,0),(5,0),(11,0),(3,0),(41,0),(1406725330925,0),(3,0),(23,0),(13,0),(3,0),(7,0),(5,0),(3,0),(11,0),(65,0),(3,0),(5,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_11_2529 : safe 7492642495 7486832640 1 2529 25 :=
  scan_sound 7492642495 7486832640 1 2529 [(3,0),(2096175913417,0),(17,0),(3,0),(43,0),(635,0),(3,0),(2576490290293,0),(5,0),(3,0),(3802624887151,0),(74721610973,0),(3,0),(5,0),(1130594325143,0),(3,0),(13,0),(11,0),(3,0),(17,0),(7,0),(3,0),(31,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_1_11 : barrier 7492642495 7486832640 1 := block (n:=1225) (join (join (join (join z_1_1_1_1_1_11_129 (join z_1_1_1_1_1_11_225 z_1_1_1_1_1_11_321)) (join z_1_1_1_1_1_11_417 (join z_1_1_1_1_1_11_513 z_1_1_1_1_1_11_609))) (join (join z_1_1_1_1_1_11_705 (join z_1_1_1_1_1_11_801 z_1_1_1_1_1_11_897)) (join (join z_1_1_1_1_1_11_993 z_1_1_1_1_1_11_1089) (join z_1_1_1_1_1_11_1185 z_1_1_1_1_1_11_1281)))) (join (join (join z_1_1_1_1_1_11_1377 (join z_1_1_1_1_1_11_1473 z_1_1_1_1_1_11_1569)) (join z_1_1_1_1_1_11_1665 (join z_1_1_1_1_1_11_1761 z_1_1_1_1_1_11_1857))) (join (join z_1_1_1_1_1_11_1953 (join z_1_1_1_1_1_11_2049 z_1_1_1_1_1_11_2145)) (join (join z_1_1_1_1_1_11_2241 z_1_1_1_1_1_11_2337) (join z_1_1_1_1_1_11_2433 z_1_1_1_1_1_11_2529))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_129 : safe 7492642495 7486832640 2 129 48 :=
  scan_sound 7492642495 7486832640 2 129 [(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_225 : safe 7492642495 7486832640 2 225 48 :=
  scan_sound 7492642495 7486832640 2 225 [(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_321 : safe 7492642495 7486832640 2 321 48 :=
  scan_sound 7492642495 7486832640 2 321 [(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_417 : safe 7492642495 7486832640 2 417 48 :=
  scan_sound 7492642495 7486832640 2 417 [(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_513 : safe 7492642495 7486832640 2 513 48 :=
  scan_sound 7492642495 7486832640 2 513 [(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_609 : safe 7492642495 7486832640 2 609 48 :=
  scan_sound 7492642495 7486832640 2 609 [(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_705 : safe 7492642495 7486832640 2 705 48 :=
  scan_sound 7492642495 7486832640 2 705 [(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_801 : safe 7492642495 7486832640 2 801 48 :=
  scan_sound 7492642495 7486832640 2 801 [(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_897 : safe 7492642495 7486832640 2 897 48 :=
  scan_sound 7492642495 7486832640 2 897 [(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_993 : safe 7492642495 7486832640 2 993 48 :=
  scan_sound 7492642495 7486832640 2 993 [(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_1089 : safe 7492642495 7486832640 2 1089 48 :=
  scan_sound 7492642495 7486832640 2 1089 [(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_1185 : safe 7492642495 7486832640 2 1185 48 :=
  scan_sound 7492642495 7486832640 2 1185 [(3,0),(0,0),(29,0),(3,0),(0,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(17,0),(11,0),(3,0),(29,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(0,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_1281 : safe 7492642495 7486832640 2 1281 48 :=
  scan_sound 7492642495 7486832640 2 1281 [(3,0),(0,0),(5,0),(3,0),(0,0),(2384099042641235,0),(3,0),(5,0),(2328040565598683,0),(3,0),(2161658579825555,0),(1235,0),(3,0),(155,0),(7,0),(3,0),(13,0),(5,0),(3,0),(1215125052061931,0),(1867704761026571,0),(3,0),(5,0),(155,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(65,0),(29,0),(3,0),(5636799944459,0),(37,0),(3,0),(736280681135075,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_1377 : safe 7492642495 7486832640 2 1377 48 :=
  scan_sound 7492642495 7486832640 2 1377 [(3,0),(7,0),(65,0),(3,0),(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0),(2406587041300427,0),(3,0),(23,0),(5,0),(3,0),(430534310405435,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(1928933026668443,0),(3,0),(192298735705859,0),(1586824002071699,0),(3,0),(65,0),(5,0),(3,0),(65,0),(11,0),(3,0),(5,0),(153453197892587,0),(3,0),(2945,0),(590836372278659,0),(3,0),(31,0),(65,0),(3,0),(7,0),(5,0),(3,0),(13,0),(2755428676314299,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_1473 : safe 7492642495 7486832640 2 1473 48 :=
  scan_sound 7492642495 7486832640 2 1473 [(3,0),(5,0),(7,0),(3,0),(822433330402379,0),(2371867761938387,0),(3,0),(1071083650094363,0),(95,0),(3,0),(2945,0),(5,0),(3,0),(2835295778057651,0),(19,0),(3,0),(5,0),(11,0),(3,0),(4355,0),(17,0),(3,0),(37,0),(7,0),(3,0),(172261311817283,0),(5,0),(3,0),(11,0),(95,0),(3,0),(5,0),(29,0),(3,0),(23,0),(8255,0),(3,0),(7,0),(571278701837891,0),(3,0),(3112984549266395,0),(5,0),(3,0),(3588180898202507,0),(7,0),(3,0),(5,0),(2156919380346107,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_1569 : safe 7492642495 7486832640 2 1569 48 :=
  scan_sound 7492642495 7486832640 2 1569 [(3,0),(1943734584616163,0),(11,0),(3,0),(19,0),(3076351782150419,0),(3,0),(836555474780507,0),(5,0),(3,0),(7,0),(37,0),(3,0),(5,0),(2099124885688739,0),(3,0),(2180778683604155,0),(7,0),(3,0),(95,0),(2408722897002827,0),(3,0),(1408660046644931,0),(5,0),(3,0),(939903256196483,0),(65,0),(3,0),(5,0),(3816561377043635,0),(3,0),(7,0),(23,0),(3,0),(10385,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(637934184341291,0),(3,0),(11,0),(3443024822807867,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_1665 : safe 7492642495 7486832640 2 1665 48 :=
  scan_sound 7492642495 7486832640 2 1665 [(3,0),(65,0),(2110650921939059,0),(3,0),(7,0),(5,0),(3,0),(23,0),(41,0),(3,0),(5,0),(7,0),(3,0),(19,0),(65,0),(3,0),(3047139728098427,0),(2015,0),(3,0),(13,0),(5,0),(3,0),(2540856949878659,0),(29,0),(3,0),(5,0),(17,0),(3,0),(95,0),(1971871284306419,0),(3,0),(11,0),(7,0),(3,0),(1286477590443251,0),(5,0),(3,0),(37,0),(155,0),(3,0),(5,0),(4567492132316291,0),(3,0),(17,0),(483013355155691,0),(3,0),(7,0),(95,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_1761 : safe 7492642495 7486832640 2 1761 48 :=
  scan_sound 7492642495 7486832640 2 1761 [(3,0),(41,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0),(65,0),(3,0),(13,0),(2059656568903883,0),(3,0),(1389569365810547,0),(4008685919343395,0),(3,0),(11,0),(5,0),(3,0),(7,0),(1158431164892363,0),(3,0),(5,0),(13,0),(3,0),(3813605208943619,0),(7,0),(3,0),(23,0),(17,0),(3,0),(2015,0),(5,0),(3,0),(31,0),(95,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(2933484093260363,0),(43,0),(3,0),(17,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_1857 : safe 7492642495 7486832640 2 1857 48 :=
  scan_sound 7492642495 7486832640 2 1857 [(3,0),(11,0),(1751427488816627,0),(3,0),(5,0),(721138400527571,0),(3,0),(276194931668507,0),(95,0),(3,0),(2830484155638803,0),(2782932911235851,0),(3,0),(7,0),(5,0),(3,0),(2370915598609403,0),(31,0),(3,0),(5,0),(7,0),(3,0),(65,0),(11,0),(3,0),(1235,0),(23,0),(3,0),(335,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(1040738995193939,0),(65,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(95,0),(2088213615138299,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_1953 : safe 7492642495 7486832640 2 1953 48 :=
  scan_sound 7492642495 7486832640 2 1953 [(3,0),(5,0),(19,0),(3,0),(37,0),(13,0),(3,0),(7,0),(11,0),(3,0),(1664863450395347,0),(5,0),(3,0),(65,0),(7,0),(3,0),(5,0),(95,0),(3,0),(11,0),(388903315490891,0),(3,0),(4477206474447299,0),(1269005148307739,0),(3,0),(1682432779977347,0),(5,0),(3,0),(7,0),(65,0),(3,0),(5,0),(5955115865051387,0),(3,0),(43,0),(7,0),(3,0),(1500992928508307,0),(4747331078154755,0),(3,0),(19,0),(5,0),(3,0),(335,0),(13,0),(3,0),(5,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_2049 : safe 7492642495 7486832640 2 2049 48 :=
  scan_sound 7492642495 7486832640 2 2049 [(3,0),(7,0),(5007707159063411,0),(3,0),(11,0),(29,0),(3,0),(1235,0),(5,0),(3,0),(82898848811411,0),(19,0),(3,0),(5,0),(31,0),(3,0),(1104470022583163,0),(65,0),(3,0),(948173103909611,0),(65,0),(3,0),(7,0),(5,0),(3,0),(6386763349670339,0),(11,0),(3,0),(5,0),(7,0),(3,0),(5405561586633659,0),(155,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(6151980263137883,0),(2686592632304003,0),(3,0),(5,0),(5798921427273707,0),(3,0),(65,0),(6101308240309883,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_2145 : safe 7492642495 7486832640 2 2145 48 :=
  scan_sound 7492642495 7486832640 2 2145 [(3,0),(19,0),(7,0),(3,0),(2097411981810827,0),(5,0),(3,0),(17,0),(65,0),(3,0),(5,0),(11,0),(3,0),(13,0),(41,0),(3,0),(7,0),(4843087271334947,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(2536364427840563,0),(3,0),(2047493301308411,0),(47,0),(3,0),(65,0),(5,0),(3,0),(7,0),(3484964873859971,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(155,0),(65,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_2241 : safe 7492642495 7486832640 2 2241 48 :=
  scan_sound 7492642495 7486832640 2 2241 [(3,0),(6154035407664035,0),(5,0),(3,0),(13,0),(5348297401301459,0),(3,0),(5,0),(37,0),(3,0),(7,0),(31,0),(3,0),(2168511972898739,0),(2531359475679971,0),(3,0),(6016108350135035,0),(5,0),(3,0),(43,0),(504276690733451,0),(3,0),(5,0),(95,0),(3,0),(29,0),(7486078782243155,0),(3,0),(65,0),(11,0),(3,0),(7,0),(5,0),(3,0),(6980858731674995,0),(6381238469622827,0),(3,0),(5,0),(7,0),(3,0),(11,0),(23,0),(3,0),(13,0),(17,0),(3,0),(3626719733314403,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_2337 : safe 7492642495 7486832640 2 2337 48 :=
  scan_sound 7492642495 7486832640 2 2337 [(3,0),(3153667237584611,0),(1189742917663667,0),(3,0),(5,0),(4311835962149651,0),(3,0),(3048421377065819,0),(13,0),(3,0),(3392165861490131,0),(7,0),(3,0),(17,0),(5,0),(3,0),(23,0),(6710682141938339,0),(3,0),(5,0),(3609219636571979,0),(3,0),(155,0),(1502483583640091,0),(3,0),(7,0),(486698420045843,0),(3,0),(635,0),(5,0),(3,0),(471635581101179,0),(7,0),(3,0),(5,0),(29,0),(3,0),(3937772870680211,0),(19,0),(3,0),(7958412510025115,0),(41,0),(3,0),(155,0),(5,0),(3,0),(7,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_2433 : safe 7492642495 7486832640 2 2433 48 :=
  scan_sound 7492642495 7486832640 2 2433 [(3,0),(5,0),(8884100729923187,0),(3,0),(335,0),(7,0),(3,0),(65,0),(31,0),(3,0),(11,0),(5,0),(3,0),(3932086715972147,0),(23,0),(3,0),(5,0),(3383687686692323,0),(3,0),(7,0),(65,0),(3,0),(95,0),(37,0),(3,0),(13,0),(5,0),(3,0),(19,0),(47,0),(3,0),(5,0),(11,0),(3,0),(41,0),(8130822535442603,0),(3,0),(23,0),(13,0),(3,0),(7,0),(5,0),(3,0),(11,0),(6122805611028203,0),(3,0),(5,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_12_2529 : safe 7492642495 7486832640 2 2529 25 :=
  scan_sound 7492642495 7486832640 2 2529 [(3,0),(65,0),(17,0),(3,0),(43,0),(2920677997315475,0),(3,0),(5312326394016731,0),(5,0),(3,0),(3715369947378515,0),(65,0),(3,0),(5,0),(1235,0),(3,0),(13,0),(11,0),(3,0),(17,0),(7,0),(3,0),(31,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_1_12 : barrier 7492642495 7486832640 2 := block (n:=1225) (join (join (join (join z_1_1_1_1_1_12_129 (join z_1_1_1_1_1_12_225 z_1_1_1_1_1_12_321)) (join z_1_1_1_1_1_12_417 (join z_1_1_1_1_1_12_513 z_1_1_1_1_1_12_609))) (join (join z_1_1_1_1_1_12_705 (join z_1_1_1_1_1_12_801 z_1_1_1_1_1_12_897)) (join (join z_1_1_1_1_1_12_993 z_1_1_1_1_1_12_1089) (join z_1_1_1_1_1_12_1185 z_1_1_1_1_1_12_1281)))) (join (join (join z_1_1_1_1_1_12_1377 (join z_1_1_1_1_1_12_1473 z_1_1_1_1_1_12_1569)) (join z_1_1_1_1_1_12_1665 (join z_1_1_1_1_1_12_1761 z_1_1_1_1_1_12_1857))) (join (join z_1_1_1_1_1_12_1953 (join z_1_1_1_1_1_12_2049 z_1_1_1_1_1_12_2145)) (join (join z_1_1_1_1_1_12_2241 z_1_1_1_1_1_12_2337) (join z_1_1_1_1_1_12_2433 z_1_1_1_1_1_12_2529))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_13_129 : safe 7492642495 7486832640 3 129 48 :=
  scan_sound 7492642495 7486832640 3 129 [(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_13_225 : safe 7492642495 7486832640 3 225 48 :=
  scan_sound 7492642495 7486832640 3 225 [(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_13_321 : safe 7492642495 7486832640 3 321 48 :=
  scan_sound 7492642495 7486832640 3 321 [(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_13_417 : safe 7492642495 7486832640 3 417 22 :=
  scan_sound 7492642495 7486832640 3 417 [(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0)] (by decide)
private lemma b_1_1_1_1_1_13 : barrier 7492642495 7486832640 3 := block (n:=166) (join (join z_1_1_1_1_1_13_129 z_1_1_1_1_1_13_225) (join z_1_1_1_1_1_13_321 z_1_1_1_1_1_13_417)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_1_14_129 : safe 7492642495 7486832640 4 129 3 :=
  scan_sound 7492642495 7486832640 4 129 [(3,0),(0,0),(7,0)] (by decide)
private lemma b_1_1_1_1_1_14 : barrier 7492642495 7486832640 4 := block (n:=3) z_1_1_1_1_1_14_129 (by decide)
private lemma b_1_1_1_1_1_15 : barrier 7492642495 7486832640 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_1_1_16 : barrier 7492642495 7486832640 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1_1 : certified 7492642495 7486832640 [] := by
  intro _ _
  refine ⟨by decide,?_⟩
  intro a lo hi
  interval_cases a
  · exact b_1_1_1_1_1_11
  · exact b_1_1_1_1_1_12
  · exact b_1_1_1_1_1_13
  · exact b_1_1_1_1_1_14
  · exact b_1_1_1_1_1_15
  · exact b_1_1_1_1_1_16

private lemma row_1_1_1_1_1 : certified 58997185 58490880 [127] := branch (takeCase row_1_1_1_1_1_1 (takeCase (fun _ => quick 143801627717 (by decide)) (takeCase (fun _ => quick 21901704390971 (by decide)) (takeCase (fun _ => quick 1764703301908805 (by decide)) (capEnd (by decide))))))

private lemma row_1_1_1_1_2 : certified 3952811395 3919749120 [127] := branch (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (takeCase (fun _ => quick 155 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_1_3 : certified 264838363465 262624051200 [127] := branch (takeCase (fun _ => quick 1446925739171 (by decide)) (takeCase (fun _ => quick 394759743359453 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_1_4 : certified 17744170352155 17595812290560 [127] := branch (takeCase (fun _ => quick 288905895818273 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_1 : certified 880555 860160 [67, 127] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase row_1_1_1_1_3 (takeCase row_1_1_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_1_1_1_2_1 : certified 1828912735 1815045120 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_1_2_2 : certified 122537153245 121634714880 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_2_3 : certified 8209989267415 8149552588800 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_2 : certified 27297205 26691840 [67, 127] := branch (takeCase row_1_1_1_2_1 (takeCase row_1_1_1_2_2 (takeCase row_1_1_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_1_3_1 : certified 56696294785 56268226560 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_1_1_3_2 : certified 3798651750595 3770798653440 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_3 : certified 846213355 827473920 [67, 127] := branch (takeCase row_1_1_1_3_1 (takeCase row_1_1_1_3_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_1_4_1 : certified 1757585138335 1744316851200 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_4_2 : certified 117758204268445 116894880748800 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_4 : certified 26232614005 25651718400 [67, 127] := branch (takeCase row_1_1_1_4_1 (takeCase row_1_1_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_1_5_1 : certified 54485139288385 54073824215040 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_1_5 : certified 813211034155 795203297280 [67, 127] := branch (takeCase row_1_1_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_1_6 : certified 25209542058805 24651302242560 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_1_7 : certified 781495803822955 764190369546240 [67, 127] := branch (capEnd (by decide))

private lemma row_1_1_1 : certified 28405 26880 [31, 67, 127] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase row_1_1_1_7 (capEnd (by decide)))))))))

private lemma row_1_1_2_1_1 : certified 1356935255 1347727360 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_1_2_1_2 : certified 90914662085 90317552640 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_1_3 : certified 6091282359695 6051295846400 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_1 : certified 20252765 19819520 [67, 127] := branch (takeCase row_1_1_2_1_1 (takeCase row_1_1_2_1_2 (takeCase row_1_1_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_2_2_1 : certified 42064992905 41821664640 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_1_2_2_2 : certified 2818354524635 2802666555360 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_2 : certified 627835715 615024480 [67, 127] := branch (takeCase row_1_1_2_2_1 (takeCase row_1_1_2_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_2_3_1 : certified 1304014780055 1296513720320 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_3_2 : certified 87368990263685 86885485639680 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_3 : certified 19462907165 19066378240 [67, 127] := branch (takeCase row_1_1_2_3_1 (takeCase row_1_1_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_2_4_1 : certified 40424458181705 40191967446400 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_2_4 : certified 603350122115 591058344800 [67, 127] := branch (takeCase row_1_1_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_2_5 : certified 18703853785565 18322809308160 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_2_6 : certified 579819467352515 568007089172320 [67, 127] := branch (capEnd (by decide))

private lemma row_1_1_2_7 : certified 17974403487927965 17608219764961280 [67, 127] := branch (capEnd (by decide))

private lemma row_1_1_2 : certified 653315 619360 [31, 67, 127] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase row_1_1_2_6 (takeCase row_1_1_2_7 (capEnd (by decide)))))))))

private lemma row_1_1_3_1_1 : certified 31209510865 31000166400 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_1_2 : certified 2091037227955 2077467033600 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_1_3 : certified 140099494272985 139190747136000 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_1 : certified 465813595 455884800 [67, 127] := branch (takeCase row_1_1_3_1_1 (takeCase row_1_1_3_1_2 (takeCase row_1_1_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_1_3_2_1 : certified 967494836815 961973913600 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_1_3_2_2 : certified 64822154066605 64466398886400 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_2 : certified 14440221445 14146675200 [67, 127] := branch (takeCase row_1_1_3_2_1 (takeCase row_1_1_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_3_3_1 : certified 29992339941265 29822160076800 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_3_3 : certified 447646864795 438561177600 [67, 127] := branch (takeCase row_1_1_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_3_4 : certified 13877052808645 13595410752000 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_3_5 : certified 430188637067995 421457747558400 [67, 127] := branch (capEnd (by decide))

private lemma row_1_1_3_6 : certified 13335847749107845 13065190188556800 [67, 127] := branch (capEnd (by decide))

private lemma row_1_1_3 : certified 15026245 14246400 [31, 67, 127] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase row_1_1_3_5 (takeCase row_1_1_3_6 (capEnd (by decide))))))))

private lemma row_1_1_4_1_1 : certified 717818749895 713006264320 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_1_4_1_2 : certified 48093856242965 47781905095680 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_1 : certified 10713712685 10485386240 [67, 127] := branch (takeCase row_1_1_4_1_1 (takeCase row_1_1_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_1_4_2_1 : certified 22252381246745 22125475639680 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_4_2 : certified 332125093235 325374641760 [67, 127] := branch (takeCase row_1_1_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_4_3 : certified 10295877890285 10086941562880 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_4_4 : certified 319172214598835 312695516117600 [67, 127] := branch (capEnd (by decide))

private lemma row_1_1_4_5 : certified 9894338652563885 9693561327313920 [67, 127] := branch (capEnd (by decide))

private lemma row_1_1_4 : certified 345603635 327668320 [31, 67, 127] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase row_1_1_4_5 (capEnd (by decide)))))))

private lemma row_1_1_5_1_1 : certified 16509831247585 16399146516480 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_1_5_1 : certified 246415391755 241163919360 [67, 127] := branch (takeCase row_1_1_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_1_5_2 : certified 7638877144405 7483617872640 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_5_3 : certified 236805191476555 231999690424320 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_5_4 : certified 7340960935773205 7191997939526400 [67, 127] := branch (capEnd (by decide))

private lemma row_1_1_5 : certified 7948883605 7536372480 [31, 67, 127] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase row_1_1_5_4 (capEnd (by decide))))))

private lemma row_1_1_6_1 : certified 5667554010365 5546770181120 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_6_2 : certified 175694174321315 172123212182880 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_6_3 : certified 5446519403960765 5335992914237440 [67, 127] := branch (capEnd (by decide))

private lemma row_1_1_6 : certified 182824322915 173336568160 [31, 67, 127] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase row_1_1_6_3 (capEnd (by decide)))))

private lemma row_1_1_7_1 : certified 130353742238395 127575714201600 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_1_7_2 : certified 4040966009390245 3958833881318400 [67, 127] := branch (capEnd (by decide))

private lemma row_1_1_7 : certified 4204959427045 3986741068800 [31, 67, 127] := branch (takeCase row_1_1_7_1 (takeCase row_1_1_7_2 (capEnd (by decide))))

private lemma row_1_1_8_1 : certified 2998136071483085 2934241426672640 [67, 127] := branch (capEnd (by decide))

private lemma row_1_1_8 : certified 96714066822035 91695044583520 [31, 67, 127] := branch (takeCase row_1_1_8_1 (capEnd (by decide)))

private lemma row_1_1_9 : certified 2224423536906805 2108986025422080 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_1_1 : certified 1235 1120 [23, 31, 67, 127] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (capEnd (by decide)))))))))))

private lemma row_1_2_1_1_1 : certified 1120946515 1114251264 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_1_2_1_1_2 : certified 75103416505 74671220736 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_1_3 : certified 5031928905835 5002988175360 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_1 : certified 16730545 16386048 [67, 127] := branch (takeCase row_1_2_1_1_1 (takeCase row_1_2_1_1_2 (takeCase row_1_2_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_1_2_1 : certified 34749341965 34576609536 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_2_2 : certified 2328205911655 2317141318464 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_2_3 : certified 155989796080885 155248976816640 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_2 : certified 518646895 508479552 [67, 127] := branch (takeCase row_1_2_1_2_1 (takeCase row_1_2_1_2_2 (takeCase row_1_2_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_1_3_1 : certified 1077229600915 1071909715968 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_1_3_2 : certified 72174383261305 71833714348032 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_3 : certified 16078053745 15763378176 [67, 127] := branch (takeCase row_1_2_1_3_1 (takeCase row_1_2_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_1_4_1 : certified 33394117628365 33229236015360 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_1_4 : certified 498419666095 488665235520 [67, 127] := branch (takeCase row_1_2_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_1_5 : certified 15451009648945 15148622813184 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_1_6 : certified 478981299117295 469607307720768 [67, 127] := branch (capEnd (by decide))

private lemma row_1_2_1_7 : certified 14848420272636145 14557826539855872 [67, 127] := branch (capEnd (by decide))

private lemma row_1_2_1 : certified 539695 512064 [31, 67, 127] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase row_1_2_1_6 (takeCase row_1_2_1_7 (capEnd (by decide)))))))))

private lemma row_1_2_2_1_1 : certified 25781769845 25674206208 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_1_2 : certified 1727378579615 1720549377792 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_1_3 : certified 115734364834205 115277185873920 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_1 : certified 384802535 377561856 [67, 127] := branch (takeCase row_1_2_2_1_1 (takeCase row_1_2_2_1_2 (takeCase row_1_2_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_2_2_2_1 : certified 799234865195 796702711392 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_2_2_2 : certified 53548735968065 53390797879608 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_2 : certified 11928878585 11716216344 [67, 127] := branch (takeCase row_1_2_2_2_1 (takeCase row_1_2_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_2_3_1 : certified 24776280821045 24698586372096 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_2_3 : certified 369795236135 363214505472 [67, 127] := branch (takeCase row_1_2_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_2_4 : certified 11463652320185 11259661468440 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_2_5 : certified 355373221925735 349049517320448 [67, 127] := branch (capEnd (by decide))

private lemma row_1_2_2_6 : certified 11016569879697785 10820535048732696 [67, 127] := branch (capEnd (by decide))

private lemma row_1_2_2 : certified 12412985 11798808 [31, 67, 127] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase row_1_2_2_5 (takeCase row_1_2_2_6 (capEnd (by decide))))))))

private lemma row_1_2_3_1_1 : certified 592980706435 590553169920 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_2_3_1_2 : certified 39729707331145 39575746990080 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_1 : certified 8850458305 8684605440 [67, 127] := branch (takeCase row_1_2_3_1_1 (takeCase row_1_2_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_2_3_2_1 : certified 18382401899485 18325603054080 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_3_2 : certified 274364207455 269494162560 [67, 127] := branch (takeCase row_1_2_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_3_3 : certified 8505290431105 8354590433280 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_3_4 : certified 263664003364255 258992574825600 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_3_5 : certified 8173584104291905 8028770090987520 [67, 127] := branch (capEnd (by decide))

private lemma row_1_2_3 : certified 285498655 271393920 [31, 67, 127] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase row_1_2_3_5 (capEnd (by decide)))))))

private lemma row_1_2_4_1_1 : certified 13638556248005 13582769335296 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_2_4_1 : certified 203560541015 199746607872 [67, 127] := branch (takeCase row_1_2_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_2_4_2 : certified 6310376771465 6198386925528 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_4_3 : certified 195621679915415 192156236772864 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_4_4 : certified 6064272077377865 5956849582040280 [67, 127] := branch (capEnd (by decide))

private lemma row_1_2_4 : certified 6566469065 6242081496 [31, 67, 127] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase row_1_2_4_4 (capEnd (by decide))))))

private lemma row_1_2_5_1 : certified 4681892443345 4594172663808 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_5_2 : certified 145138665743695 142562920473792 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_5_3 : certified 4499298638054545 4419594102583296 [67, 127] := branch (capEnd (by decide))

private lemma row_1_2_5 : certified 151028788495 143567895744 [31, 67, 127] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase row_1_2_5_3 (capEnd (by decide)))))

private lemma row_1_2_6_1 : certified 107683526196935 105665971950336 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_2_6_2 : certified 3338189312104985 3278947192083864 [67, 127] := branch (capEnd (by decide))

private lemma row_1_2_6 : certified 3473662135385 3302061623448 [31, 67, 127] := branch (takeCase row_1_2_6_1 (takeCase row_1_2_6_2 (capEnd (by decide))))

private lemma row_1_2_7_1 : certified 2476721102529505 2430317355540480 [67, 127] := branch (capEnd (by decide))

private lemma row_1_2_7 : certified 79894229113855 75947417360640 [31, 67, 127] := branch (takeCase row_1_2_7_1 (capEnd (by decide)))

private lemma row_1_2_8 : certified 1837567269618665 1746790599316056 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_1_2 : certified 23465 21336 [23, 31, 67, 127] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (capEnd (by decide))))))))))

private lemma row_1_3_1_1_1 : certified 21297983785 21173698560 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_1_2 : certified 1426964913595 1418949181440 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_1_3 : certified 95606649210865 95069906534400 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_1 : certified 317880355 311377920 [67, 127] := branch (takeCase row_1_3_1_1_1 (takeCase row_1_3_1_1_2 (takeCase row_1_3_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_1_3_1_2_1 : certified 660237497335 657046333440 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_1_2_2 : certified 44235912321445 44031766786560 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_2 : certified 9854291005 9662446080 [67, 127] := branch (takeCase row_1_3_1_2_1 (takeCase row_1_3_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_1_3_1 : certified 20467362417385 20369098014720 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_1_3 : certified 305483021155 299545559040 [67, 127] := branch (takeCase row_1_3_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_1_4 : certified 9469973655805 9285922060800 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_1_5 : certified 293569183329955 287863593615360 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_1_6 : certified 9100644683228605 8923771411806720 [67, 127] := branch (capEnd (by decide))

private lemma row_1_3_1 : certified 10254205 9730560 [31, 67, 127] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase row_1_3_1_5 (takeCase row_1_3_1_6 (capEnd (by decide))))))))

private lemma row_1_3_2_1_1 : certified 489853627055 487877304320 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_3_2_1_2 : certified 32820193012685 32694954055680 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_1 : certified 7311248165 7174666240 [67, 127] := branch (takeCase row_1_3_2_1_1 (takeCase row_1_3_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_3_2_2_1 : certified 15185462438705 15139442599680 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_2_2 : certified 226648693115 222638861760 [67, 127] := branch (takeCase row_1_3_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_2_3 : certified 7026109486565 6902028922880 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_2_4 : certified 217809394083515 213963120817600 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_2_5 : certified 6752091216588965 6632856969553920 [67, 127] := branch (capEnd (by decide))

private lemma row_1_3_2 : certified 235846715 224208320 [31, 67, 127] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase row_1_3_2_5 (capEnd (by decide)))))))

private lemma row_1_3_3_1_1 : certified 11266633422265 11222060236800 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_3_3_1 : certified 168158707795 165030297600 [67, 127] := branch (takeCase row_1_3_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_3_2 : certified 5212919941645 5121096422400 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_3_3 : certified 161600518190995 158759146291200 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_3_4 : certified 5009616063920845 4921538692224000 [67, 127] := branch (capEnd (by decide))

private lemma row_1_3_3 : certified 5424474445 5157196800 [31, 67, 127] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase row_1_3_3_4 (capEnd (by decide))))))

private lemma row_1_3_4_1 : certified 3867650279285 3795709818880 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_3_4_2 : certified 119897158657835 117785620317120 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_4_3 : certified 3716811918392885 3651472845762560 [67, 127] := branch (capEnd (by decide))

private lemma row_1_3_4 : certified 124762912235 118615931840 [31, 67, 127] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase row_1_3_4_3 (capEnd (by decide)))))

private lemma row_1_3_5_1 : certified 88955956423555 87301338808320 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_3_5_2 : certified 2757634649130205 2709069669895680 [67, 127] := branch (capEnd (by decide))

private lemma row_1_3_5 : certified 2869546981405 2728166837760 [31, 67, 127] := branch (takeCase row_1_3_5_1 (takeCase row_1_3_5_2 (capEnd (by decide))))

private lemma row_1_3_6_1 : certified 2045986997741765 2007930805565440 [67, 127] := branch (capEnd (by decide))

private lemma row_1_3_6 : certified 65999580572315 62747837673920 [31, 67, 127] := branch (takeCase row_1_3_6_1 (capEnd (by decide)))

private lemma row_1_3_7 : certified 1517990353163245 1443200266905600 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_1_3 : certified 445835 405440 [23, 31, 67, 127] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (capEnd (by decide)))))))))

private lemma row_1_4_1_1_1 : certified 404661691915 402303197184 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_1_4_1_1_2 : certified 27112333358305 26960230434816 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_1 : certified 6039726745 5916223488 [67, 127] := branch (takeCase row_1_4_1_1_1 (takeCase row_1_4_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_1_4_1_2_1 : certified 12544512449365 12483971087616 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_1_2 : certified 187231529095 183587810112 [67, 127] := branch (takeCase row_1_4_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_1_3 : certified 5804177401945 5691406995456 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_1_4 : certified 179929499460295 176433801741120 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_1_5 : certified 5577814483269145 5469448038856704 [67, 127] := branch (capEnd (by decide))

private lemma row_1_4_1 : certified 194829895 184881984 [31, 67, 127] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase row_1_4_1_5 (capEnd (by decide)))))))

private lemma row_1_4_2_1_1 : certified 9307218914045 9269736168448 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_4_2_1 : certified 138913715135 136319649536 [67, 127] := branch (takeCase row_1_4_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_2_2 : certified 4306325169185 4230169124664 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_2_3 : certified 133496080244735 131139502853632 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_2_4 : certified 4138378487586785 4065328848451640 [67, 127] := branch (capEnd (by decide))

private lemma row_1_4_2 : certified 4481087585 4259989048 [31, 67, 127] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase row_1_4_2_4 (capEnd (by decide))))))

private lemma row_1_4_3_1 : certified 3195015448105 3135598448640 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_4_3_2 : certified 99045478891255 97301539359360 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_3_3 : certified 3070409845628905 3016445707591680 [67, 127] := branch (capEnd (by decide))

private lemma row_1_4_3 : certified 103065014455 97987451520 [31, 67, 127] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase row_1_4_3_3 (capEnd (by decide)))))

private lemma row_1_4_4_1 : certified 73485355306415 72119010828032 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_4_4_2 : certified 2278046014498865 2237943054757368 [67, 127] := branch (capEnd (by decide))

private lemma row_1_4_4 : certified 2370495332465 2253719088376 [31, 67, 127] := branch (takeCase row_1_4_4_1 (takeCase row_1_4_4_2 (capEnd (by decide))))

private lemma row_1_4_5_1 : certified 1690163172047545 1658737495554048 [67, 127] := branch (capEnd (by decide))

private lemma row_1_4_5 : certified 54521392646695 51835546736064 [31, 67, 127] := branch (takeCase row_1_4_5_1 (capEnd (by decide)))

private lemma row_1_4_6 : certified 1253992030873985 1192217582632888 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_1_4 : certified 8470865 7703416 [23, 31, 67, 127] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (capEnd (by decide))))))))

private lemma row_1_5_1_1_1 : certified 7688572146385 7643763671040 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_5_1_1 : certified 114754808155 112408289280 [67, 127] := branch (takeCase row_1_5_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_1_2 : certified 3557399052805 3488169726720 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_1_3 : certified 110279370636955 108136774287360 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_1_4 : certified 3418660489745605 3352243515667200 [67, 127] := branch (capEnd (by decide))

private lemma row_1_5_1 : certified 3701768005 3512759040 [31, 67, 127] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase row_1_5_1_4 (capEnd (by decide))))))

private lemma row_1_5_2_1 : certified 2639360587565 2590074332160 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_5_2_2 : certified 81820178214515 80373244119840 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_2_3 : certified 2536425524649965 2491651507537920 [67, 127] := branch (capEnd (by decide))

private lemma row_1_5_2 : certified 85140664115 80939822880 [31, 67, 127] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase row_1_5_2_3 (capEnd (by decide)))))

private lemma row_1_5_3_1 : certified 60705293513995 59576393318400 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_5_3_2 : certified 1881864098933845 1848729955161600 [67, 127] := branch (capEnd (by decide))

private lemma row_1_5_3 : certified 1958235274645 1861762291200 [31, 67, 127] := branch (takeCase row_1_5_3_1 (takeCase row_1_5_3_2 (capEnd (by decide))))

private lemma row_1_5_4_1 : certified 1396221750821885 1370261730001920 [67, 127] := branch (capEnd (by decide))

private lemma row_1_5_4 : certified 45039411316835 42820679062560 [31, 67, 127] := branch (takeCase row_1_5_4_1 (capEnd (by decide)))

private lemma row_1_5_5 : certified 1035906460287205 984875764803840 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_1_5 : certified 160946435 146364960 [23, 31, 67, 127] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (capEnd (by decide)))))))

private lemma row_1_6_1_1_1 : certified 146082870781315 145231512674304 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_1_6_1_1 : certified 2180341354945 2135757539328 [67, 127] := branch (takeCase row_1_6_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_1_6_1_2 : certified 67590582003295 66275226142272 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_1_3 : certified 2095308042102145 2054598752833536 [67, 127] := branch (capEnd (by decide))

private lemma row_1_6_1 : certified 70333592095 66742423104 [31, 67, 127] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase row_1_6_1_3 (capEnd (by decide)))))

private lemma row_1_6_2_1 : certified 50147851163735 49211413302016 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_6_2_2 : certified 1554583386075785 1527091669028184 [67, 127] := branch (capEnd (by decide))

private lemma row_1_6_2 : certified 1617672618185 1537856665688 [31, 67, 127] := branch (takeCase row_1_6_2_1 (takeCase row_1_6_2_2 (capEnd (by decide))))

private lemma row_1_6_3_1 : certified 1153400576765905 1131951495843840 [67, 127] := branch (capEnd (by decide))

private lemma row_1_6_3 : certified 37206470218255 35373484245120 [31, 67, 127] := branch (takeCase row_1_6_3_1 (capEnd (by decide)))

private lemma row_1_6_4 : certified 855748815019865 813592918572056 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_1_6_5 : certified 19682222745456895 18712639908091584 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_1_6 : certified 3057982265 2780934296 [23, 31, 67, 127] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))

private lemma row_1_7_1_1 : certified 41426485743955 40579393290240 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_1_7_1_2 : certified 1284221058062605 1259229298037760 [67, 127] := branch (capEnd (by decide))

private lemma row_1_7_1 : certified 1336338249805 1268106040320 [31, 67, 127] := branch (takeCase row_1_7_1_1 (takeCase row_1_7_1_2 (capEnd (by decide))))

private lemma row_1_7_2_1 : certified 952809172110965 935016853729280 [67, 127] := branch (capEnd (by decide))

private lemma row_1_7_2 : certified 30735779745515 29219276679040 [31, 67, 127] := branch (takeCase row_1_7_2_1 (capEnd (by decide)))

private lemma row_1_7_3 : certified 706922934146845 672096201369600 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_1_7_4 : certified 16259227485377435 15458265469252480 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_1_7 : certified 58101663035 52837751680 [23, 31, 67, 127] := branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))

private lemma row_1_8_1_1 : certified 787103229135145 771008472557568 [67, 127] := branch (capEnd (by decide))

private lemma row_1_8_1 : certified 25390426746295 24094014767424 [31, 67, 127] := branch (takeCase row_1_8_1_1 (capEnd (by decide)))

private lemma row_1_8_2_1 : certified 18103374270108335 17765320221847296 [67, 127] := branch (capEnd (by decide))

private lemma row_1_8_2 : certified 583979815164785 555166256932728 [31, 67, 127] := branch (takeCase row_1_8_2_1 (capEnd (by decide)))

private lemma row_1_8_3 : certified 13431535748790055 12769827826734720 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_1_8 : certified 1103931597665 1003917281976 [23, 31, 67, 127] := branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))

private lemma row_1_9_1_1 : certified 14954961353567755 14649160978636800 [67, 127] := branch (capEnd (by decide))

private lemma row_1_9_1 : certified 482418108179605 457786280582400 [31, 67, 127] := branch (takeCase row_1_9_1_1 (capEnd (by decide)))

private lemma row_1_9_2 : certified 11095616488130915 10548158881752800 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_1_9 : certified 20974700355635 19074428357600 [23, 31, 67, 127] := branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))

private lemma row_1_10_1 : certified 9165944055412495 8697939331066944 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_1_10 : certified 398519306757065 362414138794456 [23, 31, 67, 127] := branch (takeCase row_1_10_1 (capEnd (by decide)))

private lemma row_1_11 : certified 7571866828384235 6885868637094720 [23, 31, 67, 127] := branch (capEnd (by decide))

private lemma row_1 : certified 65 56 [19, 23, 31, 67, 127] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))

private lemma row_2_1_1_1_1 : certified 766963405 764559360 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))))

private lemma row_2_1_1_1_2 : certified 51386548135 51236720640 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_1_3 : certified 3442898725045 3432871526400 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_1 : certified 11447215 11243520 [67, 127] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase row_2_1_1_1_3 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))

private lemma row_2_1_1_2_1 : certified 23775865555 23725232640 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_2_2 : certified 1592982992185 1589939487360 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_2_3 : certified 106729860476395 106526294553600 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_2 : certified 354863665 348900480 [67, 127] := branch (takeCase row_2_1_1_2_1 (takeCase row_2_1_1_2_2 (takeCase row_2_1_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_1_3_1 : certified 737051832205 735506104320 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_1_3_2 : certified 49382472757735 49289725255680 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_3 : certified 11000773615 10816266240 [67, 127] := branch (takeCase row_2_1_1_3_1 (takeCase row_2_1_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_1_4_1 : certified 22848606798355 22800713126400 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_1_4 : certified 341023982065 335304604800 [67, 127] := branch (takeCase row_2_1_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_1_5 : certified 10571743444015 10394443100160 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_1_6 : certified 327724046764465 322227736456320 [67, 127] := branch (capEnd (by decide))

private lemma row_2_1_1_7 : certified 10159445449698415 9989059830497280 [67, 127] := branch (capEnd (by decide))

private lemma row_2_1_1 : certified 369265 351360 [31, 67, 127] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (takeCase row_2_1_1_7 (capEnd (by decide)))))))))

private lemma row_2_1_2_1_1 : certified 17640158315 17616721920 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_1_2 : certified 1181890607105 1180579438080 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_1_3 : certified 79186670676035 79099081420800 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_1 : certified 263285945 259069440 [67, 127] := branch (takeCase row_2_1_2_1_1 (takeCase row_2_1_2_1_2 (takeCase row_2_1_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_1_2_2_1 : certified 546844907765 546668902080 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_2_2_2 : certified 36638608820255 36634855687920 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_2 : certified 8161864295 8039248560 [67, 127] := branch (takeCase row_2_1_2_2_1 (takeCase row_2_1_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_2_3_1 : certified 16952192140715 16947286487040 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_2_3 : certified 253017793145 249224801280 [67, 127] := branch (takeCase row_2_1_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_2_4 : certified 7843551587495 7725976935600 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_2_5 : certified 243150099212345 239505293099520 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_2_6 : certified 7537653075582695 7424664094181040 [67, 127] := branch (capEnd (by decide))

private lemma row_2_1_2 : certified 8493095 8095920 [31, 67, 127] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase row_2_1_2_6 (capEnd (by decide))))))))

private lemma row_2_1_3_1_1 : certified 405723641245 405216460800 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_1_3_1_2 : certified 27183483963415 27155461939200 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_1 : certified 6055576735 5959065600 [67, 127] := branch (takeCase row_2_1_3_1_1 (takeCase row_2_1_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_1_3_2_1 : certified 12577432878595 12574373299200 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_3_2 : certified 187722878785 184917254400 [67, 127] := branch (takeCase row_2_1_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_3_3 : certified 5819409242335 5732621107200 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_3_4 : certified 180401686512385 177711440544000 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_3_5 : certified 5592452281883935 5509054843084800 [67, 127] := branch (capEnd (by decide))

private lemma row_2_1_3 : certified 195341185 186220800 [31, 67, 127] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase row_2_1_3_5 (capEnd (by decide)))))))

private lemma row_2_1_4_1_1 : certified 9331643748635 9320010455040 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_1_4_1 : certified 139278264905 137058977280 [67, 127] := branch (takeCase row_2_1_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_4_2 : certified 4317626212055 4253111388720 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_4_3 : certified 133846412573705 131850736143360 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_4_4 : certified 4149238789784855 4087377103537200 [67, 127] := branch (capEnd (by decide))

private lemma row_2_1_4 : certified 4492847255 4283093040 [31, 67, 127] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase row_2_1_4_4 (capEnd (by decide))))))

private lemma row_2_1_5_1 : certified 3203400092815 3152356945920 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_1_5_2 : certified 99305402877265 97821576478080 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_5_3 : certified 3078467489195215 3032567381975040 [67, 127] := branch (capEnd (by decide))

private lemma row_2_1_5 : certified 103335486865 98511154560 [31, 67, 127] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase row_2_1_5_3 (capEnd (by decide)))))

private lemma row_2_1_6_1 : certified 73678202134745 72504210224640 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_1_6_2 : certified 2284024266177095 2249896273533360 [67, 127] := branch (capEnd (by decide))

private lemma row_2_1_6 : certified 2376716197895 2265756569520 [31, 67, 127] := branch (takeCase row_2_1_6_1 (takeCase row_2_1_6_2 (capEnd (by decide))))

private lemma row_2_1_7_1 : certified 1694598649099135 1667596835635200 [67, 127] := branch (capEnd (by decide))

private lemma row_2_1_7 : certified 54664472551585 52112401113600 [31, 67, 127] := branch (takeCase row_2_1_7_1 (capEnd (by decide)))

private lemma row_2_1_8 : certified 1257282868686455 1198585225627440 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_2_1 : certified 16055 14640 [23, 31, 67, 127] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (capEnd (by decide))))))))))

private lemma row_2_2_1_1_1 : certified 14572304695 14564855808 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_1_2 : certified 976344414565 976059528192 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_1_3 : certified 65415075775855 65396202577920 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_1 : certified 217497085 214189056 [67, 127] := branch (takeCase row_2_2_1_1_1 (takeCase row_2_2_1_1_2 (takeCase row_2_2_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_2_2_1_2_1 : certified 451741445545 451965681792 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_1_2_2 : certified 30266676851515 30288347234208 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_2 : certified 6742409635 6646554144 [67, 127] := branch (takeCase row_2_2_1_2_1 (takeCase row_2_2_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_1_3_1 : certified 14003984811895 14011391287296 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_1_3 : certified 209014698685 206049871872 [67, 127] := branch (takeCase row_2_2_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_1_4 : certified 6479455659235 6387552721440 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_1_5 : certified 200863125436285 198014141058048 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_1_6 : certified 6226756888524835 6138438379492896 [67, 127] := branch (capEnd (by decide))

private lemma row_2_2_1 : certified 7016035 6693408 [31, 67, 127] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase row_2_2_1_6 (capEnd (by decide))))))))

private lemma row_2_2_2_1_1 : certified 335163007985 335598552576 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_2_2_1_2 : certified 22455921534995 22490038295424 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_1 : certified 5002432955 4935272832 [67, 127] := branch (takeCase row_2_2_2_1_1 (takeCase row_2_2_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_2_2_2_1 : certified 10390053247535 10414042584624 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_2_2 : certified 155075421605 153147685068 [67, 127] := branch (takeCase row_2_2_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_2_3 : certified 4807338069755 4747732464384 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_2_4 : certified 149027480162405 147179860623180 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_2_5 : certified 4619851885034555 4562575833545856 [67, 127] := branch (capEnd (by decide))

private lemma row_2_2_2 : certified 161368805 154227276 [31, 67, 127] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase row_2_2_2_5 (capEnd (by decide)))))))

private lemma row_2_2_3_1_1 : certified 7708749183655 7719373578240 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_2_3_1 : certified 115055957965 113520199680 [67, 127] := branch (takeCase row_2_2_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_3_2 : certified 3566734696915 3522673696320 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_3_3 : certified 110568775604365 109206432092160 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_3_4 : certified 3427632043735315 3385402942363200 [67, 127] := branch (capEnd (by decide))

private lemma row_2_2_3 : certified 3711482515 3547506240 [31, 67, 127] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase row_2_2_3_4 (capEnd (by decide))))))

private lemma row_2_2_4_1 : certified 2646287033195 2610973517184 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_2_4_2 : certified 82034898029045 81021771955116 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_4_3 : certified 2543081838900395 2511756523531008 [67, 127] := branch (capEnd (by decide))

private lemma row_2_2_4 : certified 85364097845 81592922412 [31, 67, 127] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase row_2_2_4_3 (capEnd (by decide)))))

private lemma row_2_2_5_1 : certified 60864601763485 60052399819776 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_2_5_2 : certified 1886802654668035 1863501031907424 [67, 127] := branch (capEnd (by decide))

private lemma row_2_2_5 : certified 1963374250435 1876637494368 [31, 67, 127] := branch (takeCase row_2_2_5_1 (takeCase row_2_2_5_2 (capEnd (by decide))))

private lemma row_2_2_6_1 : certified 1399885840560155 1381205204779392 [67, 127] := branch (capEnd (by decide))

private lemma row_2_2_6 : certified 45157607760005 43162662649356 [31, 67, 127] := branch (takeCase row_2_2_6_1 (capEnd (by decide)))

private lemma row_2_2_7 : certified 1038624978480115 992741241214080 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_2_2 : certified 305045 278892 [23, 31, 67, 127] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (capEnd (by decide)))))))))

private lemma row_2_3_1_1_1 : certified 276873789205 276770488320 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_2_3_1_1_2 : certified 18550543876735 18547692871680 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_1 : certified 4132444615 4070154240 [67, 127] := branch (takeCase row_2_3_1_1_1 (takeCase row_2_3_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_2_3_1_2_1 : certified 8583087465355 8588534215680 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_1_2 : certified 128105783065 126301973760 [67, 127] := branch (takeCase row_2_3_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_1_3 : certified 3971279275015 3915488378880 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_1_4 : certified 123109657525465 121380266937600 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_1_5 : certified 3816399383289415 3762788402257920 [67, 127] := branch (capEnd (by decide))

private lemma row_2_3_1 : certified 133304665 127192320 [31, 67, 127] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase row_2_3_1_5 (capEnd (by decide)))))))

private lemma row_2_3_2_1_1 : certified 6368097151715 6377253335040 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_2_1 : certified 95046226145 93783137280 [67, 127] := branch (takeCase row_2_3_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_2_2 : certified 2946433010495 2910207978720 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_2_3 : certified 91339423325345 90219378063360 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_2_4 : certified 2831522123085695 2796803650687200 [67, 127] := branch (capEnd (by decide))

private lemma row_2_3_2 : certified 3066007295 2930723040 [31, 67, 127] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase row_2_3_2_4 (capEnd (by decide))))))

private lemma row_2_3_3_1_1 : certified 146466234489445 146688358809600 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_3_3_1 : certified 2186063201335 2157181747200 [67, 127] := branch (takeCase row_2_3_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_3_3_2 : certified 67767959241385 66940046092800 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_3_3 : certified 2100806736482935 2075208840806400 [67, 127] := branch (capEnd (by decide))

private lemma row_2_3_3 : certified 70518167785 67411929600 [31, 67, 127] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase row_2_3_3_3 (capEnd (by decide)))))

private lemma row_2_3_4_1 : certified 50279453630705 49615349775360 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_3_4_2 : certified 1558663062551855 1539626322716640 [67, 127] := branch (capEnd (by decide))

private lemma row_2_3_4 : certified 1621917859055 1550479680480 [31, 67, 127] := branch (takeCase row_2_3_4_1 (takeCase row_2_3_4_2 (capEnd (by decide))))

private lemma row_2_3_5_1 : certified 1156427433506215 1141153214423040 [67, 127] := branch (capEnd (by decide))

private lemma row_2_3_5 : certified 37304110758265 35661037950720 [31, 67, 127] := branch (takeCase row_2_3_5_1 (capEnd (by decide)))

private lemma row_2_3_6 : certified 857994547440095 820203878166240 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_2_3_7 : certified 19733874591122185 18864689203123200 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_2_3 : certified 5795855 5299680 [23, 31, 67, 127] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))

private lemma row_2_4_1_1_1 : certified 5260601994895 5258677506048 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_1_1 : certified 78516447685 77333492736 [67, 127] := branch (takeCase row_2_4_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_1_2 : certified 2434009878235 2399754946464 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_1_3 : certified 75454306225285 74394820012032 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_1_4 : certified 2339083492983835 2306241837044640 [67, 127] := branch (capEnd (by decide))

private lemma row_2_4_1 : certified 2532788635 2416671648 [31, 67, 127] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase row_2_4_1_4 (capEnd (by decide))))))

private lemma row_2_4_2_1_1 : certified 120993845882585 121168694201856 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_4_2_1 : certified 1805878296755 1781892561792 [67, 127] := branch (takeCase row_2_4_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_4_2_2 : certified 55982227199405 55294353558108 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_2_3 : certified 1735449043181555 1714180644443904 [67, 127] := branch (capEnd (by decide))

private lemma row_2_4_2 : certified 58254138605 55684142556 [31, 67, 127] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase row_2_4_2_3 (capEnd (by decide)))))

private lemma row_2_4_3_1 : certified 41535200825365 40986751150080 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_4_3_2 : certified 1287591225586315 1271870121625920 [67, 127] := branch (capEnd (by decide))

private lemma row_2_4_3 : certified 1339845187915 1280835973440 [31, 67, 127] := branch (takeCase row_2_4_3_1 (takeCase row_2_4_3_2 (capEnd (by decide))))

private lemma row_2_4_4_1 : certified 955309618983395 942698498680704 [67, 127] := branch (capEnd (by decide))

private lemma row_2_4_4 : certified 30816439322045 29459328083772 [31, 67, 127] := branch (takeCase row_2_4_4_1 (capEnd (by decide)))

private lemma row_2_4_5 : certified 708778104407035 677564646621408 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_2_4_6 : certified 16301896401361805 15583986972987036 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_2_4 : certified 110121245 100694652 [23, 31, 67, 127] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))

private lemma row_2_5_1_1_1 : certified 99951437903005 99914910842880 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_2_5_1_1 : certified 1491812506015 1469336924160 [67, 127] := branch (takeCase row_2_5_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_2_5_1_2 : certified 46246187686465 45595361427840 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_1_3 : certified 1433631818280415 1413502121041920 [67, 127] := branch (capEnd (by decide))

private lemma row_2_5_1 : certified 48122984065 45916778880 [31, 67, 127] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase row_2_5_1_3 (capEnd (by decide)))))

private lemma row_2_5_2_1 : certified 34311687638345 33855971627520 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_5_2_2 : certified 1063662316788695 1050593119566480 [67, 127] := branch (capEnd (by decide))

private lemma row_2_5_2 : certified 1106828633495 1057999113360 [31, 67, 127] := branch (takeCase row_2_5_2_1 (takeCase row_2_5_2_2 (capEnd (by decide))))

private lemma row_2_5_3_1 : certified 789168815681935 778748569804800 [67, 127] := branch (capEnd (by decide))

private lemma row_2_5_3 : certified 25457058570385 24335892806400 [31, 67, 127] := branch (takeCase row_2_5_3_1 (capEnd (by decide)))

private lemma row_2_5_4_1 : certified 18150882760684505 17911278327882240 [67, 127] := branch (capEnd (by decide))

private lemma row_2_5_4 : certified 585512347118855 559727447746320 [31, 67, 127] := branch (takeCase row_2_5_4_1 (capEnd (by decide)))

private lemma row_2_5_5 : certified 13466783983733665 12873733211364480 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_2_5 : certified 2092303655 1913199120 [23, 31, 67, 127] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))

private lemma row_2_6_1_1 : certified 28344437614285 27917402121216 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_2_6_1_2 : certified 878677566042835 866311884573984 [67, 127] := branch (capEnd (by decide))

private lemma row_2_6_1 : certified 914336697235 872418816288 [31, 67, 127] := branch (takeCase row_2_6_1_1 (takeCase row_2_6_1_2 (capEnd (by decide))))

private lemma row_2_6_2_1 : certified 651922065128555 643263473876352 [67, 127] := branch (capEnd (by decide))

private lemma row_2_6_2 : certified 21029744036405 20101983558636 [31, 67, 127] := branch (takeCase row_2_6_2_1 (capEnd (by decide)))

private lemma row_2_6_3_1 : certified 14994207497956765 14796223124244480 [67, 127] := branch (capEnd (by decide))

private lemma row_2_6_3 : certified 483684112837315 462381972632640 [31, 67, 127] := branch (takeCase row_2_6_3_1 (capEnd (by decide)))

private lemma row_2_6_4 : certified 11124734595258245 10634821721334732 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_2_6 : certified 39753769445 36350784012 [23, 31, 67, 127] := branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))

private lemma row_2_7_1_1 : certified 538544314671415 530430640865280 [67, 127] := branch (capEnd (by decide))

private lemma row_2_7_1_2 : certified 16694873754813865 16459925824350720 [67, 127] := branch (capEnd (by decide))

private lemma row_2_7_1 : certified 17372397247465 16575957527040 [31, 67, 127] := branch (takeCase row_2_7_1_1 (takeCase row_2_7_1_2 (capEnd (by decide))))

private lemma row_2_7_2_1 : certified 12386519237442545 12222006016604160 [67, 127] := branch (capEnd (by decide))

private lemma row_2_7_2 : certified 399565136691695 381937688018880 [31, 67, 127] := branch (takeCase row_2_7_2_1 (capEnd (by decide)))

private lemma row_2_7_3 : certified 9189998143908985 8785257489331200 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_2_7 : certified 755321619455 690664896960 [23, 31, 67, 127] := branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))

private lemma row_2_8_1_1 : certified 10232341978756885 10078182177002496 [67, 127] := branch (capEnd (by decide))

private lemma row_2_8_1 : certified 330075547701835 314943193031328 [31, 67, 127] := branch (takeCase row_2_8_1_1 (capEnd (by decide)))

private lemma row_2_8_2 : certified 7591737597142205 7256816072763516 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_2_8 : certified 14351110769645 13122633042972 [23, 31, 67, 127] := branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))

private lemma row_2_9_1 : certified 6271435406334865 5983920667612800 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_2_9 : certified 272671104623255 249330027817200 [23, 31, 67, 127] := branch (takeCase row_2_9_1 (capEnd (by decide)))

private lemma row_2_10 : certified 5180750987841845 4737270528527532 [23, 31, 67, 127] := branch (capEnd (by decide))

private lemma row_2 : certified 845 732 [19, 23, 31, 67, 127] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))

private lemma row_3_1_1_1_1 : certified 9970524265 9943449600 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_1_2 : certified 668025125755 666357350400 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_1_3 : certified 44757683425585 44646088704000 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_1 : certified 148813795 146227200 [67, 127] := branch (takeCase row_3_1_1_1_1 (takeCase row_3_1_1_1_2 (takeCase row_3_1_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))

private lemma row_3_1_1_2_1 : certified 309086252215 308557670400 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_1_2_2 : certified 20708778898405 20677901529600 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_2 : certified 4613227645 4537612800 [67, 127] := branch (takeCase row_3_1_1_2_1 (takeCase row_3_1_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_1_3_1 : certified 9581673818665 9565598515200 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_1_3 : certified 143010056995 140670566400 [67, 127] := branch (takeCase row_3_1_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_1_4 : certified 4433311766845 4360792128000 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_1_5 : certified 137432664772195 135184560537600 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_1_6 : certified 4260412607938045 4190721381235200 [67, 127] := branch (capEnd (by decide))

private lemma row_3_1_1 : certified 4800445 4569600 [31, 67, 127] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase row_3_1_1_6 (capEnd (by decide))))))))

private lemma row_3_1_2_1_1 : certified 229322058095 229113651200 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_1_2_1_2 : certified 15364577892365 15353983948800 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_1 : certified 3422717285 3369318400 [67, 127] := branch (takeCase row_3_1_2_1_1 (takeCase row_3_1_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_1_2_2_1 : certified 7108983800945 7109682988800 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_2_2 : certified 106104235835 104554161600 [67, 127] := branch (takeCase row_3_1_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_2_3 : certified 3289231310885 3241284300800 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_2_4 : certified 101966170637435 100479918616000 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_2_5 : certified 3160951289760485 3114877582387200 [67, 127] := branch (capEnd (by decide))

private lemma row_3_1_2 : certified 110410235 105291200 [31, 67, 127] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase row_3_1_2_5 (capEnd (by decide)))))))

private lemma row_3_1_3_1_1 : certified 5274407336185 5270028288000 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_3_1 : certified 78722497555 77500416000 [67, 127] := branch (takeCase row_3_1_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_3_2 : certified 2440397424205 2404934784000 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_3_3 : certified 75652320150355 74555400192000 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_3_4 : certified 2345221924661005 2311219827840000 [67, 127] := branch (capEnd (by decide))

private lemma row_3_1_3 : certified 2539435405 2421888000 [31, 67, 127] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase row_3_1_3_4 (capEnd (by decide))))))

private lemma row_3_1_4_1_1 : certified 121311368732255 121211064934400 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_1_4_1 : certified 1810617443765 1782515660800 [67, 127] := branch (takeCase row_3_1_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_1_4_2 : certified 56129140756715 55313689099200 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_4_3 : certified 1740003363458165 1714780065689600 [67, 127] := branch (capEnd (by decide))

private lemma row_3_1_4 : certified 58407014315 55703614400 [31, 67, 127] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase row_3_1_4_3 (capEnd (by decide)))))

private lemma row_3_1_5_1 : certified 41644201206595 40997866291200 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_1_5_2 : certified 1290970237404445 1272215038348800 [67, 127] := branch (capEnd (by decide))

private lemma row_3_1_5 : certified 1343361329245 1281183321600 [31, 67, 127] := branch (takeCase row_3_1_5_1 (takeCase row_3_1_5_2 (capEnd (by decide))))

private lemma row_3_1_6_1 : certified 957816627751685 942950930790400 [67, 127] := branch (capEnd (by decide))

private lemma row_3_1_6 : certified 30897310572635 29467216587200 [31, 67, 127] := branch (takeCase row_3_1_6_1 (capEnd (by decide)))

private lemma row_3_1_7 : certified 710638143170605 677745981696000 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_3_1_8 : certified 16344677292923915 15588157579198400 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_3_1 : certified 208715 190400 [23, 31, 67, 127] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))

private lemma row_3_2_1_1_1 : certified 189439961035 189422714880 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_3_2_1_1_2 : certified 12692477389345 12694107525120 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_1 : certified 2827462105 2785628160 [67, 127] := branch (takeCase row_3_2_1_1_1 (takeCase row_3_2_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_1_2_1 : certified 5872638792085 5878023621120 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_1_2 : certified 87651325255 86441523840 [67, 127] := branch (takeCase row_3_2_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_1_3 : certified 2717191082905 2679774289920 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_1_4 : certified 84232923570055 83073090038400 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_1_5 : certified 2611220630671705 2575265878241280 [67, 127] := branch (capEnd (by decide))

private lemma row_3_2_1 : certified 91208455 87050880 [31, 67, 127] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase row_3_2_1_5 (capEnd (by decide)))))))

private lemma row_3_2_2_1_1 : certified 4357119103805 4364615055360 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_1 : certified 65031628415 64185515520 [67, 127] := branch (takeCase row_3_2_2_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_2_2_2_1 : certified 135070692217955 135439460936640 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_2_2 : certified 2015980480865 1991756778480 [67, 127] := branch (takeCase row_3_2_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_2_3 : certified 62495394906815 61746465930240 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_2_4 : certified 1937357242111265 1914142449634800 [67, 127] := branch (capEnd (by decide))

private lemma row_3_2_2 : certified 2097794465 2005797360 [31, 67, 127] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase row_3_2_2_4 (capEnd (by decide))))))

private lemma row_3_2_3_1_1 : certified 100213739387515 100394038886400 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_2_3_1 : certified 1495727453545 1476382924800 [67, 127] := branch (takeCase row_3_2_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_2_3_2 : certified 46367551059895 45814007635200 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_3_3 : certified 1437394082856745 1420280373657600 [67, 127] := branch (capEnd (by decide))

private lemma row_3_2_3 : certified 48249272695 46136966400 [31, 67, 127] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase row_3_2_3_3 (capEnd (by decide)))))

private lemma row_3_2_4_1 : certified 34401731431535 33956923338240 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_2_4_2 : certified 1066453674377585 1053725777339760 [67, 127] := branch (capEnd (by decide))

private lemma row_3_2_4 : certified 1109733271985 1061153854320 [31, 67, 127] := branch (takeCase row_3_2_4_1 (takeCase row_3_2_4_2 (capEnd (by decide))))

private lemma row_3_2_5_1 : certified 791239822925305 781009352847360 [67, 127] := branch (capEnd (by decide))

private lemma row_3_2_5 : certified 25523865255655 24406542276480 [31, 67, 127] := branch (takeCase row_3_2_5_1 (capEnd (by decide)))

private lemma row_3_2_6_1 : certified 18198515927282015 17963215231557120 [67, 127] := branch (capEnd (by decide))

private lemma row_3_2_6 : certified 587048900880065 561350475986160 [31, 67, 127] := branch (takeCase row_3_2_6_1 (capEnd (by decide)))

private lemma row_3_2_7 : certified 13502124720241495 12911060951308800 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_3_2 : certified 3965585 3627120 [23, 31, 67, 127] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))

private lemma row_3_3_1_1_1 : certified 3599359259665 3599528755200 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_1 : certified 53721779995 52934246400 [67, 127] := branch (takeCase row_3_3_1_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_3_3_1_2_1 : certified 111580137049615 111697876684800 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_1_2 : certified 1665375179845 1642615833600 [67, 127] := branch (takeCase row_3_3_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_1_3 : certified 51626630575195 50922745036800 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_1_4 : certified 1600425547831045 1578606750336000 [67, 127] := branch (capEnd (by decide))

private lemma row_3_3_1 : certified 1732960645 1654195200 [31, 67, 127] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase row_3_3_1_4 (capEnd (by decide))))))

private lemma row_3_3_2_1_1 : certified 82785262972295 82939141734400 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_3_2_1 : certified 1235600939885 1219693260800 [67, 127] := branch (takeCase row_3_3_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_3_2_2 : certified 38303629136435 37848606499200 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_2_3 : certified 1187412503229485 1173344916889600 [67, 127] := branch (capEnd (by decide))

private lemma row_3_3_2 : certified 39858094835 38115414400 [31, 67, 127] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase row_3_3_2_3 (capEnd (by decide)))))

private lemma row_3_3_3_1 : certified 28418821617355 28055150592000 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_3_3_2 : certified 880983470138005 870586391808000 [67, 127] := branch (capEnd (by decide))

private lemma row_3_3_3 : certified 916736181205 876723456000 [31, 67, 127] := branch (takeCase row_3_3_3_1 (takeCase row_3_3_3_2 (capEnd (by decide))))

private lemma row_3_3_4_1 : certified 653632897199165 645270669209600 [67, 127] := branch (capEnd (by decide))

private lemma row_3_3_4 : certified 21084932167715 20164708412800 [31, 67, 127] := branch (takeCase row_3_3_4_1 (capEnd (by decide)))

private lemma row_3_3_5_1 : certified 15033556635580795 14841227597414400 [67, 127] := branch (capEnd (by decide))

private lemma row_3_3_5 : certified 484953439857445 463788362419200 [31, 67, 127] := branch (takeCase row_3_3_5_1 (capEnd (by decide)))

private lemma row_3_3_6 : certified 11153929116721235 10667132404566400 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_3_3 : certified 75346115 68924800 [23, 31, 67, 127] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))

private lemma row_3_4_1_1_1 : certified 68387825933635 68391543521280 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_3_4_1_1 : certified 1020713819905 1005757992960 [67, 127] := branch (takeCase row_3_4_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_3_4_1_2 : certified 31642128417055 31209927719040 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_1_3 : certified 980905980928705 967539189227520 [67, 127] := branch (capEnd (by decide))

private lemma row_3_4_1 : certified 32926252255 31429937280 [31, 67, 127] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase row_3_4_1_3 (capEnd (by decide)))))

private lemma row_3_4_2_1 : certified 23476417857815 23174340421120 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_4_2_2 : certified 727768953592265 719128751192880 [67, 127] := branch (capEnd (by decide))

private lemma row_3_4_2 : certified 757303801865 724198138160 [31, 67, 127] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (capEnd (by decide))))

private lemma row_3_4_3_1 : certified 539957610729745 533051736268800 [67, 127] := branch (capEnd (by decide))

private lemma row_3_4_3_2 : certified 16738685932622095 16541261691091200 [67, 127] := branch (capEnd (by decide))

private lemma row_3_4_3 : certified 17417987442895 16657866758400 [31, 67, 127] := branch (takeCase row_3_4_3_1 (takeCase row_3_4_3_2 (capEnd (by decide))))

private lemma row_3_4_4_1 : certified 12419025046784135 12260231840765440 [67, 127] := branch (capEnd (by decide))

private lemma row_3_4_4 : certified 400613711186585 383132245023920 [31, 67, 127] := branch (takeCase row_3_4_4_1 (capEnd (by decide)))

private lemma row_3_4_5 : certified 9214115357291455 8812042945130880 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_3_4 : certified 1431576185 1309580720 [23, 31, 67, 127] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))

private lemma row_3_5_1_1 : certified 19393562578195 19109409177600 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_3_5_1_2 : certified 601200439924045 592988853542400 [67, 127] := branch (capEnd (by decide))

private lemma row_3_5_1_3 : certified 18637213637645395 18383251628851200 [67, 127] := branch (capEnd (by decide))

private lemma row_3_5_1 : certified 625598792845 597169036800 [31, 67, 127] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase row_3_5_1_3 (capEnd (by decide)))))

private lemma row_3_5_2_1 : certified 446051939298485 440312636467200 [67, 127] := branch (capEnd (by decide))

private lemma row_3_5_2_2 : certified 13827610118253035 13663451500372800 [67, 127] := branch (capEnd (by decide))

private lemma row_3_5_2 : certified 14388772235435 13759769889600 [31, 67, 127] := branch (takeCase row_3_5_2_1 (takeCase row_3_5_2_2 (capEnd (by decide))))

private lemma row_3_5_3_1 : certified 10259194603865155 10127986864128000 [67, 127] := branch (capEnd (by decide))

private lemma row_3_5_3 : certified 330941761415005 316499589504000 [31, 67, 127] := branch (takeCase row_3_5_3_1 (capEnd (by decide)))

private lemma row_3_5_4 : certified 7611660512545115 7279515440635200 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_3_5 : certified 27199947515 24882043200 [23, 31, 67, 127] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))

private lemma row_3_6_1_1 : certified 368477688985705 363078781685760 [67, 127] := branch (capEnd (by decide))

private lemma row_3_6_1_2 : certified 11422808358556855 11266788444186240 [67, 127] := branch (capEnd (by decide))

private lemma row_3_6_1 : certified 11886377064055 11346211927680 [31, 67, 127] := branch (takeCase row_3_6_1_1 (takeCase row_3_6_1_2 (capEnd (by decide))))

private lemma row_3_6_2_1 : certified 8474986846671215 8365940261342720 [67, 127] := branch (capEnd (by decide))

private lemma row_3_6_2 : certified 273386672473265 261435633166960 [31, 67, 127] := branch (takeCase row_3_6_2_1 (capEnd (by decide)))

private lemma row_3_6_3 : certified 6287893466885095 6013492321670400 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_3_6 : certified 516799002785 472758830320 [23, 31, 67, 127] := branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))

private lemma row_3_7_1_1 : certified 7001076090728395 6898496859340800 [67, 127] := branch (capEnd (by decide))

private lemma row_3_7_1 : certified 225841164217045 215578026854400 [31, 67, 127] := branch (takeCase row_3_7_1_1 (capEnd (by decide)))

private lemma row_3_7_2 : certified 5194346776992035 4967277035436800 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_3_7 : certified 9819181052915 8982417785600 [23, 31, 67, 127] := branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))

private lemma row_3_8_1 : certified 4290982120123855 4095982510462080 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_3_8 : certified 186564440005385 170665937935920 [23, 31, 67, 127] := branch (takeCase row_3_8_1 (capEnd (by decide)))

private lemma row_3_9 : certified 3544724360102315 3242652820792000 [23, 31, 67, 127] := branch (capEnd (by decide))

private lemma row_3 : certified 10985 9520 [19, 23, 31, 67, 127] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (capEnd (by decide)))))))))))

private lemma row_4_1_1_1_1 : certified 129616815445 129269022720 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide))))

private lemma row_4_1_1_1_2 : certified 8684326634815 8662925537280 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_1 : certified 1934579335 1901015040 [67, 127] := branch (takeCase row_4_1_1_1_1 (takeCase row_4_1_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_1_2_1 : certified 4018121278795 4011379361280 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_2 : certified 59971959385 58990872960 [67, 127] := branch (takeCase row_4_1_1_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_1_3_1 : certified 124561759642645 124356799856640 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_1_3 : certified 1859130740935 1828776468480 [67, 127] := branch (takeCase row_4_1_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_1_4 : certified 57633052968985 56692129929600 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_1_5 : certified 1786624642038535 1757456087224320 [67, 127] := branch (capEnd (by decide))

private lemma row_4_1_1 : certified 62405785 59406720 [31, 67, 127] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase row_4_1_1_5 (capEnd (by decide)))))))

private lemma row_4_1_2_1_1 : certified 2981186755235 2978573731840 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_1 : certified 44495324705 43802554880 [67, 127] := branch (takeCase row_4_1_2_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_1_2_2_1 : certified 92416789412285 92428866116160 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_2_2 : certified 1379355065855 1359248031120 [67, 127] := branch (takeCase row_4_1_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_2_3 : certified 42760007041505 42138057794560 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_2_4 : certified 1325560218286655 1306281160461200 [67, 127] := branch (capEnd (by decide))

private lemma row_4_1_2 : certified 1435333055 1368829840 [31, 67, 127] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase row_4_1_2_4 (capEnd (by decide))))))

private lemma row_4_1_3_1_1 : certified 68567295370405 68512582041600 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_1_3_1 : certified 1023392468215 1007537971200 [67, 127] := branch (takeCase row_4_1_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_1_3_2 : certified 31725166514665 31265162668800 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_3_3 : certified 983480161954615 969251528294400 [67, 127] := branch (capEnd (by decide))

private lemma row_4_1_3 : certified 33012660265 31485561600 [31, 67, 127] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase row_4_1_3_3 (capEnd (by decide)))))

private lemma row_4_1_4_1 : certified 23538026768945 23173452546560 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_1_4_2 : certified 729678829837295 719101199335440 [67, 127] := branch (capEnd (by decide))

private lemma row_4_1_4 : certified 759291186095 724170392080 [31, 67, 127] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (capEnd (by decide))))

private lemma row_4_1_5_1 : certified 541374615685735 532989487779840 [67, 127] := branch (capEnd (by decide))

private lemma row_4_1_5_2 : certified 16782613086257785 16539330042668160 [67, 127] := branch (capEnd (by decide))

private lemma row_4_1_5 : certified 17463697280185 16655921493120 [31, 67, 127] := branch (takeCase row_4_1_5_1 (takeCase row_4_1_5_2 (capEnd (by decide))))

private lemma row_4_1_6_1 : certified 12451616160771905 12258758298145280 [67, 127] := branch (capEnd (by decide))

private lemma row_4_1_6 : certified 401665037444255 383086196817040 [31, 67, 127] := branch (takeCase row_4_1_6_1 (capEnd (by decide)))

private lemma row_4_1_7 : certified 9238295861217865 8810982529267200 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_4_1 : certified 2713295 2475280 [23, 31, 67, 127] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))

private lemma row_4_2_1_1_1 : certified 2462719493455 2462574882816 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_1 : certified 36757007365 36214336512 [67, 127] := branch (takeCase row_4_2_1_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_4_2_1_2_1 : certified 76344304297105 76416776832384 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_1_2 : certified 1139467228315 1123776129888 [67, 127] := branch (takeCase row_4_2_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_1_3 : certified 35323484077765 34838191724544 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_1_4 : certified 1095028006410715 1079985075158880 [67, 127] := branch (capEnd (by decide))

private lemma row_4_2_1 : certified 1185709915 1131698016 [31, 67, 127] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase row_4_2_1_4 (capEnd (by decide))))))

private lemma row_4_2_2_1_1 : certified 56642548349465 56741829591552 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_2_2_1 : certified 845411169395 834438670464 [67, 127] := branch (takeCase row_4_2_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_2_2_2 : certified 26207746251245 25893674992836 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_2_3 : certified 812440133788595 802730000986368 [67, 127] := branch (capEnd (by decide))

private lemma row_4_2_2 : certified 27271328045 26076208452 [31, 67, 127] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase row_4_2_2_3 (capEnd (by decide)))))

private lemma row_4_2_3_1 : certified 19444456896085 19193598351360 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_2_3_2 : certified 602778163778635 595601348840640 [67, 127] := branch (capEnd (by decide))

private lemma row_4_2_3_3 : certified 18686123077137685 18464241614008320 [67, 127] := branch (capEnd (by decide))

private lemma row_4_2_3 : certified 627240545035 599799948480 [31, 67, 127] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase row_4_2_3_3 (capEnd (by decide)))))

private lemma row_4_2_4_1 : certified 447222508609955 441454271011968 [67, 127] := branch (capEnd (by decide))

private lemma row_4_2_4_2 : certified 13863897766908605 13698877847340132 [67, 127] := branch (capEnd (by decide))

private lemma row_4_2_4 : certified 14426532535805 13795445969124 [31, 67, 127] := branch (takeCase row_4_2_4_1 (takeCase row_4_2_4_2 (capEnd (by decide))))

private lemma row_4_2_5_1 : certified 10286117698028965 10153449742205952 [67, 127] := branch (capEnd (by decide))

private lemma row_4_2_5 : certified 331810248323515 317295304443936 [31, 67, 127] := branch (takeCase row_4_2_5_1 (capEnd (by decide)))

private lemma row_4_2_6 : certified 7631635711440845 7297792049364612 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_4_2 : certified 51552605 47154084 [23, 31, 67, 127] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))

private lemma row_4_3_1_1_1 : certified 46791670375645 46795386224640 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_4_3_1_1 : certified 698383139935 688167444480 [67, 127] := branch (takeCase row_4_3_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_4_3_1_2 : certified 21649877337985 21354696011520 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_1_3 : certified 671146197477535 662017081589760 [67, 127] := branch (capEnd (by decide))

private lemma row_4_3_1 : certified 22528488385 21505232640 [31, 67, 127] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (capEnd (by decide)))))

private lemma row_4_3_2_1 : certified 16062812218505 15856524866560 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_3_2_2 : certified 497947178773655 492047787265440 [67, 127] := branch (capEnd (by decide))

private lemma row_4_3_2_3 : certified 15436362541983305 15253976921630720 [67, 127] := branch (capEnd (by decide))

private lemma row_4_3_2 : certified 518155232855 495516402080 [31, 67, 127] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase row_4_3_2_3 (capEnd (by decide)))))

private lemma row_4_3_3_1 : certified 369444681025615 364728745574400 [67, 127] := branch (capEnd (by decide))

private lemma row_4_3_3_2 : certified 11452785111794065 11317988886105600 [67, 127] := branch (capEnd (by decide))

private lemma row_4_3_3 : certified 11917570355665 11397773299200 [31, 67, 127] := branch (takeCase row_4_3_3_1 (takeCase row_4_3_3_2 (capEnd (by decide))))

private lemma row_4_3_4_1 : certified 8497227663589145 8388789821854720 [67, 127] := branch (capEnd (by decide))

private lemma row_4_3_4 : certified 274104118180295 262149681932960 [31, 67, 127] := branch (takeCase row_4_3_4_1 (capEnd (by decide)))

private lemma row_4_3_5 : certified 6304394718146785 6029443580509440 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_4_3 : certified 979499495 896051360 [23, 31, 67, 127] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))

private lemma row_4_4_1_1 : certified 13269279658765 13075276495872 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 411347669421715 405742173762528 [67, 127] := branch (capEnd (by decide))

private lemma row_4_4_1_3 : certified 12751777752073165 12578415989028864 [67, 127] := branch (capEnd (by decide))

private lemma row_4_4_1 : certified 428041279315 408602390496 [31, 67, 127] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase row_4_4_1_3 (capEnd (by decide)))))

private lemma row_4_4_2_1 : certified 305193432151595 301276162592384 [67, 127] := branch (capEnd (by decide))

private lemma row_4_4_2_2 : certified 9460996396699445 9348975920444916 [67, 127] := branch (capEnd (by decide))

private lemma row_4_4_2 : certified 9844949424245 9414880081012 [31, 67, 127] := branch (takeCase row_4_4_2_1 (takeCase row_4_4_2_2 (capEnd (by decide))))

private lemma row_4_4_3_1 : certified 7019448939486685 6929896542812160 [67, 127] := branch (capEnd (by decide))

private lemma row_4_4_3 : certified 226433836757635 216559266962880 [31, 67, 127] := branch (takeCase row_4_4_3_1 (capEnd (by decide)))

private lemma row_4_4_4 : certified 5207978245425605 4980880165245844 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_4_4 : certified 18610490405 17025099604 [23, 31, 67, 127] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))

private lemma row_4_5_1_1 : certified 252116313516535 248430348472320 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_4_5_1_2 : certified 7815605719012585 7709104251031680 [67, 127] := branch (capEnd (by decide))

private lemma row_4_5_1 : certified 8132784306985 7763448389760 [31, 67, 127] := branch (takeCase row_4_5_1_1 (takeCase row_4_5_1_2 (capEnd (by decide))))

private lemma row_4_5_2_1 : certified 5798675210880305 5724249279383040 [67, 127] := branch (capEnd (by decide))

private lemma row_4_5_2 : certified 187054039060655 178882789980720 [31, 67, 127] := branch (takeCase row_4_5_2_1 (capEnd (by decide)))

private lemma row_4_5_3 : certified 4302242898395065 4114627646572800 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_4_5 : certified 353599317695 323477016240 [23, 31, 67, 127] := branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))

private lemma row_4_6_1_1 : certified 4790209956814165 4720176716024832 [67, 127] := branch (capEnd (by decide))

private lemma row_4_6_1 : certified 154522901832715 147505522375776 [31, 67, 127] := branch (takeCase row_4_6_1_1 (capEnd (by decide)))

private lemma row_4_6_2 : certified 3554026742152445 3398773078075172 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_4_6 : certified 6718387036205 6146063432324 [23, 31, 67, 127] := branch (takeCase row_4_6_1 (takeCase row_4_6_2 (capEnd (by decide))))

private lemma row_4_7_1 : certified 2935935134821585 2802604928110080 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_4_7 : certified 127649353687895 116775205337920 [23, 31, 67, 127] := branch (takeCase row_4_7_1 (capEnd (by decide)))

private lemma row_4_8 : certified 2425337720070005 2218728901544244 [23, 31, 67, 127] := branch (capEnd (by decide))

private lemma row_4 : certified 142805 123764 [19, 23, 31, 67, 127] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (capEnd (by decide))))))))))

private lemma row_5_1_1_1_1 : certified 1685018600785 1680501473280 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_1_2 : certified 112896246252595 112618311966720 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_1 : certified 25149531355 24713256960 [67, 127] := branch (takeCase row_5_1_1_1_1 (takeCase row_5_1_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))

private lemma row_5_1_1_2_1 : certified 52235576624335 52148061342720 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_1_2 : certified 779635472005 766883255040 [67, 127] := branch (takeCase row_5_1_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_1_3 : certified 24168699632155 23774153195520 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_1_4 : certified 749229688596805 736999521350400 [67, 127] := branch (capEnd (by decide))

private lemma row_5_1_1 : certified 811275205 772289280 [31, 67, 127] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase row_5_1_1_4 (capEnd (by decide))))))

private lemma row_5_1_2_1_1 : certified 38755427818055 38721554780160 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_1_2_1 : certified 578439221165 569434629120 [67, 127] := branch (takeCase row_5_1_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_1_2_2 : certified 17931615856115 17670268334880 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_2_3 : certified 555880091539565 547796113213440 [67, 127] := branch (capEnd (by decide))

private lemma row_5_1_2_4 : certified 17232282837726515 16981697304448800 [67, 127] := branch (capEnd (by decide))

private lemma row_5_1_2 : certified 18659329715 17794832160 [31, 67, 127] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (takeCase row_5_1_2_4 (capEnd (by decide))))))

private lemma row_5_1_3_1 : certified 13304102086795 13098026188800 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 412427164690645 406448125171200 [67, 127] := branch (capEnd (by decide))

private lemma row_5_1_3_3 : certified 12785242105409995 12600301193625600 [67, 127] := branch (capEnd (by decide))

private lemma row_5_1_3 : certified 429164583445 409313318400 [31, 67, 127] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase row_5_1_3_3 (capEnd (by decide)))))

private lemma row_5_1_4_1 : certified 305994347996285 301255632061440 [67, 127] := branch (capEnd (by decide))

private lemma row_5_1_4_2 : certified 9485824787884835 9348338832406560 [67, 127] := branch (capEnd (by decide))

private lemma row_5_1_4 : certified 9870785419235 9414238501920 [31, 67, 127] := branch (takeCase row_5_1_4_1 (takeCase row_5_1_4_2 (capEnd (by decide))))

private lemma row_5_1_5_1 : certified 7037870003914555 6928880567132160 [67, 127] := branch (capEnd (by decide))

private lemma row_5_1_5 : certified 227028064642405 216527517722880 [31, 67, 127] := branch (takeCase row_5_1_5_1 (capEnd (by decide)))

private lemma row_5_1_6 : certified 5221645486775315 4980132939804960 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_5_1 : certified 35272835 32178720 [23, 31, 67, 127] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))

private lemma row_5_2_1_1_1 : certified 32015353414915 32013553065984 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_5_2_1_1 : certified 477841095745 470787545088 [67, 127] := branch (takeCase row_5_2_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_5_2_1_2 : certified 14813073968095 14609126008512 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_1_3 : certified 459205293010945 452897618374656 [67, 127] := branch (capEnd (by decide))

private lemma row_5_2_1_4 : certified 14235364083339295 14039840881725120 [67, 127] := branch (capEnd (by decide))

private lemma row_5_2_1 : certified 15414228895 14712110784 [31, 67, 127] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase row_5_2_1_4 (capEnd (by decide))))))

private lemma row_5_2_2_1 : certified 10990345202135 10847729684736 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_2_2 : certified 340700701266185 336618611779464 [67, 127] := branch (capEnd (by decide))

private lemma row_5_2_2_3 : certified 10561721739251735 10435515956716032 [67, 127] := branch (capEnd (by decide))

private lemma row_5_2_2 : certified 354527264585 338991552648 [31, 67, 127] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase row_5_2_2_3 (capEnd (by decide)))))

private lemma row_5_2_3_1 : certified 252777939649105 249517398896640 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_2_3_2 : certified 7836116129122255 7742836784511360 [67, 127] := branch (capEnd (by decide))

private lemma row_5_2_3 : certified 8154127085455 7797418715520 [31, 67, 127] := branch (takeCase row_5_2_3_1 (takeCase row_5_2_3_2 (capEnd (by decide))))

private lemma row_5_2_4_1 : certified 5813892611929415 5738919790770432 [67, 127] := branch (capEnd (by decide))

private lemma row_5_2_4 : certified 187544922965465 179341243461576 [31, 67, 127] := branch (takeCase row_5_2_4_1 (capEnd (by decide)))

private lemma row_5_2_5 : certified 4313533228205695 4124849212620864 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_5_2 : certified 670183865 613004616 [23, 31, 67, 127] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))

private lemma row_5_3_1_1 : certified 9078980819155 8946199019520 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_1_2 : certified 281448405393805 277611738324480 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_1_3 : certified 8724900567207955 8606243456778240 [67, 127] := branch (capEnd (by decide))

private lemma row_5_3_1 : certified 292870349005 279568719360 [31, 67, 127] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase row_5_3_1_3 (capEnd (by decide)))))

private lemma row_5_3_2_1 : certified 208816558840565 206135335741440 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_3_2_2 : certified 6473313324057515 6396637137226560 [67, 127] := branch (capEnd (by decide))

private lemma row_5_3_2 : certified 6736018027115 6441729241920 [31, 67, 127] := branch (takeCase row_5_3_2_1 (takeCase row_5_3_2_2 (capEnd (by decide))))

private lemma row_5_3_3_1 : certified 4802780853332995 4741485480345600 [67, 127] := branch (capEnd (by decide))

private lemma row_5_3_3 : certified 154928414623645 148171421260800 [31, 67, 127] := branch (takeCase row_5_3_3_1 (capEnd (by decide)))

private lemma row_5_3_4 : certified 3563353536343835 3407954337695040 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_5_3 : certified 12733493435 11648696640 [23, 31, 67, 127] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (capEnd (by decide))))))

private lemma row_5_4_1_1 : certified 172500635563945 169979017033728 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_5_4_1_2 : certified 5347519702482295 5274661372327872 [67, 127] := branch (capEnd (by decide))

private lemma row_5_4_1 : certified 5564536631095 5311844282304 [31, 67, 127] := branch (takeCase row_5_4_1_1 (takeCase row_5_4_1_2 (capEnd (by decide))))

private lemma row_5_4_2_1 : certified 3967514617970735 3916599850818816 [67, 127] := branch (capEnd (by decide))

private lemma row_5_4_2 : certified 127984342515185 122393745338088 [31, 67, 127] := branch (takeCase row_5_4_2_1 (capEnd (by decide)))

private lemma row_5_4_3 : certified 2943639877849255 2815277469621120 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_5_4 : certified 241936375265 221326845096 [23, 31, 67, 127] := branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (capEnd (by decide)))))

private lemma row_5_5_1_1 : certified 3277512075714955 3229602559303680 [67, 127] := branch (capEnd (by decide))

private lemma row_5_5_1 : certified 105726195990805 100925079978240 [31, 67, 127] := branch (takeCase row_5_5_1_1 (capEnd (by decide)))

private lemma row_5_5_2 : certified 2431702507788515 2325482051165280 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_5_5 : certified 4596791130035 4205211665760 [23, 31, 67, 127] := branch (takeCase row_5_5_1 (takeCase row_5_5_2 (capEnd (by decide))))

private lemma row_5_6_1 : certified 2008797723825295 1917576558201024 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_5_6 : certified 87339031470665 79899023258376 [23, 31, 67, 127] := branch (takeCase row_5_6_1 (capEnd (by decide)))

private lemma row_5_7 : certified 1659441597942635 1518081443518080 [23, 31, 67, 127] := branch (capEnd (by decide))

private lemma row_5 : certified 1856465 1608936 [19, 23, 31, 67, 127] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (capEnd (by decide)))))))))

private lemma row_6_1_1_1_1 : certified 21905241810205 21846523330560 [127] := branch (takeCase (fun _ => quick 0 (by decide)) (capEnd (by decide)))

private lemma row_6_1_1_1 : certified 326943907615 321272401920 [67, 127] := branch (takeCase row_6_1_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_6_1_1_2 : certified 10135261136065 9969484222080 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_1_3 : certified 314193095218015 309064050647040 [67, 127] := branch (capEnd (by decide))

private lemma row_6_1_1_4 : certified 9739985951758465 9580995609820800 [67, 127] := branch (capEnd (by decide))

private lemma row_6_1_1 : certified 10546577665 10039762560 [31, 67, 127] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase row_6_1_1_4 (capEnd (by decide))))))

private lemma row_6_1_2_1 : certified 7519709875145 7402651594240 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_2_2 : certified 233111006129495 229713532283760 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_2_3 : certified 7226441190014345 7121350833658880 [67, 127] := branch (capEnd (by decide))

private lemma row_6_1_2 : certified 242571286295 231332862320 [31, 67, 127] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase row_6_1_2_3 (capEnd (by decide)))))

private lemma row_6_1_3_1 : certified 172953327128335 170274373017600 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_1_3_2 : certified 5361553140978385 5283826637702400 [67, 127] := branch (capEnd (by decide))

private lemma row_6_1_3 : certified 5579139584785 5321074156800 [31, 67, 127] := branch (takeCase row_6_1_3_1 (takeCase row_6_1_3_2 (capEnd (by decide))))

private lemma row_6_1_4_1 : certified 3977926523951705 3916323965754880 [67, 127] := branch (capEnd (by decide))

private lemma row_6_1_4 : certified 128320210450055 122385123929840 [31, 67, 127] := branch (takeCase row_6_1_4_1 (capEnd (by decide)))

private lemma row_6_1_5 : certified 2951364840351265 2814858268709760 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_6_1 : certified 458546855 418323440 [23, 31, 67, 127] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (capEnd (by decide)))))))

private lemma row_6_2_1_1 : certified 6211934244685 6120239256576 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_1_2 : certified 192569961585235 189918674430624 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_1_3 : certified 5969668809142285 5887670164826112 [67, 127] := branch (capEnd (by decide))

private lemma row_6_2_1 : certified 200384975635 191257476768 [31, 67, 127] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase row_6_2_1_3 (capEnd (by decide)))))

private lemma row_6_2_2_1 : certified 142874487627755 141020512870272 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_2_2_2 : certified 4429109116460405 4376042790005628 [67, 127] := branch (capEnd (by decide))

private lemma row_6_2_2 : certified 4608854439605 4406891027196 [31, 67, 127] := branch (takeCase row_6_2_2_1 (takeCase row_6_2_2_2 (capEnd (by decide))))

private lemma row_6_2_3_1 : certified 3286113215438365 3243726805985280 [67, 127] := branch (capEnd (by decide))

private lemma row_6_2_3 : certified 106003652110915 101366462687040 [31, 67, 127] := branch (takeCase row_6_2_3_1 (capEnd (by decide)))

private lemma row_6_2_4 : certified 2438083998551045 2331436610863452 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_6_2 : certified 8712390245 7969061532 [23, 31, 67, 127] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (capEnd (by decide))))))

private lemma row_6_3_1_1 : certified 118026750649015 116300609495040 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_6_3_1_2 : certified 3658829270119465 3608953288392960 [67, 127] := branch (capEnd (by decide))

private lemma row_6_3_1 : certified 3807314537065 3634394046720 [31, 67, 127] := branch (takeCase row_6_3_1_1 (takeCase row_6_3_1_2 (capEnd (by decide))))

private lemma row_6_3_2_1 : certified 2714615264927345 2679759877114880 [67, 127] := branch (capEnd (by decide))

private lemma row_6_3_2 : certified 87568234352495 83742496159840 [31, 67, 127] := branch (takeCase row_6_3_2_1 (capEnd (by decide)))

private lemma row_6_3_3 : certified 2014069390107385 1926228844761600 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_6_3 : certified 165535414655 151433085280 [23, 31, 67, 127] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (capEnd (by decide)))))

private lemma row_6_4_1_1 : certified 2242508262331285 2209727644025856 [67, 127] := branch (capEnd (by decide))

private lemma row_6_4_1 : certified 72338976204235 69053988875808 [31, 67, 127] := branch (takeCase row_6_4_1_1 (capEnd (by decide)))

private lemma row_6_4_2 : certified 1663796452697405 1591118993680076 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_6_4 : certified 3145172878445 2877249536492 [23, 31, 67, 127] := branch (takeCase row_6_4_1 (takeCase row_6_4_2 (capEnd (by decide))))

private lemma row_6_5_1 : certified 1374440547880465 1312026290628480 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_6_5 : certified 59758284690455 54667762109520 [23, 31, 67, 127] := branch (takeCase row_6_5_1 (capEnd (by decide)))

private lemma row_6_6 : certified 1135407409118645 1038687500997052 [23, 31, 67, 127] := branch (capEnd (by decide))

private lemma row_6 : certified 24134045 20916172 [19, 23, 31, 67, 127] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (capEnd (by decide))))))))

private lemma row_7_1_1_1 : certified 4250270798995 4176541286400 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))

private lemma row_7_1_1_2 : certified 131758394768845 129603296793600 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_1_3 : certified 4084510237834195 4017832717516800 [67, 127] := branch (capEnd (by decide))

private lemma row_7_1_1 : certified 137105509645 130516915200 [31, 67, 127] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase row_7_1_1_3 (capEnd (by decide)))))

private lemma row_7_1_2_1 : certified 97756228376885 96234472140800 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_1_2_2 : certified 3030443079683435 2986275963619200 [67, 127] := branch (capEnd (by decide))

private lemma row_7_1_2 : certified 3153426721835 3007327254400 [31, 67, 127] := branch (takeCase row_7_1_2_1 (takeCase row_7_1_2_2 (capEnd (by decide))))

private lemma row_7_1_3_1 : certified 2248393252668355 2213566881792000 [67, 127] := branch (capEnd (by decide))

private lemma row_7_1_3 : certified 72528814602205 69173965056000 [31, 67, 127] := branch (takeCase row_7_1_3_1 (capEnd (by decide)))

private lemma row_7_1_4 : certified 1668162735850715 1591006634492800 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_7_1 : certified 5961109115 5438204800 [23, 31, 67, 127] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (capEnd (by decide))))))

private lemma row_7_2_1_1 : certified 80755145180905 79563111505920 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_7_2_1_2 : certified 2503409500608055 2468942803918080 [67, 127] := branch (capEnd (by decide))

private lemma row_7_2_1 : certified 2605004683255 2486347234560 [31, 67, 127] := branch (takeCase row_7_2_1_1 (takeCase row_7_2_1_2 (capEnd (by decide))))

private lemma row_7_2_2_1 : certified 1857368339160815 1833266694282240 [67, 127] := branch (capEnd (by decide))

private lemma row_7_2_2 : certified 59915107714865 57289584196320 [31, 67, 127] := branch (takeCase row_7_2_2_1 (capEnd (by decide)))

private lemma row_7_2_3 : certified 1378047477441895 1317764034316800 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_7_2 : certified 113261073185 103597801440 [23, 31, 67, 127] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (capEnd (by decide)))))

private lemma row_7_3_1_1 : certified 1534347758437195 1511907945676800 [67, 127] := branch (capEnd (by decide))

private lemma row_7_3_1 : certified 49495088981845 47247123302400 [31, 67, 127] := branch (takeCase row_7_3_1_1 (capEnd (by decide)))

private lemma row_7_3_2 : certified 1138387046582435 1088652466092800 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_7_3 : certified 2151960390515 1968630137600 [23, 31, 67, 127] := branch (takeCase row_7_3_1 (takeCase row_7_3_2 (capEnd (by decide))))

private lemma row_7_4_1 : certified 940406690655055 897701868591360 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_7_4 : certified 40887247419785 37404244524640 [23, 31, 67, 127] := branch (takeCase row_7_4_1 (capEnd (by decide)))

private lemma row_7_5_1 : certified 17867727122446045 17056342029081600 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_7_5 : certified 776857700975915 710680917878400 [23, 31, 67, 127] := branch (takeCase row_7_5_1 (capEnd (by decide)))

private lemma row_7_6 : certified 14760296318542385 13502937711599840 [23, 31, 67, 127] := branch (capEnd (by decide))

private lemma row_7 : certified 313742585 271910240 [19, 23, 31, 67, 127] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))

private lemma row_8_1_1_1 : certified 55253520386935 54295036784640 [67, 127] := branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))

private lemma row_8_1_1_2 : certified 1712859131994985 1684842860223360 [67, 127] := branch (capEnd (by decide))

private lemma row_8_1_1 : certified 1782371625385 1696719899520 [31, 67, 127] := branch (takeCase row_8_1_1_1 (takeCase row_8_1_1_2 (capEnd (by decide))))

private lemma row_8_1_2_1 : certified 1270830968899505 1251048139246080 [67, 127] := branch (capEnd (by decide))

private lemma row_8_1_2 : certified 40994547383855 39095254351440 [31, 67, 127] := branch (takeCase row_8_1_2_1 (capEnd (by decide)))

private lemma row_8_1_3 : certified 942874589828665 899261546745600 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_8_1 : certified 77494418495 70696662480 [23, 31, 67, 127] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (capEnd (by decide)))))

private lemma row_8_2_1_1 : certified 1049816887351765 1034320450747392 [67, 127] := branch (capEnd (by decide))

private lemma row_8_2_1 : certified 33865060882315 32322514085856 [31, 67, 127] := branch (takeCase row_8_2_1_1 (capEnd (by decide)))

private lemma row_8_2_2 : certified 778896400293245 744764595394932 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_8_2_3 : certified 17914617206744635 17130932465503680 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_8_2 : certified 1472393951405 1346771420244 [23, 31, 67, 127] := branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))

private lemma row_8_3_1_1 : certified 19946520859683535 19654803316039680 [67, 127] := branch (capEnd (by decide))

private lemma row_8_3_1 : certified 643436156763985 614212603626240 [31, 67, 127] := branch (takeCase row_8_3_1_1 (capEnd (by decide)))

private lemma row_8_3_2 : certified 14799031605571655 14152482075221280 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_8_3 : certified 27975485076695 25592191817760 [23, 31, 67, 127] := branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))

private lemma row_8_4_1 : certified 12225286978515715 11670124304893536 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_8_4 : certified 531534216457205 486255179370564 [23, 31, 67, 127] := branch (takeCase row_8_4_1 (capEnd (by decide)))

private lemma row_8_5 : certified 10099150112686895 9238851942873840 [23, 31, 67, 127] := branch (capEnd (by decide))

private lemma row_8 : certified 4078653605 3534833124 [19, 23, 31, 67, 127] := branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))

private lemma row_9_1_1_1 : certified 718295765030155 705835478261760 [67, 127] := branch (capEnd (by decide))

private lemma row_9_1_1 : certified 23170831130005 22057358695680 [31, 67, 127] := branch (takeCase row_9_1_1_1 (capEnd (by decide)))

private lemma row_9_1_2_1 : certified 16520802595693565 16263625811614720 [67, 127] := branch (capEnd (by decide))

private lemma row_9_1_2 : certified 532929115990115 508238306612960 [31, 67, 127] := branch (takeCase row_9_1_2_1 (capEnd (by decide)))

private lemma row_9_1_3 : certified 12257369667772645 11690400108710400 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_9_1 : certified 1007427440435 919056612320 [23, 31, 67, 127] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))

private lemma row_9_2_1_1 : certified 13647619535572945 13446165860886528 [67, 127] := branch (capEnd (by decide))

private lemma row_9_2_1 : certified 440245791470095 420192683152704 [31, 67, 127] := branch (takeCase row_9_2_1_1 (capEnd (by decide)))

private lemma row_9_2_2 : certified 10125653203812185 9681939740976888 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_9_2 : certified 19141121368265 17508028464696 [23, 31, 67, 127] := branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))

private lemma row_9_3_1 : certified 8364670037931805 7984763847836160 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_9_3 : certified 363681305997035 332698493659840 [23, 31, 67, 127] := branch (takeCase row_9_3_1 (capEnd (by decide)))

private lemma row_9_4 : certified 6909944813943665 6321317332367576 [23, 31, 67, 127] := branch (capEnd (by decide))

private lemma row_9 : certified 53022496865 45952830616 [19, 23, 31, 67, 127] := branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))

private lemma row_10_1_1_1 : certified 9337844945392015 9175861217464320 [67, 127] := branch (capEnd (by decide))

private lemma row_10_1_1 : certified 301220804690065 286745663045760 [31, 67, 127] := branch (takeCase row_10_1_1_1 (capEnd (by decide)))

private lemma row_10_1_2 : certified 6928078507871495 6607097986012720 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_10_1 : certified 13096556725655 11947735960240 [23, 31, 67, 127] := branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))

private lemma row_10_2_1 : certified 5723195289111235 5462504881021728 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_10_2 : certified 248834577787445 227604370042572 [23, 31, 67, 127] := branch (takeCase row_10_2_1 (capEnd (by decide)))

private lemma row_10_3 : certified 4727856977961455 4325080417606880 [23, 31, 67, 127] := branch (capEnd (by decide))

private lemma row_10 : certified 689292459245 597386798012 [19, 23, 31, 67, 127] := branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))

private lemma row_11_1_1 : certified 3915870460970845 3727693619596800 [31, 67, 127] := branch (capEnd (by decide))

private lemma row_11_1 : certified 170255237433515 155320567483200 [23, 31, 67, 127] := branch (takeCase row_11_1_1 (capEnd (by decide)))

private lemma row_11_2 : certified 3234849511236785 2958856810554960 [23, 31, 67, 127] := branch (capEnd (by decide))

private lemma row_11 : certified 8960801970185 7766028374160 [19, 23, 31, 67, 127] := branch (takeCase row_11_1 (takeCase row_11_2 (capEnd (by decide))))

private lemma row_12_1 : certified 2213318086635695 2019167377281680 [23, 31, 67, 127] := branch (capEnd (by decide))

private lemma row_12 : certified 116490425612405 100958368864084 [19, 23, 31, 67, 127] := branch (takeCase row_12_1 (capEnd (by decide)))

private lemma row_13 : certified 1514375532961265 1312458795233096 [19, 23, 31, 67, 127] := branch (capEnd (by decide))

private lemma row_14 : certified 19686881928496445 17061964338030252 [19, 23, 31, 67, 127] := branch (capEnd (by decide))

private lemma row : certified 5 4 [13, 19, 23, 31, 67, 127] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))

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

private def start : Finset ℕ := {1,3,5,13,15,19,23,39,31}
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 149 at hi
  have u : i ≤ 118 := by omega
  interval_cases i
  · exact ⟨{31},by decide,by decide⟩
  · exact ⟨{1,31},by decide,by decide⟩
  · exact ⟨{1,13,19},by decide,by decide⟩
  · exact ⟨{3,31},by decide,by decide⟩
  · exact ⟨{1,3,31},by decide,by decide⟩
  · exact ⟨{5,31},by decide,by decide⟩
  · exact ⟨{1,5,31},by decide,by decide⟩
  · exact ⟨{15,23},by decide,by decide⟩
  · exact ⟨{39},by decide,by decide⟩
  · exact ⟨{1,39},by decide,by decide⟩
  · exact ⟨{3,15,23},by decide,by decide⟩
  · exact ⟨{3,39},by decide,by decide⟩
  · exact ⟨{1,3,39},by decide,by decide⟩
  · exact ⟨{5,39},by decide,by decide⟩
  · exact ⟨{1,5,39},by decide,by decide⟩
  · exact ⟨{15,31},by decide,by decide⟩
  · exact ⟨{1,15,31},by decide,by decide⟩
  · exact ⟨{1,3,5,39},by decide,by decide⟩
  · exact ⟨{3,15,31},by decide,by decide⟩
  · exact ⟨{19,31},by decide,by decide⟩
  · exact ⟨{1,19,31},by decide,by decide⟩
  · exact ⟨{13,39},by decide,by decide⟩
  · exact ⟨{1,13,39},by decide,by decide⟩
  · exact ⟨{15,39},by decide,by decide⟩
  · exact ⟨{1,15,39},by decide,by decide⟩
  · exact ⟨{1,3,13,39},by decide,by decide⟩
  · exact ⟨{3,15,39},by decide,by decide⟩
  · exact ⟨{19,39},by decide,by decide⟩
  · exact ⟨{1,19,39},by decide,by decide⟩
  · exact ⟨{1,5,15,39},by decide,by decide⟩
  · exact ⟨{3,19,39},by decide,by decide⟩
  · exact ⟨{23,39},by decide,by decide⟩
  · exact ⟨{1,23,39},by decide,by decide⟩
  · exact ⟨{1,5,19,39},by decide,by decide⟩
  · exact ⟨{3,23,39},by decide,by decide⟩
  · exact ⟨{1,3,23,39},by decide,by decide⟩
  · exact ⟨{5,23,39},by decide,by decide⟩
  · exact ⟨{1,5,23,39},by decide,by decide⟩
  · exact ⟨{15,23,31},by decide,by decide⟩
  · exact ⟨{39,31},by decide,by decide⟩
  · exact ⟨{1,39,31},by decide,by decide⟩
  · exact ⟨{1,13,19,39},by decide,by decide⟩
  · exact ⟨{3,39,31},by decide,by decide⟩
  · exact ⟨{1,3,39,31},by decide,by decide⟩
  · exact ⟨{5,39,31},by decide,by decide⟩
  · exact ⟨{1,5,39,31},by decide,by decide⟩
  · exact ⟨{15,23,39},by decide,by decide⟩
  · exact ⟨{1,15,23,39},by decide,by decide⟩
  · exact ⟨{1,3,5,39,31},by decide,by decide⟩
  · exact ⟨{3,15,23,39},by decide,by decide⟩
  · exact ⟨{19,23,39},by decide,by decide⟩
  · exact ⟨{1,19,23,39},by decide,by decide⟩
  · exact ⟨{13,39,31},by decide,by decide⟩
  · exact ⟨{1,13,39,31},by decide,by decide⟩
  · exact ⟨{15,39,31},by decide,by decide⟩
  · exact ⟨{1,15,39,31},by decide,by decide⟩
  · exact ⟨{1,3,13,39,31},by decide,by decide⟩
  · exact ⟨{3,15,39,31},by decide,by decide⟩
  · exact ⟨{19,39,31},by decide,by decide⟩
  · exact ⟨{1,19,39,31},by decide,by decide⟩
  · exact ⟨{1,5,15,39,31},by decide,by decide⟩
  · exact ⟨{3,19,39,31},by decide,by decide⟩
  · exact ⟨{23,39,31},by decide,by decide⟩
  · exact ⟨{1,23,39,31},by decide,by decide⟩
  · exact ⟨{1,5,19,39,31},by decide,by decide⟩
  · exact ⟨{3,23,39,31},by decide,by decide⟩
  · exact ⟨{1,3,23,39,31},by decide,by decide⟩
  · exact ⟨{5,23,39,31},by decide,by decide⟩
  · exact ⟨{1,5,23,39,31},by decide,by decide⟩
  · exact ⟨{1,3,15,19,23,39},by decide,by decide⟩
  · exact ⟨{3,5,23,39,31},by decide,by decide⟩
  · exact ⟨{13,19,39,31},by decide,by decide⟩
  · exact ⟨{1,13,19,39,31},by decide,by decide⟩
  · exact ⟨{15,19,39,31},by decide,by decide⟩
  · exact ⟨{1,15,19,39,31},by decide,by decide⟩
  · exact ⟨{13,23,39,31},by decide,by decide⟩
  · exact ⟨{1,13,23,39,31},by decide,by decide⟩
  · exact ⟨{15,23,39,31},by decide,by decide⟩
  · exact ⟨{1,15,23,39,31},by decide,by decide⟩
  · exact ⟨{1,3,13,23,39,31},by decide,by decide⟩
  · exact ⟨{3,15,23,39,31},by decide,by decide⟩
  · exact ⟨{19,23,39,31},by decide,by decide⟩
  · exact ⟨{1,19,23,39,31},by decide,by decide⟩
  · exact ⟨{1,5,15,23,39,31},by decide,by decide⟩
  · exact ⟨{3,19,23,39,31},by decide,by decide⟩
  · exact ⟨{1,3,19,23,39,31},by decide,by decide⟩
  · exact ⟨{5,19,23,39,31},by decide,by decide⟩
  · exact ⟨{1,5,19,23,39,31},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 57, 65, 67, 69, 93, 95, 115, 127, 155, 195, 201, 247, 285, 299, 335, 345, 381, 403, 437, 465, 589, 635, 713, 741, 871, 897, 1005, 1209, 1235, 1273, 1311, 1495, 1541, 1651, 1767, 1905, 2015, 2077, 2139, 2185, 2413, 2613, 2921, 2945, 3565, 3705, 3819, 3937, 4355, 4485, 4623, 4953, 5681, 6045, 6231, 6365, 6555, 7239, 7657, 7705, 8255, 8509, 8763, 8835, 9269, 10385, 10695, 11811, 12065, 13065, 13547, 14605, 16549, 17043, 19095, 19685, 20033, 22971, 23115, 24765, 25527, 27001, 27807, 28405, 29279, 31155, 31369, 36195, 37973, 38285, 39463, 40641, 42545, 43815, 46345, 47771, 49647, 51181, 55499, 59055, 60099, 67735, 74803, 81003, 82745, 85215, 87837, 90551, 94107, 100165, 110617, 113919, 114855, 118389, 127635, 135005, 139035, 143313, 146395, 153543, 156845, 161671, 166497, 176111, 189865, 195707, 197315, 203205, 224409, 238855, 248235, 255905, 263779, 271653, 277495, 300495, 331851, 374015, 380627, 405015, 439185, 452755, 470535, 485013, 513019, 528333, 553085, 569595, 587121, 591945, 621023, 716565, 721487, 767715, 791337, 808355, 832485, 880555, 907649, 972439, 978535, 1122045, 1141881, 1177163, 1318895, 1358265, 1539057, 1659255, 1720469, 1863069, 1903135, 2101723, 2164461, 2425065, 2544191, 2565095, 2641665, 2722947, 2917317, 2935605, 3105115, 3429127, 3531489, 3607435, 3718433, 3956685, 4538245, 4862195, 5011801, 5161407, 5709405, 5885815, 6066917, 6305169, 7632573, 7695285, 8602345, 9315345, 10287381, 10508615, 10822305, 11155299, 11799437, 12720955, 13614735, 14586585, 15035403, 17145635, 17657445, 18200751, 18592165, 22366097, 25059005, 25807035, 30334585, 31525845, 35398311, 38162865, 48339629, 51436905, 55776495, 58997185, 65153413, 67098291, 75177015, 78869921, 91003755, 111830485, 115271423, 145018887, 176991555, 195460239, 236609763, 241698145, 325767065, 335491455, 345814269, 394349605, 576357115, 725094435, 977301195, 1183048815, 1498528499, 1729071345, 4495585497, 7492642495]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 22477927485 31 31 22443068355 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 50)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 ∨ E=42 := by
  obtain ⟨v,hv⟩ := ho
  omega


set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 129 ≤ p) (hq : p+2 ≤ q)
    (d e f g h i a b : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) (hi : 0 < i)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 15*13^d*19^e*23^f*31^g*67^h*127^i*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 5*13^d*19^e*23^f*31^g*67^h*127^i
  let D := 4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 31 g*geomSum 67 h*geomSum 127 i
  let m := p^a*q^b
  have em : n = 3*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 22477927485 ≤ 3*N := Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
      (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 67)) (Nat.le_self_pow hi.ne' 127))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 129^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 129^8 ≤ m := by
      rw [show 129^8=129^7*129 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 22477927485*129^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 129 ≤ x) : (3*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 129) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=3) (by decide) (by decide)).mul_left
      (((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=67) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=127) (by decide) (by decide)).pow_left _))
  have sv : sig (3*N) = 6*D := by
    have base : sig 15 = 24 := by decide
    rw [show 3*N = 15*13^d*19^e*23^f*31^g*67^h*127^i by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g*67^h) (127^i) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*31^g) (67^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 13),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 31),
      sigSum (by norm_num : Nat.Prime 67),
      sigSum (by norm_num : Nat.Prime 127)]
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
  have cert : certified N D [] := row d hd (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide) i hi (by decide)
  have lim : 3*N*129^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(3*N*m) < sig (3*N*m) := by
      have up : 3*N*m < wt (3*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 22477927485 vl (by decide)
  have mult : 12 ∣ sig (3*N*m) := by
    rw [sys]
    have x : 2 ∣ D := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _) _) _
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
  let M := 13^(d-1)*19^(e-1)*23^(f-1)*31^(g-1)*67^(h-1)*127^(i-1)*m
  have en : 3*N*m = 22477927485*M := by
    unfold N M
    conv_lhs => rw [← Nat.sub_add_cancel hd,← Nat.sub_add_cancel he,← Nat.sub_add_cancel hf,← Nat.sub_add_cancel hg,← Nat.sub_add_cancel hh,← Nat.sub_add_cancel hi,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ]
    ring
  rw [en] at hw defi top mult ne
  have small : M < 3000000*3000000 := by clear * - top; omega
  have dm : m ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have pw : p ≤ 3000000 := by
    have lc : p*p ≤ m := Nat.mul_le_mul (Nat.le_self_pow ha.ne' _) pm
    by_contra! high
    exact small.not_ge ((Nat.mul_le_mul high.le high.le).trans (lc.trans dm))
  have bound : bounded (3000000*p) M := bound_prod
    (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num : Nat.Prime 13) (by omega) _)
      (bound_pwr (by norm_num : Nat.Prime 19) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 23) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 67) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 127) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (4495585497*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
      (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 22477927485*M = 4495585497*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (4495585497*M) := (show Odd 4495585497 by decide).mul
    ((((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
      (show Odd 31 by decide).pow).mul (show Odd 67 by decide).pow).mul (show Odd 127 by decide).pow).mul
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
  closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (31, 1, false), (67, 1, false), (127, 1, false)] 129 2 (10 ^ 21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨p5,e5⟩, _, ⟨_, rfl, he5, g5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain ⟨⟨p6,e6⟩, _, ⟨_, rfl, he6, g6⟩, hs7, rfl⟩ := List.forall₂_cons_left_iff.mp hs6
  obtain ⟨⟨p7,e7⟩, _, ⟨_, rfl, he7, g7⟩, hs8, rfl⟩ := List.forall₂_cons_left_iff.mp hs7
  obtain rfl := List.forall₂_nil_left_iff.mp hs8
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain rfl := List.length_eq_zero_iff.mp hl2
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,_,ha,hq,_,Q,_,hb,_⟩
  have eq0 : 1 = e0 := g0 rfl
  have eq1 : 1 = e1 := g1 rfl
  subst e0 e1
  intro n top hw hd
  have en : n = 15*13^e2*19^e3*23^e4*31^e5*67^e6*127^e7*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e2 e3 e4 e5 e6 e7 a b he2 he3 he4 he5 he6 he7 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := caseK
