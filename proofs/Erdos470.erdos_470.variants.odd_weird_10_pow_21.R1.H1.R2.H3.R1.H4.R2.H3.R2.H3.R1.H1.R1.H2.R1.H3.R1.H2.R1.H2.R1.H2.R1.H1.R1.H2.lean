import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
/-
Erdős 470, a case of Fang's bound (arXiv:2207.12906).
Astra 6.3 Medium, extending the team's maximal subset-sum band argument.
Grow the represented interval by the smaller remaining prime. Bound the
larger prime using the size cutoff and monotonicity of abundancy. To
exclude excesses 2 and 6, certify the exponent cases and test the allowed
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
private def period (M : ℕ) := if 3 ∣ M then M/3 else M

private lemma progression {A M x m v : ℕ}
    (eq : A*m+3=M*v) (inv : A*x%M=3) : period M ∣ m+x := by
  have splitA : A*x = 3+M*(A*x/M) := by rw [← inv,Nat.mod_add_div]
  have d : M ∣ 3*(m+x) := by
    have witness : x*(A*m+3) = M*((A*x/M)*m)+3*(m+x) := by
      calc
        _ = (A*x)*m+3*x := by ring
        _ = _ := by nth_rw 1 [splitA]; ring
    rw [eq] at witness
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
      (witness ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  unfold period
  split
  next h =>
    have e := Nat.mul_div_cancel' h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) (by rw [e]; exact d)
  next h =>
    exact ((show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left d

private def progress (A M : ℕ) : ℕ → ℕ → Bool
  | n,0 => decide (10^21 ≤ 1*A*n)
  | n,k+1 =>
    let v := (A*n+3)/M
    decide (¬ (n < v ∧ v-n ∣ n-1)) && progress A M (n+period M) k

private lemma progress_sound {A M m v : ℕ} (pos : 0 < M) (top : 1*A*m < 10^21)
    (eq : A*m+3=M*v) (ad : m < v ∧ v-m ∣ m-1)
    (n k : ℕ) (h : progress A M n k = true)
    (j : ℕ) (hj : m=n+period M*j) : False := by
  induction k generalizing n j with
  | zero =>
    have big : 10^21 ≤ 1*A*n := of_decide_eq_true h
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
  decide (¬ x ∣ 3 ∧ x ∣ A ∧ x ∣ M) ||
  (decide (0 < x ∧ x < period M ∧ A*x%M = 3 ∧ 0 < M) && progress A M (period M-x) k)

private def suspect (N D a p : ℕ) : Prop :=
  p.Prime ∧ D*geomSum p a < N*p^a ∧ ∃ m v : ℕ, 1*(N*p^a)*m < 10^21 ∧
    N*p^a*m+3=D*geomSum p a*v ∧ (m<v ∧ v-m ∣ m-1)

private lemma checkP_sound {N D a p x k : ℕ}
    (h : checkP N D a p x k = true) : ¬ suspect N D a p := by
  rintro ⟨P,defic,m,v,top,eq,ad⟩
  let A := N*p^a
  let M := D*geomSum p a
  change A*m+3=M*v at eq
  unfold checkP at h
  rcases Bool.or_eq_true_iff.mp h with small|big
  · rcases Bool.or_eq_true_iff.mp small with comp|gcd
    · rcases Bool.or_eq_true_iff.mp comp with d|l
      · obtain ⟨lo,hi,d⟩ := of_decide_eq_true d
        rcases (Nat.dvd_prime P).mp d with e|e <;> omega
      · exact defic.not_ge (of_decide_eq_true l)
    · obtain ⟨lo,da,dm⟩ := of_decide_eq_true gcd
      have d : x ∣ A*m+3 := eq ▸ dvd_mul_of_dvd_left dm _
      exact lo ((Nat.dvd_add_right (dvd_mul_of_dvd_left da m)).mp d)
  obtain ⟨a1,run⟩ := Bool.and_eq_true_iff.mp big
  obtain ⟨lo,hi,inv,mp⟩ := of_decide_eq_true a1
  change A*x%M=3 at inv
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

private def limit (N D : ℕ) := max 41 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 1*N*41*(4000000*41) ∨ N≤D ∨
  let u := limit N D
  10^21 ≤ 1*N*u*(4000000*41) ∨
  D*(u+1)*(4000000*41+1) ≤ N*u*(4000000*41) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(4000000*41+1) ≤ N*u^2*(4000000*41))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 41 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 1*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 1*N) (sz : 10^21 ≤ B*41^3*(4000000*41)) :
    q ≤ 4000000*p := by
  by_contra! h
  have tq : 4000000*41 ≤ q := by omega
  have pp : 41 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 4000000*41 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
  rcases ok with size|opp|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
  · exact dt.not_ge opp
  have sm : a+b ≤ 3 := by
    by_contra! bad
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bb.ne'
    have le : 41^3 ≤ p^a*q^k := by
      refine (Nat.pow_le_pow_right (by decide : 0<41) (show 3≤a+k by omega)).trans ?_
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ,← mul_assoc (p^a)]
      at top
    rw [← mul_assoc] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
  have one : b=1 := by
    by_contra! hb
    have le : 41^3 ≤ p^a*q^(b-1) := by
      have l : 41^2 ≤ q^(b-1) :=
        le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
      rw [show 41^3=41*41^2 by decide]; exact Nat.mul_le_mul pp l
    conv_rhs at sz => rw [mul_assoc]
    have eq : q^b = q^(b-1)*q := by rw [← pow_succ,Nat.sub_add_cancel bb]
    rw [eq,← mul_assoc (p^a)] at top
    exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
  subst b
  norm_num [geomSum] at ab
  let u := limit N D
  have ul : 41 ≤ u := le_max_left _ _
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
  rcases checks with size|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (pu.trans (Nat.le_self_pow aa.ne' p)) qq)))
  have upper : D*geomSum p a*(4000000*41+1) ≤ N*p^a*(4000000*41) := by
    have t : D*(u+1)*(4000000*41+1) ≤ N*u*(4000000*41) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(4000000*41+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-4000000*41 ≤ q-4000000*41 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    41 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    1*(N*p^a)*m < 10^21 → N*p^a*m+3 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 41 n)
    (cap : 10^21 ≤ 1*(N*(41+2*n)^a)*(41+2*n) ∨
      D*(41+2*n)^2 ≤ N*(40+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 41+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 1 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (40+2*n) (by omega)
      rw [show 40+2*n+1 = 41+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (40+2*n)^2*x) eq
      have pos : 0 < (40+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-20) (by omega)
  rw [show 41+2*(k-20)=p by omega] at bad
  exact bad ⟨P,df,m,v,top,eq,ad⟩

private def denied (N D c : ℕ) := ∀ m v : ℕ, 0 < m → N*m < 10^21 → N*m+c ≠ D*v

private def key (N D c x : ℕ) :=
  ¬ Nat.gcd N D ∣ c ∨
  N.Coprime D ∧ N*x%D=c ∧ 10^21 ≤ N*(D-x)

private instance (N D c x : ℕ) : Decidable (key N D c x) := by unfold key; infer_instance

private lemma unlock {N D c x : ℕ} (ok : key N D c x) : denied N D c := by
  intro m v pos top eq
  rcases ok with bad|⟨co,inv,cap⟩
  · apply bad
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left N D) m)).mp
    rw [eq]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right N D) _
  · have e : N*x = c+D*(N*x/D) := by rw [← inv,Nat.mod_add_div]
    have d : D ∣ m+x := by
      apply co.symm.dvd_of_dvd_mul_left
      rw [mul_add,e,← add_assoc,eq,← mul_add]
      exact dvd_mul_right _ _
    have le := Nat.le_of_dvd (show 0 < m+x by omega) d
    exact top.not_ge (cap.trans (Nat.mul_le_mul_left _ (by omega)))

private def clearKeys (N D x : ℕ) := key N D 1 x ∧ key N D 13 (13*x%D)
private instance (N D x : ℕ) : Decidable (clearKeys N D x) := by unfold clearKeys; infer_instance
private lemma openKeys {N D : ℕ} (x : ℕ) (ok : clearKeys N D x) : denied N D 1 ∧ denied N D 13 :=
  ⟨unlock ok.1, unlock ok.2⟩

private def shield (N D : ℕ) := D<N → withinRange N D ∧ (N*40^2 < D*41^2 → denied N D 1 ∧ denied N D 13) ∧ ∀ a : ℕ, 0<a → a≤7 → barrier N D a

private lemma quick {N D : ℕ} (x y : ℕ) (h : withinRange N D ∧ (D<N → N*40^2 < D*41^2 → clearKeys N D y) ∧
    (N≤D ∨ D*41^2≤N*40^2 ∨ (¬ x ∣ 3 ∧ x ∣ N ∧ x ∣ D) ∨
    (0<x ∧ x<period D ∧ N*x%D=3 ∧ 10^21 ≤ 1*N*(period D-x)))) : shield N D := by
  intro dt
  refine ⟨h.1,fun r => openKeys y (h.2.1 dt r),?_⟩
  intro a _ _
  rcases h.2.2 with opp|low|⟨lo,hn,hd⟩|⟨lo,hi,inv,cap⟩
  · exact False.elim (dt.not_ge opp)
  · exact block (n:=0) (by intro i hi; omega) (Or.inr low)
  · intro p m v _ _ _ _ _ _ eq _
    have dn : x ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
    have dz : x ∣ N*p^a*m+3 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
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
    rw [mul_assoc 1,mul_assoc N,← mul_assoc 1] at top
    exact top.not_ge (cap.trans (Nat.mul_le_mul_left _ (by omega)))
private def certified (N D : ℕ) : List ℕ → Prop
  | [] => 1*N*41^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ N*xs.prod*41^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil =>
    intro h
    simp only [List.prod_nil, mul_one] at size
    simp only [one_mul] at h
    exact False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    rw [List.prod_cons,← mul_assoc] at size
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : e ≠ 0) x))))

private lemma ce {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ (N*x^k)*xs.prod*41^2) :
    above N D x k xs := by
  intro e h hx
  apply vacant
  exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left N (Nat.pow_le_pow_right hx h))))

private lemma tc {N D x k : ℕ} {xs : List ℕ}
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
private lemma entry0 : safe 96914433 94556160 1 41 21 :=
  scan_sound 96914433 94556160 1 41 [(21,0),(33,0),(3,0),(1301346413,145),(7,0),(3,0),(882844247,114),(5,0),(3,0),(408428249,92),(445673791,86),(3,0),(5,0),(51,0),(3,0),(2033418341,64),(111,0),(3,0),(7,0),(352905229,51),(3,0)] (by decide)
private lemma entry1 : barrier 96914433 94556160 1 := block (n:=21) entry0 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry2 : safe 96914433 94556160 2 41 21 :=
  scan_sound 96914433 94556160 2 41 [(0,0),(52760641819,0),(3,0),(111,0),(7,0),(3,0),(21,0),(5,0),(3,0),(57725177851,0),(17221694251,0),(3,0),(5,0),(21,0),(3,0),(73236859891,0),(45900101779,0),(3,0),(7,0),(21,0),(3,0)] (by decide)
private lemma entry3 : barrier 96914433 94556160 2 := block (n:=21) entry2 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry4 : safe 96914433 94556160 3 41 21 :=
  scan_sound 96914433 94556160 3 41 [(0,0),(1221,0),(3,0),(51,0),(7,0),(3,0),(4095030008783,0),(5,0),(3,0),(6005509841729,0),(6395012083591,0),(3,0),(5,0),(51,0),(3,0),(2540317649141,0),(111,0),(3,0),(7,0),(6925733396269,0),(3,0)] (by decide)
private lemma entry5 : barrier 96914433 94556160 3 := block (n:=21) entry4 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry6 : safe 96914433 94556160 4 41 21 :=
  scan_sound 96914433 94556160 4 41 [(0,0),(59581062235891,0),(3,0),(33,0),(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(266490948978451,0),(3,0),(5,0),(394808212653331,0),(3,0),(33,0),(130771698753571,0),(3,0),(7,0),(289030730296771,0),(3,0)] (by decide)
private lemma entry7 : barrier 96914433 94556160 4 := block (n:=21) entry6 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry8 : safe 96914433 94556160 5 41 21 :=
  scan_sound 96914433 94556160 5 41 [(0,0),(33,0),(3,0),(777,0),(7,0),(3,0),(21,0),(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(357,0),(3,0),(309977993072261,0),(777,0),(3,0),(7,0),(21,0),(3,0)] (by decide)
private lemma entry9 : barrier 96914433 94556160 5 := block (n:=21) entry8 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry10 : safe 96914433 94556160 6 41 16 :=
  scan_sound 96914433 94556160 6 41 [(0,0),(21,0),(3,0),(123544081809917539,0),(7,0),(3,0),(87,0),(5,0),(3,0),(593157238472959531,0),(1247856166917829051,0),(3,0),(5,0),(1973947994259789499,0),(3,0),(21,0)] (by decide)
private lemma entry11 : barrier 96914433 94556160 6 := block (n:=16) entry10 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry12 : safe 96914433 94556160 7 41 1 :=
  scan_sound 96914433 94556160 7 41 [(0,0)] (by decide)
private lemma entry13 : barrier 96914433 94556160 7 := block (n:=1) entry12 (by decide)
private lemma entry14 : certified 96914433 94556160 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry1
  · exact entry3
  · exact entry5
  · exact entry7
  · exact entry9
  · exact entry11
  · exact entry13

private lemma entry15 : certified 2619309 2488320 [37] := branch (tc entry14 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 30438577339 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 1223551267706743 0 (by decide)) (tc (fun _=>quick 901770717243499 0 (by decide)) (ce (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry16 : safe 2810518557 2745280512 1 41 23 :=
  scan_sound 2810518557 2745280512 1 41 [(0,0),(33,0),(3,0),(3187181713,0),(7,0),(3,0),(14429063683,0),(5,0),(3,0),(9239287021,0),(1075556363,0),(3,0),(5,0),(3417,0),(3,0),(20050812649,0),(111,0),(3,0),(7,0),(71767614641,1),(3,0),(21,0),(5,0)] (by decide)
private lemma entry17 : barrier 2810518557 2745280512 1 := block (n:=23) entry16 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry18 : safe 2810518557 2745280512 2 41 23 :=
  scan_sound 2810518557 2745280512 2 41 [(0,0),(0,0),(3,0),(111,0),(7,0),(3,0),(21,0),(5,0),(3,0),(2753828052215,0),(1979214865895,0),(3,0),(5,0),(1407,0),(3,0),(3608882751311,0),(2819486317679,0),(3,0),(7,0),(21,0),(3,0),(5232543403079,0),(5,0)] (by decide)
private lemma entry19 : barrier 2810518557 2745280512 2 := block (n:=23) entry18 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry20 : safe 2810518557 2745280512 3 41 23 :=
  scan_sound 2810518557 2745280512 3 41 [(0,0),(0,0),(3,0),(51,0),(7,0),(3,0),(37022590336987,0),(5,0),(3,0),(36764584758901,0),(158236916434163,0),(3,0),(5,0),(3417,0),(3,0),(274026099614905,0),(111,0),(3,0),(7,0),(424527527145041,0),(3,0),(21,0),(5,0)] (by decide)
private lemma entry21 : barrier 2810518557 2745280512 3 := block (n:=23) entry20 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry22 : safe 2810518557 2745280512 4 41 23 :=
  scan_sound 2810518557 2745280512 4 41 [(0,0),(0,0),(3,0),(33,0),(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(989357585034479,0),(3,0),(5,0),(201,0),(3,0),(33,0),(24306942924111167,0),(3,0),(7,0),(9942841750466399,0),(3,0),(34724393865512879,0),(5,0)] (by decide)
private lemma entry23 : barrier 2810518557 2745280512 4 := block (n:=23) entry22 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry24 : safe 2810518557 2745280512 5 41 22 :=
  scan_sound 2810518557 2745280512 5 41 [(0,0),(0,0),(3,0),(777,0),(7,0),(3,0),(21,0),(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(23919,0),(3,0),(460981685406452617,0),(777,0),(3,0),(7,0),(21,0),(3,0),(21,0)] (by decide)
private lemma entry25 : barrier 2810518557 2745280512 5 := block (n:=22) entry24 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry26 : safe 2810518557 2745280512 6 41 2 :=
  scan_sound 2810518557 2745280512 6 41 [(0,0),(0,0)] (by decide)
private lemma entry27 : barrier 2810518557 2745280512 6 := block (n:=2) entry26 (by decide)
private lemma entry28 : barrier 2810518557 2745280512 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry29 : certified 2810518557 2745280512 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry17
  · exact entry19
  · exact entry21
  · exact entry23
  · exact entry25
  · exact entry27
  · exact entry28

private lemma entry30 : certified 75959961 72244224 [37] := branch (tc entry29 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 967402692791 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 28398251463988643 0 (by decide)) (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry31 : safe 81505038153 79616286720 1 41 23 :=
  scan_sound 81505038153 79616286720 1 41 [(0,0),(33,0),(3,0),(567354697733,0),(7,0),(3,0),(758498859167,0),(5,0),(3,0),(128097660689,0),(835658639431,0),(3,0),(5,0),(51,0),(3,0),(357631129661,0),(111,0),(3,0),(7,0),(230041352869,0),(3,0),(21,0),(5,0)] (by decide)
private lemma entry32 : barrier 81505038153 79616286720 1 := block (n:=23) entry31 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry33 : safe 81505038153 79616286720 2 41 23 :=
  scan_sound 81505038153 79616286720 2 41 [(0,0),(0,0),(3,0),(111,0),(7,0),(3,0),(21,0),(5,0),(3,0),(60767390295331,0),(54637868060371,0),(3,0),(5,0),(21,0),(3,0),(27704029129051,0),(100846867140859,0),(3,0),(7,0),(21,0),(3,0),(181108914636979,0),(5,0)] (by decide)
private lemma entry34 : barrier 81505038153 79616286720 2 := block (n:=23) entry33 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry35 : safe 81505038153 79616286720 3 41 23 :=
  scan_sound 81505038153 79616286720 3 41 [(0,0),(0,0),(3,0),(51,0),(7,0),(3,0),(3628279413771863,0),(5,0),(3,0),(2649756310464569,0),(3891710135012431,0),(3,0),(5,0),(51,0),(3,0),(211578939362381,0),(111,0),(3,0),(7,0),(1040815848077509,0),(3,0),(21,0),(5,0)] (by decide)
private lemma entry36 : barrier 81505038153 79616286720 3 := block (n:=23) entry35 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry37 : safe 81505038153 79616286720 4 41 23 :=
  scan_sound 81505038153 79616286720 4 41 [(0,0),(0,0),(3,0),(33,0),(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(326244510155807611,0),(3,0),(5,0),(126982321150298491,0),(3,0),(33,0),(217939075715394571,0),(3,0),(7,0),(306546958185487531,0),(3,0),(1179759565765528891,0),(5,0)] (by decide)
private lemma entry38 : barrier 81505038153 79616286720 4 := block (n:=23) entry37 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry39 : safe 81505038153 79616286720 5 41 4 :=
  scan_sound 81505038153 79616286720 5 41 [(0,0),(0,0),(3,0),(777,0)] (by decide)
private lemma entry40 : barrier 81505038153 79616286720 5 := block (n:=4) entry39 (by decide)
private lemma entry41 : barrier 81505038153 79616286720 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry42 : barrier 81505038153 79616286720 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry43 : certified 81505038153 79616286720 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry32
  · exact entry34
  · exact entry36
  · exact entry38
  · exact entry40
  · exact entry41
  · exact entry42

private lemma entry44 : certified 2202838869 2095165440 [37] := branch (tc entry43 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 29230920618979 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry45 : certified 63882327201 60759880704 [37] := branch (tc (fun _=>quick 713213910695 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 936158168404991 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry46 : certified 1852587488829 1762036623360 [37] := branch (tc (fun _=>quick 6930274707091 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 16003946598953419 0 (by decide)) (ce (by decide)))))

private lemma entry47 : certified 53725037176041 51099062160384 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry48 : certified 1558026078105189 1481872802734080 [37] := branch (tc (fun _=>quick 6204963475382011 0 (by decide)) (ce (by decide)))

private lemma entry49 : certified 90321 82944 [29, 37] := branch (tc entry15 (tc entry30 (tc entry44 (tc entry45 (tc entry46 (tc entry47 (tc entry48 (ce (by decide)))))))))

private lemma entry50 : certified 60244107 57335040 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))))))

private lemma entry51 : certified 1747079103 1664627328 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry52 : certified 50665293987 48276103680 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry53 : certified 1469293525623 1400008917888 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry54 : certified 42609512243067 40600260529920 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry55 : certified 1235675855048943 1177407557278848 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry56 : certified 2077383 1911168 [29, 37] := branch (tc entry50 (tc entry51 (tc entry52 (tc entry53 (tc entry54 (tc entry55 (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry57 : safe 51267735057 50114764800 1 41 24 :=
  scan_sound 51267735057 50114764800 1 41 [(0,0),(0,0),(3,0),(733869798557,0),(7,0),(3,0),(159,0),(5,0),(3,0),(676343646281,0),(358956879439,0),(3,0),(5,0),(51,0),(3,0),(1095648412949,0),(111,0),(3,0),(7,0),(771550333501,0),(3,0),(21,0),(5,0),(3,0)] (by decide)
private lemma entry58 : barrier 51267735057 50114764800 1 := block (n:=24) entry57 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry59 : safe 51267735057 50114764800 2 41 24 :=
  scan_sound 51267735057 50114764800 2 41 [(0,0),(0,0),(3,0),(111,0),(7,0),(3,0),(1113,0),(5,0),(3,0),(51125125936459,0),(12007412229499,0),(3,0),(5,0),(21,0),(3,0),(30187343444419,0),(19394153086051,0),(3,0),(7,0),(21,0),(3,0),(69233162680411,0),(5,0),(3,0)] (by decide)
private lemma entry60 : barrier 51267735057 50114764800 2 := block (n:=24) entry59 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry61 : safe 51267735057 50114764800 3 41 24 :=
  scan_sound 51267735057 50114764800 3 41 [(0,0),(0,0),(3,0),(51,0),(7,0),(3,0),(159,0),(5,0),(3,0),(2167859536010801,0),(1182782880628759,0),(3,0),(5,0),(51,0),(3,0),(3340543190733989,0),(111,0),(3,0),(7,0),(3516367865728861,0),(3,0),(21,0),(5,0),(3,0)] (by decide)
private lemma entry62 : barrier 51267735057 50114764800 3 := block (n:=24) entry61 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry63 : safe 51267735057 50114764800 4 41 24 :=
  scan_sound 51267735057 50114764800 4 41 [(0,0),(0,0),(3,0),(33,0),(7,0),(3,0),(1749,0),(5,0),(3,0),(33,0),(202607213382267619,0),(3,0),(5,0),(242343064965558499,0),(3,0),(33,0),(169937519705791219,0),(3,0),(7,0),(482015066099687059,0),(3,0),(769965526354331299,0),(5,0),(3,0)] (by decide)
private lemma entry64 : barrier 51267735057 50114764800 4 := block (n:=24) entry63 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry65 : safe 51267735057 50114764800 5 41 6 :=
  scan_sound 51267735057 50114764800 5 41 [(0,0),(0,0),(3,0),(777,0),(7,0),(3,0)] (by decide)
private lemma entry66 : barrier 51267735057 50114764800 5 := block (n:=6) entry65 (by decide)
private lemma entry67 : barrier 51267735057 50114764800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry68 : barrier 51267735057 50114764800 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry69 : certified 51267735057 50114764800 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry58
  · exact entry60
  · exact entry62
  · exact entry64
  · exact entry66
  · exact entry67
  · exact entry68

private lemma entry70 : certified 1385614461 1318809600 [37] := branch (tc entry69 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 6335286894091 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry71 : certified 40182819369 38289438720 [37] := branch (tc (fun _=>quick 198043699631 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 489552462417479 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry72 : certified 1165301761701 1110437683200 [37] := branch (tc (fun _=>quick 10072427605819 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 15828614370755251 0 (by decide)) (ce (by decide)))))

private lemma entry73 : certified 33793751089329 32202736773120 [37] := branch (tc (fun _=>quick 264752401751351 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry74 : certified 980018781590541 933879410380800 [37] := branch (tc (fun _=>quick 309780693506659 0 (by decide)) (ce (by decide)))

private lemma entry75 : certified 47779809 43960320 [29, 37] := branch (tc entry70 (tc entry71 (tc entry72 (tc entry73 (tc entry74 (ce (by decide)))))))

private lemma entry76 : certified 31869132603 30332724480 [37] := branch (tc (fun _=>quick 106041978533 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 503438398787117 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry77 : certified 924204845487 880660100736 [37] := branch (tc (fun _=>quick 7370859444265 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 14109054210710353 0 (by decide)) (ce (by decide)))))

private lemma entry78 : certified 26801940519123 25540154012160 [37] := branch (tc (fun _=>quick 276810005419133 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry79 : certified 777256275054567 740665477443456 [37] := branch (tc (fun _=>quick 4906529129531617 0 (by decide)) (ce (by decide)))

private lemma entry80 : certified 1098935607 1011090816 [29, 37] := branch (tc entry76 (tc entry77 (tc entry78 (tc entry79 (ce (by decide))))))

private lemma entry81 : certified 732990049869 697652766720 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry82 : certified 21256711446201 20255185327104 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry83 : certified 616444631939829 587423629578240 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry84 : certified 25275518961 23255092224 [29, 37] := branch (tc entry81 (tc entry82 (tc entry83 (ce (by decide)))))

private lemma entry85 : certified 16858771146987 16046013738240 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry86 : certified 488904363262623 465869265533568 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry87 : certified 14178226534616067 13510743567598080 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry88 : certified 581336936103 534867124608 [29, 37] := branch (tc entry85 (tc entry86 (tc entry87 (ce (by decide)))))

private lemma entry89 : certified 387751736380701 369058316083200 [37] := branch (tc (fun _=>quick 865847088348019 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry90 : certified 11244800355040329 10714993110282240 [37] := branch (tc (fun _=>quick 19448828698195151 0 (by decide)) (ce (by decide)))

private lemma entry91 : certified 13370749530369 12301943869440 [29, 37] := branch (tc entry89 (tc entry90 (ce (by decide))))

private lemma entry92 : certified 8918289936756123 8488341270017280 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry93 : certified 307527239198487 282944709000576 [29, 37] := branch (tc entry92 (ce (by decide)))

private lemma entry94 : certified 3927 3456 [23, 29, 37] := branch (tc entry49 (tc entry56 (tc entry75 (tc entry80 (tc entry84 (tc entry88 (tc entry91 (tc entry93 (ce (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry95 : safe 1647545361 1612707840 1 41 27 :=
  scan_sound 1647545361 1612707840 1 41 [(0,0),(0,0),(3,0),(11003039389,0),(7,0),(3,0),(19007661031,1),(5,0),(3,0),(30523021897,1),(3736566863,0),(3,0),(5,0),(51,0),(3,0),(6556847893,0),(111,0),(3,0),(7,0),(28103320637,0),(3,0),(21,0),(5,0),(3,0),(45240394507,1),(7,0),(3,0)] (by decide)
private lemma entry96 : barrier 1647545361 1612707840 1 := block (n:=27) entry95 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry97 : safe 1647545361 1612707840 2 41 27 :=
  scan_sound 1647545361 1612707840 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(21,0),(5,0),(3,0),(639122309963,0),(1731483779963,0),(3,0),(5,0),(21,0),(3,0),(560451538883,0),(1525899934307,0),(3,0),(7,0),(21,0),(3,0),(3724211693147,0),(5,0),(3,0),(1250079050243,0),(7,0),(3,0)] (by decide)
private lemma entry98 : barrier 1647545361 1612707840 2 := block (n:=27) entry97 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry99 : safe 1647545361 1612707840 3 41 27 :=
  scan_sound 1647545361 1612707840 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(55522698091999,0),(5,0),(3,0),(20172495986737,0),(15184410570263,0),(3,0),(5,0),(51,0),(3,0),(6356556594853,0),(111,0),(3,0),(7,0),(151935657208157,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0)] (by decide)
private lemma entry100 : barrier 1647545361 1612707840 3 := block (n:=27) entry99 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry101 : safe 1647545361 1612707840 4 41 27 :=
  scan_sound 1647545361 1612707840 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(4723577336242403,0),(3,0),(5,0),(5524761734708963,0),(3,0),(33,0),(14041440834498803,0),(3,0),(7,0),(4681768069170323,0),(3,0),(11928549308554403,0),(5,0),(3,0),(33586568635615283,0),(7,0),(3,0)] (by decide)
private lemma entry102 : barrier 1647545361 1612707840 4 := block (n:=27) entry101 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry103 : safe 1647545361 1612707840 5 41 26 :=
  scan_sound 1647545361 1612707840 5 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(21,0),(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(357,0),(3,0),(576435098951555893,0),(777,0),(3,0),(7,0),(21,0),(3,0),(21,0),(5,0),(3,0),(21,0),(7,0)] (by decide)
private lemma entry104 : barrier 1647545361 1612707840 5 := block (n:=26) entry103 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry105 : safe 1647545361 1612707840 6 41 4 :=
  scan_sound 1647545361 1612707840 6 41 [(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma entry106 : barrier 1647545361 1612707840 6 := block (n:=4) entry105 (by decide)
private lemma entry107 : barrier 1647545361 1612707840 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry108 : certified 1647545361 1612707840 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry96
  · exact entry98
  · exact entry100
  · exact entry102
  · exact entry104
  · exact entry106
  · exact entry107

private lemma entry109 : certified 44528253 42439680 [37] := branch (tc entry108 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 237590701067 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 35625190120091399 0 (by decide)) (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry110 : safe 47778815469 46822284288 1 41 30 :=
  scan_sound 47778815469 46822284288 1 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(30885366995,0),(5,0),(3,0),(888004756253,0),(935647689307,0),(3,0),(5,0),(3417,0),(3,0),(363341171033,0),(111,0),(3,0),(7,0),(54701292193,0),(3,0),(21,0),(5,0),(3,0),(504502417223,0),(7,0),(3,0),(5,0),(21,0),(3,0)] (by decide)
private lemma entry111 : barrier 47778815469 46822284288 1 := block (n:=30) entry110 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry112 : safe 47778815469 46822284288 2 41 30 :=
  scan_sound 47778815469 46822284288 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(21,0),(5,0),(3,0),(7299222793351,0),(45900409510519,0),(3,0),(5,0),(1407,0),(3,0),(29906311838047,0),(7016708625535,0),(3,0),(7,0),(21,0),(3,0),(67432856814295,0),(5,0),(3,0),(123688223110303,0),(7,0),(3,0),(5,0),(63339592566895,0),(3,0)] (by decide)
private lemma entry113 : barrier 47778815469 46822284288 2 := block (n:=30) entry112 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry114 : safe 47778815469 46822284288 3 41 30 :=
  scan_sound 47778815469 46822284288 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(1007297664064811,0),(5,0),(3,0),(288309849312293,0),(636609064880323,0),(3,0),(5,0),(3417,0),(3,0),(510078043144745,0),(111,0),(3,0),(7,0),(6792775049497153,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(21,0),(3,0)] (by decide)
private lemma entry115 : barrier 47778815469 46822284288 3 := block (n:=30) entry114 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry116 : safe 47778815469 46822284288 4 41 30 :=
  scan_sound 47778815469 46822284288 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(46826976201060607,0),(3,0),(5,0),(201,0),(3,0),(33,0),(391224892322565199,0),(3,0),(7,0),(366892957822329967,0),(3,0),(375976497924439999,0),(5,0),(3,0),(210140580400738447,0),(7,0),(3,0),(5,0),(33,0),(3,0)] (by decide)
private lemma entry117 : barrier 47778815469 46822284288 4 := block (n:=30) entry116 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry118 : safe 47778815469 46822284288 5 41 6 :=
  scan_sound 47778815469 46822284288 5 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)
private lemma entry119 : barrier 47778815469 46822284288 5 := block (n:=6) entry118 (by decide)
private lemma entry120 : barrier 47778815469 46822284288 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry121 : barrier 47778815469 46822284288 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry122 : certified 47778815469 46822284288 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry111
  · exact entry113
  · exact entry115
  · exact entry117
  · exact entry119
  · exact entry120
  · exact entry121

private lemma entry123 : certified 1291319337 1232165376 [37] := branch (tc entry122 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 14879805934663 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry124 : certified 37448260773 35734210560 [37] := branch (tc (fun _=>quick 17525654843 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 527129717803187 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry125 : certified 1085999562417 1036293520896 [37] := branch (tc (fun _=>quick 3749233103671 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 92970908908303 0 (by decide)) (ce (by decide)))))

private lemma entry126 : certified 31493987310093 30052513520640 [37] := branch (tc (fun _=>quick 65249843185763 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry127 : certified 913325631992697 871522893513216 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry128 : certified 1535457 1414656 [29, 37] := branch (tc entry109 (tc entry123 (tc entry124 (tc entry125 (tc entry126 (tc entry127 (ce (by decide))))))))

private lemma entry129 : certified 1024149819 977880960 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry130 : certified 29700344751 28391143872 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry131 : certified 861309997779 823375768320 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry132 : certified 24977989935591 23877929877312 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry133 : certified 724361708132139 692459999038080 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry134 : certified 35315511 32596032 [29, 37] := branch (tc entry129 (tc entry130 (tc entry131 (tc entry132 (tc entry133 (ce (by decide)))))))

private lemma entry135 : certified 23555445837 22493030400 [37] := branch (tc (fun _=>quick 74731277987 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 167752702892123 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry136 : certified 683107929273 653047649280 [37] := branch (tc (fun _=>quick 2977120777663 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 4899254684291287 0 (by decide)) (ce (by decide)))))

private lemma entry137 : certified 19810129948917 18939131596800 [37] := branch (tc (fun _=>quick 167402492896907 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry138 : certified 574493768518593 549235566074880 [37] := branch (tc (fun _=>quick 824711281158343 0 (by decide)) (ce (by decide)))

private lemma entry139 : certified 812256753 749767680 [29, 37] := branch (tc entry135 (tc entry136 (tc entry137 (tc entry138 (ce (by decide))))))

private lemma entry140 : certified 541775254251 517341467520 [37] := branch (tc (fun _=>quick 133053663829 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 3473406524689501 0 (by decide)) (ce (by decide)))))

private lemma entry141 : certified 15711482373279 15020147273664 [37] := branch (tc (fun _=>quick 110343414108185 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry142 : certified 455632988825091 435601515651840 [37] := branch (tc (fun _=>quick 463486030374829 0 (by decide)) (ce (by decide)))

private lemma entry143 : certified 13213356675927639 12632461198618944 [37] := branch (tc (fun _=>quick 17427198959530065 0 (by decide)) (ce (by decide)))

private lemma entry144 : certified 18681905319 17244715584 [29, 37] := branch (tc entry140 (tc entry141 (tc entry142 (tc entry143 (ce (by decide))))))

private lemma entry145 : certified 12460830847773 11898855521280 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry146 : certified 361364094585417 345463438634496 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry147 : certified 10479558742977093 10018836348917760 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry148 : certified 429683822337 396628517376 [29, 37] := branch (tc entry145 (tc entry146 (tc entry147 (ce (by decide)))))

private lemma entry149 : certified 286599109498779 273673678757760 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry150 : certified 8311374175464591 7945659139933632 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry151 : certified 9882727913751 9122455958592 [29, 37] := branch (tc entry149 (tc entry150 (ce (by decide))))

private lemma entry152 : certified 6591779518471917 6294494613196800 [37] := branch (tc (fun _=>quick 33629610604906307 0 (by decide)) (ce (by decide)))

private lemma entry153 : certified 227302742016273 209816487106560 [29, 37] := branch (tc entry152 (ce (by decide)))

private lemma entry154 : certified 66759 58944 [23, 29, 37] := branch (tc entry128 (tc entry134 (tc entry139 (tc entry144 (tc entry148 (tc entry151 (tc entry153 (ce (by decide)))))))))

private lemma entry155 : certified 756980301 721612800 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 957 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))))))

private lemma entry156 : certified 21952428729 20950824960 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 957 0 (by decide)) (ce (by decide))))))

private lemma entry157 : certified 636620433141 607597977600 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))))

private lemma entry158 : certified 18461992561089 17620365404160 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry159 : certified 535397784271581 510990620774400 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry160 : certified 15526535743875849 14818728026511360 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry161 : certified 26102769 24053760 [29, 37] := branch (tc entry155 (tc entry156 (tc entry157 (tc entry158 (tc entry159 (tc entry160 (ce (by decide))))))))

private lemma entry162 : certified 17410546923 16627161600 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 6699 0 (by decide)) (ce (by decide))))))

private lemma entry163 : certified 504905860767 482741925120 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))))

private lemma entry164 : certified 14642269962243 14000070067200 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry165 : certified 424625828905047 406002586187520 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry166 : certified 12314149038246363 11774075553676800 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry167 : certified 600363687 554238720 [29, 37] := branch (tc entry162 (tc entry163 (tc entry164 (tc entry165 (tc entry166 (ce (by decide)))))))

private lemma entry168 : certified 400442579229 382454784000 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))))

private lemma entry169 : certified 11612834797641 11103937228800 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))))

private lemma entry170 : certified 336772209131589 322026928128000 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry171 : certified 9766394064816081 9338793664204800 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry172 : certified 13808364801 12748492800 [29, 37] := branch (tc entry168 (tc entry169 (tc entry170 (tc entry171 (ce (by decide))))))

private lemma entry173 : certified 9210179322267 8796490099200 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))))

private lemma entry174 : certified 267095200345743 255391429213440 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry175 : certified 7745760810026547 7406644663526400 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry176 : certified 317592390423 293216336640 [29, 37] := branch (tc entry173 (tc entry174 (tc entry175 (ce (by decide)))))

private lemma entry177 : certified 211834124412141 202319302348800 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry178 : certified 6143189607952089 5874003744860160 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry179 : certified 7304624979729 6743976744960 [29, 37] := branch (tc entry177 (tc entry178 (ce (by decide))))

private lemma entry180 : certified 4872184861479243 4653343984089600 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry181 : certified 168006374533767 155111466136320 [29, 37] := branch (tc entry180 (ce (by decide)))

private lemma entry182 : certified 1134903 1002240 [23, 29, 37] := branch (tc entry161 (tc entry167 (tc entry172 (tc entry176 (tc entry179 (tc entry181 (ce (by decide))))))))

private lemma entry183 : certified 12868665117 12267555840 [37] := branch (tc (fun _=>quick 81231676787 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 24839945253803 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry184 : certified 373191288393 356168037888 [37] := branch (tc (fun _=>quick 3126120809167 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 286168689260647 0 (by decide)) (ce (by decide)))))

private lemma entry185 : certified 10822547363397 10329282017280 [37] := branch (tc (fun _=>quick 86219581173467 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 114400460348025683 0 (by decide)) (ce (by decide)))))

private lemma entry186 : certified 313853873538513 299549587419648 [37] := branch (tc (fun _=>quick 1935236166580567 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry187 : certified 9101762332616877 8686938444088320 [37] := branch (tc (fun _=>quick 7299744194833667 0 (by decide)) (ce (by decide)))

private lemma entry188 : certified 443747073 408918528 [29, 37] := branch (tc entry183 (tc entry184 (tc entry185 (tc entry186 (tc entry187 (ce (by decide)))))))

private lemma entry189 : certified 295979297691 282664932480 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry190 : certified 8583399633039 8206705206336 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry191 : certified 248918589358131 238003873148160 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry192 : certified 7218639091385799 6902121743461056 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry193 : certified 10206182679 9422164416 [29, 37] := branch (tc entry189 (tc entry190 (tc entry191 (tc entry192 (ce (by decide))))))

private lemma entry194 : certified 6807523846893 6501804595200 [37] := branch (tc (fun _=>quick 72276031849283 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 83555612771302907 0 (by decide)) (ce (by decide)))))

private lemma entry195 : certified 197418191559897 188769060080640 [37] := branch (tc (fun _=>quick 1975727693781727 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry196 : certified 5725127555237013 5474519469158400 [37] := branch (tc (fun _=>quick 36625284667102763 0 (by decide)) (ce (by decide)))

private lemma entry197 : certified 234742201617 216726819840 [29, 37] := branch (tc entry194 (tc entry195 (tc entry196 (ce (by decide)))))

private lemma entry198 : certified 156573048478539 149542016837760 [37] := branch (tc (fun _=>quick 510631219818421 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry199 : certified 4540618405877631 4341703222189632 [37] := branch (tc (fun _=>quick 30468487898281337 0 (by decide)) (ce (by decide)))

private lemma entry200 : certified 5399070637191 4984733894592 [29, 37] := branch (tc entry198 (tc entry199 (ce (by decide))))

private lemma entry201 : certified 3601180115006397 3439466898416640 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry202 : certified 124178624655393 114648896613888 [29, 37] := branch (tc entry201 (ce (by decide)))

private lemma entry203 : certified 19293351 17038272 [23, 29, 37] := branch (tc entry188 (tc entry193 (tc entry197 (tc entry200 (tc entry202 (ce (by decide)))))))

private lemma entry204 : certified 218767306989 208548587520 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry205 : certified 6344251902681 6054860657664 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry206 : certified 183983305177749 175597910691840 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry207 : certified 5335515850154721 5092346361682944 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry208 : certified 7543700241 6951619584 [29, 37] := branch (tc entry204 (tc entry205 (tc entry206 (tc entry207 (ce (by decide))))))

private lemma entry209 : certified 5031648060747 4805307037440 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry210 : certified 145917793761663 139514080987008 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry211 : certified 4231616019088227 4046068525524480 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry212 : certified 173505105543 160176901248 [29, 37] := branch (tc entry209 (tc entry210 (tc entry211 (ce (by decide)))))

private lemma entry213 : certified 115727905397181 110530751385600 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry214 : certified 3356109256518249 3209076148561920 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry215 : certified 3990617427489 3684358379520 [29, 37] := branch (tc entry213 (tc entry214 (ce (by decide))))

private lemma entry216 : certified 2661741824135163 2542215971393280 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry217 : certified 91784200832247 84740532379776 [29, 37] := branch (tc entry216 (ce (by decide)))

private lemma entry218 : certified 327986967 289650816 [23, 29, 37] := branch (tc entry208 (tc entry212 (tc entry215 (tc entry217 (ce (by decide))))))

private lemma entry219 : certified 3719044218813 3545326126080 [37] := branch (tc (fun _=>quick 11995318226963 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 43532202434654027 0 (by decide)) (ce (by decide)))))

private lemma entry220 : certified 107852282345577 102932635193856 [37] := branch (tc (fun _=>quick 847616172996079 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry221 : certified 3127716188021733 2985164598159360 [37] := branch (tc (fun _=>quick 19814992338498683 0 (by decide)) (ce (by decide)))

private lemma entry222 : certified 128242904097 118177537536 [29, 37] := branch (tc entry219 (tc entry220 (tc entry221 (ce (by decide)))))

private lemma entry223 : certified 85538017032699 81690222821760 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry224 : certified 2480602493948271 2371739469258432 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry225 : certified 2949586794231 2723007427392 [29, 37] := branch (tc entry223 (tc entry224 (ce (by decide))))

private lemma entry226 : certified 1967374391752077 1879022846822400 [37] := branch (tc (fun _=>quick 10737490761266147 0 (by decide)) (ce (by decide)))

private lemma entry227 : certified 67840496267313 62634094894080 [29, 37] := branch (tc entry226 (ce (by decide)))

private lemma entry228 : certified 5575778439 4924064064 [23, 29, 37] := branch (tc entry222 (tc entry225 (tc entry227 (ce (by decide)))))

private lemma entry229 : certified 63223751719821 60270544281600 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry230 : certified 1833488799874809 1749854802309120 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry231 : certified 2180129369649 2009018142720 [29, 37] := branch (tc entry229 (tc entry230 (ce (by decide))))

private lemma entry232 : certified 1454146289555883 1388733791155200 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry233 : certified 50142975501927 46291126371840 [29, 37] := branch (tc entry232 (ce (by decide)))

private lemma entry234 : certified 94788233463 83709089280 [23, 29, 37] := branch (tc entry231 (tc entry233 (ce (by decide))))

private lemma entry235 : certified 1074803779236957 1024599252925440 [37] := branch (tc (fun _=>quick 267292153394867 0 (by decide)) (ce (by decide)))

private lemma entry236 : certified 37062199284033 34153308430848 [29, 37] := branch (tc entry235 (ce (by decide)))

private lemma entry237 : certified 1611399968871 1423054517952 [23, 29, 37] := branch (tc entry236 (ce (by decide)))

private lemma entry238 : certified 231 192 [17, 23, 29, 37] := branch (tc entry94 (tc entry154 (tc entry182 (tc entry203 (tc entry218 (tc entry228 (tc entry234 (tc entry237 (ce (by decide))))))))))

private lemma entry239 : certified 28812399 27578880 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))))))

private lemma entry240 : certified 835559571 800706816 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry241 : certified 24231227559 23221416960 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry242 : certified 702705599211 673422011136 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry243 : certified 20378462377119 19529239242240 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry244 : certified 590975408936451 566347938944256 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry245 : certified 993531 919296 [29, 37] := branch (tc entry239 (tc entry240 (tc entry241 (tc entry242 (tc entry243 (tc entry244 (ce (by decide))))))))

private lemma entry246 : certified 662685177 635463360 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry247 : certified 19217870133 18449619552 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry248 : certified 557318233857 535060149120 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry249 : certified 16162228781853 15516765506592 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry250 : certified 468704634673737 449986220873280 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry251 : certified 13592434405538373 13049600426507232 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry252 : certified 22851213 21182112 [29, 37] := branch (tc entry246 (tc entry247 (tc entry248 (tc entry249 (tc entry250 (tc entry251 (ce (by decide))))))))

private lemma entry253 : certified 15241759071 14616806400 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry254 : certified 442011013059 424374612480 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry255 : certified 12818319378711 12307350988800 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry256 : certified 371731261982619 356913665902080 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry257 : certified 10780206597495951 10350496798387200 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry258 : certified 525577899 487226880 [29, 37] := branch (tc entry253 (tc entry254 (tc entry255 (tc entry256 (tc entry257 (ce (by decide)))))))

private lemma entry259 : certified 350560458633 336187696320 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry260 : certified 10166253300357 9760649449824 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry261 : certified 294821345710353 283070040301440 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry262 : certified 8549819025600237 8209042374998304 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry263 : certified 12088291677 11206256544 [29, 37] := branch (tc entry259 (tc entry260 (tc entry261 (tc entry262 (ce (by decide))))))

private lemma entry264 : certified 8062890548559 7732318164480 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry265 : certified 233823825908211 224494970708736 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry266 : certified 6780890951338119 6510611894492160 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry267 : certified 278030708571 257743938816 [29, 37] := branch (tc entry264 (tc entry265 (tc entry266 (ce (by decide)))))

private lemma entry268 : certified 185446482616857 177843318932160 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry269 : certified 5377947995888853 5163384359663712 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry270 : certified 6394706297133 5928110631072 [29, 37] := branch (tc entry268 (tc entry269 (ce (by decide))))

private lemma entry271 : certified 4265269100187711 4090396336588800 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry272 : certified 147078244834059 136346544552960 [29, 37] := branch (tc entry271 (ce (by decide)))

private lemma entry273 : certified 43197 38304 [23, 29, 37] := branch (tc entry245 (tc entry252 (tc entry258 (tc entry263 (tc entry267 (tc entry270 (tc entry272 (ce (by decide)))))))))

private lemma entry274 : certified 489810783 470373120 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry275 : certified 14204512707 13656499584 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry276 : certified 411930868503 396054167040 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry277 : certified 11945995186587 11485586523264 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry278 : certified 346433860411023 333082024853760 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry279 : certified 10046581951919667 9659378736438144 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry280 : certified 16890027 15679104 [29, 37] := branch (tc entry274 (tc entry275 (tc entry276 (tc entry277 (tc entry278 (tc entry279 (ce (by decide))))))))

private lemma entry281 : certified 11265648009 10838180640 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry282 : certified 326703792261 314668511248 [37] := branch (tc (fun _=>quick 7 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 7 0 (by decide)) (ce (by decide)))))

private lemma entry283 : certified 9474409975569 9125748098880 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry284 : certified 274757889291501 264647056140208 [37] := branch (tc (fun _=>quick 7 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry285 : certified 7967978789453529 7674764989338720 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry286 : certified 388470621 361272688 [29, 37] := branch (tc entry281 (tc entry282 (tc entry283 (tc entry284 (tc entry285 (ce (by decide)))))))

private lemma entry287 : certified 259109904207 249297753600 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry288 : certified 7514187222003 7237944779520 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry289 : certified 217911429438087 209908708531200 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry290 : certified 6319431453704523 6087360857329920 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry291 : certified 8934824283 8309925120 [29, 37] := branch (tc entry287 (tc entry288 (tc entry289 (tc entry290 (ce (by decide))))))

private lemma entry292 : certified 5959527796761 5733867931680 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry293 : certified 172826306106069 166473298949776 [37] := branch (tc (fun _=>quick 7 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry294 : certified 5011962877076001 4827916798474560 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry295 : certified 205500958509 191128931056 [29, 37] := branch (tc entry292 (tc entry293 (tc entry294 (ce (by decide)))))

private lemma entry296 : certified 137069139325503 131878982027520 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry297 : certified 3975005040439587 3828886444865664 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry298 : certified 4726522045707 4395966067584 [29, 37] := branch (tc entry296 (tc entry297 (ce (by decide))))

private lemma entry299 : certified 3152590204486569 3033216606231840 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry300 : certified 108710007051261 101107220207728 [29, 37] := branch (tc entry299 (ce (by decide)))

private lemma entry301 : certified 734349 653296 [23, 29, 37] := branch (tc entry280 (tc entry286 (tc entry291 (tc entry295 (tc entry298 (tc entry300 (ce (by decide))))))))

private lemma entry302 : certified 8326783311 7997875200 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 6699 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))))))

private lemma entry303 : certified 241476716019 232204976640 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 6699 0 (by decide)) (ce (by decide))))))

private lemma entry304 : certified 7002824764551 6734210918400 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))))

private lemma entry305 : certified 203081918171979 195292383229440 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry306 : certified 5889375626987391 5663479380249600 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry307 : certified 287130459 266595840 [29, 37] := branch (tc entry302 (tc entry303 (tc entry304 (tc entry305 (tc entry306 (ce (by decide)))))))

private lemma entry308 : certified 191516016153 184284374400 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 6699 0 (by decide)) (ce (by decide))))))

private lemma entry309 : certified 5553964468437 5350389670080 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))))

private lemma entry310 : certified 161064969584673 155167443244800 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry311 : certified 4670884117955517 4499861996911680 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry312 : certified 6604000557 6142812480 [29, 37] := branch (tc entry308 (tc entry309 (tc entry310 (tc entry311 (ce (by decide))))))

private lemma entry313 : certified 4404868371519 4238873856000 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))))

private lemma entry314 : certified 127741182774051 123068637619200 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry315 : certified 3704494300447479 3569131786752000 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry316 : certified 151892012811 141295795200 [29, 37] := branch (tc entry313 (tc entry314 (tc entry315 (ce (by decide)))))

private lemma entry317 : certified 101311972544937 97494431932800 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry318 : certified 2938047203803173 2830588340448960 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry319 : certified 3493516294653 3249814397760 [29, 37] := branch (tc entry317 (tc entry318 (ce (by decide))))

private lemma entry320 : certified 2330175368533551 2242372267699200 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry321 : certified 80350874777019 74745742256640 [29, 37] := branch (tc entry320 (ce (by decide)))

private lemma entry322 : certified 12483933 11108160 [23, 29, 37] := branch (tc entry307 (tc entry312 (tc entry316 (tc entry319 (tc entry321 (ce (by decide)))))))

private lemma entry323 : certified 141555316287 135965410560 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry324 : certified 4105104172323 3947529086592 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry325 : certified 119048020997367 114482875691520 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry326 : certified 3452392608923643 3320007927234432 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry327 : certified 4881217803 4532180352 [29, 37] := branch (tc entry323 (tc entry324 (tc entry325 (tc entry326 (ce (by decide))))))

private lemma entry328 : certified 3255772274601 3132869668320 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry329 : certified 94417395963429 90957649370224 [37] := branch (tc (fun _=>quick 7 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry330 : certified 2738104482939441 2637876260725440 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry331 : certified 112268009469 104428988944 [29, 37] := branch (tc entry328 (tc entry329 (tc entry330 (ce (by decide)))))

private lemma entry332 : certified 74882762315823 72061667596800 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry333 : certified 2171600107158867 2092190415893760 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry334 : certified 2582164217787 2402055586560 [29, 37] := branch (tc entry332 (tc entry333 (ce (by decide))))

private lemma entry335 : certified 1722303533263929 1657424019951840 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry336 : certified 59389777009101 55247467331728 [29, 37] := branch (tc entry335 (ce (by decide)))

private lemma entry337 : certified 212226861 188840848 [23, 29, 37] := branch (tc entry327 (tc entry331 (tc entry334 (tc entry336 (ce (by decide))))))

private lemma entry338 : certified 2406440376879 2311413511680 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry339 : certified 69786770929491 67108038955776 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry340 : certified 2023816356955239 1946210176834560 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry341 : certified 82980702651 77047117056 [29, 37] := branch (tc entry338 (tc entry339 (tc entry340 (ce (by decide)))))

private lemma entry342 : certified 55348128668217 53258819664960 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry343 : certified 1605095731378293 1546281064272672 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry344 : certified 1908556160973 1775293988832 [29, 37] := branch (tc entry342 (tc entry343 (ce (by decide))))

private lemma entry345 : certified 1273006959368991 1225049161190400 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry346 : certified 43896791702379 40834972039680 [29, 37] := branch (tc entry345 (ce (by decide)))

private lemma entry347 : certified 3607856637 3210296544 [23, 29, 37] := branch (tc entry341 (tc entry344 (tc entry346 (ce (by decide)))))

private lemma entry348 : certified 40909486406943 39294031230720 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry349 : certified 1186375105801347 1140836706731904 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry350 : certified 1410671945067 1309801041024 [29, 37] := branch (tc entry348 (tc entry349 (ce (by decide))))

private lemma entry351 : certified 940918187359689 905399969607840 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry352 : certified 32445454736541 30179998986928 [29, 37] := branch (tc entry351 (ce (by decide)))

private lemma entry353 : certified 61333562829 54575043376 [23, 29, 37] := branch (tc entry350 (tc entry352 (ce (by decide))))

private lemma entry354 : certified 695461268918031 667998532454400 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry355 : certified 23981423066139 22266617748480 [29, 37] := branch (tc entry354 (ce (by decide)))

private lemma entry356 : certified 15995609185114713 15391799518636800 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry357 : certified 551572730521197 513059983954560 [29, 37] := branch (tc entry356 (ce (by decide)))

private lemma entry358 : certified 1042670568093 927775739520 [23, 29, 37] := branch (tc entry355 (tc entry357 (ce (by decide))))

private lemma entry359 : certified 11822841571606527 11355975053256960 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry360 : certified 407684192124363 378532501775232 [29, 37] := branch (tc entry359 (ce (by decide)))

private lemma entry361 : certified 17725399657581 15772187573968 [23, 29, 37] := branch (tc entry360 (ce (by decide)))

private lemma entry362 : certified 2541 2128 [17, 23, 29, 37] := branch (tc entry273 (tc entry301 (tc entry322 (tc entry337 (tc entry347 (tc entry353 (tc entry358 (tc entry361 (ce (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry363 : safe 11726646393 11535851520 1 41 41 :=
  scan_sound 11726646393 11535851520 1 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(183,0),(3,0),(5,0),(51,0),(3,0),(38839532621,0),(111,0),(3,0),(7,0),(83191498549,0),(3,0),(21,0),(5,0),(3,0),(88533987539,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(148328650477,0),(3,0),(226301781713,0),(33,0),(3,0),(4190338187,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma entry364 : barrier 11726646393 11535851520 1 := block (n:=41) entry363 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry365 : safe 11726646393 11535851520 2 41 41 :=
  scan_sound 11726646393 11535851520 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(21,0),(3,0),(398831787211,0),(13653586314859,0),(3,0),(7,0),(21,0),(3,0),(14732348587939,0),(5,0),(3,0),(1955047036171,0),(7,0),(3,0),(5,0),(2514761742619,0),(3,0),(14974348410451,0),(23600395004299,0),(3,0),(21,0),(21,0),(3,0),(8580158433979,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma entry366 : barrier 11726646393 11535851520 2 := block (n:=41) entry365 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry367 : safe 11726646393 11535851520 3 41 41 :=
  scan_sound 11726646393 11535851520 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(51,0),(3,0),(177703765845341,0),(111,0),(3,0),(7,0),(1027657116405589,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(2713666103584573,0),(3,0),(4300245590126297,0),(33,0),(3,0),(693176330507243,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma entry368 : barrier 11726646393 11535851520 3 := block (n:=41) entry367 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry369 : safe 11726646393 11535851520 4 41 41 :=
  scan_sound 11726646393 11535851520 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(26987303157843691,0),(3,0),(33,0),(47558990570587771,0),(3,0),(7,0),(22075234642864411,0),(3,0),(75606608836073131,0),(5,0),(3,0),(35018545555532731,0),(7,0),(3,0),(5,0),(33,0),(3,0),(90004882777180171,0),(33,0),(3,0),(410568377059962571,0),(511491084542521771,0),(3,0),(33,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma entry370 : barrier 11726646393 11535851520 4 := block (n:=41) entry369 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry371 : safe 11726646393 11535851520 5 41 13 :=
  scan_sound 11726646393 11535851520 5 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)
private lemma entry372 : barrier 11726646393 11535851520 5 := block (n:=13) entry371 (by decide)
private lemma entry373 : barrier 11726646393 11535851520 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry374 : barrier 11726646393 11535851520 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry375 : certified 11726646393 11535851520 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry364
  · exact entry366
  · exact entry368
  · exact entry370
  · exact entry372
  · exact entry373
  · exact entry374

private lemma entry376 : certified 316936389 303575040 [37] := branch (tc entry375 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 4791518984659 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry377 : certified 9191155281 8813795328 [37] := branch (tc (fun _=>quick 15501354455 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 4276717190831 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry378 : certified 266543503149 255610183680 [37] := branch (tc (fun _=>quick 416457225091 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 2957267231651899 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry379 : certified 7729761591321 7412705445888 [37] := branch (tc (fun _=>quick 28831854702623 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 46374599409834551 0 (by decide)) (ce (by decide)))))

private lemma entry380 : certified 224163086148309 214968468049920 [37] := branch (tc (fun _=>quick 1831701626123371 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry381 : certified 6500729498300961 6234085583566848 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry382 : certified 10928841 10119168 [29, 37] := branch (tc entry376 (tc entry377 (tc entry378 (tc entry379 (tc entry380 (tc entry381 (ce (by decide))))))))

private lemma entry383 : certified 7289536947 6994874880 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry384 : certified 211396571463 203084534016 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry385 : certified 6130500572427 5889684648960 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry386 : certified 177784516600383 170801087982336 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry387 : certified 5155750981411107 4953231784650240 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry388 : certified 251363343 233162496 [29, 37] := branch (tc entry383 (tc entry384 (tc entry385 (tc entry386 (tc entry387 (ce (by decide)))))))

private lemma entry389 : certified 167659349781 160894771200 [37] := branch (tc (fun _=>quick 1237099337899 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 1534342803249571 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry390 : certified 4862121143649 4671311523840 [37] := branch (tc (fun _=>quick 21706368971111 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 29250801825911999 0 (by decide)) (ce (by decide)))))

private lemma entry391 : certified 141001513165821 135473397350400 [37] := branch (tc (fun _=>quick 1548804255942739 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry392 : certified 4089043881808809 3928733886320640 [37] := branch (tc (fun _=>quick 30422862615838511 0 (by decide)) (ce (by decide)))

private lemma entry393 : certified 5781356889 5363159040 [29, 37] := branch (tc entry389 (tc entry390 (tc entry391 (tc entry392 (ce (by decide))))))

private lemma entry394 : certified 3856165044963 3700592386560 [37] := branch (tc (fun _=>quick 15483768538253 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 51719306691630677 0 (by decide)) (ce (by decide)))))

private lemma entry395 : certified 111828786303927 107440532289792 [37] := branch (tc (fun _=>quick 783494200959793 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry396 : certified 3243034802813883 3115898789483520 [37] := branch (tc (fun _=>quick 32577733929515813 0 (by decide)) (ce (by decide)))

private lemma entry397 : certified 132971208447 123353079552 [29, 37] := branch (tc entry394 (tc entry395 (tc entry396 (ce (by decide)))))

private lemma entry398 : certified 88691796034149 85113637539840 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry399 : certified 2572062084990321 2471132609906688 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry400 : certified 3058337794281 2837121251328 [29, 37] := branch (tc entry398 (tc entry399 (ce (by decide))))

private lemma entry401 : certified 2039911308785427 1957613676065280 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry402 : certified 70341769268463 65253789202176 [29, 37] := branch (tc entry401 (ce (by decide)))

private lemma entry403 : certified 475167 421632 [23, 29, 37] := branch (tc entry382 (tc entry388 (tc entry393 (tc entry397 (tc entry400 (tc entry402 (ce (by decide))))))))

private lemma entry404 : certified 5387918613 5177640960 [37] := branch (tc (fun _=>quick 55951642283 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 85913309265827 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry405 : certified 156249639777 150324175872 [37] := branch (tc (fun _=>quick 1313975326567 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 1060396188058303 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry406 : certified 4531239553533 4359573688320 [37] := branch (tc (fun _=>quick 34422722834003 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 8972855763697547 0 (by decide)) (ce (by decide)))))

private lemma entry407 : certified 131405947052457 126427809549312 [37] := branch (tc (fun _=>quick 1338922214395183 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry408 : certified 3810772464521253 3666406649518080 [37] := branch (tc (fun _=>quick 24240416482748603 0 (by decide)) (ce (by decide)))

private lemma entry409 : certified 185790297 172588032 [29, 37] := branch (tc entry404 (tc entry405 (tc entry406 (tc entry407 (tc entry408 (ce (by decide)))))))

private lemma entry410 : certified 123922128099 119301477120 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry411 : certified 3593741714871 3463719552384 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry412 : certified 104218509731259 100451843735040 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry413 : certified 3022336782206511 2913107445032064 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry414 : certified 4273176831 3976715904 [29, 37] := branch (tc entry410 (tc entry411 (tc entry412 (tc entry413 (ce (by decide))))))

private lemma entry415 : certified 2850208946277 2744149708800 [37] := branch (tc (fun _=>quick 1651221866747 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 26988930745512563 0 (by decide)) (ce (by decide)))))

private lemma entry416 : certified 82656059442033 79671813212160 [37] := branch (tc (fun _=>quick 562037771080183 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry417 : certified 2397025723818957 2310574054809600 [37] := branch (tc (fun _=>quick 13179784300242467 0 (by decide)) (ce (by decide)))

private lemma entry418 : certified 98283067113 91471656960 [29, 37] := branch (tc entry415 (tc entry416 (tc entry417 (ce (by decide)))))

private lemma entry419 : certified 65554805764371 63115659037440 [37] := branch (tc (fun _=>quick 285679053237949 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry420 : certified 1901089367166759 1832457967387008 [37] := branch (tc (fun _=>quick 7637849950284833 0 (by decide)) (ce (by decide)))

private lemma entry421 : certified 2260510543599 2103855301248 [29, 37] := branch (tc entry419 (tc entry420 (ce (by decide))))

private lemma entry422 : certified 1507760532580533 1451660373596160 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry423 : certified 51991742502777 48388679119872 [29, 37] := branch (tc entry422 (ce (by decide)))

private lemma entry424 : certified 8077839 7191168 [23, 29, 37] := branch (tc entry409 (tc entry414 (tc entry418 (tc entry421 (tc entry423 (ce (by decide)))))))

private lemma entry425 : certified 91594616421 88036761600 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 957 0 (by decide)) (ce (by decide))))))

private lemma entry426 : certified 2656243876209 2556000645120 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))))

private lemma entry427 : certified 77031072410061 74126953267200 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry428 : certified 2233901099891769 2149684579307520 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry429 : certified 3158435049 2934558720 [29, 37] := branch (tc entry425 (tc entry426 (tc entry427 (tc entry428 (ce (by decide))))))

private lemma entry430 : certified 2106676177683 2028513715200 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))))

private lemma entry431 : certified 61093609152807 58894514864640 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry432 : certified 1771714665431403 1708008548198400 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry433 : certified 72644006127 67617123840 [29, 37] := branch (tc entry430 (tc entry431 (tc entry432 (ce (by decide)))))

private lemma entry434 : certified 48453552086709 46659483648000 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry435 : certified 1405153010514561 1354680341913600 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry436 : certified 1670812140921 1555316121600 [29, 37] := branch (tc entry434 (tc entry435 (ce (by decide))))

private lemma entry437 : certified 1114431697994307 1073171792102400 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry438 : certified 38428679241183 35772393070080 [29, 37] := branch (tc entry437 (ce (by decide)))

private lemma entry439 : certified 137323263 122273280 [23, 29, 37] := branch (tc entry429 (tc entry433 (tc entry436 (tc entry438 (ce (by decide))))))

private lemma entry440 : certified 1557108479157 1496641812480 [37] := branch (tc (fun _=>quick 16830203382347 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21130161139864643 0 (by decide)) (ce (by decide)))))

private lemma entry441 : certified 45156145895553 43452500622336 [37] := branch (tc (fun _=>quick 314075776642951 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry442 : certified 1309528230971037 1260172406108160 [37] := branch (tc (fun _=>quick 4561645447937267 0 (by decide)) (ce (by decide)))

private lemma entry443 : certified 53693395833 49888060416 [29, 37] := branch (tc entry440 (tc entry441 (tc entry442 (ce (by decide)))))

private lemma entry444 : certified 35813495020611 34485121762560 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry445 : certified 1038591355597719 1001218035172992 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry446 : certified 1234948104159 1149504058752 [29, 37] := branch (tc entry444 (tc entry445 (ce (by decide))))

private lemma entry447 : certified 823710385474053 793220160614400 [37] := branch (tc (fun _=>quick 8539096685050523 0 (by decide)) (ce (by decide)))

private lemma entry448 : certified 28403806395657 26440672020480 [29, 37] := branch (tc entry447 (ce (by decide)))

private lemma entry449 : certified 2334495471 2078669184 [23, 29, 37] := branch (tc entry443 (tc entry446 (tc entry448 (ce (by decide)))))

private lemma entry450 : certified 26470844145669 25442927677440 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry451 : certified 767654480224401 738693000235008 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry452 : certified 912787729161 848097589248 [29, 37] := branch (tc entry450 (tc entry451 (ce (by decide))))

private lemma entry453 : certified 608829415350387 586247458567680 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry454 : certified 20994117770703 19541581952256 [29, 37] := branch (tc entry453 (ce (by decide)))

private lemma entry455 : certified 14003076553058901 13484751669043200 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry456 : certified 482864708726169 449491722301440 [29, 37] := branch (tc entry455 (ce (by decide)))

private lemma entry457 : certified 39686423007 35337399552 [23, 29, 37] := branch (tc entry452 (tc entry454 (tc entry456 (ce (by decide)))))

private lemma entry458 : certified 450004350476373 432529787381760 [37] := branch (tc (fun _=>quick 185296032940523 0 (by decide)) (ce (by decide)))

private lemma entry459 : certified 13050126163814817 12557781493650432 [37] := branch (tc (fun _=>quick 137295321318749095 0 (by decide)) (ce (by decide)))

private lemma entry460 : certified 15517391395737 14417659579392 [29, 37] := branch (tc entry458 (tc entry459 (ce (by decide))))

private lemma entry461 : certified 10350100060956579 9966207184254720 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry462 : certified 356900002101951 332206906141824 [29, 37] := branch (tc entry461 (ce (by decide)))

private lemma entry463 : certified 674669191119 600735815808 [23, 29, 37] := branch (tc entry460 (tc entry462 (ce (by decide))))

private lemma entry464 : certified 7650073958098341 7353006402355200 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry465 : certified 263795653727529 245100213411840 [29, 37] := branch (tc entry464 (ce (by decide)))

private lemma entry466 : certified 11469376249023 10212508892160 [23, 29, 37] := branch (tc entry465 (ce (by decide)))

private lemma entry467 : certified 27951 23424 [17, 23, 29, 37] := branch (tc entry403 (tc entry424 (tc entry439 (tc entry449 (tc entry457 (tc entry463 (tc entry466 (ce (by decide)))))))))

private lemma entry468 : certified 3486300279 3339532800 [37] := branch (tc (fun _=>quick 21775602161 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 1036523297369 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry469 : certified 101102708091 96957768960 [37] := branch (tc (fun _=>quick 858872624869 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 507615554852461 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry470 : certified 2931978534639 2811886617600 [37] := branch (tc (fun _=>quick 22866623657321 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 1486288088241809 0 (by decide)) (ce (by decide)))))

private lemma entry471 : certified 85027377504531 81544823228160 [37] := branch (tc (fun _=>quick 122775889868989 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry472 : certified 2465793947631399 2364799984934400 [37] := branch (tc (fun _=>quick 26332993565090081 0 (by decide)) (ce (by decide)))

private lemma entry473 : certified 120217251 111317760 [29, 37] := branch (tc entry468 (tc entry469 (tc entry470 (tc entry471 (tc entry472 (ce (by decide)))))))

private lemma entry474 : certified 80184906417 76948401600 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry475 : certified 2325362286093 2234068593120 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry476 : certified 67435506296697 64790554147200 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry477 : certified 1955629682604213 1878928635215520 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry478 : certified 2764996773 2564946720 [29, 37] := branch (tc entry474 (tc entry475 (tc entry476 (tc entry477 (ce (by decide))))))

private lemma entry479 : certified 1844252847591 1769952384000 [37] := branch (tc (fun _=>quick 18063420464609 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 6667990537429961 0 (by decide)) (ce (by decide)))))

private lemma entry480 : certified 53483332580139 51387617548800 [37] := branch (tc (fun _=>quick 106329044310421 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry481 : certified 1551016644824031 1490299907328000 [37] := branch (tc (fun _=>quick 403144093695449 0 (by decide)) (ce (by decide)))

private lemma entry482 : certified 63594925779 58998412800 [29, 37] := branch (tc entry479 (tc entry480 (tc entry481 (ce (by decide)))))

private lemma entry483 : certified 42417815494593 40709043979200 [37] := branch (tc (fun _=>quick 101358691546183 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry484 : certified 1230116649343197 1181919243529440 [37] := branch (tc (fun _=>quick 1469239073233907 0 (by decide)) (ce (by decide)))

private lemma entry485 : certified 1462683292917 1356968132640 [29, 37] := branch (tc entry483 (tc entry484 (ce (by decide))))

private lemma entry486 : certified 975609756375639 936308150668800 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry487 : certified 33641715737091 31210271688960 [29, 37] := branch (tc entry486 (ce (by decide)))

private lemma entry488 : certified 5226837 4638240 [23, 29, 37] := branch (tc entry473 (tc entry478 (tc entry482 (tc entry485 (tc entry487 (ce (by decide)))))))

private lemma entry489 : certified 59267104743 56957587200 [37] := branch (tc (fun _=>quick 64593803233 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 733930580429257 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry490 : certified 1718746037547 1653668615040 [37] := branch (tc (fun _=>quick 19198941959317 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 12181541011992733 0 (by decide)) (ce (by decide)))))

private lemma entry491 : certified 49843635088863 47958288422400 [37] := branch (tc (fun _=>quick 161389840356313 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry492 : certified 1445465417577027 1390792262835840 [37] := branch (tc (fun _=>quick 3494107177615597 0 (by decide)) (ce (by decide)))

private lemma entry493 : certified 2043693267 1898586240 [29, 37] := branch (tc entry489 (tc entry490 (tc entry491 (tc entry492 (ce (by decide))))))

private lemma entry494 : certified 1363143409089 1312397738400 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry495 : certified 39531158863581 38103281004880 [37] := branch (tc (fun _=>quick 7 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry496 : certified 1146403607043849 1105038895732800 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry497 : certified 47004945141 43746591280 [29, 37] := branch (tc entry494 (tc entry495 (tc entry496 (ce (by decide)))))

private lemma entry498 : certified 31352298409047 30187521216000 [37] := branch (tc (fun _=>quick 126860280992977 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry499 : certified 909216653862363 876444365971200 [37] := branch (tc (fun _=>quick 7844825548748613 0 (by decide)) (ce (by decide)))

private lemma entry500 : certified 1081113738243 1006250707200 [29, 37] := branch (tc entry498 (tc entry499 (ce (by decide))))

private lemma entry501 : certified 721102863408081 694315361200800 [37] := branch (tc (fun _=>quick 6139812998416599 0 (by decide)) (ce (by decide)))

private lemma entry502 : certified 24865615979589 23143845373360 [29, 37] := branch (tc entry501 (ce (by decide)))

private lemma entry503 : certified 88856229 79107760 [23, 29, 37] := branch (tc entry493 (tc entry497 (tc entry500 (tc entry502 (ce (by decide))))))

private lemma entry504 : certified 1007540780631 968464512000 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))))

private lemma entry505 : certified 29218682638299 28117752998400 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry506 : certified 847341796510671 815447119104000 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry507 : certified 34742785539 32282150400 [29, 37] := branch (tc entry504 (tc entry505 (tc entry506 (ce (by decide)))))

private lemma entry508 : certified 23173437954513 22315036464000 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry509 : certified 672029700680877 647879892004800 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry510 : certified 799084067397 743834548800 [29, 37] := branch (tc entry508 (tc entry509 (ce (by decide))))

private lemma entry511 : certified 532989072953799 513286191360000 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry512 : certified 15456683115660171 14902409089152000 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry513 : certified 18378933550131 17109539712000 [29, 37] := branch (tc entry511 (tc entry512 (ce (by decide))))

private lemma entry514 : certified 12258748677937377 11805622753968000 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry515 : certified 422715471653013 393520758465600 [29, 37] := branch (tc entry514 (ce (by decide)))

private lemma entry516 : certified 1510555893 1345089600 [23, 29, 37] := branch (tc entry507 (tc entry510 (tc entry513 (tc entry515 (ce (by decide))))))

private lemma entry517 : certified 17128193270727 16464082233600 [37] := branch (tc (fun _=>quick 69831742178497 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry518 : certified 496717604851083 478007187515520 [37] := branch (tc (fun _=>quick 3028947871069173 0 (by decide)) (ce (by decide)))

private lemma entry519 : certified 14404810540681407 13862757240691200 [37] := branch (tc (fun _=>quick 147451346371519417 0 (by decide)) (ce (by decide)))

private lemma entry520 : certified 590627354163 548802741120 [29, 37] := branch (tc entry517 (tc entry518 (tc entry519 (ce (by decide)))))

private lemma entry521 : certified 393948445226721 379359894799200 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry522 : certified 11424504911574909 11014082279003440 [37] := branch (tc (fun _=>quick 7 0 (by decide)) (ce (by decide)))

private lemma entry523 : certified 13584429145749 12645329826640 [29, 37] := branch (tc entry521 (tc entry522 (ce (by decide))))

private lemma entry524 : certified 9060814240214583 8725963583808000 [37] := branch (tc (fun _=>quick 57735570534850993 0 (by decide)) (ce (by decide)))

private lemma entry525 : certified 312441870352227 290865452793600 [29, 37] := branch (tc entry524 (ce (by decide)))

private lemma entry526 : certified 25679450181 22866780880 [23, 29, 37] := branch (tc entry520 (tc entry523 (tc entry525 (ce (by decide)))))

private lemma entry527 : certified 291179285602359 279889583500800 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry528 : certified 8444199282468411 8126127574306560 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry529 : certified 10040665020771 9329652783360 [29, 37] := branch (tc entry527 (tc entry528 (ce (by decide))))

private lemma entry530 : certified 6697123568854257 6449122486497600 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry531 : certified 230935295477733 214970749549920 [29, 37] := branch (tc entry530 (ce (by decide)))

private lemma entry532 : certified 436550653077 388735532640 [23, 29, 37] := branch (tc entry529 (tc entry531 (ce (by decide))))

private lemma entry533 : certified 4950047855240103 4758123105043200 [37] := branch (tc (fun _=>quick 12945431888967073 0 (by decide)) (ce (by decide)))

private lemma entry534 : certified 170691305353107 158604103501440 [29, 37] := branch (tc entry533 (ce (by decide)))

private lemma entry535 : certified 7421361102309 6608504312560 [23, 29, 37] := branch (tc entry534 (ce (by decide)))

private lemma entry536 : certified 307461 257680 [17, 23, 29, 37] := branch (tc entry488 (tc entry503 (tc entry516 (tc entry526 (tc entry532 (tc entry535 (ce (by decide))))))))

private lemma entry537 : certified 38349303069 36735068160 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 8547 0 (by decide)) (ce (by decide))))))

private lemma entry538 : certified 1112129789001 1066541478912 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))))

private lemma entry539 : certified 32251763881029 30930927390720 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry540 : certified 935301152549841 896998118833152 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry541 : certified 1322389761 1224502272 [29, 37] := branch (tc entry537 (tc entry538 (tc entry539 (tc entry540 (ce (by decide))))))

private lemma entry542 : certified 882033970587 846437195520 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))))

private lemma entry543 : certified 25578985147023 24574893243264 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry544 : certified 741790569263667 712700118627840 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry545 : certified 30414964503 28214573184 [29, 37] := branch (tc entry542 (tc entry543 (tc entry544 (ce (by decide)))))

private lemma entry546 : certified 20286781323501 19469586124800 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry547 : certified 588316658381529 565266983823360 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry548 : certified 699544183569 648986204160 [29, 37] := branch (tc entry546 (tc entry547 (ce (by decide))))

private lemma entry549 : certified 466595970440523 447802011498240 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry550 : certified 13531283142775167 13001185067165568 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry551 : certified 16089516222087 14926733716608 [29, 37] := branch (tc entry549 (tc entry550 (ce (by decide))))

private lemma entry552 : certified 10731707320132029 10299447795087360 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry553 : certified 370058873108001 343314926502912 [29, 37] := branch (tc entry552 (ce (by decide)))

private lemma entry554 : certified 57495207 51020928 [23, 29, 37] := branch (tc entry541 (tc entry545 (tc entry548 (tc entry551 (tc entry553 (ce (by decide)))))))

private lemma entry555 : certified 651938152173 626536995840 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))))

private lemma entry556 : certified 18906206413017 18190457445888 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry557 : certified 548279985977493 527544150497280 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry558 : certified 15900119593347297 15298801248987648 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry559 : certified 22480625937 20884566528 [29, 37] := branch (tc entry555 (tc entry556 (tc entry557 (tc entry558 (ce (by decide))))))

private lemma entry560 : certified 14994577499979 14436456612480 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry561 : certified 434842747499391 419138456982336 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry562 : certified 12610439677482339 12155496467708160 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry563 : certified 517054396551 481215220416 [29, 37] := branch (tc entry560 (tc entry561 (tc entry562 (ce (by decide)))))

private lemma entry564 : certified 344875282499517 332064607795200 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry565 : certified 10001383192485993 9640942446320640 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry566 : certified 11892251120673 11068820259840 [29, 37] := branch (tc entry564 (tc entry565 (ce (by decide))))

private lemma entry567 : certified 7932131497488891 7637512084997760 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry568 : certified 273521775775479 254583736166592 [29, 37] := branch (tc entry567 (ce (by decide)))

private lemma entry569 : certified 977418519 870190272 [23, 29, 37] := branch (tc entry559 (tc entry563 (tc entry566 (tc entry568 (ce (by decide))))))

private lemma entry570 : certified 11082948586941 10653169766400 [37] := branch (tc (fun _=>quick 22533 0 (by decide)) (tc (fun _=>quick 22533 0 (by decide)) (tc (fun _=>quick 22533 0 (by decide)) (ce (by decide)))))

private lemma entry571 : certified 321405509021289 309297028884480 [37] := branch (tc (fun _=>quick 22533 0 (by decide)) (tc (fun _=>quick 22533 0 (by decide)) (ce (by decide))))

private lemma entry572 : certified 9320759761617381 8969968943308800 [37] := branch (tc (fun _=>quick 22533 0 (by decide)) (ce (by decide)))

private lemma entry573 : certified 382170640929 355105658880 [29, 37] := branch (tc entry570 (tc entry571 (tc entry572 (ce (by decide)))))

private lemma entry574 : certified 254907817499643 245466786700800 [37] := branch (tc (fun _=>quick 22533 0 (by decide)) (tc (fun _=>quick 22533 0 (by decide)) (ce (by decide))))

private lemma entry575 : certified 7392326707489647 7126719040546560 [37] := branch (tc (fun _=>quick 22533 0 (by decide)) (ce (by decide)))

private lemma entry576 : certified 8789924741367 8182226223360 [29, 37] := branch (tc entry574 (tc entry575 (ce (by decide))))

private lemma entry577 : certified 5862879802491789 5646179976192000 [37] := branch (tc (fun _=>quick 22533 0 (by decide)) (ce (by decide)))

private lemma entry578 : certified 202168269051441 188205999206400 [29, 37] := branch (tc entry577 (ce (by decide)))

private lemma entry579 : certified 16616114823 14796069120 [23, 29, 37] := branch (tc entry573 (tc entry576 (tc entry578 (ce (by decide)))))

private lemma entry580 : certified 188410125977997 181105926865920 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry581 : certified 5463893653361913 5258108743340544 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry582 : certified 6496900895793 6036864228864 [29, 37] := branch (tc entry580 (tc entry581 (ce (by decide))))

private lemma entry583 : certified 4333432897493931 4172982398202240 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry584 : certified 149428720603239 139099413273408 [29, 37] := branch (tc entry583 (ce (by decide)))

private lemma entry585 : certified 282473951991 251536009536 [23, 29, 37] := branch (tc entry582 (tc entry584 (ce (by decide))))

private lemma entry586 : certified 3202972141625949 3078802797557760 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry587 : certified 110447315228481 102626759918592 [29, 37] := branch (tc entry586 (ce (by decide)))

private lemma entry588 : certified 4802057183847 4276114996608 [23, 29, 37] := branch (tc entry587 (ce (by decide)))

private lemma entry589 : certified 3382071 2834496 [17, 23, 29, 37] := branch (tc entry554 (tc entry569 (tc entry579 (tc entry585 (tc entry588 (ce (by decide)))))))

private lemma entry590 : certified 421842333759 404085957120 [37] := branch (tc (fun _=>quick 7725419321 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 2672930517592289 0 (by decide)) (ce (by decide)))))

private lemma entry591 : certified 12233427679011 11731962288384 [37] := branch (tc (fun _=>quick 3212517519565 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry592 : certified 354769402691319 340240375895040 [37] := branch (tc (fun _=>quick 829683454568561 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry593 : certified 10288312678048251 9866984370488064 [37] := branch (tc (fun _=>quick 106120251329782117 0 (by decide)) (ce (by decide)))

private lemma entry594 : certified 14546287371 13469531904 [29, 37] := branch (tc entry590 (tc entry591 (tc entry592 (tc entry593 (ce (by decide))))))

private lemma entry595 : certified 9702373676457 9310813928640 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry596 : certified 281368836617253 270323964394848 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry597 : certified 8159696261900337 7839705327914880 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry598 : certified 334564609533 310360464288 [29, 37] := branch (tc entry595 (tc entry596 (tc entry597 (ce (by decide)))))

private lemma entry599 : certified 223154594558511 214165557273600 [37] := branch (tc (fun _=>quick 1079667786012329 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry600 : certified 6471483242196819 6217940012843520 [37] := branch (tc (fun _=>quick 29107455455282941 0 (by decide)) (ce (by decide)))

private lemma entry601 : certified 7694986019259 7138851909120 [29, 37] := branch (tc entry599 (tc entry600 (ce (by decide))))

private lemma entry602 : certified 5132555674845753 4925824654207680 [37] := branch (tc (fun _=>quick 27433476912219583 0 (by decide)) (ce (by decide)))

private lemma entry603 : certified 176984678442957 164194155140256 [29, 37] := branch (tc entry602 (ce (by decide)))

private lemma entry604 : certified 632447277 561230496 [23, 29, 37] := branch (tc entry594 (tc entry598 (tc entry601 (tc entry603 (ce (by decide))))))

private lemma entry605 : certified 7171319673903 6891910490880 [37] := branch (tc (fun _=>quick 78349112039593 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 96586965864459217 0 (by decide)) (ce (by decide)))))

private lemma entry606 : certified 207968270543187 200095134585216 [37] := branch (tc (fun _=>quick 1052078243985149 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry607 : certified 6031079845752423 5802988633320960 [37] := branch (tc (fun _=>quick 35751806445006433 0 (by decide)) (ce (by decide)))

private lemma entry608 : certified 247286885307 229730349696 [29, 37] := branch (tc entry605 (tc entry606 (tc entry607 (ce (by decide)))))

private lemma entry609 : certified 164940352499769 158801104227360 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry610 : certified 4783270222493301 4610525392734352 [37] := branch (tc (fun _=>quick 7 0 (by decide)) (ce (by decide)))

private lemma entry611 : certified 5687598362061 5293370140912 [29, 37] := branch (tc entry609 (tc entry610 (ce (by decide))))

private lemma entry612 : certified 3793628107494687 3652712560166400 [37] := branch (tc (fun _=>quick 41499645990112537 0 (by decide)) (ce (by decide)))

private lemma entry613 : certified 130814762327403 121757085338880 [29, 37] := branch (tc entry612 (ce (by decide)))

private lemma entry614 : certified 10751603709 9572097904 [23, 29, 37] := branch (tc entry608 (tc entry611 (tc entry613 (ce (by decide)))))

private lemma entry615 : certified 121912434456351 117184927564800 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry616 : certified 3535460599234179 3402269063631360 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry617 : certified 4203877050219 3906164252160 [29, 37] := branch (tc entry615 (tc entry616 (ce (by decide))))

private lemma entry618 : certified 2803985992496073 2700136039305600 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry619 : certified 96689172155037 90004534643520 [29, 37] := branch (tc entry618 (ce (by decide)))

private lemma entry620 : certified 182777263053 162756843840 [23, 29, 37] := branch (tc entry617 (tc entry619 (ce (by decide))))

private lemma entry621 : certified 2072511385757967 1992166217821440 [37] := branch (tc (fun _=>quick 24454361271326857 0 (by decide)) (ce (by decide)))

private lemma entry622 : certified 71465909853723 66405540594048 [29, 37] := branch (tc entry621 (ce (by decide)))

private lemma entry623 : certified 3107213471901 2766897524752 [23, 29, 37] := branch (tc entry622 (ce (by decide)))

private lemma entry624 : certified 37202781 31179472 [17, 23, 29, 37] := branch (tc entry604 (tc entry614 (tc entry620 (tc entry623 (ce (by decide))))))

private lemma entry625 : certified 4640265671349 4444945735680 [37] := branch (tc (fun _=>quick 6941034674251 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 58681263059231299 0 (by decide)) (ce (by decide)))))

private lemma entry626 : certified 134567704469121 129051591192576 [37] := branch (tc (fun _=>quick 653932480617863 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry627 : certified 3902463429604509 3742644309442560 [37] := branch (tc (fun _=>quick 34230678067153651 0 (by decide)) (ce (by decide)))

private lemma entry628 : certified 160009161081 148164857856 [29, 37] := branch (tc entry625 (tc entry626 (tc entry627 (ce (by decide)))))

private lemma entry629 : certified 106726110441027 102418957992960 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry630 : certified 3095057202789783 2973563747062272 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry631 : certified 3680210704863 3413965266432 [29, 37] := branch (tc entry629 (tc entry630 (ce (by decide))))

private lemma entry632 : certified 2454700540143621 2355821239910400 [37] := branch (tc (fun _=>quick 22126846561040539 0 (by decide)) (ce (by decide)))

private lemma entry633 : certified 84644846211849 78527374663680 [29, 37] := branch (tc entry632 (ce (by decide)))

private lemma entry634 : certified 6956920047 6173535744 [23, 29, 37] := branch (tc entry628 (tc entry631 (tc entry633 (ce (by decide)))))

private lemma entry635 : certified 78884516412933 75811018936320 [37] := branch (tc (fun _=>quick 450277477314203 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry636 : certified 2287650975975057 2201046583117824 [37] := branch (tc (fun _=>quick 4199888405703703 0 (by decide)) (ce (by decide)))

private lemma entry637 : certified 2720155738377 2527033964544 [29, 37] := branch (tc entry635 (tc entry636 (ce (by decide))))

private lemma entry638 : certified 1814343877497459 1746812227991040 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry639 : certified 62563581982671 58227074266368 [29, 37] := branch (tc entry638 (ce (by decide)))

private lemma entry640 : certified 118267640799 105293081856 [23, 29, 37] := branch (tc entry637 (tc entry639 (ce (by decide))))

private lemma entry641 : certified 1341036779019861 1289034263347200 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry642 : certified 46242647552409 42967808778240 [29, 37] := branch (tc entry641 (ce (by decide)))

private lemma entry643 : certified 2010549893583 1790325365760 [23, 29, 37] := branch (tc entry642 (ce (by decide)))

private lemma entry644 : certified 409230591 342974208 [17, 23, 29, 37] := branch (tc entry634 (tc entry640 (tc entry643 (ce (by decide)))))

private lemma entry645 : certified 51042922384839 48894403299840 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry646 : certified 1480244749160331 1419567509138688 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry647 : certified 1760100771891 1629813443328 [29, 37] := branch (tc entry645 (tc entry646 (ce (by decide))))

private lemma entry648 : certified 1173987214851297 1126608542700480 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry649 : certified 40482317753493 37553618090016 [29, 37] := branch (tc entry648 (ce (by decide)))

private lemma entry650 : certified 76526120517 67908893472 [23, 29, 37] := branch (tc entry647 (tc entry649 (ce (by decide))))

private lemma entry651 : certified 867729680542263 833921211836160 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry652 : certified 29921713122147 27797373727872 [29, 37] := branch (tc entry651 (ce (by decide)))

private lemma entry653 : certified 1300944048789 1158223905328 [23, 29, 37] := branch (tc entry652 (ce (by decide)))

private lemma entry654 : certified 14751404569218471 14179376956953600 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry655 : certified 508669123076499 472645898565120 [29, 37] := branch (tc entry654 (ce (by decide)))

private lemma entry656 : certified 22116048829413 19693579106880 [23, 29, 37] := branch (tc entry655 (ce (by decide)))

private lemma entry657 : certified 4501536501 3772716304 [17, 23, 29, 37] := branch (tc entry650 (tc entry653 (tc entry656 (ce (by decide)))))

private lemma entry658 : certified 561472146233229 537838436505600 [37] := branch (tc (fun _=>quick 5890229373949411 0 (by decide)) (ce (by decide)))

private lemma entry659 : certified 19361108490801 17927947883520 [29, 37] := branch (tc entry658 (ce (by decide)))

private lemma entry660 : certified 12913859363364267 12392693974483200 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry661 : certified 445305495288423 413089799149440 [29, 37] := branch (tc entry660 (ce (by decide)))

private lemma entry662 : certified 841787325687 746997828480 [23, 29, 37] := branch (tc entry659 (tc entry661 (ce (by decide))))

private lemma entry663 : certified 9545026485964893 9173133333734400 [37] := branch (tc (fun _=>quick 81942082176828083 0 (by decide)) (ce (by decide)))

private lemma entry664 : certified 329138844343617 305771111124480 [29, 37] := branch (tc entry663 (ce (by decide)))

private lemma entry665 : certified 14310384536679 12740462963520 [23, 29, 37] := branch (tc entry664 (ce (by decide)))

private lemma entry666 : certified 49516901511 41499879360 [17, 23, 29, 37] := branch (tc entry662 (tc entry665 (ce (by decide))))

private lemma entry667 : certified 6176193608565519 5916222801768960 [37] := branch (tc (fun _=>quick 30880277144239241 0 (by decide)) (ce (by decide)))

private lemma entry668 : certified 212972193398811 197207426725632 [29, 37] := branch (tc entry667 (ce (by decide)))

private lemma entry669 : certified 9259660582557 8216976113568 [23, 29, 37] := branch (tc entry668 (ce (by decide)))

private lemma entry670 : certified 544685916621 456498672976 [17, 23, 29, 37] := branch (tc entry669 (ce (by decide)))

private lemma entry671 : certified 21 16 [11, 17, 23, 29, 37] := branch (tc entry238 (tc entry362 (tc entry467 (tc entry536 (tc entry589 (tc entry624 (tc entry644 (tc entry657 (tc entry666 (tc entry670 (ce (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry672 : safe 678401031 673712640 1 41 48 :=
  scan_sound 678401031 673712640 1 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry673 : safe 678401031 673712640 1 137 48 :=
  scan_sound 678401031 673712640 1 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(32903353937,1),(7886703523,0),(3,0),(5,0),(1843724329,0),(3,0),(7,0),(33830250391,1),(3,0),(21,0),(13,0),(3,0),(87,0),(5,0),(3,0),(23173416647,0),(21,0),(3,0),(5,0),(11,0),(3,0),(39128205083,1),(673675621,0),(3,0),(33,0),(34341252787,0),(3,0),(7,0),(5,0),(3,0),(11,0),(44112711463,1),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(8479250519,0),(69,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry674 : safe 678401031 673712640 1 233 28 :=
  scan_sound 678401031 673712640 1 233 [(5155461341,0),(5,0),(3,0),(42951265067,0),(33,0),(3,0),(5,0),(13,0),(3,0),(21,0),(11,0),(3,0),(40472538149,0),(7,0),(3,0),(33,0),(5,0),(3,0),(39238099577,0),(51,0),(3,0),(5,0),(46249414609,0),(3,0),(12268257773,0),(54829391551,0),(3,0),(7,0)] (by decide)
private lemma entry675 : barrier 678401031 673712640 1 := block (n:=124) (join entry672 (join entry673 entry674)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry676 : safe 678401031 673712640 2 41 48 :=
  scan_sound 678401031 673712640 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry677 : safe 678401031 673712640 2 137 48 :=
  scan_sound 678401031 673712640 2 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(2560357219837,0),(3,0),(7,0),(21,0),(3,0),(2705759668597,0),(13,0),(3,0),(2805856818397,0),(5,0),(3,0),(21,0),(1643893019533,0),(3,0),(5,0),(11,0),(3,0),(21,0),(21,0),(3,0),(7218597397357,0),(2123387546293,0),(3,0),(7,0),(5,0),(3,0),(11,0),(111,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2352406119397,0),(3,0),(6238054478077,0),(5325217155373,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry678 : safe 678401031 673712640 2 233 28 :=
  scan_sound 678401031 673712640 2 233 [(21,0),(5,0),(3,0),(11671002435973,0),(1794312267973,0),(3,0),(5,0),(13,0),(3,0),(5357658490093,0),(11,0),(3,0),(9124440003877,0),(7,0),(3,0),(147,0),(5,0),(3,0),(111,0),(6048276778693,0),(3,0),(5,0),(21,0),(3,0),(11844836527093,0),(2945482892077,0),(3,0),(7,0)] (by decide)
private lemma entry679 : barrier 678401031 673712640 2 := block (n:=124) (join entry676 (join entry677 entry678)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry680 : safe 678401031 673712640 3 41 48 :=
  scan_sound 678401031 673712640 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry681 : safe 678401031 673712640 3 137 48 :=
  scan_sound 678401031 673712640 3 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(51,0),(192032211618163,0),(3,0),(5,0),(1479,0),(3,0),(7,0),(883061519350879,0),(3,0),(21,0),(13,0),(3,0),(87,0),(5,0),(3,0),(111,0),(21,0),(3,0),(5,0),(11,0),(3,0),(54723,0),(1187862395470309,0),(3,0),(33,0),(15814878695587,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1737195367324303,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(1160190547070111,0),(69,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry682 : safe 678401031 673712640 3 233 28 :=
  scan_sound 678401031 673712640 3 233 [(2422630133211149,0),(5,0),(3,0),(1089507208756427,0),(33,0),(3,0),(5,0),(13,0),(3,0),(357,0),(11,0),(3,0),(3134731373039141,0),(7,0),(3,0),(33,0),(5,0),(3,0),(3874208765509457,0),(51,0),(3,0),(5,0),(2720209195782361,0),(3,0),(1728616142824253,0),(541853851309399,0),(3,0),(7,0)] (by decide)
private lemma entry683 : barrier 678401031 673712640 3 := block (n:=124) (join entry680 (join entry681 entry682)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry684 : safe 678401031 673712640 4 41 48 :=
  scan_sound 678401031 673712640 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry685 : safe 678401031 673712640 4 137 48 :=
  scan_sound 678401031 673712640 4 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(23519398889571253,0),(105747861494734213,0),(3,0),(5,0),(33,0),(3,0),(7,0),(33,0),(3,0),(43376029757444293,0),(13,0),(3,0),(50736378860788693,0),(5,0),(3,0),(33,0),(33,0),(3,0),(5,0),(11,0),(3,0),(33,0),(55257895064633893,0),(3,0),(228537796830392053,0),(264062630343493,0),(3,0),(7,0),(5,0),(3,0),(11,0),(295383603653390293,0),(3,0),(5,0),(7,0),(3,0),(13,0),(33,0),(3,0),(40217254349980693,0),(33,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry686 : safe 678401031 673712640 4 233 20 :=
  scan_sound 678401031 673712640 4 233 [(358799365485615493,0),(5,0),(3,0),(531093013232104933,0),(730438471023928933,0),(3,0),(5,0),(13,0),(3,0),(33,0),(11,0),(3,0),(33,0),(7,0),(3,0),(648192715120559173,0),(5,0),(3,0),(33,0),(611952897379830373,0)] (by decide)
private lemma entry687 : barrier 678401031 673712640 4 := block (n:=116) (join entry684 (join entry685 entry686)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry688 : safe 678401031 673712640 5 41 33 :=
  scan_sound 678401031 673712640 5 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma entry689 : barrier 678401031 673712640 5 := block (n:=33) entry688 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry690 : safe 678401031 673712640 6 41 7 :=
  scan_sound 678401031 673712640 6 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)
private lemma entry691 : barrier 678401031 673712640 6 := block (n:=7) entry690 (by decide)
private lemma entry692 : barrier 678401031 673712640 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry693 : certified 678401031 673712640 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry675
  · exact entry679
  · exact entry683
  · exact entry687
  · exact entry689
  · exact entry691
  · exact entry692

private lemma entry694 : certified 18335163 17729280 [37] := branch (tc entry693 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 115384316077 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 14626137077080849 0 (by decide)) (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry695 : safe 19673629899 19560123648 1 41 48 :=
  scan_sound 19673629899 19560123648 1 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry696 : safe 19673629899 19560123648 1 137 48 :=
  scan_sound 19673629899 19560123648 1 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(87,0),(5,0),(3,0),(1057877446963,0),(21,0),(3,0),(5,0),(11,0),(3,0),(281514585751,0),(57861847529,0),(3,0),(33,0),(178982367503,0),(3,0),(7,0),(5,0),(3,0),(11,0),(380040250643,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(1463555974147,0),(69,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry697 : safe 19673629899 19560123648 1 233 48 :=
  scan_sound 19673629899 19560123648 1 233 [(1397996760001,0),(5,0),(3,0),(705549506023,0),(33,0),(3,0),(5,0),(13,0),(3,0),(21,0),(11,0),(3,0),(1512212461993,0),(7,0),(3,0),(33,0),(5,0),(3,0),(289469733133,0),(51,0),(3,0),(5,0),(216944858693,0),(3,0),(835928935441,0),(1289695735691,0),(3,0),(7,0),(17,0),(3,0),(147,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(231,0),(3,0),(282076078879,0),(1701434352881,0),(3,0),(523305724381,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry698 : safe 19673629899 19560123648 1 329 9 :=
  scan_sound 19673629899 19560123648 1 329 [(7,0),(2072915538779,0),(3,0),(5,0),(693925294553,0),(3,0),(11,0),(7,0),(3,0)] (by decide)
private lemma entry699 : barrier 19673629899 19560123648 1 := block (n:=153) (join (join entry695 entry696) (join entry697 entry698)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry700 : safe 19673629899 19560123648 2 41 48 :=
  scan_sound 19673629899 19560123648 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry701 : safe 19673629899 19560123648 2 137 48 :=
  scan_sound 19673629899 19560123648 2 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(21,0),(92072978617649,0),(3,0),(5,0),(11,0),(3,0),(21,0),(21,0),(3,0),(247568295811217,0),(110608287450233,0),(3,0),(7,0),(5,0),(3,0),(11,0),(111,0),(3,0),(5,0),(7,0),(3,0),(13,0),(304462556894825,0),(3,0),(34656933560417,0),(299985293769041,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry702 : safe 19673629899 19560123648 2 233 48 :=
  scan_sound 19673629899 19560123648 2 233 [(21,0),(5,0),(3,0),(303223934320265,0),(337228438281929,0),(3,0),(5,0),(13,0),(3,0),(307873384074257,0),(11,0),(3,0),(370064167829417,0),(7,0),(3,0),(147,0),(5,0),(3,0),(111,0),(258352599653321,0),(3,0),(5,0),(21,0),(3,0),(180758355903161,0),(10039131050321,0),(3,0),(7,0),(17,0),(3,0),(219258735100625,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(129067843941761,0),(3,0),(228667914043481,0),(526955708570489,0),(3,0),(21,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry703 : safe 19673629899 19560123648 2 329 9 :=
  scan_sound 19673629899 19560123648 2 329 [(7,0),(21,0),(3,0),(5,0),(640069281528329,0),(3,0),(11,0),(7,0),(3,0)] (by decide)
private lemma entry704 : barrier 19673629899 19560123648 2 := block (n:=153) (join (join entry700 entry701) (join entry702 entry703)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry705 : safe 19673629899 19560123648 3 41 48 :=
  scan_sound 19673629899 19560123648 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry706 : safe 19673629899 19560123648 3 137 48 :=
  scan_sound 19673629899 19560123648 3 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(111,0),(21,0),(3,0),(5,0),(11,0),(3,0),(54723,0),(3842560386377321,0),(3,0),(33,0),(20686519525562303,0),(3,0),(7,0),(5,0),(3,0),(11,0),(18710378818712987,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(65901110978118379,0),(69,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry707 : safe 19673629899 19560123648 3 233 48 :=
  scan_sound 19673629899 19560123648 3 233 [(27888002658801841,0),(5,0),(3,0),(2224511438908423,0),(33,0),(3,0),(5,0),(13,0),(3,0),(357,0),(11,0),(3,0),(23874400137327529,0),(7,0),(3,0),(33,0),(5,0),(3,0),(74374937649879493,0),(51,0),(3,0),(5,0),(118579590136013549,0),(3,0),(2669107381525921,0),(87001303179600131,0),(3,0),(7,0),(17,0),(3,0),(2499,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(6699,0),(3,0),(7877591252414959,0),(197857009821052481,0),(3,0),(94265164177529269,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry708 : safe 19673629899 19560123648 3 329 9 :=
  scan_sound 19673629899 19560123648 3 329 [(7,0),(87,0),(3,0),(5,0),(136783063468796729,0),(3,0),(11,0),(7,0),(3,0)] (by decide)
private lemma entry709 : barrier 19673629899 19560123648 3 := block (n:=153) (join (join entry705 entry706) (join entry707 entry708)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry710 : safe 19673629899 19560123648 4 41 48 :=
  scan_sound 19673629899 19560123648 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry711 : safe 19673629899 19560123648 4 137 1 :=
  scan_sound 19673629899 19560123648 4 137 [(0,0)] (by decide)
private lemma entry712 : barrier 19673629899 19560123648 4 := block (n:=49) (join entry710 entry711) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry713 : safe 19673629899 19560123648 5 41 10 :=
  scan_sound 19673629899 19560123648 5 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)
private lemma entry714 : barrier 19673629899 19560123648 5 := block (n:=10) entry713 (by decide)
private lemma entry715 : barrier 19673629899 19560123648 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry716 : barrier 19673629899 19560123648 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry717 : certified 19673629899 19560123648 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry699
  · exact entry704
  · exact entry709
  · exact entry712
  · exact entry714
  · exact entry715
  · exact entry716

private lemma entry718 : certified 531719727 514740096 [37] := branch (tc entry717 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 3832073359313 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry719 : certified 15419872083 14928053760 [37] := branch (tc (fun _=>quick 100115612413 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 173630581769797 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry720 : certified 447176290407 432914150016 [37] := branch (tc (fun _=>quick 1008945920609 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 792728420669513 0 (by decide)) (ce (by decide)))))

private lemma entry721 : certified 12968112421803 12554510941440 [37] := branch (tc (fun _=>quick 157622509084693 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry722 : certified 376075260232287 364080817892736 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry723 : certified 10906182546736323 10558343719480320 [37] := branch (tc (fun _=>quick 20662368732970093 0 (by decide)) (ce (by decide)))

private lemma entry724 : certified 632247 590976 [29, 37] := branch (tc entry694 (tc entry718 (tc entry719 (tc entry720 (tc entry721 (tc entry722 (tc entry723 (ce (by decide)))))))))

private lemma entry725 : certified 421708749 408512160 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))))))

private lemma entry726 : certified 12229553721 11860469712 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry727 : certified 354657057909 343967238720 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry728 : certified 10285054679361 9975063539952 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry729 : certified 298266585701469 289276856275680 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry730 : certified 8649730985342601 8389028845611792 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry731 : certified 14541681 13617072 [29, 37] := branch (tc entry725 (tc entry726 (tc entry727 (tc entry728 (tc entry729 (tc entry730 (ce (by decide))))))))

private lemma entry732 : certified 9699301227 9396518400 [37] := branch (tc (fun _=>quick 9900208597 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 152114411682013 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry733 : certified 281279735583 272812250880 [37] := branch (tc (fun _=>quick 19631250713 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 2431104445660097 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry734 : certified 8157112331907 7911868492800 [37] := branch (tc (fun _=>quick 67747911311917 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 4325851545371893 0 (by decide)) (ce (by decide)))))

private lemma entry735 : certified 236556257625303 229444499508480 [37] := branch (tc (fun _=>quick 1421772721094993 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry736 : certified 6860131471133787 6653890798963200 [37] := branch (tc (fun _=>quick 76511189915728837 0 (by decide)) (ce (by decide)))

private lemma entry737 : certified 334458663 313217280 [29, 37] := branch (tc entry732 (tc entry733 (tc entry734 (tc entry735 (tc entry736 (ce (by decide)))))))

private lemma entry738 : certified 223083928221 216120661920 [37] := branch (tc (fun _=>quick 323892656819 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 3089170040860331 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry739 : certified 6469433918409 6274703217744 [37] := branch (tc (fun _=>quick 18582309544783 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 13750270174777639 0 (by decide)) (ce (by decide)))))

private lemma entry740 : certified 187613583633861 181973597336640 [37] := branch (tc (fun _=>quick 1166047508096219 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry741 : certified 5440793925381969 5277241526784624 [37] := branch (tc (fun _=>quick 3046373411361175 0 (by decide)) (ce (by decide)))

private lemma entry742 : certified 7692549249 7204022064 [29, 37] := branch (tc entry738 (tc entry739 (tc entry740 (tc entry741 (ce (by decide))))))

private lemma entry743 : certified 5130930349083 4970775962880 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry744 : certified 148796980123407 144318195455616 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry745 : certified 4315112423578803 4185393360744960 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry746 : certified 176928632727 165692532096 [29, 37] := branch (tc entry743 (tc entry744 (tc entry745 (ce (by decide)))))

private lemma entry747 : certified 118011398028909 114327847884960 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry748 : certified 3422330542838361 3319318516926672 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry749 : certified 4069358552721 3810928262832 [29, 37] := branch (tc entry747 (tc entry748 (ce (by decide))))

private lemma entry750 : certified 2714262154664907 2629540502092800 [37] := branch (tc (fun _=>quick 13229656213528117 0 (by decide)) (ce (by decide)))

private lemma entry751 : certified 93595246712583 87651350069760 [29, 37] := branch (tc entry750 (ce (by decide)))

private lemma entry752 : certified 27489 24624 [23, 29, 37] := branch (tc entry724 (tc entry731 (tc entry737 (tc entry742 (tc entry746 (tc entry749 (tc entry751 (ce (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry753 : safe 11532817527 11490543360 1 41 48 :=
  scan_sound 11532817527 11490543360 1 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry754 : safe 11532817527 11490543360 1 137 48 :=
  scan_sound 11532817527 11490543360 1 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry755 : safe 11532817527 11490543360 1 233 48 :=
  scan_sound 11532817527 11490543360 1 233 [(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(154104811457,0),(3,0),(105649103389,0),(1076198502863,0),(3,0),(7,0),(17,0),(3,0),(147,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(70917,0),(3,0),(31391626579,0),(1038124854653,0),(3,0),(885229917817,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry756 : safe 11532817527 11490543360 1 329 48 :=
  scan_sound 11532817527 11490543360 1 329 [(7,0),(672409845599,0),(3,0),(5,0),(952418432837,0),(3,0),(11,0),(7,0),(3,0),(87,0),(21,0),(3,0),(1224626221813,0),(5,0),(3,0),(1243207574371,0),(19,0),(3,0),(5,0),(69,0),(3,0),(7,0),(561,0),(3,0),(13,0),(1131317386991,0),(3,0),(1344352694443,0),(5,0),(3,0),(214794512401,0),(17,0),(3,0),(5,0),(508737896297,0),(3,0),(326596127749,0),(13,0),(3,0),(11,0),(318821957021,0),(3,0),(7,0),(5,0),(3,0),(21,0),(1427073739889,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry757 : safe 11532817527 11490543360 1 425 48 :=
  scan_sound 11532817527 11490543360 1 425 [(5,0),(7,0),(3,0),(770629884859,0),(21,0),(3,0),(19,0),(33,0),(3,0),(111,0),(5,0),(3,0),(532599159061,0),(11,0),(3,0),(5,0),(625643007917,0),(3,0),(231,0),(87,0),(3,0),(93834617527,0),(7,0),(3,0),(11,0),(5,0),(3,0),(1183157439691,0),(13,0),(3,0),(5,0),(688495995107,0),(3,0),(1404178038079,0),(17,0),(3,0),(7,0),(914061689111,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(11,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry758 : safe 11532817527 11490543360 1 521 13 :=
  scan_sound 11532817527 11490543360 1 521 [(87,0),(652353169823,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(1509735003929,0),(3,0),(5,0)] (by decide)
private lemma entry759 : barrier 11532817527 11490543360 1 := block (n:=253) (join (join entry753 (join entry754 entry755)) (join entry756 (join entry757 entry758))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry760 : safe 11532817527 11490543360 2 41 48 :=
  scan_sound 11532817527 11490543360 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry761 : safe 11532817527 11490543360 2 137 48 :=
  scan_sound 11532817527 11490543360 2 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry762 : safe 11532817527 11490543360 2 233 48 :=
  scan_sound 11532817527 11490543360 2 233 [(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(21,0),(3,0),(131198336877989,0),(140144865195101,0),(3,0),(7,0),(17,0),(3,0),(53657767952861,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(921,0),(3,0),(94466468827589,0),(290530043689061,0),(3,0),(21,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry763 : safe 11532817527 11490543360 2 329 48 :=
  scan_sound 11532817527 11490543360 2 329 [(7,0),(21,0),(3,0),(5,0),(23015270364341,0),(3,0),(11,0),(7,0),(3,0),(21,0),(243059352811949,0),(3,0),(73270667479061,0),(5,0),(3,0),(777,0),(19,0),(3,0),(5,0),(215207373785141,0),(3,0),(7,0),(147,0),(3,0),(13,0),(18614077612829,0),(3,0),(239009112056021,0),(5,0),(3,0),(21,0),(17,0),(3,0),(5,0),(8968381860941,0),(3,0),(21,0),(13,0),(3,0),(11,0),(103541850343589,0),(3,0),(7,0),(5,0),(3,0),(13900114050989,0),(548212473466589,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry764 : safe 11532817527 11490543360 2 425 48 :=
  scan_sound 11532817527 11490543360 2 425 [(5,0),(7,0),(3,0),(21,0),(111,0),(3,0),(19,0),(411441237196229,0),(3,0),(21,0),(5,0),(3,0),(336432173972309,0),(11,0),(3,0),(5,0),(21,0),(3,0),(135311166609869,0),(137009831598581,0),(3,0),(288958102866701,0),(7,0),(3,0),(11,0),(5,0),(3,0),(245830642944149,0),(13,0),(3,0),(5,0),(21,0),(3,0),(111,0),(17,0),(3,0),(7,0),(21,0),(3,0),(518724293514821,0),(5,0),(3,0),(296578669296749,0),(7,0),(3,0),(5,0),(11,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry765 : safe 11532817527 11490543360 2 521 13 :=
  scan_sound 11532817527 11490543360 2 521 [(145344165593669,0),(563108887774781,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(21,0),(3,0),(5,0)] (by decide)
private lemma entry766 : barrier 11532817527 11490543360 2 := block (n:=253) (join (join entry760 (join entry761 entry762)) (join entry763 (join entry764 entry765))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry767 : safe 11532817527 11490543360 3 41 48 :=
  scan_sound 11532817527 11490543360 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry768 : safe 11532817527 11490543360 3 137 48 :=
  scan_sound 11532817527 11490543360 3 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry769 : safe 11532817527 11490543360 3 233 48 :=
  scan_sound 11532817527 11490543360 3 233 [(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(6891490821391433,0),(3,0),(38521199501291629,0),(61945391688675047,0),(3,0),(7,0),(17,0),(3,0),(2499,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(2056593,0),(3,0),(48115774633548259,0),(53161940967274637,0),(3,0),(101025843693002353,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry770 : safe 11532817527 11490543360 3 329 48 :=
  scan_sound 11532817527 11490543360 3 329 [(7,0),(87,0),(3,0),(5,0),(40100807446418213,0),(3,0),(11,0),(7,0),(3,0),(87,0),(21,0),(3,0),(51,0),(5,0),(3,0),(44760088057001491,0),(19,0),(3,0),(5,0),(69,0),(3,0),(7,0),(561,0),(3,0),(13,0),(3106112815514951,0),(3,0),(77446465211167147,0),(5,0),(3,0),(87,0),(17,0),(3,0),(5,0),(2019658513273793,0),(3,0),(111,0),(13,0),(3,0),(11,0),(17592019516258541,0),(3,0),(7,0),(5,0),(3,0),(21,0),(51,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry771 : safe 11532817527 11490543360 3 425 48 :=
  scan_sound 11532817527 11490543360 3 425 [(5,0),(7,0),(3,0),(209109186403245019,0),(21,0),(3,0),(19,0),(33,0),(3,0),(111,0),(5,0),(3,0),(195075925186733461,0),(11,0),(3,0),(5,0),(147640700990425373,0),(3,0),(231,0),(1479,0),(3,0),(333626717960921503,0),(7,0),(3,0),(11,0),(5,0),(3,0),(35662297426864651,0),(13,0),(3,0),(5,0),(111,0),(3,0),(158109564110143159,0),(17,0),(3,0),(7,0),(400347527080370111,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(11,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry772 : safe 11532817527 11490543360 3 521 11 :=
  scan_sound 11532817527 11490543360 3 521 [(87,0),(51,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(233187604916196689,0)] (by decide)
private lemma entry773 : barrier 11532817527 11490543360 3 := block (n:=251) (join (join entry767 (join entry768 entry769)) (join entry770 (join entry771 entry772))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry774 : safe 11532817527 11490543360 4 41 48 :=
  scan_sound 11532817527 11490543360 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry775 : safe 11532817527 11490543360 4 137 9 :=
  scan_sound 11532817527 11490543360 4 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma entry776 : barrier 11532817527 11490543360 4 := block (n:=57) (join entry774 entry775) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry777 : safe 11532817527 11490543360 5 41 13 :=
  scan_sound 11532817527 11490543360 5 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)
private lemma entry778 : barrier 11532817527 11490543360 5 := block (n:=13) entry777 (by decide)
private lemma entry779 : barrier 11532817527 11490543360 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry780 : barrier 11532817527 11490543360 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry781 : certified 11532817527 11490543360 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry759
  · exact entry766
  · exact entry773
  · exact entry776
  · exact entry778
  · exact entry779
  · exact entry780

private lemma entry782 : certified 311697771 302382720 [37] := branch (tc entry781 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 2164443778781 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry783 : certified 9039235359 8779178304 [37] := branch (tc (fun _=>quick 105085068313 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 44508214964929 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry784 : certified 262137825411 254606250240 [37] := branch (tc (fun _=>quick 1562472118829 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 4094930731332341 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry785 : certified 7601996936919 7383591336384 [37] := branch (tc (fun _=>quick 74840317542865 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 125574182230187449 0 (by decide)) (ce (by decide)))))

private lemma entry786 : certified 220457911170651 214124158834560 [37] := branch (tc (fun _=>quick 2204943733266629 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry787 : certified 6393279423948879 6209600616281664 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry788 : certified 10748199 10079424 [29, 37] := branch (tc entry782 (tc entry783 (tc entry784 (tc entry785 (tc entry786 (tc entry787 (ce (by decide))))))))

private lemma entry789 : certified 7169048733 6967401840 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))))))

private lemma entry790 : certified 207902413257 202286900088 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry791 : certified 6029169984453 5866552349280 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry792 : certified 174845929549137 170130250375848 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry793 : certified 5070531956924973 4933777493146320 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry794 : certified 247208577 232246728 [29, 37] := branch (tc entry789 (tc entry790 (tc entry791 (tc entry792 (tc entry793 (ce (by decide)))))))

private lemma entry795 : certified 164888120859 160262841600 [37] := branch (tc (fun _=>quick 1282603211141 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 2094102691480589 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry796 : certified 4781755504911 4652964501120 [37] := branch (tc (fun _=>quick 30706500515209 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry797 : certified 138670909642419 134941312627200 [37] := branch (tc (fun _=>quick 619369957879901 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry798 : certified 4021456379630151 3913303408283520 [37] := branch (tc (fun _=>quick 738975168464449 0 (by decide)) (ce (by decide)))

private lemma entry799 : certified 5685797271 5342094720 [29, 37] := branch (tc entry795 (tc entry796 (tc entry797 (tc entry798 (ce (by decide))))))

private lemma entry800 : certified 3792426779757 3686057956080 [37] := branch (tc (fun _=>quick 2944450488547 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 17168884664869243 0 (by decide)) (ce (by decide)))))

private lemma entry801 : certified 109980376612953 107018549324856 [37] := branch (tc (fun _=>quick 1350947150735087 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry802 : certified 3189430921775637 3103660799019360 [37] := branch (tc (fun _=>quick 37310141878285867 0 (by decide)) (ce (by decide)))

private lemma entry803 : certified 130773337233 122868598536 [29, 37] := branch (tc entry800 (tc entry801 (tc entry802 (ce (by decide)))))

private lemma entry804 : certified 87225815934411 84779345589120 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry805 : certified 2529548662097919 2461427000270784 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry806 : certified 3007786756359 2825978186304 [29, 37] := branch (tc entry804 (tc entry805 (ce (by decide))))

private lemma entry807 : certified 2006193766491453 1949924961149040 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry808 : certified 69179095396257 64997498704968 [29, 37] := branch (tc entry807 (ce (by decide)))

private lemma entry809 : certified 467313 419976 [23, 29, 37] := branch (tc entry788 (tc entry794 (tc entry799 (tc entry803 (tc entry806 (tc entry808 (ce (by decide))))))))

private lemma entry810 : certified 5298862107 5141491200 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 957 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))))))

private lemma entry811 : certified 153667001103 149274627840 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 957 0 (by decide)) (ce (by decide))))))

private lemma entry812 : certified 4456343031987 4329135590400 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))))

private lemma entry813 : certified 129233947927623 125545103504640 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry814 : certified 3747784489901067 3640808173017600 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry815 : certified 182719383 171383040 [29, 37] := branch (tc entry810 (tc entry811 (tc entry812 (tc entry813 (tc entry814 (ce (by decide)))))))

private lemma entry816 : certified 121873828461 118468526400 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 4263 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 6699 0 (by decide)) (ce (by decide))))))

private lemma entry817 : certified 3534341025369 3439536216480 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry818 : certified 102495889735701 99750499228800 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry819 : certified 2972380802335329 2892768426586080 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry820 : certified 4202545809 3948950880 [29, 37] := branch (tc entry816 (tc entry817 (tc entry818 (tc entry819 (ce (by decide))))))

private lemma entry821 : certified 2803098054603 2724990336000 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))))

private lemma entry822 : certified 81289843583487 79115552755200 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry823 : certified 2357405463921123 2294441862912000 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry824 : certified 96658553607 90833011200 [29, 37] := branch (tc entry821 (tc entry822 (tc entry823 (ce (by decide)))))

private lemma entry825 : certified 64471255255869 62674991956800 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry826 : certified 1869666402420201 1819663933145760 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry827 : certified 2223146732961 2089166398560 [29, 37] := branch (tc entry825 (tc entry826 (ce (by decide))))

private lemma entry828 : certified 1482838870884987 1441525029235200 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry829 : certified 51132374858103 48050834307840 [29, 37] := branch (tc entry828 (ce (by decide)))

private lemma entry830 : certified 7944321 7140960 [23, 29, 37] := branch (tc entry815 (tc entry820 (tc entry824 (tc entry827 (tc entry829 (ce (by decide)))))))

private lemma entry831 : certified 90080655819 87406335360 [37] := branch (tc (fun _=>quick 666458339381 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 364689342880829 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry832 : certified 2612339018751 2537697269952 [37] := branch (tc (fun _=>quick 17606255940985 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 22335558780577441 0 (by decide)) (ce (by decide)))))

private lemma entry833 : certified 75757831543779 73596134373120 [37] := branch (tc (fun _=>quick 895470695502221 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry834 : certified 2196977114769591 2134290810364992 [37] := branch (tc (fun _=>quick 1970343905039281 0 (by decide)) (ce (by decide)))

private lemma entry835 : certified 3106229511 2913544512 [29, 37] := branch (tc entry831 (tc entry832 (tc entry833 (tc entry834 (ce (by decide))))))

private lemma entry836 : certified 2071855083837 2013987643920 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry837 : certified 60083797431273 58472774595144 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry838 : certified 1742430125506917 1695777596180640 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry839 : certified 71443278753 67132921464 [29, 37] := branch (tc entry836 (tc entry837 (tc entry838 (ce (by decide)))))

private lemma entry840 : certified 47652666928251 46325357740800 [37] := branch (tc (fun _=>quick 388281240720869 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry841 : certified 1381927340919279 1344979553074560 [37] := branch (tc (fun _=>quick 3826161191339881 0 (by decide)) (ce (by decide)))

private lemma entry842 : certified 1643195411319 1544178591360 [29, 37] := branch (tc entry840 (tc entry841 (ce (by decide))))

private lemma entry843 : certified 1096011339349773 1065486869969040 [37] := branch (tc (fun _=>quick 7582092876898723 0 (by decide)) (ce (by decide)))

private lemma entry844 : certified 37793494460337 35516228998968 [29, 37] := branch (tc entry843 (ce (by decide)))

private lemma entry845 : certified 135053457 121397688 [23, 29, 37] := branch (tc entry835 (tc entry839 (tc entry842 (tc entry844 (ce (by decide))))))

private lemma entry846 : certified 1531371148923 1485908686080 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry847 : certified 44409763318767 43140882185856 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry848 : certified 1287883136244243 1251135113679360 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry849 : certified 52805901687 49530289536 [29, 37] := branch (tc entry846 (tc entry847 (tc entry848 (ce (by decide)))))

private lemma entry850 : certified 35221536425229 34237812641760 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry851 : certified 1021424556331641 994037827032432 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry852 : certified 1214535738801 1141260421392 [29, 37] := branch (tc entry850 (tc entry851 (ce (by decide))))

private lemma entry853 : certified 810095337780267 787531603622400 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry854 : certified 27934321992423 26251053454080 [29, 37] := branch (tc entry853 (ce (by decide)))

private lemma entry855 : certified 2295908769 2063762064 [23, 29, 37] := branch (tc entry849 (tc entry852 (tc entry854 (ce (by decide)))))

private lemma entry856 : certified 26033309531691 25260448648320 [37] := branch (tc (fun _=>quick 303235162659989 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry857 : certified 754965976419039 733395025756224 [37] := branch (tc (fun _=>quick 2495890965257689 0 (by decide)) (ce (by decide)))

private lemma entry858 : certified 897700328679 842014954944 [29, 37] := branch (tc entry856 (tc entry857 (ce (by decide))))

private lemma entry859 : certified 598766119228893 582042837605040 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry860 : certified 20647107559617 19401427920168 [29, 37] := branch (tc entry859 (ce (by decide)))

private lemma entry861 : certified 13771620742264539 13388037783609600 [37] := branch (tc (fun _=>quick 27034951601342021 0 (by decide)) (ce (by decide)))

private lemma entry862 : certified 474883473871191 446267926120320 [29, 37] := branch (tc entry861 (ce (by decide)))

private lemma entry863 : certified 39030449073 35083956456 [23, 29, 37] := branch (tc entry858 (tc entry860 (tc entry862 (ce (by decide)))))

private lemma entry864 : certified 442566262038747 429427628006400 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry865 : certified 12834421599123663 12467715466452480 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry866 : certified 15260905587543 14314254266880 [29, 37] := branch (tc entry864 (tc entry865 (ce (by decide))))

private lemma entry867 : certified 10179024026891181 9894728261980800 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry868 : certified 351000828513489 329824275399360 [29, 37] := branch (tc entry867 (ce (by decide)))

private lemma entry869 : certified 663517634241 596427261120 [23, 29, 37] := branch (tc entry866 (tc entry868 (ce (by decide))))

private lemma entry870 : certified 7523626454658699 7300269677093760 [37] := branch (tc (fun _=>quick 79066500780293621 0 (by decide)) (ce (by decide)))

private lemma entry871 : certified 259435394988231 243342322569792 [29, 37] := branch (tc entry870 (ce (by decide)))

private lemma entry872 : certified 11279799782097 10139263440408 [23, 29, 37] := branch (tc entry871 (ce (by decide)))

private lemma entry873 : certified 1617 1368 [17, 23, 29, 37] := branch (tc entry752 (tc entry809 (tc entry830 (tc entry845 (tc entry855 (tc entry863 (tc entry869 (tc entry872 (ce (by decide))))))))))

private lemma entry874 : certified 201686793 196499520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))))

private lemma entry875 : certified 5848916997 5705036064 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))))

private lemma entry876 : certified 169618592913 165452595840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry877 : certified 4918939194477 4798131829344 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry878 : certified 142649236639833 139145829600960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry879 : certified 4136827862555157 4035229064977824 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry880 : certified 6954717 6549984 [29, 37] := branch (tc entry874 (tc entry875 (tc entry876 (tc entry877 (tc entry878 (tc entry879 (ce (by decide))))))))

private lemma entry881 : certified 4638796239 4527676440 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))))

private lemma entry882 : certified 134525090931 131453539308 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry883 : certified 3901227636999 3812303562480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry884 : certified 113135601472971 110556954234468 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry885 : certified 3280932442716159 3206151823722120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry886 : certified 159958491 150922548 [29, 37] := branch (tc entry881 (tc entry882 (tc entry883 (tc entry884 (tc entry885 (ce (by decide)))))))

private lemma entry887 : certified 106692313497 104144745600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry888 : certified 3094077091413 3023669113920 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry889 : certified 89728235650977 87689875795200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry890 : certified 2602118833878333 2543009869552320 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry891 : certified 3679045293 3471491520 [29, 37] := branch (tc entry887 (tc entry888 (tc entry889 (tc entry890 (ce (by decide))))))

private lemma entry892 : certified 2453923210431 2395337336280 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry893 : certified 71163773102499 69544627329996 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry894 : certified 2063749419972471 2016874037147760 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry895 : certified 84618041739 79844577876 [29, 37] := branch (tc entry892 (tc entry893 (tc entry894 (ce (by decide)))))

private lemma entry896 : certified 56440233839913 55092766921920 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry897 : certified 1636766781357477 1599526666299744 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry898 : certified 1946214959997 1836425564064 [29, 37] := branch (tc entry896 (tc entry897 (ce (by decide))))

private lemma entry899 : certified 1298125378317999 1267133647391640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry900 : certified 44762944079931 42237788246388 [29, 37] := branch (tc entry899 (ce (by decide)))

private lemma entry901 : certified 302379 272916 [23, 29, 37] := branch (tc entry880 (tc entry886 (tc entry891 (tc entry895 (tc entry898 (tc entry900 (ce (by decide))))))))

private lemma entry902 : certified 3428675481 3351408480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))))

private lemma entry903 : certified 99431588949 97302559536 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry904 : certified 2883516079521 2821885940160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry905 : certified 83621966306109 81834803978256 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry906 : certified 2425037022877161 2373209427083040 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry907 : certified 118230189 111713616 [29, 37] := branch (tc entry902 (tc entry903 (tc entry904 (tc entry905 (tc entry906 (ce (by decide)))))))

private lemma entry908 : certified 78859536063 77222037060 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry909 : certified 2286926545827 2242013142642 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry910 : certified 66320869828983 65020955204520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry911 : certified 1923305225040507 1885610274998982 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry912 : certified 2719294347 2574067902 [29, 37] := branch (tc entry908 (tc entry909 (tc entry910 (tc entry911 (ce (by decide))))))

private lemma entry913 : certified 1813769329449 1776246494400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry914 : certified 52599310554021 51570356554080 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry915 : certified 1525380006066609 1495599548284800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry916 : certified 62543769981 59208216480 [29, 37] := branch (tc entry913 (tc entry914 (tc entry915 (ce (by decide)))))

private lemma entry917 : certified 41716694577327 40853809013220 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry918 : certified 1209784142742483 1186122255017154 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry919 : certified 1438506709563 1361793633774 [29, 37] := branch (tc entry917 (tc entry918 (ce (by decide))))

private lemma entry920 : certified 959483975278521 939637746946080 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry921 : certified 33085654319949 31321258231536 [29, 37] := branch (tc entry920 (ce (by decide)))

private lemma entry922 : certified 5140443 4654734 [23, 29, 37] := branch (tc entry907 (tc entry912 (tc entry916 (tc entry919 (tc entry921 (ce (by decide)))))))

private lemma entry923 : certified 58287483177 56984860800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry924 : certified 1690337012133 1654460458560 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry925 : certified 49019773351857 47981252793600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry926 : certified 1421573427203853 1391458230509760 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry927 : certified 2009913213 1899495360 [29, 37] := branch (tc entry923 (tc entry924 (tc entry925 (tc entry926 (ce (by decide))))))

private lemma entry928 : certified 1340612113071 1313026167600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry929 : certified 38877751279059 38121526399320 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry930 : certified 1127454787092711 1105568033119200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry931 : certified 46228003899 43767538920 [29, 37] := branch (tc entry928 (tc entry929 (tc entry930 (ce (by decide)))))

private lemma entry932 : certified 30834078600633 30201976224000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry933 : certified 894188279418357 876864043036800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry934 : certified 1063244089677 1006732540800 [29, 37] := branch (tc entry932 (tc entry933 (ce (by decide))))

private lemma entry935 : certified 709183807814559 694647827521200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry936 : certified 24454614062571 23154927584040 [29, 37] := branch (tc entry935 (ce (by decide)))

private lemma entry937 : certified 87387531 79145640 [23, 29, 37] := branch (tc entry927 (tc entry931 (tc entry934 (tc entry936 (ce (by decide))))))

private lemma entry938 : certified 990887214009 968753550240 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry939 : certified 28735729206261 28126144741968 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry940 : certified 833336146981569 815690489302080 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry941 : certified 34168524621 32291785008 [29, 37] := branch (tc entry938 (tc entry939 (tc entry940 (ce (by decide)))))

private lemma entry942 : certified 22790405922207 22321696386780 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry943 : certified 660921771744003 648073251762846 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry944 : certified 785876066283 744056546226 [29, 37] := branch (tc entry942 (tc entry943 (ce (by decide))))

private lemma entry945 : certified 524179336210761 513439381627200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry946 : certified 15201200750112069 14906856713243040 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry947 : certified 18075149524509 17114646054240 [29, 37] := branch (tc entry945 (tc entry946 (ce (by decide))))

private lemma entry948 : certified 12056124732847503 11809146142156860 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry949 : certified 415728439063707 393638204738562 [29, 37] := branch (tc entry948 (ce (by decide)))

private lemma entry950 : certified 1485588027 1345491042 [23, 29, 37] := branch (tc entry941 (tc entry944 (tc entry947 (tc entry949 (ce (by decide))))))

private lemma entry951 : certified 16845082638153 16468821270720 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry952 : certified 488507396506437 478144777559904 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry953 : certified 14166714498686673 13866747509946240 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry954 : certified 580864918557 548960709024 [29, 37] := branch (tc entry951 (tc entry952 (tc entry953 (ce (by decide)))))

private lemma entry955 : certified 387436900677519 379469090112840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry956 : certified 11235670119648051 11017252582942788 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry957 : certified 13359893126811 12648969670428 [29, 37] := branch (tc entry955 (tc entry956 (ce (by decide))))

private lemma entry958 : certified 8911048715582937 8728475273481600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry959 : certified 307277541916653 290949175782720 [29, 37] := branch (tc entry958 (ce (by decide)))

private lemma entry960 : certified 25254996459 22873362876 [23, 29, 37] := branch (tc entry954 (tc entry957 (tc entry959 (ce (by decide)))))

private lemma entry961 : certified 286366404848601 279969972518880 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry962 : certified 8304625740609429 8128461535464816 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry963 : certified 9874703615469 9332332417296 [29, 37] := branch (tc entry961 (tc entry962 (ce (by decide))))

private lemma entry964 : certified 6586427311517823 6450974783455860 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry965 : certified 227118183155787 215032492781862 [29, 37] := branch (tc entry964 (ce (by decide)))

private lemma entry966 : certified 429334939803 388847184054 [23, 29, 37] := branch (tc entry963 (tc entry965 (ce (by decide))))

private lemma entry967 : certified 4868228882426217 4759489543737600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry968 : certified 167869961462973 158649651457920 [29, 37] := branch (tc entry967 (ce (by decide)))

private lemma entry969 : certified 7298693976651 6610402144080 [23, 29, 37] := branch (tc entry968 (ce (by decide)))

private lemma entry970 : certified 17787 15162 [17, 23, 29, 37] := branch (tc entry901 (tc entry922 (tc entry937 (tc entry950 (tc entry960 (tc entry966 (tc entry969 (ce (by decide)))))))))

private lemma entry971 : certified 2218554723 2162972160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))))

private lemma entry972 : certified 64338086967 62798291712 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry973 : certified 1865804522043 1821222558720 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry974 : certified 54108331139247 52815526301952 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry975 : certified 1569141603038163 1531650334855680 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry976 : certified 76501887 72099072 [29, 37] := branch (tc entry971 (tc entry972 (tc entry973 (tc entry974 (tc entry975 (ce (by decide)))))))

private lemma entry977 : certified 51026758629 49838483520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry978 : certified 1479776000241 1446977304864 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry979 : certified 42913504006989 41964003123840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry980 : certified 1244491616202681 1216957751874144 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry981 : certified 1759543401 1661282784 [29, 37] := branch (tc entry977 (tc entry978 (tc entry979 (tc entry980 (ce (by decide))))))

private lemma entry982 : certified 1173615448467 1146375244800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry983 : certified 34034848005543 33283094607360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry984 : certified 987010592160747 965247956121600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry985 : certified 40469498223 38212508160 [29, 37] := branch (tc entry982 (tc entry983 (tc entry984 (ce (by decide)))))

private lemma entry986 : certified 26993155314741 26366720754240 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry987 : certified 782801504127489 765513792564768 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry988 : certified 930798459129 878890691808 [29, 37] := branch (tc entry986 (tc entry987 (ce (by decide))))

private lemma entry989 : certified 620842572239043 606434667471360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry990 : certified 21408364559967 20214488915712 [29, 37] := branch (tc entry989 (ce (by decide)))

private lemma entry991 : certified 14279379161497989 13947997441965120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry992 : certified 492392384879241 464933248065504 [29, 37] := branch (tc entry991 (ce (by decide)))

private lemma entry993 : certified 3326169 3004128 [23, 29, 37] := branch (tc entry976 (tc entry981 (tc entry985 (tc entry988 (tc entry990 (tc entry992 (ce (by decide))))))))

private lemma entry994 : certified 37715430291 36890691840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry995 : certified 1093747478439 1071059753088 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry996 : certified 31718676874731 31061962529280 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry997 : certified 919841629367199 900798143038848 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry998 : certified 1300532079 1229689728 [29, 37] := branch (tc entry994 (tc entry995 (tc entry996 (tc entry997 (ce (by decide))))))

private lemma entry999 : certified 867454896693 850023024480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1000 : certified 25156192004097 24679001810736 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1001 : certified 729529568118813 715719386612160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1002 : certified 29912237817 28334100816 [29, 37] := branch (tc entry999 (tc entry1000 (tc entry1001 (ce (by decide)))))

private lemma entry1003 : certified 19951462623939 19552066675200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1004 : certified 578592416094231 567661669136640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1005 : certified 687981469791 651735555840 [29, 37] := branch (tc entry1003 (tc entry1004 (ce (by decide))))

private lemma entry1006 : certified 458883640350597 449699070641760 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1007 : certified 13307625570167313 13056263017632432 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1008 : certified 15823573805193 14989969021392 [29, 37] := branch (tc entry1006 (tc entry1007 (ce (by decide))))

private lemma entry1009 : certified 10554323728063731 10343080161872640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1010 : certified 363942197519439 344769338729088 [29, 37] := branch (tc entry1009 (ce (by decide)))

private lemma entry1011 : certified 56544873 51237072 [23, 29, 37] := branch (tc entry998 (tc entry1002 (tc entry1005 (tc entry1008 (tc entry1010 (ce (by decide)))))))

private lemma entry1012 : certified 641162314947 627261926400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1013 : certified 18593707133463 18211504596480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1014 : certified 539217506870427 528154542028800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1015 : certified 15637307699242383 15316502627566080 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1016 : certified 22109045343 20908730880 [29, 37] := branch (tc entry1012 (tc entry1013 (tc entry1014 (tc entry1015 (ce (by decide))))))

private lemma entry1017 : certified 14746733243781 14453160220800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1018 : certified 427655264069649 419623418410560 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1019 : certified 12402002658019821 12169560905913600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1020 : certified 508508042889 481772007360 [29, 37] := branch (tc entry1017 (tc entry1018 (tc entry1019 (ce (by decide)))))

private lemma entry1021 : certified 339174864606963 332448820992000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1022 : certified 9836071073601927 9652097436134400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1023 : certified 11695684986447 11081627366400 [29, 37] := branch (tc entry1021 (tc entry1022 (ce (by decide))))

private lemma entry1024 : certified 7801021885960149 7646349018729600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1025 : certified 269000754688281 254878300624320 [29, 37] := branch (tc entry1024 (ce (by decide)))

private lemma entry1026 : certified 961262841 871197120 [23, 29, 37] := branch (tc entry1016 (tc entry1020 (tc entry1023 (tc entry1025 (ce (by decide))))))

private lemma entry1027 : certified 10899759354099 10663572913920 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1028 : certified 316093021268871 309599066934144 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1029 : certified 9166697616797259 8978728393520640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1030 : certified 375853770831 355452430464 [29, 37] := branch (tc entry1027 (tc entry1028 (tc entry1029 (ce (by decide)))))

private lemma entry1031 : certified 250694465144277 245706492558240 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1032 : certified 7270139489184033 7133678500607568 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1033 : certified 8644636729113 8190216418608 [29, 37] := branch (tc entry1031 (tc entry1032 (ce (by decide))))

private lemma entry1034 : certified 5765972698318371 5651693644377600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1035 : certified 198826644769599 188389788145920 [29, 37] := branch (tc entry1034 (ce (by decide)))

private lemma entry1036 : certified 16341468297 14810517936 [23, 29, 37] := branch (tc entry1030 (tc entry1033 (tc entry1035 (ce (by decide)))))

private lemma entry1037 : certified 185295909019683 181280859701760 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1038 : certified 5373581361570807 5263187626674432 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1039 : certified 6389514104127 6042695323392 [29, 37] := branch (tc entry1037 (tc entry1038 (ce (by decide))))

private lemma entry1040 : certified 4261805907452709 4177013142294720 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1041 : certified 146958824394921 139233771409824 [29, 37] := branch (tc entry1040 (ce (by decide)))

private lemma entry1042 : certified 277804961049 251778971808 [23, 29, 37] := branch (tc entry1039 (tc entry1041 (ce (by decide))))

private lemma entry1043 : certified 3150030453334611 3081774735095040 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1044 : certified 108621739770159 102725824503168 [29, 37] := branch (tc entry1043 (ce (by decide)))

private lemma entry1045 : certified 4722684337833 4280242687632 [23, 29, 37] := branch (tc entry1044 (ce (by decide)))

private lemma entry1046 : certified 195657 166896 [17, 23, 29, 37] := branch (tc entry993 (tc entry1011 (tc entry1026 (tc entry1036 (tc entry1042 (tc entry1045 (ce (by decide))))))))

private lemma entry1047 : certified 24404101953 23794171200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1048 : certified 707718956637 690824103840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1049 : certified 20523849742473 20034692150400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1050 : certified 595191642531717 581006865500640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1051 : certified 841520757 793139040 [29, 37] := branch (tc entry1047 (tc entry1048 (tc entry1049 (tc entry1050 (ce (by decide))))))

private lemma entry1052 : certified 561294344919 548257361400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1053 : certified 16277536002651 15917738725980 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1054 : certified 472048544076879 461632698298800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1055 : certified 13689407778229491 13387366525910580 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1056 : certified 19354977411 18275245380 [29, 37] := branch (tc entry1052 (tc entry1053 (tc entry1054 (tc entry1055 (ce (by decide))))))

private lemma entry1057 : certified 12909769933137 12610910736000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1058 : certified 374383328060973 366136775035200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1059 : certified 10857116513768217 10618386839712000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1060 : certified 445164480453 420363691200 [29, 37] := branch (tc entry1057 (tc entry1058 (tc entry1059 (ce (by decide)))))

private lemma entry1061 : certified 296924708462151 290051938351800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1062 : certified 8610816545402379 8421174610147260 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1063 : certified 10238783050419 9668397945060 [29, 37] := branch (tc entry1061 (tc entry1062 (ce (by decide))))

private lemma entry1064 : certified 6829268294629473 6671195573515200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1065 : certified 235492010159637 222373185783840 [29, 37] := branch (tc entry1064 (ce (by decide)))

private lemma entry1066 : certified 36587859 33047460 [23, 29, 37] := branch (tc entry1051 (tc entry1056 (tc entry1060 (tc entry1063 (tc entry1065 (ce (by decide)))))))

private lemma entry1067 : certified 414869733201 405822808800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1068 : certified 12031222262829 11782388882160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1069 : certified 348905445622041 341702805009600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1070 : certified 10118257923039189 9909394872705360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1071 : certified 14305852869 13527426960 [29, 37] := branch (tc entry1067 (tc entry1068 (tc entry1069 (tc entry1070 (ce (by decide))))))

private lemma entry1072 : certified 9542003863623 9350833886100 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1073 : certified 276718112045067 271485877159770 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1074 : certified 8024825249306943 7873402132096200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1075 : certified 329034615987 311694462870 [29, 37] := branch (tc entry1072 (tc entry1073 (tc entry1074 (ce (by decide)))))

private lemma entry1076 : certified 219466088863329 215086088664000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1077 : certified 6364516577036541 6244666107544800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1078 : certified 7567796167701 7169536288800 [29, 37] := branch (tc entry1076 (tc entry1077 (ce (by decide))))

private lemma entry1079 : certified 5047720043856567 4946996948555700 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1080 : certified 174059311857123 164899898285190 [29, 37] := branch (tc entry1079 (ce (by decide)))

private lemma entry1081 : certified 621993603 563642790 [23, 29, 37] := branch (tc entry1071 (tc entry1075 (tc entry1078 (tc entry1080 (ce (by decide))))))

private lemma entry1082 : certified 7052785464417 6900309648000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1083 : certified 204530778468093 200338990113600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1084 : certified 5931392575574697 5810060723616000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1085 : certified 243199498773 230010321600 [29, 37] := branch (tc entry1082 (tc entry1083 (tc entry1084 (ce (by decide)))))

private lemma entry1086 : certified 162214065681591 158994634806000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1087 : certified 4704207904766139 4616144230534200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1088 : certified 5593588471779 5299821160200 [29, 37] := branch (tc entry1086 (tc entry1087 (ce (by decide))))

private lemma entry1089 : certified 3730923510676593 3657164113440000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1090 : certified 128652534850917 121905470448000 [29, 37] := branch (tc entry1089 (ce (by decide)))

private lemma entry1091 : certified 10573891251 9583763400 [23, 29, 37] := branch (tc entry1085 (tc entry1088 (tc entry1090 (ce (by decide)))))

private lemma entry1092 : certified 119897352895089 117306585914400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1093 : certified 3477023233957581 3405801211048080 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1094 : certified 4134391479141 3910219530480 [29, 37] := branch (tc entry1092 (tc entry1093 (ce (by decide))))

private lemma entry1095 : certified 2757639116587047 2702939250444300 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1096 : certified 95091004020243 90097975014810 [29, 37] := branch (tc entry1095 (ce (by decide)))

private lemma entry1097 : certified 179756151267 162925813770 [23, 29, 37] := branch (tc entry1094 (tc entry1096 (ce (by decide))))

private lemma entry1098 : certified 2038254999216513 1994213282443200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1099 : certified 70284655145397 66473776081440 [29, 37] := branch (tc entry1098 (ce (by decide)))

private lemma entry1100 : certified 3055854571539 2769740670060 [23, 29, 37] := branch (tc entry1099 (ce (by decide)))

private lemma entry1101 : certified 2152227 1835970 [17, 23, 29, 37] := branch (tc entry1066 (tc entry1081 (tc entry1091 (tc entry1097 (tc entry1100 (ce (by decide)))))))

private lemma entry1102 : certified 268445121483 261737360640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1103 : certified 7784908523007 7599108037248 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1104 : certified 225762347167203 220382857658880 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1105 : certified 6547108067848887 6391111596686208 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1106 : certified 9256728327 8724578688 [29, 37] := branch (tc entry1102 (tc entry1103 (tc entry1104 (tc entry1105 (ce (by decide))))))

private lemma entry1107 : certified 6174237794109 6030865018080 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1108 : certified 179052896029161 175096114358256 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1109 : certified 5192533984845669 5077988345223360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1110 : certified 212904751521 201028833936 [29, 37] := branch (tc entry1107 (tc entry1108 (tc entry1109 (ce (by decide)))))

private lemma entry1111 : certified 142007469264507 138720801139200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1112 : certified 4118216608670703 4027527259741440 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1113 : certified 4896809284983 4624026704640 [29, 37] := branch (tc entry1111 (tc entry1112 (ce (by decide))))

private lemma entry1114 : certified 3266171793083661 3190589331924960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1115 : certified 112626613554609 106352977730832 [29, 37] := branch (tc entry1114 (ce (by decide)))

private lemma entry1116 : certified 402466449 363524112 [23, 29, 37] := branch (tc entry1106 (tc entry1110 (tc entry1113 (tc entry1115 (ce (by decide))))))

private lemma entry1117 : certified 4563567065211 4464076095360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1118 : certified 132343444891119 129607009301952 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1119 : certified 3837959901842451 3758752072293120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1120 : certified 157364381559 148802536512 [29, 37] := branch (tc entry1117 (tc entry1118 (tc entry1119 (ce (by decide)))))

private lemma entry1121 : certified 104962042499853 102859753363920 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1122 : certified 3043899232495737 2986361505999144 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1123 : certified 3619380775857 3428658445464 [29, 37] := branch (tc entry1121 (tc entry1122 (ce (by decide))))

private lemma entry1124 : certified 2414126977496619 2365960330540800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1125 : certified 83245757844711 78865344351360 [29, 37] := branch (tc entry1124 (ce (by decide)))

private lemma entry1126 : certified 6841929633 6200105688 [23, 29, 37] := branch (tc entry1120 (tc entry1123 (tc entry1125 (ce (by decide)))))

private lemma entry1127 : certified 77580640108587 75903834585600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1128 : certified 2249838563149023 2203741330801920 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1129 : certified 2675194486503 2530127819520 [29, 37] := branch (tc entry1127 (tc entry1128 (ce (by decide))))

private lemma entry1130 : certified 1784354722497501 1748950855243200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1131 : certified 61529473189569 58298361841440 [29, 37] := branch (tc entry1130 (ce (by decide)))

private lemma entry1132 : certified 116312803761 105421992480 [23, 29, 37] := branch (tc entry1129 (tc entry1131 (ce (by decide))))

private lemma entry1133 : certified 1318870881845979 1290379728919680 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1134 : certified 45478306270551 43012657630656 [29, 37] := branch (tc entry1133 (ce (by decide)))

private lemma entry1135 : certified 1977317663937 1792194067944 [23, 29, 37] := branch (tc entry1134 (ce (by decide)))

private lemma entry1136 : certified 23674497 20195784 [17, 23, 29, 37] := branch (tc entry1116 (tc entry1126 (tc entry1132 (tc entry1135 (ce (by decide))))))

private lemma entry1137 : certified 2952896336313 2879112444480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1138 : certified 85633993753077 83590231304736 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1139 : certified 2483385818839233 2424212678252160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1140 : certified 101824011597 95970414816 [29, 37] := branch (tc entry1137 (tc entry1138 (tc entry1139 (ce (by decide)))))

private lemma entry1141 : certified 67916615735199 66339549241560 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1142 : certified 1969581856320771 1926058246313292 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1143 : certified 2341952266731 2211318308052 [29, 37] := branch (tc entry1141 (tc entry1142 (ce (by decide))))

private lemma entry1144 : certified 1562082161909577 1525929595574400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1145 : certified 53864902134813 50864319852480 [29, 37] := branch (tc entry1144 (ce (by decide)))

private lemma entry1146 : certified 4427130939 3998767284 [23, 29, 37] := branch (tc entry1140 (tc entry1143 (tc entry1145 (ce (by decide)))))

private lemma entry1147 : certified 50199237717321 49104862247520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1148 : certified 1455777893802309 1425677833919664 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1149 : certified 1731008197149 1636828741584 [29, 37] := branch (tc entry1147 (tc entry1148 (ce (by decide))))

private lemma entry1150 : certified 1154582467498383 1131457867619940 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1151 : certified 39813188534427 37715262253998 [29, 37] := branch (tc entry1150 (ce (by decide)))

private lemma entry1152 : certified 75261225963 68201197566 [23, 29, 37] := branch (tc entry1149 (tc entry1151 (ce (by decide))))

private lemma entry1153 : certified 853387041194457 834942608899200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1154 : certified 29427139351533 27831420296640 [29, 37] := branch (tc entry1153 (ce (by decide)))

private lemma entry1155 : certified 1279440841371 1159642512360 [23, 29, 37] := branch (tc entry1154 (ce (by decide)))

private lemma entry1156 : certified 14507579700305769 14194184301977760 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1157 : certified 500261368976061 473139476732592 [29, 37] := branch (tc entry1156 (ce (by decide)))

private lemma entry1158 : certified 21750494303307 19714144863858 [23, 29, 37] := branch (tc entry1157 (ce (by decide)))

private lemma entry1159 : certified 260419467 222153738 [17, 23, 29, 37] := branch (tc entry1146 (tc entry1152 (tc entry1155 (tc entry1158 (ce (by decide))))))

private lemma entry1160 : certified 32481859699443 31670238366720 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1161 : certified 941973931283847 919492587247104 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1162 : certified 1120064127567 1055674612224 [29, 37] := branch (tc entry1160 (tc entry1161 (ce (by decide))))

private lemma entry1163 : certified 747082773087189 729735075699840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1164 : certified 25761474934041 24324502523328 [29, 37] := branch (tc entry1163 (ce (by decide)))

private lemma entry1165 : certified 48698440329 43986442176 [23, 29, 37] := branch (tc entry1162 (tc entry1164 (ce (by decide))))

private lemma entry1166 : certified 552191614890531 540153509921280 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1167 : certified 16013556831825399 15682456904714496 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1168 : certified 19041090168639 18005116997376 [29, 37] := branch (tc entry1166 (tc entry1167 (ce (by decide))))

private lemma entry1169 : certified 12700407142482213 12446037124436160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1170 : certified 437945073878697 414867904147872 [29, 37] := branch (tc entry1169 (ce (by decide)))

private lemma entry1171 : certified 827873485593 750213208224 [23, 29, 37] := branch (tc entry1168 (tc entry1170 (ce (by decide))))

private lemma entry1172 : certified 9387257453139027 9184369126348800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1173 : certified 323698532866863 306145637544960 [29, 37] := branch (tc entry1172 (ce (by decide)))

private lemma entry1174 : certified 14073849255081 12756068231040 [23, 29, 37] := branch (tc entry1173 (ce (by decide)))

private lemma entry1175 : certified 2864614137 2443691232 [17, 23, 29, 37] := branch (tc entry1165 (tc entry1171 (tc entry1174 (ce (by decide)))))

private lemma entry1176 : certified 357300456693873 348372623511360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1177 : certified 10361713244122317 10114418502613152 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1178 : certified 12320705403237 11612420783712 [29, 37] := branch (tc entry1176 (tc entry1177 (ce (by decide))))

private lemma entry1179 : certified 8217910503959079 8027085866740920 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1180 : certified 283376224274451 267569528891364 [29, 37] := branch (tc entry1179 (ce (by decide)))

private lemma entry1181 : certified 535682843619 483850865988 [23, 29, 37] := branch (tc entry1178 (tc entry1180 (ce (by decide))))

private lemma entry1182 : certified 6074107763795841 5941688634332640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1183 : certified 209451991855029 198056287811088 [29, 37] := branch (tc entry1182 (ce (by decide)))

private lemma entry1184 : certified 9106608341523 8252345325462 [23, 29, 37] := branch (tc entry1183 (ce (by decide)))

private lemma entry1185 : certified 31510755507 26880603666 [17, 23, 29, 37] := branch (tc entry1181 (tc entry1184 (ce (by decide))))

private lemma entry1186 : certified 3930305023632603 3832098860102400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1187 : certified 135527759435607 127736628670080 [29, 37] := branch (tc entry1186 (ce (by decide)))

private lemma entry1188 : certified 5892511279809 5322359527920 [23, 29, 37] := branch (tc entry1187 (ce (by decide)))

private lemma entry1189 : certified 346618310577 295686640440 [17, 23, 29, 37] := branch (tc entry1188 (ce (by decide)))

private lemma entry1190 : certified 147 114 [11, 17, 23, 29, 37] := branch (tc entry873 (tc entry970 (tc entry1046 (tc entry1101 (tc entry1136 (tc entry1159 (tc entry1175 (tc entry1185 (tc entry1189 (ce (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1191 : safe 4748807217 4727808000 1 41 48 :=
  scan_sound 4748807217 4727808000 1 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1192 : safe 4748807217 4727808000 1 137 48 :=
  scan_sound 4748807217 4727808000 1 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(569690417,0),(69,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1193 : safe 4748807217 4727808000 1 233 48 :=
  scan_sound 4748807217 4727808000 1 233 [(134678672123,0),(5,0),(3,0),(100556974781,0),(33,0),(3,0),(5,0),(13,0),(3,0),(21,0),(11,0),(3,0),(359080751987,0),(7,0),(3,0),(33,0),(5,0),(3,0),(202704381311,0),(51,0),(3,0),(5,0),(61057899367,0),(3,0),(347760613739,0),(130273992073,0),(3,0),(7,0),(17,0),(3,0),(147,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(231,0),(3,0),(247538799269,0),(242080178443,0),(3,0),(168222761327,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1194 : safe 4748807217 4727808000 1 329 48 :=
  scan_sound 4748807217 4727808000 1 329 [(7,0),(412419399289,0),(3,0),(5,0),(445227915907,0),(3,0),(11,0),(7,0),(3,0),(87,0),(21,0),(3,0),(347732997203,0),(5,0),(3,0),(433580199701,0),(19,0),(3,0),(5,0),(69,0),(3,0),(7,0),(561,0),(3,0),(13,0),(66073129321,0),(3,0),(515631688973,0),(5,0),(3,0),(22525185431,0),(17,0),(3,0),(5,0),(261033986047,0),(3,0),(250365765059,0),(13,0),(3,0),(11,0),(165685430251,0),(3,0),(7,0),(5,0),(3,0),(21,0),(287112551479,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1195 : safe 4748807217 4727808000 1 425 14 :=
  scan_sound 4748807217 4727808000 1 425 [(5,0),(7,0),(3,0),(497520651389,0),(21,0),(3,0),(19,0),(33,0),(3,0),(111,0),(5,0),(3,0),(545997098291,0),(11,0)] (by decide)
private lemma entry1196 : barrier 4748807217 4727808000 1 := block (n:=206) (join (join entry1191 entry1192) (join entry1193 (join entry1194 entry1195))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1197 : safe 4748807217 4727808000 2 41 48 :=
  scan_sound 4748807217 4727808000 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1198 : safe 4748807217 4727808000 2 137 48 :=
  scan_sound 4748807217 4727808000 2 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(10912081898971,0),(48578202349099,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1199 : safe 4748807217 4727808000 2 233 48 :=
  scan_sound 4748807217 4727808000 2 233 [(21,0),(5,0),(3,0),(55647367100179,0),(17161815107539,0),(3,0),(5,0),(13,0),(3,0),(5251100375659,0),(11,0),(3,0),(36645392203891,0),(7,0),(3,0),(147,0),(5,0),(3,0),(111,0),(19533731206099,0),(3,0),(5,0),(21,0),(3,0),(8694425840419,0),(66556809497131,0),(3,0),(7,0),(17,0),(3,0),(103524182955691,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(88785238476091,0),(3,0),(131451051755779,0),(7582525991011,0),(3,0),(21,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1200 : safe 4748807217 4727808000 2 329 48 :=
  scan_sound 4748807217 4727808000 2 329 [(7,0),(21,0),(3,0),(5,0),(140317420382611,0),(3,0),(11,0),(7,0),(3,0),(21,0),(82356304762459,0),(3,0),(86110994214451,0),(5,0),(3,0),(777,0),(19,0),(3,0),(5,0),(196277321267731,0),(3,0),(7,0),(147,0),(3,0),(13,0),(200908283816299,0),(3,0),(171501137231731,0),(5,0),(3,0),(21,0),(17,0),(3,0),(5,0),(19438486347451,0),(3,0),(21,0),(13,0),(3,0),(11,0),(170195667144739,0),(3,0),(7,0),(5,0),(3,0),(229344481149019,0),(4425120425899,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1201 : safe 4748807217 4727808000 2 425 14 :=
  scan_sound 4748807217 4727808000 2 425 [(5,0),(7,0),(3,0),(21,0),(111,0),(3,0),(19,0),(4701761483779,0),(3,0),(21,0),(5,0),(3,0),(260365189686259,0),(11,0)] (by decide)
private lemma entry1202 : barrier 4748807217 4727808000 2 := block (n:=206) (join (join entry1197 entry1198) (join entry1199 (join entry1200 entry1201))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1203 : safe 4748807217 4727808000 3 41 48 :=
  scan_sound 4748807217 4727808000 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1204 : safe 4748807217 4727808000 3 137 48 :=
  scan_sound 4748807217 4727808000 3 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(17113963378223273,0),(69,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1205 : safe 4748807217 4727808000 3 233 48 :=
  scan_sound 4748807217 4727808000 3 233 [(16133660894392907,0),(5,0),(3,0),(13882501847442461,0),(33,0),(3,0),(5,0),(13,0),(3,0),(357,0),(11,0),(3,0),(428636362018163,0),(7,0),(3,0),(33,0),(5,0),(3,0),(21578785395326951,0),(51,0),(3,0),(5,0),(12346362554683423,0),(3,0),(32130365174540699,0),(24337161717931057,0),(3,0),(7,0),(17,0),(3,0),(2499,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(6699,0),(3,0),(37454322616151189,0),(1663260403393147,0),(3,0),(1232786969586743,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1206 : safe 4748807217 4727808000 3 329 48 :=
  scan_sound 4748807217 4727808000 3 329 [(7,0),(87,0),(3,0),(5,0),(34678209656144803,0),(3,0),(11,0),(7,0),(3,0),(87,0),(21,0),(3,0),(51,0),(5,0),(3,0),(69897496063797221,0),(19,0),(3,0),(5,0),(69,0),(3,0),(7,0),(561,0),(3,0),(13,0),(82084560171318481,0),(3,0),(26130336909497357,0),(5,0),(3,0),(87,0),(17,0),(3,0),(5,0),(46259871964404583,0),(3,0),(111,0),(13,0),(3,0),(11,0),(43064463290969371,0),(3,0),(7,0),(5,0),(3,0),(21,0),(51,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1207 : safe 4748807217 4727808000 3 425 14 :=
  scan_sound 4748807217 4727808000 3 425 [(5,0),(7,0),(3,0),(12670860546765149,0),(21,0),(3,0),(19,0),(33,0),(3,0),(111,0),(5,0),(3,0),(115096017524992691,0),(11,0)] (by decide)
private lemma entry1208 : barrier 4748807217 4727808000 3 := block (n:=206) (join (join entry1203 entry1204) (join entry1205 (join entry1206 entry1207))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1209 : safe 4748807217 4727808000 4 41 48 :=
  scan_sound 4748807217 4727808000 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1210 : safe 4748807217 4727808000 4 137 24 :=
  scan_sound 4748807217 4727808000 4 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma entry1211 : barrier 4748807217 4727808000 4 := block (n:=72) (join entry1209 entry1210) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1212 : safe 4748807217 4727808000 5 41 19 :=
  scan_sound 4748807217 4727808000 5 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)
private lemma entry1213 : barrier 4748807217 4727808000 5 := block (n:=19) entry1212 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1214 : safe 4748807217 4727808000 6 41 1 :=
  scan_sound 4748807217 4727808000 6 41 [(0,0)] (by decide)
private lemma entry1215 : barrier 4748807217 4727808000 6 := block (n:=1) entry1214 (by decide)
private lemma entry1216 : barrier 4748807217 4727808000 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry1217 : certified 4748807217 4727808000 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry1196
  · exact entry1202
  · exact entry1208
  · exact entry1211
  · exact entry1213
  · exact entry1215
  · exact entry1216

private lemma entry1218 : certified 128346141 124416000 [37] := branch (tc entry1217 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 1941106570411 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 26539559960117287 0 (by decide)) (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1219 : safe 137715409293 137264025600 1 41 48 :=
  scan_sound 137715409293 137264025600 1 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1220 : safe 137715409293 137264025600 1 137 48 :=
  scan_sound 137715409293 137264025600 1 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1221 : safe 137715409293 137264025600 1 233 48 :=
  scan_sound 137715409293 137264025600 1 233 [(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(231,0),(3,0),(718380869161,0),(12988615101767,0),(3,0),(7297787079163,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1222 : safe 137715409293 137264025600 1 329 48 :=
  scan_sound 137715409293 137264025600 1 329 [(7,0),(5249335836941,0),(3,0),(5,0),(4860167594783,0),(3,0),(11,0),(7,0),(3,0),(87,0),(21,0),(3,0),(4344869231407,0),(5,0),(3,0),(7636177537369,0),(19,0),(3,0),(5,0),(69,0),(3,0),(7,0),(561,0),(3,0),(13,0),(7580900265149,0),(3,0),(3874802249137,0),(5,0),(3,0),(8730429660739,0),(17,0),(3,0),(5,0),(350008362443,0),(3,0),(2218693343071,0),(13,0),(3,0),(11,0),(4437299665319,0),(3,0),(7,0),(5,0),(3,0),(21,0),(18927754986851,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1223 : safe 137715409293 137264025600 1 425 48 :=
  scan_sound 137715409293 137264025600 1 425 [(5,0),(7,0),(3,0),(1170610614241,0),(21,0),(3,0),(19,0),(33,0),(3,0),(111,0),(5,0),(3,0),(5481891144079,0),(11,0),(3,0),(5,0),(14172627852503,0),(3,0),(231,0),(87,0),(3,0),(5323504600213,0),(7,0),(3,0),(11,0),(5,0),(3,0),(8095895340049,0),(13,0),(3,0),(5,0),(1205116201433,0),(3,0),(16510720913581,0),(17,0),(3,0),(7,0),(11268571503029,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(11,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1224 : safe 137715409293 137264025600 1 521 45 :=
  scan_sound 137715409293 137264025600 1 521 [(87,0),(23203737340877,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(17574101856731,0),(3,0),(5,0),(1596220910693,0),(3,0),(19,0),(7,0),(3,0),(5927154327403,0),(13,0),(3,0),(17258608278517,0),(5,0),(3,0),(23429362585159,0),(33,0),(3,0),(5,0),(51,0),(3,0),(7,0),(11,0),(3,0),(147,0),(19,0),(3,0),(33,0),(5,0),(3,0),(4475778905929,0),(21,0),(3,0),(5,0),(19525029035153,0),(3,0)] (by decide)
private lemma entry1225 : barrier 137715409293 137264025600 1 := block (n:=285) (join (join entry1219 (join entry1220 entry1221)) (join entry1222 (join entry1223 entry1224))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1226 : safe 137715409293 137264025600 2 41 48 :=
  scan_sound 137715409293 137264025600 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1227 : safe 137715409293 137264025600 2 137 48 :=
  scan_sound 137715409293 137264025600 2 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1228 : safe 137715409293 137264025600 2 233 48 :=
  scan_sound 137715409293 137264025600 2 233 [(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(2161563702471479,0),(3,0),(855599435547551,0),(2333368987013759,0),(3,0),(21,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1229 : safe 137715409293 137264025600 2 329 48 :=
  scan_sound 137715409293 137264025600 2 329 [(7,0),(21,0),(3,0),(5,0),(4975618795835759,0),(3,0),(11,0),(7,0),(3,0),(21,0),(3452390043219671,0),(3,0),(2457170575627919,0),(5,0),(3,0),(777,0),(19,0),(3,0),(5,0),(191964481862639,0),(3,0),(7,0),(147,0),(3,0),(13,0),(6329418146830631,0),(3,0),(2421463050156239,0),(5,0),(3,0),(21,0),(17,0),(3,0),(5,0),(1817004319617719,0),(3,0),(21,0),(13,0),(3,0),(11,0),(1118234079542591,0),(3,0),(7,0),(5,0),(3,0),(732166648989911,0),(8028335028579431,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1230 : safe 137715409293 137264025600 2 425 48 :=
  scan_sound 137715409293 137264025600 2 425 [(5,0),(7,0),(3,0),(21,0),(111,0),(3,0),(19,0),(1891698996603551,0),(3,0),(21,0),(5,0),(3,0),(2453487847221071,0),(11,0),(3,0),(5,0),(21,0),(3,0),(4496569657252151,0),(1187636375277359,0),(3,0),(9708113268270839,0),(7,0),(3,0),(11,0),(5,0),(3,0),(10050341753378831,0),(13,0),(3,0),(5,0),(21,0),(3,0),(111,0),(17,0),(3,0),(7,0),(21,0),(3,0),(3141165263769119,0),(5,0),(3,0),(7529377980442391,0),(7,0),(3,0),(5,0),(11,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1231 : safe 137715409293 137264025600 2 521 45 :=
  scan_sound 137715409293 137264025600 2 521 [(6872101497894431,0),(1747201599064199,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(21,0),(3,0),(5,0),(7372459922959319,0),(3,0),(19,0),(7,0),(3,0),(147,0),(13,0),(3,0),(7152958583759159,0),(5,0),(3,0),(147,0),(21,0),(3,0),(5,0),(2835163839723599,0),(3,0),(7,0),(11,0),(3,0),(661594564644359,0),(19,0),(3,0),(2908828481332079,0),(5,0),(3,0),(21,0),(2707264319163071,0),(3,0),(5,0),(10663672774686479,0),(3,0)] (by decide)
private lemma entry1232 : barrier 137715409293 137264025600 2 := block (n:=285) (join (join entry1226 (join entry1227 entry1228)) (join entry1229 (join entry1230 entry1231))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1233 : safe 137715409293 137264025600 3 41 48 :=
  scan_sound 137715409293 137264025600 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1234 : safe 137715409293 137264025600 3 137 48 :=
  scan_sound 137715409293 137264025600 3 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1235 : safe 137715409293 137264025600 3 233 30 :=
  scan_sound 137715409293 137264025600 3 233 [(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0)] (by decide)
private lemma entry1236 : barrier 137715409293 137264025600 3 := block (n:=126) (join entry1233 (join entry1234 entry1235)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1237 : safe 137715409293 137264025600 4 41 27 :=
  scan_sound 137715409293 137264025600 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0)] (by decide)
private lemma entry1238 : barrier 137715409293 137264025600 4 := block (n:=27) entry1237 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1239 : safe 137715409293 137264025600 5 41 2 :=
  scan_sound 137715409293 137264025600 5 41 [(0,0),(0,0)] (by decide)
private lemma entry1240 : barrier 137715409293 137264025600 5 := block (n:=2) entry1239 (by decide)
private lemma entry1241 : barrier 137715409293 137264025600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry1242 : barrier 137715409293 137264025600 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry1243 : certified 137715409293 137264025600 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry1225
  · exact entry1232
  · exact entry1236
  · exact entry1238
  · exact entry1240
  · exact entry1241
  · exact entry1242

private lemma entry1244 : certified 3722038089 3612211200 [37] := branch (tc entry1243 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 10509702528359 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry1245 : certified 107939104581 104758272000 [37] := branch (tc (fun _=>quick 517116993499 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 973361339122771 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry1246 : certified 3130234032849 3037994035200 [37] := branch (tc (fun _=>quick 18642625478231 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 3182264658193199 0 (by decide)) (ce (by decide)))))

private lemma entry1247 : certified 90776786952621 88101831168000 [37] := branch (tc (fun _=>quick 137700157236739 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1248 : certified 2632526821626009 2554953108019200 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1249 : certified 4425729 4147200 [29, 37] := branch (tc entry1218 (tc entry1244 (tc entry1245 (tc entry1246 (tc entry1247 (tc entry1248 (ce (by decide))))))))

private lemma entry1250 : certified 2951961243 2866752000 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))))))

private lemma entry1251 : certified 85606876047 83231366400 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry1252 : certified 2482599405363 2413805184000 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry1253 : certified 71995382755527 70000445894400 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry1254 : certified 2087866099910283 2030013026496000 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1255 : certified 101791767 95558400 [29, 37] := branch (tc entry1250 (tc entry1251 (tc entry1252 (tc entry1253 (tc entry1254 (ce (by decide)))))))

private lemma entry1256 : certified 67895108589 65940480000 [37] := branch (tc (fun _=>quick 374590331971 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 1009904301444859 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry1257 : certified 1968958149081 1914471936000 [37] := branch (tc (fun _=>quick 8031279275999 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 22547029470433271 0 (by decide)) (ce (by decide)))))

private lemma entry1258 : certified 57099786323349 55521884160000 [37] := branch (tc (fun _=>quick 327157694469931 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1259 : certified 1655893803377121 1610136838656000 [37] := branch (tc (fun _=>quick 1820147813835239 0 (by decide)) (ce (by decide)))

private lemma entry1260 : certified 2341210641 2198016000 [29, 37] := branch (tc entry1256 (tc entry1257 (tc entry1258 (tc entry1259 (ce (by decide))))))

private lemma entry1261 : certified 1561587497547 1516636224000 [37] := branch (tc (fun _=>quick 4691149367477 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 16317122172076733 0 (by decide)) (ce (by decide)))))

private lemma entry1262 : certified 45286037428863 44033005036800 [37] := branch (tc (fun _=>quick 230535900763513 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1263 : certified 1313295085437027 1277007700608000 [37] := branch (tc (fun _=>quick 1339296953833997 0 (by decide)) (ce (by decide)))

private lemma entry1264 : certified 53847844743 50554540800 [29, 37] := branch (tc entry1261 (tc entry1262 (tc entry1263 (ce (by decide)))))

private lemma entry1265 : certified 35916512443581 34882638336000 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry1266 : certified 1041578860863849 1012759266355200 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1267 : certified 1238500429089 1162754611200 [29, 37] := branch (tc entry1265 (tc entry1266 (ce (by decide))))

private lemma entry1268 : certified 826079786202363 802300686912000 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1269 : certified 28485509869047 26743356230400 [29, 37] := branch (tc entry1268 (ce (by decide)))

private lemma entry1270 : certified 192423 172800 [23, 29, 37] := branch (tc entry1249 (tc entry1255 (tc entry1260 (tc entry1264 (tc entry1267 (tc entry1269 (ce (by decide))))))))

private lemma entry1271 : certified 2181884397 2121984000 [37] := branch (tc (fun _=>quick 13823234627 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 32845394937083 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry1272 : certified 63274647513 61608268800 [37] := branch (tc (fun _=>quick 180562372063 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1273 : certified 1834964777877 1786710528000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1274 : certified 53213978558433 51814676044800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1275 : certified 1543205378194557 1502625676032000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1276 : certified 75237393 70732800 [29, 37] := branch (tc entry1271 (tc entry1272 (tc entry1273 (tc entry1274 (tc entry1275 (ce (by decide)))))))

private lemma entry1277 : certified 50183341131 48894048000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1278 : certified 1455316892799 1419557193600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1279 : certified 42204189891171 41168788416000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1280 : certified 1223921506843959 1193896493865600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1281 : certified 1730460039 1629801600 [29, 37] := branch (tc entry1277 (tc entry1278 (tc entry1279 (tc entry1280 (ce (by decide))))))

private lemma entry1282 : certified 1154216846013 1124651520000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1283 : certified 33472288534377 32652382464000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1284 : certified 970696367496933 946956579840000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1285 : certified 39800580897 37488384000 [29, 37] := branch (tc entry1282 (tc entry1283 (tc entry1284 (ce (by decide)))))

private lemma entry1286 : certified 26546987458299 25867073376000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1287 : certified 769862636290671 751007363683200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1288 : certified 915413360631 862235779200 [29, 37] := branch (tc entry1286 (tc entry1287 (ce (by decide))))

private lemma entry1289 : certified 610580711540877 594942776064000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1290 : certified 21054507294513 19831425868800 [29, 37] := branch (tc entry1289 (ce (by decide)))

private lemma entry1291 : certified 14043356365440171 13683683937888000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1292 : certified 484253667773799 456122797929600 [29, 37] := branch (tc entry1291 (ce (by decide)))

private lemma entry1293 : certified 3271191 2947200 [23, 29, 37] := branch (tc entry1276 (tc entry1281 (tc entry1285 (tc entry1288 (tc entry1290 (tc entry1292 (ce (by decide))))))))

private lemma entry1294 : certified 37092034749 36080640000 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 957 0 (by decide)) (ce (by decide))))))

private lemma entry1295 : certified 1075669007721 1047541248000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1296 : certified 31194401223909 30379898880000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1297 : certified 904637635493361 881018270208000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1298 : certified 1279035681 1202688000 [29, 37] := branch (tc entry1294 (tc entry1295 (tc entry1296 (tc entry1297 (ce (by decide))))))

private lemma entry1299 : certified 853116799227 831358080000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1300 : certified 24740387177583 24137096256000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1301 : certified 717471228149907 700003503360000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1302 : certified 29417820663 27711936000 [29, 37] := branch (tc entry1299 (tc entry1300 (tc entry1301 (ce (by decide)))))

private lemma entry1303 : certified 19621686382221 19122739200000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1304 : certified 569028905084409 555196861440000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1305 : certified 676609875249 637424640000 [29, 37] := branch (tc entry1303 (tc entry1304 (ce (by decide))))

private lemma entry1306 : certified 451298786791083 439824504960000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1307 : certified 13087664816941407 12769571460672000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1308 : certified 15562027130727 14660816832000 [29, 37] := branch (tc entry1306 (tc entry1307 (ce (by decide))))

private lemma entry1309 : certified 10379872096194909 10115965117440000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1310 : certified 357926624006721 337198837248000 [29, 37] := branch (tc entry1309 (ce (by decide)))

private lemma entry1311 : certified 55610247 50112000 [23, 29, 37] := branch (tc entry1298 (tc entry1302 (tc entry1305 (tc entry1308 (tc entry1310 (ce (by decide)))))))

private lemma entry1312 : certified 630564590733 613377792000 [37] := branch (tc (fun _=>quick 7431790895843 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 1477654185211547 0 (by decide)) (ce (by decide)))))

private lemma entry1313 : certified 18286373131257 17808401894400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1314 : certified 530304820806453 516464100864000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1315 : certified 15378839803387137 14977479370982400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1316 : certified 21743606577 20445926400 [29, 37] := branch (tc entry1312 (tc entry1313 (tc entry1314 (tc entry1315 (ce (by decide))))))

private lemma entry1317 : certified 14502985586859 14133246624000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1318 : certified 420586582018911 410335260316800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1319 : certified 12197010878548419 11900193657408000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1320 : certified 500102951271 471108220800 [29, 37] := branch (tc entry1317 (tc entry1318 (tc entry1319 (ce (by decide)))))

private lemma entry1321 : certified 333568668497757 325090229760000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1322 : certified 9673491386434953 9438453004032000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1323 : certified 11502367879233 10836340992000 [29, 37] := branch (tc entry1321 (tc entry1322 (ce (by decide))))

private lemma entry1324 : certified 7672079375448411 7477100841888000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1325 : certified 264554461222359 249236694729600 [29, 37] := branch (tc entry1324 (ce (by decide)))

private lemma entry1326 : certified 945374199 851913600 [23, 29, 37] := branch (tc entry1316 (tc entry1320 (tc entry1323 (tc entry1325 (ce (by decide))))))

private lemma entry1327 : certified 10719598042461 10427429376000 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry1328 : certified 310868343231369 302743032883200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1329 : certified 9015181953709701 8779895534592000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1330 : certified 369641311809 347580979200 [29, 37] := branch (tc entry1327 (tc entry1328 (tc entry1329 (ce (by decide)))))

private lemma entry1331 : certified 246550754976603 240265351872000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1332 : certified 7149971894321487 6975704049350400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1333 : certified 8501750171607 8008845062400 [29, 37] := branch (tc entry1331 (tc entry1332 (ce (by decide))))

private lemma entry1334 : certified 5670667364461869 5526537569280000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1335 : certified 195540253946961 184217918976000 [29, 37] := branch (tc entry1334 (ce (by decide)))

private lemma entry1336 : certified 16071361383 14482540800 [23, 29, 37] := branch (tc entry1330 (tc entry1333 (tc entry1335 (ce (by decide)))))

private lemma entry1337 : certified 182233166721837 177266306304000 [37] := branch (tc (fun _=>quick 1031283522752387 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1338 : certified 5284761834933273 5146631759692800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1339 : certified 6283902300753 5908876876800 [29, 37] := branch (tc entry1337 (tc entry1338 (ce (by decide))))

private lemma entry1340 : certified 4191362834602251 4084511141088000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1341 : certified 144529752917319 136150371369600 [29, 37] := branch (tc entry1340 (ce (by decide)))

private lemma entry1342 : certified 273213143511 246203203200 [23, 29, 37] := branch (tc entry1339 (tc entry1341 (ce (by decide))))

private lemma entry1343 : certified 3097963834271229 3013527214080000 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1344 : certified 106826339112801 100450907136000 [29, 37] := branch (tc entry1343 (ce (by decide)))

private lemma entry1345 : certified 4644623439687 4185454464000 [23, 29, 37] := branch (tc entry1344 (ce (by decide)))

private lemma entry1346 : certified 11319 9600 [17, 23, 29, 37] := branch (tc entry1270 (tc entry1293 (tc entry1311 (tc entry1326 (tc entry1336 (tc entry1342 (tc entry1345 (ce (by decide)))))))))

private lemma entry1347 : certified 1411807551 1378944000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))))

private lemma entry1348 : certified 40942418979 40035340800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1349 : certified 1187330150391 1161070848000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1350 : certified 34432574361339 33671100556800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1351 : certified 998544656478831 976461962112000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1352 : certified 48683019 45964800 [29, 37] := branch (tc entry1347 (tc entry1348 (tc entry1349 (tc entry1350 (tc entry1351 (ce (by decide)))))))

private lemma entry1353 : certified 32471573673 31773168000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1354 : certified 941675636517 922480977600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1355 : certified 27308593458993 26753007456000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1356 : certified 791949210310797 775838275329600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1357 : certified 1119709437 1059105600 [29, 37] := branch (tc entry1353 (tc entry1354 (tc entry1355 (tc entry1356 (ce (by decide))))))

private lemma entry1358 : certified 746846194479 730840320000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1359 : certified 21658539639891 21218730624000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1360 : certified 628097649556839 615367549440000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1361 : certified 25753317051 24361344000 [29, 37] := branch (tc entry1358 (tc entry1359 (tc entry1360 (ce (by decide)))))

private lemma entry1362 : certified 17177462473017 16809384816000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1363 : certified 498146411717493 488032472491200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1364 : certified 14446245939807297 14153502015072000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1365 : certified 592326292173 560312827200 [29, 37] := branch (tc entry1362 (tc entry1363 (tc entry1364 (ce (by decide)))))

private lemma entry1366 : certified 395081636879391 386615908224000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1367 : certified 11457367469502339 11224748535436800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1368 : certified 13623504719979 12887196940800 [29, 37] := branch (tc entry1366 (tc entry1367 (ce (by decide))))

private lemma entry1369 : certified 9086877648225993 8892165946608000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1370 : certified 313340608559517 296405531553600 [29, 37] := branch (tc entry1369 (ce (by decide)))

private lemma entry1371 : certified 2116653 1915200 [23, 29, 37] := branch (tc entry1352 (tc entry1357 (tc entry1361 (tc entry1365 (tc entry1368 (tc entry1370 (ce (by decide))))))))

private lemma entry1372 : certified 24000728367 23518656000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1373 : certified 696021122643 682824979200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1374 : certified 20184612556647 19802708352000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1375 : certified 585353764142763 574279326163200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1376 : certified 827611323 783955200 [29, 37] := branch (tc entry1372 (tc entry1373 (tc entry1374 (tc entry1375 (ce (by decide))))))

private lemma entry1377 : certified 552016752441 541909032000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1378 : certified 16008485820789 15733425562400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1379 : certified 464246088802881 456287404944000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1380 : certified 13463136575283549 13232352807010400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1381 : certified 19035060429 18063634400 [29, 37] := branch (tc entry1377 (tc entry1378 (tc entry1379 (tc entry1380 (ce (by decide))))))

private lemma entry1382 : certified 12696385306143 12464887680000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1383 : certified 368195173878147 361897238976000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1384 : certified 10677660042466263 10495435426560000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1385 : certified 437806389867 415496256000 [29, 37] := branch (tc entry1382 (tc entry1383 (tc entry1384 (ce (by decide)))))

private lemma entry1386 : certified 292016862041289 286693396584000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1387 : certified 8468488999197381 8323664947488800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1388 : certified 10069546966941 9556446552800 [29, 37] := branch (tc entry1386 (tc entry1387 (ce (by decide))))

private lemma entry1389 : certified 6716387826949647 6593949101376000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1390 : certified 231599580239643 219798303379200 [29, 37] := branch (tc entry1389 (ce (by decide)))

private lemma entry1391 : certified 35983101 32664800 [23, 29, 37] := branch (tc entry1376 (tc entry1381 (tc entry1385 (tc entry1388 (tc entry1390 (ce (by decide)))))))

private lemma entry1392 : certified 408012382239 399893760000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1393 : certified 11832359084931 11610248832000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1394 : certified 343138413462999 336710545920000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1395 : certified 9951013990426971 9764619161472000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1396 : certified 14069392491 13329792000 [29, 37] := branch (tc entry1392 (tc entry1393 (tc entry1394 (tc entry1395 (ce (by decide))))))

private lemma entry1397 : certified 9384284791497 9214218720000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1398 : certified 272144258953413 267519483504000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1399 : certified 7892183509648977 7758372162240000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1400 : certified 323596027293 307140624000 [29, 37] := branch (tc entry1397 (tc entry1398 (tc entry1399 (ce (by decide)))))

private lemma entry1401 : certified 215838550204431 211943692800000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1402 : certified 6259317955928499 6153431880960000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1403 : certified 7442708627739 7064789760000 [29, 37] := branch (tc entry1401 (tc entry1402 (ce (by decide))))

private lemma entry1404 : certified 4964286654701913 4874721596640000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1405 : certified 171182298437997 162490719888000 [29, 37] := branch (tc entry1404 (ce (by decide)))

private lemma entry1406 : certified 611712717 555408000 [23, 29, 37] := branch (tc entry1396 (tc entry1400 (tc entry1403 (tc entry1405 (ce (by decide))))))

private lemma entry1407 : certified 6936210498063 6798270528000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1408 : certified 201150104443827 197376454329600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1409 : certified 5833353028870983 5724143784576000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1410 : certified 239179672347 226609017600 [29, 37] := branch (tc entry1407 (tc entry1408 (tc entry1409 (ce (by decide)))))

private lemma entry1411 : certified 159532841455449 156643483416000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1412 : certified 4626452402208021 4547882468511200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1413 : certified 5501132463981 5221449447200 [29, 37] := branch (tc entry1411 (tc entry1412 (ce (by decide))))

private lemma entry1414 : certified 3669255353475327 3603083379840000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1415 : certified 126526046671563 120102779328000 [29, 37] := branch (tc entry1414 (ce (by decide)))

private lemma entry1416 : certified 10399116189 9442042400 [23, 29, 37] := branch (tc entry1410 (tc entry1413 (tc entry1415 (ce (by decide)))))

private lemma entry1417 : certified 117915578467071 115570675584000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1418 : certified 3419551775545059 3355401947788800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1419 : certified 4066054429899 3852355852800 [29, 37] := branch (tc entry1417 (tc entry1418 (ce (by decide))))

private lemma entry1420 : certified 2712058304742633 2662940983248000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1421 : certified 93519251887677 88764699441600 [29, 37] := branch (tc entry1420 (ce (by decide)))

private lemma entry1422 : certified 176784975213 160514827200 [23, 29, 37] := branch (tc entry1419 (tc entry1421 (ce (by decide))))

private lemma entry1423 : certified 2004564833940207 1964701561536000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1424 : certified 69122925308283 65490052051200 [29, 37] := branch (tc entry1423 (ce (by decide)))

private lemma entry1425 : certified 3005344578621 2728752168800 [23, 29, 37] := branch (tc entry1424 (ce (by decide)))

private lemma entry1426 : certified 124509 106400 [17, 23, 29, 37] := branch (tc entry1371 (tc entry1391 (tc entry1406 (tc entry1416 (tc entry1422 (tc entry1425 (ce (by decide))))))))

private lemma entry1427 : certified 15529883061 15178752000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1428 : certified 450366608769 440689766400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1429 : certified 13060631654301 12780509184000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1430 : certified 378758317974729 370635272294400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1431 : certified 10983991221267141 10748423402496000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1432 : certified 535513209 505958400 [29, 37] := branch (tc entry1427 (tc entry1428 (tc entry1429 (tc entry1430 (tc entry1431 (ce (by decide)))))))

private lemma entry1433 : certified 357187310403 349743744000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1434 : certified 10358432001687 10154226700800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1435 : certified 300394528048923 294484232448000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1436 : certified 8711441313418767 8540054399116800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1437 : certified 12316803807 11658124800 [29, 37] := branch (tc entry1433 (tc entry1434 (tc entry1435 (tc entry1436 (ce (by decide))))))

private lemma entry1438 : certified 8215308139269 8044738560000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1439 : certified 238243936038801 233565576192000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1440 : certified 6909074145125229 6773669867520000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1441 : certified 283286487561 268157952000 [29, 37] := branch (tc entry1438 (tc entry1439 (tc entry1440 (ce (by decide)))))

private lemma entry1442 : certified 188952087203187 185029619328000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1443 : certified 5479610528892423 5372026614489600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1444 : certified 6515589213903 6167653977600 [29, 37] := branch (tc entry1442 (tc entry1443 (ce (by decide))))

private lemma entry1445 : certified 4345898005673301 4255681876992000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1446 : certified 149858551919769 141856062566400 [29, 37] := branch (tc entry1445 (ce (by decide)))

private lemma entry1447 : certified 23283183 21081600 [23, 29, 37] := branch (tc entry1432 (tc entry1437 (tc entry1441 (tc entry1444 (tc entry1446 (ce (by decide)))))))

private lemma entry1448 : certified 264008012037 258882048000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1449 : certified 7656232349073 7516208793600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1450 : certified 222030738123117 217978684416000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1451 : certified 6438891405570393 6321390477465600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1452 : certified 9103724553 8629401600 [29, 37] := branch (tc entry1448 (tc entry1449 (tc entry1450 (tc entry1451 (ce (by decide))))))

private lemma entry1453 : certified 6072184276851 5965073856000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1454 : certified 176093344028679 173185977619200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1455 : certified 5106706976831691 5022592186752000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1456 : certified 209385664719 198835795200 [29, 37] := branch (tc entry1453 (tc entry1454 (tc entry1455 (ce (by decide)))))

private lemma entry1457 : certified 139660238367573 137207485440000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1458 : certified 4050146912659617 3983590660608000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1459 : certified 4815870288537 4573582848000 [29, 37] := branch (tc entry1457 (tc entry1458 (ce (by decide))))

private lemma entry1460 : certified 3212185482454179 3155782951872000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1461 : certified 110765016636351 105192765062400 [29, 37] := branch (tc entry1460 (ce (by decide)))

private lemma entry1462 : certified 395814111 359558400 [23, 29, 37] := branch (tc entry1452 (tc entry1456 (tc entry1459 (tc entry1461 (ce (by decide))))))

private lemma entry1463 : certified 4488136204629 4401838080000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1464 : certified 130155949934241 127800032256000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1465 : certified 3774522548092989 3706347663360000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1466 : certified 154763317401 146727936000 [29, 37] := branch (tc entry1463 (tc entry1464 (tc entry1465 (ce (by decide)))))

private lemma entry1467 : certified 103227132706467 101425685760000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1468 : certified 2993586848487543 2944725743232000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1469 : certified 3559556300223 3380856192000 [29, 37] := branch (tc entry1467 (tc entry1468 (ce (by decide))))

private lemma entry1470 : certified 2374224052248741 2332974182400000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1471 : certified 81869794905129 77765806080000 [29, 37] := branch (tc entry1470 (ce (by decide)))

private lemma entry1472 : certified 6728839887 6113664000 [23, 29, 37] := branch (tc entry1466 (tc entry1469 (tc entry1471 (ce (by decide)))))

private lemma entry1473 : certified 76298315478693 74832090624000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1474 : certified 2212651148882097 2172625031116800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1475 : certified 2630976395817 2494403020800 [29, 37] := branch (tc entry1473 (tc entry1474 (ce (by decide))))

private lemma entry1476 : certified 1754861256009939 1724256088128000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1477 : certified 60512457103791 57475202937600 [29, 37] := branch (tc entry1476 (ce (by decide)))

private lemma entry1478 : certified 114390278079 103933459200 [23, 29, 37] := branch (tc entry1475 (tc entry1477 (ce (by decide))))

private lemma entry1479 : certified 1297071363137781 1272146383872000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1480 : certified 44726598728889 42404879462400 [29, 37] := branch (tc entry1479 (ce (by decide)))

private lemma entry1481 : certified 1944634727343 1766869977600 [23, 29, 37] := branch (tc entry1480 (ce (by decide)))

private lemma entry1482 : certified 1369599 1171200 [17, 23, 29, 37] := branch (tc entry1447 (tc entry1462 (tc entry1472 (tc entry1478 (tc entry1481 (ce (by decide)))))))

private lemma entry1483 : certified 170828713671 166976640000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1484 : certified 4954032696459 4847888448000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1485 : certified 143666948197311 140594330880000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1486 : certified 4166341497722019 4077241161408000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1487 : certified 5890645299 5565888000 [29, 37] := branch (tc entry1483 (tc entry1484 (tc entry1485 (tc entry1486 (ce (by decide))))))

private lemma entry1488 : certified 3929060414433 3847420080000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1489 : certified 113942752018557 111703429656000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1490 : certified 3304339808538153 3239527707360000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1491 : certified 135484841877 128247336000 [29, 37] := branch (tc entry1488 (tc entry1489 (tc entry1490 (ce (by decide)))))

private lemma entry1492 : certified 90368389531959 88497619200000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1493 : certified 2620683296426811 2569380877440000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1494 : certified 3116151363171 2949920640000 [29, 37] := branch (tc entry1492 (tc entry1493 (ce (by decide))))

private lemma entry1495 : certified 2078472959235057 2035452198960000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1496 : certified 71671481352933 67848406632000 [29, 37] := branch (tc entry1495 (ce (by decide)))

private lemma entry1497 : certified 256115013 231912000 [23, 29, 37] := branch (tc entry1487 (tc entry1491 (tc entry1494 (tc entry1496 (ce (by decide))))))

private lemma entry1498 : certified 2904088132407 2847879360000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1499 : certified 84218555839803 82683430752000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1500 : certified 2442338119354287 2397914421120000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1501 : certified 100140970083 94929312000 [29, 37] := branch (tc entry1498 (tc entry1499 (tc entry1500 (ce (by decide)))))

private lemma entry1502 : certified 66794027045361 65619886920000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1503 : certified 1937026784315469 1905164050244000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1504 : certified 2303242311909 2187329564000 [29, 37] := branch (tc entry1502 (tc entry1503 (ce (by decide))))

private lemma entry1505 : certified 1536262622043303 1509376060800000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1506 : certified 52974573173907 50312535360000 [29, 37] := branch (tc entry1505 (ce (by decide)))

private lemma entry1507 : certified 4353955221 3955388000 [23, 29, 37] := branch (tc entry1501 (tc entry1504 (tc entry1506 (ce (by decide)))))

private lemma entry1508 : certified 49369498250919 48423225600000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1509 : certified 1431715449276651 1405887649920000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1510 : certified 1702396491411 1614107520000 [29, 37] := branch (tc entry1508 (tc entry1509 (ce (by decide))))

private lemma entry1511 : certified 1135498459771137 1115751823200000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1512 : certified 39155119302453 37191727440000 [29, 37] := branch (tc entry1511 (ce (by decide)))

private lemma entry1513 : certified 74017238757 67254480000 [23, 29, 37] := branch (tc entry1510 (tc entry1512 (ce (by decide))))

private lemma entry1514 : certified 839281470265623 823204111680000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1515 : certified 28940740353987 27440137056000 [29, 37] := branch (tc entry1514 (ce (by decide)))

private lemma entry1516 : certified 1258293058869 1143339044000 [23, 29, 37] := branch (tc entry1515 (ce (by decide)))

private lemma entry1517 : certified 14267784994515591 13994479175040000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1518 : certified 491992586017779 466482639168000 [29, 37] := branch (tc entry1517 (ce (by decide)))

private lemma entry1519 : certified 21390982000773 19436776632000 [23, 29, 37] := branch (tc entry1518 (ce (by decide)))

private lemma entry1520 : certified 15065589 12884000 [17, 23, 29, 37] := branch (tc entry1497 (tc entry1507 (tc entry1513 (tc entry1516 (tc entry1519 (ce (by decide)))))))

private lemma entry1521 : certified 1879115850381 1836753408000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1522 : certified 54494359661049 53327073945600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1523 : certified 1580336430170421 1546546369536000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1524 : certified 64797098289 61225113600 [29, 37] := branch (tc entry1521 (tc entry1522 (tc entry1523 (ce (by decide)))))

private lemma entry1525 : certified 43219664558763 42321859776000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1526 : certified 1253370272204127 1228744662163200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1527 : certified 1490333260647 1410728659200 [29, 37] := branch (tc entry1525 (tc entry1526 (ce (by decide))))

private lemma entry1528 : certified 994052284851549 973479306240000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1529 : certified 34277664994881 32449310208000 [29, 37] := branch (tc entry1528 (ce (by decide)))

private lemma entry1530 : certified 2817265143 2551046400 [23, 29, 37] := branch (tc entry1524 (tc entry1527 (tc entry1529 (ce (by decide)))))

private lemma entry1531 : certified 31944969456477 31326849792000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1532 : certified 926404114237833 909522872294400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1533 : certified 1101550670913 1044228326400 [29, 37] := branch (tc entry1531 (tc entry1532 (ce (by decide))))

private lemma entry1534 : certified 734734297498971 721822830624000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1535 : certified 25335665430999 24060761020800 [29, 37] := branch (tc entry1534 (ce (by decide)))

private lemma entry1536 : certified 47893507431 43509513600 [23, 29, 37] := branch (tc entry1533 (tc entry1535 (ce (by decide))))

private lemma entry1537 : certified 543064480760109 532658488320000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1538 : certified 15748869942043161 15464851444224000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1539 : certified 18726361405521 17755282944000 [29, 37] := branch (tc entry1537 (tc entry1538 (ce (by decide))))

private lemma entry1540 : certified 12490483057482507 12273339335040000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1541 : certified 430706312326983 409111311168000 [29, 37] := branch (tc entry1540 (ce (by decide)))

private lemma entry1542 : certified 814189626327 739803456000 [23, 29, 37] := branch (tc entry1539 (tc entry1541 (ce (by decide))))

private lemma entry1543 : certified 9232096172921853 9055296343296000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1544 : certified 318348143893857 301843211443200 [29, 37] := branch (tc entry1543 (ce (by decide)))

private lemma entry1545 : certified 13841223647559 12576800476800 [23, 29, 37] := branch (tc entry1544 (ce (by decide)))

private lemma entry1546 : certified 165721479 141724800 [17, 23, 29, 37] := branch (tc entry1530 (tc entry1536 (tc entry1542 (tc entry1545 (ce (by decide))))))

private lemma entry1547 : certified 20670274354191 20204297856000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1548 : certified 599437956271539 586598114419200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1549 : certified 712768081179 673476595200 [29, 37] := branch (tc entry1547 (tc entry1548 (ce (by decide))))

private lemma entry1550 : certified 475416310146393 465540696432000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1551 : certified 13787072994245397 13516198219742400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1552 : certified 16393665867117 15518023214400 [29, 37] := branch (tc entry1550 (tc entry1551 (ce (by decide))))

private lemma entry1553 : certified 10934575133367039 10708277863680000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1554 : certified 377054314943691 356942595456000 [29, 37] := branch (tc entry1553 (ce (by decide)))

private lemma entry1555 : certified 30989916573 28061524800 [23, 29, 37] := branch (tc entry1549 (tc entry1552 (tc entry1554 (ce (by decide)))))

private lemma entry1556 : certified 351394664021247 344595524544000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1557 : certified 10190445256616163 10004756729260800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1558 : certified 12117057380043 11486517484800 [29, 37] := branch (tc entry1556 (tc entry1557 (ce (by decide))))

private lemma entry1559 : certified 8082077272488681 7940055211368000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1560 : certified 278692319740989 264668507045600 [29, 37] := branch (tc entry1559 (ce (by decide)))

private lemma entry1561 : certified 526828581741 478604895200 [23, 29, 37] := branch (tc entry1558 (tc entry1560 (ce (by decide))))

private lemma entry1562 : certified 5973709288361199 5859246378240000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1563 : certified 205989975460731 195308212608000 [29, 37] := branch (tc entry1562 (ce (by decide)))

private lemma entry1564 : certified 8956085889597 8137842192000 [23, 29, 37] := branch (tc entry1563 (ce (by decide)))

private lemma entry1565 : certified 1822936269 1558973600 [17, 23, 29, 37] := branch (tc entry1555 (tc entry1561 (tc entry1564 (ce (by decide)))))

private lemma entry1566 : certified 227373017896101 222247286784000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1567 : certified 6593817518986929 6452579559628800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1568 : certified 7840448892969 7408242892800 [29, 37] := branch (tc entry1566 (tc entry1567 (ce (by decide))))

private lemma entry1569 : certified 5229579411610323 5120947899648000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1570 : certified 180330324538287 170698263321600 [29, 37] := branch (tc entry1569 (ce (by decide)))

private lemma entry1571 : certified 340889082303 308676787200 [23, 29, 37] := branch (tc entry1568 (tc entry1570 (ce (by decide))))

private lemma entry1572 : certified 3865341304233717 3790550946816000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1573 : certified 133287631180473 126351698227200 [29, 37] := branch (tc entry1572 (ce (by decide)))

private lemma entry1574 : certified 5795114399151 5264654092800 [23, 29, 37] := branch (tc entry1573 (ce (by decide)))

private lemma entry1575 : certified 20052298959 17148710400 [17, 23, 29, 37] := branch (tc entry1571 (tc entry1574 (ce (by decide))))

private lemma entry1576 : certified 2501103196857111 2444720164992000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1577 : certified 86244937822659 81490672166400 [29, 37] := branch (tc entry1576 (ce (by decide)))

private lemma entry1578 : certified 3749779905333 3395444673600 [23, 29, 37] := branch (tc entry1577 (ce (by decide)))

private lemma entry1579 : certified 220575288549 188635815200 [17, 23, 29, 37] := branch (tc entry1578 (ce (by decide)))

private lemma entry1580 : certified 1029 800 [11, 17, 23, 29, 37] := branch (tc entry1346 (tc entry1426 (tc entry1482 (tc entry1520 (tc entry1546 (tc entry1565 (tc entry1575 (tc entry1579 (ce (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1581 : safe 33241650519 33106475520 1 41 48 :=
  scan_sound 33241650519 33106475520 1 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1582 : safe 33241650519 33106475520 1 137 48 :=
  scan_sound 33241650519 33106475520 1 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1583 : safe 33241650519 33106475520 1 233 48 :=
  scan_sound 33241650519 33106475520 1 233 [(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(21,0),(11,0),(3,0),(1786862059061,0),(7,0),(3,0),(33,0),(5,0),(3,0),(2521643881673,0),(51,0),(3,0),(5,0),(2389695069601,0),(3,0),(249666366077,0),(624902416879,0),(3,0),(7,0),(17,0),(3,0),(147,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(231,0),(3,0),(2627984528627,0),(2916871893469,0),(3,0),(3382615971161,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1584 : safe 33241650519 33106475520 1 329 48 :=
  scan_sound 33241650519 33106475520 1 329 [(7,0),(1439259137407,0),(3,0),(5,0),(727534568101,0),(3,0),(11,0),(7,0),(3,0),(87,0),(21,0),(3,0),(2722525510229,0),(5,0),(3,0),(1206137104643,0),(19,0),(3,0),(5,0),(69,0),(3,0),(7,0),(561,0),(3,0),(13,0),(3427621689103,0),(3,0),(2966539844939,0),(5,0),(3,0),(2758229800433,0),(17,0),(3,0),(5,0),(59467365961,0),(3,0),(966371379557,0),(13,0),(3,0),(11,0),(4267614340093,0),(3,0),(7,0),(5,0),(3,0),(21,0),(3604944687697,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1585 : safe 33241650519 33106475520 1 425 34 :=
  scan_sound 33241650519 33106475520 1 425 [(5,0),(7,0),(3,0),(3049107129947,0),(21,0),(3,0),(19,0),(33,0),(3,0),(111,0),(5,0),(3,0),(1658944810613,0),(11,0),(3,0),(5,0),(4574810923021,0),(3,0),(231,0),(87,0),(3,0),(1060761928151,0),(7,0),(3,0),(11,0),(5,0),(3,0),(1542603453803,0),(13,0),(3,0),(5,0),(913052771971,0),(3,0),(136141754207,0)] (by decide)
private lemma entry1586 : barrier 33241650519 33106475520 1 := block (n:=226) (join (join entry1581 entry1582) (join entry1583 (join entry1584 entry1585))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1587 : safe 33241650519 33106475520 2 41 48 :=
  scan_sound 33241650519 33106475520 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1588 : safe 33241650519 33106475520 2 137 48 :=
  scan_sound 33241650519 33106475520 2 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1589 : safe 33241650519 33106475520 2 233 48 :=
  scan_sound 33241650519 33106475520 2 233 [(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(8760372538237,0),(11,0),(3,0),(113462629679413,0),(7,0),(3,0),(147,0),(5,0),(3,0),(111,0),(688092681793237,0),(3,0),(5,0),(21,0),(3,0),(118185036722437,0),(479471984637373,0),(3,0),(7,0),(17,0),(3,0),(325815529297213,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(907257266902573,0),(3,0),(441978727334437,0),(563657536184773,0),(3,0),(21,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1590 : safe 33241650519 33106475520 2 329 48 :=
  scan_sound 33241650519 33106475520 2 329 [(7,0),(21,0),(3,0),(5,0),(1164166057653013,0),(3,0),(11,0),(7,0),(3,0),(21,0),(879949920489997,0),(3,0),(1113512567063413,0),(5,0),(3,0),(777,0),(19,0),(3,0),(5,0),(786970483219093,0),(3,0),(7,0),(147,0),(3,0),(13,0),(1341386121600637,0),(3,0),(948051261516853,0),(5,0),(3,0),(21,0),(17,0),(3,0),(5,0),(1006549667686573,0),(3,0),(21,0),(13,0),(3,0),(11,0),(684894993930757,0),(3,0),(7,0),(5,0),(3,0),(633985709743117,0),(829889266200637,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1591 : safe 33241650519 33106475520 2 425 34 :=
  scan_sound 33241650519 33106475520 2 425 [(5,0),(7,0),(3,0),(21,0),(111,0),(3,0),(19,0),(551217776067877,0),(3,0),(21,0),(5,0),(3,0),(1847409570422197,0),(11,0),(3,0),(5,0),(21,0),(3,0),(2016847762143277,0),(732464940346453,0),(3,0),(71161509514093,0),(7,0),(3,0),(11,0),(5,0),(3,0),(1301785732059637,0),(13,0),(3,0),(5,0),(21,0),(3,0),(111,0)] (by decide)
private lemma entry1592 : barrier 33241650519 33106475520 2 := block (n:=226) (join (join entry1587 entry1588) (join entry1589 (join entry1590 entry1591))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1593 : safe 33241650519 33106475520 3 41 48 :=
  scan_sound 33241650519 33106475520 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1594 : safe 33241650519 33106475520 3 137 48 :=
  scan_sound 33241650519 33106475520 3 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1595 : safe 33241650519 33106475520 3 233 48 :=
  scan_sound 33241650519 33106475520 3 233 [(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(357,0),(11,0),(3,0),(170698322414816309,0),(7,0),(3,0),(33,0),(5,0),(3,0),(5106041456380193,0),(51,0),(3,0),(5,0),(79417179439470889,0),(3,0),(125794672816018637,0),(133736894223750151,0),(3,0),(7,0),(17,0),(3,0),(2499,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(6699,0),(3,0),(241473290826944387,0),(71901226222173421,0),(3,0),(25194403517869649,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1596 : safe 33241650519 33106475520 3 329 44 :=
  scan_sound 33241650519 33106475520 3 329 [(7,0),(87,0),(3,0),(5,0),(197932822880772229,0),(3,0),(11,0),(7,0),(3,0),(87,0),(21,0),(3,0),(51,0),(5,0),(3,0),(476383450982663603,0),(19,0),(3,0),(5,0),(69,0),(3,0),(7,0),(561,0),(3,0),(13,0),(17532771600852583,0),(3,0),(3193939483352651,0),(5,0),(3,0),(87,0),(17,0),(3,0),(5,0),(298094130287767969,0),(3,0),(111,0),(13,0),(3,0),(11,0),(127672227602898253,0),(3,0),(7,0),(5,0)] (by decide)
private lemma entry1597 : barrier 33241650519 33106475520 3 := block (n:=188) (join (join entry1593 entry1594) (join entry1595 entry1596)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1598 : safe 33241650519 33106475520 4 41 42 :=
  scan_sound 33241650519 33106475520 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma entry1599 : barrier 33241650519 33106475520 4 := block (n:=42) entry1598 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1600 : safe 33241650519 33106475520 5 41 8 :=
  scan_sound 33241650519 33106475520 5 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0)] (by decide)
private lemma entry1601 : barrier 33241650519 33106475520 5 := block (n:=8) entry1600 (by decide)
private lemma entry1602 : barrier 33241650519 33106475520 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry1603 : barrier 33241650519 33106475520 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry1604 : certified 33241650519 33106475520 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry1586
  · exact entry1592
  · exact entry1597
  · exact entry1599
  · exact entry1601
  · exact entry1602
  · exact entry1603

private lemma entry1605 : certified 898422987 871223040 [37] := branch (tc entry1604 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 13200651539773 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry1606 : certified 26054266623 25294508928 [37] := branch (tc (fun _=>quick 68228014841 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 225462023882657 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry1607 : certified 755573732067 733569799680 [37] := branch (tc (fun _=>quick 3297385655437 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 6340705405152853 0 (by decide)) (ce (by decide)))))

private lemma entry1608 : certified 21911638229943 21273553231488 [37] := branch (tc (fun _=>quick 210984269860145 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1609 : certified 635437508668347 616933072753920 [37] := branch (tc (fun _=>quick 6246310322085157 0 (by decide)) (ce (by decide)))

private lemma entry1610 : certified 30980103 29040768 [29, 37] := branch (tc entry1605 (tc entry1606 (tc entry1607 (tc entry1608 (tc entry1609 (ce (by decide)))))))

private lemma entry1611 : certified 20663728701 20074430880 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry1612 : certified 599248132329 582827643216 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry1613 : certified 17378195837541 16902670800960 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry1614 : certified 503967679288689 490178122375536 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1615 : certified 14615062699371981 14215166218038240 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1616 : certified 712542369 669147696 [29, 37] := branch (tc entry1611 (tc entry1612 (tc entry1613 (tc entry1614 (tc entry1615 (ce (by decide)))))))

private lemma entry1617 : certified 475265760123 461748211200 [37] := branch (tc (fun _=>quick 1894335604453 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 778534052041837 0 (by decide)) (ce (by decide)))))

private lemma entry1618 : certified 13782707043567 13406089731840 [37] := branch (tc (fun _=>quick 167744673481577 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1619 : certified 399698504263443 388791993830400 [37] := branch (tc (fun _=>quick 2795545981279933 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1620 : certified 11591256623639847 11274983212688640 [37] := branch (tc (fun _=>quick 56499417329118497 0 (by decide)) (ce (by decide)))

private lemma entry1621 : certified 16388474487 15391607040 [29, 37] := branch (tc entry1617 (tc entry1618 (tc entry1619 (tc entry1620 (ce (by decide))))))

private lemma entry1622 : certified 10931112482829 10620245158560 [37] := branch (tc (fun _=>quick 72833882356451 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 118001677321563419 0 (by decide)) (ce (by decide)))))

private lemma entry1623 : certified 317002262002041 308341117770192 [37] := branch (tc (fun _=>quick 2072311844339647 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1624 : certified 9193065598059189 8942246423507520 [37] := branch (tc (fun _=>quick 58093593726901451 0 (by decide)) (ce (by decide)))

private lemma entry1625 : certified 376934913201 354008171952 [29, 37] := branch (tc entry1622 (tc entry1623 (tc entry1624 (ce (by decide)))))

private lemma entry1626 : certified 251415587105067 244265674947840 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry1627 : certified 7291052026046943 7091846762652288 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1628 : certified 8669503003623 8142189164928 [29, 37] := branch (tc entry1626 (tc entry1627 (ce (by decide))))

private lemma entry1629 : certified 5782558503416541 5618110560101280 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1630 : certified 199398569083329 187270352003376 [29, 37] := branch (tc entry1629 (ce (by decide)))

private lemma entry1631 : certified 1346961 1210032 [23, 29, 37] := branch (tc entry1610 (tc entry1616 (tc entry1621 (tc entry1625 (tc entry1628 (tc entry1630 (ce (by decide))))))))

private lemma entry1632 : certified 15273190779 14859192960 [37] := branch (tc (fun _=>quick 73855440101 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 236943247029869 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry1633 : certified 442922532591 431411902272 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1634 : certified 12844753445139 12511440472320 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1635 : certified 372497849909031 362832269003712 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1636 : certified 10802437647361899 10522136296414080 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1637 : certified 526661751 495306432 [29, 37] := branch (tc entry1632 (tc entry1633 (tc entry1634 (tc entry1635 (tc entry1636 (ce (by decide)))))))

private lemma entry1638 : certified 351283387917 342380571120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1639 : certified 10187218249593 9940449248184 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1640 : certified 295429329238197 288284440883040 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1641 : certified 8567450547907713 8360260198293864 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1642 : certified 12113220273 11412685704 [29, 37] := branch (tc entry1638 (tc entry1639 (tc entry1640 (tc entry1641 (ce (by decide))))))

private lemma entry1643 : certified 8079517922091 7875372268800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1644 : certified 234306019740639 228648308204160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1645 : certified 6794874572478531 6631063450329600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1646 : certified 278604066279 262512408960 [29, 37] := branch (tc entry1643 (tc entry1644 (tc entry1645 (ce (by decide)))))

private lemma entry1647 : certified 185828912208093 181134181315440 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1648 : certified 5389038454034697 5258929064191608 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1649 : certified 6407893524417 6037806043848 [29, 37] := branch (tc entry1647 (tc entry1648 (ce (by decide))))

private lemma entry1650 : certified 4274064980786139 4166086789388160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1651 : certified 147381551061591 138869559646272 [29, 37] := branch (tc entry1650 (ce (by decide)))

private lemma entry1652 : certified 22898337 20637768 [23, 29, 37] := branch (tc entry1637 (tc entry1642 (tc entry1646 (tc entry1649 (tc entry1651 (ce (by decide)))))))

private lemma entry1653 : certified 259644243243 252654681600 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1654 : certified 7529683054047 7335407589120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1655 : certified 218360808567363 212735241907200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1656 : certified 6332463448453527 6169330437131520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1657 : certified 8953249767 8421822720 [29, 37] := branch (tc entry1653 (tc entry1654 (tc entry1655 (tc entry1656 (ce (by decide))))))

private lemma entry1658 : certified 5971817594589 5821584955200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1659 : certified 173182710243081 169020016532640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1660 : certified 5022298597049349 4901774532278400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1661 : certified 205924744641 194052831840 [29, 37] := branch (tc entry1658 (tc entry1659 (tc entry1660 (ce (by decide)))))

private lemma entry1662 : certified 137351804675547 133906981248000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1663 : certified 3983202335590863 3887766022233600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1664 : certified 4736269126743 4463566041600 [29, 37] := branch (tc entry1662 (tc entry1663 (ce (by decide))))

private lemma entry1665 : certified 3159091507537581 3079871095982400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1666 : certified 108934189915089 102662369866080 [29, 37] := branch (tc entry1665 (ce (by decide)))

private lemma entry1667 : certified 389271729 350909280 [23, 29, 37] := branch (tc entry1657 (tc entry1661 (tc entry1664 (tc entry1666 (ce (by decide))))))

private lemma entry1668 : certified 4413952135131 4295177988480 [37] := branch (tc (fun _=>quick 8115236937029 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1669 : certified 128004611918799 124703334265536 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1670 : certified 3712133745645171 3616539866300160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1671 : certified 152205246039 143172599616 [29, 37] := branch (tc entry1668 (tc entry1669 (tc entry1670 (ce (by decide)))))

private lemma entry1672 : certified 101520899108013 98968059484560 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1673 : certified 2944106074132377 2873372660368392 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1674 : certified 3500720658897 3298935316152 [29, 37] := branch (tc entry1672 (tc entry1673 (ce (by decide))))

private lemma entry1675 : certified 2334980679484299 2276444333894400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1676 : certified 80516575154631 75881477796480 [29, 37] := branch (tc entry1675 (ce (by decide)))

private lemma entry1677 : certified 6617619393 5965524984 [23, 29, 37] := branch (tc entry1671 (tc entry1674 (tc entry1676 (ce (by decide)))))

private lemma entry1678 : certified 75037186297227 73018074205440 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1679 : certified 2176078402619583 2119958087764608 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1680 : certified 2587489182663 2433935806848 [29, 37] := branch (tc entry1678 (tc entry1679 (ce (by decide))))

private lemma entry1681 : certified 1725855284836221 1682458126483680 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1682 : certified 59512251201249 56081937549456 [29, 37] := branch (tc entry1681 (ce (by decide)))

private lemma entry1683 : certified 112499529681 101413991952 [23, 29, 37] := branch (tc entry1680 (tc entry1682 (ce (by decide))))

private lemma entry1684 : certified 1275632167052859 1241307309893760 [37] := branch (tc (fun _=>quick 4932376918632101 0 (by decide)) (ce (by decide)))

private lemma entry1685 : certified 43987316105271 41376910329792 [29, 37] := branch (tc entry1684 (ce (by decide)))

private lemma entry1686 : certified 1912492004577 1724037930408 [23, 29, 37] := branch (tc entry1685 (ce (by decide)))

private lemma entry1687 : certified 79233 67224 [17, 23, 29, 37] := branch (tc entry1631 (tc entry1652 (tc entry1667 (tc entry1677 (tc entry1683 (tc entry1686 (ce (by decide))))))))

private lemma entry1688 : certified 9882652857 9656055360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1689 : certified 286596932853 280347473952 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1690 : certified 8311311052737 8130398613120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1691 : certified 241028020529373 235781881648992 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1692 : certified 6989812595351817 6837674889689280 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1693 : certified 340781133 321868512 [29, 37] := branch (tc entry1688 (tc entry1689 (tc entry1690 (tc entry1691 (tc entry1692 (ce (by decide)))))))

private lemma entry1694 : certified 227301015711 222491608920 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1695 : certified 6591729455619 6459673045644 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1696 : certified 191160154212951 187337934710640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1697 : certified 5543644472175579 5432807522995524 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1698 : certified 7837966059 7416386964 [29, 37] := branch (tc entry1694 (tc entry1695 (tc entry1696 (tc entry1697 (ce (by decide))))))

private lemma entry1699 : certified 5227923361353 5117709340800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1700 : certified 151609777479237 148584161194560 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1701 : certified 4396683546897873 4309111264953600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1702 : certified 180273219357 170590311360 [29, 37] := branch (tc entry1699 (tc entry1700 (tc entry1701 (ce (by decide)))))

private lemma entry1703 : certified 120242237311119 117707717174040 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1704 : certified 3487024882022451 3417447388619628 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1705 : certified 4146284045211 3923590572468 [29, 37] := branch (tc entry1703 (tc entry1704 (ce (by decide))))

private lemma entry1706 : certified 2765571458155737 2707277897338560 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1707 : certified 95364533039853 90242596577952 [29, 37] := branch (tc entry1706 (ce (by decide)))

private lemma entry1708 : certified 14816571 13411188 [23, 29, 37] := branch (tc entry1693 (tc entry1698 (tc entry1702 (tc entry1705 (tc entry1707 (ce (by decide)))))))

private lemma entry1709 : certified 168005098569 164689388640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1710 : certified 4872147858501 4781481916848 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1711 : certified 141292287896529 138668465234880 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1712 : certified 4097476348999341 4021390981457808 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1713 : certified 5793279261 5489646288 [29, 37] := branch (tc entry1709 (tc entry1710 (tc entry1711 (tc entry1712 (ce (by decide))))))

private lemma entry1714 : certified 3864117267087 3794717996580 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1715 : certified 112059400745523 110173312500706 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1716 : certified 3249722621620167 3195152553120360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1717 : certified 133245423003 126490599886 [29, 37] := branch (tc entry1714 (tc entry1715 (tc entry1716 (ce (by decide)))))

private lemma entry1718 : certified 88874697143001 87285375979200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1719 : certified 2577366217147029 2534185415929440 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1720 : certified 3064644729069 2909512532640 [29, 37] := branch (tc entry1718 (tc entry1719 (ce (by decide))))

private lemma entry1721 : certified 2044118034289023 2007570509579460 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1722 : certified 70486828768587 66919016985982 [29, 37] := branch (tc entry1721 (ce (by decide)))

private lemma entry1723 : certified 251881707 228735262 [23, 29, 37] := branch (tc entry1713 (tc entry1717 (tc entry1720 (tc entry1722 (ce (by decide))))))

private lemma entry1724 : certified 2856086675673 2800256054400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1725 : certified 82826513594517 81300767446080 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1726 : certified 2401968894240993 2357815597804800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1727 : certified 98485747437 93341868480 [29, 37] := branch (tc entry1724 (tc entry1725 (tc entry1726 (ce (by decide)))))

private lemma entry1728 : certified 65689993540479 64522566586800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1729 : certified 1905009812673891 1873305183236760 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1730 : certified 2265172191051 2150752219560 [29, 37] := branch (tc entry1728 (tc entry1729 (ce (by decide))))

private lemma entry1731 : certified 1510869851431017 1484135708832000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1732 : certified 52098960394173 49471190294400 [29, 37] := branch (tc entry1731 (ce (by decide)))

private lemma entry1733 : certified 4281989019 3889244520 [23, 29, 37] := branch (tc entry1727 (tc entry1730 (tc entry1732 (ce (by decide)))))

private lemma entry1734 : certified 48553473486441 47604889372320 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1735 : certified 1408050731106789 1382128621443024 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1736 : certified 1674257706429 1586829645744 [29, 37] := branch (tc entry1734 (tc entry1735 (ce (by decide))))

private lemma entry1737 : certified 1116729890188143 1096895992620540 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1738 : certified 38507927247867 36563199754018 [29, 37] := branch (tc entry1737 (ce (by decide)))

private lemma entry1739 : certified 72793813323 66117901906 [23, 29, 37] := branch (tc entry1736 (tc entry1738 (ce (by decide))))

private lemma entry1740 : certified 825409049269497 809283655776960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1741 : certified 28462381009293 26976121859232 [29, 37] := branch (tc entry1740 (ce (by decide)))

private lemma entry1742 : certified 1237494826491 1124005077468 [23, 29, 37] := branch (tc entry1741 (ce (by decide)))

private lemma entry1743 : certified 14031953837581449 13757822684655840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1744 : certified 483860477157981 458594089488528 [29, 37] := branch (tc entry1743 (ce (by decide)))

private lemma entry1745 : certified 21037412050347 19108087062022 [23, 29, 37] := branch (tc entry1744 (ce (by decide)))

private lemma entry1746 : certified 871563 745066 [17, 23, 29, 37] := branch (tc entry1708 (tc entry1723 (tc entry1733 (tc entry1739 (tc entry1742 (tc entry1745 (ce (by decide))))))))

private lemma entry1747 : certified 108709181427 106289210880 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1748 : certified 3152566261383 3085930089216 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1749 : certified 91424421580107 89495515560960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1750 : certified 2651308225823103 2595373494241536 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1751 : certified 3748592463 3542973696 [29, 37] := branch (tc entry1747 (tc entry1748 (tc entry1749 (tc entry1750 (ce (by decide))))))

private lemma entry1752 : certified 2500311172821 2449080567360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1753 : certified 72509024011809 71104972472352 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1754 : certified 2102761696342461 2062125837717120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1755 : certified 86217626649 81636018912 [29, 37] := branch (tc entry1752 (tc entry1753 (tc entry1754 (ce (by decide)))))

private lemma entry1756 : certified 57507156974883 56333281766400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1757 : certified 1667707552271607 1635542947284480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1758 : certified 1983005412927 1877776058880 [29, 37] := branch (tc entry1756 (tc entry1757 (ce (by decide))))

private lemma entry1759 : certified 1322664610422309 1295669909344320 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1760 : certified 45609124497321 43188996978144 [29, 37] := branch (tc entry1759 (ce (by decide)))

private lemma entry1761 : certified 162982281 147623904 [23, 29, 37] := branch (tc entry1751 (tc entry1755 (tc entry1758 (tc entry1760 (ce (by decide))))))

private lemma entry1762 : certified 1848056084259 1812821541120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1763 : certified 53593626443511 52632252077184 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1764 : certified 1554215166861819 1526395737623040 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1765 : certified 63726071871 60427384704 [29, 37] := branch (tc entry1762 (tc entry1763 (tc entry1764 (ce (by decide)))))

private lemma entry1766 : certified 42505289937957 41770429676640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1767 : certified 1232653408200753 1212734808278448 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1768 : certified 1465699653033 1392347655888 [29, 37] := branch (tc entry1766 (tc entry1767 (ce (by decide))))

private lemma entry1769 : certified 977621668573011 960795416793600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1770 : certified 33711092019759 32026513893120 [29, 37] := branch (tc entry1769 (ce (by decide)))

private lemma entry1771 : certified 2770698777 2517807696 [23, 29, 37] := branch (tc entry1765 (tc entry1768 (tc entry1770 (ce (by decide)))))

private lemma entry1772 : certified 31416953432403 30823871155200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1773 : certified 911091649539687 894919725872640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1774 : certified 1083343221807 1027462371840 [29, 37] := branch (tc entry1772 (tc entry1773 (ce (by decide))))

private lemma entry1775 : certified 722589928945269 710233364534400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1776 : certified 24916894101561 23674445484480 [29, 37] := branch (tc entry1775 (ce (by decide)))

private lemma entry1777 : certified 47101879209 42810932160 [23, 29, 37] := branch (tc entry1774 (tc entry1776 (ce (by decide))))

private lemma entry1778 : certified 534088208350851 524011714594560 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1779 : certified 15488558042174679 15213806780395392 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1780 : certified 18416834770719 17467057153152 [29, 37] := branch (tc entry1778 (tc entry1779 (ce (by decide))))

private lemma entry1781 : certified 12284028792069573 12074103257116320 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1782 : certified 423587199726537 402470108570544 [29, 37] := branch (tc entry1781 (ce (by decide)))

private lemma entry1783 : certified 800731946553 727794048048 [23, 29, 37] := branch (tc entry1780 (tc entry1782 (ce (by decide))))

private lemma entry1784 : certified 9079499541964467 8908205053063680 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1785 : certified 313086191102223 296940168435456 [29, 37] := branch (tc entry1784 (ce (by decide)))

private lemma entry1786 : certified 13612443091401 12372507018144 [23, 29, 37] := branch (tc entry1785 (ce (by decide)))

private lemma entry1787 : certified 9587193 8201328 [17, 23, 29, 37] := branch (tc entry1761 (tc entry1771 (tc entry1777 (tc entry1783 (tc entry1786 (ce (by decide)))))))

private lemma entry1788 : certified 1195800995697 1169253921600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1789 : certified 34678228875213 33947338857120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1790 : certified 1005668637381177 984511801987200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1791 : certified 41234517093 38975130720 [29, 37] := branch (tc entry1788 (tc entry1789 (tc entry1790 (ce (by decide)))))

private lemma entry1792 : certified 27503422901031 26941559110200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1793 : certified 797599264129899 782203266166140 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1794 : certified 948393893139 898051970340 [29, 37] := branch (tc entry1792 (tc entry1793 (ce (by decide))))

private lemma entry1795 : certified 632578726723713 619704578448000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1796 : certified 21813059542197 20656819281600 [29, 37] := branch (tc entry1795 (ce (by decide)))

private lemma entry1797 : certified 14549310714645399 14253254023217400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1798 : certified 501700369470531 475108467440580 [29, 37] := branch (tc entry1797 (ce (by decide)))

private lemma entry1799 : certified 1792805091 1623963780 [23, 29, 37] := branch (tc entry1791 (tc entry1794 (tc entry1796 (tc entry1798 (ce (by decide))))))

private lemma entry1800 : certified 20328616926849 19942275218400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1801 : certified 589529890878621 578990723840880 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1802 : certified 700986790581 664742507280 [29, 37] := branch (tc entry1800 (tc entry1801 (ce (by decide))))

private lemma entry1803 : certified 467558189317527 459503258157300 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1804 : certified 13559187490208283 13340911261833610 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1805 : certified 16122696183363 15316775271910 [29, 37] := branch (tc entry1803 (tc entry1804 (ce (by decide))))

private lemma entry1806 : certified 10753838354303121 10569405865752000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1807 : certified 370822012217349 352313528858400 [29, 37] := branch (tc entry1806 (ce (by decide)))

private lemma entry1808 : certified 30477686547 27697604470 [23, 29, 37] := branch (tc entry1802 (tc entry1805 (tc entry1807 (ce (by decide)))))

private lemma entry1809 : certified 345586487756433 339083637264000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1810 : certified 10022008144936557 9844728268564800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1811 : certified 11916775439877 11302787908800 [29, 37] := branch (tc entry1809 (tc entry1810 (ce (by decide))))

private lemma entry1812 : certified 7948489218397959 7813052141958000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1813 : certified 274085835117171 260435071398600 [29, 37] := branch (tc entry1812 (ce (by decide)))

private lemma entry1814 : certified 518120671299 470949496200 [23, 29, 37] := branch (tc entry1811 (tc entry1813 (ce (by decide))))

private lemma entry1815 : certified 5874970291859361 5764486792039200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1816 : certified 202585182477909 192149559734640 [29, 37] := branch (tc entry1815 (ce (by decide)))

private lemma entry1817 : certified 8808051412083 8006231655610 [23, 29, 37] := branch (tc entry1816 (ce (by decide)))

private lemma entry1818 : certified 105459123 90220210 [17, 23, 29, 37] := branch (tc entry1799 (tc entry1808 (tc entry1814 (tc entry1817 (ce (by decide))))))

private lemma entry1819 : certified 13153810952667 12861865739520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1820 : certified 381460517627343 373422835304064 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1821 : certified 11062355011192947 10829690952675840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1822 : certified 453579688023 428728857984 [29, 37] := branch (tc entry1819 (tc entry1820 (tc entry1821 (ce (by decide)))))

private lemma entry1823 : certified 302537651911341 296358823081440 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1824 : certified 8773591905428889 8604284496797808 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1825 : certified 10432332824529 9878627436048 [29, 37] := branch (tc entry1823 (tc entry1824 (ce (by decide))))

private lemma entry1826 : certified 6958365993960843 6816788841945600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1827 : certified 239943654964167 227226294731520 [29, 37] := branch (tc entry1826 (ce (by decide)))

private lemma entry1828 : certified 19720856001 17863702416 [23, 29, 37] := branch (tc entry1822 (tc entry1825 (tc entry1827 (ce (by decide)))))

private lemma entry1829 : certified 223614786195339 219366265668480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1830 : certified 6484828799664831 6368933913241536 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1831 : certified 7710854696391 7312208855616 [29, 37] := branch (tc entry1829 (tc entry1830 (ce (by decide))))

private lemma entry1832 : certified 5143140082492797 5054564371444560 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1833 : certified 177349658016993 168485479048152 [29, 37] := branch (tc entry1832 (ce (by decide)))

private lemma entry1834 : certified 335254552017 304675368984 [23, 29, 37] := branch (tc entry1831 (tc entry1833 (ce (by decide))))

private lemma entry1835 : certified 3801451365320763 3729941064460800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1836 : certified 131084529838647 124331368815360 [29, 37] := branch (tc entry1835 (ce (by decide)))

private lemma entry1837 : certified 5699327384289 5180473700640 [23, 29, 37] := branch (tc entry1836 (ce (by decide)))

private lemma entry1838 : certified 1160050353 992427912 [17, 23, 29, 37] := branch (tc entry1828 (tc entry1834 (tc entry1837 (ce (by decide)))))

private lemma entry1839 : certified 144691920479337 141480595736640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1840 : certified 4196065693900773 4107653296220448 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1841 : certified 4989376568253 4716019857888 [29, 37] := branch (tc entry1839 (tc entry1840 (ce (by decide))))

private lemma entry1842 : certified 3327914171024751 3259948726765080 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1843 : certified 114755661069819 108664957558836 [29, 37] := branch (tc entry1842 (ce (by decide)))

private lemma entry1844 : certified 216929416011 196500827412 [23, 29, 37] := branch (tc entry1841 (tc entry1843 (ce (by decide))))

private lemma entry1845 : certified 2459762648148729 2413030160619360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1846 : certified 84819401660301 80434338687312 [29, 37] := branch (tc entry1845 (ce (by decide)))

private lemma entry1847 : certified 3687800072187 3351430778638 [23, 29, 37] := branch (tc entry1846 (ce (by decide)))

private lemma entry1848 : certified 12760553883 10916712634 [17, 23, 29, 37] := branch (tc entry1844 (tc entry1847 (ce (by decide))))

private lemma entry1849 : certified 1591611125272707 1556286625704960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1850 : certified 54883142250783 51876220856832 [29, 37] := branch (tc entry1849 (ce (by decide)))

private lemma entry1851 : certified 2386223576121 2161509202368 [23, 29, 37] := branch (tc entry1850 (ce (by decide)))

private lemma entry1852 : certified 140366092713 120083844576 [17, 23, 29, 37] := branch (tc entry1851 (ce (by decide)))

private lemma entry1853 : certified 7203 5602 [11, 17, 23, 29, 37] := branch (tc entry1687 (tc entry1746 (tc entry1787 (tc entry1818 (tc entry1838 (tc entry1848 (tc entry1852 (ce (by decide)))))))))

private lemma entry1854 : certified 6288960909 6098872320 [37] := branch (tc (fun _=>quick 34097433571 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 18312958986139 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry1855 : certified 182379866361 177070593024 [37] := branch (tc (fun _=>quick 531464543231 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 1875384313567511 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry1856 : certified 5289016124469 5135250493440 [37] := branch (tc (fun _=>quick 21145698691531 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 33628108899798979 0 (by decide)) (ce (by decide)))))

private lemma entry1857 : certified 153381467609601 148922467605504 [37] := branch (tc (fun _=>quick 116421087243527 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1858 : certified 4448062560678429 4318751763855360 [37] := branch (tc (fun _=>quick 26590816109285491 0 (by decide)) (ce (by decide)))

private lemma entry1859 : certified 216860721 203295744 [29, 37] := branch (tc entry1854 (tc entry1855 (tc entry1856 (tc entry1857 (tc entry1858 (ce (by decide)))))))

private lemma entry1860 : certified 144646100907 140528183040 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry1861 : certified 4194736926303 4080001580928 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry1862 : certified 121647370862787 118324730119680 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry1863 : certified 3527773755020823 3431421857743488 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1864 : certified 4987796583 4684272768 [29, 37] := branch (tc entry1860 (tc entry1861 (tc entry1862 (tc entry1863 (ce (by decide))))))

private lemma entry1865 : certified 3326860320861 3232402329600 [37] := branch (tc (fun _=>quick 10344582003379 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 53755399785939691 0 (by decide)) (ce (by decide)))))

private lemma entry1866 : certified 96478949304969 93847414302720 [37] := branch (tc (fun _=>quick 193263013043471 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1867 : certified 2797889529844101 2721682761523200 [37] := branch (tc (fun _=>quick 29444712045179419 0 (by decide)) (ce (by decide)))

private lemma entry1868 : certified 114719321409 107746744320 [29, 37] := branch (tc entry1865 (tc entry1866 (tc entry1867 (ce (by decide)))))

private lemma entry1869 : certified 76517787379803 74345507700480 [37] := branch (tc (fun _=>quick 442961768952773 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1870 : certified 2219015834014287 2158497906903936 [37] := branch (tc (fun _=>quick 2276460402867913 0 (by decide)) (ce (by decide)))

private lemma entry1871 : certified 2638544392407 2478183590016 [29, 37] := branch (tc entry1869 (tc entry1870 (ce (by decide))))

private lemma entry1872 : certified 1759909109735469 1709946931230720 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1873 : certified 60686521025361 56998231041024 [29, 37] := branch (tc entry1872 (ce (by decide)))

private lemma entry1874 : certified 9428727 8470656 [23, 29, 37] := branch (tc entry1859 (tc entry1864 (tc entry1868 (tc entry1871 (tc entry1873 (ce (by decide)))))))

private lemma entry1875 : certified 106912335453 104019655680 [37] := branch (tc (fun _=>quick 870968807603 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 1017930654841067 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry1876 : certified 3100457728137 3020037336576 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1877 : certified 89913274115973 87584550082560 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1878 : certified 2607484949363217 2539955419716096 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1879 : certified 3686632257 3467321856 [29, 37] := branch (tc entry1875 (tc entry1876 (tc entry1877 (tc entry1878 (ce (by decide))))))

private lemma entry1880 : certified 2458983715419 2396786232960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1881 : certified 71310527747151 69586693630272 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1882 : certified 2068005304667379 2018094008152320 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1883 : certified 84792541911 79892874432 [29, 37] := branch (tc entry1880 (tc entry1881 (tc entry1882 (ce (by decide)))))

private lemma entry1884 : certified 56556625454637 55130417510400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1885 : certified 1640142138184473 1600619788385280 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1886 : certified 1950228463953 1837680583680 [29, 37] := branch (tc entry1884 (tc entry1885 (ce (by decide))))

private lemma entry1887 : certified 1300802385456651 1268003936891520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1888 : certified 44855254670919 42266797896384 [29, 37] := branch (tc entry1887 (ce (by decide)))

private lemma entry1889 : certified 160288359 144471744 [23, 29, 37] := branch (tc entry1879 (tc entry1883 (tc entry1886 (tc entry1888 (ce (by decide))))))

private lemma entry1890 : certified 1817509702701 1768672972800 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1891 : certified 52707781378329 51350471976960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1892 : certified 1528525659971541 1489222643097600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1893 : certified 62672748369 58955765760 [29, 37] := branch (tc entry1890 (tc entry1891 (tc entry1892 (ce (by decide)))))

private lemma entry1894 : certified 41802723162123 40753173081600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1895 : certified 1212278971701567 1183200458469120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1896 : certified 1441473212487 1358439102720 [29, 37] := branch (tc entry1894 (tc entry1895 (ce (by decide))))

private lemma entry1897 : certified 961462632728829 937396675584000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1898 : certified 33153883887201 31246555852800 [29, 37] := branch (tc entry1897 (ce (by decide)))

private lemma entry1899 : certified 2724902103 2456490240 [23, 29, 37] := branch (tc entry1893 (tc entry1896 (tc entry1898 (ce (by decide)))))

private lemma entry1900 : certified 30897664945917 30067779363840 [37] := branch (tc (fun _=>quick 49568555330387 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1901 : certified 896032283431593 872967860863488 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1902 : certified 1065436722273 1002259312128 [29, 37] := branch (tc entry1900 (tc entry1901 (ce (by decide))))

private lemma entry1903 : certified 710646293756091 692811749508480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1904 : certified 24505044612279 23093724983616 [29, 37] := branch (tc entry1903 (ce (by decide)))

private lemma entry1905 : certified 46323335751 41760804672 [23, 29, 37] := branch (tc entry1902 (tc entry1904 (ce (by decide))))

private lemma entry1906 : certified 525260304080589 511152588011520 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1907 : certified 15232548818337081 14840463471934464 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1908 : certified 18112424278641 17038419600384 [29, 37] := branch (tc entry1906 (tc entry1907 (ce (by decide))))

private lemma entry1909 : certified 12080986993853547 11777807548765440 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1910 : certified 416585758408743 392593584958848 [29, 37] := branch (tc entry1909 (ce (by decide)))

private lemma entry1911 : certified 787496707767 709934150016 [23, 29, 37] := branch (tc entry1908 (tc entry1910 (ce (by decide))))

private lemma entry1912 : certified 8929425169370013 8689594335022080 [37] := branch (tc (fun _=>quick 17762244423246323 0 (by decide)) (ce (by decide)))

private lemma entry1913 : certified 307911212736897 289653144500736 [29, 37] := branch (tc entry1912 (ce (by decide)))

private lemma entry1914 : certified 13387444032039 12068881020864 [23, 29, 37] := branch (tc entry1913 (ce (by decide)))

private lemma entry1915 : certified 554631 470592 [17, 23, 29, 37] := branch (tc entry1874 (tc entry1889 (tc entry1899 (tc entry1905 (tc entry1911 (tc entry1914 (ce (by decide))))))))

private lemma entry1916 : certified 69178569999 67595834880 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1917 : certified 2006178529971 1962532406016 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1918 : certified 58179177369159 56915692968960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1919 : certified 1687196143705611 1650557349294336 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1920 : certified 2385467931 2253194496 [29, 37] := branch (tc entry1916 (tc entry1917 (tc entry1918 (tc entry1919 (ce (by decide))))))

private lemma entry1921 : certified 1591107109977 1557520695360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1922 : certified 46142106189333 45220017521952 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1923 : certified 1338121079490657 1311432425493120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1924 : certified 54865762413 51917356512 [29, 37] := branch (tc entry1921 (tc entry1922 (tc entry1923 (ce (by decide)))))

private lemma entry1925 : certified 36595463529471 35825792486400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1926 : certified 1061268442354659 1040142175188480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1927 : certified 1261912535499 1194193082880 [29, 37] := branch (tc entry1925 (tc entry1926 (ce (by decide))))

private lemma entry1928 : certified 841695661177833 823996043680320 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1929 : certified 29023988316477 27466534789344 [29, 37] := branch (tc entry1928 (ce (by decide)))

private lemma entry1930 : certified 103715997 93883104 [23, 29, 37] := branch (tc entry1920 (tc entry1924 (tc entry1927 (tc entry1929 (ce (by decide))))))

private lemma entry1931 : certified 1176035689983 1152884517120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1932 : certified 34105035009507 33472080480384 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1933 : certified 989046015275703 970728763415040 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1934 : certified 40552954827 38429483904 [29, 37] := branch (tc entry1931 (tc entry1932 (tc entry1933 (ce (by decide)))))

private lemma entry1935 : certified 27048820869609 26564380748640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1936 : certified 784415805218661 771252521068848 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1937 : certified 932717961021 885479358288 [29, 37] := branch (tc entry1935 (tc entry1936 (ce (by decide))))

private lemma entry1938 : certified 622122880001007 611028794073600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1939 : certified 21452513103483 20367626469120 [29, 37] := branch (tc entry1938 (ce (by decide)))

private lemma entry1940 : certified 14308826240023161 14053710300547680 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1941 : certified 493407801380109 468457010018256 [29, 37] := branch (tc entry1940 (ce (by decide)))

private lemma entry1942 : certified 1763171949 1601228496 [23, 29, 37] := branch (tc entry1934 (tc entry1937 (tc entry1939 (tc entry1941 (ce (by decide))))))

private lemma entry1943 : certified 19992606729711 19602792115200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1944 : certified 579785595161619 569134397744640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1945 : certified 689400232059 653426403840 [29, 37] := branch (tc entry1943 (tc entry1944 (ce (by decide))))

private lemma entry1946 : certified 459829954783353 451681001654400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1947 : certified 13335068688717237 13113805081366080 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1948 : certified 15856205337357 15056033388480 [29, 37] := branch (tc entry1946 (tc entry1947 (ce (by decide))))

private lemma entry1949 : certified 10576088960017119 10389479821056000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1950 : certified 364692722759211 346315994035200 [29, 37] := branch (tc entry1949 (ce (by decide)))

private lemma entry1951 : certified 29973923133 27226100160 [23, 29, 37] := branch (tc entry1945 (tc entry1948 (tc entry1950 (ce (by decide)))))

private lemma entry1952 : certified 339874314405087 333251221282560 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1953 : certified 9856355117747523 9675393791236992 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1954 : certified 11719803945003 11108374042752 [29, 37] := branch (tc entry1952 (tc entry1953 (ce (by decide))))

private lemma entry1955 : certified 7817109231317001 7678663557052320 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1956 : certified 269555490735069 255955451901744 [29, 37] := branch (tc entry1955 (ce (by decide)))

private lemma entry1957 : certified 509556693261 462848918448 [23, 29, 37] := branch (tc entry1954 (tc entry1956 (ce (by decide))))

private lemma entry1958 : certified 5777863344886479 5665274517127680 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1959 : certified 199236667065051 188842483904256 [29, 37] := branch (tc entry1958 (ce (by decide)))

private lemma entry1960 : certified 8662463785437 7868436829344 [23, 29, 37] := branch (tc entry1959 (ce (by decide)))

private lemma entry1961 : certified 6100941 5215728 [17, 23, 29, 37] := branch (tc entry1930 (tc entry1942 (tc entry1951 (tc entry1957 (tc entry1960 (ce (by decide)))))))

private lemma entry1962 : certified 760964269989 744062423040 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1963 : certified 22067963829681 21602612348928 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1964 : certified 639970951060749 626500560199680 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1965 : certified 26240147241 24802080768 [29, 37] := branch (tc entry1962 (tc entry1963 (tc entry1964 (ce (by decide)))))

private lemma entry1966 : certified 17502178209747 17144438330880 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1967 : certified 507563168082663 497760192873216 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1968 : certified 14719331874397227 14435617074600960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1969 : certified 603523386543 571481277696 [29, 37] := branch (tc entry1966 (tc entry1967 (tc entry1968 (ce (by decide)))))

private lemma entry1970 : certified 402550098824181 394353084211200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1971 : certified 11673952865901249 11449384544931840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1972 : certified 13881037890489 13145102807040 [29, 37] := branch (tc entry1970 (tc entry1971 (ce (by decide))))

private lemma entry1973 : certified 9258652272956163 9070151939458560 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1974 : certified 319263871481247 302338397981952 [29, 37] := branch (tc entry1973 (ce (by decide)))

private lemma entry1975 : certified 1140875967 1033420032 [23, 29, 37] := branch (tc entry1965 (tc entry1969 (tc entry1972 (tc entry1974 (ce (by decide))))))

private lemma entry1976 : certified 12936392589813 12690397992960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1977 : certified 375155385104577 368444555062272 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1978 : certified 10879506168032733 10685315110072320 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1979 : certified 446082503097 423013266432 [29, 37] := branch (tc entry1976 (tc entry1977 (tc entry1978 (ce (by decide)))))

private lemma entry1980 : certified 297537029565699 292407920421120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1981 : certified 8628573857405271 8489576622893184 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1982 : certified 10259897571231 9746930680704 [29, 37] := branch (tc entry1980 (tc entry1981 (ce (by decide))))

private lemma entry1983 : certified 6843351680011077 6725910936268800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1984 : certified 235977644138313 224197031208960 [29, 37] := branch (tc entry1983 (ce (by decide)))

private lemma entry1985 : certified 19394891439 17625552768 [23, 29, 37] := branch (tc entry1979 (tc entry1982 (tc entry1984 (ce (by decide)))))

private lemma entry1986 : certified 219918674026821 215778102681600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1987 : certified 6377641546777809 6264757581189120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1988 : certified 7583402552649 7192603422720 [29, 37] := branch (tc entry1986 (tc entry1987 (ce (by decide))))

private lemma entry1989 : certified 5058129502616883 4971887115955200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1990 : certified 174418258710927 165729570531840 [29, 37] := branch (tc entry1989 (ce (by decide)))

private lemma entry1991 : certified 329713154463 299691809280 [23, 29, 37] := branch (tc entry1988 (tc entry1990 (ce (by decide))))

private lemma entry1992 : certified 3738617458455957 3668269082388480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1993 : certified 128917843395033 122275636079616 [29, 37] := branch (tc entry1992 (ce (by decide)))

private lemma entry1994 : certified 5605123625871 5094818169984 [23, 29, 37] := branch (tc entry1993 (ce (by decide)))

private lemma entry1995 : certified 67110351 57412224 [17, 23, 29, 37] := branch (tc entry1975 (tc entry1985 (tc entry1991 (tc entry1994 (ce (by decide))))))

private lemma entry1996 : certified 8370606969879 8185194892800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1997 : certified 242747602126491 237643491720960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1998 : certified 7039680461668239 6891934099737600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1999 : certified 288641619651 272839829760 [29, 37] := branch (tc entry1996 (tc entry1997 (tc entry1998 (ce (by decide)))))

private lemma entry2000 : certified 192523960307217 188600532321600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2001 : certified 5583194848909293 5475702121737120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2002 : certified 6638757251973 6286684410720 [29, 37] := branch (tc entry2000 (tc entry2001 (ce (by decide))))

private lemma entry2003 : certified 4428051087065991 4338153293184000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2004 : certified 152691416795379 144605109772800 [29, 37] := branch (tc entry2003 (ce (by decide)))

private lemma entry2005 : certified 12549635637 11368326240 [23, 29, 37] := branch (tc entry1999 (tc entry2002 (tc entry2004 (ce (by decide)))))

private lemma entry2006 : certified 142300318487943 139603046227200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2007 : certified 4126709236150347 4053141775463040 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2008 : certified 4906907534067 4653434874240 [29, 37] := branch (tc entry2006 (tc entry2007 (ce (by decide))))

private lemma entry2009 : certified 3272907325222689 3216686856818400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2010 : certified 112858873283541 107222895227280 [29, 37] := branch (tc entry2009 (ce (by decide)))

private lemma entry2011 : certified 213343805829 193893119760 [23, 29, 37] := branch (tc entry2008 (tc entry2010 (ce (by decide))))

private lemma entry2012 : certified 2419105414295031 2373706518912000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2013 : certified 83417428079139 79123550630400 [29, 37] := branch (tc entry2012 (ce (by decide)))

private lemma entry2014 : certified 3626844699093 3296814609600 [23, 29, 37] := branch (tc entry2013 (ce (by decide)))

private lemma entry2015 : certified 738213861 631573680 [17, 23, 29, 37] := branch (tc entry2005 (tc entry2011 (tc entry2014 (ce (by decide)))))

private lemma entry2016 : certified 92076676668669 90037652060160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2017 : certified 2670223623391401 2614093164813312 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2018 : certified 3175057816161 3001255068672 [29, 37] := branch (tc entry2016 (tc entry2017 (ce (by decide))))

private lemma entry2019 : certified 2117763563379387 2074617566219520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2020 : certified 73026329771703 69153918873984 [29, 37] := branch (tc entry2019 (ce (by decide)))

private lemma entry2021 : certified 138045992007 125052294528 [23, 29, 37] := branch (tc entry2018 (tc entry2020 (ce (by decide))))

private lemma entry2022 : certified 1565303503367373 1535642176803840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2023 : certified 53975982874737 51188072560128 [29, 37] := branch (tc entry2022 (ce (by decide)))

private lemma entry2024 : certified 2346781864119 2132836356672 [23, 29, 37] := branch (tc entry2023 (ce (by decide)))

private lemma entry2025 : certified 8120352471 6947349696 [17, 23, 29, 37] := branch (tc entry2021 (tc entry2024 (ce (by decide))))

private lemma entry2026 : certified 1012843443355359 990414680901120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2027 : certified 34925635977771 33013822696704 [29, 37] := branch (tc entry2026 (ce (by decide)))

private lemma entry2028 : certified 1518505912077 1375575945696 [23, 29, 37] := branch (tc entry2027 (ce (by decide)))

private lemma entry2029 : certified 89323877181 76420885872 [17, 23, 29, 37] := branch (tc entry2028 (ce (by decide)))

private lemma entry2030 : certified 11141277876908949 10894561998151680 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2031 : certified 384181995755481 363152066605056 [29, 37] := branch (tc entry2030 (ce (by decide)))

private lemma entry2032 : certified 16703565032847 15131336108544 [23, 29, 37] := branch (tc entry2031 (ce (by decide)))

private lemma entry2033 : certified 982562648991 840629783808 [17, 23, 29, 37] := branch (tc entry2032 (ce (by decide)))

private lemma entry2034 : certified 50421 39216 [11, 17, 23, 29, 37] := branch (tc entry1915 (tc entry1961 (tc entry1995 (tc entry2015 (tc entry2025 (tc entry2029 (tc entry2033 (ce (by decide)))))))))

private lemma entry2035 : certified 44022726363 42692417280 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 957 0 (by decide)) (ce (by decide))))))

private lemma entry2036 : certified 1276659064527 1239503181696 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))))

private lemma entry2037 : certified 37023112871283 35947015349760 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry2038 : certified 1073670273267207 1042464868223616 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry2039 : certified 1518025047 1423080576 [29, 37] := branch (tc entry2035 (tc entry2036 (tc entry2037 (tc entry2038 (ce (by decide))))))

private lemma entry2040 : certified 1012522706349 983704448160 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 4263 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))))

private lemma entry2041 : certified 29363158484121 28560219144912 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 4263 0 (by decide)) (ce (by decide))))

private lemma entry2042 : certified 851531596039509 828279145350720 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry2043 : certified 34914576081 32790148272 [29, 37] := branch (tc entry2040 (tc entry2041 (tc entry2042 (ce (by decide)))))

private lemma entry2044 : certified 23288022246027 22626981158400 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry2045 : certified 675352645134783 656936686298880 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry2046 : certified 803035249863 754232705280 [29, 37] := branch (tc entry2044 (tc entry2045 (ce (by decide))))

private lemma entry2047 : certified 535624511658621 520422345493920 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry2048 : certified 15533110838100009 15109595430840144 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry2049 : certified 18469810746849 17347411516464 [29, 37] := branch (tc entry2047 (tc entry2048 (ce (by decide))))

private lemma entry2050 : certified 12319363768148283 11969715725210880 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry2051 : certified 424805647177527 398990524173696 [29, 37] := branch (tc entry2050 (ce (by decide)))

private lemma entry2052 : certified 66001089 59295024 [23, 29, 37] := branch (tc entry2039 (tc entry2043 (tc entry2046 (tc entry2049 (tc entry2051 (ce (by decide)))))))

private lemma entry2053 : certified 748386348171 728142894720 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))))

private lemma entry2054 : certified 21703204096959 21140415376704 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2055 : certified 629392918811811 613096317354240 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2056 : certified 25806425799 24271429824 [29, 37] := branch (tc entry2053 (tc entry2054 (tc entry2055 (ce (by decide)))))

private lemma entry2057 : certified 17212886007933 16777625865840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2058 : certified 499173694230057 487110404304888 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2059 : certified 14476037132671653 14126760979037280 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2060 : certified 593547793377 559254195528 [29, 37] := branch (tc entry2057 (tc entry2058 (tc entry2059 (ce (by decide)))))

private lemma entry2061 : certified 395896378182459 385915734201600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2062 : certified 11480994967291311 11204420149653120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2063 : certified 13651599247671 12863857806720 [29, 37] := branch (tc entry2061 (tc entry2062 (ce (by decide))))

private lemma entry2064 : certified 9105616698196557 8876092225924080 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2065 : certified 313986782696433 295869740864136 [29, 37] := branch (tc entry2064 (ce (by decide)))

private lemma entry2066 : certified 1122018513 1011309576 [23, 29, 37] := branch (tc entry2056 (tc entry2060 (tc entry2063 (tc entry2065 (ce (by decide))))))

private lemma entry2067 : certified 12722567918907 12380801011200 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2068 : certified 368954469648303 359455922691840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2069 : certified 10699679619800787 10424634451430400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2070 : certified 438709238583 412693367040 [29, 37] := branch (tc entry2067 (tc entry2068 (tc entry2069 (ce (by decide)))))

private lemma entry2071 : certified 292619062134861 285274289966400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2072 : certified 8485952801910969 8282463552024480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2073 : certified 10090312487409 9509142998880 [29, 37] := branch (tc entry2071 (tc entry2072 (ce (by decide))))

private lemma entry2074 : certified 6730238429101803 6561824535936000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2075 : certified 232077187210407 218727484531200 [29, 37] := branch (tc entry2074 (ce (by decide)))

private lemma entry2076 : certified 19074314721 17195556960 [23, 29, 37] := branch (tc entry2070 (tc entry2073 (tc entry2075 (ce (by decide)))))

private lemma entry2077 : certified 216283654621419 210475988991360 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2078 : certified 6272225984021151 6110819547049152 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2079 : certified 7458057055911 7015866299712 [29, 37] := branch (tc entry2077 (tc entry2078 (ce (by decide))))

private lemma entry2080 : certified 4974524056292637 4849717579675920 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2081 : certified 171535312285953 161657252655864 [29, 37] := branch (tc entry2080 (ce (by decide)))

private lemma entry2082 : certified 324263350257 292327762488 [23, 29, 37] := branch (tc entry2079 (tc entry2081 (ce (by decide))))

private lemma entry2083 : certified 3676822128564123 3578094184654080 [37] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry2084 : certified 126786969950487 119269806155136 [29, 37] := branch (tc entry2083 (ce (by decide)))

private lemma entry2085 : certified 5512476954369 4969575256464 [23, 29, 37] := branch (tc entry2084 (ce (by decide)))

private lemma entry2086 : certified 3882417 3294168 [17, 23, 29, 37] := branch (tc entry2052 (tc entry2066 (tc entry2076 (tc entry2082 (tc entry2085 (ce (by decide)))))))

private lemma entry2087 : certified 484249989993 473174291520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry2088 : certified 14043249709797 13737826930464 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2089 : certified 407254241584113 398412753459840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2090 : certified 11810373005939277 11553985622811744 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2091 : certified 16698275517 15772476384 [29, 37] := branch (tc entry2087 (tc entry2088 (tc entry2089 (tc entry2090 (ce (by decide))))))

private lemma entry2092 : certified 11137749769839 10902724300440 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry2093 : certified 322994743325331 316542428856108 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2094 : certified 9366847556434599 9180093860970480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2095 : certified 384060336891 363424143348 [29, 37] := branch (tc entry2092 (tc entry2093 (tc entry2094 (ce (by decide)))))

private lemma entry2096 : certified 256168244706297 250782374505600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2097 : certified 7428879096482613 7281048273145920 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2098 : certified 8833387748493 8359412483520 [29, 37] := branch (tc entry2096 (tc entry2097 (ce (by decide))))

private lemma entry2099 : certified 5891869628244831 5768014329224280 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2100 : certified 203167918215339 192267144307476 [29, 37] := branch (tc entry2099 (ce (by decide)))

private lemma entry2101 : certified 726011979 657186516 [23, 29, 37] := branch (tc entry2091 (tc entry2095 (tc entry2098 (tc entry2100 (ce (by decide))))))

private lemma entry2102 : certified 8232249829881 8070250416480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry2103 : certified 238735245066549 234306270425136 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2104 : certified 6923322106929921 6795150850676160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2105 : certified 283870683789 269008347216 [29, 37] := branch (tc entry2102 (tc entry2103 (tc entry2104 (ce (by decide)))))

private lemma entry2106 : certified 189341746087263 185952020013060 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2107 : certified 5490910636530627 5398806981045842 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2108 : certified 6529025727147 6198400667102 [29, 37] := branch (tc entry2106 (tc entry2107 (ce (by decide))))

private lemma entry2109 : certified 4354860160007049 4277232720734400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2110 : certified 150167591724381 142574424024480 [29, 37] := branch (tc entry2109 (ce (by decide)))

private lemma entry2111 : certified 12342203643 11208681134 [23, 29, 37] := branch (tc entry2105 (tc entry2108 (tc entry2110 (ce (by decide)))))

private lemma entry2112 : certified 139948247107977 137220544540800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2113 : certified 4058499166131333 3983969809834560 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2114 : certified 4825801624413 4574018151360 [29, 37] := branch (tc entry2112 (tc entry2113 (ce (by decide))))

private lemma entry2115 : certified 3218809683483471 3161790047127600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2116 : certified 110993437361499 105393001570920 [29, 37] := branch (tc entry2115 (ce (by decide)))

private lemma entry2117 : certified 209817461931 190584089640 [23, 29, 37] := branch (tc entry2114 (tc entry2116 (ce (by decide))))

private lemma entry2118 : certified 2379120200835609 2332775544654240 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2119 : certified 82038627615021 77759184821808 [29, 37] := branch (tc entry2118 (ce (by decide)))

private lemma entry2120 : certified 3566896852827 3239966034242 [23, 29, 37] := branch (tc entry2119 (ce (by decide)))

private lemma entry2121 : certified 42706587 36510362 [17, 23, 29, 37] := branch (tc entry2101 (tc entry2111 (tc entry2117 (tc entry2120 (ce (by decide))))))

private lemma entry2122 : certified 5326749889923 5208474908160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry2123 : certified 154475746807767 151219388166912 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2124 : certified 4479796657425243 4385535872670720 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2125 : certified 183681030687 173615830272 [29, 37] := branch (tc entry2122 (tc entry2123 (tc entry2124 (ce (by decide)))))

private lemma entry2126 : certified 122515247468229 120011942675520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2127 : certified 3552942176578641 3484346735679264 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2128 : certified 4224663705801 4000398089184 [29, 37] := branch (tc entry2126 (tc entry2127 (ce (by decide))))

private lemma entry2129 : certified 2817850691769267 2760491701324800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2130 : certified 97167265233423 92016390044160 [29, 37] := branch (tc entry2129 (ce (by decide)))

private lemma entry2131 : certified 7986131769 7233992928 [23, 29, 37] := branch (tc entry2125 (tc entry2128 (tc entry2130 (ce (by decide)))))

private lemma entry2132 : certified 90554748128691 88833433155840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2133 : certified 2626087695732039 2579130675957888 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2134 : certified 3122577521679 2961114438528 [29, 37] := branch (tc entry2132 (tc entry2133 (ce (by decide))))

private lemma entry2135 : certified 2082759206959893 2046870355632480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2136 : certified 71819282998617 68229011854416 [29, 37] := branch (tc entry2135 (ce (by decide)))

private lemma entry2137 : certified 135764240073 123379768272 [23, 29, 37] := branch (tc entry2134 (tc entry2136 (ce (by decide))))

private lemma entry2138 : certified 1539430718187747 1510457723366400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2139 : certified 53083817868543 50348590778880 [29, 37] := branch (tc entry2138 (ce (by decide)))

private lemma entry2140 : certified 2307992081241 2097857949120 [23, 29, 37] := branch (tc entry2139 (ce (by decide)))

private lemma entry2141 : certified 469772457 401888496 [17, 23, 29, 37] := branch (tc entry2131 (tc entry2137 (tc entry2140 (ce (by decide)))))

private lemma entry2142 : certified 58594248789153 57296781691200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2143 : certified 1699233214885437 1663516561767840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2144 : certified 2020491337557 1909892723040 [29, 37] := branch (tc entry2142 (tc entry2143 (ce (by decide))))

private lemma entry2145 : certified 1347667722150519 1320213344801400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2146 : certified 46471300763811 44007111493380 [29, 37] := branch (tc entry2145 (ce (by decide)))

private lemma entry2147 : certified 87847449459 79578863460 [23, 29, 37] := branch (tc entry2144 (tc entry2146 (ce (by decide))))

private lemma entry2148 : certified 996102229415601 977228443288800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2149 : certified 34348352738469 32574281442960 [29, 37] := branch (tc entry2148 (ce (by decide)))

private lemma entry2150 : certified 1493406640803 1357261726790 [23, 29, 37] := branch (tc entry2149 (ce (by decide)))

private lemma entry2151 : certified 5167497027 4421047970 [17, 23, 29, 37] := branch (tc entry2147 (tc entry2150 (ce (by decide))))

private lemma entry2152 : certified 644536736680683 630268156304640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2153 : certified 22225404713127 21008938543488 [29, 37] := branch (tc entry2152 (ce (by decide)))

private lemma entry2154 : certified 14824344943655709 14522428768186080 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2155 : certified 511184308401921 484080958939536 [29, 37] := branch (tc entry2154 (ce (by decide)))

private lemma entry2156 : certified 966321944049 875372439312 [23, 29, 37] := branch (tc entry2153 (tc entry2155 (ce (by decide))))

private lemma entry2157 : certified 10957124523571611 10749573554751360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2158 : certified 377831880123159 358319118491712 [29, 37] := branch (tc entry2157 (ce (by decide)))

private lemma entry2159 : certified 16427473048833 14929963270488 [23, 29, 37] := branch (tc entry2158 (ce (by decide)))

private lemma entry2160 : certified 56842467297 48631802184 [17, 23, 29, 37] := branch (tc entry2156 (tc entry2159 (ce (by decide))))

private lemma entry2161 : certified 7089904103487513 6932953277052480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2162 : certified 244479451844397 231098442568416 [29, 37] := branch (tc entry2161 (ce (by decide)))

private lemma entry2163 : certified 10629541384539 9629101773684 [23, 29, 37] := branch (tc entry2162 (ce (by decide)))

private lemma entry2164 : certified 625267140267 534950098538 [17, 23, 29, 37] := branch (tc entry2163 (ce (by decide)))

private lemma entry2165 : certified 352947 274514 [11, 17, 23, 29, 37] := branch (tc entry2086 (tc entry2121 (tc entry2141 (tc entry2151 (tc entry2160 (tc entry2164 (ce (by decide))))))))

private lemma entry2166 : certified 308159084541 298847232000 [37] := branch (tc (fun _=>quick 1755005951059 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 4684756540784011 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry2167 : certified 8936613451689 8676531302400 [37] := branch (tc (fun _=>quick 29986918957871 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 116375532816290759 0 (by decide)) (ce (by decide)))))

private lemma entry2168 : certified 259161790098981 251629369344000 [37] := branch (tc (fun _=>quick 1109276816819899 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry2169 : certified 7515691912870449 7297261672550400 [37] := branch (tc (fun _=>quick 27040375707458231 0 (by decide)) (ce (by decide)))

private lemma entry2170 : certified 10626175329 9961574400 [29, 37] := branch (tc entry2166 (tc entry2167 (tc entry2168 (tc entry2169 (ce (by decide))))))

private lemma entry2171 : certified 7087658944443 6885938304000 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry2172 : certified 205542109388847 199921742092800 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry2173 : certified 5960721172276563 5797960051968000 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry2174 : certified 244402032567 229531276800 [29, 37] := branch (tc entry2171 (tc entry2172 (tc entry2173 (ce (by decide)))))

private lemma entry2175 : certified 163016155722189 158389032960000 [37] := branch (tc (fun _=>quick 932864273601571 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry2176 : certified 4727468515943481 4598561590272000 [37] := branch (tc (fun _=>quick 18595847880110399 0 (by decide)) (ce (by decide)))

private lemma entry2177 : certified 5621246749041 5279634432000 [29, 37] := branch (tc entry2175 (tc entry2176 (ce (by decide))))

private lemma entry2178 : certified 3749371581610347 3642960210048000 [37] := branch (tc (fun _=>quick 14136607571742677 0 (by decide)) (ce (by decide)))

private lemma entry2179 : certified 129288675227943 121432007001600 [29, 37] := branch (tc entry2178 (ce (by decide)))

private lemma entry2180 : certified 462007623 415065600 [23, 29, 37] := branch (tc entry2170 (tc entry2174 (tc entry2177 (tc entry2179 (ce (by decide))))))

private lemma entry2181 : certified 5238704437197 5097005568000 [37] := branch (tc (fun _=>quick 32439938529827 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 77472338968657883 0 (by decide)) (ce (by decide)))))

private lemma entry2182 : certified 151922428678713 147983061657600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2183 : certified 4405750431682677 4291678688256000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2184 : certified 180644980593 169900185600 [29, 37] := branch (tc entry2181 (tc entry2182 (tc entry2183 (ce (by decide)))))

private lemma entry2185 : certified 120490202055531 117443503296000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2186 : certified 3494215859610399 3409776379027200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2187 : certified 4154834553639 3914783443200 [29, 37] := branch (tc entry2185 (tc entry2186 (ce (by decide))))

private lemma entry2188 : certified 2771274647277213 2701412951040000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2189 : certified 95561194733697 90047098368000 [29, 37] := branch (tc entry2188 (ce (by decide)))

private lemma entry2190 : certified 7854129591 7079174400 [23, 29, 37] := branch (tc entry2184 (tc entry2187 (tc entry2189 (ce (by decide)))))

private lemma entry2191 : certified 89057975432349 86665697280000 [37] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2192 : certified 2582681287538121 2516194077696000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2193 : certified 3070964670081 2888856576000 [29, 37] := branch (tc entry2191 (tc entry2192 (ce (by decide))))

private lemma entry2194 : certified 2048333434944027 1996922108160000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2195 : certified 70632187411863 66564070272000 [29, 37] := branch (tc entry2194 (ce (by decide)))

private lemma entry2196 : certified 133520203047 120369024000 [23, 29, 37] := branch (tc entry2193 (tc entry2195 (ce (by decide))))

private lemma entry2197 : certified 1513985582349933 1473333456384000 [37] := branch (tc (fun _=>quick 13391211869224643 0 (by decide)) (ce (by decide)))

private lemma entry2198 : certified 52206399391377 49111115212800 [29, 37] := branch (tc entry2197 (ce (by decide)))

private lemma entry2199 : certified 2269843451799 2046296467200 [23, 29, 37] := branch (tc entry2198 (ce (by decide)))

private lemma entry2200 : certified 27176919 23059200 [17, 23, 29, 37] := branch (tc entry2180 (tc entry2190 (tc entry2196 (tc entry2199 (ce (by decide))))))

private lemma entry2201 : certified 3389749929951 3312223488000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry2202 : certified 98302747968579 96164888601600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2203 : certified 2850779691088791 2788892176896000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2204 : certified 116887928619 110407449600 [29, 37] := branch (tc entry2201 (tc entry2202 (tc entry2203 (ce (by decide)))))

private lemma entry2205 : certified 77964248388873 76319149536000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2206 : certified 2260963203277317 2215799308195200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2207 : certified 2688422358237 2543971651200 [29, 37] := branch (tc entry2205 (tc entry2206 (ce (by decide))))

private lemma entry2208 : certified 1793177712944079 1755478448640000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2209 : certified 61833714239451 58515948288000 [29, 37] := branch (tc entry2208 (ce (by decide)))

private lemma entry2210 : certified 5082083853 4600310400 [23, 29, 37] := branch (tc entry2204 (tc entry2207 (tc entry2209 (ce (by decide)))))

private lemma entry2211 : certified 57625748809167 56491811712000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2212 : certified 1671146715465843 1640145600038400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2213 : certified 1987094786523 1883060390400 [29, 37] := branch (tc entry2211 (tc entry2212 (ce (by decide))))

private lemma entry2214 : certified 1325392222610841 1301665494864000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2215 : certified 45703180090029 43388849828800 [29, 37] := branch (tc entry2214 (ce (by decide)))

private lemma entry2216 : certified 86395425501 78460849600 [23, 29, 37] := branch (tc entry2213 (tc entry2215 (ce (by decide))))

private lemma entry2217 : certified 979637729755839 960544811520000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2218 : certified 33780611370891 32018160384000 [29, 37] := branch (tc entry2217 (ce (by decide)))

private lemma entry2219 : certified 1468722233517 1334090016000 [23, 29, 37] := branch (tc entry2218 (ce (by decide)))

private lemma entry2220 : certified 298946109 255572800 [17, 23, 29, 37] := branch (tc entry2210 (tc entry2216 (tc entry2219 (ce (by decide)))))

private lemma entry2221 : certified 37287249229461 36459362304000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2222 : certified 1081330227654369 1058536818892800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2223 : certified 1285767214809 1215312076800 [29, 37] := branch (tc entry2221 (tc entry2222 (ce (by decide))))

private lemma entry2224 : certified 857606732277603 840084473088000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2225 : certified 29572645940607 28002815769600 [29, 37] := branch (tc entry2224 (ce (by decide)))

private lemma entry2226 : certified 55902922383 50638003200 [23, 29, 37] := branch (tc entry2223 (tc entry2225 (ce (by decide))))

private lemma entry2227 : certified 633883236900837 621834679296000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2228 : certified 21858042651753 20727822643200 [29, 37] := branch (tc entry2227 (ce (by decide)))

private lemma entry2229 : certified 14579314448719251 14328107402112000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2230 : certified 502734980990319 477603580070400 [29, 37] := branch (tc entry2229 (ce (by decide)))

private lemma entry2231 : certified 950349680511 863659276800 [23, 29, 37] := branch (tc entry2228 (tc entry2230 (ce (by decide))))

private lemma entry2232 : certified 10776015027314229 10573215068160000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2233 : certified 371586725079801 352440502272000 [29, 37] := branch (tc entry2232 (ce (by decide)))

private lemma entry2234 : certified 16155944568687 14685020928000 [23, 29, 37] := branch (tc entry2233 (ce (by decide)))

private lemma entry2235 : certified 3288407199 2813222400 [17, 23, 29, 37] := branch (tc entry2226 (tc entry2231 (tc entry2234 (ce (by decide)))))

private lemma entry2236 : certified 410159741524071 401077889280000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2237 : certified 11894632504198059 11644628052096000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2238 : certified 14143439362899 13369262976000 [29, 37] := branch (tc entry2236 (tc entry2237 (ce (by decide))))

private lemma entry2239 : certified 9433674055053633 9241503032160000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2240 : certified 325299105346677 308050101072000 [29, 37] := branch (tc entry2239 (ce (by decide)))

private lemma entry2241 : certified 614932146213 557052624000 [23, 29, 37] := branch (tc entry2238 (tc entry2240 (ce (by decide))))

private lemma entry2242 : certified 6972715605909207 6840606222720000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2243 : certified 240438469169283 228020207424000 [29, 37] := branch (tc entry2242 (ce (by decide)))

private lemma entry2244 : certified 10453846485621 9500841976000 [23, 29, 37] := branch (tc entry2243 (ce (by decide)))

private lemma entry2245 : certified 36172479189 30947368000 [17, 23, 29, 37] := branch (tc entry2241 (tc entry2244 (ce (by decide))))

private lemma entry2246 : certified 4511757156764781 4411881686016000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2247 : certified 155577832991889 147062722867200 [29, 37] := branch (tc entry2246 (ce (by decide)))

private lemma entry2248 : certified 6764253608343 6127613452800 [23, 29, 37] := branch (tc entry2247 (ce (by decide)))

private lemma entry2249 : certified 397897271079 340422969600 [17, 23, 29, 37] := branch (tc entry2248 (ce (by decide)))

private lemma entry2250 : certified 2470629 1921600 [11, 17, 23, 29, 37] := branch (tc entry2200 (tc entry2220 (tc entry2235 (tc entry2245 (tc entry2249 (ce (by decide)))))))

private lemma entry2251 : certified 2157113591787 2091930935040 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))))

private lemma entry2252 : certified 62556294161823 60735728147328 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry2253 : certified 1814132530692867 1761405847303680 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry2254 : certified 74383227303 69731031168 [29, 37] := branch (tc entry2251 (tc entry2252 (tc entry2253 (ce (by decide)))))

private lemma entry2255 : certified 49613612611101 48201575294880 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 5439 0 (by decide)) (ce (by decide))))

private lemma entry2256 : certified 1438794765721929 1399452402728016 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry2257 : certified 1710814227969 1606719176496 [29, 37] := branch (tc entry2255 (tc entry2256 (ce (by decide))))

private lemma entry2258 : certified 1141113090055323 1108723395571200 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry2259 : certified 39348727243287 36957446519040 [29, 37] := branch (tc entry2258 (ce (by decide)))

private lemma entry2260 : certified 3234053361 2905459632 [23, 29, 37] := branch (tc entry2254 (tc entry2257 (tc entry2259 (ce (by decide)))))

private lemma entry2261 : certified 36670931060379 35679044280960 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry2262 : certified 1063457000750991 1035881585623872 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2263 : certified 1264514864151 1189301476032 [29, 37] := branch (tc entry2261 (tc entry2262 (ce (by decide))))

private lemma entry2264 : certified 843431414388717 822104645307120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2265 : certified 29083841875473 27403488176904 [29, 37] := branch (tc entry2264 (ce (by decide)))

private lemma entry2266 : certified 54978907137 49554228168 [23, 29, 37] := branch (tc entry2263 (tc entry2265 (ce (by decide))))

private lemma entry2267 : certified 623405828026443 606659971161600 [37] := branch (tc (fun _=>quick 3219 0 (by decide)) (ce (by decide)))

private lemma entry2268 : certified 21496752690567 20221999038720 [29, 37] := branch (tc entry2267 (ce (by decide)))

private lemma entry2269 : certified 14338334044608189 13978456835515200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2270 : certified 494425311883041 465948561183840 [29, 37] := branch (tc entry2269 (ce (by decide)))

private lemma entry2271 : certified 934641421329 842583293280 [23, 29, 37] := branch (tc entry2268 (tc entry2270 (ce (by decide))))

private lemma entry2272 : certified 10597899076449531 10313335728132480 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry2273 : certified 365444795739639 343777857604416 [29, 37] := branch (tc entry2272 (ce (by decide)))

private lemma entry2274 : certified 15888904162593 14324077400184 [23, 29, 37] := branch (tc entry2273 (ce (by decide)))

private lemma entry2275 : certified 190238433 161414424 [17, 23, 29, 37] := branch (tc entry2260 (tc entry2266 (tc entry2271 (tc entry2274 (ce (by decide))))))

private lemma entry2276 : certified 23728249509657 23185567863360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2277 : certified 688119235780053 673154320299552 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2278 : certified 818215500333 772852262112 [29, 37] := branch (tc entry2276 (tc entry2277 (ce (by decide))))

private lemma entry2279 : certified 545749738722111 534234126184920 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2280 : certified 15826742422941219 15510597463568844 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2281 : certified 18818956507659 17807804206164 [29, 37] := branch (tc entry2279 (tc entry2280 (ce (by decide))))

private lemma entry2282 : certified 12552243990608553 12288350967580800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2283 : certified 432835999676157 409611698919360 [29, 37] := branch (tc entry2282 (ce (by decide)))

private lemma entry2284 : certified 35574586971 32202177588 [23, 29, 37] := branch (tc entry2278 (tc entry2281 (tc entry2283 (ce (by decide)))))

private lemma entry2285 : certified 403380241664169 395442740780640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2286 : certified 11698027008260901 11481020907331248 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2287 : certified 13909663505661 13181424692688 [29, 37] := branch (tc entry2285 (tc entry2286 (ce (by decide))))

private lemma entry2288 : certified 9277745558275887 9111659818820580 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2289 : certified 319922260630203 303721993960686 [29, 37] := branch (tc entry2288 (ce (by decide)))

private lemma entry2290 : certified 604767978507 549226028862 [23, 29, 37] := branch (tc entry2287 (tc entry2289 (ce (by decide))))

private lemma entry2291 : certified 6857464108290873 6723814680374400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2292 : certified 236464279596237 224127156012480 [29, 37] := branch (tc entry2291 (ce (by decide)))

private lemma entry2293 : certified 10281055634619 9338631500520 [23, 29, 37] := branch (tc entry2292 (ce (by decide)))

private lemma entry2294 : certified 2092622763 1789009866 [17, 23, 29, 37] := branch (tc entry2284 (tc entry2290 (tc entry2293 (ce (by decide)))))

private lemma entry2295 : certified 261010744606227 255215574074880 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2296 : certified 7569311593580583 7409758833974016 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2297 : certified 9000370503663 8507185802496 [29, 37] := branch (tc entry2295 (tc entry2296 (ce (by decide))))

private lemma entry2298 : certified 6003247125943221 5880592185975360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2299 : certified 207008521584249 196019739532512 [29, 37] := branch (tc entry2298 (ce (by decide)))

private lemma entry2300 : certified 391320456681 354466075104 [23, 29, 37] := branch (tc entry2297 (tc entry2299 (ce (by decide))))

private lemma entry2301 : certified 4437182658305859 4352843402277120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2302 : certified 153006298562271 145094780075904 [29, 37] := branch (tc entry2301 (ce (by decide)))

private lemma entry2303 : certified 6652447763577 6045615836496 [23, 29, 37] := branch (tc entry2302 (ce (by decide)))

private lemma entry2304 : certified 23018850393 19692559728 [17, 23, 29, 37] := branch (tc entry2300 (tc entry2303 (ce (by decide))))

private lemma entry2305 : certified 2871118190668497 2807545642401600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2306 : certified 99004075540293 93584854746720 [29, 37] := branch (tc entry2305 (ce (by decide)))

private lemma entry2307 : certified 4304525023491 3899368947780 [23, 29, 37] := branch (tc entry2306 (ce (by decide)))

private lemma entry2308 : certified 253207354323 216631608210 [17, 23, 29, 37] := branch (tc entry2307 (ce (by decide)))

private lemma entry2309 : certified 17294403 13451202 [11, 17, 23, 29, 37] := branch (tc entry2275 (tc entry2294 (tc entry2304 (tc entry2308 (ce (by decide))))))

private lemma entry2310 : certified 15099795142509 14643516856320 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry2311 : certified 437894059132761 425150106061824 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry2312 : certified 12698927714850069 12329841193021440 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry2313 : certified 520682591121 488117228544 [29, 37] := branch (tc entry2310 (tc entry2311 (tc entry2312 (ce (by decide)))))

private lemma entry2314 : certified 347295288277707 337411034231040 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 1617 0 (by decide)) (ce (by decide))))

private lemma entry2315 : certified 10071563360053503 9796167027174528 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry2316 : certified 11975699595783 11247034474368 [29, 37] := branch (tc entry2314 (tc entry2315 (ce (by decide))))

private lemma entry2317 : certified 7987791630387261 7761063933849600 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry2318 : certified 275441090703009 258702131128320 [29, 37] := branch (tc entry2317 (ce (by decide)))

private lemma entry2319 : certified 22638373527 20338217856 [23, 29, 37] := branch (tc entry2313 (tc entry2316 (tc entry2318 (ce (by decide)))))

private lemma entry2320 : certified 256696517422653 249753315271680 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry2321 : certified 7444199005256937 7251171253387776 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2322 : certified 8851604049057 8325110509056 [29, 37] := branch (tc entry2320 (tc entry2321 (ce (by decide))))

private lemma entry2323 : certified 5904019900721019 5754732639384960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2324 : certified 203586893128311 191824421312832 [29, 37] := branch (tc entry2323 (ce (by decide)))

private lemma entry2325 : certified 384852349959 346879604544 [23, 29, 37] := branch (tc entry2322 (tc entry2324 (ce (by decide))))

private lemma entry2326 : certified 4363840796185101 4246619888332800 [37] := branch (tc (fun _=>quick 957 0 (by decide)) (ce (by decide)))

private lemma entry2327 : certified 150477268833969 141553996277760 [29, 37] := branch (tc entry2326 (ce (by decide)))

private lemma entry2328 : certified 6542489949303 5898083178240 [23, 29, 37] := branch (tc entry2327 (ce (by decide)))

private lemma entry2329 : certified 1331669031 1129900992 [17, 23, 29, 37] := branch (tc entry2319 (tc entry2325 (tc entry2328 (ce (by decide)))))

private lemma entry2330 : certified 166097746567599 162298978490880 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2331 : certified 4816834650460371 4712080342185216 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2332 : certified 5727508502331 5409965949696 [29, 37] := branch (tc entry2330 (tc entry2331 (ce (by decide))))

private lemma entry2333 : certified 3820248171054777 3739638962727360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2334 : certified 131732695553613 124654632090912 [29, 37] := branch (tc entry2333 (ce (by decide)))

private lemma entry2335 : certified 249022108797 225415247904 [23, 29, 37] := branch (tc entry2332 (tc entry2334 (ce (by decide))))

private lemma entry2336 : certified 2823661691649183 2768099244261120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2337 : certified 97367644539627 92269974808704 [29, 37] := branch (tc entry2336 (ce (by decide)))

private lemma entry2338 : certified 4233375849549 3844582283696 [23, 29, 37] := branch (tc entry2337 (ce (by decide)))

private lemma entry2339 : certified 14648359341 12523069328 [17, 23, 29, 37] := branch (tc entry2335 (tc entry2338 (ce (by decide))))

private lemma entry2340 : certified 1827075212243589 1786509056471040 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2341 : certified 63002593525641 59550301882368 [29, 37] := branch (tc entry2340 (ce (by decide)))

private lemma entry2342 : certified 2739243196767 2481262578432 [23, 29, 37] := branch (tc entry2341 (ce (by decide)))

private lemma entry2343 : certified 161131952751 137847921024 [17, 23, 29, 37] := branch (tc entry2342 (ce (by decide)))

private lemma entry2344 : certified 121060821 94158416 [11, 17, 23, 29, 37] := branch (tc entry2329 (tc entry2339 (tc entry2343 (ce (by decide)))))

private lemma entry2345 : certified 105698565997563 102504618305280 [37] := branch (tc (fun _=>quick 305844092771173 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry2346 : certified 3065258413929327 2976050751463296 [37] := branch (tc (fun _=>quick 11706519665659625 0 (by decide)) (ce (by decide)))

private lemma entry2347 : certified 3644778137847 3416820610176 [29, 37] := branch (tc entry2345 (tc entry2346 (ce (by decide))))

private lemma entry2348 : certified 2431067017943949 2361877246784160 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry2349 : certified 83829897170481 78729241559472 [29, 37] := branch (tc entry2348 (ce (by decide)))

private lemma entry2350 : certified 158468614689 142367525424 [23, 29, 37] := branch (tc entry2347 (tc entry2349 (ce (by decide))))

private lemma entry2351 : certified 1796875621958571 1748273212206720 [37] := branch (tc (fun _=>quick 7965336910969109 0 (by decide)) (ce (by decide)))

private lemma entry2352 : certified 61961228343399 58275773740224 [29, 37] := branch (tc entry2351 (ce (by decide)))

private lemma entry2353 : certified 2693966449713 2428157239176 [23, 29, 37] := branch (tc entry2352 (ce (by decide)))

private lemma entry2354 : certified 9321683217 7909306968 [17, 23, 29, 37] := branch (tc entry2350 (tc entry2353 (ce (by decide))))

private lemma entry2355 : certified 1162684225973193 1136092852883520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2356 : certified 40092559516317 37869761762784 [29, 37] := branch (tc entry2355 (ce (by decide)))

private lemma entry2357 : certified 1743154761579 1577906740116 [23, 29, 37] := branch (tc entry2356 (ce (by decide)))

private lemma entry2358 : certified 102538515387 87661485562 [17, 23, 29, 37] := branch (tc entry2357 (ce (by decide)))

private lemma entry2359 : certified 12789526485705123 12505563433244160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2360 : certified 441018154679487 416852114441472 [29, 37] := branch (tc entry2359 (ce (by decide)))

private lemma entry2361 : certified 19174702377369 17368838101728 [23, 29, 37] := branch (tc entry2360 (ce (by decide)))

private lemma entry2362 : certified 1127923669257 964935450096 [17, 23, 29, 37] := branch (tc entry2361 (ce (by decide)))

private lemma entry2363 : certified 847425747 659108914 [11, 17, 23, 29, 37] := branch (tc entry2354 (tc entry2358 (tc entry2362 (ce (by decide)))))

private lemma entry2364 : certified 739889961982941 717532328448000 [37] := branch (tc (fun _=>quick 7852914141265459 0 (by decide)) (ce (by decide)))

private lemma entry2365 : certified 25513446964929 23917744281600 [29, 37] := branch (tc entry2364 (ce (by decide)))

private lemma entry2366 : certified 1109280302823 996572678400 [23, 29, 37] := branch (tc entry2365 (ce (by decide)))

private lemma entry2367 : certified 12578129353709997 12237912490752000 [37] := branch (tc (fun _=>quick 3253902876737027 0 (by decide)) (ce (by decide)))

private lemma entry2368 : certified 433728598403793 407930416358400 [29, 37] := branch (tc entry2367 (ce (by decide)))

private lemma entry2369 : certified 18857765147991 16997100681600 [23, 29, 37] := branch (tc entry2368 (ce (by decide)))

private lemma entry2370 : certified 65251782519 55365148800 [17, 23, 29, 37] := branch (tc entry2366 (tc entry2369 (ce (by decide))))

private lemma entry2371 : certified 8138789581812351 7952649973632000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2372 : certified 280647916614219 265088332454400 [29, 37] := branch (tc entry2371 (ce (by decide)))

private lemma entry2373 : certified 12202083331053 11045347185600 [23, 29, 37] := branch (tc entry2372 (ce (by decide)))

private lemma entry2374 : certified 717769607709 613630399200 [17, 23, 29, 37] := branch (tc entry2373 (ce (by decide)))

private lemma entry2375 : certified 5931980229 4613762400 [11, 17, 23, 29, 37] := branch (tc entry2370 (tc entry2374 (ce (by decide))))

private lemma entry2376 : certified 5179229733880587 5022726299447040 [37] := branch (tc (fun _=>quick 25389680051557237 0 (by decide)) (ce (by decide)))

private lemma entry2377 : certified 178594128754503 167424209981568 [29, 37] := branch (tc entry2376 (ce (by decide)))

private lemma entry2378 : certified 7764962119761 6976008749232 [23, 29, 37] := branch (tc entry2377 (ce (by decide)))

private lemma entry2379 : certified 456762477633 387556041624 [17, 23, 29, 37] := branch (tc entry2378 (ce (by decide)))

private lemma entry2380 : certified 41523861603 32296336802 [11, 17, 23, 29, 37] := branch (tc entry2379 (ce (by decide)))

private lemma row : certified 3 2 [7, 11, 17, 23, 29, 37] := branch (tc entry671 (tc entry1190 (tc entry1580 (tc entry1853 (tc entry2034 (tc entry2165 (tc entry2250 (tc entry2309 (tc entry2344 (tc entry2363 (tc entry2375 (tc entry2380 (ce (by decide))))))))))))))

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
    (rel : B*M = A*3) (cop : A.Coprime 3)
    (mx : bounded (W*p) M) (smallM : M < W*W) (dp : p ∣ M) (pp : 0 < p) (pw : p ≤ W) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (cap : 2*B+3*L ≤ 3*S)
    (small : ∀ E : ℕ, 0 < E → 2 ∣ E → E < L → 2*A*3+E = sig (A*3) → hits b E)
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
  have he : 2*A*3+E = sig (A*3) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 3 = 4 by decide] at val
  have defA := sig_def np (by decide : 1 < 3) (show A*3 ∣ B*M by rw [rel]) defi
  have h6 : 2 ∣ E := by omega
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

private def start : Finset ℕ := {1,3,7,11,17,21,23}
private lemma initial : band start 17 := by
  intro i lo hi
  change i+17 ≤ 83 at hi
  have u : i ≤ 66 := by omega
  interval_cases i
  · exact ⟨{17},by decide,by decide⟩
  · exact ⟨{1,17},by decide,by decide⟩
  · exact ⟨{1,7,11},by decide,by decide⟩
  · exact ⟨{3,17},by decide,by decide⟩
  · exact ⟨{21},by decide,by decide⟩
  · exact ⟨{1,21},by decide,by decide⟩
  · exact ⟨{23},by decide,by decide⟩
  · exact ⟨{1,23},by decide,by decide⟩
  · exact ⟨{1,3,21},by decide,by decide⟩
  · exact ⟨{3,23},by decide,by decide⟩
  · exact ⟨{1,3,23},by decide,by decide⟩
  · exact ⟨{7,21},by decide,by decide⟩
  · exact ⟨{1,7,21},by decide,by decide⟩
  · exact ⟨{7,23},by decide,by decide⟩
  · exact ⟨{1,7,23},by decide,by decide⟩
  · exact ⟨{11,21},by decide,by decide⟩
  · exact ⟨{1,11,21},by decide,by decide⟩
  · exact ⟨{11,23},by decide,by decide⟩
  · exact ⟨{1,11,23},by decide,by decide⟩
  · exact ⟨{1,3,11,21},by decide,by decide⟩
  · exact ⟨{3,11,23},by decide,by decide⟩
  · exact ⟨{17,21},by decide,by decide⟩
  · exact ⟨{1,17,21},by decide,by decide⟩
  · exact ⟨{17,23},by decide,by decide⟩
  · exact ⟨{1,17,23},by decide,by decide⟩
  · exact ⟨{1,3,17,21},by decide,by decide⟩
  · exact ⟨{3,17,23},by decide,by decide⟩
  · exact ⟨{21,23},by decide,by decide⟩
  · exact ⟨{1,21,23},by decide,by decide⟩
  · exact ⟨{1,7,17,21},by decide,by decide⟩
  · exact ⟨{3,21,23},by decide,by decide⟩
  · exact ⟨{1,3,21,23},by decide,by decide⟩
  · exact ⟨{11,17,21},by decide,by decide⟩
  · exact ⟨{1,11,17,21},by decide,by decide⟩
  · exact ⟨{7,21,23},by decide,by decide⟩
  · exact ⟨{1,7,21,23},by decide,by decide⟩
  · exact ⟨{1,3,11,17,21},by decide,by decide⟩
  · exact ⟨{3,7,21,23},by decide,by decide⟩
  · exact ⟨{11,21,23},by decide,by decide⟩
  · exact ⟨{1,11,21,23},by decide,by decide⟩
  · exact ⟨{1,7,11,17,21},by decide,by decide⟩
  · exact ⟨{3,11,21,23},by decide,by decide⟩
  · exact ⟨{1,3,11,21,23},by decide,by decide⟩
  · exact ⟨{1,3,7,11,17,21},by decide,by decide⟩
  · exact ⟨{17,21,23},by decide,by decide⟩
  · exact ⟨{1,17,21,23},by decide,by decide⟩
  · exact ⟨{1,7,11,21,23},by decide,by decide⟩
  · exact ⟨{3,17,21,23},by decide,by decide⟩
  · exact ⟨{1,3,17,21,23},by decide,by decide⟩
  · exact ⟨{1,3,7,11,21,23},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 7, 11, 17, 21, 23, 29, 33, 37, 51, 69, 77, 87, 111, 119, 161, 187, 203, 231, 253, 259, 319, 357, 391, 407, 483, 493, 561, 609, 629, 667, 759, 777, 851, 957, 1073, 1173, 1221, 1309, 1479, 1771, 1887, 2001, 2233, 2553, 2737, 2849, 3219, 3451, 3927, 4301, 4403, 4669, 5313, 5423, 5957, 6699, 6919, 7337, 7511, 8211, 8547, 9361, 10353, 11339, 11803, 12903, 13209, 14007, 14467, 16269, 17871, 18241, 20757, 22011, 22533, 24679, 28083, 30107, 34017, 35409, 37961, 43401, 48433, 51359, 54723, 65527, 74037, 79373, 82621, 90321, 101269, 113883, 124729, 127687, 145299, 154077, 159137, 172753, 196581, 200651, 238119, 247863, 271469, 303807, 374187, 383061, 419543, 477411, 518259, 601953, 814407, 873103, 1113959, 1258629, 1404557, 1900283, 2619309, 2936801, 3341877, 4213671, 4614973, 5700849, 8810403, 13844919, 32304811]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 96914433 21 17 92197887 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (lo : E < 17)
    (he : 2*A*3+E = sig (A*3)) (ho : Odd A) (mult : 4 ∣ sig (A*3))
    (ne : sig (A*3) ≠ 2*(A*3)+6) (tiny : sig (A*3) ≠ 2*(A*3)+2) : E=10 ∨ E=14 := by
  obtain ⟨v,hv⟩ := ho
  omega

set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 41 ≤ p) (hq : p+2 ≤ q)
    (c d e f g h a b : ℕ) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 3*7^c*11^d*17^e*23^f*29^g*37^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 3*7^c*11^d*17^e*23^f*29^g*37^h
  let D := 2*geomSum 7 c*geomSum 11 d*geomSum 17 e*geomSum 23 f*geomSum 29 g*geomSum 37 h
  let m := p^a*q^b
  have em : n = 1*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 96914433 ≤ 1*N := Nat.mul_le_mul_left 1 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.le_self_pow hc.ne' 7)) (Nat.le_self_pow hd.ne' 11))
      (Nat.le_self_pow he.ne' 17)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 29)) (Nat.le_self_pow hh.ne' 37))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 41^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 7 := by
    by_contra! high
    have low : 41^9 ≤ m := by
      rw [show 41^9=41^8*41 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 96914433*41^9).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 41 ≤ x) : (1*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 41) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=1) (by decide) (by decide)).mul_left
      (((((((sm (i:=3) (by decide) (by decide)).mul_left ((sm (i:=7) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=11) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=17) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=29) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=37) (by decide) (by decide)).pow_left _))
  have sv : sig (1*N) = 2*D := by
    have base : sig 3 = 4 := by decide
    rw [show 1*N = 3*7^c*11^d*17^e*23^f*29^g*37^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (3*7^c*11^d*17^e*23^f*29^g) (37^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d*17^e*23^f) (29^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d*17^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d) (17^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c) (11^d) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3) (7^c) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 7),
      sigSum (by norm_num : Nat.Prime 11),
      sigSum (by norm_num : Nat.Prime 17),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 29),
      sigSum (by norm_num : Nat.Prime 37)]
    ring
  have sys : sig (1*N*m) = 2*D*(geomSum p a*geomSum q b) := by
    have cm : (1*N).Coprime m := ((cop P hp).pow_right _).mul_right ((cop Q (by omega)).pow_right _)
    rw [sig_mul cm,sv]
    unfold m
    rw [sig_mul ((((Nat.coprime_primes P Q).mpr (by omega)).pow_left a).pow_right b),sigSum P,sigSum Q]
  have dt : D<N := by
    have lo : 1 < p^a := lt_of_lt_of_le (by omega) (Nat.le_self_pow ha.ne' _)
    have s := sig_def hw.1.pos lo (show 1*N*p^a ∣ 1*N*m from Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)) defi
    rw [sv] at s
    clear * - s; omega
  have df : D*geomSum p a < N*p^a := by
    have lo : 1<q^b := by omega
    have ss := sig_def hw.1.pos lo (show 1*N*p^a*q^b ∣ 1*N*m by rw [mul_assoc]) defi
    rw [sig_mul ((cop P hp).pow_right _),sv,sigSum P] at ss
    nlinarith only [ss]
  have cert : certified N D [] := row c hc (by decide) d hd (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
  have lim : 1*N*41^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,gap,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(1*N*m) < sig (1*N*m) := by
      have up : 1*N*m < wt (1*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 96914433 vl (by decide)
  have ratio : N*40^2 < D*41^2 := by
    have t := Nat.mul_le_mul (geomRate (show 40+1≤p by omega) a) (geomRate (show 40+1≤q by omega) b)
    have r : 40^2*(geomSum p a * geomSum q b) ≤ 41^2*(p^a*q^b) := by convert t using 1 <;> ring
    have act := Nat.mul_lt_mul_of_pos_left ab (by decide : 0<40^2)
    by_contra! hbad
    nlinarith only [act,Nat.mul_le_mul_left D r,Nat.mul_le_mul_right (p^a*q^b) hbad]
  have mult : 4 ∣ sig (1*N*m) := by
    rw [sys]
    have x : 2 ∣ D := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl 2) _) _) _) _) _) _
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl 2) x) _
  have tiny : sig (1*N*m) ≠ 2*(1*N*m)+2 := by
    intro eq
    rw [sys] at eq
    have e : N*m+1 = D*(geomSum p a*geomSum q b) := by nlinarith only [eq]
    have h := (gap ratio).1 m (geomSum p a*geomSum q b) (by unfold m; positivity) (by simpa using top)
    exact h e
  have upperGap : sig (1*N*m) ≠ 2*(1*N*m)+26 := by
    intro eq
    rw [sys] at eq
    have e : N*m+13 = D*(geomSum p a*geomSum q b) := by nlinarith only [eq]
    have h := (gap ratio).2 m (geomSum p a*geomSum q b) (by unfold m; positivity) (by simpa using top)
    exact h e
  have ne : sig (1*N*m) ≠ 2*(1*N*m)+6 := by
    intro eq
    rw [sys] at eq
    unfold m at eq top
    refine bar a ha ah p (q^b) (geomSum q b) hp P pm df ?_ ?_ ?_ (singlePower hb Q.one_lt)
    · intro u lu
      have t := Nat.mul_le_mul (geomRate lu a) (geomRate (show u+1≤q by omega) b)
      convert t using 1 <;> ring
    · convert top using 1 <;> ring
    · nlinarith only [eq]
  let M := 7^(c-1)*11^(d-1)*17^(e-1)*23^(f-1)*29^(g-1)*37^(h-1)*m
  have en : 1*N*m = 96914433*M := by
    unfold N M
    conv_lhs => rw [← Nat.sub_add_cancel hc,← Nat.sub_add_cancel hd,← Nat.sub_add_cancel he,← Nat.sub_add_cancel hf,← Nat.sub_add_cancel hg,← Nat.sub_add_cancel hh,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ]
    ring
  rw [en] at hw defi top mult ne tiny upperGap
  have small : M < 4000000*4000000 := by clear * - top; omega
  have dm : m ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have pw : p ≤ 4000000 := by
    have lc : p*p ≤ m := Nat.mul_le_mul (Nat.le_self_pow ha.ne' _) pm
    by_contra! high
    exact small.not_ge ((Nat.mul_le_mul high.le high.le).trans (lc.trans dm))
  have bound : bounded (4000000*p) M := bound_prod
    (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num : Nat.Prime 7) (by omega) _) (bound_pwr (by norm_num : Nat.Prime 11) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 17) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 23) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 29) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 37) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 3 < x) : x.Coprime 3 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)
  have co : (32304811*M).Coprime 3 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 96914433*M = 32304811*M*3 := by ring
  rw [rel] at ne mult tiny upperGap
  refine concludeBand rel co bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (32304811*M) := (show Odd 32304811 by decide).mul
    (((((((show Odd 7 by decide).pow.mul (show Odd 11 by decide).pow).mul (show Odd 17 by decide).pow).mul (show Odd 23 by decide).pow).mul (show Odd 29 by decide).pow).mul (show Odd 37 by decide).pow).mul ((P.odd_of_ne_two (by omega)).pow.mul (Q.odd_of_ne_two (by omega)).pow))
  rcases smallB pos lo hE oddN mult ne tiny with rfl|rfl
  · exact ⟨{3,7},by decide,by decide⟩
  · exact ⟨{3,11},by decide,by decide⟩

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
  closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 1, false), (37, 1, false)] 39 2 (10 ^ 21) := by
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
  have nextP : 41 ≤ p := by
    by_contra! h
    change 39 ≤ p at hp
    interval_cases p <;> revert P <;> decide
  have eq0 : 1 = e0 := g0 rfl
  subst e0
  intro n top hw hd
  have en : n = 3*7^e1*11^e2*17^e3*23^e4*29^e5*37^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q nextP hq e1 e2 e3 e4 e5 e6 a b he1 he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := caseK
