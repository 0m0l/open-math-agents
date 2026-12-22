import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private lemma entry0 : safe 103598187 100859904 1 41 18 :=
  scan_sound 103598187 100859904 1 41 [(21,0),(33,0),(3,0),(377973895,127),(7,0),(3,0),(723399877,100),(5,0),(3,0),(260070091,81),(93,0),(3,0),(5,0),(51,0),(3,0),(1443480175,56),(111,0),(3,0)] (by decide)
private lemma entry1 : barrier 103598187 100859904 1 := block (n:=18) entry0 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry2 : safe 103598187 100859904 2 41 18 :=
  scan_sound 103598187 100859904 2 41 [(54628535993,1),(35242443281,0),(3,0),(111,0),(7,0),(3,0),(21,0),(5,0),(3,0),(38879917745,0),(125345553473,1),(3,0),(5,0),(651,0),(3,0),(139558824089,0),(33050670713,0),(3,0)] (by decide)
private lemma entry3 : barrier 103598187 100859904 2 := block (n:=18) entry2 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry4 : safe 103598187 100859904 3 41 18 :=
  scan_sound 103598187 100859904 3 41 [(21,0),(1221,0),(3,0),(51,0),(7,0),(3,0),(518977568557,0),(5,0),(3,0),(4244435173891,0),(93,0),(3,0),(5,0),(51,0),(3,0),(10521198551071,0),(111,0),(3,0)] (by decide)
private lemma entry5 : barrier 103598187 100859904 3 := block (n:=18) entry4 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry6 : safe 103598187 100859904 4 41 18 :=
  scan_sound 103598187 100859904 4 41 [(28443064265129,0),(55499871435161,0),(3,0),(1023,0),(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(153883668066809,0),(3,0),(5,0),(244544295177209,0),(3,0),(33,0),(565354761556265,0),(3,0)] (by decide)
private lemma entry7 : barrier 103598187 100859904 4 := block (n:=18) entry6 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry8 : safe 103598187 100859904 5 41 18 :=
  scan_sound 103598187 100859904 5 41 [(21,0),(33,0),(3,0),(777,0),(7,0),(3,0),(21,0),(5,0),(3,0),(21,0),(651,0),(3,0),(5,0),(11067,0),(3,0),(2770813195236559,0),(777,0),(3,0)] (by decide)
private lemma entry9 : barrier 103598187 100859904 5 := block (n:=18) entry8 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry10 : safe 103598187 100859904 6 41 16 :=
  scan_sound 103598187 100859904 6 41 [(87508531156200857,0),(21,0),(3,0),(340276712160179177,0),(7,0),(3,0),(106255883190167585,0),(5,0),(3,0),(406561459064407361,0),(1611145157405748209,0),(3,0),(5,0),(1479358763830360817,0),(3,0),(21,0)] (by decide)
private lemma entry11 : barrier 103598187 100859904 6 := block (n:=16) entry10 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry12 : safe 103598187 100859904 7 41 1 :=
  scan_sound 103598187 100859904 7 41 [(21,0)] (by decide)
private lemma entry13 : barrier 103598187 100859904 7 := block (n:=1) entry12 (by decide)
private lemma entry14 : certified 103598187 100859904 [] := by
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

private lemma entry15 : certified 2799951 2654208 [37] := branch (tc entry14 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 8416691441 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (tc (fun _=>quick 467276595223589 0 (by decide)) (tc (fun _=>quick 52532786382023681 0 (by decide)) (ce (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry16 : safe 3211543797 3129808896 1 41 19 :=
  scan_sound 3211543797 3129808896 1 41 [(21,0),(33,0),(3,0),(39142581913,0),(7,0),(3,0),(696819355,0),(5,0),(3,0),(13569572821,0),(93,0),(3,0),(5,0),(51,0),(3,0),(49186485169,0),(111,0),(3,0),(7,0)] (by decide)
private lemma entry17 : barrier 3211543797 3129808896 1 := block (n:=19) entry16 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry18 : safe 3211543797 3129808896 2 41 19 :=
  scan_sound 3211543797 3129808896 2 41 [(561004994087,0),(1582899240911,0),(3,0),(111,0),(7,0),(3,0),(21,0),(5,0),(3,0),(1407512313647,0),(1826035986335,0),(3,0),(5,0),(651,0),(3,0),(1829368105031,0),(2131409725031,0),(3,0),(7,0)] (by decide)
private lemma entry19 : barrier 3211543797 3129808896 2 := block (n:=19) entry18 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry20 : safe 3211543797 3129808896 3 41 19 :=
  scan_sound 3211543797 3129808896 3 41 [(21,0),(1221,0),(3,0),(51,0),(7,0),(3,0),(24588251359027,0),(5,0),(3,0),(211632286773661,0),(93,0),(3,0),(5,0),(51,0),(3,0),(17625504030721,0),(111,0),(3,0),(7,0)] (by decide)
private lemma entry21 : barrier 3211543797 3129808896 3 := block (n:=19) entry20 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry22 : safe 3211543797 3129808896 4 41 19 :=
  scan_sound 3211543797 3129808896 4 41 [(1930985489599799,0),(397762740870983,0),(3,0),(1023,0),(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(7401004729799399,0),(3,0),(5,0),(11667660290293991,0),(3,0),(33,0),(406611564787127,0),(3,0),(7,0)] (by decide)
private lemma entry23 : barrier 3211543797 3129808896 4 := block (n:=19) entry22 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry24 : safe 3211543797 3129808896 5 41 19 :=
  scan_sound 3211543797 3129808896 5 41 [(21,0),(33,0),(3,0),(777,0),(7,0),(3,0),(21,0),(5,0),(3,0),(21,0),(651,0),(3,0),(5,0),(11067,0),(3,0),(641943101412554065,0),(777,0),(3,0),(7,0)] (by decide)
private lemma entry25 : barrier 3211543797 3129808896 5 := block (n:=19) entry24 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry26 : safe 3211543797 3129808896 6 41 2 :=
  scan_sound 3211543797 3129808896 6 41 [(2370894261385016135,0),(21,0)] (by decide)
private lemma entry27 : barrier 3211543797 3129808896 6 := block (n:=2) entry26 (by decide)
private lemma entry28 : barrier 3211543797 3129808896 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry29 : certified 3211543797 3129808896 [] := by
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

private lemma entry30 : certified 86798481 82363392 [37] := branch (tc entry29 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 639623657711 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (tc (fun _=>quick 64623038672760635 0 (by decide)) (ce (by decide))))))))

private lemma entry31 : certified 2690752911 2553348096 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 1221 0 (by decide)) (tc (fun _=>quick 24087 0 (by decide)) (ce (by decide)))))))

private lemma entry32 : certified 83413340241 79153873920 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry33 : certified 2585813547471 2453770174464 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry34 : certified 80160219971601 76066875491328 [37] := branch (tc (fun _=>quick 692522187626903 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry35 : certified 2484966819119631 2358073140314112 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry36 : certified 90321 82944 [31, 37] := branch (tc entry15 (tc entry30 (tc entry31 (tc entry32 (tc entry33 (tc entry34 (tc entry35 (ce (by decide)))))))))

private lemma entry37 : certified 64398873 61157376 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))))))

private lemma entry38 : certified 1996365063 1897789824 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry39 : certified 61887316953 58833395712 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 8547 0 (by decide)) (ce (by decide))))))

private lemma entry40 : certified 1918506825543 1823837178240 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))))

private lemma entry41 : certified 59473711591833 56538954436608 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry42 : certified 1843685059346823 1752707589446016 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry43 : certified 2077383 1911168 [31, 37] := branch (tc entry37 (tc entry38 (tc entry39 (tc entry40 (tc entry41 (tc entry42 (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry44 : safe 54803440923 53455749120 1 41 20 :=
  scan_sound 54803440923 53455749120 1 41 [(21,0),(33,0),(3,0),(598580030743,0),(7,0),(3,0),(159,0),(5,0),(3,0),(143416029979,0),(93,0),(3,0),(5,0),(51,0),(3,0),(305895373951,0),(111,0),(3,0),(7,0),(1135623853559,0)] (by decide)
private lemma entry45 : barrier 54803440923 53455749120 1 := block (n:=20) entry44 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry46 : safe 54803440923 53455749120 2 41 20 :=
  scan_sound 54803440923 53455749120 2 41 [(24700635732521,0),(17352600322049,0),(3,0),(111,0),(7,0),(3,0),(1113,0),(5,0),(3,0),(34088172096161,0),(13543085016881,0),(3,0),(5,0),(651,0),(3,0),(35954429015561,0),(55992497669609,0),(3,0),(7,0),(21,0)] (by decide)
private lemma entry47 : barrier 54803440923 53455749120 2 := block (n:=20) entry46 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry48 : safe 54803440923 53455749120 3 41 20 :=
  scan_sound 54803440923 53455749120 3 41 [(21,0),(1221,0),(3,0),(51,0),(7,0),(3,0),(159,0),(5,0),(3,0),(1600192132443859,0),(93,0),(3,0),(5,0),(51,0),(3,0),(4650877248737071,0),(111,0),(3,0),(7,0),(5460159460781399,0)] (by decide)
private lemma entry49 : barrier 54803440923 53455749120 3 := block (n:=20) entry48 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry50 : safe 54803440923 53455749120 4 41 20 :=
  scan_sound 54803440923 53455749120 4 41 [(44717101540005401,0),(52483221504964361,0),(3,0),(1023,0),(7,0),(3,0),(1749,0),(5,0),(3,0),(33,0),(33275754191964521,0),(3,0),(5,0),(117209612978783081,0),(3,0),(33,0),(147595807485494681,0),(3,0),(7,0),(594054915009280121,0)] (by decide)
private lemma entry51 : barrier 54803440923 53455749120 4 := block (n:=20) entry50 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry52 : safe 54803440923 53455749120 5 41 6 :=
  scan_sound 54803440923 53455749120 5 41 [(21,0),(33,0),(3,0),(777,0),(7,0),(3,0)] (by decide)
private lemma entry53 : barrier 54803440923 53455749120 5 := block (n:=6) entry52 (by decide)
private lemma entry54 : barrier 54803440923 53455749120 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry55 : barrier 54803440923 53455749120 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry56 : certified 54803440923 53455749120 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry45
  · exact entry47
  · exact entry49
  · exact entry51
  · exact entry53
  · exact entry54
  · exact entry55

private lemma entry57 : certified 1481174079 1406730240 [37] := branch (tc entry56 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 10356057273569 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry58 : certified 45916396449 43652597760 [37] := branch (tc (fun _=>quick 69099158951 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 248312161094399 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry59 : certified 1423408289919 1353274490880 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))))

private lemma entry60 : certified 44125656987489 41951553177600 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry61 : certified 1367895366612159 1300498192465920 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry62 : certified 47779809 43960320 [31, 37] := branch (tc entry57 (tc entry58 (tc entry59 (tc entry60 (tc entry61 (ce (by decide)))))))

private lemma entry63 : certified 34067003817 32354906112 [37] := branch (tc (fun _=>quick 347080889647 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 88346951472583 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry64 : certified 1056077118327 1004013180288 [37] := branch (tc (fun _=>quick 11400057877489 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 12821468834219353 0 (by decide)) (ce (by decide)))))

private lemma entry65 : certified 32738390668137 31125419679744 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry66 : certified 1014890110712247 964889021162880 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry67 : certified 1098935607 1011090816 [31, 37] := branch (tc entry63 (tc entry64 (tc entry65 (tc entry66 (ce (by decide))))))

private lemma entry68 : certified 783541087791 744162951168 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry69 : certified 24289773721521 23092306578432 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry70 : certified 752982985367151 715884759023616 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry71 : certified 25275518961 23255092224 [31, 37] := branch (tc entry68 (tc entry69 (tc entry70 (ce (by decide)))))

private lemma entry72 : certified 18021445019193 17115747987456 [37] := branch (tc (fun _=>quick 187212014904127 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry73 : certified 558664795594983 531123054735744 [37] := branch (tc (fun _=>quick 4463104100391649 0 (by decide)) (ce (by decide)))

private lemma entry74 : certified 581336936103 534867124608 [31, 37] := branch (tc entry72 (tc entry73 (ce (by decide))))

private lemma entry75 : certified 414493235441439 393662203822080 [37] := branch (tc (fun _=>quick 1875625338693401 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry76 : certified 12849290298684609 12215830262353920 [37] := branch (tc (fun _=>quick 141559314335011271 0 (by decide)) (ce (by decide)))

private lemma entry77 : certified 13370749530369 12301943869440 [31, 37] := branch (tc entry75 (tc entry76 (ce (by decide))))

private lemma entry78 : certified 9533344415153097 9054230688018432 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry79 : certified 307527239198487 282944709000576 [31, 37] := branch (tc entry78 (ce (by decide)))

private lemma entry80 : certified 3927 3456 [23, 31, 37] := branch (tc entry36 (tc entry43 (tc entry62 (tc entry67 (tc entry71 (tc entry74 (tc entry77 (tc entry79 (ce (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry81 : safe 1761169179 1720221696 1 41 23 :=
  scan_sound 1761169179 1720221696 1 41 [(0,0),(33,0),(3,0),(26385562391,1),(7,0),(3,0),(15284264309,0),(5,0),(3,0),(23351511323,0),(93,0),(3,0),(5,0),(51,0),(3,0),(37430762111,1),(111,0),(3,0),(7,0),(41827689463,1),(3,0),(21,0),(5,0)] (by decide)
private lemma entry82 : barrier 1761169179 1720221696 1 := block (n:=23) entry81 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry83 : safe 1761169179 1720221696 2 41 23 :=
  scan_sound 1761169179 1720221696 2 41 [(0,0),(709629043201,0),(3,0),(111,0),(7,0),(3,0),(21,0),(5,0),(3,0),(888535559329,0),(1842817845553,0),(3,0),(5,0),(651,0),(3,0),(607046674441,0),(2308170135529,0),(3,0),(7,0),(21,0),(3,0),(2798735669713,0),(5,0)] (by decide)
private lemma entry84 : barrier 1761169179 1720221696 2 := block (n:=23) entry83 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry85 : safe 1761169179 1720221696 3 41 23 :=
  scan_sound 1761169179 1720221696 3 41 [(0,0),(0,0),(3,0),(51,0),(7,0),(3,0),(18786020534621,0),(5,0),(3,0),(119586834199763,0),(93,0),(3,0),(5,0),(51,0),(3,0),(165424325233967,0),(111,0),(3,0),(7,0),(159452104850263,0),(3,0),(21,0),(5,0)] (by decide)
private lemma entry86 : barrier 1761169179 1720221696 3 := block (n:=23) entry85 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry87 : safe 1761169179 1720221696 4 41 23 :=
  scan_sound 1761169179 1720221696 4 41 [(0,0),(0,0),(3,0),(1023,0),(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(4565291387091817,0),(3,0),(5,0),(10867718561707369,0),(3,0),(33,0),(14932992398563225,0),(3,0),(7,0),(20433043835374201,0),(3,0),(24376031402755753,0),(5,0)] (by decide)
private lemma entry88 : barrier 1761169179 1720221696 4 := block (n:=23) entry87 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry89 : safe 1761169179 1720221696 5 41 23 :=
  scan_sound 1761169179 1720221696 5 41 [(0,0),(0,0),(3,0),(777,0),(7,0),(3,0),(21,0),(5,0),(3,0),(21,0),(651,0),(3,0),(5,0),(11067,0),(3,0),(44195356458436319,0),(777,0),(3,0),(7,0),(21,0),(3,0),(21,0),(5,0)] (by decide)
private lemma entry90 : barrier 1761169179 1720221696 5 := block (n:=23) entry89 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry91 : safe 1761169179 1720221696 6 41 4 :=
  scan_sound 1761169179 1720221696 6 41 [(0,0),(0,0),(3,0),(1637852110662454873,0)] (by decide)
private lemma entry92 : barrier 1761169179 1720221696 6 := block (n:=4) entry91 (by decide)
private lemma entry93 : barrier 1761169179 1720221696 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry94 : certified 1761169179 1720221696 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry82
  · exact entry84
  · exact entry86
  · exact entry88
  · exact entry90
  · exact entry92
  · exact entry93

private lemma entry95 : certified 47599167 45268992 [37] := branch (tc entry94 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 591289128673 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (tc (fun _=>quick 20651306866814677 0 (by decide)) (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry96 : safe 54596244549 53380629504 1 41 25 :=
  scan_sound 54596244549 53380629504 1 41 [(0,0),(0,0),(3,0),(416173704713,0),(7,0),(3,0),(931067082731,0),(5,0),(3,0),(317052102533,0),(93,0),(3,0),(5,0),(51,0),(3,0),(257451112865,0),(111,0),(3,0),(7,0),(254804525353,0),(3,0),(21,0),(5,0),(3,0),(54237195263,0)] (by decide)
private lemma entry97 : barrier 54596244549 53380629504 1 := block (n:=25) entry96 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry98 : safe 54596244549 53380629504 2 41 25 :=
  scan_sound 54596244549 53380629504 2 41 [(0,0),(0,0),(3,0),(111,0),(7,0),(3,0),(21,0),(5,0),(3,0),(10103058719551,0),(59552805003439,0),(3,0),(5,0),(651,0),(3,0),(7952076989143,0),(31864533809911,0),(3,0),(7,0),(21,0),(3,0),(83157196180495,0),(5,0),(3,0),(101406411776023,0)] (by decide)
private lemma entry99 : barrier 54596244549 53380629504 2 := block (n:=25) entry98 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry100 : safe 54596244549 53380629504 3 41 25 :=
  scan_sound 54596244549 53380629504 3 41 [(0,0),(0,0),(3,0),(51,0),(7,0),(3,0),(233214239667971,0),(5,0),(3,0),(111456882623693,0),(93,0),(3,0),(5,0),(51,0),(3,0),(2209068611866865,0),(111,0),(3,0),(7,0),(1850456227102153,0),(3,0),(21,0),(5,0),(3,0),(51,0)] (by decide)
private lemma entry101 : barrier 54596244549 53380629504 3 := block (n:=25) entry100 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry102 : safe 54596244549 53380629504 4 41 25 :=
  scan_sound 54596244549 53380629504 4 41 [(0,0),(0,0),(3,0),(1023,0),(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(116193180597832567,0),(3,0),(5,0),(348498351856080247,0),(3,0),(33,0),(106631175211350343,0),(3,0),(7,0),(276986113708079719,0),(3,0),(91028895530231863,0),(5,0),(3,0),(418552025196366727,0)] (by decide)
private lemma entry103 : barrier 54596244549 53380629504 4 := block (n:=25) entry102 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry104 : safe 54596244549 53380629504 5 41 6 :=
  scan_sound 54596244549 53380629504 5 41 [(0,0),(0,0),(3,0),(777,0),(7,0),(3,0)] (by decide)
private lemma entry105 : barrier 54596244549 53380629504 5 := block (n:=6) entry104 (by decide)
private lemma entry106 : barrier 54596244549 53380629504 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry107 : barrier 54596244549 53380629504 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry108 : certified 54596244549 53380629504 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry97
  · exact entry99
  · exact entry101
  · exact entry103
  · exact entry105
  · exact entry106
  · exact entry107

private lemma entry109 : certified 1475574177 1404753408 [37] := branch (tc entry108 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 11625998061823 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry110 : certified 45742799487 43548770304 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 1221 0 (by decide)) (ce (by decide))))))

private lemma entry111 : certified 1418026784097 1350013294080 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))))

private lemma entry112 : certified 43958830307007 41850413531136 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry113 : certified 1362723739517217 1297362820879872 [37] := branch (tc (fun _=>quick 1863855765459751 0 (by decide)) (ce (by decide)))

private lemma entry114 : certified 1535457 1414656 [31, 37] := branch (tc entry95 (tc entry109 (tc entry110 (tc entry111 (tc entry112 (tc entry113 (ce (by decide))))))))

private lemma entry115 : certified 1094780841 1043073024 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry116 : certified 33938206071 32367859776 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry117 : certified 1052084388201 1003436249088 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))))

private lemma entry118 : certified 32614616034231 31106556317760 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry119 : certified 1011053097061161 964303278446592 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry120 : certified 35315511 32596032 [31, 37] := branch (tc entry115 (tc entry116 (tc entry117 (tc entry118 (tc entry119 (ce (by decide)))))))

private lemma entry121 : certified 25179959343 23992565760 [37] := branch (tc (fun _=>quick 4349574313 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 289557884565457 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry122 : certified 780578739633 744519306240 [37] := branch (tc (fun _=>quick 4263093600823 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 11439266526648847 0 (by decide)) (ce (by decide)))))

private lemma entry123 : certified 24197940928623 23080848261120 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry124 : certified 750136168787313 715507045862400 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry125 : certified 812256753 749767680 [31, 37] := branch (tc entry121 (tc entry122 (tc entry123 (tc entry124 (ce (by decide))))))

private lemma entry126 : certified 579139064889 551830898688 [37] := branch (tc (fun _=>quick 4450853470527 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 6685902039396439 0 (by decide)) (ce (by decide)))))

private lemma entry127 : certified 17953311011559 17124002574912 [37] := branch (tc (fun _=>quick 186445840881377 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry128 : certified 556552641358329 530861324537856 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry129 : certified 18681905319 17244715584 [31, 37] := branch (tc entry126 (tc entry127 (tc entry128 (ce (by decide)))))

private lemma entry130 : certified 13320198492447 12692112556032 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry131 : certified 412926153265857 393852117754368 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry132 : certified 12800710751241567 12209812278902784 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry133 : certified 429683822337 396628517376 [31, 37] := branch (tc entry130 (tc entry131 (tc entry132 (ce (by decide)))))

private lemma entry134 : certified 306364565326281 291918590674944 [37] := branch (tc (fun _=>quick 2004008947904079 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry135 : certified 9497301525114711 9058598766881856 [37] := branch (tc (fun _=>quick 10221960659741009 0 (by decide)) (ce (by decide)))

private lemma entry136 : certified 9882727913751 9122455958592 [31, 37] := branch (tc entry134 (tc entry135 (ce (by decide))))

private lemma entry137 : certified 7046385002504463 6714127587409920 [37] := branch (tc (fun _=>quick 79126654432411273 0 (by decide)) (ce (by decide)))

private lemma entry138 : certified 227302742016273 209816487106560 [31, 37] := branch (tc entry137 (ce (by decide)))

private lemma entry139 : certified 66759 58944 [23, 31, 37] := branch (tc entry114 (tc entry120 (tc entry125 (tc entry129 (tc entry133 (tc entry136 (tc entry138 (ce (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry140 : safe 29939876043 29249372160 1 41 23 :=
  scan_sound 29939876043 29249372160 1 41 [(0,0),(33,0),(3,0),(267795869863,0),(7,0),(3,0),(449399335717,0),(5,0),(3,0),(231175987819,0),(93,0),(3,0),(5,0),(51,0),(3,0),(58627981711,0),(111,0),(3,0),(7,0),(86259870599,0),(3,0),(21,0),(5,0)] (by decide)
private lemma entry141 : barrier 29939876043 29249372160 1 := block (n:=23) entry140 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry142 : safe 29939876043 29249372160 2 41 23 :=
  scan_sound 29939876043 29249372160 2 41 [(0,0),(0,0),(3,0),(111,0),(7,0),(3,0),(21,0),(5,0),(3,0),(29545123115921,0),(30216176031521,0),(3,0),(5,0),(651,0),(3,0),(19411972464761,0),(28738319454809,0),(3,0),(7,0),(21,0),(3,0),(26430979169729,0),(5,0)] (by decide)
private lemma entry143 : barrier 29939876043 29249372160 2 := block (n:=23) entry142 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry144 : safe 29939876043 29249372160 3 41 23 :=
  scan_sound 29939876043 29249372160 3 41 [(0,0),(0,0),(3,0),(51,0),(7,0),(3,0),(594828928786573,0),(5,0),(3,0),(586642649320099,0),(93,0),(3,0),(5,0),(51,0),(3,0),(2741863475116351,0),(111,0),(3,0),(7,0),(2224798837419239,0),(3,0),(21,0),(5,0)] (by decide)
private lemma entry145 : barrier 29939876043 29249372160 3 := block (n:=23) entry144 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry146 : safe 29939876043 29249372160 4 41 23 :=
  scan_sound 29939876043 29249372160 4 41 [(0,0),(0,0),(3,0),(1023,0),(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(129457884676267481,0),(3,0),(5,0),(184157034592778201,0),(3,0),(33,0),(171456665526478601,0),(3,0),(7,0),(338608117407222761,0),(3,0),(10057800461399321,0),(5,0)] (by decide)
private lemma entry147 : barrier 29939876043 29249372160 4 := block (n:=23) entry146 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry148 : safe 29939876043 29249372160 5 41 8 :=
  scan_sound 29939876043 29249372160 5 41 [(0,0),(0,0),(3,0),(777,0),(7,0),(3,0),(21,0),(5,0)] (by decide)
private lemma entry149 : barrier 29939876043 29249372160 5 := block (n:=8) entry148 (by decide)
private lemma entry150 : barrier 29939876043 29249372160 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry151 : barrier 29939876043 29249372160 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry152 : certified 29939876043 29249372160 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry141
  · exact entry143
  · exact entry145
  · exact entry147
  · exact entry149
  · exact entry150
  · exact entry151

private lemma entry153 : certified 809185839 769720320 [37] := branch (tc entry152 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 11159621433809 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry154 : certified 25084761009 23885383680 [37] := branch (tc (fun _=>quick 287629797431 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 404819637684239 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry155 : certified 777627591279 740470947840 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))))

private lemma entry156 : certified 24106455329649 22954623436800 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry157 : certified 747300115219119 711593350594560 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry158 : certified 26102769 24053760 [31, 37] := branch (tc entry153 (tc entry154 (tc entry155 (tc entry156 (tc entry157 (ce (by decide)))))))

private lemma entry159 : certified 18611274297 17735639040 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry160 : certified 576949503207 550359048960 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry161 : certified 17885434599417 17061684756480 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry162 : certified 554448472581927 528912781689600 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry163 : certified 600363687 554238720 [31, 37] := branch (tc entry159 (tc entry160 (tc entry161 (tc entry162 (ce (by decide))))))

private lemma entry164 : certified 428059308831 407951769600 [37] := branch (tc (fun _=>quick 2880868551449 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 2996985858243521 0 (by decide)) (ce (by decide)))))

private lemma entry165 : certified 13269838573761 12659253350400 [37] := branch (tc (fun _=>quick 20382226075079 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry166 : certified 411364995786591 392449602355200 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry167 : certified 12752314869384321 12165950421504000 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry168 : certified 13808364801 12748492800 [31, 37] := branch (tc entry164 (tc entry165 (tc entry166 (tc entry167 (ce (by decide))))))

private lemma entry169 : certified 9845364103113 9382922772480 [37] := branch (tc (fun _=>quick 116334441421903 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 137400037485834727 0 (by decide)) (ce (by decide)))))

private lemma entry170 : certified 305206287196503 291163822283520 [37] := branch (tc (fun _=>quick 767533987906513 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry171 : certified 9461394903091593 9026371707125760 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry172 : certified 317592390423 293216336640 [31, 37] := branch (tc entry169 (tc entry170 (tc entry171 (ce (by decide)))))

private lemma entry173 : certified 226443374371599 215807255838720 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry174 : certified 7019744605519569 6696768907745280 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry175 : certified 7304624979729 6743976744960 [31, 37] := branch (tc entry173 (tc entry174 (ce (by decide))))

private lemma entry176 : certified 5208197610546777 4963566916362240 [37] := branch (tc (fun _=>quick 62355627448359007 0 (by decide)) (ce (by decide)))

private lemma entry177 : certified 168006374533767 155111466136320 [31, 37] := branch (tc entry176 (ce (by decide)))

private lemma entry178 : certified 1134903 1002240 [23, 31, 37] := branch (tc entry158 (tc entry163 (tc entry168 (tc entry172 (tc entry175 (tc entry177 (ce (by decide))))))))

private lemma entry179 : certified 13756159263 13085392896 [37] := branch (tc (fun _=>quick 140485729561 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 12249859202497 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry180 : certified 426440937153 406056098304 [37] := branch (tc (fun _=>quick 4642309863367 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 6176748618610207 0 (by decide)) (ce (by decide)))))

private lemma entry181 : certified 13219669051743 12588147965952 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry182 : certified 409809740604033 390232995863040 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry183 : certified 12704101958725023 12097223280672768 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry184 : certified 443747073 408918528 [31, 37] := branch (tc entry179 (tc entry180 (tc entry181 (tc entry182 (tc entry183 (ce (by decide)))))))

private lemma entry185 : certified 316391663049 301509261312 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry186 : certified 9808141554519 9356209265088 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry187 : certified 304052388190089 290051909382144 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry188 : certified 9425624033892759 8991618613010880 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry189 : certified 10206182679 9422164416 [31, 37] := branch (tc entry185 (tc entry186 (tc entry187 (tc entry188 (ce (by decide))))))

private lemma entry190 : certified 7277008250127 6935258234880 [37] := branch (tc (fun _=>quick 33785034990217 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 44923135409729713 0 (by decide)) (ce (by decide)))))

private lemma entry191 : certified 225587255753937 215209732101120 [37] := branch (tc (fun _=>quick 859011112560727 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry192 : certified 6993204928372047 6671718421954560 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry193 : certified 234742201617 216726819840 [31, 37] := branch (tc entry190 (tc entry191 (tc entry192 (ce (by decide)))))

private lemma entry194 : certified 167371189752921 159511484626944 [37] := branch (tc (fun _=>quick 1528662132573791 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry195 : certified 5188506882340551 4949840757329856 [37] := branch (tc (fun _=>quick 55616552372726465 0 (by decide)) (ce (by decide)))

private lemma entry196 : certified 5399070637191 4984733894592 [31, 37] := branch (tc entry194 (tc entry195 (ce (by decide))))

private lemma entry197 : certified 3849537364317183 3668764691644416 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry198 : certified 124178624655393 114648896613888 [31, 37] := branch (tc entry197 (ce (by decide)))

private lemma entry199 : certified 19293351 17038272 [23, 31, 37] := branch (tc entry184 (tc entry189 (tc entry193 (tc entry196 (tc entry198 (ce (by decide)))))))

private lemma entry200 : certified 233854707471 222451826688 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry201 : certified 7249495931601 6902958246912 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry202 : certified 224734373879631 213998657273856 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry203 : certified 6966765590268561 6633965327109120 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry204 : certified 7543700241 6951619584 [31, 37] := branch (tc entry200 (tc entry201 (tc entry202 (tc entry203 (ce (by decide))))))

private lemma entry205 : certified 5378658271833 5125660839936 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry206 : certified 166738406426823 159055662939264 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry207 : certified 5168890599231513 4930885728018432 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry208 : certified 173505105543 160176901248 [31, 37] := branch (tc entry205 (tc entry206 (tc entry207 (ce (by decide)))))

private lemma entry209 : certified 123709140252159 117899468144640 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry210 : certified 3834983347816929 3658567870863360 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry211 : certified 3990617427489 3684358379520 [31, 37] := branch (tc entry209 (tc entry210 (ce (by decide))))

private lemma entry212 : certified 2845310225799657 2711697036152832 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry213 : certified 91784200832247 84740532379776 [31, 37] := branch (tc entry212 (ce (by decide)))

private lemma entry214 : certified 327986967 289650816 [23, 31, 37] := branch (tc entry204 (tc entry208 (tc entry211 (tc entry213 (ce (by decide))))))

private lemma entry215 : certified 3975530027007 3781681201152 [37] := branch (tc (fun _=>quick 30439889929465 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 22068243413461153 0 (by decide)) (ce (by decide)))))

private lemma entry216 : certified 123241430837217 117350294773248 [37] := branch (tc (fun _=>quick 400706651475943 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry217 : certified 3820484355953727 3637977315508224 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry218 : certified 128242904097 118177537536 [31, 37] := branch (tc entry215 (tc entry216 (tc entry217 (ce (by decide)))))

private lemma entry219 : certified 91437190621161 87136237676544 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry220 : certified 2834552909255991 2703946375400256 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry221 : certified 2949586794231 2723007427392 [31, 37] := branch (tc entry219 (tc entry220 (ce (by decide))))

private lemma entry222 : certified 2103055384286703 2004291036610560 [37] := branch (tc (fun _=>quick 14344276968107113 0 (by decide)) (ce (by decide)))

private lemma entry223 : certified 67840496267313 62634094894080 [31, 37] := branch (tc entry222 (ce (by decide)))

private lemma entry224 : certified 5575778439 4924064064 [23, 31, 37] := branch (tc entry218 (tc entry221 (tc entry223 (ce (by decide)))))

private lemma entry225 : certified 67584010459119 64288580567040 [37] := branch (tc (fun _=>quick 206152284970601 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry226 : certified 2095104324232689 1994955015720960 [37] := branch (tc (fun _=>quick 24000418559250551 0 (by decide)) (ce (by decide)))

private lemma entry227 : certified 2180129369649 2009018142720 [31, 37] := branch (tc entry225 (tc entry226 (ce (by decide))))

private lemma entry228 : certified 1554432240559737 1481316043898880 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry229 : certified 50142975501927 46291126371840 [31, 37] := branch (tc entry228 (ce (by decide)))

private lemma entry230 : certified 94788233463 83709089280 [23, 31, 37] := branch (tc entry227 (tc entry229 (ce (by decide))))

private lemma entry231 : certified 1148928177805023 1092905869787136 [37] := branch (tc (fun _=>quick 9934897497673945 0 (by decide)) (ce (by decide)))

private lemma entry232 : certified 37062199284033 34153308430848 [31, 37] := branch (tc entry231 (ce (by decide)))

private lemma entry233 : certified 1611399968871 1423054517952 [23, 31, 37] := branch (tc entry232 (ce (by decide)))

private lemma entry234 : certified 231 192 [17, 23, 31, 37] := branch (tc entry80 (tc entry139 (tc entry178 (tc entry199 (tc entry214 (tc entry224 (tc entry230 (tc entry233 (ce (by decide))))))))))

private lemma entry235 : certified 30799461 29417472 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))))))

private lemma entry236 : certified 954783291 912860928 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry237 : certified 29598282021 28299608064 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 8547 0 (by decide)) (ce (by decide))))))

private lemma entry238 : certified 917546742651 877288769280 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))))

private lemma entry239 : certified 28443949022181 27195952766976 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry240 : certified 881762419687611 843074536695552 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry241 : certified 993531 919296 [31, 37] := branch (tc entry235 (tc entry236 (tc entry237 (tc entry238 (tc entry239 (tc entry240 (ce (by decide))))))))

private lemma entry242 : certified 708387603 677827584 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry243 : certified 21960015693 21033837216 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry244 : certified 680760486483 652070135808 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))))

private lemma entry245 : certified 21103575080973 20214195392160 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry246 : certified 654210827510163 626640078339072 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry247 : certified 22851213 21182112 [31, 37] := branch (tc entry242 (tc entry243 (tc entry244 (tc entry245 (tc entry246 (ce (by decide)))))))

private lemma entry248 : certified 16292914869 15591260160 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry249 : certified 505080360939 483816291840 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry250 : certified 15657491189109 14998792273920 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry251 : certified 485382226862379 464963047718400 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry252 : certified 15046849032733749 14413854966497280 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry253 : certified 525577899 487226880 [31, 37] := branch (tc entry248 (tc entry249 (tc entry250 (tc entry251 (tc entry252 (ce (by decide)))))))

private lemma entry254 : certified 374737041987 358600209408 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry255 : certified 11616848301597 11127812748192 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry256 : certified 360122297349507 344973401450496 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry257 : certified 11163791217834717 10694186651221920 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry258 : certified 12088291677 11206256544 [31, 37] := branch (tc entry254 (tc entry255 (tc entry256 (tc entry257 (ce (by decide))))))

private lemma entry259 : certified 8618951965701 8247806042112 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry260 : certified 267187510936731 255939731244288 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry261 : certified 8282812839038661 7934389412511744 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry262 : certified 278030708571 257743938816 [31, 37] := branch (tc entry259 (tc entry260 (tc entry261 (ce (by decide)))))

private lemma entry263 : certified 198235895211123 189699540194304 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry264 : certified 6145312751544813 5886613856654496 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry265 : certified 6394706297133 5928110631072 [31, 37] := branch (tc entry263 (tc entry264 (ce (by decide))))

private lemma entry266 : certified 4559425589855829 4363089425694720 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry267 : certified 147078244834059 136346544552960 [31, 37] := branch (tc entry266 (ce (by decide)))

private lemma entry268 : certified 43197 38304 [23, 31, 37] := branch (tc entry241 (tc entry247 (tc entry253 (tc entry258 (tc entry262 (tc entry265 (tc entry267 (ce (by decide)))))))))

private lemma entry269 : certified 523590837 501731328 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry270 : certified 16231315947 15569350272 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry271 : certified 503170794357 482665537536 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))))

private lemma entry272 : certified 15598294625067 14962647342720 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry273 : certified 483547133377077 463842083303424 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry274 : certified 14989961134689387 14379104598085248 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry275 : certified 16890027 15679104 [31, 37] := branch (tc entry269 (tc entry270 (tc entry271 (tc entry272 (tc entry273 (tc entry274 (ce (by decide))))))))

private lemma entry276 : certified 12042589251 11560726016 [37] := branch (tc (fun _=>quick 7 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 7 0 (by decide)) (tc (fun _=>quick 77 0 (by decide)) (ce (by decide))))))

private lemma entry277 : certified 373320266781 358743779184 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry278 : certified 11572928270211 11121418427392 [37] := branch (tc (fun _=>quick 259 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 259 0 (by decide)) (ce (by decide)))))

private lemma entry279 : certified 358760776376541 344764332521840 [37] := branch (tc (fun _=>quick 77 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry280 : certified 11121584067672771 10687694669449728 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry281 : certified 388470621 361272688 [31, 37] := branch (tc entry276 (tc entry277 (tc entry278 (tc entry279 (tc entry280 (ce (by decide)))))))

private lemma entry282 : certified 276979552773 265917603840 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry283 : certified 8586366135963 8251755644160 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry284 : certified 266177350214853 255812734894080 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry285 : certified 8251497856660443 7930203091641600 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry286 : certified 8934824283 8309925120 [31, 37] := branch (tc entry282 (tc entry283 (tc entry284 (tc entry285 (ce (by decide))))))

private lemma entry287 : certified 6370529713779 6116125793792 [37] := branch (tc (fun _=>quick 7 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 7 0 (by decide)) (ce (by decide)))))

private lemma entry288 : certified 197486421127149 189791028538608 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry289 : certified 6122079054941619 5883713013627904 [37] := branch (tc (fun _=>quick 259 0 (by decide)) (ce (by decide)))

private lemma entry290 : certified 205500958509 191128931056 [31, 37] := branch (tc entry287 (tc entry288 (tc entry289 (ce (by decide)))))

private lemma entry291 : certified 146522183416917 140670914162688 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry292 : certified 4542187685924427 4365194305110912 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry293 : certified 4726522045707 4395966067584 [31, 37] := branch (tc entry291 (tc entry292 (ce (by decide))))

private lemma entry294 : certified 3370010218589091 3235431046647296 [37] := branch (tc (fun _=>quick 7 0 (by decide)) (ce (by decide)))

private lemma entry295 : certified 108710007051261 101107220207728 [31, 37] := branch (tc entry294 (ce (by decide)))

private lemma entry296 : certified 734349 653296 [23, 31, 37] := branch (tc entry275 (tc entry281 (tc entry286 (tc entry290 (tc entry293 (tc entry295 (ce (by decide))))))))

private lemma entry297 : certified 8901044229 8531066880 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry298 : certified 275932371099 264729669120 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry299 : certified 8553903504069 8206886338560 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))))

private lemma entry300 : certified 265171008626139 254413743091200 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry301 : certified 8220301267410309 7886826302423040 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry302 : certified 287130459 266595840 [31, 37] := branch (tc entry297 (tc entry298 (tc entry299 (tc entry300 (tc entry301 (ce (by decide)))))))

private lemma entry303 : certified 204724017267 196569999360 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry304 : certified 6346444535277 6099812792640 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry305 : certified 196739780593587 189100339384320 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry306 : certified 6098933198401197 5862116663726400 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry307 : certified 6604000557 6142812480 [31, 37] := branch (tc entry303 (tc entry304 (tc entry305 (tc entry306 (ce (by decide))))))

private lemma entry308 : certified 4708652397141 4521465446400 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry309 : certified 145968224311371 140306724633600 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry310 : certified 4525014953652501 4349649759436800 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry311 : certified 151892012811 141295795200 [31, 37] := branch (tc entry308 (tc entry309 (tc entry310 (ce (by decide)))))

private lemma entry312 : certified 108299005134243 103994060728320 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry313 : certified 3357269159161533 3227065696975680 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry314 : certified 3493516294653 3249814397760 [31, 37] := branch (tc entry312 (tc entry313 (ce (by decide))))

private lemma entry315 : certified 2490877118087589 2391863752212480 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry316 : certified 80350874777019 74745742256640 [31, 37] := branch (tc entry315 (ce (by decide)))

private lemma entry317 : certified 12483933 11108160 [23, 31, 37] := branch (tc entry302 (tc entry307 (tc entry311 (tc entry314 (tc entry316 (ce (by decide)))))))

private lemma entry318 : certified 151317751893 145029771264 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry319 : certified 4690850308683 4500455089536 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry320 : certified 145416359569173 139518639955968 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry321 : certified 4507907146644363 4325082370815360 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry322 : certified 4881217803 4532180352 [31, 37] := branch (tc entry318 (tc entry319 (tc entry320 (tc entry321 (ce (by decide))))))

private lemma entry323 : certified 3480308293539 3341727646208 [37] := branch (tc (fun _=>quick 7 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 7 0 (by decide)) (ce (by decide)))))

private lemma entry324 : certified 107889557099709 103697986021392 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry325 : certified 3344576270090979 3214741995652096 [37] := branch (tc (fun _=>quick 259 0 (by decide)) (ce (by decide)))

private lemma entry326 : certified 112268009469 104428988944 [31, 37] := branch (tc entry323 (tc entry324 (tc entry325 (ce (by decide)))))

private lemma entry327 : certified 80047090751397 76865778769920 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry328 : certified 2481459813293307 2385241197454080 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry329 : certified 2582164217787 2402055586560 [31, 37] := branch (tc entry327 (tc entry328 (ce (by decide))))

private lemma entry330 : certified 1841083087282131 1767918954615296 [37] := branch (tc (fun _=>quick 7 0 (by decide)) (ce (by decide)))

private lemma entry331 : certified 59389777009101 55247467331728 [31, 37] := branch (tc entry330 (ce (by decide)))

private lemma entry332 : certified 212226861 188840848 [23, 31, 37] := branch (tc entry322 (tc entry326 (tc entry329 (tc entry331 (ce (by decide))))))

private lemma entry333 : certified 2572401782181 2465507745792 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry334 : certified 79744455247611 76507787236608 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry335 : certified 2472078112675941 2371818451451904 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry336 : certified 82980702651 77047117056 [31, 37] := branch (tc entry333 (tc entry334 (tc entry335 (ce (by decide)))))

private lemma entry337 : certified 59165240990163 56809407642624 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry338 : certified 1834122470695053 1762866930910176 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry339 : certified 1908556160973 1775293988832 [31, 37] := branch (tc entry337 (tc entry338 (ce (by decide))))

private lemma entry340 : certified 1360800542773749 1306719105269760 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry341 : certified 43896791702379 40834972039680 [31, 37] := branch (tc entry340 (ce (by decide)))

private lemma entry342 : certified 3607856637 3210296544 [23, 31, 37] := branch (tc entry336 (tc entry339 (tc entry341 (ce (by decide)))))

private lemma entry343 : certified 43730830297077 41913633312768 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry344 : certified 1355655739209387 1300632433736832 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry345 : certified 1410671945067 1309801041024 [31, 37] := branch (tc entry343 (tc entry344 (ce (by decide))))

private lemma entry346 : certified 1005809096832771 965759967581696 [37] := branch (tc (fun _=>quick 7 0 (by decide)) (ce (by decide)))

private lemma entry347 : certified 32445454736541 30179998986928 [31, 37] := branch (tc entry346 (ce (by decide)))

private lemma entry348 : certified 61333562829 54575043376 [23, 31, 37] := branch (tc entry345 (tc entry347 (ce (by decide))))

private lemma entry349 : certified 743424115050309 712531767951360 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry350 : certified 23981423066139 22266617748480 [31, 37] := branch (tc entry349 (ce (by decide)))

private lemma entry351 : certified 1042670568093 927775739520 [23, 31, 37] := branch (tc entry350 (ce (by decide)))

private lemma entry352 : certified 12638209955855253 12113040056807424 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry353 : certified 407684192124363 378532501775232 [31, 37] := branch (tc entry352 (ce (by decide)))

private lemma entry354 : certified 17725399657581 15772187573968 [23, 31, 37] := branch (tc entry353 (ce (by decide)))

private lemma entry355 : certified 2541 2128 [17, 23, 31, 37] := branch (tc entry268 (tc entry296 (tc entry317 (tc entry332 (tc entry342 (tc entry348 (tc entry351 (tc entry354 (ce (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry356 : safe 12535380627 12304908288 1 41 34 :=
  scan_sound 12535380627 12304908288 1 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(27442711651,0),(5673,0),(3,0),(5,0),(51,0),(3,0),(203045416999,0),(111,0),(3,0),(7,0),(134717967071,0),(3,0),(21,0),(5,0),(3,0),(340332093241,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(394185140231,0),(3,0),(125071143091,0)] (by decide)
private lemma entry357 : barrier 12535380627 12304908288 1 := block (n:=34) entry356 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry358 : safe 12535380627 12304908288 2 41 34 :=
  scan_sound 12535380627 12304908288 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13027748006393,0),(183,0),(3,0),(5,0),(651,0),(3,0),(9759612215585,0),(4506962060801,0),(3,0),(7,0),(21,0),(3,0),(22546607734697,0),(5,0),(3,0),(16734351505889,0),(7,0),(3,0),(5,0),(30261713201681,0),(3,0),(1909873813433,0),(7283195746145,0),(3,0),(21,0)] (by decide)
private lemma entry359 : barrier 12535380627 12304908288 2 := block (n:=34) entry358 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry360 : safe 12535380627 12304908288 3 41 34 :=
  scan_sound 12535380627 12304908288 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(655810402963291,0),(5673,0),(3,0),(5,0),(51,0),(3,0),(787653149536087,0),(111,0),(3,0),(7,0),(556673362750271,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(2073225193630967,0),(3,0),(4411397409835723,0)] (by decide)
private lemma entry361 : barrier 12535380627 12304908288 3 := block (n:=34) entry360 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry362 : safe 12535380627 12304908288 4 41 34 :=
  scan_sound 12535380627 12304908288 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(33,0),(183,0),(3,0),(5,0),(58232983148169089,0),(3,0),(33,0),(1156682280421937,0),(3,0),(7,0),(16410110098881041,0),(3,0),(26237976729470657,0),(5,0),(3,0),(174963379223144945,0),(7,0),(3,0),(5,0),(1023,0),(3,0),(93,0),(33,0),(3,0),(415811292808328993,0)] (by decide)
private lemma entry363 : barrier 12535380627 12304908288 4 := block (n:=34) entry362 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry364 : safe 12535380627 12304908288 5 41 13 :=
  scan_sound 12535380627 12304908288 5 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(21,0),(39711,0),(3,0),(5,0)] (by decide)
private lemma entry365 : barrier 12535380627 12304908288 5 := block (n:=13) entry364 (by decide)
private lemma entry366 : barrier 12535380627 12304908288 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry367 : barrier 12535380627 12304908288 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry368 : certified 12535380627 12304908288 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry357
  · exact entry359
  · exact entry361
  · exact entry363
  · exact entry365
  · exact entry366
  · exact entry367

private lemma entry369 : certified 338794071 323813376 [37] := branch (tc entry368 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 3542072113721 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry370 : certified 10502616201 10048333824 [37] := branch (tc (fun _=>quick 29033932559 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 124411654716071 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry371 : certified 325581102231 311508467712 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))))

private lemma entry372 : certified 10093014169161 9656772618240 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))))

private lemma entry373 : certified 312883439243991 299359961284608 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry374 : certified 9699386616563721 9280158809942016 [37] := branch (tc (fun _=>quick 72930177699853967 0 (by decide)) (ce (by decide)))

private lemma entry375 : certified 10928841 10119168 [31, 37] := branch (tc entry369 (tc entry370 (tc entry371 (tc entry372 (tc entry373 (tc entry374 (ce (by decide))))))))

private lemma entry376 : certified 7792263633 7461199872 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry377 : certified 241560172623 231530358528 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry378 : certified 7488365351313 7177674276864 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))))

private lemma entry379 : certified 232139325890703 222508135745280 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry380 : certified 7196319102611793 6897752441266176 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry381 : certified 251363343 233162496 [31, 37] := branch (tc entry376 (tc entry377 (tc entry378 (tc entry379 (tc entry380 (ce (by decide)))))))

private lemma entry382 : certified 179222063559 171621089280 [37] := branch (tc (fun _=>quick 1928658685121 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 480648354008489 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry383 : certified 5555883970329 5325616926720 [37] := branch (tc (fun _=>quick 15706607384351 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 76599024945912119 0 (by decide)) (ce (by decide)))))

private lemma entry384 : certified 172232403080199 165099487887360 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry385 : certified 5339204495486169 5118089487667200 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry386 : certified 5781356889 5363159040 [31, 37] := branch (tc entry382 (tc entry383 (tc entry384 (tc entry385 (ce (by decide))))))

private lemma entry387 : certified 4122107461857 3947298545664 [37] := branch (tc (fun _=>quick 33436093155559 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 60949895082588223 0 (by decide)) (ce (by decide)))))

private lemma entry388 : certified 127785331317567 122489607995136 [37] := branch (tc (fun _=>quick 1091381863661113 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry389 : certified 3961345270844577 3797301200928768 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry390 : certified 132971208447 123353079552 [31, 37] := branch (tc entry387 (tc entry388 (tc entry389 (ce (by decide)))))

private lemma entry391 : certified 94808471622711 90787880042496 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry392 : certified 2939062620304041 2817261402568704 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry393 : certified 3058337794281 2837121251328 [31, 37] := branch (tc entry391 (tc entry392 (ce (by decide))))

private lemma entry394 : certified 2180594847322353 2088121254469632 [37] := branch (tc (fun _=>quick 21568615592272759 0 (by decide)) (ce (by decide)))

private lemma entry395 : certified 70341769268463 65253789202176 [31, 37] := branch (tc entry394 (ce (by decide)))

private lemma entry396 : certified 475167 421632 [23, 31, 37] := branch (tc entry375 (tc entry381 (tc entry386 (tc entry390 (tc entry393 (tc entry395 (ce (by decide))))))))

private lemma entry397 : certified 5759499207 5522817024 [37] := branch (tc (fun _=>quick 24133922497 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 86553694781353 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry398 : certified 178544475417 171379915776 [37] := branch (tc (fun _=>quick 1093977089311 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 1821129936123703 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry399 : certified 5534878737927 5312949977088 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))))

private lemma entry400 : certified 171581240875737 164701621877760 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry401 : certified 5319018467147847 5105750450798592 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry402 : certified 185790297 172588032 [31, 37] := branch (tc entry397 (tc entry398 (tc entry399 (tc entry400 (tc entry401 (ce (by decide)))))))

private lemma entry403 : certified 132468481761 127254908928 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry404 : certified 4106522934591 3948878892672 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry405 : certified 127302210972321 122419222388736 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry406 : certified 3946368540141951 3794999870766720 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry407 : certified 4273176831 3976715904 [31, 37] := branch (tc entry403 (tc entry404 (tc entry405 (tc entry406 (ce (by decide))))))

private lemma entry408 : certified 3046775080503 2927093022720 [37] := branch (tc (fun _=>quick 18513175572913 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 5790015909153817 0 (by decide)) (ce (by decide)))))

private lemma entry409 : certified 94450027495593 90831355361280 [37] := branch (tc (fun _=>quick 1055558506689583 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry410 : certified 2927950852363383 2815863487856640 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry411 : certified 98283067113 91471656960 [31, 37] := branch (tc entry408 (tc entry409 (tc entry410 (ce (by decide)))))

private lemma entry412 : certified 70075826851569 67323369639936 [37] := branch (tc (fun _=>quick 495912333513079 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry413 : certified 2172350632398639 2089128314139264 [37] := branch (tc (fun _=>quick 5798794110079145 0 (by decide)) (ce (by decide)))

private lemma entry414 : certified 2260510543599 2103855301248 [31, 37] := branch (tc entry412 (tc entry413 (ce (by decide))))

private lemma entry415 : certified 1611744017586087 1548437731835904 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry416 : certified 51991742502777 48388679119872 [31, 37] := branch (tc entry415 (ce (by decide)))

private lemma entry417 : certified 8077839 7191168 [23, 31, 37] := branch (tc entry402 (tc entry407 (tc entry411 (tc entry414 (tc entry416 (ce (by decide)))))))

private lemma entry418 : certified 97911486519 93905879040 [37] := branch (tc (fun _=>quick 235521192881 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 1224540242927129 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry419 : certified 3035256082089 2914016808960 [37] := branch (tc (fun _=>quick 4615611953711 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 19604317880220359 0 (by decide)) (ce (by decide)))))

private lemma entry420 : certified 94092938544759 90337455636480 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry421 : certified 2916881094887529 2800464059289600 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry422 : certified 3158435049 2934558720 [31, 37] := branch (tc entry418 (tc entry419 (tc entry420 (tc entry421 (ce (by decide))))))

private lemma entry423 : certified 2251964189937 2163747962880 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry424 : certified 69810889888047 67143803973120 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry425 : certified 2164137586529457 2081525540290560 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry426 : certified 72644006127 67617123840 [31, 37] := branch (tc entry423 (tc entry424 (tc entry425 (ce (by decide)))))

private lemma entry427 : certified 51795176368551 49770115891200 [37] := branch (tc (fun _=>quick 510143334283169 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry428 : certified 1605650467425081 1544428908748800 [37] := branch (tc (fun _=>quick 1501632618254399 0 (by decide)) (ce (by decide)))

private lemma entry429 : certified 1670812140921 1555316121600 [31, 37] := branch (tc entry427 (tc entry428 (ce (by decide))))

private lemma entry430 : certified 1191289056476673 1144716578242560 [37] := branch (tc (fun _=>quick 3940703378678023 0 (by decide)) (ce (by decide)))

private lemma entry431 : certified 38428679241183 35772393070080 [31, 37] := branch (tc entry430 (ce (by decide)))

private lemma entry432 : certified 137323263 122273280 [23, 31, 37] := branch (tc entry422 (tc entry426 (tc entry429 (tc entry431 (ce (by decide))))))

private lemma entry433 : certified 1664495270823 1596417933312 [37] := branch (tc (fun _=>quick 5103743310241 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 16248175199847817 0 (by decide)) (ce (by decide)))))

private lemma entry434 : certified 51599353395513 49538843993088 [37] := branch (tc (fun _=>quick 542898455438911 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry435 : certified 1599579955260903 1535754051846144 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry436 : certified 53693395833 49888060416 [31, 37] := branch (tc entry433 (tc entry434 (tc entry435 (ce (by decide)))))

private lemma entry437 : certified 38283391228929 36784129880064 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry438 : certified 1186785128096799 1141457530340736 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry439 : certified 1234948104159 1149504058752 [31, 37] := branch (tc entry437 (tc entry438 (ce (by decide))))

private lemma entry440 : certified 880517998265367 846101504655360 [37] := branch (tc (fun _=>quick 10127322880446097 0 (by decide)) (ce (by decide)))

private lemma entry441 : certified 28403806395657 26440672020480 [31, 37] := branch (tc entry440 (ce (by decide)))

private lemma entry442 : certified 2334495471 2078669184 [23, 31, 37] := branch (tc entry436 (tc entry439 (tc entry441 (ce (by decide)))))

private lemma entry443 : certified 28296419603991 27139122855936 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry444 : certified 877189007723721 842160906123264 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry445 : certified 912787729161 848097589248 [31, 37] := branch (tc entry443 (tc entry444 (ce (by decide))))

private lemma entry446 : certified 650817650891793 625330622472192 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry447 : certified 20994117770703 19541581952256 [31, 37] := branch (tc entry446 (ce (by decide)))

private lemma entry448 : certified 14968805970511239 14383735113646080 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry449 : certified 482864708726169 449491722301440 [31, 37] := branch (tc entry448 (ce (by decide)))

private lemma entry450 : certified 39686423007 35337399552 [23, 31, 37] := branch (tc entry445 (tc entry447 (tc entry449 (ce (by decide)))))

private lemma entry451 : certified 481039133267847 461365106540544 [37] := branch (tc (fun _=>quick 679974907218049 0 (by decide)) (ce (by decide)))

private lemma entry452 : certified 14912213131303257 14316735962336256 [37] := branch (tc (fun _=>quick 148819002792047455 0 (by decide)) (ce (by decide)))

private lemma entry453 : certified 15517391395737 14417659579392 [31, 37] := branch (tc entry451 (tc entry452 (ce (by decide))))

private lemma entry454 : certified 11063900065160481 10630620996538368 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry455 : certified 356900002101951 332206906141824 [31, 37] := branch (tc entry454 (ce (by decide)))

private lemma entry456 : certified 674669191119 600735815808 [23, 31, 37] := branch (tc entry453 (tc entry455 (ce (by decide))))

private lemma entry457 : certified 8177665265553399 7843206829178880 [37] := branch (tc (fun _=>quick 38927642305360241 0 (by decide)) (ce (by decide)))

private lemma entry458 : certified 263795653727529 245100213411840 [31, 37] := branch (tc entry457 (ce (by decide)))

private lemma entry459 : certified 11469376249023 10212508892160 [23, 31, 37] := branch (tc entry458 (ce (by decide)))

private lemma entry460 : certified 27951 23424 [17, 23, 31, 37] := branch (tc entry396 (tc entry417 (tc entry432 (tc entry442 (tc entry450 (tc entry456 (tc entry459 (ce (by decide)))))))))

private lemma entry461 : certified 3726734781 3562168320 [37] := branch (tc (fun _=>quick 3723333139 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 20286992778571 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry462 : certified 115528778211 110538535680 [37] := branch (tc (fun _=>quick 330202402189 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 1100745886285141 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry463 : certified 3581392124541 3426805923840 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))))

private lemma entry464 : certified 111023155860771 106231094956800 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry465 : certified 3441717831683901 3293164054978560 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry466 : certified 120217251 111317760 [31, 37] := branch (tc entry461 (tc entry462 (tc entry463 (tc entry464 (tc entry465 (ce (by decide)))))))

private lemma entry467 : certified 85714899963 82078295040 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry468 : certified 2657161898853 2546992092960 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry469 : certified 82372018864443 78959319828480 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry470 : certified 2553532584797733 2447741479629600 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry471 : certified 2764996773 2564946720 [31, 37] := branch (tc entry467 (tc entry468 (tc entry469 (tc entry470 (ce (by decide))))))

private lemma entry472 : certified 1971442699149 1887949209600 [37] := branch (tc (fun _=>quick 11208815208931 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21099688101311899 0 (by decide)) (ce (by decide)))))

private lemma entry473 : certified 61114723673619 58585423910400 [37] := branch (tc (fun _=>quick 347982760467901 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry474 : certified 1894556433882189 1816207139635200 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry475 : certified 63594925779 58998412800 [31, 37] := branch (tc entry472 (tc entry473 (tc entry474 (ce (by decide)))))

private lemma entry476 : certified 45343182080427 43422980244480 [37] := branch (tc (fun _=>quick 446347122753557 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry477 : certified 1405638644493237 1347469355711520 [37] := branch (tc (fun _=>quick 16536200270878667 0 (by decide)) (ce (by decide)))

private lemma entry478 : certified 1462683292917 1356968132640 [31, 37] := branch (tc entry476 (tc entry477 (ce (by decide))))

private lemma entry479 : certified 1042893187849821 998728694046720 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry480 : certified 33641715737091 31210271688960 [31, 37] := branch (tc entry479 (ce (by decide)))

private lemma entry481 : certified 5226837 4638240 [23, 31, 37] := branch (tc entry466 (tc entry471 (tc entry475 (tc entry478 (tc entry480 (ce (by decide)))))))

private lemma entry482 : certified 63354491277 60754759680 [37] := branch (tc (fun _=>quick 178342957027 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 752473820171163 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry483 : certified 1963989229587 1885296136320 [37] := branch (tc (fun _=>quick 23433123135677 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 28411661249779973 0 (by decide)) (ce (by decide)))))

private lemma entry484 : certified 60883666117197 58446078812160 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry485 : certified 1887393649633107 1811830341763200 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry486 : certified 2043693267 1898586240 [31, 37] := branch (tc entry482 (tc entry483 (tc entry484 (tc entry485 (ce (by decide))))))

private lemma entry487 : certified 1457153299371 1399890920960 [37] := branch (tc (fun _=>quick 7 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 7 0 (by decide)) (ce (by decide)))))

private lemma entry488 : certified 45171752280501 43440365141040 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry489 : certified 1400324320695531 1346695065963520 [37] := branch (tc (fun _=>quick 259 0 (by decide)) (ce (by decide)))

private lemma entry490 : certified 47004945141 43746591280 [31, 37] := branch (tc entry487 (tc entry488 (tc entry489 (ce (by decide)))))

private lemma entry491 : certified 33514525885533 32200022630400 [37] := branch (tc (fun _=>quick 58646941105843 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry492 : certified 1038950302451523 999206952249600 [37] := branch (tc (fun _=>quick 8343428882095853 0 (by decide)) (ce (by decide)))

private lemma entry493 : certified 1081113738243 1006250707200 [31, 37] := branch (tc entry491 (tc entry492 (ce (by decide))))

private lemma entry494 : certified 770834095367259 740603051947520 [37] := branch (tc (fun _=>quick 20382551517255621 6794183839085207 (by decide)) (ce (by decide)))

private lemma entry495 : certified 24865615979589 23143845373360 [31, 37] := branch (tc entry494 (ce (by decide)))

private lemma entry496 : certified 88856229 79107760 [23, 31, 37] := branch (tc entry486 (tc entry490 (tc entry493 (tc entry495 (ce (by decide))))))

private lemma entry497 : certified 1077026351709 1033028812800 [37] := branch (tc (fun _=>quick 7102713562291 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 6569838037269739 0 (by decide)) (ce (by decide)))))

private lemma entry498 : certified 33387816902979 32056175347200 [37] := branch (tc (fun _=>quick 240415955406061 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry499 : certified 1035022323992349 993773717913600 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry500 : certified 34742785539 32282150400 [31, 37] := branch (tc entry497 (tc entry498 (tc entry499 (ce (by decide)))))

private lemma entry501 : certified 24771606089307 23802705561600 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry502 : certified 767919788768517 738627706958400 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry503 : certified 799084067397 743834548800 [31, 37] := branch (tc entry501 (tc entry502 (ce (by decide))))

private lemma entry504 : certified 569746940054061 547505270784000 [37] := branch (tc (fun _=>quick 1591934911682179 0 (by decide)) (ce (by decide)))

private lemma entry505 : certified 18378933550131 17109539712000 [31, 37] := branch (tc entry504 (ce (by decide)))

private lemma entry506 : certified 13104179621243403 12592664270899200 [37] := branch (tc (fun _=>quick 35920613004870773 0 (by decide)) (ce (by decide)))

private lemma entry507 : certified 422715471653013 393520758465600 [31, 37] := branch (tc entry506 (ce (by decide)))

private lemma entry508 : certified 1510555893 1345089600 [23, 31, 37] := branch (tc entry500 (tc entry503 (tc entry505 (tc entry507 (ce (by decide))))))

private lemma entry509 : certified 18309447979053 17561687715840 [37] := branch (tc (fun _=>quick 138429354048643 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry510 : certified 567592887350643 544961121932160 [37] := branch (tc (fun _=>quick 5971096073328413 0 (by decide)) (ce (by decide)))

private lemma entry511 : certified 590627354163 548802741120 [31, 37] := branch (tc entry509 (tc entry510 (ce (by decide))))

private lemma entry512 : certified 421117303518219 404650554452480 [37] := branch (tc (fun _=>quick 7 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry513 : certified 13054636409064789 12556812517853520 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry514 : certified 13584429145749 12645329826640 [31, 37] := branch (tc entry512 (tc entry513 (ce (by decide))))

private lemma entry515 : certified 9685697980919037 9307694489395200 [37] := branch (tc (fun _=>quick 18356220157903187 0 (by decide)) (ce (by decide)))

private lemma entry516 : certified 312441870352227 290865452793600 [31, 37] := branch (tc entry515 (ce (by decide)))

private lemma entry517 : certified 25679450181 22866780880 [23, 31, 37] := branch (tc entry511 (tc entry514 (tc entry516 (ce (by decide)))))

private lemma entry518 : certified 311260615643901 298548889067520 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry519 : certified 9649079084960931 9264345213876480 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry520 : certified 10040665020771 9329652783360 [31, 37] := branch (tc entry518 (tc entry519 (ce (by decide))))

private lemma entry521 : certified 7158994159809723 6879063985597440 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry522 : certified 230935295477733 214970749549920 [31, 37] := branch (tc entry521 (ce (by decide)))

private lemma entry523 : certified 436550653077 388735532640 [23, 31, 37] := branch (tc entry520 (tc entry522 (ce (by decide))))

private lemma entry524 : certified 5291430465946317 5075331312046080 [37] := branch (tc (fun _=>quick 54363740243997987 0 (by decide)) (ce (by decide)))

private lemma entry525 : certified 170691305353107 158604103501440 [31, 37] := branch (tc entry524 (ce (by decide)))

private lemma entry526 : certified 7421361102309 6608504312560 [23, 31, 37] := branch (tc entry525 (ce (by decide)))

private lemma entry527 : certified 307461 257680 [17, 23, 31, 37] := branch (tc entry481 (tc entry496 (tc entry508 (tc entry517 (tc entry523 (tc entry526 (ce (by decide))))))))

private lemma entry528 : certified 40994082591 39184072704 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 8547 0 (by decide)) (ce (by decide))))))

private lemma entry529 : certified 1270816560321 1215930756096 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))))

private lemma entry530 : certified 39395313369951 37695077941248 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 28749 0 (by decide)) (ce (by decide))))

private lemma entry531 : certified 1221254714468481 1168548640680960 [37] := branch (tc (fun _=>quick 8547 0 (by decide)) (ce (by decide)))

private lemma entry532 : certified 1322389761 1224502272 [31, 37] := branch (tc entry528 (tc entry529 (tc entry530 (tc entry531 (ce (by decide))))))

private lemma entry533 : certified 942863899593 902866341888 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))))

private lemma entry534 : certified 29228780887383 28017071171712 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry535 : certified 906092207508873 868557420896256 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry536 : certified 30414964503 28214573184 [31, 37] := branch (tc entry533 (tc entry534 (tc entry535 (ce (by decide)))))

private lemma entry537 : certified 21685869690639 20767558533120 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry538 : certified 672261960409809 644443300730880 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry539 : certified 699544183569 648986204160 [31, 37] := branch (tc entry537 (tc entry538 (ce (by decide))))

private lemma entry540 : certified 498775002884697 477655478931456 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry541 : certified 15462025089425607 14822246580591744 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry542 : certified 16089516222087 14926733716608 [31, 37] := branch (tc entry540 (tc entry541 (ce (by decide))))

private lemma entry543 : certified 11471825066348031 10986077648093184 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry544 : certified 370058873108001 343314926502912 [31, 37] := branch (tc entry543 (ce (by decide)))

private lemma entry545 : certified 57495207 51020928 [23, 31, 37] := branch (tc entry532 (tc entry536 (tc entry539 (tc entry542 (tc entry544 (ce (by decide)))))))

private lemma entry546 : certified 696899404047 668306128896 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))))

private lemma entry547 : certified 21603881525457 20738374562304 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry548 : certified 669720327289167 642910495997952 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry549 : certified 22480625937 20884566528 [31, 37] := branch (tc entry546 (tc entry547 (tc entry548 (ce (by decide)))))

private lemma entry550 : certified 16028686293081 15398887053312 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry551 : certified 496889275085511 477846713873088 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry552 : certified 15403567527650841 14813729345286144 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry553 : certified 517054396551 481215220416 [31, 37] := branch (tc entry550 (tc entry551 (tc entry552 (ce (by decide)))))

private lemma entry554 : certified 368659784740863 354202248314880 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry555 : certified 11428453326966753 10991338518021120 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry556 : certified 11892251120673 11068820259840 [31, 37] := branch (tc entry554 (tc entry555 (ce (by decide))))

private lemma entry557 : certified 8479175049039849 8146679557330944 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry558 : certified 273521775775479 254583736166592 [31, 37] := branch (tc entry557 (ce (by decide)))

private lemma entry559 : certified 977418519 870190272 [23, 31, 37] := branch (tc entry549 (tc entry553 (tc entry556 (tc entry558 (ce (by decide))))))

private lemma entry560 : certified 11847289868799 11363381084160 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry561 : certified 367265985932769 352619919267840 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry562 : certified 11385245563915839 10931572602961920 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry563 : certified 382170640929 355105658880 [31, 37] := branch (tc entry560 (tc entry561 (tc entry562 (ce (by decide)))))

private lemma entry564 : certified 272487666982377 261831239147520 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry565 : certified 8447117676453687 8124950639796480 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry566 : certified 8789924741367 8182226223360 [31, 37] := branch (tc entry564 (tc entry565 (ce (by decide))))

private lemma entry567 : certified 6267216340594671 6022591974604800 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry568 : certified 202168269051441 188205999206400 [31, 37] := branch (tc entry567 (ce (by decide)))

private lemma entry569 : certified 16616114823 14796069120 [23, 31, 37] := branch (tc entry563 (tc entry566 (tc entry568 (ce (by decide)))))

private lemma entry570 : certified 201403927769583 193179655323648 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry571 : certified 6243521760857073 5994606179261952 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry572 : certified 6496900895793 6036864228864 [31, 37] := branch (tc entry570 (tc entry571 (ce (by decide))))

private lemma entry573 : certified 4632290338700409 4451181224749056 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry574 : certified 149428720603239 139099413273408 [31, 37] := branch (tc entry573 (ce (by decide)))

private lemma entry575 : certified 282473951991 251536009536 [23, 31, 37] := branch (tc entry572 (tc entry574 (ce (by decide))))

private lemma entry576 : certified 3423866772082911 3284056317394944 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry577 : certified 110447315228481 102626759918592 [31, 37] := branch (tc entry576 (ce (by decide)))

private lemma entry578 : certified 4802057183847 4276114996608 [23, 31, 37] := branch (tc entry577 (ce (by decide)))

private lemma entry579 : certified 3382071 2834496 [17, 23, 31, 37] := branch (tc entry545 (tc entry559 (tc entry569 (tc entry575 (tc entry578 (ce (by decide)))))))

private lemma entry580 : certified 450934908501 431025020928 [37] := branch (tc (fun _=>quick 1680345634795 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 1987760586320611 0 (by decide)) (ce (by decide)))))

private lemma entry581 : certified 13978982163531 13375245180672 [37] := branch (tc (fun _=>quick 7610756929717 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry582 : certified 433348447069461 414646070132736 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry583 : certified 13433801859153291 12854041643646720 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry584 : certified 14546287371 13469531904 [31, 37] := branch (tc entry580 (tc entry581 (tc entry582 (tc entry583 (ce (by decide))))))

private lemma entry585 : certified 10371502895523 9931534857216 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry586 : certified 321516589761213 308187941037984 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry587 : certified 9967014282597603 9554136532641792 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry588 : certified 334564609533 310360464288 [31, 37] := branch (tc entry585 (tc entry586 (tc entry587 (ce (by decide)))))

private lemma entry589 : certified 238544566597029 228443261091840 [37] := branch (tc (fun _=>quick 2135954593398331 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry590 : certified 7394881564507899 7088879945756160 [37] := branch (tc (fun _=>quick 73753981835256421 0 (by decide)) (ce (by decide)))

private lemma entry591 : certified 7694986019259 7138851909120 [31, 37] := branch (tc entry589 (tc entry590 (ce (by decide))))

private lemma entry592 : certified 5486525031731667 5254212964488192 [37] := branch (tc (fun _=>quick 50755266927058301 0 (by decide)) (ce (by decide)))

private lemma entry593 : certified 176984678442957 164194155140256 [31, 37] := branch (tc entry592 (ce (by decide)))

private lemma entry594 : certified 632447277 561230496 [23, 31, 37] := branch (tc entry584 (tc entry588 (tc entry591 (tc entry593 (ce (by decide))))))

private lemma entry595 : certified 7665893444517 7351371190272 [37] := branch (tc (fun _=>quick 1954411271227 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 850233060290483 0 (by decide)) (ce (by decide)))))

private lemma entry596 : certified 237642696780027 228122237248128 [37] := branch (tc (fun _=>quick 1111088421031013 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry597 : certified 7366923600180837 7072019085041664 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry598 : certified 247286885307 229730349696 [31, 37] := branch (tc entry595 (tc entry596 (tc entry597 (ce (by decide)))))

private lemma entry599 : certified 176315549223891 169387844509184 [37] := branch (tc (fun _=>quick 7 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry600 : certified 5465782025940621 5256316549925616 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry601 : certified 5687598362061 5293370140912 [31, 37] := branch (tc entry599 (tc entry600 (ce (by decide))))

private lemma entry602 : certified 4055257632149493 3896226730844160 [37] := branch (tc (fun _=>quick 20116171675461003 0 (by decide)) (ce (by decide)))

private lemma entry603 : certified 130814762327403 121757085338880 [31, 37] := branch (tc entry602 (ce (by decide)))

private lemma entry604 : certified 10751603709 9572097904 [23, 31, 37] := branch (tc entry598 (tc entry601 (tc entry603 (ce (by decide)))))

private lemma entry605 : certified 130320188556789 124997256069120 [37] := branch (tc (fun _=>quick 371942127213451 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry606 : certified 4039925845260459 3878821102394880 [37] := branch (tc (fun _=>quick 5411493179073301 0 (by decide)) (ce (by decide)))

private lemma entry607 : certified 4203877050219 3906164252160 [31, 37] := branch (tc entry605 (tc entry606 (ce (by decide))))

private lemma entry608 : certified 2997364336806147 2880145108592640 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry609 : certified 96689172155037 90004534643520 [31, 37] := branch (tc entry608 (ce (by decide)))

private lemma entry610 : certified 182777263053 162756843840 [23, 31, 37] := branch (tc entry607 (tc entry609 (ce (by decide))))

private lemma entry611 : certified 2215443205465413 2124977299009536 [37] := branch (tc (fun _=>quick 25101603173080539 0 (by decide)) (ce (by decide)))

private lemma entry612 : certified 71465909853723 66405540594048 [31, 37] := branch (tc entry611 (ce (by decide)))

private lemma entry613 : certified 3107213471901 2766897524752 [23, 31, 37] := branch (tc entry612 (ce (by decide)))

private lemma entry614 : certified 37202781 31179472 [17, 23, 31, 37] := branch (tc entry594 (tc entry604 (tc entry610 (tc entry613 (ce (by decide))))))

private lemma entry615 : certified 4960283993511 4741275451392 [37] := branch (tc (fun _=>quick 24655369851809 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 70985823775805321 0 (by decide)) (ce (by decide)))))

private lemma entry616 : certified 153768803798841 147127703851008 [37] := branch (tc (fun _=>quick 1765247611114559 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry617 : certified 4766832917764071 4561106984239104 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry618 : certified 160009161081 148164857856 [31, 37] := branch (tc entry615 (tc entry616 (tc entry617 (ce (by decide)))))

private lemma entry619 : certified 114086531850753 109246888525824 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry620 : certified 3536682487373343 3390067509566976 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry621 : certified 3680210704863 3413965266432 [31, 37] := branch (tc entry619 (tc entry620 (ce (by decide))))

private lemma entry622 : certified 2623990232567319 2512875989237760 [37] := branch (tc (fun _=>quick 1639954300020881 0 (by decide)) (ce (by decide)))

private lemma entry623 : certified 84644846211849 78527374663680 [31, 37] := branch (tc entry622 (ce (by decide)))

private lemma entry624 : certified 6956920047 6173535744 [23, 31, 37] := branch (tc entry618 (tc entry621 (tc entry623 (ce (by decide)))))

private lemma entry625 : certified 84324827889687 80865086865408 [37] := branch (tc (fun _=>quick 666974577437329 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry626 : certified 2614069664580297 2509344726792192 [37] := branch (tc (fun _=>quick 23252891786309455 0 (by decide)) (ce (by decide)))

private lemma entry627 : certified 2720155738377 2527033964544 [31, 37] := branch (tc entry625 (tc entry626 (ce (by decide))))

private lemma entry628 : certified 1939471041462801 1863266376523776 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry629 : certified 62563581982671 58227074266368 [31, 37] := branch (tc entry628 (ce (by decide)))

private lemma entry630 : certified 118267640799 105293081856 [23, 31, 37] := branch (tc entry627 (tc entry629 (ce (by decide))))

private lemma entry631 : certified 1433522074124679 1374969880903680 [37] := branch (tc (fun _=>quick 4350519983800961 0 (by decide)) (ce (by decide)))

private lemma entry632 : certified 46242647552409 42967808778240 [31, 37] := branch (tc entry631 (ce (by decide)))

private lemma entry633 : certified 2010549893583 1790325365760 [23, 31, 37] := branch (tc entry632 (ce (by decide)))

private lemma entry634 : certified 409230591 342974208 [17, 23, 31, 37] := branch (tc entry624 (tc entry630 (tc entry633 (ce (by decide)))))

private lemma entry635 : certified 54563123928621 52154030186496 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry636 : certified 1691456841787251 1618404749224704 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry637 : certified 1760100771891 1629813443328 [31, 37] := branch (tc entry635 (tc entry636 (ce (by decide))))

private lemma entry638 : certified 1254951850358283 1201715778880512 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry639 : certified 40482317753493 37553618090016 [31, 37] := branch (tc entry638 (ce (by decide)))

private lemma entry640 : certified 76526120517 67908893472 [23, 31, 37] := branch (tc entry637 (tc entry639 (ce (by decide))))

private lemma entry641 : certified 927573106786557 889515959291904 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry642 : certified 29921713122147 27797373727872 [31, 37] := branch (tc entry641 (ce (by decide)))

private lemma entry643 : certified 1300944048789 1158223905328 [23, 31, 37] := branch (tc entry642 (ce (by decide)))

private lemma entry644 : certified 15768742815371469 15124668754083840 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry645 : certified 508669123076499 472645898565120 [31, 37] := branch (tc entry644 (ce (by decide)))

private lemma entry646 : certified 22116048829413 19693579106880 [23, 31, 37] := branch (tc entry645 (ce (by decide)))

private lemma entry647 : certified 4501536501 3772716304 [17, 23, 31, 37] := branch (tc entry640 (tc entry643 (tc entry646 (ce (by decide)))))

private lemma entry648 : certified 600194363214831 573694332272640 [37] := branch (tc (fun _=>quick 5598119352349289 0 (by decide)) (ce (by decide)))

private lemma entry649 : certified 19361108490801 17927947883520 [31, 37] := branch (tc entry648 (ce (by decide)))

private lemma entry650 : certified 13804470353941113 13218873572782080 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry651 : certified 445305495288423 413089799149440 [31, 37] := branch (tc entry650 (ce (by decide)))

private lemma entry652 : certified 841787325687 746997828480 [23, 31, 37] := branch (tc entry649 (tc entry651 (ce (by decide))))

private lemma entry653 : certified 10203304174652127 9784675555983360 [37] := branch (tc (fun _=>quick 25430615463060697 0 (by decide)) (ce (by decide)))

private lemma entry654 : certified 329138844343617 305771111124480 [31, 37] := branch (tc entry653 (ce (by decide)))

private lemma entry655 : certified 14310384536679 12740462963520 [23, 31, 37] := branch (tc entry654 (ce (by decide)))

private lemma entry656 : certified 49516901511 41499879360 [17, 23, 31, 37] := branch (tc entry652 (tc entry655 (ce (by decide))))

private lemma entry657 : certified 6602137995363141 6310637655220224 [37] := branch (tc (fun _=>quick 53222973555399643 0 (by decide)) (ce (by decide)))

private lemma entry658 : certified 212972193398811 197207426725632 [31, 37] := branch (tc entry657 (ce (by decide)))

private lemma entry659 : certified 9259660582557 8216976113568 [23, 31, 37] := branch (tc entry658 (ce (by decide)))

private lemma entry660 : certified 544685916621 456498672976 [17, 23, 31, 37] := branch (tc entry659 (ce (by decide)))

private lemma entry661 : certified 21 16 [11, 17, 23, 31, 37] := branch (tc entry234 (tc entry355 (tc entry460 (tc entry527 (tc entry579 (tc entry614 (tc entry634 (tc entry647 (tc entry656 (tc entry660 (ce (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry662 : safe 725187309 718626816 1 41 48 :=
  scan_sound 725187309 718626816 1 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(25198639903,1),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(16222916561,0),(3,0),(33,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry663 : safe 725187309 718626816 1 137 42 :=
  scan_sound 725187309 718626816 1 137 [(69,0),(21,0),(3,0),(11,0),(5,0),(3,0),(24695410483,0),(14938919849,0),(3,0),(5,0),(30644674235,1),(3,0),(7,0),(37746322565,1),(3,0),(21,0),(13,0),(3,0),(36996169291,1),(5,0),(3,0),(39586074133,1),(21,0),(3,0),(5,0),(11,0),(3,0),(29649351697,0),(45040190831,1),(3,0),(33,0),(13194121433,0),(3,0),(7,0),(5,0),(3,0),(11,0),(3384278837,0),(3,0),(5,0),(7,0),(3,0)] (by decide)
private lemma entry664 : barrier 725187309 718626816 1 := block (n:=90) (join entry662 entry663) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry665 : safe 725187309 718626816 2 41 48 :=
  scan_sound 725187309 718626816 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(635686247567,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1138100651951,0),(3,0),(1015330608119,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry666 : safe 725187309 718626816 2 137 42 :=
  scan_sound 725187309 718626816 2 137 [(777,0),(4532047532903,0),(3,0),(11,0),(5,0),(3,0),(651,0),(21,0),(3,0),(5,0),(5653867315511,0),(3,0),(7,0),(21,0),(3,0),(1243937341343,0),(13,0),(3,0),(1258244170199,0),(5,0),(3,0),(21,0),(2062857492455,0),(3,0),(5,0),(11,0),(3,0),(651,0),(21,0),(3,0),(9183029575559,0),(2178612986207,0),(3,0),(7,0),(5,0),(3,0),(11,0),(3441,0),(3,0),(5,0),(7,0),(3,0)] (by decide)
private lemma entry667 : barrier 725187309 718626816 2 := block (n:=90) (join entry665 entry666) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry668 : safe 725187309 718626816 3 41 48 :=
  scan_sound 725187309 718626816 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(15352511712511,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(454635477442769,0),(3,0),(33,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry669 : safe 725187309 718626816 3 137 42 :=
  scan_sound 725187309 718626816 3 137 [(69,0),(21,0),(3,0),(11,0),(5,0),(3,0),(51,0),(49082592203033,0),(3,0),(5,0),(51,0),(3,0),(7,0),(870282981504221,0),(3,0),(21,0),(13,0),(3,0),(57814703876371,0),(5,0),(3,0),(111,0),(21,0),(3,0),(5,0),(11,0),(3,0),(1887,0),(465571550818031,0),(3,0),(33,0),(1319168109105833,0),(3,0),(7,0),(5,0),(3,0),(11,0),(836517621201773,0),(3,0),(5,0),(7,0),(3,0)] (by decide)
private lemma entry670 : barrier 725187309 718626816 3 := block (n:=90) (join entry668 entry669) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry671 : safe 725187309 718626816 4 41 48 :=
  scan_sound 725187309 718626816 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(33,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(29800430857967279,0),(3,0),(21390444630482687,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry672 : safe 725187309 718626816 4 137 42 :=
  scan_sound 725187309 718626816 4 137 [(33,0),(11915867731910111,0),(3,0),(11,0),(5,0),(3,0),(51718117535385695,0),(74661262321721807,0),(3,0),(5,0),(1023,0),(3,0),(7,0),(1023,0),(3,0),(156592305546294671,0),(13,0),(3,0),(153630757745731775,0),(5,0),(3,0),(33,0),(33,0),(3,0),(5,0),(11,0),(3,0),(33,0),(7236935496313775,0),(3,0),(256928200027300895,0),(244593295376908559,0),(3,0),(7,0),(5,0),(3,0),(11,0),(400401281592347327,0),(3,0),(5,0),(7,0),(3,0)] (by decide)
private lemma entry673 : barrier 725187309 718626816 4 := block (n:=90) (join entry671 entry672) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry674 : safe 725187309 718626816 5 41 33 :=
  scan_sound 725187309 718626816 5 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma entry675 : barrier 725187309 718626816 5 := block (n:=33) entry674 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry676 : safe 725187309 718626816 6 41 7 :=
  scan_sound 725187309 718626816 6 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0)] (by decide)
private lemma entry677 : barrier 725187309 718626816 6 := block (n:=7) entry676 (by decide)
private lemma entry678 : barrier 725187309 718626816 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry679 : certified 725187309 718626816 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry664
  · exact entry667
  · exact entry670
  · exact entry673
  · exact entry675
  · exact entry677
  · exact entry678

private lemma entry680 : certified 19599657 18911232 [37] := branch (tc entry679 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 171457504583 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (tc (fun _=>quick 16564720615546739 0 (by decide)) (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry681 : safe 22480806579 22299888384 1 41 48 :=
  scan_sound 22480806579 22299888384 1 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(365338472975,0),(3,0),(33,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry682 : safe 22480806579 22299888384 1 137 48 :=
  scan_sound 22480806579 22299888384 1 137 [(69,0),(21,0),(3,0),(11,0),(5,0),(3,0),(568019203693,0),(1085453849399,0),(3,0),(5,0),(465500122085,0),(3,0),(7,0),(1057713018587,0),(3,0),(21,0),(13,0),(3,0),(1015135294549,0),(5,0),(3,0),(667165850443,0),(21,0),(3,0),(5,0),(11,0),(3,0),(1391151597007,0),(449768828081,0),(3,0),(33,0),(1157424449543,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1526464800299,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(82451062939,0),(69,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry683 : safe 22480806579 22299888384 1 233 8 :=
  scan_sound 22480806579 22299888384 1 233 [(1687451146057,0),(5,0),(3,0),(1761159741343,0),(33,0),(3,0),(5,0),(13,0)] (by decide)
private lemma entry684 : barrier 22480806579 22299888384 1 := block (n:=104) (join entry681 (join entry682 entry683)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry685 : safe 22480806579 22299888384 2 41 48 :=
  scan_sound 22480806579 22299888384 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(75377670016625,0),(3,0),(117481612720937,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry686 : safe 22480806579 22299888384 2 137 48 :=
  scan_sound 22480806579 22299888384 2 137 [(777,0),(66279820709561,0),(3,0),(11,0),(5,0),(3,0),(651,0),(21,0),(3,0),(5,0),(128361690657257,0),(3,0),(7,0),(21,0),(3,0),(157871408255105,0),(13,0),(3,0),(114608775338057,0),(5,0),(3,0),(21,0),(120582977416505,0),(3,0),(5,0),(11,0),(3,0),(651,0),(21,0),(3,0),(30616563429017,0),(230165055996353,0),(3,0),(7,0),(5,0),(3,0),(11,0),(3441,0),(3,0),(5,0),(7,0),(3,0),(13,0),(84934317621809,0),(3,0),(68961769301225,0),(175560328135769,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry687 : safe 22480806579 22299888384 2 233 8 :=
  scan_sound 22480806579 22299888384 2 233 [(21,0),(5,0),(3,0),(118956839608913,0),(144418570211729,0),(3,0),(5,0),(13,0)] (by decide)
private lemma entry688 : barrier 22480806579 22299888384 2 := block (n:=104) (join entry685 (join entry686 entry687)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry689 : safe 22480806579 22299888384 3 41 48 :=
  scan_sound 22480806579 22299888384 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2775175839121679,0),(3,0),(33,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry690 : safe 22480806579 22299888384 3 137 48 :=
  scan_sound 22480806579 22299888384 3 137 [(69,0),(21,0),(3,0),(11,0),(5,0),(3,0),(51,0),(11651592200775623,0),(3,0),(5,0),(51,0),(3,0),(7,0),(4567343850843011,0),(3,0),(21,0),(13,0),(3,0),(3692784403379341,0),(5,0),(3,0),(111,0),(21,0),(3,0),(5,0),(11,0),(3,0),(1887,0),(31149528379486001,0),(3,0),(33,0),(50027601614783543,0),(3,0),(7,0),(5,0),(3,0),(11,0),(10675372078228211,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(24150035247153859,0),(69,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry691 : safe 22480806579 22299888384 3 233 8 :=
  scan_sound 22480806579 22299888384 3 233 [(79555197509194681,0),(5,0),(3,0),(82512059641206463,0),(33,0),(3,0),(5,0),(13,0)] (by decide)
private lemma entry692 : barrier 22480806579 22299888384 3 := block (n:=104) (join entry689 (join entry690 entry691)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry693 : safe 22480806579 22299888384 4 41 47 :=
  scan_sound 22480806579 22299888384 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(755316954552311153,0),(3,0),(2021103755837752097,0),(7,0)] (by decide)
private lemma entry694 : barrier 22480806579 22299888384 4 := block (n:=47) entry693 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry695 : safe 22480806579 22299888384 5 41 10 :=
  scan_sound 22480806579 22299888384 5 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)
private lemma entry696 : barrier 22480806579 22299888384 5 := block (n:=10) entry695 (by decide)
private lemma entry697 : barrier 22480806579 22299888384 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry698 : barrier 22480806579 22299888384 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry699 : certified 22480806579 22299888384 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry684
  · exact entry688
  · exact entry692
  · exact entry694
  · exact entry696
  · exact entry697
  · exact entry698

private lemma entry700 : certified 607589367 586839168 [37] := branch (tc entry699 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 857060198873 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry701 : certified 18835270377 18192605184 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 1221 0 (by decide)) (ce (by decide))))))

private lemma entry702 : certified 583893381687 563971351680 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))))

private lemma entry703 : certified 18100694832297 17483112493056 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry704 : certified 561121539801207 541976487875712 [37] := branch (tc (fun _=>quick 1114062305682161 0 (by decide)) (ce (by decide)))

private lemma entry705 : certified 632247 590976 [31, 37] := branch (tc entry680 (tc entry700 (tc entry701 (tc entry702 (tc entry703 (tc entry704 (ce (by decide))))))))

private lemma entry706 : certified 450792111 435746304 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 4557 0 (by decide)) (ce (by decide)))))))

private lemma entry707 : certified 13974555441 13521752496 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry708 : certified 433211218671 419187944448 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 5439 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))))

private lemma entry709 : certified 13429547778801 12994839894960 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 1617 0 (by decide)) (ce (by decide))))

private lemma entry710 : certified 416315981142831 402840050360832 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry711 : certified 12905795415427761 12488041574802864 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry712 : certified 14541681 13617072 [31, 37] := branch (tc entry706 (tc entry707 (tc entry708 (tc entry709 (tc entry710 (tc entry711 (ce (by decide))))))))

private lemma entry713 : certified 10368218553 10022952960 [37] := branch (tc (fun _=>quick 70948449983 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 138793892305367 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry714 : certified 321414775143 311024759040 [37] := branch (tc (fun _=>quick 59240317793 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 2483879816637257 0 (by decide)) (ce (by decide)))))

private lemma entry715 : certified 9963858029433 9642080747520 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))))

private lemma entry716 : certified 308879598912423 298904816390400 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry717 : certified 9575267566285113 9266049621319680 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry718 : certified 334458663 313217280 [31, 37] := branch (tc entry713 (tc entry714 (tc entry715 (tc entry716 (tc entry717 (ce (by decide)))))))

private lemma entry719 : certified 238469026719 230528706048 [37] := branch (tc (fun _=>quick 532595511193 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 3301204464487489 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry720 : certified 7392539828289 7153593909552 [37] := branch (tc (fun _=>quick 74981304547111 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 51922692647107039 0 (by decide)) (ce (by decide)))))

private lemma entry721 : certified 229168734676959 221768615218176 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry722 : certified 7104230774985729 6874834275785520 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry723 : certified 7692549249 7204022064 [31, 37] := branch (tc entry719 (tc entry720 (tc entry721 (tc entry722 (ce (by decide))))))

private lemma entry724 : certified 5484787614537 5302161027072 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry725 : certified 170028416050647 164532684371328 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry726 : certified 5270880897570057 5100678908043264 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry727 : certified 176928632727 165692532096 [31, 37] := branch (tc entry724 (tc entry725 (tc entry726 (ce (by decide)))))

private lemma entry728 : certified 126150115134351 121949704410624 [37] := branch (tc (fun _=>quick 119658634061065 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry729 : certified 3910653569164881 3784251764992176 [37] := branch (tc (fun _=>quick 23823636796674679 0 (by decide)) (ce (by decide)))

private lemma entry730 : certified 4069358552721 3810928262832 [31, 37] := branch (tc entry728 (tc entry729 (ce (by decide))))

private lemma entry731 : certified 2901452648090073 2804843202232320 [37] := branch (tc (fun _=>quick 9439338535049183 0 (by decide)) (ce (by decide)))

private lemma entry732 : certified 93595246712583 87651350069760 [31, 37] := branch (tc entry731 (ce (by decide)))

private lemma entry733 : certified 27489 24624 [23, 31, 37] := branch (tc entry705 (tc entry712 (tc entry718 (tc entry723 (tc entry727 (tc entry730 (tc entry732 (ce (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry734 : safe 12328184253 12256579584 1 41 48 :=
  scan_sound 12328184253 12256579584 1 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry735 : safe 12328184253 12256579584 1 137 48 :=
  scan_sound 12328184253 12256579584 1 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(81314436251,0),(5,0),(3,0),(240320885189,0),(21,0),(3,0),(5,0),(11,0),(3,0),(615122596865,0),(324454894975,0),(3,0),(33,0),(108178738249,0),(3,0),(7,0),(5,0),(3,0),(11,0),(616066953445,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(313473767285,0),(69,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry736 : safe 12328184253 12256579584 1 233 48 :=
  scan_sound 12328184253 12256579584 1 233 [(820598650727,0),(5,0),(3,0),(478454944049,0),(33,0),(3,0),(5,0),(13,0),(3,0),(21,0),(11,0),(3,0),(207538826687,0),(7,0),(3,0),(33,0),(5,0),(3,0),(16391125499,0),(51,0),(3,0),(5,0),(405207942019,0),(3,0),(1020992380823,0),(520193311021,0),(3,0),(7,0),(17,0),(3,0),(147,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(70917,0),(3,0),(931411080377,0),(999599478199,0),(3,0),(131371298219,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry737 : safe 12328184253 12256579584 1 329 8 :=
  scan_sound 12328184253 12256579584 1 329 [(7,0),(957188599261,0),(3,0),(5,0),(270120315151,0),(3,0),(11,0),(7,0)] (by decide)
private lemma entry738 : barrier 12328184253 12256579584 1 := block (n:=152) (join (join entry734 entry735) (join entry736 entry737)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry739 : safe 12328184253 12256579584 2 41 48 :=
  scan_sound 12328184253 12256579584 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry740 : safe 12328184253 12256579584 2 137 48 :=
  scan_sound 12328184253 12256579584 2 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(31227164756839,0),(5,0),(3,0),(21,0),(18921065922679,0),(3,0),(5,0),(11,0),(3,0),(651,0),(21,0),(3,0),(138102052212247,0),(28200551721583,0),(3,0),(7,0),(5,0),(3,0),(11,0),(3441,0),(3,0),(5,0),(7,0),(3,0),(13,0),(76659802865407,0),(3,0),(2325955546567,0),(45149081225047,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry741 : safe 12328184253 12256579584 2 233 48 :=
  scan_sound 12328184253 12256579584 2 233 [(21,0),(5,0),(3,0),(144509246169055,0),(166374702531487,0),(3,0),(5,0),(13,0),(3,0),(32675217478807,0),(11,0),(3,0),(77082531929791,0),(7,0),(3,0),(147,0),(5,0),(3,0),(111,0),(92746015809439,0),(3,0),(5,0),(21,0),(3,0),(1327911050287,0),(8628030399319,0),(3,0),(7,0),(17,0),(3,0),(26780646056407,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(921,0),(3,0),(106754742206863,0),(307406458945135,0),(3,0),(21,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry742 : safe 12328184253 12256579584 2 329 8 :=
  scan_sound 12328184253 12256579584 2 329 [(7,0),(21,0),(3,0),(5,0),(215747358841951,0),(3,0),(11,0),(7,0)] (by decide)
private lemma entry743 : barrier 12328184253 12256579584 2 := block (n:=152) (join (join entry739 entry740) (join entry741 entry742)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry744 : safe 12328184253 12256579584 3 41 48 :=
  scan_sound 12328184253 12256579584 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry745 : safe 12328184253 12256579584 3 137 48 :=
  scan_sound 12328184253 12256579584 3 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(3868183208557283,0),(5,0),(3,0),(111,0),(21,0),(3,0),(5,0),(11,0),(3,0),(1887,0),(16115989627698943,0),(3,0),(33,0),(30328523979604249,0),(3,0),(7,0),(5,0),(3,0),(11,0),(16119748967162269,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(1958800894093517,0),(69,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry746 : safe 12328184253 12256579584 3 233 48 :=
  scan_sound 12328184253 12256579584 3 233 [(21498291681446903,0),(5,0),(3,0),(51424109547896849,0),(33,0),(3,0),(5,0),(13,0),(3,0),(6069,0),(11,0),(3,0),(44027382983299007,0),(7,0),(3,0),(33,0),(5,0),(3,0),(79646370695215619,0),(51,0),(3,0),(5,0),(81295869734199067,0),(3,0),(71434954455406727,0),(85115246201222773,0),(3,0),(7,0),(17,0),(3,0),(2499,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(70917,0),(3,0),(17171850841022057,0),(119667720820360423,0),(3,0),(47128726639988627,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry747 : safe 12328184253 12256579584 3 329 8 :=
  scan_sound 12328184253 12256579584 3 329 [(7,0),(46055388967281157,0),(3,0),(5,0),(3049063347267247,0),(3,0),(11,0),(7,0)] (by decide)
private lemma entry748 : barrier 12328184253 12256579584 3 := block (n:=152) (join (join entry744 entry745) (join entry746 entry747)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry749 : safe 12328184253 12256579584 4 41 48 :=
  scan_sound 12328184253 12256579584 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry750 : safe 12328184253 12256579584 4 137 8 :=
  scan_sound 12328184253 12256579584 4 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0)] (by decide)
private lemma entry751 : barrier 12328184253 12256579584 4 := block (n:=56) (join entry749 entry750) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry752 : safe 12328184253 12256579584 5 41 13 :=
  scan_sound 12328184253 12256579584 5 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)
private lemma entry753 : barrier 12328184253 12256579584 5 := block (n:=13) entry752 (by decide)
private lemma entry754 : barrier 12328184253 12256579584 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry755 : barrier 12328184253 12256579584 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry756 : certified 12328184253 12256579584 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry738
  · exact entry743
  · exact entry748
  · exact entry751
  · exact entry753
  · exact entry754
  · exact entry755

private lemma entry757 : certified 333194169 322541568 [37] := branch (tc entry756 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 196693862359 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry758 : certified 10329019239 10008868032 [37] := branch (tc (fun _=>quick 50926093921 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21249641442889 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry759 : certified 320199596409 310284988416 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))))

private lemma entry760 : certified 9926187488679 9618844720320 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))))

private lemma entry761 : certified 307711812149049 298184196409344 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry762 : certified 9539066176620519 9243710098769088 [37] := branch (tc (fun _=>quick 18753685306889569 0 (by decide)) (ce (by decide)))

private lemma entry763 : certified 10748199 10079424 [31, 37] := branch (tc entry757 (tc entry758 (tc entry759 (tc entry760 (tc entry761 (tc entry762 (ce (by decide))))))))

private lemma entry764 : certified 7663465887 7431895296 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 4557 0 (by decide)) (ce (by decide)))))))

private lemma entry765 : certified 237567442497 230621000904 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry766 : certified 7364590717407 7149483274752 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 5439 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))))

private lemma entry767 : certified 228302312239617 221634213764040 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 1617 0 (by decide)) (ce (by decide))))

private lemma entry768 : certified 7077371679428127 6870660858931968 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry769 : certified 247208577 232246728 [31, 37] := branch (tc entry764 (tc entry765 (tc entry766 (tc entry767 (tc entry768 (ce (by decide)))))))

private lemma entry770 : certified 176259715401 170947031040 [37] := branch (tc (fun _=>quick 38609596879 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 2598950072034151 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry771 : certified 5464051177431 5304700056960 [37] := branch (tc (fun _=>quick 6839930898769 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 40855280718600121 0 (by decide)) (ce (by decide)))))

private lemma entry772 : certified 169385586500361 164451043860480 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry773 : certified 5250953181511191 5097987701769600 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry774 : certified 5685797271 5342094720 [31, 37] := branch (tc entry770 (tc entry771 (tc entry772 (tc entry773 (ce (by decide))))))

private lemma entry775 : certified 4053973454223 3931795153152 [37] := branch (tc (fun _=>quick 7875332047625 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 30367452986222897 0 (by decide)) (ce (by decide)))))

private lemma entry776 : certified 125673177080913 122008518346248 [37] := branch (tc (fun _=>quick 1328059315819223 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry777 : certified 3895868489508303 3782386937332224 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry778 : certified 130773337233 122868598536 [31, 37] := branch (tc entry775 (tc entry776 (tc entry777 (ce (by decide)))))

private lemma entry779 : certified 93241389447129 90431301961728 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry780 : certified 2890483072860999 2806196338999872 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry781 : certified 3007786756359 2825978186304 [31, 37] := branch (tc entry779 (tc entry780 (ce (by decide))))

private lemma entry782 : certified 2144551957283967 2079919958558976 [37] := branch (tc (fun _=>quick 14020361639550329 0 (by decide)) (ce (by decide)))

private lemma entry783 : certified 69179095396257 64997498704968 [31, 37] := branch (tc entry782 (ce (by decide)))

private lemma entry784 : certified 467313 419976 [23, 31, 37] := branch (tc entry763 (tc entry769 (tc entry774 (tc entry778 (tc entry781 (tc entry783 (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry785 : safe 209579132301 208401776640 1 41 48 :=
  scan_sound 209579132301 208401776640 1 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry786 : safe 209579132301 208401776640 1 137 48 :=
  scan_sound 209579132301 208401776640 1 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(6491500464757,0),(21,0),(3,0),(5,0),(11,0),(3,0),(8527741166833,0),(2257144685711,0),(3,0),(33,0),(156038234297,0),(3,0),(7,0),(5,0),(3,0),(11,0),(11322503526293,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(5901043598629,0),(69,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry787 : safe 209579132301 208401776640 1 233 48 :=
  scan_sound 209579132301 208401776640 1 233 [(532779980791,0),(5,0),(3,0),(3675950489377,0),(33,0),(3,0),(5,0),(13,0),(3,0),(21,0),(11,0),(3,0),(366256341199,0),(7,0),(3,0),(33,0),(5,0),(3,0),(5342263674187,0),(51,0),(3,0),(5,0),(3088408075859,0),(3,0),(3791032593703,0),(18138808617821,0),(3,0),(7,0),(17,0),(3,0),(147,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(231,0),(3,0),(11863264727593,0),(5847011754311,0),(3,0),(9208903355899,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry788 : safe 209579132301 208401776640 1 329 14 :=
  scan_sound 209579132301 208401776640 1 329 [(7,0),(20725797264653,0),(3,0),(5,0),(18269063788319,0),(3,0),(11,0),(7,0),(3,0),(16350029521309,0),(21,0),(3,0),(3316519710511,0),(5,0)] (by decide)
private lemma entry789 : barrier 209579132301 208401776640 1 := block (n:=158) (join (join entry785 entry786) (join entry787 entry788)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry790 : safe 209579132301 208401776640 2 41 48 :=
  scan_sound 209579132301 208401776640 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry791 : safe 209579132301 208401776640 2 137 48 :=
  scan_sound 209579132301 208401776640 2 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(21,0),(1347033796366343,0),(3,0),(5,0),(11,0),(3,0),(651,0),(21,0),(3,0),(2389852531434407,0),(544007615443583,0),(3,0),(7,0),(5,0),(3,0),(11,0),(3441,0),(3,0),(5,0),(7,0),(3,0),(13,0),(2476709812301327,0),(3,0),(2696658992998487,0),(2599269708019943,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry792 : safe 209579132301 208401776640 2 233 48 :=
  scan_sound 209579132301 208401776640 2 233 [(21,0),(5,0),(3,0),(370375566065903,0),(1564474644134063,0),(3,0),(5,0),(13,0),(3,0),(616261866627623,0),(11,0),(3,0),(3992028547969487,0),(7,0),(3,0),(147,0),(5,0),(3,0),(111,0),(4213566945768623,0),(3,0),(5,0),(21,0),(3,0),(3109598155335743,0),(3387037751960807,0),(3,0),(7,0),(17,0),(3,0),(3652534731053927,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(5730290801450807,0),(3,0),(5367401779230623,0),(779150361679487,0),(3,0),(21,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry793 : safe 209579132301 208401776640 2 329 14 :=
  scan_sound 209579132301 208401776640 2 329 [(7,0),(21,0),(3,0),(5,0),(6410615510226287,0),(3,0),(11,0),(7,0),(3,0),(21,0),(2986532663782103,0),(3,0),(4205649936444047,0),(5,0)] (by decide)
private lemma entry794 : barrier 209579132301 208401776640 2 := block (n:=158) (join (join entry790 entry791) (join entry792 entry793)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry795 : safe 209579132301 208401776640 3 41 48 :=
  scan_sound 209579132301 208401776640 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry796 : safe 209579132301 208401776640 3 137 48 :=
  scan_sound 209579132301 208401776640 3 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(111,0),(21,0),(3,0),(5,0),(11,0),(3,0),(1887,0),(232196211811556879,0),(3,0),(33,0),(96207344996137097,0),(3,0),(7,0),(5,0),(3,0),(11,0),(334750003568678093,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(122695532489791741,0),(69,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry797 : safe 209579132301 208401776640 3 233 15 :=
  scan_sound 209579132301 208401776640 3 233 [(509573616713814919,0),(5,0),(3,0),(426279150336884737,0),(33,0),(3,0),(5,0),(13,0),(3,0),(6069,0),(11,0),(3,0),(211052795453285071,0),(7,0),(3,0)] (by decide)
private lemma entry798 : barrier 209579132301 208401776640 3 := block (n:=111) (join entry795 (join entry796 entry797)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry799 : safe 209579132301 208401776640 4 41 23 :=
  scan_sound 209579132301 208401776640 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0)] (by decide)
private lemma entry800 : barrier 209579132301 208401776640 4 := block (n:=23) entry799 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry801 : safe 209579132301 208401776640 5 41 1 :=
  scan_sound 209579132301 208401776640 5 41 [(0,0)] (by decide)
private lemma entry802 : barrier 209579132301 208401776640 5 := block (n:=1) entry801 (by decide)
private lemma entry803 : barrier 209579132301 208401776640 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry804 : barrier 209579132301 208401776640 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry805 : certified 209579132301 208401776640 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry789
  · exact entry794
  · exact entry798
  · exact entry800
  · exact entry802
  · exact entry803
  · exact entry804

private lemma entry806 : certified 5664300873 5484257280 [37] := branch (tc entry805 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 75774469706087 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry807 : certified 175593327063 170183358720 [37] := branch (tc (fun _=>quick 943331904593 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 2552179151016377 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry808 : certified 5443393138953 5275855503360 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))))

private lemma entry809 : certified 168745187307543 163551691987200 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry810 : certified 5231100806533833 5070102622986240 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry811 : certified 182719383 171383040 [31, 37] := branch (tc entry806 (tc entry807 (tc entry808 (tc entry809 (tc entry810 (ce (by decide)))))))

private lemma entry812 : certified 130278920079 126366428160 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry813 : certified 4038646522449 3921308223840 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry814 : certified 125198042195919 121564503889920 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 5439 0 (by decide)) (ce (by decide))))

private lemma entry815 : certified 3881139308073489 3768503569538400 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry816 : certified 4202545809 3948950880 [31, 37] := branch (tc entry812 (tc entry813 (tc entry814 (tc entry815 (ce (by decide))))))

private lemma entry817 : certified 2996415161817 2906656358400 [37] := branch (tc (fun _=>quick 14621872624607 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 11552791331136503 0 (by decide)) (ce (by decide)))))

private lemma entry818 : certified 92888870016327 90197180121600 [37] := branch (tc (fun _=>quick 426695323026497 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry819 : certified 2879554970506137 2796203416780800 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry820 : certified 96658553607 90833011200 [31, 37] := branch (tc entry817 (tc entry818 (tc entry819 (ce (by decide)))))

private lemma entry821 : certified 68917548721791 66853324753920 [37] := branch (tc (fun _=>quick 73922055706489 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry822 : certified 2136444010375521 2074542233770080 [37] := branch (tc (fun _=>quick 8144382713191399 0 (by decide)) (ce (by decide)))

private lemma entry823 : certified 2223146732961 2089166398560 [31, 37] := branch (tc entry821 (tc entry822 (ce (by decide))))

private lemma entry824 : certified 1585103620601193 1537626697850880 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry825 : certified 51132374858103 48050834307840 [31, 37] := branch (tc entry824 (ce (by decide)))

private lemma entry826 : certified 7944321 7140960 [23, 31, 37] := branch (tc entry811 (tc entry816 (tc entry820 (tc entry823 (tc entry825 (ce (by decide)))))))

private lemma entry827 : certified 96293114841 93233424384 [37] := branch (tc (fun _=>quick 804414071263 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 853281922593271 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry828 : certified 2985086560071 2893149700416 [37] := branch (tc (fun _=>quick 18205777370305 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 17491827320856361 0 (by decide)) (ce (by decide)))))

private lemma entry829 : certified 92537683362201 89690554257408 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry830 : certified 2868668184228231 2780410095524160 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry831 : certified 3106229511 2913544512 [31, 37] := branch (tc entry827 (tc entry828 (tc entry829 (tc entry830 (ce (by decide))))))

private lemma entry832 : certified 2214741641343 2148253486848 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry833 : certified 68656990881633 66662991013752 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry834 : certified 2128366717330623 2066619854347776 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry835 : certified 71443278753 67132921464 [31, 37] := branch (tc entry832 (tc entry833 (tc entry834 (ce (by decide)))))

private lemma entry836 : certified 50939057750889 49413714923520 [37] := branch (tc (fun _=>quick 114634688955631 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry837 : certified 1579110790277559 1533369341220480 [37] := branch (tc (fun _=>quick 8982183178052401 0 (by decide)) (ce (by decide)))

private lemma entry838 : certified 1643195411319 1544178591360 [31, 37] := branch (tc entry836 (tc entry837 (ce (by decide))))

private lemma entry839 : certified 1171598328270447 1136519327966976 [37] := branch (tc (fun _=>quick 2274939088593641 0 (by decide)) (ce (by decide)))

private lemma entry840 : certified 37793494460337 35516228998968 [31, 37] := branch (tc entry839 (ce (by decide)))

private lemma entry841 : certified 135053457 121397688 [23, 31, 37] := branch (tc entry831 (tc entry835 (tc entry838 (tc entry840 (ce (by decide))))))

private lemma entry842 : certified 1636982952297 1584969265152 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry843 : certified 50746471521207 49183577509248 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry844 : certified 1573140617157417 1524740433076224 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry845 : certified 52805901687 49530289536 [31, 37] := branch (tc entry842 (tc entry843 (tc entry844 (ce (by decide)))))

private lemma entry846 : certified 37650607902831 36520333484544 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry847 : certified 1167168844987761 1133271598442256 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry848 : certified 1214535738801 1141260421392 [31, 37] := branch (tc entry846 (tc entry847 (ce (by decide))))

private lemma entry849 : certified 865963981765113 840033710530560 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry850 : certified 27934321992423 26251053454080 [31, 37] := branch (tc entry849 (ce (by decide)))

private lemma entry851 : certified 2295908769 2063762064 [23, 31, 37] := branch (tc entry845 (tc entry848 (tc entry850 (ce (by decide)))))

private lemma entry852 : certified 27828710189049 26944478558208 [37] := branch (tc (fun _=>quick 74489737982719 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry853 : certified 862690015860519 836120850259392 [37] := branch (tc (fun _=>quick 7223993952434209 0 (by decide)) (ce (by decide)))

private lemma entry854 : certified 897700328679 842014954944 [31, 37] := branch (tc entry852 (tc entry853 (ce (by decide))))

private lemma entry855 : certified 640060334348127 620845693445376 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry856 : certified 20647107559617 19401427920168 [31, 37] := branch (tc entry855 (ce (by decide)))

private lemma entry857 : certified 14721387690006921 14280573635850240 [37] := branch (tc (fun _=>quick 3409237056001039 0 (by decide)) (ce (by decide)))

private lemma entry858 : certified 474883473871191 446267926120320 [31, 37] := branch (tc entry857 (ce (by decide)))

private lemma entry859 : certified 39030449073 35083956456 [23, 31, 37] := branch (tc entry854 (tc entry856 (tc entry858 (ce (by decide)))))

private lemma entry860 : certified 473088073213833 458056136540160 [37] := branch (tc (fun _=>quick 1338182145110543 0 (by decide)) (ce (by decide)))

private lemma entry861 : certified 14665730269628823 14214054487011840 [37] := branch (tc (fun _=>quick 150984053992682513 0 (by decide)) (ce (by decide)))

private lemma entry862 : certified 15260905587543 14314254266880 [31, 37] := branch (tc entry860 (tc entry861 (ce (by decide))))

private lemma entry863 : certified 10881025683918159 10554376812779520 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry864 : certified 351000828513489 329824275399360 [31, 37] := branch (tc entry863 (ce (by decide)))

private lemma entry865 : certified 663517634241 596427261120 [23, 31, 37] := branch (tc entry862 (tc entry864 (ce (by decide))))

private lemma entry866 : certified 8042497244635161 7786954322233344 [37] := branch (tc (fun _=>quick 53085094986866719 0 (by decide)) (ce (by decide)))

private lemma entry867 : certified 259435394988231 243342322569792 [31, 37] := branch (tc entry866 (ce (by decide)))

private lemma entry868 : certified 11279799782097 10139263440408 [23, 31, 37] := branch (tc entry867 (ce (by decide)))

private lemma entry869 : certified 1617 1368 [17, 23, 31, 37] := branch (tc entry733 (tc entry784 (tc entry826 (tc entry841 (tc entry851 (tc entry859 (tc entry865 (tc entry868 (ce (by decide))))))))))

private lemma entry870 : certified 215596227 209599488 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 4557 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))))))

private lemma entry871 : certified 6683483037 6504134112 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))))

private lemma entry872 : certified 207187974147 201634707456 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry873 : certified 6422827198557 6250682481120 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry874 : certified 199107643155267 193771163464704 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry875 : certified 6172336937813277 6006906073955808 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry876 : certified 6954717 6549984 [31, 37] := branch (tc entry870 (tc entry871 (tc entry872 (tc entry873 (tc entry874 (tc entry875 (ce (by decide))))))))

private lemma entry877 : certified 4958713221 4829521536 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))))

private lemma entry878 : certified 153720109851 149866090164 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry879 : certified 4765323405381 4645999717632 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry880 : certified 147725025566811 144026142169140 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry881 : certified 4579475792571141 4464810558165888 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry882 : certified 159958491 150922548 [31, 37] := branch (tc entry877 (tc entry878 (tc entry879 (tc entry880 (tc entry881 (ce (by decide)))))))

private lemma entry883 : certified 114050404083 111087728640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry884 : certified 3535562526573 3447191079360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry885 : certified 109602438323763 106866394951680 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry886 : certified 3397675588036653 3312861714993600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry887 : certified 3679045293 3471491520 [31, 37] := branch (tc entry883 (tc entry884 (tc entry885 (tc entry886 (ce (by decide))))))

private lemma entry888 : certified 2623159293909 2555026492032 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry889 : certified 81317938111179 79285665830868 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry890 : certified 2520856081446549 2457935485334784 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry891 : certified 84618041739 79844577876 [31, 37] := branch (tc entry888 (tc entry889 (tc entry890 (ce (by decide)))))

private lemma entry892 : certified 60332663759907 58765618050048 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry893 : certified 1870312576557117 1823570585115552 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry894 : certified 1946214959997 1836425564064 [31, 37] := branch (tc entry892 (tc entry893 (ce (by decide))))

private lemma entry895 : certified 1387651266477861 1351609223884416 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry896 : certified 44762944079931 42237788246388 [31, 37] := branch (tc entry895 (ce (by decide)))

private lemma entry897 : certified 302379 272916 [23, 31, 37] := branch (tc entry876 (tc entry882 (tc entry887 (tc entry891 (tc entry894 (tc entry896 (ce (by decide))))))))

private lemma entry898 : certified 3665135859 3574835712 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))))

private lemma entry899 : certified 113619211629 110931620688 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry900 : certified 3522195560499 3438991954944 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry901 : certified 109188062375469 106608862316880 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry902 : certified 3384829933639539 3304874843536896 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry903 : certified 118230189 111713616 [31, 37] := branch (tc entry898 (tc entry899 (tc entry900 (tc entry901 (tc entry902 (ce (by decide)))))))

private lemma entry904 : certified 84298124757 82370172864 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry905 : certified 2613241867467 2556049426686 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry906 : certified 81010497891477 79240106295168 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry907 : certified 2511325434635787 2456445869218110 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry908 : certified 2719294347 2574067902 [31, 37] := branch (tc entry904 (tc entry905 (tc entry906 (tc entry907 (ce (by decide))))))

private lemma entry909 : certified 1938856869411 1894662927360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry910 : certified 60104562951741 58793758964640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry911 : certified 1863241451503971 1822665736120320 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry912 : certified 62543769981 59208216480 [31, 37] := branch (tc entry909 (tc entry910 (tc entry911 (ce (by decide)))))

private lemma entry913 : certified 44593707996453 43577396280768 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry914 : certified 1382404947890043 1352261078337582 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry915 : certified 1438506709563 1361793633774 [31, 37] := branch (tc entry913 (tc entry914 (ce (by decide))))

private lemma entry916 : certified 1025655283918419 1002280263409152 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry917 : certified 33085654319949 31321258231536 [31, 37] := branch (tc entry916 (ce (by decide)))

private lemma entry918 : certified 5140443 4654734 [23, 31, 37] := branch (tc entry903 (tc entry908 (tc entry912 (tc entry915 (tc entry917 (ce (by decide)))))))

private lemma entry919 : certified 62307309603 60783851520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry920 : certified 1931526597693 1886198892480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry921 : certified 59877324528483 58474065162240 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry922 : certified 1856197060382973 1812697919524800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry923 : certified 2009913213 1899495360 [31, 37] := branch (tc entry919 (tc entry920 (tc entry921 (tc entry922 (ce (by decide))))))

private lemma entry924 : certified 1433068120869 1400561245440 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry925 : certified 44425111746939 43461166147560 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry926 : certified 1377178464155109 1347339918113280 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry927 : certified 46228003899 43767538920 [31, 37] := branch (tc entry924 (tc entry925 (tc entry926 (ce (by decide)))))

private lemma entry928 : certified 32960566779987 32215441305600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry929 : certified 1021777570179597 999685413014400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry930 : certified 1063244089677 1006732540800 [31, 37] := branch (tc entry928 (tc entry929 (ce (by decide))))

private lemma entry931 : certified 758093035939701 740957682689280 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry932 : certified 24454614062571 23154927584040 [31, 37] := branch (tc entry931 (ce (by decide)))

private lemma entry933 : certified 87387531 79145640 [23, 31, 37] := branch (tc entry923 (tc entry927 (tc entry930 (tc entry932 (ce (by decide))))))

private lemma entry934 : certified 1059224263251 1033337120256 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry935 : certified 32835952160781 32065742512944 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry936 : certified 1017914516984211 994070309686272 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry937 : certified 34168524621 32291785008 [31, 37] := branch (tc entry934 (tc entry935 (tc entry936 (ce (by decide)))))

private lemma entry938 : certified 24362158054773 23809809479232 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry939 : certified 755226899697963 738848150402418 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry940 : certified 785876066283 744056546226 [31, 37] := branch (tc entry938 (tc entry939 (ce (by decide))))

private lemma entry941 : certified 560329635259779 547668673735680 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry942 : certified 18075149524509 17114646054240 [31, 37] := branch (tc entry941 (ce (by decide)))

private lemma entry943 : certified 12887581610974917 12596422551633984 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry944 : certified 415728439063707 393638204738562 [31, 37] := branch (tc entry943 (ce (by decide)))

private lemma entry945 : certified 1485588027 1345491042 [23, 31, 37] := branch (tc entry937 (tc entry940 (tc entry942 (tc entry944 (ce (by decide))))))

private lemma entry946 : certified 18006812475267 17566742688768 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry947 : certified 558211186733277 545117984060832 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry948 : certified 580864918557 548960709024 [31, 37] := branch (tc entry946 (tc entry947 (ce (by decide))))

private lemma entry949 : certified 414156686931141 404767029453696 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry950 : certified 12838857294865371 12560426882735004 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry951 : certified 13359893126811 12648969670428 [31, 37] := branch (tc entry949 (tc entry950 (ce (by decide))))

private lemma entry952 : certified 9525603799416243 9310373625047040 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry953 : certified 307277541916653 290949175782720 [31, 37] := branch (tc entry952 (ce (by decide)))

private lemma entry954 : certified 25254996459 22873362876 [23, 31, 37] := branch (tc entry948 (tc entry951 (tc entry953 (ce (by decide)))))

private lemma entry955 : certified 306115812079539 298634637353472 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry956 : certified 9489590174465709 9267006090374928 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry957 : certified 9874703615469 9332332417296 [31, 37] := branch (tc entry955 (tc entry956 (ce (by decide))))

private lemma entry958 : certified 7040663677829397 6881039769019584 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry959 : certified 227118183155787 215032492781862 [31, 37] := branch (tc entry958 (ce (by decide)))

private lemma entry960 : certified 429334939803 388847184054 [23, 31, 37] := branch (tc entry957 (tc entry959 (ce (by decide))))

private lemma entry961 : certified 5203968805352163 5076788846653440 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry962 : certified 167869961462973 158649651457920 [31, 37] := branch (tc entry961 (ce (by decide)))

private lemma entry963 : certified 7298693976651 6610402144080 [23, 31, 37] := branch (tc entry962 (ce (by decide)))

private lemma entry964 : certified 17787 15162 [17, 23, 31, 37] := branch (tc entry897 (tc entry918 (tc entry933 (tc entry945 (tc entry954 (tc entry960 (tc entry963 (ce (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry965 : safe 87747664389 87672471552 1 41 48 :=
  scan_sound 87747664389 87672471552 1 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry966 : safe 87747664389 87672471552 1 137 48 :=
  scan_sound 87747664389 87672471552 1 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry967 : safe 87747664389 87672471552 1 233 48 :=
  scan_sound 87747664389 87672471552 1 233 [(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry968 : safe 87747664389 87672471552 1 329 48 :=
  scan_sound 87747664389 87672471552 1 329 [(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry969 : safe 87747664389 87672471552 1 425 48 :=
  scan_sound 87747664389 87672471552 1 425 [(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry970 : safe 87747664389 87672471552 1 521 48 :=
  scan_sound 87747664389 87672471552 1 521 [(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry971 : safe 87747664389 87672471552 1 617 48 :=
  scan_sound 87747664389 87672471552 1 617 [(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry972 : safe 87747664389 87672471552 1 713 48 :=
  scan_sound 87747664389 87672471552 1 713 [(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry973 : safe 87747664389 87672471552 1 809 48 :=
  scan_sound 87747664389 87672471552 1 809 [(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry974 : safe 87747664389 87672471552 1 905 48 :=
  scan_sound 87747664389 87672471552 1 905 [(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry975 : safe 87747664389 87672471552 1 1001 48 :=
  scan_sound 87747664389 87672471552 1 1001 [(7,0),(17,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry976 : safe 87747664389 87672471552 1 1097 48 :=
  scan_sound 87747664389 87672471552 1 1097 [(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(18604755002717,0),(3,0),(5,0),(11,0),(3,0),(371498358739,0),(7,0),(3,0),(33,0),(29,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry977 : safe 87747664389 87672471552 1 1193 48 :=
  scan_sound 87747664389 87672471552 1 1193 [(17549655285391,0),(5,0),(3,0),(11,0),(4123621221527,0),(3,0),(5,0),(17,0),(3,0),(7,0),(11215785991667,0),(3,0),(21,0),(23,0),(3,0),(51,0),(5,0),(3,0),(9805784465923,0),(231,0),(3,0),(5,0),(14973893674571,0),(3,0),(17,0),(11,0),(3,0),(29,0),(14100010225223,0),(3,0),(7,0),(5,0),(3,0),(21,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(19571097842227,0),(17952290247833,0),(3,0),(34808246892493,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry978 : safe 87747664389 87672471552 1 1289 48 :=
  scan_sound 87747664389 87672471552 1 1289 [(34898153295343,0),(51,0),(3,0),(5,0),(33,0),(3,0),(651,0),(10543414438193,0),(3,0),(18591145638565,0),(7,0),(3,0),(13,0),(5,0),(3,0),(33,0),(16081757414159,0),(3,0),(5,0),(37384477995593,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(30695176012855,0),(29,0),(3,0),(21491126811505,0),(37,0),(3,0),(25587099231379,0),(5,0),(3,0),(7,0),(3655641722843,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry979 : safe 87747664389 87672471552 1 1385 48 :=
  scan_sound 87747664389 87672471552 1 1385 [(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0),(21,0),(3,0),(23,0),(5,0),(3,0),(40293141836263,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(18700932641705,0),(3,0),(357,0),(33,0),(3,0),(39064865086975,0),(5,0),(3,0),(36001661802553,0),(11,0),(3,0),(5,0),(26470278356801,0),(3,0),(363,0),(7050220462307,0),(3,0),(31,0),(32631804223613,0),(3,0),(7,0),(5,0),(3,0),(13,0),(69,0),(3,0),(5,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry980 : safe 87747664389 87672471552 1 1481 48 :=
  scan_sound 87747664389 87672471552 1 1481 [(875558655151,0),(21,0),(3,0),(93,0),(29601871216823,0),(3,0),(12273106773835,0),(5,0),(3,0),(7386262575973,0),(19,0),(3,0),(5,0),(11,0),(3,0),(21,0),(17,0),(3,0),(37,0),(7,0),(3,0),(16893230476477,0),(5,0),(3,0),(11,0),(31167361439621,0),(3,0),(5,0),(29,0),(3,0),(23,0),(19634484048545,0),(3,0),(7,0),(93,0),(3,0),(777,0),(5,0),(3,0),(21423142531633,0),(7,0),(3,0),(5,0),(147,0),(3,0),(7232800456429,0),(11,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry981 : safe 87747664389 87672471552 1 1577 48 :=
  scan_sound 87747664389 87672471552 1 1577 [(19,0),(5138656371893,0),(3,0),(33,0),(5,0),(3,0),(7,0),(37,0),(3,0),(5,0),(51,0),(3,0),(25657658332327,0),(7,0),(3,0),(17141921447137,0),(483,0),(3,0),(39046824127363,0),(5,0),(3,0),(7776710814493,0),(36303667025867,0),(3,0),(5,0),(1221,0),(3,0),(7,0),(23,0),(3,0),(21,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(8954848030175,0),(3,0),(11,0),(4510341970457,0),(3,0),(904614891853,0),(31374993995003,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry982 : safe 87747664389 87672471552 1 1673 48 :=
  scan_sound 87747664389 87672471552 1 1673 [(7,0),(5,0),(3,0),(23,0),(41,0),(3,0),(5,0),(7,0),(3,0),(19,0),(2541,0),(3,0),(12476888087047,0),(51,0),(3,0),(13,0),(5,0),(3,0),(49437644984803,0),(29,0),(3,0),(5,0),(17,0),(3,0),(21,0),(5262127646789,0),(3,0),(11,0),(7,0),(3,0),(51,0),(5,0),(3,0),(37,0),(37069473784835,0),(3,0),(5,0),(69,0),(3,0),(17,0),(48664288387391,0),(3,0),(7,0),(33,0),(3,0),(41,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry983 : safe 87747664389 87672471552 1 1769 48 :=
  scan_sound 87747664389 87672471552 1 1769 [(29,0),(7,0),(3,0),(5,0),(21,0),(3,0),(13,0),(25677870571025,0),(3,0),(41069391796357,0),(37678006817843,0),(3,0),(11,0),(5,0),(3,0),(7,0),(51,0),(3,0),(5,0),(13,0),(3,0),(46821277802461,0),(7,0),(3,0),(23,0),(17,0),(3,0),(17306935549369,0),(5,0),(3,0),(31,0),(37666585369793,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(231,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(147,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry984 : safe 87747664389 87672471552 1 1865 48 :=
  scan_sound 87747664389 87672471552 1 1865 [(5,0),(49447851664853,0),(3,0),(19288332781417,0),(6708713551415,0),(3,0),(14468821170379,0),(20704279645553,0),(3,0),(7,0),(5,0),(3,0),(21,0),(31,0),(3,0),(5,0),(7,0),(3,0),(55209965790883,0),(11,0),(3,0),(46789437347389,0),(23,0),(3,0),(33,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(483,0),(5160186497219,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(3616131943123,0),(6791941392953,0),(3,0),(5,0),(19,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry985 : safe 87747664389 87672471552 1 1961 48 :=
  scan_sound 87747664389 87672471552 1 1961 [(37,0),(13,0),(3,0),(7,0),(11,0),(3,0),(21,0),(5,0),(3,0),(33,0),(7,0),(3,0),(5,0),(21,0),(3,0),(11,0),(57437843416751,0),(3,0),(111,0),(41158912746473,0),(3,0),(12591058252957,0),(5,0),(3,0),(7,0),(31265821433189,0),(3,0),(5,0),(5541098805575,0),(3,0),(43,0),(7,0),(3,0),(32616594628213,0),(21,0),(3,0),(19,0),(5,0),(3,0),(51,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(28568711968379,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry986 : safe 87747664389 87672471552 1 2057 48 :=
  scan_sound 87747664389 87672471552 1 2057 [(11,0),(29,0),(3,0),(43799530734121,0),(5,0),(3,0),(69,0),(19,0),(3,0),(5,0),(31,0),(3,0),(41659392868231,0),(14663272177901,0),(3,0),(1865373713857,0),(33,0),(3,0),(7,0),(5,0),(3,0),(21,0),(11,0),(3,0),(5,0),(7,0),(3,0),(33,0),(21,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(36485926580023,0),(41603198962973,0),(3,0),(5,0),(5349961391807,0),(3,0),(357,0),(36361627876601,0),(3,0),(19,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry987 : safe 87747664389 87672471552 1 2153 48 :=
  scan_sound 87747664389 87672471552 1 2153 [(16620644290639,0),(5,0),(3,0),(17,0),(69,0),(3,0),(5,0),(11,0),(3,0),(13,0),(41,0),(3,0),(7,0),(53884905321293,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(63459652509221,0),(3,0),(69,0),(47,0),(3,0),(9694852109083,0),(5,0),(3,0),(7,0),(33,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(63162129211891,0),(21,0),(3,0),(561,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry988 : safe 87747664389 87672471552 1 2249 43 :=
  scan_sound 87747664389 87672471552 1 2249 [(13,0),(29349374547797,0),(3,0),(5,0),(37,0),(3,0),(7,0),(31,0),(3,0),(21,0),(13628515139603,0),(3,0),(35184405492295,0),(5,0),(3,0),(43,0),(21,0),(3,0),(5,0),(33,0),(3,0),(29,0),(3441,0),(3,0),(28969790059615,0),(11,0),(3,0),(7,0),(5,0),(3,0),(231,0),(51,0),(3,0),(5,0),(7,0),(3,0),(11,0),(23,0),(3,0),(13,0),(17,0),(3,0),(67752681079891,0)] (by decide)
private lemma entry989 : barrier 87747664389 87672471552 1 := block (n:=1147) (join (join (join (join entry965 (join entry966 entry967)) (join entry968 (join entry969 entry970))) (join (join entry971 (join entry972 entry973)) (join entry974 (join entry975 entry976)))) (join (join (join entry977 (join entry978 entry979)) (join entry980 (join entry981 entry982))) (join (join entry983 (join entry984 entry985)) (join entry986 (join entry987 entry988))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry990 : safe 87747664389 87672471552 2 41 48 :=
  scan_sound 87747664389 87672471552 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry991 : safe 87747664389 87672471552 2 137 48 :=
  scan_sound 87747664389 87672471552 2 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry992 : safe 87747664389 87672471552 2 233 48 :=
  scan_sound 87747664389 87672471552 2 233 [(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry993 : safe 87747664389 87672471552 2 329 48 :=
  scan_sound 87747664389 87672471552 2 329 [(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry994 : safe 87747664389 87672471552 2 425 48 :=
  scan_sound 87747664389 87672471552 2 425 [(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry995 : safe 87747664389 87672471552 2 521 48 :=
  scan_sound 87747664389 87672471552 2 521 [(0,0),(0,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry996 : safe 87747664389 87672471552 2 617 48 :=
  scan_sound 87747664389 87672471552 2 617 [(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry997 : safe 87747664389 87672471552 2 713 48 :=
  scan_sound 87747664389 87672471552 2 713 [(23,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry998 : safe 87747664389 87672471552 2 809 48 :=
  scan_sound 87747664389 87672471552 2 809 [(0,0),(0,0),(3,0),(5,0),(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry999 : safe 87747664389 87672471552 2 905 48 :=
  scan_sound 87747664389 87672471552 2 905 [(5,0),(0,0),(3,0),(0,0),(11,0),(3,0),(7,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1000 : safe 87747664389 87672471552 2 1001 48 :=
  scan_sound 87747664389 87672471552 2 1001 [(7,0),(17,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0),(0,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1001 : safe 87747664389 87672471552 2 1097 48 :=
  scan_sound 87747664389 87672471552 2 1097 [(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(19,0),(0,0),(3,0),(7,0),(0,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(0,0),(0,0),(3,0),(13,0),(19,0),(3,0),(0,0),(5,0),(3,0),(7,0),(21,0),(3,0),(5,0),(11,0),(3,0),(28611719976192815,0),(7,0),(3,0),(21,0),(29,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1002 : safe 87747664389 87672471552 2 1193 48 :=
  scan_sound 87747664389 87672471552 2 1193 [(21835966271738999,0),(5,0),(3,0),(11,0),(21,0),(3,0),(5,0),(17,0),(3,0),(7,0),(21,0),(3,0),(40660212039575015,0),(23,0),(3,0),(31184700425486999,0),(5,0),(3,0),(21,0),(111,0),(3,0),(5,0),(40884151593545375,0),(3,0),(17,0),(11,0),(3,0),(29,0),(4338741343440935,0),(3,0),(7,0),(5,0),(3,0),(30543013841873183,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(28836752846983919,0),(46580923132685927,0),(3,0),(21,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1003 : safe 87747664389 87672471552 2 1289 48 :=
  scan_sound 87747664389 87672471552 2 1289 [(17417520827216183,0),(17185539318814175,0),(3,0),(5,0),(21,0),(3,0),(11859265534405919,0),(523699157008631,0),(3,0),(93,0),(7,0),(3,0),(13,0),(5,0),(3,0),(4570646938776023,0),(111,0),(3,0),(5,0),(651,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(42644673338863367,0),(29,0),(3,0),(21,0),(37,0),(3,0),(28605995307352751,0),(5,0),(3,0),(7,0),(21,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1004 : safe 87747664389 87672471552 2 1385 48 :=
  scan_sound 87747664389 87672471552 2 1385 [(5,0),(19,0),(3,0),(13,0),(7,0),(3,0),(11,0),(17751546329783351,0),(3,0),(23,0),(5,0),(3,0),(21,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(21,0),(3,0),(47065442190092879,0),(27694798577322527,0),(3,0),(20123378836918103,0),(5,0),(3,0),(147,0),(11,0),(3,0),(5,0),(21309578148569303,0),(3,0),(4557,0),(777,0),(3,0),(31,0),(54786986919135503,0),(3,0),(7,0),(5,0),(3,0),(13,0),(20740693126879463,0),(3,0),(5,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1005 : safe 87747664389 87672471552 2 1481 48 :=
  scan_sound 87747664389 87672471552 2 1481 [(21,0),(4420281666808415,0),(3,0),(60563079538504391,0),(55537385056884743,0),(3,0),(651,0),(5,0),(3,0),(27556443802322879,0),(19,0),(3,0),(5,0),(11,0),(3,0),(21086264136452183,0),(17,0),(3,0),(37,0),(7,0),(3,0),(21,0),(5,0),(3,0),(11,0),(23012778720551039,0),(3,0),(5,0),(29,0),(3,0),(23,0),(111,0),(3,0),(7,0),(147,0),(3,0),(40384248450907271,0),(5,0),(3,0),(61687245405585143,0),(7,0),(3,0),(5,0),(55754182525544999,0),(3,0),(61240510357753775,0),(11,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1006 : safe 87747664389 87672471552 2 1577 48 :=
  scan_sound 87747664389 87672471552 2 1577 [(19,0),(21,0),(3,0),(33820665370034183,0),(5,0),(3,0),(7,0),(37,0),(3,0),(5,0),(62888050724683631,0),(3,0),(111,0),(7,0),(3,0),(21,0),(50971533935158199,0),(3,0),(28126692573331727,0),(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(51542380151364287,0),(3,0),(7,0),(23,0),(3,0),(93,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(7424520385863959,0),(3,0),(11,0),(21,0),(3,0),(58492272390750191,0),(28621545442846079,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1007 : safe 87747664389 87672471552 2 1673 48 :=
  scan_sound 87747664389 87672471552 2 1673 [(7,0),(5,0),(3,0),(23,0),(41,0),(3,0),(5,0),(7,0),(3,0),(19,0),(42271722163855151,0),(3,0),(19451753459156903,0),(93,0),(3,0),(13,0),(5,0),(3,0),(84564434942729423,0),(29,0),(3,0),(5,0),(17,0),(3,0),(26000173694085527,0),(49353244560653567,0),(3,0),(11,0),(7,0),(3,0),(147,0),(5,0),(3,0),(37,0),(93,0),(3,0),(5,0),(21,0),(3,0),(17,0),(54837129946352087,0),(3,0),(7,0),(21,0),(3,0),(41,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1008 : safe 87747664389 87672471552 2 1769 48 :=
  scan_sound 87747664389 87672471552 2 1769 [(29,0),(7,0),(3,0),(5,0),(68918340692207687,0),(3,0),(13,0),(59830663201757495,0),(3,0),(21,0),(21,0),(3,0),(11,0),(5,0),(3,0),(7,0),(21,0),(3,0),(5,0),(13,0),(3,0),(19888262265678671,0),(7,0),(3,0),(23,0),(17,0),(3,0),(3441,0),(5,0),(3,0),(31,0),(147,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(12470983575750839,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(73759362880514303,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1009 : safe 87747664389 87672471552 2 1865 48 :=
  scan_sound 87747664389 87672471552 2 1865 [(5,0),(84368337562743647,0),(3,0),(21,0),(21,0),(3,0),(74795785039626143,0),(92476453205228663,0),(3,0),(7,0),(5,0),(3,0),(79214884885900583,0),(31,0),(3,0),(5,0),(7,0),(3,0),(21,0),(11,0),(3,0),(52755369274826639,0),(23,0),(3,0),(777,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(91357561290794207,0),(60607256139699599,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(83932078747461935,0),(91090760768421671,0),(3,0),(5,0),(19,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1010 : safe 87747664389 87672471552 2 1961 48 :=
  scan_sound 87747664389 87672471552 2 1961 [(37,0),(13,0),(3,0),(7,0),(11,0),(3,0),(88112638006040927,0),(5,0),(3,0),(16941069497869055,0),(7,0),(3,0),(5,0),(111,0),(3,0),(11,0),(41343344144901815,0),(3,0),(21,0),(21,0),(3,0),(78685027986226127,0),(5,0),(3,0),(7,0),(21,0),(3,0),(5,0),(57146699031438887,0),(3,0),(43,0),(7,0),(3,0),(147,0),(37376356739948879,0),(3,0),(19,0),(5,0),(3,0),(147,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(21,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1011 : safe 87747664389 87672471552 2 2057 48 :=
  scan_sound 87747664389 87672471552 2 2057 [(11,0),(29,0),(3,0),(57741492283267655,0),(5,0),(3,0),(21,0),(19,0),(3,0),(5,0),(31,0),(3,0),(21,0),(21,0),(3,0),(69615704652565463,0),(54309403477457783,0),(3,0),(7,0),(5,0),(3,0),(109775176646770703,0),(11,0),(3,0),(5,0),(7,0),(3,0),(21,0),(93,0),(3,0),(29,0),(13,0),(3,0),(11,0),(5,0),(3,0),(15243259241358599,0),(86526556262115023,0),(3,0),(5,0),(147,0),(3,0),(104720216515502255,0),(59843181757110695,0),(3,0),(19,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1012 : safe 87747664389 87672471552 2 2153 48 :=
  scan_sound 87747664389 87672471552 2 2153 [(21,0),(5,0),(3,0),(17,0),(7644634953696071,0),(3,0),(5,0),(11,0),(3,0),(13,0),(41,0),(3,0),(7,0),(21,0),(3,0),(37,0),(5,0),(3,0),(11,0),(7,0),(3,0),(5,0),(13,0),(3,0),(31,0),(20734617662898239,0),(3,0),(21,0),(47,0),(3,0),(136450014529708223,0),(5,0),(3,0),(7,0),(21,0),(3,0),(5,0),(17,0),(3,0),(23,0),(7,0),(3,0),(651,0),(129913212350202599,0),(3,0),(108721155195775343,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1013 : safe 87747664389 87672471552 2 2249 1 :=
  scan_sound 87747664389 87672471552 2 2249 [(13,0)] (by decide)
private lemma entry1014 : barrier 87747664389 87672471552 2 := block (n:=1105) (join (join (join (join entry990 (join entry991 entry992)) (join entry993 (join entry994 entry995))) (join (join entry996 (join entry997 entry998)) (join entry999 (join entry1000 entry1001)))) (join (join (join entry1002 (join entry1003 entry1004)) (join entry1005 (join entry1006 entry1007))) (join (join entry1008 (join entry1009 entry1010)) (join entry1011 (join entry1012 entry1013))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1015 : safe 87747664389 87672471552 3 41 48 :=
  scan_sound 87747664389 87672471552 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1016 : safe 87747664389 87672471552 3 137 48 :=
  scan_sound 87747664389 87672471552 3 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1017 : safe 87747664389 87672471552 3 233 47 :=
  scan_sound 87747664389 87672471552 3 233 [(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0)] (by decide)
private lemma entry1018 : barrier 87747664389 87672471552 3 := block (n:=143) (join entry1015 (join entry1016 entry1017)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1019 : safe 87747664389 87672471552 4 41 31 :=
  scan_sound 87747664389 87672471552 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma entry1020 : barrier 87747664389 87672471552 4 := block (n:=31) entry1019 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1021 : safe 87747664389 87672471552 5 41 4 :=
  scan_sound 87747664389 87672471552 5 41 [(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma entry1022 : barrier 87747664389 87672471552 5 := block (n:=4) entry1021 (by decide)
private lemma entry1023 : barrier 87747664389 87672471552 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry1024 : barrier 87747664389 87672471552 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry1025 : certified 87747664389 87672471552 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry989
  · exact entry1014
  · exact entry1018
  · exact entry1020
  · exact entry1022
  · exact entry1023
  · exact entry1024

private lemma entry1026 : certified 2371558497 2307170304 [37] := branch (tc entry1025 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 2412538651583 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry1027 : certified 73518313407 71594378496 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1028 : certified 2279067715617 2219497832448 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1029 : certified 70651099184127 68804504904960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1030 : certified 2190184074707937 2132939724152832 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1031 : certified 76501887 72099072 [31, 37] := branch (tc entry1026 (tc entry1027 (tc entry1028 (tc entry1029 (tc entry1030 (ce (by decide)))))))

private lemma entry1032 : certified 54545845431 53161049088 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1033 : certified 1690921208361 1649653804512 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1034 : certified 52418557459191 51140929222656 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1035 : certified 1624975281234921 1585370467185120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1036 : certified 1759543401 1661282784 [31, 37] := branch (tc entry1032 (tc entry1033 (tc entry1034 (tc entry1035 (ce (by decide))))))

private lemma entry1037 : certified 1254554444913 1222800261120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1038 : certified 38891187792303 37945020602880 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1039 : certified 1205626821561393 1176333851197440 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1040 : certified 40469498223 38212508160 [31, 37] := branch (tc entry1037 (tc entry1038 (tc entry1039 (ce (by decide)))))

private lemma entry1041 : certified 28854752232999 28124502137856 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1042 : certified 894497319222969 872738456965344 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1043 : certified 930798459129 878890691808 [31, 37] := branch (tc entry1041 (tc entry1042 (ce (by decide))))

private lemma entry1044 : certified 663659301358977 646863645302784 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1045 : certified 21408364559967 20214488915712 [31, 37] := branch (tc entry1044 (ce (by decide)))

private lemma entry1046 : certified 15264163931256471 14877863938096128 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1047 : certified 492392384879241 464933248065504 [31, 37] := branch (tc entry1046 (ce (by decide)))

private lemma entry1048 : certified 3326169 3004128 [23, 31, 37] := branch (tc entry1031 (tc entry1036 (tc entry1040 (tc entry1043 (tc entry1045 (tc entry1047 (ce (by decide))))))))

private lemma entry1049 : certified 40316494449 39350071296 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1050 : certified 1249811327919 1221081899904 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1051 : certified 38744151165489 37854768586752 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1052 : certified 1201068686130159 1173499055879040 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1053 : certified 1300532079 1229689728 [31, 37] := branch (tc entry1049 (tc entry1050 (tc entry1051 (tc entry1052 (ce (by decide))))))

private lemma entry1054 : certified 927279372327 906691226112 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1055 : certified 28745660542137 28135762110288 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1056 : certified 891115476806247 872236959519744 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1057 : certified 29912237817 28334100816 [31, 37] := branch (tc entry1054 (tc entry1055 (tc entry1056 (ce (by decide)))))

private lemma entry1058 : certified 21327425563521 20855537786880 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1059 : certified 661150192469151 647173406949120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1060 : certified 687981469791 651735555840 [31, 37] := branch (tc entry1058 (tc entry1059 (ce (by decide))))

private lemma entry1061 : certified 490530787960983 479679008684544 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1062 : certified 15206454426790473 14885039238242256 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1063 : certified 15823573805193 14989969021392 [31, 37] := branch (tc entry1061 (tc entry1062 (ce (by decide))))

private lemma entry1064 : certified 11282208123102609 11032618839330816 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1065 : certified 363942197519439 344769338729088 [31, 37] := branch (tc entry1064 (ce (by decide)))

private lemma entry1066 : certified 56544873 51237072 [23, 31, 37] := branch (tc entry1053 (tc entry1057 (tc entry1060 (tc entry1063 (tc entry1065 (ce (by decide)))))))

private lemma entry1067 : certified 685380405633 669079388160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1068 : certified 21246792574623 20762369763840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1069 : certified 658650569813313 643654371409920 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1070 : certified 22109045343 20908730880 [31, 37] := branch (tc entry1067 (tc entry1068 (tc entry1069 (ce (by decide)))))

private lemma entry1071 : certified 15763749329559 15416704235520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1072 : certified 488676229216329 478399603308480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1073 : certified 15148963105706199 14830869474570240 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1074 : certified 508508042889 481772007360 [31, 37] := branch (tc entry1071 (tc entry1072 (tc entry1073 (ce (by decide)))))

private lemma entry1075 : certified 362566234579857 354612075724800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1076 : certified 11239553271975567 11004055974835200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1077 : certified 11695684986447 11081627366400 [31, 37] := branch (tc entry1075 (tc entry1076 (ce (by decide))))

private lemma entry1078 : certified 8339023395336711 8156105619978240 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1079 : certified 269000754688281 254878300624320 [31, 37] := branch (tc entry1078 (ce (by decide)))

private lemma entry1080 : certified 961262841 871197120 [23, 31, 37] := branch (tc entry1070 (tc entry1074 (tc entry1077 (tc entry1079 (ce (by decide))))))

private lemma entry1081 : certified 11651466895761 11374477774848 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1082 : certified 361195473768591 352964263450752 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1083 : certified 11197059686826321 10942247619403776 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1084 : certified 375853770831 355452430464 [31, 37] := branch (tc entry1081 (tc entry1082 (tc entry1083 (ce (by decide)))))

private lemma entry1085 : certified 267983738602503 262086925395456 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1086 : certified 8307495896677593 8132884903677744 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1087 : certified 8644636729113 8190216418608 [31, 37] := branch (tc entry1085 (tc entry1086 (ce (by decide))))

private lemma entry1088 : certified 6163625987857569 6028473220669440 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1089 : certified 198826644769599 188389788145920 [31, 37] := branch (tc entry1088 (ce (by decide)))

private lemma entry1090 : certified 16341468297 14810517936 [23, 31, 37] := branch (tc entry1084 (tc entry1087 (tc entry1089 (ce (by decide)))))

private lemma entry1091 : certified 198074937227937 193366250348544 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1092 : certified 6140323054066047 6000396456128256 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1093 : certified 6389514104127 6042695323392 [31, 37] := branch (tc entry1091 (tc entry1092 (ce (by decide))))

private lemma entry1094 : certified 4555723556242551 4455480685114368 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1095 : certified 146958824394921 139233771409824 [31, 37] := branch (tc entry1094 (ce (by decide)))

private lemma entry1096 : certified 277804961049 251778971808 [23, 31, 37] := branch (tc entry1093 (tc entry1095 (ce (by decide))))

private lemma entry1097 : certified 3367273932874929 3287226384101376 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1098 : certified 108621739770159 102725824503168 [31, 37] := branch (tc entry1097 (ce (by decide)))

private lemma entry1099 : certified 4722684337833 4280242687632 [23, 31, 37] := branch (tc entry1098 (ce (by decide)))

private lemma entry1100 : certified 195657 166896 [17, 23, 31, 37] := branch (tc entry1048 (tc entry1066 (tc entry1080 (tc entry1090 (tc entry1096 (tc entry1099 (ce (by decide))))))))

private lemma entry1101 : certified 26087143467 25380449280 [37] := branch (tc (fun _=>quick 280925439637 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 220356219799453 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry1102 : certified 808701447477 787587066720 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1103 : certified 25069744871787 24415992207360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1104 : certified 777162091025397 756896551567200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1105 : certified 841520757 793139040 [31, 37] := branch (tc entry1101 (tc entry1102 (tc entry1103 (tc entry1104 (ce (by decide))))))

private lemma entry1106 : certified 600004299741 584807852160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1107 : certified 18600133291971 18147318662340 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1108 : certified 576604132051101 562585153777920 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1109 : certified 19354977411 18275245380 [31, 37] := branch (tc entry1106 (tc entry1107 (tc entry1108 (ce (by decide)))))

private lemma entry1110 : certified 13800098894043 13451638118400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1111 : certified 427803065715333 417421145361600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1112 : certified 13261895037175323 12940475869900800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1113 : certified 445164480453 420363691200 [31, 37] := branch (tc entry1110 (tc entry1111 (tc entry1112 (ce (by decide)))))

private lemma entry1114 : certified 317402274562989 309388734241920 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1115 : certified 9839470511452659 9600719159444580 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1116 : certified 10238783050419 9668397945060 [31, 37] := branch (tc entry1114 (tc entry1115 (ce (by decide))))

private lemma entry1117 : certified 7300252314948747 7115941945082880 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1118 : certified 235492010159637 222373185783840 [31, 37] := branch (tc entry1117 (ce (by decide)))

private lemma entry1119 : certified 36587859 33047460 [23, 31, 37] := branch (tc entry1105 (tc entry1109 (tc entry1113 (tc entry1116 (tc entry1118 (ce (by decide)))))))

private lemma entry1120 : certified 443481438939 432877662720 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1121 : certified 13747924607109 13432734971280 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1122 : certified 426185662820379 416428311536640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1123 : certified 13211755547431749 12909291185062800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1124 : certified 14305852869 13527426960 [31, 37] := branch (tc entry1120 (tc entry1121 (tc entry1122 (tc entry1123 (ce (by decide))))))

private lemma entry1125 : certified 10200073095597 9974222811840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1126 : certified 316202265963507 309512601629910 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1127 : certified 9802270244868717 9595202344990080 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1128 : certified 329034615987 311694462870 [31, 37] := branch (tc entry1125 (tc entry1126 (tc entry1127 (ce (by decide)))))

private lemma entry1129 : certified 234601681198731 229425161241600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1130 : certified 7272652117160661 7119349534778400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1131 : certified 7567796167701 7169536288800 [31, 37] := branch (tc entry1129 (tc entry1130 (ce (by decide))))

private lemma entry1132 : certified 5395838667570813 5276796745126080 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1133 : certified 174059311857123 164899898285190 [31, 37] := branch (tc entry1132 (ce (by decide)))

private lemma entry1134 : certified 621993603 563642790 [23, 31, 37] := branch (tc entry1124 (tc entry1128 (tc entry1131 (tc entry1133 (ce (by decide))))))

private lemma entry1135 : certified 7539184461963 7360330291200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1136 : certified 233714718320853 228400249348800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1137 : certified 7245156267946443 7080637740134400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1138 : certified 243199498773 230010321600 [31, 37] := branch (tc entry1135 (tc entry1136 (tc entry1137 (ce (by decide)))))

private lemma entry1139 : certified 173401242625149 169594277126400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1140 : certified 5375438521379619 5262722412078600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1141 : certified 5593588471779 5299821160200 [31, 37] := branch (tc entry1139 (tc entry1140 (ce (by decide))))

private lemma entry1142 : certified 3988228580378427 3900975054336000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1143 : certified 128652534850917 121905470448000 [31, 37] := branch (tc entry1142 (ce (by decide)))

private lemma entry1144 : certified 10573891251 9583763400 [23, 31, 37] := branch (tc entry1138 (tc entry1141 (tc entry1143 (ce (by decide)))))

private lemma entry1145 : certified 128166135853371 125127024975360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1146 : certified 3973150211454501 3882847993766640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1147 : certified 4134391479141 3910219530480 [31, 37] := branch (tc entry1145 (tc entry1146 (ce (by decide))))

private lemma entry1148 : certified 2947821124627533 2883135200473920 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1149 : certified 95091004020243 90097975014810 [31, 37] := branch (tc entry1148 (ce (by decide)))

private lemma entry1150 : certified 179756151267 162925813770 [23, 31, 37] := branch (tc entry1147 (tc entry1149 (ce (by decide))))

private lemma entry1151 : certified 2178824309507307 2127160834606080 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1152 : certified 70284655145397 66473776081440 [31, 37] := branch (tc entry1151 (ce (by decide)))

private lemma entry1153 : certified 3055854571539 2769740670060 [23, 31, 37] := branch (tc entry1152 (ce (by decide)))

private lemma entry1154 : certified 2152227 1835970 [17, 23, 31, 37] := branch (tc entry1119 (tc entry1134 (tc entry1144 (tc entry1150 (tc entry1153 (ce (by decide)))))))

private lemma entry1155 : certified 286958578137 279186518016 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 5439 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 8547 0 (by decide)) (ce (by decide))))))

private lemma entry1156 : certified 8895715922247 8663506637184 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1157 : certified 275767193589657 268577430331392 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1158 : certified 8548783001279367 8325909064851840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1159 : certified 9256728327 8724578688 [31, 37] := branch (tc entry1155 (tc entry1156 (tc entry1157 (tc entry1158 (ce (by decide))))))

private lemma entry1160 : certified 6600047297151 6432922685952 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1161 : certified 204601466211681 199621632098448 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1162 : certified 6342645452562111 6188471623885824 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1163 : certified 212904751521 201028833936 [31, 37] := branch (tc entry1160 (tc entry1161 (tc entry1162 (ce (by decide)))))

private lemma entry1164 : certified 151801087834473 147968854548480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1165 : certified 4705833722868663 4591658517707520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1166 : certified 4896809284983 4624026704640 [31, 37] := branch (tc entry1164 (tc entry1165 (ce (by decide))))

private lemma entry1167 : certified 3491425020192879 3403295287386624 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1168 : certified 112626613554609 106352977730832 [31, 37] := branch (tc entry1167 (ce (by decide)))

private lemma entry1169 : certified 402466449 363524112 [23, 31, 37] := branch (tc entry1159 (tc entry1163 (tc entry1166 (tc entry1168 (ce (by decide))))))

private lemma entry1170 : certified 4878295828329 4761681168384 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1171 : certified 151227170678199 147760918756416 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1172 : certified 4688042291024169 4580737283985408 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1173 : certified 157364381559 148802536512 [31, 37] := branch (tc entry1170 (tc entry1171 (tc entry1172 (ce (by decide)))))

private lemma entry1174 : certified 112200804051567 109717070254848 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1175 : certified 3478224925598577 3404657836345752 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1176 : certified 3619380775857 3428658445464 [31, 37] := branch (tc entry1174 (tc entry1175 (ce (by decide))))

private lemma entry1177 : certified 2580618493186041 2523691019243520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1178 : certified 83245757844711 78865344351360 [31, 37] := branch (tc entry1177 (ce (by decide)))

private lemma entry1179 : certified 6841929633 6200105688 [23, 31, 37] := branch (tc entry1173 (tc entry1176 (tc entry1178 (ce (by decide)))))

private lemma entry1180 : certified 82931029081593 80964090224640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1181 : certified 2570861901529383 2512416924783360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1182 : certified 2675194486503 2530127819520 [31, 37] := branch (tc entry1180 (tc entry1181 (ce (by decide))))

private lemma entry1183 : certified 1907413668876639 1865547578926080 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1184 : certified 61529473189569 58298361841440 [31, 37] := branch (tc entry1183 (ce (by decide)))

private lemma entry1185 : certified 116312803761 105421992480 [23, 31, 37] := branch (tc entry1182 (tc entry1184 (ce (by decide))))

private lemma entry1186 : certified 1409827494387081 1376405044180992 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1187 : certified 45478306270551 43012657630656 [31, 37] := branch (tc entry1186 (ce (by decide)))

private lemma entry1188 : certified 1977317663937 1792194067944 [23, 31, 37] := branch (tc entry1187 (ce (by decide)))

private lemma entry1189 : certified 23674497 20195784 [17, 23, 31, 37] := branch (tc entry1169 (tc entry1179 (tc entry1185 (tc entry1188 (ce (by decide))))))

private lemma entry1190 : certified 3156544359507 3071053274112 [37] := branch (tc (fun _=>quick 11256843661309 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 8565085325127493 0 (by decide)) (ce (by decide)))))

private lemma entry1191 : certified 97852875144717 95298621912288 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1192 : certified 3033439129486227 2954353249695744 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1193 : certified 101824011597 95970414816 [31, 37] := branch (tc entry1190 (tc entry1191 (tc entry1192 (ce (by decide)))))

private lemma entry1194 : certified 72600520268661 70762185857664 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1195 : certified 2250616128328491 2195839079895636 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1196 : certified 2341952266731 2211318308052 [31, 37] := branch (tc entry1194 (tc entry1195 (ce (by decide))))

private lemma entry1197 : certified 1669811966179203 1627658235279360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1198 : certified 53864902134813 50864319852480 [31, 37] := branch (tc entry1197 (ce (by decide)))

private lemma entry1199 : certified 4427130939 3998767284 [23, 31, 37] := branch (tc entry1193 (tc entry1196 (tc entry1198 (ce (by decide)))))

private lemma entry1200 : certified 53661254111619 52378519730688 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1201 : certified 1663498877460189 1625370940392912 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1202 : certified 1731008197149 1636828741584 [31, 37] := branch (tc entry1200 (tc entry1201 (ce (by decide))))

private lemma entry1203 : certified 1234208844567237 1206888392127936 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1204 : certified 39813188534427 37715262253998 [31, 37] := branch (tc entry1203 (ce (by decide)))

private lemma entry1205 : certified 75261225963 68201197566 [23, 31, 37] := branch (tc entry1202 (tc entry1204 (ce (by decide))))

private lemma entry1206 : certified 912241319897523 890605449492480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1207 : certified 29427139351533 27831420296640 [31, 37] := branch (tc entry1206 (ce (by decide)))

private lemma entry1208 : certified 1279440841371 1159642512360 [23, 31, 37] := branch (tc entry1207 (ce (by decide)))

private lemma entry1209 : certified 15508102438257891 15140463255442944 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1210 : certified 500261368976061 473139476732592 [31, 37] := branch (tc entry1209 (ce (by decide)))

private lemma entry1211 : certified 21750494303307 19714144863858 [23, 31, 37] := branch (tc entry1210 (ce (by decide)))

private lemma entry1212 : certified 260419467 222153738 [17, 23, 31, 37] := branch (tc entry1199 (tc entry1205 (tc entry1208 (tc entry1211 (ce (by decide))))))

private lemma entry1213 : certified 34721987954577 33781587591168 [37] := branch (tc (fun _=>quick 280209484535063 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1214 : certified 1076381626591887 1048284889938432 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1215 : certified 1120064127567 1055674612224 [31, 37] := branch (tc entry1213 (tc entry1214 (ce (by decide))))

private lemma entry1216 : certified 798605722955271 778384080746496 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1217 : certified 25761474934041 24324502523328 [31, 37] := branch (tc entry1216 (ce (by decide)))

private lemma entry1218 : certified 48698440329 43986442176 [23, 31, 37] := branch (tc entry1215 (tc entry1217 (ce (by decide))))

private lemma entry1219 : certified 590273795227809 576163743916032 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1220 : certified 19041090168639 18005116997376 [31, 37] := branch (tc entry1219 (ce (by decide)))

private lemma entry1221 : certified 13576297290239607 13275772932731904 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1222 : certified 437945073878697 414867904147872 [31, 37] := branch (tc entry1221 (ce (by decide)))

private lemma entry1223 : certified 827873485593 750213208224 [23, 31, 37] := branch (tc entry1220 (tc entry1222 (ce (by decide))))

private lemma entry1224 : certified 10034654518872753 9796660401438720 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1225 : certified 323698532866863 306145637544960 [31, 37] := branch (tc entry1224 (ce (by decide)))

private lemma entry1226 : certified 14073849255081 12756068231040 [23, 31, 37] := branch (tc entry1225 (ce (by decide)))

private lemma entry1227 : certified 2864614137 2443691232 [17, 23, 31, 37] := branch (tc entry1218 (tc entry1223 (tc entry1226 (ce (by decide)))))

private lemma entry1228 : certified 381941867500347 371597465078784 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry1229 : certified 11840197892510757 11531133838226016 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1230 : certified 12320705403237 11612420783712 [31, 37] := branch (tc entry1228 (tc entry1229 (ce (by decide))))

private lemma entry1231 : certified 8784662952507981 8562224924523648 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1232 : certified 283376224274451 267569528891364 [31, 37] := branch (tc entry1231 (ce (by decide)))

private lemma entry1233 : certified 535682843619 483850865988 [23, 31, 37] := branch (tc entry1230 (tc entry1232 (ce (by decide))))

private lemma entry1234 : certified 6493011747505899 6337801209954816 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1235 : certified 209451991855029 198056287811088 [31, 37] := branch (tc entry1234 (ce (by decide)))

private lemma entry1236 : certified 9106608341523 8252345325462 [23, 31, 37] := branch (tc entry1235 (ce (by decide)))

private lemma entry1237 : certified 31510755507 26880603666 [17, 23, 31, 37] := branch (tc entry1233 (tc entry1236 (ce (by decide))))

private lemma entry1238 : certified 4201360542503817 4087572117442560 [37] := branch (tc (fun _=>quick 43232622840929807 0 (by decide)) (ce (by decide)))

private lemma entry1239 : certified 135527759435607 127736628670080 [31, 37] := branch (tc entry1238 (ce (by decide)))

private lemma entry1240 : certified 5892511279809 5322359527920 [23, 31, 37] := branch (tc entry1239 (ce (by decide)))

private lemma entry1241 : certified 346618310577 295686640440 [17, 23, 31, 37] := branch (tc entry1240 (ce (by decide)))

private lemma entry1242 : certified 147 114 [11, 17, 23, 31, 37] := branch (tc entry869 (tc entry964 (tc entry1100 (tc entry1154 (tc entry1189 (tc entry1212 (tc entry1227 (tc entry1237 (tc entry1241 (ce (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1243 : safe 5076311163 5042995200 1 41 48 :=
  scan_sound 5076311163 5042995200 1 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1244 : safe 5076311163 5042995200 1 137 48 :=
  scan_sound 5076311163 5042995200 1 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(234119861933,0),(3,0),(7,0),(69488800787,0),(3,0),(21,0),(13,0),(3,0),(135549335197,0),(5,0),(3,0),(41640526339,0),(21,0),(3,0),(5,0),(11,0),(3,0),(274540164391,0),(54419613017,0),(3,0),(33,0),(65162457119,0),(3,0),(7,0),(5,0),(3,0),(11,0),(223852134371,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(121076789203,0),(69,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1245 : safe 5076311163 5042995200 1 233 36 :=
  scan_sound 5076311163 5042995200 1 233 [(179124187057,0),(5,0),(3,0),(150193084279,0),(33,0),(3,0),(5,0),(13,0),(3,0),(21,0),(11,0),(3,0),(397121572633,0),(7,0),(3,0),(33,0),(5,0),(3,0),(179561023549,0),(51,0),(3,0),(5,0),(319984804853,0),(3,0),(68233363201,0),(52568703707,0),(3,0),(7,0),(17,0),(3,0),(147,0),(5,0),(3,0),(13,0),(7,0),(3,0)] (by decide)
private lemma entry1246 : barrier 5076311163 5042995200 1 := block (n:=132) (join entry1243 (join entry1244 entry1245)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1247 : safe 5076311163 5042995200 2 41 48 :=
  scan_sound 5076311163 5042995200 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1248 : safe 5076311163 5042995200 2 137 48 :=
  scan_sound 5076311163 5042995200 2 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23906808850769,0),(3,0),(7,0),(21,0),(3,0),(6999608085929,0),(13,0),(3,0),(50294885587889,0),(5,0),(3,0),(21,0),(34193408684321,0),(3,0),(5,0),(11,0),(3,0),(651,0),(21,0),(3,0),(38359309460609,0),(22055491055081,0),(3,0),(7,0),(5,0),(3,0),(11,0),(3441,0),(3,0),(5,0),(7,0),(3,0),(13,0),(68829454204889,0),(3,0),(86862311979089,0),(53298467794241,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1249 : safe 5076311163 5042995200 2 233 36 :=
  scan_sound 5076311163 5042995200 2 233 [(21,0),(5,0),(3,0),(1512507130361,0),(83062373049401,0),(3,0),(5,0),(13,0),(3,0),(56575816122881,0),(11,0),(3,0),(97652691449369,0),(7,0),(3,0),(147,0),(5,0),(3,0),(111,0),(82727422429241,0),(3,0),(5,0),(21,0),(3,0),(112336023790121,0),(61445643051329,0),(3,0),(7,0),(17,0),(3,0),(121952737855169,0),(5,0),(3,0),(13,0),(7,0),(3,0)] (by decide)
private lemma entry1250 : barrier 5076311163 5042995200 2 := block (n:=132) (join entry1247 (join entry1248 entry1249)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1251 : safe 5076311163 5042995200 3 41 48 :=
  scan_sound 5076311163 5042995200 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1252 : safe 5076311163 5042995200 3 137 48 :=
  scan_sound 5076311163 5042995200 3 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(51,0),(3,0),(7,0),(4291680652534523,0),(3,0),(21,0),(13,0),(3,0),(1646570898355093,0),(5,0),(3,0),(111,0),(21,0),(3,0),(5,0),(11,0),(3,0),(1887,0),(5077450883305433,0),(3,0),(33,0),(4981557288864719,0),(3,0),(7,0),(5,0),(3,0),(11,0),(4006765392438251,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(12943842443291707,0),(69,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1253 : safe 5076311163 5042995200 3 233 36 :=
  scan_sound 5076311163 5042995200 3 233 [(5405455201386913,0),(5,0),(3,0),(10013272341781399,0),(33,0),(3,0),(5,0),(13,0),(3,0),(357,0),(11,0),(3,0),(458735882280217,0),(7,0),(3,0),(33,0),(5,0),(3,0),(15617733176488309,0),(51,0),(3,0),(5,0),(3886776145686557,0),(3,0),(37377666355428241,0),(10741419440023763,0),(3,0),(7,0),(17,0),(3,0),(2499,0),(5,0),(3,0),(13,0),(7,0),(3,0)] (by decide)
private lemma entry1254 : barrier 5076311163 5042995200 3 := block (n:=132) (join entry1251 (join entry1252 entry1253)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1255 : safe 5076311163 5042995200 4 41 48 :=
  scan_sound 5076311163 5042995200 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1256 : safe 5076311163 5042995200 4 137 23 :=
  scan_sound 5076311163 5042995200 4 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(1023,0),(3,0),(7,0),(1023,0),(3,0),(830841255739771961,0),(13,0),(3,0),(1037203357014184841,0),(5,0),(3,0),(33,0),(33,0)] (by decide)
private lemma entry1257 : barrier 5076311163 5042995200 4 := block (n:=71) (join entry1255 entry1256) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1258 : safe 5076311163 5042995200 5 41 18 :=
  scan_sound 5076311163 5042995200 5 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma entry1259 : barrier 5076311163 5042995200 5 := block (n:=18) entry1258 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1260 : safe 5076311163 5042995200 6 41 1 :=
  scan_sound 5076311163 5042995200 6 41 [(0,0)] (by decide)
private lemma entry1261 : barrier 5076311163 5042995200 6 := block (n:=1) entry1260 (by decide)
private lemma entry1262 : barrier 5076311163 5042995200 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry1263 : certified 5076311163 5042995200 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry1246
  · exact entry1250
  · exact entry1254
  · exact entry1257
  · exact entry1259
  · exact entry1261
  · exact entry1262

private lemma entry1264 : certified 137197599 132710400 [37] := branch (tc entry1263 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 2247680352449 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (tc (fun _=>quick 91855360177697333 0 (by decide)) (ce (by decide))))))))

private lemma entry1265 : certified 4253125569 4118169600 [37] := branch (tc (fun _=>quick 22300414151 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 40091214562079 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry1266 : certified 131846892639 127667404800 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 1221 0 (by decide)) (ce (by decide))))))

private lemma entry1267 : certified 4087253671809 3957693696000 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))))

private lemma entry1268 : certified 126704863826079 122688508723200 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 1029 0 (by decide)) (ce (by decide))))

private lemma entry1269 : certified 3927850778608449 3803343774566400 [37] := branch (tc (fun _=>quick 34071394856463431 0 (by decide)) (ce (by decide)))

private lemma entry1270 : certified 4425729 4147200 [31, 37] := branch (tc entry1264 (tc entry1265 (tc entry1266 (tc entry1267 (tc entry1268 (tc entry1269 (ce (by decide))))))))

private lemma entry1271 : certified 3155544777 3057868800 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 4557 0 (by decide)) (ce (by decide)))))))

private lemma entry1272 : certified 97821888087 94889491200 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry1273 : certified 3032478530697 2941669785600 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 5439 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))))

private lemma entry1274 : certified 94006834451607 91191858912000 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 1617 0 (by decide)) (ce (by decide))))

private lemma entry1275 : certified 2914211867999817 2826947721830400 [37] := branch (tc (fun _=>quick 1029 0 (by decide)) (ce (by decide)))

private lemma entry1276 : certified 101791767 95558400 [31, 37] := branch (tc entry1271 (tc entry1272 (tc entry1273 (tc entry1274 (tc entry1275 (ce (by decide)))))))

private lemma entry1277 : certified 72577529871 70336512000 [37] := branch (tc (fun _=>quick 165411716489 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 1185910773826481 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry1278 : certified 2249903426001 2182629888000 [37] := branch (tc (fun _=>quick 13802164120919 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 25528789018427951 0 (by decide)) (ce (by decide)))))

private lemma entry1279 : certified 69747006206031 67663724544000 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry1280 : certified 2162157192386961 2097577658880000 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1281 : certified 2341210641 2198016000 [31, 37] := branch (tc entry1277 (tc entry1278 (tc entry1279 (tc entry1280 (ce (by decide))))))

private lemma entry1282 : certified 1669283187033 1617745305600 [37] := branch (tc (fun _=>quick 13849260462943 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 4963324403625847 0 (by decide)) (ce (by decide)))))

private lemma entry1283 : certified 51747778798023 50200659014400 [37] := branch (tc (fun _=>quick 382017203573953 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1284 : certified 1604181142738713 1556270983987200 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry1285 : certified 53847844743 50554540800 [31, 37] := branch (tc entry1282 (tc entry1283 (tc entry1284 (ce (by decide)))))

private lemma entry1286 : certified 38393513301759 37208147558400 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry1287 : certified 1190198912354529 1154615328921600 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1288 : certified 1238500429089 1162754611200 [31, 37] := branch (tc entry1286 (tc entry1287 (ce (by decide))))

private lemma entry1289 : certified 883050805940457 855787399372800 [37] := branch (tc (fun _=>quick 6335250204806767 0 (by decide)) (ce (by decide)))

private lemma entry1290 : certified 28485509869047 26743356230400 [31, 37] := branch (tc entry1289 (ce (by decide)))

private lemma entry1291 : certified 192423 172800 [23, 31, 37] := branch (tc entry1270 (tc entry1276 (tc entry1281 (tc entry1285 (tc entry1288 (tc entry1290 (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1292 : safe 86297289771 86011084800 1 41 48 :=
  scan_sound 86297289771 86011084800 1 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1293 : safe 86297289771 86011084800 1 137 48 :=
  scan_sound 86297289771 86011084800 1 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1294 : safe 86297289771 86011084800 1 233 48 :=
  scan_sound 86297289771 86011084800 1 233 [(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(70917,0),(3,0),(5461814048063,0),(4283946954961,0),(3,0),(7905123693629,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1295 : safe 86297289771 86011084800 1 329 48 :=
  scan_sound 86297289771 86011084800 1 329 [(7,0),(714653803003,0),(3,0),(5,0),(3104965704889,0),(3,0),(11,0),(7,0),(3,0),(6178148541419,0),(21,0),(3,0),(449035933481,0),(5,0),(3,0),(6278305661327,0),(19,0),(3,0),(5,0),(69,0),(3,0),(7,0),(561,0),(3,0),(13,0),(7537104837067,0),(3,0),(10938655834871,0),(5,0),(3,0),(6585684874037,0),(17,0),(3,0),(5,0),(4467860242669,0),(3,0),(5796181545593,0),(13,0),(3,0),(11,0),(3549425464177,0),(3,0),(7,0),(5,0),(3,0),(21,0),(11579468384533,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1296 : safe 86297289771 86011084800 1 425 48 :=
  scan_sound 86297289771 86011084800 1 425 [(5,0),(7,0),(3,0),(9908815890503,0),(651,0),(3,0),(19,0),(33,0),(3,0),(111,0),(5,0),(3,0),(7870282125257,0),(11,0),(3,0),(5,0),(2340222656449,0),(3,0),(231,0),(5564074723111,0),(3,0),(476817888179,0),(7,0),(3,0),(11,0),(5,0),(3,0),(1695962319767,0),(13,0),(3,0),(5,0),(8405343188239,0),(3,0),(4057918604123,0),(17,0),(3,0),(7,0),(9167316233107,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(11,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1297 : safe 86297289771 86011084800 1 521 41 :=
  scan_sound 86297289771 86011084800 1 521 [(7322481615233,0),(11454477976891,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(14492401166173,0),(3,0),(5,0),(7669960914019,0),(3,0),(19,0),(7,0),(3,0),(93,0),(13,0),(3,0),(3534077584211,0),(5,0),(3,0),(7901969618897,0),(33,0),(3,0),(5,0),(867,0),(3,0),(7,0),(11,0),(3,0),(147,0),(19,0),(3,0),(33,0),(5,0),(3,0),(11355889643807,0),(21,0)] (by decide)
private lemma entry1298 : barrier 86297289771 86011084800 1 := block (n:=281) (join (join entry1292 (join entry1293 entry1294)) (join entry1295 (join entry1296 entry1297))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1299 : safe 86297289771 86011084800 2 41 48 :=
  scan_sound 86297289771 86011084800 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1300 : safe 86297289771 86011084800 2 137 48 :=
  scan_sound 86297289771 86011084800 2 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1301 : safe 86297289771 86011084800 2 233 48 :=
  scan_sound 86297289771 86011084800 2 233 [(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(921,0),(3,0),(2746550256357433,0),(1444768899703897,0),(3,0),(21,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1302 : safe 86297289771 86011084800 2 329 48 :=
  scan_sound 86297289771 86011084800 2 329 [(7,0),(21,0),(3,0),(5,0),(2131401242929897,0),(3,0),(11,0),(7,0),(3,0),(21,0),(1422535119033793,0),(3,0),(1024065897611977,0),(5,0),(3,0),(777,0),(19,0),(3,0),(5,0),(3564660824876137,0),(3,0),(7,0),(147,0),(3,0),(13,0),(3262788055257073,0),(3,0),(1610174033676937,0),(5,0),(3,0),(21,0),(17,0),(3,0),(5,0),(93,0),(3,0),(21,0),(13,0),(3,0),(11,0),(3757542484268953,0),(3,0),(7,0),(5,0),(3,0),(2841224864306113,0),(1818726717124273,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1303 : safe 86297289771 86011084800 2 425 48 :=
  scan_sound 86297289771 86011084800 2 425 [(5,0),(7,0),(3,0),(21,0),(111,0),(3,0),(19,0),(93,0),(3,0),(21,0),(5,0),(3,0),(4173781915254793,0),(11,0),(3,0),(5,0),(21,0),(3,0),(910988681089633,0),(1561582149645097,0),(3,0),(1049053542488737,0),(7,0),(3,0),(11,0),(5,0),(3,0),(5821808304364873,0),(13,0),(3,0),(5,0),(21,0),(3,0),(111,0),(17,0),(3,0),(7,0),(21,0),(3,0),(4290677977409977,0),(5,0),(3,0),(6336557504429953,0),(7,0),(3,0),(5,0),(11,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1304 : safe 86297289771 86011084800 2 521 41 :=
  scan_sound 86297289771 86011084800 2 521 [(93,0),(7035137853257617,0),(3,0),(17,0),(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(21,0),(3,0),(5,0),(2948234477635777,0),(3,0),(19,0),(7,0),(3,0),(147,0),(13,0),(3,0),(93,0),(5,0),(3,0),(147,0),(21,0),(3,0),(5,0),(5948634845886217,0),(3,0),(7,0),(11,0),(3,0),(5465974708436497,0),(19,0),(3,0),(3690492682778857,0),(5,0),(3,0),(21,0),(2975214797587993,0)] (by decide)
private lemma entry1305 : barrier 86297289771 86011084800 2 := block (n:=281) (join (join entry1299 (join entry1300 entry1301)) (join entry1302 (join entry1303 entry1304))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1306 : safe 86297289771 86011084800 3 41 48 :=
  scan_sound 86297289771 86011084800 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1307 : safe 86297289771 86011084800 3 137 48 :=
  scan_sound 86297289771 86011084800 3 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1308 : safe 86297289771 86011084800 3 233 48 :=
  scan_sound 86297289771 86011084800 3 233 [(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(70917,0),(3,0),(649493939630617103,0),(608648146199796769,0),(3,0),(461553043565738261,0),(11,0),(3,0),(17,0),(5,0),(3,0)] (by decide)
private lemma entry1309 : barrier 86297289771 86011084800 3 := block (n:=144) (join entry1306 (join entry1307 entry1308)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1310 : safe 86297289771 86011084800 4 41 31 :=
  scan_sound 86297289771 86011084800 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)
private lemma entry1311 : barrier 86297289771 86011084800 4 := block (n:=31) entry1310 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1312 : safe 86297289771 86011084800 5 41 4 :=
  scan_sound 86297289771 86011084800 5 41 [(0,0),(0,0),(3,0),(0,0)] (by decide)
private lemma entry1313 : barrier 86297289771 86011084800 5 := block (n:=4) entry1312 (by decide)
private lemma entry1314 : barrier 86297289771 86011084800 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry1315 : barrier 86297289771 86011084800 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry1316 : certified 86297289771 86011084800 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry1298
  · exact entry1305
  · exact entry1309
  · exact entry1311
  · exact entry1313
  · exact entry1314
  · exact entry1315

private lemma entry1317 : certified 2332359183 2263449600 [37] := branch (tc entry1316 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 35715326936497 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry1318 : certified 72303134673 70237670400 [37] := branch (tc (fun _=>quick 817516854103 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 760903973027887 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry1319 : certified 2241397174863 2177438515200 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))))

private lemma entry1320 : certified 69483312420753 67500664704000 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry1321 : certified 2153982685043343 2092520676556800 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry1322 : certified 75237393 70732800 [31, 37] := branch (tc entry1317 (tc entry1318 (tc entry1319 (tc entry1320 (tc entry1321 (ce (by decide)))))))

private lemma entry1323 : certified 53644261209 52153651200 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry1324 : certified 1662972097479 1618392988800 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1325 : certified 51552135021849 50171812454400 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1326 : certified 1598116185677319 1555327815888000 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry1327 : certified 1730460039 1629801600 [31, 37] := branch (tc entry1323 (tc entry1324 (tc entry1325 (tc entry1326 (ce (by decide))))))

private lemma entry1328 : certified 1233818007807 1199628288000 [37] := branch (tc (fun _=>quick 9160678874617 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 6140713744869793 0 (by decide)) (ce (by decide)))))

private lemma entry1329 : certified 38248358242017 37225965312000 [37] := branch (tc (fun _=>quick 125763886706407 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1330 : certified 1185699105502527 1154042413056000 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry1331 : certified 39800580897 37488384000 [31, 37] := branch (tc entry1328 (tc entry1329 (tc entry1330 (ce (by decide)))))

private lemma entry1332 : certified 28377814179561 27591544934400 [37] := branch (tc (fun _=>quick 118205169773679 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1333 : certified 879712239566391 856200128745600 [37] := branch (tc (fun _=>quick 7006706641605809 0 (by decide)) (ce (by decide)))

private lemma entry1334 : certified 915413360631 862235779200 [31, 37] := branch (tc entry1332 (tc entry1333 (ce (by decide))))

private lemma entry1335 : certified 652689726129903 634605627801600 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1336 : certified 21054507294513 19831425868800 [31, 37] := branch (tc entry1335 (ce (by decide)))

private lemma entry1337 : certified 15011863700987769 14595929533747200 [37] := branch (tc (fun _=>quick 79653253925185151 0 (by decide)) (ce (by decide)))

private lemma entry1338 : certified 484253667773799 456122797929600 [31, 37] := branch (tc entry1337 (ce (by decide)))

private lemma entry1339 : certified 3271191 2947200 [23, 31, 37] := branch (tc entry1322 (tc entry1327 (tc entry1331 (tc entry1334 (tc entry1336 (tc entry1338 (ce (by decide))))))))

private lemma entry1340 : certified 39650106111 38486016000 [37] := branch (tc (fun _=>quick 153000308729 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 434200881089441 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry1341 : certified 1229153289441 1194269184000 [37] := branch (tc (fun _=>quick 10977872841959 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 4931399919746111 0 (by decide)) (ce (by decide)))))

private lemma entry1342 : certified 38103751972671 37023547392000 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry1343 : certified 1181216311152801 1147731171840000 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1344 : certified 1279035681 1202688000 [31, 37] := branch (tc entry1340 (tc entry1341 (tc entry1342 (tc entry1343 (ce (by decide))))))

private lemma entry1345 : certified 911952440553 886781952000 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry1346 : certified 28270525657143 27517952448000 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1347 : certified 876386295371433 853084237824000 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry1348 : certified 29417820663 27711936000 [31, 37] := branch (tc entry1345 (tc entry1346 (tc entry1347 (ce (by decide)))))

private lemma entry1349 : certified 20974906132719 20397588480000 [37] := branch (tc (fun _=>quick 110050360829801 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1350 : certified 650222090114289 632962667520000 [37] := branch (tc (fun _=>quick 5913751273719671 0 (by decide)) (ce (by decide)))

private lemma entry1351 : certified 676609875249 637424640000 [31, 37] := branch (tc entry1349 (tc entry1350 (ce (by decide))))

private lemma entry1352 : certified 482422841052537 469146138624000 [37] := branch (tc (fun _=>quick 237649365058687 0 (by decide)) (ce (by decide)))

private lemma entry1353 : certified 14955108072628647 14558191114176000 [37] := branch (tc (fun _=>quick 174107861209193377 0 (by decide)) (ce (by decide)))

private lemma entry1354 : certified 15562027130727 14660816832000 [31, 37] := branch (tc entry1352 (tc entry1353 (ce (by decide))))

private lemma entry1355 : certified 11095725344208351 10790362791936000 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1356 : certified 357926624006721 337198837248000 [31, 37] := branch (tc entry1355 (ce (by decide)))

private lemma entry1357 : certified 55610247 50112000 [23, 31, 37] := branch (tc entry1344 (tc entry1348 (tc entry1351 (tc entry1354 (tc entry1356 (ce (by decide)))))))

private lemma entry1358 : certified 674051803887 654269644800 [37] := branch (tc (fun _=>quick 6250563557737 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 2984666710614673 0 (by decide)) (ce (by decide)))))

private lemma entry1359 : certified 20895605920497 20302804915200 [37] := branch (tc (fun _=>quick 111254669643127 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1360 : certified 647763783535407 629407398297600 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry1361 : certified 21743606577 20445926400 [31, 37] := branch (tc entry1358 (tc entry1359 (tc entry1360 (ce (by decide)))))

private lemma entry1362 : certified 15503191489401 15075463065600 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry1363 : certified 480598936171431 467810463254400 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1364 : certified 14898567021314361 14502595469107200 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry1365 : certified 500102951271 471108220800 [31, 37] := branch (tc entry1362 (tc entry1363 (tc entry1364 (ce (by decide)))))

private lemma entry1366 : certified 356573404256223 346762911744000 [37] := branch (tc (fun _=>quick 163833184225753 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1367 : certified 11053775531942913 10760486605056000 [37] := branch (tc (fun _=>quick 118403379659609863 0 (by decide)) (ce (by decide)))

private lemma entry1368 : certified 11502367879233 10836340992000 [31, 37] := branch (tc entry1366 (tc entry1367 (ce (by decide))))

private lemma entry1369 : certified 8201188297893129 7975574231347200 [37] := branch (tc (fun _=>quick 91859897173044111 0 (by decide)) (ce (by decide)))

private lemma entry1370 : certified 264554461222359 249236694729600 [31, 37] := branch (tc entry1369 (ce (by decide)))

private lemma entry1371 : certified 945374199 851913600 [23, 31, 37] := branch (tc entry1361 (tc entry1365 (tc entry1368 (tc entry1370 (ce (by decide))))))

private lemma entry1372 : certified 11458880666079 11122591334400 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry1373 : certified 355225300648449 345147912345600 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry1374 : certified 11011984320101919 10699932863692800 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry1375 : certified 369641311809 347580979200 [31, 37] := branch (tc entry1372 (tc entry1373 (tc entry1374 (ce (by decide)))))

private lemma entry1376 : certified 263554255319817 256283041996800 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 1029 0 (by decide)) (ce (by decide))))

private lemma entry1377 : certified 8170181914914327 7952783146963200 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry1378 : certified 8501750171607 8008845062400 [31, 37] := branch (tc entry1376 (tc entry1377 (ce (by decide))))

private lemma entry1379 : certified 6061747872355791 5894973407232000 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1380 : certified 195540253946961 184217918976000 [31, 37] := branch (tc entry1379 (ce (by decide)))

private lemma entry1381 : certified 16071361383 14482540800 [23, 31, 37] := branch (tc entry1375 (tc entry1378 (tc entry1380 (ce (by decide)))))

private lemma entry1382 : certified 194800971323343 189084060057600 [37] := branch (tc (fun _=>quick 2181596520687433 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1383 : certified 6038830111023633 5867514738662400 [37] := branch (tc (fun _=>quick 15418586464334743 0 (by decide)) (ce (by decide)))

private lemma entry1384 : certified 6283902300753 5908876876800 [31, 37] := branch (tc entry1382 (tc entry1383 (ce (by decide))))

private lemma entry1385 : certified 4480422340436889 4356811883827200 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1386 : certified 144529752917319 136150371369600 [31, 37] := branch (tc entry1385 (ce (by decide)))

private lemma entry1387 : certified 273213143511 246203203200 [23, 31, 37] := branch (tc entry1384 (tc entry1386 (ce (by decide))))

private lemma entry1388 : certified 3311616512496831 3214429028352000 [37] := branch (tc (fun _=>quick 30582830000696249 0 (by decide)) (ce (by decide)))

private lemma entry1389 : certified 106826339112801 100450907136000 [31, 37] := branch (tc entry1388 (ce (by decide)))

private lemma entry1390 : certified 4644623439687 4185454464000 [23, 31, 37] := branch (tc entry1389 (ce (by decide)))

private lemma entry1391 : certified 11319 9600 [17, 23, 31, 37] := branch (tc entry1291 (tc entry1339 (tc entry1357 (tc entry1371 (tc entry1381 (tc entry1387 (tc entry1390 (ce (by decide)))))))))

private lemma entry1392 : certified 1509173589 1470873600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))))

private lemma entry1393 : certified 46784381259 45643046400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1394 : certified 1450315819029 1414980403200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1395 : certified 44959790389899 43864438464000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1396 : certified 1393753502086869 1359797638348800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1397 : certified 48683019 45964800 [31, 37] := branch (tc entry1392 (tc entry1393 (tc entry1394 (tc entry1395 (tc entry1396 (ce (by decide)))))))

private lemma entry1398 : certified 34710992547 33891379200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1399 : certified 1076040768957 1051691860800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1400 : certified 33357263837667 32603506790400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1401 : certified 1034075178967677 1010709769608000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1402 : certified 1119709437 1059105600 [31, 37] := branch (tc entry1398 (tc entry1399 (tc entry1400 (tc entry1401 (ce (by decide))))))

private lemma entry1403 : certified 798352828581 779563008000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1404 : certified 24748937686011 24190814592000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1405 : certified 767217068266341 749939613696000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1406 : certified 25753317051 24361344000 [31, 37] := branch (tc entry1403 (tc entry1404 (tc entry1405 (ce (by decide)))))

private lemma entry1407 : certified 18362115057363 17930010470400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1408 : certified 569225566778253 556390637409600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1409 : certified 592326292173 560312827200 [31, 37] := branch (tc entry1407 (tc entry1408 (ce (by decide))))

private lemma entry1410 : certified 422328646319349 412390302105600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1411 : certified 13092188035899819 12796986562214400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1412 : certified 13623504719979 12887196940800 [31, 37] := branch (tc entry1410 (tc entry1411 (ce (by decide))))

private lemma entry1413 : certified 9713558865345027 9484977009715200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1414 : certified 313340608559517 296405531553600 [31, 37] := branch (tc entry1413 (ce (by decide)))

private lemma entry1415 : certified 2116653 1915200 [23, 31, 37] := branch (tc entry1397 (tc entry1402 (tc entry1406 (tc entry1409 (tc entry1412 (tc entry1414 (ce (by decide))))))))

private lemma entry1416 : certified 25655951013 25086566400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1417 : certified 795334481403 778467513600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1418 : certified 24655368923493 24133276876800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1419 : certified 764316436628283 748132367136000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1420 : certified 827611323 783955200 [31, 37] := branch (tc entry1416 (tc entry1417 (tc entry1418 (tc entry1419 (ce (by decide))))))

private lemma entry1421 : certified 590086873299 578036300800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1422 : certified 18292693072269 17937188959200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1423 : certified 567073485240339 556070921369600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1424 : certified 19035060429 18063634400 [31, 37] := branch (tc entry1421 (tc entry1422 (tc entry1423 (ce (by decide)))))

private lemma entry1425 : certified 13571998085877 13295880192000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1426 : certified 420731940662187 412587782208000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1427 : certified 13042690160527797 12790636744704000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1428 : certified 437806389867 415496256000 [31, 37] := branch (tc entry1425 (tc entry1426 (tc entry1427 (ce (by decide)))))

private lemma entry1429 : certified 312155955975171 305806289689600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1430 : certified 9676834635230301 9489551426930400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1431 : certified 10069546966941 9556446552800 [31, 37] := branch (tc entry1429 (tc entry1430 (ce (by decide))))

private lemma entry1432 : certified 7179586987428933 7033545708134400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1433 : certified 231599580239643 219798303379200 [31, 37] := branch (tc entry1432 (ce (by decide)))

private lemma entry1434 : certified 35983101 32664800 [23, 31, 37] := branch (tc entry1420 (tc entry1424 (tc entry1428 (tc entry1431 (tc entry1433 (ce (by decide)))))))

private lemma entry1435 : certified 436151167221 426553344000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1436 : certified 13520686183851 13236483456000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1437 : certified 419141271699381 410344316928000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1438 : certified 12993379422680811 12720687154560000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1439 : certified 14069392491 13329792000 [31, 37] := branch (tc entry1435 (tc entry1436 (tc entry1437 (tc entry1438 (ce (by decide))))))

private lemma entry1440 : certified 10031476846083 9828499968000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1441 : certified 310975782228573 304990639632000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1442 : certified 9640249249085763 9455016969216000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1443 : certified 323596027293 307140624000 [31, 37] := branch (tc entry1440 (tc entry1441 (tc entry1442 (ce (by decide)))))

private lemma entry1444 : certified 230723967459909 226073272320000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1445 : certified 7152442991257179 7015336231680000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1446 : certified 7442708627739 7064789760000 [31, 37] := branch (tc entry1444 (tc entry1445 (ce (by decide))))

private lemma entry1447 : certified 5306651251577907 5199703036416000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1448 : certified 171182298437997 162490719888000 [31, 37] := branch (tc entry1447 (ce (by decide)))

private lemma entry1449 : certified 611712717 555408000 [23, 31, 37] := branch (tc entry1439 (tc entry1443 (tc entry1446 (tc entry1448 (ce (by decide))))))

private lemma entry1450 : certified 7414569842757 7251488563200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1451 : certified 229851665125467 225022754476800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1452 : certified 7125401618889477 6975931997798400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1453 : certified 239179672347 226609017600 [31, 37] := branch (tc entry1450 (tc entry1451 (tc entry1452 (ce (by decide)))))

private lemma entry1454 : certified 170535106383411 167086382310400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1455 : certified 5286588297885741 5184899301069600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1456 : certified 5501132463981 5221449447200 [31, 37] := branch (tc entry1454 (tc entry1455 (ce (by decide))))

private lemma entry1457 : certified 3922307446818453 3843288938496000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1458 : certified 126526046671563 120102779328000 [31, 37] := branch (tc entry1457 (ce (by decide)))

private lemma entry1459 : certified 10399116189 9442042400 [23, 31, 37] := branch (tc entry1453 (tc entry1456 (tc entry1458 (ce (by decide)))))

private lemma entry1460 : certified 126047687326869 123275387289600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1461 : certified 3907478307132939 3825389361830400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1462 : certified 4066054429899 3852355852800 [31, 37] := branch (tc entry1460 (tc entry1461 (ce (by decide))))

private lemma entry1463 : certified 2899096808517987 2840470382131200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1464 : certified 93519251887677 88764699441600 [31, 37] := branch (tc entry1463 (ce (by decide)))

private lemma entry1465 : certified 176784975213 160514827200 [23, 31, 37] := branch (tc entry1462 (tc entry1464 (ce (by decide))))

private lemma entry1466 : certified 2142810684556773 2095681665638400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1467 : certified 69122925308283 65490052051200 [31, 37] := branch (tc entry1466 (ce (by decide)))

private lemma entry1468 : certified 3005344578621 2728752168800 [23, 31, 37] := branch (tc entry1467 (ce (by decide)))

private lemma entry1469 : certified 124509 106400 [17, 23, 31, 37] := branch (tc entry1415 (tc entry1434 (tc entry1449 (tc entry1459 (tc entry1465 (tc entry1468 (ce (by decide))))))))

private lemma entry1470 : certified 16600909479 16190668800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1471 : certified 514628193849 502416691200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1472 : certified 15953474009319 15575423385600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1473 : certified 494557694288889 482838630912000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1474 : certified 15331288522955559 14967998064230400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1475 : certified 535513209 505958400 [31, 37] := branch (tc entry1470 (tc entry1471 (tc entry1472 (tc entry1473 (tc entry1474 (ce (by decide)))))))

private lemma entry1476 : certified 381820918017 373059993600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1477 : certified 11836448458527 11576517926400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1478 : certified 366929902214337 358883713843200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1479 : certified 11374826968644447 11125406787264000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1480 : certified 12316803807 11658124800 [31, 37] := branch (tc entry1476 (tc entry1477 (tc entry1478 (tc entry1479 (ce (by decide))))))

private lemma entry1481 : certified 8781881114391 8581054464000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1482 : certified 272238314546121 266280846336000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1483 : certified 8439387750929751 8254974394368000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1484 : certified 283286487561 268157952000 [31, 37] := branch (tc entry1481 (tc entry1482 (tc entry1483 (ce (by decide)))))

private lemma entry1485 : certified 201983265630993 197364927283200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1486 : certified 6261481234560783 6124480399756800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1487 : certified 6515589213903 6167653977600 [31, 37] := branch (tc entry1485 (tc entry1486 (ce (by decide))))

private lemma entry1488 : certified 4645615109512839 4539394002124800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1489 : certified 149858551919769 141856062566400 [31, 37] := branch (tc entry1488 (ce (by decide)))

private lemma entry1490 : certified 23283183 21081600 [23, 31, 37] := branch (tc entry1475 (tc entry1480 (tc entry1484 (tc entry1487 (tc entry1489 (ce (by decide)))))))

private lemma entry1491 : certified 282215461143 276140851200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1492 : certified 8748679295433 8568995788800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1493 : certified 271209058158423 265647498854400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1494 : certified 8407480802911113 8235081093888000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1495 : certified 9103724553 8629401600 [31, 37] := branch (tc entry1491 (tc entry1492 (tc entry1493 (tc entry1494 (ce (by decide))))))

private lemma entry1496 : certified 6490955606289 6362745446400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1497 : certified 201219623794959 197443944633600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1498 : certified 6237808337643729 6120961119436800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1499 : certified 209385664719 198835795200 [31, 37] := branch (tc entry1496 (tc entry1497 (tc entry1498 (ce (by decide)))))

private lemma entry1500 : certified 149291978944647 146354651136000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1501 : certified 4628051347284057 4541567768064000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1502 : certified 4815870288537 4573582848000 [31, 37] := branch (tc entry1500 (tc entry1501 (ce (by decide))))

private lemma entry1503 : certified 3433715515726881 3366168481996800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1504 : certified 110765016636351 105192765062400 [31, 37] := branch (tc entry1503 (ce (by decide)))

private lemma entry1505 : certified 395814111 359558400 [23, 31, 37] := branch (tc entry1495 (tc entry1499 (tc entry1502 (tc entry1504 (ce (by decide))))))

private lemma entry1506 : certified 4797662839431 4695293952000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1507 : certified 148727548022361 145700840448000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1508 : certified 4610553988693191 4516872781824000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1509 : certified 154763317401 146727936000 [31, 37] := branch (tc entry1506 (tc entry1507 (tc entry1508 (ce (by decide)))))

private lemma entry1510 : certified 110346245306913 108187398144000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1511 : certified 3420733604514303 3357190198656000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1512 : certified 3559556300223 3380856192000 [31, 37] := branch (tc entry1510 (tc entry1511 (ce (by decide))))

private lemma entry1513 : certified 2537963642058999 2488505794560000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1514 : certified 81869794905129 77765806080000 [31, 37] := branch (tc entry1513 (ce (by decide)))

private lemma entry1515 : certified 6728839887 6113664000 [23, 31, 37] := branch (tc entry1509 (tc entry1512 (tc entry1514 (ce (by decide)))))

private lemma entry1516 : certified 81560268270327 79820896665600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1517 : certified 2528368316380137 2476942199654400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1518 : certified 2630976395817 2494403020800 [31, 37] := branch (tc entry1516 (tc entry1517 (ce (by decide))))

private lemma entry1519 : certified 1875886170217521 1839206494003200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1520 : certified 60512457103791 57475202937600 [31, 37] := branch (tc entry1519 (ce (by decide)))

private lemma entry1521 : certified 114390278079 103933459200 [23, 31, 37] := branch (tc entry1518 (tc entry1520 (ce (by decide))))

private lemma entry1522 : certified 1386524560595559 1356956142796800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1523 : certified 44726598728889 42404879462400 [31, 37] := branch (tc entry1522 (ce (by decide)))

private lemma entry1524 : certified 1944634727343 1766869977600 [23, 31, 37] := branch (tc entry1523 (ce (by decide)))

private lemma entry1525 : certified 1369599 1171200 [17, 23, 31, 37] := branch (tc entry1490 (tc entry1505 (tc entry1515 (tc entry1521 (tc entry1524 (ce (by decide)))))))

private lemma entry1526 : certified 182610004269 178108416000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1527 : certified 5660910132339 5526926784000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1528 : certified 175488214102509 171340296192000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1529 : certified 5440134637177779 5311554747840000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1530 : certified 5890645299 5565888000 [31, 37] := branch (tc entry1526 (tc entry1527 (tc entry1528 (tc entry1529 (ce (by decide))))))

private lemma entry1531 : certified 4200030098187 4103914752000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1532 : certified 130200933043797 127349604648000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1533 : certified 4036228924357707 3947965991424000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1534 : certified 135484841877 128247336000 [31, 37] := branch (tc entry1531 (tc entry1532 (tc entry1533 (ce (by decide)))))

private lemma entry1535 : certified 96600692258301 94397460480000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1536 : certified 2994621460007331 2929271195520000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1537 : certified 3116151363171 2949920640000 [31, 37] := branch (tc entry1535 (tc entry1536 (ce (by decide))))

private lemma entry1538 : certified 2221815921940923 2171149012224000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1539 : certified 71671481352933 67848406632000 [31, 37] := branch (tc entry1538 (ce (by decide)))

private lemma entry1540 : certified 256115013 231912000 [23, 31, 37] := branch (tc entry1530 (tc entry1534 (tc entry1537 (tc entry1539 (ce (by decide))))))

private lemma entry1541 : certified 3104370072573 3037737984000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1542 : certified 96235472249763 94264806816000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1543 : certified 2983299639742653 2922303940608000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1544 : certified 100140970083 94929312000 [31, 37] := branch (tc entry1541 (tc entry1542 (tc entry1543 (ce (by decide)))))

private lemma entry1545 : certified 71400511669179 69994546048000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1546 : certified 2213415861744549 2172018257052000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1547 : certified 2303242311909 2187329564000 [31, 37] := branch (tc entry1545 (tc entry1546 (ce (by decide))))

private lemma entry1548 : certified 1642211768391117 1610001131520000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1549 : certified 52974573173907 50312535360000 [31, 37] := branch (tc entry1548 (ce (by decide)))

private lemma entry1550 : certified 4353955221 3955388000 [23, 31, 37] := branch (tc entry1544 (tc entry1547 (tc entry1549 (ce (by decide)))))

private lemma entry1551 : certified 52774291233741 51651440640000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1552 : certified 1636003028245971 1602808767360000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1553 : certified 1702396491411 1614107520000 [31, 37] := branch (tc entry1551 (tc entry1552 (ce (by decide))))

private lemma entry1554 : certified 1213808698376043 1190135278080000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1555 : certified 39155119302453 37191727440000 [31, 37] := branch (tc entry1554 (ce (by decide)))

private lemma entry1556 : certified 74017238757 67254480000 [23, 31, 37] := branch (tc entry1553 (tc entry1555 (ce (by decide))))

private lemma entry1557 : certified 897162950973597 878084385792000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1558 : certified 28940740353987 27440137056000 [31, 37] := branch (tc entry1557 (ce (by decide)))

private lemma entry1559 : certified 1258293058869 1143339044000 [23, 31, 37] := branch (tc entry1558 (ce (by decide)))

private lemma entry1560 : certified 15251770166551149 14927444453376000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1561 : certified 491992586017779 466482639168000 [31, 37] := branch (tc entry1560 (ce (by decide)))

private lemma entry1562 : certified 21390982000773 19436776632000 [23, 31, 37] := branch (tc entry1561 (ce (by decide)))

private lemma entry1563 : certified 15065589 12884000 [17, 23, 31, 37] := branch (tc entry1540 (tc entry1550 (tc entry1556 (tc entry1559 (tc entry1562 (ce (by decide)))))))

private lemma entry1564 : certified 2008710046959 1959203635200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1565 : certified 62270011455729 60796537804800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1566 : certified 1930370355127599 1884753897062400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1567 : certified 64797098289 61225113600 [31, 37] := branch (tc entry1564 (tc entry1565 (tc entry1566 (ce (by decide)))))

private lemma entry1568 : certified 46200331080057 45143317094400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1569 : certified 1432210263481767 1400853558585600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1570 : certified 1490333260647 1410728659200 [31, 37] := branch (tc entry1568 (tc entry1569 (ce (by decide))))

private lemma entry1571 : certified 1062607614841311 1038377926656000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1572 : certified 34277664994881 32449310208000 [31, 37] := branch (tc entry1571 (ce (by decide)))

private lemma entry1573 : certified 2817265143 2551046400 [23, 31, 37] := branch (tc entry1567 (tc entry1570 (tc entry1572 (ce (by decide)))))

private lemma entry1574 : certified 34148070798303 33415306444800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1575 : certified 1058590194747393 1036918728115200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1576 : certified 1101550670913 1044228326400 [31, 37] := branch (tc entry1574 (tc entry1575 (ce (by decide))))

private lemma entry1577 : certified 785405628360969 769944352665600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1578 : certified 25335665430999 24060761020800 [31, 37] := branch (tc entry1577 (ce (by decide)))

private lemma entry1579 : certified 47893507431 43509513600 [23, 31, 37] := branch (tc entry1576 (tc entry1578 (ce (by decide))))

private lemma entry1580 : certified 580517203571151 568169054208000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1581 : certified 18726361405521 17755282944000 [31, 37] := branch (tc entry1580 (ce (by decide)))

private lemma entry1582 : certified 13351895682136473 13091561957376000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1583 : certified 430706312326983 409111311168000 [31, 37] := branch (tc entry1582 (ce (by decide)))

private lemma entry1584 : certified 814189626327 739803456000 [23, 31, 37] := branch (tc entry1581 (tc entry1583 (ce (by decide))))

private lemma entry1585 : certified 9868792460709567 9658982766182400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1586 : certified 318348143893857 301843211443200 [31, 37] := branch (tc entry1585 (ce (by decide)))

private lemma entry1587 : certified 13841223647559 12576800476800 [23, 31, 37] := branch (tc entry1586 (ce (by decide)))

private lemma entry1588 : certified 165721479 141724800 [17, 23, 31, 37] := branch (tc entry1573 (tc entry1579 (tc entry1584 (tc entry1587 (ce (by decide))))))

private lemma entry1589 : certified 22095810516549 21551251046400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1590 : certified 684970126013019 668762259033600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1591 : certified 712768081179 673476595200 [31, 37] := branch (tc entry1589 (tc entry1590 (ce (by decide))))

private lemma entry1592 : certified 508203641880627 496576742860800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1593 : certified 15754312898299437 15409397051899200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1594 : certified 16393665867117 15518023214400 [31, 37] := branch (tc entry1592 (tc entry1593 (ce (by decide))))

private lemma entry1595 : certified 11688683763254421 11422163054592000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1596 : certified 377054314943691 356942595456000 [31, 37] := branch (tc entry1595 (ce (by decide)))

private lemma entry1597 : certified 30989916573 28061524800 [23, 31, 37] := branch (tc entry1591 (tc entry1594 (tc entry1596 (ce (by decide)))))

private lemma entry1598 : certified 375628778781333 367568559513600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1599 : certified 11644492142221323 11406111862406400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1600 : certified 12117057380043 11486517484800 [31, 37] := branch (tc entry1598 (tc entry1599 (ce (by decide))))

private lemma entry1601 : certified 8639461911970659 8469392225459200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1602 : certified 278692319740989 264668507045600 [31, 37] := branch (tc entry1601 (ce (by decide)))

private lemma entry1603 : certified 526828581741 478604895200 [23, 31, 37] := branch (tc entry1600 (tc entry1602 (ce (by decide))))

private lemma entry1604 : certified 6385689239282661 6249862803456000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1605 : certified 205989975460731 195308212608000 [31, 37] := branch (tc entry1604 (ce (by decide)))

private lemma entry1606 : certified 8956085889597 8137842192000 [23, 31, 37] := branch (tc entry1605 (ce (by decide)))

private lemma entry1607 : certified 1822936269 1558973600 [17, 23, 31, 37] := branch (tc entry1597 (tc entry1603 (tc entry1606 (ce (by decide)))))

private lemma entry1608 : certified 243053915682039 237063772569600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1609 : certified 7534671386143209 7356385192550400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1610 : certified 7840448892969 7408242892800 [31, 37] := branch (tc entry1608 (tc entry1609 (ce (by decide))))

private lemma entry1611 : certified 5590240060686897 5462344426291200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1612 : certified 180330324538287 170698263321600 [31, 37] := branch (tc entry1611 (ce (by decide)))

private lemma entry1613 : certified 340889082303 308676787200 [23, 31, 37] := branch (tc entry1610 (tc entry1612 (ce (by decide))))

private lemma entry1614 : certified 4131916566594663 4043254343270400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1615 : certified 133287631180473 126351698227200 [31, 37] := branch (tc entry1614 (ce (by decide)))

private lemma entry1616 : certified 5795114399151 5264654092800 [23, 31, 37] := branch (tc entry1615 (ce (by decide)))

private lemma entry1617 : certified 20052298959 17148710400 [17, 23, 31, 37] := branch (tc entry1613 (tc entry1616 (ce (by decide))))

private lemma entry1618 : certified 2673593072502429 2607701509324800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1619 : certified 86244937822659 81490672166400 [31, 37] := branch (tc entry1618 (ce (by decide)))

private lemma entry1620 : certified 3749779905333 3395444673600 [23, 31, 37] := branch (tc entry1619 (ce (by decide)))

private lemma entry1621 : certified 220575288549 188635815200 [17, 23, 31, 37] := branch (tc entry1620 (ce (by decide)))

private lemma entry1622 : certified 1029 800 [11, 17, 23, 31, 37] := branch (tc entry1391 (tc entry1469 (tc entry1525 (tc entry1563 (tc entry1588 (tc entry1607 (tc entry1617 (tc entry1621 (ce (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1623 : safe 35534178141 35313573888 1 41 48 :=
  scan_sound 35534178141 35313573888 1 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1624 : safe 35534178141 35313573888 1 137 48 :=
  scan_sound 35534178141 35313573888 1 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(1849426710677,0),(3,0),(21,0),(13,0),(3,0),(2036735173435,0),(5,0),(3,0),(223697975077,0),(21,0),(3,0),(5,0),(11,0),(3,0),(1898039237089,0),(731746621343,0),(3,0),(33,0),(1047085291817,0),(3,0),(7,0),(5,0),(3,0),(11,0),(1817655448133,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(2612566099669,0),(69,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1625 : safe 35534178141 35313573888 1 233 45 :=
  scan_sound 35534178141 35313573888 1 233 [(2593485927559,0),(5,0),(3,0),(2564134334737,0),(33,0),(3,0),(5,0),(13,0),(3,0),(21,0),(11,0),(3,0),(2553280835551,0),(7,0),(3,0),(33,0),(5,0),(3,0),(2980504558747,0),(51,0),(3,0),(5,0),(1569167344931,0),(3,0),(902808041143,0),(119529146765,0),(3,0),(7,0),(17,0),(3,0),(147,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(231,0),(3,0),(2843469009817,0),(3377003956439,0),(3,0),(3398335109707,0),(11,0),(3,0)] (by decide)
private lemma entry1626 : barrier 35534178141 35313573888 1 := block (n:=141) (join entry1623 (join entry1624 entry1625)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1627 : safe 35534178141 35313573888 2 41 48 :=
  scan_sound 35534178141 35313573888 2 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1628 : safe 35534178141 35313573888 2 137 48 :=
  scan_sound 35534178141 35313573888 2 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(21,0),(3,0),(79864508659919,0),(13,0),(3,0),(54101281581191,0),(5,0),(3,0),(21,0),(173587244592023,0),(3,0),(5,0),(11,0),(3,0),(651,0),(21,0),(3,0),(97489650754871,0),(93688150943375,0),(3,0),(7,0),(5,0),(3,0),(11,0),(3441,0),(3,0),(5,0),(7,0),(3,0),(13,0),(350544758974751,0),(3,0),(160501175762663,0),(557857717151351,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1629 : safe 35534178141 35313573888 2 233 45 :=
  scan_sound 35534178141 35313573888 2 233 [(21,0),(5,0),(3,0),(162621215780351,0),(316563070429631,0),(3,0),(5,0),(13,0),(3,0),(481052841163703,0),(11,0),(3,0),(578226561593567,0),(7,0),(3,0),(147,0),(5,0),(3,0),(111,0),(731168337806783,0),(3,0),(5,0),(21,0),(3,0),(9007043141711,0),(370333622162039,0),(3,0),(7,0),(17,0),(3,0),(20628243693815,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(604123148158919,0),(3,0),(282203772574127,0),(933143322118799,0),(3,0),(21,0),(11,0),(3,0)] (by decide)
private lemma entry1630 : barrier 35534178141 35313573888 2 := block (n:=141) (join entry1627 (join entry1628 entry1629)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1631 : safe 35534178141 35313573888 3 41 48 :=
  scan_sound 35534178141 35313573888 3 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1632 : safe 35534178141 35313573888 3 137 48 :=
  scan_sound 35534178141 35313573888 3 137 [(0,0),(0,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(40811194810654829,0),(3,0),(21,0),(13,0),(3,0),(52311023888765059,0),(5,0),(3,0),(111,0),(21,0),(3,0),(5,0),(11,0),(3,0),(1887,0),(10933785950533919,0),(3,0),(33,0),(29085119053108217,0),(3,0),(7,0),(5,0),(3,0),(11,0),(49435176065088509,0),(3,0),(5,0),(7,0),(3,0),(13,0),(21,0),(3,0),(81659397046041901,0),(69,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1633 : safe 35534178141 35313573888 3 233 45 :=
  scan_sound 35534178141 35313573888 3 233 [(146826305597601559,0),(5,0),(3,0),(110154795696489457,0),(33,0),(3,0),(5,0),(13,0),(3,0),(357,0),(11,0),(3,0),(97000623121560031,0),(7,0),(3,0),(33,0),(5,0),(3,0),(127186646459837347,0),(51,0),(3,0),(5,0),(23670390591864251,0),(3,0),(14630642264904103,0),(179628820659635669,0),(3,0),(7,0),(17,0),(3,0),(2499,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(231,0),(3,0),(267432465905379145,0),(62151982801449479,0),(3,0),(270043500121911091,0),(11,0),(3,0)] (by decide)
private lemma entry1634 : barrier 35534178141 35313573888 3 := block (n:=141) (join entry1631 (join entry1632 entry1633)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1635 : safe 35534178141 35313573888 4 41 41 :=
  scan_sound 35534178141 35313573888 4 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma entry1636 : barrier 35534178141 35313573888 4 := block (n:=41) entry1635 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1637 : safe 35534178141 35313573888 5 41 8 :=
  scan_sound 35534178141 35313573888 5 41 [(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0)] (by decide)
private lemma entry1638 : barrier 35534178141 35313573888 5 := block (n:=8) entry1637 (by decide)
private lemma entry1639 : barrier 35534178141 35313573888 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry1640 : barrier 35534178141 35313573888 7 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry1641 : certified 35534178141 35313573888 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry1626
  · exact entry1630
  · exact entry1634
  · exact entry1636
  · exact entry1638
  · exact entry1639
  · exact entry1640

private lemma entry1642 : certified 960383193 929304576 [37] := branch (tc entry1641 (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 13649523382007 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry1643 : certified 29771878983 28837482624 [37] := branch (tc (fun _=>quick 250850532161 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 374813197495337 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry1644 : certified 922928248473 893991002112 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))))

private lemma entry1645 : certified 28610775702663 27713750106240 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry1646 : certified 886934046782553 859126282334208 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry1647 : certified 30980103 29040768 [31, 37] := branch (tc entry1642 (tc entry1643 (tc entry1644 (tc entry1645 (tc entry1646 (ce (by decide)))))))

private lemma entry1648 : certified 22088813439 21412726272 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry1649 : certified 684753216609 664463662128 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry1650 : certified 21227349714879 20599042673664 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 5439 0 (by decide)) (ce (by decide))))

private lemma entry1651 : certified 658047841161249 638570992031280 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry1652 : certified 712542369 669147696 [31, 37] := branch (tc entry1648 (tc entry1649 (tc entry1650 (tc entry1651 (ce (by decide))))))

private lemma entry1653 : certified 508042709097 492531425280 [37] := branch (tc (fun _=>quick 677826793967 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 2382576113205383 0 (by decide)) (ce (by decide)))))

private lemma entry1654 : certified 15749323982007 15283865790720 [37] := branch (tc (fun _=>quick 142525307412017 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1655 : certified 488229043442217 473815231119360 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry1656 : certified 15135100346708727 14688287556307200 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1657 : certified 16388474487 15391607040 [31, 37] := branch (tc entry1653 (tc entry1654 (tc entry1655 (tc entry1656 (ce (by decide))))))

private lemma entry1658 : certified 11684982309231 11328261502464 [37] := branch (tc (fun _=>quick 22425996088297 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 119108077483614481 0 (by decide)) (ce (by decide)))))

private lemma entry1659 : certified 362234451586161 351530114748336 [37] := branch (tc (fun _=>quick 2280817730521303 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1660 : certified 11229267999170991 10897787565370368 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry1661 : certified 376934913201 354008171952 [31, 37] := branch (tc entry1658 (tc entry1659 (tc entry1660 (ce (by decide)))))

private lemma entry1662 : certified 268754593112313 260550053277696 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry1663 : certified 8331392386481703 8085193840773504 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1664 : certified 8669503003623 8142189164928 [31, 37] := branch (tc entry1662 (tc entry1663 (ce (by decide))))

private lemma entry1665 : certified 6181355641583199 5992651264108032 [37] := branch (tc (fun _=>quick 27757199229006937 0 (by decide)) (ce (by decide)))

private lemma entry1666 : certified 199398569083329 187270352003376 [31, 37] := branch (tc entry1665 (ce (by decide)))

private lemma entry1667 : certified 1346961 1210032 [23, 31, 37] := branch (tc entry1647 (tc entry1652 (tc entry1657 (tc entry1661 (tc entry1664 (tc entry1666 (ce (by decide))))))))

private lemma entry1668 : certified 16326514281 15849805824 [37] := branch (tc (fun _=>quick 75566837743 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 179512293101191 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry1669 : certified 506121942711 491839286976 [37] := branch (tc (fun _=>quick 470752534321 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 8213669012854681 0 (by decide)) (ce (by decide)))))

private lemma entry1670 : certified 15689780224041 15247513202688 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry1671 : certified 486383186945271 472673404589760 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1672 : certified 15077878795303401 14652876037588992 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry1673 : certified 526661751 495306432 [31, 37] := branch (tc entry1668 (tc entry1669 (tc entry1670 (tc entry1671 (tc entry1672 (ce (by decide)))))))

private lemma entry1674 : certified 375509828463 365205942528 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry1675 : certified 11640804682353 11332796904072 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1676 : certified 360864945152943 351328116711936 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1677 : certified 11186813299741233 10891183030755720 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry1678 : certified 12113220273 11412685704 [31, 37] := branch (tc entry1674 (tc entry1675 (tc entry1676 (tc entry1677 (ce (by decide))))))

private lemma entry1679 : certified 8636726054649 8400397086720 [37] := branch (tc (fun _=>quick 3159237857791 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 1732251320389399 0 (by decide)) (ce (by decide)))))

private lemma entry1680 : certified 267738507694119 260674822097280 [37] := branch (tc (fun _=>quick 992178645069601 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1681 : certified 8299893738517689 8081181997424640 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry1682 : certified 278604066279 262512408960 [31, 37] := branch (tc entry1679 (tc entry1680 (tc entry1681 (ce (by decide)))))

private lemma entry1683 : certified 198644699256927 193209793403136 [37] := branch (tc (fun _=>quick 2258259327908953 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1684 : certified 6157985676964737 5995541401541064 [37] := branch (tc (fun _=>quick 68190855480621911 0 (by decide)) (ce (by decide)))

private lemma entry1685 : certified 6407893524417 6037806043848 [31, 37] := branch (tc entry1683 (tc entry1684 (ce (by decide))))

private lemma entry1686 : certified 4568828082909321 4443825908680704 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1687 : certified 147381551061591 138869559646272 [31, 37] := branch (tc entry1686 (ce (by decide)))

private lemma entry1688 : certified 22898337 20637768 [23, 31, 37] := branch (tc entry1673 (tc entry1678 (tc entry1682 (tc entry1685 (tc entry1687 (ce (by decide)))))))

private lemma entry1689 : certified 277550742777 269498327040 [37] := branch (tc (fun _=>quick 2957937020927 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 2856787055811863 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry1690 : certified 8604073026087 8362869960960 [37] := branch (tc (fun _=>quick 23216671307297 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 72670489882609673 0 (by decide)) (ce (by decide)))))

private lemma entry1691 : certified 266726263808697 259257390612480 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry1692 : certified 8268514178069607 8036987530809600 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1693 : certified 8953249767 8421822720 [31, 37] := branch (tc entry1689 (tc entry1690 (tc entry1691 (tc entry1692 (ce (by decide))))))

private lemma entry1694 : certified 6383667083871 6209690618880 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry1695 : certified 197893679600001 192694462017120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1696 : certified 6134704067600031 5973722375362560 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1697 : certified 205924744641 194052831840 [31, 37] := branch (tc entry1694 (tc entry1695 (tc entry1696 (ce (by decide)))))

private lemma entry1698 : certified 146824342929033 142834113331200 [37] := branch (tc (fun _=>quick 971042536579343 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1699 : certified 4551554630800023 4432321079308800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1700 : certified 4736269126743 4463566041600 [31, 37] := branch (tc entry1698 (tc entry1699 (ce (by decide))))

private lemma entry1701 : certified 3376959887367759 3285195835714560 [37] := branch (tc (fun _=>quick 24124492426174921 0 (by decide)) (ce (by decide)))

private lemma entry1702 : certified 108934189915089 102662369866080 [31, 37] := branch (tc entry1701 (ce (by decide)))

private lemma entry1703 : certified 389271729 350909280 [23, 31, 37] := branch (tc entry1693 (tc entry1697 (tc entry1700 (tc entry1702 (ce (by decide))))))

private lemma entry1704 : certified 4718362627209 4581523187712 [37] := branch (tc (fun _=>quick 14377746587407 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 69201777531310759 0 (by decide)) (ce (by decide)))))

private lemma entry1705 : certified 146269241443479 142170391418688 [37] := branch (tc (fun _=>quick 1249569294901009 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1706 : certified 4534346484747849 4407425306578944 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry1707 : certified 152205246039 143172599616 [31, 37] := branch (tc entry1704 (tc entry1705 (tc entry1706 (ce (by decide)))))

private lemma entry1708 : certified 108522340425807 105565930116864 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry1709 : certified 3364192553200017 3275842768938936 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1710 : certified 3500720658897 3298935316152 [31, 37] := branch (tc entry1708 (tc entry1709 (ce (by decide))))

private lemma entry1711 : certified 2496013829793561 2428207289487360 [37] := branch (tc (fun _=>quick 11289731743166239 0 (by decide)) (ce (by decide)))

private lemma entry1712 : certified 80516575154631 75881477796480 [31, 37] := branch (tc entry1711 (ce (by decide)))

private lemma entry1713 : certified 6617619393 5965524984 [23, 31, 37] := branch (tc entry1707 (tc entry1710 (tc entry1712 (ce (by decide)))))

private lemma entry1714 : certified 80212164662553 77885945819136 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry1715 : certified 2486577104539143 2416898256200064 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1716 : certified 2587489182663 2433935806848 [31, 37] := branch (tc entry1714 (tc entry1715 (ce (by decide))))

private lemma entry1717 : certified 1844879787238719 1794622001582592 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry1718 : certified 59512251201249 56081937549456 [31, 37] := branch (tc entry1717 (ce (by decide)))

private lemma entry1719 : certified 112499529681 101413991952 [23, 31, 37] := branch (tc entry1716 (tc entry1718 (ce (by decide))))

private lemma entry1720 : certified 1363606799263401 1324061130553344 [37] := branch (tc (fun _=>quick 7488297125284399 0 (by decide)) (ce (by decide)))

private lemma entry1721 : certified 43987316105271 41376910329792 [31, 37] := branch (tc entry1720 (ce (by decide)))

private lemma entry1722 : certified 1912492004577 1724037930408 [23, 31, 37] := branch (tc entry1721 (ce (by decide)))

private lemma entry1723 : certified 79233 67224 [17, 23, 31, 37] := branch (tc entry1667 (tc entry1688 (tc entry1703 (tc entry1713 (tc entry1719 (tc entry1722 (ce (by decide))))))))

private lemma entry1724 : certified 10564215123 10299792384 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1725 : certified 327490668813 319615432416 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1726 : certified 10152210733203 9908400273408 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1727 : certified 314718532729293 307160730344160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1728 : certified 9756274514608083 9521982962537472 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1729 : certified 340781133 321868512 [31, 37] := branch (tc entry1724 (tc entry1725 (tc entry1726 (tc entry1727 (tc entry1728 (ce (by decide)))))))

private lemma entry1730 : certified 242976947829 237324382848 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1731 : certified 7532285382699 7364472255252 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1732 : certified 233500846863669 228306056299776 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1733 : certified 7238526252773739 7077495161680020 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1734 : certified 7837966059 7416386964 [31, 37] := branch (tc entry1730 (tc entry1731 (tc entry1732 (tc entry1733 (ce (by decide))))))

private lemma entry1735 : certified 5588469800067 5458889963520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1736 : certified 173242563802077 169396179180480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1737 : certified 5370519477864387 5251452144906240 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1738 : certified 180273219357 170590311360 [31, 37] := branch (tc entry1735 (tc entry1736 (tc entry1737 (ce (by decide)))))

private lemma entry1739 : certified 128534805401541 125554898318976 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1740 : certified 3984578967447771 3896125438460724 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1741 : certified 4146284045211 3923590572468 [31, 37] := branch (tc entry1739 (tc entry1740 (ce (by decide))))

private lemma entry1742 : certified 2956300524235443 2887763090494464 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1743 : certified 95364533039853 90242596577952 [31, 37] := branch (tc entry1742 (ce (by decide)))

private lemma entry1744 : certified 14816571 13411188 [23, 31, 37] := branch (tc entry1729 (tc entry1734 (tc entry1738 (tc entry1741 (tc entry1743 (ce (by decide)))))))

private lemma entry1745 : certified 179591657091 175668681216 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1746 : certified 5567341369821 5451218763984 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1747 : certified 172587582464451 168993271329792 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1748 : certified 5350215056397981 5238796900869840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1749 : certified 5793279261 5489646288 [31, 37] := branch (tc entry1745 (tc entry1746 (tc entry1747 (tc entry1748 (ce (by decide))))))

private lemma entry1750 : certified 4130608113093 4047699196352 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1751 : certified 128048851505883 125605165686798 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1752 : certified 3969514396682373 3893886626890624 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1753 : certified 133245423003 126490599886 [31, 37] := branch (tc entry1750 (tc entry1751 (tc entry1752 (ce (by decide)))))

private lemma entry1754 : certified 95003986601139 93104401044480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1755 : certified 2945123584635309 2889145944911520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1756 : certified 3064644729069 2909512532640 [31, 37] := branch (tc entry1754 (tc entry1755 (ce (by decide))))

private lemma entry1757 : certified 2185091691826197 2141408543551424 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1758 : certified 70486828768587 66919016985982 [31, 37] := branch (tc entry1757 (ce (by decide)))

private lemma entry1759 : certified 251881707 228735262 [23, 31, 37] := branch (tc entry1749 (tc entry1753 (tc entry1756 (tc entry1758 (ce (by decide))))))

private lemma entry1760 : certified 3053058170547 2986939791360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1761 : certified 94644803286957 92688475400640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1762 : certified 2933988901895667 2873436079288320 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1763 : certified 98485747437 93341868480 [31, 37] := branch (tc entry1760 (tc entry1761 (tc entry1762 (ce (by decide)))))

private lemma entry1764 : certified 70220337922581 68824071025920 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1765 : certified 2176830475600011 2135696954023080 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1766 : certified 2265172191051 2150752219560 [31, 37] := branch (tc entry1764 (tc entry1765 (ce (by decide))))

private lemma entry1767 : certified 1615067772219363 1583078089420800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1768 : certified 52098960394173 49471190294400 [31, 37] := branch (tc entry1767 (ce (by decide)))

private lemma entry1769 : certified 4281989019 3889244520 [23, 31, 37] := branch (tc entry1763 (tc entry1766 (tc entry1768 (ce (by decide)))))

private lemma entry1770 : certified 51901988899299 50778548663808 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1771 : certified 1608961655878269 1575721838223792 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1772 : certified 1674257706429 1586829645744 [31, 37] := branch (tc entry1770 (tc entry1771 (ce (by decide))))

private lemma entry1773 : certified 1193745744683877 1170022392128576 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1774 : certified 38507927247867 36563199754018 [31, 37] := branch (tc entry1773 (ce (by decide)))

private lemma entry1775 : certified 72793813323 66117901906 [23, 31, 37] := branch (tc entry1772 (tc entry1774 (ce (by decide))))

private lemma entry1776 : certified 882333811288083 863235899495424 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1777 : certified 28462381009293 26976121859232 [31, 37] := branch (tc entry1776 (ce (by decide)))

private lemma entry1778 : certified 1237494826491 1124005077468 [23, 31, 37] := branch (tc entry1777 (ce (by decide)))

private lemma entry1779 : certified 14999674791897411 14675010863632896 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1780 : certified 483860477157981 458594089488528 [31, 37] := branch (tc entry1779 (ce (by decide)))

private lemma entry1781 : certified 21037412050347 19108087062022 [23, 31, 37] := branch (tc entry1780 (ce (by decide)))

private lemma entry1782 : certified 871563 745066 [17, 23, 31, 37] := branch (tc entry1744 (tc entry1759 (tc entry1769 (tc entry1775 (tc entry1778 (tc entry1781 (ce (by decide))))))))

private lemma entry1783 : certified 116206366353 113375158272 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1784 : certified 3602397356943 3518172880128 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1785 : certified 111674318065233 109066902257664 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1786 : certified 3461903860022223 3381077512961280 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1787 : certified 3748592463 3542973696 [31, 37] := branch (tc entry1783 (tc entry1784 (tc entry1785 (tc entry1786 (ce (by decide))))))

private lemma entry1788 : certified 2672746426119 2612352605184 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1789 : certified 82855139209689 81064566779616 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1790 : certified 2568509315500359 2513083206187008 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1791 : certified 86217626649 81636018912 [31, 37] := branch (tc entry1788 (tc entry1789 (tc entry1790 (ce (by decide)))))

private lemma entry1792 : certified 61473167800737 60088833884160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1793 : certified 1905668201822847 1864631626467840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1794 : certified 1983005412927 1877776058880 [31, 37] := branch (tc entry1792 (tc entry1793 (ce (by decide))))

private lemma entry1795 : certified 1413882859416951 1382047903300608 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1796 : certified 45609124497321 43188996978144 [31, 37] := branch (tc entry1795 (ce (by decide)))

private lemma entry1797 : certified 162982281 147623904 [23, 31, 37] := branch (tc entry1787 (tc entry1791 (tc entry1794 (tc entry1796 (ce (by decide))))))

private lemma entry1798 : certified 1975508228001 1933676310528 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1799 : certified 61240755068031 60004393011072 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1800 : certified 1898463407108961 1860196610727936 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1801 : certified 63726071871 60427384704 [31, 37] := branch (tc entry1798 (tc entry1799 (tc entry1800 (ce (by decide)))))

private lemma entry1802 : certified 45436689244023 44555124988416 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1803 : certified 1408537366564713 1382601222296784 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1804 : certified 1465699653033 1392347655888 [31, 37] := branch (tc entry1802 (tc entry1803 (ce (by decide))))

private lemma entry1805 : certified 1045043852612529 1024848444579840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1806 : certified 33711092019759 32026513893120 [31, 37] := branch (tc entry1805 (ce (by decide)))

private lemma entry1807 : certified 2770698777 2517807696 [23, 31, 37] := branch (tc entry1801 (tc entry1804 (tc entry1806 (ce (by decide)))))

private lemma entry1808 : certified 33583639876017 32878795898880 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1809 : certified 1041092836156527 1020270135237120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1810 : certified 1083343221807 1027462371840 [31, 37] := branch (tc entry1808 (tc entry1809 (ce (by decide))))

private lemma entry1811 : certified 772423717148391 757582255503360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1812 : certified 24916894101561 23674445484480 [31, 37] := branch (tc entry1811 (ce (by decide)))

private lemma entry1813 : certified 47101879209 42810932160 [23, 31, 37] := branch (tc entry1810 (tc entry1812 (ce (by decide))))

private lemma entry1814 : certified 570921877892289 558945828900864 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1815 : certified 18416834770719 17467057153152 [31, 37] := branch (tc entry1814 (ce (by decide)))

private lemma entry1816 : certified 13131203191522647 12879043474257408 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1817 : certified 423587199726537 402470108570544 [31, 37] := branch (tc entry1816 (ce (by decide)))

private lemma entry1818 : certified 800731946553 727794048048 [23, 31, 37] := branch (tc entry1815 (tc entry1817 (ce (by decide))))

private lemma entry1819 : certified 9705671924168913 9502085389934592 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1820 : certified 313086191102223 296940168435456 [31, 37] := branch (tc entry1819 (ce (by decide)))

private lemma entry1821 : certified 13612443091401 12372507018144 [23, 31, 37] := branch (tc entry1820 (ce (by decide)))

private lemma entry1822 : certified 9587193 8201328 [17, 23, 31, 37] := branch (tc entry1797 (tc entry1807 (tc entry1813 (tc entry1818 (tc entry1821 (ce (by decide)))))))

private lemma entry1823 : certified 1278270029883 1247204183040 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1824 : certified 39626370926373 38702304804960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1825 : certified 1228417498717563 1199810424084480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1826 : certified 41234517093 38975130720 [31, 37] := branch (tc entry1823 (tc entry1824 (tc entry1825 (ce (by decide)))))

private lemma entry1827 : certified 29400210687309 28737663050880 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1828 : certified 911406531306579 891765606547620 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1829 : certified 948393893139 898051970340 [31, 37] := branch (tc entry1827 (tc entry1828 (ce (by decide))))

private lemma entry1830 : certified 676204845808107 661018217011200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1831 : certified 21813059542197 20656819281600 [31, 37] := branch (tc entry1830 (ce (by decide)))

private lemma entry1832 : certified 15552711453586461 15203470958098560 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1833 : certified 501700369470531 475108467440580 [31, 37] := branch (tc entry1832 (ce (by decide)))

private lemma entry1834 : certified 1792805091 1623963780 [23, 31, 37] := branch (tc entry1826 (tc entry1829 (tc entry1831 (tc entry1833 (ce (by decide))))))

private lemma entry1835 : certified 21730590508011 21271760232960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1836 : certified 673648305748341 660089309729040 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1837 : certified 700986790581 664742507280 [31, 37] := branch (tc entry1835 (tc entry1836 (ce (by decide))))

private lemma entry1838 : certified 499803581684253 490136808701120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1839 : certified 15493911032211843 15209557845006630 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1840 : certified 16122696183363 15316775271910 [31, 37] := branch (tc entry1838 (tc entry1839 (ce (by decide))))

private lemma entry1841 : certified 11495482378737819 11274032923468800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1842 : certified 370822012217349 352313528858400 [31, 37] := branch (tc entry1841 (ce (by decide)))

private lemma entry1843 : certified 30477686547 27697604470 [23, 31, 37] := branch (tc entry1837 (tc entry1840 (tc entry1842 (ce (by decide)))))

private lemma entry1844 : certified 369420038636187 361689213081600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1845 : certified 11452021197721797 11223668393438400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1846 : certified 11916775439877 11302787908800 [31, 37] := branch (tc entry1844 (tc entry1845 (ce (by decide))))

private lemma entry1847 : certified 8496660888632301 8333922284755200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1848 : certified 274085835117171 260435071398600 [31, 37] := branch (tc entry1847 (ce (by decide)))

private lemma entry1849 : certified 518120671299 470949496200 [23, 31, 37] := branch (tc entry1846 (tc entry1848 (ce (by decide))))

private lemma entry1850 : certified 6280140656815179 6148785911508480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1851 : certified 202585182477909 192149559734640 [31, 37] := branch (tc entry1850 (ce (by decide)))

private lemma entry1852 : certified 8808051412083 8006231655610 [23, 31, 37] := branch (tc entry1851 (ce (by decide)))

private lemma entry1853 : certified 105459123 90220210 [17, 23, 31, 37] := branch (tc entry1834 (tc entry1843 (tc entry1849 (tc entry1852 (ce (by decide))))))

private lemma entry1854 : certified 14060970328713 13719323455488 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1855 : certified 435890080190103 425727755978112 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1856 : certified 13512592485893193 13197989164179456 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1857 : certified 453579688023 428728857984 [31, 37] := branch (tc entry1854 (tc entry1855 (tc entry1856 (ce (by decide)))))

private lemma entry1858 : certified 323402317560399 316116077953536 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1859 : certified 10025471844372369 9809477043995664 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1860 : certified 10432332824529 9878627436048 [31, 37] := branch (tc entry1858 (tc entry1859 (ce (by decide))))

private lemma entry1861 : certified 7438253303889177 7271241431408640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1862 : certified 239943654964167 227226294731520 [31, 37] := branch (tc entry1861 (ce (by decide)))

private lemma entry1863 : certified 19720856001 17863702416 [23, 31, 37] := branch (tc entry1857 (tc entry1860 (tc entry1862 (ce (by decide)))))

private lemma entry1864 : certified 239036495588121 233990683379712 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1865 : certified 7410131363231751 7261023393626688 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1866 : certified 7710854696391 7312208855616 [31, 37] := branch (tc entry1864 (tc entry1865 (ce (by decide))))

private lemma entry1867 : certified 5497839398526783 5391535329540864 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1868 : certified 177349658016993 168485479048152 [31, 37] := branch (tc entry1867 (ce (by decide)))

private lemma entry1869 : certified 335254552017 304675368984 [23, 31, 37] := branch (tc entry1866 (tc entry1868 (ce (by decide))))

private lemma entry1870 : certified 4063620424998057 3978603802091520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1871 : certified 131084529838647 124331368815360 [31, 37] := branch (tc entry1870 (ce (by decide)))

private lemma entry1872 : certified 5699327384289 5180473700640 [23, 31, 37] := branch (tc entry1871 (ce (by decide)))

private lemma entry1873 : certified 1160050353 992427912 [17, 23, 31, 37] := branch (tc entry1863 (tc entry1869 (tc entry1872 (ce (by decide)))))

private lemma entry1874 : certified 154670673615843 150912635452416 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1875 : certified 4794790882091133 4683007718882784 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1876 : certified 4989376568253 4716019857888 [31, 37] := branch (tc entry1874 (tc entry1875 (ce (by decide))))

private lemma entry1877 : certified 3557425493164389 3477278641882752 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1878 : certified 114755661069819 108664957558836 [31, 37] := branch (tc entry1877 (ce (by decide)))

private lemma entry1879 : certified 216929416011 196500827412 [23, 31, 37] := branch (tc entry1876 (tc entry1878 (ce (by decide))))

private lemma entry1880 : certified 2629401451469331 2573898837993984 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1881 : certified 84819401660301 80434338687312 [31, 37] := branch (tc entry1880 (ce (by decide)))

private lemma entry1882 : certified 3687800072187 3351430778638 [23, 31, 37] := branch (tc entry1881 (ce (by decide)))

private lemma entry1883 : certified 12760553883 10916712634 [17, 23, 31, 37] := branch (tc entry1879 (tc entry1882 (ce (by decide))))

private lemma entry1884 : certified 1701377409774273 1660039067418624 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1885 : certified 54883142250783 51876220856832 [31, 37] := branch (tc entry1884 (ce (by decide)))

private lemma entry1886 : certified 2386223576121 2161509202368 [23, 31, 37] := branch (tc entry1885 (ce (by decide)))

private lemma entry1887 : certified 140366092713 120083844576 [17, 23, 31, 37] := branch (tc entry1886 (ce (by decide)))

private lemma entry1888 : certified 7203 5602 [11, 17, 23, 31, 37] := branch (tc entry1723 (tc entry1782 (tc entry1822 (tc entry1853 (tc entry1873 (tc entry1883 (tc entry1887 (ce (by decide)))))))))

private lemma entry1889 : certified 6722682351 6505463808 [37] := branch (tc (fun _=>quick 27578111081 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 13034609464721 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 651 0 (by decide)) (ce (by decide)))))))

private lemma entry1890 : certified 208403152881 201872673792 [37] := branch (tc (fun _=>quick 2280914778743 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 2794826055181391 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry1891 : certified 6460497739311 6258256183296 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))))

private lemma entry1892 : certified 200275429918641 194006144977920 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry1893 : certified 6208538327477871 6014190697611264 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry1894 : certified 216860721 203295744 [31, 37] := branch (tc entry1889 (tc entry1890 (tc entry1891 (tc entry1892 (tc entry1893 (ce (by decide)))))))

private lemma entry1895 : certified 154621694073 149896728576 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))))

private lemma entry1896 : certified 4793272516263 4651482858624 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry1897 : certified 148591448004153 144200652890112 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 5439 0 (by decide)) (ce (by decide))))

private lemma entry1898 : certified 4606334888128743 4470224923866240 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry1899 : certified 4987796583 4684272768 [31, 37] := branch (tc entry1895 (tc entry1896 (tc entry1897 (tc entry1898 (ce (by decide))))))

private lemma entry1900 : certified 3556298963679 3447895818240 [37] := branch (tc (fun _=>quick 27023256884441 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 25437527220919169 0 (by decide)) (ce (by decide)))))

private lemma entry1901 : certified 110245267874049 106992517109760 [37] := branch (tc (fun _=>quick 506813355142151 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1902 : certified 3417603304095519 3316875777146880 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry1903 : certified 114719321409 107746744320 [31, 37] := branch (tc entry1900 (tc entry1901 (tc entry1902 (ce (by decide)))))

private lemma entry1904 : certified 81794876164617 79301874880512 [37] := branch (tc (fun _=>quick 507541975586959 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1905 : certified 2535641161103127 2460836304885888 [37] := branch (tc (fun _=>quick 26202991904732305 0 (by decide)) (ce (by decide)))

private lemma entry1906 : certified 2638544392407 2478183590016 [31, 37] := branch (tc entry1904 (tc entry1905 (ce (by decide))))

private lemma entry1907 : certified 1881282151786191 1823943393312768 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1908 : certified 60686521025361 56998231041024 [31, 37] := branch (tc entry1907 (ce (by decide)))

private lemma entry1909 : certified 9428727 8470656 [23, 31, 37] := branch (tc entry1894 (tc entry1899 (tc entry1903 (tc entry1906 (tc entry1908 (ce (by decide)))))))

private lemma entry1910 : certified 114285599967 110954299392 [37] := branch (tc (fun _=>quick 95065646809 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 237986424388993 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry1911 : certified 3542853598977 3443050603008 [37] := branch (tc (fun _=>quick 28596019413511 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 20164490281707103 0 (by decide)) (ce (by decide)))))

private lemma entry1912 : certified 109828461568287 106738036015104 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry1913 : certified 3404682308616897 3308882583790080 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1914 : certified 3686632257 3467321856 [31, 37] := branch (tc entry1910 (tc entry1911 (tc entry1912 (tc entry1913 (ce (by decide))))))

private lemma entry1915 : certified 2628568799241 2556571981824 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry1916 : certified 81485632776471 79333624310976 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1917 : certified 2526054616070601 2459422246514688 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry1918 : certified 84792541911 79892874432 [31, 37] := branch (tc entry1915 (tc entry1916 (tc entry1917 (ce (by decide)))))

private lemma entry1919 : certified 60457082382543 58805778677760 [37] := branch (tc (fun _=>quick 71809494650953 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1920 : certified 1874169553858833 1824816819594240 [37] := branch (tc (fun _=>quick 5410906793175703 0 (by decide)) (ce (by decide)))

private lemma entry1921 : certified 1950228463953 1837680583680 [31, 37] := branch (tc entry1919 (tc entry1920 (ce (by decide))))

private lemma entry1922 : certified 1390512894798489 1352537532684288 [37] := branch (tc (fun _=>quick 17056952741699231 0 (by decide)) (ce (by decide)))

private lemma entry1923 : certified 44855254670919 42266797896384 [31, 37] := branch (tc entry1922 (ce (by decide)))

private lemma entry1924 : certified 160288359 144471744 [23, 31, 37] := branch (tc entry1914 (tc entry1918 (tc entry1921 (tc entry1923 (ce (by decide))))))

private lemma entry1925 : certified 1942855199439 1886584504320 [37] := branch (tc (fun _=>quick 4907466162761 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 2807878916445809 0 (by decide)) (ce (by decide)))))

private lemma entry1926 : certified 60228511182609 58543075399680 [37] := branch (tc (fun _=>quick 149874253742231 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1927 : certified 1867083846660879 1814894293155840 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry1928 : certified 62672748369 58955765760 [31, 37] := branch (tc entry1925 (tc entry1926 (tc entry1927 (ce (by decide)))))

private lemma entry1929 : certified 44685669587097 43470051287040 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry1930 : certified 1385255757200007 1348930029000960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1931 : certified 1441473212487 1358439102720 [31, 37] := branch (tc entry1929 (tc entry1930 (ce (by decide))))

private lemma entry1932 : certified 1027770400503231 999889787289600 [37] := branch (tc (fun _=>quick 7609380852286649 0 (by decide)) (ce (by decide)))

private lemma entry1933 : certified 33153883887201 31246555852800 [31, 37] := branch (tc entry1932 (ce (by decide)))

private lemma entry1934 : certified 2724902103 2456490240 [23, 31, 37] := branch (tc entry1928 (tc entry1931 (tc entry1933 (ce (by decide)))))

private lemma entry1935 : certified 33028538390463 32072297988096 [37] := branch (tc (fun _=>quick 338771655595705 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1936 : certified 1023884690104353 995243496943104 [37] := branch (tc (fun _=>quick 2382079664743975 0 (by decide)) (ce (by decide)))

private lemma entry1937 : certified 1065436722273 1002259312128 [31, 37] := branch (tc entry1935 (tc entry1936 (ce (by decide))))

private lemma entry1938 : certified 759656382980649 738999199475712 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1939 : certified 24505044612279 23093724983616 [31, 37] := branch (tc entry1938 (ce (by decide)))

private lemma entry1940 : certified 46323335751 41760804672 [23, 31, 37] := branch (tc entry1937 (tc entry1939 (ce (by decide))))

private lemma entry1941 : certified 561485152637871 545229427212288 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1942 : certified 18112424278641 17038419600384 [31, 37] := branch (tc entry1941 (ce (by decide)))

private lemma entry1943 : certified 12914158510671033 12562994718683136 [37] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry1944 : certified 416585758408743 392593584958848 [31, 37] := branch (tc entry1943 (ce (by decide)))

private lemma entry1945 : certified 787496707767 709934150016 [23, 31, 37] := branch (tc entry1942 (tc entry1944 (ce (by decide))))

private lemma entry1946 : certified 9545247594843807 9268900624023552 [37] := branch (tc (fun _=>quick 60643571134245529 0 (by decide)) (ce (by decide)))

private lemma entry1947 : certified 307911212736897 289653144500736 [31, 37] := branch (tc entry1946 (ce (by decide)))

private lemma entry1948 : certified 13387444032039 12068881020864 [23, 31, 37] := branch (tc entry1947 (ce (by decide)))

private lemma entry1949 : certified 554631 470592 [17, 23, 31, 37] := branch (tc entry1909 (tc entry1924 (tc entry1934 (tc entry1940 (tc entry1945 (tc entry1948 (ce (by decide))))))))

private lemma entry1950 : certified 73949505861 72102223872 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1951 : certified 2292434681691 2237422134528 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1952 : certified 71065475132421 69362339364864 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1953 : certified 2203029729105051 2150234773505280 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1954 : certified 2385467931 2253194496 [31, 37] := branch (tc entry1950 (tc entry1951 (tc entry1952 (tc entry1953 (ce (by decide))))))

private lemma entry1955 : certified 1700838634803 1661355408384 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1956 : certified 52725997678893 51553935016416 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1957 : certified 1634505928045683 1598223902865408 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1958 : certified 54865762413 51917356512 [31, 37] := branch (tc entry1955 (tc entry1956 (tc entry1957 (ce (by decide)))))

private lemma entry1959 : certified 39119288600469 38214178652160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1960 : certified 1212697946614539 1185833731299840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1961 : certified 1261912535499 1194193082880 [31, 37] := branch (tc entry1959 (tc entry1960 (ce (by decide))))

private lemma entry1962 : certified 899743637810787 878929113259008 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1963 : certified 29023988316477 27466534789344 [31, 37] := branch (tc entry1962 (ce (by decide)))

private lemma entry1964 : certified 103715997 93883104 [23, 31, 37] := branch (tc entry1954 (tc entry1958 (tc entry1961 (tc entry1963 (ce (by decide))))))

private lemma entry1965 : certified 1257141599637 1229743484928 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1966 : certified 38971389588747 38160477516672 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1967 : certified 1208113077251157 1183013232500736 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1968 : certified 40552954827 38429483904 [31, 37] := branch (tc entry1965 (tc entry1966 (tc entry1967 (ce (by decide)))))

private lemma entry1969 : certified 28914256791651 28335339465216 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1970 : certified 896341960541181 879281002779984 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1971 : certified 932717961021 885479358288 [31, 37] := branch (tc entry1969 (tc entry1970 (ce (by decide))))

private lemma entry1972 : certified 665027906207973 651764047011840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1973 : certified 21452513103483 20367626469120 [31, 37] := branch (tc entry1972 (ce (by decide)))

private lemma entry1974 : certified 15295641842783379 14990624320584192 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1975 : certified 493407801380109 468457010018256 [31, 37] := branch (tc entry1974 (ce (by decide)))

private lemma entry1976 : certified 1763171949 1601228496 [23, 31, 37] := branch (tc entry1968 (tc entry1971 (tc entry1973 (tc entry1975 (ce (by decide))))))

private lemma entry1977 : certified 21371407193829 20909644922880 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1978 : certified 662513623008699 648852419013120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1979 : certified 689400232059 653426403840 [31, 37] := branch (tc entry1977 (tc entry1978 (ce (by decide))))

private lemma entry1980 : certified 491542365458067 481793068431360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1981 : certified 15237813329200077 14950641154760640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1982 : certified 15856205337357 15056033388480 [31, 37] := branch (tc entry1980 (tc entry1981 (ce (by decide))))

private lemma entry1983 : certified 11305474405535541 11082111809126400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1984 : certified 364692722759211 346315994035200 [31, 37] := branch (tc entry1983 (ce (by decide)))

private lemma entry1985 : certified 29973923133 27226100160 [23, 31, 37] := branch (tc entry1979 (tc entry1982 (tc entry1984 (ce (by decide)))))

private lemma entry1986 : certified 363313922295093 355467969368064 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1987 : certified 11262731591147883 11030615424452736 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1988 : certified 11719803945003 11108374042752 [31, 37] := branch (tc entry1986 (tc entry1987 (ce (by decide))))

private lemma entry1989 : certified 8356220212787139 8190574460855808 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1990 : certified 269555490735069 255955451901744 [31, 37] := branch (tc entry1989 (ce (by decide)))

private lemma entry1991 : certified 509556693261 462848918448 [23, 31, 37] := branch (tc entry1988 (tc entry1990 (ce (by decide))))

private lemma entry1992 : certified 6176336679016581 6042959484936192 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1993 : certified 199236667065051 188842483904256 [31, 37] := branch (tc entry1992 (ce (by decide)))

private lemma entry1994 : certified 8662463785437 7868436829344 [23, 31, 37] := branch (tc entry1993 (ce (by decide)))

private lemma entry1995 : certified 6100941 5215728 [17, 23, 31, 37] := branch (tc entry1964 (tc entry1976 (tc entry1985 (tc entry1991 (tc entry1994 (ce (by decide)))))))

private lemma entry1996 : certified 813444564471 793666584576 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1997 : certified 25216781498601 24628466202624 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1998 : certified 781720226456631 763507254362112 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1999 : certified 26240147241 24802080768 [31, 37] := branch (tc entry1996 (tc entry1997 (tc entry1998 (ce (by decide)))))

private lemma entry2000 : certified 18709224982833 18287400886272 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2001 : certified 579985974467823 567480908752128 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2002 : certified 603523386543 571481277696 [31, 37] := branch (tc entry2000 (tc entry2001 (ce (by decide))))

private lemma entry2003 : certified 430312174605159 420643289825280 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2004 : certified 13339677412759929 13053087087390720 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2005 : certified 13881037890489 13145102807040 [31, 37] := branch (tc entry2003 (tc entry2004 (ce (by decide))))

private lemma entry2006 : certified 9897180015918657 9674828735422464 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2007 : certified 319263871481247 302338397981952 [31, 37] := branch (tc entry2006 (ce (by decide)))

private lemma entry2008 : certified 1140875967 1033420032 [23, 31, 37] := branch (tc entry1999 (tc entry2002 (tc entry2005 (tc entry2007 (ce (by decide))))))

private lemma entry2009 : certified 13828557596007 13536424525824 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2010 : certified 428685285476217 420052173566976 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2011 : certified 13289243849762727 13022040393842688 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2012 : certified 446082503097 423013266432 [31, 37] := branch (tc entry2009 (tc entry2010 (tc entry2011 (ce (by decide)))))

private lemma entry2013 : certified 318056824708161 311901781782528 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2014 : certified 9859761565952991 9678702165939072 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2015 : certified 10259897571231 9746930680704 [31, 37] := branch (tc entry2013 (tc entry2014 (ce (by decide))))

private lemma entry2016 : certified 7315306968287703 7174304998686720 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2017 : certified 235977644138313 224197031208960 [31, 37] := branch (tc entry2016 (ce (by decide)))

private lemma entry2018 : certified 19394891439 17625552768 [23, 31, 37] := branch (tc entry2012 (tc entry2015 (tc entry2017 (ce (by decide)))))

private lemma entry2019 : certified 235085479132119 230163309527040 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2020 : certified 7287649853095689 7142255198760960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2021 : certified 7583402552649 7192603422720 [31, 37] := branch (tc entry2019 (tc entry2020 (ce (by decide))))

private lemma entry2022 : certified 5406966020038737 5303346257018880 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2023 : certified 174418258710927 165729570531840 [31, 37] := branch (tc entry2022 (ce (by decide)))

private lemma entry2024 : certified 329713154463 299691809280 [23, 31, 37] := branch (tc entry2021 (tc entry2023 (ce (by decide))))

private lemma entry2025 : certified 3996453145246023 3912820354547712 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2026 : certified 128917843395033 122275636079616 [31, 37] := branch (tc entry2025 (ce (by decide)))

private lemma entry2027 : certified 5605123625871 5094818169984 [23, 31, 37] := branch (tc entry2026 (ce (by decide)))

private lemma entry2028 : certified 67110351 57412224 [17, 23, 31, 37] := branch (tc entry2008 (tc entry2018 (tc entry2024 (tc entry2027 (ce (by decide))))))

private lemma entry2029 : certified 8947890209181 8730874552320 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry2030 : certified 277384596484611 270929950951680 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2031 : certified 8598922491022941 8399101319331840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2032 : certified 288641619651 272839829760 [31, 37] := branch (tc entry2029 (tc entry2030 (tc entry2031 (ce (by decide)))))

private lemma entry2033 : certified 205801474811163 201173901143040 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2034 : certified 6379845719146053 6242677619844960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2035 : certified 6638757251973 6286684410720 [31, 37] := branch (tc entry2033 (tc entry2034 (ce (by decide))))

private lemma entry2036 : certified 4733433920656749 4627363512729600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2037 : certified 152691416795379 144605109772800 [31, 37] := branch (tc entry2036 (ce (by decide)))

private lemma entry2038 : certified 12549635637 11368326240 [23, 31, 37] := branch (tc entry2032 (tc entry2035 (tc entry2037 (ce (by decide)))))

private lemma entry2039 : certified 152114133556077 148909915975680 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2040 : certified 4715538140238387 4620860830120320 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2041 : certified 4906907534067 4653434874240 [31, 37] := branch (tc entry2039 (tc entry2040 (ce (by decide))))

private lemma entry2042 : certified 3498625071789771 3431132647272960 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2043 : certified 112858873283541 107222895227280 [31, 37] := branch (tc entry2042 (ce (by decide)))

private lemma entry2044 : certified 213343805829 193893119760 [23, 31, 37] := branch (tc entry2041 (tc entry2043 (ce (by decide))))

private lemma entry2045 : certified 2585940270453309 2531953620172800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2046 : certified 83417428079139 79123550630400 [31, 37] := branch (tc entry2045 (ce (by decide)))

private lemma entry2047 : certified 3626844699093 3296814609600 [23, 31, 37] := branch (tc entry2046 (ce (by decide)))

private lemma entry2048 : certified 738213861 631573680 [17, 23, 31, 37] := branch (tc entry2038 (tc entry2044 (tc entry2047 (ce (by decide)))))

private lemma entry2049 : certified 98426792300991 96040162197504 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2050 : certified 3051230561330721 2980246283191296 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2051 : certified 3175057816161 3001255068672 [31, 37] := branch (tc entry2049 (tc entry2050 (ce (by decide))))

private lemma entry2052 : certified 2263816222922793 2212925403967488 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2053 : certified 73026329771703 69153918873984 [31, 37] := branch (tc entry2052 (ce (by decide)))

private lemma entry2054 : certified 138045992007 125052294528 [23, 31, 37] := branch (tc entry2051 (tc entry2053 (ce (by decide))))

private lemma entry2055 : certified 1673255469116847 1638018321924096 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2056 : certified 53975982874737 51188072560128 [31, 37] := branch (tc entry2055 (ce (by decide)))

private lemma entry2057 : certified 2346781864119 2132836356672 [23, 31, 37] := branch (tc entry2056 (ce (by decide)))

private lemma entry2058 : certified 8120352471 6947349696 [17, 23, 31, 37] := branch (tc entry2054 (tc entry2057 (ce (by decide))))

private lemma entry2059 : certified 1082694715310901 1056442326294528 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2060 : certified 34925635977771 33013822696704 [31, 37] := branch (tc entry2059 (ce (by decide)))

private lemma entry2061 : certified 1518505912077 1375575945696 [23, 31, 37] := branch (tc entry2060 (ce (by decide)))

private lemma entry2062 : certified 89323877181 76420885872 [17, 23, 31, 37] := branch (tc entry2061 (ce (by decide)))

private lemma entry2063 : certified 11909641868419911 11620866131361792 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2064 : certified 384181995755481 363152066605056 [31, 37] := branch (tc entry2063 (ce (by decide)))

private lemma entry2065 : certified 16703565032847 15131336108544 [23, 31, 37] := branch (tc entry2064 (ce (by decide)))

private lemma entry2066 : certified 982562648991 840629783808 [17, 23, 31, 37] := branch (tc entry2065 (ce (by decide)))

private lemma entry2067 : certified 50421 39216 [11, 17, 23, 31, 37] := branch (tc entry1949 (tc entry1995 (tc entry2028 (tc entry2048 (tc entry2058 (tc entry2062 (tc entry2066 (ce (by decide)))))))))

private lemma entry2068 : certified 47058776457 45538578432 [37] := branch (tc (fun _=>quick 42746178575 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 56279571392423 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry2069 : certified 1458822070167 1413119011968 [37] := branch (tc (fun _=>quick 9125284049681 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 14018328248211833 0 (by decide)) (ce (by decide)))))

private lemma entry2070 : certified 45223484175177 43808112451584 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry2071 : certified 1401928009430487 1358052909079680 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry2072 : certified 1518025047 1423080576 [31, 37] := branch (tc entry2068 (tc entry2069 (tc entry2070 (tc entry2071 (ce (by decide))))))

private lemma entry2073 : certified 1082351858511 1049284744704 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry2074 : certified 33552907613841 32560617234096 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry2075 : certified 1040140136029071 1009411924405248 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry2076 : certified 34914576081 32790148272 [31, 37] := branch (tc entry2073 (tc entry2074 (tc entry2075 (ce (by decide)))))

private lemma entry2077 : certified 24894092745753 24135446568960 [37] := branch (tc (fun _=>quick 127741618342943 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry2078 : certified 771716875118343 748953076343040 [37] := branch (tc (fun _=>quick 9051595052033 0 (by decide)) (ce (by decide)))

private lemma entry2079 : certified 803035249863 754232705280 [31, 37] := branch (tc entry2077 (tc entry2078 (ce (by decide))))

private lemma entry2080 : certified 572564133152319 555117168526848 [37] := branch (tc (fun _=>quick 6881123760224569 0 (by decide)) (ce (by decide)))

private lemma entry2081 : certified 18469810746849 17347411516464 [31, 37] := branch (tc entry2080 (ce (by decide)))

private lemma entry2082 : certified 13168975062503337 12767696773558272 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry2083 : certified 424805647177527 398990524173696 [31, 37] := branch (tc entry2082 (ce (by decide)))

private lemma entry2084 : certified 66001089 59295024 [23, 31, 37] := branch (tc entry2072 (tc entry2076 (tc entry2079 (tc entry2081 (tc entry2083 (ce (by decide)))))))

private lemma entry2085 : certified 799999199769 776685754368 [37] := branch (tc (fun _=>quick 388947515935 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 9424284046992439 0 (by decide)) (ce (by decide)))))

private lemma entry2086 : certified 24799975192839 24101529815232 [37] := branch (tc (fun _=>quick 15979493754625 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry2087 : certified 768799230978009 747171695702016 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry2088 : certified 25806425799 24271429824 [31, 37] := branch (tc entry2085 (tc entry2086 (tc entry2087 (ce (by decide)))))

private lemma entry2089 : certified 18399981594687 17896134256896 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry2090 : certified 570399429435297 555339416159304 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry2091 : certified 593547793377 559254195528 [31, 37] := branch (tc entry2089 (tc entry2090 (ce (by decide))))

private lemma entry2092 : certified 423199576677801 411643449815040 [37] := branch (tc (fun _=>quick 2274405796796719 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry2093 : certified 13119186877011831 12773810802072960 [37] := branch (tc (fun _=>quick 134116979411778289 0 (by decide)) (ce (by decide)))

private lemma entry2094 : certified 13651599247671 12863857806720 [31, 37] := branch (tc entry2092 (tc entry2093 (ce (by decide))))

private lemma entry2095 : certified 9733590263589423 9467831707652352 [37] := branch (tc (fun _=>quick 46913673582558889 0 (by decide)) (ce (by decide)))

private lemma entry2096 : certified 313986782696433 295869740864136 [31, 37] := branch (tc entry2095 (ce (by decide)))

private lemma entry2097 : certified 1122018513 1011309576 [23, 31, 37] := branch (tc entry2088 (tc entry2091 (tc entry2094 (tc entry2096 (ce (by decide))))))

private lemma entry2098 : certified 13599986396073 13206187745280 [37] := branch (tc (fun _=>quick 163208837281583 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry2099 : certified 421599578278263 409804513470720 [37] := branch (tc (fun _=>quick 4711318204636913 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry2100 : certified 13069586926626153 12704352610959360 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry2101 : certified 438709238583 412693367040 [31, 37] := branch (tc entry2098 (tc entry2099 (tc entry2100 (ce (by decide)))))

private lemma entry2102 : certified 312799687109679 304292575964160 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry2103 : certified 9696790300400049 9442578997887840 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2104 : certified 10090312487409 9509142998880 [31, 37] := branch (tc entry2102 (tc entry2103 (ce (by decide))))

private lemma entry2105 : certified 7194392803522617 6999279504998400 [37] := branch (tc (fun _=>quick 21229167948326207 0 (by decide)) (ce (by decide)))

private lemma entry2106 : certified 232077187210407 218727484531200 [31, 37] := branch (tc entry2105 (ce (by decide)))

private lemma entry2107 : certified 19074314721 17195556960 [23, 31, 37] := branch (tc entry2101 (tc entry2104 (tc entry2106 (ce (by decide)))))

private lemma entry2108 : certified 231199768733241 224507721590784 [37] := branch (tc (fun _=>quick 2753082793222975 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry2109 : certified 7167192830730471 6966755235614016 [37] := branch (tc (fun _=>quick 81250764538952929 0 (by decide)) (ce (by decide)))

private lemma entry2110 : certified 7458057055911 7015866299712 [31, 37] := branch (tc entry2108 (tc entry2109 (ce (by decide))))

private lemma entry2111 : certified 5317594680864543 5173032084987648 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry2112 : certified 171535312285953 161657252655864 [31, 37] := branch (tc entry2111 (ce (by decide)))

private lemma entry2113 : certified 324263350257 292327762488 [23, 31, 37] := branch (tc entry2110 (tc entry2112 (ce (by decide))))

private lemma entry2114 : certified 3930396068465097 3816633796964352 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry2115 : certified 126786969950487 119269806155136 [31, 37] := branch (tc entry2114 (ce (by decide)))

private lemma entry2116 : certified 5512476954369 4969575256464 [23, 31, 37] := branch (tc entry2115 (ce (by decide)))

private lemma entry2117 : certified 3882417 3294168 [17, 23, 31, 37] := branch (tc entry2084 (tc entry2097 (tc entry2107 (tc entry2113 (tc entry2116 (ce (by decide)))))))

private lemma entry2118 : certified 517646541027 504719244288 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry2119 : certified 16047042771837 15662069049312 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2120 : certified 497458325926947 485539913005056 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2121 : certified 15421208103735357 15051753075633120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2122 : certified 16698275517 15772476384 [31, 37] := branch (tc entry2118 (tc entry2119 (tc entry2120 (tc entry2121 (ce (by decide))))))

private lemma entry2123 : certified 11905870443621 11629572587136 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2124 : certified 369081983752251 360880174344564 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2125 : certified 11441541496319781 11187648828824832 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2126 : certified 384060336891 363424143348 [31, 37] := branch (tc entry2123 (tc entry2124 (tc entry2125 (ce (by decide)))))

private lemma entry2127 : certified 273835020203283 267501199472640 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2128 : certified 8488885626301773 8300896596135360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2129 : certified 8833387748493 8359412483520 [31, 37] := branch (tc entry2127 (tc entry2128 (ce (by decide))))

private lemma entry2130 : certified 6298205464675509 6152548617839232 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2131 : certified 203167918215339 192267144307476 [31, 37] := branch (tc entry2130 (ce (by decide)))

private lemma entry2132 : certified 726011979 657186516 [23, 31, 37] := branch (tc entry2122 (tc entry2126 (tc entry2129 (tc entry2131 (ce (by decide))))))

private lemma entry2133 : certified 8799991197459 8608267110912 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry2134 : certified 272799727121229 267125288785488 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2135 : certified 8456791540758099 8281152960697344 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2136 : certified 283870683789 269008347216 [31, 37] := branch (tc entry2133 (tc entry2134 (tc entry2135 (ce (by decide)))))

private lemma entry2137 : certified 202399797541557 198348821347264 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2138 : certified 6274393723788267 6155011862432286 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2139 : certified 6529025727147 6198400667102 [31, 37] := branch (tc entry2137 (tc entry2138 (ce (by decide))))

private lemma entry2140 : certified 4655195343455811 4562381568783360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2141 : certified 150167591724381 142574424024480 [31, 37] := branch (tc entry2140 (ce (by decide)))

private lemma entry2142 : certified 12342203643 11208681134 [23, 31, 37] := branch (tc entry2136 (tc entry2139 (tc entry2141 (ce (by decide)))))

private lemma entry2143 : certified 149599850356803 146368580843520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2144 : certified 4637595361060893 4542000024300480 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2145 : certified 4825801624413 4574018151360 [31, 37] := branch (tc entry2143 (tc entry2144 (ce (by decide))))

private lemma entry2146 : certified 3440796558206469 3372576050269440 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2147 : certified 110993437361499 105393001570920 [31, 37] := branch (tc entry2146 (ce (by decide)))

private lemma entry2148 : certified 209817461931 190584089640 [23, 31, 37] := branch (tc entry2145 (tc entry2147 (ce (by decide))))

private lemma entry2149 : certified 2543197456065651 2488293914297856 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2150 : certified 82038627615021 77759184821808 [31, 37] := branch (tc entry2149 (ce (by decide)))

private lemma entry2151 : certified 3566896852827 3239966034242 [23, 31, 37] := branch (tc entry2150 (ce (by decide)))

private lemma entry2152 : certified 42706587 36510362 [17, 23, 31, 37] := branch (tc entry2132 (tc entry2142 (tc entry2148 (tc entry2151 (ce (by decide))))))

private lemma entry2153 : certified 5694111951297 5555706568704 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry2154 : certified 176517470490207 172400519460096 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2155 : certified 5472041585196417 5344589719093248 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2156 : certified 183681030687 173615830272 [31, 37] := branch (tc entry2153 (tc entry2154 (tc entry2155 (ce (by decide)))))

private lemma entry2157 : certified 130964574879831 128012738853888 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2158 : certified 4059901821274761 3972395302559712 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2159 : certified 4224663705801 4000398089184 [31, 37] := branch (tc entry2157 (tc entry2158 (ce (by decide))))

private lemma entry2160 : certified 3012185222236113 2944524481413120 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2161 : certified 97167265233423 92016390044160 [31, 37] := branch (tc entry2160 (ce (by decide)))

private lemma entry2162 : certified 7986131769 7233992928 [23, 31, 37] := branch (tc entry2156 (tc entry2159 (tc entry2161 (ce (by decide)))))

private lemma entry2163 : certified 96799903172049 94755662032896 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2164 : certified 3000796998333519 2940386637458304 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2165 : certified 3122577521679 2961114438528 [31, 37] := branch (tc entry2163 (tc entry2164 (ce (by decide))))

private lemma entry2166 : certified 2226397772957127 2183328379341312 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2167 : certified 71819282998617 68229011854416 [31, 37] := branch (tc entry2166 (ce (by decide)))

private lemma entry2168 : certified 135764240073 123379768272 [23, 31, 37] := branch (tc entry2165 (tc entry2167 (ce (by decide))))

private lemma entry2169 : certified 1645598353924833 1611154904924160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2170 : certified 53083817868543 50348590778880 [31, 37] := branch (tc entry2169 (ce (by decide)))

private lemma entry2171 : certified 2307992081241 2097857949120 [23, 31, 37] := branch (tc entry2170 (ce (by decide)))

private lemma entry2172 : certified 469772457 401888496 [17, 23, 31, 37] := branch (tc entry2162 (tc entry2168 (tc entry2171 (ce (by decide)))))

private lemma entry2173 : certified 62635231464267 61116567137280 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2174 : certified 1941692175392277 1896523473978720 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2175 : certified 2020491337557 1909892723040 [31, 37] := branch (tc entry2173 (tc entry2174 (ce (by decide))))

private lemma entry2176 : certified 1440610323678141 1408227567788160 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2177 : certified 46471300763811 44007111493380 [31, 37] := branch (tc entry2176 (ce (by decide)))

private lemma entry2178 : certified 87847449459 79578863460 [23, 31, 37] := branch (tc entry2175 (tc entry2177 (ce (by decide))))

private lemma entry2179 : certified 1064798934892539 1042377006174720 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2180 : certified 34348352738469 32574281442960 [31, 37] := branch (tc entry2179 (ce (by decide)))

private lemma entry2181 : certified 1493406640803 1357261726790 [23, 31, 37] := branch (tc entry2180 (ce (by decide)))

private lemma entry2182 : certified 5167497027 4421047970 [17, 23, 31, 37] := branch (tc entry2178 (tc entry2181 (ce (by decide))))

private lemma entry2183 : certified 688987546106937 672286033391616 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2184 : certified 22225404713127 21008938543488 [31, 37] := branch (tc entry2183 (ce (by decide)))

private lemma entry2185 : certified 15846713560459551 15490590686065152 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2186 : certified 511184308401921 484080958939536 [31, 37] := branch (tc entry2185 (ce (by decide)))

private lemma entry2187 : certified 966321944049 875372439312 [23, 31, 37] := branch (tc entry2184 (tc entry2186 (ce (by decide))))

private lemma entry2188 : certified 11712788283817929 11466211791734784 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2189 : certified 377831880123159 358319118491712 [31, 37] := branch (tc entry2188 (ce (by decide)))

private lemma entry2190 : certified 16427473048833 14929963270488 [23, 31, 37] := branch (tc entry2189 (ce (by decide)))

private lemma entry2191 : certified 56842467297 48631802184 [17, 23, 31, 37] := branch (tc entry2187 (tc entry2190 (ce (by decide))))

private lemma entry2192 : certified 7578863007176307 7395150162189312 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2193 : certified 244479451844397 231098442568416 [31, 37] := branch (tc entry2192 (ce (by decide)))

private lemma entry2194 : certified 10629541384539 9629101773684 [23, 31, 37] := branch (tc entry2193 (ce (by decide)))

private lemma entry2195 : certified 625267140267 534950098538 [17, 23, 31, 37] := branch (tc entry2194 (ce (by decide)))

private lemma entry2196 : certified 352947 274514 [11, 17, 23, 31, 37] := branch (tc entry2117 (tc entry2152 (tc entry2172 (tc entry2182 (tc entry2191 (tc entry2195 (ce (by decide))))))))

private lemma entry2197 : certified 329411435199 318770380800 [37] := branch (tc (fun _=>quick 21792113081 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 166801604522849 0 (by decide)) (ce (by decide)))))

private lemma entry2198 : certified 10211754491169 9891843379200 [37] := branch (tc (fun _=>quick 91420106400551 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 137919406488804479 0 (by decide)) (ce (by decide)))))

private lemma entry2199 : certified 316564389226239 306657106329600 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry2200 : certified 9813496066013409 9506380257792000 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry2201 : certified 10626175329 9961574400 [31, 37] := branch (tc entry2197 (tc entry2198 (tc entry2199 (tc entry2200 (ce (by decide))))))

private lemma entry2202 : certified 7576463009577 7345000857600 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))

private lemma entry2203 : certified 234870353296887 227924557862400 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry2204 : certified 7280980952203497 7065890825011200 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry2205 : certified 244402032567 229531276800 [31, 37] := branch (tc entry2202 (tc entry2203 (tc entry2204 (ce (by decide)))))

private lemma entry2206 : certified 174258649220271 168948301824000 [37] := branch (tc (fun _=>quick 1636353055726889 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry2207 : certified 5402018125828401 5242676990976000 [37] := branch (tc (fun _=>quick 52448558928763319 0 (by decide)) (ce (by decide)))

private lemma entry2208 : certified 5621246749041 5279634432000 [31, 37] := branch (tc entry2206 (tc entry2207 (ce (by decide))))

private lemma entry2209 : certified 4007948932066233 3885824224051200 [37] := branch (tc (fun _=>quick 18484010569290943 0 (by decide)) (ce (by decide)))

private lemma entry2210 : certified 129288675227943 121432007001600 [31, 37] := branch (tc entry2209 (ce (by decide)))

private lemma entry2211 : certified 462007623 415065600 [23, 31, 37] := branch (tc entry2201 (tc entry2205 (tc entry2208 (tc entry2210 (ce (by decide))))))

private lemma entry2212 : certified 5599994398383 5436805939200 [37] := branch (tc (fun _=>quick 57004926455593 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 89403270345903697 0 (by decide)) (ce (by decide)))))

private lemma entry2213 : certified 173599826349873 168710884300800 [37] := branch (tc (fun _=>quick 1079817181669303 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry2214 : certified 5381594616846063 5230207313510400 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry2215 : certified 180644980593 169900185600 [31, 37] := branch (tc entry2212 (tc entry2213 (tc entry2214 (ce (by decide)))))

private lemma entry2216 : certified 128799871162809 125273070182400 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry2217 : certified 3992796006047079 3887379959097600 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry2218 : certified 4154834553639 3914783443200 [31, 37] := branch (tc entry2216 (tc entry2217 (ce (by decide))))

private lemma entry2219 : certified 2962397036744607 2881507147776000 [37] := branch (tc (fun _=>quick 10187880443601817 0 (by decide)) (ce (by decide)))

private lemma entry2220 : certified 95561194733697 90047098368000 [31, 37] := branch (tc entry2219 (ce (by decide)))

private lemma entry2221 : certified 7854129591 7079174400 [23, 31, 37] := branch (tc entry2215 (tc entry2218 (tc entry2220 (ce (by decide)))))

private lemma entry2222 : certified 95199904772511 92443410432000 [37] := branch (tc (fun _=>quick 618992592287129 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry2223 : certified 2951197047947841 2868634579968000 [37] := branch (tc (fun _=>quick 1919219855340359 0 (by decide)) (ce (by decide)))

private lemma entry2224 : certified 3070964670081 2888856576000 [31, 37] := branch (tc entry2222 (tc entry2223 (ce (by decide))))

private lemma entry2225 : certified 2189597809767753 2130050248704000 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry2226 : certified 70632187411863 66564070272000 [31, 37] := branch (tc entry2225 (ce (by decide)))

private lemma entry2227 : certified 133520203047 120369024000 [23, 31, 37] := branch (tc entry2224 (tc entry2226 (ce (by decide))))

private lemma entry2228 : certified 1618398381132687 1571555686809600 [37] := branch (tc (fun _=>quick 12487128901788937 0 (by decide)) (ce (by decide)))

private lemma entry2229 : certified 52206399391377 49111115212800 [31, 37] := branch (tc entry2228 (ce (by decide)))

private lemma entry2230 : certified 2269843451799 2046296467200 [23, 31, 37] := branch (tc entry2229 (ce (by decide)))

private lemma entry2231 : certified 27176919 23059200 [17, 23, 31, 37] := branch (tc entry2211 (tc entry2221 (tc entry2227 (tc entry2230 (ce (by decide))))))

private lemma entry2232 : certified 3623525787189 3533038387200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry2233 : certified 112329299402859 109634597452800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2234 : certified 3482208281488629 3398782928486400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2235 : certified 116887928619 110407449600 [31, 37] := branch (tc entry2232 (tc entry2233 (tc entry2234 (ce (by decide)))))

private lemma entry2236 : certified 83341093105347 81407092838400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2237 : certified 2583573886265757 2526163849641600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2238 : certified 2688422358237 2543971651200 [31, 37] := branch (tc entry2236 (tc entry2237 (ce (by decide))))

private lemma entry2239 : certified 1916845141422981 1872510345216000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2240 : certified 61833714239451 58515948288000 [31, 37] := branch (tc entry2239 (ce (by decide)))

private lemma entry2241 : certified 5082083853 4600310400 [23, 31, 37] := branch (tc entry2235 (tc entry2238 (tc entry2240 (ce (by decide)))))

private lemma entry2242 : certified 61599938382213 60257932492800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2243 : certified 1909598089848603 1869878967667200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2244 : certified 1987094786523 1883060390400 [31, 37] := branch (tc entry2242 (tc entry2243 (ce (by decide))))

private lemma entry2245 : certified 1416798582790899 1388443194521600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2246 : certified 45703180090029 43388849828800 [31, 37] := branch (tc entry2245 (ce (by decide)))

private lemma entry2247 : certified 86395425501 78460849600 [23, 31, 37] := branch (tc entry2244 (tc entry2246 (ce (by decide))))

private lemma entry2248 : certified 1047198952497621 1024581132288000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2249 : certified 33780611370891 32018160384000 [31, 37] := branch (tc entry2248 (ce (by decide)))

private lemma entry2250 : certified 1468722233517 1334090016000 [23, 31, 37] := branch (tc entry2249 (ce (by decide)))

private lemma entry2251 : certified 298946109 255572800 [17, 23, 31, 37] := branch (tc entry2241 (tc entry2247 (tc entry2250 (ce (by decide)))))

private lemma entry2252 : certified 39858783659079 38889986457600 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2253 : certified 1235622293431449 1206804892262400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2254 : certified 1285767214809 1215312076800 [31, 37] := branch (tc entry2252 (tc entry2253 (ce (by decide))))

private lemma entry2255 : certified 916752024158817 896090104627200 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2256 : certified 29572645940607 28002815769600 [31, 37] := branch (tc entry2255 (ce (by decide)))

private lemma entry2257 : certified 55902922383 50638003200 [23, 31, 37] := branch (tc entry2254 (tc entry2256 (ce (by decide))))

private lemma entry2258 : certified 677599322204343 663290324582400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2259 : certified 21858042651753 20727822643200 [31, 37] := branch (tc entry2258 (ce (by decide)))

private lemma entry2260 : certified 15584784410699889 15283314562252800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2261 : certified 502734980990319 477603580070400 [31, 37] := branch (tc entry2260 (ce (by decide)))

private lemma entry2262 : certified 950349680511 863659276800 [23, 31, 37] := branch (tc entry2259 (tc entry2261 (ce (by decide))))

private lemma entry2263 : certified 11519188477473831 11278096072704000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2264 : certified 371586725079801 352440502272000 [31, 37] := branch (tc entry2263 (ce (by decide)))

private lemma entry2265 : certified 16155944568687 14685020928000 [23, 31, 37] := branch (tc entry2264 (ce (by decide)))

private lemma entry2266 : certified 3288407199 2813222400 [17, 23, 31, 37] := branch (tc entry2257 (tc entry2262 (tc entry2265 (ce (by decide)))))

private lemma entry2267 : certified 438446620249869 427816415232000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2268 : certified 13591845227745939 13275678135168000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2269 : certified 14143439362899 13369262976000 [31, 37] := branch (tc entry2267 (tc entry2268 (ce (by decide))))

private lemma entry2270 : certified 10084272265746987 9857603234304000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2271 : certified 325299105346677 308050101072000 [31, 37] := branch (tc entry2270 (ce (by decide)))

private lemma entry2272 : certified 614932146213 557052624000 [23, 31, 37] := branch (tc entry2269 (tc entry2271 (ce (by decide))))

private lemma entry2273 : certified 7453592544247773 7296646637568000 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2274 : certified 240438469169283 228020207424000 [31, 37] := branch (tc entry2273 (ce (by decide)))

private lemma entry2275 : certified 10453846485621 9500841976000 [23, 31, 37] := branch (tc entry2274 (ce (by decide)))

private lemma entry2276 : certified 36172479189 30947368000 [17, 23, 31, 37] := branch (tc entry2272 (tc entry2275 (ce (by decide))))

private lemma entry2277 : certified 4822912822748559 4706007131750400 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2278 : certified 155577832991889 147062722867200 [31, 37] := branch (tc entry2277 (ce (by decide)))

private lemma entry2279 : certified 6764253608343 6127613452800 [23, 31, 37] := branch (tc entry2278 (ce (by decide)))

private lemma entry2280 : certified 397897271079 340422969600 [17, 23, 31, 37] := branch (tc entry2279 (ce (by decide)))

private lemma entry2281 : certified 2470629 1921600 [11, 17, 23, 31, 37] := branch (tc entry2231 (tc entry2251 (tc entry2266 (tc entry2276 (tc entry2280 (ce (by decide)))))))

private lemma entry2282 : certified 2305880046393 2231392997376 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))))

private lemma entry2283 : certified 71482281438183 69242913949824 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry2284 : certified 2215950724583673 2146600063475712 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry2285 : certified 74383227303 69731031168 [31, 37] := branch (tc entry2282 (tc entry2283 (tc entry2284 (ce (by decide)))))

private lemma entry2286 : certified 53035241067039 51415013647872 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (tc (fun _=>quick 5439 0 (by decide)) (ce (by decide))))

private lemma entry2287 : certified 1644092473078209 1595472142260528 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry2288 : certified 1710814227969 1606719176496 [31, 37] := branch (tc entry2286 (tc entry2287 (ce (by decide))))

private lemma entry2289 : certified 1219810544541897 1182638288609280 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry2290 : certified 39348727243287 36957446519040 [31, 37] := branch (tc entry2289 (ce (by decide)))

private lemma entry2291 : certified 3234053361 2905459632 [23, 31, 37] := branch (tc entry2285 (tc entry2288 (tc entry2290 (ce (by decide)))))

private lemma entry2292 : certified 39199960788681 38057647233024 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (tc (fun _=>quick 777 0 (by decide)) (ce (by decide))))

private lemma entry2293 : certified 1215198784449111 1180976365699776 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry2294 : certified 1264514864151 1189301476032 [31, 37] := branch (tc entry2292 (tc entry2293 (ce (by decide))))

private lemma entry2295 : certified 901599098139663 876911621660928 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry2296 : certified 29083841875473 27403488176904 [31, 37] := branch (tc entry2295 (ce (by decide)))

private lemma entry2297 : certified 54978907137 49554228168 [23, 31, 37] := branch (tc entry2294 (tc entry2296 (ce (by decide))))

private lemma entry2298 : certified 666399333407577 647103969239040 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry2299 : certified 21496752690567 20221999038720 [31, 37] := branch (tc entry2298 (ce (by decide)))

private lemma entry2300 : certified 15327184668374271 14910353957882880 [37] := branch (tc (fun _=>quick 777 0 (by decide)) (ce (by decide)))

private lemma entry2301 : certified 494425311883041 465948561183840 [31, 37] := branch (tc entry2300 (ce (by decide)))

private lemma entry2302 : certified 934641421329 842583293280 [23, 31, 37] := branch (tc entry2299 (tc entry2301 (ce (by decide))))

private lemma entry2303 : certified 11328788667928809 11000891443341312 [37] := branch (tc (fun _=>quick 111 0 (by decide)) (ce (by decide)))

private lemma entry2304 : certified 365444795739639 343777857604416 [31, 37] := branch (tc entry2303 (ce (by decide)))

private lemma entry2305 : certified 15888904162593 14324077400184 [23, 31, 37] := branch (tc entry2304 (ce (by decide)))

private lemma entry2306 : certified 190238433 161414424 [17, 23, 31, 37] := branch (tc entry2291 (tc entry2297 (tc entry2302 (tc entry2305 (ce (by decide))))))

private lemma entry2307 : certified 25364680510323 24731272387584 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2308 : certified 786305095820013 767442296277216 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2309 : certified 818215500333 772852262112 [31, 37] := branch (tc entry2307 (tc entry2308 (ce (by decide))))

private lemma entry2310 : certified 583387651737429 569849734597248 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2311 : certified 18818956507659 17807804206164 [31, 37] := branch (tc entry2310 (ce (by decide)))

private lemma entry2312 : certified 13417915989960867 13107574365419520 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2313 : certified 432835999676157 409611698919360 [31, 37] := branch (tc entry2312 (ce (by decide)))

private lemma entry2314 : certified 35574586971 32202177588 [23, 31, 37] := branch (tc entry2309 (tc entry2311 (tc entry2313 (ce (by decide)))))

private lemma entry2315 : certified 431199568675491 421805590166016 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2316 : certified 13367186628940221 13089154719839184 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2317 : certified 13909663505661 13181424692688 [31, 37] := branch (tc entry2315 (tc entry2316 (ce (by decide))))

private lemma entry2318 : certified 9917590079536293 9719103806741952 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2319 : certified 319922260630203 303721993960686 [31, 37] := branch (tc entry2318 (ce (by decide)))

private lemma entry2320 : certified 604767978507 549226028862 [23, 31, 37] := branch (tc entry2317 (tc entry2319 (ce (by decide))))

private lemma entry2321 : certified 7330392667483347 7172068992399360 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2322 : certified 236464279596237 224127156012480 [31, 37] := branch (tc entry2321 (ce (by decide)))

private lemma entry2323 : certified 10281055634619 9338631500520 [23, 31, 37] := branch (tc entry2322 (ce (by decide)))

private lemma entry2324 : certified 2092622763 1789009866 [17, 23, 31, 37] := branch (tc entry2314 (tc entry2320 (tc entry2323 (ce (by decide)))))

private lemma entry2325 : certified 279011485613553 272229945679872 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2326 : certified 8649356054020143 8447635501878528 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2327 : certified 9000370503663 8507185802496 [31, 37] := branch (tc entry2325 (tc entry2326 (ce (by decide))))

private lemma entry2328 : certified 6417264169111719 6272631665040384 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2329 : certified 207008521584249 196019739532512 [31, 37] := branch (tc entry2328 (ce (by decide)))

private lemma entry2330 : certified 391320456681 354466075104 [23, 31, 37] := branch (tc entry2327 (tc entry2329 (ce (by decide))))

private lemma entry2331 : certified 4743195255430401 4643032962428928 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2332 : certified 153006298562271 145094780075904 [31, 37] := branch (tc entry2331 (ce (by decide)))

private lemma entry2333 : certified 6652447763577 6045615836496 [23, 31, 37] := branch (tc entry2332 (ce (by decide)))

private lemma entry2334 : certified 23018850393 19692559728 [17, 23, 31, 37] := branch (tc entry2330 (tc entry2333 (ce (by decide))))

private lemma entry2335 : certified 3069126341749083 2994715351895040 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2336 : certified 99004075540293 93584854746720 [31, 37] := branch (tc entry2335 (ce (by decide)))

private lemma entry2337 : certified 4304525023491 3899368947780 [23, 31, 37] := branch (tc entry2336 (ce (by decide)))

private lemma entry2338 : certified 253207354323 216631608210 [17, 23, 31, 37] := branch (tc entry2337 (ce (by decide)))

private lemma entry2339 : certified 17294403 13451202 [11, 17, 23, 31, 37] := branch (tc entry2306 (tc entry2324 (tc entry2334 (tc entry2338 (ce (by decide))))))

private lemma entry2340 : certified 16141160324751 15619751313408 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry2341 : certified 500375970067281 484700407944192 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry2342 : certified 15511655072085711 15026200763498496 [37] := branch (tc (fun _=>quick 1221 0 (by decide)) (ce (by decide)))

private lemma entry2343 : certified 520682591121 488117228544 [31, 37] := branch (tc entry2340 (tc entry2341 (tc entry2342 (ce (by decide)))))

private lemma entry2344 : certified 371246687469273 359905103179776 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 1617 0 (by decide)) (ce (by decide))))

private lemma entry2345 : certified 11508647311547463 11168305233047424 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry2346 : certified 11975699595783 11247034474368 [31, 37] := branch (tc entry2344 (tc entry2345 (ce (by decide))))

private lemma entry2347 : certified 8538673811793279 8278468196106240 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry2348 : certified 275441090703009 258702131128320 [31, 37] := branch (tc entry2347 (ce (by decide)))

private lemma entry2349 : certified 22638373527 20338217856 [23, 31, 37] := branch (tc entry2343 (tc entry2346 (tc entry2348 (ce (by decide)))))

private lemma entry2350 : certified 274399725520767 266403536289792 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry2351 : certified 8506391491143777 8266834735492608 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry2352 : certified 8851604049057 8325110509056 [31, 37] := branch (tc entry2350 (tc entry2351 (ce (by decide))))

private lemma entry2353 : certified 6311193686977641 6138381482010624 [37] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry2354 : certified 203586893128311 191824421312832 [31, 37] := branch (tc entry2353 (ce (by decide)))

private lemma entry2355 : certified 384852349959 346879604544 [23, 31, 37] := branch (tc entry2352 (tc entry2354 (ce (by decide))))

private lemma entry2356 : certified 4664795333853039 4529727880888320 [37] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry2357 : certified 150477268833969 141553996277760 [31, 37] := branch (tc entry2356 (ce (by decide)))

private lemma entry2358 : certified 6542489949303 5898083178240 [23, 31, 37] := branch (tc entry2357 (ce (by decide)))

private lemma entry2359 : certified 1331669031 1129900992 [17, 23, 31, 37] := branch (tc entry2349 (tc entry2355 (tc entry2358 (ce (by decide)))))

private lemma entry2360 : certified 177552763572261 173118910390272 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2361 : certified 5504135670740091 5372096188048128 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2362 : certified 5727508502331 5409965949696 [31, 37] := branch (tc entry2360 (tc entry2361 (ce (by decide))))

private lemma entry2363 : certified 4083713562162003 3988948226909184 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2364 : certified 131732695553613 124654632090912 [31, 37] := branch (tc entry2363 (ce (by decide)))

private lemma entry2365 : certified 249022108797 225415247904 [23, 31, 37] := branch (tc entry2362 (tc entry2364 (ce (by decide))))

private lemma entry2366 : certified 3018396980728437 2952639193878528 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2367 : certified 97367644539627 92269974808704 [31, 37] := branch (tc entry2366 (ce (by decide)))

private lemma entry2368 : certified 4233375849549 3844582283696 [23, 31, 37] := branch (tc entry2367 (ce (by decide)))

private lemma entry2369 : certified 14648359341 12523069328 [17, 23, 31, 37] := branch (tc entry2365 (tc entry2368 (ce (by decide))))

private lemma entry2370 : certified 1953080399294871 1905609660235776 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2371 : certified 63002593525641 59550301882368 [31, 37] := branch (tc entry2370 (ce (by decide)))

private lemma entry2372 : certified 2739243196767 2481262578432 [23, 31, 37] := branch (tc entry2371 (ce (by decide)))

private lemma entry2373 : certified 161131952751 137847921024 [17, 23, 31, 37] := branch (tc entry2372 (ce (by decide)))

private lemma entry2374 : certified 121060821 94158416 [11, 17, 23, 31, 37] := branch (tc entry2359 (tc entry2369 (tc entry2373 (ce (by decide)))))

private lemma entry2375 : certified 112988122273257 109338259525632 [37] := branch (tc (fun _=>quick 811053429562223 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry2376 : certified 3502631790470967 3392902865904768 [37] := branch (tc (fun _=>quick 30402947398544561 0 (by decide)) (ce (by decide)))

private lemma entry2377 : certified 3644778137847 3416820610176 [31, 37] := branch (tc entry2375 (tc entry2376 (ce (by decide))))

private lemma entry2378 : certified 2598726812284911 2519335729903104 [37] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry2379 : certified 83829897170481 78729241559472 [31, 37] := branch (tc entry2378 (ce (by decide)))

private lemma entry2380 : certified 158468614689 142367525424 [23, 31, 37] := branch (tc entry2377 (tc entry2379 (ce (by decide))))

private lemma entry2381 : certified 1920798078645369 1864824759687168 [37] := branch (tc (fun _=>quick 2451006847390591 0 (by decide)) (ce (by decide)))

private lemma entry2382 : certified 61961228343399 58275773740224 [31, 37] := branch (tc entry2381 (ce (by decide)))

private lemma entry2383 : certified 2693966449713 2428157239176 [23, 31, 37] := branch (tc entry2382 (ce (by decide)))

private lemma entry2384 : certified 9321683217 7909306968 [17, 23, 31, 37] := branch (tc entry2380 (tc entry2383 (ce (by decide))))

private lemma entry2385 : certified 1242869345005827 1211832376409088 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2386 : certified 40092559516317 37869761762784 [31, 37] := branch (tc entry2385 (ce (by decide)))

private lemma entry2387 : certified 1743154761579 1577906740116 [23, 31, 37] := branch (tc entry2386 (ce (by decide)))

private lemma entry2388 : certified 102538515387 87661485562 [17, 23, 31, 37] := branch (tc entry2387 (ce (by decide)))

private lemma entry2389 : certified 13671562795064097 13339267662127104 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2390 : certified 441018154679487 416852114441472 [31, 37] := branch (tc entry2389 (ce (by decide)))

private lemma entry2391 : certified 19174702377369 17368838101728 [23, 31, 37] := branch (tc entry2390 (ce (by decide)))

private lemma entry2392 : certified 1127923669257 964935450096 [17, 23, 31, 37] := branch (tc entry2391 (ce (by decide)))

private lemma entry2393 : certified 847425747 659108914 [11, 17, 23, 31, 37] := branch (tc entry2384 (tc entry2388 (tc entry2392 (ce (by decide)))))

private lemma entry2394 : certified 790916855912799 765367817011200 [37] := branch (tc (fun _=>quick 4805335664385881 0 (by decide)) (ce (by decide)))

private lemma entry2395 : certified 25513446964929 23917744281600 [31, 37] := branch (tc entry2394 (ce (by decide)))

private lemma entry2396 : certified 1109280302823 996572678400 [23, 31, 37] := branch (tc entry2395 (ce (by decide)))

private lemma entry2397 : certified 13445586550517583 13053773323468800 [37] := branch (tc (fun _=>quick 15711748308808393 0 (by decide)) (ce (by decide)))

private lemma entry2398 : certified 433728598403793 407930416358400 [31, 37] := branch (tc entry2397 (ce (by decide)))

private lemma entry2399 : certified 18857765147991 16997100681600 [23, 31, 37] := branch (tc entry2398 (ce (by decide)))

private lemma entry2400 : certified 65251782519 55365148800 [17, 23, 31, 37] := branch (tc entry2396 (tc entry2399 (ce (by decide))))

private lemma entry2401 : certified 8700085415040789 8482826638540800 [37] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2402 : certified 280647916614219 265088332454400 [31, 37] := branch (tc entry2401 (ce (by decide)))

private lemma entry2403 : certified 12202083331053 11045347185600 [23, 31, 37] := branch (tc entry2402 (ce (by decide)))

private lemma entry2404 : certified 717769607709 613630399200 [17, 23, 31, 37] := branch (tc entry2403 (ce (by decide)))

private lemma entry2405 : certified 5931980229 4613762400 [11, 17, 23, 31, 37] := branch (tc entry2400 (tc entry2404 (ce (by decide))))

private lemma entry2406 : certified 5536417991389593 5357574719410176 [37] := branch (tc (fun _=>quick 3091848717602207 0 (by decide)) (ce (by decide)))

private lemma entry2407 : certified 178594128754503 167424209981568 [31, 37] := branch (tc entry2406 (ce (by decide)))

private lemma entry2408 : certified 7764962119761 6976008749232 [23, 31, 37] := branch (tc entry2407 (ce (by decide)))

private lemma entry2409 : certified 456762477633 387556041624 [17, 23, 31, 37] := branch (tc entry2408 (ce (by decide)))

private lemma entry2410 : certified 41523861603 32296336802 [11, 17, 23, 31, 37] := branch (tc entry2409 (ce (by decide)))

private lemma row : certified 3 2 [7, 11, 17, 23, 31, 37] := branch (tc entry661 (tc entry1242 (tc entry1622 (tc entry1888 (tc entry2067 (tc entry2196 (tc entry2281 (tc entry2339 (tc entry2374 (tc entry2393 (tc entry2405 (tc entry2410 (ce (by decide))))))))))))))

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

private def coinsK : List ℕ := [1, 3, 7, 11, 17, 21, 23, 31, 33, 37, 51, 69, 77, 93, 111, 119, 161, 187, 217, 231, 253, 259, 341, 357, 391, 407, 483, 527, 561, 629, 651, 713, 759, 777, 851, 1023, 1147, 1173, 1221, 1309, 1581, 1771, 1887, 2139, 2387, 2553, 2737, 2849, 3441, 3689, 3927, 4301, 4403, 4991, 5313, 5797, 5957, 6919, 7161, 7843, 8029, 8211, 8547, 9361, 11067, 12121, 12617, 12903, 13209, 14467, 14973, 17391, 17871, 19499, 20757, 23529, 24087, 26381, 28083, 30107, 36363, 37851, 40579, 43401, 48433, 54901, 58497, 65527, 79143, 84847, 88319, 90321, 101269, 121737, 133331, 136493, 145299, 159137, 164703, 184667, 196581, 214489, 254541, 264957, 290191, 303807, 399993, 409479, 448477, 477411, 554001, 643467, 870573, 933317, 1113959, 1345431, 1501423, 2031337, 2799951, 3139339, 3341877, 4504269, 4933247, 6094011, 9418017, 14799741, 34532729]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 103598187 21 17 98121621 0 0 coinsK := by decide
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
    let n := 3*7^c*11^d*17^e*23^f*31^g*37^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 3*7^c*11^d*17^e*23^f*31^g*37^h
  let D := 2*geomSum 7 c*geomSum 11 d*geomSum 17 e*geomSum 23 f*geomSum 31 g*geomSum 37 h
  let m := p^a*q^b
  have em : n = 1*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 103598187 ≤ 1*N := Nat.mul_le_mul_left 1 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.le_self_pow hc.ne' 7)) (Nat.le_self_pow hd.ne' 11))
      (Nat.le_self_pow he.ne' 17)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 37))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 41^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 7 := by
    by_contra! high
    have low : 41^9 ≤ m := by
      rw [show 41^9=41^8*41 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 103598187*41^9).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 41 ≤ x) : (1*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 41) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=1) (by decide) (by decide)).mul_left
      (((((((sm (i:=3) (by decide) (by decide)).mul_left ((sm (i:=7) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=11) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=17) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=37) (by decide) (by decide)).pow_left _))
  have sv : sig (1*N) = 2*D := by
    have base : sig 3 = 4 := by decide
    rw [show 1*N = 3*7^c*11^d*17^e*23^f*31^g*37^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (3*7^c*11^d*17^e*23^f*31^g) (37^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d*17^e*23^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d*17^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d) (17^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c) (11^d) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3) (7^c) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 7),
      sigSum (by norm_num : Nat.Prime 11),
      sigSum (by norm_num : Nat.Prime 17),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 31),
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
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 103598187 vl (by decide)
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
  let M := 7^(c-1)*11^(d-1)*17^(e-1)*23^(f-1)*31^(g-1)*37^(h-1)*m
  have en : 1*N*m = 103598187*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 37) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 3 < x) : x.Coprime 3 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)
  have co : (34532729*M).Coprime 3 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 103598187*M = 34532729*M*3 := by ring
  rw [rel] at ne mult tiny upperGap
  refine concludeBand rel co bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (34532729*M) := (show Odd 34532729 by decide).mul
    (((((((show Odd 7 by decide).pow.mul (show Odd 11 by decide).pow).mul (show Odd 17 by decide).pow).mul (show Odd 23 by decide).pow).mul (show Odd 31 by decide).pow).mul (show Odd 37 by decide).pow).mul ((P.odd_of_ne_two (by omega)).pow.mul (Q.odd_of_ne_two (by omega)).pow))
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
  closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (31, 1, false), (37, 1, false)] 39 2 (10 ^ 21) := by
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
  have en : n = 3*7^e1*11^e2*17^e3*23^e4*31^e5*37^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q nextP hq e1 e2 e3 e4 e5 e6 a b he1 he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := caseK
