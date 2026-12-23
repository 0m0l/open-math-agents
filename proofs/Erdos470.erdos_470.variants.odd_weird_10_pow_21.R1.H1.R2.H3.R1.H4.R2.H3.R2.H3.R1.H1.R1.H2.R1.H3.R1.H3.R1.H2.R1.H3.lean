import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
/-
Erdős 470, a case of Fang's bound (arXiv:2207.12906).
Astra 6.3 Medium, extending the team's maximal subset-sum band argument.
Grow the represented interval by the smaller remaining prime. Bound the
larger prime using the size cutoff and monotonicity of abundancy. To
exclude excesses 2, 6 and 26, certify the exponent cases and test the allowed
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

private def limit (N D : ℕ) := max 49 (D/(N-D)+1)
private def withinRange (N D : ℕ) : Prop :=
  10^21 ≤ 1*N*49*(4000000*49) ∨ N≤D ∨
  let u := limit N D
  10^21 ≤ 1*N*u*(4000000*49) ∨
  D*(u+1)*(4000000*49+1) ≤ N*u*(4000000*49) ∧
  (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(4000000*49+1) ≤ N*u^2*(4000000*49))

private instance (N D : ℕ) : Decidable (withinRange N D) := by unfold withinRange; infer_instance

set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b : ℕ} (ok : withinRange N D) (lo : 49 ≤ p) (pl : p<q)
    (aa : 0<a) (bb : 0<b) (dt : D<N) (defic : D*geomSum p a < N*p^a)
    (top : 1*N*(p^a*q^b)<10^21) (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
    (B : ℕ) (low : B ≤ 1*N) (sz : 10^21 ≤ B*49^3*(4000000*49)) :
    q ≤ 4000000*p := by
  by_contra! h
  have tq : 4000000*49 ≤ q := by omega
  have pp : 49 ≤ p^a := lo.trans (Nat.le_self_pow aa.ne' p)
  have qq : 4000000*49 ≤ q^b := tq.trans (Nat.le_self_pow bb.ne' q)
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
  rcases checks with size|checks
  · rw [mul_assoc] at size
    exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (pu.trans (Nat.le_self_pow aa.ne' p)) qq)))
  have upper : D*geomSum p a*(4000000*49+1) ≤ N*p^a*(4000000*49) := by
    have t : D*(u+1)*(4000000*49+1) ≤ N*u*(4000000*49) := checks.1
    rcases pu.eq_or_lt with eu|lu
    · rw [← eu] at defic ⊢
      rcases show a=1 ∨ a=2 by omega with rfl|rfl
      · simpa [geomSum,add_comm] using t
      · norm_num [geomSum] at defic ⊢
        exact checks.2.resolve_left defic.not_ge
    have rate := geomRate lu a
    have z := Nat.mul_le_mul_left (D*(4000000*49+1)) rate
    have w := Nat.mul_le_mul_right (p^a) t
    apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
    nlinarith only [z,w]
  have z := Nat.mul_le_mul defic.le (show q-4000000*49 ≤ q-4000000*49 from le_rfl)
  have e := Nat.sub_add_cancel tq
  nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]

private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    49 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    1*(N*p^a)*m < 10^21 → N*p^a*m+3 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 49 n)
    (cap : 10^21 ≤ 1*(N*(49+2*n)^a)*(49+2*n) ∨
      D*(49+2*n)^2 ≤ N*(48+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 49+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 1 (Nat.mul_le_mul_left N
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

private def shield (N D : ℕ) := D<N → withinRange N D ∧ (N*48^2 < D*49^2 → denied N D 1 ∧ denied N D 13) ∧ ∀ a : ℕ, 0<a → a≤6 → barrier N D a

private lemma quick {N D : ℕ} (x y : ℕ) (h : withinRange N D ∧ (D<N → N*48^2 < D*49^2 → clearKeys N D y) ∧
    (N≤D ∨ D*49^2≤N*48^2 ∨ (¬ x ∣ 3 ∧ x ∣ N ∧ x ∣ D) ∨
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
  | [] => 1*N*49^2 < 10^21 → shield N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 10^21 ≤ N*xs.prod*49^2) : certified N D xs := by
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

private lemma ce {N D x k : ℕ} {xs : List ℕ} (size : 10^21 ≤ (N*x^k)*xs.prod*49^2) :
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
private lemma entry0 : safe 165927531 159252480 1 49 1 :=
  scan_sound 165927531 159252480 1 49 [(7,0)] (by decide)
private lemma entry1 : barrier 165927531 159252480 1 := block (n:=1) entry0 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry2 : safe 165927531 159252480 2 49 1 :=
  scan_sound 165927531 159252480 2 49 [(7,0)] (by decide)
private lemma entry3 : barrier 165927531 159252480 2 := block (n:=1) entry2 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry4 : safe 165927531 159252480 3 49 1 :=
  scan_sound 165927531 159252480 3 49 [(7,0)] (by decide)
private lemma entry5 : barrier 165927531 159252480 3 := block (n:=1) entry4 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry6 : safe 165927531 159252480 4 49 1 :=
  scan_sound 165927531 159252480 4 49 [(7,0)] (by decide)
private lemma entry7 : barrier 165927531 159252480 4 := block (n:=1) entry6 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry8 : safe 165927531 159252480 5 49 1 :=
  scan_sound 165927531 159252480 5 49 [(7,0)] (by decide)
private lemma entry9 : barrier 165927531 159252480 5 := block (n:=1) entry8 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry10 : safe 165927531 159252480 6 49 1 :=
  scan_sound 165927531 159252480 6 49 [(7,0)] (by decide)
private lemma entry11 : barrier 165927531 159252480 6 := block (n:=1) entry10 (by decide)
private lemma entry12 : certified 165927531 159252480 [] := by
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

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry13 : safe 7798593957 7488184320 1 49 1 :=
  scan_sound 7798593957 7488184320 1 49 [(7,0)] (by decide)
private lemma entry14 : barrier 7798593957 7488184320 1 := block (n:=1) entry13 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry15 : safe 7798593957 7488184320 2 49 1 :=
  scan_sound 7798593957 7488184320 2 49 [(7,0)] (by decide)
private lemma entry16 : barrier 7798593957 7488184320 2 := block (n:=1) entry15 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry17 : safe 7798593957 7488184320 3 49 1 :=
  scan_sound 7798593957 7488184320 3 49 [(7,0)] (by decide)
private lemma entry18 : barrier 7798593957 7488184320 3 := block (n:=1) entry17 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry19 : safe 7798593957 7488184320 4 49 1 :=
  scan_sound 7798593957 7488184320 4 49 [(7,0)] (by decide)
private lemma entry20 : barrier 7798593957 7488184320 4 := block (n:=1) entry19 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry21 : safe 7798593957 7488184320 5 49 1 :=
  scan_sound 7798593957 7488184320 5 49 [(7,0)] (by decide)
private lemma entry22 : barrier 7798593957 7488184320 5 := block (n:=1) entry21 (by decide)
private lemma entry23 : barrier 7798593957 7488184320 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry24 : certified 7798593957 7488184320 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry14
  · exact entry16
  · exact entry18
  · exact entry20
  · exact entry22
  · exact entry23

private lemma entry25 : certified 3530373 3317760 [47] := branch (tc entry12 (tc entry24 (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 1290742196481479 0 (by decide)) (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry26 : safe 5143753461 4941803520 1 49 1 :=
  scan_sound 5143753461 4941803520 1 49 [(7,0)] (by decide)
private lemma entry27 : barrier 5143753461 4941803520 1 := block (n:=1) entry26 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry28 : safe 5143753461 4941803520 2 49 1 :=
  scan_sound 5143753461 4941803520 2 49 [(7,0)] (by decide)
private lemma entry29 : barrier 5143753461 4941803520 2 := block (n:=1) entry28 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry30 : safe 5143753461 4941803520 3 49 1 :=
  scan_sound 5143753461 4941803520 3 49 [(7,0)] (by decide)
private lemma entry31 : barrier 5143753461 4941803520 3 := block (n:=1) entry30 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry32 : safe 5143753461 4941803520 4 49 1 :=
  scan_sound 5143753461 4941803520 4 49 [(7,0)] (by decide)
private lemma entry33 : barrier 5143753461 4941803520 4 := block (n:=1) entry32 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry34 : safe 5143753461 4941803520 5 49 1 :=
  scan_sound 5143753461 4941803520 5 49 [(7,0)] (by decide)
private lemma entry35 : barrier 5143753461 4941803520 5 := block (n:=1) entry34 (by decide)
private lemma entry36 : barrier 5143753461 4941803520 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry37 : certified 5143753461 4941803520 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry27
  · exact entry29
  · exact entry31
  · exact entry33
  · exact entry35
  · exact entry36

private lemma entry38 : certified 109441563 102954240 [47] := branch (tc entry37 (tc (fun _=>quick 18533148569 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry39 : certified 3392688453 3191685120 [47] := branch (tc (fun _=>quick 21857707273 0 (by decide)) (tc (fun _=>quick 1742242326599 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry40 : certified 105173342043 98942342400 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 561 0 (by decide)) (ce (by decide)))))

private lemma entry41 : certified 3260373603333 3067212718080 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry42 : certified 101071581703323 95083594364160 [47] := branch (tc (fun _=>quick 797666498449303 0 (by decide)) (tc (fun _=>quick 55935566038015769 0 (by decide)) (ce (by decide))))

private lemma entry43 : certified 3133219032803013 2947591425392640 [47] := branch (tc (fun _=>quick 16429116151828873 0 (by decide)) (ce (by decide)))

private lemma entry44 : certified 113883 103680 [31, 47] := branch (tc entry25 (tc entry38 (tc entry39 (tc entry40 (tc entry41 (tc entry42 (tc entry43 (ce (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry45 : safe 4811898399 4623630336 1 49 1 :=
  scan_sound 4811898399 4623630336 1 49 [(7,0)] (by decide)
private lemma entry46 : barrier 4811898399 4623630336 1 := block (n:=1) entry45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry47 : safe 4811898399 4623630336 2 49 1 :=
  scan_sound 4811898399 4623630336 2 49 [(7,0)] (by decide)
private lemma entry48 : barrier 4811898399 4623630336 2 := block (n:=1) entry47 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry49 : safe 4811898399 4623630336 3 49 1 :=
  scan_sound 4811898399 4623630336 3 49 [(7,0)] (by decide)
private lemma entry50 : barrier 4811898399 4623630336 3 := block (n:=1) entry49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry51 : safe 4811898399 4623630336 4 49 1 :=
  scan_sound 4811898399 4623630336 4 49 [(7,0)] (by decide)
private lemma entry52 : barrier 4811898399 4623630336 4 := block (n:=1) entry51 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry53 : safe 4811898399 4623630336 5 49 1 :=
  scan_sound 4811898399 4623630336 5 49 [(7,0)] (by decide)
private lemma entry54 : barrier 4811898399 4623630336 5 := block (n:=1) entry53 (by decide)
private lemma entry55 : barrier 4811898399 4623630336 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry56 : certified 4811898399 4623630336 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry46
  · exact entry48
  · exact entry50
  · exact entry52
  · exact entry54
  · exact entry55

private lemma entry57 : certified 102380817 96325632 [47] := branch (tc entry56 (tc (fun _=>quick 3827717107 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry58 : certified 3173805327 2989104768 [47] := branch (tc (fun _=>quick 36238587587 0 (by decide)) (tc (fun _=>quick 2192018021293 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry59 : certified 98387965137 92665257984 [47] := branch (tc (fun _=>quick 1401397214429 0 (by decide)) (tc (fun _=>quick 63788772058291 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry60 : certified 3050026919247 2872626007680 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 561 0 (by decide)) (ce (by decide)))))

private lemma entry61 : certified 94550834496657 89051409248256 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry62 : certified 2931075869396367 2760593689706112 [47] := branch (tc (fun _=>quick 377238502205507 0 (by decide)) (ce (by decide)))

private lemma entry63 : certified 3302607 3010176 [31, 47] := branch (tc entry57 (tc entry58 (tc entry59 (tc entry60 (tc entry61 (tc entry62 (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry64 : safe 139545053571 134090588160 1 49 1 :=
  scan_sound 139545053571 134090588160 1 49 [(7,0)] (by decide)
private lemma entry65 : barrier 139545053571 134090588160 1 := block (n:=1) entry64 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry66 : safe 139545053571 134090588160 2 49 1 :=
  scan_sound 139545053571 134090588160 2 49 [(7,0)] (by decide)
private lemma entry67 : barrier 139545053571 134090588160 2 := block (n:=1) entry66 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry68 : safe 139545053571 134090588160 3 49 1 :=
  scan_sound 139545053571 134090588160 3 49 [(7,0)] (by decide)
private lemma entry69 : barrier 139545053571 134090588160 3 := block (n:=1) entry68 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry70 : safe 139545053571 134090588160 4 49 1 :=
  scan_sound 139545053571 134090588160 4 49 [(7,0)] (by decide)
private lemma entry71 : barrier 139545053571 134090588160 4 := block (n:=1) entry70 (by decide)
private lemma entry72 : barrier 139545053571 134090588160 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry73 : barrier 139545053571 134090588160 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry74 : certified 139545053571 134090588160 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry65
  · exact entry67
  · exact entry69
  · exact entry71
  · exact entry72
  · exact entry73

private lemma entry75 : certified 2969043693 2793553920 [47] := branch (tc entry74 (tc (fun _=>quick 1794091513679 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry76 : certified 92040354483 86687470080 [47] := branch (tc (fun _=>quick 171647157343 0 (by decide)) (tc (fun _=>quick 33449645399249 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry77 : certified 2853250988973 2687398871040 [47] := branch (tc (fun _=>quick 30928692007873 0 (by decide)) (tc (fun _=>quick 975821715701519 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry78 : certified 88450780658163 83309452300800 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))

private lemma entry79 : certified 2741974200403053 2582593108623360 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry80 : certified 95775603 87298560 [31, 47] := branch (tc entry75 (tc entry76 (tc entry77 (tc entry78 (tc entry79 (ce (by decide)))))))

private lemma entry81 : certified 86102267097 81013174272 [47] := branch (tc (fun _=>quick 1137071894453 0 (by decide)) (tc (fun _=>quick 37553402360155 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry82 : certified 2669170280007 2513940064128 [47] := branch (tc (fun _=>quick 14880383927723 0 (by decide)) (tc (fun _=>quick 1194384646287685 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry83 : certified 82744278680217 77934673649664 [47] := branch (tc (fun _=>quick 66001377073397 0 (by decide)) (tc (fun _=>quick 50533472859606043 0 (by decide)) (ce (by decide))))

private lemma entry84 : certified 2565072639086727 2415977414801280 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry85 : certified 2777492487 2531661696 [31, 47] := branch (tc entry81 (tc entry82 (tc entry83 (tc entry84 (ce (by decide))))))

private lemma entry86 : certified 2496965745813 2349382164480 [47] := branch (tc (fun _=>quick 23370151168633 0 (by decide)) (tc (fun _=>quick 561782964866519 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry87 : certified 77405938120203 72904265291520 [47] := branch (tc (fun _=>quick 451342639034983 0 (by decide)) (tc (fun _=>quick 10250842627987529 0 (by decide)) (ce (by decide))))

private lemma entry88 : certified 2399584081726293 2260105642229760 [47] := branch (tc (fun _=>quick 11268062114567353 0 (by decide)) (ce (by decide)))

private lemma entry89 : certified 80547282123 73418192640 [31, 47] := branch (tc entry86 (tc entry87 (tc entry88 (ce (by decide)))))

private lemma entry90 : certified 72412006628577 68132082880512 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry91 : certified 2244772205485887 2114223696885888 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry92 : certified 2335871181567 2129127590016 [31, 47] := branch (tc entry90 (tc entry91 (ce (by decide))))

private lemma entry93 : certified 2099948192228733 1975830403645440 [47] := branch (tc (fun _=>quick 4420881454833073 0 (by decide)) (ce (by decide)))

private lemma entry94 : certified 67740264265443 61744700113920 [31, 47] := branch (tc entry93 (ce (by decide)))

private lemma entry95 : certified 3927 3456 [29, 31, 47] := branch (tc entry44 (tc entry63 (tc entry80 (tc entry85 (tc entry89 (tc entry92 (tc entry94 (ce (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry96 : safe 2820768027 2716139520 1 49 3 :=
  scan_sound 2820768027 2716139520 1 49 [(7,0),(3,0),(22569561973,0)] (by decide)
private lemma entry97 : barrier 2820768027 2716139520 1 := block (n:=3) entry96 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry98 : safe 2820768027 2716139520 2 49 3 :=
  scan_sound 2820768027 2716139520 2 49 [(7,0),(3,0),(21,0)] (by decide)
private lemma entry99 : barrier 2820768027 2716139520 2 := block (n:=3) entry98 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry100 : safe 2820768027 2716139520 3 49 3 :=
  scan_sound 2820768027 2716139520 3 49 [(7,0),(3,0),(117129576811357,0)] (by decide)
private lemma entry101 : barrier 2820768027 2716139520 3 := block (n:=3) entry100 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry102 : safe 2820768027 2716139520 4 49 3 :=
  scan_sound 2820768027 2716139520 4 49 [(7,0),(3,0),(33,0)] (by decide)
private lemma entry103 : barrier 2820768027 2716139520 4 := block (n:=3) entry102 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry104 : safe 2820768027 2716139520 5 49 3 :=
  scan_sound 2820768027 2716139520 5 49 [(7,0),(3,0),(21,0)] (by decide)
private lemma entry105 : barrier 2820768027 2716139520 5 := block (n:=3) entry104 (by decide)
private lemma entry106 : barrier 2820768027 2716139520 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry107 : certified 2820768027 2716139520 [] := by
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

private lemma entry108 : certified 60016341 56586240 [47] := branch (tc entry107 (tc (fun _=>quick 10944237847 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry109 : safe 87443808837 84285204480 1 49 3 :=
  scan_sound 87443808837 84285204480 1 49 [(7,0),(3,0),(514571267563,0)] (by decide)
private lemma entry110 : barrier 87443808837 84285204480 1 := block (n:=3) entry109 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry111 : safe 87443808837 84285204480 2 49 3 :=
  scan_sound 87443808837 84285204480 2 49 [(7,0),(3,0),(21,0)] (by decide)
private lemma entry112 : barrier 87443808837 84285204480 2 := block (n:=3) entry111 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry113 : safe 87443808837 84285204480 3 49 3 :=
  scan_sound 87443808837 84285204480 3 49 [(7,0),(3,0),(11949298726147,0)] (by decide)
private lemma entry114 : barrier 87443808837 84285204480 3 := block (n:=3) entry113 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry115 : safe 87443808837 84285204480 4 49 3 :=
  scan_sound 87443808837 84285204480 4 49 [(7,0),(3,0),(33,0)] (by decide)
private lemma entry116 : barrier 87443808837 84285204480 4 := block (n:=3) entry115 (by decide)
private lemma entry117 : barrier 87443808837 84285204480 5 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry118 : barrier 87443808837 84285204480 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry119 : certified 87443808837 84285204480 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry110
  · exact entry112
  · exact entry114
  · exact entry116
  · exact entry117
  · exact entry118

private lemma entry120 : certified 1860506571 1755941760 [47] := branch (tc entry119 (tc (fun _=>quick 215486109577 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry121 : certified 57675703701 54435962880 [47] := branch (tc (fun _=>quick 473071046009 0 (by decide)) (tc (fun _=>quick 16267500780247 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry122 : certified 1787946814731 1687516617600 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 561 0 (by decide)) (ce (by decide)))))

private lemma entry123 : certified 55426351256661 52313016913920 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry124 : certified 1718216888956491 1621703526099840 [47] := branch (tc (fun _=>quick 25243452603833639 0 (by decide)) (ce (by decide)))

private lemma entry125 : certified 1936011 1768320 [31, 47] := branch (tc entry108 (tc entry120 (tc entry121 (tc entry122 (tc entry123 (tc entry124 (ce (by decide))))))))

private lemma entry126 : certified 1740473889 1642887168 [47] := branch (tc (fun _=>quick 11011255501 0 (by decide)) (tc (fun _=>quick 320888571843 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry127 : certified 53954690559 50980842432 [47] := branch (tc (fun _=>quick 570569539987 0 (by decide)) (tc (fun _=>quick 4259097048413 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry128 : certified 1672595407329 1580457455616 [47] := branch (tc (fun _=>quick 13997970865165 0 (by decide)) (tc (fun _=>quick 145688706165891 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry129 : certified 51850457627199 48994232464320 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))

private lemma entry130 : certified 1607364186443169 1518821257734144 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry131 : certified 56144319 51340224 [31, 47] := branch (tc entry126 (tc entry127 (tc entry128 (tc entry129 (tc entry130 (ce (by decide)))))))

private lemma entry132 : certified 50473742781 47645614080 [47] := branch (tc (fun _=>quick 201014993009 0 (by decide)) (tc (fun _=>quick 25071614427487 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry133 : certified 1564686026211 1478502961920 [47] := branch (tc (fun _=>quick 21068919688559 0 (by decide)) (tc (fun _=>quick 682918950607297 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry134 : certified 48505266812541 45835080744960 [47] := branch (tc (fun _=>quick 236202671655089 0 (by decide)) (tc (fun _=>quick 27576614550072607 0 (by decide)) (ce (by decide))))

private lemma entry135 : certified 1503663271188771 1420888992019200 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry136 : certified 1628185251 1488925440 [31, 47] := branch (tc entry132 (tc entry133 (tc entry134 (tc entry135 (ce (by decide))))))

private lemma entry137 : certified 1463738540649 1381724694528 [47] := branch (tc (fun _=>quick 16362713061733 0 (by decide)) (tc (fun _=>quick 987948117577387 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry138 : certified 45375894760119 42876644427072 [47] := branch (tc (fun _=>quick 181221762086395 0 (by decide)) (tc (fun _=>quick 31029821415148853 0 (by decide)) (ce (by decide))))

private lemma entry139 : certified 1406652737563689 1329219156135936 [47] := branch (tc (fun _=>quick 7457085995003557 0 (by decide)) (ce (by decide)))

private lemma entry140 : certified 47217372279 43178896704 [31, 47] := branch (tc entry137 (tc entry138 (tc entry139 (ce (by decide)))))

private lemma entry141 : certified 42448417678821 40070018027520 [47] := branch (tc (fun _=>quick 475182140050409 0 (by decide)) (tc (fun _=>quick 28232475437823847 0 (by decide)) (ce (by decide))))

private lemma entry142 : certified 1315900948043451 1243422746916480 [47] := branch (tc (fun _=>quick 7158778605456119 0 (by decide)) (ce (by decide)))

private lemma entry143 : certified 1369303796091 1252188063360 [31, 47] := branch (tc entry141 (tc entry142 (ce (by decide))))

private lemma entry144 : certified 1231004112685809 1162030524684288 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry145 : certified 39709810086639 36313453896384 [31, 47] := branch (tc entry144 (ce (by decide)))

private lemma entry146 : certified 66759 58944 [29, 31, 47] := branch (tc entry125 (tc entry131 (tc entry136 (tc entry140 (tc entry143 (tc entry145 (ce (by decide))))))))

private lemma entry147 : certified 1020277797 962150400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (tc (fun _=>quick 29667 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))))))

private lemma entry148 : certified 31628611707 29856729600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (tc (fun _=>quick 29667 0 (by decide)) (ce (by decide))))))

private lemma entry149 : certified 980486962917 925588684800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry150 : certified 30395095850427 28693279296000 [47] := branch (tc (fun _=>quick 957 0 (by decide)) (tc (fun _=>quick 957 0 (by decide)) (ce (by decide))))

private lemma entry151 : certified 942247971363237 889491688243200 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry152 : certified 32912187 30067200 [31, 47] := branch (tc entry147 (tc entry148 (tc entry149 (tc entry150 (tc entry151 (ce (by decide)))))))

private lemma entry153 : certified 29588056113 27934433280 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (tc (fun _=>quick 29667 0 (by decide)) (ce (by decide))))))

private lemma entry154 : certified 917229739503 866840382720 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry155 : certified 28434121924593 26872924815360 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry156 : certified 881457779662383 833061542227200 [47] := branch (tc (fun _=>quick 957 0 (by decide)) (ce (by decide)))

private lemma entry157 : certified 954453423 872951040 [31, 47] := branch (tc entry153 (tc entry154 (tc entry155 (tc entry156 (ce (by decide))))))

private lemma entry158 : certified 858053627277 810130636800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry159 : certified 26599662445587 25139366323200 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry160 : certified 824589535813197 779345672601600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry161 : certified 27679149267 25316582400 [31, 47] := branch (tc entry158 (tc entry159 (tc entry160 (ce (by decide)))))

private lemma entry162 : certified 24883555191033 23493820538880 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry163 : certified 771390210922023 729042618597120 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry164 : certified 802695328743 734181891840 [31, 47] := branch (tc entry162 (tc entry163 (ce (by decide))))

private lemma entry165 : certified 721623100539957 681320827699200 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry166 : certified 23278164533547 21291275865600 [31, 47] := branch (tc entry165 (ce (by decide)))

private lemma entry167 : certified 1134903 1002240 [29, 31, 47] := branch (tc entry152 (tc entry157 (tc entry161 (tc entry164 (tc entry166 (ce (by decide)))))))

private lemma entry168 : certified 17344722549 16356741120 [47] := branch (tc (fun _=>quick 69555771161 0 (by decide)) (tc (fun _=>quick 4912794440503 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry169 : certified 537686399019 507570122880 [47] := branch (tc (fun _=>quick 308800721351 0 (by decide)) (tc (fun _=>quick 289789512723433 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry170 : certified 16668278369589 15735184957440 [47] := branch (tc (fun _=>quick 167108845685081 0 (by decide)) (tc (fun _=>quick 412112330966263 0 (by decide)) (ce (by decide))))

private lemma entry171 : certified 516716629457259 487791244828800 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry172 : certified 559507179 511148160 [31, 47] := branch (tc entry168 (tc entry169 (tc entry170 (tc entry171 (ce (by decide))))))

private lemma entry173 : certified 502996953921 474890717184 [47] := branch (tc (fun _=>quick 7514316438061 0 (by decide)) (tc (fun _=>quick 261178004541539 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry174 : certified 15592905571551 14736452567616 [47] := branch (tc (fun _=>quick 19912064429107 0 (by decide)) (tc (fun _=>quick 5500464911801981 0 (by decide)) (ce (by decide))))

private lemma entry175 : certified 483380072718081 456844869931008 [47] := branch (tc (fun _=>quick 3335110473949549 0 (by decide)) (ce (by decide)))

private lemma entry176 : certified 16225708191 14840334912 [31, 47] := branch (tc entry173 (tc entry174 (tc entry175 (ce (by decide)))))

private lemma entry177 : certified 14586911663709 13772376023040 [47] := branch (tc (fun _=>quick 178034554922321 0 (by decide)) (tc (fun _=>quick 6711423474602623 0 (by decide)) (ce (by decide))))

private lemma entry178 : certified 452194261574979 427374043464960 [47] := branch (tc (fun _=>quick 4986234063264911 0 (by decide)) (ce (by decide)))

private lemma entry179 : certified 470545537539 430386750720 [31, 47] := branch (tc entry177 (tc entry178 (ce (by decide))))

private lemma entry180 : certified 423020438247561 399399449892864 [47] := branch (tc (fun _=>quick 593590840679365 0 (by decide)) (ce (by decide)))

private lemma entry181 : certified 13645820588631 12481232809152 [31, 47] := branch (tc entry180 (ce (by decide)))

private lemma entry182 : certified 19293351 17038272 [29, 31, 47] := branch (tc entry172 (tc entry176 (tc entry179 (tc entry181 (ce (by decide))))))

private lemma entry183 : certified 294860283333 278064783360 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry184 : certified 9140668783323 8628697808640 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry185 : certified 283360732283013 267498321592320 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry186 : certified 8784182700773403 8292456658886400 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry187 : certified 9511622043 8689524480 [31, 47] := branch (tc entry183 (tc entry184 (tc entry185 (tc entry186 (ce (by decide))))))

private lemma entry188 : certified 8550948216657 8073147543552 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry189 : certified 265079394716367 250519859710848 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry190 : certified 8217461236207377 7766367936897024 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry191 : certified 275837039247 252285860736 [31, 47] := branch (tc entry188 (tc entry189 (tc entry190 (ce (by decide)))))

private lemma entry192 : certified 247977498283053 234130547589120 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry193 : certified 7687302446774643 7265363554874880 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry194 : certified 7999274138163 7316579612160 [31, 47] := branch (tc entry192 (tc entry193 (ce (by decide))))

private lemma entry195 : certified 7191347450208537 6789795148910592 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry196 : certified 231978950006727 212181098403456 [31, 47] := branch (tc entry195 (ce (by decide)))

private lemma entry197 : certified 327986967 289650816 [29, 31, 47] := branch (tc entry187 (tc entry191 (tc entry194 (tc entry196 (ce (by decide))))))

private lemma entry198 : certified 5012624816661 4727101501440 [47] := branch (tc (fun _=>quick 27752550694649 0 (by decide)) (tc (fun _=>quick 2756423604056407 0 (by decide)) (ce (by decide))))

private lemma entry199 : certified 155391369316491 146687868466560 [47] := branch (tc (fun _=>quick 1974536363994599 0 (by decide)) (tc (fun _=>quick 74220297918401737 0 (by decide)) (ce (by decide))))

private lemma entry200 : certified 4817132448811221 4547471644385280 [47] := branch (tc (fun _=>quick 9742206314899769 0 (by decide)) (ce (by decide)))

private lemma entry201 : certified 161697574731 147721921920 [31, 47] := branch (tc entry198 (tc entry199 (tc entry200 (ce (by decide)))))

private lemma entry202 : certified 145366119683169 137243513591808 [47] := branch (tc (fun _=>quick 823016235957133 0 (by decide)) (tc (fun _=>quick 57123466295217411 0 (by decide)) (ce (by decide))))

private lemma entry203 : certified 4506349710178239 4258837781145792 [47] := branch (tc (fun _=>quick 32599747338312403 0 (by decide)) (ce (by decide)))

private lemma entry204 : certified 4689229667199 4288859799744 [31, 47] := branch (tc entry202 (tc entry203 (ce (by decide))))

private lemma entry205 : certified 4215617470811901 3980219464212480 [47] := branch (tc (fun _=>quick 23895221944675889 0 (by decide)) (ce (by decide)))

private lemma entry206 : certified 135987660348771 124381858256640 [31, 47] := branch (tc entry205 (ce (by decide)))

private lemma entry207 : certified 5575778439 4924064064 [29, 31, 47] := branch (tc entry201 (tc entry204 (tc entry206 (ce (by decide)))))

private lemma entry208 : certified 85214621883237 80360725708800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry209 : certified 2641653278380347 2493693769651200 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry210 : certified 2748858770427 2511272678400 [31, 47] := branch (tc entry208 (tc entry209 (ce (by decide))))

private lemma entry211 : certified 2471224034613873 2333139736412160 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry212 : certified 79716904342383 72910616762880 [31, 47] := branch (tc entry211 (ce (by decide)))

private lemma entry213 : certified 94788233463 83709089280 [29, 31, 47] := branch (tc entry210 (tc entry212 (ce (by decide))))

private lemma entry214 : certified 1448648572015029 1366132337233920 [47] := branch (tc (fun _=>quick 1529283754576601 0 (by decide)) (ce (by decide)))

private lemma entry215 : certified 46730599097259 42691635538560 [31, 47] := branch (tc entry214 (ce (by decide)))

private lemma entry216 : certified 1611399968871 1423054517952 [29, 31, 47] := branch (tc entry215 (ce (by decide)))

private lemma entry217 : certified 231 192 [17, 29, 31, 47] := branch (tc entry95 (tc entry146 (tc entry167 (tc entry182 (tc entry197 (tc entry207 (tc entry213 (tc entry216 (ce (by decide))))))))))

private lemma entry218 : certified 38834103 36771840 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry219 : certified 1203857193 1141076160 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry220 : certified 37319572983 35374510080 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (ce (by decide))))))

private lemma entry221 : certified 1156906762473 1096610961600 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 3927 0 (by decide)) (ce (by decide)))))

private lemma entry222 : certified 35864109636663 33994940958720 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry223 : certified 1111787398736553 1053843170869440 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry224 : certified 1252713 1149120 [31, 47] := branch (tc entry218 (tc entry219 (tc entry220 (tc entry221 (tc entry222 (tc entry223 (ce (by decide))))))))

private lemma entry225 : certified 1126188987 1067609088 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry226 : certified 34911858597 33129244512 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (ce (by decide))))))

private lemma entry227 : certified 1082267616507 1027039942656 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry228 : certified 33550296111717 31838271585120 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry229 : certified 1040059179463227 986986452501504 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry230 : certified 36328677 33362784 [31, 47] := branch (tc entry225 (tc entry226 (tc entry227 (tc entry228 (tc entry229 (ce (by decide)))))))

private lemma entry231 : certified 32659480623 30961889280 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (ce (by decide))))))

private lemma entry232 : certified 1012443899313 960786126720 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry233 : certified 31385760878703 29785337487360 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry234 : certified 972958587239793 923346429667200 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry235 : certified 1053531633 967559040 [31, 47] := branch (tc entry231 (tc entry232 (tc entry233 (tc entry234 (ce (by decide))))))

private lemma entry236 : certified 947124938067 897896014848 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry237 : certified 29360873080077 27862835710752 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry238 : certified 910187065482387 863775966283776 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry239 : certified 30552417357 28059250464 [31, 47] := branch (tc entry236 (tc entry237 (tc entry238 (ce (by decide)))))

private lemma entry240 : certified 27466623203943 26038985656320 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry241 : certified 851465319322233 808022273647680 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry242 : certified 886020103353 813718301760 [31, 47] := branch (tc entry240 (tc entry241 (ce (by decide))))

private lemma entry243 : certified 796532072914347 755130585259008 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry244 : certified 25694582997237 23597830789344 [31, 47] := branch (tc entry243 (ce (by decide)))

private lemma entry245 : certified 43197 38304 [29, 31, 47] := branch (tc entry224 (tc entry230 (tc entry235 (tc entry239 (tc entry242 (tc entry244 (ce (by decide))))))))

private lemma entry246 : certified 660179751 627164160 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry247 : certified 20465572281 19461687840 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (ce (by decide))))))

private lemma entry248 : certified 634432740711 603331921920 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry249 : certified 19667414962041 18703309178400 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry250 : certified 609689863823271 579802604129280 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry251 : certified 21296121 19598880 [31, 47] := branch (tc entry246 (tc entry247 (tc entry248 (tc entry249 (tc entry250 (ce (by decide)))))))

private lemma entry252 : certified 19145212779 18208666112 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 7 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 2387 0 (by decide)) (ce (by decide))))))

private lemma entry253 : certified 593501596149 565037670288 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry254 : certified 18398549480619 17516736799744 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 7 0 (by decide)) (ce (by decide))))

private lemma entry255 : certified 570355033899189 543019409812880 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry256 : certified 617587509 569020816 [31, 47] := branch (tc entry252 (tc entry253 (tc entry254 (tc entry255 (ce (by decide))))))

private lemma entry257 : certified 555211170591 528072222720 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry258 : certified 17211546288321 16386741161280 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry259 : certified 533557934937951 508005478256640 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry260 : certified 17910037761 16502256960 [31, 47] := branch (tc entry257 (tc entry258 (tc entry259 (ce (by decide)))))

private lemma entry261 : certified 16101123947139 15314115364352 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 7 0 (by decide)) (ce (by decide))))

private lemma entry262 : certified 499134842361309 475216142400048 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry263 : certified 519391095069 478566105136 [31, 47] := branch (tc entry261 (tc entry262 (ce (by decide))))

private lemma entry264 : certified 466932594467031 444109366471680 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry265 : certified 15062341757001 13878417702240 [31, 47] := branch (tc entry264 (ce (by decide)))

private lemma entry266 : certified 734349 653296 [29, 31, 47] := branch (tc entry251 (tc entry256 (tc entry260 (tc entry263 (tc entry265 (ce (by decide)))))))

private lemma entry267 : certified 11223055767 10663833600 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 10353 0 (by decide)) (tc (fun _=>quick 207669 0 (by decide)) (ce (by decide))))))

private lemma entry268 : certified 347914728777 330912086400 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 10353 0 (by decide)) (ce (by decide)))))

private lemma entry269 : certified 10785356592087 10258607923200 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry270 : certified 334346054354697 318017178864000 [47] := branch (tc (fun _=>quick 6699 0 (by decide)) (ce (by decide)))

private lemma entry271 : certified 362034057 333244800 [31, 47] := branch (tc entry267 (tc entry268 (tc entry269 (tc entry270 (ce (by decide))))))

private lemma entry272 : certified 325468617243 309606635520 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 10353 0 (by decide)) (ce (by decide)))))

private lemma entry273 : certified 10089527134533 9607480908480 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry274 : certified 312775341170523 297841583370240 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry275 : certified 10498987653 9675207360 [31, 47] := branch (tc entry272 (tc entry273 (tc entry274 (ce (by decide)))))

private lemma entry276 : certified 9438589900047 8978947891200 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry277 : certified 292596286901457 278627976748800 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry278 : certified 304470641937 280592121600 [31, 47] := branch (tc entry276 (tc entry277 (ce (by decide))))

private lemma entry279 : certified 273719107101363 260389844305920 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry280 : certified 8485292320142253 8080222356118080 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry281 : certified 8829648616173 8137182634560 [31, 47] := branch (tc entry279 (tc entry280 (ce (by decide))))

private lemma entry282 : certified 7937854105939527 7551305840332800 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry283 : certified 256059809869017 235978307510400 [31, 47] := branch (tc entry282 (ce (by decide)))

private lemma entry284 : certified 12483933 11108160 [29, 31, 47] := branch (tc entry271 (tc entry275 (tc entry278 (tc entry281 (tc entry283 (ce (by decide)))))))

private lemma entry285 : certified 190791948039 181287214080 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry286 : certified 5914550389209 5625568861920 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry287 : certified 183351062065479 174398299944960 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry288 : certified 5683882924029849 5406352963519200 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry289 : certified 6154578969 5665225440 [31, 47] := branch (tc entry285 (tc entry286 (tc entry287 (tc entry288 (ce (by decide))))))

private lemma entry290 : certified 5532966493131 5263372115456 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 7 0 (by decide)) (ce (by decide))))

private lemma entry291 : certified 171521961287061 163329015957744 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry292 : certified 5317180799898891 5063363975068672 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry293 : certified 178482790101 164480378608 [31, 47] := branch (tc entry290 (tc entry291 (tc entry292 (ce (by decide)))))

private lemma entry294 : certified 160456028300799 152643834255360 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry295 : certified 4974136877324769 4736728981736640 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry296 : certified 5176000912929 4770119820480 [31, 47] := branch (tc entry294 (tc entry295 (ce (by decide))))

private lemma entry297 : certified 4653224820723171 4426677236312576 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry298 : certified 150104026474941 138333663634768 [31, 47] := branch (tc entry297 (ce (by decide)))

private lemma entry299 : certified 212226861 188840848 [29, 31, 47] := branch (tc entry289 (tc entry293 (tc entry296 (tc entry298 (ce (by decide))))))

private lemma entry300 : certified 3243463116663 3081884682240 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry301 : certified 100547356616553 95634734045760 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry302 : certified 3116968055113143 2964773064314880 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry303 : certified 104627842473 96308896320 [31, 47] := branch (tc entry300 (tc entry301 (tc entry302 (ce (by decide)))))

private lemma entry304 : certified 94060430383227 89477385274368 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry305 : certified 2915873341880037 2776595111795232 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry306 : certified 3034207431717 2796168289824 [31, 47] := branch (tc entry304 (tc entry305 (ce (by decide))))

private lemma entry307 : certified 2727752481113583 2594946902446080 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry308 : certified 87992015519793 81092090701440 [31, 47] := branch (tc entry307 (ce (by decide)))

private lemma entry309 : certified 3607856637 3210296544 [29, 31, 47] := branch (tc entry303 (tc entry306 (tc entry308 (ce (by decide)))))

private lemma entry310 : certified 55138872983271 52392041640960 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry311 : certified 1709305062481401 1625790542171040 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry312 : certified 1778673322041 1637251301280 [31, 47] := branch (tc entry310 (tc entry311 (ce (by decide))))

private lemma entry313 : certified 1599027316514859 1521115608975872 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry314 : certified 51581526339189 47534862780496 [31, 47] := branch (tc entry313 (ce (by decide)))

private lemma entry315 : certified 61333562829 54575043376 [29, 31, 47] := branch (tc entry312 (tc entry314 (ce (by decide))))

private lemma entry316 : certified 937360840715607 890664709939200 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry317 : certified 30237446474697 27833272185600 [31, 47] := branch (tc entry316 (ce (by decide)))

private lemma entry318 : certified 1042670568093 927775739520 [29, 31, 47] := branch (tc entry317 (ce (by decide)))

private lemma entry319 : certified 2541 2128 [17, 29, 31, 47] := branch (tc entry245 (tc entry266 (tc entry284 (tc entry299 (tc entry309 (tc entry315 (tc entry318 (ce (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry320 : safe 20077231251 19428802560 1 49 7 :=
  scan_sound 20077231251 19428802560 1 49 [(7,0),(3,0),(157768236461,0),(5,0),(3,0),(343256672867,0),(5673,0)] (by decide)
private lemma entry321 : barrier 20077231251 19428802560 1 := block (n:=7) entry320 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry322 : safe 20077231251 19428802560 2 49 7 :=
  scan_sound 20077231251 19428802560 2 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(4998361564153,0),(183,0)] (by decide)
private lemma entry323 : barrier 20077231251 19428802560 2 := block (n:=7) entry322 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry324 : safe 20077231251 19428802560 3 49 7 :=
  scan_sound 20077231251 19428802560 3 49 [(7,0),(3,0),(717647207375189,0),(5,0),(3,0),(1292614128246107,0),(5673,0)] (by decide)
private lemma entry325 : barrier 20077231251 19428802560 3 := block (n:=7) entry324 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry326 : safe 20077231251 19428802560 4 49 7 :=
  scan_sound 20077231251 19428802560 4 49 [(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(183,0)] (by decide)
private lemma entry327 : barrier 20077231251 19428802560 4 := block (n:=7) entry326 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry328 : safe 20077231251 19428802560 5 49 6 :=
  scan_sound 20077231251 19428802560 5 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(21,0)] (by decide)
private lemma entry329 : barrier 20077231251 19428802560 5 := block (n:=6) entry328 (by decide)
private lemma entry330 : barrier 20077231251 19428802560 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry331 : certified 20077231251 19428802560 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry321
  · exact entry323
  · exact entry325
  · exact entry327
  · exact entry329
  · exact entry330

private lemma entry332 : certified 427175133 404766720 [47] := branch (tc entry331 (tc (fun _=>quick 146147592959 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry333 : certified 13242429123 12560417280 [47] := branch (tc (fun _=>quick 106938227983 0 (by decide)) (tc (fun _=>quick 254285355809 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry334 : certified 410515302813 389385584640 [47] := branch (tc (fun _=>quick 5276959360273 0 (by decide)) (tc (fun _=>quick 216063864012479 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry335 : certified 12725974387203 12070965772800 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))

private lemma entry336 : certified 394505206003293 374199951605760 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry337 : certified 13779843 12648960 [31, 47] := branch (tc entry332 (tc entry333 (tc entry334 (tc entry335 (tc entry336 (ce (by decide)))))))

private lemma entry338 : certified 12388078857 11751727104 [47] := branch (tc (fun _=>quick 7815897413 0 (by decide)) (tc (fun _=>quick 76094121163 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry339 : certified 384030444567 364670781696 [47] := branch (tc (fun _=>quick 3372997804571 0 (by decide)) (tc (fun _=>quick 126025433063893 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry340 : certified 11904943781577 11305161474048 [47] := branch (tc (fun _=>quick 155456403320453 0 (by decide)) (tc (fun _=>quick 1235810719071115 0 (by decide)) (ce (by decide))))

private lemma entry341 : certified 369053257228887 350460372936960 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry342 : certified 399615447 367241472 [31, 47] := branch (tc entry338 (tc entry339 (tc entry340 (tc entry341 (ce (by decide))))))

private lemma entry343 : certified 359254286853 340813578240 [47] := branch (tc (fun _=>quick 368270388553 0 (by decide)) (tc (fun _=>quick 64663313585159 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry344 : certified 11136882892443 10575871349760 [47] := branch (tc (fun _=>quick 8724613907863 0 (by decide)) (tc (fun _=>quick 7704070355855129 0 (by decide)) (ce (by decide))))

private lemma entry345 : certified 345243369665733 327862662266880 [47] := branch (tc (fun _=>quick 4976341082237833 0 (by decide)) (ce (by decide)))

private lemma entry346 : certified 11588847963 10650424320 [31, 47] := branch (tc entry343 (tc entry344 (tc entry345 (ce (by decide)))))

private lemma entry347 : certified 10418374318737 9883607261184 [47] := branch (tc (fun _=>quick 34653576540701 0 (by decide)) (tc (fun _=>quick 2449348436718451 0 (by decide)) (ce (by decide))))

private lemma entry348 : certified 322969603880847 306700687823616 [47] := branch (tc (fun _=>quick 12755007792707 0 (by decide)) (ce (by decide)))

private lemma entry349 : certified 336076590927 308862726912 [31, 47] := branch (tc entry347 (tc entry348 (ce (by decide))))

private lemma entry350 : certified 302132855243373 286624624066560 [47] := branch (tc (fun _=>quick 3093145053092353 0 (by decide)) (ce (by decide)))

private lemma entry351 : certified 9746221136883 8957019502080 [31, 47] := branch (tc entry350 (ce (by decide)))

private lemma entry352 : certified 8761852802057817 8312114111422464 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry353 : certified 282640412969607 259753565981952 [31, 47] := branch (tc entry352 (ce (by decide)))

private lemma entry354 : certified 475167 421632 [29, 31, 47] := branch (tc entry337 (tc entry342 (tc entry346 (tc entry349 (tc entry351 (tc entry353 (ce (by decide))))))))

private lemma entry355 : certified 7261977261 6903521280 [47] := branch (tc (fun _=>quick 23563811009 0 (by decide)) (tc (fun _=>quick 3416030751247 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry356 : certified 225121295091 214224894720 [47] := branch (tc (fun _=>quick 1011123866399 0 (by decide)) (tc (fun _=>quick 62178638577937 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry357 : certified 6978760147821 6641187471360 [47] := branch (tc (fun _=>quick 32316377429249 0 (by decide)) (tc (fun _=>quick 2458727657447887 0 (by decide)) (ce (by decide))))

private lemma entry358 : certified 216341564582451 205877027347200 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry359 : certified 6706588502055981 6382188063498240 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry360 : certified 234257331 215735040 [31, 47] := branch (tc entry355 (tc entry356 (tc entry357 (tc entry358 (tc entry359 (ce (by decide)))))))

private lemma entry361 : certified 210597340569 200432234496 [47] := branch (tc (fun _=>quick 2744065589749 0 (by decide)) (tc (fun _=>quick 71976597422875 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry362 : certified 6528517557639 6219662776704 [47] := branch (tc (fun _=>quick 24185645276011 0 (by decide)) (tc (fun _=>quick 4118240123960069 0 (by decide)) (ce (by decide))))

private lemma entry363 : certified 202384044286809 192815809585152 [47] := branch (tc (fun _=>quick 2281408060652341 0 (by decide)) (ce (by decide)))

private lemma entry364 : certified 6273905372891079 5977296360647040 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry365 : certified 6793462599 6263507328 [31, 47] := branch (tc entry361 (tc entry362 (tc entry363 (tc entry364 (ce (by decide))))))

private lemma entry366 : certified 6107322876501 5812764917760 [47] := branch (tc (fun _=>quick 17913262051769 0 (by decide)) (tc (fun _=>quick 4343423483030167 0 (by decide)) (ce (by decide))))

private lemma entry367 : certified 189327009171531 180377361354240 [47] := branch (tc (fun _=>quick 447879483011879 0 (by decide)) (ce (by decide)))

private lemma entry368 : certified 5869137284317461 5591879850885120 [47] := branch (tc (fun _=>quick 9687169811229689 0 (by decide)) (ce (by decide)))

private lemma entry369 : certified 197010415371 181648903680 [31, 47] := branch (tc entry366 (tc entry367 (tc entry368 (ce (by decide)))))

private lemma entry370 : certified 177112363418529 168570412732416 [47] := branch (tc (fun _=>quick 636139680161101 0 (by decide)) (tc (fun _=>quick 89105986852998979 0 (by decide)) (ce (by decide))))

private lemma entry371 : certified 5490483265974399 5230950620102784 [47] := branch (tc (fun _=>quick 33372992457239827 0 (by decide)) (ce (by decide)))

private lemma entry372 : certified 5713302045759 5267825397888 [31, 47] := branch (tc entry370 (tc entry371 (ce (by decide))))

private lemma entry373 : certified 5136258539137341 4888542199357440 [47] := branch (tc (fun _=>quick 70935144491657969 0 (by decide)) (ce (by decide)))

private lemma entry374 : certified 165685759327011 152766943729920 [31, 47] := branch (tc entry373 (ce (by decide)))

private lemma entry375 : certified 8077839 7191168 [29, 31, 47] := branch (tc entry360 (tc entry365 (tc entry369 (tc entry372 (tc entry374 (ce (by decide)))))))

private lemma entry376 : certified 123453613437 117382348800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry377 : certified 3827062016547 3642521011200 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry378 : certified 118638922512957 112921819545600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry379 : certified 3677806597901667 3500580074112000 [47] := branch (tc (fun _=>quick 957 0 (by decide)) (ce (by decide)))

private lemma entry380 : certified 3982374627 3668198400 [31, 47] := branch (tc entry376 (tc entry377 (tc entry378 (tc entry379 (ce (by decide))))))

private lemma entry381 : certified 3580154789673 3408000860160 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry382 : certified 110984798479863 105754526691840 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry383 : certified 3440528752875753 3278496827473920 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry384 : certified 115488864183 106500026880 [31, 47] := branch (tc entry381 (tc entry382 (tc entry383 (ce (by decide)))))

private lemma entry385 : certified 103824488900517 98835937689600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry386 : certified 3218559155916027 3067002691430400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry387 : certified 3349177061307 3088623052800 [31, 47] := branch (tc entry385 (tc entry386 (ce (by decide))))

private lemma entry388 : certified 3010910178114993 2866246105743360 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry389 : certified 97126134777903 89570190804480 [31, 47] := branch (tc entry388 (ce (by decide)))

private lemma entry390 : certified 137323263 122273280 [29, 31, 47] := branch (tc entry380 (tc entry384 (tc entry387 (tc entry389 (ce (by decide))))))

private lemma entry391 : certified 2098711428429 1995522416640 [47] := branch (tc (fun _=>quick 28457519358881 0 (by decide)) (tc (fun _=>quick 264155964544303 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry392 : certified 65060054281299 61923554991360 [47] := branch (tc (fun _=>quick 513445387117631 0 (by decide)) (tc (fun _=>quick 38857634534518513 0 (by decide)) (ce (by decide))))

private lemma entry393 : certified 2016861682720269 1919692564807680 [47] := branch (tc (fun _=>quick 16530347584100321 0 (by decide)) (ce (by decide)))

private lemma entry394 : certified 67700368659 62360075520 [31, 47] := branch (tc entry391 (tc entry392 (tc entry393 (ce (by decide)))))

private lemma entry395 : certified 60862631424441 57936667496448 [47] := branch (tc (fun _=>quick 385626267542101 0 (by decide)) (tc (fun _=>quick 10906461778800827 0 (by decide)) (ce (by decide))))

private lemma entry396 : certified 1886741574157671 1797847213249152 [47] := branch (tc (fun _=>quick 10444777555894027 0 (by decide)) (ce (by decide)))

private lemma entry397 : certified 1963310691111 1810520859264 [31, 47] := branch (tc entry395 (tc entry396 (ce (by decide))))

private lemma entry398 : certified 1765016311308789 1680229874810880 [47] := branch (tc (fun _=>quick 1533050630751641 0 (by decide)) (ce (by decide)))

private lemma entry399 : certified 56936010042219 52507183587840 [31, 47] := branch (tc entry398 (ce (by decide)))

private lemma entry400 : certified 2334495471 2078669184 [29, 31, 47] := branch (tc entry394 (tc entry397 (tc entry399 (ce (by decide)))))

private lemma entry401 : certified 35678094283293 33923903569920 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry402 : certified 1106020922782083 1052701132654080 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry403 : certified 1150906267203 1060121986560 [31, 47] := branch (tc entry401 (tc entry402 (ce (by decide))))

private lemma entry404 : certified 1034664734215497 984924000313344 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry405 : certified 33376281748887 30778875009792 [31, 47] := branch (tc entry404 (ce (by decide)))

private lemma entry406 : certified 39686423007 35337399552 [29, 31, 47] := branch (tc entry403 (tc entry405 (ce (by decide))))

private lemma entry407 : certified 606527602815981 576706383175680 [47] := branch (tc (fun _=>quick 5102061089477249 0 (by decide)) (ce (by decide)))

private lemma entry408 : certified 19565406542451 18022074474240 [31, 47] := branch (tc entry407 (ce (by decide)))

private lemma entry409 : certified 674669191119 600735815808 [29, 31, 47] := branch (tc entry408 (ce (by decide)))

private lemma entry410 : certified 27951 23424 [17, 29, 31, 47] := branch (tc entry354 (tc entry375 (tc entry390 (tc entry400 (tc entry406 (tc entry409 (ce (by decide))))))))

private lemma entry411 : certified 4698926463 4452710400 [47] := branch (tc (fun _=>quick 4985211923 0 (by decide)) (tc (fun _=>quick 836078761309 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry412 : certified 145666720353 138173169600 [47] := branch (tc (fun _=>quick 1753379624333 0 (by decide)) (tc (fun _=>quick 73819818612739 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry413 : certified 4515668330943 4283507404800 [47] := branch (tc (fun _=>quick 30272653407443 0 (by decide)) (tc (fun _=>quick 931593041651869 0 (by decide)) (ce (by decide))))

private lemma entry414 : certified 139985718259233 132788868696000 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))

private lemma entry415 : certified 4339557266036223 4116455068723200 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry416 : certified 151578273 139147200 [31, 47] := branch (tc entry411 (tc entry412 (tc entry413 (tc entry414 (tc entry415 (ce (by decide)))))))

private lemma entry417 : certified 136268867427 129277025280 [47] := branch (tc (fun _=>quick 750929585647 0 (by decide)) (tc (fun _=>quick 84231249040961 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry418 : certified 4224334890237 4011627690720 [47] := branch (tc (fun _=>quick 48753321612337 0 (by decide)) (tc (fun _=>quick 2818337994009311 0 (by decide)) (ce (by decide))))

private lemma entry419 : certified 130954381597347 124364498319360 [47] := branch (tc (fun _=>quick 1509547485418927 0 (by decide)) (tc (fun _=>quick 59643285541632641 0 (by decide)) (ce (by decide))))

private lemma entry420 : certified 4059585829517757 3855303487807200 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry421 : certified 4395769917 4039907040 [31, 47] := branch (tc entry417 (tc entry418 (tc entry419 (tc entry420 (ce (by decide))))))

private lemma entry422 : certified 3951797155383 3749182156800 [47] := branch (tc (fun _=>quick 25345786542203 0 (by decide)) (tc (fun _=>quick 954852375653749 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry423 : certified 122505711816873 116341808803200 [47] := branch (tc (fun _=>quick 804170589131813 0 (by decide)) (tc (fun _=>quick 21344791388031979 0 (by decide)) (ce (by decide))))

private lemma entry424 : certified 3797677066323063 3606713234841600 [47] := branch (tc (fun _=>quick 30447349243140923 0 (by decide)) (ce (by decide)))

private lemma entry425 : certified 127477327593 117161942400 [31, 47] := branch (tc entry422 (tc entry423 (tc entry424 (ce (by decide)))))

private lemma entry426 : certified 114602117506107 108726430970880 [47] := branch (tc (fun _=>quick 1108081644201847 0 (by decide)) (tc (fun _=>quick 80564414943114041 0 (by decide)) (ce (by decide))))

private lemma entry427 : certified 3552665642689317 3373917061065120 [47] := branch (tc (fun _=>quick 24951633782623657 0 (by decide)) (ce (by decide)))

private lemma entry428 : certified 3696842500197 3397700967840 [31, 47] := branch (tc entry426 (tc entry427 (ce (by decide))))

private lemma entry429 : certified 3323461407677103 3153066646579200 [47] := branch (tc (fun _=>quick 3272456854002083 0 (by decide)) (ce (by decide)))

private lemma entry430 : certified 107208432505713 98533332705600 [31, 47] := branch (tc entry429 (ce (by decide)))

private lemma entry431 : certified 5226837 4638240 [29, 31, 47] := branch (tc entry416 (tc entry421 (tc entry425 (tc entry428 (tc entry430 (ce (by decide)))))))

private lemma entry432 : certified 79881749871 75943449600 [47] := branch (tc (fun _=>quick 503187598819 0 (by decide)) (tc (fun _=>quick 17050584948877 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry433 : certified 2476334246001 2356620170400 [47] := branch (tc (fun _=>quick 25592025852349 0 (by decide)) (tc (fun _=>quick 1162425109668467 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry434 : certified 76766361626031 73057598515200 [47] := branch (tc (fun _=>quick 213212430076579 0 (by decide)) (tc (fun _=>quick 44666045382314957 0 (by decide)) (ce (by decide))))

private lemma entry435 : certified 2379757210406961 2264787927204000 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry436 : certified 2576830641 2373232800 [31, 47] := branch (tc entry432 (tc entry433 (tc entry434 (tc entry435 (ce (by decide))))))

private lemma entry437 : certified 2316570746259 2204891486720 [47] := branch (tc (fun _=>quick 179363988991 0 (by decide)) (tc (fun _=>quick 29746395033393 9915465011131 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry438 : certified 71813693134029 68420538947280 [47] := branch (tc (fun _=>quick 240943525008161 0 (by decide)) (tc (fun _=>quick 26006872266142383 0 (by decide)) (ce (by decide))))

private lemma entry439 : certified 2226224487154899 2121105610224640 [47] := branch (tc (fun _=>quick 30397969547065791 0 (by decide)) (ce (by decide)))

private lemma entry440 : certified 74728088589 68902858960 [31, 47] := branch (tc entry437 (tc entry438 (tc entry439 (ce (by decide)))))

private lemma entry441 : certified 67180551641511 63944384563200 [47] := branch (tc (fun _=>quick 824840735603659 0 (by decide)) (tc (fun _=>quick 40853975706274597 0 (by decide)) (ce (by decide))))

private lemma entry442 : certified 2082597100886841 1984274183476800 [47] := branch (tc (fun _=>quick 29587477932607189 0 (by decide)) (ce (by decide)))

private lemma entry443 : certified 2167114569081 1998262017600 [31, 47] := branch (tc entry441 (tc entry442 (ce (by decide))))

private lemma entry444 : certified 1948235997603819 1854389683781120 [47] := branch (tc (fun _=>quick 10963407059916551 0 (by decide)) (ce (by decide)))

private lemma entry445 : certified 62846322503349 57949677618160 [31, 47] := branch (tc entry444 (ce (by decide)))

private lemma entry446 : certified 88856229 79107760 [29, 31, 47] := branch (tc entry436 (tc entry440 (tc entry443 (tc entry445 (ce (by decide))))))

private lemma entry447 : certified 1357989747807 1291286016000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry448 : certified 42097682182017 40070219184000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry449 : certified 1305028147642527 1242217147392000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry450 : certified 43806120897 40352688000 [31, 47] := branch (tc entry447 (tc entry448 (tc entry449 (ce (by decide)))))

private lemma entry451 : certified 39381702686403 37490337331200 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry452 : certified 1220832783278493 1163372030308800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry453 : certified 1270377506013 1171573041600 [31, 47] := branch (tc entry451 (tc entry452 (ce (by decide))))

private lemma entry454 : certified 1142069377905687 1087262825472000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry455 : certified 36840947674377 33976963296000 [31, 47] := branch (tc entry454 (ce (by decide)))

private lemma entry456 : certified 1510555893 1345089600 [29, 31, 47] := branch (tc entry450 (tc entry453 (tc entry455 (ce (by decide)))))

private lemma entry457 : certified 23085825712719 21952109644800 [47] := branch (tc (fun _=>quick 234069630179971 0 (by decide)) (tc (fun _=>quick 4427318321638893 0 (by decide)) (ce (by decide))))

private lemma entry458 : certified 715660597094289 681201402415200 [47] := branch (tc (fun _=>quick 2448129532934941 0 (by decide)) (ce (by decide)))

private lemma entry459 : certified 744704055249 686003426400 [31, 47] := branch (tc entry457 (tc entry458 (ce (by decide))))

private lemma entry460 : certified 669488945668851 637342916687360 [47] := branch (tc (fun _=>quick 9692837495644959 0 (by decide)) (ce (by decide)))

private lemma entry461 : certified 21596417602221 19916966146480 [31, 47] := branch (tc entry460 (ce (by decide)))

private lemma entry462 : certified 25679450181 22866780880 [29, 31, 47] := branch (tc entry459 (tc entry461 (ce (by decide))))

private lemma entry463 : certified 392459037116223 373186111334400 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry464 : certified 12659968939233 11662065979200 [31, 47] := branch (tc entry463 (ce (by decide)))

private lemma entry465 : certified 436550653077 388735532640 [29, 31, 47] := branch (tc entry464 (ce (by decide)))

private lemma entry466 : certified 6671803630975791 6344164140057600 [47] := branch (tc (fun _=>quick 26410740631311139 0 (by decide)) (ce (by decide)))

private lemma entry467 : certified 215219471966961 198255129376800 [31, 47] := branch (tc entry466 (ce (by decide)))

private lemma entry468 : certified 7421361102309 6608504312560 [29, 31, 47] := branch (tc entry467 (ce (by decide)))

private lemma entry469 : certified 307461 257680 [17, 29, 31, 47] := branch (tc entry431 (tc entry446 (tc entry456 (tc entry462 (tc entry465 (tc entry468 (ce (by decide))))))))

private lemma entry470 : certified 51688191093 48980090880 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (ce (by decide))))))

private lemma entry471 : certified 1602333923883 1519913445120 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry472 : certified 49672351640373 47118847426560 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry473 : certified 1539842900851563 1460685800851200 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry474 : certified 1667361003 1530627840 [31, 47] := branch (tc entry470 (tc entry471 (tc entry472 (tc entry473 (ce (by decide))))))

private lemma entry475 : certified 1498957541697 1422055305216 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry476 : certified 46467683792607 44128153689984 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry477 : certified 1440498197570817 1368017203617792 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry478 : certified 48353469087 44439228288 [31, 47] := branch (tc entry475 (tc entry476 (tc entry477 (ce (by decide)))))

private lemma entry479 : certified 43469768709213 41241236520960 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry480 : certified 1347562829985603 1279767120791040 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry481 : certified 1402250603523 1288788641280 [31, 47] := branch (tc entry479 (tc entry480 (ce (by decide))))

private lemma entry482 : certified 1260623292567177 1195997491777536 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry483 : certified 40665267502167 37374921618048 [31, 47] := branch (tc entry482 (ce (by decide)))

private lemma entry484 : certified 57495207 51020928 [29, 31, 47] := branch (tc entry474 (tc entry478 (tc entry481 (tc entry483 (ce (by decide))))))

private lemma entry485 : certified 878699248581 835382661120 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry486 : certified 27239676706011 25922968202880 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry487 : certified 844429977886341 803638119997440 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry488 : certified 28345137051 26105708160 [31, 47] := branch (tc entry485 (tc entry486 (tc entry487 (ce (by decide)))))

private lemma entry489 : certified 25482278208849 24253943261184 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry490 : certified 789950624474319 752630176823616 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry491 : certified 822008974479 757935726912 [31, 47] := branch (tc entry489 (tc entry490 (ce (by decide))))

private lemma entry492 : certified 738986068056621 703392200663040 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry493 : certified 23838260259891 21981006270720 [31, 47] := branch (tc entry492 (ce (by decide)))

private lemma entry494 : certified 977418519 870190272 [29, 31, 47] := branch (tc entry488 (tc entry491 (tc entry493 (ce (by decide)))))

private lemma entry495 : certified 14937887225877 14204226355200 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry496 : certified 463074504002187 440774899084800 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry497 : certified 481867329867 443882073600 [31, 47] := branch (tc entry495 (tc entry496 (ce (by decide))))

private lemma entry498 : certified 433198729550433 412396038512640 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry499 : certified 13974152566143 12887376203520 [31, 47] := branch (tc entry498 (ce (by decide)))

private lemma entry500 : certified 16616114823 14796069120 [29, 31, 47] := branch (tc entry497 (tc entry499 (ce (by decide))))

private lemma entry501 : certified 253944082839909 241474569154560 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry502 : certified 7872266568037179 7493257724077440 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry503 : certified 8191744607739 7546080286080 [31, 47] := branch (tc entry501 (tc entry502 (ce (by decide))))

private lemma entry504 : certified 7364378402357361 7010811657787392 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry505 : certified 237560593624431 219087864305856 [31, 47] := branch (tc entry504 (ce (by decide)))

private lemma entry506 : certified 282473951991 251536009536 [29, 31, 47] := branch (tc entry503 (tc entry505 (ce (by decide))))

private lemma entry507 : certified 4317049408278453 4105070396743680 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry508 : certified 139259658331563 128283449898240 [31, 47] := branch (tc entry507 (ce (by decide)))

private lemma entry509 : certified 4802057183847 4276114996608 [29, 31, 47] := branch (tc entry508 (ce (by decide)))

private lemma entry510 : certified 3382071 2834496 [17, 29, 31, 47] := branch (tc entry484 (tc entry494 (tc entry500 (tc entry506 (tc entry509 (ce (by decide)))))))

private lemma entry511 : certified 568570102023 538781276160 [47] := branch (tc (fun _=>quick 7526002394603 0 (by decide)) (tc (fun _=>quick 379141170047749 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry512 : certified 17625673162713 16719056475840 [47] := branch (tc (fun _=>quick 219848284429493 0 (by decide)) (tc (fun _=>quick 9567622202647579 0 (by decide)) (ce (by decide))))

private lemma entry513 : certified 546395868044103 518307587665920 [47] := branch (tc (fun _=>quick 7743495674627243 0 (by decide)) (ce (by decide)))

private lemma entry514 : certified 18340971033 16836914880 [31, 47] := branch (tc entry511 (tc entry512 (tc entry513 (ce (by decide)))))

private lemma entry515 : certified 16488532958667 15642616384512 [47] := branch (tc (fun _=>quick 160224297504679 0 (by decide)) (tc (fun _=>quick 971919956945417 0 (by decide)) (ce (by decide))))

private lemma entry516 : certified 511144521718677 485409939681888 [47] := branch (tc (fun _=>quick 3455626939832185 0 (by decide)) (ce (by decide)))

private lemma entry517 : certified 531888159957 488831762016 [31, 47] := branch (tc entry515 (tc entry516 (ce (by decide))))

private lemma entry518 : certified 478167455801343 453653834526720 [47] := branch (tc (fun _=>quick 2817631298522003 0 (by decide)) (ce (by decide)))

private lemma entry519 : certified 15424756638753 14176682328960 [31, 47] := branch (tc entry518 (ce (by decide)))

private lemma entry520 : certified 632447277 561230496 [29, 31, 47] := branch (tc entry514 (tc entry517 (tc entry519 (ce (by decide)))))

private lemma entry521 : certified 9665691734391 9189213987840 [47] := branch (tc (fun _=>quick 86365994508859 0 (by decide)) (tc (fun _=>quick 4331391140692917 0 (by decide)) (ce (by decide))))

private lemma entry522 : certified 299636443766121 285152796560160 [47] := branch (tc (fun _=>quick 3350624153973349 0 (by decide)) (ce (by decide)))

private lemma entry523 : certified 311796507561 287162937120 [31, 47] := branch (tc entry521 (tc entry522 (ce (by decide))))

private lemma entry524 : certified 280305060297339 266793512780288 [47] := branch (tc (fun _=>quick 1021185296854071 0 (by decide)) (ce (by decide)))

private lemma entry525 : certified 8689456869217509 8278936193463312 [47] := branch (tc (fun _=>quick 56726562927000041 0 (by decide)) (ce (by decide)))

private lemma entry526 : certified 9042098719269 8337297274384 [31, 47] := branch (tc entry524 (tc entry525 (ce (by decide))))

private lemma entry527 : certified 8128846748622831 7737318177761280 [47] := branch (tc (fun _=>quick 45116018386351459 0 (by decide)) (ce (by decide)))

private lemma entry528 : certified 262220862858801 241791193055040 [31, 47] := branch (tc entry527 (ce (by decide)))

private lemma entry529 : certified 10751603709 9572097904 [29, 31, 47] := branch (tc entry523 (tc entry526 (tc entry528 (ce (by decide)))))

private lemma entry530 : certified 164316759484647 156246570086400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry531 : certified 5093819544024057 4848526377993600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry532 : certified 5300540628537 4882705315200 [31, 47] := branch (tc entry530 (tc entry531 (ce (by decide))))

private lemma entry533 : certified 4765186025054763 4536358751508480 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry534 : certified 153715678227573 141761210984640 [31, 47] := branch (tc entry533 (ce (by decide)))

private lemma entry535 : certified 182777263053 162756843840 [29, 31, 47] := branch (tc entry532 (tc entry534 (ce (by decide))))

private lemma entry536 : certified 2793384911238999 2656221623761920 [47] := branch (tc (fun _=>quick 37759887029439451 0 (by decide)) (ce (by decide)))

private lemma entry537 : certified 90109190685129 83006925742560 [31, 47] := branch (tc entry536 (ce (by decide)))

private lemma entry538 : certified 3107213471901 2766897524752 [29, 31, 47] := branch (tc entry537 (ce (by decide)))

private lemma entry539 : certified 37202781 31179472 [17, 29, 31, 47] := branch (tc entry520 (tc entry529 (tc entry535 (tc entry538 (ce (by decide))))))

private lemma entry540 : certified 6254271122253 5926594314240 [47] := branch (tc (fun _=>quick 51536002702753 0 (by decide)) (tc (fun _=>quick 1666637643332399 0 (by decide)) (ce (by decide))))

private lemma entry541 : certified 193882404789843 183909629813760 [47] := branch (tc (fun _=>quick 1311917746301503 0 (by decide)) (ce (by decide)))

private lemma entry542 : certified 6010354548485133 5701383730298880 [47] := branch (tc (fun _=>quick 19742606198526433 0 (by decide)) (ce (by decide)))

private lemma entry543 : certified 201750681363 185206072320 [31, 47] := branch (tc entry540 (tc entry541 (tc entry542 (ce (by decide)))))

private lemma entry544 : certified 181373862545337 172068788256768 [47] := branch (tc (fun _=>quick 2498085877408853 0 (by decide)) (tc (fun _=>quick 105084671322889915 0 (by decide)) (ce (by decide))))

private lemma entry545 : certified 5622589738905447 5339509585592832 [47] := branch (tc (fun _=>quick 10418587225988363 0 (by decide)) (ce (by decide)))

private lemma entry546 : certified 5850769759527 5377149633024 [31, 47] := branch (tc entry544 (tc entry545 (ce (by decide))))

private lemma entry547 : certified 5259842013814773 4990192412590080 [47] := branch (tc (fun _=>quick 49145044444000153 0 (by decide)) (ce (by decide)))

private lemma entry548 : certified 169672323026283 155943512893440 [31, 47] := branch (tc entry547 (ce (by decide)))

private lemma entry549 : certified 6956920047 6173535744 [29, 31, 47] := branch (tc entry543 (tc entry546 (tc entry548 (ce (by decide)))))

private lemma entry550 : certified 106322609078301 101081358581760 [47] := branch (tc (fun _=>quick 20075330213009 0 (by decide)) (tc (fun _=>quick 15354040303093567 0 (by decide)) (ce (by decide))))

private lemma entry551 : certified 3296000881427331 3136680908490240 [47] := branch (tc (fun _=>quick 27858343947531599 0 (by decide)) (ce (by decide)))

private lemma entry552 : certified 3429761583171 3158792455680 [31, 47] := branch (tc entry550 (tc entry551 (ce (by decide))))

private lemma entry553 : certified 3083355663270729 2934728777490432 [47] := branch (tc (fun _=>quick 21415998015742981 0 (by decide)) (ce (by decide)))

private lemma entry554 : certified 99463085911959 91710274296576 [31, 47] := branch (tc entry553 (ce (by decide)))

private lemma entry555 : certified 118267640799 105293081856 [29, 31, 47] := branch (tc entry552 (tc entry554 (ce (by decide))))

private lemma entry556 : certified 1807484354331117 1718712351129600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry557 : certified 58305946913907 53709760972800 [31, 47] := branch (tc entry556 (ce (by decide)))

private lemma entry558 : certified 2010549893583 1790325365760 [29, 31, 47] := branch (tc entry557 (ce (by decide)))

private lemma entry559 : certified 409230591 342974208 [17, 29, 31, 47] := branch (tc entry549 (tc entry555 (tc entry558 (ce (by decide)))))

private lemma entry560 : certified 68796982344783 65192537733120 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry561 : certified 2132706452688273 2023005936530880 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry562 : certified 2219257494993 2037266804160 [31, 47] := branch (tc entry560 (tc entry561 (ce (by decide))))

private lemma entry563 : certified 1995112487998707 1892756678851584 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry564 : certified 64358467354797 59148646214112 [31, 47] := branch (tc entry563 (ce (by decide)))

private lemma entry565 : certified 76526120517 67908893472 [29, 31, 47] := branch (tc entry562 (tc entry564 (ce (by decide))))

private lemma entry566 : certified 1169548699861311 1111894949114880 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry567 : certified 37727377414881 34746717159840 [31, 47] := branch (tc entry566 (ce (by decide)))

private lemma entry568 : certified 1300944048789 1158223905328 [29, 31, 47] := branch (tc entry567 (ce (by decide)))

private lemma entry569 : certified 4501536501 3772716304 [17, 29, 31, 47] := branch (tc entry565 (tc entry568 (ce (by decide))))

private lemma entry570 : certified 756766805792613 717117915340800 [47] := branch (tc (fun _=>quick 979898928237673 0 (by decide)) (ce (by decide)))

private lemma entry571 : certified 24411832444923 22409934854400 [31, 47] := branch (tc entry570 (ce (by decide)))

private lemma entry572 : certified 841787325687 746997828480 [29, 31, 47] := branch (tc entry571 (ce (by decide)))

private lemma entry573 : certified 49516901511 41499879360 [17, 29, 31, 47] := branch (tc entry572 (ce (by decide)))

private lemma entry574 : certified 8324434863718743 7888297069025280 [47] := branch (tc (fun _=>quick 73143546717104603 0 (by decide)) (ce (by decide)))

private lemma entry575 : certified 268530156894153 246509283407040 [31, 47] := branch (tc entry574 (ce (by decide)))

private lemma entry576 : certified 9259660582557 8216976113568 [29, 31, 47] := branch (tc entry575 (ce (by decide)))

private lemma entry577 : certified 544685916621 456498672976 [17, 29, 31, 47] := branch (tc entry576 (ce (by decide)))

private lemma entry578 : certified 21 16 [11, 17, 29, 31, 47] := branch (tc entry217 (tc entry319 (tc entry410 (tc entry469 (tc entry510 (tc entry539 (tc entry559 (tc entry569 (tc entry573 (tc entry577 (ce (by decide))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry579 : safe 1161492717 1134673920 1 49 19 :=
  scan_sound 1161492717 1134673920 1 49 [(7,0),(3,0),(28940243,0),(5,0),(3,0),(7026358301,0),(93,0),(3,0),(5,0),(51,0),(3,0),(14596569689,0),(19180939063,1),(3,0),(7,0),(27557999521,1),(3,0),(21,0),(5,0)] (by decide)
private lemma entry580 : barrier 1161492717 1134673920 1 := block (n:=19) entry579 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry581 : safe 1161492717 1134673920 2 49 19 :=
  scan_sound 1161492717 1134673920 2 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(745888332679,0),(931540256119,0),(3,0),(5,0),(4557,0),(3,0),(326256533599,0),(530145110911,0),(3,0),(7,0),(147,0),(3,0),(2536619085271,0),(5,0)] (by decide)
private lemma entry582 : barrier 1161492717 1134673920 2 := block (n:=19) entry581 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry583 : safe 1161492717 1134673920 3 49 19 :=
  scan_sound 1161492717 1134673920 3 49 [(7,0),(3,0),(9421173735467,0),(5,0),(3,0),(52763786570021,0),(93,0),(3,0),(5,0),(51,0),(3,0),(63803474166569,0),(53846653787527,0),(3,0),(7,0),(114732132098881,0),(3,0),(21,0),(5,0)] (by decide)
private lemma entry584 : barrier 1161492717 1134673920 3 := block (n:=19) entry583 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry585 : safe 1161492717 1134673920 4 49 19 :=
  scan_sound 1161492717 1134673920 4 49 [(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(4238968646988799,0),(3,0),(5,0),(2583284972833279,0),(3,0),(33,0),(9470828572512079,0),(3,0),(7,0),(13103729392430959,0),(3,0),(1226461307284159,0),(5,0)] (by decide)
private lemma entry586 : barrier 1161492717 1134673920 4 := block (n:=19) entry585 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry587 : safe 1161492717 1134673920 5 49 19 :=
  scan_sound 1161492717 1134673920 5 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(21,0),(651,0),(3,0),(5,0),(77469,0),(3,0),(97683245322951929,0),(21,0),(3,0),(7,0),(147,0),(3,0),(21,0),(5,0)] (by decide)
private lemma entry588 : barrier 1161492717 1134673920 5 := block (n:=19) entry587 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry589 : safe 1161492717 1134673920 6 49 1 :=
  scan_sound 1161492717 1134673920 6 49 [(7,0)] (by decide)
private lemma entry590 : barrier 1161492717 1134673920 6 := block (n:=1) entry589 (by decide)
private lemma entry591 : certified 1161492717 1134673920 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry580
  · exact entry582
  · exact entry584
  · exact entry586
  · exact entry588
  · exact entry590

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry592 : safe 54590157699 53353313280 1 49 20 :=
  scan_sound 54590157699 53353313280 1 49 [(7,0),(3,0),(407360624029,0),(5,0),(3,0),(51240000883,0),(5673,0),(3,0),(5,0),(51,0),(3,0),(628714710007,0),(1074372276089,0),(3,0),(7,0),(808176420143,0),(3,0),(21,0),(5,0),(3,0)] (by decide)
private lemma entry593 : barrier 54590157699 53353313280 1 := block (n:=20) entry592 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry594 : safe 54590157699 53353313280 2 49 20 :=
  scan_sound 54590157699 53353313280 2 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(31061238306857,0),(183,0),(3,0),(5,0),(4557,0),(3,0),(5029326770897,0),(55140871168433,0),(3,0),(7,0),(147,0),(3,0),(52111443698393,0),(5,0),(3,0)] (by decide)
private lemma entry595 : barrier 54590157699 53353313280 2 := block (n:=20) entry594 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry596 : safe 54590157699 53353313280 3 49 20 :=
  scan_sound 54590157699 53353313280 3 49 [(7,0),(3,0),(2000747569624261,0),(5,0),(3,0),(850153258296043,0),(5673,0),(3,0),(5,0),(51,0),(3,0),(694818894742567,0),(5868867265497641,0),(3,0),(7,0),(996270369703823,0),(3,0),(21,0),(5,0),(3,0)] (by decide)
private lemma entry597 : barrier 54590157699 53353313280 3 := block (n:=20) entry596 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry598 : safe 54590157699 53353313280 4 49 20 :=
  scan_sound 54590157699 53353313280 4 49 [(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(183,0),(3,0),(5,0),(180152441088963377,0),(3,0),(33,0),(251793568609721057,0),(3,0),(7,0),(70285959365269697,0),(3,0),(127288284091544177,0),(5,0),(3,0)] (by decide)
private lemma entry599 : barrier 54590157699 53353313280 4 := block (n:=20) entry598 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry600 : safe 54590157699 53353313280 5 49 2 :=
  scan_sound 54590157699 53353313280 5 49 [(7,0),(3,0)] (by decide)
private lemma entry601 : barrier 54590157699 53353313280 5 := block (n:=2) entry600 (by decide)
private lemma entry602 : barrier 54590157699 53353313280 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry603 : certified 54590157699 53353313280 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry593
  · exact entry595
  · exact entry597
  · exact entry599
  · exact entry601
  · exact entry602

private lemma entry604 : certified 24712611 23639040 [47] := branch (tc entry591 (tc entry603 (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 47382282728282177 0 (by decide)) (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry605 : safe 36006274227 35210350080 1 49 21 :=
  scan_sound 36006274227 35210350080 1 49 [(7,0),(3,0),(464279304653,0),(5,0),(3,0),(80477384771,0),(93,0),(3,0),(5,0),(51,0),(3,0),(638175901319,0),(127103617513,0),(3,0),(7,0),(523632022591,0),(3,0),(21,0),(5,0),(3,0),(397541239001,0)] (by decide)
private lemma entry606 : barrier 36006274227 35210350080 1 := block (n:=21) entry605 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry607 : safe 36006274227 35210350080 2 49 21 :=
  scan_sound 36006274227 35210350080 2 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(10449488356249,0),(20037062903209,0),(3,0),(5,0),(4557,0),(3,0),(17894854392769,0),(37730033200801,0),(3,0),(7,0),(147,0),(3,0),(55429174318921,0),(5,0),(3,0),(56949229634689,0)] (by decide)
private lemma entry608 : barrier 36006274227 35210350080 2 := block (n:=21) entry607 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry609 : safe 36006274227 35210350080 3 49 21 :=
  scan_sound 36006274227 35210350080 3 49 [(7,0),(3,0),(163916842135157,0),(5,0),(3,0),(162208775327291,0),(93,0),(3,0),(5,0),(51,0),(3,0),(1801689922040759,0),(3655127546078617,0),(3,0),(7,0),(5162981483425951,0),(3,0),(21,0),(5,0),(3,0),(51,0)] (by decide)
private lemma entry610 : barrier 36006274227 35210350080 3 := block (n:=21) entry609 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry611 : safe 36006274227 35210350080 4 49 21 :=
  scan_sound 36006274227 35210350080 4 49 [(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(128044402856452129,0),(3,0),(5,0),(206918968207430689,0),(3,0),(33,0),(206382971879498449,0),(3,0),(7,0),(241756817585984689,0),(3,0),(518125311757093729,0),(5,0),(3,0),(333031882889424529,0)] (by decide)
private lemma entry612 : barrier 36006274227 35210350080 4 := block (n:=21) entry611 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry613 : safe 36006274227 35210350080 5 49 4 :=
  scan_sound 36006274227 35210350080 5 49 [(7,0),(3,0),(21,0),(5,0)] (by decide)
private lemma entry614 : barrier 36006274227 35210350080 5 := block (n:=4) entry613 (by decide)
private lemma entry615 : barrier 36006274227 35210350080 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry616 : certified 36006274227 35210350080 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry606
  · exact entry608
  · exact entry610
  · exact entry612
  · exact entry614
  · exact entry615

private lemma entry617 : certified 766090941 733548960 [47] := branch (tc entry616 (tc (fun _=>quick 75954075647 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry618 : certified 23748819171 22740756480 [47] := branch (tc (fun _=>quick 266664529519 0 (by decide)) (tc (fun _=>quick 2435709017537 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry619 : certified 736213394301 704964189600 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 561 0 (by decide)) (ce (by decide)))))

private lemma entry620 : certified 22822615223331 21853890616320 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry621 : certified 707501071923261 677470609844640 [47] := branch (tc (fun _=>quick 9432144604609009 0 (by decide)) (ce (by decide)))

private lemma entry622 : certified 797181 738720 [31, 47] := branch (tc entry604 (tc entry617 (tc entry618 (tc entry619 (tc entry620 (tc entry621 (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry623 : safe 33683288793 32943366144 1 49 21 :=
  scan_sound 33683288793 32943366144 1 49 [(7,0),(3,0),(204852679855,0),(5,0),(3,0),(175086409729,0),(93,0),(3,0),(5,0),(3417,0),(3,0),(258708162157,0),(134588583011,0),(3,0),(7,0),(22339531349,0),(3,0),(21,0),(5,0),(3,0),(341860129459,0)] (by decide)
private lemma entry624 : barrier 33683288793 32943366144 1 := block (n:=21) entry623 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry625 : safe 33683288793 32943366144 2 49 21 :=
  scan_sound 33683288793 32943366144 2 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(30855639744755,0),(979426119587,0),(3,0),(5,0),(305319,0),(3,0),(27518778364331,0),(15772389629771,0),(3,0),(7,0),(147,0),(3,0),(36422414371715,0),(5,0),(3,0),(82159167418859,0)] (by decide)
private lemma entry626 : barrier 33683288793 32943366144 2 := block (n:=21) entry625 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry627 : safe 33683288793 32943366144 3 49 21 :=
  scan_sound 33683288793 32943366144 3 49 [(7,0),(3,0),(1639289743662823,0),(5,0),(3,0),(467121461644969,0),(93,0),(3,0),(5,0),(3417,0),(3,0),(2359736256723325,0),(3826849929997043,0),(3,0),(7,0),(3160043389701749,0),(3,0),(21,0),(5,0),(3,0),(51,0)] (by decide)
private lemma entry628 : barrier 33683288793 32943366144 3 := block (n:=21) entry627 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry629 : safe 33683288793 32943366144 4 49 21 :=
  scan_sound 33683288793 32943366144 4 49 [(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(108764315723866571,0),(3,0),(5,0),(201,0),(3,0),(33,0),(208089543030098267,0),(3,0),(7,0),(15561256526860283,0),(3,0),(178744001210611595,0),(5,0),(3,0),(141972534963353243,0)] (by decide)
private lemma entry630 : barrier 33683288793 32943366144 4 := block (n:=21) entry629 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry631 : safe 33683288793 32943366144 5 49 4 :=
  scan_sound 33683288793 32943366144 5 49 [(7,0),(3,0),(21,0),(5,0)] (by decide)
private lemma entry632 : barrier 33683288793 32943366144 5 := block (n:=4) entry631 (by decide)
private lemma entry633 : barrier 33683288793 32943366144 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry634 : certified 33683288793 32943366144 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry624
  · exact entry626
  · exact entry628
  · exact entry630
  · exact entry632
  · exact entry633

private lemma entry635 : certified 716665719 686320128 [47] := branch (tc entry634 (tc (fun _=>quick 207601056181 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry636 : certified 22216637289 21297371472 [47] := branch (tc (fun _=>quick 91433964389 0 (by decide)) (tc (fun _=>quick 112359435739 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry637 : certified 688715755959 660239963136 [47] := branch (tc (fun _=>quick 5680687717115 0 (by decide)) (tc (fun _=>quick 436118051565301 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry638 : certified 21350188434729 20467460304720 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))

private lemma entry639 : certified 661855841476599 634491290893824 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry640 : certified 23118249 21447504 [31, 47] := branch (tc entry635 (tc entry636 (tc entry637 (tc entry638 (tc entry639 (ce (by decide)))))))

private lemma entry641 : certified 20783305851 19904071680 [47] := branch (tc (fun _=>quick 86705662519 0 (by decide)) (tc (fun _=>quick 2583162920057 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry642 : certified 644282481381 617648224320 [47] := branch (tc (fun _=>quick 5349608470249 0 (by decide)) (tc (fun _=>quick 198102930980327 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry643 : certified 19972756922811 19147716956160 [47] := branch (tc (fun _=>quick 200214588034039 0 (by decide)) (tc (fun _=>quick 2016807156414137 0 (by decide)) (ce (by decide))))

private lemma entry644 : certified 619155464607141 593579847643200 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry645 : certified 670429221 622002240 [31, 47] := branch (tc entry641 (tc entry642 (tc entry643 (tc entry644 (ce (by decide))))))

private lemma entry646 : certified 602715869679 577218866688 [47] := branch (tc (fun _=>quick 2361367858019 0 (by decide)) (tc (fun _=>quick 22778746464013 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry647 : certified 18684191960049 17911822956912 [47] := branch (tc (fun _=>quick 96937222979645 0 (by decide)) (tc (fun _=>quick 5540626813952803 0 (by decide)) (ce (by decide))))

private lemma entry648 : certified 579209950761519 555284549753856 [47] := branch (tc (fun _=>quick 7602492686592035 0 (by decide)) (ce (by decide)))

private lemma entry649 : certified 19442447409 18038089584 [31, 47] := branch (tc entry646 (tc entry647 (tc entry648 (ce (by decide)))))

private lemma entry650 : certified 17478760220691 16739347921920 [47] := branch (tc (fun _=>quick 187932905947519 0 (by decide)) (tc (fun _=>quick 7024077447069617 0 (by decide)) (ce (by decide))))

private lemma entry651 : certified 541841566841421 519442890202080 [47] := branch (tc (fun _=>quick 2230775688524449 0 (by decide)) (ce (by decide)))

private lemma entry652 : certified 563830974861 523104622560 [31, 47] := branch (tc entry650 (tc entry651 (ce (by decide))))

private lemma entry653 : certified 506884046400039 485441090523648 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry654 : certified 16351098270969 15170034078864 [31, 47] := branch (tc entry653 (ce (by decide)))

private lemma entry655 : certified 27489 24624 [29, 31, 47] := branch (tc entry622 (tc entry640 (tc entry645 (tc entry649 (tc entry652 (tc entry654 (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry656 : safe 19745376189 19352494080 1 49 26 :=
  scan_sound 19745376189 19352494080 1 49 [(7,0),(3,0),(174341012899,0),(5,0),(3,0),(76577375053,0),(93,0),(3,0),(5,0),(51,0),(3,0),(391809408457,0),(331412339399,0),(3,0),(7,0),(111083719313,0),(3,0),(21,0),(5,0),(3,0),(450861283543,0),(7,0),(3,0),(5,0),(147,0),(3,0)] (by decide)
private lemma entry657 : barrier 19745376189 19352494080 1 := block (n:=26) entry656 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry658 : safe 19745376189 19352494080 2 49 26 :=
  scan_sound 19745376189 19352494080 2 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(7453757520407,0),(14002990716167,0),(3,0),(5,0),(4557,0),(3,0),(22372367903087,0),(12492819202703,0),(3,0),(7,0),(147,0),(3,0),(42519356020583,0),(5,0),(3,0),(41349531262127,0),(7,0),(3,0),(5,0),(52292011353983,0),(3,0)] (by decide)
private lemma entry659 : barrier 19745376189 19352494080 2 := block (n:=26) entry658 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry660 : safe 19745376189 19352494080 3 49 26 :=
  scan_sound 19745376189 19352494080 3 49 [(7,0),(3,0),(742896577558651,0),(5,0),(3,0),(798197059398613,0),(93,0),(3,0),(5,0),(51,0),(3,0),(311118066690457,0),(425354796407831,0),(3,0),(7,0),(919621854060593,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(147,0),(3,0)] (by decide)
private lemma entry661 : barrier 19745376189 19352494080 3 := block (n:=26) entry660 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry662 : safe 19745376189 19352494080 4 49 26 :=
  scan_sound 19745376189 19352494080 4 49 [(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(51663636152460047,0),(3,0),(5,0),(89432370182035727,0),(3,0),(33,0),(81449863450106207,0),(3,0),(7,0),(38999135998293887,0),(3,0),(298432466779762127,0),(5,0),(3,0),(308338365968315807,0),(7,0),(3,0),(5,0),(1023,0),(3,0)] (by decide)
private lemma entry663 : barrier 19745376189 19352494080 4 := block (n:=26) entry662 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry664 : safe 19745376189 19352494080 5 49 6 :=
  scan_sound 19745376189 19352494080 5 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(21,0)] (by decide)
private lemma entry665 : barrier 19745376189 19352494080 5 := block (n:=6) entry664 (by decide)
private lemma entry666 : barrier 19745376189 19352494080 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry667 : certified 19745376189 19352494080 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry657
  · exact entry659
  · exact entry661
  · exact entry663
  · exact entry665
  · exact entry666

private lemma entry668 : certified 420114387 403176960 [47] := branch (tc entry667 (tc (fun _=>quick 85946682481 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry669 : certified 13023545997 12511085040 [47] := branch (tc (fun _=>quick 148358183777 0 (by decide)) (tc (fun _=>quick 5739622144591 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry670 : certified 403729925907 387856235520 [47] := branch (tc (fun _=>quick 2851592251007 0 (by decide)) (tc (fun _=>quick 139081000451761 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry671 : certified 12515627703117 12023555900400 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))

private lemma entry672 : certified 387984458796627 372730245511680 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry673 : certified 13552077 12599280 [31, 47] := branch (tc entry668 (tc entry669 (tc entry670 (tc entry671 (tc entry672 (ce (by decide)))))))

private lemma entry674 : certified 12183317223 11705571072 [47] := branch (tc (fun _=>quick 148024692619 0 (by decide)) (tc (fun _=>quick 7770833595749 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry675 : certified 377682833913 363238502328 [47] := branch (tc (fun _=>quick 2557722280981 0 (by decide)) (tc (fun _=>quick 90330780169667 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry676 : certified 11708167851303 11260759371264 [47] := branch (tc (fun _=>quick 169528200418891 0 (by decide)) (tc (fun _=>quick 2398874323859621 0 (by decide)) (ce (by decide))))

private lemma entry677 : certified 362953203390393 349083906308280 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry678 : certified 393010233 365799096 [31, 47] := branch (tc entry674 (tc entry675 (tc entry676 (tc entry677 (ce (by decide))))))

private lemma entry679 : certified 353316199467 339475000320 [47] := branch (tc (fun _=>quick 1948154023367 0 (by decide)) (tc (fun _=>quick 242337518221801 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry680 : certified 10952802183477 10534333603680 [47] := branch (tc (fun _=>quick 142833982925657 0 (by decide)) (tc (fun _=>quick 6890700119659831 0 (by decide)) (ce (by decide))))

private lemma entry681 : certified 339536867687787 326574950307840 [47] := branch (tc (fun _=>quick 3962464445518727 0 (by decide)) (ce (by decide)))

private lemma entry682 : certified 11397296757 10608593760 [31, 47] := branch (tc entry679 (tc entry680 (tc entry681 (ce (by decide)))))

private lemma entry683 : certified 10246169784543 9844788448512 [47] := branch (tc (fun _=>quick 67081201838131 0 (by decide)) (tc (fun _=>quick 5115969411602237 0 (by decide)) (ce (by decide))))

private lemma entry684 : certified 317631263320833 305496091542888 [47] := branch (tc (fun _=>quick 2843496885505645 0 (by decide)) (ce (by decide)))

private lemma entry685 : certified 330521605953 307649639016 [31, 47] := branch (tc entry683 (tc entry684 (ce (by decide))))

private lemma entry686 : certified 297138923751747 285498878446080 [47] := branch (tc (fun _=>quick 1934001145288847 0 (by decide)) (ce (by decide)))

private lemma entry687 : certified 9585126572637 8921839951440 [31, 47] := branch (tc entry686 (ce (by decide)))

private lemma entry688 : certified 8617028788800663 8279467488375552 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry689 : certified 277968670606473 258733359011736 [31, 47] := branch (tc entry688 (ce (by decide)))

private lemma entry690 : certified 467313 419976 [29, 31, 47] := branch (tc entry673 (tc entry678 (tc entry682 (tc entry685 (tc entry687 (tc entry689 (ce (by decide))))))))

private lemma entry691 : certified 7141944579 6855321600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (tc (fun _=>quick 29667 0 (by decide)) (ce (by decide))))))

private lemma entry692 : certified 221400281949 212729198400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry693 : certified 6863408740419 6594819379200 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry694 : certified 212765670952989 204439614984000 [47] := branch (tc (fun _=>quick 957 0 (by decide)) (ce (by decide)))

private lemma entry695 : certified 6595735799542659 6337628278732800 [47] := branch (tc (fun _=>quick 4263 0 (by decide)) (ce (by decide)))

private lemma entry696 : certified 230385309 214228800 [31, 47] := branch (tc entry691 (tc entry692 (tc entry693 (tc entry694 (tc entry695 (ce (by decide)))))))

private lemma entry697 : certified 207116392791 199032837120 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry698 : certified 6420608176521 6176237726880 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry699 : certified 199038853472151 191469589309440 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry700 : certified 6170204457636681 5935563488368800 [47] := branch (tc (fun _=>quick 957 0 (by decide)) (ce (by decide)))

private lemma entry701 : certified 6681173961 6219776160 [31, 47] := branch (tc entry697 (tc entry698 (tc entry699 (tc entry700 (ce (by decide))))))

private lemma entry702 : certified 6006375390939 5772180787200 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry703 : certified 186197637119109 179117985052800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry704 : certified 5772126750692379 5552837917286400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry705 : certified 193754044869 180380649600 [31, 47] := branch (tc entry702 (tc entry703 (tc entry704 (ce (by decide)))))

private lemma entry706 : certified 174184886337231 167393471339520 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry707 : certified 5399731476454161 5194428657504480 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry708 : certified 5618867301201 5231045979360 [31, 47] := branch (tc entry706 (tc entry707 (ce (by decide))))

private lemma entry709 : certified 5051361703779699 4854410897356800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry710 : certified 162947151734829 151700340542400 [31, 47] := branch (tc entry709 (ce (by decide)))

private lemma entry711 : certified 7944321 7140960 [29, 31, 47] := branch (tc entry696 (tc entry701 (tc entry705 (tc entry708 (tc entry710 (ce (by decide)))))))

private lemma entry712 : certified 121413057843 116541780480 [47] := branch (tc (fun _=>quick 210890786783 0 (by decide)) (tc (fun _=>quick 1800552917329 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry713 : certified 3763804793133 3616437125520 [47] := branch (tc (fun _=>quick 189134423873 0 (by decide)) (tc (fun _=>quick 1323363527174479 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry714 : certified 116677948587123 112113192821760 [47] := branch (tc (fun _=>quick 437483268264863 0 (by decide)) (tc (fun _=>quick 22043923753768849 0 (by decide)) (ce (by decide))))

private lemma entry715 : certified 3617016406200813 3475512619405200 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry716 : certified 3916550253 3641930640 [31, 47] := branch (tc entry712 (tc entry713 (tc entry714 (tc entry715 (ce (by decide))))))

private lemma entry717 : certified 3520978677447 3383596359936 [47] := branch (tc (fun _=>quick 27938720063275 0 (by decide)) (tc (fun _=>quick 1798172002058693 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry718 : certified 109150339000857 104997224544264 [47] := branch (tc (fun _=>quick 461779817738485 0 (by decide)) (tc (fun _=>quick 22365297996429539 0 (by decide)) (ce (by decide))))

private lemma entry719 : certified 3383660509026567 3255019698258432 [47] := branch (tc (fun _=>quick 46683039769300459 0 (by decide)) (ce (by decide)))

private lemma entry720 : certified 113579957337 105737386248 [31, 47] := branch (tc entry717 (tc entry718 (tc entry719 (ce (by decide)))))

private lemma entry721 : certified 102108381645963 98128179164160 [47] := branch (tc (fun _=>quick 1532524941224423 0 (by decide)) (tc (fun _=>quick 44994799417754569 0 (by decide)) (ce (by decide))))

private lemma entry722 : certified 3165359831024853 3045040059687840 [47] := branch (tc (fun _=>quick 24401051846809913 0 (by decide)) (ce (by decide)))

private lemma entry723 : certified 3293818762773 3066505598880 [31, 47] := branch (tc entry721 (tc entry722 (ce (by decide))))

private lemma entry724 : certified 2961143067732927 2845721080486656 [47] := branch (tc (fun _=>quick 38198917624158931 0 (by decide)) (ce (by decide)))

private lemma entry725 : certified 95520744120417 88928783765208 [31, 47] := branch (tc entry724 (ce (by decide)))

private lemma entry726 : certified 135053457 121397688 [29, 31, 47] := branch (tc entry716 (tc entry720 (tc entry723 (tc entry725 (ce (by decide))))))

private lemma entry727 : certified 2064021983331 1981211581440 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry728 : certified 63984681483261 61479471886560 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry729 : certified 1983525125981091 1905925541345280 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry730 : certified 66581354301 61912861920 [31, 47] := branch (tc entry727 (tc entry728 (tc entry729 (ce (by decide)))))

private lemma entry731 : certified 59856637516599 57521176247808 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry732 : certified 1855555763014569 1784954000439792 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry733 : certified 1930859274729 1797536757744 [31, 47] := branch (tc entry731 (tc entry732 (ce (by decide))))

private lemma entry734 : certified 1735842487981371 1668180151572480 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry735 : certified 55994918967141 52130629736640 [31, 47] := branch (tc entry734 (ce (by decide)))

private lemma entry736 : certified 2295908769 2063762064 [29, 31, 47] := branch (tc entry730 (tc entry733 (tc entry735 (ce (by decide)))))

private lemma entry737 : certified 35088373716627 33680598197760 [47] := branch (tc (fun _=>quick 245722126887167 0 (by decide)) (tc (fun _=>quick 10808817458645041 0 (by decide)) (ce (by decide))))

private lemma entry738 : certified 1087739585215437 1045151062824240 [47] := branch (tc (fun _=>quick 10131119220468257 0 (by decide)) (ce (by decide)))

private lemma entry739 : certified 1131883023117 1052518693680 [31, 47] := branch (tc entry737 (tc entry738 (ce (by decide))))

private lemma entry740 : certified 1017562837782183 977860034341632 [47] := branch (tc (fun _=>quick 5999438616214219 0 (by decide)) (ce (by decide)))

private lemma entry741 : certified 32824607670393 30558126073176 [31, 47] := branch (tc entry740 (ce (by decide)))

private lemma entry742 : certified 39030449073 35083956456 [29, 31, 47] := branch (tc entry739 (tc entry741 (ce (by decide))))

private lemma entry743 : certified 596502353182659 572570170675200 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry744 : certified 19242011392989 17892817833600 [31, 47] := branch (tc entry743 (ce (by decide)))

private lemma entry745 : certified 663517634241 596427261120 [29, 31, 47] := branch (tc entry744 (ce (by decide)))

private lemma entry746 : certified 1617 1368 [17, 29, 31, 47] := branch (tc entry655 (tc entry690 (tc entry711 (tc entry726 (tc entry736 (tc entry742 (tc entry745 (ce (by decide)))))))))

private lemma entry747 : certified 271838721 261999360 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))))))

private lemma entry748 : certified 8427000351 8130167640 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (ce (by decide))))))

private lemma entry749 : certified 261237010881 252043384320 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry750 : certified 8098347337311 7813353101400 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry751 : certified 251048767456641 242213954330880 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry752 : certified 7782511791155871 7508632592444760 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry753 : certified 8768991 8187480 [31, 47] := branch (tc entry747 (tc entry748 (tc entry749 (tc entry750 (tc entry751 (tc entry752 (ce (by decide))))))))

private lemma entry754 : certified 7883322909 7606714752 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (ce (by decide))))))

private lemma entry755 : certified 244383010179 236045867148 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry756 : certified 7575873315549 7317659591424 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry757 : certified 234852072782019 226847685043980 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry758 : certified 7280414256242589 7032278474073216 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry759 : certified 254300739 237709836 [31, 47] := branch (tc entry754 (tc entry755 (tc entry756 (tc entry757 (tc entry758 (ce (by decide)))))))

private lemma entry760 : certified 228616364361 220603461120 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry761 : certified 7087107295191 6845601152880 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry762 : certified 219700326150921 212220529597440 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry763 : certified 6810710110678551 6578843311378800 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry764 : certified 7374721431 6893858160 [31, 47] := branch (tc entry760 (tc entry761 (tc entry762 (tc entry763 (ce (by decide))))))

private lemma entry765 : certified 6629874566469 6397509105792 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry766 : certified 205526111560539 198522704439108 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry767 : certified 6371309458376709 6154403759771904 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry768 : certified 213866921499 199922159556 [31, 47] := branch (tc entry765 (tc entry766 (tc entry767 (ce (by decide)))))

private lemma entry769 : certified 192266362427601 185527772801280 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry770 : certified 5960257235255631 5757158699739720 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry771 : certified 6202140723471 5797742900040 [31, 47] := branch (tc entry769 (tc entry770 (ce (by decide))))

private lemma entry772 : certified 5575724510400429 5380305419970432 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry773 : certified 179862080980659 168134544374076 [31, 47] := branch (tc entry772 (ce (by decide)))

private lemma entry774 : certified 302379 272916 [29, 31, 47] := branch (tc entry753 (tc entry759 (tc entry764 (tc entry768 (tc entry771 (tc entry773 (ce (by decide))))))))

private lemma entry775 : certified 4621258257 4468544640 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (ce (by decide))))))

private lemma entry776 : certified 143259005967 138664525860 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry777 : certified 4441029184977 4298739943680 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry778 : certified 137671904734287 133261077896100 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry779 : certified 4267829046762897 4131093554421120 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry780 : certified 149072847 139642020 [31, 47] := branch (tc entry775 (tc entry776 (tc entry777 (tc entry778 (tc entry779 (ce (by decide)))))))

private lemma entry781 : certified 134016489453 129736746048 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry782 : certified 4154511173043 4025893400802 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry783 : certified 128789846364333 124806749698176 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry784 : certified 3992485237294323 3869013294916770 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry785 : certified 4323112563 4054273314 [31, 47] := branch (tc entry781 (tc entry782 (tc entry783 (tc entry784 (ce (by decide))))))

private lemma entry786 : certified 3886478194137 3762514586880 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry787 : certified 120480824018247 116755530774120 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry788 : certified 3734905544565657 3619539032578560 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry789 : certified 125370264327 117578580840 [31, 47] := branch (tc entry786 (tc entry787 (tc entry788 (ce (by decide)))))

private lemma entry790 : certified 112707867629973 109113071971008 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry791 : certified 3493943896529163 3385915014600342 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry792 : certified 3635737665483 3409783499094 [31, 47] := branch (tc entry790 (tc entry791 (ce (by decide))))

private lemma entry793 : certified 3268528161269217 3164279236110720 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry794 : certified 105436392299007 98883726128460 [31, 47] := branch (tc entry793 (ce (by decide)))

private lemma entry795 : certified 5140443 4654734 [29, 31, 47] := branch (tc entry780 (tc entry785 (tc entry789 (tc entry792 (tc entry794 (ce (by decide)))))))

private lemma entry796 : certified 78561390369 75979814400 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 10353 0 (by decide)) (tc (fun _=>quick 207669 0 (by decide)) (ce (by decide))))))

private lemma entry797 : certified 2435403101439 2357748615600 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 10353 0 (by decide)) (ce (by decide)))))

private lemma entry798 : certified 75497496144609 73092581452800 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry799 : certified 2340422380482879 2265872399406000 [47] := branch (tc (fun _=>quick 6699 0 (by decide)) (ce (by decide)))

private lemma entry800 : certified 2534238399 2374369200 [31, 47] := branch (tc entry796 (tc entry797 (tc entry798 (tc entry799 (ce (by decide))))))

private lemma entry801 : certified 2278280320701 2205947278080 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 10353 0 (by decide)) (ce (by decide)))))

private lemma entry802 : certified 70626689941731 68453301472920 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry803 : certified 2189427388193661 2122121281512960 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry804 : certified 73492913571 68935852440 [31, 47] := branch (tc entry801 (tc entry802 (tc entry803 (ce (by decide)))))

private lemma entry805 : certified 66070129300329 63975003724800 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry806 : certified 2048174008310199 1985224334335200 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry807 : certified 2131294493559 1999218866400 [31, 47] := branch (tc entry805 (tc entry806 (ce (by decide))))

private lemma entry808 : certified 1916033749709541 1855277640679680 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry809 : certified 61807540313211 57977426271240 [31, 47] := branch (tc entry808 (ce (by decide)))

private lemma entry810 : certified 87387531 79145640 [29, 31, 47] := branch (tc entry800 (tc entry804 (tc entry807 (tc entry809 (ce (by decide))))))

private lemma entry811 : certified 1335543636273 1291671400320 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry812 : certified 41401852724463 40082178141180 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry813 : certified 1283457434458353 1242587887107840 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry814 : certified 43082052783 40364731260 [31, 47] := branch (tc entry811 (tc entry812 (tc entry813 (ce (by decide)))))

private lemma entry815 : certified 38730765451917 37501526322624 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry816 : certified 1200653729009427 1163719238698926 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry817 : certified 1249379530707 1171922697582 [31, 47] := branch (tc entry815 (tc entry816 (ce (by decide))))

private lemma entry818 : certified 1123192198105593 1087587319069440 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry819 : certified 36232006390503 33987103720920 [31, 47] := branch (tc entry818 (ce (by decide)))

private lemma entry820 : certified 1485588027 1345491042 [29, 31, 47] := branch (tc entry814 (tc entry817 (tc entry819 (ce (by decide)))))

private lemma entry821 : certified 22704241816641 21958428360960 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry822 : certified 703831496315871 681397480076040 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry823 : certified 732394897311 686200886280 [31, 47] := branch (tc entry821 (tc entry822 (ce (by decide))))

private lemma entry824 : certified 658423012682589 637526370079872 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry825 : certified 21239452022019 19922699064996 [31, 47] := branch (tc entry824 (ce (by decide)))

private lemma entry826 : certified 25254996459 22873362876 [29, 31, 47] := branch (tc entry823 (tc entry825 (ce (by decide))))

private lemma entry827 : certified 385972110882897 373293296691840 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry828 : certified 12450713254287 11665415521620 [31, 47] := branch (tc entry827 (ce (by decide)))

private lemma entry829 : certified 429334939803 388847184054 [29, 31, 47] := branch (tc entry828 (ce (by decide)))

private lemma entry830 : certified 6561525885009249 6345986058316800 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry831 : certified 211662125322879 198312064322400 [31, 47] := branch (tc entry830 (ce (by decide)))

private lemma entry832 : certified 7298693976651 6610402144080 [29, 31, 47] := branch (tc entry831 (ce (by decide)))

private lemma entry833 : certified 17787 15162 [17, 29, 31, 47] := branch (tc entry774 (tc entry795 (tc entry810 (tc entry820 (tc entry826 (tc entry829 (tc entry832 (ce (by decide)))))))))

private lemma entry834 : certified 2990225931 2883962880 [47] := branch (tc (fun _=>quick 1394290279 0 (by decide)) (tc (fun _=>quick 151386582857 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry835 : certified 92697003861 89492973120 [47] := branch (tc (fun _=>quick 1364624574649 0 (by decide)) (tc (fun _=>quick 55721590731287 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry836 : certified 2873607119691 2774372290560 [47] := branch (tc (fun _=>quick 43475012623399 0 (by decide)) (tc (fun _=>quick 360432490487177 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry837 : certified 89081820710421 86005631131200 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))

private lemma entry838 : certified 2761536442023051 2666174655191040 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry839 : certified 96458901 90123840 [31, 47] := branch (tc entry834 (tc entry835 (tc entry836 (tc entry837 (tc entry838 (ce (by decide)))))))

private lemma entry840 : certified 86716551999 83731055616 [47] := branch (tc (fun _=>quick 790161090899 0 (by decide)) (tc (fun _=>quick 9167844328477 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry841 : certified 2688213111969 2598279319584 [47] := branch (tc (fun _=>quick 35177676916301 0 (by decide)) (tc (fun _=>quick 1879691387041219 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry842 : certified 83334606471039 80549275502592 [47] := branch (tc (fun _=>quick 1101043466854931 0 (by decide)) (tc (fun _=>quick 7922396899112797 0 (by decide)) (ce (by decide))))

private lemma entry843 : certified 2583372800602209 2497030157175840 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry844 : certified 2797308129 2616595488 [31, 47] := branch (tc entry840 (tc entry841 (tc entry842 (tc entry843 (ce (by decide))))))

private lemma entry845 : certified 2514780007971 2428296744960 [47] := branch (tc (fun _=>quick 27901948163119 0 (by decide)) (tc (fun _=>quick 870027224943617 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry846 : certified 77958180247101 75353083367040 [47] := branch (tc (fun _=>quick 868467824095729 0 (by decide)) (tc (fun _=>quick 10193816388515807 0 (by decide)) (ce (by decide))))

private lemma entry847 : certified 2416703587660131 2336021468651520 [47] := branch (tc (fun _=>quick 5300983140627439 0 (by decide)) (ce (by decide)))

private lemma entry848 : certified 81121935741 75884273280 [31, 47] := branch (tc entry845 (tc entry846 (tc entry847 (ce (by decide)))))

private lemma entry849 : certified 72928620231159 70420701735936 [47] := branch (tc (fun _=>quick 685507468061627 0 (by decide)) (tc (fun _=>quick 23852242521692725 0 (by decide)) (ce (by decide))))

private lemma entry850 : certified 2260787227165929 2185242400743264 [47] := branch (tc (fun _=>quick 15073970231302373 0 (by decide)) (ce (by decide)))

private lemma entry851 : certified 2352536136489 2200646929248 [31, 47] := branch (tc entry849 (tc entry850 (ce (by decide))))

private lemma entry852 : certified 2114929986703611 2042200446474240 [47] := branch (tc (fun _=>quick 30824088015782839 0 (by decide)) (ce (by decide)))

private lemma entry853 : certified 68223547958181 63818763952320 [31, 47] := branch (tc entry852 (ce (by decide)))

private lemma entry854 : certified 3326169 3004128 [29, 31, 47] := branch (tc entry839 (tc entry844 (tc entry848 (tc entry851 (tc entry853 (ce (by decide)))))))

private lemma entry855 : certified 50833840827 49187589120 [47] := branch (tc (fun _=>quick 599041523447 0 (by decide)) (tc (fun _=>quick 14863560148921 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry856 : certified 1575849065637 1526352374880 [47] := branch (tc (fun _=>quick 14099667979817 0 (by decide)) (tc (fun _=>quick 673702845305671 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry857 : certified 48851321034747 47318460733440 [47] := branch (tc (fun _=>quick 425857659244727 0 (by decide)) (tc (fun _=>quick 6596730192731641 0 (by decide)) (ce (by decide))))

private lemma entry858 : certified 1514390952077157 1466873819848800 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry859 : certified 1639801317 1537112160 [31, 47] := branch (tc entry855 (tc entry856 (tc entry857 (tc entry858 (ce (by decide))))))

private lemma entry860 : certified 1474181383983 1428079670784 [47] := branch (tc (fun _=>quick 11158083680035 0 (by decide)) (tc (fun _=>quick 435730808052557 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry861 : certified 45699622903473 44315097284016 [47] := branch (tc (fun _=>quick 353533254185341 0 (by decide)) (tc (fun _=>quick 6019603515663107 0 (by decide)) (ce (by decide))))

private lemma entry862 : certified 1416688310007663 1373812643294208 [47] := branch (tc (fun _=>quick 20929661947192291 0 (by decide)) (ce (by decide)))

private lemma entry863 : certified 47554238193 44627489712 [31, 47] := branch (tc entry860 (tc entry861 (tc entry862 (ce (by decide)))))

private lemma entry864 : certified 42751260135507 41415950039040 [47] := branch (tc (fun _=>quick 432703641350207 0 (by decide)) (tc (fun _=>quick 1245222898498801 0 (by decide)) (ce (by decide))))

private lemma entry865 : certified 1325289064200717 1285188699648960 [47] := branch (tc (fun _=>quick 1816220007871457 0 (by decide)) (ce (by decide)))

private lemma entry866 : certified 1379072907597 1294248438720 [31, 47] := branch (tc entry864 (tc entry865 (ce (by decide))))

private lemma entry867 : certified 1239786543929703 1201064190718464 [47] := branch (tc (fun _=>quick 7459812282325771 0 (by decide)) (ce (by decide)))

private lemma entry868 : certified 39993114320313 37533255959952 [31, 47] := branch (tc entry867 (ce (by decide)))

private lemma entry869 : certified 56544873 51237072 [29, 31, 47] := branch (tc entry859 (tc entry863 (tc entry866 (tc entry868 (ce (by decide))))))

private lemma entry870 : certified 864175294059 836349235200 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry871 : certified 26789434115829 25952962204800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry872 : certified 830472457590699 804567964262400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry873 : certified 27876622389 26135913600 [31, 47] := branch (tc entry870 (tc entry871 (tc entry872 (ce (by decide)))))

private lemma entry874 : certified 25061083527711 24282006128640 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry875 : certified 776893589359041 753501002679360 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry876 : certified 808422049281 758812691520 [31, 47] := branch (tc entry874 (tc entry875 (ce (by decide))))

private lemma entry877 : certified 726771422303619 704206056038400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry878 : certified 23444239429149 22006439251200 [31, 47] := branch (tc entry877 (ce (by decide)))

private lemma entry879 : certified 961262841 871197120 [29, 31, 47] := branch (tc entry873 (tc entry876 (tc entry878 (ce (by decide)))))

private lemma entry880 : certified 14690979999003 14218097218560 [47] := branch (tc (fun _=>quick 161426556192023 0 (by decide)) (tc (fun _=>quick 654341114995609 0 (by decide)) (ce (by decide))))

private lemma entry881 : certified 455420379969093 441205329313440 [47] := branch (tc (fun _=>quick 2762600872070153 0 (by decide)) (ce (by decide)))

private lemma entry882 : certified 473902580613 444315538080 [31, 47] := branch (tc entry880 (tc entry881 (ce (by decide))))

private lemma entry883 : certified 426038419971087 412798755912192 [47] := branch (tc (fun _=>quick 4094102857972675 0 (by decide)) (ce (by decide)))

private lemma entry884 : certified 13743174837777 12899961122256 [31, 47] := branch (tc entry883 (ce (by decide)))

private lemma entry885 : certified 16341468297 14810517936 [29, 31, 47] := branch (tc entry882 (tc entry884 (ce (by decide))))

private lemma entry886 : certified 249746659983051 241707812935680 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry887 : certified 7742146459474581 7500495570160320 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry888 : certified 8056343870421 7553369154240 [31, 47] := branch (tc entry886 (tc entry887 (ce (by decide))))

private lemma entry889 : certified 7242653139508479 7017583502232576 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry890 : certified 233633972242209 219299484444768 [31, 47] := branch (tc entry889 (ce (by decide)))

private lemma entry891 : certified 277804961049 251778971808 [29, 31, 47] := branch (tc entry888 (tc entry890 (ce (by decide))))

private lemma entry892 : certified 4245693219711867 4109032980126720 [47] := branch (tc (fun _=>quick 13910726056798007 0 (by decide)) (ce (by decide)))

private lemma entry893 : certified 136957845797157 128407280628960 [31, 47] := branch (tc entry892 (ce (by decide)))

private lemma entry894 : certified 4722684337833 4280242687632 [29, 31, 47] := branch (tc entry893 (ce (by decide)))

private lemma entry895 : certified 195657 166896 [17, 29, 31, 47] := branch (tc entry854 (tc entry869 (tc entry879 (tc entry885 (tc entry891 (tc entry894 (ce (by decide))))))))

private lemma entry896 : certified 32892485241 31725561600 [47] := branch (tc (fun _=>quick 158465341589 0 (by decide)) (tc (fun _=>quick 8733526142587 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry897 : certified 1019667042471 984483833400 [47] := branch (tc (fun _=>quick 14028321715019 0 (by decide)) (tc (fun _=>quick 571145490895477 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry898 : certified 31609678316601 30519990259200 [47] := branch (tc (fun _=>quick 52055175854549 0 (by decide)) (tc (fun _=>quick 17990955799867 0 (by decide)) (ce (by decide))))

private lemma entry899 : certified 979900027814631 946120689459000 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry900 : certified 1061047911 991423800 [31, 47] := branch (tc entry896 (tc entry897 (tc entry898 (tc entry899 (ce (by decide))))))

private lemma entry901 : certified 953882071989 921098805120 [47] := branch (tc (fun _=>quick 772128927961 0 (by decide)) (tc (fun _=>quick 93661473462263 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry902 : certified 29570344231659 28582847296380 [47] := branch (tc (fun _=>quick 74589341302471 0 (by decide)) (tc (fun _=>quick 3259018022903813 0 (by decide)) (ce (by decide))))

private lemma entry903 : certified 916680671181429 886097050525440 [47] := branch (tc (fun _=>quick 13114024752182041 0 (by decide)) (ce (by decide)))

private lemma entry904 : certified 30770389419 28784337660 [31, 47] := branch (tc entry901 (tc entry902 (tc entry903 (ce (by decide)))))

private lemma entry905 : certified 27662580087681 26712922867200 [47] := branch (tc (fun _=>quick 184652765077229 0 (by decide)) (tc (fun _=>quick 4619201930943907 0 (by decide)) (ce (by decide))))

private lemma entry906 : certified 857539982718111 828935387722800 [47] := branch (tc (fun _=>quick 12314151178668659 0 (by decide)) (ce (by decide)))

private lemma entry907 : certified 892341293151 834778839600 [31, 47] := branch (tc entry905 (tc entry906 (ce (by decide))))

private lemma entry908 : certified 802214822542749 774675820667520 [47] := branch (tc (fun _=>quick 9943676165122321 0 (by decide)) (ce (by decide)))

private lemma entry909 : certified 25877897501379 24208619395860 [31, 47] := branch (tc entry908 (ce (by decide)))

private lemma entry910 : certified 36587859 33047460 [29, 31, 47] := branch (tc entry900 (tc entry904 (tc entry907 (tc entry909 (ce (by decide))))))

private lemma entry911 : certified 559172249097 541097078400 [47] := branch (tc (fun _=>quick 5019057230917 0 (by decide)) (tc (fun _=>quick 401359053844811 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry912 : certified 17334339722007 16790918714100 [47] := branch (tc (fun _=>quick 163232855231707 0 (by decide)) (tc (fun _=>quick 11721986203026281 0 (by decide)) (ce (by decide))))

private lemma entry913 : certified 537364531382217 520535389420800 [47] := branch (tc (fun _=>quick 3370234850705797 0 (by decide)) (ce (by decide)))

private lemma entry914 : certified 18037814487 16909283700 [31, 47] := branch (tc entry911 (tc entry912 (tc entry913 (ce (by decide)))))

private lemma entry915 : certified 16215995223813 15709851842880 [47] := branch (tc (fun _=>quick 34673918218313 0 (by decide)) (tc (fun _=>quick 11290104678967879 0 (by decide)) (ce (by decide))))

private lemma entry916 : certified 502695851938203 487496339999370 [47] := branch (tc (fun _=>quick 6348658812135863 0 (by decide)) (ce (by decide)))

private lemma entry917 : certified 523096620123 490932870090 [31, 47] := branch (tc entry915 (tc entry916 (ce (by decide))))

private lemma entry918 : certified 470263861490577 455603740012800 [47] := branch (tc (fun _=>quick 4995877441764637 0 (by decide)) (ce (by decide)))

private lemma entry919 : certified 15169801983567 14237616875400 [31, 47] := branch (tc entry918 (ce (by decide)))

private lemma entry920 : certified 621993603 563642790 [29, 31, 47] := branch (tc entry914 (tc entry917 (tc entry919 (ce (by decide)))))

private lemma entry921 : certified 9505928234649 9200412864000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry922 : certified 294683775274119 285500311686000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry923 : certified 306642846279 287512902000 [31, 47] := branch (tc entry921 (tc entry922 (ce (by decide))))

private lemma entry924 : certified 275671918804821 267118653484800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry925 : certified 8545829482949451 8289025715950200 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry926 : certified 8892642542091 8347457921400 [31, 47] := branch (tc entry924 (tc entry925 (ce (by decide))))

private lemma entry927 : certified 7994485645339809 7746747631488000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry928 : certified 257886633720639 242085863484000 [31, 47] := branch (tc entry927 (ce (by decide)))

private lemma entry929 : certified 10573891251 9583763400 [29, 31, 47] := branch (tc entry923 (tc entry926 (tc entry928 (ce (by decide)))))

private lemma entry930 : certified 161600779989033 156408781219200 [47] := branch (tc (fun _=>quick 685729776614053 0 (by decide)) (tc (fun _=>quick 75541173527803499 0 (by decide)) (ce (by decide))))

private lemma entry931 : certified 5009624179660023 4853559992208300 [47] := branch (tc (fun _=>quick 70416162753125563 0 (by decide)) (ce (by decide)))

private lemma entry932 : certified 5212928386743 4887774413100 [31, 47] := branch (tc entry930 (tc entry931 (ce (by decide))))

private lemma entry933 : certified 4686422619681957 4541068281397440 [47] := branch (tc (fun _=>quick 53100516310580777 0 (by decide)) (ce (by decide)))

private lemma entry934 : certified 151174923215547 141908383793670 [31, 47] := branch (tc entry933 (ce (by decide)))

private lemma entry935 : certified 179756151267 162925813770 [29, 31, 47] := branch (tc entry932 (tc entry934 (ce (by decide))))

private lemma entry936 : certified 2747213259813561 2658951043257600 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry937 : certified 88619782574631 83092220101800 [31, 47] := branch (tc entry936 (ce (by decide)))

private lemma entry938 : certified 3055854571539 2769740670060 [29, 31, 47] := branch (tc entry937 (ce (by decide)))

private lemma entry939 : certified 2152227 1835970 [17, 29, 31, 47] := branch (tc entry910 (tc entry920 (tc entry929 (tc entry935 (tc entry938 (ce (by decide)))))))

private lemma entry940 : certified 361817337651 348983147520 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry941 : certified 11216337467181 10829383296480 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry942 : certified 347706461482611 335721787914240 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry943 : certified 11671527021 10905723360 [31, 47] := branch (tc entry940 (tc entry941 (tc entry942 (ce (by decide)))))

private lemma entry944 : certified 10492702791879 10132144049664 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry945 : certified 325273786548249 314413095041136 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry946 : certified 338474283609 316629501552 [31, 47] := branch (tc entry944 (tc entry945 (ce (by decide))))

private lemma entry947 : certified 304288380964491 293843810211840 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry948 : certified 9815754224661 9182619069120 [31, 47] := branch (tc entry947 (ce (by decide)))

private lemma entry949 : certified 8824363047970239 8521482128914944 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry950 : certified 284656872515169 266296316528592 [31, 47] := branch (tc entry949 (ce (by decide)))

private lemma entry951 : certified 402466449 363524112 [29, 31, 47] := branch (tc entry943 (tc entry946 (tc entry948 (tc entry950 (ce (by decide))))))

private lemma entry952 : certified 6150894740067 5952101460480 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry953 : certified 190677736942077 184701148445520 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry954 : certified 5911009845204387 5725921604981760 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry955 : certified 198415959357 186003170640 [31, 47] := branch (tc entry952 (tc entry953 (tc entry954 (ce (by decide)))))

private lemma entry956 : certified 178375947461943 172809345735936 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry957 : certified 5529654371320233 5362490009868264 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry958 : certified 5754062821353 5400292054248 [31, 47] := branch (tc entry956 (tc entry957 (ce (by decide))))

private lemma entry959 : certified 5172902476396347 5011669429724160 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry960 : certified 166867821819237 156614669678880 [31, 47] := branch (tc entry959 (ce (by decide)))

private lemma entry961 : certified 6841929633 6200105688 [29, 31, 47] := branch (tc entry955 (tc entry958 (tc entry960 (ce (by decide)))))

private lemma entry962 : certified 104565210581139 101205112780800 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry963 : certified 3241521528015309 3140521155979200 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry964 : certified 3373071309069 3162659774400 [31, 47] := branch (tc entry962 (tc entry963 (ce (by decide))))

private lemma entry965 : certified 3032391106853031 2938321774402560 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry966 : certified 97819067963001 91822555450080 [31, 47] := branch (tc entry965 (ce (by decide)))

private lemma entry967 : certified 116312803761 105421992480 [29, 31, 47] := branch (tc entry964 (tc entry966 (ce (by decide))))

private lemma entry968 : certified 1777608579879363 1720506305226240 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry969 : certified 57342212254173 53765822038320 [31, 47] := branch (tc entry968 (ce (by decide)))

private lemma entry970 : certified 1977317663937 1792194067944 [29, 31, 47] := branch (tc entry969 (ce (by decide)))

private lemma entry971 : certified 23674497 20195784 [17, 29, 31, 47] := branch (tc entry951 (tc entry961 (tc entry967 (tc entry970 (ce (by decide))))))

private lemma entry972 : certified 3979990714161 3838816592640 [47] := branch (tc (fun _=>quick 48487895501309 0 (by decide)) (tc (fun _=>quick 2811943849600147 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry973 : certified 123379712138991 119123277390360 [47] := branch (tc (fun _=>quick 1493130121091939 0 (by decide)) (tc (fun _=>quick 81553487911994917 0 (by decide)) (ce (by decide))))

private lemma entry974 : certified 3824771076308721 3692941562119680 [47] := branch (tc (fun _=>quick 9251047188268349 0 (by decide)) (ce (by decide)))

private lemma entry975 : certified 128386797231 119963018520 [31, 47] := branch (tc entry972 (tc entry973 (tc entry974 (ce (by decide)))))

private lemma entry976 : certified 115419730710669 111453641739648 [47] := branch (tc (fun _=>quick 541330185530209 0 (by decide)) (tc (fun _=>quick 50575110250768751 0 (by decide)) (ce (by decide))))

private lemma entry977 : certified 3578011652030739 3458545820233452 [47] := branch (tc (fun _=>quick 54998262789970879 0 (by decide)) (ce (by decide)))

private lemma entry978 : certified 3723217119699 3482926304364 [31, 47] := branch (tc entry976 (tc entry977 (ce (by decide))))

private lemma entry979 : certified 3347172190609401 3232283571002880 [47] := branch (tc (fun _=>quick 2735595620211989 0 (by decide)) (ce (by decide)))

private lemma entry980 : certified 107973296471271 101008861593840 [31, 47] := branch (tc entry979 (ce (by decide)))

private lemma entry981 : certified 4427130939 3998767284 [29, 31, 47] := branch (tc entry975 (tc entry978 (tc entry980 (ce (by decide)))))

private lemma entry982 : certified 67659842140737 65473149663360 [47] := branch (tc (fun _=>quick 298516377693997 0 (by decide)) (tc (fun _=>quick 28272178123695971 0 (by decide)) (ce (by decide))))

private lemma entry983 : certified 2097455106362847 2031713675491140 [47] := branch (tc (fun _=>quick 22068800904408307 0 (by decide)) (ce (by decide)))

private lemma entry984 : certified 2182575552927 2046035926980 [31, 47] := branch (tc entry982 (tc entry983 (ce (by decide))))

private lemma entry985 : certified 1962135422081373 1900903778559552 [47] := branch (tc (fun _=>quick 11961024894106193 0 (by decide)) (ce (by decide)))

private lemma entry986 : certified 63294691034883 59403243079986 [31, 47] := branch (tc entry985 (ce (by decide)))

private lemma entry987 : certified 75261225963 68201197566 [29, 31, 47] := branch (tc entry984 (tc entry986 (ce (by decide))))

private lemma entry988 : certified 1150217316392529 1113256811865600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry989 : certified 37103784399759 34789275370800 [31, 47] := branch (tc entry988 (ce (by decide)))

private lemma entry990 : certified 1279440841371 1159642512360 [29, 31, 47] := branch (tc entry989 (ce (by decide)))

private lemma entry991 : certified 260419467 222153738 [17, 29, 31, 47] := branch (tc entry981 (tc entry987 (tc entry990 (ce (by decide)))))

private lemma entry992 : certified 43779897855771 42226984488960 [47] := branch (tc (fun _=>quick 37841914002199 0 (by decide)) (tc (fun _=>quick 22372721425789337 0 (by decide)) (ce (by decide))))

private lemma entry993 : certified 1357176833528901 1310356112423040 [47] := branch (tc (fun _=>quick 9487989528624649 0 (by decide)) (ce (by decide)))

private lemma entry994 : certified 1412254769541 1319593265280 [31, 47] := branch (tc entry992 (tc entry993 (ce (by decide))))

private lemma entry995 : certified 1269617037817359 1225990116329472 [47] := branch (tc (fun _=>quick 8419521203661251 0 (by decide)) (ce (by decide)))

private lemma entry996 : certified 40955388316689 38312191135296 [31, 47] := branch (tc entry995 (ce (by decide)))

private lemma entry997 : certified 48698440329 43986442176 [29, 31, 47] := branch (tc entry994 (tc entry996 (ce (by decide))))

private lemma entry998 : certified 744258263548107 720204679895040 [47] := branch (tc (fun _=>quick 4219404576583847 0 (by decide)) (ce (by decide)))

private lemma entry999 : certified 24008331082197 22506396246720 [31, 47] := branch (tc entry998 (ce (by decide)))

private lemma entry1000 : certified 827873485593 750213208224 [29, 31, 47] := branch (tc entry999 (ce (by decide)))

private lemma entry1001 : certified 2864614137 2443691232 [17, 29, 31, 47] := branch (tc entry997 (tc entry1000 (ce (by decide))))

private lemma entry1002 : certified 481578876413481 464496831348480 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1003 : certified 15534802464951 14515525979640 [31, 47] := branch (tc entry1002 (ce (by decide)))

private lemma entry1004 : certified 535682843619 483850865988 [29, 31, 47] := branch (tc entry1003 (ce (by decide)))

private lemma entry1005 : certified 8186840899029177 7922251512443520 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1006 : certified 264091641904167 247570359763860 [31, 47] := branch (tc entry1005 (ce (by decide)))

private lemma entry1007 : certified 9106608341523 8252345325462 [29, 31, 47] := branch (tc entry1006 (ce (by decide)))

private lemma entry1008 : certified 31510755507 26880603666 [17, 29, 31, 47] := branch (tc entry1004 (tc entry1007 (ce (by decide))))

private lemma entry1009 : certified 5297367640548291 5109465146803200 [47] := branch (tc (fun _=>quick 16326361364583439 0 (by decide)) (ce (by decide)))

private lemma entry1010 : certified 170882827114461 159670785837600 [31, 47] := branch (tc entry1009 (ce (by decide)))

private lemma entry1011 : certified 5892511279809 5322359527920 [29, 31, 47] := branch (tc entry1010 (ce (by decide)))

private lemma entry1012 : certified 346618310577 295686640440 [17, 29, 31, 47] := branch (tc entry1011 (ce (by decide)))

private lemma entry1013 : certified 147 114 [11, 17, 29, 31, 47] := branch (tc entry746 (tc entry833 (tc entry895 (tc entry939 (tc entry971 (tc entry991 (tc entry1001 (tc entry1008 (tc entry1012 (ce (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1014 : safe 8130449019 7962624000 1 49 24 :=
  scan_sound 8130449019 7962624000 1 49 [(7,0),(3,0),(80472137429,0),(5,0),(3,0),(125732582843,0),(93,0),(3,0),(5,0),(51,0),(3,0),(148893260447,0),(173828485969,0),(3,0),(7,0),(138922292503,0),(3,0),(21,0),(5,0),(3,0),(35038263233,0),(7,0),(3,0),(5,0)] (by decide)
private lemma entry1015 : barrier 8130449019 7962624000 1 := block (n:=24) entry1014 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1016 : safe 8130449019 7962624000 2 49 24 :=
  scan_sound 8130449019 7962624000 2 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(4194924955777,0),(853868122897,0),(3,0),(5,0),(4557,0),(3,0),(8334590580457,0),(5100096727753,0),(3,0),(7,0),(147,0),(3,0),(2649408499633,0),(5,0),(3,0),(19717610243497,0),(7,0),(3,0),(5,0)] (by decide)
private lemma entry1017 : barrier 8130449019 7962624000 2 := block (n:=24) entry1016 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1018 : safe 8130449019 7962624000 3 49 24 :=
  scan_sound 8130449019 7962624000 3 49 [(7,0),(3,0),(172658267893181,0),(5,0),(3,0),(377281787980403,0),(93,0),(3,0),(5,0),(51,0),(3,0),(958891112658767,0),(725174074988161,0),(3,0),(7,0),(599095280574583,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0)] (by decide)
private lemma entry1019 : barrier 8130449019 7962624000 3 := block (n:=24) entry1018 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1020 : safe 8130449019 7962624000 4 49 24 :=
  scan_sound 8130449019 7962624000 4 49 [(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(12908418046262857,0),(3,0),(5,0),(14330779115649097,0),(3,0),(33,0),(6975429974824057,0),(3,0),(7,0),(30628996998687577,0),(3,0),(19801163908194697,0),(5,0),(3,0),(110457128840512057,0),(7,0),(3,0),(5,0)] (by decide)
private lemma entry1021 : barrier 8130449019 7962624000 4 := block (n:=24) entry1020 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1022 : safe 8130449019 7962624000 5 49 11 :=
  scan_sound 8130449019 7962624000 5 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(21,0),(651,0),(3,0),(5,0),(77469,0),(3,0)] (by decide)
private lemma entry1023 : barrier 8130449019 7962624000 5 := block (n:=11) entry1022 (by decide)
private lemma entry1024 : barrier 8130449019 7962624000 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry1025 : certified 8130449019 7962624000 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry1015
  · exact entry1017
  · exact entry1019
  · exact entry1021
  · exact entry1023
  · exact entry1024

private lemma entry1026 : certified 172988277 165888000 [47] := branch (tc entry1025 (tc (fun _=>quick 77974153271 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry1027 : certified 5362636587 5147712000 [47] := branch (tc (fun _=>quick 19402249927 0 (by decide)) (tc (fun _=>quick 3713519544041 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry1028 : certified 166241734197 159584256000 [47] := branch (tc (fun _=>quick 1118708323417 0 (by decide)) (tc (fun _=>quick 45756575582711 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1029 : certified 5153493760107 4947117120000 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))

private lemma entry1030 : certified 159758306563317 153360635904000 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry1031 : certified 4952507503462827 4754179718208000 [47] := branch (tc (fun _=>quick 61521781091119687 0 (by decide)) (ce (by decide)))

private lemma entry1032 : certified 5580267 5184000 [31, 47] := branch (tc entry1026 (tc entry1027 (tc entry1028 (tc entry1029 (tc entry1030 (tc entry1031 (ce (by decide))))))))

private lemma entry1033 : certified 5016660033 4816281600 [47] := branch (tc (fun _=>quick 53961982253 0 (by decide)) (tc (fun _=>quick 951048659299 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry1034 : certified 155516461023 149455238400 [47] := branch (tc (fun _=>quick 2367622522163 0 (by decide)) (tc (fun _=>quick 72740739053629 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1035 : certified 4821010291713 4633262899200 [47] := branch (tc (fun _=>quick 17941361649773 0 (by decide)) (tc (fun _=>quick 1301811674659 0 (by decide)) (ce (by decide))))

private lemma entry1036 : certified 149451319043103 143631300384000 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))

private lemma entry1037 : certified 4632990890336193 4452570462412800 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry1038 : certified 161827743 150508800 [31, 47] := branch (tc entry1033 (tc entry1034 (tc entry1035 (tc entry1036 (tc entry1037 (ce (by decide)))))))

private lemma entry1039 : certified 145483140957 139677696000 [47] := branch (tc (fun _=>quick 967781963857 0 (by decide)) (tc (fun _=>quick 80157944975231 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1040 : certified 4509977369667 4334373504000 [47] := branch (tc (fun _=>quick 38981020162447 0 (by decide)) (tc (fun _=>quick 939021435479201 0 (by decide)) (ce (by decide))))

private lemma entry1041 : certified 139809298459677 134369943552000 [47] := branch (tc (fun _=>quick 703523114760337 0 (by decide)) (tc (fun _=>quick 100945855750923071 0 (by decide)) (ce (by decide))))

private lemma entry1042 : certified 4334088252249987 4165472615040000 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1043 : certified 4693004547 4364928000 [31, 47] := branch (tc entry1039 (tc entry1040 (tc entry1041 (tc entry1042 (ce (by decide))))))

private lemma entry1044 : certified 4219011087753 4050658713600 [47] := branch (tc (fun _=>quick 10128359041733 0 (by decide)) (tc (fun _=>quick 1918791323448139 0 (by decide)) (ce (by decide))))

private lemma entry1045 : certified 130789343720343 125697003206400 [47] := branch (tc (fun _=>quick 1074012613183643 0 (by decide)) (tc (fun _=>quick 64792466707805269 0 (by decide)) (ce (by decide))))

private lemma entry1046 : certified 4054469655330633 3896733682483200 [47] := branch (tc (fun _=>quick 50897460370741253 0 (by decide)) (ce (by decide)))

private lemma entry1047 : certified 136097131863 126583084800 [31, 47] := branch (tc entry1044 (tc entry1045 (tc entry1046 (ce (by decide)))))

private lemma entry1048 : certified 122351321544837 117469108224000 [47] := branch (tc (fun _=>quick 1709676439807177 0 (by decide)) (tc (fun _=>quick 39762595644486791 0 (by decide)) (ce (by decide))))

private lemma entry1049 : certified 3792890967889947 3645213264576000 [47] := branch (tc (fun _=>quick 24647877058502167 0 (by decide)) (ce (by decide)))

private lemma entry1050 : certified 3946816824027 3670909632000 [31, 47] := branch (tc entry1048 (tc entry1049 (ce (by decide))))

private lemma entry1051 : certified 3548188324800273 3406604144025600 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1052 : certified 114457687896783 106456379500800 [31, 47] := branch (tc entry1051 (ce (by decide)))

private lemma entry1053 : certified 192423 172800 [29, 31, 47] := branch (tc entry1032 (tc entry1038 (tc entry1043 (tc entry1047 (tc entry1050 (tc entry1052 (ce (by decide))))))))

private lemma entry1054 : certified 2940800709 2829312000 [47] := branch (tc (fun _=>quick 13288737161 0 (by decide)) (tc (fun _=>quick 972422302663 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry1055 : certified 91164821979 87797088000 [47] := branch (tc (fun _=>quick 1346679206231 0 (by decide)) (tc (fun _=>quick 61069422512473 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1056 : certified 2826109481349 2721798144000 [47] := branch (tc (fun _=>quick 20859739232201 0 (by decide)) (tc (fun _=>quick 1367693758574983 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1057 : certified 87609393921819 84375830880000 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))

private lemma entry1058 : certified 2715891211576389 2615650845696000 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry1059 : certified 94864539 88416000 [31, 47] := branch (tc entry1054 (tc entry1055 (tc entry1056 (tc entry1057 (tc entry1058 (ce (by decide)))))))

private lemma entry1060 : certified 85283220561 82144358400 [47] := branch (tc (fun _=>quick 163842870109 0 (by decide)) (tc (fun _=>quick 33555087044147 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry1061 : certified 2643779837391 2549042121600 [47] := branch (tc (fun _=>quick 26263656852739 0 (by decide)) (tc (fun _=>quick 1565580272307437 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1062 : certified 81957174959121 79022872780800 [47] := branch (tc (fun _=>quick 1257426688999069 0 (by decide)) (tc (fun _=>quick 54188806584938227 0 (by decide)) (ce (by decide))))

private lemma entry1063 : certified 2540672423732751 2449711623216000 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1064 : certified 2751071631 2567011200 [31, 47] := branch (tc entry1060 (tc entry1061 (tc entry1062 (tc entry1063 (ce (by decide))))))

private lemma entry1065 : certified 2473213396269 2382280704000 [47] := branch (tc (fun _=>quick 4811447571521 0 (by decide)) (tc (fun _=>quick 754727799334543 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1066 : certified 76669615284339 73925148096000 [47] := branch (tc (fun _=>quick 994949521317791 0 (by decide)) (tc (fun _=>quick 25098047390039953 0 (by decide)) (ce (by decide))))

private lemma entry1067 : certified 2376758073814509 2291754037248000 [47] := branch (tc (fun _=>quick 14971377440632961 0 (by decide)) (ce (by decide)))

private lemma entry1068 : certified 79781077299 74446272000 [31, 47] := branch (tc entry1065 (tc entry1066 (tc entry1067 (ce (by decide)))))

private lemma entry1069 : certified 71723188491801 69086234726400 [47] := branch (tc (fun _=>quick 898624175141749 0 (by decide)) (tc (fun _=>quick 43573825885280667 0 (by decide)) (ce (by decide))))

private lemma entry1070 : certified 2223418843245831 2143832221353600 [47] := branch (tc (fun _=>quick 7535987285516779 0 (by decide)) (ce (by decide)))

private lemma entry1071 : certified 2313651241671 2158944835200 [31, 47] := branch (tc entry1069 (tc entry1070 (ce (by decide))))

private lemma entry1072 : certified 2079972466262229 2003500901376000 [47] := branch (tc (fun _=>quick 6721834492039481 0 (by decide)) (ce (by decide)))

private lemma entry1073 : certified 67095886008459 62609403168000 [31, 47] := branch (tc entry1072 (ce (by decide)))

private lemma entry1074 : certified 3271191 2947200 [29, 31, 47] := branch (tc entry1059 (tc entry1064 (tc entry1068 (tc entry1071 (tc entry1073 (ce (by decide)))))))

private lemma entry1075 : certified 49993612053 48107520000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (tc (fun _=>quick 29667 0 (by decide)) (ce (by decide))))))

private lemma entry1076 : certified 1549801973643 1492836480000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry1077 : certified 48043861182933 46279434240000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1078 : certified 1489359696670923 1434663964800000 [47] := branch (tc (fun _=>quick 957 0 (by decide)) (ce (by decide)))

private lemma entry1079 : certified 1612697163 1503360000 [31, 47] := branch (tc entry1075 (tc entry1076 (tc entry1077 (tc entry1078 (ce (by decide))))))

private lemma entry1080 : certified 1449814749537 1396721664000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry1081 : certified 44944257235647 43342019136000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1082 : certified 1393271974305057 1343646240768000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1083 : certified 46768217727 43647552000 [31, 47] := branch (tc entry1080 (tc entry1081 (tc entry1082 (ce (by decide)))))

private lemma entry1084 : certified 42044627736573 40506531840000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1085 : certified 1303383459833763 1256968316160000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1086 : certified 1356278314083 1265829120000 [31, 47] := branch (tc entry1084 (tc entry1085 (ce (by decide))))

private lemma entry1087 : certified 1219294204360617 1174691026944000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1088 : certified 39332071108407 36709094592000 [31, 47] := branch (tc entry1087 (ce (by decide)))

private lemma entry1089 : certified 55610247 50112000 [29, 31, 47] := branch (tc entry1079 (tc entry1083 (tc entry1086 (tc entry1088 (ce (by decide))))))

private lemma entry1090 : certified 849891404901 817837056000 [47] := branch (tc (fun _=>quick 8530959283049 0 (by decide)) (tc (fun _=>quick 542807696033767 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1091 : certified 26346633551931 25378506144000 [47] := branch (tc (fun _=>quick 219442332322679 0 (by decide)) (tc (fun _=>quick 4198602118144057 0 (by decide)) (ce (by decide))))

private lemma entry1092 : certified 816745640109861 786759247872000 [47] := branch (tc (fun _=>quick 12201068862634409 0 (by decide)) (ce (by decide)))

private lemma entry1093 : certified 27415851771 25557408000 [31, 47] := branch (tc entry1090 (tc entry1091 (tc entry1092 (ce (by decide)))))

private lemma entry1094 : certified 24646850742129 23744535859200 [47] := branch (tc (fun _=>quick 43882065966781 0 (by decide)) (tc (fun _=>quick 27204211290323 0 (by decide)) (ce (by decide))))

private lemma entry1095 : certified 764052373005999 736822628380800 [47] := branch (tc (fun _=>quick 1838553268524451 0 (by decide)) (ce (by decide)))

private lemma entry1096 : certified 795059701359 742016745600 [31, 47] := branch (tc entry1094 (tc entry1095 (ce (by decide))))

private lemma entry1097 : certified 714758671521741 688618801152000 [47] := branch (tc (fun _=>quick 2166739600576289 0 (by decide)) (ce (by decide)))

private lemma entry1098 : certified 23056731339411 21519337536000 [31, 47] := branch (tc entry1097 (ce (by decide)))

private lemma entry1099 : certified 945374199 851913600 [29, 31, 47] := branch (tc entry1093 (tc entry1096 (tc entry1098 (ce (by decide)))))

private lemma entry1100 : certified 14448153883317 13903239168000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1101 : certified 447892770382827 431434890432000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1102 : certified 466069480107 434476224000 [31, 47] := branch (tc entry1100 (tc entry1101 (ce (by decide))))

private lemma entry1103 : certified 418996462616193 403657377177600 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1104 : certified 13516014923103 12614293036800 [31, 47] := branch (tc entry1103 (ce (by decide)))

private lemma entry1105 : certified 16071361383 14482540800 [29, 31, 47] := branch (tc entry1102 (tc entry1104 (ce (by decide))))

private lemma entry1106 : certified 245618616016389 236355075072000 [47] := branch (tc (fun _=>quick 3032085512896841 0 (by decide)) (ce (by decide)))

private lemma entry1107 : certified 7614177096508059 7334393423328000 [47] := branch (tc (fun _=>quick 77347796972335511 0 (by decide)) (ce (by decide)))

private lemma entry1108 : certified 7923181161819 7386096096000 [31, 47] := branch (tc entry1106 (tc entry1107 (ce (by decide))))

private lemma entry1109 : certified 7122939864475281 6862175679590400 [47] := branch (tc (fun _=>quick 15522512397555229 0 (by decide)) (ce (by decide)))

private lemma entry1110 : certified 229772253692751 214442989987200 [31, 47] := branch (tc entry1109 (ce (by decide)))

private lemma entry1111 : certified 273213143511 246203203200 [29, 31, 47] := branch (tc entry1108 (tc entry1110 (ce (by decide))))

private lemma entry1112 : certified 4175516472278613 4018036285440000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1113 : certified 134694079750923 125563633920000 [31, 47] := branch (tc entry1112 (ce (by decide)))

private lemma entry1114 : certified 4644623439687 4185454464000 [29, 31, 47] := branch (tc entry1113 (ce (by decide)))

private lemma entry1115 : certified 11319 9600 [17, 29, 31, 47] := branch (tc entry1053 (tc entry1074 (tc entry1089 (tc entry1099 (tc entry1105 (tc entry1111 (tc entry1114 (ce (by decide)))))))))

private lemma entry1116 : certified 1902871047 1838592000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (ce (by decide))))))

private lemma entry1117 : certified 58989002457 57053808000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (ce (by decide))))))

private lemma entry1118 : certified 1828659076167 1768725504000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry1119 : certified 56688431361177 54830548080000 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (tc (fun _=>quick 231 0 (by decide)) (ce (by decide))))

private lemma entry1120 : certified 1757341372196487 1699747047936000 [47] := branch (tc (fun _=>quick 1029 0 (by decide)) (ce (by decide)))

private lemma entry1121 : certified 61382937 57456000 [31, 47] := branch (tc entry1116 (tc entry1117 (tc entry1118 (tc entry1119 (tc entry1120 (ce (by decide)))))))

private lemma entry1122 : certified 55183260363 53380454400 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (ce (by decide))))))

private lemma entry1123 : certified 1710681071253 1656462225600 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry1124 : certified 53031113208843 51351997132800 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1125 : certified 1643964509474133 1591913579256000 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry1126 : certified 1780105173 1668139200 [31, 47] := branch (tc entry1122 (tc entry1123 (tc entry1124 (tc entry1125 (ce (by decide))))))

private lemma entry1127 : certified 1600314550527 1548094464000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry1128 : certified 49609751066337 48039306336000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1129 : certified 1537902283056447 1489266874368000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1130 : certified 51623050017 48377952000 [31, 47] := branch (tc entry1127 (tc entry1128 (tc entry1129 (ce (by decide)))))

private lemma entry1131 : certified 46409121965283 44894800742400 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1132 : certified 1438682780923773 1393141785537600 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1133 : certified 1497068450493 1402962523200 [31, 47] := branch (tc entry1131 (tc entry1132 (ce (by decide))))

private lemma entry1134 : certified 1345864536993207 1301949282816000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1135 : certified 43414985064297 40685915088000 [31, 47] := branch (tc entry1134 (ce (by decide)))

private lemma entry1136 : certified 2116653 1915200 [29, 31, 47] := branch (tc entry1121 (tc entry1126 (tc entry1130 (tc entry1133 (tc entry1135 (ce (by decide)))))))

private lemma entry1137 : certified 32348807799 31358208000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (ce (by decide))))))

private lemma entry1138 : certified 1002813041769 973084392000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry1139 : certified 31087204294839 30166596096000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1140 : certified 963703333140009 935165458920000 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry1141 : certified 1043509929 979944000 [31, 47] := branch (tc entry1137 (tc entry1138 (tc entry1139 (tc entry1140 (ce (by decide))))))

private lemma entry1142 : certified 938115426171 910433305600 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 7 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry1143 : certified 29081578211301 28251883514400 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1144 : certified 901528924550331 875836839987200 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1145 : certified 30261787941 28451040800 [31, 47] := branch (tc entry1142 (tc entry1143 (tc entry1144 (ce (by decide)))))

private lemma entry1146 : certified 27205347358959 26403611136000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1147 : certified 843365768127729 819337058064000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1148 : certified 877591850289 825112848000 [31, 47] := branch (tc entry1146 (tc entry1147 (ce (by decide))))

private lemma entry1149 : certified 788955073409811 765705768217600 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1150 : certified 25450163658381 23928305256800 [31, 47] := branch (tc entry1149 (ce (by decide)))

private lemma entry1151 : certified 35983101 32664800 [29, 31, 47] := branch (tc entry1141 (tc entry1145 (tc entry1148 (tc entry1150 (ce (by decide))))))

private lemma entry1152 : certified 549929732583 533191680000 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 10353 0 (by decide)) (ce (by decide)))))

private lemma entry1153 : certified 17047821710073 16545604320000 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry1154 : certified 528482473012263 512930396160000 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1155 : certified 17739668793 16662240000 [31, 47] := branch (tc entry1152 (tc entry1153 (tc entry1154 (ce (by decide)))))

private lemma entry1156 : certified 15947962244907 15480331776000 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry1157 : certified 494386829592117 480374045424000 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1158 : certified 514450394997 483760368000 [31, 47] := branch (tc entry1156 (tc entry1157 (ce (by decide))))

private lemma entry1159 : certified 462490905102303 448947394560000 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1160 : certified 14919061454913 14029606080000 [31, 47] := branch (tc entry1159 (ce (by decide)))

private lemma entry1161 : certified 611712717 555408000 [29, 31, 47] := branch (tc entry1155 (tc entry1158 (tc entry1160 (ce (by decide)))))

private lemma entry1162 : certified 9348805453911 9064360704000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1163 : certified 289812969071241 281278443096000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1164 : certified 301574369481 283261272000 [31, 47] := branch (tc entry1162 (tc entry1163 (ce (by decide))))

private lemma entry1165 : certified 271115358163419 263168605772800 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1166 : certified 8404576103065989 8166450797887200 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1167 : certified 8745656714949 8224018930400 [31, 47] := branch (tc entry1165 (tc entry1166 (ce (by decide))))

private lemma entry1168 : certified 7862345386739151 7632191712768000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1169 : certified 253624044733521 238505991024000 [31, 47] := branch (tc entry1168 (ce (by decide)))

private lemma entry1170 : certified 10399116189 9442042400 [29, 31, 47] := branch (tc entry1164 (tc entry1167 (tc entry1169 (ce (by decide)))))

private lemma entry1171 : certified 158929692716487 154094234112000 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (tc (fun _=>quick 147 0 (by decide)) (ce (by decide))))

private lemma entry1172 : certified 4926820474211097 4781736702288000 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry1173 : certified 5126764281177 4815444816000 [31, 47] := branch (tc entry1171 (tc entry1172 (ce (by decide))))

private lemma entry1174 : certified 4608961088778123 4473869263718400 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry1175 : certified 148676164154133 139808414491200 [31, 47] := branch (tc entry1174 (ce (by decide)))

private lemma entry1176 : certified 176784975213 160514827200 [29, 31, 47] := branch (tc entry1173 (tc entry1175 (ce (by decide))))

private lemma entry1177 : certified 2701804776180279 2619602082048000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1178 : certified 87154992780009 81862565064000 [31, 47] := branch (tc entry1177 (ce (by decide)))

private lemma entry1179 : certified 3005344578621 2728752168800 [29, 31, 47] := branch (tc entry1178 (ce (by decide)))

private lemma entry1180 : certified 124509 106400 [17, 29, 31, 47] := branch (tc entry1136 (tc entry1151 (tc entry1161 (tc entry1170 (tc entry1176 (tc entry1179 (ce (by decide))))))))

private lemma entry1181 : certified 20931581517 20238336000 [47] := branch (tc (fun _=>quick 73635432097 0 (by decide)) (tc (fun _=>quick 674168431151 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry1182 : certified 648879027027 628020864000 [47] := branch (tc (fun _=>quick 8434580103487 0 (by decide)) (tc (fun _=>quick 13697496897521 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1183 : certified 20115249837837 19469279232000 [47] := branch (tc (fun _=>quick 87202917694177 0 (by decide)) (tc (fun _=>quick 14400699133239791 0 (by decide)) (ce (by decide))))

private lemma entry1184 : certified 623572744972947 603548288640000 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1185 : certified 675212307 632448000 [31, 47] := branch (tc entry1181 (tc entry1182 (tc entry1183 (tc entry1184 (ce (by decide))))))

private lemma entry1186 : certified 607015863993 587586355200 [47] := branch (tc (fun _=>quick 6891947876693 0 (by decide)) (tc (fun _=>quick 79933363122619 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1187 : certified 18817491783783 18233539084800 [47] := branch (tc (fun _=>quick 138911655125003 0 (by decide)) (tc (fun _=>quick 10595995195998949 0 (by decide)) (ce (by decide))))

private lemma entry1188 : certified 583342245297273 565258073702400 [47] := branch (tc (fun _=>quick 8910716950885013 0 (by decide)) (ce (by decide)))

private lemma entry1189 : certified 19581156903 18362073600 [31, 47] := branch (tc entry1186 (tc entry1187 (tc entry1188 (ce (by decide)))))

private lemma entry1190 : certified 17603460055797 17040678912000 [47] := branch (tc (fun _=>quick 263978065137817 0 (by decide)) (tc (fun _=>quick 11424442552041911 0 (by decide)) (ce (by decide))))

private lemma entry1191 : certified 545707261729707 528793567488000 [47] := branch (tc (fun _=>quick 4810688678721607 0 (by decide)) (ce (by decide)))

private lemma entry1192 : certified 567853550187 532521216000 [31, 47] := branch (tc entry1190 (tc entry1191 (ce (by decide))))

private lemma entry1193 : certified 510500341618113 494180363059200 [47] := branch (tc (fun _=>quick 3805694305132973 0 (by decide)) (ce (by decide)))

private lemma entry1194 : certified 16467752955423 15443136345600 [31, 47] := branch (tc entry1193 (ce (by decide)))

private lemma entry1195 : certified 23283183 21081600 [29, 31, 47] := branch (tc entry1185 (tc entry1189 (tc entry1192 (tc entry1194 (ce (by decide))))))

private lemma entry1196 : certified 355836885789 345176064000 [47] := branch (tc (fun _=>quick 981062692241 0 (by decide)) (tc (fun _=>quick 257637276106303 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1197 : certified 11030943459459 10711244736000 [47] := branch (tc (fun _=>quick 144259568376911 0 (by decide)) (tc (fun _=>quick 2418796888722913 0 (by decide)) (ce (by decide))))

private lemma entry1198 : certified 341959247243229 332059373568000 [47] := branch (tc (fun _=>quick 2455459262422481 0 (by decide)) (ce (by decide)))

private lemma entry1199 : certified 11478609219 10786752000 [31, 47] := branch (tc entry1196 (tc entry1197 (tc entry1198 (ce (by decide)))))

private lemma entry1200 : certified 10319269687881 10021611724800 [47] := branch (tc (fun _=>quick 116355782791429 0 (by decide)) (tc (fun _=>quick 4946826148823307 0 (by decide)) (ce (by decide))))

private lemma entry1201 : certified 319897360324311 310983138835200 [47] := branch (tc (fun _=>quick 4509114438240859 0 (by decide)) (ce (by decide)))

private lemma entry1202 : certified 332879667351 313175366400 [31, 47] := branch (tc entry1200 (tc entry1201 (ce (by decide))))

private lemma entry1203 : certified 299258820948549 290638245888000 [47] := branch (tc (fun _=>quick 1647869233467401 0 (by decide)) (ce (by decide)))

private lemma entry1204 : certified 9653510353179 9082445184000 [31, 47] := branch (tc entry1203 (ce (by decide)))

private lemma entry1205 : certified 8678505807507921 8428520636620800 [47] := branch (tc (fun _=>quick 3040369446626269 0 (by decide)) (ce (by decide)))

private lemma entry1206 : certified 279951800242191 263391269894400 [31, 47] := branch (tc entry1205 (ce (by decide)))

private lemma entry1207 : certified 395814111 359558400 [29, 31, 47] := branch (tc entry1199 (tc entry1202 (tc entry1204 (tc entry1206 (ce (by decide))))))

private lemma entry1208 : certified 6049227058413 5869117440000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1209 : certified 187526038810803 182126050560000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1210 : certified 5813307203134893 5646090977280000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1211 : certified 195136356723 183409920000 [31, 47] := branch (tc entry1208 (tc entry1209 (tc entry1210 (ce (by decide)))))

private lemma entry1212 : certified 175427584693977 170400043008000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1213 : certified 5438255125513287 5287726334592000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1214 : certified 5658954344967 5325001344000 [31, 47] := branch (tc entry1212 (tc entry1213 (ce (by decide))))

private lemma entry1215 : certified 5087399956125333 4941796884480000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1216 : certified 164109676004043 154431152640000 [31, 47] := branch (tc entry1215 (ce (by decide)))

private lemma entry1217 : certified 6728839887 6113664000 [29, 31, 47] := branch (tc entry1211 (tc entry1214 (tc entry1216 (ce (by decide)))))

private lemma entry1218 : certified 102836859993021 99776120832000 [47] := branch (tc (fun _=>quick 600051989638769 0 (by decide)) (tc (fun _=>quick 2211379882226527 0 (by decide)) (ce (by decide))))

private lemma entry1219 : certified 3187942659783651 3096177749568000 [47] := branch (tc (fun _=>quick 24314841938386799 0 (by decide)) (ce (by decide)))

private lemma entry1220 : certified 3317318064291 3118003776000 [31, 47] := branch (tc entry1218 (tc entry1219 (ce (by decide))))

private lemma entry1221 : certified 2982268939797609 2896833374822400 [47] := branch (tc (fun _=>quick 20647512124194661 0 (by decide)) (ce (by decide)))

private lemma entry1222 : certified 96202223864439 90526042963200 [31, 47] := branch (tc entry1221 (ce (by decide)))

private lemma entry1223 : certified 114390278079 103933459200 [29, 31, 47] := branch (tc entry1220 (tc entry1222 (ce (by decide))))

private lemma entry1224 : certified 1748226619881357 1696195178496000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1225 : certified 56394407092947 53006099328000 [31, 47] := branch (tc entry1224 (ce (by decide)))

private lemma entry1226 : certified 1944634727343 1766869977600 [29, 31, 47] := branch (tc entry1225 (ce (by decide)))

private lemma entry1227 : certified 1369599 1171200 [17, 29, 31, 47] := branch (tc entry1195 (tc entry1207 (tc entry1217 (tc entry1223 (tc entry1226 (ce (by decide)))))))

private lemma entry1228 : certified 230247396687 222635520000 [47] := branch (tc (fun _=>quick 27726717827 0 (by decide)) (tc (fun _=>quick 123759096469741 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1229 : certified 7137669297297 6908658480000 [47] := branch (tc (fun _=>quick 65997962508317 0 (by decide)) (tc (fun _=>quick 4235970882007411 0 (by decide)) (ce (by decide))))

private lemma entry1230 : certified 221267748216207 214175370240000 [47] := branch (tc (fun _=>quick 1044045245655107 0 (by decide)) (ce (by decide)))

private lemma entry1231 : certified 6859300194702417 6639443434800000 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1232 : certified 7427335377 6957360000 [31, 47] := branch (tc entry1228 (tc entry1229 (tc entry1230 (tc entry1231 (ce (by decide))))))

private lemma entry1233 : certified 6677174503923 6463851264000 [47] := branch (tc (fun _=>quick 39188902060063 0 (by decide)) (tc (fun _=>quick 1387169452346129 0 (by decide)) (ce (by decide))))

private lemma entry1234 : certified 206992409621613 200581384536000 [47] := branch (tc (fun _=>quick 1536220321999873 0 (by decide)) (ce (by decide)))

private lemma entry1235 : certified 6416764698270003 6218224915968000 [47] := branch (tc (fun _=>quick 93796562722364383 0 (by decide)) (ce (by decide)))

private lemma entry1236 : certified 215392725933 201995352000 [31, 47] := branch (tc entry1233 (tc entry1234 (tc entry1235 (ce (by decide)))))

private lemma entry1237 : certified 193638060613767 187459107840000 [47] := branch (tc (fun _=>quick 1287175366026347 0 (by decide)) (ce (by decide)))

private lemma entry1238 : certified 6002779879026777 5817090440160000 [47] := branch (tc (fun _=>quick 2257772206109237 0 (by decide)) (ce (by decide)))

private lemma entry1239 : certified 6246389052057 5858097120000 [31, 47] := branch (tc entry1237 (tc entry1238 (ce (by decide))))

private lemma entry1240 : certified 5615503757799243 5436321548544000 [47] := branch (tc (fun _=>quick 32578413813243943 0 (by decide)) (ce (by decide)))

private lemma entry1241 : certified 181145282509653 169885048392000 [31, 47] := branch (tc entry1240 (ce (by decide)))

private lemma entry1242 : certified 256115013 231912000 [29, 31, 47] := branch (tc entry1232 (tc entry1236 (tc entry1239 (tc entry1241 (ce (by decide))))))

private lemma entry1243 : certified 3914205743679 3797172480000 [47] := branch (tc (fun _=>quick 14343432846931 0 (by decide)) (tc (fun _=>quick 2137655470540573 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1244 : certified 121340378054049 117831008520000 [47] := branch (tc (fun _=>quick 155963028909901 0 (by decide)) (tc (fun _=>quick 25387961729718083 0 (by decide)) (ce (by decide))))

private lemma entry1245 : certified 3761551719675519 3652879925760000 [47] := branch (tc (fun _=>quick 48574235544106771 0 (by decide)) (ce (by decide)))

private lemma entry1246 : certified 126264701409 118661640000 [31, 47] := branch (tc entry1243 (tc entry1244 (tc entry1245 (ce (by decide)))))

private lemma entry1247 : certified 113511966566691 110244574336000 [47] := branch (tc (fun _=>quick 457901125160239 0 (by decide)) (tc (fun _=>quick 228307490993057537 159043165089803179 (by decide)) (ce (by decide))))

private lemma entry1248 : certified 3518870963567421 3421026947364000 [47] := branch (tc (fun _=>quick 19419594225469169 0 (by decide)) (ce (by decide)))

private lemma entry1249 : certified 3661676340861 3445142948000 [31, 47] := branch (tc entry1247 (tc entry1248 (ce (by decide))))

private lemma entry1250 : certified 3291847030434039 3197219228160000 [47] := branch (tc (fun _=>quick 15092048392034491 0 (by decide)) (ce (by decide)))

private lemma entry1251 : certified 106188613884969 99913100880000 [31, 47] := branch (tc entry1250 (ce (by decide)))

private lemma entry1252 : certified 4353955221 3955388000 [29, 31, 47] := branch (tc entry1246 (tc entry1249 (tc entry1251 (ce (by decide)))))

private lemma entry1253 : certified 66541497642543 64564300800000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1254 : certified 2062786426918833 2003510959200000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1255 : certified 2146499923953 2017634400000 [31, 47] := branch (tc entry1253 (tc entry1254 (ce (by decide))))

private lemma entry1256 : certified 1929703431633747 1874516866560000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1257 : certified 62248497794637 58578652080000 [31, 47] := branch (tc entry1256 (ce (by decide)))

private lemma entry1258 : certified 74017238757 67254480000 [29, 31, 47] := branch (tc entry1255 (tc entry1257 (ce (by decide))))

private lemma entry1259 : certified 1131205459923231 1097605482240000 [47] := branch (tc (fun _=>quick 11939556542196979 0 (by decide)) (ce (by decide)))

private lemma entry1260 : certified 36490498707201 34300171320000 [31, 47] := branch (tc entry1259 (ce (by decide)))

private lemma entry1261 : certified 1258293058869 1143339044000 [29, 31, 47] := branch (tc entry1260 (ce (by decide)))

private lemma entry1262 : certified 15065589 12884000 [17, 29, 31, 47] := branch (tc entry1242 (tc entry1252 (tc entry1258 (tc entry1261 (ce (by decide))))))

private lemma entry1263 : certified 2532721363557 2449004544000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry1264 : certified 78514362270267 75995672256000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1265 : certified 2433945230378277 2355942371328000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1266 : certified 81700689147 76531392000 [31, 47] := branch (tc entry1263 (tc entry1264 (tc entry1265 (ce (by decide)))))

private lemma entry1267 : certified 73448919543153 71102765260800 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1268 : certified 2276916505837743 2206407684499200 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1269 : certified 2369319985263 2221961414400 [31, 47] := branch (tc entry1267 (tc entry1268 (ce (by decide))))

private lemma entry1270 : certified 2130018666751437 2062061826048000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1271 : certified 68710279572627 64439432064000 [31, 47] := branch (tc entry1270 (ce (by decide)))

private lemma entry1272 : certified 2817265143 2551046400 [29, 31, 47] := branch (tc entry1266 (tc entry1269 (tc entry1271 (ce (by decide)))))

private lemma entry1273 : certified 43056263180469 41769133056000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1274 : certified 1334744158594539 1296148410144000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1275 : certified 1388911715499 1305285408000 [31, 47] := branch (tc entry1273 (tc entry1274 (ce (by decide))))

private lemma entry1276 : certified 1248631632233601 1212697163059200 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1277 : certified 40278439749471 37896786345600 [31, 47] := branch (tc entry1276 (ce (by decide)))

private lemma entry1278 : certified 47893507431 43509513600 [29, 31, 47] := branch (tc entry1275 (tc entry1277 (ce (by decide))))

private lemma entry1279 : certified 731956474067973 710211317760000 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1280 : certified 23611499163483 22194103680000 [31, 47] := branch (tc entry1279 (ce (by decide)))

private lemma entry1281 : certified 814189626327 739803456000 [29, 31, 47] := branch (tc entry1280 (ce (by decide)))

private lemma entry1282 : certified 165721479 141724800 [17, 29, 31, 47] := branch (tc entry1272 (tc entry1278 (tc entry1281 (ce (by decide)))))

private lemma entry1283 : certified 27859934999127 26939063808000 [47] := branch (tc (fun _=>quick 133155598343387 0 (by decide)) (tc (fun _=>quick 17809745332115221 0 (by decide)) (ce (by decide))))

private lemma entry1284 : certified 863657984972937 835952823792000 [47] := branch (tc (fun _=>quick 1025372760411077 0 (by decide)) (ce (by decide)))

private lemma entry1285 : certified 898707580617 841845744000 [31, 47] := branch (tc entry1283 (tc entry1284 (ce (by decide))))

private lemma entry1286 : certified 807938114974683 782130819225600 [47] := branch (tc (fun _=>quick 1811428642844503 0 (by decide)) (ce (by decide)))

private lemma entry1287 : certified 26062519837893 24441588100800 [31, 47] := branch (tc entry1286 (ce (by decide)))

private lemma entry1288 : certified 30989916573 28061524800 [29, 31, 47] := branch (tc entry1285 (tc entry1287 (ce (by decide))))

private lemma entry1289 : certified 473618894985159 459460699392000 [47] := branch (tc (fun _=>quick 2198172249389611 0 (by decide)) (ce (by decide)))

private lemma entry1290 : certified 15278028870489 14358146856000 [31, 47] := branch (tc entry1289 (ce (by decide)))

private lemma entry1291 : certified 526828581741 478604895200 [29, 31, 47] := branch (tc entry1290 (ce (by decide)))

private lemma entry1292 : certified 8051521214747703 7812328504320000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1293 : certified 259726490798313 244135265760000 [31, 47] := branch (tc entry1292 (ce (by decide)))

private lemma entry1294 : certified 8956085889597 8137842192000 [29, 31, 47] := branch (tc entry1293 (ce (by decide)))

private lemma entry1295 : certified 1822936269 1558973600 [17, 29, 31, 47] := branch (tc entry1288 (tc entry1291 (tc entry1294 (ce (by decide)))))

private lemma entry1296 : certified 306459284990397 296329715712000 [47] := branch (tc (fun _=>quick 1756291279407217 0 (by decide)) (ce (by decide)))

private lemma entry1297 : certified 9885783386787 9260303616000 [31, 47] := branch (tc entry1296 (ce (by decide)))

private lemma entry1298 : certified 340889082303 308676787200 [29, 31, 47] := branch (tc entry1297 (ce (by decide)))

private lemma entry1299 : certified 5209807844836749 5054067929088000 [47] := branch (tc (fun _=>quick 76211628301525601 0 (by decide)) (ce (by decide)))

private lemma entry1300 : certified 168058317575379 157939622784000 [31, 47] := branch (tc entry1299 (ce (by decide)))

private lemma entry1301 : certified 5795114399151 5264654092800 [29, 31, 47] := branch (tc entry1300 (ce (by decide)))

private lemma entry1302 : certified 20052298959 17148710400 [17, 29, 31, 47] := branch (tc entry1298 (tc entry1301 (ce (by decide))))

private lemma entry1303 : certified 3371052134894367 3259626886656000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1304 : certified 108743617254657 101863340208000 [31, 47] := branch (tc entry1303 (ce (by decide)))

private lemma entry1305 : certified 3749779905333 3395444673600 [29, 31, 47] := branch (tc entry1304 (ce (by decide)))

private lemma entry1306 : certified 220575288549 188635815200 [17, 29, 31, 47] := branch (tc entry1305 (ce (by decide)))

private lemma entry1307 : certified 1029 800 [11, 17, 29, 31, 47] := branch (tc entry1115 (tc entry1180 (tc entry1227 (tc entry1262 (tc entry1282 (tc entry1295 (tc entry1302 (tc entry1306 (ce (by decide))))))))))

private lemma entry1308 : certified 1210917939 1161630720 [47] := branch (tc (fun _=>quick 889586911 0 (by decide)) (tc (fun _=>quick 519399675473 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry1309 : certified 37538456109 36046853280 [47] := branch (tc (fun _=>quick 252421074241 0 (by decide)) (tc (fun _=>quick 16314910035983 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry1310 : certified 1163692139379 1117488752640 [47] := branch (tc (fun _=>quick 4178602995871 0 (by decide)) (tc (fun _=>quick 757215275442833 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1311 : certified 36074456320749 34642187632800 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))

private lemma entry1312 : certified 1118308145943219 1073907852917760 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry1313 : certified 39061869 36300960 [31, 47] := branch (tc entry1308 (tc entry1309 (tc entry1310 (tc entry1311 (tc entry1312 (ce (by decide)))))))

private lemma entry1314 : certified 35116620231 33726011904 [47] := branch (tc (fun _=>quick 199094124587 0 (by decide)) (tc (fun _=>quick 13767797584069 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry1315 : certified 1088615227161 1046560306896 [47] := branch (tc (fun _=>quick 838693330037 0 (by decide)) (tc (fun _=>quick 196600466724331 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1316 : certified 33747072041991 32444423451648 [47] := branch (tc (fun _=>quick 471369829699307 0 (by decide)) (tc (fun _=>quick 1938516471186949 0 (by decide)) (ce (by decide))))

private lemma entry1317 : certified 1046159233301721 1005778180938960 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1318 : certified 1132794201 1053937872 [31, 47] := branch (tc entry1314 (tc entry1315 (tc entry1316 (tc entry1317 (ce (by decide))))))

private lemma entry1319 : certified 1018381986699 978093066240 [47] := branch (tc (fun _=>quick 6330366369511 0 (by decide)) (tc (fun _=>quick 209835067315913 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1320 : certified 31569841587669 30351450461760 [47] := branch (tc (fun _=>quick 46064149617721 0 (by decide)) (tc (fun _=>quick 7825196552006423 0 (by decide)) (ce (by decide))))

private lemma entry1321 : certified 978665089217739 940925529722880 [47] := branch (tc (fun _=>quick 9199268051201191 0 (by decide)) (ce (by decide)))

private lemma entry1322 : certified 32851031829 30565408320 [31, 47] := branch (tc entry1319 (tc entry1320 (tc entry1321 (ce (by decide)))))

private lemma entry1323 : certified 29533077614271 28364737641984 [47] := branch (tc (fun _=>quick 362511052854227 0 (by decide)) (tc (fun _=>quick 9325026395636125 0 (by decide)) (ce (by decide))))

private lemma entry1324 : certified 915525406042401 880193264952816 [47] := branch (tc (fun _=>quick 1063476676526285 0 (by decide)) (ce (by decide)))

private lemma entry1325 : certified 952679923041 886398051312 [31, 47] := branch (tc entry1323 (tc entry1324 (ce (by decide))))

private lemma entry1326 : certified 856459250813859 822577430338560 [47] := branch (tc (fun _=>quick 8428815700402351 0 (by decide)) (ce (by decide)))

private lemma entry1327 : certified 27627717768189 25705544698080 [31, 47] := branch (tc entry1326 (ce (by decide)))

private lemma entry1328 : certified 1346961 1210032 [29, 31, 47] := branch (tc entry1313 (tc entry1318 (tc entry1322 (tc entry1325 (tc entry1327 (ce (by decide)))))))

private lemma entry1329 : certified 20585604963 19812257280 [47] := branch (tc (fun _=>quick 190104225263 0 (by decide)) (tc (fun _=>quick 5157058325569 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry1330 : certified 638153753853 614799108720 [47] := branch (tc (fun _=>quick 2798702013233 0 (by decide)) (tc (fun _=>quick 6011325457039 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1331 : certified 19782766369443 19059391503360 [47] := branch (tc (fun _=>quick 41147349292463 0 (by decide)) (tc (fun _=>quick 1352335023393409 0 (by decide)) (ce (by decide))))

private lemma entry1332 : certified 613265757452733 590841755737200 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1333 : certified 664051773 619133040 [31, 47] := branch (tc entry1329 (tc entry1330 (tc entry1331 (tc entry1332 (ce (by decide))))))

private lemma entry1334 : certified 596982543927 575215869696 [47] := branch (tc (fun _=>quick 9128756205691 0 (by decide)) (tc (fun _=>quick 294260083715701 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1335 : certified 18506458861737 17849667456504 [47] := branch (tc (fun _=>quick 115458259724965 0 (by decide)) (tc (fun _=>quick 10121192512375859 0 (by decide)) (ce (by decide))))

private lemma entry1336 : certified 573700224713847 553357666647552 [47] := branch (tc (fun _=>quick 8299571231824699 0 (by decide)) (ce (by decide)))

private lemma entry1337 : certified 19257501417 17975495928 [31, 47] := branch (tc entry1334 (tc entry1335 (tc entry1336 (ce (by decide)))))

private lemma entry1338 : certified 17312493773883 16681920629760 [47] := branch (tc (fun _=>quick 61129214371703 0 (by decide)) (tc (fun _=>quick 11740285350698809 0 (by decide)) (ce (by decide))))

private lemma entry1339 : certified 536687306990373 517660849542240 [47] := branch (tc (fun _=>quick 6503077817500073 0 (by decide)) (ce (by decide)))

private lemma entry1340 : certified 558467541093 521310019680 [31, 47] := branch (tc entry1338 (tc entry1339 (ce (by decide))))

private lemma entry1341 : certified 502062319442607 483776358671616 [47] := branch (tc (fun _=>quick 4820711944780195 0 (by decide)) (ce (by decide)))

private lemma entry1342 : certified 16195558691697 15118011208488 [31, 47] := branch (tc entry1341 (ce (by decide)))

private lemma entry1343 : certified 22898337 20637768 [29, 31, 47] := branch (tc entry1333 (tc entry1337 (tc entry1340 (tc entry1342 (ce (by decide))))))

private lemma entry1344 : certified 349955284371 336872908800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry1345 : certified 10848613815501 10453587451200 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1346 : certified 336307028280531 324071738265600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1347 : certified 11288880141 10527278400 [31, 47] := branch (tc entry1344 (tc entry1345 (tc entry1346 (ce (by decide)))))

private lemma entry1348 : certified 10148703246759 9780543452160 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1349 : certified 314609800649529 303502488999840 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1350 : certified 327377524089 305641982880 [31, 47] := branch (tc entry1348 (tc entry1349 (ce (by decide))))

private lemma entry1351 : certified 294312394156011 283646989209600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1352 : certified 9493948198581 8863968412800 [31, 47] := branch (tc entry1351 (ce (by decide)))

private lemma entry1353 : certified 8535059430524319 8225773916175360 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1354 : certified 275324497758849 257055434880480 [31, 47] := branch (tc entry1353 (ce (by decide)))

private lemma entry1355 : certified 389271729 350909280 [29, 31, 47] := branch (tc entry1347 (tc entry1350 (tc entry1352 (tc entry1354 (ce (by decide))))))

private lemma entry1356 : certified 5949239834307 5726903984640 [47] := branch (tc (fun _=>quick 67594363933967 0 (by decide)) (tc (fun _=>quick 3174630381530401 0 (by decide)) (ce (by decide))))

private lemma entry1357 : certified 184426434863517 177712989273360 [47] := branch (tc (fun _=>quick 2794415633541137 0 (by decide)) (tc (fun _=>quick 1718110218328831 0 (by decide)) (ce (by decide))))

private lemma entry1358 : certified 5717219480769027 5509281633223680 [47] := branch (tc (fun _=>quick 18979781016612047 0 (by decide)) (ce (by decide)))

private lemma entry1359 : certified 191910962397 178965749520 [31, 47] := branch (tc entry1356 (tc entry1357 (tc entry1358 (ce (by decide)))))

private lemma entry1360 : certified 172527955194903 166271112354048 [47] := branch (tc (fun _=>quick 2273397150403099 0 (by decide)) (tc (fun _=>quick 99805141425829077 0 (by decide)) (ce (by decide))))

private lemma entry1361 : certified 5348366611041993 5159600455236552 [47] := branch (tc (fun _=>quick 60134752041646213 0 (by decide)) (ce (by decide)))

private lemma entry1362 : certified 5565417909513 5195972261064 [31, 47] := branch (tc entry1360 (tc entry1361 (ce (by decide))))

private lemma entry1363 : certified 5003310700652187 4822053155066880 [47] := branch (tc (fun _=>quick 68651999019556247 0 (by decide)) (ce (by decide)))

private lemma entry1364 : certified 161397119375877 150689161095840 [31, 47] := branch (tc entry1363 (ce (by decide)))

private lemma entry1365 : certified 6617619393 5965524984 [29, 31, 47] := branch (tc entry1359 (tc entry1362 (tc entry1364 (ce (by decide)))))

private lemma entry1366 : certified 101137077183219 97357432273920 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1367 : certified 3135249392679789 3021122820250080 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1368 : certified 3262486360749 3042419758560 [31, 47] := branch (tc entry1366 (tc entry1367 (ce (by decide))))

private lemma entry1369 : certified 2932975238313351 2826610783686144 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1370 : certified 94612104461721 88331586990192 [31, 47] := branch (tc entry1369 (ce (by decide)))

private lemma entry1371 : certified 112499529681 101413991952 [29, 31, 47] := branch (tc entry1368 (tc entry1370 (ce (by decide))))

private lemma entry1372 : certified 1719330312114723 1655076413191680 [47] := branch (tc (fun _=>quick 6760718083055663 0 (by decide)) (ce (by decide)))

private lemma entry1373 : certified 55462268132733 51721137912240 [31, 47] := branch (tc entry1372 (ce (by decide)))

private lemma entry1374 : certified 1912492004577 1724037930408 [29, 31, 47] := branch (tc entry1373 (ce (by decide)))

private lemma entry1375 : certified 79233 67224 [17, 29, 31, 47] := branch (tc entry1328 (tc entry1343 (tc entry1355 (tc entry1365 (tc entry1371 (tc entry1374 (ce (by decide))))))))

private lemma entry1376 : certified 13320097329 12874740480 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (tc (fun _=>quick 7161 0 (by decide)) (ce (by decide))))))

private lemma entry1377 : certified 412923017199 399519290520 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry1378 : certified 12800613533169 12385500341760 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1379 : certified 396819019528239 383950912930200 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry1380 : certified 429680559 402335640 [31, 47] := branch (tc entry1376 (tc entry1377 (tc entry1378 (tc entry1379 (ce (by decide))))))

private lemma entry1381 : certified 386282822541 373796631936 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry1382 : certified 11974767498771 11599376734764 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1383 : certified 371217792461901 359592359922432 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1384 : certified 12460736211 11681144748 [31, 47] := branch (tc entry1381 (tc entry1382 (tc entry1383 (ce (by decide)))))

private lemma entry1385 : certified 11202201853689 10840531484160 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1386 : certified 347268257464359 336395242617840 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1387 : certified 361361350119 338766608880 [31, 47] := branch (tc entry1385 (tc entry1386 (ce (by decide))))

private lemma entry1388 : certified 324863853756981 314375842198656 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1389 : certified 10479479153451 9824245068708 [31, 47] := branch (tc entry1388 (ce (by decide)))

private lemma entry1390 : certified 14816571 13411188 [29, 31, 47] := branch (tc entry1380 (tc entry1384 (tc entry1387 (tc entry1389 (ce (by decide))))))

private lemma entry1391 : certified 226441654593 219585851520 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry1392 : certified 7019691292383 6814023454980 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1393 : certified 217610430063873 211241589162240 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1394 : certified 6745923331980063 6548496126087300 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry1395 : certified 7304569503 6862057860 [31, 47] := branch (tc entry1391 (tc entry1392 (tc entry1393 (tc entry1394 (ce (by decide))))))

private lemma entry1396 : certified 6566807983197 6375309222464 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 7 0 (by decide)) (ce (by decide))))

private lemma entry1397 : certified 203571047479107 197833814309586 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1398 : certified 6310702471852317 6133047472010368 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1399 : certified 211832515587 199228413202 [31, 47] := branch (tc entry1396 (tc entry1397 (tc entry1398 (ce (by decide)))))

private lemma entry1400 : certified 190437431512713 184891286979840 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1401 : certified 5903560376894103 5737407749093160 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1402 : certified 6143142952023 5777852718120 [31, 47] := branch (tc entry1400 (tc entry1401 (ce (by decide))))

private lemma entry1403 : certified 5522685513868677 5361854641943744 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1404 : certified 178151145608667 167557957560742 [31, 47] := branch (tc entry1403 (ce (by decide)))

private lemma entry1405 : certified 251881707 228735262 [29, 31, 47] := branch (tc entry1395 (tc entry1399 (tc entry1402 (tc entry1404 (ce (by decide))))))

private lemma entry1406 : certified 3849508128081 3733674739200 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 10353 0 (by decide)) (ce (by decide)))))

private lemma entry1407 : certified 119334751970511 115860594250800 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry1408 : certified 3699377311085841 3591795099110400 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1409 : certified 124177681551 116677335600 [31, 47] := branch (tc entry1406 (tc entry1407 (tc entry1408 (ce (by decide)))))

private lemma entry1410 : certified 111635735714349 108401023261440 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry1411 : certified 3460707807144819 3363819253081560 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1412 : certified 3601152764979 3387531976920 [31, 47] := branch (tc entry1410 (tc entry1411 (ce (by decide))))

private lemma entry1413 : certified 3237436335716121 3143754130406400 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1414 : certified 104433430184391 98242316575200 [31, 47] := branch (tc entry1413 (ce (by decide)))

private lemma entry1415 : certified 4281989019 3889244520 [29, 31, 47] := branch (tc entry1409 (tc entry1412 (tc entry1414 (ce (by decide)))))

private lemma entry1416 : certified 65441638177377 63473185829760 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1417 : certified 2028690783498687 1969652297779740 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1418 : certified 2111020586367 1983537057180 [31, 47] := branch (tc entry1416 (tc entry1417 (ce (by decide))))

private lemma entry1419 : certified 1897807507143933 1842838161924032 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1420 : certified 61219597004643 57588692560126 [31, 47] := branch (tc entry1419 (ce (by decide)))

private lemma entry1421 : certified 72793813323 66117901906 [29, 31, 47] := branch (tc entry1418 (tc entry1420 (ce (by decide))))

private lemma entry1422 : certified 1112507849015409 1079044874369280 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry1423 : certified 35887349968239 33720152324040 [31, 47] := branch (tc entry1422 (ce (by decide)))

private lemma entry1424 : certified 1237494826491 1124005077468 [29, 31, 47] := branch (tc entry1423 (ce (by decide)))

private lemma entry1425 : certified 871563 745066 [17, 29, 31, 47] := branch (tc entry1390 (tc entry1405 (tc entry1415 (tc entry1421 (tc entry1424 (ce (by decide)))))))

private lemma entry1426 : certified 146521070619 141718947840 [47] := branch (tc (fun _=>quick 1901011225111 0 (by decide)) (tc (fun _=>quick 10917627568793 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1427 : certified 4542153189189 4397716100160 [47] := branch (tc (fun _=>quick 29282855671561 0 (by decide)) (tc (fun _=>quick 213054559753223 0 (by decide)) (ce (by decide))))

private lemma entry1428 : certified 140806748864859 136333627822080 [47] := branch (tc (fun _=>quick 2056509372982231 0 (by decide)) (tc (fun _=>quick 59558702041302233 0 (by decide)) (ce (by decide))))

private lemma entry1429 : certified 4365009214810629 4226346891201600 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1430 : certified 4726486149 4428717120 [31, 47] := branch (tc entry1426 (tc entry1427 (tc entry1428 (tc entry1429 (ce (by decide))))))

private lemma entry1431 : certified 4249111047951 4114573452288 [47] := branch (tc (fun _=>quick 33288382973123 0 (by decide)) (tc (fun _=>quick 1066207699378093 0 (by decide)) (ce (by decide))))

private lemma entry1432 : certified 131722442486481 127680357441312 [47] := branch (tc (fun _=>quick 1186270065328349 0 (by decide)) (tc (fun _=>quick 41927035390622803 0 (by decide)) (ce (by decide))))

private lemma entry1433 : certified 4083395717080911 3958219661101056 [47] := branch (tc (fun _=>quick 47242976164026755 0 (by decide)) (ce (by decide)))

private lemma entry1434 : certified 137068098321 128580420384 [31, 47] := branch (tc entry1431 (tc entry1432 (tc entry1433 (ce (by decide)))))

private lemma entry1435 : certified 123224220390579 119327354081280 [47] := branch (tc (fun _=>quick 31868633678431 0 (by decide)) (tc (fun _=>quick 9804985836401873 0 (by decide)) (ce (by decide))))

private lemma entry1436 : certified 3819950832107949 3702876956334720 [47] := branch (tc (fun _=>quick 47780085521534401 0 (by decide)) (ce (by decide)))

private lemma entry1437 : certified 3974974851309 3728979815040 [31, 47] := branch (tc entry1435 (tc entry1436 (ce (by decide))))

private lemma entry1438 : certified 3573502391326791 3460497992322048 [47] := branch (tc (fun _=>quick 4785150073961387 0 (by decide)) (ce (by decide)))

private lemma entry1439 : certified 115274270687961 108140562260064 [31, 47] := branch (tc entry1438 (ce (by decide)))

private lemma entry1440 : certified 162982281 147623904 [29, 31, 47] := branch (tc entry1430 (tc entry1434 (tc entry1437 (tc entry1439 (ce (by decide))))))

private lemma entry1441 : certified 2490858200523 2417095388160 [47] := branch (tc (fun _=>quick 24572699840423 0 (by decide)) (tc (fun _=>quick 1713180617336329 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1442 : certified 77216604216213 75005491263840 [47] := branch (tc (fun _=>quick 179930624327033 0 (by decide)) (tc (fun _=>quick 47694553862828119 0 (by decide)) (ce (by decide))))

private lemma entry1443 : certified 2393714730702603 2325245763409920 [47] := branch (tc (fun _=>quick 31458102010482023 0 (by decide)) (ce (by decide)))

private lemma entry1444 : certified 80350264533 75534230880 [31, 47] := branch (tc entry1441 (tc entry1442 (tc entry1443 (ce (by decide)))))

private lemma entry1445 : certified 72234887815167 70176336102912 [47] := branch (tc (fun _=>quick 35520151079827 0 (by decide)) (tc (fun _=>quick 43116897567719901 0 (by decide)) (ce (by decide))))

private lemma entry1446 : certified 2239281522270177 2177659429693488 [47] := branch (tc (fun _=>quick 17828198934242317 0 (by decide)) (ce (by decide)))

private lemma entry1447 : certified 2330157671457 2193010503216 [31, 47] := branch (tc entry1445 (tc entry1446 (ce (by decide))))

private lemma entry1448 : certified 2094811746639843 2035194316830720 [47] := branch (tc (fun _=>quick 5118132421413743 0 (by decide)) (ce (by decide)))

private lemma entry1449 : certified 67574572472253 63599822400960 [31, 47] := branch (tc entry1448 (ce (by decide)))

private lemma entry1450 : certified 2770698777 2517807696 [29, 31, 47] := branch (tc entry1444 (tc entry1447 (tc entry1449 (ce (by decide)))))

private lemma entry1451 : certified 42344589408891 41098494873600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1452 : certified 1312682271675621 1275337669046400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1453 : certified 1365954497061 1284327964800 [31, 47] := branch (tc entry1451 (tc entry1452 (ce (by decide))))

private lemma entry1454 : certified 1227993092857839 1193226301163520 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1455 : certified 39612680414769 37288321911360 [31, 47] := branch (tc entry1454 (ce (by decide)))

private lemma entry1456 : certified 47101879209 42810932160 [29, 31, 47] := branch (tc entry1453 (tc entry1455 (ce (by decide))))

private lemma entry1457 : certified 719858019951147 698682286126080 [47] := branch (tc (fun _=>quick 4969050140954567 0 (by decide)) (ce (by decide)))

private lemma entry1458 : certified 23221226450037 21833821441440 [31, 47] := branch (tc entry1457 (ce (by decide)))

private lemma entry1459 : certified 800731946553 727794048048 [29, 31, 47] := branch (tc entry1458 (ce (by decide)))

private lemma entry1460 : certified 9587193 8201328 [17, 29, 31, 47] := branch (tc entry1440 (tc entry1450 (tc entry1456 (tc entry1459 (ce (by decide))))))

private lemma entry1461 : certified 1611731776809 1559005228800 [47] := branch (tc (fun _=>quick 3148846705061 0 (by decide)) (tc (fun _=>quick 898230916921963 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1462 : certified 49963685081079 48377881006200 [47] := branch (tc (fun _=>quick 532275554124731 0 (by decide)) (tc (fun _=>quick 24211587997678573 0 (by decide)) (ce (by decide))))

private lemma entry1463 : certified 1548874237513449 1499763030105600 [47] := branch (tc (fun _=>quick 19675823790403301 0 (by decide)) (ce (by decide)))

private lemma entry1464 : certified 51991347639 48718913400 [31, 47] := branch (tc entry1461 (tc entry1462 (tc entry1463 (ce (by decide)))))

private lemma entry1465 : certified 46740221527461 45263118476160 [47] := branch (tc (fun _=>quick 418767787374889 0 (by decide)) (tc (fun _=>quick 27623585418700967 0 (by decide)) (ce (by decide))))

private lemma entry1466 : certified 1448946867351291 1404571145213340 [47] := branch (tc (fun _=>quick 9706386444882679 0 (by decide)) (ce (by decide)))

private lemma entry1467 : certified 1507749081531 1414472452380 [31, 47] := branch (tc entry1465 (tc entry1466 (ce (by decide))))

private lemma entry1468 : certified 1355466424296369 1312682402649600 [47] := branch (tc (fun _=>quick 7997177809917821 0 (by decide)) (ce (by decide)))

private lemma entry1469 : certified 43724723364399 41021325082800 [31, 47] := branch (tc entry1468 (ce (by decide)))

private lemma entry1470 : certified 1792805091 1623963780 [29, 31, 47] := branch (tc entry1464 (tc entry1467 (tc entry1469 (ce (by decide)))))

private lemma entry1471 : certified 27399440205753 26589700291200 [47] := branch (tc (fun _=>quick 147730296296533 0 (by decide)) (tc (fun _=>quick 13916722468609339 0 (by decide)) (ce (by decide))))

private lemma entry1472 : certified 849382646378343 825111637161300 [47] := branch (tc (fun _=>quick 13081322776960843 0 (by decide)) (ce (by decide)))

private lemma entry1473 : certified 883852909863 830928134100 [31, 47] := branch (tc entry1471 (tc entry1472 (ce (by decide))))

private lemma entry1474 : certified 794583765966837 771987631787840 [47] := branch (tc (fun _=>quick 7706938370426777 0 (by decide)) (ce (by decide)))

private lemma entry1475 : certified 25631734386027 24124613493370 [31, 47] := branch (tc entry1474 (ce (by decide)))

private lemma entry1476 : certified 30477686547 27697604470 [29, 31, 47] := branch (tc entry1473 (tc entry1475 (ce (by decide))))

private lemma entry1477 : certified 465790483497801 452111516352000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1478 : certified 15025499467671 14128484886000 [31, 47] := branch (tc entry1477 (ce (by decide)))

private lemma entry1479 : certified 518120671299 470949496200 [29, 31, 47] := branch (tc entry1478 (ce (by decide)))

private lemma entry1480 : certified 7918438219462617 7685982389385600 [47] := branch (tc (fun _=>quick 43226498319906997 0 (by decide)) (ce (by decide)))

private lemma entry1481 : certified 255433490950407 240186949668300 [31, 47] := branch (tc entry1480 (ce (by decide)))

private lemma entry1482 : certified 8808051412083 8006231655610 [29, 31, 47] := branch (tc entry1481 (ce (by decide)))

private lemma entry1483 : certified 105459123 90220210 [17, 29, 31, 47] := branch (tc entry1470 (tc entry1476 (tc entry1479 (tc entry1482 (ce (by decide))))))

private lemma entry1484 : certified 17729049544899 17149154319360 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1485 : certified 549600535891869 532159694972640 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1486 : certified 571904824029 535911072480 [31, 47] := branch (tc entry1484 (tc entry1485 (ce (by decide))))

private lemma entry1487 : certified 514142436802071 497897113738752 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1488 : certified 16585239896841 15559284804336 [31, 47] := branch (tc entry1487 (ce (by decide)))

private lemma entry1489 : certified 19720856001 17863702416 [29, 31, 47] := branch (tc entry1486 (tc entry1488 (ce (by decide))))

private lemma entry1490 : certified 301393842263283 292488354224640 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1491 : certified 9722382008493 9140261069520 [31, 47] := branch (tc entry1490 (ce (by decide)))

private lemma entry1492 : certified 8740421425635207 8491911884322048 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1493 : certified 281949078246297 265372246385064 [31, 47] := branch (tc entry1492 (ce (by decide)))

private lemma entry1494 : certified 335254552017 304675368984 [29, 31, 47] := branch (tc entry1491 (tc entry1493 (ce (by decide))))

private lemma entry1495 : certified 5123695318475811 4973254752614400 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1496 : certified 165280494144381 155414211019200 [31, 47] := branch (tc entry1495 (ce (by decide)))

private lemma entry1497 : certified 5699327384289 5180473700640 [29, 31, 47] := branch (tc entry1496 (ce (by decide)))

private lemma entry1498 : certified 1160050353 992427912 [17, 29, 31, 47] := branch (tc entry1489 (tc entry1494 (tc entry1497 (ce (by decide)))))

private lemma entry1499 : certified 195019544993889 188640794315520 [47] := branch (tc (fun _=>quick 810722829275021 0 (by decide)) (ce (by decide)))

private lemma entry1500 : certified 6045605894810559 5853759648603480 [47] := branch (tc (fun _=>quick 15838510543811411 0 (by decide)) (ce (by decide)))

private lemma entry1501 : certified 6290953064319 5895024822360 [31, 47] := branch (tc entry1499 (tc entry1500 (ce (by decide))))

private lemma entry1502 : certified 5655566804822781 5476871061627264 [47] := branch (tc (fun _=>quick 86454061118034481 0 (by decide)) (ce (by decide)))

private lemma entry1503 : certified 182437638865251 171152220675852 [31, 47] := branch (tc entry1502 (ce (by decide)))

private lemma entry1504 : certified 216929416011 196500827412 [29, 31, 47] := branch (tc entry1501 (tc entry1503 (ce (by decide))))

private lemma entry1505 : certified 3315332264896113 3217373547492480 [47] := branch (tc (fun _=>quick 3924072959421373 0 (by decide)) (ce (by decide)))

private lemma entry1506 : certified 106946202093423 100542923359140 [31, 47] := branch (tc entry1505 (ce (by decide)))

private lemma entry1507 : certified 3687800072187 3351430778638 [29, 31, 47] := branch (tc entry1506 (ce (by decide)))

private lemma entry1508 : certified 12760553883 10916712634 [17, 29, 31, 47] := branch (tc entry1504 (tc entry1507 (ce (by decide))))

private lemma entry1509 : certified 2145214994932779 2075048834273280 [47] := branch (tc (fun _=>quick 15778575857509831 0 (by decide)) (ce (by decide)))

private lemma entry1510 : certified 69200483707509 64845276071040 [31, 47] := branch (tc entry1509 (ce (by decide)))

private lemma entry1511 : certified 2386223576121 2161509202368 [29, 31, 47] := branch (tc entry1510 (ce (by decide)))

private lemma entry1512 : certified 140366092713 120083844576 [17, 29, 31, 47] := branch (tc entry1511 (ce (by decide)))

private lemma entry1513 : certified 7203 5602 [11, 17, 29, 31, 47] := branch (tc entry1375 (tc entry1425 (tc entry1460 (tc entry1483 (tc entry1498 (tc entry1508 (tc entry1512 (ce (by decide)))))))))

private lemma entry1514 : certified 8476425573 8131829760 [47] := branch (tc (fun _=>quick 49925713513 0 (by decide)) (tc (fun _=>quick 2793970900199 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 1023 0 (by decide)) (ce (by decide))))))

private lemma entry1515 : certified 262769192763 252340842240 [47] := branch (tc (fun _=>quick 2485753340023 0 (by decide)) (tc (fun _=>quick 120899096682809 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1516 : certified 8145844975653 7822820229120 [47] := branch (tc (fun _=>quick 77473694905513 0 (by decide)) (tc (fun _=>quick 3253888795003559 0 (by decide)) (ce (by decide))))

private lemma entry1517 : certified 252521194245243 242507681222400 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1518 : certified 7828157021602533 7517738372014080 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry1519 : certified 273433083 254119680 [31, 47] := branch (tc entry1514 (tc entry1515 (tc entry1516 (tc entry1517 (tc entry1518 (ce (by decide)))))))

private lemma entry1520 : certified 245816341617 236094124032 [47] := branch (tc (fun _=>quick 766076186045 0 (by decide)) (tc (fun _=>quick 84951579220435 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1521 : certified 7620306590127 7326295786368 [47] := branch (tc (fun _=>quick 48637253867171 0 (by decide)) (tc (fun _=>quick 3961443282938701 0 (by decide)) (ce (by decide))))

private lemma entry1522 : certified 236229504293937 227122547318784 [47] := branch (tc (fun _=>quick 1917122426976509 0 (by decide)) (ce (by decide)))

private lemma entry1523 : certified 7323114633112047 7040806344823680 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1524 : certified 7929559407 7377941376 [31, 47] := branch (tc entry1520 (tc entry1521 (tc entry1522 (tc entry1523 (ce (by decide))))))

private lemma entry1525 : certified 7128673906893 6847000657920 [47] := branch (tc (fun _=>quick 79103095697953 0 (by decide)) (tc (fun _=>quick 2376281145101999 0 (by decide)) (ce (by decide))))

private lemma entry1526 : certified 220988891113683 212470989166080 [47] := branch (tc (fun _=>quick 667262954055103 0 (by decide)) (ce (by decide)))

private lemma entry1527 : certified 6850655624524173 6586814632919040 [47] := branch (tc (fun _=>quick 99622303165810273 0 (by decide)) (ce (by decide)))

private lemma entry1528 : certified 229957222803 213968770560 [31, 47] := branch (tc entry1525 (tc entry1526 (tc entry1527 (ce (by decide)))))

private lemma entry1529 : certified 206731543299897 198563290140672 [47] := branch (tc (fun _=>quick 2607891821273813 0 (by decide)) (ce (by decide)))

private lemma entry1530 : certified 6408677842296807 6161667097177728 [47] := branch (tc (fun _=>quick 14054013794131595 0 (by decide)) (ce (by decide)))

private lemma entry1531 : certified 6668759461287 6205102816896 [31, 47] := branch (tc entry1529 (tc entry1530 (ce (by decide))))

private lemma entry1532 : certified 5995214755697013 5758335685140480 [47] := branch (tc (fun _=>quick 8298579413311513 0 (by decide)) (ce (by decide)))

private lemma entry1533 : certified 193394024377323 179947990160640 [31, 47] := branch (tc entry1532 (ce (by decide)))

private lemma entry1534 : certified 9428727 8470656 [29, 31, 47] := branch (tc entry1519 (tc entry1524 (tc entry1528 (tc entry1531 (tc entry1533 (ce (by decide)))))))

private lemma entry1535 : certified 144099234741 138692874240 [47] := branch (tc (fun _=>quick 1067196670169 0 (by decide)) (tc (fun _=>quick 70299664418167 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1536 : certified 4467076276971 4303813253760 [47] := branch (tc (fun _=>quick 21151534292999 0 (by decide)) (tc (fun _=>quick 239143788987817 0 (by decide)) (ce (by decide))))

private lemma entry1537 : certified 138479364586101 133422545018880 [47] := branch (tc (fun _=>quick 333831539409689 0 (by decide)) (tc (fun _=>quick 23482846907742007 0 (by decide)) (ce (by decide))))

private lemma entry1538 : certified 4292860302169131 4136103229737600 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1539 : certified 4648362411 4334152320 [31, 47] := branch (tc entry1535 (tc entry1536 (tc entry1537 (tc entry1538 (ce (by decide))))))

private lemma entry1540 : certified 4178877807489 4026716448768 [47] := branch (tc (fun _=>quick 56399033302765 0 (by decide)) (tc (fun _=>quick 1814878761193379 0 (by decide)) (ce (by decide))))

private lemma entry1541 : certified 129545212032159 124954044800832 [47] := branch (tc (fun _=>quick 1109945711540083 0 (by decide)) (tc (fun _=>quick 62574192775260605 0 (by decide)) (ce (by decide))))

private lemma entry1542 : certified 4015901572996929 3873701223714816 [47] := branch (tc (fun _=>quick 61296320340743725 0 (by decide)) (ce (by decide)))

private lemma entry1543 : certified 134802509919 125834889024 [31, 47] := branch (tc entry1540 (tc entry1541 (tc entry1542 (ce (by decide)))))

private lemma entry1544 : certified 121187456417181 116779400110080 [47] := branch (tc (fun _=>quick 1729202256306449 0 (by decide)) (tc (fun _=>quick 39784026932282047 0 (by decide)) (ce (by decide))))

private lemma entry1545 : certified 3756811148932611 3623810759665920 [47] := branch (tc (fun _=>quick 54987303698757839 0 (by decide)) (ce (by decide)))

private lemma entry1546 : certified 3909272787651 3649356253440 [31, 47] := branch (tc entry1544 (tc entry1545 (ce (by decide))))

private lemma entry1547 : certified 3514436236098249 3386607226288128 [47] := branch (tc (fun _=>quick 18187624223439493 0 (by decide)) (ce (by decide)))

private lemma entry1548 : certified 113368910841879 105831475821504 [31, 47] := branch (tc entry1547 (ce (by decide)))

private lemma entry1549 : certified 160288359 144471744 [29, 31, 47] := branch (tc entry1539 (tc entry1543 (tc entry1546 (tc entry1548 (ce (by decide))))))

private lemma entry1550 : certified 2449686990597 2358230630400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry1551 : certified 75940296708507 73178844249600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1552 : certified 2354149197963717 2268617866444800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1553 : certified 79022160987 73694707200 [31, 47] := branch (tc entry1550 (tc entry1551 (tc entry1552 (ce (by decide)))))

private lemma entry1554 : certified 71040922727313 68467295969280 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1555 : certified 2202268604546703 2124625778046720 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1556 : certified 2291642668623 2139602999040 [31, 47] := branch (tc entry1554 (tc entry1555 (ce (by decide))))

private lemma entry1557 : certified 2060186759092077 1985630190796800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1558 : certified 66457637390067 62050943462400 [31, 47] := branch (tc entry1557 (ce (by decide)))

private lemma entry1559 : certified 2724902103 2456490240 [29, 31, 47] := branch (tc entry1553 (tc entry1556 (tc entry1558 (ce (by decide)))))

private lemma entry1560 : certified 41644678840149 40090372485120 [47] := branch (tc (fun _=>quick 476893657829561 0 (by decide)) (tc (fun _=>quick 1704746815495063 0 (by decide)) (ce (by decide))))

private lemma entry1561 : certified 1290985044044619 1244054371178880 [47] := branch (tc (fun _=>quick 13329913663818791 0 (by decide)) (ce (by decide)))

private lemma entry1562 : certified 1343376736779 1252824140160 [31, 47] := branch (tc entry1560 (tc entry1561 (ce (by decide))))

private lemma entry1563 : certified 1207695686364321 1163957147817984 [47] := branch (tc (fun _=>quick 1345786063431757 0 (by decide)) (ce (by decide)))

private lemma entry1564 : certified 38957925366591 36373660869312 [31, 47] := branch (tc entry1563 (ce (by decide)))

private lemma entry1565 : certified 46323335751 41760804672 [29, 31, 47] := branch (tc entry1562 (tc entry1564 (ce (by decide))))

private lemma entry1566 : certified 707959540282533 681536784015360 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1567 : certified 22837404525243 21298024500480 [31, 47] := branch (tc entry1566 (ce (by decide)))

private lemma entry1568 : certified 787496707767 709934150016 [29, 31, 47] := branch (tc entry1567 (ce (by decide)))

private lemma entry1569 : certified 554631 470592 [17, 29, 31, 47] := branch (tc entry1534 (tc entry1549 (tc entry1559 (tc entry1565 (tc entry1568 (ce (by decide)))))))

private lemma entry1570 : certified 93240681303 90127779840 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry1571 : certified 2890461120393 2796777668160 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry1572 : certified 89604294732183 86702924206080 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1573 : certified 2777733136697673 2687793466881600 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry1574 : certified 3007763913 2816493120 [31, 47] := branch (tc entry1570 (tc entry1571 (tc entry1572 (tc entry1573 (ce (by decide))))))

private lemma entry1575 : certified 2703979757787 2616709874688 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry1576 : certified 83823372491397 81199778298912 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1577 : certified 2598524547233307 2517274899449856 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1578 : certified 87225153477 81772183584 [31, 47] := branch (tc entry1575 (tc entry1576 (tc entry1577 (ce (by decide)))))

private lemma entry1579 : certified 78415412975823 75887590625280 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1580 : certified 2430877802250513 2354886796590720 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1581 : certified 2529529450833 2371487207040 [31, 47] := branch (tc entry1579 (tc entry1580 (ce (by decide))))

private lemma entry1582 : certified 2274046976298867 2200743132392448 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1583 : certified 73356354074157 68773222887264 [31, 47] := branch (tc entry1582 (ce (by decide)))

private lemma entry1584 : certified 103715997 93883104 [29, 31, 47] := branch (tc entry1574 (tc entry1578 (tc entry1581 (tc entry1583 (ce (by decide))))))

private lemma entry1585 : certified 1585091582151 1537179356160 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry1586 : certified 49137839046681 47700596895840 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1587 : certified 1523273010447111 1478766540625920 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1588 : certified 51131986521 48036854880 [31, 47] := branch (tc entry1585 (tc entry1586 (tc entry1587 (ce (by decide)))))

private lemma entry1589 : certified 45967655882379 44629440640512 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1590 : certified 1424997332353749 1384907329875888 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1591 : certified 1482827609109 1394670020016 [31, 47] := branch (tc entry1589 (tc entry1590 (ce (by decide))))

private lemma entry1592 : certified 1333062020588991 1294305017886720 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1593 : certified 43002000664161 40447031808960 [31, 47] := branch (tc entry1592 (ce (by decide)))

private lemma entry1594 : certified 1763171949 1601228496 [29, 31, 47] := branch (tc entry1588 (tc entry1591 (tc entry1593 (ce (by decide)))))

private lemma entry1595 : certified 26946556896567 26137056153600 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry1596 : certified 835343263793577 811065523766400 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1597 : certified 869243770857 816783004800 [31, 47] := branch (tc entry1595 (tc entry1596 (ce (by decide))))

private lemma entry1598 : certified 781450150000443 758845863659520 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1599 : certified 25208069354853 23713933239360 [31, 47] := branch (tc entry1598 (ce (by decide)))

private lemma entry1600 : certified 29973923133 27226100160 [29, 31, 47] := branch (tc entry1597 (tc entry1599 (ce (by decide))))

private lemma entry1601 : certified 458091467241639 444334961710080 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1602 : certified 14777144104569 13885467553440 [31, 47] := branch (tc entry1601 (ce (by decide)))

private lemma entry1603 : certified 509556693261 462848918448 [29, 31, 47] := branch (tc entry1602 (ce (by decide)))

private lemma entry1604 : certified 7787554943107863 7553699356170240 [47] := branch (tc (fun _=>quick 147 0 (by decide)) (ce (by decide)))

private lemma entry1605 : certified 251211449777673 236053104880320 [31, 47] := branch (tc entry1604 (ce (by decide)))

private lemma entry1606 : certified 8662463785437 7868436829344 [29, 31, 47] := branch (tc entry1605 (ce (by decide)))

private lemma entry1607 : certified 6100941 5215728 [17, 29, 31, 47] := branch (tc entry1584 (tc entry1594 (tc entry1600 (tc entry1603 (tc entry1606 (ce (by decide)))))))

private lemma entry1608 : certified 1025647494333 992083230720 [47] := branch (tc (fun _=>quick 8553215770993 0 (by decide)) (tc (fun _=>quick 427615062626399 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1609 : certified 31795072324323 30785582753280 [47] := branch (tc (fun _=>quick 284043716856943 0 (by decide)) (tc (fun _=>quick 16539429784113089 0 (by decide)) (ce (by decide))))

private lemma entry1610 : certified 985647242054013 954384067952640 [47] := branch (tc (fun _=>quick 8805644680489393 0 (by decide)) (ce (by decide)))

private lemma entry1611 : certified 33085403043 31002600960 [31, 47] := branch (tc entry1608 (tc entry1609 (tc entry1610 (ce (by decide)))))

private lemma entry1612 : certified 29743777335657 28803483131904 [47] := branch (tc (fun _=>quick 416687094640229 0 (by decide)) (tc (fun _=>quick 18686188113715627 0 (by decide)) (ce (by decide))))

private lemma entry1613 : certified 922057097405367 893808085936896 [47] := branch (tc (fun _=>quick 1852683288846587 0 (by decide)) (ce (by decide)))

private lemma entry1614 : certified 959476688247 900108847872 [31, 47] := branch (tc entry1612 (tc entry1613 (ce (by decide))))

private lemma entry1615 : certified 862569542734053 835334080266240 [47] := branch (tc (fun _=>quick 10160018291041513 0 (by decide)) (ce (by decide)))

private lemma entry1616 : certified 27824823959163 26104190008320 [31, 47] := branch (tc entry1615 (ce (by decide)))

private lemma entry1617 : certified 1140875967 1033420032 [29, 31, 47] := branch (tc entry1611 (tc entry1614 (tc entry1616 (ce (by decide)))))

private lemma entry1618 : certified 17436007403661 16920530657280 [47] := branch (tc (fun _=>quick 34065370876769 0 (by decide)) (tc (fun _=>quick 11994020925757807 0 (by decide)) (ce (by decide))))

private lemma entry1619 : certified 540516229513491 525065216958720 [47] := branch (tc (fun _=>quick 3706149273306239 0 (by decide)) (ce (by decide)))

private lemma entry1620 : certified 562451851731 528766583040 [31, 47] := branch (tc entry1618 (tc entry1619 (ce (by decide))))

private lemma entry1621 : certified 505644214706169 491259406749696 [47] := branch (tc (fun _=>quick 6840958830664981 0 (by decide)) (ce (by decide)))

private lemma entry1622 : certified 16311103700199 15351856460928 [31, 47] := branch (tc entry1621 (ce (by decide)))

private lemma entry1623 : certified 19394891439 17625552768 [29, 31, 47] := branch (tc entry1620 (tc entry1622 (ce (by decide))))

private lemma entry1624 : certified 296412125862237 287704136908800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1625 : certified 9561681479427 8990754278400 [31, 47] := branch (tc entry1624 (ce (by decide)))

private lemma entry1626 : certified 8595951650004873 8353010108252160 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1627 : certified 277288762903383 261031565882880 [31, 47] := branch (tc entry1626 (ce (by decide)))

private lemma entry1628 : certified 329713154463 299691809280 [29, 31, 47] := branch (tc entry1625 (tc entry1627 (ce (by decide))))

private lemma entry1629 : certified 5039006139658029 4891025443184640 [47] := branch (tc (fun _=>quick 931652368728641 0 (by decide)) (ce (by decide)))

private lemma entry1630 : certified 162548585150259 152844545099520 [31, 47] := branch (tc entry1629 (ce (by decide)))

private lemma entry1631 : certified 5605123625871 5094818169984 [29, 31, 47] := branch (tc entry1630 (ce (by decide)))

private lemma entry1632 : certified 67110351 57412224 [17, 29, 31, 47] := branch (tc entry1617 (tc entry1623 (tc entry1628 (tc entry1631 (ce (by decide))))))

private lemma entry1633 : certified 11282122437663 10913593190400 [47] := branch (tc (fun _=>quick 117523041486323 0 (by decide)) (tc (fun _=>quick 6942539541526909 0 (by decide)) (ce (by decide))))

private lemma entry1634 : certified 349745795567553 338662438689600 [47] := branch (tc (fun _=>quick 856283514581933 0 (by decide)) (ce (by decide)))

private lemma entry1635 : certified 363939433473 341049787200 [31, 47] := branch (tc entry1633 (tc entry1634 (ce (by decide))))

private lemma entry1636 : certified 327181550692227 316857988961280 [47] := branch (tc (fun _=>quick 716772875805007 0 (by decide)) (ce (by decide)))

private lemma entry1637 : certified 10554243570717 9901812155040 [31, 47] := branch (tc entry1636 (ce (by decide)))

private lemma entry1638 : certified 12549635637 11368326240 [29, 31, 47] := branch (tc entry1635 (tc entry1637 (ce (by decide))))

private lemma entry1639 : certified 191796081440271 186137394969600 [47] := branch (tc (fun _=>quick 1593307319790019 0 (by decide)) (ce (by decide)))

private lemma entry1640 : certified 5945678524648401 5776076037650400 [47] := branch (tc (fun _=>quick 66649555600809949 0 (by decide)) (ce (by decide)))

private lemma entry1641 : certified 6186970369041 5816793592800 [31, 47] := branch (tc entry1639 (tc entry1640 (ce (by decide))))

private lemma entry1642 : certified 5562086361767859 5404189033950720 [47] := branch (tc (fun _=>quick 31305484687854431 0 (by decide)) (ce (by decide)))

private lemma entry1643 : certified 179422140702189 168880907310960 [31, 47] := branch (tc entry1642 (ce (by decide)))

private lemma entry1644 : certified 213343805829 193893119760 [29, 31, 47] := branch (tc entry1641 (tc entry1643 (ce (by decide))))

private lemma entry1645 : certified 3260533384484607 3164942025216000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1646 : certified 105178496273697 98904438288000 [31, 47] := branch (tc entry1645 (ce (by decide)))

private lemma entry1647 : certified 3626844699093 3296814609600 [29, 31, 47] := branch (tc entry1646 (ce (by decide)))

private lemma entry1648 : certified 738213861 631573680 [17, 29, 31, 47] := branch (tc entry1638 (tc entry1644 (tc entry1647 (ce (by decide)))))

private lemma entry1649 : certified 124103346814293 120050202746880 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1650 : certified 3847203751243083 3725307853989120 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1651 : certified 4003333768203 3751568835840 [31, 47] := branch (tc entry1649 (tc entry1650 (ce (by decide))))

private lemma entry1652 : certified 3598997057614497 3485457553084416 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1653 : certified 116096679277887 108920548533888 [31, 47] := branch (tc entry1652 (ce (by decide)))

private lemma entry1654 : certified 138045992007 125052294528 [29, 31, 47] := branch (tc entry1651 (tc entry1653 (ce (by decide))))

private lemma entry1655 : certified 2109756895842981 2047522902405120 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1656 : certified 68056674059451 63985090700160 [31, 47] := branch (tc entry1655 (ce (by decide)))

private lemma entry1657 : certified 2346781864119 2132836356672 [29, 31, 47] := branch (tc entry1656 (ce (by decide)))

private lemma entry1658 : certified 8120352471 6947349696 [17, 29, 31, 47] := branch (tc entry1654 (tc entry1657 (ce (by decide))))

private lemma entry1659 : certified 1365136814957223 1320552907868160 [47] := branch (tc (fun _=>quick 11979935185589963 0 (by decide)) (ce (by decide)))

private lemma entry1660 : certified 44036671450233 41267278370880 [31, 47] := branch (tc entry1659 (ce (by decide)))

private lemma entry1661 : certified 1518505912077 1375575945696 [29, 31, 47] := branch (tc entry1660 (ce (by decide)))

private lemma entry1662 : certified 89323877181 76420885872 [17, 29, 31, 47] := branch (tc entry1661 (ce (by decide)))

private lemma entry1663 : certified 50421 39216 [11, 17, 29, 31, 47] := branch (tc entry1569 (tc entry1607 (tc entry1632 (tc entry1648 (tc entry1658 (tc entry1662 (ce (by decide))))))))

private lemma entry1664 : certified 59334979011 56923223040 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (tc (fun _=>quick 29667 0 (by decide)) (ce (by decide))))))

private lemma entry1665 : certified 1839384349341 1766398764960 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry1666 : certified 57020914829571 54760140564480 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1667 : certified 1767648359716701 1697566136349600 [47] := branch (tc (fun _=>quick 957 0 (by decide)) (ce (by decide)))

private lemma entry1668 : certified 1914031581 1778850720 [31, 47] := branch (tc entry1664 (tc entry1665 (tc entry1666 (tc entry1667 (ce (by decide))))))

private lemma entry1669 : certified 1720714391319 1652670908928 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry1670 : certified 53342146130889 51284444142672 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1671 : certified 1653606530057559 1589869414388736 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1672 : certified 55506915849 51645965904 [31, 47] := branch (tc entry1669 (tc entry1670 (tc entry1671 (ce (by decide)))))

private lemma entry1673 : certified 49900717348251 47929353799680 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1674 : certified 1546922237795781 1487307760096320 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1675 : certified 1609700559621 1497792306240 [31, 47] := branch (tc entry1673 (tc entry1674 (ce (by decide))))

private lemma entry1676 : certified 1447120803099279 1389953157631488 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1677 : certified 46681316229009 43436036175984 [31, 47] := branch (tc entry1676 (ce (by decide)))

private lemma entry1678 : certified 66001089 59295024 [29, 31, 47] := branch (tc entry1668 (tc entry1672 (tc entry1675 (tc entry1677 (ce (by decide))))))

private lemma entry1679 : certified 1008694643187 970857192960 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry1680 : certified 31269533938797 30126912269040 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1681 : certified 969355552102707 933964619627520 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1682 : certified 32538536877 30339287280 [31, 47] := branch (tc entry1679 (tc entry1680 (tc entry1681 (ce (by decide)))))

private lemma entry1683 : certified 29252144652423 28187220502272 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1684 : certified 906816484225113 874684686211128 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1685 : certified 943617569433 880850640696 [31, 47] := branch (tc entry1683 (tc entry1684 (ce (by decide))))

private lemma entry1686 : certified 848312194920267 817461756472320 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1687 : certified 27364909513557 25545679889760 [31, 47] := branch (tc entry1686 (ce (by decide)))

private lemma entry1688 : certified 1122018513 1011309576 [29, 31, 47] := branch (tc entry1682 (tc entry1685 (tc entry1687 (ce (by decide)))))

private lemma entry1689 : certified 17147808934179 16507734681600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1690 : certified 531582076959549 512255641838400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1691 : certified 553155126909 515866708800 [31, 47] := branch (tc entry1689 (tc entry1690 (ce (by decide))))

private lemma entry1692 : certified 497286459091191 479274563589120 [47] := branch (tc (fun _=>quick 2523 0 (by decide)) (ce (by decide)))

private lemma entry1693 : certified 16041498680361 14977330112160 [31, 47] := branch (tc entry1692 (ce (by decide)))

private lemma entry1694 : certified 19074314721 17195556960 [29, 31, 47] := branch (tc entry1691 (tc entry1693 (ce (by decide))))

private lemma entry1695 : certified 291512751881043 280634651988480 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1696 : certified 9403637157453 8769832874640 [31, 47] := branch (tc entry1695 (ce (by decide)))

private lemma entry1697 : certified 8453869804550247 8147759396065536 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1698 : certified 272705477566137 254617481127048 [31, 47] := branch (tc entry1697 (ce (by decide)))

private lemma entry1699 : certified 324263350257 292327762488 [29, 31, 47] := branch (tc entry1696 (tc entry1698 (ce (by decide))))

private lemma entry1700 : certified 4955716781977731 4770792246205440 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1701 : certified 159861831676701 149087257693920 [31, 47] := branch (tc entry1700 (ce (by decide)))

private lemma entry1702 : certified 5512476954369 4969575256464 [29, 31, 47] := branch (tc entry1701 (ce (by decide)))

private lemma entry1703 : certified 3882417 3294168 [17, 29, 31, 47] := branch (tc entry1678 (tc entry1688 (tc entry1694 (tc entry1699 (tc entry1702 (ce (by decide)))))))

private lemma entry1704 : certified 652684769121 630899055360 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 10353 0 (by decide)) (ce (by decide)))))

private lemma entry1705 : certified 20233227842751 19577586311640 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry1706 : certified 627230063125281 606924891256320 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1707 : certified 21054347391 19715595480 [31, 47] := branch (tc entry1704 (tc entry1705 (tc entry1706 (ce (by decide)))))

private lemma entry1708 : certified 18927858304509 18317102573952 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry1709 : certified 586763607439779 568402589247948 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1710 : certified 610576074339 572409455436 [31, 47] := branch (tc entry1708 (tc entry1709 (ce (by decide))))

private lemma entry1711 : certified 548907890830761 531217004613120 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1712 : certified 17706706155831 16600531394160 [31, 47] := branch (tc entry1711 (ce (by decide)))

private lemma entry1713 : certified 726011979 657186516 [29, 31, 47] := branch (tc entry1707 (tc entry1710 (tc entry1712 (ce (by decide)))))

private lemma entry1714 : certified 11095641075057 10760333888640 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry1715 : certified 343964873326767 333906610981860 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1716 : certified 357923905647 336260434020 [31, 47] := branch (tc entry1714 (tc entry1715 (ce (by decide))))

private lemma entry1717 : certified 321773591176653 312408360566848 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1718 : certified 10379793263763 9762761267714 [31, 47] := branch (tc entry1717 (ce (by decide)))

private lemma entry1719 : certified 12342203643 11208681134 [29, 31, 47] := branch (tc entry1716 (tc entry1718 (ce (by decide))))

private lemma entry1720 : certified 188625898275969 182960726054400 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1721 : certified 5847402846555039 5677500030375600 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1722 : certified 6084706395999 5717522689200 [31, 47] := branch (tc entry1720 (tc entry1721 (ce (by decide))))

private lemma entry1723 : certified 5470151050003101 5311959746446080 [47] := branch (tc (fun _=>quick 17661 0 (by decide)) (ce (by decide)))

private lemma entry1724 : certified 176456485483971 165998742076440 [31, 47] := branch (tc entry1723 (ce (by decide)))

private lemma entry1725 : certified 209817461931 190584089640 [29, 31, 47] := branch (tc entry1722 (tc entry1724 (ce (by decide))))

private lemma entry1726 : certified 3206640270691473 3110367392872320 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1727 : certified 103440008731983 97198981027260 [31, 47] := branch (tc entry1726 (ce (by decide)))

private lemma entry1728 : certified 3566896852827 3239966034242 [29, 31, 47] := branch (tc entry1727 (ce (by decide)))

private lemma entry1729 : certified 42706587 36510362 [17, 29, 31, 47] := branch (tc entry1713 (tc entry1719 (tc entry1725 (tc entry1728 (ce (by decide))))))

private lemma entry1730 : certified 7179532460331 6944633210880 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1731 : certified 222565506270261 215500649325120 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1732 : certified 6899530694378091 6680737148866560 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1733 : certified 231597821301 217019787840 [31, 47] := branch (tc entry1730 (tc entry1731 (tc entry1732 (ce (by decide)))))

private lemma entry1734 : certified 208206441349599 201625850889216 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1735 : certified 6454399681837569 6256702185405984 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1736 : certified 6716336817729 6300807840288 [31, 47] := branch (tc entry1734 (tc entry1735 (ce (by decide))))

private lemma entry1737 : certified 6037986799138371 5847381163560960 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1738 : certified 194773767714141 182730661361280 [31, 47] := branch (tc entry1737 (ce (by decide)))

private lemma entry1739 : certified 7986131769 7233992928 [29, 31, 47] := branch (tc entry1733 (tc entry1736 (tc entry1738 (ce (by decide)))))

private lemma entry1740 : certified 122052051825627 118444577541120 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1741 : certified 3783613606594437 3675483296822880 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1742 : certified 3937162962117 3701393048160 [31, 47] := branch (tc entry1740 (tc entry1741 (ce (by decide))))

private lemma entry1743 : certified 3539509502943183 3438840901277184 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1744 : certified 114177725901393 107463778164912 [31, 47] := branch (tc entry1743 (ce (by decide)))

private lemma entry1745 : certified 135764240073 123379768272 [29, 31, 47] := branch (tc entry1742 (tc entry1744 (ce (by decide))))

private lemma entry1746 : certified 2074884881035659 2013943631155200 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1747 : certified 66931770355989 62935738473600 [31, 47] := branch (tc entry1746 (ce (by decide)))

private lemma entry1748 : certified 2307992081241 2097857949120 [29, 31, 47] := branch (tc entry1747 (ce (by decide)))

private lemma entry1749 : certified 469772457 401888496 [17, 29, 31, 47] := branch (tc entry1739 (tc entry1745 (tc entry1748 (ce (by decide)))))

private lemma entry1750 : certified 78974857063641 76395708921600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1751 : certified 2448220568972871 2370654342473400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1752 : certified 2547576034311 2387365903800 [31, 47] := branch (tc entry1750 (tc entry1751 (ce (by decide))))

private lemma entry1753 : certified 2290270854845589 2218022082357120 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1754 : certified 73879704995019 69313190073660 [31, 47] := branch (tc entry1753 (ce (by decide)))

private lemma entry1755 : certified 87847449459 79578863460 [29, 31, 47] := branch (tc entry1752 (tc entry1754 (ce (by decide))))

private lemma entry1756 : certified 1342572570081897 1302971257718400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1757 : certified 43308792583287 40717851803700 [31, 47] := branch (tc entry1756 (ce (by decide)))

private lemma entry1758 : certified 1493406640803 1357261726790 [29, 31, 47] := branch (tc entry1757 (ce (by decide)))

private lemma entry1759 : certified 5167497027 4421047970 [17, 29, 31, 47] := branch (tc entry1755 (tc entry1758 (ce (by decide))))

private lemma entry1760 : certified 868723427700051 840357541739520 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1761 : certified 28023336377421 26261173179360 [31, 47] := branch (tc entry1760 (ce (by decide)))

private lemma entry1762 : certified 966321944049 875372439312 [29, 31, 47] := branch (tc entry1761 (ce (by decide)))

private lemma entry1763 : certified 56842467297 48631802184 [17, 29, 31, 47] := branch (tc entry1762 (ce (by decide)))

private lemma entry1764 : certified 352947 274514 [11, 17, 29, 31, 47] := branch (tc entry1703 (tc entry1729 (tc entry1749 (tc entry1759 (tc entry1763 (ce (by decide)))))))

private lemma entry1765 : certified 415344853077 398462976000 [47] := branch (tc (fun _=>quick 4634334378937 0 (by decide)) (tc (fun _=>quick 31085457694871 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1766 : certified 12875690445387 12364804224000 [47] := branch (tc (fun _=>quick 32084374137127 0 (by decide)) (tc (fun _=>quick 5802231249429641 0 (by decide)) (ce (by decide))))

private lemma entry1767 : certified 399146403806997 383321382912000 [47] := branch (tc (fun _=>quick 3998473396442617 0 (by decide)) (ce (by decide)))

private lemma entry1768 : certified 13398221067 12451968000 [31, 47] := branch (tc entry1765 (tc entry1766 (tc entry1767 (ce (by decide)))))

private lemma entry1769 : certified 12045000739233 11568708403200 [47] := branch (tc (fun _=>quick 126722637893453 0 (by decide)) (tc (fun _=>quick 2970931431320899 0 (by decide)) (ce (by decide))))

private lemma entry1770 : certified 373395022916223 358991482636800 [47] := branch (tc (fun _=>quick 4428559015039763 0 (by decide)) (ce (by decide)))

private lemma entry1771 : certified 388548410943 361522137600 [31, 47] := branch (tc entry1769 (tc entry1770 (ce (by decide))))

private lemma entry1772 : certified 349305021437757 335505825792000 [47] := branch (tc (fun _=>quick 5061980607907057 0 (by decide)) (ce (by decide)))

private lemma entry1773 : certified 11267903917347 10484557056000 [31, 47] := branch (tc entry1772 (ce (by decide)))

private lemma entry1774 : certified 462007623 415065600 [29, 31, 47] := branch (tc entry1768 (tc entry1771 (tc entry1773 (ce (by decide)))))

private lemma entry1775 : certified 7060862502309 6796007424000 [47] := branch (tc (fun _=>quick 70964627646761 0 (by decide)) (tc (fun _=>quick 3012333969063463 0 (by decide)) (ce (by decide))))

private lemma entry1776 : certified 218886737571579 210888605376000 [47] := branch (tc (fun _=>quick 607681907387831 0 (by decide)) (ce (by decide)))

private lemma entry1777 : certified 6785488864718949 6537759141888000 [47] := branch (tc (fun _=>quick 37034057076989801 0 (by decide)) (ce (by decide)))

private lemma entry1778 : certified 227769758139 212375232000 [31, 47] := branch (tc entry1775 (tc entry1776 (tc entry1777 (ce (by decide)))))

private lemma entry1779 : certified 204765012566961 197310748876800 [47] := branch (tc (fun _=>quick 2318776354314109 0 (by decide)) (ce (by decide)))

private lemma entry1780 : certified 6347715389575791 6122799176083200 [47] := branch (tc (fun _=>quick 57886848658138339 0 (by decide)) (ce (by decide)))

private lemma entry1781 : certified 6605322986031 6165960902400 [31, 47] := branch (tc entry1779 (tc entry1780 (ce (by decide))))

private lemma entry1782 : certified 5938185364441869 5722238251008000 [47] := branch (tc (fun _=>quick 61188781673617121 0 (by decide)) (ce (by decide)))

private lemma entry1783 : certified 191554366594899 178819945344000 [31, 47] := branch (tc entry1782 (ce (by decide)))

private lemma entry1784 : certified 7854129591 7079174400 [29, 31, 47] := branch (tc entry1778 (tc entry1781 (tc entry1783 (ce (by decide)))))

private lemma entry1785 : certified 120034662539253 115554263040000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry1786 : certified 3721074538716843 3585793224960000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1787 : certified 3872085888363 3611070720000 [31, 47] := branch (tc entry1785 (tc entry1786 (ce (by decide))))

private lemma entry1788 : certified 3481005213638337 3354925436928000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1789 : certified 112290490762527 104841419904000 [31, 47] := branch (tc entry1788 (ce (by decide)))

private lemma entry1790 : certified 133520203047 120369024000 [29, 31, 47] := branch (tc entry1787 (tc entry1789 (ce (by decide))))

private lemma entry1791 : certified 2040589263167301 1964444608512000 [47] := branch (tc (fun _=>quick 30233288816541449 0 (by decide)) (ce (by decide)))

private lemma entry1792 : certified 65825460102171 61388894016000 [31, 47] := branch (tc entry1791 (ce (by decide)))

private lemma entry1793 : certified 2269843451799 2046296467200 [29, 31, 47] := branch (tc entry1792 (ce (by decide)))

private lemma entry1794 : certified 27176919 23059200 [17, 29, 31, 47] := branch (tc entry1774 (tc entry1784 (tc entry1790 (tc entry1793 (ce (by decide))))))

private lemma entry1795 : certified 4568793383847 4416297984000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1796 : certified 141632594899257 137043246816000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1797 : certified 4390610441876967 4248478660608000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1798 : certified 147380431737 138009312000 [31, 47] := branch (tc entry1795 (tc entry1796 (tc entry1797 (ce (by decide)))))

private lemma entry1799 : certified 132495008131563 128219851468800 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1800 : certified 4107345252078453 3978822265891200 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1801 : certified 4274032520373 4006870358400 [31, 47] := branch (tc entry1799 (tc entry1800 (ce (by decide))))

private lemma entry1802 : certified 3842355235815327 3718522902528000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1803 : certified 123946943090817 116203840704000 [31, 47] := branch (tc entry1802 (ce (by decide)))

private lemma entry1804 : certified 5082083853 4600310400 [29, 31, 47] := branch (tc entry1798 (tc entry1801 (tc entry1803 (ce (by decide)))))

private lemma entry1805 : certified 77669487525399 75322415616000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1806 : certified 2407754113287369 2337348709584000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1807 : certified 2505467339529 2353825488000 [31, 47] := branch (tc entry1805 (tc entry1806 (ce (by decide))))

private lemma entry1808 : certified 2252415138236571 2186860800051200 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1809 : certified 72658552846341 68339400001600 [31, 47] := branch (tc entry1808 (ce (by decide)))

private lemma entry1810 : certified 86395425501 78460849600 [29, 31, 47] := branch (tc entry1807 (tc entry1809 (ce (by decide))))

private lemma entry1811 : certified 1320381287931783 1280726415360000 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry1812 : certified 42592944771993 40022700480000 [31, 47] := branch (tc entry1811 (ce (by decide)))

private lemma entry1813 : certified 1468722233517 1334090016000 [29, 31, 47] := branch (tc entry1812 (ce (by decide)))

private lemma entry1814 : certified 298946109 255572800 [17, 29, 31, 47] := branch (tc entry1804 (tc entry1810 (tc entry1813 (ce (by decide)))))

private lemma entry1815 : certified 50256727222317 48612483072000 [47] := branch (tc (fun _=>quick 88609045759297 0 (by decide)) (tc (fun _=>quick 18529447198180751 0 (by decide)) (ce (by decide))))

private lemma entry1816 : certified 1557958543891827 1508506115328000 [47] := branch (tc (fun _=>quick 13023163096534687 0 (by decide)) (ce (by decide)))

private lemma entry1817 : certified 1621184749107 1519140096000 [31, 47] := branch (tc entry1815 (tc entry1816 (ce (by decide))))

private lemma entry1818 : certified 1457445089447193 1411382425190400 [47] := branch (tc (fun _=>quick 4659125587122293 0 (by decide)) (ce (by decide)))

private lemma entry1819 : certified 47014357724103 44105700787200 [31, 47] := branch (tc entry1818 (ce (by decide)))

private lemma entry1820 : certified 55902922383 50638003200 [29, 31, 47] := branch (tc entry1817 (tc entry1819 (ce (by decide))))

private lemma entry1821 : certified 854364362779389 829112905728000 [47] := branch (tc (fun _=>quick 6232693788385841 0 (by decide)) (ce (by decide)))

private lemma entry1822 : certified 27560140734819 25909778304000 [31, 47] := branch (tc entry1821 (ce (by decide)))

private lemma entry1823 : certified 950349680511 863659276800 [29, 31, 47] := branch (tc entry1822 (ce (by decide)))

private lemma entry1824 : certified 3288407199 2813222400 [17, 29, 31, 47] := branch (tc entry1820 (tc entry1823 (ce (by decide))))

private lemma entry1825 : certified 552823999445487 534770519040000 [47] := branch (tc (fun _=>quick 2257221897053027 0 (by decide)) (ce (by decide)))

private lemma entry1826 : certified 17833032240177 16711578720000 [31, 47] := branch (tc entry1825 (ce (by decide)))

private lemma entry1827 : certified 614932146213 557052624000 [29, 31, 47] := branch (tc entry1826 (ce (by decide)))

private lemma entry1828 : certified 36172479189 30947368000 [17, 29, 31, 47] := branch (tc entry1827 (ce (by decide)))

private lemma entry1829 : certified 6081063993900357 5882508914688000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1830 : certified 196163354641947 183828403584000 [31, 47] := branch (tc entry1829 (ce (by decide)))

private lemma entry1831 : certified 6764253608343 6127613452800 [29, 31, 47] := branch (tc entry1830 (ce (by decide)))

private lemma entry1832 : certified 397897271079 340422969600 [17, 29, 31, 47] := branch (tc entry1831 (ce (by decide)))

private lemma entry1833 : certified 2470629 1921600 [11, 17, 29, 31, 47] := branch (tc entry1794 (tc entry1814 (tc entry1824 (tc entry1828 (tc entry1832 (ce (by decide)))))))

private lemma entry1834 : certified 2907413971539 2789241246720 [47] := branch (tc (fun _=>quick 24948569486911 0 (by decide)) (tc (fun _=>quick 356525043861233 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry1835 : certified 90129833117709 86553642437280 [47] := branch (tc (fun _=>quick 733295534162401 0 (by decide)) (tc (fun _=>quick 64553312654226383 0 (by decide)) (ce (by decide))))

private lemma entry1836 : certified 2794024826648979 2683250079344640 [47] := branch (tc (fun _=>quick 10129435633613311 0 (by decide)) (ce (by decide)))

private lemma entry1837 : certified 93787547469 87163788960 [31, 47] := branch (tc entry1834 (tc entry1835 (tc entry1836 (ce (by decide)))))

private lemma entry1838 : certified 84315005174631 80980970863104 [47] := branch (tc (fun _=>quick 1162364471122187 0 (by decide)) (tc (fun _=>quick 38401670684297701 0 (by decide)) (ce (by decide))))

private lemma entry1839 : certified 2613765160413561 2512940752095696 [47] := branch (tc (fun _=>quick 39223142513003669 0 (by decide)) (ce (by decide)))

private lemma entry1840 : certified 2719838876601 2530655339472 [31, 47] := branch (tc entry1838 (tc entry1839 (ce (by decide))))

private lemma entry1841 : certified 2445135150064299 2348541129738240 [47] := branch (tc (fun _=>quick 6449206482249031 0 (by decide)) (ce (by decide)))

private lemma entry1842 : certified 78875327421429 73391910304320 [31, 47] := branch (tc entry1841 (ce (by decide)))

private lemma entry1843 : certified 3234053361 2905459632 [29, 31, 47] := branch (tc entry1837 (tc entry1840 (tc entry1842 (ce (by decide)))))

private lemma entry1844 : certified 49426037516163 47572059041280 [47] := branch (tc (fun _=>quick 321883929919823 0 (by decide)) (tc (fun _=>quick 23954150768948449 0 (by decide)) (ce (by decide))))

private lemma entry1845 : certified 1532207163001053 1476220457124720 [47] := branch (tc (fun _=>quick 10126351520323793 0 (by decide)) (ce (by decide)))

private lemma entry1846 : certified 1594388306973 1486626845040 [31, 47] := branch (tc entry1844 (tc entry1845 (ce (by decide))))

private lemma entry1847 : certified 1433355087968727 1381175447498496 [47] := branch (tc (fun _=>quick 4336547903791963 0 (by decide)) (ce (by decide)))

private lemma entry1848 : certified 46237260902217 43161732734328 [31, 47] := branch (tc entry1847 (ce (by decide)))

private lemma entry1849 : certified 54978907137 49554228168 [29, 31, 47] := branch (tc entry1846 (tc entry1848 (ce (by decide))))

private lemma entry1850 : certified 840242637774771 808879961548800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry1851 : certified 27104601218541 25277498798400 [31, 47] := branch (tc entry1850 (ce (by decide)))

private lemma entry1852 : certified 934641421329 842583293280 [29, 31, 47] := branch (tc entry1851 (ce (by decide)))

private lemma entry1853 : certified 190238433 161414424 [17, 29, 31, 47] := branch (tc entry1843 (tc entry1849 (tc entry1852 (ce (by decide)))))

private lemma entry1854 : certified 31981553686929 30914090484480 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry1855 : certified 991428164294799 959302870346520 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1856 : certified 1031663022159 966065327640 [31, 47] := branch (tc entry1854 (tc entry1855 (ce (by decide))))

private lemma entry1857 : certified 927465056920941 897539093732736 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1858 : certified 29918227642611 28048096679148 [31, 47] := branch (tc entry1857 (ce (by decide)))

private lemma entry1859 : certified 35574586971 32202177588 [29, 31, 47] := branch (tc entry1856 (tc entry1858 (ce (by decide))))

private lemma entry1860 : certified 543686412677793 527256987707520 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1861 : certified 17538271376703 16476780865860 [31, 47] := branch (tc entry1860 (ce (by decide)))

private lemma entry1862 : certified 604767978507 549226028862 [29, 31, 47] := branch (tc entry1861 (ce (by decide)))

private lemma entry1863 : certified 2092622763 1789009866 [17, 29, 31, 47] := branch (tc entry1859 (tc entry1862 (ce (by decide))))

private lemma entry1864 : certified 351797090556219 340287432099840 [47] := branch (tc (fun _=>quick 387841565077111 0 (by decide)) (ce (by decide)))

private lemma entry1865 : certified 11348293243749 10633982253120 [31, 47] := branch (tc entry1864 (ce (by decide)))

private lemma entry1866 : certified 391320456681 354466075104 [29, 31, 47] := branch (tc entry1865 (ce (by decide)))

private lemma entry1867 : certified 5980550539455723 5803791203036160 [47] := branch (tc (fun _=>quick 51817675116514823 0 (by decide)) (ce (by decide)))

private lemma entry1868 : certified 192920985143733 181368475094880 [31, 47] := branch (tc entry1867 (ce (by decide)))

private lemma entry1869 : certified 6652447763577 6045615836496 [29, 31, 47] := branch (tc entry1868 (ce (by decide)))

private lemma entry1870 : certified 23018850393 19692559728 [17, 29, 31, 47] := branch (tc entry1866 (tc entry1869 (ce (by decide))))

private lemma entry1871 : certified 3869767996118409 3743394189868800 [47] := branch (tc (fun _=>quick 16132054081381061 0 (by decide)) (ce (by decide)))

private lemma entry1872 : certified 124831225681239 116981068433400 [31, 47] := branch (tc entry1871 (ce (by decide)))

private lemma entry1873 : certified 4304525023491 3899368947780 [29, 31, 47] := branch (tc entry1872 (ce (by decide)))

private lemma entry1874 : certified 253207354323 216631608210 [17, 29, 31, 47] := branch (tc entry1873 (ce (by decide)))

private lemma entry1875 : certified 17294403 13451202 [11, 17, 29, 31, 47] := branch (tc entry1853 (tc entry1863 (tc entry1870 (tc entry1874 (ce (by decide))))))

private lemma entry1876 : certified 20351897800773 19524689141760 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))

private lemma entry1877 : certified 630908831823963 605875509930240 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1878 : certified 656512832283 610146535680 [31, 47] := branch (tc entry1876 (tc entry1877 (ce (by decide))))

private lemma entry1879 : certified 590205036222417 566866808082432 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1880 : certified 19038872136207 17714587752576 [31, 47] := branch (tc entry1879 (ce (by decide)))

private lemma entry1881 : certified 22638373527 20338217856 [29, 31, 47] := branch (tc entry1878 (tc entry1880 (ce (by decide))))

private lemma entry1882 : certified 345982262613141 333004420362240 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1883 : certified 11160718148811 10406388136320 [31, 47] := branch (tc entry1882 (ce (by decide)))

private lemma entry1884 : certified 384852349959 346879604544 [29, 31, 47] := branch (tc entry1883 (ce (by decide)))

private lemma entry1885 : certified 5881698464423397 5662159851110400 [47] := branch (tc (fun _=>quick 957 0 (by decide)) (ce (by decide)))

private lemma entry1886 : certified 189732208529787 176942495347200 [31, 47] := branch (tc entry1885 (ce (by decide)))

private lemma entry1887 : certified 6542489949303 5898083178240 [29, 31, 47] := branch (tc entry1886 (ce (by decide)))

private lemma entry1888 : certified 1331669031 1129900992 [17, 29, 31, 47] := branch (tc entry1881 (tc entry1884 (tc entry1887 (ce (by decide)))))

private lemma entry1889 : certified 223870875808503 216398637987840 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry1890 : certified 6939997150063593 6715120235060160 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry1891 : certified 7221641155113 6762457437120 [31, 47] := branch (tc entry1889 (tc entry1890 (ce (by decide))))

private lemma entry1892 : certified 6492255398446587 6282773789580288 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry1893 : certified 209427593498277 196336680924384 [31, 47] := branch (tc entry1892 (ce (by decide)))

private lemma entry1894 : certified 249022108797 225415247904 [29, 31, 47] := branch (tc entry1891 (tc entry1893 (ce (by decide))))

private lemma entry1895 : certified 3805804888744551 3690798992348160 [47] := branch (tc (fun _=>quick 231 0 (by decide)) (ce (by decide)))

private lemma entry1896 : certified 122767899636921 115337468510880 [31, 47] := branch (tc entry1895 (ce (by decide)))

private lemma entry1897 : certified 4233375849549 3844582283696 [29, 31, 47] := branch (tc entry1896 (ce (by decide)))

private lemma entry1898 : certified 14648359341 12523069328 [17, 29, 31, 47] := branch (tc entry1894 (tc entry1897 (ce (by decide))))

private lemma entry1899 : certified 2462579633893533 2382012075294720 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (ce (by decide)))

private lemma entry1900 : certified 79438052706243 74437877352960 [31, 47] := branch (tc entry1899 (ce (by decide)))

private lemma entry1901 : certified 2739243196767 2481262578432 [29, 31, 47] := branch (tc entry1900 (ce (by decide)))

private lemma entry1902 : certified 161131952751 137847921024 [17, 29, 31, 47] := branch (tc entry1901 (ce (by decide)))

private lemma entry1903 : certified 121060821 94158416 [11, 17, 29, 31, 47] := branch (tc entry1888 (tc entry1898 (tc entry1902 (ce (by decide)))))

private lemma entry1904 : certified 142463284605411 136672824407040 [47] := branch (tc (fun _=>quick 1180653694759279 0 (by decide)) (tc (fun _=>quick 28134164511092417 0 (by decide)) (ce (by decide))))

private lemma entry1905 : certified 4416361822767741 4241128582380960 [47] := branch (tc (fun _=>quick 2632664866396849 0 (by decide)) (ce (by decide)))

private lemma entry1906 : certified 4595589825981 4271025762720 [31, 47] := branch (tc entry1904 (tc entry1905 (ce (by decide))))

private lemma entry1907 : certified 4131435253556919 3968067668617728 [47] := branch (tc (fun _=>quick 26872572436281851 0 (by decide)) (ce (by decide)))

private lemma entry1908 : certified 133272104953449 124002114644304 [31, 47] := branch (tc entry1907 (ce (by decide)))

private lemma entry1909 : certified 158468614689 142367525424 [29, 31, 47] := branch (tc entry1906 (tc entry1908 (ce (by decide))))

private lemma entry1910 : certified 2421875838291987 2331030949608960 [47] := branch (tc (fun _=>quick 13282943149554047 0 (by decide)) (ce (by decide)))

private lemma entry1911 : certified 78125027041677 72844717175280 [31, 47] := branch (tc entry1910 (ce (by decide)))

private lemma entry1912 : certified 2693966449713 2428157239176 [29, 31, 47] := branch (tc entry1911 (ce (by decide)))

private lemma entry1913 : certified 9321683217 7909306968 [17, 29, 31, 47] := branch (tc entry1909 (tc entry1912 (ce (by decide))))

private lemma entry1914 : certified 1567096130659521 1514790470511360 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1915 : certified 50551488085791 47337202203480 [31, 47] := branch (tc entry1914 (ce (by decide)))

private lemma entry1916 : certified 1743154761579 1577906740116 [29, 31, 47] := branch (tc entry1915 (ce (by decide)))

private lemma entry1917 : certified 102538515387 87661485562 [17, 29, 31, 47] := branch (tc entry1916 (ce (by decide)))

private lemma entry1918 : certified 847425747 659108914 [11, 17, 29, 31, 47] := branch (tc entry1913 (tc entry1917 (ce (by decide))))

private lemma entry1919 : certified 997242992237877 956709771264000 [47] := branch (tc (fun _=>quick 7584221029538137 0 (by decide)) (ce (by decide)))

private lemma entry1920 : certified 32169128781867 29897180352000 [31, 47] := branch (tc entry1919 (ce (by decide)))

private lemma entry1921 : certified 1109280302823 996572678400 [29, 31, 47] := branch (tc entry1920 (ce (by decide)))

private lemma entry1922 : certified 65251782519 55365148800 [17, 29, 31, 47] := branch (tc entry1921 (ce (by decide)))

private lemma entry1923 : certified 5931980229 4613762400 [11, 17, 29, 31, 47] := branch (tc entry1922 (ce (by decide)))

private lemma entry1924 : certified 6980700945665139 6696968399262720 [47] := branch (tc (fun _=>quick 67217100243288991 0 (by decide)) (ce (by decide)))

private lemma entry1925 : certified 225183901473069 209280262476960 [31, 47] := branch (tc entry1924 (ce (by decide)))

private lemma entry1926 : certified 7764962119761 6976008749232 [29, 31, 47] := branch (tc entry1925 (ce (by decide)))

private lemma entry1927 : certified 456762477633 387556041624 [17, 29, 31, 47] := branch (tc entry1926 (ce (by decide)))

private lemma entry1928 : certified 41523861603 32296336802 [11, 17, 29, 31, 47] := branch (tc entry1927 (ce (by decide)))

private lemma row : certified 3 2 [7, 11, 17, 29, 31, 47] := branch (tc entry578 (tc entry1013 (tc entry1307 (tc entry1513 (tc entry1663 (tc entry1764 (tc entry1833 (tc entry1875 (tc entry1903 (tc entry1918 (tc entry1923 (tc entry1928 (ce (by decide))))))))))))))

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

private def start : Finset ℕ := {1,3,7,11,17,21,29,31}
private lemma initial : band start 27 := by
  intro i lo hi
  change i+27 ≤ 120 at hi
  have u : i ≤ 93 := by omega
  interval_cases i
  · exact ⟨{3,7,17},by decide,by decide⟩
  · exact ⟨{7,21},by decide,by decide⟩
  · exact ⟨{29},by decide,by decide⟩
  · exact ⟨{1,29},by decide,by decide⟩
  · exact ⟨{31},by decide,by decide⟩
  · exact ⟨{1,31},by decide,by decide⟩
  · exact ⟨{1,3,29},by decide,by decide⟩
  · exact ⟨{3,31},by decide,by decide⟩
  · exact ⟨{1,3,31},by decide,by decide⟩
  · exact ⟨{7,29},by decide,by decide⟩
  · exact ⟨{1,7,29},by decide,by decide⟩
  · exact ⟨{7,31},by decide,by decide⟩
  · exact ⟨{1,7,31},by decide,by decide⟩
  · exact ⟨{11,29},by decide,by decide⟩
  · exact ⟨{1,11,29},by decide,by decide⟩
  · exact ⟨{11,31},by decide,by decide⟩
  · exact ⟨{1,11,31},by decide,by decide⟩
  · exact ⟨{1,3,11,29},by decide,by decide⟩
  · exact ⟨{3,11,31},by decide,by decide⟩
  · exact ⟨{17,29},by decide,by decide⟩
  · exact ⟨{1,17,29},by decide,by decide⟩
  · exact ⟨{17,31},by decide,by decide⟩
  · exact ⟨{1,17,31},by decide,by decide⟩
  · exact ⟨{21,29},by decide,by decide⟩
  · exact ⟨{1,21,29},by decide,by decide⟩
  · exact ⟨{21,31},by decide,by decide⟩
  · exact ⟨{1,21,31},by decide,by decide⟩
  · exact ⟨{1,3,21,29},by decide,by decide⟩
  · exact ⟨{3,21,31},by decide,by decide⟩
  · exact ⟨{1,3,21,31},by decide,by decide⟩
  · exact ⟨{7,21,29},by decide,by decide⟩
  · exact ⟨{1,7,21,29},by decide,by decide⟩
  · exact ⟨{7,21,31},by decide,by decide⟩
  · exact ⟨{29,31},by decide,by decide⟩
  · exact ⟨{1,29,31},by decide,by decide⟩
  · exact ⟨{1,11,21,29},by decide,by decide⟩
  · exact ⟨{3,29,31},by decide,by decide⟩
  · exact ⟨{1,3,29,31},by decide,by decide⟩
  · exact ⟨{1,3,11,21,29},by decide,by decide⟩
  · exact ⟨{3,11,21,31},by decide,by decide⟩
  · exact ⟨{7,29,31},by decide,by decide⟩
  · exact ⟨{1,7,29,31},by decide,by decide⟩
  · exact ⟨{17,21,31},by decide,by decide⟩
  · exact ⟨{1,17,21,31},by decide,by decide⟩
  · exact ⟨{11,29,31},by decide,by decide⟩
  · exact ⟨{1,11,29,31},by decide,by decide⟩
  · exact ⟨{1,3,17,21,31},by decide,by decide⟩
  · exact ⟨{3,11,29,31},by decide,by decide⟩
  · exact ⟨{1,3,11,29,31},by decide,by decide⟩
  · exact ⟨{7,17,21,31},by decide,by decide⟩
  · exact ⟨{17,29,31},by decide,by decide⟩
  · exact ⟨{1,17,29,31},by decide,by decide⟩
  · exact ⟨{1,7,11,29,31},by decide,by decide⟩
  · exact ⟨{3,17,29,31},by decide,by decide⟩
  · exact ⟨{21,29,31},by decide,by decide⟩
  · exact ⟨{1,21,29,31},by decide,by decide⟩
  · exact ⟨{3,11,17,21,31},by decide,by decide⟩
  · exact ⟨{3,21,29,31},by decide,by decide⟩
  · exact ⟨{1,3,21,29,31},by decide,by decide⟩
  · exact ⟨{1,7,11,17,21,29},by decide,by decide⟩
  · exact ⟨{3,7,17,29,31},by decide,by decide⟩
  · exact ⟨{7,21,29,31},by decide,by decide⟩
  · exact ⟨{1,7,21,29,31},by decide,by decide⟩
  · exact ⟨{3,7,11,17,21,31},by decide,by decide⟩
  · exact ⟨{3,7,21,29,31},by decide,by decide⟩
  · exact ⟨{11,21,29,31},by decide,by decide⟩
  · exact ⟨{1,11,21,29,31},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 7, 11, 17, 21, 29, 31, 33, 47, 51, 77, 87, 93, 119, 141, 187, 203, 217, 231, 319, 329, 341, 357, 493, 517, 527, 561, 609, 651, 799, 899, 957, 987, 1023, 1309, 1363, 1457, 1479, 1551, 1581, 2233, 2387, 2397, 2697, 3451, 3619, 3689, 3927, 4089, 4371, 5423, 5593, 5797, 6293, 6699, 7161, 8789, 9541, 9889, 10199, 10353, 10857, 11067, 14993, 15283, 16027, 16269, 16779, 17391, 18879, 23171, 24769, 26367, 28623, 29667, 30597, 37961, 40579, 42253, 44979, 45849, 48081, 61523, 69223, 69513, 74307, 104951, 106981, 112189, 113883, 121737, 126759, 162197, 168113, 173383, 184569, 207669, 254881, 272459, 295771, 314853, 320943, 336567, 464783, 486591, 504339, 520149, 718301, 764643, 817377, 887313, 1176791, 1394349, 1784167, 1907213, 2154903, 3253481, 3530373, 5028107, 5352501, 5721639, 7901311, 9760443, 15084321, 23703933, 55309177]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 165927531 29 27 152577429 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (lo : E < 27)
    (he : 2*A*3+E = sig (A*3)) (ho : Odd A) (mult : 4 ∣ sig (A*3))
    (ne : sig (A*3) ≠ 2*(A*3)+6) (tiny : sig (A*3) ≠ 2*(A*3)+2) (big : sig (A*3) ≠ 2*(A*3)+26) : E=10 ∨ E=14 ∨ E=18 ∨ E=22 := by
  obtain ⟨v,hv⟩ := ho
  omega

set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 49 ≤ p) (hq : p+2 ≤ q)
    (c d e f g h a b : ℕ) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 3*7^c*11^d*17^e*29^f*31^g*47^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 3*7^c*11^d*17^e*29^f*31^g*47^h
  let D := 2*geomSum 7 c*geomSum 11 d*geomSum 17 e*geomSum 29 f*geomSum 31 g*geomSum 47 h
  let m := p^a*q^b
  have em : n = 1*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 165927531 ≤ 1*N := Nat.mul_le_mul_left 1 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.le_self_pow hc.ne' 7)) (Nat.le_self_pow hd.ne' 11))
      (Nat.le_self_pow he.ne' 17)) (Nat.le_self_pow hf.ne' 29)) (Nat.le_self_pow hg.ne' 31)) (Nat.le_self_pow hh.ne' 47))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 49^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 49^8 ≤ m := by
      rw [show 49^8=49^7*49 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 165927531*49^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 49 ≤ x) : (1*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 49) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=1) (by decide) (by decide)).mul_left
      (((((((sm (i:=3) (by decide) (by decide)).mul_left ((sm (i:=7) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=11) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=17) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=29) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=47) (by decide) (by decide)).pow_left _))
  have sv : sig (1*N) = 2*D := by
    have base : sig 3 = 4 := by decide
    rw [show 1*N = 3*7^c*11^d*17^e*29^f*31^g*47^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (3*7^c*11^d*17^e*29^f*31^g) (47^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d*17^e*29^f) (31^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d*17^e) (29^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d) (17^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c) (11^d) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3) (7^c) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 7),
      sigSum (by norm_num : Nat.Prime 11),
      sigSum (by norm_num : Nat.Prime 17),
      sigSum (by norm_num : Nat.Prime 29),
      sigSum (by norm_num : Nat.Prime 31),
      sigSum (by norm_num : Nat.Prime 47)]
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
  have lim : 1*N*49^2 < 10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
  obtain ⟨ctrl,gap,bar⟩ := cert lim dt
  have ab : N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(1*N*m) < sig (1*N*m) := by
      have up : 1*N*m < wt (1*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 165927531 vl (by decide)
  have ratio : N*48^2 < D*49^2 := by
    have t := Nat.mul_le_mul (geomRate (show 48+1≤p by omega) a) (geomRate (show 48+1≤q by omega) b)
    have r : 48^2*(geomSum p a * geomSum q b) ≤ 49^2*(p^a*q^b) := by convert t using 1 <;> ring
    have act := Nat.mul_lt_mul_of_pos_left ab (by decide : 0<48^2)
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
  let M := 7^(c-1)*11^(d-1)*17^(e-1)*29^(f-1)*31^(g-1)*47^(h-1)*m
  have en : 1*N*m = 165927531*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 17) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 29) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 3 < x) : x.Coprime 3 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)
  have co : (55309177*M).Coprime 3 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 165927531*M = 55309177*M*3 := by ring
  rw [rel] at ne mult tiny upperGap
  refine concludeBand rel co bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (55309177*M) := (show Odd 55309177 by decide).mul
    (((((((show Odd 7 by decide).pow.mul (show Odd 11 by decide).pow).mul (show Odd 17 by decide).pow).mul (show Odd 29 by decide).pow).mul (show Odd 31 by decide).pow).mul (show Odd 47 by decide).pow).mul ((P.odd_of_ne_two (by omega)).pow.mul (Q.odd_of_ne_two (by omega)).pow))
  rcases smallB pos lo hE oddN mult ne tiny upperGap with rfl|rfl|rfl|rfl
  · exact ⟨{3,7},by decide,by decide⟩
  · exact ⟨{3,11},by decide,by decide⟩
  · exact ⟨{1,17},by decide,by decide⟩
  · exact ⟨{1,21},by decide,by decide⟩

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
  closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (29, 1, false), (31, 1, false), (47, 1, false)] 49 2 (10 ^ 21) := by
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
  subst e0
  intro n top hw hd
  have en : n = 3*7^e1*11^e2*17^e3*29^e4*31^e5*47^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e1 e2 e3 e4 e5 e6 a b he1 he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := caseK
