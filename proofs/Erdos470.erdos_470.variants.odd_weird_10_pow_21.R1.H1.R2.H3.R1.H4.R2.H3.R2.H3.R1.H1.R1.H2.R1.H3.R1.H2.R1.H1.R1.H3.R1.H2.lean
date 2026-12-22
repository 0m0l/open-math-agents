import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private lemma entry0 : safe 101697519 99532800 1 49 23 :=
  scan_sound 101697519 99532800 1 49 [(7,0),(3,0),(123080729,103),(5,0),(3,0),(957436343,84),(1188202417,78),(3,0),(5,0),(51,0),(3,0),(1429261547,58),(2445424069,55),(3,0),(7,0),(706648003,47),(3,0),(21,0),(5,0),(3,0),(992575733,37),(7,0),(3,0)] (by decide)
private lemma entry1 : barrier 101697519 99532800 1 := block (n:=23) entry0 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry2 : safe 101697519 99532800 2 49 23 :=
  scan_sound 101697519 99532800 2 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(104653879477,0),(125323659397,1),(3,0),(5,0),(21,0),(3,0),(110244996157,0),(133621514653,0),(3,0),(7,0),(21,0),(3,0),(57,0),(5,0),(3,0),(37712089597,0),(7,0),(3,0)] (by decide)
private lemma entry3 : barrier 101697519 99532800 2 := block (n:=23) entry2 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry4 : safe 101697519 99532800 3 49 23 :=
  scan_sound 101697519 99532800 3 49 [(7,0),(3,0),(4633626203681,0),(5,0),(3,0),(3520588925903,0),(4142037542377,0),(3,0),(5,0),(51,0),(3,0),(6680841477467,0),(12069428436661,0),(3,0),(7,0),(15824404370083,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0)] (by decide)
private lemma entry5 : barrier 101697519 99532800 3 := block (n:=23) entry4 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry6 : safe 101697519 99532800 4 49 23 :=
  scan_sound 101697519 99532800 4 49 [(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(132624085699357,0),(3,0),(5,0),(427084575296797,0),(3,0),(33,0),(40165777638157,0),(3,0),(7,0),(10005185511277,0),(3,0),(284409268213597,0),(5,0),(3,0),(165133186628557,0),(7,0),(3,0)] (by decide)
private lemma entry7 : barrier 101697519 99532800 4 := block (n:=23) entry6 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry8 : safe 101697519 99532800 5 49 23 :=
  scan_sound 101697519 99532800 5 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(357,0),(3,0),(21494706298896587,0),(21,0),(3,0),(7,0),(21,0),(3,0),(399,0),(5,0),(3,0),(21,0),(7,0),(3,0)] (by decide)
private lemma entry9 : barrier 101697519 99532800 5 := block (n:=23) entry8 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry10 : safe 101697519 99532800 6 49 12 :=
  scan_sound 101697519 99532800 6 49 [(7,0),(3,0),(87,0),(5,0),(3,0),(310115635825415557,0),(1300382420144886517,0),(3,0),(5,0),(103432406961053173,0),(3,0),(21,0)] (by decide)
private lemma entry11 : barrier 101697519 99532800 6 := block (n:=12) entry10 (by decide)
private lemma entry12 : certified 101697519 99532800 [] := by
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
private lemma entry13 : safe 4779783393 4680115200 1 49 24 :=
  scan_sound 4779783393 4680115200 1 49 [(7,0),(3,0),(20946596407,0),(5,0),(3,0),(46262533369,0),(183,0),(3,0),(5,0),(51,0),(3,0),(110161335301,1),(15293284427,0),(3,0),(7,0),(122228607149,1),(3,0),(21,0),(5,0),(3,0),(102710643739,0),(7,0),(3,0),(5,0)] (by decide)
private lemma entry14 : barrier 4779783393 4680115200 1 := block (n:=24) entry13 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry15 : safe 4779783393 4680115200 2 49 24 :=
  scan_sound 4779783393 4680115200 2 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(3942868940891,0),(183,0),(3,0),(5,0),(21,0),(3,0),(3368092462931,0),(8069796621299,0),(3,0),(7,0),(21,0),(3,0),(57,0),(5,0),(3,0),(10471535823251,0),(7,0),(3,0),(5,0)] (by decide)
private lemma entry16 : barrier 4779783393 4680115200 2 := block (n:=24) entry15 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry17 : safe 4779783393 4680115200 3 49 24 :=
  scan_sound 4779783393 4680115200 3 49 [(7,0),(3,0),(63206724315823,0),(5,0),(3,0),(10856159626849,0),(183,0),(3,0),(5,0),(51,0),(3,0),(42692142259861,0),(348431303107163,0),(3,0),(7,0),(250759567139789,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0)] (by decide)
private lemma entry18 : barrier 4779783393 4680115200 3 := block (n:=24) entry17 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry19 : safe 4779783393 4680115200 4 49 24 :=
  scan_sound 4779783393 4680115200 4 49 [(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(183,0),(3,0),(5,0),(27538377026984051,0),(3,0),(33,0),(12365182860576131,0),(3,0),(7,0),(9811274751910691,0),(3,0),(70931683626636851,0),(5,0),(3,0),(7467221334696131,0),(7,0),(3,0),(5,0)] (by decide)
private lemma entry20 : barrier 4779783393 4680115200 4 := block (n:=24) entry19 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry21 : safe 4779783393 4680115200 5 49 15 :=
  scan_sound 4779783393 4680115200 5 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(21,0),(1281,0),(3,0),(5,0),(357,0),(3,0),(912476284245763621,0),(21,0),(3,0),(7,0)] (by decide)
private lemma entry22 : barrier 4779783393 4680115200 5 := block (n:=15) entry21 (by decide)
private lemma entry23 : barrier 4779783393 4680115200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry24 : certified 4779783393 4680115200 [] := by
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

private lemma entry25 : certified 2163777 2073600 [47] := branch (tc entry12 (tc entry24 (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 7394675816451491 0 (by decide)) (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry26 : safe 2949228051 2889768960 1 49 25 :=
  scan_sound 2949228051 2889768960 1 49 [(7,0),(3,0),(25749604141,0),(5,0),(3,0),(48012400867,0),(26699364773,0),(3,0),(5,0),(3417,0),(3,0),(13360595623,0),(56750140361,0),(3,0),(7,0),(48294343007,0),(3,0),(21,0),(5,0),(3,0),(31503752377,0),(7,0),(3,0),(5,0),(21,0)] (by decide)
private lemma entry27 : barrier 2949228051 2889768960 1 := block (n:=25) entry26 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry28 : safe 2949228051 2889768960 2 49 25 :=
  scan_sound 2949228051 2889768960 2 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(471780804473,0),(2325406838153,0),(3,0),(5,0),(1407,0),(3,0),(640428022433,0),(3349531398017,0),(3,0),(7,0),(21,0),(3,0),(57,0),(5,0),(3,0),(1868216210273,0),(7,0),(3,0),(5,0),(6694157708177,0)] (by decide)
private lemma entry29 : barrier 2949228051 2889768960 2 := block (n:=25) entry28 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry30 : safe 2949228051 2889768960 3 49 25 :=
  scan_sound 2949228051 2889768960 3 49 [(7,0),(3,0),(21049518347989,0),(5,0),(3,0),(149291289350107,0),(85689815395133,0),(3,0),(5,0),(3417,0),(3,0),(216321101842903,0),(346922032530809,0),(3,0),(7,0),(177171160801727,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(21,0)] (by decide)
private lemma entry31 : barrier 2949228051 2889768960 3 := block (n:=25) entry30 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry32 : safe 2949228051 2889768960 4 49 25 :=
  scan_sound 2949228051 2889768960 4 49 [(7,0),(3,0),(33,0),(5,0),(3,0),(33,0),(13437800741439233,0),(3,0),(5,0),(201,0),(3,0),(33,0),(2218273458527153,0),(3,0),(7,0),(23326241192090513,0),(3,0),(33725970265878593,0),(5,0),(3,0),(50919880940747633,0),(7,0),(3,0),(5,0),(33,0)] (by decide)
private lemma entry33 : barrier 2949228051 2889768960 4 := block (n:=25) entry32 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry34 : safe 2949228051 2889768960 5 49 18 :=
  scan_sound 2949228051 2889768960 5 49 [(7,0),(3,0),(21,0),(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(23919,0),(3,0),(24468953634717703,0),(21,0),(3,0),(7,0),(21,0),(3,0),(399,0)] (by decide)
private lemma entry35 : barrier 2949228051 2889768960 5 := block (n:=18) entry34 (by decide)
private lemma entry36 : barrier 2949228051 2889768960 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry37 : certified 2949228051 2889768960 [] := by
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

private lemma entry38 : certified 62749533 60203520 [47] := branch (tc entry37 (tc (fun _=>quick 22455390079 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry39 : certified 1819736457 1745971200 [47] := branch (tc (fun _=>quick 3410255557 0 (by decide)) (tc (fun _=>quick 562807744331 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry40 : certified 52772357253 50633233920 [47] := branch (tc (fun _=>quick 371402320073 0 (by decide)) (tc (fun _=>quick 25584149123719 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry41 : certified 1530398360337 1468363852800 [47] := branch (tc (fun _=>quick 11916087755677 0 (by decide)) (tc (fun _=>quick 172374936328691 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry42 : certified 44381552449773 42582551800320 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry43 : certified 1287065021043417 1234894002278400 [47] := branch (tc (fun _=>quick 4301267041986997 0 (by decide)) (ce (by decide)))

private lemma entry44 : certified 74613 69120 [29, 47] := branch (tc entry25 (tc entry38 (tc entry39 (tc entry40 (tc entry41 (tc entry42 (tc entry43 (ce (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry45 : safe 1932252861 1896099840 1 49 29 :=
  scan_sound 1932252861 1896099840 1 49 [(7,0),(3,0),(24753999011,1),(5,0),(3,0),(7646315597,0),(13384391083,0),(3,0),(5,0),(51,0),(3,0),(33700547273,0),(14006721991,0),(3,0),(7,0),(910286737,0),(3,0),(21,0),(5,0),(3,0),(27012533207,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(36533854441,0),(3,0)] (by decide)
private lemma entry46 : barrier 1932252861 1896099840 1 := block (n:=29) entry45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry47 : safe 1932252861 1896099840 2 49 29 :=
  scan_sound 1932252861 1896099840 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(372793560343,0),(1880010725383,0),(3,0),(5,0),(21,0),(3,0),(368736412783,0),(74962275727,0),(3,0),(7,0),(21,0),(3,0),(57,0),(5,0),(3,0),(3182321219503,0),(7,0),(3,0),(5,0),(3376670261887,0),(3,0),(1415634025303,0),(1428694684207,0),(3,0)] (by decide)
private lemma entry48 : barrier 1932252861 1896099840 2 := block (n:=29) entry47 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry49 : safe 1932252861 1896099840 3 49 29 :=
  scan_sound 1932252861 1896099840 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(26889671988437,0),(68620066068883,0),(3,0),(5,0),(51,0),(3,0),(171158319081113,0),(167170643300119,0),(3,0),(7,0),(238664638027057,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(688491054707449,0),(3,0)] (by decide)
private lemma entry50 : barrier 1932252861 1896099840 3 := block (n:=29) entry49 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry51 : safe 1932252861 1896099840 4 49 29 :=
  scan_sound 1932252861 1896099840 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(33,0),(6930055360511503,0),(3,0),(5,0),(3149836096672783,0),(3,0),(33,0),(2870442029155423,0),(3,0),(7,0),(17377070189830783,0),(3,0),(10139507623131343,0),(5,0),(3,0),(10778921567309983,0),(7,0),(3,0),(5,0),(33,0),(3,0),(12920112122101423,0),(33,0),(3,0)] (by decide)
private lemma entry52 : barrier 1932252861 1896099840 4 := block (n:=29) entry51 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry53 : safe 1932252861 1896099840 5 49 21 :=
  scan_sound 1932252861 1896099840 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(357,0),(3,0),(307742770301666153,0),(21,0),(3,0),(7,0),(21,0),(3,0),(399,0),(5,0),(3,0),(21,0)] (by decide)
private lemma entry54 : barrier 1932252861 1896099840 5 := block (n:=21) entry53 (by decide)
private lemma entry55 : barrier 1932252861 1896099840 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry56 : certified 1932252861 1896099840 [] := by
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

private lemma entry57 : certified 41111763 39502080 [47] := branch (tc entry56 (tc (fun _=>quick 4879608689 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry58 : safe 56035332969 55050098688 1 49 33 :=
  scan_sound 56035332969 55050098688 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(598123560433,0),(235577910887,0),(3,0),(5,0),(3417,0),(3,0),(1129720712605,0),(950460975155,0),(3,0),(7,0),(205129820933,0),(3,0),(21,0),(5,0),(3,0),(25384616323,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(1622484722237,0),(3,0),(453283306081,0),(33,0),(3,0),(57,0)] (by decide)
private lemma entry59 : barrier 56035332969 55050098688 1 := block (n:=33) entry58 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry60 : safe 56035332969 55050098688 2 49 33 :=
  scan_sound 56035332969 55050098688 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(24888428049347,0),(34558177156979,0),(3,0),(5,0),(1407,0),(3,0),(31087944726779,0),(21610505991323,0),(3,0),(7,0),(21,0),(3,0),(57,0),(5,0),(3,0),(24832209511739,0),(7,0),(3,0),(5,0),(9702795141707,0),(3,0),(120442985594627,0),(85830482817467,0),(3,0),(21,0),(21,0),(3,0),(216973272401387,0)] (by decide)
private lemma entry61 : barrier 56035332969 55050098688 2 := block (n:=33) entry60 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry62 : safe 56035332969 55050098688 3 49 33 :=
  scan_sound 56035332969 55050098688 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(2019233363655193,0),(1113009596354927,0),(3,0),(5,0),(3417,0),(3,0),(938971225386925,0),(3623571615370691,0),(3,0),(7,0),(1548562160993573,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(17459011132931981,0),(3,0),(8684324138456809,0),(33,0),(3,0),(57,0)] (by decide)
private lemma entry63 : barrier 56035332969 55050098688 3 := block (n:=33) entry62 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry64 : safe 56035332969 55050098688 4 49 32 :=
  scan_sound 56035332969 55050098688 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(33,0),(3347763265468187,0),(3,0),(5,0),(201,0),(3,0),(33,0),(159299404788420011,0),(3,0),(7,0),(369526954137926219,0),(3,0),(68260640381653211,0),(5,0),(3,0),(379394654581112555,0),(7,0),(3,0),(5,0),(33,0),(3,0),(1333191608629321787,0),(33,0),(3,0),(710401968491248379,0),(75061495853736923,0),(3,0)] (by decide)
private lemma entry65 : barrier 56035332969 55050098688 4 := block (n:=32) entry64 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry66 : safe 56035332969 55050098688 5 49 2 :=
  scan_sound 56035332969 55050098688 5 49 [(7,0),(3,0)] (by decide)
private lemma entry67 : barrier 56035332969 55050098688 5 := block (n:=2) entry66 (by decide)
private lemma entry68 : barrier 56035332969 55050098688 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry69 : certified 56035332969 55050098688 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry59
  · exact entry61
  · exact entry63
  · exact entry65
  · exact entry67
  · exact entry68

private lemma entry70 : certified 1192241127 1146877056 [47] := branch (tc entry69 (tc (fun _=>quick 136703630053 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry71 : certified 34574992683 33260751360 [47] := branch (tc (fun _=>quick 354299203783 0 (by decide)) (tc (fun _=>quick 15083622537449 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry72 : certified 1002674787807 964563106176 [47] := branch (tc (fun _=>quick 2678058762035 0 (by decide)) (tc (fun _=>quick 28713397362109 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry73 : certified 29077568846403 27972331395840 [47] := branch (tc (fun _=>quick 75745565930383 0 (by decide)) (tc (fun _=>quick 11762489069768609 0 (by decide)) (ce (by decide))))

private lemma entry74 : certified 843249496545687 811197611796096 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry75 : certified 1417647 1316736 [29, 47] := branch (tc entry57 (tc entry70 (tc entry71 (tc entry72 (tc entry73 (tc entry74 (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry76 : safe 36712804359 36030873600 1 49 30 :=
  scan_sound 36712804359 36030873600 1 49 [(7,0),(3,0),(153724752689,0),(5,0),(3,0),(276108293663,0),(402909676297,0),(3,0),(5,0),(51,0),(3,0),(586705976627,0),(355104696829,0),(3,0),(7,0),(680537947723,0),(3,0),(21,0),(5,0),(3,0),(640508724653,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(1002377646739,0),(3,0),(1076253331631,0)] (by decide)
private lemma entry77 : barrier 36712804359 36030873600 1 := block (n:=30) entry76 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry78 : safe 36712804359 36030873600 2 49 30 :=
  scan_sound 36712804359 36030873600 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(29200883451757,0),(28124862566077,0),(3,0),(5,0),(21,0),(3,0),(47095033011637,0),(34027222500373,0),(3,0),(7,0),(21,0),(3,0),(57,0),(5,0),(3,0),(79152721634677,0),(7,0),(3,0),(5,0),(112281109805413,0),(3,0),(119672312707117,0),(88849855828213,0),(3,0),(21,0)] (by decide)
private lemma entry79 : barrier 36712804359 36030873600 2 := block (n:=30) entry78 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry80 : safe 36712804359 36030873600 3 49 30 :=
  scan_sound 36712804359 36030873600 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(2082021907989623,0),(271880649699457,0),(3,0),(5,0),(51,0),(3,0),(243205897178147,0),(100950803496301,0),(3,0),(7,0),(3564778315753003,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(4452208046037571,0),(3,0),(12955207782270119,0)] (by decide)
private lemma entry81 : barrier 36712804359 36030873600 3 := block (n:=30) entry80 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry82 : safe 36712804359 36030873600 4 49 30 :=
  scan_sound 36712804359 36030873600 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(33,0),(129993268926534037,0),(3,0),(5,0),(144568989593846677,0),(3,0),(33,0),(31174771209362437,0),(3,0),(7,0),(324696937690777957,0),(3,0),(538191121402065877,0),(5,0),(3,0),(673618064475338437,0),(7,0),(3,0),(5,0),(33,0),(3,0),(690316665436787317,0),(33,0),(3,0),(478849597897403317,0)] (by decide)
private lemma entry83 : barrier 36712804359 36030873600 4 := block (n:=30) entry82 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry84 : safe 36712804359 36030873600 5 49 3 :=
  scan_sound 36712804359 36030873600 5 49 [(7,0),(3,0),(0,0)] (by decide)
private lemma entry85 : barrier 36712804359 36030873600 5 := block (n:=3) entry84 (by decide)
private lemma entry86 : barrier 36712804359 36030873600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry87 : certified 36712804359 36030873600 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry77
  · exact entry79
  · exact entry81
  · exact entry83
  · exact entry85
  · exact entry86

private lemma entry88 : certified 781123497 750643200 [47] := branch (tc entry87 (tc (fun _=>quick 77421247211 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry89 : certified 22652581413 21793674240 [47] := branch (tc (fun _=>quick 180859477673 0 (by decide)) (tc (fun _=>quick 7411069709479 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry90 : certified 656924860977 632041574400 [47] := branch (tc (fun _=>quick 3225132624637 0 (by decide)) (tc (fun _=>quick 207073441869971 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry91 : certified 19050820968333 18329230679040 [47] := branch (tc (fun _=>quick 118904132018273 0 (by decide)) (tc (fun _=>quick 4547919094463599 0 (by decide)) (ce (by decide))))

private lemma entry92 : certified 552473808081657 531547714713600 [47] := branch (tc (fun _=>quick 851928092571157 0 (by decide)) (ce (by decide)))

private lemma entry93 : certified 26935293 25021440 [29, 47] := branch (tc entry88 (tc entry89 (tc entry90 (tc entry91 (tc entry92 (ce (by decide)))))))

private lemma entry94 : certified 14841346443 14262324480 [47] := branch (tc (fun _=>quick 4052396263 0 (by decide)) (tc (fun _=>quick 8610888762569 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry95 : certified 430399046847 414082820736 [47] := branch (tc (fun _=>quick 664796845523 0 (by decide)) (tc (fun _=>quick 265476473796637 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry96 : certified 12481572358563 12008877212160 [47] := branch (tc (fun _=>quick 88622188620463 0 (by decide)) (tc (fun _=>quick 5070653794115969 0 (by decide)) (ce (by decide))))

private lemma entry97 : certified 361965598398327 348257914563456 [47] := branch (tc (fun _=>quick 3736356222919739 0 (by decide)) (ce (by decide)))

private lemma entry98 : certified 511770567 475410816 [29, 47] := branch (tc entry94 (tc entry95 (tc entry96 (tc entry97 (ce (by decide))))))

private lemma entry99 : certified 281985582417 270984268800 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry100 : certified 8177581890093 7867576604160 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry101 : certified 237149874812697 228168754329600 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry102 : certified 6877346369568213 6616902908367360 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry103 : certified 9723640773 9032808960 [29, 47] := branch (tc entry99 (tc entry100 (tc entry101 (tc entry102 (ce (by decide))))))

private lemma entry104 : certified 5357726065923 5148701210880 [47] := branch (tc (fun _=>quick 64416600899023 0 (by decide)) (tc (fun _=>quick 1250898273317729 0 (by decide)) (ce (by decide))))

private lemma entry105 : certified 155374055911767 149483958489216 [47] := branch (tc (fun _=>quick 1180906920454619 0 (by decide)) (tc (fun _=>quick 48435664661378965 0 (by decide)) (ce (by decide))))

private lemma entry106 : certified 4505847621441243 4335206419560960 [47] := branch (tc (fun _=>quick 3864063594827863 0 (by decide)) (ce (by decide)))

private lemma entry107 : certified 184749174687 171623373696 [29, 47] := branch (tc entry104 (tc entry105 (tc entry106 (ce (by decide)))))

private lemma entry108 : certified 101796795252537 97825323110400 [47] := branch (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide))))

private lemma entry109 : certified 2952107062323573 2840195214305280 [47] := branch (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))

private lemma entry110 : certified 3510234319053 3260844103680 [29, 47] := branch (tc entry108 (tc entry109 (ce (by decide))))

private lemma entry111 : certified 1934139109798203 1858681139201280 [47] := branch (tc (fun _=>quick 19765581280822903 0 (by decide)) (ce (by decide)))

private lemma entry112 : certified 66694452062007 61956037973376 [29, 47] := branch (tc entry111 (ce (by decide)))

private lemma entry113 : certified 3927 3456 [19, 29, 47] := branch (tc entry44 (tc entry75 (tc entry93 (tc entry98 (tc entry103 (tc entry107 (tc entry110 (tc entry112 (ce (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry114 : safe 1728857823 1697587200 1 49 31 :=
  scan_sound 1728857823 1697587200 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(22226763079,0),(29661277601,1),(3,0),(5,0),(51,0),(3,0),(107493691,0),(12026416757,0),(3,0),(7,0),(16886247059,0),(3,0),(21,0),(5,0),(3,0),(14734595749,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(52243314587,0),(3,0),(642478423,0),(33,0)] (by decide)
private lemma entry115 : barrier 1728857823 1697587200 1 := block (n:=31) entry114 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry116 : safe 1728857823 1697587200 2 49 31 :=
  scan_sound 1728857823 1697587200 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(1901607252581,0),(1317442860341,0),(3,0),(5,0),(21,0),(3,0),(1914624839021,0),(2943951484109,0),(3,0),(7,0),(21,0),(3,0),(57,0),(5,0),(3,0),(4102788759341,0),(7,0),(3,0),(5,0),(2579867145629,0),(3,0),(4223309473061,0),(4758607904429,0),(3,0),(21,0),(21,0)] (by decide)
private lemma entry117 : barrier 1728857823 1697587200 2 := block (n:=31) entry116 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry118 : safe 1728857823 1697587200 3 49 31 :=
  scan_sound 1728857823 1697587200 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(24512521825759,0),(14755392725081,0),(3,0),(5,0),(51,0),(3,0),(28693077537451,0),(41849327327333,0),(3,0),(7,0),(107483038653299,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(150323013815243,0),(3,0),(495303449552527,0),(33,0)] (by decide)
private lemma entry119 : barrier 1728857823 1697587200 3 := block (n:=31) entry118 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry120 : safe 1728857823 1697587200 4 49 31 :=
  scan_sound 1728857823 1697587200 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(33,0),(1701922484627021,0),(3,0),(5,0),(11172587232036941,0),(3,0),(33,0),(4304205747900221,0),(3,0),(7,0),(17045420332090781,0),(3,0),(6037582400499341,0),(5,0),(3,0),(6827832386100221,0),(7,0),(3,0),(5,0),(33,0),(3,0),(29577803773961261,0),(33,0),(3,0),(57288989894110061,0),(25867306915285901,0)] (by decide)
private lemma entry121 : barrier 1728857823 1697587200 4 := block (n:=31) entry120 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry122 : safe 1728857823 1697587200 5 49 22 :=
  scan_sound 1728857823 1697587200 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(357,0),(3,0),(872506848794070811,0),(21,0),(3,0),(7,0),(21,0),(3,0),(399,0),(5,0),(3,0),(21,0),(7,0)] (by decide)
private lemma entry123 : barrier 1728857823 1697587200 5 := block (n:=22) entry122 (by decide)
private lemma entry124 : barrier 1728857823 1697587200 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry125 : certified 1728857823 1697587200 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry115
  · exact entry117
  · exact entry119
  · exact entry121
  · exact entry123
  · exact entry124

private lemma entry126 : certified 36784209 35366400 [47] := branch (tc entry125 (tc (fun _=>quick 14215386163 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 18322016360951923 0 (by decide)) (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry127 : safe 50136876867 49286615040 1 49 35 :=
  scan_sound 50136876867 49286615040 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(671059721651,0),(917306225749,0),(3,0),(5,0),(3417,0),(3,0),(768671190839,0),(30592731193,0),(3,0),(7,0),(284892367471,0),(3,0),(21,0),(5,0),(3,0),(1015255472681,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(1511126923543,0),(3,0),(913558217987,0),(33,0),(3,0),(57,0),(5,0),(3,0)] (by decide)
private lemma entry128 : barrier 50136876867 49286615040 1 := block (n:=35) entry127 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry129 : safe 50136876867 49286615040 2 49 35 :=
  scan_sound 50136876867 49286615040 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(52049407256809,0),(57761983110649,0),(3,0),(5,0),(1407,0),(3,0),(31133588308369,0),(72311310092401,0),(3,0),(7,0),(21,0),(3,0),(57,0),(5,0),(3,0),(90465267547729,0),(7,0),(3,0),(5,0),(132910759113601,0),(3,0),(95839363300009,0),(145946755642321,0),(3,0),(21,0),(21,0),(3,0),(171720032285281,0),(5,0),(3,0)] (by decide)
private lemma entry130 : barrier 50136876867 49286615040 2 := block (n:=35) entry129 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry131 : safe 50136876867 49286615040 3 49 35 :=
  scan_sound 50136876867 49286615040 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(2892614497385771,0),(767782817571949,0),(3,0),(5,0),(3417,0),(3,0),(4619198265070439,0),(1663035148588777,0),(3,0),(7,0),(6474212720334031,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(5921148711356167,0),(3,0),(14878224907262363,0),(33,0),(3,0),(57,0),(5,0),(3,0)] (by decide)
private lemma entry132 : barrier 50136876867 49286615040 3 := block (n:=35) entry131 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry133 : safe 50136876867 49286615040 4 49 33 :=
  scan_sound 50136876867 49286615040 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(33,0),(175600096420747249,0),(3,0),(5,0),(201,0),(3,0),(33,0),(356059299373330849,0),(3,0),(7,0),(223535082480874369,0),(3,0),(752316470496165169,0),(5,0),(3,0),(946816240033412449,0),(7,0),(3,0),(5,0),(33,0),(3,0),(1425357075565942609,0),(33,0),(3,0),(1069213568233891729,0),(596892106184425009,0),(3,0),(33,0)] (by decide)
private lemma entry134 : barrier 50136876867 49286615040 4 := block (n:=33) entry133 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry135 : safe 50136876867 49286615040 5 49 2 :=
  scan_sound 50136876867 49286615040 5 49 [(7,0),(3,0)] (by decide)
private lemma entry136 : barrier 50136876867 49286615040 5 := block (n:=2) entry135 (by decide)
private lemma entry137 : barrier 50136876867 49286615040 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry138 : certified 50136876867 49286615040 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry128
  · exact entry130
  · exact entry132
  · exact entry134
  · exact entry136
  · exact entry137

private lemma entry139 : certified 1066742061 1026804480 [47] := branch (tc entry138 (tc (fun _=>quick 35660783247 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry140 : certified 30935519769 29778508800 [47] := branch (tc (fun _=>quick 37082818421 0 (by decide)) (tc (fun _=>quick 9777432466843 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry141 : certified 897130073301 863577934080 [47] := branch (tc (fun _=>quick 7498357134649 0 (by decide)) (tc (fun _=>quick 134706206576407 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry142 : certified 26016772125729 25043761267200 [47] := branch (tc (fun _=>quick 32947368203981 0 (by decide)) (tc (fun _=>quick 16909147400413123 0 (by decide)) (ce (by decide))))

private lemma entry143 : certified 754486391646141 726269077927680 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry144 : certified 1268421 1178880 [29, 47] := branch (tc entry126 (tc entry139 (tc entry140 (tc entry141 (tc entry142 (tc entry143 (ce (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry145 : safe 32848298637 32339036160 1 49 40 :=
  scan_sound 32848298637 32339036160 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(51,0),(3,0),(539731171129,0),(172315621463,0),(3,0),(7,0),(502540658561,0),(3,0),(21,0),(5,0),(3,0),(748875380071,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(1092088376153,0),(3,0),(1156037089837,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(381,0)] (by decide)
private lemma entry146 : barrier 32848298637 32339036160 1 := block (n:=40) entry145 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry147 : safe 32848298637 32339036160 2 49 40 :=
  scan_sound 32848298637 32339036160 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(21,0),(3,0),(27754191219839,0),(29030853946271,0),(3,0),(7,0),(21,0),(3,0),(57,0),(5,0),(3,0),(35944108463039,0),(7,0),(3,0),(5,0),(20875763720591,0),(3,0),(71287889927399,0),(95696368629311,0),(3,0),(21,0),(21,0),(3,0),(57198689806511,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(381,0)] (by decide)
private lemma entry148 : barrier 32848298637 32339036160 2 := block (n:=40) entry147 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry149 : safe 32848298637 32339036160 3 49 40 :=
  scan_sound 32848298637 32339036160 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(51,0),(3,0),(2338992099673609,0),(1481113105597607,0),(3,0),(7,0),(5020514002412321,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(7190099759393897,0),(3,0),(3182288841402133,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(381,0)] (by decide)
private lemma entry150 : barrier 32848298637 32339036160 3 := block (n:=40) entry149 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry151 : safe 32848298637 32339036160 4 49 38 :=
  scan_sound 32848298637 32339036160 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(4030228223707679,0),(3,0),(33,0),(166626293978678639,0),(3,0),(7,0),(213200181811128719,0),(3,0),(309266952596456159,0),(5,0),(3,0),(523844509619402159,0),(7,0),(3,0),(5,0),(33,0),(3,0),(310971309682825919,0),(33,0),(3,0),(1180487925855196799,0),(827672251886285279,0),(3,0),(33,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma entry152 : barrier 32848298637 32339036160 4 := block (n:=38) entry151 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry153 : safe 32848298637 32339036160 5 49 4 :=
  scan_sound 32848298637 32339036160 5 49 [(7,0),(3,0),(0,0),(5,0)] (by decide)
private lemma entry154 : barrier 32848298637 32339036160 5 := block (n:=4) entry153 (by decide)
private lemma entry155 : barrier 32848298637 32339036160 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry156 : certified 32848298637 32339036160 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry146
  · exact entry148
  · exact entry150
  · exact entry152
  · exact entry154
  · exact entry155

private lemma entry157 : certified 698899971 673729920 [47] := branch (tc entry156 (tc (fun _=>quick 496764668257 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry158 : certified 20268099159 19560625344 [47] := branch (tc (fun _=>quick 223506715867 0 (by decide)) (tc (fun _=>quick 7373145919637 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry159 : certified 587774875611 567280592640 [47] := branch (tc (fun _=>quick 1184315255639 0 (by decide)) (tc (fun _=>quick 318583425463897 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry160 : certified 17045471392719 16451159644224 [47] := branch (tc (fun _=>quick 258231750609667 0 (by decide)) (tc (fun _=>quick 6307455185214893 0 (by decide)) (ce (by decide))))

private lemma entry161 : certified 494318670388851 477083652140160 [47] := branch (tc (fun _=>quick 1921931514855839 0 (by decide)) (ce (by decide)))

private lemma entry162 : certified 24099999 22457664 [29, 47] := branch (tc entry157 (tc entry158 (tc entry159 (tc entry160 (tc entry161 (ce (by decide)))))))

private lemma entry163 : certified 13279099449 12802636800 [47] := branch (tc (fun _=>quick 89396050901 0 (by decide)) (tc (fun _=>quick 5343688749883 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry164 : certified 385093884021 371703221760 [47] := branch (tc (fun _=>quick 1078386388249 0 (by decide)) (tc (fun _=>quick 50856655208247 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry165 : certified 11167722636609 10779820185600 [47] := branch (tc (fun _=>quick 22133536188461 0 (by decide)) (tc (fun _=>quick 3701236712856163 0 (by decide)) (ce (by decide))))

private lemma entry166 : certified 323863956461661 312615212136960 [47] := branch (tc (fun _=>quick 340514479729489 0 (by decide)) (ce (by decide)))

private lemma entry167 : certified 457899981 426754560 [29, 47] := branch (tc entry163 (tc entry164 (tc entry165 (tc entry166 (ce (by decide))))))

private lemma entry168 : certified 252302889531 243251867520 [47] := branch (tc (fun _=>quick 2124112892279 0 (by decide)) (tc (fun _=>quick 51842314958137 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry169 : certified 7316783796399 7062412553664 [47] := branch (tc (fun _=>quick 62265198601123 0 (by decide)) (tc (fun _=>quick 1234241706413069 0 (by decide)) (ce (by decide))))

private lemma entry170 : certified 212186730095571 204818072451840 [47] := branch (tc (fun _=>quick 2962693418639039 0 (by decide)) (ce (by decide)))

private lemma entry171 : certified 6153415172771559 5939732209498944 [47] := branch (tc (fun _=>quick 62587542908790667 0 (by decide)) (ce (by decide)))

private lemma entry172 : certified 8700099639 8108395584 [29, 47] := branch (tc entry168 (tc entry169 (tc entry170 (tc entry171 (ce (by decide))))))

private lemma entry173 : certified 4793754901089 4621787251200 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry174 : certified 139018892131581 134185889859840 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry175 : certified 4031547871815849 3891544865510400 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry176 : certified 165301893141 154059575040 [29, 47] := branch (tc entry173 (tc entry174 (tc entry175 (ce (by decide)))))

private lemma entry177 : certified 91081343120691 87813959541120 [47] := branch (tc (fun _=>quick 1010915550635999 0 (by decide)) (tc (fun _=>quick 31935343797287377 0 (by decide)) (ce (by decide))))

private lemma entry178 : certified 2641358950500039 2549531958677184 [47] := branch (tc (fun _=>quick 2969258503791403 0 (by decide)) (ce (by decide)))

private lemma entry179 : certified 3140735969679 2927131984704 [29, 47] := branch (tc entry177 (tc entry178 (ce (by decide))))

private lemma entry180 : certified 1730545519293129 1668465233049600 [47] := branch (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))

private lemma entry181 : certified 59673983423901 55615507768320 [29, 47] := branch (tc entry180 (ce (by decide)))

private lemma entry182 : certified 66759 58944 [19, 29, 47] := branch (tc entry144 (tc entry162 (tc entry167 (tc entry172 (tc entry176 (tc entry179 (tc entry181 (ce (by decide)))))))))

private lemma entry183 : certified 625331553 601344000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (tc (fun _=>quick 957 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))))))

private lemma entry184 : certified 18134615037 17459020800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (tc (fun _=>quick 957 0 (by decide)) (ce (by decide))))))

private lemma entry185 : certified 525903836073 506331648000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry186 : certified 15251211246117 14683637836800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry187 : certified 442285126137393 425825517312000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry188 : certified 21563157 20044800 [29, 47] := branch (tc entry183 (tc entry184 (tc entry185 (tc entry186 (tc entry187 (ce (by decide)))))))

private lemma entry189 : certified 11881299507 11455603200 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (tc (fun _=>quick 957 0 (by decide)) (ce (by decide))))))

private lemma entry190 : certified 344557685703 332594346240 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry191 : certified 9992172885387 9645617894400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry192 : certified 289773013676223 279723300791040 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry193 : certified 8403417396610467 8111976104793600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry194 : certified 409699983 381853440 [29, 47] := branch (tc entry189 (tc entry190 (tc entry191 (tc entry192 (tc entry193 (ce (by decide)))))))

private lemma entry195 : certified 225744690633 217686528000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry196 : certified 6546596028357 6320165529600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry197 : certified 189851284822353 183292056576000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry198 : certified 5505687259848237 5315476896921600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry199 : certified 7784299677 7256217600 [29, 47] := branch (tc entry195 (tc entry196 (tc entry197 (tc entry198 (ce (by decide))))))

private lemma entry200 : certified 4289149122027 4136074099200 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry201 : certified 124385324538783 120084018013440 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry202 : certified 3607174411624707 3482574391526400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry203 : certified 147901693863 137869136640 [29, 47] := branch (tc entry200 (tc entry201 (tc entry202 (ce (by decide)))))

private lemma entry204 : certified 81493833318513 78585437952000 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (tc (fun _=>quick 609 0 (by decide)) (ce (by decide))))

private lemma entry205 : certified 2363321166236877 2281597215206400 [47] := branch (tc (fun _=>quick 609 0 (by decide)) (ce (by decide)))

private lemma entry206 : certified 2810132183397 2619514598400 [29, 47] := branch (tc entry204 (tc entry205 (ce (by decide))))

private lemma entry207 : certified 1548382833051747 1493123351155200 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry208 : certified 53392511484543 49770778371840 [29, 47] := branch (tc entry207 (ce (by decide)))

private lemma entry209 : certified 1134903 1002240 [19, 29, 47] := branch (tc entry188 (tc entry194 (tc entry199 (tc entry203 (tc entry206 (tc entry208 (ce (by decide))))))))

private lemma entry210 : certified 10630636401 10222963200 [47] := branch (tc (fun _=>quick 132425116349 0 (by decide)) (tc (fun _=>quick 3805759866067 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry211 : certified 308288455629 296806698240 [47] := branch (tc (fun _=>quick 4312029553441 0 (by decide)) (tc (fun _=>quick 212236964141743 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry212 : certified 8940365213241 8607735014400 [47] := branch (tc (fun _=>quick 120859748063189 0 (by decide)) (tc (fun _=>quick 3247321297833787 0 (by decide)) (ce (by decide))))

private lemma entry213 : certified 259270591183989 249624656183040 [47] := branch (tc (fun _=>quick 1515036934646041 0 (by decide)) (ce (by decide)))

private lemma entry214 : certified 7518847144335681 7239115370073600 [47] := branch (tc (fun _=>quick 26450959632426029 0 (by decide)) (ce (by decide)))

private lemma entry215 : certified 366573669 340765440 [29, 47] := branch (tc entry210 (tc entry211 (tc entry212 (tc entry213 (tc entry214 (ce (by decide)))))))

private lemma entry216 : certified 201982091619 194747448960 [47] := branch (tc (fun _=>quick 2204368780271 0 (by decide)) (tc (fun _=>quick 79074311301313 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry217 : certified 5857480656951 5654167601472 [47] := branch (tc (fun _=>quick 69848427487867 0 (by decide)) (tc (fun _=>quick 842072386840565 0 (by decide)) (ce (by decide))))

private lemma entry218 : certified 169866939051579 163977352024320 [47] := branch (tc (fun _=>quick 351757732791671 0 (by decide)) (tc (fun _=>quick 116276730471871033 0 (by decide)) (ce (by decide))))

private lemma entry219 : certified 4926141232495791 4755349700286912 [47] := branch (tc (fun _=>quick 44728393079320483 0 (by decide)) (ce (by decide)))

private lemma entry220 : certified 6964899711 6491581632 [29, 47] := branch (tc entry216 (tc entry217 (tc entry218 (tc entry219 (ce (by decide))))))

private lemma entry221 : certified 3837659740761 3700712678400 [47] := branch (tc (fun _=>quick 57117110009909 0 (by decide)) (tc (fun _=>quick 1716377476246747 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry222 : certified 111292132482069 107444024762880 [47] := branch (tc (fun _=>quick 953095250793721 0 (by decide)) (tc (fun _=>quick 53867261358840663 0 (by decide)) (ce (by decide))))

private lemma entry223 : certified 3227471841980001 3116000075212800 [47] := branch (tc (fun _=>quick 31967888921700749 0 (by decide)) (ce (by decide)))

private lemma entry224 : certified 132333094509 123357089280 [29, 47] := branch (tc entry221 (tc entry222 (tc entry223 (ce (by decide)))))

private lemma entry225 : certified 72915535074459 70314052037760 [47] := branch (tc (fun _=>quick 781564658087831 0 (by decide)) (tc (fun _=>quick 10346810510187673 0 (by decide)) (ce (by decide))))

private lemma entry226 : certified 2114550517159311 2041451310829632 [47] := branch (tc (fun _=>quick 14407871382912067 0 (by decide)) (ce (by decide)))

private lemma entry227 : certified 2514328795671 2343801734592 [29, 47] := branch (tc entry225 (tc entry226 (ce (by decide))))

private lemma entry228 : certified 1385395166414721 1335967499865600 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry229 : certified 47772247117749 44532249995520 [29, 47] := branch (tc entry228 (ce (by decide)))

private lemma entry230 : certified 19293351 17038272 [19, 29, 47] := branch (tc entry215 (tc entry220 (tc entry224 (tc entry227 (tc entry229 (ce (by decide)))))))

private lemma entry231 : certified 180720818817 173790489600 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry232 : certified 5240903745693 5045717214720 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry233 : certified 151986208625097 146331592243200 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry234 : certified 4407600050127813 4243621968069120 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry235 : certified 6231752373 5793016320 [29, 47] := branch (tc entry231 (tc entry232 (tc entry233 (tc entry234 (ce (by decide))))))

private lemma entry236 : certified 3433695557523 3310708826880 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 357 0 (by decide)) (ce (by decide)))))

private lemma entry237 : certified 99577171168167 96120912940416 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry238 : certified 2887737963876843 2787616832232960 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry239 : certified 118403295087 110356960896 [29, 47] := branch (tc entry236 (tc entry237 (tc entry238 (ce (by decide)))))

private lemma entry240 : certified 65240215592937 62912157235200 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry241 : certified 1891966252195173 1826549631728640 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry242 : certified 2249662606653 2097071907840 [29, 47] := branch (tc entry240 (tc entry241 (ce (by decide))))

private lemma entry243 : certified 1239564096265803 1195339676993280 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry244 : certified 42743589526407 39844655899776 [29, 47] := branch (tc entry243 (ce (by decide)))

private lemma entry245 : certified 327986967 289650816 [19, 29, 47] := branch (tc entry235 (tc entry239 (tc entry242 (tc entry244 (ce (by decide))))))

private lemma entry246 : certified 3072253919889 2954438438400 [47] := branch (tc (fun _=>quick 13932330650141 0 (by decide)) (tc (fun _=>quick 1268525800812403 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry247 : certified 89095363676781 85777195994880 [47] := branch (tc (fun _=>quick 1097222308028929 0 (by decide)) (tc (fun _=>quick 17120382859320527 0 (by decide)) (ce (by decide))))

private lemma entry248 : certified 2583765546626649 2487637165132800 [47] := branch (tc (fun _=>quick 1698569245006901 0 (by decide)) (ce (by decide)))

private lemma entry249 : certified 105939790341 98481281280 [29, 47] := branch (tc entry246 (tc entry247 (tc entry248 (ce (by decide)))))

private lemma entry250 : certified 58372824477891 56282052251520 [47] := branch (tc (fun _=>quick 596596864557839 0 (by decide)) (tc (fun _=>quick 16819073181501217 0 (by decide)) (ce (by decide))))

private lemma entry251 : certified 1692811909858839 1634055583702464 [47] := branch (tc (fun _=>quick 20608158867195931 0 (by decide)) (ce (by decide)))

private lemma entry252 : certified 2012856016479 1876068408384 [29, 47] := branch (tc entry250 (tc entry251 (ce (by decide))))

private lemma entry253 : certified 1109083665079929 1069506714700800 [47] := branch (tc (fun _=>quick 341149380728981 0 (by decide)) (ce (by decide)))

private lemma entry254 : certified 38244264313101 35650223823360 [29, 47] := branch (tc entry253 (ce (by decide)))

private lemma entry255 : certified 5575778439 4924064064 [19, 29, 47] := branch (tc entry249 (tc entry252 (tc entry254 (ce (by decide)))))

private lemma entry256 : certified 52228316638113 50225453568000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry257 : certified 1514621182505277 1458212335257600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry258 : certified 1800976435797 1674181785600 [29, 47] := branch (tc entry256 (tc entry257 (ce (by decide))))

private lemma entry259 : certified 992338016124147 956794890470400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry260 : certified 34218552280143 31893163015680 [29, 47] := branch (tc entry259 (ce (by decide)))

private lemma entry261 : certified 94788233463 83709089280 [19, 29, 47] := branch (tc entry258 (tc entry260 (ce (by decide))))

private lemma entry262 : certified 887881382847921 853832710771200 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (ce (by decide)))

private lemma entry263 : certified 30616599408549 28461090359040 [29, 47] := branch (tc entry262 (ce (by decide)))

private lemma entry264 : certified 1611399968871 1423054517952 [19, 29, 47] := branch (tc entry263 (ce (by decide)))

private lemma entry265 : certified 231 192 [17, 19, 29, 47] := branch (tc entry113 (tc entry182 (tc entry209 (tc entry230 (tc entry245 (tc entry255 (tc entry261 (tc entry264 (ce (by decide))))))))))

private lemma entry266 : certified 23801547 22982400 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (tc (fun _=>quick 4389 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))))))

private lemma entry267 : certified 690244863 667255680 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (tc (fun _=>quick 4389 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))))))

private lemma entry268 : certified 20017101027 19351180800 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (tc (fun _=>quick 4389 0 (by decide)) (ce (by decide))))))

private lemma entry269 : certified 580495929783 561185009280 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (ce (by decide)))))

private lemma entry270 : certified 16834381963707 16274366035200 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry271 : certified 488197076947503 471956615786880 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry272 : certified 820743 766080 [29, 47] := branch (tc entry266 (tc entry267 (tc entry268 (tc entry269 (tc entry270 (tc entry271 (ce (by decide))))))))

private lemma entry273 : certified 452229393 437814720 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (tc (fun _=>quick 4389 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))))))

private lemma entry274 : certified 13114652397 12711220704 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (tc (fun _=>quick 4389 0 (by decide)) (ce (by decide))))))

private lemma entry275 : certified 380324919513 368639994240 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (ce (by decide)))))

private lemma entry276 : certified 11029422665877 10690574426784 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry277 : certified 319853257310433 310026672970560 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry278 : certified 15594117 14593824 [29, 47] := branch (tc entry273 (tc entry274 (tc entry275 (tc entry276 (tc entry277 (ce (by decide)))))))

private lemma entry279 : certified 8592358467 8319628800 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (tc (fun _=>quick 4389 0 (by decide)) (ce (by decide))))))

private lemma entry280 : certified 249178395543 241546556160 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (ce (by decide)))))

private lemma entry281 : certified 7226173470747 7005127449600 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry282 : certified 209559030651663 203148973359360 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry283 : certified 6077211888898227 5891320504742400 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry284 : certified 296288223 277320960 [29, 47] := branch (tc entry279 (tc entry280 (tc entry281 (tc entry282 (tc entry283 (ce (by decide)))))))

private lemma entry285 : certified 163254810873 158074096320 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (ce (by decide)))))

private lemma entry286 : certified 4734389515317 4589417929824 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry287 : certified 137297295944193 133098389101440 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry288 : certified 3981621582381597 3859858553078304 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry289 : certified 5629476237 5269136544 [29, 47] := branch (tc entry285 (tc entry286 (tc entry287 (tc entry288 (ce (by decide))))))

private lemma entry290 : certified 3101841406587 3003408979200 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (ce (by decide)))))

private lemma entry291 : certified 89953400791023 87198974029440 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry292 : certified 2608648622939667 2528870360486400 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry293 : certified 106960048503 100113632640 [29, 47] := branch (tc entry290 (tc entry291 (tc entry292 (ce (by decide)))))

private lemma entry294 : certified 58934986725153 57064771753920 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry295 : certified 1709114615029437 1656780539922144 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry296 : certified 2032240921557 1902159058464 [29, 47] := branch (tc entry294 (tc entry295 (ce (by decide))))

private lemma entry297 : certified 1119764747777907 1084230664473600 [47] := branch (tc (fun _=>quick 6783 0 (by decide)) (ce (by decide)))

private lemma entry298 : certified 38612577509583 36141022149120 [29, 47] := branch (tc entry297 (ce (by decide)))

private lemma entry299 : certified 43197 38304 [19, 29, 47] := branch (tc entry272 (tc entry278 (tc entry284 (tc entry289 (tc entry293 (tc entry296 (tc entry298 (ce (by decide)))))))))

private lemma entry300 : certified 404626299 391977600 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (tc (fun _=>quick 4389 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))))))

private lemma entry301 : certified 11734162671 11380416320 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 133 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (tc (fun _=>quick 1463 0 (by decide)) (ce (by decide))))))

private lemma entry302 : certified 340290717459 330045139200 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (ce (by decide)))))

private lemma entry303 : certified 9868430806311 9571322102720 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 133 0 (by decide)) (ce (by decide))))

private lemma entry304 : certified 286184493383019 277568354044800 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry305 : certified 8299350308107551 8049482280365120 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry306 : certified 13952631 13065920 [29, 47] := branch (tc entry300 (tc entry301 (tc entry302 (tc entry303 (tc entry304 (tc entry305 (ce (by decide))))))))

private lemma entry307 : certified 7687899681 7467173280 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (tc (fun _=>quick 4389 0 (by decide)) (ce (by decide))))))

private lemma entry308 : certified 222949090749 216796930896 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (ce (by decide)))))

private lemma entry309 : certified 6465523631721 6287359901760 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry310 : certified 187500185319909 182333686056816 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry311 : certified 5437505374277361 5287677144553440 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry312 : certified 265099989 248905776 [29, 47] := branch (tc entry307 (tc entry308 (tc entry309 (tc entry310 (tc entry311 (ce (by decide)))))))

private lemma entry313 : certified 146070093939 141895891200 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (ce (by decide)))))

private lemma entry314 : certified 4236032724231 4119710707840 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 133 0 (by decide)) (ce (by decide))))

private lemma entry315 : certified 122844949002699 119476340390400 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry316 : certified 3562503521078271 3464818601184640 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry317 : certified 5036899791 4729863040 [29, 47] := branch (tc entry313 (tc entry314 (tc entry315 (tc entry316 (ce (by decide))))))

private lemma entry318 : certified 2775331784841 2696041531680 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (ce (by decide)))))

private lemma entry319 : certified 80484621760389 78275072469776 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 133 0 (by decide)) (ce (by decide))))

private lemma entry320 : certified 2334054031051281 2270066969674560 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry321 : certified 95701096029 89868051056 [29, 47] := branch (tc entry318 (tc entry319 (tc entry320 (ce (by decide)))))

private lemma entry322 : certified 52731303911979 51224808700800 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry323 : certified 1529207813447391 1487226945946560 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry324 : certified 1818320824551 1707493623360 [29, 47] := branch (tc entry322 (tc entry323 (ce (by decide))))

private lemma entry325 : certified 1001894774327601 973271384914080 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry326 : certified 34548095666469 32442379497136 [29, 47] := branch (tc entry325 (ce (by decide)))

private lemma entry327 : certified 734349 653296 [19, 29, 47] := branch (tc entry306 (tc entry312 (tc entry317 (tc entry321 (tc entry324 (tc entry326 (ce (by decide))))))))

private lemma entry328 : certified 6878647083 6664896000 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (tc (fun _=>quick 11571 0 (by decide)) (tc (fun _=>quick 196707 0 (by decide)) (tc (fun _=>quick 127281 0 (by decide)) (ce (by decide))))))

private lemma entry329 : certified 199480765407 193504147200 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (tc (fun _=>quick 11571 0 (by decide)) (tc (fun _=>quick 196707 0 (by decide)) (ce (by decide)))))

private lemma entry330 : certified 5784942196803 5611842432000 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (tc (fun _=>quick 11571 0 (by decide)) (ce (by decide))))

private lemma entry331 : certified 167763323707287 162743652691200 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (tc (fun _=>quick 11571 0 (by decide)) (ce (by decide))))

private lemma entry332 : certified 4865136387511323 4719566150208000 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (ce (by decide)))

private lemma entry333 : certified 237194727 222163200 [29, 47] := branch (tc entry328 (tc entry329 (tc entry330 (tc entry331 (tc entry332 (ce (by decide)))))))

private lemma entry334 : certified 130694294577 126966268800 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (tc (fun _=>quick 11571 0 (by decide)) (tc (fun _=>quick 196707 0 (by decide)) (ce (by decide)))))

private lemma entry335 : certified 3790134542733 3686254004160 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (tc (fun _=>quick 11571 0 (by decide)) (tc (fun _=>quick 196707 0 (by decide)) (ce (by decide)))))

private lemma entry336 : certified 109913901739257 106905598329600 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (tc (fun _=>quick 11571 0 (by decide)) (ce (by decide))))

private lemma entry337 : certified 3187503150438453 3100266583767360 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (ce (by decide)))

private lemma entry338 : certified 4506699813 4232208960 [29, 47] := branch (tc entry334 (tc entry335 (tc entry336 (tc entry337 (ce (by decide))))))

private lemma entry339 : certified 2483191596963 2412692352000 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (tc (fun _=>quick 11571 0 (by decide)) (tc (fun _=>quick 196707 0 (by decide)) (ce (by decide)))))

private lemma entry340 : certified 72012556311927 70048501286400 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (tc (fun _=>quick 11571 0 (by decide)) (ce (by decide))))

private lemma entry341 : certified 2088364133045883 2031486960384000 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (ce (by decide)))

private lemma entry342 : certified 85627296447 80423078400 [29, 47] := branch (tc entry339 (tc entry340 (tc entry341 (ce (by decide)))))

private lemma entry343 : certified 47180640342297 45841487932800 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (tc (fun _=>quick 11571 0 (by decide)) (ce (by decide))))

private lemma entry344 : certified 1368238569926613 1330931199648960 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (ce (by decide)))

private lemma entry345 : certified 1626918632493 1528049597760 [29, 47] := branch (tc entry343 (tc entry344 (ce (by decide))))

private lemma entry346 : certified 896432166503643 870988603968000 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (ce (by decide)))

private lemma entry347 : certified 30911454017367 29032953465600 [29, 47] := branch (tc entry346 (ce (by decide)))

private lemma entry348 : certified 12483933 11108160 [19, 29, 47] := branch (tc entry333 (tc entry338 (tc entry342 (tc entry345 (tc entry347 (ce (by decide)))))))

private lemma entry349 : certified 116937000411 113304508800 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (ce (by decide)))))

private lemma entry350 : certified 3391173011919 3289607572160 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 133 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (ce (by decide)))))

private lemma entry351 : certified 98344017345651 95402396409600 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry352 : certified 2851976503023879 2766673272695360 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry353 : certified 4032310359 3776816960 [29, 47] := branch (tc entry349 (tc entry350 (tc entry351 (tc entry352 (ce (by decide))))))

private lemma entry354 : certified 2221803007809 2158450892640 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (ce (by decide)))))

private lemma entry355 : certified 64432287226461 62667024249648 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry356 : certified 1868536329567369 1817415651602880 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry357 : certified 76613896821 71948363088 [29, 47] := branch (tc entry354 (tc entry355 (tc entry356 (ce (by decide)))))

private lemma entry358 : certified 42214257148371 41016232185600 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry359 : certified 1224213457302759 1190837941121920 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry360 : certified 1455664039599 1367207739520 [29, 47] := branch (tc entry358 (tc entry359 (ce (by decide))))

private lemma entry361 : certified 802070885819049 779314076751840 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry362 : certified 27657616752381 25977135891728 [29, 47] := branch (tc entry361 (ce (by decide)))

private lemma entry363 : certified 212226861 188840848 [19, 29, 47] := branch (tc entry353 (tc entry357 (tc entry360 (tc entry362 (ce (by decide))))))

private lemma entry364 : certified 1987929006987 1926177926400 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (ce (by decide)))))

private lemma entry365 : certified 57649941202623 55923365796480 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry366 : certified 1671848294876067 1621841814028800 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry367 : certified 68549276103 64205930880 [29, 47] := branch (tc entry364 (tc entry365 (tc entry366 (ce (by decide)))))

private lemma entry368 : certified 37770651132753 36693689497920 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry369 : certified 1095348882849837 1065340118422944 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry370 : certified 1302436245957 1223122983264 [29, 47] := branch (tc entry368 (tc entry369 (ce (by decide))))

private lemma entry371 : certified 717642371522307 697276409356800 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry372 : certified 24746288673183 23242546978560 [29, 47] := branch (tc entry371 (ce (by decide)))

private lemma entry373 : certified 3607856637 3210296544 [19, 29, 47] := branch (tc entry367 (tc entry370 (tc entry372 (ce (by decide)))))

private lemma entry374 : certified 33794793118779 32745026025600 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry375 : certified 980049000444591 950697255609920 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry376 : certified 1165337693751 1091500867520 [29, 47] := branch (tc entry374 (tc entry375 (ce (by decide))))

private lemma entry377 : certified 642101069256801 623792745787680 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry378 : certified 22141416181269 20793091526256 [29, 47] := branch (tc entry377 (ce (by decide)))

private lemma entry379 : certified 61333562829 54575043376 [19, 29, 47] := branch (tc entry376 (tc entry378 (ce (by decide))))

private lemma entry380 : certified 574511483019243 556665443712000 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (ce (by decide)))

private lemma entry381 : certified 19810740793767 18555514790400 [29, 47] := branch (tc entry380 (ce (by decide)))

private lemma entry382 : certified 1042670568093 927775739520 [19, 29, 47] := branch (tc entry381 (ce (by decide)))

private lemma entry383 : certified 2541 2128 [17, 19, 29, 47] := branch (tc entry299 (tc entry327 (tc entry348 (tc entry363 (tc entry373 (tc entry379 (tc entry382 (ce (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry384 : safe 12305399799 12143001600 1 49 48 :=
  scan_sound 12305399799 12143001600 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(167067394843,0),(3,0),(21,0),(5,0),(3,0),(145112218973,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(187242870499,0),(3,0),(344722174271,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(172256084011,0),(3,0),(33,0),(7,0),(3,0),(414242505581,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry385 : safe 12305399799 12143001600 1 145 4 :=
  scan_sound 12305399799 12143001600 1 145 [(5,0),(3,0),(385770492353,0),(57,0)] (by decide)
private lemma entry386 : barrier 12305399799 12143001600 1 := block (n:=52) (join entry384 entry385) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry387 : safe 12305399799 12143001600 2 49 48 :=
  scan_sound 12305399799 12143001600 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(21,0),(3,0),(57,0),(5,0),(3,0),(28375686587557,0),(7,0),(3,0),(5,0),(1200682774933,0),(3,0),(152652613597,0),(3113177143333,0),(3,0),(21,0),(21,0),(3,0),(33201483201013,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(20052320414293,0),(3,0),(60691459479277,0),(7,0),(3,0),(21,0),(15643154138557,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry388 : safe 12305399799 12143001600 2 145 4 :=
  scan_sound 12305399799 12143001600 2 145 [(5,0),(3,0),(21,0),(21,0)] (by decide)
private lemma entry389 : barrier 12305399799 12143001600 2 := block (n:=52) (join entry387 entry388) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry390 : safe 12305399799 12143001600 3 49 48 :=
  scan_sound 12305399799 12143001600 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(787158642179323,0),(3,0),(21,0),(5,0),(3,0),(51,0),(7,0),(3,0),(5,0),(21,0),(3,0),(51,0),(645195602385811,0),(3,0),(1411474820055479,0),(33,0),(3,0),(57,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2073481426742059,0),(3,0),(33,0),(7,0),(3,0),(9292521699021149,0),(21,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry391 : safe 12305399799 12143001600 3 145 4 :=
  scan_sound 12305399799 12143001600 3 145 [(5,0),(3,0),(51,0),(57,0)] (by decide)
private lemma entry392 : barrier 12305399799 12143001600 3 := block (n:=52) (join entry390 entry391) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry393 : safe 12305399799 12143001600 4 49 48 :=
  scan_sound 12305399799 12143001600 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(99114797733855637,0),(3,0),(93954869769911557,0),(5,0),(3,0),(168337724422326517,0),(7,0),(3,0),(5,0),(33,0),(3,0),(257366448652517797,0),(33,0),(3,0),(349726015185888997,0),(529375629318697477,0),(3,0),(33,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(137409964959858517,0),(3,0),(357003686599113157,0),(7,0),(3,0),(33,0),(186555034015414117,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry394 : safe 12305399799 12143001600 4 145 4 :=
  scan_sound 12305399799 12143001600 4 145 [(5,0),(3,0),(806596759074759397,0),(1842848585319657397,0)] (by decide)
private lemma entry395 : barrier 12305399799 12143001600 4 := block (n:=52) (join entry393 entry394) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry396 : safe 12305399799 12143001600 5 49 9 :=
  scan_sound 12305399799 12143001600 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)
private lemma entry397 : barrier 12305399799 12143001600 5 := block (n:=9) entry396 (by decide)
private lemma entry398 : barrier 12305399799 12143001600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry399 : certified 12305399799 12143001600 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry386
  · exact entry389
  · exact entry392
  · exact entry395
  · exact entry397
  · exact entry398

private lemma entry400 : certified 261817017 252979200 [47] := branch (tc entry399 (tc (fun _=>quick 6054878651 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry401 : certified 7592693493 7344829440 [47] := branch (tc (fun _=>quick 47388923033 0 (by decide)) (tc (fun _=>quick 4428429788599 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry402 : certified 220188111297 213008486400 [47] := branch (tc (fun _=>quick 98610623917 0 (by decide)) (tc (fun _=>quick 70078868727011 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry403 : certified 6385455227613 6177254538240 [47] := branch (tc (fun _=>quick 63822703916753 0 (by decide)) (tc (fun _=>quick 816536477338879 0 (by decide)) (ce (by decide))))

private lemma entry404 : certified 185178201600777 179140390041600 [47] := branch (tc (fun _=>quick 1365846756506437 0 (by decide)) (tc (fun _=>quick 56697137285780171 0 (by decide)) (ce (by decide))))

private lemma entry405 : certified 5370167846422533 5195071319639040 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry406 : certified 9028173 8432640 [29, 47] := branch (tc entry400 (tc entry401 (tc entry402 (tc entry403 (tc entry404 (tc entry405 (ce (by decide))))))))

private lemma entry407 : certified 4974523323 4819253760 [47] := branch (tc (fun _=>quick 45839544823 0 (by decide)) (tc (fun _=>quick 2539149802169 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry408 : certified 144261176367 139919000832 [47] := branch (tc (fun _=>quick 1600110528035 0 (by decide)) (tc (fun _=>quick 37473789460813 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry409 : certified 4183574114643 4057811665920 [47] := branch (tc (fun _=>quick 8346153921343 0 (by decide)) (tc (fun _=>quick 1097628571134449 0 (by decide)) (ce (by decide))))

private lemma entry410 : certified 121323649324647 117676698953472 [47] := branch (tc (fun _=>quick 221058544353803 0 (by decide)) (tc (fun _=>quick 23071840127716837 0 (by decide)) (ce (by decide))))

private lemma entry411 : certified 3518385830414763 3412624430292480 [47] := branch (tc (fun _=>quick 22323008802878023 0 (by decide)) (ce (by decide)))

private lemma entry412 : certified 171535287 160641792 [29, 47] := branch (tc entry407 (tc entry408 (tc entry409 (tc entry410 (tc entry411 (ce (by decide)))))))

private lemma entry413 : certified 94515943137 91578470400 [47] := branch (tc (fun _=>quick 1402362219277 0 (by decide)) (tc (fun _=>quick 28185995439491 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry414 : certified 2740962350973 2658828257280 [47] := branch (tc (fun _=>quick 6456744993713 0 (by decide)) (tc (fun _=>quick 1423270488027679 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry415 : certified 79487908178217 77109072076800 [47] := branch (tc (fun _=>quick 865119194367397 0 (by decide)) (tc (fun _=>quick 48746965361094251 0 (by decide)) (ce (by decide))))

private lemma entry416 : certified 2305149337168293 2236166142842880 [47] := branch (tc (fun _=>quick 16261585472255273 0 (by decide)) (ce (by decide)))

private lemma entry417 : certified 3259170453 3052615680 [29, 47] := branch (tc entry413 (tc entry414 (tc entry415 (tc entry416 (ce (by decide))))))

private lemma entry418 : certified 1795802919603 1740003586560 [47] := branch (tc (fun _=>quick 14331194313823 0 (by decide)) (tc (fun _=>quick 1233757674232529 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry419 : certified 52078284668487 50518104129792 [47] := branch (tc (fun _=>quick 373870948732331 0 (by decide)) (tc (fun _=>quick 26559338692146757 0 (by decide)) (ce (by decide))))

private lemma entry420 : certified 1510270255386123 1465083019883520 [47] := branch (tc (fun _=>quick 7260843041426023 0 (by decide)) (ce (by decide)))

private lemma entry421 : certified 61924238607 58000119552 [29, 47] := branch (tc entry418 (tc entry419 (tc entry420 (ce (by decide)))))

private lemma entry422 : certified 34120255472457 33060080793600 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry423 : certified 989487408701253 959844345707520 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry424 : certified 1176560533533 1102002693120 [29, 47] := branch (tc entry422 (tc entry423 (ce (by decide))))

private lemma entry425 : certified 648284853976683 628141547727360 [47] := branch (tc (fun _=>quick 3262340963819143 0 (by decide)) (ce (by decide)))

private lemma entry426 : certified 22354650137127 20938051590912 [29, 47] := branch (tc entry425 (ce (by decide)))

private lemma entry427 : certified 475167 421632 [19, 29, 47] := branch (tc entry406 (tc entry412 (tc entry417 (tc entry421 (tc entry424 (tc entry426 (ce (by decide))))))))

private lemma entry428 : certified 4450889289 4314700800 [47] := branch (tc (fun _=>quick 9378759941 0 (by decide)) (tc (fun _=>quick 1473195560203 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry429 : certified 129075789381 125270146560 [47] := branch (tc (fun _=>quick 700594385929 0 (by decide)) (tc (fun _=>quick 4341612744007 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry430 : certified 3743197892049 3632978073600 [47] := branch (tc (fun _=>quick 25555681294301 0 (by decide)) (tc (fun _=>quick 2483336412879283 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry431 : certified 108552738869421 105356507957760 [47] := branch (tc (fun _=>quick 416863220722369 0 (by decide)) (tc (fun _=>quick 6047067591977487 0 (by decide)) (ce (by decide))))

private lemma entry432 : certified 3148029427213209 3055338874598400 [47] := branch (tc (fun _=>quick 45752947421903861 0 (by decide)) (ce (by decide)))

private lemma entry433 : certified 153478941 143823360 [29, 47] := branch (tc entry428 (tc entry429 (tc entry430 (tc entry431 (tc entry432 (ce (by decide)))))))

private lemma entry434 : certified 84566896491 82195050240 [47] := branch (tc (fun _=>quick 970075015559 0 (by decide)) (tc (fun _=>quick 20647516898857 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry435 : certified 2452439998239 2386396291968 [47] := branch (tc (fun _=>quick 2384040345331 0 (by decide)) (tc (fun _=>quick 1116782640125309 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry436 : certified 71120759948931 69208232302080 [47] := branch (tc (fun _=>quick 957391897331279 0 (by decide)) (tc (fun _=>quick 45358143099081697 0 (by decide)) (ce (by decide))))

private lemma entry437 : certified 2062502038518999 2007041476595328 [47] := branch (tc (fun _=>quick 14257267918414939 0 (by decide)) (ce (by decide)))

private lemma entry438 : certified 2916099879 2739835008 [29, 47] := branch (tc entry434 (tc entry435 (tc entry436 (tc entry437 (ce (by decide))))))

private lemma entry439 : certified 1606771033329 1561921689600 [47] := branch (tc (fun _=>quick 537391486781 0 (by decide)) (tc (fun _=>quick 598094511472723 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry440 : certified 46596359966541 45347793054720 [47] := branch (tc (fun _=>quick 73784321984929 0 (by decide)) (tc (fun _=>quick 14151367774478127 0 (by decide)) (ce (by decide))))

private lemma entry441 : certified 1351294439029689 1315138062643200 [47] := branch (tc (fun _=>quick 15440449004486741 0 (by decide)) (ce (by decide)))

private lemma entry442 : certified 55405897701 52064056320 [29, 47] := branch (tc entry439 (tc entry440 (tc entry441 (ce (by decide)))))

private lemma entry443 : certified 30528649633251 29676727837440 [47] := branch (tc (fun _=>quick 441007055967599 0 (by decide)) (tc (fun _=>quick 17402681793802177 0 (by decide)) (ce (by decide))))

private lemma entry444 : certified 885330839364279 861614331547008 [47] := branch (tc (fun _=>quick 6229445726658043 0 (by decide)) (ce (by decide)))

private lemma entry445 : certified 1052712056319 989224261248 [29, 47] := branch (tc entry443 (tc entry444 (ce (by decide))))

private lemma entry446 : certified 580044343031769 563858044646400 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry447 : certified 20001529070061 18795268154880 [29, 47] := branch (tc entry446 (ce (by decide)))

private lemma entry448 : certified 8077839 7191168 [19, 29, 47] := branch (tc entry433 (tc entry438 (tc entry442 (tc entry445 (tc entry447 (ce (by decide)))))))

private lemma entry449 : certified 75665117913 73363968000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (tc (fun _=>quick 957 0 (by decide)) (ce (by decide))))))

private lemma entry450 : certified 2194288419477 2130000537600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry451 : certified 63634364164833 61772461056000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry452 : certified 1845396560780157 1791403816089600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry453 : certified 2609141997 2445465600 [29, 47] := branch (tc entry449 (tc entry450 (tc entry451 (tc entry452 (ce (by decide))))))

private lemma entry454 : certified 1437637240347 1397583590400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry455 : certified 41691479970063 40576510241280 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry456 : certified 1209052919131827 1176765383116800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry457 : certified 49573697943 46586119680 [29, 47] := branch (tc entry454 (tc entry455 (tc entry456 (ce (by decide)))))

private lemma entry458 : certified 27315107566593 26557756416000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry459 : certified 792138119431197 771060194611200 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry460 : certified 941900260917 885258547200 [29, 47] := branch (tc entry458 (tc entry459 (ce (by decide))))

private lemma entry461 : certified 518987043765267 504601040102400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry462 : certified 17896104957423 16820034670080 [29, 47] := branch (tc entry461 (ce (by decide)))

private lemma entry463 : certified 137323263 122273280 [19, 29, 47] := branch (tc entry453 (tc entry457 (tc entry460 (tc entry462 (ce (by decide))))))

private lemma entry464 : certified 1286307004521 1247201510400 [47] := branch (tc (fun _=>quick 18073265664869 0 (by decide)) (tc (fun _=>quick 885331504301227 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry465 : certified 37302903131109 36210417185280 [47] := branch (tc (fun _=>quick 342545660481001 0 (by decide)) (tc (fun _=>quick 7758115163477863 0 (by decide)) (ce (by decide))))

private lemma entry466 : certified 1081784190802161 1050143671756800 [47] := branch (tc (fun _=>quick 13997602804142909 0 (by decide)) (ce (by decide)))

private lemma entry467 : certified 44355413949 41573383680 [29, 47] := branch (tc entry464 (tc entry465 (tc entry466 (ce (by decide)))))

private lemma entry468 : certified 24439833085899 23759188773120 [47] := branch (tc (fun _=>quick 205439758466471 0 (by decide)) (tc (fun _=>quick 11819933588982793 0 (by decide)) (ce (by decide))))

private lemma entry469 : certified 708755159491071 689808447379584 [47] := branch (tc (fun _=>quick 1092906365946259 0 (by decide)) (ce (by decide)))

private lemma entry470 : certified 842752865031 791972959104 [29, 47] := branch (tc entry468 (tc entry469 (ce (by decide))))

private lemma entry471 : certified 464356828632081 451486946764800 [47] := branch (tc (fun _=>quick 1974511704336029 0 (by decide)) (ce (by decide)))

private lemma entry472 : certified 16012304435589 15049564892160 [29, 47] := branch (tc entry471 (ce (by decide)))

private lemma entry473 : certified 8822779744009539 8578314348606720 [47] := branch (tc (fun _=>quick 37587867256562831 0 (by decide)) (ce (by decide)))

private lemma entry474 : certified 304233784276191 285943811620224 [29, 47] := branch (tc entry473 (ce (by decide)))

private lemma entry475 : certified 2334495471 2078669184 [19, 29, 47] := branch (tc entry467 (tc entry470 (tc entry472 (tc entry474 (ce (by decide))))))

private lemma entry476 : certified 21867219076857 21202439731200 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide))))

private lemma entry477 : certified 634149353228853 615577500195840 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry478 : certified 754042037133 706747991040 [29, 47] := branch (tc entry476 (tc entry477 (ce (by decide))))

private lemma entry479 : certified 415477162460283 403906476879360 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry480 : certified 14326798705527 13463549229312 [29, 47] := branch (tc entry479 (ce (by decide)))

private lemma entry481 : certified 7894066086745377 7675283182694400 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry482 : certified 272209175405013 255842772756480 [29, 47] := branch (tc entry481 (ce (by decide)))

private lemma entry483 : certified 39686423007 35337399552 [19, 29, 47] := branch (tc entry478 (tc entry480 (tc entry482 (ce (by decide)))))

private lemma entry484 : certified 371742724306569 360441489484800 [47] := branch (tc (fun _=>quick 2435939759879621 0 (by decide)) (ce (by decide)))

private lemma entry485 : certified 12818714631261 12014716316160 [29, 47] := branch (tc entry484 (ce (by decide)))

private lemma entry486 : certified 7063111761824811 6866410374685440 [47] := branch (tc (fun _=>quick 22346579591814599 0 (by decide)) (ce (by decide)))

private lemma entry487 : certified 243555577993959 228880345822848 [29, 47] := branch (tc entry486 (ce (by decide)))

private lemma entry488 : certified 674669191119 600735815808 [19, 29, 47] := branch (tc entry485 (tc entry487 (ce (by decide))))

private lemma entry489 : certified 6319626313211673 6127505335296000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry490 : certified 217918148731437 204250177843200 [29, 47] := branch (tc entry489 (ce (by decide)))

private lemma entry491 : certified 11469376249023 10212508892160 [19, 29, 47] := branch (tc entry490 (ce (by decide)))

private lemma entry492 : certified 27951 23424 [17, 19, 29, 47] := branch (tc entry427 (tc entry448 (tc entry463 (tc entry475 (tc entry483 (tc entry488 (tc entry491 (ce (by decide)))))))))

private lemma entry493 : certified 2879987187 2782944000 [47] := branch (tc (fun _=>quick 11414711327 0 (by decide)) (tc (fun _=>quick 1033544052241 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry494 : certified 83519628423 80798140800 [47] := branch (tc (fun _=>quick 531187398763 0 (by decide)) (tc (fun _=>quick 8817153133829 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry495 : certified 2422069224267 2343238848000 [47] := branch (tc (fun _=>quick 34644588919847 0 (by decide)) (tc (fun _=>quick 1576473841259401 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry496 : certified 70240007503743 67954019356800 [47] := branch (tc (fun _=>quick 674878823053843 0 (by decide)) (tc (fun _=>quick 32427944413688669 0 (by decide)) (ce (by decide))))

private lemma entry497 : certified 2036960217608547 1970666654112000 [47] := branch (tc (fun _=>quick 19611047056835567 0 (by decide)) (ce (by decide)))

private lemma entry498 : certified 99309903 92764800 [29, 47] := branch (tc entry493 (tc entry494 (tc entry495 (tc entry496 (tc entry497 (ce (by decide)))))))

private lemma entry499 : certified 54719756553 53015083200 [47] := branch (tc (fun _=>quick 151407044933 0 (by decide)) (tc (fun _=>quick 22401906081739 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry500 : certified 1586872940037 1539204582240 [47] := branch (tc (fun _=>quick 22532365711177 0 (by decide)) (tc (fun _=>quick 796455591601031 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry501 : certified 46019315261073 44638700054400 [47] := branch (tc (fun _=>quick 518618560925213 0 (by decide)) (tc (fun _=>quick 26767661201988979 0 (by decide)) (ce (by decide))))

private lemma entry502 : certified 1334560142571117 1294524068747040 [47] := branch (tc (fun _=>quick 14696420787918337 0 (by decide)) (ce (by decide)))

private lemma entry503 : certified 1886888157 1767169440 [29, 47] := branch (tc entry499 (tc entry500 (tc entry501 (tc entry502 (ce (by decide))))))

private lemma entry504 : certified 1039675374507 1007425728000 [47] := branch (tc (fun _=>quick 14069979764807 0 (by decide)) (tc (fun _=>quick 726238909087081 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry505 : certified 30150585860703 29248926969600 [47] := branch (tc (fun _=>quick 151742618031283 0 (by decide)) (tc (fun _=>quick 13926340121465789 0 (by decide)) (ce (by decide))))

private lemma entry506 : certified 874366989960387 848252462976000 [47] := branch (tc (fun _=>quick 12902579216314127 0 (by decide)) (ce (by decide)))

private lemma entry507 : certified 35850874983 33580857600 [29, 47] := branch (tc entry504 (tc entry505 (tc entry506 (ce (by decide)))))

private lemma entry508 : certified 19753832115633 19141227979200 [47] := branch (tc (fun _=>quick 163675510326653 0 (by decide)) (tc (fun _=>quick 9812343646582099 0 (by decide)) (ce (by decide))))

private lemma entry509 : certified 572861131353357 555733652329440 [47] := branch (tc (fun _=>quick 5484171450522337 0 (by decide)) (ce (by decide)))

private lemma entry510 : certified 681166624677 638040932640 [29, 47] := branch (tc entry508 (tc entry509 (ce (by decide))))

private lemma entry511 : certified 375322810197027 363683470752000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry512 : certified 12942165868863 12122782358400 [29, 47] := branch (tc entry511 (ce (by decide)))

private lemma entry513 : certified 7131133393743513 6909986083435200 [47] := branch (tc (fun _=>quick 7110960514480373 0 (by decide)) (ce (by decide)))

private lemma entry514 : certified 245901151508397 230332869447840 [29, 47] := branch (tc entry513 (ce (by decide)))

private lemma entry515 : certified 5226837 4638240 [19, 29, 47] := branch (tc entry498 (tc entry503 (tc entry507 (tc entry510 (tc entry512 (tc entry514 (ce (by decide))))))))

private lemma entry516 : certified 48959782179 47464656000 [47] := branch (tc (fun _=>quick 493234352431 0 (by decide)) (tc (fun _=>quick 21805187171073 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))))

private lemma entry517 : certified 1419833683191 1378057179200 [47] := branch (tc (fun _=>quick 21877373694139 0 (by decide)) (tc (fun _=>quick 343191228539637 114397076179879 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry518 : certified 41175176812539 39965240352000 [47] := branch (tc (fun _=>quick 6326197239991 0 (by decide)) (tc (fun _=>quick 6522121695682553 0 (by decide)) (ce (by decide))))

private lemma entry519 : certified 1194080127563631 1158993552363200 [47] := branch (tc (fun _=>quick 2857347766058979 0 (by decide)) (ce (by decide)))

private lemma entry520 : certified 1688268351 1582155200 [29, 47] := branch (tc entry516 (tc entry517 (tc entry518 (tc entry519 (ce (by decide))))))

private lemma entry521 : certified 930235861401 904201696800 [47] := branch (tc (fun _=>quick 9910599221749 0 (by decide)) (tc (fun _=>quick 11484527522267 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry522 : certified 26976839980629 26251989263760 [47] := branch (tc (fun _=>quick 156654313994681 0 (by decide)) (tc (fun _=>quick 7687346183309383 0 (by decide)) (ce (by decide))))

private lemma entry523 : certified 782328359438241 761337828705600 [47] := branch (tc (fun _=>quick 5928650505542989 0 (by decide)) (ce (by decide)))

private lemma entry524 : certified 32077098669 30140056560 [29, 47] := branch (tc entry521 (tc entry522 (tc entry523 (ce (by decide)))))

private lemma entry525 : certified 17674481366619 17182205472000 [47] := branch (tc (fun _=>quick 78155801094871 0 (by decide)) (tc (fun _=>quick 5209455322373593 0 (by decide)) (ce (by decide))))

private lemma entry526 : certified 512559959631951 498856698870400 [47] := branch (tc (fun _=>quick 4321708993440899 0 (by decide)) (ce (by decide)))

private lemma entry527 : certified 609464874711 572740182400 [29, 47] := branch (tc entry525 (tc entry526 (ce (by decide))))

private lemma entry528 : certified 335815145965761 326464277200800 [47] := branch (tc (fun _=>quick 1011477341505709 0 (by decide)) (ce (by decide)))

private lemma entry529 : certified 11579832619509 10882142573360 [29, 47] := branch (tc entry528 (ce (by decide)))

private lemma entry530 : certified 6380487773349459 6202823640048000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry531 : certified 220016819770671 206760788001600 [29, 47] := branch (tc entry530 (ce (by decide)))

private lemma entry532 : certified 88856229 79107760 [19, 29, 47] := branch (tc entry520 (tc entry524 (tc entry527 (tc entry529 (tc entry531 (ce (by decide)))))))

private lemma entry533 : certified 832316297043 807053760000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (ce (by decide)))))

private lemma entry534 : certified 24137172614247 23431460832000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry535 : certified 699978005813163 679539265920000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry536 : certified 28700561967 26901792000 [29, 47] := branch (tc entry533 (tc entry534 (tc entry535 (ce (by decide)))))

private lemma entry537 : certified 15814009643817 15374374128000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry538 : certified 458606279670693 446369328849600 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry539 : certified 545310677373 512479137600 [29, 47] := branch (tc entry537 (tc entry538 (ce (by decide))))

private lemma entry540 : certified 300466183232523 292153461120000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry541 : certified 8713519313743167 8482188821184000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry542 : certified 10360902870087 9738448704000 [29, 47] := branch (tc entry540 (tc entry541 (ce (by decide))))

private lemma entry543 : certified 5708857481417937 5550956113968000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry544 : certified 196857154531653 185031870465600 [29, 47] := branch (tc entry543 (ce (by decide)))

private lemma entry545 : certified 1510555893 1345089600 [19, 29, 47] := branch (tc entry536 (tc entry539 (tc entry542 (tc entry544 (ce (by decide))))))

private lemma entry546 : certified 14149377049731 13720068528000 [47] := branch (tc (fun _=>quick 35290823270479 0 (by decide)) (tc (fun _=>quick 8310052513119457 0 (by decide)) (ce (by decide))))

private lemma entry547 : certified 410331934442199 398339322929600 [47] := branch (tc (fun _=>quick 5550054203087451 0 (by decide)) (ce (by decide)))

private lemma entry548 : certified 487909553439 457335617600 [29, 47] := branch (tc entry546 (tc entry547 (ce (by decide))))

private lemma entry549 : certified 268838163944889 261367305458400 [47] := branch (tc (fun _=>quick 3933595786553941 0 (by decide)) (ce (by decide)))

private lemma entry550 : certified 7796306754401781 7588364101808880 [47] := branch (tc (fun _=>quick 47371623040726169 0 (by decide)) (ce (by decide)))

private lemma entry551 : certified 9270281515341 8712243515280 [29, 47] := branch (tc entry549 (tc entry550 (ce (by decide))))

private lemma entry552 : certified 5107925114952891 4966664807136000 [47] := branch (tc (fun _=>quick 23110013961864439 0 (by decide)) (ce (by decide)))

private lemma entry553 : certified 176135348791479 165555493571200 [29, 47] := branch (tc entry552 (ce (by decide)))

private lemma entry554 : certified 25679450181 22866780880 [19, 29, 47] := branch (tc entry548 (tc entry551 (tc entry553 (ce (by decide)))))

private lemma entry555 : certified 240539409845427 233241319584000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry556 : certified 6975642885517383 6771772978588800 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry557 : certified 8294462408463 7774710652800 [29, 47] := branch (tc entry555 (tc entry556 (ce (by decide))))

private lemma entry558 : certified 4570248787063113 4443247138075200 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry559 : certified 157594785760797 148108237935840 [29, 47] := branch (tc entry558 (ce (by decide)))

private lemma entry560 : certified 436550653077 388735532640 [19, 29, 47] := branch (tc entry557 (tc entry559 (ce (by decide))))

private lemma entry561 : certified 4089169967372259 3965102587536000 [47] := branch (tc (fun _=>quick 23724812602489711 0 (by decide)) (ce (by decide)))

private lemma entry562 : certified 141005860943871 132170086251200 [29, 47] := branch (tc entry561 (ce (by decide)))

private lemma entry563 : certified 7421361102309 6608504312560 [19, 29, 47] := branch (tc entry562 (ce (by decide)))

private lemma entry564 : certified 307461 257680 [17, 19, 29, 47] := branch (tc entry515 (tc entry532 (tc entry545 (tc entry554 (tc entry560 (tc entry563 (ce (by decide))))))))

private lemma entry565 : certified 31679859057 30612556800 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (tc (fun _=>quick 4389 0 (by decide)) (ce (by decide))))))

private lemma entry566 : certified 918715912653 888784565760 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (ce (by decide)))))

private lemma entry567 : certified 26642761466937 25775772825600 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry568 : certified 772640082541173 747498432360960 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry569 : certified 1092408933 1020418560 [29, 47] := branch (tc entry565 (tc entry566 (tc entry567 (tc entry568 (ce (by decide))))))

private lemma entry570 : certified 601917322083 583169207040 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (ce (by decide)))))

private lemma entry571 : certified 17455602340407 16931345977728 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry572 : certified 506212467871803 491028472327680 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry573 : certified 20755769727 19438973568 [29, 47] := branch (tc entry570 (tc entry571 (tc entry572 (ce (by decide)))))

private lemma entry574 : certified 11436429119577 11081745561600 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry575 : certified 331656444467733 321740012805120 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry576 : certified 394359624813 369391518720 [29, 47] := branch (tc entry574 (tc entry575 (ce (by decide))))

private lemma entry577 : certified 217292153271963 210554696298240 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry578 : certified 6301472444886927 6113104682525568 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry579 : certified 7492832871447 7018489876608 [29, 47] := branch (tc entry577 (tc entry578 (ce (by decide))))

private lemma entry580 : certified 4128550912167297 4000540760294400 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry581 : certified 142363824557493 133351358676480 [29, 47] := branch (tc entry580 (ce (by decide)))

private lemma entry582 : certified 57495207 51020928 [19, 29, 47] := branch (tc entry569 (tc entry573 (tc entry576 (tc entry579 (tc entry581 (ce (by decide)))))))

private lemma entry583 : certified 538557603969 522114163200 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 6783 0 (by decide)) (ce (by decide)))))

private lemma entry584 : certified 15618170515101 15158714538240 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry585 : certified 452926944937929 439620125414400 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry586 : certified 18570951861 17403805440 [29, 47] := branch (tc entry583 (tc entry584 (tc entry585 (ce (by decide)))))

private lemma entry587 : certified 10232594475411 9946274808960 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry588 : certified 296745239786919 288773511953472 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry589 : certified 8605611953820651 8374763389144320 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry590 : certified 352848085359 331542493632 [29, 47] := branch (tc entry587 (tc entry588 (tc entry589 (ce (by decide)))))

private lemma entry591 : certified 194419295032809 189005327078400 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry592 : certified 5638159555951461 5487454662842880 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry593 : certified 6704113621821 6300177569280 [29, 47] := branch (tc entry591 (tc entry592 (ce (by decide))))

private lemma entry594 : certified 3693966605623371 3591127320197760 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry595 : certified 127378158814599 119704244006592 [29, 47] := branch (tc entry594 (ce (by decide)))

private lemma entry596 : certified 977418519 870190272 [19, 29, 47] := branch (tc entry586 (tc entry590 (tc entry593 (tc entry595 (ce (by decide))))))

private lemma entry597 : certified 9155479267473 8877641472000 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (tc (fun _=>quick 11571 0 (by decide)) (ce (by decide))))

private lemma entry598 : certified 265508898756717 257747524070400 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (ce (by decide)))

private lemma entry599 : certified 7699758063944793 7474974119424000 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (ce (by decide)))

private lemma entry600 : certified 315706181637 295921382400 [29, 47] := branch (tc entry597 (tc entry598 (tc entry599 (ce (by decide)))))

private lemma entry601 : certified 173954106081987 169119070041600 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (tc (fun _=>quick 11571 0 (by decide)) (ce (by decide))))

private lemma entry602 : certified 5044669076377623 4910090333541120 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (ce (by decide)))

private lemma entry603 : certified 5998417451103 5637302334720 [29, 47] := branch (tc entry601 (tc entry602 (ce (by decide))))

private lemma entry604 : certified 3305128015557753 3213706212864000 [47] := branch (tc (fun _=>quick 11571 0 (by decide)) (ce (by decide)))

private lemma entry605 : certified 113969931570957 107123540428800 [29, 47] := branch (tc entry604 (ce (by decide)))

private lemma entry606 : certified 16616114823 14796069120 [19, 29, 47] := branch (tc entry600 (tc entry603 (tc entry605 (ce (by decide)))))

private lemma entry607 : certified 155643147547041 150921605721600 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry608 : certified 4513651278864189 4381757286117120 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry609 : certified 5367005087829 5030720190720 [29, 47] := branch (tc entry607 (tc entry608 (ce (by decide))))

private lemma entry610 : certified 2957219803393779 2875056588996480 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry611 : certified 101973096668751 95835219633216 [29, 47] := branch (tc entry610 (ce (by decide)))

private lemma entry612 : certified 282473951991 251536009536 [19, 29, 47] := branch (tc entry609 (tc entry611 (ce (by decide))))

private lemma entry613 : certified 2645933508299697 2565668997964800 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry614 : certified 91239086493093 85522299932160 [29, 47] := branch (tc entry613 (ce (by decide)))

private lemma entry615 : certified 4802057183847 4276114996608 [19, 29, 47] := branch (tc entry614 (ce (by decide)))

private lemma entry616 : certified 3382071 2834496 [17, 19, 29, 47] := branch (tc entry582 (tc entry596 (tc entry606 (tc entry612 (tc entry615 (ce (by decide)))))))

private lemma entry617 : certified 348478449627 336738297600 [47] := branch (tc (fun _=>quick 3091628460887 0 (by decide)) (tc (fun _=>quick 181254865586521 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry618 : certified 10105875039183 9776635240320 [47] := branch (tc (fun _=>quick 83586741241603 0 (by decide)) (tc (fun _=>quick 5766665016839789 0 (by decide)) (ce (by decide))))

private lemma entry619 : certified 293070376136307 283533646579200 [47] := branch (tc (fun _=>quick 3689880239061407 0 (by decide)) (ce (by decide)))

private lemma entry620 : certified 8499040907952903 8222486975406720 [47] := branch (tc (fun _=>quick 101364870714686443 0 (by decide)) (ce (by decide)))

private lemma entry621 : certified 12016498263 11224609920 [29, 47] := branch (tc entry617 (tc entry618 (tc entry619 (tc entry620 (ce (by decide))))))

private lemma entry622 : certified 6621090542913 6414864569280 [47] := branch (tc (fun _=>quick 8655611614253 0 (by decide)) (tc (fun _=>quick 4418979453834979 0 (by decide)) (ce (by decide))))

private lemma entry623 : certified 192011625744477 186244901328096 [47] := branch (tc (fun _=>quick 2302217319495505 0 (by decide)) (ce (by decide)))

private lemma entry624 : certified 5568337146589833 5401315967333760 [47] := branch (tc (fun _=>quick 40891728483676613 0 (by decide)) (ce (by decide)))

private lemma entry625 : certified 228313466997 213828818976 [29, 47] := branch (tc entry622 (tc entry623 (tc entry624 (ce (by decide)))))

private lemma entry626 : certified 125800720315347 121899263731200 [47] := branch (tc (fun _=>quick 623442676747967 0 (by decide)) (tc (fun _=>quick 62616749734734961 0 (by decide)) (ce (by decide))))

private lemma entry627 : certified 3648220889145063 3539141956995840 [47] := branch (tc (fun _=>quick 49857279774960523 0 (by decide)) (ce (by decide)))

private lemma entry628 : certified 4337955872943 4063308791040 [29, 47] := branch (tc entry626 (tc entry627 (ce (by decide))))

private lemma entry629 : certified 2390213685991593 2316102847807680 [47] := branch (tc (fun _=>quick 4461212044220453 0 (by decide)) (ce (by decide)))

private lemma entry630 : certified 82421161585917 77203428260256 [29, 47] := branch (tc entry629 (ce (by decide)))

private lemma entry631 : certified 632447277 561230496 [19, 29, 47] := branch (tc entry621 (tc entry625 (tc entry628 (tc entry630 (ce (by decide))))))

private lemma entry632 : certified 5924133643659 5743258742400 [47] := branch (tc (fun _=>quick 30642370555111 0 (by decide)) (tc (fun _=>quick 2109405499747913 0 (by decide)) (ce (by decide))))

private lemma entry633 : certified 171799875666111 166745945487680 [47] := branch (tc (fun _=>quick 1525726793403859 0 (by decide)) (tc (fun _=>quick 331615644339637277 361435614090341599 (by decide)) (ce (by decide))))

private lemma entry634 : certified 4982196394317219 4835823861100800 [47] := branch (tc (fun _=>quick 54877891252625071 0 (by decide)) (ce (by decide)))

private lemma entry635 : certified 204280470471 191441958080 [29, 47] := branch (tc entry632 (tc entry633 (tc entry634 (ce (by decide)))))

private lemma entry636 : certified 112558539229521 109409079042720 [47] := branch (tc (fun _=>quick 990662367141469 0 (by decide)) (tc (fun _=>quick 61990069912135667 0 (by decide)) (ce (by decide))))

private lemma entry637 : certified 3264197637656109 3176510261540304 [47] := branch (tc (fun _=>quick 21676534181551937 0 (by decide)) (ce (by decide)))

private lemma entry638 : certified 3881328938949 3646969301424 [29, 47] := branch (tc entry636 (tc entry637 (ce (by decide))))

private lemma entry639 : certified 2138612245360899 2079059664748800 [47] := branch (tc (fun _=>quick 17755886336422351 0 (by decide)) (ce (by decide)))

private lemma entry640 : certified 73745249840031 69301988824960 [29, 47] := branch (tc entry639 (ce (by decide)))

private lemma entry641 : certified 10751603709 9572097904 [19, 29, 47] := branch (tc entry635 (tc entry638 (tc entry640 (ce (by decide)))))

private lemma entry642 : certified 100710271942203 97654106304000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (ce (by decide))))

private lemma entry643 : certified 2920597886323887 2835224219692800 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry644 : certified 3472767998007 3255136876800 [29, 47] := branch (tc entry642 (tc entry643 (ce (by decide))))

private lemma entry645 : certified 1913495166901857 1860310725091200 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry646 : certified 65982591962133 62010357503040 [29, 47] := branch (tc entry645 (ce (by decide)))

private lemma entry647 : certified 182777263053 162756843840 [19, 29, 47] := branch (tc entry644 (tc entry646 (ce (by decide))))

private lemma entry648 : certified 1712074623017451 1660138514851200 [47] := branch (tc (fun _=>quick 18269883923496199 0 (by decide)) (ce (by decide)))

private lemma entry649 : certified 59037055966119 55337950495040 [29, 47] := branch (tc entry648 (ce (by decide)))

private lemma entry650 : certified 3107213471901 2766897524752 [19, 29, 47] := branch (tc entry649 (ce (by decide)))

private lemma entry651 : certified 37202781 31179472 [17, 19, 29, 47] := branch (tc entry631 (tc entry641 (tc entry647 (tc entry650 (ce (by decide))))))

private lemma entry652 : certified 3833262945897 3704121446400 [47] := branch (tc (fun _=>quick 53516307420517 0 (by decide)) (tc (fun _=>quick 2631248764336811 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry653 : certified 111164625431013 107542992660480 [47] := branch (tc (fun _=>quick 1159711177947113 0 (by decide)) (tc (fun _=>quick 13044241264171879 0 (by decide)) (ce (by decide))))

private lemma entry654 : certified 3223774137499377 3118870257868800 [47] := branch (tc (fun _=>quick 38686630346040637 0 (by decide)) (ce (by decide)))

private lemma entry655 : certified 132181480893 123470714880 [29, 47] := branch (tc entry652 (tc entry653 (tc entry654 (ce (by decide)))))

private lemma entry656 : certified 72831995972043 70563513553920 [47] := branch (tc (fun _=>quick 797448174891943 0 (by decide)) (tc (fun _=>quick 35618011146974729 0 (by decide)) (ce (by decide))))

private lemma entry657 : certified 2112127883189247 2048694010182144 [47] := branch (tc (fun _=>quick 6762663920418707 0 (by decide)) (ce (by decide)))

private lemma entry658 : certified 2511448136967 2352117118464 [29, 47] := branch (tc entry656 (tc entry657 (ce (by decide))))

private lemma entry659 : certified 1383807923468817 1340891963596800 [47] := branch (tc (fun _=>quick 10032181451274397 0 (by decide)) (ce (by decide)))

private lemma entry660 : certified 47717514602373 44696398786560 [29, 47] := branch (tc entry659 (ce (by decide)))

private lemma entry661 : certified 6956920047 6173535744 [19, 29, 47] := branch (tc entry655 (tc entry658 (tc entry660 (ce (by decide)))))

private lemma entry662 : certified 65165470080249 63175849113600 [47] := branch (tc (fun _=>quick 852045497799701 0 (by decide)) (tc (fun _=>quick 7540535228805883 0 (by decide)) (ce (by decide))))

private lemma entry663 : certified 1889798632327221 1834205485931520 [47] := branch (tc (fun _=>quick 24129732845458009 0 (by decide)) (ce (by decide)))

private lemma entry664 : certified 2247085175181 2105861637120 [29, 47] := branch (tc entry662 (tc entry663 (ce (by decide))))

private lemma entry665 : certified 1238143931524731 1203499925614080 [47] := branch (tc (fun _=>quick 14624500457426999 0 (by decide)) (ce (by decide)))

private lemma entry666 : certified 42694618328439 40116664187136 [29, 47] := branch (tc entry665 (ce (by decide)))

private lemma entry667 : certified 118267640799 105293081856 [19, 29, 47] := branch (tc entry664 (tc entry666 (ce (by decide))))

private lemma entry668 : certified 1107812991364233 1074195219456000 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (ce (by decide)))

private lemma entry669 : certified 38200447978077 35806507315200 [29, 47] := branch (tc entry668 (ce (by decide)))

private lemma entry670 : certified 2010549893583 1790325365760 [19, 29, 47] := branch (tc entry669 (ce (by decide)))

private lemma entry671 : certified 409230591 342974208 [17, 19, 29, 47] := branch (tc entry661 (tc entry667 (tc entry670 (ce (by decide)))))

private lemma entry672 : certified 42165892404867 40745336083200 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide))))

private lemma entry673 : certified 1222810879741143 1182972924282240 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry674 : certified 1453996289823 1358177869440 [29, 47] := branch (tc entry672 (tc entry673 (ce (by decide))))

private lemma entry675 : certified 801151955692473 776198652384960 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry676 : certified 27625929506637 25873288412832 [29, 47] := branch (tc entry675 (ce (by decide)))

private lemma entry677 : certified 76526120517 67908893472 [19, 29, 47] := branch (tc entry674 (tc entry676 (ce (by decide))))

private lemma entry678 : certified 716820170882739 694934343196800 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry679 : certified 24717936926991 23164478106560 [29, 47] := branch (tc entry678 (ce (by decide)))

private lemma entry680 : certified 1300944048789 1158223905328 [19, 29, 47] := branch (tc entry679 (ce (by decide)))

private lemma entry681 : certified 4501536501 3772716304 [17, 19, 29, 47] := branch (tc entry677 (tc entry680 (ce (by decide))))

private lemma entry682 : certified 463824816453537 448198697088000 [47] := branch (tc (fun _=>quick 1372324172806477 0 (by decide)) (ce (by decide)))

private lemma entry683 : certified 15993959188053 14939956569600 [29, 47] := branch (tc entry682 (ce (by decide)))

private lemma entry684 : certified 8812671512617203 8538185179526400 [47] := branch (tc (fun _=>quick 85692332374916383 0 (by decide)) (ce (by decide)))

private lemma entry685 : certified 303885224573007 284606172650880 [29, 47] := branch (tc entry684 (ce (by decide)))

private lemma entry686 : certified 841787325687 746997828480 [19, 29, 47] := branch (tc entry683 (tc entry685 (ce (by decide))))

private lemma entry687 : certified 7885021879710129 7644277778112000 [47] := branch (tc (fun _=>quick 14680870744064381 0 (by decide)) (ce (by decide)))

private lemma entry688 : certified 271897306196901 254809259270400 [29, 47] := branch (tc entry687 (ce (by decide)))

private lemma entry689 : certified 14310384536679 12740462963520 [19, 29, 47] := branch (tc entry688 (ce (by decide)))

private lemma entry690 : certified 49516901511 41499879360 [17, 19, 29, 47] := branch (tc entry686 (tc entry689 (ce (by decide))))

private lemma entry691 : certified 5102072980988907 4930185668140800 [47] := branch (tc (fun _=>quick 60384829706771207 0 (by decide)) (ce (by decide)))

private lemma entry692 : certified 175933551068583 164339522271360 [29, 47] := branch (tc entry691 (ce (by decide)))

private lemma entry693 : certified 9259660582557 8216976113568 [19, 29, 47] := branch (tc entry692 (ce (by decide)))

private lemma entry694 : certified 544685916621 456498672976 [17, 19, 29, 47] := branch (tc entry693 (ce (by decide)))

private lemma entry695 : certified 21 16 [11, 17, 19, 29, 47] := branch (tc entry265 (tc entry383 (tc entry492 (tc entry564 (tc entry616 (tc entry651 (tc entry671 (tc entry681 (tc entry690 (tc entry694 (ce (by decide))))))))))))

private lemma entry696 : certified 15146439 14774400 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 969 0 (by decide)) (tc (fun _=>quick 627 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 57 0 (by decide)) (ce (by decide))))))))

private lemma entry697 : certified 439246731 428950080 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 969 0 (by decide)) (tc (fun _=>quick 627 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))))))

private lemma entry698 : certified 12738155199 12440044800 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 969 0 (by decide)) (tc (fun _=>quick 627 0 (by decide)) (ce (by decide))))))

private lemma entry699 : certified 369406500771 360761791680 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 969 0 (by decide)) (ce (by decide)))))

private lemma entry700 : certified 10712788522359 10462092451200 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 57 0 (by decide)) (ce (by decide))))

private lemma entry701 : certified 310670867148411 303400681577280 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))

private lemma entry702 : certified 522291 492480 [29, 47] := branch (tc entry696 (tc entry697 (tc entry698 (tc entry699 (tc entry700 (tc entry701 (ce (by decide))))))))

private lemma entry703 : certified 287782341 281452320 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 969 0 (by decide)) (tc (fun _=>quick 627 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))))))

private lemma entry704 : certified 8345687889 8171499024 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry705 : certified 242024948781 236982853440 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry706 : certified 7018723514649 6872512131504 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry707 : certified 203542981924821 199302861195360 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry708 : certified 5902746475819809 5779782984047184 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry709 : certified 9923529 9381744 [29, 47] := branch (tc entry703 (tc entry704 (tc entry705 (tc entry706 (tc entry707 (tc entry708 (ce (by decide))))))))

private lemma entry710 : certified 5467864479 5348332800 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 969 0 (by decide)) (tc (fun _=>quick 627 0 (by decide)) (ce (by decide))))))

private lemma entry711 : certified 158568069891 155279928960 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry712 : certified 4598474026839 4503296217600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry713 : certified 133355746778331 130595768588160 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry714 : certified 3867316656571599 3787277467334400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry715 : certified 188547051 178277760 [29, 47] := branch (tc entry710 (tc entry711 (tc entry712 (tc entry713 (tc entry714 (ce (by decide)))))))

private lemma entry716 : certified 103889425101 101619061920 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 969 0 (by decide)) (ce (by decide)))))

private lemma entry717 : certified 3012793327929 2950340097744 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry718 : certified 87371006509941 85563250136640 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry719 : certified 2533759188788289 2481337641264624 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry720 : certified 3582393969 3387302064 [29, 47] := branch (tc entry716 (tc entry717 (tc entry718 (tc entry719 (ce (by decide))))))

private lemma entry721 : certified 1973899076919 1930762915200 [47] := branch (tc (fun _=>quick 2793 0 (by decide)) (tc (fun _=>quick 2793 0 (by decide)) (tc (fun _=>quick 47481 0 (by decide)) (ce (by decide)))))

private lemma entry722 : certified 57243073230651 56056483304640 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry723 : certified 1660049123688879 1625702374598400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry724 : certified 68065485411 64358763840 [29, 47] := branch (tc entry721 (tc entry722 (tc entry723 (ce (by decide)))))

private lemma entry725 : certified 37504082461461 36684496127520 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 57 0 (by decide)) (ce (by decide))))

private lemma entry726 : certified 1087618391382369 1065073204235664 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry727 : certified 1293244222809 1222816537584 [29, 47] := branch (tc entry725 (tc entry726 (ce (by decide))))

private lemma entry728 : certified 712577566767759 697005427161600 [47] := branch (tc (fun _=>quick 969 0 (by decide)) (ce (by decide)))

private lemma entry729 : certified 24571640233371 23233514238720 [29, 47] := branch (tc entry728 (ce (by decide)))

private lemma entry730 : certified 27489 24624 [19, 29, 47] := branch (tc entry702 (tc entry709 (tc entry715 (tc entry720 (tc entry724 (tc entry727 (tc entry729 (ce (by decide)))))))))

private lemma entry731 : certified 257489463 251985600 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 969 0 (by decide)) (tc (fun _=>quick 627 0 (by decide)) (tc (fun _=>quick 399 0 (by decide)) (ce (by decide)))))))

private lemma entry732 : certified 7467194427 7315981920 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry733 : certified 216548638383 212171875200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry734 : certified 6279910513107 6152992780320 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry735 : certified 182117404880103 178436799028800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry736 : certified 5281404741522987 5174667180234720 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry737 : certified 8878947 8399520 [29, 47] := branch (tc entry731 (tc entry732 (tc entry733 (tc entry734 (tc entry735 (tc entry736 (ce (by decide))))))))

private lemma entry738 : certified 4892299797 4800325680 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry739 : certified 141876694113 139369455576 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry740 : certified 4114424129277 4041874222560 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry741 : certified 119318299749033 117214512465096 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry742 : certified 3460230692721957 3399221021498640 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry743 : certified 168699993 160010856 [29, 47] := branch (tc entry738 (tc entry739 (tc entry740 (tc entry741 (tc entry742 (ce (by decide)))))))

private lemma entry744 : certified 92953696143 91218787200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry745 : certified 2695657188147 2648385455040 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry746 : certified 78174058456263 76806218822400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry747 : certified 2267047695231627 2227383386475840 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry748 : certified 3205299867 3040626240 [29, 47] := branch (tc entry744 (tc entry745 (tc entry746 (tc entry747 (ce (by decide))))))

private lemma entry749 : certified 1766120226717 1733169556080 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry750 : certified 51217486574793 50319689444856 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry751 : certified 1485307110668997 1459328766219360 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry752 : certified 60900697473 57772318536 [29, 47] := branch (tc entry749 (tc entry750 (tc entry751 (ce (by decide)))))

private lemma entry753 : certified 33556284307623 32930234164800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry754 : certified 973132244921067 956074465251360 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry755 : certified 1157113251987 1097674472160 [29, 47] := branch (tc entry753 (tc entry754 (ce (by decide))))

private lemma entry756 : certified 637569401844837 625674461730480 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry757 : certified 21985151787753 20855815391016 [29, 47] := branch (tc entry756 (ce (by decide)))

private lemma entry758 : certified 467313 419976 [19, 29, 47] := branch (tc entry737 (tc entry743 (tc entry748 (tc entry752 (tc entry755 (tc entry757 (ce (by decide))))))))

private lemma entry759 : certified 4377320871 4284576000 [47] := branch (tc (fun _=>quick 1653 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry760 : certified 126942305259 124395523200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry761 : certified 3681326852511 3607612992000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry762 : certified 106758478722819 104620919587200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry763 : certified 3095995882961751 3034006810848000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry764 : certified 150942099 142819200 [29, 47] := branch (tc entry759 (tc entry760 (tc entry761 (tc entry762 (tc entry763 (ce (by decide)))))))

private lemma entry765 : certified 83169096549 81621172800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry766 : certified 2411903799921 2369734716960 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry767 : certified 69945210197709 68725027497600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry768 : certified 2028411095733561 1993028518136160 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry769 : certified 2867899881 2720705760 [29, 47] := branch (tc entry765 (tc entry766 (tc entry767 (tc entry768 (ce (by decide))))))

private lemma entry770 : certified 1580212834431 1551016512000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry771 : certified 45826172198499 45031179398400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry772 : certified 1328958993756471 1305955903104000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry773 : certified 54490097739 51700550400 [29, 47] := branch (tc entry770 (tc entry771 (tc entry772 (ce (by decide)))))

private lemma entry774 : certified 30024043854189 29469527956800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry775 : certified 870697271771481 855598628345760 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry776 : certified 1035311857041 982317598560 [29, 47] := branch (tc entry774 (tc entry775 (ce (by decide))))

private lemma entry777 : certified 570456833229591 559921245408000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry778 : certified 19670925283779 18664041513600 [29, 47] := branch (tc entry777 (ce (by decide)))

private lemma entry779 : certified 7944321 7140960 [19, 29, 47] := branch (tc entry764 (tc entry769 (tc entry773 (tc entry776 (tc entry778 (ce (by decide)))))))

private lemma entry780 : certified 74414454807 72838612800 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry781 : certified 2158019189403 2114747724960 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry782 : certified 62582556492687 61330111977600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry783 : certified 1814894138287923 1778575675304160 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry784 : certified 2566015683 2427953760 [29, 47] := branch (tc entry780 (tc entry781 (tc entry782 (tc entry783 (ce (by decide))))))

private lemma entry785 : certified 1413874641333 1387575573840 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry786 : certified 41002364598657 40285944160488 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry787 : certified 1189068573361053 1168338633173280 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry788 : certified 48754297977 46252519128 [29, 47] := branch (tc entry785 (tc entry786 (tc entry787 (ce (by decide)))))

private lemma entry789 : certified 26863618185327 26367577833600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry790 : certified 779044927374483 765538676435520 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry791 : certified 926331661563 878919261120 [29, 47] := branch (tc entry789 (tc entry790 (ce (by decide))))

private lemma entry792 : certified 510408745521213 500987620769040 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry793 : certified 17600301569697 16699587358968 [29, 47] := branch (tc entry792 (ce (by decide)))

private lemma entry794 : certified 135053457 121397688 [19, 29, 47] := branch (tc entry784 (tc entry788 (tc entry791 (tc entry793 (ce (by decide))))))

private lemma entry795 : certified 1265045731719 1238257238400 [47] := branch (tc (fun _=>quick 399 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry796 : certified 36686326219851 35950735154880 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry797 : certified 1063903460375679 1042612594732800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry798 : certified 43622266611 41275241280 [29, 47] := branch (tc entry795 (tc entry796 (tc entry797 (ce (by decide)))))

private lemma entry799 : certified 24035868902661 23588800391520 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry800 : certified 697040198177169 684861504700464 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry801 : certified 828823065609 786293346384 [29, 47] := branch (tc entry799 (tc entry800 (ce (by decide))))

private lemma entry802 : certified 456681509150559 448249120300800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry803 : certified 15747638246571 14941637343360 [29, 47] := branch (tc entry802 (ce (by decide)))

private lemma entry804 : certified 8676948673860621 8516795198577120 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry805 : certified 299205126684849 283893173285904 [29, 47] := branch (tc entry804 (ce (by decide)))

private lemma entry806 : certified 2295908769 2063762064 [19, 29, 47] := branch (tc entry798 (tc entry801 (tc entry803 (tc entry805 (ce (by decide))))))

private lemma entry807 : certified 21505777439223 21050373873600 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry808 : certified 623667545737467 611162521463520 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry809 : certified 741578532387 701679129120 [29, 47] := branch (tc entry807 (tc entry808 (ce (by decide))))

private lemma entry810 : certified 408609771345237 401009622292080 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry811 : certified 14089992115353 13366987409736 [29, 47] := branch (tc entry810 (ce (by decide)))

private lemma entry812 : certified 7763585655559503 7620235342243200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry813 : certified 267709850191707 254007844741440 [29, 47] := branch (tc entry812 (ce (by decide)))

private lemma entry814 : certified 39030449073 35083956456 [19, 29, 47] := branch (tc entry809 (tc entry811 (tc entry813 (ce (by decide)))))

private lemma entry815 : certified 365598216466791 357856356672000 [47] := branch (tc (fun _=>quick 1653 0 (by decide)) (ce (by decide)))

private lemma entry816 : certified 12606835050579 11928545222400 [29, 47] := branch (tc entry815 (ce (by decide)))

private lemma entry817 : certified 6946366112869029 6817163594601600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry818 : certified 239529865961001 227238786486720 [29, 47] := branch (tc entry817 (ce (by decide)))

private lemma entry819 : certified 663517634241 596427261120 [19, 29, 47] := branch (tc entry816 (tc entry818 (ce (by decide))))

private lemma entry820 : certified 6215169679935447 6083558064244800 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (ce (by decide)))

private lemma entry821 : certified 214316195859843 202785268808160 [29, 47] := branch (tc entry820 (ce (by decide)))

private lemma entry822 : certified 11279799782097 10139263440408 [19, 29, 47] := branch (tc entry821 (ce (by decide)))

private lemma entry823 : certified 1617 1368 [17, 19, 29, 47] := branch (tc entry730 (tc entry758 (tc entry779 (tc entry794 (tc entry806 (tc entry814 (tc entry819 (tc entry822 (ce (by decide))))))))))

private lemma entry824 : certified 166610829 163749600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))))

private lemma entry825 : certified 4831714041 4754196720 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry826 : certified 140119707189 137877163200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry827 : certified 4063471508481 3998443191120 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry828 : certified 117840673745949 115954858000800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry829 : certified 3417379538632521 3362690887481520 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry830 : certified 5745201 5458320 [29, 47] := branch (tc entry824 (tc entry825 (tc entry826 (tc entry827 (tc entry828 (tc entry829 (ce (by decide))))))))

private lemma entry831 : certified 3165605751 3119429880 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry832 : certified 91802566779 90567447516 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry833 : certified 2662274436591 2626559958960 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry834 : certified 77205958661139 76170342790836 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry835 : certified 2238972801173031 2208940044915240 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry836 : certified 109158819 103980996 [29, 47] := branch (tc entry831 (tc entry832 (tc entry833 (tc entry834 (tc entry835 (ce (by decide)))))))

private lemma entry837 : certified 60146509269 59277355200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry838 : certified 1744248768801 1721019212640 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry839 : certified 50583214295229 49911533078400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry840 : certified 1466913214561641 1447436435185440 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry841 : certified 2074017561 1975911840 [29, 47] := branch (tc entry837 (tc entry838 (tc entry839 (tc entry840 (ce (by decide))))))

private lemma entry842 : certified 1142783676111 1126277936280 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry843 : certified 33140726607219 32699602749996 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry844 : certified 961081071609351 948326022347760 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry845 : certified 39406333659 37542597876 [29, 47] := branch (tc entry842 (tc entry843 (tc entry844 (ce (by decide)))))

private lemma entry846 : certified 21712889846109 21399288976800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry847 : certified 629673805537161 621292689959760 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry848 : certified 748720339521 713309632560 [29, 47] := branch (tc entry846 (tc entry847 (ce (by decide))))

private lemma entry849 : certified 412544907076071 406586498746680 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry850 : certified 14225686450899 13552883291556 [29, 47] := branch (tc entry849 (ce (by decide)))

private lemma entry851 : certified 7838353234445349 7725143484374400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry852 : certified 270288042567081 257504782812480 [29, 47] := branch (tc entry851 (ce (by decide)))

private lemma entry853 : certified 302379 272916 [19, 29, 47] := branch (tc entry830 (tc entry836 (tc entry841 (tc entry845 (tc entry848 (tc entry850 (tc entry852 (ce (by decide)))))))))

private lemma entry854 : certified 2832384093 2792840400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry855 : certified 82139138697 81085466280 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry856 : certified 2382035022213 2351571616800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry857 : certified 69079015644177 68195669981880 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry858 : certified 2003291453681133 1977674522569200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry859 : certified 97668417 93094680 [29, 47] := branch (tc entry854 (tc entry855 (tc entry856 (tc entry857 (tc entry858 (ce (by decide)))))))

private lemma entry860 : certified 53815297767 53203609620 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry861 : certified 1560643635243 1544678132634 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry862 : certified 45258665422047 44797439300040 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry863 : certified 1312501297239363 1299127513154814 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry864 : certified 1855699923 1773453654 [29, 47] := branch (tc entry860 (tc entry861 (tc entry862 (tc entry863 (ce (by decide))))))

private lemma entry865 : certified 1022490657573 1011008224800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry866 : certified 29652229069617 29352938793360 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry867 : certified 859914643018893 851268925281600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry868 : certified 35258298537 33700274160 [29, 47] := branch (tc entry865 (tc entry866 (tc entry867 (ce (by decide)))))

private lemma entry869 : certified 19427322493887 19209295913220 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry870 : certified 563392352322723 557709891347154 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry871 : certified 669907672203 640309863774 [29, 47] := branch (tc entry869 (tc entry870 (ce (by decide))))

private lemma entry872 : certified 369119127383853 364976761993200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry873 : certified 12728245771857 12165892066440 [29, 47] := branch (tc entry872 (ce (by decide)))

private lemma entry874 : certified 7013263420293207 6934558617512820 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry875 : certified 241836669665283 231151953917094 [29, 47] := branch (tc entry874 (ce (by decide)))

private lemma entry876 : certified 5140443 4654734 [19, 29, 47] := branch (tc entry859 (tc entry864 (tc entry868 (tc entry871 (tc entry873 (tc entry875 (ce (by decide))))))))

private lemma entry877 : certified 48150529581 47487384000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry878 : certified 1396365357849 1378717048800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry879 : certified 40494595377621 39984377328000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry880 : certified 1174343265951009 1159548525424800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry881 : certified 1660363089 1582912800 [29, 47] := branch (tc entry877 (tc entry878 (tc entry879 (tc entry880 (ce (by decide))))))

private lemma entry882 : certified 914860062039 904634665200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry883 : certified 26530941799131 26264559779640 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry884 : certified 769397312174799 761702388098400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry885 : certified 31546898691 30154488840 [29, 47] := branch (tc entry882 (tc entry883 (tc entry884 (ce (by decide)))))

private lemma entry886 : certified 17382341178741 17190433008000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry887 : certified 504087894183489 499095571665600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry888 : certified 599391075129 573014433600 [29, 47] := branch (tc entry886 (tc entry887 (ce (by decide))))

private lemma entry889 : certified 330264482396079 326620601521200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry890 : certified 11388430427451 10887353384040 [29, 47] := branch (tc entry889 (ce (by decide)))

private lemma entry891 : certified 6275025165525501 6205793803272000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry892 : certified 216380178121569 206859793442400 [29, 47] := branch (tc entry891 (ce (by decide)))

private lemma entry893 : certified 87387531 79145640 [19, 29, 47] := branch (tc entry881 (tc entry885 (tc entry888 (tc entry890 (tc entry892 (ce (by decide)))))))

private lemma entry894 : certified 818559002877 807294625200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry895 : certified 23738211083433 23438453951640 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry896 : certified 688408121419557 679742074418400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry897 : certified 28226172513 26909820840 [29, 47] := branch (tc entry894 (tc entry895 (tc entry896 (ce (by decide)))))

private lemma entry898 : certified 15552621054663 15378962610060 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry899 : certified 451026010585227 446502547778742 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry900 : certified 536297277747 512632087002 [29, 47] := branch (tc entry898 (tc entry899 (ce (by decide))))

private lemma entry901 : certified 295499800038597 292240654322400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry902 : certified 8569494201119313 8484720330493680 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry903 : certified 10189648277193 9741355144080 [29, 47] := branch (tc entry901 (tc entry902 (ce (by decide))))

private lemma entry904 : certified 5614496200733343 5552612796856860 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry905 : certified 193603317266667 185087093228562 [29, 47] := branch (tc entry904 (ce (by decide)))

private lemma entry906 : certified 1485588027 1345491042 [19, 29, 47] := branch (tc entry897 (tc entry900 (tc entry903 (tc entry905 (ce (by decide))))))

private lemma entry907 : certified 13915503048909 13724017725600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry908 : certified 403549588418361 398453981299920 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry909 : certified 479844932721 457467257520 [29, 47] := branch (tc entry907 (tc entry908 (ce (by decide))))

private lemma entry910 : certified 264394557929271 261442537672680 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry911 : certified 7667442179948859 7590548343763476 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry912 : certified 9117053721699 8714751255756 [29, 47] := branch (tc entry910 (tc entry911 (ce (by decide))))

private lemma entry913 : certified 5023496600656149 4968094416667200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry914 : certified 173224020712281 165603147222240 [29, 47] := branch (tc entry913 (ce (by decide)))

private lemma entry915 : certified 25254996459 22873362876 [19, 29, 47] := branch (tc entry909 (tc entry912 (tc entry914 (ce (by decide)))))

private lemma entry916 : certified 236563551831453 233308310432400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry917 : certified 6860343003112137 6773717946220680 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry918 : certified 8157363856257 7776943681080 [29, 47] := branch (tc entry916 (tc entry917 (ce (by decide))))

private lemma entry919 : certified 4494707484797607 4444523313737220 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry920 : certified 154989913268883 148150777124574 [29, 47] := branch (tc entry919 (ce (by decide)))

private lemma entry921 : certified 429334939803 388847184054 [19, 29, 47] := branch (tc entry918 (tc entry920 (ce (by decide))))

private lemma entry922 : certified 4021580381134701 3966241286448000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry923 : certified 138675185556369 132208042881600 [29, 47] := branch (tc entry922 (ce (by decide)))

private lemma entry924 : certified 7298693976651 6610402144080 [19, 29, 47] := branch (tc entry923 (ce (by decide)))

private lemma entry925 : certified 17787 15162 [17, 19, 29, 47] := branch (tc entry853 (tc entry876 (tc entry893 (tc entry906 (tc entry915 (tc entry921 (tc entry924 (ce (by decide)))))))))

private lemma entry926 : certified 1832719119 1802476800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry927 : certified 53148854451 52331909760 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry928 : certified 1541316779079 1517685465600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry929 : certified 44698186593291 44012938584960 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry930 : certified 1296247411205439 1276375279046400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry931 : certified 63197211 60082560 [29, 47] := branch (tc entry926 (tc entry927 (tc entry928 (tc entry929 (tc entry930 (ce (by decide)))))))

private lemma entry932 : certified 34821663261 34337183040 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry933 : certified 1009828234569 996922880928 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry934 : certified 29285018802501 28911908119680 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry935 : certified 849265545272529 838446480043488 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry936 : certified 1200747009 1144572768 [29, 47] := branch (tc entry932 (tc entry933 (tc entry934 (tc entry935 (ce (by decide))))))

private lemma entry937 : certified 661611601959 652496601600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry938 : certified 19186736456811 18944151333120 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry939 : certified 556415357247519 549402138547200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry940 : certified 22814193171 21749886720 [29, 47] := branch (tc entry937 (tc entry938 (tc entry939 (ce (by decide)))))

private lemma entry941 : certified 12570620437221 12397525554240 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry942 : certified 364547992679409 359941491924768 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry943 : certified 433469670249 413250851808 [29, 47] := branch (tc entry941 (tc entry942 (ce (by decide))))

private lemma entry944 : certified 238841788307199 235553075654400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry945 : certified 6926411860908771 6838890963166080 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry946 : certified 8235923734731 7851769188480 [29, 47] := branch (tc entry944 (tc entry945 (ce (by decide))))

private lemma entry947 : certified 4537993977836781 4475508527557440 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry948 : certified 156482550959889 149183617585248 [29, 47] := branch (tc entry947 (ce (by decide)))

private lemma entry949 : certified 3326169 3004128 [19, 29, 47] := branch (tc entry931 (tc entry936 (tc entry940 (tc entry943 (tc entry946 (tc entry948 (ce (by decide))))))))

private lemma entry950 : certified 31156225023 30742243200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry951 : certified 903530525667 892549794240 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry952 : certified 26202385244343 25884968774400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry953 : certified 759869172085947 750665119199040 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry954 : certified 1074352587 1024741440 [29, 47] := branch (tc entry950 (tc entry951 (tc entry952 (tc entry953 (ce (by decide))))))

private lemma entry955 : certified 591968275437 585639732960 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry956 : certified 17167079987673 17003073580272 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry957 : certified 497845319642517 493108655152320 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry958 : certified 20412699153 19521324432 [29, 47] := branch (tc entry955 (tc entry956 (tc entry957 (ce (by decide)))))

private lemma entry959 : certified 11247397233303 11128692038400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry960 : certified 326174519765787 323103025514880 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry961 : certified 387841283907 370956401280 [29, 47] := branch (tc entry959 (tc entry960 (ce (by decide))))

private lemma entry962 : certified 213700547432757 211446685841760 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry963 : certified 6197315875549953 6139002112272432 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry964 : certified 7368984394233 7048222861392 [29, 47] := branch (tc entry962 (tc entry963 (ce (by decide))))

private lemma entry965 : certified 4060310401222383 4017488568105600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry966 : certified 140010703490427 133916285603520 [29, 47] := branch (tc entry965 (ce (by decide)))

private lemma entry967 : certified 56544873 51237072 [19, 29, 47] := branch (tc entry954 (tc entry958 (tc entry961 (tc entry964 (tc entry966 (ce (by decide)))))))

private lemma entry968 : certified 529655825391 522718272000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry969 : certified 15360018936339 15176253830400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry970 : certified 445440549153831 440128785024000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry971 : certified 18263993979 17423942400 [29, 47] := branch (tc entry968 (tc entry969 (tc entry970 (ce (by decide)))))

private lemma entry972 : certified 10063460682429 9957783081600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry973 : certified 291840359790441 289107635469120 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry974 : certified 8463370433922789 8384453354707200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry975 : certified 347015885601 331926102720 [29, 47] := branch (tc entry972 (tc entry973 (tc entry974 (ce (by decide)))))

private lemma entry976 : certified 191205752966151 189224014464000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry977 : certified 5544966836018379 5493803886604800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry978 : certified 6593301826419 6307467148800 [29, 47] := branch (tc entry976 (tc entry977 (ce (by decide))))

private lemma entry979 : certified 3632909306356869 3595282410729600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry980 : certified 125272734701961 119842747024320 [29, 47] := branch (tc entry979 (ce (by decide)))

private lemma entry981 : certified 961262841 871197120 [19, 29, 47] := branch (tc entry971 (tc entry975 (tc entry978 (tc entry980 (ce (by decide))))))

private lemma entry982 : certified 9004149031647 8886310761600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry983 : certified 261120321917763 257999222445120 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry984 : certified 7572489335615127 7482273661267200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry985 : certified 310487897643 296210358720 [29, 47] := branch (tc entry982 (tc entry983 (tc entry984 (ce (by decide)))))

private lemma entry986 : certified 171078831601293 169284220008480 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry987 : certified 4961286116437497 4914885187579536 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry988 : certified 5899270055217 5642807333616 [29, 47] := branch (tc entry986 (tc entry987 (ce (by decide))))

private lemma entry989 : certified 3250497800424567 3216844495699200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry990 : certified 112086131049123 107228149856640 [29, 47] := branch (tc entry989 (ce (by decide)))

private lemma entry991 : certified 16341468297 14810517936 [19, 29, 47] := branch (tc entry985 (tc entry988 (tc entry990 (ce (by decide)))))

private lemma entry992 : certified 153070533537999 151067383084800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry993 : certified 4439045472601971 4385989688895360 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry994 : certified 5278294259931 5035579436160 [29, 47] := branch (tc entry992 (tc entry993 (ce (by decide))))

private lemma entry995 : certified 2908340137221981 2877833647765440 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry996 : certified 100287590938689 95927788258848 [29, 47] := branch (tc entry995 (ce (by decide)))

private lemma entry997 : certified 277804961049 251778971808 [19, 29, 47] := branch (tc entry994 (tc entry996 (ce (by decide))))

private lemma entry998 : certified 2602199070145983 2568145612579200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry999 : certified 89731002418827 85604853752640 [29, 47] := branch (tc entry998 (ce (by decide)))

private lemma entry1000 : certified 4722684337833 4280242687632 [19, 29, 47] := branch (tc entry999 (ce (by decide)))

private lemma entry1001 : certified 195657 166896 [17, 19, 29, 47] := branch (tc entry949 (tc entry967 (tc entry981 (tc entry991 (tc entry997 (tc entry1000 (ce (by decide))))))))

private lemma entry1002 : certified 20159910309 19828476000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1003 : certified 584637398961 575686753200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1004 : certified 16954484569869 16695576792000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1005 : certified 491680052526201 484172387917200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1006 : certified 695169321 660949200 [29, 47] := branch (tc entry1002 (tc entry1003 (tc entry1004 (tc entry1005 (ce (by decide))))))

private lemma entry1007 : certified 383038295871 377732467800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1008 : certified 11108110580259 10966832648460 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1009 : certified 322135206827511 318050737887600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1010 : certified 13208217099 12591082260 [29, 47] := branch (tc entry1007 (tc entry1008 (tc entry1009 (ce (by decide)))))

private lemma entry1011 : certified 7277727621549 7177908312000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1012 : certified 211054101024921 208398604658400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1013 : certified 6120568929722709 6043798798704000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1014 : certified 250956124881 239263610400 [29, 47] := branch (tc entry1011 (tc entry1012 (tc entry1013 (ce (by decide)))))

private lemma entry1015 : certified 138276824809431 136381249351800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1016 : certified 4010027919473499 3959602272847260 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1017 : certified 4768166372739 4546041645060 [29, 47] := branch (tc entry1015 (tc entry1016 (ce (by decide))))

private lemma entry1018 : certified 2627259671379189 2591244729108000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1019 : certified 90595161082041 86374824303600 [29, 47] := branch (tc entry1018 (ce (by decide)))

private lemma entry1020 : certified 36587859 33047460 [19, 29, 47] := branch (tc entry1006 (tc entry1010 (tc entry1014 (tc entry1017 (tc entry1019 (ce (by decide)))))))

private lemma entry1021 : certified 342718475253 338185674000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1022 : certified 9938835782337 9818657401800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1023 : certified 288226237687773 284752337508000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1024 : certified 8358560892945417 8257829060587800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1025 : certified 11817878457 11272855800 [29, 47] := branch (tc entry1021 (tc entry1022 (tc entry1023 (tc entry1024 (ce (by decide))))))

private lemma entry1026 : certified 6511651029807 6442437089700 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1027 : certified 188837879864403 187045423504290 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1028 : certified 5476298516067687 5424532029527400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1029 : certified 224539690683 214747902990 [29, 47] := branch (tc entry1026 (tc entry1027 (tc entry1028 (ce (by decide)))))

private lemma entry1030 : certified 123721369566333 122423213988000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1031 : certified 3587919717423657 3554353979451600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1032 : certified 4266254122977 4080773799600 [29, 47] := branch (tc entry1030 (tc entry1031 (ce (by decide))))

private lemma entry1033 : certified 2350706021760327 2326057975055700 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1034 : certified 81058828336563 77535265835190 [29, 47] := branch (tc entry1033 (ce (by decide)))

private lemma entry1035 : certified 621993603 563642790 [19, 29, 47] := branch (tc entry1025 (tc entry1029 (tc entry1032 (tc entry1034 (ce (by decide))))))

private lemma entry1036 : certified 5826214079301 5750258040000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1037 : certified 168960208299729 166949158428000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1038 : certified 4899846040692141 4841717269680000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1039 : certified 200903933769 191675268000 [29, 47] := branch (tc entry1036 (tc entry1037 (tc entry1038 (ce (by decide)))))

private lemma entry1040 : certified 110698067506719 109542415662000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1041 : certified 3210243957694851 3180381468053400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1042 : certified 3817174741611 3651413855400 [29, 47] := branch (tc entry1040 (tc entry1041 (ce (by decide))))

private lemma entry1043 : certified 2103263282627661 2081593410480000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1044 : certified 72526320090609 69386447016000 [29, 47] := branch (tc entry1043 (ce (by decide)))

private lemma entry1045 : certified 10573891251 9583763400 [19, 29, 47] := branch (tc entry1039 (tc entry1042 (tc entry1044 (ce (by decide)))))

private lemma entry1046 : certified 99045639348117 97755488262000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1047 : certified 2872323541095393 2838167675873400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1048 : certified 3415366874073 3258516275400 [29, 47] := branch (tc entry1046 (tc entry1047 (ce (by decide))))

private lemma entry1049 : certified 1881867147614223 1862242051391100 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1050 : certified 64891970607387 62074735046370 [29, 47] := branch (tc entry1049 (ce (by decide)))

private lemma entry1051 : certified 179756151267 162925813770 [19, 29, 47] := branch (tc entry1048 (tc entry1050 (ce (by decide))))

private lemma entry1052 : certified 1683775868917989 1661844402036000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1053 : certified 58061236859241 55394813401200 [29, 47] := branch (tc entry1052 (ce (by decide)))

private lemma entry1054 : certified 3055854571539 2769740670060 [19, 29, 47] := branch (tc entry1053 (ce (by decide)))

private lemma entry1055 : certified 2152227 1835970 [17, 19, 29, 47] := branch (tc entry1020 (tc entry1035 (tc entry1045 (tc entry1051 (tc entry1054 (ce (by decide)))))))

private lemma entry1056 : certified 221759013399 218114467200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1057 : certified 6431011388571 6332590031040 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1058 : certified 186499330268559 183652381382400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1059 : certified 5408480577788211 5325926330571840 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1060 : certified 7646862531 7270482240 [29, 47] := branch (tc entry1056 (tc entry1057 (tc entry1058 (tc entry1059 (ce (by decide))))))

private lemma entry1061 : certified 4213421254581 4155080600160 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1062 : certified 122189216382849 120635840091312 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1063 : certified 3543487275102621 3498577865334720 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1064 : certified 145290388089 138502686672 [29, 47] := branch (tc entry1061 (tc entry1062 (tc entry1063 (ce (by decide)))))

private lemma entry1065 : certified 80055003837039 78957437126400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1066 : certified 2321595111274131 2292397591236480 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1067 : certified 2760517373691 2631914570880 [29, 47] := branch (tc entry1065 (tc entry1066 (ce (by decide))))

private lemma entry1068 : certified 1521045072903741 1500202211124960 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1069 : certified 52449830100129 50006740370832 [29, 47] := branch (tc entry1068 (ce (by decide)))

private lemma entry1070 : certified 402466449 363524112 [19, 29, 47] := branch (tc entry1060 (tc entry1064 (tc entry1067 (tc entry1069 (ce (by decide))))))

private lemma entry1071 : certified 3769903227783 3720063412800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1072 : certified 109327193605707 108005841084960 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1073 : certified 3170488614565503 3132293393577600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1074 : certified 129996663027 124002113760 [29, 47] := branch (tc entry1071 (tc entry1072 (tc entry1073 (ce (by decide)))))

private lemma entry1075 : certified 71628161327877 70867208013840 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1076 : certified 2077216678508433 2057511272668488 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1077 : certified 2469936597513 2362240267128 [29, 47] := branch (tc entry1075 (tc entry1076 (ce (by decide))))

private lemma entry1078 : certified 1360935065229663 1346662955433600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1079 : certified 46928795352747 44888765181120 [29, 47] := branch (tc entry1078 (ce (by decide)))

private lemma entry1080 : certified 6841929633 6200105688 [19, 29, 47] := branch (tc entry1074 (tc entry1077 (tc entry1079 (ce (by decide)))))

private lemma entry1081 : certified 64088354872311 63253195488000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1082 : certified 1858562291297019 1836451109001600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1083 : certified 2209943271459 2108439849600 [29, 47] := branch (tc entry1081 (tc entry1082 (ce (by decide))))

private lemma entry1084 : certified 1217678742573909 1204973374046400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1085 : certified 41988922157721 40165779134880 [29, 47] := branch (tc entry1084 (ce (by decide)))

private lemma entry1086 : certified 116312803761 105421992480 [19, 29, 47] := branch (tc entry1083 (tc entry1085 (ce (by decide))))

private lemma entry1087 : certified 1089502032829287 1075316440766400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1088 : certified 37569035614803 35843881358880 [29, 47] := branch (tc entry1087 (ce (by decide)))

private lemma entry1089 : certified 1977317663937 1792194067944 [19, 29, 47] := branch (tc entry1088 (ce (by decide)))

private lemma entry1090 : certified 23674497 20195784 [17, 19, 29, 47] := branch (tc entry1070 (tc entry1080 (tc entry1086 (tc entry1089 (ce (by decide))))))

private lemma entry1091 : certified 2439349147389 2399260370400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1092 : certified 70741125274281 69658526087280 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1093 : certified 2051492632954149 2020177231876800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1094 : certified 84115487841 79975345680 [29, 47] := branch (tc entry1091 (tc entry1092 (tc entry1093 (ce (by decide)))))

private lemma entry1095 : certified 46347633800391 45705910056120 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1096 : certified 1344081380211339 1326994921962684 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1097 : certified 1598194268979 1523530335204 [29, 47] := branch (tc entry1095 (tc entry1096 (ce (by decide))))

private lemma entry1098 : certified 880605042207429 868532254084800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1099 : certified 30365691110601 28951075136160 [29, 47] := branch (tc entry1098 (ce (by decide)))

private lemma entry1100 : certified 4427130939 3998767284 [19, 29, 47] := branch (tc entry1094 (tc entry1097 (tc entry1099 (ce (by decide)))))

private lemma entry1101 : certified 41468935505613 40920718539600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1102 : certified 1202599129662777 1188064861599720 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1103 : certified 1429963293297 1364023951320 [29, 47] := branch (tc entry1101 (tc entry1102 (ce (by decide))))

private lemma entry1104 : certified 787909774606647 779539688179380 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1105 : certified 27169302572643 25984656272646 [29, 47] := branch (tc entry1104 (ce (by decide)))

private lemma entry1106 : certified 75261225963 68201197566 [19, 29, 47] := branch (tc entry1103 (tc entry1105 (ce (by decide))))

private lemma entry1107 : certified 704971903595421 695785507416000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1108 : certified 24309375986049 23192850247200 [29, 47] := branch (tc entry1107 (ce (by decide)))

private lemma entry1109 : certified 1279440841371 1159642512360 [19, 29, 47] := branch (tc entry1108 (ce (by decide)))

private lemma entry1110 : certified 260419467 222153738 [17, 19, 29, 47] := branch (tc entry1100 (tc entry1106 (tc entry1109 (ce (by decide)))))

private lemma entry1111 : certified 26832840621279 26391865305600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1112 : certified 778152378017091 766243822705920 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1113 : certified 925270366251 879728843520 [29, 47] := branch (tc entry1111 (tc entry1112 (ce (by decide))))

private lemma entry1114 : certified 509823971804301 502765034071680 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1115 : certified 17580136958769 16758834469056 [29, 47] := branch (tc entry1114 (ce (by decide)))

private lemma entry1116 : certified 48698440329 43986442176 [19, 29, 47] := branch (tc entry1113 (tc entry1115 (ce (by decide))))

private lemma entry1117 : certified 456158290561743 450127924934400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1118 : certified 15729596226267 15004264164480 [29, 47] := branch (tc entry1117 (ce (by decide)))

private lemma entry1119 : certified 8667007520673117 8574936970000320 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1120 : certified 298862328299073 285831232333344 [29, 47] := branch (tc entry1119 (ce (by decide)))

private lemma entry1121 : certified 827873485593 750213208224 [19, 29, 47] := branch (tc entry1118 (tc entry1120 (ce (by decide))))

private lemma entry1122 : certified 7754690939549631 7653640938624000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1123 : certified 267403135846539 255121364620800 [29, 47] := branch (tc entry1122 (ce (by decide)))

private lemma entry1124 : certified 14073849255081 12756068231040 [19, 29, 47] := branch (tc entry1123 (ce (by decide)))

private lemma entry1125 : certified 2864614137 2443691232 [17, 19, 29, 47] := branch (tc entry1116 (tc entry1121 (tc entry1124 (ce (by decide)))))

private lemma entry1126 : certified 295161246834069 290310519592800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1127 : certified 8559676158188001 8428682085510960 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1128 : certified 10177974028761 9677017319760 [29, 47] := branch (tc entry1126 (tc entry1127 (ce (by decide))))

private lemma entry1129 : certified 5608063689847311 5530415398242840 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1130 : certified 193381506546459 184347179941428 [29, 47] := branch (tc entry1129 (ce (by decide)))

private lemma entry1131 : certified 535682843619 483850865988 [19, 29, 47] := branch (tc entry1128 (tc entry1130 (ce (by decide))))

private lemma entry1132 : certified 5017741196179173 4951407195277200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1133 : certified 173025558488937 165046906509240 [29, 47] := branch (tc entry1132 (ce (by decide)))

private lemma entry1134 : certified 9106608341523 8252345325462 [19, 29, 47] := branch (tc entry1133 (ce (by decide)))

private lemma entry1135 : certified 31510755507 26880603666 [17, 19, 29, 47] := branch (tc entry1131 (tc entry1134 (ce (by decide))))

private lemma entry1136 : certified 3246773715174759 3193415716752000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1137 : certified 111957714316371 106447190558400 [29, 47] := branch (tc entry1136 (ce (by decide)))

private lemma entry1138 : certified 5892511279809 5322359527920 [19, 29, 47] := branch (tc entry1137 (ce (by decide)))

private lemma entry1139 : certified 346618310577 295686640440 [17, 19, 29, 47] := branch (tc entry1138 (ce (by decide)))

private lemma entry1140 : certified 147 114 [11, 17, 19, 29, 47] := branch (tc entry823 (tc entry925 (tc entry1001 (tc entry1055 (tc entry1090 (tc entry1110 (tc entry1125 (tc entry1135 (tc entry1139 (ce (by decide)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1141 : safe 4983178431 4976640000 1 49 48 :=
  scan_sound 4983178431 4976640000 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1142 : safe 4983178431 4976640000 1 145 48 :=
  scan_sound 4983178431 4976640000 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1143 : safe 4983178431 4976640000 1 241 48 :=
  scan_sound 4983178431 4976640000 1 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1144 : safe 4983178431 4976640000 1 337 48 :=
  scan_sound 4983178431 4976640000 1 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1145 : safe 4983178431 4976640000 1 433 48 :=
  scan_sound 4983178431 4976640000 1 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1146 : safe 4983178431 4976640000 1 529 48 :=
  scan_sound 4983178431 4976640000 1 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1147 : safe 4983178431 4976640000 1 625 48 :=
  scan_sound 4983178431 4976640000 1 625 [(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1148 : safe 4983178431 4976640000 1 721 48 :=
  scan_sound 4983178431 4976640000 1 721 [(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(231,0),(3,0),(1017772814681,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(642104111599,0),(3,0),(7,0),(13,0),(3,0),(399,0),(17,0),(3,0),(11,0),(5,0),(3,0),(494614384757,0),(609,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1149 : safe 4983178431 4976640000 1 817 48 :=
  scan_sound 4983178431 4976640000 1 817 [(19,0),(3,0),(653074926953,0),(1090718172331,0),(3,0),(1170589110119,0),(545234772097,0),(3,0),(7,0),(5,0),(3,0),(21,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(21,0),(3,0),(33,0),(301210833607,0),(3,0),(892152138851,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(829551162769,0),(3,0),(147,0),(51,0),(3,0),(996698433899,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(1048172140759,0),(3,0),(57,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1150 : safe 4983178431 4976640000 1 913 48 :=
  scan_sound 4983178431 4976640000 1 913 [(11,0),(3,0),(7,0),(186525204427,0),(3,0),(13,0),(5,0),(3,0),(52574832797,0),(7,0),(3,0),(5,0),(21,0),(3,0),(1382470694993,0),(23,0),(3,0),(427120028879,0),(13,0),(3,0),(1064010102821,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(33,0),(3,0),(460250820503,0),(7,0),(3,0),(1184533313069,0),(11,0),(3,0),(1397895427211,0),(5,0),(3,0),(23,0),(49596943843,0),(3,0),(5,0),(866312673529,0),(3,0),(7,0),(17,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1151 : safe 4983178431 4976640000 1 1009 48 :=
  scan_sound 4983178431 4976640000 1 1009 [(192723990157,0),(3,0),(1530949349801,0),(5,0),(3,0),(51,0),(21,0),(3,0),(5,0),(13,0),(3,0),(924565373723,0),(1551,0),(3,0),(17,0),(1070005969267,0),(3,0),(7,0),(5,0),(3,0),(21,0),(1632320192263,0),(3,0),(5,0),(7,0),(3,0),(621701269433,0),(399,0),(3,0),(11,0),(1166636096977,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(51,0),(3,0),(21,0),(1021831785241,0),(3,0),(140989327829,0),(7,0),(3,0),(101447006771,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1152 : safe 4983178431 4976640000 1 1105 48 :=
  scan_sound 4983178431 4976640000 1 1105 [(5,0),(3,0),(6840102857,0),(11,0),(3,0),(5,0),(1523785637089,0),(3,0),(19,0),(879192763231,0),(3,0),(7,0),(24762374197,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(1245466880963,0),(1225399791421,0),(3,0),(13,0),(19,0),(3,0),(1654984225751,0),(5,0),(3,0),(7,0),(1449258721903,0),(3,0),(5,0),(11,0),(3,0),(1772165306273,0),(7,0),(3,0),(33,0),(29,0),(3,0),(514751671541,0),(5,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1153 : safe 4983178431 4976640000 1 1201 48 :=
  scan_sound 4983178431 4976640000 1 1201 [(41220292813,0),(3,0),(5,0),(17,0),(3,0),(7,0),(718231814401,0),(3,0),(609,0),(23,0),(3,0),(51,0),(5,0),(3,0),(1766906654897,0),(231,0),(3,0),(5,0),(1676285189449,0),(3,0),(17,0),(11,0),(3,0),(29,0),(1284765727837,0),(3,0),(7,0),(5,0),(3,0),(21,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(266229803969,0),(16307047747,0),(3,0),(907851842111,0),(5,0),(3,0),(5383018517,0),(969,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1154 : safe 4983178431 4976640000 1 1297 48 :=
  scan_sound 4983178431 4976640000 1 1297 [(33,0),(3,0),(21,0),(854139575371,0),(3,0),(1110381885959,0),(7,0),(3,0),(13,0),(5,0),(3,0),(33,0),(16177870453,0),(3,0),(5,0),(1369483281619,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(191087823533,0),(29,0),(3,0),(57,0),(37,0),(3,0),(1119610816481,0),(5,0),(3,0),(7,0),(522623799673,0),(3,0),(5,0),(19,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1155 : safe 4983178431 4976640000 1 1393 48 :=
  scan_sound 4983178431 4976640000 1 1393 [(7,0),(3,0),(11,0),(21,0),(3,0),(23,0),(5,0),(3,0),(141,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(1822931654131,0),(3,0),(357,0),(33,0),(3,0),(1491652357061,0),(5,0),(3,0),(689758348067,0),(11,0),(3,0),(5,0),(1935788880379,0),(3,0),(33,0),(371749834321,0),(3,0),(31,0),(2359967449807,0),(3,0),(7,0),(5,0),(3,0),(13,0),(1428144304003,0),(3,0),(5,0),(7,0),(3,0),(57,0),(21,0),(3,0),(1644909227699,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1156 : safe 4983178431 4976640000 1 1489 18 :=
  scan_sound 4983178431 4976640000 1 1489 [(886930127917,0),(3,0),(2063443130441,0),(5,0),(3,0),(182679062087,0),(19,0),(3,0),(5,0),(11,0),(3,0),(21,0),(17,0),(3,0),(37,0),(7,0),(3,0),(405203244431,0)] (by decide)
private lemma entry1157 : barrier 4983178431 4976640000 1 := block (n:=738) (join (join (join (join entry1141 entry1142) (join entry1143 entry1144)) (join (join entry1145 entry1146) (join entry1147 entry1148))) (join (join (join entry1149 entry1150) (join entry1151 entry1152)) (join (join entry1153 entry1154) (join entry1155 entry1156)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1158 : safe 4983178431 4976640000 2 49 48 :=
  scan_sound 4983178431 4976640000 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1159 : safe 4983178431 4976640000 2 145 48 :=
  scan_sound 4983178431 4976640000 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1160 : safe 4983178431 4976640000 2 241 48 :=
  scan_sound 4983178431 4976640000 2 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1161 : safe 4983178431 4976640000 2 337 48 :=
  scan_sound 4983178431 4976640000 2 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1162 : safe 4983178431 4976640000 2 433 48 :=
  scan_sound 4983178431 4976640000 2 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1163 : safe 4983178431 4976640000 2 529 48 :=
  scan_sound 4983178431 4976640000 2 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1164 : safe 4983178431 4976640000 2 625 48 :=
  scan_sound 4983178431 4976640000 2 625 [(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1165 : safe 4983178431 4976640000 2 721 48 :=
  scan_sound 4983178431 4976640000 2 721 [(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(980464004633533,0),(3,0),(463236464028997,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(155098248353077,0),(3,0),(7,0),(13,0),(3,0),(1048154756153557,0),(17,0),(3,0),(11,0),(5,0),(3,0),(399,0),(526766778585253,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1166 : safe 4983178431 4976640000 2 817 48 :=
  scan_sound 4983178431 4976640000 2 817 [(19,0),(3,0),(21,0),(21,0),(3,0),(674073641273797,0),(882550329235093,0),(3,0),(7,0),(5,0),(3,0),(210955552328653,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(665437368808357,0),(3,0),(588151177636237,0),(78958262855173,0),(3,0),(147,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(21,0),(3,0),(57,0),(44306186723317,0),(3,0),(701754382728877,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(21,0),(3,0),(840704941730653,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1167 : safe 4983178431 4976640000 2 913 48 :=
  scan_sound 4983178431 4976640000 2 913 [(11,0),(3,0),(7,0),(399,0),(3,0),(13,0),(5,0),(3,0),(4094263501693,0),(7,0),(3,0),(5,0),(318476312679277,0),(3,0),(531960223464373,0),(23,0),(3,0),(21,0),(13,0),(3,0),(737484219524557,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(833655202087117,0),(3,0),(970644112376293,0),(7,0),(3,0),(21,0),(11,0),(3,0),(40869046353517,0),(5,0),(3,0),(23,0),(21,0),(3,0),(5,0),(290213089761157,0),(3,0),(7,0),(17,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1168 : safe 4983178431 4976640000 2 1009 48 :=
  scan_sound 4983178431 4976640000 2 1009 [(785988270868573,0),(3,0),(1686179614808677,0),(5,0),(3,0),(21,0),(1178048927625493,0),(3,0),(5,0),(13,0),(3,0),(21,0),(399,0),(3,0),(17,0),(1185189337077853,0),(3,0),(7,0),(5,0),(3,0),(1139071627123213,0),(528486433908613,0),(3,0),(5,0),(7,0),(3,0),(21,0),(1662180350043277,0),(3,0),(11,0),(600701355889333,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(21,0),(3,0),(340989495405973,0),(699706935933637,0),(3,0),(1114109437894957,0),(7,0),(3,0),(21,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1169 : safe 4983178431 4976640000 2 1105 48 :=
  scan_sound 4983178431 4976640000 2 1105 [(5,0),(3,0),(57,0),(11,0),(3,0),(5,0),(21,0),(3,0),(19,0),(1262750308874197,0),(3,0),(7,0),(21,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(57,0),(711694653856957,0),(3,0),(13,0),(19,0),(3,0),(399999092677477,0),(5,0),(3,0),(7,0),(21,0),(3,0),(5,0),(11,0),(3,0),(1022260500133333,0),(7,0),(3,0),(21,0),(29,0),(3,0),(1996525753321837,0),(5,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1170 : safe 4983178431 4976640000 2 1201 48 :=
  scan_sound 4983178431 4976640000 2 1201 [(21,0),(3,0),(5,0),(17,0),(3,0),(7,0),(21,0),(3,0),(1387617014509117,0),(23,0),(3,0),(57,0),(5,0),(3,0),(21,0),(185264039021533,0),(3,0),(5,0),(1693365738176677,0),(3,0),(17,0),(11,0),(3,0),(29,0),(1006956891548413,0),(3,0),(7,0),(5,0),(3,0),(306662725057573,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(1679507646021397,0),(1923398035727293,0),(3,0),(21,0),(5,0),(3,0),(1478815196391853,0),(1068064756124773,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1171 : safe 4983178431 4976640000 2 1297 48 :=
  scan_sound 4983178431 4976640000 2 1297 [(21,0),(3,0),(61533277464613,0),(57,0),(3,0),(392105073256837,0),(7,0),(3,0),(13,0),(5,0),(3,0),(2188958394568333,0),(295614910915693,0),(3,0),(5,0),(21,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(2525121633847453,0),(29,0),(3,0),(21,0),(37,0),(3,0),(2055222183002197,0),(5,0),(3,0),(7,0),(21,0),(3,0),(5,0),(19,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1172 : safe 4983178431 4976640000 2 1393 48 :=
  scan_sound 4983178431 4976640000 2 1393 [(7,0),(3,0),(11,0),(780136752304813,0),(3,0),(23,0),(5,0),(3,0),(21,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(21,0),(3,0),(2366040803500597,0),(1898220056614693,0),(3,0),(3177742180571917,0),(5,0),(3,0),(147,0),(11,0),(3,0),(5,0),(2851408405455757,0),(3,0),(2793,0),(21,0),(3,0),(31,0),(2450573350598773,0),(3,0),(7,0),(5,0),(3,0),(13,0),(1265363290943293,0),(3,0),(5,0),(7,0),(3,0),(21,0),(2830285868844517,0),(3,0),(246433968563677,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1173 : safe 4983178431 4976640000 2 1489 18 :=
  scan_sound 4983178431 4976640000 2 1489 [(57,0),(3,0),(399,0),(5,0),(3,0),(1507515185777413,0),(19,0),(3,0),(5,0),(11,0),(3,0),(2240210509463053,0),(17,0),(3,0),(37,0),(7,0),(3,0),(21,0)] (by decide)
private lemma entry1174 : barrier 4983178431 4976640000 2 := block (n:=738) (join (join (join (join entry1158 entry1159) (join entry1160 entry1161)) (join (join entry1162 entry1163) (join entry1164 entry1165))) (join (join (join entry1166 entry1167) (join entry1168 entry1169)) (join (join entry1170 entry1171) (join entry1172 entry1173)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1175 : safe 4983178431 4976640000 3 49 48 :=
  scan_sound 4983178431 4976640000 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1176 : safe 4983178431 4976640000 3 145 48 :=
  scan_sound 4983178431 4976640000 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1177 : safe 4983178431 4976640000 3 241 48 :=
  scan_sound 4983178431 4976640000 3 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1178 : safe 4983178431 4976640000 3 337 48 :=
  scan_sound 4983178431 4976640000 3 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1179 : safe 4983178431 4976640000 3 433 48 :=
  scan_sound 4983178431 4976640000 3 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1180 : safe 4983178431 4976640000 3 529 48 :=
  scan_sound 4983178431 4976640000 3 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1181 : safe 4983178431 4976640000 3 625 23 :=
  scan_sound 4983178431 4976640000 3 625 [(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0)] (by decide)
private lemma entry1182 : barrier 4983178431 4976640000 3 := block (n:=311) (join (join entry1175 (join entry1176 entry1177)) (join (join entry1178 entry1179) (join entry1180 entry1181))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1183 : safe 4983178431 4976640000 4 49 48 :=
  scan_sound 4983178431 4976640000 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1184 : safe 4983178431 4976640000 4 145 19 :=
  scan_sound 4983178431 4976640000 4 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0)] (by decide)
private lemma entry1185 : barrier 4983178431 4976640000 4 := block (n:=67) (join entry1183 entry1184) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1186 : safe 4983178431 4976640000 5 49 14 :=
  scan_sound 4983178431 4976640000 5 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0)] (by decide)
private lemma entry1187 : barrier 4983178431 4976640000 5 := block (n:=14) entry1186 (by decide)
private lemma entry1188 : barrier 4983178431 4976640000 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry1189 : certified 4983178431 4976640000 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry1157
  · exact entry1174
  · exact entry1182
  · exact entry1185
  · exact entry1187
  · exact entry1188

private lemma entry1190 : certified 106025073 103680000 [47] := branch (tc entry1189 (tc (fun _=>quick 27050100179 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry1191 : certified 3074727117 3010176000 [47] := branch (tc (fun _=>quick 5912958497 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1192 : certified 89167086393 87298560000 [47] := branch (tc (fun _=>quick 358670702293 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1193 : certified 2585845505397 2531661696000 [47] := branch (tc (fun _=>quick 2454508168217 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1194 : certified 74989519656513 73418192640000 [47] := branch (tc (fun _=>quick 1107809063004973 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1195 : certified 2174696070038877 2129127590016000 [47] := branch (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))

private lemma entry1196 : certified 3656037 3456000 [29, 47] := branch (tc entry1190 (tc entry1191 (tc entry1192 (tc entry1193 (tc entry1194 (tc entry1195 (ce (by decide))))))))

private lemma entry1197 : certified 2014476387 1975104000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1198 : certified 58419815223 57343852800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1199 : certified 1694174641467 1663037568000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1200 : certified 49131064602543 48228155308800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1201 : certified 1424800873473747 1398616569792000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1202 : certified 69464703 65836800 [29, 47] := branch (tc entry1197 (tc entry1198 (tc entry1199 (tc entry1200 (tc entry1201 (ce (by decide)))))))

private lemma entry1203 : certified 38275051353 37532160000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1204 : certified 1109976489237 1089683712000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1205 : certified 32189318187873 31602078720000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1206 : certified 933490227448317 916461533952000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1207 : certified 1319829357 1251072000 [29, 47] := branch (tc entry1203 (tc entry1204 (tc entry1205 (tc entry1206 (ce (by decide))))))

private lemma entry1208 : certified 727225975707 713116224000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1209 : certified 21089553295503 20704141036800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1210 : certified 611597045569587 600443860608000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1211 : certified 25076757783 23770540800 [29, 47] := branch (tc entry1208 (tc entry1209 (tc entry1210 (ce (by decide)))))

private lemma entry1212 : certified 13817293538433 13549213440000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1213 : certified 400701512614557 393378830208000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1214 : certified 476458397877 451640448000 [29, 47] := branch (tc entry1212 (tc entry1213 (ce (by decide))))

private lemma entry1215 : certified 262528577230227 257435060544000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1216 : certified 7613328739676583 7474197924460800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1217 : certified 9052709559663 8581168684800 [29, 47] := branch (tc entry1215 (tc entry1216 (ce (by decide))))

private lemma entry1218 : certified 4988042967374313 4891266155520000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1219 : certified 172001481633597 163042205184000 [29, 47] := branch (tc entry1218 (ce (by decide)))

private lemma entry1220 : certified 192423 172800 [19, 29, 47] := branch (tc entry1196 (tc entry1202 (tc entry1207 (tc entry1211 (tc entry1214 (tc entry1217 (tc entry1219 (ce (by decide)))))))))

private lemma entry1221 : certified 1802426241 1768320000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))))

private lemma entry1222 : certified 52270360989 51340224000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1223 : certified 1515840468681 1488925440000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1224 : certified 43959373591749 43178896704000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1225 : certified 1274821834160721 1252188063360000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1226 : certified 62152629 58944000 [29, 47] := branch (tc entry1221 (tc entry1222 (tc entry1223 (tc entry1224 (tc entry1225 (ce (by decide)))))))

private lemma entry1227 : certified 34246098579 33686496000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1228 : certified 993136858791 978031267200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1229 : certified 28800968904939 28364029632000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1230 : certified 835228098243231 822557982211200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1231 : certified 1180899951 1122883200 [29, 47] := branch (tc entry1227 (tc entry1228 (tc entry1229 (tc entry1230 (ce (by decide))))))

private lemma entry1232 : certified 650675873001 640131840000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1233 : certified 18869600317029 18585161088000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1234 : certified 547218409193841 538991009280000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1235 : certified 22437099069 21337728000 [29, 47] := branch (tc entry1232 (tc entry1233 (tc entry1234 (ce (by decide)))))

private lemma entry1236 : certified 12362841587019 12162593376000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1237 : certified 358522406023551 353120627683200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1238 : certified 426304882311 405419779200 [29, 47] := branch (tc entry1236 (tc entry1237 (ce (by decide))))

private lemma entry1239 : certified 234893990153361 231089362560000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1240 : certified 6811925714447469 6709294492992000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1241 : certified 8099792763909 7702978752000 [29, 47] := branch (tc entry1239 (tc entry1240 (ce (by decide))))

private lemma entry1242 : certified 4462985812913859 4390697977056000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1243 : certified 153896062514271 146356599235200 [29, 47] := branch (tc entry1242 (ce (by decide)))

private lemma entry1244 : certified 3271191 2947200 [19, 29, 47] := branch (tc entry1226 (tc entry1231 (tc entry1235 (tc entry1238 (tc entry1241 (tc entry1243 (ce (by decide))))))))

private lemma entry1245 : certified 30641246097 30067200000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1246 : certified 888596136813 872951040000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1247 : certified 25769287967577 25316582400000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1248 : certified 747309351059733 734181891840000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1249 : certified 1056594693 1002240000 [29, 47] := branch (tc entry1245 (tc entry1246 (tc entry1247 (tc entry1248 (ce (by decide))))))

private lemma entry1250 : certified 582183675843 572780160000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1251 : certified 16883326599447 16629717312000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1252 : certified 489616471383963 482280894720000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1253 : certified 20075299167 19092672000 [29, 47] := branch (tc entry1250 (tc entry1251 (tc entry1252 (ce (by decide)))))

private lemma entry1254 : certified 11061489841017 10884326400000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1255 : certified 320783205389493 316008276480000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1256 : certified 381430684173 362810880000 [29, 47] := branch (tc entry1254 (tc entry1255 (ce (by decide))))

private lemma entry1257 : certified 210168306979323 206803704960000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1258 : certified 6094880902400367 6004200900672000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1259 : certified 7247182999287 6893456832000 [29, 47] := branch (tc entry1257 (tc entry1258 (ce (by decide))))

private lemma entry1260 : certified 3993197832607137 3929271897600000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1261 : certified 137696476986453 130975729920000 [29, 47] := branch (tc entry1260 (ce (by decide)))

private lemma entry1262 : certified 55610247 50112000 [19, 29, 47] := branch (tc entry1249 (tc entry1253 (tc entry1256 (tc entry1259 (tc entry1261 (ce (by decide)))))))

private lemma entry1263 : certified 520901183649 511148160000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1264 : certified 15106134325821 14840334912000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1265 : certified 438077895448809 430386750720000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1266 : certified 17962109781 17038272000 [29, 47] := branch (tc entry1263 (tc entry1264 (tc entry1265 (ce (by decide)))))

private lemma entry1267 : certified 9897122489331 9737372448000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1268 : certified 287016552190599 282708380073600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1269 : certified 8323480013527371 8198867601216000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1270 : certified 341280085839 324579081600 [29, 47] := branch (tc entry1267 (tc entry1268 (tc entry1269 (ce (by decide)))))

private lemma entry1271 : certified 188045327297289 185035633920000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1272 : certified 5453314491621381 5372201238144000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1273 : certified 6484321630941 6167854464000 [29, 47] := branch (tc entry1271 (tc entry1272 (ce (by decide))))

private lemma entry1274 : certified 3572861218648491 3515702601888000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1275 : certified 123202110987879 117190086729600 [29, 47] := branch (tc entry1274 (ce (by decide)))

private lemma entry1276 : certified 945374199 851913600 [19, 29, 47] := branch (tc entry1266 (tc entry1270 (tc entry1273 (tc entry1275 (ce (by decide))))))

private lemma entry1277 : certified 8855320122033 8689524480000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1278 : certified 256804283538957 252285860736000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1279 : certified 7447324222629753 7316579612160000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1280 : certified 305355866277 289650816000 [29, 47] := branch (tc entry1277 (tc entry1278 (tc entry1279 (ce (by decide)))))

private lemma entry1281 : certified 168251082318627 165535441344000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1282 : certified 4879281387240183 4806045647020800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1283 : certified 5801761459263 5517848044800 [29, 47] := branch (tc entry1281 (tc entry1282 (ce (by decide))))

private lemma entry1284 : certified 3196770564053913 3145607861760000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1285 : certified 110233467725997 104853595392000 [29, 47] := branch (tc entry1284 (ce (by decide)))

private lemma entry1286 : certified 16071361383 14482540800 [19, 29, 47] := branch (tc entry1280 (tc entry1283 (tc entry1285 (ce (by decide)))))

private lemma entry1287 : certified 150540442074561 147721921920000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1288 : certified 4365672820162269 4288859799744000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1289 : certified 5191049726709 4924064064000 [29, 47] := branch (tc entry1287 (tc entry1288 (ce (by decide))))

private lemma entry1290 : certified 2860268399416659 2814102612576000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1291 : certified 98629944807471 93803420419200 [29, 47] := branch (tc entry1290 (ce (by decide)))

private lemma entry1292 : certified 273213143511 246203203200 [19, 29, 47] := branch (tc entry1289 (tc entry1291 (ce (by decide))))

private lemma entry1293 : certified 2559187515267537 2511272678400000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1294 : certified 88247845354053 83709089280000 [29, 47] := branch (tc entry1293 (ce (by decide)))

private lemma entry1295 : certified 4644623439687 4185454464000 [19, 29, 47] := branch (tc entry1294 (ce (by decide)))

private lemma entry1296 : certified 11319 9600 [17, 19, 29, 47] := branch (tc entry1220 (tc entry1244 (tc entry1262 (tc entry1276 (tc entry1286 (tc entry1292 (tc entry1295 (ce (by decide)))))))))

private lemma entry1297 : certified 1166275803 1149120000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))))

private lemma entry1298 : certified 33821998287 33362784000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1299 : certified 980837950323 967559040000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1300 : certified 28444300559367 28059250464000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1301 : certified 824884716221643 813718301760000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1302 : certified 40216407 38304000 [29, 47] := branch (tc entry1297 (tc entry1298 (tc entry1299 (tc entry1300 (tc entry1301 (ce (by decide)))))))

private lemma entry1303 : certified 22159240257 21890736000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1304 : certified 642617967453 635561035200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1305 : certified 18635921056137 18431999712000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1306 : certified 540441710627973 534528721339200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1307 : certified 764111733 729691200 [29, 47] := branch (tc entry1303 (tc entry1304 (tc entry1305 (tc entry1306 (ce (by decide))))))

private lemma entry1308 : certified 421025564883 415981440000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1309 : certified 12209741381607 12077327808000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1310 : certified 354082500066603 350256372480000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1311 : certified 14518122927 13866048000 [29, 47] := branch (tc entry1308 (tc entry1309 (tc entry1310 (ce (by decide)))))

private lemma entry1312 : certified 7999485732777 7903704816000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1313 : certified 231985086250533 229470896491200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1314 : certified 6727567501265457 6654919455072000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1315 : certified 275844335613 263456827200 [29, 47] := branch (tc entry1312 (tc entry1313 (tc entry1314 (ce (by decide)))))

private lemma entry1316 : certified 151990228922763 150170448960000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1317 : certified 4407716638760127 4359948701472000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1318 : certified 5241042376647 5005681632000 [29, 47] := branch (tc entry1316 (tc entry1317 (ce (by decide))))

private lemma entry1319 : certified 2887814349532497 2853238587696000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1320 : certified 99579805156293 95107952923200 [29, 47] := branch (tc entry1319 (ce (by decide)))

private lemma entry1321 : certified 2116653 1915200 [19, 29, 47] := branch (tc entry1302 (tc entry1307 (tc entry1311 (tc entry1315 (tc entry1318 (tc entry1320 (ce (by decide))))))))

private lemma entry1322 : certified 19826688651 19598880000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1323 : certified 574973970879 569020816000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1324 : certified 16674245155491 16502256960000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1325 : certified 483553109509239 478566105136000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1326 : certified 683678919 653296000 [29, 47] := branch (tc entry1322 (tc entry1323 (tc entry1324 (tc entry1325 (ce (by decide))))))

private lemma entry1327 : certified 376707084369 373358664000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1328 : certified 10924505446701 10839846544800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1329 : certified 316810657954329 314367995088000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1330 : certified 12989899461 12445288800 [29, 47] := branch (tc entry1327 (tc entry1328 (tc entry1329 (ce (by decide)))))

private lemma entry1331 : certified 7157434603011 7094794560000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1332 : certified 207565603487319 205985535392000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1333 : certified 6019402501132251 5973817019520000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1334 : certified 246808089759 236493152000 [29, 47] := branch (tc entry1331 (tc entry1332 (tc entry1333 (ce (by decide)))))

private lemma entry1335 : certified 135991257457209 134802076584000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1336 : certified 3943746466259061 3913753623488800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1337 : certified 4689353705421 4493402552800 [29, 47] := branch (tc entry1335 (tc entry1336 (ce (by decide))))

private lemma entry1338 : certified 2583833891686971 2561240435040000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1339 : certified 89097720402999 85374681168000 [29, 47] := branch (tc entry1338 (ce (by decide)))

private lemma entry1340 : certified 35983101 32664800 [19, 29, 47] := branch (tc entry1326 (tc entry1330 (tc entry1334 (tc entry1337 (tc entry1339 (ce (by decide)))))))

private lemma entry1341 : certified 337053707067 333244800000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1342 : certified 9774557504943 9675207360000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1343 : certified 283462167643347 280592121600000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1344 : certified 8220402861657063 8137182634560000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1345 : certified 11622541623 11108160000 [29, 47] := branch (tc entry1341 (tc entry1342 (tc entry1343 (tc entry1344 (ce (by decide))))))

private lemma entry1346 : certified 6404020434273 6348313440000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1347 : certified 185716592593917 184312700208000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1348 : certified 5385781185223593 5345279916480000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1349 : certified 220828290837 211610448000 [29, 47] := branch (tc entry1346 (tc entry1347 (tc entry1348 (ce (by decide)))))

private lemma entry1350 : certified 121676388251187 120634617600000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1351 : certified 3528615259284423 3502425064320000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1352 : certified 4195737525903 4021153920000 [29, 47] := branch (tc entry1350 (tc entry1351 (ce (by decide))))

private lemma entry1353 : certified 2311851376772553 2292074396640000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1354 : certified 79719012992157 76402479888000 [29, 47] := branch (tc entry1353 (ce (by decide)))

private lemma entry1355 : certified 611712717 555408000 [19, 29, 47] := branch (tc entry1345 (tc entry1349 (tc entry1352 (tc entry1354 (ce (by decide))))))

private lemma entry1356 : certified 5729913020139 5665225440000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1357 : certified 166167477584031 164480378608000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1358 : certified 4818856849936899 4770119820480000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1359 : certified 197583207591 188840848000 [29, 47] := branch (tc entry1356 (tc entry1357 (tc entry1358 (ce (by decide)))))

private lemma entry1360 : certified 108868347382641 107922544632000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1361 : certified 3157182074096589 3133351212482400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1362 : certified 3754080944229 3597418154400 [29, 47] := branch (tc entry1360 (tc entry1361 (ce (by decide))))

private lemma entry1363 : certified 2068498600270179 2050811609280000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1364 : certified 71327537940351 68360386976000 [29, 47] := branch (tc entry1363 (ce (by decide)))

private lemma entry1365 : certified 10399116189 9442042400 [19, 29, 47] := branch (tc entry1359 (tc entry1362 (tc entry1364 (ce (by decide)))))

private lemma entry1366 : certified 97408521342363 96308896320000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1367 : certified 2824847118928527 2796168289824000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1368 : certified 3358914529047 3210296544000 [29, 47] := branch (tc entry1366 (tc entry1367 (ce (by decide))))

private lemma entry1369 : certified 1850761905504897 1834684474896000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1370 : certified 63819376051893 61156149163200 [29, 47] := branch (tc entry1369 (ce (by decide)))

private lemma entry1371 : certified 176784975213 160514827200 [19, 29, 47] := branch (tc entry1368 (tc entry1370 (ce (by decide))))

private lemma entry1372 : certified 1655944862820171 1637251301280000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1373 : certified 57101546993799 54575043376000 [29, 47] := branch (tc entry1372 (ce (by decide)))

private lemma entry1374 : certified 3005344578621 2728752168800 [19, 29, 47] := branch (tc entry1373 (ce (by decide)))

private lemma entry1375 : certified 124509 106400 [17, 19, 29, 47] := branch (tc entry1321 (tc entry1340 (tc entry1355 (tc entry1365 (tc entry1371 (tc entry1374 (ce (by decide))))))))

private lemma entry1376 : certified 12829033833 12648960000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1377 : certified 372041981157 367241472000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1378 : certified 10789217453553 10650424320000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1379 : certified 312887306153037 308862726912000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1380 : certified 442380477 421632000 [29, 47] := branch (tc entry1376 (tc entry1377 (tc entry1378 (tc entry1379 (ce (by decide))))))

private lemma entry1381 : certified 243751642827 240962688000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1382 : certified 7068797641983 6995950041600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1383 : certified 204995131617507 202890583296000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1384 : certified 5944858816907703 5883834947673600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1385 : certified 8405229063 8032089600 [29, 47] := branch (tc entry1381 (tc entry1382 (tc entry1383 (tc entry1384 (ce (by decide))))))

private lemma entry1386 : certified 4631281213713 4578923520000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1387 : certified 134307155197677 132941412864000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1388 : certified 3894907500732633 3855453603840000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1389 : certified 159699352197 152630784000 [29, 47] := branch (tc entry1386 (tc entry1387 (tc entry1388 (ce (by decide)))))

private lemma entry1390 : certified 87994343060547 87000179328000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1391 : certified 2551835948755863 2525905206489600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1392 : certified 3034287691743 2900005977600 [29, 47] := branch (tc entry1390 (tc entry1391 (ce (by decide))))

private lemma entry1393 : certified 1671892518150393 1653004039680000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1394 : certified 57651466143117 55100134656000 [29, 47] := branch (tc entry1393 (ce (by decide)))

private lemma entry1395 : certified 23283183 21081600 [19, 29, 47] := branch (tc entry1380 (tc entry1385 (tc entry1389 (tc entry1392 (tc entry1394 (ce (by decide)))))))

private lemma entry1396 : certified 218093575161 215735040000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1397 : certified 6324713679669 6263507328000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1398 : certified 183416696710401 181648903680000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1399 : certified 5319084204601629 5267825397888000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1400 : certified 7520468109 7191168000 [29, 47] := branch (tc entry1396 (tc entry1397 (tc entry1398 (tc entry1399 (ce (by decide))))))

private lemma entry1401 : certified 4143777928059 4109752512000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1402 : certified 120169559913711 119319814598400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1403 : certified 3484917237497619 3460411615104000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1404 : certified 142888894071 136991750400 [29, 47] := branch (tc entry1401 (tc entry1402 (tc entry1403 (ce (by decide)))))

private lemma entry1405 : certified 78731780633121 78096084480000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1406 : certified 2283221638360509 2267389652736000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1407 : certified 2714888987349 2603202816000 [29, 47] := branch (tc entry1405 (tc entry1406 (ce (by decide))))

private lemma entry1408 : certified 1495903832029299 1483836391872000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1409 : certified 51582890759631 49461213062400 [29, 47] := branch (tc entry1408 (ce (by decide)))

private lemma entry1410 : certified 395814111 359558400 [19, 29, 47] := branch (tc entry1400 (tc entry1404 (tc entry1407 (tc entry1409 (ce (by decide))))))

private lemma entry1411 : certified 3707590777737 3668198400000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1412 : certified 107520132554373 106500026880000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1413 : certified 3118083844076817 3088623052800000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1414 : certified 127847957853 122273280000 [29, 47] := branch (tc entry1411 (tc entry1412 (tc entry1413 (ce (by decide)))))

private lemma entry1415 : certified 70444224777003 69879179520000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1416 : certified 2042882518533087 2028825512064000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1417 : certified 2429111199207 2329305984000 [29, 47] := branch (tc entry1415 (tc entry1416 (ce (by decide))))

private lemma entry1418 : certified 1338440270763057 1327887820800000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1419 : certified 46153112784933 44262927360000 [29, 47] := branch (tc entry1418 (ce (by decide)))

private lemma entry1420 : certified 6728839887 6113664000 [19, 29, 47] := branch (tc entry1414 (tc entry1417 (tc entry1419 (ce (by decide)))))

private lemma entry1421 : certified 63029043221529 62360075520000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1422 : certified 1827842253424341 1810520859264000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1423 : certified 2173415283501 2078669184000 [29, 47] := branch (tc entry1421 (tc entry1422 (ce (by decide))))

private lemma entry1424 : certified 1197551821209051 1187959438656000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1425 : certified 41294890386519 39598647955200 [29, 47] := branch (tc entry1424 (ce (by decide)))

private lemma entry1426 : certified 114390278079 103933459200 [19, 29, 47] := branch (tc entry1423 (tc entry1425 (ce (by decide))))

private lemma entry1427 : certified 1071493734765993 1060121986560000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1428 : certified 36948059819517 35337399552000 [29, 47] := branch (tc entry1427 (ce (by decide)))

private lemma entry1429 : certified 1944634727343 1766869977600 [19, 29, 47] := branch (tc entry1428 (ce (by decide)))

private lemma entry1430 : certified 1369599 1171200 [17, 19, 29, 47] := branch (tc entry1395 (tc entry1410 (tc entry1420 (tc entry1426 (tc entry1429 (ce (by decide)))))))

private lemma entry1431 : certified 141119372163 139147200000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1432 : certified 4092461792727 4039907040000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1433 : certified 118681391989083 117161942400000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1434 : certified 3441760367683407 3397700967840000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1435 : certified 4866185247 4638240000 [29, 47] := branch (tc entry1431 (tc entry1432 (tc entry1433 (tc entry1434 (ce (by decide))))))

private lemma entry1436 : certified 2681268071097 2650754160000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1437 : certified 77756774061813 76960229112000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1438 : certified 2254946447792577 2231935002720000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1439 : certified 92457519693 88358472000 [29, 47] := branch (tc entry1436 (tc entry1437 (tc entry1438 (ce (by decide)))))

private lemma entry1440 : certified 50944093350843 50371286400000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1441 : certified 1477378707174447 1462446348480000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1442 : certified 1756692874167 1679042880000 [29, 47] := branch (tc entry1440 (tc entry1441 (ce (by decide))))

private lemma entry1443 : certified 967937773666017 957061398960000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1444 : certified 33377164609173 31902046632000 [29, 47] := branch (tc entry1443 (ce (by decide)))

private lemma entry1445 : certified 256115013 231912000 [19, 29, 47] := branch (tc entry1435 (tc entry1439 (tc entry1442 (tc entry1444 (ce (by decide))))))

private lemma entry1446 : certified 2399029326771 2373232800000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1447 : certified 69571850476359 68902858960000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1448 : certified 2017583663814411 1998262017600000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1449 : certified 82725149199 79107760000 [29, 47] := branch (tc entry1446 (tc entry1447 (tc entry1448 (ce (by decide)))))

private lemma entry1450 : certified 45581557208649 45210084840000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1451 : certified 1321865159050821 1312599463188000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1452 : certified 1571777834781 1507002828000 [29, 47] := branch (tc entry1450 (tc entry1451 (ce (by decide))))

private lemma entry1453 : certified 866049586964331 859110273600000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1454 : certified 29863778860839 28637009120000 [29, 47] := branch (tc entry1453 (ce (by decide)))

private lemma entry1455 : certified 4353955221 3955388000 [19, 29, 47] := branch (tc entry1449 (tc entry1452 (tc entry1454 (ce (by decide)))))

private lemma entry1456 : certified 40783498555107 40352688000000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1457 : certified 1182721458098103 1171573041600000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1458 : certified 1406327536383 1345089600000 [29, 47] := branch (tc entry1456 (tc entry1457 (ce (by decide))))

private lemma entry1459 : certified 774886472547033 768718706400000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1460 : certified 26720223191277 25623956880000 [29, 47] := branch (tc entry1459 (ce (by decide)))

private lemma entry1461 : certified 74017238757 67254480000 [19, 29, 47] := branch (tc entry1458 (tc entry1460 (ce (by decide))))

private lemma entry1462 : certified 693319475436819 686003426400000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1463 : certified 23907568118511 22866780880000 [29, 47] := branch (tc entry1462 (ce (by decide)))

private lemma entry1464 : certified 1258293058869 1143339044000 [19, 29, 47] := branch (tc entry1463 (ce (by decide)))

private lemma entry1465 : certified 15065589 12884000 [17, 19, 29, 47] := branch (tc entry1445 (tc entry1455 (tc entry1461 (tc entry1464 (ce (by decide))))))

private lemma entry1466 : certified 1552313093793 1530627840000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1467 : certified 45017079719997 44439228288000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1468 : certified 1305495311879913 1288788641280000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1469 : certified 53528037717 51020928000 [29, 47] := branch (tc entry1466 (tc entry1467 (tc entry1468 (ce (by decide)))))

private lemma entry1470 : certified 29493948782067 29158460352000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1471 : certified 855324514679943 846567298886400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1472 : certified 1017032716623 971948678400 [29, 47] := branch (tc entry1470 (tc entry1471 (ce (by decide))))

private lemma entry1473 : certified 560385026859273 554087278080000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1474 : certified 19323621615837 18469575936000 [29, 47] := branch (tc entry1473 (ce (by decide)))

private lemma entry1475 : certified 2817265143 2551046400 [19, 29, 47] := branch (tc entry1469 (tc entry1472 (tc entry1474 (ce (by decide)))))

private lemma entry1476 : certified 26389322594481 26105708160000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1477 : certified 765290355239949 757935726912000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1478 : certified 909976641189 870190272000 [29, 47] := branch (tc entry1476 (tc entry1477 (ce (by decide))))

private lemma entry1479 : certified 501397129295139 497313740448000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1480 : certified 17289556182591 16577124681600 [29, 47] := branch (tc entry1479 (ce (by decide)))

private lemma entry1481 : certified 47893507431 43509513600 [19, 29, 47] := branch (tc entry1478 (tc entry1480 (ce (by decide))))

private lemma entry1482 : certified 448618484106177 443882073600000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1483 : certified 15469602900213 14796069120000 [29, 47] := branch (tc entry1482 (ce (by decide)))

private lemma entry1484 : certified 8523751198017363 8455953502080000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1485 : certified 293922455104047 281865116736000 [29, 47] := branch (tc entry1484 (ce (by decide)))

private lemma entry1486 : certified 814189626327 739803456000 [19, 29, 47] := branch (tc entry1483 (tc entry1485 (ce (by decide))))

private lemma entry1487 : certified 7626514229805009 7546080286080000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1488 : certified 262983249303621 251536009536000 [29, 47] := branch (tc entry1487 (ce (by decide)))

private lemma entry1489 : certified 13841223647559 12576800476800 [19, 29, 47] := branch (tc entry1488 (ce (by decide)))

private lemma entry1490 : certified 165721479 141724800 [17, 19, 29, 47] := branch (tc entry1475 (tc entry1481 (tc entry1486 (tc entry1489 (ce (by decide))))))

private lemma entry1491 : certified 17075444031723 16836914880000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1492 : certified 495187876919967 488831762016000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1493 : certified 588808414887 561230496000 [29, 47] := branch (tc entry1491 (tc entry1492 (ce (by decide))))

private lemma entry1494 : certified 324433436602737 320743228464000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1495 : certified 11187359882853 10691440948800 [29, 47] := branch (tc entry1494 (ce (by decide)))

private lemma entry1496 : certified 6164235295452003 6094963186560000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1497 : certified 212559837774207 203165439552000 [29, 47] := branch (tc entry1496 (ce (by decide)))

private lemma entry1498 : certified 30989916573 28061524800 [19, 29, 47] := branch (tc entry1493 (tc entry1495 (tc entry1497 (ce (by decide)))))

private lemma entry1499 : certified 290282548539291 287162937120000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1500 : certified 8418193907639439 8337297274384000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1501 : certified 10009743053079 9572097904000 [29, 47] := branch (tc entry1499 (tc entry1500 (ce (by decide))))

private lemma entry1502 : certified 5515368422246529 5470453952136000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1503 : certified 190185118008501 182348465071200 [29, 47] := branch (tc entry1502 (ce (by decide)))

private lemma entry1504 : certified 526828581741 478604895200 [19, 29, 47] := branch (tc entry1501 (tc entry1503 (ce (by decide))))

private lemma entry1505 : certified 4934803325167947 4882705315200000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1506 : certified 170165631902343 162756843840000 [29, 47] := branch (tc entry1505 (ce (by decide)))

private lemma entry1507 : certified 8956085889597 8137842192000 [19, 29, 47] := branch (tc entry1506 (ce (by decide)))

private lemma entry1508 : certified 1822936269 1558973600 [17, 19, 29, 47] := branch (tc entry1498 (tc entry1504 (tc entry1507 (ce (by decide)))))

private lemma entry1509 : certified 187829884348953 185206072320000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1510 : certified 5447066646119637 5377149633024000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1511 : certified 6476892563757 6173535744000 [29, 47] := branch (tc entry1509 (tc entry1510 (ce (by decide))))

private lemma entry1512 : certified 3568767802630107 3528175677696000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1513 : certified 123060958711383 117605855923200 [29, 47] := branch (tc entry1512 (ce (by decide)))

private lemma entry1514 : certified 340889082303 308676787200 [19, 29, 47] := branch (tc entry1511 (tc entry1513 (ce (by decide))))

private lemma entry1515 : certified 3193108033932201 3158792455680000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1516 : certified 110107173583869 105293081856000 [29, 47] := branch (tc entry1515 (ce (by decide)))

private lemma entry1517 : certified 5795114399151 5264654092800 [19, 29, 47] := branch (tc entry1516 (ce (by decide)))

private lemma entry1518 : certified 20052298959 17148710400 [17, 19, 29, 47] := branch (tc entry1514 (tc entry1517 (ce (by decide))))

private lemma entry1519 : certified 2066128727838483 2037266804160000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1520 : certified 71245818201327 67908893472000 [29, 47] := branch (tc entry1519 (ce (by decide)))

private lemma entry1521 : certified 3749779905333 3395444673600 [19, 29, 47] := branch (tc entry1520 (ce (by decide)))

private lemma entry1522 : certified 220575288549 188635815200 [17, 19, 29, 47] := branch (tc entry1521 (ce (by decide)))

private lemma entry1523 : certified 1029 800 [11, 17, 19, 29, 47] := branch (tc entry1296 (tc entry1375 (tc entry1430 (tc entry1465 (tc entry1490 (tc entry1508 (tc entry1518 (tc entry1522 (ce (by decide))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1524 : safe 34882249017 34848921600 1 49 48 :=
  scan_sound 34882249017 34848921600 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1525 : safe 34882249017 34848921600 1 145 48 :=
  scan_sound 34882249017 34848921600 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1526 : safe 34882249017 34848921600 1 241 48 :=
  scan_sound 34882249017 34848921600 1 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1527 : safe 34882249017 34848921600 1 337 48 :=
  scan_sound 34882249017 34848921600 1 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1528 : safe 34882249017 34848921600 1 433 48 :=
  scan_sound 34882249017 34848921600 1 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1529 : safe 34882249017 34848921600 1 529 48 :=
  scan_sound 34882249017 34848921600 1 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1530 : safe 34882249017 34848921600 1 625 48 :=
  scan_sound 34882249017 34848921600 1 625 [(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1531 : safe 34882249017 34848921600 1 721 48 :=
  scan_sound 34882249017 34848921600 1 721 [(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1532 : safe 34882249017 34848921600 1 817 48 :=
  scan_sound 34882249017 34848921600 1 817 [(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1533 : safe 34882249017 34848921600 1 913 48 :=
  scan_sound 34882249017 34848921600 1 913 [(11,0),(3,0),(7,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1534 : safe 34882249017 34848921600 1 1009 48 :=
  scan_sound 34882249017 34848921600 1 1009 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(21,0),(9099132004609,0),(3,0),(5,0),(7,0),(3,0),(7507587693119,0),(399,0),(3,0),(11,0),(1551797476711,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(51,0),(3,0),(21,0),(3255790621663,0),(3,0),(2929908090947,0),(7,0),(3,0),(5132611195253,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1535 : safe 34882249017 34848921600 1 1105 48 :=
  scan_sound 34882249017 34848921600 1 1105 [(5,0),(3,0),(12342671109551,0),(11,0),(3,0),(5,0),(10321431187927,0),(3,0),(19,0),(9897335878633,0),(3,0),(7,0),(8454340243171,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(927320510309,0),(314531003803,0),(3,0),(13,0),(19,0),(3,0),(8198090537393,0),(5,0),(3,0),(7,0),(2524115517529,0),(3,0),(5,0),(11,0),(3,0),(12864587202839,0),(7,0),(3,0),(33,0),(29,0),(3,0),(8260912124963,0),(5,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1536 : safe 34882249017 34848921600 1 1201 48 :=
  scan_sound 34882249017 34848921600 1 1201 [(7283892837259,0),(3,0),(5,0),(17,0),(3,0),(7,0),(11278921077943,0),(3,0),(609,0),(23,0),(3,0),(51,0),(5,0),(3,0),(111771835271,0),(231,0),(3,0),(5,0),(5648017679407,0),(3,0),(17,0),(11,0),(3,0),(29,0),(499021389691,0),(3,0),(7,0),(5,0),(3,0),(21,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(7178053784567,0),(3710637326821,0),(3,0),(7239335243273,0),(5,0),(3,0),(2118560380931,0),(969,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1537 : safe 34882249017 34848921600 1 1297 48 :=
  scan_sound 34882249017 34848921600 1 1297 [(33,0),(3,0),(21,0),(3335114090653,0),(3,0),(5688554599937,0),(7,0),(3,0),(13,0),(5,0),(3,0),(33,0),(11145300758179,0),(3,0),(5,0),(1571724085717,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(15772857563819,0),(29,0),(3,0),(57,0),(37,0),(3,0),(275537530583,0),(5,0),(3,0),(7,0),(3111499879039,0),(3,0),(5,0),(19,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1538 : safe 34882249017 34848921600 1 1393 48 :=
  scan_sound 34882249017 34848921600 1 1393 [(7,0),(3,0),(11,0),(21,0),(3,0),(23,0),(5,0),(3,0),(141,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(15012639582133,0),(3,0),(357,0),(33,0),(3,0),(890211277523,0),(5,0),(3,0),(15827847480581,0),(11,0),(3,0),(5,0),(8416945068397,0),(3,0),(33,0),(10128423811303,0),(3,0),(31,0),(12201305777401,0),(3,0),(7,0),(5,0),(3,0),(13,0),(10372670635429,0),(3,0),(5,0),(7,0),(3,0),(57,0),(21,0),(3,0),(5919390554357,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1539 : safe 34882249017 34848921600 1 1489 48 :=
  scan_sound 34882249017 34848921600 1 1489 [(7357400825131,0),(3,0),(7463453327663,0),(5,0),(3,0),(2326015637441,0),(19,0),(3,0),(5,0),(11,0),(3,0),(21,0),(17,0),(3,0),(37,0),(7,0),(3,0),(515658853433,0),(5,0),(3,0),(11,0),(11455571265889,0),(3,0),(5,0),(29,0),(3,0),(23,0),(14183755080013,0),(3,0),(7,0),(10293858561991,0),(3,0),(21,0),(5,0),(3,0),(14031928409501,0),(7,0),(3,0),(5,0),(147,0),(3,0),(7872879439529,0),(11,0),(3,0),(19,0),(10191418215121,0),(3,0),(33,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1540 : safe 34882249017 34848921600 1 1585 48 :=
  scan_sound 34882249017 34848921600 1 1585 [(5,0),(3,0),(7,0),(37,0),(3,0),(5,0),(2397,0),(3,0),(7902407700059,0),(7,0),(3,0),(15652821495437,0),(21,0),(3,0),(8002068641543,0),(5,0),(3,0),(6505099092761,0),(15383039272879,0),(3,0),(5,0),(33,0),(3,0),(7,0),(23,0),(3,0),(21,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(11481099617587,0),(3,0),(11,0),(10212259649893,0),(3,0),(2857314781577,0),(18959744129311,0),(3,0),(7,0),(5,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1541 : safe 34882249017 34848921600 1 1681 48 :=
  scan_sound 34882249017 34848921600 1 1681 [(41,0),(3,0),(5,0),(7,0),(3,0),(19,0),(231,0),(3,0),(8934503743547,0),(51,0),(3,0),(13,0),(5,0),(3,0),(57,0),(29,0),(3,0),(5,0),(17,0),(3,0),(21,0),(2610166086433,0),(3,0),(11,0),(7,0),(3,0),(51,0),(5,0),(3,0),(37,0),(14468630443399,0),(3,0),(5,0),(57,0),(3,0),(17,0),(7349268528403,0),(3,0),(7,0),(33,0),(3,0),(41,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1542 : safe 34882249017 34848921600 1 1777 48 :=
  scan_sound 34882249017 34848921600 1 1777 [(21,0),(3,0),(13,0),(7165413938173,0),(3,0),(20350986319457,0),(17749934333431,0),(3,0),(11,0),(5,0),(3,0),(7,0),(51,0),(3,0),(5,0),(13,0),(3,0),(2893053233369,0),(7,0),(3,0),(23,0),(17,0),(3,0),(57,0),(5,0),(3,0),(31,0),(5826167498989,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(231,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(2793,0),(3,0),(5,0),(18235346296177,0),(3,0),(11161262170229,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1543 : safe 34882249017 34848921600 1 1873 48 :=
  scan_sound 34882249017 34848921600 1 1873 [(3300143936683,0),(3,0),(96466773167,0),(141,0),(3,0),(7,0),(5,0),(3,0),(21,0),(31,0),(3,0),(5,0),(7,0),(3,0),(2462812392359,0),(11,0),(3,0),(11762594756537,0),(23,0),(3,0),(957,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(21,0),(3314075409223,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(9629527738391,0),(12247644917509,0),(3,0),(5,0),(19,0),(3,0),(37,0),(13,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1544 : safe 34882249017 34848921600 1 1969 48 :=
  scan_sound 34882249017 34848921600 1 1969 [(11,0),(3,0),(987,0),(5,0),(3,0),(33,0),(7,0),(3,0),(5,0),(21,0),(3,0),(11,0),(22641770484163,0),(3,0),(16016400384647,0),(11309224157941,0),(3,0),(3201782566553,0),(5,0),(3,0),(7,0),(169868472769,0),(3,0),(5,0),(18917196066427,0),(3,0),(43,0),(7,0),(3,0),(19722388771217,0),(609,0),(3,0),(19,0),(5,0),(3,0),(51,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(17812735212703,0),(3,0),(11,0),(29,0),(3,0),(8039742551093,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1545 : safe 34882249017 34848921600 1 2065 14 :=
  scan_sound 34882249017 34848921600 1 2065 [(5,0),(3,0),(7319146073711,0),(19,0),(3,0),(5,0),(31,0),(3,0),(13263419230139,0),(18317424175273,0),(3,0),(87,0),(627,0),(3,0)] (by decide)
private lemma entry1546 : barrier 34882249017 34848921600 1 := block (n:=1022) (join (join (join (join entry1524 entry1525) (join entry1526 (join entry1527 entry1528))) (join (join entry1529 (join entry1530 entry1531)) (join entry1532 (join entry1533 entry1534)))) (join (join (join entry1535 entry1536) (join entry1537 (join entry1538 entry1539))) (join (join entry1540 (join entry1541 entry1542)) (join entry1543 (join entry1544 entry1545))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1547 : safe 34882249017 34848921600 2 49 48 :=
  scan_sound 34882249017 34848921600 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1548 : safe 34882249017 34848921600 2 145 48 :=
  scan_sound 34882249017 34848921600 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1549 : safe 34882249017 34848921600 2 241 48 :=
  scan_sound 34882249017 34848921600 2 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1550 : safe 34882249017 34848921600 2 337 48 :=
  scan_sound 34882249017 34848921600 2 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1551 : safe 34882249017 34848921600 2 433 48 :=
  scan_sound 34882249017 34848921600 2 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(17,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1552 : safe 34882249017 34848921600 2 529 48 :=
  scan_sound 34882249017 34848921600 2 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(19,0),(7,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(11,0),(3,0),(0,0),(19,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1553 : safe 34882249017 34848921600 2 625 48 :=
  scan_sound 34882249017 34848921600 2 625 [(5,0),(3,0),(17,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(23,0),(3,0),(11,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(13,0),(0,0),(3,0),(5,0),(17,0),(3,0),(0,0),(19,0),(3,0),(7,0),(0,0),(3,0),(23,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1554 : safe 34882249017 34848921600 2 721 48 :=
  scan_sound 34882249017 34848921600 2 721 [(7,0),(3,0),(5,0),(0,0),(3,0),(17,0),(0,0),(3,0),(11,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(0,0),(3,0),(7,0),(13,0),(3,0),(0,0),(17,0),(3,0),(11,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1555 : safe 34882249017 34848921600 2 817 48 :=
  scan_sound 34882249017 34848921600 2 817 [(19,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1556 : safe 34882249017 34848921600 2 913 48 :=
  scan_sound 34882249017 34848921600 2 913 [(11,0),(3,0),(7,0),(0,0),(3,0),(13,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(23,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(11,0),(3,0),(0,0),(5,0),(3,0),(23,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(17,0),(3,0),(19,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1557 : safe 34882249017 34848921600 2 1009 48 :=
  scan_sound 34882249017 34848921600 2 1009 [(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(0,0),(3,0),(17,0),(0,0),(3,0),(7,0),(5,0),(3,0),(5278814615824459,0),(11550044250282259,0),(3,0),(5,0),(7,0),(3,0),(21,0),(2155247850699211,0),(3,0),(11,0),(4942003763077219,0),(3,0),(29,0),(5,0),(3,0),(13,0),(23,0),(3,0),(5,0),(21,0),(3,0),(12227232037918339,0),(3539368700763091,0),(3,0),(12362753175595051,0),(7,0),(3,0),(21,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1558 : safe 34882249017 34848921600 2 1105 48 :=
  scan_sound 34882249017 34848921600 2 1105 [(5,0),(3,0),(57,0),(11,0),(3,0),(5,0),(21,0),(3,0),(19,0),(6485354426171971,0),(3,0),(7,0),(21,0),(3,0),(11,0),(5,0),(3,0),(17,0),(7,0),(3,0),(5,0),(31,0),(3,0),(57,0),(14113730776013851,0),(3,0),(13,0),(19,0),(3,0),(358705550825011,0),(5,0),(3,0),(7,0),(21,0),(3,0),(5,0),(11,0),(3,0),(7693571413220419,0),(7,0),(3,0),(21,0),(29,0),(3,0),(9792836794496491,0),(5,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1559 : safe 34882249017 34848921600 2 1201 48 :=
  scan_sound 34882249017 34848921600 2 1201 [(21,0),(3,0),(5,0),(17,0),(3,0),(7,0),(21,0),(3,0),(1925657030975131,0),(23,0),(3,0),(57,0),(5,0),(3,0),(21,0),(4067992859034619,0),(3,0),(5,0),(11435183326740211,0),(3,0),(17,0),(11,0),(3,0),(29,0),(10368516971242459,0),(3,0),(7,0),(5,0),(3,0),(106778177505139,0),(13,0),(3,0),(5,0),(7,0),(3,0),(31,0),(19,0),(3,0),(8696386374899971,0),(15230029769174299,0),(3,0),(21,0),(5,0),(3,0),(15254412074967979,0),(14057578309420339,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1560 : safe 34882249017 34848921600 2 1297 48 :=
  scan_sound 34882249017 34848921600 2 1297 [(21,0),(3,0),(12327550004300659,0),(57,0),(3,0),(17559903028707091,0),(7,0),(3,0),(13,0),(5,0),(3,0),(6706043733737419,0),(7389246503729899,0),(3,0),(5,0),(21,0),(3,0),(11,0),(31,0),(3,0),(7,0),(13,0),(3,0),(17,0),(5,0),(3,0),(19,0),(7,0),(3,0),(5,0),(23,0),(3,0),(14425734250584379,0),(29,0),(3,0),(21,0),(37,0),(3,0),(1762224410066371,0),(5,0),(3,0),(7,0),(21,0),(3,0),(5,0),(19,0),(3,0),(13,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1561 : safe 34882249017 34848921600 2 1393 48 :=
  scan_sound 34882249017 34848921600 2 1393 [(7,0),(3,0),(11,0),(17517255394329259,0),(3,0),(23,0),(5,0),(3,0),(21,0),(17,0),(3,0),(5,0),(13,0),(3,0),(7,0),(21,0),(3,0),(2528018442835171,0),(618636293981299,0),(3,0),(18716987763033931,0),(5,0),(3,0),(147,0),(11,0),(3,0),(5,0),(12303200875739851,0),(3,0),(2793,0),(21,0),(3,0),(31,0),(21950769170943139,0),(3,0),(7,0),(5,0),(3,0),(13,0),(12086944862860699,0),(3,0),(5,0),(7,0),(3,0),(21,0),(8282270929348531,0),(3,0),(9063403760841211,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1562 : safe 34882249017 34848921600 2 1489 48 :=
  scan_sound 34882249017 34848921600 2 1489 [(57,0),(3,0),(399,0),(5,0),(3,0),(14867572431661459,0),(19,0),(3,0),(5,0),(11,0),(3,0),(14616194961839179,0),(17,0),(3,0),(37,0),(7,0),(3,0),(21,0),(5,0),(3,0),(11,0),(57,0),(3,0),(5,0),(29,0),(3,0),(23,0),(19607111185383691,0),(3,0),(7,0),(147,0),(3,0),(13734368277848251,0),(5,0),(3,0),(5030483491845739,0),(7,0),(3,0),(5,0),(22885381953863131,0),(3,0),(10700074250735299,0),(11,0),(3,0),(19,0),(21,0),(3,0),(14807032921820731,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1563 : safe 34882249017 34848921600 2 1585 48 :=
  scan_sound 34882249017 34848921600 2 1585 [(5,0),(3,0),(7,0),(37,0),(3,0),(5,0),(9522148580146051,0),(3,0),(25851466056629659,0),(7,0),(3,0),(399,0),(12926297998672939,0),(3,0),(8836019292239011,0),(5,0),(3,0),(21,0),(21,0),(3,0),(5,0),(24698145181364371,0),(3,0),(7,0),(23,0),(3,0),(8119860368328211,0),(11,0),(3,0),(31,0),(5,0),(3,0),(17,0),(13,0),(3,0),(5,0),(14477489627962891,0),(3,0),(11,0),(21,0),(3,0),(14482801545814531,0),(29379308674804819,0),(3,0),(7,0),(5,0),(3,0),(23,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1564 : safe 34882249017 34848921600 2 1681 48 :=
  scan_sound 34882249017 34848921600 2 1681 [(41,0),(3,0),(5,0),(7,0),(3,0),(19,0),(2544490877773891,0),(3,0),(23575071912725851,0),(26451565958827459,0),(3,0),(13,0),(5,0),(3,0),(33858260922922339,0),(29,0),(3,0),(5,0),(17,0),(3,0),(57,0),(845582726473171,0),(3,0),(11,0),(7,0),(3,0),(1029,0),(5,0),(3,0),(37,0),(18297714802488739,0),(3,0),(5,0),(21,0),(3,0),(17,0),(23650701919893451,0),(3,0),(7,0),(399,0),(3,0),(41,0),(5,0),(3,0),(29,0),(7,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1565 : safe 34882249017 34848921600 2 1777 48 :=
  scan_sound 34882249017 34848921600 2 1777 [(11409215303381371,0),(3,0),(13,0),(24279786275849131,0),(3,0),(21,0),(21,0),(3,0),(11,0),(5,0),(3,0),(7,0),(21,0),(3,0),(5,0),(13,0),(3,0),(27106462507012579,0),(7,0),(3,0),(23,0),(17,0),(3,0),(5303245555985371,0),(5,0),(3,0),(31,0),(2793,0),(3,0),(5,0),(11,0),(3,0),(7,0),(19,0),(3,0),(13023549928881451,0),(43,0),(3,0),(17,0),(5,0),(3,0),(11,0),(33939853510080979,0),(3,0),(5,0),(8483043687806131,0),(3,0),(21,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1566 : safe 34882249017 34848921600 2 1873 48 :=
  scan_sound 34882249017 34848921600 2 1873 [(399,0),(3,0),(28777953086557171,0),(34062691678481899,0),(3,0),(7,0),(5,0),(3,0),(21771292252073179,0),(31,0),(3,0),(5,0),(7,0),(3,0),(21,0),(11,0),(3,0),(57,0),(23,0),(3,0),(21,0),(5,0),(3,0),(19,0),(17,0),(3,0),(5,0),(41,0),(3,0),(1599093546784819,0),(3919220359268131,0),(3,0),(13,0),(7,0),(3,0),(29,0),(5,0),(3,0),(57,0),(31693036658122459,0),(3,0),(5,0),(19,0),(3,0),(37,0),(13,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1567 : safe 34882249017 34848921600 2 1969 48 :=
  scan_sound 34882249017 34848921600 2 1969 [(11,0),(3,0),(40518149567048371,0),(5,0),(3,0),(40588299197215699,0),(7,0),(3,0),(5,0),(57,0),(3,0),(11,0),(19208088793928491,0),(3,0),(21,0),(21,0),(3,0),(29336296799076451,0),(5,0),(3,0),(7,0),(21,0),(3,0),(5,0),(35158516560071131,0),(3,0),(43,0),(7,0),(3,0),(147,0),(44532508778569699,0),(3,0),(19,0),(5,0),(3,0),(1029,0),(13,0),(3,0),(5,0),(23,0),(3,0),(7,0),(21,0),(3,0),(11,0),(29,0),(3,0),(57,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1568 : safe 34882249017 34848921600 2 2065 14 :=
  scan_sound 34882249017 34848921600 2 2065 [(5,0),(3,0),(21,0),(19,0),(3,0),(5,0),(31,0),(3,0),(21,0),(21,0),(3,0),(29422983324209611,0),(38674558569529579,0),(3,0)] (by decide)
private lemma entry1569 : barrier 34882249017 34848921600 2 := block (n:=1022) (join (join (join (join entry1547 entry1548) (join entry1549 (join entry1550 entry1551))) (join (join entry1552 (join entry1553 entry1554)) (join entry1555 (join entry1556 entry1557)))) (join (join (join entry1558 entry1559) (join entry1560 (join entry1561 entry1562))) (join (join entry1563 (join entry1564 entry1565)) (join entry1566 (join entry1567 entry1568))))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1570 : safe 34882249017 34848921600 3 49 48 :=
  scan_sound 34882249017 34848921600 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1571 : safe 34882249017 34848921600 3 145 48 :=
  scan_sound 34882249017 34848921600 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1572 : safe 34882249017 34848921600 3 241 48 :=
  scan_sound 34882249017 34848921600 3 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1573 : safe 34882249017 34848921600 3 337 38 :=
  scan_sound 34882249017 34848921600 3 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0)] (by decide)
private lemma entry1574 : barrier 34882249017 34848921600 3 := block (n:=182) (join (join entry1570 entry1571) (join entry1572 entry1573)) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1575 : safe 34882249017 34848921600 4 49 38 :=
  scan_sound 34882249017 34848921600 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma entry1576 : barrier 34882249017 34848921600 4 := block (n:=38) entry1575 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma entry1577 : safe 34882249017 34848921600 5 49 4 :=
  scan_sound 34882249017 34848921600 5 49 [(7,0),(3,0),(0,0),(5,0)] (by decide)
private lemma entry1578 : barrier 34882249017 34848921600 5 := block (n:=4) entry1577 (by decide)
private lemma entry1579 : barrier 34882249017 34848921600 6 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma entry1580 : certified 34882249017 34848921600 [] := by
  intro _ _
  refine ⟨by decide,fun _ => openKeys 0 (by decide),?_⟩
  intro a lo hi
  interval_cases a
  · exact entry1546
  · exact entry1569
  · exact entry1574
  · exact entry1576
  · exact entry1578
  · exact entry1579

private lemma entry1581 : certified 742175511 726019200 [47] := branch (tc entry1580 (tc (fun _=>quick 145994941397 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 21 0 (by decide)) (ce (by decide)))))))

private lemma entry1582 : certified 21523089819 21078757440 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1583 : certified 624169604751 611308166400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1584 : certified 18100918537779 17727961026240 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1585 : certified 524926637595591 514110893961600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1586 : certified 25592259 24200640 [29, 47] := branch (tc entry1581 (tc entry1582 (tc entry1583 (tc entry1584 (tc entry1585 (ce (by decide)))))))

private lemma entry1587 : certified 14101334709 13830665760 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1588 : certified 408938706561 401550329232 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1589 : certified 11859222490269 11645420569920 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1590 : certified 343917452217801 337717657549872 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1591 : certified 486252921 461022192 [29, 47] := branch (tc entry1587 (tc entry1588 (tc entry1589 (tc entry1590 (ce (by decide))))))

private lemma entry1592 : certified 267925359471 262818950400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1593 : certified 7769835424659 7630510193280 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1594 : certified 225325227315111 221293556236800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1595 : certified 6534431592138219 6417521891498880 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1596 : certified 9238805499 8760631680 [29, 47] := branch (tc entry1592 (tc entry1593 (tc entry1594 (tc entry1595 (ce (by decide))))))

private lemma entry1597 : certified 5090581829949 4993596358560 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1598 : certified 147626873068521 144980747610192 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1599 : certified 4281179318987109 4204608133907520 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1600 : certified 175537304481 166453211952 [29, 47] := branch (tc entry1597 (tc entry1598 (tc entry1599 (ce (by decide)))))

private lemma entry1601 : certified 96721054769031 94878367113600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1602 : certified 2804910588301899 2754635258531520 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1603 : certified 3335208785139 3162612237120 [29, 47] := branch (tc entry1601 (tc entry1602 (ce (by decide))))

private lemma entry1604 : certified 1837700040611589 1802689011459360 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1605 : certified 63368966917641 60089633715312 [29, 47] := branch (tc entry1604 (ce (by decide)))

private lemma entry1606 : certified 1346961 1210032 [19, 29, 47] := branch (tc entry1586 (tc entry1591 (tc entry1596 (tc entry1600 (tc entry1603 (tc entry1605 (ce (by decide))))))))

private lemma entry1607 : certified 12616983687 12382660800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1608 : certified 365892526923 359509918560 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1609 : certified 10610883280767 10426200393600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1610 : certified 307715615142243 302360224169760 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1611 : certified 435068403 412755360 [29, 47] := branch (tc entry1607 (tc entry1608 (tc entry1609 (tc entry1610 (ce (by decide))))))

private lemma entry1612 : certified 239722690053 235889688240 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1613 : certified 6951958011537 6848663948568 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1614 : certified 201606782334573 198619117498080 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1615 : certified 5846596687702617 5759962270433928 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1616 : certified 8266299657 7862989608 [29, 47] := branch (tc entry1612 (tc entry1613 (tc entry1614 (tc entry1615 (ce (by decide))))))

private lemma entry1617 : certified 4554731111007 4482523209600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1618 : certified 132087202219203 130142590518720 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1619 : certified 3830528864356887 3774284542483200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1620 : certified 157059693483 149417440320 [29, 47] := branch (tc entry1617 (tc entry1618 (tc entry1619 (ce (by decide)))))

private lemma entry1621 : certified 86539891109133 85168560115440 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1622 : certified 2509656842164857 2472727195351608 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1623 : certified 2984134176177 2838952003848 [29, 47] := branch (tc entry1621 (tc entry1622 (ce (by decide))))

private lemma entry1624 : certified 1644257931073527 1618203261326400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1625 : certified 56698549347363 53940108710880 [29, 47] := branch (tc entry1624 (ce (by decide)))

private lemma entry1626 : certified 22898337 20637768 [19, 29, 47] := branch (tc entry1611 (tc entry1616 (tc entry1620 (tc entry1623 (tc entry1625 (ce (by decide)))))))

private lemma entry1627 : certified 214488722679 210545568000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1628 : certified 6220172957691 6112839657600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1629 : certified 180385015773039 177279368256000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1630 : certified 5231165457418131 5141108697609600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1631 : certified 7396162851 7018185600 [29, 47] := branch (tc entry1627 (tc entry1628 (tc entry1629 (tc entry1630 (ce (by decide))))))

private lemma entry1632 : certified 4075285730901 4010893070400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1633 : certified 118183286196129 116449595477280 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1634 : certified 3427315299687741 3377171965276800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1635 : certified 140527094169 133696435680 [29, 47] := branch (tc entry1632 (tc entry1633 (tc entry1634 (ce (by decide)))))

private lemma entry1636 : certified 77430428887119 76217495616000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1637 : certified 2245482437726451 2212847956051200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1638 : certified 2670014789211 2540583187200 [29, 47] := branch (tc entry1636 (tc entry1637 (ce (by decide))))

private lemma entry1639 : certified 1471178148855261 1448142943982400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1640 : certified 50730280995009 48271431466080 [29, 47] := branch (tc entry1639 (ce (by decide)))

private lemma entry1641 : certified 389271729 350909280 [19, 29, 47] := branch (tc entry1631 (tc entry1635 (tc entry1638 (tc entry1640 (ce (by decide))))))

private lemma entry1642 : certified 3646308285543 3579314990400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1643 : certified 105742940280747 103919445221280 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1644 : certified 3066545268141663 3013783221916800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1645 : certified 125734768467 119310499680 [29, 47] := branch (tc entry1642 (tc entry1643 (tc entry1644 (ce (by decide)))))

private lemma entry1646 : certified 69279857425317 68185950567120 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1647 : certified 2009115865334193 1979665431465384 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1648 : certified 2388960600873 2272865018904 [29, 47] := branch (tc entry1646 (tc entry1647 (ce (by decide))))

private lemma entry1649 : certified 1316317291081023 1295712026524800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1650 : certified 45390251416587 43190400884160 [29, 47] := branch (tc entry1649 (ce (by decide)))

private lemma entry1651 : certified 6617619393 5965524984 [19, 29, 47] := branch (tc entry1645 (tc entry1648 (tc entry1650 (ce (by decide)))))

private lemma entry1652 : certified 61987240854231 60848395171200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1653 : certified 1797629984772699 1766631739803840 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1654 : certified 2137491063939 2028279839040 [29, 47] := branch (tc entry1652 (tc entry1653 (ce (by decide))))

private lemma entry1655 : certified 1177757576230389 1159161928011360 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1656 : certified 40612330214841 38638730933712 [29, 47] := branch (tc entry1655 (ce (by decide)))

private lemma entry1657 : certified 112499529681 101413991952 [19, 29, 47] := branch (tc entry1654 (tc entry1656 (ce (by decide))))

private lemma entry1658 : certified 1053783094521927 1034422758244800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1659 : certified 36337348086963 34480758608160 [29, 47] := branch (tc entry1658 (ce (by decide)))

private lemma entry1660 : certified 1912492004577 1724037930408 [19, 29, 47] := branch (tc entry1659 (ce (by decide)))

private lemma entry1661 : certified 79233 67224 [17, 19, 29, 47] := branch (tc entry1606 (tc entry1626 (tc entry1641 (tc entry1651 (tc entry1657 (tc entry1660 (ce (by decide))))))))

private lemma entry1662 : certified 8163930621 8046712800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1663 : certified 236753988009 233622894960 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1664 : certified 6865865652261 6775332177600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1665 : certified 199110103915569 196484901374160 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1666 : certified 5774193013551501 5698062408074400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1667 : certified 281514849 268223760 [29, 47] := branch (tc entry1662 (tc entry1663 (tc entry1664 (tc entry1665 (tc entry1666 (ce (by decide)))))))

private lemma entry1668 : certified 155114681799 153289878840 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1669 : certified 4498325772171 4450516148988 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1670 : certified 130451447392959 129070077983280 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1671 : certified 3783091974395811 3743037371177748 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1672 : certified 5348782131 5109662628 [29, 47] := branch (tc entry1668 (tc entry1669 (tc entry1670 (tc entry1671 (ce (by decide))))))

private lemma entry1673 : certified 2947178954181 2912910033600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1674 : certified 85468189671249 84571487975520 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1675 : certified 2478577500466221 2452670248291200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1676 : certified 101626860489 97097001120 [29, 47] := branch (tc entry1673 (tc entry1674 (tc entry1675 (ce (by decide)))))

private lemma entry1677 : certified 55996400129439 55345692974040 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1678 : certified 1623895603753731 1606869952679628 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1679 : certified 1930910349291 1844856432468 [29, 47] := branch (tc entry1677 (tc entry1678 (ce (by decide))))

private lemma entry1680 : certified 1063931602459341 1051568568842400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1681 : certified 36687296636529 35052285628080 [29, 47] := branch (tc entry1680 (ce (by decide)))

private lemma entry1682 : certified 14816571 13411188 [19, 29, 47] := branch (tc entry1667 (tc entry1672 (tc entry1676 (tc entry1679 (tc entry1681 (ce (by decide)))))))

private lemma entry1683 : certified 138786820557 137241157200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1684 : certified 4024817796153 3984568264040 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1685 : certified 116719716088437 115557054362400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1686 : certified 3384871766564673 3351159151214840 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1687 : certified 4785752433 4574705240 [29, 47] := branch (tc entry1683 (tc entry1684 (tc entry1685 (tc entry1686 (ce (by decide))))))

private lemma entry1688 : certified 2636949590583 2614444044660 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1689 : certified 76471538126907 75906025429962 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1690 : certified 2217674605680303 2201361885603720 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1691 : certified 90929296227 87148134822 [29, 47] := branch (tc entry1688 (tc entry1689 (tc entry1690 (ce (by decide)))))

private lemma entry1692 : certified 50102042221077 49681298906400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1693 : certified 1452959224411233 1442413711582480 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1694 : certified 1727656628313 1656043296880 [29, 47] := branch (tc entry1692 (tc entry1693 (ce (by decide))))

private lemma entry1695 : certified 951938802200463 943951541279460 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1696 : certified 32825475937947 31465051375982 [29, 47] := branch (tc entry1695 (ce (by decide)))

private lemma entry1697 : certified 251881707 228735262 [19, 29, 47] := branch (tc entry1687 (tc entry1691 (tc entry1694 (tc entry1696 (ce (by decide))))))

private lemma entry1698 : certified 2359375949469 2333546712000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1699 : certified 68421902534601 67750639538400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1700 : certified 1984235173503429 1964846331504000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1701 : certified 81357791361 77784890400 [29, 47] := branch (tc entry1698 (tc entry1699 (tc entry1700 (ce (by decide)))))

private lemma entry1702 : certified 44828143039911 44454064863600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1703 : certified 1300016148157419 1290649683206520 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1704 : certified 1545798035859 1481802162120 [29, 47] := branch (tc entry1702 (tc entry1703 (ce (by decide))))

private lemma entry1705 : certified 851734717758309 844743909744000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1706 : certified 29370162681321 28158130324800 [29, 47] := branch (tc entry1705 (ce (by decide)))

private lemma entry1707 : certified 4281989019 3889244520 [19, 29, 47] := branch (tc entry1701 (tc entry1704 (tc entry1706 (ce (by decide)))))

private lemma entry1708 : certified 40109391140973 39670741143600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1709 : certified 1163172343088217 1151773851202520 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1710 : certified 1383082453137 1322358038120 [29, 47] := branch (tc entry1708 (tc entry1709 (ce (by decide))))

private lemma entry1711 : certified 762078431678487 755727618785580 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1712 : certified 26278566609603 25190920626186 [29, 47] := branch (tc entry1711 (ce (by decide)))

private lemma entry1713 : certified 72793813323 66117901906 [19, 29, 47] := branch (tc entry1710 (tc entry1712 (ce (by decide))))

private lemma entry1714 : certified 681859649396541 674403046480800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1715 : certified 23512401703329 22480101549360 [29, 47] := branch (tc entry1714 (ce (by decide)))

private lemma entry1716 : certified 1237494826491 1124005077468 [19, 29, 47] := branch (tc entry1715 (ce (by decide)))

private lemma entry1717 : certified 871563 745066 [17, 19, 29, 47] := branch (tc entry1682 (tc entry1697 (tc entry1707 (tc entry1713 (tc entry1716 (ce (by decide)))))))

private lemma entry1718 : certified 89803236831 88574342400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1719 : certified 2604293868099 2571608407680 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1720 : certified 75524522174871 74579596300800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1721 : certified 2190211143071259 2162811245201280 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1722 : certified 3096663339 2952478080 [29, 47] := branch (tc entry1718 (tc entry1719 (tc entry1720 (tc entry1721 (ce (by decide))))))

private lemma entry1723 : certified 1706261499789 1687341222720 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1724 : certified 49481583493881 48989140166304 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1725 : certified 1434965921322549 1420741309530240 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1726 : certified 58836603441 56244707424 [29, 47] := branch (tc entry1723 (tc entry1724 (tc entry1725 (ce (by decide)))))

private lemma entry1727 : certified 32418968495991 32063911948800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1728 : certified 940150086383739 930922243580160 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1729 : certified 1117895465379 1068797064960 [29, 47] := branch (tc entry1727 (tc entry1728 (ce (by decide))))

private lemma entry1730 : certified 615960401423829 609218755744320 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1731 : certified 21240013842201 20307291858144 [29, 47] := branch (tc entry1730 (ce (by decide)))

private lemma entry1732 : certified 162982281 147623904 [19, 29, 47] := branch (tc entry1722 (tc entry1726 (tc entry1729 (tc entry1731 (ce (by decide))))))

private lemma entry1733 : certified 1526655026127 1510684617600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1734 : certified 44272995757683 43860210064320 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1735 : certified 1283916876972807 1271996448019200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1736 : certified 52643276763 50356153920 [29, 47] := branch (tc entry1733 (tc entry1734 (tc entry1735 (ce (by decide)))))

private lemma entry1737 : certified 29006445496413 28778541965280 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1738 : certified 841186919395977 835537001725296 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1739 : certified 1000222258497 959284732176 [29, 47] := branch (tc entry1737 (tc entry1738 (ce (by decide))))

private lemma entry1740 : certified 551122464431847 546867831571200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1741 : certified 19004222911443 18228927719040 [29, 47] := branch (tc entry1740 (ce (by decide)))

private lemma entry1742 : certified 2770698777 2517807696 [19, 29, 47] := branch (tc entry1736 (tc entry1739 (tc entry1741 (ce (by decide)))))

private lemma entry1743 : certified 25953135444159 25686559296000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1744 : certified 752640927880611 745766438227200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1745 : certified 894935704971 856218643200 [29, 47] := branch (tc entry1743 (tc entry1744 (ce (by decide))))

private lemma entry1746 : certified 493109573439021 489328954588800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1747 : certified 17003778394449 16310965152960 [29, 47] := branch (tc entry1746 (ce (by decide)))

private lemma entry1748 : certified 47101879209 42810932160 [19, 29, 47] := branch (tc entry1745 (tc entry1747 (ce (by decide))))

private lemma entry1749 : certified 441203302550703 436676428828800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1750 : certified 15213906984507 14555880960960 [29, 47] := branch (tc entry1749 (ce (by decide)))

private lemma entry1751 : certified 8382862748463357 8318685969188640 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1752 : certified 289064232705633 277289532306288 [29, 47] := branch (tc entry1751 (ce (by decide)))

private lemma entry1753 : certified 800731946553 727794048048 [19, 29, 47] := branch (tc entry1750 (tc entry1752 (ce (by decide))))

private lemma entry1754 : certified 7500456143361951 7423504210886400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1755 : certified 258636418736619 247450140362880 [29, 47] := branch (tc entry1754 (ce (by decide)))

private lemma entry1756 : certified 13612443091401 12372507018144 [19, 29, 47] := branch (tc entry1755 (ce (by decide)))

private lemma entry1757 : certified 9587193 8201328 [17, 19, 29, 47] := branch (tc entry1732 (tc entry1742 (tc entry1748 (tc entry1753 (tc entry1756 (ce (by decide)))))))

private lemma entry1758 : certified 987835605141 974378268000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1759 : certified 28647232549089 28289449047600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1760 : certified 830769743923581 820426501656000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1761 : certified 34063296729 32479275600 [29, 47] := branch (tc entry1758 (tc entry1759 (tc entry1760 (ce (by decide)))))

private lemma entry1762 : certified 18768876497679 18561906005400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1763 : certified 544297418432691 538914004356780 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1764 : certified 647202637851 618730200180 [29, 47] := branch (tc entry1762 (tc entry1763 (ce (by decide))))

private lemma entry1765 : certified 356608653455901 352724933016000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1766 : certified 12296850119169 11757497767200 [29, 47] := branch (tc entry1765 (ce (by decide)))

private lemma entry1767 : certified 6775564415662119 6701822446217400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1768 : certified 233640152264211 223394081540580 [29, 47] := branch (tc entry1767 (ce (by decide)))

private lemma entry1769 : certified 1792805091 1623963780 [19, 29, 47] := branch (tc entry1761 (tc entry1764 (tc entry1766 (tc entry1768 (ce (by decide))))))

private lemma entry1770 : certified 16793205287397 16618562682000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1771 : certified 487002953334513 482492269867400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1772 : certified 579076044393 553952089400 [29, 47] := branch (tc entry1770 (tc entry1771 (ce (by decide))))

private lemma entry1773 : certified 319070900460543 316583619092100 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1774 : certified 11002444843467 10552787303070 [29, 47] := branch (tc entry1773 (ce (by decide)))

private lemma entry1775 : certified 6062347108750317 6015919690884000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1776 : certified 209046452025873 200530656362800 [29, 47] := branch (tc entry1775 (ce (by decide)))

private lemma entry1777 : certified 30477686547 27697604470 [19, 29, 47] := branch (tc entry1772 (tc entry1774 (tc entry1776 (ce (by decide)))))

private lemma entry1778 : certified 285484489885749 282569697720000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1779 : certified 8279050206686721 8203940223804000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1780 : certified 9844292754681 9418989924000 [29, 47] := branch (tc entry1778 (tc entry1779 (ce (by decide))))

private lemma entry1781 : certified 5424205307829231 5382952741566000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1782 : certified 187041562338939 179431758052200 [29, 47] := branch (tc entry1781 (ce (by decide)))

private lemma entry1783 : certified 518120671299 470949496200 [19, 29, 47] := branch (tc entry1780 (tc entry1782 (ce (by decide))))

private lemma entry1784 : certified 4853236328057733 4803738993366000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1785 : certified 167352976829577 160124633112200 [29, 47] := branch (tc entry1784 (ce (by decide)))

private lemma entry1786 : certified 8808051412083 8006231655610 [19, 29, 47] := branch (tc entry1785 (ce (by decide)))

private lemma entry1787 : certified 105459123 90220210 [17, 19, 29, 47] := branch (tc entry1769 (tc entry1777 (tc entry1783 (tc entry1786 (ce (by decide))))))

private lemma entry1788 : certified 10866191656551 10718221449600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1789 : certified 315119558039979 311185696086720 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1790 : certified 374696264019 357274048320 [29, 47] := branch (tc entry1788 (tc entry1789 (ce (by decide))))

private lemma entry1791 : certified 206457641474469 204182118614880 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1792 : certified 5987271602759601 5928087510452016 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1793 : certified 7119229016361 6806070620496 [29, 47] := branch (tc entry1791 (tc entry1792 (ce (by decide))))

private lemma entry1794 : certified 3922695188014911 3879996164755200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1795 : certified 135265351310859 129333205491840 [29, 47] := branch (tc entry1794 (ce (by decide)))

private lemma entry1796 : certified 19720856001 17863702416 [19, 29, 47] := branch (tc entry1790 (tc entry1793 (tc entry1795 (ce (by decide)))))

private lemma entry1797 : certified 184725258161367 182805221390400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1798 : certified 5357032486679643 5307444927701280 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1799 : certified 6369836488323 6093507379680 [29, 47] := branch (tc entry1797 (tc entry1798 (ce (by decide))))

private lemma entry1800 : certified 3509779905065973 3482439467487120 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1801 : certified 121026893278137 116081315582904 [29, 47] := branch (tc entry1800 (ce (by decide)))

private lemma entry1802 : certified 335254552017 304675368984 [19, 29, 47] := branch (tc entry1799 (tc entry1801 (ce (by decide))))

private lemma entry1803 : certified 3140329388743239 3108284220384000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1804 : certified 108287220301491 103609474012800 [29, 47] := branch (tc entry1803 (ce (by decide)))

private lemma entry1805 : certified 5699327384289 5180473700640 [19, 29, 47] := branch (tc entry1804 (ce (by decide)))

private lemma entry1806 : certified 1160050353 992427912 [17, 19, 29, 47] := branch (tc entry1796 (tc entry1802 (tc entry1805 (ce (by decide)))))

private lemma entry1807 : certified 119528108222061 117900496447200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1808 : certified 3466315138439769 3423044413517040 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1809 : certified 4121658904209 3930016548240 [29, 47] := branch (tc entry1807 (tc entry1808 (ce (by decide))))

private lemma entry1810 : certified 2271034056219159 2246004457319160 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1811 : certified 78311519179971 74866815243972 [29, 47] := branch (tc entry1810 (ce (by decide)))

private lemma entry1812 : certified 216929416011 196500827412 [19, 29, 47] := branch (tc entry1809 (tc entry1811 (ce (by decide))))

private lemma entry1813 : certified 2031977839775037 2010858467182800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1814 : certified 70068201371553 67028615572760 [29, 47] := branch (tc entry1813 (ce (by decide)))

private lemma entry1815 : certified 3687800072187 3351430778638 [19, 29, 47] := branch (tc entry1814 (ce (by decide)))

private lemma entry1816 : certified 12760553883 10916712634 [17, 19, 29, 47] := branch (tc entry1812 (tc entry1815 (ce (by decide))))

private lemma entry1817 : certified 1314809190442671 1296905521420800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1818 : certified 45338247946299 43230184047360 [29, 47] := branch (tc entry1817 (ce (by decide)))

private lemma entry1819 : certified 2386223576121 2161509202368 [19, 29, 47] := branch (tc entry1818 (ce (by decide)))

private lemma entry1820 : certified 140366092713 120083844576 [17, 19, 29, 47] := branch (tc entry1819 (ce (by decide)))

private lemma entry1821 : certified 7203 5602 [11, 17, 19, 29, 47] := branch (tc entry1661 (tc entry1717 (tc entry1757 (tc entry1787 (tc entry1806 (tc entry1816 (tc entry1820 (ce (by decide)))))))))

private lemma entry1822 : certified 5195228577 5082393600 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 969 0 (by decide)) (tc (fun _=>quick 627 0 (by decide)) (ce (by decide))))))

private lemma entry1823 : certified 150661628733 147558827520 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1824 : certified 4369187233257 4279375411200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1825 : certified 126706429764453 124102056337920 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1826 : certified 3674486463169137 3598959803212800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1827 : certified 179145813 169413120 [29, 47] := branch (tc entry1822 (tc entry1823 (tc entry1824 (tc entry1825 (tc entry1826 (ce (by decide)))))))

private lemma entry1828 : certified 98709342963 96819598080 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1829 : certified 2862570945927 2810995664256 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1830 : certified 83014557431883 81522101583360 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1831 : certified 2407422165524607 2364144173237376 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1832 : certified 3403770447 3227319936 [29, 47] := branch (tc entry1828 (tc entry1829 (tc entry1830 (tc entry1831 (ce (by decide))))))

private lemma entry1833 : certified 1875477516297 1839826483200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1834 : certified 54388847972613 53416295562240 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1835 : certified 1577276591205777 1549133898854400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1836 : certified 64671638493 61327549440 [29, 47] := branch (tc entry1833 (tc entry1834 (tc entry1835 (ce (by decide)))))

private lemma entry1837 : certified 35634072809643 34956957300480 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1838 : certified 1033388111479647 1014916993623936 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1839 : certified 1228761131367 1165231910016 [29, 47] := branch (tc entry1837 (tc entry1838 (ce (by decide))))

private lemma entry1840 : certified 677047383383217 664182442828800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1841 : certified 23346461495973 22139414760960 [29, 47] := branch (tc entry1840 (ce (by decide)))

private lemma entry1842 : certified 9428727 8470656 [19, 29, 47] := branch (tc entry1827 (tc entry1832 (tc entry1836 (tc entry1839 (tc entry1841 (ce (by decide)))))))

private lemma entry1843 : certified 88318885809 86683046400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1844 : certified 2561247688461 2516697780480 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1845 : certified 74276182965369 72987125068800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1846 : certified 2154009305995701 2116629516430080 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1847 : certified 3045478821 2889434880 [29, 47] := branch (tc entry1843 (tc entry1844 (tc entry1845 (tc entry1846 (ce (by decide))))))

private lemma entry1848 : certified 1678058830371 1651312033920 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1849 : certified 48663706080759 47943092718144 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1850 : certified 1411247476342011 1390404732560640 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1851 : certified 57864097599 55043734464 [29, 47] := branch (tc entry1848 (tc entry1849 (tc entry1850 (ce (by decide)))))

private lemma entry1852 : certified 31883117777049 31379262796800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1853 : certified 924610415534421 911044596533760 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1854 : certified 1099417854381 1045975426560 [29, 47] := branch (tc entry1852 (tc entry1853 (ce (by decide))))

private lemma entry1855 : certified 605779237763931 596210327291520 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1856 : certified 20888939233239 19873677576384 [29, 47] := branch (tc entry1855 (ce (by decide)))

private lemma entry1857 : certified 160288359 144471744 [19, 29, 47] := branch (tc entry1847 (tc entry1851 (tc entry1854 (tc entry1856 (ce (by decide))))))

private lemma entry1858 : certified 1501421058753 1473894144000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1859 : certified 43541210703837 42792059980800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1860 : certified 1262695110411273 1241018869248000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1861 : certified 51773139957 49129804800 [29, 47] := branch (tc entry1858 (tc entry1859 (tc entry1860 (ce (by decide)))))

private lemma entry1862 : certified 28527000116307 28077683443200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1863 : certified 827283003372903 815188742634240 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1864 : certified 983689659183 935922781440 [29, 47] := branch (tc entry1862 (tc entry1863 (ce (by decide))))

private lemma entry1865 : certified 542013002209833 533549680128000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1866 : certified 18690103524477 17784989337600 [29, 47] := branch (tc entry1865 (ce (by decide)))

private lemma entry1867 : certified 2724902103 2456490240 [19, 29, 47] := branch (tc entry1861 (tc entry1864 (tc entry1866 (ce (by decide)))))

private lemma entry1868 : certified 25524157998801 25056482803200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1869 : certified 740200581965229 727473217386240 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1870 : certified 880143379269 835216093440 [29, 47] := branch (tc entry1868 (tc entry1869 (ce (by decide))))

private lemma entry1871 : certified 484959001977219 477325997400960 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1872 : certified 16722724206111 15910866580032 [29, 47] := branch (tc entry1871 (ce (by decide)))

private lemma entry1873 : certified 46323335751 41760804672 [19, 29, 47] := branch (tc entry1870 (tc entry1872 (ce (by decide))))

private lemma entry1874 : certified 433910685979617 425960490009600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1875 : certified 14962437447573 14198683000320 [29, 47] := branch (tc entry1874 (ce (by decide)))

private lemma entry1876 : certified 8244303033612723 8114547334682880 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1877 : certified 284286311503887 270484911156096 [29, 47] := branch (tc entry1876 (ce (by decide)))

private lemma entry1878 : certified 787496707767 709934150016 [19, 29, 47] := branch (tc entry1875 (tc entry1877 (ce (by decide))))

private lemma entry1879 : certified 7376481661653489 7241328612518400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1880 : certified 254361436608741 241377620417280 [29, 47] := branch (tc entry1879 (ce (by decide)))

private lemma entry1881 : certified 13387444032039 12068881020864 [19, 29, 47] := branch (tc entry1880 (ce (by decide)))

private lemma entry1882 : certified 554631 470592 [17, 19, 29, 47] := branch (tc entry1842 (tc entry1857 (tc entry1867 (tc entry1873 (tc entry1878 (tc entry1881 (ce (by decide))))))))

private lemma entry1883 : certified 57147514347 56329862400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))))

private lemma entry1884 : certified 1657277916063 1635443671680 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1885 : certified 48061059565827 47429744140800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1886 : certified 1393770727408983 1375464457745280 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1887 : certified 1970603943 1877662080 [29, 47] := branch (tc entry1883 (tc entry1884 (tc entry1885 (tc entry1886 (ce (by decide))))))

private lemma entry1888 : certified 1085802772593 1073083878720 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1889 : certified 31488280405197 31155201945504 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1890 : certified 913160131750713 903536625882240 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1891 : certified 37441474917 35769462624 [29, 47] := branch (tc entry1888 (tc entry1889 (tc entry1890 (ce (by decide)))))

private lemma entry1892 : certified 20630252679267 20391410188800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1893 : certified 598277327698743 592030609148160 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1894 : certified 711388023423 679713672960 [29, 47] := branch (tc entry1892 (tc entry1893 (ce (by decide))))

private lemma entry1895 : certified 391974800906073 387439610080320 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1896 : certified 13516372445037 12914653669344 [29, 47] := branch (tc entry1895 (ce (by decide)))

private lemma entry1897 : certified 7447521217215387 7361355408019200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1898 : certified 256811076455703 245378513600640 [29, 47] := branch (tc entry1897 (ce (by decide)))

private lemma entry1899 : certified 103715997 93883104 [19, 29, 47] := branch (tc entry1887 (tc entry1891 (tc entry1894 (tc entry1896 (tc entry1898 (ce (by decide)))))))

private lemma entry1900 : certified 971507743899 960737097600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1901 : certified 28173724573071 27893400400320 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1902 : certified 817038012619059 808940636179200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1903 : certified 33500267031 32024569920 [29, 47] := branch (tc entry1900 (tc entry1901 (tc entry1902 (ce (by decide)))))

private lemma entry1904 : certified 18458647134081 18302041709280 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1905 : certified 535300766888349 531369277626096 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1906 : certified 636505073589 610068056976 [29, 47] := branch (tc entry1904 (tc entry1905 (ce (by decide))))

private lemma entry1907 : certified 350714295547539 347786829331200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1908 : certified 12093596398191 11592894311040 [29, 47] := branch (tc entry1907 (ce (by decide)))

private lemma entry1909 : certified 6663571615403241 6607997794147680 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1910 : certified 229778331565629 220266593138256 [29, 47] := branch (tc entry1909 (ce (by decide)))

private lemma entry1911 : certified 1763171949 1601228496 [19, 29, 47] := branch (tc entry1903 (tc entry1906 (tc entry1908 (tc entry1910 (ce (by decide))))))

private lemma entry1912 : certified 16515631646283 16335660096000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1913 : certified 478953317742207 474278664787200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1914 : certified 569504539527 544522003200 [29, 47] := branch (tc entry1912 (tc entry1913 (ce (by decide))))

private lemma entry1915 : certified 313797001279377 311194324828800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1916 : certified 10820586251013 10373144160960 [29, 47] := branch (tc entry1915 (ce (by decide)))

private lemma entry1917 : certified 5962143024308163 5913508954752000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1918 : certified 205591138769247 197116965158400 [29, 47] := branch (tc entry1917 (ce (by decide)))

private lemma entry1919 : certified 29973923133 27226100160 [19, 29, 47] := branch (tc entry1914 (tc entry1916 (tc entry1918 (ce (by decide)))))

private lemma entry1920 : certified 280765737986811 277709351068800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1921 : certified 8142206401617519 8062828159364160 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1922 : certified 9681577171959 9256978368960 [29, 47] := branch (tc entry1920 (tc entry1921 (ce (by decide))))

private lemma entry1923 : certified 5334549021749409 5290363137860640 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1924 : certified 183949966267221 176345437928688 [29, 47] := branch (tc entry1923 (ce (by decide)))

private lemma entry1925 : certified 509556693261 462848918448 [19, 29, 47] := branch (tc entry1922 (tc entry1924 (ce (by decide))))

private lemma entry1926 : certified 4773017545775787 4721062097606400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1927 : certified 164586811923303 157368736586880 [29, 47] := branch (tc entry1926 (ce (by decide)))

private lemma entry1928 : certified 8662463785437 7868436829344 [19, 29, 47] := branch (tc entry1927 (ce (by decide)))

private lemma entry1929 : certified 6100941 5215728 [17, 19, 29, 47] := branch (tc entry1899 (tc entry1911 (tc entry1919 (tc entry1925 (tc entry1928 (ce (by decide)))))))

private lemma entry1930 : certified 628622657817 620052019200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1931 : certified 18230057076693 18002176957440 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1932 : certified 528671655224097 522083800166400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1933 : certified 21676643373 20668400640 [29, 47] := branch (tc entry1930 (tc entry1931 (tc entry1932 (ce (by decide)))))

private lemma entry1934 : certified 11943830498523 11811990965760 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1935 : certified 346371084457167 342941471039232 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1936 : certified 411856224087 393733032192 [29, 47] := branch (tc entry1934 (tc entry1935 (ce (by decide))))

private lemma entry1937 : certified 226932779471937 224458830950400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1938 : certified 6581050604686173 6516788058593280 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1939 : certified 7825268257653 7481961031680 [29, 47] := branch (tc entry1937 (tc entry1938 (ce (by decide))))

private lemma entry1940 : certified 4311722809966803 4264748790658560 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1941 : certified 148680096895407 142158293021952 [29, 47] := branch (tc entry1940 (ce (by decide)))

private lemma entry1942 : certified 1140875967 1033420032 [19, 29, 47] := branch (tc entry1933 (tc entry1936 (tc entry1939 (tc entry1941 (ce (by decide))))))

private lemma entry1943 : certified 10686585182889 10575331660800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1944 : certified 309910970303781 307037129218560 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1945 : certified 368502937341 352511055360 [29, 47] := branch (tc entry1943 (tc entry1944 (ce (by decide))))

private lemma entry1946 : certified 203045118474891 201460068138240 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1947 : certified 5888308435771839 5849057311613568 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1948 : certified 7001555809479 6715335604608 [29, 47] := branch (tc entry1946 (tc entry1947 (ce (by decide))))

private lemma entry1949 : certified 3857857251022929 3828270061209600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1950 : certified 133029560380101 127609002040320 [29, 47] := branch (tc entry1949 (ce (by decide)))

private lemma entry1951 : certified 19394891439 17625552768 [19, 29, 47] := branch (tc entry1945 (tc entry1948 (tc entry1950 (ce (by decide)))))

private lemma entry1952 : certified 181671948109113 179815085568000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1953 : certified 5268486495164277 5220631317657600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1954 : certified 6264549934797 5993836185600 [29, 47] := branch (tc entry1952 (tc entry1953 (ce (by decide))))

private lemma entry1955 : certified 3451767014073147 3425477380070400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1956 : certified 119026448761143 114182579335680 [29, 47] := branch (tc entry1955 (ce (by decide)))

private lemma entry1957 : certified 329713154463 299691809280 [19, 29, 47] := branch (tc entry1954 (tc entry1956 (ce (by decide))))

private lemma entry1958 : certified 3088423117854921 3056890901990400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1959 : certified 106497348891549 101896363399680 [29, 47] := branch (tc entry1958 (ce (by decide)))

private lemma entry1960 : certified 5605123625871 5094818169984 [19, 29, 47] := branch (tc entry1959 (ce (by decide)))

private lemma entry1961 : certified 67110351 57412224 [17, 19, 29, 47] := branch (tc entry1942 (tc entry1951 (tc entry1957 (tc entry1960 (ce (by decide))))))

private lemma entry1962 : certified 6914849235987 6820995744000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1963 : certified 200530627843623 198036243100800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1964 : certified 5815388207465067 5743278416448000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1965 : certified 238443077103 227366524800 [29, 47] := branch (tc entry1962 (tc entry1963 (tc entry1964 (ce (by decide)))))

private lemma entry1966 : certified 131382135483753 129939968923200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1967 : certified 3810081929028837 3772590431070240 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1968 : certified 4530418464957 4331332297440 [29, 47] := branch (tc entry1966 (tc entry1967 (ce (by decide))))

private lemma entry1969 : certified 2496260574191307 2469200459328000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1970 : certified 86077950834183 82306681977600 [29, 47] := branch (tc entry1969 (ce (by decide)))

private lemma entry1971 : certified 12549635637 11368326240 [19, 29, 47] := branch (tc entry1965 (tc entry1968 (tc entry1970 (ce (by decide)))))

private lemma entry1972 : certified 117552437011779 116335871856000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1973 : certified 3409020673341591 3377618146219200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1974 : certified 4053532310751 3877862395200 [29, 47] := branch (tc entry1972 (tc entry1973 (ce (by decide))))

private lemma entry1975 : certified 2233496303223801 2216198358856800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1976 : certified 77017113904269 73873278628560 [29, 47] := branch (tc entry1975 (ce (by decide)))

private lemma entry1977 : certified 213343805829 193893119760 [19, 29, 47] := branch (tc entry1974 (tc entry1976 (ce (by decide))))

private lemma entry1978 : certified 1998391429200243 1978088765760000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1979 : certified 68910049282767 65936292192000 [29, 47] := branch (tc entry1978 (ce (by decide)))

private lemma entry1980 : certified 3626844699093 3296814609600 [19, 29, 47] := branch (tc entry1979 (ce (by decide)))

private lemma entry1981 : certified 738213861 631573680 [17, 19, 29, 47] := branch (tc entry1971 (tc entry1977 (tc entry1980 (ce (by decide)))))

private lemma entry1982 : certified 76063341595857 75031376716800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry1983 : certified 2205836906279853 2178410970677760 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1984 : certified 2622873848133 2501045890560 [29, 47] := branch (tc entry1982 (tc entry1983 (ce (by decide))))

private lemma entry1985 : certified 1445203490321283 1429347726455040 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1986 : certified 49834603114527 47644924215168 [29, 47] := branch (tc entry1985 (ce (by decide)))

private lemma entry1987 : certified 138045992007 125052294528 [19, 29, 47] := branch (tc entry1984 (tc entry1986 (ce (by decide))))

private lemma entry1988 : certified 1293076807129569 1279701814003200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1989 : certified 44588855418261 42656727133440 [29, 47] := branch (tc entry1988 (ce (by decide)))

private lemma entry1990 : certified 2346781864119 2132836356672 [19, 29, 47] := branch (tc entry1989 (ce (by decide)))

private lemma entry1991 : certified 8120352471 6947349696 [17, 19, 29, 47] := branch (tc entry1987 (tc entry1990 (ce (by decide))))

private lemma entry1992 : certified 836696757554427 825345567417600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry1993 : certified 28851612329463 27511518913920 [29, 47] := branch (tc entry1992 (ce (by decide)))

private lemma entry1994 : certified 1518505912077 1375575945696 [19, 29, 47] := branch (tc entry1993 (ce (by decide)))

private lemma entry1995 : certified 89323877181 76420885872 [17, 19, 29, 47] := branch (tc entry1994 (ce (by decide)))

private lemma entry1996 : certified 50421 39216 [11, 17, 19, 29, 47] := branch (tc entry1882 (tc entry1929 (tc entry1961 (tc entry1981 (tc entry1991 (tc entry1995 (ce (by decide))))))))

private lemma entry1997 : certified 36366600039 35577014400 [47] := branch (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 87 0 (by decide)) (tc (fun _=>quick 1479 0 (by decide)) (tc (fun _=>quick 957 0 (by decide)) (ce (by decide))))))

private lemma entry1998 : certified 1054631401131 1032919318080 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry1999 : certified 30584310632799 29955846124800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2000 : certified 886945008351171 868720723519680 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2001 : certified 1254020691 1185900480 [29, 47] := branch (tc entry1997 (tc entry1998 (tc entry1999 (tc entry2000 (ce (by decide))))))

private lemma entry2002 : certified 690965400741 677742124320 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry2003 : certified 20037996621489 19677113009424 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2004 : certified 581101902023181 570658868677440 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2005 : certified 23826393129 22591404144 [29, 47] := branch (tc entry2002 (tc entry2003 (tc entry2004 (ce (by decide)))))

private lemma entry2006 : certified 13128342614079 12878879212800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2007 : certified 380721935808291 373916793144960 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2008 : certified 452701469451 429295973760 [29, 47] := branch (tc entry2006 (tc entry2007 (ce (by decide))))

private lemma entry2009 : certified 249438509667501 244700483893920 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2010 : certified 7233716780357529 7104470715720144 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2011 : certified 8601327919569 8156682796464 [29, 47] := branch (tc entry2009 (tc entry2010 (ce (by decide))))

private lemma entry2012 : certified 4739331683682519 4649310972835200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2013 : certified 163425230471811 154977032427840 [29, 47] := branch (tc entry2012 (ce (by decide)))

private lemma entry2014 : certified 66001089 59295024 [19, 29, 47] := branch (tc entry2001 (tc entry2005 (tc entry2008 (tc entry2011 (tc entry2013 (ce (by decide)))))))

private lemma entry2015 : certified 618232200663 606785745600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry2016 : certified 17928733819227 17617012813920 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2017 : certified 519933280757583 510913597795200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2018 : certified 21318351747 20226191520 [29, 47] := branch (tc entry2015 (tc entry2016 (tc entry2017 (ce (by decide)))))

private lemma entry2019 : certified 11746411812597 11559268453680 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2020 : certified 340645942565313 335604094105176 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2021 : certified 405048683193 385308948456 [29, 47] := branch (tc entry2019 (tc entry2020 (ce (by decide))))

private lemma entry2022 : certified 223181824439343 219656439907200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2023 : certified 6472272908740947 6377358638639040 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2024 : certified 7695924980667 7321881330240 [29, 47] := branch (tc entry2022 (tc entry2023 (ce (by decide))))

private lemma entry2025 : certified 4240454664347517 4173502697524080 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2026 : certified 146222574632673 139116756584136 [29, 47] := branch (tc entry2025 (ce (by decide)))

private lemma entry2027 : certified 1122018513 1011309576 [19, 29, 47] := branch (tc entry2018 (tc entry2021 (tc entry2024 (tc entry2026 (ce (by decide))))))

private lemma entry2028 : certified 10509947411271 10317334176000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2029 : certified 304788474926859 299546602243200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2030 : certified 8838865772878911 8687195376192000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2031 : certified 362411979699 343911139200 [29, 47] := branch (tc entry2028 (tc entry2029 (tc entry2030 (ce (by decide)))))

private lemma entry2032 : certified 199689000814149 196545216052800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2033 : certified 5790981023610321 5706362772732960 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2034 : certified 6885827614281 6551507201760 [29, 47] := branch (tc entry2032 (tc entry2033 (ce (by decide))))

private lemma entry2035 : certified 3794091015468831 3734874971712000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2036 : certified 130830724671339 124495832390400 [29, 47] := branch (tc entry2035 (ce (by decide)))

private lemma entry2037 : certified 19074314721 17195556960 [19, 29, 47] := branch (tc entry2031 (tc entry2034 (tc entry2036 (ce (by decide)))))

private lemma entry2038 : certified 178669105991607 175396657492800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2039 : certified 5181404073756603 5092349622540960 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2040 : certified 6161003654883 5846555249760 [29, 47] := branch (tc entry2038 (tc entry2039 (ce (by decide))))

private lemma entry2041 : certified 3394713013840533 3341306325237840 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2042 : certified 117059069442777 111376877507928 [29, 47] := branch (tc entry2041 (ce (by decide)))

private lemma entry2043 : certified 324263350257 292327762488 [19, 29, 47] := branch (tc entry2040 (tc entry2042 (ce (by decide))))

private lemma entry2044 : certified 3037374801857319 2981745153878400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2045 : certified 104737062133011 99391505129280 [29, 47] := branch (tc entry2044 (ce (by decide)))

private lemma entry2046 : certified 5512476954369 4969575256464 [19, 29, 47] := branch (tc entry2045 (ce (by decide)))

private lemma entry2047 : certified 3882417 3294168 [17, 19, 29, 47] := branch (tc entry2014 (tc entry2027 (tc entry2037 (tc entry2043 (tc entry2046 (ce (by decide)))))))

private lemma entry2048 : certified 400032600429 394311909600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry2049 : certified 11600945412441 11448189108720 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2050 : certified 336427416960789 332010627883200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2051 : certified 13794227601 13143730320 [29, 47] := branch (tc entry2048 (tc entry2049 (tc entry2050 (ce (by decide)))))

private lemma entry2052 : certified 7600619408151 7511641877880 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2053 : certified 220417962836379 218088002521116 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2054 : certified 6392120922254991 6324802461174960 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2055 : certified 262090324419 250388062596 [29, 47] := branch (tc entry2052 (tc entry2053 (tc entry2054 (ce (by decide)))))

private lemma entry2056 : certified 144411768754869 142740911275200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2057 : certified 4187941293891201 4144244457356640 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2058 : certified 4979716163961 4758030375840 [29, 47] := branch (tc entry2056 (tc entry2057 (ce (by decide))))

private lemma entry2059 : certified 2743823606342511 2712097029824280 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2060 : certified 94614607115259 90403234327476 [29, 47] := branch (tc entry2059 (ce (by decide)))

private lemma entry2061 : certified 726011979 657186516 [19, 29, 47] := branch (tc entry2051 (tc entry2055 (tc entry2058 (tc entry2060 (ce (by decide))))))

private lemma entry2062 : certified 6800554207293 6725208680400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2063 : certified 197216072011497 195255225354280 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2064 : certified 5719266088333413 5662625708896800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2065 : certified 234501869217 224173622680 [29, 47] := branch (tc entry2062 (tc entry2063 (tc entry2064 (ce (by decide)))))

private lemma entry2066 : certified 129210529938567 128115225361620 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2067 : certified 3747105368218443 3719612042999034 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2068 : certified 4455535515123 4270507512054 [29, 47] := branch (tc entry2066 (tc entry2067 (ce (by decide))))

private lemma entry2069 : certified 2455000068832773 2434525542304800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2070 : certified 84655174787337 81150851410160 [29, 47] := branch (tc entry2069 (ce (by decide)))

private lemma entry2071 : certified 12342203643 11208681134 [19, 29, 47] := branch (tc entry2065 (tc entry2068 (tc entry2070 (ce (by decide)))))

private lemma entry2072 : certified 115609421523981 114350453784000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2073 : certified 3352673224195449 3319974841528800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2074 : certified 3986531776689 3811681792800 [29, 47] := branch (tc entry2072 (tc entry2073 (ce (by decide))))

private lemma entry2075 : certified 2196579008955639 2178376144585200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2076 : certified 75744103757091 72612538152840 [29, 47] := branch (tc entry2075 (ce (by decide)))

private lemma entry2077 : certified 209817461931 190584089640 [19, 29, 47] := branch (tc entry2074 (tc entry2076 (ce (by decide))))

private lemma entry2078 : certified 1965360165907677 1943979620545200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2079 : certified 67771040203713 64799320684840 [29, 47] := branch (tc entry2078 (ce (by decide)))

private lemma entry2080 : certified 3566896852827 3239966034242 [19, 29, 47] := branch (tc entry2079 (ce (by decide)))

private lemma entry2081 : certified 42706587 36510362 [17, 19, 29, 47] := branch (tc entry2061 (tc entry2071 (tc entry2077 (tc entry2080 (ce (by decide))))))

private lemma entry2082 : certified 4400358604719 4340395756800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2083 : certified 127610399536851 126016156805760 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2084 : certified 3700701586568679 3654613227225600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2085 : certified 151736503611 144679858560 [29, 47] := branch (tc entry2082 (tc entry2083 (tc entry2084 (ce (by decide)))))

private lemma entry2086 : certified 83606813489661 82684539167040 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2087 : certified 2424597591200169 2400607787149728 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2088 : certified 2882993568609 2756151305568 [29, 47] := branch (tc entry2086 (tc entry2087 (ce (by decide))))

private lemma entry2089 : certified 1588529456303559 1571223263961600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2090 : certified 54776877803571 52374108798720 [29, 47] := branch (tc entry2089 (ce (by decide)))

private lemma entry2091 : certified 7986131769 7233992928 [19, 29, 47] := branch (tc entry2085 (tc entry2088 (tc entry2090 (ce (by decide)))))

private lemma entry2092 : certified 74806096280223 74027860963200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2093 : certified 2169376792126467 2149275563298240 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2094 : certified 2579520561387 2467595365440 [29, 47] := branch (tc entry2092 (tc entry2093 (ce (by decide))))

private lemma entry2095 : certified 1421315829324237 1410230751348960 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2096 : certified 49010890666353 47007691711632 [29, 47] := branch (tc entry2095 (ce (by decide)))

private lemma entry2097 : certified 135764240073 123379768272 [19, 29, 47] := branch (tc entry2094 (tc entry2096 (ce (by decide))))

private lemma entry2098 : certified 1271703636763791 1258714769472000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2099 : certified 43851849543579 41957158982400 [29, 47] := branch (tc entry2098 (ce (by decide)))

private lemma entry2100 : certified 2307992081241 2097857949120 [19, 29, 47] := branch (tc entry2099 (ce (by decide)))

private lemma entry2101 : certified 469772457 401888496 [17, 19, 29, 47] := branch (tc entry2091 (tc entry2097 (tc entry2100 (ce (by decide)))))

private lemma entry2102 : certified 48403944651909 47747318076000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2103 : certified 1403714394905361 1386263801473200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2104 : certified 1669101539721 1591577269200 [29, 47] := branch (tc entry2102 (tc entry2103 (ce (by decide))))

private lemma entry2105 : certified 919674948386271 909586409347800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2106 : certified 31712929254699 30319546978260 [29, 47] := branch (tc entry2105 (ce (by decide)))

private lemma entry2107 : certified 87847449459 79578863460 [19, 29, 47] := branch (tc entry2104 (tc entry2106 (ce (by decide))))

private lemma entry2108 : certified 822867059082453 814357036074000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2109 : certified 28374726175257 27145234535800 [29, 47] := branch (tc entry2108 (ce (by decide)))

private lemma entry2110 : certified 1493406640803 1357261726790 [19, 29, 47] := branch (tc entry2109 (ce (by decide)))

private lemma entry2111 : certified 5167497027 4421047970 [17, 19, 29, 47] := branch (tc entry2107 (tc entry2110 (ce (by decide))))

private lemma entry2112 : certified 532443391170999 525223463587200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2113 : certified 18360116936931 17507448786240 [29, 47] := branch (tc entry2112 (ce (by decide)))

private lemma entry2114 : certified 966321944049 875372439312 [19, 29, 47] := branch (tc entry2113 (ce (by decide)))

private lemma entry2115 : certified 56842467297 48631802184 [17, 19, 29, 47] := branch (tc entry2114 (ce (by decide)))

private lemma entry2116 : certified 5856877302880989 5777461064210400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2117 : certified 201961286306241 192582035473680 [29, 47] := branch (tc entry2116 (ce (by decide)))

private lemma entry2118 : certified 10629541384539 9629101773684 [19, 29, 47] := branch (tc entry2117 (ce (by decide)))

private lemma entry2119 : certified 625267140267 534950098538 [17, 19, 29, 47] := branch (tc entry2118 (ce (by decide)))

private lemma entry2120 : certified 352947 274514 [11, 17, 19, 29, 47] := branch (tc entry2047 (tc entry2081 (tc entry2101 (tc entry2111 (tc entry2115 (tc entry2119 (ce (by decide))))))))

private lemma entry2121 : certified 254566200273 249039360000 [47] := branch (tc (fun _=>quick 2108631157213 0 (by decide)) (tc (fun _=>quick 40857293510579 0 (by decide)) (tc (fun _=>quick 51 0 (by decide)) (ce (by decide)))))

private lemma entry2122 : certified 7382419807917 7230442752000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2123 : certified 214090174429593 209691141120000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2124 : certified 6208615058458197 6081051393792000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2125 : certified 8778144837 8301312000 [29, 47] := branch (tc entry2121 (tc entry2122 (tc entry2123 (tc entry2124 (ce (by decide))))))

private lemma entry2126 : certified 4836757805187 4744199808000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2127 : certified 140265976350423 137739934425600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2128 : certified 4067713314162267 3994616238336000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2129 : certified 166784751903 158139993600 [29, 47] := branch (tc entry2126 (tc entry2127 (tc entry2128 (ce (by decide)))))

private lemma entry2130 : certified 91898398298553 90152248320000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2131 : certified 2665053550658037 2617420276224000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2132 : certified 3168910286157 3005074944000 [29, 47] := branch (tc entry2130 (tc entry2131 (ce (by decide))))

private lemma entry2133 : certified 1746069567672507 1712905170048000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2134 : certified 60209295436983 57096839001600 [29, 47] := branch (tc entry2133 (ce (by decide)))

private lemma entry2135 : certified 462007623 415065600 [19, 29, 47] := branch (tc entry2125 (tc entry2129 (tc entry2132 (tc entry2134 (ce (by decide))))))

private lemma entry2136 : certified 4327625404641 4247504640000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2137 : certified 125501136734589 123319218048000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2138 : certified 3639532965303081 3576398906880000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2139 : certified 149228462229 141583488000 [29, 47] := branch (tc entry2136 (tc entry2137 (tc entry2138 (ce (by decide)))))

private lemma entry2140 : certified 82224882688179 80914963392000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2141 : certified 2384521597957191 2349231103814400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2142 : certified 2835340782351 2697165446400 [29, 47] := branch (tc entry2140 (tc entry2141 (ce (by decide))))

private lemma entry2143 : certified 1562272771075401 1537596679680000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2144 : certified 53871474864669 51253222656000 [29, 47] := branch (tc entry2143 (ce (by decide)))

private lemma entry2145 : certified 7854129591 7079174400 [19, 29, 47] := branch (tc entry2139 (tc entry2142 (tc entry2144 (ce (by decide)))))

private lemma entry2146 : certified 73569631878897 72221414400000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2147 : certified 2133519324488013 2096828398080000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2148 : certified 2536883857893 2407380480000 [29, 47] := branch (tc entry2146 (tc entry2147 (ce (by decide))))

private lemma entry2149 : certified 1397823005699043 1375817944320000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2150 : certified 48200793299967 45860598144000 [29, 47] := branch (tc entry2149 (ce (by decide)))

private lemma entry2151 : certified 133520203047 120369024000 [19, 29, 47] := branch (tc entry2148 (tc entry2150 (ce (by decide))))

private lemma entry2152 : certified 1250683741941249 1227777880320000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2153 : certified 43127025584181 40925929344000 [29, 47] := branch (tc entry2152 (ce (by decide)))

private lemma entry2154 : certified 2269843451799 2046296467200 [19, 29, 47] := branch (tc entry2153 (ce (by decide)))

private lemma entry2155 : certified 27176919 23059200 [17, 19, 29, 47] := branch (tc entry2135 (tc entry2145 (tc entry2151 (tc entry2154 (ce (by decide))))))

private lemma entry2156 : certified 2800228203003 2760186240000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))))

private lemma entry2157 : certified 81206617887087 80137407168000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2158 : certified 2354991918725523 2324076814080000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2159 : certified 96559593207 92006208000 [29, 47] := branch (tc entry2156 (tc entry2157 (tc entry2158 (ce (by decide)))))

private lemma entry2160 : certified 53204335857057 52581547872000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2161 : certified 1542925739854653 1526617606550400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2162 : certified 1834632270933 1752718262400 [29, 47] := branch (tc entry2160 (tc entry2161 (ce (by decide))))

private lemma entry2163 : certified 1010882381284083 999187418880000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2164 : certified 34858013147727 33306247296000 [29, 47] := branch (tc entry2163 (ce (by decide)))

private lemma entry2165 : certified 5082083853 4600310400 [19, 29, 47] := branch (tc entry2159 (tc entry2162 (tc entry2164 (ce (by decide)))))

private lemma entry2166 : certified 47603879451051 47076509760000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2167 : certified 1380512504080479 1366788000032000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2168 : certified 1641513084519 1569216992000 [29, 47] := branch (tc entry2166 (tc entry2167 (ce (by decide))))

private lemma entry2169 : certified 904473709569969 896807510928000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2170 : certified 31188748605861 29893583697600 [29, 47] := branch (tc entry2169 (ce (by decide)))

private lemma entry2171 : certified 86395425501 78460849600 [19, 29, 47] := branch (tc entry2168 (tc entry2170 (ce (by decide))))

private lemma entry2172 : certified 809265950667867 800454009600000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2173 : certified 27905722436823 26681800320000 [29, 47] := branch (tc entry2172 (ce (by decide)))

private lemma entry2174 : certified 1468722233517 1334090016000 [19, 29, 47] := branch (tc entry2173 (ce (by decide)))

private lemma entry2175 : certified 298946109 255572800 [17, 19, 29, 47] := branch (tc entry2165 (tc entry2171 (tc entry2174 (ce (by decide)))))

private lemma entry2176 : certified 30802510233033 30382801920000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2177 : certified 893272796757957 882114015744000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2178 : certified 1062155525277 1012760064000 [29, 47] := branch (tc entry2176 (tc entry2177 (ce (by decide))))

private lemma entry2179 : certified 585247694427627 578792376576000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2180 : certified 20180954980263 19293079219200 [29, 47] := branch (tc entry2179 (ce (by decide)))

private lemma entry2181 : certified 55902922383 50638003200 [19, 29, 47] := branch (tc entry2178 (tc entry2180 (ce (by decide))))

private lemma entry2182 : certified 523642673961561 518195566080000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2183 : certified 18056643929709 17273185536000 [29, 47] := branch (tc entry2182 (ce (by decide)))

private lemma entry2184 : certified 950349680511 863659276800 [19, 29, 47] := branch (tc entry2183 (ce (by decide)))

private lemma entry2185 : certified 3288407199 2813222400 [17, 19, 29, 47] := branch (tc entry2181 (tc entry2184 (ce (by decide))))

private lemma entry2186 : certified 338827612563363 334231574400000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2187 : certified 11683710778047 11141052480000 [29, 47] := branch (tc entry2186 (ce (by decide)))

private lemma entry2188 : certified 6437724638703897 6367111492320000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2189 : certified 221990504782893 212237049744000 [29, 47] := branch (tc entry2188 (ce (by decide)))

private lemma entry2190 : certified 614932146213 557052624000 [19, 29, 47] := branch (tc entry2187 (tc entry2189 (ce (by decide))))

private lemma entry2191 : certified 5760069413577171 5700505185600000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2192 : certified 198623083226799 190016839520000 [29, 47] := branch (tc entry2191 (ce (by decide)))

private lemma entry2193 : certified 10453846485621 9500841976000 [19, 29, 47] := branch (tc entry2192 (ce (by decide)))

private lemma entry2194 : certified 36172479189 30947368000 [17, 19, 29, 47] := branch (tc entry2190 (tc entry2193 (ce (by decide))))

private lemma entry2195 : certified 3727103738196993 3676568071680000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2196 : certified 128520818558517 122552269056000 [29, 47] := branch (tc entry2195 (ce (by decide)))

private lemma entry2197 : certified 6764253608343 6127613452800 [19, 29, 47] := branch (tc entry2196 (ce (by decide)))

private lemma entry2198 : certified 397897271079 340422969600 [17, 19, 29, 47] := branch (tc entry2197 (ce (by decide)))

private lemma entry2199 : certified 2470629 1921600 [11, 17, 19, 29, 47] := branch (tc entry2155 (tc entry2175 (tc entry2185 (tc entry2194 (tc entry2198 (ce (by decide)))))))

private lemma entry2200 : certified 1781963401911 1743275779200 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 57 0 (by decide)) (tc (fun _=>quick 969 0 (by decide)) (ce (by decide)))))

private lemma entry2201 : certified 51676938655419 50613106789440 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2202 : certified 1498631221007151 1467838206086400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2203 : certified 61447013859 58109192640 [29, 47] := branch (tc entry2200 (tc entry2201 (tc entry2202 (ce (by decide)))))

private lemma entry2204 : certified 33857304636309 33209403593760 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2205 : certified 981861834452961 964179684338832 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2206 : certified 1167493263321 1106980119792 [29, 47] := branch (tc entry2204 (tc entry2205 (ce (by decide))))

private lemma entry2207 : certified 643288788089871 631065832070400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2208 : certified 22182372003099 21035527735680 [29, 47] := branch (tc entry2207 (ce (by decide)))

private lemma entry2209 : certified 3234053361 2905459632 [19, 29, 47] := branch (tc entry2203 (tc entry2206 (tc entry2208 (ce (by decide)))))

private lemma entry2210 : certified 30293377832487 29732536900800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2211 : certified 878507957142123 863234654686560 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2212 : certified 1044599235603 991084563360 [29, 47] := branch (tc entry2210 (tc entry2211 (ce (by decide))))

private lemma entry2213 : certified 575574178817253 566404827960240 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2214 : certified 19847385476457 18880160932008 [29, 47] := branch (tc entry2213 (ce (by decide)))

private lemma entry2215 : certified 54978907137 49554228168 [19, 29, 47] := branch (tc entry2212 (tc entry2214 (ce (by decide))))

private lemma entry2216 : certified 514987423152279 505549975968000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2217 : certified 17758187005251 16851665865600 [29, 47] := branch (tc entry2216 (ce (by decide)))

private lemma entry2218 : certified 934641421329 842583293280 [19, 29, 47] := branch (tc entry2217 (ce (by decide)))

private lemma entry2219 : certified 8754786193588743 8594446440110400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2220 : certified 301889179089267 286481548003680 [29, 47] := branch (tc entry2219 (ce (by decide)))

private lemma entry2221 : certified 15888904162593 14324077400184 [19, 29, 47] := branch (tc entry2220 (ce (by decide)))

private lemma entry2222 : certified 190238433 161414424 [17, 19, 29, 47] := branch (tc entry2209 (tc entry2215 (tc entry2218 (tc entry2221 (ce (by decide))))))

private lemma entry2223 : certified 19601597421021 19321306552800 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2224 : certified 568446325209609 560961933582960 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2225 : certified 675917152449 644043551760 [29, 47] := branch (tc entry2223 (tc entry2224 (ce (by decide))))

private lemma entry2226 : certified 372430350999399 368070889830840 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2227 : certified 12842425896531 12269029661028 [29, 47] := branch (tc entry2226 (ce (by decide)))

private lemma entry2228 : certified 7076176668988581 6994312972113600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2229 : certified 244006092034089 233143765737120 [29, 47] := branch (tc entry2228 (ce (by decide)))

private lemma entry2230 : certified 35574586971 32202177588 [19, 29, 47] := branch (tc entry2225 (tc entry2227 (tc entry2229 (ce (by decide)))))

private lemma entry2231 : certified 333227156157357 329535617317200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2232 : certified 11490591591633 10984520577240 [29, 47] := branch (tc entry2231 (ce (by decide)))

private lemma entry2233 : certified 6331315966989783 6277653509892660 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2234 : certified 218321240241027 209255116996422 [29, 47] := branch (tc entry2233 (ce (by decide)))

private lemma entry2235 : certified 604767978507 549226028862 [19, 29, 47] := branch (tc entry2232 (tc entry2234 (ce (by decide))))

private lemma entry2236 : certified 5664861654675069 5603178900312000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2237 : certified 195340057057761 186772630010400 [29, 47] := branch (tc entry2236 (ce (by decide)))

private lemma entry2238 : certified 10281055634619 9338631500520 [19, 29, 47] := branch (tc entry2237 (ce (by decide)))

private lemma entry2239 : certified 2092622763 1789009866 [17, 19, 29, 47] := branch (tc entry2230 (tc entry2235 (tc entry2238 (ce (by decide)))))

private lemma entry2240 : certified 215617571631231 212679645062400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2241 : certified 6252909577305699 6174799028311680 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2242 : certified 7435088676939 7089321502080 [29, 47] := branch (tc entry2240 (tc entry2241 (ce (by decide))))

private lemma entry2243 : certified 4096733860993389 4051547238438720 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2244 : certified 141266684861841 135051574614624 [29, 47] := branch (tc entry2243 (ce (by decide)))

private lemma entry2245 : certified 391320456681 354466075104 [19, 29, 47] := branch (tc entry2242 (tc entry2244 (ce (by decide))))

private lemma entry2246 : certified 3665498717730927 3627369501897600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2247 : certified 126396507507963 120912316729920 [29, 47] := branch (tc entry2246 (ce (by decide)))

private lemma entry2248 : certified 6652447763577 6045615836496 [19, 29, 47] := branch (tc entry2247 (ce (by decide)))

private lemma entry2249 : certified 23018850393 19692559728 [17, 19, 29, 47] := branch (tc entry2245 (tc entry2248 (ce (by decide))))

private lemma entry2250 : certified 2371793287943541 2339621368668000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2251 : certified 81785975446329 77987378955600 [29, 47] := branch (tc entry2250 (ce (by decide)))

private lemma entry2252 : certified 4304525023491 3899368947780 [19, 29, 47] := branch (tc entry2251 (ce (by decide)))

private lemma entry2253 : certified 253207354323 216631608210 [17, 19, 29, 47] := branch (tc entry2252 (ce (by decide)))

private lemma entry2254 : certified 17294403 13451202 [11, 17, 19, 29, 47] := branch (tc entry2222 (tc entry2239 (tc entry2249 (tc entry2253 (ce (by decide))))))

private lemma entry2255 : certified 12473743813377 12202930713600 [47] := branch (tc (fun _=>quick 33 0 (by decide)) (tc (fun _=>quick 33 0 (by decide)) (ce (by decide))))

private lemma entry2256 : certified 361738570587933 354291755051520 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2257 : certified 430129097013 406764357120 [29, 47] := branch (tc entry2255 (tc entry2256 (ce (by decide))))

private lemma entry2258 : certified 237001132454163 232465830094080 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2259 : certified 6873032841170727 6749257933731456 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2260 : certified 8172452843247 7748861003136 [29, 47] := branch (tc entry2258 (tc entry2259 (ce (by decide))))

private lemma entry2261 : certified 4503021516629097 4417460918323200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2262 : certified 155276604021693 147248697277440 [29, 47] := branch (tc entry2261 (ce (by decide)))

private lemma entry2263 : certified 22638373527 20338217856 [19, 29, 47] := branch (tc entry2257 (tc entry2260 (tc entry2262 (ce (by decide)))))

private lemma entry2264 : certified 212053644827409 208127762726400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2265 : certified 6149555699994861 6042642711156480 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2266 : certified 7312194649221 6937592090880 [29, 47] := branch (tc entry2264 (tc entry2265 (ce (by decide))))

private lemma entry2267 : certified 4029019251720771 3964833879937920 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2268 : certified 138931698335199 132161129331264 [29, 47] := branch (tc entry2267 (ce (by decide)))

private lemma entry2269 : certified 384852349959 346879604544 [19, 29, 47] := branch (tc entry2266 (tc entry2268 (ce (by decide))))

private lemma entry2270 : certified 3604911962065953 3538849906944000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2271 : certified 124307309036757 117961663564800 [29, 47] := branch (tc entry2270 (ce (by decide)))

private lemma entry2272 : certified 6542489949303 5898083178240 [19, 29, 47] := branch (tc entry2271 (ce (by decide)))

private lemma entry2273 : certified 1331669031 1129900992 [17, 19, 29, 47] := branch (tc entry2263 (tc entry2269 (tc entry2272 (ce (by decide)))))

private lemma entry2274 : certified 137211181947147 135249148742400 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (tc (fun _=>quick 0 0 (by decide)) (ce (by decide))))

private lemma entry2275 : certified 3979124276467263 3926733618487680 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2276 : certified 4731420067143 4508304958080 [29, 47] := branch (tc entry2274 (tc entry2275 (ce (by decide))))

private lemma entry2277 : certified 2607012456995793 2576496283542720 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2278 : certified 89896981275717 85883209451424 [29, 47] := branch (tc entry2277 (ce (by decide)))

private lemma entry2279 : certified 249022108797 225415247904 [19, 29, 47] := branch (tc entry2276 (tc entry2278 (ce (by decide))))

private lemma entry2280 : certified 2332590093101499 2306749370217600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2281 : certified 80434141141431 76891645673920 [29, 47] := branch (tc entry2280 (ce (by decide)))

private lemma entry2282 : certified 4233375849549 3844582283696 [19, 29, 47] := branch (tc entry2281 (ce (by decide)))

private lemma entry2283 : certified 14648359341 12523069328 [17, 19, 29, 47] := branch (tc entry2279 (tc entry2282 (ce (by decide))))

private lemma entry2284 : certified 1509323001418617 1488757547059200 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2285 : certified 52045620738573 49625251568640 [29, 47] := branch (tc entry2284 (ce (by decide)))

private lemma entry2286 : certified 2739243196767 2481262578432 [19, 29, 47] := branch (tc entry2285 (ce (by decide)))

private lemma entry2287 : certified 161131952751 137847921024 [17, 19, 29, 47] := branch (tc entry2286 (ce (by decide)))

private lemma entry2288 : certified 121060821 94158416 [11, 17, 19, 29, 47] := branch (tc entry2273 (tc entry2283 (tc entry2287 (ce (by decide)))))

private lemma entry2289 : certified 87316206693639 85420515254400 [47] := branch (tc (fun _=>quick 358188885094891 0 (by decide)) (tc (fun _=>quick 41844287298536453 0 (by decide)) (ce (by decide))))

private lemma entry2290 : certified 2532169994115531 2480042292886080 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2291 : certified 3010903679091 2847350508480 [29, 47] := branch (tc entry2289 (tc entry2290 (ce (by decide))))

private lemma entry2292 : certified 1659007927179141 1627260815596320 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2293 : certified 57207169902729 54242027186544 [29, 47] := branch (tc entry2292 (ce (by decide)))

private lemma entry2294 : certified 158468614689 142367525424 [19, 29, 47] := branch (tc entry2291 (tc entry2293 (ce (by decide))))

private lemma entry2295 : certified 1484375513791863 1456894343505600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2296 : certified 51185362544547 48563144783520 [29, 47] := branch (tc entry2295 (ce (by decide)))

private lemma entry2297 : certified 2693966449713 2428157239176 [19, 29, 47] := branch (tc entry2296 (ce (by decide)))

private lemma entry2298 : certified 9321683217 7909306968 [17, 19, 29, 47] := branch (tc entry2294 (tc entry2297 (ce (by decide))))

private lemma entry2299 : certified 960478273630029 946744044069600 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2300 : certified 33119940470001 31558134802320 [29, 47] := branch (tc entry2299 (ce (by decide)))

private lemma entry2301 : certified 1743154761579 1577906740116 [19, 29, 47] := branch (tc entry2300 (ce (by decide)))

private lemma entry2302 : certified 102538515387 87661485562 [17, 19, 29, 47] := branch (tc entry2301 (ce (by decide)))

private lemma entry2303 : certified 847425747 659108914 [11, 17, 19, 29, 47] := branch (tc entry2298 (tc entry2302 (ce (by decide))))

private lemma entry2304 : certified 611213446855473 597943607040000 [47] := branch (tc (fun _=>quick 57 0 (by decide)) (ce (by decide)))

private lemma entry2305 : certified 21076325753637 19931453568000 [29, 47] := branch (tc entry2304 (ce (by decide)))

private lemma entry2306 : certified 1109280302823 996572678400 [19, 29, 47] := branch (tc entry2305 (ce (by decide)))

private lemma entry2307 : certified 65251782519 55365148800 [17, 19, 29, 47] := branch (tc entry2306 (ce (by decide)))

private lemma entry2308 : certified 6723347915410203 6627208311360000 [47] := branch (tc (fun _=>quick 0 0 (by decide)) (ce (by decide)))

private lemma entry2309 : certified 231839583290007 220906943712000 [29, 47] := branch (tc entry2308 (ce (by decide)))

private lemma entry2310 : certified 12202083331053 11045347185600 [19, 29, 47] := branch (tc entry2309 (ce (by decide)))

private lemma entry2311 : certified 717769607709 613630399200 [17, 19, 29, 47] := branch (tc entry2310 (ce (by decide)))

private lemma entry2312 : certified 5931980229 4613762400 [11, 17, 19, 29, 47] := branch (tc entry2307 (tc entry2311 (ce (by decide))))

private lemma entry2313 : certified 4278494127988311 4185605249539200 [47] := branch (tc (fun _=>quick 60323922718167259 0 (by decide)) (ce (by decide)))

private lemma entry2314 : certified 147534280275459 139520174984640 [29, 47] := branch (tc entry2313 (ce (by decide)))

private lemma entry2315 : certified 7764962119761 6976008749232 [19, 29, 47] := branch (tc entry2314 (ce (by decide)))

private lemma entry2316 : certified 456762477633 387556041624 [17, 19, 29, 47] := branch (tc entry2315 (ce (by decide)))

private lemma entry2317 : certified 41523861603 32296336802 [11, 17, 19, 29, 47] := branch (tc entry2316 (ce (by decide)))

private lemma row : certified 3 2 [7, 11, 17, 19, 29, 47] := branch (tc entry695 (tc entry1140 (tc entry1523 (tc entry1821 (tc entry1996 (tc entry2120 (tc entry2199 (tc entry2254 (tc entry2288 (tc entry2303 (tc entry2312 (tc entry2317 (ce (by decide))))))))))))))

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

private def start : Finset ℕ := {1,3,7,11,17,19}
private lemma initial : band start 17 := by
  intro i lo hi
  change i+17 ≤ 58 at hi
  have u : i ≤ 41 := by omega
  interval_cases i
  · exact ⟨{17},by decide,by decide⟩
  · exact ⟨{1,17},by decide,by decide⟩
  · exact ⟨{19},by decide,by decide⟩
  · exact ⟨{1,19},by decide,by decide⟩
  · exact ⟨{1,3,17},by decide,by decide⟩
  · exact ⟨{3,19},by decide,by decide⟩
  · exact ⟨{1,3,19},by decide,by decide⟩
  · exact ⟨{7,17},by decide,by decide⟩
  · exact ⟨{1,7,17},by decide,by decide⟩
  · exact ⟨{7,19},by decide,by decide⟩
  · exact ⟨{1,7,19},by decide,by decide⟩
  · exact ⟨{11,17},by decide,by decide⟩
  · exact ⟨{1,11,17},by decide,by decide⟩
  · exact ⟨{11,19},by decide,by decide⟩
  · exact ⟨{1,11,19},by decide,by decide⟩
  · exact ⟨{1,3,11,17},by decide,by decide⟩
  · exact ⟨{3,11,19},by decide,by decide⟩
  · exact ⟨{1,3,11,19},by decide,by decide⟩
  · exact ⟨{7,11,17},by decide,by decide⟩
  · exact ⟨{17,19},by decide,by decide⟩
  · exact ⟨{1,17,19},by decide,by decide⟩
  · exact ⟨{1,7,11,19},by decide,by decide⟩
  · exact ⟨{3,17,19},by decide,by decide⟩
  · exact ⟨{1,3,17,19},by decide,by decide⟩
  · exact ⟨{1,3,7,11,19},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 7, 11, 17, 19, 21, 29, 33, 47, 51, 57, 77, 87, 119, 133, 141, 187, 203, 209, 231, 319, 323, 329, 357, 399, 493, 517, 551, 561, 609, 627, 799, 893, 957, 969, 987, 1309, 1363, 1463, 1479, 1551, 1653, 2233, 2261, 2397, 2679, 3451, 3553, 3619, 3857, 3927, 4089, 4389, 5423, 5593, 6061, 6251, 6699, 6783, 8789, 9367, 9541, 9823, 10353, 10659, 10857, 11571, 14993, 15181, 16269, 16779, 18183, 18753, 23171, 24871, 25897, 26367, 28101, 28623, 29469, 37961, 42427, 44979, 45543, 61523, 65569, 68761, 69513, 74613, 77691, 103037, 104951, 106267, 113883, 127281, 162197, 166991, 181279, 184569, 196707, 206283, 254881, 284867, 309111, 314853, 318801, 440249, 486591, 500973, 543837, 721259, 764643, 854601, 1168937, 1320747, 1784167, 1994069, 2163777, 3081743, 3506811, 4842739, 5352501, 5982207, 9245229, 14528217, 33899173]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 101697519 19 17 97368081 0 0 coinsK := by decide
private lemma smallB {A E : ℕ} (hE : 0 < E) (lo : E < 17)
    (he : 2*A*3+E = sig (A*3)) (ho : Odd A) (mult : 4 ∣ sig (A*3))
    (ne : sig (A*3) ≠ 2*(A*3)+6) (tiny : sig (A*3) ≠ 2*(A*3)+2) : E=10 ∨ E=14 := by
  obtain ⟨v,hv⟩ := ho
  omega

set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 49 ≤ p) (hq : p+2 ≤ q)
    (c d e f g h a b : ℕ) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 3*7^c*11^d*17^e*19^f*29^g*47^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 3*7^c*11^d*17^e*19^f*29^g*47^h
  let D := 2*geomSum 7 c*geomSum 11 d*geomSum 17 e*geomSum 19 f*geomSum 29 g*geomSum 47 h
  let m := p^a*q^b
  have em : n = 1*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 101697519 ≤ 1*N := Nat.mul_le_mul_left 1 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.le_self_pow hc.ne' 7)) (Nat.le_self_pow hd.ne' 11))
      (Nat.le_self_pow he.ne' 17)) (Nat.le_self_pow hf.ne' 19)) (Nat.le_self_pow hg.ne' 29)) (Nat.le_self_pow hh.ne' 47))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 49^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 49^8 ≤ m := by
      rw [show 49^8=49^7*49 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 101697519*49^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 49 ≤ x) : (1*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 49) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=1) (by decide) (by decide)).mul_left
      (((((((sm (i:=3) (by decide) (by decide)).mul_left ((sm (i:=7) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=11) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=17) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=29) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=47) (by decide) (by decide)).pow_left _))
  have sv : sig (1*N) = 2*D := by
    have base : sig 3 = 4 := by decide
    rw [show 1*N = 3*7^c*11^d*17^e*19^f*29^g*47^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (3*7^c*11^d*17^e*19^f*29^g) (47^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d*17^e*19^f) (29^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d*17^e) (19^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c*11^d) (17^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3*7^c) (11^d) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (3) (7^c) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 7),
      sigSum (by norm_num : Nat.Prime 11),
      sigSum (by norm_num : Nat.Prime 17),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 29),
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
  have le := boundQ ctrl hp (by omega : p<q) ha hb dt df top ab 101697519 vl (by decide)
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
  let M := 7^(c-1)*11^(d-1)*17^(e-1)*19^(f-1)*29^(g-1)*47^(h-1)*m
  have en : 1*N*m = 101697519*M := by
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
      (bound_pwr (by norm_num : Nat.Prime 17) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 19) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 29) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 3 < x) : x.Coprime 3 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)
  have co : (33899173*M).Coprime 3 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 101697519*M = 33899173*M*3 := by ring
  rw [rel] at ne mult tiny upperGap
  refine concludeBand rel co bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
  intro E pos h6 lo hE
  have oddN : Odd (33899173*M) := (show Odd 33899173 by decide).mul
    (((((((show Odd 7 by decide).pow.mul (show Odd 11 by decide).pow).mul (show Odd 17 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 29 by decide).pow).mul (show Odd 47 by decide).pow).mul ((P.odd_of_ne_two (by omega)).pow.mul (Q.odd_of_ne_two (by omega)).pow))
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
  closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (19, 1, false), (29, 1, false), (47, 1, false)] 49 2 (10 ^ 21) := by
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
  have en : n = 3*7^e1*11^e2*17^e3*19^e4*29^e5*47^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e1 e2 e3 e4 e5 e6 a b he1 he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := caseK
