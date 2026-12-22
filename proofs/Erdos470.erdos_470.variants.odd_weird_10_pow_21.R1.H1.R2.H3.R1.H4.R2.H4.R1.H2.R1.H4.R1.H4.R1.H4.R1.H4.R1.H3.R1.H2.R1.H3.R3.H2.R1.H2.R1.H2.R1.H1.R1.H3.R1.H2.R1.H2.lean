import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
/-
Erdős 470, Fang's bound (arXiv:2207.12906).
Astra 6.3 Medium, extending the team's maximal subset-sum argument.
We grow the interval using the first one or two remaining prime factors.
Excess 18 forces a short arithmetic progression once the smallest free
prime and the exponents in the prefix have been fixed. For the final prime power, the sum of the proper divisors divides
that power minus one, giving a finite test on this progression.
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
    (rel : B*M = A*9) (cop : A.Coprime 9)
    (mx : bounded (W*p) M) (smallM : M < W*W) (dp : p ∣ M) (pp : 0 < p) (pw : p ≤ W) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (cap : 8*B+9*L ≤ 9*S)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*A*9+E = sig (A*9) → hits b E)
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
  have he : 2*A*9+E = sig (A*9) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 9 = 13 by decide] at val
  have defA := sig_def np (by decide : 1 < 9) (show A*9 ∣ B*M by rw [rel]) defi
  have hcap := Nat.mul_le_mul_right M cap
  rw [add_mul,mul_assoc,mul_assoc,mul_assoc] at hcap
  have lm := Nat.mul_le_mul_left L (show 1 ≤ M from mp)
  rw [mul_one] at lm
  have rep : ∃ w ⊆ (B*M).divisors, wt w = E := by
    by_cases big : L ≤ E
    · obtain ⟨w,hw',e⟩ := bz E big (by omega)
      exact ⟨w,hw'.trans hsub,e⟩
    · obtain ⟨w,hw',e⟩ := small E (by omega) (by omega) he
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
private def period (M : ℕ) := if 18 ∣ M then M/18 else 1

private lemma progression {A M x m v : ℕ}
    (eq : A*m+18=M*v) (inv : A*x%M=18) : period M ∣ m+x := by
  have splitA : A*x = 18+M*(A*x/M) := by rw [← inv,Nat.mod_add_div]
  have d : M ∣ 18*(m+x) := by
    have witness : x*(A*m+18) = M*((A*x/M)*m)+18*(m+x) := by
      calc
        _ = (A*x)*m+18*x := by ring
        _ = _ := by nth_rw 1 [splitA]; ring
    rw [eq] at witness
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
      (witness ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  unfold period
  split
  next h =>
    have e := Nat.mul_div_cancel' h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<18) (by rw [e]; exact d)
  next _ => exact one_dvd _
private def progress (A M : ℕ) : ℕ → ℕ → Bool
  | n,0 => decide (2*10^21 ≤ 1*A*n)
  | n,k+1 =>
    let v := (A*n+18)/M
    decide (¬ (n < v ∧ v-n ∣ n-1)) && progress A M (n+period M) k

private lemma progress_sound {A M m v : ℕ} (pos : 0 < M) (top : 1*A*m < 2*10^21)
    (eq : A*m+18=M*v) (ad : m < v ∧ v-m ∣ m-1)
    (n k : ℕ) (h : progress A M n k = true)
    (j : ℕ) (hj : m=n+period M*j) : False := by
  induction k generalizing n j with
  | zero =>
    have big : 2*10^21 ≤ 1*A*n := of_decide_eq_true h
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
  decide (¬ x ∣ 18 ∧ x ∣ A ∧ x ∣ M) ||
  (decide (0 < x ∧ x < period M ∧ A*x%M = 18 ∧ 0 < M) && progress A M (period M-x) k)

private def suspect (N D a p : ℕ) : Prop :=
  p.Prime ∧ D*geomSum p a < N*p^a ∧ ∃ m v : ℕ, 1*(N*p^a)*m < 2*10^21 ∧
    N*p^a*m+18=D*geomSum p a*v ∧ (m<v ∧ v-m ∣ m-1)

private lemma checkP_sound {N D a p x k : ℕ}
    (h : checkP N D a p x k = true) : ¬ suspect N D a p := by
  rintro ⟨P,defic,m,v,top,eq,ad⟩
  let A := N*p^a
  let M := D*geomSum p a
  change A*m+18=M*v at eq
  unfold checkP at h
  rcases Bool.or_eq_true_iff.mp h with small|big
  · rcases Bool.or_eq_true_iff.mp small with comp|gcd
    · rcases Bool.or_eq_true_iff.mp comp with d|l
      · obtain ⟨lo,hi,d⟩ := of_decide_eq_true d
        rcases (Nat.dvd_prime P).mp d with e|e <;> omega
      · exact defic.not_ge (of_decide_eq_true l)
    · obtain ⟨lo,da,dm⟩ := of_decide_eq_true gcd
      have d : x ∣ A*m+18 := eq ▸ dvd_mul_of_dvd_left dm _
      exact lo ((Nat.dvd_add_right (dvd_mul_of_dvd_left da m)).mp d)
  obtain ⟨a1,run⟩ := Bool.and_eq_true_iff.mp big
  obtain ⟨lo,hi,inv,mp⟩ := of_decide_eq_true a1
  change A*x%M=18 at inv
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
private def barrier (N D a : ℕ) := ∀ p m v : ℕ,
    49 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    1*(N*p^a)*m < 2*10^21 → N*p^a*m+18 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 49 n)
    (cap : 2*10^21 ≤ 1*(N*(49+2*n)^a)*(49+2*n) ∨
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

private def noGap (N D k : ℕ) : Prop :=
  ∀ m v : ℕ, 0 < m → 1*N*m < 2*10^21 → N*m+k = D*v → False

private lemma quick {N D k : ℕ} (x : ℕ)
    (cert : (¬ x ∣ k ∧ x ∣ N ∧ x ∣ D) ∨
      (0 < x*N%D ∧ 2*10^21*(x*N%D) ≤ N*(D-x*k%D))) : noGap N D k := by
  intro m v pos top eq
  rcases cert with ⟨nd,dn,dd⟩|⟨gp,cap⟩
  · exact nd ((Nat.dvd_add_right (dvd_mul_of_dvd_left dn m)).mp (eq ▸ dvd_mul_of_dvd_left dd _))
  have dv : D ∣ (x*N%D)*m + x*k%D := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have h : D ∣ (x*N)*m+x*k := by rw [mul_assoc,←mul_add,eq];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    rw [Nat.dvd_iff_mod_eq_zero] at h
    simpa only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod] using h
  have low := Nat.le_of_dvd (Nat.add_pos_left (Nat.mul_pos gp pos) _) dv
  have s := Nat.mul_le_mul_left N (show D-x*k%D ≤ (x*N%D)*m by omega)
  rw [one_mul] at top
  have bad := Nat.mul_lt_mul_of_pos_right top gp
  exact bad.not_ge (cap.trans (s.trans_eq (by ring)))
private def ctrl (N D : ℕ) : Prop :=
  2*10^21 ≤ N*49*(50000000*49) ∨ D*49*(50000000*49) ≤ N*48*(50000000*49-1)
private instance (N D : ℕ) : Decidable (ctrl N D) := by unfold ctrl; infer_instance
private lemma boundQ {N D p q a b : ℕ} (ok : ctrl N D) (hp : 49 ≤ p)
    (ha : 0<a) (hb : 0<b) (top : N*(p^a*q^b)<2*10^21)
    (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b)) : q ≤ 50000000*p := by
  by_contra! big
  have hq : 50000000*49 ≤ q := by omega
  rcases ok with sz|rat
  · rw [mul_assoc] at sz
    exact top.not_ge (sz.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _))
      (hq.trans (Nat.le_self_pow hb.ne' _)))))
  have lim := Nat.mul_le_mul (geomRate (show 48+1≤p by omega) a) (geomRate (show 50000000*49-1+1≤q by omega) b)
  have ll := Nat.mul_le_mul_left D lim
  have ol := Nat.mul_le_mul_right (p^a*q^b) rat
  nlinarith only [ab,ll,ol]
private def guardX (N D : ℕ) := ∀ E m v : ℕ, 0<E → E<19 → 0 < m → N*m < 2*10^21 →
  N*m+E = D*v → (E=2 ∨ E=5 ∨ E=6 ∨ E=14 ∨ E=15 ∨ E=18) →
  E=18 ∧ ∀ a, 1≤a → a≤6 → barrier N D a
private lemma huge {N D : ℕ} (g : ℕ) (t : 19≤g ∧ g ∣ N ∧ g ∣ D) : guardX N D := by
  intro E m v pos low _ _ eq _
  have de : g ∣ E := (Nat.dvd_add_right (dvd_mul_of_dvd_left t.2.1 m)).mp (eq ▸ dvd_mul_of_dvd_left t.2.2 _)
  have := Nat.le_of_dvd pos de
  omega
private lemma holes {N D : ℕ} (ev : 2 ∣ N ∧ 2 ∣ D) (h2 : noGap N D 2)
    (h6 : noGap N D 6) (h14 : noGap N D 14) (h18 : noGap N D 18 ∨ ∀ a, 1≤a → a≤6 → barrier N D a) :
    guardX N D := by
  intro E m v pos low pm top eq gap
  have de : 2 ∣ E := (Nat.dvd_add_right (dvd_mul_of_dvd_left ev.1 m)).mp (eq ▸ dvd_mul_of_dvd_left ev.2 _)
  rw [←one_mul N] at top
  rcases show E=2 ∨ E=6 ∨ E=14 ∨ E=18 by omega with rfl|rfl|rfl|rfl
  · exact False.elim (h2 m v pm top eq)
  · exact False.elim (h6 m v pm top eq)
  · exact False.elim (h14 m v pm top eq)
  · exact ⟨rfl,h18.resolve_left (fun h => h m v pm top eq)⟩
private def certified (N D : ℕ) : List ℕ → Prop
  | [] => N*49^2 < 2*10^21 → ctrl N D ∧ guardX N D
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 2*10^21 ≤ N*xs.prod*49^2) : certified N D xs := by
  induction xs generalizing N D with
  | nil =>
    intro h
    simp only [List.prod_nil, mul_one] at size
    exact False.elim (size.not_gt h)
  | cons x xs ih =>
    intro e h hx
    apply ih
    rw [List.prod_cons,← mul_assoc] at size
    exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : e ≠ 0) x))))

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 2*10^21 ≤ (N*x^k)*xs.prod*49^2) :
    above N D x k xs := by
  intro e h hx
  apply vacant
  exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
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
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_1_49 : safe 3449689362 3373793280 1 49 21 :=
  scan_sound 3449689362 3373793280 1 49 [(7,0),(3,0),(6454625693,1),(5,0),(3,0),(3720576371,1),(558,0),(3,0),(5,0),(12004549867,1),(3,0),(6956561399,1),(5800562553,0),(3,0),(7,0),(6290060591,0),(3,0),(126,0),(5,0),(3,0),(8468516201,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_2_49 : safe 3449689362 3373793280 2 49 21 :=
  scan_sound 3449689362 3373793280 2 49 [(7,0),(3,0),(126,0),(5,0),(3,0),(275916725289,0),(603629946169,0),(3,0),(5,0),(3906,0),(3,0),(320830093009,0),(404559787441,0),(3,0),(7,0),(5418,0),(3,0),(342,0),(5,0),(3,0),(291189068689,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_3_49 : safe 3449689362 3373793280 3 49 21 :=
  scan_sound 3449689362 3373793280 3 49 [(7,0),(3,0),(16003395548357,0),(5,0),(3,0),(12513294701291,0),(558,0),(3,0),(5,0),(35403056654803,0),(3,0),(7941850526759,0),(17562130520617,0),(3,0),(7,0),(28541983422351,0),(3,0),(126,0),(5,0),(3,0),(98514396415481,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_4_49 : safe 3449689362 3373793280 4 49 21 :=
  scan_sound 3449689362 3373793280 4 49 [(7,0),(3,0),(1500986816713809,0),(5,0),(3,0),(295084074925329,0),(1644929850676529,0),(3,0),(5,0),(2987576735604529,0),(3,0),(293593749601569,0),(4831790334872289,0),(3,0),(7,0),(5086600888124609,0),(3,0),(7389471104211569,0),(5,0),(3,0),(6788297150627489,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_5_49 : safe 3449689362 3373793280 5 49 21 :=
  scan_sound 3449689362 3373793280 5 49 [(7,0),(3,0),(126,0),(5,0),(3,0),(126,0),(3906,0),(3,0),(5,0),(3906,0),(3,0),(233458261379724119,0),(126,0),(3,0),(7,0),(5418,0),(3,0),(2394,0),(5,0),(3,0),(126,0)] (by decide)

private lemma row_1_1_1_1_1_1 : certified 3449689362 3373793280 [] := by
  intro _
  refine ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inr ?_)⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=21) z_1_1_1_1_1_1_1_49 (by decide)
  · exact block (n:=21) z_1_1_1_1_1_1_2_49 (by decide)
  · exact block (n:=21) z_1_1_1_1_1_1_3_49 (by decide)
  · exact block (n:=21) z_1_1_1_1_1_1_4_49 (by decide)
  · exact block (n:=21) z_1_1_1_1_1_1_5_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1_1 : certified 73397646 70287360 [47] := branch (takeCase row_1_1_1_1_1_1 (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 2975461829 (by decide)) (quick 6 (by decide)) (Or.inl (quick 2975461829 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 115370218721 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 186 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 258 (by decide)⟩) (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_1_49 : safe 148336642566 145149788160 1 49 22 :=
  scan_sound 148336642566 145149788160 1 49 [(7,0),(3,0),(120798881111,0),(5,0),(3,0),(261864590297,0),(558,0),(3,0),(5,0),(329289403969,0),(3,0),(300743223653,0),(173202487531,0),(3,0),(7,0),(401760033037,0),(3,0),(126,0),(5,0),(3,0),(217086200507,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_2_49 : safe 148336642566 145149788160 2 49 22 :=
  scan_sound 148336642566 145149788160 2 49 [(7,0),(3,0),(126,0),(5,0),(3,0),(4528136771323,0),(4251151956523,0),(3,0),(5,0),(3906,0),(3,0),(31062996790003,0),(37895746328467,0),(3,0),(7,0),(5418,0),(3,0),(342,0),(5,0),(3,0),(60047155470643,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_3_49 : safe 148336642566 145149788160 3 49 22 :=
  scan_sound 148336642566 145149788160 3 49 [(7,0),(3,0),(453475212949199,0),(5,0),(3,0),(1507458391529537,0),(558,0),(3,0),(5,0),(1857193211625721,0),(3,0),(2606952334549493,0),(2918739703943419,0),(3,0),(7,0),(50924901978157,0),(3,0),(126,0),(5,0),(3,0),(3645707154447467,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_2_1_4_49 : safe 148336642566 145149788160 4 49 22 :=
  scan_sound 148336642566 145149788160 4 49 [(7,0),(3,0),(33273691244053363,0),(5,0),(3,0),(14886159989153203,0),(51770525411587603,0),(3,0),(5,0),(115302524110623763,0),(3,0),(85898033868621283,0),(69718876631568163,0),(3,0),(7,0),(166704970334645443,0),(3,0),(97328401157252563,0),(5,0),(3,0),(79917907293489763,0),(7,0)] (by decide)

private lemma row_1_1_1_1_2_1 : certified 148336642566 145149788160 [] := by
  intro _
  refine ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inr ?_)⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=22) z_1_1_1_1_2_1_1_49 (by decide)
  · exact block (n:=22) z_1_1_1_1_2_1_2_49 (by decide)
  · exact block (n:=22) z_1_1_1_1_2_1_3_49 (by decide)
  · exact block (n:=22) z_1_1_1_1_2_1_4_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1_2 : certified 3156098778 3023953920 [47] := branch (takeCase row_1_1_1_1_2_1 (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 11387193709 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 10860812102947 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 558 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))))))

private lemma row_1_1_1_1_3 : certified 135712247454 130031616000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 124961844361 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 2136417309421 (by decide)) (quick 6 (by decide)) (Or.inl (quick 2136417309421 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 554557055914729 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 186 (by decide)⟩) (capEnd (by decide))))))

private lemma row_1_1_1_1_4 : certified 5835626640522 5591361085440 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 14728877455387 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 697630060119367 (by decide)) (quick 6 (by decide)) (Or.inl (quick 697630060119367 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 18117137050393403 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_1_1_1_1_5 : certified 250931945542446 240428528271360 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 111734010003409 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 15907037078437887 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_1_1_1_6 : certified 10790073658325178 10338426717265920 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_1_1_1 : certified 1706922 1597440 [43, 47] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase row_1_1_1_1_3 (takeCase row_1_1_1_1_4 (takeCase row_1_1_1_1_5 (takeCase row_1_1_1_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_1_49 : safe 106940370222 104693022720 1 49 23 :=
  scan_sound 106940370222 104693022720 1 49 [(7,0),(3,0),(293493560003,0),(5,0),(3,0),(38290589741,0),(558,0),(3,0),(5,0),(43788554677,0),(3,0),(199917596969,0),(399523994983,0),(3,0),(7,0),(286280018161,0),(3,0),(126,0),(5,0),(3,0),(437097783671,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_2_49 : safe 106940370222 104693022720 2 49 23 :=
  scan_sound 106940370222 104693022720 2 49 [(7,0),(3,0),(126,0),(5,0),(3,0),(18983899388599,0),(15069818646439,0),(3,0),(5,0),(3906,0),(3,0),(16991019944719,0),(12872914694191,0),(3,0),(7,0),(5418,0),(3,0),(342,0),(5,0),(3,0),(35160527623759,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_3_49 : safe 106940370222 104693022720 3 49 23 :=
  scan_sound 106940370222 104693022720 3 49 [(7,0),(3,0),(251697971093147,0),(5,0),(3,0),(525688009204661,0),(558,0),(3,0),(5,0),(1176776783908813,0),(3,0),(806548025469689,0),(1778622612634807,0),(3,0),(7,0),(1970599148837521,0),(3,0),(126,0),(5,0),(3,0),(770372183774951,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_4_49 : safe 106940370222 104693022720 4 49 23 :=
  scan_sound 106940370222 104693022720 4 49 [(7,0),(3,0),(22789758120402319,0),(5,0),(3,0),(517237178555599,0),(67832788767965359,0),(3,0),(5,0),(41271628329997999,0),(3,0),(22942249742187199,0),(36246253172675839,0),(3,0),(7,0),(34279923012173599,0),(3,0),(28865155938980719,0),(5,0),(3,0),(129897582683105599,0),(7,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_5_49 : safe 106940370222 104693022720 5 49 2 :=
  scan_sound 106940370222 104693022720 5 49 [(7,0),(3,0)] (by decide)

private lemma row_1_1_1_2_1_1 : certified 106940370222 104693022720 [] := by
  intro _
  refine ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inr ?_)⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=23) z_1_1_1_2_1_1_1_49 (by decide)
  · exact block (n:=23) z_1_1_1_2_1_1_2_49 (by decide)
  · exact block (n:=23) z_1_1_1_2_1_1_3_49 (by decide)
  · exact block (n:=23) z_1_1_1_2_1_1_4_49 (by decide)
  · exact block (n:=2) z_1_1_1_2_1_1_5_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2_1 : certified 2275327026 2181104640 [47] := branch (takeCase row_1_1_1_2_1_1 (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 212072573137 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 12684407835391 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 558 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))))))

private lemma row_1_1_1_2_2 : certified 97839062118 93837070080 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 39331731613 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3656378593139 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 121667234304637 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 558 (by decide)⟩) (capEnd (by decide))))))

private lemma row_1_1_1_2_3 : certified 4207079671074 4035043584000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 8621771513431 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 101879895018073 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 21524279310035959 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_1_1_1_2_4 : certified 180904425856182 173506923682560 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 425824392167557 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 11538041426655371 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_1_1_2_5 : certified 7778890311815826 7460797767920640 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 11135057393918479 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_1_1_2 : certified 52914582 49570560 [43, 47] := branch (takeCase row_1_1_1_2_1 (takeCase row_1_1_1_2_2 (takeCase row_1_1_1_2_3 (takeCase row_1_1_1_2_4 (takeCase row_1_1_1_2_5 (capEnd (by decide)))))))

private lemma row_1_1_1_3_1 : certified 70535137806 67616440320 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 107172091329 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 7351770111749 (by decide)) (quick 6 (by decide)) (Or.inl (quick 7351770111749 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 284114474473761 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 186 (by decide)⟩) (capEnd (by decide))))))

private lemma row_1_1_1_3_2 : certified 3033010925658 2909043671040 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 7734591954883 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 28811424915629 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 11978043273632227 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_1_1_1_3_3 : certified 130419469803294 125090414592000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 234709046131401 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 18601101070690861 (by decide)) (quick 6 (by decide)) (Or.inl (quick 18601101070690861 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_1_1_3_4 : certified 5608037201541642 5378889364193280 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 12042181866848987 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_1_1_3 : certified 1640352042 1536737280 [43, 47] := branch (takeCase row_1_1_1_3_1 (takeCase row_1_1_1_3_2 (takeCase row_1_1_1_3_3 (takeCase row_1_1_1_3_4 (capEnd (by decide))))))

private lemma row_1_1_1_4_1 : certified 2186589271986 2096111846400 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2152546856479 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 227611883427419 (by decide)) (quick 6 (by decide)) (Or.inl (quick 227611883427419 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 8306471860682431 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_1_1_1_4_2 : certified 94023338695398 90180448300800 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 58041009804253 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2483862150238899 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_1_1_4_3 : certified 4043003563902114 3877806915840000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 5723717405493271 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_1_1_4 : certified 50850913302 47638905600 [43, 47] := branch (takeCase row_1_1_1_4_1 (takeCase row_1_1_1_4_2 (takeCase row_1_1_1_4_3 (capEnd (by decide)))))

private lemma row_1_1_1_5_1 : certified 67784267431566 64979469434880 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide))))

private lemma row_1_1_1_5_2 : certified 2914723499557338 2795593991823360 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_1_1_5 : certified 1576378312362 1476806123520 [43, 47] := branch (takeCase row_1_1_1_5_1 (takeCase row_1_1_1_5_2 (capEnd (by decide))))

private lemma row_1_1_1_6_1 : certified 2101312290378546 2014363554677760 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4930791726459359 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_1_1_6 : certified 48867727683222 45780989879040 [43, 47] := branch (takeCase row_1_1_1_6_1 (capEnd (by decide)))

private lemma row_1_1_1 : certified 55062 49920 [31, 43, 47] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (capEnd (by decide))))))))

private lemma row_1_1_2_1_1 : certified 1688145858 1619537920 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 6863900807 (by decide)) (Or.inl (quick 14 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 434 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))))))

private lemma row_1_1_2_1_2 : certified 72590271894 69676938240 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 1302 (by decide)⟩) (capEnd (by decide))))))

private lemma row_1_1_2_1_3 : certified 3121381691442 2996145152000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 411640029654463 (by decide)) (Or.inl (quick 14 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))))

private lemma row_1_1_2_1_4 : certified 134219412732006 128834278343680 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 8910661917338301 (by decide)) (Or.inl (quick 14 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_1_2_1_5 : certified 5771434747476258 5539874005585920 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_1_2_1 : certified 39259206 36807680 [43, 47] := branch (takeCase row_1_1_2_1_1 (takeCase row_1_1_2_1_2 (takeCase row_1_1_2_1_3 (takeCase row_1_1_2_1_4 (takeCase row_1_1_2_1_5 (capEnd (by decide)))))))

private lemma row_1_1_2_2_1 : certified 52332521598 50256286080 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 1302 (by decide)⟩) (capEnd (by decide))))))

private lemma row_1_1_2_2_2 : certified 2250298428714 2162162489760 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))))

private lemma row_1_1_2_2_3 : certified 96762832434702 92974129248000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide))))

private lemma row_1_1_2_2_4 : certified 4160801794692186 3997888699852320 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_1_2_2 : certified 1217035386 1142188320 [43, 47] := branch (takeCase row_1_1_2_2_1 (takeCase row_1_1_2_2_2 (takeCase row_1_1_2_2_3 (takeCase row_1_1_2_2_4 (capEnd (by decide))))))

private lemma row_1_1_2_3_1 : certified 1622308169538 1557995479040 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 98108626484807 (by decide)) (Or.inl (quick 14 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))))

private lemma row_1_1_2_3_2 : certified 69759251290134 67029214586880 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide))))

private lemma row_1_1_2_3_3 : certified 2999647805475762 2882291636224000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_1_2_3 : certified 37728096966 35408988160 [43, 47] := branch (takeCase row_1_1_2_3_1 (takeCase row_1_1_2_3_2 (takeCase row_1_1_2_3_3 (capEnd (by decide)))))

private lemma row_1_1_2_4_1 : certified 50291553255678 48297910460800 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 2841362170191257 (by decide)) (Or.inl (quick 14 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_1_2_4_2 : certified 2162536789994154 2077907829597600 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_1_2_4 : certified 1169571005946 1097679783200 [43, 47] := branch (takeCase row_1_1_2_4_1 (takeCase row_1_1_2_4_2 (capEnd (by decide))))

private lemma row_1_1_2_5_1 : certified 1559038150926018 1497235274895360 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_1_2_5 : certified 36256701184326 34028074429440 [43, 47] := branch (takeCase row_1_1_2_5_1 (capEnd (by decide)))

private lemma row_1_1_2 : certified 1266426 1150240 [31, 43, 47] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (capEnd (by decide)))))))

private lemma row_1_1_3_1_1 : certified 38827354734 37252300800 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1584201841 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 659500253301 (by decide)) (quick 6 (by decide)) (Or.inl (quick 659500253301 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 159972431812049 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 186 (by decide)⟩) (capEnd (by decide))))))

private lemma row_1_1_3_1_2 : certified 1669576253562 1602695577600 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1443661944787 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 23072780408221 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2766074740115443 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_1_1_3_1_3 : certified 71791778903166 68916756480000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 52997419420409 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 5282853398603549 (by decide)) (quick 6 (by decide)) (Or.inl (quick 5282853398603549 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_1_3_1_4 : certified 3087046492836138 2963421375283200 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 5868624606374763 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_1_3_1 : certified 902961738 846643200 [43, 47] := branch (takeCase row_1_1_3_1_1 (takeCase row_1_1_3_1_2 (takeCase row_1_1_3_1_3 (takeCase row_1_1_3_1_4 (capEnd (by decide))))))

private lemma row_1_1_3_2_1 : certified 1203647996754 1155985459200 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1865369939311 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 74536529426113 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 6152729351793679 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_1_1_3_2_2 : certified 51756863860422 49733647142400 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 84924810531277 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 5534645762045891 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_1_3_2_3 : certified 2225545145998146 2138573099520000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3850673391563239 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_1_3_2 : certified 27991813878 26272396800 [43, 47] := branch (takeCase row_1_1_3_2_1 (takeCase row_1_1_3_2_2 (takeCase row_1_1_3_2_3 (capEnd (by decide)))))

private lemma row_1_1_3_3_1 : certified 37313087899374 35836713369600 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 83181973039281 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 2165407007791541 (by decide)) (quick 6 (by decide)) (Or.inl (quick 2165407007791541 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_1_3_3_2 : certified 1604462779673082 1541793145651200 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1717197254226067 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_1_3_3 : certified 867746230218 814470758400 [43, 47] := branch (takeCase row_1_1_3_3_1 (takeCase row_1_1_3_3_2 (capEnd (by decide))))

private lemma row_1_1_3_4_1 : certified 1156705724880594 1110939278592000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 181365953051951 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_1_3_4 : certified 26900133136758 25248619968000 [43, 47] := branch (takeCase row_1_1_3_4_1 (capEnd (by decide)))

private lemma row_1_1_3 : certified 29127798 26457600 [31, 43, 47] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (capEnd (by decide))))))

private lemma row_1_1_4_1_1 : certified 893029158882 856805847040 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 6678708891709 (by decide)) (quick 6 (by decide)) (Or.inl (quick 6678708891709 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 67437273422449 (by decide)) (quick 67437273422449 (by decide)) (quick 67437273422449 (by decide)) (Or.inl (quick 67437273422449 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 14566102705403421 (by decide)) (quick 6 (by decide)) (Or.inl (quick 14566102705403421 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_1_1_4_1_2 : certified 38400253831926 36862124282880 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 84972735242149 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 9629808664518009 (by decide)) (quick 6 (by decide)) (Or.inl (quick 9629808664518009 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_1_4_1_3 : certified 1651210914772818 1585090817024000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 3073583514733861 (by decide)) (quick 6 (by decide)) (Or.inl (quick 3073583514733861 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_1_4_1 : certified 20768119974 19472860160 [43, 47] := branch (takeCase row_1_1_4_1_1 (takeCase row_1_1_4_1_2 (takeCase row_1_1_4_1_3 (capEnd (by decide)))))

private lemma row_1_1_4_2_1 : certified 27683903925342 26587756440960 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4543411326057 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 7635526745368077 (by decide)) (quick 6 (by decide)) (Or.inl (quick 7635526745368077 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_1_4_2_2 : certified 1190407868789706 1143877794153120 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1413510043651259 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_1_4_2 : certified 643811719194 604267191840 [43, 47] := branch (takeCase row_1_1_4_2_1 (takeCase row_1_1_4_2_2 (capEnd (by decide))))

private lemma row_1_1_4_3_1 : certified 858201021685602 824247224852480 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 2576850980510589 (by decide)) (quick 6 (by decide)) (Or.inl (quick 2576850980510589 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_1_4_3 : certified 19958163295014 18732891473920 [43, 47] := branch (takeCase row_1_1_4_3_1 (capEnd (by decide)))

private lemma row_1_1_4 : certified 669939354 608526880 [31, 43, 47] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (capEnd (by decide)))))

private lemma row_1_1_5_1_1 : certified 20539670654286 19706537410560 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide))))

private lemma row_1_1_5_1_2 : certified 883205838134298 847828984504320 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_1_5_1 : certified 477666759402 447875850240 [43, 47] := branch (takeCase row_1_1_5_1_1 (takeCase row_1_1_5_1_2 (capEnd (by decide))))

private lemma row_1_1_5_2_1 : certified 636729790282866 611518489021440 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_1_5_2 : certified 14807669541462 13898147477760 [43, 47] := branch (takeCase row_1_1_5_2_1 (capEnd (by decide)))

private lemma row_1_1_5 : certified 15408605142 13996120320 [31, 43, 47] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (capEnd (by decide))))

private lemma row_1_1_6_1_1 : certified 472412425048578 453250363371520 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 2763008525754221 (by decide)) (quick 6 (by decide)) (Or.inl (quick 2763008525754221 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_1_6_1 : certified 10986335466246 10301144622080 [43, 47] := branch (takeCase row_1_1_6_1_1 (capEnd (by decide)))

private lemma row_1_1_6_2_1 : certified 14644785176505918 14064925338372480 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 32049742030842073 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_1_6_2 : certified 340576399453626 319657394053920 [43, 47] := branch (takeCase row_1_1_6_2_1 (capEnd (by decide)))

private lemma row_1_1_6 : certified 354397918266 321910769440 [31, 43, 47] := branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (capEnd (by decide))))

private lemma row_1_1_7_1_1 : certified 10865485776117294 10424758360473600 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 13712442744766801 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_1_7_1 : certified 252685715723658 236926326374400 [43, 47] := branch (takeCase row_1_1_7_1_1 (capEnd (by decide)))

private lemma row_1_1_7 : certified 8151152120118 7403947699200 [31, 43, 47] := branch (takeCase row_1_1_7_1 (capEnd (by decide)))

private lemma row_1_1 : certified 2394 2080 [23, 31, 43, 47] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_1_49 : safe 65544097878 64270761984 1 49 27 :=
  scan_sound 65544097878 64270761984 1 49 [(7,0),(3,0),(48735893903,0),(5,0),(3,0),(203185715489,0),(558,0),(3,0),(5,0),(229446030025,0),(3,0),(173068837133,0),(195033340867,0),(3,0),(7,0),(6210531829,0),(3,0),(126,0),(5,0),(3,0),(153953305619,0),(7,0),(3,0),(5,0),(126,0),(3,0),(346928090879,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_2_49 : safe 65544097878 64270761984 2 49 27 :=
  scan_sound 65544097878 64270761984 2 49 [(7,0),(3,0),(126,0),(5,0),(3,0),(12546227982931,0),(6584966874883,0),(3,0),(5,0),(3906,0),(3,0),(12160122237451,0),(4042778743723,0),(3,0),(7,0),(5418,0),(3,0),(342,0),(5,0),(3,0),(21246105221707,0),(7,0),(3,0),(5,0),(24682707343963,0),(3,0),(12648406856083,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_3_49 : safe 65544097878 64270761984 3 49 27 :=
  scan_sound 65544097878 64270761984 3 49 [(7,0),(3,0),(21574332465863,0),(5,0),(3,0),(103192019545289,0),(558,0),(3,0),(5,0),(238602511607617,0),(3,0),(517363170313757,0),(140413480279123,0),(3,0),(7,0),(989930752864789,0),(3,0),(126,0),(5,0),(3,0),(101543522966339,0),(7,0),(3,0),(5,0),(126,0),(3,0),(3303910263275159,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_4_49 : safe 65544097878 64270761984 4 49 27 :=
  scan_sound 65544097878 64270761984 4 49 [(7,0),(3,0),(26993617443835531,0),(5,0),(3,0),(32311810436045515,0),(1204432040683051,0),(3,0),(5,0),(1882635960284203,0),(3,0),(62361156113824891,0),(3719550168444859,0),(3,0),(7,0),(7953714708073051,0),(3,0),(101278109150245867,0),(5,0),(3,0),(135130545026819323,0),(7,0),(3,0),(5,0),(558,0),(3,0),(558,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_2_1_1_1_1_5_49 : safe 65544097878 64270761984 5 49 4 :=
  scan_sound 65544097878 64270761984 5 49 [(7,0),(3,0),(126,0),(5,0)] (by decide)

private lemma row_1_2_1_1_1_1 : certified 65544097878 64270761984 [] := by
  intro _
  refine ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inr ?_)⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=27) z_1_2_1_1_1_1_1_49 (by decide)
  · exact block (n:=27) z_1_2_1_1_1_1_2_49 (by decide)
  · exact block (n:=27) z_1_2_1_1_1_1_3_49 (by decide)
  · exact block (n:=27) z_1_2_1_1_1_1_4_49 (by decide)
  · exact block (n:=4) z_1_2_1_1_1_1_5_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_2_1_1_1 : certified 1394555274 1338974208 [47] := branch (takeCase row_1_2_1_1_1_1 (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 49592104277 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4105827777979 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 558 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))))))

private lemma row_1_2_1_1_2 : certified 59965876782 57606322176 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 49148548945 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 5135362386047 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 270984403787953 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 558 (by decide)⟩) (capEnd (by decide))))))

private lemma row_1_2_1_1_3 : certified 2578532701626 2477102284800 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3097223138419 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 263183351694077 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 10852444052691091 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_1_2_1_1_4 : certified 110876906169918 106515428677632 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 156156185819353 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2479113712602487 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_2_1_1_5 : certified 4767706965306474 4580163463569408 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1828075899004171 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_2_1_1 : certified 32431518 30431232 [43, 47] := branch (takeCase row_1_2_1_1_1 (takeCase row_1_2_1_1_2 (takeCase row_1_2_1_1_3 (takeCase row_1_2_1_1_4 (takeCase row_1_2_1_1_5 (capEnd (by decide)))))))

private lemma row_1_2_1_2_1 : certified 43231213494 41550043392 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 100167816709 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2730191171339 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 174196285570789 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 558 (by decide)⟩) (capEnd (by decide))))))

private lemma row_1_2_1_2_2 : certified 1858942180242 1787596185024 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2798744032399 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 189534178368641 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 5552543143598383 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_1_2_1_2_3 : certified 79934513750406 76867580275200 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 147301047810349 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 8799565565063267 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_2_1_2_4 : certified 3437184091267458 3305306896152768 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 6700906381334023 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_2_1_2 : certified 1005377058 944319168 [43, 47] := branch (takeCase row_1_2_1_2_1 (takeCase row_1_2_1_2_2 (takeCase row_1_2_1_2_3 (takeCase row_1_2_1_2_4 (capEnd (by decide))))))

private lemma row_1_2_1_3_1 : certified 1340167618314 1288093188096 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2041725867355 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 84293261862549 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3575113189175419 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_1_2_1_3_2 : certified 57627207587502 55417281933312 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 19269935380369 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2982003877772351 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_2_1_3_3 : certified 2477969926262586 2382972397977600 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4709607904054579 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_2_1_3 : certified 31166688798 29274845184 [43, 47] := branch (takeCase row_1_2_1_3_1 (takeCase row_1_2_1_3_2 (takeCase row_1_2_1_3_3 (capEnd (by decide)))))

private lemma row_1_2_1_4_1 : certified 41545196167734 39930930673920 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 102094649350981 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1349392739851083 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_2_1_4_2 : certified 1786443435212562 1717937540130240 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1943991175523407 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_2_1_4 : certified 966167352738 907521151680 [43, 47] := branch (takeCase row_1_2_1_4_1 (takeCase row_1_2_1_4_2 (capEnd (by decide))))

private lemma row_1_2_1_5_1 : certified 1287901081199754 1237858892734464 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_2_1_5 : certified 29951187934878 28133156653056 [43, 47] := branch (takeCase row_1_2_1_5_1 (capEnd (by decide)))

private lemma row_1_2_1 : certified 1046178 950976 [31, 43, 47] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (capEnd (by decide)))))))

private lemma row_1_2_2_1_1 : certified 32074771302 30852197376 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 1302 (by decide)⟩) (capEnd (by decide))))))

private lemma row_1_2_2_1_2 : certified 1379215165986 1327345673472 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))))

private lemma row_1_2_2_1_3 : certified 59306252137398 57076565145600 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide))))

private lemma row_1_2_2_1_4 : certified 2550168841908114 2454293002447104 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_2_2_1 : certified 745924914 701186304 [43, 47] := branch (takeCase row_1_2_2_1_1 (takeCase row_1_2_2_1_2 (takeCase row_1_2_2_1_3 (takeCase row_1_2_2_1_4 (capEnd (by decide))))))

private lemma row_1_2_2_2_1 : certified 994317910362 957382249824 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))))

private lemma row_1_2_2_2_2 : certified 42755670145566 41189195429928 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide))))

private lemma row_1_2_2_2_3 : certified 1838493816259338 1771157162174400 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_2_2_2 : certified 23123672334 21758687496 [43, 47] := branch (takeCase row_1_2_2_2_1 (takeCase row_1_2_2_2_2 (takeCase row_1_2_2_2_3 (capEnd (by decide)))))

private lemma row_1_2_2_3_1 : certified 30823855221222 29679813875712 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide))))

private lemma row_1_2_2_3_2 : certified 1325425774512546 1276906537880064 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_2_2_3 : certified 716833842354 674541224448 [43, 47] := branch (takeCase row_1_2_2_3_1 (takeCase row_1_2_2_3_2 (capEnd (by decide))))

private lemma row_1_2_2_4_1 : certified 955539511857882 920075194278240 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_2_2_4 : certified 22221849112974 20910799869960 [43, 47] := branch (takeCase row_1_2_2_4_1 (capEnd (by decide)))

private lemma row_1_2_2 : certified 24062094 21912072 [31, 43, 47] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (capEnd (by decide))))))

private lemma row_1_2_3_1_1 : certified 737719739946 709656330240 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 233792550379 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 25180158450437 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 464832176879371 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_1_2_3_1_2 : certified 31721948817678 30531350753280 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 47245843628353 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2805667079168399 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_2_3_1_3 : certified 1364043799160154 1312864210944000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 180280212447811 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_2_3_1 : certified 17156273022 16128552960 [43, 47] := branch (takeCase row_1_2_3_1_1 (takeCase row_1_2_3_1_2 (takeCase row_1_2_3_1_3 (capEnd (by decide)))))

private lemma row_1_2_3_2_1 : certified 22869311938326 22021522997760 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 52827338662069 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 415498246687067 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_2_3_2_2 : certified 983380413348018 947425978062720 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 826034676857503 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_2_3_2 : certified 531844463682 500489159040 [43, 47] := branch (takeCase row_1_2_3_2_1 (takeCase row_1_2_3_2_2 (capEnd (by decide))))

private lemma row_1_2_3_3_1 : certified 708948670088106 682689389690880 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 650696267773099 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_2_3_3 : certified 16487178374142 15515667947520 [43, 47] := branch (takeCase row_1_2_3_3_1 (capEnd (by decide)))

private lemma row_1_2_3 : certified 553428162 504017280 [31, 43, 47] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (capEnd (by decide)))))

private lemma row_1_2_4_1_1 : certified 16967554018758 16322151386112 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 29482449086797 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 5997827996853697 (by decide)) (quick 6 (by decide)) (Or.inl (quick 5997827996853697 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_2_4_1_2 : certified 729604822806594 702223467588864 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 456647640426599 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_2_4_1 : certified 394594279506 370957986048 [43, 47] := branch (takeCase row_1_2_4_1_1 (takeCase row_1_2_4_1_2 (capEnd (by decide))))

private lemma row_1_2_4_2_1 : certified 525994174581498 506496760200288 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 154914566136851 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_2_4_2 : certified 12232422664686 11511290004552 [43, 47] := branch (takeCase row_1_2_4_2_1 (capEnd (by decide)))

private lemma row_1_2_4_3_1 : certified 16305819412026438 15701909633439744 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 16770347692415117 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_2_4_3 : certified 379205102605266 356861582578176 [43, 47] := branch (takeCase row_1_2_4_3_1 (capEnd (by decide)))

private lemma row_1_2_4 : certified 12728847726 11592437064 [31, 43, 47] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (capEnd (by decide)))))

private lemma row_1_2_5_1_1 : certified 390253742431434 375409537671168 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_2_5_1_2 : certified 16780910924551662 16151142154807296 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_2_5_1 : certified 9075668428638 8532034947072 [43, 47] := branch (takeCase row_1_2_5_1_1 (takeCase row_1_2_5_1_2 (capEnd (by decide))))

private lemma row_1_2_5_2_1 : certified 12097866015374454 11649427215858432 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_2_5_2 : certified 281345721287778 264759709451328 [43, 47] := branch (takeCase row_1_2_5_2_1 (capEnd (by decide)))

private lemma row_1_2_5 : certified 292763497698 266626092096 [31, 43, 47] := branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (capEnd (by decide))))

private lemma row_1_2_6_1_1 : certified 8975836075922982 8634419422227456 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 14291412453865341 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_2_6_1 : certified 208740373858674 196236805050624 [43, 47] := branch (takeCase row_1_2_6_1_1 (capEnd (by decide)))

private lemma row_1_2_6 : certified 6733560447054 6132400157832 [31, 43, 47] := branch (takeCase row_1_2_6_1 (capEnd (by decide)))

private lemma row_1_2 : certified 45486 39624 [23, 31, 43, 47] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (capEnd (by decide))))))))

private lemma row_1_3_1_1_1 : certified 26496550206 25444024320 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 43007380569 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 3025346872829 (by decide)) (quick 6 (by decide)) (Or.inl (quick 3025346872829 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 76827350552761 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 186 (by decide)⟩) (capEnd (by decide))))))

private lemma row_1_3_1_1_2 : certified 1139351658858 1094671319040 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2827850997643 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 76289920492389 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2459795624467627 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_1_3_1_1_3 : certified 48992121330894 47071444992000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 67731089428001 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 11618669994463461 (by decide)) (quick 6 (by decide)) (Or.inl (quick 11618669994463461 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_3_1_1_4 : certified 2106661217228442 2024072712929280 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1319540062238947 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_3_1_1 : certified 616198842 578273280 [43, 47] := branch (takeCase row_1_3_1_1_1 (takeCase row_1_3_1_1_2 (takeCase row_1_3_1_1_3 (takeCase row_1_3_1_1_4 (capEnd (by decide))))))

private lemma row_1_3_1_2_1 : certified 821393056386 789559879680 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1351220184199 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 45929616980777 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1546571488801831 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_1_3_1_2_2 : certified 35319901424598 33969019368960 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 73548963304213 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 344226350631419 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_3_1_2_3 : certified 1518755761257714 1460685777408000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1418630452455871 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_3_1_2 : certified 19102164102 17944542720 [43, 47] := branch (takeCase row_1_3_1_2_1 (takeCase row_1_3_1_2_2 (takeCase row_1_3_1_2_3 (capEnd (by decide)))))

private lemma row_1_3_1_3_1 : certified 25463184747966 24477151395840 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 27045374578329 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 3922091132690749 (by decide)) (quick 6 (by decide)) (Or.inl (quick 3922091132690749 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_3_1_3_2 : certified 1094916944162538 1053073808916480 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 592703482644043 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_3_1_3 : certified 592167087162 556298895360 [43, 47] := branch (takeCase row_1_3_1_3_1 (takeCase row_1_3_1_3_2 (capEnd (by decide))))

private lemma row_1_3_1_4_1 : certified 789358727186946 758792488396800 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1263231734676039 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_3_1_4 : certified 18357179702022 17245283827200 [43, 47] := branch (takeCase row_1_3_1_4_1 (capEnd (by decide)))

private lemma row_1_3_1 : certified 19877382 18071040 [31, 43, 47] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (capEnd (by decide))))))

private lemma row_1_3_2_1_1 : certified 609420654738 586272727040 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 26488989285487 (by decide)) (Or.inl (quick 14 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))))

private lemma row_1_3_2_1_2 : certified 26205088153734 25223051642880 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide))))

private lemma row_1_3_2_1_3 : certified 1126818790610562 1084604545024000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_3_2_1 : certified 14172573366 13324380160 [43, 47] := branch (takeCase row_1_3_2_1_1 (takeCase row_1_3_2_1_2 (takeCase row_1_3_2_1_3 (capEnd (by decide)))))

private lemma row_1_3_2_2_1 : certified 18892040296878 18192775560960 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide))))

private lemma row_1_3_2_2_2 : certified 812357732765754 782702821293120 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_3_2_2 : certified 439349774346 413472171840 [43, 47] := branch (takeCase row_1_3_2_2_1 (takeCase row_1_3_2_2_2 (capEnd (by decide))))

private lemma row_1_3_2_3_1 : certified 585653249203218 563994363412480 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_3_2_3 : certified 13619843004726 12818053713920 [43, 47] := branch (takeCase row_1_3_2_3_1 (capEnd (by decide)))

private lemma row_1_3_2 : certified 457179786 416386880 [31, 43, 47] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (capEnd (by decide)))))

private lemma row_1_3_3_1_1 : certified 14016675058974 13485332889600 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 9709405543881 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 4878220662692141 (by decide)) (quick 6 (by decide)) (Or.inl (quick 4878220662692141 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_3_3_1_2 : certified 602717027535882 580175799091200 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1013973108091867 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_3_3_1 : certified 325969187418 306484838400 [43, 47] := branch (takeCase row_1_3_3_1_1 (takeCase row_1_3_3_1_2 (capEnd (by decide))))

private lemma row_1_3_3_2_1 : certified 434516926828194 418466736230400 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 381781373289751 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_3_3_2 : certified 10105044809958 9510607641600 [43, 47] := branch (takeCase row_1_3_3_2_1 (capEnd (by decide)))

private lemma row_1_3_3_3_1 : certified 13470024731674014 12972890239795200 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 12882651986394121 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_3_3_3 : certified 313256389108698 294838414540800 [43, 47] := branch (takeCase row_1_3_3_3_1 (capEnd (by decide)))

private lemma row_1_3_3 : certified 10515135078 9577651200 [31, 43, 47] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (capEnd (by decide)))))

private lemma row_1_3_4_1_1 : certified 322383526356402 310163716628480 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 1656743982631349 (by decide)) (quick 6 (by decide)) (Or.inl (quick 1656743982631349 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 59996532856203209 (by decide)) (quick 59996532856203209 (by decide)) (quick 59996532856203209 (by decide)) (Or.inl (quick 59996532856203209 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_3_4_1_2 : certified 13862491633325286 13344088990402560 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 33804743460743389 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_3_4_1 : certified 7497291310614 7049175377920 [43, 47] := branch (takeCase row_1_3_4_1_1 (takeCase row_1_3_4_1_2 (capEnd (by decide))))

private lemma row_1_3_4_2_1 : certified 9993889317048462 9624767831627520 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 11391258189140737 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_3_4_2 : certified 232416030629034 218744723446080 [43, 47] := branch (takeCase row_1_3_4_2_1 (capEnd (by decide)))

private lemma row_1_3_4 : certified 241848106794 220286730560 [31, 43, 47] := branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (capEnd (by decide))))

private lemma row_1_3_5_1_1 : certified 7414821106197246 7133766542622720 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_3_5_1 : certified 172437700144122 162131057786880 [43, 47] := branch (takeCase row_1_3_5_1_1 (capEnd (by decide)))

private lemma row_1_3_5 : certified 5562506456262 5066595555840 [31, 43, 47] := branch (takeCase row_1_3_5_1 (capEnd (by decide)))

private lemma row_1_3 : certified 864234 752960 [23, 31, 43, 47] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (capEnd (by decide)))))))

private lemma row_1_4_1_1_1 : certified 503434453914 483439976448 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 592481552227 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 157930784846767 (by decide)) (quick 6 (by decide)) (Or.inl (quick 157930784846767 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 237107187121539 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_1_4_1_1_2 : certified 21647681518302 20798906259456 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 51019251335593 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1640880136079783 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_4_1_1_3 : certified 930850305286986 894363956428800 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 303101062285179 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_4_1_1 : certified 11707777998 10987272192 [43, 47] := branch (takeCase row_1_4_1_1_1 (takeCase row_1_4_1_1_2 (takeCase row_1_4_1_1_3 (capEnd (by decide)))))

private lemma row_1_4_1_2_1 : certified 15606468071334 15001746769152 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 18838183004221 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1047561748525779 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_4_1_2_2 : certified 671078127067362 645416059863744 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 251735856759607 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_4_1_2 : certified 362941117938 340948790208 [43, 47] := branch (takeCase row_1_4_1_2_1 (takeCase row_1_4_1_2_2 (capEnd (by decide))))

private lemma row_1_4_1_3_1 : certified 483800510211354 465069257342976 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1190910980817955 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_4_1_3 : certified 11251174656078 10569755848704 [43, 47] := branch (takeCase row_1_4_1_3_1 (capEnd (by decide)))

private lemma row_1_4_1_4_1 : certified 14997815816551974 14417162085131520 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 21941332595121021 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_4_1_4 : certified 348786414338418 327662774662080 [43, 47] := branch (takeCase row_1_4_1_4_1 (capEnd (by decide)))

private lemma row_1_4_1 : certified 377670258 343352256 [31, 43, 47] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (capEnd (by decide))))))

private lemma row_1_4_2_1_1 : certified 11578992440022 11139262790656 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 968119921885621 (by decide)) (Or.inl (quick 14 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_4_2_1_2 : certified 497896674920946 479241465061632 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_4_2_1 : certified 269278893954 253165063424 [43, 47] := branch (takeCase row_1_4_2_1_1 (takeCase row_1_4_2_1_2 (capEnd (by decide))))

private lemma row_1_4_2_2_1 : certified 358948765640682 345665248472544 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide))))

private lemma row_1_4_2_2_2 : certified 15434796922549326 14871461712693768 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_4_2_2 : certified 8347645712574 7856028374376 [43, 47] := branch (takeCase row_1_4_2_2_1 (takeCase row_1_4_2_2_2 (capEnd (by decide))))

private lemma row_1_4_2_3_1 : certified 11127411734861142 10715970804611072 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_4_2_3 : certified 258777017089794 243544791013888 [43, 47] := branch (takeCase row_1_4_2_3_1 (capEnd (by decide)))

private lemma row_1_4_2 : certified 8686415934 7911408232 [31, 43, 47] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (capEnd (by decide)))))

private lemma row_1_4_3_1_1 : certified 266316826120506 256223187517440 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 482680752291379 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 68413500013463999 (by decide)) (quick 6 (by decide)) (Or.inl (quick 68413500013463999 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_4_3_1_2 : certified 11451623523181758 11023420317511680 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 979781284474393 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_4_3_1 : certified 6193414560942 5823254261760 [43, 47] := branch (takeCase row_1_4_3_1_1 (takeCase row_1_4_3_1_2 (capEnd (by decide))))

private lemma row_1_4_3_2_1 : certified 8255821609735686 7950925787650560 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 9111493503717229 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_4_3_2 : certified 191995851389202 180702858810240 [43, 47] := branch (takeCase row_1_4_3_2_1 (capEnd (by decide)))

private lemma row_1_4_3 : certified 199787566482 181976695680 [31, 43, 47] := branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (capEnd (by decide))))

private lemma row_1_4_4_1_1 : certified 6125287000771638 5893153456233472 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 17316173708318743 (by decide)) (quick 6 (by decide)) (Or.inl (quick 17316173708318743 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_4_4_1 : certified 142448534901666 133935305823488 [43, 47] := branch (takeCase row_1_4_4_1_1 (capEnd (by decide)))

private lemma row_1_4_4 : certified 4595114029086 4185478306984 [31, 43, 47] := branch (takeCase row_1_4_4_1 (capEnd (by decide)))

private lemma row_1_4 : certified 16420446 14306344 [23, 31, 43, 47] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (capEnd (by decide))))))

private lemma row_1_5_1_1_1 : certified 9565254624366 9185363066880 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide))))

private lemma row_1_5_1_1_2 : certified 411305948847738 395179370127360 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_5_1_1_3 : certified 17686155800452734 16992921673728000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_5_1_1 : certified 222447781962 208758251520 [43, 47] := branch (takeCase row_1_5_1_1_1 (takeCase row_1_5_1_1_2 (takeCase row_1_5_1_1_3 (capEnd (by decide)))))

private lemma row_1_5_1_2_1 : certified 296522893355346 285033297669120 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide))))

private lemma row_1_5_1_2_2 : certified 12750484414279878 12262909829264640 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_5_1_2 : certified 6895881240822 6478029492480 [43, 47] := branch (takeCase row_1_5_1_2_1 (takeCase row_1_5_1_2_2 (capEnd (by decide))))

private lemma row_1_5_1_3_1 : certified 9192209694015726 8836319270338560 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_5_1_3 : certified 213772318465482 200825437962240 [43, 47] := branch (takeCase row_1_5_1_3_1 (capEnd (by decide)))

private lemma row_1_5_1 : certified 7175734902 6523695360 [31, 43, 47] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (capEnd (by decide)))))

private lemma row_1_5_2_1_1 : certified 220000856360418 211646073999360 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide))))

private lemma row_1_5_2_1_2 : certified 9460036823497974 9105591320017920 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_5_2_1 : certified 5116298985126 4810138045440 [43, 47] := branch (takeCase row_1_5_2_1_1 (takeCase row_1_5_2_1_2 (capEnd (by decide))))

private lemma row_1_5_2_2_1 : certified 6820026547172958 6567642233792640 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_5_2_2 : certified 158605268538906 149264596222560 [43, 47] := branch (takeCase row_1_5_2_2_1 (capEnd (by decide)))

private lemma row_1_5_2 : certified 165041902746 150316813920 [31, 43, 47] := branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (capEnd (by decide))))

private lemma row_1_5_3_1_1 : certified 5060019696289614 4868242425446400 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_5_3_1 : certified 117674876657898 110641873305600 [43, 47] := branch (takeCase row_1_5_3_1_1 (capEnd (by decide)))

private lemma row_1_5_3 : certified 3795963763158 3457558540800 [31, 43, 47] := branch (takeCase row_1_5_3_1 (capEnd (by decide)))

private lemma row_1_5 : certified 311988474 271820640 [23, 31, 43, 47] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (capEnd (by decide)))))

private lemma row_1_6_1_1_1 : certified 181739837862954 174521901785088 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 415790735973611 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 1752912573591895 (by decide)) (quick 6 (by decide)) (Or.inl (quick 1752912573591895 (by decide)))⟩) (capEnd (by decide))))

private lemma row_1_6_1_1_2 : certified 7814813028107022 7508408183617536 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1273508214961729 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_6_1_1 : certified 4226507857278 3966406858752 [43, 47] := branch (takeCase row_1_6_1_1_1 (takeCase row_1_6_1_1_2 (capEnd (by decide))))

private lemma row_1_6_1_2_1 : certified 5633934973751574 5415632764768512 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2108613715601845 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_6_1_2 : certified 131021743575618 123082562835648 [43, 47] := branch (takeCase row_1_6_1_2_1 (capEnd (by decide)))

private lemma row_1_6_1 : certified 136338963138 123950214336 [31, 43, 47] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (capEnd (by decide))))

private lemma row_1_6_2_1_1 : certified 4180016270847942 4021275486964736 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))

private lemma row_1_6_2_1 : certified 97209680717394 91392624703744 [43, 47] := branch (takeCase row_1_6_2_1_1 (capEnd (by decide)))

private lemma row_1_6_2 : certified 3135796152174 2856019521992 [31, 43, 47] := branch (takeCase row_1_6_2_1 (capEnd (by decide)))

private lemma row_1_6 : certified 5927781006 5164592264 [23, 31, 43, 47] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (capEnd (by decide))))

private lemma row_1_7_1_1_1 : certified 3453056919396126 3315916137431040 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 939532167101129 (by decide)))⟩) (capEnd (by decide)))

private lemma row_1_7_1_1 : certified 80303649288282 75361730396160 [43, 47] := branch (takeCase row_1_7_1_1_1 (capEnd (by decide)))

private lemma row_1_7_1 : certified 2590440299622 2355054074880 [31, 43, 47] := branch (takeCase row_1_7_1_1 (capEnd (by decide)))

private lemma row_1_7 : certified 112627839114 98127253120 [23, 31, 43, 47] := branch (takeCase row_1_7_1 (capEnd (by decide)))

private lemma row_1 : certified 126 104 [19, 23, 31, 43, 47] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (capEnd (by decide)))))))))

private lemma row_2_1_1_1_1 : certified 513783522 500797440 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 10602 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))))))

private lemma row_2_1_1_1_2 : certified 22092691446 21545671680 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 10602 (by decide)⟩) (capEnd (by decide))))))

private lemma row_2_1_1_1_3 : certified 949985732178 926475264000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))))

private lemma row_2_1_1_1_4 : certified 40849386483654 39838447733760 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_1_1_1_5 : certified 1756523618797122 1713053263933440 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_1_1 : certified 11948454 11381760 [43, 47] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase row_2_1_1_1_3 (takeCase row_2_1_1_1_4 (takeCase row_2_1_1_1_5 (capEnd (by decide)))))))

private lemma row_2_1_1_2_1 : certified 15927289182 15540370560 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 10602 (by decide)⟩) (capEnd (by decide))))))

private lemma row_2_1_1_2_2 : certified 684873434826 668589124320 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))))

private lemma row_2_1_1_2_3 : certified 29449557697518 28749685536000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_1_1_2_4 : certified 1266330980993274 1236236831238240 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_1_2 : certified 370402074 353190240 [43, 47] := branch (takeCase row_2_1_1_2_1 (takeCase row_2_1_1_2_2 (takeCase row_2_1_1_2_3 (takeCase row_2_1_1_2_4 (capEnd (by decide))))))

private lemma row_2_1_1_3_1 : certified 493745964642 481767137280 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))))

private lemma row_2_1_1_3_2 : certified 21231076479606 20726936156160 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_1_1_3_3 : certified 912936288623058 891269203968000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_1_3 : certified 11482464294 10949253120 [43, 47] := branch (takeCase row_2_1_1_3_1 (takeCase row_2_1_1_3_2 (takeCase row_2_1_1_3_3 (capEnd (by decide)))))

private lemma row_2_1_1_4_1 : certified 15306124903902 14934796905600 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_1_1_4_2 : certified 658163370867786 642535694143200 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_1_4 : certified 355956393114 339427202400 [43, 47] := branch (takeCase row_2_1_1_4_1 (takeCase row_2_1_1_4_2 (capEnd (by decide))))

private lemma row_2_1_1_5_1 : certified 474489872020962 462978719723520 [47] := branch (takeCase (fun _ => ⟨by decide, huge 16758 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_1_5 : certified 11034648186534 10522243630080 [43, 47] := branch (takeCase row_2_1_1_5_1 (capEnd (by decide)))

private lemma row_2_1_1_6_1 : certified 14709186032649822 14352340327079040 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_1_6 : certified 342074093782554 326189552888160 [43, 47] := branch (takeCase row_2_1_1_6_1 (capEnd (by decide)))

private lemma row_2_1_1 : certified 385434 355680 [31, 43, 47] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (capEnd (by decide))))))))

private lemma row_2_1_2_1_1 : certified 11817021006 11539207680 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 798 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 24738 (by decide)⟩) (capEnd (by decide))))))

private lemma row_2_1_2_1_2 : certified 508131903258 496448184960 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))))

private lemma row_2_1_2_1_3 : certified 21849671840094 21347534208000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 798 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_1_2_1_4 : certified 939535889124042 917944233198720 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_2_1 : certified 274814442 262254720 [43, 47] := branch (takeCase row_2_1_2_1_1 (takeCase row_2_1_2_1_2 (takeCase row_2_1_2_1_3 (takeCase row_2_1_2_1_4 (capEnd (by decide))))))

private lemma row_2_1_2_2_1 : certified 366327651186 358076038320 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))))

private lemma row_2_1_2_2_2 : certified 15752089000998 15405407739540 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_1_2_2_3 : certified 677339827042914 662440670892000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_2_2 : certified 8519247702 8138091780 [43, 47] := branch (takeCase row_2_1_2_2_1 (takeCase row_2_1_2_2_2 (takeCase row_2_1_2_2_3 (capEnd (by decide)))))

private lemma row_2_1_2_3_1 : certified 11356157186766 11100717788160 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 798 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_1_2_3_2 : certified 488314759030938 477583153931520 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_2_3 : certified 264096678762 252289040640 [43, 47] := branch (takeCase row_2_1_2_3_1 (takeCase row_2_1_2_3_2 (capEnd (by decide))))

private lemma row_2_1_2_4_1 : certified 352040872789746 344122612033200 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 798 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_1_2_4_2 : certified 15137757529959078 14805093285882900 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_2_4 : certified 8186997041622 7820968455300 [43, 47] := branch (takeCase row_2_1_2_4_1 (takeCase row_2_1_2_4_2 (capEnd (by decide))))

private lemma row_2_1_2_5_1 : certified 10913267056482126 10667801333629440 [47] := branch (takeCase (fun _ => ⟨by decide, huge 16758 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_2_5 : certified 253796908290282 242450030309760 [43, 47] := branch (takeCase row_2_1_2_5_1 (capEnd (by decide)))

private lemma row_2_1_2 : certified 8864982 8195460 [31, 43, 47] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (capEnd (by decide)))))))

private lemma row_2_1_3_1_1 : certified 271791483138 265422643200 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))))

private lemma row_2_1_3_1_2 : certified 11687033774934 11419205990400 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_1_3_1_3 : certified 502542452322162 491031889920000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_3_1 : certified 6320732166 6032332800 [43, 47] := branch (takeCase row_2_1_3_1_1 (takeCase row_2_1_3_1_2 (takeCase row_2_1_3_1_3 (capEnd (by decide)))))

private lemma row_2_1_3_2_1 : certified 8425535977278 8236396396800 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_1_3_2_2 : certified 362298047022954 354352235889600 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_1_3_2_3 : certified 15578816021987022 15237333334080000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_3_2 : certified 195942697146 187190827200 [43, 47] := branch (takeCase row_2_1_3_2_1 (takeCase row_2_1_3_2_2 (takeCase row_2_1_3_2_3 (capEnd (by decide)))))

private lemma row_2_1_3_3_1 : certified 261191615295618 255336582758400 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_1_3_3_2 : certified 11231239457711574 10985276162764800 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_3_3 : certified 6074223611526 5803104153600 [43, 47] := branch (takeCase row_2_1_3_3_1 (takeCase row_2_1_3_3_2 (capEnd (by decide))))

private lemma row_2_1_3_4_1 : certified 8096940074164158 7915442359968000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_3_4 : certified 188300931957306 179896417272000 [43, 47] := branch (takeCase row_2_1_3_4_1 (capEnd (by decide)))

private lemma row_2_1_3 : certified 203894586 188510400 [31, 43, 47] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (capEnd (by decide))))))

private lemma row_2_1_4_1_1 : certified 6251204112174 6104741660160 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 114 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))))

private lemma row_2_1_4_1_2 : certified 268801776823482 262642635515520 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_1_4_1_3 : certified 11558476403409726 11293772071296000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_4_1 : certified 145376839818 138744128640 [43, 47] := branch (takeCase row_2_1_4_1_1 (takeCase row_2_1_4_1_2 (takeCase row_2_1_4_1_3 (capEnd (by decide)))))

private lemma row_2_1_4_2_1 : certified 193787327477394 189437764641840 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_1_4_2_2 : certified 8332855081527942 8150129283340980 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_4_2 : certified 4506682034358 4305403741860 [43, 47] := branch (takeCase row_2_1_4_2_1 (takeCase row_2_1_4_2_2 (capEnd (by decide))))

private lemma row_2_1_4_3_1 : certified 6007407151799214 5872761477073920 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_4_3 : certified 139707143065098 133471851751680 [43, 47] := branch (takeCase row_2_1_4_3_1 (capEnd (by decide)))

private lemma row_2_1_4 : certified 4689575478 4335754020 [31, 43, 47] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (capEnd (by decide)))))

private lemma row_2_1_5_1_1 : certified 143777694580002 140409079050240 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_1_5_1_2 : certified 6182440866940086 6040781514593280 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_5_1 : certified 3343667315814 3191115432960 [43, 47] := branch (takeCase row_2_1_5_1_1 (takeCase row_2_1_5_1_2 (capEnd (by decide))))

private lemma row_2_1_5_2_1 : certified 4457108531980062 4357069234277760 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_5_2 : certified 103653686790234 99024300779040 [43, 47] := branch (takeCase row_2_1_5_2_1 (capEnd (by decide)))

private lemma row_2_1_5 : certified 107860235994 99722357280 [31, 43, 47] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (capEnd (by decide))))

private lemma row_2_1_6_1_1 : certified 3306886975340046 3229408839022080 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_1_6_1 : certified 76904348263722 73395655432320 [43, 47] := branch (takeCase row_2_1_6_1_1 (capEnd (by decide)))

private lemma row_2_1_6 : certified 2480785427862 2293614232260 [31, 43, 47] := branch (takeCase row_2_1_6_1 (capEnd (by decide)))

private lemma row_2_1 : certified 16758 14820 [23, 31, 43, 47] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (capEnd (by decide))))))))

private lemma row_2_2_1_1_1 : certified 9761886918 9540191232 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 10602 (by decide)⟩) (capEnd (by decide))))))

private lemma row_2_2_1_1_2 : certified 419761137474 410445045504 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))))

private lemma row_2_2_1_1_3 : certified 18049728911382 17649353779200 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_2_1_1_4 : certified 776138343189426 758922429328128 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_2_1_1 : certified 227020626 216822528 [43, 47] := branch (takeCase row_2_2_1_1_1 (takeCase row_2_2_1_1_2 (takeCase row_2_2_1_1_3 (takeCase row_2_2_1_1_4 (capEnd (by decide))))))

private lemma row_2_2_1_2_1 : certified 302618494458 296044059168 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))))

private lemma row_2_2_1_2_2 : certified 13012595261694 12736622818296 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_2_1_2_3 : certified 559541596252842 547681509460800 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_2_1_2 : certified 7037639406 6728274072 [43, 47] := branch (takeCase row_2_2_1_2_1 (takeCase row_2_2_1_2_2 (takeCase row_2_2_1_2_3 (capEnd (by decide)))))

private lemma row_2_2_1_3_1 : certified 9381173328198 9177663965184 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_2_1_3_2 : certified 403390453112514 394848133774848 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_2_1_3_3 : certified 17345789483838102 16978678335590400 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_2_1_3 : certified 218166821586 208583271936 [43, 47] := branch (takeCase row_2_2_1_3_1 (takeCase row_2_2_1_3_2 (takeCase row_2_2_1_3_3 (capEnd (by decide)))))

private lemma row_2_2_1_4_1 : certified 290816373174138 284507881051680 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_2_1_4_2 : certified 12505104046487934 12240304973427960 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_2_1_4 : certified 6763171469166 6466088205720 [43, 47] := branch (takeCase row_2_2_1_4_1 (takeCase row_2_2_1_4_2 (capEnd (by decide))))

private lemma row_2_2_1_5_1 : certified 9015307568398278 8819744610733056 [47] := branch (takeCase (fun _ => ⟨by decide, huge 318402 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_2_1_5 : certified 209658315544146 200448741153024 [43, 47] := branch (takeCase row_2_2_1_5_1 (capEnd (by decide)))

private lemma row_2_2_1 : certified 7323246 6775704 [31, 43, 47] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (capEnd (by decide)))))))

private lemma row_2_2_2_1_1 : certified 224523399114 219821906304 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))))

private lemma row_2_2_2_1_2 : certified 9654506161902 9457337923488 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_2_2_1_3 : certified 415143764961786 406670526662400 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_2_2_1 : certified 5221474398 4995952416 [43, 47] := branch (takeCase row_2_2_2_1_1 (takeCase row_2_2_2_1_2 (takeCase row_2_2_2_1_3 (capEnd (by decide)))))

private lemma row_2_2_2_2_1 : certified 6960225372534 6821348529996 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))))

private lemma row_2_2_2_2_2 : certified 299289691018962 293473017438237 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 1197 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_2_2_2_3 : certified 12869456713815366 12619494780492600 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_2_2_2 : certified 161865706338 155030648409 [43, 47] := branch (takeCase row_2_2_2_2_1 (takeCase row_2_2_2_2_2 (takeCase row_2_2_2_2_3 (capEnd (by decide)))))

private lemma row_2_2_2_3_1 : certified 215766986548554 211468673864448 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_2_2_3_2 : certified 9277980421587822 9097959082395456 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_2_2_3 : certified 5017836896478 4806106224192 [43, 47] := branch (takeCase row_2_2_2_3_1 (takeCase row_2_2_2_3_2 (capEnd (by decide))))

private lemma row_2_2_2_4_1 : certified 6688776583005174 6555535759232460 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_2_2_4 : certified 155552943790818 148989449073465 [43, 47] := branch (takeCase row_2_2_2_4_1 (capEnd (by decide)))

private lemma row_2_2_2 : certified 168434658 156123513 [31, 43, 47] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (capEnd (by decide))))))

private lemma row_2_2_3_1_1 : certified 5164038179622 5056301352960 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))))

private lemma row_2_2_3_1_2 : certified 222053641723746 217535874117120 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_2_3_1_3 : certified 9548306594121078 9354157502976000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_2_3_1 : certified 120093911154 114915939840 [43, 47] := branch (takeCase row_2_2_3_1_1 (takeCase row_2_2_3_1_2 (takeCase row_2_2_3_1_3 (capEnd (by decide)))))

private lemma row_2_2_3_2_1 : certified 160085183568282 156903351359040 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_2_3_2_2 : certified 6883662893436126 6750410093696880 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_2_3_2 : certified 3722911245774 3565985258160 [43, 47] := branch (takeCase row_2_2_3_2_1 (takeCase row_2_2_3_2_2 (capEnd (by decide))))

private lemma row_2_2_3_3_1 : certified 4962640690616742 4864161901547520 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_2_3_3 : certified 115410248618994 110549134126080 [43, 47] := branch (takeCase row_2_2_3_3_1 (capEnd (by decide)))

private lemma row_2_2_3 : certified 3873997134 3591123120 [31, 43, 47] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (capEnd (by decide)))))

private lemma row_2_2_4_1_1 : certified 118772878131306 116295328626048 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_2_4_1_2 : certified 5107233759646158 5003342206570656 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_2_4_1 : certified 2762159956542 2643075650592 [43, 47] := branch (takeCase row_2_2_4_1_1 (takeCase row_2_2_4_1_2 (capEnd (by decide))))

private lemma row_2_2_4_2_1 : certified 3681959222070486 3608789416427052 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_2_4_2 : certified 85626958652802 82017941282433 [43, 47] := branch (takeCase row_2_2_4_2_1 (capEnd (by decide)))

private lemma row_2_2_4 : certified 89101934082 82596114081 [31, 43, 47] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (capEnd (by decide))))

private lemma row_2_2_5_1_1 : certified 2731776197020038 2674792955907072 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_2_5_1 : certified 63529679000466 60790748997888 [43, 47] := branch (takeCase row_2_2_5_1_1 (capEnd (by decide)))

private lemma row_2_2_5 : certified 2049344483886 1899710906184 [31, 43, 47] := branch (takeCase row_2_2_5_1 (capEnd (by decide)))

private lemma row_2_2 : certified 318402 282321 [23, 31, 43, 47] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (capEnd (by decide)))))))

private lemma row_2_3_1_1_1 : certified 185475851442 181288673280 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))))

private lemma row_2_3_1_1_2 : certified 7975461612006 7799533148160 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))))

private lemma row_2_3_1_1_3 : certified 342944849316258 335384045568000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_3_1_1_4 : certified 14746628520599094 14421518079621120 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_3_1_1 : certified 4313391894 4120197120 [43, 47] := branch (takeCase row_2_3_1_1_1 (takeCase row_2_3_1_1_2 (takeCase row_2_3_1_1_3 (takeCase row_2_3_1_1_4 (capEnd (by decide))))))

private lemma row_2_3_1_2_1 : certified 5749751394702 5625614142720 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))))

private lemma row_2_3_1_2_2 : certified 247239309972186 242029263003840 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_3_1_2_3 : certified 10631290328803998 10407386164032000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_3_1_2 : certified 133715148714 127854866880 [43, 47] := branch (takeCase row_2_3_1_2_1 (takeCase row_2_3_1_2_2 (takeCase row_2_3_1_2_3 (capEnd (by decide)))))

private lemma row_2_3_1_3_1 : certified 178242293235762 174399703695360 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_3_1_3_2 : certified 7664418609137766 7503150888529920 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_3_1_3 : certified 4145169610134 3963629629440 [43, 47] := branch (takeCase row_2_3_1_3_1 (takeCase row_2_3_1_3_2 (capEnd (by decide))))

private lemma row_2_3_1_4_1 : certified 5525511090308622 5406396479827200 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_3_1_4 : certified 128500257914154 122872647268800 [43, 47] := branch (takeCase row_2_3_1_4_1 (capEnd (by decide)))

private lemma row_2_3_1 : certified 139141674 128756160 [31, 43, 47] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (capEnd (by decide))))))

private lemma row_2_3_2_1_1 : certified 4265944583166 4177193180160 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 798 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))))

private lemma row_2_3_2_1_2 : certified 183435617076138 179714242955520 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_3_2_1_3 : certified 7887731534273934 7727807383296000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_3_2_1 : certified 99208013562 94936208640 [43, 47] := branch (takeCase row_2_3_2_1_1 (takeCase row_2_3_2_1_2 (takeCase row_2_3_2_1_3 (capEnd (by decide)))))

private lemma row_2_3_2_2_1 : certified 132244282078146 129623525871840 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_3_2_2_2 : certified 5686504129360278 5576757601713480 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_3_2_2 : certified 3075448420422 2945989224360 [43, 47] := branch (takeCase row_2_3_2_2_1 (takeCase row_2_3_2_2_2 (capEnd (by decide))))

private lemma row_2_3_2_3_1 : certified 4099572744422526 4018459839313920 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_3_2_3 : certified 95338901033082 91328632711680 [43, 47] := branch (takeCase row_2_3_2_3_1 (capEnd (by decide)))

private lemma row_2_3_2 : certified 3200258502 2966756520 [31, 43, 47] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (capEnd (by decide)))))

private lemma row_2_3_3_1_1 : certified 98116725412818 96082996838400 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_3_3_1_2 : certified 4219019192751174 4133752568524800 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_3_3_1 : certified 2281784311926 2183704473600 [43, 47] := branch (takeCase row_2_3_3_1_1 (takeCase row_2_3_3_1_2 (capEnd (by decide))))

private lemma row_2_3_3_2_1 : certified 3041618487797358 2981575495641600 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_3_3_2 : certified 70735313669706 67763079446400 [43, 47] := branch (takeCase row_2_3_3_2_1 (capEnd (by decide)))

private lemma row_2_3_3 : certified 73605945546 68240764800 [31, 43, 47] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (capEnd (by decide))))

private lemma row_2_3_4_1_1 : certified 2256684684494814 2209916480977920 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_3_4_1 : certified 52481039174298 50225374567680 [43, 47] := branch (takeCase row_2_3_4_1_1 (capEnd (by decide)))

private lemma row_2_3_4 : certified 1692936747558 1569542955240 [31, 43, 47] := branch (takeCase row_2_3_4_1 (capEnd (by decide)))

private lemma row_2_3 : certified 6049638 5364840 [23, 31, 43, 47] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (capEnd (by decide))))))

private lemma row_2_4_1_1_1 : certified 3524041177398 3444509832192 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))))

private lemma row_2_4_1_1_2 : certified 151533770628114 148192207098624 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_4_1_1_3 : certified 6515952137008902 6372343189555200 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_4_1_1 : certified 81954445986 78284314368 [43, 47] := branch (takeCase row_2_4_1_1_1 (takeCase row_2_4_1_1_2 (takeCase row_2_4_1_1_3 (capEnd (by decide)))))

private lemma row_2_4_1_2_1 : certified 109245276499338 106887445730208 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_4_1_2_2 : certified 4697546889471534 4598589426529176 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_4_1_2 : certified 2540587825566 2429260130232 [43, 47] := branch (takeCase row_2_4_1_2_1 (takeCase row_2_4_1_2_2 (capEnd (by decide))))

private lemma row_2_4_1_3_1 : certified 3386603571479478 3313618458568704 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_4_1_3 : certified 78758222592546 75309510422016 [43, 47] := branch (takeCase row_2_4_1_3_1 (capEnd (by decide)))

private lemma row_2_4_1 : certified 2643691806 2446384824 [31, 43, 47] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (capEnd (by decide)))))

private lemma row_2_4_2_1_1 : certified 81052947080154 79367247383424 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 798 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_4_2_1_2 : certified 3485276724446622 3414595438564128 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_4_2_1 : certified 1884952257678 1803801076896 [43, 47] := branch (takeCase row_2_4_2_1_1 (takeCase row_2_4_2_1_2 (capEnd (by decide))))

private lemma row_2_4_2_2_1 : certified 2512641359484774 2462864895366876 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_4_2_2 : certified 58433519988018 55974202167429 [43, 47] := branch (takeCase row_2_4_2_2_1 (capEnd (by decide)))

private lemma row_2_4_2 : certified 60804911538 56368783653 [31, 43, 47] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (capEnd (by decide))))

private lemma row_2_4_3_1_1 : certified 1864217782843542 1825590211061760 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_4_3_1 : certified 43353901926594 41490686615040 [43, 47] := branch (takeCase row_2_4_3_1_1 (capEnd (by decide)))

private lemma row_2_4_3 : certified 1398512965374 1296583956720 [31, 43, 47] := branch (takeCase row_2_4_3_1 (capEnd (by decide)))

private lemma row_2_4 : certified 114943122 101932701 [23, 31, 43, 47] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (capEnd (by decide)))))

private lemma row_2_5_1_1_1 : certified 66956782370562 65445711851520 [47] := branch (takeCase (fun _ => ⟨by decide, huge 16758 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 16758 (by decide)⟩) (capEnd (by decide))))

private lemma row_2_5_1_1_2 : certified 2879141641934166 2815653012157440 [47] := branch (takeCase (fun _ => ⟨by decide, huge 16758 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_5_1_1 : certified 1557134473734 1487402542080 [43, 47] := branch (takeCase row_2_5_1_1_1 (takeCase row_2_5_1_1_2 (capEnd (by decide))))

private lemma row_2_5_1_2_1 : certified 2075660253487422 2030862245892480 [47] := branch (takeCase (fun _ => ⟨by decide, huge 16758 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_5_1_2 : certified 48271168685754 46155960133920 [43, 47] := branch (takeCase row_2_5_1_2_1 (capEnd (by decide)))

private lemma row_2_5_1 : certified 50230144314 46481329440 [31, 43, 47] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (capEnd (by decide))))

private lemma row_2_5_2_1_1 : certified 1540005994522926 1507978277245440 [47] := branch (takeCase (fun _ => ⟨by decide, huge 16758 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_5_2_1 : certified 35814092895882 34272233573760 [43, 47] := branch (takeCase row_2_5_2_1_1 (capEnd (by decide)))

private lemma row_2_5_2 : certified 1155293319222 1071007299180 [31, 43, 47] := branch (takeCase row_2_5_2_1 (capEnd (by decide)))

private lemma row_2_5 : certified 2183919318 1936722060 [23, 31, 43, 47] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (capEnd (by decide))))

private lemma row_2_6_1_1_1 : certified 1272178865040678 1243468550218752 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_2_6_1_1 : certified 29585555000946 28260648868608 [43, 47] := branch (takeCase row_2_6_1_1_1 (capEnd (by decide)))

private lemma row_2_6_1 : certified 954372741966 883145277144 [31, 43, 47] := branch (takeCase row_2_6_1_1 (capEnd (by decide)))

private lemma row_2_6 : certified 41494467042 36797719881 [23, 31, 43, 47] := branch (takeCase row_2_6_1 (capEnd (by decide)))

private lemma row_2 : certified 882 741 [19, 23, 31, 43, 47] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_1_49 : safe 169034778738 168689664000 1 49 48 :=
  scan_sound 169034778738 168689664000 1 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_1_145 : safe 169034778738 168689664000 1 145 48 :=
  scan_sound 169034778738 168689664000 1 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_1_241 : safe 169034778738 168689664000 1 241 48 :=
  scan_sound 169034778738 168689664000 1 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_1_337 : safe 169034778738 168689664000 1 337 48 :=
  scan_sound 169034778738 168689664000 1 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_1_433 : safe 169034778738 168689664000 1 433 48 :=
  scan_sound 169034778738 168689664000 1 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(761820686771,0),(17,0),(3,0),(7,0),(2183037312939,0),(3,0),(126,0),(5,0),(3,0),(1047403360229,0),(7,0),(3,0),(5,0),(11,0),(3,0),(4790249695241,0),(4468239772307,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_1_529 : safe 169034778738 168689664000 1 529 48 :=
  scan_sound 169034778738 168689664000 1 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(2082885313221,0),(3,0),(5,0),(2552058394363,0),(3,0),(19,0),(7,0),(3,0),(558,0),(13,0),(3,0),(846,0),(5,0),(3,0),(342,0),(24707006691,0),(3,0),(5,0),(1135469515793,0),(3,0),(7,0),(11,0),(3,0),(882,0),(19,0),(3,0),(3595889637377,0),(5,0),(3,0),(5426440146839,0),(5418,0),(3,0),(5,0),(342,0),(3,0),(13,0),(2551463420797,0),(3,0),(2193715358633,0),(558,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_1_625 : safe 169034778738 168689664000 1 625 48 :=
  scan_sound 169034778738 168689664000 1 625 [(5,0),(3,0),(17,0),(2687945479031,0),(3,0),(5,0),(7,0),(3,0),(4602010759121,0),(2898,0),(3,0),(5445193423463,0),(11,0),(3,0),(4718938490837,0),(5,0),(3,0),(2451096365579,0),(5925991613901,0),(3,0),(5,0),(23,0),(3,0),(11,0),(1319819905457,0),(3,0),(1731351192893,0),(7,0),(3,0),(342,0),(5,0),(3,0),(13,0),(2540969230571,0),(3,0),(5,0),(17,0),(3,0),(2794266605861,0),(19,0),(3,0),(7,0),(3304495424029,0),(3,0),(23,0),(5,0),(3,0),(3948309969119,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_1_721 : safe 169034778738 168689664000 1 721 48 :=
  scan_sound 169034778738 168689664000 1 721 [(7,0),(3,0),(5,0),(126,0),(3,0),(17,0),(6175588211717,0),(3,0),(11,0),(6384354160699,0),(3,0),(558,0),(5,0),(3,0),(7,0),(846,0),(3,0),(5,0),(4101332260973,0),(3,0),(4227085643801,0),(7,0),(3,0),(13,0),(126,0),(3,0),(774,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(4504123102603,0),(3,0),(7,0),(13,0),(3,0),(2394,0),(17,0),(3,0),(11,0),(5,0),(3,0),(1147619805929,0),(126,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_1_817 : safe 169034778738 168689664000 1 817 48 :=
  scan_sound 169034778738 168689664000 1 817 [(19,0),(3,0),(3708311568941,0),(3959884071607,0),(3,0),(414,0),(2042401567909,0),(3,0),(7,0),(5,0),(3,0),(126,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(126,0),(3,0),(5661649414073,0),(774,0),(3,0),(2515438932047,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(6827532591093,0),(3,0),(882,0),(2565744525867,0),(3,0),(6895307395703,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(4956799567123,0),(3,0),(342,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_1_913 : safe 169034778738 168689664000 1 913 34 :=
  scan_sound 169034778738 168689664000 1 913 [(11,0),(3,0),(7,0),(414,0),(3,0),(13,0),(5,0),(3,0),(558,0),(7,0),(3,0),(5,0),(126,0),(3,0),(7946175120821,0),(23,0),(3,0),(4617989494763,0),(13,0),(3,0),(8421869922137,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(1301111922983,0),(3,0),(2505630830291,0),(7,0),(3,0),(2728227352193,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_2_49 : safe 169034778738 168689664000 2 49 48 :=
  scan_sound 169034778738 168689664000 2 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_2_145 : safe 169034778738 168689664000 2 145 48 :=
  scan_sound 169034778738 168689664000 2 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_2_241 : safe 169034778738 168689664000 2 241 48 :=
  scan_sound 169034778738 168689664000 2 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0),(0,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_2_337 : safe 169034778738 168689664000 2 337 48 :=
  scan_sound 169034778738 168689664000 2 337 [(0,0),(3,0),(11,0),(7,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(19,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(13,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(17,0),(3,0),(5,0),(0,0),(3,0),(0,0),(13,0),(3,0),(11,0),(0,0),(3,0),(7,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(7,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_2_433 : safe 169034778738 168689664000 2 433 48 :=
  scan_sound 169034778738 168689664000 2 433 [(0,0),(3,0),(19,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(7,0),(3,0),(11,0),(5,0),(3,0),(0,0),(13,0),(3,0),(5,0),(0,0),(3,0),(1504910369013081,0),(17,0),(3,0),(7,0),(126,0),(3,0),(22093508361729,0),(5,0),(3,0),(774,0),(7,0),(3,0),(5,0),(11,0),(3,0),(558,0),(770972040173209,0),(3,0),(17,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_2_529 : safe 169034778738 168689664000 2 529 48 :=
  scan_sound 169034778738 168689664000 2 529 [(23,0),(3,0),(13,0),(5,0),(3,0),(7,0),(126,0),(3,0),(5,0),(275504286771529,0),(3,0),(19,0),(7,0),(3,0),(882,0),(13,0),(3,0),(558,0),(5,0),(3,0),(882,0),(126,0),(3,0),(5,0),(342,0),(3,0),(7,0),(11,0),(3,0),(1077592465215769,0),(19,0),(3,0),(800476954394289,0),(5,0),(3,0),(126,0),(2215802018475361,0),(3,0),(5,0),(1451664475465489,0),(3,0),(13,0),(126,0),(3,0),(1271041578301249,0),(342,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_2_625 : safe 169034778738 168689664000 2 625 48 :=
  scan_sound 169034778738 168689664000 2 625 [(5,0),(3,0),(17,0),(3057062883014401,0),(3,0),(5,0),(7,0),(3,0),(126,0),(2779417273588489,0),(3,0),(1375272571044129,0),(11,0),(3,0),(2394,0),(5,0),(3,0),(2212874760211881,0),(2601543501258841,0),(3,0),(5,0),(23,0),(3,0),(11,0),(4224137543105809,0),(3,0),(622905337908409,0),(7,0),(3,0),(126,0),(5,0),(3,0),(13,0),(342,0),(3,0),(5,0),(17,0),(3,0),(922731461569161,0),(19,0),(3,0),(7,0),(126,0),(3,0),(23,0),(5,0),(3,0),(1992165694991601,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_2_721 : safe 169034778738 168689664000 2 721 48 :=
  scan_sound 169034778738 168689664000 2 721 [(7,0),(3,0),(5,0),(1595620940918209,0),(3,0),(17,0),(342,0),(3,0),(11,0),(126,0),(3,0),(826746894801889,0),(5,0),(3,0),(7,0),(126,0),(3,0),(5,0),(2048865781236889,0),(3,0),(4708359193476641,0),(7,0),(3,0),(13,0),(558,0),(3,0),(3311783241897209,0),(5,0),(3,0),(19,0),(11,0),(3,0),(5,0),(698689803532969,0),(3,0),(7,0),(13,0),(3,0),(2156106697443529,0),(17,0),(3,0),(11,0),(5,0),(3,0),(2394,0),(558,0),(3,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_2_817 : safe 169034778738 168689664000 2 817 48 :=
  scan_sound 169034778738 168689664000 2 817 [(19,0),(3,0),(126,0),(5418,0),(3,0),(3550214876754809,0),(1423406018096521,0),(3,0),(7,0),(5,0),(3,0),(3616685626887841,0),(29,0),(3,0),(5,0),(7,0),(3,0),(23,0),(774,0),(3,0),(6855513554459489,0),(3927142740740281,0),(3,0),(882,0),(5,0),(3,0),(11,0),(13,0),(3,0),(5,0),(126,0),(3,0),(342,0),(1584132728326249,0),(3,0),(1140986994829569,0),(7,0),(3,0),(19,0),(5,0),(3,0),(29,0),(17,0),(3,0),(5,0),(126,0),(3,0),(4225237102345841,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_2_913 : safe 169034778738 168689664000 2 913 34 :=
  scan_sound 169034778738 168689664000 2 913 [(11,0),(3,0),(7,0),(2394,0),(3,0),(13,0),(5,0),(3,0),(4274559798696721,0),(7,0),(3,0),(5,0),(2121212690098369,0),(3,0),(2155105059408681,0),(23,0),(3,0),(126,0),(13,0),(3,0),(6140992154554529,0),(5,0),(3,0),(7,0),(31,0),(3,0),(5,0),(6609968724178849,0),(3,0),(718915953872921,0),(7,0),(3,0),(126,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_3_49 : safe 169034778738 168689664000 3 49 48 :=
  scan_sound 169034778738 168689664000 3 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(0,0),(3,0),(0,0),(7,0),(3,0),(0,0),(0,0),(3,0),(11,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_3_145 : safe 169034778738 168689664000 3 145 48 :=
  scan_sound 169034778738 168689664000 3 145 [(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(13,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11,0),(3,0),(0,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(5,0),(3,0),(11,0),(0,0),(3,0),(5,0),(7,0),(3,0),(13,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_3_241 : safe 169034778738 168689664000 3 241 45 :=
  scan_sound 169034778738 168689664000 3 241 [(0,0),(3,0),(5,0),(13,0),(3,0),(0,0),(11,0),(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(17,0),(3,0),(0,0),(5,0),(3,0),(13,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(0,0),(11,0),(3,0),(17,0),(5,0),(3,0),(7,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_4_49 : safe 169034778738 168689664000 4 49 28 :=
  scan_sound 169034778738 168689664000 4 49 [(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(0,0),(0,0)] (by decide)

private lemma row_3_1_1_1_1_1 : certified 169034778738 168689664000 [] := by
  intro _
  refine ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inr ?_)⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=466) (join (join (join z_3_1_1_1_1_1_1_49 z_3_1_1_1_1_1_1_145) (join z_3_1_1_1_1_1_1_241 (join z_3_1_1_1_1_1_1_337 z_3_1_1_1_1_1_1_433))) (join (join z_3_1_1_1_1_1_1_529 z_3_1_1_1_1_1_1_625) (join z_3_1_1_1_1_1_1_721 (join z_3_1_1_1_1_1_1_817 z_3_1_1_1_1_1_1_913)))) (by decide)
  · exact block (n:=466) (join (join (join z_3_1_1_1_1_1_2_49 z_3_1_1_1_1_1_2_145) (join z_3_1_1_1_1_1_2_241 (join z_3_1_1_1_1_1_2_337 z_3_1_1_1_1_1_2_433))) (join (join z_3_1_1_1_1_1_2_529 z_3_1_1_1_1_1_2_625) (join z_3_1_1_1_1_1_2_721 (join z_3_1_1_1_1_1_2_817 z_3_1_1_1_1_1_2_913)))) (by decide)
  · exact block (n:=141) (join z_3_1_1_1_1_1_3_49 (join z_3_1_1_1_1_1_3_145 z_3_1_1_1_1_1_3_241)) (by decide)
  · exact block (n:=28) z_3_1_1_1_1_1_4_49 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1_1_1 : certified 3596484654 3514368000 [47] := branch (takeCase row_3_1_1_1_1_1 (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 1054953265621 (by decide)) (quick 6 (by decide)) (Or.inl (quick 1054953265621 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 10544004932529 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 186 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))))))

private lemma row_3_1_1_1_2 : certified 154648840122 151197696000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 397590803827 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 12536064223741 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 464663120486803 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 558 (by decide)⟩) (capEnd (by decide))))))

private lemma row_3_1_1_1_3 : certified 6649900125246 6501580800000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3554978608089 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 1221884353244029 (by decide)) (quick 6 (by decide)) (Or.inl (quick 1221884353244029 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 30335681059211321 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_3_1_1_1_4 : certified 285945705385578 279568054272000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 24948221875723 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 2632610886125303 (by decide)) (quick 6 (by decide)) (Or.inl (quick 2632610886125303 (by decide)))⟩) (capEnd (by decide))))

private lemma row_3_1_1_1_5 : certified 12295665331579854 12021426413568000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 24902170860089761 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_1_1_1 : certified 83639178 79872000 [43, 47] := branch (takeCase row_3_1_1_1_1 (takeCase row_3_1_1_1_2 (takeCase row_3_1_1_1_3 (takeCase row_3_1_1_1_4 (takeCase row_3_1_1_1_5 (capEnd (by decide)))))))

private lemma row_3_1_1_2_1 : certified 111491024274 109055232000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 269260191631 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3040583936673 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 430998247219759 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 558 (by decide)⟩) (capEnd (by decide))))))

private lemma row_3_1_1_2_2 : certified 4794114043782 4691853504000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 6302568374317 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 174165259085411 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 26152104008294413 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_3_1_1_2_3 : certified 206146903882626 201752179200000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 454735966432519 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 11587293195268777 (by decide)))⟩) (capEnd (by decide))))

private lemma row_3_1_1_2_4 : certified 8864316866952918 8675346184128000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 20508474310851733 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_1_1_2 : certified 2592814518 2478528000 [43, 47] := branch (takeCase row_3_1_1_2_1 (takeCase row_3_1_1_2_2 (takeCase row_3_1_1_2_3 (takeCase row_3_1_1_2_4 (capEnd (by decide))))))

private lemma row_3_1_1_3_1 : certified 3456221752494 3380822016000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4164048083601 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 392576536759061 (by decide)) (quick 6 (by decide)) (Or.inl (quick 392576536759061 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 14912435891887089 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_3_1_1_3_2 : certified 148617535357242 145452183552000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 272301852653107 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 7362820117873981 (by decide)))⟩) (capEnd (by decide))))

private lemma row_3_1_1_3_3 : certified 6390554020361406 6254520729600000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3306496161601049 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_1_1_3 : certified 80377250058 76836864000 [43, 47] := branch (takeCase row_3_1_1_3_1 (takeCase row_3_1_1_3_2 (takeCase row_3_1_1_3_3 (capEnd (by decide)))))

private lemma row_3_1_1_4_1 : certified 107142874327314 104805592320000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 40426165915471 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 5878071737837131 (by decide)) (quick 6 (by decide)) (Or.inl (quick 5878071737837131 (by decide)))⟩) (capEnd (by decide))))

private lemma row_3_1_1_4_2 : certified 4607143596074502 4509022415040000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4432909398329197 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_1_1_4 : certified 2491694751798 2381945280000 [43, 47] := branch (takeCase row_3_1_1_4_1 (takeCase row_3_1_1_4_2 (capEnd (by decide))))

private lemma row_3_1_1_5_1 : certified 3321429104146734 3248973471744000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 16758 (by decide)⟩) (capEnd (by decide)))

private lemma row_3_1_1_5 : certified 77242537305738 73840306176000 [43, 47] := branch (takeCase row_3_1_1_5_1 (capEnd (by decide)))

private lemma row_3_1_1 : certified 2698038 2496000 [31, 43, 47] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (capEnd (by decide)))))))

private lemma row_3_1_2_1_1 : certified 82719147042 80976896000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 2360630763063 (by decide)) (Or.inl (quick 14 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 434 (by decide)⟩) (capEnd (by decide))))))

private lemma row_3_1_2_1_2 : certified 3556923322806 3483846912000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))))

private lemma row_3_1_2_1_3 : certified 152947702880658 149807257600000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 13818869841563887 (by decide)) (Or.inl (quick 14 (by decide)))⟩) (capEnd (by decide))))

private lemma row_3_1_2_1_4 : certified 6576751223868294 6441713917184000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))

private lemma row_3_1_2_1 : certified 1923701094 1840384000 [43, 47] := branch (takeCase row_3_1_2_1_1 (takeCase row_3_1_2_1_2 (takeCase row_3_1_2_1_3 (takeCase row_3_1_2_1_4 (capEnd (by decide))))))

private lemma row_3_1_2_2_1 : certified 2564293558302 2512814304000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))))

private lemma row_3_1_2_2_2 : certified 110264623006986 108108124488000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide))))

private lemma row_3_1_2_2_3 : certified 4741378789300398 4648706462400000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_3_1_2_2 : certified 59634733914 57109416000 [43, 47] := branch (takeCase row_3_1_2_2_1 (takeCase row_3_1_2_2_2 (takeCase row_3_1_2_2_3 (capEnd (by decide)))))

private lemma row_3_1_2_3_1 : certified 79493100307362 77899773952000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 376195938619383 (by decide)) (Or.inl (quick 14 (by decide)))⟩) (capEnd (by decide))))

private lemma row_3_1_2_3_2 : certified 3418203313216566 3351460729344000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_3_1_2_3 : certified 1848676751334 1770449408000 [43, 47] := branch (takeCase row_3_1_2_3_1 (takeCase row_3_1_2_3_2 (capEnd (by decide))))

private lemma row_3_1_2_4_1 : certified 2464286109528222 2414895523040000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))

private lemma row_3_1_2_4 : certified 57308979291354 54883989160000 [43, 47] := branch (takeCase row_3_1_2_4_1 (capEnd (by decide)))

private lemma row_3_1_2 : certified 62054874 57512000 [31, 43, 47] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (capEnd (by decide))))))

private lemma row_3_1_3_1_1 : certified 1902540381966 1862615040000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3219442054209 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 289712311785349 (by decide)) (quick 6 (by decide)) (Or.inl (quick 289712311785349 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 384099829508001 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_3_1_3_1_2 : certified 81809236424538 80134778880000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 154673231690563 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1554836638563629 (by decide)))⟩) (capEnd (by decide))))

private lemma row_3_1_3_1_3 : certified 3517797166255134 3445837824000000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 226115886861641 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_1_3_1 : certified 44245125162 42332160000 [43, 47] := branch (takeCase row_3_1_3_1_1 (takeCase row_3_1_3_1_2 (takeCase row_3_1_3_1_3 (capEnd (by decide)))))

private lemma row_3_1_3_2_1 : certified 58978751840946 57799272960000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 93334745563039 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2415344614017937 (by decide)))⟩) (capEnd (by decide))))

private lemma row_3_1_3_2_2 : certified 2536086329160678 2486682357120000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2965452540129373 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_1_3_2 : certified 1371598880022 1313619840000 [43, 47] := branch (takeCase row_3_1_3_2_1 (takeCase row_3_1_3_2_2 (capEnd (by decide))))

private lemma row_3_1_3_3_1 : certified 1828341307069326 1791835668480000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 376154677923969 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_1_3_3 : certified 42519565280682 40723537920000 [43, 47] := branch (takeCase row_3_1_3_3_1 (capEnd (by decide)))

private lemma row_3_1_3 : certified 1427262102 1322880000 [31, 43, 47] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (capEnd (by decide)))))

private lemma row_3_1_4_1_1 : certified 43758428785218 42840292352000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 280469184666061 (by decide)) (quick 6 (by decide)) (Or.inl (quick 280469184666061 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 45031541967085121 (by decide)) (quick 45031541967085121 (by decide)) (quick 45031541967085121 (by decide)) (Or.inl (quick 45031541967085121 (by decide)))⟩) (capEnd (by decide))))

private lemma row_3_1_4_1_2 : certified 1881612437764374 1843106214144000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2296714827500981 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_1_4_1 : certified 1017637878726 973643008000 [43, 47] := branch (takeCase row_3_1_4_1_1 (takeCase row_3_1_4_1_2 (capEnd (by decide))))

private lemma row_3_1_4_2_1 : certified 1356511292341758 1329387822048000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1186593962494393 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_1_4_2 : certified 31546774240506 30213359592000 [43, 47] := branch (takeCase row_3_1_4_2_1 (capEnd (by decide)))

private lemma row_3_1_4 : certified 32827028346 30426344000 [31, 43, 47] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (capEnd (by decide))))

private lemma row_3_1_5_1_1 : certified 1006443862060014 985326870528000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_3_1_5_1 : certified 23405671210698 22393792512000 [43, 47] := branch (takeCase row_3_1_5_1_1 (capEnd (by decide)))

private lemma row_3_1_5 : certified 755021651958 699806016000 [31, 43, 47] := branch (takeCase row_3_1_5_1 (capEnd (by decide)))

private lemma row_3_1 : certified 117306 104000 [23, 31, 43, 47] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (capEnd (by decide)))))))

private lemma row_3_2_1_1_1 : certified 68333208426 66948710400 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 59564052619 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3043635135077 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 58219684261291 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 558 (by decide)⟩) (capEnd (by decide))))))

private lemma row_3_2_1_1_2 : certified 2938327962318 2880316108800 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 85649056033 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 123341316024239 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 16051783092471937 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_3_2_1_1_3 : certified 126348102379674 123855114240000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 30664689922531 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 10439032635615373 (by decide)))⟩) (capEnd (by decide))))

private lemma row_3_2_1_1_4 : certified 5432968402325982 5325771433881600 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 12408249030738217 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_2_1_1 : certified 1589144382 1521561600 [43, 47] := branch (takeCase row_3_2_1_1_1 (takeCase row_3_2_1_1_2 (takeCase row_3_2_1_1_3 (takeCase row_3_2_1_1_4 (capEnd (by decide))))))

private lemma row_3_2_1_2_1 : certified 2118329461206 2077502169600 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3203941462549 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 188037913142267 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 10447935729545461 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_3_2_1_2_2 : certified 91088166831858 89379809251200 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 14357886705343 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 6019179875888369 (by decide)))⟩) (capEnd (by decide))))

private lemma row_3_2_1_2_3 : certified 3916791173769894 3843379013760000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4085877346477501 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_2_1_2 : certified 49263475842 47215958400 [43, 47] := branch (takeCase row_3_2_1_2_1 (takeCase row_3_2_1_2_2 (takeCase row_3_2_1_2_3 (capEnd (by decide)))))

private lemma row_3_2_1_3_1 : certified 65668213297386 64404659404800 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 119983297525579 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 6547923765557157 (by decide)))⟩) (capEnd (by decide))))

private lemma row_3_2_1_3_2 : certified 2823733171787598 2770864096665600 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4083930664678753 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_2_1_3 : certified 1527167751102 1463742259200 [43, 47] := branch (takeCase row_3_2_1_3_1 (takeCase row_3_2_1_3_2 (capEnd (by decide))))

private lemma row_3_2_1_4_1 : certified 2035714612218966 1996546533696000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2877110572794709 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_2_1_4 : certified 47342200284162 45376057584000 [43, 47] := branch (takeCase row_3_2_1_4_1 (capEnd (by decide)))

private lemma row_3_2_1 : certified 51262722 47548800 [31, 43, 47] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (capEnd (by decide))))))

private lemma row_3_2_2_1_1 : certified 1571663793798 1542609868800 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))))

private lemma row_3_2_2_1_2 : certified 67581543133314 66367283673600 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide))))

private lemma row_3_2_2_1_3 : certified 2906006354732502 2853828257280000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_3_2_2_1 : certified 36550320786 35059315200 [43, 47] := branch (takeCase row_3_2_2_1_1 (takeCase row_3_2_2_1_2 (takeCase row_3_2_2_1_3 (capEnd (by decide)))))

private lemma row_3_2_2_2_1 : certified 48721577607738 47869112491200 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide))))

private lemma row_3_2_2_2_2 : certified 2095027837132734 2059459771496400 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_3_2_2_2 : certified 1133059944366 1087934374800 [43, 47] := branch (takeCase row_3_2_2_2_1 (takeCase row_3_2_2_2_2 (capEnd (by decide))))

private lemma row_3_2_2_3_1 : certified 1510368905839878 1483990693785600 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_3_2_2_3 : certified 35124858275346 33727061222400 [43, 47] := branch (takeCase row_3_2_2_3_1 (capEnd (by decide)))

private lemma row_3_2_2 : certified 1179042606 1095603600 [31, 43, 47] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (capEnd (by decide)))))

private lemma row_3_2_3_1_1 : certified 36148267257354 35482816512000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 84738702626011 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3904870825576213 (by decide)))⟩) (capEnd (by decide))))

private lemma row_3_2_3_1_2 : certified 1554375492066222 1526567537664000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1403329372904977 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_2_3_1 : certified 840657378078 806427648000 [43, 47] := branch (takeCase row_3_2_3_1_1 (takeCase row_3_2_3_1_2 (capEnd (by decide))))

private lemma row_3_2_3_2_1 : certified 1120596284977974 1101076149888000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2925296673008581 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_2_3_2 : certified 26060378720418 25024457952000 [43, 47] := branch (takeCase row_3_2_3_2_1 (capEnd (by decide)))

private lemma row_3_2_3 : certified 27117979938 25200864000 [31, 43, 47] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (capEnd (by decide))))

private lemma row_3_2_4_1_1 : certified 831410146919142 816107569305600 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1269066018926557 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_2_4_1 : certified 19335119695794 18547899302400 [43, 47] := branch (takeCase row_3_2_4_1_1 (capEnd (by decide)))

private lemma row_3_2_4 : certified 623713538574 579621853200 [31, 43, 47] := branch (takeCase row_3_2_4_1 (capEnd (by decide)))

private lemma row_3_2 : certified 2228814 1981200 [23, 31, 43, 47] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (capEnd (by decide))))))

private lemma row_3_3_1_1_1 : certified 1298330960094 1272201216000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2408886316201 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 154177495243661 (by decide)) (quick 6 (by decide)) (Or.inl (quick 154177495243661 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 6446362714996489 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_3_3_1_1_2 : certified 55828231284042 54733565952000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 12568240605307 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 5528357570526581 (by decide)))⟩) (capEnd (by decide))))

private lemma row_3_3_1_1_3 : certified 2400613945213806 2353572249600000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3995090171486449 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_3_1_1 : certified 30193743258 28913664000 [43, 47] := branch (takeCase row_3_3_1_1_1 (takeCase row_3_3_1_1_2 (takeCase row_3_3_1_1_3 (capEnd (by decide)))))

private lemma row_3_3_1_2_1 : certified 40248259762914 39477993984000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4797162134071 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3383170161667193 (by decide)))⟩) (capEnd (by decide))))

private lemma row_3_3_1_2_2 : certified 1730675169805302 1698450968448000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3012958553103397 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_3_1_2 : certified 936006040998 897227136000 [43, 47] := branch (takeCase row_3_3_1_2_1 (takeCase row_3_3_1_2_2 (capEnd (by decide))))

private lemma row_3_3_1_3_1 : certified 1247696052650334 1223857569792000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 715884207620841 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_3_1_3 : certified 29016187270938 27814944768000 [43, 47] := branch (takeCase row_3_3_1_3_1 (capEnd (by decide)))

private lemma row_3_3_1 : certified 973991718 903552000 [31, 43, 47] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (capEnd (by decide)))))

private lemma row_3_3_2_1_1 : certified 29861612082162 29313636352000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 4386833153089183 (by decide)) (Or.inl (quick 14 (by decide)))⟩) (capEnd (by decide))))

private lemma row_3_3_2_1_2 : certified 1284049319532966 1261152582144000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_3_3_2_1 : certified 694456094934 666219008000 [43, 47] := branch (takeCase row_3_3_2_1_1 (takeCase row_3_3_2_1_2 (capEnd (by decide))))

private lemma row_3_3_2_2_1 : certified 925709974547022 909638778048000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_3_3_2_2 : certified 21528138942954 20673608592000 [43, 47] := branch (takeCase row_3_3_2_2_1 (capEnd (by decide)))

private lemma row_3_3_2 : certified 22401809514 20819344000 [31, 43, 47] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (capEnd (by decide))))

private lemma row_3_3_3_1_1 : certified 686817077889726 674266644480000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1319008665561369 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_3_3_1 : certified 15972490183482 15324241920000 [43, 47] := branch (takeCase row_3_3_3_1_1 (capEnd (by decide)))

private lemma row_3_3_3 : certified 515241618822 478882560000 [31, 43, 47] := branch (takeCase row_3_3_3_1 (capEnd (by decide)))

private lemma row_3_3_4_1_1 : certified 15796792791463698 15508185831424000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 36747067355669701 (by decide)) (quick 6 (by decide)) (Or.inl (quick 36747067355669701 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_3_4_1 : certified 367367274220086 352458768896000 [43, 47] := branch (takeCase row_3_3_4_1_1 (capEnd (by decide)))

private lemma row_3_3_4 : certified 11850557232906 11014336528000 [31, 43, 47] := branch (takeCase row_3_3_4_1 (capEnd (by decide)))

private lemma row_3_3 : certified 42347466 37648000 [23, 31, 43, 47] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (capEnd (by decide))))))

private lemma row_3_4_1_1_1 : certified 24668288241786 24171998822400 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 57182979559379 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 1372695070116319 (by decide)) (quick 6 (by decide)) (Or.inl (quick 1372695070116319 (by decide)))⟩) (capEnd (by decide))))

private lemma row_3_4_1_1_2 : certified 1060736394396798 1039945312972800 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 220632382780153 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_4_1_1 : certified 573681121902 549363609600 [43, 47] := branch (takeCase row_3_4_1_1_1 (takeCase row_3_4_1_1_2 (capEnd (by decide))))

private lemma row_3_4_1_2_1 : certified 764716935495366 750087338457600 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 886201880988109 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_4_1_2 : certified 17784114778962 17047439510400 [43, 47] := branch (takeCase row_3_4_1_2_1 (capEnd (by decide)))

private lemma row_3_4_1 : certified 18505842642 17167612800 [31, 43, 47] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (capEnd (by decide))))

private lemma row_3_4_2_1_1 : certified 567370629561078 556963139532800 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))

private lemma row_3_4_2_1 : certified 13194665803746 12658253171200 [43, 47] := branch (takeCase row_3_4_2_1_1 (capEnd (by decide)))

private lemma row_3_4_2_2_1 : certified 17588489516393418 17283262423627200 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_3_4_2_2 : certified 409034639916126 392801418718800 [43, 47] := branch (takeCase row_3_4_2_2_1 (capEnd (by decide)))

private lemma row_3_4_2 : certified 425634380766 395570411600 [31, 43, 47] := branch (takeCase row_3_4_2_1 (takeCase row_3_4_2_2 (capEnd (by decide))))

private lemma row_3_4_3_1_1 : certified 13049524479904794 12811159375872000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 31077347867807651 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_4_3_1 : certified 303477313486158 291162713088000 [43, 47] := branch (takeCase row_3_4_3_1_1 (capEnd (by decide)))

private lemma row_3_4_3 : certified 9789590757618 9098834784000 [31, 43, 47] := branch (takeCase row_3_4_3_1 (capEnd (by decide)))

private lemma row_3_4 : certified 804601854 715317200 [23, 31, 43, 47] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (capEnd (by decide)))))

private lemma row_3_5_1_1_1 : certified 468697476593934 459268153344000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 6174 (by decide)⟩) (capEnd (by decide)))

private lemma row_3_5_1_1 : certified 10899941316138 10437912576000 [43, 47] := branch (takeCase row_3_5_1_1_1 (capEnd (by decide)))

private lemma row_3_5_1_2_1 : certified 14529621774411954 14251664883456000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 6174 (by decide)⟩) (capEnd (by decide)))

private lemma row_3_5_1_2 : certified 337898180800278 323901474624000 [43, 47] := branch (takeCase row_3_5_1_2_1 (capEnd (by decide)))

private lemma row_3_5_1 : certified 351611010198 326184768000 [31, 43, 47] := branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (capEnd (by decide))))

private lemma row_3_5_2_1_1 : certified 10780041961660482 10582303699968000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 6174 (by decide)⟩) (capEnd (by decide)))

private lemma row_3_5_2_1 : certified 250698650271174 240506902272000 [43, 47] := branch (takeCase row_3_5_2_1_1 (capEnd (by decide)))

private lemma row_3_5_2 : certified 8087053234554 7515840696000 [31, 43, 47] := branch (takeCase row_3_5_2_1 (capEnd (by decide)))

private lemma row_3_5 : certified 15287435226 13591032000 [23, 31, 43, 47] := branch (takeCase row_3_5_1 (takeCase row_3_5_2 (capEnd (by decide))))

private lemma row_3_6_1_1_1 : certified 8905252055284746 8726095089254400 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 10693499920229339 (by decide)))⟩) (capEnd (by decide)))

private lemma row_3_6_1_1 : certified 207098885006622 198320342937600 [43, 47] := branch (takeCase row_3_6_1_1_1 (capEnd (by decide)))

private lemma row_3_6_1 : certified 6680609193762 6197510716800 [31, 43, 47] := branch (takeCase row_3_6_1_1 (capEnd (by decide)))

private lemma row_3_6 : certified 290461269294 258229613200 [23, 31, 43, 47] := branch (takeCase row_3_6_1 (capEnd (by decide)))

private lemma row_3 : certified 6174 5200 [19, 23, 31, 43, 47] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (capEnd (by decide))))))))

private lemma row_4_1_1_1_1 : certified 25175392578 24609361920 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 28204854503 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 4082677917763 (by decide)) (quick 6 (by decide)) (Or.inl (quick 4082677917763 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 8747859239047 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 186 (by decide)⟩) (capEnd (by decide))))))

private lemma row_4_1_1_1_2 : certified 1082541880854 1058761866240 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1972977486901 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 125413900509403 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2220514180388629 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_4_1_1_1_3 : certified 46549300876722 45527319552000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 107591985853727 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 5467700816269147 (by decide)) (quick 6 (by decide)) (Or.inl (quick 5467700816269147 (by decide)))⟩) (capEnd (by decide))))

private lemma row_4_1_1_1_4 : certified 2001619937699046 1957675300039680 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4750363337945309 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_1_1_1 : certified 585474246 559303680 [43, 47] := branch (takeCase row_4_1_1_1_1 (takeCase row_4_1_1_1_2 (takeCase row_4_1_1_1_3 (takeCase row_4_1_1_1_4 (capEnd (by decide))))))

private lemma row_4_1_1_2_1 : certified 780437169918 763659262080 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1554541190713 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 49471437194199 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4067880266474137 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_4_1_1_2_2 : certified 33558798306474 32854704161760 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 39297602300971 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1492074635873333 (by decide)))⟩) (capEnd (by decide))))

private lemma row_4_1_1_2_3 : certified 1443028327178382 1412769634848000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2853945977193217 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_1_1_2 : certified 18149701626 17355892320 [43, 47] := branch (takeCase row_4_1_1_2_1 (takeCase row_4_1_1_2_2 (takeCase row_4_1_1_2_3 (capEnd (by decide)))))

private lemma row_4_1_1_3_1 : certified 24193552267458 23674206167040 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 9046919051943 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 938133594144003 (by decide)) (quick 6 (by decide)) (Or.inl (quick 938133594144003 (by decide)))⟩) (capEnd (by decide))))

private lemma row_4_1_1_3_2 : certified 1040322747500694 1018528915322880 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1461838197470581 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_1_1_3 : certified 562640750406 538050140160 [43, 47] := branch (takeCase row_4_1_1_3_1 (takeCase row_4_1_1_3_2 (capEnd (by decide))))

private lemma row_4_1_1_4_1 : certified 750000120291198 733901160220800 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 980467175135353 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_1_1_4 : certified 17441863262586 16679571823200 [43, 47] := branch (takeCase row_4_1_1_4_1 (capEnd (by decide)))

private lemma row_4_1_1 : certified 18886266 17478240 [31, 43, 47] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (capEnd (by decide))))))

private lemma row_4_1_2_1_1 : certified 579034029294 567040714240 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 32931852767569 (by decide)) (Or.inl (quick 14 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))))

private lemma row_4_1_2_1_2 : certified 24898463259642 24395638001280 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide))))

private lemma row_4_1_2_1_3 : certified 1070633920164606 1049025321344000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))

private lemma row_4_1_2_1 : certified 13465907658 12887288960 [43, 47] := branch (takeCase row_4_1_2_1_1 (takeCase row_4_1_2_1_2 (takeCase row_4_1_2_1_3 (capEnd (by decide)))))

private lemma row_4_1_2_2_1 : certified 17950054908114 17595982163760 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide))))

private lemma row_4_1_2_2_2 : certified 771852361048902 757027141727220 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_4_1_2_2 : certified 417443137398 399908685540 [43, 47] := branch (takeCase row_4_1_2_2_1 (takeCase row_4_1_2_2_2 (capEnd (by decide))))

private lemma row_4_1_2_3_1 : certified 556451702151534 545493167098880 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))

private lemma row_4_1_2_3 : certified 12940737259338 12397571979520 [43, 47] := branch (takeCase row_4_1_2_3_1 (capEnd (by decide)))

private lemma row_4_1_2_4_1 : certified 17250002766697554 16910305900087600 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))

private lemma row_4_1_2_4 : certified 401162855039478 384325134092900 [43, 47] := branch (takeCase row_4_1_2_4_1 (capEnd (by decide)))

private lemma row_4_1_2 : certified 434384118 402727780 [31, 43, 47] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase row_4_1_2_4 (capEnd (by decide))))))

private lemma row_4_1_3_1_1 : certified 13317782673762 13042961817600 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 7236291200887 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 1026806842642707 (by decide)) (quick 6 (by decide)) (Or.inl (quick 1026806842642707 (by decide)))⟩) (capEnd (by decide))))

private lemma row_4_1_3_1_2 : certified 572664654971766 561143789107200 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 978142247412709 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_1_3_1 : certified 309715876134 296430950400 [43, 47] := branch (takeCase row_4_1_3_1_1 (takeCase row_4_1_3_1_2 (capEnd (by decide))))

private lemma row_4_1_3_2_1 : certified 412851262886622 404739408902400 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 32104537060777 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_1_3_2 : certified 9601192160154 9198622929600 [43, 47] := branch (takeCase row_4_1_3_2_1 (capEnd (by decide)))

private lemma row_4_1_3_3_1 : certified 12798389149485282 12547329268531200 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 31637826432301367 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_1_3_3 : certified 297636956964774 285166574284800 [43, 47] := branch (takeCase row_4_1_3_3_1 (capEnd (by decide)))

private lemma row_4_1_3 : certified 9990834714 9263467200 [31, 43, 47] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase row_4_1_3_3 (capEnd (by decide)))))

private lemma row_4_1_4_1_1 : certified 306309001496526 299989147194880 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 525631139981963 (by decide)) (quick 6 (by decide)) (Or.inl (quick 525631139981963 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 218547949194499703 (by decide)) (quick 218547949194499703 (by decide)) (quick 218547949194499703 (by decide)) (Or.inl (quick 218547949194499703 (by decide)))⟩) (capEnd (by decide))))

private lemma row_4_1_4_1_2 : certified 13171287064350618 12906351264543360 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 11121683176092003 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_1_4_1 : certified 7123465151082 6817935163520 [43, 47] := branch (takeCase row_4_1_4_1_1 (takeCase row_4_1_4_1_2 (capEnd (by decide))))

private lemma row_4_1_4_2_1 : certified 9495579046392306 9309038223891120 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 9527137606791359 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_1_4_2 : certified 220827419683542 211569050542980 [43, 47] := branch (takeCase row_4_1_4_2_1 (capEnd (by decide)))

private lemma row_4_1_4 : certified 229789198422 213060473860 [31, 43, 47] := branch (takeCase row_4_1_4_1 (takeCase row_4_1_4_2 (capEnd (by decide))))

private lemma row_4_1_5_1_1 : certified 7045107034420098 6899751410872320 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_4_1_5_1 : certified 163839698474886 156812532065280 [43, 47] := branch (takeCase row_4_1_5_1_1 (capEnd (by decide)))

private lemma row_4_1_5 : certified 5285151563706 4900391627040 [31, 43, 47] := branch (takeCase row_4_1_5_1 (capEnd (by decide)))

private lemma row_4_1 : certified 821142 728260 [23, 31, 43, 47] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (capEnd (by decide)))))))

private lemma row_4_2_1_1_1 : certified 478332458982 468808344576 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 878268539485 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 33239797979955 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2022500292867133 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_4_2_1_1_2 : certified 20568295736226 20169413551872 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 33583005617047 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 647327811412505 (by decide)))⟩) (capEnd (by decide))))

private lemma row_4_2_1_1_3 : certified 884436716657718 867295437465600 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 576591297777733 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_2_1_1 : certified 11124010674 10654735104 [43, 47] := branch (takeCase row_4_2_1_1_1 (takeCase row_4_2_1_1_2 (takeCase row_4_2_1_1_3 (capEnd (by decide)))))

private lemma row_4_2_1_2_1 : certified 14828306228442 14547708942624 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3023915746051 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 944272554153629 (by decide)))⟩) (capEnd (by decide))))

private lemma row_4_2_1_2_2 : certified 637617167823006 625882114281528 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 10137871318729 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_2_1_2 : certified 344844330894 330629748696 [43, 47] := branch (takeCase row_4_2_1_2_1 (takeCase row_4_2_1_2_2 (capEnd (by decide))))

private lemma row_4_2_1_3_1 : certified 459677493081702 450993627482112 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1179368553362845 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_2_1_3 : certified 10690174257714 10249855170048 [43, 47] := branch (takeCase row_4_2_1_3_1 (capEnd (by decide)))

private lemma row_4_2_1_4_1 : certified 14250002285532762 13980817102206240 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 7313362384033987 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_2_1_4 : certified 331395401989134 317745843231960 [43, 47] := branch (takeCase row_4_2_1_4_1 (capEnd (by decide)))

private lemma row_4_2_1 : certified 358839054 332960472 [31, 43, 47] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase row_4_2_1_4 (capEnd (by decide))))))

private lemma row_4_2_2_1_1 : certified 11001646556586 10802125606272 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide))))

private lemma row_4_2_2_1_2 : certified 473070801933198 464736903924384 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_4_2_2_1 : certified 255852245502 245502854688 [43, 47] := branch (takeCase row_4_2_2_1_1 (takeCase row_4_2_2_1_2 (capEnd (by decide))))

private lemma row_4_2_2_2_1 : certified 341051043254166 335203460219628 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide))))

private lemma row_4_2_2_2_2 : certified 14665194859929138 14421367049903541 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_4_2_2_2 : certified 7931419610562 7618260459537 [43, 47] := branch (takeCase row_4_2_2_2_1 (takeCase row_4_2_2_2_2 (capEnd (by decide))))

private lemma row_4_2_2_3_1 : certified 10572582340879146 10391644833233664 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_4_2_2_3 : certified 245874007927422 236173746209856 [43, 47] := branch (takeCase row_4_2_2_3_1 (capEnd (by decide)))

private lemma row_4_2_2 : certified 8253298242 7671964209 [31, 43, 47] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase row_4_2_2_3 (capEnd (by decide)))))

private lemma row_4_2_3_1_1 : certified 253037870801478 248468422625280 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 98683601235853 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 29264396128450819 (by decide)))⟩) (capEnd (by decide))))

private lemma row_4_2_3_1_2 : certified 10880628444463554 10689789182492160 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 18661765713517351 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_2_3_1 : certified 5884601646546 5647009605120 [43, 47] := branch (takeCase row_4_2_3_1_1 (takeCase row_4_2_3_1_2 (capEnd (by decide))))

private lemma row_4_2_3_2_1 : certified 7844173994845818 7710285739590720 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 17864188958702803 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_2_3_2 : certified 182422651042926 175233766808880 [43, 47] := branch (takeCase row_4_2_3_2_1 (capEnd (by decide)))

private lemma row_4_2_3 : certified 189825859566 176469050160 [31, 43, 47] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (capEnd (by decide))))

private lemma row_4_2_4_1_1 : certified 5819871028433994 5714793254062464 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 10869972567551995 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_2_4_1 : certified 135345837870558 129881664865056 [43, 47] := branch (takeCase row_4_2_4_1_1 (capEnd (by decide)))

private lemma row_4_2_4 : certified 4365994770018 4058802027033 [31, 43, 47] := branch (takeCase row_4_2_4_1 (capEnd (by decide)))

private lemma row_4_2 : certified 15601698 13873353 [23, 31, 43, 47] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (capEnd (by decide))))))

private lemma row_4_3_1_1_1 : certified 9088316720658 8908589015040 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 6608203080143 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 2282878066916043 (by decide)) (quick 6 (by decide)) (Or.inl (quick 2282878066916043 (by decide)))⟩) (capEnd (by decide))))

private lemma row_4_3_1_1_2 : certified 390797618988294 383271795578880 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 649997265432301 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_3_1_1_3 : certified 16804297616496642 16480889677824000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 32595000243579207 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_3_1_1 : certified 211356202806 202467932160 [43, 47] := branch (takeCase row_4_3_1_1_1 (takeCase row_4_3_1_1_2 (takeCase row_4_3_1_1_3 (capEnd (by decide)))))

private lemma row_4_3_1_2_1 : certified 281737818340398 276444652872960 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 339218506811473 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 15888733985879679 (by decide)))⟩) (capEnd (by decide))))

private lemma row_4_3_1_2_2 : certified 12114726188637114 11893402906557120 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 22096186718436211 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_3_1_2 : certified 6552042286986 6282833019840 [43, 47] := branch (takeCase row_4_3_1_2_1 (takeCase row_4_3_1_2_2 (capEnd (by decide))))

private lemma row_4_3_1_3_1 : certified 8733872368552338 8570062632468480 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 18329587911952783 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_3_1_3 : certified 203113310896566 194774150737920 [43, 47] := branch (takeCase row_4_3_1_3_1 (capEnd (by decide)))

private lemma row_4_3_1 : certified 6817942026 6327122880 [31, 43, 47] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (capEnd (by decide)))))

private lemma row_4_3_2_1_1 : certified 209031284575134 205268738554880 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 49470552015529 (by decide)) (Or.inl (quick 14 (by decide)))⟩) (capEnd (by decide))))

private lemma row_4_3_2_1_2 : certified 8988345236730762 8831220956463360 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_4_3_2_1 : certified 4861192664538 4665198603520 [43, 47] := branch (takeCase row_4_3_2_1_1 (takeCase row_4_3_2_1_2 (capEnd (by decide))))

private lemma row_4_3_2_2_1 : certified 6479969821829154 6369745543281120 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_4_3_2_2 : certified 150696972600678 144766944165480 [43, 47] := branch (takeCase row_4_3_2_2_1 (capEnd (by decide)))

private lemma row_4_3_2 : certified 156812666598 145787456360 [31, 43, 47] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (capEnd (by decide))))

private lemma row_4_3_3_1_1 : certified 4807719545228082 4721552177971200 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 10717264002598367 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_3_3_1 : certified 111807431284374 107308004044800 [43, 47] := branch (takeCase row_4_3_3_1_1 (capEnd (by decide)))

private lemma row_4_3_3 : certified 3606691331754 3353375126400 [31, 43, 47] := branch (takeCase row_4_3_3_1 (capEnd (by decide)))

private lemma row_4_3 : certified 296432262 263630120 [23, 31, 43, 47] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (capEnd (by decide)))))

private lemma row_4_4_1_1_1 : certified 172678017692502 169264421753856 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 404681861572309 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 14228084176651113 (by decide)) (quick 6 (by decide)) (Or.inl (quick 14228084176651113 (by decide)))⟩) (capEnd (by decide))))

private lemma row_4_4_1_1_2 : certified 7425154760777586 7282217054092032 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 14478835369286911 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_4_1_1 : certified 4015767853314 3846918676224 [43, 47] := branch (takeCase row_4_4_1_1_1 (takeCase row_4_4_1_1_2 (capEnd (by decide))))

private lemma row_4_4_1_2_1 : certified 5353018548467562 5252486587549344 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 6902389226112907 (by decide)))⟩) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 124488803452734 119374695171576 [43, 47] := branch (takeCase row_4_4_1_2_1 (capEnd (by decide)))

private lemma row_4_4_1 : certified 129540898494 120216208632 [31, 43, 47] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (capEnd (by decide))))

private lemma row_4_4_2_1_1 : certified 3971594406927546 3900134384578432 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))

private lemma row_4_4_2_1 : certified 92362660626222 88639417831328 [43, 47] := branch (takeCase row_4_4_2_1_1 (capEnd (by decide)))

private lemma row_4_4_2 : certified 2979440665362 2769981807229 [31, 43, 47] := branch (takeCase row_4_4_2_1 (capEnd (by decide)))

private lemma row_4_4 : certified 5632212978 5009008693 [23, 31, 43, 47] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (capEnd (by decide))))

private lemma row_4_5_1_1_1 : certified 3280882336157538 3216025243791360 [47] := branch (takeCase (fun _ => ⟨by decide, huge 6174 (by decide)⟩) (capEnd (by decide)))

private lemma row_4_5_1_1 : certified 76299589212966 73091482813440 [43, 47] := branch (takeCase row_4_5_1_1_1 (capEnd (by decide)))

private lemma row_4_5_1 : certified 2461277071386 2284108837920 [31, 43, 47] := branch (takeCase row_4_5_1_1 (capEnd (by decide)))

private lemma row_4_5 : certified 107012046582 95171201580 [23, 31, 43, 47] := branch (takeCase row_4_5_1 (capEnd (by decide)))

private lemma row_4 : certified 43218 36413 [19, 23, 31, 43, 47] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (capEnd (by decide)))))))

private lemma row_5_1_1_1_1 : certified 176227748046 172274319360 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))))

private lemma row_5_1_1_1_2 : certified 7577793165978 7411711057920 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))))

private lemma row_5_1_1_1_3 : certified 325845106137054 318707490816000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide))))

private lemma row_5_1_1_1_4 : certified 14011339563893322 13704426020413440 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_1_1_1 : certified 4098319722 3915325440 [43, 47] := branch (takeCase row_5_1_1_1_1 (takeCase row_5_1_1_1_2 (takeCase row_5_1_1_1_3 (takeCase row_5_1_1_1_4 (capEnd (by decide))))))

private lemma row_5_1_1_2_1 : certified 5463060189426 5345887472640 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))))

private lemma row_5_1_1_2_2 : certified 234911588145318 229994658766080 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide))))

private lemma row_5_1_1_2_3 : certified 10101198290248674 9889891824384000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_1_1_2 : certified 127047911382 121497442560 [43, 47] := branch (takeCase row_5_1_1_2_1 (takeCase row_5_1_1_2_2 (takeCase row_5_1_1_2_3 (capEnd (by decide)))))

private lemma row_5_1_1_3_1 : certified 169354865872206 165727895224320 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide))))

private lemma row_5_1_1_3_2 : certified 7282259232504858 7130066037719040 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_1_1_3 : certified 3938485252842 3766543073280 [43, 47] := branch (takeCase row_5_1_1_3_1 (takeCase row_5_1_1_3_2 (capEnd (by decide))))

private lemma row_5_1_1_4_1 : certified 5250000842038386 5137570135526400 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_1_1_4 : certified 122093042838102 116762957625600 [43, 47] := branch (takeCase row_5_1_1_4_1 (capEnd (by decide)))

private lemma row_5_1_1 : certified 132203862 122353920 [31, 43, 47] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase row_5_1_1_4 (capEnd (by decide))))))

private lemma row_5_1_2_1_1 : certified 4053238205058 3969487441920 [47] := branch (takeCase (fun _ => ⟨by decide, huge 102942 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 34314 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 102942 (by decide)⟩) (capEnd (by decide)))))

private lemma row_5_1_2_1_2 : certified 174289242817494 170778175626240 [47] := branch (takeCase (fun _ => ⟨by decide, huge 102942 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 102942 (by decide)⟩) (capEnd (by decide))))

private lemma row_5_1_2_1_3 : certified 7494437441152242 7343551767552000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 102942 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_1_2_1 : certified 94261353606 90215623680 [43, 47] := branch (takeCase row_5_1_2_1_1 (takeCase row_5_1_2_1_2 (takeCase row_5_1_2_1_3 (capEnd (by decide)))))

private lemma row_5_1_2_2_1 : certified 125650384356798 123178157182080 [47] := branch (takeCase (fun _ => ⟨by decide, huge 102942 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 102942 (by decide)⟩) (capEnd (by decide))))

private lemma row_5_1_2_2_2 : certified 5402966527342314 5299460262401760 [47] := branch (takeCase (fun _ => ⟨by decide, huge 102942 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_1_2_2 : certified 2922101961786 2799503572320 [43, 47] := branch (takeCase row_5_1_2_2_1 (takeCase row_5_1_2_2_2 (capEnd (by decide))))

private lemma row_5_1_2_3_1 : certified 3895161915060738 3818646919127040 [47] := branch (takeCase (fun _ => ⟨by decide, huge 102942 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_1_2_3 : certified 90585160815366 86787429980160 [43, 47] := branch (takeCase row_5_1_2_3_1 (capEnd (by decide)))

private lemma row_5_1_2 : certified 3040688826 2819238240 [31, 43, 47] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (capEnd (by decide)))))

private lemma row_5_1_3_1_1 : certified 93224478716334 91305389260800 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide))))

private lemma row_5_1_3_1_2 : certified 4008652584802362 3928206860697600 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_1_3_1 : certified 2168011132938 2075122483200 [43, 47] := branch (takeCase row_5_1_3_1_1 (takeCase row_5_1_3_1_2 (capEnd (by decide))))

private lemma row_5_1_3_2_1 : certified 2889958840206354 2833320360499200 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 67208345121078 64393644556800 [43, 47] := branch (takeCase row_5_1_3_2_1 (capEnd (by decide)))

private lemma row_5_1_3 : certified 69935842998 64847577600 [31, 43, 47] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (capEnd (by decide))))

private lemma row_5_1_4_1_1 : certified 2144163010475682 2100031131095040 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_1_4_1 : certified 49864256057574 47727980252160 [43, 47] := branch (takeCase row_5_1_4_1_1 (capEnd (by decide)))

private lemma row_5_1_4 : certified 1608524388954 1491499382880 [31, 43, 47] := branch (takeCase row_5_1_4_1 (capEnd (by decide)))

private lemma row_5_1 : certified 5747994 5098080 [23, 31, 43, 47] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (capEnd (by decide))))))

private lemma row_5_2_1_1_1 : certified 3348327212874 3281825783808 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))))

private lemma row_5_2_1_1_2 : certified 143978070153582 141193095653376 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide))))

private lemma row_5_2_1_1_3 : certified 6191057016604026 6071377700044800 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_2_1_1 : certified 77868074718 74586949632 [43, 47] := branch (takeCase row_5_2_1_1_1 (takeCase row_5_2_1_1_2 (takeCase row_5_2_1_1_3 (capEnd (by decide)))))

private lemma row_5_2_1_2_1 : certified 103798143599094 101839156353792 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide))))

private lemma row_5_2_1_2_2 : certified 4463320174761042 4381398249493824 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_2_1_2 : certified 2413910316258 2314526280768 [43, 47] := branch (takeCase row_5_2_1_2_1 (takeCase row_5_2_1_2_2 (capEnd (by decide))))

private lemma row_5_2_1_3_1 : certified 3217742451571914 3157116404023296 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_2_1_3 : certified 74831219803998 71752645545984 [43, 47] := branch (takeCase row_5_2_1_3_1 (capEnd (by decide)))

private lemma row_5_2_1 : certified 2511873378 2330842176 [31, 43, 47] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (capEnd (by decide)))))

private lemma row_5_2_2_1_1 : certified 77011525896102 75618735768576 [47] := branch (takeCase (fun _ => ⟨by decide, huge 102942 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 102942 (by decide)⟩) (capEnd (by decide))))

private lemma row_5_2_2_1_2 : certified 3311495613532386 3253324245679872 [47] := branch (takeCase (fun _ => ⟨by decide, huge 102942 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_2_2_1 : certified 1790965718514 1718607631104 [43, 47] := branch (takeCase row_5_2_2_1_1 (takeCase row_5_2_2_1_2 (capEnd (by decide))))

private lemma row_5_2_2_2_1 : certified 2387357302779162 2346543894318624 [47] := branch (takeCase (fun _ => ⟨by decide, huge 102942 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_2_2_2 : certified 55519937273934 53330543052696 [43, 47] := branch (takeCase row_5_2_2_2_1 (capEnd (by decide)))

private lemma row_5_2_2 : certified 57773087694 53706488472 [31, 43, 47] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (capEnd (by decide))))

private lemma row_5_2_3_1_1 : certified 1771265095610346 1739367665418240 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_2_3_1 : certified 41192211525822 39531083304960 [43, 47] := branch (takeCase row_5_2_3_1_1 (capEnd (by decide)))

private lemma row_5_2_3 : certified 1328781016962 1235346353280 [31, 43, 47] := branch (takeCase row_5_2_3_1 (capEnd (by decide)))

private lemma row_5_2 : certified 109211886 97118424 [23, 31, 43, 47] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (capEnd (by decide)))))

private lemma row_5_3_1_1_1 : certified 63618217044606 62363303608320 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide))))

private lemma row_5_3_1_1_2 : certified 2735583332918058 2683039402967040 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_3_1_1 : certified 1479493419642 1417347809280 [43, 47] := branch (takeCase row_5_3_1_1_1 (takeCase row_5_3_1_1_2 (capEnd (by decide))))

private lemma row_5_3_1_2_1 : certified 1972164728382786 1935211265095680 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_3_1_2 : certified 45864296008902 43982074206720 [43, 47] := branch (takeCase row_5_3_1_2_1 (capEnd (by decide)))

private lemma row_5_3_1 : certified 47725594182 44292119040 [31, 43, 47] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (capEnd (by decide))))

private lemma row_5_3_2_1_1 : certified 1463218992025938 1436954453975040 [47] := branch (takeCase (fun _ => ⟨by decide, huge 102942 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_3_2_1 : certified 34028348651766 32658055772160 [43, 47] := branch (takeCase row_5_3_2_1_1 (capEnd (by decide)))

private lemma row_5_3_2 : certified 1097688666186 1020564242880 [31, 43, 47] := branch (takeCase row_5_3_2_1 (capEnd (by decide)))

private lemma row_5_3 : certified 2075025834 1845504960 [23, 31, 43, 47] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (capEnd (by decide))))

private lemma row_5_4_1_1_1 : certified 1208746123847514 1184911382274048 [47] := branch (takeCase (fun _ => ⟨by decide, huge 14706 (by decide)⟩) (capEnd (by decide)))

private lemma row_5_4_1_1 : certified 28110374973198 26929804142592 [43, 47] := branch (takeCase row_5_4_1_1_1 (capEnd (by decide)))

private lemma row_5_4_1 : certified 906786289458 841556379456 [31, 43, 47] := branch (takeCase row_5_4_1_1 (capEnd (by decide)))

private lemma row_5_4 : certified 39425490846 35064849144 [23, 31, 43, 47] := branch (takeCase row_5_4_1 (capEnd (by decide)))

private lemma row_5 : certified 302526 254904 [19, 23, 31, 43, 47] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (capEnd (by decide))))))

private lemma row_6_1_1_1_1 : certified 1233594236322 1205929021440 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2610777051287 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 231568291849907 (by decide)) (quick 6 (by decide)) (Or.inl (quick 231568291849907 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 518397440603703 (by decide)))⟩) (capEnd (by decide)))))

private lemma row_6_1_1_1_2 : certified 53044552161846 51882355399680 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 131538423320389 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3752372084056267 (by decide)))⟩) (capEnd (by decide))))

private lemma row_6_1_1_1_3 : certified 2280915742959378 2230968689664000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2714963094521423 (by decide)))⟩) (capEnd (by decide)))

private lemma row_6_1_1_1 : certified 28688238054 27407477760 [43, 47] := branch (takeCase row_6_1_1_1_1 (takeCase row_6_1_1_1_2 (takeCase row_6_1_1_1_3 (capEnd (by decide)))))

private lemma row_6_1_1_2_1 : certified 38241421325982 37421484946560 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 71182162964617 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3841684297936071 (by decide)))⟩) (capEnd (by decide))))

private lemma row_6_1_1_2_2 : certified 1644381117017226 1609974340996320 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2399478582564379 (by decide)))⟩) (capEnd (by decide)))

private lemma row_6_1_1_2 : certified 889335379674 850488294240 [43, 47] := branch (takeCase row_6_1_1_2_1 (takeCase row_6_1_1_2_2 (capEnd (by decide))))

private lemma row_6_1_1_3_1 : certified 1185484061105442 1160103718625280 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2594382278986327 (by decide)))⟩) (capEnd (by decide)))

private lemma row_6_1_1_3 : certified 27569396769894 26365993605120 [43, 47] := branch (takeCase row_6_1_1_3_1 (capEnd (by decide)))

private lemma row_6_1_1 : certified 925427034 856483680 [31, 43, 47] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (capEnd (by decide)))))

private lemma row_6_1_2_1_1 : certified 28372667435406 27786614535680 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 2080442872868641 (by decide)) (Or.inl (quick 14 (by decide)))⟩) (capEnd (by decide))))

private lemma row_6_1_2_1_2 : certified 1220024699722458 1195455939000960 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_6_1_2_1 : certified 659829475242 631513966720 [43, 47] := branch (takeCase row_6_1_2_1_1 (takeCase row_6_1_2_1_2 (capEnd (by decide))))

private lemma row_6_1_2_2_1 : certified 879552690497586 862253382310320 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_6_1_2_2 : certified 20454713732502 19596667779780 [43, 47] := branch (takeCase row_6_1_2_2_1 (capEnd (by decide)))

private lemma row_6_1_2 : certified 21284821782 19734811460 [31, 43, 47] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (capEnd (by decide))))

private lemma row_6_1_3_1_1 : certified 652571351014338 639142381363200 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 418826288103463 (by decide)))⟩) (capEnd (by decide)))

private lemma row_6_1_3_1 : certified 15176077930566 14525963212800 [43, 47] := branch (takeCase row_6_1_3_1_1 (capEnd (by decide)))

private lemma row_6_1_3 : certified 489550900986 453936350400 [31, 43, 47] := branch (takeCase row_6_1_3_1 (capEnd (by decide)))

private lemma row_6_1_4_1_1 : certified 15009141073329774 14700325018396160 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 78928578291102587 (by decide)) (quick 6 (by decide)) (Or.inl (quick 78928578291102587 (by decide)))⟩) (capEnd (by decide)))

private lemma row_6_1_4_1 : certified 349049792403018 334098295872640 [43, 47] := branch (takeCase row_6_1_4_1_1 (capEnd (by decide)))

private lemma row_6_1_4 : certified 11259670722678 10440571746020 [31, 43, 47] := branch (takeCase row_6_1_4_1 (capEnd (by decide)))

private lemma row_6_1 : certified 40235958 35686820 [23, 31, 43, 47] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (capEnd (by decide))))))

private lemma row_6_2_1_1_1 : certified 23438290490118 22972947858432 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 52782720493 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1444011109168803 (by decide)))⟩) (capEnd (by decide))))

private lemma row_6_2_1_1_2 : certified 1007846491075074 988358870363904 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2279552284769863 (by decide)))⟩) (capEnd (by decide)))

private lemma row_6_2_1_1 : certified 545076523026 522112451328 [43, 47] := branch (takeCase row_6_2_1_1_1 (takeCase row_6_2_1_1_2 (capEnd (by decide))))

private lemma row_6_2_1_2_1 : certified 726587005193658 712879288231968 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 622185707167603 (by decide)))⟩) (capEnd (by decide)))

private lemma row_6_2_1_2 : certified 16897372213806 16201802005272 [43, 47] := branch (takeCase row_6_2_1_2_1 (capEnd (by decide)))

private lemma row_6_2_1 : certified 17583113646 16316014104 [31, 43, 47] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (capEnd (by decide))))

private lemma row_6_2_2_1_1 : certified 539080681272714 529335006904704 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_6_2_2_1 : certified 12536760029598 12030341066016 [43, 47] := branch (takeCase row_6_2_2_1_1 (capEnd (by decide)))

private lemma row_6_2_2_2_1 : certified 16711501119454134 16425926933011596 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_6_2_2_2 : certified 388639560917538 373316521204809 [43, 47] := branch (takeCase row_6_2_2_2_1 (capEnd (by decide)))

private lemma row_6_2_2 : certified 404411613858 375948158313 [31, 43, 47] := branch (takeCase row_6_2_2_1 (takeCase row_6_2_2_2 (capEnd (by decide))))

private lemma row_6_2_3_1_1 : certified 12398855669272422 12175662364968960 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 14755957332904477 (by decide)))⟩) (capEnd (by decide)))

private lemma row_6_2_3_1 : certified 288345480680754 276719599203840 [43, 47] := branch (takeCase row_6_2_3_1_1 (capEnd (by decide)))

private lemma row_6_2_3 : certified 9301467118734 8647487475120 [31, 43, 47] := branch (takeCase row_6_2_3_1 (capEnd (by decide)))

private lemma row_6_2 : certified 764483202 679833921 [23, 31, 43, 47] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (capEnd (by decide)))))

private lemma row_6_3_1_1_1 : certified 445327519312242 436546305761280 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 645449840951807 (by decide)))⟩) (capEnd (by decide)))

private lemma row_6_3_1_1 : certified 10356453937494 9921506949120 [43, 47] := branch (takeCase row_6_3_1_1_1 (capEnd (by decide)))

private lemma row_6_3_1_2_1 : certified 13805153098679502 13546577550654720 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 22725922908496417 (by decide)))⟩) (capEnd (by decide)))

private lemma row_6_3_1_2 : certified 321050072062314 307876762514880 [43, 47] := branch (takeCase row_6_3_1_2_1 (capEnd (by decide)))

private lemma row_6_3_1 : certified 334079159274 310047092160 [31, 43, 47] := branch (takeCase row_6_3_1_1 (takeCase row_6_3_1_2 (capEnd (by decide))))

private lemma row_6_3_2_1_1 : certified 10242532944181566 10058754461916160 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))

private lemma row_6_3_2_1 : certified 238198440562362 228608055952640 [43, 47] := branch (takeCase row_6_3_2_1_1 (capEnd (by decide)))

private lemma row_6_3_2 : certified 7683820663302 7144001748520 [31, 43, 47] := branch (takeCase row_6_3_2_1 (capEnd (by decide)))

private lemma row_6_3 : certified 14525180838 12918628840 [23, 31, 43, 47] := branch (takeCase row_6_3_1 (takeCase row_6_3_2 (capEnd (by decide))))

private lemma row_6_4_1_1_1 : certified 8461222866932598 8294440105915392 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 12866029038259173 (by decide)))⟩) (capEnd (by decide)))

private lemma row_6_4_1_1 : certified 196772624812386 188510002407168 [43, 47] := branch (takeCase row_6_4_1_1_1 (capEnd (by decide)))

private lemma row_6_4_1 : certified 6347504026206 5890937575224 [31, 43, 47] := branch (takeCase row_6_4_1_1 (capEnd (by decide)))

private lemma row_6_4 : certified 275978435922 245455732301 [23, 31, 43, 47] := branch (takeCase row_6_4_1 (capEnd (by decide)))

private lemma row_6 : certified 2117682 1784341 [19, 23, 31, 43, 47] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (capEnd (by decide))))))

private lemma row_7_1_1_1_1 : certified 8635159654254 8441511936000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 13106299922161 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 6 (by decide)) (quick 403868628607221 (by decide)) (quick 6 (by decide)) (Or.inl (quick 403868628607221 (by decide)))⟩) (capEnd (by decide))))

private lemma row_7_1_1_1_2 : certified 371311865132922 363176865792000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 733591990963027 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 43121182155725341 (by decide)))⟩) (capEnd (by decide))))

private lemma row_7_1_1_1_3 : certified 15966410200715646 15616797081600000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 13166306454234489 (by decide)))⟩) (capEnd (by decide)))

private lemma row_7_1_1_1 : certified 200817666378 191852544000 [43, 47] := branch (takeCase row_7_1_1_1_1 (takeCase row_7_1_1_1_2 (takeCase row_7_1_1_1_3 (capEnd (by decide)))))

private lemma row_7_1_1_2_1 : certified 267689949281874 261950667264000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 248085851797231 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 29389269406641473 (by decide)))⟩) (capEnd (by decide))))

private lemma row_7_1_1_2_2 : certified 11510667819120582 11269832116608000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 16415437313277517 (by decide)))⟩) (capEnd (by decide)))

private lemma row_7_1_1_2 : certified 6225347657718 5953424256000 [43, 47] := branch (takeCase row_7_1_1_2_1 (takeCase row_7_1_1_2_2 (capEnd (by decide))))

private lemma row_7_1_1_3_1 : certified 8298388427738094 8120734482432000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 8088662762385201 (by decide)))⟩) (capEnd (by decide)))

private lemma row_7_1_1_3 : certified 192985777389258 184562147328000 [43, 47] := branch (takeCase row_7_1_1_3_1 (capEnd (by decide)))

private lemma row_7_1_1 : certified 6477989238 5995392000 [31, 43, 47] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase row_7_1_1_3 (capEnd (by decide)))))

private lemma row_7_1_2_1_1 : certified 198608672047842 194506504192000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 29689687769523863 (by decide)) (Or.inl (quick 14 (by decide)))⟩) (capEnd (by decide))))

private lemma row_7_1_2_1_2 : certified 8540172898057206 8368200282624000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_7_1_2_1 : certified 4618806326694 4420602368000 [43, 47] := branch (takeCase row_7_1_2_1_1 (takeCase row_7_1_2_1_2 (capEnd (by decide))))

private lemma row_7_1_2_2_1 : certified 6156868833483102 6035779958208000 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_7_1_2_2 : certified 143182996127514 137176817232000 [43, 47] := branch (takeCase row_7_1_2_2_1 (capEnd (by decide)))

private lemma row_7_1_2 : certified 148993752474 138143824000 [31, 43, 47] := branch (takeCase row_7_1_2_1 (takeCase row_7_1_2_2 (capEnd (by decide))))

private lemma row_7_1_3_1_1 : certified 4567999457100366 4474001326080000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 51216401872609 (by decide)))⟩) (capEnd (by decide)))

private lemma row_7_1_3_1 : certified 106232545513962 101681848320000 [43, 47] := branch (takeCase row_7_1_3_1_1 (capEnd (by decide)))

private lemma row_7_1_3 : certified 3426856306902 3177557760000 [31, 43, 47] := branch (takeCase row_7_1_3_1 (capEnd (by decide)))

private lemma row_7_1 : certified 281651706 249808000 [23, 31, 43, 47] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (capEnd (by decide)))))

private lemma row_7_2_1_1_1 : certified 164068033430826 160810802380800 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 24503754720619 (by decide)))⟩) (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 439804765823877 (by decide)))⟩) (capEnd (by decide))))

private lemma row_7_2_1_1_2 : certified 7054925437525518 6918519293337600 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 10984888270237633 (by decide)))⟩) (capEnd (by decide)))

private lemma row_7_2_1_1 : certified 3815535661182 3654790963200 [43, 47] := branch (takeCase row_7_2_1_1_1 (takeCase row_7_2_1_1_2 (capEnd (by decide))))

private lemma row_7_2_1_2_1 : certified 5086109036355606 4990160211379200 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 13222723781386549 (by decide)))⟩) (capEnd (by decide)))

private lemma row_7_2_1_2 : certified 118281605496642 113412732076800 [43, 47] := branch (takeCase row_7_2_1_2_1 (capEnd (by decide)))

private lemma row_7_2_1 : certified 123081795522 114212217600 [31, 43, 47] := branch (takeCase row_7_2_1_1 (takeCase row_7_2_1_2 (capEnd (by decide))))

private lemma row_7_2_2_1_1 : certified 3773564768908998 3705348904857600 [47] := branch (takeCase (fun _ => ⟨by decide, huge 126 (by decide)⟩) (capEnd (by decide)))

private lemma row_7_2_2_1 : certified 87757320207186 84212475110400 [43, 47] := branch (takeCase row_7_2_2_1_1 (capEnd (by decide)))

private lemma row_7_2_2 : certified 2830881297006 2631639847200 [31, 43, 47] := branch (takeCase row_7_2_2_1 (capEnd (by decide)))

private lemma row_7_2 : certified 5351382414 4758842400 [23, 31, 43, 47] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (capEnd (by decide))))

private lemma row_7_3_1_1_1 : certified 3117292635185694 3055827320832000 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3090112937033801 (by decide)))⟩) (capEnd (by decide)))

private lemma row_7_3_1_1 : certified 72495177562458 69450620928000 [43, 47] := branch (takeCase row_7_3_1_1_1 (capEnd (by decide)))

private lemma row_7_3_1 : certified 2338554114918 2170331904000 [31, 43, 47] := branch (takeCase row_7_3_1_1 (capEnd (by decide)))

private lemma row_7_3 : certified 101676265866 90430496000 [23, 31, 43, 47] := branch (takeCase row_7_3_1 (capEnd (by decide)))

private lemma row_7 : certified 14823774 12490400 [19, 23, 31, 43, 47] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (capEnd (by decide)))))

private lemma row_8_1_1_1_1 : certified 60446117579778 59090592337920 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide))))

private lemma row_8_1_1_1_2 : certified 2599183055930454 2542238438538240 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_8_1_1_1 : certified 1405723664646 1342968007680 [43, 47] := branch (takeCase row_8_1_1_1_1 (takeCase row_8_1_1_1_2 (capEnd (by decide))))

private lemma row_8_1_1_2_1 : certified 1873829644973118 1833654943486080 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_8_1_1_2 : certified 43577433604026 41673975988320 [43, 47] := branch (takeCase row_8_1_1_2_1 (capEnd (by decide)))

private lemma row_8_1_1 : certified 45345924666 41967750240 [31, 43, 47] := branch (takeCase row_8_1_1_1 (takeCase row_8_1_1_2 (capEnd (by decide))))

private lemma row_8_1_2_1_1 : certified 1390260704334894 1361545731786240 [47] := branch (takeCase (fun _ => ⟨by decide, huge 2394 (by decide)⟩) (capEnd (by decide)))

private lemma row_8_1_2_1 : certified 32331644286858 30944221176960 [43, 47] := branch (takeCase row_8_1_2_1_1 (capEnd (by decide)))

private lemma row_8_1_2 : certified 1042956267318 967006911780 [31, 43, 47] := branch (takeCase row_8_1_2_1 (capEnd (by decide)))

private lemma row_8_1 : certified 1971561942 1748656260 [23, 31, 43, 47] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (capEnd (by decide))))

private lemma row_8_2_1_1_1 : certified 1148476234015782 1125675784037376 [47] := branch (takeCase (fun _ => ⟨by decide, huge 342 (by decide)⟩) (capEnd (by decide)))

private lemma row_8_2_1_1 : certified 26708749628274 25583540546304 [43, 47] := branch (takeCase row_8_2_1_1_1 (capEnd (by decide)))

private lemma row_8_2_1 : certified 861572568654 799485642072 [31, 43, 47] := branch (takeCase row_8_2_1_1 (capEnd (by decide)))

private lemma row_8_2 : certified 37459676898 33311901753 [23, 31, 43, 47] := branch (takeCase row_8_2_1 (capEnd (by decide)))

private lemma row_8 : certified 103766418 87432813 [19, 23, 31, 43, 47] := branch (takeCase row_8_1 (takeCase row_8_2 (capEnd (by decide))))

private lemma row_9_1_1_1_1 : certified 423122823058446 413634155151360 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 574075416306369 (by decide)))⟩) (capEnd (by decide)))

private lemma row_9_1_1_1 : certified 9840065652522 9400776253440 [43, 47] := branch (takeCase row_9_1_1_1_1 (capEnd (by decide)))

private lemma row_9_1_1_2_1 : certified 13116807514811826 12835584877040640 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 27182718589632799 (by decide)))⟩) (capEnd (by decide)))

private lemma row_9_1_1_2 : certified 305042035228182 291717838114560 [43, 47] := branch (takeCase row_9_1_1_2_1 (capEnd (by decide)))

private lemma row_9_1_1 : certified 317421472662 293774257920 [31, 43, 47] := branch (takeCase row_9_1_1_1 (takeCase row_9_1_1_2 (capEnd (by decide))))

private lemma row_9_1_2_1_1 : certified 9731824930344258 9530820324945920 [47] := branch (takeCase (fun _ => ⟨by decide, huge 42 (by decide)⟩) (capEnd (by decide)))

private lemma row_9_1_2_1 : certified 226321510008006 216609552839680 [43, 47] := branch (takeCase row_9_1_2_1_1 (capEnd (by decide)))

private lemma row_9_1_2 : certified 7300693871226 6769048526240 [31, 43, 47] := branch (takeCase row_9_1_2_1 (capEnd (by decide)))

private lemma row_9_1 : certified 13800933594 12240594080 [23, 31, 43, 47] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (capEnd (by decide))))

private lemma row_9_2_1_1_1 : certified 8039333638110474 7879730655633408 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 19974637513454683 (by decide)))⟩) (capEnd (by decide)))

private lemma row_9_2_1_1 : certified 186961247397918 179084787628032 [43, 47] := branch (takeCase row_9_2_1_1_1 (capEnd (by decide)))

private lemma row_9_2_1 : certified 6031007980578 5596399613376 [31, 43, 47] := branch (takeCase row_9_2_1_1 (capEnd (by decide)))

private lemma row_9_2 : certified 262217738286 233183317224 [23, 31, 43, 47] := branch (takeCase row_9_2_1 (capEnd (by decide)))

private lemma row_9 : certified 726364926 612029704 [19, 23, 31, 43, 47] := branch (takeCase row_9_1 (takeCase row_9_2 (capEnd (by decide))))

private lemma row_10_1_1_1_1 : certified 2961859761409122 2895439094845440 [47] := branch (takeCase (fun _ => ⟨by decide, holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 5976397516129527 (by decide)))⟩) (capEnd (by decide)))

private lemma row_10_1_1_1 : certified 68880459567654 65805433973760 [43, 47] := branch (takeCase row_10_1_1_1_1 (capEnd (by decide)))

private lemma row_10_1_1 : certified 2221950308634 2056419811680 [31, 43, 47] := branch (takeCase row_10_1_1_1 (capEnd (by decide)))

private lemma row_10_1 : certified 96606535158 85684158820 [23, 31, 43, 47] := branch (takeCase row_10_1_1 (capEnd (by decide)))

private lemma row_10 : certified 5084554482 4284207941 [19, 23, 31, 43, 47] := branch (takeCase row_10_1 (capEnd (by decide)))

private lemma row : certified 18 13 [7, 19, 23, 31, 43, 47] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (capEnd (by decide))))))))))))
private def start : Finset ℕ := {1,3,7,9,19,21,23}
private lemma initial : band start 19 := by
  intro i lo hi
  change i+19 ≤ 83 at hi
  have u : i ≤ 64 := by omega
  interval_cases i
  · exact ⟨{19},by decide,by decide⟩
  · exact ⟨{1,19},by decide,by decide⟩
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
  · exact ⟨{9,23},by decide,by decide⟩
  · exact ⟨{1,9,23},by decide,by decide⟩
  · exact ⟨{1,3,7,23},by decide,by decide⟩
  · exact ⟨{3,9,23},by decide,by decide⟩
  · exact ⟨{1,3,9,23},by decide,by decide⟩
  · exact ⟨{7,9,21},by decide,by decide⟩
  · exact ⟨{1,7,9,21},by decide,by decide⟩
  · exact ⟨{7,9,23},by decide,by decide⟩
  · exact ⟨{19,21},by decide,by decide⟩
  · exact ⟨{1,19,21},by decide,by decide⟩
  · exact ⟨{19,23},by decide,by decide⟩
  · exact ⟨{1,19,23},by decide,by decide⟩
  · exact ⟨{21,23},by decide,by decide⟩
  · exact ⟨{1,21,23},by decide,by decide⟩
  · exact ⟨{1,3,19,23},by decide,by decide⟩
  · exact ⟨{3,21,23},by decide,by decide⟩
  · exact ⟨{1,3,21,23},by decide,by decide⟩
  · exact ⟨{7,19,23},by decide,by decide⟩
  · exact ⟨{1,7,19,23},by decide,by decide⟩
  · exact ⟨{7,21,23},by decide,by decide⟩
  · exact ⟨{1,7,21,23},by decide,by decide⟩
  · exact ⟨{9,21,23},by decide,by decide⟩
  · exact ⟨{1,9,21,23},by decide,by decide⟩
  · exact ⟨{1,3,7,21,23},by decide,by decide⟩
  · exact ⟨{3,9,21,23},by decide,by decide⟩
  · exact ⟨{1,3,9,21,23},by decide,by decide⟩
  · exact ⟨{7,9,19,23},by decide,by decide⟩
  · exact ⟨{1,7,9,19,23},by decide,by decide⟩
  · exact ⟨{7,9,21,23},by decide,by decide⟩
  · exact ⟨{1,7,9,21,23},by decide,by decide⟩
  · exact ⟨{1,3,7,9,19,23},by decide,by decide⟩
  · exact ⟨{19,21,23},by decide,by decide⟩
  · exact ⟨{1,19,21,23},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 7, 9, 19, 21, 23, 31, 43, 47, 57, 63, 69, 93, 129, 133, 141, 161, 171, 207, 217, 279, 301, 329, 387, 399, 423, 437, 483, 589, 651, 713, 817, 893, 903, 987, 989, 1081, 1197, 1311, 1333, 1449, 1457, 1767, 1953, 2021, 2139, 2451, 2679, 2709, 2961, 2967, 3059, 3243, 3933, 3999, 4123, 4371, 4991, 5301, 5719, 6063, 6251, 6417, 6923, 7353, 7567, 8037, 8901, 9177, 9331, 9729, 10199, 11997, 12369, 13113, 13547, 14147, 14973, 17157, 18189, 18753, 18791, 20539, 20769, 22701, 25327, 27531, 27683, 27993, 30597, 30659, 33511, 37107, 38399, 40641, 42441, 44919, 46483, 51471, 56259, 56373, 61617, 62307, 62651, 68103, 75981, 83049, 83979, 91791, 91977, 94829, 100533, 115197, 121923, 127323, 131537, 139449, 143773, 169119, 177289, 184851, 187953, 193781, 214613, 227943, 234577, 249147, 268793, 275931, 284487, 301599, 325381, 345591, 394611, 418347, 431319, 438557, 531867, 563859, 581343, 582521, 636709, 643839, 703731, 806379, 853461, 883177, 976143, 1183833, 1190369, 1293957, 1315671, 1440973, 1595601, 1744029, 1747563, 1910127, 1931517, 2111193, 2419137, 2649531, 2928429, 3571107, 3947013, 4077647, 4322919, 4456963, 5242689, 5730381, 6182239, 7948593, 8332583, 10086811, 10713321, 12232941, 12968757, 13370889, 18546717, 24997749, 27378487, 30260433, 36698823, 40112667, 55640151, 74993247, 82135461, 90781299, 191649409, 246406383, 574948227]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 1724844681 29 19 1648948599 0 0 coinsK := by decide

set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 49 ≤ p) (hq : p+2 ≤ q)
    (c d e f g h a b : ℕ) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 9*7^c*19^d*23^e*31^f*43^g*47^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 9*7^c*19^d*23^e*31^f*43^g*47^h
  let D := 13*geomSum 7 c*geomSum 19 d*geomSum 23 e*geomSum 31 f*geomSum 43 g*geomSum 47 h
  let m := p^a*q^b
  have em : n = 1*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 1724844681 ≤ 1*N := Nat.mul_le_mul_left 1 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.le_self_pow hc.ne' 7)) (Nat.le_self_pow hd.ne' 19))
      (Nat.le_self_pow he.ne' 23)) (Nat.le_self_pow hf.ne' 31)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 47))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 49^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 49^8 ≤ m := by
      rw [show 49^8=49^7*49 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 1724844681*49^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 49 ≤ x) : (1*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 49) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=1) (by decide) (by decide)).mul_left
      (((((((sm (i:=9) (by decide) (by decide)).mul_left ((sm (i:=7) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=47) (by decide) (by decide)).pow_left _))
  have sv : sig (1*N) = D := by
    have base : sig 9 = 13 := by decide
    rw [show 1*N = 9*7^c*19^d*23^e*31^f*43^g*47^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (9*7^c*19^d*23^e*31^f*43^g) (47^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (9*7^c*19^d*23^e*31^f) (43^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (9*7^c*19^d*23^e) (31^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (9*7^c*19^d) (23^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (9*7^c) (19^d) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (9) (7^c) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 7),
      sigSum (by norm_num : Nat.Prime 19),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 31),
      sigSum (by norm_num : Nat.Prime 43),
      sigSum (by norm_num : Nat.Prime 47)]
  have sys : sig (1*N*m) = D*(geomSum p a*geomSum q b) := by
    have cm : (1*N).Coprime m := ((cop P hp).pow_right _).mul_right ((cop Q (by omega)).pow_right _)
    rw [sig_mul cm,sv]
    unfold m
    rw [sig_mul ((((Nat.coprime_primes P Q).mpr (by omega)).pow_left a).pow_right b),sigSum P,sigSum Q]
  have df : D*geomSum p a < 2*N*p^a := by
    have lo : 1<q^b := by omega
    have ss := sig_def hw.1.pos lo (show 1*N*p^a*q^b ∣ 1*N*m by rw [mul_assoc]) defi
    rw [sig_mul ((cop P hp).pow_right _),sv,sigSum P] at ss
    nlinarith only [ss]
  have cert : certified (2*N) D [] := by
    convert row c hc (by decide) d hd (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide) using 1 <;> unfold N <;> ring
  have top' : 2*N*m < 2*10^21 := by rw [mul_assoc];rw [one_mul] at top;omega
  have lim : 2*N*49^2 < 2*10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top'
  obtain ⟨ctrl,gap⟩ := cert lim
  have ab : 2*N*(p^a*q^b) < D*(geomSum p a*geomSum q b) := by
    have huge : 2*(1*N*m) < sig (1*N*m) := by
      have up : 1*N*m < wt (1*N*m).properDivisors := hw.1
      unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
      unfold wt at up; clear * - up; omega
    rw [sys] at huge
    unfold m at huge
    nlinarith only [huge]
  have le := boundQ ctrl hp ha hb top' ab
  have safe : ∀ E : ℕ, 0 < E → E < 19 → 2*(1*N*m)+E = sig (1*N*m) → hits start E := by
    intro E pos lo eq
    by_cases hole : E=2 ∨ E=5 ∨ E=6 ∨ E=14 ∨ E=15 ∨ E=18
    · rw [sys] at eq
      have val : 2*N*m+E = D*(geomSum p a*geomSum q b) := by nlinarith only [eq]
      obtain ⟨rfl,bar⟩ := gap E m _ pos lo (by unfold m;positivity) top' val hole
      apply False.elim
      unfold m at val top'
      refine bar a ha ah p (q^b) (geomSum q b) hp P pm df ?_ ?_ ?_ (singlePower hb Q.one_lt)
      · intro u lu
        have t := Nat.mul_le_mul (geomRate lu a) (geomRate (show u+1≤q by omega) b)
        convert t using 1 <;> ring
      · convert top' using 1 <;> ring
      · convert val using 1 <;> ring
    rcases show E=1 ∨ E=3 ∨ E=4 ∨ E=7 ∨ E=8 ∨ E=9 ∨ E=10 ∨ E=11 ∨ E=12 ∨ E=13 ∨ E=16 ∨ E=17 by omega with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨{1},by decide,by decide⟩
    · exact ⟨{3},by decide,by decide⟩
    · exact ⟨{1,3},by decide,by decide⟩
    · exact ⟨{7},by decide,by decide⟩
    · exact ⟨{1,7},by decide,by decide⟩
    · exact ⟨{9},by decide,by decide⟩
    · exact ⟨{1,9},by decide,by decide⟩
    · exact ⟨{1,3,7},by decide,by decide⟩
    · exact ⟨{3,9},by decide,by decide⟩
    · exact ⟨{1,3,9},by decide,by decide⟩
    · exact ⟨{7,9},by decide,by decide⟩
    · exact ⟨{1,7,9},by decide,by decide⟩
  let M := 7^(c-1)*19^(d-1)*23^(e-1)*31^(f-1)*43^(g-1)*47^(h-1)*m
  have en : 1*N*m = 1724844681*M := by
    unfold N M
    conv_lhs => rw [← Nat.sub_add_cancel hc,← Nat.sub_add_cancel hd,← Nat.sub_add_cancel he,← Nat.sub_add_cancel hf,← Nat.sub_add_cancel hg,← Nat.sub_add_cancel hh,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ]
    ring
  rw [en] at hw defi top safe
  have small : M < 50000000*50000000 := by clear * - top; omega
  have dm : m ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have pw : p ≤ 50000000 := by
    have lc : p*p ≤ m := Nat.mul_le_mul (Nat.le_self_pow ha.ne' _) pm
    by_contra! high
    exact small.not_ge ((Nat.mul_le_mul high.le high.le).trans (lc.trans dm))
  have bound : bounded (50000000*p) M := bound_prod
    (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num : Nat.Prime 7) (by omega) _) (bound_pwr (by norm_num : Nat.Prime 19) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 23) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 9 < x) : x.Coprime 9 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega)
  have co : (191649409*M).Coprime 9 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 1724844681*M = 191649409*M*9 := by ring
  rw [rel,←mul_assoc] at safe
  refine concludeBand rel co bound small dp P.pos pw (by decide)
    coinsK certK start (by decide) initial (by decide) (by decide) safe hw defi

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
  closes [(3,2,true),(7,1,false),(19,1,false),(23,1,false),(31,1,false),(43,1,false),(47,1,false)] 49 2 (10^21) := by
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
  have eq0 : 2 = e0 := g0 rfl
  subst e0
  intro n top hw hd
  have en : n = 9*7^e1*19^e2*23^e3*31^e4*43^e5*47^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e1 e2 e3 e4 e5 e6 a b he1 he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := caseK
