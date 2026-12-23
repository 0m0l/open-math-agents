import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
    45 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
    (∀ u : ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
    1*(N*p^a)*m < 2*10^21 → N*p^a*m+18 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False

private lemma block {N D a n : ℕ} (s : safe N D a 45 n)
    (cap : 2*10^21 ≤ 1*(N*(45+2*n)^a)*(45+2*n) ∨
      D*(45+2*n)^2 ≤ N*(44+2*n)^2) : barrier N D a := by
  intro p m v hp P pm df rt top eq ad
  have le : p < 45+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 1 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) (h.trans pm)))
    · have b := rt (44+2*n) (by omega)
      rw [show 44+2*n+1 = 45+2*n by omega] at b
      have z := Nat.mul_le_mul_left D b
      have w := Nat.mul_le_mul_right (p^a*m) ratio
      have e := congrArg (fun x => (44+2*n)^2*x) eq
      have pos : 0 < (44+2*n)^2 := by positivity
      nlinarith only [z,w,e,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-22) (by omega)
  rw [show 45+2*(k-22)=p by omega] at bad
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
  2*10^21 ≤ N*45*(50000000*45) ∨ D*45*(50000000*45) ≤ N*44*(50000000*45-1)
private instance (N D : ℕ) : Decidable (ctrl N D) := by unfold ctrl; infer_instance
private lemma boundQ {N D p q a b : ℕ} (ok : ctrl N D) (hp : 45 ≤ p)
    (ha : 0<a) (hb : 0<b) (top : N*(p^a*q^b)<2*10^21)
    (ab : N*(p^a*q^b)<D*(geomSum p a*geomSum q b)) : q ≤ 50000000*p := by
  by_contra! big
  have hq : 50000000*45 ≤ q := by omega
  rcases ok with sz|rat
  · rw [mul_assoc] at sz
    exact top.not_ge (sz.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _))
      (hq.trans (Nat.le_self_pow hb.ne' _)))))
  have lim := Nat.mul_le_mul (geomRate (show 44+1≤p by omega) a) (geomRate (show 50000000*45-1+1≤q by omega) b)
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
  | [] => N*45^2 < 2*10^21 → ctrl N D ∧ ((N=120206028978 ∧ D=116318552064) ∨ guardX N D)
  | x::xs => ∀ e : ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private def above (N D x k : ℕ) (xs : List ℕ) :=
  ∀ e : ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs

private lemma vacant {N D : ℕ} (xs : List ℕ) (size : 2*10^21 ≤ N*xs.prod*45^2) : certified N D xs := by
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

private lemma capEnd {N D x k : ℕ} {xs : List ℕ} (size : 2*10^21 ≤ (N*x^k)*xs.prod*45^2) :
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
private lemma z_1_1_1_1_1_1_1_45 : safe 4145035482 4006379520 1 45 8 :=
  scan_sound 4145035482 4006379520 1 45 [(3,0),(9558738947,1),(7,0),(3,0),(5604119033,1),(5,0),(3,0),(12051031511,1)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_2_45 : safe 4145035482 4006379520 2 45 8 :=
  scan_sound 4145035482 4006379520 2 45 [(3,0),(666,0),(7,0),(3,0),(126,0),(5,0),(3,0),(138047099669,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_3_45 : safe 4145035482 4006379520 3 45 8 :=
  scan_sound 4145035482 4006379520 3 45 [(3,0),(2087074748963,0),(7,0),(3,0),(10321913249537,0),(5,0),(3,0),(30673095202031,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_4_45 : safe 4145035482 4006379520 4 45 8 :=
  scan_sound 4145035482 4006379520 4 45 [(3,0),(558,0),(7,0),(3,0),(782788413830429,0),(5,0),(3,0),(819402338600669,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_5_45 : safe 4145035482 4006379520 5 45 8 :=
  scan_sound 4145035482 4006379520 5 45 [(3,0),(4662,0),(7,0),(3,0),(126,0),(5,0),(3,0),(126,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_1_6_45 : safe 4145035482 4006379520 6 45 1 :=
  scan_sound 4145035482 4006379520 6 45 [(3,0)] (by decide)

private lemma row_1_1_1_1_1_1 : certified 4145035482 4006379520 [] := by
  intro _
  refine ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inr ?_))⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=8) z_1_1_1_1_1_1_1_45 (by decide)
  · exact block (n:=8) z_1_1_1_1_1_1_2_45 (by decide)
  · exact block (n:=8) z_1_1_1_1_1_1_3_45 (by decide)
  · exact block (n:=8) z_1_1_1_1_1_1_4_45 (by decide)
  · exact block (n:=8) z_1_1_1_1_1_1_5_45 (by decide)
  · exact block (n:=1) z_1_1_1_1_1_1_6_45 (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_1_45 : safe 178236525726 172365373440 1 45 8 :=
  scan_sound 178236525726 172365373440 1 45 [(3,0),(231711413129,0),(7,0),(3,0),(295456825451,0),(5,0),(3,0),(102783151877,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_2_45 : safe 178236525726 172365373440 2 45 8 :=
  scan_sound 178236525726 172365373440 2 45 [(3,0),(666,0),(7,0),(3,0),(126,0),(5,0),(3,0),(33335614745023,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_3_45 : safe 178236525726 172365373440 3 45 8 :=
  scan_sound 178236525726 172365373440 3 45 [(3,0),(446884138392041,0),(7,0),(3,0),(61307750185859,0),(5,0),(3,0),(765984288675917,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_4_45 : safe 178236525726 172365373440 4 45 8 :=
  scan_sound 178236525726 172365373440 4 45 [(3,0),(558,0),(7,0),(3,0),(6220799003096023,0),(5,0),(3,0),(80134258557098263,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_1_1_2_5_45 : safe 178236525726 172365373440 5 45 2 :=
  scan_sound 178236525726 172365373440 5 45 [(3,0),(4662,0)] (by decide)

private lemma row_1_1_1_1_1_2 : certified 178236525726 172365373440 [] := by
  intro _
  refine ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inr ?_))⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=8) z_1_1_1_1_1_2_1_45 (by decide)
  · exact block (n:=8) z_1_1_1_1_1_2_2_45 (by decide)
  · exact block (n:=8) z_1_1_1_1_1_2_3_45 (by decide)
  · exact block (n:=8) z_1_1_1_1_1_2_4_45 (by decide)
  · exact block (n:=2) z_1_1_1_1_1_2_5_45 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_1_1 : certified 96396174 91054080 [43] := branch (takeCase row_1_1_1_1_1_1 (takeCase row_1_1_1_1_1_2 (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 8540029294687 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 616159378401949 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))))))

private lemma row_1_1_1_1_2 : certified 3566658438 3371397120 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))))))

private lemma row_1_1_1_1_3 : certified 131966362206 124744089600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 76171035221 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 10972804581247 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 8801480448502903 (by decide))))⟩) (capEnd (by decide))))))

private lemma row_1_1_1_1_4 : certified 4882755401622 4615533711360 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 720746457713 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 128971434036691 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_1_1_1_5 : certified 180661949860014 170774749716480 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 167958 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 167958 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_1_1_1_6 : certified 6684492144820518 6318665741905920 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3529884275765977 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_1_1_1 : certified 2605302 2396160 [37, 43] := branch (takeCase row_1_1_1_1_1 (takeCase row_1_1_1_1_2 (takeCase row_1_1_1_1_3 (takeCase row_1_1_1_1_4 (takeCase row_1_1_1_1_5 (takeCase row_1_1_1_1_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_1_45 : safe 128496099942 124322964480 1 45 9 :=
  scan_sound 128496099942 124322964480 1 45 [(3,0),(78852770717,0),(7,0),(3,0),(342811039463,0),(5,0),(3,0),(82481828681,0),(558,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_2_45 : safe 128496099942 124322964480 2 45 9 :=
  scan_sound 128496099942 124322964480 2 45 [(3,0),(666,0),(7,0),(3,0),(126,0),(5,0),(3,0),(9493959714379,0),(24594223361659,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_3_45 : safe 128496099942 124322964480 3 45 9 :=
  scan_sound 128496099942 124322964480 3 45 [(3,0),(202450124936573,0),(7,0),(3,0),(934627373231327,0),(5,0),(3,0),(500778353258801,0),(558,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_4_45 : safe 128496099942 124322964480 4 45 9 :=
  scan_sound 128496099942 124322964480 4 45 [(3,0),(558,0),(7,0),(3,0),(32382578652248899,0),(5,0),(3,0),(73756363524117379,0),(35579842733403619,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_1_1_1_2_1_1_5_45 : safe 128496099942 124322964480 5 45 3 :=
  scan_sound 128496099942 124322964480 5 45 [(3,0),(4662,0),(7,0)] (by decide)

private lemma row_1_1_1_2_1_1 : certified 128496099942 124322964480 [] := by
  intro _
  refine ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inr ?_))⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=9) z_1_1_1_2_1_1_1_45 (by decide)
  · exact block (n:=9) z_1_1_1_2_1_1_2_45 (by decide)
  · exact block (n:=9) z_1_1_1_2_1_1_3_45 (by decide)
  · exact block (n:=9) z_1_1_1_2_1_1_4_45 (by decide)
  · exact block (n:=3) z_1_1_1_2_1_1_5_45 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_1_1_1_2_1 : certified 2988281394 2825521920 [43] := branch (takeCase row_1_1_1_2_1_1 (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 114881196793 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 380829044014657 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2493518882124739 (by decide))))⟩) (capEnd (by decide)))))))

private lemma row_1_1_1_2_2 : certified 110566411578 104618666880 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))))

private lemma row_1_1_1_2_3 : certified 4090957228386 3870965030400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 9271775732491 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 155744395967137 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_1_1_2_4 : certified 151365417450282 143225780480640 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 114303202853743 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4298876489755021 (by decide))))⟩) (capEnd (by decide))))

private lemma row_1_1_1_2_5 : certified 5600520445660434 5299353952139520 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 167958 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_1_2 : certified 80764362 74355840 [37, 43] := branch (takeCase row_1_1_1_2_1 (takeCase row_1_1_1_2_2 (takeCase row_1_1_1_2_3 (takeCase row_1_1_1_2_4 (takeCase row_1_1_1_2_5 (capEnd (by decide)))))))

private lemma row_1_1_1_3_1 : certified 92636723214 87594024960 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide))))))

private lemma row_1_1_1_3_2 : certified 3427558758918 3243284029440 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 172494 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_1_1_3_3 : certified 126819674079966 120003814195200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_1_1_3_4 : certified 4692327940958742 4440143430328320 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_1_3 : certified 2503695222 2305105920 [37, 43] := branch (takeCase row_1_1_1_3_1 (takeCase row_1_1_1_3_2 (takeCase row_1_1_1_3_3 (takeCase row_1_1_1_3_4 (capEnd (by decide))))))

private lemma row_1_1_1_4_1 : certified 2871738419634 2715417619200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 333807598739 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 141118263586873 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_1_1_4_2 : certified 106254321526458 100541910268800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_1_1_4_3 : certified 3931409896478946 3720122138304000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 5976619657603531 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_1_1_4 : certified 77614551882 71458358400 [37, 43] := branch (takeCase row_1_1_1_4_1 (takeCase row_1_1_1_4_2 (takeCase row_1_1_1_4_3 (capEnd (by decide)))))

private lemma row_1_1_1_5_1 : certified 89023891008654 84177949040640 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_1_1_5_2 : certified 3293883967320198 3116799323688960 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_1_5 : certified 2406051108342 2215209185280 [37, 43] := branch (takeCase row_1_1_1_5_1 (takeCase row_1_1_1_5_2 (capEnd (by decide))))

private lemma row_1_1_1_6_1 : certified 2759740621268274 2609516423105280 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4783534339031379 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_1_1_6 : certified 74587584358602 68671484818560 [37, 43] := branch (takeCase row_1_1_1_6_1 (capEnd (by decide)))

private lemma row_1_1_1 : certified 84042 74880 [31, 37, 43] := branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (capEnd (by decide))))))))

private lemma row_1_1_2_1_1 : certified 2795489046 2643603456 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inl (by decide)⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 154748316691 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 222 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 857413415807801 (by decide)) (quick 6 (by decide)) (Or.inl (quick 857413415807801 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 6224993791093889 (by decide))))⟩) (capEnd (by decide)))))))

private lemma row_1_1_2_1_2 : certified 103433094702 97882896384 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))))

private lemma row_1_1_2_1_3 : certified 3827024503974 3621736734720 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 16609746515763 (by decide)) (quick 6 (by decide)) (Or.inl (quick 16609746515763 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 272241602796363 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 222 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_1_2_1_4 : certified 141599906647038 134004328753152 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 927358016708215 (by decide)) (quick 6 (by decide)) (Or.inl (quick 927358016708215 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 13059483509208751 (by decide))))⟩) (capEnd (by decide))))

private lemma row_1_1_2_1_5 : certified 5239196545940406 4958160233435136 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 167958 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_2_1 : certified 75553758 69568512 [37, 43] := branch (takeCase row_1_1_2_1_1 (takeCase row_1_1_2_1_2 (takeCase row_1_1_2_1_3 (takeCase row_1_1_2_1_4 (takeCase row_1_1_2_1_5 (capEnd (by decide)))))))

private lemma row_1_1_2_2_1 : certified 86660160426 82034319744 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 113934573743 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3520586515853 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 13160502841986549 (by decide))))⟩) (capEnd (by decide))))))

private lemma row_1_1_2_2_2 : certified 3206425935762 3037428628416 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_1_2_2_3 : certified 118637759623194 112387018049280 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 146050920712519 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 9113569529719253 (by decide))))⟩) (capEnd (by decide))))

private lemma row_1_1_2_2_4 : certified 4389597106058178 4158321826621248 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4964602065956219 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_1_2_2 : certified 2342166498 2158797888 [37, 43] := branch (takeCase row_1_1_2_2_1 (takeCase row_1_1_2_2_2 (takeCase row_1_1_2_2_3 (takeCase row_1_1_2_2_4 (capEnd (by decide))))))

private lemma row_1_1_2_3_1 : certified 2686464973206 2543146524672 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 222 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 222 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_1_2_3_2 : certified 99399204008622 94163346321408 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_1_2_3_3 : certified 3677770548319014 3484110738800640 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 222 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_2_3 : certified 72607161438 66924908544 [37, 43] := branch (takeCase row_1_1_2_3_1 (takeCase row_1_1_2_3_2 (takeCase row_1_1_2_3_3 (capEnd (by decide)))))

private lemma row_1_1_2_4_1 : certified 83280414169386 78837624877440 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 577993828785957 (by decide)) (quick 6 (by decide)) (Or.inl (quick 577993828785957 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3022404147663117 (by decide))))⟩) (capEnd (by decide))))

private lemma row_1_1_2_4_2 : certified 3081375324267282 2919066794804160 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_2_4 : certified 2250822004578 2074674338880 [37, 43] := branch (takeCase row_1_1_2_4_1 (takeCase row_1_1_2_4_2 (capEnd (by decide))))

private lemma row_1_1_2_5_1 : certified 2581692839250966 2443966453813248 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_2_5 : certified 69775482141918 64314906679296 [37, 43] := branch (takeCase row_1_1_2_5_1 (capEnd (by decide)))

private lemma row_1_1_2 : certified 2437218 2174016 [31, 37, 43] := branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (capEnd (by decide)))))))

private lemma row_1_1_3_1_1 : certified 81069182334 76667535360 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 90317539109 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1586463751663 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1001166294173287 (by decide))))⟩) (capEnd (by decide))))))

private lemma row_1_1_3_1_2 : certified 2999559746358 2838716375040 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_1_3_1_3 : certified 110983710615246 105034523443200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 154632231172781 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 10600412463557767 (by decide))))⟩) (capEnd (by decide))))

private lemma row_1_1_3_1_4 : certified 4106397292764102 3886279384965120 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1205072864830953 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_1_3_1 : certified 2191058982 2017566720 [37, 43] := branch (takeCase row_1_1_3_1_1 (takeCase row_1_1_3_1_2 (takeCase row_1_1_3_1_3 (takeCase row_1_1_3_1_4 (capEnd (by decide))))))

private lemma row_1_1_3_2_1 : certified 2513144652354 2379089456640 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3081946265659 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 198322980370993 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_1_3_2_2 : certified 92986352137098 88088917512960 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_1_3_2_3 : certified 3440495029072626 3259352555596800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3293575771696051 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_1_3_2 : certified 67922828442 62607617280 [37, 43] := branch (takeCase row_1_1_3_2_1 (takeCase row_1_1_3_2_2 (takeCase row_1_1_3_2_3 (capEnd (by decide)))))

private lemma row_1_1_3_3_1 : certified 77907484222974 73754169016320 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_1_3_3_2 : certified 2882576916250038 2730845152788480 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_3_3 : certified 2105607681702 1940899184640 [37, 43] := branch (takeCase row_1_1_3_3_1 (takeCase row_1_1_3_3_2 (capEnd (by decide))))

private lemma row_1_1_3_4_1 : certified 2415132010912194 2286381635366400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2138464419952379 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_1_3_4 : certified 65273838132762 60167937772800 [37, 43] := branch (takeCase row_1_1_3_4_1 (capEnd (by decide)))

private lemma row_1_1_3 : certified 70679322 63048960 [31, 37, 43] := branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (capEnd (by decide))))))

private lemma row_1_1_4_1_1 : certified 2351006287686 2223361560576 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 2808686130915 (by decide)) (quick 6 (by decide)) (Or.inl (quick 2808686130915 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 150324566268027 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 222 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_1_4_1_2 : certified 86987232644382 82322887256064 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_1_4_1_3 : certified 3218527607842134 3046005337989120 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 13976065814031003 (by decide)) (quick 6 (by decide)) (Or.inl (quick 13976065814031003 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_1_4_1 : certified 63540710478 58509514752 [37, 43] := branch (takeCase row_1_1_4_1_1 (takeCase row_1_1_4_1_2 (takeCase row_1_1_4_1_3 (capEnd (by decide)))))

private lemma row_1_1_4_2_1 : certified 72881194918266 68993688426624 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 52012778845751 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 6651612845561189 (by decide))))⟩) (capEnd (by decide))))

private lemma row_1_1_4_2_2 : certified 2696604211975842 2554582095164736 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_4_2 : certified 1969762024818 1815623379648 [37, 43] := branch (takeCase row_1_1_4_2_1 (takeCase row_1_1_4_2_2 (capEnd (by decide))))

private lemma row_1_1_4_3_1 : certified 2259317042466246 2138873821274112 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 222 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_4_3 : certified 61062622769358 56286153191424 [37, 43] := branch (takeCase row_1_1_4_3_1 (capEnd (by decide)))

private lemma row_1_1_4 : certified 2049700338 1828422336 [31, 37, 43] := branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (capEnd (by decide)))))

private lemma row_1_1_5_1_1 : certified 68179182342894 64477488291840 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 34652349106429 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 635500937441143 (by decide))))⟩) (capEnd (by decide))))

private lemma row_1_1_5_1_2 : certified 2522629746687078 2387363842805760 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_5_1 : certified 1842680603862 1696776007680 [37, 43] := branch (takeCase row_1_1_5_1_1 (takeCase row_1_1_5_1_2 (capEnd (by decide))))

private lemma row_1_1_5_2_1 : certified 2113554652629714 2000817058556160 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1399444457278819 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_1_5_2 : certified 57123098719722 52653080488320 [37, 43] := branch (takeCase row_1_1_5_2_1 (capEnd (by decide)))

private lemma row_1_1_5 : certified 59441309802 53024250240 [31, 37, 43] := branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (capEnd (by decide))))

private lemma row_1_1_6_1_1 : certified 1977196287943926 1869847163498496 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_1_6_1 : certified 53437737511998 49206504302592 [37, 43] := branch (takeCase row_1_1_6_1_1 (capEnd (by decide)))

private lemma row_1_1_6 : certified 1723797984258 1537703259456 [31, 37, 43] := branch (takeCase row_1_1_6_1 (capEnd (by decide)))

private lemma row_1_1 : certified 2898 2496 [29, 31, 37, 43] := branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (capEnd (by decide))))))))

private lemma row_1_2_1_1_1 : certified 2217112002 2098037760 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 1554 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))))))

private lemma row_1_2_1_1_2 : certified 82033144074 77682608640 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))))

private lemma row_1_2_1_1_3 : certified 3035226330738 2874311731200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 1554 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_2_1_1_4 : certified 112303374237306 106349589265920 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_2_1_1_5 : certified 4155224846780322 3934934858050560 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 167958 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_1_1 : certified 59921946 55211520 [37, 43] := branch (takeCase row_1_2_1_1_1 (takeCase row_1_2_1_1_2 (takeCase row_1_2_1_1_3 (takeCase row_1_2_1_1_4 (takeCase row_1_2_1_1_5 (capEnd (by decide)))))))

private lemma row_1_2_1_2_1 : certified 68730472062 65104734240 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))))

private lemma row_1_2_1_2_2 : certified 2543027466294 2410588449360 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_2_1_2_3 : certified 94092016252878 89193485908800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_2_1_2_4 : certified 3481404601356486 3300160691908080 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_1_2 : certified 1857580326 1713282480 [37, 43] := branch (takeCase row_1_2_1_2_1 (takeCase row_1_2_1_2_2 (takeCase row_1_2_1_2_3 (takeCase row_1_2_1_2_4 (capEnd (by decide))))))

private lemma row_1_2_1_3_1 : certified 2130644633922 2018312325120 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 1554 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 1554 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_2_1_3_2 : certified 78833851455114 74730669511680 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_2_1_3_3 : certified 2916852503839218 2765087885414400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 1554 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_1_3 : certified 57584990106 53113482240 [37, 43] := branch (takeCase row_1_2_1_3_1 (takeCase row_1_2_1_3_2 (takeCase row_1_2_1_3_3 (capEnd (by decide)))))

private lemma row_1_2_1_4_1 : certified 66049983651582 62567747642400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_2_1_4_2 : certified 2443849395108534 2316653182443600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_1_4 : certified 1785134693286 1646519674800 [37, 43] := branch (takeCase row_1_2_1_4_1 (takeCase row_1_2_1_4_2 (capEnd (by decide))))

private lemma row_1_2_1_5_1 : certified 2047549493199042 1939600242478080 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_1_5 : certified 55339175491866 51042111644160 [37, 43] := branch (takeCase row_1_2_1_5_1 (capEnd (by decide)))

private lemma row_1_2_1 : certified 1932966 1725360 [31, 37, 43] := branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (capEnd (by decide)))))))

private lemma row_1_2_2_1_1 : certified 64296248058 60913029632 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 50889617401 (by decide)) (Or.inl (quick 14 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 518 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 14969681799728579 (by decide)) (Or.inl (quick 14 (by decide))))⟩) (capEnd (by decide))))))

private lemma row_1_2_2_1_2 : certified 2378961178146 2255385070848 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 1554 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_2_2_1_3 : certified 88021563591402 83450850595840 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 11500478188449 (by decide)) (Or.inl (quick 14 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_2_2_1_4 : certified 3256797852881874 3087683075020544 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 6050798789241549 (by decide)) (Or.inl (quick 14 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_2_2_1 : certified 1737736434 1602974464 [37, 43] := branch (takeCase row_1_2_2_1_1 (takeCase row_1_2_2_1_2 (takeCase row_1_2_2_1_3 (takeCase row_1_2_2_1_4 (capEnd (by decide))))))

private lemma row_1_2_2_2_1 : certified 1993183689798 1890207450768 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 1554 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_2_2_2_2 : certified 73747796522526 69987417979752 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_2_2_2_3 : certified 2728668471333462 2589584207552160 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_2_2 : certified 53869829454 49742301336 [37, 43] := branch (takeCase row_1_2_2_2_1 (takeCase row_1_2_2_2_2 (takeCase row_1_2_2_2_3 (capEnd (by decide)))))

private lemma row_1_2_2_3_1 : certified 61788694383738 58598334505984 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 518 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 1554 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_2_2_3_2 : certified 2286181692198306 2169680438155776 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 1554 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_2_3 : certified 1669964713074 1542061434368 [37, 43] := branch (takeCase row_1_2_2_3_1 (takeCase row_1_2_2_3_2 (capEnd (by decide))))

private lemma row_1_2_2_4_1 : certified 1915449525895878 1816550273217680 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 281724682011911 (by decide)) (Or.inl (quick 14 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_2_2_4 : certified 51768906105294 47803954558360 [37, 43] := branch (takeCase row_1_2_2_4_1 (capEnd (by decide)))

private lemma row_1_2_2 : certified 56056014 50092952 [31, 37, 43] := branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (capEnd (by decide))))))

private lemma row_1_2_3_1_1 : certified 1864591193682 1766547793920 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 1554 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_2_3_1_2 : certified 68989874166234 65408756474880 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_2_3_1_3 : certified 2552625344150658 2420170477670400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_3_1 : certified 50394356586 46488099840 [37, 43] := branch (takeCase row_1_2_3_1_1 (takeCase row_1_2_3_1_2 (takeCase row_1_2_3_1_3 (capEnd (by decide)))))

private lemma row_1_2_3_2_1 : certified 57802327004142 54818186230080 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_2_3_2_2 : certified 2138686099153254 2029715474361120 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_3_2 : certified 1562225054166 1442583848160 [37, 43] := branch (takeCase row_1_2_3_2_1 (takeCase row_1_2_3_2_2 (capEnd (by decide))))

private lemma row_1_2_3_3_1 : certified 1791872137128402 1699418977751040 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 1554 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_3_3 : certified 48428976679146 44721552046080 [37, 43] := branch (takeCase row_1_2_3_3_1 (capEnd (by decide)))

private lemma row_1_2_3 : certified 1625624406 1452753120 [31, 37, 43] := branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (capEnd (by decide)))))

private lemma row_1_2_4_1_1 : certified 54073144616778 51229955958272 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 92530276963121 (by decide)) (Or.inl (quick 14 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_2_4_1_2 : certified 2000706350820786 1896856527191808 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_4_1 : certified 1461436340994 1348156735744 [37, 43] := branch (takeCase row_1_2_4_1_1 (takeCase row_1_2_4_1_2 (capEnd (by decide))))

private lemma row_1_2_4_2_1 : certified 1676267483120118 1589729570830128 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_4_2 : certified 45304526570814 41834988706056 [37, 43] := branch (takeCase row_1_2_4_2_1 (capEnd (by decide)))

private lemma row_1_2_4 : certified 47143107774 42129897992 [31, 37, 43] := branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (capEnd (by decide))))

private lemma row_1_2_5_1_1 : certified 1568121193886562 1485668792724480 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_2_5_1 : certified 42381653888826 39096547176960 [37, 43] := branch (takeCase row_1_2_5_1_1 (capEnd (by decide)))

private lemma row_1_2_5 : certified 1367150125446 1221767099280 [31, 37, 43] := branch (takeCase row_1_2_5_1 (capEnd (by decide)))

private lemma row_1_2 : certified 66654 57512 [29, 31, 37, 43] := branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (capEnd (by decide)))))))

private lemma row_1_3_1_1_1 : certified 50993576046 48258662400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 85144801981 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1688414608567 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 6221775886537583 (by decide))))⟩) (capEnd (by decide))))))

private lemma row_1_3_1_1_2 : certified 1886762313702 1786840473600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_3_1_1_3 : certified 69810205606974 66114367488000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 89692795090949 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 6502392405401743 (by decide))))⟩) (capEnd (by decide))))

private lemma row_1_3_1_1_4 : certified 2582977607458038 2446232867020800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2600907443642977 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_3_1_1 : certified 1378204758 1269964800 [37, 43] := branch (takeCase row_1_3_1_1_1 (takeCase row_1_3_1_1_2 (takeCase row_1_3_1_1_3 (takeCase row_1_3_1_1_4 (capEnd (by decide))))))

private lemma row_1_3_1_2_1 : certified 1580800857426 1497526617600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2125771001251 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 87279394615657 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_3_1_2_2 : certified 58489631724762 55447893446400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_3_1_2_3 : certified 2164116373816194 2051611466112000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 185848240159579 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_3_1_2 : certified 42724347498 39408595200 [37, 43] := branch (takeCase row_1_3_1_2_1 (takeCase row_1_3_1_2_2 (takeCase row_1_3_1_2_3 (capEnd (by decide)))))

private lemma row_1_3_1_3_1 : certified 49004826580206 46424833228800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_3_1_3_2 : certified 1813178583467622 1718940535603200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_3_1_3 : certified 1324454772438 1221706137600 [37, 43] := branch (takeCase row_1_3_1_3_1 (takeCase row_1_3_1_3_2 (capEnd (by decide))))

private lemma row_1_3_1_4_1 : certified 1519149623986386 1439171338176000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 517802995144291 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_3_1_4 : certified 41058097945578 37872929952000 [37, 43] := branch (takeCase row_1_3_1_4_1 (capEnd (by decide)))

private lemma row_1_3_1 : certified 44458218 39686400 [31, 37, 43] := branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (capEnd (by decide))))))

private lemma row_1_3_2_1_1 : certified 1478813705334 1401109831680 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 64164858123 (by decide)) (quick 6 (by decide)) (Or.inl (quick 64164858123 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 112033525911523 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 222 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_3_2_1_2 : certified 54716107097358 51877935083520 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_3_2_1_3 : certified 2024495962602246 1919520469401600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 3186105381921027 (by decide)) (quick 6 (by decide)) (Or.inl (quick 3186105381921027 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_3_2_1 : certified 39967937982 36871311360 [37, 43] := branch (takeCase row_1_3_2_1_1 (takeCase row_1_3_2_1_2 (takeCase row_1_3_2_1_3 (capEnd (by decide)))))

private lemma row_1_3_2_2_1 : certified 45843224865354 43478189464320 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 58765253068479 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4047422229058493 (by decide))))⟩) (capEnd (by decide))))

private lemma row_1_3_2_2_2 : certified 1696199320018098 1609837173060480 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_3_2_2 : certified 1239006077442 1144162880640 [37, 43] := branch (takeCase row_1_3_2_2_1 (takeCase row_1_3_2_2_2 (capEnd (by decide))))

private lemma row_1_3_2_3_1 : certified 1421139970825974 1347867658076160 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 222 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_3_2_3 : certified 38409188400702 35470201528320 [37, 43] := branch (takeCase row_1_3_2_3_1 (capEnd (by decide)))

private lemma row_1_3_2 : certified 1289288322 1152228480 [31, 37, 43] := branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (capEnd (by decide)))))

private lemma row_1_3_3_1_1 : certified 42885597454686 40633793740800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 5610411433941 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3865013241356287 (by decide))))⟩) (capEnd (by decide))))

private lemma row_1_3_3_1_2 : certified 1586767105823382 1504519678771200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_3_3_1 : certified 1159070201478 1069310361600 [37, 43] := branch (takeCase row_1_3_3_1_1 (takeCase row_1_3_3_1_2 (capEnd (by decide))))

private lemma row_1_3_3_2_1 : certified 1329453521095266 1260917412019200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1609539546147211 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_3_3_2 : certified 35931176245818 33182037158400 [37, 43] := branch (takeCase row_1_3_3_2_1 (capEnd (by decide)))

private lemma row_1_3_3 : certified 37389361338 33415948800 [31, 37, 43] := branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (capEnd (by decide))))

private lemma row_1_3_4_1_1 : certified 1243682326185894 1178381627105280 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 8013726083438003 (by decide)) (quick 6 (by decide)) (Or.inl (quick 8013726083438003 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_3_4_1 : certified 33613035842862 31010042818560 [37, 43] := branch (takeCase row_1_3_4_1_1 (capEnd (by decide)))

private lemma row_1_3_4 : certified 1084291478802 969063838080 [31, 37, 43] := branch (takeCase row_1_3_4_1 (capEnd (by decide)))

private lemma row_1_3 : certified 1533042 1322880 [29, 31, 37, 43] := branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (capEnd (by decide))))))

private lemma row_1_4_1_1_1 : certified 1172852249058 1109953029120 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 457818911769 (by decide)) (quick 6 (by decide)) (Or.inl (quick 457818911769 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 75762573302369 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 222 (by decide))⟩) (capEnd (by decide)))))

private lemma row_1_4_1_1_2 : certified 43395533215146 41097471367680 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_4_1_1_3 : certified 1605634728960402 1520635649894400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 10600227971273921 (by decide)) (quick 6 (by decide)) (Or.inl (quick 10600227971273921 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_4_1_1 : certified 31698709434 29209290240 [37, 43] := branch (takeCase row_1_4_1_1_1 (takeCase row_1_4_1_1_2 (takeCase row_1_4_1_1_3 (capEnd (by decide)))))

private lemma row_1_4_1_2_1 : certified 36358419720798 34443229934880 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 69978059316117 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2706533454043199 (by decide))))⟩) (capEnd (by decide))))

private lemma row_1_4_1_2_2 : certified 1345261529669526 1275305908378320 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_4_1_2 : certified 982659992454 906400787760 [37, 43] := branch (takeCase row_1_4_1_2_1 (takeCase row_1_4_1_2_2 (capEnd (by decide))))

private lemma row_1_4_1_3_1 : certified 1127111011344738 1067774814013440 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 222 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_4_1_3 : certified 30462459766074 28099337210880 [37, 43] := branch (takeCase row_1_4_1_3_1 (capEnd (by decide)))

private lemma row_1_4_1 : certified 1022539014 912790320 [31, 37, 43] := branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (capEnd (by decide)))))

private lemma row_1_4_2_1_1 : certified 34012715222682 32225636278784 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 684381887112463 (by decide)) (quick 684381887112463 (by decide)) (quick 684381887112463 (by decide)) (Or.inl (quick 684381887112463 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 6737939551675399 (by decide)) (quick 6 (by decide)) (Or.inl (quick 6737939551675399 (by decide))))⟩) (capEnd (by decide))))

private lemma row_1_4_2_1_2 : certified 1258470463239234 1193196585374976 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_4_2_1 : certified 919262573586 848043059968 [37, 43] := branch (takeCase row_1_4_2_1_1 (takeCase row_1_4_2_1_2 (capEnd (by decide))))

private lemma row_1_4_2_2_1 : certified 1054394171903142 1000001775776016 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 2215992305995571 (by decide)) (quick 6 (by decide)) (Or.inl (quick 2215992305995571 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_4_2_2 : certified 28497139781166 26315836204632 [37, 43] := branch (takeCase row_1_4_2_2_1 (capEnd (by decide)))

private lemma row_1_4_2 : certified 29653631406 26501345624 [31, 37, 43] := branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (capEnd (by decide))))

private lemma row_1_4_3_1_1 : certified 986368741457778 934580450519040 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 6805633329074769 (by decide)) (quick 6 (by decide)) (Or.inl (quick 6805633329074769 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_4_3_1 : certified 26658614633994 24594222382080 [37, 43] := branch (takeCase row_1_4_3_1_1 (capEnd (by decide)))

private lemma row_1_4_3 : certified 859955310774 768569449440 [31, 37, 43] := branch (takeCase row_1_4_3_1 (capEnd (by decide)))

private lemma row_1_4 : certified 35259966 30426344 [29, 31, 37, 43] := branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (capEnd (by decide)))))

private lemma row_1_5_1_1_1 : certified 26975601728334 25528923463680 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_1_5_1_1_2 : certified 998097263948358 945241981931520 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_5_1_1 : certified 729070316982 671813775360 [37, 43] := branch (takeCase row_1_5_1_1_1 (takeCase row_1_5_1_1_2 (capEnd (by decide))))

private lemma row_1_5_1_2_1 : certified 836243653578354 792194406232320 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_5_1_2 : certified 22601179826442 20847221216640 [37, 43] := branch (takeCase row_1_5_1_2_1 (capEnd (by decide)))

private lemma row_1_5_1 : certified 23518397322 20994180480 [31, 37, 43] := branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (capEnd (by decide))))

private lemma row_1_5_2_1_1 : certified 782292450121686 741189744562176 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_5_2_1 : certified 21143039192478 19504993277952 [37, 43] := branch (takeCase row_1_5_2_1_1 (capEnd (by decide)))

private lemma row_1_5_2 : certified 682033522338 609531039936 [31, 37, 43] := branch (takeCase row_1_5_2_1 (capEnd (by decide)))

private lemma row_1_5_3_1_1 : certified 22686481053528894 21495353556418560 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_5_3_1 : certified 613148136581862 565667198853120 [37, 43] := branch (takeCase row_1_5_3_1_1 (capEnd (by decide)))

private lemma row_1_5_3 : certified 19778972147802 17677099964160 [31, 37, 43] := branch (takeCase row_1_5_3_1 (capEnd (by decide)))

private lemma row_1_5 : certified 810979218 699806016 [29, 31, 37, 43] := branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (capEnd (by decide)))))

private lemma row_1_6_1_1_1 : certified 620438839751682 587165243458560 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 174 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_6_1_1_2 : certified 22956237070812234 21740565724899840 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 3654 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_6_1_1 : certified 16768617290586 15451716933120 [37, 43] := branch (takeCase row_1_6_1_1_1 (takeCase row_1_6_1_1_2 (capEnd (by decide))))

private lemma row_1_6_1_2_1 : certified 19233604032302142 18220471461073440 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 522 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_6_1_2 : certified 519827136008166 479486091080880 [37, 43] := branch (takeCase row_1_6_1_2_1 (capEnd (by decide)))

private lemma row_1_6_1 : certified 540923138406 482866154160 [31, 37, 43] := branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (capEnd (by decide))))

private lemma row_1_6_2_1_1 : certified 17992726352798778 17047364235080192 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 58 (by decide))⟩) (capEnd (by decide)))

private lemma row_1_6_2_1 : certified 486289901426994 448614848291584 [37, 43] := branch (takeCase row_1_6_2_1_1 (capEnd (by decide)))

private lemma row_1_6_2 : certified 15686771013774 14019214009112 [31, 37, 43] := branch (takeCase row_1_6_2_1 (capEnd (by decide)))

private lemma row_1_6 : certified 18652522014 16095538472 [29, 31, 37, 43] := branch (takeCase row_1_6_1 (takeCase row_1_6_2 (capEnd (by decide))))

private lemma row_1_7_1_1_1 : certified 14270093314288686 13504800603340800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 27229000915123741 (by decide))))⟩) (capEnd (by decide)))

private lemma row_1_7_1_1 : certified 385678197683478 355389489561600 [37, 43] := branch (takeCase row_1_7_1_1_1 (capEnd (by decide)))

private lemma row_1_7_1 : certified 12441232183338 11105921548800 [31, 37, 43] := branch (takeCase row_1_7_1_1 (capEnd (by decide)))

private lemma row_1_7 : certified 429008006322 370197384960 [29, 31, 37, 43] := branch (takeCase row_1_7_1 (capEnd (by decide)))

private lemma row_1 : certified 126 104 [23, 29, 31, 37, 43] := branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (capEnd (by decide)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_1_45 : safe 29015248374 28545454080 1 45 40 :=
  scan_sound 29015248374 28545454080 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(558,0),(3,0),(5,0),(76054036441,0),(3,0),(54079161437,0),(666,0),(3,0),(7,0),(108182894533,0),(3,0),(126,0),(5,0),(3,0),(122042720963,0),(7,0),(3,0),(5,0),(882,0),(3,0),(100100051567,0),(108841660669,0),(3,0),(160203757601,0),(142860569623,0),(3,0),(158012729339,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_2_45 : safe 29015248374 28545454080 2 45 40 :=
  scan_sound 29015248374 28545454080 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(27342,0),(3,0),(2027846294587,0),(6048374128603,0),(3,0),(7,0),(37926,0),(3,0),(2156672375443,0),(5,0),(3,0),(3589616810107,0),(7,0),(3,0),(5,0),(6633650260363,0),(3,0),(7669009766467,0),(4695475193083,0),(3,0),(126,0),(126,0),(3,0),(1855407340843,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_3_45 : safe 29015248374 28545454080 3 45 40 :=
  scan_sound 29015248374 28545454080 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(449082521204689,0),(3,0),(262829224165997,0),(666,0),(3,0),(7,0),(403314387274213,0),(3,0),(126,0),(5,0),(3,0),(13164042921203,0),(7,0),(3,0),(5,0),(882,0),(3,0),(1338645222094727,0),(2536678398541,0),(3,0),(299776723387049,0),(421924558726783,0),(3,0),(470168623095131,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_4_45 : safe 29015248374 28545454080 4 45 40 :=
  scan_sound 29015248374 28545454080 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(11682400258676827,0),(3,0),(30138133441797547,0),(14803776238636267,0),(3,0),(7,0),(54685821350347147,0),(3,0),(18881998063989787,0),(5,0),(3,0),(76362922290230827,0),(7,0),(3,0),(5,0),(558,0),(3,0),(558,0),(160860766217604907,0),(3,0),(149228480866078267,0),(558,0),(3,0),(68410814161748107,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_2_1_1_1_1_1_5_45 : safe 29015248374 28545454080 5 45 10 :=
  scan_sound 29015248374 28545454080 5 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0)] (by decide)

private lemma row_2_1_1_1_1_1 : certified 29015248374 28545454080 [] := by
  intro _
  refine ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inr ?_))⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=40) z_2_1_1_1_1_1_1_45 (by decide)
  · exact block (n:=40) z_2_1_1_1_1_1_2_45 (by decide)
  · exact block (n:=40) z_2_1_1_1_1_1_3_45 (by decide)
  · exact block (n:=40) z_2_1_1_1_1_1_4_45 (by decide)
  · exact block (n:=10) z_2_1_1_1_1_1_5_45 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_2_1_1_1_1 : certified 674773218 648760320 [43] := branch (takeCase row_2_1_1_1_1_1 (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 36806777569 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 38212848509161 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3976381764255547 (by decide))))⟩) (capEnd (by decide)))))))

private lemma row_2_1_1_1_2 : certified 24966609066 24021204480 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))))

private lemma row_2_1_1_1_3 : certified 923764535442 888801638400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2047378340803 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 44906833093321 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_1_1_1_4 : certified 34179287811354 32885677693440 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 32942852448199 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1621979037587413 (by decide))))⟩) (capEnd (by decide))))

private lemma row_2_1_1_1_5 : certified 1264633649020098 1216770091729920 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 167958 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_1_1 : certified 18237114 17072640 [37, 43] := branch (takeCase row_2_1_1_1_1 (takeCase row_2_1_1_1_2 (takeCase row_2_1_1_1_3 (takeCase row_2_1_1_1_4 (takeCase row_2_1_1_1_5 (capEnd (by decide)))))))

private lemma row_2_1_1_2_1 : certified 20917969758 20131843680 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 8837618197 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2085854127199 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3831794466817351 (by decide))))⟩) (capEnd (by decide))))))

private lemma row_2_1_1_2_2 : certified 773964881046 745408001520 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_1_1_2_3 : certified 28636700598702 27580625841600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 38836033851613 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1919609621511991 (by decide))))⟩) (capEnd (by decide))))

private lemma row_2_1_1_2_4 : certified 1059557922151974 1020483685924560 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 166375084720729 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_1_1_2 : certified 565350534 529785360 [37, 43] := branch (takeCase row_2_1_1_2_1 (takeCase row_2_1_1_2_2 (takeCase row_2_1_1_2_3 (takeCase row_2_1_1_2_4 (capEnd (by decide))))))

private lemma row_2_1_1_3_1 : certified 648457062498 624107427840 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_1_1_3_2 : certified 23992911312426 23108398709760 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_1_1_3_3 : certified 887737718559762 855027176140800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_1_3 : certified 17525866554 16423879680 [37, 43] := branch (takeCase row_2_1_1_3_1 (takeCase row_2_1_1_3_2 (takeCase row_2_1_1_3_3 (capEnd (by decide)))))

private lemma row_2_1_1_4_1 : certified 20102168937438 19347350536800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 39636751613077 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 275134233743839 (by decide))))⟩) (capEnd (by decide))))

private lemma row_2_1_1_4_2 : certified 743780250685206 716361110665200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_1_4 : certified 543301863174 509140803600 [37, 43] := branch (takeCase row_2_1_1_4_1 (takeCase row_2_1_1_4_2 (capEnd (by decide))))

private lemma row_2_1_1_5_1 : certified 623167237060578 599767886914560 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_1_5 : certified 16842357758394 15783365445120 [37, 43] := branch (takeCase row_2_1_1_5_1 (capEnd (by decide)))

private lemma row_2_1_1_6_1 : certified 19318184348877918 18592804514625120 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 17883388948345237 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_1_1_6 : certified 522113090510214 489284329332240 [37, 43] := branch (takeCase row_2_1_1_6_1 (capEnd (by decide)))

private lemma row_2_1_1 : certified 588294 533520 [31, 37, 43] := branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase row_2_1_1_6 (capEnd (by decide))))))))

private lemma row_2_1_2_1_1 : certified 19568423322 18835674624 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 15579437319 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1650503688341 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2377818465707837 (by decide))))⟩) (capEnd (by decide))))))

private lemma row_2_1_2_1_2 : certified 724031662914 697415636736 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_1_2_1_3 : certified 26789171527818 25804874234880 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 25615189687647 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1249564950906269 (by decide))))⟩) (capEnd (by decide))))

private lemma row_2_1_2_1_4 : certified 991199346529266 954780842366208 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1678456721312819 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_1_2_1 : certified 528876306 495675648 [37, 43] := branch (takeCase row_2_1_2_1_1 (takeCase row_2_1_2_1_2 (takeCase row_2_1_2_1_3 (takeCase row_2_1_2_1_4 (capEnd (by decide))))))

private lemma row_2_1_2_2_1 : certified 606621122982 584494528176 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 972366832313 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 40250033745371 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_1_2_2_2 : certified 22444981550334 21641678977464 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_1_2_2_3 : certified 830464317362358 800757503601120 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 310305586744577 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_1_2_2 : certified 16395165486 15381434952 [37, 43] := branch (takeCase row_2_1_2_2_1 (takeCase row_2_1_2_2_2 (takeCase row_2_1_2_2_3 (capEnd (by decide)))))

private lemma row_2_1_2_3_1 : certified 18805254812442 18119918988288 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_1_2_3_2 : certified 695794428060354 670913842540032 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_2_3 : certified 508250130066 476839973376 [37, 43] := branch (takeCase row_2_1_2_3_1 (takeCase row_2_1_2_3_2 (capEnd (by decide))))

private lemma row_2_1_2_4_1 : certified 582962899185702 561718077251760 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1083953590501113 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_1_2_4_2 : certified 21569627269870974 20798350912979640 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_2_4 : certified 15755754032046 14782054664520 [37, 43] := branch (takeCase row_2_1_2_4_1 (takeCase row_2_1_2_4_2 (capEnd (by decide))))

private lemma row_2_1_2_5_1 : certified 18071849874756762 17413260983419392 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_2_5 : certified 488428374993426 458243710089984 [37, 43] := branch (takeCase row_2_1_2_5_1 (capEnd (by decide)))

private lemma row_2_1_2 : certified 17060526 15489864 [31, 37, 43] := branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (capEnd (by decide)))))))

private lemma row_2_1_3_1_1 : certified 567484276338 546256189440 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1324769221747 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 10305224098009 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_1_3_1_2 : certified 20996918224506 20225854172160 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_1_3_1_3 : certified 776885974306722 748370979532800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 714401205402283 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_1_3_1 : certified 15337412874 14375162880 [37, 43] := branch (takeCase row_2_1_3_1_1 (takeCase row_2_1_3_1_2 (takeCase row_2_1_3_1_3 (capEnd (by decide)))))

private lemma row_2_1_3_2_1 : certified 17592012566478 16951012378560 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3659601469357 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 756595211135719 (by decide))))⟩) (capEnd (by decide))))

private lemma row_2_1_3_2_2 : certified 650904464959686 627633537279840 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_3_2 : certified 475459799094 446079273120 [37, 43] := branch (takeCase row_2_1_3_2_1 (takeCase row_2_1_3_2_2 (capEnd (by decide))))

private lemma row_2_1_3_3_1 : certified 545352389560818 525498454241280 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_3_3_2 : certified 20178038413750266 19457271713617920 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_3_3 : certified 14739253771914 13828906690560 [37, 43] := branch (takeCase row_2_1_3_3_1 (takeCase row_2_1_3_3_2 (capEnd (by decide))))

private lemma row_2_1_3_4_1 : certified 16905924076385358 16290469151985600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 38829210884460397 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_1_3_4 : certified 456916866929334 428696556631200 [37, 43] := branch (takeCase row_2_1_3_4_1 (capEnd (by decide)))

private lemma row_2_1_3 : certified 494755254 449223840 [31, 37, 43] := branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (capEnd (by decide))))))

private lemma row_2_1_4_1_1 : certified 16457044013802 15841451119104 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 35851106946511 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 292877242821101 (by decide))))⟩) (capEnd (by decide))))

private lemma row_2_1_4_1_2 : certified 608910628510674 586550571699456 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_4_1_3 : certified 22529693254894938 21702788033172480 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 9579677354357607 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_1_4_1 : certified 444784973346 416880292608 [37, 43] := branch (takeCase row_2_1_4_1_1 (takeCase row_2_1_4_1_2 (takeCase row_2_1_4_1_3 (capEnd (by decide)))))

private lemma row_2_1_4_2_1 : certified 510168364427862 491580030039696 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 233302591231793 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 24920403675800267 (by decide))))⟩) (capEnd (by decide))))

private lemma row_2_1_4_2_2 : certified 18876229483830894 18201397428048744 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_4_2 : certified 13788334173726 12936316579992 [37, 43] := branch (takeCase row_2_1_4_2_1 (takeCase row_2_1_4_2_2 (capEnd (by decide))))

private lemma row_2_1_4_3_1 : certified 15815219297263722 15239475976578048 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_4_3 : certified 427438359385506 401038841488896 [37, 43] := branch (takeCase row_2_1_4_3_1 (capEnd (by decide)))

private lemma row_2_1_4 : certified 14347902366 13027509144 [31, 37, 43] := branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (capEnd (by decide)))))

private lemma row_2_1_5_1_1 : certified 477254276400258 459402104079360 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 922475228501467 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 35327157507836689 (by decide))))⟩) (capEnd (by decide))))

private lemma row_2_1_5_1_2 : certified 17658408226809546 17009967379991040 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_5_1 : certified 12898764227034 12089529054720 [37, 43] := branch (takeCase row_2_1_5_1_1 (takeCase row_2_1_5_1_2 (capEnd (by decide))))

private lemma row_2_1_5_2_1 : certified 14794882568407998 14255821542212640 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 19763465209303237 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_1_5_2 : certified 399861691038054 375153198479280 [37, 43] := branch (takeCase row_2_1_5_2_1 (capEnd (by decide)))

private lemma row_2_1_5 : certified 416089168614 377797782960 [31, 37, 43] := branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (capEnd (by decide))))

private lemma row_2_1_6_1_1 : certified 13840374015607482 13322661039926784 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_1_6_1 : certified 374064162583986 350596343155968 [37, 43] := branch (takeCase row_2_1_6_1_1 (capEnd (by decide)))

private lemma row_2_1_6 : certified 12066585889806 10956135723624 [31, 37, 43] := branch (takeCase row_2_1_6_1 (capEnd (by decide)))

private lemma row_2_1 : certified 20286 17784 [29, 31, 37, 43] := branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (capEnd (by decide))))))))

private lemma row_2_2_1_1_1 : certified 15519784014 14948519040 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))))

private lemma row_2_2_1_1_2 : certified 574232008518 553488586560 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 32634 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_2_1_1_3 : certified 21246584315166 20479471084800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_2_1_1_4 : certified 786123619661142 757740823519680 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_1_1 : certified 419453622 393382080 [37, 43] := branch (takeCase row_2_2_1_1_1 (takeCase row_2_2_1_1_2 (takeCase row_2_2_1_1_3 (takeCase row_2_2_1_1_4 (capEnd (by decide))))))

private lemma row_2_2_1_2_1 : certified 481113304434 463871231460 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_2_1_2_2 : certified 17801192264058 17175442701690 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_2_1_2_3 : certified 658644113770146 635503587100200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_1_2 : certified 13003062282 12207137670 [37, 43] := branch (takeCase row_2_2_1_2_1 (takeCase row_2_2_1_2_2 (takeCase row_2_2_1_2_3 (capEnd (by decide)))))

private lemma row_2_2_1_3_1 : certified 14914512437454 14380475316480 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_2_1_3_2 : certified 551836960185798 532456020270720 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 32634 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_1_3_3 : certified 20417967526874526 19701251183577600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_1_3 : certified 403094930742 378433560960 [37, 43] := branch (takeCase row_2_2_1_3_1 (takeCase row_2_2_1_3_2 (takeCase row_2_2_1_3_3 (capEnd (by decide)))))

private lemma row_2_2_1_4_1 : certified 462349885561074 445795201952100 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_2_1_4_2 : certified 17106945765759738 16506153924910650 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_1_4 : certified 12495942853002 11731452682950 [37, 43] := branch (takeCase row_2_2_1_4_1 (takeCase row_2_2_1_4_2 (capEnd (by decide))))

private lemma row_2_2_1_5_1 : certified 14332846452393294 13819651727656320 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_1_5 : certified 387374228443062 363675045464640 [37, 43] := branch (takeCase row_2_2_1_5_1 (capEnd (by decide)))

private lemma row_2_2_1 : certified 13530762 12293190 [31, 37, 43] := branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (capEnd (by decide)))))))

private lemma row_2_2_2_1_1 : certified 450073736406 434005336128 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 1554 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_2_2_1_2 : certified 16652728247022 16069618629792 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_2_2_1_3 : certified 616150945139814 594587310495360 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_2_1_4 : certified 22797584970173118 21999741909521376 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_2_1 : certified 12164155038 11421193056 [37, 43] := branch (takeCase row_2_2_2_1_1 (takeCase row_2_2_2_1_2 (takeCase row_2_2_2_1_3 (takeCase row_2_2_2_1_4 (capEnd (by decide))))))

private lemma row_2_2_2_2_1 : certified 13952285828586 13467728086722 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_2_2_2_2 : certified 516234575657682 498660353105733 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 441 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_2_2_2_3 : certified 19100679299334234 18450787478809140 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_2_2 : certified 377088806178 354413897019 [37, 43] := branch (takeCase row_2_2_2_2_1 (takeCase row_2_2_2_2_2 (takeCase row_2_2_2_2_3 (capEnd (by decide)))))

private lemma row_2_2_2_3_1 : certified 432520860686166 417513133355136 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 1554 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_2_2_3_2 : certified 16003271845388142 15458973121859904 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 32634 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_2_3 : certified 11689752991518 10987187719872 [37, 43] := branch (takeCase row_2_2_2_3_1 (takeCase row_2_2_2_3_2 (capEnd (by decide))))

private lemma row_2_2_2_4_1 : certified 13408146681271146 12942920696675970 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_2_4 : certified 362382342737058 340603176228315 [37, 43] := branch (takeCase row_2_2_2_4_1 (capEnd (by decide)))

private lemma row_2_2_2 : certified 392392098 356912283 [31, 37, 43] := branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (capEnd (by decide))))))

private lemma row_2_2_3_1_1 : certified 13052138355774 12586653031680 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_2_3_1_2 : certified 482929119163638 466037389883520 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_2_3_1_3 : certified 17868377409054606 17243714653401600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_3_1 : certified 352760496102 331227711360 [37, 43] := branch (takeCase row_2_2_3_1_1 (takeCase row_2_2_3_1_2 (takeCase row_2_2_3_1_3 (capEnd (by decide)))))

private lemma row_2_2_3_2_1 : certified 404616289028994 390579576889320 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_2_3_2_2 : certified 14970802694072778 14461722754822980 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_3_2 : certified 10935575379162 10278409918140 [37, 43] := branch (takeCase row_2_2_3_2_1 (takeCase row_2_2_3_2_2 (capEnd (by decide))))

private lemma row_2_2_3_3_1 : certified 12543104959898814 12108360216476160 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_3_3 : certified 339002836754022 318641058328320 [37, 43] := branch (takeCase row_2_2_3_3_1 (capEnd (by decide)))

private lemma row_2_2_3 : certified 11379370842 10350865980 [31, 37, 43] := branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (capEnd (by decide)))))

private lemma row_2_2_4_1_1 : certified 378512012317446 365013436202688 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_2_4_1_2 : certified 14004944455745502 13515102756241632 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_4_1 : certified 10230054386958 9605616742176 [37, 43] := branch (takeCase row_2_2_4_1_1 (takeCase row_2_2_4_1_2 (capEnd (by decide))))

private lemma row_2_2_4_2_1 : certified 11733872381840826 11326823192164662 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_4_2 : certified 317131685995698 298074294530649 [37, 43] := branch (takeCase row_2_2_4_2_1 (capEnd (by decide)))

private lemma row_2_2_4 : certified 330001754418 300175523193 [31, 37, 43] := branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (capEnd (by decide))))

private lemma row_2_2_5_1_1 : certified 10976848357205934 10585390148161920 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_2_5_1 : certified 296671577221782 278562898635840 [37, 43] := branch (takeCase row_2_2_5_1_1 (capEnd (by decide)))

private lemma row_2_2_5 : certified 9570050878122 8705090582370 [31, 37, 43] := branch (takeCase row_2_2_5_1 (capEnd (by decide)))

private lemma row_2_2 : certified 466578 409773 [29, 31, 37, 43] := branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (capEnd (by decide)))))))

private lemma row_2_3_1_1_1 : certified 356955032322 343842969600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 814751059483 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 8669663651281 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_3_1_1_2 : certified 13207336195914 12731238374400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_3_1_1_3 : certified 488671439248818 471064868352000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 483222228290707 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3908782192552249 (by decide))))⟩) (capEnd (by decide))))

private lemma row_2_3_1_1_4 : certified 18080843252206266 17429409177523200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 2613938334337111 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_3_1_1 : certified 9647433306 9048499200 [37, 43] := branch (takeCase row_2_3_1_1_1 (takeCase row_2_3_1_1_2 (takeCase row_2_3_1_1_3 (takeCase row_2_3_1_1_4 (capEnd (by decide))))))

private lemma row_2_3_1_2_1 : certified 11065606001982 10669877150400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 565154473093 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 192456922222351 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_3_1_2_2 : certified 409427422073334 395066240805600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_3_1_2_3 : certified 15148814616713358 14617731696048000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 13459720062422797 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_3_1_2 : certified 299070432486 280786240800 [37, 43] := branch (takeCase row_2_3_1_2_1 (takeCase row_2_3_1_2_2 (takeCase row_2_3_1_2_3 (capEnd (by decide)))))

private lemma row_2_3_1_3_1 : certified 343033786061442 330776936755200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_3_1_3_2 : certified 12692250084273354 12247451316172800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_3_1_3 : certified 9271183407066 8704656230400 [37, 43] := branch (takeCase row_2_3_1_3_1 (takeCase row_2_3_1_3_2 (capEnd (by decide))))

private lemma row_2_3_1_4_1 : certified 10634047367904702 10254095784504000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 14397153269724613 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_3_1_4 : certified 287406685619046 269844625908000 [37, 43] := branch (takeCase row_2_3_1_4_1 (capEnd (by decide)))

private lemma row_2_3_1 : certified 311207526 282765600 [31, 37, 43] := branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (capEnd (by decide))))))

private lemma row_2_3_2_1_1 : certified 10351695937338 9982907550720 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 9751868651927 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 258079872596549 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_3_2_1_2 : certified 383012749681506 369630287470080 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_3_2_1_3 : certified 14171471738215722 13676583344486400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1616839510863983 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_3_2_1 : certified 279775565874 262708093440 [37, 43] := branch (takeCase row_2_3_2_1_1 (takeCase row_2_3_2_1_2 (takeCase row_2_3_2_1_3 (capEnd (by decide)))))

private lemma row_2_3_2_2_1 : certified 320902574057478 309782099933280 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 608117998763657 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 29645960819945819 (by decide))))⟩) (capEnd (by decide))))

private lemma row_2_3_2_2_2 : certified 11873395240126686 11470089858055920 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_3_2_2 : certified 8673042542094 8152160524560 [37, 43] := branch (takeCase row_2_3_2_2_1 (takeCase row_2_3_2_2_2 (capEnd (by decide))))

private lemma row_2_3_2_3_1 : certified 9947979795781818 9603557063792640 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_3_2_3 : certified 268864318804914 252725185889280 [37, 43] := branch (takeCase row_2_3_2_3_1 (capEnd (by decide)))

private lemma row_2_3_2 : certified 9025018254 8209627920 [31, 37, 43] := branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (capEnd (by decide)))))

private lemma row_2_3_3_1_1 : certified 300199182182802 289515780403200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 488568257450563 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 13295797376813641 (by decide))))⟩) (capEnd (by decide))))

private lemma row_2_3_3_1_2 : certified 11107369740763674 10719702711244800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_3_3_1 : certified 8113491410346 7618836326400 [37, 43] := branch (takeCase row_2_3_3_1_1 (takeCase row_2_3_3_1_2 (capEnd (by decide))))

private lemma row_2_3_3_2_1 : certified 9306174647666862 8984036560636800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 6009139025966173 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_3_3_2 : certified 251518233720726 236422014753600 [37, 43] := branch (takeCase row_2_3_3_2_1 (capEnd (by decide)))

private lemma row_2_3_3 : certified 261725529366 238088635200 [31, 37, 43] := branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (capEnd (by decide))))

private lemma row_2_3_4_1_1 : certified 8705776283301258 8395969093125120 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 17322523212357087 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_3_4_1 : certified 235291250900034 220946555082240 [37, 43] := branch (takeCase row_2_3_4_1_1 (capEnd (by decide)))

private lemma row_2_3_4 : certified 7590040351614 6904579846320 [31, 37, 43] := branch (takeCase row_2_3_4_1 (capEnd (by decide)))

private lemma row_2_3 : certified 10731294 9425520 [29, 31, 37, 43] := branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (capEnd (by decide))))))

private lemma row_2_4_1_1_1 : certified 8209965743406 7908415332480 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 8626565635741 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 110877562096727 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_2_4_1_1_2 : certified 303768732506022 292819483494720 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_4_1_1_3 : certified 11239443102722814 10834529005497600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 26049087607623909 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_4_1_1 : certified 221890966038 208116192960 [37, 43] := branch (takeCase row_2_4_1_1_1 (takeCase row_2_4_1_1_2 (takeCase row_2_4_1_1_3 (capEnd (by decide)))))

private lemma row_2_4_1_2_1 : certified 254508938045586 245408013286020 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 182896412710331 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 8601460485373667 (by decide))))⟩) (capEnd (by decide))))

private lemma row_2_4_1_2_2 : certified 9416830707686682 9086554597195530 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_4_1_2 : certified 6878619947178 6458105612790 [37, 43] := branch (takeCase row_2_4_1_2_1 (takeCase row_2_4_1_2_2 (capEnd (by decide))))

private lemma row_2_4_1_3_1 : certified 7889777079413166 7607895549845760 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_4_1_3 : certified 213237218362518 200207777627520 [37, 43] := branch (takeCase row_2_4_1_3_1 (capEnd (by decide)))

private lemma row_2_4_1 : certified 7157773098 6503631030 [31, 37, 43] := branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (capEnd (by decide)))))

private lemma row_2_4_2_1_1 : certified 238089006558774 229607658486336 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 571828093743403 (by decide)) (quick 6 (by decide)) (Or.inl (quick 571828093743403 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4340143842997507 (by decide))))⟩) (capEnd (by decide))))

private lemma row_2_4_2_1_2 : certified 8809293242674638 8501525670796704 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_4_2_1 : certified 6434838015102 6042306802272 [37, 43] := branch (takeCase row_2_4_2_1_1 (takeCase row_2_4_2_1_2 (capEnd (by decide))))

private lemma row_2_4_2_2_1 : certified 7380759203321994 7125012652404114 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 12342588362303427 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_4_2_2 : certified 199479978468162 187500332958003 [37, 43] := branch (takeCase row_2_4_2_2_1 (capEnd (by decide)))

private lemma row_2_4_2 : certified 207575419842 188822087571 [31, 37, 43] := branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (capEnd (by decide))))

private lemma row_2_4_3_1_1 : certified 6904581190204446 6658885709948160 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4630097490793141 (by decide))))⟩) (capEnd (by decide)))

private lemma row_2_4_3_1 : certified 186610302437958 175233834472320 [37, 43] := branch (takeCase row_2_4_3_1_1 (capEnd (by decide)))

private lemma row_2_4_3 : certified 6019687175418 5476057327260 [31, 37, 43] := branch (takeCase row_2_4_3_1 (capEnd (by decide)))

private lemma row_2_4 : certified 246819762 216787701 [29, 31, 37, 43] := branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (capEnd (by decide)))))

private lemma row_2_5_1_1_1 : certified 188829212098338 181893579678720 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_2_5_1_1_2 : certified 6986680847638506 6734849121262080 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_5_1_1 : certified 5103492218874 4786673149440 [37, 43] := branch (takeCase row_2_5_1_1_1 (takeCase row_2_5_1_1_2 (capEnd (by decide))))

private lemma row_2_5_1_2_1 : certified 5853705575048478 5644385144405280 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_5_1_2 : certified 158208258785094 148536451168560 [37, 43] := branch (takeCase row_2_5_1_2_1 (capEnd (by decide)))

private lemma row_2_5_1 : certified 164628781254 149583535920 [31, 37, 43] := branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (capEnd (by decide))))

private lemma row_2_5_2_1_1 : certified 5476047150851802 5280976930005504 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_5_2_1 : certified 148001274347346 138973077105408 [37, 43] := branch (takeCase row_2_5_2_1_1 (capEnd (by decide)))

private lemma row_2_5_2 : certified 4774234656366 4342908659544 [31, 37, 43] := branch (takeCase row_2_5_2_1 (capEnd (by decide)))

private lemma row_2_5 : certified 5676854526 4986117864 [29, 31, 37, 43] := branch (takeCase row_2_5_1 (takeCase row_2_5_2 (capEnd (by decide))))

private lemma row_2_6_1_1_1 : certified 4343071878261774 4183552359642240 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 522 (by decide))⟩) (capEnd (by decide)))

private lemma row_2_6_1_1 : certified 117380321034102 110093483148480 [37, 43] := branch (takeCase row_2_6_1_1_1 (capEnd (by decide)))

private lemma row_2_6_1 : certified 3786461968842 3440421348390 [31, 37, 43] := branch (takeCase row_2_6_1_1 (capEnd (by decide)))

private lemma row_2_6 : certified 130567654098 114680711613 [29, 31, 37, 43] := branch (takeCase row_2_6_1 (capEnd (by decide)))

private lemma row_2 : certified 882 741 [23, 29, 31, 37, 43] := branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (capEnd (by decide))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_1_45 : safe 203106738618 200318976000 1 45 48 :=
  scan_sound 203106738618 200318976000 1 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(666,0),(3,0),(7,0),(271417835219,0),(3,0),(126,0),(5,0),(3,0),(317197713509,0),(7,0),(3,0),(5,0),(882,0),(3,0),(804439130201,0),(189158587867,0),(3,0),(531553365143,0),(1109484101489,0),(3,0),(342010471277,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(938564324963,0),(3,0),(627862191071,0),(7,0),(3,0),(414,0),(126,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_1_141 : safe 203106738618 200318976000 1 141 3 :=
  scan_sound 203106738618 200318976000 1 141 [(3,0),(11,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_2_45 : safe 203106738618 200318976000 2 45 48 :=
  scan_sound 203106738618 200318976000 2 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(21415313763469,0),(3,0),(7,0),(37926,0),(3,0),(3162716978709,0),(5,0),(3,0),(25093578284781,0),(7,0),(3,0),(5,0),(96962803108189,0),(3,0),(92250555920101,0),(40951184186989,0),(3,0),(126,0),(126,0),(3,0),(110303638180029,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(19271748976669,0),(3,0),(49994911514741,0),(7,0),(3,0),(4662,0),(78551885629381,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_2_141 : safe 203106738618 200318976000 2 141 3 :=
  scan_sound 203106738618 200318976000 2 141 [(3,0),(11,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_3_45 : safe 203106738618 200318976000 3 45 48 :=
  scan_sound 203106738618 200318976000 3 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(666,0),(3,0),(7,0),(3340389029467059,0),(3,0),(126,0),(5,0),(3,0),(1855184525467829,0),(7,0),(3,0),(5,0),(882,0),(3,0),(2172363138256001,0),(12004060801111563,0),(3,0),(8776725445549007,0),(2896668107085769,0),(3,0),(7137803425381133,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(5597586289570147,0),(3,0),(6947780226726311,0),(7,0),(3,0),(414,0),(126,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_3_141 : safe 203106738618 200318976000 3 141 3 :=
  scan_sound 203106738618 200318976000 3 141 [(3,0),(11,0),(5,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_4_45 : safe 203106738618 200318976000 4 45 28 :=
  scan_sound 203106738618 200318976000 4 45 [(3,0),(0,0),(7,0),(3,0),(0,0),(5,0),(3,0),(0,0),(0,0),(3,0),(5,0),(0,0),(3,0),(0,0),(222066231109073661,0),(3,0),(7,0),(382552482087606621,0),(3,0),(438202733375010381,0),(5,0),(3,0),(215197496100681661,0),(7,0),(3,0),(5,0),(558,0),(3,0)] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
private lemma z_3_1_1_1_1_1_5_45 : safe 203106738618 200318976000 5 45 1 :=
  scan_sound 203106738618 200318976000 5 45 [(3,0)] (by decide)

private lemma row_3_1_1_1_1_1 : certified 203106738618 200318976000 [] := by
  intro _
  refine ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inr ?_))⟩
  intro a lo hi
  interval_cases a
  · exact block (n:=51) (join z_3_1_1_1_1_1_1_45 z_3_1_1_1_1_1_1_141) (by decide)
  · exact block (n:=51) (join z_3_1_1_1_1_1_2_45 z_3_1_1_1_1_1_2_141) (by decide)
  · exact block (n:=51) (join z_3_1_1_1_1_1_3_45 z_3_1_1_1_1_1_3_141) (by decide)
  · exact block (n:=28) z_3_1_1_1_1_1_4_45 (by decide)
  · exact block (n:=1) z_3_1_1_1_1_1_5_45 (by decide)
  · exact block (n:=0) (by intro i hi; omega) (by decide)

private lemma row_3_1_1_1_1 : certified 4723412526 4552704000 [43] := branch (takeCase row_3_1_1_1_1_1 (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 342635970007 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 851867903622543 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 31321439323603501 (by decide))))⟩) (capEnd (by decide)))))))

private lemma row_3_1_1_1_2 : certified 174766263462 168569856000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))))

private lemma row_3_1_1_1_3 : certified 6466351748094 6237204480000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 11084826435429 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 29139105597103 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_3_1_1_1_4 : certified 239255014679478 230776685568000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 453383619108417 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 24163679422417219 (by decide))))⟩) (capEnd (by decide))))

private lemma row_3_1_1_1_5 : certified 8852435543140686 8538737485824000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 167958 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_1_1_1 : certified 127659798 119808000 [37, 43] := branch (takeCase row_3_1_1_1_1 (takeCase row_3_1_1_1_2 (takeCase row_3_1_1_1_3 (takeCase row_3_1_1_1_4 (takeCase row_3_1_1_1_5 (capEnd (by decide)))))))

private lemma row_3_1_1_2_1 : certified 146425788306 141276096000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 59847247171 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 5084228289097 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 12801842084279953 (by decide))))⟩) (capEnd (by decide))))))

private lemma row_3_1_1_2_2 : certified 5417754167322 5230933344000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))))

private lemma row_3_1_1_2_3 : certified 200456904190914 193548251520000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 220140788465659 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 19793052678905713 (by decide))))⟩) (capEnd (by decide))))

private lemma row_3_1_1_2_4 : certified 7416905455063818 7161289024032000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 16578849352738207 (by decide))))⟩) (capEnd (by decide)))

private lemma row_3_1_1_2 : certified 3957453738 3717792000 [37, 43] := branch (takeCase row_3_1_1_2_1 (takeCase row_3_1_1_2_2 (takeCase row_3_1_1_2_3 (takeCase row_3_1_1_2_4 (capEnd (by decide))))))

private lemma row_3_1_1_3_1 : certified 4539199437486 4379701248000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_3_1_1_3_2 : certified 167950379186982 162164201472000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide))))

private lemma row_3_1_1_3_3 : certified 6214164029918334 6000190709760000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_1_1_3 : certified 122681065878 115255296000 [37, 43] := branch (takeCase row_3_1_1_3_1 (takeCase row_3_1_1_3_2 (takeCase row_3_1_1_3_3 (capEnd (by decide)))))

private lemma row_3_1_1_4_1 : certified 140715182562066 135770880960000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 205504199300611 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3639544573591177 (by decide))))⟩) (capEnd (by decide))))

private lemma row_3_1_1_4_2 : certified 5206461754796442 5027095513440000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_1_1_4 : certified 3803113042218 3572917920000 [37, 43] := branch (takeCase row_3_1_1_4_1 (takeCase row_3_1_1_4_2 (capEnd (by decide))))

private lemma row_3_1_1_5_1 : certified 4362170659424046 4208897452032000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_1_1_5 : certified 117896504308758 110760459264000 [37, 43] := branch (takeCase row_3_1_1_5_1 (capEnd (by decide)))

private lemma row_3_1_1 : certified 4118058 3744000 [31, 37, 43] := branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (capEnd (by decide)))))))

private lemma row_3_1_2_1_1 : certified 136978963254 132180172800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 767890423723 (by decide)) (quick 6 (by decide)) (Or.inl (quick 767890423723 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 7782015249283 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 222 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 57770961667127689 (by decide)) (quick 6 (by decide)) (Or.inl (quick 57770961667127689 (by decide))))⟩) (capEnd (by decide))))))

private lemma row_3_1_2_1_2 : certified 5068221640398 4894144819200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))))

private lemma row_3_1_2_1_3 : certified 187524200694726 181086836736000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 568927004104867 (by decide)) (quick 6 (by decide)) (Or.inl (quick 568927004104867 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1008296592130107 (by decide))))⟩) (capEnd (by decide))))

private lemma row_3_1_2_1_4 : certified 6938395425704862 6700216437657600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 47208504464529191 (by decide)) (quick 6 (by decide)) (Or.inl (quick 47208504464529191 (by decide))))⟩) (capEnd (by decide)))

private lemma row_3_1_2_1 : certified 3702134142 3478425600 [37, 43] := branch (takeCase row_3_1_2_1_1 (takeCase row_3_1_2_1_2 (takeCase row_3_1_2_1_3 (takeCase row_3_1_2_1_4 (capEnd (by decide))))))

private lemma row_3_1_2_2_1 : certified 4246347860874 4101715987200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 7998904191199 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 346219288232093 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_3_1_2_2_2 : certified 157114870852338 151871431420800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_3_1_2_2_3 : certified 5813250221536506 5619350902464000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 11322723414964471 (by decide))))⟩) (capEnd (by decide)))

private lemma row_3_1_2_2 : certified 114766158402 107939894400 [37, 43] := branch (takeCase row_3_1_2_2_1 (takeCase row_3_1_2_2_2 (takeCase row_3_1_2_2_3 (capEnd (by decide)))))

private lemma row_3_1_2_3_1 : certified 131636783687094 127157326233600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 222 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide))))

private lemma row_3_1_2_3_2 : certified 4870560996422478 4708167316070400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_1_2_3 : certified 3557750910462 3346245427200 [37, 43] := branch (takeCase row_3_1_2_3_1 (takeCase row_3_1_2_3_2 (capEnd (by decide))))

private lemma row_3_1_2_4_1 : certified 4080740294299914 3941881243872000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 17344274437248053 (by decide)) (quick 6 (by decide)) (Or.inl (quick 17344274437248053 (by decide))))⟩) (capEnd (by decide)))

private lemma row_3_1_2_4 : certified 110290278224322 103733716944000 [37, 43] := branch (takeCase row_3_1_2_4_1 (capEnd (by decide)))

private lemma row_3_1_2 : certified 119423682 108700800 [31, 37, 43] := branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (capEnd (by decide))))))

private lemma row_3_1_3_1_1 : certified 3972389934366 3833376768000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 8515590475061 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 49561430071327 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_3_1_3_1_2 : certified 146978427571542 141935818752000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_3_1_3_1_3 : certified 5438201820147054 5251726172160000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 11174446661361469 (by decide))))⟩) (capEnd (by decide)))

private lemma row_3_1_3_1 : certified 107361890118 100878336000 [37, 43] := branch (takeCase row_3_1_3_1_1 (takeCase row_3_1_3_1_2 (takeCase row_3_1_3_1_3 (capEnd (by decide)))))

private lemma row_3_1_3_2_1 : certified 123144087965346 118954472832000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 278734654169131 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 11166071582754817 (by decide))))⟩) (capEnd (by decide))))

private lemma row_3_1_3_2_2 : certified 4556331254717802 4404445875648000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_1_3_2 : certified 3328218593658 3130380864000 [37, 43] := branch (takeCase row_3_1_3_2_1 (takeCase row_3_1_3_2_2 (capEnd (by decide))))

private lemma row_3_1_3_3_1 : certified 3817466726925726 3687708450816000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_1_3_3 : certified 103174776403398 97044959232000 [37, 43] := branch (takeCase row_3_1_3_3_1 (capEnd (by decide)))

private lemma row_3_1_3 : certified 3463286778 3152448000 [31, 37, 43] := branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (capEnd (by decide)))))

private lemma row_3_1_4_1_1 : certified 115199308096614 111168078028800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 463575268325203 (by decide)) (quick 6 (by decide)) (Or.inl (quick 463575268325203 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 10668283693382763 (by decide))))⟩) (capEnd (by decide))))

private lemma row_3_1_4_1_2 : certified 4262374399574718 4116144362803200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_1_4_1 : certified 3113494813422 2925475737600 [37, 43] := branch (takeCase row_3_1_4_1_1 (takeCase row_3_1_4_1_2 (capEnd (by decide))))

private lemma row_3_1_4_2_1 : certified 3571178550995034 3449684421331200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 5439203457412839 (by decide))))⟩) (capEnd (by decide)))

private lemma row_3_1_4_2 : certified 96518339216082 90781168982400 [37, 43] := branch (takeCase row_3_1_4_2_1 (capEnd (by decide)))

private lemma row_3_1_4 : certified 100435316562 91421116800 [31, 37, 43] := branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (capEnd (by decide))))

private lemma row_3_1_5_1_1 : certified 3340779934801806 3223874414592000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1882397155233421 (by decide))))⟩) (capEnd (by decide)))

private lemma row_3_1_5_1 : certified 90291349589238 84838800384000 [37, 43] := branch (takeCase row_3_1_5_1_1 (capEnd (by decide)))

private lemma row_3_1_5 : certified 2912624180298 2651212512000 [31, 37, 43] := branch (takeCase row_3_1_5_1 (capEnd (by decide)))

private lemma row_3_1 : certified 142002 124800 [29, 31, 37, 43] := branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (capEnd (by decide)))))))

private lemma row_3_2_1_1_1 : certified 108638488098 104901888000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 1554 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide))))))

private lemma row_3_2_1_1_2 : certified 4019624059626 3884130432000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 32634 (by decide))⟩) (capEnd (by decide)))))

private lemma row_3_2_1_1_3 : certified 148726090206162 143715586560000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_3_2_1_1_4 : certified 5502865337627994 5317479463296000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_2_1_1 : certified 2936175354 2760576000 [37, 43] := branch (takeCase row_3_2_1_1_1 (takeCase row_3_2_1_1_2 (takeCase row_3_2_1_1_3 (takeCase row_3_2_1_1_4 (capEnd (by decide))))))

private lemma row_3_2_1_2_1 : certified 3367793131038 3255236712000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))))

private lemma row_3_2_1_2_2 : certified 124608345848406 120529422468000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide))))

private lemma row_3_2_1_2_3 : certified 4610508796391022 4459674295440000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_2_1_2 : certified 91021435974 85664124000 [37, 43] := branch (takeCase row_3_2_1_2_1 (takeCase row_3_2_1_2_2 (takeCase row_3_2_1_2_3 (capEnd (by decide)))))

private lemma row_3_2_1_3_1 : certified 104401587062178 100915616256000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 1554 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide))))

private lemma row_3_2_1_3_2 : certified 3862858721300586 3736533475584000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 32634 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_2_1_3 : certified 2821664515194 2655674112000 [37, 43] := branch (takeCase row_3_2_1_3_1 (takeCase row_3_2_1_3_2 (capEnd (by decide))))

private lemma row_3_2_1_4_1 : certified 3236449198927518 3128387382120000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_2_1_4 : certified 87471599971014 82325983740000 [37, 43] := branch (takeCase row_3_2_1_4_1 (capEnd (by decide)))

private lemma row_3_2_1 : certified 94715334 86268000 [31, 37, 43] := branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (capEnd (by decide))))))

private lemma row_3_2_2_1_1 : certified 3150516154842 3045651481600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 8752624861769 (by decide)) (Or.inl (quick 14 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 518 (by decide))⟩) (capEnd (by decide)))))

private lemma row_3_2_2_1_2 : certified 116569097729154 112769253542400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 294 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide))))

private lemma row_3_2_2_1_3 : certified 4313056615978698 4172542529792000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 5566868702566001 (by decide)) (Or.inl (quick 14 (by decide))))⟩) (capEnd (by decide)))

private lemma row_3_2_2_1 : certified 85149085266 80148723200 [37, 43] := branch (takeCase row_3_2_2_1_1 (takeCase row_3_2_2_1_2 (takeCase row_3_2_2_1_3 (capEnd (by decide)))))

private lemma row_3_2_2_2_1 : certified 97666000800102 94510372538400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_3_2_2_2_2 : certified 3613642029603774 3499370898987600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_2_2_2 : certified 2639621643246 2487115066800 [37, 43] := branch (takeCase row_3_2_2_2_1 (takeCase row_3_2_2_2_2 (capEnd (by decide))))

private lemma row_3_2_2_3_1 : certified 3027646024803162 2929916725299200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 518 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_2_2_3 : certified 81828270940626 77103071718400 [37, 43] := branch (takeCase row_3_2_2_3_1 (capEnd (by decide)))

private lemma row_3_2_2 : certified 2746744686 2504647600 [31, 37, 43] := branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (capEnd (by decide)))))

private lemma row_3_2_3_1_1 : certified 91364968490418 88327389696000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_3_2_3_1_2 : certified 3380503834145466 3270437823744000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_2_3_1 : certified 2469323472714 2324404992000 [37, 43] := branch (takeCase row_3_2_3_1_1 (takeCase row_3_2_3_1_2 (capEnd (by decide))))

private lemma row_3_2_3_2_1 : certified 2832314023202958 2740909311504000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_2_3_2 : certified 76549027654134 72129192408000 [37, 43] := branch (takeCase row_3_2_3_2_1 (capEnd (by decide)))

private lemma row_3_2_3 : certified 79655595894 72637656000 [31, 37, 43] := branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (capEnd (by decide))))

private lemma row_3_2_4_1_1 : certified 2649584086222122 2561497797913600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 1924131909975809 (by decide)) (Or.inl (quick 14 (by decide))))⟩) (capEnd (by decide)))

private lemma row_3_2_4_1 : certified 71610380708706 67407836787200 [37, 43] := branch (takeCase row_3_2_4_1_1 (capEnd (by decide)))

private lemma row_3_2_4 : certified 2310012280926 2106494899600 [31, 37, 43] := branch (takeCase row_3_2_4_1 (capEnd (by decide)))

private lemma row_3_2 : certified 3266046 2875600 [29, 31, 37, 43] := branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (capEnd (by decide))))))

private lemma row_3_3_1_1_1 : certified 2498685226254 2412933120000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4963516040269 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 48093519386983 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_3_3_1_1_2 : certified 92451353371398 89342023680000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_3_3_1_1_3 : certified 3420700074741726 3305718374400000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 146952251438101 (by decide))))⟩) (capEnd (by decide)))

private lemma row_3_3_1_1 : certified 67532033142 63498240000 [37, 43] := branch (takeCase row_3_3_1_1_1 (takeCase row_3_3_1_1_2 (takeCase row_3_3_1_1_3 (capEnd (by decide)))))

private lemma row_3_3_1_2_1 : certified 77459242013874 74876330880000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 82444700321299 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 5314654191051193 (by decide))))⟩) (capEnd (by decide))))

private lemma row_3_3_1_2_2 : certified 2865991954513338 2772394672320000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_3_1_2 : certified 2093493027402 1970429760000 [37, 43] := branch (takeCase row_3_3_1_2_1 (takeCase row_3_3_1_2_2 (capEnd (by decide))))

private lemma row_3_3_1_3_1 : certified 2401236502430094 2321241661440000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_3_1_3 : certified 64898283849462 61085306880000 [37, 43] := branch (takeCase row_3_3_1_3_1 (capEnd (by decide)))

private lemma row_3_3_1 : certified 2178452682 1984320000 [31, 37, 43] := branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (capEnd (by decide)))))

private lemma row_3_3_2_1_1 : certified 72461871561366 70055491584000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 423994301000187 (by decide)) (quick 6 (by decide)) (Or.inl (quick 423994301000187 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 5941395582111827 (by decide))))⟩) (capEnd (by decide))))

private lemma row_3_3_2_1_2 : certified 2681089247770542 2593896754176000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_3_2_1 : certified 1958428961118 1843565568000 [37, 43] := branch (takeCase row_3_3_2_1_1 (takeCase row_3_3_2_1_2 (capEnd (by decide))))

private lemma row_3_3_2_2_1 : certified 2246318018402346 2173909473216000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4011643261467631 (by decide))))⟩) (capEnd (by decide)))

private lemma row_3_3_2_2 : certified 60711297794658 57208144032000 [37, 43] := branch (takeCase row_3_3_2_2_1 (capEnd (by decide)))

private lemma row_3_3_2 : certified 63175127778 57611424000 [31, 37, 43] := branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (capEnd (by decide))))

private lemma row_3_3_3_1_1 : certified 2101394275279614 2031689687040000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3622511249044709 (by decide))))⟩) (capEnd (by decide)))

private lemma row_3_3_3_1 : certified 56794439872422 53465518080000 [37, 43] := branch (takeCase row_3_3_3_1_1 (capEnd (by decide)))

private lemma row_3_3_3 : certified 1832078705562 1670797440000 [31, 37, 43] := branch (takeCase row_3_3_3_1 (capEnd (by decide)))

private lemma row_3_3 : certified 75119058 66144000 [29, 31, 37, 43] := branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (capEnd (by decide)))))

private lemma row_3_4_1_1_1 : certified 57469760203842 55497651456000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 202836270237801 (by decide)) (quick 6 (by decide)) (Or.inl (quick 202836270237801 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4868475012681521 (by decide))))⟩) (capEnd (by decide))))

private lemma row_3_4_1_1_2 : certified 2126381127542154 2054873568384000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_4_1_1 : certified 1553236762266 1460464512000 [37, 43] := branch (takeCase row_3_4_1_1_1 (takeCase row_3_4_1_1_2 (capEnd (by decide))))

private lemma row_3_4_1_2_1 : certified 1781562566319102 1722161496744000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 3374365375287013 (by decide))))⟩) (capEnd (by decide)))

private lemma row_3_4_1_2 : certified 48150339630246 45320039388000 [37, 43] := branch (takeCase row_3_4_1_2_1 (capEnd (by decide)))

private lemma row_3_4_1 : certified 50104411686 45639516000 [31, 37, 43] := branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (capEnd (by decide))))

private lemma row_3_4_2_1_1 : certified 1666623045911418 1611281813939200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 8593878220002623 (by decide)) (quick 8593878220002623 (by decide)) (quick 8593878220002623 (by decide)) (Or.inl (quick 8593878220002623 (by decide))))⟩) (capEnd (by decide)))

private lemma row_3_4_2_1 : certified 45043866105714 42402152998400 [37, 43] := branch (takeCase row_3_4_2_1_1 (capEnd (by decide)))

private lemma row_3_4_2 : certified 1453027938894 1325067281200 [31, 37, 43] := branch (takeCase row_3_4_2_1 (capEnd (by decide)))

private lemma row_3_4 : certified 1727738334 1521317200 [29, 31, 37, 43] := branch (takeCase row_3_4_1 (takeCase row_3_4_2 (capEnd (by decide))))

private lemma row_3_5_1_1_1 : certified 1321804484688366 1276446173184000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_3_5_1_1 : certified 35724445532118 33590688768000 [37, 43] := branch (takeCase row_3_5_1_1_1 (capEnd (by decide)))

private lemma row_3_5_1 : certified 1152401468778 1049709024000 [31, 37, 43] := branch (takeCase row_3_5_1_1 (capEnd (by decide)))

private lemma row_3_5 : certified 39737981682 34990300800 [29, 31, 37, 43] := branch (takeCase row_3_5_1 (capEnd (by decide)))

private lemma row_3 : certified 6174 5200 [23, 29, 31, 37, 43] := branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (capEnd (by decide)))))))

private lemma row_4_1_1_1_1 : certified 33063887682 31880309760 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 44523977403 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 559888209841 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 4009422028567609 (by decide))))⟩) (capEnd (by decide))))))

private lemma row_4_1_1_1_2 : certified 1223363844234 1180410416640 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))))

private lemma row_4_1_1_1_3 : certified 45264462236658 43676024371200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 80299047236147 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 974025750280729 (by decide))))⟩) (capEnd (by decide))))

private lemma row_4_1_1_1_4 : certified 1674785102756346 1616013740689920 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1594342307900791 (by decide))))⟩) (capEnd (by decide)))

private lemma row_4_1_1_1 : certified 893618586 838955520 [37, 43] := branch (takeCase row_4_1_1_1_1 (takeCase row_4_1_1_1_2 (takeCase row_4_1_1_1_3 (takeCase row_4_1_1_1_4 (capEnd (by decide))))))

private lemma row_4_1_1_2_1 : certified 1024980518142 989285862240 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 278039366053 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 31990819283311 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_4_1_1_2_2 : certified 37924279171254 36629610741360 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_4_1_1_2_3 : certified 1403198329336398 1355321631268800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 250772647177837 (by decide))))⟩) (capEnd (by decide)))

private lemma row_4_1_1_2 : certified 27702176166 26033838480 [37, 43] := branch (takeCase row_4_1_1_2_1 (takeCase row_4_1_1_2_2 (takeCase row_4_1_1_2_3 (capEnd (by decide)))))

private lemma row_4_1_1_3_1 : certified 31774396062402 30668857989120 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide))))

private lemma row_4_1_1_3_2 : certified 1175652654308874 1135554820807680 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_1_1_3 : certified 858767461146 807075210240 [37, 43] := branch (takeCase row_4_1_1_3_1 (takeCase row_4_1_1_3_2 (capEnd (by decide))))

private lemma row_4_1_1_4_1 : certified 985006277934462 950735593922400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1282458321217573 (by decide))))⟩) (capEnd (by decide)))

private lemma row_4_1_1_4 : certified 26621791295526 25019357734800 [37, 43] := branch (takeCase row_4_1_1_4_1 (capEnd (by decide)))

private lemma row_4_1_1 : certified 28826406 26217360 [31, 37, 43] := branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (capEnd (by decide))))))

private lemma row_4_1_2_1_1 : certified 958852742778 925591660032 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 1579258910269 (by decide)) (quick 6 (by decide)) (Or.inl (quick 1579258910269 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 77795304134565 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 222 (by decide))⟩) (capEnd (by decide)))))

private lemma row_4_1_2_1_2 : certified 35477551482786 34271249096448 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_4_1_2_1_3 : certified 1312669404863082 1268060574243840 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 582109737616261 (by decide)) (quick 6 (by decide)) (Or.inl (quick 582109737616261 (by decide))))⟩) (capEnd (by decide)))

private lemma row_4_1_2_1 : certified 25914938994 24357675264 [37, 43] := branch (takeCase row_4_1_2_1_1 (takeCase row_4_1_2_1_2 (takeCase row_4_1_2_1_3 (capEnd (by decide)))))

private lemma row_4_1_2_2_1 : certified 29724435026118 28722266200368 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 426527966057 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 562320642425795 (by decide))))⟩) (capEnd (by decide))))

private lemma row_4_1_2_2_2 : certified 1099804095966366 1063479698524152 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_1_2_2 : certified 803363108814 755849110536 [37, 43] := branch (takeCase row_4_1_2_2_1 (takeCase row_4_1_2_2_2 (capEnd (by decide))))

private lemma row_4_1_2_3_1 : certified 921457485809658 890419176950784 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 222 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_1_2_3 : certified 24904256373234 23432083603968 [37, 43] := branch (takeCase row_4_1_2_3_1 (capEnd (by decide)))

private lemma row_4_1_2 : certified 835965774 761177352 [31, 37, 43] := branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (capEnd (by decide)))))

private lemma row_4_1_3_1_1 : certified 27806729540562 26843220817920 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 5125340283363 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 156531242912041 (by decide))))⟩) (capEnd (by decide))))

private lemma row_4_1_3_1_2 : certified 1028848993000794 993905570810880 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_1_3_1 : certified 751533230826 706400547840 [37, 43] := branch (takeCase row_4_1_3_1_1 (takeCase row_4_1_3_1_2 (capEnd (by decide))))

private lemma row_4_1_3_2_1 : certified 862008615757422 832978696006080 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1831216952172733 (by decide))))⟩) (capEnd (by decide)))

private lemma row_4_1_3_2 : certified 23297530155606 21920492000160 [37, 43] := branch (takeCase row_4_1_3_2_1 (capEnd (by decide)))

private lemma row_4_1_3 : certified 24243007446 22075017120 [31, 37, 43] := branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (capEnd (by decide))))

private lemma row_4_1_4_1_1 : certified 806395156676298 778454466396672 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 4062320414617429 (by decide)) (quick 6 (by decide)) (Or.inl (quick 4062320414617429 (by decide))))⟩) (capEnd (by decide)))

private lemma row_4_1_4_1 : certified 21794463693954 20485643852544 [37, 43] := branch (takeCase row_4_1_4_1_1 (capEnd (by decide)))

private lemma row_4_1_4 : certified 703047215934 640176370392 [31, 37, 43] := branch (takeCase row_4_1_4_1 (capEnd (by decide)))

private lemma row_4_1 : certified 994014 873912 [29, 31, 37, 43] := branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (capEnd (by decide))))))

private lemma row_4_2_1_1_1 : certified 760469416686 734575470720 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 1554 (by decide))⟩) (capEnd (by decide)))))

private lemma row_4_2_1_1_2 : certified 28137368417382 27198623350080 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide))))

private lemma row_4_2_1_1_3 : certified 1041082631443134 1006368394886400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_2_1_1 : certified 20553227478 19330933440 [37, 43] := branch (takeCase row_4_2_1_1_1 (takeCase row_4_2_1_1_2 (takeCase row_4_2_1_1_3 (capEnd (by decide)))))

private lemma row_4_2_1_2_1 : certified 23574551917266 22794795075780 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_4_2_1_2_2 : certified 872258420938842 844007280832170 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_2_1_2 : certified 637150051818 599863028310 [37, 43] := branch (takeCase row_4_2_1_2_1 (takeCase row_4_2_1_2_2 (capEnd (by decide))))

private lemma row_4_2_1_3_1 : certified 730811109435246 706661602832640 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 1554 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_2_1_3 : certified 19751651606358 18596357969280 [37, 43] := branch (takeCase row_4_2_1_3_1 (capEnd (by decide)))

private lemma row_4_2_1_4_1 : certified 22655144392492626 21906532643295300 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_2_1_4 : certified 612301199797098 576487701139350 [37, 43] := branch (takeCase row_4_2_1_4_1 (capEnd (by decide)))

private lemma row_4_2_1 : certified 663007338 604091670 [31, 37, 43] := branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase row_4_2_1_4 (capEnd (by decide))))))

private lemma row_4_2_2_1_1 : certified 22053613083894 21327174499904 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 19170615361071 (by decide)) (Or.inl (quick 14 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide))))

private lemma row_4_2_2_1_2 : certified 815983684104078 789666697930656 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 294 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_2_2_1 : certified 596043596862 561241434208 [37, 43] := branch (takeCase row_4_2_2_1_1 (takeCase row_4_2_2_1_2 (capEnd (by decide))))

private lemma row_4_2_2_2_1 : certified 683662005600714 661808883700146 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_2_2_2 : certified 18477351502722 17416023255267 [37, 43] := branch (takeCase row_4_2_2_2_1 (capEnd (by decide)))

private lemma row_4_2_2_3_1 : certified 21193522173622134 20516741868907648 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 518 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_2_2_3 : certified 572797896584382 539914259708096 [37, 43] := branch (takeCase row_4_2_2_3_1 (capEnd (by decide)))

private lemma row_4_2_2 : certified 19227212802 17538794819 [31, 37, 43] := branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase row_4_2_2_3 (capEnd (by decide)))))

private lemma row_4_2_3_1_1 : certified 639554779432926 618512546346240 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_2_3_1 : certified 17285264308998 16276645956480 [37, 43] := branch (takeCase row_4_2_3_1_1 (capEnd (by decide)))

private lemma row_4_2_3_2_1 : certified 19826198162420706 19193217453806760 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_2_3_2 : certified 535843193578938 505084669837020 [37, 43] := branch (takeCase row_4_2_3_2_1 (capEnd (by decide)))

private lemma row_4_2_3 : certified 557589171258 508645186140 [31, 37, 43] := branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (capEnd (by decide))))

private lemma row_4_2_4_1_1 : certified 18547088603554854 17936888329889984 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 47053576078220727 (by decide)) (Or.inl (quick 14 (by decide))))⟩) (capEnd (by decide)))

private lemma row_4_2_4_1 : certified 501272664960942 472023377102368 [37, 43] := branch (takeCase row_4_2_4_1_1 (capEnd (by decide)))

private lemma row_4_2_4 : certified 16170085966482 14750730534449 [31, 37, 43] := branch (takeCase row_4_2_4_1 (capEnd (by decide)))

private lemma row_4_2 : certified 22862322 20136389 [29, 31, 37, 43] := branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (capEnd (by decide))))))

private lemma row_4_3_1_1_1 : certified 17490796583778 16896564172800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 31561296198667 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 810655724427169 (by decide))))⟩) (capEnd (by decide))))

private lemma row_4_3_1_1_2 : certified 647159473599786 625617520819200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_3_1_1 : certified 472724231994 444646425600 [37, 43] := branch (takeCase row_4_3_1_1_1 (takeCase row_4_3_1_1_2 (capEnd (by decide))))

private lemma row_4_3_1_2_1 : certified 542214694097118 524321506987200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 724356839105557 (by decide))))⟩) (capEnd (by decide)))

private lemma row_4_3_1_2_2 : certified 20061943681593366 19413693692920800 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_3_1_2 : certified 14654451191814 13797934394400 [37, 43] := branch (takeCase row_4_3_1_2_1 (takeCase row_4_3_1_2_2 (capEnd (by decide))))

private lemma row_4_3_1_3_1 : certified 16808655517010658 16254494734233600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_3_1_3 : certified 454287986946234 427749861427200 [37, 43] := branch (takeCase row_4_3_1_3_1 (capEnd (by decide)))

private lemma row_4_3_1 : certified 15249168774 13895200800 [31, 37, 43] := branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase row_4_3_1_3 (capEnd (by decide)))))

private lemma row_4_3_2_1_1 : certified 507233100929562 490563579816960 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 617244894458221 (by decide)) (quick 6 (by decide)) (Or.inl (quick 617244894458221 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 10708067935246421 (by decide))))⟩) (capEnd (by decide))))

private lemma row_4_3_2_1_2 : certified 18767624734393794 18163762021117440 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_3_2_1 : certified 13709002727826 12909567889920 [37, 43] := branch (takeCase row_4_3_2_1_1 (takeCase row_4_3_2_1_2 (capEnd (by decide))))

private lemma row_4_3_2_2_1 : certified 15724226128816422 15222801086195040 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 18177617847595993 (by decide))))⟩) (capEnd (by decide)))

private lemma row_4_3_2_2 : certified 424979084562606 400600028584080 [37, 43] := branch (takeCase row_4_3_2_2_1 (capEnd (by decide)))

private lemma row_4_3_2 : certified 442225894446 403423996560 [31, 37, 43] := branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (capEnd (by decide))))

private lemma row_4_3_3_1_1 : certified 14709759926957298 14226907033497600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 33233349150814387 (by decide))))⟩) (capEnd (by decide)))

private lemma row_4_3_3_1 : certified 397561079106954 374392290355200 [37, 43] := branch (takeCase row_4_3_3_1_1 (capEnd (by decide)))

private lemma row_4_3_3 : certified 12824550938934 11699759073600 [31, 37, 43] := branch (takeCase row_4_3_3_1 (capEnd (by decide)))

private lemma row_4_3 : certified 525833406 463173360 [29, 31, 37, 43] := branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (capEnd (by decide)))))

private lemma row_4_4_1_1_1 : certified 402288321426894 388622304320640 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 372731705897743 (by decide)) (quick 6 (by decide)) (Or.inl (quick 372731705897743 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 10869771858567623 (by decide))))⟩) (capEnd (by decide))))

private lemma row_4_4_1_1_2 : certified 14884667892795078 14389252162608960 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_4_1_1 : certified 10872657335862 10226902745280 [37, 43] := branch (takeCase row_4_4_1_1_1 (takeCase row_4_4_1_1_2 (capEnd (by decide))))

private lemma row_4_4_1_2_1 : certified 12470937964233714 12059435880949860 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 14320029861259219 (by decide))))⟩) (capEnd (by decide)))

private lemma row_4_4_1_2 : certified 337052377411722 317353575814470 [37, 43] := branch (takeCase row_4_4_1_2_1 (capEnd (by decide)))

private lemma row_4_4_1 : certified 350730881802 319590710790 [31, 37, 43] := branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (capEnd (by decide))))

private lemma row_4_4_2_1_1 : certified 11666361321379926 11283000902109248 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 80581024393914633 (by decide)) (quick 80581024393914633 (by decide)) (quick 80581024393914633 (by decide)) (Or.inl (quick 80581024393914633 (by decide))))⟩) (capEnd (by decide)))

private lemma row_4_4_2_1 : certified 315307062739998 296921076371296 [37, 43] := branch (takeCase row_4_4_2_1_1 (capEnd (by decide)))

private lemma row_4_4_2 : certified 10171195572258 9278783636603 [31, 37, 43] := branch (takeCase row_4_4_2_1 (capEnd (by decide)))

private lemma row_4_4 : certified 12094168338 10653023693 [29, 31, 37, 43] := branch (takeCase row_4_4_1 (takeCase row_4_4_2 (capEnd (by decide))))

private lemma row_4_5_1_1_1 : certified 9252631392818562 8938314327720960 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_4_5_1_1 : certified 250071118724826 235218798097920 [37, 43] := branch (takeCase row_4_5_1_1_1 (capEnd (by decide)))

private lemma row_4_5_1 : certified 8066810281446 7350587440560 [31, 37, 43] := branch (takeCase row_4_5_1_1 (capEnd (by decide)))

private lemma row_4_5 : certified 278165871774 245019581352 [29, 31, 37, 43] := branch (takeCase row_4_5_1 (capEnd (by decide)))

private lemma row_4 : certified 43218 36413 [23, 29, 31, 37, 43] := branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (capEnd (by decide)))))))

private lemma row_5_1_1_1_1 : certified 231447213774 223173550080 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 28638 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (capEnd (by decide))))))

private lemma row_5_1_1_1_2 : certified 8563546909638 8263294341120 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 5418 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 5418 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 200466 (by decide))⟩) (capEnd (by decide)))))

private lemma row_5_1_1_1_3 : certified 316851235656606 305747763609600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (capEnd (by decide))))

private lemma row_5_1_1_1_4 : certified 11723495719294422 11312673126543360 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_1_1_1 : certified 6255330102 5872988160 [37, 43] := branch (takeCase row_5_1_1_1_1 (takeCase row_5_1_1_1_2 (takeCase row_5_1_1_1_3 (takeCase row_5_1_1_1_4 (capEnd (by decide))))))

private lemma row_5_1_1_2_1 : certified 7174863626994 6925354225920 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 28638 (by decide))⟩) (capEnd (by decide)))))

private lemma row_5_1_1_2_2 : certified 265469954198778 256420352522880 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 5418 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 5418 (by decide))⟩) (capEnd (by decide))))

private lemma row_5_1_1_2_3 : certified 9822388305354786 9487735289510400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_1_1_2 : certified 193915233162 182246163840 [37, 43] := branch (takeCase row_5_1_1_2_1 (takeCase row_5_1_1_2_2 (takeCase row_5_1_1_2_3 (capEnd (by decide)))))

private lemma row_5_1_1_3_1 : certified 222420772436814 214692955176960 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 28638 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 28638 (by decide))⟩) (capEnd (by decide))))

private lemma row_5_1_1_3_2 : certified 8229568580162118 7949289156157440 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 200466 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_1_1_3 : certified 6011372228022 5649814609920 [37, 43] := branch (takeCase row_5_1_1_3_1 (takeCase row_5_1_1_3_2 (capEnd (by decide))))

private lemma row_5_1_1_4_1 : certified 6895043945541234 6655488584659200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_1_1_4 : certified 186352539068682 175144436438400 [37, 43] := branch (takeCase row_5_1_1_4_1 (capEnd (by decide)))

private lemma row_5_1_1 : certified 201784842 183530880 [31, 37, 43] := branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase row_5_1_1_4 (capEnd (by decide))))))

private lemma row_5_1_2_1_1 : certified 6711969199446 6479472070656 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 28638 (by decide))⟩) (capEnd (by decide)))))

private lemma row_5_1_2_1_2 : certified 248342860379502 239910979037184 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 5418 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 5418 (by decide))⟩) (capEnd (by decide))))

private lemma row_5_1_2_1_3 : certified 9188685834041574 8876876736798720 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_1_2_1 : certified 181404572958 170512422912 [37, 43] := branch (takeCase row_5_1_2_1_1 (takeCase row_5_1_2_1_2 (takeCase row_5_1_2_1_3 (capEnd (by decide)))))

private lemma row_5_1_2_2_1 : certified 208071045182826 201066117692544 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (capEnd (by decide))))

private lemma row_5_1_2_2_2 : certified 7698628671764562 7444737568247616 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 5418 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_1_2_2 : certified 5623541761698 5291213623488 [37, 43] := branch (takeCase row_5_1_2_2_1 (takeCase row_5_1_2_2_2 (capEnd (by decide))))

private lemma row_5_1_2_3_1 : certified 6450202400667606 6233252131971072 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 28638 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_1_2_3 : certified 174329794612638 164032950841344 [37, 43] := branch (takeCase row_5_1_2_3_1 (capEnd (by decide)))

private lemma row_5_1_2 : certified 5851760418 5328513216 [31, 37, 43] := branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase row_5_1_2_3 (capEnd (by decide)))))

private lemma row_5_1_3_1_1 : certified 194647106783934 187912129167360 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (capEnd (by decide))))

private lemma row_5_1_3_1_2 : certified 7201942951005558 6957693835223040 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 5418 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_1_3_1 : certified 5260732615782 4945056030720 [37, 43] := branch (takeCase row_5_1_3_1_1 (takeCase row_5_1_3_1_2 (capEnd (by decide))))

private lemma row_5_1_3_2_1 : certified 6034060310301954 5831148258224640 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_1_3_2 : certified 163082711089242 153451269953280 [37, 43] := branch (takeCase row_5_1_3_2_1 (capEnd (by decide)))

private lemma row_5_1_3 : certified 169701052122 154533000960 [31, 37, 43] := branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (capEnd (by decide))))

private lemma row_5_1_4_1_1 : certified 5644766096734086 5449459184971776 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_1_4_1 : certified 152561245857678 143406820657152 [37, 43] := branch (takeCase row_5_1_4_1_1 (capEnd (by decide)))

private lemma row_5_1_4 : certified 4921330511538 4481463145536 [31, 37, 43] := branch (takeCase row_5_1_4_1 (capEnd (by decide)))

private lemma row_5_1 : certified 6958098 6117696 [29, 31, 37, 43] := branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (capEnd (by decide))))))

private lemma row_5_2_1_1_1 : certified 5323285916802 5142290549760 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 5418 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 5418 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 200466 (by decide))⟩) (capEnd (by decide)))))

private lemma row_5_2_1_1_2 : certified 196961578921674 190400073776640 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 37926 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 37926 (by decide))⟩) (capEnd (by decide))))

private lemma row_5_2_1_1_3 : certified 7287578420101938 7044938053171200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 5418 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_2_1_1 : certified 143872592346 135323435520 [37, 43] := branch (takeCase row_5_2_1_1_1 (takeCase row_5_2_1_1_2 (takeCase row_5_2_1_1_3 (capEnd (by decide)))))

private lemma row_5_2_1_2_1 : certified 165021863420862 159571703622240 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 5418 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 5418 (by decide))⟩) (capEnd (by decide))))

private lemma row_5_2_1_2_2 : certified 6105808946571894 5908352289381360 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 37926 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_2_1_2 : certified 4460050362726 4199255358480 [37, 43] := branch (takeCase row_5_2_1_2_1 (takeCase row_5_2_1_2_2 (capEnd (by decide))))

private lemma row_5_2_1_3_1 : certified 5115677766046722 4946883508869120 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 200466 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_2_1_3 : certified 138261561244506 130181144970240 [37, 43] := branch (takeCase row_5_2_1_3_1 (capEnd (by decide)))

private lemma row_5_2_1 : certified 4641051366 4228857360 [31, 37, 43] := branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (capEnd (by decide)))))

private lemma row_5_2_2_1_1 : certified 154375291587258 149297835628032 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 1806 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 5418 (by decide))⟩) (capEnd (by decide))))

private lemma row_5_2_2_1_2 : certified 5711885788728546 5527948808648448 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 37926 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_2_2_1 : certified 4172305178034 3928890411264 [37, 43] := branch (takeCase row_5_2_2_1_1 (takeCase row_5_2_2_1_2 (capEnd (by decide))))

private lemma row_5_2_2_2_1 : certified 4785634039204998 4632898461832368 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 5418 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_2_2_2 : certified 129341460519054 121918380574536 [37, 43] := branch (takeCase row_5_2_2_2_1 (capEnd (by decide)))

private lemma row_5_2_2 : certified 134590489614 122777825352 [31, 37, 43] := branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (capEnd (by decide))))

private lemma row_5_2_3_1_1 : certified 4476883456030482 4329808642897920 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 5418 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_2_3_1 : certified 120996850162986 113942332707840 [37, 43] := branch (takeCase row_5_2_3_1_1 (capEnd (by decide)))

private lemma row_5_2_3 : certified 3903124198806 3560697897120 [31, 37, 43] := branch (takeCase row_5_2_3_1 (capEnd (by decide)))

private lemma row_5_2 : certified 160036254 140961912 [29, 31, 37, 43] := branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (capEnd (by decide)))))

private lemma row_5_3_1_1_1 : certified 122435576086446 118281981542400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (capEnd (by decide))))

private lemma row_5_3_1_1_2 : certified 4530116315198502 4379546000793600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 5418 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_3_1_1 : certified 3309069623958 3112683724800 [37, 43] := branch (takeCase row_5_3_1_1_1 (takeCase row_5_3_1_1_2 (capEnd (by decide))))

private lemma row_5_3_1_2_1 : certified 3795502858679826 3670437739737600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_3_1_2 : certified 102581158342698 96590466835200 [37, 43] := branch (takeCase row_5_3_1_2_1 (capEnd (by decide)))

private lemma row_5_3_1 : certified 106744181418 97271366400 [31, 37, 43] := branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (capEnd (by decide))))

private lemma row_5_3_2_1_1 : certified 3550631706506934 3434120197447680 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_3_2_1 : certified 95963019094782 90371584143360 [37, 43] := branch (takeCase row_5_3_2_1_1 (capEnd (by decide)))

private lemma row_5_3_2 : certified 3095581261122 2824112004480 [31, 37, 43] := branch (takeCase row_5_3_2_1 (capEnd (by decide)))

private lemma row_5_3 : certified 3680833842 3242378880 [29, 31, 37, 43] := branch (takeCase row_5_3_1 (takeCase row_5_3_2 (capEnd (by decide))))

private lemma row_5_4_1_1_1 : certified 2816018249988258 2720494874373120 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 774 (by decide))⟩) (capEnd (by decide)))

private lemma row_5_4_1_1 : certified 76108601351034 71591970378240 [37, 43] := branch (takeCase row_5_4_1_1_1 (capEnd (by decide)))

private lemma row_5_4_1 : certified 2455116172614 2237249074320 [31, 37, 43] := branch (takeCase row_5_4_1_1 (capEnd (by decide)))

private lemma row_5_4 : certified 84659178366 74574969144 [29, 31, 37, 43] := branch (takeCase row_5_4_1 (capEnd (by decide)))

private lemma row_5 : certified 302526 254904 [23, 29, 31, 37, 43] := branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (capEnd (by decide))))))

private lemma row_6_1_1_1_1 : certified 1620130496418 1562226232320 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 522 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 522 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 19314 (by decide))⟩) (capEnd (by decide)))))

private lemma row_6_1_1_1_2 : certified 59944828367466 57843481812480 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 3654 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 3654 (by decide))⟩) (capEnd (by decide))))

private lemma row_6_1_1_1_3 : certified 2217958649596242 2140249938278400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 522 (by decide))⟩) (capEnd (by decide)))

private lemma row_6_1_1_1 : certified 43787310714 41111216640 [37, 43] := branch (takeCase row_6_1_1_1_1 (takeCase row_6_1_1_1_2 (takeCase row_6_1_1_1_3 (capEnd (by decide)))))

private lemma row_6_1_1_2_1 : certified 50224045388958 48477832771680 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 522 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 522 (by decide))⟩) (capEnd (by decide))))

private lemma row_6_1_1_2_2 : certified 1858289679391446 1794955544993520 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 3654 (by decide))⟩) (capEnd (by decide)))

private lemma row_6_1_1_2 : certified 1357406632134 1275732441360 [37, 43] := branch (takeCase row_6_1_1_2_1 (takeCase row_6_1_1_2_2 (capEnd (by decide))))

private lemma row_6_1_1_3_1 : certified 1556945407057698 1502861635491840 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 19314 (by decide))⟩) (capEnd (by decide)))

private lemma row_6_1_1_3 : certified 42079605596154 39548990407680 [37, 43] := branch (takeCase row_6_1_1_3_1 (capEnd (by decide)))

private lemma row_6_1_1 : certified 1412493894 1284725520 [31, 37, 43] := branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (capEnd (by decide)))))

private lemma row_6_1_2_1_1 : certified 46983784396122 45356634945024 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 174 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 522 (by decide))⟩) (capEnd (by decide))))

private lemma row_6_1_2_1_2 : certified 1738400022656514 1679389088622336 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 3654 (by decide))⟩) (capEnd (by decide)))

private lemma row_6_1_2_1 : certified 1269832010706 1193595656448 [37, 43] := branch (takeCase row_6_1_2_1_1 (takeCase row_6_1_2_1_2 (capEnd (by decide))))

private lemma row_6_1_2_2_1 : certified 1456497316279782 1407473078137776 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 522 (by decide))⟩) (capEnd (by decide)))

private lemma row_6_1_2_2 : certified 39364792331886 37038765214152 [37, 43] := branch (takeCase row_6_1_2_2_1 (capEnd (by decide)))

private lemma row_6_1_2 : certified 40962322926 37299864264 [31, 37, 43] := branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (capEnd (by decide))))

private lemma row_6_1_3_1_1 : certified 1362529747487538 1315394487613440 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 522 (by decide))⟩) (capEnd (by decide)))

private lemma row_6_1_3_1 : certified 36825128310474 34615644410880 [37, 43] := branch (takeCase row_6_1_3_1_1 (capEnd (by decide)))

private lemma row_6_1_3 : certified 1187907364854 1081738887840 [31, 37, 43] := branch (takeCase row_6_1_3_1 (capEnd (by decide)))

private lemma row_6_1 : certified 48706686 42824184 [29, 31, 37, 43] := branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (capEnd (by decide)))))

private lemma row_6_2_1_1_1 : certified 37263001417614 35996296103040 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 1218 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 3654 (by decide))⟩) (capEnd (by decide))))

private lemma row_6_2_1_1_2 : certified 1378731052451718 1332810226762560 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 25578 (by decide))⟩) (capEnd (by decide)))

private lemma row_6_2_1_1 : certified 1007108146422 947270950080 [37, 43] := branch (takeCase row_6_2_1_1_1 (takeCase row_6_2_1_1_2 (capEnd (by decide))))

private lemma row_6_2_1_2_1 : certified 1155153043946034 1117010063447460 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 3654 (by decide))⟩) (capEnd (by decide)))

private lemma row_6_2_1_2 : certified 31220352539082 29395001669670 [37, 43] := branch (takeCase row_6_2_1_2_1 (capEnd (by decide)))

private lemma row_6_2_1 : certified 32487359562 29602217190 [31, 37, 43] := branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (capEnd (by decide))))

private lemma row_6_2_2_1_1 : certified 1080627041110806 1045092463524928 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 406 (by decide))⟩) (capEnd (by decide)))

private lemma row_6_2_2_1 : certified 29206136246238 27502433250656 [37, 43] := branch (takeCase row_6_2_2_1_1 (capEnd (by decide)))

private lemma row_6_2_2 : certified 942133427298 859451039083 [31, 37, 43] := branch (takeCase row_6_2_2_1 (capEnd (by decide)))

private lemma row_6_2 : certified 1120253778 986740573 [29, 31, 37, 43] := branch (takeCase row_6_2_1 (takeCase row_6_2_2 (capEnd (by decide))))

private lemma row_6_3_1_1_1 : certified 857049032605122 827979903129600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 522 (by decide))⟩) (capEnd (by decide)))

private lemma row_6_3_1_1 : certified 23163487367706 21788944819200 [37, 43] := branch (takeCase row_6_3_1_1_1 (capEnd (by decide)))

private lemma row_6_3_1 : certified 747209269926 680904525600 [31, 37, 43] := branch (takeCase row_6_3_1_1 (capEnd (by decide)))

private lemma row_6_3 : certified 25765836894 22696817520 [29, 31, 37, 43] := branch (takeCase row_6_3_1 (capEnd (by decide)))

private lemma row_6_4_1_1_1 : certified 19712127749917806 19043602864740480 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 174 (by decide))⟩) (capEnd (by decide)))

private lemma row_6_4_1_1 : certified 532760209457238 501147443808960 [37, 43] := branch (takeCase row_6_4_1_1_1 (capEnd (by decide)))

private lemma row_6_4_1 : certified 17185813208298 15660857619030 [31, 37, 43] := branch (takeCase row_6_4_1_1 (capEnd (by decide)))

private lemma row_6_4 : certified 592614248562 522028587301 [29, 31, 37, 43] := branch (takeCase row_6_4_1 (capEnd (by decide)))

private lemma row_6 : certified 2117682 1784341 [23, 29, 31, 37, 43] := branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (capEnd (by decide))))))

private lemma row_7_1_1_1_1 : certified 11340913474926 10935595008000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 17704932099901 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 355098017905207 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))))

private lemma row_7_1_1_1_2 : certified 419613798572262 404904794112000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_7_1_1_1_3 : certified 15525710547173694 14981765160960000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 23819711012765829 (by decide))))⟩) (capEnd (by decide)))

private lemma row_7_1_1_1 : certified 306511174998 287778816000 [37, 43] := branch (takeCase row_7_1_1_1_1 (takeCase row_7_1_1_1_2 (takeCase row_7_1_1_1_3 (capEnd (by decide)))))

private lemma row_7_1_1_2_1 : certified 351568317722706 339345182592000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 47458960276771 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 22263726024472297 (by decide))))⟩) (capEnd (by decide))))

private lemma row_7_1_1_2_2 : certified 13008027755740122 12564701892288000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_7_1_1_2 : certified 9501846424938 8930136384000 [37, 43] := branch (takeCase row_7_1_1_2_1 (takeCase row_7_1_1_2_2 (capEnd (by decide))))

private lemma row_7_1_1_3_1 : certified 10898617849403886 10520042397696000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))

private lemma row_7_1_1_3 : certified 294557239173078 276843220992000 [37, 43] := branch (takeCase row_7_1_1_3_1 (capEnd (by decide)))

private lemma row_7_1_1 : certified 9887457258 8993088000 [31, 37, 43] := branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase row_7_1_1_3 (capEnd (by decide)))))

private lemma row_7_1_2_1_1 : certified 328886490772854 317496775065600 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 93825047210123 (by decide)) (quick 6 (by decide)) (Or.inl (quick 93825047210123 (by decide))))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 12936540567690083 (by decide))))⟩) (capEnd (by decide))))

private lemma row_7_1_2_1_2 : certified 12168800158595598 11755735855718400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_7_1_2_1 : certified 8888824074942 8355178291200 [37, 43] := branch (takeCase row_7_1_2_1_1 (takeCase row_7_1_2_1_2 (capEnd (by decide))))

private lemma row_7_1_2_2_1 : certified 10195481213958474 9852321801254400 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 16889325050932799 (by decide))))⟩) (capEnd (by decide)))

private lemma row_7_1_2_2 : certified 275553546323202 259271626348800 [37, 43] := branch (takeCase row_7_1_2_2_1 (capEnd (by decide)))

private lemma row_7_1_2 : certified 286736260482 261099321600 [31, 37, 43] := branch (takeCase row_7_1_2_1 (takeCase row_7_1_2_2 (capEnd (by decide))))

private lemma row_7_1_3_1_1 : certified 9537708232412766 9207770996736000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 16946110345752661 (by decide))))⟩) (capEnd (by decide)))

private lemma row_7_1_3_1 : certified 257775898173318 242309763072000 [37, 43] := branch (takeCase row_7_1_3_1_1 (capEnd (by decide)))

private lemma row_7_1_3 : certified 8315351553978 7572180096000 [31, 37, 43] := branch (takeCase row_7_1_3_1 (capEnd (by decide)))

private lemma row_7_1 : certified 340946802 299769600 [29, 31, 37, 43] := branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (capEnd (by decide)))))

private lemma row_7_2_1_1_1 : certified 260841009923298 251974334976000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide))))

private lemma row_7_2_1_1_2 : certified 9651117367162026 9329681297664000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 882 (by decide))⟩) (capEnd (by decide)))

private lemma row_7_2_1_1 : certified 7049757024954 6630903552000 [37, 43] := branch (takeCase row_7_2_1_1_1 (takeCase row_7_2_1_1_2 (capEnd (by decide))))

private lemma row_7_2_1_2_1 : certified 8086071307622238 7819078582224000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_7_2_1_2 : certified 218542467773574 205765225848000 [37, 43] := branch (takeCase row_7_2_1_2_1 (capEnd (by decide)))

private lemma row_7_2_1 : certified 227411516934 207215736000 [31, 37, 43] := branch (takeCase row_7_2_1_1 (takeCase row_7_2_1_2 (capEnd (by decide))))

private lemma row_7_2_2_1_1 : certified 7564389287775642 7315654858803200 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 14 (by decide)) (quick 14 (by decide)) (quick 11166002384660969 (by decide)) (Or.inl (quick 14 (by decide))))⟩) (capEnd (by decide)))

private lemma row_7_2_2_1 : certified 204442953723666 192517233126400 [37, 43] := branch (takeCase row_7_2_2_1_1 (capEnd (by decide)))

private lemma row_7_2_2 : certified 6594933991086 6016163535200 [31, 37, 43] := branch (takeCase row_7_2_2_1 (capEnd (by decide)))

private lemma row_7_2 : certified 7841776446 6907191200 [29, 31, 37, 43] := branch (takeCase row_7_2_1 (takeCase row_7_2_2 (capEnd (by decide))))

private lemma row_7_3_1_1_1 : certified 5999343228235854 5795865354240000 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 7931544040834669 (by decide))))⟩) (capEnd (by decide)))

private lemma row_7_3_1_1 : certified 162144411573942 152522772480000 [37, 43] := branch (takeCase row_7_3_1_1_1 (capEnd (by decide)))

private lemma row_7_3_1 : certified 5230464889482 4766336640000 [31, 37, 43] := branch (takeCase row_7_3_1_1 (capEnd (by decide)))

private lemma row_7_3 : certified 180360858258 158877888000 [29, 31, 37, 43] := branch (takeCase row_7_3_1 (capEnd (by decide)))

private lemma row_7 : certified 14823774 12490400 [23, 29, 31, 37, 43] := branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (capEnd (by decide)))))

private lemma row_8_1_1_1_1 : certified 79386394324482 76549176437760 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide))))

private lemma row_8_1_1_1_2 : certified 2937296590005834 2834333980208640 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))

private lemma row_8_1_1_1 : certified 2145578224986 2014452011520 [37, 43] := branch (takeCase row_8_1_1_1_1 (takeCase row_8_1_1_1_2 (capEnd (by decide))))

private lemma row_8_1_1_2_1 : certified 2460978224058942 2375416631334240 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))

private lemma row_8_1_1_2 : certified 66512924974566 62510963982480 [37, 43] := branch (takeCase row_8_1_1_2_1 (capEnd (by decide)))

private lemma row_8_1_1 : certified 69212200806 62951625360 [31, 37, 43] := branch (takeCase row_8_1_1_1 (takeCase row_8_1_1_2 (capEnd (by decide))))

private lemma row_8_1_2_1_1 : certified 2302205435409978 2222477755909632 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 666 (by decide))⟩) (capEnd (by decide)))

private lemma row_8_1_2_1 : certified 62221768524594 58486256734464 [37, 43] := branch (takeCase row_8_1_2_1_1 (capEnd (by decide)))

private lemma row_8_1_2 : certified 2007153823374 1827695522952 [31, 37, 43] := branch (takeCase row_8_1_2_1 (capEnd (by decide)))

private lemma row_8_1 : certified 2386627614 2098387512 [29, 31, 37, 43] := branch (takeCase row_8_1_1 (takeCase row_8_1_2 (capEnd (by decide))))

private lemma row_8_2_1_1_1 : certified 1825887069463086 1763820607086720 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 4662 (by decide))⟩) (capEnd (by decide)))

private lemma row_8_2_1_1 : certified 49348299174678 46416331765440 [37, 43] := branch (takeCase row_8_2_1_1_1 (capEnd (by decide)))

private lemma row_8_2_1 : certified 1591880618538 1450510367670 [31, 37, 43] := branch (takeCase row_8_2_1_1 (capEnd (by decide)))

private lemma row_8_2 : certified 54892435122 48350345589 [29, 31, 37, 43] := branch (takeCase row_8_2_1 (capEnd (by decide)))

private lemma row_8 : certified 103766418 87432813 [23, 29, 31, 37, 43] := branch (takeCase row_8_1 (takeCase row_8_2 (capEnd (by decide))))

private lemma row_9_1_1_1_1 : certified 555704760271374 535844246446080 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 299738402709709 (by decide))))⟩) (capEnd (by decide)))

private lemma row_9_1_1_1_2 : certified 20561076130040838 19840338282885120 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 126 (by decide))⟩) (capEnd (by decide)))

private lemma row_9_1_1_1 : certified 15019047574902 14101164380160 [37, 43] := branch (takeCase row_9_1_1_1_1 (takeCase row_9_1_1_1_2 (capEnd (by decide))))

private lemma row_9_1_1_2_1 : certified 17226847568412594 16627916772529920 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 8102429565667219 (by decide))))⟩) (capEnd (by decide)))

private lemma row_9_1_1_2 : certified 465590474821962 437576757171840 [37, 43] := branch (takeCase row_9_1_1_2_1 (capEnd (by decide)))

private lemma row_9_1_1 : certified 484485405642 440661386880 [31, 37, 43] := branch (takeCase row_9_1_1_1 (takeCase row_9_1_1_2 (capEnd (by decide))))

private lemma row_9_1_2_1_1 : certified 16115438047869846 15557344621817856 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 6 (by decide)) (quick 65618976159097211 (by decide)) (quick 6 (by decide)) (Or.inl (quick 65618976159097211 (by decide))))⟩) (capEnd (by decide)))

private lemma row_9_1_2_1 : certified 435552379672158 409403805837312 [37, 43] := branch (takeCase row_9_1_2_1_1 (capEnd (by decide)))

private lemma row_9_1_2 : certified 14050076763618 12793868932416 [31, 37, 43] := branch (takeCase row_9_1_2_1 (capEnd (by decide)))

private lemma row_9_1 : certified 16706393298 14688712896 [29, 31, 37, 43] := branch (takeCase row_9_1_1 (takeCase row_9_1_2 (capEnd (by decide))))

private lemma row_9_2_1_1_1 : certified 12781209486241602 12346744511861760 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (huge 42 (by decide))⟩) (capEnd (by decide)))

private lemma row_9_2_1_1 : certified 345438094222746 324914329259520 [37, 43] := branch (takeCase row_9_2_1_1_1 (capEnd (by decide)))

private lemma row_9_2_1 : certified 11143164329766 10153572789360 [31, 37, 43] := branch (takeCase row_9_2_1_1 (capEnd (by decide)))

private lemma row_9_2 : certified 384247045854 338452426312 [29, 31, 37, 43] := branch (takeCase row_9_2_1 (capEnd (by decide)))

private lemma row_9 : certified 726364926 612029704 [23, 29, 31, 37, 43] := branch (takeCase row_9_1 (takeCase row_9_2 (capEnd (by decide))))

private lemma row_10_1_1_1_1 : certified 3889933321899618 3750909736504320 [43] := branch (takeCase (fun _ => ⟨by decide, Or.inr (holes (by decide) (quick 18 (by decide)) (quick 18 (by decide)) (quick 18 (by decide)) (Or.inl (quick 1836432862034827 (by decide))))⟩) (capEnd (by decide)))

private lemma row_10_1_1_1 : certified 105133333024314 98708150960640 [37, 43] := branch (takeCase row_10_1_1_1_1 (capEnd (by decide)))

private lemma row_10_1_1 : certified 3391397839494 3084629717520 [31, 37, 43] := branch (takeCase row_10_1_1_1 (capEnd (by decide)))

private lemma row_10_1 : certified 116944753086 102820990584 [29, 31, 37, 43] := branch (takeCase row_10_1_1 (capEnd (by decide)))

private lemma row_10 : certified 5084554482 4284207941 [23, 29, 31, 37, 43] := branch (takeCase row_10_1 (capEnd (by decide)))

private lemma row : certified 18 13 [7, 23, 29, 31, 37, 43] := branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (capEnd (by decide))))))))))))
private def start : Finset ℕ := {1,3,7,9,21,23,29}
private lemma initial : band start 19 := by
  intro i lo hi
  change i+19 ≤ 93 at hi
  have u : i ≤ 74 := by omega
  interval_cases i
  · exact ⟨{3,7,9},by decide,by decide⟩
  · exact ⟨{1,3,7,9},by decide,by decide⟩
  · exact ⟨{21},by decide,by decide⟩
  · exact ⟨{1,21},by decide,by decide⟩
  · exact ⟨{23},by decide,by decide⟩
  · exact ⟨{1,23},by decide,by decide⟩
  · exact ⟨{1,3,21},by decide,by decide⟩
  · exact ⟨{3,23},by decide,by decide⟩
  · exact ⟨{1,3,23},by decide,by decide⟩
  · exact ⟨{7,21},by decide,by decide⟩
  · exact ⟨{29},by decide,by decide⟩
  · exact ⟨{1,29},by decide,by decide⟩
  · exact ⟨{1,7,23},by decide,by decide⟩
  · exact ⟨{3,29},by decide,by decide⟩
  · exact ⟨{1,3,29},by decide,by decide⟩
  · exact ⟨{1,3,7,23},by decide,by decide⟩
  · exact ⟨{3,9,23},by decide,by decide⟩
  · exact ⟨{7,29},by decide,by decide⟩
  · exact ⟨{1,7,29},by decide,by decide⟩
  · exact ⟨{9,29},by decide,by decide⟩
  · exact ⟨{1,9,29},by decide,by decide⟩
  · exact ⟨{1,3,7,29},by decide,by decide⟩
  · exact ⟨{3,9,29},by decide,by decide⟩
  · exact ⟨{1,3,9,29},by decide,by decide⟩
  · exact ⟨{1,3,7,9,23},by decide,by decide⟩
  · exact ⟨{21,23},by decide,by decide⟩
  · exact ⟨{1,21,23},by decide,by decide⟩
  · exact ⟨{1,7,9,29},by decide,by decide⟩
  · exact ⟨{3,21,23},by decide,by decide⟩
  · exact ⟨{1,3,21,23},by decide,by decide⟩
  · exact ⟨{1,3,7,9,29},by decide,by decide⟩
  · exact ⟨{21,29},by decide,by decide⟩
  · exact ⟨{1,21,29},by decide,by decide⟩
  · exact ⟨{23,29},by decide,by decide⟩
  · exact ⟨{1,23,29},by decide,by decide⟩
  · exact ⟨{1,3,21,29},by decide,by decide⟩
  · exact ⟨{3,23,29},by decide,by decide⟩
  · exact ⟨{1,3,23,29},by decide,by decide⟩
  · exact ⟨{7,21,29},by decide,by decide⟩
  · exact ⟨{1,7,21,29},by decide,by decide⟩
  · exact ⟨{7,23,29},by decide,by decide⟩
  · exact ⟨{1,7,23,29},by decide,by decide⟩
  · exact ⟨{9,23,29},by decide,by decide⟩
  · exact ⟨{1,9,23,29},by decide,by decide⟩
  · exact ⟨{1,3,7,23,29},by decide,by decide⟩
  · exact ⟨{3,9,23,29},by decide,by decide⟩
  · exact ⟨{1,3,9,23,29},by decide,by decide⟩
  · exact ⟨{7,9,21,29},by decide,by decide⟩
  · exact ⟨{1,7,9,21,29},by decide,by decide⟩
  · exact ⟨{7,9,23,29},by decide,by decide⟩
  · exact ⟨{1,7,9,23,29},by decide,by decide⟩
  · exact ⟨{1,3,7,9,21,29},by decide,by decide⟩
  · exact ⟨{3,7,9,23,29},by decide,by decide⟩
  · exact ⟨{1,3,7,9,23,29},by decide,by decide⟩
  · exact ⟨{21,23,29},by decide,by decide⟩
  · exact ⟨{1,21,23,29},by decide,by decide⟩

private def coinsK : List ℕ := [1, 3, 7, 9, 21, 23, 29, 31, 37, 43, 63, 69, 87, 93, 111, 129, 161, 203, 207, 217, 259, 261, 279, 301, 333, 387, 483, 609, 651, 667, 713, 777, 851, 899, 903, 989, 1073, 1147, 1247, 1333, 1449, 1591, 1827, 1953, 2001, 2139, 2331, 2553, 2697, 2709, 2967, 3219, 3441, 3741, 3999, 4669, 4773, 4991, 5957, 6003, 6293, 6417, 6923, 7511, 7659, 8029, 8091, 8729, 8901, 9331, 9657, 10323, 11137, 11223, 11997, 14007, 14319, 14973, 17871, 18879, 20677, 20769, 22533, 24087, 24679, 26187, 26381, 27993, 28681, 30659, 33263, 33411, 36593, 38657, 42021, 44919, 46139, 49321, 53613, 56637, 62031, 62307, 67599, 72261, 74037, 78561, 79143, 83979, 86043, 91977, 99789, 100233, 109779, 115971, 138417, 144739, 147963, 172753, 184667, 186093, 200767, 214613, 222111, 232841, 237429, 256151, 258129, 270599, 275931, 299367, 322973, 329337, 345247, 347913, 415251, 434217, 443889, 518259, 554001, 602301, 643839, 698523, 765049, 768453, 811797, 889111, 968919, 1035741, 1061197, 1134383, 1302651, 1430309, 1554777, 1662003, 1806903, 1931517, 2095569, 2295147, 2305359, 2435391, 2667333, 2906757, 3107223, 3183591, 3403149, 4290927, 5355343, 6223777, 6885441, 7428379, 7940681, 8001999, 9550773, 10012163, 10209447, 12872781, 16066029, 18671331, 22285137, 23822043, 30036489, 32897107, 48198087, 56013993, 66855411, 71466129, 90109467, 98691321, 230279749, 296073963, 690839247]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK : testChain 2072517741 29 19 1933861779 0 0 coinsK := by decide

set_option maxHeartbeats 1900000 in
private lemma special {p q a b E : ℕ} (P : p.Prime) (hp : 45 ≤ p) (pq : p+2≤q)
    (ha : 0<a) (ah : a≤6) (hb : 0<b) (pos : 0<E) (lo : E<19)
    (hole : E=2 ∨ E=5 ∨ E=6 ∨ E=14 ∨ E=15 ∨ E=18)
    (ab : 120206028978*(p^a*q^b)<116318552064*(geomSum p a*geomSum q b))
    (top : 120206028978*(p^a*q^b)<2*10^21)
    (eq : 120206028978*(p^a*q^b)+E=116318552064*(geomSum p a*geomSum q b)) : False := by
  have lh : p < 63 := by
    by_contra! hu
    have lim := Nat.mul_le_mul (geomRate (show 62+1≤p by omega) a) (geomRate (show 62+1≤q by omega) b)
    nlinarith only [ab,lim,Nat.zero_le (p^a*q^b)]
  have pp : p=47 ∨ p=53 ∨ p=59 ∨ p=61 := by
    have hs : ∀ i ∈ Finset.Icc 45 62, Nat.Prime i → i=47 ∨ i=53 ∨ i=59 ∨ i=61 := by decide
    exact hs p (Finset.mem_Icc.mpr ⟨hp,by omega⟩) P
  have hh : E=6 ∨ E=18 := by
    have dn : 6 ∣ 120206028978*(p^a*q^b) := dvd_mul_of_dvd_left (by decide) _
    have dv : 6 ∣ 120206028978*(p^a*q^b)+E := eq ▸ dvd_mul_of_dvd_left (by decide) _
    have de := (Nat.dvd_add_right dn).mp dv
    clear * - de hole
    omega
  have cases : noGap (120206028978*p^a) (116318552064*geomSum p a) 6 ∧ noGap (120206028978*p^a) (116318552064*geomSum p a) 18 := by
    clear * - pp ha ah
    rcases pp with rfl|rfl|rfl|rfl <;> interval_cases a
    · exact ⟨(quick 18 (by decide)),(quick 203196706463 (by decide))⟩
    · exact ⟨(quick 222 (by decide)),(quick 222 (by decide))⟩
    · exact ⟨(quick 18 (by decide)),(quick 85288427990847 (by decide))⟩
    · exact ⟨(quick 186 (by decide)),(quick 186 (by decide))⟩
    · exact ⟨(quick 4662 (by decide)),(quick 4662 (by decide))⟩
    · exact ⟨(quick 258 (by decide)),(quick 258 (by decide))⟩
    · exact ⟨(quick 18 (by decide)),(quick 326505949837 (by decide))⟩
    · exact ⟨(quick 42 (by decide)),(quick 42 (by decide))⟩
    · exact ⟨(quick 18 (by decide)),(quick 510184714538293 (by decide))⟩
    · exact ⟨(quick 58087638020095403 (by decide)),(quick 58087638020095403 (by decide))⟩
    · exact ⟨(quick 126 (by decide)),(quick 126 (by decide))⟩
    · exact ⟨(quick 174 (by decide)),(quick 174 (by decide))⟩
    · exact ⟨(quick 18 (by decide)),(quick 326160302979 (by decide))⟩
    · exact ⟨(quick 38020922897523 (by decide)),(quick 38020922897523 (by decide))⟩
    · exact ⟨(quick 18 (by decide)),(quick 578682049917819 (by decide))⟩
    · exact ⟨(quick 186176101508694507 (by decide)),(quick 186176101508694507 (by decide))⟩
    · exact ⟨(quick 126 (by decide)),(quick 126 (by decide))⟩
    · exact ⟨(quick 258 (by decide)),(quick 258 (by decide))⟩
    · exact ⟨(quick 186 (by decide)),(quick 186 (by decide))⟩
    · exact ⟨(quick 18 (by decide)),(quick 11493063954793 (by decide))⟩
    · exact ⟨(quick 186 (by decide)),(quick 186 (by decide))⟩
    · exact ⟨(quick 19268463182975307 (by decide)),(quick 19268463182975307 (by decide))⟩
    · exact ⟨(quick 3906 (by decide)),(quick 3906 (by decide))⟩
    · exact ⟨(quick 570482662249584159795 (by decide)),(quick 570482662249584159795 (by decide))⟩
  have pc : 0 < q^b := pow_pos (by omega) _
  rw [←mul_assoc] at top
  rw [←mul_assoc,←mul_assoc] at eq
  rcases hh with rfl|rfl
  · exact cases.1 _ _ pc (by rwa [one_mul]) eq
  · exact cases.2 _ _ pc (by rwa [one_mul]) eq

set_option maxHeartbeats 1300000 in
private lemma boxK (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 45 ≤ p) (hq : p+2 ≤ q)
    (c d e f g h a b : ℕ) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ha : 0 < a) (hb : 0 < b) :
    let n := 9*7^c*23^d*29^e*31^f*37^g*43^h*p^a*q^b
    n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False := by
  intro n top hw defi
  let N := 9*7^c*23^d*29^e*31^f*37^g*43^h
  let D := 13*geomSum 7 c*geomSum 23 d*geomSum 29 e*geomSum 31 f*geomSum 37 g*geomSum 43 h
  let m := p^a*q^b
  have em : n = 1*N*m := by unfold n N m; ring
  rw [em] at top hw defi
  have vl : 2072517741 ≤ 1*N := Nat.mul_le_mul_left 1 (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.le_self_pow hc.ne' 7)) (Nat.le_self_pow hd.ne' 23))
      (Nat.le_self_pow he.ne' 29)) (Nat.le_self_pow hf.ne' 31)) (Nat.le_self_pow hg.ne' 37)) (Nat.le_self_pow hh.ne' 43))
  have pm : p ≤ q^b := (show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
  have ml : 45^2 ≤ m := by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
  have ah : a ≤ 6 := by
    by_contra! high
    have low : 45^8 ≤ m := by
      rw [show 45^8=45^7*45 by decide]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
    exact (by decide : (10:ℕ)^21 ≤ 2072517741*45^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 45 ≤ x) : (1*N).Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (u : i < 45) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd l h; omega)).symm
    exact (sm (i:=1) (by decide) (by decide)).mul_left
      (((((((sm (i:=9) (by decide) (by decide)).mul_left ((sm (i:=7) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=29) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left
        ((sm (i:=37) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=43) (by decide) (by decide)).pow_left _))
  have sv : sig (1*N) = D := by
    have base : sig 9 = 13 := by decide
    rw [show 1*N = 9*7^c*23^d*29^e*31^f*37^g*43^h by unfold N;ring]
    unfold D
    rw [sig_mul (show Nat.Coprime (9*7^c*23^d*29^e*31^f*37^g) (43^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (9*7^c*23^d*29^e*31^f) (37^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (9*7^c*23^d*29^e) (31^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (9*7^c*23^d) (29^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (9*7^c) (23^d) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
      sig_mul (show Nat.Coprime (9) (7^c) by apply Nat.Coprime.pow_right; exact (by decide)),
      base,
      sigSum (by norm_num : Nat.Prime 7),
      sigSum (by norm_num : Nat.Prime 23),
      sigSum (by norm_num : Nat.Prime 29),
      sigSum (by norm_num : Nat.Prime 31),
      sigSum (by norm_num : Nat.Prime 37),
      sigSum (by norm_num : Nat.Prime 43)]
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
  have lim : 2*N*45^2 < 2*10^21 := lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top'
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
      rcases gap with ⟨hn,hdx⟩|gap
      · unfold m at val top'
        rw [hn,hdx] at val ab
        rw [hn] at top'
        exact False.elim (special P hp hq ha ah hb pos lo hole ab top' val)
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
  let M := 7^(c-1)*23^(d-1)*29^(e-1)*31^(f-1)*37^(g-1)*43^(h-1)*m
  have en : 1*N*m = 2072517741*M := by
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
    (bound_prod (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num : Nat.Prime 7) (by omega) _) (bound_pwr (by norm_num : Nat.Prime 23) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 29) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _))
      (bound_pwr (by norm_num : Nat.Prime 37) (by omega) _)) (bound_pwr (by norm_num : Nat.Prime 43) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 9 < x) : x.Coprime 9 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 9) h; omega)
  have co : (230279749*M).Coprime 9 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
  have rel : 2072517741*M = 230279749*M*9 := by ring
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
  closes [(3,2,true),(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false),(43,1,false)] 45 2 (10^21) := by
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
  have en : n = 9*7^e1*23^e2*29^e3*31^e4*37^e5*43^e6*p^a*q^b := by simp [n]; ring
  rw [en] at top hw hd
  exact boxK p q P Q hp hq e1 e2 e3 e4 e5 e6 a b he1 he2 he3 he4 he5 he6 ha hb top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := caseK
