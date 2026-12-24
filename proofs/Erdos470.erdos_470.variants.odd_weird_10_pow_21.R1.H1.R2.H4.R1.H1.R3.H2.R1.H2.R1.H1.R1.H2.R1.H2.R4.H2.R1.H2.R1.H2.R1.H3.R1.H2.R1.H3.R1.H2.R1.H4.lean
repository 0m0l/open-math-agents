import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
/-
Erdős 470, a case of Fang's bound (arXiv:2207.12906).
Astra 6.3 Medium, extending the team's maximal subset-sum band argument.
First grow the band by the smallest tail prime, so that a possible larger
prime can be included as well. For excess 30, size and abundance give
bounds on the smallest tail prime. A modular inverse certificate restricts
the product of the remaining two powers to at most three terms. Small
divisors or quadratic and quartic congruences exclude each term.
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

private def start : Finset ℕ := {1,3,5,13,15,19,23,31}
private lemma initial : band start 31 := by
  intro i lo hi
  change i+31 ≤ 110 at hi
  have u : i ≤ 79 := by omega
  interval_cases i
  · exact ⟨{31},by decide,by decide⟩
  · exact ⟨{1,31},by decide,by decide⟩
  · exact ⟨{1,13,19},by decide,by decide⟩
  · exact ⟨{3,31},by decide,by decide⟩
  · exact ⟨{1,3,31},by decide,by decide⟩
  · exact ⟨{5,31},by decide,by decide⟩
  · exact ⟨{1,5,31},by decide,by decide⟩
  · exact ⟨{15,23},by decide,by decide⟩
  · exact ⟨{1,15,23},by decide,by decide⟩
  · exact ⟨{1,3,5,31},by decide,by decide⟩
  · exact ⟨{3,15,23},by decide,by decide⟩
  · exact ⟨{19,23},by decide,by decide⟩
  · exact ⟨{1,19,23},by decide,by decide⟩
  · exact ⟨{13,31},by decide,by decide⟩
  · exact ⟨{1,13,31},by decide,by decide⟩
  · exact ⟨{15,31},by decide,by decide⟩
  · exact ⟨{1,15,31},by decide,by decide⟩
  · exact ⟨{1,3,13,31},by decide,by decide⟩
  · exact ⟨{3,15,31},by decide,by decide⟩
  · exact ⟨{19,31},by decide,by decide⟩
  · exact ⟨{1,19,31},by decide,by decide⟩
  · exact ⟨{1,5,15,31},by decide,by decide⟩
  · exact ⟨{3,19,31},by decide,by decide⟩
  · exact ⟨{23,31},by decide,by decide⟩
  · exact ⟨{1,23,31},by decide,by decide⟩
  · exact ⟨{1,5,19,31},by decide,by decide⟩
  · exact ⟨{3,23,31},by decide,by decide⟩
  · exact ⟨{1,3,23,31},by decide,by decide⟩
  · exact ⟨{5,23,31},by decide,by decide⟩
  · exact ⟨{1,5,23,31},by decide,by decide⟩
  · exact ⟨{1,3,15,19,23},by decide,by decide⟩
  · exact ⟨{3,5,23,31},by decide,by decide⟩
  · exact ⟨{13,19,31},by decide,by decide⟩
  · exact ⟨{1,13,19,31},by decide,by decide⟩
  · exact ⟨{15,19,31},by decide,by decide⟩
  · exact ⟨{1,15,19,31},by decide,by decide⟩
  · exact ⟨{13,23,31},by decide,by decide⟩
  · exact ⟨{1,13,23,31},by decide,by decide⟩
  · exact ⟨{15,23,31},by decide,by decide⟩
  · exact ⟨{1,15,23,31},by decide,by decide⟩
  · exact ⟨{1,3,13,23,31},by decide,by decide⟩
  · exact ⟨{3,15,23,31},by decide,by decide⟩
  · exact ⟨{19,23,31},by decide,by decide⟩
  · exact ⟨{1,19,23,31},by decide,by decide⟩
  · exact ⟨{1,5,15,23,31},by decide,by decide⟩
  · exact ⟨{3,19,23,31},by decide,by decide⟩
  · exact ⟨{1,3,19,23,31},by decide,by decide⟩
  · exact ⟨{5,19,23,31},by decide,by decide⟩
  · exact ⟨{1,5,19,23,31},by decide,by decide⟩

private lemma sigK : sig 2641665 = 5160960 := by
  change sig (3*5*13*19*23*31) = _
  rw [sig_mul (by decide : Nat.Coprime (3*5*13*19*23) 31)]
  rw [sig_mul (by decide : Nat.Coprime (3*5*13*19) 23)]
  rw [sig_mul (by decide : Nat.Coprime (3*5*13) 19)]
  rw [sig_mul (by decide : Nat.Coprime (3*5) 13)]
  rw [sig_mul (by decide : Nat.Coprime (3) 5)]
  rw [sig_prime (by norm_num : Nat.Prime 3)]
  rw [sig_prime (by norm_num : Nat.Prime 5)]
  rw [sig_prime (by norm_num : Nat.Prime 13)]
  rw [sig_prime (by norm_num : Nat.Prime 19)]
  rw [sig_prime (by norm_num : Nat.Prime 23)]
  rw [sig_prime (by norm_num : Nat.Prime 31)]

private lemma sig3 {p : ℕ} (P : p.Prime) : sig (p^3) = 1+p+p^2+p^3 := by
  simpa [sig,Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k:=3) (f := fun i => i) P)

private lemma sig4 {p : ℕ} (P : p.Prime) : sig (p^4) = 1+p+p^2+p^3+p^4 := by
  simpa [sig,Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k:=4) (f := fun i => i) P)

private def admissible (m j : ℕ) : Prop :=
  (∃ x : ℕ, x^2 + m = x*j) ∨ (∃ x : ℕ, (x+1)*(x^3+m) = x^2*j)

private lemma noRoot {m j : ℕ} (bad : admissible m j)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (one : ∀ x : Fin a, (x.val^2+m)%a ≠ (x.val*j)%a)
    (two : ∀ x : Fin b, ((x.val+1)*(x.val^3+m))%b ≠ (x.val^2*j)%b) : False := by
  rcases bad with ⟨x,h⟩|⟨x,h⟩
  · apply one ⟨x%a,Nat.mod_lt x ha⟩
    change ((x%a)^2+m)%a = (x%a*j)%a
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] using congrArg (· % a) h
  · apply two ⟨x%b,Nat.mod_lt x hb⟩
    change ((x%b+1)*((x%b)^3+m))%b = ((x%b)^2*j)%b
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] using congrArg (· % b) h

private lemma sig2 {p : ℕ} (P : p.Prime) : sig (p^2) = 1+p+p^2 := by
  simpa [sig,Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k:=2) (f := fun i => i) P)

private lemma profileB {p q b c : ℕ} (P : p.Prime) (Q : q.Prime) (pq : p < q)
    (bp : 0 < b) (cp : 0 < c) (lim : b+c ≤ 3) :
    ∃ j, sig (p^b*q^c) = 1 + p^b*q^c + j ∧ admissible (p^b*q^c) j := by
  have cop := (Nat.coprime_primes P Q).mpr pq.ne
  rw [sig_mul ((cop.pow_left b).pow_right c)]
  rcases show (b=1 ∧ c=1) ∨ (b=2 ∧ c=1) ∨ (b=1 ∧ c=2) by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [pow_one,pow_one,sig_prime P,sig_prime Q]
    exact ⟨p+q,by ring,Or.inl ⟨p,by ring⟩⟩
  · rw [pow_one,sig2 P,sig_prime Q]
    exact ⟨(p+1)*(p+q),by ring,Or.inr ⟨p,by ring⟩⟩
  · rw [pow_one,sig_prime P,sig2 Q]
    exact ⟨(q+1)*(q+p),by ring,Or.inr ⟨q,by ring⟩⟩

private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 31)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 := by
  obtain ⟨v,hv⟩ := ho
  omega

private def rules (m j a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧
  (∀ x : Fin a, (x.val^2+m)%a ≠ (x.val*j)%a) ∧
  (∀ x : Fin b, ((x.val+1)*(x.val^3+m))%b ≠ (x.val^2*j)%b)
private instance (m j a b : ℕ) : Decidable (rules m j a b) := by unfold rules; infer_instance

private def rough (p m : ℕ) : Prop := ∀ x : ℕ, 1 < x → x < p → ¬ x ∣ m

private def progress (A M p : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | n, [] => decide (10^21 ≤ 15*A*n)
  | n, (x,y)::xs =>
    decide ((1 < x ∧ x < p ∧ x ∣ n) ∨ rules n ((A*n+1)/M-(1+n)) x y) &&
    progress A M p (n+M) xs

private lemma progress_sound {A M p m j : ℕ} (pos : 0 < M) (top : 15*A*m < 10^21)
    (eq : A*m+1=M*(1+m+j)) (rg : rough p m) (ad : admissible m j)
    (n : ℕ) (xs : List (ℕ × ℕ)) (h : progress A M p n xs = true)
    (k : ℕ) (hk : m=n+M*k) : False := by
  induction xs generalizing n k with
  | nil =>
    have big : 10^21 ≤ 15*A*n := of_decide_eq_true h
    exact top.not_ge (big.trans (Nat.mul_le_mul_left _ (by omega)))
  | cons z xs ih =>
    obtain ⟨x,y⟩ := z
    obtain ⟨cmp,nxt⟩ := Bool.and_eq_true_iff.mp h
    cases k with
    | zero =>
      simp only [mul_zero,add_zero] at hk
      subst n
      rcases of_decide_eq_true cmp with ⟨l,u,d⟩|t
      · exact rg x l u d
      · rw [eq,Nat.mul_div_cancel_left _ pos,Nat.add_sub_cancel_left] at t
        exact noRoot ad x y t.1 t.2.1 t.2.2.1 t.2.2.2
    | succ k =>
      apply ih (n+M) nxt k
      rw [hk,mul_add,mul_one]
      omega

private def geom (p a : ℕ) := if a=1 then 1+p else 1+p+p^2
private def checkP (N D a p x : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  let A := N*p^a
  let M := D*geom p a
  decide (1 < x ∧ x < p ∧ x ∣ p) ||
  decide (1 < x ∧ x ∣ A ∧ x ∣ M) ||
  (decide (0 < x ∧ x < M ∧ A*x%M = 1) && progress A M p (M-x) xs)

private def suspect (N D a p : ℕ) : Prop :=
  p.Prime ∧ ∃ m j : ℕ, 15*(N*p^a)*m < 10^21 ∧
    N*p^a*m+1=D*geom p a*(1+m+j) ∧ rough p m ∧ admissible m j

private lemma checkP_sound {N D a p x : ℕ} {xs : List (ℕ × ℕ)}
    (h : checkP N D a p x xs = true) : ¬ suspect N D a p := by
  rintro ⟨P,m,j,top,eq,rg,ad⟩
  let A := N*p^a
  let M := D*geom p a
  change A*m+1=M*(1+m+j) at eq
  unfold checkP at h
  rcases Bool.or_eq_true_iff.mp h with small|big
  · rcases Bool.or_eq_true_iff.mp small with comp|gcd
    · obtain ⟨lo,hi,d⟩ := of_decide_eq_true comp
      rcases (Nat.dvd_prime P).mp d with e|e <;> omega
    · obtain ⟨lo,da,dm⟩ := of_decide_eq_true gcd
      have d : x ∣ A*m+1 := eq ▸ dvd_mul_of_dvd_left dm _
      have := (Nat.dvd_add_right (dvd_mul_of_dvd_left da m)).mp d
      have := Nat.le_of_dvd (by decide : 0 < 1) this
      omega
  obtain ⟨a1,run⟩ := Bool.and_eq_true_iff.mp big
  obtain ⟨lo,hi,inv⟩ := of_decide_eq_true a1
  change A*x%M=1 at inv
  change x<M at hi
  have splitA : A*x = 1+M*(A*x/M) := by rw [← inv,Nat.mod_add_div]
  have d : M ∣ m+x := by
    have witness : x*(A*m+1) = M*((A*x/M)*m)+(m+x) := by
      calc
        _ = (A*x)*m+x := by ring
        _ = _ := by nth_rw 1 [splitA]; ring
    rw [eq] at witness
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
      (witness ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨k,hk⟩ := d
  cases k with
  | zero => rw [mul_zero] at hk; omega
  | succ k =>
    apply progress_sound (A:=A) (M:=M) (show 0<M by omega) top eq rg ad (M-x) xs run k
    rw [mul_add,mul_one] at hk
    omega

private def scan (N D a : ℕ) : ℕ → List (ℕ × List (ℕ × ℕ)) → Bool
  | _,[] => true
  | p,(x,rs)::xs => checkP N D a p x rs && scan N D a (p+2) xs
private def safe (N D a p n : ℕ) := ∀ i : ℕ, i < n → ¬ suspect N D a (p+2*i)
private lemma scan_sound (N D a p : ℕ) (xs : List (ℕ × List (ℕ × ℕ)))
    (h : scan N D a p xs = true) : safe N D a p xs.length := by
  induction xs generalizing p with
  | nil => intro i hi; simp at hi
  | cons z xs ih =>
    obtain ⟨x,rs⟩ := z
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    cases i with
    | zero => simpa using (checkP_sound (N:=N) (D:=D) (a:=a) (p:=p) (x:=x) (xs:=rs) ha)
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


private def barrier (N D a : ℕ) := ∀ p m j : ℕ,
    549 ≤ p → p.Prime → p^2 ≤ m →
    (∀ u : ℕ, u+1 ≤ p → u^3*(geom p a*(1+m+j)) ≤ (u+1)^3*(p^a*m)) →
    15*(N*p^a)*m < 10^21 → N*p^a*m+1 = D*geom p a*(1+m+j) →
    rough p m → admissible m j → False

private lemma block {N D a n : ℕ} (s : safe N D a 549 n)
    (cap : 10^21 ≤ 15*(N*(549+2*n)^a)*(549+2*n)^2 ∨
      D*(549+2*n)^3 ≤ N*(548+2*n)^3) : barrier N D a := by
  intro p m j hp P pm rt top eq rg ad
  have le : p < 549+2*n := by
    by_contra! h
    rcases cap with size|ratio
    · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 15 (Nat.mul_le_mul_left N
        (Nat.pow_le_pow_left h _))) ((Nat.pow_le_pow_left h _).trans pm)))
    · have b := rt (548+2*n) (by omega)
      rw [show 548+2*n+1 = 549+2*n by omega] at b
      have u := Nat.mul_le_mul_left D b
      have v := Nat.mul_le_mul_right (p^a*m) ratio
      have w := congrArg (fun z => (548+2*n)^3*z) eq
      have pos : 0 < (548+2*n)^3 := by positivity
      nlinarith only [u,v,w,pos]
  obtain ⟨k,hk⟩ := P.odd_of_ne_two (by omega)
  have bad := s (k-274) (by omega)
  rw [show 549+2*(k-274)=p by omega] at bad
  exact bad ⟨P,m,j,top,eq,rg,ad⟩

private lemma common {N D a : ℕ} (f : ℕ) (lo : 1 < f) (hn : f ∣ N) (hd : f ∣ D) :
    barrier N D a := by
  intro p m j _ _ _ _ _ eq _ _
  have dn : f ∣ N*p^a*m := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
  have dz : f ∣ N*p^a*m+1 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  exact lo.not_ge (Nat.le_of_dvd (by decide) ((Nat.dvd_add_right dn).mp dz))

private lemma localRate {x a u : ℕ} (h : u+1 ≤ x) (ha : a=1 ∨ a=2) :
    u * geom x a ≤ (u+1)*x^a := by
  rcases ha with rfl|rfl
  · simp [geom]; nlinarith
  · simp [geom]; nlinarith only [h,Nat.mul_le_mul_right x h]

private lemma sigGeom {x a : ℕ} (X : x.Prime) (ha : a=1 ∨ a=2) : sig (x^a) = geom x a := by
  rcases ha with rfl|rfl
  · simp [geom,sig_prime X]
  · simp [geom,sig2 X]

private lemma disallow {N D p q r a b c : ℕ} (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 549 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (sum : a+b+c ≤ 4)
    (top : 15*N*(p^a*(q^b*r^c)) < 10^21)
    (eq : 30*D*(sig (p^a)*sig (q^b*r^c)) = 2*(15*N*(p^a*(q^b*r^c)))+30)
    (safe1 : barrier N D 1) (safe2 : barrier N D 2) : False := by
  have aa : a=1 ∨ a=2 := by omega
  have bb : b=1 ∨ b=2 := by omega
  have cc : c=1 ∨ c=2 := by omega
  have s : barrier N D a := by rcases aa with rfl|rfl <;> assumption
  obtain ⟨j,hj,ad⟩ := profileB Q R (by omega) hb hc (by omega)
  have pm : p^2 ≤ q^b*r^c := by
    rw [sq]
    exact Nat.mul_le_mul (le_trans (show p≤q by omega) (Nat.le_self_pow hb.ne' _))
      (le_trans (show p≤r by omega) (Nat.le_self_pow hc.ne' _))
  have rg : rough p (q^b*r^c) := by
    intro x lo hi d
    have cp {y : ℕ} (Y : y.Prime) (xy : x < y) : x.Coprime y :=
      (Y.coprime_iff_not_dvd.mpr (fun hv => by have := Nat.le_of_dvd (by omega : 0<x) hv; omega)).symm
    have co := ((cp Q (by omega)).pow_right b).mul_right ((cp R (by omega)).pow_right c)
    exact lo.ne' (Nat.eq_one_of_dvd_coprimes co (dvd_refl x) d)
  rw [sigGeom P aa,hj] at eq
  refine s p (q^b*r^c) j hp P pm ?_ ?_ ?_ rg ad
  · intro u h
    rw [← hj,sig_mul (((Nat.coprime_primes Q R).mpr (show q ≠ r by omega)).pow_left b |>.pow_right c),
      sigGeom Q bb,sigGeom R cc]
    have val := Nat.mul_le_mul (localRate h aa) (Nat.mul_le_mul
      (localRate (show u+1 ≤ q by omega) bb) (localRate (show u+1 ≤ r by omega) cc))
    convert val using 1 <;> ring
  · convert top using 1 <;> ring
  · nlinarith only [eq]


set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z111_549 : safe 8277217 8257536 1 549 64 :=
  scan_sound 8277217 8257536 1 549 [(3,[]),(19,[]),(7,[]),(3,[]),(31,[]),(13,[]),(3,[]),(47,[]),(5,[]),(3,[]),(19,[]),(13,[]),(3,[]),(5,[]),(1394277601,[(2,2),(5,0),(2,2)]),(3,[]),(7,[]),(11,[]),(3,[]),(3339954371,[(4,16),(5,0),(109,0)]),(19,[]),(3,[]),(2062099409,[(5,0),(4,4),(2,2)]),(5,[]),(3,[]),(3412498247,[(13,0),(7,4),(2,2)]),(4195267081,[(3,3),(11,0),(5,0)]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(2536962061,[(73,0),(11,0),(3,3)]),(3,[]),(2206648313,[(5,0),(17,0)]),(31,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(1441259815,[(13,0),(31,0)]),(3,[]),(5,[]),(7,[]),(3,[]),(3720373409,[(43,0),(5,0),(139,0)]),(23,[]),(3,[]),(3232537367,[(139,0),(19,0)]),(11,[]),(3,[]),(904408037,[(11,0),(2,2)]),(5,[]),(3,[]),(2935647227,[(233,0),(2,2)]),(4970261341,[(173,0),(17,0),(5,0)]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(1485055105,[(2,2),(11,0)]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z111_677 : safe 8277217 8257536 1 677 64 :=
  scan_sound 8277217 8257536 1 677 [(622863821,[(2,2),(5,0)]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(13,[]),(951826651,[(71,0),(19,0)]),(3,[]),(5,[]),(17,[]),(3,[]),(13,[]),(19,[]),(3,[]),(7,[]),(373766317,[(29,0),(11,0)]),(3,[]),(23,[]),(5,[]),(3,[]),(3906904847,[(23,0),(11,0)]),(7,[]),(3,[]),(5,[]),(13,[]),(3,[]),(17,[]),(2266461973,[(5,5),(5,0)]),(3,[]),(11,[]),(1249937707,[(2,2)]),(3,[]),(31,[]),(5,[]),(3,[]),(7,[]),(47,[]),(3,[]),(5,[]),(4607180797,[(11,0),(587,0)]),(3,[]),(4632704873,[(2,2),(4,3)]),(7,[]),(3,[]),(13,[]),(3660289057,[(439,0),(61,0)]),(3,[]),(5317809773,[(23,0),(5,0)]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(2720411515,[(19,0)]),(3,[]),(7,[]),(13,[]),(3,[]),(19,[]),(17,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z111_805 : safe 8277217 8257536 1 805 64 :=
  scan_sound 8277217 8257536 1 805 [(5,[]),(3,[]),(3150744377,[(17,0)]),(935819491,[(17,0)]),(3,[]),(5,[]),(19,[]),(3,[]),(1103451581,[(89,0)]),(6749205607,[(271,0),(239,0)]),(3,[]),(23,[]),(6007501237,[(3,3),(269,0)]),(3,[]),(7,[]),(5,[]),(3,[]),(5287401047,[(19,0),(4,9)]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(6526221469,[(5,0),(2,2)]),(3,[]),(13,[]),(427795507,[(2,2)]),(3,[]),(5306619263,[(3,5),(5,0)]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(3874864645,[(2,2)]),(3,[]),(6934754993,[(67,0),(2,2)]),(13,[]),(3,[]),(2895908903,[(5,0)]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(3949942147,[(3,3)]),(3,[]),(19,[]),(11,[]),(3,[]),(7,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(31,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z111_933 : safe 8277217 8257536 1 933 64 :=
  scan_sound 8277217 8257536 1 933 [(3,[]),(5,[]),(6194332345,[(11,0)]),(3,[]),(1679429573,[(17,0)]),(23,[]),(3,[]),(3941695451,[(2,2)]),(13,[]),(3,[]),(2228130473,[(11,0)]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(3941260759,[(2,2)]),(3,[]),(7992494915,[(7,4),(2,2)]),(7,[]),(3,[]),(4511048273,[(5,0)]),(11,[]),(3,[]),(6750698951,[(13,0)]),(5,[]),(3,[]),(23,[]),(31,[]),(3,[]),(5,[]),(3098372749,[(307,0)]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(3412366897,[(2,2)]),(3,[]),(13,[]),(5,[]),(3,[]),(5207206547,[(2,2)]),(8321670901,[(59,0)]),(3,[]),(5,[]),(13,[]),(3,[]),(2067394967,[(5,0)]),(47,[]),(3,[]),(17,[]),(13,[]),(3,[]),(7,[]),(5,[]),(3,[]),(5480295497,[(17,0)]),(5780950387,[(5,0)]),(3,[]),(5,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z111_1061 : safe 8277217 8257536 1 1061 64 :=
  scan_sound 8277217 8257536 1 1061 [(3504494669,[(41,0)]),(19,[]),(3,[]),(11,[]),(5497262917,[(11,0)]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(5598456991,[(3,3)]),(3,[]),(13,[]),(1360218925,[]),(3,[]),(7988522009,[(2,2)]),(7,[]),(3,[]),(23,[]),(5,[]),(3,[]),(7946310557,[(2,2)]),(11,[]),(3,[]),(5,[]),(13,[]),(3,[]),(19,[]),(4727677867,[(631,0)]),(3,[]),(7,[]),(7358948857,[(2,2)]),(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(7931409503,[(41,0)]),(2468881057,[]),(3,[]),(13,[]),(19,[]),(3,[]),(9295457411,[(11,0)]),(5,[]),(3,[]),(7,[]),(2794093051,[]),(3,[]),(5,[]),(11,[]),(3,[]),(1327987541,[]),(7,[]),(3,[]),(6790532459,[(3,7)])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z111_1189 : safe 8277217 8257536 1 1189 36 :=
  scan_sound 8277217 8257536 1 1189 [(29,[]),(3,[]),(3115741625,[(3,7)]),(5,[]),(3,[]),(11,[]),(7502132593,[(4,4)]),(3,[]),(5,[]),(17,[]),(3,[]),(7,[]),(4309167157,[(263,0)]),(3,[]),(378448481,[]),(23,[]),(3,[]),(7884008663,[(11,0)]),(5,[]),(3,[]),(5490367397,[(11,0)]),(7264739599,[(191,0)]),(3,[]),(5,[]),(4618665757,[(181,0)]),(3,[]),(17,[]),(11,[]),(3,[]),(29,[]),(366213697,[]),(3,[]),(7,[]),(5,[]),(3,[]),(6848454947,[(41,0)])] (by decide)
private lemma blocked111 : barrier 8277217 8257536 1 := block (n:=356) (join (join z111_549 (join z111_677 z111_805)) (join z111_933 (join z111_1061 z111_1189))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z112_549 : safe 8277217 8257536 2 549 64 :=
  scan_sound 8277217 8257536 2 549 [(3,[]),(19,[]),(7,[]),(3,[]),(2021568689785,[]),(13,[]),(3,[]),(31,[]),(5,[]),(3,[]),(2566400739697,[]),(637068029641,[]),(3,[]),(5,[]),(19,[]),(3,[]),(7,[]),(11,[]),(3,[]),(560713640041,[]),(19,[]),(3,[]),(1220796819841,[]),(5,[]),(3,[]),(1219316702353,[]),(13,[]),(3,[]),(5,[]),(13,[]),(3,[]),(13,[]),(262650589321,[]),(3,[]),(1002144515857,[]),(19,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(1414017749713,[]),(3,[]),(5,[]),(7,[]),(3,[]),(1365178782241,[]),(2438472193369,[]),(3,[]),(101122340593,[]),(11,[]),(3,[]),(247,[]),(5,[]),(3,[]),(13,[]),(1137142782889,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(3571896727009,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z112_677 : safe 8277217 8257536 2 677 64 :=
  scan_sound 8277217 8257536 2 677 [(3679130252809,[]),(7,[]),(3,[]),(3009713610793,[]),(5,[]),(3,[]),(13,[]),(19,[]),(3,[]),(5,[]),(17,[]),(3,[]),(2577853775065,[]),(19,[]),(3,[]),(7,[]),(2814240726217,[]),(3,[]),(23,[]),(5,[]),(3,[]),(1576416603073,[]),(7,[]),(3,[]),(5,[]),(2901822522769,[]),(3,[]),(17,[]),(19,[]),(3,[]),(11,[]),(4066140850969,[]),(3,[]),(1988981247409,[]),(5,[]),(3,[]),(7,[]),(2739184327681,[]),(3,[]),(5,[]),(13,[]),(3,[]),(2708512162801,[]),(7,[]),(3,[]),(13,[]),(31,[]),(3,[]),(1010741260873,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(2583308814073,[]),(3,[]),(7,[]),(13,[]),(3,[]),(1599560052505,[]),(17,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z112_805 : safe 8277217 8257536 2 805 64 :=
  scan_sound 8277217 8257536 2 805 [(5,[]),(3,[]),(247,[]),(31,[]),(3,[]),(5,[]),(19,[]),(3,[]),(1387325657449,[]),(3845277601873,[]),(3,[]),(555867707593,[]),(4305134251993,[]),(3,[]),(7,[]),(5,[]),(3,[]),(2474392091761,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(547061163049,[]),(3,[]),(662079153457,[]),(3077579829769,[]),(3,[]),(1415671824865,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(1836505329145,[]),(3,[]),(19,[]),(5387344216249,[]),(3,[]),(13,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(218702664937,[]),(3,[]),(3033957102913,[]),(11,[]),(3,[]),(7,[]),(247,[]),(3,[]),(13,[]),(5,[]),(3,[]),(1551635133409,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z112_933 : safe 8277217 8257536 2 933 64 :=
  scan_sound 8277217 8257536 2 933 [(3,[]),(5,[]),(2116332318865,[]),(3,[]),(2850614148985,[]),(23,[]),(3,[]),(840788221753,[]),(13,[]),(3,[]),(5681695252081,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(3233466889585,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5333045827201,[]),(11,[]),(3,[]),(3770465326993,[]),(5,[]),(3,[]),(23,[]),(13,[]),(3,[]),(5,[]),(403,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(8042093147713,[]),(3,[]),(7041705208297,[]),(5,[]),(3,[]),(551365318729,[]),(2608479005785,[]),(3,[]),(5,[]),(13,[]),(3,[]),(6168772272625,[]),(19,[]),(3,[]),(17,[]),(8296838071873,[]),(3,[]),(7,[]),(5,[]),(3,[]),(13,[]),(3280534897033,[]),(3,[]),(5,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z112_1061 : safe 8277217 8257536 2 1061 64 :=
  scan_sound 8277217 8257536 2 1061 [(9016468010761,[]),(487973772337,[]),(3,[]),(11,[]),(13,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(6092229230497,[]),(3,[]),(5736328082137,[]),(1185589214665,[]),(3,[]),(5368420583761,[]),(7,[]),(3,[]),(6728038473409,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(9448351149721,[]),(3,[]),(19,[]),(919262581273,[]),(3,[]),(7,[]),(9892955955985,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(19,[]),(13,[]),(3,[]),(13,[]),(19,[]),(3,[]),(763429592809,[]),(5,[]),(3,[]),(7,[]),(6593989131769,[]),(3,[]),(5,[]),(11,[]),(3,[]),(5891548293145,[]),(7,[]),(3,[]),(4995792099481,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z112_1189 : safe 8277217 8257536 2 1189 36 :=
  scan_sound 8277217 8257536 2 1189 [(29,[]),(3,[]),(3072711335569,[]),(5,[]),(3,[]),(11,[]),(3933080104129,[]),(3,[]),(5,[]),(17,[]),(3,[]),(7,[]),(735669504217,[]),(3,[]),(8073735433633,[]),(23,[]),(3,[]),(19,[]),(5,[]),(3,[]),(1972973761081,[]),(13,[]),(3,[]),(5,[]),(9747867047209,[]),(3,[]),(17,[]),(11,[]),(3,[]),(29,[]),(3617702494561,[]),(3,[]),(7,[]),(5,[]),(3,[]),(10947743393449,[])] (by decide)
private lemma blocked112 : barrier 8277217 8257536 2 := block (n:=356) (join (join z112_549 (join z112_677 z112_805)) (join z112_933 (join z112_1061 z112_1189))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z121_549 : safe 389029199 388276224 1 549 64 :=
  scan_sound 389029199 388276224 1 549 [(3,[]),(19,[]),(7,[]),(3,[]),(31,[]),(13,[]),(3,[]),(47,[]),(5,[]),(3,[]),(19,[]),(13,[]),(3,[]),(5,[]),(156926722031,[]),(3,[]),(7,[]),(11,[]),(3,[]),(114511595437,[]),(19,[]),(3,[]),(104328977407,[]),(5,[]),(3,[]),(119879351401,[]),(108081507143,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(16821805187,[]),(3,[]),(117367539799,[]),(31,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(229212076169,[]),(3,[]),(5,[]),(7,[]),(3,[]),(56130937903,[]),(23,[]),(3,[]),(155346383257,[]),(11,[]),(3,[]),(13654367275,[]),(5,[]),(3,[]),(33489449461,[]),(158827773491,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(233376401999,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z121_677 : safe 389029199 388276224 1 677 64 :=
  scan_sound 389029199 388276224 1 677 [(146889891523,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(13,[]),(203969092373,[]),(3,[]),(5,[]),(17,[]),(3,[]),(13,[]),(19,[]),(3,[]),(7,[]),(50689384931,[]),(3,[]),(23,[]),(5,[]),(3,[]),(237188608801,[]),(7,[]),(3,[]),(5,[]),(13,[]),(3,[]),(17,[]),(11810277371,[]),(3,[]),(11,[]),(251039656901,[]),(3,[]),(31,[]),(5,[]),(3,[]),(7,[]),(47,[]),(3,[]),(5,[]),(11065518995,[]),(3,[]),(144044770279,[]),(7,[]),(3,[]),(13,[]),(178490838191,[]),(3,[]),(278637572131,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(55998514805,[]),(3,[]),(7,[]),(13,[]),(3,[]),(19,[]),(17,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z121_805 : safe 389029199 388276224 1 805 64 :=
  scan_sound 389029199 388276224 1 805 [(5,[]),(3,[]),(193826056471,[]),(13430149517,[]),(3,[]),(5,[]),(19,[]),(3,[]),(71110738387,[]),(70010407241,[]),(3,[]),(23,[]),(186901753691,[]),(3,[]),(7,[]),(5,[]),(3,[]),(81866496601,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(12851720435,[]),(3,[]),(13,[]),(243316668221,[]),(3,[]),(101207284657,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(294814467083,[]),(3,[]),(329093324575,[]),(13,[]),(3,[]),(220230891913,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(207158769389,[]),(3,[]),(19,[]),(11,[]),(3,[]),(7,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(31,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z121_933 : safe 389029199 388276224 1 933 64 :=
  scan_sound 389029199 388276224 1 933 [(3,[]),(5,[]),(181737228695,[]),(3,[]),(358951181899,[]),(23,[]),(3,[]),(92092318741,[]),(13,[]),(3,[]),(196762668199,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(163259034329,[]),(3,[]),(201198185773,[]),(7,[]),(3,[]),(147835004287,[]),(11,[]),(3,[]),(2643205609,[]),(5,[]),(3,[]),(23,[]),(31,[]),(3,[]),(5,[]),(284961961475,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(144982038431,[]),(3,[]),(13,[]),(5,[]),(3,[]),(281852649181,[]),(53254997531,[]),(3,[]),(5,[]),(13,[]),(3,[]),(251953914649,[]),(47,[]),(3,[]),(17,[]),(13,[]),(3,[]),(7,[]),(5,[]),(3,[]),(343282009351,[]),(255124378109,[]),(3,[]),(5,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z121_1061 : safe 389029199 388276224 1 1061 64 :=
  scan_sound 389029199 388276224 1 1061 [(188478944323,[]),(19,[]),(3,[]),(11,[]),(137890656971,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(31623548561,[]),(3,[]),(13,[]),(44404807523,[]),(3,[]),(344301485623,[]),(7,[]),(3,[]),(23,[]),(5,[]),(3,[]),(265995405811,[]),(11,[]),(3,[]),(5,[]),(13,[]),(3,[]),(19,[]),(354882328901,[]),(3,[]),(7,[]),(75801496151,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(314395054801,[]),(389140268591,[]),(3,[]),(13,[]),(19,[]),(3,[]),(13912444909,[]),(5,[]),(3,[]),(7,[]),(238663484405,[]),(3,[]),(5,[]),(11,[]),(3,[]),(125918476219,[]),(7,[]),(3,[]),(205035953029,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z121_1189 : safe 389029199 388276224 1 1189 64 :=
  scan_sound 389029199 388276224 1 1189 [(29,[]),(3,[]),(227861777047,[]),(5,[]),(3,[]),(11,[]),(109481548895,[]),(3,[]),(5,[]),(17,[]),(3,[]),(7,[]),(258079751387,[]),(3,[]),(317105801839,[]),(23,[]),(3,[]),(258672544729,[]),(5,[]),(3,[]),(230062291051,[]),(182371800353,[]),(3,[]),(5,[]),(43481855603,[]),(3,[]),(17,[]),(11,[]),(3,[]),(29,[]),(75646967951,[]),(3,[]),(7,[]),(5,[]),(3,[]),(376045002061,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(31,[]),(19,[]),(3,[]),(161080758043,[]),(333796064081,[]),(3,[]),(34455145189,[]),(5,[]),(3,[]),(69407706871,[]),(19,[]),(3,[]),(5,[]),(103951397567,[]),(3,[]),(31,[]),(38670229289,[]),(3,[]),(91530939133,[]),(7,[]),(3,[]),(13,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z121_1317 : safe 389029199 388276224 1 1317 64 :=
  scan_sound 389029199 388276224 1 1317 [(3,[]),(100468993081,[]),(308188392215,[]),(3,[]),(5,[]),(87958115201,[]),(3,[]),(11,[]),(31,[]),(3,[]),(7,[]),(13,[]),(3,[]),(17,[]),(5,[]),(3,[]),(19,[]),(7,[]),(3,[]),(5,[]),(23,[]),(3,[]),(421445971711,[]),(29,[]),(3,[]),(19,[]),(37,[]),(3,[]),(451265150587,[]),(5,[]),(3,[]),(7,[]),(240114912131,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(128594590601,[]),(3,[]),(23,[]),(5,[]),(3,[]),(47,[]),(17,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7,[]),(267200567777,[]),(3,[]),(472085064949,[]),(13,[]),(3,[]),(466193700487,[]),(5,[]),(3,[]),(235852796401,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z121_1445 : safe 389029199 388276224 1 1445 52 :=
  scan_sound 389029199 388276224 1 1445 [(5,[]),(529162214585,[]),(3,[]),(172004978701,[]),(432189599819,[]),(3,[]),(31,[]),(360418219541,[]),(3,[]),(7,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(7,[]),(3,[]),(247,[]),(218665180973,[]),(3,[]),(31,[]),(534827632511,[]),(3,[]),(506043240307,[]),(5,[]),(3,[]),(207824864701,[]),(19,[]),(3,[]),(5,[]),(11,[]),(3,[]),(286261544185,[]),(17,[]),(3,[]),(37,[]),(7,[]),(3,[]),(106165837909,[]),(5,[]),(3,[]),(11,[]),(517412131037,[]),(3,[]),(5,[]),(29,[]),(3,[]),(23,[]),(519819027737,[]),(3,[]),(7,[])] (by decide)
private lemma blocked121 : barrier 389029199 388276224 1 := block (n:=500) (join (join (join z121_549 z121_677) (join z121_805 z121_933)) (join (join z121_1061 z121_1189) (join z121_1317 z121_1445))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z122_549 : safe 389029199 388276224 2 549 48 :=
  scan_sound 389029199 388276224 2 549 [(3,[]),(19,[]),(7,[]),(3,[]),(10504684937687,[]),(13,[]),(3,[]),(31,[]),(5,[]),(3,[]),(2487042386015,[]),(91756420246151,[]),(3,[]),(5,[]),(19,[]),(3,[]),(7,[]),(11,[]),(3,[]),(106696597095143,[]),(19,[]),(3,[]),(106309363381583,[]),(5,[]),(3,[]),(131773210017599,[]),(13,[]),(3,[]),(5,[]),(13,[]),(3,[]),(13,[]),(145939509646535,[]),(3,[]),(4130207014079,[]),(19,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(116171318500607,[]),(3,[]),(5,[]),(7,[]),(3,[]),(157719914729135,[]),(45761943967991,[])] (by decide)
private lemma blocked122 : barrier 389029199 388276224 2 := block (n:=48) z122_549 (by decide)
private lemma blocked131 : barrier 18284372353 18249154560 1 := common 13 (by decide) (by decide) (by decide)
private lemma blocked132 : barrier 18284372353 18249154560 2 := common 13 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z211_549 : safe 256593727 256241664 1 549 64 :=
  scan_sound 256593727 256241664 1 549 [(3,[]),(19,[]),(7,[]),(3,[]),(31,[]),(13,[]),(3,[]),(47,[]),(5,[]),(3,[]),(19,[]),(13,[]),(3,[]),(5,[]),(63982961407,[]),(3,[]),(7,[]),(11,[]),(3,[]),(9613030109,[]),(19,[]),(3,[]),(121949249039,[]),(5,[]),(3,[]),(119582974937,[]),(36410869975,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(3005338195,[]),(3,[]),(73362191591,[]),(31,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(91690491385,[]),(3,[]),(5,[]),(7,[]),(3,[]),(82835850047,[]),(23,[]),(3,[]),(90427401737,[]),(11,[]),(3,[]),(86860661627,[]),(5,[]),(3,[]),(15911708837,[]),(89844913411,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(110383269727,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z211_677 : safe 256593727 256241664 1 677 64 :=
  scan_sound 256593727 256241664 1 677 [(120503069843,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(13,[]),(41349316549,[]),(3,[]),(5,[]),(17,[]),(3,[]),(13,[]),(19,[]),(3,[]),(7,[]),(484867507,[]),(3,[]),(23,[]),(5,[]),(3,[]),(35774611217,[]),(7,[]),(3,[]),(5,[]),(13,[]),(3,[]),(17,[]),(88116925003,[]),(3,[]),(11,[]),(184959182197,[]),(3,[]),(31,[]),(5,[]),(3,[]),(7,[]),(47,[]),(3,[]),(5,[]),(82508999779,[]),(3,[]),(176338573175,[]),(7,[]),(3,[]),(13,[]),(168350303167,[]),(3,[]),(81248692211,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(53264921893,[]),(3,[]),(7,[]),(13,[]),(3,[]),(19,[]),(17,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z211_805 : safe 256593727 256241664 1 805 64 :=
  scan_sound 256593727 256241664 1 805 [(5,[]),(3,[]),(180741147047,[]),(190423129789,[]),(3,[]),(5,[]),(19,[]),(3,[]),(144773602979,[]),(124332810937,[]),(3,[]),(23,[]),(55631823787,[]),(3,[]),(7,[]),(5,[]),(3,[]),(26992902857,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(215507827651,[]),(3,[]),(13,[]),(189326969197,[]),(3,[]),(89151192737,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(162353663323,[]),(3,[]),(217616822063,[]),(13,[]),(3,[]),(89623219961,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(17624903197,[]),(3,[]),(19,[]),(11,[]),(3,[]),(7,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(31,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z211_933 : safe 256593727 256241664 1 933 64 :=
  scan_sound 256593727 256241664 1 933 [(3,[]),(5,[]),(55043441191,[]),(3,[]),(1104913307,[]),(23,[]),(3,[]),(203288008901,[]),(13,[]),(3,[]),(98169754679,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(54484765513,[]),(3,[]),(167216709725,[]),(7,[]),(3,[]),(232611721103,[]),(11,[]),(3,[]),(138677464409,[]),(5,[]),(3,[]),(23,[]),(31,[]),(3,[]),(5,[]),(253328576467,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(235600519087,[]),(3,[]),(13,[]),(5,[]),(3,[]),(76405176077,[]),(21485547115,[]),(3,[]),(5,[]),(13,[]),(3,[]),(68868013961,[]),(47,[]),(3,[]),(17,[]),(13,[]),(3,[]),(7,[]),(5,[]),(3,[]),(6251316887,[]),(195694901293,[]),(3,[]),(5,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z211_1061 : safe 256593727 256241664 1 1061 64 :=
  scan_sound 256593727 256241664 1 1061 [(237402368531,[]),(19,[]),(3,[]),(11,[]),(215152291867,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(9028944769,[]),(3,[]),(13,[]),(160966556467,[]),(3,[]),(35089829063,[]),(7,[]),(3,[]),(23,[]),(5,[]),(3,[]),(101792310467,[]),(11,[]),(3,[]),(5,[]),(13,[]),(3,[]),(19,[]),(99161094901,[]),(3,[]),(7,[]),(184233350887,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(170199139265,[]),(201028494655,[]),(3,[]),(13,[]),(19,[]),(3,[]),(174019065629,[]),(5,[]),(3,[]),(7,[]),(125862927013,[]),(3,[]),(5,[]),(11,[]),(3,[]),(256391284235,[]),(7,[]),(3,[]),(247880800565,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z211_1189 : safe 256593727 256241664 1 1189 64 :=
  scan_sound 256593727 256241664 1 1189 [(29,[]),(3,[]),(279963153191,[]),(5,[]),(3,[]),(11,[]),(205867153519,[]),(3,[]),(5,[]),(17,[]),(3,[]),(7,[]),(149174810923,[]),(3,[]),(112877208959,[]),(23,[]),(3,[]),(178251504713,[]),(5,[]),(3,[]),(34445966267,[]),(47819063569,[]),(3,[]),(5,[]),(122781722947,[]),(3,[]),(17,[]),(11,[]),(3,[]),(29,[]),(156307741087,[]),(3,[]),(7,[]),(5,[]),(3,[]),(135867428477,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(31,[]),(19,[]),(3,[]),(89454143339,[]),(176348275777,[]),(3,[]),(246025867925,[]),(5,[]),(3,[]),(166943052167,[]),(19,[]),(3,[]),(5,[]),(284634818767,[]),(3,[]),(31,[]),(256538532505,[]),(3,[]),(110583783725,[]),(7,[]),(3,[]),(13,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z211_1317 : safe 256593727 256241664 1 1317 64 :=
  scan_sound 256593727 256241664 1 1317 [(3,[]),(120140543657,[]),(236811832231,[]),(3,[]),(5,[]),(237337631089,[]),(3,[]),(11,[]),(31,[]),(3,[]),(7,[]),(13,[]),(3,[]),(17,[]),(5,[]),(3,[]),(19,[]),(7,[]),(3,[]),(5,[]),(23,[]),(3,[]),(48757006607,[]),(29,[]),(3,[]),(19,[]),(37,[]),(3,[]),(330041426123,[]),(5,[]),(3,[]),(7,[]),(195734785363,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(85781721337,[]),(3,[]),(23,[]),(5,[]),(3,[]),(47,[]),(17,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7,[]),(54991944145,[]),(3,[]),(85330375589,[]),(13,[]),(3,[]),(152798994455,[]),(5,[]),(3,[]),(176855109857,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z211_1445 : safe 256593727 256241664 1 1445 64 :=
  scan_sound 256593727 256241664 1 1445 [(5,[]),(350752087849,[]),(3,[]),(39302206781,[]),(236360553883,[]),(3,[]),(31,[]),(224323259077,[]),(3,[]),(7,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(7,[]),(3,[]),(247,[]),(122408800861,[]),(3,[]),(31,[]),(252292477327,[]),(3,[]),(54451540547,[]),(5,[]),(3,[]),(303531257837,[]),(19,[]),(3,[]),(5,[]),(11,[]),(3,[]),(385901233001,[]),(17,[]),(3,[]),(37,[]),(7,[]),(3,[]),(21060202757,[]),(5,[]),(3,[]),(11,[]),(147668437261,[]),(3,[]),(5,[]),(29,[]),(3,[]),(23,[]),(349034291593,[]),(3,[]),(7,[]),(31,[]),(3,[]),(66792712655,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(263531811169,[]),(3,[]),(100728188597,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z211_1573 : safe 256593727 256241664 1 1573 64 :=
  scan_sound 256593727 256241664 1 1573 [(11,[]),(3,[]),(19,[]),(263917812157,[]),(3,[]),(171512855153,[]),(5,[]),(3,[]),(7,[]),(37,[]),(3,[]),(5,[]),(47,[]),(3,[]),(221778134783,[]),(7,[]),(3,[]),(75682592201,[]),(23,[]),(3,[]),(25297166651,[]),(5,[]),(3,[]),(320177296997,[]),(201881376451,[]),(3,[]),(5,[]),(332321277037,[]),(3,[]),(7,[]),(23,[]),(3,[]),(13,[]),(11,[]),(3,[]),(31,[]),(5,[]),(3,[]),(17,[]),(13,[]),(3,[]),(5,[]),(11405087479,[]),(3,[]),(11,[]),(13,[]),(3,[]),(289739933717,[]),(379589490547,[]),(3,[]),(7,[]),(5,[]),(3,[]),(23,[]),(41,[]),(3,[]),(5,[]),(7,[]),(3,[]),(19,[]),(278576248843,[]),(3,[]),(65141189471,[]),(166329584437,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z211_1701 : safe 256593727 256241664 1 1701 64 :=
  scan_sound 256593727 256241664 1 1701 [(3,[]),(13,[]),(5,[]),(3,[]),(19,[]),(29,[]),(3,[]),(5,[]),(17,[]),(3,[]),(90820560695,[]),(188179474381,[]),(3,[]),(11,[]),(7,[]),(3,[]),(121465881011,[]),(5,[]),(3,[]),(37,[]),(13,[]),(3,[]),(5,[]),(437,[]),(3,[]),(17,[]),(8929662295,[]),(3,[]),(7,[]),(28747661857,[]),(3,[]),(41,[]),(5,[]),(3,[]),(29,[]),(7,[]),(3,[]),(5,[]),(443650441903,[]),(3,[]),(13,[]),(150034537081,[]),(3,[]),(284272751117,[]),(45913176427,[]),(3,[]),(11,[]),(5,[]),(3,[]),(7,[]),(37724803975,[]),(3,[]),(5,[]),(13,[]),(3,[]),(441782360357,[]),(7,[]),(3,[]),(23,[]),(17,[]),(3,[]),(19,[]),(5,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z211_1829 : safe 256593727 256241664 1 1829 64 :=
  scan_sound 256593727 256241664 1 1829 [(31,[]),(467525523625,[]),(3,[]),(5,[]),(11,[]),(3,[]),(7,[]),(19,[]),(3,[]),(229369112249,[]),(43,[]),(3,[]),(17,[]),(5,[]),(3,[]),(11,[]),(19,[]),(3,[]),(5,[]),(361473073117,[]),(3,[]),(13,[]),(430457209615,[]),(3,[]),(78977802179,[]),(47,[]),(3,[]),(7,[]),(5,[]),(3,[]),(247200848927,[]),(31,[]),(3,[]),(5,[]),(7,[]),(3,[]),(475453993307,[]),(11,[]),(3,[]),(334533850757,[]),(23,[]),(3,[]),(50320557047,[]),(5,[]),(3,[]),(19,[]),(17,[]),(3,[]),(5,[]),(41,[]),(3,[]),(23,[]),(286620762235,[]),(3,[]),(13,[]),(7,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(239233520353,[]),(3,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z211_1957 : safe 256593727 256241664 1 1957 64 :=
  scan_sound 256593727 256241664 1 1957 [(19,[]),(3,[]),(37,[]),(13,[]),(3,[]),(7,[]),(11,[]),(3,[]),(47,[]),(5,[]),(3,[]),(504624074957,[]),(7,[]),(3,[]),(5,[]),(401795903317,[]),(3,[]),(11,[]),(10481555527,[]),(3,[]),(428749350587,[]),(195628344337,[]),(3,[]),(472464800741,[]),(5,[]),(3,[]),(7,[]),(118560965101,[]),(3,[]),(5,[]),(437841108127,[]),(3,[]),(43,[]),(7,[]),(3,[]),(13,[]),(417646329307,[]),(3,[]),(19,[]),(5,[]),(3,[]),(97532889977,[]),(13,[]),(3,[]),(5,[]),(23,[]),(3,[]),(7,[]),(13,[]),(3,[]),(11,[]),(29,[]),(3,[]),(248098270289,[]),(5,[]),(3,[]),(23,[]),(19,[]),(3,[]),(5,[]),(31,[]),(3,[]),(327892249823,[]),(470037700789,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z211_2085 : safe 256593727 256241664 1 2085 51 :=
  scan_sound 256593727 256241664 1 2085 [(3,[]),(101115341225,[]),(19,[]),(3,[]),(7,[]),(5,[]),(3,[]),(463425268037,[]),(11,[]),(3,[]),(5,[]),(7,[]),(3,[]),(346971555713,[]),(198820440319,[]),(3,[]),(29,[]),(13,[]),(3,[]),(11,[]),(5,[]),(3,[]),(274639741967,[]),(13,[]),(3,[]),(5,[]),(32714469079,[]),(3,[]),(61573589963,[]),(495771730849,[]),(3,[]),(19,[]),(7,[]),(3,[]),(118151756519,[]),(5,[]),(3,[]),(17,[]),(1081,[]),(3,[]),(5,[]),(11,[]),(3,[]),(13,[]),(41,[]),(3,[]),(7,[]),(278441622037,[]),(3,[]),(37,[]),(5,[])] (by decide)
private lemma blocked211 : barrier 256593727 256241664 1 := block (n:=819) (join (join (join z211_549 (join z211_677 z211_805)) (join z211_933 (join z211_1061 z211_1189))) (join (join z211_1317 (join z211_1445 z211_1573)) (join (join z211_1701 z211_1829) (join z211_1957 z211_2085)))) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z212_549 : safe 256593727 256241664 2 549 64 :=
  scan_sound 256593727 256241664 2 549 [(3,[]),(19,[]),(7,[]),(3,[]),(22524674016871,[]),(13,[]),(3,[]),(31,[]),(5,[]),(3,[]),(71750963651695,[]),(29282658698263,[]),(3,[]),(5,[]),(19,[]),(3,[]),(7,[]),(11,[]),(3,[]),(85726470461047,[]),(19,[]),(3,[]),(23637051581023,[]),(5,[]),(3,[]),(44211787701583,[]),(13,[]),(3,[]),(5,[]),(13,[]),(3,[]),(13,[]),(51127490288215,[]),(3,[]),(36832247509711,[]),(19,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(97207114342159,[]),(3,[]),(5,[]),(7,[]),(3,[]),(13989535741375,[]),(85966651501447,[]),(3,[]),(51651022673647,[]),(11,[]),(3,[]),(247,[]),(5,[]),(3,[]),(13,[]),(103858784115511,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(7761318525439,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z212_677 : safe 256593727 256241664 2 677 19 :=
  scan_sound 256593727 256241664 2 677 [(95524893983959,[]),(7,[]),(3,[]),(2216488076983,[]),(5,[]),(3,[]),(13,[]),(19,[]),(3,[]),(5,[]),(17,[]),(3,[]),(54199757263879,[]),(19,[]),(3,[]),(7,[]),(35465223964183,[]),(3,[]),(23,[])] (by decide)
private lemma blocked212 : barrier 256593727 256241664 2 := block (n:=83) (join z212_549 z212_677) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z221_549 : safe 12059905169 12048696576 1 549 64 :=
  scan_sound 12059905169 12048696576 1 549 [(3,[]),(19,[]),(7,[]),(3,[]),(31,[]),(13,[]),(3,[]),(47,[]),(5,[]),(3,[]),(19,[]),(13,[]),(3,[]),(5,[]),(5834873875505,[]),(3,[]),(7,[]),(11,[]),(3,[]),(2458678377139,[]),(19,[]),(3,[]),(1133761223713,[]),(5,[]),(3,[]),(949820682871,[]),(6943181895641,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(983949245213,[]),(3,[]),(2973709321417,[]),(31,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(6397691001431,[]),(3,[]),(5,[]),(7,[]),(3,[]),(4876963889137,[]),(23,[]),(3,[]),(1475569796935,[]),(11,[]),(3,[]),(621961103989,[]),(5,[]),(3,[]),(4121426887531,[]),(6042945575789,[]),(3,[]),(5,[]),(23,[]),(3,[]),(11,[]),(5218540418513,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z221_677 : safe 12059905169 12048696576 1 677 64 :=
  scan_sound 12059905169 12048696576 1 677 [(4403847724765,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(13,[]),(7912807290443,[]),(3,[]),(5,[]),(17,[]),(3,[]),(13,[]),(19,[]),(3,[]),(7,[]),(1420866935741,[]),(3,[]),(23,[]),(5,[]),(3,[]),(1269893412031,[]),(7,[]),(3,[]),(5,[]),(13,[]),(3,[]),(17,[]),(5275656753317,[]),(3,[]),(11,[]),(1438347968411,[]),(3,[]),(31,[]),(5,[]),(3,[]),(7,[]),(47,[]),(3,[]),(5,[]),(4091372240909,[]),(3,[]),(5432842154809,[]),(7,[]),(3,[]),(13,[]),(7590682921841,[]),(3,[]),(6669027753853,[]),(5,[]),(3,[]),(19,[]),(11,[]),(3,[]),(5,[]),(5167685354219,[]),(3,[]),(7,[]),(13,[]),(3,[]),(19,[]),(17,[]),(3,[]),(11,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z221_805 : safe 12059905169 12048696576 1 805 64 :=
  scan_sound 12059905169 12048696576 1 805 [(5,[]),(3,[]),(63002624521,[]),(2928535395539,[]),(3,[]),(5,[]),(19,[]),(3,[]),(7459834699213,[]),(9051195494807,[]),(3,[]),(23,[]),(7938336211781,[]),(3,[]),(7,[]),(5,[]),(3,[]),(5156960759431,[]),(29,[]),(3,[]),(5,[]),(7,[]),(3,[]),(23,[]),(5332561855661,[]),(3,[]),(13,[]),(669625042211,[]),(3,[]),(7336612743727,[]),(5,[]),(3,[]),(11,[]),(13,[]),(3,[]),(5,[]),(673109437589,[]),(3,[]),(8023204625665,[]),(13,[]),(3,[]),(941024397655,[]),(7,[]),(3,[]),(19,[]),(5,[]),(3,[]),(29,[]),(17,[]),(3,[]),(5,[]),(9387412628339,[]),(3,[]),(19,[]),(11,[]),(3,[]),(7,[]),(23,[]),(3,[]),(13,[]),(5,[]),(3,[]),(31,[]),(7,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z221_933 : safe 12059905169 12048696576 1 933 64 :=
  scan_sound 12059905169 12048696576 1 933 [(3,[]),(5,[]),(9029067675017,[]),(3,[]),(9599037282901,[]),(23,[]),(3,[]),(8327573821771,[]),(13,[]),(3,[]),(7677159662713,[]),(5,[]),(3,[]),(7,[]),(31,[]),(3,[]),(5,[]),(3142034177543,[]),(3,[]),(6181542958387,[]),(7,[]),(3,[]),(11535748419745,[]),(11,[]),(3,[]),(1319206766839,[]),(5,[]),(3,[]),(23,[]),(31,[]),(3,[]),(5,[]),(3581064293789,[]),(3,[]),(7,[]),(17,[]),(3,[]),(19,[]),(10405587049601,[]),(3,[]),(13,[]),(5,[]),(3,[]),(1635977227651,[]),(6756029406341,[]),(3,[]),(5,[]),(13,[]),(3,[]),(5301663264199,[]),(47,[]),(3,[]),(17,[]),(13,[]),(3,[]),(7,[]),(5,[]),(3,[]),(1234965674521,[]),(11691938915939,[]),(3,[]),(5,[]),(7,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z221_1061 : safe 12059905169 12048696576 1 1061 64 :=
  scan_sound 12059905169 12048696576 1 1061 [(1619729337181,[]),(19,[]),(3,[]),(11,[]),(640195605461,[]),(3,[]),(29,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(6097507933007,[]),(3,[]),(13,[]),(9580689856061,[]),(3,[]),(11620789482217,[]),(7,[]),(3,[]),(23,[]),(5,[]),(3,[]),(8499711826861,[]),(11,[]),(3,[]),(5,[]),(13,[]),(3,[]),(19,[]),(7670398301723,[]),(3,[]),(7,[]),(4833141578441,[]),(3,[]),(11,[]),(5,[]),(3,[]),(17,[]),(7,[]),(3,[]),(5,[]),(31,[]),(3,[]),(4177372712719,[]),(13210766299121,[]),(3,[]),(13,[]),(19,[]),(3,[]),(5747821484659,[]),(5,[]),(3,[]),(7,[]),(12405324210539,[]),(3,[]),(5,[]),(11,[]),(3,[]),(10779495043813,[]),(7,[]),(3,[]),(7608769756123,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z221_1189 : safe 12059905169 12048696576 1 1189 64 :=
  scan_sound 12059905169 12048696576 1 1189 [(29,[]),(3,[]),(10698699816073,[]),(5,[]),(3,[]),(11,[]),(2315900538305,[]),(3,[]),(5,[]),(17,[]),(3,[]),(7,[]),(8616956227013,[]),(3,[]),(7876345422769,[]),(23,[]),(3,[]),(11433989025031,[]),(5,[]),(3,[]),(12226145351221,[]),(12717044531903,[]),(3,[]),(5,[]),(7882811134253,[]),(3,[]),(17,[]),(11,[]),(3,[]),(29,[]),(12110630738321,[]),(3,[]),(7,[]),(5,[]),(3,[]),(13215862716691,[]),(13,[]),(3,[]),(5,[]),(7,[]),(3,[]),(31,[]),(19,[]),(3,[]),(1054154902405,[]),(2324392908431,[]),(3,[]),(9412185017467,[]),(5,[]),(3,[]),(15213327956521,[]),(19,[]),(3,[]),(5,[]),(6537344632673,[]),(3,[]),(31,[]),(11618866587575,[]),(3,[]),(1070391272803,[]),(7,[]),(3,[]),(13,[]),(5,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z221_1317 : safe 12059905169 12048696576 1 1317 64 :=
  scan_sound 12059905169 12048696576 1 1317 [(3,[]),(8968288446631,[]),(5614859154953,[]),(3,[]),(5,[]),(13738785134687,[]),(3,[]),(11,[]),(31,[]),(3,[]),(7,[]),(13,[]),(3,[]),(17,[]),(5,[]),(3,[]),(19,[]),(7,[]),(3,[]),(5,[]),(23,[]),(3,[]),(9358785319201,[]),(29,[]),(3,[]),(19,[]),(37,[]),(3,[]),(2413655451685,[]),(5,[]),(3,[]),(7,[]),(14707927320605,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(7,[]),(3,[]),(11,[]),(3259092848471,[]),(3,[]),(23,[]),(5,[]),(3,[]),(47,[]),(17,[]),(3,[]),(5,[]),(13,[]),(3,[]),(7,[]),(5864288257535,[]),(3,[]),(8803842093163,[]),(13,[]),(3,[]),(11717691725977,[]),(5,[]),(3,[]),(16423238028271,[]),(11,[]),(3,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z221_1445 : safe 12059905169 12048696576 1 1445 64 :=
  scan_sound 12059905169 12048696576 1 1445 [(5,[]),(1701474633767,[]),(3,[]),(12820678905427,[]),(14184692990549,[]),(3,[]),(31,[]),(173919593291,[]),(3,[]),(7,[]),(5,[]),(3,[]),(13,[]),(23,[]),(3,[]),(5,[]),(7,[]),(3,[]),(247,[]),(2147481197363,[]),(3,[]),(31,[]),(5017001679521,[]),(3,[]),(7235805268525,[]),(5,[]),(3,[]),(6815432913571,[]),(19,[]),(3,[]),(5,[]),(11,[]),(3,[]),(12585156700135,[]),(17,[]),(3,[]),(37,[]),(7,[]),(3,[]),(6343676407051,[]),(5,[]),(3,[]),(11,[]),(742850231171,[]),(3,[]),(5,[]),(29,[]),(3,[]),(23,[]),(3098867446727,[]),(3,[]),(7,[]),(31,[]),(3,[]),(6315955143265,[]),(5,[]),(3,[]),(13,[]),(7,[]),(3,[]),(5,[]),(6604102505327,[]),(3,[]),(13693640928859,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z221_1573 : safe 12059905169 12048696576 1 1573 64 :=
  scan_sound 12059905169 12048696576 1 1573 [(11,[]),(3,[]),(19,[]),(5336834402771,[]),(3,[]),(8794804574047,[]),(5,[]),(3,[]),(7,[]),(37,[]),(3,[]),(5,[]),(47,[]),(3,[]),(2446060455985,[]),(7,[]),(3,[]),(18115513410439,[]),(23,[]),(3,[]),(272587831477,[]),(5,[]),(3,[]),(14842448170411,[]),(10676767468973,[]),(3,[]),(5,[]),(997459235363,[]),(3,[]),(7,[]),(23,[]),(3,[]),(13,[]),(11,[]),(3,[]),(31,[]),(5,[]),(3,[]),(17,[]),(13,[]),(3,[]),(5,[]),(1556137956281,[]),(3,[]),(11,[]),(13,[]),(3,[]),(2136589222651,[]),(16182866860541,[]),(3,[]),(7,[]),(5,[]),(3,[]),(23,[]),(41,[]),(3,[]),(5,[]),(7,[]),(3,[]),(19,[]),(7724390625509,[]),(3,[]),(2287195198417,[]),(11599939434971,[])] (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z221_1701 : safe 12059905169 12048696576 1 1701 34 :=
  scan_sound 12059905169 12048696576 1 1701 [(3,[]),(13,[]),(5,[]),(3,[]),(19,[]),(29,[]),(3,[]),(5,[]),(17,[]),(3,[]),(2653137410425,[]),(7594610650307,[]),(3,[]),(11,[]),(7,[]),(3,[]),(15312428178877,[]),(5,[]),(3,[]),(37,[]),(13,[]),(3,[]),(5,[]),(437,[]),(3,[]),(17,[]),(19328241785177,[]),(3,[]),(7,[]),(10751494176431,[]),(3,[]),(41,[]),(5,[]),(3,[])] (by decide)
private lemma blocked221 : barrier 12059905169 12048696576 1 := block (n:=610) (join (join (join z221_549 z221_677) (join z221_805 (join z221_933 z221_1061))) (join (join z221_1189 z221_1317) (join z221_1445 (join z221_1573 z221_1701)))) (by decide)
private lemma blocked222 : barrier 12059905169 12048696576 2 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked231 : barrier 566815542943 566294077440 1 := common 13 (by decide) (by decide) (by decide)
private lemma blocked232 : barrier 566815542943 566294077440 2 := common 13 (by decide) (by decide) (by decide)
private lemma blocked311 : barrier 7954405537 7943749632 1 := common 13 (by decide) (by decide) (by decide)
private lemma blocked312 : barrier 7954405537 7943749632 2 := common 13 (by decide) (by decide) (by decide)
private lemma blocked321 : barrier 373857060239 373521727488 1 := common 13 (by decide) (by decide) (by decide)
private lemma blocked322 : barrier 373857060239 373521727488 2 := common 13 (by decide) (by decide) (by decide)
private lemma blocked331 : barrier 17571281831233 17555686686720 1 := common 13 (by decide) (by decide) (by decide)
private lemma blocked332 : barrier 17571281831233 17555686686720 2 := common 13 (by decide) (by decide) (by decide)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private lemma z411_549 : safe 246586571647 246256496640 1 549 49 :=
  scan_sound 246586571647 246256496640 1 549 [(3,[]),(19,[]),(7,[]),(3,[]),(31,[]),(13,[]),(3,[]),(47,[]),(5,[]),(3,[]),(19,[]),(13,[]),(3,[]),(5,[]),(52989509785279,[]),(3,[]),(7,[]),(11,[]),(3,[]),(100539331315229,[]),(19,[]),(3,[]),(114653763417551,[]),(5,[]),(3,[]),(113162443720217,[]),(145264677622423,[]),(3,[]),(5,[]),(19,[]),(3,[]),(13,[]),(14615884008211,[]),(3,[]),(140654744781479,[]),(31,[]),(3,[]),(7,[]),(5,[]),(3,[]),(17,[]),(132584710998073,[]),(3,[]),(5,[]),(7,[]),(3,[]),(85785984747263,[]),(23,[]),(3,[])] (by decide)
private lemma blocked411 : barrier 246586571647 246256496640 1 := block (n:=49) z411_549 (by decide)
private lemma blocked412 : barrier 246586571647 246256496640 2 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked421 : barrier 11589568867409 11579185685760 1 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked422 : barrier 11589568867409 11579185685760 2 := block (n:=0) (by intro i hi; omega) (by decide)
private lemma blocked431 : barrier 544709736768223 544226857574400 1 := common 13 (by decide) (by decide) (by decide)
private lemma blocked432 : barrier 544709736768223 544226857574400 2 := common 13 (by decide) (by decide) (by decide)

private def coinsG : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 47, 57, 65, 69, 93, 95, 115, 141, 155, 195, 235, 247, 285, 299, 345, 403, 437, 465, 589, 611, 705, 713, 741, 893, 897, 1081, 1209, 1235, 1311, 1457, 1495, 1767, 1833, 2015, 2139, 2185, 2679, 2945, 3055, 3243, 3565, 3705, 4371, 4465, 4485, 5405, 5681, 6045, 6555, 7285, 7657, 8835, 9165, 9269, 10695, 11609, 13395, 13547, 14053, 16215, 17043, 18941, 20539, 21855, 22971, 27683, 27807, 28405, 33511, 34827, 38285, 40641, 42159, 46345, 56823, 58045, 61617, 67735, 70265, 83049, 85215, 94705, 100533, 102695, 114855, 138415, 139035, 167555, 174135, 176111, 203205, 210795, 267007, 284115, 308085, 359879, 415245, 435643, 502665, 528333, 636709, 801021, 880555, 1079637, 1306929, 1335035, 1799395, 1910127, 2178215, 2641665, 3183545, 4005105, 5398185, 6534645, 8277217, 9550635, 24831651, 41386085]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certG : testChain 124158255 31 31 96000000 0 0 coinsG := by decide

set_option maxHeartbeats 1600000 in
private lemma boxG (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 549 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (e f a b c : ℕ) (he : 0 < e) (hf : 0 < f) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 85215*31^e*47^f*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  let V := 85215*31^e*47^f
  let m := p^a*(q^b*r^c)
  have em : n = V*m := by unfold n V m; ring
  rw [em] at top
  have vl : 124158255 ≤ V := Nat.mul_le_mul
    (Nat.mul_le_mul_left 85215 (Nat.le_self_pow he.ne' 31)) (Nat.le_self_pow hf.ne' 47)
  have ml : 549^3 ≤ m := by
    change 549*(549*549) ≤ _
    exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (Nat.mul_le_mul
      ((show 549 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) ((show 549 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
  have eh : e ≤ 4 := by
    by_contra! h
    have low : 85215*31^5*47 ≤ V := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) (Nat.le_self_pow hf.ne' _)
    exact (by decide : (10:ℕ)^21 ≤ 85215*31^5*47*549^3).not_gt (lt_of_le_of_lt (Nat.mul_le_mul low ml) top)
  have fh : f ≤ 3 := by
    by_contra! h
    have low : 85215*31*47^4 ≤ V := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.le_self_pow he.ne' _)) (Nat.pow_le_pow_right (by decide) h)
    exact (by decide : (10:ℕ)^21 ≤ 85215*31*47^4*549^3).not_gt (lt_of_le_of_lt (Nat.mul_le_mul low ml) top)
  have sum : a+b+c ≤ 4 := by
    by_contra! h
    have low : 549^5 ≤ m := by
      refine (Nat.pow_le_pow_right (by decide : 0 < 549) h).trans ?_
      rw [pow_add,pow_add,mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_left (by omega) _))
    exact (by decide : (10:ℕ)^21 ≤ 124158255*549^5).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
  have cop {x : ℕ} (X : x.Prime) (lo : 549 ≤ x) : V.Coprime x := by
    have sm {i : ℕ} (l : 0 < i) (h : i < 549) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun d => by have := Nat.le_of_dvd l d; omega)).symm
    have kk : Nat.Coprime 85215 x := by
      change Nat.Coprime (195*437) x
      exact Nat.Coprime.mul_left (sm (by decide) (by decide)) (sm (by decide) (by decide))
    exact (kk.mul_left ((sm (i:=31) (by decide) (by decide)).pow_left _)).mul_left
      ((sm (i:=47) (by decide) (by decide)).pow_left _)
  have sigV : sig (V*m) = 161280*sig (31^e)*sig (47^f)*(sig (p^a)*sig (q^b*r^c)) := by
    have copV : V.Coprime m := ((cop P hp).pow_right _).mul_right
      (((cop Q (by omega)).pow_right _).mul_right ((cop R (by omega)).pow_right _))
    have copP : (p^a).Coprime (q^b*r^c) := Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P Q).mpr (by omega)))
      (Nat.Coprime.pow_right _ ((Nat.coprime_primes P R).mpr (by omega))))
    have ss : sig 85215 = 161280 := by
      have h := sigK
      change sig (85215*31) = _ at h
      rw [sig_mul (by decide : Nat.Coprime 85215 31)] at h
      conv_lhs at h => rhs; rw [sig_prime (by norm_num : Nat.Prime 31)]
      exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+31 by decide) h
    rw [sig_mul copV]
    unfold V m
    rw [sig_mul (show Nat.Coprime (85215*31^e) (47^f) by
          apply Nat.Coprime.pow_right
          exact Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))),
        sig_mul (show Nat.Coprime 85215 (31^e) by apply Nat.Coprime.pow_right; decide),ss,sig_mul copP]
  have mult : 12 ∣ sig (V*m) := by
    rw [sigV]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
  have ne : sig (V*m) ≠ 2*(V*m)+30 := by
    intro eq
    rw [sigV] at eq
    have T : Nat.Prime 31 := by norm_num
    have U : Nat.Prime 47 := by norm_num
    unfold V m at eq top
    interval_cases e <;> interval_cases f
    · simp only [pow_one,sig_prime T,sig_prime U] at eq
      exact disallow P Q R hp hq hr ha hb hc sum top eq blocked111 blocked112
    · simp only [pow_one,sig_prime T,sig2 U] at eq
      exact disallow P Q R hp hq hr ha hb hc sum top eq blocked121 blocked122
    · simp only [pow_one,sig_prime T,sig3 U] at eq
      exact disallow P Q R hp hq hr ha hb hc sum top eq blocked131 blocked132
    · simp only [pow_one,sig2 T,sig_prime U] at eq
      exact disallow P Q R hp hq hr ha hb hc sum top eq blocked211 blocked212
    · simp only [sig2 T,sig2 U] at eq
      exact disallow P Q R hp hq hr ha hb hc sum top eq blocked221 blocked222
    · simp only [sig2 T,sig3 U] at eq
      exact disallow P Q R hp hq hr ha hb hc sum top eq blocked231 blocked232
    · simp only [pow_one,sig3 T,sig_prime U] at eq
      exact disallow P Q R hp hq hr ha hb hc sum top eq blocked311 blocked312
    · simp only [sig3 T,sig2 U] at eq
      exact disallow P Q R hp hq hr ha hb hc sum top eq blocked321 blocked322
    · simp only [sig3 T,sig3 U] at eq
      exact disallow P Q R hp hq hr ha hb hc sum top eq blocked331 blocked332
    · simp only [pow_one,sig4 T,sig_prime U] at eq
      exact disallow P Q R hp hq hr ha hb hc sum top eq blocked411 blocked412
    · simp only [sig4 T,sig2 U] at eq
      exact disallow P Q R hp hq hr ha hb hc sum top eq blocked421 blocked422
    · simp only [sig4 T,sig3 U] at eq
      exact disallow P Q R hp hq hr ha hb hc sum top eq blocked431 blocked432

  let M := 31^(e-1)*47^(f-1)*m
  have en : V*m = 124158255*M := by
    unfold V M
    conv_lhs => rw [← Nat.sub_add_cancel he,← Nat.sub_add_cancel hf,pow_succ,pow_succ]
    ring
  rw [em,en] at hw hd
  rw [en] at mult top ne
  have small : M < 3000000*3000000 := by clear * - top; omega
  have dm : m ≤ M := Nat.le_mul_of_pos_left _ (by positivity)
  have le : r ≤ 3000000*p := by
    have lc : 549*(549*r) ≤ m := Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _))
      (Nat.mul_le_mul ((show 549 ≤ q by omega).trans (Nat.le_self_pow hb.ne' _)) (Nat.le_self_pow hc.ne' _))
    clear * - lc hp dm small; omega
  have pw : p ≤ 3000000 := by
    have lc : p*(p*549) ≤ m := Nat.mul_le_mul (Nat.le_self_pow ha.ne' _)
      (Nat.mul_le_mul ((show p ≤ q by omega).trans (Nat.le_self_pow hb.ne' _))
        ((show 549 ≤ r by omega).trans (Nat.le_self_pow hc.ne' _)))
    by_contra! h
    have v := (Nat.mul_le_mul h (Nat.mul_le_mul_right 549 h)).trans lc
    clear * - v dm small; omega
  have bound : bounded (3000000*p) M := bound_prod
    (bound_prod (bound_pwr (by norm_num : Nat.Prime 31) (by omega) _)
      (bound_pwr (by norm_num : Nat.Prime 47) (by omega) _))
    (bound_prod (bound_pwr P (by omega) _) (bound_prod (bound_pwr Q (by omega) _) (bound_pwr R le _)))
  have dp : p ∣ M := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
  have cp {x : ℕ} (X : x.Prime) (lo : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (24831651*M).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide)))
      (((cp P (by omega)).pow_left _).mul_left (((cp Q (by omega)).pow_left _).mul_left ((cp R (by omega)).pow_left _))))
  have rel : 124158255*M = 24831651*M*5 := by ring
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
    coinsG certG start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo h
  have oddN : Odd (24831651*M) := (show Odd 24831651 by decide).mul
    ((((show Odd 31 by decide).pow).mul (show Odd 47 by decide).pow).mul
      ((P.odd_of_ne_two (by omega)).pow.mul
        ((Q.odd_of_ne_two (by omega)).pow.mul (R.odd_of_ne_two (by omega)).pow)))
  rcases smallB pos h6 lo h oddN mult ne with rfl|rfl
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{5,13},by decide,by decide⟩

private lemma caseG :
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
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, false), (47, 1, false)] 549 3 (10 ^ 21) := by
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
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain rfl := List.length_eq_zero_iff.mp hl3
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,_,ha,hq,_,Q,_,hb,hr,_,R,_,hc,_⟩
  have eq0 : 1 = e0 := g0 rfl
  subst e0
  have eq1 : 1 = e1 := g1 rfl
  subst e1
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  have eq3 : 1 = e3 := g3 rfl
  subst e3
  have eq4 : 1 = e4 := g4 rfl
  subst e4
  intro n top hw hd
  have en : n = 85215*31^e5*47^e6*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxG p q r P Q R hp hq hr e5 e6 a b c he5 he6 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H4 := caseG
