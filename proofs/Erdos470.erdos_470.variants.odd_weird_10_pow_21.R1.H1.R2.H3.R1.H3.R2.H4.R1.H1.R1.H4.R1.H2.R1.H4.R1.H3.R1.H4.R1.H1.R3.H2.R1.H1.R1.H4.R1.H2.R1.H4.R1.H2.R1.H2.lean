import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
/-
Erdős 470, a case of Fang's bound (arXiv:2207.12906).
Astra 6.3 Medium, adapting the team's maximal subset-sum band argument.
The size constraint leaves a squarefree tail of three primes.
Excess 22 fails modulo 3. Excess 2 forces the tail product into a short
progression since its divisor sum is a multiple of eight. Each term
fails a modular test or has an inadmissibly small divisor.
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

private lemma extendChain {B K L S M W : ℕ} {z : Finset ℕ}
    (includeCoin : ∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
    (init : K+2*L ≤ wt z) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (mx : bounded W M) (hp : 0 < M) : S*M ≤ wt z := by
  suffices ∀ v, v ∣ M → S*v ≤ wt z from this M (dvd_refl _)
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have vp := Nat.pos_of_dvd_of_pos hv hp
    refine chain includeCoin hv vp ?_ ds cert
    by_cases one : v = 1
    · simpa [one] using init
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd one
    have lim := mx p pr (dvd_trans dv hv)
    obtain ⟨u,rfl⟩ := dv
    have up := Nat.pos_of_mul_pos_left vp
    have ul : u < p*u := by simpa using Nat.mul_lt_mul_of_pos_right pr.one_lt up
    have sm := ih u ul (dvd_trans (dvd_mul_left _ _) hv)
    have t := Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step)
    rw [add_mul,mul_assoc] at t
    have extra := Nat.mul_le_mul_left (2*L) (show 1 ≤ u from up)
    rw [mul_one] at extra
    omega

private lemma concludeBand {B K L S M W A : ℕ}
    (rel : B*M = A*25) (cop : A.Coprime 25) 
    (mx : bounded W M) (step : K*W+2*L ≤ S)
    (ds : List ℕ) (cert : testChain B K L S 0 0 ds)
    (b : Finset ℕ) (sb : ∀ d ∈ b, d ∣ B) (hb : band b L) (wi : K+2*L ≤ wt b)
    (cap : 12*B+25*L ≤ 25*S)
    (small : ∀ E : ℕ, 0 < E → E < L → 2*A*25+E = sig (A*25) → hits b E)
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
  have full := extendChain closed (wi.trans (maxz b hmc)) step ds cert mx mp
  have abundant : B*M < wt (B*M).properDivisors := hw.1
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le abundant.le
  have he : 2*A*25+E = sig (A*25) := by
    unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
    unfold wt at hE
    omega
  have val := he
  rw [sig_mul cop,show sig 25 = 31 by decide] at val
  have defA := sig_def np (by decide : 1 < 25) (show A*25 ∣ B*M by rw [rel]) defi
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

private def possible (m v a : ℕ) : Prop :=
  ∃ x y z : Fin a, x.val ≠ 0 ∧ y.val ≠ 0 ∧ z.val ≠ 0 ∧
    x.val*y.val*z.val%a = m%a ∧ ((1+x.val)*(1+y.val)*(1+z.val))%a = v%a

private instance (m v a : ℕ) : Decidable (possible m v a) := by
  unfold possible
  infer_instance

private lemma fits {p q r a : ℕ} (a2 : 2 ≤ a) (ap : a < p) (aq : a < q) (ar : a < r)
    (P : p.Prime) (Q : q.Prime) (R : r.Prime) :
    possible (p*q*r) ((1+p)*(1+q)*(1+r)) a := by
  have h : 0 < a := by omega
  have nz {x : ℕ} (X : x.Prime) (ax : a < x) : x%a ≠ 0 := by
    intro e
    have := (Nat.dvd_prime X).mp (Nat.dvd_of_mod_eq_zero e)
    omega
  refine ⟨⟨p%a,Nat.mod_lt _ h⟩,⟨q%a,Nat.mod_lt _ h⟩,⟨r%a,Nat.mod_lt _ h⟩,
    nz P ap,nz Q aq,nz R ar,?_,?_⟩
  · change p%a*(q%a)*(r%a)%a = _
    simp only [Nat.mul_mod,Nat.mod_mod]
  · change (1+p%a)*(1+q%a)*(1+r%a)%a = _
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]

private lemma rough {p q r a : ℕ} (a2 : 2 ≤ a) (ap : a < p) (aq : a < q) (ar : a < r)
    (P : p.Prime) (Q : q.Prime) (R : r.Prime) : ¬ a ∣ p*q*r := by
  have cp {x : ℕ} (X : x.Prime) (ax : a < x) : a.Coprime x :=
    (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by omega : 0 < a) h; omega)).symm
  have co := ((cp P ap).mul_right (cp Q aq)).mul_right (cp R ar)
  intro h
  have := Nat.eq_one_of_dvd_coprimes co (dvd_refl a) h
  omega

private def start : Finset ℕ := {1,3,5,9,11,15,25,33}
private lemma initial : band start 23 := by
  intro i lo hi
  change i+23 ≤ 102 at hi
  have u : i ≤ 79 := by omega
  interval_cases i
  · exact ⟨{3,5,15},by decide,by decide⟩
  · exact ⟨{9,15},by decide,by decide⟩
  · exact ⟨{25},by decide,by decide⟩
  · exact ⟨{1,25},by decide,by decide⟩
  · exact ⟨{1,11,15},by decide,by decide⟩
  · exact ⟨{3,25},by decide,by decide⟩
  · exact ⟨{1,3,25},by decide,by decide⟩
  · exact ⟨{5,25},by decide,by decide⟩
  · exact ⟨{1,5,25},by decide,by decide⟩
  · exact ⟨{1,5,11,15},by decide,by decide⟩
  · exact ⟨{33},by decide,by decide⟩
  · exact ⟨{1,33},by decide,by decide⟩
  · exact ⟨{1,9,25},by decide,by decide⟩
  · exact ⟨{3,33},by decide,by decide⟩
  · exact ⟨{1,3,33},by decide,by decide⟩
  · exact ⟨{5,33},by decide,by decide⟩
  · exact ⟨{1,5,33},by decide,by decide⟩
  · exact ⟨{15,25},by decide,by decide⟩
  · exact ⟨{1,15,25},by decide,by decide⟩
  · exact ⟨{9,33},by decide,by decide⟩
  · exact ⟨{1,9,33},by decide,by decide⟩
  · exact ⟨{11,33},by decide,by decide⟩
  · exact ⟨{1,11,33},by decide,by decide⟩
  · exact ⟨{1,3,9,33},by decide,by decide⟩
  · exact ⟨{3,11,33},by decide,by decide⟩
  · exact ⟨{15,33},by decide,by decide⟩
  · exact ⟨{1,15,33},by decide,by decide⟩
  · exact ⟨{1,5,11,33},by decide,by decide⟩
  · exact ⟨{3,15,33},by decide,by decide⟩
  · exact ⟨{1,3,15,33},by decide,by decide⟩
  · exact ⟨{5,15,33},by decide,by decide⟩
  · exact ⟨{1,5,15,33},by decide,by decide⟩
  · exact ⟨{1,3,11,15,25},by decide,by decide⟩
  · exact ⟨{3,5,15,33},by decide,by decide⟩
  · exact ⟨{9,15,33},by decide,by decide⟩
  · exact ⟨{25,33},by decide,by decide⟩
  · exact ⟨{1,25,33},by decide,by decide⟩
  · exact ⟨{1,11,15,33},by decide,by decide⟩
  · exact ⟨{3,25,33},by decide,by decide⟩
  · exact ⟨{1,3,25,33},by decide,by decide⟩
  · exact ⟨{5,25,33},by decide,by decide⟩
  · exact ⟨{1,5,25,33},by decide,by decide⟩
  · exact ⟨{1,5,11,15,33},by decide,by decide⟩
  · exact ⟨{3,5,25,33},by decide,by decide⟩
  · exact ⟨{9,25,33},by decide,by decide⟩
  · exact ⟨{1,9,25,33},by decide,by decide⟩
  · exact ⟨{11,25,33},by decide,by decide⟩
  · exact ⟨{1,11,25,33},by decide,by decide⟩
  · exact ⟨{1,3,9,25,33},by decide,by decide⟩
  · exact ⟨{3,11,25,33},by decide,by decide⟩
  · exact ⟨{15,25,33},by decide,by decide⟩
  · exact ⟨{1,15,25,33},by decide,by decide⟩
  · exact ⟨{1,5,11,25,33},by decide,by decide⟩
  · exact ⟨{3,15,25,33},by decide,by decide⟩
  · exact ⟨{1,3,15,25,33},by decide,by decide⟩
  · exact ⟨{5,15,25,33},by decide,by decide⟩
  · exact ⟨{1,5,15,25,33},by decide,by decide⟩


private def suitable (m v : ℕ) : Prop :=
  8 ∣ v ∧ (∀ i, 2 ≤ i → i < 2053 → possible m v i) ∧
  (∀ i, 2 ≤ i → i < 2053 → ¬ i ∣ m)

private lemma rem22 {N D m v : ℕ} (a : 3 ∣ N) (b : D%3=1) (u : suitable m v)
    (h : D*v = 2*(N*m)+22) : False := by
  have dv : 3 ∣ 2*(N*m) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left a _) _
  have eq : v%3=1 := by
    have w := congrArg (· % 3) h
    change D*v%3 = (2*(N*m)+22)%3 at w
    rw [Nat.mul_mod D, b,one_mul,Nat.mod_mod,Nat.add_mod,Nat.mod_eq_zero_of_dvd dv] at w
    exact w
  obtain ⟨x,y,z,hx,hy,hz,_,hxyz⟩ := u.2.1 3 (by decide) (by decide)
  rw [eq] at hxyz
  exact (by decide : ∀ x y z : Fin 3, x.val ≠ 0 → y.val ≠ 0 → z.val ≠ 0 →
    (1+x.val)*(1+y.val)*(1+z.val)%3 ≠ 1) x y z hx hy hz hxyz

private lemma sigBase : sig 1824075 = 3644732 := by
  change sig (9*25*121*67) = _
  rw [sig_mul (by decide : Nat.Coprime (9*25*121) 67),
      sig_mul (by decide : Nat.Coprime (9*25) 121),
      sig_mul (by decide : Nat.Coprime 9 25)]
  rw [show sig 9 = 13 by decide,show sig 25 = 31 by decide, show sig 121 = 133 by decide, sig_prime (by norm_num : Nat.Prime 67)]

set_option maxHeartbeats 1200000 in
private lemma closeD {t N D A S : ℕ} (T : t.Prime) (tl : 2053 ≤ t)
    (base : N = 1824075*t) (div : N = A*25) (cop : A.Coprime 25)
    (sigN : D = 3644732*(1+t)) (d4 : 4 ∣ D) (d3 : 3 ∣ N) (b3 : D%3=1)
    (no2 : ∀ m v, N*m < 10^21 → suitable m v → D*v = 2*(N*m)+2 → False)
    (ds : List ℕ) (cert : testChain N 56 23 S 0 0 ds)
    (step : 56*100000+2*23 ≤ S) (cap : 12*N+25*23 ≤ 25*S)
    (sb : ∀ d ∈ start, d ∣ N)
    (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : t+2 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (e a b c : ℕ) (he : 0 < e) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 1824075*t^e*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  have sum : e+a+b+c ≤ 4 := by
    by_contra! h
    have low : 1824075*2053^5 ≤ n := by
      refine (Nat.mul_le_mul_left 1824075 (Nat.pow_le_pow_right (by decide : 0 < 2053) h)).trans ?_
      rw [pow_add,pow_add,pow_add,← mul_assoc,← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left tl _)) (Nat.pow_le_pow_left (by clear * - tl hp hq hr; omega) _))
        (Nat.pow_le_pow_left (by clear * - tl hp hq hr; omega) _)) (Nat.pow_le_pow_left (by clear * - tl hp hq hr; omega) _)
    clear * - top low; omega
  obtain ⟨rfl,rfl,rfl,rfl⟩ : e=1 ∧ a=1 ∧ b=1 ∧ c=1 := by clear * - sum ha hb hc he; omega
  let m := p*q*r
  let v := (1+p)*(1+q)*(1+r)
  have eq : n = N*m := by simp only [n,m,base,pow_one]; ring
  rw [eq] at top hw hd
  have tr : r ≤ 100000 := by
    have hN : 3744825975 ≤ N := by clear * - tl base; omega
    have hM : 2053*2053*r ≤ m :=
      Nat.mul_le_mul_right r (Nat.mul_le_mul (by clear * - tl hp hq hr; omega) (by clear * - tl hp hq hr; omega))
    have h := lt_of_le_of_lt (Nat.mul_le_mul hN hM) top
    clear * - h; omega
  have bd {x : ℕ} (X : x.Prime) (b : x ≤ 100000) : bounded 100000 x := by
    simpa using bound_pwr X b 1
  have br : bounded 100000 m := bound_prod (bound_prod (bd P (by clear * - tl hp hq hr tr; omega)) (bd Q (by clear * - tl hp hq hr tr; omega))) (bd R tr)
  have cp {x : ℕ} (X : x.Prime) (b : 25 < x) : x.Coprime 25 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 25) h; clear * - this b; omega)
  have co : (A*m).Coprime 25 := cop.mul_left
    (((cp P (by clear * - tl hp hq hr tr; omega)).mul_left (cp Q (by clear * - tl hp hq hr tr; omega))).mul_left (cp R (by clear * - tl hp hq hr tr; omega)))
  have rel : N*m = A*m*25 := by rw [div]; ring
  have C {x : ℕ} (X : x.Prime) (b : 2053 ≤ x) : Nat.Coprime 1824075 x := by
    have c {i : ℕ} (lo : 0 < i) (hi : i ≤ 67) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd lo h; clear * - this b hi; omega)).symm
    change Nat.Coprime (9*25*11*11*67) x
    exact ((((c (i:=9) (by decide) (by decide)).mul_left (c (i:=25) (by decide) (by decide))).mul_left (c (i:=11) (by decide) (by decide))).mul_left (c (i:=11) (by decide) (by decide))).mul_left (c (i:=67) (by decide) (by decide))
  have CN {x : ℕ} (X : x.Prime) (b : t < x) : N.Coprime x := by
    rw [base]; exact (C X (by clear * - tl b; omega)).mul_left ((Nat.coprime_primes T X).mpr b.ne)
  have sigV : sig (N*m) = D*v := by
    have cm : N.Coprime m := ((CN P (by clear * - tl hp hq hr tr; omega)).mul_right (CN Q (by clear * - tl hp hq hr tr; omega))).mul_right (CN R (by clear * - tl hp hq hr tr; omega))
    have cpr := (Nat.coprime_primes P R).mpr (show p ≠ r by clear * - hq hr; omega)
    have cqr := (Nat.coprime_primes Q R).mpr (show q ≠ r by clear * - hr; omega)
    have cpq := (Nat.coprime_primes P Q).mpr (show p ≠ q by clear * - hq; omega)
    rw [sig_mul cm,base,sig_mul (C T tl),sigBase,sig_prime T,sigN]
    unfold m v
    rw [sig_mul (cpr.mul_left cqr),sig_mul cpq,sig_prime P,sig_prime Q,sig_prime R]
  have su : suitable m v := by
    have two {x : ℕ} (X : x.Prime) (b : 2 < x) : 2 ∣ 1+x := by
      obtain ⟨w,hw⟩ := X.odd_of_ne_two b.ne'
      clear * - hw; omega
    exact ⟨Nat.mul_dvd_mul (Nat.mul_dvd_mul (two P (by clear * - tl hp hq hr tr; omega)) (two Q (by clear * - tl hp hq hr tr; omega))) (two R (by clear * - tl hp hq hr tr; omega)),
      fun _ i j => fits i (by clear * - tl hp hq hr j; omega) (by clear * - tl hp hq hr j; omega) (by clear * - tl hp hq hr j; omega) P Q R,
      fun _ i j => rough i (by clear * - tl hp hq hr j; omega) (by clear * - tl hp hq hr j; omega) (by clear * - tl hp hq hr j; omega) P Q R⟩
  refine concludeBand rel co br step ds cert start sb initial (by decide) cap ?_ hw hd
  intro E pos lo h
  rw [mul_assoc,← rel,sigV] at h
  have oddN : Odd (N*m) := by
    rw [base]
    exact ((show Odd 1824075 by decide).mul (T.odd_of_ne_two (by clear * - tl hp hq hr tr; omega))).mul
      (((P.odd_of_ne_two (by clear * - tl hp hq hr tr; omega)).mul (Q.odd_of_ne_two (by clear * - tl hp hq hr tr; omega))).mul (R.odd_of_ne_two (by clear * - tl hp hq hr tr; omega)))
  obtain ⟨w,hw⟩ := oddN
  have d : 4 ∣ D*v := dvd_mul_of_dvd_left d4 _
  rcases show E=2 ∨ E=6 ∨ E=10 ∨ E=14 ∨ E=18 ∨ E=22 by clear * - pos lo h d hw; omega with rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (no2 m v top su h.symm)
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{1,9},by decide,by decide⟩
  · exact ⟨{3,11},by decide,by decide⟩
  · exact ⟨{3,15},by decide,by decide⟩
  · exact False.elim (rem22 d3 b3 su h.symm)

private lemma rangeBound {N M v z m : ℕ} (tiny : 0 < v) (rel : m+v = M*z)
    (top : N*m < 10^21) (b : ℕ)
    (limit : 10^21 + N*v ≤ N*(M*(b+1))) : 1 ≤ z ∧ z ≤ b := by
  constructor
  · by_contra! f; rw [show z=0 by omega,mul_zero] at rel; omega
  · by_contra! f
    have rhs := Nat.mul_le_mul_left N (Nat.mul_le_mul_left M (show b+1 ≤ z from f))
    rw [← rel,mul_add N m v] at rhs
    omega


set_option maxHeartbeats 4000000 in
private lemma avoid2053 (m v : ℕ) (top : 3744825975*m < 10^21) (su : suitable m v)
    (eq : 7486279528*v = 2*(3744825975*m)+2) : False := by
  obtain ⟨u,hu⟩ := su.1
  have raw : 3744825975*m+1 = 29945118112*u := by rw [hu] at eq; nlinarith only [eq]
  have modEq : 29945118112 ∣ m+20091301479 := by
    have rel : 20091301479*(3744825975*m+1) = 29945118112*(2512544027*m) + (m+20091301479) := by ring
    rw [raw] at rel
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
      (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨z,hz⟩ := modEq
  obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 20091301479) hz top 9 (by decide)
  interval_cases z
  · have hm : m = 9853816633 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 191 (by decide) (by decide) (by decide)
  · have hm : m = 39798934745 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 5 (by decide) (by decide) (by decide)
  · have hm : m = 69744052857 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 3 (by decide) (by decide) (by decide)
  · have hm : m = 99689170969 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 719 (by decide) (by decide) (by decide)
  · have hm : m = 129634289081 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 11 (by decide) (by decide) (by decide)
  · have hm : m = 159579407193 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 3 (by decide) (by decide) (by decide)
  · have hm : m = 189524525305 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 5 (by decide) (by decide) (by decide)
  · have hm : m = 219469643417 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 547 (by decide) (by decide) (by decide)
  · have hm : m = 249414761529 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 3 (by decide) (by decide) (by decide)

private def coins2053 : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 121, 275, 495, 1005, 1815, 3685, 6633, 11055, 24321, 40535, 72963, 153975, 248413, 564575, 1016235, 2063265, 3726195, 7565305, 13617549, 22695915, 49931013, 83218355, 149793039, 249655065, 416091775, 748965195, 1248275325]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma cert2053 : testChain 3744825975 56 23 1872412987 0 0 coins2053 := by decide

private lemma case2053 :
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
  closes [(3, 2, true), (5, 2, true), (11, 2, true), (67, 1, true), (2053, 1, false)] 2055 3 (10 ^ 21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain rfl := List.length_eq_zero_iff.mp hl3
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,_,ha,hq,_,Q,_,hb,hr,_,R,_,hc,_⟩
  have eq0 : 2 = e0 := g0 rfl
  have eq1 : 2 = e1 := g1 rfl
  have eq2 : 2 = e2 := g2 rfl
  have eq3 : 1 = e3 := g3 rfl
  subst e0 e1 e2 e3
  intro n top hw hd
  have en : n = 1824075*2053^e4*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact closeD (A:=149793039) (by norm_num : Nat.Prime 2053) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    avoid2053 coins2053 cert2053 (by decide) (by decide) (by decide)
    p q r P Q R hp hq hr e4 a b c he4 ha hb hc top hw hd

set_option maxHeartbeats 4000000 in
private lemma avoid2083 (m v : ℕ) (top : 3799548225*m < 10^21) (su : suitable m v)
    (eq : 7595621488*v = 2*(3799548225*m)+2) : False := by
  obtain ⟨u,hu⟩ := su.1
  have raw : 3799548225*m+1 = 30382485952*u := by rw [hu] at eq; nlinarith only [eq]
  have modEq : 30382485952 ∣ m+23850990977 := by
    have rel : 23850990977*(3799548225*m+1) = 30382485952*(2982737837*m) + (m+23850990977) := by ring
    rw [raw] at rel
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
      (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨z,hz⟩ := modEq
  obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 23850990977) hz top 9 (by decide)
  interval_cases z
  · have hm : m = 6531494975 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 5 (by decide) (by decide) (by decide)
  · have hm : m = 36913980927 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 3 (by decide) (by decide) (by decide)
  · have hm : m = 67296466879 := Nat.add_right_cancel (hz.trans (by decide))
    have hv : v = 67327254704 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7595621488)
      rw [eq,hm]
    rw [hm,hv] at su
    exact (by decide : ¬ possible 67296466879 67327254704 5) (su.2.1 5 (by decide) (by decide))
  · have hm : m = 97678952831 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 73 (by decide) (by decide) (by decide)
  · have hm : m = 128061438783 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 3 (by decide) (by decide) (by decide)
  · have hm : m = 158443924735 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 5 (by decide) (by decide) (by decide)
  · have hm : m = 188826410687 := Nat.add_right_cancel (hz.trans (by decide))
    have hv : v = 188912797904 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7595621488)
      rw [eq,hm]
    rw [hm,hv] at su
    exact (by decide : ¬ possible 188826410687 188912797904 3) (su.2.1 3 (by decide) (by decide))
  · have hm : m = 219208896639 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 3 (by decide) (by decide) (by decide)
  · have hm : m = 249591382591 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 37 (by decide) (by decide) (by decide)

private def coins2083 : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 121, 275, 495, 1005, 1815, 3685, 6633, 11055, 24321, 40535, 72963, 156225, 252043, 468675, 1031085, 1824075, 3780645, 6301075, 13816539, 23027565, 50660643, 84434405, 151981929, 253303215, 422172025, 759909645, 1266516075]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma cert2083 : testChain 3799548225 56 23 1899774112 0 0 coins2083 := by decide

private lemma case2083 :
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
  closes [(3, 2, true), (5, 2, true), (11, 2, true), (67, 1, true), (2083, 1, false)] 2085 3 (10 ^ 21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain rfl := List.length_eq_zero_iff.mp hl3
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,_,ha,hq,_,Q,_,hb,hr,_,R,_,hc,_⟩
  have eq0 : 2 = e0 := g0 rfl
  have eq1 : 2 = e1 := g1 rfl
  have eq2 : 2 = e2 := g2 rfl
  have eq3 : 1 = e3 := g3 rfl
  subst e0 e1 e2 e3
  intro n top hw hd
  have en : n = 1824075*2083^e4*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact closeD (A:=151981929) (by norm_num : Nat.Prime 2083) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    avoid2083 coins2083 cert2083 (by decide) (by decide) (by decide)
    p q r P Q R hp hq hr e4 a b c he4 ha hb hc top hw hd

set_option maxHeartbeats 4000000 in
private lemma avoid2113 (m v : ℕ) (top : 3854270475*m < 10^21) (su : suitable m v)
    (eq : 7704963448*v = 2*(3854270475*m)+2) : False := by
  obtain ⟨u,hu⟩ := su.1
  have raw : 3854270475*m+1 = 30819853792*u := by rw [hu] at eq; nlinarith only [eq]
  have modEq : 30819853792 ∣ m+7846917763 := by
    have rel : 7846917763*(3854270475*m+1) = 30819853792*(981320147*m) + (m+7846917763) := by ring
    rw [raw] at rel
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
      (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨z,hz⟩ := modEq
  obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 7846917763) hz top 8 (by decide)
  interval_cases z
  · have hm : m = 22972936029 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 3 (by decide) (by decide) (by decide)
  · have hm : m = 53792789821 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 47 (by decide) (by decide) (by decide)
  · have hm : m = 84612643613 := Nat.add_right_cancel (hz.trans (by decide))
    have hv : v = 84651930224 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7704963448)
      rw [eq,hm]
    rw [hm,hv] at su
    exact (by decide : ¬ possible 84612643613 84651930224 3) (su.2.1 3 (by decide) (by decide))
  · have hm : m = 115432497405 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 3 (by decide) (by decide) (by decide)
  · have hm : m = 146252351197 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 41 (by decide) (by decide) (by decide)
  · have hm : m = 177072204989 := Nat.add_right_cancel (hz.trans (by decide))
    have hv : v = 177154421624 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7704963448)
      rw [eq,hm]
    rw [hm,hv] at su
    exact (by decide : ¬ possible 177072204989 177154421624 3) (su.2.1 3 (by decide) (by decide))
  · have hm : m = 207892058781 := Nat.add_right_cancel (hz.trans (by decide))
    subst m
    exact su.2.2 3 (by decide) (by decide) (by decide)
  · have hm : m = 238711912573 := Nat.add_right_cancel (hz.trans (by decide))
    have hv : v = 238822749224 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7704963448)
      rw [eq,hm]
    rw [hm,hv] at su
    exact (by decide : ¬ possible 238711912573 238822749224 5) (su.2.1 5 (by decide) (by decide))

private def coins2113 : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33, 45, 55, 121, 275, 495, 1005, 1815, 3685, 6633, 11055, 24321, 40535, 72963, 158475, 255673, 475425, 1045935, 1824075, 3835095, 6391825, 14015529, 23359215, 51390273, 85650455, 154170819, 256951365, 428252275, 770854095, 1284756825]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma cert2113 : testChain 3854270475 56 23 1927135237 0 0 coins2113 := by decide

private lemma case2113 :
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
  closes [(3, 2, true), (5, 2, true), (11, 2, true), (67, 1, true), (2113, 1, false)] 2115 3 (10 ^ 21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p,a⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,b⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨r,c⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain rfl := List.length_eq_zero_iff.mp hl3
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,_,ha,hq,_,Q,_,hb,hr,_,R,_,hc,_⟩
  have eq0 : 2 = e0 := g0 rfl
  have eq1 : 2 = e1 := g1 rfl
  have eq2 : 2 = e2 := g2 rfl
  have eq3 : 1 = e3 := g3 rfl
  subst e0 e1 e2 e3
  intro n top hw hd
  have en : n = 1824075*2113^e4*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact closeD (A:=154170819) (by norm_num : Nat.Prime 2113) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    avoid2113 coins2113 cert2113 (by decide) (by decide) (by decide)
    p q r P Q R hp hq hr e4 a b c he4 ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := ⟨case2053,case2083,case2113⟩
