import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
/-
Erdős 470, a case of Fang's bound (arXiv:2207.12906).
Astra 6.3 Medium, adapting the team's maximal subset-sum band argument.
Only excess 30 requires arithmetic. The size bound makes the last three
primes squarefree, and abundance bounds the smallest of them by 6754.
For each possible odd value, an elementary certificate gives a divisor
obstruction, a modular inverse forcing the remaining product to be too
large, or a quadratic with no root modulo a small prime.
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
    (rel : B*M = A*5) (cop : A.Coprime 5) (d3 : 3 ∣ A)
    (mx : bounded W M) (step : K*W+2*L ≤ S)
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
  have full := extendChain closed (wi.trans (maxz b hmc)) step ds cert mx mp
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

private lemma smallB {A E : ℕ} (hE : 0 < E) (h6 : 6 ∣ E) (lo : E < 31)
    (he : 2*A*5+E = sig (A*5)) (ho : Odd A) (mult : 12 ∣ sig (A*5))
    (ne : sig (A*5) ≠ 2*(A*5)+30) : E=6 ∨ E=18 := by
  obtain ⟨v,hv⟩ := ho
  omega

private def constA (p : ℕ) := 7572773*p
private def constM (p : ℕ) := 30277632*(p+1)
private def large (p m : ℕ) := 10^21 ≤ 113591595*p*m
private def avoidRoot (m j a : ℕ) : Prop :=
  ∀ x : Fin a, (x.val^2+m)%a ≠ (x.val*j)%a
private instance (m j a : ℕ) : Decidable (avoidRoot m j a) := by unfold avoidRoot; infer_instance
private instance (p m : ℕ) : Decidable (large p m) := by unfold large; infer_instance

private def checkP (p x tag : ℕ) : Bool :=
  if tag = 0 then decide (1 < x ∧ x < p ∧ x ∣ p)
  else if tag = 1 then decide (1 < x ∧ x ∣ constA p ∧ x ∣ constM p)
  else
    let A := constA p
    let M := constM p
    let m := M-x
    let j := 4*((A*m+1)/M)-(1+m)
    decide (0 < x ∧ x < M ∧ A*x%M = 1 ∧ large p (m+M) ∧
      (large p m ∨ (0 < tag-1 ∧ avoidRoot m j (tag-1))))

private def suspect (p : ℕ) : Prop :=
  p.Prime ∧ ∃ q r w : ℕ, 113591595*p*(q*r) < 10^21 ∧
    constA p*(q*r)+1 = constM p*w ∧ 4*w = 1+q*r+(q+r)

private lemma checkP_sound {p x tag : ℕ} (h : checkP p x tag = true) : ¬ suspect p := by
  rintro ⟨P,q,r,w,top,eq,sw⟩
  unfold checkP at h
  split at h
  · obtain ⟨lo,hi,d⟩ := of_decide_eq_true h
    rcases (Nat.dvd_prime P).mp d with a | a <;> omega
  split at h
  · obtain ⟨lo,da,dm⟩ := of_decide_eq_true h
    have d : x ∣ constA p*(q*r)+1 := eq ▸ dvd_mul_of_dvd_left dm w
    have := (Nat.dvd_add_right (dvd_mul_of_dvd_left da (q*r))).mp d
    have := Nat.le_of_dvd (by decide : 0 < 1) this
    omega
  let A := constA p
  let M := constM p
  let m := M-x
  let j := 4*((A*m+1)/M)-(1+m)
  obtain ⟨lo,hi,inv,big,stop⟩ := of_decide_eq_true h
  change A*x%M=1 at inv
  change large p (m+M) at big
  change large p m ∨ (0 < tag-1 ∧ avoidRoot m j (tag-1)) at stop
  change A*(q*r)+1=M*w at eq
  have splitA : A*x = 1+M*(A*x/M) := by rw [← inv,Nat.mod_add_div]
  have d : M ∣ q*r+x := by
    have witness : x*(A*(q*r)+1) = M*((A*x/M)*(q*r))+(q*r+x) := by
      calc
        _ = (A*x)*(q*r)+x := by ring
        _ = _ := by nth_rw 1 [splitA]; ring
    rw [eq] at witness
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
      (witness ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨k,hk⟩ := d
  have em : q*r = m := by
    have bound : q*r < m+M := lt_of_not_ge fun hl =>
      top.not_ge (le_trans big (Nat.mul_le_mul_left _ hl))
    have km : k ≤ 1 := by
      by_contra! kn
      have low := Nat.mul_le_mul_left M kn
      rw [← hk] at low
      unfold m at bound
      omega
    interval_cases k
    · rw [mul_zero] at hk; omega
    · rw [mul_one] at hk; unfold m; omega
  rw [em] at top sw eq
  rcases stop with hl|⟨ht,fail⟩
  · exact top.not_ge hl
  have sj : j = q+r := by
    unfold j
    rw [eq,Nat.mul_div_cancel_left _ (show 0 < M by omega),sw,Nat.add_sub_cancel_left]
  have rel : q^2 + m = q*j := by rw [sj,← em]; ring
  apply fail ⟨q%(tag-1),Nat.mod_lt _ ht⟩
  change ((q%(tag-1))^2+m)%(tag-1) = ((q%(tag-1))*j)%(tag-1)
  simpa only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod] using congrArg (· % (tag-1)) rel

private def scan : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | p, (x,a)::xs => checkP p x a && scan (p+2) xs

private def safe (p n : ℕ) := ∀ i : ℕ, i < n → ¬ suspect (p+2*i)
private lemma scan_sound (p : ℕ) (xs : List (ℕ × ℕ)) (h : scan p xs = true) : safe p xs.length := by
  induction xs generalizing p with
  | nil => intro i hi; simp at hi
  | cons z xs ih =>
    obtain ⟨x,a⟩ := z
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    intro i hi
    cases i with
    | zero => simpa using (checkP_sound (p:=p) (x:=x) (tag:=a) ha)
    | succ i =>
      rw [show p+2*(i+1)=p+2+2*i by omega]
      exact ih (p+2) hb i (Nat.lt_of_succ_lt_succ hi)

private lemma join {p b c : ℕ} (hb : safe p b) (hc : safe (p+2*b) c) : safe p (b+c) := by
  intro i hi
  by_cases h : i < b
  · exact hb i h
  · rw [show p+2*i=p+2*b+2*(i-b) by omega]
    exact hc (i-b) (by omega)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk2475 : safe 2475 64 :=
  scan_sound 2475 [(3, 0), (47071908097, 2), (37, 0), (3, 0), (13, 0), (5, 0), (3, 0), (19, 0), (47, 0), (3, 0), (5, 0), (11, 0), (3, 0), (41, 0), (12009786347, 2), (3, 0), (23, 0), (13, 0), (3, 0), (7, 0), (5, 0), (3, 0), (11, 0), (13, 1), (3, 0), (5, 0), (7, 0), (3, 0), (54560035375, 2), (17, 0), (3, 0), (43, 0), (43626460103, 2), (3, 0), (6153782563, 2), (5, 0), (3, 0), (39618756313, 2), (51263941499, 2), (3, 0), (5, 0), (67604854385, 2), (3, 0), (13, 0), (11, 0), (3, 0), (17, 0), (7, 0), (3, 0), (31, 0), (5, 0), (3, 0), (43, 1), (29, 0), (3, 0), (5, 0), (13, 0), (3, 0), (5055376819, 2), (69817656077, 2), (3, 0), (7, 0), (23, 0), (3, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk2603 : safe 2603 64 :=
  scan_sound 2603 [(19, 0), (5, 0), (3, 0), (29024823613, 2), (7, 0), (3, 0), (5, 0), (47919558677, 2), (3, 0), (437, 1), (43, 0), (3, 0), (37, 0), (11, 0), (3, 0), (74322082117, 2), (5, 0), (3, 0), (7, 0), (19, 0), (3, 0), (5, 0), (30580939931, 2), (3, 0), (11, 0), (7, 0), (3, 0), (62652209101, 2), (19, 1), (3, 0), (16739590603, 2), (5, 0), (3, 0), (17, 0), (64948666019, 2), (3, 0), (5, 0), (13, 1), (3, 0), (7, 0), (42253541111, 2), (3, 0), (19044557011, 2), (67909119533, 2), (3, 0), (18068162569, 2), (5, 0), (3, 0), (59455402663, 2), (37, 0), (3, 0), (5, 0), (13884944831, 2), (3, 0), (47403988315, 2), (23, 1), (3, 0), (11, 0), (75757958963, 2), (3, 0), (7, 0), (5, 0), (3, 0), (13, 1)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk2731 : safe 2731 64 :=
  scan_sound 2731 [(63510836231, 2), (3, 0), (5, 0), (7, 0), (3, 0), (3337989913, 2), (13, 0), (3, 0), (41, 0), (2901172913, 2), (3, 0), (76789601005, 2), (5, 0), (3, 0), (31, 0), (11, 0), (3, 0), (5, 0), (79416165827, 2), (3, 0), (17, 0), (47, 0), (3, 0), (50635697653, 2), (7, 0), (3, 0), (11, 0), (5, 0), (3, 0), (31, 1), (17831371595, 2), (3, 0), (5, 0), (55565251265, 2), (3, 0), (47663505277, 2), (65071615967, 2), (3, 0), (7, 0), (53, 0), (3, 0), (29, 0), (5, 0), (3, 0), (31981691023, 2), (7, 0), (3, 0), (5, 0), (11, 0), (3, 0), (19, 0), (13, 1), (3, 0), (43, 1), (17, 0), (3, 0), (32000149975, 2), (5, 0), (3, 0), (7, 0), (713, 1), (3, 0), (5, 0), (52845335525, 2)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk2859 : safe 2859 64 :=
  scan_sound 2859 [(3, 0), (4621719937, 2), (7, 0), (3, 0), (47, 0), (19, 0), (3, 0), (13, 0), (5, 0), (3, 0), (71525846803, 2), (43, 0), (3, 0), (5, 0), (19, 1), (3, 0), (7, 0), (11, 0), (3, 0), (23, 1), (13, 0), (3, 0), (64074399643, 2), (5, 0), (3, 0), (61766124433, 2), (41, 0), (3, 0), (5, 0), (50642660777, 2), (3, 0), (23, 0), (37, 0), (3, 0), (87103631779, 4), (29, 0), (3, 0), (7, 0), (5, 0), (3, 0), (30911375863, 2), (17, 0), (3, 0), (5, 0), (7, 0), (3, 0), (13, 0), (22087132421, 2), (3, 0), (81096363937, 2), (11, 0), (3, 0), (247, 1), (5, 0), (3, 0), (72543395893, 2), (67961966423, 2), (3, 0), (5, 0), (13, 0), (3, 0), (11, 0), (19, 0), (3, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk2987 : safe 2987 64 :=
  scan_sound 2987 [(29, 0), (7, 0), (3, 0), (41, 0), (5, 0), (3, 0), (40587135163, 2), (19, 1), (3, 0), (5, 0), (31, 0), (3, 0), (21965335759, 2), (23, 0), (3, 0), (7, 0), (24793323623, 2), (3, 0), (90994555075, 4), (5, 0), (3, 0), (13, 0), (7, 0), (3, 0), (5, 0), (31, 1), (3, 0), (13, 1), (17, 0), (3, 0), (11, 0), (37188722213, 2), (3, 0), (43, 0), (5, 0), (3, 0), (7, 0), (35379254489, 2), (3, 0), (5, 0), (13, 1), (3, 0), (37, 0), (7, 0), (3, 0), (17, 0), (73342833323, 2), (3, 0), (1508602663, 2), (5, 0), (3, 0), (19980066013, 2), (11, 0), (3, 0), (5, 0), (19, 0), (3, 0), (7, 0), (29, 0), (3, 0), (13, 0), (44424234473, 2), (3, 0), (11, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk3115 : safe 3115 64 :=
  scan_sound 3115 [(5, 0), (3, 0), (13, 1), (7031361341, 2), (3, 0), (5, 0), (53, 0), (3, 0), (31, 0), (13, 0), (3, 0), (92761673581, 4), (43, 0), (3, 0), (7, 0), (5, 0), (3, 0), (47, 0), (23, 0), (3, 0), (5, 0), (7, 0), (3, 0), (29, 0), (60480948119, 2), (3, 0), (77122553971, 2), (74040671693, 2), (3, 0), (19, 0), (5, 0), (3, 0), (11, 0), (43, 1), (3, 0), (5, 0), (89002752095, 2), (3, 0), (19, 1), (31, 0), (3, 0), (23, 0), (7, 0), (3, 0), (5783476495, 2), (5, 0), (3, 0), (95971002373, 4), (13, 0), (3, 0), (5, 0), (53686490717, 2), (3, 0), (68026708921, 2), (11, 0), (3, 0), (7, 0), (19, 1), (3, 0), (53, 0), (5, 0), (3, 0), (41, 0), (7, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk3243 : safe 3243 64 :=
  scan_sound 3243 [(3, 0), (5, 0), (17, 0), (3, 0), (93011660575, 2), (44825773337, 2), (3, 0), (59559499669, 2), (13179795383, 2), (3, 0), (13, 0), (5, 0), (3, 0), (7, 0), (91012437227, 2), (3, 0), (5, 0), (29, 0), (3, 0), (17, 0), (7, 0), (3, 0), (19, 0), (11, 0), (3, 0), (37, 0), (5, 0), (3, 0), (93505078063, 2), (13, 1), (3, 0), (5, 0), (30291143, 2), (3, 0), (7, 0), (68310582653, 2), (3, 0), (31, 0), (31485056123, 2), (3, 0), (34673842807, 2), (5, 0), (3, 0), (97854291373, 2), (1827460751, 2), (3, 0), (5, 0), (47, 0), (3, 0), (13, 0), (19, 1), (3, 0), (31, 1), (17, 0), (3, 0), (7, 0), (5, 0), (3, 0), (99340527283, 4), (6227467277, 2), (3, 0), (5, 0), (7, 0), (3, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk3371 : safe 3371 64 :=
  scan_sound 3371 [(10326769543, 2), (72596950913, 2), (3, 0), (11, 0), (31, 0), (3, 0), (17, 0), (5, 0), (3, 0), (73912948273, 2), (65619588371, 2), (3, 0), (5, 0), (43, 0), (3, 0), (19, 0), (41, 0), (3, 0), (102916048195, 4), (7, 0), (3, 0), (69041361913, 2), (5, 0), (3, 0), (13, 0), (11, 0), (3, 0), (5, 0), (23, 0), (3, 0), (47, 0), (43160949413, 2), (3, 0), (7, 0), (19, 0), (3, 0), (11, 0), (5, 0), (3, 0), (23, 1), (7, 0), (3, 0), (5, 0), (247, 1), (3, 0), (30173374729, 2), (100459525931, 2), (3, 0), (42227266471, 2), (10862560673, 2), (3, 0), (23, 0), (5, 0), (3, 0), (7, 0), (59, 0), (3, 0), (5, 0), (11, 0), (3, 0), (42453598063, 2), (7, 0), (3, 0), (13, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk3499 : safe 3499 64 :=
  scan_sound 3499 [(585446663, 2), (3, 0), (31, 0), (5, 0), (3, 0), (11, 0), (105526873787, 4), (3, 0), (5, 0), (48943223729, 2), (3, 0), (7, 0), (13, 0), (3, 0), (38165272555, 2), (101792699333, 2), (3, 0), (589, 1), (5, 0), (3, 0), (35962849663, 2), (23, 1), (3, 0), (5, 0), (97383487511, 2), (3, 0), (53, 0), (11, 0), (3, 0), (92698741033, 2), (27483450443, 2), (3, 0), (7, 0), (5, 0), (3, 0), (43, 0), (19, 1), (3, 0), (5, 0), (7, 0), (3, 0), (8352572017, 2), (87067116371, 2), (3, 0), (17, 0), (37, 0), (3, 0), (60580666501, 2), (5, 0), (3, 0), (59, 0), (13, 0), (3, 0), (5, 0), (36129386459, 2), (3, 0), (23, 0), (13, 1), (3, 0), (24309870349, 2), (7, 0), (3, 0), (104582438155, 2), (5, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk3627 : safe 3627 64 :=
  scan_sound 3627 [(3, 0), (19, 0), (102476955107, 2), (3, 0), (5, 0), (1702577561, 2), (3, 0), (11, 0), (98067982391, 2), (3, 0), (7, 0), (41, 0), (3, 0), (13, 0), (5, 0), (3, 0), (27344503783, 2), (7, 0), (3, 0), (5, 0), (19, 0), (3, 0), (37303003291, 2), (17049319541, 2), (3, 0), (29591073937, 2), (13, 0), (3, 0), (29, 0), (5, 0), (3, 0), (7, 0), (13, 1), (3, 0), (5, 0), (43, 1), (3, 0), (81946198105, 2), (7, 0), (3, 0), (11, 0), (22748930033, 2), (3, 0), (47, 0), (5, 0), (3, 0), (31, 1), (61, 0), (3, 0), (5, 0), (13020181763, 2), (3, 0), (7, 0), (29436545465, 2), (3, 0), (37, 0), (78835183703, 2), (3, 0), (19, 0), (5, 0), (3, 0), (23, 0), (11, 0), (3, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk3755 : safe 3755 64 :=
  scan_sound 3755 [(5, 0), (13, 0), (3, 0), (19, 1), (53, 0), (3, 0), (102047953339, 2), (13, 1), (3, 0), (7, 0), (5, 0), (3, 0), (24006712783, 2), (19, 0), (3, 0), (5, 0), (7, 0), (3, 0), (17, 0), (30056696093, 2), (3, 0), (85007250553, 2), (29, 0), (3, 0), (75240022807, 2), (5, 0), (3, 0), (13, 0), (37, 0), (3, 0), (5, 0), (11, 0), (3, 0), (13, 1), (77031146531, 2), (3, 0), (43, 0), (7, 0), (3, 0), (67865329237, 2), (5, 0), (3, 0), (11, 0), (23, 0), (3, 0), (5, 0), (13, 1), (3, 0), (50670466087, 2), (3019091489, 2), (3, 0), (7, 0), (17, 0), (3, 0), (23, 1), (5, 0), (3, 0), (53, 0), (7, 0), (3, 0), (5, 0), (14031300329, 2), (3, 0), (97331863525, 2)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk3883 : safe 3883 64 :=
  scan_sound 3883 [(11, 0), (3, 0), (13, 0), (34654431293, 2), (3, 0), (17, 0), (5, 0), (3, 0), (7, 0), (47, 0), (3, 0), (5, 0), (4476443471, 2), (3, 0), (24388926571, 2), (7, 0), (3, 0), (4067796193, 2), (40171645763, 2), (3, 0), (60283687423, 2), (5, 0), (3, 0), (3358948213, 2), (43330152599, 2), (3, 0), (5, 0), (31, 0), (3, 0), (7, 0), (102603288779, 2), (3, 0), (73310044231, 2), (11, 0), (3, 0), (59, 0), (5, 0), (3, 0), (37, 0), (17, 0), (3, 0), (5, 0), (31, 1), (3, 0), (11, 0), (29, 0), (3, 0), (41, 0), (23, 0), (3, 0), (7, 0), (5, 0), (3, 0), (19, 1), (13, 0), (3, 0), (5, 0), (7, 0), (3, 0), (23, 1), (13, 1), (3, 0), (90528506251, 2), (19, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk4011 : safe 4011 64 :=
  scan_sound 4011 [(3, 0), (2197648129, 2), (5, 0), (3, 0), (110238277663, 2), (48593110553, 2), (3, 0), (5, 0), (19, 1), (3, 0), (29, 0), (37, 0), (3, 0), (11, 0), (7, 0), (3, 0), (13, 0), (5, 0), (3, 0), (108187434013, 2), (60749594495, 2), (3, 0), (5, 0), (105283845365, 2), (3, 0), (31, 0), (17, 0), (3, 0), (7, 0), (13, 0), (3, 0), (6253668901, 2), (5, 0), (3, 0), (8150513443, 2), (7, 0), (3, 0), (5, 0), (61, 0), (3, 0), (31, 1), (23, 1), (3, 0), (17, 0), (111427864463, 2), (3, 0), (11, 0), (5, 0), (3, 0), (7, 0), (84218249603, 2), (3, 0), (5, 0), (23, 0), (3, 0), (13, 0), (7, 0), (3, 0), (43, 1), (89983571213, 2), (3, 0), (13, 1), (5, 0), (3, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk4139 : safe 4139 64 :=
  scan_sound 4139 [(23, 1), (41, 0), (3, 0), (5, 0), (11, 0), (3, 0), (7, 0), (31, 1), (3, 0), (31875598129, 2), (13, 1), (3, 0), (23, 0), (5, 0), (3, 0), (11, 0), (43, 0), (3, 0), (5, 0), (46945613213, 2), (3, 0), (37, 0), (47, 0), (3, 0), (53, 0), (59, 0), (3, 0), (7, 0), (5, 0), (3, 0), (13, 0), (78793227173, 2), (3, 0), (5, 0), (7, 0), (3, 0), (13, 1), (11, 0), (3, 0), (19, 1), (69490548983, 2), (3, 0), (41, 0), (5, 0), (3, 0), (112223455753, 2), (23, 1), (3, 0), (5, 0), (19, 0), (3, 0), (121933046365, 2), (105459585983, 2), (3, 0), (31, 0), (7, 0), (3, 0), (69458528593, 2), (5, 0), (3, 0), (29650727023, 2), (87419762537, 2), (3, 0), (5, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk4267 : safe 4267 64 :=
  scan_sound 4267 [(17, 0), (3, 0), (21735841123, 2), (31779697853, 2), (3, 0), (7, 0), (11, 0), (3, 0), (117129012151, 2), (5, 0), (3, 0), (13, 1), (7, 0), (3, 0), (5, 0), (114479201477, 2), (3, 0), (11, 0), (13, 0), (3, 0), (59, 0), (31, 0), (3, 0), (19, 0), (5, 0), (3, 0), (7, 0), (29, 0), (3, 0), (5, 0), (54028481867, 2), (3, 0), (61, 0), (7, 0), (3, 0), (71118328189, 2), (31, 1), (3, 0), (43, 0), (5, 0), (3, 0), (17672672113, 2), (19, 0), (3, 0), (5, 0), (10828902281, 2), (3, 0), (7, 0), (43926178343, 2), (3, 0), (11, 0), (17, 0), (3, 0), (122436474169, 2), (5, 0), (3, 0), (29, 0), (13, 0), (3, 0), (5, 0), (41, 0), (3, 0), (120186136075, 2), (23, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk4395 : safe 4395 64 :=
  scan_sound 4395 [(3, 0), (19094371201, 2), (53, 0), (3, 0), (7, 0), (5, 0), (3, 0), (123249509653, 2), (11, 0), (3, 0), (5, 0), (7, 0), (3, 0), (4132704841, 2), (83448169067, 2), (3, 0), (19, 0), (43, 0), (3, 0), (11, 0), (5, 0), (3, 0), (23, 0), (132664164725, 6), (3, 0), (5, 0), (1399433075, 2), (3, 0), (98665221295, 2), (61, 0), (3, 0), (73073712805, 2), (7, 0), (3, 0), (31, 1), (5, 0), (3, 0), (41, 0), (17, 0), (3, 0), (5, 0), (11, 0), (3, 0), (128033764141, 2), (19, 1), (3, 0), (7, 0), (67, 0), (3, 0), (28534632865, 2), (5, 0), (3, 0), (11, 0), (7, 0), (3, 0), (5, 0), (23, 1), (3, 0), (13, 0), (38889484685, 2), (3, 0), (4587537001, 2), (64682485643, 2), (3, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk4523 : safe 4523 64 :=
  scan_sound 4523 [(13, 1), (5, 0), (3, 0), (7, 0), (23, 0), (3, 0), (5, 0), (13, 0), (3, 0), (19, 0), (7, 0), (3, 0), (56453517007, 2), (13, 1), (3, 0), (29, 0), (5, 0), (3, 0), (47, 0), (19482812957, 2), (3, 0), (5, 0), (82683011867, 2), (3, 0), (7, 0), (17, 0), (3, 0), (23, 0), (19, 0), (3, 0), (29752047691, 2), (5, 0), (3, 0), (13, 0), (27972525347, 2), (3, 0), (5, 0), (19, 1), (3, 0), (43, 0), (130700890487, 2), (3, 0), (17, 0), (11, 0), (3, 0), (7, 0), (5, 0), (3, 0), (31, 0), (51336019745, 2), (3, 0), (5, 0), (7, 0), (3, 0), (11, 0), (41, 0), (3, 0), (116798022097, 2), (63489410483, 2), (3, 0), (43, 1), (5, 0), (3, 0), (31, 1)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk4651 : safe 4651 64 :=
  scan_sound 4651 [(78937298567, 2), (3, 0), (5, 0), (15552823613, 2), (3, 0), (59, 0), (140419206203, 4), (3, 0), (13, 0), (7, 0), (3, 0), (19, 1), (5, 0), (3, 0), (13, 1), (31, 0), (3, 0), (5, 0), (43, 0), (3, 0), (23, 1), (13, 0), (3, 0), (7, 0), (37, 0), (3, 0), (62471944819, 2), (5, 0), (3, 0), (17, 0), (7, 0), (3, 0), (5, 0), (53, 0), (3, 0), (13781360125, 2), (71473420895, 2), (3, 0), (29, 0), (43, 1), (3, 0), (113429122033, 2), (5, 0), (3, 0), (7, 0), (11, 0), (3, 0), (5, 0), (47, 0), (3, 0), (38448070915, 2), (7, 0), (3, 0), (67, 0), (62522428763, 2), (3, 0), (11, 0), (5, 0), (3, 0), (19, 0), (13, 0), (3, 0), (5, 0), (17, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk4779 : safe 4779 64 :=
  scan_sound 4779 [(3, 0), (7, 0), (299, 1), (3, 0), (19, 1), (90568853273, 2), (3, 0), (26090629525, 2), (5, 0), (3, 0), (109291945363, 2), (19351137005, 2), (3, 0), (5, 0), (11, 0), (3, 0), (17, 0), (89318048609, 2), (3, 0), (57627809053, 2), (61, 0), (3, 0), (7, 0), (5, 0), (3, 0), (11, 0), (81384096755, 2), (3, 0), (5, 0), (7, 0), (3, 0), (47, 0), (29, 0), (3, 0), (37, 0), (13, 0), (3, 0), (23, 0), (5, 0), (3, 0), (43, 0), (13, 1), (3, 0), (5, 0), (31, 0), (3, 0), (100402669483, 2), (11, 0), (3, 0), (76567943713, 2), (7, 0), (3, 0), (19, 0), (5, 0), (3, 0), (93105895093, 2), (67, 0), (3, 0), (5, 0), (59, 0), (3, 0), (13, 0), (85659085835, 2), (3, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk4907 : safe 4907 64 :=
  scan_sound 4907 [(7, 0), (124938662273, 2), (3, 0), (17, 0), (5, 0), (3, 0), (77690695483, 2), (7, 0), (3, 0), (5, 0), (13, 0), (3, 0), (128163579727, 2), (97256581193, 2), (3, 0), (40519201861, 2), (11, 0), (3, 0), (145439291203, 2), (5, 0), (3, 0), (7, 0), (128715249563, 2), (3, 0), (5, 0), (126688566161, 2), (3, 0), (11, 0), (7, 0), (3, 0), (23, 1), (150135415973, 6), (3, 0), (75204343873, 2), (5, 0), (3, 0), (13, 0), (17, 0), (3, 0), (5, 0), (43, 1), (3, 0), (7, 0), (142804572461, 2), (3, 0), (19, 0), (149693221163, 6), (3, 0), (112987338151, 2), (5, 0), (3, 0), (131956898653, 2), (39313843391, 2), (3, 0), (5, 0), (29, 0), (3, 0), (31, 1), (79407833651, 2), (3, 0), (11, 0), (47, 0), (3, 0), (7, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk5035 : safe 5035 64 :=
  scan_sound 5035 [(5, 0), (3, 0), (141243119203, 2), (71, 0), (3, 0), (5, 0), (7, 0), (3, 0), (89913312439, 2), (31, 0), (3, 0), (13, 0), (23, 1), (3, 0), (61, 0), (5, 0), (3, 0), (37, 0), (11, 0), (3, 0), (5, 0), (107011853177, 2), (3, 0), (73935227125, 2), (13, 0), (3, 0), (10056652531, 2), (7, 0), (3, 0), (11, 0), (5, 0), (3, 0), (49983070663, 2), (75780695489, 2), (3, 0), (5, 0), (125274129119, 2), (3, 0), (19, 0), (138444377429, 2), (3, 0), (7, 0), (33841132883, 2), (3, 0), (47, 0), (5, 0), (3, 0), (23, 0), (7, 0), (3, 0), (5, 0), (11, 0), (3, 0), (53, 0), (37, 0), (3, 0), (13, 1), (19, 0), (3, 0), (35758973197, 2), (5, 0), (3, 0), (7, 0), (13, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk5163 : safe 5163 64 :=
  scan_sound 5163 [(3, 0), (5, 0), (19, 1), (3, 0), (38187620767, 2), (7, 0), (3, 0), (31, 0), (15358847543, 2), (3, 0), (71, 0), (5, 0), (3, 0), (56912474953, 2), (29, 0), (3, 0), (5, 0), (23, 1), (3, 0), (7, 0), (11, 0), (3, 0), (41, 0), (128383126133, 2), (3, 0), (13, 0), (5, 0), (3, 0), (17, 0), (23, 0), (3, 0), (5, 0), (16251983687, 2), (3, 0), (118722886819, 2), (134761038845, 2), (3, 0), (6899417689, 2), (13, 0), (3, 0), (7, 0), (5, 0), (3, 0), (29, 0), (59, 0), (3, 0), (5, 0), (7, 0), (3, 0), (45515588257, 2), (19, 0), (3, 0), (23, 0), (11, 0), (3, 0), (121046989621, 2), (5, 0), (3, 0), (57533101363, 2), (19, 1), (3, 0), (5, 0), (17, 0), (3, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk5291 : safe 5291 64 :=
  scan_sound 5291 [(11, 0), (67, 0), (3, 0), (36505944253, 2), (7, 0), (3, 0), (13, 1), (5, 0), (3, 0), (35672436913, 2), (47, 0), (3, 0), (5, 0), (13, 0), (3, 0), (17, 0), (127027518311, 2), (3, 0), (7, 0), (73, 0), (3, 0), (76285294201, 2), (5, 0), (3, 0), (19, 0), (7, 0), (3, 0), (5, 0), (50151562031, 2), (3, 0), (59428651339, 2), (53, 0), (3, 0), (11, 0), (23, 0), (3, 0), (31, 0), (5, 0), (3, 0), (7, 0), (41, 0), (3, 0), (5, 0), (19, 0), (3, 0), (299, 1), (7, 0), (3, 0), (6352336423, 2), (17, 0), (3, 0), (31, 1), (5, 0), (3, 0), (115696313563, 2), (11, 0), (3, 0), (5, 0), (13, 1), (3, 0), (7, 0), (2139875561, 2), (3, 0), (43, 1)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk5419 : safe 5419 64 :=
  scan_sound 5419 [(24299526023, 2), (3, 0), (11, 0), (5, 0), (3, 0), (61, 0), (39947187515, 2), (3, 0), (5, 0), (8630169137, 2), (3, 0), (111582263917, 2), (147697106255, 2), (3, 0), (13, 0), (140831865413, 2), (3, 0), (7, 0), (5, 0), (3, 0), (53, 0), (43, 0), (3, 0), (5, 0), (7, 0), (3, 0), (19, 1), (13, 0), (3, 0), (4254604201, 2), (89407357643, 2), (3, 0), (85341045319, 2), (5, 0), (3, 0), (11, 0), (17, 0), (3, 0), (5, 0), (23, 0), (3, 0), (105712155889, 2), (43, 1), (3, 0), (43944782863, 2), (7, 0), (3, 0), (37, 0), (5, 0), (3, 0), (23, 1), (152759984477, 2), (3, 0), (5, 0), (44417414747, 2), (3, 0), (49264966999, 2), (11, 0), (3, 0), (7, 0), (29, 0), (3, 0), (23, 0), (5, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk5547 : safe 5547 64 :=
  scan_sound 5547 [(3, 0), (31, 0), (7, 0), (3, 0), (5, 0), (27529578521, 2), (3, 0), (67, 0), (13, 1), (3, 0), (19, 0), (96994747373, 2), (3, 0), (133325775817, 2), (5, 0), (3, 0), (7, 0), (15467385953, 2), (3, 0), (5, 0), (37, 0), (3, 0), (13403500315, 2), (7, 0), (3, 0), (29, 0), (11, 0), (3, 0), (13, 0), (5, 0), (3, 0), (71, 0), (31, 0), (3, 0), (5, 0), (41, 0), (3, 0), (7, 0), (19, 1), (3, 0), (17, 0), (13, 0), (3, 0), (43, 0), (5, 0), (3, 0), (113484132523, 2), (403, 1), (3, 0), (5, 0), (27160523651, 2), (3, 0), (100499408959, 2), (163197381689, 2), (3, 0), (23, 1), (64395084503, 2), (3, 0), (7, 0), (5, 0), (3, 0), (4142232553, 2), (53, 0), (3, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk5675 : safe 5675 64 :=
  scan_sound 5675 [(5, 0), (7, 0), (3, 0), (13, 0), (101280583583, 2), (3, 0), (11, 0), (51825185813, 2), (3, 0), (13, 1), (5, 0), (3, 0), (41, 0), (171368319305, 6), (3, 0), (5, 0), (13, 0), (3, 0), (62623518787, 2), (29, 0), (3, 0), (14417123065, 2), (7, 0), (3, 0), (59, 0), (5, 0), (3, 0), (17, 0), (11, 0), (3, 0), (5, 0), (19, 1), (3, 0), (2883144001, 2), (138441482915, 2), (3, 0), (7, 0), (23, 1), (3, 0), (11, 0), (5, 0), (3, 0), (13, 0), (7, 0), (3, 0), (5, 0), (73, 0), (3, 0), (29, 0), (23, 0), (3, 0), (53, 0), (81447597503, 2), (3, 0), (16314866011, 2), (5, 0), (3, 0), (7, 0), (52848466739, 2), (3, 0), (5, 0), (11, 0), (3, 0), (98902730341, 2)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk5803 : safe 5803 64 :=
  scan_sound 5803 [(7, 0), (3, 0), (143411990371, 2), (37, 0), (3, 0), (19, 1), (5, 0), (3, 0), (11, 0), (64162637489, 2), (3, 0), (5, 0), (31, 1), (3, 0), (7, 0), (19, 0), (3, 0), (13, 0), (116580739523, 2), (3, 0), (124328426623, 2), (5, 0), (3, 0), (13, 1), (19, 1), (3, 0), (5, 0), (46630864205, 2), (3, 0), (117109812265, 2), (11, 0), (3, 0), (152601125575, 2), (20831188673, 2), (3, 0), (7, 0), (5, 0), (3, 0), (51186741883, 2), (130210387541, 2), (3, 0), (5, 0), (7, 0), (3, 0), (43, 0), (71, 0), (3, 0), (145755608965, 2), (17, 0), (3, 0), (12734457475, 2), (5, 0), (3, 0), (19, 0), (23, 0), (3, 0), (5, 0), (61, 0), (3, 0), (31, 0), (125794152431, 2), (3, 0), (247, 1), (7, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk5931 : safe 5931 64 :=
  scan_sound 5931 [(3, 0), (17, 0), (5, 0), (3, 0), (158956071583, 2), (13, 0), (3, 0), (5, 0), (19, 0), (3, 0), (11, 0), (13, 1), (3, 0), (7, 0), (59, 0), (3, 0), (67, 0), (5, 0), (3, 0), (47, 0), (7, 0), (3, 0), (5, 0), (43, 0), (3, 0), (163788556177, 2), (31, 0), (3, 0), (157739921071, 2), (53, 0), (3, 0), (13, 0), (5, 0), (3, 0), (7, 0), (17, 0), (3, 0), (5, 0), (40697635835, 2), (3, 0), (156757241335, 2), (7, 0), (3, 0), (11, 0), (13, 0), (3, 0), (19, 0), (5, 0), (3, 0), (181302432673, 4), (37, 0), (3, 0), (5, 0), (87748562105, 2), (3, 0), (7, 0), (30608839511, 2), (3, 0), (22550654515, 2), (23, 0), (3, 0), (172075353193, 2), (5, 0), (3, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk6059 : safe 6059 64 :=
  scan_sound 6059 [(73, 0), (11, 0), (3, 0), (5, 0), (9488005151, 2), (3, 0), (13, 0), (101287311509, 2), (3, 0), (59, 0), (19, 1), (3, 0), (7, 0), (5, 0), (3, 0), (79676846533, 2), (45760912487, 2), (3, 0), (5, 0), (7, 0), (3, 0), (173277902713, 2), (17, 0), (3, 0), (31, 0), (41, 0), (3, 0), (106527955021, 2), (5, 0), (3, 0), (29, 0), (80130376229, 2), (3, 0), (5, 0), (11, 0), (3, 0), (81873465055, 2), (11263449305, 2), (3, 0), (17, 0), (7, 0), (3, 0), (18438947155, 2), (5, 0), (3, 0), (11, 0), (182887118507, 2), (3, 0), (5, 0), (47, 0), (3, 0), (61, 0), (23, 1), (3, 0), (7, 0), (31, 0), (3, 0), (101284758481, 2), (5, 0), (3, 0), (37, 0), (7, 0), (3, 0), (5, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk6187 : safe 6187 64 :=
  scan_sound 6187 [(23, 0), (3, 0), (41, 0), (11, 0), (3, 0), (104502391705, 2), (31, 1), (3, 0), (137511605815, 2), (5, 0), (3, 0), (7, 0), (171677773391, 2), (3, 0), (5, 0), (2262131525, 2), (3, 0), (60227950561, 2), (7, 0), (3, 0), (13, 0), (132415991033, 2), (3, 0), (23, 0), (5, 0), (3, 0), (17, 0), (79, 0), (3, 0), (5, 0), (12940217291, 2), (3, 0), (7, 0), (13, 0), (3, 0), (185814028285, 2), (11, 0), (3, 0), (24373036795, 2), (5, 0), (3, 0), (19, 1), (37910571731, 2), (3, 0), (5, 0), (43, 1), (3, 0), (11, 0), (61, 0), (3, 0), (107936297731, 2), (19, 0), (3, 0), (7, 0), (5, 0), (3, 0), (114116517463, 2), (23, 1), (3, 0), (5, 0), (7, 0), (3, 0), (118476438667, 2), (59, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk6315 : safe 6315 64 :=
  scan_sound 6315 [(3, 0), (13, 1), (71, 0), (3, 0), (31, 1), (5, 0), (3, 0), (145225743253, 2), (13, 0), (3, 0), (5, 0), (141450534125, 2), (3, 0), (17, 0), (13, 1), (3, 0), (11, 0), (7, 0), (3, 0), (132277290781, 2), (5, 0), (3, 0), (62250489883, 2), (174012012533, 2), (3, 0), (5, 0), (2305439219, 2), (3, 0), (23, 0), (59693990441, 2), (3, 0), (7, 0), (53502490823, 2), (3, 0), (13, 0), (5, 0), (3, 0), (66491302873, 2), (7, 0), (3, 0), (5, 0), (79104535409, 2), (3, 0), (37, 0), (19, 0), (3, 0), (43, 0), (13, 0), (3, 0), (11, 0), (5, 0), (3, 0), (7, 0), (247, 1), (3, 0), (5, 0), (140102345687, 2), (3, 0), (59, 0), (7, 0), (3, 0), (41, 0), (47, 0), (3, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk6443 : safe 6443 64 :=
  scan_sound 6443 [(17, 0), (5, 0), (3, 0), (43, 1), (106169065631, 2), (3, 0), (5, 0), (11, 0), (3, 0), (7, 0), (23, 0), (3, 0), (29, 0), (112168430153, 2), (3, 0), (13, 1), (5, 0), (3, 0), (11, 0), (194673393821, 2), (3, 0), (5, 0), (13, 0), (3, 0), (90171053719, 2), (43, 0), (3, 0), (73, 0), (67, 0), (3, 0), (7, 0), (5, 0), (3, 0), (23, 0), (17, 0), (3, 0), (5, 0), (7, 0), (3, 0), (64027819477, 2), (11, 0), (3, 0), (61, 0), (9120697133, 2), (3, 0), (47, 0), (5, 0), (3, 0), (13, 0), (31, 0), (3, 0), (5, 0), (99658483391, 2), (3, 0), (13, 1), (98030750261, 2), (3, 0), (79, 0), (7, 0), (3, 0), (56271389551, 2), (5, 0), (3, 0), (30752821093, 2)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk6571 : safe 6571 64 :=
  scan_sound 6571 [(31, 1), (3, 0), (5, 0), (299, 1), (3, 0), (48711250969, 2), (29, 0), (3, 0), (7, 0), (11, 0), (3, 0), (19, 0), (5, 0), (3, 0), (41536912363, 2), (7, 0), (3, 0), (5, 0), (182140502723, 2), (3, 0), (11, 0), (17, 0), (3, 0), (13, 0), (180416977943, 2), (3, 0), (37, 0), (5, 0), (3, 0), (7, 0), (19, 0), (3, 0), (5, 0), (87050799041, 2), (3, 0), (29, 0), (7, 0), (3, 0), (17, 0), (61, 0), (3, 0), (78769284721, 2), (5, 0), (3, 0), (83925996943, 2), (41498940041, 2), (3, 0), (5, 0), (59, 0), (3, 0), (7, 0), (87411058397, 2), (3, 0), (11, 0), (99765212123, 2), (3, 0), (41, 0), (5, 0), (3, 0), (125838693133, 2), (48451363055, 2), (3, 0), (5, 0), (37, 0)] (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
private lemma chunk6699 : safe 6699 28 :=
  scan_sound 6699 [(3, 0), (8971136641, 2), (48654688739, 2), (3, 0), (19, 0), (177580755353, 2), (3, 0), (7, 0), (5, 0), (3, 0), (13945089043, 2), (11, 0), (3, 0), (5, 0), (7, 0), (3, 0), (53, 0), (13, 1), (3, 0), (11344393117, 2), (23, 0), (3, 0), (11, 0), (5, 0), (3, 0), (17, 0), (43, 0), (3, 0)] (by decide)

private lemma allSafe : safe 2475 2140 := (join (join (join (join (join chunk2475 chunk2603) (join chunk2731 chunk2859)) (join (join chunk2987 chunk3115) (join chunk3243 chunk3371))) (join (join (join chunk3499 chunk3627) (join chunk3755 chunk3883)) (join (join chunk4011 chunk4139) (join chunk4267 (join chunk4395 chunk4523))))) (join (join (join (join chunk4651 chunk4779) (join chunk4907 chunk5035)) (join (join chunk5163 chunk5291) (join chunk5419 chunk5547))) (join (join (join chunk5675 chunk5803) (join chunk5931 chunk6059)) (join (join chunk6187 chunk6315) (join chunk6443 (join chunk6571 chunk6699))))))

private def coinsF : List ℕ := [1, 3, 5, 13, 15, 19, 23, 31, 39, 43, 57, 65, 69, 93, 95, 115, 129, 155, 195, 215, 247, 285, 299, 345, 403, 437, 465, 559, 589, 645, 713, 741, 817, 897, 989, 1209, 1235, 1311, 1333, 1495, 1677, 1767, 2015, 2139, 2185, 2451, 2795, 2945, 2967, 3565, 3705, 3999, 4085, 4485, 4945, 5681, 6045, 6555, 6665, 7657, 8385, 8835, 9269, 10621, 10695, 12255, 12857, 13547, 14835, 17043, 17329, 18791, 19995, 22971, 25327, 27807, 28405, 30659, 31863, 38285, 38571, 40641, 46345, 51987, 53105, 56373, 64285, 67735, 75981, 85215, 86645, 91977, 93955, 114855, 126635, 139035, 153295, 159315, 176111, 192855, 203205, 244283, 259935, 281865, 329251, 379905, 398567, 459885, 528333, 582521, 732849, 880555, 987753, 1195701, 1221415, 1646255, 1747563, 1992835, 2641665, 2912605, 3664245, 4938765, 5978505, 7572773, 8737815, 22718319, 37863865]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certF : testChain 113591595 31 31 57000000 0 0 coinsF := by decide

private lemma no30 (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 2475 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (top : 113591595*(p*q*r) < 10^21)
    (eq : 227082240*((1+p)*(1+q)*(1+r)) = 2*(113591595*(p*q*r))+30) : False := by
  have upper : p < 6755 := by
    by_contra! f
    have bnd {x : ℕ} (hx : 6755 ≤ x) : 6755*(1+x) ≤ 6756*x := by omega
    have prod := Nat.mul_le_mul (Nat.mul_le_mul (bnd f) (bnd (x:=q) (by omega))) (bnd (x:=r) (by omega))
    have ub : 6755^3*((1+p)*(1+q)*(1+r)) ≤ 6756^3*(p*q*r) := by
      convert prod using 1 <;> ring
    have num : 227082240*6756^3 ≤ 2*113591595*6755^3 := by decide
    have ins := Nat.mul_le_mul_right (p*q*r) num
    clear * - ub ins eq
    nlinarith only [ub,ins,eq]
  obtain ⟨a,ha⟩ := P.odd_of_ne_two (by omega)
  have pp : 2475+2*(a-1237) = p := by omega
  have bad := allSafe (a-1237) (by omega)
  rw [pp] at bad
  obtain ⟨b,hb⟩ := Q.odd_of_ne_two (by omega)
  obtain ⟨c,hc⟩ := R.odd_of_ne_two (by omega)
  let w := (b+1)*(c+1)
  have sw : 4*w = 1+q*r+(q+r) := by unfold w; rw [hb,hc]; ring
  apply bad
  refine ⟨P,q,r,w,?_,?_,sw⟩
  · rwa [mul_assoc 113591595,← mul_assoc p q r]
  · unfold constA constM
    have h := congrArg (fun x : ℕ => x*(1+p)) sw
    nlinarith only [eq,h]

set_option maxHeartbeats 800000 in
private lemma boxF (p q r : ℕ) (P : p.Prime) (Q : q.Prime) (R : r.Prime)
    (hp : 2475 ≤ p) (hq : p+2 ≤ q) (hr : q+2 ≤ r)
    (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let n := 113591595*p^a*q^b*r^c
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  intro n top hw hd
  have sum : a+b+c ≤ 3 := by
    by_contra! h
    have low : 113591595*2475^4 ≤ n := by
      refine (Nat.mul_le_mul_left 113591595 (Nat.pow_le_pow_right (by decide : 0 < 2475) h)).trans ?_
      rw [pow_add,pow_add,← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hp _)) (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _)
    omega
  obtain ⟨rfl,rfl,rfl⟩ : a=1 ∧ b=1 ∧ c=1 := by omega
  let m := p*q*r
  have eq : n = 113591595*m := by simp only [n,m,pow_one]; ring
  rw [eq] at top hw hd
  have tr : r ≤ 1500000 := by
    have hM : 2475*2475*r ≤ m := Nat.mul_le_mul_right r (Nat.mul_le_mul hp (by omega))
    clear * - top hM; omega
  have bd {x : ℕ} (X : x.Prime) (b : x ≤ 1500000) : bounded 1500000 x := by
    simpa using bound_pwr X b 1
  have br : bounded 1500000 m := bound_prod (bound_prod (bd P (by omega)) (bd Q (by omega))) (bd R tr)
  have C {x : ℕ} (X : x.Prime) (b : 2475 ≤ x) : Nat.Coprime 113591595 x := by
    have f {i : ℕ} (lo : 0 < i) (hi : i ≤ 2000) : i.Coprime x :=
      (X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd lo h; omega)).symm
    change Nat.Coprime (195*437*1333) x
    exact ((f (i:=195) (by decide) (by decide)).mul_left (f (i:=437) (by decide) (by decide))).mul_left
      (f (i:=1333) (by decide) (by decide))
  have sigV : sig (113591595*m) = 227082240*((1+p)*(1+q)*(1+r)) := by
    have cm : Nat.Coprime 113591595 m := ((C P hp).mul_right (C Q (by omega))).mul_right (C R (by omega))
    have cpr := (Nat.coprime_primes P R).mpr (show p ≠ r by omega)
    have cqr := (Nat.coprime_primes Q R).mpr (show q ≠ r by omega)
    have cpq := (Nat.coprime_primes P Q).mpr (show p ≠ q by omega)
    have fixed : sig 113591595 = 227082240 := by
      change sig (2641665*43) = _
      rw [sig_mul (by decide : Nat.Coprime 2641665 43),sigK,sig_prime (by norm_num : Nat.Prime 43)]
    rw [sig_mul cm,fixed]
    unfold m
    rw [sig_mul (cpr.mul_left cqr),sig_mul cpq,sig_prime P,sig_prime Q,sig_prime R]
  have cp {x : ℕ} (X : x.Prime) (b : 5 < x) : x.Coprime 5 :=
    X.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0 < 5) h; omega)
  have co : (22718319*m).Coprime 5 := Nat.Coprime.mul_left (by decide)
    (((cp P (by omega)).mul_left (cp Q (by omega))).mul_left (cp R (by omega)))
  have rel : 113591595*m = 22718319*m*5 := by ring
  have ne : sig (113591595*m) ≠ 2*(113591595*m)+30 :=
    fun h => no30 p q r P Q R hp hq hr top (sigV.symm.trans h)
  have mult : 12 ∣ sig (113591595*m) := by rw [sigV]; exact dvd_mul_of_dvd_left (by decide) _
  rw [rel] at ne mult
  refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) br (by decide) coinsF certF
    start (by decide) initial (by decide) (by decide) ?_ hw hd
  intro E pos h6 lo h
  have oddN : Odd (22718319*m) := (show Odd 22718319 by decide).mul
    (((P.odd_of_ne_two (by omega)).mul (Q.odd_of_ne_two (by omega))).mul (R.odd_of_ne_two (by omega)))
  rcases smallB pos h6 lo h oddN mult ne with rfl|rfl
  · exact ⟨{1,5},by decide,by decide⟩
  · exact ⟨{5,13},by decide,by decide⟩

private lemma caseF :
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
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, true), (43, 1, true)] 2475 3 (10 ^ 21) := by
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
  have eq5 : 1 = e5 := g5 rfl
  subst e5
  have eq6 : 1 = e6 := g6 rfl
  subst e6
  intro n top hw hd
  have en : n = 113591595*p^a*q^b*r^c := by simp [n]; ring
  rw [en] at top hw hd
  exact boxF p q r P Q R hp hq hr a b c ha hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := caseF
