import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- Deficiency before the last prime and AM–GM imply that the product of
   the last four primes is at least 683⁴. The same argument with an extra
   23 or 31 excludes both. Proper-divisor sums reach an interval from 19.
   Excess is divisible by 18, and the case of equality is excluded by
   sieving prime successors and factoring the equation in the last pair. -/
namespace Pair31
open Finset ArithmeticFunction

private def Covers (n u : ℕ) : Prop :=
  ∀ t, 19 ≤ t → t ≤ u → ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = t

private def reachable : List ℕ → ℕ → Bool
  | [], t => t == 0
  | d :: ds, t => reachable ds t || (decide (d ≤ t) && reachable ds (t-d))

private lemma reachable_sound {ds : List ℕ} {t : ℕ} (nd : ds.Nodup)
    (h : reachable ds t = true) : ∃ s : Finset ℕ, (∀ i ∈ s, i ∈ ds) ∧ ∑ i ∈ s, i = t := by
  induction ds generalizing t with
  | nil => simp [reachable] at h; exact ⟨∅, by simp, by simp [h]⟩
  | cons d ds ih =>
    obtain ⟨hd, hn⟩ := List.nodup_cons.mp nd
    simp only [reachable, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨hle,h⟩
    · obtain ⟨s,hs,he⟩ := ih hn h
      exact ⟨s,fun i hi => List.mem_cons_of_mem _ (hs i hi),he⟩
    · obtain ⟨s,hs,he⟩ := ih hn h
      refine ⟨insert d s, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs i hi)
      · rw [sum_insert (fun hm => hd (hs d hm)), he, Nat.add_sub_of_le hle]

private def initial : List ℕ := [1,3,7,9,13,21,23,27]

private def Window (b u : ℕ) : Prop := ∀ t, 19 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 68321799 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 27 85 := by
  have cert : ∀ t : Fin 86, 19 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 68321799 ∧ i ≤ 27 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 68321799 ∧ 67724774 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 68321799 ∧ d + 18 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Covers 68321799 67724774 := by
  induction ds generalizing b u with
  | nil =>
    simp only [certificate, decide_eq_true_eq] at h
    intro t lo hi
    obtain ⟨s,hs,he⟩ := w t lo (hi.trans h.2)
    refine ⟨s,?_,he⟩
    intro i hi
    exact Nat.mem_properDivisors.mpr ⟨(hs i hi).1,lt_of_le_of_lt (hs i hi).2 h.1⟩
  | cons d ds ih =>
    simp only [certificate, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hbd,hd,hdu⟩,hc⟩ := h
    apply ih _ hc
    intro t lo hi
    by_cases ht : t ≤ u
    · obtain ⟨s,hs,he⟩ := w t lo ht
      exact ⟨s,fun i hi => ⟨(hs i hi).1,(hs i hi).2.trans hbd.le⟩,he⟩
    obtain ⟨s,hs,he⟩ := w (t-d) (by omega) (by omega)
    refine ⟨insert d s,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact ⟨hd,le_rfl⟩
      · exact ⟨(hs i hi).1,(hs i hi).2.trans hbd.le⟩
    · rw [sum_insert (fun hm => hbd.not_ge (hs d hm).2),he]
      omega

private lemma regular : Covers 68321799 67724774 := by
  exact extend (ds := [31,39,63,69,81,91,93,117,161,169,189,207,217,273,
    279,299,351,403,483,507,567,621,651,713,819,837,897,1053,
    1183,1209,1449,1521,1863,1953,2093,2139,2457,2511,2691,2821,3549,3627,
    3887,4347,4563,4991,5239,5859,6279,6417,7371,8073,8463,9269,10647,10881,
    11661,13041,13689,14973,15717,17577,18837,19251,24219,25389,27209,27807,31941,32643,
    34983,36673,44919,47151,56511,57753,64883,76167,81627,83421,95823,104949,110019,120497,
    134757,141453,169533,194649,228501,244881,250263,314847,330057,361491,404271,424359,583947,734643,
    750789,843479,990171,1084473,1751841,2203929,2530437,2970513,3253419,5255523,7591311,9760257,22773933])
    start (by decide +kernel)

/-- A subset and a scaled subset are disjoint because the scale does not divide the base. -/
private lemma attach {n p a b : ℕ} (hp : 0 < p) (fresh : ¬ p ∣ n)
    (ha : ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = a)
    (hb : ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = b) :
    ∃ s ⊆ (n*p).properDivisors, ∑ i ∈ s, i = a + b*p := by
  obtain ⟨s,hs,he⟩ := ha
  obtain ⟨t,ht,hf⟩ := hb
  have dis : Disjoint s (t.image (· * p)) := by
    refine disjoint_left.mpr ?_
    intro i hi him
    obtain ⟨j,_,rfl⟩ := mem_image.mp him
    exact fresh ((Nat.dvd_mul_left p j).trans (Nat.mem_properDivisors.mp (hs hi)).1)
  refine ⟨s ∪ t.image (· * p), ?_, ?_⟩
  · intro i hi
    apply Nat.mem_properDivisors.mpr
    rcases mem_union.mp hi with hi|hi
    · obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (hs hi)
      exact ⟨hd.trans (Nat.dvd_mul_right _ _),lt_of_lt_of_le hl (Nat.le_mul_of_pos_right n hp)⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp (ht hj)
      exact ⟨mul_dvd_mul_right hd p, Nat.mul_lt_mul_of_pos_right hl hp⟩
  · rw [sum_union dis, sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h),
        ← sum_mul, he, hf]

private lemma lift {n p u : ℕ} (h : Covers n u) (hp : 0 < p) (fresh : ¬ p ∣ n)
    (wide : 19*p + 19 ≤ u) : Covers (n*p) (u*(p+1)) := by
  have step : ∀ k : ℕ, 19 ≤ k → k ≤ u → Covers (n*p) (u+k*p) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro h7 t lo hi
      by_cases ht : t ≤ u
      · simpa using attach (b := 0) hp fresh (h t lo ht) ⟨∅,by simp,by simp⟩
      · have ht' := attach hp fresh (h (t-19*p) (by omega) (by omega)) (h 19 le_rfl h7)
        rwa [Nat.sub_add_cancel (by omega : 19*p ≤ t)] at ht'
    | succ k hk ih =>
      intro hku t lo hi
      by_cases ht : t ≤ u+k*p
      · exact ih (by omega) t lo ht
      · rw [Nat.succ_mul] at hi
        have ht' := attach hp fresh (h (t-(k+1)*p) (by rw [Nat.succ_mul]; omega)
          (by rw [Nat.succ_mul]; omega)) (h (k+1) (by omega) hku)
        rwa [Nat.sub_add_cancel (by rw [Nat.succ_mul]; omega : (k+1)*p ≤ t)] at ht'
  rw [mul_add,mul_one,add_comm]
  exact step u (by omega) le_rfl

private lemma append_prime {n p : ℕ} (hp : p.Prime) (hc : ¬ p ∣ n) :
    sigma 1 (n*p) = sigma 1 n * (p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc).symm.gcd_eq_one,
      sigma_one_apply p, hp.divisors]
  simp [Ne.symm hp.ne_one,add_comm]

private lemma sigma_mul {n p s t F S : ℕ} (hn : sigma 1 n = s) (hp : sigma 1 p = t)
    (cop : Nat.Coprime n p) (factor : F = n*p) (value : S = s*t) : sigma 1 F = S := by
  rw [factor,isMultiplicative_sigma.map_mul_of_coprime cop.gcd_eq_one,hn,hp,value]

private lemma sig13 : sigma 1 (3^4*7*13^2) = 177144 := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4*7) (13^2)),
    append_prime (p := 7) (by decide) (by decide), sigma_one_apply_prime_pow (by decide : Nat.Prime 13),
    sigma_one_apply_prime_pow Nat.prime_three]
  decide

private lemma sig23 : sigma 1 2203929 = 4251456 := by
  have s : sigma 1 23 = 24 := by
    rw [sigma_one_apply 23,(by decide : Nat.Prime 23).divisors]
    decide
  exact sigma_mul sig13 s (by decide) (by decide) (by decide)

private lemma sig31 : sigma 1 31 = 32 := by
  rw [sigma_one_apply 31,(by decide : Nat.Prime 31).divisors]
  decide

private lemma sum68321799 : sigma 1 68321799 = 136046592 :=
  sigma_mul sig23 sig31 (by decide) (by decide) (by decide)

private lemma square23 : sigma 1 1571401377 = 3134740224 := by
  have s : sigma 1 (23^2) = 553 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 23)]
    decide
  have h : sigma 1 50690367 = 97960632 := sigma_mul sig13 s (by decide) (by decide) (by decide)
  exact sigma_mul h sig31 (by decide) (by decide) (by decide)

private lemma square31 : sigma 1 2117975769 = 4221695808 := by
  have s : sigma 1 (31^2) = 993 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 31)]
    decide
  exact sigma_mul sig23 s (by decide) (by decide) (by decide)

private lemma fresh {p : ℕ} (hp : p.Prime) (h : 333 ≤ p) : ¬ p ∣ 68321799 := by
  change ¬ p ∣ 3^4*7*13^2*23*31
  simp only [hp.dvd_mul]
  intro he
  rcases he with (((a|a)|a)|a)|a
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3 < p) (hp.dvd_of_dvd_pow a)
  all_goals exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) a

private lemma proper_bound {n f g : ℕ} (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (hf : 0 < f) (hg : 1 < g) (dv : f*g ∣ n) : sigma 1 f < 2*f := by
  have sub : f < n := by
    apply lt_of_lt_of_le _ (Nat.le_of_dvd pos dv)
    simpa using Nat.mul_lt_mul_of_pos_left hg hf
  have de := primitive _ (Nat.mem_properDivisors.mpr ⟨(Nat.dvd_mul_right _ g).trans dv,sub⟩)
  unfold Nat.Deficient at de
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma lower {n a b c d : ℕ} (pa : a.Prime) (pb : b.Prime)
    (ha : 333 ≤ a) (ab : a < b) (bc : b < c)
    (dv : 68321799*a*b*c*d ∣ n) (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient) :
    456 ≤ b := by
  have fb : ¬ b ∣ 68321799*a := by
    rw [pb.dvd_mul]
    exact not_or_intro (fresh pb (by omega)) (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have k := proper_bound pos primitive
    (Nat.mul_pos (Nat.mul_pos (show 0 < 68321799 by decide) pa.pos) pb.pos)
    (show 1 < c by omega) ((Nat.dvd_mul_right _ d).trans dv)
  rw [append_prime pb fb,append_prime pa (fresh pa ha),sum68321799] at k
  by_contra! small
  have r := Nat.mul_le_mul (show 456*a ≤ 455*(a+1) by omega) (show 456*b ≤ 455*(b+1) by omega)
  nlinarith only [r,k,Nat.zero_le (a*b)]

private lemma sigma_three {F a b c : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ab : a < b) (bc : b < c) (fa : ¬ a ∣ F) (fb : ¬ b ∣ F) (fc : ¬ c ∣ F) :
    sigma 1 (F*a*b*c) = sigma 1 F*(a+1)*(b+1)*(c+1) := by
  have h₁ : ¬ b ∣ F*a := by
    rw [pb.dvd_mul]
    exact not_or_intro fb (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have h₂ : ¬ c ∣ F*a*b := by
    rw [pc.dvd_mul,pc.dvd_mul]
    exact not_or_intro (not_or_intro fc (Nat.not_dvd_of_pos_of_lt pa.pos (ab.trans bc)))
      (Nat.not_dvd_of_pos_of_lt pb.pos bc)
  rw [append_prime pc h₂,append_prime pb h₁,append_prime pa fa]

private lemma amgm2 (a b : ℕ) : 4*a*b ≤ (a+b)^2 := by
  have aux (x y : ℕ) (h : y ≤ x) : 4*x*y ≤ (x+y)^2 := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show (y+z+y)^2 = 4*(y+z)*y+z^2 by ring]
    omega
  rcases le_total a b with h | h
  · simpa only [mul_assoc,mul_comm,mul_left_comm,add_comm] using aux b a h
  exact aux a b h

private lemma amgm4 (a b c d : ℕ) : 4^4*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  calc
    _ = 4^2*((4*a*b)*(4*c*d)) := by ring
    _ ≤ 4^2*((a+b)^2*(c+d)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (amgm2 _ _) (amgm2 _ _))
    _ = (4*(a+b)*(c+d))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (amgm2 _ _) _
    _ = _ := by ring

private lemma amgm3 (a b c : ℕ) (pos : 0 < a+b+c) : 3^3*(a*b*c) ≤ (a+b+c)^3 := by
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 4^4) pos)
  calc
    _ = 4^4*(3*a*(3*b)*(3*c)*(a+b+c)) := by ring
    _ ≤ _ := (amgm4 (3*a) (3*b) (3*c) (a+b+c)).trans (le_of_eq (by ring))

private lemma cube {q r s L : ℕ} (qp : 0 < q) (rp : 0 < r) (sp : 0 < s)
    (hd : L*(q*r+q*s+r*s) < 3*(q*r*s)) :
    L^3 ≤ q*r*s := by
  let A := q*r+q*s+r*s
  let V := q*r*s
  have pos : 0 < V := Nat.mul_pos (Nat.mul_pos qp rp) sp
  have h : L*A < 3*V := hd
  have apos : 0 < A := Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos qp rp) _) _
  have ha : 3^3*V^2 ≤ A^3 := by
    have v := amgm3 (q*r) (q*s) (r*s) apos
    simpa only [V,A,sq,mul_assoc,mul_left_comm,mul_comm] using v
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 3^3) (pow_pos pos 2))
  calc
    _ = L^3*(3^3*V^2) := by unfold V; ring
    _ ≤ L^3*A^3 := Nat.mul_le_mul_left _ ha
    _ = (L*A)^3 := by ring
    _ ≤ (3*V)^3 := Nat.pow_le_pow_left h.le _
    _ = _ := by unfold V; ring

private lemma volume {n F a b c d S L : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ha : 333 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient)
    (factor : ∃ e : ℕ, 0 < e ∧ e < 333 ∧ F = 68321799*e) (dv : F*a*b*c*d ∣ n)
    (sm : sigma 1 F = S) (lp : 0 < L) (coeff : L*(2*F) ≤ (L+3)*S) : L^4 ≤ a*b*c*d := by
  obtain ⟨e,ep,eh,eq⟩ := factor
  have free {p : ℕ} (pp : p.Prime) (h : 333 ≤ p) : ¬ p ∣ F := by
    rw [eq,pp.dvd_mul]
    exact not_or_intro (fresh pp h) (Nat.not_dvd_of_pos_of_lt ep (by omega))
  have fp : 0 < F := eq.symm ▸ Nat.mul_pos (by decide) ep
  have sub := proper_bound pos primitive
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos fp pa.pos) pb.pos) pc.pos) (show 1 < d by omega) dv
  rw [sigma_three pa pb pc ab bc (free pa ha) (free pb (by omega)) (free pc (by omega)),sm] at sub
  have prod : L*(a*b+a*c+b*c) < 3*(a*b*c) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le S)
    have lo : S*(a*b*c+(a*b+a*c+b*c)) < 2*F*(a*b*c) := by
      nlinarith only [sub,Nat.zero_le S,Nat.zero_le (S*a),Nat.zero_le (S*b),Nat.zero_le (S*c)]
    nlinarith only [Nat.mul_lt_mul_of_pos_left lo lp,Nat.mul_le_mul_right (a*b*c) coeff]
  have cub := cube pa.pos pb.pos pc.pos prod
  have dd : L ≤ d := by
    have up := Nat.mul_le_mul (Nat.mul_le_mul (ab.trans (bc.trans cd)).le (bc.trans cd).le) cd.le
    by_contra! h
    have hl := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
    rw [show d^3 = d*d*d by ring] at hl
    exact hl.not_ge (cub.trans up)
  rw [pow_succ]
  exact Nat.mul_le_mul cub dd

private lemma powers {a b c d i j k l : ℕ} (ha : 333 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (vol : 683^4 ≤ a*b*c*d) (bound : 68321799*a^i*b^j*c^k*d^l < 10^21) :
    i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 := by
  have base {p e : ℕ} (hp : 333 ≤ p) (he : 0 < e) : p*333^(e-1) ≤ p^e := by
    have h := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hp (e-1))
    rwa [← pow_succ',Nat.sub_add_cancel he] at h
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 68321799 (base ha hi)) (base (by omega : 333 ≤ b) hj))
    (base (by omega : 333 ≤ c) hk)) (base (by omega : 333 ≤ d) hl)) bound
  have eq : 68321799*(a*333^(i-1))*(b*333^(j-1))*(c*333^(k-1))*(d*333^(l-1)) =
      68321799*(a*b*c*d)*333^((i-1)+(j-1)+(k-1)+(l-1)) := by
    simp only [pow_add]
    ring
  rw [eq] at h
  have sum : (i-1)+(j-1)+(k-1)+(l-1) < 1 := by
    by_contra! hlower
    have h' := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 68321799 vol)
      (Nat.pow_le_pow_right (by decide : 0 < 333) hlower)) h
    norm_num at h'
  omega

private def allowed (a : ℕ) : Bool :=
  Nat.gcd a (Nat.factorial 100) == 1 && Nat.gcd (a+1) 64883 == 1

private def candidates : List ℕ :=
  [373,379,397,409,421,439,457,463,487,499,523,541,547,577,
    607,613,631,661,673,691,709,733,739,751,757,787,823,829,
    859,877,907,967,997,1009,1033,1051,1069,1087,1093,1123,1129,1153,
    1171,1201,1213,1237,1249,1279,1291,1297,1303,1321,1327,1381,1423,1447,
    1453,1459,1489,1531,1543,1579,1597,1621,1627,1657,1669,1699,1723,1753,
    1759,1783,1789,1801,1831,1867,1873,1879,1933,1951,1993,1999,2011,2017,
    2083,2089,2137,2143,2179,2203,2221,2251,2269,2311,2341,2347,2371,2377,
    2383,2389,2467,2473,2503,2539,2551,2557,2593,2647,2671,2683,2689,2707,
    2719,2731,2749,2767,2791,2797,2803,2857,2887,2917,2971,3001,3019,3049,
    3061,3109,3169,3181,3187,3217,3229,3253,3259,3271,3307,3313,3319,3343,
    3361,3391,3433,3463,3469,3511,3517,3529,3547,3559,3571,3607,3631,3637,
    3643,3673,3697,3727,3733,3739,3823,3853,3889,3907,3931,3943,4021,4027,
    4051,4057,4099,4111,4177,4201,4219,4243,4261,4273,4327,4357,4363,4441,
    4447,4483,4513,4519,4561,4567,4597,4603,4621,4639,4651,4657,4663,4723,
    4729,4789,4813,4831,4903,4909,4933,4951,4957,4987,4993,4999,5023,5077,
    5101,5107,5113,5119,5167,5209,5227,5233,5281,5323,5413,5419,5437,5443,
    5449,5479,5503,5521,5527,5569,5581,5623,5647,5653,5659,5689,5701,5737,
    5743,5779,5791,5821,5839,5857,5869,5881,5923,6007,6037,6043,6067,6073,
    6079,6091,6121,6133,6151,6211,6217,6247,6277,6337,6361,6367,6373,6379,
    6427,6451,6469,6529,6547,6553,6619,6637,6661,6673,6679,6703,6709,6763,
    6781,6793,6823,6829,6841,6871,6883,6907,6949,6961,6997,7039,7057,7159,
    7177,7207,7213,7219,7243,7297,7309,7333,7351,7369,7393,7411,7417,7459,
    7477,7507,7537,7549,7561,7603,7621,7639,7717,7723,7753,7759,7789,7879,
    7927,7933,7963,8011,8017,8053,8089,8101,8167,8179,8191,8209,8221,8263,
    8269,8311,8317,8353,8377,8389,8419,8443,8461,8467,8521,8563,8599,8629,
    8641,8677,8689,8713,8719,8731,8737,8779,8821,8863,8887,8893,8929,8941,
    8971,9007,9013,9049,9067,9091,9103,9109,9133,9157,9181,9187,9241,9277,
    9283,9319,9343,9349,9391,9397,9403,9433,9439,9511,9601,9643,9649,9661,
    9679,9721,9739,9769,9781,9787,9811,9817]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma candidates_eq :
    candidates = (List.range' 337 1581 6).filter allowed := by decide +kernel

/- The two smaller primes a,b determine T=σ(Bab), A=2Bab−T and C=T²+A(T−18).
The ordered pair c<d makes Ac<2T and (Ac−T)(Ad−T)=C. -/
private def testThird (A T C : ℕ) : List ℕ → Bool
  | [] => true
  | c::cs => decide (2*T ≤ A*c) || (C % (A*c-T) != 0 && testThird A T C cs)

private def testSecond (a : ℕ) : List ℕ → Bool
  | [] => true
  | b::bs =>
    let T := 136046592*(a+1)*(b+1)
    let A := 136643598*a*b-T
    decide (10^21 ≤ 68321799*a*b^3) ||
      ((decide (b ≤ a) || testThird A T (T*T+A*(T-18)) bs) && testSecond a bs)

private def first : ℕ → ℕ → Bool
  | 0,z => !allowed (6*z+1) || testSecond (6*z+1) candidates
  | k+1,z => first k z && first k (z+2^k)

private lemma sorted : candidates.Pairwise (· < ·) := by
  rw [candidates_eq]
  exact List.Pairwise.filter _ (List.pairwise_lt_range' 6)

private lemma candidate {a : ℕ} (ha : 333 ≤ a) (hu : a < 9820)
    (res : a = 6*(a/6)+1) (ok : allowed a = true) : a ∈ candidates := by
  rw [candidates_eq,List.mem_filter,List.mem_range']
  exact ⟨⟨a/6-56,by omega,by omega⟩,ok⟩

private lemma third_sound {A T C c : ℕ} {cs : List ℕ} (sorted : cs.Pairwise (· < ·))
    (ok : testThird A T C cs = true) (mem : c ∈ cs) (hi : A*c < 2*T) : ¬ (A*c-T) ∣ C := by
  induction cs with
  | nil => simp at mem
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have le : x ≤ c := by
      rcases List.mem_cons.mp mem with rfl | h
      · omega
      · exact (hx c h).le
    have hy := Nat.mul_le_mul_left A le
    simp only [testThird,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h|⟨h,ht⟩
    · omega
    rcases List.mem_cons.mp mem with rfl | hm
    · simpa [Nat.dvd_iff_mod_eq_zero] using h
    · exact ih hs ht hm

private lemma second_sound {a b c A T : ℕ} {bs : List ℕ} (sorted : bs.Pairwise (· < ·))
    (ok : testSecond a bs = true) (mb : b ∈ bs) (mc : c ∈ bs) (ab : a < b) (bc : b < c)
    (bound : 68321799*a*b^3 < 10^21) (tdef : T = 136046592*(a+1)*(b+1))
    (adef : A = 136643598*a*b-T) (hi : A*c < 2*T) : ¬ (A*c-T) ∣ T*T+A*(T-18) := by
  induction bs with
  | nil => simp at mb
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have le : x ≤ b := by
      rcases List.mem_cons.mp mb with rfl | h
      · omega
      · exact (hx b h).le
    have hy := Nat.mul_le_mul_left (68321799*a) (Nat.pow_le_pow_left le 3)
    have mc' : c ∈ xs := (List.mem_cons.mp mc).resolve_left (by omega)
    simp only [testSecond,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h|⟨h,ht⟩
    · omega
    rcases List.mem_cons.mp mb with rfl | hm
    · apply third_sound hs _ mc' hi
      rw [adef,tdef]
      exact h.resolve_left (by omega)
    · exact ih hs ht hm mc'

private lemma first_sound {k z w : ℕ} (ok : first k z = true) (lo : z ≤ w) (hi : w < z+2^k)
    (good : allowed (6*w+1) = true) : testSecond (6*w+1) candidates = true := by
  induction k generalizing z with
  | zero =>
    have : w = z := by simp at hi; omega
    subst w
    simpa only [first,good,Bool.not_true,Bool.false_or] using ok
  | succ k ih =>
    rw [first,Bool.and_eq_true] at ok
    rw [pow_succ] at hi
    rcases lt_or_ge w (z+2^k) with h|h
    · exact ih ok.1 lo h
    · exact ih ok.2 h (by omega)

set_option maxHeartbeats 2500000 in
private lemma exception_test {a b c d : ℕ}
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 333 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (bound : 68321799*a*b*c*d < 10^21) (hb : 456 ≤ b)
    (h₀ : 136046592*(a+1)*(b+1)*(c+1)*(d+1) = 2*(68321799*a*b*c*d)+18)
    (cert : first 9 56 = true) : False := by
  have eq : 15116288*(a+1)*(b+1)*(c+1)*(d+1) = 2*(7591311*a*b*c*d)+2 := by
    apply Nat.mul_left_cancel (by decide : 0 < 9)
    convert h₀ using 1 <;> ring
  let M := 15116288*(a+1)*(b+1)*(c+1)*(d+1)
  have mt : 3 ∣ 2*(7591311*a*b*c*d) := by
    apply dvd_mul_of_dvd_right
    repeat apply dvd_mul_of_dvd_left
    decide
  have mod3 {p : ℕ} (pp : p.Prime) (ph : 333 ≤ p) (div : p+1 ∣ M) :
      p = 6*(p/6)+1 := by
    have odd := pp.eq_two_or_odd
    have nd : ¬3 ∣ p := by rw [Nat.dvd_prime pp]; omega
    have ne : ¬3 ∣ p+1 := by
      intro h
      have h' := h.trans div
      unfold M at h'
      omega
    have cases : p = 6*(p/6)+1 ∨ p = 6*(p/6)+3 ∨ p = 6*(p/6)+5 := by omega
    rcases cases with h|h|h <;> omega
  have ha' : a+1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _) _) _
  have hb' : b+1 ∣ M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _) _
  have hc' : c+1 ∣ M := dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _
  have hd' : d+1 ∣ M := Nat.dvd_mul_left _ _
  have ra := mod3 pa ha ha'
  have rb := mod3 pb (by omega) hb'
  have rc := mod3 pc (by omega) hc'
  have rd := mod3 pd (by omega) hd'
  have good {p : ℕ} (pp : p.Prime) (ph : 333 ≤ p) (div : p+1 ∣ M) : allowed p = true := by
    have hp : Nat.gcd p (Nat.factorial 100) = 1 :=
      pp.coprime_iff_not_dvd.mpr (by rw [pp.dvd_factorial]; omega)
    have hd := Nat.gcd_dvd_right (p+1) 64883
    have h₁ := (Nat.gcd_dvd_left (p+1) 64883).trans div
    have h₂ : 64883 ∣ 2*(7591311*a*b*c*d) := by
      apply dvd_mul_of_dvd_right
      repeat apply dvd_mul_of_dvd_left
      decide
    unfold M at h₁
    rw [eq,Nat.dvd_add_right (hd.trans h₂)] at h₁
    have h₃ : Nat.gcd (p+1) 64883 ∣ 1 := Nat.dvd_gcd hd h₁
    simp [allowed,hp,Nat.eq_one_of_dvd_one h₃]
  have ah : a < 1956 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 68321799 low) (low.trans ab.le)) (by omega : 1956 ≤ c))
      (by omega : 1956 ≤ d)) bound
    norm_num at h
  have ch : c < 9820 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 68321799 ha) hb) low) (low.trans cd.le)) bound
    norm_num at h
  have bh : 68321799*a*b^3 < 10^21 := by
    rw [pow_succ,pow_two,← mul_assoc,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ bc.le) (bc.trans cd).le) bound
  have ga := good pa ha ha'
  have mb := candidate (by omega : 333 ≤ b) (by omega) rb (good pb (by omega) hb')
  have mc := candidate (by omega : 333 ≤ c) ch rc (good pc (by omega) hc')
  have ok := first_sound (w := a/6) cert (by omega) (by norm_num; omega) (by rwa [← ra])
  rw [← ra] at ok
  let T := 136046592*(a+1)*(b+1)
  let A := 136643598*a*b-T
  have hT : 18 < T := by
    unfold T
    nlinarith only [Nat.zero_le a,Nat.zero_le b,Nat.zero_le (a*b)]
  have hA : A+T = 136643598*a*b := by
    apply Nat.sub_add_cancel
    change T*(c+1)*(d+1) = _ at h₀
    by_contra! big
    nlinarith only [h₀,hT,Nat.mul_le_mul_right d (Nat.mul_le_mul_right c big.le),
      Nat.zero_le (T*c),Nat.zero_le (T*d)]
  have exc : A*c*d + 18 = T*(c+d+1) := by
    change T*(c+1)*(d+1) = _ at h₀
    nlinarith only [h₀,congrArg (fun x => x*c*d) hA]
  have hi : A*c < 2*T := by
    by_contra! hn
    nlinarith only [exc,Nat.mul_le_mul_right d hn,Nat.mul_le_mul_left T cd]
  have lt : T < A*c := by
    by_contra! hn
    nlinarith only [exc,hT,Nat.mul_le_mul_right d hn,Nat.zero_le (T*c)]
  have lt' := lt.trans_le (Nat.mul_le_mul_left A cd.le)
  apply second_sound (T := T) (A := A) sorted ok mb mc ab bc bh rfl rfl hi
  refine ⟨A*d-T,?_⟩
  have h₁ := congrArg (fun x => x * (A*d-T)) (Nat.sub_add_cancel lt.le)
  have h₂ := congrArg (fun x => x * (A*c)) (Nat.sub_add_cancel lt'.le)
  have h₃ := congrArg (fun x => x * T) (Nat.sub_add_cancel lt'.le)
  have h₄ := congrArg (fun x => x * A) (Nat.sub_add_cancel hT.le)
  nlinarith only [h₁,h₂,h₃,h₄,congrArg (fun x => x*A) exc]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma impossible {a b c d : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 333 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (bound : 68321799*a*b*c*d < 10^21) (hw : Nat.Weird (68321799*a*b*c*d))
    (hb : 456 ≤ b) (cert : first 9 56 = true) : False := by
  have fa := fresh pa (by omega)
  have fb : ¬ b ∣ 68321799*a := by
    rw [pb.dvd_mul]
    exact not_or_intro (fresh pb (by omega)) (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have fc : ¬ c ∣ 68321799*a*b := by
    rw [pc.dvd_mul,pc.dvd_mul]
    exact not_or_intro (not_or_intro (fresh pc (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (ab.trans bc))) (Nat.not_dvd_of_pos_of_lt pb.pos bc)
  have fd : ¬ d ∣ 68321799*a*b*c := by
    rw [pd.dvd_mul,pd.dvd_mul,pd.dvd_mul]
    exact not_or_intro (not_or_intro (not_or_intro (fresh pd (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (by omega))) (Nat.not_dvd_of_pos_of_lt pb.pos (by omega)))
      (Nat.not_dvd_of_pos_of_lt pc.pos cd)
  have dh : d ≤ 211400 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 68321799 ha) hb) (hb.trans bc.le))) bound
    omega
  have va := lift regular pa.pos fa (by omega)
  have vb := lift va pb.pos fb (by omega)
  have xa := Nat.le_mul_of_pos_right 67724774 (by omega : 0 < a+1)
  have xb := Nat.le_mul_of_pos_right (67724774*(a+1)) (by omega : 0 < b+1)
  have xc := Nat.le_mul_of_pos_right (67724774*(a+1)*(b+1)) (by omega : 0 < c+1)
  have vc := lift vb pc.pos fc (by omega)
  have vd := lift vc pd.pos fd (by omega)
  have total : (∑ i ∈ (68321799*a*b*c*d).properDivisors, i) + 68321799*a*b*c*d =
      136046592*(a+1)*(b+1)*(c+1)*(d+1) := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, ← sigma_one_apply,
      append_prime pd fd,append_prime pc fc,append_prime pb fb,append_prime pa fa,sum68321799]
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le h.le
  have eq : 136046592*(a+1)*(b+1)*(c+1)*(d+1) = 2*(68321799*a*b*c*d)+t := by omega
  have pos : 0 < 68321799*a*b*c*d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) pa.pos) pb.pos) pc.pos) pd.pos
  have cover : ∃ s ⊆ (68321799*a*b*c*d).properDivisors, ∑ i ∈ s, i = t := by
    by_cases big : 19 ≤ t
    · apply vd t big
      have aux (x : ℕ) (hx : 333 ≤ x) : 6*(x+1) ≤ 7*x := by omega
      have est := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (aux a ha)
        (aux b (ha.trans ab.le))) (aux c (ha.trans (ab.trans bc).le)))
        (aux d (ha.trans (ab.trans (bc.trans cd)).le))
      nlinarith only [est,eq,Nat.zero_le (a*b*c*d)]
    have gap : 18 ∣ t := by
      have h₁ : 18 ∣ 2*(68321799*a*b*c*d) := by
        apply Nat.mul_dvd_mul (dvd_refl 2) (show 9 ∣ 68321799*a*b*c*d from ?_)
        repeat apply dvd_mul_of_dvd_left
        decide
      apply (Nat.dvd_add_right h₁).mp
      rw [← eq]
      repeat apply dvd_mul_of_dvd_left
      decide
    have heq : t = 18 := by omega
    rw [heq] at eq
    exact (exception_test pa pb pc pd ha ab bc cd bound hb eq cert).elim
  obtain ⟨s,hs,hsum⟩ := cover
  have hd := sum_sdiff hs (f := fun i => i)
  exact hw.2 ⟨pos,(68321799*a*b*c*d).properDivisors \ s,sdiff_subset,by omega⟩


private lemma combine {k z : ℕ} (left : first k z = true) (right : first k (z+2^k) = true) :
    first (k+1) z = true := by
  rw [first,left,right]; rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows56 : first 2 56 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows60 : first 1 60 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows62 : first 0 62 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows63 : first 0 63 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows64 : first 1 64 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows66 : first 0 66 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows67 : first 0 67 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows68 : first 0 68 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows69 : first 0 69 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows70 : first 0 70 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows71 : first 0 71 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows72 : first 2 72 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows76 : first 0 76 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows77 : first 0 77 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows78 : first 1 78 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows80 : first 3 80 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows88 : first 4 88 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows104 : first 4 104 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows120 : first 6 120 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows184 : first 7 184 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows312 : first 7 312 = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private lemma rows440 : first 7 440 = true := by decide +kernel

private lemma all_rows : first 9 56 = true :=
  (combine (combine (combine (combine (combine (combine (combine rows56
    (combine rows60
    (combine rows62 rows63)))
    (combine (combine rows64
    (combine rows66 rows67))
    (combine (combine rows68 rows69)
    (combine rows70 rows71))))
    (combine (combine rows72
    (combine (combine rows76 rows77) rows78)) rows80))
    (combine rows88 rows104)) rows120) rows184)
    (combine rows312 rows440))

end Pair31

open Pair31 in
set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro xs ys h _
  obtain ⟨hxs,hys,hlen⟩ := h
  obtain ⟨⟨a,i⟩,⟨b,j⟩,⟨c,k⟩,⟨d,l⟩,rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.foldr,and_true] at hys
  obtain ⟨ha,_,pa,_,hi,hb,_,pb,_,hj,hc,_,pc,_,hk,hd,_,pd,_,hl⟩ := hys
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨w,ew⟩,_,⟨_,rfl,_,hw⟩,⟨⟨x,ex⟩,_,⟨_,rfl,_,hx⟩,
    ⟨⟨y,ey⟩,_,⟨_,rfl,_,hy⟩,⟨⟨z,ez⟩,_,⟨_,rfl,hz,_⟩,
    ⟨⟨v,ev⟩,_,⟨_,rfl,hv,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 4 = ew := hw trivial
  obtain rfl : 1 = ex := hx trivial
  obtain rfl : 2 = ey := hy trivial
  change 1 ≤ ez at hz
  change 1 ≤ ev at hv
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,pow_one,← mul_assoc]
  intro bound hw primitive
  have div {v w : ℕ} (g : v ≤ ez) (h : w ≤ ev) :
      3^4*7*13^2*23^v*31^w*a*b*c*d ∣ 3^4*7*13^2*23^ez*31^ev*a^i*b^j*c^k*d^l := by
    have one {p e : ℕ} (h : 0 < e) : p ∣ p^e := by
      simpa using Nat.pow_dvd_pow p (show 1 ≤ e from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) (Nat.pow_dvd_pow 23 g))
        (Nat.pow_dvd_pow 31 h)) (one hi)) (one hj)) (one hk)) (one hl)
  have pos : 0 < 3^4*7*13^2*23^ez*31^ev*a^i*b^j*c^k*d^l :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) (pow_pos
      (by decide) _)) (pow_pos pa.pos _)) (pow_pos pb.pos _)) (pow_pos pc.pos _)) (pow_pos pd.pos _)
  have ab : a < b := by omega
  have bc : b < c := by omega
  have cd : c < d := by omega
  obtain rfl | g := hz.eq_or_lt
  · obtain rfl | h := hv.eq_or_lt
    · have bl := lower pa pb ha ab bc (d := d) (div le_rfl le_rfl) pos primitive
      have vol := volume (L := 683) pa pb pc ha ab bc cd pos primitive
        ⟨1,by decide,by decide,by decide⟩ (div le_rfl le_rfl) sum68321799 (by decide) (by decide)
      obtain ⟨rfl,rfl,rfl,rfl⟩ := powers ha ab bc cd hi hj hk hl vol bound
      simp only [pow_one] at bound hw
      exact impossible pa pb pc pd ha ab bc cd bound hw bl all_rows
    · have vol := volume (L := 888) pa pb pc ha ab bc cd pos primitive
        ⟨31,by decide,by decide,by decide⟩ (div le_rfl h) square31 (by decide) (by decide)
      have fit : 2117975769*a*b*c*d < 10^21 := lt_of_le_of_lt (Nat.le_of_dvd pos (div le_rfl h)) bound
      simp only [mul_assoc] at vol fit
      omega
  · have vol := volume (L := 1166) pa pb pc ha ab bc cd pos primitive
      ⟨23,by decide,by decide,by decide⟩ (div g hv) square23 (by decide) (by decide)
    have fit : 1571401377*a*b*c*d < 10^21 := lt_of_le_of_lt (Nat.le_of_dvd pos (div g hv)) bound
    simp only [mul_assoc] at vol fit
    omega
