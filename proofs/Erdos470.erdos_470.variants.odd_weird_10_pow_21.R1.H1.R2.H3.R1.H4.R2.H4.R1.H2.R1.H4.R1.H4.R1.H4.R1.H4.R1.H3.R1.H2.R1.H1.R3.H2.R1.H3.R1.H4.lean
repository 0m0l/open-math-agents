import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H3_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- A second 23 forces an abundant proper divisor. In the remaining case
   deficiency through the second large prime gives its lower bound of 499,
   so none of the four large primes can repeat. Subset sums of divisors of
   3⁴·7·17²·19·23 reach 12 and an interval starting at 16. The sole remaining
   possible excess, six, is excluded by factoring in the last two primes. -/
namespace Tail23
open Finset ArithmeticFunction

private def Covers (n u : ℕ) : Prop :=
  ∀ t, 16 ≤ t → t ≤ u → ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = t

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

private def initial : List ℕ := [1,3,7,9,17,19,21,23]

private def Window (b u : ℕ) : Prop := ∀ t, 16 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 71608131 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 23 84 := by
  have cert : ∀ t : Fin 85, 16 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 71608131 ∧ i ≤ 23 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 71608131 ∧ 71036333 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 71608131 ∧ d + 15 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Covers 71608131 71036333 := by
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

private lemma regular : Covers 71608131 71036333 := by
  exact extend (ds := [27,51,57,63,69,81,119,133,153,161,171,189,207,289,
    323,357,391,399,437,459,483,513,567,621,867,969,1071,1173,
    1197,1311,1377,1449,1539,1863,2023,2261,2601,2737,2907,3059,3213,3519,
    3591,3933,4347,5491,6069,6647,6783,7429,7803,8211,8721,9177,9639,10557,
    10773,11799,13041,16473,18207,19941,20349,22287,23409,24633,26163,27531,31671,35397,
    38437,46529,49419,52003,54621,59823,61047,66861,73899,82593,115311,126293,139587,148257,
    156009,163863,179469,183141,200583,221697,247779,345933,378879,418761,444771,468027,538407,601749,
    884051,1037799,1136637,1256283,1404081,2652153,3113397,3409911,3768849,4212243,7956459,10229733,23869377])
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
    (wide : 16*p + 16 ≤ u) : Covers (n*p) (u*(p+1)) := by
  have step : ∀ k : ℕ, 16 ≤ k → k ≤ u → Covers (n*p) (u+k*p) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro h7 t lo hi
      by_cases ht : t ≤ u
      · simpa using attach (b := 0) hp fresh (h t lo ht) ⟨∅,by simp,by simp⟩
      · have ht' := attach hp fresh (h (t-16*p) (by omega) (by omega)) (h 16 le_rfl h7)
        rwa [Nat.sub_add_cancel (by omega : 16*p ≤ t)] at ht'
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

private lemma prefixSum : sigma 1 3113397 = 5943520 := by
  have sub : sigma 1 (3^4*7*17^2) = 297176 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4*7) (17^2)),
      append_prime (p := 7) (by decide) (by decide),sigma_one_apply_prime_pow Nat.prime_three,
      sigma_one_apply_prime_pow (by decide : Nat.Prime 17)]
    decide
  have p : sigma 1 19 = 20 := by
    rw [sigma_one_apply 19,(by decide : Nat.Prime 19).divisors]
    decide
  exact sigma_mul sub p (by decide) (by decide) (by decide)

private lemma sum71608131 : sigma 1 71608131 = 142644480 := by
  have p : sigma 1 23 = 24 := by
    rw [sigma_one_apply 23,(by decide : Nat.Prime 23).divisors]
    decide
  exact sigma_mul prefixSum p (by decide) (by decide) (by decide)

private lemma sum1646987013 : sigma 1 1646987013 = 3286766560 := by
  have p : sigma 1 (23^2) = 553 := by
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 23)]
    decide
  exact sigma_mul prefixSum p (by decide) (by decide) (by decide)

private lemma fresh {p : ℕ} (hp : p.Prime) (h : 399 ≤ p) : ¬ p ∣ 71608131 := by
  change ¬ p ∣ 3^4*7*17^2*19*23
  simp only [hp.dvd_mul]
  intro he
  rcases he with (((a|a)|a)|a)|a
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3 < p) (hp.dvd_of_dvd_pow a)
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 7 < p) a
  · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 17 < p) (hp.dvd_of_dvd_pow a)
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
    (ha : 399 ≤ a) (ab : a < b) (bc : b < c)
    (dv : 71608131*a*b*c*d ∣ n) (pos : 0 < n) (primitive : ∀ k ∈ n.properDivisors, k.Deficient) :
    499 ≤ b := by
  have fb : ¬ b ∣ 71608131*a := by
    rw [pb.dvd_mul]
    exact not_or_intro (fresh pb (by omega)) (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have k := proper_bound pos primitive
    (Nat.mul_pos (Nat.mul_pos (show 0 < 71608131 by decide) pa.pos) pb.pos)
    (show 1 < c by omega) ((Nat.dvd_mul_right _ d).trans dv)
  rw [append_prime pb fb,append_prime pa (fresh pa ha),sum71608131] at k
  by_contra! small
  have r := Nat.mul_le_mul (show 499*a ≤ 498*(a+1) by omega) (show 499*b ≤ 498*(b+1) by omega)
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

set_option maxHeartbeats 1200000 in
private lemma excess_power {n F a b c d : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ha : 399 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (which : F = 1646987013) (dv : F*a*b*c*d ∣ n)
    (pos : 0 < n) (bound : n < 10^21) (primitive : ∀ k ∈ n.properDivisors, k.Deficient) :
    False := by
  have Fmin : 1646987013 ≤ F := by omega
  have fit := Nat.le_of_dvd pos dv
  have lim := lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.mul_le_mul_right c
    (Nat.mul_le_mul_right b (Nat.mul_le_mul_right a Fmin)))) (fit.trans_lt bound)
  have amax : a ≤ 883 := by
    by_contra! high
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 1646987013 high.le) (by omega : 883 ≤ b))
      (by omega : 883 ≤ c)) (by omega : 883 ≤ d)) lim
    norm_num at h
  have bmax : b ≤ 1151 := by
    by_contra! high
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 1646987013 ha) high.le) (by omega : 1151 ≤ c))
      (by omega : 1151 ≤ d)) lim
    norm_num at h
  have cmax : c ≤ 1953 := by
    by_contra! high
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 1646987013 ha) (ha.trans ab.le)) high.le) (by omega : 1953 ≤ d)) lim
    norm_num at h
  have free {p : ℕ} (hp : p.Prime) (h : 399 ≤ p) : ¬ p ∣ F := by
    rw [which]
    change ¬ p ∣ 71608131*23
    rw [hp.dvd_mul]
    exact not_or_intro (fresh hp h) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have sg := sigma_three pa pb pc ab bc (free pa ha) (free pb (by omega)) (free pc (by omega))
  have fp := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (show 0 < F by omega) pa.pos) pb.pos) pc.pos
  have sub : F*a*b*c < n := by
    apply lt_of_lt_of_le _ fit
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < d by omega) fp
  have de := primitive _ (Nat.mem_properDivisors.mpr ⟨(Nat.dvd_mul_right _ d).trans dv,sub⟩)
  unfold Nat.Deficient at de
  have low : sigma 1 F*(a+1)*(b+1)*(c+1) < 2*(F*a*b*c) := by
    rw [← sg,sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have est := Nat.mul_le_mul (Nat.mul_le_mul (show 884*a ≤ 883*(a+1) by omega)
    (show 1152*b ≤ 1151*(b+1) by omega)) (show 1954*c ≤ 1953*(c+1) by omega)
  rw [which,sum1646987013] at low
  nlinarith only [est,low,Nat.zero_le (a*b*c)]

private def allowed (a : ℕ) : Bool :=
  Nat.gcd a (Nat.factorial 83) == 1 && Nat.gcd (a+1) 52003 == 1

private def candidates : List ℕ :=
  [409,421,439,457,463,487,499,523,541,547,571,613,619,631,
    661,673,691,709,733,739,751,757,787,823,829,859,877,907,
    967,991,997,1009,1033,1039,1051,1069,1093,1117,1123,1129,1153,1171,
    1201,1213,1237,1249,1279,1297,1303,1321,1327,1381,1423,1429,1447,1453,
    1459,1489,1531,1543,1549,1579,1621,1627,1657,1663,1669,1723,1741,1753,
    1759,1783,1789,1831,1867,1873,1879,1933,1951,1993,1999,2011,2017,2053,
    2083,2131,2137,2143,2179,2221,2251,2269,2287,2293,2341,2347,2371,2377,
    2383,2389,2467,2473,2503,2521,2539,2551,2557,2593,2647,2671,2677,2683,
    2689,2707,2731,2749,2767,2791,2797,2803,2833,2857,2917,2971,3019,3049,
    3061,3067,3109,3169,3181,3187,3217,3253,3259,3271,3301,3307,3313,3319,
    3361,3391,3463,3469,3511,3517,3529,3547,3559,3607,3613,3631,3643,3673,
    3691,3697,3727,3733,3769,3823,3847,3853,3889,3907,3931,3967,4021,4051,
    4057,4099,4111,4153,4159,4177,4201,4219,4243,4261,4273,4327,4357,4363,
    4441,4447,4513,4519,4561,4567,4603,4621,4639,4651,4663,4723,4729,4789,
    4813,4831,4903,4909,4933,4951,4957,4987,4993,4999,5023,5077,5101,5107,
    5113,5119,5209,5227,5233,5323,5407,5413,5419,5437,5443,5449,5479,5503,
    5521,5527,5563,5569,5581,5647,5653,5659,5689,5701,5743,5791,5821,5827,
    5839,5857,5869,5923,5953,6007,6037,6043,6067,6073,6091,6121,6133,6151,
    6199,6211,6217,6247,6277,6337,6343,6361,6367,6373,6379,6427,6451,6469,
    6529,6547,6553,6571,6619,6637,6661,6673,6679,6703,6709,6781,6793,6823,
    6829,6841,6871,6883,6907,6949,6961,6967,6997,7039,7057,7159,7177,7213,
    7243,7297,7351,7369,7393,7417,7459,7477,7507,7537,7549,7591,7603,7621,
    7639,7669,7687,7723,7753,7759,7873,7879,7927,7933,7963,8011,8053,8059,
    8089,8101,8167,8179,8191,8209,8221,8263,8269,8293,8311,8317,8353]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma candidates_eq :
    candidates = (List.range' 403 1329 6).filter allowed := by decide +kernel

/- The two smaller primes a,b determine T=σ(Bab), A=2Bab−T and C=T²+A(T−6).
The ordered pair c<d makes Ac<2T and (Ac−T)(Ad−T)=C. -/
private def testThird (A T C : ℕ) : List ℕ → Bool
  | [] => true
  | c::cs => decide (2*T ≤ A*c) || (C % (A*c-T) != 0 && testThird A T C cs)

private def testSecond (a : ℕ) : List ℕ → Bool
  | [] => true
  | b::bs =>
    let T := 142644480*(a+1)*(b+1)
    let A := 143216262*a*b-T
    decide (10^21 ≤ 71608131*a*b^3) ||
      ((decide (b ≤ a) || testThird A T (T*T+A*(T-6)) bs) && testSecond a bs)

private def first : ℕ → ℕ → Bool
  | 0,z => !allowed (6*z+1) || testSecond (6*z+1) candidates
  | k+1,z => first k z && first k (z+2^k)

private lemma sorted : candidates.Pairwise (· < ·) := by
  rw [candidates_eq]
  exact List.Pairwise.filter _ (List.pairwise_lt_range' 6)

private lemma candidate {a : ℕ} (ha : 399 ≤ a) (hu : a < 8376)
    (res : a = 6*(a/6)+1) (ok : allowed a = true) : a ∈ candidates := by
  rw [candidates_eq,List.mem_filter,List.mem_range']
  exact ⟨⟨a/6-67,by omega,by omega⟩,ok⟩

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
    (bound : 71608131*a*b^3 < 10^21) (tdef : T = 142644480*(a+1)*(b+1))
    (adef : A = 143216262*a*b-T) (hi : A*c < 2*T) : ¬ (A*c-T) ∣ T*T+A*(T-6) := by
  induction bs with
  | nil => simp at mb
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have le : x ≤ b := by
      rcases List.mem_cons.mp mb with rfl | h
      · omega
      · exact (hx b h).le
    have hy := Nat.mul_le_mul_left (71608131*a) (Nat.pow_le_pow_left le 3)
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
    (ha : 399 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (bound : 71608131*a*b*c*d < 10^21) (hb : 499 ≤ b)
    (h₀ : 142644480*(a+1)*(b+1)*(c+1)*(d+1) = 2*(71608131*a*b*c*d)+6)
    (cert : first 8 67 = true) : False := by
  have eq : 47548160*(a+1)*(b+1)*(c+1)*(d+1) = 2*(23869377*a*b*c*d)+2 := by
    apply Nat.mul_left_cancel (by decide : 0 < 3)
    convert h₀ using 1 <;> ring
  let M := 47548160*(a+1)*(b+1)*(c+1)*(d+1)
  have mt : 3 ∣ 2*(23869377*a*b*c*d) := by
    apply dvd_mul_of_dvd_right
    repeat apply dvd_mul_of_dvd_left
    decide
  have mod3 {p : ℕ} (pp : p.Prime) (ph : 399 ≤ p) (div : p+1 ∣ M) :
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
  have good {p : ℕ} (pp : p.Prime) (ph : 399 ≤ p) (div : p+1 ∣ M) : allowed p = true := by
    have hp : Nat.gcd p (Nat.factorial 83) = 1 :=
      pp.coprime_iff_not_dvd.mpr (by rw [pp.dvd_factorial]; omega)
    have hd := Nat.gcd_dvd_right (p+1) 52003
    have h₁ := (Nat.gcd_dvd_left (p+1) 52003).trans div
    have h₂ : 52003 ∣ 2*(23869377*a*b*c*d) := by
      apply dvd_mul_of_dvd_right
      repeat apply dvd_mul_of_dvd_left
      decide
    unfold M at h₁
    rw [eq,Nat.dvd_add_right (hd.trans h₂)] at h₁
    have h₃ : Nat.gcd (p+1) 52003 ∣ 1 := Nat.dvd_gcd hd h₁
    simp [allowed,hp,Nat.eq_one_of_dvd_one h₃]
  have ah : a < 1934 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 71608131 low) (low.trans ab.le)) (by omega : 1934 ≤ c))
      (by omega : 1934 ≤ d)) bound
    norm_num at h
  have ch : c < 8376 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 71608131 ha) hb) low) (low.trans cd.le)) bound
    norm_num at h
  have bh : 71608131*a*b^3 < 10^21 := by
    rw [pow_succ,pow_two,← mul_assoc,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ bc.le) (bc.trans cd).le) bound
  have ga := good pa ha ha'
  have mb := candidate (by omega : 399 ≤ b) (by omega) rb (good pb (by omega) hb')
  have mc := candidate (by omega : 399 ≤ c) ch rc (good pc (by omega) hc')
  have ok := first_sound (w := a/6) cert (by omega) (by norm_num; omega) (by rwa [← ra])
  rw [← ra] at ok
  let T := 142644480*(a+1)*(b+1)
  let A := 143216262*a*b-T
  have hT : 6 < T := by
    unfold T
    nlinarith only [Nat.zero_le a,Nat.zero_le b,Nat.zero_le (a*b)]
  have hA : A+T = 143216262*a*b := by
    apply Nat.sub_add_cancel
    change T*(c+1)*(d+1) = _ at h₀
    by_contra! big
    nlinarith only [h₀,hT,Nat.mul_le_mul_right d (Nat.mul_le_mul_right c big.le),
      Nat.zero_le (T*c),Nat.zero_le (T*d)]
  have exc : A*c*d + 6 = T*(c+d+1) := by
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

private lemma exponents {a b c d i j k l : ℕ} (ha : 399 ≤ a) (hb : 499 ≤ b)
    (bc : b < c) (cd : c < d) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (bound : 71608131*a^i*b^j*c^k*d^l < 10^21) : i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 := by
  have base {p x e : ℕ} (hp : 399 ≤ p) (hx : x ≤ p) (he : 0 < e) :
      x*399^(e-1) ≤ p^e := by
    have h := Nat.mul_le_mul hx (Nat.pow_le_pow_left hp (e-1))
    rwa [← pow_succ',Nat.sub_add_cancel he] at h
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 71608131 (base ha ha hi)) (base (by omega) hb hj))
    (base (by omega) (hb.trans bc.le) hk)) (base (by omega) (hb.trans (bc.trans cd).le) hl)) bound
  have eq : 71608131*(399*399^(i-1))*(499*399^(j-1))*(499*399^(k-1))*(499*399^(l-1)) =
      71608131*399*499*499*499*399^((i-1)+(j-1)+(k-1)+(l-1)) := by
    simp only [pow_add]
    ring
  rw [eq] at h
  have sum : (i-1)+(j-1)+(k-1)+(l-1) < 1 := by
    by_contra! hlower
    have h' := lt_of_le_of_lt (Nat.mul_le_mul_left (71608131*399*499*499*499)
      (Nat.pow_le_pow_right (by decide : 0 < 399) hlower)) h
    norm_num at h'
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma impossible {a b c d : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 399 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (bound : 71608131*a*b*c*d < 10^21) (hw : Nat.Weird (71608131*a*b*c*d))
    (hb : 499 ≤ b) (cert : first 8 67 = true) : False := by
  have fa := fresh pa (by omega)
  have fb : ¬ b ∣ 71608131*a := by
    rw [pb.dvd_mul]
    exact not_or_intro (fresh pb (by omega)) (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have fc : ¬ c ∣ 71608131*a*b := by
    rw [pc.dvd_mul,pc.dvd_mul]
    exact not_or_intro (not_or_intro (fresh pc (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (ab.trans bc))) (Nat.not_dvd_of_pos_of_lt pb.pos bc)
  have fd : ¬ d ∣ 71608131*a*b*c := by
    rw [pd.dvd_mul,pd.dvd_mul,pd.dvd_mul]
    exact not_or_intro (not_or_intro (not_or_intro (fresh pd (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (by omega))) (Nat.not_dvd_of_pos_of_lt pb.pos (by omega)))
      (Nat.not_dvd_of_pos_of_lt pc.pos cd)
  have dh : d ≤ 141000 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 71608131 ha) hb) (hb.trans bc.le))) bound
    omega
  have va := lift regular pa.pos fa (by omega)
  have vb := lift va pb.pos fb (by omega)
  have xa := Nat.le_mul_of_pos_right 71036333 (by omega : 0 < a+1)
  have xb := Nat.le_mul_of_pos_right (71036333*(a+1)) (by omega : 0 < b+1)
  have xc := Nat.le_mul_of_pos_right (71036333*(a+1)*(b+1)) (by omega : 0 < c+1)
  have vc := lift vb pc.pos fc (by omega)
  have vd := lift vc pd.pos fd (by omega)
  have total : (∑ i ∈ (71608131*a*b*c*d).properDivisors, i) + 71608131*a*b*c*d =
      142644480*(a+1)*(b+1)*(c+1)*(d+1) := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, ← sigma_one_apply,
      append_prime pd fd,append_prime pc fc,append_prime pb fb,append_prime pa fa,sum71608131]
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le h.le
  have eq : 142644480*(a+1)*(b+1)*(c+1)*(d+1) = 2*(71608131*a*b*c*d)+t := by omega
  have pos : 0 < 71608131*a*b*c*d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) pa.pos) pb.pos) pc.pos) pd.pos
  have cover : ∃ s ⊆ (71608131*a*b*c*d).properDivisors, ∑ i ∈ s, i = t := by
    by_cases big : 16 ≤ t
    · apply vd t big
      have aux (x : ℕ) (hx : 399 ≤ x) : 6*(x+1) ≤ 7*x := by omega
      have est := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (aux a ha)
        (aux b (ha.trans ab.le))) (aux c (ha.trans (ab.trans bc).le)))
        (aux d (ha.trans (ab.trans (bc.trans cd)).le))
      nlinarith only [est,eq,Nat.zero_le (a*b*c*d)]
    have gap : 6 ∣ t := by
      have h₁ : 6 ∣ 2*(71608131*a*b*c*d) := by
        apply Nat.mul_dvd_mul (dvd_refl 2) (show 3 ∣ 71608131*a*b*c*d from ?_)
        repeat apply dvd_mul_of_dvd_left
        decide
      apply (Nat.dvd_add_right h₁).mp
      rw [← eq]
      repeat apply dvd_mul_of_dvd_left
      decide
    by_cases h12 : t = 12
    · refine ⟨{3,9},?_,?_⟩
      · have hdv : 9 ∣ 71608131*a*b*c*d := by
          repeat apply dvd_mul_of_dvd_left
          decide
        have q := Nat.le_mul_of_pos_right 71608131 pa.pos
        have r := Nat.le_mul_of_pos_right (71608131*a) pb.pos
        have s := Nat.le_mul_of_pos_right (71608131*a*b) pc.pos
        have u := Nat.le_mul_of_pos_right (71608131*a*b*c) pd.pos
        intro k hk
        rcases mem_insert.mp hk with rfl|hk
        · exact Nat.mem_properDivisors.mpr ⟨(by decide : 3 ∣ 9).trans hdv,by omega⟩
        · obtain rfl := mem_singleton.mp hk
          exact Nat.mem_properDivisors.mpr ⟨hdv,by omega⟩
      · simp [h12]
    have heq : t = 6 := by omega
    rw [heq] at eq
    exact (exception_test pa pb pc pd ha ab bc cd bound hb eq cert).elim
  obtain ⟨s,hs,hsum⟩ := cover
  have hd := sum_sdiff hs (f := fun i => i)
  exact hw.2 ⟨pos,(71608131*a*b*c*d).properDivisors \ s,sdiff_subset,by omega⟩


private lemma combine {k z : ℕ} (left : first k z = true) (right : first k (z+2^k) = true) :
    first (k+1) z = true := by
  rw [first,left,right]; rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked69 : first 0 67 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked70 : first 0 68 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked71 : first 1 69 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked73 : first 1 71 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked75 : first 0 73 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked76 : first 0 74 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked77 : first 0 75 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked78 : first 0 76 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked79 : first 1 77 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked81 : first 0 79 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked82 : first 0 80 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked83 : first 1 81 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked85 : first 2 83 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked89 : first 1 87 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked91 : first 1 89 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked93 : first 3 91 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked101 : first 3 99 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked109 : first 3 107 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked117 : first 4 115 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked133 : first 6 131 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked197 : first 7 195 = true := by decide +kernel

private lemma all_rows : first 8 67 = true :=
  (combine (combine (combine (combine (combine (combine (combine (combine checked69 checked70) checked71)
    (combine checked73
    (combine checked75 checked76)))
    (combine (combine (combine checked77 checked78) checked79)
    (combine (combine checked81 checked82) checked83)))
    (combine (combine checked85
    (combine checked89 checked91)) checked93))
    (combine (combine checked101 checked109) checked117)) checked133) checked197)

end Tail23

open Tail23 in
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H3_R1.H4 := by
  intro xs ys h _
  obtain ⟨hxs,hys,hlen⟩ := h
  obtain ⟨⟨a,i⟩,⟨b,j⟩,⟨c,k⟩,⟨d,l⟩,rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.foldr,and_true] at hys
  obtain ⟨ha,_,pa,_,hi,hb,_,pb,_,hj,hc,_,pc,_,hk,hd,_,pd,_,hl⟩ := hys
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨w,ew⟩,_,⟨_,rfl,_,hw⟩,⟨⟨x,ex⟩,_,⟨_,rfl,_,hx⟩,
    ⟨⟨y,ey⟩,_,⟨_,rfl,_,hy⟩,⟨⟨z,ez⟩,_,⟨_,rfl,_,hz⟩,
    ⟨⟨v,ev⟩,_,⟨_,rfl,hv,_⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 4 = ew := hw trivial
  obtain rfl : 1 = ex := hx trivial
  obtain rfl : 2 = ey := hy trivial
  obtain rfl : 1 = ez := hz trivial
  change 1 ≤ ev at hv
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,pow_one,← mul_assoc]
  intro bound hw primitive
  have div {w : ℕ} (h : w ≤ ev) :
      3^4*7*17^2*19*23^w*a*b*c*d ∣ 3^4*7*17^2*19*23^ev*a^i*b^j*c^k*d^l := by
    have one {p e : ℕ} (h : 0 < e) : p ∣ p^e := by
      simpa using Nat.pow_dvd_pow p (show 1 ≤ e from h)
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul (dvd_refl _) (Nat.pow_dvd_pow 23 h)) (one hi)) (one hj)) (one hk)) (one hl)
  have pos : 0 < 3^4*7*17^2*19*23^ev*a^i*b^j*c^k*d^l :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos
      (by decide) _)) (pow_pos pa.pos _)) (pow_pos pb.pos _)) (pow_pos pc.pos _)) (pow_pos pd.pos _)
  have ab : a < b := by omega
  have bc : b < c := by omega
  have cd : c < d := by omega
  have bl := lower pa pb ha ab bc (d := d) (div hv) pos primitive
  obtain rfl | h := hv.eq_or_lt
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := exponents (c := c) (d := d) ha bl bc cd hi hj hk hl bound
    simp only [pow_one] at bound hw
    exact impossible pa pb pc pd ha ab bc cd bound hw bl all_rows
  · exact excess_power pa pb pc ha ab bc cd rfl (div h) pos bound primitive
