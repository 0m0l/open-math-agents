import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @para1lel
/- For B=3²·5²·11²·67, sorted proper divisors give [23,1820634] in the subset sums.
Each of four fresh primes stretches this interval. The only positive even gaps below
it are 2 and 22. Modulo 3, both would force every new prime to be 1 modulo 6, which
excludes 22. For 2, the last two primes give a factorization with an explicit,
small range for the first three primes. -/
namespace FourPrimeTail
open Finset ArithmeticFunction

private def Covers (n u : ℕ) : Prop :=
  ∀ t, 23 ≤ t → t ≤ u → ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = t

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

private def initial : List ℕ := [1,3,5,9,11,15,25,33]

private def Window (b u : ℕ) : Prop := ∀ t, 23 ≤ t → t ≤ u →
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ 1824075 ∧ i ≤ b) ∧ ∑ i ∈ s, i = t

set_option maxHeartbeats 2000000 in
private lemma start : Window 33 79 := by
  have cert : ∀ t : Fin 80, 23 ≤ t.val → reachable initial t.val = true := by decide +kernel
  have sound : ∀ i ∈ initial, i ∣ 1824075 ∧ i ≤ 33 := by decide
  intro t ht hu
  obtain ⟨s,hs,he⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,by omega⟩ ht)
  exact ⟨s,fun i hi => sound i (hs i hi),he⟩

/-- The next weight must make the original and translated intervals touch or overlap. -/
private def certificate : List ℕ → ℕ → ℕ → Bool
  | [], b, u => decide (b < 1824075 ∧ 1820634 ≤ u)
  | d :: ds, b, u => decide (b < d ∧ d ∣ 1824075 ∧ d + 22 ≤ u) && certificate ds d (u+d)

private lemma extend {ds : List ℕ} {b u : ℕ} (w : Window b u)
    (h : certificate ds b u = true) : Covers 1824075 1820634 := by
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

private lemma regular : Covers 1824075 1820634 := by
  exact extend (ds := [45,55,67,75,99,121,165,201,225,275,335,363,495,603,605,737,825,
    1005,1089,1675,1815,2211,2475,3015,3025,3685,5025,5445,6633,8107,9075,11055,15075,
    18425,24321,27225,33165,40535,55275,72963,121605,165825,202675,364815,608025])
    start (by decide +kernel)

private lemma small {t n : ℕ} (hn : 1824075 ∣ n) (hn' : 1824075 ≤ n)
    (ht : 4 ≤ t) (he : 2 ∣ t) (hu : t < 22) :
    ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = t := by
  have cert : ∀ t : Fin 22, 4 ≤ t.val → 2 ∣ t.val → reachable initial t.val = true := by decide
  have sound : ∀ i ∈ initial, i ∣ 1824075 ∧ i ≤ 33 := by decide
  obtain ⟨s,hs,hsum⟩ := reachable_sound (ds := initial) (by decide) (cert ⟨t,hu⟩ ht he)
  refine ⟨s,?_,hsum⟩
  intro i hi
  obtain ⟨hd,hl⟩ := sound i (hs i hi)
  exact Nat.mem_properDivisors.mpr ⟨hd.trans hn,by omega⟩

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
    (wide : 23*p + 23 ≤ u) : Covers (n*p) (u*(p+1)) := by
  have step : ∀ k : ℕ, 23 ≤ k → k ≤ u → Covers (n*p) (u+k*p) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro h23 t lo hi
      by_cases ht : t ≤ u
      · simpa using attach (b := 0) hp fresh (h t lo ht) ⟨∅,by simp,by simp⟩
      · have ht' := attach hp fresh (h (t-23*p) (by omega) (by omega)) (h 23 le_rfl h23)
        rwa [Nat.sub_add_cancel (by omega : 23*p ≤ t)] at ht'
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

set_option maxRecDepth 8192 in
private lemma base_sum : sigma 1 1824075 = 3644732 := by
  rw [show 1824075 = 3^2*5^2*11^2*67 by decide,
    append_prime (p := 67) (by decide),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2*5^2) (11^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (5^2)),
    sigma_one_apply_prime_pow Nat.prime_three,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 11)] <;> decide

private lemma fresh {p : ℕ} (hp : p.Prime) (h : 2019 ≤ p) : ¬ p ∣ 1824075 := by
  change ¬ p ∣ 9*25*121*67
  simp only [hp.dvd_mul]
  intro he
  rcases he with ((a|a)|a)|a <;> exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) a

/- Only primes below 11700 are needed for the first three positions.
The equality below certifies the explicit sorted list by filtering the residue class. -/
private def allowed (a : ℕ) : Bool :=
  Nat.gcd a (Nat.factorial 109) == 1 && Nat.gcd (a+1) 55 == 1

private def candidates : List ℕ :=
  [2053,2083,2113,2131,2137,2143,2161,2203,2251,2281,2293,2311,2341,
    2347,2371,2377,2383,2437,2467,2473,2503,2521,2557,2593,2647,2671,
    2677,2707,2713,2731,2767,2791,2797,2803,2833,2851,2857,2887,2917,
    2953,2971,3001,3037,3061,3067,3121,3163,3181,3187,3217,3253,3271,
    3301,3307,3313,3331,3361,3373,3391,3433,3457,3463,3511,3517,3547,
    3571,3583,3613,3631,3637,3643,3691,3697,3727,3733,3793,3823,3847,
    3853,3877,3907,3931,3943,3967,4021,4027,4051,4057,4093,4111,4153,
    4177,4231,4243,4261,4273,4297,4327,4357,4363,4423,4441,4447,4483,
    4507,4513,4561,4567,4591,4603,4621,4651,4657,4723,4783,4801,4813,
    4831,4903,4933,4951,4957,4987,5011,5023,5077,5101,5107,5113,5167,
    5197,5227,5233,5281,5347,5407,5413,5431,5437,5443,5503,5527,5557,
    5563,5581,5623,5641,5647,5683,5701,5737,5743,5791,5821,5827,5857,
    5881,5923,5953,6007,6037,6043,6067,6073,6091,6121,6133,6151,6163,
    6211,6217,6271,6277,6301,6337,6343,6361,6367,6373,6397,6421,6427,
    6451,6481,6547,6553,6571,6607,6637,6661,6673,6691,6703,6733,6763,
    6781,6793,6823,6871,6883,6961,6967,6991,6997,7027,7057,7177,7207,
    7213,7243,7297,7321,7333,7351,7393,7411,7417,7477,7507,7537,7561,
    7573,7591,7603,7621,7681,7687,7717,7723,7741,7753,7867,7873,7927,
    7933,7951,7993,8011,8017,8053,8101,8167,8191,8221,8233,8263,8287,
    8311,8317,8353,8377,8431,8443,8461,8467,8521,8527,8563,8581,8641,
    8647,8677,8707,8713,8731,8737,8761,8803,8863,8893,8923,8941,8971,
    9001,9007,9013,9043,9067,9091,9103,9127,9133,9157,9181,9187,9241,
    9277,9337,9343,9391,9397,9403,9421,9433,9463,9511,9601,9631,9643,
    9661,9697,9721,9733,9781,9787,9817,9871,9883,9901,9907,9931,9967,
    9973,10093,10111,10177,10243,10267,10303,10321,10333,10357,10453,10477,10501,
    10513,10531,10567,10597,10627,10651,10657,10663,10687,10711,10723,10753,10771,
    10831,10837,10861,10891,10903,10957,10987,10993,11047,11071,11083,11113,11161,
    11173,11251,11257,11287,11311,11317,11353,11383,11437,11443,11467,11491,11497,
    11503,11551,11587,11617,11677]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma candidates_eq :
    candidates = (List.range' 2023 1613 6).filter allowed := by decide +kernel

/- The two smaller primes a,b determine T=σ(Bab), A=2Bab−T and C=T²+A(T−2).
The ordered pair c<d makes Ac<2T and (Ac−T)(Ad−T)=C. -/
private def testThird (A T C : ℕ) : List ℕ → Bool
  | [] => true
  | c::cs => decide (2*T ≤ A*c) || (C % (A*c-T) != 0 && testThird A T C cs)

private def testSecond (a : ℕ) : List ℕ → Bool
  | [] => true
  | b::bs =>
    let T := 3644732*(a+1)*(b+1)
    let A := 3648150*a*b-T
    decide (10^21 ≤ 1824075*a*b^3) ||
      ((decide (b ≤ a) || testThird A T (T*T+A*(T-2)) bs) && testSecond a bs)

private def first : ℕ → ℕ → Bool
  | 0,z => !allowed (6*z+1) || testSecond (6*z+1) candidates
  | k+1,z => first k z && first k (z+2^k)

private lemma sorted : candidates.Pairwise (· < ·) := by
  rw [candidates_eq]
  exact List.Pairwise.filter _ (List.pairwise_lt_range' 6)

private lemma candidate {a : ℕ} (ha : 2019 ≤ a) (hu : a < 11700)
    (res : a = 6*(a/6)+1) (ok : allowed a = true) : a ∈ candidates := by
  rw [candidates_eq,List.mem_filter,List.mem_range']
  exact ⟨⟨a/6-337,by omega,by omega⟩,ok⟩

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
    (bound : 1824075*a*b^3 < 10^21) (tdef : T = 3644732*(a+1)*(b+1))
    (adef : A = 3648150*a*b-T) (hi : A*c < 2*T) : ¬ (A*c-T) ∣ T*T+A*(T-2) := by
  induction bs with
  | nil => simp at mb
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp sorted
    have le : x ≤ b := by
      rcases List.mem_cons.mp mb with rfl | h
      · omega
      · exact (hx b h).le
    have hy := Nat.mul_le_mul_left (1824075*a) (Nat.pow_le_pow_left le 3)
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
private lemma exception_test {a b c d t : ℕ}
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 2019 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (bound : 1824075*a*b*c*d < 10^21) (ht : t = 2 ∨ t = 22)
    (eq : 3644732*(a+1)*(b+1)*(c+1)*(d+1) = 2*(1824075*a*b*c*d)+t)
    (cert : first 9 337 = true) : False := by
  let M := 3644732*(a+1)*(b+1)*(c+1)*(d+1)
  have mt : 3 ∣ 2*(1824075*a*b*c*d) := by
    apply dvd_mul_of_dvd_right
    repeat apply dvd_mul_of_dvd_left
    decide
  have mod3 {p : ℕ} (pp : p.Prime) (ph : 2019 ≤ p) (div : p+1 ∣ M) :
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
  have val : t = 2 := by
    have aux {x y p : ℕ} (h : x % 3 = y % 3) (res : p = 6*(p/6)+1) :
        x*(p+1) % 3 = y*2 % 3 := by
      rw [Nat.mul_mod x,Nat.mul_mod y,h,show (p+1)%3 = 2%3 by omega]
    have h := aux (aux (aux (aux (show 3644732 % 3 = 2 % 3 by decide) ra) rb) rc) rd
    rw [eq] at h
    omega
  subst t
  have good {p : ℕ} (pp : p.Prime) (ph : 2019 ≤ p) (div : p+1 ∣ M) : allowed p = true := by
    have hp : Nat.gcd p (Nat.factorial 109) = 1 :=
      pp.coprime_iff_not_dvd.mpr (by rw [pp.dvd_factorial]; omega)
    have hd := Nat.gcd_dvd_right (p+1) 55
    have h₁ := (Nat.gcd_dvd_left (p+1) 55).trans div
    have h₂ : 55 ∣ 2*(1824075*a*b*c*d) := by
      apply dvd_mul_of_dvd_right
      repeat apply dvd_mul_of_dvd_left
      decide
    unfold M at h₁
    rw [eq,Nat.dvd_add_right (hd.trans h₂)] at h₁
    have h₃ : Nat.gcd (p+1) 55 ∣ 1 := Nat.dvd_gcd hd h₁
    simp [allowed,hp,Nat.eq_one_of_dvd_one h₃]
  have ah : a < 5000 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 1824075 low) (low.trans ab.le)) (by omega : 5000 ≤ c))
      (by omega : 5000 ≤ d)) bound
    norm_num at h
  have ch : c < 11700 := by
    by_contra! low
    have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 1824075 ha) (ha.trans ab.le)) low) (low.trans cd.le)) bound
    norm_num at h
  have bh : 1824075*a*b^3 < 10^21 := by
    rw [pow_succ,pow_two,← mul_assoc,← mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ bc.le) (bc.trans cd).le) bound
  have ga := good pa ha ha'
  have mb := candidate (by omega : 2019 ≤ b) (by omega) rb (good pb (by omega) hb')
  have mc := candidate (by omega : 2019 ≤ c) ch rc (good pc (by omega) hc')
  have ok := first_sound (w := a/6) cert (by omega) (by norm_num; omega) (by rwa [← ra])
  rw [← ra] at ok
  let T := 3644732*(a+1)*(b+1)
  let A := 3648150*a*b-T
  have hT : 2 < T := by
    unfold T
    nlinarith only [Nat.zero_le a,Nat.zero_le b,Nat.zero_le (a*b)]
  have hA : A+T = 3648150*a*b := by
    apply Nat.sub_add_cancel
    change T*(c+1)*(d+1) = _ at eq
    by_contra! big
    nlinarith only [eq,hT,Nat.mul_le_mul_right d (Nat.mul_le_mul_right c big.le),
      Nat.zero_le (T*c),Nat.zero_le (T*d)]
  have exc : A*c*d + 2 = T*(c+d+1) := by
    change T*(c+1)*(d+1) = _ at eq
    nlinarith only [eq,congrArg (fun x => x*c*d) hA]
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

private lemma exponents {a b c d i j k l : ℕ} (ha : 2019 ≤ a) (ab : a < b)
    (bc : b < c) (cd : c < d) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (bound : 1824075*a^i*b^j*c^k*d^l < 10^21) : i = 1 ∧ j = 1 ∧ k = 1 ∧ l = 1 := by
  have hb := ha.trans ab.le
  have hc := hb.trans bc.le
  have hd := hc.trans cd.le
  have h := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul_left 1824075 (Nat.pow_le_pow_left ha i)) (Nat.pow_le_pow_left hb j))
    (Nat.pow_le_pow_left hc k)) (Nat.pow_le_pow_left hd l)) bound
  rw [mul_assoc 1824075,mul_assoc 1824075,mul_assoc 1824075,← pow_add,← pow_add,← pow_add] at h
  have upper : i+j+k+l < 5 := by
    by_contra! h₀
    have h' := lt_of_le_of_lt (Nat.mul_le_mul_left 1824075
      (Nat.pow_le_pow_right (by decide : 0 < 2019) h₀)) h
    norm_num at h'
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private lemma impossible {a b c d : ℕ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime)
    (ha : 2019 ≤ a) (ab : a < b) (bc : b < c) (cd : c < d)
    (bound : 1824075*a*b*c*d < 10^21) (hw : Nat.Weird (1824075*a*b*c*d))
    (cert : first 9 337 = true) : False := by
  have fa := fresh pa ha
  have fb : ¬ b ∣ 1824075*a := by
    rw [pb.dvd_mul]
    exact not_or_intro (fresh pb (by omega)) (Nat.not_dvd_of_pos_of_lt pa.pos ab)
  have fc : ¬ c ∣ 1824075*a*b := by
    rw [pc.dvd_mul,pc.dvd_mul]
    exact not_or_intro (not_or_intro (fresh pc (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (ab.trans bc))) (Nat.not_dvd_of_pos_of_lt pb.pos bc)
  have fd : ¬ d ∣ 1824075*a*b*c := by
    rw [pd.dvd_mul,pd.dvd_mul,pd.dvd_mul]
    exact not_or_intro (not_or_intro (not_or_intro (fresh pd (by omega))
      (Nat.not_dvd_of_pos_of_lt pa.pos (by omega))) (Nat.not_dvd_of_pos_of_lt pb.pos (by omega)))
      (Nat.not_dvd_of_pos_of_lt pc.pos cd)
  have dh : d ≤ 70000 := by
    have h := lt_of_le_of_lt (Nat.mul_le_mul_right d (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 1824075 ha) (ha.trans ab.le)) (ha.trans (ab.trans bc).le))) bound
    omega
  have va := lift regular pa.pos fa (by omega)
  have vb := lift va pb.pos fb (by omega)
  have xa := Nat.le_mul_of_pos_right 1820634 (by omega : 0 < a+1)
  have xb := Nat.le_mul_of_pos_right (1820634*(a+1)) (by omega : 0 < b+1)
  have xc := Nat.le_mul_of_pos_right (1820634*(a+1)*(b+1)) (by omega : 0 < c+1)
  have vc := lift vb pc.pos fc (by omega)
  have vd := lift vc pd.pos fd (by omega)
  have total : (∑ i ∈ (1824075*a*b*c*d).properDivisors, i) + 1824075*a*b*c*d =
      3644732*(a+1)*(b+1)*(c+1)*(d+1) := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, ← sigma_one_apply,
      append_prime pd fd,append_prime pc fc,append_prime pb fb,append_prime pa fa,base_sum]
  have h := hw.1
  unfold Nat.Abundant at h
  obtain ⟨t,he⟩ := Nat.exists_eq_add_of_le h.le
  have eq : 3644732*(a+1)*(b+1)*(c+1)*(d+1) = 2*(1824075*a*b*c*d)+t := by omega
  have pos : 0 < 1824075*a*b*c*d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) pa.pos) pb.pos) pc.pos) pd.pos
  have cover : ∃ s ⊆ (1824075*a*b*c*d).properDivisors, ∑ i ∈ s, i = t := by
    by_cases big : 23 ≤ t
    · apply vd t big
      have aux (x : ℕ) (hx : 2019 ≤ x) : 6*(x+1) ≤ 7*x := by omega
      have est := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (aux a ha)
        (aux b (ha.trans ab.le))) (aux c (ha.trans (ab.trans bc).le)))
        (aux d (ha.trans (ab.trans (bc.trans cd)).le))
      nlinarith only [est,eq,Nat.zero_le (a*b*c*d)]
    have even : 2 ∣ t := by
      apply (Nat.dvd_add_right (Nat.dvd_mul_right 2 (1824075*a*b*c*d))).mp
      rw [← eq]
      repeat apply dvd_mul_of_dvd_left
      decide
    have gap : ¬ (t = 2 ∨ t = 22) := fun hgap =>
      exception_test pa pb pc pd ha ab bc cd bound hgap eq cert
    have dvd : 1824075 ∣ 1824075*a*b*c*d := by
      repeat apply dvd_mul_of_dvd_left
      exact dvd_refl _
    exact small dvd (Nat.le_of_dvd pos dvd) (by omega) even (by omega)
  obtain ⟨s,hs,hsum⟩ := cover
  have hd := sum_sdiff hs (f := fun i => i)
  exact hw.2 ⟨pos,(1824075*a*b*c*d).properDivisors \ s,sdiff_subset,by omega⟩

private lemma combine {k z : ℕ} (left : first k z = true) (right : first k (z+2^k) = true) :
    first (k+1) z = true := by
  rw [first,left,right]; rfl

/- Split at powers of two so the shorter lower-prime searches can be grouped while
keeping each individual kernel computation small. The index z denotes a=6z+1. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked337 : first 2 337 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked341 : first 0 341 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked342 : first 0 342 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked343 : first 1 343 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked345 : first 1 345 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked347 : first 0 347 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked348 : first 0 348 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked349 : first 1 349 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked351 : first 0 351 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked352 : first 0 352 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked353 : first 1 353 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked355 : first 0 355 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked356 : first 0 356 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked357 : first 0 357 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked358 : first 0 358 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked359 : first 0 359 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked360 : first 0 360 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked361 : first 2 361 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked365 : first 1 365 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked367 : first 0 367 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked368 : first 0 368 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked369 : first 3 369 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked377 : first 2 377 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked381 : first 2 381 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked385 : first 2 385 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked389 : first 1 389 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked391 : first 1 391 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked393 : first 1 393 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked395 : first 0 395 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked396 : first 0 396 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked397 : first 2 397 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked401 : first 3 401 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked409 : first 1 409 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked411 : first 0 411 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked412 : first 0 412 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked413 : first 2 413 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked417 : first 1 417 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked419 : first 1 419 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked421 : first 2 421 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked425 : first 2 425 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked429 : first 2 429 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked433 : first 3 433 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked441 : first 2 441 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked445 : first 2 445 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked449 : first 2 449 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked453 : first 2 453 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked457 : first 3 457 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked465 : first 1 465 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked467 : first 1 467 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked469 : first 2 469 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked473 : first 3 473 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked481 : first 4 481 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked497 : first 4 497 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked513 : first 4 513 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked529 : first 4 529 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked545 : first 4 545 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked561 : first 5 561 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 12000000 in
private lemma checked593 : first 8 593 = true := by decide +kernel

private lemma all_rows : first 9 337 = true := by
  exact (combine (combine (combine (combine (combine (combine
    (combine checked337 (combine (combine checked341 checked342)
    checked343)) (combine (combine checked345 (combine checked347
    checked348)) (combine checked349 (combine checked351 checked352))))
    (combine (combine (combine checked353 (combine checked355
    checked356)) (combine (combine checked357 checked358) (combine
    checked359 checked360))) (combine checked361 (combine checked365
    (combine checked367 checked368))))) (combine (combine checked369
    (combine checked377 checked381)) (combine (combine checked385
    (combine checked389 checked391)) (combine (combine checked393
    (combine checked395 checked396)) checked397)))) (combine (combine
    (combine checked401 (combine (combine checked409 (combine
    checked411 checked412)) checked413)) (combine (combine (combine
    checked417 checked419) checked421) (combine checked425 checked429)))
    (combine (combine checked433 (combine checked441 checked445))
    (combine (combine checked449 checked453) checked457)))) (combine
    (combine (combine (combine (combine (combine checked465
    checked467) checked469) checked473) checked481) (combine checked497
    checked513)) (combine (combine checked529 checked545) checked561)))
    checked593)

end FourPrimeTail

open FourPrimeTail in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro xs ys h _
  obtain ⟨hxs,hys,hlen⟩ := h
  obtain ⟨⟨a,i⟩,⟨b,j⟩,⟨c,k⟩,⟨d,l⟩,rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.foldr,and_true] at hys
  obtain ⟨ha,_,pa,_,hi,hb,_,pb,_,hj,hc,_,pc,_,hk,hd,_,pd,_,hl⟩ := hys
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hxs
  obtain ⟨⟨w,ew⟩,_,⟨_,rfl,_,hw⟩,⟨⟨x,ex⟩,_,⟨_,rfl,_,hx⟩,
    ⟨⟨y,ey⟩,_,⟨_,rfl,_,hy⟩,⟨⟨z,ez⟩,_,⟨_,rfl,_,hz⟩,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := hxs
  obtain rfl : 2 = ew := hw trivial
  obtain rfl : 2 = ex := hx trivial
  obtain rfl : 2 = ey := hy trivial
  obtain rfl : 1 = ez := hz trivial
  simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,pow_one,← mul_assoc]
  intro bound hw _
  obtain ⟨rfl,rfl,rfl,rfl⟩ := exponents (b := b) (c := c) (d := d)
    ha (by omega) (by omega) (by omega) hi hj hk hl bound
  simp only [pow_one] at bound hw
  exact impossible pa pb pc pd ha (by omega) (by omega) (by omega) bound hw all_rows

