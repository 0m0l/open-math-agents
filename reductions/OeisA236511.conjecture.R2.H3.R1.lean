import OMAReductions.R_OeisA236511_conjecture_R2
import Mathlib.Tactic

-- Credit: @Pampasgras
-- The k = 3q starting point is from @MacChan1203, board note 1345035.
/-! Scale an interval cover by 81. Multiplication by 81 scales the totient
of a multiple of 3 by exactly 81, preserving 12 modulo 30. The class of
k modulo r can be adjusted before scaling. Hence the prime search for each
modulus only needs a bounded interval. The first modulus 31 is covered here. -/

namespace OMA.R_OeisA236511_conjecture_R2_H3_R1

private theorem trial {q D : ℕ} (h : 3 < q) (b : q < (D+2)^2)
    (t : ∀ i : Fin D, q % (i.val+2) ≠ 0) : q.Prime := by
  have hs : q.sqrt < D+2 := Nat.sqrt_lt.mpr (by rwa [← sq])
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro d hd le dv
  have := t ⟨d-2, by omega⟩
  dsimp at this
  rw [Nat.sub_add_cancel hd] at this
  exact this (Nat.mod_eq_zero_of_dvd dv)

private theorem row {n : ℕ} (L U D : ℕ) (qs : List ℕ)
    (ok : ∀ i : Fin 31, i.val ≠ 0 → let q := qs[i.val]?.getD 0
      3 < q ∧ q < (D+2)^2 ∧ (∀ j : Fin D, q % (j.val+2) ≠ 0) ∧
      q % 5 = 3 ∧ 3*q % 31 = i.val ∧ 3*q ≤ L ∧ U+1 < 6*(q-1))
    (hl : L < n) (hu : n ≤ U) (a : ℕ) (ha : 0 < a) (hb : a < 31) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q % 5 = 3 ∧ 3*q % 31 = a ∧
      3*q < n ∧ n+1 < 6*(q-1) := by
  obtain ⟨h,b,t,c,e,l,u⟩ := ok ⟨a,hb⟩ ha.ne'
  exact ⟨_,trial h b t,h,c,e,l.trans_lt hl,(Nat.add_le_add_right hu 1).trans_lt u⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem base31 (n : ℕ) (hn : 50001 ≤ n) (ht : n < 81*50001)
    (a : ℕ) (ha : 0 < a) (hb : a < 31) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q % 5 = 3 ∧ 3*q % 31 = a ∧
      3*q < n ∧ n+1 < 6*(q-1) := by
  by_cases b0 : n ≤ 82150
  · exact row 50000 82150 124
      [0,13723,15263,14323,13693,14303,14293,14593,13963,15193,14563,13933,
       14543,13913,13903,15443,13883,13873,14173,14783,14153,14143,14753,15053,
       14423,14723,14713,14083,13763,14683,14983]
      (by decide +kernel) (by omega) (by omega) a ha hb
  by_cases b1 : n ≤ 139990
  · exact row 82150 139990 161
      [0,23333,23633,23623,25163,23603,23593,23893,26053,23563,24793,24473,
       25703,23833,24133,23813,24113,24103,23473,23773,25933,23753,23743,24043,
       25583,24023,24943,24623,23993,26153,23663]
      (by decide +kernel) (by omega) (by omega) a ha hb
  by_cases b2 : n ≤ 265210
  · exact row 139990 265210 216
      [0,45343,45953,45013,44383,44683,44983,46523,44963,44953,44633,44623,
       45233,44293,45523,44273,44263,44563,46103,44543,44533,45763,44203,45433,
       46663,44483,45403,44773,44453,44753,45053]
      (by decide +kernel) (by omega) (by omega) a ha hb
  by_cases b3 : n ≤ 510550
  · exact row 265210 510550 296
      [0,85333,87803,85313,85303,86533,85903,87133,86813,86183,85243,85853,
       85223,85213,85513,85193,86113,85793,87643,86083,85453,85133,87293,85733,
       85103,85093,85703,87553,86923,85363,87523]
      (by decide +kernel) (by omega) (by omega) a ha hb
  by_cases b4 : n ≤ 1004650
  · exact row 510550 1004650 412
      [0,167483,168713,168083,169003,167443,168673,168043,169583,168023,168013,169243,
       167683,168293,167663,168893,167953,167633,167623,169783,168533,167593,169753,168193,
       167873,167863,167543,168463,168143,169063,168433]
      (by decide +kernel) (by omega) (by omega) a ha hb
  by_cases b5 : n ≤ 1968610
  · exact row 1004650 1968610 577
      [0,328373,329293,333623,328343,328333,328633,329243,328303,329533,328283,330133,
       328883,329803,328243,328543,329773,328213,328513,328813,331283,329723,330643,329083,
       330313,328753,329053,329663,328103,329333,330563]
      (by decide +kernel) (by omega) (by omega) a ha hb
  by_cases b6 : n ≤ 3889030
  · exact row 1968610 3889030 810
      [0,648293,648283,651683,649813,648563,648863,649783,651323,652243,652543,649123,
       648803,648173,649093,652493,648763,649063,648433,652453,652753,649643,649633,648383,
       649613,656113,649283,648343,648953,650183,650483]
      (by decide +kernel) (by omega) (by omega) a ha hb
  exact row 3889030 4050081 827
      [0,675263,675253,675553,678023,676463,676763,675823,677983,676733,675173,675163,
       675463,678553,675133,675743,675113,675413,675713,675083,684373,677233,677533,675973,
       678133,675643,676253,675313,675923,679633,675593]
      (by decide +kernel) (by omega) (by omega) a ha hb

private theorem direct {j : ℕ} (m L N D : ℕ) (xs : List (ℕ × ℕ))
    (ok : ∀ i : Fin N, let z := xs[i.val]?.getD (0,0)
      let n := m*(i.val+L)
      3 < z.1 ∧ z.1 < 23^2 ∧ (∀ a : Fin 21, z.1 % (a.val+2) ≠ 0) ∧
      z.1 % 30 = 1 ∧ 3 < z.2 ∧ z.2 < (D+2)^2 ∧ (∀ a : Fin D, z.2 % (a.val+2) ≠ 0) ∧
      z.2 % 5 = 3 ∧ 3*z.2 < n ∧ n+1 < 6*(z.2-1) ∧ z.1 ∣ n - 3*z.2)
    (lo : L ≤ j) (hi : j < L+N) :
    ∃ r q : ℕ, r.Prime ∧ r % 30 = 1 ∧ q.Prime ∧ 3 < q ∧ q % 5 = 3 ∧
      3*q < m*j ∧ m*j+1 < 6*(q-1) ∧ r ∣ m*j - 3*q := by
  obtain ⟨a,b,c,d,e,f,g,h,u,v,w⟩ := ok ⟨j-L, by omega⟩
  have eq : (⟨j-L, by omega⟩ : Fin N).val + L = j := Nat.sub_add_cancel lo
  rw [eq] at u v w
  exact ⟨_,_,trial (D:=21) a b c,d,trial e f g,e,h,u,v,w⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem small {n : ℕ}
    (h : (50000 < n ∧ n ≤ 60000 ∧ 31 ∣ n) ∨ (60000 < n ∧ n ≤ 160000 ∧ 1891 ∣ n)) :
    ∃ r q : ℕ, r.Prime ∧ r % 30 = 1 ∧ q.Prime ∧ 3 < q ∧ q % 5 = 3 ∧
      3*q < n ∧ n+1 < 6*(q-1) ∧ r ∣ n - 3*q := by
  rcases h with ⟨l,u,j,rfl⟩ | ⟨l,u,j,rfl⟩
  · exact direct 31 1613 323 120
      [(151, 9923),(61, 8443),(61, 9043),(61, 8423),(421, 9973),(61, 9013),(61, 9613),
       (211, 8933),(271, 9343),(421, 9323),(211, 8753),(211, 8693),(421, 8933),(211, 8573),
       (211, 8513),(421, 8543),(151, 9283),(271, 8623),(271, 8543),(61, 10093),(61, 8863),
       (181, 9343),(151, 9043),(151, 10513),(151, 8963),(151, 8923),(61, 8803),(181, 9043),
       (61, 8783),(241, 8693),(241, 8623),(331, 8713),(271, 10133),(331, 8513),(151, 8563),
       (61, 8713),(61, 9923),(181, 8543),(61, 9293),(61, 9283),(61, 8663),(271, 9413),
       (181, 10103),(61, 10463),(61, 8623),(61, 9833),(271, 9013),(271, 8933),(61, 9803),
       (151, 9473),(271, 8693),(211, 10513),(331, 9923),(61, 10973),(61, 9133),(241, 9283),
       (181, 9403),(61, 9103),(331, 9323),(61, 10303),(241, 8933),(241, 8863),(331, 8923),
       (61, 9043),(61, 9643),(61, 10243),(61, 9013),(151, 8753),(151, 8713),(181, 8753),
       (271, 9803),(61, 8963),(271, 9643),(61, 10163),(61, 8933),(61, 8923),(211, 9013),
       (181, 10163),(61, 8893),(61, 10103),(151, 9743),(61, 8863),(61, 9463),(151, 9623),
       (61, 10663),(61, 9433),(331, 9833),(61, 8803),(61, 9403),(331, 9533),(151, 9343),
       (241, 9173),(241, 9103),(331, 9133),(241, 8963),(241, 8893),(151, 9103),(61, 9923),
       (211, 9803),(61, 9293),(181, 9013),(181, 8963),(151, 8863),(421, 9733),(61, 10463),
       (421, 9473),(211, 9323),(61, 10433),(61, 9203),(61, 9803),(241, 10253),(61, 9173),
       (211, 8963),(151, 11443),(241, 9973),(61, 9133),(61, 9733),(181, 9973),(61, 9103),
       (241, 9623),(331, 9743),(151, 9613),(241, 9413),(241, 9343),(61, 9043),(241, 9203),
       (241, 9133),(61, 9013),(61, 9613),(151, 9293),(181, 9323),(61, 10193),(151, 9173),
       (151, 9133),(271, 10103),(181, 10883),(61, 9533),(61, 10133),(61, 10733),(61, 10723),
       (421, 9133),(61, 10093),(271, 9463),(61, 9463),(181, 10433),(151, 10163),(61, 9433),
       (211, 11083),(61, 9413),(61, 9403),(181, 10133),(151, 9923),(151, 9883),(61, 9973),
       (151, 9803),(61, 9343),(181, 9833),(61, 9323),(151, 9643),(151, 11113),(61, 9293),
       (61, 9283),(181, 9533),(61, 11093),(151, 9403),(421, 10093),(151, 9323),(151, 9283),
       (271, 10093),(181, 10993),(61, 9803),(211, 9643),(241, 10733),(241, 10663),(211, 9463),
       (211, 9403),(211, 9343),(211, 9283),(271, 9293),(241, 10243),(151, 10273),(241, 10103),
       (331, 10163),(61, 11503),(181, 10243),(181, 10193),(61, 9643),(181, 10093),(241, 9613),
       (331, 9463),(241, 9473),(241, 9403),(61, 10193),(211, 10433),(181, 9743),(61, 10163),
       (181, 9643),(61, 9533),(61, 10133),(421, 9883),(151, 9473),(151, 9433),(61, 10093),
       (61, 9473),(61, 9463),(181, 11003),(61, 10663),(61, 9433),(211, 9533),(211, 9473),
       (181, 10753),(61, 10613),(241, 10343),(241, 10273),(61, 9973),(241, 10133),(151, 10343),
       (331, 9973),(241, 9923),(61, 9923),(181, 10253),(61, 10513),(241, 9643),(61, 9883),
       (61, 11093),(61, 11083),(61, 10463),(61, 10453),(61, 9833),(181, 9803),(61, 12253),
       (151, 9743),(421, 9803),(271, 10313),(151, 9623),(151, 11093),(61, 10973),(61, 9743),
       (61, 9733),(271, 9833),(211, 11833),(61, 10313),(61, 10303),(61, 10903),(241, 10513),
       (61, 10273),(61, 11483),(61, 9643),(61, 10243),(61, 9623),(241, 10093),(331, 9883),
       (181, 10463),(241, 9883),(151, 10333),(241, 9743),(61, 10163),(211, 12923),(181, 10163),
       (61, 10133),(151, 10093),(421, 10243),(61, 10103),(151, 9973),(151, 11443),(211, 10333),
       (211, 10273),(271, 10303),(271, 10223),(151, 9733),(61, 11243),(211, 9973),(61, 10613),
       (331, 10993),(181, 11173),(61, 9973),(211, 11783),(241, 10613),(151, 10883),(421, 12113),
       (61, 9923),(331, 10193),(331, 10093),(241, 10193),(61, 9883),(61, 11093),(61, 11083),
       (61, 10463),(61, 10453),(61, 9833),(61, 10433),(211, 10883),(181, 10273),(181, 10223),
       (421, 10163),(61, 10993),(151, 10163),(271, 10613),(181, 9973),(181, 9923),(61, 10333),
       (331, 11503),(151, 9923),(271, 10133),(211, 10103),(271, 9973),(61, 10273),(211, 9923),
       (61, 10253),(61, 10243),(151, 11113),(61, 10223),(181, 11083),(331, 10303),(61, 10193),
       (331, 10103),(181, 10883),(61, 10163),(61, 14423),(181, 10733),(61, 10133),(61, 10733),
       (61, 10723)]
      (by decide +kernel) (by omega) (by omega)
  · exact direct 1891 32 53 177
      [(241, 11093),(151, 12043),(151, 11113),(181, 11443),(331, 13093),(181, 12583),(211, 15583),
       (151, 12503),(181, 14293),(211, 13043),(151, 14243),(421, 13913),(211, 14723),(211, 17393),
       (271, 14813),(271, 20773),(181, 15233),(181, 15803),(211, 15973),(181, 16943),(211, 17093),
       (271, 18593),(211, 20323),(211, 18773),(211, 19333),(271, 18043),(271, 18583),(241, 18713),
       (211, 19463),(241, 19813),(331, 19993),(211, 21143),(151, 20963),(241, 22013),(331, 22073),
       (151, 21193),(151, 21773),(181, 21773),(181, 22343),(271, 25603),(151, 25603),(151, 26183),
       (151, 23743),(271, 27763),(211, 24203),(211, 24763),(181, 26903),(331, 25523),(181, 31663),
       (271, 25583),(421, 28813),(181, 27943),(211, 26573)]
      (by decide +kernel) (by omega) (by omega)

private theorem lift81 {k : ℕ} (d : 3 ∣ k) : (81*k).totient = 81*k.totient := by
  have p : Nat.Prime 3 := by decide
  have step (x : ℕ) : (3*(3*x)).totient = 3*(3*x).totient :=
    Nat.totient_mul_of_prime_of_dvd p (dvd_mul_right _ _)
  rw [show 81*k = 3*(3*(3*(3*k))) by ring, step, step, step,
    Nat.totient_mul_of_prime_of_dvd p d]
  ring

private theorem scale {r B : ℕ} (pr : r.Prime) (hr : 3 < r) (pos : 0 < B)
    (base : ∀ x : ℕ, B ≤ x → x < 81*B → ∀ a : ℕ, 0 < a → a < r →
      ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q % 5 = 3 ∧ 3*q % r = a ∧
        3*q < x ∧ x+1 < 6*(q-1))
    (n : ℕ) (hn : B ≤ n) (a : ℕ) (ha : ¬ r ∣ a) :
    ∃ k : ℕ, 3 ∣ k ∧ k ≡ a [MOD r] ∧ k < n ∧
      n+1 < 3*k.totient ∧ 3*k.totient % 30 = 12 := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases h : n < 81*B
    · have ne : a % r ≠ 0 := fun eq => ha (Nat.dvd_of_mod_eq_zero eq)
      obtain ⟨q,pq,l,c,e,u,v⟩ := base n hn h (a%r) (Nat.pos_of_ne_zero ne) (Nat.mod_lt _ pr.pos)
      have co : Nat.Coprime 3 q := (Nat.coprime_of_lt_prime (by decide) l pq).symm
      have eq : (3*q).totient = 2*(q-1) := by
        rw [Nat.totient_mul co, Nat.totient_prime pq, Nat.totient_prime (by decide : Nat.Prime 3)]
      exact ⟨3*q,dvd_mul_right _ _,e,u,by rw [eq]; omega,by rw [eq]; omega⟩
    · have cop : Nat.Coprime 81 r := by
        rw [show 81 = 3^4 by decide]
        exact (Nat.coprime_of_lt_prime (by decide) hr pr).symm.pow_left _
      obtain ⟨y,hy,ey⟩ := Nat.chineseRemainder cop 0 a
      obtain ⟨b,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hy
      have nb : ¬ r ∣ b := by
        intro db
        exact ha (Nat.modEq_zero_iff_dvd.mp
          (ey.symm.trans (dvd_mul_of_dvd_right db 81).modEq_zero_nat))
      obtain ⟨k,d,e,l,u,v⟩ := ih (n/81) (by omega) (by omega) b nb
      refine ⟨81*k,dvd_mul_of_dvd_right d _,(e.mul_left 81).trans ey,by omega,?_,?_⟩ <;>
        rw [lift81 d] <;> omega

private theorem finish {n r k : ℕ} (pr : r.Prime) (hr : r % 30 = 1)
    (d : r ∣ n-k) (lt : k < n) (l : n+1 < 3*k.totient) (h : 3*k.totient % 30 = 12) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ n < 3*k.totient+(n-k).totient-1 ∧
      3*k.totient+(n-k).totient-1 ≤ 3*n ∧ (3*k.totient+(n-k).totient-1) % 30 = 11 := by
  have a : 30 ∣ r.totient := by
    have := pr.two_le
    rw [Nat.totient_prime pr,Nat.dvd_iff_mod_eq_zero]
    omega
  obtain ⟨w,hw⟩ := a.trans (Nat.totient_dvd_of_dvd d)
  have := Nat.totient_le k
  have := Nat.totient_le (n-k)
  exact ⟨k,by omega,lt,by omega,by omega,by omega⟩

/-- A primorial bound restricted to primes in 1 modulo 30. -/
def H1 : Prop := ∀ t : ℕ, 17 ≤ t →
  2^(t+1) ≤ ∏ p ∈ (Finset.range (10*t+2)).filter (fun p => p.Prime ∧ p%30 = 1), p

/-- Only one finite band of scales for each modulus. -/
def H2 : Prop := ∀ r : ℕ, 61 ≤ r → r.Prime → r % 30 = 1 →
  let B := max (if r = 61 then 60000 else 160000) (2^((r+8)/10))
  ∀ x : ℕ, B ≤ x → x < 81*B → ∀ a : ℕ, 0 < a → a < r →
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q % 5 = 3 ∧ 3*q % r = a ∧
      3*q < x ∧ x+1 < 6*(q-1)

theorem missing (h : H1) {n : ℕ} (hn : 160000 < n) (d : 31 ∣ n) :
    ∃ r : ℕ, 61 ≤ r ∧ r.Prime ∧ r % 30 = 1 ∧ ¬ r ∣ n ∧ 2^((r+8)/10) ≤ n := by
  let t := Nat.log 2 n
  have h0 : n ≠ 0 := by omega
  have ht : 17 ≤ t := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^17 ≤ n by omega)
  let s := (Finset.range (10*t+2)).filter (fun p => p.Prime ∧ p%30 = 1)
  have notall : ¬ ∀ p ∈ s, p ∣ n := by
    intro all
    have hd := Finset.prod_primes_dvd n (s:=s)
      (fun p hp => Nat.prime_iff.mp (Finset.mem_filter.mp hp).2.1) all
    have lt : n < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide) n
    exact (lt.trans_le (h t ht)).not_ge (Nat.le_of_dvd (by omega) hd)
  push Not at notall
  obtain ⟨r,mem,nd⟩ := notall
  obtain ⟨m,pr,c⟩ := Finset.mem_filter.mp mem
  have := Finset.mem_range.mp m
  have hr : r ≠ 31 := fun e => nd (e.symm ▸ d)
  have := pr.two_le
  exact ⟨r,by omega,pr,c,nd,Nat.pow_le_of_le_log h0 (by change _ ≤ t; omega)⟩

theorem main : H1 → H2 → OMA.R_OeisA236511_conjecture_R2.H3 := by
  intro size band n hn
  have solve : ∃ k : ℕ, 0 < k ∧ k < n ∧ n < 3*k.totient+(n-k).totient-1 ∧
      3*k.totient+(n-k).totient-1 ≤ 3*n ∧ (3*k.totient+(n-k).totient-1) % 30 = 11 := by
    by_cases d : 31 ∣ n
    · by_cases s : (50000 < n ∧ n ≤ 60000 ∧ 31 ∣ n) ∨ (60000 < n ∧ n ≤ 160000 ∧ 1891 ∣ n)
      · obtain ⟨r,q,pr,c,pq,l,h,u,v,dv⟩ := small s
        have co := (Nat.coprime_of_lt_prime (by decide : 3 ≠ 0) l pq).symm
        have eq : (3*q).totient = 2*(q-1) := by
          rw [Nat.totient_mul co, Nat.totient_prime pq, Nat.totient_prime (by decide : Nat.Prime 3)]
        exact finish pr c dv u (by rw [eq]; omega) (by rw [eq]; omega)
      have choose : ∃ r : ℕ, 61 ≤ r ∧ r.Prime ∧ r % 30 = 1 ∧ ¬ r ∣ n ∧
          max (if r = 61 then 60000 else 160000) (2^((r+8)/10)) ≤ n := by
        by_cases big : 160000 < n
        · obtain ⟨r,l,p,c,nd,u⟩ := missing size big d
          exact ⟨r,l,p,c,nd,max_le (by split <;> omega) u⟩
        have lo : 60000 < n := by
          by_contra! h
          exact s (Or.inl ⟨hn,h,d⟩)
        have ne : ¬ 61 ∣ n := fun e => s (Or.inr ⟨lo,le_of_not_gt big,
          (by decide : Nat.Coprime 31 61).mul_dvd_of_dvd_of_dvd d e⟩)
        exact ⟨61,le_rfl,by decide,by decide,ne,le_trans (by decide : max
          (if (61:ℕ) = 61 then 60000 else 160000) (2^((61+8)/10)) ≤ 60000) lo.le⟩
      obtain ⟨r,l,p,c,nd,u⟩ := choose
      obtain ⟨k,_,e,v,w,z⟩ := scale (B:=max (if r = 61 then 60000 else 160000) (2^((r+8)/10))) p (by omega) (by split <;> omega) (band r l p c) n u n nd
      exact finish p c e.dvd' v w z
    · obtain ⟨k,_,e,v,w,z⟩ := scale (by decide : Nat.Prime 31) (by decide)
        (by decide : 0 < 50001) base31 n hn n d
      exact finish (by decide : Nat.Prime 31) (by decide) e.dvd' v w z
  obtain ⟨k,hk,hkn,l,u,c⟩ := solve
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk,hkn⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨l,u⟩,c⟩⟩⟩

end OMA.R_OeisA236511_conjecture_R2_H3_R1
