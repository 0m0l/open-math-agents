import OMAReductions.R_oeis_a307512_R1

-- Reduction oeis-a307512.R1.H2.R2 of step oeis-a307512.R1.H2
-- Credit: @kumagi

/-!
# Small periods for a putative composite minimum of A307512

For a divisor M of 2^n+d the relation 2^n = -d modulo M gives a
packing bound. All signed products 2^i (-d)^j of absolute value below
M/2 must occupy different exponent classes modulo any period of 2.
The offset is odd and greater than one, so unique factorization in
this argument only needs cancellation and coprimality with two.
-/

namespace OMA.R_oeis_a307512_R1_H2_R2

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c6e71e9408d9c0f3fece0386d98dba644be6026/reductions/oeis-a307512.R1.H2.R1.lean (via LTS Wiki)
theorem mersenne_period (degree exponent : ℕ) (large : 2 ≤ degree) :
    2 ^ exponent ≡ 1 [MOD 2 ^ degree - 1] ↔ degree ∣ exponent := by
  let modulus := 2 ^ degree - 1
  have threshold : 4 ≤ 2 ^ degree := (Nat.pow_le_pow_right (by decide : 0 < 2) large : 2 ^ 2 ≤ 2 ^ degree)
  have period : 2 ^ degree ≡ 1 [MOD modulus] :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2 ^ degree)).mpr (dvd_refl _) |>.symm
  have folded : 2 ^ exponent ≡ 2 ^ (exponent % degree) [MOD modulus] := by
    have split := Nat.mod_add_div exponent degree
    calc
      2 ^ exponent = 2 ^ (exponent % degree) * (2 ^ degree) ^ (exponent / degree) := by
        rw [← pow_mul, ← pow_add, split]
      _ ≡ 2 ^ (exponent % degree) * 1 ^ (exponent / degree) [MOD modulus] :=
        (period.pow _).mul_left _
      _ = _ := by simp
  constructor
  · intro hits
    have remainder := folded.symm.trans hits
    have smaller := Nat.mod_lt exponent (by omega : 0 < degree)
    have doubled : 2 ^ (exponent % degree) * 2 ≤ 2 ^ degree := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) smaller
    have positive : 1 ≤ 2 ^ (exponent % degree) := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _)
    have below : 2 ^ (exponent % degree) < modulus := by dsimp [modulus]; omega
    change 2 ^ (exponent % degree) % modulus = 1 % modulus at remainder
    rw [Nat.mod_eq_of_lt below, Nat.mod_eq_of_lt (show 1 < modulus by dsimp [modulus]; omega)] at remainder
    apply Nat.dvd_of_mod_eq_zero
    by_contra nonzero
    have twoLe := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ exponent % degree by omega)
    omega
  · intro divides
    simpa [Nat.mod_eq_zero_of_dvd divides] using folded

theorem product_test (degree candidate : ℕ) (large : 2 ≤ degree) (above : 2 ^ degree < candidate) :
    2 ^ (candidate - 1) ≡ 1 [MOD (2 ^ degree - 1) * candidate] ↔
      degree ∣ candidate - 1 ∧ (2 ^ degree - 1).Coprime candidate ∧ 2 ^ (candidate - 1) ≡ 1 [MOD candidate] := by
  let base := 2 ^ degree
  have baseLarge : 4 ≤ base := Nat.pow_le_pow_right (by decide : 0 < 2) large
  constructor
  · intro hits
    have progression := (mersenne_period degree (candidate - 1) large).mp (hits.of_mul_right candidate)
    refine ⟨progression, ?_, hits.of_mul_left (2 ^ degree - 1)⟩
    obtain ⟨length, eqn⟩ := progression
    have repunit : candidate ∣ ∑ index ∈ Finset.range length, base ^ index := by
      have divides := hits.symm.dvd'
      rw [eqn, pow_mul] at divides
      change (base - 1) * candidate ∣ base ^ length - 1 at divides
      rw [← geom_sum_mul_of_one_le (by omega : 1 ≤ base), mul_comm (∑ index ∈ Finset.range length, base ^ index)] at divides
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < base - 1)).mp divides
    apply Nat.coprime_of_dvd
    intro prime isPrime common dividesCandidate
    have baseOne : base ≡ 1 [MOD prime] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ base)).mpr common).symm
    have sumMod (size : ℕ) : (∑ index ∈ Finset.range size, base ^ index) ≡ size [MOD prime] := by
      induction size with
      | zero => simp [Nat.ModEq]
      | succ size induction =>
        rw [Finset.sum_range_succ]; simpa using induction.add (baseOne.pow size)
    have dividesLength := Nat.modEq_zero_iff_dvd.mp ((sumMod length).symm.trans (Nat.modEq_zero_iff_dvd.mpr (dividesCandidate.trans repunit)))
    have dividesPred : prime ∣ candidate - 1 := eqn ▸ dividesLength.trans (dvd_mul_left _ _)
    have dividesOne : prime ∣ 1 := by
      have pos : 0 < candidate := by omega
      have both := Nat.dvd_sub dividesCandidate dividesPred
      rwa [show candidate - (candidate - 1) = 1 by omega] at both
    exact isPrime.not_dvd_one dividesOne
  · rintro ⟨progression, coprime, fermat⟩
    exact (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨(mersenne_period degree _ large).mpr progression, fermat⟩

theorem prime_first (degree prime : ℕ) (large : 2 ≤ degree) (above : 2 ^ degree < prime)
    (isPrime : prime.Prime) (progression : degree ∣ prime - 1) :
    2 ^ (prime - 1) ≡ 1 [MOD (2 ^ degree - 1) * prime] := by
  have baseLarge : 4 ≤ 2 ^ degree := Nat.pow_le_pow_right (by decide : 0 < 2) large
  have coprime : (2 ^ degree - 1).Coprime prime := isPrime.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd (by omega : 0 < 2 ^ degree - 1) h; omega) |>.symm
  have twoCop : Nat.Coprime 2 prime := (isPrime.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)).symm
  exact (product_test degree prime large above).mpr ⟨progression, coprime, by simpa [Nat.totient_prime isPrime] using Nat.ModEq.pow_totient twoCop⟩


lemma unique_product {d i j a b : ℕ} (hd : 2 ≤ d) (ho : Odd d)
    (he : 2^i * d^j = 2^a * d^b) : i = a ∧ j = b := by
  have co := Nat.coprime_two_left.mpr ho
  have h1 : 2^i ∣ 2^a := ((co.pow_left i).pow_right b).dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right _ _ : 2^i ∣ 2^a * d^b)
  have h2 : 2^a ∣ 2^i := ((co.pow_left a).pow_right j).dvd_of_dvd_mul_right
    (he.symm ▸ dvd_mul_right _ _ : 2^a ∣ 2^i * d^j)
  have h := Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ)) (Nat.dvd_antisymm h1 h2)
  subst a
  exact ⟨rfl,Nat.pow_right_injective hd (Nat.eq_of_mul_eq_mul_left (by positivity) he)⟩

lemma fold_exp {n d M g : ℕ} (hM : M ∣ 2^n+d) (hg : 2^g ≡ 1 [MOD M]) (i j : ℕ) :
    (2:ℤ)^i * (-(d:ℤ))^j ≡ 2^((i+n*j)%g) [ZMOD (M:ℤ)] := by
  have base : -(d:ℤ) ≡ 2^n [ZMOD (M:ℤ)] := by
    rw [Int.modEq_iff_dvd, sub_neg_eq_add]
    exact_mod_cast hM
  have per : (2:ℤ)^g ≡ 1 [ZMOD (M:ℤ)] := by
    simpa using Int.natCast_modEq_iff.mpr hg
  let e := i+n*j
  calc
    _ ≡ (2:ℤ)^i * (2^n)^j [ZMOD (M:ℤ)] := (base.pow j).mul_left _
    _ = (2:ℤ)^(e%g) * (2^g)^(e/g) := by
      rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ (2:ℤ)^(e%g) * 1^(e/g) [ZMOD (M:ℤ)] := (per.pow _).mul_left _
    _ = _ := by simp [e]

/-- A lower bound for any period, also valid for proper divisors M. -/
lemma packing {n d M g : ℕ} (hd : 2 ≤ d) (ho : Odd d) (hM : M ∣ 2^n+d)
    (hpos : 0 < g) (hg : 2^g ≡ 1 [MOD M])
    (S : Finset (ℕ × ℕ)) (hs : ∀ x ∈ S, 2*(2^x.1*d^x.2) < M) :
    S.card ≤ g := by
  rw [← card_range g]
  apply card_le_card_of_injOn (fun x => (x.1+n*x.2)%g)
  · intro x _
    exact mem_range.mpr (Nat.mod_lt _ hpos)
  rintro ⟨i,j⟩ hij ⟨a,b⟩ hab h
  change (i+n*j)%g = (a+n*b)%g at h
  have hc := fold_exp hM hg i j
  rw [h] at hc
  have hdiv := Int.modEq_iff_dvd.mp (hc.trans (fold_exp hM hg a b).symm)
  have h1 : 2*(((2:ℤ)^i * (-(d:ℤ))^j).natAbs) < M := by
    simpa [Int.natAbs_mul,Int.natAbs_pow] using hs (i,j) hij
  have h2 : 2*(((2:ℤ)^a * (-(d:ℤ))^b).natAbs) < M := by
    simpa [Int.natAbs_mul,Int.natAbs_pow] using hs (a,b) hab
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by omega)
  have he := congrArg Int.natAbs (sub_eq_zero.mp hz).symm
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast] at he
  exact Prod.ext (unique_product hd ho he).1 (unique_product hd ho he).2

/-- A bounded binary exponentiation routine used only in the certificates. -/
lemma fast_correct (m a e r : ℕ) (he : e < 2^r) :
    (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ prev j => ((prev (j/2))^2 * a^(j%2)) % m) r) e ≡ a^e [MOD m] := by
  induction r generalizing e with
  | zero =>
    norm_num at he
    rw [show e = 0 by omega,pow_zero]
    exact Nat.ModEq.refl _
  | succ r ih =>
    rw [pow_succ] at he
    have h := ih (e/2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr he)
    refine (Nat.mod_modEq _ m).trans (((h.pow 2).mul_right (a^(e%2))).trans ?_)
    rw [← pow_mul, ← pow_add, Nat.div_add_mod' e 2]

lemma witnessed_factor {q : ℕ} (hq : q.Prime) (l : List ℕ) (h : q ∣ l.prod)
    (hl : ∀ p ∈ l, Nat.Prime p) : q ∈ l := by
  induction l with
  | nil => exact (hq.not_dvd_one h).elim
  | cons p l ih =>
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with ha|ha
    · exact List.mem_cons.mpr (Or.inl (((Nat.dvd_prime (hl p (by simp))).mp ha).resolve_left hq.ne_one))
    exact List.mem_cons.mpr (Or.inr (ih ha fun z hz => hl z (by simp [hz])))

/-- A flat Lucas certificate. Each dependency is strictly smaller and
appears somewhere in the same table, except for two. -/
lemma table_sound (r : ℕ) (mp : ℕ → ℕ → ℕ → ℕ)
    (hc : ∀ m a e : ℕ, e < 2^r → mp m a e ≡ a^e [MOD m])
    (db : List (ℕ × ℕ × List ℕ))
    (ht : db.all (fun row =>
      let p := row.1
      let a := row.2.1
      let l := row.2.2
      decide (2 < p ∧ p < 2^r ∧ l.prod = p-1 ∧ mp p a (p-1) % p = 1) &&
        l.all (fun q => decide (q < p ∧ mp p a ((p-1)/q) % p ≠ 1) &&
          (q == 2 || (db.map Prod.fst).contains q))) = true) :
    ∀ p ∈ db.map Prod.fst, Nat.Prime p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hmem
    obtain ⟨⟨p,a,l⟩,hin,rfl⟩ := List.mem_map.mp hmem
    have h := List.all_eq_true.mp ht _ hin
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
      beq_iff_eq,List.contains_iff_mem] at h
    obtain ⟨⟨h2,hr,hprod,hm⟩,hlist⟩ := h
    have aux (e : ℕ) (he : e < 2^r) : (a : ZMod p)^e = 1 ↔ mp p a e % p = 1 := by
      rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff]
      have eq := hc p a e he
      change mp p a e % p = a^e % p at eq
      change a^e % p = 1 % p ↔ _
      rw [Nat.mod_eq_of_lt (by omega : 1 < p),eq]
    apply lucas_primality p (a : ZMod p) ((aux _ (by omega)).mpr hm)
    intro q hq hdiv
    rw [← hprod] at hdiv
    have hmem' := witnessed_factor hq l hdiv (by
      intro z hz
      rcases (hlist z hz).2 with rfl|hz'
      · exact Nat.prime_two
      exact ih z (hlist z hz).1.1 hz')
    exact mt (aux _ ((Nat.div_le_self _ _).trans_lt (by omega))).mp (hlist q hmem').1.2

lemma row_sound {n k j r : ℕ} (hn : 2 ≤ n) (np : ∀ i : ℕ, n ≠ 2^i)
    (least : IsLeast {k : ℕ | 2^n < k ∧ 2^(k-1) ≡ 1 [MOD (2^n-1)*k]} k)
    (mp : ℕ → ℕ → ℕ → ℕ)
    (hc : ∀ m a e : ℕ, e < 2^r → mp m a e ≡ a^e [MOD m])
    (hp : (n * (2^n / n + j + 1) + 1).Prime)
    (hlim : n * (2^n / n + j + 1) + 1 < 2^r)
    (hskip : (List.range j).all (fun i =>
      let z := n * (2^n / n + i + 1) + 1
      decide (mp z 2 (z-1) % z ≠ 1)) = true) : k.Prime := by
  let P := fun i => n * (2^n / n + i + 1) + 1
  have hup : 2^n < P j := by
    have h := Nat.mod_add_div (2^n) n
    have := Nat.mod_lt (2^n) (by omega : 0 < n)
    unfold P
    simp only [Nat.mul_add, Nat.mul_one]
    omega
  have hd : n ∣ P j - 1 := by simp [P]
  have hle : k ≤ P j := least.2 ⟨hup,prime_first n (P j) hn hup hp hd⟩
  rcases hle.eq_or_lt with h|h
  · rw [h]; exact hp
  obtain ⟨hab,hmod⟩ := least.1
  obtain ⟨⟨l,hl⟩,_,hferm⟩ := (product_test n k hn hab).mp hmod
  have hk : 1 < k := lt_of_le_of_lt Nat.one_le_two_pow hab
  have hb : 2^n < n*l := by
    by_contra! hle'
    have hdiv : n ∣ 2^n := ⟨l, by omega⟩
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
    exact np i hi
  have hq : 2^n/n < l := (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mpr
    (by rw [Nat.mul_comm]; exact hb)
  let i := l - 2^n/n - 1
  have heq : P i = k := by
    unfold P
    rw [show 2^n/n+i+1=l by unfold i; omega,← hl]
    omega
  have hij : i < j := by
    by_contra! hji
    have hi : P j ≤ P i :=
      Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) _
    omega
  have hm : mp (P i) 2 (P i - 1) % P i ≠ 1 :=
    of_decide_eq_true (List.all_eq_true.mp hskip i (List.mem_range.mpr hij))
  rw [heq] at hm
  change P j < 2^r at hlim
  have hv := (hc k 2 (k-1) (by omega)).trans hferm
  change mp k 2 (k-1) % k = 1 % k at hv
  rw [Nat.mod_eq_of_lt hk] at hv
  exact (hm hv).elim

/- Verify every even non-power of two through 128. Each row stores the
exponent and the number of rejected progression terms before the prime.
The Lucas table also certifies the auxiliary primes needed recursively. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma checked_range {n k : ℕ} (hn : 2 ≤ n) (he : Even n) (np : ∀ i : ℕ, n ≠ 2^i)
    (hl : n ≤ 128)
    (least : IsLeast {k : ℕ | 2^n < k ∧ 2^(k-1) ≡ 1 [MOD (2^n-1)*k]} k) : k.Prime := by
  let rows : List (ℕ × ℕ) := [(6,0),(10,0),(12,2),(14,4),(18,0),(20,1),(22,3),(24,9),(26,1),(28,15),(30,4),(34,18),(36,3),(38,34),(40,9),(42,17),(44,16),(46,5),(48,9),(50,20),(52,0),(54,38),(56,1),(58,9),(60,1),(62,5),(66,7),(68,41),(70,10),(72,38),(74,56),(76,12),(78,23),(80,16),(82,0),(84,6),(86,32),(88,3),(90,15),(92,34),(94,21),(96,44),(98,14),(100,5),(102,44),(104,11),(106,12),(108,47),(110,52),(112,128),(114,69),(116,29),(118,6),(120,61),(122,14),(124,51),(126,65)]
  let db : List (ℕ × ℕ × List ℕ) := [
    (3,2,[2]),
    (5,2,[2,2]),
    (11,2,[2,5]),
    (67,2,[2,3,11]),
    (17,3,[2,2,2,2]),
    (103,5,[2,3,17]),
    (1031,14,[2,5,103]),
    (7,3,[2,3]),
    (43,3,[2,3,7]),
    (4129,13,[2,2,2,2,2,3,43]),
    (23,5,[2,11]),
    (47,5,[2,23]),
    (16451,7,[2,5,5,7,47]),
    (331,3,[2,3,5,11]),
    (262153,10,[2,2,2,3,3,11,331]),
    (13,2,[2,2,3]),
    (53,2,[2,2,13]),
    (107,2,[2,53]),
    (1048601,3,[2,2,2,5,5,7,7,107]),
    (619,2,[2,3,103]),
    (95327,5,[2,7,11,619]),
    (4194389,2,[2,2,11,95327]),
    (61,2,[2,2,3,5]),
    (19,2,[2,3,3]),
    (191,19,[2,5,19]),
    (16777441,22,[2,2,2,2,2,3,3,5,61,191]),
    (283,3,[2,3,47]),
    (16981,2,[2,2,3,5,283]),
    (67108913,3,[2,2,2,2,13,19,16981]),
    (37,2,[2,2,3,3]),
    (211,2,[2,3,5,7]),
    (307,5,[2,3,3,17]),
    (268435889,3,[2,2,2,2,7,37,211,307]),
    (419,2,[2,11,19]),
    (6101,2,[2,2,5,5,61]),
    (12203,2,[2,6101]),
    (1073741971,2,[2,3,5,7,419,12203]),
    (3701,2,[2,2,5,5,37]),
    (3138449,3,[2,2,2,2,53,3701]),
    (17179869827,2,[2,7,17,23,3138449]),
    (79,3,[2,3,13]),
    (2687,5,[2,17,79]),
    (89,3,[2,2,2,11]),
    (54647,5,[2,89,307]),
    (68719476853,2,[2,2,3,3,13,2687,54647]),
    (29,2,[2,2,7]),
    (59,2,[2,29]),
    (179,2,[2,89]),
    (359,7,[2,179]),
    (719,11,[2,359]),
    (29525017,5,[2,2,2,3,29,59,719]),
    (274877908271,7,[2,5,7,7,19,29525017]),
    (577,5,[2,2,2,2,2,2,3,3]),
    (2237,2,[2,2,13,43]),
    (1099511628161,12,[2,2,2,2,2,2,2,5,11,11,11,577,2237]),
    (41,6,[2,2,2,5]),
    (461,2,[2,2,5,23]),
    (11987,2,[2,13,461]),
    (215767,3,[2,3,3,11987]),
    (4398046511839,3,[2,3,7,7,19,41,89,215767]),
    (2437,2,[2,2,3,7,29]),
    (9749,2,[2,2,2437]),
    (257,3,[2,2,2,2,2,2,2,2]),
    (9767,5,[2,19,257]),
    (17592186045149,2,[2,2,11,13,17,19,9749,9767]),
    (593,3,[2,2,2,2,37]),
    (1327,3,[2,3,13,17]),
    (4721467,5,[2,3,593,1327]),
    (7082200501,11,[2,2,3,5,5,5,4721467]),
    (70368744177937,10,[2,2,2,2,3,3,3,23,7082200501]),
    (139,2,[2,3,23]),
    (613,2,[2,2,3,3,17]),
    (511243,2,[2,3,139,613]),
    (251,6,[2,5,5,5]),
    (503,5,[2,251]),
    (10061,3,[2,2,5,503]),
    (20123,2,[2,10061]),
    (120739,2,[2,3,20123]),
    (281474976711121,11,[2,2,2,2,3,5,19,511243,120739]),
    (31,3,[2,3,5]),
    (61681,29,[2,2,2,2,3,5,257]),
    (549219466753,7,[2,2,2,2,2,2,2,2,2,3,11,17,31,61681]),
    (1125899906843651,2,[2,5,5,41,549219466753]),
    (126601,11,[2,2,2,3,5,5,211]),
    (1519213,2,[2,2,3,126601]),
    (4789,2,[2,2,3,3,7,19]),
    (57008257,5,[2,2,2,2,2,2,2,3,31,4789]),
    (4503599627370533,2,[2,2,13,1519213,57008257]),
    (1093,5,[2,2,3,7,13]),
    (2857,11,[2,2,2,3,7,17]),
    (366404537,3,[2,2,2,17,23,41,2857]),
    (18014398509484063,5,[2,3,3,3,7,7,17,1093,366404537]),
    (34501,7,[2,2,3,5,5,5,23]),
    (947,2,[2,11,43]),
    (808739,6,[2,7,61,947]),
    (14557303,3,[2,3,3,808739]),
    (72057594037928017,10,[2,2,2,2,3,7,7,61,34501,14557303]),
    (151,6,[2,3,5,5]),
    (22349,2,[2,2,37,151]),
    (83,2,[2,41]),
    (199,3,[2,3,3,11]),
    (601,7,[2,2,2,3,5,5]),
    (1389740381,2,[2,2,5,7,83,199,601]),
    (288230376151712321,3,[2,2,2,2,2,2,5,29,22349,1389740381]),
    (277,5,[2,2,3,23]),
    (181,2,[2,2,3,3,5]),
    (1811,6,[2,5,181]),
    (1223,5,[2,13,47]),
    (2447,5,[2,1223]),
    (14683,3,[2,3,2447]),
    (323027,2,[2,11,14683]),
    (196075085817491,2,[2,5,11,11,277,1811,323027]),
    (1152921504606847081,11,[2,2,2,3,5,7,7,196075085817491]),
    (71809,7,[2,2,2,2,2,2,2,3,11,17]),
    (157,5,[2,2,3,13]),
    (7537,7,[2,2,2,2,3,157]),
    (43159650691,2,[2,3,5,13,7537,14683]),
    (4611686018427388273,5,[2,2,2,2,3,31,71809,43159650691]),
    (410929,22,[2,2,2,2,3,7,1223]),
    (701,2,[2,2,5,5,7]),
    (25237,2,[2,2,3,3,701]),
    (757111,6,[2,3,5,25237]),
    (73786976294838206929,29,[2,2,2,2,3,11,19,47,503,410929,757111]),
    (127,3,[2,3,3,7]),
    (319279,3,[2,3,127,419]),
    (1471,6,[2,3,5,7,7]),
    (269,2,[2,2,67]),
    (2153,3,[2,2,2,269]),
    (51673,7,[2,2,2,3,2153]),
    (456065899,2,[2,3,1471,51673]),
    (80377969820085193,5,[2,2,2,3,23,319279,456065899]),
    (295147905179352828697,5,[2,2,2,3,3,3,17,80377969820085193]),
    (379,2,[2,3,3,3,7]),
    (5843,2,[2,23,127]),
    (13286983,5,[2,3,379,5843]),
    (137,3,[2,2,2,17]),
    (97,5,[2,2,2,2,2,3]),
    (389,2,[2,2,97]),
    (3911,13,[2,5,17,23]),
    (8754014767,3,[2,3,7,137,389,3911]),
    (1180591620717411304151,7,[2,5,5,7,29,13286983,8754014767]),
    (3539,2,[2,29,61]),
    (7079,7,[2,3539]),
    (409,21,[2,2,2,3,17]),
    (677,2,[2,2,13,13]),
    (233,3,[2,2,2,29]),
    (1399,13,[2,3,233]),
    (67402955419,10,[2,3,29,409,677,1399]),
    (3909371414303,5,[2,29,67402955419]),
    (23456228485819,3,[2,3,3909371414303]),
    (4722366482869645216441,11,[2,2,2,3,3,5,79,7079,23456228485819]),
    (972649,7,[2,2,2,3,3,3,3,19,79]),
    (9726491,6,[2,5,972649]),
    (241,7,[2,2,2,2,3,5]),
    (28921,11,[2,2,2,3,5,241]),
    (796001,3,[2,2,2,2,2,5,5,5,199]),
    (460422898421,2,[2,2,5,28921,796001]),
    (18889465931478580858999,3,[2,3,19,37,9726491,460422898421]),
    (7753,10,[2,2,2,3,17,19]),
    (23017,5,[2,2,2,3,7,137]),
    (682768825198091,2,[2,5,157,2437,7753,23017]),
    (5882736197906752057,7,[2,2,2,3,359,682768825198091]),
    (75557863725914323420109,2,[2,2,13,13,19,5882736197906752057]),
    (3463,3,[2,3,577]),
    (3199813,18,[2,2,3,7,11,3463]),
    (131,2,[2,5,13]),
    (787,2,[2,3,131]),
    (1707791,7,[2,5,7,31,787]),
    (1173385624699,10,[2,3,3,7,7,19,41,1707791]),
    (302231454903657293678353,10,[2,2,2,2,3,3,13,43,3199813,1173385624699]),
    (101,2,[2,2,5,5]),
    (3637,2,[2,2,3,3,101]),
    (311,17,[2,5,31]),
    (163,2,[2,3,3,3,3]),
    (653,2,[2,2,163]),
    (457,13,[2,2,2,3,19]),
    (5067217,5,[2,2,2,2,3,3,7,11,457]),
    (201696863482157,2,[2,2,7,7,311,653,5067217]),
    (10084843174107851,2,[2,5,5,201696863482157]),
    (1208925819614629174707521,3,[2,2,2,2,2,2,5,103,3637,10084843174107851]),
    (10273,10,[2,2,2,2,2,3,107]),
    (1447,3,[2,3,241]),
    (425419,3,[2,3,7,7,1447]),
    (62962013,2,[2,2,37,425419]),
    (173,2,[2,2,43]),
    (197,2,[2,2,7,7]),
    (340811,2,[2,5,173,197]),
    (10905953,3,[2,2,2,2,2,340811]),
    (4798619321,6,[2,2,2,5,11,10905953]),
    (4835703278458516698824783,5,[2,19,41,10273,62962013,4798619321]),
    (659,2,[2,7,47]),
    (1319,13,[2,659]),
    (827,2,[2,7,59]),
    (86869,2,[2,2,3,3,19,127]),
    (143681327,5,[2,827,86869]),
    (397,5,[2,2,3,3,11]),
    (204059,2,[2,257,397]),
    (86112899,2,[2,211,204059]),
    (243010600979,2,[2,17,83,86112899]),
    (19342813113834066795299341,10,[2,2,3,5,7,1319,143681327,243010600979]),
    (821,2,[2,2,5,41]),
    (2539,2,[2,3,3,3,47]),
    (193,5,[2,2,2,2,2,2,3]),
    (1931,2,[2,5,193]),
    (139033,5,[2,2,2,3,3,1931]),
    (6073,10,[2,2,2,3,11,23]),
    (2351708521,13,[2,2,2,3,5,7,461,6073]),
    (299888575408280105353481,3,[2,2,2,5,11,821,2539,139033,2351708521]),
    (77371252455336267181198099,2,[2,3,43,299888575408280105353481]),
    (71,7,[2,5,7]),
    (349,2,[2,2,3,29]),
    (347,2,[2,173]),
    (11927,5,[2,67,89]),
    (8171,2,[2,5,19,43]),
    (245131,2,[2,3,5,8171]),
    (215715281,3,[2,2,2,2,5,11,245131]),
    (10291344625949,2,[2,2,11927,215715281]),
    (164270442919397939,2,[2,23,347,10291344625949]),
    (7884981260131101073,7,[2,2,2,2,3,164270442919397939]),
    (309485009821345068724781329,23,[2,2,2,2,3,3,11,71,349,7884981260131101073]),
    (1609,7,[2,2,2,3,67]),
    (109,6,[2,2,3,3,3]),
    (1091,2,[2,5,109]),
    (13093,6,[2,2,3,1091]),
    (4508260319,19,[2,107,1609,13093]),
    (1129,11,[2,2,2,3,47]),
    (1699897,5,[2,2,2,3,11,47,137]),
    (11515102279,3,[2,3,1129,1699897]),
    (552724909393,10,[2,2,2,2,3,11515102279]),
    (1237940039285380274899125601,7,[2,2,2,2,2,3,3,3,5,5,23,4508260319,552724909393]),
    (14281,19,[2,2,2,3,5,7,17]),
    (1210457561,6,[2,2,2,5,13,163,14281]),
    (30103,3,[2,3,29,173]),
    (5573,2,[2,2,7,199]),
    (42071,7,[2,5,7,601]),
    (9847390687,3,[2,3,7,5573,42071]),
    (1778616011104567,3,[2,3,30103,9847390687]),
    (4951760157141521099596500101,2,[2,2,5,5,23,1210457561,1778616011104567]),
    (3931,2,[2,3,5,131]),
    (3585073,10,[2,2,2,2,3,19,3931]),
    (57361169,3,[2,2,2,2,3585073]),
    (114722339,2,[2,57361169]),
    (523,2,[2,3,3,29]),
    (5231,7,[2,5,523]),
    (10463,5,[2,5231]),
    (73,5,[2,2,2,3,3]),
    (44531,2,[2,5,61,73]),
    (2137489,17,[2,2,2,2,3,44531]),
    (229590418061728741,6,[2,2,3,5,23,43,173,10463,2137489]),
    (19807040628566084398385989649,3,[2,2,2,2,47,114722339,229590418061728741]),
    (853,2,[2,2,3,71]),
    (12919,6,[2,3,2153]),
    (1051,7,[2,3,5,5,7]),
    (154692487,3,[2,3,3,13,17,37,1051]),
    (2347,3,[2,3,17,23]),
    (14083,3,[2,3,2347]),
    (2760269,2,[2,2,7,7,14083]),
    (38643767,10,[2,7,2760269]),
    (47823203394228233,3,[2,2,2,154692487,38643767]),
    (95646406788456467,2,[2,47823203394228233]),
    (79228162514264337593543954593,10,[2,2,2,2,2,3,3,3,3,29,853,12919,95646406788456467]),
    (147617,3,[2,2,2,2,2,7,659]),
    (5314213,2,[2,2,3,3,147617]),
    (6007,3,[2,3,7,11,13]),
    (360421,2,[2,2,3,5,6007]),
    (263,5,[2,131]),
    (953,3,[2,2,2,7,17]),
    (1451,2,[2,5,5,29]),
    (2903,5,[2,1451]),
    (5807,5,[2,2903]),
    (832523504957,2,[2,2,11,13,263,953,5807]),
    (1800353725080641383,3,[2,3,360421,832523504957]),
    (316912650057057350374175802797,2,[2,2,7,7,13,13,5314213,1800353725080641383]),
    (167,5,[2,83]),
    (3670301,2,[2,2,5,5,17,17,127]),
    (431,7,[2,5,43]),
    (79997,2,[2,2,7,2857]),
    (18433,5,[2,2,2,2,2,2,2,2,2,2,2,3,3]),
    (396715027,7,[2,3,17,211,18433]),
    (2297941157976254953,5,[2,2,2,3,7,431,79997,396715027]),
    (1267650600228229401496703205901,2,[2,2,3,3,5,5,167,3670301,2297941157976254953]),
    (443,2,[2,13,17]),
    (16481,6,[2,2,2,2,2,5,103]),
    (15451,3,[2,3,5,5,103]),
    (6620846207,5,[2,13,16481,15451]),
    (509,2,[2,2,127]),
    (1019,2,[2,509]),
    (2039,7,[2,1019]),
    (1937051,2,[2,5,5,19,2039]),
    (1607752331,2,[2,5,83,1937051]),
    (11299283382269,2,[2,2,7,251,1607752331]),
    (22598566764539,2,[2,11299283382269]),
    (1129928338226951,14,[2,5,5,22598566764539]),
    (5070602400912917605986812826031,13,[2,3,3,5,17,443,6620846207,1129928338226951]),
    (3571,2,[2,3,5,7,17]),
    (1200970153,5,[2,2,2,3,3,3,3,3,173,3571]),
    (48038806121,3,[2,2,2,5,1200970153]),
    (2797,2,[2,2,3,233]),
    (487,3,[2,3,3,3,3,3]),
    (4871,11,[2,5,487]),
    (9743,5,[2,4871]),
    (63426931,3,[2,3,5,7,31,9743]),
    (10289497308407,5,[2,29,2797,63426931]),
    (1990032339447769861062328423,3,[2,3,11,61,48038806121,10289497308407]),
    (20282409603651670423947251287217,3,[2,2,2,2,7,7,13,1990032339447769861062328423]),
    (229,6,[2,2,3,19]),
    (9619,2,[2,3,7,229]),
    (40189,2,[2,2,3,17,197]),
    (594797201,3,[2,2,2,2,5,5,37,40189]),
    (641,3,[2,2,2,2,2,2,2,5]),
    (3847,5,[2,3,641]),
    (576195967,3,[2,3,3,53,157,3847]),
    (2304783869,2,[2,2,576195967]),
    (765373947307610204677254765523,3,[2,3,19,19,127,211,9619,594797201,2304783869]),
    (81129638414606681695789005145439,11,[2,53,765373947307610204677254765523]),
    (92681,3,[2,2,2,5,7,331]),
    (185363,2,[2,92681]),
    (2081,3,[2,2,2,2,2,5,13]),
    (12487,3,[2,3,2081]),
    (178314361,23,[2,2,2,3,5,7,17,12487]),
    (11489,3,[2,2,2,2,2,359]),
    (181641091,3,[2,3,5,17,31,11489]),
    (784326230939,2,[2,17,127,181641091]),
    (324518553658426726783156020581413,2,[2,2,3,3,3,11,41,257,185363,178314361,784326230939]),
    (217169,3,[2,2,2,2,7,7,277]),
    (6397,2,[2,2,3,13,41]),
    (153529,7,[2,2,2,3,6397]),
    (683,5,[2,11,31]),
    (13728301,2,[2,2,3,5,5,67,683]),
    (14085236827,2,[2,3,3,3,19,13728301]),
    (73261702127203530817813,6,[2,2,3,13,217169,153529,14085236827]),
    (2409284336155215314474598319,3,[2,3,3,3,3,7,29,73261702127203530817813]),
    (1298074214633706907132624082310821,2,[2,2,5,11,31,79,2409284336155215314474598319]),
    (1231,3,[2,3,5,41]),
    (643,11,[2,3,107]),
    (412807,3,[2,3,107,643]),
    (1651229,2,[2,2,412807]),
    (239,7,[2,7,17]),
    (480391,3,[2,3,5,67,239]),
    (34588153,5,[2,2,2,3,3,480391]),
    (15061,2,[2,2,3,5,251]),
    (14880269,2,[2,2,13,19,15061]),
    (119042153,3,[2,2,2,14880269]),
    (454507778233090653757921597447,3,[2,3,3,7,431,1231,1651229,34588153,119042153]),
    (5192296858534827628530496329234529,13,[2,2,2,2,2,3,7,17,454507778233090653757921597447]),
    (883,2,[2,3,3,7,7]),
    (612929,3,[2,2,2,2,2,2,61,157]),
    (999329,3,[2,2,2,2,2,11,17,167]),
    (790637,2,[2,2,7,11,17,151]),
    (275141677,5,[2,2,3,29,790637]),
    (137397141178513819033,5,[2,2,2,3,47,443,999329,275141677]),
    (20769187434139310514121985316888301,6,[2,2,3,5,5,7,7,19,883,612929,137397141178513819033]),
    (421,2,[2,2,3,5,7]),
    (491,2,[2,5,7,7]),
    (3655987,5,[2,3,17,73,491]),
    (3821,3,[2,2,5,191]),
    (757,2,[2,2,3,3,3,7]),
    (422407,5,[2,3,3,31,757]),
    (15775403594779,2,[2,3,3,3,181,3821,422407]),
    (175211957685452371731494129,3,[2,2,2,2,11,41,421,3655987,15775403594779]),
    (38196206775428617037465720123,2,[2,109,175211957685452371731494129]),
    (83076749736557242056487941267525001,31,[2,2,2,3,5,5,5,5,5,29,38196206775428617037465720123]),
    (5581,6,[2,2,3,3,5,31]),
    (770179,2,[2,3,23,5581]),
    (1065937,7,[2,2,2,2,3,53,419]),
    (12379792319,11,[2,1065937,5807]),
    (49199,13,[2,17,1447]),
    (521,3,[2,2,2,5,13]),
    (1279,3,[2,3,3,71]),
    (38371,10,[2,3,5,1279]),
    (999564551,13,[2,5,5,521,38371]),
    (2065458206475259,2,[2,3,7,49199,999564551]),
    (332306998946228968225951765070086967,5,[2,11,13,59,770179,12379792319,2065458206475259]),
    (367,6,[2,3,61]),
    (3671,13,[2,5,367]),
    (2017,5,[2,2,2,2,2,3,3,7]),
    (3878143,3,[2,3,17,193,197]),
    (7334081,3,[2,2,2,2,2,2,5,13,41,43]),
    (14668163,2,[2,7334081]),
    (176751364151,13,[2,5,5,241,14668163]),
    (114295708015261910932380109,2,[2,2,3,83,83,2017,3878143,176751364151]),
    (1329227995784915872903807060280352001,7,[2,2,2,2,2,2,2,2,3,3,5,5,5,11,3671,114295708015261910932380109]),
    (6271,11,[2,3,5,11,19]),
    (4969,11,[2,2,2,3,3,3,23]),
    (89443,2,[2,3,3,4969]),
    (726839,7,[2,7,193,269]),
    (293642957,2,[2,2,101,726839]),
    (479,13,[2,239]),
    (124541,2,[2,2,5,13,479]),
    (3659,2,[2,31,59]),
    (446399,7,[2,61,3659]),
    (745486331,2,[2,5,167,446399]),
    (17640286498323491,2,[2,5,19,124541,745486331]),
    (5316911983139663491615228241121380131,2,[2,3,5,61,6271,89443,293642957,17640286498323491]),
    (4159,3,[2,3,3,3,7,11]),
    (5297,3,[2,2,2,2,331]),
    (1571,2,[2,5,157]),
    (12569,3,[2,2,2,1571]),
    (4861,11,[2,2,3,3,3,3,3,5]),
    (1093163787829,2,[2,2,3,3,7,71,12569,4861]),
    (65581,2,[2,2,3,5,1093]),
    (113,3,[2,2,2,2,7]),
    (70061,2,[2,2,5,31,113]),
    (140123,2,[2,70061]),
    (55136438779,7,[2,3,65581,140123]),
    (17240413643247269522091416059,2,[2,3,3,3,5297,1093163787829,55136438779]),
    (21267647932558653966460912964485519649,3,[2,2,2,2,2,13,23,31,4159,17240413643247269522091416059]),
    (300823,3,[2,3,181,277]),
    (3533,2,[2,2,883]),
    (148387,2,[2,3,7,3533]),
    (69217787117,2,[2,2,277,421,148387]),
    (353,3,[2,2,2,2,2,11]),
    (1097,3,[2,2,2,137]),
    (1283,2,[2,641]),
    (24309493673,3,[2,2,2,17,127,1097,1283]),
    (188787527864519,11,[2,11,353,24309493673]),
    (85070591730234615865843651857942061117,2,[2,2,3,3,7,11,37,211,300823,69217787117,188787527864519])]
  let mp := fun m a : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ prev j => ((prev (j/2))^2 * a^(j%2)) % m) 129
  have hc : ∀ m a e : ℕ, e < 2^129 → mp m a e ≡ a^e [MOD m] :=
    fun m a e h => fast_correct m a e 129 h
  have cert := table_sound 129 mp hc db (by decide +kernel)
  have cover : ∀ z : Fin (128+1), 2 ≤ z.val → z.val%2 = 0 →
      (∃ i : Fin 10, z.val = 2^i.val) ∨ z.val ∈ rows.map Prod.fst := by decide +kernel
  have good : rows.all (fun pair =>
      let s := pair.1
      let j := pair.2
      let P := fun i => s * (2^s / s + i + 1) + 1
      decide (P j ∈ db.map Prod.fst ∧ P j < 2^129) &&
        (List.range j).all (fun i => decide (mp (P i) 2 (P i-1) % P i ≠ 1))) = true := by
    decide +kernel
  rcases cover ⟨n,by omega⟩ hn (Nat.even_iff.mp he) with ⟨i,hi⟩|hin
  · exact (np i.val hi).elim
  change n ∈ rows.map Prod.fst at hin
  obtain ⟨⟨s,j⟩,hmem,heq⟩ := List.mem_map.mp hin
  change s = n at heq
  subst s
  have h := List.all_eq_true.mp good _ hmem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact row_sound (j := j) hn np least mp hc (cert _ h.1.1) h.1.2 h.2

/-- A period survives at the gcd of two known exponents. -/
lemma common {M a b : ℕ} (ha : 2^a ≡ 1 [MOD M]) (hb : 2^b ≡ 1 [MOD M]) :
    2^(a.gcd b) ≡ 1 [MOD M] := by
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' Nat.one_le_two_pow,← Nat.pow_sub_one_gcd_pow_sub_one]
  exact Nat.dvd_gcd ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp ha.symm)
    ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hb.symm)

lemma period_multiple {M a b : ℕ} (ha : 2^a ≡ 1 [MOD M]) (hab : a ∣ b) :
    2^b ≡ 1 [MOD M] := by
  obtain ⟨i,rfl⟩ := hab
  rw [pow_mul]
  simpa using ha.pow i

/-- The p-part in Euler's exponent is coprime to k-1. This works
for every prime power dividing k, including higher multiplicities. -/
lemma local_period {p e k : ℕ} (hp : p.Prime) (he : 0 < e) (hpk : p^e ∣ k)
    (hk : 2 < k) (hf : 2^(k-1) ≡ 1 [MOD k]) :
    2^(p-1) ≡ 1 [MOD p^e] := by
  have hdiv := (dvd_pow_self p he.ne').trans hpk
  have h2 : p ≠ 2 := by
    intro h
    subst p
    have hv : 2 ∣ 2^(k-1) := dvd_pow_self _ (by omega)
    exact Nat.prime_two.not_dvd_one (((hf.of_dvd hdiv).dvd_iff (dvd_refl _)).mp hv)
  have hcop := ((Nat.coprime_primes Nat.prime_two hp).mpr h2.symm).pow_right e
  have htot := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime_pow hp he] at htot
  have hco : p.Coprime (k-1) := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have hv := Nat.dvd_sub hdiv h
    rw [show k-(k-1)=1 by omega] at hv
    exact hp.not_dvd_one hv)
  have h := common htot (hf.of_dvd hpk)
  rw [Nat.mul_comm (p^(e-1)),(hco.pow_left (e-1)).gcd_mul_right_cancel] at h
  exact period_multiple h (Nat.gcd_dvd_left _ _)

lemma semiperiod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hk : 2 < p*q) (hf : 2^(p*q-1) ≡ 1 [MOD p*q]) :
    2^((p-1).gcd (q-1)) ≡ 1 [MOD p*q] := by
  have h1 : 2^(p-1) ≡ 1 [MOD p] := by
    simpa using local_period hp (e := 1) (by decide) (by simp) hk hf
  have h2 : 2^(q-1) ≡ 1 [MOD q] := by
    simpa using local_period hq (e := 1) (by decide) (by simp) hk hf
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).mpr hlt.ne)).mp
  have hm (a b : ℕ) (ha : 1 < a) (hb : 1 < b) :
      (a*b-1).gcd (a-1) = (b-1).gcd (a-1) := by
    have h : a*b-1 = b-1+(a-1)*b := by rw [Nat.sub_mul,one_mul]; have := Nat.mul_le_mul_right b ha.le; omega
    rw [h,Nat.gcd_add_mul_left_left]
  constructor
  · have h := common (hf.of_mul_right q) h1
    rwa [hm p q hp.one_lt hq.one_lt,Nat.gcd_comm] at h
  have h := common (hf.of_mul_left p) h2
  rwa [Nat.mul_comm p q,hm q p hq.one_lt hp.one_lt] at h

/-- In the progression k=nt+1 the period g can be replaced by
gcd(t,g) for the much smaller signed base -d. This gcd cannot be one. -/
lemma offset_period {n d k M g : ℕ} (hk : k = 2^n+d) (hn : n ∣ k-1)
    (hm : M ∣ k) (hc : (2^n-1).Coprime k) (hM : 1 < M)
    (hpos : 0 < g) (hp : 2^g ≡ 1 [MOD M]) (hf : 2^(k-1) ≡ 1 [MOD k]) :
    let h := ((k-1)/n).gcd g
    1 < h ∧ (-(d:ℤ))^h ≡ 1 [ZMOD (M:ℤ)] := by
  let t := (k-1)/n
  have eq : n*t = k-1 := Nat.mul_div_cancel' hn
  have h1 : 2^(n*t) ≡ 1 [MOD M] := eq.symm ▸ hf.of_dvd hm
  have h2 : 2^(n*g) ≡ 1 [MOD M] := period_multiple hp (dvd_mul_left _ _)
  have h := common h1 h2
  rw [Nat.gcd_mul_left] at h
  constructor
  · have hg : 0 < t.gcd g := Nat.gcd_pos_of_pos_right _ hpos
    change 1 < t.gcd g
    by_contra! hle
    rw [show t.gcd g = 1 by omega,mul_one] at h
    have hdiv := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp h.symm
    exact Nat.not_coprime_of_dvd_of_dvd hM hdiv hm hc
  have hb : -(d:ℤ) ≡ 2^n [ZMOD (M:ℤ)] := by
    rw [Int.modEq_iff_dvd,sub_neg_eq_add]
    rw [hk] at hm
    exact_mod_cast hm
  apply (hb.pow (t.gcd g)).trans
  rw [← pow_mul]
  simpa using Int.natCast_modEq_iff.mpr h

/-- Quantitative consequence for a period of the full candidate.
In particular, it applies to the common divisor of the two shifted
prime factors of a squarefree semiprime. -/
lemma wide_period {n d g : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hd : 2 ≤ d) (ho : Odd d) (hsmall : d ≤ n^3)
    (hpos : 0 < g) (hg : 2^g ≡ 1 [MOD 2^n+d]) :
    n^2 < 12 * (Nat.log 2 n + 1) * g := by
  let L := Nat.log 2 n + 1
  let B := n / (6*L)
  have hl : 0 < L := Nat.succ_pos _
  have h2 : n/2 + n/2 = n := by rw [Nat.even_iff] at he; omega
  have hd' : d ≤ 2^(L*3) :=
    hsmall.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) n).le _)
  have grid := packing hd ho (dvd_refl (2^n+d)) hpos hg
    (range (n/2) ×ˢ range (B+1)) (by
      rintro ⟨i,j⟩ h
      obtain ⟨hi,hj⟩ := mem_product.mp h
      have hi' : i < n/2 := mem_range.mp hi
      have hj' : j ≤ B := Nat.le_of_lt_succ (mem_range.mp hj)
      have hbound : 6*L*j ≤ n := (Nat.mul_le_mul_left _ hj').trans (Nat.mul_div_le _ _)
      have hj'' : L*3*j ≤ n/2 := by
        rw [show L*3*j=3*(L*j) by ring]
        rw [Nat.mul_assoc] at hbound
        omega
      change 2*(2^i*d^j) < 2^n+d
      calc
        _ ≤ 2*(2^i*(2^(L*3))^j) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd' _))
        _ = 2^(i+L*3*j+1) := by rw [← pow_mul, ← pow_add, pow_succ']
        _ ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
        _ < _ := by omega)
  rw [card_product,card_range,card_range] at grid
  have hlt : n < 6*L*(B+1) := Nat.lt_mul_div_succ n (by positivity)
  calc
    n^2 < n*(6*L*(B+1)) := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
    _ = 12*L*(n/2*(B+1)) := by linear_combination (6:ℕ)*L*(B+1)*h2.symm
    _ ≤ _ := Nat.mul_le_mul_left _ grid

lemma cube_bound {s : ℕ} (hs : 64 ≤ s) : (s+s)^3 ≤ 2*2^s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ' 2 s]
    have h : (s+1+(s+1))^3 ≤ 2*(s+s)^3 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hs
      ring_nf
      omega
    exact h.trans (Nat.mul_le_mul_left 2 ih)

lemma not_square {n d p : ℕ} (hn : 128 < n) (he : Even n)
    (hd : 0 < d) (hsmall : d ≤ n^3) (hsq : p*p = 2^n+d) : False := by
  obtain ⟨s,rfl⟩ := he
  rw [pow_add] at hsq
  have h : 2^s < p := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  have hh := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
  have := hsmall.trans (cube_bound (by omega : 64 ≤ s))
  nlinarith only [hsq,hh,this]

/-- A short-interval prime in the progression. -/
def H1 : Prop := ∀ n : ℕ, 128 < n → Even n → (∀ j : ℕ, n ≠ 2^j) →
  ∃ r : ℕ, r.Prime ∧ 2^n < r ∧ r ≤ 2^n+n^3 ∧ n ∣ r-1

/-- A semiprime obstruction involving only the gcd of the shifted
factors and a modular power of the offset. The period bound discards
all pairs with small common divisor before any modular exponentiation. -/
def H2 : Prop := ∀ n d p q : ℕ, 128 < n → Even n → (∀ j : ℕ, n ≠ 2^j) →
  2 ≤ d → Odd d → d ≤ n^3 → p.Prime → q.Prime → p < q → p*q = 2^n+d →
  n ∣ p*q-1 → (2^n-1).Coprime (p*q) →
  let g := (p-1).gcd (q-1)
  let h := ((p*q-1)/n).gcd g
  n^2 < 12 * (Nat.log 2 n + 1) * g → 1 < h →
  ¬ (-(d:ℤ))^h ≡ 1 [ZMOD ((p*q:ℕ):ℤ)]

/-- For products of three or more factors, find just one prime power
where the small signed offset test or the packing condition fails. -/
def H3 : Prop := ∀ n d k : ℕ, 128 < n → Even n → (∀ j : ℕ, n ≠ 2^j) →
  2 ≤ d → Odd d → d ≤ n^3 → k = 2^n+d → n ∣ k-1 → (2^n-1).Coprime k →
  (∃ a b c : ℕ, 1 < a ∧ 1 < b ∧ 1 < c ∧ a*b*c = k) →
  ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ p^e ∣ k ∧
    let g := (p-1).gcd (k-1)
    let h := ((k-1)/n).gcd g
    h ≤ 1 ∨ ¬ (-(d:ℤ))^h ≡ 1 [ZMOD ((p^e:ℕ):ℤ)] ∨
      ∃ S : Finset (ℕ × ℕ), (∀ x ∈ S, 2*(2^x.1*d^x.2) < p^e) ∧ g < S.card

lemma semiprime_case (h : H2) {n d p q : ℕ} (hn : 128 < n) (he : Even n)
    (np : ∀ j : ℕ, n ≠ 2^j) (hd : 2 ≤ d) (ho : Odd d) (hl : d ≤ n^3)
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (eq : p*q = 2^n+d)
    (hdiv : n ∣ p*q-1) (hc : (2^n-1).Coprime (p*q))
    (hf : 2^(p*q-1) ≡ 1 [MOD p*q]) : False := by
  have big : 2 < p*q := by have h0 := Nat.one_le_two_pow (n := n); omega
  have pos := Nat.gcd_pos_of_pos_left (q-1) (show 0 < p-1 by have := hp.one_lt; omega)
  have per := semiperiod hp hq hlt big hf
  have low := wide_period (by omega : 2 ≤ n) he hd ho hl pos (by rwa [← eq])
  obtain ⟨hh,hpow⟩ := offset_period eq hdiv (dvd_refl _) hc (by omega) pos per hf
  exact h n d p q hn he np hd ho hl hp hq hlt eq hdiv hc low hh hpow

lemma three_case (h : H3) {n d k : ℕ} (hn : 128 < n) (he : Even n)
    (np : ∀ j : ℕ, n ≠ 2^j) (hd : 2 ≤ d) (ho : Odd d) (hl : d ≤ n^3)
    (eq : k = 2^n+d) (hdiv : n ∣ k-1) (hc : (2^n-1).Coprime k)
    (hf : 2^(k-1) ≡ 1 [MOD k]) (h3 : ∃ a b c : ℕ, 1 < a ∧ 1 < b ∧ 1 < c ∧ a*b*c = k) :
    False := by
  obtain ⟨p,e,hp,hpe,hpk,hbad⟩ := h n d k hn he np hd ho hl eq hdiv hc h3
  have big : 2 < k := by have h0 := Nat.one_le_two_pow (n := n); omega
  have per := common (local_period hp hpe hpk big hf) (hf.of_dvd hpk)
  have pos := Nat.gcd_pos_of_pos_left (k-1) (show 0 < p-1 by have := hp.one_lt; omega)
  have hM : 1 < p^e := hp.one_lt.trans_le (Nat.le_self_pow hpe.ne' _)
  obtain ⟨hh,hpow⟩ := offset_period eq hdiv hpk hc hM pos per hf
  rcases hbad with hle|hne|⟨S,hS,hcard⟩
  · exact hh.not_ge hle
  · exact hne hpow
  exact hcard.not_ge (packing hd ho (eq ▸ hpk) pos per S hS)

lemma decompose {k : ℕ} (hk : 2 ≤ k) (hc : ¬ k.Prime) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p*q = k) ∨
    (∃ a b c : ℕ, 1 < a ∧ 1 < b ∧ 1 < c ∧ a*b*c = k) := by
  obtain ⟨p,hp,t,ht⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  have ht1 : 2 ≤ t := by
    by_contra! h
    interval_cases t
    · simp at ht; omega
    simp at ht
    exact hc (ht.symm ▸ hp)
  by_cases ht' : t.Prime
  · left
    rcases le_total p t with h|h
    · exact ⟨p,t,hp,ht',h,ht.symm⟩
    exact ⟨t,p,ht',hp,h,by rw [Nat.mul_comm,← ht]⟩
  obtain ⟨a,b,ha,hb,hab⟩ := (Nat.not_prime_iff_exists_mul_eq ht1).mp ht'
  have hl : 1 < a := by
    by_contra! h
    have := Nat.mul_le_mul_right b h
    omega
  have hr : 1 < b := by
    by_contra! h
    have := Nat.mul_le_mul_left a h
    omega
  exact Or.inr ⟨a,b,p,hl,hr,hp.one_lt,by rw [hab,Nat.mul_comm,← ht]⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a307512_R1.H2 := by
  intro primes pairs many n k he np least
  obtain ⟨hab,hm⟩ := least.1
  have hn2 : 2 ≤ n := by
    by_contra! h
    interval_cases n
    · simp [Nat.ModEq] at hm
      have := Nat.lt_two_pow_self (n := k-1)
      simp at hab
      omega
    exact np 0 (by decide)
  by_cases hl : n ≤ 128
  · exact checked_range hn2 he np hl least
  have hn : 128 < n := by omega
  obtain ⟨r,hr,hr1,hr2,hr3⟩ := primes n hn he np
  have hle : k ≤ r := least.2 ⟨hr1,prime_first n r hn2 hr1 hr hr3⟩
  obtain ⟨hdiv,hc,hf⟩ := (product_test n k hn2 hab).mp hm
  have hk : 2 ≤ k := Nat.one_le_two_pow.trans_lt hab
  let d := k - 2^n
  have eq : k = 2^n+d := (Nat.add_sub_of_le hab.le).symm
  have small : d ≤ n^3 := by omega
  have hd : 2 ≤ d := by
    by_contra! h
    have h' : k-1 = 2^n := by omega
    rw [h'] at hdiv
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
    exact np j hj
  have odd : Odd d := by
    have h1 := Nat.mod_eq_zero_of_dvd (he.two_dvd.trans hdiv)
    have h2 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : n ≠ 0))
    rw [Nat.odd_iff]
    omega
  by_contra comp
  rcases decompose hk comp with ⟨p,q,hp,hq,hpq,hprod⟩|h3
  · rcases hpq.eq_or_lt with h|h
    · subst q
      exact not_square hn he (by omega : 0 < d) small (hprod.trans eq)
    exact semiprime_case pairs hn he np hd odd small hp hq h (hprod.trans eq)
      (by rwa [hprod]) (by rwa [hprod]) (by rwa [hprod])
  exact three_case many hn he np hd odd small eq hdiv hc hf h3

end OMA.R_oeis_a307512_R1_H2_R2
