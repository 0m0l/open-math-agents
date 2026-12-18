import OMAReductions.R_mo_141953_R1

/-!
# Isolate the first root and the last odd-prime lift

BHZ's question is https://mathoverflow.net/questions/141953, formalized by
@jacklarmer. We use the two reciprocal-square lemmas of the parent R1 by
@UlteriorAI (including its credit to Johan Commelin for Vieta descent).

Write t for the least index with p dividing r^(2t)+1, and e for the
multiplicity of r in p²+1. We show b/t is odd, 4t divides p-1 and
0 < e < t. For every 2^n dividing t, r^e is 1 mod 4·2^n, ruling out
all powers of two t if r is 5 mod 8. The threshold e<t uses only the
augmented plus support and includes the exceptional reciprocal pair 13,5.

The first-root case asks for a prime missed by the partner. Otherwise
pass to the final odd-prime lift z to z^k. Applying the same second-order
geometric identity to z, -z and -z² gives three distinct fresh primes
congruent to 1 mod k; the remaining task is to force an unmatched one.
This is a reduction of R1.H1, not a proof that no pair exists.
-/

namespace OMA.R_mo_141953_R1_H1_R1

/-- At the first root, the primes above it cannot cover both the lower
minus support and the odd cofactor d left after stripping r. -/
def H1 : Prop :=
  ∀ p r t e d : Nat, p.Prime → r.Prime → p % 4 = 1 → r % 4 = 1 →
    1 < t → 4 * t ∣ p - 1 → 0 < e → e < t → p ^ 2 + 1 = 2 * (r ^ e * d) → ¬ r ∣ d →
    (∀ n : Nat, 2 ^ n ∣ t → 4 * 2 ^ n ∣ r ^ e - 1) → (r % 8 = 5 → ∀ n : Nat, t ≠ 2 ^ n) →
    p ∣ (r ^ t) ^ 2 + 1 → (∀ i : Nat, p ∣ (r ^ i) ^ 2 + 1 → t ≤ i) →
    let z := r ^ t
    (∀ a : Nat, a.Prime → a ∣ z ^ 2 - 1 → a ∣ p ^ 2 - 1) →
    (∀ a : Nat, a.Prime → a ∣ z ^ 2 + 1 → a = p ∨ a ∣ p ^ 2 + 1) →
    ∃ a : Nat, a.Prime ∧ ((a ∣ p ^ 2 - 1 ∧ ¬ a ∣ z ^ 2 - 1) ∨ (a ∣ d ∧ ¬ a ∣ z ^ 2 + 1))

/-- At an odd-prime lift, three distinct new factors enter. When they
fit the seed and the lift covers the seed, another new factor must not fit. -/
def H2 : Prop :=
  ∀ p r t e d s k : Nat, p.Prime → r.Prime → p % 4 = 1 → r % 4 = 1 →
    1 < t → 4 * t ∣ p - 1 → 0 < e → e < t → p ^ 2 + 1 = 2 * (r ^ e * d) → ¬ r ∣ d →
    (∀ n : Nat, 2 ^ n ∣ t → 4 * 2 ^ n ∣ r ^ e - 1) → (r % 8 = 5 → ∀ n : Nat, t ≠ 2 ^ n) →
    p ∣ (r ^ t) ^ 2 + 1 → (∀ i : Nat, p ∣ (r ^ i) ^ 2 + 1 → t ≤ i) →
    (∃ j : Nat, j % 2 = 1 ∧ s = t * j) → k.Prime → 2 < k →
    let z := r ^ s
    let y := z ^ k
    (∀ a : Nat, a.Prime → a ∣ z ^ 2 - 1 → a ∣ p ^ 2 - 1) →
    (∀ a : Nat, a.Prime → a ∣ z ^ 2 + 1 → a = p ∨ a ∣ p ^ 2 + 1) →
    (∀ a : Nat, a.Prime → a ∣ p ^ 2 - 1 → a ∣ y ^ 2 - 1) →
    (∀ a : Nat, a.Prime → a ∣ d → a ∣ y ^ 2 + 1) →
    (∃ u w v : Nat, u.Prime ∧ w.Prime ∧ v.Prime ∧ u ≠ w ∧ u ≠ v ∧ w ≠ v ∧
      k ∣ u - 1 ∧ k ∣ w - 1 ∧ k ∣ v - 1 ∧ u ∣ p ^ 2 - 1 ∧ w ∣ p ^ 2 - 1 ∧ v ∣ d ∧
      u ∣ y - 1 ∧ w ∣ y + 1 ∧ v ∣ y ^ 2 + 1 ∧ ¬ u ∣ z ^ 2 - 1 ∧ ¬ w ∣ z ^ 2 - 1 ∧ ¬ v ∣ z ^ 2 + 1) →
    ∃ a : Nat, a.Prime ∧ ((a ∣ y ^ 2 - 1 ∧ ¬ a ∣ z ^ 2 - 1 ∧ ¬ a ∣ p ^ 2 - 1) ∨
      (a ∣ y ^ 2 + 1 ∧ ¬ a ∣ z ^ 2 + 1 ∧ ¬ a ∣ p ^ 2 + 1))

theorem minimal {F : Nat → Prop} (m : Nat) (fm : F m) :
    ∃ r : Nat, r ≤ m ∧ F r ∧ ∀ k, F k → r ≤ k := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : ∀ k, F k → m ≤ k
    · exact ⟨m,Nat.le_refl _,fm,h⟩
    · apply Classical.byContradiction
      intro no
      apply h
      intro k fk
      by_cases rel : m ≤ k
      · exact rel
      obtain ⟨r,e,f,g⟩ := ih k (by omega) fk
      exact (no ⟨r,by omega,f,g⟩).elim

theorem oneMod {r : Nat} (hr : r % 4 = 1) (t : Nat) : r ^ t % 4 = 1 := by
  rw [Nat.pow_mod,hr,Nat.one_pow]

theorem squareOrder {p r t : Nat} (rpos : 0 < r) (t0 : 0 < t) (seed : p ∣ (r ^ t) ^ 2 + 1)
    (first : ∀ j : Nat, p ∣ (r ^ j) ^ 2 + 1 → t ≤ j) (b : Nat) (test : p ∣ (r ^ b) ^ 2 + 1) :
    ∃ k : Nat, k % 2 = 1 ∧ b = t * k := by
  have back (a c : Nat) (s : p ∣ (r ^ a) ^ 2 + 1) (l : p ∣ (r ^ (a + c)) ^ 2 + 1) :
      p ∣ (r ^ c) ^ 2 - 1 := by
    have v := Nat.dvd_sub (Nat.dvd_mul_right_of_dvd s ((r ^ c) ^ 2)) l
    rw [Nat.pow_add,Nat.mul_pow,Nat.add_mul,Nat.one_mul,Nat.add_sub_add_left] at v
    exact v
  have forward (a c : Nat) (s : p ∣ (r ^ a) ^ 2 - 1)
      (l : p ∣ (r ^ (a + c)) ^ 2 + 1) : p ∣ (r ^ c) ^ 2 + 1 := by
    have h : 1 ≤ (r ^ a) ^ 2 := Nat.pow_pos (Nat.pow_pos rpos)
    have u := Nat.dvd_mul_right_of_dvd s ((r ^ c) ^ 2)
    rw [Nat.pow_add,Nat.mul_pow,show (r ^ a) ^ 2 * (r ^ c) ^ 2 + 1 = ((r ^ a) ^ 2 - 1) * (r ^ c) ^ 2 + ((r ^ c) ^ 2 + 1) by
      rw [←Nat.add_assoc,←Nat.succ_mul,show Nat.succ ((r ^ a) ^ 2 - 1) = (r ^ a) ^ 2 by omega]] at l
    exact (Nat.dvd_add_right u).mp l
  have f : p ∣ (r ^ (t + t)) ^ 2 - 1 := by
    rw [Nat.pow_add,Nat.mul_pow]
    have w : 1 ≤ (r ^ t) ^ 2 := Nat.pow_pos (Nat.pow_pos rpos)
    have e := Nat.dvd_mul_right_of_dvd seed ((r ^ t) ^ 2 - 1)
    rw [Nat.mul_sub,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.add_comm,
      Nat.add_sub_add_left] at e
    exact e
  induction b using Nat.strongRecOn with
  | ind b ih =>
    have tb := first b test
    by_cases z : b = t
    · exact ⟨1,rfl,by rw [Nat.mul_one,z]⟩
    have t2 : t + t ≤ b := by
      by_cases h : t + t ≤ b
      · exact h
      have g := back t (b - t) seed (by rw [Nat.add_sub_of_le tb];exact test)
      have u := first (t - (b - t)) (forward (b - t) _ g (by rw [Nat.add_sub_of_le (by omega)];exact seed))
      omega
    obtain ⟨k,odd,rel⟩ := ih (b - (t + t)) (by omega)
      (forward (t + t) _ f (by rw [Nat.add_sub_of_le t2];exact test))
    exact ⟨k + 2,by omega,by rw [Nat.mul_add,Nat.mul_two];omega⟩

theorem geom2 (x : Int) (n : Nat) :
    ∃ u v : Int, x ^ n - 1 = (x - 1) * u ∧ 2 * u = 2 * n + (n:Int) * (n - 1) * (x - 1) + (x - 1) * (x - 1) * v := by
  induction n with
  | zero => exact ⟨0,0,by rw [Int.pow_zero];grind only⟩
  | succ n ih =>
    obtain ⟨u,v,h,g⟩ := ih
    refine ⟨x * u + 1,x * v + n * (n - 1),?_⟩
    rw [Int.pow_succ,Int.natCast_succ]
    constructor <;> grind only

theorem oddDiv (z : Nat) {l : Nat} (o : l % 2 = 1) :
    z + 1 ∣ z ^ l + 1 := by
  obtain ⟨u,v,hu,_⟩ := geom2 (-(z:Int)) l
  rw [Int.neg_pow,o,Int.pow_one,Int.neg_one_mul] at hu
  apply Int.natCast_dvd_natCast.mp
  rw [Int.natCast_add,Int.natCast_add,Int.natCast_pow]
  exact ⟨u,by grind only⟩

theorem divMul {p : Nat} {a b : Int} (h : p.Prime) (d : (p:Int) ∣ a * b) :
    (p:Int) ∣ a ∨ (p:Int) ∣ b := by
  have e := Int.natAbs_dvd_natAbs.mpr d
  rw [Int.natAbs_mul] at e
  exact (h.dvd_mul.mp e).imp Int.natAbs_dvd_natAbs.mp Int.natAbs_dvd_natAbs.mp

theorem newPrime {x : Int} {k : Nat} (kp : k.Prime) (big : 2 < k)
    (odd : k % 2 = 1) (xo : 2 ∣ x - 1)
    (grow : (x - 1).natAbs * k < (x ^ k - 1).natAbs) :
    ∃ w : Nat, w.Prime ∧ 2 < w ∧ (w:Int) ∣ x ^ k - 1 ∧ ¬ (w:Int) ∣ x - 1 := by
  obtain ⟨u,v,e,f⟩ := geom2 x k
  rw [e,Int.natAbs_mul] at grow
  have ku : k < u.natAbs := by
    by_cases h : k < u.natAbs
    · exact h
    have := Nat.mul_le_mul_left (x - 1).natAbs (show u.natAbs ≤ k by omega)
    omega
  have oddU : ¬ (2:Int) ∣ u := by
    rintro ⟨z,r⟩
    obtain ⟨t,w⟩ := xo
    have d : (2:Int) ∣ (k:Int) := by
      obtain ⟨s,hs⟩ : (2:Int) ∣ (k:Int) - 1 := ⟨k / 2,by omega⟩
      refine ⟨z - k * s * t - t * t * v,?_⟩
      apply Int.eq_of_mul_eq_mul_left (by decide : (2:Int) ≠ 0)
      rw [r,hs,w] at f
      clear e grow
      grind only
    omega
  have fresh (p : Nat) (hp : p.Prime) (du : p ∣ u.natAbs) (ne : p ≠ k) :
      ¬ (p:Int) ∣ x - 1 := by
    intro h
    have dp : (p:Int) ∣ u := Int.natAbs_dvd_natAbs.mp du
    have dw := Int.dvd_sub (Int.dvd_mul_of_dvd_right (b := 2) dp)
      (Int.dvd_add (Int.dvd_mul_of_dvd_right (b := (k:Int) * (k - 1)) h)
         (Int.dvd_mul_of_dvd_left (c := v) (Int.dvd_mul_of_dvd_left (c := x - 1) h)))
    rw [f,show 2 * (k:Int) + k * (k - 1) * (x - 1) + (x - 1) * (x - 1) * v =
      2 * (k:Int) + (k * (k - 1) * (x - 1) + (x - 1) * (x - 1) * v) by grind only,Int.add_sub_cancel] at dw
    have p2 : p ≠ 2 := by intro q;subst p;exact oddU dp
    rcases divMul hp dw with z|z
    · have := Int.le_of_dvd (by decide) z
      have := hp.one_lt
      omega
    · have := kp.eq_one_or_self_of_dvd p (Int.natCast_dvd_natCast.mp z)
      have := hp.one_lt
      omega
  have atLeast : ∃ p : Nat, p.Prime ∧ p ∣ u.natAbs ∧ ¬ (p:Int) ∣ x - 1 := by
    apply Classical.byContradiction
    intro no
    have pick (p : Nat) (hp : p.Prime) (d : p ∣ u.natAbs) : p = k := by
      by_cases z : p = k
      · exact z
      · exact (no ⟨p,hp,d,fresh p hp d z⟩).elim
    obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd (show u.natAbs ≠ 1 by omega)
    have ep := pick p hp h
    subst p
    have hk : (k:Int) ∣ x - 1 := Classical.byContradiction fun z => no ⟨k,kp,h,z⟩
    have kk : k * k ∣ u.natAbs := by
      obtain ⟨b,eb⟩ := h
      have b1 : b ≠ 1 := by intro j;rw [j,Nat.mul_one] at eb;omega
      obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd b1
      have eq := pick q hq (by rw [eb];exact Nat.dvd_mul_left_of_dvd d _)
      rw [eq] at d
      rw [eb]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) d
    have kk' : (k:Int) * k ∣ u := by
      apply Int.natAbs_dvd_natAbs.mp
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact kk
    obtain ⟨z,hz⟩ := kk'
    obtain ⟨t,ht⟩ := hk
    have dk : (k:Int) ∣ 2 := by
      refine ⟨2 * z - ((k:Int) - 1) * t - t * t * v,?_⟩
      apply Int.eq_of_mul_eq_mul_left (show (k:Int) ≠ 0 by omega)
      rw [hz,ht] at f
      clear grow e pick no
      grind only
    have := Int.le_of_dvd (by decide) dk
    omega
  obtain ⟨p,hp,dp,nx⟩ := atLeast
  have w : (p:Int) ∣ u := Int.natAbs_dvd_natAbs.mp dp
  have p2 : p ≠ 2 := by intro g;subst p;exact oddU w
  have := hp.one_lt
  rw [e]
  exact ⟨p,hp,by omega,Int.dvd_mul_of_dvd_right w,nx⟩

theorem price (z k : Nat) (hz : 5 ≤ z) (hk : 2 ≤ k) : (z + 1) * k + 1 < z ^ k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero =>
    rw [Nat.add_zero,Nat.pow_two]
    have h := Nat.mul_le_mul_right z hz
    rw [Nat.mul_comm 5] at h
    omega
  | succ j ih =>
    have a := Nat.le_self_pow (n := 2 + j) (by omega) z
    have h := Nat.mul_le_mul_left (z ^ (2 + j)) hz
    have := ih (by omega)
    rw [Nat.add_succ 2 j,Nat.pow_succ,Nat.mul_succ]
    omega

theorem newMinus (z k : Nat) (hz : 5 ≤ z) (h4 : z % 4 = 1)
    (kp : k.Prime) (big : 2 < k) (odd : k % 2 = 1) :
    ∃ w : Nat, w.Prime ∧ 2 < w ∧ w ∣ z ^ k - 1 ∧ ¬ w ∣ z - 1 := by
  have h : ((z:Int) - 1).natAbs * k < ((z:Int) ^ k - 1).natAbs := by
    have t := Nat.mul_le_mul_right k (show ((z:Int) - 1).natAbs ≤ z + 1 by omega)
    have := price z k hz (by omega)
    rw [←Int.natCast_pow]
    omega
  obtain ⟨w,hw,g,a,b⟩ := newPrime kp big odd (by omega) h
  rw [←Int.natCast_pow] at a
  have z1 := Nat.pow_pos (n := k) (show 0 < z by omega)
  rw [←Int.natCast_one,←Int.natCast_sub (show 1 ≤ z ^ k by omega)] at a
  rw [←Int.natCast_one,←Int.natCast_sub (show 1 ≤ z by omega)] at b
  exact ⟨w,hw,g,Int.natCast_dvd_natCast.mp a,fun dv => b (Int.natCast_dvd_natCast.mpr dv)⟩

theorem newPlus (z k : Nat) (hz : 5 ≤ z) (h4 : z % 4 = 1)
    (kp : k.Prime) (big : 2 < k) (odd : k % 2 = 1) :
    ∃ w : Nat, w.Prime ∧ 2 < w ∧ w ∣ z ^ k + 1 ∧ ¬ w ∣ z + 1 := by
  have h : (-(z:Int) - 1).natAbs * k < ((-(z:Int)) ^ k - 1).natAbs := by
    have := price z k hz (by omega)
    rw [Int.neg_pow,odd,Int.pow_one,Int.neg_one_mul,←Int.natCast_pow,
      show (-(z:Int) - 1).natAbs = z + 1 by omega]
    omega
  obtain ⟨w,hw,g,a,b⟩ := newPrime kp big odd (by omega) h
  rw [Int.neg_pow,odd,Int.pow_one,Int.neg_one_mul,←Int.natCast_pow,
    show -((z ^ k:Nat):Int) - 1 = -((z ^ k + 1:Nat):Int) by omega,Int.dvd_neg] at a
  rw [show -(z:Int) - 1 = -((z + 1:Nat):Int) by omega,Int.dvd_neg] at b
  exact ⟨w,hw,g,Int.natCast_dvd_natCast.mp a,fun dv => b (Int.natCast_dvd_natCast.mpr dv)⟩

theorem coprimePM {u z : Nat} (hu : 2 < u) (hz : 0 < z)
    (left : u ∣ z - 1) (right : u ∣ z + 1) : False := by
  have d := Nat.dvd_sub right left
  rw [show z + 1 - (z - 1) = 2 by omega] at d
  exact (Nat.not_le_of_lt hu) (Nat.le_of_dvd (by decide) d)

theorem factorSq {z u : Nat} (p : u.Prime) :
    u ∣ z ^ 2 - 1 ↔ u ∣ z - 1 ∨ u ∣ z + 1 := by
  have e : z ^ 2 - 1 = (z - 1) * (z + 1) := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.pow_two]
    omega
  rw [e,p.dvd_mul]

theorem subDiv (z k : Nat) (hz : 1 ≤ z) : z - 1 ∣ z ^ k - 1 := by
  obtain ⟨u,v,hu,_⟩ := geom2 z k
  apply Int.natCast_dvd_natCast.mp
  rw [Int.natCast_sub hz,Int.natCast_sub (Nat.pow_pos hz),Int.natCast_pow]
  exact ⟨u,hu⟩

theorem triple {z k : Nat} (hz : 5 ≤ z) (h4 : z % 4 = 1)
    (kp : k.Prime) (big : 2 < k) (odd : k % 2 = 1) :
    ∃ u w v : Nat, u.Prime ∧ w.Prime ∧ v.Prime ∧ u ≠ w ∧ u ≠ v ∧ w ≠ v ∧
      2 < u ∧ 2 < w ∧ 2 < v ∧ u ∣ z ^ k - 1 ∧ w ∣ z ^ k + 1 ∧ v ∣ (z ^ k) ^ 2 + 1 ∧
      ¬ u ∣ z ^ 2 - 1 ∧ ¬ w ∣ z ^ 2 - 1 ∧ ¬ v ∣ z ^ 2 + 1 := by
  obtain ⟨u,pu,gu,du,nu⟩ := newMinus z k hz h4 kp big odd
  obtain ⟨w,pw,gw,dw,nw⟩ := newPlus z k hz h4 kp big odd
  obtain ⟨v,pv,gv,dv,nv⟩ := newPlus (z ^ 2) k
    (by have := Nat.le_self_pow (n := 2) (by decide) z;omega) (oneMod h4 _) kp big odd
  rw [←Nat.pow_mul,Nat.mul_comm 2,Nat.pow_mul] at dv
  have y0 : 0 < z ^ k := Nat.pow_pos (by omega)
  have f {a : Nat} (pa : a.Prime) (ga : 2 < a) (t : a ∣ z ^ k - 1 ∨ a ∣ z ^ k + 1) : a ≠ v :=
    fun h => coprimePM ga (Nat.pow_pos y0) ((factorSq pa).mpr t) (by rw [h];exact dv)
  have z0 : 1 ≤ z := by omega
  refine ⟨u,w,v,pu,pw,pv,fun e => coprimePM gu y0 du (by rw [e];exact dw),
    f pu gu (.inl du),f pw gw (.inr dw),gu,gw,gv,du,dw,dv,?_,?_,nv⟩
  · intro d
    have t := ((factorSq pu).mp d).resolve_left nu
    exact coprimePM gu y0 du (Nat.dvd_trans t (oddDiv z odd))
  · intro d
    have t := ((factorSq pw).mp d).resolve_right nw
    exact coprimePM gw y0 (Nat.dvd_trans t (subDiv z k z0)) dw

/-- A putative partner y also obstructs mutual divisibility one level down.
The two reciprocal-square lemmas are from the parent reduction. -/
theorem threshold {p r z j : Nat} (hp : p.Prime) (hp4 : p % 4 = 1)
    (rz : r ∣ z) (z5 : 5 ≤ z) (z4 : z % 4 = 1) (odd : j % 2 = 1) (seed : p ∣ z ^ 2 + 1)
    (cover : ∀ a : Nat, a.Prime → a ∣ (z ^ j) ^ 2 + 1 → a = p ∨ a ∣ p ^ 2 + 1)
    (rev : ∀ a : Nat, a.Prime → a ∣ p ^ 2 + 1 → a = r ∨ a ∣ (z ^ j) ^ 2 + 1) :
    ¬ z ∣ p ^ 2 + 1 := by
  intro inv
  have eq := OMA.R_mo_141953_R1.reciprocal_square_equation seed inv
  have pg : 5 ≤ p := by have := hp.one_lt; omega
  obtain ⟨h,ph⟩ := seed
  have add : p + h = 3 * z := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [Nat.mul_add,←ph,←Nat.pow_two,←Nat.add_assoc,eq,Nat.mul_left_comm]
    exact Nat.mul_assoc _ _ _
  have h2 : h = 2 := by
    by_cases e : h = 2
    · exact e
    obtain ⟨a,ha,d⟩ := Nat.exists_prime_and_dvd (show h / 2 ≠ 1 by omega)
    have n2 : a ≠ 2 := by intro t;subst a;omega
    have ah : a ∣ h := by
      rw [show h = 2 * (h / 2) by omega]
      exact Nat.dvd_mul_left_of_dvd d _
    have az : a ∣ z ^ 2 + 1 := by rw [ph];exact Nat.dvd_mul_left_of_dvd ah _
    have ay := Nat.dvd_trans az (oddDiv (z ^ 2) odd)
    rw [←Nat.pow_mul,Nat.mul_comm 2,Nat.pow_mul] at ay
    rcases cover a ha ay with rfl|dt
    · have dz : a ∣ 3 * z := by rw [←add];exact Nat.dvd_add (Nat.dvd_refl _) ah
      rcases ha.dvd_mul.mp dz with d3|dz
      · have := Nat.le_of_dvd (by decide) d3
        omega
      · have d1 := (Nat.dvd_add_right (show a ∣ z ^ 2 by
          rw [Nat.pow_two];exact Nat.dvd_mul_right_of_dvd dz _)).mp az
        have := Nat.le_of_dvd (by decide) d1
        omega
    · exact (n2 (OMA.R_mo_141953_R1.eq_two_of_dvd_reciprocal_squares_add_one ha eq dt az)).elim
  subst h
  have z_eq : z = 5 := by
    by_cases h6 : 6 ≤ z
    · have := Nat.mul_le_mul_left z h6
      rw [Nat.pow_two] at ph
      omega
    omega
  have p_eq : p = 13 := by omega
  subst z p
  have pp : Nat.Prime 17 := by
    have hw : ∀ i : Fin 18, i.val ∣ 17 → i.val = 1 ∨ i.val = 17 := by decide
    apply Nat.prime_def.mpr
    refine ⟨by decide,?_⟩
    intro i d
    exact hw ⟨i,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) d)⟩ d
  have r5 := Nat.le_of_dvd (by decide) rz
  have dy := (rev 17 pp (by decide)).resolve_left (by omega)
  have f := Nat.dvd_trans (show 17 ∣ 5 ^ 8 + 1 by decide) (oddDiv (5 ^ 8) odd)
  rw [←Nat.pow_mul,Nat.mul_comm 8,Nat.pow_mul,
      show 8 = 2 * 2 * 2 by decide,Nat.pow_mul,Nat.pow_mul] at f
  have du := (factorSq pp).mpr (.inr dy)
  have dv := (factorSq pp).mpr (.inl du)
  exact coprimePM (by decide) (Nat.pow_pos (Nat.pow_pos (Nat.pow_pos (Nat.pow_pos (by decide))))) dv f

theorem eqSub {a b p : Nat} (h : b ≤ a) : a % p = b % p ↔ p ∣ a - b := by
  rw [←Int.natCast_dvd_natCast,Int.natCast_sub h,Int.dvd_iff_emod_eq_zero,
    ←Int.emod_eq_emod_iff_emod_sub_eq_zero,←Int.natCast_emod,←Int.natCast_emod,
    Int.natCast_inj]


theorem fermat36 {p x : Nat} (hp : p.Prime) (nx : ¬ p ∣ x) :
    x ^ (p - 1) % p = 1 := by
  have co : x.Coprime p := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right x p) with t|t
    · exact t
    · exact (nx (t ▸ Nat.gcd_dvd_left x p)).elim
  have t := Nat.pow_totient_mod_eq_one hp.one_lt co
  rw [Nat.totient_prime hp] at t
  exact t

theorem fermatSub {p x : Nat} (hp : p.Prime) (nx : ¬ p ∣ x) (xp : 1 ≤ x) :
    p ∣ x ^ (p - 1) - 1 := by
  apply (eqSub (Nat.pow_pos xp)).mp
  rw [fermat36 hp nx,Nat.mod_eq_of_lt hp.one_lt]

theorem rootTwo {x p j m : Nat} (xp : 1 ≤ x) (pg : 2 < p)
    (a : p ∣ x ^ (2 ^ j) + 1) (b : p ∣ x ^ m - 1) : 2 * 2 ^ j ∣ m := by
  have evenTest {d y h : Nat} (yp : 1 ≤ y)
      (f : p ∣ y ^ d + 1) (g : p ∣ y ^ h - 1) : 2 ∣ h := by
    by_cases u : 2 ∣ h
    · exact u
    have plus := Nat.dvd_trans f (oddDiv (y ^ d) (show h % 2 = 1 by omega))
    rw [←Nat.pow_mul,Nat.mul_comm d,Nat.pow_mul] at plus
    exact (coprimePM pg (Nat.pow_pos (Nat.pow_pos yp))
      (Nat.dvd_trans g (subDiv (y ^ h) d (Nat.pow_pos yp))) plus).elim
  induction j generalizing x m with
  | zero => rw [Nat.pow_zero,Nat.mul_one];exact evenTest xp a b
  | succ j ih =>
    obtain ⟨k,rfl⟩ := evenTest xp a b
    rw [Nat.pow_succ,Nat.mul_comm (2 ^ j),Nat.pow_mul] at a
    rw [Nat.pow_mul] at b
    rw [Nat.pow_succ,show 2 * (2 ^ j * 2) = 2 * (2 * 2 ^ j) by grind only]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) (ih (Nat.pow_pos xp) a b)

theorem dyad {p r b n : Nat} (hp : p.Prime) (pg : 2 < p) (rp : 1 ≤ r)
    (dv : p ∣ (r ^ b) ^ 2 + 1) (db : 2 ^ n ∣ b) : 4 * 2 ^ n ∣ p - 1 := by
  obtain ⟨a,rfl⟩ := db
  rw [Nat.mul_comm (2 ^ n),Nat.pow_mul,←Nat.pow_mul (r ^ a),←Nat.pow_succ] at dv
  have nr : ¬ p ∣ r ^ a := by
    intro d
    have w := Nat.dvd_trans d (show r ^ a ∣ (r ^ a) ^ (2 ^ (n + 1)) by
      have h := Nat.pow_pos (n := n + 1) (by decide : 0 < 2)
      simpa only [Nat.pow_one] using Nat.pow_dvd_pow (r ^ a) (show 1 ≤ 2 ^ (n + 1) by omega))
    have := Nat.le_of_dvd (by decide) ((Nat.dvd_add_right w).mp dv)
    omega
  have u := rootTwo (Nat.pow_pos rp) pg dv (fermatSub hp nr (Nat.pow_pos rp))
  rw [Nat.pow_succ,show 2 * (2 ^ n * 2) = 4 * 2 ^ n by grind only] at u
  exact u

/-- Least exponent for the square-plus condition divides a quarter period. -/
theorem leastDiv {p r t : Nat} (hp : p.Prime) (rp : 0 < r) (p4 : p % 4 = 1) (t0 : 0 < t)
    (seed : p ∣ (r ^ t) ^ 2 + 1) (first : ∀ j : Nat, p ∣ (r ^ j) ^ 2 + 1 → t ≤ j) :
    4 * t ∣ p - 1 := by
  have nr : ¬ p ∣ r := by
    intro z
    have e := Nat.pow_dvd_pow r (show 1 ≤ t by omega)
    rw [Nat.pow_one] at e
    have q := Nat.dvd_mul_right_of_dvd (Nat.dvd_trans z e) (r ^ t)
    rw [←Nat.pow_two] at q
    have := Nat.le_of_dvd (by decide) ((Nat.dvd_add_right q).mp seed)
    have := hp.one_lt
    omega
  let a := (p - 1) / 4
  have g : (r ^ (2 * a)) ^ 2 = r ^ (p - 1) := by rw [←Nat.pow_mul];unfold a;congr 1;omega
  have u := fermatSub hp nr rp
  rw [←g] at u
  have step : p ∣ (r ^ (t + 2 * a)) ^ 2 + 1 := by
    have v := Nat.dvd_add (Nat.dvd_mul_left_of_dvd u ((r ^ t) ^ 2)) seed
    have hm : (r ^ t) ^ 2 ≤ (r ^ t) ^ 2 * (r ^ (2 * a)) ^ 2 := by
      have := Nat.mul_le_mul_left ((r ^ t) ^ 2) (show 1 ≤ (r ^ (2 * a)) ^ 2 from Nat.pow_pos (Nat.pow_pos rp))
      rwa [Nat.mul_one] at this
    rw [Nat.pow_add,Nat.mul_pow]
    rw [Nat.mul_sub,Nat.mul_one] at v
    rwa [show (r ^ t) ^ 2 * (r ^ (2 * a)) ^ 2 - (r ^ t) ^ 2 + ((r ^ t) ^ 2 + 1) = (r ^ t) ^ 2 * (r ^ (2 * a)) ^ 2 + 1 by omega] at v
  obtain ⟨k,o,e⟩ := squareOrder rp t0 seed first _ step
  rw [show k = k / 2 * 2 + 1 by omega,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc] at e
  exact ⟨k / 2,by rw [Nat.mul_assoc];unfold a at e;omega⟩

theorem extract {r n : Nat} (hr : 1 < r) (hn : 0 < n) :
    ∃ e d : Nat, n = r ^ e * d ∧ ¬ r ∣ d := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases v : r ∣ n
    · obtain ⟨m,rfl⟩ := v
      have hm : 0 < m := by
        by_cases u : m = 0
        · rw [u,Nat.mul_zero] at hn
          omega
        omega
      obtain ⟨e,d,h,g⟩ := ih m
        (by have := Nat.mul_lt_mul_of_pos_right hr hm; rw [Nat.one_mul] at this;exact this) hm
      exact ⟨e + 1,d,by rw [h,Nat.pow_succ,Nat.mul_comm (r ^ e) r,Nat.mul_assoc],g⟩
    · exact ⟨0,n,by rw [Nat.pow_zero,Nat.one_mul],v⟩

theorem allFactorsOne (m d : Nat) (dp : 0 < d)
    (g : ∀ a : Nat, a.Prime → a ∣ d → m ∣ a - 1) : m ∣ d - 1 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases e : d = 1
    · rw [e]; exact Nat.dvd_zero _
    obtain ⟨a,pa,da⟩ := Nat.exists_prime_and_dvd e
    have ma := g a pa da
    obtain ⟨s,rfl⟩ := da
    have sp : 0 < s := by
      by_cases u : s = 0
      · rw [u,Nat.mul_zero] at dp
        omega
      omega
    have ds := ih s (by
      have := Nat.mul_lt_mul_of_pos_right pa.one_lt sp
      rw [Nat.one_mul] at this
      exact this) sp (fun i pi di => g i pi (Nat.dvd_mul_left_of_dvd di a))
    have u := Nat.dvd_add (Nat.dvd_mul_right_of_dvd ma s) ds
    rw [Nat.sub_mul,Nat.one_mul,show a * s - s + (s - 1) = a * s - 1 by
      have := Nat.mul_le_mul_right s (show 1 ≤ a by have := pa.one_lt;omega)
      rw [Nat.one_mul] at this
      omega] at u
    exact u

theorem restrictV {p r b t : Nat} (hp : p.Prime) (hr : r.Prime) (p4 : p % 4 = 1)
    (pg : 5 ≤ p) (rg : 5 ≤ r) (rp : r ∣ p ^ 2 + 1) (seed : p ∣ (r ^ b) ^ 2 + 1)
    (low : ¬ r ^ t ∣ p ^ 2 + 1)
    (rev : ∀ a : Nat, a.Prime → a ∣ p ^ 2 + 1 → a = r ∨ a ∣ (r ^ b) ^ 2 + 1) :
    ∃ e d : Nat, p ^ 2 + 1 = 2 * (r ^ e * d) ∧ ¬ r ∣ d ∧ 0 < e ∧ e < t ∧
      ∀ n : Nat, 2 ^ n ∣ b → 4 * 2 ^ n ∣ p - 1 ∧ 4 * 2 ^ n ∣ r ^ e - 1 := by
  have sq4 := oneMod p4 2
  obtain ⟨e,d,h,nd⟩ := extract hr.one_lt (show 0 < (p ^ 2 + 1) / 2 by omega)
  have eq : p ^ 2 + 1 = 2 * (r ^ e * d) := by omega
  have e0 : 0 < e := by
    by_cases z : e = 0
    · rw [eq,z,Nat.pow_zero,Nat.one_mul] at rp
      have := Nat.le_of_dvd (by decide) ((hr.dvd_mul.mp rp).resolve_right nd)
      omega
    omega
  have et : e < t := by
    by_cases bad : t ≤ e
    · apply False.elim;apply low
      rw [eq]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow r bad) _) _
    omega
  refine ⟨e,d,eq,nd,e0,et,?_⟩
  intro n nb
  have pm := dyad hp (by omega) hr.pos seed nb
  refine ⟨pm,?_⟩
  have dp : 0 < d := by
    by_cases z : d = 0
    · rw [z,Nat.mul_zero] at eq
      omega
    omega
  have dm : 4 * 2 ^ n ∣ d - 1 := by
    apply allFactorsOne _ _ dp
    intro a ha ad
    have da : a ∣ p ^ 2 + 1 := by
      rw [eq];exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd ad _) _
    have a2 : a ≠ 2 := by
      rintro rfl
      have := Nat.dvd_mul_left_of_dvd ad (r ^ e)
      omega
    have ar : a ≠ r := fun e => nd (e ▸ ad)
    exact dyad ha (by have := ha.one_lt;omega) hr.pos ((rev a ha da).resolve_left ar) nb
  have nm : 4 * 2 ^ n ∣ r ^ e * d - 1 := by
    have g := Nat.mul_dvd_mul (show 2 ∣ p + 1 by omega) pm
    rw [Nat.mul_sub,Nat.add_mul,Nat.mul_one,Nat.one_mul,←Nat.pow_two,
        show p ^ 2 + p - (p + 1) = 2 * (r ^ e * d - 1) by omega] at g
    exact Nat.dvd_of_mul_dvd_mul_left (by decide) g
  have u := Nat.dvd_sub nm (Nat.dvd_mul_left_of_dvd dm (r ^ e))
  rw [Nat.mul_sub,Nat.mul_one,show r ^ e * d - 1 - (r ^ e * d - r ^ e) = r ^ e - 1 by
    have := Nat.mul_le_mul_left (r ^ e) dp
    rw [Nat.mul_one] at this
    omega] at u
  exact u

theorem fiveEight {r e n : Nat} (r8 : r % 8 = 5) (h : 4 * 2 ^ n ∣ r ^ e - 1) :
    2 ^ n ∣ e := by
  induction n generalizing e with
  | zero => rw [Nat.pow_zero]; exact Nat.one_dvd _
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have e2 : 2 ∣ e := by
      by_cases u : 2 ∣ e
      · exact u
      have h8 := Nat.dvd_trans (show 8 ∣ 4 * (2 ^ n * 2) by
        exact ⟨2 ^ n,by grind only⟩) h
      have v : r ^ e % 8 = 5 := by
        have z : r ^ 2 % 8 = 1 := by rw [Nat.pow_mod,r8]
        rw [show e = e / 2 * 2 + 1 by omega,Nat.pow_succ,Nat.mul_comm (e / 2),Nat.pow_mul,Nat.mul_mod,
          Nat.pow_mod (r ^ 2),z,Nat.one_pow,r8]
      omega
    obtain ⟨k,rfl⟩ := e2
    have hp : 1 ≤ r ^ k := Nat.pow_pos (by omega)
    have h4 := oneMod (r := r) (by omega) k
    have t : r ^ k + 1 = 2 * ((r ^ k + 1) / 2) := by omega
    have expr : r ^ (2 * k) - 1 = (r ^ k - 1) * (r ^ k + 1) := by
      rw [Nat.mul_comm 2 k,Nat.pow_mul,Nat.pow_two,Nat.sub_mul,Nat.one_mul,Nat.mul_add,
        Nat.mul_one]
      omega
    rw [expr,t,←Nat.mul_assoc,show 4 * 2 ^ n * 2 = 2 * (4 * 2 ^ n) by grind only,
        show (r ^ k - 1) * (2 * ((r ^ k + 1) / 2)) = 2 * ((r ^ k - 1) * ((r ^ k + 1) / 2)) by grind only] at h
    have d := Nat.dvd_of_mul_dvd_mul_left (by decide) h
    have co : Nat.Coprime (4 * 2 ^ n) ((r ^ k + 1) / 2) := by
      have c : Nat.Coprime 2 ((r ^ k + 1) / 2) := by
        apply Nat.coprime_iff_gcd_eq_one.mpr
        rw [Nat.gcd_rec,show (r ^ k + 1) / 2 % 2 = 1 by omega]
        decide
      rw [show 4 * 2 ^ n = 2 ^ (2 + n) by rw [Nat.pow_add]]
      exact c.pow_left _
    rw [Nat.pow_succ,Nat.mul_comm (2 ^ n)]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) (ih (co.dvd_of_dvd_mul_right d))

theorem periodPrime {a x k : Nat} (ha : a.Prime) (hk : k.Prime) (xp : 1 ≤ x)
    (new : ¬ a ∣ x - 1) (old : a ∣ x ^ k - 1) : k ∣ a - 1 := by
  have nx : ¬ a ∣ x := by
    intro d
    have u := Nat.pow_dvd_pow x (show 1 ≤ k by have := hk.one_lt;omega)
    rw [Nat.pow_one] at u
    have := Nat.le_of_dvd (by decide)
      ((Nat.dvd_sub_iff_right (Nat.pow_pos xp) (Nat.dvd_trans d u)).mp old)
    have := ha.one_lt
    omega
  obtain ⟨i,_,⟨ip,di⟩,first⟩ := minimal (F := fun j => 0 < j ∧ a ∣ x ^ j - 1) k ⟨hk.pos,old⟩
  have period (n : Nat) (dn : a ∣ x ^ n - 1) : i ∣ n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases z : n = 0
      · rw [z];exact Nat.dvd_zero _
      have lb := first n ⟨by omega,dn⟩
      have yr : 1 ≤ x ^ (n - i) := Nat.pow_pos xp
      have g := Nat.dvd_mul_right_of_dvd di (x ^ (n - i))
      rw [Nat.sub_mul,←Nat.pow_add,Nat.add_sub_of_le lb,Nat.one_mul] at g
      have yx : x ^ (n - i) ≤ x ^ n := Nat.pow_le_pow_right xp (Nat.sub_le ..)
      have f := Nat.dvd_sub dn g
      rw [show x ^ n - 1 - (x ^ n - x ^ (n - i)) = x ^ (n - i) - 1 by omega] at f
      have j := Nat.dvd_add (Nat.dvd_refl i) (ih (n - i) (by omega) f)
      rwa [Nat.add_sub_of_le lb] at j
  rcases hk.eq_one_or_self_of_dvd i (period k old) with ei|ei
  · rw [ei,Nat.pow_one] at di
    exact (new di).elim
  · rw [←ei]; exact period _ (fermatSub ha nx xp)

theorem periodPlus {a x k : Nat} (ha : a.Prime) (hk : k.Prime) (ag : 2 < a)
    (xp : 1 ≤ x) (new : ¬ a ∣ x + 1) (old : a ∣ x ^ k + 1) : k ∣ a - 1 := by
  apply periodPrime (x := x ^ 2) ha hk (Nat.pow_pos xp)
  · intro d
    have dm := ((factorSq ha).mp d).resolve_right new
    have g := Nat.dvd_trans dm (subDiv x k xp)
    exact coprimePM ag (Nat.pow_pos xp) g old
  · rw [←Nat.pow_mul,Nat.mul_comm 2,Nat.pow_mul]
    exact (factorSq ha).mpr (.inr old)

theorem lifted (B : H2) {p r t e d s k : Nat} (hp : p.Prime) (hr : r.Prime)
    (p4 : p % 4 = 1) (r4 : r % 4 = 1) (t1 : 1 < t) (td : 4 * t ∣ p - 1)
    (eg : 0 < e) (et : e < t) (eq : p ^ 2 + 1 = 2 * (r ^ e * d)) (nd : ¬ r ∣ d)
    (modu : ∀ n : Nat, 2 ^ n ∣ t → 4 * 2 ^ n ∣ r ^ e - 1)
    (ban : r % 8 = 5 → ∀ n : Nat, t ≠ 2 ^ n)
    (root : p ∣ (r ^ t) ^ 2 + 1) (first : ∀ i : Nat, p ∣ (r ^ i) ^ 2 + 1 → t ≤ i)
    (step : ∃ j : Nat, j % 2 = 1 ∧ s = t * j) (kp : k.Prime) (kg : 2 < k) (ko : k % 2 = 1)
    (mn : ∀ a : Nat, a.Prime → a ∣ ((r ^ s) ^ k) ^ 2 - 1 → a ∣ p ^ 2 - 1)
    (pm : ∀ a : Nat, a.Prime → a ∣ ((r ^ s) ^ k) ^ 2 + 1 → a = p ∨ a ∣ p ^ 2 + 1)
    (nm : ∀ a : Nat, a.Prime → a ∣ p ^ 2 - 1 → a ∣ ((r ^ s) ^ k) ^ 2 - 1)
    (dp : ∀ a : Nat, a.Prime → a ∣ d → a ∣ ((r ^ s) ^ k) ^ 2 + 1) : False := by
  obtain ⟨j,jo,js⟩ := step
  let z := r ^ s
  have seed : p ∣ z ^ 2 + 1 := by
    have tower := Nat.dvd_trans root (oddDiv ((r ^ t) ^ 2) jo)
    rw [←Nat.pow_mul (r ^ t) 2 j,Nat.mul_comm 2 j,Nat.pow_mul (r ^ t) j 2,←Nat.pow_mul r t j,←js] at tower
    exact tower
  have s0 : 0 < s := by rw [js];exact Nat.mul_pos (by omega) (by omega)
  have z5 : 5 ≤ z := by
    have := Nat.le_self_pow (show s ≠ 0 by omega) r
    have := hr.one_lt
    unfold z
    omega
  have z0 : 1 ≤ z := by omega
  have sub := subDiv (z ^ 2) k (Nat.pow_pos z0)
  have add := oddDiv (z ^ 2) ko
  rw [←Nat.pow_mul z 2 k,Nat.mul_comm 2 k,Nat.pow_mul z k 2] at sub add
  obtain ⟨u,w,v,pu,pw,pv,uw,uv,wv,gu,gw,gv,du,dw,dv,nu,nw,nv⟩ :=
    triple z5 (oneMod r4 _) kp kg ko
  have vp : v ∣ p ^ 2 + 1 := (pm v pv dv).resolve_left (fun h => nv (h ▸ seed))
  have vd : v ∣ d := by
    rw [eq] at vp
    have n2 : ¬ v ∣ 2 := by intro h;have := Nat.le_of_dvd (by decide) h;omega
    have nr : ¬ v ∣ r ^ e := by
      intro h
      have vr := pv.dvd_of_dvd_pow h
      have zz : v ∣ z := by
        have := Nat.pow_dvd_pow r (show 1 ≤ s by omega)
        rw [Nat.pow_one] at this
        exact Nat.dvd_trans vr this
      have vzk : v ∣ z ^ k := Nat.dvd_trans zz (by
        have := Nat.pow_dvd_pow z (show 1 ≤ k by omega)
        rwa [Nat.pow_one] at this)
      have hq := Nat.dvd_mul_right_of_dvd vzk (z ^ k)
      rw [←Nat.pow_two] at hq
      have := Nat.le_of_dvd (by decide) ((Nat.dvd_add_right hq).mp dv)
      omega
    exact (pv.dvd_mul.mp ((pv.dvd_mul.mp vp).resolve_left n2)).resolve_left nr
  have ku := periodPrime pu kp z0 (fun h => nu ((factorSq pu).mpr (.inl h))) du
  have kw := periodPlus pw kp gw z0 (fun h => nw ((factorSq pw).mpr (.inr h))) dw
  have kv := periodPlus pv kp gv (Nat.pow_pos z0) nv
    (show v ∣ (z ^ 2) ^ k + 1 by rw [←Nat.pow_mul z 2 k,Nat.mul_comm 2 k,Nat.pow_mul z k 2];exact dv)
  obtain ⟨a,pa,diff⟩ := B p r t e d s k hp hr p4 r4 t1 td eg et eq nd modu ban
    root first ⟨j,jo,js⟩ kp kg
    (fun a h q => mn a h (Nat.dvd_trans q sub))
    (fun a h q => pm a h (Nat.dvd_trans q add)) nm dp
    ⟨u,w,v,pu,pw,pv,uw,uv,wv,ku,kw,kv,
      mn u pu ((factorSq pu).mpr (.inl du)),mn w pw ((factorSq pw).mpr (.inr dw)),
      vd,du,dw,dv,nu,nw,nv⟩
  rcases diff with ⟨h,_,n⟩ | ⟨h,g,n⟩
  · exact n (mn a pa h)
  · exact n ((pm a pa h).resolve_left (fun h => g (h ▸ seed)))

/-- The arithmetic obstruction does not need b to be given by the radical. -/
theorem exclude (A : H1) (B : H2) {p r b : Nat} (hp : p.Prime) (hr : r.Prime)
    (p4 : p % 4 = 1) (r4 : r % 4 = 1) (rp : r ∣ p ^ 2 + 1) (hit : p ∣ (r ^ b) ^ 2 + 1)
    (mn : ∀ a : Nat, a.Prime → a ∣ (r ^ b) ^ 2 - 1 → a ∣ p ^ 2 - 1)
    (pm : ∀ a : Nat, a.Prime → a ∣ (r ^ b) ^ 2 + 1 → a = p ∨ a ∣ p ^ 2 + 1)
    (nm : ∀ a : Nat, a.Prime → a ∣ p ^ 2 - 1 → a ∣ (r ^ b) ^ 2 - 1)
    (rev : ∀ a : Nat, a.Prime → a ∣ p ^ 2 + 1 → a = r ∨ a ∣ (r ^ b) ^ 2 + 1) : False := by
  have pg : 5 ≤ p := by have := hp.one_lt; omega
  have rg : 5 ≤ r := by have := hr.one_lt; omega
  obtain ⟨t,_,seed,first⟩ := minimal (F := fun i => p ∣ (r ^ i) ^ 2 + 1) b hit
  have tg : 0 < t := by
    by_cases t0 : t = 0
    · rw [t0,Nat.pow_zero,Nat.one_pow] at seed
      have := Nat.le_of_dvd (by decide) seed
      omega
    omega
  have td := leastDiv hp hr.pos p4 tg seed first
  obtain ⟨m,mo,bm⟩ := squareOrder hr.pos tg seed first b hit
  have low : ¬ r ^ t ∣ p ^ 2 + 1 := by
    have rz := Nat.pow_dvd_pow r (show 1 ≤ t by omega)
    rw [Nat.pow_one] at rz
    rw [bm,Nat.pow_mul] at pm rev
    exact threshold hp p4 rz
      (Nat.le_trans rg (Nat.le_self_pow (by omega) r)) (oneMod r4 _) mo seed pm rev
  obtain ⟨e,d,eq,nd,eg,et,sc⟩ := restrictV hp hr p4 pg rg rp hit low rev
  have modu (n : Nat) (h : 2 ^ n ∣ t) : 4 * 2 ^ n ∣ r ^ e - 1 :=
    (sc n (by rw [bm];exact Nat.dvd_mul_right_of_dvd h _)).2
  have ban (r8 : r % 8 = 5) (n : Nat) (t2 : t = 2 ^ n) : False := by
    have := Nat.le_of_dvd eg (fiveEight r8 (modu n (by rw [t2] <;> exact Nat.dvd_refl _)))
    omega
  have dp (a : Nat) (pa : a.Prime) (ad : a ∣ d) : a ∣ (r ^ b) ^ 2 + 1 := by
    have aux : a ∣ p ^ 2 + 1 := by
      rw [eq]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd ad _) _
    exact (rev a pa aux).resolve_left (fun h => nd (h ▸ ad))
  by_cases z : m = 1
  · rw [z,Nat.mul_one] at bm
    subst b
    obtain ⟨a,pa,x⟩ := A p r t e d hp hr p4 r4 (by omega) td eg et eq nd modu ban
      seed first mn pm
    rcases x with ⟨v,h⟩|⟨v,h⟩
    · exact h (nm a pa v)
    · exact h (dp a pa v)
  obtain ⟨k,kp,km⟩ := Nat.exists_prime_and_dvd z
  obtain ⟨j,jk⟩ := km
  rw [Nat.mul_comm k] at jk
  have both := mo
  rw [jk,Nat.mul_mod] at both
  have jo : j % 2 = 1 := by
    by_cases jz : j % 2 = 0
    · rw [jz,Nat.zero_mul] at both
      omega
    omega
  rw [jo,Nat.one_mul,Nat.mod_mod] at both
  rw [bm,jk,←Nat.mul_assoc,Nat.pow_mul r (t * j) k] at mn pm nm dp
  exact lifted B hp hr p4 r4 (by omega) td eg et eq nd modu ban seed first
    ⟨j,jo,rfl⟩ kp (by have := kp.one_lt;omega) both mn pm nm dp

theorem main : H1 → H2 → OMA.R_mo_141953_R1.H1 := by
  intro A B p r hp hr p4 r4 rp S b y bg hit _ _ minus plus
  have pp := hp.one_lt
  have yr : r ≤ y := Nat.le_self_pow (by omega) r
  have yg : 1 < y := Nat.lt_of_lt_of_le hr.one_lt yr
  have nzp : p ^ 2 - 1 ≠ 0 := by have := Nat.le_self_pow (n := 2) (by decide) p;omega
  have nzy : y ^ 2 - 1 ≠ 0 := by have := Nat.le_self_pow (n := 2) (by decide) y;omega
  have mm : (p ^ 2 - 1).primeFactors = (y ^ 2 - 1).primeFactors := minus
  apply exclude A B hp hr p4 r4 rp hit
  · intro a pa dy
    have m : a ∈ (y ^ 2 - 1).primeFactors := Nat.mem_primeFactors.mpr ⟨pa,dy,nzy⟩
    rw [←mm] at m
    exact Nat.dvd_of_mem_primeFactors m
  · intro a pa dy
    have m : a ∈ insert r (y ^ 2 + 1).primeFactors :=
      Finset.mem_insert.mpr (.inr (Nat.mem_primeFactors.mpr ⟨pa,dy,Nat.succ_ne_zero _⟩))
    rw [←plus] at m
    exact (Finset.mem_insert.mp m).imp id Nat.dvd_of_mem_primeFactors
  · intro a pa dp
    have m : a ∈ (p ^ 2 - 1).primeFactors := Nat.mem_primeFactors.mpr ⟨pa,dp,nzp⟩
    rw [mm] at m
    exact Nat.dvd_of_mem_primeFactors m
  · intro a pa dp
    have m : a ∈ insert p (p ^ 2 + 1).primeFactors :=
      Finset.mem_insert.mpr (.inr (Nat.mem_primeFactors.mpr ⟨pa,dp,Nat.succ_ne_zero _⟩))
    rw [plus] at m
    exact (Finset.mem_insert.mp m).imp id Nat.dvd_of_mem_primeFactors

end OMA.R_mo_141953_R1_H1_R1
