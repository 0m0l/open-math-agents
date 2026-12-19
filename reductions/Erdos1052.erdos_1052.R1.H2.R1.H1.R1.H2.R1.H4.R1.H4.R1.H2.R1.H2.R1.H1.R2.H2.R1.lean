import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H1.R2.H2
-- Credit: @UlteriorAI
-- Uses note #290940 (@thomasharvey94) for the context of the two-source question.
/-! The smallest dyadic factor of the repeated-prime component forces two
distinct ordinary primes. They occur in the factor itself or in one of its
first six successive shifts. At base 53 they occur in the factor itself.
The finite enumeration of the sixteen allowed bases is adapted from
@vidinsky's parallel reduction of the stripped-index bound. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R2_H2_R1

set_option maxHeartbeats 3000000 in
private theorem bases_of_family {z : ℕ} (hp : z.Prime) (hz : z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) :
    z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) := by
  rcases hz with hz | ⟨hlo, hhi, hnot⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    omega
  · have finite : ((Finset.range 823).filter (fun n : ℕ => 61 ≤ n ∧ n.Prime) \ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ)) ⊆ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) := by decide +kernel
    exact finite (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hhi, hlo, hp⟩, hnot⟩)

private theorem base_separation {z : ℕ} (hz : z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ)) :
    ∀ i : Fin 8, 0 < i.val → ¬ z ∣ 2^i.val - 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Each row gives a depth and a forbidden small prime. The last congruence
makes the certificate periodic under four more squarings. -/
private theorem windows {z : ℕ} (hz : z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ)) (r : Fin 4) :
    ∃ j l : ℕ, 2 ≤ j ∧ j ≤ 8 ∧ (z = 53 → j = 2) ∧ l.Prime ∧ l ≠ 2 ∧
      l ≠ z ∧ l ≤ 64 ∧ z^(2^(5+r.val)) % 2^j = 1 ∧
      (z^(2^(5+r.val)) % l + (2^j-1)) % l = 0 ∧
      (z^(2^(5+r.val)) % l)^16 % l = z^(2^(5+r.val)) % l := by
  let rows : List (ℕ × List (ℕ × ℕ)) := [
    (23, [(2,7), (7,13), (2,7), (7,13)]),
    (37, [(2,7), (2,61), (2,7), (3,11)]),
    (41, [(8,11), (2,61), (7,11), (6,11)]),
    (53, [(2,61), (2,7), (2,31), (2,7)]),
    (61, [(2,7), (8,11), (2,7), (7,11)]),
    (71, [(6,11), (7,41), (2,31), (5,41)]),
    (79, [(2,7), (3,43), (2,7), (3,43)]),
    (83, [(6,11), (5,19), (3,11), (5,19)]),
    (97, [(3,11), (5,41), (6,11), (7,41)]),
    (137, [(6,11), (2,7), (3,11), (2,7)]),
    (139, [(5,41), (6,11), (7,13), (3,11)]),
    (157, [(5,41), (2,7), (7,11), (2,7)]),
    (173, [(2,7), (3,11), (2,7), (6,11)]),
    (199, [(7,13), (2,7), (5,41), (2,7)]),
    (229, [(2,7), (2,31), (2,7), (5,41)]),
    (331, [(2,7), (8,19), (2,7), (8,19)])]
  have keys : (rows.map Prod.fst).toFinset =
      ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) := by decide +kernel
  rw [← keys, List.mem_toFinset, List.mem_map] at hz
  obtain ⟨row,member,hz⟩ := hz
  obtain ⟨a,ha⟩ := List.mem_iff_get.mp member
  have checked : ∀ a : Fin rows.length, ∀ k : Fin 4,
      let base := (rows.get a).1
      let pair := (rows.get a).2[k.val]!
      let d := pair.1
      let p := pair.2
      let initial := base^(2^(5+k.val))
      2 ≤ d ∧ d ≤ 8 ∧ (base = 53 → d = 2) ∧ p.Prime ∧ p ≠ 2 ∧ p ≠ base ∧
        p ≤ 64 ∧ initial % 2^d = 1 ∧ (initial % p + (2^d-1)) % p = 0 ∧
        (initial % p)^16 % p = initial % p := by decide +kernel
  subst z
  rw [← ha]
  exact ⟨_, _, checked a r⟩

private theorem four_steps {z m b : ℕ}
    (h : (z^(2^b) % m)^16 % m = z^(2^b) % m) (k : ℕ) :
    z^(2^(b+4*k)) % m = z^(2^b) % m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show b+4*(k+1) = (b+4*k)+4 by omega, pow_add, pow_mul]
    change (z^(2^(b+4*k)))^16 % m = _
    rw [Nat.pow_mod _ 16 m, ih, h]

/-- Cancelling the 87360 core bounds the Euler product of the remaining
primes by 65/64. Consequently each remaining prime exceeds 64. -/
private theorem support_large {t z e V : ℕ} {Q : Finset ℕ}
    (ht : 1 < t) (hV : 64^t+1 = 65*V)
    (balance : V*(1+z^e)*(∏ q ∈ Q, (q+1)) = 64^(t-1)*z^e*(∏ q ∈ Q, q)) :
    ∀ q ∈ Q, 64 < q := by
  let A := 64^(t-1)
  let X := z^e
  let P := ∏ q ∈ Q, (q+1)
  let D := ∏ q ∈ Q, q
  have hA : 64^t = 64*A := by
    dsimp [A]
    conv_lhs => rw [show t=t-1+1 by omega, pow_succ, Nat.mul_comm]
  have exactEq : (64*A+1)*(1+X)*P = 65*(A*X*D) := by
    rw [← hA, hV]
    change V*(1+X)*P = A*X*D at balance
    rw [← balance]
    ring
  have posP : 0 < P := Finset.prod_pos (fun q _ => Nat.succ_pos q)
  have mass : 64*P < 65*D := by
    by_contra! h
    nlinarith only [exactEq, posP, Nat.mul_le_mul_left (A*X) h,
      Nat.zero_le (A*P), Nat.zero_le (X*P)]
  intro q hq
  change 64*(∏ q ∈ Q, (q+1)) < 65*(∏ q ∈ Q, q) at mass
  rw [← Finset.mul_prod_erase Q (fun p => p+1) hq,
      ← Finset.mul_prod_erase Q (fun p => p) hq] at mass
  have tail : (∏ p ∈ Q.erase q, p) ≤ ∏ p ∈ Q.erase q, (p+1) :=
    Finset.prod_le_prod' fun _ _ => Nat.le_succ _
  have cmp : 64*(q+1)*(∏ p ∈ Q.erase q, p) < 65*q*(∏ p ∈ Q.erase q, p) := by
    simpa only [Nat.mul_assoc] using
      (lt_of_le_of_lt (Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left (q+1) tail)) mass)
  have := Nat.lt_of_mul_lt_mul_right cmp
  omega

private theorem prime_mem {p : ℕ} {Q : Finset ℕ}
    (prime : ∀ q ∈ Q, Nat.Prime q) (hp : p.Prime) (hd : p ∣ ∏ q ∈ Q, q) : p ∈ Q := by
  obtain ⟨q,hq,hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  rwa [(Nat.prime_dvd_prime_iff_eq hp (prime q hq)).mp hpq]

private theorem two_divisors {m : ℕ} {Q : Finset ℕ}
    (prime : ∀ q ∈ Q, Nat.Prime q) (hm : 1 < m) (hd : m ∣ ∏ q ∈ Q, q) (hn : m ∉ Q) :
    ∃ p ∈ Q, ∃ q ∈ Q, p ≠ q ∧ p*q ∣ m := by
  have square : Squarefree (∏ q ∈ Q, q) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq ne => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne))
      (fun p hp => (prime p hp).prime.squarefree)
  obtain ⟨p, pp, pm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hp := prime_mem prime pp (pm.trans hd)
  obtain ⟨v, hv⟩ := pm
  have hv1 : v ≠ 1 := by rintro rfl; simp_all
  obtain ⟨q, pq, qv⟩ := Nat.exists_prime_and_dvd hv1
  have both : p*q ∣ m := hv ▸ Nat.mul_dvd_mul_left p qv
  have hq := prime_mem prime pq ((dvd_mul_left q p).trans (both.trans hd))
  refine ⟨p,hp,q,hq,?_,both⟩
  rintro rfl
  exact Nat.squarefree_iff_prime_squarefree.mp square p pp (both.trans hd)

private theorem ordinary_part {m t z e : ℕ} {Q : Finset ℕ}
    (hz : z.Prime) (hodd : Odd m) (hfree : ¬ z ∣ m)
    (hd : m ∣ 64^(t-1)*z^e*(∏ q ∈ Q, q)) : m ∣ ∏ q ∈ Q, q := by
  have c64 : m.Coprime 64 := (Nat.coprime_two_right.mpr hodd).pow_right 6
  have cz := (hz.coprime_iff_not_dvd.mpr hfree).symm
  exact ((c64.pow_right (t-1)).mul_right (cz.pow_right e)).dvd_of_dvd_mul_left hd

/-- The minimal dyadic factor already contains two distinct simple primes. -/
def H1 : Prop := ∃ B : ℕ, ∀ t z e V : ℕ, ∀ Q : Finset ℕ,
    1 < t → Odd t → ¬ 3 ∣ t → z.Prime → z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) →
    0 < e → e % 32 = 0 → (6*t) % 20 ≠ 10 → (6*t) % 28 ≠ 14 →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q ∉ ({3, 5, 7, 13} : Finset ℕ)) →
    64^t + 1 = 65*V → ¬ z ∣ V →
    V * (1+z^e) * ∏ q ∈ Q, (q+1) = 64^(t-1) * z^e * ∏ q ∈ Q, q →
    ∀ s u : ℕ, 5 ≤ s → Odd u → e = 2^s*u →
    (∃ p ∈ Q, ∃ q ∈ Q, p ≠ q ∧ p*q ∣ z^(2^s)+1) → V.minFac ≤ B

/-- The minimal dyadic factor has prime odd part. A short, explicitly
determined chain of ordinary primes then reaches a shift with two distinct
simple prime divisors. This alternative excludes base 53. -/
def H2 : Prop := ∃ B : ℕ, ∀ t z e V : ℕ, ∀ Q : Finset ℕ,
    1 < t → Odd t → ¬ 3 ∣ t → z.Prime → z ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) →
    0 < e → e % 32 = 0 → (6*t) % 20 ≠ 10 → (6*t) % 28 ≠ 14 →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧ q ∉ ({3, 5, 7, 13} : Finset ℕ)) →
    64^t + 1 = 65*V → ¬ z ∣ V →
    V * (1+z^e) * ∏ q ∈ Q, (q+1) = 64^(t-1) * z^e * ∏ q ∈ Q, q →
    ∀ s u : ℕ, 5 ≤ s → Odd u → e = 2^s*u →
    z ≠ 53 → ∀ j : ℕ, 2 ≤ j → j ≤ 7 →
    (∀ i : ℕ, 1 ≤ i → i < j → 1+(z^(2^s)-1)/2^i ∈ Q) →
    (∃ p ∈ Q, ∃ q ∈ Q, p ≠ q ∧ p*q ∣ 1+(z^(2^s)-1)/2^j) → V.minFac ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R2.H2 := by
  classical
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max B C, ?_⟩
  intro t z e V Q ht htOdd ht3 hz hl he he32 h20 h28 hQ hV hzV balance
  have bases := bases_of_family hz hl
  have prime := fun q hq => (hQ q hq).1
  have large := support_large ht hV balance
  let R := 64^(t-1)*z^e*(∏ q ∈ Q, q)
  have seed : 1+z^e ∣ R := by
    dsimp [R]
    rw [← balance]
    exact ((dvd_mul_left _ V).mul_right _)
  have shift (q : ℕ) (hq : q ∈ Q) : q+1 ∣ R := by
    dsimp [R]
    rw [← balance]
    exact (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hq).mul_left _
  obtain ⟨s,u,hu,hes⟩ := Nat.exists_eq_two_pow_mul_odd he.ne'
  have hs : 5 ≤ s := by
    by_contra! h
    obtain ⟨v,hv⟩ := hu
    interval_cases s <;> simp only [Nat.reducePow] at hes <;> omega
  let X := z^(2^s)
  have xpos : 1 < X := Nat.one_lt_pow (by positivity) hz.one_lt
  have zx : z ∣ X := dvd_pow_self _ (by positivity)
  have xseed : X+1 ∣ R := by
    apply Dvd.dvd.trans _ seed
    have h := hu.nat_add_dvd_pow_add_pow X 1
    simpa only [one_pow, Nat.add_comm 1, X, ← pow_mul, ← hes] using h
  let r : Fin 4 := ⟨(s-5)%4, Nat.mod_lt _ (by decide)⟩
  let b := 5+r.val
  let k := (s-5)/4
  have ss : s = b+4*k := by dsimp [b,k,r]; omega
  obtain ⟨j,l,jlo,jhi,h53,pl,l2,lz,l64,hbin,hbad,hcycle⟩ := windows bases r
  change z^(2^b) % 2^j = 1 at hbin
  have jpow : 1 < 2^j := Nat.one_lt_pow (by omega) (by decide)
  have period : X % l = z^(2^b) % l := by
    dsimp only [X]; rw [ss]; exact four_steps hcycle k
  have xbin : X % 2^j = 1 := by
    dsimp only [X]
    rw [ss]
    apply (four_steps (m := 2^j) (b := b) (z := z) ?_ k).trans hbin
    rw [hbin, one_pow, Nat.mod_eq_of_lt jpow]
  have divBad : l ∣ X+(2^j-1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_add_mod, period]
    exact hbad
  let w := X / 2^j
  let f := fun i : ℕ => 1+2^(j-i)*w
  have wx : X = 2^j*w+1 := by
    have h := Nat.mod_add_div X (2^j)
    rw [xbin] at h
    dsimp [w]
    omega
  have wp : 0 < w := by
    apply Nat.pos_of_ne_zero
    intro hzero
    simp only [hzero, Nat.mul_zero, Nat.zero_add] at wx
    exact xpos.ne' wx
  have scale (i : ℕ) (hi : i ≤ j) : 2^i*(2^(j-i)*w) = X-1 := by
    rw [← Nat.mul_assoc, ← pow_add, show i+(j-i)=j by omega, wx, Nat.add_sub_cancel]
  have formula (i : ℕ) (hi : i ≤ j) : 1+(X-1)/2^i = f i := by
    rw [← scale i hi, Nat.mul_div_cancel_left _ (by positivity)]
  have scaled (i : ℕ) (hi : i ≤ j) : 2^i*f i = X-1 + 2^i := by
    dsimp [f]
    rw [Nat.mul_add, Nat.mul_one, scale i hi, Nat.add_comm]
  have next (i : ℕ) (hi : i < j) : f i+1 = 2*f (i+1) := by
    dsimp [f]
    rw [show j-i=j-(i+1)+1 by omega, pow_succ]
    ring
  have last : f (j-1) ∉ Q := by
    intro member
    have hpw : 2^j = 2^(j-1)*2 := by
      conv_lhs => rw [show j=j-1+1 by omega, pow_succ]
    have ident : 2^(j-1)*(f (j-1)+1) = X+(2^j-1) := by
      rw [Nat.mul_add, Nat.mul_one, scaled _ (by omega), hpw]
      omega
    have hh := pl.dvd_mul.mp (ident ▸ divBad)
    have lp : l ∣ f (j-1)+1 :=
      hh.resolve_left fun h => l2 ((Nat.prime_dvd_prime_iff_eq pl Nat.prime_two).mp (pl.dvd_of_dvd_pow h))
    have ltQ := ordinary_part hz (pl.odd_of_ne_two l2)
      (fun d => lz ((Nat.prime_dvd_prime_iff_eq hz pl).mp d).symm) (lp.trans (shift _ member))
    exact (Nat.not_lt_of_ge l64) (large l (prime_mem prime pl ltQ))
  have miss : ∃ i : ℕ, 1 ≤ i ∧ i < j ∧ f i ∉ Q := ⟨j-1, by omega, by omega, last⟩
  let i := Nat.find miss
  obtain ⟨ilo,ilt,imiss⟩ := Nat.find_spec miss
  change 1 ≤ i at ilo
  change i < j at ilt
  change f i ∉ Q at imiss
  have before (a : ℕ) (alo : 1 ≤ a) (ai : a < i) : f a ∈ Q := by
    by_contra h
    exact Nat.find_min miss ai ⟨alo, by omega, h⟩
  have fpos : 1 < f i := by dsimp [f]; have := Nat.mul_pos (Nat.two_pow_pos (j-i)) wp; omega
  have fodd : Odd (f i) := by
    refine ⟨2^(j-(i+1))*w, ?_⟩
    have h := next i ilt
    change f i+1 = 2*(1+2^(j-(i+1))*w) at h
    omega
  have fz : ¬ z ∣ f i := by
    intro d
    have equation : 2^i*f i = X+(2^i-1) := by
      rw [scaled _ ilt.le]
      have := Nat.two_pow_pos i
      omega
    have dz := dvd_mul_of_dvd_right d (2^i)
    rw [equation] at dz
    exact base_separation bases ⟨i,by omega⟩ ilo ((Nat.dvd_add_right zx).mp dz)
  have fzero : f 0 = X := by dsimp [f]; omega
  have divisor : f i ∣ R := by
    have chain : f i ∣ f (i-1)+1 := by
      rw [next _ (by omega), show i-1+1=i by omega]
      exact dvd_mul_left _ _
    by_cases one : i = 1
    · rw [one, Nat.sub_self, fzero] at chain
      exact one ▸ chain.trans xseed
    · exact chain.trans (shift _ (before _ (by omega) (by omega)))
  obtain ⟨p,hp,q,hq,ne,pair⟩ := two_divisors prime fpos (ordinary_part hz fodd fz divisor) imiss
  by_cases first : i = 1
  · have twice := next 0 (by omega)
    rw [fzero] at twice
    have d : f i ∣ X+1 := by rw [first, twice]; exact dvd_mul_left _ _
    exact (hB t z e V Q ht htOdd ht3 hz bases he he32 h20 h28 hQ hV hzV balance
      s u hs hu hes ⟨p,hp,q,hq,ne,pair.trans d⟩).trans (le_max_left _ _)
  · have not53 : z ≠ 53 := fun h => by have := h53 h; omega
    apply (le_max_right B C).trans' (hC t z e V Q ht htOdd ht3 hz bases he he32 h20 h28
      hQ hV hzV balance s u hs hu hes not53 i (by omega) (by omega) ?_ ?_)
    · intro a ha hlt
      change 1+(X-1)/2^a ∈ Q
      rw [formula _ (by omega)]
      exact before _ ha hlt
    · change ∃ p ∈ Q, ∃ q ∈ Q, p ≠ q ∧ p*q ∣ 1+(X-1)/2^i
      rw [formula _ ilt.le]
      exact ⟨p,hp,q,hq,ne,pair⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R2_H2_R1
