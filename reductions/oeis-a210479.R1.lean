import OMAStatements.S_oeis_a210479

/-!
# Practical neighbors with a rough center

`rough_twins` is unconditional. For y ≥ 5 put T = 4^(2y). Between T² and
72 T² there are at least 2^k distinct integers n with both n−1 and n+1
practical and no prime factor of n at most y, where k counts the primes
from 5 through y. Each partition determines two coprime moduli built
from these primes and powers of two and three. Balancing the moduli lets
us use an entire CRT period while retaining practicality on both sides.

The remaining sieve problem is split at the cube root. A lower bound for
survivors and an upper bound for pairs of large prime factors would give
`prime_blocks`, and hence the conjecture. Both estimates are open.

See Zhi-Wei Sun, OEIS A210479. For context Pomerance and Weingartner,
On primes and practical numbers (arXiv:2007.11062), study the single-shift
prime counts and pairs of practical numbers separately.
-/
namespace OMA.R_oeis_a210479_R1
open OMA.S_oeis_a210479 Finset

/-! ## Extending a practical divisor

Use the quotient-remainder construction of @JJYYY-JJY, with a direct
extension of subset sums from m to 2m−1 for the present definition.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b2932978eb761a65453e8e626dc4d79e4d92a58e/reductions/oeis-a209312.R1.H2.R2.lean#L20-L134 (via LTS Wiki)
private lemma practical_subset_sum {m : ℕ} (h : IsPractical m) {k : ℕ} (hk : k ≤ m) :
    ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · exact ⟨∅, empty_subset _, by simp⟩
  exact h k hp hk

private lemma remainder_sum {m : ℕ} (h : IsPractical m) {r : ℕ} (hr : r < 2*m) :
    ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = r := by
  by_cases hle : r ≤ m
  · exact practical_subset_sum h hle
  obtain ⟨s,hs,he⟩ := practical_subset_sum h (show r-m ≤ m by omega)
  have hl : m ∉ s := by
    intro hm
    have : m ≤ ∑ d ∈ s, d := single_le_sum (fun d _ => Nat.zero_le d) hm
    omega
  refine ⟨insert m s, insert_subset (Nat.mem_divisors_self _ (by omega)) hs, ?_⟩
  rw [sum_insert hl, he]; omega

private lemma extend {m u : ℕ} (h : IsPractical m) (hu : 0 < u) (hb : u ≤ 2*m) :
    IsPractical (m*u) := by
  intro k hk hle
  have hm : 0 < m := by omega
  have hq : k/u ≤ m := by simpa [hu.ne'] using Nat.div_le_div_right (c := u) hle
  obtain ⟨s,hs,he⟩ := remainder_sum h ((Nat.mod_lt k hu).trans_le hb)
  obtain ⟨t,ht,hf⟩ := practical_subset_sum h hq
  have dis : Disjoint s (t.image (u * ·)) := by
    apply disjoint_left.mpr
    intro d hd hd'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd'
    have hl : u*i ≤ ∑ d ∈ s, d := single_le_sum (fun j _ => Nat.zero_le j) hd
    exact (Nat.mod_lt k hu).not_ge ((Nat.le_mul_of_pos_right u
      (Nat.pos_of_mem_divisors (ht hi))).trans (he ▸ hl))
  refine ⟨s ∪ t.image (u * ·), ?_, ?_⟩
  · intro d hd
    refine Nat.mem_divisors.mpr ⟨?_, (Nat.mul_pos hm hu).ne'⟩
    rcases mem_union.mp hd with hd | hd
    · exact (Nat.dvd_of_mem_divisors (hs hd)).trans (dvd_mul_right _ _)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    simpa [mul_comm] using Nat.mul_dvd_mul_left u (Nat.dvd_of_mem_divisors (ht hi))
  rw [sum_union dis, he, sum_image (fun _ _ _ _ e => Nat.mul_left_cancel hu e),
    ← mul_sum, hf, Nat.mod_add_div]

private lemma practical_seed (p i : ℕ) (hp : p = 2 ∨ p = 3) : IsPractical (2*p^i) := by
  induction i with
  | zero =>
    have ho : IsPractical 1 := by
      intro m hm hm'
      exact ⟨{1}, singleton_subset_iff.mpr (Nat.mem_divisors_self 1 (by decide)), by simp; omega⟩
    simpa using extend ho (u := 2) (by decide) (by decide)
  | succ i ih =>
    rw [pow_succ, ← mul_assoc]
    have : 0 < p^i := pow_pos (by omega) _
    exact extend ih (by omega) (by omega)

private lemma amplify {m y : ℕ} (h : IsPractical m) (hy : y ≤ m) (s : Finset ℕ)
    (hs : s ⊆ Nat.primesLE y) : IsPractical (m * ∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert p s hps ih =>
    have hsub : s ⊆ Nat.primesLE y := (subset_insert p s).trans hs
    have hpos : 0 < ∏ i ∈ s, i := prod_pos fun i hi => (Nat.mem_primesLE.mp (hsub hi)).2.pos
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp (hs (mem_insert_self p _))
    have := Nat.le_mul_of_pos_right m hpos
    rw [prod_insert hps, mul_comm p, ← mul_assoc]
    exact extend (ih hsub) hp.pos (by omega)

private lemma balance {y X p : ℕ} (hy : 5 ≤ y) (hX : 4^(2*y) ≤ X) (hp : 1 < p)
    (s : Finset ℕ) (hs : s ⊆ Nat.primesLE y) :
    ∃ i : ℕ, y ≤ p^i ∧ X ≤ p^i * (∏ r ∈ s, r) ∧ p^i * (∏ r ∈ s, r) < p*X := by
  let u := ∏ r ∈ s, r
  have hu : 0 < u := prod_pos fun r hr => (Nat.mem_primesLE.mp (hs hr)).2.pos
  have hub : u ≤ 4^y := by
    apply le_trans _ (primorial_le_four_pow y)
    have sub : s ⊆ (range (y+1)).filter Nat.Prime := by
      intro r hr
      obtain ⟨h,h'⟩ := Nat.mem_primesLE.mp (hs hr)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),h'⟩
    exact prod_le_prod_of_subset_of_one_le sub (fun _ _ => Nat.zero_le _)
      (fun _ h _ => (mem_filter.mp h).2.one_lt.le)
  rw [two_mul, pow_add] at hX
  have h4 : y < 4^y := Nat.lt_pow_self (by decide)
  have huX : u < X := by nlinarith
  have hex : ∃ i : ℕ, X ≤ p^i * u :=
    ⟨X,(Nat.lt_pow_self hp).le.trans (Nat.le_mul_of_pos_right _ hu)⟩
  have hx := Nat.find_spec hex
  obtain ⟨i,he⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 from fun h =>
    huX.not_ge (by simpa [h] using hx))
  have hmin : p^i * u < X := lt_of_not_ge (Nat.find_min hex (m := i) (by omega))
  rw [he] at hx
  refine ⟨i+1, ?_, hx, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hu
    exact (Nat.mul_le_mul h4.le hub).trans (hX.trans hx)
  · rw [pow_succ', mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hmin (by omega)

/-! ## Assigning every prime from 5 through y to one of the two neighbors -/

private lemma extend_dvd {m n : ℕ} (h : IsPractical m) (hpos : 0 < m) (hn : 0 < n)
    (hd : m ∣ n) (hb : n ≤ m*(2*m)) : IsPractical n := by
  obtain ⟨u,rfl⟩ := hd
  exact extend h (Nat.pos_of_ne_zero (fun e => by simp [e] at hn))
    (Nat.le_of_mul_le_mul_left hb hpos)

private lemma crt_gap {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    ∃ r : ℕ, r < a*b ∧ a ∣ r ∧ b ∣ r+1 := by
  let w := Nat.chineseRemainder h 0 (b-1)
  refine ⟨w.val, Nat.chineseRemainder_lt_mul h _ _ ha.ne' hb.ne',
    Nat.modEq_zero_iff_dvd.mp w.property.1, ?_⟩
  apply ((w.property.2.add_right 1).dvd_iff (dvd_refl b)).mpr
  rw [Nat.sub_add_cancel hb]

private lemma right_factor {p n : ℕ} (hp : 3 < p) (h : p ∣ n+1) : ¬ p ∣ n-1 := by
  intro hd
  have hn : 1 ≤ n := by have := Nat.le_of_dvd (by omega) h; omega
  have h2 : p ∣ 2 := by simpa [show n+1-(n-1) = 2 by omega] using Nat.dvd_sub h hd
  have := Nat.le_of_dvd (by decide) h2
  omega

set_option maxHeartbeats 800000 in
private lemma one_center {y : ℕ} (hy : 5 ≤ y)
    (P : Finset ℕ) (hP : P = (Nat.primesLE y).filter (3 < ·))
    (s : Finset ℕ) (hs : s ⊆ P) :
    let T := 4^(2*y)
    ∃ n : ℕ, (∃ i j r : ℕ,
      let a := 2^i * ∏ p ∈ s, p
      let b := 3^j * ∏ p ∈ P \ s, p
      T ≤ b ∧ b < 3*T ∧ b ≤ a ∧ a < 2*b ∧ r < a*b ∧ a ∣ r ∧ b ∣ r+1 ∧ n = 2*(a*b+r)+1) ∧
      T^2 ≤ n ∧ n ≤ 72*T^2 ∧ IsPractical (n-1) ∧ IsPractical (n+1) ∧
      y < n.minFac ∧ P.filter (fun p => p ∣ n-1) = s := by
  let T := 4^(2*y)
  have hT : 0 < T := by unfold T; positivity
  have pp (p : ℕ) (h : p ∈ P) : p ∈ Nat.primesLE y ∧ 3 < p := by
    rw [hP] at h; exact mem_filter.mp h
  have hs' : s ⊆ Nat.primesLE y := fun p h => (pp p (hs h)).1
  have ht' : P \ s ⊆ Nat.primesLE y := fun p h => (pp p (mem_sdiff.mp h).1).1
  obtain ⟨j,hj,bl,bu⟩ := balance hy (le_refl T) (by decide : 1 < 3) _ ht'
  obtain ⟨i,hi,al,au⟩ := balance hy bl (by decide : 1 < 2) _ hs'
  let a := 2^i * ∏ p ∈ s, p
  let b := 3^j * ∏ p ∈ P \ s, p
  change T ≤ b at bl
  change b < 3*T at bu
  change b ≤ a at al
  change a < 2*b at au
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have co : a.Coprime b := by
    unfold a b
    rw [Nat.coprime_mul_iff_left]
    constructor
    · apply Nat.Coprime.pow_left
      rw [Nat.coprime_mul_iff_right]
      refine ⟨(by decide : Nat.Coprime 2 3).pow_right _, Nat.Coprime.prod_right ?_⟩
      intro p h
      obtain ⟨h1,h2⟩ := pp p (mem_sdiff.mp h).1
      exact (Nat.coprime_primes (by decide) (Nat.mem_primesLE.mp h1).2).mpr (by omega)
    · apply Nat.Coprime.prod_left
      intro p hp
      have h1 := (Nat.mem_primesLE.mp (hs' hp)).2
      have h2 := (pp p (hs hp)).2
      rw [Nat.coprime_mul_iff_right]
      refine ⟨((Nat.coprime_primes h1 (by decide)).mpr (by omega)).pow_right _,
        Nat.Coprime.prod_right ?_⟩
      intro q hq
      exact (Nat.coprime_primes h1 (Nat.mem_primesLE.mp (ht' hq)).2).mpr
        (fun he => (mem_sdiff.mp hq).2 (he ▸ hp))
  obtain ⟨r,hr,hra,hrb⟩ := crt_gap ha hb co
  let n := 2*(a*b+r)+1
  have nm : n-1 = 2*(a*b+r) := by simp [n]
  have np : n+1 = 2*(a*b+(r+1)) := by unfold n; omega
  have dm : 2*a ∣ n-1 := nm.symm ▸ Nat.mul_dvd_mul_left 2 (dvd_add (dvd_mul_right _ _) hra)
  have dp : 2*b ∣ n+1 := np.symm ▸ Nat.mul_dvd_mul_left 2 (dvd_add (dvd_mul_left _ _) hrb)
  have nmpos : 0 < n-1 := by rw [nm]; positivity
  have pm : IsPractical (2*a) := by
    unfold a; rw [← mul_assoc]
    exact amplify (practical_seed _ i (Or.inl rfl)) (by omega : y ≤ 2*2^i) s hs'
  have pp' : IsPractical (2*b) := by
    unfold b; rw [← mul_assoc]
    exact amplify (practical_seed _ j (Or.inr rfl)) (by omega : y ≤ 2*3^j) _ ht'
  have left (p : ℕ) (h : p ∈ s) : p ∣ n-1 :=
    ((dvd_prod_of_mem (fun x => x) h).trans (dvd_mul_left _ (2^i))).trans
      ((dvd_mul_left _ 2).trans dm)
  have right (p : ℕ) (h : p ∈ P \ s) : p ∣ n+1 :=
    ((dvd_prod_of_mem (fun x => x) h).trans (dvd_mul_left _ (3^j))).trans
      ((dvd_mul_left _ 2).trans dp)
  refine ⟨n, ⟨i,j,r,bl,bu,al,au,hr,hra,hrb,rfl⟩, ?_, ?_,
    extend_dvd pm (by omega) nmpos dm ?_, extend_dvd pp' (by omega) (by omega) dp ?_, ?_, ?_⟩
  · have h := Nat.mul_le_mul (bl.trans al) bl
    change T^2 ≤ 2*(a*b+r)+1
    rw [sq]; omega
  · have h := Nat.mul_le_mul (show a ≤ 6*T by omega) bu.le
    change 2*(a*b+r)+1 ≤ 72*T^2
    nlinarith only [h,hr]
  · rw [nm]; nlinarith only [hr,Nat.mul_le_mul_left a al]
  · rw [np]; nlinarith only [hr,Nat.mul_le_mul_right b au.le]
  · let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ n := Nat.minFac_dvd _
    by_contra! hle
    change p ≤ y at hle
    have dd : p ∣ n-1 ∨ p ∣ n+1 := by
      by_cases h : 3 < p
      · have hin : p ∈ P := by rw [hP]; exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle,hp⟩,h⟩
        by_cases hh : p ∈ s
        · exact Or.inl (left p hh)
        · exact Or.inr (right p (mem_sdiff.mpr ⟨hin,hh⟩))
      have := hp.two_le
      rcases (show p = 2 ∨ p = 3 by omega) with h2|h3
      · exact Or.inl (h2.symm ▸ (dvd_mul_right 2 a).trans dm)
      · have hj0 : j ≠ 0 := by intro hz; rw [hz,pow_zero] at hj; omega
        have hd3 : 3 ∣ b := (dvd_pow_self 3 hj0).trans (dvd_mul_right _ _)
        exact Or.inr (h3.symm ▸ hd3.trans ((dvd_mul_left b 2).trans dp))
    apply hp.not_dvd_one
    rcases dd with hd' | hd'
    · simpa [show n-(n-1) = 1 by omega] using Nat.dvd_sub hd hd'
    · exact (Nat.dvd_add_iff_right hd).mpr hd'
  · ext p
    rw [mem_filter]
    refine ⟨fun h => ?_, fun h => ⟨hs h,left p h⟩⟩
    by_contra hn
    exact right_factor (pp p h.1).2 (right p (mem_sdiff.mpr ⟨h.1,hn⟩)) h.2

private lemma family {y : ℕ} (hy : 5 ≤ y) :
    let P := (Nat.primesLE y).filter (3 < ·)
    let T := 4^(2*y)
    ∃ f : Finset ℕ → ℕ, Set.InjOn f (↑P.powerset) ∧ ∀ s ∈ P.powerset,
      (∃ i j r : ℕ,
        let a := 2^i * ∏ p ∈ s, p
        let b := 3^j * ∏ p ∈ P \ s, p
        T ≤ b ∧ b < 3*T ∧ b ≤ a ∧ a < 2*b ∧ r < a*b ∧ a ∣ r ∧ b ∣ r+1 ∧ f s = 2*(a*b+r)+1) ∧
      T^2 ≤ f s ∧ f s ≤ 72*T^2 ∧ IsPractical (f s-1) ∧ IsPractical (f s+1) ∧ y < (f s).minFac := by
  let P := (Nat.primesLE y).filter (3 < ·)
  choose! f hf using fun s (hs : s ∈ P.powerset) => one_center hy P rfl s (mem_powerset.mp hs)
  refine ⟨f, ?_, ?_⟩
  · intro s hs t ht he
    have es := (hf s hs).2.2.2.2.2.2
    have et := (hf t ht).2.2.2.2.2.2
    rw [he] at es
    exact es.symm.trans et
  · intro s hs
    obtain ⟨e,l,u,m,p,r,_⟩ := hf s hs
    exact ⟨e,l,u,m,p,r⟩

open scoped Classical

/-- Unconditionally, each assignment of signs to the primes in [5,y]
yields a distinct pair of practical neighbors with center free of prime
factors up to y. All the centers lie at one exponential scale. -/
theorem rough_twins (y : ℕ) (hy : 5 ≤ y) :
    let P := (Nat.primesLE y).filter (3 < ·)
    let T := 4^(2*y)
    2^P.card ≤ ((Icc (T^2) (72*T^2)).filter (fun n : ℕ => y < n.minFac ∧
      IsPractical (n-1) ∧ IsPractical (n+1))).card := by
  obtain ⟨f,hinj,hs⟩ := family hy
  let P := (Nat.primesLE y).filter (3 < ·)
  dsimp only
  rw [← card_powerset P]
  refine card_le_card_of_injOn f ?_ hinj
  intro s h
  obtain ⟨_,l,u,m,p,r⟩ := hs s h
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,u⟩,r,m,p⟩

/-- The only composites surviving removal of primes up to the cube root
of the upper endpoint are products of exactly two large primes. -/
private lemma remaining_pair {n X : ℕ} (hn : 1 < n) (hb : n ≤ X)
    (hr : X < n.minFac^3) (hc : ¬n.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p*q ∧ p ≤ q ∧ X < p^3 := by
  let p := n.minFac
  let q := n / p
  have hp : p.Prime := Nat.minFac_prime hn.ne'
  have he : n = p*q := (Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm
  have hl : p ≤ q := Nat.minFac_le_div (by omega) hc
  refine ⟨p,q,hp,?_,he,hl,hr⟩
  by_contra h
  have hq := Nat.minFac_prime (show q ≠ 1 by have := hp.one_lt; omega)
  have hdiv : q.minFac ∣ n := (Nat.minFac_dvd q).trans ⟨p, he.trans (mul_comm _ _)⟩
  have hl' : p ≤ q.minFac := Nat.minFac_le_of_dvd hq.two_le hdiv
  have hs := (Nat.pow_le_pow_left hl' 2).trans (Nat.minFac_sq_le_self (hp.pos.trans_le hl) h)
  apply hr.not_ge
  calc
    p^3 = p*p^2 := pow_succ' _ _
    _ ≤ p*q := Nat.mul_le_mul_left p hs
    _ ≤ X := he ▸ hb

/-! ## Two distribution questions for an explicit sequence

For each partition the powers of three and two are fixed by half-open
intervals of ratio three and two respectively. The CRT residue r is taken
in the first period, the center in the second. Thus the two counts below
involve only integers obtained by modular arithmetic on the partition.
-/

/-- For arbitrarily large y a lower bound after sieving up to X^(1/3),
where X is the upper endpoint of the block. -/
def H1 : Prop := ∀ N : ℕ, ∃ y : ℕ, N < y ∧
  let P := (Nat.primesLE y).filter (3 < ·)
  let T := 4^(2*y)
  let X := 72*T^2
  ∀ f : Finset ℕ → ℕ, (∀ s ∈ P.powerset, ∃ i j r : ℕ,
    let a := 2^i * ∏ p ∈ s, p
    let b := 3^j * ∏ p ∈ P \ s, p
    T ≤ b ∧ b < 3*T ∧ b ≤ a ∧ a < 2*b ∧ r < a*b ∧ a ∣ r ∧ b ∣ r+1 ∧ f s = 2*(a*b+r)+1) →
    5 * Nat.log 2 y * P.powerset.card ≤
      2 * Nat.log 2 X * (P.powerset.filter (fun s => X < (f s).minFac^3)).card

/-- An upper bound for the bilinear count of products of two primes, with
the smaller factor above X^(1/3). Squares are included. -/
def H2 : Prop := ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y →
  let P := (Nat.primesLE y).filter (3 < ·)
  let T := 4^(2*y)
  let X := 72*T^2
  ∀ f : Finset ℕ → ℕ, (∀ s ∈ P.powerset, ∃ i j r : ℕ,
    let a := 2^i * ∏ p ∈ s, p
    let b := 3^j * ∏ p ∈ P \ s, p
    T ≤ b ∧ b < 3*T ∧ b ≤ a ∧ a < 2*b ∧ r < a*b ∧ a ∣ r ∧ b ∣ r+1 ∧ f s = 2*(a*b+r)+1) →
    2 * Nat.log 2 X * (P.powerset.filter (fun s => ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ f s = p*q ∧ p ≤ q ∧ X < p^3)).card ≤
      3 * Nat.log 2 y * P.powerset.card

/-- A quantitative version of the implication, counting distinct primes. -/
theorem prime_blocks (h₁ : H1) (h₂ : H2) (N : ℕ) :
    ∃ y : ℕ, N < y ∧ 5 ≤ y ∧
      let P := (Nat.primesLE y).filter (3 < ·)
      let T := 4^(2*y)
      let X := 72*T^2
      Nat.log 2 y * 2^P.card ≤ Nat.log 2 X * ((Icc (T^2) X).filter (fun n : ℕ =>
        n.Prime ∧ IsPractical (n-1) ∧ IsPractical (n+1))).card := by
  obtain ⟨Y,hY⟩ := h₂
  obtain ⟨y,hy,hlo⟩ := h₁ (N+Y+5)
  have hy5 : 5 ≤ y := by omega
  let P := (Nat.primesLE y).filter (3 < ·)
  let T := 4^(2*y)
  let X := 72*T^2
  obtain ⟨f,hinj,hf⟩ := family hy5
  have h1 := hlo f (fun s h => (hf s h).1)
  have h2 := hY y (by omega) f (fun s h => (hf s h).1)
  let S := P.powerset.filter (fun s => X < (f s).minFac^3)
  let B := P.powerset.filter (fun s => ∃ p q : ℕ,
    p.Prime ∧ q.Prime ∧ f s = p*q ∧ p ≤ q ∧ X < p^3)
  let D := (Icc (T^2) X).filter (fun n : ℕ =>
    n.Prime ∧ IsPractical (n-1) ∧ IsPractical (n+1))
  have hgood : (S.filter (fun s => (f s).Prime)).card ≤ D.card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro s hs
      obtain ⟨hs,hp⟩ := mem_filter.mp hs
      obtain ⟨_,l,u,m,p,_⟩ := hf s (mem_filter.mp hs).1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,u⟩,hp,m,p⟩
    · exact hinj.mono fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have hbad : (S.filter (fun s => ¬(f s).Prime)).card ≤ B.card := by
    apply card_le_card
    intro s hs
    obtain ⟨hs,hc⟩ := mem_filter.mp hs
    obtain ⟨h,r⟩ := mem_filter.mp hs
    obtain ⟨_,l,u,_,_,hr⟩ := hf s h
    have hn : 1 < f s := by
      have ht : 1 < 4^(2*y) := one_lt_pow₀ (by decide) (by omega)
      exact (one_lt_pow₀ ht (by decide : 2 ≠ 0)).trans_le l
    exact mem_filter.mpr ⟨h, remaining_pair hn u r hc⟩
  have hle : S.card ≤ D.card + B.card := by
    rw [← card_filter_add_card_filter_not (fun s => (f s).Prime)]
    exact Nat.add_le_add hgood hbad
  change 5 * Nat.log 2 y * P.powerset.card ≤ 2 * Nat.log 2 X * S.card at h1
  change 2 * Nat.log 2 X * B.card ≤ 3 * Nat.log 2 y * P.powerset.card at h2
  refine ⟨y,by omega,hy5,?_⟩
  change Nat.log 2 y * 2^P.card ≤ Nat.log 2 X * D.card
  rw [← card_powerset P]
  linarith only [h1.trans (Nat.mul_le_mul_left _ hle), h2]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a210479.main := by
  intro h₁ h₂
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨y,hN,hy,h⟩ := prime_blocks h₁ h₂ N
  have hlog := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ y by omega)
  have hcnt := lt_of_lt_of_le (Nat.mul_pos hlog (pow_pos (by decide : 0 < (2 : ℕ)) _)) h
  obtain ⟨n,hn⟩ := card_pos.mp (Nat.pos_of_mul_pos_left hcnt)
  obtain ⟨hI,p,m,q⟩ := mem_filter.mp hn
  refine ⟨n,⟨p,m,q⟩,?_⟩
  have ht : 2*y < 4^(2*y) := Nat.lt_pow_self (by decide)
  exact lt_of_lt_of_le (by omega : N < 4^(2*y))
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (mem_Icc.mp hI).1)

end OMA.R_oeis_a210479_R1
