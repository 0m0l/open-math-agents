import OMAReductions.R_oeis_a352189_R1

/-!
# Prime windows for the record conjecture in A352187
Credit: @DTitovAI

The fresh-prime argument is inspired by @eltociear's proof of the sibling step.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a352189.R1.H1.lean (via LTS Wiki)

Look at the *first* entry with a prime factor at least p, for p prime.
Its index is at most p², it is exactly p times an older prime, and the
next term is p. In particular the doubled prime 2p is always adjacent
to p, even if the multiplier in the first entry was not 2.

For a hypothetical least missing composite m, take the preceding prime p.
It suffices to examine the finite prefix just before the new factor arrives.
Either m is coprime to its last term, or m is blocked by its last two
terms together. The proof rules out all doubled primes unconditionally.
-/

namespace OMA.R_oeis_a352189_R1_H2_R1

open OMA.S_oeis_a352189

variable {a : ℕ → ℕ}

private theorem separated (g : Greedy a) {i j : ℕ} (h : i < j) : a i ≠ a j := by
  match j with
  | 0 => omega
  | 1 =>
    have hi : i = 0 := by omega
    rw [hi, g.1, g.2.1]
    decide
  | n + 2 => exact (g.2.2 n).1.1.2.1 i h

private theorem injSeq (g : Greedy a) : Function.Injective a := by
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact (separated g h e).elim
  · exact h
  · exact (separated g h e.symm).elim

private theorem smallMultiple (g : Greedy a) (p n : ℕ) (hp : p.Prime)
    (hs : ∀ i < n + 2, ∀ r : ℕ, r.Prime → r ∣ a i → r < p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ q ∣ a (n+1) ∧ q ∣ a (n+2) ∧ a (n+2) ≤ p*q := by
  have h := g.2.2 n
  obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd (ne_of_gt h.1.1.2.2)
  have hd := hqg.trans (Nat.gcd_dvd_left _ _)
  have he := hqg.trans (Nat.gcd_dvd_right _ _)
  have hn : ∀ i < n+2, ¬ p ∣ a i :=
    fun i hi dvd => (lt_irrefl p) (hs i hi p hp dvd)
  refine ⟨q, hq, hs _ (by omega) q hq he, he, hd, h.2 ?_⟩
  have pos := Nat.mul_pos hp.pos hq.pos
  refine ⟨⟨pos, ?_, ?_⟩, ?_⟩
  · intro i hi eq
    exact hn i hi (eq ▸ dvd_mul_right p q)
  · exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos)
      (Nat.dvd_gcd (dvd_mul_left q p) he))
  · intro poss
    exact (hp.coprime_iff_not_dvd.mpr (hn n (by omega))).mul_left
      ((h.1.2 poss).coprime_dvd_left hd)

private theorem firstLarge (g : Greedy a) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ∃ n q : ℕ, n+2 ≤ p*p ∧ q.Prime ∧ q < p ∧ q ∣ a (n+1) ∧ a (n+2) = p*q ∧
      ∀ i < n+2, ∀ r : ℕ, r.Prime → r ∣ a i → r < p := by
  classical
  have ex : ∃ i : ℕ, ∃ r : ℕ, r.Prime ∧ r ∣ a i ∧ p ≤ r := by
    by_contra! h
    have bound : ∀ i, a i < p*p := by
      intro i
      match i with
      | 0 => rw [g.1]; nlinarith
      | 1 => rw [g.2.1]; nlinarith
      | n+2 =>
        obtain ⟨q, _, hqp, _, _, hle⟩ := smallMultiple g p n hp (fun i _ => h i)
        exact hle.trans_lt (Nat.mul_lt_mul_of_pos_left hqp hp.pos)
    let f : Fin (p*p+1) → Fin (p*p) := fun i => ⟨a i, bound i⟩
    have hf : Function.Injective f := fun i j he => Fin.ext (injSeq g (congrArg Fin.val he))
    have hcard := Fintype.card_le_of_injective f hf
    simp at hcard
  have first := Nat.find_spec ex
  have before : ∀ i < Nat.find ex, ∀ r : ℕ, r.Prime → r ∣ a i → r < p :=
    fun i hi r hr hd => lt_of_not_ge fun h => Nat.find_min ex hi ⟨r, hr, hd, h⟩
  generalize Nat.find ex = j at first before
  obtain ⟨r, hr, hrj, hpr⟩ := first
  match j with
  | 0 =>
    rw [g.1] at hrj
    exact (hr.not_dvd_one hrj).elim
  | 1 =>
    rw [g.2.1] at hrj
    have : r ≤ 2 := Nat.le_of_dvd (by decide) hrj
    omega
  | n+2 =>
    obtain ⟨q,hq,hqp,he,hd,hle⟩ := smallMultiple g p n hp before
    have hcop : r.Coprime q := hr.coprime_iff_not_dvd.mpr fun dvd =>
      (Nat.le_of_dvd hq.pos dvd).not_gt (hqp.trans_le hpr)
    have pos : 0 < a (n+2) := (g.2.2 n).1.1.1
    have hlo := Nat.le_of_dvd pos (hcop.mul_dvd_of_dvd_of_dvd hrj hd)
    have eq := le_antisymm hle ((Nat.mul_le_mul_right q hpr).trans hlo)
    refine ⟨n,q,?_,hq,hqp,he,eq,before⟩
    have bound : ∀ i < n+2, a i < p*p := by
      intro i hi
      match i with
      | 0 => rw [g.1]; nlinarith
      | 1 => rw [g.2.1]; nlinarith
      | m+2 =>
        obtain ⟨s,_,hsp,_,_,h⟩ :=
          smallMultiple g p m hp (fun i h => before i (h.trans hi))
        exact h.trans_lt (Nat.mul_lt_mul_of_pos_left hsp hp.pos)
    let f : Fin (n+2) → Fin (p*p) := fun i => ⟨a i, bound i i.isLt⟩
    have hf : Function.Injective f := fun i j he => Fin.ext (injSeq g (congrArg Fin.val he))
    simpa using Fintype.card_le_of_injective f hf

private theorem primeNext (g : Greedy a) {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : q ∣ a (n+1)) (hx : a (n+2) = p*q)
    (hs : ∀ i < n+2, ∀ r : ℕ, r.Prime → r ∣ a i → r < p) :
    a (n+3) = p := by
  have fresh : ∀ i < n+2, ¬p ∣ a i :=
    fun i hi hd => (lt_irrefl p) (hs i hi p hp hd)
  have cp := hp.coprime_iff_not_dvd.mpr (fresh (n+1) (by omega))
  have ep : Eligible a (n+1) p := by
    refine ⟨hp.pos, ?_, ?_⟩
    · intro j hj hjp
      by_cases h : j = n+2
      · have hlt : p < p*q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
        rw [h, hx] at hjp
        exact hlt.ne hjp.symm
      · exact fresh j (by omega) (hjp ▸ dvd_refl p)
    · change 1 < p.gcd (a (n+2))
      rw [hx, Nat.gcd_eq_left (dvd_mul_right _ _)]
      exact hp.one_lt
  have gg := g.2.2 (n+1)
  refine le_antisymm (gg.2 ⟨ep, fun _ => cp⟩) ?_
  have cc : (a (n+3)).Coprime (a (n+1)) := gg.1.2 ⟨p,ep,cp⟩
  have hbig : 1 < (a (n+3)).gcd (a (n+2)) := gg.1.1.2.2
  rw [hx] at hbig
  have hco := (cc.coprime_dvd_right he).coprime_dvd_left
    (Nat.gcd_dvd_left (a (n+3)) (p*q))
  have hd := hco.dvd_of_dvd_mul_right (Nat.gcd_dvd_right (a (n+3)) (p*q))
  have eq := ((Nat.dvd_prime hp).mp hd).resolve_left hbig.ne'
  exact Nat.le_of_dvd gg.1.1.1 (eq ▸ Nat.gcd_dvd_left _ _)

/-- The next choice after a prime has no coprimality constraint: every
eligible value has to be a multiple of that prime, as was its predecessor. -/
private theorem doubleNext (g : Greedy a) {p t : ℕ} (hp : p.Prime)
    (hit : a (t+1) = p) (prior : p ∣ a t ∨ a t = 1)
    (miss : ∀ i < t+2, a i ≠ 2*p) : a (t+2) = 2*p := by
  have div {u : ℕ} (hu : Eligible a t u) : p ∣ u := by
    have h := hu.2.2
    rw [hit] at h
    have heq := ((Nat.dvd_prime hp).mp (Nat.gcd_dvd_right u p)).resolve_left h.ne'
    rw [← heq]
    exact Nat.gcd_dvd_left _ _
  have gg := g.2.2 t
  have good : Eligible a t (2*p) := by
    refine ⟨by have := hp.pos; omega, miss, ?_⟩
    rw [hit, Nat.gcd_eq_right (dvd_mul_left _ _)]
    exact hp.one_lt
  apply le_antisymm
  · apply gg.2
    refine ⟨good, ?_⟩
    rintro ⟨u, hu, hco⟩
    rcases prior with hd|ho
    · exact (hp.coprime_iff_not_dvd.mp (hco.coprime_dvd_left (div hu)) hd).elim
    · rw [ho]
      exact Nat.coprime_one_right _
  · have em := gg.1.1
    obtain ⟨v, hv⟩ := div em
    have ne : a (t+2) ≠ p := fun e => em.2.1 (t+1) (by omega) (hit.trans e.symm)
    have hpos := em.1
    have hv2 : 2 ≤ v := by
      by_contra! h
      interval_cases v <;> simp_all
    rw [hv, mul_comm p]
    exact Nat.mul_le_mul_right _ hv2

/-- Every prime has its double immediately to one side. -/
theorem double_adjacent (g : Greedy a) {p t : ℕ} (hp : p.Prime) (ht : a t = p) :
    a (t+1) = 2*p ∨ ∃ j, j+1 = t ∧ a j = 2*p := by
  rcases hp.two_le.eq_or_lt with h | h
  · rw [← h] at ht ⊢
    have he := injSeq g (ht.trans g.2.1.symm)
    subst t
    left
    apply doubleNext g Nat.prime_two g.2.1 (.inr g.1)
    intro i hi
    interval_cases i <;> simp [g.1, g.2.1]
  obtain ⟨n,q,_,hq,_,he,hx,hs⟩ := firstLarge g hp h
  have hnext := primeNext g hp hq he hx hs
  have et := injSeq g (ht.trans hnext.symm)
  subst t
  by_cases eq : a (n+2) = 2*p
  · exact .inr ⟨n+2,rfl,eq⟩
  left
  refine doubleNext (t := n+2) g hp hnext (.inl (hx ▸ dvd_mul_right p q)) ?_
  intro i hi e
  by_cases h1 : i = n+3
  · subst i
    omega
  by_cases h2 : i = n+2
  · exact eq (h2 ▸ e)
  exact (lt_irrefl p) (hs i (by omega) p hp (e ▸ dvd_mul_left p 2))

/-- No smaller prime can be waiting behind the first p-multiple. -/
private theorem earlierPrime (g : Greedy a) {n p q r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hx : a (n+2) = p*q) (hr : r.Prime) (hrp : r < p) :
    ∃ i < n+2, a i = r := by
  rcases hr.two_le.eq_or_lt with h | h
  · exact ⟨1, by omega, g.2.1.trans h⟩
  obtain ⟨k,b,_,hb,_,he,hk,hs⟩ := firstLarge g hr h
  have hle : k+2 ≤ n+2 := by
    by_contra! hlt
    exact hrp.asymm (hs (n+2) hlt p hp (hx ▸ dvd_mul_right p q))
  have hne : k+2 ≠ n+2 := by
    intro hEq
    have hd : p ∣ r*b := by rw [← hk, hEq, hx]; exact dvd_mul_right _ _
    rcases hp.dvd_mul.mp hd with dd|dd
    · exact hrp.not_ge (Nat.le_of_dvd hr.pos dd)
    · have hbsmall := hs (k+1) (by omega) b hb he
      exact (hbsmall.trans hrp).not_ge (Nat.le_of_dvd hb.pos dd)
  have succEq := primeNext g hr hb he hk hs
  have lt : r < p*q := hrp.trans_le (Nat.le_mul_of_pos_right p hq.pos)
  have ne : k+3 ≠ n+2 := fun e => lt.ne (succEq.symm.trans ((congrArg a e).trans hx))
  exact ⟨k+3, by omega, succEq⟩

private theorem gapPrime {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p < m ∧ m < 2*p ∧
      ∀ r : ℕ, r.Prime → r < m → r ≤ p := by
  have h4 : 4 ≤ m := by
    by_contra! h
    interval_cases m <;> exact hc (by decide)
  obtain ⟨s, hs, hs1, hs2⟩ := Nat.bertrand (m/2) (by omega)
  have hsm : s < m := by
    have : s ≠ m := by rintro rfl; contradiction
    omega
  let S := (Finset.range m).filter Nat.Prime
  have ne : S.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsm,hs⟩⟩
  have hmax := Finset.mem_filter.mp (S.max'_mem ne)
  have high : ∀ r : ℕ, r.Prime → r < m → r ≤ S.max' ne :=
    fun r hr h => S.le_max' r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hr⟩)
  have hle := high s hs hsm
  exact ⟨S.max' ne, hmax.2, by omega, Finset.mem_range.mp hmax.1, by omega, high⟩

/-- The entire doubled-prime family of the original assertion, independently
of the remaining hypotheses. -/
theorem doubled_prime_case (g : Greedy a) {r i : ℕ} (hr : r.Prime)
    (hi : a i = 2*r) : ∃ p j : ℕ, p.Prime ∧ p < 2*r ∧ a j = p ∧ i < j := by
  have nc : ¬ (2*r).Prime := by
    intro h
    rcases (Nat.dvd_prime h).mp (dvd_mul_left r 2) with u|u <;> have := hr.two_le <;> omega
  obtain ⟨p,hp,h2,hpm,hb,_⟩ := gapPrime (by have := hr.two_le; omega) nc
  obtain ⟨n,q,_,hq,_,he,hx,hs⟩ := firstLarge g hp h2
  obtain ⟨j,hj,hjr⟩ := earlierPrime g hp hq hx hr (by omega)
  refine ⟨p,n+3,hp,hpm,primeNext g hp hq he hx hs,?_⟩
  rcases double_adjacent g hr hjr with h|⟨k,hk,h⟩
  · have := injSeq g (hi.trans h.symm)
    omega
  · have := injSeq g (hi.trans h.symm)
    omega

/-- The launch forces an entire partial multiplication table in the
prefix. The coprimality test here is on k, not on k*q. -/
private theorem multiples (g : Greedy a) {p q n : ℕ} (hq : q.Prime)
    (he : q ∣ a (n+1)) (hx : a (n+2) = p*q) :
    ∀ k : ℕ, 1 ≤ k → k < p → k.Coprime (a n) → ∃ i < n+2, a i = k*q := by
  intro k hk hkp hc
  by_contra! h
  have gg := g.2.2 n
  have hkq := Nat.mul_pos hk hq.pos
  have eh : Eligible a n (k*q) := ⟨hkq,h,
    hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hkq)
      (Nat.dvd_gcd (dvd_mul_left q k) he))⟩
  have le : a (n+2) ≤ k*q := by
    refine gg.2 ⟨eh,fun h' => hc.mul_left ((gg.1.2 h').coprime_dvd_left ?_)⟩
    rw [hx]
    exact dvd_mul_left _ _
  rw [hx] at le
  exact (Nat.mul_lt_mul_of_pos_right hkp hq.pos).not_ge le

/-- When m shares a factor with the predecessor, the only way to
bypass it is for the two-step coprimality preference to be active. -/
private theorem bypass (g : Greedy a) {p q n m : ℕ} (hq : q.Prime) (hx : a (n+2) = p*q)
    (hm : 0 < m) (hmp : m < p*q) (hc : ¬m.Coprime (a (n+1)))
    (hole : ∀ i < n+2, a i ≠ m) : ¬m.Coprime (a n) ∧ ¬q ∣ a n := by
  have gg := g.2.2 n
  have eh : Eligible a n m := by
    have hpos := Nat.gcd_pos_of_pos_left (a (n+1)) hm
    change m.gcd (a (n+1)) ≠ 1 at hc
    exact ⟨hm,hole,by omega⟩
  have imp : ¬ ((∃ u, Eligible a n u ∧ u.Coprime (a n)) → m.Coprime (a n)) := by
    intro h
    have le := gg.2 ⟨eh,h⟩
    rw [hx] at le
    exact hmp.not_ge le
  simp only [Classical.not_imp] at imp
  have cop := gg.1.2 imp.1
  rw [hx] at cop
  refine ⟨imp.2, ?_⟩
  intro dvd
  exact hq.coprime_iff_not_dvd.mp (cop.coprime_dvd_left (dvd_mul_left q p)) dvd

/-- An isolated hole in the gap after p. Only the prefix ending at the
first multiple of p is needed. Every smaller value except p is present. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (p q n m : ℕ),
    p.Prime → 2 < p → p < m → m < 2*p → ¬m.Prime →
    (∀ r, r.Prime → r < m → r ≤ p) →
    (∀ r : ℕ, r.Prime → m ≠ 2*r) →
    n+2 ≤ p*p → q.Prime → q < p → q ∣ a (n+1) → a (n+2) = p*q →
    a 0 = 1 → a 1 = 2 →
    (∀ l ≤ n, IsLeast {u : ℕ | Eligible a l u ∧
      ((∃ v : ℕ, Eligible a l v ∧ v.Coprime (a l)) → u.Coprime (a l))} (a (l+2))) →
    (∀ i < n+2, ∀ r : ℕ, r.Prime → r ∣ a i → r < p) →
    (∀ k : ℕ, 1 ≤ k → k < p → k.Coprime (a n) → ∃ i < n+2, a i = k*q) →
    (∀ b : ℕ, 1 ≤ b → b < m → b ≠ p → ∃ i < n+2, a i = b) →
    m.Coprime (a (n+1)) → ∃ i < n+2, a i = m

/-- The two-step obstruction. Both predecessors meet the hole, but the
prime used to introduce p must be absent from the older predecessor. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (p q n m : ℕ),
    p.Prime → 2 < p → p < m → m < 2*p → ¬m.Prime →
    (∀ r, r.Prime → r < m → r ≤ p) →
    (∀ r : ℕ, r.Prime → m ≠ 2*r) →
    n+2 ≤ p*p → q.Prime → q < p → q ∣ a (n+1) → a (n+2) = p*q →
    a 0 = 1 → a 1 = 2 →
    (∀ l ≤ n, IsLeast {u : ℕ | Eligible a l u ∧
      ((∃ v : ℕ, Eligible a l v ∧ v.Coprime (a l)) → u.Coprime (a l))} (a (l+2))) →
    (∀ i < n+2, ∀ r : ℕ, r.Prime → r ∣ a i → r < p) →
    (∀ k : ℕ, 1 ≤ k → k < p → k.Coprime (a n) → ∃ i < n+2, a i = k*q) →
    (∀ b : ℕ, 1 ≤ b → b < m → b ≠ p → ∃ i < n+2, a i = b) →
    ¬m.Coprime (a (n+1)) → ¬m.Coprime (a n) → ¬q ∣ a n →
    ∃ i < n+2, a i = m

/-- The two finite-prefix tests imply more than the record claim: every
composite occurs, with a later smaller prime. The induction is on the
integer itself; no assumption of surjectivity is required. -/
theorem coverage (isolated : H1) (blocked : H2) (g : Greedy a)
    (m : ℕ) (hm : 1 < m) (hc : ¬m.Prime) :
    ∃ i j : ℕ, a i = m ∧ i < j ∧ (a j).Prime ∧ a j < m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p,hp,h2,hpm,hm2,most⟩ := gapPrime hm hc
    obtain ⟨n,q,bnd,hq,hqp,he,hx,hs⟩ := firstLarge g hp h2
    have hnext := primeNext g hp hq he hx hs
    have large : m < p*q := hm2.trans_le (by
      rw [mul_comm 2]
      exact Nat.mul_le_mul_left p hq.two_le)
    have prior : ∀ r : ℕ, r.Prime → r < p → ∃ i < n+2, a i = r :=
      fun _ hr h => earlierPrime g hp hq hx hr h
    have covered : ∀ b : ℕ, 1 ≤ b → b < m → b ≠ p → ∃ i < n+2, a i = b := by
      intro b hb hbm hbp
      rcases hb.eq_or_lt with e|hlt
      · exact ⟨0,by omega,g.1.trans e⟩
      by_cases hpr : b.Prime
      · exact prior b hpr (lt_of_le_of_ne (most b hpr hbm) hbp)
      obtain ⟨i,j,hi,hij,hj,hjb⟩ := ih b hbm hlt hpr
      have hjp := most _ hj (hjb.trans hbm)
      have hle : j ≤ n+3 := by
        rcases hjp.eq_or_lt with eq | lt
        · exact (injSeq g (eq.trans hnext.symm)).le
        obtain ⟨u,hu,hu'⟩ := prior _ hj lt
        have := injSeq g hu'
        omega
      have diff : i ≠ n+2 := by
        intro e
        rw [e, hx] at hi
        omega
      exact ⟨i, by omega, hi⟩
    have found : ∃ i < n+2, a i = m := by
      by_contra! miss
      have nodbl : ∀ r : ℕ, r.Prime → m ≠ 2*r := by
        intro r hr e
        have hrp : r < p := by omega
        obtain ⟨k,hk,hkr⟩ := prior r hr hrp
        rcases double_adjacent g hr hkr with adj|⟨u,hu,adj⟩
        · have ee := adj.trans e.symm
          have ne : k+1 ≠ n+2 := by
            intro e'
            rw [e', hx] at ee
            omega
          exact miss _ (by omega : k+1 < n+2) ee
        · exact miss u (by omega) (adj.trans e.symm)
      have table := multiples g hq he hx
      by_cases co : m.Coprime (a (n+1))
      · obtain ⟨i,hi,e⟩ := isolated a p q n m hp h2 hpm hm2 hc most nodbl bnd
          hq hqp he hx g.1 g.2.1 (fun l _ => g.2.2 l) hs table covered co
        exact miss i hi e
      · obtain ⟨shared,free⟩ := bypass g hq hx (by omega) large co miss
        obtain ⟨i,hi,e⟩ := blocked a p q n m hp h2 hpm hm2 hc most nodbl bnd
          hq hqp he hx g.1 g.2.1 (fun l _ => g.2.2 l) hs table covered co shared free
        exact miss i hi e
    obtain ⟨i,hi,eq⟩ := found
    exact ⟨i,n+3,eq,by omega,hnext ▸ hp,hnext ▸ hpm⟩

theorem main : H1 → H2 → OMA.R_oeis_a352189_R1.H2 := by
  intro h1 h2 a g m i hm hc h
  obtain ⟨k,j,e,hlt,hj,hjm⟩ := coverage h1 h2 g m hm hc
  have hi := injSeq g (e.trans h.symm)
  exact ⟨a j,j,hj,hjm,rfl,by omega⟩

end OMA.R_oeis_a352189_R1_H2_R1

