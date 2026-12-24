import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R3

-- Credit: @Cameron-Lyons

/-
# Prime divisors in short intervals

For the first hypothesis in the reduction by @simondev-yt-bot.
The use of several strides and of residue collisions for a fixed ratio is
from their 2026-12-11 desk notes on Grimm's conjecture. See also M. Ross,
"Prime-Stride Incidence Bounds and Grimm's Conjecture", section 2,
https://zenodo.org/records/25248921.

We prove the stronger bound N D⁵ ≤ 3,136,000 k² for N rows.
The constant 4,000,000,000 in H1 then follows by monotonicity.

Use every small integer stride. In each residue class within a short block
all but the two largest elements start a triple. A pair of positive
coefficients records the offsets. For fixed coefficients the last two
elements recover the whole record, including the stride. In particular,
a distance at most k has at most one prime divisor larger than √k.
-/

open Finset
open scoped Classical
namespace GrimmInterval

def Rows (G : Finset ℕ) (p : ℕ) : Finset ℕ := G.filter (p ∣ ·)

structure Setup (G P : Finset ℕ) (n k L D : ℕ) : Prop where
  bounds : ∀ x ∈ G, n ≤ x ∧ x ≤ n + k
  primes : ∀ p ∈ P, p.Prime ∧ L ≤ p ∧ p ≤ k
  cut : k < L * L
  dpos : 0 < D
  size : D ≤ G.card
  many : P.card ≤ 4 * G.card
  deg : ∀ x ∈ G, D ≤ (P.filter fun p => p ∣ x).card

variable {G P : Finset ℕ} {n k L D : ℕ}

theorem uniquePrime (s : Setup G P n k L D) {p q u : ℕ}
    (hp : p ∈ P) (hq : q ∈ P) (hu : 0 < u) (hk : u ≤ k)
    (hd : p ∣ u) (he : q ∣ u) : p = q := by
  by_contra h
  have cp := (Nat.coprime_primes (s.primes p hp).1 (s.primes q hq).1).mpr h
  have t := Nat.le_of_dvd hu (cp.mul_dvd_of_dvd_of_dvd hd he)
  exact (Nat.not_le_of_gt s.cut)
    ((Nat.mul_le_mul (s.primes p hp).2.1 (s.primes q hq).2.1).trans (t.trans hk))

theorem totalQuot (s : Setup G P n k L D) : (∑ p ∈ P, k / p) ≤ k := by
  let A := P.sigma fun p => Icc 1 (k / p)
  have h : A.card ≤ (Icc 1 k).card := by
    have bd (p i : ℕ) (hp : p ∈ P) (hi : i ∈ Icc 1 (k / p)) :
        0 < i * p ∧ i * p ≤ k :=
      ⟨Nat.mul_pos (mem_Icc.mp hi).1 (s.primes p hp).1.pos,
        (Nat.le_div_iff_mul_le (s.primes p hp).1.pos).mp (mem_Icc.mp hi).2⟩
    apply card_le_card_of_injOn (fun u : (p : ℕ) × ℕ => u.2 * u.1)
    · rintro ⟨p,i⟩ hpi
      obtain ⟨hp, hi⟩ := mem_sigma.mp hpi
      exact mem_Icc.mpr (bd p i hp hi)
    · rintro ⟨p,i⟩ hpi ⟨q,j⟩ hqj he
      obtain ⟨hp, hi⟩ := mem_sigma.mp hpi
      obtain ⟨hq, hj⟩ := mem_sigma.mp hqj
      change i * p = j * q at he
      obtain ⟨hpos, hle⟩ := bd p i hp hi
      have hqp : q ∣ i * p := he.symm ▸ dvd_mul_left q j
      obtain rfl := uniquePrime s hp hq hpos hle (dvd_mul_left p i) hqp
      obtain rfl := Nat.eq_of_mul_eq_mul_right (s.primes p hp).1.pos he
      rfl
  simpa [A, card_sigma, Nat.card_Icc] using h

theorem rowBound (s : Setup G P n k L D) {p : ℕ} (hp : p ∈ P) :
    (Rows G p).card ≤ k / p + 2 := by
  have pp := (s.primes p hp).1.pos
  have span (x : ℕ) (hx : x ∈ Rows G p) :
      n / p ≤ x / p ∧ x / p ≤ n / p + k / p + 1 := by
    obtain ⟨h1,h2⟩ := s.bounds x (mem_filter.mp hx).1
    refine ⟨Nat.div_le_div_right h1, ?_⟩
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul pp]
    have ha : n < n / p * p + p := Nat.lt_div_mul_add pp
    have hb : k < k / p * p + p := Nat.lt_div_mul_add pp
    rw [Nat.succ_mul, Nat.add_mul, Nat.add_mul]
    omega
  have h : (Rows G p).card ≤ (Icc (n / p) (n / p + k / p + 1)).card := by
    apply card_le_card_of_injOn (· / p)
    · exact fun x hx => mem_Icc.mpr (span x hx)
    · intro x hx y hy he
      change x / p = y / p at he
      rw [← Nat.mul_div_cancel' (mem_filter.mp hx).2, he, Nat.mul_div_cancel' (mem_filter.mp hy).2]
  rw [Nat.card_Icc, Nat.add_assoc (n / p) (k / p), Nat.add_assoc (n / p),
    Nat.add_sub_cancel_left] at h
  exact h

theorem totalRows (s : Setup G P n k L D) :
    G.card * D ≤ ∑ p ∈ P, (Rows G p).card := by
  calc
    G.card * D = ∑ _x ∈ G, D := by simp
    _ ≤ ∑ x ∈ G, (P.filter fun p => p ∣ x).card := sum_le_sum s.deg
    _ = _ := by
      simp only [Rows, card_filter]
      rw [sum_comm]

theorem totalBound (s : Setup G P n k L D) : G.card * D ≤ 3*k := by
  apply (totalRows s).trans
  calc
    _ ≤ ∑ p ∈ P, 3 * (k / p) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpp,_,hpk⟩ := s.primes p hp
      have h1 : 1 ≤ k / p := (Nat.le_div_iff_mul_le hpp.pos).mpr (by simpa)
      have h2 := rowBound s hp
      omega
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left 3 (totalQuot s)

end GrimmInterval

/- Residue pair counts for two different multipliers. -/

open Finset
open scoped Classical
namespace GrimmInterval

variable {G P : Finset ℕ} {n k L D : ℕ}

def pairs (G : Finset ℕ) (q b a : ℕ) : Finset (ℕ × ℕ) :=
  (G ×ˢ G).filter fun u => b * u.1 ≡ a * u.2 [MOD q]

def fiberSize (G : Finset ℕ) (q a r : ℕ) : ℕ :=
  (G.filter fun y => a * y % q = r).card

theorem expandPairs (G : Finset ℕ) {q : ℕ} (hq : 0 < q) (b a : ℕ) :
    (pairs G q b a).card = ∑ r ∈ range q, fiberSize G q b r * fiberSize G q a r := by
  let f := fun u : ℕ × ℕ => b * u.1 % q
  have h : (pairs G q b a).filter (fun u => f u ∈ range q) = pairs G q b a :=
    filter_true_of_mem fun u _ => mem_range.mpr (Nat.mod_lt _ hq)
  conv_lhs => rw [← h, ← sum_card_fiberwise_eq_card_filter]
  refine sum_congr rfl fun r _ => ?_
  unfold fiberSize
  rw [← card_product]
  apply congrArg Finset.card
  ext ⟨y,z⟩
  simp only [pairs, mem_filter, mem_product, f]
  unfold Nat.ModEq
  aesop

theorem samePairs {q b : ℕ} (hq : q.Prime) (hb : 0 < b) (h : b < q) (G : Finset ℕ) :
    pairs G q b b = pairs G q 1 1 := by
  have cop := hq.coprime_iff_not_dvd.mpr (fun hq' => (Nat.not_le_of_gt h) (Nat.le_of_dvd hb hq'))
  ext ⟨y,z⟩
  simp only [pairs, mem_filter, one_mul]
  exact and_congr_right fun _ => ⟨Nat.ModEq.cancel_left_of_coprime cop, Nat.ModEq.mul_left b⟩

theorem pairBound {q b a : ℕ} (hq : q.Prime) (ha : 0 < a) (hab : a < b) (hb : b < q)
    (G : Finset ℕ) : (pairs G q b a).card ≤ (pairs G q 1 1).card := by
  have step : 2 * (pairs G q b a).card ≤ (pairs G q b b).card + (pairs G q a a).card := by
    simp only [expandPairs G hq.pos, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro r _
    nlinarith [sq_nonneg ((fiberSize G q b r : ℤ) - fiberSize G q a r)]
  rw [samePairs hq (ha.trans hab) hb, samePairs hq ha (hab.trans hb)] at step
  omega

theorem totalPairs (s : Setup G P n k L D) :
    ∑ q ∈ P, (pairs G q 1 1).card ≤ 5 * G.card ^ 2 := by
  let mult := fun u : ℕ × ℕ => (P.filter fun q => u.1 ≡ u.2 [MOD q]).card
  have small {y z : ℕ} (hy : y ∈ G) (hz : z ∈ G) (hlt : y < z) :
      mult (y,z) ≤ 1 := by
    apply card_le_one_iff.mpr
    intro p q hp hq
    have hb := s.bounds y hy
    have hc := s.bounds z hz
    exact uniquePrime s (mem_filter.mp hp).1 (mem_filter.mp hq).1
      (show 0 < z - y by omega) (by omega)
      ((Nat.modEq_iff_dvd' hlt.le).mp (mem_filter.mp hp).2)
      ((Nat.modEq_iff_dvd' hlt.le).mp (mem_filter.mp hq).2)
  have row (y : ℕ) (hy : y ∈ G) :
      (∑ z ∈ G, mult (y,z)) ≤ G.card + P.card := by
    calc
      _ ≤ ∑ z ∈ G, (1 + if y = z then P.card else 0) := by
        refine sum_le_sum fun z hz => ?_
        rcases lt_trichotomy y z with h|rfl|h
        · simp [h.ne, small hy hz h]
        · rw [if_pos rfl]
          exact (card_filter_le _ _).trans (Nat.le_add_left P.card 1)
        · have e : mult (y,z) = mult (z,y) := by
            apply congrArg Finset.card
            apply filter_congr
            intro q _
            exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
          simpa [h.ne',e] using small hz hy h
      _ = _ := by simp [sum_add_distrib, hy]
  calc
    _ = ∑ u ∈ G ×ˢ G, mult u := by
      simp only [pairs, mult, card_filter, one_mul]
      rw [sum_comm]
    _ = ∑ y ∈ G, ∑ z ∈ G, mult (y,z) := sum_product ..
    _ ≤ ∑ _y ∈ G, (G.card + P.card) := sum_le_sum row
    _ = G.card * (G.card + P.card) := by simp
    _ ≤ G.card * (G.card + 4 * G.card) := by gcongr; exact s.many
    _ = 5 * G.card ^ 2 := by ring

end GrimmInterval

/- Two later elements in a small block give a pair of offsets. -/

open Finset
open scoped Classical
namespace GrimmInterval

variable {G P : Finset ℕ} {n k L D H p t x y : ℕ}

def slopes (H L : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 H ×ˢ Icc 1 H).filter fun c => c.1 < c.2 ∧ c.2 < L

def triple (G : Finset ℕ) (p t x : ℕ) (c : ℕ × ℕ) : Prop :=
  x + c.1 * (t*p) ∈ G ∧ x + c.2 * (t*p) ∈ G

noncomputable def starts (G : Finset ℕ) (H L p t : ℕ) : Finset ℕ :=
  (Rows G p).filter fun x => ∃ c ∈ slopes H L, triple G p t x c

def cell (n H p t x : ℕ) : ℕ × ℕ :=
  (x / p % t, (x - n) / (H * (t*p)))

theorem cellStep (s : Setup G P n k L D) (hp : p ∈ P) (ht : 0 < t)
    (hH : 0 < H) (hx : x ∈ Rows G p) (hy : y ∈ Rows G p)
    (hc : cell n H p t x = cell n H p t y) (hlt : x < y) :
    ∃ a ∈ Icc 1 H, a < L ∧ y = x + a * (t*p) := by
  have pp := (s.primes p hp).1.pos
  obtain ⟨hGx, hdx⟩ := mem_filter.mp hx
  obtain ⟨hGy, hdy⟩ := mem_filter.mp hy
  obtain ⟨hlx, _⟩ := s.bounds x hGx
  obtain ⟨hly, huy⟩ := s.bounds y hGy
  have hm : x / p ≡ y / p [MOD t] := congrArg Prod.fst hc
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' (Nat.div_le_div_right hlt.le)).mp hm
  have hdiff : y - x = a * (t*p) := by
    calc
      _ = p * (y / p - x / p) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_div_cancel' hdy, Nat.mul_div_cancel' hdx]
      _ = _ := by rw [ha]; ring
  have htup : y - x ≤ k := by omega
  have ha0 : 0 < a := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hdiff
    omega
  have haL : a < L := by
    by_contra! h
    have h1 := (s.primes p hp).2.1
    have h2 : p ≤ t*p := by simpa using Nat.mul_le_mul_right p ht
    exact (Nat.not_le_of_gt s.cut)
      ((Nat.mul_le_mul h (h1.trans h2)).trans (hdiff ▸ htup))
  have hlen : 0 < H * (t*p) := by positivity
  have hblk : (x-n) / (H * (t*p)) = (y-n) / (H * (t*p)) := congrArg Prod.snd hc
  have hlow := Nat.div_mul_le_self (x-n) (H * (t*p))
  have htop : y - n < (y-n) / (H * (t*p)) * (H * (t*p)) + H * (t*p) :=
    Nat.lt_div_mul_add hlen
  rw [← hblk] at htop
  have haH : a < H := Nat.lt_of_mul_lt_mul_right (show a * (t*p) < H * (t*p) by omega)
  exact ⟨a, mem_Icc.mpr ⟨ha0,haH.le⟩, haL, by omega⟩

theorem cellTriple (s : Setup G P n k L D) (hp : p ∈ P) (ht : 0 < t)
    (hH : 0 < H) {z : ℕ} (hx : x ∈ Rows G p) (hy : y ∈ Rows G p) (hz : z ∈ Rows G p)
    (hc : cell n H p t x = cell n H p t y) (hc' : cell n H p t x = cell n H p t z)
    (hxy : x < y) (hyz : y < z) : x ∈ starts G H L p t := by
  obtain ⟨a,ha,_,ea⟩ := cellStep s hp ht hH hx hy hc hxy
  obtain ⟨b,hb,hbL,eb⟩ := cellStep s hp ht hH hx hz hc' (hxy.trans hyz)
  have hab : a < b := Nat.lt_of_mul_lt_mul_right (show a * (t*p) < b * (t*p) by omega)
  refine mem_filter.mpr ⟨hx, (a,b), mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩, hab,hbL⟩, ?_⟩
  rw [triple]
  change x + a * (t*p) ∈ G ∧ x + b * (t*p) ∈ G
  rw [← ea, ← eb]
  exact ⟨(mem_filter.mp hy).1,(mem_filter.mp hz).1⟩

theorem atMostTwo {A : Finset ℕ} (h : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z → False) :
    A.card ≤ 2 := by
  by_contra! hbad
  obtain ⟨a,ha,b,hb,c,hc,h1,h2,h3⟩ := two_lt_card.mp hbad
  rcases lt_or_gt_of_ne h1 with ab | ba
  · rcases lt_or_gt_of_ne h3 with bc | cb
    · exact h a ha b hb c hc ab bc
    rcases lt_or_gt_of_ne h2 with ac | ca
    · exact h a ha c hc b hb ac cb
    · exact h c hc a ha b hb ca ab
  · rcases lt_or_gt_of_ne h2 with ac | ca
    · exact h b hb a ha c hc ba ac
    rcases lt_or_gt_of_ne h3 with bc | cb
    · exact h b hb c hc a ha bc ca
    · exact h c hc b hb a ha cb ba

theorem cellCount (s : Setup G P n k L D) (hp : p ∈ P) (ht : 0 < t)
    (hH : 0 < H) :
    (Rows G p).card ≤ (starts G H L p t).card + 2 * (t * (k / (H * (t*p)) + 1)) := by
  let B := Rows G p \ starts G H L p t
  let C := range t ×ˢ range (k / (H * (t*p)) + 1)
  have each (c : ℕ × ℕ) : (B.filter fun x => cell n H p t x = c).card ≤ 2 := by
    refine atMostTwo ?_
    intro x hx y hy z hz hxy hyz
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨hxr,hxs⟩ := mem_sdiff.mp hx
    exact hxs (cellTriple s hp ht hH hxr (mem_sdiff.mp hy).1 (mem_sdiff.mp hz).1
      (hx'.trans hy'.symm) (hx'.trans hz'.symm) hxy hyz)
  have hall : B.filter (fun x => cell n H p t x ∈ C) = B := by
    refine filter_true_of_mem fun x hx => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ ht), ?_⟩
    have hbound := (s.bounds x (mem_filter.mp (mem_sdiff.mp hx).1).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show x - n ≤ k by omega)))
  have hB : B.card ≤ C.card * 2 := by
    conv_lhs => rw [← hall, ← sum_card_fiberwise_eq_card_filter]
    simpa using (sum_le_card_nsmul C (fun c => (B.filter fun x => cell n H p t x = c).card)
      2 fun c _ => each c)
  have ht' : B.card + (starts G H L p t).card = (Rows G p).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  simp only [C, card_product, card_range] at hB
  omega

end GrimmInterval

/- Counting triples over the prime and the stride. -/

open Finset
open scoped Classical
namespace GrimmInterval

variable {G P : Finset ℕ} {n k L D H p t : ℕ}

def dense (G P : Finset ℕ) (k H : ℕ) : Finset ℕ :=
  P.filter fun p => 8 ≤ (Rows G p).card ∧ 8 * (k/p) ≤ H * (Rows G p).card

abbrev RecIx := (_p : ℕ) × (_t : ℕ) × ℕ

noncomputable def records (G P : Finset ℕ) (H L : ℕ) : Finset RecIx :=
  P.sigma fun p => (Icc 1 ((Rows G p).card / 8)).sigma fun t => starts G H L p t

/-- At least half of the incidences remain after dropping primes whose rows
are too few or too spread out to furnish short triples. -/
theorem denseSum (s : Setup G P n k L D) (hD : 128 ≤ D) (hH : 0 < H)
    (hscale : 32 * k ≤ H * (G.card * D)) :
    G.card * D ≤ 2 * ∑ p ∈ dense G P k H, (Rows G p).card := by
  let m := fun p => (Rows G p).card
  have step (p : ℕ) (hp : p ∈ P) :
      H * m p ≤ H * (if 8 ≤ m p ∧ 8 * (k/p) ≤ H * m p then m p else 0) +
        (H * 8 + 8 * (k/p)) := by
    split
    · omega
    · by_cases h : 8 ≤ m p
      · omega
      · have := Nat.mul_le_mul_left H (show m p ≤ 8 by omega)
        omega
  have ht := sum_le_sum step
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at ht
  have hsum : H * (G.card * D) ≤
      H * (∑ p ∈ dense G P k H, (Rows G p).card) + (H * (8 * P.card) + 8*k) := by
    apply (Nat.mul_le_mul_left H (totalRows s)).trans
    unfold dense
    rw [sum_filter]
    apply ht.trans
    apply Nat.add_le_add_left
    have hq := Nat.mul_le_mul_left 8 (totalQuot s)
    rw [mul_comm P.card 8]
    exact Nat.add_le_add_left hq _
  have hsize : 4 * (8 * P.card) ≤ G.card * D := by
    have h1 := s.many
    have h2 := Nat.mul_le_mul_left G.card hD
    omega
  have hh : 4 * (H * (8 * P.card)) ≤ H * (G.card * D) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left H hsize
  apply Nat.le_of_mul_le_mul_left _ hH
  rw [mul_left_comm H 2]
  omega

theorem manyStarts (s : Setup G P n k L D) (hp : p ∈ P) (hH : 0 < H)
    (hd : 8 * (k / p) ≤ H * (Rows G p).card)
    (ht : t ∈ Icc 1 ((Rows G p).card / 8)) :
    (Rows G p).card ≤ 2 * (starts G H L p t).card := by
  have h0 := (s.primes p hp).1.pos
  obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
  let b := k / (H * (t*p))
  have h1 : H * (t*b) ≤ k/p := by
    rw [Nat.le_div_iff_mul_le h0, show H * (t*b) * p = b * (H * (t*p)) by ring]
    exact Nat.div_mul_le_self _ _
  have h2 : 8 * (t*b) ≤ (Rows G p).card := by
    apply Nat.le_of_mul_le_mul_left _ hH
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left 8 h1).trans hd
  have hc := cellCount s hp ht1 hH
  change (Rows G p).card ≤ (starts G H L p t).card + 2 * (t * (b + 1)) at hc
  rw [Nat.mul_add, Nat.mul_one] at hc
  omega

theorem perPrime (s : Setup G P n k L D) (hH : 0 < H) (hp : p ∈ dense G P k H) :
    (Rows G p).card ^ 2 ≤
      32 * ∑ t ∈ Icc 1 ((Rows G p).card / 8), (starts G H L p t).card := by
  obtain ⟨hp,h8,hd⟩ := mem_filter.mp hp
  let m := (Rows G p).card
  have ha : m ≤ 16 * (m/8) := by change 8 ≤ m at h8; omega
  have hb : (m/8) * m ≤ 2 * ∑ t ∈ Icc 1 (m/8), (starts G H L p t).card := by
    have h := sum_le_sum (s := Icc 1 (m/8)) (fun t ht => manyStarts s hp hH hd ht)
    rw [sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, ← mul_sum] at h
    exact h
  calc
    _ = m * m := sq m
    _ ≤ 16 * (m/8) * m := Nat.mul_le_mul_right m ha
    _ = 16 * ((m/8) * m) := mul_assoc ..
    _ ≤ 16 * (2 * ∑ t ∈ Icc 1 (m/8), (starts G H L p t).card) := Nat.mul_le_mul_left 16 hb
    _ = _ := by rw [← mul_assoc]; rfl

theorem lower (s : Setup G P n k L D) (hD : 128 ≤ D) (hH : 0 < H)
    (hscale : 32*k ≤ H * (G.card * D)) :
    G.card * D ^ 2 ≤ 512 * (records G P H L).card := by
  let Q := dense G P k H
  let m := fun p => (Rows G p).card
  have hQ : Q ⊆ P := filter_subset _ _
  have hcard := (card_le_card hQ).trans s.many
  have cauchy : (∑ p ∈ Q, m p)^2 ≤ Q.card * ∑ p ∈ Q, m p ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq Q (fun _ => (1 : ℕ)) m
  have sub : (∑ p ∈ Q, m p ^ 2) ≤ 32 * (records G P H L).card := by
    simp only [records, card_sigma]
    rw [mul_sum]
    exact (sum_le_sum fun p hp => perPrime s hH hp).trans
      (sum_le_sum_of_subset hQ)
  apply Nat.le_of_mul_le_mul_left _ (s.dpos.trans_le s.size)
  calc
    _ = (G.card * D)^2 := by ring
    _ ≤ (2 * ∑ p ∈ Q, m p)^2 := Nat.pow_le_pow_left (denseSum s hD hH hscale) _
    _ = 4 * (∑ p ∈ Q, m p)^2 := by rw [mul_pow]; rfl
    _ ≤ 4 * ((4 * G.card) * (32 * (records G P H L).card)) :=
      Nat.mul_le_mul_left _ (cauchy.trans (Nat.mul_le_mul hcard sub))
    _ = _ := by ring

end GrimmInterval

/- For a fixed slope the two last entries determine a record. -/

open Finset
open scoped Classical
namespace GrimmInterval

variable {G P : Finset ℕ} {n k L D H p t x a b q : ℕ}

noncomputable def slice (G P : Finset ℕ) (H L : ℕ) (c : ℕ × ℕ) : Finset RecIx :=
  (records G P H L).filter fun u => triple G u.1 u.2.1 u.2.2 c

def endpoints (a b : ℕ) (u : RecIx) : ℕ × ℕ :=
  (u.2.2 + a * (u.2.1 * u.1), u.2.2 + b * (u.2.1 * u.1))

theorem memRecord {u : RecIx} (h : u ∈ records G P H L) :
    u.1 ∈ P ∧ 0 < u.2.1 ∧ u.2.2 ∈ G ∧
      ∃ c ∈ slopes H L, triple G u.1 u.2.1 u.2.2 c := by
  obtain ⟨hp,htx⟩ := mem_sigma.mp h
  obtain ⟨ht,hx⟩ := mem_sigma.mp htx
  obtain ⟨hx,hc⟩ := mem_filter.mp hx
  exact ⟨hp,(mem_Icc.mp ht).1,(mem_filter.mp hx).1,hc⟩

theorem spanBound (s : Setup G P n k L D) (ha : 0 < a) {u : RecIx}
    (h : u ∈ slice G P H L (a,b)) : 0 < u.2.1 * u.1 ∧ u.2.1 * u.1 ≤ k := by
  obtain ⟨hr,hc⟩ := mem_filter.mp h
  obtain ⟨hp,ht,hx,_⟩ := memRecord hr
  have h1 := (s.bounds _ hx).1
  have h2 : u.2.2 + a * (u.2.1 * u.1) ≤ n + k := (s.bounds _ hc.1).2
  have h3 : u.2.1 * u.1 ≤ a * (u.2.1 * u.1) := by
    simpa using Nat.mul_le_mul_right (u.2.1 * u.1) ha
  exact ⟨Nat.mul_pos ht (s.primes _ hp).1.pos,by omega⟩

theorem endInjective (s : Setup G P n k L D) (ha : 0 < a) (hab : a < b) :
    Set.InjOn (endpoints a b) ↑(slice G P H L (a,b)) := by
  rintro ⟨p,t,x⟩ hu ⟨q,w,z⟩ hv he
  have hp : p ∈ P := (memRecord (mem_filter.mp hu).1).1
  have hq : q ∈ P := (memRecord (mem_filter.mp hv).1).1
  have h1 : x + a * (t*p) = z + a * (w*q) := congrArg Prod.fst he
  have h2 : x + b * (t*p) = z + b * (w*q) := congrArg Prod.snd he
  have h3 : t*p = w*q := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hab)
    rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib]
    omega
  obtain ⟨h4,h5⟩ := spanBound s ha hu
  have hq' : q ∣ t*p := h3.symm ▸ dvd_mul_left q w
  obtain rfl := uniquePrime s hp hq h4 h5 (dvd_mul_left p t) hq'
  obtain rfl := Nat.eq_of_mul_eq_mul_right (s.primes p hp).1.pos h3
  have heq : x = z := by omega
  subst z
  rfl

theorem endMod {u : RecIx} (hq : q ∣ u.2.2) (a b : ℕ) :
    b * (endpoints a b u).1 ≡ a * (endpoints a b u).2 [MOD q] := by
  have h := Nat.modEq_zero_iff_dvd.mpr hq
  let d := u.2.1 * u.1
  change b * (u.2.2 + a*d) ≡ a * (u.2.2 + b*d) [MOD q]
  calc
    _ ≡ b * (0 + a*d) [MOD q] := (h.add_right _).mul_left b
    _ = a * (0 + b*d) := by ring
    _ ≡ a * (u.2.2 + b*d) [MOD q] := (h.symm.add_right _).mul_left a

theorem oneSlope (s : Setup G P n k L D) {c : ℕ × ℕ} (hc : c ∈ slopes H L) :
    D * (slice G P H L c).card ≤ 5 * G.card ^ 2 := by
  rcases c with ⟨a,b⟩
  obtain ⟨hm,hab,hb⟩ := mem_filter.mp hc
  have ha : 0 < a := (mem_Icc.mp (mem_product.mp hm).1).1
  let S := slice G P H L (a,b)
  calc
    _ = ∑ _u ∈ S, D := by simp [S,mul_comm]
    _ ≤ ∑ u ∈ S, (P.filter fun r => r ∣ u.2.2).card :=
      sum_le_sum fun u hu => s.deg _ (memRecord (mem_filter.mp hu).1).2.2.1
    _ = ∑ r ∈ P, (S.filter fun u => r ∣ u.2.2).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ r ∈ P, (pairs G r 1 1).card := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨hrp,hrL,_⟩ := s.primes r hr
      apply le_trans _ (pairBound hrp ha hab (hb.trans_le hrL) G)
      apply card_le_card_of_injOn (endpoints a b)
      · intro u hu
        obtain ⟨hs,hd⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp hs).2, endMod hd a b⟩
      · exact fun _ hu _ hv he =>
          endInjective s ha hab (mem_filter.mp hu).1 (mem_filter.mp hv).1 he
    _ ≤ _ := totalPairs s

theorem upper (s : Setup G P n k L D) :
    D * (records G P H L).card ≤ H ^ 2 * (5 * G.card ^ 2) := by
  have hsub : records G P H L ⊆ (slopes H L).biUnion (slice G P H L) := by
    intro u hu
    obtain ⟨c,hc,ht⟩ := (memRecord hu).2.2.2
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨hu,ht⟩⟩
  have hs : (slopes H L).card ≤ H ^ 2 := by
    unfold slopes
    apply (card_filter_le _ _).trans
    simp [card_product, Nat.card_Icc, sq]
  apply le_trans (Nat.mul_le_mul_left D ((card_le_card hsub).trans card_biUnion_le))
  rw [mul_sum]
  apply (sum_le_sum fun c hc => oneSlope s hc).trans
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hs

end GrimmInterval

/- Combining the two counts with a choice of block size. -/

open Finset
open scoped Classical
namespace GrimmInterval

variable {G P : Finset ℕ} {n k L D : ℕ}

theorem arithmetic (s : Setup G P n k L D) :
    G.card * D^5 ≤ 3136000 * k^2 := by
  have hpos := s.dpos.trans_le s.size
  have hd := Nat.mul_pos hpos s.dpos
  have ht := totalBound s
  by_cases hD : 128 ≤ D
  · let H := 32*k / (G.card * D) + 1
    have hH : 0 < H := Nat.succ_pos _
    have hs : 32*k ≤ H * (G.card * D) := by
      rw [mul_comm H]
      exact (Nat.lt_mul_div_succ (32*k) hd).le
    have hs' : H * (G.card * D) ≤ 35*k := by
      have h := Nat.div_mul_le_self (32*k) (G.card * D)
      unfold H
      rw [Nat.add_mul, one_mul]
      omega
    have h3 : D^3 ≤ 2560 * H^2 * G.card := by
      apply Nat.le_of_mul_le_mul_left _ hpos
      calc
        _ = D * (G.card * D^2) := by ring
        _ ≤ D * (512 * (records G P H L).card) := Nat.mul_le_mul_left _ (lower s hD hH hs)
        _ = 512 * (D * (records G P H L).card) := mul_left_comm ..
        _ ≤ 512 * (H^2 * (5 * G.card^2)) := Nat.mul_le_mul_left _ (upper s)
        _ = _ := by ring
    calc
      _ = (G.card * D^2) * D^3 := by ring
      _ ≤ (G.card * D^2) * (2560 * H^2 * G.card) := Nat.mul_le_mul_left _ h3
      _ = 2560 * (H * (G.card * D))^2 := by ring
      _ ≤ 2560 * (35*k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs' _)
      _ = 3136000 * k^2 := by ring
  · have hd2 : D^2 ≤ 3*k := by
      rw [sq]
      exact (Nat.mul_le_mul_right D s.size).trans ht
    have hb : D^2 ≤ 128^2 := Nat.pow_le_pow_left (Nat.le_of_not_ge hD) _
    calc
      _ = (G.card * D) * D^2 * D^2 := by ring
      _ ≤ 3*k * (3*k) * 128^2 := Nat.mul_le_mul (Nat.mul_le_mul ht hd2) hb
      _ = 147456 * k^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end GrimmInterval

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2_H2_R3.H1 := by
  intro G P n k L D _hn hg hp hL hd hsize hP hdeg
  have h := GrimmInterval.arithmetic (n := n) (P := P) (L := L) (G := G) (k := k) (D := D)
    ⟨hg,hp,hL,hd,hsize,hP,hdeg⟩
  exact h.trans (Nat.mul_le_mul_right _ (by decide))
