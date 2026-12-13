import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1
-- Credit: @connoranderson

/-! # Odd integers below 10²¹ with first prime factors 3, 5, 23 and 41

The proper divisors of 5175 realize every subset sum between 23 and their
total minus 23. Lift this property through multiplication by p using a small
set of divisors prime to p for a residue and a scaled old subset for the rest.
For the five successive primes the required bounds follow from the size cap.

The abundance t of a weird number in this family must be 2, 7, 11 or 22.
Write n = u*r with u the first five prime powers. Since 3 does not divide
σ(u), the exponents on 23 and 41 are at least two. Thus the fifth prime
is below 360 and the least prime of r is at most 600.

For each possible u the kernel checks either a large common factor or
2*u*A = σ(u)*B + g, giving g*r + A*t = σ(u)*j with j below 20.
A small-prime sieve and the size inequalities leave six cases. Each has
a prime dividing n exactly once whose successor does not divide 2*n+t.
-/

open Finset Nat
namespace WeirdPrefix

def hits (S : Finset ℕ) (t : ℕ) := ∃ T ⊆ S, ∑ i ∈ T, i = t

def rich (S : Finset ℕ) :=
  ∀ t : ℕ, 23 ≤ t → t+23 ≤ ∑ i ∈ S, i → hits S t

lemma flip {S : Finset ℕ} {t : ℕ} (h : hits S t) : hits S ((∑ i ∈ S, i) - t) := by
  obtain ⟨T,hT,he⟩ := h
  refine ⟨S \ T, sdiff_subset, ?_⟩
  have h := sum_sdiff (f := fun i => i) hT
  omega

lemma half {S : Finset ℕ}
    (h : ∀ t, 23 ≤ t → 2*t ≤ ∑ i ∈ S, i → hits S t) : rich S := by
  intro t lo hi
  by_cases hc : 2*t ≤ ∑ i ∈ S, i
  · exact h t lo hc
  have hn := flip (h ((∑ i ∈ S, i)-t) (by omega) (by omega))
  rwa [show (∑ i ∈ S, i) - ((∑ i ∈ S, i) - t) = t by omega] at hn

lemma grow {S : Finset ℕ} {a : ℕ} (h : rich S) (ha : a ∉ S)
    (hd : a+45 ≤ ∑ i ∈ S, i) : rich (insert a S) := by
  intro t lo hi
  rw [sum_insert ha] at hi
  by_cases ht : t+23 ≤ ∑ i ∈ S, i
  · obtain ⟨T,hT,he⟩ := h t lo ht
    exact ⟨T, hT.trans (subset_insert _ _), he⟩
  obtain ⟨T,hT,he⟩ := h (t-a) (by omega) (by omega)
  refine ⟨insert a T, insert_subset_insert a hT, ?_⟩
  rw [sum_insert (fun hm => ha (hT hm))]
  omega

def makes : List ℕ → ℕ → Bool
  | [], t => t == 0
  | a :: l, t => makes l t || (decide (a ≤ t) && makes l (t-a))

lemma realize {l : List ℕ} (hl : l.Nodup) {t : ℕ} (ht : makes l t = true) :
    hits l.toFinset t := by
  induction l generalizing t with
  | nil =>
    simp [makes] at ht
    exact ⟨∅, empty_subset _, by simp [ht]⟩
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons]
    simp only [makes, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht with h | ⟨hle,h⟩
    · obtain ⟨T,hT,he⟩ := ih hl.2 h
      exact ⟨T, hT.trans (subset_insert _ _), he⟩
    obtain ⟨T,hT,he⟩ := ih hl.2 h
    refine ⟨insert a T, insert_subset_insert a hT, ?_⟩
    rw [sum_insert (fun hm => hl.1 (List.mem_toFinset.mp (hT hm)))]
    omega

lemma seed : rich (Nat.properDivisors 5175) := by
  let L : List ℕ := [1725,1035,575,345,225,207,115,75,69,45,25,23,15,9,5,3,1]
  have h : L.toFinset = Nat.properDivisors 5175 := by
    have hl : ∀ i ∈ L, i ∣ 5175 ∧ i < 5175 := by decide +kernel
    apply Nat.eq_properDivisors_of_subset_of_sum_eq_sum
    · intro i hi
      exact Nat.mem_properDivisors.mpr (hl _ (List.mem_toFinset.mp hi))
    · decide +kernel
  rw [← h]
  dsimp only [L]
  simp only [List.toFinset_cons, List.toFinset_nil]
  iterate 9
    refine grow ?_ (by decide +kernel) (by decide +kernel)
  apply half
  intro t lo hi
  let W : List ℕ := [45,25,23,15,9,5,3,1]
  change 2*t ≤ ∑ i ∈ W.toFinset, i at hi
  rw [show (∑ i ∈ W.toFinset, i) = 126 by decide +kernel] at hi
  have chk : ∀ i : Fin 64, 23 ≤ i.val → makes [45,25,23,15,9,5,3,1] i.val = true := by
    decide +kernel
  exact realize (l := W) (by decide +kernel) (chk ⟨t, by omega⟩ lo)

def reps (n p : ℕ) := ∀ i : ℕ, i < p →
  ∃ T ⊆ n.divisors, (∀ v ∈ T, ¬p ∣ v) ∧ (∑ v ∈ T, v) ≤ p + 150 ∧
    (∑ v ∈ T, v) % p = i

lemma third {n : ℕ} (hn : 0 < n) (h3 : 3 ∣ n) :
    n ≤ 3 * ∑ i ∈ n.properDivisors, i := by
  obtain ⟨a, rfl⟩ := h3
  have ha : a ∈ (3*a).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _, by omega⟩
  exact Nat.mul_le_mul_left 3 (single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) ha)

lemma scaleSum {p : ℕ} (hp : 0 < p) (S : Finset ℕ) :
    (∑ i ∈ S.image (p*·), i) = p * ∑ i ∈ S, i := by
  rw [sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he), Finset.mul_sum]

lemma up {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    (∑ i ∈ (n*p).properDivisors, i) ≤
      p * (∑ i ∈ n.properDivisors, i) + ((∑ i ∈ n.properDivisors, i) + n) := by
  let S := n.properDivisors.image (p*·)
  have hs : (n*p).properDivisors ⊆ S ∪ n.divisors := by
    intro d hd
    obtain ⟨hd, hlt⟩ := Nat.mem_properDivisors.mp hd
    rw [mem_union]
    by_cases h : p ∣ d
    · left
      obtain ⟨b, rfl⟩ := h
      rw [Nat.mul_comm n] at hd hlt
      exact mem_image.mpr ⟨b, Nat.mem_properDivisors.mpr
        ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hd, Nat.lt_of_mul_lt_mul_left hlt⟩, rfl⟩
    · exact .inr (Nat.mem_divisors.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right hd, hn.ne'⟩)
  have h1 := sum_le_sum_of_subset (f := fun x => x) hs
  have h2 := (show (∑ x ∈ S ∪ n.divisors, x) + (∑ x ∈ S ∩ n.divisors, x) =
    (∑ x ∈ S, x) + ∑ x ∈ n.divisors, x from sum_union_inter)
  have h3 : (∑ i ∈ S, i) = p * ∑ i ∈ n.properDivisors, i := scaleSum hp.pos _
  rw [h3, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h2
  omega

lemma extend {n p : ℕ} (h : rich n.properDivisors) (h3 : 3 ∣ n) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hl : 72*p+750 ≤ n) (hr : reps n p) :
    rich (n*p).properDivisors := by
  have hn : 0 < n := by omega
  have hall : n.divisors ⊆ (n*p).properDivisors :=
    Nat.divisors_subset_properDivisors (by positivity) (dvd_mul_right n p)
      (Nat.ne_of_lt (by simpa using Nat.mul_lt_mul_of_pos_left (show 1 < p by omega) hn))
  apply half
  intro t lo hi
  by_cases ht : t+23 ≤ ∑ i ∈ n.properDivisors, i
  · obtain ⟨T,hs,he⟩ := h t lo ht
    exact ⟨T, hs.trans (Nat.properDivisors_subset_divisors.trans hall), he⟩
  obtain ⟨T,hT,hfree,hsmall,hmod⟩ := hr (t%p) (Nat.mod_lt _ hp.pos)
  let v := ∑ i ∈ T, i
  have hv : v ≤ p+150 := hsmall
  have hm : v%p = t%p := hmod
  let m := ∑ i ∈ n.properDivisors, i
  have hh : n ≤ 3*m := third hn h3
  have hm0 : 24*p+250 ≤ m := by omega
  have ht0 : v+23*p ≤ t := by omega
  have hmul : t + 23*p ≤ p*m := by
    have hu : (∑ i ∈ (n*p).properDivisors, i) ≤ p*m + (m+n) := up hp hn
    by_cases hp6 : 6 ≤ p
    · nlinarith only [hi, hu, hh, Nat.mul_le_mul_right m hp6, hm0]
    · have hpe : p = 5 := by omega
      subst p
      omega
  have hd : p ∣ t-v := by
    have h1 := Nat.mod_add_div t p
    have h2 := Nat.mod_add_div v p
    rw [show t-v = p*(t/p) - p*(v/p) by omega]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  obtain ⟨u, hu⟩ := hd
  have heq : p*u + v = t := by omega
  have hlow : 23 ≤ u := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_comm p 23]; omega : p*23 ≤ p*u) hp.pos
  have hhigh : u+23 ≤ m := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_add, Nat.mul_comm p 23]; omega : p*(u+23) ≤ p*m) hp.pos
  obtain ⟨U,hU,hue⟩ := h u hlow hhigh
  have hs : U.image (p*·) ⊆ (n*p).properDivisors := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hdj,hlt⟩ := Nat.mem_properDivisors.mp (hU hj)
    rw [Nat.mul_comm n]
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left p hdj, Nat.mul_lt_mul_of_pos_left hlt hp.pos⟩
  have dis : Disjoint (U.image (p*·)) T := by
    apply disjoint_left.mpr
    intro i hi hi'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact hfree _ hi' (dvd_mul_right _ _)
  refine ⟨U.image (p*·) ∪ T, union_subset hs (hT.trans hall), ?_⟩
  rw [sum_union dis, scaleSum hp.pos, hue]
  exact heq

lemma transport {n m p : ℕ} (h : reps n p) (hd : n ∣ m) (hm : 0 < m) : reps m p := by
  intro i hi
  obtain ⟨T,hs,he⟩ := h i hi
  refine ⟨T, ?_, he⟩
  intro j hj
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp (hs hj)).1 hd, hm.ne'⟩

lemma powers {n p : ℕ} (h : rich n.properDivisors) (h3 : 3 ∣ n) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hl : 72*p+750 ≤ n) (hr : reps n p) (e : ℕ) :
    rich (n*p^e).properDivisors := by
  induction e with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    have h0 : 0 < n := by omega
    have h1 := hp.pos
    have h2 : 0 < n*p^k := by positivity
    have h3' := dvd_mul_right n (p^k)
    exact extend ih (dvd_trans h3 h3') hp hp5 (hl.trans (Nat.le_of_dvd h2 h3'))
      (transport hr h3' h2)

lemma fresh {n p : ℕ} (h : rich n.properDivisors) (h3 : 3 ∣ n) (hp : p.Prime)
    (hp23 : 23 ≤ p) (hl : 72*p+750 ≤ n) (hc : p.Coprime n) (e : ℕ) :
    rich (n*p^e).properDivisors := by
  apply powers h h3 hp (by omega) hl _ e
  intro i hi
  let v := if i < 23 then i+p else i
  have hv : 23 ≤ v ∧ v ≤ p+22 ∧ v % p = i := by
    dsimp [v]
    split
    · exact ⟨by omega, by omega, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]⟩
    · exact ⟨by omega, by omega, Nat.mod_eq_of_lt hi⟩
  have hn := third (by omega : 0 < n) h3
  obtain ⟨T,hT,he⟩ := h v hv.1 (by omega)
  refine ⟨T, hT.trans Nat.properDivisors_subset_divisors, ?_, by omega, by rw [he]; exact hv.2.2⟩
  intro j hj hd
  exact hp.coprime_iff_not_dvd.mp hc (dvd_trans hd (Nat.mem_properDivisors.mp (hT hj)).1)

lemma reps5 : reps 9 5 := by
  intro i hi
  interval_cases i
  · refine ⟨∅, ?_⟩
    decide +kernel
  · refine ⟨{1}, ?_⟩
    decide +kernel
  · refine ⟨{3,9}, ?_⟩
    decide +kernel
  · refine ⟨{3}, ?_⟩
    decide +kernel
  · refine ⟨{1,3}, ?_⟩
    decide +kernel

lemma reps23 : reps 225 23 := by
  intro i hi
  interval_cases i
  · refine ⟨∅, ?_⟩
    decide +kernel
  · refine ⟨{1}, ?_⟩
    decide +kernel
  · refine ⟨{1,9,15}, ?_⟩
    decide +kernel
  · refine ⟨{3}, ?_⟩
    decide +kernel
  · refine ⟨{1,3}, ?_⟩
    decide +kernel
  · refine ⟨{5}, ?_⟩
    decide +kernel
  · refine ⟨{1,5}, ?_⟩
    decide +kernel
  · refine ⟨{1,5,9,15}, ?_⟩
    decide +kernel
  · refine ⟨{3,5}, ?_⟩
    decide +kernel
  · refine ⟨{1,3,5}, ?_⟩
    decide +kernel
  · refine ⟨{1,9}, ?_⟩
    decide +kernel
  · refine ⟨{1,3,5,25}, ?_⟩
    decide +kernel
  · refine ⟨{3,9}, ?_⟩
    decide +kernel
  · refine ⟨{1,3,9}, ?_⟩
    decide +kernel
  · refine ⟨{5,9}, ?_⟩
    decide +kernel
  · refine ⟨{1,5,9}, ?_⟩
    decide +kernel
  · refine ⟨{1,15}, ?_⟩
    decide +kernel
  · refine ⟨{3,5,9}, ?_⟩
    decide +kernel
  · refine ⟨{1,3,5,9}, ?_⟩
    decide +kernel
  · refine ⟨{1,3,15}, ?_⟩
    decide +kernel
  · refine ⟨{5,15}, ?_⟩
    decide +kernel
  · refine ⟨{1,5,15}, ?_⟩
    decide +kernel
  · refine ⟨{5,15,25}, ?_⟩
    decide +kernel

structure Ready (n l : ℕ) : Prop where
  sums : rich n.properDivisors
  core : 5175 ∣ n
  pos : 0 < n
  free : ∀ q : ℕ, q.Prime → l < q → q.Coprime n

lemma sep {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) : q.Coprime p :=
  (Nat.coprime_primes hq hp).mpr (by omega)

lemma Ready.step {n l p : ℕ} (h : Ready n l) (hp : p.Prime) (hlt : l < p)
    (hs : 23 ≤ p) (hl : 72*p+750 ≤ n) (e : ℕ) : Ready (n*p^e) p := by
  have h0 := h.pos
  have h1 := hp.pos
  refine ⟨fresh h.sums (dvd_trans (by decide : 3 ∣ 5175) h.core) hp hs hl
    (h.free p hp hlt) e, dvd_mul_of_dvd_left h.core _, by positivity, ?_⟩
  intro q hq hlt'
  exact (h.free q hq (lt_trans hlt hlt')).mul_right ((sep hp hq hlt').pow_right e)

lemma init {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) : Ready (9*5^a*23^b) 23 := by
  have h1 := powers seed (by decide) (by decide : Nat.Prime 5) (by decide) (by decide)
    (transport reps5 (by decide) (by decide)) (a-2)
  have h2 : 5175 ∣ 5175*5^(a-2) := dvd_mul_right _ _
  have h3 : 0 < 5175*5^(a-2) := by positivity
  have h4 := powers h1 (dvd_trans (by decide : 3 ∣ 5175) h2) (by decide : Nat.Prime 23)
    (by decide) (le_trans (by decide : 72*23+750 ≤ 5175) (Nat.le_of_dvd h3 h2))
    (transport reps23 (dvd_trans (by decide : 225 ∣ 5175) h2) h3) (b-1)
  have he : 5175*5^(a-2)*23^(b-1) = 9*5^a*23^b := by
    conv => rhs; rw [← Nat.add_sub_of_le ha, ← Nat.add_sub_of_le hb, pow_add, pow_add]
    ring
  rw [he] at h4
  have hd := dvd_mul_of_dvd_left h2 (23^(b-1))
  rw [he] at hd
  refine ⟨h4, hd, by positivity, ?_⟩
  intro q hq hlt
  exact (((sep (by decide : Nat.Prime 3) hq (by omega)).pow_right 2).mul_right
    ((sep (by decide : Nat.Prime 5) hq (by omega)).pow_right a)).mul_right
    ((sep (by decide : Nat.Prime 23) hq hlt).pow_right b)

lemma limit {b t n p k : ℕ} (hn : b ≤ n) (hu : n*p^k < 10^21)
    (hc : 10^21 ≤ b*t^k) (hl : 72*t+750 ≤ b) : 72*p+750 ≤ n := by
  by_cases ht : t ≤ p
  · exact False.elim ((Nat.not_le.mpr hu) (hc.trans
      (Nat.mul_le_mul hn (Nat.pow_le_pow_left ht k))))
  omega

lemma powlower {a b k : ℕ} (h : a ≤ b) (h1 : 0 < k) : a ≤ b^k :=
  h.trans (Nat.le_self_pow (by omega) b)

lemma holes {n : ℕ} (hr : rich n.properDivisors) (hd : 5175 ∣ n) (hn : 0 < n)
    (hw : n.Weird) : ∃ t : ℕ, (t=2 ∨ t=7 ∨ t=11 ∨ t=22) ∧
      (∑ i ∈ n.divisors, i) = 2*n+t := by
  let m := ∑ i ∈ n.properDivisors, i
  have hl := Nat.le_of_dvd hn hd
  have ha : n < m := hw.1
  let t := m-n
  have hno : ¬hits n.properDivisors t := by
    intro h
    obtain ⟨T,hT,he⟩ := flip h
    exact hw.2 ⟨hn,T,hT,by
      change (∑ i ∈ T, i) = m-t at he
      omega⟩
  have ht : t < 23 := by
    by_contra! ht
    exact hno (hr t ht (show t+23 ≤ m by omega))
  refine ⟨t, ?_, ?_⟩
  · by_contra! hh
    have chk : ∀ i : Fin 23, i.val ≠ 2 → i.val ≠ 7 → i.val ≠ 11 → i.val ≠ 22 →
        makes [15,9,5,3,1] i.val = true := by decide +kernel
    obtain ⟨T,hT,he⟩ := realize (l := [15,9,5,3,1]) (by decide)
      (chk ⟨t,ht⟩ (by simpa using hh.1) (by simpa using hh.2.1)
        (by simpa using hh.2.2.1) (by simpa using hh.2.2.2))
    refine hno ⟨T, ?_, he⟩
    intro i hi
    have hc : ∀ j ∈ ([15,9,5,3,1] : List ℕ), j ∣ 5175 ∧ j < 5175 := by decide
    obtain ⟨hd',he'⟩ := hc i (List.mem_toFinset.mp (hT hi))
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd' hd, by omega⟩
  · rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    change m+n = 2*n+t
    omega

def geo (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geo p k + p^(k+1)

lemma sigpow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ i ∈ (p^k).divisors, i) = geo p k := by
  rw [Nat.sum_divisors_prime_pow (f := fun i => i) hp]
  induction k with
  | zero => simp [geo]
  | succ k ih => rw [sum_range_succ, ih, geo]

def start (p a b c d : ℕ) := 9*5^a*23^b*41^c*p^d

def sig (p a b c d : ℕ) := 13*geo 5 a*geo 23 b*geo 41 c*geo p d

def coeff (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 441978984225 then (598533983014,610482774851,1) else
  if u = 11049474605625 then (18485402861881,18709586513651,1) else
  if u = 562027599225 then (64405644895,65852879339,1) else
  if u = 14050689980625 then (7279577743873,7385972608589,1) else
  if u = 696482048025 then (256690223584,262971006827,1) else
  if u = 17412051200625 then (17086277689895,17369874069227,1) else
  if u = 12204942525 then (2412298307,2473372922,2) else
  if u = 45414591135525 then (34417005905959,35278895299051,2) else
  if u = 20516508384525 then (452632649723,464085682186,10) else
  if u = 6456414595725 then (4129321484713,4233520403756,2) else
  if u = 305123563125 then (6224909402,6333478397,2) else
  if u = 7628089078125 then (1513753079205,1539681390272,2) else
  if u = 13405428675 then (3606130847,3702779198,2) else
  if u = 22534525602675 then (1252198698841,1285740383869,10) else
  if u = 7091471769075 then (3371433038423,3461507239754,2) else
  if u = 335135716875 then (207954526487,211887521498,2) else
  if u = 8378392921875 then (6837722759667,6964902697748,2) else
  if u = 1008608447025 then (55915949741,57450928889,1) else
  if u = 25215211175625 then (92935054109,94752695569,71) else
  if u = 14605914825 then (2888929893,2969946236,2) else
  if u = 24552542820825 then (4516436644931,4643027004418,10) else
  if u = 7726528942425 then (6261169211871,6436227658478,2) else
  if u = 365147870625 then (340875188961,347742398336,2) else
  if u = 9128696765625 then (3743805377317,3818054115836,2) else
  if u = 15806400975 then (4534925,4666891,790) else
  if u = 8361586115775 then (626705208859,644889379252,10) else
  if u = 395160024375 then (907072109,926296516,790) else
  if u = 9879000609375 then (18710404445,19101081391,790) else
  if u = 1378358181225 then (2250760783069,2317321565909,1) else
  if u = 1584841799025 then (1320417479334,1360582844537,1) else
  if u = 19407859425 then (8911712899,9192365618,2) else
  if u = 10266757635825 then (2977949001723,3071480274314,2) else
  if u = 485196485625 then (443232609081,453678789968,2) else
  if u = 2041026536025 then (144083234173,148666439519,1) else
  if u = 20608345575 then (18793759711,19397153366,2) else
  if u = 515208639375 then (279159973951,285909211316,2) else
  if u = 2290727655225 then (3838153313080,3962462862251,1) else
  if u = 21808831725 then (3656983721,3776393872,10) else
  if u = 545220793125 then (34547466329,35401456312,10) else
  if u = 2554834608225 then (2432585084070,2512628976929,1) else
  if u = 25410290175 then (14105342463,14584711088,2) else
  if u = 635257254375 then (69184256215,70985907788,2) else
  if u = 27811262475 then (2939531389,3041482423,10) else
  if u = 695281561875 then (127867512823,131285902888,10) else
  if u = 30212234775 then (19522811235,20211388907,2) else
  if u = 755305869375 then (563540968271,578935213532,2) else
  if u = 31412720925 then (9825194445,10174291208,2) else
  if u = 785318023125 then (86896395767,89292594458,2) else
  if u = 32613207075 then (612303761,634207141,82) else
  if u = 815330176875 then (15687159549,16123494841,82) else
  if u = 36214665525 then (27021624005,28005225752,2) else
  if u = 38615637825 then (14410852579,14940519506,2) else
  if u = 39816123975 then (1108424567,1149343034,50) else
  if u = 42217096275 then (20715624757,21486470147,2) else
  if u = 44618068575 then (1971962207,2045859836,2) else
  if u = 45818554725 then (239812654,248828537,230) else
  if u = 48219527025 then (3951738416,4101193967,2) else
  if u = 54221957775 then (18523738967,19233108587,2) else
  if u = 55422443925 then (42626912598,44262842063,2) else
  if u = 56622930075 then (25162915067,26130606596,2) else
  if u = 61424874675 then (2675666817,2779330133,2) else
  if u = 62625360825 then (31696905085,32926987076,2) else
  if u = 66226819275 then (14947866711,15530647802,2) else
  if u = 67427305425 then (10395217611,10801081178,2) else
  (0,0,0)

def sieve : ℕ := 31593200588075913689970182876007553570909421666260419385429299398402529944517173289900520347153350493497280131802427122599698326552878073675733671818666226970431485829830266569226518041925342790985720668473442619880541151076677539407004895703510

def survives (n t : ℕ) : Prop :=
  (n = 838397299418432876475 ∧ t = 22) ∨
  (n = 288460157155051490325 ∧ t = 22) ∨
  (n = 435676710520515239775 ∧ t = 2) ∨
  (n = 677518789234090794525 ∧ t = 22) ∨
  (n = 291854088235372748175 ∧ t = 2) ∨
  (n = 416609801370659223225 ∧ t = 22)

instance (n t : ℕ) : Decidable (survives n t) := by unfold survives; infer_instance

def checkRow (p u s A g t j : ℕ) : Bool :=
  let r := (s*j-A*t)/g
  decide (g*r+A*t = s*j → s ∣ 2*u*r+t → (p+2)^4 ≤ r → u*r < 10^21 →
    Nat.Coprime 13082761331670030 r → p+2 ≤ Nat.gcd sieve r → survives (u*r) t)

def cert (p u s : ℕ) : Bool :=
  let A := (coeff u).1
  let B := (coeff u).2.1
  let g := (coeff u).2.2
  decide ((22 < g ∧ g ∣ 2*u ∧ g ∣ s) ∨
    (2*u*A = s*B+g ∧ 0 < g ∧ g*((10^21-1)/u)+A*22 < s*20 ∧
    ∀ j : Fin 20, checkRow p u s A g 2 j.val = true ∧ checkRow p u s A g 7 j.val = true ∧
      checkRow p u s A g 11 j.val = true ∧ checkRow p u s A g 22 j.val = true))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma table : ∀ a : Fin 13, 2 ≤ a.val → ¬3 ∣ geo 5 a.val →
    ∀ b : Fin 7, 1 ≤ b.val → ¬3 ∣ geo 23 b.val →
    ∀ c : Fin 6, 1 ≤ c.val → ¬3 ∣ geo 41 c.val →
    ∀ i : Fin 360, 45 ≤ i.val →
    start i.val a.val b.val c.val 1 * (i.val+2)^4 < 10^21 → i.val.Prime →
    ∀ d : Fin 6, 1 ≤ d.val →
    let u := start i.val a.val b.val c.val d.val
    let s := sig i.val a.val b.val c.val d.val
    u * (i.val+2)^4 < 10^21 → ¬3 ∣ s → cert i.val u s = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma sieve_dvd {p : ℕ} (hp : p.Prime) (hl : p ≤ 600) : p ∣ sieve := by
  have hcheck : ∀ i : Fin 601, i.val.Prime → i.val ∣ sieve := by decide +kernel
  exact hcheck ⟨p,by omega⟩ hp

lemma certified {p u s t r : ℕ} (h : cert p u s = true)
    (ht : t=2 ∨ t=7 ∨ t=11 ∨ t=22) (hs : s ∣ 2*u*r+t) (hc : Nat.Coprime 13082761331670030 r) (hmin : (p+2)^4 ≤ r) (hsmall : p+2 ≤ Nat.gcd sieve r)
    (hn : 0 < u) (hl : u*r < 10^21) : survives (u*r) t := by
  let A := (coeff u).1
  let B := (coeff u).2.1
  let g := (coeff u).2.2
  unfold cert at h
  rcases of_decide_eq_true h with ⟨hb,hdu,hds⟩|⟨he,hg,hlt,hr⟩
  · have hgt := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hdu r)).mpr (dvd_trans hds hs)
    have := Nat.le_of_dvd (show 0 < t by omega) hgt
    omega
  change 2*u*A = s*B+g at he
  change 0 < g at hg
  change g*((10^21-1)/u)+A*22 < s*20 at hlt
  have hd : s ∣ g*r+A*t := by
    have h1 : s ∣ s*(B*r)+(g*r+A*t) := by
      rw [show s*(B*r)+(g*r+A*t) = (2*u*r+t)*A by
        calc
          _ = (s*B+g)*r + A*t := by ring
          _ = _ := by rw [← he]; ring]
      exact dvd_mul_of_dvd_left hs A
    exact (Nat.dvd_add_iff_right (dvd_mul_right s (B*r))).mpr h1
  obtain ⟨j,hj⟩ := hd
  have hj' : j < 20 := by
    have h1 : r ≤ (10^21-1)/u := (Nat.le_div_iff_mul_le hn).mpr (by rw [Nat.mul_comm]; omega)
    have h2 := Nat.add_le_add (Nat.mul_le_mul_left g h1)
      (Nat.mul_le_mul_left A (show t ≤ 22 by omega))
    exact Nat.lt_of_mul_lt_mul_left (show s*j < s*20 by omega)
  have hd' : checkRow p u s A g t j = true := by
    obtain ⟨h2,h7,h11,h22⟩ := hr ⟨j,hj'⟩
    rcases ht with rfl|rfl|rfl|rfl
    · exact h2
    · exact h7
    · exact h11
    · exact h22
  unfold checkRow at hd'
  dsimp only at hd'
  rw [show (s*j-A*t)/g = r by rw [← hj, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hg]] at hd'
  exact of_decide_eq_true hd' hj hs hmin hl hc hsmall

lemma bad_factor {p w t n : ℕ} (hp : p.Prime) (hc : p.Coprime w)
    (he : n=p*w) (hd : ¬ (p+1) ∣ 2*n+t)
    (hs : (∑ i ∈ n.divisors, i) = 2*n+t) : False := by
  apply hd
  rw [← hs,he,hc.sum_divisors_mul]
  have h : (∑ i ∈ p.divisors, i) = p+1 := by
    simpa [geo, Nat.add_comm] using sigpow hp 1
  rw [h]
  exact dvd_mul_right _ _

lemma exceptional {n t : ℕ} (h : survives n t)
    (hs : (∑ i ∈ n.divisors, i) = 2*n+t) : False := by
  unfold survives at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact bad_factor (p := 127) (w := 6601553538727817925) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hs
  · exact bad_factor (p := 53) (w := 5442644474623613025) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hs
  · exact bad_factor (p := 547) (w := 796483931481746325) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hs
  · exact bad_factor (p := 283) (w := 2394059325915515175) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hs
  · exact bad_factor (p := 349) (w := 836258132479578075) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hs
  · exact bad_factor (p := 283) (w := 1472119439472294075) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hs

lemma sigstart {p : ℕ} (hp : p.Prime) (hp45 : 45 ≤ p) (a b c d : ℕ) :
    (∑ i ∈ (start p a b c d).divisors, i) = sig p a b c d := by
  have h5 : Nat.Coprime 9 (5^a) := (by decide : Nat.Coprime 9 5).pow_right a
  have h23 : Nat.Coprime (9*5^a) (23^b) :=
    ((by decide : Nat.Coprime 9 23).mul_left
      ((by decide : Nat.Coprime 5 23).pow_left a)).pow_right b
  have h41 : Nat.Coprime (9*5^a*23^b) (41^c) :=
    (((by decide : Nat.Coprime 9 41).mul_left
      ((by decide : Nat.Coprime 5 41).pow_left a)).mul_left
        ((by decide : Nat.Coprime 23 41).pow_left b)).pow_right c
  have hp' : Nat.Coprime (9*5^a*23^b*41^c) (p^d) := by
    apply Nat.Coprime.pow_right
    exact ((((sep (by decide : Nat.Prime 3) hp (by omega)).pow_right 2).mul_right
      ((sep (by decide : Nat.Prime 5) hp (by omega)).pow_right a)).mul_right
        ((sep (by decide : Nat.Prime 23) hp (by omega)).pow_right b) |>.mul_right
          ((sep (by decide : Nat.Prime 41) hp (by omega)).pow_right c)).symm
  unfold start sig
  rw [hp'.sum_divisors_mul, h41.sum_divisors_mul, h23.sum_divisors_mul, h5.sum_divisors_mul,
    sigpow hp, sigpow (by decide : Nat.Prime 41), sigpow (by decide : Nat.Prime 23),
    sigpow (by decide : Nat.Prime 5), show (∑ i ∈ (9:ℕ).divisors, i) = 13 by decide]

lemma finite {p a b c d : ℕ} (hp : 45 ≤ p) (hpr : p.Prime)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hl : start p a b c d * (p+2)^4 < 10^21) (hs : ¬3 ∣ sig p a b c d) :
    cert p (start p a b c d) (sig p a b c d) = true ∧
      9*5^2*23^2*41^2*p ≤ start p a b c d := by
  have h0 : 45 ≤ p := by omega
  have hl0 : start p a b c d * 47^4 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 47 ≤ p+2) 4)) hl
  have hbnd : ∀ i j k l : ℕ, i ≤ a → j ≤ b → k ≤ c → l ≤ d →
      9*5^i*23^j*41^k*45^l*47^4 < 10^21 := by
    intro i j k l hi hj hk hll
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 5) hi))
      (Nat.pow_le_pow_right (by decide : 0 < 23) hj))
      (Nat.pow_le_pow_right (by decide : 0 < 41) hk))
      ((Nat.pow_le_pow_left h0 _).trans (Nat.pow_le_pow_right (by omega) hll)))) hl0
  have h1 : a < 13 := by
    by_contra! hn
    exact (by decide : ¬9*5^13*23^1*41^1*45^1*47^4 < 10^21)
      (hbnd _ _ _ _ hn hb hc hd)
  have h2 : b < 7 := by
    by_contra! hn
    exact (by decide : ¬9*5^2*23^7*41^1*45^1*47^4 < 10^21)
      (hbnd _ _ _ _ ha hn hc hd)
  have h3 : c < 6 := by
    by_contra! hn
    exact (by decide : ¬9*5^2*23^1*41^6*45^1*47^4 < 10^21)
      (hbnd _ _ _ _ ha hb hn hd)
  have h4 : d < 6 := by
    by_contra! hn
    exact (by decide : ¬9*5^2*23^1*41^1*45^6*47^4 < 10^21)
      (hbnd _ _ _ _ ha hb hc hn)
  have na : ¬3 ∣ geo 5 a := fun h => hs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
  have nb : ¬3 ∣ geo 23 b := fun h => hs (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have nc : ¬3 ∣ geo 41 c := fun h => hs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hbl : 2 ≤ b := by
    by_contra! hn
    rw [show b = 1 by omega] at nb
    exact nb (by decide)
  have hcl : 2 ≤ c := by
    by_contra! hn
    rw [show c = 1 by omega] at nc
    exact nc (by decide)
  have hpre : start p a b c 1 * (p+2)^4 < 10^21 := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hpr.pos hd))) hl
  have hbase : 9*5^2*23^2*41^2*p ≤ start p a b c d := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 5) ha))
      (Nat.pow_le_pow_right (by decide : 0 < 23) hbl))
      (Nat.pow_le_pow_right (by decide : 0 < 41) hcl))
      (Nat.le_self_pow (by omega) p)
  have h5 : p < 360 := by
    by_contra! hn
    exact (by decide +kernel : ¬9*5^2*23^2*41^2*360*360^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul ((Nat.mul_le_mul_left _ hn).trans hbase)
        (Nat.pow_le_pow_left (by omega : 360 ≤ p+2) 4)) hl)
  refine ⟨?_, hbase⟩
  exact table ⟨a,h1⟩ ha na ⟨b,h2⟩ hb nb ⟨c,h3⟩ hc nc ⟨p,h5⟩ hp hpre hpr
    ⟨d,h4⟩ hd hl hs

lemma close {p a b c d r l x : ℕ} (hp : 45 ≤ p) (hp' : p.Prime)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hn : Ready (start p a b c d*r) l) (hr : (p+2)^4 ≤ r)
    (hx : x.Prime) (hx' : p+2 ≤ x) (hxr : x ∣ r) (hxr4 : x^4 ≤ r)
    (hcop : (start p a b c d).Coprime r) (hfree : Nat.Coprime 13082761331670030 r)
    (hl : start p a b c d*r < 10^21) (hw : (start p a b c d*r).Weird) : False := by
  obtain ⟨t,ht,he⟩ := holes hn.sums hn.core hn.pos hw
  let u := start p a b c d
  let s := sig p a b c d
  have hdiv : s ∣ 2*u*r+t := by
    change sig p a b c d ∣ 2*start p a b c d*r+t
    rw [Nat.mul_assoc, ← he, hcop.sum_divisors_mul, sigstart hp' (by omega)]
    exact dvd_mul_right _ _
  have h3 : 3 ∣ u := by
    unfold u start
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide : 3 ∣ 9) _) _) _) _
  have hs : ¬3 ∣ s := by
    intro h
    have h1 : 3 ∣ 2*u*r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _
    have h2 := (Nat.dvd_add_iff_right h1).mpr (dvd_trans h hdiv)
    omega
  obtain ⟨hu,hbase⟩ := finite hp hp' ha hb hc hd (lt_of_le_of_lt (Nat.mul_le_mul_left u hr) hl) hs
  have hu0 : 0 < u := by
    have := hp'.pos
    unfold u start
    positivity
  have hxle : x ≤ 600 := by
    by_contra! hn'
    have h0 : 9*5^2*23^2*41^2*45 ≤ u := (Nat.mul_le_mul_left _ hp).trans hbase
    have hl' : 600^4 ≤ r := (Nat.pow_le_pow_left hn'.le _).trans hxr4
    exact (by decide +kernel : ¬ 9*5^2*23^2*41^2*45*600^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul h0 hl') hl)
  have hsmall : p+2 ≤ Nat.gcd sieve r := by
    have hpos : 0 < r := Nat.lt_of_lt_of_le (by positivity : 0 < (p+2)^4) hr
    exact hx'.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hpos)
      (Nat.dvd_gcd (sieve_dvd hx hxle) hxr))
  exact exceptional (certified hu ht hdiv hfree hr hsmall hu0 hl) he

lemma freeSmall {x : ℕ} (hx : x.Prime) (h : 43 < x) : Nat.Coprime 13082761331670030 x := by
  have h2 := (sep (by decide : Nat.Prime 2) hx (by omega)).symm
  have h3 := (sep (by decide : Nat.Prime 3) hx (by omega)).symm
  have h5 := (sep (by decide : Nat.Prime 5) hx (by omega)).symm
  have h7 := (sep (by decide : Nat.Prime 7) hx (by omega)).symm
  have h11 := (sep (by decide : Nat.Prime 11) hx (by omega)).symm
  have h13 := (sep (by decide : Nat.Prime 13) hx (by omega)).symm
  have h17 := (sep (by decide : Nat.Prime 17) hx (by omega)).symm
  have h19 := (sep (by decide : Nat.Prime 19) hx (by omega)).symm
  have h23 := (sep (by decide : Nat.Prime 23) hx (by omega)).symm
  have h29 := (sep (by decide : Nat.Prime 29) hx (by omega)).symm
  have h31 := (sep (by decide : Nat.Prime 31) hx (by omega)).symm
  have h37 := (sep (by decide : Nat.Prime 37) hx (by omega)).symm
  have h41 := (sep (by decide : Nat.Prime 41) hx (by omega)).symm
  have h43 := (sep (by decide : Nat.Prime 43) hx (by omega)).symm
  exact (((((((((((((h2.mul_left h3).mul_left h5).mul_left h7).mul_left h11).mul_left h13).mul_left h17).mul_left h19).mul_left h23).mul_left h29).mul_left h31).mul_left h37).mul_left h41).mul_left h43)

set_option maxHeartbeats 1200000 in
lemma main {p a b c d x y z w e f g h : ℕ} (hp : 45 ≤ p) (hp' : p.Prime)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (hx' : p+2 ≤ x) (hy' : x+2 ≤ y) (hz' : y+2 ≤ z) (hw' : z+2 ≤ w)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hl : start p a b c d*x^e*y^f*z^g*w^h < 10^21)
    (hn : (start p a b c d*x^e*y^f*z^g*w^h).Weird) : False := by
  let u := start p a b c d
  have hi := init ha hb
  have hi0 := Nat.le_of_dvd hi.pos hi.core
  have h41 := hi.step (by decide : Nat.Prime 41) (by decide) (by decide) (by omega) c
  have h41' := Nat.mul_le_mul hi0 (powlower (le_refl 41) hc)
  have lim : 9*5^a*23^b*41^c*p^5 < 10^21 := by
    rw [show p^5 = p*p*p*p*p by ring, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,
      ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (powlower (le_refl p) hd))
      (powlower (by omega : p ≤ x) he)) (powlower (by omega : p ≤ y) hf))
      (powlower (by omega : p ≤ z) hg)) (powlower (by omega : p ≤ w) hh)) hl
  have hu : Ready u p := h41.step hp' (by omega) (by omega)
    (limit (t := 2000) h41' lim (by decide +kernel) (by decide +kernel)) d
  have low0 : 5175*41*45 ≤ u := Nat.mul_le_mul h41' (powlower (by omega : 45 ≤ p) hd)
  have low1 : 5175*41*45*47 ≤ u*x^e :=
    Nat.mul_le_mul low0 (powlower (by omega : 47 ≤ x) he)
  have low2 : 5175*41*45*47*47 ≤ u*x^e*y^f :=
    Nat.mul_le_mul low1 (powlower (by omega : 47 ≤ y) hf)
  have low3 : 5175*41*45*47*47*47 ≤ u*x^e*y^f*z^g :=
    Nat.mul_le_mul low2 (powlower (by omega : 47 ≤ z) hg)
  have low4 : 5175*41*45*47*47*47*47 ≤ u*x^e*y^f*z^g*w^h :=
    Nat.mul_le_mul low3 (powlower (by omega : 47 ≤ w) hh)
  have lim0 : u*x^4 < 10^21 := by
    simp only [pow_succ, pow_zero, one_mul, ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (u)) (powlower (by omega : x ≤ x) he)) (powlower (by omega : x ≤ y) hf)) (powlower (by omega : x ≤ z) hg)) (powlower (by omega : x ≤ w) hh)) hl
  have rd0 := hu.step hx (by omega) (by omega)
    (limit (t := 4000) low0 lim0 (by decide +kernel) (by decide +kernel)) e
  have lim1 : u*x^e*y^3 < 10^21 := by
    simp only [pow_succ, pow_zero, one_mul, ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (u*x^e)) (powlower (by omega : y ≤ y) hf)) (powlower (by omega : y ≤ z) hg)) (powlower (by omega : y ≤ w) hh)) hl
  have rd1 := rd0.step hy (by omega) (by omega)
    (limit (t := 20000) low1 lim1 (by decide +kernel) (by decide +kernel)) f
  have lim2 : u*x^e*y^f*z^2 < 10^21 := by
    simp only [pow_succ, pow_zero, one_mul, ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (u*x^e*y^f)) (powlower (by omega : z ≤ z) hg)) (powlower (by omega : z ≤ w) hh)) hl
  have rd2 := rd1.step hz (by omega) (by omega)
    (limit (t := 250000) low2 lim2 (by decide +kernel) (by decide +kernel)) g
  have lim3 : u*x^e*y^f*z^g*w^1 < 10^21 := by
    rw [pow_one]
    exact lt_of_le_of_lt (Nat.mul_le_mul (le_refl (u*x^e*y^f*z^g)) (powlower (by omega : w ≤ w) hh)) hl
  have rd3 := rd2.step hw (by omega) (by omega)
    (limit (t := 1100000000) low3 lim3 (by decide +kernel) (by decide +kernel)) h
  let r := x^e*y^f*z^g*w^h
  have hxr : x ∣ r := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _) _) _
  have hxr4 : x^4 ≤ r := by
    rw [show x^4 = x*x*x*x by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (powlower (le_refl x) he)
      (powlower (by omega : x ≤ y) hf)) (powlower (by omega : x ≤ z) hg))
      (powlower (by omega : x ≤ w) hh)
  have hr := (Nat.pow_le_pow_left hx' 4).trans hxr4
  have hcop : u.Coprime r :=
    (((((hu.free x hx (by omega)).symm.pow_right e).mul_right
      ((hu.free y hy (by omega)).symm.pow_right f)).mul_right
      ((hu.free z hz (by omega)).symm.pow_right g)).mul_right
      ((hu.free w hw (by omega)).symm.pow_right h))
  have hfree : Nat.Coprime 13082761331670030 r :=
    (((((freeSmall hx (by omega)).pow_right e).mul_right
      ((freeSmall hy (by omega)).pow_right f)).mul_right
      ((freeSmall hz (by omega)).pow_right g)).mul_right
      ((freeSmall hw (by omega)).pow_right h))
  have heq : start p a b c d*x^e*y^f*z^g*w^h = start p a b c d*r := by
    simp only [r, Nat.mul_assoc]
  change Ready (start p a b c d*x^e*y^f*z^g*w^h) w at rd3
  rw [heq] at hl hn rd3
  exact close hp hp' ha hb hc hd rd3 hr hx hx' hxr hxr4 hcop hfree hl hn

lemma family :
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3,2,true),(5,2,false),(23,1,false),(41,1,false)] 45 5 (10^21) := by
  intro closes xs ys h hpair n hlt hn hdef
  dsimp only [n] at hlt hn
  clear hdef hpair n
  obtain ⟨hs,ht,hlen⟩ := h
  cases hs with
  | @cons u v us vs h0 hs =>
    rcases v with ⟨v0,e0⟩
    cases hs with
    | @cons u v us vs h1 hs =>
      rcases v with ⟨v1,a⟩
      cases hs with
      | @cons u v us vs h2 hs =>
        rcases v with ⟨v2,b⟩
        cases hs with
        | @cons u v us vs h3 hs =>
          rcases v with ⟨v3,c⟩
          cases hs
          dsimp only at h0 h1 h2 h3
          obtain ⟨_,rfl,_,h0⟩ := h0
          obtain ⟨_,rfl,ha,_⟩ := h1
          obtain ⟨_,rfl,hb,_⟩ := h2
          obtain ⟨_,rfl,hc,_⟩ := h3
          have h0' := h0 rfl
          subst e0
          rcases ys with _ | ⟨⟨p,d⟩,ys⟩
          · simp at hlen
          rcases ys with _ | ⟨⟨x,e⟩,ys⟩
          · simp at hlen
          rcases ys with _ | ⟨⟨y,f⟩,ys⟩
          · simp at hlen
          rcases ys with _ | ⟨⟨z,g⟩,ys⟩
          · simp at hlen
          rcases ys with _ | ⟨⟨w,h⟩,ys⟩
          · simp at hlen
          have hy0 : ys = [] := by simpa using hlen
          subst ys
          dsimp only [List.foldr] at ht
          obtain ⟨hp,_,hp',_,hd,hx',_,hx,_,he,hy',_,hy,_,hf,hz',_,hz,_,hg,hw',_,hw,_,hh,_⟩ := ht
          simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, Nat.mul_one, ← Nat.mul_assoc] at hlt hn
          exact main hp hp' ha hb hc hd hx hy hz hw hx' hy' hz' hw' he hf hg hh hlt hn

end WeirdPrefix

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  exact WeirdPrefix.family
