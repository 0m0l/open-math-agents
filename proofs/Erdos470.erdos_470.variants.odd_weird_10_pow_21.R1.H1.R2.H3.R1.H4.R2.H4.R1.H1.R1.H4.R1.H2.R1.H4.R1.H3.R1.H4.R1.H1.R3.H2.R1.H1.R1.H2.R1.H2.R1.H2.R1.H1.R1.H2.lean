import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @connoranderson

/-! # Fourth prime 43 or 47

The subset sums of proper divisors cover the central interval starting
at 23. This leaves just four excesses t to test. Write n = u*r where u
consists of the first five prime powers and put s = σ(u). Then s divides
2ur+t. The certificate uses small modular inverses to bound the options
for r. Where this is insufficient, the least prime x dividing r must
be below 160 by comparing abundancies. Absorb its entire prime power into
u and use the same certificate for the three remaining primes.

All coefficients are checked in the kernel. In the final test the first
prime of the remaining tail is below 350, and either its square divides
the tail or its successor divides the tail divisor sum.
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

def start (q p a b c d : ℕ) := 9*5^a*23^b*q^c*p^d

def sig (q p a b c d : ℕ) := 13*geo 5 a*geo 23 b*geo q c*geo p d

noncomputable section

def picks0 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 404327925 then (532927,549362,790) else
  if u = 1018496925 then (3109629,3229873,50) else
  if u = 1172039175 then (5382185,5593969,230) else
  if u = 1786208175 then (27790783,28927570,50) else
  if u = 1878333525 then (29608123,30823568,46) else
  if u = 2553919425 then (70725673,73682002,50) else
  if u = 3075963075 then (27880837,29056117,86) else
  if u = 3290922225 then (105990111,110469971,46) else
  if u = 7805064375 then (4683553495,4773292924,2) else
  if u = 8572775625 then (186081057,189920791,2) else
  if u = 9340486875 then (8340119731,8522517112,2) else
  if u = 10108198125 then (1064279,1088672,790) else
  if u = 11305827675 then (1425054201,1455959609,2) else
  if u = 12411331875 then (5446317411,5584098406,2) else
  if u = 13179043125 then (7196540573,7382987272,2) else
  if u = 13946754375 then (2337463231,2399291729,10) else
  (0,0,0)

def picks1 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 14376672675 then (3210949561,3288650051,2) else
  if u = 16038499725 then (184324396,189593363,122) else
  if u = 16249888125 then (9509137621,9773257471,2) else
  if u = 17616057075 then (5659235177,5829426047,2) else
  if u = 17785310625 then (3004206437,3089733296,10) else
  if u = 17816019075 then (10679906189,10959716543,2) else
  if u = 19193614425 then (15281509067,15760121054,2) else
  if u = 19320733125 then (17866374989,18385449844,2) else
  if u = 20088444375 then (15984560591,16453099486,2) else
  if u = 20771171775 then (44959557,46415314,790) else
  if u = 20856155625 then (2092235273,2154064642,2) else
  if u = 20917572525 then (14810085701,14987023718,2) else
  if u = 22790787975 then (15966358319,16176663251,2) else
  if u = 23159289375 then (18520657403,19079546209,2) else
  if u = 24664003425 then (30221739,30651271,790) else
  if u = 24694711875 then (23696225547,24419637352,2) else
  (0,0,0)

def picks2 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 25032504825 then (13161089353,13353731984,2) else
  if u = 25462423125 then (198214117,204297061,50) else
  if u = 25503843825 then (8238842412,8525385377,2) else
  if u = 25800216075 then (23095253211,23769356276,2) else
  if u = 26997845625 then (1405529129,1449075124,2) else
  if u = 27081401175 then (19005437351,19678134224,2) else
  if u = 27089970975 then (43907093,44595544,790) else
  if u = 28533268125 then (22732885493,23443144537,2) else
  if u = 28658958525 then (3572297790,3700697893,10) else
  if u = 29300979375 then (721393,744019,230) else
  if u = 29515938525 then (6971847,7089733,790) else
  if u = 30283649775 then (11533312239,11724427388,2) else
  if u = 30836401875 then (14218252579,14667373714,2) else
  if u = 32156865225 then (25027511961,25457367731,2) else
  if u = 33262369425 then (8234314945,8382871517,2) else
  if u = 33391630575 then (15413858639,15988484057,2) else
  (0,0,0)

def picks3 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 34030080675 then (4365638631,4442971522,10) else
  if u = 34674958125 then (25058404677,25861770979,2) else
  if u = 35258418675 then (3710505213,3826690631,2) else
  if u = 35319835575 then (31934025415,32529488129,2) else
  if u = 35442669375 then (14887197263,15365700796,2) else
  if u = 36210380625 then (2828741873,2919885832,2) else
  if u = 36241089075 then (13915707523,14183907119,2) else
  if u = 36546745275 then (1415354179,1469109142,10) else
  if u = 37377301725 then (4412580569,4497240763,10) else
  if u = 38482805925 then (15465138957,15772576403,2) else
  if u = 39281225625 then (17853442225,18433766311,2) else
  if u = 39649727025 then (6338773713,6459381458,2) else
  if u = 39701859975 then (27021122563,28063311173,2) else
  if u = 40048936875 then (19277599171,19905454192,2) else
  if u = 40540272075 then (24397394837,25182017633,2) else
  if u = 40724522775 then (7516318763,7669798081,10) else
  (0,0,0)

def picks4 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 41279417325 then (11055670310,11484968537,2) else
  if u = 42352070625 then (8443091841,8719586284,2) else
  if u = 42856974675 then (6720432217,6983017439,2) else
  if u = 43119781875 then (6459374975,6671264401,2) else
  if u = 43396157925 then (7298608609,7442498788,10) else
  if u = 43549700175 then (24954186415,25465771847,2) else
  if u = 44655204375 then (799645047,825960142,50) else
  if u = 46958338125 then (1057325491,1092273518,46) else
  if u = 47142588825 then (21565009065,22002647312,2) else
  if u = 47449673325 then (9320115045,9522696704,2) else
  if u = 47589646725 then (25482629007,26494369178,2) else
  if u = 47664632475 then (1834014911,1872877207,10) else
  if u = 47726049375 then (11641786907,12027111337,2) else
  if u = 49015804275 then (19385545195,19783927778,2) else
  if u = 50744761425 then (39496204854,41078361359,2) else
  if u = 51134687325 then (23624023893,24174483539,2) else
  (0,0,0)

def picks5 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 51779564775 then (37697554007,38518219958,2) else
  if u = 51933107025 then (5617413045,5743386604,10) else
  if u = 52209483075 then (41828688567,43232174846,2) else
  if u = 52322318775 then (1101116355,1145403377,50) else
  if u = 53837030925 then (15059625237,15391339127,2) else
  if u = 54113406975 then (9023739411,9238890163,10) else
  if u = 55477433475 then (40658562935,42305884958,2) else
  if u = 56416540725 then (25349975741,25933183631,2) else
  if u = 57460628025 then (10732854157,10995290641,10) else
  if u = 58596840675 then (44795855367,46324854434,2) else
  if u = 58632548175 then (12820282863,13343096204,2) else
  if u = 58658257575 then (51345002311,52539468014,2) else
  if u = 60210105525 then (41577628,43278233,230) else
  if u = 63049565925 then (50969952493,52252542377,2) else
  if u = 63365220225 then (54320767038,56554834463,2) else
  if u = 65352699675 then (557611427,576932936,2) else
  (0,0,0)

def picks6 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 66949539075 then (40920853931,41975522624,2) else
  if u = 69007005225 then (13429620109,13776850267,10) else
  if u = 70849512225 then (4471582821,4589259658,10) else
  if u = 71253006975 then (48413193519,50427365918,2) else
  if u = 72830564325 then (27833159873,28993433732,2) else
  if u = 73275479775 then (11402452059,11704225819,10) else
  if u = 74408121675 then (12224369037,12734934419,2) else
  if u = 74964444525 then (20721955621,21269806778,2) else
  if u = 77543954325 then (729795029,749506262,50) else
  if u = 77943164175 then (40398040239,41476519832,2) else
  if u = 79601420475 then (62377032947,64064249861,2) else
  if u = 80718351075 then (36424909839,37956687962,2) else
  if u = 82295908425 then (46988564229,48967623764,2) else
  if u = 82764390825 then (5313580505,5458678334,2) else
  if u = 84238396425 then (7669678749,7881304972,10) else
  if u = 87585617475 then (6513659959,6695071948,10) else
  (0,0,0)

def picks7 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 87831285075 then (7808326033,8088797741,2) else
  if u = 90349377975 then (12680767523,13040067637,10) else
  if u = 96061149675 then (20059526803,20787055784,2) else
  if u = 98149324275 then (63123370811,64948792373,2) else
  if u = 102049297425 then (45201616113,46520467112,2) else
  if u = 107423276175 then (395560747,407274388,10) else
  if u = 111691750725 then (18616975873,19173096292,10) else
  if u = 113626383075 then (11611928787,12040200788,2) else
  if u = 121334204025 then (110168170377,113523520118,2) else
  if u = 142737993675 then (135173614417,140261159309,2) else
  if u = 153178866675 then (1951581433,2025456371,2) else
  if u = 163988241075 then (12744042431,13229031278,2) else
  if u = 165155162175 then (107384484827,110280275527,2) else
  if u = 181399932225 then (46433044913,47754160318,2) else
  if u = 186712494075 then (48542905121,50408044181,2) else
  if u = 195126609375 then (183469436335,186927367924,2) else
  (0,0,0)

def picks8 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 197644702275 then (130594195539,134472405526,2) else
  if u = 198627372675 then (120585235157,125238490409,2) else
  if u = 213889472325 then (19073431041,19660025954,10) else
  if u = 214319390625 then (105628493497,107774990791,2) else
  if u = 233512171875 then (61910005435,63244534612,2) else
  if u = 252704953125 then (179041231,183088547,790) else
  if u = 262623782475 then (16081383559,16614498163,2) else
  if u = 263729286675 then (46792472679,48630910634,2) else
  if u = 277855173675 then (124333119873,129232789031,2) else
  if u = 278868552525 then (212931643909,220121392456,2) else
  if u = 282645691875 then (74362338233,75391372559,2) else
  if u = 292349562075 then (108028922143,112298231858,2) else
  if u = 295113322575 then (3258105555,3369900842,10) else
  if u = 310283296875 then (80921185967,82942842781,2) else
  if u = 329476078125 then (310430284293,318375021022,2) else
  if u = 343847632725 then (129557141245,134175513733,2) else
  (0,0,0)

def picks9 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 348668859375 then (27698826039,28422756479,10) else
  if u = 359416816875 then (15360843731,15611689976,2) else
  if u = 376337172825 then (46445027973,48133135373,10) else
  if u = 400962493125 then (869222215,887200538,122) else
  if u = 406247203125 then (201564224541,207099104971,2) else
  if u = 408826712925 then (351103362261,364071352162,2) else
  if u = 425071482975 then (262579519595,272346359203,2) else
  if u = 440401426875 then (3845321209,3930532097,2) else
  if u = 441316253025 then (154093263785,159862120441,2) else
  if u = 444632765625 then (56788407405,58387176296,10) else
  if u = 445400476875 then (291355465319,296691921818,2) else
  if u = 479840360625 then (409038787827,418608908954,2) else
  if u = 483018328125 then (59224207541,60926136094,2) else
  if u = 490050563175 then (470666692415,488583517282,2) else
  if u = 502211109375 then (71913905103,73999103236,2) else
  if u = 519279294375 then (112411605,115159849,790) else
  (0,0,0)

def picks10 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 521403890625 then (272116360401,280071829642,2) else
  if u = 522540103275 then (147478047215,153144398521,2) else
  if u = 538784873325 then (9079365213,9429675016,50) else
  if u = 577262561175 then (6294151447,6460919117,50) else
  if u = 578982234375 then (520981538167,536538065584,2) else
  if u = 617367796875 then (10292557515,10603516102,2) else
  if u = 634042485225 then (18607701569,19128353645,50) else
  if u = 637596095625 then (438212986385,449970182552,2) else
  if u = 645005401875 then (8531338701,8712896296,142) else
  if u = 677035029375 then (96742919087,99397601924,2) else
  if u = 690822409275 then (16004768267,16472499422,50) else
  if u = 716473963125 then (44370558795,45612255118,10) else
  if u = 738559766025 then (406451532446,416909049071,1) else
  if u = 747602333325 then (12066643,12432044,3950) else
  if u = 834790764375 then (166267972263,171141441407,2) else
  if u = 881460466875 then (322970496265,330524629031,2) else
  (0,0,0)

def picks11 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 913668631875 then (130154556527,134059925932,10) else
  if u = 915246189225 then (1391291624780,1429876183553,1) else
  if u = 917942105475 then (28734290395,29673249299,50) else
  if u = 974722029525 then (36916320437,38145320012,50) else
  if u = 992546499375 then (947839135315,976834139573,2) else
  if u = 1013506801875 then (767563837433,786162353333,2) else
  if u = 1031501953575 then (16364049487,16917787562,50) else
  if u = 1031985433125 then (817987193105,843221950412,2) else
  if u = 1071424366875 then (383611608895,395538107714,2) else
  if u = 1161705781575 then (1073650520255,1102397381717,2) else
  if u = 1201841725725 then (25826206253,26734578206,50) else
  if u = 1305237076875 then (323793077995,332086379996,2) else
  if u = 1315401573825 then (4009845657,4153683404,50) else
  if u = 1325411100225 then (2484978961873,2561331473771,1) else
  if u = 1428961421925 then (11360743557,11774950397,50) else
  if u = 1464921016875 then (500278178891,513379424084,2) else
  (0,0,0)

def picks12 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 1485741345975 then (18714375671,19401570173,50) else
  if u = 1539327591225 then (30215966637,31071300712,10) else
  if u = 1573813180575 then (321748785539,325799005273,2) else
  if u = 1633817491875 then (821725272463,843666841286,2) else
  if u = 1728614477025 then (1272478427833,1290360353107,2) else
  if u = 1811298764025 then (3048131354998,3148272842501,1) else
  if u = 1991018182275 then (266271365959,274149782242,10) else
  if u = 2082638628225 then (161452003472,166893293543,1) else
  if u = 2150763539175 then (1192153939311,1209652955038,2) else
  if u = 2195782126875 then (133562814085,137297385341,2) else
  if u = 2362314051225 then (1742618141569,1770754800967,2) else
  if u = 2401528741875 then (1437578508739,1478272635884,2) else
  if u = 2472956596575 then (190346665227,193299391609,2) else
  if u = 2523410579925 then (6137864543,6326137246,790) else
  if u = 2573864563275 then (388294329223,395041294219,2) else
  if u = 2682110421225 then (5156377792378,5337353187191,1) else
  (0,0,0)

def picks13 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 2716198229025 then (2207503562321,2244989799706,2) else
  if u = 2959439861475 then (396871668451,404099493742,2) else
  if u = 3010242350025 then (4905148187440,5080152382889,1) else
  if u = 3184778467575 then (1550902974435,1577086846633,2) else
  if u = 3357304967025 then (1708284017435,1770117611381,1) else
  if u = 3498035366025 then (158953520721,161870935597,2) else
  if u = 3574407281175 then (1397797300051,1422193116607,2) else
  if u = 3811292264475 then (1792801837699,1827916126204,2) else
  if u = 3925988325225 then (2756002579065,2808159290788,2) else
  if u = 3986514680175 then (2360894381327,2403302132128,2) else
  if u = 4128879054375 then (1601896900543,1632456187102,2) else
  if u = 4277569369275 then (1048487195979,1069622429266,2) else
  if u = 4378630878225 then (3574904150465,3644382560302,2) else
  if u = 4534998305625 then (3678330885897,3753924307468,2) else
  if u = 4671128864475 then (95734182023,98905472503,10) else
  if u = 4770747076275 then (3128790519627,3193458634564,2) else
  (0,0,0)

def picks14 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 4878165234375 then (1080383111415,1100732055424,2) else
  if u = 4941117556875 then (3877303429283,3961774545376,2) else
  if u = 5064319858275 then (4783170414679,4893215558527,2) else
  if u = 5347236808125 then (814407189737,833004851864,10) else
  if u = 5357708389575 then (5074767529627,5172259848493,2) else
  if u = 5357984765625 then (2933865586593,2993448459541,2) else
  if u = 5592658740525 then (940339986009,972079181881,10) else
  if u = 5683893545475 then (2564891273731,2625371994058,2) else
  if u = 5837804296875 then (640430606707,654227659612,2) else
  if u = 5859730130175 then (4620086896463,4710430355932,2) else
  if u = 5884696100025 then (1600923349929,1634039182612,2) else
  if u = 5980782840075 then (5810313733949,5935836076607,2) else
  if u = 6035474589525 then (5784440707757,5924360651071,2) else
  if u = 6317623828125 then (330194119,337654172,790) else
  if u = 6339211868475 then (5097408485307,5220219489682,2) else
  if u = 6411683810475 then (2444958207411,2498553295684,2) else
  (0,0,0)

def picks15 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 6436097028225 then (4543938496281,4639494155713,2) else
  if u = 6565594561875 then (3699454015627,3792731682988,2) else
  if u = 6731328066525 then (3591156759077,3679865252209,2) else
  if u = 6931209367575 then (1882890974431,1920846607474,2) else
  if u = 6971713813125 then (4280818970925,4391365399306,2) else
  if u = 7012463926275 then (65774147755,67238600818,146) else
  if u = 7066142296875 then (1490537622261,1510699612559,2) else
  if u = 7123444264575 then (1119593610547,1147857276698,10) else
  if u = 7605259845075 then (2232583200227,2286421012148,2) else
  if u = 7612967666025 then (6431321596169,6570455565466,2) else
  if u = 7757082421875 then (4448341303551,4559418342781,2) else
  if u = 8294725964475 then (3545898767431,3626994013837,2) else
  if u = 8484366354525 then (97403245057,100179326624,122) else
  if u = 8519634652275 then (4731478613795,4851416682742,2) else
  if u = 8985420421875 then (3365164878765,3419068150601,2) else
  if u = 9046622362725 then (3800620550557,3899280115279,2) else
  (0,0,0)

def picks16 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 9317931518475 then (644322142911,660877570783,2) else
  if u = 9318894192675 then (1195052234487,1230890202806,2) else
  if u = 9424674090675 then (524162801785,537851584889,2) else
  if u = 9573610073175 then (1499278049127,1539012093893,10) else
  if u = 9894298416525 then (417790664469,428780389471,2) else
  if u = 10024062328125 then (21834969984,22279741163,122) else
  if u = 10153422030825 then (9397117640292,9690637337117,2) else
  if u = 10470665314575 then (1086094859139,1115254202402,10) else
  if u = 10987949868975 then (1389314393667,1434181698343,10) else
  if u = 11010035671875 then (2224220362921,2272809828347,2) else
  if u = 11021759158275 then (9315946671335,9560971377931,2) else
  if u = 11135011921875 then (1183297425587,1204600488068,2) else
  if u = 11154573204525 then (2137064586661,2196531502522,2) else
  if u = 11703517456725 then (32890506107,33775657141,206) else
  if u = 11996009015625 then (8896034182808,9101374390829,2) else
  if u = 12199766008725 then (9722613948349,9996525786928,2) else
  (0,0,0)

def picks17 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 12385275755175 then (1504557162827,1545866091674,10) else
  if u = 12981982359375 then (9810164773,10046916724,790) else
  if u = 13648314303675 then (12978446458535,13356164935598,2) else
  if u = 14430550650525 then (13340083933621,13724030644846,2) else
  if u = 14431564029375 then (234833078143,239203238501,50) else
  if u = 15794067247425 then (2649370946685,2727463200971,10) else
  if u = 15851062130625 then (538771455961,549591626984,50) else
  if u = 16125135046875 then (14676138177653,14983860302351,2) else
  if u = 17270560231875 then (221523501699,226245831938,50) else
  if u = 18463994150625 then (29785721185677,30317357494871,1) else
  if u = 18651703479075 then (9831201823011,10138210174388,2) else
  if u = 18690058333125 then (96753975,98918053,19750) else
  if u = 20904475371075 then (19391970243,19801817932,50) else
  if u = 22881154730625 then (1756312383184,1791153036803,1) else
  if u = 24822290130525 then (16955733555368,17404981862131,2) else
  if u = 24974573334075 then (12733093400847,13009113053258,2) else
  (0,0,0)

def picks18 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 26582467776075 then (848374527095,868434326659,50) else
  if u = 27263826864675 then (14005275188573,14397145137529,2) else
  if u = 29042644539375 then (25970537515415,26461035850967,2) else
  if u = 29705363598825 then (8793615694027,9050602022878,2) else
  if u = 32941819269675 then (310138320755,318091817662,50) else
  if u = 33135277505625 then (861786279064,881441133841,71) else
  if u = 35429045892525 then (11525902553021,11855259726296,2) else
  if u = 38483189780625 then (5061488626949,5164780581067,10) else
  if u = 38913870078675 then (24789059259057,25534297831139,2) else
  if u = 40384073544075 then (36028561528285,36900154574003,2) else
  if u = 59679257476725 then (682412760513,701731143004,122) else
  if u = 62017562400075 then (30399970640575,31196288943098,2) else
  if u = 93898983064725 then (11288991999217,11421318762326,10) else
  if u = 121452109118775 then (14143303776579,14326907404466,10) else
  if u = 133398218212425 then (14377599759517,14585311831694,10) else
  if u = 149519571001875 then (100571509477039,101954864767082,2) else
  (0,0,0)

def picks19 (u : ℕ) : ℕ × ℕ × ℕ :=
  if u = 153928045375425 then (376670079307,381962369678,790) else
  if u = 169068508854975 then (335907572789,341119852172,790) else
  if u = 184208972334525 then (253618225639,257865303314,790) else
  if u = 284938860732975 then (52849532405563,53719577191019,10) else
  if u = 312965633919825 then (12188841087221,12407423211716,10) else
  if u = 340992407106675 then (22608083815351,23041364067647,10) else
  if u = 341152183172025 then (33735127590253,34311305360153,10) else
  if u = 374708135615175 then (56520835337555,57569333320607,10) else
  if u = 404311388499675 then (1327697727743,1351102836026,10) else
  if u = 408264088058325 then (17488096147185,17834067705374,10) else
  if u = 444079721794725 then (12992209627585,13240364992529,10) else
  if u = 483848055089775 then (372065769083,379631205683,10) else
  if u = 542487897830925 then (86626328282777,88636439828747,10) else
  if u = 642921388269975 then (107435444101507,109987742959004,10) else
  if u = 682689721565025 then (115013772692261,117816138116528,10) else
  (0,0,0)

def coeff (u : ℕ) : ℕ × ℕ × ℕ :=
  if u ≤ 13946754375 then picks0 u else
  if u ≤ 24694711875 then picks1 u else
  if u ≤ 33391630575 then picks2 u else
  if u ≤ 40724522775 then picks3 u else
  if u ≤ 51134687325 then picks4 u else
  if u ≤ 65352699675 then picks5 u else
  if u ≤ 87585617475 then picks6 u else
  if u ≤ 195126609375 then picks7 u else
  if u ≤ 343847632725 then picks8 u else
  if u ≤ 519279294375 then picks9 u else
  if u ≤ 881460466875 then picks10 u else
  if u ≤ 1464921016875 then picks11 u else
  if u ≤ 2682110421225 then picks12 u else
  if u ≤ 4770747076275 then picks13 u else
  if u ≤ 6411683810475 then picks14 u else
  if u ≤ 9046622362725 then picks15 u else
  if u ≤ 12199766008725 then picks16 u else
  if u ≤ 24974573334075 then picks17 u else
  if u ≤ 149519571001875 then picks18 u else
  if u ≤ 682689721565025 then picks19 u else
  (0,0,0)

set_option synthInstance.maxSize 32768 in
def checkRow (k p u s A g t j : ℕ) : Bool :=
  let r := (s*j-A*t)/g
  decide (g*r+A*t = s*j → s ∣ 2*u*r+t → (p+2)^k ≤ r → u*r < 10^21 →
    Nat.Coprime 1518 r →
    ∀ x : Fin 350, p+2 ≤ x.val → x.val ∣ r → x.val^k ≤ r →
      (x.val^2 ∣ r ∨ s*(x.val+1) ∣ 2*u*r+t) → False)

def cert (k p u s : ℕ) : Bool :=
  let A := (coeff u).1
  let B := (coeff u).2.1
  let g := (coeff u).2.2
  decide ((22 < g ∧ g ∣ 2*u ∧ g ∣ s) ∨
    (2*u*A = s*B+g ∧ 0 < g ∧ g*((10^21-1)/u)+A*22 < s*32 ∧ s*350^k ≤ 2*u*349^k ∧
    ∀ j : Fin 32, checkRow k p u s A g 2 j.val = true ∧ checkRow k p u s A g 7 j.val = true ∧
      checkRow k p u s A g 11 j.val = true ∧ checkRow k p u s A g 22 j.val = true))

set_option synthInstance.maxSize 32768 in
def verify (p u s : ℕ) : Bool :=
  cert 4 p u s || decide (s*160^4 ≤ 2*u*159^4 ∧
    ∀ x : Fin 160, p+2 ≤ x.val → x.val.Prime →
      ∀ e : Fin 8, 1 ≤ e.val →
        let v := u*x.val^e.val
        let b := s*geo x.val e.val
        v*(x.val+2)^3 < 10^21 → ¬3 ∣ b → cert 3 x.val v b = true)

def row (q p : ℕ) :=
  q+2 ≤ p → 9*5^2*23^2*q*p*(p+2)^4 < 10^21 → p.Prime →
    ∀ a : Fin 13, 2 ≤ a.val → ¬3 ∣ geo 5 a.val →
    ∀ b : Fin 7, 2 ≤ b.val → ¬3 ∣ geo 23 b.val →
    ∀ c : Fin 6, 1 ≤ c.val → ¬3 ∣ geo q c.val →
    start q p a.val b.val c.val 1 * (p+2)^4 < 10^21 →
    ∀ d : Fin 6, 1 ≤ d.val →
    let u := start q p a.val b.val c.val d.val
    let s := sig q p a.val b.val c.val d.val
    u * (p+2)^4 < 10^21 → ¬3 ∣ s → verify p u s = true

def tab (q lo len : ℕ) := ∀ j : Fin len, row q (lo+j.val)

end

lemma useBlock {q lo len p : ℕ} (t : tab q lo len)
    (h1 : lo ≤ p) (h2 : p < lo+len) : row q p := by
  have h := t ⟨p-lo, by omega⟩
  dsimp only at h
  rw [Nat.add_sub_of_le h1] at h
  exact h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_0 : tab 43 0 60 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_60 : tab 43 60 5 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_65 : tab 43 65 6 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_71 : tab 43 71 9 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_80 : tab 43 80 15 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_95 : tab 43 95 6 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_101 : tab 43 101 7 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_108 : tab 43 108 9 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_117 : tab 43 117 33 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_150 : tab 43 150 70 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_220 : tab 43 220 130 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_350 : tab 43 350 170 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block43_520 : tab 43 520 220 := by
  unfold tab row
  decide +kernel

lemma table43 {p : ℕ} (h : p < 740) : row 43 p := by
  by_cases h60 : p < 60
  · exact useBlock block43_0 (by omega) (by omega)
  by_cases h65 : p < 65
  · exact useBlock block43_60 (by omega) (by omega)
  by_cases h71 : p < 71
  · exact useBlock block43_65 (by omega) (by omega)
  by_cases h80 : p < 80
  · exact useBlock block43_71 (by omega) (by omega)
  by_cases h95 : p < 95
  · exact useBlock block43_80 (by omega) (by omega)
  by_cases h101 : p < 101
  · exact useBlock block43_95 (by omega) (by omega)
  by_cases h108 : p < 108
  · exact useBlock block43_101 (by omega) (by omega)
  by_cases h117 : p < 117
  · exact useBlock block43_108 (by omega) (by omega)
  by_cases h150 : p < 150
  · exact useBlock block43_117 (by omega) (by omega)
  by_cases h220 : p < 220
  · exact useBlock block43_150 (by omega) (by omega)
  by_cases h350 : p < 350
  · exact useBlock block43_220 (by omega) (by omega)
  by_cases h520 : p < 520
  · exact useBlock block43_350 (by omega) (by omega)
  exact useBlock block43_520 (by omega) (by omega)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block47_0 : tab 47 0 80 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block47_80 : tab 47 80 55 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block47_135 : tab 47 135 145 := by
  unfold tab row
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 32768 in
lemma block47_280 : tab 47 280 460 := by
  unfold tab row
  decide +kernel

lemma table47 {p : ℕ} (h : p < 740) : row 47 p := by
  by_cases h80 : p < 80
  · exact useBlock block47_0 (by omega) (by omega)
  by_cases h135 : p < 135
  · exact useBlock block47_80 (by omega) (by omega)
  by_cases h280 : p < 280
  · exact useBlock block47_135 (by omega) (by omega)
  exact useBlock block47_280 (by omega) (by omega)

set_option synthInstance.maxSize 32768 in
lemma certified {k p u s t r x : ℕ} (h : cert k p u s = true)
    (ht : t=2 ∨ t=7 ∨ t=11 ∨ t=22) (hs : s ∣ 2*u*r+t) (hc : Nat.Coprime 1518 r) (hmin : (p+2)^k ≤ r) 
    (hx : p+2 ≤ x) (hxle : s*350^k ≤ 2*u*349^k → x < 350) (hxdiv : x ∣ r) (hx4 : x^k ≤ r)
    (hfactor : x^2 ∣ r ∨ s*(x+1) ∣ 2*u*r+t)
    (hn : 0 < u) (hl : u*r < 10^21) : False := by
  let A := (coeff u).1
  let B := (coeff u).2.1
  let g := (coeff u).2.2
  unfold cert at h
  rcases of_decide_eq_true h with ⟨hb,hdu,hds⟩|⟨he,hg,hlt,hcap,hr⟩
  · have hgt := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hdu r)).mpr (dvd_trans hds hs)
    have := Nat.le_of_dvd (show 0 < t by omega) hgt
    omega
  change 2*u*A = s*B+g at he
  change 0 < g at hg
  change g*((10^21-1)/u)+A*22 < s*32 at hlt
  have hd : s ∣ g*r+A*t := by
    have h1 : s ∣ s*(B*r)+(g*r+A*t) := by
      rw [show s*(B*r)+(g*r+A*t) = (2*u*r+t)*A by
        calc
          _ = (s*B+g)*r + A*t := by ring
          _ = _ := by rw [← he]; ring]
      exact dvd_mul_of_dvd_left hs A
    exact (Nat.dvd_add_iff_right (dvd_mul_right s (B*r))).mpr h1
  obtain ⟨j,hj⟩ := hd
  have hj' : j < 32 := by
    have h1 : r ≤ (10^21-1)/u := (Nat.le_div_iff_mul_le hn).mpr (by rw [Nat.mul_comm]; omega)
    have h2 := Nat.add_le_add (Nat.mul_le_mul_left g h1)
      (Nat.mul_le_mul_left A (show t ≤ 22 by omega))
    exact Nat.lt_of_mul_lt_mul_left (show s*j < s*32 by omega)
  have hd' : checkRow k p u s A g t j = true := by
    obtain ⟨h2,h7,h11,h22⟩ := hr ⟨j,hj'⟩
    rcases ht with rfl|rfl|rfl|rfl
    · exact h2
    · exact h7
    · exact h11
    · exact h22
  unfold checkRow at hd'
  dsimp only at hd'
  rw [show (s*j-A*t)/g = r by rw [← hj, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hg]] at hd'
  exact of_decide_eq_true hd' hj hs hmin hl hc ⟨x,hxle hcap⟩ hx hxdiv hx4
    hfactor

lemma sigstart {q p : ℕ} (hq : q = 43 ∨ q = 47) (hp : p.Prime) (hl : q+2 ≤ p) (a b c d : ℕ) :
    (∑ i ∈ (start q p a b c d).divisors, i) = sig q p a b c d := by
  have hq' : q.Prime := by rcases hq with rfl|rfl <;> decide
  have h5 : Nat.Coprime 9 (5^a) := (by decide : Nat.Coprime 9 5).pow_right a
  have h23 : Nat.Coprime (9*5^a) (23^b) :=
    ((by decide : Nat.Coprime 9 23).mul_left
      ((by decide : Nat.Coprime 5 23).pow_left a)).pow_right b
  have hsep : Nat.Coprime (9*5^a*23^b) (q^c) :=
    (((by rcases hq with rfl|rfl <;> decide : Nat.Coprime 9 q).mul_left
      ((by rcases hq with rfl|rfl <;> decide : Nat.Coprime 5 q).pow_left a)).mul_left
        ((by rcases hq with rfl|rfl <;> decide : Nat.Coprime 23 q).pow_left b)).pow_right c
  have hp' : Nat.Coprime (9*5^a*23^b*q^c) (p^d) := by
    apply Nat.Coprime.pow_right
    exact ((((sep (by decide : Nat.Prime 3) hp (by omega)).pow_right 2).mul_right
      ((sep (by decide : Nat.Prime 5) hp (by omega)).pow_right a)).mul_right
        ((sep (by decide : Nat.Prime 23) hp (by omega)).pow_right b) |>.mul_right
          ((sep (hq' : Nat.Prime q) hp (by omega)).pow_right c)).symm
  unfold start sig
  rw [hp'.sum_divisors_mul, hsep.sum_divisors_mul, h23.sum_divisors_mul, h5.sum_divisors_mul,
    sigpow hp, sigpow (hq' : Nat.Prime q), sigpow (by decide : Nat.Prime 23),
    sigpow (by decide : Nat.Prime 5), show (∑ i ∈ (9:ℕ).divisors, i) = 13 by decide]

lemma finite {q p a b c d : ℕ} (hq : q = 43 ∨ q = 47) (hp : q+2 ≤ p) (hpr : p.Prime)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hl : start q p a b c d * (p+2)^4 < 10^21) (hs : ¬3 ∣ sig q p a b c d) :
    verify p (start q p a b c d) (sig q p a b c d) = true ∧
      9*5^2*23^2*43*p ≤ start q p a b c d := by
  have hq0 : 43 ≤ q := by omega
  have h0 : 45 ≤ p := by omega
  have hl0 : start q p a b c d * 47^4 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 47 ≤ p+2) 4)) hl
  have hbnd : ∀ i j k l : ℕ, i ≤ a → j ≤ b → k ≤ c → l ≤ d →
      9*5^i*23^j*43^k*45^l*47^4 < 10^21 := by
    intro i j k l hi hj hk hll
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 5) hi))
      (Nat.pow_le_pow_right (by decide : 0 < 23) hj))
      ((Nat.pow_le_pow_left hq0 _).trans (Nat.pow_le_pow_right (by omega) hk)))
      ((Nat.pow_le_pow_left h0 _).trans (Nat.pow_le_pow_right (by omega) hll)))) hl0
  have h1 : a < 13 := by
    by_contra! hn
    exact (by decide : ¬9*5^13*23^1*43^1*45^1*47^4 < 10^21)
      (hbnd _ _ _ _ hn hb hc hd)
  have h2 : b < 7 := by
    by_contra! hn
    exact (by decide : ¬9*5^2*23^7*43^1*45^1*47^4 < 10^21)
      (hbnd _ _ _ _ ha hn hc hd)
  have h3 : c < 6 := by
    by_contra! hn
    exact (by decide : ¬9*5^2*23^1*43^6*45^1*47^4 < 10^21)
      (hbnd _ _ _ _ ha hb hn hd)
  have h4 : d < 6 := by
    by_contra! hn
    exact (by decide : ¬9*5^2*23^1*43^1*45^6*47^4 < 10^21)
      (hbnd _ _ _ _ ha hb hc hn)
  have na : ¬3 ∣ geo 5 a := fun h => hs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _) _)
  have nb : ¬3 ∣ geo 23 b := fun h => hs (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _)
  have nc : ¬3 ∣ geo q c := fun h => hs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hbl : 2 ≤ b := by
    by_contra! hn
    rw [show b = 1 by omega] at nb
    exact nb (by decide)
  have hpre : start q p a b c 1 * (p+2)^4 < 10^21 := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hpr.pos hd))) hl
  have hbase : 9*5^2*23^2*43*p ≤ start q p a b c d := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0 < 5) ha))
      (Nat.pow_le_pow_right (by decide : 0 < 23) hbl))
      (powlower hq0 hc))
      (Nat.le_self_pow (by omega) p)
  have h5 : p < 740 := by
    by_contra! hn
    exact (by decide +kernel : ¬9*5^2*23^2*43*740*740^4 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul ((Nat.mul_le_mul_left _ hn).trans hbase)
        (Nat.pow_le_pow_left (by omega : 740 ≤ p+2) 4)) hl)
  refine ⟨?_, hbase⟩
  have hlb : 9*5^2*23^2*q*p*(p+2)^4 < 10^21 := by
    apply lt_of_le_of_lt _ hl
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by decide : 0 < 5) ha))
        (Nat.pow_le_pow_right (by decide : 0 < 23) hbl))
        (powlower (le_refl _) hc)) (powlower (le_refl _) hd))
  have tt : row q p := by
    rcases hq with rfl|rfl
    · exact table43 h5
    · exact table47 h5
  exact tt hp hlb hpr ⟨a,h1⟩ ha na ⟨b,h2⟩ hbl nb ⟨c,h3⟩ hc nc hpre
    ⟨d,h4⟩ hd hl hs

lemma geo_le {a x : ℕ} (hx : (a+1) ≤ x) (e : ℕ) : a*geo x e ≤ (a+1)*x^e := by
  induction e with
  | zero => simp [geo]
  | succ e ih =>
    rw [geo]
    have h0 : (a+1)*x^e ≤ x^(e+1) := by
      rw [pow_succ, Nat.mul_comm (x^e)]
      exact Nat.mul_le_mul_right _ hx
    rw [Nat.mul_add, Nat.add_mul, one_mul]
    rw [Nat.add_comm (a * geo x e)]
    exact Nat.add_le_add (le_refl _) (le_trans ih h0)

lemma ratio {a s u x y z w e f g h t : ℕ}
    (ha : 0 < a) (hb : s*(a+1)^4 ≤ 2*u*a^4)
    (hx : x ≤ y) (hy : y ≤ z) (hz : z ≤ w)
    (ht : 0 < t)
    (hs : s*geo x e*geo y f*geo z g*geo w h =
       2*u*(x^e*y^f*z^g*w^h)+t) : x < (a+1) := by
  by_contra! hh
  have hu := Nat.mul_le_mul hb (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (geo_le hh e) (geo_le (by omega : (a+1) ≤ y) f))
      (geo_le (by omega : (a+1) ≤ z) g)) (geo_le (by omega : (a+1) ≤ w) h))
  have hf : s*geo x e*geo y f*geo z g*geo w h ≤ 2*u*(x^e*y^f*z^g*w^h) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (a+1)^4*a^4 by positivity)
    convert hu using 1 <;> ring
  omega

lemma ratio3 {s u y z w f g h t : ℕ}
    (hb : s*350^3 ≤ 2*u*349^3)
    (hy : y ≤ z) (hz : z ≤ w) (ht : 0 < t)
    (hs : s*geo y f*geo z g*geo w h = 2*u*(y^f*z^g*w^h)+t) : y < 350 := by
  by_contra! hh
  have hu := Nat.mul_le_mul hb (Nat.mul_le_mul (Nat.mul_le_mul
    (geo_le (a := 349) hh f) (geo_le (a := 349) (by omega : 350 ≤ z) g))
    (geo_le (a := 349) (by omega : 350 ≤ w) h))
  have hf : s*geo y f*geo z g*geo w h ≤ 2*u*(y^f*z^g*w^h) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 350^3*349^3)
    convert hu using 1 <;> ring
  omega

lemma no_three {t n v : ℕ} (ht : t=2 ∨ t=7 ∨ t=11 ∨ t=22)
    (h3 : 3 ∣ n) (hd : v ∣ 2*n+t) : ¬3 ∣ v := by
  intro h
  have h1 := dvd_mul_of_dvd_right h3 2
  have h2 := (Nat.dvd_add_iff_right h1).mpr (dvd_trans h hd)
  omega

lemma factor {x e a b c : ℕ} (he : 0 < e) (h : a * geo x e ∣ c)
    (hd : x^e ∣ b) : x^2 ∣ b ∨ a*(x+1) ∣ c := by
  by_cases hi : e = 1
  · right
    simpa [hi, geo, Nat.add_comm] using h
  exact .inl (dvd_trans (pow_dvd_pow x (by omega : 2 ≤ e)) hd)

lemma freeSmall {x : ℕ} (hx : x.Prime) (h : 43 < x) : Nat.Coprime 1518 x := by
  have h2 := (sep (by decide : Nat.Prime 2) hx (by omega)).symm
  have h3 := (sep (by decide : Nat.Prime 3) hx (by omega)).symm
  have h11 := (sep (by decide : Nat.Prime 11) hx (by omega)).symm
  have h23 := (sep (by decide : Nat.Prime 23) hx (by omega)).symm
  exact ((h2.mul_left h3).mul_left h11).mul_left h23

set_option maxHeartbeats 1600000 in
lemma tail {p u s x y z w e f g h t : ℕ}
    (hp : 45 ≤ p) (hu : 9*5^2*23^2*43*p ≤ u) (h3 : 3 ∣ u)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (hx' : p+2 ≤ x) (hy' : x+2 ≤ y) (hz' : y+2 ≤ z) (hw' : z+2 ≤ w)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (ht : t=2 ∨ t=7 ∨ t=11 ∨ t=22)
    (hc : verify p u s = true)
    (hl : u*(x^e*(y^f*z^g*w^h)) < 10^21)
    (hs : s*geo x e*geo y f*geo z g*geo w h = 2*u*(x^e*(y^f*z^g*w^h))+t) :
    False := by
  let m := y^f*z^g*w^h
  let r := x^e*m
  have hmin : 9*5^2*23^2*43*45 ≤ u := (Nat.mul_le_mul_left _ hp).trans hu
  have hu0 : 0 < u := lt_of_lt_of_le (by decide) hmin
  have hxy : x ≤ y := by omega
  have hyz : y ≤ z := by omega
  have hzw : z ≤ w := by omega
  have ht0 : 0 < t := by omega
  have hfree : Nat.Coprime 1518 m :=
    (((freeSmall hy (by omega)).pow_right f).mul_right
      ((freeSmall hz (by omega)).pow_right g)).mul_right
      ((freeSmall hw (by omega)).pow_right h)
  have hm : y^3 ≤ m := by
    rw [show y^3 = y*y*y by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (powlower (le_refl _) hf)
      (powlower hyz hg)) (powlower (hyz.trans hzw) hh)
  have hr : x^4 ≤ r := by
    rw [show x^4 = x*x^3 by ring]
    exact Nat.mul_le_mul (powlower (le_refl _) he) ((Nat.pow_le_pow_left hxy 3).trans hm)
  have hrhs : s*geo x e*geo y f*geo z g*geo w h =
      2*u*(x^e*y^f*z^g*w^h)+t := by
    simpa only [Nat.mul_assoc] using hs
  have hxdiv : s * geo x e ∣ 2*u*r+t := by
    change s * geo x e ∣ 2*u*(x^e*(y^f*z^g*w^h))+t
    rw [← hs]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  unfold verify at hc
  rcases Bool.or_eq_true_iff.mp hc with h4|hnext
  · have hd : x^e ∣ r := dvd_mul_right _ _
    exact certified h4 ht (dvd_trans (dvd_mul_right _ _) hxdiv)
      (((freeSmall hx (by omega)).pow_right e).mul_right hfree)
      ((Nat.pow_le_pow_left hx' 4).trans hr) hx'
      (fun hb => ratio (a := 349) (by decide) hb hxy hyz hzw ht0 hrhs)
      (dvd_trans (dvd_pow_self _ he.ne') hd) hr (factor he hxdiv hd) hu0 hl
  obtain ⟨hb,htab⟩ := of_decide_eq_true hnext
  have hx160 : x < 160 := ratio (a := 159) (by decide) hb hxy hyz hzw ht0 hrhs
  have hel : e < 8 := by
    by_contra! hn
    have h47 : 47 ≤ x := by omega
    have h8 : 47^8 ≤ x^e := (Nat.pow_le_pow_left h47 _).trans
      (Nat.pow_le_pow_right hx.pos hn)
    have h9 : 47^3 ≤ m := (Nat.pow_le_pow_left (h47.trans hxy) _).trans hm
    exact (by decide +kernel : ¬9*5^2*23^2*43*45*(47^8*47^3) < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul hmin (Nat.mul_le_mul h8 h9)) hl)
  let v := u*x^e
  let b := s*geo x e
  have hvm : v*m < 10^21 := by
    change u*x^e*m < 10^21
    rw [Nat.mul_assoc]
    exact hl
  have hsig : b*geo y f*geo z g*geo w h = 2*v*m+t := by
    unfold v b m
    simpa only [Nat.mul_assoc] using hs
  have hydiv : b*geo y f ∣ 2*v*m+t := by
    rw [← hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hm0 : (x+2)^3 ≤ m := (Nat.pow_le_pow_left hy' _).trans hm
  have hbs : ¬3 ∣ b := by
    apply no_three ht (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 (x^e)) m)
    rw [← Nat.mul_assoc]
    exact dvd_trans (dvd_mul_right _ _) hydiv
  have hb3 : cert 3 x v b = true :=
    htab ⟨x,hx160⟩ hx' hx ⟨e,hel⟩ he (lt_of_le_of_lt (Nat.mul_le_mul_left v hm0) hvm) hbs
  have hd : y^f ∣ m := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hv0 : 0 < v := Nat.mul_pos hu0 (pow_pos hx.pos _)
  exact certified hb3 ht (dvd_trans (dvd_mul_right _ _) hydiv) hfree hm0 hy'
    (fun h => ratio3 h hyz hzw ht0 hsig)
    (dvd_trans (dvd_pow_self _ hf.ne') hd) hm (factor hf hydiv hd) hv0 hvm

set_option maxHeartbeats 2200000 in
lemma main {q p a b c d x y z w e f g h : ℕ} (hq : q = 43 ∨ q = 47) (hp : q+2 ≤ p) (hp' : p.Prime)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hw : w.Prime)
    (hx' : p+2 ≤ x) (hy' : x+2 ≤ y) (hz' : y+2 ≤ z) (hw' : z+2 ≤ w)
    (he : 0 < e) (hf : 0 < f) (hg : 0 < g) (hh : 0 < h)
    (hl : start q p a b c d*x^e*y^f*z^g*w^h < 10^21)
    (hn : (start q p a b c d*x^e*y^f*z^g*w^h).Weird) : False := by
  let u := start q p a b c d
  have hi := init ha hb
  have hi0 := Nat.le_of_dvd hi.pos hi.core
  have hq' : q.Prime := by rcases hq with rfl|rfl <;> decide
  have h41 := hi.step hq' (by omega) (by omega) (by omega) c
  have h41' := Nat.mul_le_mul hi0 (powlower (by omega : 41 ≤ q) hc)
  have lim : 9*5^a*23^b*q^c*p^5 < 10^21 := by
    rw [show p^5 = p*p*p*p*p by ring, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,
      ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (powlower (le_refl p) hd))
      (powlower (by omega : p ≤ x) he)) (powlower (by omega : p ≤ y) hf))
      (powlower (by omega : p ≤ z) hg)) (powlower (by omega : p ≤ w) hh)) hl
  have hu : Ready u p := h41.step hp' (by omega) (by omega)
    (limit (t := 2000) h41' lim (by decide +kernel) (by decide +kernel)) d
  have low0 : 5175*41*43 ≤ u := Nat.mul_le_mul h41' (powlower (by omega : 43 ≤ p) hd)
  have low1 : 5175*41*43*45 ≤ u*x^e :=
    Nat.mul_le_mul low0 (powlower (by omega : 45 ≤ x) he)
  have low2 : 5175*41*43*45*45 ≤ u*x^e*y^f :=
    Nat.mul_le_mul low1 (powlower (by omega : 45 ≤ y) hf)
  have low3 : 5175*41*43*45*45*45 ≤ u*x^e*y^f*z^g :=
    Nat.mul_le_mul low2 (powlower (by omega : 45 ≤ z) hg)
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
    (limit (t := 1300000000) low3 lim3 (by decide +kernel) (by decide +kernel)) h
  let s := sig q p a b c d
  let r := x^e*(y^f*z^g*w^h)
  have hn0 : Ready (u*x^e*y^f*z^g*w^h) w := rd3
  obtain ⟨t,ht,hσ⟩ := holes hn0.sums hn0.core hn0.pos hn
  have hmul : s*geo x e*geo y f*geo z g*geo w h = 2*u*r+t := by
    have h1 := ((rd2.free w hw (by omega)).symm.pow_right h).sum_divisors_mul
    have h2 := ((rd1.free z hz (by omega)).symm.pow_right g).sum_divisors_mul
    have h3 := ((rd0.free y hy (by omega)).symm.pow_right f).sum_divisors_mul
    have h4 := ((hu.free x hx (by omega)).symm.pow_right e).sum_divisors_mul
    rw [h1,h2,h3,h4,sigpow hw,sigpow hz,sigpow hy,sigpow hx] at hσ
    unfold u at hσ
    rw [sigstart hq hp' hp] at hσ
    simpa only [u,s,r,Nat.mul_assoc] using hσ
  have h3 : 3 ∣ u := dvd_trans (by decide : 3 ∣ 5175) hu.core
  have hs : ¬3 ∣ s := by
    apply no_three ht (dvd_mul_of_dvd_left h3 r)
    rw [← Nat.mul_assoc, ← hmul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  have hcap : u*(p+2)^4 < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx' _)) lim0
  obtain ⟨hc0,hb0⟩ := finite hq hp hp' ha hb hc hd hcap hs
  have htotal : u*r < 10^21 := by simpa only [u,r,Nat.mul_assoc] using hl
  exact tail (by omega : 45 ≤ p) hb0 h3 hx hy hz hw hx' hy' hz' hw' he hf hg hh ht hc0 htotal hmul

lemma family (q : ℕ) (hq : q = 43 ∨ q = 47) :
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
  closes [(3,2,true),(5,2,false),(23,1,false),(q,1,false)] (q+2) 5 (10^21) := by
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
          exact main hq hp hp' ha hb hc hd hx hy hz hw hx' hy' hz' hw' he hf hg hh hlt hn


end WeirdPrefix

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  exact ⟨WeirdPrefix.family 43 (Or.inl rfl), WeirdPrefix.family 47 (Or.inr rfl)⟩
