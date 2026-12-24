import OMAReductions.R_oeis_a354717_R1

/-!
# A354717: recurrence from repeated equal gcds

In the stream obtained by deleting the isolated terms, call i a centre for q
if the gcds to its left and right are BOTH exactly the prime q. Count only
primes having at least k distinct centres. The cutoff k may depend on the
desired growth exponent. No bound on the size of any gcd is required.

The finite obstruction works for arbitrary m > 1. If m stops being locally
admissible, every sufficiently late occurrence of m^e*q (e positive) must
be a centre for q. After any multiple of m take the next stream term y.
If q divides y, the slot after y accepts every m^e*q. Thus if that slot's
value exceeds m^k*q, greed forces k distinct centres, provided q exceeds
the initial prefix. For prime m there must also be a multiple in every
late aligned block. Counting these blocks gives the reduction below.

Both hypotheses are estimates, not asserted here. The second is a
distribution question about individual values, independent of their order
in a prefix. It follows, for example, from tightness of the values divided
by the prefix length, by counting integers with small prime factors.

Source: https://oeis.org/A354717. Uses the greedy and phase theorems of
#163027. The use of earlier products is related to #304114, but no first
occurrence of a pair and no growth assumption at first occurrences is used.
-/

namespace OMA.R_oeis_a354717_R1_H1_R3
open OMA.S_oeis_a354717 Finset

/-- For each d there is a fixed multiplicity k such that along unbounded
prefixes at most N^(1/d) primes have k centres in the prefix. Centres are
counted by their middle indices. The right neighbour may be just outside. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ d : ℕ, 0 < d → ∃ k : ℕ, 0 < k ∧
    ∀ R : ℕ, ∃ N ≥ R, ∃ S : Finset ℕ, S.card ^ d ≤ N ∧
      ∀ q : ℕ, Nat.Prime q → (∃ I : Finset ℕ, k ≤ I.card ∧ ∀ i ∈ I,
        4 ≤ i ∧ i < N ∧ i%4 ≠ 0 ∧
        Nat.gcd (a (if i%4 = 1 then i-2 else i-1)) (a i) = q ∧
        Nat.gcd (a i) (a (if i%4 = 3 then i+2 else i+1)) = q) → q ∈ S

/-- Uniformly after excluding any N^(1/d) primes, almost all terms (here
31/32 suffices) retain a prime factor in (D,N/D]. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∃ d : ℕ, 0 < d ∧
    ∀ D : ℕ, 0 < D → ∃ L : ℕ, ∀ N ≥ L, ∀ S : Finset ℕ, S.card ^ d ≤ N →
      ∃ E : Finset ℕ, 32*E.card ≤ N ∧ ∀ j < N, j ∉ E →
        ∃ q > D, Nat.Prime q ∧ q ∣ a j ∧ D*q ≤ N ∧ q ∉ S

variable {a : ℕ → ℕ} {i j n m q K k N : ℕ}

/-- The next slot after a consecutive pair in the stream. -/
lemma pair_slot (ha : Valid a) (one : a 0 = 1)
    (lo : 4 ≤ i) (ci : i%4 ≠ 0) (jj : j = if i%4 = 3 then i+2 else i+1)
    (nn : n = if j%4 = 3 then j+2 else j+1)
    {b c : ℕ} (db : b ∣ a i) (dc : c ∣ a j) (hb : 1 < b) (hc : 1 < c) :
    ∀ t < n, n ≤ t+3 → ((a t).Coprime (b*c) ↔ t%4 = 0 ∨ n%4 = 0) := by
  have geo : n%4 ≠ 0 ∧ ∀ t < n, n ≤ t+3 →
      (t%4 ≠ 0 → t = i ∨ t = j) ∧
      (t%4 = 0 → (t < i ∧ i ≤ t+3 ∨ i < t ∧ t ≤ i+3) ∧
        (t < j ∧ j ≤ t+3 ∨ j < t ∧ t ≤ j+3)) := by
    split at jj <;> split at nn <;> refine ⟨by omega, ?_⟩ <;> intro t h g <;> omega
  intro t lt near
  have cop (r : ℕ) (pos : t < r ∧ r ≤ t+3 ∨ r < t ∧ t ≤ r+3)
      (ct : t%4 = 0) : (a t).Coprime (a r) := by
    rcases pos with ⟨l,h⟩|⟨l,h⟩
    · exact (FourCoprime.local_rule ha one l h).mpr (Or.inl ct)
    · exact ((FourCoprime.local_rule ha one l h).mpr (Or.inr ct)).symm
  obtain ⟨core,iso⟩ := geo.2 t lt near
  by_cases ct : t%4 = 0
  · obtain ⟨u,v⟩ := iso ct
    exact iff_of_true (Nat.coprime_mul_iff_right.mpr
      ⟨Nat.Coprime.of_dvd_right db (cop i u ct),
       Nat.Coprime.of_dvd_right dc (cop j v ct)⟩) (Or.inl ct)
  refine iff_of_false ?_ (not_or_intro ct geo.1)
  rcases core ct with rfl|rfl
  · exact Nat.not_coprime_of_dvd_of_dvd hb db (dvd_mul_right _ _)
  · exact Nat.not_coprime_of_dvd_of_dvd hc dc (dvd_mul_left _ _)

/-- If a late multiple is next to another term meeting m, the next
slot accepts m. The isolate is coprime to the multiple. -/
lemma one_hit (ha : Valid a) (one : a 0 = 1)
    (lo : 4 ≤ i) (ci : i%4 ≠ 0) (jj : j = if i%4 = 3 then i+2 else i+1)
    (nn : n = if j%4 = 3 then j+2 else j+1)
    (both : ¬ (a i).Coprime m ∧ ¬ (a j).Coprime m)
    (mult : m ∣ a i ∨ m ∣ a j) :
    ∀ t < n, n ≤ t+3 → ((a t).Coprime m ↔ t%4 = 0 ∨ n%4 = 0) := by
  intro t lt near
  have cn : n%4 ≠ 0 := by split at nn <;> omega
  by_cases ct : t%4 = 0
  · refine iff_of_true ?_ (Or.inl ct)
    have cop (r : ℕ) (d : m ∣ a r) (eq : r = i ∨ r = j) : (a t).Coprime m := by
      apply Nat.Coprime.of_dvd_right d
      have pos : t < r ∧ r ≤ t+3 ∨ r < t ∧ t ≤ r+3 := by
        split at jj <;> split at nn <;> omega
      rcases pos with ⟨l,h⟩|⟨l,h⟩
      · exact (FourCoprime.local_rule ha one l h).mpr (Or.inl ct)
      · exact ((FourCoprime.local_rule ha one l h).mpr (Or.inr ct)).symm
    exact mult.elim (fun d => cop i d (.inl rfl)) (fun d => cop j d (.inr rfl))
  · have loc : t = i ∨ t = j := by split at jj <;> split at nn <;> omega
    refine iff_of_false ?_ (not_or_intro ct cn)
    rcases loc with rfl|rfl
    · exact both.1
    · exact both.2

lemma central (ha : Valid a) (one : a 0 = 1)
    (no : ∀ t ≥ K, ¬ (∀ r < t, t ≤ r+3 → ((a r).Coprime m ↔ r%4 = 0 ∨ t%4 = 0)))
    (late : K+6 ≤ i) (div : m ∣ a i) : i%4 ≠ 0 := by
  intro h
  apply no i (by omega)
  intro r lr near
  exact iff_of_true (Nat.Coprime.of_dvd_right div
    ((FourCoprime.local_rule ha one lr near).mpr (Or.inr h))) (Or.inr h)

lemma exact_gcd {x y e : ℕ} (pr : Nat.Prime q) (eq : y = m^e*q)
    (free : x.Coprime m) (meet : ¬ x.Coprime y) : Nat.gcd x y = q := by
  have c := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left x y) (free.pow_right e)
  have d : Nat.gcd x y ∣ m^e*q := eq ▸ Nat.gcd_dvd_right x y
  exact (pr.eq_one_or_self_of_dvd _ (c.dvd_of_dvd_mul_left d)).resolve_left meet

lemma centre (ha : Valid a) (one : a 0 = 1) (hm : 1 < m)
    (no : ∀ t ≥ K, ¬ (∀ r < t, t ≤ r+3 → ((a r).Coprime m ↔ r%4 = 0 ∨ t%4 = 0)))
    (late : K+6 ≤ i) (pr : Nat.Prime q) {e : ℕ} (pos : 0 < e) (eq : a i = m^e*q) :
    i%4 ≠ 0 ∧ Nat.gcd (a (if i%4 = 1 then i-2 else i-1)) (a i) = q ∧
      Nat.gcd (a i) (a (if i%4 = 3 then i+2 else i+1)) = q := by
  have div : m ∣ a i := eq.symm ▸ (dvd_pow_self _ pos.ne').trans (dvd_mul_right _ q)
  have ci := central ha one no late div
  have hit := Nat.not_coprime_of_dvd_of_dvd hm div (dvd_refl m)
  let u := if i%4 = 1 then i-2 else i-1
  let v := if i%4 = 3 then i+2 else i+1
  have hu : u < i ∧ 4 ≤ u ∧ u%4 ≠ 0 ∧ i ≤ u+3 ∧
      i = (if u%4 = 3 then u+2 else u+1) := by
    unfold u
    split_ifs <;> omega
  have hv : i < v ∧ v ≤ i+3 ∧ v%4 ≠ 0 := by unfold v; split <;> omega
  refine ⟨ci,?_,?_⟩
  · apply exact_gcd pr eq
    · by_contra bad
      exact no v (by omega) (one_hit ha one hu.2.1 hu.2.2.1 hu.2.2.2.2 rfl
        ⟨bad,hit⟩ (.inr div))
    · exact fun h => ((FourCoprime.local_rule ha one hu.1 hu.2.2.2.1).mp h).elim hu.2.2.1 ci
  · rw [Nat.gcd_comm]
    apply exact_gcd pr eq
    · by_contra bad
      let w := if v%4 = 3 then v+2 else v+1
      exact no w (by unfold w; split <;> omega)
        (one_hit ha one (by omega) ci rfl rfl ⟨hit,bad⟩ (.inl div))
    · exact fun h => ((FourCoprime.local_rule ha one hv.1 hv.2.1).mp h.symm).elim ci hv.2.2

/-- At the second stream position after a multiple, either the chosen
value is small, or every prime as below is a repeated double gcd. -/
lemma repeated (ha : LexLeast a) (one : a 0 = 1) (hm : 1 < m)
    (no : ∀ t ≥ K, ¬ (∀ r < t, t ≤ r+3 → ((a r).Coprime m ↔ r%4 = 0 ∨ t%4 = 0)))
    (late : K+6 ≤ i) (div : m ∣ a i) (jj : j = if i%4 = 3 then i+2 else i+1)
    (nn : n = if j%4 = 3 then j+2 else j+1) (cap : n < N)
    (pr : Nat.Prime q) (dy : q ∣ a j) (past : ∀ r < K+6, a r < q)
    (big : m^k*q < a n) :
    ∃ I : Finset ℕ, k ≤ I.card ∧ ∀ t ∈ I, 4 ≤ t ∧ t < N ∧ t%4 ≠ 0 ∧
      Nat.gcd (a (if t%4 = 1 then t-2 else t-1)) (a t) = q ∧
      Nat.gcd (a t) (a (if t%4 = 3 then t+2 else t+1)) = q := by
  have ci := central ha.1 one no late div
  have n4 : 4 ≤ n := by split at jj <;> split at nn <;> omega
  have used (e : ℕ) (he : e < k) : ∃ t < n, a t = m^(e+1)*q := by
    have good : ∀ t < n, n ≤ t+3 →
        ((a t).Coprime (m^(e+1)*q) ↔ t%4 = 0 ∨ n%4 = 0) := by
      intro t lt near
      have h := pair_slot ha.1 one (by omega) ci jj nn div dy hm pr.one_lt t lt near
      rw [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff (Nat.succ_pos e)]
      rwa [Nat.coprime_mul_iff_right] at h
    have small := lt_of_le_of_lt (Nat.mul_le_mul_right q
      (Nat.pow_le_pow_right (by omega : 0 < m) (show e+1 ≤ k from he))) big
    by_contra! unused
    rw [FourCoprime.unique ha] at good small unused
    exact small.not_ge (FourCoprime.least_admissible n4
      (Nat.mul_pos (pow_pos (by omega : 0 < m) _) pr.pos) unused good)
  choose! f lf hf using used
  refine ⟨(range k).image f,?_,?_⟩
  · rw [card_image_of_injOn,card_range]
    intro x hx y hy eq
    have h : m^(x+1)*q = m^(y+1)*q :=
      (hf x (mem_range.mp hx)).symm.trans ((congrArg a eq).trans (hf y (mem_range.mp hy)))
    exact Nat.succ.inj (Nat.pow_right_injective hm (Nat.eq_of_mul_eq_mul_right pr.pos h))
  · intro t ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    have le := mem_range.mp he
    have hi : K+6 ≤ f e := by
      by_contra! low
      have lt := past (f e) low
      rw [hf e le] at lt
      exact lt.not_ge (Nat.le_mul_of_pos_left q (pow_pos (by omega) _))
    exact ⟨by omega,lt_trans (lf e le) cap,centre ha.1 one hm no hi pr (Nat.succ_pos e) (hf e le)⟩

/-- For every aligned block there is a late hit on p, unless the next
isolated slot is available. -/
lemma blocks (hp : Nat.Prime m)
    (no : ∀ t ≥ K, ¬ (∀ r < t, t ≤ r+3 → ((a r).Coprime m ↔ r%4 = 0 ∨ t%4 = 0)))
    (b : ℕ) : ∃ i, 4*(K+2+b) < i ∧ i < 4*(K+2+b)+4 ∧ m ∣ a i := by
  by_contra! h
  apply no (4*(K+2+b)+4) (by omega)
  intro r hr near
  exact iff_of_true (hp.coprime_iff_not_dvd.mpr (h r (by omega) hr)).symm (Or.inr (by omega))

/-- A disjoint count using one multiple per block. -/
lemma count (ha : LexLeast a) (hp : Nat.Prime m)
    (no : ∀ t ≥ K, ¬ (∀ r < t, t ≤ r+3 → ((a r).Coprime m ↔ r%4 = 0 ∨ t%4 = 0)))
    (size : 16*(K+6) ≤ N) (E : Finset ℕ) (few : 32*E.card ≤ N)
    (small : ∀ i j n : ℕ, K+6 ≤ i → m ∣ a i →
      j = (if i%4 = 3 then i+2 else i+1) → n = (if j%4 = 3 then j+2 else j+1) →
      j < N → n < N → j ∉ E → 32*a n ≤ N) : False := by
  choose f hf using blocks hp no
  let g (b : ℕ) := if f b%4 = 3 then f b+2 else f b+1
  let h (b : ℕ) := if g b%4 = 3 then g b+2 else g b+1
  have geo (b) : 4*(K+2+b) < f b ∧ f b < 4*(K+2+b)+4 ∧
      f b < g b ∧ g b ≤ f b+2 ∧ g b < h b ∧ h b ≤ g b+2 := by
    obtain ⟨l,u,_⟩ := hf b
    have gh : g b < h b ∧ h b ≤ g b+2 := by unfold h; split <;> omega
    refine ⟨l,u,?_,?_,gh⟩ <;> unfold g <;> split <;> omega
  have inj (x y) (eq : g x = g y ∨ h x = h y) : x = y := by
    have gx : g x%4 ≠ 0 := by
      have := geo x
      have c : f x%4 ≠ 0 := by omega
      unfold g; split <;> omega
    have gy : g y%4 ≠ 0 := by
      have := geo y
      have c : f y%4 ≠ 0 := by omega
      unfold g; split <;> omega
    have ge : g x = g y := by
      rcases eq with e|e
      · exact e
      · unfold h at e; split_ifs at e <;> omega
    have fy := geo y
    have fx := geo x
    unfold g at ge; split_ifs at ge <;> omega
  let T := range (N/8)
  have bad : (T.filter (fun b => g b ∈ E)).card ≤ E.card := by
    apply card_le_card_of_injOn g
    · exact fun b hb => (mem_filter.mp hb).2
    · exact fun x _ y _ hxy => inj x y (.inl hxy)
  have good : (T.filter (fun b => g b ∉ E)).card ≤ (range (N/32+1)).card := by
    apply card_le_card_of_injOn (fun b => a (h b))
    · intro b hb
      obtain ⟨ht,clean⟩ := mem_filter.mp hb
      have rb : b < N/8 := mem_range.mp ht
      have bounds := geo b
      have s := small (f b) (g b) (h b) (by omega) (hf b).2.2 rfl rfl
        (by omega) (by omega) clean
      exact mem_range.mpr (show a (h b) < N/32+1 by omega)
    · exact fun x _ y _ hxy => inj x y (.inr (ha.1.1 hxy))
  rw [card_range] at good
  have total := card_filter_add_card_filter_not (s := T) (fun b => g b ∈ E)
  have tc : T.card = N/8 := card_range _
  omega

theorem main : H1 → H2 → OMA.R_oeis_a354717_R1.H1 := by
  intro h1 h2 m hp K
  by_contra! no
  have ha := FourCoprime.lexicographically_least
  let a := Classical.choose (show ∃ a : ℕ → ℕ, LexLeast a from ⟨_,ha⟩)
  have hl : LexLeast a := Classical.choose_spec (show ∃ a : ℕ → ℕ, LexLeast a from ⟨_,ha⟩)
  have one : a 0 = 1 := by
    rw [FourCoprime.unique hl]
    exact FourCoprime.start (by decide : 0 < 4)
  have blocked : ∀ t ≥ K, ¬ (∀ r < t, t ≤ r+3 →
      ((a r).Coprime m ↔ r%4 = 0 ∨ t%4 = 0)) := by
    rw [FourCoprime.unique hl]
    exact no
  obtain ⟨d,dp,dist⟩ := h2 a hl
  obtain ⟨k,kp,freq⟩ := h1 a hl d dp
  let M := ∑ r : Fin (K+6), a r.val
  let D := M+32*m^k+1
  obtain ⟨L,hL⟩ := dist D (by unfold D; omega)
  obtain ⟨N,bound,S,sc,cover⟩ := freq (L+16*(K+6))
  obtain ⟨E,few,retain⟩ := hL N (by omega) S sc
  apply count hl hp blocked (by omega : 16*(K+6) ≤ N) E few
  intro i j n late div jj nn jN nN clean
  obtain ⟨q,large,pr,dy,lim,out⟩ := retain j jN clean
  have past : ∀ r < K+6, a r < q := by
    intro r hr
    have le : a r ≤ M := Finset.single_le_sum (f := fun r : Fin (K+6) => a r.val)
      (fun _ _ => Nat.zero_le _) (mem_univ (⟨r,hr⟩ : Fin (K+6)))
    unfold D at large
    omega
  have low : a n ≤ m^k*q := by
    by_contra! big
    exact out (cover q pr (repeated hl one hp.one_lt blocked late div jj nn nN pr dy past big))
  calc
    32*a n ≤ 32*(m^k*q) := Nat.mul_le_mul_left 32 low
    _ = 32*m^k*q := (Nat.mul_assoc _ _ _).symm
    _ ≤ D*q := Nat.mul_le_mul_right q (by unfold D; omega)
    _ ≤ N := lim

end OMA.R_oeis_a354717_R1_H1_R3
