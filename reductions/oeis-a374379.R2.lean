import OMAStatements.S_oeis_a374379

/-!
# Prime factors and radical classes in OEIS A374379

The squarefree complement of a preceding pair inside the primorial through p
bounds the first term divisible by p. This gives arbitrarily late triples
containing any prescribed finite prime support. The greedy rule fills each
individual radical class in increasing order and without skips.

The remaining hypotheses concern when a support becomes eligible again, and
whether smaller prime powers have occurred before a new prime term.

Sequence and numerical examples: https://oeis.org/A374379 .
Original sequence statement formalized by @mradon1337.
-/

namespace OMA.R_oeis_a374379_R2
open OMA.S_oeis_a374379
open Finset

/-- A squarefree support contained in a consecutive triple can later fill out a primorial
with the preceding pair, while supplying at least one new prime to that pair. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsA374379 a → ∀ s : ℕ, 1 < s → Squarefree s →
  ∀ n : ℕ, 3 ≤ n → s ∣ rad (a (n-2) * a (n-1) * a n) →
    ∃ j, n ≤ j ∧ ¬ s ∣ rad (a (j-2) * a (j-1)) ∧
      ∃ t, rad (a (j-2) * a (j-1) * s) = primorial t

/-- At a prime term, each smaller prime supplied by the preceding pair has already
occurred as the sole prime factor of some earlier entry. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA374379 a → ∀ n : ℕ, 3 ≤ n → (a n).Prime →
  ∀ p : ℕ, p.Prime → p < a n → p ∣ a (n-2) * a (n-1) →
    ∃ j, 1 ≤ j ∧ j < n ∧ rad (a j) = p

section


private theorem positive {a : ℕ → ℕ} (h : IsA374379 a) {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · interval_cases n <;> simp [h.1, h.2.1]
  · exact (h.2.2 n h3).1.1

private theorem fresh {a : ℕ → ℕ} (h : IsA374379 a) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  by_cases hj : 3 ≤ j
  · exact (h.2.2 j hj).1.2.1 i hi hij
  · have : i = 1 := by omega
    have : j = 2 := by omega
    subst i; subst j
    simp [h.1, h.2.1]

private theorem inj {a : ℕ → ℕ} (h : IsA374379 a) : Set.InjOn a {n | 1 ≤ n} := by
  intro i hi j hj he
  rcases lt_trichotomy i j with l | e | g
  · exact (fresh h hi l he).elim
  · exact e
  · exact (fresh h hj g he.symm).elim

private theorem radFactors (x : ℕ) : (rad x).primeFactors = x.primeFactors :=
  Nat.primeFactors_prod_primeFactors x

private theorem triple {a : ℕ → ℕ} (h : IsA374379 a) {n : ℕ} (hn : 3 ≤ n) :
    ∃ t, (a (n-2) * a (n-1) * a n).primeFactors = Nat.primesLE t := by
  obtain ⟨t, ht⟩ := (h.2.2 n hn).1.2.2.2
  exact ⟨t, (radFactors _).symm.trans ((congrArg Nat.primeFactors ht).trans (primeFactors_primorial t))⟩

private theorem supportBelow {a : ℕ → ℕ} (h : IsA374379 a) {p n : ℕ} (hp : p.Prime)
    (miss : ∀ i, 1 ≤ i → i ≤ n → ¬p ∣ a i) {i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    (a i).primeFactors ⊆ Nat.primesLE p := by
  intro q hq
  have pq := Nat.prime_of_mem_primeFactors hq
  apply Nat.mem_primesLE.mpr
  refine ⟨?_, pq⟩
  by_cases hi3 : 3 ≤ i
  · obtain ⟨t,ht⟩ := triple h hi3
    have ha := positive h (show 1 ≤ i-2 by omega)
    have hb := positive h (show 1 ≤ i-1 by omega)
    have hc := positive h hi
    rw [Nat.primeFactors_mul (Nat.mul_ne_zero ha.ne' hb.ne') hc.ne',
        Nat.primeFactors_mul ha.ne' hb.ne'] at ht
    have hqt := Nat.le_of_mem_primesLE (ht ▸ mem_union_right _ hq)
    by_contra! hlt
    have hpt := Nat.mem_primesLE.mpr (show p ≤ t ∧ p.Prime from ⟨by omega,hp⟩)
    rw [←ht, mem_union, mem_union] at hpt
    rcases hpt with (l|m)|r
    · exact miss _ (by omega) (by omega) (Nat.dvd_of_mem_primeFactors l)
    · exact miss _ (by omega) (by omega) (Nat.dvd_of_mem_primeFactors m)
    · exact miss _ hi hin (Nat.dvd_of_mem_primeFactors r)
  · interval_cases i
    · simp [h.1] at hq
    · rw [h.2.1, Nat.prime_two.primeFactors, mem_singleton] at hq
      exact hq ▸ hp.two_le

private theorem bounded {a : ℕ → ℕ} (h : IsA374379 a) {p n : ℕ} (hp : p.Prime) (hn : 3 ≤ n)
    (miss : ∀ i, 1 ≤ i → i < n → ¬p ∣ a i) : a n ≤ primorial p := by
  let v := a (n-2) * a (n-1)
  have hv : 0 < v := Nat.mul_pos (positive h (by omega)) (positive h (by omega))
  have hs : v.primeFactors ⊆ Nat.primesLE p := by
    dsimp [v]
    rw [Nat.primeFactors_mul (positive h (by omega)).ne' (positive h (by omega)).ne']
    exact union_subset (supportBelow h hp (n:=n-1) (fun i hi hj => miss i hi (by omega)) (by omega) (by omega))
      (supportBelow h hp (n:=n-1) (fun i hi hj => miss i hi (by omega)) (by omega) (by omega))
  let s := Nat.primesLE p \ v.primeFactors
  let k := ∏ q ∈ s, q
  have hks : k.primeFactors = s := Nat.primeFactors_prod fun _ hq =>
    Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1
  have hk : 0 < k := prod_pos fun q hq => (Nat.prime_of_mem_primesLE (mem_sdiff.mp hq).1).pos
  have hpv : ¬p ∣ v := by
    intro hd
    rcases hp.dvd_mul.mp hd with d|d
    · exact miss _ (by omega) (by omega) d
    · exact miss _ (by omega) (by omega) d
  have hps : p ∈ s := mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩, fun hpf => hpv (Nat.dvd_of_mem_primeFactors hpf)⟩
  have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors (hks ▸ hps)
  have good : a n ≤ k := by
    apply (h.2.2 n hn).2
    refine ⟨hk, ?_, ?_, p, ?_⟩
    · intro i hi hin eq
      exact miss i hi hin (eq ▸ hpk)
    · intro d
      have hdvd : p ∣ rad k := Nat.dvd_of_mem_primeFactors ((radFactors k).symm ▸ hks ▸ hps)
      exact hpv ((hdvd.trans d).trans (Nat.prod_primeFactors_dvd _))
    · change rad (v*k) = primorial p
      rw [rad, Nat.primeFactors_mul hv.ne' hk.ne', hks, show v.primeFactors ∪ s = Nat.primesLE p by
        ext q; simp only [s, mem_union, mem_sdiff]; specialize @hs q; tauto, primorial_eq_prod_primesLE]
  exact good.trans (Nat.le_of_dvd (primorial_pos p) (Finset.prod_dvd_prod_of_subset _ _ id sdiff_subset))

/-- Each prime divides an entry among the first primorial(p)+1 terms. -/
theorem first_factor_bound {a : ℕ → ℕ} (h : IsA374379 a) {p : ℕ} (hp : p.Prime) :
    ∃ i, 1 ≤ i ∧ i ≤ primorial p + 1 ∧ p ∣ a i := by
  by_contra! miss
  let B := primorial p
  have hb : 2 ≤ B := (show 2 ≤ primorial 2 by decide).trans (primorial_mono hp.two_le)
  have hc := Finset.card_le_card_of_injOn (s:=Icc 1 (B+1)) (t:=Icc 1 B) a (by
    intro i hi
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    apply mem_Icc.mpr
    refine ⟨positive h lo, ?_⟩
    by_cases h3 : 3 ≤ i
    · exact bounded h hp h3 (fun j hj hji => miss j hj (by omega))
    · interval_cases i <;> simp [h.1,h.2.1] <;> omega)
    ((inj h).mono (by intro i hi; exact (mem_Icc.mp hi).1))
  simp at hc


private theorem rad_pos (x : ℕ) : 0 < rad x :=
  prod_pos fun _ hq => (Nat.prime_of_mem_primeFactors hq).pos

private theorem rad_dvd_iff {x y : ℕ} : rad x ∣ rad y ↔ x.primeFactors ⊆ y.primeFactors := by
  exact (Nat.prod_primeFactors_dvd_iff (rad_pos y).ne').trans (by rw [radFactors])

private theorem rad_le_primorial (x : ℕ) (hx : 0 < x) : rad x ∣ primorial x := by
  apply (Nat.prod_primeFactors_dvd_iff (primorial_ne_zero x)).mpr
  rw [primeFactors_primorial]
  exact fun q hq => Nat.mem_primesLE.mpr ⟨Nat.le_of_dvd hx (Nat.dvd_of_mem_primeFactors hq),
    Nat.prime_of_mem_primeFactors hq⟩

/-- Beyond each starting index a consecutive triple contains every prime factor of x. -/
theorem late_triple {a : ℕ → ℕ} (h : IsA374379 a) (x N : ℕ) (hx : 0 < x) :
    ∃ i, 3 ≤ i ∧ N ≤ i ∧ rad x ∣ rad (a (i-2)*a (i-1)*a i) := by
  let M := (Finset.range (N+3)).sup a
  obtain ⟨p,hpB,hp⟩ := Nat.exists_infinite_primes (max x M + 1)
  obtain ⟨i,hi,_,hpi⟩ := first_factor_bound h hp
  have ipa := Nat.le_of_dvd (positive h hi) hpi
  have large : N+3 ≤ i := by
    by_contra! hsmall
    have := Finset.le_sup (f:=a) (Finset.mem_range.mpr hsmall)
    change a i ≤ M at this
    omega
  have h3 : 3 ≤ i := by omega
  obtain ⟨t,htt⟩ := triple h h3
  have H := Nat.mul_pos (Nat.mul_pos (positive h (show 1 ≤ i-2 by omega))
    (positive h (show 1 ≤ i-1 by omega))) (positive h hi)
  have pm : p ∈ (a (i-2)*a (i-1)*a i).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_right hpi _,H.ne'⟩
  have pt := Nat.le_of_mem_primesLE (htt ▸ pm)
  refine ⟨i,h3,by omega,rad_dvd_iff.mpr ?_⟩
  rw [htt]
  intro q hq
  have qx := Nat.le_of_dvd hx (Nat.dvd_of_mem_primeFactors hq)
  exact Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_of_mem_primeFactors hq⟩

/-- Numbers with the same squarefree kernel occur from smallest to largest, without skips. -/
theorem earlier_in_radical_class {a : ℕ → ℕ} (h : IsA374379 a) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 0 < m) (hmn : m < a n) (hr : rad m = rad (a n)) :
    ∃ j, 1 ≤ j ∧ j < n ∧ a j = m := by
  by_cases hn3 : 3 ≤ n
  · by_contra! miss
    let v := a (n-2) * a (n-1)
    have hv : 0 < v := Nat.mul_pos (positive h (by omega)) (positive h (by omega))
    have same := (radFactors m).symm.trans ((congrArg Nat.primeFactors hr).trans (radFactors (a n)))
    have eq : rad (v*m) = rad (v*a n) := by
      simp only [rad,Nat.primeFactors_mul hv.ne' hm.ne',Nat.primeFactors_mul hv.ne' (positive h hn).ne',same]
    obtain ⟨_,_,hd,t,ht⟩ := (h.2.2 n hn3).1
    have := (h.2.2 n hn3).2 (show m ∈ _ from ⟨hm,miss,hr ▸ hd,t,eq.trans ht⟩)
    omega
  · interval_cases n
    · simp [h.1] at hmn; omega
    · rw [h.2.1] at hmn
      exact ⟨1,by decide,by decide, h.1.trans (by omega)⟩

private theorem cover (H : H1) {a : ℕ → ℕ} (h : IsA374379 a) {m : ℕ} (hm : 0 < m) :
    ∃ n, 1 ≤ n ∧ a n = m := by
  by_cases he : m = 1
  · exact ⟨1,by decide,h.1.trans he.symm⟩
  by_contra! miss
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
  have hpr : p ∣ rad m := Nat.dvd_of_mem_primeFactors ((radFactors _).symm ▸
    Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩)
  have hs : 1 < rad m := hp.one_lt.trans_le (Nat.le_of_dvd (rad_pos m) hpr)
  have sf := (squarefree_primorial m).squarefree_of_dvd (rad_le_primorial m hm)
  have inj' : Function.Injective (fun i : ℕ => a (i+1)) := by
    intro i j hij
    have : i+1 = j+1 := inj h (show 1 ≤ i+1 by omega) (show 1 ≤ j+1 by omega) hij
    omega
  have htend : Filter.Tendsto (fun i : ℕ => a (i+1)) Filter.atTop Filter.atTop := by
    simpa only [← Nat.cofinite_eq_atTop] using inj'.tendsto_cofinite
  obtain ⟨N,hN⟩ := Filter.tendsto_atTop_atTop.mp htend (m+1)
  obtain ⟨i,hi,hNi,htri⟩ := late_triple h m (N+1) hm
  obtain ⟨j,hij,hj,t,ht⟩ := H a h _ hs sf i hi htri
  have close : a j ≤ m := by
    apply (h.2.2 j (by omega)).2
    refine ⟨hm,fun k hk _ => miss k hk,hj,t,?_⟩
    have hv : 0 < a (j-2)*a (j-1) := Nat.mul_pos (positive h (by omega)) (positive h (by omega))
    convert ht using 1
    apply congrArg (fun S : Finset ℕ => ∏ q ∈ S, q)
    rw [Nat.primeFactors_mul hv.ne' hm.ne', Nat.primeFactors_mul hv.ne' (rad_pos m).ne', radFactors]
  have hl := hN (j-1) (by omega)
  rw [show j-1+1=j by omega] at hl
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374379.main := by
  intro HR HL a h
  refine ⟨⟨inj h,fun _ hm => cover HR h hm⟩,?_⟩
  intro i j hi hij hpi hpj
  by_contra! hle
  have hlt : a j < a i := lt_of_le_of_ne hle (fresh h hi hij).symm
  have hi3 : 3 ≤ i := by
    by_contra! hi'
    have lo := hpj.two_le
    interval_cases i <;> simp only [h.1,h.2.1] at hlt <;> omega
  obtain ⟨t,ht⟩ := triple h hi3
  let v := a (i-2)*a (i-1)
  have hv : 0 < v := Nat.mul_pos (positive h (by omega)) (positive h (by omega))
  change (v*a i).primeFactors = Nat.primesLE t at ht
  rw [Nat.primeFactors_mul hv.ne' hpi.ne_zero] at ht
  have htq := Nat.le_of_mem_primesLE (ht ▸ mem_union_right _ (hpi.primeFactors ▸ mem_singleton_self _))
  have hpr := Nat.mem_primesLE.mpr (show a j ≤ t ∧ (a j).Prime from ⟨by omega,hpj⟩)
  rw [←ht,mem_union,hpi.primeFactors,mem_singleton] at hpr
  have hd : a j ∣ v := Nat.dvd_of_mem_primeFactors (hpr.resolve_right hlt.ne)
  obtain ⟨k,hk,hki,hkr⟩ := HL a h i hi3 hpi (a j) hpj hlt hd
  have hdata : a j ≤ a k := Nat.le_of_dvd (positive h hk)
    (hkr ▸ Nat.prod_primeFactors_dvd (a k))
  rcases hdata.eq_or_lt with he | lt
  · exact fresh h hk (by omega : k < j) he.symm
  · have hrad : rad (a j) = a j := by simp [rad,hpj.primeFactors]
    obtain ⟨l,hl,hlk,he⟩ := earlier_in_radical_class h hk hpj.pos lt (hrad.trans hkr.symm)
    exact fresh h hl (by omega : l < j) he

end

end OMA.R_oeis_a374379_R2
