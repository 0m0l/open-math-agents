import FormalConjectures.ErdosProblems.«461»

/-!
# Reduction of Erdős Problem 461 by height (`R2`)

The target `erdos_461` asks for a uniform positive constant in `f n t ≫ t`.  This reduction proves the
**subquadratic range** `n ^ 100 ≤ t ^ 199` (i.e. `n ≤ t ^ (199/100)`) outright and leaves the two adjacent
higher ranges as the hypotheses `H1` and `H2`: `H1` is the high band `t ^ 199 < n ^ 100 ≤ t ^ 200`
(i.e. `t ^ (199/100) < n ≤ t ^ 2`), and `H2` is the **superquadratic tail** `t ^ 200 < n ^ 100` (i.e.
`n > t ^ 2`).  The result is strictly weaker than the target (the target immediately implies `H1 ∧ H2`,
while `H1 ∧ H2` say nothing about the subquadratic and small-`t` ranges), and it is a real shrinking of the
open core: the earlier reduction `R1.H1.R1` split at `n ≤ t ^ 2`, the power
layers `t ^ (q-1) ≤ n ≤ t ^ q` (`q ≥ 3`) and an arbitrary-height tail, and the compiled low-height
result only reached `n ≤ t ^ (3/2)` (`f ≥ t/8`).

Proof of the subquadratic range.  Let `W = Icc (n+1) (n+t)`, `s_t = smoothComponent t`, and
`S = {m ∈ W : s_t(m) = m}` (the `t`-smooth members of the window), `B = t - |S|`.

* `|S| ≤ f n t`: on `S` the map `s_t` is the identity, so the image of `S` has `|S|` elements.
* `t ^ B * ∏_{m ∈ W} s_t(m) ≤ (n+t) ^ t`: off `S` the rough part `m / s_t(m)` is a nonempty product
  of primes `≥ t`, hence `t * s_t(m) ≤ m`; on `S`, `s_t(m) = m ≤ n + t`; there are exactly `t` positions.
* `(t-1)! ≤ ∏_{m ∈ W} s_t(m)`: comparing `p`-adic valuations,
  `Σ_{m ∈ W} v_p(s_t(m)) = Σ_{k ≥ 1} #{m ∈ W : p^k ∣ m} ≥ Σ_{k ≥ 1} ⌊t/p^k⌋
  ≥ Σ_{k ≥ 1} ⌊(t-1)/p^k⌋ = v_p((t-1)!)` for `p < t`, and both sides are `0` for `p ≥ t`.
* Stirling's lower bound for `log (t-1)!` and `log (n+t) ≤ log 2 + (199/100) log t` (from `n^100 ≤ t^199`)
  turn the last two displays into `B ≤ (999/1000) t` for all sufficiently large `t`.

Hence `f n t ≥ |S| = t - B ≥ t/1000` throughout the subquadratic range, and only the high band `H1`
and the superquadratic tail `H2` remain (the target follows from `H1 ∧ H2` by `main` below).
-/

namespace OMA.R_Erdos461_erdos_461_R2

open Filter Erdos461
open Finset

/- ### Counting multiples in a window of consecutive integers -/

/-- In any `t` consecutive integers there are at least `t / d` multiples of `d`. -/
theorem card_multiples_ge (d t n : ℕ) (hd : 0 < d) :
    t / d ≤ ((Finset.Icc (n + 1) (n + t)).filter (fun m => d ∣ m)).card := by
  set S : Finset ℕ := Finset.Icc (n + 1) (n + t) with hS
  have hinj : Set.InjOn (fun i : ℕ => d * (n / d + 1 + i)) ↑(Finset.range (t / d)) := by
    intro i _ j _ hij
    simp only at hij
    have h : n / d + 1 + i = n / d + 1 + j := Nat.eq_of_mul_eq_mul_left hd hij
    omega
  have hsub : (Finset.range (t / d)).image (fun i => d * (n / d + 1 + i))
      ⊆ S.filter (fun m => d ∣ m) := by
    intro m hm
    simp only [Finset.mem_image, Finset.mem_range] at hm
    obtain ⟨i, hi, rfl⟩ := hm
    rw [Finset.mem_filter, hS, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have heq : d * (n / d + 1 + i) = n / d * d + d + d * i := by ring
      rw [heq]
      exact Nat.lt_of_lt_of_le (Nat.lt_div_mul_add hd) (Nat.le_add_right _ _)
    · have h1 : i + 1 ≤ t / d := hi
      have h2 : d * (n / d + 1 + i) = d * (n / d) + d * (i + 1) := by ring
      rw [h2]
      have h3 : d * (i + 1) ≤ d * (t / d) := Nat.mul_le_mul_left d h1
      have h4 : d * (t / d) ≤ t := by
        rw [Nat.mul_comm]; exact Nat.div_mul_le_self t d
      have h5 : d * (n / d) ≤ n := by
        rw [Nat.mul_comm]; exact Nat.div_mul_le_self n d
      exact Nat.add_le_add h5 (Nat.le_trans h3 h4)
    · exact dvd_mul_right d _
  calc t / d = ((Finset.range (t / d)).image (fun i => d * (n / d + 1 + i))).card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    _ ≤ (S.filter (fun m => d ∣ m)).card := Finset.card_le_card hsub

/- ### Prime lists and factorizations -/

/-- A list all of whose members are prime has a nonzero product. -/
theorem prod_pos_of_forall_prime : ∀ (l : List ℕ), (∀ x ∈ l, x.Prime) → 0 < l.prod
  | [], _ => by simp
  | a :: t, h => by
    rw [List.prod_cons]
    exact Nat.mul_pos (h a List.mem_cons_self).pos
      (prod_pos_of_forall_prime t fun x hx => h x (List.mem_cons_of_mem a hx))

/-- The multiplicity of a prime in a product of primes is its number of occurrences. -/
theorem factorization_prod_primes : ∀ (l : List ℕ), (∀ x ∈ l, x.Prime) → ∀ (p : ℕ), p.Prime →
    (l.prod).factorization p = l.count p
  | [], _, p, _ => by simp [Nat.factorization_one]
  | a :: t, h, p, hp => by
    have ha : a.Prime := h a List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => h x (List.mem_cons_of_mem a hx)
    have ht0 : t.prod ≠ 0 := (prod_pos_of_forall_prime t ht).ne'
    rw [List.prod_cons, Nat.factorization_mul ha.ne_zero ht0, Finsupp.coe_add, Pi.add_apply,
      factorization_prod_primes t ht p hp, Nat.Prime.factorization ha, List.count_cons,
      Finsupp.single_apply]
    by_cases hpa : p = a
    · have hba : (a == p) = true := by simp [hpa]
      rw [if_pos hpa.symm, if_pos hba, Nat.add_comm]
    · have hba : ¬ (a == p) = true := by
        simp only [beq_iff_eq]
        intro h'
        exact hpa h'.symm
      rw [if_neg (fun h : a = p => hpa h.symm), if_neg hba]
      simp

/-- The number of occurrences of `a` in a filtered list: filtering is inert on `a` when the
predicate holds at `a`, and kills all occurrences of `a` otherwise. -/
theorem count_filter_eq (l : List ℕ) (q : ℕ → Prop) [DecidablePred q] (a : ℕ) :
    (l.filter q).count a = if q a then l.count a else 0 := by
  induction l with
  | nil => simp
  | cons b t ih =>
    rw [List.filter_cons]
    simp only [decide_eq_true_eq]
    by_cases hb : q b <;> by_cases ha : q a
    · rw [if_pos hb, if_pos ha, List.count_cons, List.count_cons, ih, if_pos ha]
    · rw [if_pos hb, if_neg ha, List.count_cons, ih, if_neg ha]
      have hba : ¬ (b == a) = true := by
        simp only [beq_iff_eq]
        intro h'
        exact ha (h' ▸ hb)
      simp [hba]
    · have hba : ¬ (b == a) = true := by
        simp only [beq_iff_eq]
        intro h'
        exact hb (h' ▸ ha)
      rw [if_neg hb, if_pos ha, List.count_cons, ih, if_pos ha]
      simp [hba]
    · rw [if_neg hb, if_neg ha, ih, if_neg ha]

/- ### The `p`-adic valuation of a smooth component -/

/-- The `p`-adic valuation of the `t`-smooth component of `m`: precisely the primes below `t`
contribute. -/
theorem smoothComponent_factorization {t m p : ℕ} (hp : p.Prime) :
    (smoothComponent t m).factorization p = if p < t then m.factorization p else 0 := by
  rw [smoothComponent,
    factorization_prod_primes _
      (fun x hx => Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hx)) p hp,
    count_filter_eq, Nat.primeFactorsList_count_eq]

/- ### Factorial divisibility -/

/-- For `t > 0`, `Nat.factorial (t - 1)` divides the product of the `t`-smooth components of any
`t` consecutive integers. -/
theorem factorial_dvd_prod_smoothComponent (t n : ℕ) (ht : 0 < t) :
    Nat.factorial (t - 1) ∣ ∏ m ∈ Finset.Icc (n + 1) (n + t), smoothComponent t m := by
  set S : Finset ℕ := Finset.Icc (n + 1) (n + t) with hS
  set b : ℕ := n + t + 1 with hbdef
  have hsmooth : ∀ m ∈ S, smoothComponent t m ≠ 0 := fun m _ =>
    (prod_pos_of_forall_prime _ fun x hx =>
      Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hx)).ne'
  have hprod : (∏ m ∈ S, smoothComponent t m) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    exact hsmooth
  refine (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) hprod).1 ?_
  intro p
  by_cases hpt : p < t
  · by_cases hp : p.Prime
    · -- the interesting case: `p` is a prime below `t`
      have hbpos : 0 < b := by omega
      have hblog : Nat.log p (t - 1) < b := by
        rcases eq_or_ne (t - 1) 0 with h | h
        · rw [h, Nat.log_zero_right]
          omega
        · have h' : Nat.log p (t - 1) < t - 1 := Nat.log_lt_self p h
          omega
      -- the valuation of the factorial
      have hLHS : (Nat.factorial (t - 1)).factorization p = ∑ i ∈ Finset.Ico 1 b, (t - 1) / p ^ i :=
        Nat.factorization_factorial hp hblog
      -- the valuation of a single smooth component, as a count of powers dividing `m`
      have hsingle : ∀ m ∈ S,
          (smoothComponent t m).factorization p
            = ((Finset.Ico 1 b).filter (fun i => p ^ i ∣ m)).card := by
        intro m hm
        rw [smoothComponent_factorization hp, if_pos hpt]
        rw [hS, Finset.mem_Icc] at hm
        refine Nat.factorization_eq_card_pow_dvd_of_lt hp (by omega) ?_
        rw [hbdef]
        calc m ≤ n + t := hm.2
          _ < n + t + 1 := by omega
          _ < p ^ (n + t + 1) := Nat.lt_pow_self hp.one_lt
      -- rewrite counts as sums of indicators, then swap the order of summation
      have hind : ∀ m : ℕ,
          ((Finset.Ico 1 b).filter (fun i => p ^ i ∣ m)).card
            = ∑ i ∈ Finset.Ico 1 b, if p ^ i ∣ m then 1 else 0 := by
        intro m
        rw [Finset.card_filter]
      have hind' : ∀ i : ℕ,
          (S.filter (fun m => p ^ i ∣ m)).card
            = ∑ m ∈ S, if p ^ i ∣ m then 1 else 0 := by
        intro i
        rw [Finset.card_filter]
      have hRHS : (∏ m ∈ S, smoothComponent t m).factorization p
          = ∑ i ∈ Finset.Ico 1 b, (S.filter (fun m => p ^ i ∣ m)).card := by
        rw [Nat.factorization_prod_apply hsmooth]
        calc ∑ m ∈ S, (smoothComponent t m).factorization p
            = ∑ m ∈ S, ((Finset.Ico 1 b).filter (fun i => p ^ i ∣ m)).card :=
              Finset.sum_congr rfl hsingle
          _ = ∑ m ∈ S, ∑ i ∈ Finset.Ico 1 b, if p ^ i ∣ m then 1 else 0 := by
              exact Finset.sum_congr rfl fun m _ => hind m
          _ = ∑ i ∈ Finset.Ico 1 b, ∑ m ∈ S, if p ^ i ∣ m then 1 else 0 :=
              Finset.sum_comm
          _ = ∑ i ∈ Finset.Ico 1 b, (S.filter (fun m => p ^ i ∣ m)).card := by
              exact Finset.sum_congr rfl fun i _ => (hind' i).symm
      calc (Nat.factorial (t - 1)).factorization p
          = ∑ i ∈ Finset.Ico 1 b, (t - 1) / p ^ i := hLHS
        _ ≤ ∑ i ∈ Finset.Ico 1 b, (S.filter (fun m => p ^ i ∣ m)).card := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hpi : 0 < p ^ i := pow_pos hp.pos i
            calc (t - 1) / p ^ i ≤ t / p ^ i := by
                  exact Nat.div_le_div_right (by omega)
              _ ≤ ((Finset.Icc (n + 1) (n + t)).filter (fun m => p ^ i ∣ m)).card :=
                  card_multiples_ge (p ^ i) t n hpi
        _ = (∏ m ∈ S, smoothComponent t m).factorization p := hRHS.symm
    · -- non-primes are invisible to factorizations
      have hzero : (Nat.factorial (t - 1)).factorization p = 0 :=
        (Nat.factorization_eq_zero_iff _ _).2 (Or.inl hp)
      rw [hzero]
      exact Nat.zero_le _
  · -- primes above `t - 1` do not occur in `Nat.factorial (t - 1)`
    have hzero : (Nat.factorial (t - 1)).factorization p = 0 :=
      Nat.factorization_factorial_eq_zero_of_lt (by omega)
    rw [hzero]
    exact Nat.zero_le _


open Finset
open Erdos461

/-- The `t`-rough part of `n` (the product of its prime factors `≥ t`, with multiplicity) splits
`n` into smooth and rough factors. -/
lemma smoothComponent_mul_roughPart {t n : ℕ} (hn : n ≠ 0) :
    smoothComponent t n * (n.primeFactorsList.filter fun p => ¬ p < t).prod = n := by
  have h := List.prod_map_filter_mul_prod_map_filter_not (M := ℕ) (p := fun p : ℕ => p < t)
    (f := id) (l := n.primeFactorsList)
  simpa [smoothComponent, Nat.prod_primeFactorsList hn] using h

/-- **Lemma 1.** The window elements fixed by the smooth component inject into the set of distinct
values of `s_t` on the window, hence their count is at most `f n t`. -/
theorem card_smooth_eq_le_f (n t : ℕ) :
    ((Finset.Icc (n + 1) (n + t)).filter (fun m => smoothComponent t m = m)).card ≤ f n t := by
  classical
  set W : Finset ℕ := Finset.Icc (n + 1) (n + t) with hW
  set S : Finset ℕ := W.filter (fun m => smoothComponent t m = m) with hS
  -- on `S` the smooth component is the identity, so `S` is its own image
  have himg : S.image (smoothComponent t) = S := by
    ext m
    constructor
    · intro hm
      obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hm
      have haS' : a ∈ W.filter (fun m => smoothComponent t m = m) := by rwa [hS] at haS
      obtain ⟨haW, hfix⟩ := Finset.mem_filter.mp haS'
      rw [hfix]
      exact Finset.mem_filter.mpr ⟨haW, hfix⟩
    · intro hmS
      have hmS' : m ∈ W.filter (fun m => smoothComponent t m = m) := by rwa [hS] at hmS
      obtain ⟨hmW, hfix⟩ := Finset.mem_filter.mp hmS'
      exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hmW, hfix⟩, hfix⟩
  have hsub : S.image (smoothComponent t) ⊆ W.image (smoothComponent t) := by
    refine Finset.image_subset_image ?_
    rw [hS]
    exact Finset.filter_subset _ _
  calc S.card = (S.image (smoothComponent t)).card := by rw [himg]
    _ ≤ (W.image (smoothComponent t)).card := Finset.card_le_card hsub
    _ = f n t := by rw [hW]; rfl

/-- **Lemma 2 (window product bound).** With `B` the number of window elements moved by `s_t`,
`t ^ B * ∏_{m ∈ (n, n+t]} s_t(m) ≤ (n+t)^t`. -/
theorem pow_card_mul_prod_le (t n : ℕ) (hm : 0 < t) :
    (t : ℕ) ^ ((Finset.Icc (n + 1) (n + t)).filter (fun m => smoothComponent t m ≠ m)).card *
      (∏ m ∈ Finset.Icc (n + 1) (n + t), smoothComponent t m) ≤ (n + t) ^ t := by
  classical
  set W : Finset ℕ := Finset.Icc (n + 1) (n + t) with hW
  set S : Finset ℕ := W.filter (fun m => smoothComponent t m = m) with hS
  set C : Finset ℕ := W.filter (fun m => smoothComponent t m ≠ m) with hC
  have hcardW : W.card = t := by
    rw [hW, Nat.card_Icc]
    omega
  have hcardSC : S.card + C.card = t := by
    have h := Finset.card_filter_add_card_filter_not (s := W)
      (p := fun m => smoothComponent t m = m)
    rw [hcardW] at h
    simpa only [hS, hC, ne_eq] using h
  -- `W` splits into fixed and moved elements
  have hsplit : (∏ m ∈ W, smoothComponent t m)
      = (∏ m ∈ S, smoothComponent t m) * (∏ m ∈ C, smoothComponent t m) := by
    have h := Finset.prod_filter_mul_prod_filter_not (s := W)
      (p := fun m => smoothComponent t m = m) (f := fun m => smoothComponent t m)
    simpa only [hS, hC, ne_eq] using h.symm
  -- fixed elements: `s_t(m) = m ≤ n+t`
  have hS_le : (∏ m ∈ S, smoothComponent t m) ≤ (n + t) ^ S.card := by
    refine Finset.prod_le_pow_card (s := S) (f := fun m => smoothComponent t m)
      (n := n + t) ?_
    intro m hmS
    have hmS' : m ∈ W.filter (fun m => smoothComponent t m = m) := by rwa [hS] at hmS
    obtain ⟨hmW, hfix⟩ := Finset.mem_filter.mp hmS'
    rw [hfix]
    exact (Finset.mem_Icc.mp hmW).2
  -- moved elements: `t * s_t(m) ≤ m`
  have hkey : ∀ m ∈ C, t * smoothComponent t m ≤ m := by
    intro m hmC
    have hmC' : m ∈ W.filter (fun m => smoothComponent t m ≠ m) := by rwa [hC] at hmC
    obtain ⟨hmW, hne⟩ := Finset.mem_filter.mp hmC'
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hmW).1; omega
    have hm0 : m ≠ 0 := by omega
    have hid : smoothComponent t m * (m.primeFactorsList.filter fun p => ¬ p < t).prod = m :=
      smoothComponent_mul_roughPart hm0
    -- the rough part is nonempty, else `s_t(m) = m`
    have hbne : m.primeFactorsList.filter (fun p => ¬ p < t) ≠ [] := by
      intro hnil
      apply hne
      have h1 : (m.primeFactorsList.filter fun p => ¬ p < t).prod = 1 := by
        rw [hnil]
        rfl
      rw [h1, Nat.mul_one] at hid
      exact hid
    -- every rough prime factor is at least `1` ...
    have hb1 : ∀ p ∈ m.primeFactorsList.filter (fun p => ¬ p < t), 1 ≤ p := by
      intro p hp
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hp)
      have := hpprime.two_le
      omega
    -- ... and one of them is `≥ t`, so the whole rough part is `≥ t`
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hbne
    have htp : t ≤ p := by
      have h : ¬ p < t := by simpa using (List.mem_filter.mp hp).2
      omega
    have hple : p ≤ (m.primeFactorsList.filter fun p => ¬ p < t).prod := List.single_le_prod hb1 p hp
    have htle : t ≤ (m.primeFactorsList.filter fun p => ¬ p < t).prod := le_trans htp hple
    calc t * smoothComponent t m = smoothComponent t m * t := Nat.mul_comm _ _
      _ ≤ smoothComponent t m * (m.primeFactorsList.filter fun p => ¬ p < t).prod :=
        Nat.mul_le_mul_left _ htle
      _ = m := hid
  have hC_le : t ^ C.card * (∏ m ∈ C, smoothComponent t m) ≤ (n + t) ^ C.card := by
    have hdist : (∏ m ∈ C, (t * smoothComponent t m))
        = t ^ C.card * (∏ m ∈ C, smoothComponent t m) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [← hdist]
    calc (∏ m ∈ C, (t * smoothComponent t m)) ≤ ∏ m ∈ C, m :=
          Finset.prod_le_prod' (fun m hmC => hkey m hmC)
      _ ≤ (n + t) ^ C.card := by
          refine Finset.prod_le_pow_card (s := C) (f := fun m => m) (n := n + t) ?_
          intro m hmC
          have hmC' : m ∈ W.filter (fun m => smoothComponent t m ≠ m) := by rwa [hC] at hmC
          exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmC').1).2
  have hmain : t ^ C.card * (∏ m ∈ W, smoothComponent t m) ≤ (n + t) ^ t := by
    rw [hsplit]
    calc t ^ C.card * ((∏ m ∈ S, smoothComponent t m) * (∏ m ∈ C, smoothComponent t m))
        = (∏ m ∈ S, smoothComponent t m) * (t ^ C.card * (∏ m ∈ C, smoothComponent t m)) := by
          ring
      _ ≤ (n + t) ^ S.card * (n + t) ^ C.card := Nat.mul_le_mul hS_le hC_le
      _ = (n + t) ^ (S.card + C.card) := (pow_add _ _ _).symm
      _ = (n + t) ^ t := by rw [hcardSC]
  exact hmain

theorem B_le_eventually :
    ∀ᶠ (t : ℕ) in Filter.atTop, ∀ (n B : ℕ), n ^ 100 ≤ t ^ 199 →
      (t : ℝ) ^ B * (Nat.factorial (t - 1) : ℝ) ≤ ((n : ℝ) + t) ^ t →
      (B : ℝ) ≤ (999 / 1000) * t := by
  -- eventually `log t ≥ 1000`, and eventually `t ≥ 2`.
  have hlog : ∀ᶠ (t : ℕ) in Filter.atTop, (1000 : ℝ) ≤ Real.log (t : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1000 : ℝ))
  have ht2 : ∀ᶠ (t : ℕ) in Filter.atTop, 2 ≤ t := eventually_ge_atTop 2
  filter_upwards [hlog, ht2] with t hlogt ht2
  intro n B hn hineq
  have ht0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht2' : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have hlogt' : (0 : ℝ) ≤ Real.log (t : ℝ) := by linarith
  have hfact_pos : (0 : ℝ) < (Nat.factorial (t - 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (t - 1)
  -- Step 1: `log (n + t) ≤ log 2 + (199/100) * log t`.
  have hlognt : Real.log ((n : ℝ) + (t : ℝ)) ≤ Real.log 2 + (199 / 100) * Real.log (t : ℝ) := by
    rcases eq_or_ne n 0 with hn0 | hn0
    · rw [hn0, Nat.cast_zero, zero_add]
      nlinarith [hlogt, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    · have hn1 : (0 : ℝ) < (n : ℝ) := by
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        exact_mod_cast hnpos
      -- `n^100 ≤ t^199` implies `log n ≤ (199/100) log t`.
      have hcast : (n : ℝ) ^ 100 ≤ (t : ℝ) ^ 199 := by exact_mod_cast hn
      have h1 : Real.log ((n : ℝ) ^ 100) ≤ Real.log ((t : ℝ) ^ 199) :=
        Real.log_le_log (by positivity) hcast
      rw [Real.log_pow, Real.log_pow] at h1
      have hn_log : Real.log (n : ℝ) ≤ (199 / 100) * Real.log (t : ℝ) := by
        norm_num at h1
        linarith
      rcases le_or_gt (n : ℝ) (t : ℝ) with hle | hlt
      · have h2 : Real.log ((n : ℝ) + (t : ℝ)) ≤ Real.log (2 * (t : ℝ)) :=
          Real.log_le_log (by positivity) (by linarith)
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt ht0)] at h2
        nlinarith
      · have h2 : Real.log ((n : ℝ) + (t : ℝ)) ≤ Real.log (2 * (n : ℝ)) :=
          Real.log_le_log (by positivity) (by linarith)
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hn1)] at h2
        nlinarith
  -- Step 2: take logarithms of the hypothesis.
  have hlogineq :
      (B : ℝ) * Real.log (t : ℝ) + Real.log (Nat.factorial (t - 1) : ℝ)
        ≤ (t : ℝ) * Real.log ((n : ℝ) + (t : ℝ)) := by
    have hpos1 : (0 : ℝ) < (t : ℝ) ^ B * (Nat.factorial (t - 1) : ℝ) := by
      have hb : (0 : ℝ) < (t : ℝ) ^ B := pow_pos ht0 B
      positivity
    have hpos2 : (0 : ℝ) < ((n : ℝ) + (t : ℝ)) ^ t := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have : (0 : ℝ) < (n : ℝ) + (t : ℝ) := by linarith
      positivity
    have h := Real.log_le_log hpos1 hineq
    rw [Real.log_mul (ne_of_gt (pow_pos ht0 B)) (ne_of_gt hfact_pos), Real.log_pow, Real.log_pow]
      at h
    simpa only [Nat.cast_ofNat] using h
  -- Step 3: Stirling's lower bound for `log (t-1)!`.
  have hstirl :
      ((t : ℝ) - 1) * Real.log ((t : ℝ) - 1) - ((t : ℝ) - 1)
        ≤ Real.log (Nat.factorial (t - 1) : ℝ) := by
    have hne : t - 1 ≠ 0 := by omega
    have h := Stirling.le_log_factorial_stirling hne
    have hx : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ t)]
      norm_num
    rw [hx] at h
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (t : ℝ) - 1 by linarith),
      Real.log_nonneg (show (1 : ℝ) ≤ 2 * Real.pi by nlinarith [Real.pi_gt_three])]
  have hstep1 :
      (B : ℝ) * Real.log (t : ℝ) + (((t : ℝ) - 1) * Real.log ((t : ℝ) - 1) - ((t : ℝ) - 1))
        ≤ (t : ℝ) * (Real.log 2 + (199 / 100) * Real.log (t : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlognt (le_of_lt ht0)
    linarith
  -- Step 4: `log (t-1) ≥ log t - log 2`.
  have hlogsub : Real.log (t : ℝ) - Real.log 2 ≤ Real.log ((t : ℝ) - 1) := by
    have h2 : Real.log ((t : ℝ) / 2) ≤ Real.log ((t : ℝ) - 1) :=
      Real.log_le_log (by positivity) (by linarith)
    rwa [Real.log_div (ne_of_gt ht0) (by norm_num : (2 : ℝ) ≠ 0)] at h2
  have hmul2 : ((t : ℝ) - 1) * (Real.log (t : ℝ) - Real.log 2)
      ≤ ((t : ℝ) - 1) * Real.log ((t : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left hlogsub (by linarith)
  -- Step 5: the numerical core.
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hLle : Real.log (t : ℝ) ≤ (t : ℝ) := by
    have h := Real.log_le_sub_one_of_pos ht0
    linarith
  have hkey : (B : ℝ) * Real.log (t : ℝ) ≤ (999 / 1000) * (t : ℝ) * Real.log (t : ℝ) := by
    nlinarith [hstep1, hmul2, hlog2le, hLle, hlogt, ht2']
  have hLpos : (0 : ℝ) < Real.log (t : ℝ) := by linarith
  exact le_of_mul_le_mul_right hkey hLpos


/-- Divisibility gives the required product lower bound. -/
theorem factorial_le_prod (t n : ℕ) (ht : 0 < t) :
    Nat.factorial (t - 1) ≤ ∏ m ∈ Finset.Icc (n + 1) (n + t), smoothComponent t m := by
  refine Nat.le_of_dvd (Finset.prod_pos (fun m _ => ?_))
    (factorial_dvd_prod_smoothComponent t n ht)
  exact prod_pos_of_forall_prime _ fun x hx =>
    Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_filter hx)

/-- Positivity of `f` on nonempty windows. -/
theorem f_pos (n t : ℕ) (ht : 0 < t) : 0 < f n t := by
  unfold f
  apply Finset.card_pos.mpr
  exact (Finset.nonempty_Icc.mpr (by omega : n + 1 ≤ n + t)).image _

/-- The subquadratic range: `f n t ≥ t/1000` for all large `t` and all `n^100 ≤ t^199`. -/
theorem subquadratic_linear :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, n ^ 100 ≤ t ^ 199 →
      c * (t : ℝ) ≤ (f n t : ℝ) := by
  refine ⟨1 / 1000, by norm_num, B_le_eventually.mono fun t ht n hn => ?_⟩
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · subst ht0
    simp [f_zero]
  have hcardW : (Finset.Icc (n + 1) (n + t)).card = t := by simp
  set S := (Finset.Icc (n + 1) (n + t)).filter (fun m => smoothComponent t m = m) with hS
  set B := (Finset.Icc (n + 1) (n + t)).filter (fun m => smoothComponent t m ≠ m) with hB
  have hpart : S.card + B.card = t := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc (n + 1) (n + t))
      (p := fun m => smoothComponent t m = m)
    simpa [hS, hB, hcardW] using h
  have hineq1 : t ^ B.card * (∏ m ∈ Finset.Icc (n + 1) (n + t), smoothComponent t m)
      ≤ (n + t) ^ t := by
    rw [hB]; exact pow_card_mul_prod_le t n htpos
  have hineq2 : Nat.factorial (t - 1) ≤ ∏ m ∈ Finset.Icc (n + 1) (n + t), smoothComponent t m :=
    factorial_le_prod t n htpos
  have hineq : (t : ℝ) ^ B.card * (Nat.factorial (t - 1) : ℝ) ≤ ((n : ℝ) + t) ^ t := by
    have h1 : t ^ B.card * Nat.factorial (t - 1) ≤ (n + t) ^ t :=
      le_trans (Nat.mul_le_mul_left _ hineq2) hineq1
    exact_mod_cast h1
  have hBbound : (B.card : ℝ) ≤ (999 / 1000) * t := ht n B.card hn hineq
  have hSle : (S.card : ℝ) ≤ (f n t : ℝ) := by
    have h := card_smooth_eq_le_f n t
    rw [hS]; exact_mod_cast h
  have hSB : (S.card : ℝ) = (t : ℝ) - B.card := by
    have h : (S.card : ℝ) + B.card = t := by exact_mod_cast hpart
    linarith
  have : (1 / 1000 : ℝ) * (t : ℝ) ≤ (S.card : ℝ) := by
    rw [hSB]; linarith
  linarith

/-- Open hypothesis 1: the quadratic high band `t ^ 199 < n ^ 100 ≤ t ^ 200` (i.e. `t ^ (199/100) < n ≤ t ^ 2`). -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, t ^ 199 < n ^ 100 → n ^ 100 ≤ t ^ 200 →
    c * (t : ℝ) ≤ (f n t : ℝ)

/-- Open hypothesis 2: the superquadratic range `t ^ 200 < n ^ 100` (i.e. `n > t ^ (200/100) = t ^ 2`). -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, t ^ 200 < n ^ 100 →
    c * (t : ℝ) ≤ (f n t : ℝ)

/-- `H1` is a consequence of the exact target (restrict it in `n` and `t`), so it is not stronger. -/
theorem H1_of_target : type_of% @Erdos461.erdos_461 → H1 := by
  rintro ⟨c, hc, h⟩
  exact ⟨c, hc, Filter.Eventually.of_forall fun t n _ _ => h n t⟩

/-- `H2` is a consequence of the exact target, so it is not stronger. -/
theorem H2_of_target : type_of% @Erdos461.erdos_461 → H2 := by
  rintro ⟨c, hc, h⟩
  exact ⟨c, hc, Filter.Eventually.of_forall fun t n _ => h n t⟩

/-- `H1` is non-vacuous: for every `t ≥ 2` the set of `n` with `t ^ 199 < n ^ 100 ≤ t ^ 200` is
nonempty, e.g. `n = t ^ 2`. -/
theorem H1_nonvacuous (t : ℕ) (ht : 2 ≤ t) :
    ∃ n : ℕ, t ^ 199 < n ^ 100 ∧ n ^ 100 ≤ t ^ 200 := by
  refine ⟨t ^ 2, ?_, ?_⟩
  · have h200 : (t ^ 2) ^ 100 = t ^ 200 := by rw [← pow_mul]
    rw [h200]
    exact Nat.pow_lt_pow_right (by omega) (by norm_num)
  · rw [← pow_mul]

/-- `H2` is non-vacuous: for every `t ≥ 1` there are `n` with `t ^ 200 < n ^ 100`, e.g. `n = 2 * t ^ 2`. -/
theorem H2_nonvacuous (t : ℕ) (ht : 1 ≤ t) :
    ∃ n : ℕ, t ^ 200 < n ^ 100 := by
  refine ⟨2 * t ^ 2, ?_⟩
  rcases Nat.eq_or_lt_of_le ht with h1 | h2
  · subst h1; norm_num
  · have h200 : t ^ 200 = (t ^ 2) ^ 100 := by rw [← pow_mul]
    have hlt : t ^ 200 < (t ^ 2) ^ 100 * 2 ^ 100 := by
      rw [h200]
      have hpos : 0 < (t ^ 2) ^ 100 := pow_pos (by positivity) 100
      nlinarith [Nat.one_le_pow 100 2]
    have heq : (2 * t ^ 2) ^ 100 = (t ^ 2) ^ 100 * 2 ^ 100 := by rw [mul_pow]; ring
    rw [heq]
    exact hlt

/-- The exact target, from the subquadratic range (proved here) together with the remaining
high band `H1` and superquadratic tail `H2`. -/
theorem main : H1 → H2 → type_of% @Erdos461.erdos_461 := by
  rintro ⟨c₁, hc₁, ev₁⟩ ⟨c₂, hc₂, ev₂⟩
  obtain ⟨c₃, hc₃, ev₃⟩ := subquadratic_linear
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ev₁
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp ev₂
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp ev₃
  set T : ℕ := T₁ + T₂ + T₃ with hT
  set c : ℝ := min (min (min c₁ c₂) c₃) (1 / ((T : ℝ) + 1)) with hc
  have hcpos : 0 < c := by
    rw [hc]; exact lt_min (lt_min (lt_min hc₁ hc₂) hc₃) (by positivity)
  have hcle1 : c ≤ c₁ := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hcle2 : c ≤ c₂ := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hcle3 : c ≤ c₃ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hcleT : c ≤ 1 / ((T : ℝ) + 1) := min_le_right _ _
  refine ⟨c, hcpos, fun n t => ?_⟩
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · subst ht0; simp [f_zero]
  · rcases le_or_gt T t with hTt | hTt
    · have hT1' : T₁ ≤ t := by omega
      have hT2' : T₂ ≤ t := by omega
      have hT3' : T₃ ≤ t := by omega
      rcases le_or_gt (n ^ 100) (t ^ 199) with hlow | hhigh
      · exact le_trans (mul_le_mul_of_nonneg_right hcle3 (Nat.cast_nonneg t)) (hT₃ t hT3' n hlow)
      · rcases le_or_gt (n ^ 100) (t ^ 200) with hband | htail
        · exact le_trans (mul_le_mul_of_nonneg_right hcle1 (Nat.cast_nonneg t))
            (hT₁ t hT1' n hhigh hband)
        · exact le_trans (mul_le_mul_of_nonneg_right hcle2 (Nat.cast_nonneg t)) (hT₂ t hT2' n htail)
    · have hf1 : (1 : ℝ) ≤ (f n t : ℝ) := by
        have := f_pos n t htpos
        exact_mod_cast this
      have htT : (t : ℝ) ≤ (T : ℝ) + 1 := by
        have hle : t ≤ T := by omega
        exact_mod_cast Nat.le_succ_of_le hle
      have h2 : c * (t : ℝ) ≤ 1 / ((T : ℝ) + 1) * (t : ℝ) :=
        mul_le_mul_of_nonneg_right hcleT (Nat.cast_nonneg t)
      have h3 : 1 / ((T : ℝ) + 1) * (t : ℝ) ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
        linarith
      linarith

end OMA.R_Erdos461_erdos_461_R2
