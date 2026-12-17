import FormalConjectures.OEIS.«105210»

/-!
Finite cuts in the one-step arithmetic graph. For a cut S, C consists of the
positive vertices at most S that jump across S, and L is their set of landing
sites. Counting sources and counting distinct landings are different.

There are uniformly many distinct first landings: if there are at most k
at S, then S is at most 2 times the fourth power of 64(k+1)+17. The
proof counts large primes by the pair consisting of the landing of their
last multiple and its cofactor. No claim of permanent separation is made
from this bound alone.

For a tail T above S its exposed sites are the elements of L or f(T)
not in T. The first remaining estimate concerns only tails within the
explicit interval ending at (S+1)^2. The second is a localization estimate:
a small cut arbitrarily far out can be replaced by a cut of controlled size
inside that interval. Neither estimate mentions iterates or orbit classes.

If finitely many trajectories meet every orbit, every initial interval can
be enclosed with outgoing boundary at most the number of those trajectories.
This gives a small tail cut at every S, contradicting the two estimates
and the uniform arithmetic lower bound on distinct landings.

The iteration bridge and intersection transitivity below are from the R1
reduction by Cameron-Lyons, building on the observation of LDJAI.
-/

namespace OMA.R_OeisA105210_conjecture_R2

open OeisA105210

theorem sequenceStartingAt_succ_eq_iterate (k t : ℕ) :
    OeisA105210.sequenceStartingAt k (t + 1) = (OeisA105210.nextTermFn^[t]) k := by
  induction t with
  | zero => simp [OeisA105210.sequenceStartingAt]
  | succ t ih =>
    rw [OeisA105210.sequenceStartingAt, ih, Function.iterate_succ_apply']
    omega

theorem mem_sequenceSet_iff (k m : ℕ) :
    m ∈ OeisA105210.sequenceSet k ↔ ∃ t : ℕ, (OeisA105210.nextTermFn^[t]) k = m := by
  constructor
  · rintro ⟨n, hn1, rfl⟩
    refine ⟨n - 1, ?_⟩
    have hsub : n - 1 + 1 = n := by omega
    rw [← sequenceStartingAt_succ_eq_iterate, hsub]
  · rintro ⟨t, rfl⟩
    exact ⟨t + 1, by omega, sequenceStartingAt_succ_eq_iterate k t⟩

theorem self_mem_sequenceSet (k : ℕ) : k ∈ OeisA105210.sequenceSet k :=
  (mem_sequenceSet_iff k k).mpr ⟨0, rfl⟩

theorem lt_nextTermFn (n : ℕ) : n < OeisA105210.nextTermFn n := by
  unfold OeisA105210.nextTermFn
  omega

theorem coalesces_trans {i j k : ℕ}
    (hij : (OeisA105210.sequenceSet i ∩ OeisA105210.sequenceSet j).Nonempty)
    (hjk : (OeisA105210.sequenceSet j ∩ OeisA105210.sequenceSet k).Nonempty) :
    (OeisA105210.sequenceSet i ∩ OeisA105210.sequenceSet k).Nonempty := by
  rcases hij with ⟨m₁, hm₁i, hm₁j⟩
  rcases hjk with ⟨m₂, hm₂j, hm₂k⟩
  obtain ⟨a₁, ha₁⟩ := (mem_sequenceSet_iff i m₁).mp hm₁i
  obtain ⟨b₁, hb₁⟩ := (mem_sequenceSet_iff j m₁).mp hm₁j
  obtain ⟨b₂, hb₂⟩ := (mem_sequenceSet_iff j m₂).mp hm₂j
  obtain ⟨c₂, hc₂⟩ := (mem_sequenceSet_iff k m₂).mp hm₂k
  rcases le_total b₁ b₂ with hle | hle
  · refine ⟨m₂, (mem_sequenceSet_iff i m₂).mpr ⟨(b₂ - b₁) + a₁, ?_⟩, hm₂k⟩
    rw [Function.iterate_add_apply, ha₁, ← hb₁, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hle, hb₂]
  · refine ⟨m₁, hm₁i, (mem_sequenceSet_iff k m₁).mpr ⟨(b₁ - b₂) + c₂, ?_⟩⟩
    rw [Function.iterate_add_apply, hc₂, ← hb₂, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hle, hb₁]

theorem raw_crossings (M : ℕ) :
    ∃ S : ℕ, M ≤ ((Finset.Icc 1 S).filter (fun a => S < nextTermFn a)).card := by
  classical
  obtain ⟨P, hP, hcard⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq M
  let L : ℕ := P.sup id
  let S : ℕ := 3 * (L + 1).factorial
  have hLS : 3 * (L + 1) ≤ S := by
    dsimp [S]
    have hh := Nat.self_le_factorial (L + 1)
    omega
  have hpL (p : ℕ) (hp : p ∈ P) : p ≤ L := Finset.le_sup (f := id) hp
  have hinc : P.image (fun p => S - p) ⊆
      (Finset.Icc 1 S).filter (fun a => S < nextTermFn a) := by
    intro a ha
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp ha
    have hp : Nat.Prime p := hP hpP
    have hle := hpL p hpP
    have hdiv : p ∣ S := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos (by omega : p ≤ L + 1)) 3
    have hlt : p < S - p := by omega
    have hmem : p ∈ (S - p).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_sub hdiv (dvd_refl p), by omega⟩
    have hsum := Finset.single_le_sum (f := fun q => if q < S - p then q else 0)
      (fun _ _ => Nat.zero_le _) hmem
    rw [if_pos hlt] at hsum
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    unfold nextTermFn sumRelevantPrimeFactors
    omega
  have hinj : Set.InjOn (fun p => S - p) (P : Set ℕ) := by
    intro a ha b hb heq
    change S - a = S - b at heq
    have hLa := hpL a ha
    have hLb := hpL b hb
    omega
  have hc := Finset.card_le_card hinc
  rw [Finset.card_image_of_injOn hinj, hcard] at hc
  exact ⟨S, hc⟩

theorem finite_cover_of_failure (h : ¬ (type_of% @OeisA105210.conjecture)) :
    ∃ F : Finset ℕ, ∀ a : ℕ, 1 ≤ a →
      ∃ b ∈ F, (sequenceSet b ∩ sequenceSet a).Nonempty := by
  classical
  let K : Set ℕ := {b | 1 ≤ b ∧ ∀ j, 1 ≤ j → j < b →
    ¬ (sequenceSet j ∩ sequenceSet b).Nonempty}
  have hdis : ∀ j k : ℕ, j ∈ K → k ∈ K → j ≠ k →
      sequenceSet j ∩ sequenceSet k = ∅ := by
    intro j k hj hk hne
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · exact Set.not_nonempty_iff_eq_empty.mp (hk.2 j hj.1 hjk)
    · rw [Set.inter_comm]
      exact Set.not_nonempty_iff_eq_empty.mp (hj.2 k hk.1 hkj)
  have hf : K.Finite := by
    by_contra hi
    exact h ⟨K, hi, fun _ ha => ha.1, hdis⟩
  refine ⟨hf.toFinset, fun a ha => ?_⟩
  have ex : ∃ b : ℕ, 1 ≤ b ∧ (sequenceSet b ∩ sequenceSet a).Nonempty :=
    ⟨a, ha, a, self_mem_sequenceSet a, self_mem_sequenceSet a⟩
  have hs := Nat.find_spec ex
  refine ⟨Nat.find ex, hf.mem_toFinset.mpr ⟨hs.1, ?_⟩, hs.2⟩
  intro j hj hlt hmeet
  exact (Nat.find_min ex hlt) ⟨hj, coalesces_trans hmeet hs.2⟩

/-- Enclose the finite path from a to its nth iterate. -/
theorem path_segment (f : ℕ → ℕ) (a n : ℕ) :
    ∃ U : Finset ℕ, a ∈ U ∧ ∀ x ∈ U, f x ∈ U ∨ f x = f ((f^[n]) a) := by
  induction n generalizing a with
  | zero =>
    exact ⟨{a}, Finset.mem_singleton_self _, fun x hx =>
      Or.inr (by rw [Finset.mem_singleton.mp hx, Function.iterate_zero_apply])⟩
  | succ n ih =>
    obtain ⟨V, hv, hV⟩ := ih (f a)
    refine ⟨insert a V, Finset.mem_insert_self _ _, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inl (Finset.mem_insert_of_mem hv)
    · rcases hV x hx with h | h
      · exact Or.inl (Finset.mem_insert_of_mem h)
      · exact Or.inr (by simpa only [Function.iterate_succ_apply] using h)

/-- Synchronize on a common index of the covering trajectories, then take
the union of the finite paths to that index. No bound on meeting time is
assumed. Only the outgoing boundary is bounded. -/
theorem enclose (A F : Finset ℕ)
    (cover : ∀ a ∈ A, ∃ b ∈ F, (sequenceSet b ∩ sequenceSet a).Nonempty) :
    ∃ U : Finset ℕ, A ⊆ U ∧ (U.image nextTermFn \ U).card ≤ F.card := by
  classical
  let f := nextTermFn
  have bridge : ∀ a ∈ A, ∃ b ∈ F, ∃ i j : ℕ, (f^[i]) a = (f^[j]) b := by
    intro a ha
    obtain ⟨b, hb, x, hxb, hxa⟩ := cover a ha
    obtain ⟨i, hi⟩ := (mem_sequenceSet_iff a x).mp hxa
    obtain ⟨j, hj⟩ := (mem_sequenceSet_iff b x).mp hxb
    exact ⟨b, hb, i, j, hi.trans hj.symm⟩
  let b (a : ℕ) := if h : a ∈ A then (bridge a h).choose else 0
  have bex (a : ℕ) (ha : a ∈ A) : b a ∈ F ∧ ∃ i j, (f^[i]) a = (f^[j]) (b a) := by
    simpa only [b, dif_pos ha] using (bridge a ha).choose_spec
  let i (a : ℕ) := if h : a ∈ A then (bex a h).2.choose else 0
  have iex (a : ℕ) (ha : a ∈ A) : ∃ j, (f^[i a]) a = (f^[j]) (b a) := by
    simpa only [i, dif_pos ha] using (bex a ha).2.choose_spec
  let j (a : ℕ) := if h : a ∈ A then (iex a h).choose else 0
  let N := A.sup j
  let t (a : ℕ) := (N - j a) + i a
  have hit (a : ℕ) (ha : a ∈ A) : (f^[t a]) a = (f^[N]) (b a) := by
    have he : (f^[i a]) a = (f^[j a]) (b a) := by
      simpa only [j, dif_pos ha] using (iex a ha).choose_spec
    have hj : j a ≤ N := Finset.le_sup ha
    dsimp only [t]
    rw [Function.iterate_add_apply, he, ← Function.iterate_add_apply, Nat.sub_add_cancel hj]
  let V (a : ℕ) := (path_segment f a (t a)).choose
  let U := A.biUnion V
  refine ⟨U, fun a ha => Finset.mem_biUnion.mpr ⟨a, ha, (path_segment f a (t a)).choose_spec.1⟩, ?_⟩
  have sub : U.image f \ U ⊆ F.image (fun b => f ((f^[N]) b)) := by
    intro y hy
    obtain ⟨him, hout⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp him
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
    rcases (path_segment f a (t a)).choose_spec.2 x hxa with h | h
    · exact False.elim (hout (Finset.mem_biUnion.mpr ⟨a, ha, h⟩))
    · exact Finset.mem_image.mpr ⟨b a, (bex a ha).1, (congrArg f (hit a ha)).symm.trans h.symm⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

/-- For a prime exceeding its cofactor the first landing is affine in the
prime. Thus a landing together with the cofactor identifies that prime. -/
theorem prime_landing {p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q) (hqp : q < p) :
    nextTermFn (q * p) = (q + 1) * p + 1 + ∑ v ∈ q.primeFactors, v := by
  have hql : q < q * p := lt_mul_of_one_lt_right (by omega) hp.one_lt
  have hpl : p < q * p := lt_mul_of_one_lt_left hp.pos (by omega)
  have hd : Disjoint q.primeFactors {p} :=
    Finset.disjoint_singleton_right.mpr (fun h => hqp.not_ge (Nat.le_of_mem_primeFactors h))
  unfold nextTermFn sumRelevantPrimeFactors
  rw [Nat.primeFactors_mul (by omega) hp.ne_zero, hp.primeFactors, Finset.sum_union hd,
    Finset.sum_singleton, if_pos hpl]
  have hs : (∑ v ∈ q.primeFactors, if v < q * p then v else 0) = ∑ v ∈ q.primeFactors, v := by
    exact Finset.sum_congr rfl (fun _ h => if_pos ((Nat.le_of_mem_primeFactors h).trans_lt hql))
  rw [hs]
  ring

/-- A coarse lower bound at fourth powers is sufficient here. -/
theorem cubic_prime_supply (t : ℕ) (ht : 2 ≤ t) :
    t ^ 3 ≤ 8 * (Nat.primeCounting (t ^ 4) + 1) := by
  let P := Nat.primeCounting (t ^ 4)
  have hx : (1 : ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  have hpos : 0 < Real.log ((t : ℝ) ^ 4) := Real.log_pos (one_lt_pow₀ hx (by decide))
  have hch := Chebyshev.pi_ge (t ^ 4)
  push_cast at hch
  change ((t : ℝ) ^ 4 * Real.log 2 - Real.log ((t : ℝ) ^ 4 + 1)) / Real.log ((t : ℝ) ^ 4) ≤ (P : ℝ) at hch
  have hc := (div_le_iff₀ hpos).mp hch
  have hlog : Real.log ((t : ℝ) ^ 4) ≤ 4 * t := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < t)
    norm_num
    linarith
  have hadd : Real.log ((t : ℝ) ^ 4 + 1) ≤ 4 * t := by
    calc
      _ ≤ Real.log (((t : ℝ) + 1) ^ 4) := Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (t : ℝ), pow_nonneg (show (0 : ℝ) ≤ t by positivity) 3])
      _ = 4 * Real.log ((t : ℝ) + 1) := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (t : ℝ) + 1); linarith
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hb : (t : ℝ) ^ 3 * t ≤ (8 * ((P : ℝ) + 1)) * t := by
    nlinarith [mul_le_mul_of_nonneg_right htwo (by positivity : 0 ≤ (t : ℝ)^4),
      mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (P : ℝ))]
  exact_mod_cast (le_of_mul_le_mul_right hb (by positivity : (0 : ℝ) < t))

/-- Count primes using the pair consisting of the landing and the cofactor.
There is no estimate for the number of prime factors of a general integer
hidden in this count. -/
theorem primes_bounded_by_landings {S D B : ℕ} (hs : S < D * D) (hb : 2 * B ≤ S) :
    (Nat.primesLE B).card ≤ D + 1 +
      (((Finset.Icc 1 S).filter (fun a => S < nextTermFn a)).image nextTermFn).card * D := by
  classical
  let P := Nat.primesLE B
  let Q := P.filter (fun p => D < p)
  let L := ((Finset.Icc 1 S).filter (fun a => S < nextTermFn a)).image nextTermFn
  let q (p : ℕ) := S / p
  let z (p : ℕ) := nextTermFn (q p * p)
  have prop (p : ℕ) (h : p ∈ Q) : p.Prime ∧ 2 ≤ q p ∧ q p < D ∧ D < p := by
    obtain ⟨hp, hd⟩ := Finset.mem_filter.mp h
    have prime := Nat.prime_of_mem_primesLE hp
    have hpb := Nat.le_of_mem_primesLE hp
    have hdle : D * D ≤ D * p := Nat.mul_le_mul_left _ hd.le
    exact ⟨prime, (Nat.le_div_iff_mul_le prime.pos).mpr (by omega),
      (Nat.div_lt_iff_lt_mul prime.pos).mpr (hs.trans_le hdle), hd⟩
  have form (p : ℕ) (h : p ∈ Q) :
      z p = (q p + 1) * p + 1 + ∑ v ∈ (q p).primeFactors, v := by
    obtain ⟨hp, hq, hD, hd⟩ := prop p h
    exact prime_landing hp hq (by omega)
  have hz (p : ℕ) (h : p ∈ Q) : z p ∈ L := by
    obtain ⟨hp, hq, hD, hd⟩ := prop p h
    have hi : S / p < q p + 1 := Nat.lt_succ_self _
    have hj := (Nat.div_lt_iff_lt_mul hp.pos).mp hi
    have hqp : 0 < q p * p := Nat.mul_pos (by omega) hp.pos
    have hgt : S < z p := by rw [form p h]; omega
    exact Finset.mem_image.mpr ⟨q p * p, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.div_mul_le_self S p⟩, hgt⟩, rfl⟩
  have hcount : Q.card ≤ (L ×ˢ Finset.range D).card := by
    apply Finset.card_le_card_of_injOn (fun p => (z p, q p))
    · intro p hp
      exact Finset.mem_product.mpr ⟨hz p hp, Finset.mem_range.mpr (prop p hp).2.2.1⟩
    · intro a ha b hb he
      obtain ⟨hz', hq'⟩ := Prod.mk.inj he
      rw [form a ha, form b hb, hq'] at hz'
      have hh : (q b + 1) * a = (q b + 1) * b := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) hh
  have hsub : P ⊆ Finset.range (D + 1) ∪ Q := by
    intro p hp
    by_cases h : D < p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  have hh := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_product, Finset.card_range] at hcount
  rw [Finset.card_range] at hh
  exact hh.trans (Nat.add_le_add_left hcount _)

/-- An explicit uniform bound on the height of a small landing frontier. -/
theorem height_of_few_landings (S k : ℕ)
    (hL : (((Finset.Icc 1 S).filter (fun a => S < nextTermFn a)).image nextTermFn).card ≤ k) :
    S ≤ 2 * (64 * (k + 1) + 17) ^ 4 := by
  let u := S / 2
  let t := u.sqrt.sqrt
  have hlo : t ^ 4 ≤ u := calc
    _ = (t ^ 2) ^ 2 := by ring
    _ ≤ u.sqrt ^ 2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) _
    _ ≤ _ := Nat.sqrt_le' _
  have hhi : u < (t + 1) ^ 4 := calc
    _ < (u.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' _
    _ ≤ ((t + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.lt_succ_sqrt' u.sqrt) _
    _ = _ := by ring
  have hsle : S < 2 * (t + 1)^4 := by dsimp [u] at hhi; omega
  suffices ht : t ≤ 64 * (k + 1) + 16 by
    exact hsle.le.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) _))
  by_cases ht : t < 2
  · omega
  let D := 2 * (t + 1)^2
  have hsq : S < D * D := hsle.trans_le (by dsimp [D]; nlinarith [sq_nonneg ((t+1)^2)])
  have hcnt := primes_bounded_by_landings (B := t^4) hsq (by dsimp [u] at hlo; omega)
  rw [Nat.primesLE_card_eq_primeCounting] at hcnt
  have hcount : Nat.primeCounting (t^4) ≤ D + 1 + k * D := hcnt.trans (Nat.add_le_add_left (Nat.mul_le_mul_right D hL) _)
  have hsmall : D ≤ 8 * t^2 := by
    dsimp [D]
    have hh : t + 1 ≤ 2*t := by omega
    nlinarith [Nat.pow_le_pow_left hh 2]
  have hc := cubic_prime_supply t (by omega)
  have hfinal : t ^ 2 * t ≤ t ^ 2 * (64 * (k + 1) + 16) := by
    nlinarith [Nat.mul_le_mul_left k hsmall, Nat.one_le_pow 2 t (by omega)]
  have htpos : 0 < t := by omega
  exact Nat.le_of_mul_le_mul_left hfinal (by positivity)


/-- Finite-window estimate. For fixed S every tested tail is contained in
an explicit finite interval. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ w : ℕ, ∀ (S : ℕ) (V : Finset ℕ), V ⊆ Finset.Ioc S ((S + 1)^2) →
    let L := ((Finset.Icc 1 S).filter (fun a => S < nextTermFn a)).image nextTermFn
    ((L ∪ V.image nextTermFn) \ V).card ≤ b → L.card ≤ w

/-- Localization of a small cut, allowing a loss depending only on its size.
No lower bound on the cut size or landing count is requested here. -/
def H2 : Prop :=
  ∀ r : ℕ, ∃ b : ℕ, ∀ (S : ℕ) (T : Finset ℕ), (∀ x ∈ T, S < x) →
    let L := ((Finset.Icc 1 S).filter (fun a => S < nextTermFn a)).image nextTermFn
    ((L ∪ T.image nextTermFn) \ T).card ≤ r →
      ∃ V : Finset ℕ, V ⊆ Finset.Ioc S ((S + 1)^2) ∧ ((L ∪ V.image nextTermFn) \ V).card ≤ b

theorem main : H1 → H2 → type_of% @OeisA105210.conjecture := by
  classical
  intro hone htail
  by_contra hfail
  obtain ⟨F, hF⟩ := finite_cover_of_failure hfail
  obtain ⟨k, hk⟩ := htail F.card
  obtain ⟨w, hw⟩ := hone k
  let S := 2 * (64 * (w + 1) + 17) ^ 4 + 1
  let A := Finset.Icc 1 S
  let C := A.filter (fun a => S < nextTermFn a)
  let L := C.image nextTermFn
  obtain ⟨U, hAU, hU⟩ := enclose A F (fun a ha => hF a (Finset.mem_Icc.mp ha).1)
  let T := U.filter (fun x => S < x)
  have ht : ∀ x ∈ T, S < x := fun _ hx => (Finset.mem_filter.mp hx).2
  have sub : (L ∪ T.image nextTermFn) \ T ⊆ U.image nextTermFn \ U := by
    intro y hy
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hy
    have hy' : y ∈ U.image nextTermFn ∧ S < y := by
      rcases Finset.mem_union.mp h1 with hl | hr
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
        obtain ⟨ha, hlt⟩ := Finset.mem_filter.mp ha
        exact ⟨Finset.mem_image_of_mem _ (hAU ha), hlt⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
        obtain ⟨hx, hlt⟩ := Finset.mem_filter.mp hx
        exact ⟨Finset.mem_image_of_mem _ hx, hlt.trans (lt_nextTermFn x)⟩
    exact Finset.mem_sdiff.mpr ⟨hy'.1, fun hyU => h2 (Finset.mem_filter.mpr ⟨hyU, hy'.2⟩)⟩
  obtain ⟨V, hv, hcut⟩ := hk S T ht ((Finset.card_le_card sub).trans hU)
  have few : L.card ≤ w := hw S V hv hcut
  exact Nat.not_succ_le_self _ (height_of_few_landings S w few)


theorem boundary_hits (a : ℕ) (U : Finset ℕ) (ha : a ∈ U) :
    ∃ y ∈ U.image nextTermFn \ U, y ∈ sequenceSet a := by
  classical
  let f := nextTermFn
  have hg (n : ℕ) : a + n ≤ (f^[n]) a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hstep : (f^[n]) a < f ((f^[n]) a) := lt_nextTermFn _
      omega
  have ex : ∃ n : ℕ, (f^[n]) a ∈ U ∧ f ((f^[n]) a) ∉ U := by
    by_contra! h
    have stay (n : ℕ) : (f^[n]) a ∈ U := by
      induction n with
      | zero => simpa using ha
      | succ n ih => rw [Function.iterate_succ_apply']; exact h n ih
    let N := U.sup id + 1
    have hb : (f^[N]) a ≤ U.sup id := Finset.le_sup (f := id) (stay N)
    have hh := hg N
    have hN : U.sup id < N := Nat.lt_succ_self _
    omega
  obtain ⟨n, hin, hout⟩ := ex
  exact ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hin, hout⟩,
    (mem_sequenceSet_iff _ _).mpr ⟨n + 1, Function.iterate_succ_apply' ..⟩⟩

/-- Necessity: a pack of r+1 permanently disjoint seeds in a prefix forces
more than r exposed sites for every tail, no matter how high it extends. -/
theorem small_tail_height (sol : type_of% @OeisA105210.conjecture) (r : ℕ) :
    ∃ N : ℕ, ∀ (S : ℕ) (T : Finset ℕ),
      let L := ((Finset.Icc 1 S).filter (fun a => S < nextTermFn a)).image nextTermFn
      ((L ∪ T.image nextTermFn) \ T).card ≤ r → S ≤ N := by
  classical
  obtain ⟨K, hK, hpos, hpair⟩ := sol
  obtain ⟨A, hA, hcard⟩ := hK.exists_subset_card_eq (r + 1)
  refine ⟨A.sup id, fun S T => ?_⟩
  dsimp only
  intro hsmall
  by_contra! hbig
  let U := Finset.Icc 1 S ∪ T
  let L := ((Finset.Icc 1 S).filter (fun a => S < nextTermFn a)).image nextTermFn
  have haU (a : ℕ) (ha : a ∈ A) : a ∈ U :=
    Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hpos _ (hA ha),
      (show a ≤ A.sup id from Finset.le_sup (f := id) ha).trans hbig.le⟩)
  let y (a : ℕ) := if h : a ∈ A then (boundary_hits a U (haU a h)).choose else 0
  have hy (a : ℕ) (ha : a ∈ A) : y a ∈ U.image nextTermFn \ U ∧ y a ∈ sequenceSet a := by
    simpa only [y, dif_pos ha] using (boundary_hits a U (haU a ha)).choose_spec
  have hinj : Set.InjOn y (A : Set ℕ) := by
    intro a ha b hb he
    by_contra hne
    have hm : y a ∈ sequenceSet a ∩ sequenceSet b := ⟨(hy a ha).2, he ▸ (hy b hb).2⟩
    rw [hpair a b (hA ha) (hA hb) hne] at hm
    exact hm
  have hbound : A.card ≤ (U.image nextTermFn \ U).card :=
    Finset.card_le_card_of_injOn y (fun a ha => (hy a ha).1) hinj
  have sub : U.image nextTermFn \ U ⊆ (L ∪ T.image nextTermFn) \ T := by
    intro z hz
    obtain ⟨him, hout⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp him
    apply Finset.mem_sdiff.mpr
    refine ⟨?_, fun h => hout (Finset.mem_union_right _ h)⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · have hs : S < nextTermFn a := by
        by_contra! h
        have hpos' := lt_nextTermFn a
        exact hout (Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨by omega, h⟩))
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha, hs⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
  have hbad := hbound.trans ((Finset.card_le_card sub).trans hsmall)
  omega

theorem necessary (sol : type_of% @OeisA105210.conjecture) : H1 ∧ H2 := by
  have size (S : ℕ) :
      (((Finset.Icc 1 S).filter (fun a => S < nextTermFn a)).image nextTermFn).card ≤ S := by
    apply Finset.card_image_le.trans
    simpa using (Finset.card_filter_le (Finset.Icc 1 S) (fun a => S < nextTermFn a))
  constructor
  · intro b
    obtain ⟨N, h⟩ := small_tail_height sol b
    exact ⟨N, fun S V _ hh => (size S).trans (h S V hh)⟩
  · intro r
    obtain ⟨N, h⟩ := small_tail_height sol r
    refine ⟨N, fun S T _ hh => ⟨∅, Finset.empty_subset _, ?_⟩⟩
    simpa using (size S).trans (h S T hh)

end OMA.R_OeisA105210_conjecture_R2
