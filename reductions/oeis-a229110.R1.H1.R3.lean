import OMAReductions.R_oeis_a229110_R1

/-!
A finite interval for odd perfect numbers of fixed support size.

The comparison below is inspired by P. P. Nielsen, Odd perfect numbers, Diophantine
equations, and upper bounds. We use all subsets of signed factors, with a logarithmic
comparison at the least remaining index.

Credit: @connoranderson
-/

open Finset

namespace OMA.R_oeis_a229110_R1_H1_R3

/-- Compare log(1 - 1/y) with its tangent as a function of log y. -/
private lemma tangent {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    Real.log ((y-1)/y) ≤ Real.log ((x-1)/x) +
      (1/(x-1)) * (Real.log y - Real.log x) := by
  have h₁ : 0 < x-1 := by linarith
  have h₂ : 0 < y-1 := by linarith
  have h₃ : 0 < x := by linarith
  have h₄ : 0 < y := by linarith
  have h := Real.log_le_sub_one_of_pos
    (show 0 < ((y-1)/y) / ((x-1)/x) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  have g := Real.log_le_sub_one_of_pos (div_pos h₃ h₄)
  rw [Real.log_div h₃.ne' h₄.ne'] at g
  rw [← sub_le_iff_le_add']
  refine h.trans ?_
  have he : ((y-1)/y) / ((x-1)/x) - 1 = (1/(x-1)) * (1 - x/y) := by
    field_simp
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma greedy_log {b : ℝ} (hb : 1 < b) :
    Real.log ((b-1)/b) = Real.log (((b+1)-1)/(b+1)) +
      Real.log ((b^2-1)/b^2) := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b^2-1 := by nlinarith
  rw [← Real.log_mul (by rw [add_sub_cancel_right]; positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-- A lower bound for the remaining product. The weight carries the surplus
of the preceding product. This permits induction without constructing a list. -/
private lemma tail_est {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 1 < x i) (b p w : ℝ) (hb : 1 < b) (hp : b-1 ≤ p)
    (hw : 0 ≤ w) (hwt : ∀ i ∈ s, 1/(x i - 1) ≤ w)
    (hsub : ∀ u ⊆ s, b^(2^u.card) - 1 ≤ p * ∏ i ∈ u, x i) :
    Real.log ((b-1)/b) < (∑ i ∈ s, Real.log ((x i-1)/x i)) +
      w * (Real.log p - Real.log (b-1)) := by
  classical
  induction s using Finset.strongInductionOn generalizing b p w with
  | _ s ih =>
    have hb0 : 0 < b-1 := by linarith
    have hp0 := hb0.trans_le hp
    have hd := sub_nonneg.mpr (Real.log_le_log hb0 hp)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [sum_empty, zero_add]
      apply lt_of_lt_of_le _ (mul_nonneg hw hd)
      apply Real.log_neg (div_pos hb0 (by linarith))
      exact (div_lt_one (by linarith : 0 < b)).mpr (by linarith)
    obtain ⟨i, hi, hmin⟩ := exists_min_image s x hs
    have hi1 := hx i hi
    have hi0 : 0 < x i - 1 := by linarith
    have hi' : 0 < x i := by linarith
    have step (u : Finset ι) (hu : u ⊆ s.erase i) :
        (b^2)^(2^u.card) - 1 ≤ p * x i * ∏ j ∈ u, x j := by
      have hu' : i ∉ u := fun h => notMem_erase i s (hu h)
      have h := hsub (insert i u) (insert_subset hi (hu.trans (erase_subset _ _)))
      rw [card_insert_of_notMem hu', pow_succ, mul_comm (2 ^ u.card), pow_mul,
        prod_insert hu', ← mul_assoc] at h
      exact h
    have hp' : b^2-1 ≤ p*x i := by simpa using step ∅ (empty_subset _)
    have hr := ih (s.erase i) (erase_ssubset hi)
      (fun j hj => hx j (mem_of_mem_erase hj)) (b^2) (p*x i) (1/(x i-1))
      (by nlinarith) hp' (by positivity) (fun j hj => one_div_le_one_div_of_le hi0
        (sub_le_sub_right (hmin j (mem_of_mem_erase hj)) 1)) step
    rw [Real.log_mul hp0.ne' hi'.ne', show b^2-1 = (b-1)*(b+1) by ring,
      Real.log_mul hb0.ne' (by linarith)] at hr
    have ht := tangent hi1 (show 1 < b+1 by linarith)
    have hl := mul_le_mul_of_nonneg_right (hwt i hi) hd
    rw [greedy_log hb, show b^2-1 = (b-1)*(b+1) by ring, ← sum_erase_add _ _ hi]
    linarith only [ht, hr, hl]

/-- The maximal subproduct below the proposed bound has no complement.
The argument only needs a multiplicative gap on complements of proper subsets. -/
private lemma product_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℕ)
    (hx : ∀ i ∈ s, 1 < x i)
    (hg : ∀ t ⊂ s, (∏ i ∈ s \ t, ((x i : ℝ)-1) / x i) ≤
      (↑(∏ i ∈ t, x i) : ℝ) / (↑(∏ i ∈ t, x i) + 1)) :
    (∏ i ∈ s, x i) < 2^(2^s.card) := by
  let good := s.powerset.filter fun t => (∏ i ∈ t, x i) < 2^(2^t.card)
  have ne : good.Nonempty := ⟨∅, by simp [good]⟩
  obtain ⟨t, ht, hmax⟩ := exists_max_image good Finset.card ne
  obtain ⟨hts, hlt⟩ := mem_filter.mp ht
  have hts' := mem_powerset.mp hts
  by_cases he : t = s
  · exact he ▸ hlt
  have hgap := hg t (Finset.ssubset_iff_subset_ne.mpr ⟨hts', he⟩)
  let b : ℝ := 2^(2^t.card)
  have hb : 1 < b := one_lt_pow₀ (by norm_num) (by positivity)
  have hb' : (↑(∏ i ∈ t, x i) : ℝ) + 1 ≤ b := by
    dsimp [b]
    exact_mod_cast Nat.succ_le_of_lt hlt
  let y : ι → ℝ := fun i => x i
  have hy (i) (hi : i ∈ s \ t) : 1 < y i := by
    dsimp [y]
    exact_mod_cast hx i (mem_sdiff.mp hi).1
  have hsub (u : Finset ι) (hu : u ⊆ s \ t) :
      b^(2^u.card)-1 ≤ (b-1) * ∏ i ∈ u, y i := by
    rcases u.eq_empty_or_nonempty with rfl | hn
    · simp
    have hd : Disjoint t u := disjoint_left.mpr fun i hit hiu => (mem_sdiff.mp (hu hiu)).2 hit
    have huv : t ∪ u ⊆ s := union_subset hts' (fun i hi => (mem_sdiff.mp (hu hi)).1)
    have hi : 2^(2^(t ∪ u).card) ≤ ∏ i ∈ t ∪ u, x i := by
      by_contra! h
      have hc := hmax (t ∪ u) (mem_filter.mpr ⟨mem_powerset.mpr huv, h⟩)
      rw [card_union_of_disjoint hd] at hc
      have := card_pos.mpr hn
      omega
    rw [card_union_of_disjoint hd, pow_add, pow_mul, prod_union hd] at hi
    have hir : b^(2^u.card) ≤ (↑(∏ i ∈ t, x i) : ℝ) * ↑(∏ i ∈ u, x i) := by
      dsimp [b]
      exact_mod_cast hi
    apply le_trans (sub_le_self _ zero_le_one) (hir.trans ?_)
    have hu' : (∏ i ∈ u, y i) = (↑(∏ i ∈ u, x i) : ℝ) := (Nat.cast_prod _ _).symm
    rw [hu']
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hwt (i) (hi : i ∈ s \ t) : 1/(y i - 1) ≤ 1 := by
    have hi' : 2 ≤ y i := by
      dsimp [y]
      exact_mod_cast Nat.succ_le_of_lt (hx i (mem_sdiff.mp hi).1)
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hh := tail_est (s \ t) y hy b (b-1) 1 hb le_rfl zero_le_one hwt hsub
  have hpos (i) (hi : i ∈ s \ t) : 0 < (y i-1)/y i :=
    div_pos (sub_pos.mpr (hy i hi)) (lt_trans zero_lt_one (hy i hi))
  rw [sub_self, mul_zero, add_zero, ← Real.log_prod (fun i hi => (hpos i hi).ne')] at hh
  have hg' : (∏ i ∈ s \ t, (y i-1)/y i) ≤ (b-1)/b := by
    refine hgap.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by linarith : 0 < b)]
    nlinarith only [hb']
  exact False.elim ((not_lt_of_ge (Real.log_le_log (prod_pos hpos) hg')) hh)

private lemma cross_bound {a b c d v z p : ℕ}
    (hne : a ≠ b) (he : c*a = d*b) (hap : a ≤ p)
    (hvc : v ≤ c) (hvd : v ≤ d) (hcz : c ≤ z) (hdz : d ≤ z) :
    v*(p+1) ≤ z*p := by
  have step (u : ℕ) (hu : u ≤ p) (hg : v*(u+1) ≤ z*u) : v*(p+1) ≤ z*p := by
    have hvz := hvc.trans hcz
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
    nlinarith only [hg, Nat.mul_le_mul_right d hvz]
  rcases lt_or_gt_of_ne hne with h | h
  · apply step a hap
    exact (Nat.mul_le_mul hvd (Nat.succ_le_of_lt h)).trans
      (le_trans (le_of_eq he.symm) (Nat.mul_le_mul_right _ hcz))
  · apply step b (h.le.trans hap)
    exact (Nat.mul_le_mul hvc (Nat.succ_le_of_lt h)).trans
      (le_trans (le_of_eq he) (Nat.mul_le_mul_right _ hdz))

/-- A primitive product of adjacent integer ratios equal to an integer has
doubly exponential height. Ratios may point either way. -/
theorem ratio_bound {ι : Type*} (s : Finset ι) (x a b : ι → ℕ) (m : ℕ)
    (hx : ∀ i ∈ s, 1 < x i)
    (ha : ∀ i ∈ s, x i-1 ≤ a i ∧ a i ≤ x i)
    (hb : ∀ i ∈ s, x i-1 ≤ b i ∧ b i ≤ x i)
    (ht : ∏ i ∈ s, a i = m * ∏ i ∈ s, b i)
    (hn : ∀ t ⊂ s, ∏ i ∈ t, a i ≠ m * ∏ i ∈ t, b i) :
    (∏ i ∈ s, x i) < 2^(2^s.card) := by
  classical
  apply product_bound s x hx
  intro t hts
  have h := Finset.ssubset_iff_subset_ne.mp hts
  have hs : s \ t ⊆ s := sdiff_subset
  have he : (∏ i ∈ s \ t, a i) * (∏ i ∈ t, a i) =
      (∏ i ∈ s \ t, b i) * (m * ∏ i ∈ t, b i) := by
    rw [prod_sdiff h.1, ht, mul_left_comm _ m, prod_sdiff h.1]
  have step (u : Finset ι) (hu : u ⊆ s) (c : ι → ℕ)
      (hc : ∀ i ∈ s, x i-1 ≤ c i ∧ c i ≤ x i) :
      (∏ i ∈ u, (x i-1)) ≤ ∏ i ∈ u, c i ∧ (∏ i ∈ u, c i) ≤ ∏ i ∈ u, x i :=
    ⟨prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => (hc i (hu hi)).1),
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => (hc i (hu hi)).2)⟩
  have hard := cross_bound (hn t hts) he (step t h.1 a ha).2
    (step _ hs a ha).1 (step _ hs b hb).1 (step _ hs a ha).2 (step _ hs b hb).2
  have cast : ∏ i ∈ s \ t, ((x i : ℝ)-1) = ↑(∏ i ∈ s \ t, (x i-1)) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun i hi => by rw [Nat.cast_sub (hx i (hs hi)).le, Nat.cast_one]
  have hz : 0 < ∏ i ∈ s \ t, (x i : ℝ) :=
    prod_pos fun i hi => by exact_mod_cast (zero_lt_one.trans (hx i (hs hi)))
  rw [prod_div_distrib, cast, div_le_div_iff₀ hz (by positivity), mul_comm _ (∏ i ∈ s \ t, (x i : ℝ)), ← Nat.cast_prod]
  exact_mod_cast hard

private lemma matched_primes (P : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ P, p.Prime) (ho : ∀ p ∈ P, p ≠ 2)
    (L U : Finset ℕ) (hl : L ⊆ P) (hu : U ⊆ P)
    (h : (∏ p ∈ L, p) * (∏ p ∈ U, (p^(e p+1) - 1)) =
      2 * ((∏ p ∈ L, (p-1)) * (∏ p ∈ U, p^(e p+1)))) :
    L ⊆ U := by
  by_contra hbad
  have ne := sdiff_nonempty.mpr hbad
  let p := (L \ U).max' ne
  have hm : p ∈ L \ U := max'_mem _ ne
  have hL := (mem_sdiff.mp hm).1
  have prime := hp p (hl hL)
  have hd : (∏ q ∈ L ∩ U, (q-1)) ∣ (∏ q ∈ U, (q^(e q+1) - 1)) := by
    refine dvd_trans ?_ (prod_dvd_prod_of_subset (L ∩ U) U _ inter_subset_right)
    exact prod_dvd_prod_of_dvd _ _ (fun q _ => Nat.sub_one_dvd_pow_sub_one q (e q+1))
  obtain ⟨k, hk⟩ := hd
  have pos : 0 < ∏ q ∈ L ∩ U, (q-1) :=
    prod_pos fun q hq => Nat.sub_pos_of_lt (hp q (hl (mem_inter.mp hq).1)).one_lt
  have hc : (∏ q ∈ L, q) * k =
      2 * ((∏ q ∈ L \ U, (q-1)) * (∏ q ∈ U, q^(e q+1))) := by
    apply Nat.mul_left_cancel pos
    rw [hk, ← prod_sdiff (f := fun q => q-1)
      (show L ∩ U ⊆ L from inter_subset_left), sdiff_inter_self_left] at h
    simpa only [mul_comm, mul_left_comm, mul_assoc] using h
  have dv := dvd_mul_of_dvd_left (dvd_prod_of_mem (fun q : ℕ => q) hL) k
  rw [hc, prime.dvd_mul, prime.dvd_mul] at dv
  rcases dv with h2 | hsub | hpow
  · exact ho p (hl hL) ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h2)
  · obtain ⟨q, hq, hdiv⟩ := (prime.prime.dvd_finsetProd_iff _).mp hsub
    have hle : q ≤ p := le_max' _ _ hq
    have hgt := (hp q (hl (mem_sdiff.mp hq).1)).one_lt
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdiv
  · obtain ⟨q, hq, hdiv⟩ := (prime.prime.dvd_finsetProd_iff _).mp hpow
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq prime (hp q (hu hq))).mp
      (prime.dvd_of_dvd_pow hdiv)
    exact (mem_sdiff.mp hm).2 (heq.symm ▸ hq)

private lemma remainder_gt (P : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ P, p.Prime) (he : ∀ p ∈ P, 0 < e p)
    (L U : Finset ℕ) (hlu : L ⊆ U) (hne : ¬ P ⊆ L) :
    (∏ p ∈ P \ L, (p-1)) * (∏ p ∈ P \ U, p^(e p+1)) <
      (∏ p ∈ P \ L, p) * (∏ p ∈ P \ U, (p^(e p+1)-1)) := by
  have hf : (P \ L).filter (fun p => p ∉ U) = P \ U := by
    ext p
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun x => h.2 (hlu x)⟩, h.2⟩⟩
  rw [← hf, prod_filter, prod_filter, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_lt_prod_of_nonempty ?_ ?_ (sdiff_nonempty.mpr hne)
  · intro p h
    have ht := (hp p (mem_sdiff.mp h).1).one_lt
    apply Nat.mul_pos (by omega)
    split
    · exact pow_pos (by omega) _
    · decide
  intro p h
  have ha := (mem_sdiff.mp h).1
  have ht := (hp p ha).one_lt
  by_cases hx : p ∉ U
  · rw [if_pos hx, if_pos hx, Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
    have hg : p < p^(e p+1) := by
      simpa using Nat.pow_lt_pow_right ht (show 1 < e p + 1 by have := he p ha; omega)
    have hmul : p < p * p^(e p+1) := by
      simpa using Nat.mul_lt_mul_of_pos_left (lt_trans ht hg) (show 0 < p by omega)
    exact Nat.sub_lt_sub_left hmul hg
  · rw [if_neg hx, if_neg hx, mul_one, mul_one]
    omega

lemma proper_gap (P : Finset ℕ) (e : ℕ → ℕ) (hp : ∀ p ∈ P, p.Prime)
    (ho : ∀ p ∈ P, p ≠ 2) (he : ∀ p ∈ P, 0 < e p)
    (ht : (∏ p ∈ P, p) * (∏ p ∈ P, (p^(e p+1) - 1)) =
      2 * ((∏ p ∈ P, (p-1)) * (∏ p ∈ P, p^(e p+1))))
    (L U : Finset ℕ) (hl : L ⊆ P) (hu : U ⊆ P) (hne : ¬ (L = P ∧ U = P)) :
    (∏ p ∈ L, p) * (∏ p ∈ U, (p^(e p+1) - 1)) ≠
      2 * ((∏ p ∈ L, (p-1)) * (∏ p ∈ U, p^(e p+1))) := by
  intro h
  have hlu := matched_primes P e hp ho L U hl hu h
  have hn : ¬ P ⊆ L := fun hs => hne
    ⟨Subset.antisymm hl hs, Subset.antisymm hu (Subset.trans hs hlu)⟩
  have hr := remainder_gt P e hp he L U hlu hn
  have hpos : 0 < 2 * ((∏ p ∈ L, (p-1)) * (∏ p ∈ U, p^(e p+1))) :=
    Nat.mul_pos (by decide) (Nat.mul_pos
      (prod_pos fun p hb => Nat.sub_pos_of_lt (hp p (hl hb)).one_lt)
      (prod_pos fun p hb => pow_pos (hp p (hu hb)).pos _))
  apply (ne_of_lt (Nat.mul_lt_mul_of_pos_right hr hpos))
  rw [← h]
  rw [← prod_sdiff (f := fun p => p) hl,
    ← prod_sdiff (f := fun p => p^(e p+1)-1) hu,
    ← prod_sdiff (f := fun p => p-1) hl, ← prod_sdiff (f := fun p => p^(e p+1)) hu] at ht
  conv => lhs; rw [h]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using ht.symm

lemma sigma_identity (n : ℕ) (hn : n ≠ 0) (hs : OMA.S_oeis_a229110.sigmaFun n = 2*n) :
    (∏ p ∈ n.primeFactors, p) * (∏ p ∈ n.primeFactors, (p^(n.factorization p+1) - 1)) =
      2 * ((∏ p ∈ n.primeFactors, (p-1)) * (∏ p ∈ n.primeFactors, p^(n.factorization p+1))) := by
  have hd : (Icc 1 n).filter (fun d => n % d = 0) = n.divisors := by
    ext d
    rw [mem_filter, mem_Icc, Nat.mem_divisors, ← Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h => ⟨h.2, hn⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero hn),
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h.1⟩, h.1⟩⟩
  have hgeom : (∏ p ∈ n.primeFactors, (p-1)) * (2*n) =
      ∏ p ∈ n.primeFactors, (p^(n.factorization p+1)-1) := by
    rw [← hs, OMA.S_oeis_a229110.sigmaFun, hd, Nat.sum_divisors hn, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.geomSum_eq (Nat.prime_of_mem_primeFactors hp).two_le]
    exact Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one p _)
  rw [← hgeom]
  simp_rw [pow_succ, prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
  ac_rfl

lemma full_product (n : ℕ) (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, p) * (∏ p ∈ n.primeFactors, p^(n.factorization p+1)) =
      n * (∏ p ∈ n.primeFactors, p)^2 := by
  simp_rw [pow_succ, prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
  ring

/-- A Nielsen-type bound with the square of the radical retained. -/
theorem weighted_bound (n : ℕ) (ho : Odd n) (hs : OMA.S_oeis_a229110.sigmaFun n = 2*n) :
    n * (∏ p ∈ n.primeFactors, p)^2 < 2^(4^n.primeFactors.card) := by
  have hn : n ≠ 0 := by obtain ⟨m, hm⟩ := ho; omega
  let P := n.primeFactors
  let q := fun p : ℕ => p^(n.factorization p + 1)
  let x : ℕ ⊕ ℕ → ℕ := Sum.elim id q
  let a : ℕ ⊕ ℕ → ℕ := Sum.elim id (fun p => q p - 1)
  let b : ℕ ⊕ ℕ → ℕ := Sum.elim (fun p => p-1) q
  have hp : ∀ p ∈ P, Nat.Prime p := fun _ hi => Nat.prime_of_mem_primeFactors hi
  have h2 : ∀ p ∈ P, p ≠ 2 := by
    rintro p hi rfl
    have hd := Nat.dvd_of_mem_primeFactors hi
    obtain ⟨m, hm⟩ := ho
    omega
  have he (p : ℕ) (hi : p ∈ P) : 0 < n.factorization p := by
    apply Nat.pos_of_ne_zero
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hi
  have hx : ∀ i ∈ P.disjSum P, 1 < x i := by
    rintro (p | p) hi
    · exact (hp p (inl_mem_disjSum.mp hi)).one_lt
    · exact one_lt_pow₀ (hp p (inr_mem_disjSum.mp hi)).one_lt (Nat.succ_ne_zero _)
  have ha : ∀ i ∈ P.disjSum P, x i-1 ≤ a i ∧ a i ≤ x i := by
    rintro (p | p) _
    · exact ⟨Nat.sub_le _ _, le_rfl⟩
    · exact ⟨le_rfl, Nat.sub_le _ _⟩
  have hb : ∀ i ∈ P.disjSum P, x i-1 ≤ b i ∧ b i ≤ x i := by
    rintro (p | p) _
    · exact ⟨le_rfl, Nat.sub_le _ _⟩
    · exact ⟨Nat.sub_le _ _, le_rfl⟩
  have hh := sigma_identity n hn hs
  have ht : ∏ i ∈ P.disjSum P, a i = 2 * ∏ i ∈ P.disjSum P, b i := by
    rw [prod_disjSum, prod_disjSum]
    exact hh
  have hg : ∀ t ⊂ P.disjSum P, ∏ i ∈ t, a i ≠ 2 * ∏ i ∈ t, b i := by
    intro t hs'
    obtain ⟨hsub, hne⟩ := Finset.ssubset_iff_subset_ne.mp hs'
    have hl : t.toLeft ⊆ P := by simpa using toLeft_subset_toLeft hsub
    have hu : t.toRight ⊆ P := by simpa using toRight_subset_toRight hsub
    have ht' : t.toLeft.disjSum t.toRight = t := toLeft_disjSum_toRight
    have hh' : ¬ (t.toLeft = P ∧ t.toRight = P) := fun h =>
      hne (ht'.symm.trans (by rw [h.1, h.2]))
    have h := proper_gap P n.factorization hp h2 he hh _ _ hl hu hh'
    rw [← ht', prod_disjSum, prod_disjSum]
    exact h
  have bound := ratio_bound _ x a b 2 hx ha hb ht hg
  rw [prod_disjSum, card_disjSum, ← two_mul, pow_mul, show (2:ℕ)^2 = 4 by decide] at bound
  rw [← full_product n hn]
  exact bound

/-- Recover the removed prime and its whole power by division. Use a positive
remainder r in [1,d], taking d rather than 0 at an exact division. -/
theorem recover {m s p q : ℕ} (hm : 0 < m) (hp : 1 < p) (hq : p ≤ q)
    (h : s * (q*p-1) = (p-1) * (2*(m*q))) :
    s < 2*m ∧
      let d := 2*m-s
      let r := 2*m-p*d
      (2*m-1)/d = p ∧ 0 < r ∧ r ≤ d ∧ s = q*r := by
  have hq1 := hp.trans_le hq
  have hqp : 1 ≤ q*p := by nlinarith
  have ha : s*(q*p) + 2*m*q = s + p*(2*m*q) := by
    rw [Nat.mul_sub, Nat.sub_mul, mul_one, one_mul, ← mul_assoc 2 m q] at h
    have h₁ := Nat.mul_le_mul_left s hqp
    have h₂ := Nat.mul_le_mul_right (2*m*q) hp.le
    rw [mul_one] at h₁
    rw [one_mul] at h₂
    omega
  have hs : s < 2*m := by
    by_contra! hle
    have hl := Nat.mul_le_mul_right (q*p-1) hle
    rw [h] at hl
    have hv : 2*(m*q) = 2*m*q := by ring
    rw [hv, ← mul_assoc (p-1), mul_comm (p-1) (2*m), mul_assoc (2*m) (p-1)] at hl
    have hl' := Nat.le_of_mul_le_mul_left hl (by omega : 0 < 2*m)
    rw [Nat.sub_mul, one_mul, mul_comm p q] at hl'
    have hbig : 1 < q*p := by nlinarith
    omega
  have hs' : 0 < s := by
    by_contra! hle
    have hzero : s = 0 := by omega
    rw [hzero, zero_mul] at h
    have : 0 < (p-1)*(2*(m*q)) := by
      have : 0 < p-1 := by omega
      positivity
    omega
  let d := 2*m-s
  have hd : 0 < d := by unfold d; omega
  have he : 2*m*q = s + p*d*q := by
    have hc := Nat.sub_add_cancel hs.le
    change d + s = 2*m at hc
    nlinarith only [ha, congrArg (fun z => p*z*q) hc]
  have hlt : p*d < 2*m := by
    by_contra! hle
    have hh := Nat.mul_le_mul_right q hle
    omega
  let r := 2*m-p*d
  have hr : 0 < r := by unfold r; omega
  have hr' : p*d+r = 2*m := Nat.add_sub_of_le hlt.le
  have heq : s = q*r := by
    rw [← hr', add_mul] at he
    rw [mul_comm q r]
    omega
  have hrd : r ≤ d := by
    have hd' : d+s = 2*m := Nat.sub_add_cancel hs.le
    by_contra! hgt
    have hu := Nat.mul_le_mul_right r hq
    have hv := Nat.mul_lt_mul_of_pos_left hgt (show 0 < p-1 by omega)
    rw [Nat.sub_mul, Nat.sub_mul, one_mul, one_mul] at hv
    have hw := Nat.mul_le_mul_right d hp.le
    rw [one_mul] at hw
    have ht := Nat.mul_le_mul_right r hp.le
    rw [one_mul] at ht
    omega
  have hdiv : (2*m-1)/d = p := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [add_mul, one_mul]
      omega
  exact ⟨hs, hdiv, hr, hrd, heq⟩

private lemma sigma_divisor_sum (n : ℕ) (hn : n ≠ 0) :
    OMA.S_oeis_a229110.sigmaFun n = ∑ d ∈ n.divisors, d := by
  have hd : (Icc 1 n).filter (fun d => n % d = 0) = n.divisors := by
    ext d
    rw [mem_filter, mem_Icc, Nat.mem_divisors, ← Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h => ⟨h.2, hn⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero hn),
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h.1⟩, h.1⟩⟩
  rw [OMA.S_oeis_a229110.sigmaFun, hd]

private lemma odd_sigma_square {m : ℕ} (hm : Odd m)
    (hs : ¬ 2 ∣ ∑ d ∈ m.divisors, d) : IsSquare m := by
  have hm0 : m ≠ 0 := by have := Nat.odd_iff.mp hm; omega
  rw [Nat.sum_divisors hm0] at hs
  rw [Nat.prod_primeFactors_pow_factorization hm0]
  refine isSquare_prod _ fun q hq => ?_
  have hodd : Odd q := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have hh : (∑ i ∈ range (m.factorization q+1), q^i) ≡
      (∑ _i ∈ range (m.factorization q+1), 1) [MOD 2] :=
    Nat.ModEq.sum fun i _ => Nat.odd_iff.mp (hodd.pow (n := i))
  rw [sum_const, smul_eq_mul, mul_one, card_range] at hh
  have hn : (m.factorization q+1)%2 ≠ 0 := by
    intro hz
    apply hs
    apply dvd_trans _ (dvd_prod_of_mem (fun r => ∑ i ∈ range (m.factorization r+1), r^i) hq)
    exact Nat.dvd_of_mod_eq_zero (Eq.trans hh hz)
  exact (Nat.even_iff.mpr (show m.factorization q % 2 = 0 by omega)).isSquare_pow q

lemma extract (n : ℕ) (ho : Odd n) (hs : OMA.S_oeis_a229110.sigmaFun n = 2*n) :
    ∃ p e m : ℕ, p.Prime ∧ 0 < e ∧ ¬ p ∣ m ∧ IsSquare m ∧ n = m*p^e ∧
      OMA.S_oeis_a229110.sigmaFun m * (p^(e+1)-1) = (p-1)*(2*n) := by
  have hn : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  rw [sigma_divisor_sum n hn] at hs
  have hd : 2 ∣ ∑ d ∈ n.divisors, d := hs.symm ▸ dvd_mul_right 2 n
  rw [Nat.sum_divisors hn] at hd
  obtain ⟨p, hp, h2⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp hd
  have pp := Nat.prime_of_mem_primeFactors hp
  let e := n.factorization p
  let m := n / p^e
  have hm : m ≠ 0 := (Nat.ordCompl_pos p hn).ne'
  have hprod : n = m*p^e := (Nat.div_mul_cancel (Nat.ordProj_dvd n p)).symm
  have hc : m.Coprime (p^e) := (Nat.coprime_ordCompl pp hn).symm.pow_right e
  have hf : (∑ d ∈ m.divisors, d) * (∑ i ∈ range (e+1), p^i) = 2*n := by
    rw [← ArithmeticFunction.sigma_one_apply, ← ArithmeticFunction.sigma_one_apply_prime_pow pp,
      ← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc.gcd_eq_one,
      ← hprod, ArithmeticFunction.sigma_one_apply]
    exact hs
  have hodd : ¬ 2 ∣ ∑ d ∈ m.divisors, d := by
    intro ht
    have hh : 2 * 2 ∣ 2*n := hf ▸ mul_dvd_mul ht h2
    have hdiv := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hh
    have := Nat.mod_eq_zero_of_dvd hdiv
    have := Nat.odd_iff.mp ho
    omega
  refine ⟨p, e, m, pp, pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp),
    Nat.not_dvd_ordCompl pp hn, odd_sigma_square (ho.of_dvd_nat (Nat.ordCompl_dvd n p)) hodd,
    hprod, ?_⟩
  rw [sigma_divisor_sum m hm, ← hf, Nat.geomSum_eq pp.two_le, mul_left_comm (p-1),
    Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one p _)]

/-- Exact division. The only possible missing factor is the quotient itself. -/
def H1 : Prop := ∀ m : ℕ, Odd m → IsSquare m →
  let s := OMA.S_oeis_a229110.sigmaFun m
  let d := 2*m-s
  s < 2*m → d ∣ s →
    let p := s/d
    Odd p → ¬ p ∣ m →
      m * (∏ a ∈ m.primeFactors, a)^2 * p^3 < 2^(4^(m.primeFactors.card+1)) →
        ¬ p.Prime

/-- Nonzero remainder. One plus the quotient gives the prime. The divisor
sum divided by the remainder would have to be a power of that very prime. -/
def H2 : Prop := ∀ m : ℕ, Odd m → IsSquare m →
  let s := OMA.S_oeis_a229110.sigmaFun m
  let d := 2*m-s
  let p := s/d+1
  let r := s%d
  let q := s/r
  s < 2*m → 0 < r → r ∣ s → p.Prime → Odd p → ¬ p ∣ m →
    m * (∏ a ∈ m.primeFactors, a)^2 * q * p^2 < 2^(4^(m.primeFactors.card+1)) →
      q.primeFactors ≠ {p}

theorem main : H1 → H2 → OMA.R_oeis_a229110_R1.H1 := by
  intro h₁ h₂ n ho hs
  obtain ⟨p, e, m, hp, he, hpm, hsq, hn, heq⟩ := extract n ho hs
  have hw := weighted_bound n ho hs
  have hn0 : n ≠ 0 := by obtain ⟨w, hw⟩ := ho; omega
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => hn0 (by rw [hn, h, zero_mul])
  have hm' := ho.of_dvd_nat (show m ∣ n by rw [hn]; exact dvd_mul_right _ _)
  have hp' := ho.of_dvd_nat (show p ∣ n by
    rw [hn]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ he.ne') _)
  have hq := Nat.le_self_pow he.ne' p
  have hfac : n.primeFactors = insert p m.primeFactors := by
    rw [hn, Nat.primeFactors_mul hm.ne' (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_pow p he.ne', hp.primeFactors, union_comm, singleton_union]
  have hnmem : p ∉ m.primeFactors := fun h => hpm (Nat.dvd_of_mem_primeFactors h)
  rw [hfac, card_insert_of_notMem hnmem, prod_insert hnmem, hn] at hw
  have hw' : m * (∏ a ∈ m.primeFactors, a)^2 * p^e * p^2 <
      2^(4^(m.primeFactors.card+1)) := by
    convert hw using 1
    ring
  rw [pow_succ, hn] at heq
  let s := OMA.S_oeis_a229110.sigmaFun m
  let d := 2*m-s
  let r := 2*m-p*d
  obtain ⟨hl, _, hpos, hle, hpow⟩ := recover hm hp.one_lt hq heq
  change 0 < r at hpos
  change r ≤ d at hle
  change s = p^e*r at hpow
  have hd := hpos.trans_le hle
  have hr : p*d+r = 2*m := by unfold r at hpos ⊢; omega
  have hd' : d+s = 2*m := Nat.sub_add_cancel hl.le
  have hsum : s = r + d*(p-1) := by
    rw [Nat.mul_sub, mul_one, mul_comm d p]
    have := Nat.mul_le_mul_right d hp.one_lt.le
    rw [one_mul] at this
    omega
  rcases lt_or_eq_of_le hle with hlt | hrd
  · have hdiv : s/d+1 = p := by
      rw [hsum, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hlt, zero_add,
        Nat.sub_add_cancel hp.one_lt.le]
    have hmod : s%d = r := by rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hq' : s/r = p^e := Nat.div_eq_of_eq_mul_left hpos hpow
    have h := h₂ m hm' hsq hl
    change 0 < s%d → s%d ∣ s → (s/d+1).Prime → Odd (s/d+1) → ¬ (s/d+1) ∣ m →
      m * (∏ a ∈ m.primeFactors, a)^2 * (s/(s%d)) * (s/d+1)^2 <
        2^(4^(m.primeFactors.card+1)) → (s/(s%d)).primeFactors ≠ {s/d+1} at h
    rw [hmod, hdiv, hq'] at h
    exact h hpos ⟨p^e, hpow.trans (mul_comm _ _)⟩ hp hp' hpm hw'
      (by rw [Nat.primeFactors_pow p he.ne', hp.primeFactors])
  · have hsd : s = p*d := by omega
    have hdiv : s/d = p := Nat.div_eq_of_eq_mul_left hd hsd
    have he1 : p^e = p := Nat.mul_right_cancel hd (by rw [← hrd, ← hpow, hsd, hrd])
    have h := h₁ m hm' hsq hl (show d ∣ s from ⟨p, hsd.trans (mul_comm _ _)⟩)
    change Odd (s/d) → ¬ s/d ∣ m →
      m * (∏ a ∈ m.primeFactors, a)^2 * (s/d)^3 <
        2^(4^(m.primeFactors.card+1)) → ¬ (s/d).Prime at h
    rw [hdiv] at h
    apply h hp' hpm _ hp
    rw [he1, mul_assoc _ p, ← pow_succ'] at hw'
    exact hw'

end OMA.R_oeis_a229110_R1_H1_R3
