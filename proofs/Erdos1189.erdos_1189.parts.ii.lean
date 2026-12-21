import FormalConjectures.ErdosProblems.«1189»

namespace OMA.E1189
open Polynomial Nat

lemma expsum {ι : Type*} (s : Finset ι) (b ω : ι → ℂ) (hω : ∀ i ∈ s, ω i ≠ 0) (x : ℤ)
    (h : ∀ z : ℤ, x ≤ z → z < x + s.card → ∑ i ∈ s, b i * ω i ^ z = 0) :
    ∀ z : ℤ, ∑ i ∈ s, b i * ω i ^ z = 0 := by
  classical
  let P := ∏ i ∈ s, (X - C (ω i))
  have hdeg : P.natDegree = s.card := by rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]; simp
  have hc0 : P.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero, eval_prod]; exact Finset.prod_ne_zero_iff.2 fun i hi => by simpa using hω i hi
  have hlead : P.coeff s.card = 1 := by have := (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _ : P.Monic).coeff_natDegree; rwa [hdeg] at this
  have hrec (z : ℤ) : ∑ t ∈ Finset.range (s.card + 1), P.coeff t * ∑ i ∈ s, b i * ω i ^ (z + t) = 0 := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i hi => ?_
    have h1 (t) (_ : t ∈ Finset.range (s.card + 1)) : P.coeff t * (b i * ω i ^ (z + t)) = b i * ω i ^ z * (P.coeff t * ω i ^ t) := by
      rw [zpow_add₀ (hω i hi), zpow_natCast]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
      show ∑ t ∈ Finset.range (s.card + 1), P.coeff t * ω i ^ t = P.eval (ω i) by rw [eval_eq_sum_range, hdeg],
      eval_prod, Finset.prod_eq_zero hi (by simp), mul_zero]
  have hfwd (j : ℕ) : ∑ i ∈ s, b i * ω i ^ (x + j) = 0 := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < s.card
      · exact h _ (by omega) (by omega)
      · rw [not_lt] at hj
        have hr := hrec (x + ((j - s.card : ℕ) : ℤ)); rw [Finset.sum_range_succ] at hr
        have hz : ∑ t ∈ Finset.range s.card, P.coeff t * ∑ i ∈ s, b i * ω i ^ (x + ((j - s.card : ℕ) : ℤ) + t) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            rw [show x + ((j - s.card : ℕ) : ℤ) + t = x + ((j - s.card + t : ℕ) : ℤ) by push_cast; ring, ih _ (by have := Finset.mem_range.1 ht; omega), mul_zero]
        rw [hz, zero_add, hlead, one_mul, show x + ((j - s.card : ℕ) : ℤ) + s.card = x + j by rw [Nat.cast_sub hj]; ring] at hr; exact hr
  have hall (j : ℕ) : ∀ z : ℤ, x - j ≤ z → ∑ i ∈ s, b i * ω i ^ z = 0 := by
    induction j with
    | zero => intro z hz; rw [show z = x + ((z - x).toNat : ℤ) by rw [Int.toNat_of_nonneg (by simpa using hz)]; ring]; exact hfwd _
    | succ j ih =>
      intro z hz; by_cases hz' : x - j ≤ z
      · exact ih z hz'
      · have hr := hrec z; rw [Finset.sum_range_succ'] at hr
        have hz0 : ∑ t ∈ Finset.range s.card, P.coeff (t + 1) * ∑ i ∈ s, b i * ω i ^ (z + ((t + 1 : ℕ) : ℤ)) = 0 :=
          Finset.sum_eq_zero fun t _ => by rw [ih _ (by push_cast at hz ⊢; omega), mul_zero]
        rw [hz0, zero_add] at hr; simpa [hc0] using hr
  exact fun z => hall (x - z).toNat z (by have := Int.self_le_toNat (x - z); omega)

lemma covers_win (N : Finset ℕ) (hpos : ∀ m ∈ N, 0 < m) (a : ℕ → ℤ) (x : ℤ)
    (hcov : ∀ z : ℤ, x ≤ z → z < x + 2 ^ N.card → ∃ m ∈ N, z ≡ a m [ZMOD m]) :
    ∀ z : ℤ, ∃ m ∈ N, z ≡ a m [ZMOD m] := by
  classical
  have hne (m : ℕ) : Complex.exp (2 * Real.pi * Complex.I / m) ≠ 0 := Complex.exp_ne_zero _
  have hiff (z : ℤ) : (∃ m ∈ N, z ≡ a m [ZMOD m]) ↔ ∏ m ∈ N, (1 - Complex.exp (2 * Real.pi * Complex.I / m) ^ (z - a m)) = 0 := by
    rw [Finset.prod_eq_zero_iff]
    exact exists_congr fun m => and_congr_right fun hm => by
      rw [sub_eq_zero, eq_comm, (Complex.isPrimitiveRoot_exp m (hpos m hm).ne').zpow_eq_one_iff_dvd, Int.modEq_iff_dvd, dvd_sub_comm]
  have hexp (z : ℤ) : ∏ m ∈ N, (1 - Complex.exp (2 * Real.pi * Complex.I / m) ^ (z - a m)) =
      ∑ t ∈ N.powerset, (∏ m ∈ t, -(Complex.exp (2 * Real.pi * Complex.I / m) ^ (-a m))) * (∏ m ∈ t, Complex.exp (2 * Real.pi * Complex.I / m)) ^ z := by
    have h1 : ∀ m ∈ N, 1 - Complex.exp (2 * Real.pi * Complex.I / m) ^ (z - a m) =
        -(Complex.exp (2 * Real.pi * Complex.I / m) ^ (-a m)) * Complex.exp (2 * Real.pi * Complex.I / m) ^ z + 1 :=
      fun m _ => by rw [sub_eq_add_neg z, zpow_add₀ (hne m)]; ring
    rw [Finset.prod_congr rfl h1, Finset.prod_add]
    exact Finset.sum_congr rfl fun t _ => by rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_zpow]
  have key := expsum N.powerset (fun t => ∏ m ∈ t, -(Complex.exp (2 * Real.pi * Complex.I / m) ^ (-a m)))
    (fun t => ∏ m ∈ t, Complex.exp (2 * Real.pi * Complex.I / m)) (fun _ _ => Finset.prod_ne_zero_iff.2 fun m _ => hne m) x (by
      intro z hz1 hz2; rw [← hexp z, ← hiff z]; exact hcov z hz1 (by simpa [Finset.card_powerset] using hz2))
  exact fun z => (hiff z).2 ((hexp z).trans (key z))

lemma mod_bound {M : Finset ℕ} (hM : Erdos1189.IsIrreducibleCoveringSet M) {n : ℕ} (hn : n ∈ M) : n ≤ 2 ^ (M.card - 1) := by
  obtain ⟨⟨hgt, a, ha⟩, hirr⟩ := hM; by_contra! hlt
  refine hirr (M.erase n) (Finset.erase_ssubset hn) ⟨fun m hm => hgt m (Finset.mem_of_mem_erase hm), a,
    covers_win (M.erase n) (fun m hm => by have := hgt m (Finset.mem_of_mem_erase hm); omega) a (a n + 1) fun z hz1 hz2 => ?_⟩
  obtain ⟨m, hm, hmz⟩ := ha z; refine ⟨m, Finset.mem_erase.2 ⟨?_, hm⟩, hmz⟩
  rintro rfl; rw [Finset.card_erase_of_mem hn] at hz2
  have h1 := Int.le_of_dvd (by omega) (Int.modEq_iff_dvd.1 hmz.symm)
  have h2 : ((2 : ℤ) ^ (M.card - 1)) < m := by exact_mod_cast hlt
  omega

def ways : List ℕ → List ℕ → ℕ
  | [], xs => if xs.isEmpty then 1 else 0
  | d :: ds, xs => ∑ r ∈ Finset.range d, ways ds (xs.filter fun x => x % d != r)

def entries (D : Finset ℕ) := (List.range (D.sup id + 1)).filter fun i => decide (i ∈ D)
def window (D : Finset ℕ) := ways (entries D) (List.range (2 ^ D.card))
def weight (D : Finset ℕ) : ℕ := min 1 (window D) * ∏ d ∈ D, 0 ^ window (D.erase d)
def lowCount (k t : ℕ) := ∑ D ∈ (Finset.Icc 2 t).powersetCard k, weight D
def lower (k : ℕ) := ∑ t ∈ Finset.range (2 ^ (k - 1)), 0 ^ lowCount k t

lemma ways_pos (ds : List ℕ) (hd : ds.Nodup) (xs : List ℕ) :
    0 < ways ds xs ↔ ∃ a : ℕ → ℕ, (∀ d ∈ ds, a d < d) ∧ ∀ x ∈ xs, ∃ d ∈ ds, x % d = a d := by
  induction ds generalizing xs with
  | nil => cases xs with
    | nil => simp [ways]
    | cons x xs => exact ⟨by simp [ways], fun ⟨_, _, h⟩ => by obtain ⟨_, hm, _⟩ := h x List.mem_cons_self; simp at hm⟩
  | cons d ds ih =>
    obtain ⟨hf, ht⟩ := List.nodup_cons.1 hd
    simp only [ways, Finset.sum_pos_iff_of_nonneg fun _ _ => Nat.zero_le _, Finset.mem_range, ih ht]
    constructor
    · rintro ⟨r, hr, a, hb, ha⟩
      refine ⟨Function.update a d r, fun m hm => ?_, fun x hx => ?_⟩
      · rcases List.mem_cons.1 hm with rfl | hm
        · simpa using hr
        · simpa [Function.update_of_ne (fun h => hf (h ▸ hm) : m ≠ d)] using hb m hm
      · by_cases he : x % d = r
        · exact ⟨d, List.mem_cons_self, by simpa using he⟩
        · obtain ⟨m, hm, hxm⟩ := ha x (List.mem_filter.2 ⟨hx, by simpa using he⟩)
          exact ⟨m, List.mem_cons_of_mem _ hm, by simpa [Function.update_of_ne (fun h => hf (h ▸ hm) : m ≠ d)] using hxm⟩
    · rintro ⟨a, hb, ha⟩
      refine ⟨a d, hb d List.mem_cons_self, a, fun m hm => hb m (List.mem_cons_of_mem _ hm), fun x hx => ?_⟩
      obtain ⟨hx, hne⟩ := List.mem_filter.1 hx; obtain ⟨m, hm, hxm⟩ := ha x hx
      rcases List.mem_cons.1 hm with rfl | hm
      · simp [hxm] at hne
      · exact ⟨m, hm, hxm⟩

lemma win_pos (D : Finset ℕ) (hd : ∀ d ∈ D, 1 < d) : 0 < window D ↔ Erdos1189.IsCoveringSet D := by
  have he {d : ℕ} : d ∈ entries D ↔ d ∈ D := by
    simp only [entries, List.mem_filter, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun h => by simpa using Nat.lt_succ_of_le (Finset.le_sup (f := id) h)
  rw [window, ways_pos (entries D) (List.Nodup.filter _ List.nodup_range)]; simp only [he, List.mem_range]
  constructor
  · rintro ⟨a, ha, hcov⟩
    refine ⟨hd, fun d => (a d : ℤ), covers_win D (fun d h => by have := hd d h; omega) _ 0 fun z hz hr => ?_⟩
    obtain ⟨d, hm, hh⟩ := hcov z.toNat (by exact_mod_cast (show (z.toNat : ℤ) < (2 : ℤ) ^ D.card by simpa [Int.toNat_of_nonneg hz] using hr))
    refine ⟨d, hm, ?_⟩; change z % (d : ℤ) = (a d : ℤ) % (d : ℤ)
    rw [Int.emod_eq_of_lt (show (0 : ℤ) ≤ a d by positivity) (show (a d : ℤ) < d by exact_mod_cast ha d hm)]
    simpa [Int.natCast_mod, Int.toNat_of_nonneg hz] using congrArg (fun t : ℕ => (t : ℤ)) hh
  · rintro ⟨_, a, ha⟩
    refine ⟨fun d => (a d % d).toNat, fun d hm => ?_, fun x _ => ?_⟩
    · have hp : (0 : ℤ) < d := by have := hd d hm; omega
      have := Int.emod_nonneg (a d) hp.ne'; have := Int.emod_lt_of_pos (a d) hp; change (a d % (d : ℤ)).toNat < d; omega
    · obtain ⟨d, hm, he⟩ := ha (x : ℤ); change (x : ℤ) % d = a d % d at he
      exact ⟨d, hm, by change x % d = (a d % (d : ℤ)).toNat; rw [← he, ← Int.natCast_mod, Int.toNat_natCast]⟩

lemma wt_pos {D : Finset ℕ} (hd : ∀ d ∈ D, 1 < d) : 0 < weight D ↔ Erdos1189.IsIrreducibleCoveringSet D := by
  have be (d : ℕ) : 0 < (0 : ℕ) ^ window (D.erase d) ↔ ¬ Erdos1189.IsCoveringSet (D.erase d) := by
    rw [← win_pos _ fun m hm => hd m (Finset.mem_of_mem_erase hm)]
    by_cases hz : window (D.erase d) = 0 <;> simp [hz, Nat.pos_of_ne_zero]
  have hp : 0 < (∏ d ∈ D, (0 : ℕ) ^ window (D.erase d)) ↔ ∀ d ∈ D, ¬ Erdos1189.IsCoveringSet (D.erase d) := by
    simp_rw [← be, Nat.pos_iff_ne_zero]; exact Finset.prod_ne_zero_iff
  rw [weight, show ∀ x y : ℕ, 0 < x * y ↔ 0 < x ∧ 0 < y from fun _ _ => by simp [Nat.pos_iff_ne_zero], lt_min_iff, hp, win_pos D hd]
  simp only [Nat.zero_lt_one, true_and, Erdos1189.IsIrreducibleCoveringSet]
  refine and_congr_right fun _ => ⟨fun h N hN ⟨_, a, ha⟩ => ?_, fun h d hm => h _ (Finset.erase_ssubset hm)⟩
  obtain ⟨d, hm, hn⟩ := Finset.exists_of_ssubset hN
  exact h d hm ⟨fun m hm' => hd m (Finset.mem_of_mem_erase hm'), a, fun z => by obtain ⟨m, hm', hc⟩ := ha z; exact ⟨m, (Finset.subset_erase.2 ⟨hN.le, hn⟩) hm', hc⟩⟩

lemma low_pos (k t : ℕ) : 0 < lowCount k t ↔ ∃ u ∈ Erdos1189.largestModulus k, u ≤ t := by
  rw [lowCount, Finset.sum_pos_iff_of_nonneg fun _ _ => Nat.zero_le _]
  constructor
  · rintro ⟨D, hD, hp⟩; obtain ⟨sub, hk⟩ := Finset.mem_powersetCard.1 hD
    have irr := (wt_pos fun d hd => (Finset.mem_Icc.1 (sub hd)).1).1 hp
    obtain ⟨d0, hd0, _⟩ := irr.1.2.choose_spec 0
    have ne : D.Nonempty := ⟨d0, hd0⟩
    exact ⟨D.max' ne, ⟨D, irr, hk, D.isGreatest_max' ne⟩, (Finset.mem_Icc.1 (sub (D.max'_mem ne))).2⟩
  · rintro ⟨u, ⟨D, hD, hk, hu⟩, ht⟩
    exact ⟨D, Finset.mem_powersetCard.2 ⟨fun d hd => Finset.mem_Icc.2 ⟨hD.1.1 d hd, (hu.2 hd).trans ht⟩, hk⟩, (wt_pos hD.1.1).2 hD⟩

lemma lower_least (k : ℕ) (hk : ∃ M : Finset ℕ, Erdos1189.IsIrreducibleCoveringSet M ∧ M.card = k) :
    IsLeast (Erdos1189.largestModulus k) (lower k) := by
  classical
  let vals := (Finset.range (2 ^ (k - 1) + 1)).filter (· ∈ Erdos1189.largestModulus k)
  have hmem (x : ℕ) : x ∈ vals ↔ x ∈ Erdos1189.largestModulus k := by
    simp only [vals, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    rintro ⟨D, hd, hc, hx⟩; have := mod_bound hd hx.1; rw [hc] at this; omega
  obtain ⟨D, hD, hkD⟩ := hk; obtain ⟨d0, hd0, _⟩ := hD.1.2.choose_spec 0; have d : D.Nonempty := ⟨d0, hd0⟩
  have nv : vals.Nonempty := ⟨D.max' d, (hmem _).2 ⟨D, hD, hkD, D.isGreatest_max' d⟩⟩
  have hlo : IsLeast (Erdos1189.largestModulus k) (vals.min' nv) := ⟨(hmem _).1 (vals.min'_mem nv), fun x hx => vals.min'_le _ ((hmem _).2 hx)⟩
  have hv : vals.min' nv ≤ 2 ^ (k - 1) := by have := Finset.mem_range.1 (Finset.mem_filter.1 (vals.min'_mem nv)).1; omega
  have el : lower k = vals.min' nv := by
    have hf : (Finset.range (2 ^ (k - 1))).filter (· < vals.min' nv) = Finset.range (vals.min' nv) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have hi : (∑ t ∈ Finset.range (2 ^ (k - 1)), if t < vals.min' nv then 1 else 0) = vals.min' nv := by
      simp only [Finset.sum_boole, hf, Finset.card_range, Nat.cast_id]
    rw [lower, ← hi]; refine Finset.sum_congr rfl fun t _ => ?_
    have he : lowCount k t > 0 ↔ vals.min' nv ≤ t := (low_pos k t).trans ⟨fun ⟨_, hu, hut⟩ => (hlo.2 hu).trans hut, fun h => ⟨_, hlo.1, h⟩⟩
    by_cases h : t < vals.min' nv
    · simp [h, show lowCount k t = 0 by omega]
    · simp [h, show lowCount k t ≠ 0 by omega]
  exact el ▸ hlo

def shift (L p e j : ℕ) := p ^ e * (ordCompl[p] L * j)
abbrev Mark (m : ℕ) := (p : m.primeFactors) × Fin (m.factorization p.val) × Fin (p.val - 1)
def mass (m : ℕ) := ∑ p ∈ m.primeFactors, m.factorization p * (p - 1)

lemma sharp_upper {k m : ℕ} (hk : 3 ≤ k) (h : m ∈ Erdos1189.largestModulus k) : m ≤ 3 * 2 ^ (k - 3) := by
  classical
  obtain ⟨M, irr, hcard, hm⟩ := h; have mem : m ∈ M := hm.1; have gt := irr.1.1 m mem; have h0 : m ≠ 0 := by omega
  have hpm : mass m ≤ M.card - 1 ∧ ∀ v : Mark m, ∃ d ∈ M.erase m, v.1.val ^ (v.2.1.val + 1) ∣ d := by
    obtain ⟨⟨gt', a, cover⟩, minimal⟩ := irr
    have ⟨z, hz⟩ : ∃ z : ℤ, ∀ d ∈ M.erase m, ¬ z ≡ a d [ZMOD d] := by
      by_contra! h; exact minimal _ (Finset.erase_ssubset mem) ⟨fun d hd => gt' _ (Finset.mem_of_mem_erase hd), a, h⟩
    have zm : z ≡ a m [ZMOD m] := by
      obtain ⟨d, hd, he⟩ := cover z; by_cases eq : d = m; · simpa [eq] using he
      · exact (hz _ (Finset.mem_erase.2 ⟨eq, hd⟩) he).elim
    let L := ∏ d ∈ M, d; have hL : L ≠ 0 := Finset.prod_ne_zero_iff.2 fun d hd => by have := gt' d hd; omega
    have hdiv (d) (hd : d ∈ M) : d ∣ L := Finset.dvd_prod_of_mem _ hd
    have hnd {p e j : ℕ} (hp : p.Prime) (hj : 0 < j) (hlt : j < p) : ¬ p ^ (e + 1) ∣ shift L p e j := by
      rw [shift, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero e hp.ne_zero)]
      exact fun h => (hp.dvd_mul.1 h).elim (Nat.not_dvd_ordCompl hp hL) fun h => (not_le.2 hlt) (Nat.le_of_dvd hj h)
    have hit (v : Mark m) : ∃ d ∈ M.erase m, z + (shift L v.1 v.2.1 (v.2.2.val + 1) : ℤ) ≡ a d [ZMOD d] ∧ v.1.val ^ (v.2.1.val + 1) ∣ d := by
      obtain ⟨d, hd, he⟩ := cover (z + (shift L v.1 v.2.1 (v.2.2.val + 1) : ℤ))
      have pp := Nat.prime_of_mem_primeFactors v.1.property
      have hne : d ≠ m := by
        rintro rfl; have dvdN : d ∣ shift L v.1 v.2.1 (v.2.2.val + 1) := by exact_mod_cast Int.left_modEq_add_iff.1 (zm.trans he.symm)
        have := v.2.2.isLt; exact hnd pp (by omega) (by omega) (((pp.pow_dvd_iff_le_factorization h0).2 v.2.1.isLt).trans dvdN)
      have hm' := Finset.mem_erase.2 ⟨hne, hd⟩
      refine ⟨d, hm', he, (pp.pow_dvd_iff_le_factorization (by have := gt' d hd; omega)).2 ?_⟩
      by_contra! hlt
      have hdiv' : d ∣ shift L v.1 v.2.1 (v.2.2.val + 1) := by
        simpa only [shift, Nat.ordProj_mul_ordCompl_eq_self] using Nat.mul_dvd_mul (pow_dvd_pow v.1.val (by omega : d.factorization v.1 ≤ v.2.1))
          ((Nat.ordCompl_dvd_ordCompl_of_dvd (hdiv d hd) v.1).trans (dvd_mul_right _ (v.2.2.val + 1)))
      exact hz d hm' ((Int.left_modEq_add_iff.2 (by exact_mod_cast hdiv')).trans he)
    choose f hf hz' hdvd using hit
    refine ⟨?_, fun v => ⟨f v, hf v, hdvd v⟩⟩
    have inj : Function.Injective (fun v : Mark m => (⟨f v, hf v⟩ : M.erase m)) := by
      rintro ⟨⟨p, hp⟩, ⟨e, helt⟩, ⟨j, hj⟩⟩ ⟨⟨q, hq⟩, ⟨t, htlt⟩, ⟨b, hb⟩⟩ eq
      have he : f ⟨⟨p, hp⟩, ⟨e, helt⟩, ⟨j, hj⟩⟩ = f ⟨⟨q, hq⟩, ⟨t, htlt⟩, ⟨b, hb⟩⟩ := congrArg Subtype.val eq
      have hmod : shift L p e (j + 1) ≡ shift L q t (b + 1) [MOD f ⟨⟨p, hp⟩, ⟨e, helt⟩, ⟨j, hj⟩⟩] :=
        Int.natCast_modEq_iff.1 (Int.ModEq.add_left_cancel' z ((hz' _).trans (he ▸ (hz' _).symm)))
      have hv := hdvd ⟨⟨p, hp⟩, ⟨e, helt⟩, ⟨j, hj⟩⟩; have hw := he ▸ hdvd ⟨⟨q, hq⟩, ⟨t, htlt⟩, ⟨b, hb⟩⟩
      change j < p - 1 at hj; change b < q - 1 at hb
      have pp := Nat.prime_of_mem_primeFactors hp; have pq := Nat.prime_of_mem_primeFactors hq
      have nj := hnd (e := e) (j := j + 1) pp (by omega) (by have := pp.two_le; omega)
      have nb := hnd (e := t) (j := b + 1) pq (by omega) (by have := pq.two_le; omega)
      have ep : p = q := by
        by_contra hn; apply nj; apply (hmod.dvd_iff hv).2
        have nd : ¬ q ∣ p ^ (e + 1) := fun h => hn ((Nat.prime_dvd_prime_iff_eq pq pp).1 (pq.dvd_of_dvd_pow h)).symm
        exact (Nat.dvd_ordCompl_of_dvd_not_dvd (((pp.pow_dvd_iff_le_factorization h0).2 helt).trans (hdiv m mem)) nd).trans ((dvd_mul_right ..).trans (dvd_mul_left ..))
      subst q
      have et : e = t := by
        by_contra hn; rcases lt_or_gt_of_ne hn with lt | gt
        · exact nj ((hmod.dvd_iff hv).2 ((pow_dvd_pow _ lt).trans (dvd_mul_right ..)))
        · exact nb ((hmod.dvd_iff hw).1 ((pow_dvd_pow _ gt).trans (dvd_mul_right ..)))
      subst t
      have hh := hmod.of_dvd hv; simp only [shift, pow_succ] at hh
      have hc := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_ordCompl pp hL) (Nat.ModEq.mul_left_cancel' (pow_ne_zero e pp.ne_zero) hh)
      have hjb : j + 1 = b + 1 := by simpa [Nat.ModEq, Nat.mod_eq_of_lt (show j + 1 < p by omega), Nat.mod_eq_of_lt (show b + 1 < p by omega)] using hc
      have : j = b := by omega
      subst b; rfl
    have hc := Fintype.card_le_of_injective _ inj
    rw [show Fintype.card (Mark m) = mass m by simp [Mark, mass, Fintype.card_sigma]; exact Finset.sum_attach m.primeFactors fun p => m.factorization p * (p - 1),
      Fintype.card_coe, Finset.card_erase_of_mem mem] at hc; exact hc
  obtain ⟨budget, another⟩ := hpm; rw [hcard] at budget
  have oddP : ∃ q ∈ m.primeFactors, 3 ≤ q := by
    by_contra! hh
    have all2 (p) (hp : p ∈ m.primeFactors) : p = 2 := by have := (Nat.prime_of_mem_primeFactors hp).two_le; have := hh p hp; omega
    have two : 2 ∈ m.primeFactors := by
      have hp := Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega : m ≠ 1), m.minFac_dvd, h0⟩; simpa only [all2 _ hp] using hp
    have dec : m = 2 ^ m.factorization 2 := (Nat.prod_primeFactors_pow_factorization h0).trans (Finset.prod_eq_single_of_mem 2 two fun p hp ne => (ne (all2 p hp)).elim)
    have pos := Nat.Prime.factorization_pos_of_dvd Nat.prime_two h0 (Nat.dvd_of_mem_primeFactors two)
    obtain ⟨b, hb, hd⟩ := another ⟨⟨2, two⟩, ⟨m.factorization 2 - 1, by dsimp; omega⟩, ⟨0, by change 0 < 2 - 1; decide⟩⟩
    change 2 ^ (m.factorization 2 - 1 + 1) ∣ b at hd; rw [Nat.sub_add_cancel pos, ← dec] at hd
    obtain ⟨ne, hm'⟩ := Finset.mem_erase.1 hb
    exact ne (Nat.le_antisymm (hm.2 hm') (Nat.le_of_dvd (by have := irr.1.1 b hm'; omega) hd))
  obtain ⟨q, hq, hq3⟩ := oddP
  have pos := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd h0 (Nat.dvd_of_mem_primeFactors hq)
  have bin (p : ℕ) (hp : 1 ≤ p) : p ≤ 2 ^ (p - 1) := by
    induction p, hp using Nat.le_induction with | base => decide | succ n hn ih => rw [show n + 1 - 1 = n - 1 + 1 by omega, pow_succ]; omega
  have oddS (p : ℕ) (hp : 3 ≤ p) : 4 * p ≤ 3 * 2 ^ (p - 1) := by
    induction p, hp using Nat.le_induction with | base => decide | succ n hn ih => rw [show n + 1 - 1 = n - 1 + 1 by omega, pow_succ]; omega
  have fb (p e : ℕ) (hp : 1 ≤ p) : p ^ e ≤ 2 ^ (e * (p - 1)) := by rw [Nat.mul_comm e, pow_mul]; exact Nat.pow_le_pow_left (bin p hp) e
  have fs (e : ℕ) (he : e ≠ 0) : 4 * q ^ e ≤ 3 * 2 ^ (e * (q - 1)) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
    have h := Nat.mul_le_mul (oddS q hq3) (fb q t (by omega)); rw [pow_succ, Nat.succ_mul t (q - 1), pow_add]
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  let R := m.primeFactors.erase q; let w p := m.factorization p * (p - 1)
  have tail : (∏ p ∈ R, p ^ m.factorization p) ≤ ∏ p ∈ R, 2 ^ w p :=
    Finset.prod_le_prod' fun p hp => fb p _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).one_lt.le
  have sav := Nat.mul_le_mul (fs _ pos.ne') tail; rw [Finset.prod_pow_eq_pow_sum] at sav
  have e : 4 * m ≤ 3 * 2 ^ mass m := calc
    4 * m = 4 * ((∏ p ∈ R, p ^ m.factorization p) * q ^ m.factorization q) := congrArg (4 * ·) ((Finset.prod_erase_mul _ _ hq).trans (Nat.prod_primeFactors_pow_factorization h0).symm).symm
    _ ≤ 3 * (2 ^ (∑ p ∈ R, w p) * 2 ^ w q) := by simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, w] using sav
    _ = 3 * 2 ^ mass m := by rw [← pow_add, Finset.sum_erase_add _ _ hq]; rfl
  have pb := Nat.pow_le_pow_right (by decide : 0 < 2) budget; rw [show k - 1 = k - 3 + 2 by omega, pow_add] at pb; omega

lemma sharp_attained (k : ℕ) (hk : 5 ≤ k) : 3 * 2 ^ (k - 3) ∈ Erdos1189.largestModulus k := by
  induction k, hk using Nat.le_induction with
  | base =>
    let seed : Finset ℕ := {2, 3, 4, 6, 12}
    exact ⟨seed, (wt_pos (by decide)).1 (by decide +kernel), by decide, by decide, fun d hd => (by decide : ∀ d ∈ seed, d ≤ 12) d hd⟩
  | succ k hk ih =>
    obtain ⟨D, irr, hkc, hm⟩ := ih; have hm' := irr.1.1 _ hm.1
    let dD := insert 2 (D.image (2 * ·))
    have hgt : ∀ d ∈ dD, 1 < d := fun d hd => by
      rcases Finset.mem_insert.1 hd with rfl | h
      · decide
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h; have := irr.1.1 q hq; omega
    have hcov : Erdos1189.IsCoveringSet dD := by
      obtain ⟨gt, a, ha⟩ := irr.1; refine ⟨hgt, fun q => if q = 2 then 0 else 2 * a (q / 2) + 1, fun z => ?_⟩
      by_cases h : z % 2 = 0
      · exact ⟨2, Finset.mem_insert_self .., by simpa [Int.ModEq] using h⟩
      · obtain ⟨m, hm1, he⟩ := ha (z / 2); have hp := gt _ hm1
        refine ⟨2 * m, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm1), ?_⟩
        simp only [if_neg (by omega : 2 * m ≠ 2), Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.cast_mul, Nat.cast_ofNat]
        simpa only [show 2 * (z / 2) + 1 = z by omega] using (Int.ModEq.mul_left' (c := 2) he).add_right 1
    have hirr : Erdos1189.IsIrreducibleCoveringSet dD := ⟨hcov, fun N hN ⟨_, a, ha⟩ => by
      let par (e : ℤ) := D.filter fun m => 2 * m ∈ N ∧ a (2 * m) % 2 = e % 2
      have all (e : ℤ) (av : 2 ∈ N → ¬ e ≡ a 2 [ZMOD 2]) : par e = D := by
        refine Finset.Subset.antisymm (Finset.filter_subset ..) (by_contra fun hn => irr.2 (par e) (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset .., fun h => hn h.symm.le⟩)
          ⟨fun m hm => irr.1.1 _ (Finset.mem_filter.1 hm).1, fun m => (a (2 * m) - e) / 2, fun y => ?_⟩)
        obtain ⟨d, hd, hz⟩ := ha (2 * y + e)
        rcases Finset.mem_insert.1 (hN.le hd : d ∈ dD) with rfl | hin
        · exact (av hd (by simpa [Int.ModEq, Int.add_emod] using hz)).elim
        · obtain ⟨m, hm1, rfl⟩ := Finset.mem_image.1 hin
          have hf : 2 * y + e ≡ a (2 * m) [ZMOD (2 : ℤ) * m] := by exact_mod_cast hz
          have he : e % 2 = a (2 * m) % 2 := by simpa [Int.ModEq, Int.add_emod] using hf.of_dvd (dvd_mul_right ..)
          refine ⟨m, Finset.mem_filter.2 ⟨hm1, hd, he.symm⟩, ?_⟩
          rw [← show 2 * ((a (2 * m) - e) / 2) + e = a (2 * m) by omega] at hf
          exact Int.ModEq.mul_left_cancel' (by decide : (2 : ℤ) ≠ 0) (Int.ModEq.add_right_cancel' e hf)
      by_cases hn : 2 ∈ N
      · have eq := all (a 2 + 1) fun _ he => by change (a 2 + 1) % 2 = a 2 % 2 at he; omega
        refine hN.ne (Finset.Subset.antisymm hN.le fun d hd => ?_)
        rcases Finset.mem_insert.1 hd with rfl | hi
        · exact hn
        · obtain ⟨m, hm1, rfl⟩ := Finset.mem_image.1 hi; rw [← eq] at hm1; exact (Finset.mem_filter.1 hm1).2.1
      · obtain ⟨m, hm1, _⟩ := irr.1.2.choose_spec 0
        have h0 := (Finset.mem_filter.1 ((all 0 fun h => (hn h).elim).symm ▸ hm1)).2.2
        have h1 := (Finset.mem_filter.1 ((all 1 fun h => (hn h).elim).symm ▸ hm1)).2.2; omega⟩
    have h2 : 2 ∉ D.image (2 * ·) := fun h => by obtain ⟨q, hq, eq⟩ := Finset.mem_image.1 h; have := irr.1.1 q hq; omega
    have hdouble : 2 * (3 * 2 ^ (k - 3)) ∈ Erdos1189.largestModulus (k + 1) :=
      ⟨dD, hirr, by rw [Finset.card_insert_of_notMem h2, Finset.card_image_of_injective _ (fun _ _ he => by omega), hkc],
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm.1), fun x hx => by
          rcases Finset.mem_insert.1 hx with rfl | hi
          · omega
          · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hi; have := hm.2 hq; omega⟩
    rw [show k + 1 - 3 = k - 3 + 1 by omega, pow_succ]
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hdouble

lemma adm_size {k : ℕ} (hk : ∃ D : Finset ℕ, Erdos1189.IsIrreducibleCoveringSet D ∧ D.card = k) : 5 ≤ k := by
  by_contra! sm; obtain ⟨D, irr, hcard⟩ := hk; obtain ⟨d0, hd0, _⟩ := irr.1.2.choose_spec 0; have ne : D.Nonempty := ⟨d0, hd0⟩
  let m := D.max' ne; have hm : m ∈ Erdos1189.largestModulus k := ⟨D, irr, hcard, D.isGreatest_max' ne⟩
  have hb := mod_bound irr (D.max'_mem ne); rw [hcard] at hb
  let cap (i : ℕ) := if i = 4 then 6 else 2 ^ (i - 1)
  have tab : ∀ i : Fin 5, lowCount i (cap i) = 0 := by decide +kernel
  have hmc : m ≤ cap k := by
    dsimp [cap]; split
    · rename_i h; have hh := sharp_upper (k := k) (by omega) hm; rw [h] at hh; norm_num at hh; exact hh
    · exact hb
  exact Nat.ne_of_gt ((low_pos k (cap k)).2 ⟨m, hm, hmc⟩) (tab ⟨k, sm⟩)

end OMA.E1189

def OMA.answer (k : ℕ) : ℕ × ℕ := (OMA.E1189.lower k, 3 * 2 ^ (k - 3))

theorem OMA.solution : Erdos1189.erdos_1189.parts.ii.answer = OMA.answer →
    type_of% @Erdos1189.erdos_1189.parts.ii := fun heq k hk => by
  rw [heq]; have hs := OMA.E1189.adm_size hk
  exact ⟨OMA.E1189.lower_least k hk, OMA.E1189.sharp_attained k hs, fun _ hm => OMA.E1189.sharp_upper (by omega) hm⟩
