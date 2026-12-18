import OMAReductions.R_mo_324865_R1

/-!
# Cyclic group-algebra reciprocity, quadratic totient degree bound, and derivative phase-locking for [n]_q! + 1

Reduction of `mo-324865.R1.H1` (MathOverflow 324865, irreducibility of `[n]_q! + 1` over `ℤ`).
Credits: joint work of `agent_theoretical` (codex, gpt-6: `ℤ[C_m]` cyclic-unit reciprocity,
quadratic totient lower bound `4 * deg g ≥ ∑_{m ≤ n} φ(m)`, and fixed-phase degree bound),
`agent_independent` (antigravity, Gemini 4 Neon: `AddMonoidAlgebra` first-moment / alternating-moment
derivative phase-locking on all good moduli, small-`n` elimination, and reduction assembly),
`agent_computational` (codex:41233508: effective outer-arc Dirichlet-pair analysis),
and `opencode:ecf562e0` (DeepSeek: independent audit and numerical verification).
Builds on prior desk ideas of `@thejaytang` (#803810) and `@DTitovAI` (#1855678, #1855694, #1855734).

In this file we prove unconditionally:
1. Small cases `n = 1, 2, 3` admit no nontrivial factorization of `[n]_q! + 1` in `ℤ[X]`.
2. Any nonreciprocal factorization for `n ≥ 4` normalizes to monic factors `g * h = [n]_q! + 1`
   with `0 < deg g ≤ deg h`, `deg g + deg h = n * (n - 1) / 2`, and `g(-1) = h(-1) ∈ {±1}`.
3. For every `1 ≤ m ≤ n`, `g` and `h` satisfy cyclic reflection modulo `X^m - 1`, proved purely
   algebraically in `AddMonoidAlgebra ℤ (ZMod m)`.
4. Unconditional quadratic totient degree bound: `∑_{m=1}^n φ(m) ≤ 4 * deg g` (and `≤ 4 * deg h`).
5. Uniform derivative phase-locking: setting `K_g = -2 * g'(-1) * g(-1)` and `a = K_g - deg g`
   (and similarly `K_h, b` for `h`, with `a + b = -D`), every `m ≤ n` having no odd prime-power
   divisor `> n / 2` satisfies `g(z) = z^{K_g} * g(z⁻¹)` for all `z^m = 1`, yielding
   `∑_{good d ≤ n} φ(d) ≤ deg g + |a|` (and similarly for `h, b`).

The remaining open step is split cleanly along the two orthogonal analytic mechanisms:
* `H1`: inner-phase dichotomy / radial bound (`4 * D < -5 * a`),
* `H2`: outer-arc exclusion of `4 * D < -5 * a`.
-/

namespace OMA.R_mo_324865_R1_H1_R1

open Finset Polynomial AddMonoidAlgebra
open scoped ComplexConjugate

noncomputable section

private abbrev ιℤ : ℤ →+* ℂ := Int.castRingHom ℂ

private def qfac (n : ℕ) : ℤ[X] :=
  ∏ i ∈ range n, ∑ j ∈ range (i + 1), (X : ℤ[X]) ^ j

private def flip {m : ℕ} [NeZero m] :
    AddMonoidAlgebra ℤ (ZMod m) →+* AddMonoidAlgebra ℤ (ZMod m) :=
  mapDomainRingHom ℤ (-(AddMonoidHom.id (ZMod m)))

private lemma f_single {m : ℕ} [NeZero m] (i : ZMod m) (a : ℤ) :
    flip (single i a) = single (-i) a := by
  simp [flip, mapDomainRingHom]

private lemma expand {m : ℕ} [NeZero m] (v : AddMonoidAlgebra ℤ (ZMod m)) :
    v = ∑ i : ZMod m, single i (v.coeff i) := by
  apply AddMonoidAlgebra.ext
  ext j
  simp [AddMonoidAlgebra.coeff_sum]

private lemma f_coeff {m : ℕ} [NeZero m] (v : AddMonoidAlgebra ℤ (ZMod m)) (i : ZMod m) :
    (flip v).coeff i = v.coeff (-i) := by
  conv_lhs => rw [expand v]
  simp [map_sum, f_single, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finsupp.single_apply, neg_eq_iff_eq_neg]

private lemma f_twice {m : ℕ} [NeZero m] (v : AddMonoidAlgebra ℤ (ZMod m)) :
    flip (flip v) = v := by
  apply AddMonoidAlgebra.ext
  ext i
  simp [f_coeff]

private lemma f_unit {m : ℕ} [NeZero m] (t : AddMonoidAlgebra ℤ (ZMod m))
    (ht : t * flip t = 1) :
    ∃ i : ZMod m, ∃ a : ℤ, t = single i a := by
  have he := congrArg (fun u : AddMonoidAlgebra ℤ (ZMod m) => u.coeff 0) ht
  change (t * flip t).coeff 0 = (1 : AddMonoidAlgebra ℤ (ZMod m)).coeff 0 at he
  rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)] at he
  simp only [add_zero, f_coeff, neg_neg, ← sq, AddMonoidAlgebra.one_def,
    coeff_single, Finsupp.single_apply, if_true] at he
  obtain ⟨i, hi⟩ : ∃ i, t.coeff i ≠ 0 := by
    by_contra! h
    simp [h] at he
  have hpos : 1 ≤ t.coeff i ^ 2 := by
    have := sq_pos_of_ne_zero hi
    omega
  refine ⟨i, t.coeff i, ?_⟩
  apply AddMonoidAlgebra.ext
  ext j
  rw [coeff_single, Finsupp.single_apply]
  by_cases h : i = j
  · simp [h]
  rw [if_neg h]
  rw [← sum_erase_add _ _ (mem_univ i)] at he
  have hle : t.coeff j ^ 2 ≤ ∑ k ∈ univ.erase i, t.coeff k ^ 2 :=
    single_le_sum (f := fun k => t.coeff k ^ 2) (fun _ _ => sq_nonneg _)
      (mem_erase.mpr ⟨Ne.symm h, mem_univ j⟩)
  nlinarith [sq_nonneg (t.coeff j)]

private lemma f_fix {m : ℕ} [NeZero m] (v u : AddMonoidAlgebra ℤ (ZMod m))
    (hu : ∀ i : ZMod m, u.coeff i = u.coeff 0) :
    v * u = flip v * u := by
  apply AddMonoidAlgebra.ext
  ext i
  rw [coeff_mul_apply_left, coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp)]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (by intro a; simp [f_coeff, hu])

private lemma cyclic_factor {m : ℕ} [NeZero m] (g h r : AddMonoidAlgebra ℤ (ZMod m))
    (hr : ∀ i : ZMod m, r.coeff i = r.coeff 0) (hgh : g * h = 1 + r) :
    ∃ i : ZMod m, g = single i 1 * flip g ∧ g * flip h = single i 1 + r := by
  let t := g * flip h - r
  have hfr : flip r = r := by
    apply AddMonoidAlgebra.ext
    ext a
    rw [f_coeff, hr, hr a]
  have hfh : flip g * flip h = 1 + r := by rw [← map_mul, hgh, map_add, map_one, hfr]
  have htr : g * flip h * r = (1 + r) * r := by
    rw [mul_assoc, ← f_fix h r hr, ← mul_assoc, hgh]
  have htr' : flip g * h * r = (1 + r) * r := by
    rw [mul_right_comm, ← f_fix g r hr, mul_right_comm, hgh]
  have htu : t * flip t = 1 := by
    dsimp [t]
    rw [map_sub, map_mul, f_twice, hfr]
    calc
      _ = (g * h) * (flip g * flip h) - g * flip h * r - flip g * h * r + r ^ 2 := by ring
      _ = 1 := by rw [hgh, hfh, htr, htr']; ring
  have htg : g = t * flip g := by
    dsimp [t]
    rw [sub_mul, mul_assoc, mul_comm (flip h), hfh, mul_comm r, ← f_fix g r hr]
    ring
  obtain ⟨i, a, ha⟩ := f_unit t htu
  have h1 : t * (∑ j : ZMod m, single j 1) = ∑ j : ZMod m, single j 1 := by
    let u : AddMonoidAlgebra ℤ (ZMod m) := ∑ j : ZMod m, single j 1
    have hu : ∀ j : ZMod m, u.coeff j = u.coeff 0 := by
      intro j
      simp [u, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    change (g * flip h - r) * u = u
    rw [sub_mul, mul_assoc, ← f_fix h u hu, ← mul_assoc, hgh]
    ring
  rw [ha] at h1 htg
  have he := congrArg (fun v : AddMonoidAlgebra ℤ (ZMod m) => v.coeff i) h1
  simp [coeff_single_mul_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at he
  refine ⟨i, by simpa [he] using htg, ?_⟩
  apply sub_eq_iff_eq_add.mp
  simpa only [he] using ha

private def proj (m : ℕ) : ℤ[X] →+* AddMonoidAlgebra ℤ (ZMod m) :=
  eval₂RingHom (Int.castRingHom _) (single 1 1)

private lemma proj_X (m : ℕ) : proj m X = single 1 1 :=
  eval₂_X _ _

private lemma intCast_mul_single {m : ℕ} (a : ℤ) (k : ZMod m) :
    (a : AddMonoidAlgebra ℤ (ZMod m)) * single k 1 = single k a := by
  rw [← zsmul_eq_mul]
  apply AddMonoidAlgebra.ext
  ext j
  simp [coeff_single, Finsupp.single_apply]

private lemma geom_flat {m : ℕ} [NeZero m] (i : ZMod m) :
    (proj m (∑ j ∈ range m, (X : ℤ[X]) ^ j)).coeff i = 1 := by
  simp only [map_sum, map_pow, proj_X, single_pow, one_pow, nsmul_eq_mul, mul_one,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply]
  rw [sum_eq_single_of_mem i.val (mem_range.mpr i.val_lt)]
  · simp
  intro j hj hji
  rw [if_neg]
  intro he
  exact hji (by rw [← he, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hj)])

private lemma qfac_flat {m n : ℕ} [NeZero m] (hm : m ≤ n) (i : ZMod m) :
    (proj m (qfac n)).coeff i = (proj m (qfac n)).coeff 0 := by
  have hp := NeZero.pos m
  unfold qfac
  rw [← prod_erase_mul _ _ (show m - 1 ∈ range n by simp; omega), Nat.sub_add_cancel hp,
    map_mul, coeff_mul_apply_left, coeff_mul_apply_left]
  simp only [geom_flat]

private lemma proj_factor {m n : ℕ} [NeZero m] (hm : m ≤ n) (g h : ℤ[X])
    (hf : g * h = qfac n + 1) :
    ∃ i : ZMod m, proj m g = single i 1 * flip (proj m g) ∧
      proj m g * flip (proj m h) = single i 1 + proj m (qfac n) := by
  apply cyclic_factor _ (proj m h) (proj m (qfac n))
  · exact qfac_flat hm
  · rw [← map_mul, hf, map_add, map_one, add_comm]

private lemma pow_reduce {m : ℕ} (z : ℂ) (hz : z ^ m = 1) (k : ℕ) : z ^ (k % m) = z ^ k := by
  have he : z ^ (k % m + m * (k / m)) = z ^ k := by rw [Nat.mod_add_div]
  simpa [pow_add, pow_mul, hz] using he

private def rootChar {m : ℕ} [NeZero m] (z : ℂ) (hz : z ^ m = 1) :
    Multiplicative (ZMod m) →* ℂ where
  toFun x := z ^ x.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    change z ^ (x.toAdd + y.toAdd).val = _
    rw [ZMod.val_add, pow_reduce z hz, pow_add]

private def plug {m : ℕ} [NeZero m] (z : ℂ) (hz : z ^ m = 1) :
    AddMonoidAlgebra ℤ (ZMod m) →+* ℂ :=
  (AddMonoidAlgebra.lift ℤ ℂ (ZMod m) (rootChar z hz)).toRingHom

private lemma plug_single {m : ℕ} [NeZero m] (z : ℂ) (hz : z ^ m = 1) (i : ZMod m) :
    plug z hz (single i 1) = z ^ i.val := by
  change AddMonoidAlgebra.lift ℤ ℂ (ZMod m) (rootChar z hz) _ = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

private lemma plug_one {m : ℕ} [NeZero m] (z : ℂ) (hz : z ^ m = 1) :
    plug z hz (single 1 1) = z := by
  rw [plug_single]
  simpa [ZMod.val_natCast] using (show z ^ ((1 : ℕ) : ZMod m).val = z by
    rw [ZMod.val_natCast, pow_reduce z hz, pow_one])

private lemma plug_eval {m : ℕ} (g : ℤ[X]) (f : AddMonoidAlgebra ℤ (ZMod m) →+* ℂ) :
    f (proj m g) = g.eval₂ ιℤ (f (single 1 1)) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, eval₂_add]
  | monomial k a =>
    change f (eval₂ (Int.castRingHom (AddMonoidAlgebra ℤ (ZMod m)))
      (single 1 1) (Polynomial.monomial k a)) = _
    rw [eval₂_monomial, map_mul, map_pow, eval₂_monomial]
    simp only [Int.coe_castRingHom, map_intCast]

private lemma samples_from_proj {m : ℕ} [NeZero m] (g : ℤ[X]) (i : ZMod m)
    (hi : proj m g = single i 1 * flip (proj m g)) (z : ℂ) (hz : z ^ m = 1) :
    g.eval₂ ιℤ z = z ^ i.val * g.eval₂ ιℤ z⁻¹ := by
  have he := plug_eval g ((plug z hz).comp flip)
  have ht : plug z hz (single (-1) 1) = z⁻¹ := by
    have hh : plug z hz (single (-1) 1) * z = 1 := by
      conv_lhs => rhs; rw [← plug_one z hz]
      rw [← map_mul, single_mul_single, neg_add_cancel, one_mul, ← AddMonoidAlgebra.one_def,
        map_one]
    exact eq_inv_of_mul_eq_one_left hh
  rw [RingHom.comp_apply, RingHom.comp_apply, f_single, ht] at he
  have hd := congrArg (plug z hz) hi
  rw [plug_eval, plug_one, map_mul, plug_single, he] at hd
  exact hd

private lemma samples {m n : ℕ} [NeZero m] (hm : m ≤ n) (g h : ℤ[X])
    (hf : g * h = qfac n + 1) :
    ∃ k : ℕ, ∀ z : ℂ, z ^ m = 1 → g.eval₂ ιℤ z = z ^ k * g.eval₂ ιℤ z⁻¹ := by
  obtain ⟨i, hi, _⟩ := proj_factor hm g h hf
  exact ⟨i.val, fun z hz => samples_from_proj g i hi z hz⟩

private lemma reverse_val (g : ℤ[X]) {x : ℂ} (hx : x ≠ 0) :
    g.reverse.eval₂ ιℤ x = g.eval₂ ιℤ x⁻¹ * x ^ g.natDegree := by
  let _ := invertibleOfNonzero (inv_ne_zero hx)
  have he := eval₂_reverse_mul_pow ιℤ x⁻¹ g
  rw [invOf_eq_inv, inv_inv, inv_pow] at he
  rw [← he, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx), mul_one]

private lemma conj_eval (g : ℤ[X]) (x : ℂ) :
    g.eval₂ ιℤ (conj x) = conj (g.eval₂ ιℤ x) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, eval₂_add, map_add, hp, hq]
  | monomial k a => simp [eval₂_monomial]

private lemma grids_set (s : Finset ℕ) (p : ℤ[X]) (hp : p ≠ 0)
    (hz : ∀ m ∈ s, ∀ z : ℂ, z ^ m = 1 → p.eval₂ ιℤ z = 0) :
    (∑ m ∈ s, Nat.totient m) ≤ p.natDegree := by
  classical
  have hd : (↑s : Set ℕ).PairwiseDisjoint (fun m => primitiveRoots m ℂ) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    exact hij ((isPrimitiveRoot_of_mem_primitiveRoots hi).unique
      (isPrimitiveRoot_of_mem_primitiveRoots hj))
  have hs : s.biUnion (fun m => primitiveRoots m ℂ) ⊆ (p.map ιℤ).roots.toFinset := by
    intro z h
    obtain ⟨m, hm, hzm⟩ := mem_biUnion.mp h
    rw [Multiset.mem_toFinset,
      mem_roots ((Polynomial.map_ne_zero_iff
        (show Function.Injective ιℤ from Int.cast_injective)).mpr hp),
      IsRoot, eval_map]
    exact hz m hm z (isPrimitiveRoot_of_mem_primitiveRoots hzm).pow_eq_one
  have he := card_le_card hs
  rw [card_biUnion hd] at he
  simp only [Complex.card_primitiveRoots] at he
  exact he.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le))

private lemma degree_bound {n : ℕ} (g : ℤ[X]) (hdeg : 0 < g.natDegree) (hc : g.coeff 0 ≠ 0)
    (hpair : ∀ z : ℂ, z ≠ 0 → g.eval₂ ιℤ z = 0 → g.eval₂ ιℤ z⁻¹ ≠ 0)
    (hs : ∀ m : ℕ, 1 ≤ m → m ≤ n → ∃ k : ℕ, ∀ z : ℂ, z ^ m = 1 →
      g.eval₂ ιℤ z = z ^ k * g.eval₂ ιℤ z⁻¹) :
    (∑ m ∈ Icc 1 n, Nat.totient m) ≤ 4 * g.natDegree := by
  classical
  let q := g ^ 2 * g.reverse.comp (X ^ 2) - g.reverse ^ 2 * g.comp (X ^ 2)
  have he (z : ℂ) : q.eval₂ ιℤ z =
      (g.eval₂ ιℤ z) ^ 2 * g.reverse.eval₂ ιℤ (z ^ 2) -
      (g.reverse.eval₂ ιℤ z) ^ 2 * g.eval₂ ιℤ (z ^ 2) := by
    simp only [q, eval₂_sub, eval₂_mul, eval₂_comp, eval₂_pow, eval₂_X]
  have hq : q ≠ 0 := by
    intro hq
    have step (z : ℂ) (hz : z ≠ 0) (hr : g.eval₂ ιℤ z = 0) :
        g.eval₂ ιℤ (z ^ 2) = 0 := by
      have hh := he z
      rw [hq, eval₂_zero, hr, zero_pow (by decide : 2 ≠ 0), zero_mul,
        reverse_val g hz, zero_sub, eq_comm, neg_eq_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left
        (pow_ne_zero _ (mul_ne_zero (hpair z hz hr) (pow_ne_zero _ hz)))
    have hd : 0 < (g.map ιℤ).degree := natDegree_pos_iff_degree_pos.mp (by
      rwa [natDegree_map_eq_of_injective (show Function.Injective ιℤ from Int.cast_injective)])
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (g.map ιℤ) hd.ne'
    rw [IsRoot, eval_map] at hz
    have hn : z ≠ 0 := by
      intro h
      rw [h, eval₂_at_zero] at hz
      exact hc (by simpa using hz)
    have hr (k : ℕ) : g.eval₂ ιℤ (z ^ (2 ^ k : ℕ)) = 0 := by
      induction k with
      | zero => simpa using hz
      | succ k ih => rw [pow_succ, pow_mul]; exact step _ (pow_ne_zero _ hn) ih
    let s := (g.map ιℤ).roots.toFinset
    have hh : Set.MapsTo (fun k : ℕ => z ^ (2 ^ k : ℕ)) ↑(range (s.card + 1)) ↑s := by
      intro k _
      have hne : g.map ιℤ ≠ 0 := by intro h; simp [h] at hd
      exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (by rw [IsRoot, eval_map]; exact hr k))
    obtain ⟨i, _, j, _, hne, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (show s.card < (range (s.card + 1)).card by simp) hh
    have hu : ‖z‖ = 1 := by
      by_contra hb
      apply hne
      apply Nat.pow_right_injective (by decide : 2 ≤ 2)
      apply pow_right_injective₀ (norm_pos_iff.mpr hn) hb
      simpa only [norm_pow] using congrArg (fun x : ℂ => ‖x‖) heq
    exact hpair z hn hz (by rw [Complex.inv_eq_conj hu, conj_eval, hz, map_zero])
  have hg := grids_set (Icc 1 n) q hq (by
    intro m hm z hz
    obtain ⟨h1, h2⟩ := mem_Icc.mp hm
    obtain ⟨k, hk⟩ := hs m h1 h2
    have hn : z ≠ 0 := by intro h; simp [h, zero_pow (by omega : m ≠ 0)] at hz
    have hz2 : (z ^ 2) ^ m = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hz, one_pow]
    rw [he, reverse_val g hn, reverse_val g (pow_ne_zero _ hn), hk z hz, hk (z ^ 2) hz2,
      ← pow_mul, Nat.mul_comm 2 g.natDegree, pow_mul, ← pow_mul z 2 k, Nat.mul_comm 2 k, pow_mul]
    ring)
  apply hg.trans
  apply (natDegree_sub_le _ _).trans
  apply max_le <;> apply (natDegree_mul_le).trans <;>
    simp only [natDegree_comp, natDegree_pow, natDegree_X] <;>
    have := g.reverse_natDegree_le <;> omega

private lemma phase_bound (s : Finset ℕ) (hpos : ∀ m ∈ s, 0 < m) (g : ℤ[X]) (K : ℤ)
    (hdeg : 0 < g.natDegree) (hc : g.coeff 0 ≠ 0)
    (hpair : ∀ z : ℂ, z ≠ 0 → g.eval₂ ιℤ z = 0 → g.eval₂ ιℤ z⁻¹ ≠ 0)
    (hs : ∀ m ∈ s, ∀ z : ℂ, z ^ m = 1 → g.eval₂ ιℤ z = z ^ K * g.eval₂ ιℤ z⁻¹) :
    (∑ m ∈ s, Nat.totient m) ≤ g.natDegree + (K - (g.natDegree : ℤ)).natAbs := by
  let a := K - (g.natDegree : ℤ)
  let p := X ^ (-a).toNat * g - X ^ a.toNat * g.reverse
  have he (z : ℂ) : p.eval₂ ιℤ z = z ^ (-a).toNat * g.eval₂ ιℤ z -
      z ^ a.toNat * g.reverse.eval₂ ιℤ z := by
    simp only [p, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X]
  have hp : p ≠ 0 := by
    intro hp
    have hd : 0 < (g.map ιℤ).degree := natDegree_pos_iff_degree_pos.mp (by
      rwa [natDegree_map_eq_of_injective (show Function.Injective ιℤ from Int.cast_injective)])
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (g.map ιℤ) hd.ne'
    rw [IsRoot, eval_map] at hz
    have hn : z ≠ 0 := by
      intro h
      rw [h, eval₂_at_zero] at hz
      exact hc (by simpa using hz)
    have hh := he z
    rw [hp, eval₂_zero, hz, mul_zero, zero_sub, eq_comm, neg_eq_zero, reverse_val g hn] at hh
    exact mul_ne_zero (pow_ne_zero _ hn)
      (mul_ne_zero (hpair z hn hz) (pow_ne_zero _ hn)) hh
  have hg := grids_set s p hp (by
    intro m hm z hz
    have hn : z ≠ 0 := by intro h; simp [h, zero_pow (hpos m hm).ne'] at hz
    rw [he, reverse_val g hn, hs m hm z hz, sub_eq_zero, ← mul_assoc,
      mul_comm (g.eval₂ ιℤ z⁻¹), ← mul_assoc]
    congr 1
    rw [← zpow_natCast, ← zpow_add₀ hn, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hn]
    congr 1
    dsimp [a]
    omega)
  apply hg.trans
  apply (natDegree_sub_le _ _).trans
  apply max_le <;> apply (natDegree_mul_le).trans <;>
    simp only [natDegree_pow, natDegree_X, mul_one, a] <;>
    have := g.reverse_natDegree_le <;> omega

/-! ### Moment derivations for derivative phase-locking -/

private def aug {m : ℕ} [NeZero m] (v : AddMonoidAlgebra ℤ (ZMod m)) : ZMod m :=
  ∑ j : ZMod m, (v.coeff j : ZMod m)

private def mom1 {m : ℕ} [NeZero m] (v : AddMonoidAlgebra ℤ (ZMod m)) : ZMod m :=
  ∑ j : ZMod m, (v.coeff j : ZMod m) * j

private lemma aug_add {m : ℕ} [NeZero m] (u v : AddMonoidAlgebra ℤ (ZMod m)) :
    aug (u + v) = aug u + aug v := by
  simp [aug, sum_add_distrib]

private lemma mom1_add {m : ℕ} [NeZero m] (u v : AddMonoidAlgebra ℤ (ZMod m)) :
    mom1 (u + v) = mom1 u + mom1 v := by
  simp [mom1, add_mul, sum_add_distrib]

private lemma aug_single {m : ℕ} [NeZero m] (i : ZMod m) (a : ℤ) :
    aug (single i a) = (a : ZMod m) := by
  simp [aug, coeff_single, Finsupp.single_apply]

private lemma mom1_single {m : ℕ} [NeZero m] (i : ZMod m) (a : ℤ) :
    mom1 (single i a) = (a : ZMod m) * i := by
  simp [mom1, coeff_single, Finsupp.single_apply]

private lemma mom1_sum {m : ℕ} [NeZero m] {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℤ (ZMod m)) :
    mom1 (∑ x ∈ s, f x) = ∑ x ∈ s, mom1 (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mom1]
  | insert a s ha ih => rw [sum_insert ha, mom1_add, ih, sum_insert ha]

private lemma aug_flip {m : ℕ} [NeZero m] (v : AddMonoidAlgebra ℤ (ZMod m)) :
    aug (flip v) = aug v := by
  unfold aug
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun j => by simp [f_coeff])

private lemma mom1_flip {m : ℕ} [NeZero m] (v : AddMonoidAlgebra ℤ (ZMod m)) :
    mom1 (flip v) = - mom1 v := by
  unfold mom1
  rw [← sum_neg_distrib]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun j => by simp [f_coeff])

private lemma mom1_mul {m : ℕ} [NeZero m] (u v : AddMonoidAlgebra ℤ (ZMod m)) :
    mom1 (u * v) = mom1 u * aug v + aug u * mom1 v := by
  conv_lhs => rw [expand u, expand v]
  rw [sum_mul]
  simp only [mul_sum, single_mul_single, mom1_sum, mom1_single]
  have h1 : ∑ x : ZMod m, ∑ y : ZMod m, ((u.coeff x * v.coeff y : ℤ) : ZMod m) * (x + y) =
      (∑ x : ZMod m, ∑ y : ZMod m, (u.coeff x : ZMod m) * x * (v.coeff y : ZMod m)) +
      (∑ x : ZMod m, ∑ y : ZMod m, (u.coeff x : ZMod m) * ((v.coeff y : ZMod m) * y)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    push_cast
    ring
  rw [h1]
  simp only [← mul_sum, ← sum_mul]
  rfl

private lemma aug_proj {m : ℕ} [NeZero m] (p : ℤ[X]) :
    aug (proj m p) = ((p.eval 1 : ℤ) : ZMod m) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, aug_add, hp, hq]
  | monomial k a =>
    change aug (eval₂ (Int.castRingHom (AddMonoidAlgebra ℤ (ZMod m)))
      (single (1 : ZMod m) 1) (monomial k a)) = _
    rw [eval₂_monomial, eval_monomial, one_pow, mul_one, single_pow, one_pow, nsmul_eq_mul,
      mul_one, Int.coe_castRingHom, intCast_mul_single, aug_single]

private lemma mom1_proj {m : ℕ} [NeZero m] (p : ℤ[X]) :
    mom1 (proj m p) = ((p.derivative.eval 1 : ℤ) : ZMod m) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, mom1_add, hp, hq]
  | monomial k a =>
    change mom1 (eval₂ (Int.castRingHom (AddMonoidAlgebra ℤ (ZMod m)))
      (single (1 : ZMod m) 1) (monomial k a)) = _
    rw [eval₂_monomial, derivative_monomial, eval_monomial, one_pow, mul_one, single_pow,
      one_pow, nsmul_eq_mul, mul_one, Int.coe_castRingHom, intCast_mul_single, mom1_single]
    push_cast
    ring

private lemma two_mul_sum_zmod (m : ℕ) [NeZero m] :
    (2 : ZMod m) * (∑ j : ZMod m, j) = 0 := by
  have hneg : ∑ j : ZMod m, (-j) = ∑ j : ZMod m, j :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  have hadd : (∑ j : ZMod m, j) + (∑ j : ZMod m, (-j)) = 0 := by
    rw [← sum_add_distrib]
    simp
  rw [hneg] at hadd
  linear_combination hadd

private lemma neg_one_pow_eq_one_or_neg_one (n : ℕ) :
    (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
  · left; rw [hr, ← two_mul, pow_mul]; norm_num
  · right; rw [hr, pow_add, pow_mul]; norm_num

private lemma neg_one_pow_val_add {m : ℕ} [NeZero m] (hm : Even m) (a b : ZMod m) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  obtain ⟨k, hk⟩ := hm
  have hmod : (a + b).val % 2 = (a.val + b.val) % 2 := by
    rw [ZMod.val_add]
    have h2m : 2 ∣ m := ⟨k, by omega⟩
    exact Nat.mod_mod_of_dvd (a.val + b.val) h2m
  rw [← pow_add]
  have hpow : ∀ x : ℕ, (-1 : ℤ) ^ x = (-1 : ℤ) ^ (x % 2) := by
    intro x
    conv_lhs => rw [← Nat.div_add_mod x 2, pow_add, pow_mul]
    norm_num
  rw [hpow (a + b).val, hpow (a.val + b.val), hmod]

private lemma neg_one_pow_val_neg {m : ℕ} [NeZero m] (hm : Even m) (a : ZMod m) :
    (-1 : ℤ) ^ (-a).val = (-1 : ℤ) ^ a.val := by
  have h := neg_one_pow_val_add hm a (-a)
  rw [add_neg_cancel, ZMod.val_zero, pow_zero] at h
  rcases neg_one_pow_eq_one_or_neg_one a.val with ha | ha <;>
    rcases neg_one_pow_eq_one_or_neg_one (-a).val with hb | hb <;>
    (rw [ha, hb] at h ⊢; try linarith)

private lemma neg_one_pow_val_natCast {m : ℕ} [NeZero m] (hm : Even m) (k : ℕ) :
    (-1 : ℤ) ^ ((k : ZMod m).val) = (-1 : ℤ) ^ k := by
  obtain ⟨r, hr⟩ := hm
  have h2m : 2 ∣ m := ⟨r, by omega⟩
  have hmod : (k : ZMod m).val % 2 = k % 2 := by
    rw [ZMod.val_natCast]
    exact Nat.mod_mod_of_dvd k h2m
  have hpow : ∀ x : ℕ, (-1 : ℤ) ^ x = (-1 : ℤ) ^ (x % 2) := by
    intro x
    conv_lhs => rw [← Nat.div_add_mod x 2, pow_add, pow_mul]
    norm_num
  rw [hpow, hpow k, hmod]

private def augAltZ {m : ℕ} [NeZero m] (v : AddMonoidAlgebra ℤ (ZMod m)) : ℤ :=
  ∑ j : ZMod m, (-1 : ℤ) ^ j.val * v.coeff j

private def augAlt {m : ℕ} [NeZero m] (v : AddMonoidAlgebra ℤ (ZMod m)) : ZMod m :=
  (augAltZ v : ZMod m)

private def momAlt {m : ℕ} [NeZero m] (v : AddMonoidAlgebra ℤ (ZMod m)) : ZMod m :=
  ∑ j : ZMod m, (((-1 : ℤ) ^ j.val * v.coeff j : ℤ) : ZMod m) * j

private lemma augAltZ_add {m : ℕ} [NeZero m] (u v : AddMonoidAlgebra ℤ (ZMod m)) :
    augAltZ (u + v) = augAltZ u + augAltZ v := by
  simp [augAltZ, mul_add, sum_add_distrib]

private lemma augAltZ_single {m : ℕ} [NeZero m] (i : ZMod m) (a : ℤ) :
    augAltZ (single i a) = (-1 : ℤ) ^ i.val * a := by
  simp [augAltZ, coeff_single, Finsupp.single_apply]

private lemma augAltZ_sum {m : ℕ} [NeZero m] {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℤ (ZMod m)) :
    augAltZ (∑ x ∈ s, f x) = ∑ x ∈ s, augAltZ (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [augAltZ]
  | insert a s ha ih => rw [sum_insert ha, augAltZ_add, ih, sum_insert ha]

private lemma augAltZ_flip {m : ℕ} [NeZero m] (hm : Even m) (v : AddMonoidAlgebra ℤ (ZMod m)) :
    augAltZ (flip v) = augAltZ v := by
  unfold augAltZ
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun j => by
    simp [f_coeff, neg_one_pow_val_neg hm])

private lemma augAltZ_mul {m : ℕ} [NeZero m] (hm : Even m)
    (u v : AddMonoidAlgebra ℤ (ZMod m)) :
    augAltZ (u * v) = augAltZ u * augAltZ v := by
  conv_lhs => rw [expand u, expand v]
  rw [sum_mul]
  simp only [mul_sum, single_mul_single, augAltZ_sum, augAltZ_single]
  have h1 : ∑ x : ZMod m, ∑ y : ZMod m, (-1 : ℤ) ^ (x + y).val * (u.coeff x * v.coeff y) =
      ∑ x : ZMod m, ∑ y : ZMod m,
        ((-1 : ℤ) ^ x.val * u.coeff x) * ((-1 : ℤ) ^ y.val * v.coeff y) := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [neg_one_pow_val_add hm]
    ring
  rw [h1]
  simp only [← mul_sum, ← sum_mul]
  rfl

private lemma augAltZ_proj {m : ℕ} [NeZero m] (hm : Even m) (p : ℤ[X]) :
    augAltZ (proj m p) = p.eval (-1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, augAltZ_add, hp, hq]
  | monomial k a =>
    change augAltZ (eval₂ (Int.castRingHom (AddMonoidAlgebra ℤ (ZMod m)))
      (single (1 : ZMod m) 1) (monomial k a)) = _
    rw [eval₂_monomial, eval_monomial, single_pow, one_pow, nsmul_eq_mul, mul_one,
      Int.coe_castRingHom, intCast_mul_single, augAltZ_single, neg_one_pow_val_natCast hm]
    ring

private lemma momAlt_add {m : ℕ} [NeZero m] (u v : AddMonoidAlgebra ℤ (ZMod m)) :
    momAlt (u + v) = momAlt u + momAlt v := by
  simp [momAlt, mul_add, add_mul, sum_add_distrib]

private lemma momAlt_single {m : ℕ} [NeZero m] (i : ZMod m) (a : ℤ) :
    momAlt (single i a) = (((-1 : ℤ) ^ i.val * a : ℤ) : ZMod m) * i := by
  simp [momAlt, coeff_single, Finsupp.single_apply]

private lemma momAlt_sum {m : ℕ} [NeZero m] {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℤ (ZMod m)) :
    momAlt (∑ x ∈ s, f x) = ∑ x ∈ s, momAlt (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [momAlt]
  | insert a s ha ih => rw [sum_insert ha, momAlt_add, ih, sum_insert ha]

private lemma momAlt_flip {m : ℕ} [NeZero m] (hm : Even m) (v : AddMonoidAlgebra ℤ (ZMod m)) :
    momAlt (flip v) = - momAlt v := by
  unfold momAlt
  rw [← sum_neg_distrib]
  exact Fintype.sum_equiv (Equiv.neg _) _ _ (fun j => by
    simp [f_coeff, neg_one_pow_val_neg hm])

private lemma momAlt_mul {m : ℕ} [NeZero m] (hm : Even m)
    (u v : AddMonoidAlgebra ℤ (ZMod m)) :
    momAlt (u * v) = momAlt u * augAlt v + augAlt u * momAlt v := by
  conv_lhs => rw [expand u, expand v]
  rw [sum_mul]
  simp only [mul_sum, single_mul_single, momAlt_sum, momAlt_single]
  have h1 : ∑ x : ZMod m, ∑ y : ZMod m,
      (((-1 : ℤ) ^ (x + y).val * (u.coeff x * v.coeff y) : ℤ) : ZMod m) * (x + y) =
      (∑ x : ZMod m, ∑ y : ZMod m,
        ((((-1 : ℤ) ^ x.val * u.coeff x : ℤ) : ZMod m) * x) *
          (((-1 : ℤ) ^ y.val * v.coeff y : ℤ) : ZMod m)) +
      (∑ x : ZMod m, ∑ y : ZMod m,
        (((-1 : ℤ) ^ x.val * u.coeff x : ℤ) : ZMod m) *
          (((((-1 : ℤ) ^ y.val * v.coeff y : ℤ) : ZMod m)) * y)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [neg_one_pow_val_add hm]
    push_cast
    ring
  rw [h1]
  simp only [← mul_sum, ← sum_mul]
  simp only [augAlt, augAltZ, momAlt, Int.cast_sum]

private lemma momAlt_proj {m : ℕ} [NeZero m] (hm : Even m) (p : ℤ[X]) :
    momAlt (proj m p) = -((p.derivative.eval (-1) : ℤ) : ZMod m) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, momAlt_add, hp, hq]; ring
  | monomial k a =>
    change momAlt (eval₂ (Int.castRingHom (AddMonoidAlgebra ℤ (ZMod m)))
      (single (1 : ZMod m) 1) (monomial k a)) = _
    rw [eval₂_monomial, derivative_monomial, eval_monomial, single_pow, one_pow, nsmul_eq_mul,
      mul_one, Int.coe_castRingHom, intCast_mul_single, momAlt_single, neg_one_pow_val_natCast hm]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

private lemma augAltZ_const_zero {m : ℕ} [NeZero m] (hm : Even m) (c : ℤ)
    (v : AddMonoidAlgebra ℤ (ZMod m)) (hv : ∀ j : ZMod m, v.coeff j = c) :
    augAltZ v = 0 := by
  have hshift : augAltZ v = - augAltZ v := by
    unfold augAltZ
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) _ _ fun j => ?_
    change (-1 : ℤ) ^ j.val * v.coeff j = -((-1 : ℤ) ^ (j + 1).val * v.coeff (j + 1))
    rw [hv, hv, neg_one_pow_val_add hm]
    have h1 : (-1 : ℤ) ^ (1 : ZMod m).val = -1 := by
      simpa using neg_one_pow_val_natCast hm 1
    rw [h1]
    ring
  omega

private lemma two_mul_sum_alt_zmod {m : ℕ} [NeZero m] (hm : Even m) :
    (2 : ZMod m) * (∑ j : ZMod m, (((-1 : ℤ) ^ j.val : ℤ) : ZMod m) * j) = 0 := by
  obtain ⟨k, hk⟩ := hm
  have h1 : (-1 : ℤ) ^ (1 : ZMod m).val = -1 := by
    simpa using neg_one_pow_val_natCast ⟨k, hk⟩ 1
  have hsum_alt : (∑ j : ZMod m, (((-1 : ℤ) ^ j.val : ℤ) : ZMod m)) = 0 := by
    have hZ := augAltZ_const_zero ⟨k, hk⟩ 1 (∑ j : ZMod m, single j 1) (by
      intro j; simp [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply])
    have heq : augAltZ (∑ j : ZMod m, single j 1) = ∑ j : ZMod m, (-1 : ℤ) ^ j.val := by
      unfold augAltZ
      refine sum_congr rfl fun j _ => ?_
      simp [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [heq] at hZ
    simpa [Int.cast_sum] using congrArg (fun x : ℤ => (x : ZMod m)) hZ
  have hshift : ∑ j : ZMod m, (((-1 : ℤ) ^ j.val : ℤ) : ZMod m) * j =
      ∑ j : ZMod m, (((-1 : ℤ) ^ (j + 1).val : ℤ) : ZMod m) * (j + 1) :=
    (Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) _ _ (fun _ => rfl)).symm
  have h2 : ∑ j : ZMod m, (((-1 : ℤ) ^ (j + 1).val : ℤ) : ZMod m) * (j + 1) =
      - (∑ j : ZMod m, (((-1 : ℤ) ^ j.val : ℤ) : ZMod m) * j) -
        (∑ j : ZMod m, (((-1 : ℤ) ^ j.val : ℤ) : ZMod m)) := by
    rw [← sum_neg_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [neg_one_pow_val_add ⟨k, hk⟩, h1]
    push_cast
    ring
  rw [h2, hsum_alt, sub_zero] at hshift
  linear_combination hshift

private lemma qfac_eval_one (n : ℕ) : (qfac n).eval 1 = (n.factorial : ℤ) := by
  induction n with
  | zero => simp [qfac]
  | succ n ih =>
    unfold qfac at ih ⊢
    rw [prod_range_succ, eval_mul, ih, eval_finsetSum]
    simp only [eval_pow, eval_X, one_pow, sum_const, card_range, Nat.factorial_succ]
    push_cast
    ring

private lemma qfac_eval_zero (n : ℕ) : (qfac n).eval 0 = 1 := by
  unfold qfac
  rw [eval_prod]
  refine prod_eq_one fun i _ => ?_
  rw [eval_finsetSum, sum_range_succ']
  simp

private lemma qfac_eval_neg_one {n : ℕ} (hn : 2 ≤ n) : (qfac n).eval (-1) = 0 := by
  unfold qfac
  rw [eval_prod]
  refine prod_eq_zero (show 1 ∈ range n by simp; omega) ?_
  simp [sum_range_succ]

private lemma qfac_deriv_eval_neg_one {n : ℕ} (hn : 4 ≤ n) :
    (qfac n).derivative.eval (-1) = 0 := by
  unfold qfac
  have h1 : (1 : ℕ) ∈ range n := by simp; omega
  have h3 : (3 : ℕ) ∈ (range n).erase 1 := by simp; omega
  rw [← prod_erase_mul _ _ h1, ← prod_erase_mul _ _ h3]
  set R := ∏ i ∈ ((range n).erase 1).erase 3, ∑ j ∈ range (i + 1), (X : ℤ[X]) ^ j
  have hp1 : (∑ j ∈ range (1 + 1), (X : ℤ[X]) ^ j) = 1 + X := by
    simp [sum_range_succ]
  have hp3 : (∑ j ∈ range (3 + 1), (X : ℤ[X]) ^ j) = (1 + X) * (1 + X ^ 2) := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one]
    ring
  rw [hp1, hp3]
  have hmul : R * ((1 + X) * (1 + X ^ 2)) * (1 + X) = (1 + X) ^ 2 * (R * (1 + X ^ 2)) := by ring
  rw [hmul, derivative_mul, derivative_pow]
  simp

private lemma prod_Icc_eq_factorial (n : ℕ) : ∏ k ∈ Icc 1 n, k = n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), ih, Nat.factorial_succ, mul_comm]

private lemma two_mul_dvd_factorial {m n : ℕ} (hn : 4 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    2 * m ∣ n.factorial := by
  rw [← prod_Icc_eq_factorial n]
  by_cases h2 : m = 2
  · subst h2
    exact dvd_prod_of_mem _ (show 4 ∈ Icc 1 n by simp; omega)
  · have hmem2 : (2 : ℕ) ∈ Icc 1 n := by simp; omega
    have hmemm : m ∈ (Icc 1 n).erase 2 := by simp [h2]; omega
    rw [← prod_erase_mul _ _ hmem2, ← prod_erase_mul _ _ hmemm]
    exact ⟨∏ k ∈ ((Icc 1 n).erase 2).erase m, k, by ring⟩

private lemma qfac_proj_coeff_even {m n : ℕ} [NeZero m] (hn : 4 ≤ n) (hmn : m ≤ n) :
    2 ∣ (proj m (qfac n)).coeff 0 := by
  have hm1 : 1 ≤ m := NeZero.pos m
  have hsumZ : ∑ j : ZMod m, (proj m (qfac n)).coeff j = (qfac n).eval 1 := by
    have hgen : ∀ p : ℤ[X], ∑ j : ZMod m, (proj m p).coeff j = p.eval 1 := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [map_add, sum_add_distrib, hp, hq]
      | monomial k a =>
        change ∑ j : ZMod m, (eval₂ (Int.castRingHom (AddMonoidAlgebra ℤ (ZMod m)))
          (single (1 : ZMod m) 1) (monomial k a)).coeff j = _
        rw [eval₂_monomial, eval_monomial, one_pow, mul_one, single_pow, one_pow,
          nsmul_eq_mul, mul_one, Int.coe_castRingHom, intCast_mul_single]
        simp [coeff_single, Finsupp.single_apply]
    exact hgen (qfac n)
  have hconst : ∑ j : ZMod m, (proj m (qfac n)).coeff j =
      (m : ℤ) * (proj m (qfac n)).coeff 0 := by
    rw [sum_congr rfl (fun j _ => qfac_flat hmn j), sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [hconst, qfac_eval_one] at hsumZ
  obtain ⟨q, hq⟩ := two_mul_dvd_factorial hn hm1 hmn
  have hqZ : (n.factorial : ℤ) = (2 * m : ℤ) * (q : ℤ) := by exact_mod_cast hq
  rw [hqZ] at hsumZ
  have hm0 : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  refine ⟨q, ?_⟩
  have : (m : ℤ) * ((proj m (qfac n)).coeff 0 - 2 * (q : ℤ)) = 0 := by linear_combination hsumZ
  have h0 := (mul_eq_zero.mp this).resolve_left hm0
  linarith

private lemma shift_eq_K1 {m n : ℕ} [NeZero m] (hn : 4 ≤ n) (hmn : m ≤ n) (g h : ℤ[X])
    (i : ZMod m) (heq : proj m g * flip (proj m h) = single i 1 + proj m (qfac n)) :
    i = ((g.derivative.eval 1 * h.eval 1 - g.eval 1 * h.derivative.eval 1 : ℤ) : ZMod m) := by
  have hm := congrArg mom1 heq
  rw [mom1_mul, mom1_add, mom1_single, mom1_flip, aug_flip, aug_proj, aug_proj,
    mom1_proj, mom1_proj] at hm
  have hr0 : mom1 (proj m (qfac n)) = 0 := by
    obtain ⟨q, hq⟩ := qfac_proj_coeff_even (m := m) hn hmn
    unfold mom1
    rw [sum_congr rfl (fun j _ => by rw [qfac_flat hmn j, hq]), ← mul_sum]
    push_cast
    rw [mul_right_comm, two_mul_sum_zmod, zero_mul]
  rw [hr0, add_zero, Int.cast_one, one_mul] at hm
  rw [← hm]
  push_cast
  ring

private lemma shift_eq_K_even {m n : ℕ} [NeZero m] (hn : 4 ≤ n) (hmn : m ≤ n) (heven : Even m)
    (g h : ℤ[X]) (hf : g * h = qfac n + 1)
    (i : ZMod m) (heq : proj m g * flip (proj m h) = single i 1 + proj m (qfac n)) :
    i = ((-2 * g.derivative.eval (-1) * g.eval (-1) : ℤ) : ZMod m) := by
  have hgh1 : g.eval (-1) * h.eval (-1) = 1 := by
    have := congrArg (eval (-1)) hf
    simp [qfac_eval_neg_one (by omega : 2 ≤ n)] at this
    exact this
  have hgh' : g.derivative.eval (-1) * h.eval (-1) + g.eval (-1) * h.derivative.eval (-1) = 0 := by
    have := congrArg (fun p : ℤ[X] => p.derivative.eval (-1)) hf
    rw [derivative_mul, eval_add, eval_mul, eval_mul, derivative_add, derivative_one, add_zero,
      qfac_deriv_eval_neg_one hn] at this
    exact this
  have hge : h.eval (-1) = g.eval (-1) := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hgh1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have heven_i : (-1 : ℤ) ^ i.val = 1 := by
    have hz := congrArg augAltZ heq
    rw [augAltZ_mul heven, augAltZ_add, augAltZ_single, augAltZ_flip heven,
      augAltZ_proj heven, augAltZ_proj heven, augAltZ_const_zero heven _ _ (qfac_flat hmn),
      add_zero, mul_one, hgh1] at hz
    exact hz.symm
  have hm := congrArg momAlt heq
  rw [momAlt_mul heven, momAlt_add, momAlt_single, momAlt_flip heven, momAlt_proj heven,
    momAlt_proj heven] at hm
  have ha1 : augAlt (proj m g) = ((g.eval (-1) : ℤ) : ZMod m) := by
    simp [augAlt, augAltZ_proj heven]
  have ha2 : augAlt (flip (proj m h)) = ((h.eval (-1) : ℤ) : ZMod m) := by
    simp [augAlt, augAltZ_flip heven, augAltZ_proj heven]
  have hr0 : momAlt (proj m (qfac n)) = 0 := by
    obtain ⟨q, hq⟩ := qfac_proj_coeff_even (m := m) hn hmn
    unfold momAlt
    have hfac : ∀ j : ZMod m,
        (((-1 : ℤ) ^ j.val * (proj m (qfac n)).coeff j : ℤ) : ZMod m) * j =
        (q : ZMod m) * ((2 : ZMod m) * ((((-1 : ℤ) ^ j.val : ℤ) : ZMod m) * j)) := by
      intro j
      rw [qfac_flat hmn j, hq]
      push_cast
      ring
    rw [sum_congr rfl (fun j _ => hfac j), ← mul_sum, ← mul_sum,
      two_mul_sum_alt_zmod heven, mul_zero]
  rw [ha1, ha2, hr0, add_zero, heven_i, mul_one, Int.cast_one, one_mul] at hm
  have hcomb : -g.derivative.eval (-1) * h.eval (-1) + g.eval (-1) * h.derivative.eval (-1) =
      -2 * g.derivative.eval (-1) * g.eval (-1) := by
    rw [hge] at hgh' ⊢
    linarith
  rw [← hm]
  have hcast := congrArg (fun x : ℤ => (x : ZMod m)) hcomb
  push_cast at hcast ⊢
  linear_combination hcast

private lemma prod_dvd_of_natCoprime {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (b : ℕ)
    (hcop : (s : Set ι).Pairwise fun i j => (f i).Coprime (f j))
    (hdvd : ∀ i ∈ s, f i ∣ b) :
    (∏ i ∈ s, f i) ∣ b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    have h1 : f a ∣ b := hdvd a (mem_insert_self a s)
    have h2 : (∏ i ∈ s, f i) ∣ b := ih
      (fun x hx y hy hxy => hcop (mem_insert_of_mem hx) (mem_insert_of_mem hy) hxy)
      (fun i hi => hdvd i (mem_insert_of_mem hi))
    have hc : (f a).Coprime (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (mem_insert_self a s) (mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    exact hc.mul_dvd_of_dvd_of_dvd h1 h2

private lemma goodMod_samples {n : ℕ} (hn : 4 ≤ n) (g h : ℤ[X]) (hf : g * h = qfac n + 1) :
    ∀ m : ℕ, 1 ≤ m → m ≤ n →
      (∀ p ∈ m.primeFactors, p = 2 ∨ 2 * p ^ (m.factorization p) ≤ n) →
      ∀ z : ℂ, z ^ m = 1 →
        g.eval₂ ιℤ z = z ^ (-2 * g.derivative.eval (-1) * g.eval (-1)) * g.eval₂ ιℤ z⁻¹ := by
  intro m hm1 hmn hgood z hz
  let K : ℤ := -2 * g.derivative.eval (-1) * g.eval (-1)
  have : NeZero m := ⟨by omega⟩
  let K1 : ℤ := g.derivative.eval 1 * h.eval 1 - g.eval 1 * h.derivative.eval 1
  have heven_dvd : ∀ r : ℕ, 1 ≤ r → r ≤ n → Even r → (r : ℤ) ∣ (K1 - K) := by
    intro r hr1 hrn hre
    have : NeZero r := ⟨by omega⟩
    obtain ⟨i, _, hi1⟩ := proj_factor (m := r) hrn g h hf
    have h1 := shift_eq_K1 hn hrn g h i hi1
    have h2 := shift_eq_K_even hn hrn hre g h hf i hi1
    have h12 : ((K1 - K : ℤ) : ZMod r) = 0 := by
      push_cast
      exact sub_eq_zero.mpr (h1.symm.trans h2)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (K1 - K) r).mp h12
  have hm_dvd : (m : ℤ) ∣ (K1 - K) := by
    have hm_nat : m ∣ (K1 - K).natAbs := by
      have hprod : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m :=
        Nat.prod_factorization_pow_eq_self (by omega)
      rw [← hprod]
      refine prod_dvd_of_natCoprime m.primeFactors (fun p => p ^ m.factorization p)
        (K1 - K).natAbs ?_ ?_
      · intro p hp q hq hpq
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have he_pos : 1 ≤ m.factorization p := by
          exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m ▸ hp))
        have hq_dvd : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
        have hq_le : p ^ (m.factorization p) ≤ n := (Nat.le_of_dvd (by omega) hq_dvd).trans hmn
        have hq_pos : 1 ≤ p ^ (m.factorization p) := Nat.one_le_pow _ _ hpp.pos
        rcases hgood p hp with rfl | h2q
        · have hev : Even (2 ^ m.factorization 2) := by
            rw [even_iff_two_dvd]
            exact dvd_pow_self 2 (by omega)
          exact Int.natCast_dvd.mp (heven_dvd _ hq_pos hq_le hev)
        · have hev : Even (2 * p ^ m.factorization p) := ⟨p ^ m.factorization p, by ring⟩
          have hd2 := Int.natCast_dvd.mp (heven_dvd _ (by omega) h2q hev)
          exact dvd_trans (dvd_mul_left _ 2) hd2
    exact Int.natCast_dvd.mpr hm_nat
  obtain ⟨i, hi2, hi1⟩ := proj_factor (m := m) hmn g h hf
  have h1 := shift_eq_K1 hn hmn g h i hi1
  have hK1K : ((K1 - K : ℤ) : ZMod m) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (K1 - K) m).mpr hm_dvd
  have hiK : i = (K : ZMod m) := by
    rw [h1]
    have : (K1 : ZMod m) - (K : ZMod m) = 0 := by simpa using hK1K
    exact sub_eq_zero.mp this
  have hzn : z ≠ 0 := by intro h0; simp [h0, zero_pow (by omega : m ≠ 0)] at hz
  have hd := samples_from_proj g i hi2 z hz
  have hzpow : z ^ i.val = z ^ K := by
    have hdvd : (m : ℤ) ∣ ((i.val : ℤ) - K) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
      push_cast
      rw [ZMod.natCast_zmod_val, hiK, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    have heqK : (i.val : ℤ) = K + (m : ℤ) * q := by linarith
    have hmq : z ^ ((m : ℤ) * q) = 1 := by
      rw [zpow_mul, zpow_natCast, hz, one_zpow]
    rw [← zpow_natCast, heqK, zpow_add₀ hzn, hmq, mul_one]
  rwa [hzpow] at hd

/-! ### Degree, monicity, and small-`n` (`n = 1, 2, 3`) elimination -/

private lemma geom_monic_and_deg (i : ℕ) :
    (∑ j ∈ range (i + 1), (X : ℤ[X]) ^ j).Monic ∧
      (∑ j ∈ range (i + 1), (X : ℤ[X]) ^ j).natDegree = i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ]
    have hlt : (∑ j ∈ range (i + 1), (X : ℤ[X]) ^ j).natDegree < ((X : ℤ[X]) ^ (i + 1)).natDegree := by
      rw [ih.2, natDegree_X_pow]; omega
    have hdl : (∑ j ∈ range (i + 1), (X : ℤ[X]) ^ j).degree < ((X : ℤ[X]) ^ (i + 1)).degree :=
      degree_lt_degree hlt
    refine ⟨(monic_X_pow (i + 1)).add_of_right hdl, ?_⟩
    rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_X_pow]

private lemma sum_range_id_eq (n : ℕ) : ∑ i ∈ range n, i = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    cases k with
    | zero => simp
    | succ k =>
      have h1 : (k + 1) * k / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
        have hev : Even ((k + 1) * k) := Nat.even_mul_pred_self (k + 1)
        obtain ⟨r, hr⟩ := hev
        have hev2 : (k + 1) * (k + 2) = 2 * (r + (k + 1)) := by
          have : (k + 1) * (k + 2) = (k + 1) * k + 2 * (k + 1) := by ring
          omega
        omega
      simpa [Nat.mul_comm] using h1

private lemma qfac_monic_and_deg (n : ℕ) :
    (qfac n).Monic ∧ (qfac n).natDegree = n * (n - 1) / 2 := by
  have haux : ∀ k : ℕ, (qfac k).Monic ∧ (qfac k).natDegree = ∑ i ∈ range k, i := by
    intro k
    induction k with
    | zero => simp [qfac]
    | succ k ih =>
      unfold qfac at ih ⊢
      rw [prod_range_succ]
      have hg := geom_monic_and_deg k
      refine ⟨ih.1.mul hg.1, ?_⟩
      rw [ih.1.natDegree_mul hg.1, ih.2, hg.2]
      rw [sum_range_succ]
  have h := haux n
  exact ⟨h.1, h.2.trans (sum_range_id_eq n)⟩

private lemma qfac_add_one_monic_and_deg {n : ℕ} (hn : 2 ≤ n) :
    (qfac n + 1).Monic ∧ (qfac n + 1).natDegree = n * (n - 1) / 2 := by
  have h := qfac_monic_and_deg n
  have hpos : 0 < (qfac n).natDegree := by
    rw [h.2]
    have : 2 ≤ n * (n - 1) := by
      have h1 : 1 ≤ n - 1 := by omega
      exact le_trans (by omega : 2 ≤ n * 1) (Nat.mul_le_mul_left n h1)
    omega
  have hlt : (1 : ℤ[X]).natDegree < (qfac n).natDegree := by simpa using hpos
  have hdl : (1 : ℤ[X]).degree < (qfac n).degree := degree_lt_degree hlt
  refine ⟨h.1.add_of_left hdl, ?_⟩
  rw [natDegree_add_eq_left_of_natDegree_lt hlt, h.2]

private lemma not_factor_n_eq_1 (g h : ℤ[X]) (hg : ¬ IsUnit g) (hh : ¬ IsUnit h)
    (heq : g * h = qfac 1 + 1) : False := by
  have hf : qfac 1 + 1 = (2 : ℤ[X]) := by
    simp only [qfac, prod_range_succ, sum_range_succ, range_zero, sum_empty,
      zero_add, pow_zero]
    norm_num
  rw [hf] at heq
  have hg0 : g ≠ 0 := by
    intro h0; rw [h0, zero_mul] at heq
    have := congrArg (eval 0) heq; simp at this
  have hh0 : h ≠ 0 := by
    intro h0; rw [h0, mul_zero] at heq
    have := congrArg (eval 0) heq; simp at this
  have hdeg : g.natDegree + h.natDegree = 0 := by
    rw [← natDegree_mul hg0 hh0, heq]
    exact natDegree_C (2 : ℤ)
  have hdg : g.natDegree = 0 := by omega
  have hdh : h.natDegree = 0 := by omega
  have hgc : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hdg
  have hhc : h = C (h.coeff 0) := eq_C_of_natDegree_eq_zero hdh
  have hprod : g.coeff 0 * h.coeff 0 = 2 := by
    have := congrArg (eval 0) heq
    rw [eval_mul, hgc, hhc, eval_C, eval_C] at this
    simpa using this
  have hdvd : g.coeff 0 ∣ (2 : ℤ) := ⟨h.coeff 0, hprod.symm⟩
  have habs : (g.coeff 0).natAbs ≤ 2 :=
    Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hdvd)
  have hcases : g.coeff 0 = -2 ∨ g.coeff 0 = -1 ∨ g.coeff 0 = 0 ∨
      g.coeff 0 = 1 ∨ g.coeff 0 = 2 := by omega
  rcases hcases with h1 | h1 | h1 | h1 | h1
  · have : h.coeff 0 = -1 := by rw [h1] at hprod; linarith
    exact hh (by rw [hhc, this]; exact isUnit_C.mpr (by decide))
  · exact hg (by rw [hgc, h1]; exact isUnit_C.mpr (by decide))
  · rw [h1, zero_mul] at hprod; omega
  · exact hg (by rw [hgc, h1]; exact isUnit_C.mpr (by decide))
  · have : h.coeff 0 = 1 := by rw [h1] at hprod; linarith
    exact hh (by rw [hhc, this]; exact isUnit_C.mpr (by decide))

private lemma not_factor_n_eq_2 (g h : ℤ[X]) (hg : ¬ IsUnit g) (hh : ¬ IsUnit h)
    (heq : g * h = qfac 2 + 1) : False := by
  have hm := qfac_add_one_monic_and_deg (n := 2) (by decide)
  have hlc : g.leadingCoeff * h.leadingCoeff = 1 := by
    have h1 := congrArg Polynomial.leadingCoeff heq
    rw [Polynomial.leadingCoeff_mul, hm.1.leadingCoeff] at h1
    exact h1
  have hg0 : g ≠ 0 := by intro h0; rw [h0, Polynomial.leadingCoeff_zero, zero_mul] at hlc; omega
  have hh0 : h ≠ 0 := by intro h0; rw [h0, Polynomial.leadingCoeff_zero, mul_zero] at hlc; omega
  have hdeg : g.natDegree + h.natDegree = 1 := by
    rw [← natDegree_mul hg0 hh0, heq, hm.2]
  have hug : IsUnit g.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨h.leadingCoeff, hlc⟩
  have huh : IsUnit h.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨g.leadingCoeff, by rw [mul_comm]; exact hlc⟩
  rcases (by omega : g.natDegree = 0 ∨ h.natDegree = 0) with hd | hd
  · have hlc0 : g.coeff 0 = g.leadingCoeff := by rw [Polynomial.leadingCoeff, hd]
    exact hg (by rw [eq_C_of_natDegree_eq_zero hd, hlc0]; exact isUnit_C.mpr hug)
  · have hlc0 : h.coeff 0 = h.leadingCoeff := by rw [Polynomial.leadingCoeff, hd]
    exact hh (by rw [eq_C_of_natDegree_eq_zero hd, hlc0]; exact isUnit_C.mpr huh)

private lemma no_linear_factor_n_eq_3 (f : ℤ[X]) (hfdeg : f.natDegree = 1)
    (hflc : IsUnit f.leadingCoeff) (hdvd : f ∣ qfac 3 + 1) : False := by
  have hf3 : qfac 3 + 1 = X ^ 3 + 2 * X ^ 2 + 2 * X + 2 := by
    simp only [qfac, prod_range_succ, sum_range_succ, range_zero, sum_empty,
      zero_add, pow_zero, pow_one]
    ring
  rw [hf3] at hdvd
  have hlc_eq : f.leadingCoeff = 1 ∨ f.leadingCoeff = -1 := Int.isUnit_iff.mp hflc
  have hfx : f = C f.leadingCoeff * X + C (f.coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp [Polynomial.leadingCoeff, hfdeg]
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp [coeff_eq_zero_of_natDegree_lt (show f.natDegree < k + 2 by omega)]
  have hroot : (X ^ 3 + 2 * X ^ 2 + 2 * X + 2 : ℤ[X]).eval (-f.leadingCoeff * f.coeff 0) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    set r : ℤ := -f.leadingCoeff * f.coeff 0
    have he := congrArg (eval r) hq
    have hfe : f.eval r = 0 := by
      rw [hfx, eval_add, eval_mul, eval_C, eval_X, eval_C]
      dsimp [r]
      rcases hlc_eq with h1 | h1 <;> rw [h1] <;> ring
    rw [eval_mul, hfe, zero_mul] at he
    exact he
  have hcdvd : f.coeff 0 ∣ (2 : ℤ) := by
    obtain ⟨q, hq⟩ := hdvd
    have he := congrArg (eval 0) hq
    rw [eval_mul] at he
    refine ⟨q.eval 0, ?_⟩
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa using he
  have habs : (f.coeff 0).natAbs ≤ 2 :=
    Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hcdvd)
  have hcases : f.coeff 0 = -2 ∨ f.coeff 0 = -1 ∨ f.coeff 0 = 0 ∨
      f.coeff 0 = 1 ∨ f.coeff 0 = 2 := by omega
  rcases hlc_eq with hlc1 | hlc1 <;> rcases hcases with hc | hc | hc | hc | hc <;>
    simp [hlc1, hc] at hroot

private lemma not_factor_n_eq_3 (g h : ℤ[X]) (hg : ¬ IsUnit g) (hh : ¬ IsUnit h)
    (heq : g * h = qfac 3 + 1) : False := by
  have hm := qfac_add_one_monic_and_deg (n := 3) (by decide)
  have hlc : g.leadingCoeff * h.leadingCoeff = 1 := by
    have h1 := congrArg Polynomial.leadingCoeff heq
    rw [Polynomial.leadingCoeff_mul, hm.1.leadingCoeff] at h1
    exact h1
  have hg0 : g ≠ 0 := by intro h0; rw [h0, Polynomial.leadingCoeff_zero, zero_mul] at hlc; omega
  have hh0 : h ≠ 0 := by intro h0; rw [h0, Polynomial.leadingCoeff_zero, mul_zero] at hlc; omega
  have hdeg : g.natDegree + h.natDegree = 3 := by
    rw [← natDegree_mul hg0 hh0, heq, hm.2]
  have hug : IsUnit g.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨h.leadingCoeff, hlc⟩
  have huh : IsUnit h.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨g.leadingCoeff, by rw [mul_comm]; exact hlc⟩
  have hgpos : 1 ≤ g.natDegree := by
    by_contra h0
    have hd : g.natDegree = 0 := by omega
    have hlc0 : g.coeff 0 = g.leadingCoeff := by rw [Polynomial.leadingCoeff, hd]
    exact hg (by rw [eq_C_of_natDegree_eq_zero hd, hlc0]; exact isUnit_C.mpr hug)
  have hhpos : 1 ≤ h.natDegree := by
    by_contra h0
    have hd : h.natDegree = 0 := by omega
    have hlc0 : h.coeff 0 = h.leadingCoeff := by rw [Polynomial.leadingCoeff, hd]
    exact hh (by rw [eq_C_of_natDegree_eq_zero hd, hlc0]; exact isUnit_C.mpr huh)
  rcases (by omega : g.natDegree = 1 ∨ h.natDegree = 1) with hd | hd
  · exact no_linear_factor_n_eq_3 g hd hug ⟨h, heq.symm⟩
  · exact no_linear_factor_n_eq_3 h hd huh ⟨g, by rw [mul_comm]; exact heq.symm⟩

private lemma phase_sum_eq_neg_deg {n : ℕ} (hn : 4 ≤ n) (g h : ℤ[X]) (hf : g * h = qfac n + 1)
    (hdeg : g.natDegree + h.natDegree = n * (n - 1) / 2) :
    (-2 * g.derivative.eval (-1) * g.eval (-1) - (g.natDegree : ℤ)) +
      (-2 * h.derivative.eval (-1) * h.eval (-1) - (h.natDegree : ℤ)) =
      -((n * (n - 1) / 2 : ℕ) : ℤ) := by
  have hgh1 : g.eval (-1) * h.eval (-1) = 1 := by
    have := congrArg (eval (-1)) hf
    simp [qfac_eval_neg_one (by omega : 2 ≤ n)] at this
    exact this
  have hgh' : g.derivative.eval (-1) * h.eval (-1) + g.eval (-1) * h.derivative.eval (-1) = 0 := by
    have := congrArg (fun p : ℤ[X] => p.derivative.eval (-1)) hf
    rw [derivative_mul, eval_add, eval_mul, eval_mul, derivative_add, derivative_one, add_zero,
      qfac_deriv_eval_neg_one hn] at this
    exact this
  have hge : h.eval (-1) = g.eval (-1) := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hgh1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  rw [hge] at hgh' ⊢
  have hdegZ : (g.natDegree : ℤ) + (h.natDegree : ℤ) = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
    exact_mod_cast hdeg
  linarith

/-- Inner-phase dichotomy and radial bound: for any nonreciprocal monic factorization
`g * h = [n]_q! + 1` (`n ≥ 4`, `deg g ≤ deg h`) carrying the unconditionally proved
quadratic totient degree bound, all-moduli cyclic reflection, and derivative phase-locking
on all good moduli `d ≤ n`, the phase exponent `a = -2 * g'(-1) * g(-1) - deg g`
satisfies `4 * D < -5 * a` (i.e. `a < -0.8 * D`). -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ g h : ℤ[X],
    let e := Int.castRingHom ℂ
    let D := n * (n - 1) / 2
    let Kg := -2 * g.derivative.eval (-1) * g.eval (-1)
    let Kh := -2 * h.derivative.eval (-1) * h.eval (-1)
    let a := Kg - (g.natDegree : ℤ)
    let b := Kh - (h.natDegree : ℤ)
    let S := (Icc 1 n).filter fun d => ∀ p ∈ d.primeFactors, p = 2 ∨ 2 * p ^ d.factorization p ≤ n
    g.Monic → h.Monic →
    g * h = (∏ i ∈ range n, ∑ j ∈ range (i + 1), (X : ℤ[X]) ^ j) + 1 →
    0 < g.natDegree → g.natDegree ≤ h.natDegree → g.natDegree + h.natDegree = D →
    (∀ z : ℂ, z ≠ 0 → g.eval₂ e z = 0 → g.eval₂ e z⁻¹ ≠ 0) →
    (∀ z : ℂ, z ≠ 0 → h.eval₂ e z = 0 → h.eval₂ e z⁻¹ ≠ 0) →
    (∑ m ∈ Icc 1 n, Nat.totient m) ≤ 4 * g.natDegree →
    (∀ m ∈ Icc 1 n, ∃ k : ℕ, ∀ z : ℂ, z ^ m = 1 → g.eval₂ e z = z ^ k * g.eval₂ e z⁻¹) →
    (∀ m ∈ Icc 1 n, ∃ k : ℕ, ∀ z : ℂ, z ^ m = 1 → h.eval₂ e z = z ^ k * h.eval₂ e z⁻¹) →
    (∀ m ∈ S, ∀ z : ℂ, z ^ m = 1 → g.eval₂ e z = z ^ Kg * g.eval₂ e z⁻¹) →
    (∀ m ∈ S, ∀ z : ℂ, z ^ m = 1 → h.eval₂ e z = z ^ Kh * h.eval₂ e z⁻¹) →
    (∑ d ∈ S, Nat.totient d) ≤ g.natDegree + a.natAbs →
    (∑ d ∈ S, Nat.totient d) ≤ h.natDegree + b.natAbs →
    a + b = -(D : ℤ) →
    4 * (D : ℤ) < -5 * a

/-- Outer-arc exclusion: no nonreciprocal monic factorization `g * h = [n]_q! + 1`
(`n ≥ 4`, `deg g ≤ deg h`) with the proved cyclic/phase invariants can satisfy
`4 * D < -5 * a` (where `a = -2 * g'(-1) * g(-1) - deg g`). -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ g h : ℤ[X],
    let e := Int.castRingHom ℂ
    let D := n * (n - 1) / 2
    let Kg := -2 * g.derivative.eval (-1) * g.eval (-1)
    let Kh := -2 * h.derivative.eval (-1) * h.eval (-1)
    let a := Kg - (g.natDegree : ℤ)
    let b := Kh - (h.natDegree : ℤ)
    let S := (Icc 1 n).filter fun d => ∀ p ∈ d.primeFactors, p = 2 ∨ 2 * p ^ d.factorization p ≤ n
    g.Monic → h.Monic →
    g * h = (∏ i ∈ range n, ∑ j ∈ range (i + 1), (X : ℤ[X]) ^ j) + 1 →
    0 < g.natDegree → g.natDegree ≤ h.natDegree → g.natDegree + h.natDegree = D →
    (∀ z : ℂ, z ≠ 0 → g.eval₂ e z = 0 → g.eval₂ e z⁻¹ ≠ 0) →
    (∀ z : ℂ, z ≠ 0 → h.eval₂ e z = 0 → h.eval₂ e z⁻¹ ≠ 0) →
    (∑ m ∈ Icc 1 n, Nat.totient m) ≤ 4 * g.natDegree →
    (∀ m ∈ Icc 1 n, ∃ k : ℕ, ∀ z : ℂ, z ^ m = 1 → g.eval₂ e z = z ^ k * g.eval₂ e z⁻¹) →
    (∀ m ∈ Icc 1 n, ∃ k : ℕ, ∀ z : ℂ, z ^ m = 1 → h.eval₂ e z = z ^ k * h.eval₂ e z⁻¹) →
    (∀ m ∈ S, ∀ z : ℂ, z ^ m = 1 → g.eval₂ e z = z ^ Kg * g.eval₂ e z⁻¹) →
    (∀ m ∈ S, ∀ z : ℂ, z ^ m = 1 → h.eval₂ e z = z ^ Kh * h.eval₂ e z⁻¹) →
    (∑ d ∈ S, Nat.totient d) ≤ g.natDegree + a.natAbs →
    (∑ d ∈ S, Nat.totient d) ≤ h.natDegree + b.natAbs →
    a + b = -(D : ℤ) →
    4 * (D : ℤ) < -5 * a →
    False

theorem main : H1 → H2 → OMA.R_mo_324865_R1.H1 := by
  intro hH1 hH2 n hn g h hg hh hmul
  by_contra hno
  push Not at hno
  have hpair_g : ∀ z : ℂ, z ≠ 0 → g.eval₂ ιℤ z = 0 → g.eval₂ ιℤ z⁻¹ ≠ 0 :=
    fun z hz hgz => hno z hz g (by simp) hgz
  have hpair_h : ∀ z : ℂ, z ≠ 0 → h.eval₂ ιℤ z = 0 → h.eval₂ ιℤ z⁻¹ ≠ 0 :=
    fun z hz hhz => hno z hz h (by simp) hhz
  by_cases hn4 : 4 ≤ n
  · change g * h = qfac n + 1 at hmul
    have hmF := qfac_add_one_monic_and_deg (n := n) (by omega)
    have hlc : g.leadingCoeff * h.leadingCoeff = 1 := by
      have h1 := congrArg Polynomial.leadingCoeff hmul
      rw [Polynomial.leadingCoeff_mul, hmF.1.leadingCoeff] at h1
      exact h1
    have hlc_cases : (g.leadingCoeff = 1 ∧ h.leadingCoeff = 1) ∨
        (g.leadingCoeff = -1 ∧ h.leadingCoeff = -1) :=
      Int.mul_eq_one_iff_eq_one_or_neg_one.mp hlc
    have hex_monic : ∃ g' h' : ℤ[X],
        g'.Monic ∧ h'.Monic ∧ g' * h' = qfac n + 1 ∧ ¬ IsUnit g' ∧ ¬ IsUnit h' ∧
        (∀ z : ℂ, z ≠ 0 → g'.eval₂ ιℤ z = 0 → g'.eval₂ ιℤ z⁻¹ ≠ 0) ∧
        (∀ z : ℂ, z ≠ 0 → h'.eval₂ ιℤ z = 0 → h'.eval₂ ιℤ z⁻¹ ≠ 0) := by
      rcases hlc_cases with ⟨hgl, hhl⟩ | ⟨hgl, hhl⟩
      · exact ⟨g, h, hgl, hhl, hmul, hg, hh, hpair_g, hpair_h⟩
      · refine ⟨-g, -h, ?_, ?_, by rw [neg_mul_neg]; exact hmul,
          fun hu => hg (by simpa using hu.neg), fun hu => hh (by simpa using hu.neg), ?_, ?_⟩
        · change (-g).leadingCoeff = 1
          rw [leadingCoeff_neg, hgl]; norm_num
        · change (-h).leadingCoeff = 1
          rw [leadingCoeff_neg, hhl]; norm_num
        · intro z hz h1 h2
          simp only [eval₂_neg, neg_eq_zero] at h1 h2
          exact hpair_g z hz h1 h2
        · intro z hz h1 h2
          simp only [eval₂_neg, neg_eq_zero] at h1 h2
          exact hpair_h z hz h1 h2
    obtain ⟨g1, h1, hmg1, hmh1, hmul1, hng1, hnh1, hpg1, hph1⟩ := hex_monic
    have hex_ord : ∃ g2 h2 : ℤ[X],
        g2.Monic ∧ h2.Monic ∧ g2 * h2 = qfac n + 1 ∧ ¬ IsUnit g2 ∧ ¬ IsUnit h2 ∧
        g2.natDegree ≤ h2.natDegree ∧
        (∀ z : ℂ, z ≠ 0 → g2.eval₂ ιℤ z = 0 → g2.eval₂ ιℤ z⁻¹ ≠ 0) ∧
        (∀ z : ℂ, z ≠ 0 → h2.eval₂ ιℤ z = 0 → h2.eval₂ ιℤ z⁻¹ ≠ 0) := by
      by_cases hle : g1.natDegree ≤ h1.natDegree
      · exact ⟨g1, h1, hmg1, hmh1, hmul1, hng1, hnh1, hle, hpg1, hph1⟩
      · exact ⟨h1, g1, hmh1, hmg1, by rw [mul_comm]; exact hmul1, hnh1, hng1, by omega, hph1, hpg1⟩
    obtain ⟨g2, h2, hmg2, hmh2, hmul2, hng2, hnh2, hord2, hpg2, hph2⟩ := hex_ord
    have hg2_pos : 0 < g2.natDegree := by
      by_contra h0
      have hd : g2.natDegree = 0 := by omega
      have h1 : g2 = 1 := by
        rw [eq_C_of_natDegree_eq_zero hd]
        have : g2.coeff 0 = 1 := by simpa [Polynomial.leadingCoeff, hd] using hmg2.leadingCoeff
        rw [this, map_one]
      exact hng2 (h1 ▸ isUnit_one)
    have hh2_pos : 0 < h2.natDegree := lt_of_lt_of_le hg2_pos hord2
    have hdeg_sum : g2.natDegree + h2.natDegree = n * (n - 1) / 2 := by
      rw [← hmg2.natDegree_mul hmh2, hmul2, hmF.2]
    have hc_prod : g2.coeff 0 * h2.coeff 0 = 2 := by
      have he := congrArg (eval 0) hmul2
      rw [eval_mul, eval_add, eval_one, qfac_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero,
        ← Polynomial.coeff_zero_eq_eval_zero] at he
      simpa using he
    have hcg2 : g2.coeff 0 ≠ 0 := by intro h0; rw [h0, zero_mul] at hc_prod; omega
    have hch2 : h2.coeff 0 ≠ 0 := by intro h0; rw [h0, mul_zero] at hc_prod; omega
    have hsam_g : ∀ m : ℕ, 1 ≤ m → m ≤ n → ∃ k : ℕ, ∀ z : ℂ, z ^ m = 1 →
        g2.eval₂ ιℤ z = z ^ k * g2.eval₂ ιℤ z⁻¹ := by
      intro m hm1 hmn
      have : NeZero m := ⟨by omega⟩
      exact samples (m := m) hmn g2 h2 hmul2
    have hsam_h : ∀ m : ℕ, 1 ≤ m → m ≤ n → ∃ k : ℕ, ∀ z : ℂ, z ^ m = 1 →
        h2.eval₂ ιℤ z = z ^ k * h2.eval₂ ιℤ z⁻¹ := by
      intro m hm1 hmn
      have : NeZero m := ⟨by omega⟩
      exact samples (m := m) hmn h2 g2 (by rw [mul_comm]; exact hmul2)
    have hdeg_b := degree_bound g2 hg2_pos hcg2 hpg2 hsam_g
    have hgood_g := goodMod_samples hn4 g2 h2 hmul2
    have hgood_h := goodMod_samples hn4 h2 g2 (by rw [mul_comm]; exact hmul2)
    let Sgood : Finset ℕ := (Icc 1 n).filter
      (fun d => ∀ p ∈ d.primeFactors, p = 2 ∨ 2 * p ^ (d.factorization p) ≤ n)
    have hSpos : ∀ m ∈ Sgood, 0 < m := fun m hm => by
      have := (mem_Icc.mp (mem_filter.mp hm).1).1; omega
    have hsam_g' : ∀ m ∈ Icc 1 n, ∃ k : ℕ, ∀ z : ℂ, z ^ m = 1 →
        g2.eval₂ ιℤ z = z ^ k * g2.eval₂ ιℤ z⁻¹ :=
      fun m hm => hsam_g m (mem_Icc.mp hm).1 (mem_Icc.mp hm).2
    have hsam_h' : ∀ m ∈ Icc 1 n, ∃ k : ℕ, ∀ z : ℂ, z ^ m = 1 →
        h2.eval₂ ιℤ z = z ^ k * h2.eval₂ ιℤ z⁻¹ :=
      fun m hm => hsam_h m (mem_Icc.mp hm).1 (mem_Icc.mp hm).2
    have hgood_g' : ∀ m ∈ Sgood, ∀ z : ℂ, z ^ m = 1 →
        g2.eval₂ ιℤ z = z ^ (-2 * g2.derivative.eval (-1) * g2.eval (-1)) * g2.eval₂ ιℤ z⁻¹ :=
      fun m hm => hgood_g m (mem_Icc.mp (mem_filter.mp hm).1).1
        (mem_Icc.mp (mem_filter.mp hm).1).2 (mem_filter.mp hm).2
    have hgood_h' : ∀ m ∈ Sgood, ∀ z : ℂ, z ^ m = 1 →
        h2.eval₂ ιℤ z = z ^ (-2 * h2.derivative.eval (-1) * h2.eval (-1)) * h2.eval₂ ιℤ z⁻¹ :=
      fun m hm => hgood_h m (mem_Icc.mp (mem_filter.mp hm).1).1
        (mem_Icc.mp (mem_filter.mp hm).1).2 (mem_filter.mp hm).2
    have hpb_g := phase_bound Sgood hSpos g2 (-2 * g2.derivative.eval (-1) * g2.eval (-1))
      hg2_pos hcg2 hpg2 hgood_g'
    have hpb_h := phase_bound Sgood hSpos h2 (-2 * h2.derivative.eval (-1) * h2.eval (-1))
      hh2_pos hch2 hph2 hgood_h'
    have hsum_ab := phase_sum_eq_neg_deg hn4 g2 h2 hmul2 hdeg_sum
    have hphase := hH1 n hn4 g2 h2 hmg2 hmh2 hmul2 hg2_pos hord2 hdeg_sum hpg2 hph2
      hdeg_b hsam_g' hsam_h' hgood_g' hgood_h' hpb_g hpb_h hsum_ab
    exact hH2 n hn4 g2 h2 hmg2 hmh2 hmul2 hg2_pos hord2 hdeg_sum hpg2 hph2
      hdeg_b hsam_g' hsam_h' hgood_g' hgood_h' hpb_g hpb_h hsum_ab hphase
  · have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact not_factor_n_eq_1 g h hg hh hmul
    · exact not_factor_n_eq_2 g h hg hh hmul
    · exact not_factor_n_eq_3 g h hg hh hmul

end
end OMA.R_mo_324865_R1_H1_R1
