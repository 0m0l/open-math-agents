import OMAStatements.S_mo_259205
import Mathlib

/-!
# Proof of MathOverflow 259205 (first bullet): abstract Euler product over `P →₀ ℕ`

- Define `zterm p := χ p * (N p : ℂ) ^ (-s)`. Since `1 < N p`, `0 < s.re`, and `‖χ p‖ ≤ 1`,
  we have `‖zterm p‖ ≤ (N p) ^ (-s.re) < 1`.
- The general term factors multiplicatively as `xterm f = f.prod (fun p e ↦ zterm p ^ e)`.
- On any finite set `S : Finset P`, induction over `S` splits `{f // f.support ⊆ insert a S}` as
  `ℕ × {f // f.support ⊆ S}` and evaluates the geometric series to give
  `∑' f : {f // f.support ⊆ S}, ‖xterm f‖ = ∏ p ∈ S, (1 - ‖zterm p‖)⁻¹` and
  `∑' f : {f // f.support ⊆ S}, xterm f = ∏ p ∈ S, (1 - zterm p)⁻¹`.
- Because `Summable (‖zterm ·‖)`, `(1 - ‖zterm p‖)⁻¹ ≤ exp (2 ‖zterm p‖)` cofinitely, so the
  majorant products are uniformly bounded, giving `Summable (‖xterm ·‖)`.
- Writing `(1 - zterm p)⁻¹ = 1 + zterm p / (1 - zterm p)` gives `Multipliable` via
  `multipliable_one_add_of_summable`.
- Comparing partial sums over `Finset (P →₀ ℕ)` with `S : Finset P` via `tendsto_nhds_unique`
  yields the Euler product identity.
-/

namespace OMA.P_mo_259205

private lemma norm_rpow_neg_s {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖(x : ℂ) ^ (-s)‖ = x ^ (-s.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re]

private lemma cpow_ofReal_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    ((x * y : ℝ) : ℂ) ^ s = (x : ℂ) ^ s * (y : ℂ) ^ s := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (mul_pos hx hy).ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),
      ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hy.le, ← Complex.ofReal_log (mul_pos hx hy).le,
      Real.log_mul hx.ne' hy.ne', Complex.ofReal_add]

private lemma cpow_ofReal_pow {x : ℝ} (hx : 0 < x) (n : ℕ) (s : ℂ) :
    ((x ^ n : ℝ) : ℂ) ^ s = ((x : ℂ) ^ s) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, cpow_ofReal_mul (pow_pos hx n) hx s, ih]

private lemma term_eq_prod {P : Type} (N : P → ℝ) (hN : ∀ p, 1 < N p)
    (χ : P → ℂ) (s : ℂ) (f : P →₀ ℕ) :
    (f.prod (fun p e ↦ χ p ^ e)) * ((f.prod (fun p e ↦ N p ^ e) : ℝ) : ℂ) ^ (-s) =
      f.prod (fun p e ↦ (χ p * ((N p : ℝ) : ℂ) ^ (-s)) ^ e) := by
  unfold Finsupp.prod
  have h1 : ∀ S : Finset P,
      ((∏ p ∈ S, N p ^ f p : ℝ) : ℂ) ^ (-s) =
        ∏ p ∈ S, (((N p : ℝ) : ℂ) ^ (-s)) ^ f p := fun S ↦ by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
          cpow_ofReal_mul (pow_pos (lt_trans zero_lt_one (hN a)) _)
            (Finset.prod_pos fun p _ ↦ pow_pos (lt_trans zero_lt_one (hN p)) _) (-s),
          cpow_ofReal_pow (lt_trans zero_lt_one (hN a)) (f a) (-s), ih]
  rw [h1 f.support, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ (mul_pow _ _ _).symm

private noncomputable def finEquiv {P : Type} [DecidableEq P] (a : P) (S : Finset P) (ha : a ∉ S) :
    (ℕ × {f : P →₀ ℕ // f.support ⊆ S}) ≃ {f : P →₀ ℕ // f.support ⊆ insert a S} where
  toFun p := ⟨Finsupp.single a p.1 + p.2.1, by
    intro x hx
    rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hx
    by_cases hxa : x = a
    · subst hxa; exact Finset.mem_insert_self x S
    · have : p.2.1 x ≠ 0 := by simpa [Finsupp.single_eq_of_ne hxa] using hx
      exact Finset.mem_insert_of_mem (p.2.2 (Finsupp.mem_support_iff.mpr this))⟩
  invFun g := (g.1 a, ⟨g.1.erase a, by
    intro x hx
    rw [Finsupp.mem_support_iff, Finsupp.erase_apply] at hx
    split_ifs at hx with hxa
    · exact absurd rfl hx
    · have := g.2 (Finsupp.mem_support_iff.mpr hx)
      exact (Finset.mem_insert.mp this).resolve_left hxa⟩)
  left_inv p := by
    have hpa : p.2.1 a = 0 := by
      by_contra h
      exact ha (p.2.2 (Finsupp.mem_support_iff.mpr h))
    refine Prod.ext (by simp [hpa]) (Subtype.ext ?_)
    ext x
    by_cases hxa : x = a
    · subst hxa; simp [hpa]
    · simp [Finsupp.erase_ne hxa]
  right_inv g := Subtype.ext <| by
    ext x
    by_cases hxa : x = a
    · subst hxa; simp
    · simp [Finsupp.single_eq_of_ne hxa, Finsupp.erase_ne hxa]

private lemma prod_insert_eq {P : Type} [DecidableEq P] {α : Type*} [CommMonoid α]
    (z : P → α) (a : P) (S : Finset P) (ha : a ∉ S)
    (n : ℕ) (f : {f : P →₀ ℕ // f.support ⊆ S}) :
    (finEquiv a S ha (n, f)).1.prod (fun p e ↦ z p ^ e) =
      z a ^ n * f.1.prod (fun p e ↦ z p ^ e) := by
  have hfa : f.1 a = 0 := by
    by_contra h; exact ha (f.2 (Finsupp.mem_support_iff.mpr h))
  have hsupp : (Finsupp.single a n + f.1).support ⊆ insert a f.1.support := by
    intro x hx
    rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hx
    by_cases hxa : x = a
    · subst hxa; exact Finset.mem_insert_self x _
    · have : f.1 x ≠ 0 := by simpa [Finsupp.single_eq_of_ne hxa] using hx
      exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr this)
  have hprod : (Finsupp.single a n + f.1).prod (fun p e ↦ z p ^ e) =
      ∏ p ∈ insert a f.1.support, z p ^ ((Finsupp.single a n + f.1) p) := by
    unfold Finsupp.prod
    refine Finset.prod_subset hsupp fun p _ hp ↦ ?_
    have : (Finsupp.single a n + f.1) p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [this]
  change (Finsupp.single a n + f.1).prod (fun p e ↦ z p ^ e) = _
  rw [hprod, Finset.prod_insert (by intro h; exact ha (f.2 h))]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, hfa, add_zero]
  congr 1
  unfold Finsupp.prod
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpa : p ≠ a := fun h ↦ ha (h ▸ f.2 hp)
  simp [Finsupp.single_eq_of_ne hpa]

private lemma fin_norm_summable_and_tsum {P : Type} [DecidableEq P]
    (z : P → ℂ) (hz : ∀ p, ‖z p‖ < 1) (S : Finset P) :
    Summable (fun f : {f : P →₀ ℕ // f.support ⊆ S} ↦ ‖f.1.prod (fun p e ↦ z p ^ e)‖) ∧
      (∑' f : {f : P →₀ ℕ // f.support ⊆ S}, ‖f.1.prod (fun p e ↦ z p ^ e)‖) =
        ∏ p ∈ S, (1 - ‖z p‖)⁻¹ := by
  induction S using Finset.induction_on with
  | empty =>
    have huniq : ∀ f : {f : P →₀ ℕ // f.support ⊆ ∅}, f = ⟨0, by simp⟩ := fun f ↦
      Subtype.ext <| by
        ext p; by_contra h; exact Finset.notMem_empty p (f.2 (Finsupp.mem_support_iff.mpr h))
    have : Subsingleton {f : P →₀ ℕ // f.support ⊆ ∅} := ⟨fun a b ↦ (huniq a).trans (huniq b).symm⟩
    have : Finite {f : P →₀ ℕ // f.support ⊆ ∅} := Finite.of_subsingleton
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_eq_single (⟨0, by simp⟩ : {f : P →₀ ℕ // f.support ⊆ ∅}) (fun f hf ↦ (hf (huniq f)).elim)]
    simp
  | @insert a S ha ih =>
    obtain ⟨ihS, ihEq⟩ := ih
    let e := finEquiv a S ha
    have hgeom : Summable (fun n : ℕ ↦ ‖z a‖ ^ n) :=
      summable_geometric_of_lt_one (norm_nonneg _) (hz a)
    have hprod_sum : Summable (fun p : ℕ × {f : P →₀ ℕ // f.support ⊆ S} ↦
        ‖z a‖ ^ p.1 * ‖p.2.1.prod (fun q k ↦ z q ^ k)‖) :=
      hgeom.mul_of_nonneg ihS (fun _ ↦ by positivity) (fun _ ↦ norm_nonneg _)
    have hcomp : ∀ p : ℕ × {f : P →₀ ℕ // f.support ⊆ S},
        ‖(e p).1.prod (fun q k ↦ z q ^ k)‖ =
          ‖z a‖ ^ p.1 * ‖p.2.1.prod (fun q k ↦ z q ^ k)‖ := fun p ↦ by
      rw [prod_insert_eq z a S ha p.1 p.2, norm_mul, norm_pow]
    have hsum_e : Summable (fun p : ℕ × {f : P →₀ ℕ // f.support ⊆ S} ↦
        ‖(e p).1.prod (fun q k ↦ z q ^ k)‖) := hprod_sum.congr (fun p ↦ (hcomp p).symm)
    refine ⟨e.summable_iff.mp hsum_e, ?_⟩
    have hgn : Summable (fun n : ℕ ↦ ‖‖z a‖ ^ n‖) := by
      simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hgeom
    have hsn : Summable (fun f : {f : P →₀ ℕ // f.support ⊆ S} ↦ ‖‖f.1.prod (fun p e ↦ z p ^ e)‖‖) := by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using ihS
    rw [← e.tsum_eq, tsum_congr hcomp,
        ← tsum_mul_tsum_of_summable_norm hgn hsn,
        tsum_geometric_of_lt_one (norm_nonneg _) (hz a), ihEq, Finset.prod_insert ha]

private lemma fin_tsum_eq {P : Type} [DecidableEq P]
    (z : P → ℂ) (hz : ∀ p, ‖z p‖ < 1) (S : Finset P) :
    (∑' f : {f : P →₀ ℕ // f.support ⊆ S}, f.1.prod (fun p e ↦ z p ^ e)) =
      ∏ p ∈ S, (1 - z p)⁻¹ := by
  induction S using Finset.induction_on with
  | empty =>
    have huniq : ∀ f : {f : P →₀ ℕ // f.support ⊆ ∅}, f = ⟨0, by simp⟩ := fun f ↦
      Subtype.ext <| by
        ext p; by_contra h; exact Finset.notMem_empty p (f.2 (Finsupp.mem_support_iff.mpr h))
    rw [tsum_eq_single (⟨0, by simp⟩ : {f : P →₀ ℕ // f.support ⊆ ∅}) (fun f hf ↦ (hf (huniq f)).elim)]
    simp
  | @insert a S ha ih =>
    let e := finEquiv a S ha
    have hgeom_n : Summable (fun n : ℕ ↦ ‖z a ^ n‖) := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hz a)
    have hS_n := (fin_norm_summable_and_tsum z hz S).1
    have hcomp : ∀ p : ℕ × {f : P →₀ ℕ // f.support ⊆ S},
        (e p).1.prod (fun q k ↦ z q ^ k) =
          z a ^ p.1 * p.2.1.prod (fun q k ↦ z q ^ k) := fun p ↦
      prod_insert_eq z a S ha p.1 p.2
    rw [← e.tsum_eq, tsum_congr hcomp,
        ← tsum_mul_tsum_of_summable_norm hgeom_n hS_n,
        tsum_geometric_of_norm_lt_one (hz a), ih, Finset.prod_insert ha]

private lemma multipliable_inv_one_sub {P : Type} (z : P → ℂ) (hz : ∀ p, ‖z p‖ < 1)
    (hsum : Summable (fun p ↦ ‖z p‖)) :
    Multipliable (fun p : P ↦ (1 - z p)⁻¹) := by
  have heq : (fun p : P ↦ (1 - z p)⁻¹) = (fun p : P ↦ 1 + z p / (1 - z p)) := by
    funext p
    have hne : 1 - z p ≠ 0 := by
      intro h; have : z p = 1 := (sub_eq_zero.mp h).symm
      have hp := hz p; rw [this, norm_one] at hp; exact lt_irrefl 1 hp
    field_simp [hne]; ring
  rw [heq]
  refine multipliable_one_add_of_summable ?_
  have hcof : ∀ᶠ p : P in Filter.cofinite, ‖z p‖ ≤ 1 / 2 := by
    have ht := hsum.tendsto_cofinite_zero
    exact ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hle : ∀ᶠ p : P in Filter.cofinite, ‖z p / (1 - z p)‖ ≤ 2 * ‖z p‖ := by
    filter_upwards [hcof] with p hp
    have hden : (1 / 2 : ℝ) ≤ ‖1 - z p‖ := by
      have := norm_sub_norm_le (1 : ℂ) (z p)
      rw [norm_one] at this; linarith
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (z p)]
  exact (hsum.mul_left 2).of_norm_bounded_eventually (by simpa [norm_norm] using hle)

end OMA.P_mo_259205

theorem OMA.solution : type_of% @OMA.S_mo_259205.main := by
  classical
  intro P N hN χ hχ s hs hsumN
  let z : P → ℂ := fun p ↦ χ p * ((N p : ℝ) : ℂ) ^ (-s)
  have hz_le : ∀ p : P, ‖z p‖ ≤ (N p) ^ (-s.re) := fun p ↦ by
    dsimp only [z]
    rw [norm_mul, OMA.P_mo_259205.norm_rpow_neg_s (lt_trans zero_lt_one (hN p)) s]
    calc ‖χ p‖ * (N p) ^ (-s.re) ≤ 1 * (N p) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hχ p) (Real.rpow_nonneg (lt_trans zero_lt_one (hN p)).le _)
      _ = (N p) ^ (-s.re) := one_mul _
  have hz_lt : ∀ p : P, ‖z p‖ < 1 := fun p ↦
    lt_of_le_of_lt (hz_le p) (Real.rpow_lt_one_of_one_lt_of_neg (hN p) (by linarith))
  have hz_sum : Summable (fun p : P ↦ ‖z p‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hz_le hsumN
  have hprod_real_mult : Multipliable (fun p : P ↦ (1 - ‖z p‖)⁻¹) := by
    have heq : (fun p : P ↦ (1 - ‖z p‖)⁻¹) = (fun p : P ↦ 1 + ‖z p‖ / (1 - ‖z p‖)) := by
      funext p
      have hne : 1 - ‖z p‖ ≠ 0 := by linarith [hz_lt p]
      field_simp [hne]; ring
    rw [heq]
    refine multipliable_one_add_of_summable ?_
    have hcof : ∀ᶠ p : P in Filter.cofinite, ‖z p‖ ≤ 1 / 2 :=
      hz_sum.tendsto_cofinite_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hle : ∀ᶠ p : P in Filter.cofinite, ‖‖‖z p‖ / (1 - ‖z p‖)‖‖ ≤ 2 * ‖z p‖ := by
      filter_upwards [hcof] with p hp
      rw [norm_norm, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (by linarith)),
          div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (z p)]
    exact (hz_sum.mul_left 2).of_norm_bounded_eventually hle
  have hprod_real_ge : ∀ S : Finset P,
      ∏ p ∈ S, (1 - ‖z p‖)⁻¹ ≤ ∏' p : P, (1 - ‖z p‖)⁻¹ := fun S ↦ by
    have h1 : ∀ p : P, 1 ≤ (1 - ‖z p‖)⁻¹ := fun p ↦ by
      rw [one_le_inv₀ (by linarith [hz_lt p])]; linarith [norm_nonneg (z p)]
    refine ge_of_tendsto hprod_real_mult.hasProd ?_
    refine Filter.eventually_atTop.mpr ⟨S, fun T hST ↦ ?_⟩
    rw [← Finset.prod_sdiff hST]
    have hge : 1 ≤ ∏ p ∈ T \ S, (1 - ‖z p‖)⁻¹ := by
      have : ∀ U : Finset P, 1 ≤ ∏ p ∈ U, (1 - ‖z p‖)⁻¹ := fun U ↦ by
        induction U using Finset.induction_on with
        | empty => simp
        | @insert a U ha ih =>
          rw [Finset.prod_insert ha]
          exact one_le_mul_of_one_le_of_one_le (h1 a) ih
      exact this (T \ S)
    have hnn : 0 ≤ ∏ p ∈ S, (1 - ‖z p‖)⁻¹ :=
      Finset.prod_nonneg fun p _ ↦ le_trans zero_le_one (h1 p)
    exact le_mul_of_one_le_left hnn hge
  have hsum_norm : Summable (fun f : P →₀ ℕ ↦ ‖f.prod (fun p e ↦ z p ^ e)‖) := by
    refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
      (c := ∏' p : P, (1 - ‖z p‖)⁻¹) fun t ↦ ?_
    let S : Finset P := t.biUnion Finsupp.support
    have hsub : ∀ f ∈ t, f.support ⊆ S := fun f hf ↦ Finset.subset_biUnion_of_mem _ hf
    let t' : Finset {f : P →₀ ℕ // f.support ⊆ S} :=
      t.attach.image (fun x ↦ ⟨x.1, hsub x.1 x.2⟩)
    calc ∑ f ∈ t, ‖f.prod (fun p e ↦ z p ^ e)‖
        = ∑ f ∈ t', ‖f.1.prod (fun p e ↦ z p ^ e)‖ := by
          rw [Finset.sum_image (by intro x _ y _ h; exact Subtype.ext (Subtype.mk.inj h))]
          exact (Finset.sum_attach t (fun f ↦ ‖f.prod (fun p e ↦ z p ^ e)‖)).symm
      _ ≤ ∑' f : {f : P →₀ ℕ // f.support ⊆ S}, ‖f.1.prod (fun p e ↦ z p ^ e)‖ :=
          (OMA.P_mo_259205.fin_norm_summable_and_tsum z hz_lt S).1.sum_le_tsum t'
            (fun _ _ ↦ norm_nonneg _)
      _ = ∏ p ∈ S, (1 - ‖z p‖)⁻¹ :=
          (OMA.P_mo_259205.fin_norm_summable_and_tsum z hz_lt S).2
      _ ≤ ∏' p : P, (1 - ‖z p‖)⁻¹ := hprod_real_ge S
  have hmult : Multipliable (fun p : P ↦ (1 - z p)⁻¹) :=
    OMA.P_mo_259205.multipliable_inv_one_sub z hz_lt hz_sum
  have hfactor : ∀ f : P →₀ ℕ,
      (f.prod (fun p e ↦ χ p ^ e)) * ((f.prod (fun p e ↦ N p ^ e) : ℝ) : ℂ) ^ (-s) =
        f.prod (fun p e ↦ z p ^ e) := fun f ↦
    OMA.P_mo_259205.term_eq_prod N hN χ s f
  refine ⟨hsum_norm.congr (fun f ↦ by rw [hfactor f]), hmult, ?_⟩
  rw [tsum_congr hfactor]
  have htend_prod : Filter.Tendsto (fun S : Finset P ↦ ∏ p ∈ S, (1 - z p)⁻¹)
      Filter.atTop (nhds (∏' p : P, (1 - z p)⁻¹)) := hmult.hasProd
  have htend_sum : Filter.Tendsto (fun S : Finset P ↦ ∏ p ∈ S, (1 - z p)⁻¹)
      Filter.atTop (nhds (∑' f : P →₀ ℕ, f.prod (fun p e ↦ z p ^ e))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hhas : Filter.Tendsto (fun t : Finset (P →₀ ℕ) ↦ ∑ f ∈ t, ‖f.prod (fun p e ↦ z p ^ e)‖) Filter.atTop (nhds (∑' f : P →₀ ℕ, ‖f.prod (fun p e ↦ z p ^ e)‖)) := hsum_norm.hasSum
    rw [Metric.tendsto_atTop] at hhas
    obtain ⟨t, ht⟩ := hhas ε hε
    let S0 : Finset P := t.biUnion Finsupp.support
    refine ⟨S0, fun S hS ↦ ?_⟩
    rw [← OMA.P_mo_259205.fin_tsum_eq z hz_lt S, dist_eq_norm]
    let xterm : (P →₀ ℕ) → ℂ := fun f ↦ f.prod (fun p e ↦ z p ^ e)
    let U : Set (P →₀ ℕ) := {f | f.support ⊆ S}
    have hsum_c : Summable xterm := hsum_norm.of_norm
    have hsplit : (∑' f : P →₀ ℕ, xterm f) =
        (∑' f : U, xterm f.1) + (∑' f : (Uᶜ : Set (P →₀ ℕ)), xterm f.1) :=
      (hsum_c.tsum_subtype_add_tsum_subtype_compl U).symm
    have hsub_eq : (∑' f : {f : P →₀ ℕ // f.support ⊆ S}, xterm f.1) - (∑' f : P →₀ ℕ, xterm f) =
        -(∑' f : (Uᶜ : Set (P →₀ ℕ)), xterm f.1) := by
      change (∑' f : U, xterm f.1) - (∑' f : P →₀ ℕ, xterm f) = _
      rw [hsplit]; ring
    rw [hsub_eq, norm_neg]
    have hcompl_n : Summable (fun f : (Uᶜ : Set (P →₀ ℕ)) ↦ ‖xterm f.1‖) := hsum_norm.subtype _
    have hbd1 : ‖∑' f : (Uᶜ : Set (P →₀ ℕ)), xterm f.1‖ ≤
        ∑' f : (Uᶜ : Set (P →₀ ℕ)), ‖xterm f.1‖ := norm_tsum_le_tsum_norm hcompl_n
    have hbd2 : (∑' f : (Uᶜ : Set (P →₀ ℕ)), ‖xterm f.1‖) ≤
        (∑' f : P →₀ ℕ, ‖xterm f‖) - ∑ f ∈ t, ‖xterm f‖ := by
      have ht_disj : ∀ f : (Uᶜ : Set (P →₀ ℕ)), f.1 ∉ t := fun f hft ↦
        f.2 ((Finset.subset_biUnion_of_mem Finsupp.support hft).trans hS)
      have ht_le : ∀ w : Finset (Uᶜ : Set (P →₀ ℕ)),
          ∑ f ∈ w, ‖xterm f.1‖ ≤ (∑' f : P →₀ ℕ, ‖xterm f‖) - ∑ f ∈ t, ‖xterm f‖ := fun w ↦ by
        let w' : Finset (P →₀ ℕ) := w.image Subtype.val
        have hdisj : Disjoint w' t := by
          rw [Finset.disjoint_left]
          intro f hfw hft
          rcases Finset.mem_image.mp hfw with ⟨⟨g, hg⟩, _, rfl⟩
          exact ht_disj ⟨g, hg⟩ hft
        have hle := hsum_norm.sum_le_tsum (w' ∪ t) (fun _ _ ↦ norm_nonneg _)
        rw [Finset.sum_union hdisj] at hle
        have heq_w : ∑ f ∈ w', ‖xterm f‖ = ∑ f ∈ w, ‖xterm f.1‖ :=
          Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)
        linarith
      exact hcompl_n.tsum_le_of_sum_le ht_le
    have hdist : (∑' f : P →₀ ℕ, ‖xterm f‖) - ∑ f ∈ t, ‖xterm f‖ < ε := by
      have h1 := ht t le_rfl
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    linarith
  exact tendsto_nhds_unique htend_sum htend_prod
