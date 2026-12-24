-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_319074

open Set Filter Metric Function
open scoped Cardinal Topology

namespace MO319074Proof

/-! ### Section 1: Cantor space and basic `Perfect` helpers -/

private abbrev Cantor2 := ℕ → Bool
private abbrev Cantor3 := ℕ → Fin 3

private lemma mk_cantor2 : #Cantor2 = Cardinal.continuum.{0} := by
  rw [Cardinal.mk_pi]
  simp [Cardinal.prod_const, Cardinal.two_power_aleph0]

private lemma mk_cantor3 : #Cantor3 = Cardinal.continuum.{0} := by
  rw [Cardinal.mk_pi, Cardinal.prod_const]
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.mk_nat]
  simpa using Cardinal.nat_power_aleph0 (n := 3) (by norm_num)

private lemma perfect_univ_cantor2 : Perfect (Set.univ : Set Cantor2) := by
  refine ⟨isClosed_univ, ?_⟩
  rw [preperfect_iff_nhds]
  intro t _ U hU
  rw [nhds_pi, Filter.mem_pi'] at hU
  rcases hU with ⟨I, s, hs, hIU⟩
  let n : ℕ := I.sup id + 1
  have hnI : n ∉ I := by
    intro hmem
    have hle : n ≤ I.sup id := Finset.le_sup (f := id) hmem
    omega
  let t' : Cantor2 := Function.update t n (!t n)
  refine ⟨t', ⟨hIU ?_, trivial⟩, ?_⟩
  · intro i hi
    have hne : i ≠ n := fun h => hnI (h ▸ hi)
    have ht' : t' i = t i := Function.update_of_ne hne (!t n) t
    rw [ht']
    exact mem_of_mem_nhds (hs i)
  · intro h
    have hval := congr_fun h n
    simp [t'] at hval

private lemma perfect_range_of_continuous_injective {α : Type*} [TopologicalSpace α] [T2Space α]
    {f : Cantor2 → α} (hf : Continuous f) (hinj : Injective f) :
    Perfect (range f) ∧ (range f).Nonempty := by
  refine ⟨⟨?_, ?_⟩, ⟨f (fun _ => false), ⟨fun _ => false, rfl⟩⟩⟩
  · rw [← image_univ]
    exact (isCompact_univ.image hf).isClosed
  · rw [preperfect_iff_nhds]
    rintro _ ⟨t, rfl⟩ U hU
    have hpre : f ⁻¹' U ∈ 𝓝 t := hf.continuousAt.preimage_mem_nhds hU
    have hacc := (preperfect_iff_nhds.mp perfect_univ_cantor2.acc) t trivial (f ⁻¹' U) hpre
    rcases hacc with ⟨t', ⟨ht'U, _⟩, ht'ne⟩
    exact ⟨f t', ⟨ht'U, ⟨t', rfl⟩⟩, fun h => ht'ne (hinj h)⟩

private def interleave2 (u v : Cantor2) : Cantor2 :=
  fun n => if n % 2 = 0 then u (n / 2) else v (n / 2)

private lemma continuous_interleave2 (u : Cantor2) : Continuous (interleave2 u) := by
  refine continuous_pi fun n => ?_
  dsimp [interleave2]
  split_ifs
  · exact continuous_const
  · exact continuous_apply (n / 2)

private lemma injective_interleave2_right (u : Cantor2) : Injective (interleave2 u) := by
  intro v₁ v₂ h
  funext k
  have hk := congr_fun h (2 * k + 1)
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simpa [interleave2, hmod, hdiv] using hk

private lemma exists_perfect_disjoint_of_mk_lt_continuum {α : Type*} [TopologicalSpace α]
    [T2Space α] {f : Cantor2 → α} (hf : Continuous f) (hinj : Injective f)
    {S : Set α} (hS : #{t : Cantor2 | f t ∈ S} < Cardinal.continuum.{0}) :
    ∃ K : Set α, Perfect K ∧ K.Nonempty ∧ K ⊆ range f ∧ K ∩ S = ∅ := by
  have hex : ∃ u : Cantor2, ∀ v : Cantor2, f (interleave2 u v) ∉ S := by
    by_contra h
    push Not at h
    choose g hg using h
    let emb : Cantor2 → {t : Cantor2 | f t ∈ S} := fun u => ⟨interleave2 u (g u), hg u⟩
    have hemb : Injective emb := by
      intro u₁ u₂ heq
      funext k
      have hk := congr_fun (congrArg Subtype.val heq) (2 * k)
      have hmod : (2 * k) % 2 = 0 := by omega
      have hdiv : (2 * k) / 2 = k := by omega
      simpa [emb, interleave2, hmod, hdiv] using hk
    have hle : #Cantor2 ≤ #{t : Cantor2 | f t ∈ S} := Cardinal.mk_le_of_injective hemb
    rw [mk_cantor2] at hle
    exact not_lt_of_ge hle hS
  rcases hex with ⟨u, hu⟩
  let g : Cantor2 → α := fun v => f (interleave2 u v)
  have hg_cont : Continuous g := hf.comp (continuous_interleave2 u)
  have hg_inj : Injective g := hinj.comp (injective_interleave2_right u)
  rcases perfect_range_of_continuous_injective hg_cont hg_inj with ⟨hperf, hne⟩
  refine ⟨range g, hperf, hne, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨interleave2 u v, rfl⟩
  · ext y
    simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨v, rfl⟩ hy
    exact hu v hy

private lemma isMarczewskiNull_of_mk_lt_continuum {S : Set ℝ}
    (hS : #S < Cardinal.continuum.{0}) : OMA.S_mo_319074.IsMarczewskiNull S := by
  intro P hP hPne
  rcases hP.exists_nat_bool_injection hPne with ⟨f, hfP, hfcont, hfinj⟩
  have hcard : #{t : Cantor2 | f t ∈ S} < Cardinal.continuum.{0} := by
    have hle : #{t : Cantor2 | f t ∈ S} ≤ #S := by
      refine Cardinal.mk_le_of_injective (f := fun x : {t : Cantor2 | f t ∈ S} => ⟨f x.1, x.2⟩) ?_
      intro x y h
      exact Subtype.ext (hfinj (congrArg Subtype.val h))
    exact lt_of_le_of_lt hle hS
  rcases exists_perfect_disjoint_of_mk_lt_continuum hfcont hfinj hcard with ⟨K, hK, hKne, hKf, hKS⟩
  exact ⟨K, hK, hKne, hKf.trans hfP, hKS⟩

private lemma isMarczewskiNull_rat :
    OMA.S_mo_319074.IsMarczewskiNull (range ((↑) : ℚ → ℝ)) := by
  apply isMarczewskiNull_of_mk_lt_continuum
  have h1 : #(range ((↑) : ℚ → ℝ)) ≤ #ℚ := Cardinal.mk_range_le
  have h2 : #ℚ = Cardinal.aleph0 := Cardinal.mk_denumerable ℚ
  exact lt_of_le_of_lt (h1.trans_eq h2) Cardinal.aleph0_lt_continuum

/-! ### Section 2: Base-3 representation on `Cantor3` and `phi : Cantor3 × Cantor3 → ℝ` -/

private noncomputable def base3Term (d : Cantor3) (n : ℕ) : ℝ :=
  ((d n : ℕ) : ℝ) * ((1 / 3 : ℝ) ^ (n + 1))

private noncomputable def base3 (d : Cantor3) : ℝ :=
  ∑' n : ℕ, base3Term d n

private lemma summable_geom_third : Summable (fun n : ℕ => (1 / 3 : ℝ) ^ (n + 1)) := by
  have h : Summable (fun n : ℕ => (1 / 3 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simpa [pow_succ] using h.mul_right (1 / 3 : ℝ)

private lemma tsum_geom_third : (∑' n : ℕ, (1 / 3 : ℝ) ^ (n + 1)) = (1 / 2 : ℝ) := by
  have h : (∑' n : ℕ, (1 / 3 : ℝ) ^ n) = (1 - (1 / 3 : ℝ))⁻¹ :=
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)
  have h1 : (∑' n : ℕ, (1 / 3 : ℝ) ^ (n + 1)) = (∑' n : ℕ, (1 / 3 : ℝ) ^ n) * (1 / 3 : ℝ) := by
    simp_rw [pow_succ]
    exact tsum_mul_right
  rw [h1, h]
  norm_num

private lemma summable_base3Term (d : Cantor3) : Summable (base3Term d) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (summable_geom_third.mul_left 2)
  · unfold base3Term
    positivity
  · unfold base3Term
    have hd : ((d n : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast (Nat.le_of_lt_succ (d n).isLt)
    have hp : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (n + 1) := by positivity
    nlinarith

private lemma continuous_base3 : Continuous base3 := by
  refine continuous_tsum (u := fun n : ℕ => 2 * (1 / 3 : ℝ) ^ (n + 1)) ?_
    (summable_geom_third.mul_left 2) ?_
  · intro n
    unfold base3Term
    have h1 : Continuous (fun d : Cantor3 => ((d n : ℕ) : ℝ)) :=
      (continuous_of_discreteTopology (f := fun x : Fin 3 => ((x : ℕ) : ℝ))).comp
        (continuous_apply n)
    exact h1.mul continuous_const
  · intro n d
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · unfold base3Term
      have hd : ((d n : ℕ) : ℝ) ≤ 2 := by
        exact_mod_cast (Nat.le_of_lt_succ (d n).isLt)
      have hp : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (n + 1) := by positivity
      nlinarith
    · unfold base3Term
      positivity

private lemma base3_mem_Icc (d : Cantor3) : base3 d ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact tsum_nonneg fun n => by unfold base3Term; positivity
  · calc
      base3 d ≤ ∑' n : ℕ, (2 : ℝ) * (1 / 3 : ℝ) ^ (n + 1) := by
        refine (summable_base3Term d).tsum_le_tsum (fun n => ?_) (summable_geom_third.mul_left 2)
        unfold base3Term
        have hd : ((d n : ℕ) : ℝ) ≤ 2 := by
          exact_mod_cast (Nat.le_of_lt_succ (d n).isLt)
        have hp : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (n + 1) := by positivity
        nlinarith
      _ = 2 * (∑' n : ℕ, (1 / 3 : ℝ) ^ (n + 1)) := tsum_mul_left
      _ = 1 := by rw [tsum_geom_third]; norm_num

private noncomputable def greedyStep (r : ℝ) : Fin 3 × ℝ :=
  if 3 * r < 1 then (0, 3 * r)
  else if 3 * r < 2 then (1, 3 * r - 1)
  else (2, 3 * r - 2)

private noncomputable def greedyRem (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => (greedyStep (greedyRem x n)).2

private noncomputable def greedyDigit (x : ℝ) (n : ℕ) : Fin 3 :=
  (greedyStep (greedyRem x n)).1

private lemma greedyRem_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    greedyRem x n ∈ Icc (0 : ℝ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rcases ih with ⟨h0, h1⟩
    unfold greedyRem greedyStep
    split_ifs <;> constructor <;> linarith

private lemma greedy_step_eq (r : ℝ) :
    r = (((greedyStep r).1 : ℕ) : ℝ) * (1 / 3 : ℝ) + (greedyStep r).2 * (1 / 3 : ℝ) := by
  unfold greedyStep
  split_ifs <;> norm_num <;> linarith

private lemma greedy_partial_sum (x : ℝ) (n : ℕ) :
    x = (∑ k ∈ Finset.range n, base3Term (greedyDigit x) k) +
      greedyRem x n * ((1 / 3 : ℝ) ^ n) := by
  induction n with
  | zero => simp [greedyRem]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep := greedy_step_eq (greedyRem x n)
    have hrem : greedyRem x n * (1 / 3 : ℝ) ^ n =
        base3Term (greedyDigit x) n + greedyRem x (n + 1) * (1 / 3 : ℝ) ^ (n + 1) := by
      have h1 : greedyRem x (n + 1) = (greedyStep (greedyRem x n)).2 := rfl
      have h2 : base3Term (greedyDigit x) n =
          (((greedyStep (greedyRem x n)).1 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ (n + 1) := rfl
      rw [h1, h2]
      calc
        greedyRem x n * (1 / 3 : ℝ) ^ n
            = ((((greedyStep (greedyRem x n)).1 : ℕ) : ℝ) * (1 / 3 : ℝ) +
                (greedyStep (greedyRem x n)).2 * (1 / 3 : ℝ)) * (1 / 3 : ℝ) ^ n := by
              rw [← hstep]
        _ = (((greedyStep (greedyRem x n)).1 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ (n + 1) +
              (greedyStep (greedyRem x n)).2 * (1 / 3 : ℝ) ^ (n + 1) := by
              ring
    linarith

private lemma base3_surj_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ d : Cantor3, base3 d = x := by
  refine ⟨greedyDigit x, ?_⟩
  have h1 : Tendsto (fun n => ∑ k ∈ Finset.range n, base3Term (greedyDigit x) k) atTop
      (𝓝 (base3 (greedyDigit x))) :=
    (summable_base3Term (greedyDigit x)).hasSum.tendsto_sum_nat
  have hrem0 : Tendsto (fun n : ℕ => greedyRem x n * (1 / 3 : ℝ) ^ n) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num))
    · have := (greedyRem_mem hx n).1
      positivity
    · have hle := (greedyRem_mem hx n).2
      have hp : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ n := by positivity
      nlinarith
  have h2 : Tendsto (fun n => ∑ k ∈ Finset.range n, base3Term (greedyDigit x) k) atTop (𝓝 x) := by
    have hsub : (fun n => ∑ k ∈ Finset.range n, base3Term (greedyDigit x) k) =
        fun n => x - greedyRem x n * (1 / 3 : ℝ) ^ n := by
      funext n
      linarith [greedy_partial_sum x n]
    rw [hsub]
    simpa using tendsto_const_nhds.sub hrem0
  exact tendsto_nhds_unique h1 h2

private lemma tsum_geom_third_shift (m : ℕ) :
    (∑' k : ℕ, (2 : ℝ) * (1 / 3 : ℝ) ^ (m + 1 + k)) = (1 / 3 : ℝ) ^ m := by
  have h1 : (fun k : ℕ => (2 : ℝ) * (1 / 3 : ℝ) ^ (m + 1 + k)) =
      fun k : ℕ => (2 * (1 / 3 : ℝ) ^ m) * (1 / 3 : ℝ) ^ (k + 1) := by
    funext k
    ring
  rw [h1, tsum_mul_left, tsum_geom_third]
  ring

private lemma base3_eq_imp_eventually_zero {d₁ d₂ : Cantor3} {n₀ : ℕ}
    (heq : base3 d₁ = base3 d₂)
    (hpre : ∀ k < n₀, d₁ k = d₂ k)
    (hlt : (d₂ n₀ : ℕ) < (d₁ n₀ : ℕ)) :
    ∀ k : ℕ, d₁ (k + (n₀ + 1)) = 0 := by
  intro k₀
  by_contra hne
  have hpos : (1 : ℝ) ≤ ((d₁ (k₀ + (n₀ + 1)) : ℕ) : ℝ) := by
    have h0 : 0 < (d₁ (k₀ + (n₀ + 1)) : ℕ) := Nat.pos_of_ne_zero fun h => hne (Fin.ext h)
    exact_mod_cast h0
  have hsplit1 : (∑ k ∈ Finset.range (n₀ + 1), base3Term d₁ k) +
      (∑' k : ℕ, base3Term d₁ (k + (n₀ + 1))) = base3 d₁ :=
    (summable_base3Term d₁).sum_add_tsum_nat_add (n₀ + 1)
  have hsplit2 : (∑ k ∈ Finset.range (n₀ + 1), base3Term d₂ k) +
      (∑' k : ℕ, base3Term d₂ (k + (n₀ + 1))) = base3 d₂ :=
    (summable_base3Term d₂).sum_add_tsum_nat_add (n₀ + 1)
  have hsum_eq : (∑ k ∈ Finset.range n₀, base3Term d₁ k) =
      ∑ k ∈ Finset.range n₀, base3Term d₂ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [base3Term, hpre k (Finset.mem_range.mp hk)]
  have hdiff_pre : (∑ k ∈ Finset.range (n₀ + 1), base3Term d₁ k) -
      (∑ k ∈ Finset.range (n₀ + 1), base3Term d₂ k) ≥ (1 / 3 : ℝ) ^ (n₀ + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum_eq]
    have hdiff : ((d₂ n₀ : ℕ) : ℝ) + 1 ≤ ((d₁ n₀ : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlt
    have hp : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (n₀ + 1) := by positivity
    unfold base3Term
    nlinarith
  have htail1 : (0 : ℝ) < ∑' k : ℕ, base3Term d₁ (k + (n₀ + 1)) := by
    have hsum_shift : Summable (fun k : ℕ => base3Term d₁ (k + (n₀ + 1))) :=
      (summable_base3Term d₁).comp_injective (add_left_injective (n₀ + 1))
    have hterm_pos : (0 : ℝ) < base3Term d₁ (k₀ + (n₀ + 1)) := by
      unfold base3Term
      have hp : (0 : ℝ) < (1 / 3 : ℝ) ^ (k₀ + (n₀ + 1) + 1) := by positivity
      nlinarith
    have hle := hsum_shift.le_tsum k₀ (fun k _ => by unfold base3Term; positivity)
    exact lt_of_lt_of_le hterm_pos hle
  have htail2 : (∑' k : ℕ, base3Term d₂ (k + (n₀ + 1))) ≤ (1 / 3 : ℝ) ^ (n₀ + 1) := by
    have hsum_shift : Summable (fun k : ℕ => base3Term d₂ (k + (n₀ + 1))) :=
      (summable_base3Term d₂).comp_injective (add_left_injective (n₀ + 1))
    have hsum_bound : Summable (fun k : ℕ => (2 : ℝ) * (1 / 3 : ℝ) ^ (n₀ + 1 + 1 + k)) := by
      have h : Summable (fun k : ℕ => (2 * (1 / 3 : ℝ) ^ (n₀ + 1)) * (1 / 3 : ℝ) ^ (k + 1)) :=
        summable_geom_third.mul_left _
      have heqf : (fun k : ℕ => (2 : ℝ) * (1 / 3 : ℝ) ^ (n₀ + 1 + 1 + k)) =
          fun k : ℕ => (2 * (1 / 3 : ℝ) ^ (n₀ + 1)) * (1 / 3 : ℝ) ^ (k + 1) := by
        funext k; ring
      rwa [heqf]
    calc
      (∑' k : ℕ, base3Term d₂ (k + (n₀ + 1)))
          ≤ ∑' k : ℕ, (2 : ℝ) * (1 / 3 : ℝ) ^ (n₀ + 1 + 1 + k) := by
            refine hsum_shift.tsum_le_tsum (fun k => ?_) hsum_bound
            unfold base3Term
            have hd : ((d₂ (k + (n₀ + 1)) : ℕ) : ℝ) ≤ 2 := by
              exact_mod_cast (Nat.le_of_lt_succ (d₂ (k + (n₀ + 1))).isLt)
            have hexp : k + (n₀ + 1) + 1 = n₀ + 1 + 1 + k := by omega
            rw [hexp]
            have hp : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (n₀ + 1 + 1 + k) := by positivity
            nlinarith
      _ = (1 / 3 : ℝ) ^ (n₀ + 1) := tsum_geom_third_shift (n₀ + 1)
  linarith

private lemma base3_mem_rat_of_eventually_zero {d : Cantor3} {m : ℕ}
    (hzero : ∀ k : ℕ, d (k + m) = 0) : base3 d ∈ range ((↑) : ℚ → ℝ) := by
  have hsplit : (∑ k ∈ Finset.range m, base3Term d k) +
      (∑' k : ℕ, base3Term d (k + m)) = base3 d :=
    (summable_base3Term d).sum_add_tsum_nat_add m
  have htail : (∑' k : ℕ, base3Term d (k + m)) = 0 := by
    have : (fun k : ℕ => base3Term d (k + m)) = fun _ => 0 := by
      funext k
      simp [base3Term, hzero k]
    rw [this, tsum_zero]
  refine ⟨∑ k ∈ Finset.range m, ((d k : ℕ) : ℚ) * ((1 / 3 : ℚ) ^ (k + 1)), ?_⟩
  rw [← hsplit, htail, add_zero]
  push_cast [base3Term]
  rfl

private lemma base3_eq_imp_rat {d₁ d₂ : Cantor3} (heq : base3 d₁ = base3 d₂) (hne : d₁ ≠ d₂) :
    base3 d₁ ∈ range ((↑) : ℚ → ℝ) := by
  classical
  have hex : ∃ n : ℕ, d₁ n ≠ d₂ n := by
    by_contra h
    push Not at h
    exact hne (funext h)
  let n₀ := Nat.find hex
  have hn₀ : d₁ n₀ ≠ d₂ n₀ := Nat.find_spec hex
  have hpre : ∀ k < n₀, d₁ k = d₂ k := by
    intro k hk
    by_contra h
    exact Nat.find_min hex hk h
  have hne_val : (d₁ n₀ : ℕ) ≠ (d₂ n₀ : ℕ) := fun h => hn₀ (Fin.ext h)
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · have hzero := base3_eq_imp_eventually_zero heq.symm (fun k hk => (hpre k hk).symm) hlt
    rw [heq]
    exact base3_mem_rat_of_eventually_zero hzero
  · have hzero := base3_eq_imp_eventually_zero heq hpre hgt
    exact base3_mem_rat_of_eventually_zero hzero

private lemma base3_add_of_digit_sum {d₁ d₂ e : Cantor3}
    (h : ∀ n : ℕ, (d₁ n : ℕ) + (d₂ n : ℕ) = (e n : ℕ) + 1) :
    base3 d₁ + base3 d₂ = base3 e + 1 / 2 := by
  unfold base3
  rw [← (summable_base3Term d₁).tsum_add (summable_base3Term d₂)]
  rw [← tsum_geom_third, ← (summable_base3Term e).tsum_add summable_geom_third]
  congr 1
  funext n
  unfold base3Term
  have hn : ((d₁ n : ℕ) : ℝ) + ((d₂ n : ℕ) : ℝ) = ((e n : ℕ) : ℝ) + 1 := by
    exact_mod_cast h n
  rw [← add_mul, hn, add_mul, one_mul]

private def interleave3 (p : Cantor3 × Cantor3) : Cantor3 :=
  fun n => if n % 2 = 0 then p.2 (n / 2) else p.1 (n / 2)

private lemma continuous_interleave3 : Continuous interleave3 := by
  refine continuous_pi fun n => ?_
  dsimp [interleave3]
  split_ifs
  · exact (continuous_apply (n / 2)).comp continuous_snd
  · exact (continuous_apply (n / 2)).comp continuous_fst

private lemma injective_interleave3 : Injective interleave3 := by
  intro p q h
  apply Prod.ext
  · funext k
    have hk := congr_fun h (2 * k + 1)
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simpa [interleave3, hmod, hdiv] using hk
  · funext k
    have hk := congr_fun h (2 * k)
    have hmod : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    simpa [interleave3, hmod, hdiv] using hk

private lemma surjective_interleave3 : Surjective interleave3 := by
  intro d
  refine ⟨(fun k => d (2 * k + 1), fun k => d (2 * k)), ?_⟩
  funext n
  dsimp [interleave3]
  split_ifs with h
  · congr 1; omega
  · congr 1; omega

private noncomputable def phi (p : Cantor3 × Cantor3) : ℝ :=
  base3 (interleave3 p)

private lemma continuous_phi : Continuous phi :=
  continuous_base3.comp continuous_interleave3

private lemma phi_mem_Icc (p : Cantor3 × Cantor3) : phi p ∈ Icc (0 : ℝ) 1 :=
  base3_mem_Icc (interleave3 p)

private lemma phi_surj_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ p : Cantor3 × Cantor3, phi p = x := by
  rcases base3_surj_Icc hx with ⟨d, hd⟩
  rcases surjective_interleave3 d with ⟨p, rfl⟩
  exact ⟨p, hd⟩

private lemma phi_eq_imp_rat {p₁ p₂ : Cantor3 × Cantor3} (heq : phi p₁ = phi p₂) (hne : p₁ ≠ p₂) :
    phi p₁ ∈ range ((↑) : ℚ → ℝ) :=
  base3_eq_imp_rat heq (fun h => hne (injective_interleave3 h))

private lemma phi_add_of_digit_sum {a₁ a₂ b₁ b₂ u v : Cantor3}
    (ha : ∀ k : ℕ, (a₁ k : ℕ) + (a₂ k : ℕ) = (u k : ℕ) + 1)
    (hb : ∀ k : ℕ, (b₁ k : ℕ) + (b₂ k : ℕ) = (v k : ℕ) + 1) :
    phi (a₁, b₁) + phi (a₂, b₂) = phi (u, v) + 1 / 2 := by
  apply base3_add_of_digit_sum
  intro n
  dsimp [interleave3]
  split_ifs
  · exact hb (n / 2)
  · exact ha (n / 2)

/-! ### Section 3: Retraction onto nonempty closed subsets of `Cantor3` and `#C(Cantor3, Cantor3) ≤ 𝔠` -/

private lemma exists_nat_cyl_subset_of_mem_nhds {x : Cantor3} {U : Set Cantor3} (hU : U ∈ 𝓝 x) :
    ∃ N : ℕ, {y : Cantor3 | ∀ i < N, y i = x i} ⊆ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  rcases hU with ⟨I, s, hs, hIU⟩
  refine ⟨I.sup id + 1, fun y hy => hIU fun i hi => ?_⟩
  have hlt : i < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  rw [hy i hlt]
  exact mem_of_mem_nhds (hs i)

private lemma isOpen_cyl3 (x : Cantor3) (N : ℕ) :
    IsOpen {y : Cantor3 | ∀ i < N, y i = x i} := by
  have heq : {y : Cantor3 | ∀ i < N, y i = x i} =
      ⋂ i : Fin N, (fun y : Cantor3 => y i.1) ⁻¹' {x i.1} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
    exact ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_discrete _).preimage (continuous_apply i.1)

private lemma exists_continuous_retraction {K : Set Cantor3} (hK : IsClosed K) (hKne : K.Nonempty) :
    ∃ R : Cantor3 → Cantor3, Continuous R ∧ (∀ x, R x ∈ K) ∧ (∀ x ∈ K, R x = x) := by
  classical
  let good : Cantor3 → ℕ → Prop := fun x n => ∃ y ∈ K, ∀ i < n, y i = x i
  have hgood0 : ∀ x, good x 0 := fun x =>
    let ⟨y₀, hy₀⟩ := hKne
    ⟨y₀, hy₀, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  have hbad : ∀ x, x ∉ K → ∃ n : ℕ, ¬ good x n := by
    intro x hx
    have hnhds : Kᶜ ∈ 𝓝 x := hK.isOpen_compl.mem_nhds hx
    rcases exists_nat_cyl_subset_of_mem_nhds hnhds with ⟨N, hN⟩
    refine ⟨N, fun ⟨y, hyK, hyx⟩ => hN hyx hyK⟩
  let y₀ : Cantor3 := Classical.choose hKne
  have hy₀ : y₀ ∈ K := Classical.choose_spec hKne
  let witness : (n : ℕ) → (Fin n → Fin 3) → Cantor3 := fun n p =>
    if h : ∃ y ∈ K, ∀ i : Fin n, y i.1 = p i then Classical.choose h else y₀
  have hwitness_mem : ∀ n p, witness n p ∈ K := by
    intro n p
    dsimp [witness]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact hy₀
  have hwitness_eq : ∀ n (p : Fin n → Fin 3), (∃ y ∈ K, ∀ i : Fin n, y i.1 = p i) →
      ∀ i : Fin n, witness n p i.1 = p i := by
    intro n p h i
    dsimp [witness]
    rw [dif_pos h]
    exact (Classical.choose_spec h).2 i
  let maxLen : ∀ x, x ∉ K → ℕ := fun x hx => Nat.find (hbad x hx) - 1
  have hmaxLen_spec : ∀ x (hx : x ∉ K),
      good x (maxLen x hx) ∧ ¬ good x (maxLen x hx + 1) := by
    intro x hx
    let n₀ := Nat.find (hbad x hx)
    have hn₀_bad : ¬ good x n₀ := Nat.find_spec (hbad x hx)
    have hn₀_pos : 0 < n₀ := by
      rcases Nat.eq_zero_or_pos n₀ with h0 | hpos
      · exfalso
        exact hn₀_bad (h0 ▸ hgood0 x)
      · exact hpos
    have hsucc : maxLen x hx + 1 = n₀ := Nat.sub_add_cancel hn₀_pos
    refine ⟨?_, hsucc.symm ▸ hn₀_bad⟩
    have hlt : maxLen x hx < n₀ := Nat.sub_lt hn₀_pos Nat.zero_lt_one
    by_contra hnot
    exact Nat.find_min (hbad x hx) hlt hnot
  let R : Cantor3 → Cantor3 := fun x =>
    if hx : x ∈ K then x else witness (maxLen x hx) (fun i => x i.1)
  have hR_mem : ∀ x, R x ∈ K := by
    intro x
    dsimp [R]
    split_ifs with hx
    · exact hx
    · exact hwitness_mem _ _
  have hR_fix : ∀ x ∈ K, R x = x := by
    intro x hx
    simp [R, hx]
  have hR_cont : Continuous R := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ K
    · rw [ContinuousAt, hR_fix x hx, Filter.tendsto_def]
      intro V hV
      rcases exists_nat_cyl_subset_of_mem_nhds hV with ⟨N, hN⟩
      refine Filter.mem_of_superset ((isOpen_cyl3 x N).mem_nhds (fun _ _ => rfl)) ?_
      intro y hy
      apply hN
      by_cases hyK : y ∈ K
      · simpa [R, hyK] using hy
      · have hgood_yN : good y N := ⟨x, hx, fun i hi => (hy i hi).symm⟩
        have hN_le : N ≤ maxLen y hyK := by
          by_contra hlt
          have hlt' : maxLen y hyK + 1 ≤ N := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
          rcases hgood_yN with ⟨z, hzK, hzy⟩
          exact (hmaxLen_spec y hyK).2 ⟨z, hzK, fun i hi => hzy i (lt_of_lt_of_le hi hlt')⟩
        have hgood_ym : ∃ z ∈ K, ∀ i : Fin (maxLen y hyK), z i.1 = y i.1 := by
          rcases (hmaxLen_spec y hyK).1 with ⟨z, hzK, hzy⟩
          exact ⟨z, hzK, fun i => hzy i.1 i.2⟩
        intro i hi
        have him : i < maxLen y hyK := lt_of_lt_of_le hi hN_le
        dsimp [R]
        rw [dif_neg hyK]
        rw [hwitness_eq (maxLen y hyK) (fun j => y j.1) hgood_ym ⟨i, him⟩]
        exact hy i hi
    · let m := maxLen x hx
      have hm := hmaxLen_spec x hx
      have hU_open : IsOpen {y : Cantor3 | ∀ i < m + 1, y i = x i} := isOpen_cyl3 x (m + 1)
      have hconst : ∀ y, (∀ i < m + 1, y i = x i) → R y = R x := by
        intro y hy
        have hyK : y ∉ K := fun hyK => hm.2 ⟨y, hyK, hy⟩
        have hgood_iff : ∀ k ≤ m + 1, good y k ↔ good x k := by
          intro k hk
          constructor <;> rintro ⟨z, hzK, hz⟩ <;> refine ⟨z, hzK, fun i hi => ?_⟩
          · rw [hz i hi, hy i (lt_of_lt_of_le hi hk)]
          · rw [hz i hi, (hy i (lt_of_lt_of_le hi hk)).symm]
        have hmy : maxLen y hyK = m := by
          have hbad_ym : ¬ good y (m + 1) := (hgood_iff (m + 1) le_rfl).not.mpr hm.2
          have hle1 : Nat.find (hbad y hyK) ≤ m + 1 := Nat.find_min' (hbad y hyK) hbad_ym
          have hle2 : m + 1 ≤ Nat.find (hbad y hyK) := by
            by_contra hlt
            have hlt' : Nat.find (hbad y hyK) ≤ m := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
            have hgood_yk : good x (Nat.find (hbad y hyK)) := by
              rcases hm.1 with ⟨z, hzK, hzx⟩
              exact ⟨z, hzK, fun i hi => hzx i (lt_of_lt_of_le hi hlt')⟩
            exact Nat.find_spec (hbad y hyK) ((hgood_iff _ (Nat.le_succ_of_le hlt')).mpr hgood_yk)
          have hfind_eq : Nat.find (hbad y hyK) = m + 1 := le_antisymm hle1 hle2
          dsimp [maxLen]
          omega
        dsimp [R]
        rw [dif_neg hyK, dif_neg hx]
        have hcast : ∀ (m' : ℕ) (hm' : m' = m) (p : Fin m' → Fin 3),
            (∀ i : Fin m', p i = x i.1) → witness m' p = witness m (fun i => x i.1) := by
          rintro _ rfl p hp
          congr 1
          funext i
          exact hp i
        exact hcast (maxLen y hyK) hmy (fun i => y i.1) fun i =>
          hy i.1 (Nat.lt_succ_of_lt (hmy ▸ i.2))
      rw [ContinuousAt, Filter.tendsto_def]
      intro V hV
      refine Filter.mem_of_superset (hU_open.mem_nhds (fun _ _ => rfl)) ?_
      intro y hy
      rw [mem_preimage, hconst y hy]
      exact mem_of_mem_nhds hV
  exact ⟨R, hR_cont, hR_mem, hR_fix⟩

private lemma mk_continuousMap_cantor3_le :
    #C(Cantor3, Cantor3) ≤ Cardinal.continuum.{0} := by
  let D : Set Cantor3 := {x : Cantor3 | ∃ N : ℕ, ∀ n ≥ N, x n = 0}
  have hD_count : D.Countable := by
    have hD_eq : D = ⋃ N : ℕ, {x : Cantor3 | ∀ n ≥ N, x n = 0} := by
      ext x; simp [D]
    rw [hD_eq]
    refine Set.countable_iUnion fun N => ?_
    have hinj : Injective (fun x : {x : Cantor3 | ∀ n ≥ N, x n = 0} =>
        fun i : Fin N => x.1 i.1) := by
      intro x y h
      apply Subtype.ext
      funext n
      by_cases hn : n < N
      · exact congr_fun h ⟨n, hn⟩
      · rw [x.2 n (Nat.le_of_not_lt hn), y.2 n (Nat.le_of_not_lt hn)]
    exact Finite.countable (Finite.of_injective _ hinj)
  have hD_dense : Dense D := by
    intro x
    rw [mem_closure_iff_nhds]
    intro U hU
    rcases exists_nat_cyl_subset_of_mem_nhds hU with ⟨N, hN⟩
    let y : Cantor3 := fun n => if n < N then x n else 0
    refine ⟨y, hN (fun i hi => by simp [y, hi]), ⟨N, fun n hn => by simp [y, Nat.not_lt.mpr hn]⟩⟩
  have hres_inj : Injective (fun f : C(Cantor3, Cantor3) => fun x : D => f x.1) := by
    intro f g h
    apply ContinuousMap.ext
    intro x
    have hcl : IsClosed {z : Cantor3 | f z = g z} := isClosed_eq f.continuous g.continuous
    have hsub : D ⊆ {z : Cantor3 | f z = g z} := fun z hz => congr_fun h ⟨z, hz⟩
    have huniv : closure D ⊆ {z : Cantor3 | f z = g z} := hcl.closure_subset_iff.mpr hsub
    rw [hD_dense.closure_eq] at huniv
    exact huniv trivial
  have h1 : #C(Cantor3, Cantor3) ≤ #(D → Cantor3) := Cardinal.mk_le_of_injective hres_inj
  have h2 : #(D → Cantor3) = (#Cantor3) ^ (#D) := by
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id, Cardinal.lift_id]
  have h3 : #D ≤ Cardinal.aleph0 := Cardinal.le_aleph0_iff_set_countable.mpr hD_count
  calc
    #C(Cantor3, Cantor3) ≤ (#Cantor3) ^ (#D) := h1.trans_eq h2
    _ = Cardinal.continuum.{0} ^ (#D) := by rw [mk_cantor3]
    _ ≤ Cardinal.continuum.{0} ^ Cardinal.aleph0.{0} :=
      Cardinal.power_le_power_left Cardinal.continuum_ne_zero h3
    _ = Cardinal.continuum.{0} := Cardinal.continuum_power_aleph0

/-! ### Section 4: `Cantor3 × Cantor3` dichotomy and `IsMarczewskiNull` for graphs -/

private def cylProd (m : ℕ) (p : Cantor3 × Cantor3) : Set (Cantor3 × Cantor3) :=
  {q | (∀ i < m, q.1 i = p.1 i) ∧ (∀ i < m, q.2 i = p.2 i)}

private lemma isClopen_cylProd (m : ℕ) (p : Cantor3 × Cantor3) : IsClopen (cylProd m p) := by
  have heq : cylProd m p =
      ({q : Cantor3 | ∀ i < m, q i = p.1 i}) ×ˢ ({q : Cantor3 | ∀ i < m, q i = p.2 i}) := by
    ext q; rfl
  rw [heq]
  have hcl : ∀ x : Cantor3, IsClopen {y : Cantor3 | ∀ i < m, y i = x i} := by
    intro x
    have hset : {y : Cantor3 | ∀ i < m, y i = x i} =
        ⋂ i : Fin m, (fun y : Cantor3 => y i.1) ⁻¹' {x i.1} := by
      ext y
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
      exact ⟨fun h i => h i.1 i.2, fun h i hi => h ⟨i, hi⟩⟩
    rw [hset]
    exact ⟨isClosed_iInter fun i => (isClosed_discrete _).preimage (continuous_apply i.1),
      isOpen_iInter_of_finite fun i => (isOpen_discrete _).preimage (continuous_apply i.1)⟩
  exact (hcl p.1).prod (hcl p.2)

private lemma exists_cylProd_subset_of_mem_nhds {p : Cantor3 × Cantor3}
    {U : Set (Cantor3 × Cantor3)} (hU : U ∈ 𝓝 p) :
    ∃ N : ℕ, cylProd N p ⊆ U := by
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU
  rcases hU with ⟨V₁, hV₁, V₂, hV₂, hV⟩
  rcases exists_nat_cyl_subset_of_mem_nhds hV₁ with ⟨N₁, hN₁⟩
  rcases exists_nat_cyl_subset_of_mem_nhds hV₂ with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun q hq => hV ⟨hN₁ fun i hi => hq.1 i (lt_of_lt_of_le hi (le_max_left _ _)),
    hN₂ fun i hi => hq.2 i (lt_of_lt_of_le hi (le_max_right _ _))⟩⟩

private def initList (t : Cantor2) : ℕ → List Bool
  | 0 => []
  | n + 1 => t n :: initList t n

private lemma initList_congr {t₁ t₂ : Cantor2} {n : ℕ} (h : ∀ i < n, t₁ i = t₂ i) :
    initList t₁ n = initList t₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [initList]
    rw [h n (Nat.lt_succ_self n), ih fun i hi => h i (Nat.lt_succ_of_lt hi)]

private lemma initList_length (t : Cantor2) (n : ℕ) : (initList t n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [initList, ih]

private lemma exists_perfect_disjoint_in_prod {G K : Set (Cantor3 × Cantor3)}
    (hfun : ∀ a b₁ b₂, (a, b₁) ∈ G → (a, b₂) ∈ G → b₁ = b₂)
    (hgraph : ∀ g : C(Cantor3, Cantor3),
      #({p ∈ G | p.2 = g p.1} : Set (Cantor3 × Cantor3)) < Cardinal.continuum.{0})
    (hK : Perfect K) (hKne : K.Nonempty) :
    ∃ K' : Set (Cantor3 × Cantor3), Perfect K' ∧ K'.Nonempty ∧ K' ⊆ K ∧ K' ∩ G = ∅ := by
  classical
  by_cases hvert : ∃ (a : Cantor3) (W : Set (Cantor3 × Cantor3)),
      IsClopen W ∧ (W ∩ K).Nonempty ∧ W ∩ K ⊆ {p | p.1 = a}
  · rcases hvert with ⟨a, W, hWcl, hWKne, hWsub⟩
    have hLperf : Perfect (W ∩ K) := ⟨hWcl.isClosed.inter hK.closed, hK.acc.open_inter hWcl.isOpen⟩
    by_cases hdisj : (W ∩ K) ∩ G = ∅
    · exact ⟨W ∩ K, hLperf, hWKne, inter_subset_right, hdisj⟩
    · obtain ⟨p₀, hp₀L, hp₀G⟩ := Set.nonempty_iff_ne_empty.mpr hdisj
      have hacc := (preperfect_iff_nhds.mp hLperf.acc) p₀ hp₀L univ univ_mem
      rcases hacc with ⟨p₁, ⟨_, hp₁L⟩, hp₁ne⟩
      have hp₀a : p₀.1 = a := hWsub hp₀L
      have hp₁a : p₁.1 = a := hWsub hp₁L
      have hp₂ne : p₁.2 ≠ p₀.2 := by
        intro h
        exact hp₁ne (Prod.ext (hp₁a.trans hp₀a.symm) h)
      have hex : ∃ n : ℕ, p₁.2 n ≠ p₀.2 n := by
        by_contra h
        push Not at h
        exact hp₂ne (funext h)
      rcases hex with ⟨n, hn⟩
      let V : Set (Cantor3 × Cantor3) := (fun q : Cantor3 × Cantor3 => q.2 n) ⁻¹' {p₁.2 n}
      have hVcl : IsClopen V := by
        have hcont : Continuous (fun q : Cantor3 × Cantor3 => q.2 n) :=
          (continuous_apply n).comp continuous_snd
        exact ⟨(isClosed_discrete _).preimage hcont, (isOpen_discrete _).preimage hcont⟩
      refine ⟨V ∩ (W ∩ K), ⟨hVcl.isClosed.inter hLperf.closed, hLperf.acc.open_inter hVcl.isOpen⟩,
        ⟨p₁, rfl, hp₁L⟩, inter_subset_right.trans inter_subset_right, ?_⟩
      ext q
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hqV, hqL⟩ hqG
      have hqa : q.1 = a := hWsub hqL
      have hqb : q.2 = p₀.2 := hfun a q.2 p₀.2 (hqa ▸ hqG) (hp₀a ▸ hp₀G)
      have hqn : p₀.2 n = p₁.2 n := hqb ▸ hqV
      exact hn hqn.symm
  · push Not at hvert
    have hsplit : ∀ (m : ℕ) (p : Cantor3 × Cantor3), p ∈ K →
        ∃ (m' : ℕ) (q₀ q₁ : Cantor3 × Cantor3) (k : ℕ),
          m + 1 ≤ m' ∧ k < m' ∧ q₀ ∈ cylProd m p ∩ K ∧ q₁ ∈ cylProd m p ∩ K ∧
          q₀.1 k ≠ q₁.1 k := by
      intro m p hp
      have hne : (cylProd m p ∩ K).Nonempty := ⟨p, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, hp⟩
      have hnot := hvert p.1 (cylProd m p) (isClopen_cylProd m p) hne
      rw [Set.not_subset] at hnot
      rcases hnot with ⟨q₁, hq₁, hq₁ne⟩
      have hex : ∃ k : ℕ, p.1 k ≠ q₁.1 k := by
        by_contra h
        push Not at h
        exact hq₁ne (funext h).symm
      rcases hex with ⟨k, hk⟩
      exact ⟨max (m + 1) (k + 1), p, q₁, k, le_max_left _ _,
        lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _),
        ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, hp⟩, hq₁, hk⟩
    choose stepM stepQ0 stepQ1 stepK hstepM hstepK hstepQ0 hstepQ1 hstepDiff using hsplit
    let Node := {x : ℕ × (Cantor3 × Cantor3) // x.2 ∈ K}
    let pInit : Cantor3 × Cantor3 := Classical.choose hKne
    have hpInit : pInit ∈ K := Classical.choose_spec hKne
    let tree : List Bool → Node := fun l =>
      List.recOn l ⟨(0, pInit), hpInit⟩ fun b _ ih =>
        if b = false then
          ⟨(stepM ih.1.1 ih.1.2 ih.2, stepQ0 ih.1.1 ih.1.2 ih.2), (hstepQ0 ih.1.1 ih.1.2 ih.2).2⟩
        else
          ⟨(stepM ih.1.1 ih.1.2 ih.2, stepQ1 ih.1.1 ih.1.2 ih.2), (hstepQ1 ih.1.1 ih.1.2 ih.2).2⟩
    have htree_len : ∀ l : List Bool, l.length ≤ (tree l).1.1 := by
      intro l
      induction l with
      | nil => simp [tree]
      | cons b l ih =>
        dsimp [tree]
        split_ifs
        · exact le_trans (Nat.succ_le_succ ih) (hstepM _ _ _)
        · exact le_trans (Nat.succ_le_succ ih) (hstepM _ _ _)
    have htree_step : ∀ (b : Bool) (l : List Bool),
        (tree l).1.1 + 1 ≤ (tree (b :: l)).1.1 ∧
        (tree (b :: l)).1.2 ∈ cylProd (tree l).1.1 (tree l).1.2 := by
      intro b l
      cases b
      · exact ⟨hstepM _ _ _, (hstepQ0 _ _ _).1⟩
      · exact ⟨hstepM _ _ _, (hstepQ1 _ _ _).1⟩
    have htree_mono : ∀ (t : Cantor2) {n₁ n₂ : ℕ}, n₁ ≤ n₂ →
        (tree (initList t n₁)).1.1 ≤ (tree (initList t n₂)).1.1 ∧
        (tree (initList t n₂)).1.2 ∈
          cylProd (tree (initList t n₁)).1.1 (tree (initList t n₁)).1.2 := by
      intro t n₁ n₂ hle
      induction hle with
      | refl => exact ⟨le_rfl, ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
      | @step m hnm ih =>
        have hs := htree_step (t m) (initList t m)
        refine ⟨le_trans ih.1 (le_trans (Nat.le_succ _) hs.1), ?_⟩
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · change (tree (t m :: initList t m)).1.2.1 i = _
          rw [hs.2.1 i (lt_of_lt_of_le hi ih.1), ih.2.1 i hi]
        · change (tree (t m :: initList t m)).1.2.2 i = _
          rw [hs.2.2 i (lt_of_lt_of_le hi ih.1), ih.2.2 i hi]
    let ι : Cantor2 → Cantor3 × Cantor3 := fun t =>
      (fun i => (tree (initList t (i + 1))).1.2.1 i,
       fun i => (tree (initList t (i + 1))).1.2.2 i)
    have hι_cyl : ∀ (t : Cantor2) (n : ℕ),
        ι t ∈ cylProd (tree (initList t n)).1.1 (tree (initList t n)).1.2 := by
      intro t n
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · let N := max n (i + 1)
        have hN1 := htree_mono t (le_max_left n (i + 1))
        have hN2 := htree_mono t (le_max_right n (i + 1))
        have hlen : i < (tree (initList t (i + 1))).1.1 := by
          have h := htree_len (initList t (i + 1))
          rw [initList_length] at h
          omega
        exact (hN2.2.1 i hlen).symm.trans (hN1.2.1 i hi)
      · let N := max n (i + 1)
        have hN1 := htree_mono t (le_max_left n (i + 1))
        have hN2 := htree_mono t (le_max_right n (i + 1))
        have hlen : i < (tree (initList t (i + 1))).1.1 := by
          have h := htree_len (initList t (i + 1))
          rw [initList_length] at h
          omega
        exact (hN2.2.2 i hlen).symm.trans (hN1.2.2 i hi)
    have hι_mem : ∀ t : Cantor2, ι t ∈ K := by
      intro t
      rw [← hK.closed.closure_eq, mem_closure_iff_nhds]
      intro U hU
      rcases exists_cylProd_subset_of_mem_nhds hU with ⟨N, hN⟩
      have hmN : N ≤ (tree (initList t N)).1.1 := by
        simpa [initList_length] using htree_len (initList t N)
      have hcyl := hι_cyl t N
      refine ⟨(tree (initList t N)).1.2, hN ⟨fun i hi => (hcyl.1 i (lt_of_lt_of_le hi hmN)).symm,
        fun i hi => (hcyl.2 i (lt_of_lt_of_le hi hmN)).symm⟩, (tree (initList t N)).2⟩
    have hι_cont : Continuous ι := by
      rw [continuous_iff_continuousAt]
      intro t
      rw [ContinuousAt, Filter.tendsto_def]
      intro U hU
      rcases exists_cylProd_subset_of_mem_nhds hU with ⟨N, hN⟩
      have hopen : IsOpen {t' : Cantor2 | ∀ j < N, t' j = t j} := by
        have heq : {t' : Cantor2 | ∀ j < N, t' j = t j} =
            ⋂ j : Fin N, (fun s : Cantor2 => s j.1) ⁻¹' {t j.1} := by
          ext s
          simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
          exact ⟨fun h j => h j.1 j.2, fun h j hj => h ⟨j, hj⟩⟩
        rw [heq]
        exact isOpen_iInter_of_finite fun j =>
          (isOpen_discrete _).preimage (continuous_apply j.1)
      refine Filter.mem_of_superset (hopen.mem_nhds (fun _ _ => rfl)) ?_
      intro t' ht'
      apply hN
      have hinit : initList t' N = initList t N := initList_congr ht'
      have hmN : N ≤ (tree (initList t N)).1.1 := by
        simpa [initList_length] using htree_len (initList t N)
      have hc1 := hι_cyl t N
      have hc2 := hι_cyl t' N
      rw [hinit] at hc2
      exact ⟨fun i hi => (hc2.1 i (lt_of_lt_of_le hi hmN)).trans
          (hc1.1 i (lt_of_lt_of_le hi hmN)).symm,
        fun i hi => (hc2.2 i (lt_of_lt_of_le hi hmN)).trans
          (hc1.2 i (lt_of_lt_of_le hi hmN)).symm⟩
    have hι1_inj : Injective (fun t : Cantor2 => (ι t).1) := by
      intro t₁ t₂ heq
      by_contra hne
      have hex : ∃ n : ℕ, t₁ n ≠ t₂ n := by
        by_contra h
        push Not at h
        exact hne (funext h)
      let n := Nat.find hex
      have hn : t₁ n ≠ t₂ n := Nat.find_spec hex
      have hpre : ∀ i < n, t₁ i = t₂ i := by
        intro i hi
        by_contra h
        exact Nat.find_min hex hi h
      have hinit : initList t₁ n = initList t₂ n := initList_congr hpre
      let s := initList t₁ n
      let k := stepK (tree s).1.1 (tree s).1.2 (tree s).2
      have hklt : k < stepM (tree s).1.1 (tree s).1.2 (tree s).2 := hstepK _ _ _
      have hdiff := hstepDiff (tree s).1.1 (tree s).1.2 (tree s).2
      have hc1 := hι_cyl t₁ (n + 1)
      have hc2 := hι_cyl t₂ (n + 1)
      simp only [initList] at hc1 hc2
      rw [← hinit] at hc2
      cases hb1 : t₁ n <;> cases hb2 : t₂ n
      · exact hn (hb1.trans hb2.symm)
      · rw [hb1] at hc1
        rw [hb2] at hc2
        have e1 : (ι t₁).1 k = (stepQ0 (tree s).1.1 (tree s).1.2 (tree s).2).1 k := by
          simpa [tree, s] using hc1.1 k (by simpa [tree, s] using hklt)
        have e2 : (ι t₂).1 k = (stepQ1 (tree s).1.1 (tree s).1.2 (tree s).2).1 k := by
          simpa [tree, s] using hc2.1 k (by simpa [tree, s] using hklt)
        exact hdiff (e1.symm.trans ((congr_fun heq k).trans e2))
      · rw [hb1] at hc1
        rw [hb2] at hc2
        have e1 : (ι t₁).1 k = (stepQ1 (tree s).1.1 (tree s).1.2 (tree s).2).1 k := by
          simpa [tree, s] using hc1.1 k (by simpa [tree, s] using hklt)
        have e2 : (ι t₂).1 k = (stepQ0 (tree s).1.1 (tree s).1.2 (tree s).2).1 k := by
          simpa [tree, s] using hc2.1 k (by simpa [tree, s] using hklt)
        exact hdiff (e2.symm.trans ((congr_fun heq k).symm.trans e1))
      · exact hn (hb1.trans hb2.symm)
    have hι_inj : Injective ι := fun t₁ t₂ h => hι1_inj (congrArg Prod.fst h)
    let K₁ : Set Cantor3 := range (fun t : Cantor2 => (ι t).1)
    have hK₁_closed : IsClosed K₁ := by
      rw [show K₁ = (fun t : Cantor2 => (ι t).1) '' univ by simp [K₁]]
      exact (isCompact_univ.image (continuous_fst.comp hι_cont)).isClosed
    have hK₁_ne : K₁.Nonempty := ⟨(ι (fun _ => false)).1, ⟨fun _ => false, rfl⟩⟩
    let e₁_equiv : Cantor2 ≃ K₁ := Equiv.ofBijective
      (fun t => ⟨(ι t).1, ⟨t, rfl⟩⟩)
      ⟨fun t₁ t₂ h => hι1_inj (congrArg Subtype.val h), fun ⟨y, t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
    have he₁_cont : Continuous e₁_equiv :=
      Continuous.subtype_mk (continuous_fst.comp hι_cont) _
    let e₁ : Cantor2 ≃ₜ K₁ := he₁_cont.homeoOfEquivCompactToT2
    rcases exists_continuous_retraction hK₁_closed hK₁_ne with ⟨R, hRcont, hRmem, hRfix⟩
    let gFun : C(Cantor3, Cantor3) :=
      ⟨fun x => (ι (e₁.symm ⟨R x, hRmem x⟩)).2,
        continuous_snd.comp (hι_cont.comp (e₁.symm.continuous.comp
          (Continuous.subtype_mk hRcont hRmem)))⟩
    have hg_eq : ∀ t : Cantor2, gFun (ι t).1 = (ι t).2 := by
      intro t
      have h1 : (⟨R (ι t).1, hRmem (ι t).1⟩ : K₁) = e₁ t := by
        apply Subtype.ext
        exact hRfix (ι t).1 ⟨t, rfl⟩
      change (ι (e₁.symm ⟨R (ι t).1, hRmem (ι t).1⟩)).2 = (ι t).2
      rw [h1, e₁.symm_apply_apply]
    have hcard : #{t : Cantor2 | ι t ∈ G} < Cardinal.continuum.{0} := by
      have hle : #{t : Cantor2 | ι t ∈ G} ≤
          #({p ∈ G | p.2 = gFun p.1} : Set (Cantor3 × Cantor3)) := by
        refine Cardinal.mk_le_of_injective
          (f := fun x : {t : Cantor2 | ι t ∈ G} => ⟨ι x.1, x.2, (hg_eq x.1).symm⟩) ?_
        intro x y h
        exact Subtype.ext (hι_inj (congrArg Subtype.val h))
      exact lt_of_le_of_lt hle (hgraph gFun)
    rcases exists_perfect_disjoint_of_mk_lt_continuum hι_cont hι_inj hcard with
      ⟨K', hK', hK'ne, hK'sub, hK'G⟩
    refine ⟨K', hK', hK'ne, ?_, hK'G⟩
    rintro p hp
    rcases hK'sub hp with ⟨t, rfl⟩
    exact hι_mem t

private lemma isMarczewskiNull_phi_image_of_small_graphs (G : Set (Cantor3 × Cantor3))
    (hfun : ∀ a b₁ b₂, (a, b₁) ∈ G → (a, b₂) ∈ G → b₁ = b₂)
    (hgraph : ∀ g : C(Cantor3, Cantor3),
      #({p ∈ G | p.2 = g p.1} : Set (Cantor3 × Cantor3)) < Cardinal.continuum.{0}) :
    OMA.S_mo_319074.IsMarczewskiNull (phi '' G) := by
  intro P hP hPne
  by_cases hsub : P ⊆ Icc (0 : ℝ) 1
  · rcases isMarczewskiNull_rat P hP hPne with ⟨P₀, hP₀, hP₀ne, hP₀P, hP₀Q⟩
    let K : Set (Cantor3 × Cantor3) := phi ⁻¹' P₀
    have hKclosed : IsClosed K := hP₀.closed.preimage continuous_phi
    have hKne : K.Nonempty := by
      rcases hP₀ne with ⟨y, hy⟩
      rcases phi_surj_Icc (hsub (hP₀P hy)) with ⟨p, rfl⟩
      exact ⟨p, hy⟩
    have hKinj : ∀ p₁ ∈ K, ∀ p₂ ∈ K, phi p₁ = phi p₂ → p₁ = p₂ := by
      intro p₁ hp₁ p₂ _ heq
      by_contra hne
      have hq : phi p₁ ∈ range ((↑) : ℚ → ℝ) := phi_eq_imp_rat heq hne
      have hmem : phi p₁ ∈ P₀ ∩ range ((↑) : ℚ → ℝ) := ⟨hp₁, hq⟩
      rw [hP₀Q] at hmem
      exact hmem
    have : CompactSpace K := isCompact_iff_compactSpace.mp hKclosed.isCompact
    let eEquiv : K ≃ P₀ := Equiv.ofBijective
      (fun p => ⟨phi p.1, p.2⟩)
      ⟨fun p₁ p₂ h => Subtype.ext (hKinj p₁.1 p₁.2 p₂.1 p₂.2 (congrArg Subtype.val h)),
       fun ⟨y, hy⟩ => by
         rcases phi_surj_Icc (hsub (hP₀P hy)) with ⟨p, hp⟩
         exact ⟨⟨p, show phi p ∈ P₀ by rw [hp]; exact hy⟩, Subtype.ext hp⟩⟩
    have heCont : Continuous eEquiv :=
      Continuous.subtype_mk (continuous_phi.comp continuous_subtype_val) _
    let eHomeo : K ≃ₜ P₀ := heCont.homeoOfEquivCompactToT2
    have hKperf : Perfect K := by
      refine ⟨hKclosed, ?_⟩
      rw [preperfect_iff_nhds]
      intro p hp U hU
      rcases mem_nhds_iff.mp hU with ⟨W, hWU, hWopen, hpW⟩
      have hpre_open : IsOpen (eHomeo.symm ⁻¹' ((Subtype.val : K → Cantor3 × Cantor3) ⁻¹' W)) :=
        (hWopen.preimage continuous_subtype_val).preimage eHomeo.symm.continuous
      rw [isOpen_induced_iff] at hpre_open
      rcases hpre_open with ⟨V, hVopen, hVeq⟩
      have hphiV : phi p ∈ V := by
        have hmem : (⟨phi p, hp⟩ : P₀) ∈
            eHomeo.symm ⁻¹' ((Subtype.val : K → Cantor3 × Cantor3) ⁻¹' W) := by
          change (eHomeo.symm (eHomeo ⟨p, hp⟩)).1 ∈ W
          rw [eHomeo.symm_apply_apply]
          exact hpW
        rw [← hVeq] at hmem
        exact hmem
      have hacc := (preperfect_iff_nhds.mp hP₀.acc) (phi p) hp V (hVopen.mem_nhds hphiV)
      rcases hacc with ⟨y, ⟨hyV, hyP₀⟩, hyne⟩
      have hy_mem : (⟨y, hyP₀⟩ : P₀) ∈ (Subtype.val : P₀ → ℝ) ⁻¹' V := hyV
      rw [hVeq] at hy_mem
      let q : K := eHomeo.symm ⟨y, hyP₀⟩
      refine ⟨q.1, ⟨hWU hy_mem, q.2⟩, ?_⟩
      intro hqp
      apply hyne
      have h1 : eHomeo q = ⟨y, hyP₀⟩ := eHomeo.apply_symm_apply ⟨y, hyP₀⟩
      have h2 : eHomeo q = ⟨phi p, hp⟩ := by
        apply Subtype.ext
        change phi q.1 = phi p
        rw [hqp]
      exact congrArg Subtype.val (h1.symm.trans h2)
    rcases exists_perfect_disjoint_in_prod hfun hgraph hKperf hKne with
      ⟨K', hK', hK'ne, hK'sub, hK'G⟩
    refine ⟨phi '' K', ⟨(hK'.closed.isCompact.image continuous_phi).isClosed, ?_⟩,
      hK'ne.image phi, ?_, ?_⟩
    · rw [preperfect_iff_nhds]
      rintro _ ⟨p, hpK', rfl⟩ U hU
      have hpre : phi ⁻¹' U ∈ 𝓝 p := continuous_phi.continuousAt.preimage_mem_nhds hU
      have hacc := (preperfect_iff_nhds.mp hK'.acc) p hpK' (phi ⁻¹' U) hpre
      rcases hacc with ⟨q, ⟨hqU, hqK'⟩, hqne⟩
      refine ⟨phi q, ⟨hqU, ⟨q, hqK', rfl⟩⟩, ?_⟩
      intro hpeq
      exact hqne (hKinj q (hK'sub hqK') p (hK'sub hpK') hpeq)
    · rintro _ ⟨p, hpK', rfl⟩
      exact hP₀P (hK'sub hpK')
    · ext y
      simp only [mem_inter_iff, mem_image, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨k', hk'K', rfl⟩ ⟨g, hgG, hge⟩
      have hk'K : k' ∈ K := hK'sub hk'K'
      have hkg : k' = g := by
        by_contra hne
        have hq : phi k' ∈ range ((↑) : ℚ → ℝ) := phi_eq_imp_rat hge.symm hne
        have hmem : phi k' ∈ P₀ ∩ range ((↑) : ℚ → ℝ) := ⟨hk'K, hq⟩
        rw [hP₀Q] at hmem
        exact hmem
      have hmem : k' ∈ K' ∩ G := ⟨hk'K', hkg ▸ hgG⟩
      rw [hK'G] at hmem
      exact hmem
  · rw [Set.not_subset] at hsub
    rcases hsub with ⟨x, hxP, hxIcc⟩
    have hnhds : (Icc (0 : ℝ) 1)ᶜ ∈ 𝓝 x := isClosed_Icc.isOpen_compl.mem_nhds hxIcc
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨r, hr, hball⟩
    have hhalf : 0 < r / 2 := half_pos hr
    have hperf := hP.closure_nhds_inter x hxP (Metric.mem_ball_self hhalf) Metric.isOpen_ball
    refine ⟨closure (Metric.ball x (r / 2) ∩ P), hperf.1, hperf.2,
      hP.closed.closure_subset_iff.mpr inter_subset_right, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_image, mem_empty_iff_false, iff_false, not_and]
    rintro hyCl ⟨p, _, rfl⟩
    have hyCB : phi p ∈ Metric.closedBall x (r / 2) :=
      (closure_mono inter_subset_left |>.trans Metric.closure_ball_subset_closedBall) hyCl
    have hyB : phi p ∈ Metric.ball x r := Metric.closedBall_subset_ball (by linarith) hyCB
    exact hball hyB (phi_mem_Icc p)

/-! ### Section 5: Digit splitting and transfinite construction of `G₁, G₂` -/

private def splitDigit (e : Fin 3) (b : Bool) : Fin 3 × Fin 3 :=
  match e.1, b with
  | 0, false => (0, 1)
  | 0, true => (1, 0)
  | 1, false => (0, 2)
  | 1, true => (2, 0)
  | _, false => (1, 2)
  | _, true => (2, 1)

private lemma splitDigit_sum (e : Fin 3) (b : Bool) :
    (splitDigit e b).1.1 + (splitDigit e b).2.1 = e.1 + 1 := by
  fin_cases e <;> cases b <;> decide

private lemma splitDigit_fst_inj (e : Fin 3) : Injective (fun b => (splitDigit e b).1) := by
  intro b₁ b₂ h
  fin_cases e <;> cases b₁ <;> cases b₂ <;> simp_all [splitDigit]

private lemma splitDigit_snd_inj (e : Fin 3) : Injective (fun b => (splitDigit e b).2) := by
  intro b₁ b₂ h
  fin_cases e <;> cases b₁ <;> cases b₂ <;> simp_all [splitDigit]

private def splitSeq (u : Cantor3) (s : Cantor2) : Cantor3 × Cantor3 :=
  (fun k => (splitDigit (u k) (s k)).1, fun k => (splitDigit (u k) (s k)).2)

private lemma splitSeq_sum (u : Cantor3) (s : Cantor2) (k : ℕ) :
    ((splitSeq u s).1 k : ℕ) + ((splitSeq u s).2 k : ℕ) = (u k : ℕ) + 1 :=
  splitDigit_sum (u k) (s k)

private lemma splitSeq_fst_inj (u : Cantor3) : Injective (fun s => (splitSeq u s).1) := by
  intro s₁ s₂ h
  funext k
  exact splitDigit_fst_inj (u k) (congr_fun h k)

private lemma splitSeq_snd_inj (u : Cantor3) : Injective (fun s => (splitSeq u s).2) := by
  intro s₁ s₂ h
  funext k
  exact splitDigit_snd_inj (u k) (congr_fun h k)

private lemma exists_avoiding_two {α β : Type} (f₁ f₂ : Cantor2 → α)
    (hf₁ : Injective f₁) (hf₂ : Injective f₂)
    (h₁ h₂ : β → α) (hβ : #β < Cardinal.continuum.{0}) :
    ∃ s : Cantor2, (∀ b : β, f₁ s ≠ h₁ b) ∧ (∀ b : β, f₂ s ≠ h₂ b) := by
  let B₁ : Set Cantor2 := {s | ∃ b : β, f₁ s = h₁ b}
  let B₂ : Set Cantor2 := {s | ∃ b : β, f₂ s = h₂ b}
  have hB₁ : #B₁ ≤ #β := by
    choose φ hφ using fun x : B₁ => x.2
    refine Cardinal.mk_le_of_injective (f := φ) ?_
    intro x y heq
    apply Subtype.ext
    apply hf₁
    rw [hφ x, hφ y, heq]
  have hB₂ : #B₂ ≤ #β := by
    choose φ hφ using fun x : B₂ => x.2
    refine Cardinal.mk_le_of_injective (f := φ) ?_
    intro x y heq
    apply Subtype.ext
    apply hf₂
    rw [hφ x, hφ y, heq]
  have hlt : #(B₁ ∪ B₂ : Set Cantor2) < Cardinal.continuum.{0} := by
    calc
      #(B₁ ∪ B₂ : Set Cantor2) ≤ #B₁ + #B₂ := Cardinal.mk_union_le B₁ B₂
      _ < Cardinal.continuum.{0} :=
        Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum
          (lt_of_le_of_lt hB₁ hβ) (lt_of_le_of_lt hB₂ hβ)
  have hne : (B₁ ∪ B₂) ≠ univ := by
    intro huniv
    rw [huniv, Cardinal.mk_univ, mk_cantor2] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨s, hs⟩ : ∃ s : Cantor2, s ∉ B₁ ∪ B₂ := by
    by_contra h
    push Not at h
    exact hne (eq_univ_of_forall h)
  exact ⟨s, fun b hb => hs (Or.inl ⟨b, hb⟩), fun b hb => hs (Or.inr ⟨b, hb⟩)⟩

private abbrev Idx : Type := (Cardinal.continuum.{0}).ord.ToType

private lemma mk_idx : #Idx = Cardinal.continuum.{0} :=
  Cardinal.mk_ord_toType Cardinal.continuum.{0}

private lemma mk_Iio_idx_lt (i : Idx) : #(Iio i) < Cardinal.continuum.{0} := by
  have h := Cardinal.mk_Iio_lt i (by simp [Idx, Ordinal.type_toType])
  simpa [Idx, Cardinal.mk_ord_toType] using h

private lemma exists_surj_uv : ∃ e : Idx → Cantor3 × Cantor3, Surjective e := by
  have hcard : #(Cantor3 × Cantor3) = #Idx := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, mk_cantor3, Cardinal.continuum_mul_self, mk_idx]
  rcases Quotient.exact hcard with ⟨e⟩
  exact ⟨e.symm, e.symm.surjective⟩

private lemma exists_surj_continuousMap : ∃ e : Idx → C(Cantor3, Cantor3), Surjective e := by
  classical
  have hle : #C(Cantor3, Cantor3) ≤ #Idx := mk_continuousMap_cantor3_le.trans_eq mk_idx.symm
  rcases (Cardinal.le_def _ _).mp hle with ⟨emb⟩
  let f : Idx → C(Cantor3, Cantor3) := fun i =>
    if h : ∃ g : C(Cantor3, Cantor3), emb g = i then Classical.choose h else ContinuousMap.id _
  refine ⟨f, fun g => ⟨emb g, ?_⟩⟩
  have h : ∃ g' : C(Cantor3, Cantor3), emb g' = emb g := ⟨g, rfl⟩
  dsimp [f]
  rw [dif_pos h]
  exact emb.injective (Classical.choose_spec h)

private lemma exists_marczewskiNull_pair_covering_Icc :
    ∃ B₁ B₂ : Set ℝ,
      OMA.S_mo_319074.IsMarczewskiNull B₁ ∧
      OMA.S_mo_319074.IsMarczewskiNull B₂ ∧
      B₁ ⊆ Icc (0 : ℝ) 1 ∧
      ∀ r ∈ Icc (1 / 2 : ℝ) (3 / 2), ∃ b₁ ∈ B₁, ∃ b₂ ∈ B₂, b₁ + b₂ = r := by
  classical
  rcases exists_surj_uv with ⟨uvEnum, huvSurj⟩
  rcases exists_surj_continuousMap with ⟨gEnum, hgSurj⟩
  let step : (i : Idx) → (∀ j : Idx, j < i → (Cantor3 × Cantor3) × (Cantor3 × Cantor3)) →
      (Cantor3 × Cantor3) × (Cantor3 × Cantor3) := fun i prev =>
    let u := (uvEnum i).1
    let v := (uvEnum i).2
    let h1 := exists_avoiding_two (fun s => (splitSeq u s).1) (fun s => (splitSeq u s).2)
      (splitSeq_fst_inj u) (splitSeq_snd_inj u)
      (fun j : Iio i => (prev j.1 j.2).1.1) (fun j : Iio i => (prev j.1 j.2).2.1)
      (mk_Iio_idx_lt i)
    let s₁ := Classical.choose h1
    let a₁ := (splitSeq u s₁).1
    let a₂ := (splitSeq u s₁).2
    let h2 := exists_avoiding_two (fun s => (splitSeq v s).1) (fun s => (splitSeq v s).2)
      (splitSeq_fst_inj v) (splitSeq_snd_inj v)
      (fun j : Iio i => gEnum j.1 a₁) (fun j : Iio i => gEnum j.1 a₂)
      (mk_Iio_idx_lt i)
    let s₂ := Classical.choose h2
    let b₁ := (splitSeq v s₂).1
    let b₂ := (splitSeq v s₂).2
    ((a₁, b₁), (a₂, b₂))
  let F : Idx → (Cantor3 × Cantor3) × (Cantor3 × Cantor3) :=
    WellFounded.fix (wellFounded_lt : WellFounded ((· < ·) : Idx → Idx → Prop)) step
  have hF_spec : ∀ i : Idx,
      (phi (F i).1 + phi (F i).2 = phi (uvEnum i) + 1 / 2) ∧
      (∀ j < i, (F i).1.1 ≠ (F j).1.1) ∧
      (∀ j < i, (F i).2.1 ≠ (F j).2.1) ∧
      (∀ j < i, (F i).1.2 ≠ gEnum j (F i).1.1) ∧
      (∀ j < i, (F i).2.2 ≠ gEnum j (F i).2.1) := by
    intro i
    have hFeq : F i = step i (fun j _ => F j) := WellFounded.fix_eq _ step i
    rw [hFeq]
    dsimp only [step]
    set u := (uvEnum i).1
    set v := (uvEnum i).2
    set h1 := exists_avoiding_two (fun s => (splitSeq u s).1) (fun s => (splitSeq u s).2)
      (splitSeq_fst_inj u) (splitSeq_snd_inj u)
      (fun j : Iio i => (F j.1).1.1) (fun j : Iio i => (F j.1).2.1)
      (mk_Iio_idx_lt i)
    set s₁ := Classical.choose h1
    have hs₁ := Classical.choose_spec h1
    set h2 := exists_avoiding_two (fun s => (splitSeq v s).1) (fun s => (splitSeq v s).2)
      (splitSeq_fst_inj v) (splitSeq_snd_inj v)
      (fun j : Iio i => gEnum j.1 (splitSeq u s₁).1)
      (fun j : Iio i => gEnum j.1 (splitSeq u s₁).2)
      (mk_Iio_idx_lt i)
    set s₂ := Classical.choose h2
    have hs₂ := Classical.choose_spec h2
    refine ⟨?_, fun j hj => hs₁.1 ⟨j, hj⟩, fun j hj => hs₁.2 ⟨j, hj⟩,
      fun j hj => hs₂.1 ⟨j, hj⟩, fun j hj => hs₂.2 ⟨j, hj⟩⟩
    exact phi_add_of_digit_sum (splitSeq_sum u s₁) (splitSeq_sum v s₂)
  let G₁ : Set (Cantor3 × Cantor3) := range (fun i : Idx => (F i).1)
  let G₂ : Set (Cantor3 × Cantor3) := range (fun i : Idx => (F i).2)
  have hG₁_fun : ∀ a b₁ b₂, (a, b₁) ∈ G₁ → (a, b₂) ∈ G₁ → b₁ = b₂ := by
    rintro a b₁ b₂ ⟨i, hi⟩ ⟨j, hj⟩
    dsimp only at hi hj
    have hij : i = j := by
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exfalso
        exact (hF_spec j).2.1 i hlt (by rw [hj, hi])
      · exact heq
      · exfalso
        exact (hF_spec i).2.1 j hgt (by rw [hi, hj])
    subst hij
    exact congrArg Prod.snd (hi.symm.trans hj)
  have hG₂_fun : ∀ a b₁ b₂, (a, b₁) ∈ G₂ → (a, b₂) ∈ G₂ → b₁ = b₂ := by
    rintro a b₁ b₂ ⟨i, hi⟩ ⟨j, hj⟩
    dsimp only at hi hj
    have hij : i = j := by
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exfalso
        exact (hF_spec j).2.2.1 i hlt (by rw [hj, hi])
      · exact heq
      · exfalso
        exact (hF_spec i).2.2.1 j hgt (by rw [hi, hj])
    subst hij
    exact congrArg Prod.snd (hi.symm.trans hj)
  have mk_Iic_lt : ∀ j : Idx, #(Iic j) < Cardinal.continuum.{0} := by
    intro j
    have hsub : Iic j ⊆ ({j} : Set Idx) ∪ Iio j := by
      intro x hx
      rcases eq_or_lt_of_le (mem_Iic.mp hx) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr hlt
    calc
      #(Iic j) ≤ #((({j} : Set Idx) ∪ Iio j : Set Idx)) := Cardinal.mk_le_mk_of_subset hsub
      _ ≤ #({j} : Set Idx) + #(Iio j) := Cardinal.mk_union_le _ _
      _ = 1 + #(Iio j) := by rw [Cardinal.mk_singleton]
      _ < Cardinal.continuum.{0} :=
        Cardinal.one_add_lt_of_lt Cardinal.aleph0_le_continuum (mk_Iio_idx_lt j)
  have hG₁_graph : ∀ g : C(Cantor3, Cantor3),
      #({p ∈ G₁ | p.2 = g p.1} : Set (Cantor3 × Cantor3)) < Cardinal.continuum.{0} := by
    intro g
    rcases hgSurj g with ⟨j, rfl⟩
    let S := {p ∈ G₁ | p.2 = gEnum j p.1}
    have hex : ∀ x : S, ∃ i : Iic j, (F i.1).1 = x.1 := by
      rintro ⟨p, ⟨i, rfl⟩, hpg⟩
      have hle : i ≤ j := by
        by_contra hnot
        have hlt : j < i := lt_of_not_ge hnot
        exact (hF_spec i).2.2.2.1 j hlt hpg
      exact ⟨⟨i, hle⟩, rfl⟩
    choose idx hidx using hex
    have hinj : Injective idx := by
      intro x y h
      apply Subtype.ext
      rw [← hidx x, ← hidx y, h]
    exact lt_of_le_of_lt (Cardinal.mk_le_of_injective hinj) (mk_Iic_lt j)
  have hG₂_graph : ∀ g : C(Cantor3, Cantor3),
      #({p ∈ G₂ | p.2 = g p.1} : Set (Cantor3 × Cantor3)) < Cardinal.continuum.{0} := by
    intro g
    rcases hgSurj g with ⟨j, rfl⟩
    let S := {p ∈ G₂ | p.2 = gEnum j p.1}
    have hex : ∀ x : S, ∃ i : Iic j, (F i.1).2 = x.1 := by
      rintro ⟨p, ⟨i, rfl⟩, hpg⟩
      have hle : i ≤ j := by
        by_contra hnot
        have hlt : j < i := lt_of_not_ge hnot
        exact (hF_spec i).2.2.2.2 j hlt hpg
      exact ⟨⟨i, hle⟩, rfl⟩
    choose idx hidx using hex
    have hinj : Injective idx := by
      intro x y h
      apply Subtype.ext
      rw [← hidx x, ← hidx y, h]
    exact lt_of_le_of_lt (Cardinal.mk_le_of_injective hinj) (mk_Iic_lt j)
  refine ⟨phi '' G₁, phi '' G₂,
    isMarczewskiNull_phi_image_of_small_graphs G₁ hG₁_fun hG₁_graph,
    isMarczewskiNull_phi_image_of_small_graphs G₂ hG₂_fun hG₂_graph,
    ?_, ?_⟩
  · rintro _ ⟨p, _, rfl⟩
    exact phi_mem_Icc p
  · intro r hr
    have hmem : r - 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rcases phi_surj_Icc hmem with ⟨uv, huv⟩
    rcases huvSurj uv with ⟨i, hi⟩
    refine ⟨phi (F i).1, ⟨(F i).1, ⟨i, rfl⟩, rfl⟩, phi (F i).2, ⟨(F i).2, ⟨i, rfl⟩, rfl⟩, ?_⟩
    have hsum := (hF_spec i).1
    rw [hi, huv] at hsum
    linarith

/-! ### Section 6: Translates and final assembly -/

private lemma perfect_image_homeomorph {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) {P : Set α} (hP : Perfect P) : Perfect (e '' P) := by
  refine ⟨e.isClosed_image.mpr hP.closed, ?_⟩
  rw [preperfect_iff_nhds]
  rintro _ ⟨x, hxP, rfl⟩ U hU
  have hpre : e ⁻¹' U ∈ 𝓝 x := e.continuous.continuousAt.preimage_mem_nhds hU
  have hacc := (preperfect_iff_nhds.mp hP.acc) x hxP (e ⁻¹' U) hpre
  rcases hacc with ⟨y, ⟨hyU, hyP⟩, hyne⟩
  exact ⟨e y, ⟨hyU, ⟨y, hyP, rfl⟩⟩, fun h => hyne (e.injective h)⟩

private lemma isMarczewskiNull_add_right {B : Set ℝ} (hB : OMA.S_mo_319074.IsMarczewskiNull B)
    (c : ℝ) : OMA.S_mo_319074.IsMarczewskiNull ((fun x => x + c) '' B) := by
  intro P hP hPne
  let e : ℝ ≃ₜ ℝ := Homeomorph.addRight c
  have hPe : Perfect (e.symm '' P) := perfect_image_homeomorph e.symm hP
  rcases hB (e.symm '' P) hPe (hPne.image e.symm) with ⟨Q, hQ, hQne, hQP, hQB⟩
  refine ⟨e '' Q, perfect_image_homeomorph e hQ, hQne.image e, ?_, ?_⟩
  · rintro _ ⟨q, hqQ, rfl⟩
    rcases hQP hqQ with ⟨p, hpP, hpq⟩
    have : e q = p := by
      rw [← hpq]
      exact e.apply_symm_apply p
    rwa [this]
  · ext y
    simp only [mem_inter_iff, mem_image, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨q, hqQ, rfl⟩ ⟨b, hbB, hqb⟩
    have hEq : q = b := by
      have : e q = e b := hqb.symm
      exact e.injective this
    have hmem : q ∈ Q ∩ B := ⟨hqQ, hEq ▸ hbB⟩
    rw [hQB] at hmem
    exact hmem

private theorem main_proof : OMA.S_mo_319074.ExistsMarczewskiNullAdditiveBasis := by
  rcases exists_marczewskiNull_pair_covering_Icc with ⟨B₁, B₂, hB₁, hB₂, hB₁Icc, hcov⟩
  let A : Set ℝ := B₂ ∪ ⋃ (n : ℤ), (fun x => x + (n : ℝ)) '' B₁
  refine ⟨A, ?_, 2, le_rfl, ?_⟩
  · intro P hP hPne
    rcases hPne with ⟨x, hxP⟩
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hP1 := hP.closure_nhds_inter x hxP (Metric.mem_ball_self hhalf) Metric.isOpen_ball
    let P₁ : Set ℝ := closure (Metric.ball x (1 / 2) ∩ P)
    have hP₁P : P₁ ⊆ P := hP.closed.closure_subset_iff.mpr inter_subset_right
    have hP₁bound : ∀ y ∈ P₁, x - 1 / 2 ≤ y ∧ y ≤ x + 1 / 2 := by
      intro y hy
      have hcb : y ∈ Metric.closedBall x (1 / 2) :=
        (closure_mono inter_subset_left |>.trans Metric.closure_ball_subset_closedBall) hy
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hcb
      constructor <;> linarith
    let k : ℤ := ⌊x⌋
    have hk1 : (k : ℝ) ≤ x := Int.floor_le x
    have hk2 : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
    rcases hB₂ P₁ hP1.1 hP1.2 with ⟨P₂, hP₂, hP₂ne, hP₂P₁, hP₂B₂⟩
    rcases isMarczewskiNull_add_right hB₁ ((k - 1 : ℤ) : ℝ) P₂ hP₂ hP₂ne with
      ⟨P₃, hP₃, hP₃ne, hP₃P₂, hP₃disj⟩
    rcases isMarczewskiNull_add_right hB₁ (k : ℝ) P₃ hP₃ hP₃ne with
      ⟨P₄, hP₄, hP₄ne, hP₄P₃, hP₄disj⟩
    rcases isMarczewskiNull_add_right hB₁ ((k + 1 : ℤ) : ℝ) P₄ hP₄ hP₄ne with
      ⟨P₅, hP₅, hP₅ne, hP₅P₄, hP₅disj⟩
    refine ⟨P₅, hP₅, hP₅ne, hP₅P₄.trans (hP₄P₃.trans (hP₃P₂.trans (hP₂P₁.trans hP₁P))), ?_⟩
    ext y
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hyP₅ hyA
    have hyP₄ : y ∈ P₄ := hP₅P₄ hyP₅
    have hyP₃ : y ∈ P₃ := hP₄P₃ hyP₄
    have hyP₂ : y ∈ P₂ := hP₃P₂ hyP₃
    have hyP₁ : y ∈ P₁ := hP₂P₁ hyP₂
    rcases hyA with hyB₂ | hyUnion
    · have hmem : y ∈ P₂ ∩ B₂ := ⟨hyP₂, hyB₂⟩
      rw [hP₂B₂] at hmem
      exact hmem
    · rcases mem_iUnion.mp hyUnion with ⟨n, b, hbB₁, rfl⟩
      have hb01 := hB₁Icc hbB₁
      have hyb := hP₁bound (b + (n : ℝ)) hyP₁
      have hn_lt : (n : ℝ) < ((k + 2 : ℤ) : ℝ) := by
        push_cast
        linarith [hb01.1, hyb.2, hk2]
      have hn_gt : ((k - 2 : ℤ) : ℝ) < (n : ℝ) := by
        push_cast
        linarith [hb01.2, hyb.1, hk1]
      have hn_lt' : n < k + 2 := by exact_mod_cast hn_lt
      have hn_gt' : k - 2 < n := by exact_mod_cast hn_gt
      have hcases : n = k - 1 ∨ n = k ∨ n = k + 1 := by omega
      rcases hcases with rfl | rfl | rfl
      · have hmem : b + ((k - 1 : ℤ) : ℝ) ∈ P₃ ∩ (fun x => x + ((k - 1 : ℤ) : ℝ)) '' B₁ :=
          ⟨hyP₃, ⟨b, hbB₁, rfl⟩⟩
        rw [hP₃disj] at hmem
        exact hmem
      · have hmem : b + (k : ℝ) ∈ P₄ ∩ (fun x => x + (k : ℝ)) '' B₁ :=
          ⟨hyP₄, ⟨b, hbB₁, rfl⟩⟩
        rw [hP₄disj] at hmem
        exact hmem
      · have hmem : b + ((k + 1 : ℤ) : ℝ) ∈ P₅ ∩ (fun x => x + ((k + 1 : ℤ) : ℝ)) '' B₁ :=
          ⟨hyP₅, ⟨b, hbB₁, rfl⟩⟩
        rw [hP₅disj] at hmem
        exact hmem
  · ext x
    simp only [OMA.S_mo_319074.iteratedSumSet, mem_ofPred_eq, mem_univ, iff_true]
    let n : ℤ := ⌊x - 1 / 2⌋
    have hn1 : (n : ℝ) ≤ x - 1 / 2 := Int.floor_le (x - 1 / 2)
    have hn2 : x - 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one (x - 1 / 2)
    have hmem : x - (n : ℝ) ∈ Icc (1 / 2 : ℝ) (3 / 2) := ⟨by linarith, by linarith⟩
    rcases hcov (x - (n : ℝ)) hmem with ⟨b₁, hb₁, b₂, hb₂, hsum⟩
    refine ⟨![b₁ + (n : ℝ), b₂], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact Or.inr (mem_iUnion.mpr ⟨n, ⟨b₁, hb₁, rfl⟩⟩)
      · exact Or.inl hb₂
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith

end MO319074Proof

theorem OMA.solution : type_of% @OMA.S_mo_319074.main :=
  MO319074Proof.main_proof
