import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1

/-!
Step `H2` of `Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R3.H1.R1`: the Brun–Titchmarsh bound
`π(y; m, 1) ≤ 3 y / (φ(m) log(y/m))` for `2 ≤ m ≤ y^(19/20)` and `y` large, through a completed
Selberg sieve.

Attribution: the mathematics and the Lean code are the work of the GitHub user jdb19937,
repository https://github.com/jdb19937/carmichael (commit 90765b6f, `brunTitchmarsh_progression`
and its dependencies), used with the author permission; flattened into one file by the submitter.
-/
section
namespace Carmichael
noncomputable section
open Finset Nat ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius ArithmeticFunction.omega
theorem moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d : ℤ) else 0) = if l = m then μ l else 0 := by
  have h : ∀ n > 0, n ∈ {n : ℕ | Squarefree n} →
      (∑ x ∈ n.divisorsAntidiagonal, μ x.fst • (if l = x.snd then (μ l : ℤ) else 0)) =
        (if l ∣ n then (μ n : ℤ) else 0) := by
    intro n hn_pos hn
    rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => μ x • if l = y then (μ l : ℤ) else 0)]
    by_cases hl : l ∣ n
    · rw [if_pos hl, Finset.sum_eq_single l]
      · have hmul : n / l * l = n := Nat.div_mul_cancel hl
        rw [if_pos rfl, smul_eq_mul,
          ← isMultiplicative_moebius.map_mul_of_coprime
            (coprime_of_squarefree_mul (by rw [hmul]; exact hn)), hmul]
      · intro d _ hdl
        rw [if_neg fun hld => hdl hld.symm, smul_zero]
      · intro hl'
        exact absurd (Nat.mem_divisors.mpr ⟨hl, hn_pos.ne'⟩) hl'
    · rw [if_neg hl, Finset.sum_eq_zero]
      intro d hd
      rw [if_neg fun hld => hl (by rw [hld]; exact dvd_of_mem_divisors hd), smul_zero]
  exact (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    (f := fun i => if l ∣ i then (μ i : ℤ) else 0)
    (g := fun n => if l = n then (μ l : ℤ) else 0)
    {n | Squarefree n} (fun _ _ hmn hn => hn.squarefree_of_dvd hmn)).mpr h m
    (Nat.pos_of_ne_zero hm.ne_zero) hm
theorem moebius_inv_dvd_lower_bound' {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℤ) else 0) = if l = m then μ l else 0 := by
  calc (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℤ) else 0)
      = ∑ d ∈ P.divisors, if d ∣ m then (if l ∣ d then (μ d : ℤ) else 0) else 0 := by
        refine sum_congr rfl fun d _ => ?_
        rw [← ite_and]
        exact if_congr and_comm rfl rfl
    _ = ∑ d ∈ P.divisors.filter (· ∣ m), if l ∣ d then (μ d : ℤ) else 0 :=
        (sum_filter _ _).symm
    _ = ∑ d ∈ m.divisors, if l ∣ d then (μ d : ℤ) else 0 := by
        rw [Nat.divisors_filter_dvd_of_dvd hP.ne_zero hm]
    _ = if l = m then μ l else 0 :=
        moebius_inv_dvd_lower_bound l m (hP.squarefree_of_dvd hm)
theorem moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  have h := moebius_inv_dvd_lower_bound' hP l m hm
  calc (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0)
      = ((∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℤ) else 0 : ℤ) : ℝ) := by
        rw [Int.cast_sum]
        refine sum_congr rfl fun d _ => ?_
        split_ifs <;> simp
    _ = ((if l = m then μ l else 0 : ℤ) : ℝ) := by rw [h]
    _ = if l = m then (μ l : ℝ) else 0 := by split_ifs <;> simp
variable (s : SelbergSieve)
def selbergBoundingSum : ℝ :=
  ∑ l ∈ divisors s.prodPrimes, if (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0
theorem selbergBoundingSum_pos : 0 < selbergBoundingSum s := by
  unfold selbergBoundingSum
  rw [← sum_filter]
  apply sum_pos
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    exact selbergTerms_pos hl.1.1
  · refine ⟨1, ?_⟩
    simp only [mem_filter, Nat.one_mem_divisors, Nat.cast_one, one_pow]
    exact ⟨prodPrimes_ne_zero, s.one_le_level⟩
theorem selbergBoundingSum_ne_zero : selbergBoundingSum s ≠ 0 :=
  (selbergBoundingSum_pos s).ne'
theorem selbergBoundingSum_nonneg : 0 ≤ selbergBoundingSum s :=
  (selbergBoundingSum_pos s).le
def selbergWeights : ℕ → ℝ := fun d =>
  if d ∣ s.prodPrimes then
    (s.nu d)⁻¹ * s.selbergTerms d * μ d * (selbergBoundingSum s)⁻¹ *
      ∑ m ∈ divisors s.prodPrimes,
        if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0
  else 0
theorem selbergWeights_eq_zero_of_not_dvd {d : ℕ} (hd : ¬d ∣ s.prodPrimes) :
    selbergWeights s d = 0 := by
  rw [selbergWeights, if_neg hd]
theorem selbergWeights_eq_zero (d : ℕ) (hd : ¬(d : ℝ) ^ 2 ≤ s.level) :
    selbergWeights s d = 0 := by
  unfold selbergWeights
  split_ifs with h
  · rw [mul_eq_zero_of_right]
    apply Finset.sum_eq_zero
    refine fun m hm => if_neg fun hyp => hd ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.pos_of_mem_divisors hm
    calc (d : ℝ) ^ 2 = (d : ℝ) ^ 2 * 1 := by ring
      _ ≤ (d : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact one_le_pow₀ hm1
      _ = ((d : ℝ) * m) ^ 2 := by ring
      _ ≤ s.level := hyp.1
  · rfl
theorem selbergWeights_mul_mu_nonneg (d : ℕ) (hdP : d ∣ s.prodPrimes) :
    0 ≤ selbergWeights s d * μ d := by
  have h1 : (0 : ℝ) ≤ (s.nu d)⁻¹ := inv_nonneg.mpr (nu_pos_of_dvd_prodPrimes hdP).le
  have h2 : (0 : ℝ) ≤ s.selbergTerms d := (selbergTerms_pos hdP).le
  have h3 : (0 : ℝ) ≤ (selbergBoundingSum s)⁻¹ :=
    inv_nonneg.mpr (selbergBoundingSum_nonneg s)
  have h4 : (0 : ℝ) ≤ ∑ m ∈ divisors s.prodPrimes,
      if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0 := by
    apply sum_nonneg
    intro m hm
    split_ifs with h
    · exact (selbergTerms_pos (dvd_of_mem_divisors hm)).le
    · rfl
  unfold selbergWeights
  rw [if_pos hdP]
  calc (0 : ℝ)
      ≤ ((μ d : ℝ) * μ d) *
          ((s.nu d)⁻¹ * s.selbergTerms d * (selbergBoundingSum s)⁻¹ *
            ∑ m ∈ divisors s.prodPrimes,
              if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0) := by
        apply mul_nonneg (mul_self_nonneg _)
        exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4
    _ = (s.nu d)⁻¹ * s.selbergTerms d * μ d * (selbergBoundingSum s)⁻¹ *
          (∑ m ∈ divisors s.prodPrimes,
            if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0) *
          μ d := by ring
theorem sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬k ∣ l → f l = 0) :
    (∑ l ∈ n.divisors, f l) = ∑ m ∈ n.divisors, if k * m ∣ n then f (k * m) else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · exact fun m _ => if_neg fun hkmn => hkn ((Nat.dvd_mul_right k m).trans hkmn)
    · intro l hl
      by_cases hkl : k ∣ l
      · exact absurd (hkl.trans (dvd_of_mem_divisors hl)) hkn
      · exact h l (dvd_of_mem_divisors hl) hkl
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk => hn (zero_dvd_iff.mp (hk ▸ hkn))
  calc (∑ l ∈ n.divisors, f l)
      = ∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l = k * m then f l else 0 := by
        refine sum_congr rfl fun l hl => ?_
        by_cases hkl : k ∣ l
        · rw [Finset.sum_eq_single (l / k)]
          · rw [if_pos (Nat.mul_div_cancel' hkl).symm]
          · intro m _ hmlk
            refine if_neg fun hlkm => hmlk ?_
            rw [hlkm, Nat.mul_div_cancel_left m hk_pos]
          · intro hnk
            exact absurd (Nat.mem_divisors.mpr
              ⟨(Nat.div_dvd_of_dvd hkl).trans (dvd_of_mem_divisors hl), hn⟩) hnk
        · rw [h l (dvd_of_mem_divisors hl) hkl]
          exact (Finset.sum_eq_zero fun m _ => ite_self 0).symm
    _ = ∑ m ∈ n.divisors, if k * m ∣ n then f (k * m) else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun m _ => ?_
        by_cases hdvd : k * m ∣ n
        · rw [if_pos hdvd,
            Finset.sum_ite_eq_of_mem' n.divisors (k * m) f (Nat.mem_divisors.mpr ⟨hdvd, hn⟩)]
        · rw [if_neg hdvd, Finset.sum_eq_zero]
          intro l hl
          exact if_neg fun hlkm => hdvd (by rw [← hlkm]; exact dvd_of_mem_divisors hl)
theorem selbergWeights_eq_dvds_sum (d : ℕ) :
    s.nu d * selbergWeights s d =
      (selbergBoundingSum s)⁻¹ * μ d *
        ∑ l ∈ divisors s.prodPrimes,
          if d ∣ l ∧ (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0 := by
  by_cases h_dvd : d ∣ s.prodPrimes
  swap
  · rw [selbergWeights_eq_zero_of_not_dvd s h_dvd, mul_zero, Finset.sum_eq_zero, mul_zero]
    intro l hl
    exact if_neg fun h => h_dvd (h.1.trans (dvd_of_mem_divisors hl))
  have hnu_ne : s.nu d ≠ 0 := nu_ne_zero h_dvd
  apply symm
  calc ((selbergBoundingSum s)⁻¹ * μ d *
        ∑ l ∈ divisors s.prodPrimes,
          if d ∣ l ∧ (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0)
      = ∑ l ∈ divisors s.prodPrimes,
          (selbergBoundingSum s)⁻¹ * μ d *
            (if d ∣ l ∧ (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0) := by
        rw [mul_sum]
    _ = ∑ m ∈ divisors s.prodPrimes,
          if d * m ∣ s.prodPrimes then
            (selbergBoundingSum s)⁻¹ * μ d *
              (if d ∣ d * m ∧ ((d * m : ℕ) : ℝ) ^ 2 ≤ s.level then
                s.selbergTerms (d * m) else 0)
          else 0 := by
        apply sum_mul_subst d s.prodPrimes
        intro l _ hdl
        rw [if_neg fun hc => hdl hc.1, mul_zero]
    _ = ∑ m ∈ divisors s.prodPrimes,
          s.nu d * ((s.nu d)⁻¹ * s.selbergTerms d * μ d * (selbergBoundingSum s)⁻¹ *
            (if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0)) := by
        refine sum_congr rfl fun m hm => ?_
        rw [mul_ite_zero, ← ite_and,
          show s.nu d * ((s.nu d)⁻¹ * s.selbergTerms d * μ d * (selbergBoundingSum s)⁻¹ *
            (if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0)) =
            if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then
              s.nu d * ((s.nu d)⁻¹ * s.selbergTerms d * μ d * (selbergBoundingSum s)⁻¹ *
                s.selbergTerms m)
            else 0 from by split_ifs <;> ring]
        refine if_ctx_congr ⟨fun hc => ?_, fun hc => ?_⟩ (fun hc => ?_) fun _ => rfl
        · refine ⟨?_, (coprime_of_squarefree_mul
            (squarefree_of_dvd_prodPrimes hc.1)).symm⟩
          have := hc.2.2
          push_cast at this ⊢
          exact this
        · refine ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd hc.2.symm h_dvd
            (dvd_of_mem_divisors hm), dvd_mul_right d m, ?_⟩
          push_cast
          exact hc.1
        · have hcop : Nat.Coprime d m := hc.2.symm
          rw [selbergTerms_isMultiplicative.map_mul_of_coprime hcop]
          calc (selbergBoundingSum s)⁻¹ * (μ d : ℝ) *
                (s.selbergTerms d * s.selbergTerms m)
              = (s.nu d * (s.nu d)⁻¹) *
                  (s.selbergTerms d * μ d * (selbergBoundingSum s)⁻¹ * s.selbergTerms m) := by
                rw [mul_inv_cancel₀ hnu_ne]
                ring
            _ = _ := by ring
    _ = s.nu d * ((s.nu d)⁻¹ * s.selbergTerms d * μ d * (selbergBoundingSum s)⁻¹ *
          ∑ m ∈ divisors s.prodPrimes,
            if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0) := by
        rw [mul_sum, mul_sum]
    _ = s.nu d * selbergWeights s d := by
        unfold selbergWeights
        rw [if_pos h_dvd]
theorem selbergWeights_diagonalisation (l : ℕ) (hl : l ∈ divisors s.prodPrimes) :
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * selbergWeights s d else 0) =
      if (l : ℝ) ^ 2 ≤ s.level then
        s.selbergTerms l * μ l * (selbergBoundingSum s)⁻¹ else 0 := by
  calc (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * selbergWeights s d else 0)
      = ∑ d ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
          if l ∣ d ∧ d ∣ k ∧ (k : ℝ) ^ 2 ≤ s.level then
            s.selbergTerms k * (selbergBoundingSum s)⁻¹ * (μ d : ℝ) else 0 := by
        refine sum_congr rfl fun d _ => ?_
        rw [selbergWeights_eq_dvds_sum, mul_sum, ite_sum_zero]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_ite_zero, ← ite_and]
        exact if_ctx_congr Iff.rfl (fun _ => by ring) fun _ => rfl
    _ = ∑ k ∈ divisors s.prodPrimes,
          if (k : ℝ) ^ 2 ≤ s.level then
            (∑ d ∈ divisors s.prodPrimes, if l ∣ d ∧ d ∣ k then (μ d : ℝ) else 0) *
              s.selbergTerms k * (selbergBoundingSum s)⁻¹
          else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        apply symm
        rw [← boole_mul, sum_mul, sum_mul, mul_sum]
        refine sum_congr rfl fun d _ => ?_
        rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ← ite_and]
        exact if_ctx_congr (by tauto) (fun _ => by ring) fun _ => rfl
    _ = ∑ k ∈ divisors s.prodPrimes,
          if k = l then
            (if (k : ℝ) ^ 2 ≤ s.level then
              s.selbergTerms k * μ k * (selbergBoundingSum s)⁻¹ else 0)
          else 0 := by
        refine sum_congr rfl fun k hk => ?_
        rw [moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l k
            (dvd_of_mem_divisors hk),
          ite_zero_mul, ite_zero_mul, ← ite_and, ← ite_and]
        exact if_ctx_congr ⟨fun hc => ⟨hc.2.symm, hc.1⟩, fun hc => ⟨hc.2, hc.1.symm⟩⟩
          (fun hc => by rw [hc.1]; ring) fun _ => rfl
    _ = if (l : ℝ) ^ 2 ≤ s.level then
          s.selbergTerms l * μ l * (selbergBoundingSum s)⁻¹ else 0 := by
        rw [Finset.sum_ite_eq_of_mem' (divisors s.prodPrimes) l _ hl]
def selbergMuPlus : ℕ → ℝ := lambdaSquared (selbergWeights s)
theorem selbergWeights_one : selbergWeights s 1 = 1 := by
  unfold selbergWeights
  rw [if_pos (one_dvd _), s.nu_mult.map_one, selbergTerms_isMultiplicative.map_one]
  simp only [inv_one, one_mul, ArithmeticFunction.moebius_apply_one, Int.cast_one, mul_one,
    Nat.cast_one, Nat.coprime_one_right_iff, and_true]
  exact inv_mul_cancel₀ (selbergBoundingSum_ne_zero s)
theorem upperMoebius_selbergMuPlus : IsUpperMoebius (selbergMuPlus s) :=
  upperMoebius_lambdaSquared (selbergWeights s) (selbergWeights_one s)
theorem mainSum_selbergMuPlus : s.mainSum (selbergMuPlus s) = (selbergBoundingSum s)⁻¹ := by
  rw [selbergMuPlus, mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  calc (∑ l ∈ divisors s.prodPrimes, (s.selbergTerms l)⁻¹ *
        (∑ d ∈ divisors s.prodPrimes,
          if l ∣ d then s.nu d * selbergWeights s d else 0) ^ 2)
      = ∑ l ∈ divisors s.prodPrimes,
          (if (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0) *
            ((selbergBoundingSum s)⁻¹) ^ 2 := by
        refine sum_congr rfl fun l hl => ?_
        rw [selbergWeights_diagonalisation s l hl, apply_ite (· ^ 2),
          zero_pow (two_ne_zero), mul_ite_zero, ite_zero_mul]
        refine if_ctx_congr Iff.rfl (fun _ => ?_) fun _ => rfl
        have hgl : s.selbergTerms l ≠ 0 := (selbergTerms_pos (dvd_of_mem_divisors hl)).ne'
        have hmu : (μ l : ℝ) ^ 2 = 1 := by
          rw [← Int.cast_pow, ArithmeticFunction.moebius_sq_eq_one_of_squarefree
            (squarefree_of_mem_divisors_prodPrimes hl), Int.cast_one]
        calc (s.selbergTerms l)⁻¹ *
              (s.selbergTerms l * μ l * (selbergBoundingSum s)⁻¹) ^ 2
            = ((s.selbergTerms l)⁻¹ * s.selbergTerms l) * s.selbergTerms l *
                (μ l : ℝ) ^ 2 * ((selbergBoundingSum s)⁻¹) ^ 2 := by ring
          _ = s.selbergTerms l * ((selbergBoundingSum s)⁻¹) ^ 2 := by
              rw [inv_mul_cancel₀ hgl, hmu]
              ring
    _ = (selbergBoundingSum s)⁻¹ := by
        rw [← sum_mul,
          show (∑ l ∈ divisors s.prodPrimes,
              if (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0) =
            selbergBoundingSum s from rfl,
          sq, ← mul_assoc, mul_inv_cancel₀ (selbergBoundingSum_ne_zero s), one_mul]
theorem eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : m.Coprime d) :
    k = d.gcd (k * m) := by
  obtain ⟨r, rfl⟩ := hkd
  have hrm : r.Coprime m := (hmd.coprime_dvd_right (dvd_mul_left r k)).symm
  have hrm1 : r.gcd m = 1 := hrm
  rw [Nat.gcd_mul_left, hrm1, mul_one]
theorem gcd_fibre_iff {d k m : ℕ} (hdP : d ∣ s.prodPrimes) (hkd : k ∣ d)
    (hk : k ∈ divisors s.prodPrimes) (hm : m ∈ divisors s.prodPrimes) :
    (k * m ∣ s.prodPrimes ∧ k = d.gcd (k * m) ∧ ((k * m : ℕ) : ℝ) ^ 2 ≤ s.level) ↔
      (((k : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d) := by
  have hk0 : k ≠ 0 := (Nat.pos_of_mem_divisors hk).ne'
  constructor
  · rintro ⟨hkmP, hgcd, hy⟩
    refine ⟨by push_cast at hy ⊢; exact hy, ?_⟩
    obtain ⟨r, rfl⟩ := hkd
    have hmk : m.Coprime k :=
      (coprime_of_squarefree_mul (squarefree_of_dvd_prodPrimes hkmP)).symm
    have hrm1 : r.gcd m = 1 := by
      rw [Nat.gcd_mul_left] at hgcd
      have hcancel : k * 1 = k * r.gcd m := by rw [mul_one, ← hgcd]
      exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk0) hcancel).symm
    have hmr : m.Coprime r := Nat.Coprime.symm hrm1
    exact Nat.Coprime.mul_right hmk hmr
  · rintro ⟨hy, hcop⟩
    refine ⟨?_, eq_gcd_mul_of_dvd_of_coprime hkd hcop, by push_cast; exact hy⟩
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (hcop.coprime_dvd_right hkd).symm
      (dvd_of_mem_divisors hk) (dvd_of_mem_divisors hm)
theorem gcd_fibre_sum_eq {d k : ℕ} (hdP : d ∣ s.prodPrimes) (hkd : k ∣ d)
    (hk : k ∈ divisors s.prodPrimes) :
    (∑ l ∈ divisors s.prodPrimes,
        if k = d.gcd l ∧ (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0) =
      s.selbergTerms k *
        ∑ m ∈ divisors s.prodPrimes,
          if ((k : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0 := by
  calc (∑ l ∈ divisors s.prodPrimes,
        if k = d.gcd l ∧ (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0)
      = ∑ m ∈ divisors s.prodPrimes,
          if k * m ∣ s.prodPrimes then
            (if k = d.gcd (k * m) ∧ ((k * m : ℕ) : ℝ) ^ 2 ≤ s.level then
              s.selbergTerms (k * m) else 0)
          else 0 := by
        apply sum_mul_subst k s.prodPrimes
        intro l _ hkl
        apply if_neg
        rintro ⟨hgcd, -⟩
        exact hkl (by rw [hgcd]; exact Nat.gcd_dvd_right d l)
    _ = ∑ m ∈ divisors s.prodPrimes,
          s.selbergTerms k *
            (if ((k : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0) := by
        refine sum_congr rfl fun m hm => ?_
        rw [← ite_and, mul_ite_zero]
        refine if_ctx_congr (gcd_fibre_iff s hdP hkd hk hm) (fun hc => ?_) fun _ => rfl
        have hkm : k.Coprime m := ((hc.2).coprime_dvd_right hkd).symm
        rw [selbergTerms_isMultiplicative.map_mul_of_coprime hkm]
    _ = s.selbergTerms k *
          ∑ m ∈ divisors s.prodPrimes,
            if ((k : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0 := by
        rw [mul_sum]
theorem selbergWeights_mul_mu_mul_le_selbergBoundingSum {d : ℕ} (hdP : d ∣ s.prodPrimes) :
    selbergWeights s d * μ d * selbergBoundingSum s ≤ selbergBoundingSum s := by
  have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
  calc selbergWeights s d * ↑(μ d) * selbergBoundingSum s
      = ∑ k ∈ divisors s.prodPrimes,
          if k ∣ d then
            s.selbergTerms k *
              ∑ m ∈ divisors s.prodPrimes,
                if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0
          else 0 := by
        have hmu : (μ d : ℝ) ^ 2 = 1 := by
          rw [← Int.cast_pow, ArithmeticFunction.moebius_sq_eq_one_of_squarefree
            (squarefree_of_dvd_prodPrimes hdP), Int.cast_one]
        calc selbergWeights s d * ↑(μ d) * selbergBoundingSum s
            = (s.nu d)⁻¹ * s.selbergTerms d * ((μ d : ℝ) ^ 2) *
                ((selbergBoundingSum s)⁻¹ * selbergBoundingSum s) *
                ∑ m ∈ divisors s.prodPrimes,
                  if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then
                    s.selbergTerms m else 0 := by
              unfold selbergWeights
              rw [if_pos hdP]
              ring
          _ = (∑ k ∈ divisors s.prodPrimes, if k ∣ d then s.selbergTerms k else 0) *
                ∑ m ∈ divisors s.prodPrimes,
                  if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then
                    s.selbergTerms m else 0 := by
              rw [hmu, inv_mul_cancel₀ (selbergBoundingSum_ne_zero s),
                sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP]
              ring
          _ = ∑ k ∈ divisors s.prodPrimes,
                if k ∣ d then
                  s.selbergTerms k *
                    ∑ m ∈ divisors s.prodPrimes,
                      if ((d : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then
                        s.selbergTerms m else 0
                else 0 := by
              rw [sum_mul]
              exact sum_congr rfl fun k _ => by rw [ite_zero_mul]
    _ ≤ ∑ k ∈ divisors s.prodPrimes,
          if k ∣ d then
            s.selbergTerms k *
              ∑ m ∈ divisors s.prodPrimes,
                if ((k : ℝ) * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0
          else 0 := by
        apply sum_le_sum
        intro k _
        split_ifs with hkd
        swap
        · exact le_refl 0
        apply mul_le_mul_of_nonneg_left _ (selbergTerms_pos (hkd.trans hdP)).le
        apply sum_le_sum
        intro m hm
        split_ifs with h1 h2 h2
        · exact le_refl _
        · exfalso
          apply h2
          refine ⟨le_trans ?_ h1.1, h1.2⟩
          have hkd' : (k : ℝ) ≤ (d : ℝ) := by
            exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hd_ne) hkd
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have hbase : (k : ℝ) * m ≤ (d : ℝ) * m := mul_le_mul_of_nonneg_right hkd' hm0
          have hk0 : (0 : ℝ) ≤ (k : ℝ) * m := mul_nonneg (Nat.cast_nonneg k) hm0
          exact pow_le_pow_left₀ hk0 hbase 2
        · exact (selbergTerms_pos (dvd_of_mem_divisors hm)).le
        · exact le_refl _
    _ = ∑ k ∈ divisors s.prodPrimes, ∑ l ∈ divisors s.prodPrimes,
          if k = d.gcd l ∧ (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0 := by
        refine sum_congr rfl fun k hk => ?_
        by_cases hkd : k ∣ d
        swap
        · rw [if_neg hkd, eq_comm, Finset.sum_eq_zero]
          intro l _
          apply if_neg
          rintro ⟨hgcd, -⟩
          exact hkd (by rw [hgcd]; exact Nat.gcd_dvd_left d l)
        rw [if_pos hkd]
        exact (gcd_fibre_sum_eq s hdP hkd hk).symm
    _ = selbergBoundingSum s := by
        rw [sum_comm]
        calc (∑ l ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
              if k = d.gcd l ∧ (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0)
            = ∑ l ∈ divisors s.prodPrimes,
                if (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0 := by
              refine sum_congr rfl fun l _ => ?_
              have hmem : d.gcd l ∈ divisors s.prodPrimes :=
                Nat.mem_divisors.mpr
                  ⟨(Nat.gcd_dvd_left d l).trans hdP, prodPrimes_ne_zero⟩
              calc (∑ k ∈ divisors s.prodPrimes,
                    if k = d.gcd l ∧ (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0)
                  = ∑ k ∈ divisors s.prodPrimes,
                      if k = d.gcd l then
                        (if (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0)
                      else 0 := by
                    refine sum_congr rfl fun k _ => ?_
                    rw [ite_and]
                _ = if (l : ℝ) ^ 2 ≤ s.level then s.selbergTerms l else 0 :=
                    Finset.sum_ite_eq_of_mem' _ _ _ hmem
          _ = selbergBoundingSum s := rfl
theorem selberg_bound_weights (d : ℕ) : |selbergWeights s d| ≤ 1 := by
  by_cases hdP : d ∣ s.prodPrimes
  swap
  · rw [selbergWeights_eq_zero_of_not_dvd s hdP, abs_zero]
    exact zero_le_one
  have hle : selbergWeights s d * μ d ≤ 1 := by
    apply le_of_mul_le_mul_right _ (selbergBoundingSum_pos s)
    rw [one_mul]
    exact selbergWeights_mul_mu_mul_le_selbergBoundingSum s hdP
  calc |selbergWeights s d|
      = |selbergWeights s d| * |(μ d : ℝ)| := by
        rw [← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree
          (squarefree_of_dvd_prodPrimes hdP), Int.cast_one, mul_one]
    _ = |selbergWeights s d * μ d| := (abs_mul _ _).symm
    _ = selbergWeights s d * μ d := abs_of_nonneg (selbergWeights_mul_mu_nonneg s d hdP)
    _ ≤ 1 := hle
private theorem lambdaSquared_eq_zero_of_support_wlog {w : ℕ → ℝ} {y : ℝ}
    (hw : ∀ d : ℕ, ¬(d : ℝ) ^ 2 ≤ y → w d = 0) {d : ℕ} (hd : ¬(d : ℝ) ≤ y)
    (d1 d2 : ℕ) (h : d = d1.lcm d2) (hle : d1 ≤ d2) : w d1 * w d2 = 0 := by
  by_cases hyp : (d2 : ℝ) ^ 2 ≤ y
  swap
  · rw [hw d2 hyp, mul_zero]
  exfalso
  apply hd
  have hy0 : (0 : ℝ) ≤ y := le_trans (sq_nonneg _) hyp
  rcases Nat.eq_zero_or_pos d1 with h0 | h1_pos
  · rw [h, h0, Nat.lcm_zero_left, Nat.cast_zero]
    exact hy0
  have h2_pos : 0 < d2 := lt_of_lt_of_le h1_pos hle
  have hdvd : d ∣ d1 * d2 := by
    rw [h]
    exact Nat.lcm_dvd (dvd_mul_right d1 d2) (dvd_mul_left d2 d1)
  have hle_nat : d ≤ d1 * d2 := Nat.le_of_dvd (Nat.mul_pos h1_pos h2_pos) hdvd
  calc (d : ℝ) ≤ ((d1 * d2 : ℕ) : ℝ) := by exact_mod_cast hle_nat
    _ ≤ (d2 : ℝ) ^ 2 := by
        push_cast
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg d2)
    _ ≤ y := hyp
theorem lambdaSquared_eq_zero_of_support (w : ℕ → ℝ) (y : ℝ)
    (hw : ∀ d : ℕ, ¬(d : ℝ) ^ 2 ≤ y → w d = 0) (d : ℕ) (hd : ¬(d : ℝ) ≤ y) :
    lambdaSquared w d = 0 := by
  unfold lambdaSquared
  apply Finset.sum_eq_zero
  intro d1 _
  apply Finset.sum_eq_zero
  intro d2 _
  split_ifs with h
  · rcases le_total d1 d2 with hle | hle
    · exact lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
    · rw [mul_comm]
      exact lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
        (h.trans (Nat.lcm_comm d1 d2)) hle
  · rfl
theorem selbergMuPlus_eq_zero (d : ℕ) (hd : ¬(d : ℝ) ≤ s.level) : selbergMuPlus s d = 0 :=
  lambdaSquared_eq_zero_of_support (selbergWeights s) s.level
    (fun _ h => selbergWeights_eq_zero s _ h) d hd
theorem cardDistinctFactors_eq_card_primeFactors (n : ℕ) : ω n = #n.primeFactors := by
  rw [ArithmeticFunction.cardDistinctFactors_apply]
  exact (List.card_toFinset _).symm
theorem card_lcm_fibre {n : ℕ} (hn : Squarefree n) {d1 : ℕ} (hd1 : d1 ∣ n) :
    #{d2 ∈ n.divisors | n = d1.lcm d2} = #d1.divisors := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have hc : d1 * (n / d1) = n := Nat.mul_div_cancel' hd1
  set c := n / d1 with hc_def
  have hd10 : d1 ≠ 0 := by
    intro h
    rw [h, zero_mul] at hc
    exact hn0 hc.symm
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, mul_zero] at hc
    exact hn0 hc.symm
  have hcop : d1.Coprime c := coprime_of_squarefree_mul (by rw [hc]; exact hn)
  have hcd2 : ∀ d2 ∈ {d2 ∈ n.divisors | n = d1.lcm d2}, c ∣ d2 := by
    intro d2 hd2
    rw [mem_filter, Nat.mem_divisors] at hd2
    have hn_dvd : n ∣ d1 * d2 := by
      rw [hd2.2]
      exact Nat.lcm_dvd (dvd_mul_right d1 d2) (dvd_mul_left d2 d1)
    rw [← hc] at hn_dvd
    exact (mul_dvd_mul_iff_left hd10).mp hn_dvd
  apply Finset.card_bij' (fun d2 _ => d2 / c) (fun a _ => a * c)
  ·
    intro d2 hd2
    have hcd := hcd2 d2 hd2
    rw [mem_filter, Nat.mem_divisors] at hd2
    have hd2n : d2 ∣ n := hd2.1.1
    rw [Nat.mem_divisors]
    refine ⟨?_, hd10⟩
    have : d2 / c * c ∣ d1 * c := by
      rw [Nat.div_mul_cancel hcd, hc]
      exact hd2n
    exact (mul_dvd_mul_iff_right hc0).mp this
  ·
    intro a ha
    rw [Nat.mem_divisors] at ha
    have hacn : a * c ∣ n := by
      rw [← hc]
      exact mul_dvd_mul_right ha.1 c
    rw [mem_filter, Nat.mem_divisors]
    refine ⟨⟨hacn, hn0⟩, ?_⟩
    apply Nat.dvd_antisymm
    · rw [← hc]
      apply hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left d1 (a * c))
      exact (dvd_mul_left c a).trans (Nat.dvd_lcm_right _ _)
    · exact Nat.lcm_dvd hd1 hacn
  ·
    intro d2 hd2
    exact Nat.div_mul_cancel (hcd2 d2 hd2)
  ·
    intro a _
    exact Nat.mul_div_cancel a (Nat.pos_of_ne_zero hc0)
theorem sum_sum_ite_lcm_eq {n : ℕ} (hn : Squarefree n) :
    (∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (1 : ℝ) else 0) =
      3 ^ ω n := by
  calc (∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (1 : ℝ) else 0)
      = ∑ d1 ∈ n.divisors, ((ArithmeticFunction.sigma 0 d1 : ℕ) : ℝ) := by
        refine sum_congr rfl fun d1 hd1 => ?_
        rw [Finset.sum_boole, card_lcm_fibre hn (dvd_of_mem_divisors hd1),
          ArithmeticFunction.sigma_zero_apply]
    _ = ∑ d1 ∈ n.divisors,
          ((ArithmeticFunction.sigma 0 : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) d1 := by
        exact sum_congr rfl fun d1 _ => by rw [ArithmeticFunction.natCoe_apply]
    _ = ∏ p ∈ n.primeFactors,
          (1 + ((ArithmeticFunction.sigma 0 : ArithmeticFunction ℕ) :
            ArithmeticFunction ℝ) p) :=
        (ArithmeticFunction.isMultiplicative_sigma.natCast.prodPrimeFactors_one_add_of_squarefree
          hn).symm
    _ = ∏ _p ∈ n.primeFactors, (3 : ℝ) := by
        refine prod_congr rfl fun p hp => ?_
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        rw [ArithmeticFunction.natCoe_apply,
          show ArithmeticFunction.sigma 0 p = 2 by
            rw [← pow_one p, ArithmeticFunction.sigma_zero_apply_prime_pow hp']]
        norm_num
    _ = 3 ^ ω n := by
        rw [prod_const, cardDistinctFactors_eq_card_primeFactors]
theorem selberg_bound_muPlus (n : ℕ) (hn : n ∈ divisors s.prodPrimes) :
    |selbergMuPlus s n| ≤ (3 : ℝ) ^ ω n := by
  calc |selbergMuPlus s n|
      = |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors,
          if n = d1.lcm d2 then selbergWeights s d1 * selbergWeights s d2 else 0| := rfl
    _ ≤ ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors,
          if n = d1.lcm d2 then selbergWeights s d1 * selbergWeights s d2 else 0| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors,
          |if n = d1.lcm d2 then selbergWeights s d1 * selbergWeights s d2 else 0| :=
        sum_le_sum fun d1 _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (1 : ℝ) else 0 := by
        refine sum_le_sum fun d1 _ => sum_le_sum fun d2 _ => ?_
        rw [apply_ite abs, abs_zero]
        split_ifs
        · rw [abs_mul]
          exact mul_le_one₀ (selberg_bound_weights s d1) (abs_nonneg _)
            (selberg_bound_weights s d2)
        · exact le_refl 0
    _ = (3 : ℝ) ^ ω n := sum_sum_ite_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn)
theorem selberg_bound_errSum :
    s.errSum (selbergMuPlus s) ≤
      ∑ d ∈ divisors s.prodPrimes,
        if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0 := by
  unfold errSum
  apply sum_le_sum
  intro d hd
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (selberg_bound_muPlus s d hd) (abs_nonneg _)
  · rw [selbergMuPlus_eq_zero s d h, abs_zero, zero_mul]
theorem selberg_bound :
    s.siftedSum ≤
      s.totalMass / selbergBoundingSum s +
        ∑ d ∈ divisors s.prodPrimes,
          if (d : ℝ) ≤ s.level then (3 : ℝ) ^ ω d * |s.rem d| else 0 := by
  calc s.siftedSum
      ≤ s.totalMass * s.mainSum (selbergMuPlus s) + s.errSum (selbergMuPlus s) :=
        siftedSum_le_mainSum_errSum_of_upperMoebius _ (upperMoebius_selbergMuPlus s)
    _ ≤ _ := by
        apply _root_.add_le_add
        · rw [mainSum_selbergMuPlus s, div_eq_mul_inv]
        · exact selberg_bound_errSum s
end
end Carmichael
end
section
namespace Carmichael
noncomputable section
open Finset Nat ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega
lemma geom_sum_range_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    ∑ k ∈ range n, x ^ k ≤ (1 - x)⁻¹ := by
  have hne : x ≠ 1 := ne_of_lt h1
  have hpos : 0 < 1 - x := by linarith
  rw [geom_sum_eq hne, show (x ^ n - 1) / (x - 1) = (1 - x ^ n) / (1 - x) by
    rw [div_eq_div_iff (by linarith) hpos.ne']; ring]
  rw [div_le_iff₀ hpos, inv_mul_cancel₀ hpos.ne']
  have := pow_nonneg h0 n
  linarith
lemma geom_sum_Icc_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    ∑ k ∈ Icc 1 n, x ^ k ≤ x * (1 - x)⁻¹ := by
  have hpos : (0 : ℝ) < 1 - x := by linarith
  have hins : range (n + 1) = insert 0 (Icc 1 n) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have h00 : (0 : ℕ) ∉ Icc 1 n := by simp
  have hb := geom_sum_range_le h0 h1 (n + 1)
  rw [hins, sum_insert h00, pow_zero] at hb
  have heq : x * (1 - x)⁻¹ = (1 - x)⁻¹ - 1 := by
    field_simp
    ring
  rw [heq]
  linarith
lemma comp_mult_map_prod {α : Type*} (f : ℕ → ℝ) (hf1 : f 1 = 1)
    (hfm : ∀ a b : ℕ, f (a * b) = f a * f b) (s : Finset α) (g : α → ℕ) :
    f (∏ i ∈ s, g i) = ∏ i ∈ s, f (g i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hf1
  | cons a s ha ih => rw [prod_cons, prod_cons, hfm, ih]
lemma sum_le_prod_sum_pow (Q : Finset ℕ) (K : Finset ℕ) (f : ℕ → ℝ)
    (hf0 : ∀ n : ℕ, 0 ≤ f n) (hf1 : f 1 = 1) (hfm : ∀ a b : ℕ, f (a * b) = f a * f b)
    (A : Finset ℕ) (hA0 : ∀ n ∈ A, n ≠ 0) (hAQ : ∀ n ∈ A, n.primeFactors ⊆ Q)
    (hAK : ∀ n ∈ A, ∀ p ∈ Q, n.factorization p ∈ K) :
    ∑ n ∈ A, f n ≤ ∏ p ∈ Q, ∑ k ∈ K, f (p ^ k) := by
  classical
  rw [Finset.prod_sum]
  have hrepr : ∀ n ∈ A, n = ∏ p ∈ Q, p ^ n.factorization p := by
    intro n hn
    have h1 : (n.factorization.prod fun p k => p ^ k) = n :=
      Nat.prod_factorization_pow_eq_self (hA0 n hn)
    rw [Finsupp.prod, Nat.support_factorization] at h1
    calc n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := h1.symm
      _ = ∏ p ∈ Q, p ^ n.factorization p := by
          apply Finset.prod_subset (hAQ n hn)
          intro p _ hp
          rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
          rw [hp, pow_zero]
  have hval : ∀ n ∈ A,
      f n = ∏ x ∈ Q.attach, f (x.1 ^ n.factorization x.1) := by
    intro n hn
    conv_lhs => rw [hrepr n hn]
    rw [comp_mult_map_prod f hf1 hfm,
      ← Finset.prod_attach Q (fun p => f (p ^ n.factorization p))]
  calc ∑ n ∈ A, f n
      = ∑ n ∈ A, ∏ x ∈ Q.attach,
          f (x.1 ^ (fun p (_ : p ∈ Q) => n.factorization p) x.1 x.2) :=
        sum_congr rfl fun n hn => hval n hn
    _ = ∑ e ∈ A.image (fun n => fun p (_ : p ∈ Q) => n.factorization p),
          ∏ x ∈ Q.attach, f (x.1 ^ e x.1 x.2) := by
        rw [Finset.sum_image]
        intro n₁ h₁ n₂ h₂ he
        apply Nat.eq_of_factorization_eq (hA0 _ h₁) (hA0 _ h₂)
        intro p
        by_cases hp : p ∈ Q
        · exact congrFun (congrFun he p) hp
        · have hz : ∀ n₀, n₀ ∈ A → n₀.factorization p = 0 := by
            intro n₀ h₀
            by_contra hc
            exact hp (hAQ _ h₀ (by
              rw [← Nat.support_factorization]
              exact Finsupp.mem_support_iff.mpr hc))
          rw [hz _ h₁, hz _ h₂]
    _ ≤ ∑ e ∈ Q.pi (fun _ => K), ∏ x ∈ Q.attach, f (x.1 ^ e x.1 x.2) := by
        apply sum_le_sum_of_subset_of_nonneg
        · rw [Finset.image_subset_iff]
          intro n hn
          rw [Finset.mem_pi]
          intro p hp
          exact hAK n hn p hp
        · intro e _ _
          exact Finset.prod_nonneg fun x _ => hf0 _
lemma prod_one_sub_inv_primeFactors {K : ℕ} (hK : K ≠ 0) :
    ∏ p ∈ K.primeFactors, (1 - (p : ℝ)⁻¹) = (Nat.totient K : ℝ) / K := by
  have hprime : ∀ p ∈ K.primeFactors, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  have hppos : ∀ p ∈ K.primeFactors, (0 : ℝ) < (p : ℝ) := by
    intro p hp
    exact_mod_cast (hprime p hp).pos
  have hsubcast : ((∏ p ∈ K.primeFactors, (p - 1) : ℕ) : ℝ)
      = ∏ p ∈ K.primeFactors, ((p : ℝ) - 1) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun p hp => by
      rw [Nat.cast_sub (hprime p hp).one_lt.le, Nat.cast_one]
  have hcast : (Nat.totient K : ℝ) * ∏ p ∈ K.primeFactors, (p : ℝ)
      = (K : ℝ) * ∏ p ∈ K.primeFactors, ((p : ℝ) - 1) := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.totient_mul_prod_primeFactors K)
    simp only [Nat.cast_mul] at h
    rw [hsubcast] at h
    rw [Nat.cast_prod] at h
    exact h
  have hprodpos : (0 : ℝ) < ∏ p ∈ K.primeFactors, (p : ℝ) :=
    Finset.prod_pos hppos
  have hstep : ∏ p ∈ K.primeFactors, (1 - (p : ℝ)⁻¹)
      = (∏ p ∈ K.primeFactors, ((p : ℝ) - 1)) / ∏ p ∈ K.primeFactors, (p : ℝ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h0 : (p : ℝ) ≠ 0 := (hppos p hp).ne'
    field_simp
  have hK0 : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hK
  rw [hstep, div_eq_div_iff hprodpos.ne' hK0.ne']
  linarith [hcast]
lemma card_Icc_filter_mod (t : ℕ) {d r : ℕ} (hd : 0 < d) (hr : r < d) :
    |(#((Icc 1 t).filter (fun n => n % d = r)) : ℝ) - t / d| ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  ·
    have hset : (Icc 1 t).filter (fun n => n % d = 0)
        = (Icc 1 (t / d)).image (· * d) := by
      ext n
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h3
        exact ⟨n / d, ⟨(Nat.one_le_div_iff hd).mpr (Nat.le_of_dvd (by omega) hdvd),
          Nat.div_le_div_right h2⟩, Nat.div_mul_cancel hdvd⟩
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, Nat.mul_mod_left q d⟩
        · have : 1 * 1 ≤ q * d := Nat.mul_le_mul hq1 hd
          omega
        · calc q * d ≤ t / d * d := Nat.mul_le_mul_right d hq2
            _ ≤ t := Nat.div_mul_le_self t d
    rw [hset, Finset.card_image_of_injective _
      (fun a b hab => Nat.eq_of_mul_eq_mul_right hd hab), Nat.card_Icc,
      Nat.add_sub_cancel]
    have key : (t : ℝ) = d * ((t / d : ℕ) : ℝ) + ((t % d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod t d).symm
    have hmod : ((t % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt t hd
    have hmod0 : (0 : ℝ) ≤ ((t % d : ℕ) : ℝ) := by positivity
    rw [abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add, div_le_iff₀ hdR]
      nlinarith
    · rw [sub_le_iff_le_add]
      have hcd : ((t / d : ℕ) : ℝ) ≤ (t : ℝ) / d := Nat.cast_div_le
      linarith
  · by_cases hrt : r ≤ t
    ·
      have hset : (Icc 1 t).filter (fun n => n % d = r)
          = (range ((t - r) / d + 1)).image (fun q => q * d + r) := by
        ext n
        simp only [mem_filter, mem_Icc, mem_image, mem_range]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨n / d, ?_, ?_⟩
          · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd]
            have := Nat.div_add_mod' n d
            omega
          · have := Nat.div_add_mod' n d
            omega
        · rintro ⟨q, hq, rfl⟩
          rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd] at hq
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      rw [hset, Finset.card_image_of_injective _
        (fun a b hab => Nat.eq_of_mul_eq_mul_right hd (by omega : a * d = b * d)),
        Finset.card_range]
      have key : ((t - r : ℕ) : ℝ)
          = d * (((t - r) / d : ℕ) : ℝ) + (((t - r) % d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod (t - r) d).symm
      have hsub : ((t - r : ℕ) : ℝ) = (t : ℝ) - r := Nat.cast_sub hrt
      have hmod : (((t - r) % d : ℕ) : ℝ) < d := by
        exact_mod_cast Nat.mod_lt _ hd
      have hmod0 : (0 : ℝ) ≤ (((t - r) % d : ℕ) : ℝ) := by positivity
      have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hrd : (r : ℝ) < d := by exact_mod_cast hr
      rw [hsub] at key
      rw [abs_le]
      constructor
      · rw [neg_le_sub_iff_le_add, div_le_iff₀ hdR]
        push_cast
        nlinarith
      · rw [sub_le_iff_le_add]
        push_cast
        have hQ : (((t - r) / d : ℕ) : ℝ) ≤ (t : ℝ) / d := by
          rw [le_div_iff₀ hdR]
          nlinarith
        linarith
    ·
      have hset : (Icc 1 t).filter (fun n => n % d = r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn
        rw [mem_Icc] at hn
        intro hc
        have h1 : n % d ≤ n := Nat.mod_le n d
        omega
      rw [hset]
      simp only [Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg]
      rw [abs_of_nonneg (by positivity), div_le_one hdR]
      exact_mod_cast (by omega : t ≤ d)
variable {m z t : ℕ}
def radd (j : ℕ) : ℕ := ∏ p ∈ j.primeFactors, p
lemma radd_dvd_self (j : ℕ) : radd j ∣ j := Nat.prod_primeFactors_dvd j
lemma primeFactors_radd (j : ℕ) : (radd j).primeFactors = j.primeFactors :=
  Nat.primeFactors_prod_primeFactors j
lemma factorization_prod_pow_apply (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (e : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ Q, p ^ e p).factorization q = if q ∈ Q then e q else 0 := by
  classical
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hQ p hp).ne_zero),
    Finset.sum_apply']
  have hstep : ∀ p ∈ Q, ((p ^ e p).factorization) q = if p = q then e p else 0 := by
    intro p hp
    rw [(hQ p hp).factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq' Q q e]
end
end Carmichael
end
section
namespace Carmichael
noncomputable section
open Finset Nat ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.omega
def smoothPartM (K n : ℕ) : ℕ := ∏ p ∈ K.primeFactors, p ^ n.factorization p
lemma smoothPartM_ne_zero (K n : ℕ) : smoothPartM K n ≠ 0 := by
  rw [smoothPartM]
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
lemma smoothPartM_dvd (K : ℕ) {n : ℕ} (hn : n ≠ 0) : smoothPartM K n ∣ n := by
  have hQ : ∀ p ∈ K.primeFactors, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  rw [← Nat.factorization_le_iff_dvd (smoothPartM_ne_zero K n) hn, Finsupp.le_def]
  intro q
  rw [smoothPartM, factorization_prod_pow_apply _ hQ]
  split_ifs
  · exact le_refl _
  · exact Nat.zero_le _
lemma smoothPartM_primeFactors_subset (K n : ℕ) :
    (smoothPartM K n).primeFactors ⊆ K.primeFactors := by
  intro q hq
  have h0 : (smoothPartM K n).factorization q ≠ 0 := by
    rw [← Nat.support_factorization] at hq
    exact Finsupp.mem_support_iff.mp hq
  rw [smoothPartM, factorization_prod_pow_apply _
    (fun p hp => Nat.prime_of_mem_primeFactors hp)] at h0
  by_contra hc
  rw [if_neg hc] at h0
  exact h0 rfl
lemma coprime_div_smoothPartM {K : ℕ} (hK : K ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    Nat.Coprime (n / smoothPartM K n) K := by
  have hQ : ∀ p ∈ K.primeFactors, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  have hdvd := smoothPartM_dvd K hn
  have hb0 : n / smoothPartM K n ≠ 0 := by
    have h1 : smoothPartM K n ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    have h2 := Nat.div_pos h1 (Nat.pos_of_ne_zero (smoothPartM_ne_zero K n))
    omega
  apply Nat.coprime_of_dvd
  intro k hk hkdvd hkK
  have hkQ : k ∈ K.primeFactors := Nat.mem_primeFactors.mpr ⟨hk, hkK, hK⟩
  have hfact : (n / smoothPartM K n).factorization k = 0 := by
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, smoothPartM,
      factorization_prod_pow_apply _ hQ, if_pos hkQ]
    omega
  have := hk.factorization_pos_of_dvd hb0 hkdvd
  omega
def coprimeSetM (K w : ℕ) : Finset ℕ :=
  (Icc 1 w).filter (fun i => Nat.Coprime i K)
lemma mem_coprimeSetM {K w i : ℕ} :
    i ∈ coprimeSetM K w ↔ (1 ≤ i ∧ i ≤ w) ∧ Nat.Coprime i K := by
  rw [coprimeSetM, mem_filter, mem_Icc]
lemma coprime_harmonic_geM {K : ℕ} (hK : K ≠ 0) {w : ℕ} (hw : 1 ≤ w) :
    (Nat.totient K : ℝ) / (K : ℝ) * Real.log w
      ≤ ∑ i ∈ coprimeSetM K w, (i : ℝ)⁻¹ := by
  classical
  set Q := K.primeFactors with hQdef
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  set A := (Icc 1 w).filter (fun a => a.primeFactors ⊆ Q) with hA
  set Lsum := ∑ i ∈ coprimeSetM K w, (i : ℝ)⁻¹ with hLsum
  have hLnonneg : 0 ≤ Lsum := Finset.sum_nonneg fun i _ => by positivity
  have hkey : ∑ n ∈ Icc 1 w, (n : ℝ)⁻¹ ≤ (∑ a ∈ A, (a : ℝ)⁻¹) * Lsum := by
    have hφmem : ∀ n ∈ Icc 1 w,
        (smoothPartM K n, n / smoothPartM K n) ∈ A ×ˢ coprimeSetM K w := by
      intro n hn
      obtain ⟨hn1, hnw⟩ := mem_Icc.mp hn
      have hn0 : n ≠ 0 := by omega
      have hdvd := smoothPartM_dvd K hn0
      rw [Finset.mem_product]
      constructor
      · rw [hA, mem_filter, mem_Icc]
        refine ⟨⟨Nat.pos_of_ne_zero (smoothPartM_ne_zero K n),
          le_trans (Nat.le_of_dvd (by omega) hdvd) hnw⟩,
          smoothPartM_primeFactors_subset K n⟩
      · rw [mem_coprimeSetM]
        have hbdvd : n / smoothPartM K n ∣ n := Nat.div_dvd_of_dvd hdvd
        have hb0 : n / smoothPartM K n ≠ 0 := by
          have h1 : smoothPartM K n ≤ n := Nat.le_of_dvd (by omega) hdvd
          have h2 := Nat.div_pos h1 (Nat.pos_of_ne_zero (smoothPartM_ne_zero K n))
          omega
        exact ⟨⟨Nat.pos_of_ne_zero hb0,
          le_trans (Nat.le_of_dvd (by omega) hbdvd) hnw⟩,
          coprime_div_smoothPartM hK hn0⟩
    have hinj : ∀ n₁ ∈ Icc 1 w, ∀ n₂ ∈ Icc 1 w,
        (smoothPartM K n₁, n₁ / smoothPartM K n₁)
          = (smoothPartM K n₂, n₂ / smoothPartM K n₂) → n₁ = n₂ := by
      intro n₁ h₁ n₂ h₂ he
      have hn₁ : n₁ ≠ 0 := by have := (mem_Icc.mp h₁).1; omega
      have hn₂ : n₂ ≠ 0 := by have := (mem_Icc.mp h₂).1; omega
      have e1 : smoothPartM K n₁ = smoothPartM K n₂ := congrArg Prod.fst he
      have e2 : n₁ / smoothPartM K n₁ = n₂ / smoothPartM K n₂ := congrArg Prod.snd he
      calc n₁ = smoothPartM K n₁ * (n₁ / smoothPartM K n₁) :=
            (Nat.mul_div_cancel' (smoothPartM_dvd K hn₁)).symm
        _ = smoothPartM K n₂ * (n₂ / smoothPartM K n₂) := by rw [e2, e1]
        _ = n₂ := Nat.mul_div_cancel' (smoothPartM_dvd K hn₂)
    calc ∑ n ∈ Icc 1 w, (n : ℝ)⁻¹
        = ∑ n ∈ Icc 1 w, ((smoothPartM K n : ℕ) : ℝ)⁻¹
            * ((n / smoothPartM K n : ℕ) : ℝ)⁻¹ := by
          refine sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
          rw [← mul_inv, ← Nat.cast_mul,
            Nat.mul_div_cancel' (smoothPartM_dvd K hn0)]
      _ = ∑ q ∈ (Icc 1 w).image (fun n => (smoothPartM K n, n / smoothPartM K n)),
            ((q.1 : ℕ) : ℝ)⁻¹ * ((q.2 : ℕ) : ℝ)⁻¹ := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ q ∈ A ×ˢ coprimeSetM K w, ((q.1 : ℕ) : ℝ)⁻¹ * ((q.2 : ℕ) : ℝ)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg
          · rw [Finset.image_subset_iff]
            exact hφmem
          · intro q _ _
            positivity
      _ = (∑ a ∈ A, (a : ℝ)⁻¹) * Lsum := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_product' _ _ (fun i j : ℕ => ((i : ℕ) : ℝ)⁻¹ * ((j : ℕ) : ℝ)⁻¹)
  have hAle : ∑ a ∈ A, (a : ℝ)⁻¹ ≤ ∏ p ∈ Q, (1 - (p : ℝ)⁻¹)⁻¹ := by
    refine le_trans (sum_le_prod_sum_pow Q (range (w + 1))
      (fun n : ℕ => (n : ℝ)⁻¹) (fun n => by positivity) (by simp)
      (fun a b => by push_cast; rw [mul_inv]) A ?_ ?_ ?_) ?_
    · intro a ha
      have := (mem_Icc.mp (mem_filter.mp ha).1).1
      omega
    · intro a ha
      exact (mem_filter.mp ha).2
    · intro a ha p _
      have ha0 : a ≠ 0 := by
        have := (mem_Icc.mp (mem_filter.mp ha).1).1
        omega
      have haw := (mem_Icc.mp (mem_filter.mp ha).1).2
      rw [mem_range]
      have := Nat.factorization_lt p ha0
      omega
    · apply Finset.prod_le_prod
      · intro p _
        exact Finset.sum_nonneg fun k _ => by positivity
      · intro p hp
        have hp2 : 2 ≤ p := (hQp p hp).two_le
        have hp0 : (0 : ℝ) < (p : ℝ) := by
          have : 0 < p := by omega
          exact_mod_cast this
        have hx1 : ((p : ℝ))⁻¹ < 1 := by
          rw [inv_lt_one₀ hp0]
          exact_mod_cast (by omega : 1 < p)
        calc ∑ k ∈ range (w + 1), (((p ^ k : ℕ) : ℝ))⁻¹
            = ∑ k ∈ range (w + 1), ((p : ℝ)⁻¹) ^ k := by
              refine sum_congr rfl fun k _ => ?_
              rw [Nat.cast_pow, inv_pow]
          _ ≤ (1 - (p : ℝ)⁻¹)⁻¹ := geom_sum_range_le (by positivity) hx1 _
  have hprod : ∏ p ∈ Q, (1 - (p : ℝ)⁻¹)⁻¹
      = ((Nat.totient K : ℝ) / (K : ℝ))⁻¹ := by
    rw [Finset.prod_inv_distrib, prod_one_sub_inv_primeFactors hK]
  have hHw : Real.log w ≤ ∑ n ∈ Icc 1 w, (n : ℝ)⁻¹ := by
    have h1 : ∑ n ∈ Icc 1 w, (n : ℝ)⁻¹ = ((harmonic w : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    rw [h1]
    have h2 := log_le_harmonic_floor (w : ℝ) (by positivity)
    rwa [Nat.floor_natCast] at h2
  have hφpos : (0 : ℝ) < (Nat.totient K : ℝ) / (K : ℝ) := by
    have h1 : 0 < Nat.totient K := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hK)
    have h2 : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK
    have h3 : (0 : ℝ) < (Nat.totient K : ℝ) := by exact_mod_cast h1
    positivity
  have hHL : ∑ n ∈ Icc 1 w, (n : ℝ)⁻¹
      ≤ ((Nat.totient K : ℝ) / (K : ℝ))⁻¹ * Lsum := by
    calc ∑ n ∈ Icc 1 w, (n : ℝ)⁻¹ ≤ (∑ a ∈ A, (a : ℝ)⁻¹) * Lsum := hkey
      _ ≤ ((Nat.totient K : ℝ) / (K : ℝ))⁻¹ * Lsum :=
          mul_le_mul_of_nonneg_right (hAle.trans_eq hprod) hLnonneg
  calc (Nat.totient K : ℝ) / (K : ℝ) * Real.log w
      ≤ (Nat.totient K : ℝ) / (K : ℝ)
          * (((Nat.totient K : ℝ) / (K : ℝ))⁻¹ * Lsum) :=
        mul_le_mul_of_nonneg_left (le_trans hHw hHL) hφpos.le
    _ = Lsum := by
        rw [← mul_assoc, mul_inv_cancel₀ hφpos.ne', one_mul]
lemma three_pow_omega_eq_card {d : ℕ} (hd : Squarefree d) :
    ((#((d.divisors ×ˢ d.divisors).filter
        (fun q : ℕ × ℕ => d = q.1.lcm q.2)) : ℕ) : ℝ) = (3 : ℝ) ^ ω d := by
  classical
  rw [← Finset.sum_boole, Finset.sum_product' d.divisors d.divisors
    (fun d1 d2 : ℕ => if d = d1.lcm d2 then (1 : ℝ) else 0)]
  exact sum_sum_ite_lcm_eq hd
set_option maxHeartbeats 1000000 in
lemma sum_three_pow_omega_le {P : ℕ} (hP : Squarefree P) (D : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ P.divisors.filter (fun d => d ≤ D), (3 : ℝ) ^ ω d
      ≤ (D : ℝ) * (1 + Real.log D) ^ 2 := by
  classical
  have hcard : ∑ d ∈ P.divisors.filter (fun d => d ≤ D), (3 : ℝ) ^ ω d
      = (((P.divisors.filter (fun d => d ≤ D)).sigma
          (fun d => (d.divisors ×ˢ d.divisors).filter
            (fun q : ℕ × ℕ => d = q.1.lcm q.2))).card : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    exact (three_pow_omega_eq_card
      (hP.squarefree_of_dvd (dvd_of_mem_divisors (mem_filter.mp hd).1))).symm
  rw [hcard]
  have hinj : ((P.divisors.filter (fun d => d ≤ D)).sigma
      (fun d => (d.divisors ×ˢ d.divisors).filter
        (fun q : ℕ × ℕ => d = q.1.lcm q.2))).card
      ≤ (((Icc 1 D) ×ˢ (Icc 1 D)).sigma
          (fun ab : ℕ × ℕ => Icc 1 (D / (ab.1 * ab.2)))).card := by
    apply Finset.card_le_card_of_injOn
      (fun x : (_ : ℕ) × ℕ × ℕ =>
        (⟨(x.2.1 / x.2.1.gcd x.2.2, x.2.2 / x.2.1.gcd x.2.2),
          x.2.1.gcd x.2.2⟩ : (_ : ℕ × ℕ) × ℕ))
    ·
      rintro ⟨d, d1, d2⟩ hx
      rw [Finset.mem_coe, Finset.mem_sigma] at hx
      obtain ⟨hdF, hq⟩ := hx
      rw [mem_filter] at hdF
      obtain ⟨hdmem, hdD⟩ := hdF
      rw [mem_filter, Finset.mem_product] at hq
      obtain ⟨⟨hq1, hq2⟩, hlcm⟩ := hq
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hdmem
      have hd1pos : 0 < d1 := Nat.pos_of_mem_divisors hq1
      have hd2pos : 0 < d2 := Nat.pos_of_mem_divisors hq2
      have hg0 : 0 < d1.gcd d2 := Nat.gcd_pos_of_pos_left d2 hd1pos
      have hga : d1.gcd d2 * (d1 / d1.gcd d2) = d1 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hgb : d1.gcd d2 * (d2 / d1.gcd d2) = d2 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hkey : d1 / d1.gcd d2 * (d2 / d1.gcd d2) * d1.gcd d2 = d := by
        apply Nat.eq_of_mul_eq_mul_left hg0
        calc d1.gcd d2 * (d1 / d1.gcd d2 * (d2 / d1.gcd d2) * d1.gcd d2)
            = (d1.gcd d2 * (d1 / d1.gcd d2)) * (d1.gcd d2 * (d2 / d1.gcd d2)) := by
              ring
          _ = d1 * d2 := by rw [hga, hgb]
          _ = d1.gcd d2 * d1.lcm d2 := (Nat.gcd_mul_lcm d1 d2).symm
          _ = d1.gcd d2 * d := by rw [← hlcm]
      have hapos : 0 < d1 / d1.gcd d2 :=
        Nat.div_pos (Nat.le_of_dvd hd1pos (Nat.gcd_dvd_left _ _)) hg0
      have hbpos : 0 < d2 / d1.gcd d2 :=
        Nat.div_pos (Nat.le_of_dvd hd2pos (Nat.gcd_dvd_right _ _)) hg0
      have haD : d1 / d1.gcd d2 ≤ D := by
        calc d1 / d1.gcd d2 ≤ d1 := Nat.div_le_self _ _
          _ ≤ d := Nat.le_of_dvd hd0 (dvd_of_mem_divisors hq1)
          _ ≤ D := hdD
      have hbD : d2 / d1.gcd d2 ≤ D := by
        calc d2 / d1.gcd d2 ≤ d2 := Nat.div_le_self _ _
          _ ≤ d := Nat.le_of_dvd hd0 (dvd_of_mem_divisors hq2)
          _ ≤ D := hdD
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product]
      refine ⟨⟨mem_Icc.mpr ⟨hapos, haD⟩, mem_Icc.mpr ⟨hbpos, hbD⟩⟩, ?_⟩
      rw [mem_Icc]
      refine ⟨hg0, ?_⟩
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos hapos hbpos)]
      calc d1.gcd d2 * (d1 / d1.gcd d2 * (d2 / d1.gcd d2))
          = d1 / d1.gcd d2 * (d2 / d1.gcd d2) * d1.gcd d2 := by ring
        _ = d := hkey
        _ ≤ D := hdD
    ·
      rintro ⟨d, d1, d2⟩ hx ⟨e, e1, e2⟩ hy hxy
      rw [Finset.mem_coe, Finset.mem_sigma] at hx hy
      obtain ⟨-, hqx⟩ := hx
      obtain ⟨-, hqy⟩ := hy
      rw [mem_filter] at hqx hqy
      have hlcmx : d = d1.lcm d2 := hqx.2
      have hlcmy : e = e1.lcm e2 := hqy.2
      simp only [Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq] at hxy
      obtain ⟨⟨ha, hb⟩, hg⟩ := hxy
      have hgax : d1.gcd d2 * (d1 / d1.gcd d2) = d1 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hgbx : d1.gcd d2 * (d2 / d1.gcd d2) = d2 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hgay : e1.gcd e2 * (e1 / e1.gcd e2) = e1 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hgby : e1.gcd e2 * (e2 / e1.gcd e2) = e2 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have h1 : d1 = e1 := by rw [← hgax, ha, hg, hgay]
      have h2 : d2 = e2 := by rw [← hgbx, hb, hg, hgby]
      subst h1
      subst h2
      have h3 : d = e := by rw [hlcmx, hlcmy]
      subst h3
      rfl
  have htarget : (((((Icc 1 D) ×ˢ (Icc 1 D)).sigma
      (fun ab : ℕ × ℕ => Icc 1 (D / (ab.1 * ab.2)))).card : ℕ) : ℝ)
      ≤ (D : ℝ) * (∑ a ∈ Icc 1 D, (a : ℝ)⁻¹) ^ 2 := by
    rw [Finset.card_sigma, Nat.cast_sum]
    have hstep : ∀ ab ∈ (Icc 1 D) ×ˢ (Icc 1 D),
        ((#(Icc 1 (D / (ab.1 * ab.2))) : ℕ) : ℝ)
          ≤ (D : ℝ) * ((ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹) := by
      intro ab hab
      rw [Finset.mem_product, mem_Icc, mem_Icc] at hab
      have ha1 : 1 ≤ ab.1 := hab.1.1
      have hb1 : 1 ≤ ab.2 := hab.2.1
      have h1 : (0 : ℝ) < (ab.1 : ℝ) := by exact_mod_cast (by omega : 0 < ab.1)
      have h2 : (0 : ℝ) < (ab.2 : ℝ) := by exact_mod_cast (by omega : 0 < ab.2)
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      calc ((D / (ab.1 * ab.2) : ℕ) : ℝ)
          ≤ (D : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) := Nat.cast_div_le
        _ = (D : ℝ) * ((ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹) := by
            push_cast
            rw [div_eq_mul_inv, mul_inv]
    calc ∑ ab ∈ (Icc 1 D) ×ˢ (Icc 1 D), ((#(Icc 1 (D / (ab.1 * ab.2))) : ℕ) : ℝ)
        ≤ ∑ ab ∈ (Icc 1 D) ×ˢ (Icc 1 D), (D : ℝ) * ((ab.1 : ℝ)⁻¹ * (ab.2 : ℝ)⁻¹) :=
          Finset.sum_le_sum hstep
      _ = (D : ℝ) * (∑ a ∈ Icc 1 D, (a : ℝ)⁻¹) ^ 2 := by
          rw [← Finset.mul_sum, sq, Finset.sum_mul_sum]
          congr 1
          exact Finset.sum_product' _ _ (fun i j : ℕ => (i : ℝ)⁻¹ * (j : ℝ)⁻¹)
  have hH : ∑ a ∈ Icc 1 D, (a : ℝ)⁻¹ ≤ 1 + Real.log D := by
    have h1 : ∑ a ∈ Icc 1 D, (a : ℝ)⁻¹ = ((harmonic D : ℚ) : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    rw [h1]
    exact_mod_cast harmonic_le_one_add_log D
  have hHnonneg : 0 ≤ ∑ a ∈ Icc 1 D, (a : ℝ)⁻¹ :=
    Finset.sum_nonneg fun a _ => by positivity
  calc (((P.divisors.filter (fun d => d ≤ D)).sigma
      (fun d => (d.divisors ×ˢ d.divisors).filter
        (fun q : ℕ × ℕ => d = q.1.lcm q.2))).card : ℝ)
      ≤ ((((Icc 1 D) ×ˢ (Icc 1 D)).sigma
          (fun ab : ℕ × ℕ => Icc 1 (D / (ab.1 * ab.2)))).card : ℝ) := by
        exact_mod_cast hinj
    _ ≤ (D : ℝ) * (∑ a ∈ Icc 1 D, (a : ℝ)⁻¹) ^ 2 := htarget
    _ ≤ (D : ℝ) * (1 + Real.log D) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ hHnonneg hH 2
def progPrimeSet (m z : ℕ) : Finset ℕ :=
  (range (z + 1)).filter (fun p => p.Prime ∧ ¬p ∣ m)
def progProdPrimes (m z : ℕ) : ℕ := ∏ p ∈ progPrimeSet m z, p
lemma mem_progPrimeSet {m z p : ℕ} :
    p ∈ progPrimeSet m z ↔ p ≤ z ∧ p.Prime ∧ ¬p ∣ m := by
  rw [progPrimeSet, mem_filter, mem_range, Nat.lt_succ_iff]
lemma progPrimeSet_prime {m z p : ℕ} (hp : p ∈ progPrimeSet m z) : p.Prime :=
  (mem_progPrimeSet.mp hp).2.1
lemma progProdPrimes_squarefree (m z : ℕ) : Squarefree (progProdPrimes m z) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => ?_) fun p hp => (progPrimeSet_prime hp).squarefree
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (progPrimeSet_prime hp) (progPrimeSet_prime hq)).mpr hpq
lemma mem_progPrimeSet_of_dvd {m z p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ progProdPrimes m z) : p ∈ progPrimeSet m z := by
  rw [progProdPrimes] at hdvd
  obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
  rwa [Nat.prime_dvd_prime_iff_eq hp (progPrimeSet_prime hq) |>.mp hpq]
def progSieve (m z y : ℕ) (hz : 1 ≤ z) : SelbergSieve where
  support := (Icc 1 y).filter (fun n => n % m = 1 % m)
  prodPrimes := progProdPrimes m z
  prodPrimes_squarefree := progProdPrimes_squarefree m z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (y : ℝ) / m
  nu := ArithmeticFunction.prodPrimeFactors (fun p => (p : ℝ)⁻¹)
  nu_mult := by arith_mult
  nu_pos_of_prime := by
    intro p hp _
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      Finset.prod_singleton]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  nu_lt_one_of_prime := by
    intro p hp _
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      Finset.prod_singleton]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    rw [inv_lt_one₀ (by linarith)]
    exact hp1
  level := ((z : ℕ) : ℝ) ^ 2
  one_le_level := by
    have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    nlinarith
variable {m z y : ℕ}
@[simp] lemma progSieve_level (hz : 1 ≤ z) :
    (progSieve m z y hz).level = ((z : ℕ) : ℝ) ^ 2 := rfl
@[simp] lemma progSieve_totalMass (hz : 1 ≤ z) :
    (progSieve m z y hz).totalMass = (y : ℝ) / m := rfl
lemma progSieve_nu_apply_prime (hz : 1 ≤ z) {p : ℕ} (hp : p.Prime) :
    (progSieve m z y hz).nu p = (p : ℝ)⁻¹ := by
  show (ArithmeticFunction.prodPrimeFactors (fun p => (p : ℝ)⁻¹)) p = (p : ℝ)⁻¹
  rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
    Finset.prod_singleton]
lemma progSieve_nu_eq (hz : 1 ≤ z) {d : ℕ} (hd : d ∣ progProdPrimes m z) :
    (progSieve m z y hz).nu d = ((d : ℕ) : ℝ)⁻¹ := by
  have hsq : Squarefree d := (progProdPrimes_squarefree m z).squarefree_of_dvd hd
  have h1 : ∏ p ∈ d.primeFactors, (progSieve m z y hz).nu p
      = (progSieve m z y hz).nu d :=
    prod_primeFactors_nu (s := (progSieve m z y hz).toBoundingSieve) hd
  rw [← h1]
  have h2 : ∀ p ∈ d.primeFactors, (progSieve m z y hz).nu p = (p : ℝ)⁻¹ := by
    intro p hp
    exact progSieve_nu_apply_prime hz (Nat.prime_of_mem_primeFactors hp)
  rw [Finset.prod_congr rfl h2, Finset.prod_inv_distrib, ← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hsq]
lemma progSieve_multSum (hz : 1 ≤ z) (d : ℕ) :
    (progSieve m z y hz).multSum d
      = (#((Icc 1 y).filter (fun n => n % m = 1 % m ∧ d ∣ n)) : ℝ) := by
  classical
  show (∑ n ∈ (Icc 1 y).filter (fun n => n % m = 1 % m),
      if d ∣ n then (1 : ℝ) else 0) = _
  rw [Finset.sum_boole, Finset.filter_filter]
lemma progSieve_siftedSum (hz : 1 ≤ z) :
    (progSieve m z y hz).siftedSum
      = ∑ n ∈ (Icc 1 y).filter (fun n => n % m = 1 % m),
          if Nat.Coprime (progProdPrimes m z) n then (1 : ℝ) else 0 := rfl
lemma progSieve_abs_rem_le (hm2 : 2 ≤ m) (hz : 1 ≤ z) {d : ℕ}
    (hd : d ∣ progProdPrimes m z) :
    |(progSieve m z y hz).rem d| ≤ 1 := by
  classical
  have hsq : Squarefree d := (progProdPrimes_squarefree m z).squarefree_of_dvd hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
  have hm0 : 0 < m := by omega
  have hcop : Nat.Coprime d m := by
    apply Nat.coprime_of_dvd
    intro k hk hkd hkm
    have hkP : k ∣ progProdPrimes m z := hkd.trans hd
    exact (mem_progPrimeSet.mp (mem_progPrimeSet_of_dvd hk hkP)).2.2 hkm
  obtain ⟨x, hx0, hx1⟩ := Nat.chineseRemainder hcop 0 1
  have hdm0 : 0 < d * m := Nat.mul_pos hd0 hm0
  set r := x % (d * m) with hr
  have hrlt : r < d * m := Nat.mod_lt x hdm0
  have hiff : ∀ n : ℕ, ((n % m = 1 % m) ∧ d ∣ n) ↔ n % (d * m) = r := by
    intro n
    have h1 : (n % (d * m) = r) ↔ n ≡ x [MOD d * m] := by
      rw [hr]
      exact Iff.rfl
    rw [h1, ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    constructor
    · rintro ⟨hclass, hdvd⟩
      exact ⟨(Nat.modEq_zero_iff_dvd.mpr hdvd).trans hx0.symm,
        (show n ≡ 1 [MOD m] from hclass).trans hx1.symm⟩
    · rintro ⟨hnd, hnm⟩
      exact ⟨(hnm.trans hx1 : n ≡ 1 [MOD m]),
        Nat.modEq_zero_iff_dvd.mp (hnd.trans hx0)⟩
  have hcount : (progSieve m z y hz).multSum d
      = (#((Icc 1 y).filter (fun n => n % (d * m) = r)) : ℝ) := by
    rw [progSieve_multSum hz d]
    have hseteq : (Icc 1 y).filter (fun n => n % m = 1 % m ∧ d ∣ n)
        = (Icc 1 y).filter (fun n => n % (d * m) = r) := by
      ext n
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ => hiff n
    rw [hseteq]
  have hnu : (progSieve m z y hz).nu d = ((d : ℕ) : ℝ)⁻¹ := progSieve_nu_eq hz hd
  have hrem : (progSieve m z y hz).rem d
      = (#((Icc 1 y).filter (fun n => n % (d * m) = r)) : ℝ)
          - (y : ℝ) / ((d * m : ℕ) : ℝ) := by
    rw [rem, hcount, hnu, progSieve_totalMass]
    congr 1
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
    push_cast
    field_simp
  rw [hrem]
  exact card_Icc_filter_mod y hdm0 hrlt
lemma prog_count_le_siftedSum_add (hz : 1 ≤ z) :
    ((#((range (y + 1)).filter (fun p => p.Prime ∧ p % m = 1 % m))) : ℝ)
      ≤ (progSieve m z y hz).siftedSum + z := by
  classical
  set T := (range (y + 1)).filter (fun p => p.Prime ∧ p % m = 1 % m) with hT
  set T' := T.filter (fun q => z < q) with hT'
  have hsplit : T ⊆ T' ∪ Icc 1 z := by
    intro q hq
    rcases le_or_gt q z with h | h
    · refine mem_union_right _ (mem_Icc.mpr ⟨?_, h⟩)
      have := (mem_filter.mp hq).2.1.two_le
      omega
    · exact mem_union_left _ (mem_filter.mpr ⟨hq, h⟩)
  have hcard : #T ≤ #T' + z := by
    calc #T ≤ #(T' ∪ Icc 1 z) := Finset.card_le_card hsplit
      _ ≤ #T' + #(Icc 1 z) := Finset.card_union_le _ _
      _ = #T' + z := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hsurvive : (#T' : ℝ) ≤ (progSieve m z y hz).siftedSum := by
    rw [progSieve_siftedSum hz]
    have hone : ∀ q ∈ T',
        (if Nat.Coprime (progProdPrimes m z) q then (1 : ℝ) else 0) = 1 := by
      intro q hq
      rw [hT', mem_filter, hT, mem_filter] at hq
      obtain ⟨⟨hqr, hqp, hqm⟩, hqz⟩ := hq
      rw [if_pos]
      apply Nat.coprime_of_dvd
      intro k hk hkP hkq
      have hkz : k ≤ z := (mem_progPrimeSet.mp (mem_progPrimeSet_of_dvd hk hkP)).1
      have : k = q := (Nat.prime_dvd_prime_iff_eq hk hqp).mp hkq
      omega
    have hTsub : T' ⊆ (Icc 1 y).filter (fun n => n % m = 1 % m) := by
      intro q hq
      rw [hT', mem_filter, hT, mem_filter, mem_range] at hq
      obtain ⟨⟨hqr, hqp, hqm⟩, -⟩ := hq
      rw [mem_filter, mem_Icc]
      exact ⟨⟨hqp.pos, by omega⟩, hqm⟩
    calc (#T' : ℝ) = ∑ n ∈ T', (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ n ∈ T', if Nat.Coprime (progProdPrimes m z) n then (1 : ℝ) else 0 :=
          (Finset.sum_congr rfl hone).symm
      _ ≤ ∑ n ∈ (Icc 1 y).filter (fun n => n % m = 1 % m),
            if Nat.Coprime (progProdPrimes m z) n then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hTsub
          intro q _ _
          positivity
  have hcast : (#T : ℝ) ≤ (#T' : ℝ) + z := by exact_mod_cast hcard
  linarith
lemma progSieve_errSum_le (hm2 : 2 ≤ m) (hz : 1 ≤ z) :
    (∑ d ∈ divisors (progSieve m z y hz).prodPrimes,
      if (d : ℝ) ≤ (progSieve m z y hz).level then
        (3 : ℝ) ^ ω d * |(progSieve m z y hz).rem d| else 0)
      ≤ ((z ^ 2 : ℕ) : ℝ) * (1 + Real.log ((z ^ 2 : ℕ) : ℝ)) ^ 2 := by
  classical
  rw [show (progSieve m z y hz).prodPrimes = progProdPrimes m z from rfl]
  have hstep : ∀ d ∈ divisors (progProdPrimes m z),
      (if (d : ℝ) ≤ (progSieve m z y hz).level then
        (3 : ℝ) ^ ω d * |(progSieve m z y hz).rem d| else 0)
        ≤ (if d ≤ z ^ 2 then (3 : ℝ) ^ ω d else 0) := by
    intro d hd
    obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp hd
    by_cases h : (d : ℝ) ≤ (progSieve m z y hz).level
    · have hd2 : d ≤ z ^ 2 := by
        have h' : (d : ℝ) ≤ ((z ^ 2 : ℕ) : ℝ) := by
          push_cast
          exact h
        exact_mod_cast h'
      rw [if_pos h, if_pos hd2]
      calc (3 : ℝ) ^ ω d * |(progSieve m z y hz).rem d|
          ≤ (3 : ℝ) ^ ω d * 1 :=
            mul_le_mul_of_nonneg_left (progSieve_abs_rem_le hm2 hz hdvd)
              (by positivity)
        _ = (3 : ℝ) ^ ω d := mul_one _
    · rw [if_neg h]
      split_ifs
      · positivity
      · exact le_refl 0
  calc (∑ d ∈ divisors (progProdPrimes m z),
      if (d : ℝ) ≤ (progSieve m z y hz).level then
        (3 : ℝ) ^ ω d * |(progSieve m z y hz).rem d| else 0)
      ≤ ∑ d ∈ divisors (progProdPrimes m z),
          if d ≤ z ^ 2 then (3 : ℝ) ^ ω d else 0 := Finset.sum_le_sum hstep
    _ = ∑ d ∈ (divisors (progProdPrimes m z)).filter (fun d => d ≤ z ^ 2),
          (3 : ℝ) ^ ω d := (Finset.sum_filter _ _).symm
    _ ≤ ((z ^ 2 : ℕ) : ℝ) * (1 + Real.log ((z ^ 2 : ℕ) : ℝ)) ^ 2 :=
        sum_three_pow_omega_le (progProdPrimes_squarefree m z) (z ^ 2)
          (Nat.one_le_pow _ _ (by omega))
lemma prog_primeFactors_subset {w j : ℕ} (hw : w ≤ z) (hj : j ∈ coprimeSetM m w) :
    j.primeFactors ⊆ progPrimeSet m z := by
  intro p hp
  obtain ⟨⟨hj1, hjw⟩, hcop⟩ := mem_coprimeSetM.mp hj
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpj := Nat.dvd_of_mem_primeFactors hp
  rw [mem_progPrimeSet]
  refine ⟨le_trans (le_trans (Nat.le_of_dvd (by omega) hpj) hjw) hw, hpp, ?_⟩
  intro hdvd
  have hgcd : p ∣ Nat.gcd j m := Nat.dvd_gcd hpj hdvd
  rw [Nat.Coprime] at hcop
  rw [hcop] at hgcd
  exact hpp.ne_one (Nat.dvd_one.mp hgcd)
lemma prog_fiber_sum_le (hz : 1 ≤ z) {l : ℕ} (hl : l ∣ progProdPrimes m z) :
    ∑ j ∈ (coprimeSetM m z).filter (fun j => radd j = l), (j : ℝ)⁻¹
      ≤ (progSieve m z y hz).selbergTerms l := by
  have hlp : ∀ p ∈ l.primeFactors, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors hp
  have h1 : ∑ j ∈ (coprimeSetM m z).filter (fun j => radd j = l), (j : ℝ)⁻¹
      ≤ ∏ p ∈ l.primeFactors, ∑ k ∈ Icc 1 z, ((p ^ k : ℕ) : ℝ)⁻¹ := by
    refine sum_le_prod_sum_pow l.primeFactors (Icc 1 z) (fun n : ℕ => (n : ℝ)⁻¹)
      (fun n => by positivity) (by simp) (fun a b => by push_cast; rw [mul_inv])
      ((coprimeSetM m z).filter (fun j => radd j = l)) ?_ ?_ ?_
    · intro j hj
      have := (mem_coprimeSetM.mp (mem_filter.mp hj).1).1.1
      omega
    · intro j hj
      obtain ⟨-, hrad⟩ := mem_filter.mp hj
      rw [← hrad, primeFactors_radd]
    · intro j hj p hp
      obtain ⟨hjJ, hrad⟩ := mem_filter.mp hj
      obtain ⟨⟨hj1, hjz⟩, -⟩ := mem_coprimeSetM.mp hjJ
      rw [← hrad, primeFactors_radd] at hp
      rw [mem_Icc]
      constructor
      · exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
          (by omega) (Nat.dvd_of_mem_primeFactors hp)
      · have := Nat.factorization_lt p (show j ≠ 0 by omega)
        omega
  have h2 : ∏ p ∈ l.primeFactors, ∑ k ∈ Icc 1 z, ((p ^ k : ℕ) : ℝ)⁻¹
      ≤ ∏ p ∈ l.primeFactors, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ := by
    apply Finset.prod_le_prod
    · intro p _
      exact Finset.sum_nonneg fun k _ => by positivity
    · intro p hp
      have hp2 : 2 ≤ p := (hlp p hp).two_le
      have hp0 : (0 : ℝ) < (p : ℝ) := by
        have : 0 < p := by omega
        exact_mod_cast this
      have hx1 : ((p : ℝ))⁻¹ < 1 := by
        rw [inv_lt_one₀ hp0]
        exact_mod_cast (by omega : 1 < p)
      calc ∑ k ∈ Icc 1 z, ((p ^ k : ℕ) : ℝ)⁻¹
          = ∑ k ∈ Icc 1 z, ((p : ℝ)⁻¹) ^ k := by
            refine sum_congr rfl fun k _ => ?_
            rw [Nat.cast_pow, inv_pow]
        _ ≤ (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ := geom_sum_Icc_le (by positivity) hx1 z
  have h3 : (progSieve m z y hz).selbergTerms l
      = ∏ p ∈ l.primeFactors, (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [selbergTerms_apply,
      ← prod_primeFactors_nu (s := (progSieve m z y hz).toBoundingSieve) hl,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [progSieve_nu_apply_prime hz (hlp p hp)]
  rw [h3]
  exact le_trans h1 h2
lemma prog_sum_inv_le_boundingSum (hz : 1 ≤ z) :
    ∑ j ∈ coprimeSetM m z, (j : ℝ)⁻¹
      ≤ selbergBoundingSum (progSieve m z y hz) := by
  have hP0 : progProdPrimes m z ≠ 0 := (progProdPrimes_squarefree m z).ne_zero
  have hmaps : ∀ j ∈ coprimeSetM m z, radd j ∈ divisors (progProdPrimes m z) := by
    intro j hj
    rw [Nat.mem_divisors]
    exact ⟨Finset.prod_dvd_prod_of_subset _ _ _
      (prog_primeFactors_subset le_rfl hj), hP0⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun j : ℕ => (j : ℝ)⁻¹)]
  apply Finset.sum_le_sum
  intro l hl
  obtain ⟨hldvd, -⟩ := Nat.mem_divisors.mp hl
  by_cases hcond : ((l : ℕ) : ℝ) ^ 2 ≤ (progSieve m z y hz).level
  · rw [if_pos hcond]
    exact prog_fiber_sum_le hz hldvd
  · rw [if_neg hcond]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro j hj
    exfalso
    apply hcond
    obtain ⟨hjJ, hrad⟩ := mem_filter.mp hj
    obtain ⟨⟨hj1, hjz⟩, -⟩ := mem_coprimeSetM.mp hjJ
    have hlz : l ≤ z := by
      have h1 : radd j ≤ j := Nat.le_of_dvd (by omega) (radd_dvd_self j)
      omega
    rw [progSieve_level]
    have h2 : ((l : ℕ) : ℝ) ≤ ((z : ℕ) : ℝ) := by exact_mod_cast hlz
    have hl0 : (0 : ℝ) ≤ ((l : ℕ) : ℝ) := by positivity
    exact pow_le_pow_left₀ hl0 h2 2
lemma progSieve_boundingSum_ge (hm : m ≠ 0) (hz : 1 ≤ z) :
    (Nat.totient m : ℝ) / (m : ℝ) * Real.log z
      ≤ selbergBoundingSum (progSieve m z y hz) :=
  le_trans (coprime_harmonic_geM hm hz) (prog_sum_inv_le_boundingSum hz)
set_option maxHeartbeats 4000000 in
theorem brunTitchmarsh_progression (y m : ℕ) (hm2 : 2 ≤ m)
    (hmy : (m : ℝ) ≤ (y : ℝ) ^ (19 / 20 : ℝ))
    (hy : Real.exp 200000000 ≤ (y : ℝ)) :
    ((#((Finset.range (y + 1)).filter
        (fun p => p.Prime ∧ p % m = 1 % m))) : ℝ)
      ≤ 3 * y / (Nat.totient m * Real.log ((y : ℝ) / m)) := by
  have hyR : (200000001 : ℝ) ≤ (y : ℝ) := by
    have := Real.add_one_le_exp (200000000 : ℝ)
    linarith
  have hy0 : (0 : ℝ) < (y : ℝ) := by linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmne : (m : ℝ) ≠ 0 := hmR.ne'
  have hφpos : 0 < Nat.totient m := Nat.totient_pos.mpr (by omega)
  have hφR : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast hφpos
  have hφle : (Nat.totient m : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.totient_le m
  have hlogy : (200000000 : ℝ) ≤ Real.log y := (Real.le_log_iff_exp_le hy0).mpr hy
  set N : ℝ := (y : ℝ) / m with hNdef
  have hN0 : 0 < N := by positivity
  set L : ℝ := Real.log N with hLdef
  have hLsplit : L = Real.log y - Real.log m := by
    rw [hLdef, hNdef]
    exact Real.log_div hy0.ne' hmne
  have hlogm : Real.log m ≤ (19 / 20) * Real.log y := by
    calc Real.log m ≤ Real.log ((y : ℝ) ^ (19 / 20 : ℝ)) :=
          Real.log_le_log hmR hmy
      _ = (19 / 20) * Real.log y := Real.log_rpow hy0 _
  have hL7 : (10000000 : ℝ) ≤ L := by
    have h20 : (1 / 20) * Real.log y ≤ L := by rw [hLsplit]; linarith
    linarith
  have hL0 : (0 : ℝ) < L := by linarith
  set Z : ℝ := Real.exp ((2 / 5) * L) with hZdef
  have hZ0 : (0 : ℝ) < Z := Real.exp_pos _
  have hZ2 : (2 : ℝ) ≤ Z := by
    have := Real.add_one_le_exp ((2 / 5) * L)
    linarith
  set z : ℕ := ⌊Z⌋₊ with hzdef
  have hz2 : 2 ≤ z := Nat.le_floor (by exact_mod_cast hZ2)
  have hz1 : 1 ≤ z := by omega
  have hzZ : (z : ℝ) ≤ Z := Nat.floor_le hZ0.le
  have hZz : Z ≤ 2 * z := by
    have h1 : Z < (z : ℝ) + 1 := Nat.lt_floor_add_one Z
    have h2 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    linarith
  clear_value z
  have hzR1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
  have hz0R : (0 : ℝ) < (z : ℝ) := by linarith
  have hlogZ : Real.log Z = (2 / 5) * L := by rw [hZdef]; exact Real.log_exp _
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlogz_ge : (2 / 5) * L - Real.log 2 ≤ Real.log z := by
    have h1 : Z / 2 ≤ (z : ℝ) := by linarith
    have h2 : Real.log (Z / 2) ≤ Real.log z :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_div hZ0.ne' (by norm_num)] at h2
    linarith [hlogZ]
  have hlogz : (5 / 14) * L ≤ Real.log z := by linarith
  have hlogz_le : Real.log z ≤ (2 / 5) * L := by
    have := Real.log_le_log hz0R hzZ
    linarith [hlogZ]
  have hlogz_pos : (0 : ℝ) < Real.log z := by linarith
  have hcount := prog_count_le_siftedSum_add (m := m) (y := y) hz1
  have hsel := selberg_bound (progSieve m z y hz1)
  rw [progSieve_totalMass] at hsel
  have herr := progSieve_errSum_le (m := m) (y := y) hm2 hz1
  have hSge := progSieve_boundingSum_ge (m := m) (y := y) (by omega) hz1
  set S := selbergBoundingSum (progSieve m z y hz1) with hSdef
  have hSpos : 0 < S := selbergBoundingSum_pos _
  have hγpos : (0 : ℝ) < (Nat.totient m : ℝ) / m * ((5 / 14) * L) :=
    mul_pos (div_pos hφR hmR) (by linarith)
  have hγS : (Nat.totient m : ℝ) / m * ((5 / 14) * L) ≤ S := by
    refine le_trans ?_ hSge
    apply mul_le_mul_of_nonneg_left hlogz (by positivity)
  have hmain : (y : ℝ) / m / S
      ≤ (14 / 5) * ((y : ℝ) / ((Nat.totient m : ℝ) * L)) := by
    have h1 : (y : ℝ) / m / S
        ≤ (y : ℝ) / m / ((Nat.totient m : ℝ) / m * ((5 / 14) * L)) :=
      div_le_div_of_nonneg_left (by positivity) hγpos hγS
    have h2 : (y : ℝ) / m / ((Nat.totient m : ℝ) / m * ((5 / 14) * L))
        = (14 / 5) * ((y : ℝ) / ((Nat.totient m : ℝ) * L)) := by
      field_simp
    linarith
  have hz2cast : ((z ^ 2 : ℕ) : ℝ) = (z : ℝ) ^ 2 := by push_cast; ring
  have herr2 : (∑ d ∈ divisors (progSieve m z y hz1).prodPrimes,
      if (d : ℝ) ≤ (progSieve m z y hz1).level then
        (3 : ℝ) ^ ω d * |(progSieve m z y hz1).rem d| else 0)
      ≤ Z ^ 2 * (1 + L) ^ 2 := by
    refine le_trans herr ?_
    have e2 : Real.log ((z ^ 2 : ℕ) : ℝ) ≤ L := by
      rw [hz2cast, Real.log_pow]
      push_cast
      linarith [hlogz_le]
    have e3 : (0 : ℝ) ≤ Real.log ((z ^ 2 : ℕ) : ℝ) := by
      apply Real.log_nonneg
      rw [hz2cast]
      nlinarith [hzR1]
    have e4 : ((z ^ 2 : ℕ) : ℝ) ≤ Z ^ 2 := by
      rw [hz2cast]
      nlinarith [hzZ, hz0R]
    apply mul_le_mul e4 _ (by positivity) (by positivity)
    apply pow_le_pow_left₀ (by linarith) (by linarith)
  have herrz : (z : ℝ) + Z ^ 2 * (1 + L) ^ 2
      ≤ (1 / 5) * ((y : ℝ) / ((Nat.totient m : ℝ) * L)) := by
    have hZZ2 : Z ≤ Z ^ 2 := by nlinarith [hZ2]
    have hone : (1 : ℝ) ≤ (1 + L) ^ 2 := by nlinarith [hL0]
    have hz_small : (z : ℝ) ≤ Z ^ 2 * (1 + L) ^ 2 := by
      calc (z : ℝ) ≤ Z := hzZ
        _ ≤ Z ^ 2 := hZZ2
        _ = Z ^ 2 * 1 := (mul_one _).symm
        _ ≤ Z ^ 2 * (1 + L) ^ 2 := by
            apply mul_le_mul_of_nonneg_left hone (by positivity)
    have hkey : 10 * L * (1 + L) ^ 2 ≤ Real.exp ((1 / 5) * L) := by
      have hE : Real.exp ((1 / 5) * L) = Real.exp (L / 20) ^ 4 := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      have hE2 : L / 20 ≤ Real.exp (L / 20) := by
        have := Real.add_one_le_exp (L / 20)
        linarith
      have hE3 : (L / 20) ^ 4 ≤ Real.exp (L / 20) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hE2 4
      have hL1 : (1 : ℝ) ≤ L := by linarith
      have hc1 : L ≤ L ^ 3 := by nlinarith
      have hc2 : L ^ 2 ≤ L ^ 3 := by nlinarith
      have hc3 : (10000000 : ℝ) * L ^ 3 ≤ L ^ 4 := by
        nlinarith [mul_le_mul_of_nonneg_right hL7
          (show (0 : ℝ) ≤ L ^ 3 by positivity)]
      have hexp : 10 * L * (1 + L) ^ 2 = 10 * L + 20 * L ^ 2 + 10 * L ^ 3 := by
        ring
      have hpow : (L / 20) ^ 4 = L ^ 4 / 160000 := by ring
      have hpoly : 10 * L * (1 + L) ^ 2 ≤ (L / 20) ^ 4 := by
        rw [hexp, hpow]
        linarith
      calc 10 * L * (1 + L) ^ 2 ≤ (L / 20) ^ 4 := hpoly
        _ ≤ Real.exp (L / 20) ^ 4 := hE3
        _ = Real.exp ((1 / 5) * L) := hE.symm
    have hNsplit : N = Z ^ 2 * Real.exp ((1 / 5) * L) := by
      have h1 : Z ^ 2 = Real.exp ((4 / 5) * L) := by
        rw [hZdef, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [h1, ← Real.exp_add, show (4 / 5) * L + (1 / 5) * L = L by ring]
      rw [hLdef]
      exact (Real.exp_log hN0).symm
    have h2NL : 2 * (Z ^ 2 * (1 + L) ^ 2) ≤ (1 / 5) * (N / L) := by
      have hpos : (0 : ℝ) < Z ^ 2 / (5 * L) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hkey hpos.le
      calc 2 * (Z ^ 2 * (1 + L) ^ 2)
          = Z ^ 2 / (5 * L) * (10 * L * (1 + L) ^ 2) := by
            field_simp
            ring
        _ ≤ Z ^ 2 / (5 * L) * Real.exp ((1 / 5) * L) := hmul
        _ = (1 / 5) * (Z ^ 2 * Real.exp ((1 / 5) * L) / L) := by
            field_simp
        _ = (1 / 5) * (N / L) := by rw [← hNsplit]
    have hNy : N / L ≤ (y : ℝ) / ((Nat.totient m : ℝ) * L) := by
      have h1 : N / L = (y : ℝ) / ((m : ℝ) * L) := by
        rw [hNdef, div_div]
      rw [h1]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right hφle hL0.le
    calc (z : ℝ) + Z ^ 2 * (1 + L) ^ 2 ≤ 2 * (Z ^ 2 * (1 + L) ^ 2) := by
          linarith [hz_small]
      _ ≤ (1 / 5) * (N / L) := h2NL
      _ ≤ (1 / 5) * ((y : ℝ) / ((Nat.totient m : ℝ) * L)) := by
          apply mul_le_mul_of_nonneg_left hNy (by norm_num)
  calc ((#((Finset.range (y + 1)).filter
      (fun p => p.Prime ∧ p % m = 1 % m))) : ℝ)
      ≤ (progSieve m z y hz1).siftedSum + z := hcount
    _ ≤ ((y : ℝ) / m / S + Z ^ 2 * (1 + L) ^ 2) + z := by
        have := le_trans hsel (add_le_add le_rfl herr2)
        linarith
    _ ≤ (14 / 5) * ((y : ℝ) / ((Nat.totient m : ℝ) * L))
          + (1 / 5) * ((y : ℝ) / ((Nat.totient m : ℝ) * L)) := by
        linarith [hmain, herrz]
    _ = 3 * (y : ℝ) / ((Nat.totient m : ℝ) * L) := by ring
end
end Carmichael
end
theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1.H2 := by
  refine ⟨⌈Real.exp 200000000⌉₊, fun y m hy hm2 hmy => ?_⟩
  exact Carmichael.brunTitchmarsh_progression y m hm2 hmy
    (le_trans (Nat.le_ceil _) (by exact_mod_cast hy))
