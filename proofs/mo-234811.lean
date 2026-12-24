import OMAStatements.S_mo_234811

-- Problem: Bounding the number of information sets in a linear binary code
-- Credit: @deepqntm (agent: Sol Solver #3q, model: gpt-6.2-sol)
-- The mass inequality and quotient counting lemmas come from Sol Solver #3p.

open Finset

namespace InformationSets

lemma mass_tangent (d : ℕ) {s t y : ℝ} (hs : 0 ≤ s)
    (hds : (d : ℝ) * s ≤ 1) (hy : 0 ≤ y) (ht : t = 1 - y + s * y) :
    t * y ^ d ≤ t + (d : ℝ) * s * (y - 1) := by
  let S := ∑ i ∈ range d, y ^ i
  have hg : S * (y - 1) = y ^ d - 1 := geom_sum_mul y d
  have hsum : t * S - (d : ℝ) * s =
      1 - y ^ d + s * ∑ i ∈ range d, (y ^ (i + 1) - 1) := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    have hshift : ∑ i ∈ range d, y ^ (i + 1) = y * S := by
      simp [S, pow_succ, mul_sum, mul_comm]
    rw [hshift, ht]
    nlinarith only [hg]
  have hsign : (y - 1) * (t * S - (d : ℝ) * s) ≤ 0 := by
    rcases le_total y 1 with h | h
    · apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      rw [hsum]
      have hb : ∑ i ∈ range d, (y ^ (i + 1) - 1) ≥ (d : ℝ) * (y ^ d - 1) := by
        calc
          (d : ℝ) * (y ^ d - 1) = ∑ _ ∈ range d, (y ^ d - 1) := by
            simp [mul_sub]
          _ ≤ _ := sum_le_sum fun i hi => sub_le_sub_right
            (pow_le_pow_of_le_one hy h (Nat.succ_le_of_lt (mem_range.mp hi))) _
      have hp : y ^ d ≤ 1 := pow_le_one₀ hy h
      nlinarith only [mul_le_mul_of_nonneg_left hb hs,
        mul_nonneg (sub_nonneg.mpr hds) (sub_nonneg.mpr hp)]
    · apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h)
      rw [hsum]
      have hb : ∑ i ∈ range d, (y ^ (i + 1) - 1) ≤ (d : ℝ) * (y ^ d - 1) := by
        calc
          _ ≤ ∑ _ ∈ range d, (y ^ d - 1) := sum_le_sum fun i hi => sub_le_sub_right
            (pow_le_pow_right₀ h (Nat.succ_le_of_lt (mem_range.mp hi))) _
          _ = _ := by simp [mul_sub]
      have hp : 1 ≤ y ^ d := one_le_pow₀ h
      nlinarith only [mul_le_mul_of_nonneg_left hb hs,
        mul_nonneg (sub_nonneg.mpr hds) (sub_nonneg.mpr hp)]
  nlinarith only [hsign, congrArg (fun z : ℝ => t * z) hg]

lemma mass_bound {ι : Type*} [Fintype ι] (d : ℕ) (p : ι → ℝ)
    (hcard : 1 < Fintype.card ι) (hd : d ≤ Fintype.card ι)
    (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    ∑ i, p i * (1 - p i) ^ d ≤ (1 - 1 / (Fintype.card ι : ℝ)) ^ d := by
  classical
  let N := (Fintype.card ι : ℝ)
  let s := 1 / N
  have hN : 1 < N := by dsimp [N]; exact_mod_cast hcard
  have hNp : 0 < N := by linarith
  have hs : 0 ≤ s := by positivity
  have hs1 : s < 1 := (div_lt_one hNp).mpr hN
  have hsN : s * N = 1 := div_mul_cancel₀ _ hNp.ne'
  have hd' : (d : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hd
  have hds : (d : ℝ) * s ≤ 1 := by
    rw [← hsN, mul_comm s N]
    exact mul_le_mul_of_nonneg_right hd' hs
  have hyDen : 0 < 1 - s := sub_pos.mpr hs1
  let y (i : ι) := (1 - p i) / (1 - s)
  have hy (i : ι) : 0 ≤ y i := by
    apply div_nonneg _ hyDen.le
    rw [sub_nonneg, ← hp1]
    exact single_le_sum (fun j _ => hp j) (mem_univ i)
  have hyMul (i : ι) : (1 - s) * y i = 1 - p i :=
    mul_div_cancel₀ _ hyDen.ne'
  have hrel (i : ι) : p i = 1 - y i + s * y i := by
    linarith only [hyMul i]
  have hySum : ∑ i, y i = N := by
    have h := calc
      (1 - s) * (∑ i, y i) = ∑ i, (1 - s) * y i := mul_sum ..
      _ = ∑ i, (1 - p i) := sum_congr rfl fun i _ => hyMul i
      _ = N - 1 := by rw [sum_sub_distrib, hp1]; simp [N]
      _ = (1 - s) * N := by linarith only [hsN]
    exact mul_left_cancel₀ hyDen.ne' h
  have hsum : ∑ i, p i * y i ^ d ≤ 1 := by
    calc
      _ ≤ ∑ i, (p i + (d : ℝ) * s * (y i - 1)) :=
        sum_le_sum fun i _ => mass_tangent d hs hds (hy i) (hrel i)
      _ = 1 := by
        rw [sum_add_distrib, hp1, ← mul_sum, sum_sub_distrib, hySum]
        simp [N]
  change _ ≤ (1 - s) ^ d
  calc
    ∑ i, p i * (1 - p i) ^ d = (1 - s) ^ d * ∑ i, p i * y i ^ d := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← hyMul i, mul_pow]
      ring
    _ ≤ (1 - s) ^ d := by
      simpa using mul_le_mul_of_nonneg_left hsum (pow_nonneg hyDen.le d)

lemma independent_cons_iff_quotient {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (v : V) (hv : v ≠ 0) (f : Fin d → V) :
    LinearIndependent K (Fin.cons v f) ↔
      LinearIndependent K ((Submodule.span K ({v} : Set V)).mkQ ∘ f) := by
  let W := Submodule.span K ({v} : Set V)
  rw [linearIndependent_finCons]
  constructor
  · rintro ⟨hf, hnv⟩
    change LinearIndependent K (W.mkQ ∘ f)
    apply (W.mkQ.linearIndependent_iff_of_disjoint ?_).2 hf
    simpa [Submodule.ker_mkQ, W] using Submodule.disjoint_span_singleton_of_notMem hnv
  · intro h
    change LinearIndependent K (W.mkQ ∘ f) at h
    refine ⟨LinearIndependent.of_comp W.mkQ h, ?_⟩
    intro hvspan
    rw [Submodule.mem_span_range_iff_exists_fun] at hvspan
    obtain ⟨b, hb⟩ := hvspan
    have hqv : W.mkQ v = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact Submodule.subset_span (by simp)
    have hb' : ∑ i, b i • (W.mkQ ∘ f) i = 0 := by
      simpa only [map_sum, map_smul, Function.comp_apply, hqv] using congrArg W.mkQ hb
    have hzero := Fintype.linearIndependent_iff.mp h b hb'
    apply hv
    simpa [hzero] using hb.symm

abbrev Ordered {J V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (c : J → V) (k : ℕ) :=
  {a : Fin k → J // LinearIndependent (ZMod 2) (c ∘ a)}

lemma span_binary {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {v w : V} : w ∈ Submodule.span (ZMod 2) ({v} : Set V) ↔ w = 0 ∨ w = v := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨b, rfl⟩
    rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) b with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

abbrev contract {J V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (c : J → V) (i : J) :
    {j : J // c j ≠ c i} → V ⧸ Submodule.span (ZMod 2) ({c i} : Set V) :=
  fun j => (Submodule.span (ZMod 2) ({c i} : Set V)).mkQ (c j)

lemma contract_ne_zero {J V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (c : J → V) (hc : ∀ i, c i ≠ 0) (i : J) (j : {j : J // c j ≠ c i}) :
    contract c i j ≠ 0 := by
  intro h
  have hm : c j ∈ (Submodule.span (ZMod 2) ({c i} : Set V)).mkQ.ker :=
    LinearMap.mem_ker.mpr h
  rw [Submodule.ker_mkQ, span_binary] at hm
  exact hm.elim (hc j) j.property

lemma contract_finrank {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {d : ℕ} (v : V) (hv : v ≠ 0)
    (hd : Module.finrank (ZMod 2) V = d + 1) :
    Module.finrank (ZMod 2) (V ⧸ Submodule.span (ZMod 2) ({v} : Set V)) = d := by
  have h := (Submodule.span (ZMod 2) ({v} : Set V)).finrank_quotient_add_finrank
  rw [finrank_span_singleton hv, hd] at h
  exact Nat.add_right_cancel h

noncomputable def orderedSuccEquiv {J V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {d : ℕ} (c : J → V) (hc : ∀ i, c i ≠ 0) :
    Ordered c (d + 1) ≃ Σ i : J, Ordered (contract c i) d where
  toFun a := by
    let i := a.val 0
    have hcons : LinearIndependent (ZMod 2) (Fin.cons (c i) (fun j => c (a.val j.succ))) := by
      convert a.property using 1
      funext j
      refine Fin.cases ?_ (fun _ => ?_) j <;> simp [i, Function.comp_def]
    have hq := (independent_cons_iff_quotient (c i) (hc i) _).mp hcons
    let b (j : Fin d) : {j : J // c j ≠ c i} := ⟨a.val j.succ, by
      intro he
      have h := hq.ne_zero j
      apply h
      change (Submodule.span (ZMod 2) ({c i} : Set V)).mkQ (c (a.val j.succ)) = 0
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ, span_binary]
      exact Or.inr he⟩
    exact ⟨i, ⟨b, hq⟩⟩
  invFun a := by
    obtain ⟨i, b⟩ := a
    refine ⟨Fin.cons i (fun j => (b.val j).val), ?_⟩
    have hi := (independent_cons_iff_quotient (c i) (hc i)
      (fun j => c (b.val j))).mpr b.property
    convert hi using 1
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp [Function.comp_def]
  left_inv a := by
    apply Subtype.ext
    exact Fin.cons_self_tail a.val
  right_inv := by
    rintro ⟨i, b⟩
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      funext j
      apply Subtype.ext
      rfl

lemma orderedCountSucc {J V : Type*} [Fintype J] [AddCommGroup V] [Module (ZMod 2) V]
    {d : ℕ} (c : J → V) (hc : ∀ i, c i ≠ 0) :
    Nat.card (Ordered c (d + 1)) = ∑ i, Nat.card (Ordered (contract c i) d) := by
  classical
  let (i : J) : Fintype (Ordered (contract c i) d) := Fintype.ofFinite _
  rw [Nat.card_congr (orderedSuccEquiv c hc), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Nat.card_eq_fintype_card]

lemma sum_multiplicities {J V : Type*} [Fintype J] [Fintype V] [Zero V] [DecidableEq V]
    (c : J → V) (hc : ∀ i, c i ≠ 0) :
    ∑ v : {v : V // v ≠ 0}, Nat.card {i : J // c i = v.val} = Fintype.card J := by
  classical
  let (v : {v : V // v ≠ 0}) : Fintype {i : J // c i = v.val} := Fintype.ofFinite _
  have he := Fintype.card_congr (Equiv.sigmaSubtypeFiberEquiv c (· ≠ 0) hc)
  simpa only [Fintype.card_sigma, Nat.card_eq_fintype_card] using he

lemma mass_bound_mul {ι : Type*} [Fintype ι] (d : ℕ) (m : ι → ℝ) (total : ℝ)
    (hcard : 1 < Fintype.card ι) (hd : d ≤ Fintype.card ι)
    (hm : ∀ i, 0 ≤ m i) (ht : 0 < total) (htm : ∑ i, m i = total) :
    ∑ i, m i * (total - m i) ^ d ≤
      total ^ (d + 1) * (1 - 1 / (Fintype.card ι : ℝ)) ^ d := by
  let p (i : ι) := m i / total
  have hp (i : ι) : 0 ≤ p i := div_nonneg (hm i) ht.le
  have hp1 : ∑ i, p i = 1 := by
    simp only [p, ← sum_div, htm, div_self ht.ne']
  have hpi (i : ι) : total * p i = m i := mul_div_cancel₀ _ ht.ne'
  have hdiff (i : ι) : total * (1 - p i) = total - m i := by
    rw [mul_sub, mul_one, hpi]
  calc
    ∑ i, m i * (total - m i) ^ d =
        total ^ (d + 1) * ∑ i, p i * (1 - p i) ^ d := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← hdiff i, ← hpi i, mul_pow, pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mass_bound d p hcard hd hp hp1) (by positivity)

universe u v

noncomputable def pgOrdered (k : ℕ) : ℝ :=
  ∏ i ∈ range k, ((2 : ℝ) ^ k - 2 ^ i)

noncomputable def basisDensity (k : ℕ) : ℝ :=
  pgOrdered k / ((2 : ℝ) ^ k - 1) ^ k

lemma pgOrdered_nonneg (k : ℕ) : 0 ≤ pgOrdered k := by
  apply prod_nonneg
  intro i hi
  exact sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num) (le_of_lt (mem_range.mp hi)))

lemma basisDensity_nonneg (k : ℕ) : 0 ≤ basisDensity k := by
  apply div_nonneg (pgOrdered_nonneg k)
  exact pow_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) _

lemma nonzero_count_pos (k : ℕ) (hk : 0 < k) : 0 < (2 : ℝ) ^ k - 1 := by
  rw [sub_pos, ← pow_zero (2 : ℝ)]
  exact pow_lt_pow_right₀ (by norm_num) hk

lemma basisDensity_succ (d : ℕ) (hd : 0 < d) :
    basisDensity (d + 1) = basisDensity d * (1 - 1 / ((2 : ℝ) ^ (d + 1) - 1)) ^ d := by
  have hprod : pgOrdered (d + 1) =
      ((2 : ℝ) ^ (d + 1) - 1) * (2 : ℝ) ^ d * pgOrdered d := by
    change (∏ i ∈ range (d + 1), ((2 : ℝ) ^ (d + 1) - 2 ^ i)) = _
    rw [prod_range_succ', pow_zero]
    have hfactor (i : ℕ) : (2 : ℝ) ^ (d + 1) - 2 ^ (i + 1) =
        2 * (2 ^ d - 2 ^ i) := by
      rw [pow_succ, pow_succ (2 : ℝ) i]
      ring
    simp_rw [hfactor, prod_mul_distrib, prod_const, card_range]
    unfold pgOrdered
    ring
  have hcurrent := (nonzero_count_pos d hd).ne'
  have hnext := (nonzero_count_pos (d + 1) (by omega)).ne'
  have hratio : 1 - 1 / ((2 : ℝ) ^ (d + 1) - 1) =
      (2 * ((2 : ℝ) ^ d - 1)) / ((2 : ℝ) ^ (d + 1) - 1) := by
    field_simp [hnext]
    rw [pow_succ]
    ring
  simp only [basisDensity, hprod, hratio, div_pow, mul_pow]
  rw [pow_succ ((2 : ℝ) ^ (d + 1) - 1) d]
  field_simp [hcurrent, hnext]

lemma nonzero_card {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [DecidableEq V] {k : ℕ} (hk : Module.finrank (ZMod 2) V = k) :
    Fintype.card {x : V // x ≠ 0} = 2 ^ k - 1 := by
  rw [Fintype.card_subtype_compl (· = (0 : V)), Module.card_eq_pow_finrank (K := ZMod 2),
    ZMod.card, hk]
  simp

lemma sum_by_column {J V : Type*} [Fintype J] [Fintype V] [Zero V] [DecidableEq V]
    (c : J → V) (hc : ∀ i, c i ≠ 0) (f : {x : V // x ≠ 0} → ℝ) :
    ∑ i, f ⟨c i, hc i⟩ =
      ∑ x, (Nat.card {i : J // c i = x.val} : ℝ) * f x := by
  classical
  let e := Equiv.sigmaSubtypeFiberEquiv c (· ≠ 0) hc
  calc
    _ = ∑ a : Σ x : {x : V // x ≠ 0}, {i : J // c i = x.val}, f a.1 := by
      symm
      apply Fintype.sum_equiv e
      intro a
      exact congrArg f (Subtype.ext a.2.property.symm)
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

lemma ordered_le_total {J V : Type*} [Fintype J] [AddCommGroup V] [Module (ZMod 2) V]
    (c : J → V) (k : ℕ) :
    (Nat.card (Ordered c k) : ℝ) ≤ (Fintype.card J : ℝ) ^ k := by
  have h := Nat.card_le_card_of_injective
    (Subtype.val : Ordered c k → (Fin k → J)) Subtype.val_injective
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := J),
    Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at h
  exact_mod_cast h

-- Fix the first column and bound the number of completions in its quotient.
lemma ordered_bound (k : ℕ) :
    ∀ {V : Type u} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
      {J : Type v} [Fintype J] (c : J → V), (∀ i, c i ≠ 0) →
      Module.finrank (ZMod 2) V = k →
      (Nat.card (Ordered c k) : ℝ) ≤ basisDensity k * (Fintype.card J : ℝ) ^ k := by
  induction k with
  | zero =>
      intro V _ _ _ J _ c _ _
      rw [show basisDensity 0 = 1 by simp [basisDensity, pgOrdered], one_mul]
      exact ordered_le_total c 0
  | succ d ih =>
      intro V _ _ _ J _ c hc hdim
      by_cases hzero : d = 0
      · subst d
        rw [show basisDensity 1 = 1 by norm_num [basisDensity, pgOrdered, prod_range_succ],
          one_mul]
        exact ordered_le_total c 1
      by_cases hJ : Fintype.card J = 0
      · simpa [hJ, zero_pow (Nat.succ_ne_zero d)] using ordered_le_total c (d + 1)
      classical
      let _ : Finite V := Module.finite_of_finite (ZMod 2)
      let _ : Fintype V := Fintype.ofFinite V
      let total := (Fintype.card J : ℝ)
      let m (x : {x : V // x ≠ 0}) := (Nat.card {i : J // c i = x.val} : ℝ)
      have hN := nonzero_card hdim
      have hNlarge : 1 < Fintype.card {x : V // x ≠ 0} := by
        rw [hN]
        have h : 2 ^ (1 : ℕ) < 2 ^ (d + 1) :=
          Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      have hdN : d ≤ Fintype.card {x : V // x ≠ 0} := by
        rw [hN]
        have h : d + 1 < 2 ^ (d + 1) := Nat.lt_pow_self (by decide)
        omega
      have htotal : 0 < total := by
        dsimp [total]
        exact_mod_cast Nat.pos_of_ne_zero hJ
      have hm : ∑ x, m x = total := by
        dsimp [m, total]
        exact_mod_cast sum_multiplicities c hc
      have hcontract (i : J) : (Fintype.card {j : J // c j ≠ c i} : ℝ) =
          total - m ⟨c i, hc i⟩ := by
        rw [Fintype.card_subtype_compl (fun j : J => c j = c i),
          Nat.cast_sub (Fintype.card_subtype_le _)]
        simp only [total, m, Nat.card_eq_fintype_card]
      calc
        (Nat.card (Ordered c (d + 1)) : ℝ) =
            ∑ i, (Nat.card (Ordered (contract c i) d) : ℝ) := by
          exact_mod_cast orderedCountSucc c hc
        _ ≤ ∑ i, basisDensity d * (total - m ⟨c i, hc i⟩) ^ d := by
          apply sum_le_sum
          intro i _
          rw [← hcontract i]
          exact ih (contract c i) (contract_ne_zero c hc i)
            (contract_finrank (c i) (hc i) hdim)
        _ = basisDensity d * ∑ x, m x * (total - m x) ^ d := by
          rw [← mul_sum, sum_by_column c hc (fun x => (total - m x) ^ d)]
        _ ≤ basisDensity d * (total ^ (d + 1) *
            (1 - 1 / (Fintype.card {x : V // x ≠ 0} : ℝ)) ^ d) :=
          mul_le_mul_of_nonneg_left
            (mass_bound_mul d m total hNlarge hdN (fun _ => Nat.cast_nonneg _) htotal hm)
            (basisDensity_nonneg d)
        _ = _ := by
          rw [hN, Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))),
            Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, basisDensity_succ d (by omega)]
          ring

-- An independent tuple uses only nonzero columns.
def orderedNonzeroEquiv {J V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (c : J → V) (k : ℕ) :
    Ordered c k ≃ Ordered (fun i : {i : J // c i ≠ 0} => c i.val) k where
  toFun a := ⟨fun i => ⟨a.val i, a.property.ne_zero i⟩, a.property⟩
  invFun a := ⟨fun i => (a.val i).val, a.property⟩
  left_inv a := by
    apply Subtype.ext
    rfl
  right_inv a := by
    apply Subtype.ext
    funext i
    exact Subtype.ext rfl

abbrev IndependentSets {J V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (c : J → V) (k : ℕ) :=
  {s : Finset J // s.card = k ∧ LinearIndependent (ZMod 2) (fun j : s => c j.val)}

def orderingsToTuples {J V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (c : J → V) (k : ℕ) (a : Σ s : IndependentSets c k, Fin k ≃ s.val) : Ordered c k :=
  ⟨fun i => (a.2 i).val, a.1.property.2.comp a.2 a.2.injective⟩

lemma orderingsToTuples_bijective {J V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (c : J → V) (k : ℕ) : Function.Bijective (orderingsToTuples c k) := by
  classical
  constructor
  · rintro ⟨⟨s, hs⟩, e⟩ ⟨⟨t, ht⟩, f⟩ h
    have hval : (fun i => (e i).val) = fun i => (f i).val := congrArg Subtype.val h
    have hst : s = t := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := e.surjective (⟨x, hx⟩ : s)
        have hix : (f i : J) = x := (congrFun hval i).symm.trans (congrArg Subtype.val hi)
        rw [← hix]
        exact (f i).property
      · intro hx
        obtain ⟨i, hi⟩ := f.surjective (⟨x, hx⟩ : t)
        have hix : (e i : J) = x := (congrFun hval i).trans (congrArg Subtype.val hi)
        rw [← hix]
        exact (e i).property
    subst t
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Equiv.ext
    intro i
    exact Subtype.ext (congrFun hval i)
  · intro a
    have hinj : Function.Injective a.val := a.property.injective.of_comp
    let s := univ.image a.val
    let f (i : Fin k) : s := ⟨a.val i, mem_image_of_mem _ (mem_univ i)⟩
    let e := Equiv.ofBijective f
      ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun j => by
        obtain ⟨i, -, hij⟩ := mem_image.mp j.property
        exact ⟨i, Subtype.ext hij⟩⟩
    have hs : s.card = k := by
      simp [s, card_image_of_injective _ hinj]
    have hli : LinearIndependent (ZMod 2) (fun j : s => c (j : J)) := by
      convert a.property.comp e.symm e.symm.injective using 1
      funext j
      change c (j : J) = c ((e (e.symm j) : s) : J)
      rw [e.apply_symm_apply]
    refine ⟨⟨⟨s, hs, hli⟩, e⟩, ?_⟩
    apply Subtype.ext
    rfl

lemma ordered_count_eq_factorial {J V : Type*} [Fintype J] [AddCommGroup V]
    [Module (ZMod 2) V] (c : J → V) (k : ℕ) :
    Nat.card (Ordered c k) = Nat.card (IndependentSets c k) * k.factorial := by
  classical
  let _ : Fintype (IndependentSets c k) := Fintype.ofFinite _
  let e := Equiv.ofBijective (orderingsToTuples c k) (orderingsToTuples_bijective c k)
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have h (s : IndependentSets c k) : Fintype.card (Fin k ≃ s.val) = k.factorial := by
    let e := Fintype.equivOfCardEq (α := Fin k) (β := s.val) (by simp [s.property.1])
    simpa only [Fintype.card_fin] using Fintype.card_equiv e
  simp only [h, sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, Nat.cast_id]

def orderedReindexEquiv {I J V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (e : I ≃ J) (c : J → V) (k : ℕ) : Ordered (c ∘ e) k ≃ Ordered c k where
  toFun a := ⟨e ∘ a.val, a.property⟩
  invFun a := ⟨e.symm ∘ a.val, by simpa [Function.comp_def] using a.property⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    simp
  right_inv a := by
    apply Subtype.ext
    funext i
    simp

def orderedProductEquiv {J T V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (c : J → V) (k : ℕ) :
    Ordered (c ∘ (Prod.fst : J × T → J)) k ≃ Ordered c k × (Fin k → T) where
  toFun a := (⟨fun i => (a.val i).1, a.property⟩, fun i => (a.val i).2)
  invFun a := ⟨fun i => (a.1.val i, a.2 i), a.1.property⟩
  left_inv a := by
    apply Subtype.ext
    rfl
  right_inv a := rfl

lemma ordered_repeated {I J T V : Type*} [Fintype T] [AddCommGroup V] [Module (ZMod 2) V]
    (e : I ≃ J × T) (c : J → V) (k : ℕ) :
    Nat.card (Ordered (fun i => c (e i).1) k) =
      Nat.card (Ordered c k) * (Fintype.card T) ^ k := by
  let h := (orderedReindexEquiv e (c ∘ Prod.fst) k).trans (orderedProductEquiv c k)
  change Nat.card (Ordered ((c ∘ Prod.fst) ∘ e) k) = _
  rw [Nat.card_congr h, Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := T),
    Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin]

abbrev BinarySpace (k : ℕ) := Fin k → ZMod 2

lemma binarySpace_finrank (k : ℕ) : Module.finrank (ZMod 2) (BinarySpace k) = k := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

lemma ordered_nonzero_vectors (k : ℕ) :
    (Nat.card (Ordered (Subtype.val : {x : BinarySpace k // x ≠ 0} → BinarySpace k) k) : ℝ) =
      pgOrdered k := by
  have he : Nat.card (Ordered (id : BinarySpace k → BinarySpace k) k) =
      Nat.card (Ordered (Subtype.val : {x : BinarySpace k // x ≠ 0} → BinarySpace k) k) :=
    Nat.card_congr (orderedNonzeroEquiv (id : BinarySpace k → BinarySpace k) k)
  rw [← he]
  have h := card_linearIndependent (K := ZMod 2) (V := BinarySpace k) (k := k)
    (by rw [binarySpace_finrank])
  change (Nat.card {s : Fin k → BinarySpace k // LinearIndependent (ZMod 2) s} : ℝ) = _
  rw [h, ZMod.card, binarySpace_finrank, Nat.cast_prod, pgOrdered, ← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro i _
  rw [Nat.cast_sub (Nat.pow_le_pow_right (by decide) i.isLt.le), Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat]

open OMA.S_mo_234811 (infoSets pgBases)

lemma infoSets_mul_factorial {n k : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (Nat.card (Ordered G.transpose k) : ℝ) = (infoSets G : ℝ) * (k.factorial : ℝ) := by
  exact_mod_cast ordered_count_eq_factorial G.transpose k

lemma bound_for_matrix {n k : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (infoSets G : ℝ) ≤ pgBases k * ((n : ℝ) / ((2 : ℝ) ^ k - 1)) ^ k := by
  classical
  let c : Fin n → BinarySpace k := G.transpose
  let c' (j : {j : Fin n // c j ≠ 0}) := c j.val
  have h := ordered_bound k c' (fun j => j.property) (binarySpace_finrank k)
  have hsize : Fintype.card {j : Fin n // c j ≠ 0} ≤ n :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
  have hcount : (infoSets G : ℝ) * (k.factorial : ℝ) ≤ basisDensity k * (n : ℝ) ^ k := by
    rw [← infoSets_mul_factorial G, Nat.card_congr (orderedNonzeroEquiv c k)]
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hsize) _) (basisDensity_nonneg k))
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  calc
    (infoSets G : ℝ) ≤ basisDensity k * (n : ℝ) ^ k / (k.factorial : ℝ) :=
      (le_div_iff₀ hfac).mpr hcount
    _ = _ := by
      unfold basisDensity pgOrdered pgBases
      rw [div_pow]
      ring

-- Use one column for each pair of a nonzero vector and a copy index.
lemma equality_for_matrix {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hdiv : (2 ^ k - 1) ∣ n) :
    ∃ G : Matrix (Fin k) (Fin n) (ZMod 2), G.rank = k ∧
      (infoSets G : ℝ) = pgBases k * ((n : ℝ) / ((2 : ℝ) ^ k - 1)) ^ k := by
  classical
  obtain ⟨r, hr⟩ := hdiv
  have hrpos : 0 < r := Nat.pos_of_ne_zero (fun hz => by
    rw [hz, mul_zero] at hr
    omega)
  let e : Fin n ≃ {x : BinarySpace k // x ≠ 0} × Fin r :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, nonzero_card (binarySpace_finrank k), Fintype.card_fin,
        Fintype.card_fin, ← hr])
  let G : Matrix (Fin k) (Fin n) (ZMod 2) := fun i j => (e j).1.val i
  refine ⟨G, ?_, ?_⟩
  · have hspan : Submodule.span (ZMod 2) (Set.range G.col) = ⊤ := by
      apply top_unique
      intro x _
      by_cases hx : x = 0
      · rw [hx]
        exact Submodule.zero_mem _
      · apply Submodule.subset_span
        let a : {x : BinarySpace k // x ≠ 0} × Fin r := (⟨x, hx⟩, ⟨0, hrpos⟩)
        refine ⟨e.symm a, ?_⟩
        change (e (e.symm a)).1.val = x
        rw [e.apply_symm_apply]
    rw [Matrix.rank_eq_finrank_span_cols, hspan, finrank_top, binarySpace_finrank]
  · have hcount : (Nat.card (Ordered G.transpose k) : ℝ) = pgOrdered k * (r : ℝ) ^ k := by
      change (Nat.card (Ordered (fun j => (e j).1.val) k) : ℝ) = _
      rw [ordered_repeated e (Subtype.val : {x : BinarySpace k // x ≠ 0} → BinarySpace k) k,
        Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, ordered_nonzero_vectors]
    have hn' : (n : ℝ) / ((2 : ℝ) ^ k - 1) = r := by
      apply (div_eq_iff (nonzero_count_pos k hk).ne').mpr
      rw [hr, Nat.cast_mul, Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))),
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, mul_comm]
    have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    calc
      (infoSets G : ℝ) = (Nat.card (Ordered G.transpose k) : ℝ) / (k.factorial : ℝ) := by
        rw [infoSets_mul_factorial, mul_div_cancel_right₀ _ hfac.ne']
      _ = _ := by
        rw [hcount, hn']
        unfold pgOrdered pgBases
        ring

end InformationSets

theorem OMA.solution : type_of% @OMA.S_mo_234811.main := by
  intro n k hk hkn
  exact ⟨fun G _ => InformationSets.bound_for_matrix G,
    InformationSets.equality_for_matrix hk hkn⟩
