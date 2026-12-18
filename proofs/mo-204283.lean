import OMAStatements.S_mo_204283
import Mathlib

namespace MO204283Proof

open Filter Topology OMA.S_mo_204283

/-! ### Part 1: Whitley proof of Phillips theorem (no bounded projection from l^infty to c_0) -/

abbrev LInf := BoundedContinuousFunction ℕ ℂ

private lemma eval_sum_smul {ι : Type*} (F : Finset ι) (c : ι → ℂ) (f : ι → LInf) (n : ℕ) :
    (∑ a ∈ F, c a • f a) n = ∑ a ∈ F, c a * f a n := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons, BoundedContinuousFunction.coe_add, Pi.add_apply,
      BoundedContinuousFunction.coe_smul, smul_eq_mul, ih]

private def enc : List Bool → ℕ
  | [] => 0
  | false :: bs => 2 * enc bs + 1
  | true :: bs => 2 * enc bs + 2

private lemma enc_injective : Function.Injective enc := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      cases b <;> simp [enc] at h
  | cons b₁ bs₁ ih =>
    cases l₂ with
    | nil =>
      cases b₁ <;> simp [enc] at h
    | cons b₂ bs₂ =>
      cases b₁ <;> cases b₂ <;> simp [enc] at h
      · exact congrArg (false :: ·) (ih (by omega))
      · omega
      · omega
      · exact congrArg (true :: ·) (ih (by omega))

private def pref (α : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => α k :: pref α k

private lemma pref_length (α : ℕ → Bool) (k : ℕ) : (pref α k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pref, ih]

private lemma pref_eq_of_lt {α β : ℕ → Bool} {k : ℕ} (h : pref α k = pref β k) :
    ∀ m < k, α m = β m := by
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    simp [pref] at h
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact ih h.2 m hlt
    · exact h.1

private def Sset (α : ℕ → Bool) : Set ℕ :=
  Set.range (fun k => enc (pref α k))

private lemma Sset_infinite (α : ℕ → Bool) : (Sset α).Infinite := by
  apply Set.infinite_range_of_injective
  intro k₁ k₂ h
  have hp : pref α k₁ = pref α k₂ := enc_injective h
  have hl := congrArg List.length hp
  simpa [pref_length] using hl

private lemma Sset_inter_finite {α β : ℕ → Bool} (hne : α ≠ β) :
    (Sset α ∩ Sset β).Finite := by
  have hex : ∃ m : ℕ, α m ≠ β m := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨m, hm⟩
  have hsub : Sset α ∩ Sset β ⊆ (Finset.range (m + 1) : Set ℕ).image (fun k => enc (pref α k)) := by
    rintro n ⟨⟨k, rfl⟩, ⟨l, hl⟩⟩
    have hp : pref α k = pref β l := enc_injective hl.symm
    have hkl : k = l := by
      have hlen := congrArg List.length hp
      simpa [pref_length] using hlen
    subst hkl
    have hle : k ≤ m := by
      by_contra hgt
      push Not at hgt
      exact hm (pref_eq_of_lt hp m hgt)
    exact ⟨k, by simp [Nat.lt_succ_of_le hle], rfl⟩
  exact ((Finset.range (m + 1)).finite_toSet.image _).subset hsub

private noncomputable def ind (A : Set ℕ) : LInf := by
  classical
  exact BoundedContinuousFunction.ofNormedAddCommGroup
    (fun n : ℕ => if n ∈ A then (1 : ℂ) else 0)
    continuous_of_discreteTopology 1
    (fun n => by split_ifs <;> simp)

private lemma ind_apply (A : Set ℕ) (n : ℕ) :
    ind A n = @ite ℂ (n ∈ A) (Classical.propDecidable _) 1 0 := rfl

private lemma ind_tendsto_zero_of_finite {A : Set ℕ} (hA : A.Finite) :
    Tendsto (fun n : ℕ => ind A n) atTop (nhds 0) := by
  classical
  obtain ⟨N, hN⟩ := hA.bddAbove
  refine tendsto_atTop_of_eventually_const (i₀ := N + 1) ?_
  intro n hn
  have hnot : n ∉ A := fun hmem => by
    have := hN hmem
    omega
  simp [ind_apply, hnot]

private lemma ind_sub_ind_diff (A D : Set ℕ) :
    ind A - ind (A \ D) = ind (A ∩ D) := by
  classical
  ext n
  simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, ind_apply]
  by_cases hA : n ∈ A <;> by_cases hD : n ∈ D <;> simp [hA, hD]

private lemma norm_sum_smul_ind_le_one {ι : Type*} (F : Finset ι)
    (A : ι → Set ℕ) (c : ι → ℂ)
    (hdisj : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (A a) (A b))
    (hc : ∀ a ∈ F, ‖c a‖ ≤ 1) :
    ‖∑ a ∈ F, c a • ind (A a)‖ ≤ 1 := by
  classical
  rw [BoundedContinuousFunction.norm_le zero_le_one]
  intro n
  rw [eval_sum_smul]
  by_cases hex : ∃ a ∈ F, n ∈ A a
  · rcases hex with ⟨a₀, ha₀F, hn₀⟩
    have hsingle : ∑ a ∈ F, c a * ind (A a) n = c a₀ * ind (A a₀) n := by
      refine Finset.sum_eq_single a₀ ?_ (fun h => absurd ha₀F h)
      intro a ha hne
      have hnot : n ∉ A a := Set.disjoint_left.mp (hdisj a₀ ha₀F a ha hne.symm) hn₀
      simp [ind_apply, hnot]
    rw [hsingle]
    simp only [ind_apply, if_pos hn₀, mul_one]
    exact hc a₀ ha₀F
  · push Not at hex
    have hzero : ∑ a ∈ F, c a * ind (A a) n = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      simp [ind_apply, hex a ha]
    rw [hzero, norm_zero]
    exact zero_le_one

private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro hc
  have : Nonempty (ℕ → Bool) := ⟨fun _ => false⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  let g : ℕ → Bool := fun n => !(f n n)
  obtain ⟨k, hk⟩ := hf g
  have hk' : f k k = !(f k k) := congrFun hk k
  cases h : f k k <;> simp [h] at hk'

private lemma no_proj_c0 (P : LInf →L[ℂ] LInf)
    (hRange : ∀ y : LInf, Tendsto (fun n : ℕ => P y n) atTop (nhds 0))
    (hFix : ∀ y : LInf, Tendsto (fun n : ℕ => y n) atTop (nhds 0) → P y = y) :
    False := by
  classical
  let Q : LInf →L[ℂ] LInf := ContinuousLinearMap.id ℂ LInf - P
  have hQ_zero : ∀ y : LInf, Tendsto (fun n : ℕ => y n) atTop (nhds 0) → Q y = 0 := by
    intro y hy
    change y - P y = 0
    rw [hFix y hy, sub_self]
  let U : ℕ → Set (ℕ → Bool) := fun n => {α | (1 / 2 : ℝ) ≤ ‖Q (ind (Sset α)) n‖}
  have hCover : (⋃ n : ℕ, U n) = Set.univ := by
    ext α
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hP0 := Metric.tendsto_atTop.mp (hRange (ind (Sset α))) (1 / 2) (by norm_num)
    rcases hP0 with ⟨N, hN⟩
    have hInf := Sset_infinite α
    have hne : (Sset α \ (Finset.range N : Set ℕ)).Nonempty :=
      (hInf.sdiff (Finset.range N).finite_toSet).nonempty
    rcases hne with ⟨n, hnS, hnN⟩
    have hge : N ≤ n := by
      simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hnN
      exact hnN
    have hPn : ‖P (ind (Sset α)) n‖ < 1 / 2 := by
      simpa [dist_zero_right] using hN n hge
    refine ⟨n, ?_⟩
    show (1 / 2 : ℝ) ≤ ‖Q (ind (Sset α)) n‖
    have hQn : Q (ind (Sset α)) n = (1 : ℂ) - P (ind (Sset α)) n := by
      change (ind (Sset α) - P (ind (Sset α))) n = (1 : ℂ) - P (ind (Sset α)) n
      simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, ind_apply, if_pos hnS]
    rw [hQn]
    have htr : (1 : ℝ) - ‖P (ind (Sset α)) n‖ ≤ ‖(1 : ℂ) - P (ind (Sset α)) n‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (P (ind (Sset α)) n)
    linarith
  have hU_fin : ∀ n : ℕ, (U n).Finite := by
    intro n
    by_contra hInf
    set K : ℕ := Nat.floor (2 * ‖Q‖) + 1
    obtain ⟨F, hFU, hFcard⟩ := Set.Infinite.exists_subset_card_eq hInf K
    let D : Set ℕ := ⋃ α ∈ F, ⋃ β ∈ F, if α = β then (∅ : Set ℕ) else Sset α ∩ Sset β
    have hD_fin : D.Finite := by
      refine F.finite_toSet.biUnion fun α _ => F.finite_toSet.biUnion fun β _ => ?_
      split_ifs with h
      · exact Set.finite_empty
      · exact Sset_inter_finite h
    let S' : (ℕ → Bool) → Set ℕ := fun α => Sset α \ D
    have hQ_eq : ∀ α ∈ F, Q (ind (S' α)) = Q (ind (Sset α)) := by
      intro α _
      have hsub : ind (Sset α) - ind (S' α) = ind (Sset α ∩ D) := ind_sub_ind_diff (Sset α) D
      have hfin : (Sset α ∩ D).Finite := hD_fin.subset Set.inter_subset_right
      have hz : Q (ind (Sset α) - ind (S' α)) = 0 := by
        rw [hsub]
        exact hQ_zero _ (ind_tendsto_zero_of_finite hfin)
      rw [map_sub, sub_eq_zero] at hz
      exact hz.symm
    have hdisj : ∀ α ∈ F, ∀ β ∈ F, α ≠ β → Disjoint (S' α) (S' β) := by
      intro α hα β hβ hne
      rw [Set.disjoint_left]
      intro j hjα hjβ
      have hjD : j ∈ D := by
        simp only [D, Set.mem_iUnion]
        exact ⟨α, hα, β, hβ, by rw [if_neg hne]; exact ⟨hjα.1, hjβ.1⟩⟩
      exact hjα.2 hjD
    let c : (ℕ → Bool) → ℂ := fun α =>
      if Q (ind (Sset α)) n = 0 then 0
      else (starRingEnd ℂ (Q (ind (Sset α)) n)) / (‖Q (ind (Sset α)) n‖ : ℂ)
    have hc_norm : ∀ α ∈ F, ‖c α‖ ≤ 1 := by
      intro α _
      simp only [c]
      split_ifs with hz
      · simp
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hz)]
    have hc_mul : ∀ α ∈ F, c α * Q (ind (Sset α)) n = (‖Q (ind (Sset α)) n‖ : ℂ) := by
      intro α _
      simp only [c]
      split_ifs with hz
      · simp [hz]
      · have hmul : starRingEnd ℂ (Q (ind (Sset α)) n) * Q (ind (Sset α)) n =
            ((‖Q (ind (Sset α)) n‖ : ℂ) ^ 2) := by
          rw [Complex.conj_mul']
        rw [div_mul_eq_mul_div, hmul, sq, mul_div_cancel_right₀]
        exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    let y : LInf := ∑ α ∈ F, c α • ind (S' α)
    have hy_norm : ‖y‖ ≤ 1 := norm_sum_smul_ind_le_one F S' c hdisj hc_norm
    have hQy_eval : Q y n = ((∑ α ∈ F, ‖Q (ind (Sset α)) n‖ : ℝ) : ℂ) := by
      have hQy : Q y = ∑ α ∈ F, c α • Q (ind (S' α)) := by
        simp only [y, map_sum, map_smul]
      rw [hQy, eval_sum_smul]
      push_cast
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [hQ_eq α hα, hc_mul α hα]
    have hsum_ge : (F.card : ℝ) * (1 / 2) ≤ ∑ α ∈ F, ‖Q (ind (Sset α)) n‖ := by
      calc (F.card : ℝ) * (1 / 2)
          = ∑ _α ∈ F, (1 / 2 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ α ∈ F, ‖Q (ind (Sset α)) n‖ :=
            Finset.sum_le_sum fun α hα => hFU hα
    have hsum_le : ∑ α ∈ F, ‖Q (ind (Sset α)) n‖ ≤ ‖Q‖ := by
      have hnonneg : 0 ≤ ∑ α ∈ F, ‖Q (ind (Sset α)) n‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      calc ∑ α ∈ F, ‖Q (ind (Sset α)) n‖
          = ‖((∑ α ∈ F, ‖Q (ind (Sset α)) n‖ : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
        _ = ‖Q y n‖ := by rw [← hQy_eval]
        _ ≤ ‖Q y‖ := (Q y).norm_coe_le_norm n
        _ ≤ ‖Q‖ * ‖y‖ := Q.le_opNorm y
        _ ≤ ‖Q‖ * 1 := mul_le_mul_of_nonneg_left hy_norm (norm_nonneg Q)
        _ = ‖Q‖ := mul_one _
    have hK_le : (K : ℝ) ≤ 2 * ‖Q‖ := by
      rw [← hFcard]
      linarith
    have hK_gt : 2 * ‖Q‖ < (K : ℝ) := by
      simp only [K, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one (2 * ‖Q‖)
    linarith
  have hCount_univ : (Set.univ : Set (ℕ → Bool)).Countable := by
    rw [← hCover]
    exact Set.countable_iUnion fun n => (hU_fin n).countable
  exact not_countable_nat_bool (Set.countable_univ_iff.mp hCount_univ)

/-! ### Part 2: The Banach space Z and the isometric right shift B -/

abbrev E := BoundedContinuousFunction (ℕ × ℕ) ℂ

private def ZSub : Submodule ℂ E where
  carrier := {f : E | Tendsto (fun j : ℕ => f (0, j)) atTop (nhds 0)}
  add_mem' {f g} hf hg := by
    simpa [BoundedContinuousFunction.coe_add, Pi.add_apply] using hf.add hg
  zero_mem' := by
    simp
  smul_mem' c {f} hf := by
    simpa [BoundedContinuousFunction.coe_smul, Pi.smul_apply] using hf.const_smul c

private lemma ZSub_isClosed : IsClosed (ZSub : Set E) := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  rw [Metric.mem_closure_iff] at hf
  change Tendsto (fun j : ℕ => f (0, j)) atTop (nhds 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hgZ, hfg⟩ := hf (ε / 2) (half_pos hε)
  have hg0 := Metric.tendsto_atTop.mp hgZ (ε / 2) (half_pos hε)
  rcases hg0 with ⟨J, hJ⟩
  refine ⟨J, fun j hj => ?_⟩
  have h1 : ‖f (0, j) - g (0, j)‖ < ε / 2 := by
    have hle : ‖(f - g) (0, j)‖ ≤ ‖f - g‖ := (f - g).norm_coe_le_norm (0, j)
    have hdist : ‖f - g‖ < ε / 2 := by rwa [← dist_eq_norm]
    exact lt_of_le_of_lt hle hdist
  have h2 : ‖g (0, j)‖ < ε / 2 := by
    simpa [dist_zero_right] using hJ j hj
  rw [dist_zero_right]
  calc ‖f (0, j)‖
      = ‖(f (0, j) - g (0, j)) + g (0, j)‖ := by ring_nf
    _ ≤ ‖f (0, j) - g (0, j)‖ + ‖g (0, j)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

def Z : Type := ↥ZSub

noncomputable instance : NormedAddCommGroup Z := inferInstanceAs (NormedAddCommGroup ↥ZSub)
noncomputable instance : NormedSpace ℂ Z := inferInstanceAs (NormedSpace ℂ ↥ZSub)
instance : CompleteSpace Z := ZSub_isClosed.completeSpace_coe

private def Z.val (z : Z) : E := Subtype.val z

private lemma Z.prop (z : Z) : Tendsto (fun j : ℕ => z.val (0, j)) atTop (nhds 0) := Subtype.property z

private lemma Z.ext {z₁ z₂ : Z} (h : z₁.val = z₂.val) : z₁ = z₂ := Subtype.ext h

private lemma Z.norm_eq (z : Z) : ‖z‖ = ‖z.val‖ := rfl

private lemma Z.val_add (z₁ z₂ : Z) : (z₁ + z₂).val = z₁.val + z₂.val := rfl

private lemma Z.val_smul (c : ℂ) (z : Z) : (c • z).val = c • z.val := rfl

private lemma Z.val_zero : (0 : Z).val = 0 := rfl

private def Z.mk (f : E) (hf : Tendsto (fun j : ℕ => f (0, j)) atTop (nhds 0)) : Z := ⟨f, hf⟩

private lemma Z.mk_val (f : E) (hf : Tendsto (fun j : ℕ => f (0, j)) atTop (nhds 0)) :
    (Z.mk f hf).val = f := rfl

private noncomputable def shiftFun (f : E) : E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : ℕ × ℕ => match p.1 with | 0 => 0 | k + 1 => f (k, p.2))
    continuous_of_discreteTopology ‖f‖
    (fun ⟨k, j⟩ => by
      cases k with
      | zero => simp [norm_nonneg]
      | succ k => exact f.norm_coe_le_norm (k, j))

private lemma shiftFun_zero (f : E) (j : ℕ) : shiftFun f (0, j) = 0 := rfl

private lemma shiftFun_succ (f : E) (k j : ℕ) : shiftFun f (k + 1, j) = f (k, j) := rfl

private lemma shiftFun_norm (f : E) : ‖shiftFun f‖ = ‖f‖ := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.norm_le (norm_nonneg f)]
    intro ⟨k, j⟩
    cases k with
    | zero => simp [shiftFun_zero, norm_nonneg]
    | succ k => exact f.norm_coe_le_norm (k, j)
  · rw [BoundedContinuousFunction.norm_le (norm_nonneg (shiftFun f))]
    intro ⟨k, j⟩
    rw [← shiftFun_succ f k j]
    exact (shiftFun f).norm_coe_le_norm (k + 1, j)

private lemma shiftFun_mem (f : E) :
    Tendsto (fun j : ℕ => shiftFun f (0, j)) atTop (nhds 0) := by
  simp [shiftFun_zero]

private noncomputable def BLM : Z →ₗ[ℂ] Z where
  toFun z := Z.mk (shiftFun z.val) (shiftFun_mem z.val)
  map_add' z₁ z₂ := by
    apply Z.ext
    ext ⟨k, j⟩
    cases k with
    | zero => simp [Z.mk_val, Z.val_add, shiftFun_zero]
    | succ k => simp [Z.mk_val, Z.val_add, shiftFun_succ]
  map_smul' c z := by
    apply Z.ext
    ext ⟨k, j⟩
    cases k with
    | zero => simp [Z.mk_val, Z.val_smul, shiftFun_zero]
    | succ k => simp [Z.mk_val, Z.val_smul, shiftFun_succ]

private noncomputable def B : Z →L[ℂ] Z :=
  BLM.mkContinuous 1 fun z => by
    rw [one_mul, Z.norm_eq, Z.norm_eq]
    exact (shiftFun_norm z.val).le

private lemma B_val (z : Z) : (B z).val = shiftFun z.val := rfl

private lemma B_norm (z : Z) : ‖B z‖ = ‖z‖ := by
  rw [Z.norm_eq, Z.norm_eq, B_val]
  exact shiftFun_norm z.val

private lemma B_pow_norm (n : ℕ) (z : Z) : ‖(B ^ n) z‖ = ‖z‖ := by
  induction n with
  | zero =>
    change ‖(1 : Z →L[ℂ] Z) z‖ = ‖z‖
    rfl
  | succ n ih =>
    rw [pow_succ']
    change ‖B ((B ^ n) z)‖ = ‖z‖
    rw [B_norm, ih]

/-! ### Part 3: No bounded left inverse for B -/

private noncomputable def ι₁Fun (y : LInf) : E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : ℕ × ℕ => if p.1 = 1 then y p.2 else 0)
    continuous_of_discreteTopology ‖y‖
    (fun ⟨k, j⟩ => by
      dsimp only
      split_ifs
      · exact y.norm_coe_le_norm j
      · simp [norm_nonneg])

private lemma ι₁Fun_apply (y : LInf) (k j : ℕ) :
    ι₁Fun y (k, j) = if k = 1 then y j else 0 := rfl

private lemma ι₁Fun_mem (y : LInf) :
    Tendsto (fun j : ℕ => ι₁Fun y (0, j)) atTop (nhds 0) := by
  simp [ι₁Fun_apply]

private noncomputable def ι₁LM : LInf →ₗ[ℂ] Z where
  toFun y := Z.mk (ι₁Fun y) (ι₁Fun_mem y)
  map_add' y₁ y₂ := by
    apply Z.ext
    ext ⟨k, j⟩
    simp only [Z.mk_val, Z.val_add, BoundedContinuousFunction.coe_add, Pi.add_apply, ι₁Fun_apply]
    split_ifs <;> simp
  map_smul' c y := by
    apply Z.ext
    ext ⟨k, j⟩
    simp only [RingHom.id_apply, Z.mk_val, Z.val_smul, BoundedContinuousFunction.coe_smul,
      ι₁Fun_apply]
    split_ifs <;> simp

private noncomputable def ι₁ : LInf →L[ℂ] Z :=
  ι₁LM.mkContinuous 1 fun y => by
    rw [one_mul, Z.norm_eq]
    rw [BoundedContinuousFunction.norm_le (norm_nonneg y)]
    intro ⟨k, j⟩
    change ‖ι₁Fun y (k, j)‖ ≤ ‖y‖
    rw [ι₁Fun_apply]
    split_ifs
    · exact y.norm_coe_le_norm j
    · simp [norm_nonneg]

private lemma ι₁_val (y : LInf) : (ι₁ y).val = ι₁Fun y := rfl

private noncomputable def π₀Fun (z : Z) : LInf :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun j : ℕ => z.val (0, j))
    continuous_of_discreteTopology ‖z‖
    (fun j => z.val.norm_coe_le_norm (0, j))

private lemma π₀Fun_apply (z : Z) (j : ℕ) : π₀Fun z j = z.val (0, j) := rfl

private noncomputable def π₀LM : Z →ₗ[ℂ] LInf where
  toFun := π₀Fun
  map_add' z₁ z₂ := by
    ext j
    simp only [π₀Fun_apply, Z.val_add, BoundedContinuousFunction.coe_add, Pi.add_apply]
  map_smul' c z := by
    ext j
    simp only [RingHom.id_apply, π₀Fun_apply, Z.val_smul, BoundedContinuousFunction.coe_smul]

private noncomputable def π₀ : Z →L[ℂ] LInf :=
  π₀LM.mkContinuous 1 fun z => by
    rw [one_mul]
    rw [BoundedContinuousFunction.norm_le (norm_nonneg z)]
    intro j
    change ‖z.val (0, j)‖ ≤ ‖z.val‖
    exact z.val.norm_coe_le_norm (0, j)

private lemma π₀_apply (z : Z) (j : ℕ) : π₀ z j = z.val (0, j) := rfl

private noncomputable def ι₀Fun (y : LInf) : E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : ℕ × ℕ => if p.1 = 0 then y p.2 else 0)
    continuous_of_discreteTopology ‖y‖
    (fun ⟨k, j⟩ => by
      dsimp only
      split_ifs
      · exact y.norm_coe_le_norm j
      · simp [norm_nonneg])

private lemma ι₀Fun_apply (y : LInf) (k j : ℕ) :
    ι₀Fun y (k, j) = if k = 0 then y j else 0 := rfl

private noncomputable def ι₀ (y : LInf) (hy : Tendsto (fun j : ℕ => y j) atTop (nhds 0)) : Z :=
  Z.mk (ι₀Fun y) (by simpa [ι₀Fun_apply] using hy)

private lemma ι₀_val (y : LInf) (hy : Tendsto (fun j : ℕ => y j) atTop (nhds 0)) :
    (ι₀ y hy).val = ι₀Fun y := rfl

private lemma B_ι₀ (y : LInf) (hy : Tendsto (fun j : ℕ => y j) atTop (nhds 0)) :
    B (ι₀ y hy) = ι₁ y := by
  apply Z.ext
  ext ⟨k, j⟩
  rw [B_val, ι₀_val, ι₁_val]
  cases k with
  | zero =>
    rw [shiftFun_zero, ι₁Fun_apply]
    simp
  | succ k =>
    rw [shiftFun_succ, ι₀Fun_apply, ι₁Fun_apply]
    cases k <;> simp

private lemma π₀_ι₀ (y : LInf) (hy : Tendsto (fun j : ℕ => y j) atTop (nhds 0)) :
    π₀ (ι₀ y hy) = y := by
  ext j
  rw [π₀_apply, ι₀_val, ι₀Fun_apply]
  simp

private lemma no_left_inv_B (A : Z →L[ℂ] Z) (hAB : ∀ w : Z, A (B w) = w) : False := by
  let P : LInf →L[ℂ] LInf := π₀.comp (A.comp ι₁)
  refine no_proj_c0 P ?_ ?_
  · intro y
    have hP : (fun n : ℕ => P y n) = (fun n : ℕ => (A (ι₁ y)).val (0, n)) := rfl
    rw [hP]
    exact (A (ι₁ y)).prop
  · intro y hy
    change π₀ (A (ι₁ y)) = y
    rw [← B_ι₀ y hy, hAB (ι₀ y hy), π₀_ι₀ y hy]

/-! ### Part 4: The counterexample operator T on X = Z × Z -/

private noncomputable def T : (Z × Z) →L[ℂ] (Z × Z) :=
  (ContinuousLinearMap.snd ℂ Z Z).prod (B.comp (ContinuousLinearMap.snd ℂ Z Z))

private lemma T_apply (z w : Z) : T (z, w) = (w, B w) := rfl

private lemma T_pow_succ (n : ℕ) (z w : Z) :
    (T ^ (n + 1)) (z, w) = ((B ^ n) w, (B ^ (n + 1)) w) := by
  induction n with
  | zero =>
    rw [pow_one, pow_zero, pow_one]
    exact T_apply z w
  | succ n ih =>
    rw [pow_succ']
    change T ((T ^ (n + 1)) (z, w)) = ((B ^ (n + 1)) w, (B ^ (n + 2)) w)
    rw [ih, T_apply]
    congr 1
    rw [pow_succ' B (n + 1)]
    rfl

private lemma norm_T_pow_succ (n : ℕ) (z w : Z) :
    ‖(T ^ (n + 1)) (z, w)‖ = ‖w‖ := by
  rw [T_pow_succ, Prod.norm_def, B_pow_norm, B_pow_norm, max_self]

private lemma isBoundedBelow_of_norm_ge {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] (S : Y →L[ℂ] Y) {c : ℝ} (hc : 0 < c)
    (hge : ∀ y : Y, c * ‖y‖ ≤ ‖S y‖) : IsBoundedBelow S := by
  refine ⟨?_, ?_⟩
  · intro y₁ y₂ h
    have h0 : c * ‖y₁ - y₂‖ ≤ 0 := by
      have := hge (y₁ - y₂)
      simpa [map_sub, h] using this
    have hnorm : ‖y₁ - y₂‖ ≤ 0 := le_of_mul_le_mul_left (by simpa using h0) hc
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  · apply IsSeqClosed.isClosed
    intro u y hu hlim
    choose x hx using hu
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have huC := Metric.cauchySeq_iff.mp hlim.cauchySeq (c * ε) (mul_pos hc hε)
      rcases huC with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 : c * dist (x m) (x n) ≤ dist (u m) (u n) := by
        rw [dist_eq_norm, dist_eq_norm, ← hx m, ← hx n, ← map_sub]
        exact hge (x m - x n)
      have h2 : dist (u m) (u n) < c * ε := hN m hm n hn
      exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2) hc.le
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hSx : Tendsto (fun n => S (x n)) atTop (nhds (S x₀)) :=
      (S.continuous.tendsto x₀).comp hx₀
    have hSu : Tendsto (fun n => S (x n)) atTop (nhds y) := by
      simpa [hx] using hlim
    exact ⟨x₀, tendsto_nhds_unique hSx hSu⟩

private lemma zero_mem_approxPointSpectrum : (0 : ℂ) ∈ approxPointSpectrum T := by
  intro hBB
  let f₀ : E := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : ℕ × ℕ => if p = (0, 0) then (1 : ℂ) else 0)
    continuous_of_discreteTopology 1
    (fun p => by split_ifs <;> simp)
  have hf₀_mem : Tendsto (fun j : ℕ => f₀ (0, j)) atTop (nhds 0) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun j hj => ?_
    have hne : j ≠ 0 := by omega
    change (if ((0 : ℕ), j) = (0, 0) then (1 : ℂ) else 0) = 0
    simp [hne]
  let z₀ : Z := Z.mk f₀ hf₀_mem
  have hz₀_ne : z₀ ≠ 0 := by
    intro h
    have hval : z₀.val (0, 0) = (0 : Z).val (0, 0) := congrArg (fun z : Z => z.val (0, 0)) h
    have h1 : z₀.val (0, 0) = (1 : ℂ) := by
      change (if ((0 : ℕ), (0 : ℕ)) = (0, 0) then (1 : ℂ) else 0) = 1
      simp
    have h0 : (0 : Z).val (0, 0) = (0 : ℂ) := rfl
    rw [h1, h0] at hval
    exact one_ne_zero hval
  have heq : (T - (0 : ℂ) • ContinuousLinearMap.id ℂ (Z × Z)) (z₀, 0) =
      (T - (0 : ℂ) • ContinuousLinearMap.id ℂ (Z × Z)) (0, 0) := by
    change T (z₀, 0) - (0 : ℂ) • (z₀, 0) = T (0, 0) - (0 : ℂ) • (0, 0)
    simp only [zero_smul, sub_zero, T_apply, map_zero]
  have hpair := hBB.1 heq
  exact hz₀_ne (congrArg Prod.fst hpair)

private lemma zero_isIsolated : IsIsolatedIn (0 : ℂ) (approxPointSpectrum T) := by
  refine ⟨zero_mem_approxPointSpectrum, 1, zero_lt_one, ?_⟩
  intro μ hμ hlt
  rw [sub_zero] at hlt
  by_contra hne
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hne
  have h1m : 0 < 1 - ‖μ‖ := sub_pos.mpr hlt
  have h2m : 0 < 2 - ‖μ‖ := by linarith
  let c : ℝ := ‖μ‖ * (1 - ‖μ‖) / (2 - ‖μ‖)
  have hc : 0 < c := div_pos (mul_pos hμ_pos h1m) h2m
  have hBB : IsBoundedBelow (T - μ • ContinuousLinearMap.id ℂ (Z × Z)) := by
    refine isBoundedBelow_of_norm_ge _ hc ?_
    intro ⟨z, w⟩
    set M : ℝ := ‖(T - μ • ContinuousLinearMap.id ℂ (Z × Z)) (z, w)‖
    have hM_def : M = max ‖w - μ • z‖ ‖B w - μ • w‖ := by
      change ‖(w - μ • z, B w - μ • w)‖ = max ‖w - μ • z‖ ‖B w - μ • w‖
      exact Prod.norm_def _
    have hM1 : ‖w - μ • z‖ ≤ M := by rw [hM_def]; exact le_max_left _ _
    have hM2 : ‖B w - μ • w‖ ≤ M := by rw [hM_def]; exact le_max_right _ _
    have hM_nonneg : 0 ≤ M := norm_nonneg _
    have hw_bound : (1 - ‖μ‖) * ‖w‖ ≤ M := by
      have h1 : ‖B w‖ - ‖μ • w‖ ≤ ‖B w - μ • w‖ := norm_sub_norm_le _ _
      rw [B_norm, norm_smul] at h1
      linarith
    have hz_bound : ‖μ‖ * ‖z‖ - ‖w‖ ≤ M := by
      have h1 : ‖μ • z‖ - ‖w‖ ≤ ‖μ • z - w‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev, norm_smul] at h1
      linarith
    have hz_mul : ‖μ‖ * (1 - ‖μ‖) * ‖z‖ ≤ (2 - ‖μ‖) * M := by nlinarith
    have hw_mul : ‖μ‖ * (1 - ‖μ‖) * ‖w‖ ≤ (2 - ‖μ‖) * M := by nlinarith [norm_nonneg w]
    have hmax : ‖μ‖ * (1 - ‖μ‖) * max ‖z‖ ‖w‖ ≤ (2 - ‖μ‖) * M := by
      rw [mul_max_of_nonneg _ _ (mul_nonneg hμ_pos.le h1m.le)]
      exact max_le hz_mul hw_mul
    change c * max ‖z‖ ‖w‖ ≤ M
    rw [div_mul_eq_mul_div, div_le_iff₀ h2m]
    linarith
  exact hμ hBB

/-! ### Part 5: Refuting HasDecomp T -/

private lemma restrict_pow_val {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (S : Y →L[ℂ] Y) (M : Submodule ℂ Y) (hM : ∀ y ∈ M, S y ∈ M) (n : ℕ) (x : M) :
    (((restrict S M hM) ^ n) x : Y) = (S ^ n) (x : Y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change S (((restrict S M hM) ^ n) x : Y) = S ((S ^ n) (x : Y))
    rw [ih]

private lemma not_hasDecomp_T : ¬ HasDecomp (T - (0 : ℂ) • ContinuousLinearMap.id ℂ (Z × Z)) := by
  have hT0 : T - (0 : ℂ) • ContinuousLinearMap.id ℂ (Z × Z) = T := by
    rw [zero_smul, sub_zero]
  rw [hT0]
  rintro ⟨X₁, X₂, _, hX₂_closed, hCompl, h₁, h₂, hQuasi, hBB⟩
  -- Step 1: Every (z, w) ∈ X₁ has w = 0
  have hX₁_snd : ∀ x ∈ X₁, x.2 = 0 := by
    intro x hx
    rcases x with ⟨z, w⟩
    by_contra hw
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hx_pos : 0 < ‖(z, w)‖ := lt_of_lt_of_le hw_pos (le_max_right _ _)
    let α : ℝ := ‖w‖ / ‖(z, w)‖
    have hα_pos : 0 < α := div_pos hw_pos hx_pos
    let S₁ : X₁ →L[ℂ] X₁ := restrict T X₁ h₁
    have hpow_ge : ∀ n : ℕ, α ≤ ‖S₁ ^ (n + 1)‖ := by
      intro n
      rw [div_le_iff₀ hx_pos]
      have h1 : ‖w‖ = ‖(S₁ ^ (n + 1)) ⟨(z, w), hx⟩‖ := by
        change ‖w‖ = ‖(((S₁ ^ (n + 1)) ⟨(z, w), hx⟩ : X₁) : Z × Z)‖
        rw [restrict_pow_val, norm_T_pow_succ]
      rw [h1]
      exact (S₁ ^ (n + 1)).le_opNorm ⟨(z, w), hx⟩
    have hroot_le : ∀ n : ℕ,
        α ^ (1 / ((n + 1 : ℕ) : ℝ)) ≤ ‖S₁ ^ (n + 1)‖ ^ (1 / ((n + 1 : ℕ) : ℝ)) := by
      intro n
      exact Real.rpow_le_rpow hα_pos.le (hpow_ge n) (by positivity)
    have hTendsto_lhs : Tendsto (fun n : ℕ => α ^ (1 / ((n + 1 : ℕ) : ℝ))) atTop (nhds 1) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        simpa [one_div, Function.comp_def] using
          (tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop).comp
              (tendsto_add_atTop_nat 1)))
      have hcont : ContinuousAt (fun t : ℝ => α ^ t) 0 :=
        Real.continuousAt_const_rpow hα_pos.ne'
      have hcomp := hcont.tendsto.comp hinv
      simpa [Function.comp_def, Real.rpow_zero] using hcomp
    have hTendsto_rhs :
        Tendsto (fun n : ℕ => ‖S₁ ^ (n + 1)‖ ^ (1 / ((n + 1 : ℕ) : ℝ))) atTop (nhds 0) :=
      hQuasi.comp (tendsto_add_atTop_nat 1)
    have hle : (1 : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto hTendsto_lhs hTendsto_rhs (Eventually.of_forall hroot_le)
    linarith
  -- Step 2: Every (z, 0) belongs to X₁
  have hZ0_mem : ∀ z : Z, (z, 0) ∈ X₁ := by
    intro z
    have hmem : (z, 0) ∈ X₁ ⊔ X₂ := by
      rw [hCompl.sup_eq_top]
      trivial
    obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := Submodule.mem_sup.mp hmem
    have hx₁_snd : x₁.2 = 0 := hX₁_snd x₁ hx₁
    have hx₂_snd : x₂.2 = 0 := by
      have h2 := congrArg Prod.snd hsum
      simp [hx₁_snd] at h2
      exact h2
    have hTx₂ : restrict T X₂ h₂ ⟨x₂, hx₂⟩ = restrict T X₂ h₂ 0 := by
      apply Subtype.ext
      change T x₂ = T 0
      rcases x₂ with ⟨z₂, w₂⟩
      simp only at hx₂_snd
      subst hx₂_snd
      simp [T_apply]
    have hx₂_zero : x₂ = 0 := congrArg Subtype.val (hBB.1 hTx₂)
    rw [← hsum, hx₂_zero, add_zero]
    exact hx₁
  -- Step 3: For each w ∈ Z, there is a unique z ∈ Z with (z, w) ∈ X₂
  have hExUniq : ∀ w : Z, ∃! z : Z, (z, w) ∈ X₂ := by
    intro w
    have hmem : (0, w) ∈ X₁ ⊔ X₂ := by
      rw [hCompl.sup_eq_top]
      trivial
    obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := Submodule.mem_sup.mp hmem
    have hx₁_snd : x₁.2 = 0 := hX₁_snd x₁ hx₁
    have hx₂_snd : x₂.2 = w := by
      have h2 := congrArg Prod.snd hsum
      simp [hx₁_snd] at h2
      exact h2
    refine ⟨x₂.1, ?_, ?_⟩
    · rcases x₂ with ⟨z₂, w₂⟩
      simp only at hx₂_snd
      subst hx₂_snd
      exact hx₂
    · intro z hz
      have hdiff_X₂ : (z - x₂.1, 0) ∈ X₂ := by
        have hx₂' : (x₂.1, w) ∈ X₂ := by
          rcases x₂ with ⟨z₂, w₂⟩
          simp only at hx₂_snd
          subst hx₂_snd
          exact hx₂
        simpa using X₂.sub_mem hz hx₂'
      have hdiff_X₁ : (z - x₂.1, 0) ∈ X₁ := hZ0_mem (z - x₂.1)
      have hdiff_zero : (z - x₂.1, (0 : Z)) = (0, 0) := by
        have hbot : (z - x₂.1, (0 : Z)) ∈ X₁ ⊓ X₂ := ⟨hdiff_X₁, hdiff_X₂⟩
        rw [hCompl.inf_eq_bot] at hbot
        exact (Submodule.mem_bot ℂ).mp hbot
      exact sub_eq_zero.mp (congrArg Prod.fst hdiff_zero)
  -- Step 4: X₂ is the graph of a bounded linear left inverse A of B
  let A_fun : Z → Z := fun w => (hExUniq w).choose
  have hA_mem : ∀ w : Z, (A_fun w, w) ∈ X₂ := fun w => (hExUniq w).choose_spec.1
  have hA_uniq : ∀ w z : Z, (z, w) ∈ X₂ → z = A_fun w :=
    fun w z hz => (hExUniq w).choose_spec.2 z hz
  let A_lin : Z →ₗ[ℂ] Z :=
    { toFun := A_fun
      map_add' := fun w₁ w₂ => by
        have hadd : (A_fun w₁ + A_fun w₂, w₁ + w₂) ∈ X₂ :=
          X₂.add_mem (hA_mem w₁) (hA_mem w₂)
        exact (hA_uniq (w₁ + w₂) (A_fun w₁ + A_fun w₂) hadd).symm
      map_smul' := fun c w => by
        have hsmul : (c • A_fun w, c • w) ∈ X₂ :=
          X₂.smul_mem c (hA_mem w)
        exact (hA_uniq (c • w) (c • A_fun w) hsmul).symm }
  have hA_closed_graph : IsClosed (A_lin.graph : Set (Z × Z)) := by
    have hgraph_eq : (A_lin.graph : Set (Z × Z)) = Prod.swap ⁻¹' (X₂ : Set (Z × Z)) := by
      ext ⟨w, z⟩
      simp only [LinearMap.mem_graph_iff, SetLike.mem_coe, Set.mem_preimage, Prod.swap_prod_mk]
      constructor
      · intro h
        rw [h]
        exact hA_mem w
      · intro h
        exact hA_uniq w z h
    rw [hgraph_eq]
    exact hX₂_closed.preimage continuous_swap
  let A : Z →L[ℂ] Z :=
    { toLinearMap := A_lin
      cont := A_lin.continuous_of_isClosed_graph hA_closed_graph }
  have hAB : ∀ w : Z, A (B w) = w := by
    intro w
    have hTw : T (A_fun w, w) ∈ X₂ := h₂ (A_fun w, w) (hA_mem w)
    rw [T_apply] at hTw
    exact (hA_uniq (B w) w hTw).symm
  exact no_left_inv_B A hAB

end MO204283Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204283.main) := by
  intro h
  have hT := h (MO204283Proof.Z × MO204283Proof.Z) MO204283Proof.T 0
    MO204283Proof.zero_mem_approxPointSpectrum
  exact MO204283Proof.not_hasDecomp_T (hT.mp MO204283Proof.zero_isIsolated)
