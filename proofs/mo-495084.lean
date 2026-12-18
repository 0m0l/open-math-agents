import OMAStatements.S_mo_495084
import Mathlib

namespace OMA.S_mo_495084

open MatrixAnswer MatrixRankCounts GrassmannIncidence GrassmannDesign
open Module Finset

private lemma card_subtype_add_compl {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Fintype.card {x : α // ¬ P x} + Fintype.card {x : α // P x} = Fintype.card α := by
  have h1 := Fintype.card_subtype_compl P
  have h2 := Fintype.card_subtype_le P
  omega

private lemma card_ne_zero {α : Type*} [Fintype α] [Zero α] [DecidableEq α] :
    Fintype.card {x : α // x ≠ 0} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype]
  have h : Finset.univ.filter (fun x : α => x ≠ 0) = Finset.univ.erase (0 : α) := by
    ext x; simp
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]

private lemma cantelli_fin {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (f : Ω → ℝ) (p v s : ℝ)
    (hΩ : 0 < Fintype.card Ω)
    (hmean : (∑ w : Ω, f w) / (Fintype.card Ω : ℝ) = p)
    (hvar : (∑ w : Ω, (f w - p) ^ 2) / (Fintype.card Ω : ℝ) = v)
    (hs : 0 < s) :
    ((Finset.univ.filter (fun w : Ω => p + s ≤ f w)).card : ℝ) / (Fintype.card Ω : ℝ) ≤
      v / (v + s ^ 2) := by
  have hΩR : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hΩ
  have hv_nn : 0 ≤ v := by
    rw [← hvar]
    exact div_nonneg (Finset.sum_nonneg fun w _ => sq_nonneg _) (le_of_lt hΩR)
  by_cases hv0 : v = 0
  · have hsum0 : ∑ w : Ω, (f w - p) ^ 2 = 0 := by
      rw [hv0] at hvar
      exact (div_eq_zero_iff.mp hvar).resolve_right (ne_of_gt hΩR)
    have hall : ∀ w : Ω, f w = p := fun w => by
      have hw0 : (f w - p) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun u _ => sq_nonneg _).mp hsum0 w (Finset.mem_univ w)
      linarith [sq_eq_zero_iff.mp hw0]
    have hemp : Finset.univ.filter (fun w : Ω => p + s ≤ f w) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _
      rw [hall w]
      linarith
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div, hv0, zero_div]
  · have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv0)
    let a : ℝ := v / s
    have ha_pos : 0 < a := div_pos hv_pos hs
    have hsa_pos : 0 < s + a := by linarith
    have hsum_f : ∑ w : Ω, f w = p * (Fintype.card Ω : ℝ) :=
      (div_eq_iff (ne_of_gt hΩR)).mp hmean
    have hsum_y : ∑ w : Ω, (f w - p) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_f]
      ring
    have hsum_y2 : ∑ w : Ω, (f w - p) ^ 2 = v * (Fintype.card Ω : ℝ) :=
      (div_eq_iff (ne_of_gt hΩR)).mp hvar
    have hsum_shift : ∑ w : Ω, (f w - p + a) ^ 2 = (Fintype.card Ω : ℝ) * (v + a ^ 2) := by
      have : ∀ w : Ω, (f w - p + a) ^ 2 = (f w - p) ^ 2 + 2 * a * (f w - p) + a ^ 2 := fun w => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_y, hsum_y2,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have hle_sum : ((Finset.univ.filter (fun w : Ω => p + s ≤ f w)).card : ℝ) * (s + a) ^ 2 ≤
        ∑ w : Ω, (f w - p + a) ^ 2 := by
      calc ((Finset.univ.filter (fun w : Ω => p + s ≤ f w)).card : ℝ) * (s + a) ^ 2
          = ∑ _w ∈ Finset.univ.filter (fun w : Ω => p + s ≤ f w), (s + a) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w ∈ Finset.univ.filter (fun w : Ω => p + s ≤ f w), (f w - p + a) ^ 2 := by
              refine Finset.sum_le_sum fun w hw => ?_
              have hleW : p + s ≤ f w := (Finset.mem_filter.mp hw).2
              have h1 : s + a ≤ f w - p + a := by linarith
              nlinarith
        _ ≤ ∑ w : Ω, (f w - p + a) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun w => sq_nonneg _
    rw [hsum_shift] at hle_sum
    have hdiv : ((Finset.univ.filter (fun w : Ω => p + s ≤ f w)).card : ℝ) / (Fintype.card Ω : ℝ) ≤
        (v + a ^ 2) / (s + a) ^ 2 := by
      rw [div_le_div_iff₀ hΩR (pow_pos hsa_pos 2)]
      linarith
    have hident : (v + a ^ 2) / (s + a) ^ 2 = v / (v + s ^ 2) := by
      dsimp only [a]
      have hs0 : s ≠ 0 := ne_of_gt hs
      have hvs0 : v + s ^ 2 ≠ 0 := by positivity
      field_simp [hs0, hvs0]
      ring
    linarith

private lemma paley_zygmund_fin {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (f : Ω → ℝ) (p v : ℝ)
    (hΩ : 0 < Fintype.card Ω)
    (hf_nn : ∀ w : Ω, 0 ≤ f w)
    (hmean : (∑ w : Ω, f w) / (Fintype.card Ω : ℝ) = p)
    (hvar : (∑ w : Ω, (f w - p) ^ 2) / (Fintype.card Ω : ℝ) = v)
    (hp : 0 < p) :
    p ^ 2 / (v + p ^ 2) ≤
      ((Finset.univ.filter (fun w : Ω => 0 < f w)).card : ℝ) / (Fintype.card Ω : ℝ) := by
  have hΩR : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hΩ
  have hv_nn : 0 ≤ v := by
    rw [← hvar]
    exact div_nonneg (Finset.sum_nonneg fun w _ => sq_nonneg _) (le_of_lt hΩR)
  have hsum_f : ∑ w : Ω, f w = p * (Fintype.card Ω : ℝ) :=
    (div_eq_iff (ne_of_gt hΩR)).mp hmean
  have hsum_f2 : ∑ w : Ω, (f w) ^ 2 = (Fintype.card Ω : ℝ) * (v + p ^ 2) := by
    have h1 : ∑ w : Ω, (f w - p) ^ 2 = v * (Fintype.card Ω : ℝ) :=
      (div_eq_iff (ne_of_gt hΩR)).mp hvar
    have h2 : ∑ w : Ω, (f w - p) ^ 2 =
        (∑ w : Ω, (f w) ^ 2) - 2 * p * (∑ w : Ω, f w) + (Fintype.card Ω : ℝ) * p ^ 2 := by
      have : ∀ w : Ω, (f w - p) ^ 2 = (f w) ^ 2 - 2 * p * f w + p ^ 2 := fun w => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum_f] at h2
    linarith
  let Spos : Finset Ω := Finset.univ.filter (fun w : Ω => 0 < f w)
  have hsum_on_Spos : ∑ w ∈ Spos, f w = ∑ w : Ω, f w := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw => ?_
    have hnot : ¬ 0 < f w := fun h => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
    linarith [hf_nn w]
  have hcs : (∑ w ∈ Spos, f w * (1 : ℝ)) ^ 2 ≤
      (∑ w ∈ Spos, (f w) ^ 2) * (∑ _w ∈ Spos, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Spos f (fun _ => 1)
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  rw [hsum_on_Spos, hsum_f] at hcs
  have hsub_sq : ∑ w ∈ Spos, (f w) ^ 2 ≤ ∑ w : Ω, (f w) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun w => sq_nonneg _
  have hcs2 : (p * (Fintype.card Ω : ℝ)) ^ 2 ≤
      ((Fintype.card Ω : ℝ) * (v + p ^ 2)) * (Spos.card : ℝ) := by
    have hSnn : (0 : ℝ) ≤ (Spos.card : ℝ) := Nat.cast_nonneg _
    nlinarith [hsum_f2]
  rw [div_le_div_iff₀ (by positivity : 0 < v + p ^ 2) hΩR]
  nlinarith

private lemma bonferroni_fin {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (X : Ω → ℕ) (mu m2 : ℝ)
    (hΩ : 0 < Fintype.card Ω)
    (h1 : (∑ w : Ω, (X w : ℝ)) / (Fintype.card Ω : ℝ) = mu)
    (h2 : (∑ w : Ω, (X w : ℝ) * ((X w : ℝ) - 1)) / (Fintype.card Ω : ℝ) = m2) :
    mu - m2 / 2 ≤ ((Finset.univ.filter (fun w : Ω => 0 < X w)).card : ℝ) / (Fintype.card Ω : ℝ) ∧
    ((Finset.univ.filter (fun w : Ω => 0 < X w)).card : ℝ) / (Fintype.card Ω : ℝ) ≤ mu := by
  have hΩR : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hΩ
  have hhit_sum : ((Finset.univ.filter (fun w : Ω => 0 < X w)).card : ℝ) / (Fintype.card Ω : ℝ) =
      (∑ w : Ω, if 0 < X w then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) := by
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  rw [hhit_sum]
  constructor
  · have hpt : ∀ k : ℕ, (k : ℝ) - (k : ℝ) * ((k : ℝ) - 1) / 2 ≤ if 0 < k then (1 : ℝ) else 0 := by
      intro k
      rcases k with _ | _ | k
      · simp
      · simp
      · rw [if_pos (Nat.succ_pos _)]
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        push_cast
        nlinarith
    have hsum_le : ∑ w : Ω, ((X w : ℝ) - (X w : ℝ) * ((X w : ℝ) - 1) / 2) ≤
        ∑ w : Ω, if 0 < X w then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun w _ => hpt (X w)
    have hdiv_le := div_le_div_of_nonneg_right hsum_le (le_of_lt hΩR)
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, sub_div, div_div, mul_comm (2 : ℝ), ← div_div,
      h1, h2] at hdiv_le
    exact hdiv_le
  · have hpt : ∀ k : ℕ, (if 0 < k then (1 : ℝ) else 0) ≤ (k : ℝ) := by
      intro k
      cases k with
      | zero => simp
      | succ k => simp
    have hsum_le : ∑ w : Ω, (if 0 < X w then (1 : ℝ) else 0) ≤ ∑ w : Ω, (X w : ℝ) :=
      Finset.sum_le_sum fun w _ => hpt (X w)
    have hdiv_le := div_le_div_of_nonneg_right hsum_le (le_of_lt hΩR)
    rw [h1] at hdiv_le
    exact hdiv_le

section FieldHelpers

variable {F : Type*} [Field F] [Finite F]

private lemma card_F_ge_two : 2 ≤ Nat.card F := by
  classical
  let : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

private lemma natCard_eq_pow_finrank {V : Type*} [AddCommGroup V] [Module F V] [Finite V] :
    Nat.card V = Nat.card F ^ Module.finrank F V := by
  classical
  let : Fintype F := Fintype.ofFinite F
  let : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := V)]

private lemma eq_bot_of_finrank_eq_zero {V : Type*} [AddCommGroup V] [Module F V] [Finite V]
    {S : Submodule F V} (h : Module.finrank F S = 0) : S = ⊥ := by
  have hcard : Nat.card S = 1 := by
    rw [natCard_eq_pow_finrank (F := F), h, pow_zero]
  have hss : Subsingleton S := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact (Submodule.eq_bot_iff S).mpr fun x hx => congrArg Subtype.val (hss.elim ⟨x, hx⟩ 0)

private lemma blockSize_mul (k : ℕ) :
    (Nat.card F - 1) * blockSize F k = Nat.card F ^ k - 1 := by
  unfold blockSize
  have hq : 2 ≤ Nat.card F := card_F_ge_two (F := F)
  have hdvd : (Nat.card F - 1) ∣ (Nat.card F ^ k - 1) := by
    have h1 : ((Nat.card F : ℤ) - 1) ∣ ((Nat.card F : ℤ) ^ k - 1 ^ k) :=
      sub_dvd_pow_sub_pow (Nat.card F : ℤ) 1 k
    rw [one_pow] at h1
    have hq1 : 1 ≤ Nat.card F := by omega
    have hqk1 : 1 ≤ Nat.card F ^ k := Nat.one_le_pow k (Nat.card F) (by omega)
    have h2 : (((Nat.card F - 1 : ℕ) : ℤ)) ∣ (((Nat.card F ^ k - 1 : ℕ) : ℤ)) := by
      rw [Nat.cast_sub hq1, Nat.cast_sub hqk1, Nat.cast_pow, Nat.cast_one]
      exact h1
    exact Int.ofNat_dvd.mp h2
  exact Nat.mul_div_cancel' hdvd

private lemma blockSize_pos {k : ℕ} (hk : 0 < k) : 0 < blockSize F k := by
  have hmul := blockSize_mul (F := F) k
  have hq : 2 ≤ Nat.card F := card_F_ge_two (F := F)
  have hpow : 1 < Nat.card F ^ k := one_lt_pow₀ (by omega : 1 < Nat.card F) (Nat.ne_of_gt hk)
  by_contra h0
  have hb0 : blockSize F k = 0 := by omega
  rw [hb0, mul_zero] at hmul
  omega

private lemma blockSize_gt_one {k : ℕ} (hk : 1 < k) : 1 < blockSize F k := by
  have hmul := blockSize_mul (F := F) k
  have hq : 2 ≤ Nat.card F := card_F_ge_two (F := F)
  have hpow : Nat.card F ^ 2 ≤ Nat.card F ^ k := Nat.pow_le_pow_right (by omega) hk
  have h2q : 2 * Nat.card F ≤ Nat.card F ^ 2 := by nlinarith
  have h2 : Nat.card F - 1 < Nat.card F ^ 2 - 1 := by omega
  by_contra hle
  have hb1 : blockSize F k ≤ 1 := by omega
  have : (Nat.card F - 1) * blockSize F k ≤ Nat.card F - 1 := by nlinarith
  omega

private lemma card_linearIndependent (n : ℕ) :
    ∀ m : ℕ, m ≤ n →
      Nat.card {f : Fin m → (Fin n → F) // LinearIndependent F f} =
        ∏ j : Fin m, (Nat.card F ^ n - Nat.card F ^ j.val)
  | 0, _ => by
    have : Unique {f : Fin 0 → (Fin n → F) // LinearIndependent F f} :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
        uniq := fun ⟨f, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i) }
    rw [Nat.card_unique]
    simp
  | m + 1, hmn => by
    classical
    let : Fintype F := Fintype.ofFinite F
    let S := {g : Fin m → (Fin n → F) // LinearIndependent F g}
    let T := {f : Fin (m + 1) → (Fin n → F) // LinearIndependent F f}
    let Fiber (g : S) := {v : Fin n → F // v ∉ Submodule.span F (Set.range g.1)}
    let mapE : (Σ g : S, Fiber g) → T := fun ⟨g, v⟩ =>
      ⟨Fin.snoc g.1 v.1, by
        rw [linearIndependent_iff_notMem_span]
        intro i
        refine Fin.lastCases ?_ ?_ i
        · intro hmem
          apply v.2
          have hsub : (Fin.snoc g.1 v.1) '' (Set.univ \ {Fin.last m} : Set (Fin (m + 1))) ⊆
              Set.range g.1 := by
            rintro _ ⟨j, hj, rfl⟩
            obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj.2
            exact ⟨k, by simp⟩
          have h1 := Submodule.span_mono hsub hmem
          simpa using h1
        · intro j hmem
          have hsub : (Fin.snoc g.1 v.1) '' (Set.univ \ {Fin.castSucc j} : Set (Fin (m + 1))) ⊆
              insert v.1 (g.1 '' (Set.univ \ {j} : Set (Fin m))) := by
            rintro _ ⟨k, hk, rfl⟩
            revert hk
            refine Fin.lastCases ?_ ?_ k
            · intro _; left; simp
            · intro l hl
              right
              refine ⟨l, ⟨Set.mem_univ _, ?_⟩, by simp⟩
              intro hlj
              rw [Set.mem_singleton_iff] at hlj
              apply hl.2
              rw [Set.mem_singleton_iff, hlj]
          have hmem' : g.1 j ∈ Submodule.span F (insert v.1 (g.1 '' (Set.univ \ {j} : Set (Fin m)))) := by
            have h1 := Submodule.span_mono hsub hmem
            simpa using h1
          rw [Submodule.mem_span_insert] at hmem'
          rcases hmem' with ⟨c, w, hw, hcw⟩
          by_cases hc : c = 0
          · rw [hc, zero_smul, zero_add] at hcw
            rw [← hcw] at hw
            exact linearIndependent_iff_notMem_span.mp g.2 j hw
          · have hv_mem : v.1 ∈ Submodule.span F (Set.range g.1) := by
              have h1 : v.1 = c⁻¹ • (g.1 j - w) := by
                have : c • v.1 = g.1 j - w := eq_sub_of_add_eq hcw.symm
                rw [← this, inv_smul_smul₀ hc]
              rw [h1]
              refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩) ?_)
              exact Submodule.span_mono (Set.image_subset_range _ _) hw
            exact v.2 hv_mem⟩
    have hbijE : Function.Bijective mapE := by
      refine ⟨?_, ?_⟩
      · rintro ⟨g1, ⟨v1, hv1⟩⟩ ⟨g2, ⟨v2, hv2⟩⟩ heq
        have hfun : Fin.snoc (α := fun _ => Fin n → F) g1.1 v1 =
            Fin.snoc (α := fun _ => Fin n → F) g2.1 v2 := by
          simpa [mapE] using congrArg Subtype.val heq
        have hg_eq : g1 = g2 := by
          apply Subtype.ext; funext i
          have := congrFun hfun (Fin.castSucc i)
          simpa using this
        subst hg_eq
        have hv_eq : v1 = v2 := by
          have := congrFun hfun (Fin.last m)
          simpa using this
        subst hv_eq
        rfl
      · intro f
        let g : S := ⟨f.1 ∘ Fin.castSucc, f.2.comp Fin.castSucc (Fin.castSucc_injective m)⟩
        let v : Fiber g := ⟨f.1 (Fin.last m), by
          intro hmem
          have hnot := linearIndependent_iff_notMem_span.mp f.2 (Fin.last m)
          apply hnot
          have hsub : Set.range (f.1 ∘ Fin.castSucc) ⊆
              f.1 '' (Set.univ \ {Fin.last m} : Set (Fin (m + 1))) := by
            rintro _ ⟨i, rfl⟩
            exact ⟨Fin.castSucc i, ⟨Set.mem_univ _, Fin.castSucc_ne_last i⟩, rfl⟩
          exact Submodule.span_mono hsub hmem⟩
        refine ⟨⟨g, v⟩, ?_⟩
        apply Subtype.ext; funext i
        refine Fin.lastCases ?_ ?_ i <;> simp [mapE, g, v]
    let e : (Σ g : S, Fiber g) ≃ T := Equiv.ofBijective mapE hbijE
    have hfib : ∀ g : S, Fintype.card (Fiber g) = Nat.card F ^ n - Nat.card F ^ m := by
      intro g
      let U := Submodule.span F (Set.range g.1)
      have hfinU : Module.finrank F U = m := by
        rw [finrank_span_eq_card g.2, Fintype.card_fin]
      have hcardU : Fintype.card {v : Fin n → F // v ∈ U} = Nat.card F ^ m := by
        change Fintype.card U = Nat.card F ^ m
        rw [← Nat.card_eq_fintype_card, natCard_eq_pow_finrank (F := F), hfinU]
      have hcardAll : Fintype.card (Fin n → F) = Nat.card F ^ n := by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]
      have hcomp := card_subtype_add_compl (fun v : Fin n → F => v ∈ U)
      change Fintype.card (Fiber g) + Fintype.card {v : Fin n → F // v ∈ U} = Fintype.card (Fin n → F) at hcomp
      omega
    have hcardT : Nat.card T = Nat.card S * (Nat.card F ^ n - Nat.card F ^ m) := by
      rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hsum : ∑ g : S, Fintype.card (Fiber g) =
          ∑ _g : S, (Nat.card F ^ n - Nat.card F ^ m) :=
        Finset.sum_congr rfl fun g _ => hfib g
      rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    rw [hcardT, card_linearIndependent n m (by omega), Fin.prod_univ_castSucc]
    rfl

private lemma not_deficient_iff_li {n m : ℕ} (A : Mat F n m) :
    ¬ Deficient A ↔ LinearIndependent F (fun j : Fin m => fun i : Fin n => A i j) := by
  unfold Deficient
  rw [not_lt]
  have hle : A.rank ≤ m := by
    have := Matrix.rank_le_card_width A
    simpa using this
  have hrm : m ≤ A.rank ↔ A.rank = m := ⟨fun h => le_antisymm hle h, fun h => le_of_eq h.symm⟩
  rw [hrm]
  have hrk : A.rank + Module.finrank F (LinearMap.ker A.mulVecLin) = m := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    simpa [Matrix.rank, Module.finrank_pi] using h
  have hker0 : A.rank = m ↔ LinearMap.ker A.mulVecLin = ⊥ := by
    constructor
    · intro h
      have hk0 : Module.finrank F (LinearMap.ker A.mulVecLin) = 0 := by omega
      exact eq_bot_of_finrank_eq_zero (F := F) hk0
    · intro h
      rw [h, finrank_bot, add_zero] at hrk
      exact hrk
  rw [hker0, LinearMap.ker_eq_bot, Fintype.linearIndependent_iff]
  constructor
  · intro hinj g hg
    have hmv : A.mulVecLin g = 0 := by
      funext i
      have hi := congrFun hg i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
    have hg0 : g = 0 := hinj (by rw [hmv, map_zero])
    intro j; rw [hg0]; rfl
  · intro hli
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g hg
    have hsum : ∑ j : Fin m, g j • (fun i : Fin n => A i j) = 0 := by
      funext i
      have hi := congrFun hg i
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
    funext j
    exact hli g hsum j

omit [Finite F] in
private lemma deficient_smul_iff {n m : ℕ} {c : F} (hc : c ≠ 0) (A : Mat F n m) :
    Deficient (c • A) ↔ Deficient A := by
  unfold Deficient
  have hrank : (c • A).rank = A.rank := by
    change Module.finrank F (LinearMap.range (c • A).mulVecLin) =
      Module.finrank F (LinearMap.range A.mulVecLin)
    have hr : LinearMap.range (c • A).mulVecLin = LinearMap.range A.mulVecLin := by
      ext y
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.smul_mulVec]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨c • x, by simp [Matrix.mulVec_smul]⟩
      · rintro ⟨x, rfl⟩
        exact ⟨c⁻¹ • x, by simp [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc]⟩
    rw [hr]
  rw [hrank]

omit [Finite F] in
private lemma map_symm_map {E : Type*} [AddCommGroup E] [Module F E]
    (e : E ≃ₗ[F] E) (S : Submodule F E) :
    (S.map (e : E →ₗ[F] E)).map (e.symm : E →ₗ[F] E) = S := by
  rw [← Submodule.map_comp]
  ext x
  simp

omit [Finite F] in
private lemma linearEquiv_of_finrank_eq {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Finite V] [Finite W]
    (h : Module.finrank F V = Module.finrank F W) : Nonempty (V ≃ₗ[F] W) := by
  have : Module.Finite F V := Module.Finite.of_finite
  have : Module.Finite F W := Module.Finite.of_finite
  exact ⟨LinearEquiv.ofFinrankEq V W h⟩

omit [Finite F] in
private lemma exists_linearEquiv_line {E : Type*} [AddCommGroup E] [Module F E] [Finite E]
    (L1 L2 : Grass F E 1) : ∃ e : E ≃ₗ[F] E, L1.1.map (e : E →ₗ[F] E) = L2.1 := by
  have : Module.Finite F E := Module.Finite.of_finite
  obtain ⟨C1, hC1⟩ := Submodule.exists_isCompl L1.1
  obtain ⟨C2, hC2⟩ := Submodule.exists_isCompl L2.1
  have hf1 : Module.finrank F L1.1 + Module.finrank F C1 = Module.finrank F E :=
    Submodule.finrank_add_eq_of_isCompl hC1
  have hf2 : Module.finrank F L2.1 + Module.finrank F C2 = Module.finrank F E :=
    Submodule.finrank_add_eq_of_isCompl hC2
  have hL : Module.finrank F L1.1 = Module.finrank F L2.1 := by rw [L1.2, L2.2]
  have hC : Module.finrank F C1 = Module.finrank F C2 := by omega
  obtain ⟨eL⟩ := linearEquiv_of_finrank_eq (F := F) hL
  obtain ⟨eC⟩ := linearEquiv_of_finrank_eq (F := F) hC
  let d1 : (L1.1 × C1) ≃ₗ[F] E := Submodule.prodEquivOfIsCompl L1.1 C1 hC1
  let d2 : (L2.1 × C2) ≃ₗ[F] E := Submodule.prodEquivOfIsCompl L2.1 C2 hC2
  let e : E ≃ₗ[F] E := d1.symm.trans ((eL.prodCongr eC).trans d2)
  have he_on : ∀ u : L1.1, e u.1 = (eL u).1 := by
    intro u
    have hd1 : d1.symm u.1 = (u, 0) := by
      apply d1.injective
      rw [LinearEquiv.apply_symm_apply]
      simp [d1]
    change d2 (eL (d1.symm u.1).1, eC (d1.symm u.1).2) = (eL u).1
    rw [hd1]
    simp [d2]
  refine ⟨e, ?_⟩
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [he_on ⟨x, hx⟩]
    exact (eL ⟨x, hx⟩).2
  · intro hy
    let u : L1.1 := eL.symm ⟨y, hy⟩
    refine ⟨u.1, u.2, ?_⟩
    rw [he_on u]
    simp [u]

private lemma line_inf_bot_of_ne {E : Type*} [AddCommGroup E] [Module F E] [Finite E]
    {L1 L2 : Grass F E 1} (hne : L1 ≠ L2) : L1.1 ⊓ L2.1 = ⊥ := by
  have : Module.Finite F E := Module.Finite.of_finite
  have hle1 : Module.finrank F (L1.1 ⊓ L2.1 : Submodule F E) ≤ 1 := by
    calc Module.finrank F (L1.1 ⊓ L2.1 : Submodule F E) ≤ Module.finrank F L1.1 :=
          Submodule.finrank_mono inf_le_left
      _ = 1 := L1.2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · exact eq_bot_of_finrank_eq_zero (F := F) h0
  · exfalso
    apply hne
    have eq1 : (L1.1 ⊓ L2.1 : Submodule F E) = L1.1 :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h1, L1.2])
    have eq2 : (L1.1 ⊓ L2.1 : Submodule F E) = L2.1 :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [h1, L2.2])
    exact Subtype.ext (eq1.symm.trans eq2)

omit [Finite F] in
private lemma sum_equiv_of_inf_bot {E : Type*} [AddCommGroup E] [Module F E]
    (A B : Submodule F E) (hinf : A ⊓ B = ⊥) :
    ∃ d : (A × B) ≃ₗ[F] (A ⊔ B : Submodule F E), ∀ p : A × B, (d p).1 = p.1.1 + p.2.1 := by
  let f : (A × B) →ₗ[F] (A ⊔ B : Submodule F E) := {
    toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem _ (Submodule.mem_sup_left p.1.2)
      (Submodule.mem_sup_right p.2.2)⟩
    map_add' := fun p q => by apply Subtype.ext; simp; abel
    map_smul' := fun c p => by apply Subtype.ext; simp [smul_add]
  }
  have hbij : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun ⟨z, hz⟩ => ?_⟩
    · have heq : p.1.1 + p.2.1 = q.1.1 + q.2.1 := congrArg Subtype.val hpq
      have hdiff : p.1.1 - q.1.1 = q.2.1 - p.2.1 :=
        sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm q.2.1]; exact heq)
      have hmem1 : p.1.1 - q.1.1 ∈ A := Submodule.sub_mem _ p.1.2 q.1.2
      have hmem2 : p.1.1 - q.1.1 ∈ B := by rw [hdiff]; exact Submodule.sub_mem _ q.2.2 p.2.2
      have hbot : p.1.1 - q.1.1 = 0 := by
        have : p.1.1 - q.1.1 ∈ (A ⊓ B : Submodule F E) := ⟨hmem1, hmem2⟩
        rw [hinf, Submodule.mem_bot] at this
        exact this
      have h1eq : p.1 = q.1 := Subtype.ext (sub_eq_zero.mp hbot)
      have h2eq : p.2 = q.2 := Subtype.ext (sub_eq_zero.mp (by rw [← hdiff, hbot])).symm
      exact Prod.ext h1eq h2eq
    · rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, hab⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  exact ⟨LinearEquiv.ofBijective f hbij, fun _ => rfl⟩

private lemma exists_linearEquiv_pair {E : Type*} [AddCommGroup E] [Module F E] [Finite E]
    {L1 L2 L1' L2' : Grass F E 1} (h12 : L1 ≠ L2) (h12' : L1' ≠ L2') :
    ∃ e : E ≃ₗ[F] E, L1.1.map (e : E →ₗ[F] E) = L1'.1 ∧ L2.1.map (e : E →ₗ[F] E) = L2'.1 := by
  have : Module.Finite F E := Module.Finite.of_finite
  have hinf : L1.1 ⊓ L2.1 = ⊥ := line_inf_bot_of_ne h12
  have hinf' : L1'.1 ⊓ L2'.1 = ⊥ := line_inf_bot_of_ne h12'
  set P : Submodule F E := L1.1 ⊔ L2.1
  set P' : Submodule F E := L1'.1 ⊔ L2'.1
  have hfP : Module.finrank F P = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq L1.1 L2.1
    rw [hinf, finrank_bot, add_zero, L1.2, L2.2] at h
    exact h
  have hfP' : Module.finrank F P' = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq L1'.1 L2'.1
    rw [hinf', finrank_bot, add_zero, L1'.2, L2'.2] at h
    exact h
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl P
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl P'
  have hfc : Module.finrank F C = Module.finrank F C' := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    have h2 := Submodule.finrank_add_eq_of_isCompl hC'
    omega
  obtain ⟨e1⟩ := linearEquiv_of_finrank_eq (F := F) (by rw [L1.2, L1'.2] : Module.finrank F L1.1 = Module.finrank F L1'.1)
  obtain ⟨e2⟩ := linearEquiv_of_finrank_eq (F := F) (by rw [L2.2, L2'.2] : Module.finrank F L2.1 = Module.finrank F L2'.1)
  obtain ⟨eC⟩ := linearEquiv_of_finrank_eq (F := F) hfc
  obtain ⟨dP, hdP_app⟩ := sum_equiv_of_inf_bot (F := F) L1.1 L2.1 hinf
  obtain ⟨dP', hdP'_app⟩ := sum_equiv_of_inf_bot (F := F) L1'.1 L2'.1 hinf'
  let eP : P ≃ₗ[F] P' := dP.symm.trans ((e1.prodCongr e2).trans dP')
  let d1 : (P × C) ≃ₗ[F] E := Submodule.prodEquivOfIsCompl P C hC
  let d2 : (P' × C') ≃ₗ[F] E := Submodule.prodEquivOfIsCompl P' C' hC'
  let e : E ≃ₗ[F] E := d1.symm.trans ((eP.prodCongr eC).trans d2)
  have he_on_L1 : ∀ u : L1.1, e u.1 = (e1 u).1 := by
    intro u
    have huP : u.1 ∈ P := Submodule.mem_sup_left u.2
    have hd1 : d1.symm u.1 = (⟨u.1, huP⟩, 0) := by
      apply d1.injective; rw [LinearEquiv.apply_symm_apply]; simp [d1]
    have hdP : dP.symm ⟨u.1, huP⟩ = (u, 0) := by
      apply dP.injective; rw [LinearEquiv.apply_symm_apply]; apply Subtype.ext; rw [hdP_app]; simp
    change d2 (eP (d1.symm u.1).1, eC (d1.symm u.1).2) = (e1 u).1
    rw [hd1]
    have hstep : d2 (eP ⟨u.1, huP⟩, eC 0) = (eP ⟨u.1, huP⟩).1 := by simp [d2]
    rw [hstep]
    change (dP' (e1 (dP.symm ⟨u.1, huP⟩).1, e2 (dP.symm ⟨u.1, huP⟩).2)).1 = (e1 u).1
    rw [hdP, hdP'_app]
    simp
  have he_on_L2 : ∀ u : L2.1, e u.1 = (e2 u).1 := by
    intro u
    have huP : u.1 ∈ P := Submodule.mem_sup_right u.2
    have hd1 : d1.symm u.1 = (⟨u.1, huP⟩, 0) := by
      apply d1.injective; rw [LinearEquiv.apply_symm_apply]; simp [d1]
    have hdP : dP.symm ⟨u.1, huP⟩ = (0, u) := by
      apply dP.injective; rw [LinearEquiv.apply_symm_apply]; apply Subtype.ext; rw [hdP_app]; simp
    change d2 (eP (d1.symm u.1).1, eC (d1.symm u.1).2) = (e2 u).1
    rw [hd1]
    have hstep : d2 (eP ⟨u.1, huP⟩, eC 0) = (eP ⟨u.1, huP⟩).1 := by simp [d2]
    rw [hstep]
    change (dP' (e1 (dP.symm ⟨u.1, huP⟩).1, e2 (dP.symm ⟨u.1, huP⟩).2)).1 = (e2 u).1
    rw [hdP, hdP'_app]
    simp
  refine ⟨e, ?_, ?_⟩
  · ext y
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [he_on_L1 ⟨x, hx⟩]
      exact (e1 ⟨x, hx⟩).2
    · intro hy
      let u : L1.1 := e1.symm ⟨y, hy⟩
      refine ⟨u.1, u.2, ?_⟩
      rw [he_on_L1 u]; simp [u]
  · ext y
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [he_on_L2 ⟨x, hx⟩]
      exact (e2 ⟨x, hx⟩).2
    · intro hy
      let u : L2.1 := e2.symm ⟨y, hy⟩
      refine ⟨u.1, u.2, ?_⟩
      rw [he_on_L2 u]; simp [u]

private lemma card_lines_in_subspace {E : Type*} [AddCommGroup E] [Module F E] [Finite E]
    (W : Submodule F E) (P : E → Prop)
    (hP_scale : ∀ (c : F) (v : E), c ≠ 0 → (P (c • v) ↔ P v)) :
    (Nat.card F - 1) * Nat.card {L : Grass F E 1 // L.1 ≤ W ∧ ∃ v ∈ L.1, v ≠ 0 ∧ P v} =
      Nat.card {v : W // v ≠ 0 ∧ P v.1} := by
  classical
  let : Fintype F := Fintype.ofFinite F
  let : Fintype E := Fintype.ofFinite E
  have : Finite (Submodule F E) := Finite.of_injective
    (fun L : Submodule F E => (L : Set E)) SetLike.coe_injective
  let : Fintype (Submodule F E) := Fintype.ofFinite (Submodule F E)
  let LinesW := {L : Grass F E 1 // L.1 ≤ W ∧ ∃ v ∈ L.1, v ≠ 0 ∧ P v}
  let VecsW := {v : W // v ≠ 0 ∧ P v.1}
  let Fiber (L : LinesW) := {v : L.1.1 // v ≠ 0}
  have hspan_one : ∀ v : E, v ≠ 0 → Module.finrank F (Submodule.span F ({v} : Set E)) = 1 :=
    fun v hv => finrank_span_singleton hv
  have hline_all : ∀ (L : LinesW) (v : E), v ∈ L.1.1 → v ≠ 0 → P v := by
    intro L v hvL hv0
    rcases L.2.2 with ⟨w, hwL, hw0, hwP⟩
    have hsp : Submodule.span F ({w} : Set E) = L.1.1 :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwL))
        (by rw [hspan_one w hw0, L.1.2])
    rw [← hsp, Submodule.mem_span_singleton] at hvL
    rcases hvL with ⟨c, rfl⟩
    have hc : c ≠ 0 := by intro h; rw [h, zero_smul] at hv0; exact hv0 rfl
    exact (hP_scale c w hc).mpr hwP
  let mapF : (Σ L : LinesW, Fiber L) → VecsW := fun ⟨L, u⟩ =>
    ⟨⟨u.1.1, L.2.1 u.1.2⟩,
     by intro h; apply u.2; exact Subtype.ext (congrArg (fun x : W => x.1) h),
     hline_all L u.1.1 u.1.2 (by intro h; apply u.2; exact Subtype.ext h)⟩
  have hbij : Function.Bijective mapF := by
    refine ⟨?_, ?_⟩
    · rintro ⟨L1, ⟨⟨u1, hu1⟩, hu10⟩⟩ ⟨L2, ⟨⟨u2, hu2⟩, hu20⟩⟩ heq
      have hu_eq : u1 = u2 := congrArg (fun x : VecsW => x.1.1) heq
      subst hu_eq
      have hu10' : u1 ≠ 0 := by intro h; apply hu10; exact Subtype.ext h
      have hsp1 : Submodule.span F ({u1} : Set E) = L1.1.1 :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu1))
          (by rw [hspan_one u1 hu10', L1.1.2])
      have hsp2 : Submodule.span F ({u1} : Set E) = L2.1.1 :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu2))
          (by rw [hspan_one u1 hu10', L2.1.2])
      have hLeq : L1 = L2 := Subtype.ext (Subtype.ext (hsp1.symm.trans hsp2))
      subst hLeq
      rfl
    · intro v
      have hv0 : v.1.1 ≠ 0 := by intro h; apply v.2.1; exact Subtype.ext h
      let L : LinesW := ⟨⟨Submodule.span F ({v.1.1} : Set E), hspan_one v.1.1 hv0⟩,
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.1.2),
        ⟨v.1.1, Submodule.subset_span (Set.mem_singleton _), hv0, v.2.2⟩⟩
      let u : Fiber L := ⟨⟨v.1.1, Submodule.subset_span (Set.mem_singleton _)⟩,
        by intro h; apply hv0; exact congrArg Subtype.val h⟩
      exact ⟨⟨L, u⟩, rfl⟩
  let e : (Σ L : LinesW, Fiber L) ≃ VecsW := Equiv.ofBijective mapF hbij
  have hfib : ∀ L : LinesW, Fintype.card (Fiber L) = Nat.card F - 1 := by
    intro L
    have hcardL : Fintype.card L.1.1 = Nat.card F := by
      rw [← Nat.card_eq_fintype_card, natCard_eq_pow_finrank (F := F), L.1.2, pow_one]
    dsimp only [Fiber]
    rw [card_ne_zero, hcardL]
  have hcard_sig : Nat.card (Σ L : LinesW, Fiber L) = (Nat.card F - 1) * Nat.card LinesW := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum : ∑ L : LinesW, Fintype.card (Fiber L) = ∑ _L : LinesW, (Nat.card F - 1) :=
      Finset.sum_congr rfl fun L _ => hfib L
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, ← Nat.card_eq_fintype_card]
  rw [← Nat.card_congr e, hcard_sig]

omit [Finite F] in
private lemma nonempty_space {E : Type*} [AddCommGroup E] [Module F E] [Finite E]
    {d : ℕ} (hd : d ≤ Module.finrank F E) : Nonempty (Grass F E d) := by
  classical
  have : Module.Finite F E := Module.Finite.of_finite
  let b := Module.finBasis F E
  let s : Finset (Fin (Module.finrank F E)) :=
    Finset.univ.filter (fun i : Fin (Module.finrank F E) => i.val < d)
  have hcard_s : s.card = d := by
    have hbij : s = (Finset.range d).attach.image
        (fun i => (⟨i.1, lt_of_lt_of_le (Finset.mem_range.mp i.2) hd⟩ : Fin (Module.finrank F E))) := by
      ext i
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
      constructor
      · intro hi; exact ⟨i.val, hi, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact hj
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
  have hli : LinearIndependent F (fun i : s => b i.1) :=
    b.linearIndependent.comp (fun i : s => i.1) Subtype.val_injective
  let W : Submodule F E := Submodule.span F (Set.range (fun i : s => b i.1))
  have hfinW : Module.finrank F W = d := by
    dsimp only [W]
    rw [finrank_span_eq_card hli, Fintype.card_coe, hcard_s]
  exact ⟨⟨W, hfinW⟩⟩

private lemma fraction_top_formula (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    fraction (⊤ : Submodule F (Mat F n m)) =
      ((Nat.card F ^ (n * m) - 1 - ∏ j : Fin m, (Nat.card F ^ n - Nat.card F ^ j.val) : ℕ) : ℝ) /
        (Nat.card F ^ (n * m) - 1 : ℕ) := by
  classical
  let E := Mat F n m
  have hfinTop : Module.finrank F (⊤ : Submodule F E) = n * m := by
    rw [finrank_top]; simp [E, Mat, Module.finrank_matrix]
  have hcardTop : Nat.card (⊤ : Submodule F E) = Nat.card F ^ (n * m) := by
    rw [natCard_eq_pow_finrank (F := F), hfinTop]
  unfold fraction
  rw [hcardTop]
  congr 2
  let : Fintype (⊤ : Submodule F E) := Fintype.ofFinite _
  have hcard_all : Nat.card {A : (⊤ : Submodule F E) // A ≠ 0} = Nat.card F ^ (n * m) - 1 := by
    rw [Nat.card_eq_fintype_card, card_ne_zero, ← Nat.card_eq_fintype_card, hcardTop]
  have hcard_full : Nat.card {A : (⊤ : Submodule F E) // A ≠ 0 ∧ ¬ Deficient A.1} =
      ∏ j : Fin m, (Nat.card F ^ n - Nat.card F ^ j.val) := by
    let e1 : {A : (⊤ : Submodule F E) // A ≠ 0 ∧ ¬ Deficient A.1} ≃
        {f : Fin m → (Fin n → F) // LinearIndependent F f} := {
      toFun := fun A => ⟨fun j i => A.1.1 i j, (not_deficient_iff_li A.1.1).mp A.2.2⟩
      invFun := fun f =>
        let M : Mat F n m := fun i j => f.1 j i
        have hnd : ¬ Deficient M := (not_deficient_iff_li M).mpr f.2
        have hM0 : M ≠ 0 := by
          intro h0; apply hnd; rw [h0]; change (0 : Mat F n m).rank < m; simpa using hm
        ⟨⟨M, Submodule.mem_top⟩, by intro h; apply hM0; exact congrArg Subtype.val h, hnd⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
    }
    rw [Nat.card_congr e1, card_linearIndependent n m hmn]
  have hpart : Nat.card {A : (⊤ : Submodule F E) // A ≠ 0 ∧ Deficient A.1} +
      Nat.card {A : (⊤ : Submodule F E) // A ≠ 0 ∧ ¬ Deficient A.1} =
      Nat.card {A : (⊤ : Submodule F E) // A ≠ 0} := by
    have eA : {A : (⊤ : Submodule F E) // A ≠ 0 ∧ Deficient A.1} ≃
        {A : {x : (⊤ : Submodule F E) // x ≠ 0} // Deficient A.1.1} :=
      ⟨fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun x => ⟨x.1.1, x.1.2, x.2⟩, fun _ => rfl, fun _ => rfl⟩
    have eB : {A : (⊤ : Submodule F E) // A ≠ 0 ∧ ¬ Deficient A.1} ≃
        {A : {x : (⊤ : Submodule F E) // x ≠ 0} // ¬ Deficient A.1.1} :=
      ⟨fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun x => ⟨x.1.1, x.1.2, x.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Nat.card_congr eA, Nat.card_congr eB, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcomp := card_subtype_add_compl (fun A : {x : (⊤ : Submodule F E) // x ≠ 0} => Deficient A.1.1)
    omega
  rw [hcard_all, hcard_full] at hpart
  exact Nat.eq_sub_of_add_eq hpart

end FieldHelpers

private lemma main_proof :
    ∀ (F : Type*) [Field F] [Finite F] (n m d : ℕ), 0 < m → m ≤ n →
      0 < d → d ≤ n * m →
      let p := fraction (⊤ : Submodule F (Mat F n m))
      let v := variance F n m d
      p = ((Nat.card F ^ (n * m) - 1 - ∏ j : Fin m, (Nat.card F ^ n - Nat.card F ^ j.val) : ℕ) : ℝ) /
        (Nat.card F ^ (n * m) - 1 : ℕ) ∧
      expectation (fun W : Space F n m d => fraction W.1) = p ∧
      expectation (fun W : Space F n m d => (fraction W.1 - p) ^ 2) = v ∧
      (∀ s : ℝ, 0 < s → tail F n m d (p + s) ≤ v / (v + s ^ 2)) ∧
      (let N : ℝ := GrassmannDesign.blockSize F (n * m)
       let K : ℝ := GrassmannDesign.blockSize F d
       (1 < n * m → K * p - K * (K - 1) / 2 * p * (N * p - 1) / (N - 1) ≤ hit F n m d ∧
         hit F n m d ≤ K * p) ∧
       (0 < p → p ^ 2 / (v + p ^ 2) ≤ hit F n m d)) := by
  intro F _ _ n m d hm hmn hd hle
  classical
  let : Fintype F := Fintype.ofFinite F
  let E := Mat F n m
  have : Finite E := inferInstance
  have : Module.Finite F E := Module.Finite.of_finite
  have hfinE : Module.finrank F E = n * m := by
    simp [E, Mat, Module.finrank_matrix]
  have hfinTop : Module.finrank F (⊤ : Submodule F E) = n * m := by
    rw [finrank_top, hfinE]
  have hq : 2 ≤ Nat.card F := card_F_ge_two (F := F)
  have hq1_pos : 0 < Nat.card F - 1 := by omega
  have hnm_pos : 0 < n * m := Nat.mul_pos (lt_of_lt_of_le hm hmn) hm
  have hp_formula := fraction_top_formula (F := F) n m hm hmn
  have : Finite (Submodule F E) := Finite.of_injective
    (fun L : Submodule F E => (L : Set E)) SetLike.coe_injective
  let Ω := Space F n m d
  let : Fintype Ω := Fintype.ofFinite Ω
  let LineE := Grass F E 1
  let : Fintype LineE := Fintype.ofFinite LineE
  have hΩ_ne : Nonempty Ω := nonempty_space (F := F) (by rw [hfinE]; exact hle)
  have hΩ_pos : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr hΩ_ne
  have hΩ_pos_R : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hΩ_pos
  let N_nat : ℕ := blockSize F (n * m)
  let K_nat : ℕ := blockSize F d
  have hN_pos : 0 < N_nat := blockSize_pos (F := F) hnm_pos
  have hK_pos : 0 < K_nat := blockSize_pos (F := F) hd
  let DefLine : LineE → Prop := fun L => ∃ v ∈ L.1, v ≠ 0 ∧ Deficient v
  let B : Finset LineE := Finset.univ.filter DefLine
  have hcard_lines_W : ∀ (W : Submodule F E),
      (Finset.univ.filter (fun L : LineE => L.1 ≤ W)).card = blockSize F (Module.finrank F W) := by
    intro W
    have h1 := card_lines_in_subspace (F := F) W (fun _ => True) (fun _ _ _ => Iff.rfl)
    have hL_eq : Nat.card {L : LineE // L.1 ≤ W ∧ ∃ v ∈ L.1, v ≠ 0 ∧ True} =
        (Finset.univ.filter (fun L : LineE => L.1 ≤ W)).card := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr {
        toFun := fun L => ⟨L.1, by simp [L.2.1]⟩
        invFun := fun L => ⟨L.1, (Finset.mem_filter.mp L.2).2, by
          have hne : (L.1.1 : Submodule F E) ≠ ⊥ := by
            intro hbot; have := L.1.2; rw [hbot, finrank_bot] at this; omega
          obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
          exact ⟨v, hvL, hv0, trivial⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    have hV_eq : Nat.card {v : W // v ≠ 0 ∧ True} = Nat.card F ^ Module.finrank F W - 1 := by
      let : Fintype W := Fintype.ofFinite W
      have eV : {v : W // v ≠ 0 ∧ True} ≃ {v : W // v ≠ 0} :=
        ⟨fun x => ⟨x.1, x.2.1⟩, fun x => ⟨x.1, x.2, trivial⟩, fun _ => rfl, fun _ => rfl⟩
      rw [Nat.card_congr eV, Nat.card_eq_fintype_card, card_ne_zero,
        ← Nat.card_eq_fintype_card, natCard_eq_pow_finrank (F := F)]
    rw [hL_eq, hV_eq, ← blockSize_mul (F := F)] at h1
    exact Nat.eq_of_mul_eq_mul_left hq1_pos h1
  have hcard_LineE : Fintype.card LineE = N_nat := by
    have h := hcard_lines_W (⊤ : Submodule F E)
    have htop_f : (Finset.univ.filter (fun L : LineE => L.1 ≤ (⊤ : Submodule F E))) = Finset.univ := by
      ext L; simp
    rw [htop_f, Finset.card_univ, hfinTop] at h
    exact h
  have hfrac_W : ∀ (W : Submodule F E), 0 < Module.finrank F W →
      fraction W = ((Finset.univ.filter (fun L : LineE => L.1 ≤ W ∧ DefLine L)).card : ℝ) /
        (blockSize F (Module.finrank F W) : ℝ) := by
    intro W hWpos
    unfold fraction
    have hdef := card_lines_in_subspace (F := F) W Deficient (fun c v hc => deficient_smul_iff hc v)
    have hL_eq : Nat.card {L : LineE // L.1 ≤ W ∧ DefLine L} =
        (Finset.univ.filter (fun L : LineE => L.1 ≤ W ∧ DefLine L)).card := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr ⟨fun x => ⟨x.1, by simp [x.2]⟩, fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [hL_eq] at hdef
    have hcardW : Nat.card W - 1 = (Nat.card F - 1) * blockSize F (Module.finrank F W) := by
      rw [natCard_eq_pow_finrank (F := F), blockSize_mul]
    rw [← hdef, hcardW]
    push_cast
    have hq1R : ((Nat.card F - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq1_pos)
    have hbR : (blockSize F (Module.finrank F W) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (blockSize_pos (F := F) hWpos))
    field_simp [hq1R, hbR]
  set p : ℝ := fraction (⊤ : Submodule F E)
  have hp_B : p = (B.card : ℝ) / (N_nat : ℝ) := by
    have h := hfrac_W (⊤ : Submodule F E) (by rw [hfinTop]; exact hnm_pos)
    have hfil : (Finset.univ.filter (fun L : LineE => L.1 ≤ (⊤ : Submodule F E) ∧ DefLine L)) = B := by
      ext L; simp [B]
    rw [hfil, hfinTop] at h
    exact h
  let X : Ω → ℕ := fun W => (B.filter (fun L : LineE => L.1 ≤ W.1)).card
  have hfrac_X : ∀ W : Ω, fraction W.1 = (X W : ℝ) / (K_nat : ℝ) := by
    intro W
    have h := hfrac_W W.1 (by rw [W.2]; exact hd)
    have hfil : (Finset.univ.filter (fun L : LineE => L.1 ≤ W.1 ∧ DefLine L)) =
        B.filter (fun L : LineE => L.1 ≤ W.1) := by
      ext L; simp [B, and_comm]
    rw [hfil, W.2] at h
    exact h
  -- 1-design
  have hr1_const : ∀ L1 L2 : LineE,
      (Finset.univ.filter (fun W : Ω => L1.1 ≤ W.1)).card =
      (Finset.univ.filter (fun W : Ω => L2.1 ≤ W.1)).card := by
    intro L1 L2
    obtain ⟨e, he⟩ := exists_linearEquiv_line (F := F) L1 L2
    refine Finset.card_bij (fun W _ => (⟨W.1.map (e : E →ₗ[F] E), by
      rw [LinearEquiv.finrank_map_eq, W.2]⟩ : Ω)) ?_ ?_ ?_
    · intro W hW
      rw [Finset.mem_filter] at hW ⊢
      exact ⟨Finset.mem_univ _, he ▸ Submodule.map_mono hW.2⟩
    · intro W1 _ W2 _ hEq
      apply Subtype.ext
      have h1 : W1.1.map (e : E →ₗ[F] E) = W2.1.map (e : E →ₗ[F] E) := congrArg Subtype.val hEq
      have h2 := congrArg (Submodule.map (e.symm : E →ₗ[F] E)) h1
      rw [map_symm_map, map_symm_map] at h2
      exact h2
    · intro W' hW'
      rw [Finset.mem_filter] at hW'
      let W : Ω := ⟨W'.1.map (e.symm : E →ₗ[F] E), by
        rw [LinearEquiv.finrank_map_eq, W'.2]⟩
      refine ⟨W, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 : L2.1.map (e.symm : E →ₗ[F] E) ≤ W'.1.map (e.symm : E →ₗ[F] E) :=
          Submodule.map_mono hW'.2
        rw [← he, map_symm_map] at h1
        exact h1
      · apply Subtype.ext; dsimp only [W]; exact map_symm_map e.symm W'.1
  have hL0 : Nonempty LineE := nonempty_space (F := F) (by rw [hfinE]; omega)
  let L0 : LineE := Classical.arbitrary LineE
  let r1 : ℕ := (Finset.univ.filter (fun W : Ω => L0.1 ≤ W.1)).card
  have hr1_eq : ∀ L : LineE, (Finset.univ.filter (fun W : Ω => L.1 ≤ W.1)).card = r1 :=
    fun L => hr1_const L L0
  have hdouble1 : Fintype.card Ω * K_nat = N_nat * r1 := by
    have h1 : ∑ W : Ω, (Finset.univ.filter (fun L : LineE => L.1 ≤ W.1)).card =
        ∑ L : LineE, (Finset.univ.filter (fun W : Ω => L.1 ≤ W.1)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have hL : ∑ W : Ω, (Finset.univ.filter (fun L : LineE => L.1 ≤ W.1)).card =
        Fintype.card Ω * K_nat := by
      have : ∀ W : Ω, (Finset.univ.filter (fun L : LineE => L.1 ≤ W.1)).card = K_nat := by
        intro W; rw [hcard_lines_W W.1, W.2]
      simp [this]
    have hR : ∑ L : LineE, (Finset.univ.filter (fun W : Ω => L.1 ≤ W.1)).card = N_nat * r1 := by
      simp [hr1_eq, hcard_LineE]
    linarith
  have hsumX : ∑ W : Ω, X W = B.card * r1 := by
    have h1 : ∑ W : Ω, X W = ∑ L ∈ B, (Finset.univ.filter (fun W : Ω => L.1 ≤ W.1)).card := by
      dsimp only [X]
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [h1]
    simp [hr1_eq]
  have hexp_eq : ∀ f : Ω → ℝ, expectation f = (∑ W : Ω, f W) / (Fintype.card Ω : ℝ) := by
    intro f
    unfold expectation DesignMoments.mean
    congr 1
  have hmean_sum : (∑ W : Ω, fraction W.1) / (Fintype.card Ω : ℝ) = p := by
    have hsumf : ∑ W : Ω, fraction W.1 = (∑ W : Ω, (X W : ℝ)) / (K_nat : ℝ) := by
      simp_rw [hfrac_X, ← Finset.sum_div]
    rw [hsumf, ← Nat.cast_sum, hsumX, hp_B]
    have hdouble1R : (Fintype.card Ω : ℝ) * (K_nat : ℝ) = (N_nat : ℝ) * (r1 : ℝ) := by
      exact_mod_cast hdouble1
    have hNR : (N_nat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
    have hKR : (K_nat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK_pos)
    have hΩR : (Fintype.card Ω : ℝ) ≠ 0 := ne_of_gt hΩ_pos_R
    push_cast
    field_simp [hNR, hKR, hΩR]
    linear_combination (B.card : ℝ) * hdouble1R.symm
  have hmean_eq : expectation (fun W : Ω => fraction W.1) = p := by
    rw [hexp_eq]; exact hmean_sum
  have hexpX : (∑ W : Ω, (X W : ℝ)) / (Fintype.card Ω : ℝ) = (K_nat : ℝ) * p := by
    have hKR : (K_nat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK_pos)
    have hm1 := hmean_sum
    have hsf : ∑ W : Ω, fraction W.1 = (∑ W : Ω, (X W : ℝ)) / (K_nat : ℝ) := by
      simp_rw [hfrac_X, ← Finset.sum_div]
    rw [hsf, div_div, mul_comm (K_nat : ℝ), ← div_div] at hm1
    rw [(div_eq_iff hKR).mp hm1, mul_comm]
  -- 2-design: factorial second moment
  have hfact2 : 1 < n * m →
      (∑ W : Ω, (X W : ℝ) * ((X W : ℝ) - 1)) / (Fintype.card Ω : ℝ) =
        (K_nat : ℝ) * ((K_nat : ℝ) - 1) * p * ((N_nat : ℝ) * p - 1) / ((N_nat : ℝ) - 1) := by
    intro hnm1
    have hN1 : 1 < N_nat := blockSize_gt_one (F := F) hnm1
    have hN1R : (N_nat : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (N_nat : ℝ) := by exact_mod_cast hN1
      linarith
    have hpair_const : ∀ (L1 L2 L1' L2' : LineE), L1 ≠ L2 → L1' ≠ L2' →
        (Finset.univ.filter (fun W : Ω => L1.1 ≤ W.1 ∧ L2.1 ≤ W.1)).card =
        (Finset.univ.filter (fun W : Ω => L1'.1 ≤ W.1 ∧ L2'.1 ≤ W.1)).card := by
      intro L1 L2 L1' L2' h12 h12'
      obtain ⟨e, he1, he2⟩ := exists_linearEquiv_pair (F := F) h12 h12'
      refine Finset.card_bij (fun W _ => (⟨W.1.map (e : E →ₗ[F] E), by
        rw [LinearEquiv.finrank_map_eq, W.2]⟩ : Ω)) ?_ ?_ ?_
      · intro W hW
        rw [Finset.mem_filter] at hW ⊢
        exact ⟨Finset.mem_univ _, he1 ▸ Submodule.map_mono hW.2.1, he2 ▸ Submodule.map_mono hW.2.2⟩
      · intro W1 _ W2 _ hEq
        apply Subtype.ext
        have h1 : W1.1.map (e : E →ₗ[F] E) = W2.1.map (e : E →ₗ[F] E) := congrArg Subtype.val hEq
        have h2 := congrArg (Submodule.map (e.symm : E →ₗ[F] E)) h1
        rw [map_symm_map, map_symm_map] at h2
        exact h2
      · intro W' hW'
        rw [Finset.mem_filter] at hW'
        let W : Ω := ⟨W'.1.map (e.symm : E →ₗ[F] E), by
          rw [LinearEquiv.finrank_map_eq, W'.2]⟩
        refine ⟨W, ?_, ?_⟩
        · rw [Finset.mem_filter]
          have h1 : L1'.1.map (e.symm : E →ₗ[F] E) = L1.1 := by rw [← he1]; exact map_symm_map e L1.1
          have h2 : L2'.1.map (e.symm : E →ₗ[F] E) = L2.1 := by rw [← he2]; exact map_symm_map e L2.1
          exact ⟨Finset.mem_univ _, h1 ▸ Submodule.map_mono hW'.2.1,
            h2 ▸ Submodule.map_mono hW'.2.2⟩
        · apply Subtype.ext; dsimp only [W]; exact map_symm_map e.symm W'.1
    have htwo : ∃ a b : LineE, a ≠ b := by
      have : 1 < Fintype.card LineE := by rw [hcard_LineE]; exact hN1
      exact Fintype.exists_pair_of_one_lt_card this
    rcases htwo with ⟨L1_0, L2_0, h12_0⟩
    let lam : ℕ := (Finset.univ.filter (fun W : Ω => L1_0.1 ≤ W.1 ∧ L2_0.1 ≤ W.1)).card
    have hlam_eq : ∀ L1 L2 : LineE, L1 ≠ L2 →
        (Finset.univ.filter (fun W : Ω => L1.1 ≤ W.1 ∧ L2.1 ≤ W.1)).card = lam :=
      fun L1 L2 hne => hpair_const L1 L2 L1_0 L2_0 hne h12_0
    have hoff_card : ∀ (S : Finset LineE), (S.offDiag).card = S.card * (S.card - 1) := by
      intro S
      rw [Finset.offDiag_card]
      cases h : S.card with
      | zero => simp
      | succ k =>
        have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
        simp only [Nat.add_sub_cancel]
        omega
    have hdouble2 : Fintype.card Ω * (K_nat * (K_nat - 1)) = N_nat * (N_nat - 1) * lam := by
      have h1 : ∑ W : Ω, ((Finset.univ.filter (fun L : LineE => L.1 ≤ W.1)).offDiag).card =
          ∑ p ∈ (Finset.univ : Finset LineE).offDiag,
            (Finset.univ.filter (fun W : Ω => p.1.1 ≤ W.1 ∧ p.2.1 ≤ W.1)).card := by
        have hrew : ∀ W : Ω, ((Finset.univ.filter (fun L : LineE => L.1 ≤ W.1)).offDiag).card =
            ∑ p ∈ (Finset.univ : Finset LineE).offDiag,
              if p.1.1 ≤ W.1 ∧ p.2.1 ≤ W.1 then 1 else 0 := by
          intro W
          rw [← Finset.card_filter]
          congr 1
          ext ⟨a, b⟩
          simp [Finset.mem_offDiag]
          tauto
        simp_rw [hrew]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.card_filter]
      have hL : ∑ W : Ω, ((Finset.univ.filter (fun L : LineE => L.1 ≤ W.1)).offDiag).card =
          Fintype.card Ω * (K_nat * (K_nat - 1)) := by
        have : ∀ W : Ω, ((Finset.univ.filter (fun L : LineE => L.1 ≤ W.1)).offDiag).card =
            K_nat * (K_nat - 1) := by
          intro W; rw [hoff_card, hcard_lines_W W.1, W.2]
        simp [this]
      have hR : ∑ p ∈ (Finset.univ : Finset LineE).offDiag,
            (Finset.univ.filter (fun W : Ω => p.1.1 ≤ W.1 ∧ p.2.1 ≤ W.1)).card =
          N_nat * (N_nat - 1) * lam := by
        have : ∑ p ∈ (Finset.univ : Finset LineE).offDiag,
              (Finset.univ.filter (fun W : Ω => p.1.1 ≤ W.1 ∧ p.2.1 ≤ W.1)).card =
            ∑ _p ∈ (Finset.univ : Finset LineE).offDiag, lam :=
          Finset.sum_congr rfl fun p hp => hlam_eq p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
        rw [this, Finset.sum_const, hoff_card, Finset.card_univ, hcard_LineE, smul_eq_mul]
      linarith
    have hsumX2 : ∑ W : Ω, X W * (X W - 1) = B.card * (B.card - 1) * lam := by
      have h1 : ∑ W : Ω, ((B.filter (fun L : LineE => L.1 ≤ W.1)).offDiag).card =
          ∑ p ∈ B.offDiag, (Finset.univ.filter (fun W : Ω => p.1.1 ≤ W.1 ∧ p.2.1 ≤ W.1)).card := by
        have hrew : ∀ W : Ω, ((B.filter (fun L : LineE => L.1 ≤ W.1)).offDiag).card =
            ∑ p ∈ B.offDiag, if p.1.1 ≤ W.1 ∧ p.2.1 ≤ W.1 then 1 else 0 := by
          intro W
          rw [← Finset.card_filter]
          congr 1
          ext ⟨a, b⟩
          simp [Finset.mem_offDiag]
          tauto
        simp_rw [hrew]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.card_filter]
      have hL : ∑ W : Ω, ((B.filter (fun L : LineE => L.1 ≤ W.1)).offDiag).card =
          ∑ W : Ω, X W * (X W - 1) :=
        Finset.sum_congr rfl fun W _ => hoff_card _
      have hR : ∑ p ∈ B.offDiag, (Finset.univ.filter (fun W : Ω => p.1.1 ≤ W.1 ∧ p.2.1 ≤ W.1)).card =
          B.card * (B.card - 1) * lam := by
        have : ∑ p ∈ B.offDiag, (Finset.univ.filter (fun W : Ω => p.1.1 ≤ W.1 ∧ p.2.1 ≤ W.1)).card =
            ∑ _p ∈ B.offDiag, lam :=
          Finset.sum_congr rfl fun p hp => hlam_eq p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
        rw [this, Finset.sum_const, hoff_card, smul_eq_mul]
      linarith
    have hcast_mul : ∀ k : ℕ, ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      intro k
      cases k with
      | zero => simp
      | succ k => push_cast; ring
    have hsumR : ∑ W : Ω, (X W : ℝ) * ((X W : ℝ) - 1) =
        (B.card : ℝ) * ((B.card : ℝ) - 1) * (lam : ℝ) := by
      have : ∑ W : Ω, (X W : ℝ) * ((X W : ℝ) - 1) =
          ((∑ W : Ω, X W * (X W - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun W _ => (hcast_mul (X W)).symm
      rw [this, hsumX2, Nat.cast_mul, hcast_mul]
    have hdouble2R : (Fintype.card Ω : ℝ) * ((K_nat : ℝ) * ((K_nat : ℝ) - 1)) =
        (N_nat : ℝ) * ((N_nat : ℝ) - 1) * (lam : ℝ) := by
      have h := congrArg (Nat.cast (R := ℝ)) hdouble2
      simpa [Nat.cast_mul, hcast_mul] using h
    have hNR : (N_nat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
    have hΩR : (Fintype.card Ω : ℝ) ≠ 0 := ne_of_gt hΩ_pos_R
    rw [hsumR, hp_B]
    field_simp [hNR, hN1R, hΩR]
    linear_combination (B.card : ℝ) * ((B.card : ℝ) - 1) * hdouble2R.symm
  have hvar_sum : (∑ W : Ω, (fraction W.1 - p) ^ 2) / (Fintype.card Ω : ℝ) = variance F n m d := by
    by_cases hnm1 : 1 < n * m
    · have hN1 : 1 < N_nat := blockSize_gt_one (F := F) hnm1
      have hN1R : (N_nat : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) < (N_nat : ℝ) := by exact_mod_cast hN1
        linarith
      have hKR : (K_nat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK_pos)
      have hΩR : (Fintype.card Ω : ℝ) ≠ 0 := ne_of_gt hΩ_pos_R
      have hf2 := hfact2 hnm1
      have hexpX2 : (∑ W : Ω, (X W : ℝ) ^ 2) / (Fintype.card Ω : ℝ) =
          (K_nat : ℝ) * p + (K_nat : ℝ) * ((K_nat : ℝ) - 1) * p * ((N_nat : ℝ) * p - 1) / ((N_nat : ℝ) - 1) := by
        have hsplit : ∑ W : Ω, (X W : ℝ) ^ 2 =
            (∑ W : Ω, (X W : ℝ)) + ∑ W : Ω, (X W : ℝ) * ((X W : ℝ) - 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun W _ => ?_
          ring
        rw [hsplit, add_div, hexpX, hf2]
      have hexpf2 : (∑ W : Ω, (fraction W.1) ^ 2) / (Fintype.card Ω : ℝ) =
          ((∑ W : Ω, (X W : ℝ) ^ 2) / (Fintype.card Ω : ℝ)) / (K_nat : ℝ) ^ 2 := by
        have : ∑ W : Ω, (fraction W.1) ^ 2 = (∑ W : Ω, (X W : ℝ) ^ 2) / (K_nat : ℝ) ^ 2 := by
          simp_rw [hfrac_X, div_pow, ← Finset.sum_div]
        rw [this, div_div, mul_comm ((K_nat : ℝ) ^ 2), ← div_div]
      have hexp_expand : (∑ W : Ω, (fraction W.1 - p) ^ 2) / (Fintype.card Ω : ℝ) =
          (∑ W : Ω, (fraction W.1) ^ 2) / (Fintype.card Ω : ℝ) - p ^ 2 := by
        have hsum_exp : ∑ W : Ω, (fraction W.1 - p) ^ 2 =
            (∑ W : Ω, (fraction W.1) ^ 2) - 2 * p * (∑ W : Ω, fraction W.1) +
              (Fintype.card Ω : ℝ) * p ^ 2 := by
          have : ∀ W : Ω, (fraction W.1 - p) ^ 2 =
              (fraction W.1) ^ 2 - 2 * p * fraction W.1 + p ^ 2 := fun W => by ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hsum_f : ∑ W : Ω, fraction W.1 = p * (Fintype.card Ω : ℝ) :=
          (div_eq_iff hΩR).mp hmean_sum
        rw [hsum_exp, hsum_f]
        field_simp [hΩR]
        ring
      rw [hexp_expand, hexpf2, hexpX2]
      unfold variance
      change ((K_nat : ℝ) * p +
          (K_nat : ℝ) * ((K_nat : ℝ) - 1) * p * ((N_nat : ℝ) * p - 1) / ((N_nat : ℝ) - 1)) /
          (K_nat : ℝ) ^ 2 - p ^ 2 =
        p * (1 - p) * ((N_nat : ℝ) - (K_nat : ℝ)) / ((K_nat : ℝ) * ((N_nat : ℝ) - 1))
      field_simp [hKR, hN1R]
      ring
    · have hnm_eq1 : n * m = 1 := by omega
      have hd_eq1 : d = 1 := by omega
      have hW_top : ∀ W : Ω, W.1 = ⊤ := fun W =>
        Submodule.eq_top_of_finrank_eq (by rw [W.2, hfinE, hnm_eq1, hd_eq1])
      have hzero : (∑ W : Ω, (fraction W.1 - p) ^ 2) / (Fintype.card Ω : ℝ) = 0 := by
        have : ∀ W : Ω, (fraction W.1 - p) ^ 2 = 0 := fun W => by rw [hW_top W]; simp [p]
        simp [this]
      rw [hzero]
      unfold variance
      dsimp only
      rw [hnm_eq1, hd_eq1, sub_self, mul_zero, zero_div]
  have hvar_eq : expectation (fun W : Ω => (fraction W.1 - p) ^ 2) = variance F n m d := by
    rw [hexp_eq]; exact hvar_sum
  have hcantelli : ∀ s : ℝ, 0 < s → tail F n m d (p + s) ≤ variance F n m d / (variance F n m d + s ^ 2) := by
    intro s hs
    unfold tail
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card]
    exact cantelli_fin (fun W : Ω => fraction W.1) p (variance F n m d) s hΩ_pos hmean_sum hvar_sum hs
  have hhit_eq : hit F n m d =
      ((Finset.univ.filter (fun W : Ω => 0 < fraction W.1)).card : ℝ) / (Fintype.card Ω : ℝ) := by
    unfold hit
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card]
  have hpos_iff : ∀ W : Ω, 0 < fraction W.1 ↔ 0 < X W := fun W => by
    rw [hfrac_X W, div_pos_iff_of_pos_right (Nat.cast_pos.mpr hK_pos), Nat.cast_pos]
  have hbonf : 1 < n * m →
      (K_nat : ℝ) * p - (K_nat : ℝ) * ((K_nat : ℝ) - 1) / 2 * p * ((N_nat : ℝ) * p - 1) / ((N_nat : ℝ) - 1) ≤
        hit F n m d ∧ hit F n m d ≤ (K_nat : ℝ) * p := by
    intro hnm1
    have hfil : Finset.univ.filter (fun W : Ω => 0 < fraction W.1) =
        Finset.univ.filter (fun W : Ω => 0 < X W) := by
      ext W; simp [hpos_iff]
    rw [hhit_eq, hfil]
    have hb := bonferroni_fin X ((K_nat : ℝ) * p)
      ((K_nat : ℝ) * ((K_nat : ℝ) - 1) * p * ((N_nat : ℝ) * p - 1) / ((N_nat : ℝ) - 1))
      hΩ_pos hexpX (hfact2 hnm1)
    have hrew : (K_nat : ℝ) * ((K_nat : ℝ) - 1) * p * ((N_nat : ℝ) * p - 1) / ((N_nat : ℝ) - 1) / 2 =
        (K_nat : ℝ) * ((K_nat : ℝ) - 1) / 2 * p * ((N_nat : ℝ) * p - 1) / ((N_nat : ℝ) - 1) := by
      ring
    rw [hrew] at hb
    exact hb
  have hpz : 0 < p → p ^ 2 / (variance F n m d + p ^ 2) ≤ hit F n m d := by
    intro hp_pos
    rw [hhit_eq]
    have hnn : ∀ W : Ω, 0 ≤ fraction W.1 := fun W => by
      rw [hfrac_X W]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact paley_zygmund_fin (fun W : Ω => fraction W.1) p (variance F n m d) hΩ_pos
      hnn hmean_sum hvar_sum hp_pos
  exact ⟨hp_formula, hmean_eq, hvar_eq, hcantelli, hbonf, hpz⟩

end OMA.S_mo_495084

theorem OMA.solution : type_of% @OMA.S_mo_495084.main :=
  OMA.S_mo_495084.main_proof
