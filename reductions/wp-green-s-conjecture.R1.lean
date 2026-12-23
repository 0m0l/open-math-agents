import OMAStatements.S_wp_green_s_conjecture

/-!
Reduction of Green's canonical syzygy conjecture for smooth projective nonhyperelliptic curves
into the low-genus regime (3 <= sectionRank f canonical <= 9, proved by Noether, Enriques-Babbage,
Petri, Schreyer 1986, and Mukai 2010) and the higher-genus regime (10 <= sectionRank f canonical).

Unconditional results established before splitting:
1. Uniqueness of the Clifford index (cliffordIndex_unique): IsCliffordIndex f canonical c_1 and
   IsCliffordIndex f canonical c_2 imply c_1 = c_2, together with divisor-group closure and degree
   linearity for Serre-dual complements canonical - D (canonical_sub_props).
2. Graded multiplication of rational sections (mul_mem_sections): for any divisors D_1, D_2 on an
   integral locally Noetherian curve, s_1 in Sections f D_1 and s_2 in Sections f D_2 imply
   s_1 * s_2 in Sections f (D_1 + D_2) via valuation additivity Scheme.ord_mul.
3. Unconditional chain-complex differential law Koszul d^2 = 0 (koszul_dd_eq_zero): for every
   divisor D and indices p, q, (y, z) in koszulGraph f D (p + 1) q implies
   (z, 0) in koszulGraph f D p (q + 1) via fixed-point-free simplicial sign involution, reducing
   the bidirectional KoszulExact condition at positive homological degree to cycle surjectivity
   (koszulExact_succ_iff).
-/

open AlgebraicGeometry CategoryTheory Order TopologicalSpace OMA.S_wp_green_s_conjecture
open scoped AlgebraicGeometry BigOperators TensorProduct

namespace OMA.R_wp_green_s_conjecture_R1

private lemma cliffordIndex_unique {K : Type} [Field K] {C : Scheme}
    [IsIntegral C] [IsLocallyNoetherian C] (f : C ⟶ FieldSpec K)
    (canonical : C →₀ ℤ) {c₁ c₂ : ℤ}
    (hc₁ : IsCliffordIndex f canonical c₁) (hc₂ : IsCliffordIndex f canonical c₂) :
    c₁ = c₂ := by
  rcases hc₁ with ⟨hr₁, rfl⟩ | ⟨hr₁, hleast₁⟩ <;>
    rcases hc₂ with ⟨hr₂, rfl⟩ | ⟨hr₂, hleast₂⟩
  · rfl
  · omega
  · omega
  · exact hleast₁.unique hleast₂

private lemma isDivisor_sub {C : Scheme} {D₁ D₂ : C →₀ ℤ}
    (h₁ : IsDivisor D₁) (h₂ : IsDivisor D₂) : IsDivisor (D₁ - D₂) := by
  intro x hx
  rw [Finsupp.sub_apply] at hx
  by_cases h1x : D₁ x = 0
  · have h2x : D₂ x ≠ 0 := by omega
    exact h₂ x h2x
  · exact h₁ x h1x

private lemma degree_add {C : Scheme} (D₁ D₂ : C →₀ ℤ) :
    degree (D₁ + D₂) = degree D₁ + degree D₂ := by
  unfold degree
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma degree_neg {C : Scheme} (D : C →₀ ℤ) :
    degree (-D) = -degree D := by
  unfold degree
  rw [Finsupp.sum_neg_index (fun _ => rfl)]
  unfold Finsupp.sum
  rw [Finset.sum_neg_distrib]

private lemma degree_sub {C : Scheme} (D₁ D₂ : C →₀ ℤ) :
    degree (D₁ - D₂) = degree D₁ - degree D₂ := by
  rw [sub_eq_add_neg, degree_add, degree_neg, sub_eq_add_neg]

private lemma canonical_sub_props {K : Type} [Field K] {C : Scheme}
    [IsIntegral C] [IsLocallyNoetherian C] {f : C ⟶ FieldSpec K}
    {canonical : C →₀ ℤ} (hcan : IsCanonical f canonical) (D : C →₀ ℤ) (hD : IsDivisor D) :
    IsDivisor (canonical - D) ∧ degree (canonical - D) = degree canonical - degree D := by
  rcases hcan with ⟨_, _, hcan_div, _⟩
  exact ⟨isDivisor_sub hcan_div hD, degree_sub canonical D⟩

private lemma mul_mem_sections {K : Type} [Field K] {C : Scheme}
    [IsIntegral C] [IsLocallyNoetherian C] (f : C ⟶ FieldSpec K)
    {D₁ D₂ : C →₀ ℤ} {s₁ s₂ : C.functionField}
    (hs₁ : s₁ ∈ Sections f D₁) (hs₂ : s₂ ∈ Sections f D₂) :
    s₁ * s₂ ∈ Sections f (D₁ + D₂) := by
  unfold Sections at hs₁ hs₂
  refine @Submodule.span_induction K C.functionField _ _
    (@Algebra.toModule K C.functionField _ _ (curveAlgebra f))
    _ (fun a _ => a * s₂ ∈ Sections f (D₁ + D₂)) ?_ ?_ ?_ ?_ _ hs₁
  · intro a ha
    refine @Submodule.span_induction K C.functionField _ _
      (@Algebra.toModule K C.functionField _ _ (curveAlgebra f))
      _ (fun b _ => a * b ∈ Sections f (D₁ + D₂)) ?_ ?_ ?_ ?_ _ hs₂
    · intro b hb
      unfold Sections
      refine @Submodule.subset_span K C.functionField _ _
        (@Algebra.toModule K C.functionField _ _ (curveAlgebra f)) _ (a * b) ?_
      rcases eq_or_ne a 0 with rfl | ha0
      · exact Or.inl (zero_mul b)
      · rcases eq_or_ne b 0 with rfl | hb0
        · exact Or.inl (mul_zero a)
        · rcases ha with rfl | ha'
          · exact absurd rfl ha0
          · rcases hb with rfl | hb'
            · exact absurd rfl hb0
            · refine Or.inr fun x hx => ?_
              have h1 := ha' x hx
              have h2 := hb' x hx
              rw [Scheme.ord_mul ha0 hb0, Finsupp.add_apply]
              omega
    · rw [mul_zero]
      exact (Sections f (D₁ + D₂)).zero_mem
    · intro b₁ b₂ _ _ ih₁ ih₂
      rw [mul_add]
      exact (Sections f (D₁ + D₂)).add_mem ih₁ ih₂
    · intro k b _ ih
      change a * (stalkConstants f (genericPoint C) k * b) ∈ Sections f (D₁ + D₂)
      rw [mul_left_comm a (stalkConstants f (genericPoint C) k) b]
      exact (Sections f (D₁ + D₂)).smul_mem k ih
  · rw [zero_mul]
    exact (Sections f (D₁ + D₂)).zero_mem
  · intro a₁ a₂ _ _ ih₁ ih₂
    rw [add_mul]
    exact (Sections f (D₁ + D₂)).add_mem ih₁ ih₂
  · intro k a _ ih
    change (stalkConstants f (genericPoint C) k * a) * s₂ ∈ Sections f (D₁ + D₂)
    rw [mul_assoc (stalkConstants f (genericPoint C) k) a s₂]
    exact (Sections f (D₁ + D₂)).smul_mem k ih

private lemma succAbove_comp_swap {p : ℕ} (i : Fin (p + 2)) (j : Fin (p + 1))
    (hji : j.val < i.val) (k : Fin p) :
    i.succAbove (j.succAbove k) =
      (⟨j.val, by omega⟩ : Fin (p + 2)).succAbove
        ((⟨i.val - 1, by omega⟩ : Fin (p + 1)).succAbove k) := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, apply_ite Fin.val, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

private lemma koszul_dd_eq_zero {K : Type} [Field K] {C : Scheme}
    [IsIntegral C] [IsLocallyNoetherian C] (f : C ⟶ FieldSpec K)
    (D : C →₀ ℤ) (p q : ℕ) {y : KoszulSpace f D (p + 2) q}
    {z : KoszulSpace f D (p + 1) (q + 1)}
    (hyz : (y, z) ∈ koszulGraph f D (p + 1) q) :
    (z, 0) ∈ koszulGraph f D p (q + 1) := by
  have hmem : ((y, z).2, (0 : KoszulSpace f D p (q + 2))) ∈ koszulGraph f D p (q + 1) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hyz
    · rintro ⟨y₀, z₀⟩ ⟨v, s, w, hw, hpair⟩
      have hz₀ : z₀ = ∑ i : Fin (p + 2), (-1 : K) ^ i.val •
          (exteriorPower.ιMulti K (p + 1) (fun j => v (i.succAbove j)) ⊗ₜ[K] w i) :=
        congr_arg Prod.snd hpair
      rw [hz₀]
      have hdiv_eq : D + ((q + 1 : ℕ) : ℤ) • D = ((q + 2 : ℕ) : ℤ) • D := by
        have hcast : ((q + 2 : ℕ) : ℤ) = 1 + ((q + 1 : ℕ) : ℤ) := by omega
        rw [hcast, add_smul, one_smul]
      let u : Fin (p + 2) → Fin (p + 1) → Sections f (((q + 2 : ℕ) : ℤ) • D) :=
        fun i j => ⟨(v (i.succAbove j)).val * (w i).val,
          hdiv_eq ▸ mul_mem_sections f (v (i.succAbove j)).prop (w i).prop⟩
      let bdry : Fin (p + 2) → KoszulSpace f D p (q + 2) :=
        fun i => ∑ j : Fin (p + 1), (-1 : K) ^ j.val •
          (exteriorPower.ιMulti K p (fun k => v (i.succAbove (j.succAbove k))) ⊗ₜ[K] u i j)
      have hgen_mem : ∀ i : Fin (p + 2),
          (exteriorPower.ιMulti K (p + 1) (fun j => v (i.succAbove j)) ⊗ₜ[K] w i, bdry i) ∈
            koszulGraph f D p (q + 1) := by
        intro i
        apply Submodule.subset_span
        exact ⟨fun j => v (i.succAbove j), w i, u i, fun j => rfl, rfl⟩
      have hsum_mem :
          (∑ i : Fin (p + 2), (-1 : K) ^ i.val •
              (exteriorPower.ιMulti K (p + 1) (fun j => v (i.succAbove j)) ⊗ₜ[K] w i),
            ∑ i : Fin (p + 2), (-1 : K) ^ i.val • bdry i) ∈ koszulGraph f D p (q + 1) := by
        have h : (∑ i : Fin (p + 2), (-1 : K) ^ i.val •
            (exteriorPower.ιMulti K (p + 1) (fun j => v (i.succAbove j)) ⊗ₜ[K] w i, bdry i)) ∈
            koszulGraph f D p (q + 1) :=
          (koszulGraph f D p (q + 1)).sum_mem
            (fun i _ => Submodule.smul_mem _ _ (hgen_mem i))
        have hpair_eq :
            (∑ i : Fin (p + 2), (-1 : K) ^ i.val •
                (exteriorPower.ιMulti K (p + 1) (fun j => v (i.succAbove j)) ⊗ₜ[K] w i),
              ∑ i : Fin (p + 2), (-1 : K) ^ i.val • bdry i) =
            ∑ i : Fin (p + 2), (-1 : K) ^ i.val •
              (exteriorPower.ιMulti K (p + 1) (fun j => v (i.succAbove j)) ⊗ₜ[K] w i, bdry i) := by
          ext <;> simp [Prod.fst_sum, Prod.snd_sum]
        rwa [hpair_eq]
      suffices hvanish : (∑ i : Fin (p + 2), (-1 : K) ^ i.val • bdry i) = 0 by
        rwa [hvanish] at hsum_mem
      have hprod_sum :
          (∑ i : Fin (p + 2), (-1 : K) ^ i.val • bdry i) =
          ∑ ij : Fin (p + 2) × Fin (p + 1),
            ((-1 : K) ^ (ij.1.val + ij.2.val)) •
              (exteriorPower.ιMulti K p
                (fun k => v (ij.1.succAbove (ij.2.succAbove k))) ⊗ₜ[K] u ij.1 ij.2) := by
        simp only [bdry, Finset.smul_sum, smul_smul, ← pow_add]
        exact (Fintype.sum_prod_type
          (fun ij : Fin (p + 2) × Fin (p + 1) =>
            ((-1 : K) ^ (ij.1.val + ij.2.val)) •
              (exteriorPower.ιMulti K p
                (fun k => v (ij.1.succAbove (ij.2.succAbove k))) ⊗ₜ[K] u ij.1 ij.2))).symm
      rw [hprod_sum]
      refine Finset.sum_involution
        (fun ij _ => if hij : ij.2.val < ij.1.val
          then (⟨ij.2.val, by omega⟩, ⟨ij.1.val - 1, by omega⟩)
          else (⟨ij.2.val + 1, by omega⟩, ⟨ij.1.val, by omega⟩))
        ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ _
        have hu_swap : ∀ (a : Fin (p + 2)) (b : Fin (p + 1)) (hba : b.val < a.val),
            u a b = u ⟨b.val, by omega⟩ ⟨a.val - 1, by omega⟩ := by
          intro a b hba
          apply Subtype.ext
          have hb_eq : a.succAbove b = ⟨b.val, by omega⟩ := by
            ext
            simp only [Fin.succAbove, Fin.lt_def, apply_ite Fin.val, Fin.val_castSucc, Fin.val_succ]
            split_ifs <;> omega
          have ha_eq : (⟨b.val, by omega⟩ : Fin (p + 2)).succAbove ⟨a.val - 1, by omega⟩ = a := by
            ext
            simp only [Fin.succAbove, Fin.lt_def, apply_ite Fin.val, Fin.val_castSucc, Fin.val_succ]
            split_ifs <;> omega
          dsimp only [u]
          rw [hb_eq, ha_eq, hw a, hw ⟨b.val, by omega⟩]
          ring
        by_cases hij : j.val < i.val
        · rw [dif_pos hij]
          dsimp only
          have hfun : (fun k => v (i.succAbove (j.succAbove k))) =
              (fun k => v ((⟨j.val, by omega⟩ : Fin (p + 2)).succAbove
                ((⟨i.val - 1, by omega⟩ : Fin (p + 1)).succAbove k))) := by
            ext k
            rw [succAbove_comp_swap i j hij k]
          rw [← hfun, ← hu_swap i j hij, ← add_smul]
          have hexp : i.val + j.val = (j.val + (i.val - 1)) + 1 := by omega
          have hcoef : (-1 : K) ^ (i.val + j.val) + (-1 : K) ^ (j.val + (i.val - 1)) = 0 := by
            rw [hexp, pow_succ]
            ring
          rw [hcoef, zero_smul]
        · rw [dif_neg hij]
          dsimp only
          have hij' : i.val < j.val + 1 := by omega
          let i' : Fin (p + 2) := ⟨j.val + 1, by omega⟩
          let j' : Fin (p + 1) := ⟨i.val, by omega⟩
          have hij_eq : (⟨j'.val, by omega⟩ : Fin (p + 2)) = i := Fin.ext rfl
          have hji_eq : (⟨i'.val - 1, by omega⟩ : Fin (p + 1)) = j := Fin.ext rfl
          have hfun : (fun k => v (i'.succAbove (j'.succAbove k))) =
              (fun k => v (i.succAbove (j.succAbove k))) := by
            ext k
            rw [succAbove_comp_swap i' j' hij' k, hij_eq, hji_eq]
          have hu_eq : u i' j' = u i j := by
            rw [hu_swap i' j' hij', hij_eq, hji_eq]
          rw [hfun, hu_eq, ← add_smul]
          have hexp : (j.val + 1) + i.val = (i.val + j.val) + 1 := by omega
          have hcoef : (-1 : K) ^ (i.val + j.val) + (-1 : K) ^ ((j.val + 1) + i.val) = 0 := by
            rw [hexp, pow_succ]
            ring
          rw [hcoef, zero_smul]
      · intro ⟨i, j⟩ _ _
        by_cases hij : j.val < i.val
        · rw [dif_pos hij]
          intro h
          have h1 := congr_arg (fun x => x.1.val) h
          dsimp only at h1
          omega
        · rw [dif_neg hij]
          intro h
          have h1 := congr_arg (fun x => x.1.val) h
          dsimp only at h1
          omega
      · intro _ _; exact Finset.mem_univ _
      · intro ⟨i, j⟩ _
        by_cases hij : j.val < i.val
        · rw [dif_pos hij]
          have hnot : ¬ (i.val - 1 < j.val) := by omega
          rw [dif_neg hnot]
          ext
          · dsimp only; omega
          · dsimp only
        · rw [dif_neg hij]
          have hlt : i.val < j.val + 1 := by omega
          rw [dif_pos hlt]
          ext
          · dsimp only
          · dsimp only; omega
    · exact Submodule.zero_mem _
    · intro a b _ _ iha ihb
      simpa using Submodule.add_mem _ iha ihb
    · intro c a _ iha
      simpa [Prod.smul_mk] using Submodule.smul_mem _ c iha
  exact hmem

private lemma koszulExact_succ_iff {K : Type} [Field K] {C : Scheme}
    [IsIntegral C] [IsLocallyNoetherian C] (f : C ⟶ FieldSpec K)
    (D : C →₀ ℤ) (p q : ℕ) :
    KoszulExact f D (p + 1) q ↔
      ∀ z : KoszulSpace f D (p + 1) (q + 1),
        (z, 0) ∈ koszulGraph f D p (q + 1) →
        ∃ y : KoszulSpace f D (p + 2) q, (y, z) ∈ koszulGraph f D (p + 1) q := by
  unfold KoszulExact
  refine forall_congr' fun z => ⟨fun h => h.mp, fun h => ⟨h, ?_⟩⟩
  rintro ⟨y, hyz⟩
  exact koszul_dd_eq_zero f D p q hyz

def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (C : Scheme) [IsIntegral C] [IsLocallyNoetherian C] (f : C ⟶ FieldSpec K),
    Smooth f → IsProjectiveOver f → topologicalKrullDim C = 1 →
    IsNonhyperelliptic f →
    ∀ canonical : C →₀ ℤ, IsCanonical f canonical →
    3 ≤ sectionRank f canonical → sectionRank f canonical ≤ 9 →
    (∀ D : C →₀ ℤ, IsDivisor D →
      IsDivisor (canonical - D) ∧ degree (canonical - D) = degree canonical - degree D) →
    (∀ c₁ c₂ : ℤ, IsCliffordIndex f canonical c₁ → IsCliffordIndex f canonical c₂ → c₁ = c₂) →
    (∀ p q : ℕ, KoszulExact f canonical (p + 1) q ↔
      ∀ z : KoszulSpace f canonical (p + 1) (q + 1),
        (z, 0) ∈ koszulGraph f canonical p (q + 1) →
        ∃ y : KoszulSpace f canonical (p + 2) q, (y, z) ∈ koszulGraph f canonical (p + 1) q) →
    ∀ c : ℤ, IsCliffordIndex f canonical c →
    ∀ p : ℕ, (∀ i ≤ p, ∀ q ≥ 1, KoszulExact f canonical i q) ↔ (p : ℤ) < c

def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (C : Scheme) [IsIntegral C] [IsLocallyNoetherian C] (f : C ⟶ FieldSpec K),
    Smooth f → IsProjectiveOver f → topologicalKrullDim C = 1 →
    IsNonhyperelliptic f →
    ∀ canonical : C →₀ ℤ, IsCanonical f canonical →
    10 ≤ sectionRank f canonical →
    (∀ D : C →₀ ℤ, IsDivisor D →
      IsDivisor (canonical - D) ∧ degree (canonical - D) = degree canonical - degree D) →
    (∀ c₁ c₂ : ℤ, IsCliffordIndex f canonical c₁ → IsCliffordIndex f canonical c₂ → c₁ = c₂) →
    (∀ p q : ℕ, KoszulExact f canonical (p + 1) q ↔
      ∀ z : KoszulSpace f canonical (p + 1) (q + 1),
        (z, 0) ∈ koszulGraph f canonical p (q + 1) →
        ∃ y : KoszulSpace f canonical (p + 2) q, (y, z) ∈ koszulGraph f canonical (p + 1) q) →
    ∀ c : ℤ, IsCliffordIndex f canonical c →
    ∀ p : ℕ, (∀ i ≤ p, ∀ q ≥ 1, KoszulExact f canonical i q) ↔ (p : ℤ) < c

theorem main : H1 → H2 → type_of% @OMA.S_wp_green_s_conjecture.main := by
  intro h1 h2 K _ _ _ C _ _ f hsm hproj hdim hnh canonical hcan hg3 c hc p
  by_cases hg9 : sectionRank f canonical ≤ 9
  · exact h1 K C f hsm hproj hdim hnh canonical hcan hg3 hg9
      (canonical_sub_props hcan) (fun _ _ => cliffordIndex_unique f canonical)
      (koszulExact_succ_iff f canonical) c hc p
  · have hg10 : 10 ≤ sectionRank f canonical := by omega
    exact h2 K C f hsm hproj hdim hnh canonical hcan hg10
      (canonical_sub_props hcan) (fun _ _ => cliffordIndex_unique f canonical)
      (koszulExact_succ_iff f canonical) c hc p

end OMA.R_wp_green_s_conjecture_R1
