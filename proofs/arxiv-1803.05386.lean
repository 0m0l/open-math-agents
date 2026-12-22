import OMAStatements.S_arxiv_1803_05386

namespace Arxiv180305386
private lemma z_f3 {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) : ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three f
abbrev z_R3 := MvPolynomial (Fin 3) ℂ
abbrev z_R2 := MvPolynomial (Fin 2) ℂ
abbrev z_P2 := Projectivization ℂ (Fin 3 → ℂ)
abbrev z_M3 := Matrix (Fin 3) (Fin 3) ℂ
open MvPolynomial
def IsEssArr {d : ℕ} (a : Fin d → (Fin 3 → ℂ)) : Prop :=
  (∀ i, a i ≠ 0) ∧
  (∀ i j, i ≠ j → ∀ c : ℂ, a i ≠ c • a j) ∧
  (∀ p : z_P2, OMA.S_arxiv_1803_05386.mult a p < d)
def HasJacSyzygy {d : ℕ} (a : Fin d → (Fin 3 → ℂ)) (q : ℕ) : Prop :=
  ∃ A : Fin 3 → z_R3,
    (∃ k, A k ≠ 0) ∧
    (∀ k, (A k).IsHomogeneous q) ∧
    ∑ k : Fin 3, A k * pderiv k (OMA.S_arxiv_1803_05386.defEq a) = 0
noncomputable def mdr {d : ℕ} (a : Fin d → (Fin 3 → ℂ)) : ℕ :=
  sInf {q : ℕ | HasJacSyzygy a q}
theorem lineForm_isHomogeneous_one {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    (OMA.S_arxiv_1803_05386.lineForm v).IsHomogeneous 1 ∧
      OMA.S_arxiv_1803_05386.lineForm v ≠ 0 := by
  refine ⟨?_, ?_⟩
  · unfold OMA.S_arxiv_1803_05386.lineForm
    exact IsHomogeneous.sum _ _ _ fun k _ => by
      simpa using (isHomogeneous_C (Fin 3) (v k)).mul (isHomogeneous_X ℂ k)
  · intro h0
    apply hv
    ext k
    have hc := congr_arg (coeff (Finsupp.single k 1)) h0
    simp only [OMA.S_arxiv_1803_05386.lineForm, coeff_sum, coeff_C_mul, coeff_X, coeff_zero] at hc
    rw [Finset.sum_eq_single k] at hc
    · simpa using hc
    · intro j _ hjk
      have hne : Finsupp.single j 1 ≠ Finsupp.single k 1 := fun he =>
        hjk (by simpa [Finsupp.single_eq_single_iff] using he)
      simp [hne]
    · simp
theorem defEq_isHomogeneous {d : ℕ} (a : Fin d → (Fin 3 → ℂ)) (ha : ∀ i, a i ≠ 0) :
    (OMA.S_arxiv_1803_05386.defEq a).IsHomogeneous d ∧ OMA.S_arxiv_1803_05386.defEq a ≠ 0 := by
  refine ⟨?_, ?_⟩
  · unfold OMA.S_arxiv_1803_05386.defEq
    simpa using IsHomogeneous.prod (s := Finset.univ)
      (fun i => OMA.S_arxiv_1803_05386.lineForm (a i)) (fun _ => 1)
      (fun i _ => (lineForm_isHomogeneous_one (ha i)).1)
  · unfold OMA.S_arxiv_1803_05386.defEq
    rw [Finset.prod_ne_zero_iff]
    exact fun i _ => (lineForm_isHomogeneous_one (ha i)).2
theorem euler_defEq {d : ℕ} (a : Fin d → (Fin 3 → ℂ)) (ha : ∀ i, a i ≠ 0) :
    ∑ k : Fin 3, X k * pderiv k (OMA.S_arxiv_1803_05386.defEq a) =
      (d : ℂ) • OMA.S_arxiv_1803_05386.defEq a := by
  have hhom := (defEq_isHomogeneous a ha).1
  simpa [Algebra.smul_def, smul_eq_C_mul] using hhom.sum_X_mul_pderiv
theorem pderiv_defEq_isHomogeneous {d : ℕ} (_hd : 1 ≤ d) (a : Fin d → (Fin 3 → ℂ))
    (ha : ∀ i, a i ≠ 0) (k : Fin 3) :
    (pderiv k (OMA.S_arxiv_1803_05386.defEq a)).IsHomogeneous (d - 1) :=
  (defEq_isHomogeneous a ha).1.pderiv (i := k)
theorem hasJacSyzygy_sub_one {d : ℕ} (hd : 1 ≤ d) (a : Fin d → (Fin 3 → ℂ))
    (ha : ∀ i, a i ≠ 0) : HasJacSyzygy a (d - 1) := by
  set f := OMA.S_arxiv_1803_05386.defEq a
  have hf_ne : f ≠ 0 := (defEq_isHomogeneous a ha).2
  have hex : ∃ k : Fin 3, pderiv k f ≠ 0 := by
    by_contra hall
    push Not at hall
    have he := euler_defEq a ha
    simp only [f, hall, mul_zero, Finset.sum_const_zero] at he
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hf_ne ((smul_eq_zero.mp he.symm).resolve_left hd0)
  rcases hex with ⟨k₀, hk₀⟩
  let k₁ : Fin 3 := k₀ + 1
  have hne : k₀ ≠ k₁ := by
    intro h
    have hv := congr_arg Fin.val h
    simp [k₁, Fin.val_add] at hv
    omega
  refine ⟨fun k => if k = k₀ then pderiv k₁ f else if k = k₁ then -pderiv k₀ f else 0,
    ⟨k₁, ?_⟩, ?_, ?_⟩
  · simp [hne.symm, hk₀]
  · intro k
    by_cases h0 : k = k₀
    · simpa [h0] using pderiv_defEq_isHomogeneous hd a ha k₁
    · by_cases h1 : k = k₁
      · simpa [h1, if_neg hne.symm] using (pderiv_defEq_isHomogeneous hd a ha k₀).neg
      · simpa [h0, h1] using isHomogeneous_zero (Fin 3) ℂ (d - 1)
  · have hsum : ∀ g : Fin 3 → z_R3,
        ∑ k : Fin 3, g k = g k₀ + g k₁ + ∑ k ∈ Finset.univ.erase k₁ |>.erase k₀, g k := by
      intro g
      have hmem1 : k₁ ∈ Finset.univ := Finset.mem_univ k₁
      have hmem0 : k₀ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k₀⟩
      rw [← Finset.add_sum_erase _ g hmem1, ← Finset.add_sum_erase _ g hmem0]
      ring
    rw [hsum]
    have hrest : ∑ k ∈ (Finset.univ.erase k₁).erase k₀,
        (if k = k₀ then pderiv k₁ f else if k = k₁ then -pderiv k₀ f else 0) * pderiv k f = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk0 : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      have hk1 : k ≠ k₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hk0, hk1]
    rw [hrest]
    simp [hne.symm]
    ring
theorem hasJacSyzygy_mdr {d : ℕ} (hd : 1 ≤ d) (a : Fin d → (Fin 3 → ℂ))
    (ha : ∀ i, a i ≠ 0) : HasJacSyzygy a (mdr a) :=
  Nat.sInf_mem (s := {q : ℕ | HasJacSyzygy a q}) ⟨d - 1, hasJacSyzygy_sub_one hd a ha⟩
theorem mdr_le {d : ℕ} (a : Fin d → (Fin 3 → ℂ)) {q : ℕ} (hq : HasJacSyzygy a q) :
    mdr a ≤ q :=
  Nat.sInf_le hq
theorem mdr_le_sub_one {d : ℕ} (hd : 1 ≤ d) (a : Fin d → (Fin 3 → ℂ))
    (ha : ∀ i, a i ≠ 0) : mdr a ≤ d - 1 :=
  mdr_le a (hasJacSyzygy_sub_one hd a ha)
section
open MvPolynomial OMA.S_arxiv_1803_05386
open scoped BigOperators Matrix Classical
abbrev a_h := Fin 3 → ℂ
abbrev a_r := Projectivization ℂ a_h
abbrev a_i := z_R3
abbrev a_v := z_M3
abbrev a_y := Polynomial ℂ
def a_k (u v : a_h) : a_h := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
theorem a_aq (u v : a_h) : u ⬝ᵥ a_k u v = 0 := by simp [dotProduct, z_f3, a_k]; ring
theorem a_ar (u v : a_h) : v ⬝ᵥ a_k u v = 0 := by simp [dotProduct, z_f3, a_k]; ring
theorem a_2 {u v : a_h} (_hu : u ≠ 0) (hv : v ≠ 0) (hnp : ∀ c : ℂ, u ≠ c • v) : a_k u v ≠ 0 := by
  intro h0; have h00 : u 1 * v 2 - u 2 * v 1 = 0 := by simpa [a_k] using congr_fun h0 0
  have h01 : u 2 * v 0 - u 0 * v 2 = 0 := by simpa [a_k] using congr_fun h0 1
  have h02 : u 0 * v 1 - u 1 * v 0 = 0 := by simpa [a_k] using congr_fun h0 2
  by_cases hv0 : v 0 ≠ 0
  · apply hnp (u 0 / v 0); ext k; fin_cases k <;> simp
    · exact (div_mul_cancel₀ _ hv0).symm
    · rw [div_mul_eq_mul_div, eq_div_iff hv0]; linear_combination -h02
    · rw [div_mul_eq_mul_div, eq_div_iff hv0]; linear_combination h01
  · push Not at hv0
    by_cases hv1 : v 1 ≠ 0
    · apply hnp (u 1 / v 1); ext k; fin_cases k <;> simp
      · rw [hv0, mul_zero]; exact (mul_eq_zero.mp (by rw [hv0] at h02; linear_combination h02 : u 0 * v 1 = 0)).resolve_right hv1
      · exact (div_mul_cancel₀ _ hv1).symm
      · rw [div_mul_eq_mul_div, eq_div_iff hv1]; linear_combination -h00
    · push Not at hv1
      have hv2 : v 2 ≠ 0 := by intro hv2; apply hv; ext k; fin_cases k <;> assumption
      apply hnp (u 2 / v 2); ext k; fin_cases k <;> simp
      · rw [hv0, mul_zero]; exact (mul_eq_zero.mp (by rw [hv0] at h01; linear_combination -h01 : u 0 * v 2 = 0)).resolve_right hv2
      · rw [hv1, mul_zero]; exact (mul_eq_zero.mp (by rw [hv1] at h00; linear_combination h00 : u 1 * v 2 = 0)).resolve_right hv2
      · exact (div_mul_cancel₀ _ hv2).symm
theorem a_aj {u v w : a_h} (hu : u ≠ 0) (hv : v ≠ 0) (hnp : ∀ c : ℂ, u ≠ c • v) (huw : u ⬝ᵥ w = 0) (hvw : v ⬝ᵥ w = 0) : ∃ c : ℂ, w = c • a_k u v := by
  set q := a_k u v; have hq : q ≠ 0 := a_2 hu hv hnp; have huw' : u 0 * w 0 + u 1 * w 1 + u 2 * w 2 = 0 := by
    simpa [dotProduct, z_f3, add_assoc] using huw
  have hvw' : v 0 * w 0 + v 1 * w 1 + v 2 * w 2 = 0 := by simpa [dotProduct, z_f3, add_assoc] using hvw
  have h01 : q 0 * w 1 = q 1 * w 0 := by simp only [q, a_k, Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination v 2 * huw' - u 2 * hvw'
  have h02 : q 0 * w 2 = q 2 * w 0 := by simp only [q, a_k, Matrix.cons_val_zero, Matrix.cons_val]; linear_combination -v 1 * huw' + u 1 * hvw'
  have h12 : q 1 * w 2 = q 2 * w 1 := by simp only [q, a_k, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linear_combination v 0 * huw' - u 0 * hvw'
  by_cases hq0 : q 0 ≠ 0
  · refine ⟨w 0 / q 0, ?_⟩; ext k; fin_cases k <;> simp
    · exact (div_mul_cancel₀ _ hq0).symm
    · rw [div_mul_eq_mul_div, eq_div_iff hq0]; linear_combination h01
    · rw [div_mul_eq_mul_div, eq_div_iff hq0]; linear_combination h02
  · push Not at hq0
    by_cases hq1 : q 1 ≠ 0
    · refine ⟨w 1 / q 1, ?_⟩; ext k; fin_cases k <;> simp
      · rw [hq0, mul_zero]; exact (mul_eq_zero.mp (by rw [hq0] at h01; linear_combination -h01 : q 1 * w 0 = 0)).resolve_left hq1
      · exact (div_mul_cancel₀ _ hq1).symm
      · rw [div_mul_eq_mul_div, eq_div_iff hq1]; linear_combination h12
    · push Not at hq1
      have hq2 : q 2 ≠ 0 := by intro hq2; apply hq; ext k; fin_cases k <;> assumption
      refine ⟨w 2 / q 2, ?_⟩; ext k; fin_cases k <;> simp
      · rw [hq0, mul_zero]; exact (mul_eq_zero.mp (by rw [hq0] at h02; linear_combination -h02 : q 2 * w 0 = 0)).resolve_left hq2
      · rw [hq1, mul_zero]; exact (mul_eq_zero.mp (by rw [hq1] at h12; linear_combination -h12 : q 2 * w 1 = 0)).resolve_left hq2
      · exact (div_mul_cancel₀ _ hq2).symm
noncomputable def a_n {u v : a_h} (hu : u ≠ 0) (hv : v ≠ 0) (hnp : ∀ c : ℂ, u ≠ c • v) : a_r := Projectivization.mk ℂ (a_k u v) (a_2 hu hv hnp)
theorem a_K (u : a_h) {w : a_h} (hw : w ≠ 0) : u ⬝ᵥ (Projectivization.mk ℂ w hw).rep = 0 ↔ u ⬝ᵥ w = 0 := by
  obtain ⟨c, hc⟩ := Projectivization.mk_eq_mk_iff ℂ _ _
    (Projectivization.rep_nonzero _) hw |>.mp (Projectivization.mk_rep _)
  have hc0 : (c : ℂ) ≠ 0 := Units.ne_zero c; have hcw : (Projectivization.mk ℂ w hw).rep = (c : ℂ) • w := by simpa [Units.smul_def] using hc.symm
  rw [hcw, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right hc0]
theorem a_c {u v : a_h} (hu : u ≠ 0) (hv : v ≠ 0) (hnp : ∀ c : ℂ, u ≠ c • v) (p : a_r) : p = a_n hu hv hnp ↔ u ⬝ᵥ p.rep = 0 ∧ v ⬝ᵥ p.rep = 0 := by
  constructor
  · rintro rfl; simp only [a_n, a_K]; exact ⟨a_aq u v, a_ar u v⟩
  · rintro ⟨h1, h2⟩; obtain ⟨c, hc⟩ := a_aj hu hv hnp h1 h2; have hc0 : c ≠ 0 := by
      intro h0; apply p.rep_nonzero; simp [hc, h0]
    rw [← p.mk_rep, a_n, Projectivization.mk_eq_mk_iff]; exact ⟨Units.mk0 c hc0, hc.symm⟩
noncomputable def a_f {d : ℕ} (a : Fin d → a_h) (ha : IsEssArr a) : Finset (a_r) :=
  let P : Finset (Fin d × Fin d) := (Finset.univ.product Finset.univ).filter fun ij => ij.1 ≠ ij.2
  have hne : ∀ x : {ij // ij ∈ P}, x.1.1 ≠ x.1.2 := fun x => (Finset.mem_filter.mp x.2).2
  P.attach.image fun x => a_n (ha.1 x.1.1) (ha.1 x.1.2) (ha.2.1 x.1.1 x.1.2 (hne x))
theorem a_d {d : ℕ} {a : Fin d → a_h} (ha : IsEssArr a) (p : a_r) : p ∈ a_f a ha ↔ 2 ≤ mult a p := by
  simp only [a_f, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter, mult]; constructor
  · rintro ⟨⟨i, j⟩, ⟨_, hij⟩, rfl⟩; have hspec := (a_c (ha.1 i) (ha.1 j) (ha.2.1 i j hij) _).mp rfl; have hsub : ({i, j} : Finset (Fin d)) ⊆ Finset.univ.filter (fun k => a k ⬝ᵥ (a_n (ha.1 i) (ha.1 j) (ha.2.1 i j hij)).rep = 0) := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with rfl | rfl <;> simp [hspec.1, hspec.2]
    have hcard : ({i, j} : Finset (Fin d)).card = 2 := Finset.card_pair hij; linarith [Finset.card_le_card hsub]
  · intro h2; obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp
      (show 1 < (Finset.univ.filter fun k => a k ⬝ᵥ p.rep = 0).card by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; exact ⟨(i, j), ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩,
      ((a_c (ha.1 i) (ha.1 j) (ha.2.1 i j hij) p).mpr ⟨hi, hj⟩).symm⟩
theorem a_T {d : ℕ} {a : Fin d → a_h} (ha : IsEssArr a) : totalTjurina a = ∑ p ∈ a_f a ha, ((mult a p : ℤ) - 1) ^ 2 := by
  unfold totalTjurina; rw [finsum_eq_sum_of_support_subset _ (s := a_f a ha)]
  · refine Finset.sum_congr rfl fun p hp => if_pos ((a_d ha p).mp hp)
  · intro p hp; simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp; exact (a_d ha p).mpr hp.1
theorem a_3 {d : ℕ} {a : Fin d → a_h} (ha : IsEssArr a) : evenPoints a = ((a_f a ha).filter fun p => Even (mult a p)).card := by
  unfold evenPoints
  have heq : {p : a_r |
      2 ≤ mult a p ∧ Even (mult a p)} =
      (((a_f a ha).filter fun p => Even (mult a p)) : Set _) := by
    ext p; simp [a_d ha]
  rw [heq, Set.ncard_coe_finset]
noncomputable def a_b {d : ℕ} (a : Fin d → a_h) (ha : IsEssArr a) (i : Fin d) : Finset (a_r) :=
  (a_f a ha).filter fun p => a i ⬝ᵥ p.rep = 0
theorem a_C {d : ℕ} {a : Fin d → a_h} (ha : IsEssArr a) (i : Fin d) : ∑ p ∈ a_b a ha i, (mult a p - 1) = d - 1 := by
  have h1 : ∀ p ∈ a_b a ha i, mult a p - 1 =
        ((Finset.univ.erase i).filter fun j => a j ⬝ᵥ p.rep = 0).card := by
    intro p hp; have hi : a i ⬝ᵥ p.rep = 0 := (Finset.mem_filter.mp hp).2; have hfeq : (Finset.univ.filter fun j => a j ⬝ᵥ p.rep = 0) =
        insert i ((Finset.univ.erase i).filter fun j => a j ⬝ᵥ p.rep = 0) := by
      ext j; by_cases hji : j = i <;> simp [hji, hi]
    unfold mult; rw [hfeq, Finset.card_insert_of_notMem (by simp)]; omega
  rw [Finset.sum_congr rfl h1, ← Finset.card_biUnion]
  · have hbi : (a_b a ha i).biUnion
        (fun p => (Finset.univ.erase i).filter fun j => a j ⬝ᵥ p.rep = 0) =
        Finset.univ.erase i := by
      ext j; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]; constructor
      · rintro ⟨_, _, hj, _⟩; exact hj
      · intro hji; let p := a_n (ha.1 i) (ha.1 j) (ha.2.1 i j (Ne.symm hji)); have hsp := (a_c (ha.1 i) (ha.1 j) (ha.2.1 i j (Ne.symm hji)) p).mp rfl; refine ⟨p, Finset.mem_filter.mpr ⟨(a_d ha p).mpr ?_, hsp.1⟩, hji, hsp.2⟩
        have hsub : ({i, j} : Finset (Fin d)) ⊆ Finset.univ.filter (fun k => a k ⬝ᵥ p.rep = 0) := by intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with rfl | rfl <;> simp [hsp.1, hsp.2]
        have hc := Finset.card_pair (Ne.symm hji); unfold mult; linarith [Finset.card_le_card hsub]
    rw [hbi, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  · intro p₁ hp₁ p₂ hp₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro j hj₁ hj₂; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj₁ hj₂; have he1 := (a_c (ha.1 i) (ha.1 j) (ha.2.1 i j (Ne.symm hj₁.1)) p₁).mpr ⟨(Finset.mem_filter.mp hp₁).2, hj₁.2⟩; have he2 := (a_c (ha.1 i) (ha.1 j) (ha.2.1 i j (Ne.symm hj₂.1)) p₂).mpr ⟨(Finset.mem_filter.mp hp₂).2, hj₂.2⟩; exact hne (he1.trans he2.symm)
theorem a_ad {d : ℕ} {a : Fin d → a_h} (ha : IsEssArr a) : ∑ i : Fin d, (a_b a ha i).card = ∑ p ∈ a_f a ha, mult a p := by simp only [a_b, mult, Finset.card_filter]; exact Finset.sum_comm
theorem a_L {d : ℕ} {a : Fin d → a_h} (ha : IsEssArr a) : ∑ p ∈ a_f a ha, mult a p * (mult a p - 1) = d * (d - 1) := by
  have hsum : ∑ i : Fin d, ∑ p ∈ a_b a ha i, (mult a p - 1) =
      d * (d - 1) := by
    simp [a_C ha]
  rw [← hsum]; simp only [a_b, Finset.sum_filter]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
  simp [mult, Finset.sum_ite, Finset.sum_const, smul_eq_mul]
theorem a_U {d : ℕ} (hd : 2 ≤ d) {a : Fin d → a_h} (ha : IsEssArr a) (i : Fin d) : (a_b a ha i).Nonempty := by by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; have hs := a_C ha i; rw [hemp, Finset.sum_empty] at hs; omega
theorem a_as {d : ℕ} (hd : 3 ≤ d) {a : Fin d → a_h} (ha : IsEssArr a) : d ≤ (a_f a ha).card := by
  set S := a_f a ha; by_contra hlt
  push Not at hlt
  have hlt_line : ∀ i : Fin d, (a_b a ha i).card < S.card := by
    intro i; apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]; refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    obtain ⟨p₀, hp₀⟩ := a_U (by omega) ha i; have hltp : mult a p₀ < d := ha.2.2 p₀; have hexj : ∃ j : Fin d, a j ⬝ᵥ p₀.rep ≠ 0 := by
      by_contra hall; push Not at hall
      have : mult a p₀ = d := by simp [mult, hall]
      omega
    rcases hexj with ⟨j₀, hj₀⟩; have hp₀i : a i ⬝ᵥ p₀.rep = 0 := (Finset.mem_filter.mp hp₀).2; have hji0 : j₀ ≠ i := fun h => hj₀ (h ▸ hp₀i)
    have h2 : 2 ≤ mult a p₀ := (a_d ha p₀).mp (Finset.mem_filter.mp hp₀).1; obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin d, j₁ ≠ i ∧ a j₁ ⬝ᵥ p₀.rep = 0 := by
      have h1lt : 1 < (Finset.univ.filter fun k : Fin d => a k ⬝ᵥ p₀.rep = 0).card := by unfold mult at h2; omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv; by_cases hui : u = i
      · exact ⟨v, fun h => huv (hui.trans h.symm), hv⟩
      · exact ⟨u, hui, hu⟩
    have hj10 : j₁ ≠ j₀ := fun h => hj₀ (h ▸ hj₁.2)
    let q := a_n (ha.1 j₁) (ha.1 j₀) (ha.2.1 j₁ j₀ hj10); have hqs := (a_c (ha.1 j₁) (ha.1 j₀) (ha.2.1 j₁ j₀ hj10) q).mp rfl; have hqS : q ∈ S := (a_d ha q).mpr (by
      have hsub : ({j₁, j₀} : Finset (Fin d)) ⊆ Finset.univ.filter (fun k => a k ⬝ᵥ q.rep = 0) := by intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with rfl | rfl <;> simp [hqs.1, hqs.2]
      unfold mult; linarith [Finset.card_le_card hsub, Finset.card_pair hj10])
    rw [← heq] at hqS; have hqi : a i ⬝ᵥ q.rep = 0 := (Finset.mem_filter.mp hqS).2; have hqp : q = p₀ := ((a_c (ha.1 i) (ha.1 j₁) (ha.2.1 i j₁ (Ne.symm hj₁.1)) q).mpr ⟨hqi, hqs.1⟩).trans
        ((a_c (ha.1 i) (ha.1 j₁) (ha.2.1 i j₁ (Ne.symm hj₁.1)) p₀).mpr ⟨hp₀i, hj₁.2⟩).symm
    exact hj₀ (hqp ▸ hqs.2)
  have hnoninc : ∀ (i : Fin d), ∀ p ∈ S, a i ⬝ᵥ p.rep ≠ 0 →
      mult a p ≤ (a_b a ha i).card := by
    intro i p _ hni
    let L := Finset.univ.filter fun j : Fin d => a j ⬝ᵥ p.rep = 0
    have hne_i : ∀ j ∈ L, i ≠ j := fun j hj h => hni (h ▸ (Finset.mem_filter.mp hj).2)
    let f : {j // j ∈ L} → a_r := fun j =>
      a_n (ha.1 i) (ha.1 j.1) (ha.2.1 i j.1 (hne_i j.1 j.2))
    have hmem : ∀ j : {j // j ∈ L}, f j ∈ a_b a ha i := by
      intro j; have hsp := (a_c (ha.1 i) (ha.1 j.1) (ha.2.1 i j.1 (hne_i j.1 j.2)) (f j)).mp rfl; refine Finset.mem_filter.mpr ⟨(a_d ha _).mpr ?_, hsp.1⟩
      have hsub : ({i, j.1} : Finset (Fin d)) ⊆ Finset.univ.filter (fun k => a k ⬝ᵥ (f j).rep = 0) := by intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rcases hk with rfl | rfl <;> simp [hsp.1, hsp.2]
      unfold mult; linarith [Finset.card_le_card hsub, Finset.card_pair (hne_i j.1 j.2)]
    have hinj : Function.Injective f := by
      intro j₁ j₂ heq; apply Subtype.ext
      by_contra h12; have hs1 := (a_c (ha.1 i) (ha.1 j₁.1) (ha.2.1 i j₁.1 (hne_i j₁.1 j₁.2)) (f j₁)).mp rfl; have hs2 := (a_c (ha.1 i) (ha.1 j₂.1) (ha.2.1 i j₂.1 (hne_i j₂.1 j₂.2)) (f j₂)).mp rfl; rw [← heq] at hs2; have hfp : f j₁ = p :=
        ((a_c (ha.1 j₁.1) (ha.1 j₂.1) (ha.2.1 j₁.1 j₂.1 h12) (f j₁)).mpr ⟨hs1.2, hs2.2⟩).trans
          ((a_c (ha.1 j₁.1) (ha.1 j₂.1) (ha.2.1 j₁.1 j₂.1 h12) p).mpr
            ⟨(Finset.mem_filter.mp j₁.2).2, (Finset.mem_filter.mp j₂.2).2⟩).symm
      exact hni (hfp ▸ hs1.1)
    calc mult a p = L.attach.card := by
          simp [L, mult]
      _ = (L.attach.image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (a_b a ha i).card := Finset.card_le_card (Finset.image_subset_iff.mpr fun j _ => hmem j)
  have hle_sum : (S.card : ℚ) ≤
      ∑ i : Fin d, ((S.card : ℚ) - (a_b a ha i).card) /
        ((d : ℚ) - (a_b a ha i).card) := by
    have hlhs : (S.card : ℚ) = ∑ p ∈ S, ∑ i : Fin d, if a i ⬝ᵥ p.rep ≠ 0 then ((d : ℚ) - mult a p)⁻¹ else 0 := by
      have hp_eq : ∀ p ∈ S, (∑ i : Fin d, if a i ⬝ᵥ p.rep ≠ 0 then ((d : ℚ) - mult a p)⁻¹ else 0) = 1 := by
        intro p _; have hcnt : (Finset.univ.filter fun i : Fin d => a i ⬝ᵥ p.rep ≠ 0).card +
            mult a p = d := by
          unfold mult
          simpa using Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin d))) (fun i => a i ⬝ᵥ p.rep ≠ 0)
        have hpos : (0 : ℚ) < (d : ℚ) - mult a p := sub_pos.mpr (by exact_mod_cast ha.2.2 p); simp only [Finset.sum_ite, Finset.sum_const, add_zero, nsmul_eq_mul, mul_zero]; have hce : ((Finset.univ.filter fun i : Fin d => a i ⬝ᵥ p.rep ≠ 0).card : ℚ) =
            (d : ℚ) - mult a p := by
          have : ((Finset.univ.filter fun i : Fin d => a i ⬝ᵥ p.rep ≠ 0).card : ℚ) +
              mult a p = d := by exact_mod_cast hcnt
          linarith
        rw [hce, mul_inv_cancel₀ (ne_of_gt hpos)]
      rw [Finset.sum_congr rfl hp_eq]; simp
    have hrhs : (∑ i : Fin d, ((S.card : ℚ) - (a_b a ha i).card) /
        ((d : ℚ) - (a_b a ha i).card)) =
        ∑ i : Fin d, ∑ p ∈ S, if a i ⬝ᵥ p.rep ≠ 0 then ((d : ℚ) - (a_b a ha i).card)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finset.sum_ite, Finset.sum_const, add_zero, nsmul_eq_mul, mul_zero, div_eq_mul_inv]; have hcnt : (S.filter fun p => a i ⬝ᵥ p.rep ≠ 0).card + (a_b a ha i).card = S.card := by
        unfold a_b
        simpa using Finset.card_filter_add_card_filter_not (s := S)
          (fun p => a i ⬝ᵥ p.rep ≠ 0)
      have hq : ((S.filter fun p => a i ⬝ᵥ p.rep ≠ 0).card : ℚ) = (S.card : ℚ) - (a_b a ha i).card := by
        have : ((S.filter fun p => a i ⬝ᵥ p.rep ≠ 0).card : ℚ) + (a_b a ha i).card = S.card := by exact_mod_cast hcnt
        linarith
      rw [hq]
    rw [hrhs, hlhs, Finset.sum_comm]; refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p hp => ?_
    split_ifs with hni
    · have hm := hnoninc i p hp hni; have hti : (a_b a ha i).card < d := lt_trans (hlt_line i) hlt; have hpos : (0 : ℚ) < (d : ℚ) - (a_b a ha i).card := by
        have : (a_b a ha i).card < d := hti; have hq : ((a_b a ha i).card : ℚ) < d := by exact_mod_cast this
        linarith
      have hle : (d : ℚ) - (a_b a ha i).card ≤ (d : ℚ) - mult a p := by
        have hq : (mult a p : ℚ) ≤ (a_b a ha i).card := by exact_mod_cast hm
        linarith
      exact inv_anti₀ hpos hle
    · exact le_rfl
  have hlt_sum : (∑ i : Fin d, ((S.card : ℚ) - (a_b a ha i).card) /
      ((d : ℚ) - (a_b a ha i).card)) < S.card := by
    have hterm : ∀ i : Fin d, ((S.card : ℚ) - (a_b a ha i).card) / ((d : ℚ) - (a_b a ha i).card) <
          (S.card : ℚ) / d := by
      intro i; have htpos : 1 ≤ (a_b a ha i).card := Finset.card_pos.mpr (a_U (by omega) ha i); have hti : (a_b a ha i).card < d := lt_trans (hlt_line i) hlt; have hd1 : (0 : ℚ) < (d : ℚ) - (a_b a ha i).card := sub_pos.mpr (by exact_mod_cast hti); have hd2 : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
      rw [div_lt_div_iff₀ hd1 hd2]; have htp : (0 : ℚ) < (a_b a ha i).card := by
        exact_mod_cast (by omega : 0 < (a_b a ha i).card)
      have hsd : (S.card : ℚ) < d := by exact_mod_cast hlt
      nlinarith
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    calc ∑ i : Fin d, ((S.card : ℚ) - (a_b a ha i).card) /
            ((d : ℚ) - (a_b a ha i).card)
        < ∑ _i : Fin d, (S.card : ℚ) / d := Finset.sum_lt_sum_of_nonempty hne fun i _ => hterm i
      _ = S.card := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
          exact mul_div_cancel₀ _ hd0
  linarith
theorem a_X {d : ℕ} (hd : 5 ≤ d) (hodd : Odd d) {a : Fin d → a_h} (ha : IsEssArr a) {p₀ : a_r} (hp₀ : p₀ ∈ a_f a ha) (hm₀ : mult a p₀ = 4) (hrest : ∀ p ∈ a_f a ha, p ≠ p₀ → mult a p ≤ 3) : 4 ≤ ((a_f a ha).filter fun p => mult a p = 2).card := by
  let L₀ := Finset.univ.filter fun i : Fin d => a i ⬝ᵥ p₀.rep = 0
  have hL₀ : L₀.card = 4 := hm₀; have hex : ∀ i ∈ L₀, ∃ q ∈ (a_f a ha).filter (fun p => mult a p = 2), q ≠ p₀ ∧ a i ⬝ᵥ q.rep = 0 := by
    intro i hi; have hmem : p₀ ∈ a_b a ha i := Finset.mem_filter.mpr ⟨hp₀, (Finset.mem_filter.mp hi).2⟩; have hls := a_C ha i; rw [← Finset.add_sum_erase _ _ hmem, hm₀] at hls; by_contra hno; push Not at hno
    have hall2 : ∀ p ∈ (a_b a ha i).erase p₀, mult a p - 1 = 2 := by
      intro p hp; have hne : p ≠ p₀ := (Finset.mem_erase.mp hp).1; have hpS : p ∈ a_f a ha := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1; have hpi : a i ⬝ᵥ p.rep = 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2; have hge : 2 ≤ mult a p := (a_d ha p).mp hpS; have hle : mult a p ≤ 3 := hrest p hpS hne; have hne2 : mult a p ≠ 2 := fun h2 =>
        hno p (Finset.mem_filter.mpr ⟨hpS, h2⟩) hne hpi
      omega
    rw [Finset.sum_congr rfl hall2, Finset.sum_const, smul_eq_mul] at hls; rcases hodd with ⟨m, rfl⟩; omega
  choose fq hfq_mem hfq_ne hfq_inc using hex
  let g : {i // i ∈ L₀} → a_r := fun x => fq x.1 x.2
  have hinj : Function.Injective g := by
    intro x₁ x₂ heq; apply Subtype.ext
    by_contra h12; have hq1 := hfq_inc x₁.1 x₁.2; have hq2 : a x₂.1 ⬝ᵥ (g x₁).rep = 0 := heq ▸ hfq_inc x₂.1 x₂.2; have he : g x₁ = p₀ := ((a_c (ha.1 x₁.1) (ha.1 x₂.1) (ha.2.1 x₁.1 x₂.1 h12) (g x₁)).mpr ⟨hq1, hq2⟩).trans
        ((a_c (ha.1 x₁.1) (ha.1 x₂.1) (ha.2.1 x₁.1 x₂.1 h12) p₀).mpr
          ⟨(Finset.mem_filter.mp x₁.2).2, (Finset.mem_filter.mp x₂.2).2⟩).symm
    exact hfq_ne x₁.1 x₁.2 he
  calc 4 = L₀.attach.card := by simp [hL₀]
    _ = (L₀.attach.image g).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((a_f a ha).filter fun p => mult a p = 2).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr fun (x : {i // i ∈ L₀}) _ => hfq_mem x.1 x.2)
def a_g (j : ℕ) : ℕ := ((j - 1) / 2) * ((j - 2) / 2)
noncomputable def a_w {d : ℕ} (a : Fin d → a_h) (ha : IsEssArr a) : ℕ := ∑ p ∈ a_f a ha, a_g (mult a p)
theorem a_4 {j : ℕ} (hj : 2 ≤ j) : 4 * (a_g j : ℤ) = (j : ℤ) ^ 2 - 4 * (j : ℤ) + 3 + (if Even j then 1 else 0) := by
  unfold a_g; rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    have h1 : (m + m - 1) / 2 = m - 1 := by omega
    have h2 : (m + m - 2) / 2 = m - 1 := by omega
    have hev : Even (m + m) := ⟨m, rfl⟩; rw [h1, h2, if_pos hev]; have hmc : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    push_cast [hmc]; ring
  · have hm : 1 ≤ m := by omega
    have h1 : (2 * m + 1 - 1) / 2 = m := by omega
    have h2 : (2 * m + 1 - 2) / 2 = m - 1 := by omega
    have hnev : ¬ Even (2 * m + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩
    rw [h1, h2, if_neg hnev]; have hmc : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    push_cast [hmc]; ring
theorem a_t {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : a_g j₁ ≤ a_g j₂ := Nat.mul_le_mul (Nat.div_le_div_right (by omega)) (Nat.div_le_div_right (by omega))
theorem a_ak {j : ℕ} (hj : 4 ≤ j) : 4 * j * (j - 3) ≤ 20 * a_g j := by
  unfold a_g; rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 2 ≤ m := by omega
    have h1 : (m + m - 1) / 2 = m - 1 := by omega
    have h2 : (m + m - 2) / 2 = m - 1 := by omega
    rw [h1, h2]
    zify [hm, (by omega : 3 ≤ m + m), (by omega : 1 ≤ m)]
    nlinarith [sq_nonneg ((m : ℤ) - 2)]
  · have hm : 2 ≤ m := by omega
    have h1 : (2 * m + 1 - 1) / 2 = m := by omega
    have h2 : (2 * m + 1 - 2) / 2 = m - 1 := by omega
    rw [h1, h2]
    zify [hm, (by omega : 3 ≤ 2 * m + 1), (by omega : 1 ≤ m)]
    nlinarith
theorem a_ag {d : ℕ} (hd : 3 ≤ d) {a : Fin d → a_h} (ha : IsEssArr a) : (if Odd d then ((d : ℤ) - 1) * ((d : ℤ) - 3) - totalTjurina a + (evenPoints a : ℤ) - 4 * (3 * ((d / 2 : ℕ) : ℤ) ^ 2 - totalTjurina a) else ((d : ℤ) - 2) ^ 2 - totalTjurina a + (evenPoints a : ℤ) - 4 * (3 * ((d / 2 : ℕ) : ℤ) ^ 2 - 3 * ((d / 2 : ℕ) : ℤ) + 1 - totalTjurina a)) = 4 * (a_w a ha : ℤ) := by
  have hpair : (∑ p ∈ a_f a ha, (mult a p : ℤ) * ((mult a p : ℤ) - 1)) =
      (d : ℤ) * ((d : ℤ) - 1) := by
    have hp := congr_arg (Nat.cast (R := ℤ)) (a_L ha); rw [Nat.cast_sum] at hp; have h1 : ∀ p ∈ a_f a ha, ((mult a p * (mult a p - 1) : ℕ) : ℤ) =
          (mult a p : ℤ) * ((mult a p : ℤ) - 1) := by
      intro p hp; have h2 := (a_d ha p).mp hp; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ _), Nat.cast_one]
    rw [Finset.sum_congr rfl h1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hp; exact hp
  have hsum4 : 4 * (a_w a ha : ℤ) = -2 * ((d : ℤ) * ((d : ℤ) - 1)) +
      3 * totalTjurina a + (evenPoints a : ℤ) := by
    rw [a_w, Nat.cast_sum, Finset.mul_sum, ← hpair, a_T ha, a_3 ha,
      Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [a_4 ((a_d ha p).mp hp)]
    split_ifs <;> simp <;> ring
  rw [hsum4]; by_cases hodd : Odd d
  · rw [if_pos hodd]; rcases hodd with ⟨m, rfl⟩
    have hdm : (2 * m + 1) / 2 = m := by omega
    rw [hdm]; push_cast; ring
  · rw [if_neg hodd]; obtain ⟨m, rfl⟩ : Even d := Nat.not_odd_iff_even.mp hodd; have hdm : (m + m) / 2 = m := by omega
    rw [hdm]; push_cast; ring
theorem a_al {d : ℕ} (hd : 4 ≤ d) {a : Fin d → a_h} (ha : IsEssArr a) {p₀ : a_r} (hm₀ : mult a p₀ = d - 1) : a_w a ha = a_g (d - 1) := by
  have hp₀ : p₀ ∈ a_f a ha := (a_d ha p₀).mpr (by omega); classical
  have hsplit := (Finset.sum_erase_add (a_f a ha) (fun p => a_g (mult a p)) hp₀).symm
  change a_w a ha = _ at hsplit; rw [hsplit, hm₀]
  suffices h0 : ∑ p ∈ (a_f a ha).erase p₀, a_g (mult a p) = 0 by
    rw [h0, zero_add]
  apply Finset.sum_eq_zero; intro p hp; have hne : p ≠ p₀ := (Finset.mem_erase.mp hp).1; have hpS : p ∈ a_f a ha := (Finset.mem_erase.mp hp).2; have hge : 2 ≤ mult a p := (a_d ha p).mp hpS; have hle : mult a p ≤ 2 := by
    by_contra h3; push Not at h3
    let Lp := Finset.univ.filter fun i : Fin d => a i ⬝ᵥ p.rep = 0
    let L0 := Finset.univ.filter fun i : Fin d => a i ⬝ᵥ p₀.rep = 0
    have hcap : 2 ≤ (Lp ∩ L0).card := by have hu : (Lp ∪ L0).card ≤ d := le_trans (Finset.card_le_univ _) (by simp); have hi := Finset.card_union_add_card_inter Lp L0; have hcp : 3 ≤ Lp.card := h3; have hc0 : L0.card = d - 1 := hm₀; omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (Lp ∩ L0).card); simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Lp, L0] at hi hj; exact hne (((a_c (ha.1 i) (ha.1 j) (ha.2.1 i j hij) p).mpr ⟨hi.1, hj.1⟩).trans
      ((a_c (ha.1 i) (ha.1 j) (ha.2.1 i j hij) p₀).mpr ⟨hi.2, hj.2⟩).symm)
  have hm2 : mult a p = 2 := by omega
  simp [hm2, a_g]
theorem a_5 {ι : Type*} (s : Finset ι) (f : ι → a_i) (k : Fin 3) (h : ∀ i ∈ s, pderiv k (f i) = 0) : pderiv k (∏ i ∈ s, f i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hni ih =>
    rw [Finset.prod_insert hni, pderiv_mul, h i (Finset.mem_insert_self i s),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj)), mul_zero, zero_mul, add_zero]
theorem a_H {P : a_i} {q : ℕ} (hP : P.IsHomogeneous q) (c : ℂ) (x : a_h) : eval (c • x) P = c ^ q * eval x P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
  have hmq : m 0 + m 1 + m 2 = q := by
    simpa [Finsupp.weight, Finsupp.linearCombination, Finsupp.sum_fintype, z_f3,
      add_assoc] using hP (mem_support_iff.mp hm)
  rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_three,
    ← hmq]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, pow_add]; ring
noncomputable def a_e (M : a_v) : a_i →ₐ[ℂ] a_i :=
  aeval fun k : Fin 3 => lineForm (M k)
theorem a_Y (M N : a_v) : (a_e M).comp (a_e N) = a_e (N * M) := by
  apply MvPolynomial.algHom_ext; intro i; simp only [AlgHom.comp_apply, a_e, aeval_X, lineForm, map_sum,
    map_mul, aeval_C, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp [mul_assoc]
theorem a_ah : a_e 1 = AlgHom.id ℂ (a_i) := by apply MvPolynomial.algHom_ext; intro i; simp [a_e, lineForm, Matrix.one_apply]
theorem a_M (M : a_v) {P : a_i} {q : ℕ} (hP : P.IsHomogeneous q) : (a_e M P).IsHomogeneous q := by
  classical
  have hX : ∀ k : Fin 3, (a_e M (X k)).IsHomogeneous 1 := fun k => by
    simp only [a_e, aeval_X, lineForm]; exact IsHomogeneous.sum _ _ _ fun j _ => by
      simpa using (isHomogeneous_C (Fin 3) (M k j)).mul (isHomogeneous_X ℂ j)
  rw [P.as_sum, map_sum]; refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  rw [monomial_eq, map_mul, show a_e M (C (coeff s P)) = C (coeff s P) by simp [a_e], Finsupp.prod, map_prod]
  have hdeg : s.sum (fun _ e => e) = q := by have := hP (mem_support_iff.mp hs); simpa [Finsupp.weight, Finsupp.linearCombination] using this
  have hprod : (∏ k ∈ s.support, a_e M (X k ^ s k)).IsHomogeneous (s.sum fun _ e => e) := by
    rw [Finsupp.sum]; simpa using IsHomogeneous.prod s.support (fun k => a_e M (X k ^ s k)) (fun k => s k)
      (fun k _ => by rw [map_pow]; simpa using (hX k).pow (s k))
  rw [hdeg] at hprod; simpa using (isHomogeneous_C (Fin 3) (coeff s P)).mul hprod
theorem a_6 (M : a_v) (P : a_i) (j : Fin 3) : pderiv j (a_e M P) = ∑ k : Fin 3, C (M k j) * a_e M (pderiv k P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [a_e]
  | add p q hp hq => simp [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hXi : pderiv j (a_e M (X i)) = C (M i j) := by simp [a_e, lineForm, pderiv_X, Pi.single_apply]
    have hrhs : (∑ k : Fin 3, C (M k j) * a_e M (pderiv k (p * X i))) =
        (∑ k : Fin 3, C (M k j) * a_e M (pderiv k p) * a_e M (X i)) +
          a_e M p * C (M i j) := by
      have hpk : ∀ k : Fin 3, C (M k j) * a_e M (pderiv k (p * X i)) =
          C (M k j) * a_e M (pderiv k p) * a_e M (X i) +
            if i = k then a_e M p * C (M i j) else 0 := fun k => by
        rw [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, mul_add]; by_cases hik : i = k
        · subst hik; simp only [↓reduceIte, mul_one]; ring
        · simp only [hik, ↓reduceIte, map_zero, mul_zero, add_zero]; ring
      simp only [hpk, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hrhs, map_mul, pderiv_mul, hp, hXi, Finset.sum_mul]
theorem a_V (M : a_v) (v : a_h) : a_e M (lineForm v) = lineForm (Mᵀ.mulVec v) := by
  unfold a_e lineForm
  simp only [map_sum, map_mul, aeval_X, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [show aeval (fun r : Fin 3 => ∑ s : Fin 3, C (M r s) * X s) (C (v k)) = C (v k) by simp]; ring
theorem a_Z {d : ℕ} (M : a_v) (a : Fin d → a_h) : a_e M (defEq a) = defEq (fun i => Mᵀ.mulVec (a i)) := by simp [defEq, map_prod, a_V]
theorem a_N {d : ℕ} (M : (a_v)ˣ) (a : Fin d → a_h) (q : ℕ) : HasJacSyzygy (fun i => (M.val)ᵀ.mulVec (a i)) q ↔ HasJacSyzygy a q := by
  suffices hdir : ∀ (N : (a_v)ˣ) (b : Fin d → a_h),
      HasJacSyzygy b q → HasJacSyzygy (fun i => (N.val)ᵀ.mulVec (b i)) q by
    refine ⟨fun h => ?_, hdir M a⟩
    have h' := hdir M⁻¹ (fun i => (M.val)ᵀ.mulVec (a i)) h
    have heq : (fun i => ((↑M⁻¹ : a_v))ᵀ.mulVec ((M.val)ᵀ.mulVec (a i))) = a := by
      ext i k
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one, Matrix.one_mulVec]
    rwa [heq] at h'
  intro N b ⟨A, hne, hhom, hsyz⟩; let Ninv : a_v := ↑N⁻¹
  let B : Fin 3 → a_i := fun j => ∑ k : Fin 3, C (Ninv j k) * a_e N.val (A k)
  refine ⟨B, ?_, ?_, ?_⟩
  · rcases hne with ⟨k₀, hk₀⟩
    by_contra hall; push Not at hall
    have hrec : a_e N.val (A k₀) = ∑ j : Fin 3, C (N.val k₀ j) * B j := by
      simp only [B, Finset.mul_sum, ← mul_assoc, ← C_mul]; rw [Finset.sum_comm]; have : ∀ k : Fin 3, (∑ j : Fin 3, C (N.val k₀ j * Ninv j k)) * a_e N.val (A k) =
          if k = k₀ then a_e N.val (A k₀) else 0 := by
        intro k; have hm : ∑ j : Fin 3, N.val k₀ j * Ninv j k = (1 : a_v) k₀ k := by
          rw [← Matrix.mul_apply, Units.mul_inv]
        rw [← map_sum, hm, Matrix.one_apply]; by_cases hk : k = k₀
        · subst hk; simp
        · simp [hk, Ne.symm hk]
      have hsum : ∀ x, (∑ i : Fin 3, C (N.val k₀ i) * C (Ninv i x)) * a_e N.val (A x) =
          if x = k₀ then a_e N.val (A k₀) else 0 := fun x => by
        simpa only [C_mul] using this x
      simp [← Finset.sum_mul, hsum]
    simp only [hall, mul_zero, Finset.sum_const_zero] at hrec; have hinj : a_e Ninv (a_e N.val (A k₀)) = A k₀ := by
      have := AlgHom.congr_fun (a_Y Ninv N.val) (A k₀); simp only [AlgHom.comp_apply, Ninv, Units.mul_inv, a_ah, AlgHom.id_apply] at this; exact this
    rw [hrec, map_zero] at hinj; exact hk₀ hinj.symm
  · intro j; exact IsHomogeneous.sum _ _ _ fun k _ => by
      have h1 := a_M N.val (hhom k); simpa using (isHomogeneous_C (Fin 3) (Ninv j k)).mul h1
  · rw [← a_Z]; have hcalc : (∑ x : Fin 3, B x * pderiv x (a_e N.val (defEq b))) =
        ∑ i : Fin 3, ∑ j : Fin 3, (∑ x : Fin 3, C (N.val j x * Ninv x i)) *
            (a_e N.val (A i) * a_e N.val (pderiv j (defEq b))) := by
      simp only [a_6, B, z_f3, map_mul]; ring
    rw [hcalc]
    have hdiag : ∀ i : Fin 3, (∑ j : Fin 3, (∑ x : Fin 3, C (N.val j x * Ninv x i)) *
          (a_e N.val (A i) * a_e N.val (pderiv j (defEq b)))) =
        a_e N.val (A i * pderiv i (defEq b)) := by
      intro i; have : ∀ j : Fin 3, ∑ x : Fin 3, C (N.val j x * Ninv x i) =
          (if j = i then (1 : a_i) else 0) := by
        intro j; rw [← map_sum]; have hm : ∑ x : Fin 3, N.val j x * Ninv x i = (1 : a_v) j i := by
          rw [← Matrix.mul_apply, Units.mul_inv]
        rw [hm, Matrix.one_apply]; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun j _ => by rw [this j]]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_mul]
    rw [Finset.sum_congr rfl fun i _ => hdiag i, ← map_sum, hsyz, map_zero]
theorem a_W {d : ℕ} (M : (a_v)ˣ) (a : Fin d → a_h) : mdr (fun i => (M.val)ᵀ.mulVec (a i)) = mdr a := by simp only [mdr, a_N]
theorem a_at {d : ℕ} (a : Fin d → a_h) (c : Fin d → ℂ) (hc : ∀ i, c i ≠ 0) : mdr (fun i => c i • a i) = mdr a := by
  have hdef : defEq (fun i => c i • a i) =
      C (∏ i, c i) * defEq a := by
    have hlf : ∀ i, lineForm (c i • a i) =
        C (c i) * lineForm (a i) := fun i => by
      simp [lineForm, Finset.mul_sum, mul_assoc]
    simp [defEq, hlf, Finset.prod_mul_distrib, map_prod]
  have hcp : (∏ i, c i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hc i
  have hsyz : ∀ q, HasJacSyzygy (fun i => c i • a i) q ↔ HasJacSyzygy a q := fun q => by
    simp only [HasJacSyzygy, hdef, pderiv_C_mul]; have hpull : ∀ A : Fin 3 → a_i, (∑ k, A k * (C (∏ i, c i) * pderiv k (defEq a))) =
        C (∏ i, c i) * ∑ k, A k * pderiv k (defEq a) := fun A => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    simp only [hpull, mul_eq_zero, C_eq_zero, hcp, false_or]
  simp only [mdr, hsyz]
noncomputable def a_l (M : (a_v)ˣ) : a_r ≃ a_r where
  toFun := Projectivization.map (Matrix.toLin' (↑M⁻¹ : a_v)) (by
    intro u v huv; have := congr_arg M.val.mulVec huv; simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec] using this)
  invFun := Projectivization.map (Matrix.toLin' M.val) (by
    intro u v huv; have := congr_arg (↑M⁻¹ : a_v).mulVec huv; simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec] using this)
  left_inv p := by
    induction p using Projectivization.ind with
    | h v hv =>
      erw [Projectivization.map_mk]; congr 1; simp [Matrix.toLin'_apply]
  right_inv p := by
    induction p using Projectivization.ind with
    | h v hv =>
      erw [Projectivization.map_mk]; congr 1; simp [Matrix.toLin'_apply]
theorem a_E (M : (a_v)ˣ) (u : a_h) (p : a_r) : (M.val)ᵀ.mulVec u ⬝ᵥ (a_l M p).rep = 0 ↔ u ⬝ᵥ p.rep = 0 := by
  have hmk : a_l M p = Projectivization.mk ℂ ((↑M⁻¹ : a_v).mulVec p.rep)
      (by intro h; apply p.rep_nonzero
          have := congr_arg M.val.mulVec h; simpa [Matrix.mulVec_mulVec, Units.mul_inv] using this) := by
    conv_lhs => rw [← p.mk_rep]
    simp only [a_l, Equiv.coe_fn_mk]; erw [Projectivization.map_mk]; rfl
  have hid : (M.val)ᵀ.mulVec u ⬝ᵥ (↑M⁻¹ : a_v).mulVec p.rep = u ⬝ᵥ p.rep := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one, Matrix.one_mulVec]
  rw [hmk, a_K, hid]
theorem a_s {d : ℕ} (M : (a_v)ˣ) (a : Fin d → a_h) (p : a_r) : mult (fun i => (M.val)ᵀ.mulVec (a i)) (a_l M p) = mult a p := by simp only [mult, a_E]
theorem a_D {d : ℕ} (M : (a_v)ˣ) {a : Fin d → a_h} (ha : IsEssArr a) : IsEssArr (fun i => (M.val)ᵀ.mulVec (a i)) := by
  have hinj : ∀ v, (M.val)ᵀ.mulVec v = 0 → v = 0 := fun v hv => by
    have := congr_arg ((↑M⁻¹ : a_v))ᵀ.mulVec hv; rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one, Matrix.one_mulVec] at this; exact this
  refine ⟨fun i h => ha.1 i (hinj _ h), fun i j hij c h => ha.2.1 i j hij c ?_, fun q => ?_⟩
  · apply sub_eq_zero.mp; apply hinj; rw [Matrix.mulVec_sub, Matrix.mulVec_smul]; exact sub_eq_zero.mpr h
  · obtain ⟨p, rfl⟩ := (a_l M).surjective q; rw [a_s]; exact ha.2.2 p
theorem a_7 {d : ℕ} (M : (a_v)ˣ) {a : Fin d → a_h} (ha : IsEssArr a) (i : Fin d) : (a_b (fun j => (M.val)ᵀ.mulVec (a j)) (a_D M ha) i).card = (a_b a ha i).card := by
  refine Finset.card_bij (fun p _ => (a_l M).symm p) (fun p hp => ?_)
    (fun _ _ _ _ h => (a_l M).symm.injective h) (fun p hp => ⟨a_l M p, ?_, by simp⟩)
  · obtain ⟨q, rfl⟩ := (a_l M).surjective p; simpa only [a_b, Finset.mem_filter, a_d, a_s, a_E, Equiv.symm_apply_apply] using hp
  · simpa only [a_b, Finset.mem_filter, a_d, a_s, a_E] using hp
theorem a_A {v : a_h} (hv : v ≠ 0) : ∃ M : (a_v)ˣ, (M.val)ᵀ.mulVec v = ![0, 0, 1] := by
  have hex : ∃ k : Fin 3, v k ≠ 0 := Function.ne_iff.mp hv; rcases hex with ⟨k, hk⟩
  fin_cases k
  · let A : a_v := ![![0, 1, 0], ![0, 0, 1], ![v 0, v 1, v 2]]; have hdet : A.det = v 0 := by rw [Matrix.det_fin_three]; simp [A]
    let Au : (a_v)ˣ := Matrix.nonsingInvUnit A (isUnit_iff_ne_zero.mpr (hdet ▸ hk)); refine ⟨Au⁻¹, ?_⟩
    have hmul : Aᵀ.mulVec ![0, 0, 1] = v := by
      have ha2 : ∀ c, Aᵀ c 2 = A 2 c := fun _ => rfl
      ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, z_f3, ha2, A]
    have hm : ((↑Au⁻¹ : a_v))ᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, show A = Au.val from rfl, Units.mul_inv, Matrix.transpose_one]
    rw [← hmul, Matrix.mulVec_mulVec, hm, Matrix.one_mulVec]
  · let A : a_v := ![![1, 0, 0], ![0, 0, 1], ![v 0, v 1, v 2]]; have hdet : A.det = -v 1 := by rw [Matrix.det_fin_three]; simp [A]
    let Au : (a_v)ˣ := Matrix.nonsingInvUnit A (isUnit_iff_ne_zero.mpr (by rw [hdet]; exact neg_ne_zero.mpr hk))
    refine ⟨Au⁻¹, ?_⟩
    have hmul : Aᵀ.mulVec ![0, 0, 1] = v := by
      have ha2 : ∀ c, Aᵀ c 2 = A 2 c := fun _ => rfl
      ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, z_f3, ha2, A]
    have hm : ((↑Au⁻¹ : a_v))ᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, show A = Au.val from rfl, Units.mul_inv, Matrix.transpose_one]
    rw [← hmul, Matrix.mulVec_mulVec, hm, Matrix.one_mulVec]
  · let A : a_v := ![![1, 0, 0], ![0, 1, 0], ![v 0, v 1, v 2]]; have hdet : A.det = v 2 := by rw [Matrix.det_fin_three]; simp [A]
    let Au : (a_v)ˣ := Matrix.nonsingInvUnit A (isUnit_iff_ne_zero.mpr (hdet ▸ hk)); refine ⟨Au⁻¹, ?_⟩
    have hmul : Aᵀ.mulVec ![0, 0, 1] = v := by
      have ha2 : ∀ c, Aᵀ c 2 = A 2 c := fun _ => rfl
      ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, z_f3, ha2, A]
    have hm : ((↑Au⁻¹ : a_v))ᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, show A = Au.val from rfl, Units.mul_inv, Matrix.transpose_one]
    rw [← hmul, Matrix.mulVec_mulVec, hm, Matrix.one_mulVec]
theorem a_ai {w : a_h} (hw : w ≠ 0) : ∃ M : (a_v)ˣ, (↑M⁻¹ : a_v).mulVec w = ![0, 0, 1] := by
  obtain ⟨N, hN⟩ := a_A hw; let Mt : a_v := ((↑N⁻¹ : a_v))ᵀ; let Mti : a_v := (N.val)ᵀ; have h1 : Mt * Mti = 1 := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  have h2 : Mti * Mt = 1 := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  exact ⟨⟨Mt, Mti, h1, h2⟩, hN⟩
theorem a_O (P : a_i) : (X 2 : a_i) ∣ P ↔ aeval (![X 0, X 1, 0] : Fin 3 → a_i) P = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩; simp [map_mul]
  · intro h0; rw [P.as_sum]; apply Finset.dvd_sum; intro m _; by_cases hm : m 2 = 0
    · have hc : coeff m (aeval (![X 0, X 1, 0] : Fin 3 → a_i) P) = coeff m P := by
        conv_lhs => rw [P.as_sum]
        rw [map_sum, coeff_sum]; rw [Finset.sum_eq_single m]
        · have hmon : aeval (![X 0, X 1, (0 : a_i)] : Fin 3 → a_i)
              (monomial m (coeff m P)) = monomial m (coeff m P) := by
            rw [aeval_monomial, monomial_eq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← C_mul']; congr 1; refine Finsupp.prod_congr fun k _ => by fin_cases k <;> simp [hm]
          rw [hmon, coeff_monomial, if_pos rfl]
        · intro s _ hsm; rw [aeval_monomial]; by_cases hs : s 2 = 0
          · have hprod : (s.prod fun k e => (![X 0, X 1, (0 : a_i)] k) ^ e) =
                s.prod fun k e => (X k : a_i) ^ e := by
              refine Finsupp.prod_congr fun k _ => by fin_cases k <;> simp [hs]
            rw [hprod, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← C_mul', ← monomial_eq,
              coeff_monomial, if_neg hsm]
          · have hzero : (s.prod fun k e => (![X 0, X 1, (0 : a_i)] k) ^ e) = 0 := by
              rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hs)]; simp [zero_pow hs]
            simp [hzero]
        · intro hnm; simp [notMem_support_iff.mp hnm]
      rw [h0, coeff_zero] at hc; simp [hc]
    · have hm1 : Finsupp.single (2 : Fin 3) 1 ≤ m := by
        intro k; fin_cases k <;> (simp; try omega)
      refine ⟨monomial (m - Finsupp.single 2 1) (coeff m P), ?_⟩
      rw [X, monomial_mul, one_mul, add_tsub_cancel_of_le hm1]
theorem a_x {v : a_h} (hv : v ≠ 0) (P : a_i) : lineForm v ∣ P ↔ ∀ x : a_h, v ⬝ᵥ x = 0 → eval x P = 0 := by
  constructor
  · rintro ⟨Q, rfl⟩ x hx; have hlv : eval x (lineForm v) = v ⬝ᵥ x := by
      simp [lineForm, map_sum, dotProduct]
    simp [map_mul, hlv, hx]
  · intro hvan; obtain ⟨M, hM⟩ := a_A hv; have hl : a_e M.val (lineForm v) = X 2 := by
      rw [a_V, hM]; simp [lineForm, z_f3]
    suffices h2 : (X 2 : a_i) ∣ a_e M.val P by
      rcases h2 with ⟨Q, hQ⟩; rw [← hl] at hQ; refine ⟨a_e (↑M⁻¹) Q, ?_⟩
      have h1 := congr_arg (a_e (↑M⁻¹)) hQ; have hinv : ∀ R, a_e (↑M⁻¹) (a_e M.val R) = R := fun R => by
        have := AlgHom.congr_fun (a_Y (↑M⁻¹) M.val) R; simpa [Units.mul_inv, a_ah] using this
      rwa [map_mul, hinv, hinv] at h1
    rw [a_O]; set R := aeval (![X 0, X 1, 0] : Fin 3 → a_i) (a_e M.val P)
    suffices heval : ∀ y : a_h, eval y R = 0 by
      exact MvPolynomial.funext fun y => by simpa using heval y
    intro y; let y0 : a_h := ![y 0, y 1, 0]; let x : a_h := M.val.mulVec y0; have hvx : v ⬝ᵥ x = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM]; simp [y0, dotProduct, z_f3]
    have hev : eval y R = eval x P := by
      have hcomp : ((MvPolynomial.aeval y).comp (MvPolynomial.aeval (![X 0, X 1, (0 : a_i)]))).comp
          (a_e M.val) = MvPolynomial.aeval x := by
        apply MvPolynomial.algHom_ext; intro k
        simp [a_e, lineForm, x, y0, Matrix.mulVec, dotProduct, z_f3]
      exact AlgHom.congr_fun hcomp P
    rw [hev, hvan x hvx]
theorem a_u {v : a_h} (hv : v ≠ 0) : Prime (lineForm v) := by
  refine ⟨(lineForm_isHomogeneous_one hv).2, ?_, fun P Q h => ?_⟩
  · intro hu; obtain ⟨M, hM⟩ := a_A hv; have hl : a_e M.val (lineForm v) = X 2 := by
      rw [a_V, hM]; simp [lineForm, z_f3]
    have hu2 : IsUnit (X 2 : a_i) := hl ▸ hu.map (a_e M.val).toMonoidHom; rcases hu2 with ⟨u, hu'⟩
    have := congr_arg (eval (0 : a_h)) u.val_inv; rw [hu'] at this; simp at this
  · rw [a_x hv] at h ⊢; rw [a_x hv]; by_contra hneither; push Not at hneither
    rcases hneither with ⟨⟨x₁, hx₁, hP₁⟩, ⟨x₂, hx₂, hQ₂⟩⟩
    let φ : Fin 3 → a_y := fun k =>
      Polynomial.C (x₁ k) * (1 - Polynomial.X) + Polynomial.C (x₂ k) * Polynomial.X
    have hev : ∀ (t : ℂ) (R : a_i), Polynomial.eval t (aeval φ R) = eval ((1 - t) • x₁ + t • x₂) R := fun t R => by
      have hcomp : (Polynomial.aeval t).comp (MvPolynomial.aeval φ) =
          MvPolynomial.aeval ((1 - t) • x₁ + t • x₂) := by
        apply MvPolynomial.algHom_ext; intro k; simp only [AlgHom.comp_apply, aeval_X, φ, map_add, map_mul, map_sub, map_one,
          Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      simpa using AlgHom.congr_fun hcomp R
    let pP : a_y := aeval φ P; let pQ : a_y := aeval φ Q; have hP_ne : pP ≠ 0 := fun h0 => hP₁ (by
      have h1 := hev 0 P; simp [pP, h0] at h1; exact h1.symm)
    have hQ_ne : pQ ≠ 0 := fun h0 => hQ₂ (by
      have h1 := hev 1 Q; simp [pQ, h0] at h1; exact h1.symm)
    have hPQ0 : pP * pQ = 0 := by
      apply Polynomial.funext; intro t; have hvt : v ⬝ᵥ ((1 - t) • x₁ + t • x₂) = 0 := by
        simp [dotProduct_add, dotProduct_smul, hx₁, hx₂]
      rw [Polynomial.eval_zero, show pP * pQ = aeval φ (P * Q) from (map_mul _ P Q).symm, hev]; exact h _ hvt
    rcases mul_eq_zero.mp hPQ0 with hp0 | hq0
    · exact hP_ne hp0
    · exact hQ_ne hq0
theorem a_o {u v : a_h} (hu : u ≠ 0) (hv : v ≠ 0) (hnp : ∀ c : ℂ, u ≠ c • v) : ¬ (lineForm u ∣ lineForm v) := by
  rintro ⟨Q, hQ⟩; have hQ0 : Q ≠ 0 := fun h0 => (lineForm_isHomogeneous_one hv).2 (by simp [hQ, h0])
  have h1 := (lineForm_isHomogeneous_one hu).1; have h2 := (lineForm_isHomogeneous_one hv).1; have htd : Q.totalDegree = 0 := by
    have hmt : (lineForm u * Q).totalDegree =
        (lineForm u).totalDegree + Q.totalDegree :=
      totalDegree_mul_of_isDomain (lineForm_isHomogeneous_one hu).2 hQ0
    rw [← hQ, h2.totalDegree (lineForm_isHomogeneous_one hv).2,
      h1.totalDegree (lineForm_isHomogeneous_one hu).2] at hmt
    omega
  rw [totalDegree_eq_zero_iff_eq_C] at htd; set c := coeff 0 Q; have hc0 : c ≠ 0 := fun hc => hQ0 (htd.trans (by simp [c, hc]))
  apply hnp c⁻¹; ext k; have hck := congr_arg (coeff (Finsupp.single k 1)) hQ; rw [htd, mul_comm, coeff_C_mul] at hck; have hcf : ∀ w : a_h, coeff (Finsupp.single k 1) (lineForm w) = w k := by
    intro w; simp only [lineForm, coeff_sum, coeff_C_mul, coeff_X]; rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; have : Finsupp.single j 1 ≠ Finsupp.single k 1 := fun he =>
        hjk (by simpa [Finsupp.single_eq_single_iff] using he)
      simp [this]
    · simp
  rw [hcf v, hcf u] at hck; simp [hck, inv_mul_cancel_left₀ hc0]
theorem a_I {ι : Type*} {v : a_h} (hv : v ≠ 0) (s : Finset ι) (f : ι → a_i) (h : lineForm v ∣ ∏ j ∈ s, f j) : ∃ j ∈ s, lineForm v ∣ f j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso; rw [Finset.prod_empty] at h; exact (a_u hv).not_isUnit (isUnit_of_dvd_one h)
  | @insert j s hnj ih =>
    rw [Finset.prod_insert hnj] at h; rcases (a_u hv).2.2 _ _ h with hj | hs
    · exact ⟨j, Finset.mem_insert_self j s, hj⟩
    · obtain ⟨k, hk, hkf⟩ := ih hs; exact ⟨k, Finset.mem_insert_of_mem hk, hkf⟩
theorem a_Q {d : ℕ} {a : Fin d → a_h} (ha : IsEssArr a) (s : Finset (Fin d)) {P : a_i} (hdvd : ∀ i ∈ s, lineForm (a i) ∣ P) : (∏ i ∈ s, lineForm (a i)) ∣ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hni ih =>
    rw [Finset.prod_insert hni]; obtain ⟨Q, rfl⟩ := ih fun j hj => hdvd j (Finset.mem_insert_of_mem hj)
    rcases (a_u (ha.1 i)).2.2 _ _ (hdvd i (Finset.mem_insert_self i s)) with hpr | ⟨R, rfl⟩
    · exfalso; obtain ⟨j, hj, hij⟩ := a_I (ha.1 i) s _ hpr; exact a_o (ha.1 i) (ha.1 j) (ha.2.1 i j (fun he => hni (he ▸ hj))) hij
    · exact ⟨R, by rw [← mul_assoc, mul_comm _ (lineForm (a i)), mul_assoc]⟩
theorem a_z {d : ℕ} {a : Fin d → a_h} (ha : IsEssArr a) {A : Fin 3 → a_i} (hsyz : ∑ k : Fin 3, A k * pderiv k (defEq a) = 0) (i : Fin d) : lineForm (a i) ∣ ∑ k : Fin 3, C (a i k) * A k := by
  let ℓ := lineForm (a i); let g := ∏ j ∈ Finset.univ.erase i, lineForm (a j); have hf : defEq a = ℓ * g := (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm; have hpl : ∀ k : Fin 3, pderiv k ℓ = C (a i k) := fun k => by
    simp [ℓ, lineForm, pderiv_X, Pi.single_apply]
  have hdvd : ℓ ∣ g * (∑ k : Fin 3, C (a i k) * A k) := by
    rw [a_x (ha.1 i)]; intro x hx; have hℓx : eval x ℓ = 0 := by
      simpa [ℓ, lineForm, dotProduct] using hx
    have h0 := congr_arg (eval x) hsyz; simp only [hf, pderiv_mul, hpl, map_sum, map_mul, map_add, eval_C, hℓx, zero_mul, map_zero] at h0; rw [map_mul, map_sum, Finset.mul_sum, ← h0]; refine Finset.sum_congr rfl fun k _ => by simp only [map_mul, eval_C]; ring
  rcases (a_u (ha.1 i)).2.2 _ _ hdvd with hlg | hres
  · exfalso; obtain ⟨j, hj, hij⟩ := a_I (ha.1 i) _ _ hlg; exact a_o (ha.1 i) (ha.1 j)
      (ha.2.1 i j (Ne.symm (Finset.mem_erase.mp hj).1)) hij
  · exact hres
theorem a_8 {d : ℕ} (hd : 1 ≤ d) {a : Fin d → a_h} (ha : ∀ i, a i ≠ 0) {A : Fin 3 → a_i} (hne : ∃ k, A k ≠ 0) (hsyz : ∑ k : Fin 3, A k * pderiv k (defEq a) = 0) (Q : a_i) : ¬ (∀ k : Fin 3, A k = Q * X k) := by
  intro hall; have h1 : Q * (∑ k : Fin 3, X k * pderiv k (defEq a)) = 0 := by
    rw [Finset.mul_sum, ← hsyz]; refine Finset.sum_congr rfl fun k _ => by rw [hall k, mul_assoc]
  rw [euler_defEq a ha, ← C_mul'] at h1; have hd0 : (C (d : ℂ) : a_i) ≠ 0 := C_eq_zero.not.mpr (Nat.cast_ne_zero.mpr (by omega)); have hf0 := (defEq_isHomogeneous a ha).2; have hQ0 : Q = 0 := (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hd0 hf0); rcases hne with ⟨k, hk⟩
  exact hk (by simp [hall k, hQ0])
theorem a_j {d : ℕ} (hd : 3 ≤ d) {a : Fin d → a_h} (ha : IsEssArr a) : 1 ≤ mdr a := by
  by_contra h0; have hm0 : mdr a = 0 := by omega
  obtain ⟨A, hne, hhom, hsyz⟩ := hm0 ▸ hasJacSyzygy_mdr (by omega) a ha.1
  let v : a_h := fun k => coeff 0 (A k)
  have hAc : ∀ k, A k = C (v k) := fun k =>
    totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (hhom k).totalDegree_le)
  have hv : v ≠ 0 := by intro hv0; rcases hne with ⟨k, hk⟩; exact hk ((hAc k).trans (by simp [congr_fun hv0 k]))
  let p := Projectivization.mk ℂ v hv; have hall : ∀ i : Fin d, a i ⬝ᵥ p.rep = 0 := by
    intro i; rw [a_K]; have ht := a_z ha hsyz i; have hsum : (∑ k : Fin 3, C (a i k) * A k) = C (a i ⬝ᵥ v) := by
      simp only [hAc, ← C_mul, dotProduct, map_sum]
    rw [hsum] at ht; by_contra hne0
    rcases ht with ⟨Q, hQ⟩
    have hu : IsUnit (lineForm (a i)) := IsUnit.of_mul_eq_one (Q * C (a i ⬝ᵥ v)⁻¹)
        (by rw [← mul_assoc, ← hQ, ← map_mul, mul_inv_cancel₀ hne0, map_one])
    exact (a_u (ha.1 i)).not_isUnit hu
  have hmd : mult a p = d := by simp [mult, hall]
  exact absurd hmd (ne_of_lt (ha.2.2 p))
theorem a_ae {d : ℕ} (hd : 3 ≤ d) {a : Fin d → a_h} (ha1 : ∀ i, a i ≠ 0) (ha2 : ∀ i j, i ≠ j → ∀ c : ℂ, a i ≠ c • a j) (h0 : HasJacSyzygy a 0) : ∃ p : a_r, mult a p = d := by
  by_contra hno; push Not at hno
  have ha : IsEssArr a := ⟨ha1, ha2, fun p => lt_of_le_of_ne
    (le_trans (Finset.card_le_univ _) (by simp)) (hno p)⟩
  have h1 := a_j hd ha; have h2 := mdr_le a h0; omega
theorem a_R {d : ℕ} (hd : 3 ≤ d) {a : Fin d → a_h} (ha : IsEssArr a) (p₀ : a_r) (hm : mult a p₀ < d) : HasJacSyzygy a (d - mult a p₀) := by
  obtain ⟨M, hM⟩ := a_ai p₀.rep_nonzero
  let b : Fin d → a_h := fun i => (M.val)ᵀ.mulVec (a i)
  rw [← a_N M]; set m₀ := mult a p₀
  let G := Finset.univ.filter fun i : Fin d => a i ⬝ᵥ p₀.rep = 0
  let H := Finset.univ.filter fun i : Fin d => a i ⬝ᵥ p₀.rep ≠ 0
  have hG : G.card = m₀ := rfl; have hH : H.card = d - m₀ := by
    have : H.card + G.card = d := by
      simpa [G, H] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin d))) (fun i => a i ⬝ᵥ p₀.rep ≠ 0)
    omega
  have hb2 : ∀ i : Fin d, b i 2 = a i ⬝ᵥ p₀.rep := fun i => by
    have : (M.val)ᵀ.mulVec (a i) ⬝ᵥ ![0, 0, (1 : ℂ)] = a i ⬝ᵥ p₀.rep := by
      rw [← hM, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one, Matrix.one_mulVec]
    simpa [b, dotProduct, z_f3] using this
  let g := ∏ i ∈ G, lineForm (b i); let h := ∏ i ∈ H, lineForm (b i); have hfb : defEq b = g * h := by
    unfold defEq
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => a i ⬝ᵥ p₀.rep = 0) _).symm
  have hgz : pderiv 2 g = 0 := by
    have : ∀ i ∈ G, pderiv 2 (lineForm (b i)) = 0 := fun i hi => by
      simp [lineForm, pderiv_X, Pi.single_apply, hb2 i, (Finset.mem_filter.mp hi).2]
    exact a_5 G _ 2 this
  have hfz : pderiv 2 (defEq b) = g * pderiv 2 h := by rw [hfb, pderiv_mul, hgz]; ring
  have hb_ess := a_D M ha; have hhh : h.IsHomogeneous (d - m₀) := by
    rw [← hH]; simpa using IsHomogeneous.prod H (fun i => lineForm (b i))
      (fun _ => 1) fun i _ => (lineForm_isHomogeneous_one (hb_ess.1 i)).1
  have hh_ne : h ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    (lineForm_isHomogeneous_one (hb_ess.1 i)).2
  have hhz_hom : (pderiv 2 h).IsHomogeneous (d - m₀ - 1) := hhh.pderiv (i := 2); have hpos : 1 ≤ d - m₀ := by omega
  let A : Fin 3 → a_i := ![X 0 * pderiv 2 h, X 1 * pderiv 2 h, X 2 * pderiv 2 h - C (d : ℂ) * h]; refine ⟨A, ?_, ?_, ?_⟩
  · refine ⟨2, ?_⟩
    intro h20; by_cases hhz0 : pderiv 2 h = 0
    · simp [A, hhz0, Nat.cast_ne_zero.mpr (by omega : d ≠ 0), hh_ne] at h20
    · have hmain : X 2 * pderiv 2 h = C (d : ℂ) * h := sub_eq_zero.mp h20; obtain ⟨i₀, hi₀⟩ : H.Nonempty := Finset.card_pos.mp (by omega); have hbi0 : b i₀ 2 ≠ 0 := by rw [hb2]; exact (Finset.mem_filter.mp hi₀).2
      have hhe : h = lineForm (b i₀) *
          ∏ j ∈ H.erase i₀, lineForm (b j) :=
        (Finset.mul_prod_erase H _ hi₀).symm
      have hdvd_h : lineForm (b i₀) ∣ X 2 * pderiv 2 h := by
        rw [hmain, hhe]; exact ⟨C (d : ℂ) * ∏ j ∈ H.erase i₀, lineForm (b j), by ring⟩
      have hpi := a_u (hb_ess.1 i₀); rcases hpi.dvd_or_dvd hdvd_h with hx2 | hph
      · have hnp : ∀ c : ℂ, b i₀ ≠ c • (![0, 0, 1] : a_h) := by
          intro c hce; have he2 : X 2 = lineForm ![0, 0, 1] := by
            simp [lineForm, z_f3]
          have hc0 : c ≠ 0 := fun hc => hbi0 (by simp [hce, hc])
          set R := ∏ j ∈ H.erase i₀, lineForm (b j); have hhi : h = C c * X 2 * R := by
            rw [hhe, hce]; have : lineForm (c • (![0, 0, 1] : a_h)) = C c * X 2 := by
              simp [lineForm, z_f3]
            rw [this, mul_assoc]
          have hp2 : pderiv 2 h = C c * (R + X 2 * pderiv 2 R) := by rw [hhi, mul_assoc, pderiv_C_mul, pderiv_mul, pderiv_X_self]; ring
          have heq2 : X 2 * (R + X 2 * pderiv 2 R) = C (d : ℂ) * (X 2 * R) := by
            have h1' := hmain; rw [hp2, hhi] at h1'; apply mul_left_cancel₀ (C_eq_zero.not.mpr hc0)
            linear_combination h1'
          have heq3 : X 2 * pderiv 2 R = C ((d : ℂ) - 1) * R := by apply mul_left_cancel₀ (X_ne_zero (2 : Fin 3) (R := ℂ)); rw [map_sub, map_one]; linear_combination heq2
          have hd1 : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : d ≠ 1)); have hx2R : (X 2 : a_i) ∣ R := ⟨C ((d : ℂ) - 1)⁻¹ * pderiv 2 R, by
              apply mul_left_cancel₀ (C_eq_zero.not.mpr hd1)
              have h1 : C ((d : ℂ) - 1) * (C ((d : ℂ) - 1)⁻¹ * (X 2 * pderiv 2 R)) = C ((d : ℂ) - 1) * R := by rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hd1, map_one, one_mul, heq3]
              linear_combination h1.symm⟩
          rw [he2] at hx2R; obtain ⟨j, hj, hdj⟩ := a_I (by simp) _ _ hx2R; rw [← he2] at hdj; rw [he2] at hdj; have hnp' : ∀ c' : ℂ, (![0, 0, 1] : a_h) ≠ c' • b j := fun c' hc' =>
            hb_ess.2.1 i₀ j (Ne.symm (Finset.mem_erase.mp hj).1) (c * c')
              (by change b i₀ = (c * c') • b j; rw [hce, hc', smul_smul])
          exact a_o (by simp) (hb_ess.1 j) hnp' hdj
        have he2 : (X 2 : a_i) = lineForm ![0, 0, 1] := by simp [lineForm, z_f3]
        exact a_o (hb_ess.1 i₀) (by simp) hnp (he2 ▸ hx2)
      · set R := ∏ j ∈ H.erase i₀, lineForm (b j); have hp2 : pderiv 2 h = C (b i₀ 2) * R +
            lineForm (b i₀) * pderiv 2 R := by
          rw [hhe, pderiv_mul]; have hpd2 : pderiv 2 (lineForm (b i₀)) = C (b i₀ 2) := by
            simp [lineForm, pderiv_X, Pi.single_apply]
          rw [hpd2, add_comm]
        rw [hp2] at hph; have hdR : lineForm (b i₀) ∣ C (b i₀ 2) * R := (dvd_add_left (dvd_mul_right _ _)).mp hph; rcases hpi.dvd_or_dvd hdR with hc | hR
        · rcases hc with ⟨Q, hQ⟩
          exact hpi.not_isUnit (IsUnit.of_mul_eq_one (Q * C (b i₀ 2)⁻¹)
            (by rw [← mul_assoc, ← hQ, ← map_mul, mul_inv_cancel₀ hbi0, map_one]))
        · obtain ⟨j, hj, hdj⟩ := Prime.exists_mem_finset_dvd hpi hR; exact a_o (hb_ess.1 i₀) (hb_ess.1 j)
            (hb_ess.2.1 i₀ j (Ne.symm (Finset.mem_erase.mp hj).1)) hdj
  · intro k; have hx : ∀ j : Fin 3, (X j * pderiv 2 h).IsHomogeneous (d - m₀) := fun j => by
      have := (isHomogeneous_X (R := ℂ) j).mul hhz_hom; rwa [show 1 + (d - m₀ - 1) = d - m₀ by omega] at this
    fin_cases k
    · exact hx 0
    · exact hx 1
    · exact (hx 2).sub (by simpa using (isHomogeneous_C (Fin 3) (d : ℂ)).mul hhh)
  · have he := euler_defEq b hb_ess.1; rw [Algebra.smul_def, map_natCast] at he; simp only [z_f3, A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; have he' : X 0 * pderiv 0 (defEq b) +
        X 1 * pderiv 1 (defEq b) +
        X 2 * pderiv 2 (defEq b) =
        C (d : ℂ) * (g * h) := by
      rw [← hfb]; simpa [z_f3, add_assoc] using he
    calc X 0 * pderiv 2 h * pderiv 0 (defEq b) +
          X 1 * pderiv 2 h * pderiv 1 (defEq b) +
          (X 2 * pderiv 2 h - C (d : ℂ) * h) * pderiv 2 (defEq b)
        = pderiv 2 h * (X 0 * pderiv 0 (defEq b) +
            X 1 * pderiv 1 (defEq b) +
            X 2 * pderiv 2 (defEq b)) -
          C (d : ℂ) * h * pderiv 2 (defEq b) := by ring
      _ = 0 := by rw [he', hfz]; ring
theorem a_9 {d : ℕ} (hd : 6 ≤ d) {a : Fin d → a_h} (ha : IsEssArr a) (p₀ : a_r) (hm4 : 4 ≤ mult a p₀) (hmd : mult a p₀ ≤ d - 2) (hsaito : ∀ (b : Fin d → a_h), IsEssArr b → ∀ (r : ℕ), 1 ≤ r → r ≤ d - 2 → ∀ (A B : Fin 3 → a_i), (∀ i, (A i).IsHomogeneous r) → (∀ i, (B i).IsHomogeneous (d - 1 - r)) → (∑ i, A i * pderiv i (defEq b) = 0) → (∑ i, B i * pderiv i (defEq b) = 0) → (∃ c : ℂ, c ≠ 0 ∧ Matrix.det ![fun i : Fin 3 => (X i : a_i), A, B] = C c * defEq b) → totalTjurina b = ((d - 1 : ℤ) ^ 2 - (r : ℤ) * ((d - 1 : ℤ) - (r : ℤ)))) : let m₀ := mult a p₀; let r := mdr a
    r = d - m₀ ∨
      (r = m₀ - 1 ∧ totalTjurina a =
        (d - 1 : ℤ) ^ 2 - (r : ℤ) * ((d - 1 : ℤ) - (r : ℤ))) ∨
      (m₀ ≤ r ∧ r ≤ d - m₀ - 1) := by
  set m₀ := mult a p₀; set r := mdr a; have hr_le : r ≤ d - m₀ := mdr_le a (a_R (by omega) ha p₀ (by omega)); by_cases hreq : r = d - m₀
  · exact Or.inl hreq
  have hr_lt : r < d - m₀ := lt_of_le_of_ne hr_le hreq; right; obtain ⟨M, hM⟩ := a_ai p₀.rep_nonzero
  let b : Fin d → a_h := fun i => (M.val)ᵀ.mulVec (a i)
  have hb : IsEssArr b := a_D M ha; have hr_b : mdr b = r := a_W M a; have hr_pos : 1 ≤ r := a_j (by omega) ha; obtain ⟨A, hAne, hAhom, hAsyz⟩ := hr_b ▸ hasJacSyzygy_mdr (by omega) b hb.1
  let G := Finset.univ.filter fun i : Fin d => a i ⬝ᵥ p₀.rep = 0
  let H := Finset.univ.filter fun i : Fin d => a i ⬝ᵥ p₀.rep ≠ 0
  have hG : G.card = m₀ := rfl; have hH : H.card = d - m₀ := by
    have : H.card + G.card = d := by
      simpa [G, H] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin d))) (fun i => a i ⬝ᵥ p₀.rep ≠ 0)
    omega
  have hb2 : ∀ i : Fin d, b i 2 = a i ⬝ᵥ p₀.rep := fun i => by
    have : (M.val)ᵀ.mulVec (a i) ⬝ᵥ ![0, 0, (1 : ℂ)] = a i ⬝ᵥ p₀.rep := by
      rw [← hM, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one, Matrix.one_mulVec]
    simpa [b, dotProduct, z_f3] using this
  let g := ∏ i ∈ G, lineForm (b i); let h := ∏ i ∈ H, lineForm (b i); have hfb : defEq b = g * h := by
    unfold defEq
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => a i ⬝ᵥ p₀.rep = 0) _).symm
  have hgh : g.IsHomogeneous m₀ := by
    rw [← hG]; simpa using IsHomogeneous.prod G (fun i => lineForm (b i))
      (fun _ => 1) fun i _ => (lineForm_isHomogeneous_one (hb.1 i)).1
  have hhh : h.IsHomogeneous (d - m₀) := by
    rw [← hH]; simpa using IsHomogeneous.prod H (fun i => lineForm (b i))
      (fun _ => 1) fun i _ => (lineForm_isHomogeneous_one (hb.1 i)).1
  have hg_ne : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (lineForm_isHomogeneous_one (hb.1 i)).2
  have hh_ne : h ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (lineForm_isHomogeneous_one (hb.1 i)).2
  have hgz : pderiv 2 g = 0 := by
    refine a_5 G _ 2 fun i hi => by
      simp [lineForm, pderiv_X, Pi.single_apply, hb2 i, (Finset.mem_filter.mp hi).2]
  have hfz : pderiv 2 (defEq b) = g * pderiv 2 h := by rw [hfb, pderiv_mul, hgz]; ring
  set W := X 0 * A 1 - X 1 * A 0; have hWhom : W.IsHomogeneous (r + 1) := by
    have h0 : (X 0 * A 1).IsHomogeneous (r + 1) := by simpa [add_comm] using (isHomogeneous_X (R := ℂ) (0 : Fin 3)).mul (hAhom 1)
    have h1 : (X 1 * A 0).IsHomogeneous (r + 1) := by simpa [add_comm] using (isHomogeneous_X (R := ℂ) (1 : Fin 3)).mul (hAhom 0)
    exact h0.sub h1
  have hgdvd : g ∣ W := by
    apply a_Q hb G; intro i hi; have hbi2 : b i 2 = 0 := by rw [hb2]; exact (Finset.mem_filter.mp hi).2
    have ht := a_z hb hAsyz i; rw [a_x (hb.1 i)] at ht ⊢; intro x hx; have ht0 := ht x hx; simp only [z_f3, hbi2, map_zero, zero_mul, add_zero, map_add, map_mul, eval_C] at ht0; have hx' : b i 0 * x 0 + b i 1 * x 1 = 0 := by
      simpa [dotProduct, z_f3, hbi2] using hx
    simp only [W, map_sub, map_mul, eval_X]; by_cases hb0 : b i 0 ≠ 0
    · apply mul_left_cancel₀ hb0
      linear_combination eval x (A 1) * hx' - x 1 * ht0
    · push Not at hb0
      have hb1 : b i 1 ≠ 0 := fun hb1 => hb.1 i (by ext k; fin_cases k <;> assumption)
      apply mul_left_cancel₀ hb1
      linear_combination x 0 * ht0 - eval x (A 0) * hx'
  have hWne : W ≠ 0 := by
    intro hW0; have heq : X 0 * A 1 = X 1 * A 0 := sub_eq_zero.mp hW0; have hpX0 : Prime (X 0 : a_i) := by
      have : (X 0 : a_i) = lineForm ![1, 0, 0] := by simp [lineForm, z_f3]
      rw [this]; exact a_u (by simp)
    have hx0A0 : (X 0 : a_i) ∣ A 0 := by
      rcases hpX0.dvd_or_dvd ⟨A 1, heq.symm⟩ with hx01 | h0
      · exfalso; have h1 : (X 0 : a_i) = lineForm ![1, 0, 0] := by
          simp [lineForm, z_f3]
        have h2 : (X 1 : a_i) = lineForm ![0, 1, 0] := by simp [lineForm, z_f3]
        exact a_o (by simp) (by simp)
          (fun c hc => by have := congr_fun hc 0; simp at this) (h1 ▸ h2 ▸ hx01)
      · exact h0
    rcases hx0A0 with ⟨Q, hQ⟩
    have hA1 : A 1 = X 1 * Q := mul_left_cancel₀ (X_ne_zero (0 : Fin 3))
      (heq.trans (by rw [hQ]; ring))
    have hrel : C (d : ℂ) * Q * h + (A 2 - Q * X 2) * pderiv 2 h = 0 := by
      apply mul_left_cancel₀ hg_ne
      have he : ∑ k : Fin 3, X k * pderiv k (defEq b) = C (d : ℂ) * (g * h) := by rw [euler_defEq b hb.1, hfb, ← C_mul']
      have hs : Q * (∑ k : Fin 3, X k * pderiv k (defEq b)) +
          (A 2 - Q * X 2) * pderiv 2 (defEq b) = 0 := by
        rw [← hAsyz]; simp only [z_f3, hQ, hA1]; ring
      rw [he, hfz] at hs; linear_combination hs
    have hA2_ne : A 2 - Q * X 2 ≠ 0 := fun h0 =>
      a_8 (by omega) hb.1 hAne hAsyz Q fun k => by
        fin_cases k
        · simpa [mul_comm] using hQ
        · simpa [mul_comm] using hA1
        · exact sub_eq_zero.mp h0
    have hQhom : Q.IsHomogeneous (r - 1) := by
      by_cases hQ0 : Q = 0
      · simp [hQ0, isHomogeneous_zero]
      · have h0' : (X 0 * Q).IsHomogeneous r := hQ ▸ hAhom 0; intro m hm; have : (Finsupp.single (0 : Fin 3) 1 + m).sum (fun _ e => e) = r := by
          have hcm : coeff (Finsupp.single 0 1 + m) (X 0 * Q) ≠ 0 := by simpa [X, coeff_monomial_mul] using hm
          simpa [Finsupp.weight, Finsupp.linearCombination] using h0' hcm
        have hs : (Finsupp.single (0 : Fin 3) 1 + m).sum (fun _ e => e) =
            1 + m.sum (fun _ e => e) := by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
        simpa [Finsupp.weight, Finsupp.linearCombination] using (by omega : m.sum (fun _ e => e) = r - 1)
    have hhdvd : h ∣ (A 2 - Q * X 2) := by
      apply a_Q hb H; intro i hi; have hbi2 : b i 2 ≠ 0 := by rw [hb2]; exact (Finset.mem_filter.mp hi).2
      have hhe : h = lineForm (b i) *
          ∏ j ∈ H.erase i, lineForm (b j) :=
        (Finset.mul_prod_erase H _ hi).symm
      have hdvd1 : lineForm (b i) ∣ (A 2 - Q * X 2) * pderiv 2 h :=
        ⟨-C (d : ℂ) * Q * ∏ j ∈ H.erase i, lineForm (b j), by
          have : C (d : ℂ) * Q * h = lineForm (b i) *
              (C (d : ℂ) * Q * ∏ j ∈ H.erase i, lineForm (b j)) := by
            rw [hhe]; ring
          linear_combination hrel - this⟩
      have hpi := a_u (hb.1 i); rcases hpi.dvd_or_dvd hdvd1 with hok | hph
      · exact hok
      · exfalso; set R := ∏ j ∈ H.erase i, lineForm (b j); have hp2 : pderiv 2 h = C (b i 2) * R +
            lineForm (b i) * pderiv 2 R := by
          rw [hhe, pderiv_mul]; have hpd2 : pderiv 2 (lineForm (b i)) = C (b i 2) := by
            simp [lineForm, pderiv_X, Pi.single_apply]
          rw [hpd2, add_comm]
        rw [hp2] at hph; rcases hpi.dvd_or_dvd ((dvd_add_left (dvd_mul_right _ _)).mp hph) with hc | hR
        · rcases hc with ⟨U, hU⟩
          exact hpi.not_isUnit (IsUnit.of_mul_eq_one (U * C (b i 2)⁻¹)
            (by rw [← mul_assoc, ← hU, ← map_mul, mul_inv_cancel₀ hbi2, map_one]))
        · obtain ⟨j, hj, hdj⟩ := Prime.exists_mem_finset_dvd hpi hR; exact a_o (hb.1 i) (hb.1 j)
            (hb.2.1 i j (Ne.symm (Finset.mem_erase.mp hj).1)) hdj
    rcases hhdvd with ⟨U, hU⟩
    have hUne : U ≠ 0 := fun h0 => hA2_ne (by simp [hU, h0])
    have hdiff_hom : (A 2 - Q * X 2).IsHomogeneous r := (hAhom 2).sub (by
        have := hQhom.mul (isHomogeneous_X (R := ℂ) (2 : Fin 3)); rwa [show r - 1 + 1 = r by omega] at this)
    have hdeg := totalDegree_mul_of_isDomain hh_ne hUne; rw [← hU, hdiff_hom.totalDegree hA2_ne, hhh.totalDegree hh_ne] at hdeg; omega
  rcases hgdvd with ⟨U, hU⟩
  have hUne : U ≠ 0 := fun h0 => hWne (by simp [hU, h0])
  have hdeg := totalDegree_mul_of_isDomain hg_ne hUne; rw [← hU, hWhom.totalDegree hWne, hgh.totalDegree hg_ne] at hdeg; have hrm : m₀ - 1 ≤ r := by omega
  by_cases hreq2 : r = m₀ - 1
  · left; refine ⟨hreq2, ?_⟩
    have htdU : U.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at htdU; set c₀ := coeff 0 U; have hc₀ : c₀ ≠ 0 := fun h0 => hUne (htdU.trans (by simp [c₀, h0]))
    let B : Fin 3 → a_i := ![X 0 * pderiv 2 h, X 1 * pderiv 2 h, X 2 * pderiv 2 h - C (d : ℂ) * h]; have hdm : d - 1 - r = d - m₀ := by omega
    have hhz_hom : (pderiv 2 h).IsHomogeneous (d - m₀ - 1) := hhh.pderiv (i := 2); have hBhom : ∀ k : Fin 3, (B k).IsHomogeneous (d - 1 - r) := fun k => by
      rw [hdm]; have hx : ∀ j : Fin 3, (X j * pderiv 2 h).IsHomogeneous (d - m₀) := fun j => by
        have := (isHomogeneous_X (R := ℂ) j).mul hhz_hom; rwa [show 1 + (d - m₀ - 1) = d - m₀ by omega] at this
      fin_cases k
      · exact hx 0
      · exact hx 1
      · exact (hx 2).sub (by simpa using (isHomogeneous_C (Fin 3) (d : ℂ)).mul hhh)
    have hBsyz : ∑ k : Fin 3, B k * pderiv k (defEq b) = 0 := by
      have he : ∑ k : Fin 3, X k * pderiv k (defEq b) = C (d : ℂ) * (g * h) := by rw [euler_defEq b hb.1, hfb, ← C_mul']
      have he' : X 0 * pderiv 0 (defEq b) +
          X 1 * pderiv 1 (defEq b) +
          X 2 * pderiv 2 (defEq b) = C (d : ℂ) * (g * h) := by
        simpa only [z_f3, add_assoc] using he
      simp only [z_f3, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      calc X 0 * pderiv 2 h * pderiv 0 (defEq b) +
            X 1 * pderiv 2 h * pderiv 1 (defEq b) +
            (X 2 * pderiv 2 h - C (d : ℂ) * h) * pderiv 2 (defEq b)
          = pderiv 2 h * (X 0 * pderiv 0 (defEq b) +
              X 1 * pderiv 1 (defEq b) +
              X 2 * pderiv 2 (defEq b)) -
            C (d : ℂ) * h * pderiv 2 (defEq b) := by ring
        _ = 0 := by rw [he', hfz]; ring
    have hdet : Matrix.det ![fun i : Fin 3 => (X i : a_i), A, B] =
        C (-(d : ℂ) * c₀) * defEq b := by
      have hWg : X 0 * A 1 - X 1 * A 0 = C c₀ * g := by change W = C c₀ * g; rw [hU, htdU, mul_comm]
      rw [show (![fun i : Fin 3 => (X i : a_i), A, B] : Matrix (Fin 3) (Fin 3) _) =
        Matrix.of ![fun i : Fin 3 => (X i : a_i), A, B] from rfl, Matrix.det_fin_three, hfb]
      simp only [Matrix.of_apply, B, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_neg, map_mul]; linear_combination -C (d : ℂ) * h * hWg
    have htau_eq : totalTjurina b = totalTjurina a := by
      rw [a_T hb, a_T ha]; refine Finset.sum_bij (fun p _ => (a_l M).symm p) (fun p hp => ?_)
        (fun _ _ _ _ h' => (a_l M).symm.injective h')
        (fun p hp => ⟨a_l M p, ?_, by simp⟩) (fun p _ => ?_)
      · obtain ⟨q, rfl⟩ := (a_l M).surjective p; rw [a_d] at hp ⊢; simpa only [b, Equiv.symm_apply_apply, a_s] using hp
      · rw [a_d] at hp ⊢; simpa only [b, a_s] using hp
      · obtain ⟨q, rfl⟩ := (a_l M).surjective p; simp only [b, Equiv.symm_apply_apply, a_s]
    rw [← htau_eq]; exact hsaito b hb r hr_pos (by omega) A B hAhom hBhom hAsyz hBsyz
      ⟨-(d : ℂ) * c₀, mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) hc₀, hdet⟩
  · exact Or.inr ⟨by omega, by omega⟩
noncomputable def a_a : a_i →ₐ[ℂ] a_i := aeval ![X 0, X 1, 0]
noncomputable def a_p : a_i →ₐ[ℂ] a_y := aeval ![1, Polynomial.X, 0]
theorem a_af {P : a_i} {q : ℕ} (hP : P.IsHomogeneous q) : (a_a P).IsHomogeneous q := by
  have heq : a_a = a_e ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]] := by
    apply MvPolynomial.algHom_ext; intro k
    fin_cases k <;> simp [a_a, a_e, lineForm, z_f3]
  rw [heq]; exact a_M _ hP
theorem a_B {P : a_i} {q : ℕ} (hP : P.IsHomogeneous q) : (a_p P).natDegree ≤ q := by
  rw [P.as_sum, map_sum]; refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]; refine ⟨Nat.zero_le q, fun m hm => ?_⟩
  have hmq : m 0 + m 1 + m 2 = q := by have := hP (mem_support_iff.mp hm); simpa [Finsupp.weight, Finsupp.linearCombination, Finsupp.sum_fintype, z_f3, add_assoc] using this
  change (a_p ((monomial m) (coeff m P))).natDegree ≤ q; simp only [a_p, monomial_eq, map_mul, aeval_C, map_finsuppProd, aeval_X, map_pow]; rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, one_mul,
    Algebra.algebraMap_eq_smul_one]
  by_cases hm2 : m 2 = 0
  · simp only [hm2, pow_zero, mul_one, ← Polynomial.C_mul']; exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by rw [Polynomial.natDegree_X_pow]; omega)
  · simp [zero_pow hm2]
theorem a_F {P : a_i} {q : ℕ} (hP : P.IsHomogeneous q) : (a_p P).coeff q = eval ![0, 1, 0] P := by
  rw [P.as_sum, map_sum, Polynomial.finsetSum_coeff, eval_sum]; refine Finset.sum_congr rfl fun m hm => ?_
  have hmq : m 0 + m 1 + m 2 = q := by have := hP (mem_support_iff.mp hm); simpa [Finsupp.weight, Finsupp.linearCombination, Finsupp.sum_fintype, z_f3, add_assoc] using this
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_three]
  simp only [a_p, monomial_eq, map_mul, map_finsuppProd, aeval_X, map_pow]; rw [show aeval (![1, Polynomial.X, 0] : Fin 3 → a_y) (C (coeff m P)) =
      Polynomial.C (coeff m P) by simp,
    Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow, one_mul, Polynomial.coeff_C_mul]; by_cases hm2 : m 2 = 0
  · simp only [hm2, pow_zero, mul_one]; by_cases hm0 : m 0 = 0
    · have hm1 : m 1 = q := by omega
      simp [hm0, hm1]
    · have hm1 : q ≠ m 1 := by omega
      simp [zero_pow hm0, hm1]
  · simp [zero_pow hm2]
theorem a_J {P : a_i} (t : ℂ) : (a_p P).eval t = eval ![1, t, 0] P := by
  have hcomp : (Polynomial.aeval t).comp a_p = MvPolynomial.aeval (![1, t, 0] : a_h) := by apply MvPolynomial.algHom_ext; intro k; fin_cases k <;> simp [a_p]
  simpa using AlgHom.congr_fun hcomp P
theorem a_aa {P : a_i} {q : ℕ} (hP : P.IsHomogeneous q) (hne : a_a P ≠ 0) : a_p P ≠ 0 := by
  intro h0; apply hne; apply MvPolynomial.funext; intro x; have hev : eval x (a_a P) = eval ![x 0, x 1, 0] P := by
    have hcomp : (MvPolynomial.aeval x).comp a_a =
        MvPolynomial.aeval (![x 0, x 1, 0] : a_h) := by
      apply MvPolynomial.algHom_ext; intro k; fin_cases k <;> simp [a_a]
    simpa using AlgHom.congr_fun hcomp P
  rw [hev, map_zero]; by_cases hx0 : x 0 ≠ 0
  · have hsc : (![x 0, x 1, 0] : a_h) = x 0 • ![1, x 1 / x 0, 0] := by
      ext k; fin_cases k <;> simp [mul_div_cancel₀ _ hx0]
    rw [hsc, a_H hP, ← a_J, h0, Polynomial.eval_zero, mul_zero]
  · push Not at hx0
    have hsc : (![x 0, x 1, 0] : a_h) = x 1 • ![0, 1, 0] := by ext k; fin_cases k <;> simp [hx0]
    rw [hsc, a_H hP, ← a_F hP, h0, Polynomial.coeff_zero, mul_zero]
def a_m {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (j : Fin (d - 1)) : Fin d :=
  ((i.cast (show d = (d - 1) + 1 by omega)).succAbove j).cast (show (d - 1) + 1 = d by omega)
theorem a_1 {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (j : Fin (d - 1)) : a_m hd i j ≠ i := fun h =>
  (i.cast (show d = (d - 1) + 1 by omega)).succAbove_ne j (by
    have := congr_arg (Fin.cast (show d = (d - 1) + 1 by omega)) h
    simp [a_m] at this)
theorem a_q {d : ℕ} (hd : 1 ≤ d) (i : Fin d) : Function.Injective (a_m hd i) := fun j₁ j₂ h =>
  Fin.succAbove_right_injective (p := i.cast (show d = (d - 1) + 1 by omega)) (by
    have := congr_arg (Fin.cast (show d = (d - 1) + 1 by omega)) h
    simpa [a_m] using this)
theorem a_G {k : Fin 3} {P : a_i} {r : ℕ} (hr : 1 ≤ r) (h : (X k * P).IsHomogeneous r) : P.IsHomogeneous (r - 1) := by
  intro m hm; have hcm : coeff (Finsupp.single k 1 + m) (X k * P) ≠ 0 := by
    simpa [X, coeff_monomial_mul] using hm
  have h1 : (Finsupp.single k (1 : ℕ) 0 + m 0) + (Finsupp.single k (1 : ℕ) 1 + m 1) +
      (Finsupp.single k (1 : ℕ) 2 + m 2) = r := by
    simpa [Finsupp.weight, Finsupp.linearCombination, Finsupp.sum_fintype, z_f3, add_assoc] using h hcm
  have h2 : m 0 + m 1 + m 2 = r - 1 := by fin_cases k <;> simp at h1 <;> omega
  simpa [Finsupp.weight, Finsupp.linearCombination, Finsupp.sum_fintype, z_f3, add_assoc] using h2
theorem a_0 {d : ℕ} (hd : 3 ≤ d) {b : Fin d → a_h} (hb : IsEssArr b) (i : Fin d) (hbi : b i = ![0, 0, 1]) {r : ℕ} (hr : 1 ≤ r) {A : Fin 3 → a_i} (hAne : ∃ k, A k ≠ 0) (hAhom : ∀ k, (A k).IsHomogeneous r) (hAsyz : ∑ k : Fin 3, A k * pderiv k (defEq b) = 0) (hW0 : a_a (X 0 * A 1 - X 1 * A 0) = 0) : HasJacSyzygy (fun j : Fin (d - 1) => b (a_m (by omega) i j)) (r - 1) := by
  have heq : X 0 * a_a (A 1) = X 1 * a_a (A 0) := by have := hW0; simp only [map_sub, map_mul, a_a, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at this; exact sub_eq_zero.mp this
  have hpX0 : Prime (X 0 : a_i) := by
    have : (X 0 : a_i) = lineForm ![1, 0, 0] := by simp [lineForm, z_f3]
    rw [this]; exact a_u (by simp)
  have hx0 : (X 0 : a_i) ∣ a_a (A 0) := by
    rcases hpX0.dvd_or_dvd ⟨a_a (A 1), heq.symm⟩ with h01 | hok
    · exfalso; have h1 : (X 0 : a_i) = lineForm ![1, 0, 0] := by
        simp [lineForm, z_f3]
      have h2 : (X 1 : a_i) = lineForm ![0, 1, 0] := by simp [lineForm, z_f3]
      exact a_o (by simp) (by simp)
        (fun c hc => by have := congr_fun hc 0; simp at this) (h1 ▸ h2 ▸ h01)
    · exact hok
  rcases hx0 with ⟨q0, hq0⟩; let q := a_a q0; have hres_idem : ∀ P, a_a (a_a P) = a_a P := fun P => by
    have hc : a_a.comp a_a = a_a := by apply MvPolynomial.algHom_ext; intro k; fin_cases k <;> simp [a_a]
    exact AlgHom.congr_fun hc P
  have hA0r : a_a (A 0) = q * X 0 := by have := congr_arg a_a hq0; rw [hres_idem, map_mul] at this; simpa [a_a, q, mul_comm] using this
  have hA1r : a_a (A 1) = q * X 1 := by apply mul_left_cancel₀ (X_ne_zero (0 : Fin 3)); rw [heq, hA0r]; ring
  have hA2r : a_a (A 2) = 0 := by
    have ht := a_z hb hAsyz i; have hl : lineForm (b i) = X 2 := by
      simp [hbi, lineForm, z_f3]
    have hs : (∑ k : Fin 3, C (b i k) * A k) = A 2 := by simp [hbi, z_f3]
    rw [hl, hs, a_O] at ht; exact ht
  have hqhom : q.IsHomogeneous (r - 1) := by
    by_cases hqz : q = 0
    · simp [hqz, isHomogeneous_zero]
    · have h0' : (X 0 * q).IsHomogeneous r := by
        rw [mul_comm, ← hA0r]; exact a_af (hAhom 0)
      exact a_G hr h0'
  have hdvd2 : ∀ k : Fin 3, (X 2 : a_i) ∣ (A k - q * X k) := fun k => by
    rw [a_O]; change a_a (A k - q * X k) = 0; have hqr : a_a q = q := hres_idem q0
    fin_cases k <;> simp [map_sub, map_mul, hqr, hA0r, hA1r, hA2r] <;> simp [a_a]
  choose At hAt using hdvd2
  have hAthom : ∀ k : Fin 3, (At k).IsHomogeneous (r - 1) := fun k => by
    have hdk : (A k - q * X k).IsHomogeneous r := (hAhom k).sub (by
        have := hqhom.mul (isHomogeneous_X (R := ℂ) k); rwa [show r - 1 + 1 = r by omega] at this)
    rw [hAt k] at hdk; exact a_G hr hdk
  let b' : Fin (d - 1) → a_h := fun j => b (a_m (by omega) i j)
  set g := defEq b'; have hfb : defEq b = X 2 * g := by
    unfold defEq
    have hl : lineForm (b i) = X 2 := by simp [hbi, lineForm, z_f3]
    rcases d with _ | d'
    · omega
    · rw [Fin.prod_univ_succAbove _ i, hl]; rfl
  have hstep : (C (d : ℂ) * q + At 2) * g + X 2 * (∑ k : Fin 3, At k * pderiv k g) = 0 := by
    apply mul_left_cancel₀ (X_ne_zero (2 : Fin 3))
    have hAeq : ∀ k, A k = q * X k + X 2 * At k := fun k => eq_add_of_sub_eq' (hAt k)
    have he : ∑ k : Fin 3, X k * pderiv k (defEq b) = C (d : ℂ) * defEq b := by rw [euler_defEq b hb.1, ← C_mul']
    have hs : q * (∑ k, X k * pderiv k (defEq b)) +
        X 2 * (∑ k, At k * pderiv k (defEq b)) = 0 := by
      rw [← hAsyz, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by rw [hAeq k]; ring
    rw [he, hfb] at hs; have hpg : ∀ k : Fin 3, pderiv k (X 2 * g) =
        (if k = 2 then g else 0) + X 2 * pderiv k g := fun k => by
      fin_cases k <;> (simp [pderiv_X]; try ring)
    have h02 : (0 : Fin 3) ≠ 2 := by intro h; cases Fin.val_eq_of_eq h
    have h12 : (1 : Fin 3) ≠ 2 := by intro h; cases Fin.val_eq_of_eq h
    simp only [hpg, z_f3, if_neg h02, if_neg h12, ↓reduceIte] at hs ⊢; linear_combination hs
  have hpX2 : Prime (X 2 : a_i) := by
    have : (X 2 : a_i) = lineForm ![0, 0, 1] := by simp [lineForm, z_f3]
    rw [this]; exact a_u (by simp)
  have hx2d : (X 2 : a_i) ∣ (C (d : ℂ) * q + At 2) := by
    have hd1 : (X 2 : a_i) ∣ (C (d : ℂ) * q + At 2) * g := ⟨-(∑ k, At k * pderiv k g), by linear_combination hstep⟩
    rcases hpX2.dvd_or_dvd hd1 with hok | hdg
    · exact hok
    · exfalso; obtain ⟨j, _, hdj⟩ := Prime.exists_mem_finset_dvd hpX2 hdg; have hl : (X 2 : a_i) = lineForm (b i) := by
        simp [hbi, lineForm, z_f3]
      exact a_o (hb.1 i) (hb.1 _)
        (hb.2.1 i _ (a_1 (by omega) i _).symm) (hl ▸ hdj)
  rcases hx2d with ⟨R, hR⟩
  have hgsyz : ∑ k : Fin 3, At k * pderiv k g = -R * g := by
    apply mul_left_cancel₀ (X_ne_zero (2 : Fin 3))
    linear_combination hstep - g * hR
  let Ah : Fin 3 → a_i := fun k => C ((d - 1 : ℕ) : ℂ) * At k + R * X k
  refine ⟨Ah, ?_, ?_, ?_⟩
  · by_contra hall; push Not at hall
    have hd1 : ((d - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); apply a_8 (by omega) hb.1 hAne hAsyz (q - C ((d - 1 : ℕ) : ℂ)⁻¹ * (X 2 * R)); intro k; have h0k : C ((d - 1 : ℕ) : ℂ) * At k = -(R * X k) := eq_neg_of_add_eq_zero_left (hall k); have hAtk : At k = -C ((d - 1 : ℕ) : ℂ)⁻¹ * (R * X k) := by
      apply mul_left_cancel₀ (C_eq_zero.not.mpr hd1)
      rw [h0k, show C ((d - 1 : ℕ) : ℂ) * (-C ((d - 1 : ℕ) : ℂ)⁻¹ * (R * X k)) =
        -(C (((d - 1 : ℕ) : ℂ) * ((d - 1 : ℕ) : ℂ)⁻¹) * (R * X k)) by rw [map_mul]; ring,
        mul_inv_cancel₀ hd1, map_one, one_mul]
    have hAeq : A k = q * X k + X 2 * At k := eq_add_of_sub_eq' (hAt k); rw [hAeq, hAtk]; ring
  · intro k; have h1 : (C ((d - 1 : ℕ) : ℂ) * At k).IsHomogeneous (r - 1) := by
      simpa using (isHomogeneous_C (Fin 3) ((d - 1 : ℕ) : ℂ)).mul (hAthom k)
    by_cases hR0 : R = 0
    · simpa [Ah, hR0] using h1
    · have hr2 : 2 ≤ r := by
        have hsum_hom : (X 2 * R).IsHomogeneous (r - 1) := by
          rw [← hR]; have hcq : (C (d : ℂ) * q).IsHomogeneous (r - 1) := by
            simpa using (isHomogeneous_C (Fin 3) (d : ℂ)).mul hqhom
          exact hcq.add (hAthom 2)
        have htd := totalDegree_mul_of_isDomain (X_ne_zero (2 : Fin 3)) hR0; rw [hsum_hom.totalDegree (mul_ne_zero (X_ne_zero 2) hR0), totalDegree_X] at htd; omega
      have hRhom : R.IsHomogeneous (r - 2) := by
        have hsum_hom : (X 2 * R).IsHomogeneous (r - 1) := by
          rw [← hR]; have hcq : (C (d : ℂ) * q).IsHomogeneous (r - 1) := by
            simpa using (isHomogeneous_C (Fin 3) (d : ℂ)).mul hqhom
          exact hcq.add (hAthom 2)
        simpa [show r - 1 - 1 = r - 2 by omega] using a_G (by omega) hsum_hom
      have h2 : (R * X k).IsHomogeneous (r - 1) := by
        have := hRhom.mul (isHomogeneous_X (R := ℂ) k); rwa [show r - 2 + 1 = r - 1 by omega] at this
      exact h1.add h2
  · have heg : ∑ k : Fin 3, X k * pderiv k g = C ((d - 1 : ℕ) : ℂ) * g := by
      rw [euler_defEq b' fun j => hb.1 _, ← C_mul']
    simp only [Ah, add_mul, Finset.sum_add_distrib]; have h1 : (∑ k, C ((d - 1 : ℕ) : ℂ) * At k * pderiv k g) =
        C ((d - 1 : ℕ) : ℂ) * ∑ k, At k * pderiv k g := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    have h2 : (∑ k, R * X k * pderiv k g) = R * ∑ k, X k * pderiv k g := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, h2, hgsyz, heg]; ring
theorem a_ab {d : ℕ} {b : Fin d → a_h} (hb : IsEssArr b) (i : Fin d) (hbi : b i = ![0, 0, 1]) {A : Fin 3 → a_i} (hAsyz : ∑ k : Fin 3, A k * pderiv k (defEq b) = 0) {p : a_r} (hp : p ∈ a_b b hb i) : eval p.rep (a_a (X 0 * A 1 - X 1 * A 0)) = 0 := by
  have hp2 : p.rep 2 = 0 := by have := (Finset.mem_filter.mp hp).2; simpa [hbi, dotProduct, z_f3] using this
  have h2 : 2 ≤ mult b p := (a_d hb p).mp (Finset.mem_filter.mp hp).1; obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ i ∧ b j ⬝ᵥ p.rep = 0 := by
    have h1lt : 1 < (Finset.univ.filter fun k : Fin d => b k ⬝ᵥ p.rep = 0).card := by unfold mult at h2; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv; by_cases hui : u = i
    · exact ⟨v, fun h => huv (hui.trans h.symm), hv⟩
    · exact ⟨u, hui, hu⟩
  have ht := (a_x (hb.1 j) _).mp (a_z hb hAsyz j) p.rep hj.2; have hbj01 : b j 0 ≠ 0 ∨ b j 1 ≠ 0 := by
    by_contra h01; push Not at h01
    apply hb.2.1 j i hj.1 (b j 2)
    ext k; fin_cases k <;> simp [hbi, h01.1, h01.2]
  have hrep : (![p.rep 0, p.rep 1, 0] : a_h) = p.rep := by ext k; fin_cases k <;> simp [hp2]
  have hev : eval p.rep (a_a (X 0 * A 1 - X 1 * A 0)) =
      p.rep 0 * eval p.rep (A 1) - p.rep 1 * eval p.rep (A 0) := by
    have hc : (MvPolynomial.aeval p.rep).comp a_a = MvPolynomial.aeval p.rep := by apply MvPolynomial.algHom_ext; intro k; fin_cases k <;> simp [a_a, hp2]
    have h1 : eval p.rep (a_a (X 0 * A 1 - X 1 * A 0)) = eval p.rep (X 0 * A 1 - X 1 * A 0) := AlgHom.congr_fun hc (X 0 * A 1 - X 1 * A 0)
    simpa only [map_sub, map_mul, eval_X] using h1
  rw [hev]; have hA20 : eval p.rep (A 2) = 0 := by
    have hti := a_z hb hAsyz i; have hl : lineForm (b i) = X 2 := by
      simp [hbi, lineForm, z_f3]
    have hs : (∑ k : Fin 3, C (b i k) * A k) = A 2 := by simp [hbi, z_f3]
    rw [hl, hs] at hti; rcases hti with ⟨Q, hQ⟩; simp [hQ, hp2]
  simp only [z_f3, map_add, map_mul, eval_C, hA20, mul_zero, add_zero] at ht; have hjp : b j 0 * p.rep 0 + b j 1 * p.rep 1 = 0 := by
    simpa [dotProduct, z_f3, hp2] using hj.2
  rcases hbj01 with h0 | h1
  · apply mul_left_cancel₀ h0
    linear_combination eval p.rep (A 1) * hjp - p.rep 1 * ht
  · apply mul_left_cancel₀ h1
    linear_combination p.rep 0 * ht - eval p.rep (A 0) * hjp
theorem a_am {d : ℕ} {b : Fin d → a_h} (hb : IsEssArr b) (i : Fin d) (hbi : b i = ![0, 0, 1]) {r : ℕ} {A : Fin 3 → a_i} (hAhom : ∀ k, (A k).IsHomogeneous r) (hAsyz : ∑ k : Fin 3, A k * pderiv k (defEq b) = 0) (hWne : a_a (X 0 * A 1 - X 1 * A 0) ≠ 0) : (a_b b hb i).card ≤ r + 1 := by
  set W := X 0 * A 1 - X 1 * A 0; have hWhom : W.IsHomogeneous (r + 1) :=
    IsHomogeneous.sub (by simpa [add_comm] using (isHomogeneous_X (R := ℂ) (0 : Fin 3)).mul (hAhom 1))
      (by simpa [add_comm] using (isHomogeneous_X (R := ℂ) (1 : Fin 3)).mul (hAhom 0))
  set pw := a_p W; have hpw_ne : pw ≠ 0 := a_aa hWhom hWne; have hpw_deg : pw.natDegree ≤ r + 1 := a_B hWhom
  let S1 := (a_b b hb i).filter fun p => p.rep 0 ≠ 0
  let S0 := (a_b b hb i).filter fun p => p.rep 0 = 0
  have hsplit : (a_b b hb i).card = S1.card + S0.card := by
    simpa only [S1, S0, not_not] using
      (Finset.card_filter_add_card_filter_not (s := a_b b hb i) (fun p => p.rep 0 ≠ 0)).symm
  have hinj : Set.InjOn (fun p : a_r => p.rep 1 / p.rep 0) S1 := by
    intro p₁ hp₁ p₂ hp₂ heq; have h10 : p₁.rep 0 ≠ 0 := (Finset.mem_filter.mp hp₁).2; have h20 : p₂.rep 0 ≠ 0 := (Finset.mem_filter.mp hp₂).2; have h12 : p₁.rep 2 = 0 := by
      simpa [hbi, dotProduct, z_f3] using (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
    have h22 : p₂.rep 2 = 0 := by simpa [hbi, dotProduct, z_f3] using (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
    rw [← p₁.mk_rep, ← p₂.mk_rep, Projectivization.mk_eq_mk_iff]; refine ⟨Units.mk0 (p₁.rep 0 / p₂.rep 0) (div_ne_zero h10 h20), ?_⟩
    ext k; fin_cases k
    · simp [div_mul_cancel₀ _ h20]
    · change (p₁.rep 0 / p₂.rep 0) * p₂.rep 1 = p₁.rep 1
      calc (p₁.rep 0 / p₂.rep 0) * p₂.rep 1 = (p₂.rep 1 / p₂.rep 0) * p₁.rep 0 := by ring
        _ = p₁.rep 1 := by rw [show p₂.rep 1 / p₂.rep 0 = p₁.rep 1 / p₁.rep 0 from heq.symm, div_mul_cancel₀ _ h10]
    · simp [h12, h22]
  have hroots : S1.image (fun p => p.rep 1 / p.rep 0) ⊆ pw.roots.toFinset := by
    intro t ht; rcases Finset.mem_image.mp ht with ⟨p, hp, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpw_ne, Polynomial.IsRoot, a_J]; have hp0 : p.rep 0 ≠ 0 := (Finset.mem_filter.mp hp).2; have hp2 : p.rep 2 = 0 := by
      simpa [hbi, dotProduct, z_f3] using (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hsc : p.rep = p.rep 0 • ![1, p.rep 1 / p.rep 0, 0] := by ext k; fin_cases k <;> simp [mul_div_cancel₀ _ hp0, hp2]
    have hz := a_ab hb i hbi hAsyz (Finset.mem_filter.mp hp).1; have hev : eval p.rep (a_a W) = eval p.rep W := by
      have hc : (MvPolynomial.aeval p.rep).comp a_a = MvPolynomial.aeval p.rep := by apply MvPolynomial.algHom_ext; intro k; fin_cases k <;> simp [a_a, hp2]
      simpa using AlgHom.congr_fun hc W
    rw [hev, hsc, a_H hWhom] at hz; exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hp0)
  have hS1 : S1.card ≤ pw.natDegree := by
    calc S1.card = (S1.image fun p => p.rep 1 / p.rep 0).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ pw.roots.toFinset.card := Finset.card_le_card hroots
      _ ≤ pw.roots.card := Multiset.toFinset_card_le _
      _ ≤ pw.natDegree := Polynomial.card_roots' pw
  rw [hsplit]; by_cases hS0e : S0 = ∅
  · rw [hS0e, Finset.card_empty]; omega
  · obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hS0e; have hS01 : S0.card = 1 := by
      rw [Finset.card_eq_one]; refine ⟨q, ?_⟩; ext p; constructor
      · intro hp; rw [Finset.mem_singleton]; have hp0 : p.rep 0 = 0 := (Finset.mem_filter.mp hp).2; have hq0 : q.rep 0 = 0 := (Finset.mem_filter.mp hq).2; have hp2 : p.rep 2 = 0 := by
          simpa [hbi, dotProduct, z_f3] using
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hq2 : q.rep 2 = 0 := by
          simpa [hbi, dotProduct, z_f3] using
            (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        have hp1 : p.rep 1 ≠ 0 := fun h1 => p.rep_nonzero (by ext k; fin_cases k <;> assumption)
        have hq1 : q.rep 1 ≠ 0 := fun h1 => q.rep_nonzero (by ext k; fin_cases k <;> assumption)
        rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff]; refine ⟨Units.mk0 (p.rep 1 / q.rep 1) (div_ne_zero hp1 hq1), ?_⟩
        ext k; fin_cases k <;> simp [hp0, hq0, hp2, hq2, div_mul_cancel₀ _ hq1]
      · intro hp; rw [Finset.mem_singleton.mp hp]; exact hq
    have htop0 : pw.coeff (r + 1) = 0 := by
      rw [a_F hWhom]; have hq0 : q.rep 0 = 0 := (Finset.mem_filter.mp hq).2; have hq2 : q.rep 2 = 0 := by
        simpa [hbi, dotProduct, z_f3] using
          (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      have hq1 : q.rep 1 ≠ 0 := fun h1 => q.rep_nonzero (by ext k; fin_cases k <;> assumption)
      have hsc : q.rep = q.rep 1 • ![0, 1, 0] := by ext k; fin_cases k <;> simp [hq0, hq2]
      have hz := a_ab hb i hbi hAsyz (Finset.mem_filter.mp hq).1; have hev : eval q.rep (a_a W) = eval q.rep W := by
        have hc : (MvPolynomial.aeval q.rep).comp a_a = MvPolynomial.aeval q.rep := by apply MvPolynomial.algHom_ext; intro k; fin_cases k <;> simp [a_a, hq2]
        simpa using AlgHom.congr_fun hc W
      rw [hev, hsc, a_H hWhom] at hz; exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hq1)
    have hlt_deg : pw.natDegree < r + 1 :=
      lt_of_le_of_ne hpw_deg fun he => hpw_ne (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, he, htop0]))
    omega
theorem a_P {d : ℕ} (hd : 3 ≤ d) {a : Fin d → a_h} (ha : IsEssArr a) (i : Fin d) : (a_b a ha i).card ≤ mdr a + 1 ∨ HasJacSyzygy (fun j : Fin (d - 1) => a (a_m (by omega) i j)) (mdr a - 1) := by
  obtain ⟨M, hM⟩ := a_A (ha.1 i)
  let b : Fin d → a_h := fun j => (M.val)ᵀ.mulVec (a j)
  have hb : IsEssArr b := a_D M ha; set r := mdr a; have hrb : mdr b = r := a_W M a; have hr1 : 1 ≤ r := a_j hd ha; obtain ⟨A, hAne, hAhom, hAsyz⟩ := hrb ▸ hasJacSyzygy_mdr (by omega) b hb.1; by_cases hW : a_a (X 0 * A 1 - X 1 * A 0) = 0
  · right; have hdrop := a_0 hd hb i hM hr1 hAne hAhom hAsyz hW; exact (a_N M _ (r - 1)).mp hdrop
  · left; rw [← a_7 M ha i]; exact a_am hb i hM hAhom hAsyz hW
theorem a_ac {d : ℕ} (hd : 4 ≤ d) {a : Fin d → a_h} (ha : IsEssArr a) : mdr a = 1 ↔ ∃ p : a_r, mult a p = d - 1 := by
  constructor
  · intro hr1; by_cases hdrop : ∃ i : Fin d, HasJacSyzygy (fun j : Fin (d - 1) => a (a_m (by omega) i j)) 0
    · rcases hdrop with ⟨i, h0⟩
      let a' : Fin (d - 1) → a_h := fun j => a (a_m (by omega) i j)
      obtain ⟨p, hp⟩ := a_ae (by omega) (fun j => ha.1 _)
        (fun j₁ j₂ h12 => ha.2.1 _ _ (fun he => h12 (a_q (by omega) i he))) h0
      refine ⟨p, ?_⟩
      have hge : d - 1 ≤ mult a p := by
        rw [← hp]
        let emb : Fin (d - 1) ↪ Fin d := ⟨fun j => a_m (by omega) i j, a_q (by omega) i⟩
        calc mult a' p
            = ((Finset.univ.filter fun j : Fin (d - 1) => a' j ⬝ᵥ p.rep = 0).map emb).card := by simp [mult]
          _ ≤ mult a p := Finset.card_le_card fun k hk => by
              rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      have hlt := ha.2.2 p; omega
    · push Not at hdrop
      have hall2 : ∀ i : Fin d, (a_b a ha i).card ≤ 2 := fun i => by
        rcases a_P (by omega) ha i with hle | hd'
        · omega
        · exact False.elim (hdrop i (by simpa [hr1] using hd'))
      let i0 : Fin d := ⟨0, by omega⟩
      have hc0 : (a_b a ha i0).card = 2 := by
        have hle := hall2 i0; have hne := a_U (by omega) ha i0; have h1 : 1 ≤ (a_b a ha i0).card := Finset.card_pos.mpr hne; by_contra hne2
        have hc1 : (a_b a ha i0).card = 1 := by omega
        rcases Finset.card_eq_one.mp hc1 with ⟨p, hp⟩; have hs := a_C ha i0; rw [hp, Finset.sum_singleton] at hs; have := ha.2.2 p; omega
      rcases Finset.card_eq_two.mp hc0 with ⟨p₁, p₂, hp12, heq0⟩; have hs0 := a_C ha i0; rw [heq0, Finset.sum_pair hp12] at hs0; have hm1 : 2 ≤ mult a p₁ :=
        (a_d ha p₁).mp (Finset.mem_filter.mp (by rw [heq0]; simp : p₁ ∈ a_b a ha i0)).1
      have hm2 : 2 ≤ mult a p₂ := (a_d ha p₂).mp (Finset.mem_filter.mp (by rw [heq0]; simp : p₂ ∈ a_b a ha i0)).1
      by_cases h1eq : mult a p₁ = 2
      · exact ⟨p₂, by omega⟩
      · by_cases h2eq : mult a p₂ = 2
        · exact ⟨p₁, by omega⟩
        · exfalso; have hp1i : a i0 ⬝ᵥ p₁.rep = 0 := (Finset.mem_filter.mp (by rw [heq0]; simp : p₁ ∈ a_b a ha i0)).2
          have hp2i : a i0 ⬝ᵥ p₂.rep = 0 := (Finset.mem_filter.mp (by rw [heq0]; simp : p₂ ∈ a_b a ha i0)).2
          have h31 : 2 ≤ ((Finset.univ.erase i0).filter fun j => a j ⬝ᵥ p₁.rep = 0).card := by
            have : (Finset.univ.filter fun j => a j ⬝ᵥ p₁.rep = 0) =
                insert i0 ((Finset.univ.erase i0).filter fun j => a j ⬝ᵥ p₁.rep = 0) := by
              ext j; by_cases hj : j = i0 <;> simp [hj, hp1i]
            have hc := congr_arg Finset.card this; rw [Finset.card_insert_of_notMem (by simp)] at hc; change mult a p₁ = _ at hc; omega
          obtain ⟨j₁, hj₁, j₃, hj₃, hj13⟩ := Finset.one_lt_card.mp
            (show 1 < ((Finset.univ.erase i0).filter fun j => a j ⬝ᵥ p₁.rep = 0).card by omega)
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj₁ hj₃; obtain ⟨j₂, hj₂⟩ : ∃ j₂ : Fin d, j₂ ≠ i0 ∧ a j₂ ⬝ᵥ p₂.rep = 0 := by
            obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < mult a p₂); simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv; by_cases hu0 : u = i0
            · exact ⟨v, fun h => huv (hu0.trans h.symm), hv⟩
            · exact ⟨u, hu0, hu⟩
          have hnp1 : a j₂ ⬝ᵥ p₁.rep ≠ 0 := fun h => hp12
            (((a_c (ha.1 i0) (ha.1 j₂) (ha.2.1 i0 j₂ hj₂.1.symm) p₁).mpr ⟨hp1i, h⟩).trans
              ((a_c (ha.1 i0) (ha.1 j₂) (ha.2.1 i0 j₂ hj₂.1.symm) p₂).mpr ⟨hp2i, hj₂.2⟩).symm)
          have h21 : j₂ ≠ j₁ := fun h => hnp1 (h ▸ hj₁.2)
          have h23 : j₂ ≠ j₃ := fun h => hnp1 (h ▸ hj₃.2)
          let q₁ := a_n (ha.1 j₂) (ha.1 j₁) (ha.2.1 j₂ j₁ h21)
          let q₃ := a_n (ha.1 j₂) (ha.1 j₃) (ha.2.1 j₂ j₃ h23); have hq1s := (a_c (ha.1 j₂) (ha.1 j₁) (ha.2.1 j₂ j₁ h21) q₁).mp rfl; have hq3s := (a_c (ha.1 j₂) (ha.1 j₃) (ha.2.1 j₂ j₃ h23) q₃).mp rfl; have hmem_of : ∀ (k : Fin d) (hk : j₂ ≠ k),
              a_n (ha.1 j₂) (ha.1 k) (ha.2.1 j₂ k hk) ∈ a_b a ha j₂ := fun k hk => by
            set q := a_n (ha.1 j₂) (ha.1 k) (ha.2.1 j₂ k hk); have hs := (a_c (ha.1 j₂) (ha.1 k) (ha.2.1 j₂ k hk) q).mp rfl; refine Finset.mem_filter.mpr ⟨(a_d ha q).mpr ?_, hs.1⟩
            have hsub : ({j₂, k} : Finset (Fin d)) ⊆ Finset.univ.filter (fun l => a l ⬝ᵥ q.rep = 0) := by intro l hl; simp only [Finset.mem_insert, Finset.mem_singleton] at hl; rcases hl with rfl | rfl <;> simp [hs.1, hs.2]
            unfold mult; linarith [Finset.card_le_card hsub, Finset.card_pair hk]
          have hp2m : p₂ ∈ a_b a ha j₂ := Finset.mem_filter.mpr
            ⟨(a_d ha p₂).mpr hm2, hj₂.2⟩
          have hne_p2q1 : p₂ ≠ q₁ := fun h => by
            have : a j₁ ⬝ᵥ p₂.rep = 0 := h ▸ hq1s.2; exact hp12 (((a_c (ha.1 i0) (ha.1 j₁) (ha.2.1 i0 j₁ hj₁.1.symm) p₁).mpr ⟨hp1i, hj₁.2⟩).trans
              ((a_c (ha.1 i0) (ha.1 j₁) (ha.2.1 i0 j₁ hj₁.1.symm) p₂).mpr ⟨hp2i, this⟩).symm)
          have hne_p2q3 : p₂ ≠ q₃ := fun h => by
            have : a j₃ ⬝ᵥ p₂.rep = 0 := h ▸ hq3s.2; exact hp12 (((a_c (ha.1 i0) (ha.1 j₃) (ha.2.1 i0 j₃ hj₃.1.symm) p₁).mpr ⟨hp1i, hj₃.2⟩).trans
              ((a_c (ha.1 i0) (ha.1 j₃) (ha.2.1 i0 j₃ hj₃.1.symm) p₂).mpr ⟨hp2i, this⟩).symm)
          have hne_q1q3 : q₁ ≠ q₃ := fun h => by
            have : a j₃ ⬝ᵥ q₁.rep = 0 := h ▸ hq3s.2; have hqp : q₁ = p₁ := ((a_c (ha.1 j₁) (ha.1 j₃) (ha.2.1 j₁ j₃ hj13) q₁).mpr ⟨hq1s.2, this⟩).trans
                ((a_c (ha.1 j₁) (ha.1 j₃) (ha.2.1 j₁ j₃ hj13) p₁).mpr ⟨hj₁.2, hj₃.2⟩).symm
            exact hnp1 (hqp ▸ hq1s.1)
          have hsub : ({p₂, q₁, q₃} : Finset _) ⊆ a_b a ha j₂ := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl
            · exact hp2m
            · exact hmem_of j₁ h21
            · exact hmem_of j₃ h23
          have h3c : ({p₂, q₁, q₃} : Finset _).card = 3 := by rw [Finset.card_insert_of_notMem (by simp [hne_p2q1, hne_p2q3]), Finset.card_pair hne_q1q3]
          linarith [Finset.card_le_card hsub, hall2 j₂]
  · rintro ⟨p, hp⟩; have h1 := a_j (by omega) ha; have h2 := mdr_le a (a_R (by omega) ha p (by omega)); omega
theorem a_S : ∀ {d : ℕ}, 3 ≤ d → ∀ {a : Fin d → a_h}, IsEssArr a → (∀ p : a_r, mult a p ≤ 3) → (d - 1) / 2 ≤ mdr a := by
  intro d hd
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a ha h3; by_cases hd3 : d = 3
    · subst hd3; exact a_j (by omega) ha
    have hd4 : 4 ≤ d := by omega
    by_contra hlt; push Not at hlt
    set r := mdr a; by_cases hdrop : ∃ i : Fin d, HasJacSyzygy (fun j : Fin (d - 1) => a (a_m (by omega) i j)) (r - 1)
    · rcases hdrop with ⟨i, hsyz'⟩
      let a' : Fin (d - 1) → a_h := fun j => a (a_m (by omega) i j)
      have hle_mult : ∀ p, mult a' p ≤ mult a p := by
        intro p
        let emb : Fin (d - 1) ↪ Fin d := ⟨fun j => a_m (by omega) i j, a_q (by omega) i⟩
        calc mult a' p
            = ((Finset.univ.filter fun j : Fin (d - 1) => a' j ⬝ᵥ p.rep = 0).map emb).card := by simp [mult]
          _ ≤ mult a p := Finset.card_le_card fun k hk => by
              rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      have ha' : IsEssArr a' := ⟨fun j => ha.1 _,
        fun j₁ j₂ h12 => ha.2.1 _ _ (fun he => h12 (a_q (by omega) i he)),
        fun p => by
          have hm3 := le_trans (hle_mult p) (h3 p); by_cases hd4' : d = 4
          · have hr1 := a_j (by omega) ha; omega
          · omega⟩
      have hih := ih (d - 1) (by omega) (by omega) ha' fun p => le_trans (hle_mult p) (h3 p)
      have hr' := mdr_le a' hsyz'; have hr1 := a_j (by omega) ha; omega
    · push Not at hdrop
      let i0 : Fin d := ⟨0, by omega⟩
      have hcard : (a_b a ha i0).card ≤ r + 1 := (a_P (by omega) ha i0).resolve_right (hdrop i0); have hls := a_C ha i0; have h2bound : d - 1 ≤ 2 * (a_b a ha i0).card := by
        rw [← hls]
        calc ∑ p ∈ a_b a ha i0, (mult a p - 1)
            ≤ ∑ _p ∈ a_b a ha i0, 2 := Finset.sum_le_sum fun p _ => by
              have := h3 p; omega
          _ = 2 * (a_b a ha i0).card := by simp [mul_comm]
      have hrodd : d = 2 * r + 3 := by omega
      have hcard_eq : (a_b a ha i0).card = r + 1 := by omega
      have hr1 : 1 ≤ r := a_j (by omega) ha; have hall3 : ∀ p ∈ a_b a ha i0, mult a p = 3 := by
        intro p hp; by_contra hne3
        have hle2 : mult a p - 1 ≤ 1 := by have := h3 p; omega
        have hlt_sum : ∑ q ∈ a_b a ha i0, (mult a q - 1) <
            2 * (a_b a ha i0).card := by
          rw [← Finset.add_sum_erase _ _ hp]; have hrest : ∑ q ∈ (a_b a ha i0).erase p, (mult a q - 1) ≤
              2 * ((a_b a ha i0).card - 1) := by
            calc _ ≤ ∑ _q ∈ (a_b a ha i0).erase p, 2 := Finset.sum_le_sum fun q _ => by have := h3 q; omega
              _ = 2 * ((a_b a ha i0).card - 1) := by simp [Finset.card_erase_of_mem hp, mul_comm]
          omega
        omega
      obtain ⟨M0, hM0⟩ := a_A (ha.1 i0)
      let b0 : Fin d → a_h := fun j => (M0.val)ᵀ.mulVec (a j)
      have hb0 : IsEssArr b0 := a_D M0 ha; have hrb0 : mdr b0 = r := a_W M0 a; obtain ⟨A0, hA0ne, hA0hom, hA0syz⟩ := hrb0 ▸ hasJacSyzygy_mdr (by omega) b0 hb0.1; have hW0ne : a_a (X 0 * A0 1 - X 1 * A0 0) ≠ 0 := fun hW0 =>
        hdrop i0 ((a_N M0 _ (r - 1)).mp
          (a_0 (by omega) hb0 i0 hM0 hr1 hA0ne hA0hom hA0syz hW0))
      have hW0hom : (X 0 * A0 1 - X 1 * A0 0).IsHomogeneous (r + 1) :=
        IsHomogeneous.sub (by simpa [add_comm] using (isHomogeneous_X (R := ℂ) (0 : Fin 3)).mul (hA0hom 1))
          (by simpa [add_comm] using (isHomogeneous_X (R := ℂ) (1 : Fin 3)).mul (hA0hom 0))
      have hpw0_ne := a_aa hW0hom hW0ne; obtain ⟨α, hα⟩ : ∃ α : ℂ, eval ![1, α, 0] (X 0 * A0 1 - X 1 * A0 0) ≠ 0 := by
        obtain ⟨α, hα⟩ : ∃ α : ℂ, α ∉ (a_p (X 0 * A0 1 - X 1 * A0 0)).roots.toFinset := Infinite.exists_notMem_finset _
        refine ⟨α, ?_⟩
        rw [← a_J]; intro hz; exact hα (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpw0_ne).mpr hz))
      let Nm : a_v := ![![0, 1, 0], ![1, α, 0], ![0, 0, 1]]; have hNdet : Nm.det = -1 := by rw [Matrix.det_fin_three]; simp [Nm]
      let N : (a_v)ˣ := Matrix.nonsingInvUnit Nm (isUnit_iff_ne_zero.mpr (by simp [hNdet]))
      let b : Fin d → a_h := fun j => (N.val)ᵀ.mulVec (b0 j)
      have hb : IsEssArr b := a_D N hb0; have hNval : N.val = Nm := rfl; have hbi : b i0 = ![0, 0, 1] := by
        have hb0i : b0 i0 = ![0, 0, 1] := hM0; change Nmᵀ.mulVec (b0 i0) = ![0, 0, 1]; rw [hb0i]; have hm : ∀ r c, Nmᵀ r c = Nm c r := fun _ _ => rfl
        ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, z_f3, hm, Nm]
      have hcard_b : (a_b b hb i0).card = r + 1 := by rw [a_7 N hb0 i0, a_7 M0 ha i0, hcard_eq]
      have hall3_b : ∀ p ∈ a_b b hb i0, mult b p = 3 := by
        intro p hp; obtain ⟨q, rfl⟩ := (a_l N).surjective p; obtain ⟨q0, rfl⟩ := (a_l M0).surjective q; rw [a_s, a_s]; apply hall3
        simpa only [b, b0, a_b, Finset.mem_filter, a_d, a_s, a_E] using hp
      let Ninv : a_v := ![![-α, 1, 0], ![1, 0, 0], ![0, 0, 1]]; have hNinv : N.val * Ninv = 1 := by
        rw [hNval, ← Matrix.ext_iff]; intro u v; rw [Matrix.mul_apply, Matrix.one_apply, z_f3]
        fin_cases u <;> fin_cases v <;> simp [Nm, Ninv]
      have hNinv_eq : (↑N⁻¹ : a_v) = Ninv := Units.inv_eq_of_mul_eq_one_right hNinv
      let A : Fin 3 → a_i := fun j =>
        ∑ k : Fin 3, C (Ninv j k) * a_e N.val (A0 k)
      have hAhom : ∀ j : Fin 3, (A j).IsHomogeneous r := fun j =>
        IsHomogeneous.sum _ _ _ fun k _ => by
          simpa using (isHomogeneous_C (Fin 3) (Ninv j k)).mul
            (a_M N.val (hA0hom k))
      have hAsyz : ∑ j : Fin 3, A j * pderiv j (defEq b) = 0 := by
        change ∑ j : Fin 3, A j * pderiv j (defEq (fun l => (N.val)ᵀ.mulVec (b0 l))) = 0
        rw [← a_Z]; have hcalc : (∑ j : Fin 3, A j * pderiv j (a_e N.val (defEq b0))) =
            ∑ u : Fin 3, ∑ v : Fin 3, (∑ x : Fin 3, C (N.val v x * Ninv x u)) *
              (a_e N.val (A0 u) * a_e N.val (pderiv v (defEq b0))) := by
          simp only [a_6, A, z_f3, map_mul]; ring
        rw [hcalc]
        have hd' : ∀ u v : Fin 3, ∑ x : Fin 3, C (N.val v x * Ninv x u) =
            (if v = u then (1 : a_i) else 0) := fun u v => by
          rw [← map_sum, ← Matrix.mul_apply, hNinv, Matrix.one_apply]; split_ifs <;> simp
        simp only [hd', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← map_mul, ← map_sum, hA0syz, map_zero]
      set W := X 0 * A 1 - X 1 * A 0; have hWhom : W.IsHomogeneous (r + 1) :=
        IsHomogeneous.sub (by simpa [add_comm] using (isHomogeneous_X (R := ℂ) (0 : Fin 3)).mul (hAhom 1))
          (by simpa [add_comm] using (isHomogeneous_X (R := ℂ) (1 : Fin 3)).mul (hAhom 0))
      have hW01 : eval ![0, 1, 0] W ≠ 0 := by
        have hevN : ∀ Q : a_i, eval ![0, 1, 0] (a_e N.val Q) = eval ![1, α, 0] Q := fun Q => by
          have hc : (MvPolynomial.aeval (![0, 1, 0] : a_h)).comp (a_e N.val) =
              MvPolynomial.aeval (![1, α, 0] : a_h) := by
            apply MvPolynomial.algHom_ext; intro k
            fin_cases k <;> simp [a_e, hNval, Nm, lineForm, z_f3]
          simpa using AlgHom.congr_fun hc Q
        have hWeq : eval ![0, 1, 0] W = -eval ![1, α, 0] (X 0 * A0 1 - X 1 * A0 0) := by
          simp only [W, A, Ninv, z_f3, map_sub, map_mul, map_add, eval_X, eval_C,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hevN]
          ring
        rw [hWeq]; exact neg_ne_zero.mpr hα
      have ha0_top : (a_p (A 0)).coeff r = -eval ![0, 1, 0] W := by rw [a_F (hAhom 0)]; simp [W]
      have ha0_top_ne : (a_p (A 0)).coeff r ≠ 0 := by rw [ha0_top]; exact neg_ne_zero.mpr hW01
      have hA2dvd : (X 2 : a_i) ∣ A 2 := by
        have ht := a_z hb hAsyz i0; have hl : lineForm (b i0) = X 2 := by
          simp [hbi, lineForm, z_f3]
        have hs : (∑ k : Fin 3, C (b i0 k) * A k) = A 2 := by simp [hbi, z_f3]
        rwa [hl, hs] at ht
      rcases hA2dvd with ⟨C1, hC1⟩
      have hC1hom : C1.IsHomogeneous (r - 1) := by have h2 := hC1 ▸ hAhom 2; exact a_G hr1 h2
      have hp0_ne : ∀ p ∈ a_b b hb i0, p.rep 0 ≠ 0 := by
        intro p hp h0; have hp2 : p.rep 2 = 0 := by
          simpa [hbi, dotProduct, z_f3] using (Finset.mem_filter.mp hp).2
        have hp1 : p.rep 1 ≠ 0 := fun h1 => p.rep_nonzero (by ext k; fin_cases k <;> assumption)
        have hsc : p.rep = p.rep 1 • ![0, 1, 0] := by ext k; fin_cases k <;> simp [h0, hp2]
        have hz := a_ab hb i0 hbi hAsyz hp; have hev : eval p.rep (a_a W) = eval p.rep W := by
          have hc : (MvPolynomial.aeval p.rep).comp a_a = MvPolynomial.aeval p.rep := by apply MvPolynomial.algHom_ext; intro k; fin_cases k <;> simp [a_a, hp2]
          simpa using AlgHom.congr_fun hc W
        rw [hev, hsc, a_H hWhom] at hz; exact hW01 ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hp1))
      let T : Finset ℂ := (a_b b hb i0).image fun p => p.rep 1 / p.rep 0
      have hTcard : T.card = r + 1 := by
        rw [Finset.card_image_of_injOn, hcard_b]; intro p₁ hp₁ p₂ hp₂ heq; have h10 := hp0_ne p₁ hp₁; have h20 := hp0_ne p₂ hp₂; have h12 : p₁.rep 2 = 0 := by
          simpa [hbi, dotProduct, z_f3] using (Finset.mem_filter.mp hp₁).2
        have h22 : p₂.rep 2 = 0 := by simpa [hbi, dotProduct, z_f3] using (Finset.mem_filter.mp hp₂).2
        rw [← p₁.mk_rep, ← p₂.mk_rep, Projectivization.mk_eq_mk_iff]; refine ⟨Units.mk0 (p₁.rep 0 / p₂.rep 0) (div_ne_zero h10 h20), ?_⟩
        ext k; fin_cases k
        · simp [div_mul_cancel₀ _ h20]
        · change (p₁.rep 0 / p₂.rep 0) * p₂.rep 1 = p₁.rep 1
          calc (p₁.rep 0 / p₂.rep 0) * p₂.rep 1 = (p₂.rep 1 / p₂.rep 0) * p₁.rep 0 := by ring
            _ = p₁.rep 1 := by rw [show p₂.rep 1 / p₂.rep 0 = p₁.rep 1 / p₁.rep 0 from heq.symm, div_mul_cancel₀ _ h10]
        · simp [h12, h22]
      set P : a_y := (a_p W).derivative + a_p (A 0) - a_p C1; have hPdeg : P.natDegree ≤ r := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · have hdW := a_B hWhom; have := Polynomial.natDegree_derivative_le (a_p W); omega
          · exact a_B (hAhom 0)
        · exact le_trans (a_B hC1hom) (by omega)
      have hProots : ∀ tk ∈ T, P.eval tk = 0 := by
        intro tk htk; rcases Finset.mem_image.mp htk with ⟨p, hp, rfl⟩; set tk := p.rep 1 / p.rep 0; have hp0 := hp0_ne p hp; have hp2 : p.rep 2 = 0 := by
          simpa [hbi, dotProduct, z_f3] using (Finset.mem_filter.mp hp).2
        have hm3 := hall3_b p hp; have hpi : b i0 ⬝ᵥ p.rep = 0 := (Finset.mem_filter.mp hp).2; have h2other : ((Finset.univ.erase i0).filter fun j => b j ⬝ᵥ p.rep = 0).card = 2 := by
          have : (Finset.univ.filter fun j => b j ⬝ᵥ p.rep = 0) =
              insert i0 ((Finset.univ.erase i0).filter fun j => b j ⬝ᵥ p.rep = 0) := by
            ext j; by_cases hj : j = i0 <;> simp [hj, hpi]
          have hc := congr_arg Finset.card this; rw [Finset.card_insert_of_notMem (by simp)] at hc; change mult b p = _ at hc; omega
        rcases Finset.card_eq_two.mp h2other with ⟨j₁, j₂, hj12, hpair⟩
        have hj1m : j₁ ∈ (Finset.univ.erase i0).filter fun j => b j ⬝ᵥ p.rep = 0 := by rw [hpair]; simp
        have hj2m : j₂ ∈ (Finset.univ.erase i0).filter fun j => b j ⬝ᵥ p.rep = 0 := by rw [hpair]; simp
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj1m hj2m; have hnorm : ∀ j : Fin d, j ≠ i0 → b j ⬝ᵥ p.rep = 0 →
            b j 1 ≠ 0 ∧ b j 0 = -tk * b j 1 := fun j hji hjp => by
          have h01 : b j 0 + tk * b j 1 = 0 := by
            have hsc : b j 0 * p.rep 0 + b j 1 * p.rep 1 = 0 := by simpa [dotProduct, z_f3, hp2] using hjp
            apply mul_left_cancel₀ hp0
            have htk : tk * b j 1 * p.rep 0 = b j 1 * p.rep 1 := by
              calc (p.rep 1 / p.rep 0) * b j 1 * p.rep 0 = b j 1 * ((p.rep 1 / p.rep 0) * p.rep 0) := by ring
                _ = b j 1 * p.rep 1 := by rw [div_mul_cancel₀ _ hp0]
            linear_combination hsc + htk
          have h1ne : b j 1 ≠ 0 := fun h10 => by
            have h00 : b j 0 = 0 := by simp [h10] at h01; exact h01
            exact hb.2.1 j i0 hji (b j 2) (by ext k; fin_cases k <;> simp [hbi, h00, h10])
          exact ⟨h1ne, by linear_combination h01⟩
        obtain ⟨h11, h10⟩ := hnorm j₁ hj1m.1 hj1m.2; obtain ⟨h21, h20⟩ := hnorm j₂ hj2m.1 hj2m.2
        let ν₁ := b j₁ 2 / b j₁ 1; let ν₂ := b j₂ 2 / b j₂ 1; have hνne : ν₁ ≠ ν₂ := fun hν => by
          apply hb.2.1 j₁ j₂ hj12 (b j₁ 1 / b j₂ 1); ext k; fin_cases k
          · change b j₁ 0 = b j₁ 1 / b j₂ 1 * b j₂ 0; rw [h10, h20]
            calc -tk * b j₁ 1 = -tk * ((b j₁ 1 / b j₂ 1) * b j₂ 1) := by rw [div_mul_cancel₀ _ h21]
              _ = b j₁ 1 / b j₂ 1 * (-tk * b j₂ 1) := by ring
          · simp [div_mul_cancel₀ _ h21]
          · change b j₁ 2 = (b j₁ 1 / b j₂ 1) * b j₂ 2; symm
            calc (b j₁ 1 / b j₂ 1) * b j₂ 2 = (b j₂ 2 / b j₂ 1) * b j₁ 1 := by ring
              _ = b j₁ 2 := by rw [show b j₂ 2 / b j₂ 1 = b j₁ 2 / b j₁ 1 from hν.symm, div_mul_cancel₀ _ h11]
        have hvan : ∀ (j : Fin d) (h1 : b j 1 ≠ 0), b j 0 = -tk * b j 1 →
            ∀ s : ℂ, eval ![1, tk - (b j 2 / b j 1) * s, s]
              (A 1 - C tk * A 0 + C (b j 2 / b j 1) * A 2) = 0 := fun j h1 h0 s => by
          have hdot : b j ⬝ᵥ (![1, tk - (b j 2 / b j 1) * s, s] : a_h) = 0 := by
            simp only [dotProduct, z_f3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0]; have hcanc : b j 1 * (b j 2 / b j 1 * s) = b j 2 * s := by
              calc b j 1 * (b j 2 / b j 1 * s) = (b j 2 / b j 1 * b j 1) * s := by ring
                _ = b j 2 * s := by rw [div_mul_cancel₀ _ h1]
            rw [mul_sub, hcanc]; ring
          have ht := (a_x (hb.1 j) _).mp (a_z hb hAsyz j) _ hdot; simp only [z_f3, h0, map_add, map_sub, map_mul, eval_C] at ht ⊢; apply mul_left_cancel₀ h1
          have : b j 1 * (b j 2 / b j 1) = b j 2 := mul_div_cancel₀ _ h1; linear_combination ht + this * eval ![1, tk - b j 2 / b j 1 * s, s] (A 2)
        have hderiv : (a_p W).derivative.eval tk =
            (a_p C1).eval tk - (a_p (A 0)).eval tk := by
          set F := A 1 - C tk * A 0; have hrel : ∀ ν : ℂ, (∀ s : ℂ, eval ![1, tk - ν * s, s] (F + C ν * A 2) = 0) →
              -ν * eval ![1, tk, 0] (pderiv 1 F) + eval ![1, tk, 0] (pderiv 2 F) +
                ν * eval ![1, tk, 0] C1 = 0 := fun ν hv => by
            let gp : a_y := aeval ![1, Polynomial.C tk - Polynomial.C ν * Polynomial.X, Polynomial.X] F
            let cp : a_y := aeval ![1, Polynomial.C tk - Polynomial.C ν * Polynomial.X, Polynomial.X] C1; have hz : gp + Polynomial.C ν * Polynomial.X * cp = 0 := by
              apply Polynomial.funext; intro s; have hc : (Polynomial.aeval s).comp
                  (MvPolynomial.aeval ![1, Polynomial.C tk - Polynomial.C ν * Polynomial.X, Polynomial.X]) =
                  MvPolynomial.aeval (![1, tk - ν * s, s] : a_h) := by
                apply MvPolynomial.algHom_ext; intro l; fin_cases l <;> simp
              have h1e : gp.eval s = eval ![1, tk - ν * s, s] F := by simpa [gp] using AlgHom.congr_fun hc F
              have h2e : cp.eval s = eval ![1, tk - ν * s, s] C1 := by simpa [cp] using AlgHom.congr_fun hc C1
              have hvs := hv s; rw [hC1] at hvs; simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val] at hvs; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                Polynomial.eval_X, Polynomial.eval_zero, h1e, h2e]
              linear_combination hvs
            have hd0 := congr_arg (fun q => q.derivative.eval 0) hz
            have hgd : ∀ Q : a_i, (aeval (![1, Polynomial.C tk - Polynomial.C ν * Polynomial.X, Polynomial.X] :
                  Fin 3 → a_y) Q).derivative.eval 0 =
                -ν * eval ![1, tk, 0] (pderiv 1 Q) + eval ![1, tk, 0] (pderiv 2 Q) := fun Q => by
              induction Q using MvPolynomial.induction_on with
              | C c => simp
              | add u v hu hv' => simp [map_add, hu, hv']; ring
              | mul_X u l hu =>
                have he0 : (aeval (![1, Polynomial.C tk - Polynomial.C ν * Polynomial.X, Polynomial.X] :
                    Fin 3 → a_y) u).eval 0 = eval ![1, tk, 0] u := by
                  have hc : (Polynomial.aeval (0 : ℂ)).comp
                      (MvPolynomial.aeval ![1, Polynomial.C tk - Polynomial.C ν * Polynomial.X, Polynomial.X]) =
                      MvPolynomial.aeval (![1, tk, 0] : a_h) := by
                    apply MvPolynomial.algHom_ext; intro l'; fin_cases l' <;> simp
                  simpa using AlgHom.congr_fun hc u
                fin_cases l <;>
                  (simp [map_mul, Polynomial.derivative_mul, hu, he0, pderiv_X]; try ring)
            have hc0 : cp.eval 0 = eval ![1, tk, 0] C1 := by
              have hc : (Polynomial.aeval (0 : ℂ)).comp
                  (MvPolynomial.aeval ![1, Polynomial.C tk - Polynomial.C ν * Polynomial.X, Polynomial.X]) =
                  MvPolynomial.aeval (![1, tk, 0] : a_h) := by
                apply MvPolynomial.algHom_ext; intro l'; fin_cases l' <;> simp
              simpa [cp] using AlgHom.congr_fun hc C1
            simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
              zero_mul, zero_add, Polynomial.derivative_X, mul_one, Polynomial.derivative_zero,
              Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              Polynomial.eval_zero, hc0] at hd0
            have hgF : gp.derivative.eval 0 = -ν * eval ![1, tk, 0] (pderiv 1 F) + eval ![1, tk, 0] (pderiv 2 F) := hgd F; rw [hgF] at hd0; linear_combination hd0
          have hpd : eval ![1, tk, 0] (pderiv 1 F) = eval ![1, tk, 0] C1 := mul_left_cancel₀ (sub_ne_zero.mpr hνne)
              (by linear_combination hrel ν₂ (hvan j₂ h21 h20) - hrel ν₁ (hvan j₁ h11 h10))
          have hdd : ∀ Q : a_i, (a_p Q).derivative.eval tk = eval ![1, tk, 0] (pderiv 1 Q) := fun Q => by
            induction Q using MvPolynomial.induction_on with
            | C c => simp [a_p]
            | add u v hu hv' => simp [map_add, hu, hv']
            | mul_X u l hu =>
              fin_cases l <;>
                simp [a_p, map_mul, Polynomial.derivative_mul, pderiv_X, ← a_J] at hu ⊢ <;>
                (simp [hu]; try ring)
          have hwe : a_p W = a_p (A 1) - Polynomial.X * a_p (A 0) := by simp [W, map_sub, map_mul]; simp [a_p]
          rw [hwe, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]; simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hdd, a_J]; simp only [F, map_sub, pderiv_C_mul, map_mul, eval_C] at hpd; change eval ![1, tk, 0] (pderiv 1 (A 1)) - (eval ![1, tk, 0] (A 0) + tk * eval ![1, tk, 0] (pderiv 1 (A 0))) =
            eval ![1, tk, 0] C1 - eval ![1, tk, 0] (A 0)
          linear_combination hpd
        simp only [P, Polynomial.eval_sub, Polynomial.eval_add, hderiv]; ring
      have hP0 : P = 0 := by
        by_contra hPne; have hsub : T ⊆ P.roots.toFinset := fun t ht =>
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr (hProots t ht))
        have := le_trans (Finset.card_le_card hsub)
          (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' P))
        omega
      have hcoeff := congr_arg (fun q => q.coeff r) hP0
      have hcC1 : (a_p C1).coeff r = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (a_B hC1hom) (by omega))
      have hcW : (a_p W).derivative.coeff r = ((r : ℂ) + 1) * eval ![0, 1, 0] W := by rw [Polynomial.coeff_derivative, a_F hWhom]; ring
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_zero, hcW,
        ha0_top, hcC1, sub_zero] at hcoeff
      have hr0 : (r : ℂ) * eval ![0, 1, 0] W = 0 := by linear_combination hcoeff
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hW01 hr0
theorem a_an (r k S nu2 : ℤ) (hr : 4 ≤ r) (hk : 2 ≤ k) (hnu : 0 ≤ nu2) (hA : 4 * (2 * r + 2 * k + 1) * (2 * k - 2) + 8 * nu2 ≤ 20 * S) (hB : (2 * r + 2 * k + 1) * (2 * k - r) ≤ 4 * S) : k ^ 2 < S := by
  by_cases hkr : k ≤ r
  · by_cases hk2 : k = 2
    · subst hk2; linarith
    · have hk3 : 3 ≤ k := by omega
      have h1 : 0 ≤ (r - k) * (k - 1) := mul_nonneg (by omega) (by omega); have h2 : 0 ≤ (3 * k - 9) * (k - 3) := mul_nonneg (by omega) (by omega); linarith [show 4 * (2 * r + 2 * k + 1) * (2 * k - 2) - 20 * k ^ 2 =
        16 * ((r - k) * (k - 1)) + 4 * ((3 * k - 9) * (k - 3)) + 48 * (k - 3) + 28 by ring]
  · have h1 : 0 ≤ r * (k - r - 1) := mul_nonneg (by omega) (by omega); linarith [show (2 * r + 2 * k + 1) * (2 * k - r) - 4 * k ^ 2 =
      2 * (r * (k - r - 1)) + 2 * k + r by ring]
theorem a_ao (r k S nu2 : ℤ) (hr : 4 ≤ r) (hk : 2 ≤ k) (hnu : 0 ≤ nu2) (hA : 4 * (2 * r + 2 * k) * (2 * k - 3) + 8 * nu2 ≤ 20 * S) (hB : (2 * r + 2 * k) * (2 * k - r - 1) ≤ 4 * S) : k * (k - 1) < S := by
  by_cases hkr : k ≤ r
  · by_cases hk2 : k = 2
    · subst hk2; linarith
    · have hk3 : 3 ≤ k := by omega
      have h1 : 0 ≤ (r - k) * (2 * k - 3) := mul_nonneg (by omega) (by omega); have h2 : 0 ≤ (k - 3) * (3 * k - 9) := mul_nonneg (by omega) (by omega); linarith [show 4 * (2 * r + 2 * k) * (2 * k - 3) - 20 * (k * (k - 1)) =
        8 * ((r - k) * (2 * k - 3)) + 4 * ((k - 3) * (3 * k - 9)) + 44 * (k - 3) + 24 by ring]
  · have h1 : 0 ≤ r * (k - r - 1) := mul_nonneg (by omega) (by omega); linarith [show (2 * r + 2 * k) * (2 * k - r - 1) - 4 * (k * (k - 1)) =
      2 * (r * (k - r - 1)) + 2 * k by ring]
theorem a_ap (hsaito : ∀ {d : ℕ}, 3 ≤ d → ∀ (b : Fin d → a_h), IsEssArr b → ∀ (r : ℕ), 1 ≤ r → r ≤ d - 2 → ∀ (A B : Fin 3 → a_i), (∀ i, (A i).IsHomogeneous r) → (∀ i, (B i).IsHomogeneous (d - 1 - r)) → (∑ i, A i * pderiv i (defEq b) = 0) → (∑ i, B i * pderiv i (defEq b) = 0) → (∃ c : ℂ, c ≠ 0 ∧ Matrix.det ![fun i : Fin 3 => (X i : a_i), A, B] = C c * defEq b) → totalTjurina b = (d - 1 : ℤ) ^ 2 - (r : ℤ) * ((d - 1 : ℤ) - (r : ℤ))) : ∀ {d : ℕ}, 6 ≤ d → ∀ {a : Fin d → a_h} (ha : IsEssArr a), (∃ p, 4 ≤ mult a p) → (∀ p, mult a p ≤ d - 2) → (if Odd d then (d / 2 - mdr a) ^ 2 else (d / 2 - mdr a) * (d / 2 - mdr a - 1)) < a_w a ha := by
  intro d hd
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a ha hex4 hle_d2; set S := a_f a ha; have hSpos : 1 ≤ a_w a ha := by
      rcases hex4 with ⟨p, hp4⟩; have hpS : p ∈ S := (a_d ha p).mpr (by omega); have hd4 : 1 ≤ a_g (mult a p) := le_trans (by simp [a_g] : 1 ≤ a_g 4) (a_t hp4); exact le_trans hd4 (Finset.single_le_sum (f := fun q => a_g (mult a q)) (fun _ _ => Nat.zero_le _) hpS)
    set r := mdr a; set m := d / 2; set k := m - r; have hr2 : 2 ≤ r := by
      have hr1 := a_j (by omega) ha; by_contra hlt2
      have h1 : r = 1 := by omega
      obtain ⟨p, hp⟩ := (a_ac (by omega) ha).mp h1; have := hle_d2 p; omega
    by_cases htriv : if Odd d then k = 0 else k ≤ 1
    · by_cases hodd : Odd d
      · simp only [if_pos hodd] at htriv ⊢; rw [htriv]; omega
      · simp only [if_neg hodd] at htriv ⊢; have : k * (k - 1) = 0 := by rcases (show k = 0 ∨ k = 1 by omega) with h0 | h0 <;> simp [h0]
        rw [this]; omega
    have hd7 : 7 ≤ d := by
      by_cases hodd : Odd d
      · simp only [if_pos hodd] at htriv; rcases hodd with ⟨u, rfl⟩; omega
      · simp only [if_neg hodd] at htriv; obtain ⟨u, rfl⟩ : Even d := Nat.not_odd_iff_even.mp hodd; omega
    by_cases hdrop : ∃ i : Fin d, HasJacSyzygy (fun j : Fin (d - 1) => a (a_m (by omega) i j)) (r - 1)
    · rcases hdrop with ⟨i, hsyz'⟩
      let a' : Fin (d - 1) → a_h := fun j => a (a_m (by omega) i j)
      have hmult_le : ∀ p, mult a' p ≤ mult a p := fun p => by
        let emb : Fin (d - 1) ↪ Fin d := ⟨fun j => a_m (by omega) i j, a_q (by omega) i⟩
        calc mult a' p
            = ((Finset.univ.filter fun j : Fin (d - 1) => a' j ⬝ᵥ p.rep = 0).map emb).card := by simp [mult]
          _ ≤ mult a p := Finset.card_le_card fun l hl => by
              rcases Finset.mem_map.mp hl with ⟨j, hj, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      have ha' : IsEssArr a' := ⟨fun j => ha.1 _,
        fun j₁ j₂ h12 => ha.2.1 _ _ (fun he => h12 (a_q (by omega) i he)),
        fun p => by have := le_trans (hmult_le p) (hle_d2 p); omega⟩
      have hr' : mdr a' ≤ r - 1 := mdr_le a' hsyz'; have hS_mono : a_w a' ha' ≤ a_w a ha := by
        have hsub : a_f a' ha' ⊆ a_f a ha := fun p hp =>
          (a_d ha p).mpr (le_trans ((a_d ha' p).mp hp) (hmult_le p))
        calc ∑ p ∈ a_f a' ha', a_g (mult a' p)
            ≤ ∑ p ∈ a_f a' ha', a_g (mult a p) := Finset.sum_le_sum fun p _ => a_t (hmult_le p)
          _ ≤ a_w a ha := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      have hnot3 : ∃ p, 4 ≤ mult a' p := by
        by_contra h3'; push Not at h3'
        have hge := a_S (by omega) ha' (fun p => Nat.le_of_lt_succ (h3' p))
        by_cases hodd : Odd d
        · simp only [if_pos hodd] at htriv; rcases hodd with ⟨u, rfl⟩; omega
        · simp only [if_neg hodd] at htriv; obtain ⟨u, rfl⟩ : Even d := Nat.not_odd_iff_even.mp hodd; omega
      by_cases hsub' : ∃ p, mult a' p = d - 2
      · rcases hsub' with ⟨p₀, hp₀⟩; have hm0 : d - 2 ≤ mult a p₀ := hp₀ ▸ hmult_le p₀; have hSge : a_g (d - 2) ≤ a_w a ha := le_trans (a_t hm0)
            (Finset.single_le_sum (f := fun q => a_g (mult a q)) (fun _ _ => Nat.zero_le _)
              ((a_d ha p₀).mpr (by omega)))
        by_cases hodd : Odd d
        · simp only [if_pos hodd] at htriv ⊢; rcases hodd with ⟨u, rfl⟩
          have hm_eq : m = u := by omega
          have hk_le : k ≤ u - 2 := by omega
          have hd_eq : a_g (2 * u + 1 - 2) = (u - 1) * (u - 2) := by
            unfold a_g
            rw [show (2 * u + 1 - 2 - 1) / 2 = u - 1 by omega, show (2 * u + 1 - 2 - 2) / 2 = u - 2 by omega]
          have hsq : k ^ 2 ≤ (u - 2) ^ 2 := Nat.pow_le_pow_left hk_le 2; have hlt' : (u - 2) ^ 2 < (u - 1) * (u - 2) := by
            have hu3 : 3 ≤ u := by omega
            zify [hu3, (by omega : 2 ≤ u), (by omega : 1 ≤ u)]; nlinarith
          omega
        · simp only [if_neg hodd] at htriv ⊢; obtain ⟨u, rfl⟩ : Even d := Nat.not_odd_iff_even.mp hodd; have hm_eq : m = u := by omega
          have hk_le : k ≤ u - 2 := by omega
          have hd_eq : a_g (u + u - 2) = (u - 2) * (u - 2) := by
            unfold a_g
            rw [show (u + u - 2 - 1) / 2 = u - 2 by omega, show (u + u - 2 - 2) / 2 = u - 2 by omega]
          have hpr : k * (k - 1) ≤ (u - 2) * (u - 3) := Nat.mul_le_mul hk_le (by omega); have hlt' : (u - 2) * (u - 3) < (u - 2) * (u - 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega); omega
      · push Not at hsub'
        have hle' : ∀ p, mult a' p ≤ d - 1 - 2 := fun p => by
          have h1 := ha'.2.2 p; have h2 := hsub' p; omega
        have hih := ih (d - 1) (by omega) (by omega) ha' hnot3 hle'; by_cases hodd : Odd d
        · simp only [if_pos hodd] at htriv ⊢; have hno' : ¬ Odd (d - 1) := by rcases hodd with ⟨u, rfl⟩; simp
          simp only [if_neg hno'] at hih; have hdm : (d - 1) / 2 = m := by rcases hodd with ⟨u, rfl⟩; omega
          set k' := (d - 1) / 2 - mdr a'; have hkk : k + 1 ≤ k' := by omega
          have h1 : k ^ 2 < k' * (k' - 1) := by
            have : (k + 1) * k ≤ k' * (k' - 1) := Nat.mul_le_mul hkk (by omega); nlinarith [show 1 ≤ k by omega]
          omega
        · simp only [if_neg hodd] at htriv ⊢; obtain ⟨u, heu⟩ : Even d := Nat.not_odd_iff_even.mp hodd; have hodd' : Odd (d - 1) := ⟨u - 1, by omega⟩
          simp only [if_pos hodd'] at hih; set k' := (d - 1) / 2 - mdr a'; have hkk : k ≤ k' := by omega
          have h1 : k * (k - 1) < k' ^ 2 := by
            have : k ^ 2 ≤ k' ^ 2 := Nat.pow_le_pow_left hkk 2; have hk2 : 2 ≤ k := by omega
            have hlt2 : k * (k - 1) < k ^ 2 := by
              calc k * (k - 1) < k * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
                _ = k ^ 2 := (sq k).symm
            omega
          omega
    · push Not at hdrop
      have htang : ∀ i : Fin d, (a_b a ha i).card ≤ r + 1 := fun i =>
        (a_P (by omega) ha i).resolve_right (hdrop i)
      have hsum_mult : ∑ p ∈ S, mult a p ≤ d * (r + 1) := by
        rw [← a_ad ha]
        calc ∑ i : Fin d, (a_b a ha i).card ≤ ∑ _i : Fin d, (r + 1) := Finset.sum_le_sum fun i _ => htang i
          _ = d * (r + 1) := by simp
      have hSne : S.Nonempty := by rcases hex4 with ⟨p, hp⟩; exact ⟨p, (a_d ha p).mpr (by omega)⟩
      obtain ⟨p₀, hp₀S, hp₀max⟩ := S.exists_max_image (mult a) hSne; set m₀ := mult a p₀; have hm₀4 : 4 ≤ m₀ := by
        rcases hex4 with ⟨p, hp⟩; exact le_trans hp (hp₀max p ((a_d ha p).mpr (by omega)))
      have hm₀_all : ∀ p, mult a p ≤ m₀ := fun p => by
        by_cases hp2 : 2 ≤ mult a p
        · exact hp₀max p ((a_d ha p).mpr hp2)
        · omega
      have hm₀_d2 : m₀ ≤ d - 2 := hle_d2 p₀; rcases a_9 (by omega) ha p₀ hm₀4 hm₀_d2 (hsaito (by omega)) with
        hcaseA | ⟨hfree_r, hfree_tau⟩ | ⟨hcaseA'_lo, _⟩
      · have hSge : a_g m₀ ≤ a_w a ha :=
          Finset.single_le_sum (f := fun q => a_g (mult a q)) (fun _ _ => Nat.zero_le _) hp₀S
        by_cases hodd : Odd d
        · simp only [if_pos hodd] at htriv ⊢; rcases hodd with ⟨u, rfl⟩
          have h1 : k + 1 ≤ (m₀ - 1) / 2 := by omega
          have h2 : k ≤ (m₀ - 2) / 2 := by omega
          have h3 : (k + 1) * k ≤ a_g m₀ := Nat.mul_le_mul h1 h2; nlinarith [show 1 ≤ k by omega]
        · simp only [if_neg hodd] at htriv ⊢; obtain ⟨u, rfl⟩ : Even d := Nat.not_odd_iff_even.mp hodd; have h1 : k ≤ (m₀ - 1) / 2 := by omega
          have h2 : k ≤ (m₀ - 2) / 2 := by omega
          have h3 : k * k ≤ a_g m₀ := Nat.mul_le_mul h1 h2; have hlt2 : k * (k - 1) < k * k := Nat.mul_lt_mul_of_pos_left (by omega) (by omega); omega
      · have hr3 : 3 ≤ r := by omega
        have hwid := a_ag (by omega) ha; by_cases hodd : Odd d
        · simp only [if_pos hodd] at htriv hwid ⊢; rcases hodd with ⟨u, heu⟩
          have hmu : m = u := by omega
          have huk : u = r + k := by omega
          have htau_eq : totalTjurina a =
              3 * (u : ℤ) ^ 2 + (k : ℤ) ^ 2 := by
            have hdz : (d : ℤ) = 2 * (u : ℤ) + 1 := by omega
            have hrz : (mdr a : ℤ) = (r : ℤ) := rfl; have huz : (u : ℤ) = (r : ℤ) + (k : ℤ) := by omega
            rw [hfree_tau, hdz, hrz, huz]; ring
          have hdiff : 4 * ((a_w a ha : ℤ) - (k : ℤ) ^ 2) =
              ((r : ℤ) - 2) * ((r : ℤ) + 2 * (k : ℤ) - 2) - 4 +
                (evenPoints a : ℤ) := by
            have hw : ((d : ℤ) - 1) * ((d : ℤ) - 3) - totalTjurina a +
                (evenPoints a : ℤ) -
                4 * (3 * (m : ℤ) ^ 2 - totalTjurina a) =
                4 * (a_w a ha : ℤ) := hwid
            have hdz : (d : ℤ) = 2 * (u : ℤ) + 1 := by omega
            have hmz : (m : ℤ) = (u : ℤ) := by omega
            have huz : (u : ℤ) = (r : ℤ) + (k : ℤ) := by omega
            rw [htau_eq, hdz, hmz, huz] at hw; linarith
          suffices hpos4 : 0 < 4 * ((a_w a ha : ℤ) - (k : ℤ) ^ 2) by
            have : (k : ℤ) ^ 2 < (a_w a ha : ℤ) := by linarith
            exact_mod_cast this
          rw [hdiff]; by_cases hrk : r = 3 ∧ k = 1
          · rcases hrk with ⟨hr3', hk1'⟩
            have hm04 : m₀ = 4 := by omega
            have hd9 : d = 9 := by omega
            suffices hev2 : 2 ≤ evenPoints a by
              have : (2 : ℤ) ≤ (evenPoints a : ℤ) := by exact_mod_cast hev2
              rw [hr3', hk1']; push_cast; linarith
            rw [a_3 ha]; by_cases hex_other4 : ∃ q ∈ S, q ≠ p₀ ∧ mult a q = 4
            · rcases hex_other4 with ⟨q, hqS, hqp, hq4⟩; classical
              have hsub : ({p₀, q} : Finset (a_r)) ⊆ S.filter fun p => Even (mult a p) := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨hp₀S, by change Even m₀; rw [hm04]; exact ⟨2, rfl⟩⟩
                · exact Finset.mem_filter.mpr ⟨hqS, by rw [hq4]; exact ⟨2, rfl⟩⟩
              linarith [Finset.card_le_card hsub, Finset.card_pair hqp.symm]
            · push Not at hex_other4
              have hrest : ∀ q ∈ S, q ≠ p₀ → mult a q ≤ 3 := fun q hqS hqp => by
                have h1 := hm₀_all q; have h2 := hex_other4 q hqS hqp; omega
              have hnu2 := a_X (by omega) ⟨u, heu⟩ ha hp₀S hm04 hrest; have hsub : (S.filter fun p => mult a p = 2) ⊆
                  (S.filter fun p => Even (mult a p)) := fun p hp => by
                simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, by rw [hp.2]; exact ⟨1, rfl⟩⟩
              linarith [Finset.card_le_card hsub]
          · have hk1 : 1 ≤ k := by omega
            have hge5 : 5 ≤ (r - 2) * (r + 2 * k - 2) := by
              by_cases hr4 : 4 ≤ r
              · have : 2 * 4 ≤ (r - 2) * (r + 2 * k - 2) := Nat.mul_le_mul (by omega) (by omega); omega
              · have hr3' : r = 3 := by omega
                have hk2 : 2 ≤ k := by omega
                rw [hr3']; omega
            have hge5z : (5 : ℤ) ≤ ((r : ℤ) - 2) * ((r : ℤ) + 2 * (k : ℤ) - 2) := by zify [(by omega : 2 ≤ r), (by omega : 2 ≤ r + 2 * k)] at hge5; linarith
            linarith [Nat.cast_nonneg (α := ℤ) (evenPoints a)]
        · simp only [if_neg hodd] at htriv hwid ⊢; obtain ⟨u, heu⟩ : Even d := Nat.not_odd_iff_even.mp hodd; have hmu : m = u := by omega
          have huk : u = r + k := by omega
          have hk2 : 2 ≤ k := by omega
          have htau_eq : totalTjurina a =
              3 * (u : ℤ) ^ 2 - 3 * (u : ℤ) + 1 + (k : ℤ) * ((k : ℤ) - 1) := by
            have hdz : (d : ℤ) = 2 * (u : ℤ) := by omega
            have hrz : (mdr a : ℤ) = (r : ℤ) := rfl; have huz : (u : ℤ) = (r : ℤ) + (k : ℤ) := by omega
            rw [hfree_tau, hdz, hrz, huz]; ring
          have hdiff : 4 * ((a_w a ha : ℤ) - (k : ℤ) * ((k : ℤ) - 1)) =
              ((r : ℤ) - 2) * ((r : ℤ) + 2 * (k : ℤ) - 3) - 3 +
                (evenPoints a : ℤ) := by
            have hdz : (d : ℤ) = 2 * (u : ℤ) := by omega
            have hmz : (m : ℤ) = (u : ℤ) := by omega
            have huz : (u : ℤ) = (r : ℤ) + (k : ℤ) := by omega
            have hw : ((d : ℤ) - 2) ^ 2 - totalTjurina a +
                (evenPoints a : ℤ) -
                4 * (3 * (m : ℤ) ^ 2 - 3 * (m : ℤ) + 1 - totalTjurina a) =
                4 * (a_w a ha : ℤ) := hwid
            rw [htau_eq, hdz, hmz, huz] at hw; linarith
          have hge4 : (4 : ℤ) ≤ ((r : ℤ) - 2) * ((r : ℤ) + 2 * (k : ℤ) - 3) := by
            have h1 : (1 : ℤ) ≤ (r : ℤ) - 2 := by omega
            have h2 : (4 : ℤ) ≤ (r : ℤ) + 2 * (k : ℤ) - 3 := by omega
            exact le_trans (by norm_num : (4 : ℤ) ≤ 1 * 4) (mul_le_mul h1 h2 (by norm_num) (by omega))
          have hpos4 : 0 < 4 * ((a_w a ha : ℤ) - (k : ℤ) * ((k : ℤ) - 1)) := by rw [hdiff]; linarith [Nat.cast_nonneg (α := ℤ) (evenPoints a)]
          have hk1z : ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          have : ((k * (k - 1) : ℕ) : ℤ) < (a_w a ha : ℤ) := by linarith
          exact_mod_cast this
      · have hr4 : 4 ≤ r := le_trans hm₀4 hcaseA'_lo
        set nu2 := (S.filter fun p => mult a p = 2).card
        have hsum_j3 : ((d : ℤ) * ((d : ℤ) - 3 - 2 * (r : ℤ))) ≤
            ∑ p ∈ S, (mult a p : ℤ) *
              ((mult a p : ℤ) - 3) := by
          have hpz : (∑ p ∈ S, (mult a p : ℤ) *
              ((mult a p : ℤ) - 1)) = (d : ℤ) * ((d : ℤ) - 1) := by
            have hp := congr_arg (Nat.cast (R := ℤ)) (a_L ha); rw [Nat.cast_sum] at hp; have h1 : ∀ p ∈ S, ((mult a p * (mult a p - 1) : ℕ) : ℤ) =
                  (mult a p : ℤ) * ((mult a p : ℤ) - 1) := by
              intro p hp'; have := (a_d ha p).mp hp'; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ _), Nat.cast_one]
            rw [Finset.sum_congr rfl h1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hp; exact hp
          have hmz : (∑ p ∈ S, (mult a p : ℤ)) ≤
              (d : ℤ) * ((r : ℤ) + 1) := by exact_mod_cast hsum_mult
          have hsplit : (∑ p ∈ S, (mult a p : ℤ) *
              ((mult a p : ℤ) - 3)) =
              (∑ p ∈ S, (mult a p : ℤ) *
                ((mult a p : ℤ) - 1)) -
              2 * ∑ p ∈ S, (mult a p : ℤ) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => by ring
          rw [hsplit, hpz]; linarith
        have hineqA : 4 * (d : ℤ) * ((d : ℤ) - 3 - 2 * (r : ℤ)) + 8 * (nu2 : ℤ) ≤
            20 * (a_w a ha : ℤ) := by
          have hterm : ∀ p ∈ S, 4 * ((mult a p : ℤ) *
                ((mult a p : ℤ) - 3)) +
              (if mult a p = 2 then (8 : ℤ) else 0) ≤
              20 * (a_g (mult a p) : ℤ) := by
            intro p hp; set j := mult a p; have hj2 : 2 ≤ j := (a_d ha p).mp hp; by_cases hj2' : j = 2
            · simp [hj2', a_g]
            · by_cases hj3' : j = 3
              · simp [hj3', a_g]
              · have hj4 : 4 ≤ j := by omega
                rw [if_neg hj2', add_zero]; have hb := a_ak hj4
                zify [(by omega : 3 ≤ j)] at hb; linarith
          have hsum := Finset.sum_le_sum hterm; simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const] at hsum; have hnu2_eq : (S.filter fun p => mult a p = 2).card • (8 : ℤ) =
              8 * (nu2 : ℤ) := by simp [nu2, mul_comm]
          have hSdef : (∑ p ∈ S, (a_g (mult a p) : ℤ)) = (a_w a ha : ℤ) := by unfold a_w; rw [Nat.cast_sum]
          simp only [nsmul_eq_mul, mul_zero, add_zero] at hsum; rw [show ((S.filter fun p => mult a p = 2).card : ℤ) * 8 = 8 * (nu2 : ℤ) by
            change (nu2 : ℤ) * 8 = 8 * (nu2 : ℤ); ring, hSdef] at hsum
          linarith
        have hineqB : (d : ℤ) * ((d : ℤ) - 1 - 3 * (r : ℤ)) ≤ 4 * (a_w a ha : ℤ) := by
          have hdbe : (d : ℤ) ≤ (S.card : ℤ) := by exact_mod_cast a_as (by omega) ha
          have hpz : (∑ p ∈ S, (mult a p : ℤ) *
              ((mult a p : ℤ) - 1)) = (d : ℤ) * ((d : ℤ) - 1) := by
            have hp := congr_arg (Nat.cast (R := ℤ)) (a_L ha); rw [Nat.cast_sum] at hp; have h1 : ∀ p ∈ S, ((mult a p * (mult a p - 1) : ℕ) : ℤ) =
                  (mult a p : ℤ) * ((mult a p : ℤ) - 1) := by
              intro p hp'; have := (a_d ha p).mp hp'; rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ _), Nat.cast_one]
            rw [Finset.sum_congr rfl h1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hp; exact hp
          have hmz : (∑ p ∈ S, (mult a p : ℤ)) ≤
              (d : ℤ) * ((r : ℤ) + 1) := by exact_mod_cast hsum_mult
          have h4s : (∑ p ∈ S, ((mult a p : ℤ) *
              ((mult a p : ℤ) - 1) -
              3 * (mult a p : ℤ) + 3)) ≤ 4 * (a_w a ha : ℤ) := by
            rw [a_w, Nat.cast_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
            have hfd := a_4 ((a_d ha p).mp hp); have hnn : (0 : ℤ) ≤ if Even (mult a p) then 1 else 0 := by
              by_cases he : Even (mult a p)
              · rw [if_pos he]; norm_num
              · rw [if_neg he]
            linarith
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul, hpz] at h4s
          linarith
        by_cases hodd : Odd d
        · simp only [if_pos hodd] at htriv ⊢; rcases hodd with ⟨u, heu⟩
          have hd_rk : (d : ℤ) = 2 * (r : ℤ) + 2 * (k : ℤ) + 1 := by omega
          have hr4z : (4 : ℤ) ≤ r := by exact_mod_cast hr4
          by_cases hk1 : k = 1
          · -- k = 1: need 1 < a_w a ha; if a_w a ha = 1 then unique 4-fold pt, nu2 ≤ 2 vs nu2 ≥ 4!
            rw [hk1, one_pow]; by_contra hle1
            have hS1 : a_w a ha = 1 := by omega
            have hm04 : m₀ = 4 := by
              by_contra hne4; have h5 : 5 ≤ m₀ := by omega
              have h2d : 2 ≤ a_g m₀ := le_trans (by simp [a_g] : 2 ≤ a_g 5) (a_t h5); have hleS : a_g m₀ ≤ a_w a ha := Finset.single_le_sum (f := fun p => a_g (mult a p))
                  (fun _ _ => Nat.zero_le _) hp₀S
              omega
            have hrest : ∀ q ∈ S, q ≠ p₀ → mult a q ≤ 3 := by
              intro q hqS hqp; by_contra h4'; push Not at h4'
              classical
              have hsub : ({p₀, q} : Finset (a_r)) ⊆ S := by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
              have h2 : 2 ≤ a_w a ha := by
                calc 2 = a_g 4 + a_g 4 := by simp [a_g]
                  _ ≤ a_g m₀ + a_g (mult a q) := Nat.add_le_add (a_t (by omega)) (a_t h4')
                  _ = ∑ x ∈ ({p₀, q} : Finset (a_r)), a_g (mult a x) :=
                      (Finset.sum_pair (f := fun x => a_g (mult a x)) hqp.symm).symm
                  _ ≤ a_w a ha := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
              omega
            have hnu2_ge : 4 ≤ nu2 := a_X (by omega) ⟨u, heu⟩ ha hp₀S hm04 hrest; classical
            have hexact : (∑ p ∈ S, (mult a p : ℤ) *
                ((mult a p : ℤ) - 3)) = 4 - 2 * (nu2 : ℤ) := by
              rw [← Finset.add_sum_erase _ _ hp₀S]; have hp0_val : (m₀ : ℤ) * ((m₀ : ℤ) - 3) = 4 := by rw [hm04]; norm_num
              have hterm : ∀ q ∈ S.erase p₀, (mult a q : ℤ) * ((mult a q : ℤ) - 3) =
                  if mult a q = 2 then -2 else 0 := by
                intro q hq; have h2 := (a_d ha q).mp (Finset.mem_erase.mp hq).2; have h3 := hrest q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1; have : mult a q = 2 ∨ mult a q = 3 := by omega
                rcases this with h' | h' <;> simp [h']
              rw [hp0_val, Finset.sum_congr rfl hterm]; have hfilt : ((S.erase p₀).filter fun q => mult a q = 2) =
                  S.filter fun q => mult a q = 2 := by
                ext q; simp only [Finset.mem_filter, Finset.mem_erase]; refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun he => by have h2p := h.2; rw [he] at h2p; change m₀ = 2 at h2p; omega, h.1⟩, h.2⟩⟩
              simp [Finset.sum_ite, hfilt, nu2]; ring
            have hd0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) - 3 - 2 * (r : ℤ)) := by rw [hd_rk, hk1]; push_cast; linarith
            have hnu2z : (4 : ℤ) ≤ nu2 := by exact_mod_cast hnu2_ge
            linarith
          · exact_mod_cast a_an r k (a_w a ha) nu2 hr4z (by omega) (Nat.cast_nonneg _)
              (by rw [hd_rk] at hineqA; linarith) (by rw [hd_rk] at hineqB; linarith)
        · simp only [if_neg hodd] at htriv ⊢; obtain ⟨u, heu⟩ : Even d := Nat.not_odd_iff_even.mp hodd; have hk2 : 2 ≤ k := by omega
          have hd_rk : (d : ℤ) = 2 * (r : ℤ) + 2 * (k : ℤ) := by omega
          have hltz : (k : ℤ) * ((k : ℤ) - 1) < (a_w a ha : ℤ) :=
            a_ao r k (a_w a ha) nu2 (by omega) (by omega) (Nat.cast_nonneg _)
              (by rw [hd_rk] at hineqA; linarith) (by rw [hd_rk] at hineqB; linarith)
          have hkc : ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          exact_mod_cast (hkc.symm ▸ hltz)
theorem dimca_sticlaru_conjecture_1_4_of_slices
    (hSlice2 : ∀ {d : ℕ}, 3 ≤ d → ∀ (a : Fin d → (Fin 3 → ℂ)), IsEssArr a →
      ∃ tau : ℕ, (tau : ℤ) = totalTjurina a ∧
        ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
          Module.finrank ℂ
            (gradedPiece
              (saturatedJacobianIdeal a) k) + tau =
            Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ k))
    (hSlice3a : ∀ {d : ℕ}, 3 ≤ d → ∀ (a : Fin d → (Fin 3 → ℂ)), IsEssArr a →
      ∀ (tau : ℕ), (∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
          Module.finrank ℂ
            (gradedPiece
              (saturatedJacobianIdeal a) k) + tau =
            Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ k)) →
        (if Odd d then 3 * (d / 2) ^ 2 + (d / 2 - mdr a) ^ 2
         else 3 * (d / 2) ^ 2 - 3 * (d / 2) + 1 + (d / 2 - mdr a) * (d / 2 - mdr a - 1)) =
          freenessDefect a + tau)
    (hSlice3b : ∀ {d : ℕ}, 3 ≤ d → ∀ (a : Fin d → (Fin 3 → ℂ)), IsEssArr a →
      ∀ (tau : ℕ), (∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
          Module.finrank ℂ
            (gradedPiece
              (saturatedJacobianIdeal a) k) + tau =
            Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ k)) →
      ∀ (r : ℕ), 1 ≤ r → r ≤ d - 2 →
      ∀ (A B : Fin 3 → z_R3), (∀ i, (A i).IsHomogeneous r) →
        (∀ i, (B i).IsHomogeneous (d - 1 - r)) →
        (∑ i : Fin 3, A i * pderiv i (defEq a) = 0) →
        (∑ i : Fin 3, B i * pderiv i (defEq a) = 0) →
        (∃ c : ℂ, c ≠ 0 ∧
          Matrix.det ![fun i : Fin 3 => (X i : z_R3), A, B] =
            C c * defEq a) →
        tau = (d - 1) ^ 2 - r * (d - 1 - r))
    (hSlice4a : ∀ {d : ℕ}, 4 ≤ d → Even d → ∀ (a : Fin d → (Fin 3 → ℂ)), IsEssArr a →
      (∃ p, mult a p = d - 1) →
      dimH1Neg a = 0)
    (hSlice4b : ∀ {d : ℕ}, 4 ≤ d → Even d → ∀ (a : Fin d → (Fin 3 → ℂ)), IsEssArr a →
      (∀ p, mult a p ≤ 3) →
      dimH1Neg a = 0) :
    ∀ (d : ℕ), 3 ≤ d → ∀ (a : Fin d → (Fin 3 → ℂ)), (∀ i, a i ≠ 0) →
      (∀ i j, i ≠ j → ∀ c : ℂ, a i ≠ c • a j) →
      (∀ p : z_P2, mult a p < d) →
      ((freenessDefect a : ℚ) = waltherBound a ↔
        (∃ p : z_P2, mult a p = d - 1) ∨
          (∀ p : z_P2, mult a p ≤ 3)) := by
  intro d hd a ha1 ha2 ha3; have ha : IsEssArr a := ⟨ha1, ha2, ha3⟩; obtain ⟨tau, htau_eq, htau⟩ := hSlice2 hd a ha; have hnu := hSlice3a hd a ha tau htau; have hwid := a_ag hd ha; have hdiff4 : 4 * (waltherBound a -
      (freenessDefect a : ℚ)) =
      (if Even d then 2 * (dimH1Neg a : ℚ) else 0) +
      4 * ((a_w a ha : ℚ) -
        ((if Odd d then (d / 2 - mdr a) ^ 2
          else (d / 2 - mdr a) * (d / 2 - mdr a - 1) : ℕ) : ℚ)) := by
    unfold waltherBound
    by_cases hev : Even d
    · have hno : ¬ Odd d := Nat.not_odd_iff_even.mpr hev; simp only [if_pos hev, if_neg hno] at hnu hwid ⊢; have hm2 : 3 * (d / 2) ≤ 3 * (d / 2) ^ 2 := by
        rcases hev with ⟨u, rfl⟩
        have hu2 : 2 ≤ u := by omega
        have : (u + u) / 2 = u := by omega
        rw [this]; nlinarith
      have hnuz : (3 : ℤ) * ((d / 2 : ℕ) : ℤ) ^ 2 - 3 * ((d / 2 : ℕ) : ℤ) + 1 +
          (((d / 2 - mdr a) * (d / 2 - mdr a - 1) : ℕ) : ℤ) =
          (freenessDefect a : ℤ) + totalTjurina a := by
        rw [← htau_eq]; have hnu' := congr_arg (Nat.cast (R := ℤ)) hnu; simp only [Nat.cast_add, Nat.cast_sub hm2, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hnu'; exact hnu'
      have hwidq := congr_arg (Int.cast (R := ℚ)) hwid; have hnuq := congr_arg (Int.cast (R := ℚ)) hnuz; simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        Int.cast_ofNat, Int.cast_one] at hwidq hnuq
      have hdq : (((d - 2 : ℕ) : ℚ) ^ 2) = ((d : ℚ) - 2) ^ 2 := by rw [Nat.cast_sub (by omega : 2 ≤ d)]; simp
      linarith
    · have hodd : Odd d := Nat.not_even_iff_odd.mp hev; simp only [if_neg hev, if_pos hodd] at hnu hwid ⊢; have hnuz : (3 : ℤ) * ((d / 2 : ℕ) : ℤ) ^ 2 + (((d / 2 - mdr a) ^ 2 : ℕ) : ℤ) =
          (freenessDefect a : ℤ) + totalTjurina a := by
        rw [← htau_eq]; have hnu' := congr_arg (Nat.cast (R := ℤ)) hnu; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnu'; exact hnu'
      have hwidq := congr_arg (Int.cast (R := ℚ)) hwid; have hnuq := congr_arg (Int.cast (R := ℚ)) hnuz; simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        Int.cast_ofNat, Int.cast_one] at hwidq hnuq
      have hdq : (((d - 1 : ℕ) : ℚ) * ((d - 3 : ℕ) : ℚ)) = ((d : ℚ) - 1) * ((d : ℚ) - 3) := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : 3 ≤ d)]; simp
      linarith
  have hsaito : ∀ {d' : ℕ}, 3 ≤ d' → ∀ (b : Fin d' → a_h), IsEssArr b →
      ∀ (r : ℕ), 1 ≤ r → r ≤ d' - 2 →
      ∀ (A B : Fin 3 → a_i), (∀ i, (A i).IsHomogeneous r) →
        (∀ i, (B i).IsHomogeneous (d' - 1 - r)) →
        (∑ i, A i * pderiv i (defEq b) = 0) →
        (∑ i, B i * pderiv i (defEq b) = 0) →
        (∃ c : ℂ, c ≠ 0 ∧
          Matrix.det ![fun i : Fin 3 => (X i : a_i), A, B] =
            C c * defEq b) →
        totalTjurina b =
          (d' - 1 : ℤ) ^ 2 - (r : ℤ) * ((d' - 1 : ℤ) - (r : ℤ)) := by
    intro d' hd' b hb r hr hrd A B hAh hBh hAs hBs hdet; obtain ⟨tb, htb_eq, htb⟩ := hSlice2 hd' b hb; have htb_val := hSlice3b hd' b hb tb htb r hr hrd A B hAh hBh hAs hBs hdet; rw [← htb_eq, htb_val]; have hle1 : r * (d' - 1 - r) ≤ (d' - 1) ^ 2 := by
      calc r * (d' - 1 - r) ≤ (d' - 1) * (d' - 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = (d' - 1) ^ 2 := (sq _).symm
    rw [Nat.cast_sub hle1, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub (by omega : r ≤ d' - 1),
      Nat.cast_sub (by omega : 1 ≤ d'), Nat.cast_one]
  constructor
  · intro heq; by_contra hneither; push Not at hneither
    rcases hneither with ⟨hnsub, ⟨p, hp4⟩⟩
    have hle_d2 : ∀ q, mult a q ≤ d - 2 := fun q => by
      have h1 := ha3 q; have h2 := hnsub q; omega
    have hd6 : 6 ≤ d := by have := hle_d2 p; omega
    have hgap := a_ap hsaito hd6 ha ⟨p, hp4⟩ hle_d2; have hgapq : (((if Odd d then (d / 2 - mdr a) ^ 2
        else (d / 2 - mdr a) * (d / 2 - mdr a - 1)) : ℕ) : ℚ) < (a_w a ha : ℚ) := by
      exact_mod_cast hgap
    have hh1 : (0 : ℚ) ≤ (if Even d then 2 * (dimH1Neg a : ℚ) else 0) := by split_ifs; exacts [mul_nonneg (by norm_num) (Nat.cast_nonneg _), le_rfl]
    rw [heq, sub_self] at hdiff4; linarith
  · intro hrhs
    suffices h0 : 4 * (waltherBound a -
        (freenessDefect a : ℚ)) = 0 by linarith
    rw [hdiff4]; rcases hrhs with ⟨p₀, hp₀⟩ | h3
    · by_cases hd3 : d = 3
      · -- d = 3 is covered by mult ≤ 3!
        subst hd3; have hS0 : a_w a ha = 0 := Finset.sum_eq_zero fun p _ => by
          have := ha3 p; have hm : mult a p ≤ 2 := by omega
          have h2 : a_g (mult a p) ≤ a_g 2 := a_t hm; exact Nat.eq_zero_of_le_zero h2
        have hr1 : 1 ≤ mdr a := a_j (by omega) ha; have hnev : ¬ Even 3 := by rintro ⟨u, hu⟩; omega
        have hodd : Odd 3 := ⟨1, rfl⟩; have hkz : 3 / 2 - mdr a = 0 := by omega
        simp [if_neg hnev, hS0, hkz]
      · have hd4 : 4 ≤ d := by omega
        have hr1 : mdr a = 1 := (a_ac hd4 ha).mpr ⟨p₀, hp₀⟩; have hS : a_w a ha = a_g (d - 1) := a_al hd4 ha hp₀; have hh1 : (if Even d then 2 * (dimH1Neg a : ℚ) else 0) = 0 := by
          split_ifs with hev
          · simp [hSlice4a hd4 hev a ha ⟨p₀, hp₀⟩]
          · rfl
        have hmatch : a_g (d - 1) =
            (if Odd d then (d / 2 - 1) ^ 2 else (d / 2 - 1) * (d / 2 - 1 - 1)) := by
          unfold a_g
          by_cases hodd : Odd d
          · rw [if_pos hodd]; rcases hodd with ⟨u, rfl⟩
            rw [show (2 * u + 1 - 1 - 1) / 2 = u - 1 by omega, show (2 * u + 1 - 1 - 2) / 2 = u - 1 by omega,
                show (2 * u + 1) / 2 = u by omega, sq]
          · rw [if_neg hodd]; obtain ⟨u, rfl⟩ : Even d := Nat.not_odd_iff_even.mp hodd; rw [show (u + u - 1 - 1) / 2 = u - 1 by omega, show (u + u - 1 - 2) / 2 = u - 2 by omega,
                show (u + u) / 2 = u by omega, show u - 1 - 1 = u - 2 by omega]
        rw [hh1, hS, hr1, hmatch]; ring
    · have hS0 : a_w a ha = 0 := Finset.sum_eq_zero fun p _ => by
        have hle : a_g (mult a p) ≤ a_g 3 := a_t (h3 p); exact Nat.eq_zero_of_le_zero hle
      have hrge : (d - 1) / 2 ≤ mdr a := a_S hd ha h3; have hh1 : (if Even d then 2 * (dimH1Neg a : ℚ) else 0) = 0 := by
        split_ifs with hev
        · have hd4 : 4 ≤ d := by rcases hev with ⟨u, rfl⟩; omega
          simp [hSlice4b hd4 hev a ha h3]
        · rfl
      have hkz : (if Odd d then (d / 2 - mdr a) ^ 2
          else (d / 2 - mdr a) * (d / 2 - mdr a - 1)) = 0 := by
        by_cases hodd : Odd d
        · rw [if_pos hodd]; rcases hodd with ⟨u, rfl⟩
          rw [show (2 * u + 1) / 2 - mdr a = 0 by omega]; simp
        · rw [if_neg hodd]; obtain ⟨u, rfl⟩ : Even d := Nat.not_odd_iff_even.mp hodd; have : (u + u) / 2 - mdr a ≤ 1 := by omega
          rcases (show (u + u) / 2 - mdr a = 0 ∨ (u + u) / 2 - mdr a = 1 by omega) with h0 | h0 <;> simp [h0]
      rw [hh1, hS0, hkz]; ring
end
section
open MvPolynomial
open scoped Matrix
open OMA.S_arxiv_1803_05386 (lineForm defEq jacobianIdeal irrelevantIdeal
  saturatedJacobianIdeal gradedPiece mult totalTjurina)
lemma b_C {σ τ : Type*} [Fintype σ] (g : σ → MvPolynomial τ ℂ) (j : τ) (p : MvPolynomial σ ℂ) : pderiv j (aeval g p) = ∑ i : σ, aeval g (pderiv i p) * pderiv j (g i) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by rw [map_add, map_add, add_mul]
  | mul_X p k ih =>
    classical
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, ih, pderiv_X, Pi.single_apply,
      Finset.mul_sum]
    have hsum : ∑ x : σ, aeval g p *
        aeval g (if k = x then (1 : MvPolynomial σ ℂ) else 0) * pderiv j (g x) =
        aeval g p * pderiv j (g k) := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro x _ hxk; simp [Ne.symm hxk]
      · simp
    conv_rhs =>
      simp only [map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    rw [hsum]; exact congr_arg _ (Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm)
lemma b_P {ι σ : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → MvPolynomial σ ℂ) (k : σ) : pderiv k (∏ i ∈ s, g i) = ∑ i ∈ s, pderiv k (g i) * ∏ j ∈ s.erase i, g j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm,
      Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring
lemma b_m {A : Type*} [CommRing A] [IsNoetherianRing A] {I J : Ideal A} (h : I ≤ J.radical) : ∃ N : ℕ, I ^ N ≤ J := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I; have hsI : Ideal.span (s : Set A) = I := hs; rw [← hsI] at h ⊢; clear hs hsI
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert x s _ ih =>
    rw [Finset.coe_insert, Ideal.span_insert] at h ⊢; obtain ⟨m, hm⟩ := h (Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)); obtain ⟨n, hn⟩ := ih (le_sup_right.trans h); refine ⟨m + n, ?_⟩
    change (Ideal.span {x} + Ideal.span (s : Set A)) ^ (m + n) ≤ J; rw [add_pow]; refine Finset.sum_induction _ (· ≤ J) (fun _ _ h₁ h₂ => sup_le h₁ h₂) bot_le fun i _ => ?_
    by_cases him : m ≤ i
    · have hx : Ideal.span ({x} : Set A) ^ i ≤ J :=
        (Ideal.pow_le_pow_right him).trans
          (by rwa [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem])
      exact Ideal.mul_le_left.trans (Ideal.mul_le_left.trans hx)
    · have hsJ : Ideal.span (s : Set A) ^ (m + n - i) ≤ J :=
        (Ideal.pow_le_pow_right (by omega)).trans hn
      exact Ideal.mul_le_left.trans (Ideal.mul_le_right.trans hsJ)
lemma b_F {A : Type*} [CommRing A] (J : Ideal A) (x : A) : ∀ N : ℕ, (J ⊔ Ideal.span {x}) ^ N ≤ J ⊔ Ideal.span {x ^ N}
  | 0 => by simp [Ideal.one_eq_top]
  | N + 1 => by
    rw [pow_succ]; refine (Ideal.mul_mono_left (b_F J x N)).trans ?_
    rw [Ideal.mul_le]; intro u hu v hv; rcases Submodule.mem_sup.mp hu with ⟨j₁, hj₁, y₁, hy₁, rfl⟩
    rcases Submodule.mem_sup.mp hv with ⟨j₂, hj₂, y₂, hy₂, rfl⟩
    rcases Ideal.mem_span_singleton.mp hy₁ with ⟨r₁, rfl⟩
    rcases Ideal.mem_span_singleton.mp hy₂ with ⟨r₂, rfl⟩
    have heq : (j₁ + x ^ N * r₁) * (j₂ + x * r₂) =
        (j₁ * (j₂ + x * r₂) + x ^ N * r₁ * j₂) + x ^ (N + 1) * (r₁ * r₂) := by
      rw [pow_succ]; ring
    rw [heq]; exact Submodule.add_mem_sup
      (J.add_mem (J.mul_mem_right _ hj₁) (J.mul_mem_left _ hj₂))
      (Ideal.mem_span_singleton.mpr ⟨r₁ * r₂, rfl⟩)
lemma b_v {σ τ : Type*} (g : σ → MvPolynomial τ ℂ) (hg : ∀ i, (g i).IsHomogeneous 1) {p : MvPolynomial σ ℂ} {k : ℕ} (hp : p.IsHomogeneous k) : (aeval g p).IsHomogeneous k := by
  classical
  rw [p.as_sum, map_sum]; refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : m.degree = k := by rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hm)
  rw [aeval_monomial, algebraMap_eq]; refine IsHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]; have hprod : (∏ i ∈ m.support, g i ^ m i).IsHomogeneous (∑ i ∈ m.support, m i) :=
    IsHomogeneous.prod _ _ (fun i => m i) fun i _ => by simpa using (hg i).pow (m i)
  rwa [← Finsupp.degree_apply, hdeg] at hprod
lemma b_r {d : ℕ} (a : Fin d → (Fin 3 → ℂ)) (g : z_R3) : g ∈ saturatedJacobianIdeal a ↔ ∃ n : ℕ, ∀ h ∈ irrelevantIdeal ^ n, g * h ∈ jacobianIdeal a := by
  unfold saturatedJacobianIdeal
  have hmono : Monotone (fun n : ℕ =>
      (jacobianIdeal a).colon
        ((irrelevantIdeal ^ n : Ideal (z_R3)) :
          Set (z_R3))) := by
    intro m n hmn p hp; rw [Submodule.mem_colon] at hp ⊢; exact fun s hs => hp s (Ideal.pow_le_pow_right hmn hs)
  rw [Submodule.mem_iSup_of_directed _ hmono.directed_le]
  simp [Submodule.mem_colon]
def b_g {d : ℕ} (a : Fin d → (Fin 3 → ℂ)) : Set (z_P2) :=
  {p | 2 ≤ mult a p}
lemma b_G {d : ℕ} (a : Fin d → (Fin 3 → ℂ)) {v : Fin 3 → ℂ} (hv : v ≠ 0) : mult a (Projectivization.mk ℂ v hv) = (Finset.univ.filter fun i => a i ⬝ᵥ v = 0).card := by
  unfold mult
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv; congr 1
  ext i
  simp [← hc, Units.smul_def, dotProduct_smul, smul_eq_mul, c.ne_zero]
lemma b_R {u v : Fin 3 → ℂ} (hv : v ≠ 0) (huv : ∀ c : ℂ, u ≠ c • v) {p q : z_P2} (hup : u ⬝ᵥ p.rep = 0) (hvp : v ⬝ᵥ p.rep = 0) (huq : u ⬝ᵥ q.rep = 0) (hvq : v ⬝ᵥ q.rep = 0) : p = q := by
  let w : Fin 3 → ℂ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
  have hw : w ≠ 0 := by
    intro hw0; have h0 : u 1 * v 2 - u 2 * v 1 = 0 := congr_fun hw0 0; have h1 : u 2 * v 0 - u 0 * v 2 = 0 := congr_fun hw0 1; have h2 : u 0 * v 1 - u 1 * v 0 = 0 := congr_fun hw0 2; have hmin : ∀ r s : Fin 3, u r * v s = u s * v r := by
      intro r s
      fin_cases r <;> fin_cases s <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Fin.reduceFinMk]
      · linear_combination h2
      · linear_combination -h1
      · linear_combination -h2
      · linear_combination h0
      · linear_combination h1
      · linear_combination -h0
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, v k ≠ 0 := Function.ne_iff.mp hv; refine huv (u k / v k) (funext fun r => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hk]; exact hmin r k
  have hprop : ∀ x : Fin 3 → ℂ, u ⬝ᵥ x = 0 → v ⬝ᵥ x = 0 →
      ∀ k : Fin 3, w k ≠ 0 → x = (x k / w k) • w := by
    intro x hux hvx k hwk; simp only [dotProduct, z_f3] at hux hvx; ext r
    simp only [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hwk]
    fin_cases r <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Fin.reduceFinMk, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · linear_combination u 2 * hvx - v 2 * hux
    · linear_combination v 1 * hux - u 1 * hvx
    · linear_combination v 2 * hux - u 2 * hvx
    · linear_combination u 0 * hvx - v 0 * hux
    · linear_combination u 1 * hvx - v 1 * hux
    · linear_combination v 0 * hux - u 0 * hvx
  obtain ⟨k, hwk⟩ : ∃ k : Fin 3, w k ≠ 0 := Function.ne_iff.mp hw; have hp := hprop p.rep hup hvp k hwk; have hq := hprop q.rep huq hvq k hwk; have hpk : p.rep k ≠ 0 := fun h0 => p.rep_nonzero (by simp [hp, h0])
  have hqk : q.rep k ≠ 0 := fun h0 => q.rep_nonzero (by simp [hq, h0])
  rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff']; refine ⟨p.rep k / q.rep k, ?_⟩
  ext r
  have hpr := congr_fun hp r; have hqr := congr_fun hq r; simp only [Pi.smul_apply, smul_eq_mul] at hpr hqr ⊢; rw [hpr, hqr, ← mul_assoc, div_mul_div_cancel₀ hqk]
lemma b_w {d : ℕ} (a : Fin d → (Fin 3 → ℂ)) (h1 : ∀ i, a i ≠ 0) (h2 : ∀ i j, i ≠ j → ∀ c : ℂ, a i ≠ c • a j) : (b_g a).Finite := by
  have hex : ∀ p : b_g a, ∃ ij : Fin d × Fin d,
      ij.1 ≠ ij.2 ∧ a ij.1 ⬝ᵥ p.1.rep = 0 ∧ a ij.2 ⬝ᵥ p.1.rep = 0 := by
    intro ⟨p, hp⟩; have hlt : 1 < (Finset.univ.filter fun i => a i ⬝ᵥ p.rep = 0).card := hp
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hlt; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; exact ⟨(i, j), hij, hi, hj⟩
  choose f hf using hex
  have hinj : Function.Injective f := by intro p q hpq; obtain ⟨hij, hip, hjp⟩ := hf p; obtain ⟨_, hiq, hjq⟩ := hpq ▸ hf q; exact Subtype.ext (b_R (h1 _) (h2 _ _ hij) hip hjp hiq hjq)
  exact Set.finite_coe_iff.mp (Finite.of_injective f hinj)
lemma b_n {d : ℕ} (a : Fin d → (Fin 3 → ℂ)) (hs : (b_g a).Finite) : ((∑ p ∈ hs.toFinset, (mult a p - 1) ^ 2 : ℕ) : ℤ) = totalTjurina a := by
  unfold totalTjurina
  rw [finsum_eq_sum_of_support_subset _ (s := hs.toFinset)]
  · rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ mult a p := hs.mem_toFinset.mp hp; rw [if_pos hp2, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
  · intro p hp; simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hp; exact hs.mem_toFinset.mpr hp.1
lemma b_O (F : Finset (z_P2)) : ∃ t : ℂ, ∀ p ∈ F, t * p.rep 0 + t ^ 2 * p.rep 1 + p.rep 2 ≠ 0 := by
  classical
  let poly : z_P2 → Polynomial ℂ := fun p =>
    Polynomial.C (p.rep 2) + Polynomial.C (p.rep 0) * Polynomial.X +
      Polynomial.C (p.rep 1) * Polynomial.X ^ 2
  have hne : ∀ p, poly p ≠ 0 := by
    intro p h0; refine p.rep_nonzero (funext fun i => ?_)
    fin_cases i
    · simpa [poly] using congr_arg (fun q : Polynomial ℂ => q.coeff 1) h0
    · simpa [poly] using congr_arg (fun q : Polynomial ℂ => q.coeff 2) h0
    · simpa [poly] using congr_arg (fun q : Polynomial ℂ => q.coeff 0) h0
  let bad : Finset ℂ := F.biUnion fun p => (poly p).roots.toFinset
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad; refine ⟨t, fun p hp heval => ht ?_⟩
  rw [Finset.mem_biUnion]; refine ⟨p, hp, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hne p)).mpr ?_)⟩
  change Polynomial.eval t (poly p) = 0; simp only [poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  linear_combination heval
lemma b_I (P Q : z_M3) (hPQ : P * Q = 1) : (aeval fun r : Fin 3 => ∑ s : Fin 3, C (Q r s) * X s).comp (aeval fun r : Fin 3 => ∑ s : Fin 3, C (P r s) * X s) = AlgHom.id ℂ _ := by
  apply algHom_ext; intro r; simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, aeval_X, map_sum,
    map_mul, aeval_C, algebraMap_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ y : Fin 3, ∑ x : Fin 3, C (P r x) * (C (Q x y) * X y)
      = ∑ y : Fin 3, C ((P * Q) r y) * X y := Finset.sum_congr rfl fun y _ => by
          simp [Matrix.mul_apply, map_sum, Finset.sum_mul, mul_assoc]
    _ = X r := by simp [hPQ, Matrix.one_apply]
noncomputable def b_V (A B : z_M3) (hAB : A * B = 1) (hBA : B * A = 1) : z_R3 ≃ₐ[ℂ] z_R3 :=
  AlgEquiv.ofAlgHom
    (aeval fun r : Fin 3 => ∑ s : Fin 3, C (A r s) * X s)
    (aeval fun r : Fin 3 => ∑ s : Fin 3, C (B r s) * X s)
    (b_I B A hBA) (b_I A B hAB)
lemma b_U {d : ℕ} (a : Fin d → (Fin 3 → ℂ)) (ha : IsEssArr a) : ∃ a' : Fin d → (Fin 3 → ℂ), IsEssArr a' ∧ (∀ p ∈ b_g a', p.rep 2 ≠ 0) ∧ totalTjurina a' = totalTjurina a ∧ (∀ k : ℕ, Module.finrank ℂ (gradedPiece (saturatedJacobianIdeal a') k) = Module.finrank ℂ (gradedPiece (saturatedJacobianIdeal a) k)) := by
  have hs := b_w a ha.1 ha.2.1; obtain ⟨t, ht⟩ := b_O hs.toFinset
  let B : z_M3 := ![![1, 0, 0], ![0, 1, 0], ![t, t ^ 2, 1]]
  let A : z_M3 := ![![1, 0, 0], ![0, 1, 0], ![-t, -(t ^ 2), 1]]; have hAB : A * B = 1 := by
    ext i j
    simp only [Matrix.mul_apply, z_f3, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [A, B]
  have hBA : B * A = 1 := by
    ext i j
    simp only [Matrix.mul_apply, z_f3, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [A, B]
  let a' : Fin d → (Fin 3 → ℂ) := fun i => Aᵀ.mulVec (a i)
  have hdot : ∀ (i : Fin d) (v : Fin 3 → ℂ), a' i ⬝ᵥ v = a i ⬝ᵥ A.mulVec v := fun i v => by
    simp only [a', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hAinj : Function.Injective A.mulVecLin := fun u v huv => by
    calc u = (B * A).mulVec u := by simp [hBA]
      _ = B.mulVec (A.mulVec u) := (Matrix.mulVec_mulVec u B A).symm
      _ = B.mulVec (A.mulVec v) := by rw [show A.mulVec u = A.mulVec v from huv]
      _ = v := by simp [Matrix.mulVec_mulVec, hBA]
  have hBinj : Function.Injective B.mulVecLin := fun u v huv => by
    calc u = (A * B).mulVec u := by simp [hAB]
      _ = A.mulVec (B.mulVec u) := (Matrix.mulVec_mulVec u A B).symm
      _ = A.mulVec (B.mulVec v) := by rw [show B.mulVec u = B.mulVec v from huv]
      _ = v := by simp [Matrix.mulVec_mulVec, hAB]
  let pEquiv : z_P2 ≃ z_P2 :=
    { toFun := Projectivization.map A.mulVecLin hAinj
      invFun := Projectivization.map B.mulVecLin hBinj
      left_inv := fun p => by
        have hc : B.mulVecLin.comp A.mulVecLin = LinearMap.id := by rw [← Matrix.mulVecLin_mul, hBA, Matrix.mulVecLin_one]
        have := congr_fun (Projectivization.map_comp A.mulVecLin hAinj B.mulVecLin hBinj) p; simpa [hc] using this.symm
      right_inv := fun p => by
        have hc : A.mulVecLin.comp B.mulVecLin = LinearMap.id := by rw [← Matrix.mulVecLin_mul, hAB, Matrix.mulVecLin_one]
        have := congr_fun (Projectivization.map_comp B.mulVecLin hBinj A.mulVecLin hAinj) p; simpa [hc] using this.symm }
  have hmult : ∀ p, mult a' p =
      mult a (pEquiv p) := by
    intro p; have hAp : A.mulVec p.rep ≠ 0 := fun h0 => p.rep_nonzero (hAinj (by simpa using h0))
    have hpe : pEquiv p = Projectivization.mk ℂ (A.mulVec p.rep) hAp := by
      change Projectivization.map A.mulVecLin hAinj p = _
      conv_lhs => rw [← p.mk_rep]
      rfl
    rw [hpe, b_G a hAp]
    unfold mult
    simp_rw [hdot]
  have hAT : ∀ v : Fin 3 → ℂ, Bᵀ.mulVec (Aᵀ.mulVec v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hAB, Matrix.transpose_one, Matrix.one_mulVec]
  have ha' : IsEssArr a' := by
    refine ⟨fun i hi => ha.1 i (by simpa [a', hi] using (hAT (a i)).symm),
      fun i j hij c hc => ha.2.1 i j hij c ?_,
      fun p => (hmult p).symm ▸ ha.2.2 (pEquiv p)⟩
    have := congr_arg Bᵀ.mulVec hc; simpa [a', Matrix.mulVec_smul, hAT] using this
  have hnoinf : ∀ p ∈ b_g a', p.rep 2 ≠ 0 := by
    intro p hp; have hq : pEquiv p ∈ hs.toFinset := hs.mem_toFinset.mpr (by simpa [b_g, hmult] using hp); have htp := ht (pEquiv p) hq; have hAp : A.mulVec p.rep ≠ 0 := fun h0 => p.rep_nonzero (hAinj (by simpa using h0))
    have hpe : pEquiv p = Projectivization.mk ℂ (A.mulVec p.rep) hAp := by
      change Projectivization.map A.mulVecLin hAinj p = _
      conv_lhs => rw [← p.mk_rep]
      rfl
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (A.mulVec p.rep) hAp; have hrep : (pEquiv p).rep = (c : ℂ) • A.mulVec p.rep := by
      rw [hpe, ← hc, Units.smul_def]
    have hBrep : (B.mulVec (pEquiv p).rep) 2 = (c : ℂ) * p.rep 2 := by
      rw [hrep, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul]
    have hB2 : (B.mulVec (pEquiv p).rep) 2 =
        t * (pEquiv p).rep 0 + t ^ 2 * (pEquiv p).rep 1 + (pEquiv p).rep 2 := by
      simp [B, Matrix.mulVec, dotProduct, z_f3]
    intro hp2; exact htp (by rw [← hB2, hBrep, hp2, mul_zero])
  have htau : totalTjurina a' = totalTjurina a := by
    have hs' := b_w a' ha'.1 ha'.2.1; rw [← b_n a' hs', ← b_n a hs]; congr 1
    refine Finset.sum_bij (fun p _ => pEquiv p)
      (fun p hp => hs.mem_toFinset.mpr (by simpa [b_g, hmult] using hs'.mem_toFinset.mp hp))
      (fun _ _ _ _ h => pEquiv.injective h)
      (fun q hq => ⟨pEquiv.symm q, hs'.mem_toFinset.mpr
        (by simpa [b_g, hmult] using hs.mem_toFinset.mp hq), pEquiv.apply_symm_apply q⟩)
      (fun p _ => by rw [hmult])
  let φ := b_V A B hAB hBA; have hφ_apply : ∀ p, φ p = aeval (fun r : Fin 3 => ∑ s : Fin 3, C (A r s) * X s) p :=
    fun _ => rfl
  have hφs_apply : ∀ p, φ.symm p = aeval (fun r : Fin 3 => ∑ s : Fin 3, C (B r s) * X s) p :=
    fun _ => rfl
  have hφ_lf : ∀ v : Fin 3 → ℂ,
      φ (lineForm v) =
        lineForm (Aᵀ.mulVec v) := by
    intro v; simp only [lineForm, hφ_apply, map_sum, map_mul, aeval_C, aeval_X,
      Finset.mul_sum, Matrix.mulVec, Matrix.transpose_apply, dotProduct]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Finset.sum_mul, algebraMap_eq]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hφ_defEq : φ (defEq a) = defEq a' := by simp [defEq, map_prod, hφ_lf, a']
  have hφ_pderiv : ∀ (p : z_R3) (j : Fin 3),
      pderiv j (φ p) = ∑ i : Fin 3, C (A i j) * φ (pderiv i p) := by
    intro p j; rw [hφ_apply, b_C]; refine Finset.sum_congr rfl fun i _ => ?_
    have hpd : pderiv j (∑ s : Fin 3, C (A i s) * X s) = C (A i j) := by simp [map_sum, pderiv_X, Pi.single_apply]
    rw [hpd, ← hφ_apply, mul_comm]
  have hφ_jac : ∀ p, p ∈ jacobianIdeal a ↔
      φ p ∈ jacobianIdeal a' := by
    have hle1 : Ideal.map φ.toRingHom (jacobianIdeal a) ≤
        jacobianIdeal a' := by
      rw [jacobianIdeal, Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; have heq : φ (pderiv k (defEq a)) =
          ∑ j : Fin 3, C (B j k) * pderiv j (defEq a') := by
        symm
        calc ∑ j : Fin 3, C (B j k) * pderiv j (defEq a')
            = ∑ j : Fin 3, ∑ i : Fin 3,
                C (B j k) * (C (A i j) * φ (pderiv i (defEq a))) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← hφ_defEq, hφ_pderiv, Finset.mul_sum]
          _ = ∑ i : Fin 3, C ((A * B) i k) * φ (pderiv i (defEq a)) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Matrix.mul_apply, map_sum, Finset.sum_mul, map_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = φ (pderiv k (defEq a)) := by simp [hAB, Matrix.one_apply]
      change φ (pderiv k (defEq a)) ∈ _; rw [heq]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _
        (Ideal.subset_span ⟨j, rfl⟩)
    have hle2 : jacobianIdeal a' ≤
        Ideal.map φ.toRingHom (jacobianIdeal a) := by
      rw [jacobianIdeal, Ideal.span_le]; rintro _ ⟨j, rfl⟩; change pderiv j (defEq a') ∈ _; rw [← hφ_defEq, hφ_pderiv]; exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
        (Ideal.mem_map_of_mem φ.toRingHom (Ideal.subset_span ⟨i, rfl⟩))
    have hmap := le_antisymm hle1 hle2; intro p; rw [← hmap]; refine ⟨Ideal.mem_map_of_mem φ.toRingHom, fun hp => ?_⟩
    rcases (Ideal.mem_map_iff_of_surjective φ.toRingHom φ.surjective).mp hp with ⟨q, hq, hqp⟩
    exact φ.injective hqp ▸ hq
  have hφ_irr : Ideal.map φ.toRingHom irrelevantIdeal =
      irrelevantIdeal := by
    apply le_antisymm
    · rw [irrelevantIdeal, Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩; simp only [RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom,
        RingHom.coe_coe, hφ_apply, aeval_X]
      exact Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s, rfl⟩)
    · rw [irrelevantIdeal, Ideal.span_le]; rintro _ ⟨r, rfl⟩; dsimp only; have hxr : (X r : z_R3) = φ (φ.symm (X r)) := (φ.apply_symm_apply _).symm; rw [hxr]; refine Ideal.mem_map_of_mem φ.toRingHom ?_
      rw [hφs_apply, aeval_X]; exact Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨s, rfl⟩)
  have hφ_sat : ∀ p, p ∈ saturatedJacobianIdeal a ↔
      φ p ∈ saturatedJacobianIdeal a' := by
    intro p; simp only [b_r]; refine exists_congr fun n => ?_
    have hpow : Ideal.map φ.toRingHom (irrelevantIdeal ^ n) =
        irrelevantIdeal ^ n := by
      rw [Ideal.map_pow, hφ_irr]
    refine ⟨fun H h hh => ?_, fun H h hh => ?_⟩
    · rw [← hpow] at hh; rcases (Ideal.mem_map_iff_of_surjective φ.toRingHom φ.surjective).mp hh with ⟨u, hu, rfl⟩
      simpa [map_mul] using (hφ_jac (p * u)).mp (H u hu)
    · refine (hφ_jac (p * h)).mpr ?_
      rw [map_mul]; exact H (φ h) (hpow ▸ Ideal.mem_map_of_mem φ.toRingHom hh)
  have hlinA : ∀ r : Fin 3, (∑ s : Fin 3, C (A r s) * X s).IsHomogeneous 1 := fun r =>
    IsHomogeneous.sum _ _ _ fun s _ => (isHomogeneous_X ℂ s).C_mul _
  have hlinB : ∀ r : Fin 3, (∑ s : Fin 3, C (B r s) * X s).IsHomogeneous 1 := fun r =>
    IsHomogeneous.sum _ _ _ fun s _ => (isHomogeneous_X ℂ s).C_mul _
  refine ⟨a', ha', hnoinf, htau, fun k => ?_⟩
  let e : gradedPiece (saturatedJacobianIdeal a) k
      ≃ₗ[ℂ]
      gradedPiece (saturatedJacobianIdeal a') k :=
    { toFun := fun x => ⟨φ x.1, (hφ_sat x.1).mp x.2.1, b_v _ hlinA x.2.2⟩
      invFun := fun y => ⟨φ.symm y.1,
        (hφ_sat (φ.symm y.1)).mpr (by simpa using y.2.1),
        b_v _ hlinB y.2.2⟩
      map_add' := fun x y => Subtype.ext (map_add φ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul φ c x.1)
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1) }
  exact e.symm.finrank_eq
lemma b_o {d : ℕ} (hd : 1 ≤ d) (a : Fin d → (Fin 3 → ℂ)) (h1 : ∀ i, a i ≠ 0) (x : Fin 3 → ℂ) : (∀ k : Fin 3, aeval x (pderiv k (defEq a)) = 0) ↔ 2 ≤ (Finset.univ.filter fun i : Fin d => a i ⬝ᵥ x = 0).card := by
  have hlf : ∀ i : Fin d, aeval x (lineForm (a i)) = a i ⬝ᵥ x := by intro i; simp [lineForm, dotProduct]
  have hpd : ∀ k : Fin 3, aeval x (pderiv k (defEq a)) =
      ∑ i : Fin d, a i k * ∏ j ∈ Finset.univ.erase i, (a j ⬝ᵥ x) := by
    intro k; rw [defEq, b_P, map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    have hpdi : pderiv k (lineForm (a i)) = C (a i k) := by simp [lineForm, map_sum, pderiv_X, Pi.single_apply]
    rw [map_mul, hpdi, aeval_C, map_prod]; exact congr_arg (a i k * ·) (Finset.prod_congr rfl fun j _ => hlf j)
  set Z := Finset.univ.filter fun i : Fin d => a i ⬝ᵥ x = 0
  refine ⟨fun hall => ?_, fun hcard k => ?_⟩
  · have he := congr_arg (aeval x) (euler_defEq a h1); simp only [map_sum, map_mul, aeval_X, hall, mul_zero, Finset.sum_const_zero,
      map_smul, smul_eq_mul] at he
    rw [defEq, map_prod] at he
    simp_rw [hlf] at he
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hprod0 : ∏ i : Fin d, (a i ⬝ᵥ x) = 0 := (mul_eq_zero.mp he.symm).resolve_left hd0; obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hprod0; by_contra hlt
    have honly : ∀ j : Fin d, j ≠ i₀ → a j ⬝ᵥ x ≠ 0 := by
      intro j hji hj0; have h2 : 2 ≤ Z.card := by
        refine Finset.one_lt_card.mpr ⟨j, ?_, i₀, ?_, hji⟩ <;>
          simp [Z, hi₀, hj0]
      omega
    have hpr_ne : ∏ j ∈ Finset.univ.erase i₀, (a j ⬝ᵥ x) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => honly j (Finset.mem_erase.mp hj).1
    refine h1 i₀ (funext fun k => ?_)
    have hk := (hpd k).symm.trans (hall k); rw [Finset.sum_eq_single i₀] at hk
    · exact (mul_eq_zero.mp hk).resolve_right hpr_ne
    · intro i _ hii₀; have : ∏ j ∈ Finset.univ.erase i, (a j ⬝ᵥ x) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hii₀.symm, Finset.mem_univ _⟩) hi₀
      rw [this, mul_zero]
    · simp
  · rw [hpd k]; refine Finset.sum_eq_zero fun i _ => ?_
    have hpos : 0 < (Z.erase i).card := by
      by_cases hi : i ∈ Z
      · rw [Finset.card_erase_of_mem hi]; omega
      · rw [Finset.erase_eq_of_notMem hi]; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos; have hji : j ≠ i := (Finset.mem_erase.mp hj).1; have hj0 : a j ⬝ᵥ x = 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2; rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩) hj0, mul_zero]
lemma b_x {d : ℕ} (hd : 1 ≤ d) (a : Fin d → (Fin 3 → ℂ)) (h1 : ∀ i, a i ≠ 0) (hnoinf : ∀ p ∈ b_g a, p.rep 2 ≠ 0) : ∃ M : ℕ, irrelevantIdeal ^ M ≤ jacobianIdeal a ⊔ Ideal.span {X (2 : Fin 3)} := by
  set I := jacobianIdeal a ⊔ Ideal.span {X (2 : Fin 3)}; refine b_m ?_
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I,
    irrelevantIdeal, Ideal.span_le]
  rintro _ ⟨k, rfl⟩; change X k ∈ vanishingIdeal ℂ (zeroLocus ℂ I); rw [mem_vanishingIdeal_iff]; intro x hx; by_cases hx0 : x = 0
  · simp [hx0]
  · exfalso; have hjac : ∀ j : Fin 3, aeval x (pderiv j (defEq a)) = 0 := fun j =>
      hx _ (Ideal.mem_sup_left (Ideal.subset_span ⟨j, rfl⟩))
    have hx2 : x 2 = 0 := by simpa using hx (X 2) (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    let p := Projectivization.mk ℂ x hx0; have hp : p ∈ b_g a := by
      change 2 ≤ mult a p; rw [b_G a hx0]; exact (b_o hd a h1 x).mp hjac
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx0; refine hnoinf p hp ?_
    have := congr_fun hc.symm 2; simpa [p, Units.smul_def, hx2] using this
noncomputable def b_a : z_R3 →ₐ[ℂ] z_R2 := aeval ![X 0, X 1, 1]
noncomputable def b_J (k : ℕ) (e : Fin 2 →₀ ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e 0, e 1, k - e.degree]
noncomputable def b_B (m : Fin 3 →₀ ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m 0, m 1]
lemma b_j (e : Fin 2 →₀ ℕ) : e.degree = e 0 + e 1 := by
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ e.support)
    (fun _ _ h => Finsupp.notMem_support_iff.mp h), Fin.sum_univ_two]
lemma b_H (m : Fin 3 →₀ ℕ) : m.degree = m 0 + m 1 + m 2 := by
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ m.support)
    (fun _ _ h => Finsupp.notMem_support_iff.mp h), z_f3]
lemma b_y (m : Fin 3 →₀ ℕ) (c : ℂ) : b_a (monomial m c) = monomial (b_B m) c := by
  rw [b_a, aeval_monomial, algebraMap_eq,
    Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _),
    Fin.prod_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    one_pow, mul_one]
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul, C_mul_monomial, mul_one]; exact congr_arg (fun d => monomial d c)
    (Finsupp.ext fun i => by fin_cases i <;> simp [b_B])
noncomputable def b_i (k : ℕ) : z_R2 →ₗ[ℂ] z_R3 where
  toFun q := ∑ e ∈ q.support, monomial (b_J k e) (coeff e q)
  map_add' p q := by
    classical
    have hs : ∀ (r : z_R2) (S : Finset (Fin 2 →₀ ℕ)), r.support ⊆ S →
        ∑ e ∈ r.support, monomial (b_J k e) (coeff e r) =
          ∑ e ∈ S, monomial (b_J k e) (coeff e r) := fun r S hS =>
      Finset.sum_subset hS fun e _ he => by simp [notMem_support_iff.mp he]
    rw [hs (p + q) (p.support ∪ q.support) support_add,
      hs p (p.support ∪ q.support) Finset.subset_union_left,
      hs q (p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by simp [coeff_add]
  map_smul' r q := by
    simp only [RingHom.id_apply, Finset.smul_sum]; refine (Finset.sum_subset support_smul fun e _ he => ?_).trans
      (Finset.sum_congr rfl fun e _ => by simp [smul_monomial])
    simp [notMem_support_iff.mp he]
lemma b_k (k : ℕ) (q : z_R2) : b_a (b_i k q) = q := by
  change b_a (∑ e ∈ q.support, monomial (b_J k e) (coeff e q)) = q; rw [map_sum]
  conv_rhs => rw [q.as_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [b_y]; exact congr_arg (fun d => monomial d (coeff e q)) (Finsupp.ext fun i => by fin_cases i <;> rfl)
lemma b_d {k : ℕ} {q : z_R2} (hq : q.totalDegree ≤ k) : (b_i k q).IsHomogeneous k := by
  change (∑ e ∈ q.support, monomial (b_J k e) (coeff e q)).IsHomogeneous k; refine IsHomogeneous.sum _ _ _ fun e he => isHomogeneous_monomial _ ?_
  have hle : e.degree ≤ k :=
    (Finset.le_sup (f := fun d : Fin 2 →₀ ℕ => d.sum fun _ n => n) he).trans hq
  rw [b_H]; change e 0 + e 1 + (k - e.degree) = k; rw [b_j] at hle ⊢; omega
lemma b_l {k : ℕ} {g : z_R3} (hg : g.IsHomogeneous k) : b_i k (b_a g) = g := by
  classical
  conv_lhs => rw [g.as_sum, map_sum, map_sum]
  conv_rhs => rw [g.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hc : coeff m g ≠ 0 := mem_support_iff.mp hm; have hdeg : m.degree = k := by rw [Finsupp.degree_eq_weight_one]; exact hg hc
  rw [b_y]; change ∑ e ∈ (monomial (b_B m) (coeff m g)).support,
    monomial (b_J k e) (coeff e (monomial (b_B m) (coeff m g))) = _
  rw [support_monomial, if_neg hc, Finset.sum_singleton, coeff_monomial, if_pos rfl]; rw [b_H] at hdeg; refine congr_arg (fun d => monomial d (coeff m g)) (Finsupp.ext fun i => ?_)
  fin_cases i
  · rfl
  · rfl
  · change k - (b_B m).degree = m 2; rw [b_j]; change k - (m 0 + m 1) = m 2; omega
lemma b_s {k : ℕ} {g : z_R3} (hg : g.IsHomogeneous k) : (b_a g).totalDegree ≤ k := by
  classical
  rw [g.as_sum, map_sum]; refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  have hc : coeff m g ≠ 0 := mem_support_iff.mp hm; have hdeg : m.degree = k := by rw [Finsupp.degree_eq_weight_one]; exact hg hc
  rw [b_y, totalDegree_monomial _ hc]; change (b_B m).degree ≤ k; rw [b_j]; rw [b_H] at hdeg; change m 0 + m 1 ≤ k; omega
lemma b_W {k₁ k₂ : ℕ} {q₁ q₂ : z_R2} (h₁ : q₁.totalDegree ≤ k₁) (h₂ : q₂.totalDegree ≤ k₂) : b_i (k₁ + k₂) (q₁ * q₂) = b_i k₁ q₁ * b_i k₂ q₂ := by
  have hl := b_d ((totalDegree_mul q₁ q₂).trans (Nat.add_le_add h₁ h₂)); have hr := (b_d h₁).mul (b_d h₂); have heq : b_a (b_i (k₁ + k₂) (q₁ * q₂)) =
      b_a (b_i k₁ q₁ * b_i k₂ q₂) := by
    rw [b_k, map_mul, b_k, b_k]
  rw [← b_l hl, ← b_l hr, heq]
lemma b_S {k n : ℕ} {q : z_R2} (hq : q.totalDegree ≤ k) : b_i (k + n) q = X 2 ^ n * b_i k q := by
  have hl := b_d (hq.trans (Nat.le_add_right k n)); have hxn : (X (2 : Fin 3) ^ n : z_R3).IsHomogeneous n := by
    simpa using (isHomogeneous_X ℂ (2 : Fin 3)).pow n
  have hr : (X (2 : Fin 3) ^ n * b_i k q).IsHomogeneous (k + n) := by rw [add_comm]; exact hxn.mul (b_d hq)
  rw [← b_l hl, ← b_l hr, map_mul, map_pow, b_k]; have hx2 : b_a (X 2) = 1 := by simp [b_a]
  rw [hx2, one_pow, one_mul, b_k]
noncomputable def b_h {d : ℕ} (a : Fin d → (Fin 3 → ℂ)) : Ideal (z_R2) := Ideal.map b_a.toRingHom (jacobianIdeal a)
lemma b_N {d : ℕ} (a : Fin d → (Fin 3 → ℂ)) : b_h a = Ideal.span (Set.range fun k : Fin 3 => b_a (pderiv k (defEq a))) := by rw [b_h, jacobianIdeal, Ideal.map_span, ← Set.range_comp]; rfl
lemma b_q {d : ℕ} (hd : 1 ≤ d) (a : Fin d → (Fin 3 → ℂ)) (h1 : ∀ i, a i ≠ 0) (hnoinf : ∀ p ∈ b_g a, p.rep 2 ≠ 0) (k : ℕ) (g : z_R3) : g ∈ gradedPiece (saturatedJacobianIdeal a) k ↔ g.IsHomogeneous k ∧ b_a g ∈ b_h a := by
  refine ⟨fun ⟨hsat, hhom⟩ => ⟨hhom, ?_⟩, fun ⟨hhom, hmem⟩ => ⟨?_, hhom⟩⟩
  · obtain ⟨n, hn⟩ := (b_r a g).mp hsat; have hx2 : (X (2 : Fin 3) : z_R3) ^ n ∈
        irrelevantIdeal ^ n :=
      Ideal.pow_mem_pow (Ideal.subset_span
        (Set.mem_range_self (f := fun k : Fin 3 => (X k : z_R3)) 2)) n
    have hmul : b_a (g * X 2 ^ n) ∈ b_h a := Ideal.mem_map_of_mem b_a.toRingHom (hn _ hx2)
    have hdx2 : b_a (X 2) = 1 := by simp [b_a]
    simpa [map_mul, map_pow, hdx2] using hmul
  · rw [b_N, Ideal.mem_span_range_iff_exists_fun] at hmem; obtain ⟨c, hc⟩ := hmem
    let D : ℕ := Finset.univ.sup (fun i : Fin 3 => (c i).totalDegree) + k
    have hcD : ∀ i : Fin 3, (c i).totalDegree ≤ D := fun i =>
      (Finset.le_sup (f := fun j : Fin 3 => (c j).totalDegree) (Finset.mem_univ i)).trans
        (Nat.le_add_right _ k)
    let N : ℕ := D + (d - 1) - k; have hkN : k + N = D + (d - 1) := by omega
    have hpd_hom : ∀ i : Fin 3,
        (pderiv i (defEq a)).IsHomogeneous (d - 1) :=
      pderiv_defEq_isHomogeneous hd a h1
    have hx2g : X 2 ^ N * g ∈ jacobianIdeal a := by
      have heq : X 2 ^ N * g =
          ∑ i : Fin 3, b_i D (c i) * pderiv i (defEq a) := by
        calc X 2 ^ N * g
            = X 2 ^ N * b_i k (b_a g) := by rw [b_l hhom]
          _ = b_i (k + N) (b_a g) := (b_S (b_s hhom)).symm
          _ = b_i (D + (d - 1))
                (∑ i : Fin 3, c i * b_a (pderiv i (defEq a))) := by
              rw [hkN, ← hc]
          _ = ∑ i : Fin 3, b_i D (c i) * pderiv i (defEq a) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [b_W (hcD i) (b_s (hpd_hom i)),
                b_l (hpd_hom i)]
      rw [heq]; exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    obtain ⟨M, hM⟩ := b_x hd a h1 hnoinf; change g ∈ saturatedJacobianIdeal a; rw [b_r]; refine ⟨M * N, fun h hh => ?_⟩
    have hh' : h ∈ jacobianIdeal a ⊔ Ideal.span {X (2 : Fin 3) ^ N} := (b_F _ _ N) (by rw [pow_mul] at hh; exact pow_le_pow_left' hM N hh)
    rcases Submodule.mem_sup.mp hh' with ⟨j, hj, y, hy, rfl⟩
    rcases Ideal.mem_span_singleton.mp hy with ⟨r, rfl⟩
    rw [mul_add, show g * (X 2 ^ N * r) = r * (X 2 ^ N * g) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hj) (Ideal.mul_mem_left _ _ hx2g)
lemma b_u {d : ℕ} (hd : 1 ≤ d) (a : Fin d → (Fin 3 → ℂ)) (h1 : ∀ i, a i ≠ 0) (hnoinf : ∀ p ∈ b_g a, p.rep 2 ≠ 0) (hfin : Module.Finite ℂ (z_R2 ⧸ b_h a)) : ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → Module.finrank ℂ (gradedPiece (saturatedJacobianIdeal a) k) + Module.finrank ℂ (z_R2 ⧸ b_h a) = Module.finrank ℂ (homogeneousSubmodule (Fin 3) ℂ k) := by
  classical
  obtain ⟨s, hs⟩ := @Module.Finite.fg_top ℂ _ _ _ _ hfin
  choose lift hlift using fun y : z_R2 ⧸ b_h a =>
    Ideal.Quotient.mk_surjective (I := b_h a) y
  refine ⟨s.sup (fun y => (lift y).totalDegree), fun k hk => ?_⟩
  let eHom : homogeneousSubmodule (Fin 3) ℂ k ≃ₗ[ℂ]
      restrictTotalDegree (Fin 2) ℂ k :=
    { toFun := fun g => ⟨b_a g.1,
        (mem_restrictTotalDegree (Fin 2) k (b_a g.1)).mpr (b_s g.2)⟩
      invFun := fun q => ⟨b_i k q.1,
        b_d ((mem_restrictTotalDegree (Fin 2) k q.1).mp q.2)⟩
      map_add' := fun x y => Subtype.ext (map_add b_a x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul b_a c x.1)
      left_inv := fun g => Subtype.ext (b_l g.2)
      right_inv := fun q => Subtype.ext (b_k k q.1) }
  let π : restrictTotalDegree (Fin 2) ℂ k →ₗ[ℂ] (z_R2 ⧸ b_h a) := (Ideal.Quotient.mkₐ ℂ (b_h a)).toLinearMap.comp (Submodule.subtype _)
  have hsurj : LinearMap.range π = ⊤ := by
    rw [eq_top_iff, ← hs, Submodule.span_le]; intro y hy; have hdeg : (lift y).totalDegree ≤ k :=
      (Finset.le_sup (f := fun z => (lift z).totalDegree) hy).trans hk
    exact ⟨⟨lift y, (mem_restrictTotalDegree (Fin 2) k (lift y)).mpr hdeg⟩, hlift y⟩
  let eKer : gradedPiece
      (saturatedJacobianIdeal a) k ≃ₗ[ℂ] LinearMap.ker π :=
    { toFun := fun g => ⟨eHom ⟨g.1, g.2.2⟩, by
        change Ideal.Quotient.mk (b_h a) (b_a g.1) = 0; rw [Ideal.Quotient.eq_zero_iff_mem]; exact ((b_q hd a h1 hnoinf k g.1).mp g.2).2⟩
      invFun := fun q => ⟨b_i k q.1.1, (b_q hd a h1 hnoinf k _).mpr
        ⟨b_d ((mem_restrictTotalDegree (Fin 2) k q.1.1).mp q.1.2), by
          rw [b_k]; exact Ideal.Quotient.eq_zero_iff_mem.mp q.2⟩⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext (map_add b_a x.1 y.1))
      map_smul' := fun c x => Subtype.ext (Subtype.ext (map_smul b_a c x.1))
      left_inv := fun g => Subtype.ext (b_l g.2.2)
      right_inv := fun q => Subtype.ext (Subtype.ext (b_k k q.1.1)) }
  have hrn := LinearMap.finrank_range_add_finrank_ker π; rw [hsurj, Submodule.topEquiv.finrank_eq, ← eKer.finrank_eq, ← eHom.finrank_eq, add_comm] at hrn; exact hrn
lemma b_p (j : ℕ) : Module.finrank ℂ (homogeneousSubmodule (Fin 2) ℂ j) = j + 1 := by
  have heq : homogeneousSubmodule (Fin 2) ℂ j =
      restrictSupport ℂ {e : Fin 2 →₀ ℕ | e.degree = j} :=
    homogeneousSubmodule_eq_finsupp_supported (Fin 2) ℂ j
  let idx : {e : Fin 2 →₀ ℕ | e.degree = j} ≃ Fin (j + 1) :=
    { toFun := fun e => ⟨e.1 0, by
        have h : e.1.degree = j := e.2; rw [b_j] at h; omega⟩
      invFun := fun i => ⟨Finsupp.equivFunOnFinite.symm ![i.1, j - i.1], by
        change (Finsupp.equivFunOnFinite.symm ![i.1, j - i.1]).degree = j; rw [b_j]; simp; omega⟩
      left_inv := fun e => Subtype.ext (by
        have h : e.1.degree = j := e.2; rw [b_j] at h; ext r; fin_cases r
        · simp
        · simp; omega)
      right_inv := fun i => Fin.ext (by simp) }
  let _ : Fintype {e : Fin 2 →₀ ℕ | e.degree = j} := Fintype.ofEquiv (Fin (j + 1)) idx.symm
  rw [heq, Module.finrank_eq_card_basis (basisRestrictSupport ℂ _),
    Fintype.card_congr idx, Fintype.card_fin]
lemma b_t {e : ℕ} (he : 1 ≤ e) {f : z_R2} (hf : f.IsHomogeneous e) : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ aeval v f = 0 := by
  by_cases h10 : aeval (![1, 0] : Fin 2 → ℂ) f = 0
  · exact ⟨![1, 0], fun h => one_ne_zero (congr_fun h 0), h10⟩
  · let P : Polynomial ℂ := aeval (![Polynomial.X, 1] : Fin 2 → Polynomial ℂ) f; have hcoeff : P.coeff e = aeval (![1, 0] : Fin 2 → ℂ) f := by
      change (aeval (![Polynomial.X, 1] : Fin 2 → Polynomial ℂ) f).coeff e = _
      conv_lhs => rw [f.as_sum]
      conv_rhs => rw [f.as_sum]
      rw [map_sum, map_sum, Polynomial.finsetSum_coeff]; refine Finset.sum_congr rfl fun m hm => ?_
      have hdeg : m 0 + m 1 = e := by rw [← b_j, Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.mp hm)
      rw [aeval_monomial, aeval_monomial,
        Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _),
        Finsupp.prod_of_support_subset m (Finset.subset_univ m.support) _ (fun _ _ => pow_zero _),
        Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
        Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hm1 : m 1 = 0
      · have hm0 : m 0 = e := by omega
        simp [hm1, hm0]
      · have hm0 : e ≠ m 0 := by omega
        simp [hm0, zero_pow hm1]
    have hdegP : 0 < P.degree := by have hle : e ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero (hcoeff ▸ h10); exact Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P (ne_of_gt hdegP); refine ⟨![z, 1], fun h => one_ne_zero (congr_fun h 1), ?_⟩
    have hcomp : (Polynomial.aeval z).comp
        (aeval (![Polynomial.X, 1] : Fin 2 → Polynomial ℂ)) =
        aeval (![z, 1] : Fin 2 → ℂ) := by
      apply algHom_ext
      intro i; fin_cases i <;> simp
    have hfz := AlgHom.congr_fun hcomp f; rw [← hfz]; simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hz
lemma b_z {e : ℕ} (he : 1 ≤ e) {q₀ q₁ : z_R2} (hq₀ : q₀.IsHomogeneous e) (hq₁ : q₁.IsHomogeneous e) (hno : ∀ v : Fin 2 → ℂ, v ≠ 0 → aeval v q₀ = 0 → aeval v q₁ ≠ 0) : q₀ ≠ 0 ∧ q₁ ≠ 0 ∧ IsRelPrime q₀ q₁ := by
  have hq₀_ne : q₀ ≠ 0 := by rintro rfl; obtain ⟨v, hv, hv1⟩ := b_t he hq₁; exact hno v hv (map_zero _) hv1
  have hq₁_ne : q₁ ≠ 0 := by rintro rfl; obtain ⟨v, hv, hv0⟩ := b_t he hq₀; exact hno v hv hv0 (map_zero _)
  refine ⟨hq₀_ne, hq₁_ne, fun u hu0 hu1 => ?_⟩
  by_contra hnu; have hu_ne : u ≠ 0 := fun h => hq₀_ne (by simpa [h] using hu0)
  obtain ⟨π, hπ, hπu⟩ := WfDvdMonoid.exists_irreducible_factor hnu hu_ne; have hπp : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ; have hrad : ∀ i : Fin 2, (X i : z_R2) ∈ (Ideal.span {π}).radical := by
    intro i; rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
      mem_vanishingIdeal_iff]
    intro v hv; by_cases hv0 : v = 0
    · simp [hv0]
    · have hvp : aeval v π = 0 := hv π (Ideal.mem_span_singleton_self π); have hd0 : aeval v q₀ = 0 := by
        rcases hπu.trans hu0 with ⟨r, rfl⟩; rw [map_mul, hvp, zero_mul]
      have hd1 : aeval v q₁ = 0 := by rcases hπu.trans hu1 with ⟨r, rfl⟩; rw [map_mul, hvp, zero_mul]
      exact absurd hd1 (hno v hv0 hd0)
  obtain ⟨m₀, hm₀⟩ := hrad 0; obtain ⟨m₁, hm₁⟩ := hrad 1; have hdvd0 : π ∣ X 0 := hπp.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp hm₀); have hdvd1 : π ∣ X 1 := hπp.dvd_of_dvd_pow (Ideal.mem_span_singleton.mp hm₁); rcases hdvd0 with ⟨c, hc⟩
  have hX0_ne : (X (0 : Fin 2) : z_R2) ≠ 0 := X_ne_zero 0; have hc_ne : c ≠ 0 := right_ne_zero_of_mul (hc ▸ hX0_ne); have htd : (X (0 : Fin 2) : z_R2).totalDegree =
      π.totalDegree + c.totalDegree := by
    rw [hc, totalDegree_mul_of_isDomain hπ.ne_zero hc_ne]
  have htdX : (X (0 : Fin 2) : z_R2).totalDegree = 1 := totalDegree_X 0; have htdπ : π.totalDegree ≠ 0 := by
    intro h0
    let cπ : ℂ := coeff 0 π; have hπC : π = C cπ := totalDegree_eq_zero_iff_eq_C.mp h0; have hc0 : cπ ≠ 0 := fun h => hπ.ne_zero (by rw [hπC, h, map_zero])
    exact hπ.not_isUnit (isUnit_iff_exists_inv.mpr
      ⟨C cπ⁻¹, by rw [hπC, ← map_mul, mul_inv_cancel₀ hc0, map_one]⟩)
  have htdc : c.totalDegree = 0 := by omega
  let c₀ : ℂ := coeff 0 c; have hceq : c = C c₀ := totalDegree_eq_zero_iff_eq_C.mp htdc; have hcc0 : c₀ ≠ 0 := fun h => hc_ne (by rw [hceq, h, map_zero])
  have hx01 : (X 0 : z_R2) ∣ X 1 := by
    refine dvd_trans ⟨C c₀⁻¹, ?_⟩ hdvd1
    rw [hc, hceq, mul_assoc, ← map_mul, mul_inv_cancel₀ hcc0, map_one, mul_one]
  rcases hx01 with ⟨r, hr⟩
  have := congr_arg (aeval (![0, 1] : Fin 2 → ℂ)) hr
  simp at this
lemma b_b {σ : Type*} {e : ℕ} {q : MvPolynomial σ ℂ} (hq : q.IsHomogeneous e) (u : MvPolynomial σ ℂ) (j : ℕ) : homogeneousComponent j (u * q) = if e ≤ j then homogeneousComponent (j - e) u * q else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent u]
  rw [Finset.sum_mul, map_sum]; have hterm : ∀ i : ℕ, homogeneousComponent j (homogeneousComponent i u * q) =
      if j = i + e then homogeneousComponent i u * q else 0 := fun i =>
    homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i u).mul hq)
  simp_rw [hterm]
  split_ifs with hej
  · by_cases hlt : j - e < u.totalDegree + 1
    · rw [Finset.sum_eq_single (j - e)]
      · exact if_pos (by omega)
      · intro i _ hne; exact if_neg (by omega)
      · intro hmem; exact absurd (Finset.mem_range.mpr hlt) hmem
    · rw [Finset.sum_eq_zero, homogeneousComponent_eq_zero (j - e) u (by omega), zero_mul]; intro i hi; rw [Finset.mem_range] at hi; exact if_neg (by omega)
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
lemma b_Q (e : ℕ) (he : 1 ≤ e) : e ^ 2 + ∑ j ∈ Finset.range (2 * e - 1), (if j < e then 0 else 2 * (j - e + 1)) = ∑ j ∈ Finset.range (2 * e - 1), (j + 1) := by
  have htri : ∀ n : ℕ, 2 * ∑ j ∈ Finset.range n, (j + 1) = n * (n + 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = (m + 1) + m by omega, Finset.sum_range_add]
  have hz : ∑ x ∈ Finset.range (m + 1), (if x < m + 1 then 0 else 2 * (x - (m + 1) + 1)) = 0 :=
    Finset.sum_eq_zero fun x hx => if_pos (Finset.mem_range.mp hx)
  have hmid : ∑ t ∈ Finset.range m,
      (if m + 1 + t < m + 1 then 0 else 2 * (m + 1 + t - (m + 1) + 1)) =
      2 * ∑ t ∈ Finset.range m, (t + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by rw [if_neg (by omega), Nat.add_sub_cancel_left]
  rw [hz, zero_add, hmid, htri m]; have h1 := htri (m + 1 + m); have : 2 * ((m + 1) ^ 2 + m * (m + 1)) = (m + 1 + m) * (m + 1 + m + 1) := by ring
  omega
lemma b_A {e : ℕ} (he : 1 ≤ e) {q₀ q₁ : z_R2} (hq₀ : q₀.IsHomogeneous e) (hq₁ : q₁.IsHomogeneous e) (hno : ∀ v : Fin 2 → ℂ, v ≠ 0 → aeval v q₀ = 0 → aeval v q₁ ≠ 0) : idealOfVars (Fin 2) ℂ ^ (2 * e - 1) ≤ Ideal.span {q₀, q₁} ∧ Module.Finite ℂ (z_R2 ⧸ Ideal.span {q₀, q₁}) ∧ Module.finrank ℂ (z_R2 ⧸ Ideal.span {q₀, q₁}) = e ^ 2 := by
  obtain ⟨hq₀_ne, hq₁_ne, hrel⟩ := b_z he hq₀ hq₁ hno
  set I : Ideal (z_R2) := Ideal.span {q₀, q₁}
  let H : ℕ → Submodule ℂ (z_R2) := homogeneousSubmodule (Fin 2) ℂ; have hHfin : ∀ j, Module.Finite ℂ (H j) := fun j =>
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 2) ℂ j)
  let Isub : ∀ j : ℕ, Submodule ℂ (H j) := fun j =>
    (I.restrictScalars ℂ).comap (H j).subtype
  have hI_homog : ∀ {p : z_R2}, p ∈ I → ∀ j, homogeneousComponent j p ∈ I := by
    intro p hp j; rcases Ideal.mem_span_pair.mp hp with ⟨u, v, rfl⟩
    rw [map_add, b_b hq₀, b_b hq₁]
    split_ifs
    · exact Ideal.mem_span_pair.mpr ⟨_, _, rfl⟩
    · simp
  have hIsub_lt : ∀ j : ℕ, j < e → Module.finrank ℂ (Isub j) = 0 := by
    intro j hj; have hbot : Isub j = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rcases Ideal.mem_span_pair.mp hx with ⟨u, v, huv⟩
      have huv' : u * q₀ + v * q₁ = x.1 := huv; have hxc : x.1 = homogeneousComponent j x.1 := (homogeneousComponent_eq_self x.2).symm; rw [← huv', map_add, b_b hq₀, b_b hq₁,
        if_neg (by omega), if_neg (by omega), add_zero] at hxc
      exact (Submodule.mem_bot ℂ).mpr (Subtype.ext (huv'.symm.trans hxc))
    rw [hbot, finrank_bot]
  have hIsub_mid : ∀ j : ℕ, e ≤ j → j < 2 * e →
      Module.finrank ℂ (Isub j) = 2 * (j - e + 1) := by
    intro j hej hj2; have hadd : j - e + e = j := by omega
    let Φ : (H (j - e) × H (j - e)) →ₗ[ℂ] H j :=
      { toFun := fun ab => ⟨ab.1.1 * q₀ + ab.2.1 * q₁, by
          have hh := (ab.1.2.mul hq₀).add (ab.2.2.mul hq₁); rwa [hadd] at hh⟩
        map_add' := fun x y => Subtype.ext (by simp [add_mul]; ring)
        map_smul' := fun c x => Subtype.ext (by simp [Algebra.smul_def]; ring) }
    have hrange : LinearMap.range Φ = Isub j := by
      ext x
      refine ⟨fun ⟨ab, hab⟩ => ?_, fun hx => ?_⟩
      · rw [← hab]; exact Ideal.mem_span_pair.mpr ⟨ab.1.1, ab.2.1, rfl⟩
      · rcases Ideal.mem_span_pair.mp hx with ⟨u, v, huv⟩
        have huv' : u * q₀ + v * q₁ = x.1 := huv; refine ⟨(⟨homogeneousComponent (j - e) u, homogeneousComponent_mem _ _⟩,
          ⟨homogeneousComponent (j - e) v, homogeneousComponent_mem _ _⟩), Subtype.ext ?_⟩
        have hxc := congr_arg (homogeneousComponent j) huv'; rw [homogeneousComponent_eq_self x.2, map_add, b_b hq₀,
          b_b hq₁, if_pos hej, if_pos hej] at hxc
        exact hxc
    have hinj : LinearMap.ker Φ = ⊥ := by
      rw [eq_bot_iff]; rintro ⟨a, b⟩ hab; have heq : a.1 * q₀ = (-b.1) * q₁ := by
        have h0 : a.1 * q₀ + b.1 * q₁ = 0 := congr_arg Subtype.val hab; linear_combination h0
      have hdvd : q₁ ∣ a.1 :=
        hrel.symm.dvd_of_dvd_mul_right ⟨-b.1, by rw [heq, mul_comm]⟩
      have ha0 : a.1 = 0 := by
        by_contra hane; rcases hdvd with ⟨c, hc⟩
        have hcne : c ≠ 0 := right_ne_zero_of_mul (hc ▸ hane); have hda : a.1.totalDegree = j - e := a.2.totalDegree hane; have hdq : q₁.totalDegree = e := hq₁.totalDegree hq₁_ne; rw [hc, totalDegree_mul_of_isDomain hq₁_ne hcne, hdq] at hda; omega
      have hb0 : b.1 = 0 := by rw [ha0, zero_mul] at heq; exact neg_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_right hq₁_ne)
      exact Prod.ext (Subtype.ext ha0) (Subtype.ext hb0)
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ; rw [hrange, hinj, finrank_bot, add_zero, Module.finrank_prod,
      b_p] at hrn
    omega
  have hpow : idealOfVars (Fin 2) ℂ ^ (2 * e - 1) ≤ I := by
    have htop : Isub (2 * e - 1) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hIsub_mid (2 * e - 1) (by omega) (by omega), b_p]; omega
    rw [pow_idealOfVars_eq_span, Ideal.span_le]; rintro _ ⟨m, hm, rfl⟩; have hhom : (monomial m (1 : ℂ)).IsHomogeneous (2 * e - 1) := isHomogeneous_monomial 1 hm; have hmem : (⟨monomial m 1, hhom⟩ : H (2 * e - 1)) ∈ Isub (2 * e - 1) := by
      rw [htop]; trivial
    exact hmem
  let M : ℕ := 2 * e - 1
  let ψ : ((j : Fin M) → H j.1) →ₗ[ℂ] (z_R2 ⧸ I) :=
    { toFun := fun f => Ideal.Quotient.mk I (∑ j : Fin M, (f j).1)
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, SetLike.val_smul, ← Finset.smul_sum, RingHom.id_apply,
          ← Ideal.Quotient.mkₐ_eq_mk ℂ, map_smul] }
  have hψ_surj : Function.Surjective ψ := by
    intro y; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y; refine ⟨fun j => ⟨homogeneousComponent j.1 r, homogeneousComponent_mem _ _⟩, ?_⟩
    change Ideal.Quotient.mk I (∑ j : Fin M, homogeneousComponent j.1 r) = Ideal.Quotient.mk I r; rw [Fin.sum_univ_eq_sum_range (fun j => homogeneousComponent j r) M,
      Ideal.Quotient.eq]
    have hdiff : ∑ j ∈ Finset.range M, homogeneousComponent j r - r ∈
        idealOfVars (Fin 2) ℂ ^ M := by
      rw [mem_pow_idealOfVars_iff']; intro m hm; rw [coeff_sub, coeff_sum]; have hsum : ∑ j ∈ Finset.range M, coeff m (homogeneousComponent j r) = coeff m r := by
        rw [Finset.sum_eq_single m.degree]
        · simp [coeff_homogeneousComponent]
        · intro j _ hne; simp [coeff_homogeneousComponent, Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
      rw [hsum, sub_self]
    exact hpow hdiff
  have hfin : Module.Finite ℂ (z_R2 ⧸ I) := Module.Finite.of_surjective ψ hψ_surj
  have hker_mem : ∀ f : (j : Fin M) → H j.1, f ∈ LinearMap.ker ψ ↔ ∀ j, (f j).1 ∈ I := by
    intro f; change Ideal.Quotient.mk I (∑ j : Fin M, (f j).1) = 0 ↔ _; rw [Ideal.Quotient.eq_zero_iff_mem]; refine ⟨fun h j => ?_, fun h => Ideal.sum_mem _ fun j _ => h j⟩
    have hc := hI_homog h j.1; rw [map_sum, Finset.sum_eq_single j] at hc
    · rwa [homogeneousComponent_eq_self (f j).2] at hc
    · intro i _ hij; rw [homogeneousComponent_of_mem (f i).2, if_neg (Fin.val_ne_of_ne hij.symm)]
    · simp
  let eKer : ((j : Fin M) → Isub j.1) ≃ₗ[ℂ] LinearMap.ker ψ :=
    { toFun := fun f => ⟨fun j => (f j).1, (hker_mem _).mpr fun j => (f j).2⟩
      invFun := fun g j => ⟨g.1 j, (hker_mem g.1).mp g.2 j⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ; have : ∀ j : Fin M, Module.Finite ℂ (Isub j.1) := fun _ => inferInstance
  have : ∀ j : Fin M, Module.Free ℂ (Isub j.1) :=
    fun j => Module.Free.of_basis (Module.Basis.ofVectorSpace ℂ (Isub j.1))
  have hker_rk : Module.finrank ℂ (LinearMap.ker ψ) =
      ∑ j : Fin M, Module.finrank ℂ (Isub j.1) := by
    rw [← eKer.finrank_eq, Module.finrank_pi_fintype ℂ]
  rw [LinearMap.range_eq_top.mpr hψ_surj, Submodule.topEquiv.finrank_eq, hker_rk,
    Module.finrank_pi_fintype ℂ] at hrn
  have hsumH : ∑ j : Fin M, Module.finrank ℂ (H j.1) = ∑ j ∈ Finset.range M, (j + 1) := by
    refine (Finset.sum_congr rfl fun j _ => b_p j.1).trans ?_
    exact Fin.sum_univ_eq_sum_range (fun j => j + 1) M
  have hsumI : ∑ j : Fin M, Module.finrank ℂ (Isub j.1) =
      ∑ j ∈ Finset.range M, (if j < e then 0 else 2 * (j - e + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if j < e then 0 else 2 * (j - e + 1)) M]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hlt
    · exact hIsub_lt j.1 hlt
    · exact hIsub_mid j.1 (by omega) (by have := j.2; omega)
  rw [hsumH, hsumI] at hrn; exact ⟨hpow, hfin, Nat.add_right_cancel (hrn.trans (b_Q e he).symm)⟩
noncomputable def b_e (u : Fin 2 → ℂ) : z_R2 ≃ₐ[ℂ] z_R2 :=
  AlgEquiv.ofAlgHom
    (aeval fun i : Fin 2 => X i + C (u i))
    (aeval fun i : Fin 2 => X i - C (u i))
    (by ext i; simp)
    (by ext i; simp)
noncomputable def b_f (u : Fin 2 → ℂ) : Ideal (z_R2) :=
  Ideal.span (Set.range fun i : Fin 2 => (X i - C (u i) : z_R2))
noncomputable def b_c (p : z_P2) : Fin 2 → ℂ := ![p.rep 0 / p.rep 2, p.rep 1 / p.rep 2]
lemma b_D {U : z_R2} (hU : coeff 0 U ≠ 0) (N : ℕ) : ∃ V : z_R2, V * U - 1 ∈ idealOfVars (Fin 2) ℂ ^ N := by
  let c : ℂ := coeff 0 U
  let W : z_R2 := 1 - C c⁻¹ * U; have hW : W ∈ idealOfVars (Fin 2) ℂ := by
    simpa using (mem_pow_idealOfVars_iff' 1 W).mpr fun m hm => by
      have hd := b_j m; have hm0 : m = 0 := by ext i; fin_cases i <;> simp <;> omega
      subst hm0
      simp [W, c, inv_mul_cancel₀ hU]
  refine ⟨C c⁻¹ * ∑ t ∈ Finset.range N, W ^ t, ?_⟩
  have hgeom : (∑ t ∈ Finset.range N, W ^ t) * (1 - W) = 1 - W ^ N := by have := geom_sum_mul_neg W N; linear_combination this
  have h1W : 1 - W = C c⁻¹ * U := by simp [W]
  have heq : C c⁻¹ * (∑ t ∈ Finset.range N, W ^ t) * U - 1 = -(W ^ N) := by
    have : C c⁻¹ * (∑ t ∈ Finset.range N, W ^ t) * U =
        (∑ t ∈ Finset.range N, W ^ t) * (1 - W) := by rw [h1W]; ring
    rw [this, hgeom]; ring
  rw [heq]; exact Submodule.neg_mem _ (Ideal.pow_mem_pow hW N)
lemma b_K {m : ℕ} (hm : 1 ≤ m) {U q : z_R2} (hU0 : coeff 0 U ≠ 0) (hq : q.IsHomogeneous m) (N : ℕ) : Ideal.span {U * q, pderiv 0 (U * q), pderiv 1 (U * q)} ⊔ idealOfVars (Fin 2) ℂ ^ N = Ideal.span {pderiv 0 q, pderiv 1 q} ⊔ idealOfVars (Fin 2) ℂ ^ N := by
  obtain ⟨V, hVU⟩ := b_D hU0 N
  set K := idealOfVars (Fin 2) ℂ ^ N
  set L := Ideal.span {U * q, pderiv 0 (U * q), pderiv 1 (U * q)} ⊔ K
  set R0 := Ideal.span {q, pderiv 0 q, pderiv 1 q}; have hmem3 : ∀ {a b c x : z_R2},
      (x = a ∨ x = b ∨ x = c) → x ∈ Ideal.span ({a, b, c} : Set _) := by
    intro a b c x hx; exact Ideal.subset_span (by simpa using hx)
  have h1eq : L = R0 ⊔ K := by
    apply le_antisymm
    · refine sup_le (Ideal.span_le.mpr ?_) le_sup_right
      intro r hr; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr; rcases hr with rfl | rfl | rfl
      · exact Ideal.mem_sup_left (Ideal.mul_mem_left R0 U (hmem3 (Or.inl rfl)))
      · rw [pderiv_mul]; exact Ideal.mem_sup_left (R0.add_mem
          (Ideal.mul_mem_left R0 _ (hmem3 (Or.inl rfl)))
          (Ideal.mul_mem_left R0 U (hmem3 (Or.inr (Or.inl rfl)))))
      · rw [pderiv_mul]; exact Ideal.mem_sup_left (R0.add_mem
          (Ideal.mul_mem_left R0 _ (hmem3 (Or.inl rfl)))
          (Ideal.mul_mem_left R0 U (hmem3 (Or.inr (Or.inr rfl)))))
    · have hqL : q ∈ L := by
        have h1m : V * (U * q) ∈ L := Ideal.mem_sup_left (Ideal.mul_mem_left _ V (hmem3 (Or.inl rfl)))
        have h2m : (V * U - 1) * q ∈ L := Ideal.mem_sup_right (Ideal.mul_mem_right q K hVU)
        convert L.sub_mem h1m h2m using 1; ring
      have hpdL : ∀ j : Fin 2, pderiv j q ∈ L := fun j => by
        have hgen : pderiv j (U * q) ∈ L := Ideal.mem_sup_left (by
          fin_cases j
          · exact hmem3 (Or.inr (Or.inl rfl))
          · exact hmem3 (Or.inr (Or.inr rfl)))
        have hUpd : U * pderiv j q ∈ L := by
          convert L.sub_mem hgen (Ideal.mul_mem_left L (pderiv j U) hqL) using 1
          rw [pderiv_mul]; ring
        convert L.sub_mem (Ideal.mul_mem_left L V hUpd)
          (Ideal.mem_sup_right (Ideal.mul_mem_right (pderiv j q) K hVU)) using 1
        ring
      refine sup_le (Ideal.span_le.mpr ?_) le_sup_right
      intro r hr; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr; rcases hr with rfl | rfl | rfl
      · exact hqL
      · exact hpdL 0
      · exact hpdL 1
  have h2eq : R0 = Ideal.span {pderiv 0 q, pderiv 1 q} := by
    set P := Ideal.span ({pderiv 0 q, pderiv 1 q} : Set (z_R2)); have hp0 : pderiv 0 q ∈ P := Ideal.subset_span (Set.mem_insert _ _); have hp1 : pderiv 1 q ∈ P := Ideal.subset_span (Set.mem_insert_of_mem _ rfl); have hqP : q ∈ P := by
      have heq := hq.sum_X_mul_pderiv; rw [Fin.sum_univ_two, nsmul_eq_mul, ← C_eq_coe_nat] at heq; have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hqr : q = C (m : ℂ)⁻¹ * (X 0 * pderiv 0 q + X 1 * pderiv 1 q) := by
        rw [heq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hm0, map_one, one_mul]
      rw [hqr]; exact Ideal.mul_mem_left P _ (P.add_mem (Ideal.mul_mem_left P _ hp0)
        (Ideal.mul_mem_left P _ hp1))
    apply le_antisymm
    · refine Ideal.span_le.mpr fun r hr => ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr; rcases hr with rfl | rfl | rfl
      · exact hqP
      · exact hp0
      · exact hp1
    · refine Ideal.span_le.mpr fun r hr => ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr; rcases hr with rfl | rfl
      · exact hmem3 (Or.inr (Or.inl rfl))
      · exact hmem3 (Or.inr (Or.inr rfl))
  rw [h1eq, h2eq]
lemma b_E {ι : Type*} [DecidableEq ι] (Z : Finset ι) (hZ : 1 ≤ Z.card) (b : ι → (Fin 2 → ℂ)) (hb1 : ∀ i ∈ Z, b i ≠ 0) (hb2 : ∀ i ∈ Z, ∀ j ∈ Z, i ≠ j → ∀ c : ℂ, b i ≠ c • b j) : let q : z_R2 := ∏ i ∈ Z, (C (b i 0) * X 0 + C (b i 1) * X 1)
    ∀ v : Fin 2 → ℂ, v ≠ 0 → aeval v (pderiv 0 q) = 0 → aeval v (pderiv 1 q) ≠ 0 := by
  intro q v hv hv0 hv1
  let ell : ι → z_R2 := fun i => C (b i 0) * X 0 + C (b i 1) * X 1
  have hev : ∀ i, aeval v (ell i) = b i 0 * v 0 + b i 1 * v 1 := fun i => by simp [ell]
  have hqh : q.IsHomogeneous Z.card := by
    have hpr := IsHomogeneous.prod Z ell (fun _ => 1) fun i _ =>
      ((isHomogeneous_X ℂ (0 : Fin 2)).C_mul (b i 0)).add
        ((isHomogeneous_X ℂ (1 : Fin 2)).C_mul (b i 1))
    simpa using hpr
  have heq0 := hqh.sum_X_mul_pderiv; rw [Fin.sum_univ_two, nsmul_eq_mul] at heq0; have heul := congr_arg (aeval v) heq0; simp only [Fin.isValue, map_add, map_mul, aeval_X, hv0, hv1, mul_zero, add_zero,
    map_natCast] at heul
  have hqp : aeval v q = ∏ i ∈ Z, (b i 0 * v 0 + b i 1 * v 1) := by change aeval v (∏ i ∈ Z, ell i) = _; simp [map_prod, hev]
  rw [hqp] at heul; have hm0 : (Z.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); obtain ⟨i₀, hi₀Z, hi₀v⟩ :=
    Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp heul.symm).resolve_left hm0)
  have hrest : ∀ j ∈ Z, j ≠ i₀ → b j 0 * v 0 + b j 1 * v 1 ≠ 0 := by
    intro j hjZ hji hjv; have hdet : b i₀ 0 * b j 1 = b i₀ 1 * b j 0 := by
      by_cases hvx : v 0 ≠ 0
      · exact mul_left_cancel₀ hvx (by linear_combination b j 1 * hi₀v - b i₀ 1 * hjv)
      · have hvx0 : v 0 = 0 := not_not.mp hvx; have hvy : v 1 ≠ 0 := fun h => hv (funext fun r => by fin_cases r <;> assumption)
        exact mul_left_cancel₀ hvy (by linear_combination b i₀ 0 * hjv - b j 0 * hi₀v)
    obtain ⟨r, hr⟩ := Function.ne_iff.mp (hb1 j hjZ); refine hb2 i₀ hi₀Z j hjZ hji.symm (b i₀ r / b j r) (funext fun s => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hr]
    fin_cases s <;> fin_cases r <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
    · exact hdet
    · exact hdet.symm
  have hpr_ne : ∏ j ∈ Z.erase i₀, (b j 0 * v 0 + b j 1 * v 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj =>
      hrest j (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1
  refine hb1 i₀ hi₀Z (funext fun k => ?_)
  have hk : aeval v (pderiv k (∏ i ∈ Z, ell i)) = 0 := by
    match k with
    | ⟨0, _⟩ => exact hv0
    | ⟨1, _⟩ => exact hv1
  rw [b_P, map_sum, Finset.sum_eq_single i₀] at hk
  · rw [map_mul, map_prod] at hk; have hpdl : pderiv k (ell i₀) = C (b i₀ k) := by
      change pderiv k (C (b i₀ 0) * X 0 + C (b i₀ 1) * X 1) = C (b i₀ k); rw [map_add, pderiv_C_mul, pderiv_C_mul]
      fin_cases k <;> simp
    have hprk : ∏ j ∈ Z.erase i₀, aeval v (ell j) =
        ∏ j ∈ Z.erase i₀, (b j 0 * v 0 + b j 1 * v 1) := Finset.prod_congr rfl fun j _ => hev j
    rw [hpdl, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, hprk] at hk; exact (mul_eq_zero.mp hk).resolve_right hpr_ne
  · intro i _ hii₀; rw [map_mul, map_prod, Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨hii₀.symm, hi₀Z⟩) (by rw [hev]; exact hi₀v), mul_zero]
  · exact fun hnot => absurd hi₀Z hnot
lemma b_T {d : ℕ} (hd : 1 ≤ d) (a : Fin d → (Fin 3 → ℂ)) (h1 : ∀ i, a i ≠ 0) (h2 : ∀ i j, i ≠ j → ∀ c : ℂ, a i ≠ c • a j) {p : z_P2} (hp : p ∈ b_g a) (hp2 : p.rep 2 ≠ 0) {N : ℕ} (hN : 2 * (mult a p - 1) - 1 ≤ N) : Module.Finite ℂ (z_R2 ⧸ (b_h a ⊔ b_f (b_c p) ^ N)) ∧ Module.finrank ℂ (z_R2 ⧸ (b_h a ⊔ b_f (b_c p) ^ N)) = (mult a p - 1) ^ 2 := by
  classical
  set u := b_c p
  set m := mult a p; have hm2 : 2 ≤ m := hp; have hshift_max : Ideal.map (b_e u).toRingHom (b_f u) = idealOfVars (Fin 2) ℂ := by
    rw [b_f, Ideal.map_span, idealOfVars]; congr 1
    ext r
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]; refine exists_congr fun i => ?_
    change b_e u (X i - C (u i)) = r ↔ X i = r
    simp [b_e]
  let Jloc : Ideal (z_R2) := Ideal.map (b_e u).toRingHom (b_h a)
  have hmap_sup : Ideal.map (b_e u).toRingHom (b_h a ⊔ b_f u ^ N) =
      Jloc ⊔ idealOfVars (Fin 2) ℂ ^ N := by
    rw [Ideal.map_sup, Ideal.map_pow, hshift_max]
  set f := defEq a
  set g : z_R2 := b_e u (b_a f); have hpd_g : ∀ j : Fin 2, pderiv j g = b_e u (b_a (pderiv j.castSucc f)) := by
    intro j; have hd1 : pderiv j (b_a f) = b_a (pderiv j.castSucc f) := by
      rw [b_a, b_C, z_f3]
      fin_cases j <;> simp
    have hd2 : pderiv j (b_e u (b_a f)) = b_e u (pderiv j (b_a f)) := by
      change pderiv j (aeval (fun i : Fin 2 => X i + C (u i)) (b_a f)) = _
      rw [b_C, Fin.sum_univ_two]
      fin_cases j <;> simp [b_e]
    rw [hd2, hd1]
  have hJloc : Jloc = Ideal.span {g, pderiv 0 g, pderiv 1 g} := by
    have hJspan : Jloc = Ideal.span
        (Set.range fun k : Fin 3 => b_e u (b_a (pderiv k f))) := by
      change Ideal.map (b_e u).toRingHom (b_h a) = _; rw [b_N, Ideal.map_span, ← Set.range_comp]; rfl
    have he0 := euler_defEq a h1; rw [z_f3, Algebra.smul_def, algebraMap_eq] at he0; have heul : (X 0 + C (u 0)) * b_e u (b_a (pderiv 0 f)) +
        (X 1 + C (u 1)) * b_e u (b_a (pderiv 1 f)) +
        b_e u (b_a (pderiv 2 f)) = C (d : ℂ) * g := by
      have h := congr_arg (fun r => b_e u (b_a r)) he0
      simp only [map_add, map_mul] at h; have hx0 : b_e u (b_a (X 0)) = X 0 + C (u 0) := by simp [b_a, b_e]
      have hx1 : b_e u (b_a (X 1)) = X 1 + C (u 1) := by simp [b_a, b_e]
      have hx2 : b_e u (b_a (X 2)) = 1 := by simp [b_a, b_e]
      have hcd : b_e u (b_a (C (d : ℂ))) = C (d : ℂ) := by simp [b_a, b_e]
      simpa only [hx0, hx1, hx2, hcd, one_mul, f, g] using h
    set g₀ := b_e u (b_a (pderiv 0 f))
    set g₁ := b_e u (b_a (pderiv 1 f))
    set g₂ := b_e u (b_a (pderiv 2 f)); have hpg0 : pderiv 0 g = g₀ := hpd_g 0; have hpg1 : pderiv 1 g = g₁ := hpd_g 1; have hg0m : g₀ ∈ Ideal.span ({g, g₀, g₁} : Set _) :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hg1m : g₁ ∈ Ideal.span ({g, g₀, g₁} : Set _) := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have hgm : g ∈ Ideal.span ({g, g₀, g₁} : Set _) := Ideal.subset_span (Set.mem_insert _ _)
    rw [hJspan, hpg0, hpg1]; apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact hg0m
      · exact hg1m
      · change g₂ ∈ Ideal.span {g, g₀, g₁}; have hg₂ : g₂ = C (d : ℂ) * g - (X 0 + C (u 0)) * g₀ - (X 1 + C (u 1)) * g₁ := by
          linear_combination heul
        rw [hg₂]; exact Ideal.sub_mem _
          (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hgm) (Ideal.mul_mem_left _ _ hg0m))
          (Ideal.mul_mem_left _ _ hg1m)
    · rw [Ideal.span_le]; intro r hr; rcases hr with rfl | rfl | rfl
      · have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); have hg : g = C (d : ℂ)⁻¹ * ((X 0 + C (u 0)) * g₀ + (X 1 + C (u 1)) * g₁ + g₂) := by
          calc g = C (d : ℂ)⁻¹ * (C (d : ℂ) * g) := by
                rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hd0, map_one, one_mul]
            _ = _ := by rw [← heul]
        rw [hg]; refine Ideal.mul_mem_left _ _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_)
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)
        · exact Ideal.subset_span ⟨2, rfl⟩
      · exact Ideal.subset_span ⟨0, rfl⟩
      · exact Ideal.subset_span ⟨1, rfl⟩
  let Z : Finset (Fin d) := Finset.univ.filter fun i => a i ⬝ᵥ p.rep = 0
  have hZcard : Z.card = m := rfl
  let ell : Fin d → z_R2 := fun i => C (a i 0) * X 0 + C (a i 1) * X 1
  let cst : Fin d → ℂ := fun i => a i 0 * u 0 + a i 1 * u 1 + a i 2
  have hcst_eq : ∀ i : Fin d, cst i = (p.rep 2)⁻¹ * (a i ⬝ᵥ p.rep) := by intro i; simp only [cst, u, b_c, dotProduct, z_f3]; change a i 0 * (p.rep 0 / p.rep 2) + a i 1 * (p.rep 1 / p.rep 2) + a i 2 = _; symm; rw [inv_mul_eq_div, div_eq_iff hp2, add_mul, add_mul, mul_assoc (a i 0), div_mul_cancel₀ _ hp2, mul_assoc (a i 1), div_mul_cancel₀ _ hp2]
  let q : z_R2 := ∏ i ∈ Z, ell i
  let U : z_R2 :=
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => ¬ a i ⬝ᵥ p.rep = 0), (ell i + C (cst i))
  have hg_eq : g = U * q := by
    have hfac : ∀ i : Fin d,
        b_e u (b_a (lineForm (a i))) = ell i + C (cst i) := by
      intro i; change aeval (fun j : Fin 2 => X j + C (u j))
        (b_a (lineForm (a i))) = _
      simp only [lineForm, z_f3, b_a, map_add, map_mul,
        aeval_C, algebraMap_eq, aeval_X, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_one, ell, cst, map_add, map_mul]
      ring
    have hprod : g = ∏ i : Fin d, (ell i + C (cst i)) := by simp [g, f, defEq, map_prod, hfac]
    rw [hprod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => a i ⬝ᵥ p.rep = 0),
      mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi0 : a i ⬝ᵥ p.rep = 0 := (Finset.mem_filter.mp hi).2
    simp [hcst_eq i, hi0]
  have hU0 : coeff 0 U ≠ 0 := by
    have hev : coeff 0 U = aeval (0 : Fin 2 → ℂ) U := by
      change constantCoeff U = (aeval (0 : Fin 2 → ℂ)).toRingHom U; refine RingHom.congr_fun ?_ U
      apply ringHom_ext <;> simp
    rw [hev, map_prod]; refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    have hine : a i ⬝ᵥ p.rep ≠ 0 := (Finset.mem_filter.mp hi).2; have hci : cst i ≠ 0 := by rw [hcst_eq]; exact mul_ne_zero (inv_ne_zero hp2) hine
    simpa [ell] using hci
  have hq_hom : q.IsHomogeneous m := by
    have hpr := IsHomogeneous.prod Z ell (fun _ => 1) fun i _ =>
      ((isHomogeneous_X ℂ (0 : Fin 2)).C_mul (a i 0)).add
        ((isHomogeneous_X ℂ (1 : Fin 2)).C_mul (a i 1))
    have hsum : ∑ _i ∈ Z, (1 : ℕ) = m := by rw [Finset.sum_const, smul_eq_mul, mul_one, hZcard]
    rwa [hsum] at hpr
  let Mpow := idealOfVars (Fin 2) ℂ ^ N; have hJsup : Jloc ⊔ Mpow = Ideal.span {pderiv 0 q, pderiv 1 q} ⊔ Mpow := by
    rw [hJloc, hg_eq]; exact b_K (by omega) hU0 hq_hom N
  have hq0_hom : (pderiv 0 q).IsHomogeneous (m - 1) := hq_hom.pderiv; have hq1_hom : (pderiv 1 q).IsHomogeneous (m - 1) := hq_hom.pderiv; have hcst0 : ∀ i ∈ Z, a i 2 = -(a i 0 * u 0 + a i 1 * u 1) := fun i hi => by
    have h0 : cst i = 0 := by rw [hcst_eq, (Finset.mem_filter.mp hi).2, mul_zero]
    dsimp only [cst] at h0; linear_combination h0
  have hno : ∀ v : Fin 2 → ℂ, v ≠ 0 → aeval v (pderiv 0 q) = 0 → aeval v (pderiv 1 q) ≠ 0 :=
    b_E Z (by omega) (fun i r => a i r.castSucc)
      (fun i hi h0 => h1 i (funext fun r => by
        have h00 : a i 0 = 0 := congr_fun h0 0; have h01 : a i 1 = 0 := congr_fun h0 1
        fin_cases r
        · exact h00
        · exact h01
        · simp [hcst0 i hi, h00, h01]))
      (fun i hi j hj hij c hc => h2 i j hij c (funext fun r => by
        have hc0 : a i 0 = c * a j 0 := congr_fun hc 0; have hc1 : a i 1 = c * a j 1 := congr_fun hc 1; simp only [Pi.smul_apply, smul_eq_mul]
        fin_cases r
        · exact hc0
        · exact hc1
        · simp only [Fin.isValue, Fin.reduceFinMk, hcst0 i hi, hcst0 j hj, hc0, hc1]; ring))
  obtain ⟨hpow, hfin, hrk⟩ := b_A (e := m - 1) (by omega) hq0_hom hq1_hom hno
  have hMle : Mpow ≤ Ideal.span {pderiv 0 q, pderiv 1 q} := (Ideal.pow_le_pow_right hN).trans hpow
  have hJeq : Jloc ⊔ Mpow = Ideal.span {pderiv 0 q, pderiv 1 q} := by rw [hJsup, sup_eq_left.mpr hMle]
  let eAlg : (z_R2 ⧸ (b_h a ⊔ b_f u ^ N)) ≃ₐ[ℂ]
      (z_R2 ⧸ Ideal.span {pderiv 0 q, pderiv 1 q}) :=
    Ideal.quotientEquivAlg _ _ (b_e u) (hmap_sup.trans hJeq).symm
  exact ⟨Module.Finite.equiv eAlg.symm.toLinearEquiv, eAlg.toLinearEquiv.finrank_eq.trans hrk⟩
lemma b_L {A ι : Type*} [CommRing A] [DecidableEq ι] (J : Ideal A) (F : Finset ι) (I : ι → Ideal A) (hcop : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → IsCoprime (I x) (I y)) : (⨅ x ∈ F, (J ⊔ I x)) ≤ J ⊔ ∏ x ∈ F, I x := by
  induction F using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert a s ha ih =>
    rw [Finset.iInf_insert, Finset.prod_insert ha]; have hih := ih (fun x hx y hy hxy =>
      hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
    have hcop_prod : IsCoprime (I a) (∏ x ∈ s, I x) :=
      IsCoprime.prod_right fun x hx =>
        hcop a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx)
          (fun h => ha (h ▸ hx))
    have hsup_top : (J ⊔ I a) ⊔ (J ⊔ ∏ x ∈ s, I x) = ⊤ := by rw [eq_top_iff, ← Ideal.isCoprime_iff_sup_eq.mp hcop_prod]; exact sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right)
    refine (inf_le_inf_left (J ⊔ I a) hih).trans ?_
    rw [← Ideal.mul_eq_inf_of_coprime hsup_top, Ideal.mul_le]; intro u hu v hv; rcases Submodule.mem_sup.mp hu with ⟨j₁, hj₁, i₁, hi₁, rfl⟩
    rcases Submodule.mem_sup.mp hv with ⟨j₂, hj₂, i₂, hi₂, rfl⟩
    have : (j₁ + i₁) * (j₂ + i₂) = (j₁ * (j₂ + i₂) + i₁ * j₂) + i₁ * i₂ := by ring
    rw [this]; exact Submodule.add_mem_sup
      (J.add_mem (J.mul_mem_right _ hj₁) (J.mul_mem_left _ hj₂))
      (Ideal.mul_mem_mul hi₁ hi₂)
lemma b_M {d : ℕ} (hd : 1 ≤ d) (a : Fin d → (Fin 3 → ℂ)) (h1 : ∀ i, a i ≠ 0) (h2 : ∀ i j, i ≠ j → ∀ c : ℂ, a i ≠ c • a j) (hs : (b_g a).Finite) (hnoinf : ∀ p ∈ b_g a, p.rep 2 ≠ 0) : Module.Finite ℂ (z_R2 ⧸ b_h a) ∧ Module.finrank ℂ (z_R2 ⧸ b_h a) = ∑ p ∈ hs.toFinset, (mult a p - 1) ^ 2 := by
  classical
  set F := hs.toFinset; have hprod_rad : ∏ p ∈ F, b_f (b_c p) ≤ (b_h a).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]; intro r hr u hu
    let x : Fin 3 → ℂ := ![u 0, u 1, 1]; have hx0 : x ≠ 0 := fun h => one_ne_zero (congr_fun h 2)
    have hcomp : ∀ q : z_R3, aeval u (b_a q) = aeval x q := by
      intro q; have hc : (aeval u).comp b_a = aeval x := by
        ext i; fin_cases i <;> simp [b_a, x]
      exact AlgHom.congr_fun hc q
    have hjac : ∀ k : Fin 3, aeval x (pderiv k (defEq a)) = 0 := by intro k; rw [← hcomp]; exact hu _ (Ideal.mem_map_of_mem b_a.toRingHom (Ideal.subset_span ⟨k, rfl⟩))
    let p := Projectivization.mk ℂ x hx0; have hpF : p ∈ F := hs.mem_toFinset.mpr (by
      change 2 ≤ mult a p; rw [b_G a hx0]; exact (b_o hd a h1 x).mp hjac)
    have haff : b_c p = u := by
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x hx0; have hc2 : p.rep 2 = (c : ℂ) := by
        have := congr_fun hc.symm 2; simpa [p, x, Units.smul_def] using this
      have hc0 : p.rep 0 = (c : ℂ) * u 0 := by have := congr_fun hc.symm 0; simpa [p, x, Units.smul_def] using this
      have hc1 : p.rep 1 = (c : ℂ) * u 1 := by have := congr_fun hc.symm 1; simpa [p, x, Units.smul_def] using this
      ext i; fin_cases i <;> simp [b_c, hc0, hc1, hc2, c.ne_zero]
    have hrm : r ∈ b_f (b_c p) := (Ideal.prod_le_inf.trans (Finset.inf_le hpF)) hr
    rw [← haff]; have hvan : b_f (b_c p) ≤ vanishingIdeal ℂ {b_c p} := by
      rw [b_f, Ideal.span_le]; rintro _ ⟨i, rfl⟩ y hy; rw [Set.mem_singleton_iff.mp hy, map_sub, aeval_X, aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact hvan hrm _ rfl
  obtain ⟨N₀, hN₀⟩ := b_m hprod_rad
  let N : ℕ := max N₀ (2 * d); have hprod_le : ∏ p ∈ F, b_f (b_c p) ^ N ≤ b_h a := by
    refine (Finset.prod_le_prod' fun p _ =>
      Ideal.pow_le_pow_right (le_max_left N₀ (2 * d))).trans ?_
    rwa [Finset.prod_pow]
  have haff_inj : ∀ p ∈ F, ∀ q ∈ F, b_c p = b_c q → p = q := by
    intro p hp q hq heq; have hp2 : p.rep 2 ≠ 0 := hnoinf p (hs.mem_toFinset.mp hp); have hq2 : q.rep 2 ≠ 0 := hnoinf q (hs.mem_toFinset.mp hq); rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff']; refine ⟨p.rep 2 / q.rep 2, funext fun i => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]; have h0 : p.rep 0 / p.rep 2 = q.rep 0 / q.rep 2 := congr_fun heq 0; have h1 : p.rep 1 / p.rep 2 = q.rep 1 / q.rep 2 := congr_fun heq 1
    fin_cases i
    · calc p.rep 2 / q.rep 2 * q.rep 0 = p.rep 2 * (q.rep 0 / q.rep 2) := by ring
        _ = p.rep 2 * (p.rep 0 / p.rep 2) := by rw [← h0]
        _ = p.rep 0 := mul_div_cancel₀ _ hp2
    · calc p.rep 2 / q.rep 2 * q.rep 1 = p.rep 2 * (q.rep 1 / q.rep 2) := by ring
        _ = p.rep 2 * (p.rep 1 / p.rep 2) := by rw [← h1]
        _ = p.rep 1 := mul_div_cancel₀ _ hp2
    · exact div_mul_cancel₀ _ hq2
  have hcop_max : ∀ p ∈ F, ∀ q ∈ F, p ≠ q →
      IsCoprime (b_f (b_c p) ^ N) (b_f (b_c q) ^ N) := by
    intro p hp q hq hpq; apply IsCoprime.pow
    rw [Ideal.isCoprime_iff_sup_eq]; have hne : b_c p ≠ b_c q := fun h => hpq (haff_inj p hp q hq h)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne; have hsub : C (b_c q i - b_c p i) ∈
        b_f (b_c p) ⊔ b_f (b_c q) := by
      have : (C (b_c q i - b_c p i) : z_R2) =
          (X i - C (b_c p i)) - (X i - C (b_c q i)) := by simp [map_sub]
      rw [this]; exact Submodule.sub_mem _
        (Submodule.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
        (Submodule.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
    have hdiff : b_c q i - b_c p i ≠ 0 := sub_ne_zero.mpr hi.symm; rw [Ideal.eq_top_iff_one]; have h1 := Ideal.mul_mem_left _ (C (b_c q i - b_c p i)⁻¹) hsub; rwa [← map_mul, inv_mul_cancel₀ hdiff, map_one] at h1
  let fam : F → Ideal (z_R2) := fun p =>
    b_h a ⊔ b_f (b_c p.1) ^ N
  have hinf : (⨅ p : F, fam p) = b_h a := by
    apply le_antisymm
    · rw [iInf_subtype]; exact (b_L (b_h a) F _ hcop_max).trans
        (sup_le le_rfl hprod_le)
    · exact le_iInf fun _ => le_sup_left
  have hpair : Pairwise (Function.onFun IsCoprime fam) := by intro p q hpq; have hc := hcop_max p.1 p.2 q.1 q.2 (Subtype.coe_ne_coe.mpr hpq); rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]; rw [Ideal.isCoprime_iff_sup_eq] at hc; rw [eq_top_iff, ← hc]; exact sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right)
  let rEq := (Ideal.quotientEquivAlgOfEq ℂ hinf.symm).toRingEquiv.trans
    (Ideal.quotientInfRingEquivPiQuotient fam hpair)
  let lEq : (z_R2 ⧸ b_h a) ≃ₗ[ℂ] ((p : F) → z_R2 ⧸ fam p) :=
    { rEq with
      map_smul' := fun c y => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y; ext p
        change Ideal.Quotient.mk (fam p) (c • r) = c • Ideal.Quotient.mk (fam p) r; rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, map_smul, Ideal.Quotient.mkₐ_eq_mk ℂ] }
  have hloc : ∀ p : F, Module.Finite ℂ (z_R2 ⧸ fam p) ∧
      Module.finrank ℂ (z_R2 ⧸ fam p) =
        (mult a p.1 - 1) ^ 2 := by
    intro p; have hmd : mult a p.1 ≤ d := by
      unfold mult
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hNp : 2 * (mult a p.1 - 1) - 1 ≤ N := le_trans (by omega) (le_max_right N₀ (2 * d))
    exact b_T hd a h1 h2 (hs.mem_toFinset.mp p.2)
      (hnoinf p.1 (hs.mem_toFinset.mp p.2)) hNp
  have : ∀ p : F, Module.Finite ℂ (z_R2 ⧸ fam p) := fun p => (hloc p).1
  refine ⟨Module.Finite.equiv lEq.symm, ?_⟩
  rw [lEq.finrank_eq, Module.finrank_pi_fintype]
  simp_rw [fun p : F => (hloc p).2]
  exact Finset.sum_coe_sort F (fun p => (mult a p - 1) ^ 2)
theorem saturated_codim_eventually_eq_totalTjurina
    {d : ℕ} (hd : 3 ≤ d) (a : Fin d → (Fin 3 → ℂ)) (ha : IsEssArr a) :
    ∃ tau : ℕ, (tau : ℤ) = OMA.S_arxiv_1803_05386.totalTjurina a ∧
      ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
        Module.finrank ℂ
          (OMA.S_arxiv_1803_05386.gradedPiece
            (OMA.S_arxiv_1803_05386.saturatedJacobianIdeal a) k) + tau =
          Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ k) := by
  obtain ⟨a', ha', hnoinf, htau, hfr⟩ := b_U a ha; have hd1 : 1 ≤ d := by omega
  have hs' := b_w a' ha'.1 ha'.2.1; obtain ⟨hfin, hrk⟩ := b_M hd1 a' ha'.1 ha'.2.1 hs' hnoinf; obtain ⟨K₀, hK₀⟩ := b_u hd1 a' ha'.1 hnoinf hfin; refine ⟨Module.finrank ℂ (z_R2 ⧸ b_h a'), ?_, K₀, fun k hk => ?_⟩
  · rw [hrk, b_n a' hs', htau]
  · rw [← hfr k]; exact hK₀ k hk
end
section
open MvPolynomial OMA.S_arxiv_1803_05386 Finset Submodule
open Module (finrank finrank_pos_iff finrank_eq_card_basis)
open Ideal (mem_span_singleton_sup mem_span_range_iff_exists_fun mem_map_of_mem mul_mem_left mul_mem_right)
open Matrix (mulVec mulVec_mulVec det_fin_three nonsing_inv_mul mul_nonsing_inv one_mulVec mulVec_zero)
open Polynomial (natDegree_C_mul leadingCoeff_ne_zero modByMonic_add_div degree_modByMonic_lt
 degree_eq_natDegree map_injective)
open Fin (sum_univ_three sum_univ_two prod_univ_two)
open Module.End (mem_eigenspace_iff exists_eigenvalue)
open IsLocalization (integerNormalization integerNormalization_spec)
open Submodule.Quotient (mk_surjective mk_sub mk_smul)
open scoped BigOperators Matrix
abbrev c_c := z_R3
abbrev c_k := z_R2
abbrev c_u := z_M3
abbrev c_A (d : ℕ) := Fin d → (Fin 3 → ℂ)
abbrev s3_H (σ : Type*) := homogeneousSubmodule σ ℂ
abbrev c_h := homogeneousSubmodule (Fin 3) ℂ
abbrev c_b := homogeneousSubmodule (Fin 2) ℂ
noncomputable abbrev c_d := gradedPiece
noncomputable abbrev c_i {σ : Type*} (n : ℕ) := homogeneousComponent (R := ℂ) (σ := σ) n
abbrev c_l {σ : Type*} (i : σ) := isHomogeneous_X ℂ i
abbrev c_J := @pderiv_defEq_isHomogeneous
abbrev c_Y := @Quotient.mk_eq_zero
abbrev c_al := @Submodule.Quotient.mk
abbrev c_p {α : Type*} [CommSemiring α] {s : Set α} := Ideal.subset_span (α := α) (s := s)
abbrev c_w {σ : Type*} := homogeneousComponent_isHomogeneous (R := ℂ) (σ := σ)
abbrev c_r {α : Type*} [CommSemiring α] {x y z : α} := Ideal.mem_span_pair (x := x) (y := y) (z := z)
abbrev c_s {α : Type*} [CommSemiring α] (a b : α) : Ideal α := Ideal.span ({a, b} : Set α)
lemma s3_F {R : Type*} [CommSemiring R] (φ : c_c →+* R) {a b p : c_c} (h : p ∈ c_s a b) :
 φ p ∈ c_s (φ a) (φ b) := by simpa [Ideal.map_span, Set.image_pair] using mem_map_of_mem φ h
abbrev c_v {I : Ideal c_c} {a g : c_c} : g ∈ I.colon ({a} : Set c_c) ↔ g * a ∈ I := mem_colon_singleton
noncomputable def c_z {d : ℕ} (a : c_A d) : Ideal c_c := (c_s (pderiv 0 (defEq a)) (pderiv 1 (defEq a))).colon ({pderiv 2 (defEq a)} : Set c_c)
def s3_T {d : ℕ} (a : c_A d) (t : ℕ) : Prop := ∃ K₀, ∀ k, K₀ ≤ k → finrank ℂ (c_d (saturatedJacobianIdeal a) k) + t = finrank ℂ (c_h k)
def c_n {α : Type*} [CommRing α] (u v : Fin 3 → α) : Fin 3 → α := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]
noncomputable def c_f : c_c →ₐ[ℂ] c_k := aeval ![X 0, X 1, 0]
noncomputable def c_E : c_k →ₐ[ℂ] c_c := aeval ![X 0, X 1]
noncomputable def c_m {σ : Type*} (g : MvPolynomial σ ℂ)
 (V : Submodule ℂ (MvPolynomial σ ℂ)) : Submodule ℂ (MvPolynomial σ ℂ) := V.map (LinearMap.mulLeft ℂ g)
lemma c_M {d : Fin 2 →₀ ℕ} {m : ℕ} (h : (Finsupp.weight 1 : (Fin 2 →₀ ℕ) →+ ℕ) d = m) :
 d 0 + d 1 = m := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype, sum_univ_two] using h
lemma c_o {σ : Type*} {p q : MvPolynomial σ ℂ} {a b c : ℕ} (hp : p.IsHomogeneous a) (hq : q.IsHomogeneous b) (hc : a + b = c) : (p * q).IsHomogeneous c := hc ▸ hp.mul hq
lemma c_B {σ : Type*} (i : σ) (k : ℕ) : (X i ^ k : MvPolynomial σ ℂ).IsHomogeneous k := by simpa using (c_l i).pow k
lemma c_K {σ : Type*} (c : ℂ) {p : MvPolynomial σ ℂ} {k : ℕ} (hp : p.IsHomogeneous k) :
 (C c * p).IsHomogeneous k := (zero_add k) ▸ (isHomogeneous_C σ c).mul hp
lemma c_ag {σ τ : Type*} {v : σ → MvPolynomial τ ℂ} (hv : ∀ i, (v i).IsHomogeneous 1) {p : MvPolynomial σ ℂ} {k : ℕ} (hp : p.IsHomogeneous k) : (aeval v p).IsHomogeneous k := (one_mul k) ▸ hp.aeval v hv
lemma c_G {σ : Type*} {g : MvPolynomial σ ℂ} (hg : g ≠ 0) (V : Submodule ℂ (MvPolynomial σ ℂ)) : finrank ℂ (c_m g V) = finrank ℂ V :=
 (equivMapOfInjective (LinearMap.mulLeft ℂ g) (fun _ _ => mul_left_cancel₀ hg) V).symm.finrank_eq
lemma s3_e {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
 (f : V → W) (g : W → V) (l : ∀ x, g (f x) = x) (r : ∀ y, f (g y) = y)
 (a : ∀ x y, f (x + y) = f x + f y) (s : ∀ (c : ℂ) x, f (c • x) = c • f x) :
 finrank ℂ V = finrank ℂ W := LinearEquiv.finrank_eq ⟨⟨⟨f, a⟩, s⟩, g, l, r⟩
lemma c_0 {V : Type*} [AddCommGroup V] [Module ℂ V] {A B : Submodule ℂ V} (h : A ≤ B) : finrank ℂ (A.comap B.subtype) = finrank ℂ A :=
 s3_e (fun x => ⟨x.1.1, x.2⟩) (fun y => ⟨⟨y.1, h y.2⟩, y.2⟩) (fun _ => rfl) (fun _ => rfl)
  (fun _ => fun _ => rfl) (fun _ _ => rfl)
noncomputable def c_ah (σ : Type*) (k : ℕ) : Module.Basis {s : σ →₀ ℕ // s.degree = k} ℂ (s3_H σ k) :=
 (Module.Basis.span ((basisMonomials σ ℂ).linearIndependent.comp Subtype.val Subtype.val_injective)).map
  (LinearEquiv.ofEq _ _ <| by
   change _ = homogeneousSubmodule σ ℂ k; rw [homogeneousSubmodule_eq_finsupp_supported, AddMonoidAlgebra.supported_eq_span_single]; exact congr_arg _ (by ext; simp [Set.mem_image]; rfl))
lemma c_x (σ : Type*) [Fintype σ] (k : ℕ) : Module.Finite ℂ (s3_H σ k) := by
 classical
 have : Finite {s : σ →₀ ℕ // s.degree = k} := Set.Finite.to_subtype <|
  ((Set.Finite.pi fun _ : σ => Set.finite_le_nat k).preimage DFunLike.coe_injective.injOn).subset
   fun s hs i _ => (Finsupp.degree_eq_sum s ▸ hs : ∑ j, s j = k) ▸
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
 exact .of_basis (c_ah σ k)
lemma c_y {V : Type*} [AddCommGroup V] [Module ℂ V] {A B : Submodule ℂ V} [Module.Finite ℂ B]
 (h : A ≤ B) : Module.Finite ℂ A := .of_injective (inclusion h) (inclusion_injective h)
lemma c_ai (I : Ideal c_c) (k : ℕ) : Module.Finite ℂ (c_d I k) :=
 have := c_x (Fin 3) k; c_y inf_le_right
lemma c_N {I J : Ideal c_c} (h : I ≤ J) (k : ℕ) : c_d I k ≤ c_d J k := fun _ ⟨a, b⟩ => ⟨h a, b⟩
lemma c_1 {V : Type*} [AddCommGroup V] [Module ℂ V] {A B : Submodule ℂ V} [Module.Finite ℂ B] (h : A ≤ B) : finrank ℂ A ≤ finrank ℂ B := LinearMap.finrank_le_finrank_of_injective (inclusion_injective h)
lemma c_H (k : ℕ) : finrank ℂ (c_b k) = k + 1 := by
  have w : ∀ s : Fin 2 →₀ ℕ, s.degree = s 0 + s 1 := fun s => (Finsupp.degree_eq_sum s).trans (sum_univ_two s)
  let e : {s : Fin 2 →₀ ℕ // s.degree = k} ≃ Fin (k + 1) :=
    ⟨fun s => ⟨s.1 0, by have := (w s.1).symm.trans s.2; omega⟩,
     fun a => ⟨Finsupp.equivFunOnFinite.symm ![a.1, k - a.1], by rw [w]; change a.1 + (k - a.1) = k; omega⟩,
     fun s => Subtype.ext <| Finsupp.ext fun i => by
       have := (w s.1).symm.trans s.2; fin_cases i <;> [rfl; exact show k - s.1 0 = s.1 1 by omega],
     fun _ => rfl⟩
  let _ := Fintype.ofEquiv _ e.symm; rw [finrank_eq_card_basis (c_ah (Fin 2) k), Fintype.card_congr e, Fintype.card_fin]
lemma c_O {σ : Type*} {p : MvPolynomial σ ℂ} {k : ℕ} (h : p.IsHomogeneous k) : c_i k p = p := by rw [homogeneousComponent_of_mem h, if_pos rfl]
lemma s3_C {σ : Type*} (k m : ℕ) (p q : MvPolynomial σ ℂ) (hq : q.IsHomogeneous m) : c_i k (p * q) = if m ≤ k then c_i (k - m) p * q else 0 := by
 conv_lhs => rw [← sum_homogeneousComponent p, sum_mul, map_sum]
 simp_rw [show ∀ i, c_i k (c_i i p * q) = if i + m = k then c_i i p * q else 0 from fun i => by
  rw [homogeneousComponent_of_mem ((c_w i p).mul hq)]
  split_ifs <;> first | rfl | omega]
 split_ifs with h; swap; · exact sum_eq_zero fun _ _ => if_neg (by omega)
 by_cases r : k - m < p.totalDegree + 1
 · exact (sum_eq_single (k - m) (fun _ _ _ => if_neg (by omega))
   fun g => (g (mem_range.mpr r)).elim).trans (if_pos (Nat.sub_add_cancel h))
 · rw [homogeneousComponent_eq_zero _ _ (by omega), zero_mul]; exact sum_eq_zero fun _ b => if_neg (by rw [mem_range] at b; omega)
lemma c_P {σ : Type*} {r : MvPolynomial σ ℂ} (hr : r ≠ 0) : ∃ a, c_i a r ≠ 0 := by by_contra h; push Not at h; exact hr (sum_homogeneousComponent r ▸ sum_eq_zero fun i _ => h i)
lemma c_Q {σ : Type*} {f p : MvPolynomial σ ℂ} {n : ℕ} (hf : f.IsHomogeneous n) (hf0 : f ≠ 0) : p ∣ f → ∃ m ≤ n, p.IsHomogeneous m := fun ⟨q, hfq⟩ => by
 classical
 subst hfq; have hp := c_P (left_ne_zero_of_mul hf0); have hq := c_P (right_ne_zero_of_mul hf0)
 let a := Nat.find hp; let b := Nat.find hq; have := (totalDegree_mul_of_isDomain (left_ne_zero_of_mul hf0) (right_ne_zero_of_mul hf0)).symm.trans
  (hf.totalDegree hf0)
 have := not_lt.mp (Nat.find_spec hp ∘ homogeneousComponent_eq_zero a p); have := not_lt.mp (Nat.find_spec hq ∘ homogeneousComponent_eq_zero b q); have hc : c_i (a + b) (p * q) = c_i a p * c_i b q := by
  conv_lhs => rw [← sum_homogeneousComponent p, ← sum_homogeneousComponent q, sum_mul_sum, map_sum]
  simp_rw [map_sum, ← sum_product']; refine (sum_eq_single (a, b) (fun ⟨i, j⟩ _ hij => ?_)
   fun h => (h (mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩)).elim).trans
   (c_O ((c_w a p).mul (c_w b q)))
  by_cases hi : i < a; · simp [not_not.mp (Nat.find_min hp hi)]
  by_cases hj : j < b; · simp [not_not.mp (Nat.find_min hq hj)]
  rw [homogeneousComponent_of_mem ((c_w i p).mul
   (c_w j q)), if_neg fun _ => hij (Prod.ext (by omega) (by omega))]
 have h0 := hc ▸ mul_ne_zero (Nat.find_spec hp) (Nat.find_spec hq); have : a + b = n := by rw [homogeneousComponent_of_mem hf] at h0; by_contra h; exact h0 (if_neg h)
 refine ⟨a, by omega, ?_⟩
 rw [← sum_homogeneousComponent p, sum_eq_single a (fun i hi _ => not_not.mp
  (Nat.find_min hp (by rw [mem_range] at hi; omega))) fun h => (h (mem_range.mpr (by omega))).elim]
 exact c_w a p
lemma c_t {σ : Type*} {f p q : MvPolynomial σ ℂ} {a b c : ℕ} (hf : f.IsHomogeneous a) (hp : p.IsHomogeneous b) (hp0 : p ≠ 0) (e : f = p * q) (hc : b + c = a) : q.IsHomogeneous c := by
 by_cases hq : q = 0; · exact hq ▸ isHomogeneous_zero _ _ _
 rcases c_Q (e ▸ hf) (mul_ne_zero hp0 hq) ⟨p, mul_comm _ _⟩ with ⟨t, _, ht⟩
 have := (hp.mul ht).inj_right (e ▸ hf) (mul_ne_zero hp0 hq); rwa [show t = c by omega] at ht
lemma s3_z {σ : Type*} {p q : MvPolynomial σ ℂ} {a b : ℕ}
  (hp : p.IsHomogeneous a) (hq : q.IsHomogeneous b) (lt : a < b) : q ∣ p → p = 0 := fun ⟨r, hr⟩ => by
 by_contra h; subst hr; rcases c_Q hp h ⟨q, mul_comm q r⟩ with ⟨_, _, h'⟩
 have := (hq.mul h').inj_right hp h; omega
lemma c_R {σ : Type*} {p : MvPolynomial σ ℂ} (hp : p.IsHomogeneous 0) : ∃ c : ℂ, p = C c := by
 by_cases h : p = 0; · exact ⟨0, by simp [h]⟩
 exact ⟨_, totalDegree_eq_zero_iff_eq_C.mp (hp.totalDegree h)⟩
lemma c_Z {σ : Type*} {p : MvPolynomial σ ℂ} {m : ℕ} (hp : p.IsHomogeneous m) (h0 : p ≠ 0) : IsUnit p ↔ m = 0 :=
 ⟨fun h => hp.totalDegree h0 ▸ (isUnit_iff_totalDegree_of_isReduced.mp h).2, fun h =>
  let ⟨c, hc⟩ := c_R (h ▸ hp); hc ▸ (IsUnit.mk0 c fun e => h0 (by simp [hc, e])).map C.toMonoidHom⟩
lemma s3_i {σ : Type*} {p : MvPolynomial σ ℂ} (hp : p.IsHomogeneous 1) (h0 : p ≠ 0) : Irreducible p :=
 ⟨by simp [c_Z hp h0], fun a b e => by
  have hn := e ▸ h0; rcases c_Q hp h0 ⟨b, e⟩ with ⟨da, _, ha⟩
  rcases c_Q hp h0 ⟨a, e.trans (mul_comm a b)⟩ with ⟨db, _, hb⟩
  have := (ha.mul hb).inj_right (e ▸ hp) hn; exact (show da = 0 ∨ db = 0 by omega).imp
   (c_Z ha (left_ne_zero_of_mul hn)).mpr (c_Z hb (right_ne_zero_of_mul hn)).mpr⟩
lemma s3_w {σ : Type*} {c : ℂ} (hc : c ≠ 0) {p q : MvPolynomial σ ℂ} : p ∣ C c * q → p ∣ q := fun ⟨w, hw⟩ => ⟨C c⁻¹ * w, by
 rw [← mul_left_comm, ← hw, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]⟩
lemma c_2 {R : c_k} {D : ℕ} (hR : R.IsHomogeneous D) {A : Type*} [CommRing A] [Algebra ℂ A] (a b v : A) : aeval ![a * v, b * v] R = aeval ![a, b] R * v ^ D := by
 classical
 rw [R.as_sum, map_sum, map_sum, sum_mul]; refine sum_congr rfl fun d hd => ?_
 simp only [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, prod_univ_two,
  Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, ← c_M (hR (mem_support_iff.mp hd)), pow_add]; ring
lemma c_j {p : c_c} {k : ℕ} (h : p.IsHomogeneous k) : (c_f p).IsHomogeneous k :=
 c_ag (fun i => by fin_cases i <;> simp [c_l, isHomogeneous_zero]) h
lemma c_aj {p : c_k} {k : ℕ} (h : p.IsHomogeneous k) : (c_E p).IsHomogeneous k :=
 c_ag (fun i => by fin_cases i <;> simp [c_l]) h
lemma c_S (p : c_k) : c_f (c_E p) = p := AlgHom.congr_fun
 (algHom_ext fun i => by fin_cases i <;> simp [c_f, c_E] : c_f.comp c_E = .id ℂ _) p
lemma c_L (p : c_c) : c_f p = 0 ↔ X 2 ∣ p :=
  ⟨fun hp => by
    suffices ∀ r, X 2 ∣ r - c_E (c_f r) by simpa [hp] using this p
    intro r; induction r using MvPolynomial.induction_on with
    | C => simp [c_f, c_E]
    | add _ _ a b => simpa [map_add, add_sub_add_comm] using dvd_add a b
    | mul_X _ i ih =>
      rw [map_mul, map_mul]; fin_cases i <;>
        first | (simp [c_f]; done) | simpa [c_f, c_E, sub_mul] using dvd_mul_of_dvd_left ih _,
   fun ⟨_, h⟩ => by simp [h, c_f]⟩
lemma s3_V (y : Fin 2 → ℂ) (p : c_c) : eval y (c_f p) = eval ![y 0, y 1, 0] p :=
 RingHom.congr_fun (ringHom_ext (fun _ => by simp) fun i => by
  fin_cases i <;> simp [c_f] : (eval y).comp c_f.toRingHom = _) p
lemma s3_3 : ∀ k, finrank ℂ (c_h k) = (k + 1) * (k + 2) / 2
 | 0 => by
  have : Unique {s : Fin 3 →₀ ℕ // s.degree = 0} := ⟨⟨⟨0, rfl⟩⟩, fun ⟨s, hs⟩ => Subtype.ext <|
   Finsupp.ext fun i => by
    have := (Finsupp.degree_eq_sum s).symm.trans hs; rw [sum_univ_three] at this
    fin_cases i <;> dsimp <;> omega⟩
  simp [finrank_eq_card_basis (c_ah (Fin 3) 0)]
 | k + 1 => by
  have := c_x (Fin 3) (k + 1); let φ := c_f.toLinearMap.comp (c_h (k + 1)).subtype; have hd := LinearMap.finrank_range_add_finrank_ker φ; rw [show LinearMap.range φ = c_b (k + 1) from le_antisymm (by rintro _ ⟨p, rfl⟩; exact c_j p.2)
    fun q hq => ⟨⟨c_E q, c_aj hq⟩, c_S q⟩, c_H,
   show LinearMap.ker φ = (c_m (X 2) (c_h k)).comap (c_h (k + 1)).subtype by
    ext x; exact (c_L x.1).trans ⟨fun ⟨q, hq⟩ => ⟨q, c_t x.2 (c_l 2) (X_ne_zero 2) hq
     (add_comm 1 k), hq.symm⟩, fun ⟨q, _, hq⟩ => ⟨q, hq.symm⟩⟩,
   c_0 (by rintro _ ⟨_, h, rfl⟩; exact c_o (c_l 2) h (add_comm 1 k)),
   c_G (X_ne_zero 2), s3_3 k] at hd
  obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self (k + 1)).two_dvd; rw [ht] at hd; rw [show (k + 1 + 1) * (k + 1 + 2) = 2 * (t + k + 2) by linarith]; omega
lemma s3_D {σ : Type*} {g0 g1 f : MvPolynomial σ ℂ} {d0 d1 k : ℕ}
  (h0 : g0.IsHomogeneous d0) (h1 : g1.IsHomogeneous d1) (hf : f.IsHomogeneous k) (hm : f ∈ c_s g0 g1) :
  ∃ u v, (if d0 ≤ k then u.IsHomogeneous (k - d0) else u = 0) ∧
   (if d1 ≤ k then v.IsHomogeneous (k - d1) else v = 0) ∧ f = u * g0 + v * g1 := by
 rcases c_r.mp hm with ⟨u, v, e⟩; have hc := congr_arg (c_i k) e.symm; rw [c_O hf, map_add, s3_C k d0 u g0 h0, s3_C k d1 v g1 h1] at hc; exact ⟨if d0 ≤ k then c_i (k - d0) u else 0, if d1 ≤ k then c_i (k - d1) v else 0,
  by split_ifs <;> [exact c_w _ _; rfl],
  by split_ifs <;> [exact c_w _ _; rfl], by rw [hc]; split_ifs <;> simp⟩
lemma c_3 {σ : Type*} {g0 g1 u v p : MvPolynomial σ ℂ} {n k : ℕ} (h0 : g0.IsHomogeneous n) (h1 : g1.IsHomogeneous n) (h1n : g1 ≠ 0) (hc : IsRelPrime g0 g1) (hk : k + 2 < 2 * n) (hu : u.IsHomogeneous 1) (hv : v.IsHomogeneous 1) (hun : u ≠ 0) (huv : IsRelPrime u v) (hp : p.IsHomogeneous k) (m0 : u * p ∈ c_s g0 g1) (m1 : v * p ∈ c_s g0 g1) : p ∈ c_s g0 g1 := by
 rcases s3_D h0 h1 (hu.mul hp) m0 with ⟨a0, a1, ha0, ha1, e0⟩
 rcases s3_D h0 h1 (hv.mul hp) m1 with ⟨b0, b1, hb0, hb1, e1⟩
 by_cases h : n ≤ 1 + k; swap
 · rw [if_neg h] at ha0 ha1; simp [(mul_eq_zero.mp (by simp [e0, ha0, ha1] : u * p = 0)).resolve_left hun]
 rw [if_pos h] at ha0 ha1 hb0 hb1; have hr : (v * a0 - u * b0) * g0 + (v * a1 - u * b1) * g1 = 0 := by linear_combination v * e0.symm - u * e1.symm
 have d0 := s3_z ((hv.mul ha0).sub (hu.mul hb0)) h1 (by omega)
  (hc.symm.dvd_of_dvd_mul_right ⟨-(v * a1 - u * b1), by linear_combination hr⟩)
 have d1 : v * a1 - u * b1 = 0 := mul_right_cancel₀ h1n (by simpa [d0] using hr); rcases huv.dvd_of_dvd_mul_left (⟨b0, by linear_combination d0⟩ : u ∣ v * a0) with ⟨c0, rfl⟩
 rcases huv.dvd_of_dvd_mul_left (⟨b1, by linear_combination d1⟩ : u ∣ v * a1) with ⟨c1, rfl⟩
 exact (mul_left_cancel₀ hun (by linear_combination e0) : p = c0 * g0 + c1 * g1) ▸
  c_r.mpr ⟨c0, c1, rfl⟩
lemma s3_Y {σ : Type*} [Fintype σ] {g0 g1 : MvPolynomial σ ℂ} {d0 d1 : ℕ}
  (hg0 : g0.IsHomogeneous d0) (hg1 : g1.IsHomogeneous d1) (h0n : g0 ≠ 0) (h1n : g1 ≠ 0)
  (hc : IsRelPrime g0 g1) (k : ℕ) :
  let r : ℤ → ℤ := fun q => if q < 0 then 0 else finrank ℂ (s3_H σ q.toNat)
  (finrank ℂ ((c_s g0 g1).restrictScalars ℂ ⊓ s3_H σ k : Submodule ℂ _) : ℤ) =
   r (k - d0) + r (k - d1) - r (k - d0 - d1) := by
 intro r; have := c_x σ
 let U (m : ℕ) : Submodule ℂ (MvPolynomial σ ℂ) := if m ≤ k then s3_H σ (k - m) else ⊥
 have hr : ∀ m : ℕ, (finrank ℂ (U m) : ℤ) = r ((k : ℤ) - m) := fun m => by
  by_cases h : m ≤ k
  · rw [show U m = _ from if_pos h, show r _ = _ from if_neg (by omega), show ((k : ℤ) - m).toNat = k - m by omega]
  · rw [show U m = ⊥ from if_neg h, finrank_bot, show r _ = 0 from if_pos (by omega)]; rfl
 have um : ∀ {a b} {g x : MvPolynomial σ ℂ}, g.IsHomogeneous b → x ∈ U (a + b) → g * x ∈ U a := by
  intro a b g x hg hx; dsimp only [U] at hx ⊢; split_ifs at hx
  · rw [if_pos (by omega)]; exact c_o hg hx (by omega)
  · simp [(mem_bot ℂ).mp hx]
 have hl : ∀ {m} {g}, g.IsHomogeneous m → g ∈ c_s g0 g1 →
   c_m g (U m) ≤ (c_s g0 g1).restrictScalars ℂ ⊓ s3_H σ k := by
  rintro m g hg hm _ ⟨x, hx, rfl⟩; exact ⟨mul_mem_right _ _ hm, by simpa [U] using um (a := 0) hg (by rwa [zero_add])⟩
 have l0 := hl hg0 (c_p (by simp)); have l1 := hl hg1 (c_p (by simp)); have := c_y (l0.trans inf_le_right); have := c_y (l1.trans inf_le_right); have hd := finrank_sup_add_finrank_inf_eq (c_m g0 (U d0)) (c_m g1 (U d1)); rw [le_antisymm (sup_le l0 l1) fun f ⟨hI, hk⟩ => by
   rcases s3_D hg0 hg1 hk hI with ⟨u, v, hu, hv, rfl⟩; rw [mul_comm u, mul_comm v]; exact add_mem_sup ⟨u, by dsimp [U]; split_ifs <;> simp_all, rfl⟩ ⟨v, by dsimp [U]; split_ifs <;> simp_all, rfl⟩,
  show (c_m g0 (U d0) ⊓ c_m g1 (U d1) : Submodule ℂ _) = c_m (g0 * g1) (U (d0 + d1)) from
   le_antisymm (by
    rintro _ ⟨⟨u, hu, rfl⟩, ⟨v, _, hv⟩⟩; rcases hc.symm.dvd_of_dvd_mul_left ⟨v, hv.symm⟩ with ⟨w, rfl⟩
    refine ⟨w, ?_, mul_assoc g0 g1 w⟩; by_cases hw : w = 0; · simp [hw]
    dsimp only [U] at hu ⊢; split_ifs at hu; swap; · exact absurd ((mem_bot ℂ).mp hu) (mul_ne_zero h1n hw)
    rcases c_Q hu (mul_ne_zero h1n hw) ⟨w, rfl⟩ with ⟨_, _, hm⟩
    have := hg1.inj_right hm h1n; rw [if_pos (by omega)]; exact c_t hu hg1 h1n rfl (by omega))
   (by rintro _ ⟨w, hw, rfl⟩; exact ⟨⟨g1 * w, um hg1 hw, (mul_assoc _ _ _).symm⟩,
     ⟨g0 * w, um hg0 (add_comm d1 d0 ▸ hw), show g1 * (g0 * w) = g0 * g1 * w by ring⟩⟩),
  c_G (mul_ne_zero h0n h1n), c_G h0n, c_G h1n] at hd
 have hZ : (finrank ℂ ((c_s g0 g1).restrictScalars ℂ ⊓ s3_H σ k : Submodule ℂ _) : ℤ) +
   finrank ℂ (U (d0 + d1)) = finrank ℂ (U d0) + finrank ℂ (U d1) := by exact_mod_cast hd
 rw [hr, hr, hr, show (k : ℤ) - ↑(d0 + d1) = k - d0 - d1 by omega] at hZ; linarith
def c_q (q : ℤ) : ℤ := if q < 0 then 0 else (q + 1) * (q + 2)
lemma s3_t (k : ℕ) : 2 * (finrank ℂ (c_h k) : ℤ) = c_q k := by
 rw [s3_3, c_q, if_neg (by omega)]; obtain ⟨t, ht⟩ := (Nat.even_mul_succ_self (k + 1)).two_dvd; have : ((k : ℤ) + 1) * (k + 2) = 2 * t := by exact_mod_cast ht
 rw [ht, show 2 * t / 2 = t by omega]; linarith
noncomputable def c_a (I : Ideal c_c) (q : ℤ) : ℤ :=
 if q < 0 then 0 else (finrank ℂ (c_h q.toNat) : ℤ) - finrank ℂ (c_d I q.toNat)
lemma s3_4 {f0 f1 : c_c} {d0 d1 : ℕ} (h0 : f0.IsHomogeneous d0) (h1 : f1.IsHomogeneous d1)
  (h0n : f0 ≠ 0) (h1n : f1 ≠ 0) (hc : IsRelPrime f0 f1) (k : ℕ) :
  2 * c_a (c_s f0 f1) k = c_q k - c_q (k - d0) - c_q (k - d1) + c_q (k - d0 - d1) := by
 have hf : (finrank ℂ (c_d (c_s f0 f1) k) : ℤ) = _ := s3_Y h0 h1 h0n h1n hc k; have hr : ∀ q : ℤ, 2 * (if q < 0 then (0 : ℤ) else finrank ℂ (c_h q.toNat)) = c_q q := fun q =>
  by split_ifs with h <;> [simp [c_q, h]; (rw [s3_t]; simp [c_q, h, Int.toNat_of_nonneg (by omega : 0 ≤ q)])]
 rw [c_a, if_neg (by omega), Int.toNat_natCast, hf]; have := s3_t k; have := hr (k - d0); have := hr (k - d1); have := hr (k - d0 - d1); linarith
lemma s3_5 {g0 g1 : c_k} {n : ℕ} (hn : 1 ≤ n) (h0 : g0.IsHomogeneous n) (h1 : g1.IsHomogeneous n)
  (h0n : g0 ≠ 0) (h1n : g1 ≠ 0) (hc : IsRelPrime g0 g1) {k : ℕ} (hk : 2 * n - 1 ≤ k) :
  c_b k ≤ (c_s g0 g1).restrictScalars ℂ := by
 have := c_x (Fin 2) k; have hf : (finrank ℂ ((c_s g0 g1).restrictScalars ℂ ⊓ c_b k : Submodule ℂ _) : ℤ) =
   finrank ℂ (c_b k) := by
  rw [s3_Y h0 h1 h0n h1n hc k, c_H]; simp only [show ∀ q : ℤ, (if q < 0 then (0 : ℤ) else finrank ℂ (c_b q.toNat)) =
   if q < 0 then 0 else q + 1 from fun _ => by split_ifs <;> [rfl; (rw [c_H]; omega)]]
  split_ifs <;> omega
 exact fun _ hx => (eq_of_le_of_finrank_eq inf_le_right (Int.ofNat.inj hf) ▸ hx).1
lemma s3_6 (v : Fin 3 → ℂ) (k : Fin 3) : pderiv k (lineForm v) = C (v k) := by simp only [lineForm, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add, pderiv_X]; rw [sum_eq_single k] <;> simp (config := { contextual := true }) [Pi.single_eq_of_ne]
lemma s3_7 {v : Fin 3 → ℂ} (hv : v ≠ 0) : Irreducible (lineForm v) :=
 let ⟨h, hn⟩ := lineForm_isHomogeneous_one hv; s3_i h hn
lemma s3_8 {v w : Fin 3 → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) (h : ∀ c : ℂ, w ≠ c • v) : ¬(lineForm v ∣ lineForm w) := fun ⟨q, hq⟩ => by
 rcases lineForm_isHomogeneous_one hv with ⟨vh, vn⟩
 rcases c_R (c_t (lineForm_isHomogeneous_one hw).1 vh vn hq rfl) with ⟨c, rfl⟩
 exact h c <| funext fun k => C_injective (σ := Fin 3) (R := ℂ)
  (by simpa [pderiv_mul, s3_6, mul_comm] using congr_arg (pderiv k) hq)
lemma s3_9 {d : ℕ} (a : c_A d) (ha : IsEssArr a) (P : Fin 3 → c_c)
  (hP : ∑ k, P k * pderiv k (defEq a) = 0) (j : Fin d) : lineForm (a j) ∣ ∑ k, C (a j k) * P k := by
 classical
 let Q := ∏ i ∈ univ.erase j, lineForm (a i); have hs : (∑ k, C (a j k) * P k) * Q + lineForm (a j) * ∑ k, P k * pderiv k Q = 0 := by
  rw [← hP]; unfold defEq; rw [← mul_prod_erase univ _ (mem_univ j), sum_mul, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by rw [pderiv_mul, s3_6]; ring
 have pr := UniqueFactorizationMonoid.irreducible_iff_prime.mp (s3_7 (ha.1 j)); refine (pr.dvd_or_dvd (⟨-∑ k, P k * pderiv k Q, by linear_combination hs⟩ : _ ∣ _ * Q)).resolve_right fun h => ?_
 obtain ⟨i, hi, hd⟩ := Prime.exists_mem_finset_dvd pr h; exact s3_8 (ha.1 j) (ha.1 i) (ha.2.1 i j (mem_erase.mp hi).1) hd
lemma s3_o {d : ℕ} (hd : 1 ≤ d) (a : c_A d) (ha : IsEssArr a) : 1 ≤ mdr a := by
 by_contra h0; rcases (show mdr a = 0 by omega) ▸ hasJacSyzygy_mdr hd a ha.1 with ⟨A, ⟨k, hk⟩, hA, hs⟩
 choose v hv using fun i => c_R (hA i)
 let p := Projectivization.mk ℂ v fun h => hk (by simp [hv k, h])
 rcases (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp (Projectivization.mk_rep p) with ⟨c, hc⟩
 have : mult a p = d := by
  rw [mult, eq_univ_iff_forall.mpr fun j => mem_filter.mpr ⟨mem_univ _, by
   rw [← hc, Units.smul_def, dotProduct_smul, smul_eq_mul, mul_eq_zero]; right; by_contra h
   have dv := s3_9 a ha A hs j; simp only [hv, ← map_mul, ← map_sum] at dv; exact (s3_7 (ha.1 j)).1 (isUnit_of_dvd_unit dv ((IsUnit.mk0 _ h).map C.toMonoidHom))⟩]; simp
 have := ha.2.2 p; omega
lemma s3_x {M : c_u} (h : IsUnit M.det) : IsUnit M⁻¹.det := .of_mul_eq_one M.det (by rw [← Matrix.det_mul, nonsing_inv_mul _ h, Matrix.det_one])
noncomputable def c_g (M : c_u) : c_c →ₐ[ℂ] c_c := aeval fun k => lineForm (M k)
lemma s3_I : c_g 1 = AlgHom.id ℂ c_c := algHom_ext fun _ => by simp [c_g, lineForm, Matrix.one_apply]
noncomputable def c_X (M : c_u) (h : IsUnit M.det) : c_c ≃ₐ[ℂ] c_c := by
 have c : ∀ A B, (c_g A).comp (c_g B) = c_g (B * A) := fun _ _ => algHom_ext fun _ => by
  simp only [AlgHom.comp_apply, c_g, aeval_X, lineForm, map_sum, map_mul, aeval_C,
   algebraMap_eq, Matrix.mul_apply, mul_sum, sum_mul]
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
 exact .ofAlgHom (c_g M) (c_g M⁻¹) (by rw [c, nonsing_inv_mul _ h, s3_I])
  (by rw [c, mul_nonsing_inv _ h, s3_I])
lemma c_T (M : c_u) {p : c_c} {k : ℕ} (h : p.IsHomogeneous k) :
 (c_g M p).IsHomogeneous k := c_ag (fun _ => .sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j) h
lemma s3_j (M : c_u) (l : Fin 3) (g : c_c) : pderiv l (c_g M g) = ∑ k, C (M k l) * c_g M (pderiv k g) := by
 induction g using MvPolynomial.induction_on with
 | C => simp
 | add _ _ a b => simp [map_add, a, b, mul_add, sum_add_distrib]
 | mul_X p i ih =>
  rw [map_mul, pderiv_mul, ih, show pderiv l (c_g M (X i)) = C (M i l) by rw [c_g, aeval_X]; exact s3_6 _ _]
  simp_rw [pderiv_mul, pderiv_X, map_add, map_mul, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
  congr 1; rw [sum_eq_single i (fun _ _ h => by simp [Pi.single_eq_of_ne' h]) (by simp)]; simp [mul_comm]
lemma s3_f {d : ℕ} (M : c_u) (a : c_A d) : c_g M (defEq a) = defEq (fun i => Mᵀ.mulVec (a i)) := by
 simp only [defEq, map_prod]; refine prod_congr rfl fun _ _ => ?_
 simp only [lineForm, c_g, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq,
  mulVec, dotProduct, Matrix.transpose_apply, mul_sum, sum_mul]
 rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma s3_v (M : c_u) (x : Fin 3 → ℂ) (g : c_c) : eval x (c_g M g) = eval (M.mulVec x) g :=
 RingHom.congr_fun (ringHom_ext (fun _ => by simp) fun _ => by
  simp [c_g, lineForm, mulVec, dotProduct] : (eval x).comp (c_g M).toRingHom = _) g
lemma s3_b {M : c_u} (h : IsUnit M.det) (v : Fin 3 → c_c) (k : Fin 3) : ∑ l, C (M⁻¹ l k) * ∑ j, C (M j l) * v j = v k := by
 simp_rw [mul_sum]; rw [sum_comm]; refine (sum_congr rfl fun j _ => show _ = C ((M * M⁻¹) j k) * v j by
  simp only [Matrix.mul_apply, map_sum C, map_mul C, sum_mul]; exact sum_congr rfl fun _ _ => by ring).trans ?_
 simp_rw [mul_nonsing_inv _ h, Matrix.one_apply]
 rw [sum_eq_single k] <;> simp (config := { contextual := true })
noncomputable def c_C (M : c_u) (A : Fin 3 → c_c) (l : Fin 3) : c_c := ∑ k, C (M⁻¹ l k) * c_g M (A k)
lemma s3_y {d : ℕ} (M : c_u) (h : IsUnit M.det) (a : c_A d) (A : Fin 3 → c_c) : ∑ l, c_C M A l * pderiv l (defEq (fun i => Mᵀ.mulVec (a i))) =
   c_g M (∑ k, A k * pderiv k (defEq a)) := by
 simp_rw [c_C, ← s3_f, s3_j, sum_mul]; rw [sum_comm, map_sum]; refine sum_congr rfl fun k _ => ?_
 rw [map_mul, ← s3_b h (fun j => c_g M (pderiv j (defEq a))) k, mul_sum]
 exact sum_congr rfl fun _ _ => by ring
lemma s3_a (J I : Ideal c_c) : Directed (· ≤ ·) fun m : ℕ => J.colon ((I ^ m : Ideal c_c) : Set c_c) := fun a b =>
 ⟨max a b, fun _ h => mem_colon.mpr fun _ r => mem_colon.mp h _ (Ideal.pow_le_pow_right (le_max_left _ _) r),
  fun _ h => mem_colon.mpr fun _ r => mem_colon.mp h _ (Ideal.pow_le_pow_right (le_max_right _ _) r)⟩
lemma s3_n (A : c_u) (x y : Fin 3 → ℂ) : Aᵀ.mulVec x ⬝ᵥ y = x ⬝ᵥ A.mulVec y := by simp [mulVec, dotProduct, sum_univ_three]; ring
lemma s3_G {d : ℕ} (M : c_u) (hM : IsUnit M.det) (a : c_A d) (ha : IsEssArr a) : let b := fun i => Mᵀ.mulVec (a i)
  IsEssArr b ∧ (∀ {t}, s3_T a t → s3_T b t) ∧ freenessDefect b = freenessDefect a ∧ mdr b = mdr a := by
 intro b; let e := c_X M hM; have mi : ∀ v, (Mᵀ)⁻¹.mulVec (Mᵀ.mulVec v) = v := fun v => by
  rw [mulVec_mulVec, nonsing_inv_mul _ (by simpa using hM), one_mulVec]
 have hb : IsEssArr b :=
  ⟨fun i h => ha.1 i (by rw [← mi (a i), show Mᵀ.mulVec (a i) = 0 from h, mulVec_zero]),
   fun i j ij c h => ha.2.1 i j ij c (by rw [← mi (a i), show Mᵀ.mulVec (a i) = _ from h, Matrix.mulVec_smul, mi]),
   fun p => by
    let q := Projectivization.mk ℂ (M.mulVec p.rep) fun h => p.rep_nonzero
     (by simpa [mulVec_mulVec, nonsing_inv_mul _ hM] using congr_arg M⁻¹.mulVec h)
    rcases (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp (Projectivization.mk_rep q) with ⟨c, hc⟩
    exact (show mult b p = mult a q by unfold mult; congr 1; ext; simp [b, s3_n, ← hc,
     Units.smul_def, dotProduct_smul, c.ne_zero]) ▸ ha.2.2 q⟩
 have mp : ∀ (I : Ideal c_c) y, y ∈ Ideal.map e.toRingHom I ↔ e.symm y ∈ I := fun _ y =>
  ⟨fun h => let ⟨z, hz, zy⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp h
   zy ▸ (e.symm_apply_apply z).symm ▸ hz, fun h => e.apply_symm_apply y ▸ mem_map_of_mem e.toRingHom h⟩
 have rk : ∀ (I : Ideal c_c) k,
   finrank ℂ (c_d (Ideal.map e.toRingHom I) k) = finrank ℂ (c_d I k) :=
  fun I _ => s3_e (fun y => ⟨e.symm y.1, (mp I y.1).mp y.2.1, c_T M⁻¹ y.2.2⟩)
   (fun x => ⟨e x.1, mem_map_of_mem e.toRingHom x.2.1, c_T M x.2.2⟩)
   (fun y => Subtype.ext (e.apply_symm_apply y.1)) (fun x => Subtype.ext (e.symm_apply_apply x.1))
   (fun _ _ => Subtype.ext (map_add e.symm _ _)) (fun _ _ => Subtype.ext (map_smul e.symm _ _))
 have spI (u v : Fin 3 → c_c) (h1 : ∀ l, u l ∈ Ideal.span (e.toRingHom '' Set.range v))
   (h2 : ∀ k, e (v k) ∈ Ideal.span (Set.range u)) :
   Ideal.span (Set.range u) = Ideal.map e.toRingHom (Ideal.span (Set.range v)) := by
  rw [Ideal.map_span]; exact le_antisymm (Ideal.span_le.mpr <| by rintro _ ⟨l, rfl⟩; exact h1 l)
   (Ideal.span_le.mpr <| by rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact h2 k)
 have hj : jacobianIdeal b = Ideal.map e.toRingHom (jacobianIdeal a) := spI _ _
  (fun l => by rw [← s3_f, s3_j]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (c_p ⟨_, ⟨k, rfl⟩, rfl⟩))
  fun k => s3_b hM (fun j => e (pderiv j (defEq a))) k ▸ Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ <| by
   have hp : ∑ j, C (M j l) * e (pderiv j (defEq a)) = pderiv l (c_g M (defEq a)) := (s3_j M l _).symm; rw [hp, s3_f]; exact c_p ⟨l, rfl⟩
 have hi : irrelevantIdeal = Ideal.map e.toRingHom irrelevantIdeal := spI _ _
  (fun l => by
    rw [← e.apply_symm_apply (X l)]; change e (c_g M⁻¹ (X l)) ∈ _; rw [c_g, aeval_X, lineForm]; simp only [map_sum, map_mul, ← algebraMap_eq, e.commutes]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (c_p ⟨_, ⟨k, rfl⟩, rfl⟩))
   fun k => by
    rw [show e (X k) = lineForm (M k) by simp [e, c_X, c_g]]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (c_p ⟨l, rfl⟩)
 have hs : saturatedJacobianIdeal b = Ideal.map e.toRingHom (saturatedJacobianIdeal a) := by
  ext y; simp only [saturatedJacobianIdeal, mp, mem_iSup_of_directed _ (s3_a _ _), mem_colon, smul_eq_mul]; refine exists_congr fun m => ?_
  have hp : Ideal.map e.toRingHom (irrelevantIdeal ^ m) = irrelevantIdeal ^ m := by rw [Ideal.map_pow, ← hi]
  exact ⟨fun h r hr => by have h1 := h (e r) (hp ▸ mem_map_of_mem e.toRingHom hr); rwa [hj, mp, map_mul, e.symm_apply_apply] at h1,
   fun h r hr => by rw [hj, mp, map_mul]; exact h _ ((mp _ r).mp (hp.symm ▸ hr))⟩
 have ht : ∀ {q} (N : c_u) (hN : IsUnit N.det) (c : c_A d),
   HasJacSyzygy c q → HasJacSyzygy (fun i => Nᵀ.mulVec (c i)) q := by
  rintro q N hN c ⟨A, ⟨k, hk⟩, hA, hAs⟩; refine ⟨c_C N A, ?_, fun _ => .sum _ _ _ fun j _ => c_K _ (c_T N (hA j)),
   by rw [s3_y N hN c A, hAs, map_zero]⟩
  by_contra h; push Not at h
  refine hk ((c_X N hN).injective <| (?_ : c_g N (A k) = 0).trans (map_zero _).symm)
  rw [← s3_b (show IsUnit (N⁻¹)ᵀ.det by simpa using s3_x hN) (fun j => c_g N (A j)) k]
  exact sum_eq_zero fun l _ => by
   have tr : ∑ j, C ((N⁻¹)ᵀ j l) * c_g N (A j) = c_C N A l := rfl; rw [tr, h l, mul_zero]
 have sy : ∀ q, HasJacSyzygy b q ↔ HasJacSyzygy a q := fun _ =>
  ⟨fun h => by
   have h' := ht M⁻¹ (s3_x hM) b h; simpa [b, mulVec_mulVec, ← Matrix.transpose_mul, mul_nonsing_inv _ hM] using h',
   ht M hM a⟩
 exact ⟨hb, fun ⟨K₀, h⟩ => ⟨K₀, fun k hk => by rw [hs, rk]; exact h k hk⟩,
  by simp [freenessDefect, show nf b = nf a from funext fun _ => by unfold nf; rw [hs, hj, rk, rk]],
  by simp [mdr, sy]⟩
def c_D {d : ℕ} (a : c_A d) : Prop := ∀ i j, i ≠ j → a i 0 * a j 1 - a i 1 * a j 0 ≠ 0
lemma c_4 {u v : Fin 3 → ℂ} (hv : v ≠ 0) (h : c_n u v = 0) : ∃ c : ℂ, u = c • v := by
 obtain ⟨k, hk⟩ := Function.ne_iff.mp hv; have h0 : u 1 * v 2 = u 2 * v 1 := sub_eq_zero.mp (congr_fun h 0); have h1 : u 2 * v 0 = u 0 * v 2 := sub_eq_zero.mp (congr_fun h 1); have h2 : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.mp (congr_fun h 2); refine ⟨u k / v k, funext fun l => mul_right_cancel₀ hk ?_⟩
 rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm (v l), ← mul_assoc, div_mul_cancel₀ _ hk]
 fin_cases l <;> fin_cases k <;> first | rfl | exact h0 | exact h0.symm | exact h1 | exact h1.symm | exact h2 | exact h2.symm
lemma c_5 {d : ℕ} (a : c_A d) (ha : IsEssArr a) : ∃ M : c_u, IsUnit M.det ∧ c_D (fun i => Mᵀ.mulVec (a i)) := by
 classical
 let P : c_c := X 2 * ∏ p ∈ (univ : Finset (Fin d × Fin d)).filter fun p => p.1 ≠ p.2,
  lineForm (c_n (a p.1) (a p.2))
 have hP : P ≠ 0 := mul_ne_zero (X_ne_zero 2) <| prod_ne_zero_iff.mpr fun p hp =>
  (lineForm_isHomogeneous_one fun h => let ⟨c, hc⟩ := c_4 (ha.1 p.2) h; ha.2.1 p.1 p.2 (mem_filter.mp hp).2 c hc).2
 obtain ⟨w, hw⟩ : ∃ w, eval w P ≠ 0 := by
  by_contra h; push Not at h; exact hP (MvPolynomial.funext fun x => by simpa using h x)
 simp only [P, map_mul, eval_X, map_prod] at hw
 let N : c_u := ![![1, 0, 0], ![0, 1, 0], w]; have hN : IsUnit N.det := (show N.det = w 2 by rw [det_fin_three N]; simp [N]) ▸
  .mk0 _ (left_ne_zero_of_mul hw)
 refine ⟨N⁻¹, s3_x hN, fun i j ij dt => ?_⟩
 set bi := (N⁻¹)ᵀ.mulVec (a i); set bj := (N⁻¹)ᵀ.mulVec (a j); let u := c_n (a i) (a j); let x := N.mulVec u; have x2 : x 2 ≠ 0 := by
  simpa [x, N, lineForm, mulVec, dotProduct, sum_univ_three, mul_comm] using
   prod_ne_zero_iff.mp (right_ne_zero_of_mul hw) (i, j) (mem_filter.mpr ⟨mem_univ _, ij⟩)
 have hd : ∀ r, r ⬝ᵥ u = 0 → ((N⁻¹)ᵀ.mulVec r) 0 * x 0 + ((N⁻¹)ᵀ.mulVec r) 1 * x 1 +
   ((N⁻¹)ᵀ.mulVec r) 2 * x 2 = 0 := fun r hr => by
  simpa [dotProduct, sum_univ_three] using
   (by rw [s3_n, mulVec_mulVec, nonsing_inv_mul _ hN, one_mulVec, hr] : (N⁻¹)ᵀ.mulVec r ⬝ᵥ x = 0)
 have hi := hd (a i) (by simp [dotProduct, sum_univ_three, u, c_n]; ring)
 have hj := hd (a j) (by simp [dotProduct, sum_univ_three, u, c_n]; ring)
 have ha' := (s3_G N⁻¹ (s3_x hN) a ha).1; obtain ⟨c, hc⟩ := c_4 (u := bi) (ha'.1 j) <| funext fun k => by
  fin_cases k
  · exact mul_right_cancel₀ x2 (by dsimp [c_n]; linear_combination bi 1 * hj - bj 1 * hi + x 0 * dt)
  · exact mul_right_cancel₀ x2 (by dsimp [c_n]; linear_combination bj 0 * hi - bi 0 * hj + x 1 * dt)
  · exact dt
 exact ha'.2.1 i j ij c hc
lemma c_6 {d : ℕ} (hd : 3 ≤ d) (a : c_A d) (gp : c_D a) {x : Fin 3 → ℂ} (h0 : eval x (pderiv 0 (defEq a)) = 0) (h1 : eval x (pderiv 1 (defEq a)) = 0) (h2 : x 2 = 0) : x = 0 := by
 classical
 have nx : ∀ i : Fin d, ∃ j, i ≠ j := fun i => ⟨if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩,
  fun h => by have := congr_arg Fin.val h; split_ifs at this <;> simp at this <;> omega⟩
 have he := congr_arg (eval x) (euler_defEq a fun i h => let ⟨j, ij⟩ := nx i; gp i j ij (by simp [h]))
 simp only [sum_univ_three, map_add, map_mul, eval_X, h0, h1, h2, mul_zero, zero_mul, add_zero,
  Algebra.smul_def, map_natCast] at he
 obtain ⟨i, hi⟩ : ∃ i, eval x (lineForm (a i)) = 0 := by simpa [defEq, prod_eq_zero_iff] using (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
 by_contra hx; have hP : ∏ j ∈ univ.erase i, eval x (lineForm (a j)) ≠ 0 := prod_ne_zero_iff.mpr fun j hj hz => by
  have hn := gp i j (mem_erase.mp hj).1.symm; simp only [lineForm, sum_univ_three, map_add, map_mul, eval_C, eval_X, h2, mul_zero, add_zero] at hi hz; exact hx <| funext fun k => by
   fin_cases k
   · exact mul_left_cancel₀ hn (by dsimp; linear_combination a j 1 * hi - a i 1 * hz)
   · exact mul_left_cancel₀ hn (by dsimp; linear_combination a i 0 * hz - a j 0 * hi)
   · exact h2
 have pd : ∀ k, eval x (pderiv k (defEq a)) = 0 → a i k = 0 := fun k hk => by
  unfold defEq at hk; rw [← mul_prod_erase univ _ (mem_univ i), pderiv_mul, s3_6] at hk; exact (mul_eq_zero.mp (by simpa [hi] using hk)).resolve_right hP
 obtain ⟨j, ij⟩ := nx i; exact gp i j ij (by simp [pd 0 h0, pd 1 h1])
lemma c_7 {q : c_k} {m : ℕ} (hq : q.IsHomogeneous m) (d : Fin 2 →₀ ℕ) (hm : d 0 + d 1 = m) : (aeval ![Polynomial.X, (1 : Polynomial ℂ)] q).coeff (d 0) = coeff d q := by
 classical
 conv_lhs => rw [q.as_sum, map_sum, Polynomial.finsetSum_coeff]
 rw [sum_eq_single d (fun d' hd' h => by
   have : d 0 ≠ d' 0 := fun _ => h (by have := c_M (hq (mem_support_iff.mp hd')); ext i; fin_cases i <;> dsimp <;> omega)
   simp [monomial_eq, Finsupp.prod_fintype, prod_univ_two, this])
  fun h => by simp [notMem_support_iff.mp h]]
 simp [monomial_eq, Finsupp.prod_fintype, prod_univ_two]
lemma c_8 (q : c_k) (t : ℂ) : (aeval ![Polynomial.X, (1 : Polynomial ℂ)] q).eval t = eval ![t, 1] q :=
 RingHom.congr_fun (ringHom_ext (fun _ => by simp) fun i => by fin_cases i <;> simp :
  (Polynomial.evalRingHom t).comp (aeval _).toRingHom = _) q
lemma c_9 {R : c_k} {D : ℕ} (hR : R.IsHomogeneous D) (hRn : R ≠ 0) : ∃ S : Finset ℂ, ∀ u v : ℂ, v ≠ 0 → eval ![u, v] R = 0 → u / v ∈ S := by
 classical
 let Q : Polynomial ℂ := aeval ![Polynomial.X, 1] R; have hQ : Q ≠ 0 := fun h => hRn <| MvPolynomial.ext _ _ fun d => Classical.byContradiction fun hd =>
  hd (by rw [← c_7 hR d (c_M (hR hd))]; change Q.coeff _ = _; simp [h])
 refine ⟨Q.roots.toFinset, fun u v hv h0 => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr ?_)⟩
 have sc : eval _ R = eval _ R * _ := c_2 hR u v v⁻¹; rw [mul_inv_cancel₀ hv, h0, zero_mul] at sc; rwa [Polynomial.IsRoot, c_8, div_eq_mul_inv]
lemma c_aa {R : c_k} {D : ℕ} (hR : R.IsHomogeneous D) (hRn : R ≠ 0) : ∃ S : Finset ℂ, ∀ t ∉ S, eval ![1, t] R ≠ 0 := by
 let w := Equiv.swap (0 : Fin 2) 1; obtain ⟨S, hS⟩ := c_9 (hR.rename_isHomogeneous (f := w)) ((renameEquiv ℂ w).map_ne_zero_iff.mpr hRn); exact ⟨S, fun t ht h0 => ht <| div_one t ▸ hS t 1 one_ne_zero
  (by rwa [eval_rename, show ![t, 1] ∘ ⇑w = ![1, t] from funext fun i => by fin_cases i <;> rfl])⟩
lemma c_U {q : c_k} {m : ℕ} (hq : q.IsHomogeneous m) (hm : 1 ≤ m) : ∃ y : Fin 2 → ℂ, y ≠ 0 ∧ eval y q = 0 := by
 classical
 let P : Polynomial ℂ := aeval ![Polynomial.X, 1] q; by_cases h : 0 < P.natDegree
 · obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P (Polynomial.natDegree_pos_iff_degree_pos.mp h).ne'; exact ⟨![t, 1], fun e => one_ne_zero (congr_fun e 1), c_8 q t ▸ ht⟩
 · refine ⟨![1, 0], fun e => one_ne_zero (congr_fun e 0), ?_⟩
   rw [q.as_sum, map_sum]; refine sum_eq_zero fun d hd => ?_
   have dm := c_M (hq (mem_support_iff.mp hd)); have d1 : d 1 ≠ 0 := fun _ => mem_support_iff.mp hd <| (c_7 hq d dm).symm.trans <|
    (show d 0 = m by omega) ▸ Polynomial.coeff_eq_zero_of_natDegree_lt (show P.natDegree < m by omega)
   simp [monomial_eq, Finsupp.prod_fintype, prod_univ_two, zero_pow d1]
def c_am (f0 f1 : c_c) : Prop :=
 c_f f0 ≠ 0 ∧ c_f f1 ≠ 0 ∧ IsRelPrime (c_f f0) (c_f f1) ∧ f0 ≠ 0 ∧ f1 ≠ 0 ∧
 IsRelPrime f0 f1 ∧ ∀ g, X 2 * g ∈ c_s f0 f1 → g ∈ c_s f0 f1
lemma c_ab {f0 f1 : c_c} {n : ℕ} (hn : 1 ≤ n) (hf0 : f0.IsHomogeneous n) (hf1 : f1.IsHomogeneous n) (hno : ∀ x, eval x f0 = 0 → eval x f1 = 0 → x 2 = 0 → x = 0) : c_am f0 f1 := by
 have ny : ∀ y : Fin 2 → ℂ, y ≠ 0 → eval y (c_f f0) = 0 → eval y (c_f f1) = 0 → False :=
  fun y hy e0 e1 => hy <| funext fun i => by
   have := hno ![y 0, y 1, 0] (s3_V y f0 ▸ e0) (s3_V y f1 ▸ e1) rfl
   fin_cases i <;> [exact congr_fun this 0; exact congr_fun this 1]
 have b0 : c_f f0 ≠ 0 := fun h => let ⟨y, hy, e⟩ := c_U (c_j hf1) hn; ny y hy (by simp [h]) e
 have b1 : c_f f1 ≠ 0 := fun h => let ⟨y, hy, e⟩ := c_U (c_j hf0) hn; ny y hy e (by simp [h])
 have bc : IsRelPrime (c_f f0) (c_f f1) := fun q h0 h1 => by
  have qn : q ≠ 0 := fun h => b0 (by simpa [h] using h0)
  rcases c_Q (c_j hf0) b0 h0 with ⟨_, _, qm⟩; by_contra nu
  obtain ⟨y, hy, e⟩ := c_U qm (Nat.pos_of_ne_zero (mt (c_Z qm qn).mpr nu)); exact ny y hy (let ⟨_, h⟩ := h0; by simp [h, e]) (let ⟨_, h⟩ := h1; by simp [h, e])
 have f0n : f0 ≠ 0 := fun h => b0 (by simp [h])
 refine ⟨b0, b1, bc, f0n, fun h => b1 (by simp [h]), fun p h0 h1 => by
  rcases c_Q hf0 f0n h0 with ⟨_, _, pm⟩; have hu := bc (map_dvd c_f h0) (map_dvd c_f h1); exact (c_Z pm fun h => f0n (by simpa [h] using h0)).mpr ((c_Z (c_j pm) hu.ne_zero).mp hu),
  fun g hm => ?_⟩
 rw [← sum_homogeneousComponent g]; refine Ideal.sum_mem _ fun k _ => ?_
 rcases c_r.mp hm with ⟨a0, a1, ha⟩; have hc := congr_arg (c_i (k + 1)) ha.symm; rw [mul_comm (X 2), s3_C _ 1 g _ (c_l 2), if_pos (by omega), Nat.add_sub_cancel,
  map_add, s3_C _ n a0 f0 hf0, s3_C _ n a1 f1 hf1] at hc
 set u := if n ≤ k + 1 then c_i (k + 1 - n) a0 else 0
 set v := if n ≤ k + 1 then c_i (k + 1 - n) a1 else 0
 have uv : c_i k g * X 2 = u * f0 + v * f1 := by rw [hc]; dsimp [u, v]; split_ifs <;> simp
 have hp : c_f u * c_f f0 + c_f v * c_f f1 = 0 := by simpa [c_f] using (congr_arg c_f uv).symm
 rcases bc.symm.dvd_of_dvd_mul_right (⟨-c_f v, by linear_combination hp⟩ : c_f f1 ∣ c_f u * c_f f0) with ⟨w, hw⟩
 have hv := mul_right_cancel₀ b1 (by linear_combination hp - hw * c_f f0 : c_f v * c_f f1 = -(w * c_f f0) * c_f f1); rcases (c_L (u - c_E w * f1)).mp (by simp [c_S, hw, mul_comm]) with ⟨u1, hu1⟩
 rcases (c_L (v + c_E w * f0)).mp (by simp [c_S, hv]) with ⟨v1, hv1⟩
 exact mul_left_cancel₀ (X_ne_zero (2 : Fin 3)) (by linear_combination uv + hu1 * f0 + hv1 * f1 :
  X 2 * c_i k g = X 2 * (u1 * f0 + v1 * f1)) ▸ c_r.mpr ⟨u1, v1, rfl⟩
lemma s3_g {d : ℕ} (hd : 3 ≤ d) (a : c_A d) (ha : ∀ i, a i ≠ 0) (gp : c_D a) : c_am (pderiv 0 (defEq a)) (pderiv 1 (defEq a)) :=
 have hf := c_J (by omega) a ha
 c_ab (by omega) (hf 0) (hf 1) fun _ => c_6 hd a gp
lemma c_ak {d : ℕ} (hd : 3 ≤ d) (a : c_A d) (ha : ∀ i, a i ≠ 0) (gp : c_D a) (g : c_c) (h : X 2 * g ∈ c_z a) : g ∈ c_z a := c_v.mpr ((s3_g hd a ha gp).2.2.2.2.2.2 _ (mul_assoc (X 2) g _ ▸ c_v.mp h))
lemma s3_N {J : Ideal c_c} {z : c_c} (hz : ∀ g, z * g ∈ J → g ∈ J) : ∀ m g, z ^ m * g ∈ J → g ∈ J
 | 0, _, h => by simpa using h
 | m + 1, g, h => s3_N hz m g (hz _ (by rwa [pow_succ', mul_assoc] at h))
lemma s3_Z {d : ℕ} (hd : 3 ≤ d) (a : c_A d) (ha : ∀ i, a i ≠ 0)
  (gp : c_D a) (g : c_c) : g ∈ saturatedJacobianIdeal a ↔ ∃ m : ℕ, X 2 ^ m * g ∈ jacobianIdeal a := by
 have hf := c_J (by omega) a ha; let J := jacobianIdeal a; rcases s3_g hd a ha gp with ⟨b0, b1, bc, _, _, _, _⟩
 rw [saturatedJacobianIdeal, mem_iSup_of_directed _ (s3_a _ _)]; refine ⟨fun ⟨m, hm⟩ => ⟨m, mul_comm g (X 2 ^ m) ▸ mem_colon.mp hm _
  (Ideal.pow_mem_pow (c_p ⟨2, rfl⟩ : X 2 ∈ irrelevantIdeal) m)⟩, fun ⟨m, hm⟩ => ?_⟩
 let N := 2 * (d - 1) - 1; have gn : ∀ t, irrelevantIdeal ^ t ≤ Ideal.span {P : c_c | P.IsHomogeneous t} := fun t => by
  induction t with
  | zero =>
   rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]; exact c_p (isHomogeneous_one (Fin 3) ℂ)
  | succ t ih =>
   rw [pow_succ', Ideal.mul_le]; intro x hx y hy; rcases mem_span_range_iff_exists_fun.mp hx with ⟨c, rfl⟩
   let S := Ideal.span {P : c_c | P.IsHomogeneous (t + 1)}
   rw [sum_mul]; refine S.sum_mem fun i _ => mul_assoc (c i) (X i) y ▸ S.mul_mem_left _
    (span_induction (fun q hq => c_p (c_o (c_l i) hq (add_comm 1 t))) (by simp)
     (fun _ _ _ _ u v => by rw [mul_add]; exact S.add_mem u v)
     (fun r _ _ h => by rw [smul_eq_mul, mul_left_comm]; exact S.mul_mem_left r h) (ih hy))
 have ir : irrelevantIdeal ^ N ≤ Ideal.span {(X 2 : c_c)} ⊔ J := (gn N).trans <| Ideal.span_le.mpr fun P hP => by
  rcases c_r.mp (s3_5 (by omega) (c_j (hf 0)) (c_j (hf 1)) b0 b1 bc le_rfl (c_j hP)) with ⟨u, v, uv⟩
  rcases (c_L (P - (c_E u * pderiv 0 (defEq a) + c_E v * pderiv 1 (defEq a)))).mp
   (by simp [c_S, uv]) with ⟨Q, hQ⟩
  exact mem_span_singleton_sup.mpr ⟨Q, _, J.add_mem (J.mul_mem_left (c_E u) (c_p ⟨0, rfl⟩))
   (J.mul_mem_left (c_E v) (c_p ⟨1, rfl⟩)), by linear_combination -hQ⟩
 have ps : ∀ t, (irrelevantIdeal ^ N) ^ t ≤ Ideal.span {(X 2 : c_c) ^ t} ⊔ J := fun t => by
  induction t with
  | zero => simp [Ideal.one_eq_top]
  | succ t ih =>
   rw [pow_succ', Ideal.mul_le]; intro x hx y hy; rcases mem_span_singleton_sup.mp (ir hx) with ⟨q1, j1, h1, rfl⟩
   rcases mem_span_singleton_sup.mp (ih hy) with ⟨q2, j2, h2, rfl⟩
   exact mem_span_singleton_sup.mpr ⟨q1 * q2, _, J.add_mem (J.mul_mem_left (q1 * X 2) h2)
    (J.mul_mem_left (q2 * X 2 ^ t + j2) h1), by rw [pow_succ']; ring⟩
 refine ⟨N * m, mem_colon.mpr fun r hr => ?_⟩
 rcases mem_span_singleton_sup.mp (ps m (pow_mul irrelevantIdeal N m ▸ hr)) with ⟨q, j, hj, rfl⟩
 change g * _ ∈ J; rw [show g * (q * X 2 ^ m + j) = q * (X 2 ^ m * g) + g * j by ring]
 exact J.add_mem (J.mul_mem_left _ hm) (J.mul_mem_left _ hj)
noncomputable def c_e (M : c_u) (I : Ideal c_c) (q : ℕ) : Submodule ℂ c_k := (c_d I q).map (c_f.comp (c_g M)).toLinearMap
lemma c_F (M : c_u) (I : Ideal c_c) (q : ℕ) : c_e M I q ≤ c_b q := by rintro _ ⟨_, ⟨_, h⟩, rfl⟩; exact c_j (c_T M h)
lemma s3_1 {I : Ideal c_c} {q : ℕ} {y : c_k} : y ∈ c_e 1 I q ↔ ∃ P ∈ c_d I q, c_f P = y := by simp [c_e, s3_I]
lemma s3_Q {M : c_u} (hM : ∀ i : Fin 2, c_g M (X i.castSucc) = X i.castSucc)
  (I : Ideal c_c) (q : ℕ) (i : Fin 2) : c_m (X i) (c_e M I q) ≤ c_e M I (q + 1) := by
 rintro _ ⟨_, ⟨P, ⟨hI, hq⟩, rfl⟩, rfl⟩; refine ⟨X i.castSucc * P, ⟨I.mul_mem_left _ hI, c_o (c_l _) hq (add_comm 1 q)⟩, ?_⟩
 change c_f (c_g M (X i.castSucc * P)) = _; rw [map_mul, hM i, map_mul]; fin_cases i <;> simp [c_f]
lemma s3_O {M : c_u} (hM : IsUnit M.det) {I : Ideal c_c} (hn : ∀ g, c_g M⁻¹ (X 2) * g ∈ I → g ∈ I) (q : ℕ) :
    (q + 1 : ℤ) - finrank ℂ (c_e M I q) = c_a I q - c_a I ((q : ℤ) - 1) := by
  have := c_ai I; let e := c_X M hM; let z := e.symm (X 2); have zh := c_T M⁻¹ (c_l 2); have zn : z ≠ 0 := fun h => X_ne_zero (R := ℂ) (2 : Fin 3) (by simpa [z] using congr_arg e h)
  let φ := (c_f.comp (c_g M)).toLinearMap.comp (c_d I q).subtype; have hk : ∀ x : c_d I q, x ∈ LinearMap.ker φ ↔ z ∣ x.1 := fun x => (c_L (e x.1)).trans
    ⟨fun ⟨r, hr⟩ => ⟨e.symm r, by rw [← map_mul]; exact (e.symm_apply_apply x.1).symm.trans (congr_arg e.symm hr)⟩,
     fun ⟨r, hr⟩ => ⟨e r, by rw [hr, map_mul]; exact congr_arg (· * e r) (e.apply_symm_apply (X 2))⟩⟩
  have hd := LinearMap.finrank_range_add_finrank_ker φ; rw [show LinearMap.range φ = c_e M I q by ext; simp [φ, c_e]] at hd
  by_cases hq : q = 0
  · subst hq; rw [show LinearMap.ker φ = ⊥ from (Submodule.eq_bot_iff _).mpr fun x hx =>
      Subtype.ext (s3_z x.2.2 zh (by omega) ((hk x).mp hx)), finrank_bot, add_zero] at hd
    have := s3_3 0; simp [c_a]; omega
  · let ψ : c_d I (q - 1) →ₗ[ℂ] LinearMap.ker φ :=
      ⟨⟨fun g => ⟨⟨z * g.1, I.mul_mem_left _ g.2.1, c_o zh g.2.2 (by omega)⟩, (hk _).mpr ⟨g.1, rfl⟩⟩,
        fun _ _ => Subtype.ext (Subtype.ext (mul_add _ _ _))⟩,
       fun _ _ => Subtype.ext (Subtype.ext (mul_smul_comm _ _ _))⟩
    rw [← (LinearEquiv.ofBijective ψ ⟨fun _ _ h => Subtype.ext (mul_left_cancel₀ zn (congr_arg (·.1.1) h)),
      fun x => let ⟨r, hr⟩ := (hk x.1).mp x.2
        ⟨⟨r, hn r (hr ▸ x.1.2.1), c_t x.1.2.2 zh zn hr (by omega)⟩, Subtype.ext (Subtype.ext hr.symm)⟩⟩).finrank_eq] at hd
    have h1 := s3_t q; have h2 := s3_t (q - 1); dsimp only [c_q] at h1 h2; rw [if_neg (by omega)] at h1; rw [if_neg (by omega), show ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 by omega] at h2
    rw [c_a, if_neg (by omega), c_a, if_neg (by omega), Int.toNat_natCast, show ((q : ℤ) - 1).toNat = q - 1 by omega]
    have : (finrank ℂ (c_e M I q) : ℤ) + finrank ℂ (c_d I (q - 1)) =
      finrank ℂ (c_d I q) := by exact_mod_cast hd
    linarith
lemma s3_U {I : Ideal c_c} (hn : ∀ g, X 2 * g ∈ I → g ∈ I) (q : ℕ) : (q + 1 : ℤ) - finrank ℂ (c_e 1 I q) = c_a I q - c_a I ((q : ℤ) - 1) := s3_O (M := 1) (by simp) (by simpa [s3_I] using hn) q
lemma c_ac (s : ℕ) : c_m (X 0) (c_b s) ⊔ c_m (X 1) (c_b s) = c_b (s + 1) := by
 refine le_antisymm (sup_le (by rintro _ ⟨_, h, rfl⟩; exact c_o (c_l 0) h (add_comm 1 s))
  (by rintro _ ⟨_, h, rfl⟩; exact c_o (c_l 1) h (add_comm 1 s))) fun p hp => ?_
 classical
 rw [p.as_sum]; refine sum_mem fun d hd => ?_; have := c_M (hp (mem_support_iff.mp hd)); rw [show monomial d (coeff d p) = C (coeff d p) * (X 0 ^ d 0 * X 1 ^ d 1) by
  simp [monomial_eq, Finsupp.prod_fintype, prod_univ_two]]
 by_cases h : 0 < d 0
 · exact mem_sup_left ⟨C (coeff d p) * (X 0 ^ (d 0 - 1) * X 1 ^ d 1),
   c_K _ (c_o (c_B 0 _) (c_B 1 _) (by omega)),
   by change X 0 * _ = _; (conv_rhs => rw [← Nat.sub_add_cancel h, pow_succ]); ring⟩
 · exact mem_sup_right ⟨C (coeff d p) * (X 0 ^ d 0 * X 1 ^ (d 1 - 1)),
   c_K _ (c_o (c_B 0 _) (c_B 1 _) (by omega)),
   by change X 1 * _ = _; (conv_rhs => rw [← Nat.sub_add_cancel (by omega : 0 < d 1), pow_succ]); ring⟩
lemma c_V (I : Ideal c_c) {q : ℕ} (h : c_e 1 I q = c_b q) : c_e 1 I (q + 1) = c_b (q + 1) :=
 have h1 : ∀ i : Fin 2, c_g 1 (X i.castSucc) = X i.castSucc := fun _ => by simp [s3_I]
 le_antisymm (c_F 1 I _) (by rw [← c_ac q, ← h]; exact sup_le (s3_Q h1 I q 0) (s3_Q h1 I q 1))
lemma s3_W {I : Ideal c_c} (hn : ∀ g, X 2 * g ∈ I → g ∈ I) {m : ℕ} (hm : c_e 1 I m = c_b m) :
  ∀ r, c_e 1 I (m + r) = c_b (m + r) ∧ c_a I (m + r : ℕ) = c_a I ((m : ℤ) - 1)
 | 0 => by
  simp only [Nat.add_zero]; have h := s3_U hn m; rw [hm, c_H] at h; exact ⟨hm, by omega⟩
 | r + 1 => by
  rcases s3_W hn hm r with ⟨hp, hc⟩; rw [← Nat.add_assoc]; have p' := c_V I hp; have h := s3_U hn (m + r + 1); rw [p', c_H, show ((m + r + 1 : ℕ) : ℤ) - 1 = (m + r : ℕ) by omega, hc] at h
  exact ⟨p', by omega⟩
lemma s3_0 : IsRelPrime (X 0 : c_k) (X 1) :=
 (s3_i (c_l 0) (X_ne_zero 0)).isRelPrime_iff_not_dvd.mpr fun ⟨_, h⟩ => by simpa using congr_arg (eval ![0, 1]) h
lemma c_an {g0 g1 : c_k} {n : ℕ} (hn : 2 ≤ n) (h0 : g0.IsHomogeneous n) (h1 : g1.IsHomogeneous n) (h1n : g1 ≠ 0) (hc : IsRelPrime g0 g1) {k : ℕ} (hk : k ≤ 2 * n - 2) {p : c_k} (hp : p.IsHomogeneous k) (pn : p ∉ c_s g0 g1) : ∃ r, r.IsHomogeneous (2 * n - 2 - k) ∧ p * r ∉ c_s g0 g1 := by
 obtain ⟨m, hm⟩ : ∃ m, m = 2 * n - 2 - k := ⟨_, rfl⟩
 induction m generalizing k p with
 | zero => exact ⟨1, hm ▸ isHomogeneous_one _ _, by simpa using pn⟩
 | succ m ih =>
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, X i * p ∉ c_s g0 g1 := by
   by_contra h; push Not at h
   exact pn (c_3 h0 h1 h1n hc (by omega) (c_l 0) (c_l 1) (X_ne_zero 0) s3_0 hp (h 0) (h 1))
  obtain ⟨r, hr, pr⟩ := ih (by omega) (c_o (c_l i) hp (add_comm 1 k)) hi (by omega); exact ⟨X i * r, c_o (c_l i) hr (by omega), by rwa [← mul_assoc, mul_comm p]⟩
lemma s3_J {d : ℕ} (hd : 3 ≤ d) (a : c_A d) (ha : IsEssArr a) (gp : c_D a) (tau : ℕ) (htau : s3_T a tau) :
  (∀ q : ℤ, 2 * ((d - 1 : ℕ) : ℤ) - 2 ≤ q → c_a (c_z a) q = ((d - 1 : ℕ) : ℤ) ^ 2 - tau) ∧
  (∀ k : ℕ, (nf a k : ℤ) = ((d - 1 : ℕ) : ℤ) ^ 2 - tau - c_a (c_z a) ((k : ℤ) - (d - 1 : ℕ)) -
   c_a (c_z a) (2 * ((d - 1 : ℕ) : ℤ) - 3 - k)) := by
 have := c_x (Fin 2); have := c_x (Fin 3); have := c_ai
 let n := d - 1; let f (i : Fin 3) := pderiv i (defEq a); let K := c_z a
 let J0 := c_s (f 0) (f 1); let Jf := jacobianIdeal a; let If := saturatedJacobianIdeal a
 let Jb := c_s (c_f (f 0)) (c_f (f 1)); have fh := c_J (by omega) a ha.1; rcases s3_g hd a ha.1 gp with ⟨b0, b1, bc, f0n, f1n, cop, nzd⟩
 have jJ : J0 ≤ Jf := Ideal.span_le.mpr (by
  rintro _ (rfl | rfl) <;> [exact c_p ⟨0, rfl⟩; exact c_p ⟨1, rfl⟩])
 have jI : Jf ≤ If := fun g h => (s3_Z hd a ha.1 gp g).mpr ⟨0, by simpa using h⟩
 have nK := c_ak hd a ha.1 gp; have nI : ∀ g, X 2 * g ∈ If → g ∈ If := fun g h =>
  let ⟨m, hm⟩ := (s3_Z hd a ha.1 gp _).mp h; (s3_Z hd a ha.1 gp g).mpr ⟨m + 1, by rwa [pow_succ, mul_assoc]⟩
 have hJb : ∀ t, c_e 1 J0 t = Jb.restrictScalars ℂ ⊓ c_b t := fun t => le_antisymm
  (fun _ hy => by rcases s3_1.mp hy with ⟨_, ⟨hP, ht⟩, rfl⟩; exact ⟨s3_F c_f.toRingHom hP, c_j ht⟩)
  (fun _ ⟨hy, ht⟩ => by
   rcases s3_D (c_j (fh 0)) (c_j (fh 1)) ht hy with ⟨u, v, hu, hv, rfl⟩
   by_cases h : n ≤ t; swap; · rw [if_neg h] at hu hv; simp [hu, hv]
   rw [if_pos h] at hu hv; exact s3_1.mpr ⟨c_E u * f 0 + c_E v * f 1, ⟨c_r.mpr ⟨_, _, rfl⟩,
    (c_o (c_aj hu) (fh 0) (by omega)).add (c_o (c_aj hv) (fh 1) (by omega))⟩, by simp [f, c_S]⟩)
 let D (I : Ideal c_c) (t : ℕ) : ℤ := c_a I t - c_a I ((t : ℤ) - 1); let N := 2 * n - 2; have hst : ∀ {I}, J0 ≤ I → (∀ g, X 2 * g ∈ I → g ∈ I) → ∀ q : ℤ, 2 * (n : ℤ) - 2 ≤ q → c_a I q = c_a I N :=
  fun {I} hI hn q hq => by
   lift q to ℕ using (by omega); by_cases e : q = N; · rw [e]
   have h1 := (s3_W hn (m := N + 1) (le_antisymm (c_F 1 I _) fun y hy => map_mono (c_N hI _)
    (show y ∈ c_e 1 J0 _ by rw [hJb]; exact ⟨s3_5 (by omega) (c_j (fh 0)) (c_j (fh 1)) b0 b1 bc (by omega) hy, hy⟩))
    (q - (N + 1))).2
   rwa [Nat.add_sub_cancel' (by omega), show ((N + 1 : ℕ) : ℤ) - 1 = N by omega] at h1
 have tel : ∀ I (m : ℕ), ∑ t ∈ range (m + 1), D I t = c_a I m := fun I m => by
  induction m with | zero => simp [D, c_a] | succ m ih => rw [sum_range_succ, ih]; dsimp only [D]; push_cast; ring
 have hD : ∀ {I}, (∀ g, X 2 * g ∈ I → g ∈ I) → ∀ t : ℕ, D I t = (t + 1 : ℤ) - finrank ℂ (c_e 1 I t) := fun hn t => (s3_U hn t).symm
 let sb (I : Ideal c_c) (t : ℕ) := (c_e 1 I t).comap (c_b t).subtype; have qr : ∀ {I}, (∀ g, X 2 * g ∈ I → g ∈ I) → ∀ t : ℕ, (finrank ℂ (c_b t ⧸ sb I t) : ℤ) = D I t := fun {I} hn t => by
  have h := finrank_quotient_add_finrank (sb I t); rw [c_0 (c_F 1 I t), c_H] at h; rw [hD hn t]; omega
 have : ∀ I t, Module.Finite ℂ (c_b t ⧸ sb I t) := fun _ _ => .quotient _ _
 let bN := Module.finBasisOfFinrankEq ℂ (c_b N ⧸ sb J0 N) <| Int.ofNat.inj
  (show (finrank ℂ (c_b N ⧸ sb J0 N) : ℤ) = (1 : ℕ) by
   rw [qr nzd, hD nzd, hJb, s3_Y (c_j (fh 0)) (c_j (fh 1)) b0 b1 bc]; dsimp only; rw [if_neg (by omega), if_pos (by omega), c_H, show ((N : ℤ) - n).toNat = n - 2 by omega]; omega)
 let φ : c_b N →ₗ[ℂ] ℂ := (bN.coord 0).comp (sb J0 N).mkQ; have hφ : ∀ p : c_b N, φ p = 0 ↔ p.1 ∈ Jb := fun p =>
  ⟨fun h => by
   have q : p.1 ∈ c_e 1 J0 N := (c_Y (sb J0 N)).mp (bN.ext_elem fun i => by fin_cases i; simpa [φ] using h)
   rw [hJb] at q; exact q.1, fun h => by
   change bN.coord 0 (Submodule.Quotient.mk p) = 0; rw [(c_Y (sb J0 N)).mpr (show p.1 ∈ c_e 1 J0 N by rw [hJb]; exact ⟨h, p.2⟩), map_zero]⟩
 have hpr : ∀ j ≤ N, D J0 j ≤ D If j + D K (N - j) := fun j hj => by
  let m := N - j
  let B0 : c_e 1 If j →ₗ[ℂ] c_b m →ₗ[ℂ] ℂ := .mk₂ ℂ
   (fun p q => φ ⟨p.1 * q.1, c_o (c_F 1 If j p.2) q.2 (by omega)⟩)
   (fun _ _ _ => by rw [← map_add]; exact congr_arg φ (Subtype.ext (add_mul _ _ _)))
   (fun _ _ _ => by rw [← map_smul]; exact congr_arg φ (Subtype.ext (smul_mul_assoc _ _ _)))
   (fun _ _ _ => by rw [← map_add]; exact congr_arg φ (Subtype.ext (mul_add _ _ _)))
   (fun _ _ _ => by rw [← map_smul]; exact congr_arg φ (Subtype.ext (mul_smul_comm _ _ _)))
  let B : c_e 1 If j →ₗ[ℂ] Module.Dual ℂ (c_b m ⧸ sb K m) :=
   ⟨⟨fun p => (sb K m).liftQ (B0 p) fun q hq => (hφ _).mpr <| by
     rcases s3_1.mp p.2 with ⟨P, ⟨pI, _⟩, pP⟩; rcases s3_1.mp hq with ⟨G, ⟨gK, _⟩, qG⟩
     rcases (s3_Z hd a ha.1 gp P).mp pI with ⟨M, hM⟩; rcases mem_span_range_iff_exists_fun.mp hM with ⟨u, hu⟩
     have qG' : c_f G = q.1 := qG; change p.1 * q.1 ∈ Jb; rw [← pP, ← qG', ← map_mul]; refine s3_F c_f.toRingHom (s3_N nzd M _ ?_)
     rw [← mul_assoc, ← hu, sum_univ_three, add_mul, add_mul, mul_right_comm _ _ G,
      mul_right_comm (u 1), mul_assoc (u 2), mul_comm (f 2)]
     exact J0.add_mem (J0.add_mem (J0.mul_mem_left _ (c_p (Or.inl rfl)))
      (J0.mul_mem_left _ (c_p (Or.inr rfl)))) (J0.mul_mem_left _ (c_v.mp gK)),
    fun p1 p2 => LinearMap.ext fun z => Quotient.induction_on _ z fun q => by change B0 (p1 + p2) q = B0 p1 q + B0 p2 q; simp⟩,
   fun c p => LinearMap.ext fun z => Quotient.induction_on _ z fun q => by change B0 (c • p) q = c • B0 p q; simp⟩
  have := c_y (c_F 1 If j); have dB := LinearMap.finrank_range_add_finrank_ker B; rw [s3_e (fun x : LinearMap.ker B => (⟨x.1.1, show x.1.1 ∈ c_e 1 J0 j by
    rw [hJb]; exact ⟨Classical.byContradiction fun hn =>
     let ⟨r, hr, pr⟩ := c_an (by omega) (c_j (fh 0)) (c_j (fh 1)) b1 bc hj (c_F 1 If j x.1.2) hn
     pr ((hφ _).mp (LinearMap.congr_fun x.2 (c_al ⟨r, hr⟩))), c_F 1 If j x.1.2⟩⟩ : c_e 1 J0 j))
   (fun y : c_e 1 J0 j => ⟨⟨y.1, map_mono (c_N (jJ.trans jI) j) y.2⟩, LinearMap.ext fun z =>
    Quotient.induction_on _ z fun _ => (hφ _).mpr (Jb.mul_mem_right _ ((hJb j).le y.2).1)⟩)
   (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)] at dB
  have rl := Submodule.finrank_le (LinearMap.range B); rw [Subspace.dual_finrank_eq] at rl; rw [hD nzd j, hD nI j, ← qr nK m]; dsimp only [J0, f, K] at dB rl; omega
 have f2n : f 2 ≠ 0 := fun h => absurd (mdr_le a ⟨![0, 0, 1], ⟨2, one_ne_zero⟩,
  fun i => by fin_cases i <;> [exact isHomogeneous_zero _ _ _; exact isHomogeneous_zero _ _ _; exact isHomogeneous_one _ _],
  by simp [sum_univ_three, f, h]⟩) (by have := s3_o (by omega) a ha; omega)
 have cJf : ∀ k : ℕ, c_a Jf k = c_a J0 k - c_a K ((k : ℤ) - n) := fun k => by
  have jc : ∀ P ∈ c_d Jf k, ∃ c : Fin 3 → c_c,
    (∀ i, if n ≤ k then (c i).IsHomogeneous (k - n) else c i = 0) ∧ P = ∑ i, c i * f i := fun P ⟨pJ, pk⟩ => by
   rcases mem_span_range_iff_exists_fun.mp pJ with ⟨q, hq⟩
   have hc := congr_arg (c_i k) hq; rw [c_O pk, map_sum] at hc; simp_rw [s3_C k n _ _ (fh _)] at hc
   exact ⟨fun i => if n ≤ k then c_i (k - n) (q i) else 0, fun i => by split_ifs <;> [exact c_w (k - n) (q i); rfl],
    by rw [← hc]; exact sum_congr rfl fun _ _ => by split_ifs <;> simp [f]⟩
  by_cases nk : n ≤ k; swap
  · have h0 : c_d Jf k = ⊥ := (Submodule.eq_bot_iff _).mpr fun P hP => by
     rcases jc P hP with ⟨c, hc, rfl⟩; simp [if_neg nk] at hc; simp [hc]
    rw [c_a, if_neg (by omega), c_a, if_neg (by omega), c_a, if_pos (by omega),
     Int.toNat_natCast, h0, show c_d J0 k = ⊥ from eq_bot_iff.mpr ((c_N jJ k).trans h0.le), sub_zero]
  let B := c_m (f 2) (c_h (k - n)); have bl : B ≤ c_d Jf k := by
   rintro _ ⟨g, hg, rfl⟩; exact ⟨Jf.mul_mem_right _ (c_p ⟨2, rfl⟩), c_o (fh 2) hg (by omega)⟩
  have := c_y (bl.trans inf_le_right); have d1 := finrank_sup_add_finrank_inf_eq (c_d J0 k) B; rw [le_antisymm (sup_le (c_N jJ k) bl) fun P hP => by
    rcases jc P hP with ⟨c, hc, rfl⟩; simp only [if_pos nk] at hc; rw [sum_univ_three]; exact add_mem_sup ⟨c_r.mpr ⟨_, _, rfl⟩, (c_o (hc 0) (fh 0) (by omega)).add
     (c_o (hc 1) (fh 1) (by omega))⟩ ⟨c 2, hc 2, mul_comm _ _⟩,
   show (c_d J0 k ⊓ B : Submodule ℂ _) = c_m (f 2) (c_d K (k - n)) from le_antisymm
    (by rintro _ ⟨⟨h0, _⟩, ⟨g, hg, rfl⟩⟩; exact ⟨g, ⟨c_v.mpr (mul_comm g (f 2) ▸ h0), hg⟩, rfl⟩)
    (by rintro _ ⟨g, ⟨gK, hg⟩, rfl⟩; exact ⟨⟨show f 2 * g ∈ J0 from mul_comm (f 2) g ▸ c_v.mp gK, (bl ⟨g, hg, rfl⟩).2⟩, g, hg, rfl⟩),
   c_G f2n, c_G f2n] at d1
  have : (finrank ℂ (c_d Jf k) : ℤ) + finrank ℂ (c_d K (k - n)) =
   finrank ℂ (c_d J0 k) + finrank ℂ (c_h (k - n)) := by exact_mod_cast d1
  rw [c_a, if_neg (by omega), c_a, if_neg (by omega), c_a, if_neg (by omega), Int.toNat_natCast,
   show ((k : ℤ) - n).toNat = k - n by omega]; linarith
 rcases htau with ⟨K0, hK0⟩
 have sI : c_a If N = tau := by let k1 := max K0 N; have h : finrank ℂ (c_d If k1) + _ = _ := hK0 k1 (le_max_left _ _); rw [← hst (jJ.trans jI) nI k1 (by omega), c_a, if_neg (by omega), Int.toNat_natCast]; omega
 have sJ : c_a J0 N = (n : ℤ) ^ 2 := by
  have h : 2 * c_a J0 N = _ := s3_4 (fh 0) (fh 1) f0n f1n cop N; dsimp only [c_q] at h; have eN : (N : ℤ) = 2 * n - 2 := by omega
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), eN] at h; exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num) (by rw [eN]; linear_combination h)
 have nfZ : ∀ k : ℕ, (nf a k : ℤ) = c_a Jf k - c_a If k := fun k => by
  have := c_1 (c_N jI k); have := c_1 (inf_le_right : c_d If k ≤ c_h k); change ((finrank ℂ (c_d If k) - finrank ℂ (c_d Jf k) : ℕ) : ℤ) = _; rw [c_a, if_neg (by omega), c_a, if_neg (by omega), Int.toNat_natCast]; omega
 have sm : ∑ j ∈ range (N + 1), (D If j + D K (N - j)) = tau + c_a K N := by
  rw [sum_add_distrib, tel, sI, show ∑ j ∈ range (N + 1), D K (N - j) = ∑ j ∈ range (N + 1), D K (N + 1 - 1 - j) from rfl,
   sum_range_reflect (D K), tel]
 have su : ∑ j ∈ range (N + 1), D J0 j = ∑ j ∈ range (N + 1), (D If j + D K (N - j)) :=
  le_antisymm (sum_le_sum fun j hj => hpr j (by rw [mem_range] at hj; omega)) <| by
   have h3 := nfZ (3 * n - 2); rw [cJf, hst le_rfl nzd _ (by omega), sJ, hst (jJ.trans jI) nI _ (by omega),
    sI, show ((3 * n - 2 : ℕ) : ℤ) - n = N by omega] at h3; rw [tel, sJ, sm]; omega
 have sK : c_a K N = (n : ℤ) ^ 2 - tau := by rw [tel, sJ, sm] at su; linarith
 have pe := (sum_eq_sum_iff_of_le fun j hj => hpr j (by rw [mem_range] at hj; omega)).mp su
 refine ⟨fun q hq => (hst (fun _ h => c_v.mpr (J0.mul_mem_right _ h)) nK q hq).trans sK, fun k => ?_⟩
 rw [nfZ, cJf]; by_cases hk : N ≤ k
 · rw [hst le_rfl nzd k (by omega), sJ, hst (jJ.trans jI) nI k (by omega), sI,
   show c_a K (2 * (n : ℤ) - 3 - k) = 0 from if_pos (by omega)]; ring
 let m := 2 * n - 3 - k; have hr := sum_range_add (D K) (m + 1) (k + 1); have k1 : c_a J0 k = c_a If k + ∑ j ∈ range (k + 1), D K (N - j) := by
  rw [← tel J0, ← tel If, ← sum_add_distrib]; exact sum_congr rfl fun j hj => pe j (mem_range.mpr (by rw [mem_range] at hj; omega))
 rw [show m + 1 + (k + 1) = N + 1 by omega, tel, tel, ← sum_range_reflect (fun j => D K (m + 1 + j)),
  sum_congr rfl fun j hj => show D K (m + 1 + (k + 1 - 1 - j)) = D K (N - j) from
   congr_arg (D K) (by rw [mem_range] at hj; omega), sK, show (m : ℤ) = 2 * n - 3 - k by omega] at hr
 linarith
lemma c_W : ∀ m, 1 ≤ m → ∀ q (V W : Submodule ℂ c_k), V ≤ c_b q → W ≤ c_b (q + 1) → c_m (X 0) V ≤ W → c_m (X 1) V ≤ W → finrank ℂ V = m → m + 1 ≤ finrank ℂ W ∧ (finrank ℂ W = m + 1 → ∃ g : c_k, g ≠ 0 ∧ g.IsHomogeneous (q + 1 - m) ∧ V = c_m g (c_b (m - 1)) ∧ W = c_m g (c_b m))
 | 0, hm, _, _, _, _, _, _, _, _ => by omega
 | m' + 1, _, q, V, W, Vq, Wq, w0, w1, Vm => by
  have := c_x (Fin 2); have := c_y Vq; have := c_y Wq; have mq := c_1 Vq; rw [Vm, c_H] at mq; have ml : ∀ (g : c_k) k, c_m (X 0) (c_m g (c_b k)) ⊔ c_m (X 1) (c_m g (c_b k)) =
    c_m g (c_b (k + 1)) := fun g k => by
   have c : ∀ x : c_k, c_m x (c_m g (c_b k)) = c_m g (c_m x (c_b k)) := fun _ => by
    ext; constructor <;> (rintro ⟨_, ⟨p, h, rfl⟩, rfl⟩; exact ⟨_, ⟨p, h, rfl⟩, mul_left_comm _ _ _⟩)
   rw [← c_ac k, c, c]; exact (Submodule.map_sup _ _ _).symm
  by_cases m0 : m' = 0
  · subst m0; have : Nontrivial V := Module.nontrivial_of_finrank_pos (show 0 < finrank ℂ V by omega)
    obtain ⟨⟨g, gV⟩, g0⟩ := exists_ne (0 : V); have gn : g ≠ 0 := fun h => g0 (Subtype.ext h)
    have Ve : V = c_m g (c_b 0) := (eq_of_le_of_finrank_eq
     (by rintro _ ⟨p, hp, rfl⟩; rcases c_R hp with ⟨c, rfl⟩; simpa [Algebra.smul_def, mul_comm] using V.smul_mem c gV)
     (by rw [c_G gn, c_H, Vm])).symm
    have sb : c_m g (c_b 1) ≤ W := ml g 0 ▸ Ve ▸ sup_le w0 w1; exact ⟨by simpa [c_G gn, c_H] using c_1 sb, fun W2 =>
     ⟨g, gn, Vq gV, Ve, (eq_of_le_of_finrank_eq sb (by rw [c_G gn, c_H, W2])).symm⟩⟩
  · let V' : Submodule ℂ c_k :=
     c_b (q - 1) ⊓ (V.comap (LinearMap.mulLeft ℂ (X 0)) ⊓ V.comap (LinearMap.mulLeft ℂ (X 1)))
    have v0 : c_m (X 0) V' ≤ V := by rintro _ ⟨_, h, rfl⟩; exact h.2.1
    have v1 : c_m (X 1) V' ≤ V := by rintro _ ⟨_, h, rfl⟩; exact h.2.2
    have := c_y w0; have := c_y w1; have := c_y (inf_le_left : V' ≤ c_b (q - 1))
    set r1 := finrank ℂ V'; have rv : finrank ℂ (c_m (X 0) V') = r1 := c_G (X_ne_zero 0) V'; have r2 : finrank ℂ (c_m (X 0 * X 1) V') = r1 := c_G (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) V'
    let S := c_m (X 0) V ⊔ c_m (X 1) V; have md : finrank ℂ S + _ = _ := finrank_sup_add_finrank_inf_eq (c_m (X 0) V) (c_m (X 1) V); have sl : finrank ℂ S ≤ finrank ℂ W := c_1 (sup_le w0 w1); rw [c_G (X_ne_zero 0) V, c_G (X_ne_zero 1) V, Vm,
     show (c_m (X 0) V ⊓ c_m (X 1) V : Submodule ℂ _) = c_m (X 0 * X 1) V' from le_antisymm
      (by
        rintro _ ⟨⟨p1, h1, rfl⟩, ⟨p2, h2, he⟩⟩; rcases s3_0.symm.dvd_of_dvd_mul_left ⟨p2, he.symm⟩ with ⟨p, rfl⟩
        have e2 : p2 = X 0 * p := mul_left_cancel₀ (X_ne_zero (1 : Fin 2))
         (by change X 1 * p2 = X 0 * (X 1 * p) at he; linear_combination he)
        exact ⟨p, ⟨c_t (Vq h1) (c_l 1) (X_ne_zero 1) rfl (by omega),
         show X 0 * p ∈ V from e2 ▸ h2, h1⟩, mul_assoc _ _ _⟩)
      (by rintro _ ⟨p, h, rfl⟩; exact ⟨⟨X 1 * p, h.2.2, (mul_assoc _ _ _).symm⟩,
        ⟨X 0 * p, h.2.1, show X 1 * (X 0 * p) = X 0 * X 1 * p by ring⟩⟩), r2] at md
    have vl : r1 ≤ m' := by
     have le := c_1 v0; rw [rv, Vm] at le; by_contra gt
     have e0 := eq_of_le_of_finrank_eq v0 (by rw [rv, Vm]; omega)
     have hd : ∀ k, ∀ u ∈ V, (X 0 : c_k) ^ k ∣ u := fun k => by
      induction k with
      | zero => exact fun _ _ => one_dvd _
      | succ k ih =>
       intro u hu; rcases e0 ▸ hu with ⟨v, hv, rfl⟩; rw [pow_succ']; exact mul_dvd_mul_left _ (s3_0.pow_left.dvd_of_dvd_mul_right (mul_comm (X 1) v ▸ ih _ (v1 ⟨v, hv, rfl⟩)))
     rw [show V = ⊥ from (Submodule.eq_bot_iff _).mpr fun u hu => s3_z (Vq hu) (c_B 0 (q + 1))
      (by omega) (hd _ u hu), finrank_bot] at Vm; omega
    refine ⟨by omega, fun We => ?_⟩
    obtain ⟨g, gn, gh, _, Ve⟩ := (c_W m' (by omega) (q - 1) V' V inf_le_left
     (by rwa [Nat.sub_add_cancel (by omega)]) v0 v1 (by omega)).2 (by omega)
    exact ⟨g, gn, (show q - 1 + 1 - m' = q + 1 - (m' + 1) by omega) ▸ gh, Ve,
     (eq_of_le_of_finrank_eq (sup_le w0 w1 : S ≤ W) (show finrank ℂ S = _ by rw [We]; omega)).symm.trans (Ve ▸ ml g m')⟩
lemma c_ao {m t : ℕ} (H : Fin m → c_c) (hH : ∀ i, (H i).IsHomogeneous t) (ne : ∃ i, H i ≠ 0) (cop : ∀ p, (∀ i, p ∣ H i) → IsUnit p) : ∃ D : ℕ, ∃ R : c_k, R ≠ 0 ∧ R.IsHomogeneous D ∧ ∃ P : Fin m → c_c, rename Fin.succ R = ∑ i, P i * H i := by
 classical
 let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α := c_k)
 let _ := UniqueFactorizationMonoid.toNormalizedGCDMonoid c_k
 let e0 : c_c ≃ₐ[ℂ] Polynomial c_k := finSuccEquiv ℂ 2
 let M0 := nonZeroDivisors c_k; let ι := algebraMap c_k (FractionRing c_k); have hι := IsFractionRing.injective c_k (FractionRing c_k); have sm : ∀ (a : c_k) (q : Polynomial (FractionRing c_k)), a • q = .C (ι a) * q := fun _ _ => by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply c_k (FractionRing c_k), Polynomial.algebraMap_eq]
 let Hf (i : Fin m) := (e0 (H i)).map ι; let I := Ideal.span (Set.range Hf); rcases ne with ⟨i0, hi0⟩
 have ex : ∃ d, ∃ p ∈ I, p ≠ 0 ∧ p.natDegree = d := ⟨_, Hf i0, c_p ⟨i0, rfl⟩, fun h =>
  hi0 <| e0.injective <| (map_injective ι hι (h.trans (Polynomial.map_zero ι).symm)).trans (map_zero e0).symm, rfl⟩
 obtain ⟨g0, gI0, gn0, gd0⟩ := Nat.find_spec ex; have lc := inv_ne_zero (leadingCoeff_ne_zero.mpr gn0)
 let g := Polynomial.C g0.leadingCoeff⁻¹ * g0; have gI : g ∈ I := I.mul_mem_left _ gI0; have gm : g.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_C_mul lc, Polynomial.coeff_C_mul,
   ← Polynomial.leadingCoeff, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr gn0)]
 have gd : ∀ i, g ∣ Hf i := fun i => by
  by_cases hr : Hf i %ₘ g = 0; · exact ⟨Hf i /ₘ g, by simpa [hr] using (modByMonic_add_div (Hf i) g).symm⟩
  exact (Nat.find_min ex (gd0 ▸ natDegree_C_mul (p := g0) lc ▸ by
   simpa [degree_eq_natDegree hr, degree_eq_natDegree gm.ne_zero] using degree_modByMonic_lt (Hf i) gm)
   ⟨_, (show Hf i %ₘ g = Hf i - g * (Hf i /ₘ g) by linear_combination modByMonic_add_div (Hf i) g) ▸
    I.sub_mem (c_p ⟨i, rfl⟩) (I.mul_mem_right _ gI), hr, rfl⟩).elim
 have gu : IsUnit g := by
  let P0 := integerNormalization M0 g; obtain ⟨b, bM, bP⟩ := integerNormalization_spec M0 g; rw [sm] at bP; have hb : ι b ≠ 0 := (map_ne_zero_iff ι hι).mpr (nonZeroDivisors.ne_zero bM); have hd : ∀ i, P0.primPart ∣ e0 (H i) := fun i =>
   (P0.isPrimitive_primPart.dvd_iff_fraction_map_dvd_fraction_map (FractionRing c_k)).mpr <|
    let ⟨u, hu⟩ := gd i; ⟨.C (ι b)⁻¹ * (.C (ι P0.content) * u), by
     change Hf i = _; rw [hu, show P0.primPart.map ι * _ = .C (ι b)⁻¹ * (.C (ι P0.content) * P0.primPart.map ι) * u
      by ring, ← Polynomial.map_C, ← Polynomial.map_mul, ← P0.eq_C_content_mul_primPart, bP,
      ← mul_assoc (.C _) (.C _) g, ← Polynomial.C_mul, inv_mul_cancel₀ hb, Polynomial.C_1, one_mul]⟩
  have : P0.primPart.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit <| by
   simpa using (cop (e0.symm P0.primPart) fun i => let ⟨v, hv⟩ := hd i
    ⟨e0.symm v, by rw [← map_mul, ← hv, e0.symm_apply_apply]⟩).map e0.toRingHom.toMonoidHom
  have : (P0.map ι).natDegree = g.natDegree := by rw [bP, natDegree_C_mul hb]
  have := Polynomial.natDegree_map_le (f := ι) (p := P0); have : P0.primPart.natDegree = P0.natDegree := P0.natDegree_primPart; have h0 : g.natDegree = 0 := by omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0, show g.coeff 0 = 1 from h0 ▸ gm.leadingCoeff]; simp
 rcases mem_span_range_iff_exists_fun.mp (Ideal.eq_top_of_isUnit_mem I gI gu ▸ mem_top : (1 : Polynomial _) ∈ I) with ⟨Q, hQ⟩
 choose r rM hr using fun i => integerNormalization_spec M0 (Q i); let R0 : c_k := ∏ i, r i
 let P' (i : Fin m) := Polynomial.C (∏ j ∈ univ.erase i, r j) * integerNormalization M0 (Q i); have eP : Polynomial.C R0 = ∑ i, P' i * e0 (H i) := map_injective ι hι <| by
  rw [Polynomial.map_C, Polynomial.map_sum, sum_congr rfl fun i _ => show (P' i * e0 (H i)).map ι =
   .C (ι R0) * (Q i * Hf i) by
    dsimp only [P', Hf]; rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hr i, sm,
     ← mul_assoc, ← Polynomial.C_mul, ← map_mul, prod_erase_mul _ _ (mem_univ i), mul_assoc],
   ← mul_sum, hQ, mul_one]
 have er : ∀ p : c_k, e0 (rename Fin.succ p) = .C p := fun p =>
  AlgHom.congr_fun (algHom_ext fun _ => by simp [e0, finSuccEquiv_apply] :
   e0.toAlgHom.comp (rename Fin.succ) = IsScalarTower.toAlgHom ℂ c_k _) p
 obtain ⟨D, RD⟩ := c_P (prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (rM i) : R0 ≠ 0)
 have hc := congr_arg (c_i D) (e0.injective (by simp [er, eP, map_sum, map_mul]) :
  rename Fin.succ R0 = ∑ i, e0.symm (P' i) * H i)
 rw [← rename_homogeneousComponent, map_sum] at hc; simp_rw [s3_C D t _ _ (hH _)] at hc
 exact ⟨D, _, RD, c_w D R0, fun i => if t ≤ D then c_i (D - t) (e0.symm (P' i)) else 0,
  hc.trans (sum_congr rfl fun _ _ => by split_ifs <;> simp)⟩
lemma c_ad {σ : Type*} {m : ℕ} {a d : MvPolynomial σ ℂ} {b : Fin m → MvPolynomial σ ℂ} (cop : ∀ p, (∀ i, p ∣ b i) → IsUnit p) (hd : ∀ i, a ∣ d * b i) : a ∣ d := by
 by_cases d0 : d = 0; · exact d0 ▸ dvd_zero a
 classical
 let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α := MvPolynomial σ ℂ)
 let _ := UniqueFactorizationMonoid.toNormalizedGCDMonoid (MvPolynomial σ ℂ); rcases dvd_gcd (s := univ) fun i _ => dvd_mul_right d (b i) with ⟨q, hq⟩
 rcases isUnit_iff_dvd_one.mp (cop q fun i => (mul_dvd_mul_iff_left d0).mp (hq ▸ gcd_dvd (mem_univ i))) with ⟨u, hu⟩
 exact (dvd_gcd fun i _ => hd i).trans ⟨u, by rw [hq, mul_assoc, ← hu, mul_one]⟩
lemma c_ap {m q : ℕ} (B : Fin m → c_c) (hB : ∀ i, (B i).IsHomogeneous q) {i0 : Fin m} (hi : B i0 ≠ 0) : ∃ (c : ℕ) (G : c_c), G ≠ 0 ∧ G.IsHomogeneous c ∧ (∀ i, G ∣ B i) ∧ ∃ H : Fin m → c_c, (∀ i, B i = G * H i) ∧ (∀ i, (H i).IsHomogeneous (q - c)) ∧ ∀ r, (∀ i, r ∣ H i) → IsUnit r := by
 classical
 let _ := UniqueFactorizationMonoid.strongNormalizationMonoid (α := c_c)
 let _ := UniqueFactorizationMonoid.toNormalizedGCDMonoid c_c
 let G := univ.gcd B; have Gd : ∀ i, G ∣ B i := fun i => gcd_dvd (mem_univ i)
 have Gn : G ≠ 0 := fun h => hi (zero_dvd_iff.mp (h ▸ Gd i0))
 rcases c_Q (hB i0) hi (Gd i0) with ⟨c, _, Gh⟩; choose H hH using Gd
 exact ⟨c, G, Gn, Gh, fun i => ⟨H i, hH i⟩, H, hH, fun i => c_t (hB i) Gh Gn (hH i) (by omega), fun r hr =>
  let ⟨w, hw⟩ := dvd_gcd (s := univ) fun i _ => hH i ▸ mul_dvd_mul_left G (hr i)
  .of_mul_eq_one w (mul_left_cancel₀ Gn (by rw [← mul_assoc, ← hw, mul_one]))⟩
lemma c_ae {d : ℕ} (hd : 1 ≤ d) (a : c_A d) (ha : ∀ i, a i ≠ 0) {q : ℕ} {g : c_c} (hg : g.IsHomogeneous q) (gn : g ≠ 0) (hm : g ∈ c_z a) : HasJacSyzygy a q := by
 have hf := c_J hd a ha; rcases s3_D (hf 0) (hf 1) (hg.mul (hf 2)) (c_v.mp hm) with ⟨u, v, hu, hv, uv⟩
 rw [if_pos (by omega), Nat.add_sub_cancel] at hu hv; exact ⟨![-u, -v, g], ⟨2, gn⟩, fun k => by fin_cases k <;> simp [hu.neg, hv.neg, hg],
  by rw [sum_univ_three]; dsimp; linear_combination uv⟩
lemma c_aq {U : Ideal c_c} {s : ℕ} (nU : ∀ g, X 2 * g ∈ U → g ∈ U) (Us : c_e 1 U s = c_b s) (ne : c_d U s ≠ c_h s) : ∃ (c : Fin 2 → ℂ) (w : c_c), w.IsHomogeneous s ∧ w ∉ U ∧ ∀ i, (X i.castSucc - C (c i) * X 2) * w ∈ U := by
 have := c_x (Fin 3); have U1 := c_V U Us
 let sb (t : ℕ) := (c_d U t).comap (c_h t).subtype; let V (t : ℕ) := c_h t ⧸ sb t; have : FiniteDimensional ℂ (V s) := Module.Finite.quotient _ _; have : Nontrivial (V s) := Quotient.nontrivial_iff.mpr fun ht =>
  ne (le_antisymm inf_le_right fun w hw => show (⟨w, hw⟩ : c_h s) ∈ sb s from ht ▸ trivial)
 let mR (i : Fin 3) : c_h s →ₗ[ℂ] c_h (s + 1) :=
  ⟨⟨fun w => ⟨X i * w.1, c_o (c_l i) w.2 (add_comm 1 s)⟩, fun _ _ => Subtype.ext (mul_add _ _ _)⟩,
   fun _ _ => Subtype.ext (mul_smul_comm _ _ _)⟩
 let mO (i : Fin 3) : V s →ₗ[ℂ] V (s + 1) := mapQ (sb s) (sb (s + 1)) (mR i) fun w hw => ⟨U.mul_mem_left _ hw.1, (mR i w).2⟩
 let ez := LinearEquiv.ofBijective (mO 2)
  ⟨LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr fun x => Quotient.induction_on _ x fun w (hw : mO 2 _ = 0) =>
   (c_Y _).mpr ⟨nU _ ((c_Y (sb (s + 1))).mp hw).1, w.2⟩,
   fun y => Quotient.induction_on _ y fun ⟨P, hP⟩ => by
   obtain ⟨P', ⟨PU, Ph⟩, Pp⟩ := s3_1.mp (show c_f P ∈ c_e 1 U _ by rw [U1]; exact c_j hP)
   rcases (c_L (P - P')).mp (by simp [Pp]) with ⟨w, hw⟩
   let w0 : c_h s := ⟨w, c_t (hP.sub Ph) (c_l 2) (X_ne_zero 2) hw (add_comm 1 s)⟩
   let p1 : c_h (s + 1) := ⟨P, hP⟩; refine ⟨c_al w0, sub_eq_zero.mp ?_⟩
   change (Submodule.Quotient.mk (mR 2 w0) : V (s + 1)) - Submodule.Quotient.mk p1 = 0; rw [← mk_sub, Quotient.mk_eq_zero]; exact ⟨show X 2 * w - P ∈ U by rw [show X 2 * w - P = -P' by linear_combination -hw]; exact U.neg_mem PU, (mR 2 w0 - p1).2⟩⟩
 let T (i : Fin 2) : Module.End ℂ (V s) := ez.symm.toLinearMap.comp (mO i.castSucc); have rT : ∀ (i : Fin 2) (w u : c_h s), Submodule.Quotient.mk u = T i (Submodule.Quotient.mk w) →
   X i.castSucc * w.1 - X 2 * u.1 ∈ U := fun i w u h =>
  ((Quotient.mk_eq_zero (sb (s + 1))).mp (show Submodule.Quotient.mk (mR i.castSucc w - mR 2 u) = 0 by
   rw [mk_sub, sub_eq_zero]; change mO i.castSucc (Submodule.Quotient.mk w) = ez (Submodule.Quotient.mk u); rw [h]; exact (ez.apply_symm_apply _).symm)).1
 have cm : ∀ x, T 0 (T 1 x) = T 1 (T 0 x) := fun x => by
  obtain ⟨w, rfl⟩ := mk_surjective _ x; obtain ⟨w0, e0⟩ := mk_surjective _ (T 0 (Submodule.Quotient.mk w)); obtain ⟨w1, e1⟩ := mk_surjective _ (T 1 (Submodule.Quotient.mk w)); obtain ⟨a, ea⟩ := mk_surjective _ (T 1 (Submodule.Quotient.mk w0)); obtain ⟨b, eb⟩ := mk_surjective _ (T 0 (Submodule.Quotient.mk w1)); rw [← e1, ← eb, ← e0, ← ea, ← sub_eq_zero, ← mk_sub, Quotient.mk_eq_zero]; refine ⟨s3_N nU 2 _ ?_, (b - a).2⟩; change X 2 ^ 2 * (b.1 - a.1) ∈ U; rw [show X 2 ^ 2 * (b.1 - a.1) = X 2 * (X 1 * w0.1 - X 2 * a.1) - X 2 * (X 0 * w1.1 - X 2 * b.1) +
   X 1 * (X 0 * w.1 - X 2 * w0.1) - X 0 * (X 1 * w.1 - X 2 * w1.1) by ring]
  exact U.sub_mem (U.add_mem (U.sub_mem (U.mul_mem_left _ (rT 1 _ _ ea)) (U.mul_mem_left _ (rT 0 _ _ eb)))
   (U.mul_mem_left _ (rT 0 _ _ e0))) (U.mul_mem_left _ (rT 1 _ _ e1))
 obtain ⟨α, hα⟩ := exists_eigenvalue (T 0); obtain ⟨u, hu, un⟩ := exists_mem_ne_zero_of_ne_bot hα; have : Nontrivial ((T 0).eigenspace α) := ⟨⟨⟨u, hu⟩, 0, fun h => un (congr_arg Subtype.val h)⟩⟩
 obtain ⟨β, hβ⟩ := exists_eigenvalue ((T 1).restrict (p := (T 0).eigenspace α) fun x hx =>
  mem_eigenspace_iff.mpr <| (cm x).trans <| by rw [mem_eigenspace_iff.mp hx, map_smul])
 obtain ⟨⟨v, v0⟩, v1, vn⟩ := exists_mem_ne_zero_of_ne_bot hβ; obtain ⟨w, rfl⟩ := mk_surjective _ v
 let c : Fin 2 → ℂ := ![α, β]; refine ⟨c, w.1, w.2, fun h => vn (Subtype.ext ((Quotient.mk_eq_zero _).mpr ⟨h, w.2⟩)), fun i => ?_⟩
 have he : T i (Submodule.Quotient.mk w) = c i • Submodule.Quotient.mk w := by fin_cases i <;> [exact mem_eigenspace_iff.mp v0; exact congr_arg Subtype.val (mem_eigenspace_iff.mp v1)]
 convert rT i w (c i • w) (by rw [mk_smul, he]) using 1
 change _ = X i.castSucc * w.1 - X 2 * (c i • w.1); simp only [Algebra.smul_def, algebraMap_eq]; ring
lemma s3_B {d : ℕ} (hd : 3 ≤ d) (a : c_A d) (ha : IsEssArr a) (gp : c_D a) : (∀ q : ℕ, q < mdr a → 2 * c_a (c_z a) q = ((q : ℤ) + 1) * (q + 2)) ∧
  (∀ q : ℕ, mdr a ≤ q → mdr a + q < d - 1 →
   2 * c_a (c_z a) q = ((q : ℤ) + 1) * (q + 2) - ((q : ℤ) - mdr a + 1) * (q - mdr a + 2)) := by
 let f (i : Fin 3) := pderiv i (defEq a); let r := mdr a; have fh := c_J (by omega) a ha.1; rcases s3_g hd a ha.1 gp with ⟨_, _, _, _, f1n, cop, _⟩
 refine ⟨fun q hq => by
  rw [c_a, if_neg (by omega), Int.toNat_natCast, show c_d (c_z a) q = ⊥ from
   (Submodule.eq_bot_iff _).mpr fun g ⟨hK, hg⟩ => Classical.byContradiction fun h =>
    absurd (mdr_le a (c_ae (by omega) a ha.1 hg h hK)) (by omega), finrank_bot, Nat.cast_zero, sub_zero]
  simpa [c_q, show ¬((q : ℤ) < 0) by omega] using s3_t q, fun q rq rn => ?_⟩
 rcases hasJacSyzygy_mdr (by omega) a ha.1 with ⟨A, ⟨k0, hk0⟩, Ah, As⟩
 have A3 : A 0 * f 0 + A 1 * f 1 + A 2 * f 2 = 0 := by simpa [sum_univ_three] using As
 have A2 : A 2 ≠ 0 := fun h2 => by
  have h : A 0 * f 0 + A 1 * f 1 = 0 := by simpa [h2] using A3
  have h0 := s3_z (Ah 0) (fh 1) (by omega) (cop.symm.dvd_of_dvd_mul_right ⟨-A 1, by linear_combination h⟩)
  have := mul_right_cancel₀ f1n (by simpa [h0] using h : A 1 * f 1 = 0 * f 1); fin_cases k0 <;> contradiction
 have Ac : ∀ p, (∀ k, p ∣ A k) → IsUnit p := fun p hp => by
  have pn : p ≠ 0 := fun h => A2 (by simpa [h] using hp 2)
  rcases c_Q (Ah 2) A2 (hp 2) with ⟨c, _, ph⟩; by_contra nu
  have := mt (c_Z ph pn).mpr nu; choose B hB using hp
  exact absurd (mdr_le a ⟨B, ⟨2, fun h => A2 (by simp [hB 2, h])⟩,
   fun k => c_t (Ah k) ph pn (hB k) (show c + (r - c) = mdr a by omega),
   mul_left_cancel₀ pn (by rw [mul_zero, mul_sum]; simpa [← mul_assoc, ← hB] using As)⟩) (by omega)
 rw [c_a, if_neg (by omega), Int.toNat_natCast, show c_d (c_z a) q = c_m (A 2) (c_h (q - r)) from
  le_antisymm (fun g ⟨hK, hg⟩ => by
   rcases s3_D (fh 0) (fh 1) (hg.mul (fh 2)) (c_v.mp hK) with ⟨b0, b1, hb0, hb1, bg⟩
   rw [if_pos (by omega), Nat.add_sub_cancel] at hb0 hb1; have hr : (A 0 * g + A 2 * b0) * f 0 + (A 1 * g + A 2 * b1) * f 1 = 0 := by linear_combination g * A3 - A 2 * bg
   have d0 := s3_z (((Ah 0).mul hg).add ((Ah 2).mul hb0)) (fh 1) rn
    (cop.symm.dvd_of_dvd_mul_right ⟨-(A 1 * g + A 2 * b1), by linear_combination hr⟩)
   have d1 : A 1 * g + A 2 * b1 = 0 := mul_right_cancel₀ f1n (by simpa [d0] using hr); rcases c_ad (a := A 2) (d := g) Ac (fun k => by
    fin_cases k
    · exact ⟨-b0, by change g * A 0 = _; linear_combination d0⟩
    · exact ⟨-b1, by change g * A 1 = _; linear_combination d1⟩
    · exact dvd_mul_left _ _) with ⟨w, rfl⟩
   exact ⟨w, c_t hg (Ah 2) A2 rfl (by omega), rfl⟩)
  (by rintro _ ⟨w, hw, rfl⟩; exact ⟨c_v.mpr ((show A 2 * w * f 2 = -(w * A 0) * f 0 + -(w * A 1) * f 1 by
     linear_combination w * A3) ▸ c_r.mpr ⟨_, _, rfl⟩), c_o (Ah 2) hw (by omega)⟩), c_G A2]
 have h1 := s3_t q; have h2 := s3_t (q - r); dsimp only [c_q] at h1 h2; rw [if_neg (by omega)] at h1; rw [if_neg (by omega), show ((q - r : ℕ) : ℤ) = q - mdr a by omega] at h2; linarith
lemma c_ar {d : ℕ} (hd : 3 ≤ d) (a : c_A d) (ha : IsEssArr a) (gp : c_D a) (tau : ℕ) (htau : s3_T a tau) {p q2 : ℕ} (pr : p < mdr a) (pq : p ≤ q2) (sm : p + q2 = d - 3) : (p : ℤ) + 1 ≤ c_a (c_z a) q2 - c_a (c_z a) ((q2 : ℤ) - 1) := by
 classical
 let K := c_z a; set n := d - 1 with hn; let f (i : Fin 3) := pderiv i (defEq a); have := c_x (Fin 2); have := c_ai K; have fh := c_J (by omega) a ha.1; rcases s3_g hd a ha.1 gp with ⟨_, _, _, f0n, f1n, cop, nzd⟩
 rcases s3_J hd a ha gp tau htau with ⟨Kg, hnf⟩
 have nK := c_ak hd a ha.1 gp; let hf (q : ℕ) := c_a K q - c_a K ((q : ℤ) - 1); have x1 : ∀ i : Fin 2, c_g 1 (X i.castSucc) = X i.castSucc := fun _ => by simp [s3_I]
 have Kc : ∀ q : ℕ, (q + 1 : ℤ) - finrank ℂ (c_e 1 K q) = hf q := s3_U nK; have r1 := s3_o (by omega) a ha; have n2 : 1 ≤ hf (n - 2) := by
  by_contra lt; have hK := Kc (n - 2); have rl := c_1 (c_F 1 K (n - 2)); rw [c_H] at rl; dsimp only [K, hf] at lt hK rl; have fl := (s3_W nK (eq_of_le_of_finrank_eq (c_F 1 (c_z a) (n - 2)) (by rw [c_H]; omega)) n).2
  have c0 := (s3_B hd a ha gp).1 0 r1; have nn := hnf n; rw [← hn] at nn; rw [← Kg (2 * (n : ℤ) - 2) le_rfl, show (2 * (n : ℤ) - 2 : ℤ) = (n - 2 + n : ℕ) by omega, fl,
   show ((n - 2 : ℕ) : ℤ) - 1 = 2 * (n : ℤ) - 3 - n by omega, show (n : ℤ) - n = (0 : ℕ) by omega] at nn; omega
 by_contra bd; have ql : hf q2 ≤ p := by dsimp only [hf, K]; omega
 obtain ⟨q, qq, qn, qe, e1, ep⟩ : ∃ q, q2 ≤ q ∧ q ≤ n - 3 ∧ hf (q + 1) = hf q ∧ 1 ≤ hf q ∧ hf q ≤ p := by
  by_contra al; push Not at al
  have dr : ∀ t ≤ p, hf (q2 + t) ≤ (p : ℤ) - t := fun t => by
   induction t with
   | zero => intro _; simpa using ql
   | succ t ih =>
    intro tp; rw [← Nat.add_assoc]; have := ih (by omega); have := Kc (q2 + t); have := Kc (q2 + t + 1); have := (c_W (finrank ℂ (c_e 1 K (q2 + t))) (by omega) _ _ _ (c_F 1 K _)
     (c_F 1 K _) (s3_Q x1 K _ 0) (s3_Q x1 K _ 1) rfl).1
    by_cases h1 : 1 ≤ hf (q2 + t)
    · have : hf (q2 + t + 1) ≠ hf (q2 + t) := fun e => absurd (al _ (by omega) (by omega) e h1) (by omega)
      omega
    · omega
  have := dr p le_rfl; rw [show q2 + p = n - 2 by omega] at this; omega
 lift hf q to ℕ using (by omega) with e heq; let s := q - e; have : e ≤ q := by omega
 have stM : ∀ (M : c_u), IsUnit M.det → (∀ i : Fin 2, c_g M (X i.castSucc) = X i.castSucc) →
   (∀ g, c_g M⁻¹ (X 2) * g ∈ K → g ∈ K) → ∃ g : c_k, g ≠ 0 ∧ g.IsHomogeneous e ∧
   c_e M K q = c_m g (c_b s) := fun M uM xM nM => by
  obtain ⟨g, gn, gh, hK, _⟩ := (c_W (s + 1) (by omega) q _ _ (c_F M K q) (c_F M K (q + 1))
   (s3_Q xM K q 0) (s3_Q xM K q 1) (by have := s3_O uM nM q; dsimp only [hf] at heq; omega)).2
   (by have := s3_O uM nM (q + 1); dsimp only [hf] at qe heq; omega)
  exact ⟨g, gn, (show q + 1 - (s + 1) = e by omega) ▸ gh, by simpa using hK⟩
 obtain ⟨g0, g0n, g0h, Kb⟩ := stM 1 (by simp) x1 (by simpa [s3_I] using nK); have m0 : ∀ r ∈ c_b s, ∃ P ∈ c_d K q, c_f P = g0 * r := fun r hr => s3_1.mp (by rw [Kb]; exact ⟨r, hr, rfl⟩)
 obtain ⟨Sl, hSl⟩ := c_aa g0h g0n; obtain ⟨lm, hlm⟩ := Infinite.exists_notMem_finset Sl; obtain ⟨Fs, hFs, Fp⟩ := m0 (X 0 ^ s) (c_B 0 s); have Fe : eval ![1, lm, 0] Fs ≠ 0 := by have v := s3_V ![1, lm] Fs; dsimp at v; rw [← v, Fp]; simpa using hSl lm hlm
 have mK : 1 ≤ finrank ℂ (c_d K q) := finrank_pos_iff.mpr
  ⟨⟨⟨Fs, hFs⟩, 0, fun h => Fe (by rw [show Fs = 0 from congr_arg Subtype.val h]; simp)⟩⟩
 let bK := Module.finBasis ℂ (c_d K q); obtain ⟨c, G, Gn, Gh, Gd, H, hH, Hh, Hc⟩ := c_ap (fun i => (bK i).1) (fun i => (bK i).2.2)
  (i0 := ⟨0, mK⟩) (fun h => bK.ne_zero _ (Subtype.ext h))
 have Ga : ∀ P ∈ c_d K q, G ∣ P := fun P hP => by
  rw [← show ∑ i, bK.repr ⟨P, hP⟩ i • (bK i).1 = P by
   simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using congr_arg Subtype.val (bK.sum_repr ⟨P, hP⟩)]
  exact dvd_sum fun i _ => Algebra.smul_def (bK.repr ⟨P, hP⟩ i) (bK i).1 ▸ dvd_mul_of_dvd_right (Gd i) _
 have pGd : c_f G ∣ g0 := c_ad (b := fun i : Fin 2 => (X i ^ s : c_k))
  (fun _ h => s3_0.pow_left.pow_right (h 0) (h 1)) fun i =>
   let ⟨P, hP, hp⟩ := m0 (X i ^ s) (c_B i s); hp ▸ map_dvd c_f (Ga P hP)
 have pGn : c_f G ≠ 0 := fun h => g0n (by simpa [h] using pGd)
 obtain rfl : c = e := le_antisymm
  (let ⟨_, c', h'⟩ := c_Q g0h g0n pGd; (c_j Gh).inj_right h' pGn ▸ c') <| by
  let Ml : c_u := ![![1, 0, 0], ![-lm, 1, 0], ![0, 0, 1]]; have uMl : IsUnit Ml.det := by rw [det_fin_three Ml]; simp [Ml]
  let el := c_X Ml uMl; have hel : ∀ {m t} (F : Fin m → c_c), (∀ i, (F i).IsHomogeneous t) → (∃ i, F i ≠ 0) →
    (∀ r, (∀ i, r ∣ F i) → IsUnit r) → ∃ D, ∃ R : c_k, R ≠ 0 ∧ R.IsHomogeneous D ∧
    ∃ P : Fin m → c_c, rename Fin.succ R = ∑ i, P i * el.symm (F i) :=
   fun F hF ⟨i, hi⟩ hc => c_ao _ (fun j => c_T Ml⁻¹ (hF j))
    ⟨i, fun h => hi (el.symm.injective (h.trans (map_zero _).symm))⟩ fun r hr => by
     simpa using (hc (el r) fun j => let ⟨w, hw⟩ := hr j
      ⟨el w, by rw [← map_mul, ← hw, el.apply_symm_apply]⟩).map el.symm.toRingHom.toMonoidHom
  obtain ⟨D, R, Rn, Rh, P, PR⟩ := hel H Hh ⟨⟨0, mK⟩, fun h => bK.ne_zero ⟨0, mK⟩ (Subtype.ext (by simp [hH, h]))⟩ Hc
  obtain ⟨_, Rf, Rfn, Rfh, _, Pf⟩ := hel (fun i : Fin 2 => f i.castSucc) (fun i => fh i.castSucc)
   ⟨0, f0n⟩ fun _ h => cop (h 0) (h 1)
  obtain ⟨Sf, hSf⟩ := c_9 Rfh Rfn; obtain ⟨SR, hSR⟩ := c_aa Rh Rn; obtain ⟨ep, hep⟩ := Infinite.exists_notMem_finset (Sf.image (·⁻¹) ∪ SR); rw [mem_union, not_or] at hep
  let Me : c_u := ![![1, 0, 0], ![0, 1, 0], ![-(ep * lm), ep, 1]]; have uMe : IsUnit Me.det := by rw [det_fin_three Me]; simp [Me]
  rcases c_ab (by omega) (c_T Me (fh 0)) (c_T Me (fh 1)) (fun x h0 h1 h2 => by
   by_contra xn; rw [s3_v] at h0 h1; set y := Me.mulVec x; set z := Ml.mulVec y; have z2 : z 2 ≠ 0 := fun h => xn <| by
    simpa [y, mulVec_mulVec, nonsing_inv_mul _ uMe] using congr_arg Me⁻¹.mulVec
     (c_6 hd a gp h0 h1 (by simpa [z, Ml, mulVec, dotProduct, sum_univ_three] using h))
   have ze : z 2 = ep * z 1 := by
    simp only [z, y, Ml, Me, mulVec, dotProduct, sum_univ_three, h2,
     Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
   have hv := congr_arg (eval z) Pf; rw [eval_rename, show z ∘ Fin.succ = ![z 1, z 2] from funext fun i => by fin_cases i <;> rfl] at hv
   have mz : Ml⁻¹.mulVec z = y := by simp [z, mulVec_mulVec, nonsing_inv_mul _ uMl]
   exact hep.1 <| mem_image.mpr ⟨z 1 / z 2, hSf _ _ z2 (by simp [hv, sum_univ_two, el, c_X, s3_v, mz, f, h0, h1]),
    by rw [inv_div, ze, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (ze ▸ z2))]⟩)
   with ⟨_, _, _, _, _, _, ne'⟩
  let eM := c_X Me uMe; let pie := c_f.comp (c_g Me); obtain ⟨ge, gen, geh, Ke⟩ := stM Me uMe (fun i => by fin_cases i <;> simp [Me, c_g, lineForm, sum_univ_three])
   fun g hg => c_v.mpr <| by
    have hm := s3_F (c_g Me).toRingHom (show eM.symm (X 2) * (g * f 2) ∈ _ from mul_assoc _ g _ ▸ c_v.mp hg); rw [map_mul, show (c_g Me).toRingHom (eM.symm (X 2)) = X 2 from eM.apply_symm_apply _] at hm; simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, show ∀ r, c_g Me⁻¹ (c_g Me r) = r
     from eM.symm_apply_apply] using s3_F (c_g Me⁻¹).toRingHom (ne' _ hm)
  let vl : c_k := X 1 - C lm * X 0; have Fp' : eval ![1, lm] (pie Fs) ≠ 0 := by
   simpa [pie, s3_V, s3_v, show Me.mulVec ![1, lm, 0] = ![1, lm, 0] by
    ext i; fin_cases i <;> simp [Me, mulVec, dotProduct, sum_univ_three]] using Fe
  have vc : IsRelPrime ge (vl ^ D) := ((s3_i ((c_l 1).sub (isHomogeneous_C_mul_X _ 0)) fun h =>
   (one_ne_zero' ℂ) (by simpa [vl] using congr_arg (eval ![0, 1]) h)).isRelPrime_iff_not_dvd.mpr fun h => Fp' <| by
    have hm : pie Fs ∈ c_e Me K q := ⟨Fs, hFs, rfl⟩; rw [Ke] at hm; rcases hm with ⟨w, _, hw⟩
    rcases h.trans ⟨w, hw.symm⟩ with ⟨_, hr⟩; simp [hr]).symm.pow_right
  have gd : ge ∣ pie G := vc.dvd_of_dvd_mul_right <| s3_w (hSR ep hep.2) <| by
   have pR : pie (el (rename Fin.succ R)) = C (eval ![1, ep] R) * vl ^ D := by
    change (pie.comp (el.toAlgHom.comp (rename Fin.succ))) R = _; rw [show pie.comp (el.toAlgHom.comp (rename Fin.succ)) = aeval ![(1 : c_k) * vl, C ep * vl] from
     algHom_ext fun i => by fin_cases i <;> simp [pie, el, c_X, c_g, Ml, Me, lineForm, sum_univ_three,
      c_f, vl] <;> ring, c_2 Rh]
    exact congr_arg (· * _) (RingHom.congr_fun (ringHom_ext (by simp) fun i => by fin_cases i <;> simp :
     (aeval ![1, C ep]).toRingHom = C.comp (eval ![1, ep])) R)
   have h0 := congr_arg (fun x => pie (G * el x)) PR
   rw [map_mul, pR, mul_left_comm, map_sum, mul_sum, map_sum] at h0; rw [h0]; refine dvd_sum fun i _ => ?_
   simp only [map_mul, el.apply_symm_apply]; rw [mul_left_comm, ← map_mul, ← hH i]; have hm : pie (bK i).1 ∈ c_e Me K q := ⟨_, (bK i).2, rfl⟩; rw [Ke] at hm; rcases hm with ⟨w, _, hw⟩
   exact ⟨pie (el (P i)) * w, by change ge * w = _ at hw; rw [← hw]; ring⟩
  rcases c_Q (c_j (c_T Me Gh)) (fun h => Fp' <|
   let ⟨_, r⟩ := map_dvd pie (Ga Fs hFs); by simp [r, show pie G = 0 from h]) gd with ⟨_, e', h'⟩
  exact geh.inj_right h' gen ▸ e'
 let U := K.colon ({G} : Set c_c); rcases pGd with ⟨_, hmu⟩
 rcases c_R (c_t g0h (c_j Gh) pGn hmu (add_zero c)) with ⟨mu, rfl⟩
 have mu0 : mu ≠ 0 := fun h => g0n (by simp [hmu, h])
 have Ut : c_d U s = c_h s := Classical.byContradiction fun ne => by
  obtain ⟨c', w, wh, wn, hw⟩ := c_aq (fun g h => c_v.mpr (nK _ (mul_assoc (X 2) g G ▸ c_v.mp h)))
   (le_antisymm (c_F 1 U s) fun r hr => by
    obtain ⟨P, hP, Pp⟩ := m0 r hr; rcases Ga P hP with ⟨w, rfl⟩
    refine s3_1.mpr ⟨C mu⁻¹ * w, ⟨U.mul_mem_left _ (c_v.mpr (mul_comm w G ▸ hP.1)),
     c_K _ (c_t hP.2 Gh Gn rfl (by omega))⟩, ?_⟩
    rw [map_mul, show c_f w = C mu * r from mul_left_cancel₀ pGn (by rw [← map_mul, Pp, hmu, mul_assoc]),
     show c_f (C mu⁻¹) = C mu⁻¹ from aeval_C _ _, ← mul_assoc, ← map_mul, inv_mul_cancel₀ mu0, map_one, one_mul]) ne
  let L (i : Fin 2) : c_c := X i.castSucc - C (c' i) * X 2; have L0 : L 0 ≠ 0 := fun h => (one_ne_zero' ℂ) (by simpa [L] using congr_arg (eval ![1, 0, 0]) h)
  have Lh : ∀ i, (L i).IsHomogeneous 1 := fun _ => (c_l _).sub (isHomogeneous_C_mul_X _ 2)
  have mm : ∀ i, L i * (w * G * f 2) ∈ c_s (f 0) (f 1) := fun i => by
   simpa only [mul_assoc] using c_v.mp (c_v.mp (hw i))
  exact wn <| c_v.mpr <| c_v.mpr <| c_3 (fh 0) (fh 1) f1n cop (by omega) (Lh 0) (Lh 1) L0
   ((s3_i (Lh 0) L0).isRelPrime_iff_not_dvd.mpr fun ⟨_, hr⟩ =>
    (one_ne_zero' ℂ) (by simpa [L] using congr_arg (eval ![c' 0, 1 + c' 1, 1]) hr)) ((wh.mul Gh).mul (fh 2)) (mm 0) (mm 1)
 exact absurd (mdr_le a (c_ae (by omega) a ha.1 Gh Gn
  (s3_N nK s G (c_v.mp (show X 2 ^ s ∈ c_d U s from Ut.symm ▸ c_B 2 s).1)))) (by omega)
theorem freenessDefect_eq_of_saturated_codim
    {d : ℕ} (hd : 3 ≤ d) (a : Fin d → (Fin 3 → ℂ)) (ha : IsEssArr a)
    (tau : ℕ)
    (htau : ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      Module.finrank ℂ
        (OMA.S_arxiv_1803_05386.gradedPiece
          (OMA.S_arxiv_1803_05386.saturatedJacobianIdeal a) k) + tau =
        Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ k)) :
    (if Odd d then 3 * (d / 2) ^ 2 + (d / 2 - mdr a) ^ 2
     else 3 * (d / 2) ^ 2 - 3 * (d / 2) + 1 + (d / 2 - mdr a) * (d / 2 - mdr a - 1)) =
      OMA.S_arxiv_1803_05386.freenessDefect a + tau := by
 obtain ⟨M, uM, gp⟩ := c_5 a ha; rcases s3_G M uM a ha with ⟨ha', htr, fd', mr'⟩
 rw [← fd', ← mr']; set b := fun i => Mᵀ.mulVec (a i); have tau' := htr htau
 let n := d - 1; set r := mdr b; let K := c_z b; rcases s3_J hd b ha' gp tau tau' with ⟨Kg, hnf⟩; rcases s3_B hd b ha' gp with ⟨l1, l2⟩
 have := s3_o (by omega) b ha'; have := mdr_le_sub_one (by omega) b ha'.1; have ce : ∀ q : ℤ, -2 ≤ q → q < r ∨ q < (n : ℤ) - r →
   2 * c_a K q = (q + 1) * (q + 2) - if q < r then 0 else (q - r + 1) * (q - r + 2) := fun q _ _ => by
  by_cases hq : q < 0
  · rw [c_a, if_pos hq, if_pos (by omega : q < r)]; rcases (show q = -1 ∨ q = -2 by omega) with rfl | rfl <;> ring
  lift q to ℕ using (by omega); split_ifs <;> [simpa using l1 q (by omega); exact l2 q (by omega) (by omega)]
 have hl : ∀ q : ℕ, q < r ∨ r + q < n →
   c_a K q - c_a K ((q : ℤ) - 1) = if q < r then (q : ℤ) + 1 else r := fun q _ => by
  have c1 := ce q (by omega) (by omega); have c2 := ce ((q : ℤ) - 1) (by omega) (by omega)
  suffices 2 * (c_a K q - c_a K ((q : ℤ) - 1)) = 2 * if q < r then (q : ℤ) + 1 else r by omega
  by_cases hq : q < r
  · rw [if_pos hq]; rw [if_pos (by omega)] at c1 c2; linear_combination c1 - c2
  · rw [if_neg hq]; rw [if_neg (by omega)] at c1; split_ifs at c2
    · rw [show (r : ℤ) = q by omega] at c1 ⊢; linear_combination c1 - c2
    · linear_combination c1 - c2
 let km := 3 * (n - 1) / 2; have mo : ∀ k < km, nf b k ≤ nf b (k + 1) := fun k _ => Int.ofNat_le.mp <| by
  rw [hnf k, hnf (k + 1)]; push_cast; let p0 : ℤ := (k : ℤ) + 1 - n; let q0 : ℤ := 2 * (n : ℤ) - 3 - k
  suffices c_a K p0 - c_a K (p0 - 1) ≤ c_a K q0 - c_a K (q0 - 1) by
   rw [show p0 - 1 = k - n by omega, show q0 - 1 = 2 * n - 3 - ((k : ℤ) + 1) by omega] at this; linarith
  lift q0 to ℕ using (by omega) with q2 hq
  by_cases hp : p0 < 0
  · have := s3_U (c_ak hd b ha'.1 gp) q2; have := c_x (Fin 2) q2; have rl := c_1 (c_F 1 (c_z b) q2); rw [c_H] at rl; rw [c_a, if_pos hp, c_a, if_pos (by omega : p0 - 1 < 0), sub_zero]; change 0 ≤ c_a (c_z b) q2 - c_a (c_z b) ((q2 : ℤ) - 1); omega
  lift p0 to ℕ using (by omega) with p hp'; rw [hl p (by omega)]; by_cases h : q2 < r ∨ r + q2 < n
  · rw [hl q2 h]; split_ifs <;> omega
  · rw [if_pos (by omega)]; exact c_ar hd b ha' gp tau tau' (by omega) (by omega) (by omega)
 have up : ∀ k u, k + u ≤ km → nf b k ≤ nf b (k + u) := fun k u => by
  induction u with | zero => exact fun _ => le_rfl | succ u ih => exact fun h => (ih (by omega)).trans (mo _ (by omega))
 have lm : ∀ k, nf b k ≤ nf b km := fun k => by
  by_cases h1 : k ≤ km; · simpa [Nat.add_sub_cancel' h1] using up k (km - k) (by omega)
  by_cases h2 : k ≤ 3 * (n - 1)
  · let k' := 3 * (n - 1) - k; have sy : (nf b k' : ℤ) = nf b k := by
     rw [hnf, hnf, show (k' : ℤ) - n = 2 * n - 3 - k by omega, show 2 * (n : ℤ) - 3 - k' = k - n by omega]; ring
    simpa [Int.ofNat.inj sy, Nat.add_sub_cancel' (by omega : k' ≤ km)] using up k' (km - k') (by omega)
  · exact Int.ofNat.inj (show (0 : ℤ) = nf b k by rw [hnf, Kg _ (by omega), c_a, if_pos (by omega)]; ring) ▸ Nat.zero_le _
 rw [show freenessDefect b = nf b km from le_antisymm (csSup_le ⟨_, 0, rfl⟩ (by rintro _ ⟨k, rfl⟩; exact lm k))
  (le_csSup ⟨_, by rintro _ ⟨k, rfl⟩; exact lm k⟩ ⟨km, rfl⟩)]
 have sp : ∀ m : ℕ, 1 ≤ m → (m : ℤ) - 2 < r ∨ (m : ℤ) - 2 < n - r →
   2 * c_a K ((m : ℤ) - 2) = ((m : ℤ) - 1) * m - ((m - r : ℕ) : ℤ) * (m - r - 1 : ℕ) := fun m _ h => by
  have c := ce ((m : ℤ) - 2) (by omega) h; split_ifs at c <;>
   [rw [show m - r - 1 = 0 by omega, c]; rw [show ((m - r : ℕ) : ℤ) = m - r by omega,
    show ((m - r - 1 : ℕ) : ℤ) = m - r - 1 by omega, c]] <;> push_cast <;> ring
 have md := hnf km
 suffices hZ : 2 * ((if Odd d then 3 * (d / 2) ^ 2 + (d / 2 - r) ^ 2
   else 3 * (d / 2) ^ 2 - 3 * (d / 2) + 1 + (d / 2 - r) * (d / 2 - r - 1) : ℕ) : ℤ) =
   2 * ((nf b km + tau : ℕ) : ℤ) from Int.ofNat.inj (mul_left_cancel₀ (by norm_num) hZ)
 by_cases od : Odd d
 · rw [if_pos od]; rcases od with ⟨m, rfl⟩
   have c1 := sp m (by omega) (by omega); have c2 := sp (m + 1) (by omega) (by omega); rw [show (km : ℤ) - n = m - 2 by omega, show 2 * (n : ℤ) - 3 - km = (m + 1 : ℕ) - 2 by omega,
    show (n : ℤ) = 2 * m by omega] at md
   have sq' : ((m - r : ℕ) : ℤ) * (m - r - 1 : ℕ) + ((m + 1 - r : ℕ) : ℤ) * (m + 1 - r - 1 : ℕ) = 2 * (m - r : ℕ) ^ 2 := by
    by_cases h : r + 1 ≤ m
    · rw [show ((m - r - 1 : ℕ) : ℤ) = (m - r : ℕ) - 1 by omega, show ((m + 1 - r : ℕ) : ℤ) = (m - r : ℕ) + 1 by omega,
      show m + 1 - r - 1 = m - r by omega]; ring
    · simp [show m - r = 0 by omega, show m + 1 - r - 1 = 0 by omega]
   rw [show (2 * m + 1) / 2 = m by omega]; push_cast at c2 md ⊢; linear_combination -2 * md + c1 + c2 - sq'
 · rw [if_neg od]; rcases Nat.not_odd_iff_even.mp od with ⟨m, hm⟩; obtain rfl : d = 2 * m := by omega
   have c1 := sp m (by omega) (by omega); rw [show (km : ℤ) - n = m - 2 by omega,
    show 2 * (n : ℤ) - 3 - km = m - 2 by omega, show (n : ℤ) = 2 * m - 1 by omega] at md
   rw [show 2 * m / 2 = m by omega, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub (show 3 * m ≤ 3 * m ^ 2 by nlinarith)]; push_cast; linear_combination -2 * md + 2 * c1
lemma c_I (u v w : Fin 3 → c_c) : Matrix.det ![u, v, w] = ∑ l, u l * c_n v w l := (det_fin_three ![u, v, w]).trans (by simp [c_n, sum_univ_three]; ring)
lemma c_af {d : ℕ} (a : c_A d) (ha : IsEssArr a) (P Q : Fin 3 → c_c) (hP : ∑ i, P i * pderiv i (defEq a) = 0) (hQ : ∑ i, Q i * pderiv i (defEq a) = 0) : defEq a ∣ Matrix.det ![fun i => (X i : c_c), P, Q] :=
 prod_dvd_of_isRelPrime (fun i _ j _ ij =>
  (s3_7 (ha.1 i)).isRelPrime_iff_not_dvd.mpr (s3_8 (ha.1 i) (ha.1 j) (ha.2.1 j i ij.symm))) fun j _ => by
   let x : Fin 3 → c_c := fun i => X i; obtain ⟨k, hk⟩ := Function.ne_iff.mp (ha.1 j); refine s3_w hk ?_
   rw [show C (a j k) * Matrix.det ![x, P, Q] = lineForm (a j) * c_n P Q k -
     (∑ i, C (a j i) * P i) * c_n x Q k + (∑ i, C (a j i) * Q i) * c_n x P k by
    rw [c_I]; fin_cases k <;> simp [x, c_n, lineForm, sum_univ_three] <;> ring]
   exact dvd_add (dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left (s3_9 a ha P hP j) _))
    (dvd_mul_of_dvd_left (s3_9 a ha Q hQ j) _)
theorem saito_free_tau_eq
    {d : ℕ} (hd : 3 ≤ d) (a : Fin d → (Fin 3 → ℂ)) (ha : IsEssArr a)
    (tau : ℕ)
    (htau : ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      Module.finrank ℂ
        (OMA.S_arxiv_1803_05386.gradedPiece
          (OMA.S_arxiv_1803_05386.saturatedJacobianIdeal a) k) + tau =
        Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ k))
    (r : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d - 2)
    (A B : Fin 3 → z_R3)
    (hAh : ∀ i, (A i).IsHomogeneous r)
    (hBh : ∀ i, (B i).IsHomogeneous (d - 1 - r))
    (hAs : ∑ i : Fin 3, A i * pderiv i (OMA.S_arxiv_1803_05386.defEq a) = 0)
    (hBs : ∑ i : Fin 3, B i * pderiv i (OMA.S_arxiv_1803_05386.defEq a) = 0)
    (hdet : ∃ c : ℂ, c ≠ 0 ∧
      Matrix.det ![fun i : Fin 3 => (MvPolynomial.X i : z_R3), A, B] =
        MvPolynomial.C c * OMA.S_arxiv_1803_05386.defEq a) :
    tau = (d - 1) ^ 2 - r * (d - 1 - r) := by
 obtain ⟨M, uM, gp⟩ := c_5 a ha; rcases s3_G M uM a ha with ⟨ha', htr, _, _⟩
 set b := fun i => Mᵀ.mulVec (a i); let A' := c_C M A; let B' := c_C M B; have Ah : ∀ l, (A' l).IsHomogeneous r := fun _ => .sum _ _ _ fun k _ => c_K _ (c_T M (hAh k))
 have Bh : ∀ l, (B' l).IsHomogeneous (d - 1 - r) := fun _ => .sum _ _ _ fun k _ => c_K _ (c_T M (hBh k))
 have As : ∑ l, A' l * pderiv l (defEq b) = 0 := by rw [s3_y M uM a A, hAs, map_zero]
 have Bs : ∑ l, B' l * pderiv l (defEq b) = 0 := by rw [s3_y M uM a B, hBs, map_zero]
 rcases hdet with ⟨c0, hc0, dt0⟩; let c := M⁻¹.det * c0; have hc : c ≠ 0 := mul_ne_zero (s3_x uM).ne_zero hc0
 let Q : Matrix (Fin 3) (Fin 3) c_c := ![fun l => X l, A', B']
 have dt : Q.det = C c * defEq b := by
  let Q0 : Matrix (Fin 3) (Fin 3) c_c := ![fun k => X k, A, B]
  rw [show Q = Q0.map (c_g M) * (M⁻¹)ᵀ.map C from Matrix.ext fun i l => by
    change Q i l = ∑ k, c_g M (Q0 i k) * C (M⁻¹ l k); fin_cases i
    · change X l = ∑ k, c_g M (X k) * C (M⁻¹ l k); conv_lhs => rw [← (c_X M uM).apply_symm_apply (X l)]
      simpa [c_X, c_g, lineForm] using sum_congr rfl fun _ _ => mul_comm _ _
    · change c_C M A l = ∑ k, c_g M (A k) * C (M⁻¹ l k); exact sum_congr rfl fun k _ => mul_comm (C (M⁻¹ l k)) _
    · change c_C M B l = ∑ k, c_g M (B k) * C (M⁻¹ l k); exact sum_congr rfl fun k _ => mul_comm (C (M⁻¹ l k)) _,
   Matrix.det_mul (Q0.map (c_g M)) ((M⁻¹)ᵀ.map C),
   show (Q0.map (c_g M)).det = c_g M Q0.det from (RingHom.map_det (c_g M).toRingHom Q0).symm,
   show ((M⁻¹)ᵀ.map C).det = C (M⁻¹)ᵀ.det from (RingHom.map_det C (M⁻¹)ᵀ).symm,
   Matrix.det_transpose, show Q0.det = _ from dt0]; simp [c, map_mul, s3_f]; ring
 let n := d - 1; let f (i : Fin 3) := pderiv i (defEq b); let w := c_n A' B'; have Qn : Q.det ≠ 0 := dt ▸ mul_ne_zero (by simpa using hc) (defEq_isHomogeneous b ha'.1).2; have fw : ∀ l, C c * f l = C (d : ℂ) * w l := fun l => by
  have m0 : Q.mulVec (fun l => C c * f l - C (d : ℂ) * w l) = 0 := funext fun i => by
   simp only [mulVec, dotProduct, mul_sub, sum_sub_distrib, Pi.zero_apply]
   simp_rw [← mul_assoc, mul_comm _ (C c), mul_comm _ (C (d : ℂ)), mul_assoc, ← mul_sum]; fin_cases i
   · have he := euler_defEq b ha'.1; rw [Algebra.smul_def, algebraMap_eq] at he; change C c * ∑ l, X l * f l - C (d : ℂ) * ∑ l, X l * w l = 0; rw [he, ← c_I, show Matrix.det ![_, A', B'] = _ from dt]; ring
   · change C c * ∑ l, A' l * f l - C (d : ℂ) * ∑ l, A' l * w l = 0; rw [As, show ∑ l, A' l * w l = 0 by simp [sum_univ_three, w, c_n]; ring]; simp
   · change C c * ∑ l, B' l * f l - C (d : ℂ) * ∑ l, B' l * w l = 0; rw [Bs, show ∑ l, B' l * w l = 0 by simp [sum_univ_three, w, c_n]; ring]; simp
  have := congr_fun (congr_arg Q.adjugate.mulVec m0) l; rw [mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, one_mulVec, mulVec_zero] at this; exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left Qn)
 have AB : IsRelPrime (A' 2) (B' 2) := fun p ⟨u, hu⟩ ⟨v, hv⟩ =>
  have df : ∀ l : Fin 2, p ∣ f l.castSucc := fun l => s3_w hc <| fw l.castSucc ▸ dvd_mul_of_dvd_right
   (by fin_cases l <;> [exact ⟨A' 1 * v - u * B' 1, by simp [w, c_n, hu, hv]; ring⟩;
    exact ⟨u * B' 0 - A' 0 * v, by simp [w, c_n, hu, hv]; ring⟩]) _
  (s3_g hd b ha'.1 gp).2.2.2.2.2.1 (df 0) (df 1)
 have A2 : A' 2 ≠ 0 := fun h => by have u := AB (h ▸ dvd_zero _) dvd_rfl; have := (c_Z (Bh 2) u.ne_zero).mp u; omega
 have B2 : B' 2 ≠ 0 := fun h => by have u := AB dvd_rfl (h ▸ dvd_zero _); have := (c_Z (Ah 2) u.ne_zero).mp u; omega
 have cd := s3_4 (Ah 2) (Bh 2) A2 B2 AB (2 * n - 2); rw [← show c_z b = c_s (A' 2) (B' 2) from le_antisymm (fun g hg => by
    rcases c_r.mp (c_v.mp hg) with ⟨p0, p1, hp⟩; let P : Fin 3 → c_c := ![-p0, -p1, g]; have Ps : ∑ l, P l * f l = 0 := by simp [sum_univ_three, P]; linear_combination -hp
    have P0 : Matrix.det ![P, A', B'] = 0 := (mul_eq_zero.mp (show C (d : ℂ) * _ = 0 by
     rw [c_I, mul_sum, sum_congr rfl fun l _ => by
      rw [← mul_assoc, mul_comm (C _), mul_assoc, ← fw l, mul_left_comm], ← mul_sum, Ps, mul_zero])).resolve_left
     (by simpa using (Nat.cast_ne_zero.mpr (by omega) : (d : ℂ) ≠ 0))
    rcases c_af b ha' P B' Ps Bs with ⟨u, hu⟩; rcases c_af b ha' A' P As Ps with ⟨v, hv⟩
    have cr : Q.det * g = Matrix.det ![P, A', B'] * X 2 +
      Matrix.det ![fun l => X l, P, B'] * A' 2 + Matrix.det ![fun l => X l, A', P] * B' 2 := by
     change Matrix.det ![_, _, _] * g = _; simp only [c_I, sum_univ_three, c_n, P,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [P0, zero_mul, zero_add, hu, hv, dt] at cr; exact (mul_left_cancel₀ Qn (by rw [dt, cr, show C c * defEq b * (C c⁻¹ * u * A' 2 + C c⁻¹ * v * B' 2) =
     C c * C c⁻¹ * (defEq b * u * A' 2 + defEq b * v * B' 2) by ring, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]) :
     g = C c⁻¹ * u * A' 2 + C c⁻¹ * v * B' 2) ▸ c_r.mpr ⟨_, _, rfl⟩)
   (Ideal.span_le.mpr <| by
    rintro _ (rfl | rfl)
    · exact c_v.mpr (c_r.mpr ⟨-A' 0, -A' 1, by simp [sum_univ_three] at As; linear_combination -As⟩)
    · exact c_v.mpr (c_r.mpr ⟨-B' 0, -B' 1, by simp [sum_univ_three] at Bs; linear_combination -Bs⟩)),
  (s3_J hd b ha' gp tau (htr htau)).1 _ (by omega)] at cd
 have rn : r ≤ n := by omega
 simp only [show ((2 * n - 2 : ℕ) : ℤ) = 2 * n - 2 by omega, show ((d - 1 - r : ℕ) : ℤ) = n - r by omega, c_q,
  if_neg (show ¬(2 * (n : ℤ) - 2 < 0) by omega), if_neg (show ¬(2 * (n : ℤ) - 2 - r < 0) by omega),
  if_neg (show ¬(2 * (n : ℤ) - 2 - (n - r) < 0) by omega), if_neg (show ¬(2 * (n : ℤ) - 2 - r - (n - r) < 0) by omega)] at cd
 suffices hZ : 2 * (tau : ℤ) = 2 * ((n ^ 2 - r * (n - r) : ℕ) : ℤ) from Int.ofNat.inj (mul_left_cancel₀ (by norm_num) hZ)
 rw [Nat.cast_sub (by simpa [sq] using Nat.mul_le_mul rn (Nat.sub_le n r)), Nat.cast_mul, Nat.cast_sub rn]; push_cast; linear_combination -cd
end
section
open CategoryTheory AlgebraicTopology unitInterval Finset
open Complex (exp log)
open OMA.S_arxiv_1803_05386 (dimH1Neg milnorFiber monodromy monodromyH1 mult zeta H1)
noncomputable abbrev d_e : ℂ := Complex.I
lemma d_aw {d : ℕ} (hd : d ≠ 0) (a : Fin d → (Fin 3 → ℂ)) (h : ∀ v : H1 a, monodromyH1 a hd v = -v → v = 0) : dimH1Neg a = 0 := by
  unfold dimH1Neg; rw [dif_neg hd]; rw [show Module.End.eigenspace (monodromyH1 a hd) (-1) = ⊥ by
    ext v; simp only [Module.End.mem_eigenspace_iff, neg_one_smul, Submodule.mem_bot]; exact ⟨h v, fun e => by simp [e]⟩, finrank_bot]
lemma d_a4 {d : ℕ} (hd : d ≠ 0) (a b : Fin d → (Fin 3 → ℂ)) (e : milnorFiber a ≃ₜ milnorFiber b) (he : ∀ x, e (monodromy a hd x) = monodromy b hd (e x)) : dimH1Neg a = dimH1Neg b := by
  unfold dimH1Neg; rw [dif_neg hd, dif_neg hd]
  let F := (singularHomologyFunctor (ModuleCat.{0} ℂ) 1).obj (ModuleCat.of ℂ ℂ)
  let eI : TopCat.of (milnorFiber a) ≅ TopCat.of (milnorFiber b) := TopCat.isoOfHomeo e
  let el := (F.mapIso eI).toLinearEquiv
  let ta : Module.End ℂ _ := (F.map (TopCat.ofHom (monodromy a hd))).hom
  let tb : Module.End ℂ _ := (F.map (TopCat.ofHom (monodromy b hd))).hom; have hl : ∀ v, tb (el v) = el (ta v) := ConcreteCategory.congr_hom <| by
    simpa using F.congr_map (show eI.hom ≫ TopCat.ofHom (monodromy b hd) =
      TopCat.ofHom (monodromy a hd) ≫ eI.hom from TopCat.ext fun x => (he x).symm)
  exact (LinearEquiv.ofBijective ((el.toLinearMap.comp (ta.eigenspace (-1)).subtype).codRestrict
    (tb.eigenspace (-1)) fun ⟨u, hu⟩ => Module.End.mem_eigenspace_iff.mpr (by
      simpa [hl] using congr_arg el (Module.End.mem_eigenspace_iff.mp hu)))
    ⟨fun _ _ h => Subtype.ext (el.injective (congr_arg Subtype.val h)), fun ⟨w, hw⟩ => ⟨⟨el.symm w,
      Module.End.mem_eigenspace_iff.mpr (el.injective (by
        rw [← hl, map_smul, el.apply_symm_apply]; exact Module.End.mem_eigenspace_iff.mp hw))⟩,
      Subtype.ext (el.apply_symm_apply w)⟩⟩).finrank_eq
noncomputable def d_M {d : ℕ} (a : Fin d → (Fin 3 → ℂ)) (p : Equiv.Perm (Fin d)) (c : Fin d → ℂ) (M : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) : Fin d → (Fin 3 → ℂ) :=
  fun i k => c i * (a (p i) ⬝ᵥ M (Pi.single k 1))
lemma d_ax (M : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (x : Fin 3 → ℂ) : M x = ∑ k, x k • M (Pi.single k 1) := by
  conv_lhs => rw [show x = ∑ k, x k • Pi.single k (1 : ℂ) by ext l; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, map_smul]
lemma d_ab {d : ℕ} (a : Fin d → (Fin 3 → ℂ)) (p : Equiv.Perm (Fin d)) (c : Fin d → ℂ) (M : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (i : Fin d) (x : Fin 3 → ℂ) : d_M a p c M i ⬝ᵥ x = c i * (a (p i) ⬝ᵥ M x) := by
  rw [d_ax M x, dotProduct_sum]; simp only [d_M, dotProduct, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma d_ay {d : ℕ} (hd : d ≠ 0) (a : Fin d → (Fin 3 → ℂ)) (p : Equiv.Perm (Fin d)) (c : Fin d → ℂ) (hc : ∀ i, c i ≠ 0) (M : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) : dimH1Neg (d_M a p c M) = dimH1Neg a := by
  have hp : (∏ i, c i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hc i
  let w : ℂ := exp (log (∏ i, c i) / d); have hw0 : w ≠ 0 := Complex.exp_ne_zero _; have hwd : w ^ d = ∏ i, c i := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd), Complex.exp_log hp]
  have cl : ∀ L : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ), Continuous L := LinearMap.continuous_of_finiteDimensional; have hf : ∀ x : milnorFiber (d_M a p c M), w • M x.1 ∈ milnorFiber a := fun ⟨x, hx⟩ => by
    simp only [milnorFiber, Set.mem_ofPred_eq, d_ab, prod_mul_distrib, dotProduct_smul, smul_eq_mul,
      prod_const, card_univ, Fintype.card_fin, hwd] at hx ⊢; rwa [Equiv.prod_comp p fun i => a i ⬝ᵥ M x] at hx
  have hb : ∀ y : milnorFiber a, w⁻¹ • M.symm y.1 ∈ milnorFiber (d_M a p c M) := fun ⟨y, hy⟩ => by
    simp only [milnorFiber, Set.mem_ofPred_eq, d_ab, map_smul, LinearEquiv.apply_symm_apply, dotProduct_smul,
      smul_eq_mul, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] at hy ⊢
    rw [Equiv.prod_comp p fun i => a i ⬝ᵥ y, hy, mul_one, inv_pow, hwd, mul_inv_cancel₀ hp]
  exact d_a4 hd _ _ ⟨⟨fun x => ⟨_, hf x⟩, fun y => ⟨_, hb y⟩,
    fun _ => Subtype.ext (by simp [smul_smul, inv_mul_cancel₀ hw0]),
    fun _ => Subtype.ext (by simp [smul_smul, mul_inv_cancel₀ hw0])⟩,
    ((continuous_const (y := w)).smul ((cl M.toLinearMap).comp continuous_subtype_val)).subtype_mk _,
    ((continuous_const (y := w⁻¹)).smul ((cl M.symm.toLinearMap).comp continuous_subtype_val)).subtype_mk _⟩
    fun x => Subtype.ext (by change w • M (zeta d • x.1) = zeta d • (w • M x.1); rw [map_smul, smul_comm])
noncomputable def d_4 (u : Fin 3 → Fin 3 → ℂ) (h : ∀ a b c : ℂ, a • u 0 + b • u 1 + c • u 2 = 0 → a = 0 ∧ b = 0 ∧ c = 0) : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  let f : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    ⟨⟨fun z => z 0 • u 0 + z 1 • u 1 + z 2 • u 2, fun _ _ => by simp only [Pi.add_apply, add_smul, add_assoc, add_left_comm]⟩,
     fun _ _ => by simp [smul_add, smul_smul]⟩
  have hi : Function.Injective f := LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr fun _ hz => by
    obtain ⟨a, b, c⟩ := h _ _ _ hz; ext k; fin_cases k <;> assumption
  LinearEquiv.ofBijective f ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
lemma d_y (u : Fin 3 → Fin 3 → ℂ) (h) (k : Fin 3) : d_4 u h (Pi.single k 1) = u k := by fin_cases k <;> simp [d_4, LinearEquiv.ofBijective]
lemma d_az {w u0 u1 u2 : Fin 3 → ℂ} (h0 : w ⬝ᵥ u0 = 0) (h1 : w ⬝ᵥ u1 = 0) (h2 : w ⬝ᵥ u2 = 1) (hl : ∀ a b : ℂ, a • u0 + b • u1 = 0 → a = 0 ∧ b = 0) (a b c : ℂ) (hz : a • u0 + b • u1 + c • u2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc : c = 0 := by simpa [dotProduct_add, dotProduct_smul, h0, h1, h2] using congr_arg (w ⬝ᵥ ·) hz
  subst hc; simp only [zero_smul, add_zero] at hz; exact ⟨(hl _ _ hz).1, (hl _ _ hz).2, rfl⟩
lemma d_aA (w : Fin 3 → ℂ) (hw : w ≠ 0) : ∃ u0 u1 : Fin 3 → ℂ, w ⬝ᵥ u0 = 0 ∧ w ⬝ᵥ u1 = 0 ∧ ∀ a b : ℂ, a • u0 + b • u1 = 0 → a = 0 ∧ b = 0 := by
  let f : (Fin 3 → ℂ) →ₗ[ℂ] ℂ := ⟨⟨(w ⬝ᵥ ·), dotProduct_add w⟩, fun _ _ => by simp [dotProduct_smul]⟩
  have hk : Module.finrank ℂ (LinearMap.ker f) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker f; rw [show LinearMap.range f = ⊤ from Submodule.eq_top_iff'.mpr fun c => let ⟨k, hk⟩ := Function.ne_iff.mp hw
      ⟨(c / w k) • Pi.single k 1, by simp [f, div_mul_cancel₀ c hk]⟩,
      finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h; omega
  let b := Module.finBasisOfFinrankEq ℂ (LinearMap.ker f) hk; refine ⟨(b 0).1, (b 1).1, (b 0).2, (b 1).2, fun z0 z1 hz => ?_⟩
  have hl := Fintype.linearIndependent_iff.mp b.linearIndependent ![z0, z1]
    (by simpa [Fin.sum_univ_two] using (Subtype.ext hz : z0 • b 0 + z1 • b 1 = 0))
  exact ⟨hl 0, hl 1⟩
theorem dimH1Neg_eq_zero_of_submaximal
    {d : ℕ} (hd : 4 ≤ d) (heven : Even d) (a : Fin d → (Fin 3 → ℂ)) (ha : IsEssArr a)
    (hp : ∃ p : z_P2, OMA.S_arxiv_1803_05386.mult a p = d - 1) :
    OMA.S_arxiv_1803_05386.dimH1Neg a = 0 := by
  have _ : True := by cases heven; cases ha; trivial
  have hd0 : d ≠ 0 := by omega
  have : NeZero d := ⟨hd0⟩; obtain ⟨p, hp⟩ := hp
  let S := univ.filter fun i => a i ⬝ᵥ p.rep = 0
  obtain ⟨i0, hi0e⟩ := card_eq_one.mp (show #(univ \ S) = 1 by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, show #S = d - 1 from hp]; omega)
  have hi0 : a i0 ⬝ᵥ p.rep ≠ 0 := by simpa [S] using (hi0e ▸ mem_singleton_self i0 : i0 ∈ univ \ S)
  obtain ⟨u0, u1, hu0, hu1, hli⟩ := d_aA (a i0) fun h => hi0 (by simp [h])
  let u2 := (a i0 ⬝ᵥ p.rep)⁻¹ • p.rep; have hu2 : a i0 ⬝ᵥ u2 = 1 := by simp [u2, dotProduct_smul, inv_mul_cancel₀ hi0]
  let M := d_4 ![u0, u1, u2] (d_az hu0 hu1 hu2 hli)
  let b := d_M a (Equiv.swap 0 i0) (fun _ => 1) M
  rw [← d_ay hd0 a (Equiv.swap 0 i0) (fun _ => 1) (fun _ => one_ne_zero) M]
  have hb0 : b 0 = ![0, 0, 1] := by ext k; fin_cases k <;> simp [b, d_M, M, d_y, hu0, hu1, hu2]
  have hbi : ∀ i ≠ (0 : Fin d), b i 2 = 0 := fun i hi => by
    have ho : a (Equiv.swap 0 i0 i) ⬝ᵥ p.rep = 0 := by_contra fun h =>
      hi ((Equiv.swap 0 i0).injective ((mem_singleton.mp (hi0e ▸ by simp [S, h])).trans
        (Equiv.swap_apply_left 0 i0).symm))
    simp [b, d_M, M, d_y, u2, dotProduct_smul, ho]
  let g1 : ℝ → ℂ := fun s => exp (2 * Real.pi * d_e * s / d)
  let g2 : ℝ → ℂ := fun s => exp (-(2 * Real.pi * d_e * (d - 1 : ℕ) * s / d))
  have hm : ∀ (s : I) (x : milnorFiber b),
      (![g1 s.1 * x.1 0, g1 s.1 * x.1 1, g2 s.1 * x.1 2] : Fin 3 → ℂ) ∈ milnorFiber b := fun s x => by
    change ∏ i, (b i ⬝ᵥ _) = 1; rw [← mul_prod_erase univ _ (mem_univ (0 : Fin d)),
      show b 0 ⬝ᵥ _ = g2 s.1 * (b 0 ⬝ᵥ x.1) by simp [hb0, dotProduct, z_f3],
      prod_congr rfl fun i hi => show b i ⬝ᵥ _ = g1 s.1 * (b i ⬝ᵥ x.1) by
        simp [dotProduct, z_f3, hbi i (mem_erase.mp hi).1]; ring,
      prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hg : g2 s.1 * g1 s.1 ^ (d - 1) = 1 := by simp only [g1, g2, ← Complex.exp_nat_mul, ← Complex.exp_add]; convert Complex.exp_zero using 2; ring
    linear_combination (b 0 ⬝ᵥ x.1) * (∏ i ∈ univ.erase 0, b i ⬝ᵥ x.1) * hg +
      (mul_prod_erase univ (fun i => b i ⬝ᵥ x.1) (mem_univ 0)).trans x.2
  have hg2 : g2 1 = zeta d := by
    have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0; simp only [g2, zeta, Complex.ofReal_one, mul_one, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; have hdc : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0; rw [show -(2 * ↑Real.pi * d_e * ((d : ℂ) - 1) / d) = 2 * ↑Real.pi * d_e / d - 2 * ↑Real.pi * d_e by
      rw [div_sub' hdc, ← neg_div, div_eq_div_iff hdc hdc]; ring, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  let X := TopCat.of (milnorFiber b); let f1 : X ⟶ X := TopCat.ofHom (monodromy b hd0)
  let Hm : TopCat.Homotopy (𝟙 X) f1 := ⟨⟨fun sx => ⟨_, hm sx.1 sx.2⟩,
    (continuous_pi fun k => by
      have : Continuous fun sx : I × milnorFiber b => (sx.1.1 : ℂ) := Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
      have : Continuous fun sx : I × milnorFiber b => sx.2.1 k := (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
      fin_cases k <;> dsimp [g1, g2] <;> fun_prop).subtype_mk _⟩,
    fun _ => by ext k; fin_cases k <;> simp [g1, g2],
    fun _ => by ext k; fin_cases k <;> simp [f1, monodromy, g1, hg2, zeta]⟩
  refine d_aw hd0 b fun v hv => ?_
  have h0 : monodromyH1 b hd0 v = v := (fun (G : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℂ) ℕ) {Y} (g : Y ⟶ Y)
      (e : HomologicalComplex.homologyMap (G.map (𝟙 Y)) 1 = HomologicalComplex.homologyMap (G.map g) 1) (w : (G.obj Y).homology 1) =>
      show (HomologicalComplex.homologyMap (G.map g) 1).hom w = w by
        have h := ConcreteCategory.congr_hom e.symm w; rwa [G.map_id, HomologicalComplex.homologyMap_id, ModuleCat.id_apply] at h)
    ((singularChainComplexFunctor _).obj (ModuleCat.of ℂ ℂ)) f1
    (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor Hm _ 1) v
  exact (smul_eq_zero.mp (show (2 : ℂ) • v = 0 by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (h0.symm.trans hv))).resolve_left two_ne_zero
noncomputable def d_c {m : ℕ} (al bt : Fin m → ℂ) : Fin (m + 1) → (Fin 3 → ℂ) :=
  Fin.cases ![0, 0, 1] fun j => ![-al j, 1, -bt j]
lemma d_aU {T : Type*} [Finite T] (f : T → ℂ) : ∃ u : ℂ, u ≠ 0 ∧ ∀ i, f i ≠ 0 → (u * f i).re ≠ 0 := by
  obtain ⟨r, -, hr⟩ := (Set.infinite_univ.sdiff (Set.finite_range fun i => (f i).re / (f i).im)).nonempty
  refine ⟨1 + d_e * r, fun h => (one_ne_zero (α := ℝ)) (by simpa using congr_arg Complex.re h), fun i hd h0 => ?_⟩
  have h1 : (f i).re - r * (f i).im = 0 := by simpa using h0
  by_cases hi : (f i).im = 0
  · exact hd (Complex.ext (by simpa [hi] using h1) hi)
  · exact hr ⟨i, by symm; rw [eq_div_iff hi]; linarith⟩
lemma d_a5 {m : ℕ} (a : Fin (m + 1) → (Fin 3 → ℂ)) (ha : IsEssArr a) (h3 : ∀ p : z_P2, mult a p ≤ 3) : ∃ al bt : Fin m → ℂ, (∀ i j, al i ≠ al j → (al i).re ≠ (al j).re) ∧ (∀ i j, i ≠ j → al i = al j → (bt i).re ≠ (bt j).re) ∧ (∀ s, #(univ.filter fun j : Fin m => al j = s) ≤ 2) ∧ dimH1Neg a = dimH1Neg (d_c al bt) := by
  obtain ⟨b0, b1, hb0, hb1, hli⟩ := d_aA (a 0) (ha.1 0); obtain ⟨k0, hk0⟩ := Function.ne_iff.mp (ha.1 0)
  let u2 : Fin 3 → ℂ := (a 0 k0)⁻¹ • Pi.single k0 1; have hu2 : a 0 ⬝ᵥ u2 = 1 := by simp [u2, dotProduct_smul, inv_mul_cancel₀ hk0]
  have hbad : {t : ℂ | ∃ j : Fin m, a j.succ ⬝ᵥ (b0 + t • b1) = 0}.Finite :=
    (Set.finite_range fun j : Fin m => -(a j.succ ⬝ᵥ b0) / (a j.succ ⬝ᵥ b1)).subset fun t ⟨j, hj⟩ => ⟨j, by
      simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hj; by_cases h1 : a j.succ ⬝ᵥ b1 = 0
      · simp only [h1, mul_zero, add_zero] at hj; exfalso
        let M0 := d_4 ![b0, b1, u2] (d_az hb0 hb1 hu2 hli); refine ha.2.1 j.succ 0 j.succ_ne_zero (a j.succ ⬝ᵥ u2) (funext fun l => ?_)
        obtain ⟨y, hy⟩ := M0.surjective (Pi.single l 1); have hv : a j.succ ⬝ᵥ M0 y = ((a j.succ ⬝ᵥ u2) • a 0) ⬝ᵥ M0 y := by
          rw [d_ax M0 y]; simp only [dotProduct_sum, dotProduct_smul, smul_dotProduct]; exact sum_congr rfl fun k _ => by fin_cases k <;> simp [M0, d_y, hj, h1, hb0, hb1, hu2]
        simpa [hy] using hv
      · symm; rw [eq_div_iff h1]; linear_combination hj⟩
  obtain ⟨t0, -, _⟩ := (Set.infinite_univ.sdiff hbad).nonempty; obtain ⟨t1, ⟨-, ht1⟩, htne⟩ := ((Set.infinite_univ.sdiff hbad).sdiff (Set.finite_singleton t0)).nonempty
  let u0 := b0 + t0 • b1; let u1 := b0 + t1 • b1; have hg1 : ∀ j : Fin m, a j.succ ⬝ᵥ u1 ≠ 0 := fun j h => ht1 ⟨j, h⟩
  have hu0 : a 0 ⬝ᵥ u0 = 0 := by simp [u0, dotProduct_add, dotProduct_smul, hb0, hb1]
  have hu1 : a 0 ⬝ᵥ u1 = 0 := by simp [u1, dotProduct_add, dotProduct_smul, hb0, hb1]
  let M := d_4 ![u0, u1, u2] <| d_az hu0 hu1 hu2 fun z0 z1 hz => by
    obtain ⟨s1, s2⟩ := hli (z0 + z1) (z0 * t0 + z1 * t1)
      (by simpa [u0, u1, smul_add, add_smul, smul_smul, add_assoc, add_left_comm, add_comm] using hz)
    have r1 := (mul_eq_zero.mp (show z1 * (t1 - t0) = 0 by linear_combination s2 - t0 * s1)).resolve_right
      (sub_ne_zero.mpr htne)
    exact ⟨by linear_combination s1 - r1, r1⟩
  let c : Fin (m + 1) → ℂ := Fin.cases 1 fun j => (a j.succ ⬝ᵥ u1)⁻¹
  have hc : ∀ i, c i ≠ 0 := Fin.cases one_ne_zero fun j => inv_ne_zero (hg1 j)
  let al : Fin m → ℂ := fun j => -(a j.succ ⬝ᵥ u0) / (a j.succ ⬝ᵥ u1)
  let bt : Fin m → ℂ := fun j => -(a j.succ ⬝ᵥ u2) / (a j.succ ⬝ᵥ u1)
  have heq : d_M a (.refl _) c M = d_c al bt := funext <| Fin.cases
    (funext fun k => by fin_cases k <;> simp [d_M, d_c, c, M, d_y, hu0, hu1, hu2]) fun j =>
    funext fun k => by fin_cases k <;>
      simp [d_M, d_c, c, al, bt, M, d_y, div_eq_inv_mul, inv_mul_cancel₀ (hg1 j)]
  have hds : ∀ i j, i ≠ j → al i = al j → bt i ≠ bt j := fun i j hne hal hbt => by
    have hr : d_M a (.refl _) c M i.succ = d_M a (.refl _) c M j.succ := by simp [heq, d_c, hal, hbt]
    refine ha.2.1 i.succ j.succ (Fin.succ_inj.not.mpr hne) ((c i.succ)⁻¹ * c j.succ) (funext fun l => ?_)
    obtain ⟨y, hy⟩ := M.surjective (Pi.single l 1); have h1 := congr_arg (· ⬝ᵥ y) hr; simp only [d_ab, Equiv.refl_apply, hy] at h1; simpa [mul_assoc, inv_mul_cancel_left₀ (hc i.succ)] using congr_arg ((c i.succ)⁻¹ * ·) h1
  have hcd : ∀ s, #(univ.filter fun j => al j = s) ≤ 2 := fun s => by
    let v : Fin 3 → ℂ := ![1, s, 0]; have hmv : M v ≠ 0 := M.map_ne_zero_iff.mpr fun h => one_ne_zero (congr_fun h 0)
    let p := Projectivization.mk ℂ (M v) hmv; obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ p.rep_nonzero hmv).mp p.mk_rep; have hle := (card_le_card (show insert 0 ((univ.filter fun j => al j = s).map
        ⟨Fin.succ, Fin.succ_injective _⟩) ⊆ univ.filter fun i => a i ⬝ᵥ p.rep = 0 from fun i hi => by
      simp only [mem_filter, mem_univ, true_and, ← ht, Units.smul_def, dotProduct_smul, smul_eq_mul,
        mul_eq_zero, or_iff_right t.ne_zero]
      rw [← mul_eq_zero_iff_left (hc i), show c i * (a i ⬝ᵥ M v) = d_c al bt i ⬝ᵥ v by rw [← heq, d_ab]; rfl]
      rcases mem_insert.mp hi with rfl | hi
      · simp [d_c, v, dotProduct, z_f3]
      · obtain ⟨j, hj, rfl⟩ := mem_map.mp hi; have := (mem_filter.mp hj).2; simp [d_c, v, dotProduct, z_f3, this])).trans (h3 p)
    rw [card_insert_of_notMem (by simp), card_map] at hle; omega
  obtain ⟨mu, hmu, hmr⟩ := d_aU fun p : Fin m × Fin m => al p.1 - al p.2
  obtain ⟨nu, hnu, hnr⟩ := d_aU fun p : Fin m × Fin m => bt p.1 - bt p.2
  let N := d_4 ![![nu⁻¹ * mu, 0, 0], ![0, nu⁻¹, 0], ![0, 0, 1]] fun z0 z1 z2 hz =>
    ⟨(mul_eq_zero.mp (by simpa using congr_fun hz 0)).resolve_right (mul_ne_zero (inv_ne_zero hnu) hmu),
     (mul_eq_zero.mp (by simpa using congr_fun hz 1)).resolve_right (inv_ne_zero hnu),
     by simpa using congr_fun hz 2⟩
  let c' : Fin (m + 1) → ℂ := Fin.cases 1 fun _ => nu
  have hN : d_M (d_c al bt) (.refl _) c' N = d_c (fun j => mu * al j) (fun j => nu * bt j) :=
    funext <| Fin.cases (funext fun k => by fin_cases k <;> simp [d_M, d_c, c', N, d_y]) fun j =>
      funext fun k => by fin_cases k <;> simp [d_M, d_c, c', N, d_y, mul_inv_cancel₀ hnu]; rw [
        show nu * (al j * (nu⁻¹ * mu)) = nu * nu⁻¹ * (mu * al j) by ring, mul_inv_cancel₀ hnu, one_mul]
  exact ⟨_, _, fun i j h e => hmr (i, j) (sub_ne_zero.mpr fun h0 => h (by rw [h0]))
      (by dsimp; rw [mul_sub, Complex.sub_re, e, sub_self]),
    fun i j hne he e => hnr (i, j) (sub_ne_zero.mpr (hds i j hne (mul_left_cancel₀ hmu he)))
      (by dsimp; rw [mul_sub, Complex.sub_re, e, sub_self]),
    fun s => by convert hcd (mu⁻¹ * s) using 2; ext j; simp [eq_inv_mul_iff_mul_eq₀ hmu],
    by rw [← hN, d_ay m.succ_ne_zero _ (.refl _) c' (Fin.cases one_ne_zero fun _ => hnu) N,
      ← heq, d_ay m.succ_ne_zero a (.refl _) c hc M]⟩
section LoopFn
open scoped Simplicial
noncomputable def d_at {X : Type} [TopologicalSpace X] {x y : X} (p : Path x y) : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ :=
  ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋1⦌)).symm
    (p.toContinuousMap.comp ⟨_, stdSimplexHomeomorphUnitInterval.continuous⟩)
noncomputable abbrev d_n {X : Type} [TopologicalSpace X] {x y : X} (p : Path x y) := (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := ModuleCat.of ℂ ℂ) (d_at p)
def d_0 {X : Type} [TopologicalSpace X] (c : ModuleCat.of ℂ ℂ ⟶ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℂ ℂ)).X 1) : Prop := ∃ b, c = b ≫ ((TopCat.toSSet.obj (TopCat.of X)).chainComplex _).d 2 1
lemma d_F {X : Type} [TopologicalSpace X] {a b} (ha : @d_0 X _ a) (hb : d_0 b) : d_0 (a + b) := let ⟨x, hx⟩ := ha; let ⟨y, hy⟩ := hb; ⟨x + y, by rw [hx, hy, Preadditive.add_comp]⟩
lemma d_O {X : Type} [TopologicalSpace X] {a b} (ha : @d_0 X _ a) (hb : d_0 b) : d_0 (a - b) := let ⟨x, hx⟩ := ha; let ⟨y, hy⟩ := hb; ⟨x - y, by rw [hx, hy, Preadditive.sub_comp]⟩
lemma d_aB {X : Type} [TopologicalSpace X] {x y : X} (p : Path x y) : let S := TopCat.toSSet.obj (TopCat.of X)
    d_n p ≫ (S.chainComplex _).d 1 0 = S.ιChainComplex (TopCat.toSSetObj₀Equiv.symm y) -
      S.ιChainComplex (TopCat.toSSetObj₀Equiv.symm x) := by
  intro S; have hd : ∀ (i : Fin 2) z, p (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (i.succAbove 0))) = z →
      S.δ i (d_at p) = TopCat.toSSetObj₀Equiv.symm z := fun i z hz => TopCat.toSSetObj₀Equiv.injective <| by
    change p (stdSimplexHomeomorphUnitInterval (stdSimplex.map i.succAbove default)) = _; rw [Subsingleton.elim default (stdSimplex.vertex 0), stdSimplex.map_vertex, hz, Equiv.apply_symm_apply]
  rw [SSet.ιChainComplex_d (n := 0), Fin.sum_univ_two,
    hd 0 y (by rw [show Fin.succAbove (0 : Fin 2) 0 = 1 from rfl, stdSimplexHomeomorphUnitInterval_one, p.target]),
    hd 1 x (by rw [show Fin.succAbove (1 : Fin 2) 0 = 0 from rfl, stdSimplexHomeomorphUnitInterval_zero, p.source])]
  simp [S, sub_eq_add_neg]
lemma d_A (z : stdSimplex ℝ (Fin 2)) : ((stdSimplex.map (Fin.succAbove (0 : Fin 3)) z).1 1 = z.1 0 ∧ (stdSimplex.map (Fin.succAbove (0 : Fin 3)) z).1 2 = z.1 1) ∧ ((stdSimplex.map (Fin.succAbove (1 : Fin 3)) z).1 1 = 0 ∧ (stdSimplex.map (Fin.succAbove (1 : Fin 3)) z).1 2 = z.1 1) ∧ ((stdSimplex.map (Fin.succAbove (2 : Fin 3)) z).1 1 = z.1 1 ∧ (stdSimplex.map (Fin.succAbove (2 : Fin 3)) z).1 2 = 0) := by
  have h21 : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = 1 := rfl; simp only [stdSimplex.map, Subtype.coe_mk, FunOnFinite.linearMap_apply_apply, sum_filter,
    Fin.sum_univ_two, h21]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp <;> rfl
lemma d_aO {X : Type} [TopologicalSpace X] (g : C(stdSimplex ℝ (Fin 3), X)) {x0 x1 x2 : X} (p0 : Path x1 x2) (p1 : Path x0 x2) (p2 : Path x0 x1) (h0 : ∀ z, g (stdSimplex.map (Fin.succAbove 0) z) = p0 (stdSimplexHomeomorphUnitInterval z)) (h1 : ∀ z, g (stdSimplex.map (Fin.succAbove 1) z) = p1 (stdSimplexHomeomorphUnitInterval z)) (h2 : ∀ z, g (stdSimplex.map (Fin.succAbove 2) z) = p2 (stdSimplexHomeomorphUnitInterval z)) : d_0 (d_n p0 - d_n p1 + d_n p2) := by
  let S := TopCat.toSSet.obj (TopCat.of X); let e1 := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋1⦌)
  let t : S _⦋2⦌ := ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋2⦌)).symm g; refine ⟨S.ιChainComplex t, ?_⟩; rw [SSet.ιChainComplex_d (n := 1), z_f3,
    show S.δ (0 : Fin 3) t = d_at p0 from e1.injective (by ext z; exact h0 z),
    show S.δ (1 : Fin 3) t = d_at p1 from e1.injective (by ext z; exact h1 z),
    show S.δ (2 : Fin 3) t = d_at p2 from e1.injective (by ext z; exact h2 z)]
  simp [S, sub_eq_add_neg, add_assoc]
lemma d_Z {X : Type} [TopologicalSpace X] (x : X) : d_0 (d_n (.refl x)) := by
  simpa using d_aO ⟨fun _ => x, continuous_const⟩ (.refl x) (.refl x) (.refl x)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
lemma d_L {X : Type} [TopologicalSpace X] {x y z : X} (p : Path x y) (q : Path y z) : d_0 (d_n (p.trans q) - (d_n p + d_n q)) := by
  let r : stdSimplex ℝ (Fin 3) → I := fun w => ⟨(w.1 1 + 2 * w.1 2) / 2, by
    have := w.2.2; simp only [z_f3] at this; exact ⟨by linarith [w.2.1 1, w.2.1 2], by linarith [w.2.1 0, w.2.1 1, w.2.1 2]⟩⟩
  have cc : ∀ k, Continuous fun w : stdSimplex ℝ (Fin 3) => w.1 k :=
    fun k => (continuous_apply k).comp continuous_subtype_val
  obtain ⟨b, hb⟩ := d_aO ⟨fun w => (p.trans q) (r w), (p.trans q).continuous.comp ((((cc 1).add (continuous_const.mul (cc 2))).div_const 2).subtype_mk _)⟩
    q (p.trans q) p
    (fun u => by
      obtain ⟨⟨a, c⟩, -, -⟩ := d_A u; have hv : (r (stdSimplex.map (Fin.succAbove (0 : Fin 3)) u)).1 = (1 + u.1 1) / 2 := by
        change (_ + 2 * _) / 2 = _; rw [a, c]; linarith [show u.1 0 + u.1 1 = 1 by simpa [Fin.sum_univ_two] using u.2.2]
      change (p.trans q) (r _) = _; rw [Path.trans_apply]; split_ifs with h
      · change (r _).1 ≤ 1 / 2 at h; rw [show (⟨2 * (r _).1, _⟩ : I) = 1 from Subtype.ext (by change 2 * (r _).1 = 1; linarith [u.2.1 1]),
          show stdSimplexHomeomorphUnitInterval u = 0 from Subtype.ext (show u.1 1 = 0 by linarith [u.2.1 1]),
          p.target, q.source]
      · exact congr_arg q (Subtype.ext (by change 2 * (r _).1 - 1 = u.1 1; linarith)))
    (fun u => by obtain ⟨-, ⟨a, c⟩, -⟩ := d_A u; exact congr_arg (p.trans q) (Subtype.ext (show (r _).1 = u.1 1 by change (_ + 2 * _) / 2 = _; rw [a, c]; ring)))
    (fun u => by
      obtain ⟨-, -, ⟨a, c⟩⟩ := d_A u; have hv : (r (stdSimplex.map (Fin.succAbove (2 : Fin 3)) u)).1 = u.1 1 / 2 := by change (_ + 2 * _) / 2 = _; rw [a, c]; ring
      have : u.1 1 ≤ 1 := by linarith [u.2.1 0, show u.1 0 + u.1 1 = 1 by simpa [Fin.sum_univ_two] using u.2.2]
      change (p.trans q) (r _) = _; rw [Path.trans_apply, dif_pos (show (r _).1 ≤ 1 / 2 by linarith)]
      exact congr_arg p (Subtype.ext (by change 2 * (r _).1 = u.1 1; linarith)))
  exact ⟨-b, by rw [Preadditive.neg_comp, ← hb]; abel⟩
lemma d_an {X : Type} [TopologicalSpace X] {x y : X} {p q : Path x y} (h : p.Homotopic q) : d_0 (d_n q - d_n p) := by
  obtain ⟨H⟩ := h; have cc : ∀ k, Continuous fun w : stdSimplex ℝ (Fin 3) => w.1 k :=
    fun k => (continuous_apply k).comp continuous_subtype_val
  let c2 : C(stdSimplex ℝ (Fin 3), I) := ⟨fun w => ⟨w.1 2, w.2.1 2, by
    have := w.2.2; simp only [z_f3] at this; linarith [w.2.1 0, w.2.1 1]⟩, (cc 2).subtype_mk _⟩
  let c12 : C(stdSimplex ℝ (Fin 3), I) := ⟨fun w => ⟨w.1 1 + w.1 2, add_nonneg (w.2.1 1) (w.2.1 2), by
    have := w.2.2; simp only [z_f3] at this; linarith [w.2.1 0]⟩, ((cc 1).add (cc 2)).subtype_mk _⟩
  let dg : Path x y := ⟨⟨fun t => H (t, t), by fun_prop⟩, by simp, by simp⟩
  let si := stdSimplexHomeomorphUnitInterval; have f0 : ∀ u, c12 (stdSimplex.map (Fin.succAbove 0) u) = 1 ∧
      c2 (stdSimplex.map (Fin.succAbove 0) u) = si u := fun u =>
    ⟨Subtype.ext (by change _ + _ = 1; rw [(d_A u).1.1, (d_A u).1.2]; simpa [Fin.sum_univ_two] using u.2.2),
     Subtype.ext (d_A u).1.2⟩
  have f1 : ∀ u, c2 (stdSimplex.map (Fin.succAbove 1) u) = si u ∧
      c12 (stdSimplex.map (Fin.succAbove 1) u) = si u := fun u =>
    ⟨Subtype.ext (d_A u).2.1.2, Subtype.ext (by change _ + _ = u.1 1; rw [(d_A u).2.1.1, (d_A u).2.1.2, zero_add])⟩
  have f2 : ∀ u, c2 (stdSimplex.map (Fin.succAbove 2) u) = 0 ∧
      c12 (stdSimplex.map (Fin.succAbove 2) u) = si u := fun u =>
    ⟨Subtype.ext (d_A u).2.2.2, Subtype.ext (by change _ + _ = u.1 1; rw [(d_A u).2.2.1, (d_A u).2.2.2, add_zero])⟩
  have h1 := d_aO ⟨fun w => H (c2 w, c12 w), by fun_prop⟩ (.refl y) dg p
    (fun u => by change H (_, c12 _) = y; rw [(f0 u).1]; simp)
    (fun u => by change H (c2 _, c12 _) = _; rw [(f1 u).1, (f1 u).2]; rfl)
    (fun u => by change H (c2 _, c12 _) = _; rw [(f2 u).1, (f2 u).2]; simp [si])
  have h2 := d_aO ⟨fun w => H (c12 w, c2 w), by fun_prop⟩ q dg (.refl x)
    (fun u => by change H (c12 _, c2 _) = _; rw [(f0 u).1, (f0 u).2]; simp [si])
    (fun u => by change H (c12 _, c2 _) = _; rw [(f1 u).1, (f1 u).2]; rfl)
    (fun u => by change H (_, c2 _) = x; rw [(f2 u).1]; simp)
  convert d_F (d_O (d_O h2 h1) (d_Z x)) (d_Z y) using 1; abel
noncomputable def d_a6 {L : ChainComplex (ModuleCat.{0} ℂ) ℕ} (f : L.cycles 1 ⟶ ModuleCat.of ℂ ℂ) (c : ModuleCat.of ℂ ℂ ⟶ L.X 1) (hc : c ≫ L.d 1 0 = 0) : ℂ := (L.liftCycles c 0 (by simp) hc ≫ f).hom 1
lemma d_P {L : ChainComplex (ModuleCat.{0} ℂ) ℕ} {f : L.cycles 1 ⟶ ModuleCat.of ℂ ℂ} (hf : L.toCycles 2 1 ≫ f = 0) {c1 c2 hc1 hc2} (hb : ∃ b : _ ⟶ L.X 2, c1 - c2 = b ≫ L.d 2 1) : d_a6 f c1 hc1 = d_a6 f c2 hc2 := by
  obtain ⟨b, hb⟩ := hb; refine ConcreteCategory.congr_hom (sub_eq_zero.mp ?_) 1
  rw [← Preadditive.sub_comp, show L.liftCycles c1 0 (by simp) hc1 - L.liftCycles c2 0 (by simp) hc2 =
    b ≫ L.toCycles 2 1 by rw [← cancel_mono (L.iCycles 1)]; simp [hb], Category.assoc, hf, Limits.comp_zero]
lemma d_bf {X : Type} [TopologicalSpace X] {d : ℕ} (hd : d ≠ 0) (hev : Even d) (h : C(X, X)) (hhd : ∀ x, h^[d] x = x) (hne : ∃ v0 : ((singularHomologyFunctor (ModuleCat.{0} ℂ) 1).obj (ModuleCat.of ℂ ℂ)).obj (TopCat.of X), v0 ≠ 0 ∧ (((singularHomologyFunctor (ModuleCat.{0} ℂ) 1).obj (ModuleCat.of ℂ ℂ)).map (TopCat.ofHom h)).hom v0 = -v0) : ∃ F : ∀ {x : X}, Path x x → ℂ, (∀ {x} (a b : Path x x), F (a.trans b) = F a + F b) ∧ (∀ {x}, F (.refl x) = 0) ∧ (∀ {x} (g : Path x x), F g.symm = -F g) ∧ (∀ {x} {a b : Path x x}, a.Homotopic b → F a = F b) ∧ (∀ {x y} (p : Path x y) (g : Path y y), F ((p.trans g).trans p.symm) = F g) ∧ (∀ {x} (g : Path x x), F (g.map h.2) = -F g) ∧ (∀ x0 : X, (∀ x, Joined x0 x) → ∃ g : Path x0 x0, F g ≠ 0) := by
  let R : ModuleCat.{0} ℂ := ModuleCat.of ℂ ℂ; let S : SSet.{0} := TopCat.toSSet.obj (TopCat.of X)
  let K := S.chainComplex R; let hK : K ⟶ K := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom h)) R
  let T : Module.End ℂ (K.homology 1) := (HomologicalComplex.homologyMap hK 1).hom; obtain ⟨v0, hv0, heig⟩ : ∃ v0 : K.homology 1, v0 ≠ 0 ∧ T v0 = -v0 := hne; have hTd : T ^ d = 1 := by
    let G : TopCat.{0} ⥤ ModuleCat.{0} ℂ := TopCat.toSSet ⋙
      (SSet.chainComplexFunctor _).obj R ⋙ HomologicalComplex.homologyFunctor _ _ 1
    have hp : ∀ n, T ^ n = (G.map (TopCat.ofHom ⟨h^[n], h.2.iterate n⟩)).hom := fun n => by
      induction n with
      | zero => rw [pow_zero, show TopCat.ofHom ⟨h^[0], _⟩ = 𝟙 (TopCat.of X) from rfl, G.map_id]; rfl
      | succ n ih => rw [pow_succ', ih, show TopCat.ofHom ⟨h^[n + 1], _⟩ = TopCat.ofHom
          ⟨h^[n], h.2.iterate n⟩ ≫ TopCat.ofHom h from TopCat.ext (Function.iterate_succ_apply' h n), G.map_comp]; rfl
    rw [hp d, show TopCat.ofHom ⟨h^[d], _⟩ = 𝟙 (TopCat.of X) from TopCat.ext hhd, G.map_id]; rfl
  let pr : Module.End ℂ (K.homology 1) := (d : ℂ)⁻¹ • ∑ k ∈ range d, (-1 : ℂ) ^ k • T ^ k; have hTv : ∀ k, (T ^ k) v0 = (-1 : ℂ) ^ k • v0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ', Module.End.mul_apply, ih, heig, neg_smul]
  have hprv : pr v0 = v0 := by simp [pr, hTv, smul_smul, ← mul_pow, ← Nat.cast_smul_eq_nsmul ℂ, inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr hd)]
  have hprT : ∀ w, pr (T w) = -pr w := fun w => by
    simp only [pr, LinearMap.smul_apply, LinearMap.sum_apply, ← smul_neg]; congr 1
    rw [show ∑ k ∈ range d, (-1 : ℂ) ^ k • (T ^ k) (T w) = -∑ k ∈ range d, (-1 : ℂ) ^ (k + 1) • (T ^ (k + 1)) w by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun k _ => by
        rw [pow_succ, mul_neg_one, neg_smul, neg_neg, pow_succ, Module.End.mul_apply]]; congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd; simpa [sum_range_succ, hev.neg_one_pow, hTd] using (sum_range_succ' (fun k => (-1 : ℂ) ^ k • (T ^ k) w) m).symm
  let bs := Module.Basis.ofVectorSpace ℂ (K.homology 1); obtain ⟨idx, hidx⟩ := Finsupp.support_nonempty_iff.mpr fun h0 : bs.repr v0 = 0 =>
    hv0 (bs.repr.injective (by simpa using h0))
  let ph : K.homology 1 ⟶ R := ModuleCat.ofHom ((bs.coord idx).comp pr)
  let ps : K.cycles 1 ⟶ R := K.homologyπ 1 ≫ ph; have hps0 : ps ≠ 0 := fun h0 => Finsupp.mem_support_iff.mp hidx <| by
    have h := ConcreteCategory.congr_hom ((cancel_epi (K.homologyπ 1)).mp (show K.homologyπ 1 ≫ ph = K.homologyπ 1 ≫ 0 by simpa [ps] using h0)) v0
    change bs.coord idx (pr v0) = 0 at h; simpa [hprv] using h
  have hpsb : K.toCycles 2 1 ≫ ps = 0 := by simp [ps, HomologicalComplex.toCycles_comp_homologyπ_assoc]
  have hpsh : HomologicalComplex.cyclesMap hK 1 ≫ ps = -ps := by
    dsimp [ps]; rw [← HomologicalComplex.homologyπ_naturality_assoc, show HomologicalComplex.homologyMap hK 1 ≫
      ph = -ph by ext w; exact (congr_arg (bs.coord idx) (hprT w)).trans (map_neg ..), Preadditive.comp_neg]
  have hld : ∀ {x} (g : Path x x), d_n g ≫ K.d 1 0 = 0 := fun g => by rw [d_aB, sub_self]
  let F : ∀ {x : X}, Path x x → ℂ := fun g => d_a6 ps (d_n g) (hld g)
  have htr : ∀ {x} (a b : Path x x), F (a.trans b) = F a + F b := fun a b =>
    have h12 : (d_n a + d_n b) ≫ K.d 1 0 = 0 := by rw [Preadditive.add_comp, hld, hld, add_zero]
    (d_P (hc2 := h12) hpsb (d_L a b)).trans <| ConcreteCategory.congr_hom ((congr_arg (· ≫ ps)
      (by rw [← cancel_mono (K.iCycles 1)]; simp : K.liftCycles _ 0 _ h12 =
        K.liftCycles _ 0 _ (hld a) + K.liftCycles _ 0 _ (hld b))).trans (Preadditive.add_comp _ _ _ _ _ ps)) 1
  have hrf : ∀ {x}, F (.refl x) = 0 := fun {x} =>
    (d_P (c2 := 0) (hc2 := Limits.zero_comp) hpsb (let ⟨b, e⟩ := d_Z x; ⟨b, by simpa using e⟩)).trans
      (ConcreteCategory.congr_hom ((congr_arg (· ≫ ps) (by rw [← cancel_mono (K.iCycles 1)]; simp :
        K.liftCycles 0 0 _ Limits.zero_comp = 0)).trans Limits.zero_comp) 1)
  have hho : ∀ {x} {a b : Path x x}, a.Homotopic b → F a = F b := fun hh => (d_P hpsb (d_an hh)).symm
  have hsyB : ∀ {x y : X} (p : Path x y), d_0 (d_n p + d_n p.symm) := fun {x _} p => by
    have ⟨b, e⟩ := d_O (d_O (d_Z x) (d_an (Path.Homotopic.trans_symm p))) (d_L p p.symm); exact ⟨b, by rw [← e]; abel⟩
  refine ⟨F, htr, hrf, fun g => eq_neg_of_add_eq_zero_left (by rw [← htr, hho (Path.Homotopic.symm_trans g), hrf]),
    hho, fun p g => d_P hpsb (by
      have ⟨b, e⟩ := d_F (d_F (d_L (p.trans g) p.symm) (d_L p g)) (hsyB p); exact ⟨b, by rw [← e]; abel⟩),
    fun g => ConcreteCategory.congr_hom (show K.liftCycles _ 0 _ (hld (g.map h.2)) ≫ ps = -(K.liftCycles _ 0 _ (hld g) ≫ ps) by
      rw [show K.liftCycles _ 0 (by simp) (hld (g.map h.2)) = K.liftCycles _ 0 (by simp) (hld g) ≫
        HomologicalComplex.cyclesMap hK 1 by rw [← cancel_mono (K.iCycles 1)]; simp [show d_n g ≫ hK.f 1 = d_n (g.map h.2) by rw [SSet.ι_chainComplexMap_f]; rfl],
        Category.assoc, hpsh, Preadditive.comp_neg]) 1,
    fun x0 hj => by_contra fun ha => ?_⟩
  push Not at ha; let et : ∀ x, Path x0 x := fun x => (hj x).somePath
  let bt : K.X 0 ⟶ K.X 1 := Limits.Sigma.desc fun s0 : S _⦋0⦌ => d_n (et (TopCat.toSSetObj₀Equiv s0))
  have hbt : ∀ x, S.ιChainComplex (R := R) (TopCat.toSSetObj₀Equiv.symm x) ≫ bt = d_n (et x) :=
    fun x => (Limits.Sigma.ι_desc _ _).trans (by rw [Equiv.apply_symm_apply])
  have h1p : ∀ s1 : S _⦋1⦌, ∃ (x y : X) (p : Path x y), s1 = d_at p := fun s1 =>
    let f := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋1⦌) s1
    ⟨_, _, ⟨⟨fun t => f (stdSimplexHomeomorphUnitInterval.symm t),
      f.2.comp stdSimplexHomeomorphUnitInterval.symm.continuous⟩, rfl, rfl⟩,
      ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋1⦌)).injective
        (by ext z; exact (congr_arg f (Homeomorph.symm_apply_apply _ z)).symm)⟩
  let cM : K.X 1 ⟶ K.X 1 := 𝟙 _ - K.d 1 0 ≫ bt; have hce : ∀ {x y} (p : Path x y), d_n p ≫ cM = d_n p - (d_n (et y) - d_n (et x)) := fun p => by
    dsimp [cM]; rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, d_aB, Preadditive.sub_comp, hbt, hbt]
  let P : K.X 1 ⟶ K.cycles 1 := Limits.Sigma.desc fun s1 : S _⦋1⦌ =>
    K.liftCycles (S.ιChainComplex s1 ≫ cM) 0 (by simp) (by
      obtain ⟨x, y, p, rfl⟩ := h1p s1; simp only [d_n] at hce; rw [hce p, Preadditive.sub_comp, Preadditive.sub_comp, d_aB, d_aB, d_aB]; abel)
  have hiP : K.iCycles 1 ≫ P = 𝟙 _ := by
    rw [← cancel_mono (K.iCycles 1), Category.assoc, show P ≫ K.iCycles 1 = cM from SSet.chainComplex_hom_ext
      fun s1 => by rw [← Category.assoc, show S.ιChainComplex s1 ≫ P = _ from Limits.Sigma.ι_desc _ s1, HomologicalComplex.liftCycles_i]]; simp [cM]
  have hP0 : P ≫ ps = 0 := SSet.chainComplex_hom_ext fun s1 => by
    rw [← Category.assoc, Limits.comp_zero, show S.ιChainComplex s1 ≫ P = _ from Limits.Sigma.ι_desc _ s1]; obtain ⟨x, y, p, rfl⟩ := h1p s1; let g := ((et x).trans p).trans (et y).symm; obtain ⟨b, hb⟩ := d_F (d_F (d_L ((et x).trans p) (et y).symm) (d_L (et x) p)) (hsyB (et y)); exact ModuleCat.hom_ext <| LinearMap.ext_ring <| (d_P (hc2 := hld g) hpsb
      ⟨-b, by rw [Preadditive.neg_comp, ← hb]; change d_n p ≫ cM - d_n g = _; rw [hce p]; abel⟩).trans (ha g)
  exact hps0 (by rw [← Category.id_comp ps, ← hiP, Category.assoc, hP0, Limits.comp_zero])
end LoopFn
abbrev s4_Q {X : Type*} [TopologicalSpace X] (x y : X) := Path.Homotopic.Quotient x y
noncomputable abbrev d_b {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) : s4_Q x y := ⟦p⟧
lemma d_bg {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) {x y : X} {p q : Path x y} (h : p.Homotopic q) : (p.map hf).Homotopic (q.map hf) :=
  let ⟨H⟩ := h; ⟨⟨⟨fun st => f (H st), hf.comp H.continuous⟩, fun t => congr_arg f (H.map_zero_left t),
    fun t => congr_arg f (H.map_one_left t)⟩, fun s _ ht => by
      rcases ht with rfl | rfl <;> [exact congr_arg f (H.prop' s 0 (Or.inl rfl));
        exact congr_arg f (H.prop' s 1 (Or.inr rfl))]⟩
lemma d_aP {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) {x y z : X} (p : Path x y) (q : Path y z) : (p.trans q).map hf = (p.map hf).trans (q.map hf) :=
  Path.ext <| funext fun _ => by simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]; split_ifs <;> rfl
lemma d_af {X : Type*} [TopologicalSpace X] {x y z : X} {p : Path x y} {b : Path y z} {a : Path x z} (h : (p.trans b).Homotopic a) : p.Homotopic (a.trans b.symm) :=
  Path.Homotopic.Quotient.eq.mp <| by
    change d_b p = (d_b a).trans (d_b b).symm; rw [show d_b a = (d_b p).trans (d_b b) from (Quotient.sound h).symm]; change _ = ((d_b p).trans (d_b b)).trans (d_b b).symm; simp [Path.Homotopic.Quotient.trans_assoc]
lemma d_5 {X : Type*} [TopologicalSpace X] {x y z : X} (p : s4_Q x y) (q : s4_Q y z) : (p.trans q).symm = q.symm.trans p.symm := by obtain ⟨p⟩ := p; obtain ⟨q⟩ := q; exact congr_arg d_b (p.trans_symm q)
lemma d_aj {X : Type*} [TopologicalSpace X] {x y z : X} (a : Path x y) (b : Path y z) (c : Path z z) : (a.trans ((b.trans (c.trans b.symm)).trans a.symm)).Homotopic ((a.trans b).trans (c.trans (a.trans b).symm)) :=
  Path.Homotopic.Quotient.eq.mp <| by
    change (d_b a).trans (((d_b b).trans ((d_b c).trans (d_b b).symm)).trans (d_b a).symm) =
      ((d_b a).trans (d_b b)).trans ((d_b c).trans ((d_b a).trans (d_b b)).symm)
    simp [d_5, Path.Homotopic.Quotient.trans_assoc]
lemma d_B (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := norm_sub_le_norm_sub_add_norm_sub a b c
noncomputable abbrev d_a (t : ℝ) (u v : ℂ) : ℂ := ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * v
lemma d_6 (t : ℝ) (u v w : ℂ) : d_a t u v - w = d_a t (u - w) (v - w) := by dsimp [d_a]; push_cast; ring
lemma d_Q (t : I) (u v : ℂ) : ‖d_a t.1 u v‖ ≤ (1 - t.1) * ‖u‖ + t.1 * ‖v‖ :=
  (norm_add_le ..).trans <| by rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2), Real.norm_of_nonneg t.2.1]
lemma d_ac (t : I) {x y a b : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b) : a ≤ (1 - t.1) * x + t.1 * y ∧ (1 - t.1) * x + t.1 * y ≤ b :=
  ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
lemma d_ag (t : I) {x y c : ℝ} (hx : c < x) (hy : c < y) : c < (1 - t.1) * x + t.1 * y := by linarith [lt_min hx hy, (d_ac t ⟨min_le_left x y, le_max_left x y⟩ ⟨min_le_right x y, le_max_right x y⟩).1]
lemma d_X (t : I) {x y c : ℝ} (hx : x < c) (hy : y < c) : (1 - t.1) * x + t.1 * y < c := by linarith [d_ag t (neg_lt_neg hx) (neg_lt_neg hy)]
lemma d_aC (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ ≤ |x| + |y| := by rw [show (⟨x, y⟩ : ℂ) = x + y * d_e from Complex.ext (by simp) (by simp)]; exact (norm_add_le ..).trans (by simp)
lemma d_ah {Y : Type*} [TopologicalSpace Y] {a b : Y → ℝ} (ha : Continuous a) (hb : Continuous b) : Continuous fun y => (⟨a y, b y⟩ : ℂ) := by
  rw [show (fun y => (⟨a y, b y⟩ : ℂ)) = fun y => a y + b y * d_e from funext fun _ =>
    Complex.ext (by simp) (by simp)]; fun_prop
lemma d_ak {X : Type*} [PseudoMetricSpace X] (f : C(I, X)) {ep : ℝ} (hep : 0 < ep) : ∃ N : ℕ, 2 ≤ N ∧ ∀ s t : I, |s.1 - t.1| ≤ 1 / N → dist (f s) (f t) < ep := by
  obtain ⟨d, hd, h⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.2) ep hep; obtain ⟨n, hn⟩ := exists_nat_gt (1 / d); refine ⟨n + 2, by omega, fun s t hst => h (hst.trans_lt ?_)⟩
  exact (div_lt_comm₀ (by exact_mod_cast Nat.succ_pos (n + 1)) hd).mpr (hn.trans (by push_cast; linarith))
noncomputable def d_m (a b : ℂ × ℂ) : ℂ × ℂ := (a.1 + a.2 * b.1, a.2 * b.2)
noncomputable def d_D (a : ℂ × ℂ) : ℂ × ℂ := (-a.2 * a.1, a.2)
def d_1 (B : ℂ) (a : ℂ × ℂ) : Prop := 2 * a.1 = B * (1 - a.2) ∧ a.2 ^ 2 = 1
lemma d_aD {B : ℂ} {a b : ℂ × ℂ} (ha : d_1 B a) (hb : d_1 B b) : d_1 B (d_m a b) :=
  ⟨by dsimp [d_m]; linear_combination ha.1 + a.2 * hb.1,
   by dsimp [d_m]; linear_combination a.2 ^ 2 * hb.2 + ha.2⟩
lemma d_aE {B : ℂ} {a : ℂ × ℂ} (ha : d_1 B a) : d_1 B (d_D a) := ⟨by dsimp [d_D]; linear_combination -a.2 * ha.1 + B * ha.2, ha.2⟩
noncomputable def d_h (s : ℝ) : ℂ := exp (2 * Real.pi * d_e * s)
lemma d_2 : Continuous d_h := by unfold d_h; fun_prop
lemma d_z : d_h 0 = 1 := by simp [d_h]
lemma d_R : d_h 1 = 1 := by simp [d_h, Complex.exp_two_pi_mul_I]
lemma d_aQ (s t : ℝ) : d_h (s + t) = d_h s * d_h t := by simp [d_h, mul_add, Complex.exp_add]
lemma d_a7 (s : ℝ) : d_h (-s) = (d_h s)⁻¹ := by simp [d_h, Complex.exp_neg]
lemma d_q (s : ℝ) : ‖d_h s‖ = 1 := by
  rw [d_h, show 2 * ↑Real.pi * d_e * (s : ℂ) = ↑(2 * Real.pi * s) * d_e by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
noncomputable def d_i (f : C(I, ℂ)) (hf : ∀ t, f t ≠ 0) : C(I, ℂ) :=
  Complex.isCoveringMap_exp.liftPath ⟨fun t => ⟨f t / f 0, div_ne_zero (hf t) (hf 0)⟩, by fun_prop⟩
    0 (Subtype.ext (by simp [hf 0]))
lemma d_C (f : C(I, ℂ)) (hf) : d_i f hf 0 = 0 := Complex.isCoveringMap_exp.liftPath_zero ..
lemma d_o (f : C(I, ℂ)) (hf) (t : I) : exp (d_i f hf t) = f t / f 0 := congr_arg Subtype.val (congr_fun (Complex.isCoveringMap_exp.liftPath_lifts ..) t)
lemma d_u (f : C(I, ℂ)) (hf) (g : C(I, ℂ)) (h0 : g 0 = 0) (he : ∀ t, exp (g t) = f t / f 0) : g = d_i f hf := (Complex.isCoveringMap_exp.eq_liftPath_iff' _).mpr ⟨funext fun t => Subtype.ext (he t), h0⟩
lemma d_aV {a b c : ℂ} (p : Path a b) (q : Path b c) (hp : ∀ t, p t ≠ 0) (hq : ∀ t, q t ≠ 0) (htr : ∀ t, (p.trans q) t ≠ 0) (t : I) : d_i (p.trans q).toContinuousMap htr t = if h : t.1 ≤ 1 / 2 then d_i p.toContinuousMap hp ⟨2 * t.1, by linarith [t.2.1], by linarith⟩ else d_i p.toContinuousMap hp 1 + d_i q.toContinuousMap hq ⟨2 * t.1 - 1, by linarith, by linarith [t.2.2]⟩ := by
  let gp := d_i p.toContinuousMap hp; let gq := d_i q.toContinuousMap hq
  let r := (⟨gp, d_C .., rfl⟩ : Path 0 (gp 1)).trans ⟨⟨fun s => gp 1 + gq s, by fun_prop⟩, by simp [gq, d_C], rfl⟩
  rw [← d_u _ htr r.toContinuousMap (by simp [r]) fun u => by
    change exp (r u) = (p.trans q) u / (p.trans q) 0; simp only [r, Path.trans_apply, Path.source]; split_ifs
    · exact (d_o p.toContinuousMap hp _).trans (by change p _ / p 0 = _; rw [p.source])
    · change exp (gp 1 + gq _) = q _ / a; rw [Complex.exp_add, d_o, d_o]; change p 1 / p 0 * (q _ / q 0) = _; rw [p.target, p.source, q.source]; exact div_mul_div_cancel₀' (p.target ▸ hp 1) ..]; change r t = _; rw [Path.trans_apply]; rfl
lemma d_al {a b c : ℂ} (p : Path a b) (q : Path b c) (hp hq htr) : d_i (p.trans q).toContinuousMap htr 1 = d_i p.toContinuousMap hp 1 + d_i q.toContinuousMap hq 1 := by rw [d_aV p q hp hq htr 1, dif_neg (by norm_num)]; congr 2; ext; norm_num
noncomputable def d_ad (f : C(I, ℂ)) (hf : ∀ t, f t ≠ 0) (hl : f 1 = f 0) : ℤ := (Complex.exp_eq_one_iff.mp (by rw [d_o f hf, hl, div_self (hf 0)])).choose
lemma d_G (f : C(I, ℂ)) (hf hl) : d_i f hf 1 = (d_ad f hf hl : ℂ) * (2 * Real.pi * d_e) := (Complex.exp_eq_one_iff.mp (by rw [d_o f hf, hl, div_self (hf 0)])).choose_spec
lemma d_Y (f : C(I, ℂ)) (hf hl) (n : ℤ) : d_ad f hf hl = n ↔ d_i f hf 1 = (n : ℂ) * (2 * Real.pi * d_e) :=
  ⟨fun h => h ▸ d_G f hf hl, fun h => Int.cast_injective <| mul_right_cancel₀
    (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) ((d_G f hf hl).symm.trans h)⟩
lemma d_bh {T : Type*} [Fintype T] (f : T → C(I, ℂ)) (hf : ∀ i t, f i t ≠ 0) (hl : ∀ i, f i 1 = f i 0) : d_ad ⟨fun t => ∏ i, f i t, by fun_prop⟩ (fun t => prod_ne_zero_iff.mpr fun i _ => hf i t) (show (∏ i, f i 1) = ∏ i, f i 0 by simp [hl]) = ∑ i, d_ad (f i) (hf i) (hl i) := by
  rw [d_Y, ← d_u _ _ (∑ i, d_i (f i) (hf i)) (by simp [d_C])
    fun t => by simp [Complex.exp_sum, ← prod_div_distrib, d_o], ContinuousMap.sum_apply, Int.cast_sum, sum_mul]
  exact sum_congr rfl fun i _ => d_G (f i) (hf i) (hl i)
lemma d_bi {X : Type*} [TopologicalSpace X] {x y : X} (g : C(X, ℂ)) (p : Path x y) (c : Path y y) (hp : ∀ t, g (p t) ≠ 0) (hc : ∀ t, g (c t) ≠ 0) (hl) : d_ad ((p.trans (c.trans p.symm)).map g.2).toContinuousMap hl (by simp) = d_ad (c.map g.2).toContinuousMap hc (by simp) := by
  let pg := p.map g.2; let cg := c.map g.2; have hs0 : ∀ t, pg.symm t ≠ 0 := fun t => hp (symm t)
  have hcp : ∀ t, (cg.trans pg.symm) t ≠ 0 := fun t => by rw [Path.trans_apply]; split_ifs <;> [exact hc _; exact hp _]
  have htr : ∀ t, (pg.trans (cg.trans pg.symm)) t ≠ 0 := fun t => by
    rw [Path.trans_apply]; split_ifs <;> [exact hp _; exact hcp _]
  have hsy := d_u pg.symm.toContinuousMap hs0
    ⟨fun t => d_i pg.toContinuousMap hp (symm t) - d_i pg.toContinuousMap hp 1, by fun_prop⟩ (by simp) fun t => by
      change exp (d_i _ _ _ - d_i _ _ _) = _; rw [Complex.exp_sub, d_o pg.toContinuousMap hp, d_o pg.toContinuousMap hp]; exact (div_div_div_cancel_right₀ (hp 0) ..).trans (by change _ = pg (symm t) / pg.symm 0; simp)
  rw [d_Y, ← d_u _ _ (d_i (pg.trans (cg.trans pg.symm)).toContinuousMap htr) (d_C ..)
    fun t => by rw [d_o]; congr 1 <;> simp [pg, cg, Path.trans_apply], d_al pg _ hp hcp htr, d_al cg _ hc hs0 hcp,
    ← DFunLike.congr_fun hsy 1]; change _ + (_ + (d_i _ _ (symm 1) - _)) = _
  rw [show symm (1 : I) = 0 from Subtype.ext (by simp), d_C pg.toContinuousMap hp, d_G (c.map g.2).toContinuousMap hc (by simp)]; ring
lemma d_aW (f : C(I, ℂ)) (hf : ∀ t, ‖f t - 1‖ < 1) (hl : f 1 = f 0) : d_i f (fun t h => by simpa [h] using hf t) 1 = 0 := by
  have h0 : ∀ t, f t ≠ 0 := fun t h => by simpa [h] using hf t
  rw [← d_u f h0 ⟨fun t => log (f t) - log (f 0), (f.2.clog fun t => Complex.mem_slitPlane_iff.mpr <| Or.inl <| by
    have := (neg_le_abs (f t - 1).re).trans (Complex.abs_re_le_norm (f t - 1)); simp at this; change 0 < (f t).re; linarith [hf t]).sub continuous_const⟩ (by simp)
    fun t => by simp [Complex.exp_sub, Complex.exp_log (h0 t), Complex.exp_log (h0 0)]]; simp [hl]
lemma d_bj (c u : ℂ) (hu : u ≠ 0) (hc : ‖c‖ ≠ ‖u‖) : d_ad ⟨fun t => c + u * d_h t.1, by have := d_2; fun_prop⟩
      (fun t h => hc (by rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_mul, d_q, mul_one]))
      (by simp [d_z, d_R]) = if ‖c‖ < ‖u‖ then 1 else 0 := by
  rw [d_Y]; split_ifs with h
  · let g : C(I, ℂ) := ⟨fun t => 1 + c / u * d_h (-t.1), by have := d_2; fun_prop⟩
    have hg : ∀ t, ‖g t - 1‖ < 1 := fun t => by simpa [g, d_q] using (div_lt_one (norm_pos_iff.mpr hu)).mpr h
    have hm : ∀ s : I, u * d_h s.1 * g s = c + u * d_h s.1 := fun s => by
      have he : d_h s.1 ≠ 0 := Complex.exp_ne_zero _; simp only [g, ContinuousMap.coe_mk, d_a7]; rw [mul_add, mul_one, show u * d_h s.1 * (c / u * (d_h s.1)⁻¹) = u * (c / u) * (d_h s.1 * (d_h s.1)⁻¹) by ring, mul_inv_cancel₀ he, mul_one, mul_div_cancel₀ _ hu, add_comm]
    rw [← d_u _ _ (⟨fun t => 2 * Real.pi * d_e * t.1, by fun_prop⟩ + d_i g fun t e => by simpa [e] using hg t)
      (by change _ * ((0 : I).1 : ℂ) + _ = 0; simp [d_C]) fun t => by
        simp only [ContinuousMap.add_apply, ContinuousMap.coe_mk, Complex.exp_add, d_o]; change d_h t.1 * (g t / g 0) = (c + u * d_h t.1) / (c + u * d_h (0 : I).1); rw [← hm t, ← hm 0, show d_h (0 : I).1 = 1 from d_z, mul_one, mul_assoc, mul_div_mul_left _ _ hu, mul_div_assoc]]
    simp [d_aW g hg (by simp [g, d_a7, d_z, d_R])]
  · have hgt : ‖u‖ < ‖c‖ := lt_of_le_of_ne (not_lt.mp h) hc.symm; have hc0 : c ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hu).trans hgt)
    let g : C(I, ℂ) := ⟨fun t => 1 + u / c * d_h t.1, by have := d_2; fun_prop⟩
    have hg : ∀ t, ‖g t - 1‖ < 1 := fun t => by simpa [g, d_q] using (div_lt_one (norm_pos_iff.mpr hc0)).mpr hgt
    rw [← d_u _ _ (d_i g fun t e => by simpa [e] using hg t) (d_C ..)
      fun t => by
      have h1 : ∀ s : I, c * g s = c + u * d_h s.1 := fun s => by
        simp only [g, ContinuousMap.coe_mk]; rw [mul_add, mul_one, show c * (u / c * d_h s.1) = u / c * c * d_h s.1 by ring, div_mul_cancel₀ _ hc0]
      rw [d_o]; exact (mul_div_mul_left (g t) (g 0) hc0).symm.trans (by rw [h1, h1]; rfl)]
    simp [d_aW g hg (by simp [g, d_z, d_R])]
noncomputable def d_d {m : ℕ} (al bt : Fin m → ℂ) (q : ℂ × ℂ) : ℂ := ∏ j, (q.2 - al j * q.1 - bt j)
lemma d_aF {m : ℕ} (al bt : Fin m → ℂ) : Continuous (d_d al bt) := by unfold d_d; fun_prop
def d_W {m : ℕ} (al bt : Fin m → ℂ) : Set (ℂ × ℂ) := {q | d_d al bt q ≠ 0}
lemma d_3 {m : ℕ} {al bt : Fin m → ℂ} {q : ℂ × ℂ} : q ∈ d_W al bt ↔ ∀ j, q.2 ≠ al j * q.1 + bt j := by simp [d_W, d_d, prod_ne_zero_iff, sub_sub, sub_ne_zero]
lemma d_aG {m : ℕ} {al bt : Fin m → ℂ} {K : ℝ} (_ : 0 ≤ K) {u v : ℂ} (hu : ‖u‖ ≤ K) (hv : ∑ j, (‖al j‖ * K + ‖bt j‖) < ‖v‖) : (u, v) ∈ d_W al bt := d_3.mpr fun j e => by
  have h1 : ‖al j * u + bt j‖ ≤ ‖al j‖ * K + ‖bt j‖ := (norm_add_le ..).trans (add_le_add (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)) le_rfl)
  rw [show v = al j * u + bt j from e] at hv; linarith [ single_le_sum (f := fun k => ‖al k‖ * K + ‖bt k‖) (fun k _ => add_nonneg (mul_nonneg (norm_nonneg _) ((norm_nonneg u).trans hu)) (norm_nonneg _)) (mem_univ j)]
lemma d_ae {m : ℕ} (al bt : Fin m → ℂ) (x : Fin 3 → ℂ) (hx : x 2 ≠ 0) : ∏ i, (d_c al bt i ⬝ᵥ x) = x 2 ^ (m + 1) * d_d al bt (x 0 / x 2, x 1 / x 2) := by
  rw [Fin.prod_univ_succ, show d_c al bt 0 ⬝ᵥ x = x 2 by simp [d_c, dotProduct, z_f3]]
  simp_rw [show ∀ j : Fin m, d_c al bt j.succ ⬝ᵥ x = x 2 * (x 1 / x 2 - al j * (x 0 / x 2) - bt j) from
    fun j => by simp [d_c, dotProduct, z_f3]; rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx, mul_left_comm, mul_div_cancel₀ _ hx]; ring,
    prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, d_d, pow_succ', mul_assoc]
lemma d_au {m : ℕ} {al bt : Fin m → ℂ} (x : milnorFiber (d_c al bt)) : x.1 2 ≠ 0 := by
  have hx : ∏ i, (d_c al bt i ⬝ᵥ x.1) = 1 := x.2; rw [Fin.prod_univ_succ, show d_c al bt 0 ⬝ᵥ x.1 = x.1 2 by simp [d_c, dotProduct, z_f3]] at hx
  exact left_ne_zero_of_mul (hx.symm ▸ one_ne_zero)
noncomputable def d_7 {m : ℕ} (al bt : Fin m → ℂ) : C(milnorFiber (d_c al bt), d_W al bt) :=
  ⟨fun x => ⟨(x.1 0 / x.1 2, x.1 1 / x.1 2),
    right_ne_zero_of_mul ((d_ae al bt x.1 (d_au x)).symm.trans x.2 ▸ one_ne_zero)⟩,
   have c : ∀ k, Continuous fun x : milnorFiber (d_c al bt) => x.1 k :=
     fun k => (continuous_apply k).comp continuous_subtype_val
   (((c 0).div (c 2) d_au).prodMk ((c 1).div (c 2) d_au)).subtype_mk _⟩
noncomputable def d_r {m : ℕ} {al bt : Fin m → ℂ} (q : d_W al bt) (z : ℂ) (hz : z ^ (m + 1) * d_d al bt q.1 = 1) : milnorFiber (d_c al bt) :=
  ⟨![z * q.1.1, z * q.1.2, z], by
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    change ∏ i, _ = 1; rw [d_ae al bt _ hz0]; simpa [mul_div_cancel_left₀ _ hz0] using hz⟩
lemma d_aH {Y : Type*} [TopologicalSpace Y] {m : ℕ} {al bt : Fin m → ℂ} (q : Y → d_W al bt) (hq : Continuous q) (z : Y → ℂ) (hz : Continuous z) (hm : ∀ y, z y ^ (m + 1) * d_d al bt (q y).1 = 1) : Continuous fun y => d_r (q y) (z y) (hm y) :=
  (continuous_pi fun k => by fin_cases k <;> dsimp [d_r] <;> fun_prop).subtype_mk _
noncomputable def d_v {d : ℕ} (hd : d ≠ 0) (a : Fin d → (Fin 3 → ℂ)) (n : ℤ) : C(milnorFiber a, milnorFiber a) :=
  ⟨fun x => ⟨zeta d ^ n • x.1, by
    have h1 : (zeta d ^ n) ^ d = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast,
        show zeta d = exp (2 * ↑Real.pi * d_e / d) from rfl, (Complex.isPrimitiveRoot_exp d hd).pow_eq_one, one_zpow]
    change ∏ i, (a i ⬝ᵥ _) = 1; simp [dotProduct_smul, prod_mul_distrib, prod_const, show ∏ i, a i ⬝ᵥ x.1 = 1 from x.2, h1]⟩,
   ((continuous_const (y := zeta d ^ n)).smul continuous_subtype_val).subtype_mk _⟩
lemma d_ai {d : ℕ} (hd : d ≠ 0) (a : Fin d → (Fin 3 → ℂ)) (u v : ℤ) (x) : d_v hd a u (d_v hd a v x) = d_v hd a (u + v) x := Subtype.ext (by simp [d_v, smul_smul, ← zpow_add₀ (show zeta d ≠ 0 from Complex.exp_ne_zero _)])
lemma d_aX {d : ℕ} (hd : d ≠ 0) (a : Fin d → (Fin 3 → ℂ)) (k : ℤ) (x) : d_v hd a (d * k) x = x := Subtype.ext (by simp [d_v, zeta, zpow_mul, (Complex.isPrimitiveRoot_exp d hd).pow_eq_one])
lemma d_aI {S : Set ℂ} (hS : S.Finite) (A : Finset ℂ) (hA : ∀ a ∈ A, a ∉ S) (b : ℂ) {r : ℝ} (hr : 0 < r) : ∃ z, ‖z - b‖ < r ∧ ∀ a ∈ A, ∀ t : I, d_a t.1 a z ∉ S := by
  obtain ⟨x, hx, hxr⟩ := ((Set.Ioo_infinite (half_pos hr)).sdiff (A.finite_toSet.image fun a => a.re - b.re)).nonempty
  let f : ℂ → ℂ → ℝ := fun a w => (w.im - a.im) * (b.re + x - a.re) / (w.re - a.re) + a.im - b.im
  obtain ⟨y, hy, hyi⟩ := ((Set.Ioo_infinite (half_pos hr)).sdiff
    (A.finite_toSet.biUnion fun a _ => hS.image (f a))).nonempty
  refine ⟨⟨b.re + x, b.im + y⟩, ?_, fun a ha t ht => ?_⟩
  · rw [show (⟨b.re + x, b.im + y⟩ : ℂ) - b = ⟨x, y⟩ from Complex.ext (by simp) (by simp)]; linarith [d_aC x y, abs_of_pos hx.1, abs_of_pos hy.1, hx.2, hy.2]
  · have ht0 : t.1 ≠ 0 := fun h => hA a ha (by simpa [d_a, h] using ht)
    have hdx : b.re + x - a.re ≠ 0 := fun h => hxr ⟨a, ha, by linarith⟩
    refine hyi (Set.mem_biUnion ha ⟨_, ht, ?_⟩); dsimp only [f]; rw [show (d_a t.1 a ⟨b.re + x, b.im + y⟩).re - a.re = t.1 * (b.re + x - a.re) by simp [d_a]; ring,
      show (d_a t.1 a ⟨b.re + x, b.im + y⟩).im - a.im = t.1 * (b.im + y - a.im) by simp [d_a]; ring,
      mul_div_mul_right _ _ hdx, mul_div_cancel_left₀ _ ht0]; ring
lemma d_bx {m : ℕ} (al bt : Fin m → ℂ) (q1 q2 : d_W al bt) : Joined q1 q2 := by
  let K := max ‖q1.1.1‖ ‖q2.1.1‖; let M : ℝ := 1 + ∑ j, (‖al j‖ * K + ‖bt j‖); have hK : 0 ≤ K := (norm_nonneg _).trans (le_max_left ..); have hS : 0 ≤ ∑ j, (‖al j‖ * K + ‖bt j‖) := sum_nonneg fun _ _ => add_nonneg (mul_nonneg (norm_nonneg _) hK) (norm_nonneg _)
  have hM : ∀ u : ℂ, ‖u‖ ≤ K → (u, (M : ℂ)) ∈ d_W al bt :=
    fun u hu => d_aG hK hu (by simp [abs_of_pos (by linarith : 0 < M)]; linarith)
  have hf : ∀ (q : d_W al bt) (hq : ‖q.1.1‖ ≤ K), Joined q ⟨(q.1.1, M), hM _ hq⟩ := fun q hq => by
    let S := Set.range fun j => al j * q.1.1 + bt j
    have hn : ∀ v, (q.1.1, v) ∈ d_W al bt ↔ v ∉ S := fun v => d_3.trans ⟨fun h ⟨j, e⟩ => h j e.symm, fun h j e => h ⟨j, e.symm⟩⟩
    obtain ⟨z, -, hz⟩ := d_aI (Set.finite_range _) {q.1.2, (M : ℂ)}
      (fun a ha => by rcases mem_insert.mp ha with rfl | ha; exact (hn _).mp q.2; simp at ha; exact ha ▸ (hn _).mp (hM _ hq)) 0 one_pos
    have mk : ∀ {a} (ha : a ∈ ({q.1.2, (M : ℂ)} : Finset ℂ)), Joined (⟨(q.1.1, a), (hn a).mpr fun h =>
        hz a ha 0 (by simp [d_a]; exact h)⟩ : d_W al bt) ⟨(q.1.1, z), (hn z).mpr fun h => hz a ha 1 (by simp [d_a]; exact h)⟩ :=
      fun ha => ⟨⟨⟨fun t => ⟨(q.1.1, d_a t.1 _ z), (hn _).mpr (hz _ ha t)⟩, by fun_prop⟩,
        Subtype.ext (by simp [d_a]), Subtype.ext (by simp [d_a])⟩⟩
    exact (mk (by simp)).trans (mk (by simp)).symm
  exact ((hf q1 (le_max_left ..)).trans ⟨⟨⟨fun t => ⟨(d_a t.1 q1.1.1 q2.1.1, M), hM _
    ((d_Q t ..).trans (d_ac t ⟨norm_nonneg _, le_max_left ..⟩ ⟨norm_nonneg _, le_max_right ..⟩).2)⟩,
    by fun_prop⟩, Subtype.ext (by simp [d_a]), Subtype.ext (by simp [d_a])⟩⟩).trans (hf q2 (le_max_right ..)).symm
lemma d_aJ {d : ℕ} (hd : d ≠ 0) {z f0 w th : ℂ} (hz : z ^ d * f0 = 1) (hw : exp th = w / f0) (hf0 : f0 ≠ 0) : (z * exp (-th / (d : ℕ))) ^ d * w = 1 := by
  rw [mul_pow, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd),
    show w = f0 * exp th by rw [hw, mul_div_cancel₀ _ hf0], Complex.exp_neg,
    show z ^ d * (exp th)⁻¹ * (f0 * exp th) = z ^ d * f0 * ((exp th)⁻¹ * exp th) by ring,
    hz, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
noncomputable def d_w {m : ℕ} {al bt : Fin m → ℂ} {q1 q2 : d_W al bt} (g : Path q1 q2) : C(I, ℂ) :=
  ⟨fun t => d_d al bt (g t).1, (d_aF al bt).comp (continuous_subtype_val.comp g.continuous)⟩
noncomputable abbrev d_k {m : ℕ} {al bt : Fin m → ℂ} {q1 q2 : d_W al bt} (g : Path q1 q2) :=
  d_i (d_w g) fun t => (g t).2
noncomputable def d_f {m : ℕ} {al bt : Fin m → ℂ} {q0 : d_W al bt} (g : Path q0 q0) : ℤ :=
  d_ad (d_w g) (fun t => (g t).2) (by simp [d_w])
lemma d_aY {d : ℕ} (n : ℤ) : exp (-((n : ℂ) * (2 * Real.pi * d_e)) / (d : ℕ)) = zeta d ^ (-n) := by rw [zeta, ← Complex.exp_int_mul]; congr 1; push_cast; ring
noncomputable def d_S {m : ℕ} {al bt : Fin m → ℂ} {q0 : d_W al bt} (z0 : ℂ) (hz0 : z0 ^ (m + 1) * d_d al bt q0.1 = 1) (g : Path q0 q0) : Path (d_r q0 z0 hz0) (d_v m.succ_ne_zero (d_c al bt) (-d_f g) (d_r q0 z0 hz0)) :=
  have hm : ∀ t, (z0 * exp (-d_k g t / (m + 1 : ℕ))) ^ (m + 1) * d_d al bt (g t).1 = 1 := fun t =>
    d_aJ m.succ_ne_zero (by simpa [d_w] using hz0) (d_o ..) (by change d_d al bt (g 0).1 ≠ 0; rw [g.source]; exact q0.2)
  ⟨⟨fun t => d_r (g t) _ (hm t), d_aH g g.continuous _ (by fun_prop) hm⟩,
    Subtype.ext (by dsimp only [d_r]; rw [congr_arg Subtype.val g.source, show d_k g 0 = 0 from d_C ..]; simp),
    Subtype.ext <| by
      dsimp only [d_r, d_v]; rw [show d_k g 1 = (d_f g : ℂ) * _ from d_G .., d_aY, congr_arg Subtype.val g.target]; ext k; fin_cases k <;> simp [mul_assoc, mul_left_comm, mul_comm]⟩
lemma d_by {m : ℕ} {al bt : Fin m → ℂ} {q0 : d_W al bt} (z0 : ℂ) (hz0 : z0 ^ (m + 1) * d_d al bt q0.1 = 1) (ps : Path (d_r q0 z0 hz0) (d_v m.succ_ne_zero (d_c al bt) 1 (d_r q0 z0 hz0))) (x : milnorFiber (d_c al bt)) : Joined (d_r q0 z0 hz0) x := by
  let mz := d_v m.succ_ne_zero (d_c al bt); let x0 := d_r q0 z0 hz0; have hit : ∀ k : ℕ, Joined x0 (mz k x0) := fun k => by
    induction k with
    | zero => exact ⟨(Path.refl x0).cast rfl (Subtype.ext (by simp [mz, d_v]))⟩
    | succ k ih => exact ih.trans ⟨(ps.map (mz k).2).cast rfl (by change mz (k + 1 : ℕ) x0 = mz k (mz 1 x0); rw [d_ai, Nat.cast_succ])⟩
  let g := (d_bx al bt (d_7 al bt x) q0).somePath; have hx2 := d_au x; have hm : ∀ t, (x.1 2 * exp (-d_k g t / (m + 1 : ℕ))) ^ (m + 1) * d_d al bt (g t).1 = 1 := fun t =>
    d_aJ m.succ_ne_zero (by change _ * d_d al bt (g 0).1 = 1; rw [g.source]; exact (d_ae al bt x.1 hx2).symm.trans x.2)
      (d_o ..) (by change d_d al bt (g 0).1 ≠ 0; rw [g.source]; exact (d_7 al bt x).2)
  have hz0' : z0 ≠ 0 := fun h => by simp [h] at hz0
  obtain ⟨k, -, hk⟩ := (Complex.isPrimitiveRoot_exp (m + 1) m.succ_ne_zero).eq_pow_of_pow_eq_one
    (show (x.1 2 * exp (-d_k g 1 / (m + 1 : ℕ)) / z0) ^ (m + 1) = 1 by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hz0')]; have h1 := hm 1; rw [g.target] at h1; exact mul_right_cancel₀ q0.2 (h1.trans hz0.symm))
  exact (hit k).trans ⟨(⟨⟨fun t => d_r (g t) _ (hm t), d_aH g g.continuous _ (by fun_prop) hm⟩,
    Subtype.ext (by dsimp only [d_r]; rw [congr_arg Subtype.val g.source, show d_k g 0 = 0 from d_C ..]
                    ext l; fin_cases l <;> simp [d_7, mul_div_cancel₀ _ hx2]),
    Subtype.ext (by dsimp only [d_r, mz, d_v, x0]; rw [congr_arg Subtype.val g.target, (div_eq_iff hz0').mp hk.symm]
                    ext l; fin_cases l <;> simp [zeta, mul_assoc])⟩ : Path x (mz k x0)).symm⟩
lemma d_bk {m : ℕ} {al bt : Fin m → ℂ} {q0 : d_W al bt} (z0 : ℂ) (hz0 : z0 ^ (m + 1) * d_d al bt q0.1 = 1) {g1 g2 : Path q0 q0} (hh : g1.Homotopic g2) : ∃ e : d_f g1 = d_f g2, (d_S z0 hz0 g1).Homotopic ((d_S z0 hz0 g2).cast rfl (by rw [e])) := by
  obtain ⟨H⟩ := hh
  let Hb : C(I × I, {w : ℂ // w ≠ 0}) := ⟨fun ts => ⟨d_d al bt (H (ts.2, ts.1)).1 / d_d al bt q0.1,
    div_ne_zero (H (ts.2, ts.1)).2 q0.2⟩, by have := d_aF al bt; fun_prop⟩
  let Th := Complex.isCoveringMap_exp.liftHomotopy Hb (.const I 0) fun s => Subtype.ext <| by
    change d_d al bt (H (s, 0)).1 / _ = exp 0; rw [Complex.exp_zero, show H (s, 0) = q0 from (H.prop' s 0 (Or.inl rfl)).trans g1.source, div_self q0.2]
  have hTe : ∀ s t, exp (Th (t, s)) = d_d al bt (H (s, t)).1 / d_d al bt q0.1 :=
    fun s t => congr_arg Subtype.val (congr_fun (Complex.isCoveringMap_exp.liftHomotopy_lifts Hb _ _) (t, s))
  have hTz : ∀ s, Th (0, s) = 0 := Complex.isCoveringMap_exp.liftHomotopy_zero Hb (.const I 0) _; clear_value Th; have hTs : ∀ (s : I) (g : Path q0 q0), (∀ t, H (s, t) = g t) → ∀ t, Th (t, s) = d_k g t := fun s g hg =>
    DFunLike.congr_fun <| d_u _ _ ⟨fun u => Th (u, s), by fun_prop⟩ (hTz s)
      fun u => by simpa [d_w, hg u, g.source] using hTe s u
  have hT0 := hTs 0 g1 H.map_zero_left; have hT1 := hTs 1 g2 H.map_one_left; have hTc : ∀ s, Th (1, s) = Th (1, 0) := fun s => sub_eq_zero.mp <| DFunLike.congr_fun
    ((d_u (.const I 1) (fun _ => one_ne_zero) ⟨fun u => Th (1, u) - Th (1, 0), by fun_prop⟩ (sub_self _)
      fun u => by
        have h1 : ∀ v, exp (Th (1, v)) = 1 := fun v => by
          simpa [show H (v, 1) = q0 from (H.prop' v 1 (Or.inr rfl)).trans g1.target, div_self q0.2] using hTe v 1
        simp [Complex.exp_sub, h1]).trans (d_u _ _ 0 rfl fun _ => by simp).symm) s
  refine ⟨(d_Y ..).mpr ((hT0 1).symm.trans ((hTc 1).symm.trans ((hT1 1).trans (d_G ..)))), ?_⟩
  have hm : ∀ st : I × I, (z0 * exp (-Th (st.2, st.1) / (m + 1 : ℕ))) ^ (m + 1) * d_d al bt (H st).1 = 1 :=
    fun st => d_aJ m.succ_ne_zero hz0 (hTe st.1 st.2) q0.2
  have me : ∀ (st : I × I) (g : Path q0 q0) u, H st = g u → Th (st.2, st.1) = d_k g u →
      d_r (H st) _ (hm st) = d_S z0 hz0 g u :=
    fun st g u eq et => @Subtype.ext _ _ (d_r (H st) _ (hm st)) (d_S z0 hz0 g u) (funext fun k => by
      change ![_ * (H st).1.1, _ * (H st).1.2, z0 * exp (-Th (st.2, st.1) / _)] k = ![_, _, _] k; rw [congr_arg Subtype.val eq, et])
  exact ⟨⟨⟨fun st => d_r (H st) _ (hm st), d_aH H H.continuous _ (by fun_prop) hm⟩,
    fun t => me (0, t) g1 t (H.map_zero_left t) (hT0 t), fun t => me (1, t) g2 t (H.map_one_left t) (hT1 t)⟩,
    fun s _ ht => by rcases ht with rfl | rfl
                     · exact me (s, 0) g1 0 (H.prop' s 0 (Or.inl rfl)) (by rw [hTz s, ← hT0 0, hTz 0])
                     · exact me (s, 1) g1 1 (H.prop' s 1 (Or.inr rfl)) (by rw [hTc s, hT0 1])⟩
lemma d_bl {m : ℕ} {al bt : Fin m → ℂ} {q0 : d_W al bt} (z0 : ℂ) (hz0 : z0 ^ (m + 1) * d_d al bt q0.1 = 1) (g1 g2 : Path q0 q0) : ∃ e : d_f (g1.trans g2) = d_f g1 + d_f g2, d_S z0 hz0 (g1.trans g2) = ((d_S z0 hz0 g1).trans (((d_S z0 hz0 g2).map (d_v m.succ_ne_zero (d_c al bt) (-d_f g1)).2).cast rfl (d_ai m.succ_ne_zero _ (-d_f g1) (-d_f g2) _).symm)).cast rfl (by rw [e, neg_add]) := by
  let mp : Path q0 q0 → Path (d_d al bt q0.1) (d_d al bt q0.1) :=
    fun g => ⟨d_w g, by simp [d_w], by simp [d_w]⟩
  have hpt : ∀ t, ((mp g1).trans (mp g2)) t = d_w (g1.trans g2) t :=
    fun _ => by simp only [mp, d_w, ContinuousMap.coe_mk, Path.trans_apply]; split_ifs <;> rfl
  have hp0 : ∀ t, ((mp g1).trans (mp g2)) t ≠ 0 := fun t => (hpt t).symm ▸ ((g1.trans g2) t).2
  have h12 : d_k (g1.trans g2) = d_i ((mp g1).trans (mp g2)).toContinuousMap hp0 :=
    (d_u _ _ _ (d_C ..) fun t => by rw [d_o, ← hpt t, ← hpt 0]; rfl).symm
  refine ⟨(d_Y ..).mpr (by
      rw [show d_i _ _ 1 = _ from DFunLike.congr_fun h12 1, d_al (mp g1) (mp g2) (fun t => (g1 t).2) (fun t => (g2 t).2) hp0,
        d_G (d_w g1) (fun t => (g1 t).2) (by simp [d_w]), d_G (d_w g2) (fun t => (g2 t).2) (by simp [d_w])]
      change (d_f g1 : ℂ) * _ + (d_f g2 : ℂ) * _ = _; push_cast; ring),
    Path.ext <| funext fun t => ?_⟩
  rw [Path.cast_coe, Path.trans_apply]; have ht := (DFunLike.congr_fun h12 t).trans (d_aV (mp g1) (mp g2) (fun u => (g1 u).2) (fun u => (g2 u).2) hp0 t)
  split_ifs with h
  · rw [dif_pos h] at ht; exact @Subtype.ext _ _ (d_S z0 hz0 (g1.trans g2) t) (d_S z0 hz0 g1 _) (funext fun k => by
      have eq := congr_arg Subtype.val (show (g1.trans g2) t = _ by rw [Path.trans_apply, dif_pos h])
      have ez : exp (-d_k (g1.trans g2) t / (m + 1 : ℕ)) = exp (-d_k g1 ⟨2 * t.1, by linarith [t.2.1], by linarith⟩ / (m + 1 : ℕ)) := by rw [ht]
      change ![_, _, _] k = ![_, _, _] k; rw [eq, ez])
  · rw [dif_neg h] at ht; let s2 : I := ⟨2 * t.1 - 1, by linarith, by linarith [t.2.2]⟩
    have he : exp (-d_k (g1.trans g2) t / (m + 1 : ℕ)) =
        zeta (m + 1) ^ (-d_f g1) * exp (-d_k g2 s2 / (m + 1 : ℕ)) := by
      rw [ht, ← d_aY (d_f g1), ← show d_i (mp g1).toContinuousMap _ 1 = (d_f g1 : ℂ) * _ from d_G (d_w g1) _ (by simp [d_w]), ← Complex.exp_add]; exact congr_arg exp (by change _ = -d_k g1 1 / _ + -d_k g2 s2 / _; ring)
    refine @Subtype.ext _ _ (d_S z0 hz0 (g1.trans g2) t)
      (d_v m.succ_ne_zero _ (-d_f g1) (d_S z0 hz0 g2 s2)) (funext fun k => ?_)
    have eq : ((g1.trans g2) t).1 = (g2 s2).1 := congr_arg Subtype.val (by rw [Path.trans_apply, dif_neg h]); change ![_, _, _] k = zeta (m + 1) ^ (-d_f g1) * ![_, _, _] k; rw [eq, show exp (-d_i _ _ t / _) = _ from he]; fin_cases k <;> dsimp <;> [ring; ring; ring]
noncomputable def d_H {X : Type} [TopologicalSpace X] {mz : ℤ → C(X, X)} (zcm : ∀ u v x, mz u (mz v x) = mz v (mz u x)) {x0 : X} (ps : Path x0 (mz 1 x0)) {n : ℤ} (L : Path x0 (mz n x0)) : Path x0 x0 := L.trans (((ps.map (mz n).2).cast rfl (zcm 1 n x0)).trans ((L.symm.map (mz 1).2).trans ps.symm))
lemma d_aZ {X : Type} [TopologicalSpace X] {mz : ℤ → C(X, X)} (zcm : ∀ u v x, mz u (mz v x) = mz v (mz u x)) {x0 : X} (ps : Path x0 (mz 1 x0)) {n : ℤ} (L : Path x0 (mz n x0)) (g : Path x0 x0) (hL : ∀ t, L t = g t) (hn : ∀ y, mz n y = y) : d_H zcm ps L = g.trans (ps.trans ((g.symm.map (mz 1).2).trans ps.symm)) :=
  Path.ext <| funext fun t => by
    dsimp [d_H]; simp only [Path.trans_apply]; split_ifs
    exacts [hL _, hn _, congr_arg (mz 1) (hL _), rfl]
lemma d_bm {X : Type} [TopologicalSpace X] {mz : ℤ → C(X, X)} (ha : ∀ u v x, mz u (mz v x) = mz (u + v) x) (zcm : ∀ u v x, mz u (mz v x) = mz v (mz u x)) {x0 : X} (ps : Path x0 (mz 1 x0)) {n1 n2 : ℤ} (L1 : Path x0 (mz n1 x0)) (L2 : Path x0 (mz n2 x0)) : (d_H zcm ps (L1.trans ((L2.map (mz n1).2).cast rfl (ha n1 n2 x0).symm))).Homotopic (((L1.trans ((d_H zcm ps L2).map (mz n1).2)).trans L1.symm).trans (d_H zcm ps L1)) := by
  let L2' : Path (mz n1 x0) (mz (n1 + n2) x0) := (L2.map (mz n1).2).cast rfl (ha n1 n2 x0).symm
  let r1 : Path _ _ := (ps.map (mz n1).2).cast rfl (zcm 1 n1 x0)
  let r12 : Path _ _ := (ps.map (mz (n1 + n2)).2).cast rfl (zcm 1 _ x0)
  let s1 := L1.symm.map (mz 1).2; let s2 := L2'.symm.map (mz 1).2; have em : (d_H zcm ps L2).map (mz n1).2 = L2'.trans (r12.trans (s2.trans r1.symm)) :=
    Path.ext <| funext fun _ => by
      change mz n1 (d_H zcm ps L2 _) = _; dsimp [d_H]; simp only [Path.trans_apply]; split_ifs
      exacts [rfl, ha n1 n2 _, zcm n1 1 _, rfl]
  refine Path.Homotopic.Quotient.eq.mp ?_
  change (d_b (L1.trans L2')).trans ((d_b r12).trans ((d_b ((L1.trans L2').symm.map (mz 1).2)).trans (d_b ps).symm)) =
    (((d_b L1).trans (d_b ((d_H zcm ps L2).map (mz n1).2))).trans (d_b L1).symm).trans
      ((d_b L1).trans ((d_b r1).trans ((d_b s1).trans (d_b ps).symm)))
  rw [em, Path.trans_symm, d_aP]; change ((d_b L1).trans (d_b L2')).trans ((d_b r12).trans (((d_b s2).trans (d_b s1)).trans (d_b ps).symm)) =
    (((d_b L1).trans ((d_b L2').trans ((d_b r12).trans ((d_b s2).trans (d_b r1).symm)))).trans (d_b L1).symm).trans
      ((d_b L1).trans ((d_b r1).trans ((d_b s1).trans (d_b ps).symm)))
  simp only [Path.Homotopic.Quotient.trans_assoc]; rw [← Path.Homotopic.Quotient.trans_assoc (d_b L1).symm, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc (d_b r1).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
lemma d_bn {m : ℕ} {al bt : Fin m → ℂ} {q0 : d_W al bt} (z0 : ℂ) (hz0 : z0 ^ (m + 1) * d_d al bt q0.1 = 1) (gF : Path (d_r q0 z0 hz0) (d_r q0 z0 hz0)) : ∃ gU : Path q0 q0, (∃ k : ℤ, d_f gU = -(m + 1 : ℤ) * k) ∧ (∀ t, d_S z0 hz0 gU t = gF t) ∧ ∀ y, d_v m.succ_ne_zero (d_c al bt) (-d_f gU) y = y := by
  let d := m + 1; have hd : d ≠ 0 := m.succ_ne_zero; have hz0' : z0 ≠ 0 := fun h => by simp [h] at hz0
  have hpx : d_7 al bt (d_r q0 z0 hz0) = q0 := Subtype.ext (by simp [d_7, d_r, mul_div_cancel_left₀ _ hz0'])
  let gU : Path q0 q0 := (gF.map (d_7 al bt).2).cast hpx.symm hpx.symm
  let fz : C(I, ℂ) := ⟨fun t => (gF t).1 2, ((continuous_apply 2).comp continuous_subtype_val).comp gF.continuous⟩
  have hfz : ∀ t, fz t ≠ 0 := fun t => d_au (gF t)
  have hf0 : fz 0 = z0 := by change (gF 0).1 2 = z0; rw [gF.source]; rfl
  have hlP : (⟨fun t => -(d : ℂ) * d_i fz hfz t, by fun_prop⟩ : C(I, ℂ)) = d_k gU :=
    d_u _ _ _ (by simp [d_C]) fun t => by
      change exp (-(d : ℂ) * _) = _; rw [show -(d : ℂ) * d_i fz hfz t = (d : ℕ) * -d_i fz hfz t by ring,
        Complex.exp_nat_mul, Complex.exp_neg, d_o, inv_div, div_pow, hf0,
        show d_w gU 0 = d_d al bt q0.1 by simp [d_w], div_eq_div_iff (pow_ne_zero d (hfz t)) q0.2]
      exact (hz0.trans ((d_ae al bt (gF t).1 (hfz t)).symm.trans (gF t).2).symm).trans (mul_comm ..)
  have hwU : d_f gU = -(d : ℤ) * d_ad fz hfz (by simp [fz]) := (d_Y ..).mpr <| by
    rw [← DFunLike.congr_fun hlP 1]; change -(d : ℂ) * d_i fz hfz 1 = _; rw [d_G fz hfz (by simp [fz])]; push_cast; ring
  refine ⟨gU, ⟨_, hwU.trans (by push_cast [d]; rfl)⟩, fun u => Subtype.ext (by
      have hze : z0 * exp (-d_k gU u / (d : ℕ)) = fz u := by rw [← DFunLike.congr_fun hlP u]; change z0 * exp (-(-(d : ℂ) * d_i fz hfz u) / (d : ℂ)) = fz u; rw [neg_mul, neg_neg, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd), d_o, ← hf0, mul_div_cancel₀ _ (hfz 0)]
      let a1 := z0 * exp (-d_k gU u / (m + 1 : ℕ)); ext k; change ![a1 * (gU u).1.1, a1 * (gU u).1.2, a1] k = (gF u).1 k; rw [show (gU u).1 = ((gF u).1 0 / fz u, (gF u).1 1 / fz u) from rfl]; rw [show a1 = fz u from hze]; fin_cases k <;> simp [fz, mul_div_cancel₀ _ (d_au (gF u))]),
    fun y => by rw [hwU, neg_mul, neg_neg]; exact d_aX hd _ _ y⟩
lemma d_aR {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q] {q0 : Q} {x0 : X} (mz : ℤ → C(X, X)) (ha : ∀ u v x, mz u (mz v x) = mz (u + v) x) (h0 : ∀ x, mz 0 x = x) (F : ∀ {x : X}, Path x x → ℂ) (htr : ∀ {x} (a b : Path x x), F (a.trans b) = F a + F b) (hrf : ∀ {x}, F (.refl x) = 0) (hsy : ∀ {x} (g : Path x x), F g.symm = -F g) (hho : ∀ {x} {a b : Path x x}, a.Homotopic b → F a = F b) (hcj : ∀ {x y} (p : Path x y) (g : Path y y), F ((p.trans g).trans p.symm) = F g) (hh : ∀ {x} (g : Path x x), F (g.map (mz 1).2) = -F g) (ps : Path x0 (mz 1 x0)) (wn : Path q0 q0 → ℤ) (lf : ∀ g : Path q0 q0, Path x0 (mz (-wn g) x0)) (lho : ∀ {a b : Path q0 q0}, a.Homotopic b → ∃ e : wn a = wn b, (lf a).Homotopic ((lf b).cast rfl (by rw [e]))) (lw0 : wn (.refl q0) = 0) (ll0 : ∀ t, lf (.refl q0) t = x0) (ltr : ∀ a b : Path q0 q0, ∃ e : wn (a.trans b) = wn a + wn b, lf (a.trans b) = ((lf a).trans (((lf b).map (mz (-wn a)).2).cast rfl (ha _ _ x0).symm)).cast rfl (by rw [e, neg_add])) (gF : Path x0 x0) (hgF : F gF ≠ 0) (gU : Path q0 q0) (heU : Even (wn gU)) (hlU : ∀ t, lf gU t = gF t) (hmU : ∀ y, mz (-wn gU) y = y) : ∃ rh : Path q0 q0 → ℂ × ℂ, (∀ {a b}, a.Homotopic b → rh a = rh b) ∧ rh (.refl q0) = (0, 1) ∧ (∀ a b, rh (a.trans b) = d_m (rh a) (rh b)) ∧ (∀ g, rh g.symm = d_D (rh g)) ∧ (∀ g, (rh g).2 = (-1 : ℂ) ^ wn g) ∧ ∀ B, ¬∀ g, d_1 B (rh g) := by
  have fc : ∀ {a b} (e : b = a) (p : Path a a), F (p.cast e e) = F p := by rintro _ _ rfl _; rfl
  have hst : ∀ (k : ℤ) {x} (g : Path x x), F (g.map (mz (k + 1)).2) = -F (g.map (mz k).2) := fun k {x} g => by
    have he : ∀ y, mz (k + 1) y = mz 1 (mz k y) := fun y => by rw [ha, add_comm]
    rw [show g.map (mz (k + 1)).2 = ((g.map (mz k).2).map (mz 1).2).cast (he x) (he x) from
      Path.ext (funext fun _ => he _), fc, hh]
  have hFZ : ∀ (n : ℤ) {x} (g : Path x x), F (g.map (mz n).2) = (-1 : ℂ) ^ n * F g := fun n => by
    induction n with
    | zero => intro x g; simpa [show g.map (mz 0).2 = g.cast (h0 x) (h0 x) from Path.ext (funext fun _ => h0 _)] using fc (h0 x) g
    | succ k ih => intro x g; rw [hst, ih, zpow_add₀ (by norm_num), zpow_one]; ring
    | pred k ih => intro x g; have h1 := hst (-(k : ℤ) - 1) g; rw [sub_add_cancel, ih] at h1
                   rw [zpow_sub₀ (by norm_num), zpow_one, div_neg, div_one, neg_mul]; exact neg_eq_iff_eq_neg.mp h1.symm
  have zcm : ∀ u v x, mz u (mz v x) = mz v (mz u x) := fun u v x => by rw [ha, ha, add_comm]
  let rh : Path q0 q0 → ℂ × ℂ := fun g => (2⁻¹ * F (d_H zcm ps (lf g)), (-1 : ℂ) ^ wn g)
  have hclh : ∀ {a b : ℤ} (e : a = b) (p : Path x0 (mz a x0)) (q : Path x0 (mz b x0)),
      p.Homotopic (q.cast rfl (congr_arg (mz · x0) e)) → F (d_H zcm ps p) = F (d_H zcm ps q) := by
    rintro _ _ rfl p q hp; exact hho (hp.hcomp ((Path.Homotopic.refl _).hcomp
      ((d_bg (mz 1).2 (Path.Homotopic.Quotient.eq.mp (congr_arg Path.Homotopic.Quotient.symm
        (Quotient.sound hp)))).hcomp (.refl _))))
  have hrho : ∀ {a b}, a.Homotopic b → rh a = rh b := fun hh' =>
    let ⟨e, hl⟩ := lho hh'; Prod.ext (congr_arg (2⁻¹ * ·) (hclh (congr_arg Neg.neg e) _ _ hl)) (congr_arg ((-1 : ℂ) ^ ·) e)
  have hrrf : rh (.refl q0) = (0, 1) := Prod.ext
    (by dsimp [rh]; rw [d_aZ zcm ps _ (.refl x0) ll0 fun y => by rw [lw0, neg_zero]; exact h0 y,
          show (Path.refl x0).symm.map (mz 1).2 = Path.refl (mz 1 x0) from rfl, hho ((Path.Homotopic.refl_trans _).trans
            (((Path.Homotopic.refl ps).hcomp (Path.Homotopic.refl_trans _)).trans (Path.Homotopic.trans_symm ps))),
          hrf, mul_zero]) (by simp [rh, lw0])
  have hrtr : ∀ a b, rh (a.trans b) = d_m (rh a) (rh b) := fun a b => by
    obtain ⟨e, hL⟩ := ltr a b; have hf1 : F (d_H zcm ps (lf (a.trans b))) = F (d_H zcm ps (lf a)) + (-1 : ℂ) ^ wn a * F (d_H zcm ps (lf b)) :=
      ((by rintro _ _ rfl _ _ rfl; rfl : ∀ {u v : ℤ} (ev : u = v) (p : Path x0 (mz u x0)) (q : Path x0 (mz v x0)),
          p = q.cast rfl (congr_arg (mz · x0) ev) → F (d_H zcm ps p) = F (d_H zcm ps q))
        (by rw [e, neg_add]) _ _ hL).trans
        (by rw [hho (d_bm ha zcm ps (lf a) (lf b)), htr, hcj, hFZ, zpow_neg, ← inv_zpow, inv_neg_one, add_comm])
    exact Prod.ext (by dsimp [rh, d_m]; rw [hf1]; ring) (by dsimp [rh, d_m]; rw [e, zpow_add₀ (by norm_num)])
  refine ⟨rh, hrho, hrrf, hrtr, fun g => ?_, fun _ => rfl, fun B hall => hgF ?_⟩
  · have hm : d_m (rh g) (rh g.symm) = (0, 1) := by rw [← hrtr, hrho (Path.Homotopic.trans_symm g), hrrf]
    have hs : (rh g).2 ^ 2 = 1 := by change ((-1 : ℂ) ^ wn g) ^ 2 = 1; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
    obtain ⟨h1, h2⟩ := Prod.mk.inj hm; change (rh g).1 + (rh g).2 * (rh g.symm).1 = 0 at h1; change (rh g).2 * (rh g.symm).2 = 1 at h2; exact Prod.ext (by dsimp [d_D]; linear_combination (rh g).2 * h1 - (rh g.symm).1 * hs)
      (by dsimp [d_D]; linear_combination (rh g).2 * h2 - (rh g.symm).2 * hs)
  · have h1 : (rh gU).1 = F gF := by
      dsimp [rh]; rw [d_aZ zcm ps (lf gU) gF hlU hmU, htr, hho (Path.Homotopic.trans_assoc ps _ ps.symm).symm,
        hcj, show gF.symm.map (mz 1).2 = (gF.map (mz 1).2).symm from rfl, hsy, hh]; ring
    have h2 : (rh gU).2 = 1 := by obtain ⟨k, hk⟩ := heU; dsimp [rh]; rw [hk, ← two_mul, zpow_mul]; norm_num
    have hs := (hall gU).1; rw [h1, h2] at hs; exact (mul_eq_zero.mp (by simpa using hs)).resolve_left two_ne_zero
lemma d_a8 {m : ℕ} (hodd : Odd m) (al bt : Fin m → ℂ) (q0 : d_W al bt) (hmer : ∃ u0 : Path q0 q0, d_f u0 = 1) (hdim : dimH1Neg (d_c al bt) ≠ 0) : ∃ rh : Path q0 q0 → ℂ × ℂ, (∀ {a b}, a.Homotopic b → rh a = rh b) ∧ rh (.refl q0) = (0, 1) ∧ (∀ a b, rh (a.trans b) = d_m (rh a) (rh b)) ∧ (∀ g, rh g.symm = d_D (rh g)) ∧ (∀ g, (rh g).2 = (-1 : ℂ) ^ d_f g) ∧ ∀ B, ¬∀ g, d_1 B (rh g) := by
  let d := m + 1; have hd : d ≠ 0 := m.succ_ne_zero; have hev : Even d := hodd.add_one
  let mz := d_v hd (d_c al bt); have hhi : ∀ (k : ℕ) x, (mz 1)^[k] x = mz k x := fun k => by
    induction k with
    | zero => exact fun _ => Subtype.ext (by simp [mz, d_v])
    | succ k ih => exact fun x => by simp [Function.iterate_succ_apply', ih, mz, d_ai, add_comm]
  obtain ⟨F, htr, hrf, hsy, hho, hcj, hh, hnz⟩ := d_bf hd hev (mz 1)
    (fun x => (hhi d x).trans (by simpa using d_aX hd (d_c al bt) 1 x))
    (by rw [show mz 1 = monodromy (d_c al bt) hd by ext x k; simp [mz, d_v, monodromy, d]]
        by_contra h; push Not at h; exact hdim (d_aw hd _ fun v hv => by_contra fun n => h v n hv))
  let z0 : ℂ := exp (-log (d_d al bt q0.1) / (d : ℕ)); have hz0 : z0 ^ d * d_d al bt q0.1 = 1 := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd), Complex.exp_neg,
      Complex.exp_log q0.2, inv_mul_cancel₀ q0.2]
  obtain ⟨u0, hu0⟩ := hmer
  let ps : Path (d_r q0 z0 hz0) (mz 1 (d_r q0 z0 hz0)) := ((d_S z0 hz0 u0).symm.map (mz 1).2).cast
    (by change _ = mz 1 (mz (-d_f u0) _); rw [hu0, d_ai]; exact Subtype.ext (by simp [d_v])) rfl
  obtain ⟨gF, hgF⟩ := hnz _ (d_by z0 hz0 ps); obtain ⟨gU, ⟨kw, hwU⟩, hlU, hmU⟩ := d_bn z0 hz0 gF; have hl0 : d_k (.refl q0) = 0 := (d_u _ _ 0 rfl fun _ => by simp [d_w, div_self q0.2]).symm
  exact d_aR mz (d_ai hd _) (fun _ => Subtype.ext (by simp [mz, d_v])) F htr hrf hsy hho hcj hh ps
    d_f (d_S z0 hz0) (d_bk z0 hz0) ((d_Y ..).mpr (by simp [hl0]))
    (fun u => Subtype.ext (funext fun k => by have ez : d_i (d_w (.refl q0)) (fun _ => q0.2) u = 0 := DFunLike.congr_fun hl0 u; change ![_, _, _] k = ![_, _, _] k; rw [ez]; simp)) (d_bl z0 hz0) gF hgF gU
    (by obtain ⟨r, hr⟩ := hev; exact ⟨-r * kw, by rw [hwU, show (m + 1 : ℤ) = (d : ℕ) from rfl, hr]; push_cast; ring⟩)
    hlU hmU
lemma d_a0 {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) (c : Path y y) : (p.trans c).Homotopic ((p.trans (c.trans p.symm)).trans p) :=
  Path.Homotopic.Quotient.eq.mp <| by
    change (d_b p).trans (d_b c) = ((d_b p).trans ((d_b c).trans (d_b p).symm)).trans (d_b p)
    simp [Path.Homotopic.Quotient.trans_assoc]
lemma d_bo {X : Type*} [TopologicalSpace X] {x y : X} (g : Path x x) (p q : Path x y) (c : Path y y) (hq : q.Homotopic (g.trans p)) : (q.trans (c.trans q.symm)).Homotopic (g.trans ((p.trans (c.trans p.symm)).trans g.symm)) :=
  Path.Homotopic.Quotient.eq.mp <| by
    change (d_b q).trans ((d_b c).trans (d_b q).symm) =
      (d_b g).trans (((d_b p).trans ((d_b c).trans (d_b p).symm)).trans (d_b g).symm)
    rw [show d_b q = (d_b g).trans (d_b p) from Quotient.sound hq]
    simp [d_5, Path.Homotopic.Quotient.trans_assoc]
lemma d_bp {X : Type*} [TopologicalSpace X] {x y : X} (a b : Path x y) (c : Path y y) : (a.trans (c.trans a.symm)).Homotopic ((a.trans b.symm).trans ((b.trans (c.trans b.symm)).trans (a.trans b.symm).symm)) :=
  Path.Homotopic.Quotient.eq.mp <| by
    change (d_b a).trans ((d_b c).trans (d_b a).symm) =
      ((d_b a).trans (d_b b).symm).trans (((d_b b).trans ((d_b c).trans (d_b b).symm)).trans
        ((d_b a).trans (d_b b).symm).symm)
    rw [d_5, show (d_b b).symm.symm = d_b b from congr_arg d_b b.symm_symm]; simp only [Path.Homotopic.Quotient.trans_assoc]; rw [← Path.Homotopic.Quotient.trans_assoc (d_b b).symm, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc (d_b b).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
lemma d_8 {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K] (f : K → ℝ) (hf : Continuous f) (hp : ∀ x, 0 < f x) : ∃ d > 0, ∀ x, d ≤ f x :=
  by obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
     exact ⟨f x, hp x, fun y => hx (Set.mem_univ y)⟩
lemma d_ao {X : Type*} [TopologicalSpace X] (Q : C(I × I, X)) {x0 x1 x2 : X} (d : Path x0 x2) (l : Path x0 x1) (t : Path x1 x2) (hd : ∀ u, d u = Q (u, u)) (hl : ∀ u, l u = Q (0, u)) (ht : ∀ u, t u = Q (u, 1)) : d.Homotopic (l.trans t) := by
  let a : I × I → I := fun su => ⟨max 0 ((1 + su.1.1) * su.2.1 - su.1.1), le_max_left ..,
    max_le zero_le_one (by nlinarith [su.1.2.1, su.1.2.2, su.2.2.1, su.2.2.2])⟩
  let b : I × I → I := fun su => ⟨min 1 ((1 + su.1.1) * su.2.1),
    le_min zero_le_one (by nlinarith [su.1.2.1, su.2.2.1]), min_le_left ..⟩
  have eq : ∀ s u (x y : I), (a (s, u)).1 = x.1 → (b (s, u)).1 = y.1 → Q (a (s, u), b (s, u)) = Q (x, y) :=
    fun _ _ _ _ ex ey => congr_arg Q (Prod.ext (Subtype.ext ex) (Subtype.ext ey))
  exact ⟨⟨⟨fun su => Q (a su, b su), Q.2.comp ((by fun_prop : Continuous a).prodMk (by fun_prop))⟩,
    fun u => (eq 0 u u u (by simpa [a] using u.2.1) (by simpa [b] using u.2.2)).trans (hd u).symm,
    fun u => by
      change Q (a (1, u), b (1, u)) = (l.trans t) u; rw [Path.trans_apply]; split_ifs
      · exact (eq 1 u 0 _ (by dsimp [a]; exact max_eq_left (by linarith)) (by dsimp [b]; rw [min_eq_right (by linarith)]; ring)).trans (hl _).symm
      · exact (eq 1 u _ 1 (by dsimp [a]; rw [max_eq_right (by linarith)]; ring) (by dsimp [b]; exact min_eq_left (by linarith))).trans (ht _).symm⟩,
    fun s _ hu => by rcases hu with rfl | rfl
                     · exact (eq s 0 0 0 (by simp [a, s.2.1]) (by simp [b])).trans (hd 0).symm
                     · exact (eq s 1 1 1 (by simp [a]) (by simp [b, s.2.1])).trans (hd 1).symm⟩
lemma d_9 {X : Type*} [TopologicalSpace X] (Q : C(I × I, X)) {x0 x1 x2 x3 : X} (l : Path x0 x1) (t : Path x1 x3) (b : Path x0 x2) (r : Path x2 x3) (hl : ∀ u, l u = Q (0, u)) (ht : ∀ u, t u = Q (u, 1)) (hb : ∀ u, b u = Q (u, 0)) (hr : ∀ u, r u = Q (1, u)) : (l.trans t).Homotopic (b.trans r) :=
  let dg : Path x0 x3 := ⟨⟨fun u => Q (u, u), by fun_prop⟩, (hl 0).symm.trans l.source, (ht 1).symm.trans t.target⟩
  (d_ao Q dg l t (fun _ => rfl) hl ht).symm.trans
    (d_ao ⟨fun ab => Q (ab.2, ab.1), by fun_prop⟩ dg b r (fun _ => rfl) hb hr)
noncomputable def d_g {X : Type*} [TopologicalSpace X] (f : C(I, X)) (a b : I) : Path (f a) (f b) :=
  ⟨⟨fun s => f ⟨(1 - s.1) * a.1 + s.1 * b.1, d_ac s a.2 b.2⟩, f.2.comp (by fun_prop)⟩,
    congr_arg f (Subtype.ext (by simp)), congr_arg f (Subtype.ext (by simp))⟩
lemma d_a9 {X : Type*} [TopologicalSpace X] (f : C(I, X)) (a b : I) : (d_g f a b).symm = d_g f b a :=
  Path.ext <| funext fun _ => congr_arg f (Subtype.ext (by dsimp; ring))
lemma d_a1 {X : Type*} [TopologicalSpace X] (f : C(I, X)) (a b c : I) : (d_g f a c).Homotopic ((d_g f a b).trans (d_g f b c)) := by
  let p := (d_g (.id I) a b).trans (d_g (.id I) b c); exact ⟨⟨⟨fun st => f ⟨(1 - st.1.1) * ((1 - st.2.1) * a.1 + st.2.1 * c.1) + st.1.1 * (p st.2).1,
      d_ac st.1 (d_ac st.2 a.2 c.2) (p st.2).2⟩, f.2.comp (by have := p.continuous; fun_prop)⟩,
    fun _ => congr_arg f (Subtype.ext (by simp)),
    fun u => by change f ⟨(1 - (1 : ℝ)) * _ + 1 * (p u).1, _⟩ = ((d_g f a b).trans (d_g f b c)) u
                simp only [sub_self, zero_mul, zero_add, one_mul, p, Path.trans_apply]; split_ifs <;> rfl⟩,
    fun s _ ht => by
      rcases ht with rfl | rfl <;> refine congr_arg f (Subtype.ext ?_)
      · have e : (p 0).1 = a.1 := congr_arg Subtype.val p.source; change (1 - s.1) * ((1 - 0) * a.1 + 0 * c.1) + s.1 * (p 0).1 = (1 - 0) * a.1 + 0 * c.1; rw [e]; ring
      · have e : (p 1).1 = c.1 := congr_arg Subtype.val p.target; change (1 - s.1) * ((1 - 1) * a.1 + 1 * c.1) + s.1 * (p 1).1 = (1 - 1) * a.1 + 1 * c.1; rw [e]; ring⟩
noncomputable def d_I {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) (b : I) : Path x (p b) := (d_g p.toContinuousMap 0 b).cast p.source.symm rfl
lemma d_am {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) (b c : I) : d_b (d_I p c) = (d_b (d_I p b)).trans (d_b (d_g p.toContinuousMap b c)) := by
  have h : ∀ {z z'} (e : z = z') (u : Path z' (p c)) (v : Path z' (p b)) (r : Path (p b) (p c)),
      u.Homotopic (v.trans r) → d_b (u.cast e rfl) = (d_b (v.cast e rfl)).trans (d_b r) := by
    rintro _ _ rfl _ _ _ h; exact Quotient.sound h
  exact h p.source.symm _ _ _ (d_a1 p.toContinuousMap 0 b c)
lemma d_x (c : ℂ) {r : ℝ} (hr : 0 ≤ r) : ‖c - d_e * r - c‖ = r := by simp [abs_of_nonneg hr]
def d_l {m : ℕ} (w : Fin m → ℂ) : Set ℂ := {v | ∀ k, v ≠ w k}
def d_T (z : ℂ) : Set ℂ := {v | v.re = z.re ∧ z.im ≤ v.im}
def d_E {m : ℕ} (w : Fin m → ℂ) : Set ℂ := {v | ∀ k, v ∉ d_T (w k)}
noncomputable def d_s {m : ℕ} {w : Fin m → ℂ} (a b : d_l w) (h : ∀ t : I, d_a t.1 a.1 b.1 ∈ d_l w) : Path a b :=
  ⟨⟨fun t => ⟨_, h t⟩, by fun_prop⟩, Subtype.ext (by simp [d_a]), Subtype.ext (by simp [d_a])⟩
noncomputable def d_aK {m : ℕ} {w : Fin m → ℂ} (c : ℂ) (a b : ℝ) (h : ∀ y, min a b ≤ y → y ≤ max a b → c - d_e * y ∈ d_l w) : Path (⟨c - d_e * a, h a (min_le_left ..) (le_max_left ..)⟩ : d_l w) ⟨c - d_e * b, h b (min_le_right ..) (le_max_right ..)⟩ :=
  ⟨⟨fun t => ⟨c - d_e * ((1 - t.1) * a + t.1 * b : ℝ),
    let c' := d_ac t ⟨min_le_left .., le_max_left ..⟩ ⟨min_le_right .., le_max_right ..⟩; h _ c'.1 c'.2⟩,
    by fun_prop⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
noncomputable def d_aS {m : ℕ} {w : Fin m → ℂ} (c : ℂ) (r : ℝ) (h : ∀ v : ℂ, ‖v - c‖ = |r| → v ∈ d_l w) : Path (⟨c - d_e * r, h _ (by simp)⟩ : d_l w) ⟨c - d_e * r, h _ (by simp)⟩ :=
  ⟨⟨fun t => ⟨c + (-d_e * r) * d_h t.1, h _ (by simp [d_q])⟩, by have := d_2; fun_prop⟩,
    Subtype.ext (by simp [d_z, sub_eq_add_neg]), Subtype.ext (by simp [d_R, sub_eq_add_neg])⟩
noncomputable def d_j {m : ℕ} {w : Fin m → ℂ} {v0 u : d_l w} (hv : ∀ k, v0.1.im < (w k).im) (hu : u.1 ∈ d_E w) : Path v0 u :=
  have hm : ∀ x : ℝ, (⟨x, v0.1.im⟩ : ℂ) ∈ d_l w := fun _ k h => (hv k).ne (by simpa using congr_arg Complex.im h)
  (⟨⟨fun t => ⟨⟨(1 - t.1) * v0.1.re + t.1 * u.1.re, v0.1.im⟩, hm _⟩,
    (d_ah (by fun_prop) continuous_const).subtype_mk _⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩ :
    Path v0 ⟨_, hm u.1.re⟩).trans
  ⟨⟨fun t => ⟨⟨u.1.re, (1 - t.1) * v0.1.im + t.1 * u.1.im⟩, fun k h => hu k ⟨by simpa using congr_arg Complex.re h,
    by_contra fun hl => (d_X t (hv k) (lt_of_not_ge hl)).ne (by simpa using congr_arg Complex.im h)⟩⟩,
    (d_ah continuous_const (by fun_prop)).subtype_mk _⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
lemma d_N {m : ℕ} {w : Fin m → ℂ} {v0 u : d_l w} (hv : ∀ k, v0.1.im < (w k).im) (hu : u.1 ∈ d_E w) (t : I) : (d_j hv hu t).1 ∈ d_E w := fun k ⟨hr, hi⟩ => by
  simp only [d_j, Path.trans_apply] at hr hi; split_ifs at hr hi
  · exact (hv k).not_ge hi
  · exact hu k ⟨hr, by_contra fun hl => by dsimp at hi; nlinarith [hv k, t.2.2]⟩
lemma d_ap {m : ℕ} {w : Fin m → ℂ} {v0 : d_l w} (hv : ∀ k, v0.1.im < (w k).im) (p : Path v0 v0) (hp : ∀ t, (p t).1 ∈ d_E w) : p.Homotopic (.refl v0) := by
  let g : I × I → ℂ := fun ⟨s, t⟩ =>
    let a := max 0 (2 * s.1 - 1); let b := min 1 (2 * s.1)
    ⟨(1 - a) * (p t).1.re + a * v0.1.re, (1 - b) * (p t).1.im + b * v0.1.im⟩
  have hm : ∀ st, g st ∈ d_E w := fun ⟨s, t⟩ k ⟨hr, hi⟩ => by
    by_cases h : s.1 ≤ 1 / 2
    · simp only [g, max_eq_left (by linarith : 2 * s.1 - 1 ≤ 0), min_eq_right (by linarith : 2 * s.1 ≤ 1)] at hr hi; exact hp t k ⟨by linarith, by_contra fun hl => hi.not_gt (d_X ⟨2 * s.1, by linarith [s.2.1], by linarith⟩ (lt_of_not_ge hl) (hv k))⟩
    · have : (g (s, t)).im = v0.1.im := by dsimp [g]; rw [min_eq_left (by linarith)]; ring
      linarith [hv k]
  exact ⟨⟨⟨fun st => ⟨g st, fun k h => hm st k (h ▸ ⟨rfl, le_rfl⟩)⟩,
      (d_ah (by have := p.continuous; fun_prop) (by have := p.continuous; fun_prop)).subtype_mk _⟩,
    fun _ => Subtype.ext (by simp [g]), fun _ => Subtype.ext (by change g (1, _) = _; dsimp [g]; norm_num)⟩,
    fun _ _ ht => by rcases ht with rfl | rfl <;> exact Subtype.ext (Complex.ext (by simp [g]; ring) (by simp [g]; ring))⟩
lemma d_J {m : ℕ} {w : Fin m → ℂ} {r : ℝ} (hr : 0 < r) (hsp : ∀ i k, i ≠ k → 4 * r ≤ |(w i).re - (w k).re|) (j : Fin m) : w j - d_e * r ∈ d_E w :=
  fun k ⟨hs, hi⟩ => by
    by_cases h : k = j; · subst h; simp at hi; linarith
    · have := hsp j k (Ne.symm h); simp at hs; rw [hs, sub_self, abs_zero] at this; linarith
noncomputable def d_U {m : ℕ} {w : Fin m → ℂ} {r : ℝ} (hr : 0 < r) (hsp : ∀ i k, i ≠ k → 4 * r ≤ |(w i).re - (w k).re|) (j : Fin m) :=
  d_aS (w := w) (w j) r fun v hn k hk => by
    rw [hk, abs_of_pos hr] at hn; by_cases h : k = j; · subst h; simp [hr.ne] at hn
    · have h1 := (Complex.abs_re_le_norm (w k - w j)).trans_eq hn; rw [Complex.sub_re] at h1; linarith [hsp k j h]
noncomputable def d_aq {m : ℕ} {w : Fin m → ℂ} {r : ℝ} (hr : 0 < r) (hsp : ∀ i k, i ≠ k → 4 * r ≤ |(w i).re - (w k).re|) {v0 : d_l w} (hv : ∀ k, v0.1.im < (w k).im) (j : Fin m) : Path v0 v0 := (d_j hv (d_J hr hsp j)).trans ((d_U hr hsp j).trans (d_j hv (d_J hr hsp j)).symm)
def d_V (r : ℝ) (z : ℂ) (sg : ℝ) (v : ℂ) : Prop := 0 < sg * (v.re - z.re) ∧ |v.re - z.re| < 2 * r
lemma d_a2 {r : ℝ} {z u v : ℂ} {sg : ℝ} (t : I) (hu : d_V r z sg u) (hv : d_V r z sg v) : d_V r z sg (d_a t.1 u v) := by
  have hr : (d_a t.1 u v).re - z.re = (1 - t.1) * (u.re - z.re) + t.1 * (v.re - z.re) := by simp [d_a]; ring
  exact ⟨by rw [hr, mul_add]; linarith [d_ag t hu.1 hv.1],
    by rw [hr, abs_lt]; exact ⟨d_ag t (abs_lt.mp hu.2).1 (abs_lt.mp hv.2).1,
      d_X t (abs_lt.mp hu.2).2 (abs_lt.mp hv.2).2⟩⟩
lemma d_ar {m : ℕ} {w : Fin m → ℂ} {r : ℝ} (hsp : ∀ i k, i ≠ k → 4 * r ≤ |(w i).re - (w k).re|) (j : Fin m) {sg : ℝ} {v : ℂ} (h : d_V r (w j) sg v) : v ∈ d_E w := fun k ⟨hr, _⟩ => by
  by_cases hk : k = j; · subst hk; simp [d_V, hr] at h
  · have := hsp k j hk; rw [← hr] at this; linarith [h.2, abs_nonneg (v.re - (w j).re)]
lemma d_aT {m : ℕ} {w : Fin m → ℂ} {r : ℝ} (hr : 0 < r) (hsp : ∀ i k, i ≠ k → 4 * r ≤ |(w i).re - (w k).re|) {v0 a b : d_l w} (hv : ∀ k, v0.1.im < (w k).im) (ha : a.1 ∈ d_E w) (hb : b.1 ∈ d_E w) (j : Fin m) (hsF : ∀ t : I, d_a t.1 a.1 b.1 ∈ d_l w) (har : d_V r (w j) (-1) a.1) (hbr : d_V r (w j) 1 b.1) (t0 : I) (ht0 : d_a t0.1 a.1 b.1 ∈ d_T (w j)) : ((d_j hv ha).trans ((d_s a b hsF).trans (d_j hv hb).symm)).Homotopic (d_aq hr hsp hv j).symm := by
  let cP := d_U hr hsp j; let ci := cP.toContinuousMap; let pm : d_l w := ⟨_, hsF t0⟩
  let i1 : I := ⟨1 / 4, by norm_num⟩; let i2 : I := ⟨1 / 2, by norm_num⟩; let i3 : I := ⟨3 / 4, by norm_num⟩
  let ub := d_j (v0 := v0) (u := ⟨w j - d_e * r, fun k h => d_J hr hsp j k (h ▸ ⟨rfl, le_rfl⟩)⟩) hv (d_J hr hsp j)
  have hcs : ∀ (sg : ℝ) (s : I), (sg = 1 ∧ 0 < s.1 ∧ s.1 < 1 / 2) ∨ (sg = -1 ∧ 1 / 2 < s.1 ∧ s.1 < 1) →
      d_V r (w j) sg (ci s).1 := fun sg s hs => by
    have hre : (ci s).1.re - (w j).re = r * Real.sin (2 * Real.pi * s.1) := by
      change (w j + _ * d_h s.1).re - _ = _; rw [d_h, show 2 * ↑Real.pi * d_e * (s.1 : ℂ) = ↑(2 * Real.pi * s.1) * d_e by push_cast; ring,
        Complex.exp_ofReal_mul_I]; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, d_e]; ring
    refine ⟨?_, by rw [hre, _root_.abs_mul, abs_of_pos hr]; linarith [mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2 * Real.pi * s.1)) hr.le]⟩
    rw [hre]; rcases hs with ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩
    · simpa using mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
    · rw [show 2 * Real.pi * s.1 = -(2 * Real.pi * (1 - s.1)) + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_neg]
      simpa using mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))
  have hut : (ci i2).1 = w j + d_e * r := by
    change w j + _ * d_h (1 / 2) = _; rw [d_h, show 2 * ↑Real.pi * d_e * ((1 / 2 : ℝ) : ℂ) = ↑Real.pi * d_e by push_cast; ring, Complex.exp_pi_mul_I]; ring
  have hpmi : (w j).im < pm.1.im := lt_of_le_of_ne ht0.2 fun e => pm.2 j (Complex.ext ht0.1 e.symm)
  have htpF : ∀ s : I, d_a s.1 pm.1 (ci i2).1 ∈ d_l w := fun s k hk => by
    by_cases h : k = j
    · subst h; exact (d_ag s hpmi (by linarith : (w k).im < (w k).im + r)).ne'
        (by have := congr_arg Complex.im hk; simp [d_a, hut] at this; exact this)
    · have := hsp k j h; rw [show (w k).re = (w j).re by
        have := congr_arg Complex.re hk; simp [d_a, show pm.1.re = (w j).re from ht0.1, hut, d_e] at this; linarith,
        sub_self, abs_zero] at this; linarith
  let tp := d_s pm (ci i2) htpF; have hsd : ∀ (sg : ℝ) (u : d_l w) (hu : u.1 ∈ d_E w) (iq i0 : I) (p : Path u pm), d_V r (w j) sg u.1 →
      (∀ t : I, (p t).1.re = (1 - t.1) * u.1.re + t.1 * (w j).re) → (hi0 : ci i0 = ⟨w j - d_e * r, fun k h => d_J hr hsp j k (h ▸ ⟨rfl, le_rfl⟩)⟩) →
      (∀ s : I, 0 < s.1 → d_V r (w j) sg (d_g ci i0 iq s).1) →
      (∀ s : I, s.1 < 1 → d_V r (w j) sg (d_g ci iq i2 s).1) →
      ∃ su : Path u (ci iq), d_b p = ((d_b su).trans (d_b (d_g ci iq i2))).trans (d_b tp).symm ∧
        (d_b (d_j hv hu)).trans (d_b su) = (d_b ub).trans (d_b ((d_g ci i0 iq).cast hi0.symm rfl)) :=
    fun sg u hu iq i0 p hub hpr hi0 hc0 hcq => by
      have hg : ∀ t : I, d_V r (w j) sg (d_a t.1 u.1 (ci iq).1) :=
        fun t => d_a2 t hub (by simpa [d_g] using hcq 0 zero_lt_one)
      let su := d_s u (ci iq) fun t k h => d_ar hsp j (hg t) k (h ▸ ⟨rfl, le_rfl⟩)
      let q := su.trans (d_g ci iq i2); have hQ : ∀ st : I × I, d_a st.1.1 (p st.2).1 (q st.2).1 ∈ d_l w := fun ⟨s, t⟩ => by
        by_cases h1 : t.1 = 1; · simpa [show t = 1 from Subtype.ext h1, p.target, q.target] using htpF s
        have hl := lt_of_le_of_ne t.2.2 h1; have hp' : d_V r (w j) sg (p t).1 := by
          have hr' : (p t).1.re - (w j).re = (1 - t.1) * (u.1.re - (w j).re) := by rw [hpr t]; ring
          exact ⟨by rw [hr']; nlinarith [hub.1], by rw [hr', _root_.abs_mul, abs_of_nonneg (by linarith)]; exact
            (mul_le_of_le_one_left (abs_nonneg _) (by linarith [t.2.1])).trans_lt hub.2⟩
        have hq' : d_V r (w j) sg (q t).1 := by dsimp [q]; rw [Path.trans_apply]; split_ifs <;> [exact hg _; exact hcq _ (by dsimp; linarith)]
        exact fun k h => d_ar hsp j (d_a2 s hp' hq') k (h ▸ ⟨rfl, le_rfl⟩)
      refine ⟨su, Quotient.sound <| d_af <| (d_9 ⟨fun st => ⟨_, hQ st⟩,
          by have := p.continuous; have := q.continuous; fun_prop⟩ p tp (.refl u) q
        (fun _ => Subtype.ext (by simp [d_a])) (fun _ => Subtype.ext (by simp [tp, d_s, q]))
        (fun _ => Subtype.ext (by simp [d_a]; ring)) (fun _ => Subtype.ext (by simp [d_a]))).trans
          (Path.Homotopic.refl_trans q),
        Quotient.sound <| (d_af <| d_ap hv (((d_j hv hu).trans su).trans
          (ub.trans ((d_g ci i0 iq).cast hi0.symm rfl)).symm) fun t => by
            simp only [Path.trans_apply]; split_ifs
            · exact d_N hv hu _
            · exact d_ar hsp j (hg _)
            · change ((ub.trans _) (symm _)).1 ∈ _; rw [Path.trans_apply]; split_ifs; · exact d_N hv _ _
              exact (fun z : I => show (d_g ci i0 iq z).1 ∈ d_E w by
                by_cases h0 : z.1 = 0
                · rw [show z = 0 from Subtype.ext h0]; simpa [d_g, congr_arg Subtype.val hi0] using d_J hr hsp j
                · exact d_ar hsp j (hc0 z (lt_of_le_of_ne z.2.1 (Ne.symm h0)))) _).trans
          (by rw [Path.symm_symm]; exact Path.Homotopic.refl_trans _)⟩
  let sg := d_s a b hsF; let s1 : Path a pm := d_I sg t0
  let s2 : Path b pm := (d_g sg.toContinuousMap 1 t0).cast sg.target.symm rfl; have htr0 : (1 - t0.1) * a.1.re + t0.1 * b.1.re = (w j).re := by simpa [d_a] using ht0.1
  obtain ⟨sL, hL, qL⟩ := hsd (-1) a ha i3 1 s1 har (fun t => by set c : ℝ := (1 - t.1) * 0 + t.1 * t0.1; change (d_a c a.1 b.1).re = _; rw [show (d_a c a.1 b.1).re = (1 - c) * a.1.re + c * b.1.re by simp [d_a]]; linear_combination t.1 * htr0)
    cP.target (fun s hs => hcs _ _ (Or.inr ⟨rfl, by dsimp [i3]; linarith [s.2.2], by dsimp [i3]; linarith⟩))
    (fun s hs => hcs _ _ (Or.inr ⟨rfl, by dsimp [i2, i3]; linarith, by dsimp [i2, i3]; linarith [s.2.1]⟩))
  obtain ⟨sR, hR, qR⟩ := hsd 1 b hb i1 0 s2 hbr (fun t => by set c : ℝ := (1 - t.1) * 1 + t.1 * t0.1; change (d_a c a.1 b.1).re = _; rw [show (d_a c a.1 b.1).re = (1 - c) * a.1.re + c * b.1.re by simp [d_a]]; linear_combination t.1 * htr0)
    cP.source (fun s hs => hcs _ _ (Or.inl ⟨rfl, by dsimp [i1]; linarith, by dsimp [i1]; linarith [s.2.2]⟩))
    (fun s hs => hcs _ _ (Or.inl ⟨rfl, by dsimp [i1, i2]; linarith [s.2.1], by dsimp [i1, i2]; linarith⟩))
  have hsp1 : ∀ {x y : d_l w} (p : Path x y) (c : I),
      d_b p = (d_b (d_I p c)).trans (d_b ((d_g p.toContinuousMap c 1).cast rfl p.target.symm)) := fun {x y} p c =>
    (congr_arg d_b (show p = (d_I p 1).cast rfl p.target.symm from Path.ext (funext fun _ => by change p _ = p ⟨_, _⟩; congr 1; ext; simp))).trans <|
      (fun (z : d_l w) (e : z = y) (u : Path x z) (v : Path x (p c)) (r : Path (p c) z) (h : d_b u = (d_b v).trans (d_b r)) =>
        show d_b (u.cast rfl e.symm) = (d_b v).trans (d_b (r.cast rfl e.symm)) by cases e; exact h) (p 1) p.target _ _ _ (d_am p c 1)
  have hsg : d_b sg = (d_b s1).trans (d_b s2).symm := (hsp1 sg t0).trans <| congr_arg _ <| congr_arg d_b <|
    Path.ext <| funext fun _ => by change sg _ = sg _; congr 1; ext; dsimp; ring
  have hcq : d_b cP = ((d_b (d_I cP i1)).trans (d_b (d_g ci i1 i2))).trans
      ((d_b (d_g ci i2 i3)).trans (d_b ((d_g ci i3 1).cast rfl cP.target.symm))) := by
    rw [hsp1 cP i2, d_am cP i1 i2]; congr 1
    exact (fun {z z'} (e : z = z') (u : Path (ci i2) z) (v : Path (ci i2) (ci i3)) (r : Path (ci i3) z) (h : u.Homotopic (v.trans r)) =>
      show d_b (u.cast rfl e.symm) = (d_b v).trans (d_b (r.cast rfl e.symm)) by cases e; exact Quotient.sound h) cP.target _ _ _ (d_a1 ci i2 i3 1)
  have hs1 : (d_b ((d_g ci i3 1).cast rfl cP.target.symm)).symm = d_b ((d_g ci 1 i3).cast cP.target.symm rfl) :=
    congr_arg d_b (Path.ext <| funext fun _ => by change ci _ = ci _; congr 1; ext; dsimp; ring)
  have qss : ∀ {x y : d_l w} (p : s4_Q x y), p.symm.symm = p := by rintro _ _ ⟨p⟩; exact congr_arg d_b p.symm_symm
  have hsy : ∀ x y, (d_b (d_g ci x y)).symm = d_b (d_g ci y x) := fun x y => congr_arg d_b (d_a9 ci x y)
  refine Path.Homotopic.Quotient.eq.mp ?_
  change (d_b (d_j hv ha)).trans ((d_b sg).trans (d_b (d_j hv hb)).symm) =
    ((d_b ub).trans ((d_b cP).trans (d_b ub).symm)).symm
  rw [hsg, hL, hR, hcq]; simp only [d_5, qss, hs1, hsy]; simp only [← Path.Homotopic.Quotient.trans_assoc]; rw [qL]; simp only [Path.Homotopic.Quotient.trans_assoc]; congr 1; congr 1; congr 1
  rw [← Path.Homotopic.Quotient.trans_assoc (d_b tp).symm, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]; congr 1; rw [← d_5, qR, d_5]; rfl
lemma d_ba {m : ℕ} {w : Fin m → ℂ} {r : ℝ} (hr : 0 < r) (hsp : ∀ i k, i ≠ k → 4 * r ≤ |(w i).re - (w k).re|) {v0 : d_l w} (hv : ∀ k, v0.1.im < (w k).im) (S : Set (Fin m)) (P : Path v0 v0 → Prop) (Pho : ∀ {a b}, a.Homotopic b → P a → P b) (Prf : P (.refl v0)) (Ptr : ∀ {a b}, P a → P b → P (a.trans b)) (Psy : ∀ {a}, P a → P a.symm) (Pmr : ∀ j ∈ S, P (d_aq hr hsp hv j)) (g : Path v0 v0) (hg : ∀ t, ∀ k ∉ S, (g t).1 ∉ d_T (w k)) : P g := by
  have hdk : ∀ k, ∃ d > 0, ∀ t (v : ℂ), ‖v - (g t).1‖ < d → v ≠ w k ∧ (k ∉ S → v ∉ d_T (w k)) := fun k => by
    obtain ⟨d1, hd1, l1⟩ := d_8 (fun t => ‖(g t).1 - w k‖) (by have := g.continuous; fun_prop)
      fun t => norm_pos_iff.mpr (sub_ne_zero.mpr ((g t).2 k))
    by_cases hk : k ∈ S
    · exact ⟨d1, hd1, fun t v h => ⟨fun e => by rw [e, norm_sub_rev] at h; linarith [l1 t], fun n => (n hk).elim⟩⟩
    obtain ⟨d2, hd2, l2⟩ := d_8 (fun t => max |(g t).1.re - (w k).re| ((w k).im - (g t).1.im))
      (by have := g.continuous; fun_prop) fun t => by_contra fun h => hg t k hk
        ⟨sub_eq_zero.mp (abs_nonpos_iff.mp ((le_max_left ..).trans (not_lt.mp h))),
          by linarith [(le_max_right ..).trans (not_lt.mp h)]⟩
    exact ⟨min d1 d2, lt_min hd1 hd2, fun t v h =>
      ⟨fun e => by rw [e, norm_sub_rev] at h; linarith [l1 t, min_le_left d1 d2], fun _ ⟨hs, hi⟩ => by
        have h2 := h.trans_le (min_le_right ..); rcases le_max_iff.mp (l2 t) with c | c
        · linarith [(Complex.abs_re_le_norm (v - (g t).1)).trans_lt h2, show |(v - (g t).1).re| = |(g t).1.re - (w k).re| by simp [hs, abs_sub_comm]]
        · linarith [(le_abs_self (v - (g t).1).im).trans_lt ((Complex.abs_im_le_norm _).trans_lt h2),
            Complex.sub_im v (g t).1]⟩⟩
  choose dk hdk hdp using hdk
  obtain ⟨e0, he0, her, hB⟩ : ∃ e0 > 0, e0 ≤ r ∧ ∀ t (v : ℂ), ‖v - (g t).1‖ < e0 →
      v ∈ d_l w ∧ ∀ k ∉ S, v ∉ d_T (w k) := by
    have hf : ∀ s : Finset (Fin m), 0 < s.fold min r dk ∧ s.fold min r dk ≤ r ∧ ∀ k ∈ s, s.fold min r dk ≤ dk k :=
      fun s => Finset.induction_on s ⟨hr, le_rfl, by simp⟩ fun k t _ ⟨a, b, c⟩ => by
        rw [fold_insert_idem]; exact ⟨lt_min (hdk k) a, min_le_of_right_le b,
          fun i hi => (mem_insert.mp hi).elim (fun e => e ▸ min_le_left ..) fun hi => min_le_of_right_le (c i hi)⟩
    obtain ⟨a, b, c⟩ := hf univ; exact ⟨_, a, b, fun t v h => ⟨fun k => (hdp k t v (h.trans_le (c k (mem_univ k)))).1,
      fun k hk => (hdp k t v (h.trans_le (c k (mem_univ k)))).2 hk⟩⟩
  obtain ⟨N, hN, huc⟩ := d_ak g.toContinuousMap (half_pos he0); have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let gr : ℕ → I := fun k => ⟨min 1 (k / N), le_min zero_le_one (div_nonneg k.cast_nonneg hNp.le), min_le_left ..⟩
  have hv0o : v0.1 ∈ d_E w := fun k ⟨_, hi⟩ => (hv k).not_ge hi
  have huj : ∀ k, ∃ u : d_l w, u.1 ∈ d_E w ∧ ‖u.1 - (g (gr k)).1‖ < e0 / 2 ∧ (k = 0 ∨ k = N → u = v0) := fun k => by
    by_cases hk : k = 0 ∨ k = N
    · exact ⟨v0, hv0o, by rcases hk with rfl | rfl <;> simp [gr, div_self hNp.ne', he0], fun _ => rfl⟩
    obtain ⟨x, hx, hxS⟩ := ((Set.Ioo_infinite (half_pos he0)).sdiff
      (Set.finite_range fun j => (w j).re - (g (gr k)).1.re)).nonempty
    have hd : ‖(g (gr k)).1 + x - (g (gr k)).1‖ < e0 / 2 := by simpa [abs_of_pos hx.1] using hx.2
    exact ⟨⟨_, (hB _ _ (by linarith)).1⟩, fun j ⟨hs, _⟩ => hxS ⟨j, by simp at hs; linarith⟩, hd, fun h => (hk h).elim⟩
  choose u huo hud hue using huj
  let lk : ∀ i, Path (g (gr i)) (u i) := fun i => d_s _ _ fun s => (hB (gr i) _ <| by
    rw [d_6, sub_self]; exact (d_Q s ..).trans_lt (by simp; nlinarith [s.2.1, s.2.2, hud i])).1
  have hne : ∀ {a b : ℂ} {j}, a ∈ d_E w → b ∈ d_E w → ∀ t0 : I, d_a t0.1 a b ∈ d_T (w j) →
      a.re ≠ (w j).re := fun {a b j} ha hb t0 ht e1 => by
    have hts : (1 - t0.1) * a.re + t0.1 * b.re = (w j).re := by simpa [d_a] using ht.1
    by_cases e2 : b.re = (w j).re
    · exact (d_X t0 (not_le.mp fun h => ha j ⟨e1, h⟩) (not_le.mp fun h => hb j ⟨e2, h⟩)).not_ge
        (by simpa [d_a] using ht.2)
    · have h0 : t0.1 = 0 := (mul_eq_zero.mp (show t0.1 * (b.re - (w j).re) = 0 by rw [e1] at hts; linarith)).resolve_right
        (sub_ne_zero.mpr e2)
      exact ha j (by simpa [d_a, h0] using ht)
  have h1c : ∀ {a b : d_l w} (ha : a.1 ∈ d_E w) (hb : b.1 ∈ d_E w) (hf : ∀ t : I, d_a t.1 a.1 b.1 ∈ d_l w)
      {j}, j ∈ S → a.1.re < (w j).re → |a.1.re - (w j).re| < 2 * r → |b.1.re - (w j).re| < 2 * r →
      ∀ t0 : I, d_a t0.1 a.1 b.1 ∈ d_T (w j) →
      P ((d_j hv ha).trans ((d_s a b hf).trans (d_j hv hb).symm)) :=
    fun {a b} ha hb hf {j} hj al ba bb t0 ht => by
      have lr : ∀ t : I, d_a t.1 b.1 a.1 = d_a (symm t).1 a.1 b.1 := fun _ => by dsimp [d_a]; push_cast; ring
      have bg : (w j).re < b.1.re := lt_of_le_of_ne (by_contra fun h =>
        (d_X t0 al (not_le.mp h)).ne (by simpa [d_a] using ht.1))
        (hne hb ha (symm t0) (by rwa [lr, symm_symm])).symm
      exact Pho (d_aT hr hsp hv ha hb j hf ⟨by linarith, ba⟩ ⟨by linarith, bb⟩ t0 ht).symm (Psy (Pmr j hj))
  have hi : ∀ k ≤ N, P ((d_I g (gr k)).trans ((lk k).trans (d_j hv (huo k)).symm)) := fun k hk => by
    induction k with
    | zero =>
      have hg0 : gr 0 = 0 := Subtype.ext (by simp [gr]); refine Pho (d_ap hv _ fun t => ?_).symm Prf; simp only [Path.trans_apply]; split_ifs
      · simpa [d_I, d_g, hg0] using hv0o
      · change d_a _ (g (gr 0)).1 (u 0).1 ∈ _; rw [hg0, g.source, hue 0 (Or.inl rfl)]
        convert hv0o using 1; dsimp [d_a]; push_cast; ring
      · exact d_N hv (huo 0) _
    | succ k ih =>
      have hgk : (gr k).1 = k / N := min_eq_right ((div_le_one hNp).mpr (by exact_mod_cast Nat.le_of_succ_le hk)); have hgk1 : (gr (k + 1)).1 = (k + 1 : ℕ) / N := min_eq_right ((div_le_one hNp).mpr (by exact_mod_cast hk)); have hsb : ∀ t : I, ‖(d_g g.toContinuousMap (gr k) (gr (k + 1)) t).1 - (g (gr k)).1‖ < e0 / 2 := fun t => by
        have h := huc ⟨_, d_ac t (gr k).2 (gr (k + 1)).2⟩ (gr k) (by
          dsimp; rw [hgk, hgk1, show (1 - t.1) * (k / N) + t.1 * ((k + 1 : ℕ) / N) - k / N = t.1 * (1 / N) by
            push_cast; ring, abs_of_nonneg (mul_nonneg t.2.1 (div_nonneg zero_le_one hNp.le))]; exact mul_le_of_le_one_left (div_nonneg zero_le_one hNp.le) t.2.2); rwa [Subtype.dist_eq, dist_eq_norm] at h
      have hu1 : ‖(u (k + 1)).1 - (g (gr k)).1‖ < e0 :=
        (d_B _ (g (gr (k + 1))).1 _).trans_lt (by linarith [hud (k + 1), by simpa [d_g] using hsb 1])
      have hcB : ∀ t : I, ‖d_a t.1 (u k).1 (u (k + 1)).1 - (g (gr k)).1‖ < e0 := fun t => by
        rw [d_6]; exact (d_Q t ..).trans_lt (d_X t (by linarith [hud k]) hu1)
      let sg := d_s (u k) (u (k + 1)) fun t => (hB _ _ (hcB t)).1
      have hsgP : P ((d_j hv (huo k)).trans (sg.trans (d_j hv (huo (k + 1))).symm)) := by
        by_cases hcr : ∃ j t0, (sg t0).1 ∈ d_T (w j)
        · obtain ⟨j, t0, ht0⟩ := hcr; have hj : j ∈ S := by_contra fun n => (hB _ _ (hcB t0)).2 j n ht0
          have hbd : ∀ v : ℂ, ‖v - (g (gr k)).1‖ < e0 → |v.re - (w j).re| < 2 * r := fun v hv' => by
            have h1 := d_B v (g (gr k)).1 (sg t0).1; rw [norm_sub_rev (g (gr k)).1] at h1; have h2 := Complex.abs_re_le_norm (v - (sg t0).1); simp [ht0.1] at h2
            linarith [show ‖(sg t0).1 - (g (gr k)).1‖ < e0 from hcB t0, her]
          rcases lt_or_gt_of_ne (hne (huo k) (huo (k + 1)) t0 ht0) with al | ag
          · exact h1c (huo k) (huo (k + 1)) _ hj al (hbd _ (by linarith [hud k])) (hbd _ hu1) t0 ht0
          · have lr : ∀ t : I, d_a t.1 (u (k + 1)).1 (u k).1 = (sg (symm t)).1 :=
              fun _ => by simp [sg, d_s, d_a]; ring
            have bl : (u (k + 1)).1.re < (w j).re := lt_of_le_of_ne (by_contra fun h =>
              (d_ag t0 ag (not_le.mp h)).ne' (by simpa [sg, d_s, d_a] using ht0.1))
              (hne (huo (k + 1)) (huo k) (symm t0) (by rwa [lr, symm_symm]))
            have hp := Psy (h1c (huo (k + 1)) (huo k) (fun t => lr t ▸ (sg (symm t)).2) hj bl
              (hbd _ hu1) (hbd _ (by linarith [hud k])) (symm t0) (by rwa [lr, symm_symm]))
            rw [show d_s (u (k + 1)) (u k) _ = sg.symm from Path.ext <| funext fun _ => Subtype.ext (lr _)] at hp
            exact Pho (by simp only [Path.trans_symm, Path.symm_symm]; exact Path.Homotopic.trans_assoc ..) hp
        · push Not at hcr; refine Pho (d_ap hv _ fun t => ?_).symm Prf
          simp only [Path.trans_apply]; split_ifs
          exacts [d_N hv _ _, fun j => hcr j _, d_N hv (huo (k + 1)) (symm _)]
      have hsq := d_9 ⟨fun ab => ⟨d_a ab.1.1 (d_g g.toContinuousMap (gr k) (gr (k + 1)) ab.2).1 (sg ab.2).1,
          (hB (gr k) _ (by rw [d_6]; exact (d_Q ab.1 ..).trans_lt (d_X ab.1 (by linarith [hsb ab.2]) (hcB ab.2)))).1⟩,
          (by have := g.continuous; have := sg.continuous; fun_prop : Continuous fun ab : I × I => d_a ab.1.1 (d_g g.toContinuousMap (gr k) (gr (k + 1)) ab.2).1 (sg ab.2).1).subtype_mk _⟩
        (d_g g.toContinuousMap (gr k) (gr (k + 1))) (lk (k + 1)) (lk k) sg
        (fun _ => Subtype.ext (by simp [d_a])) (fun _ => Subtype.ext (by simp [lk, sg, d_s, d_g, d_a]))
        (fun _ => Subtype.ext (by simp [lk, sg, d_s, d_g, d_a])) (fun _ => Subtype.ext (by simp [d_a]))
      refine Pho (Path.Homotopic.Quotient.eq.mp ?_) (Ptr (ih (Nat.le_of_succ_le hk)) hsgP)
      change ((d_b (d_I g (gr k))).trans ((d_b (lk k)).trans (d_b (d_j hv (huo k))).symm)).trans
        ((d_b (d_j hv (huo k))).trans ((d_b sg).trans (d_b _))) =
        (d_b (d_I g (gr (k + 1)))).trans ((d_b (lk (k + 1))).trans (d_b _))
      symm; rw [d_am g (gr k) (gr (k + 1))]; simp only [Path.Homotopic.Quotient.trans_assoc]; congr 1
      have hq : Path.Homotopic.Quotient.trans (d_b (d_g g.toContinuousMap (gr k) (gr (k + 1)))) (d_b (lk (k + 1))) =
        (d_b (lk k)).trans (d_b sg) := Quotient.sound hsq
      rw [← Path.Homotopic.Quotient.trans_assoc]; erw [hq]; symm; simp only [Path.Homotopic.Quotient.trans_assoc]; congr 1
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  have hgN : gr N = 1 := Subtype.ext (by simp [gr, div_self hNp.ne']); have hge : g (gr N) = v0 := by simp [hgN]
  have h1 : d_I g (gr N) = g.cast rfl hge := Path.ext <| funext fun _ => by change g _ = g _; congr 1; ext; simp [hgN]
  exact Pho ((fun z (e : z = v0) (p : Path v0 v0) (q : Path z v0) (hq : ∀ t, (q t).1 ∈ d_E w) =>
      show ((p.cast rfl e).trans q).Homotopic p by subst e; exact ((Path.Homotopic.refl p).hcomp (d_ap hv q hq)).trans (Path.Homotopic.trans_refl p))
    _ hge g ((lk N).trans (d_j hv (huo N)).symm) fun t => by
      rw [Path.trans_apply]; split_ifs
      · change d_a _ (g (gr N)).1 (u N).1 ∈ _; rw [hge, hue N (Or.inr rfl)]
        convert hv0o using 1; dsimp [d_a]; push_cast; ring
      · exact d_N hv (huo N) (symm _)) (h1 ▸ hi N le_rfl)
lemma d_bb {m : ℕ} {w : Fin m → ℂ} {r : ℝ} (hr : 0 < r) (hsp : ∀ i k, i ≠ k → 4 * r ≤ |(w i).re - (w k).re|) {v0 : d_l w} (hv : ∀ k, v0.1.im < (w k).im) {B : ℂ} {rh : Path v0 v0 → ℂ × ℂ} (hho : ∀ {a b}, a.Homotopic b → rh a = rh b) (hrf : rh (.refl v0) = (0, 1)) (htr : ∀ a b, rh (a.trans b) = d_m (rh a) (rh b)) (hsy : ∀ a, rh a.symm = d_D (rh a)) (hcl : ∀ j : Fin m, ∃ st : Path v0 _, (∀ t, (st t).1.im < (w j).im) ∧ rh (st.trans ((d_U hr hsp j).trans st.symm)) = (B, -1)) (g : Path v0 v0) : d_1 B (rh g) := by
  have mg : ∀ S g, (∀ j ∈ S, rh (d_aq hr hsp hv j) = (B, -1)) → (∀ t, ∀ k ∉ S, (g t).1 ∉ d_T (w k)) →
      d_1 B (rh g) := fun S g hm => d_ba hr hsp hv S (d_1 B <| rh ·) (fun h x => hho h ▸ x)
    (by simp [hrf, d_1]) (fun a b => htr .. ▸ d_aD a b) (fun a => hsy _ ▸ d_aE a)
    (fun j hj => by rw [hm j hj]; exact ⟨by ring, by norm_num⟩) g
  have ha : ∀ n j, #(univ.filter fun k => (w k).im < (w j).im) = n → rh (d_aq hr hsp hv j) = (B, -1) := fun n => by
    induction n using Nat.strong_induction_on with | h n ih =>
    intro j hjn; obtain ⟨st, hsi, hL⟩ := hcl j; have hgj := mg {k | (w k).im < (w j).im} ((d_j hv (d_J hr hsp j)).trans st.symm)
      (fun k hk => ih _ (hjn ▸ card_lt_card ⟨fun l hl => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2.trans hk⟩,
        fun hs => lt_irrefl _ (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ _, hk⟩))).2⟩) k rfl)
      fun t k hk => by rw [Path.trans_apply]; split_ifs
                       · exact d_N hv (d_J hr hsp j) _ k
                       · exact fun ⟨_, hi⟩ => (hsi _).not_ge ((not_lt.mp hk).trans hi)
    refine (hho (d_bp _ st _)).trans ?_; rw [htr, htr, hsy, hL]; exact Prod.ext (by dsimp [d_m, d_D]; linear_combination hgj.1 + (rh _).1 * hgj.2)
      (by dsimp [d_m, d_D]; linear_combination -hgj.2)
  exact mg Set.univ g (fun j _ => ha _ j rfl) fun _ _ h => (h trivial).elim
noncomputable def d_t {m : ℕ} (al bt : Fin m → ℂ) (u : ℂ) : C(d_l fun j => al j * u + bt j, d_W al bt) :=
  ⟨fun v => ⟨(u, v.1), d_3.mpr v.2⟩, (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
lemma d_aL {m : ℕ} {al bt : Fin m → ℂ} {u : ℂ} {v0 y : d_l fun j => al j * u + bt j} (st : Path v0 y) (c : ℂ) {r : ℝ} (hr : 0 < r) (hne : ∀ j, ‖c - (al j * u + bt j)‖ ≠ r) (ci : Path y y) (hci : ∀ t : I, (ci t).1 = c + (-d_e * r) * d_h t.1) : d_f ((st.trans (ci.trans st.symm)).map (d_t al bt u).2) = #(univ.filter fun j => ‖c - (al j * u + bt j)‖ < r) := by
  let d : ℂ := -d_e * r; have hdn : ‖d‖ = r := by simp [d, abs_of_pos hr]
  let g : C(d_l fun j => al j * u + bt j, ℂ) :=
    ⟨fun v => d_d al bt (u, v.1), (d_aF al bt).comp (continuous_const.prodMk continuous_subtype_val)⟩
  let fj : Fin m → C(I, ℂ) := fun j => ⟨fun t => c - (al j * u + bt j) + d * d_h t.1, by have := d_2; fun_prop⟩
  have hfj : ∀ j t, fj j t ≠ 0 := fun j t h =>
    hne j (hdn ▸ by rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_mul, d_q, mul_one])
  refine (d_bi g st ci (fun t => (d_t al bt u (st t)).2) (fun t => (d_t al bt u (ci t)).2) _).trans
    (Eq.trans ?_ ((d_bh fj hfj fun j => by simp [fj, d_z, d_R]).trans ?_))
  · let fp : C(I, ℂ) := ⟨fun t => ∏ j, fj j t, by fun_prop⟩
    have hpf : ∀ t, g (ci t) = fp t := fun t => by change ∏ j, ((ci t).1 - al j * u - bt j) = ∏ j, fj j t; exact prod_congr rfl fun _ _ => by dsimp [fj, d]; rw [hci]; ring
    refine (d_Y ..).mpr ?_
    have hfp : ∀ t, fp t ≠ 0 := fun t => (prod_ne_zero_iff (s := univ)).mpr fun j _ => hfj j t
    rw [← d_u (ci.map g.2).toContinuousMap (fun t => (d_t al bt u (ci t)).2) (d_i fp hfp) (d_C fp hfp)
      fun t => (d_o fp hfp t).trans (by change fp t / fp 0 = g (ci t) / g (ci 0); rw [hpf, hpf]), d_G]
  · rw [sum_congr rfl fun j _ => d_bj _ d (by simp [d, hr.ne']) (hdn.symm ▸ hne j)]; simp [hdn]
lemma d_a3 {m : ℕ} {al bt : Fin m → ℂ} {R r : ℝ} (hr : 0 < r) (hsr : ∀ i k, i ≠ k → 4 * r ≤ |(al i * (R : ℂ) + bt i).re - (al k * (R : ℂ) + bt k).re|) {v0 : d_l fun j => al j * (R : ℂ) + bt j} (j : Fin m) (st : Path v0 _) : d_f ((st.trans ((d_U hr hsr j).trans st.symm)).map (d_t al bt R).2) = 1 := by
  have hnb : ∀ k ≠ j, 4 * r ≤ ‖al j * (R : ℂ) + bt j - (al k * (R : ℂ) + bt k)‖ :=
    fun k ne => (hsr j k ne.symm).trans (Complex.abs_re_le_norm (al j * R + bt j - (al k * R + bt k)))
  rw [d_aL st _ hr (fun k => by by_cases h : k = j; exacts [by subst h; simp [hr.ne], by linarith [hnb k h]]) (d_U hr hsr j) (fun _ => rfl),
    show (univ.filter fun k => ‖_ - (al k * (R : ℂ) + bt k)‖ < r) = {j} by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton]; exact ⟨fun h => by_contra fun ne => by linarith [hnb k ne], fun h => by subst h; simp [hr]⟩]; simp
noncomputable def d_av (N : ℕ) (z : ℕ → ℂ) (t : I) : ℂ :=
  let k := min (N - 1) ⌊t.1 * N⌋₊; d_a (t.1 * N - k) (z k) (z (k + 1))
lemma d_bq {u0 u1 : ℂ} (p : Path u0 u1) {S : Set ℂ} (hS : S.Finite) (h0 : u0 ∉ S) (h1 : u1 ∉ S) {ep : ℝ} (hep : 0 < ep) : ∃ q : Path u0 u1, (∀ t, q t ∉ S) ∧ ∀ t, ‖q t - p t‖ < ep := by
  have he3 : 0 < ep / 3 := by linarith
  obtain ⟨N, hN, huc⟩ := d_ak p.toContinuousMap he3; have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let gr : ℕ → I := fun k => ⟨min 1 (k / N), le_min zero_le_one (div_nonneg k.cast_nonneg hNp.le), min_le_left ..⟩
  have hz : ∀ m ≤ N - 1, ∃ z : ℕ → ℂ, z 0 = u0 ∧ (∀ k ≤ m, z k ∉ S ∧ ‖z k - p (gr k)‖ < ep / 3) ∧
      (∀ k < m, ∀ u : I, d_a u.1 (z k) (z (k + 1)) ∉ S) ∧ (0 < m → ∀ u : I, d_a u.1 (z m) u1 ∉ S) := fun m hm => by
    induction m with
    | zero => exact ⟨fun _ => u0, rfl, fun k hk => by
        obtain rfl : k = 0 := by omega
        exact ⟨h0, by simp [gr, he3]⟩, fun _ h => (Nat.not_lt_zero _ h).elim, fun h => (lt_irrefl 0 h).elim⟩
    | succ m ih =>
      obtain ⟨z, z0, zb, zs, -⟩ := ih (by omega); obtain ⟨v, hv, hva⟩ := d_aI hS {z m, u1} (fun a ha => by
        rcases mem_insert.mp ha with rfl | ha; exact (zb m le_rfl).1; simp at ha; exact ha ▸ h1) (p (gr (m + 1))) he3
      refine ⟨Function.update z (m + 1) v, by simp [z0], fun k hk => ?_, fun k hk => ?_, fun _ u => ?_⟩
      · by_cases h : k = m + 1
        · subst h; simpa using ⟨fun hs => hva (z m) (by simp) 1 (by simpa [d_a] using hs), hv⟩
        · simpa [h] using zb k (by omega)
      · by_cases h : k = m
        · subst h; simpa [show k ≠ k + 1 by omega] using hva (z k) (by simp)
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact zs k (by omega)
      · simpa [show d_a u.1 v u1 = d_a (symm u).1 u1 v by dsimp [d_a]; push_cast; ring] using
          hva u1 (by simp) (symm u)
  obtain ⟨z0, h0z, hzb, hzs, hze⟩ := hz (N - 1) le_rfl; let z := Function.update z0 N u1; have hzd : ∀ k ≤ N, ‖z k - p (gr k)‖ < ep / 3 := fun k hk => by
    by_cases h : k = N; · subst h; simp [z, gr, div_self hNp.ne', he3]
    · simpa [z, h] using (hzb k (by omega)).2
  have hza : ∀ k < N, ∀ u : I, d_a u.1 (z k) (z (k + 1)) ∉ S := fun k hk => by
    by_cases h : k = N - 1
    · subst h; simpa [z, show N - 1 ≠ N by omega, show N - 1 + 1 = N by omega] using hze (by omega)
    · simpa [z, show k ≠ N by omega, show k + 1 ≠ N by omega] using hzs k (by omega)
  have hsg : ∀ k < N, ∀ t : I, (k : ℝ) ≤ t.1 * N → t.1 * N ≤ k + 1 →
      d_av N z t = d_a (t.1 * N - k) (z k) (z (k + 1)) := fun k hk t a b => by
    dsimp only [d_av]; rcases lt_or_eq_of_le b with h | h
    · rw [(Nat.floor_eq_iff (mul_nonneg t.2.1 hNp.le)).mpr ⟨a, h⟩, min_eq_right (by omega)]
    · rw [h, show (k : ℝ) + 1 = (k + 1 : ℕ) by push_cast; ring, Nat.floor_natCast]
      by_cases e : k = N - 1; · rw [min_eq_left (by omega), e]
      · rw [min_eq_right (by omega)]; push_cast; simp [d_a]
  have hco : ∀ m ≤ N, ContinuousOn (d_av N z) {t : I | t.1 * N ≤ m} := fun m hm => by
    induction m with
    | zero =>
      refine (continuousOn_const (c := z 0)).congr fun t ht => ?_
      have e : t.1 * N = 0 := le_antisymm (by simpa using ht) (mul_nonneg t.2.1 hNp.le)
      simp [d_av, d_a, e]
    | succ m ih =>
      have fc : Continuous fun t : I => t.1 * N := by fun_prop
      exact ((ih (Nat.le_of_succ_le hm)).union_of_isClosed ((by fun_prop : Continuous fun t : I =>
          d_a (t.1 * N - m) (z m) (z (m + 1))).continuousOn.congr fun t ht => hsg m hm t ht.1 ht.2)
        (isClosed_le fc continuous_const) ((isClosed_le continuous_const fc).inter (isClosed_le fc continuous_const))).mono
        fun t ht => (le_total (t.1 * N) m).imp id fun h => ⟨h, by push_cast at ht; exact ht⟩
  refine ⟨⟨⟨d_av N z, continuousOn_univ.mp ((hco N le_rfl).mono fun t _ => mul_le_of_le_one_left hNp.le t.2.2)⟩,
    by simp [d_av, d_a, z, show 0 ≠ N by omega, h0z],
    (hsg (N - 1) (by omega) 1 (by change _ ≤ (1 : ℝ) * N; rw [one_mul]; exact_mod_cast Nat.sub_le N 1)
      (by change (1 : ℝ) * N ≤ _; simp [Nat.cast_sub (by omega : 1 ≤ N)])).trans <| by
      change d_a ((1 : ℝ) * N - _) _ _ = _; simp [Nat.cast_sub (by omega : 1 ≤ N), d_a, show N - 1 + 1 = N by omega, z]⟩, fun t => ?_, fun t => ?_⟩
  · set k := min (N - 1) ⌊t.1 * N⌋₊; have h1 : (k : ℝ) ≤ t.1 * N := (Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le (mul_nonneg t.2.1 hNp.le)); have h2 : t.1 * N ≤ k + 1 := by
      rcases le_or_gt ⌊t.1 * N⌋₊ (N - 1) with h | h
      · simpa [k, min_eq_right h] using (Nat.lt_floor_add_one (t.1 * N)).le
      · simp [k, min_eq_left h.le, Nat.cast_sub (by omega : 1 ≤ N), mul_le_of_le_one_left hNp.le t.2.2]
    exact hza k (by omega) ⟨t.1 * N - k, by linarith, by linarith⟩
  · set k := min (N - 1) ⌊t.1 * N⌋₊; have h1 : (k : ℝ) ≤ t.1 * N := (Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le (mul_nonneg t.2.1 hNp.le)); have h2 : t.1 * N ≤ k + 1 := by
      rcases le_or_gt ⌊t.1 * N⌋₊ (N - 1) with h | h
      · simpa [k, min_eq_right h] using (Nat.lt_floor_add_one (t.1 * N)).le
      · simp [k, min_eq_left h.le, Nat.cast_sub (by omega : 1 ≤ N), mul_le_of_le_one_left hNp.le t.2.2]
    have hb : ∀ j ≤ N, |(j : ℝ) - t.1 * N| ≤ 1 → ‖z j - p t‖ < ep := fun j hj hd =>
      (d_B _ (p (gr j)) _).trans_lt (by linarith [hzd j hj, show ‖p (gr j) - p t‖ < ep / 3 by simpa [dist_eq_norm] using huc (gr j) t (by
        dsimp [gr]; rw [min_eq_right ((div_le_one hNp).mpr (by exact_mod_cast hj)),
          show (j : ℝ) / N - t.1 = (j - t.1 * N) / N by rw [sub_div, mul_div_cancel_right₀ _ hNp.ne'], abs_div, abs_of_pos hNp]
        exact div_le_div_of_nonneg_right hd hNp.le)])
    let u : I := ⟨t.1 * N - k, by linarith, by linarith⟩
    change ‖d_a u.1 (z k) (z (k + 1)) - p t‖ < ep; rw [d_6]; exact (d_Q u ..).trans_lt (d_X u (hb k (by omega) (abs_le.mpr ⟨by linarith, by linarith⟩))
      (hb (k + 1) (by omega) (abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩)))
noncomputable def d_p {m : ℕ} (w w' : Fin m → ℂ) (r : ℝ) (v : ℂ) : ℂ := v + ∑ i, ((max 0 (1 - ‖v - w i‖ / r) : ℝ) : ℂ) * (w' i - w i)
lemma d_aM {m : ℕ} (w w' : Fin m → ℂ) {r M' : ℝ} (hr : 0 < r) (hs : ∀ i j, i ≠ j → 2 * r ≤ ‖w i - w j‖) (hm : ∀ i, ‖w' i - w i‖ ≤ r / 2) (hb : ∀ i, ‖w i‖ + r ≤ M') : (∀ j, d_p w w' r (w j) = w' j) ∧ (∀ v, M' ≤ ‖v‖ → d_p w w' r v = v) ∧ (∀ u v, 2⁻¹ * ‖u - v‖ ≤ ‖d_p w w' r u - d_p w w' r v‖) ∧ Function.Bijective (d_p w w' r) := by
  let g : ℂ → ℂ := fun z => ∑ i, ((max 0 (1 - ‖z - w i‖ / r) : ℝ) : ℂ) * (w' i - w i)
  have hsg : ∀ z i, ‖z - w i‖ < r → g z = ((1 - ‖z - w i‖ / r : ℝ) : ℂ) * (w' i - w i) := fun z i hi =>
    (sum_eq_single i (fun j _ hj => by
      have := d_B (w i) z (w j); rw [norm_sub_rev (w i) z] at this
      simp [max_eq_left (sub_nonpos.mpr ((one_le_div hr).mpr (by linarith [hs i j hj.symm])))]) (by simp)).trans
      (by rw [max_eq_right (sub_nonneg.mpr ((div_le_one hr).mpr hi.le))])
  have hz : ∀ z, (∀ i, r ≤ ‖z - w i‖) → g z = 0 := fun z h =>
    sum_eq_zero fun i _ => by simp [max_eq_left (sub_nonpos.mpr ((one_le_div hr).mpr (h i)))]
  have htl : ∀ z i, ‖z - w i‖ < r → ‖g z‖ ≤ (r - ‖z - w i‖) / 2 := fun z i hi => by
    have hn := sub_nonneg.mpr ((div_le_one hr).mpr hi.le); rw [hsg z i hi, norm_mul, Complex.norm_real, Real.norm_of_nonneg hn]; exact (mul_le_mul_of_nonneg_left (hm i) hn).trans_eq (by rw [one_sub_div hr.ne']; linear_combination (r - ‖z - w i‖) / 2 * div_self hr.ne')
  have hlp : ∀ u v, ‖g u - g v‖ ≤ 2⁻¹ * ‖u - v‖ := by
    suffices H : ∀ u v, (∃ i, ‖u - w i‖ < r) → ‖g u - g v‖ ≤ 2⁻¹ * ‖u - v‖ from fun u v => by
      by_cases h1 : ∃ i, ‖u - w i‖ < r; · exact H u v h1
      by_cases h2 : ∃ j, ‖v - w j‖ < r; · rw [norm_sub_rev, norm_sub_rev u]; exact H v u h2
      push Not at h1 h2; simp [hz u h1, hz v h2]
    rintro u v ⟨i, hi⟩; by_cases h2 : ∃ j, ‖v - w j‖ < r
    · obtain ⟨j, hj⟩ := h2; by_cases hij : i = j
      · subst hij; rw [hsg u i hi, hsg v i hj, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, show 1 - ‖u - w i‖ / r - (1 - ‖v - w i‖ / r) = (‖v - w i‖ - ‖u - w i‖) / r by ring,
          abs_div, abs_of_pos hr, abs_sub_comm]
        exact (mul_le_mul (div_le_div_of_nonneg_right (show |‖u - w i‖ - ‖v - w i‖| ≤ ‖u - v‖ by simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (u - w i) (v - w i)) hr.le)
          (hm i) (norm_nonneg _) (div_nonneg (norm_nonneg _) hr.le)).trans_eq (by linear_combination ‖u - v‖ / 2 * div_self hr.ne')
      · have ha := d_B (w i) u (w j); rw [norm_sub_rev (w i) u] at ha; linarith [norm_sub_le (g u) (g v), htl u i hi, htl v j hj, hs i j hij, d_B u v (w j)]
    · push Not at h2; rw [hz v h2, sub_zero]; have := d_B v u (w i); rw [norm_sub_rev v u] at this; linarith [htl u i hi, h2 i]
  have hlb : ∀ u v, 2⁻¹ * ‖u - v‖ ≤ ‖d_p w w' r u - d_p w w' r v‖ := fun u v => by
    have := norm_sub_le (d_p w w' r u - d_p w w' r v) (g u - g v); rw [show d_p w w' r u - d_p w w' r v - (g u - g v) = u - v by dsimp [d_p, g]; ring] at this
    linarith [hlp u v]
  refine ⟨fun j => by change w j + g (w j) = _; rw [hsg _ j (by simp [hr])]; simp,
    fun v hv => by change v + g v = v; simp [hz v fun i => by linarith [norm_sub_norm_le v (w i), hb i]],
    hlb, fun u v h => sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith [hlb u v, show ‖d_p w w' r u - d_p w w' r v‖ = 0 by simp [h]])),
    fun y => ?_⟩
  obtain ⟨v, hv : y - g v = v, -⟩ := (show ContractingWith ⟨2⁻¹, by norm_num⟩ fun z => y - g z from
    ⟨by change (2⁻¹ : ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul fun u v => by
      simp only [dist_eq_norm, sub_sub_sub_cancel_left]; rw [norm_sub_rev u]; exact hlp v u⟩).exists_fixedPoint 0 (edist_ne_top 0 _)
  exact ⟨v, by change v + g v = y; linear_combination -hv⟩
lemma d_br {m : ℕ} (w : I → Fin m → ℂ) (hc : ∀ j, Continuous fun t => w t j) (hd : ∀ t i j, i ≠ j → w t i ≠ w t j) (M0 : ℝ) : ∃ (M' : ℝ) (Ph Ps : C(I × ℂ, ℂ)), M0 < M' ∧ (∀ v, Ph (0, v) = v) ∧ (∀ t v, Ps (t, Ph (t, v)) = v) ∧ (∀ t v, Ph (t, Ps (t, v)) = v) ∧ (∀ t j, Ph (t, w 0 j) = w t j) ∧ ∀ t v, M' ≤ ‖v‖ → Ph (t, v) = v := by
  obtain ⟨r, hr, hsp⟩ : ∃ r > 0, ∀ t i j, i ≠ j → 2 * r ≤ ‖w t i - w t j‖ := by
    by_cases hP : Nonempty {p : Fin m × Fin m // p.1 ≠ p.2}
    · obtain ⟨d, hdp, hdl⟩ := d_8 (fun tp : I × {p : Fin m × Fin m // p.1 ≠ p.2} =>
          ‖w tp.1 tp.2.1.1 - w tp.1 tp.2.1.2‖)
        (continuous_prod_of_discrete_right.mpr fun q => (hc q.1.1).sub (hc q.1.2)).norm
        fun tp => norm_pos_iff.mpr (sub_ne_zero.mpr (hd _ _ _ tp.2.2))
      exact ⟨d / 2, half_pos hdp, fun t i j h => by linarith [hdl (t, ⟨(i, j), h⟩)]⟩
    · exact ⟨1, one_pos, fun _ i j h => (hP ⟨⟨(i, j), h⟩⟩).elim⟩
  obtain ⟨t0, -, ht0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (show Continuous fun t : I => ∑ j, ‖w t j‖ by fun_prop).continuousOn
  let M' := max M0 0 + ∑ j, ‖w t0 j‖ + r + 1; have hbd : ∀ t j, ‖w t j‖ + r ≤ M' := fun t j => by
    have h1 : ‖w t j‖ ≤ ∑ k, ‖w t0 k‖ := (single_le_sum (f := fun k => ‖w t k‖) (fun _ _ => norm_nonneg _) (mem_univ j)).trans (ht0 (Set.mem_univ t))
    dsimp only [M']; linarith [h1, le_max_right M0 0]
  obtain ⟨N, _, huc⟩ := d_ak ⟨w, continuous_pi hc⟩ (half_pos hr); have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let gr : ℕ → I := fun k => ⟨min 1 (k / N), le_min zero_le_one (div_nonneg k.cast_nonneg hNp.le), min_le_left ..⟩
  have hi : ∀ k ≤ N, ∃ Ph Ps : C(I × ℂ, ℂ), (∀ v, Ph (0, v) = v) ∧ (∀ t v, Ps (t, Ph (t, v)) = v) ∧
      (∀ t v, Ph (t, Ps (t, v)) = v) ∧ (∀ t j, t.1 ≤ (k : ℝ) / N → Ph (t, w 0 j) = w t j) ∧
      ∀ t v, M' ≤ ‖v‖ → Ph (t, v) = v := fun k hk => by
    induction k with
    | zero => exact ⟨⟨Prod.snd, continuous_snd⟩, ⟨Prod.snd, continuous_snd⟩, fun _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun t _ ht => by rw [show t = 0 from Subtype.ext (le_antisymm (by simpa using ht) t.2.1)]; rfl,
        fun _ _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨P0, Q0, h0, gf0, fg0, hw0, hM0'⟩ := ih (Nat.le_of_succ_le hk); have hgk : (gr k).1 = k / N := min_eq_right ((div_le_one hNp).mpr (by exact_mod_cast Nat.le_of_succ_le hk)); have hkl : (k : ℝ) / N ≤ (k + 1 : ℕ) / N := div_le_div_of_nonneg_right (by exact_mod_cast k.le_succ) hNp.le
      let sw : I → I := fun t => ⟨max (k / N) (min t.1 ((k + 1 : ℕ) / N)), le_max_of_le_left (div_nonneg k.cast_nonneg hNp.le),
        max_le ((div_le_one hNp).mpr (by exact_mod_cast Nat.le_of_succ_le hk)) (min_le_of_left_le t.2.2)⟩
      have hswc : Continuous sw := by fun_prop
      have hpr := fun t => d_aM (w (gr k)) (w (sw t)) hr (hsp (gr k)) (fun j => le_of_lt <| by
        simpa [dist_eq_norm] using (dist_le_pi_dist (w (sw t)) (w (gr k)) j).trans_lt (huc (sw t) (gr k) <| by
          rw [hgk, abs_of_nonneg (sub_nonneg.mpr (le_max_left ..))]; linarith [max_le hkl (min_le_right t.1 ((k + 1 : ℕ) / N)),
            show ((k + 1 : ℕ) : ℝ) / N - k / N = 1 / N by push_cast; ring])) (hbd (gr k))
      let ph : C(I × ℂ, ℂ) := ⟨fun tv => d_p (w (gr k)) (w (sw tv.1)) r tv.2,
        continuous_snd.add <| continuous_finsetSum _ fun i _ => (Complex.continuous_ofReal.comp
          (continuous_const.max (continuous_const.sub ((continuous_snd.sub continuous_const).norm.div_const r)))).mul
          (((hc i).comp (hswc.comp continuous_fst)).sub continuous_const)⟩
      let qf : I × ℂ → ℂ := fun tv => Function.surjInv (hpr tv.1).2.2.2.2 tv.2
      have fg1 : ∀ t v, ph (t, qf (t, v)) = v := fun t v => Function.surjInv_eq (hpr t).2.2.2.2 v
      have hqc : Continuous qf := Metric.continuous_iff.mpr fun ⟨t1, y1⟩ ep hep => by
        obtain ⟨d', hd', hpc⟩ := Metric.continuousAt_iff.mp (ph.2.continuousAt (x := (t1, qf (t1, y1))))
          (ep / 4) (by linarith)
        refine ⟨min d' (ep / 4), lt_min hd' (by linarith), fun ⟨t, y⟩ hxy => ?_⟩
        have h1 : ‖ph (t, qf (t1, y1)) - y1‖ < ep / 4 := by
          have := hpc (show dist (t, qf (t1, y1)) (t1, qf (t1, y1)) < d' by simpa using (le_max_left ..).trans_lt (hxy.trans_le (min_le_left ..)))
          change dist (ph (t, _)) (ph (t1, _)) < _ at this; rwa [dist_eq_norm, fg1 t1 y1] at this
        have h2 : ‖y - y1‖ < ep / 4 := by simpa [dist_eq_norm] using (le_max_right ..).trans_lt (hxy.trans_le (min_le_right ..))
        have h3 : 2⁻¹ * ‖qf (t, y) - qf (t1, y1)‖ ≤ ‖ph (t, qf (t, y)) - ph (t, qf (t1, y1))‖ := (hpr t).2.2.1 _ _; rw [fg1 t y] at h3; have h4 := d_B y y1 (ph (t, qf (t1, y1))); rw [norm_sub_rev y1] at h4; rw [dist_eq_norm]; linarith
      have hpl : ∀ t v, t.1 ≤ (k : ℝ) / N → ph (t, v) = v := fun t v ht => by
        change d_p _ (w (sw t)) _ v = v; rw [show sw t = gr k from Subtype.ext (by dsimp [sw]; rw [min_eq_left (ht.trans hkl), max_eq_left ht, hgk])]
        simp [d_p]
      let cl : I → I := fun t => ⟨min t.1 (k / N), le_min t.2.1 (div_nonneg k.cast_nonneg hNp.le), (min_le_left ..).trans t.2.2⟩
      have : Continuous cl := by fun_prop
      refine ⟨⟨fun tv => ph (tv.1, P0 (cl tv.1, tv.2)), by fun_prop⟩, ⟨fun tv => Q0 (cl tv.1, qf tv), by fun_prop⟩,
        fun v => by dsimp; rw [show cl 0 = 0 from Subtype.ext (min_eq_left (div_nonneg k.cast_nonneg hNp.le)), h0, hpl 0 v (div_nonneg k.cast_nonneg hNp.le)],
        fun t v => by dsimp; rw [show qf (t, ph (t, P0 (cl t, v))) = P0 (cl t, v) from (hpr t).2.2.2.1 (fg1 t _), gf0],
        fun t v => by dsimp; rw [fg0, fg1], fun t j ht => by
          dsimp; by_cases hl : t.1 ≤ (k : ℝ) / N
          · rw [show cl t = t from Subtype.ext (min_eq_left hl), hw0 t j hl, hpl t _ hl]
          · rw [show cl t = gr k from Subtype.ext (by dsimp [cl]; rw [min_eq_right (le_of_not_ge hl), hgk]), hw0 (gr k) j (by rw [hgk])]
            exact ((hpr t).1 j).trans (by rw [show sw t = t from Subtype.ext
              (by dsimp [sw]; rw [min_eq_left (by simpa using ht), max_eq_right (le_of_not_ge hl)])]),
        fun t v hv => by dsimp; rw [hM0' _ _ hv]; exact (hpr t).2.1 v hv⟩
  obtain ⟨Ph, Ps, h0, gf, fg, hw, hM⟩ := hi N le_rfl; exact ⟨M', Ph, Ps, by dsimp only [M']; linarith [le_max_left M0 0, sum_nonneg fun (j : Fin m) (_ : j ∈ univ) => norm_nonneg (w t0 j)],
    h0, gf, fg, fun t j => hw t j (by rw [div_self hNp.ne']; exact t.2.2), hM⟩
lemma d_bc {m : ℕ} (hm : 0 < m) {al bt : Fin m → ℂ} (hd : ∀ i j, i ≠ j → al i = al j → bt i ≠ bt j) {R M : ℝ} (hM : 0 < M) (hwR : ∀ i j, i ≠ j → al i * (R : ℂ) + bt i ≠ al j * (R : ℂ) + bt j) (hMb : ∀ j, ‖al j * (R : ℂ) + bt j‖ < M) {v0 : d_l fun j => al j * (R : ℂ) + bt j} (hv0 : v0.1 = -d_e * M) (g : Path (d_t al bt R v0) (d_t al bt R v0)) : ∃ gR : Path v0 v0, g.Homotopic (gR.map (d_t al bt R).2) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; let eR := d_t al bt R; let q0 := eR v0; have hA : 0 < 1 + ∑ j, ‖al j‖ := by linarith [sum_nonneg fun (j : Fin m) (_ : j ∈ univ) => norm_nonneg (al j)]
  obtain ⟨d0, hd0, hdl⟩ := d_8 (fun tj : I × Fin m => ‖(g tj.1).1.2 - (al tj.2 * (g tj.1).1.1 + bt tj.2)‖)
    (by have := g.continuous; fun_prop) fun tj => norm_pos_iff.mpr (sub_ne_zero.mpr (d_3.mp (g tj.1).2 tj.2))
  let p0 : Path (R : ℂ) R := ⟨⟨fun t => (g t).1.1, by have := g.continuous; fun_prop⟩,
    congr_arg (fun q => q.1.1) g.source, congr_arg (fun q => q.1.1) g.target⟩
  have hR0 : (R : ℂ) ∉ {u | ∃ i j, i ≠ j ∧ al i * u + bt i = al j * u + bt j} := fun ⟨_, _, h, e⟩ => hwR _ _ h e
  have hTf : {u : ℂ | ∃ i j, i ≠ j ∧ al i * u + bt i = al j * u + bt j}.Finite :=
    (Set.finite_range fun q : Fin m × Fin m => (bt q.2 - bt q.1) / (al q.1 - al q.2)).subset fun u ⟨i, j, hij, e⟩ => ⟨(i, j), by
      by_cases ha : al i = al j; · exact (hd i j hij ha (add_left_cancel (ha ▸ e))).elim
      · dsimp only; symm; rw [eq_div_iff (sub_ne_zero.mpr ha)]; linear_combination e⟩
  obtain ⟨p', hpT, hpd⟩ := d_bq p0 hTf hR0 hR0 (div_pos hd0 hA); have hlU : ∀ st : I × I, (d_a st.1.1 (p0 st.2) (p' st.2), (g st.2).1.2) ∈ d_W al bt := fun ⟨s, t⟩ =>
    d_3.mpr fun j e => (hdl (t, j)).not_gt <| by
      dsimp only; rw [show (g t).1.2 = _ from e, show al j * d_a s.1 (p0 t) (p' t) + bt j - (al j * (g t).1.1 + bt j) =
        (s.1 : ℂ) * (al j * (p' t - p0 t)) by change _ - (al j * p0 t + bt j) = _; dsimp [d_a]; push_cast; ring, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg s.2.1]
      have ha : ‖al j‖ < 1 + ∑ k, ‖al k‖ := by linarith [single_le_sum (f := fun k => ‖al k‖) (fun _ _ => norm_nonneg _) (mem_univ j)]
      exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) s.2.2).trans_lt ((mul_le_mul_of_nonneg_left (hpd t).le
        (norm_nonneg _)).trans_lt ((mul_lt_mul_of_pos_right ha (div_pos hd0 hA)).trans_eq (mul_div_cancel₀ _ hA.ne')))
  let g' : Path q0 q0 := ⟨⟨fun t => ⟨(p' t, (g t).1.2), by simpa [d_a] using hlU (1, t)⟩,
    by have := p'.continuous; have := g.continuous; fun_prop⟩,
    Subtype.ext (Prod.ext p'.source (congr_arg (fun q => q.1.2) g.source)),
    Subtype.ext (Prod.ext p'.target (congr_arg (fun q => q.1.2) g.target))⟩
  have hgg' : g.Homotopic g' := ⟨⟨⟨fun st => ⟨_, hlU st⟩, by have := p'.continuous; have := g.continuous; fun_prop⟩,
    fun t => Subtype.ext (Prod.ext (by change d_a 0 (p0 t) (p' t) = p0 t; simp [d_a]) rfl), fun t => Subtype.ext (Prod.ext (by change d_a 1 (p0 t) (p' t) = p' t; simp [d_a]) rfl)⟩,
    fun _ _ ht => by rcases ht with rfl | rfl <;>
      exact Subtype.ext (Prod.ext (by change d_a _ (p0 _) (p' _) = p0 _; simp [d_a]; ring) rfl)⟩
  obtain ⟨M', Ph, Ps, hM'g, hP0, gf, fg, hPw, hPM⟩ := d_br (fun t j => al j * p' t + bt j)
    (fun _ => by have := p'.continuous; fun_prop) (fun t i j hij e => hpT t ⟨i, j, hij, e⟩) M
  have hvF : ∀ y ≥ M, -d_e * (y : ℂ) ∈ d_l fun j => al j * (R : ℂ) + bt j := fun y hy j e =>
    ((hMb j).trans_le hy).ne (by rw [show al j * (R : ℂ) + bt j = -d_e * y from e.symm]; simp [abs_of_pos (hM.trans_le hy)])
  obtain ⟨a0, -, ha0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty p'.continuous.norm.continuousOn
  let K := max ‖p' a0‖ |R|; let M'' : ℝ := max M' 0 + 1 + ∑ j, (‖al j‖ * K + ‖bt j‖); have hK : 0 ≤ K := (abs_nonneg R).trans (le_max_right ..); have hM'' : M' < M'' := by linarith [le_max_left M' 0, sum_nonneg fun (j : Fin m) (_ : j ∈ univ) => add_nonneg (mul_nonneg (norm_nonneg (al j)) hK) (norm_nonneg (bt j))]
  have hM''p : 0 < M'' := (hM.trans hM'g).trans hM''
  let v1 : d_l fun j => al j * (R : ℂ) + bt j := ⟨-d_e * M'', hvF M'' (hM'g.trans hM'').le⟩
  have hMU : ∀ u : ℂ, ‖u‖ ≤ K → (u, v1.1) ∈ d_W al bt :=
    fun u hu => d_aG hK hu (by simp [v1, abs_of_pos hM''p]; linarith [le_max_right M' 0])
  have hv1 : M' ≤ ‖v1.1‖ := by simp [v1, abs_of_pos hM''p, hM''.le]
  let ta : Path v0 v1 := ⟨⟨fun s => ⟨-d_e * ((1 - s.1) * M + s.1 * M'' : ℝ), hvF _ (by nlinarith [s.2.1, s.2.2])⟩,
    by fun_prop⟩, Subtype.ext (by simp [hv0]), Subtype.ext (by simp [v1])⟩
  have hPi : ∀ t v, (p' t, Ph (t, v)) ∈ d_W al bt ↔ v ∈ d_l fun j => al j * (R : ℂ) + bt j := fun t v =>
    d_3.trans <| forall_congr' fun j => by
      rw [show al j * p' t + bt j = Ph (t, al j * R + bt j) by simpa [p'.source] using (hPw t j).symm]
      exact ⟨fun h e => h (e ▸ rfl), fun h e => h (by simpa [gf] using congr_arg (fun z => Ps (t, z)) e)⟩
  let w1 : d_l _ := ⟨Ps (1, v0.1), (hPi 1 _).mp (by rw [fg, p'.target]; exact q0.2)⟩
  let fp : Path v0 w1 := ⟨⟨fun b => ⟨Ps (b, (g' b).1.2), (hPi b _).mp (by rw [fg]; exact (g' b).2)⟩,
    by have := g'.continuous; fun_prop⟩,
    Subtype.ext (by change Ps (0, (g' 0).1.2) = v0.1; rw [show (g' 0).1.2 = v0.1 from congr_arg (fun q => q.1.2) g'.source]; simpa [hP0 v0.1] using gf 0 v0.1),
    Subtype.ext (congr_arg (fun z => Ps (1, z)) (congr_arg (fun q => q.1.2) g'.target))⟩
  let tl : Path w1 v1 := ⟨⟨fun s => ⟨Ps (1, (ta s).1), (hPi 1 _).mp (by rw [fg, p'.target]; exact d_3.mpr (ta s).2)⟩,
    by have := ta.continuous; fun_prop⟩, Subtype.ext (by simp [w1, ta, hv0]),
    Subtype.ext (by change Ps (1, (ta 1).1) = v1.1; simpa [ta.target, hPM 1 v1.1 hv1] using gf 1 v1.1)⟩
  have hpK : ∀ a, ‖p' a‖ ≤ K := fun a => (ha0 (Set.mem_univ a)).trans (le_max_left ..)
  let tV : Path (eR v1) (eR v1) := ⟨⟨fun a => ⟨(p' a, v1.1), hMU _ (hpK a)⟩, by have := p'.continuous; fun_prop⟩,
    Subtype.ext (by simp [eR, d_t]), Subtype.ext (by simp [eR, d_t])⟩
  have htV : tV.Homotopic (.refl _) := ⟨⟨⟨fun sa => ⟨(d_a sa.1.1 (p' sa.2) R, v1.1), hMU _ ((d_Q sa.1 ..).trans
      (d_ac sa.1 ⟨norm_nonneg _, hpK _⟩ ⟨norm_nonneg _, by rw [Complex.norm_real, Real.norm_eq_abs]; exact le_max_right ..⟩).2)⟩,
      by have := p'.continuous; fun_prop⟩, fun _ => Subtype.ext (by simp [tV, d_a]),
      fun _ => Subtype.ext (by simp [eR, d_t, d_a])⟩, fun _ _ ha => by
      rcases ha with rfl | rfl <;> exact Subtype.ext (Prod.ext (by change d_a _ (p' _) R = p' _; simp [d_a]; ring) rfl)⟩
  let Q : C(I × I, d_W al bt) := ⟨fun ab => ⟨(p' ab.1, Ph (ab.1, (fp ab.2).1)), (hPi ..).mpr (fp ab.2).2⟩,
    by have := p'.continuous; have := fp.continuous; fun_prop⟩
  let pT : Path (eR w1) q0 := ⟨⟨fun a => Q (a, 1), by fun_prop⟩,
    Subtype.ext (Prod.ext p'.source (by change Ph (0, (fp 1).1) = w1.1; rw [hP0, fp.target])),
    Subtype.ext (Prod.ext p'.target (by change Ph (1, (fp 1).1) = v0.1; rw [fp.target]; exact fg 1 v0.1))⟩
  have hd1 := d_ao Q g' (fp.map eR.2) pT (fun _ => Subtype.ext (by simp [Q, fp, fg, g']))
    (fun _ => Subtype.ext (Prod.ext p'.source.symm (hP0 _).symm)) (fun _ => rfl)
  have hd2 := d_9 ⟨fun as => ⟨(p' as.1, Ph (as.1, (tl as.2).1)), (hPi ..).mpr (tl as.2).2⟩,
      by have := p'.continuous; have := tl.continuous; fun_prop⟩ (tl.map eR.2) tV pT (ta.map eR.2)
    (fun _ => Subtype.ext (Prod.ext (by change (R : ℂ) = p' 0; exact p'.source.symm) (hP0 _).symm))
    (fun a => Subtype.ext (Prod.ext rfl (by change v1.1 = Ph (a, (tl 1).1); rw [tl.target, hPM a v1.1 hv1])))
    (fun a => Subtype.ext (Prod.ext rfl (by change Ph (a, (fp 1).1) = Ph (a, (tl 0).1); rw [fp.target, tl.source])))
    (fun s => Subtype.ext (Prod.ext (by change (R : ℂ) = p' 1; exact p'.target.symm) (fg 1 (ta s).1).symm))
  clear_value Q pT tV; refine ⟨fp.trans (tl.trans ta.symm), hgg'.trans (hd1.trans ?_)⟩; rw [d_aP, d_aP]; exact (Path.Homotopic.refl _).hcomp
    (d_af (hd2.symm.trans (((Path.Homotopic.refl _).hcomp htV).trans (Path.Homotopic.trans_refl _))))
noncomputable def d_K (r x : ℝ) : ℝ := max 0 (min 1 ((2 * r - x) / r))
lemma d_aa {r x : ℝ} (hr : 0 < r) (hx : x ≤ r) : d_K r x = 1 := by rw [d_K, min_eq_left ((one_le_div hr).mpr (by linarith)), max_eq_right zero_le_one]
lemma d_as {r x : ℝ} (hr : 0 < r) (hx : 2 * r ≤ x) : d_K r x = 0 :=
  have h := div_nonpos_of_nonpos_of_nonneg (by linarith : 2 * r - x ≤ 0) hr.le
  by rw [d_K, min_eq_right (h.trans zero_le_one), max_eq_left h]
lemma d_bs {m : ℕ} {w : Fin m → ℂ} {r : ℝ} (c : ℂ) (hr : 0 < r) (sg : ℝ) (ha : ∀ v, r ≤ ‖v - c‖ → ‖v - c‖ ≤ 2 * r → v ∈ d_l w) {p2 p1 : d_l w} (Te et : Path p2 p1) (C : Path p1 p1) (het : ∀ t : I, (et t).1 = c - d_e * ((2 - t.1) * r : ℝ)) (hT : ∀ t : I, (Te t).1 = c + d_h (sg * d_K r ‖(et t).1 - c‖) * ((et t).1 - c)) (hC : ∀ a : I, (C a).1 = c + d_h (sg * a.1) * (-d_e * r)) : Te.Homotopic (et.trans C) := by
  let g : I × I → ℂ := fun ab => c + d_h (sg * ab.1.1) * (-d_e * ((2 - ab.2.1) * r : ℝ))
  have hm : ∀ ab, g ab ∈ d_l w := fun ab => by
    have hn : ‖g ab - c‖ = (2 - ab.2.1) * r := by
      dsimp [g]; rw [add_sub_cancel_left, norm_mul, d_q, one_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (by nlinarith [ab.2.2.2])]
    exact ha _ (hn ▸ by nlinarith [ab.2.2.2]) (hn ▸ by nlinarith [ab.2.2.1])
  refine d_ao ⟨fun ab => ⟨g ab, hm ab⟩, (by dsimp only [g]; have := d_2; fun_prop : Continuous g).subtype_mk _⟩ Te et C
    (fun t => Subtype.ext <| by
      rw [hT t, het t, d_x c (by nlinarith [t.2.2]), d_K,
        show (2 * r - (2 - t.1) * r) / r = t.1 by rw [div_eq_iff hr.ne']; ring, min_eq_right t.2.2, max_eq_right t.2.1]
      change c + _ = g (t, t); dsimp [g]; ring)
    (fun b => Subtype.ext (by change (et b).1 = g (0, b); simp [het b, g, d_z, sub_eq_add_neg]))
    (fun a => Subtype.ext (by change (C a).1 = g (a, 1); rw [hC a]; dsimp [g]; norm_num))
lemma d_bt (Sa : Finset ℂ) {s0 : ℂ} (hs0 : s0 ∈ Sa) {R D R' : ℝ} (hD : 0 < D) (hsp : ∀ a ∈ Sa, ∀ b ∈ Sa, a ≠ b → 8 * D ≤ |(a * (R : ℂ)).re - (b * (R : ℂ)).re|) (hmd : ∀ s ∈ Sa, ‖s * (R : ℂ)‖ + 4 * D ≤ R' / 4) : ∃ p : Path (-d_e * R') (s0 * R - d_e * (2 * D : ℝ)), ∀ t, ‖p t‖ ≤ R' ∧ (p t).im ≤ (s0 * R).im - D ∧ ∀ s ∈ Sa, 2 * D ≤ ‖p t - s * R‖ := by
  let c0 := s0 * (R : ℂ); have hR' : 0 < R' := by linarith [hmd s0 hs0, norm_nonneg c0]
  have hcr : |c0.re| ≤ R' / 4 := (Complex.abs_re_le_norm c0).trans (by linarith [hmd s0 hs0])
  have hsi : ∀ s ∈ Sa, |(s * (R : ℂ)).im| + 4 * D ≤ R' / 4 :=
    fun s hs => by linarith [Complex.abs_im_le_norm (s * R), hmd s hs]
  let z : ℂ := ⟨c0.re, -(R' / 2)⟩; let yt := c0.im - 2 * D; refine ⟨(⟨⟨fun t => d_a t.1 (-d_e * R') z, by fun_prop⟩, by simp [d_a], by simp [d_a]⟩ :
      Path (-d_e * R') z).trans ⟨⟨fun t => ⟨c0.re, (1 - t.1) * -(R' / 2) + t.1 * yt⟩,
      d_ah continuous_const (by fun_prop)⟩, by apply Complex.ext <;> simp [z], by apply Complex.ext <;> simp [yt, c0]⟩, fun t => ?_⟩
  rw [Path.trans_apply]; split_ifs with ht
  · set u : I := ⟨2 * t.1, by linarith [t.2.1], by linarith⟩
    have hi : (d_a u.1 (-d_e * R') z).im ≤ -(R' / 2) := by simp [d_a, z]; nlinarith [u.2.1, u.2.2]
    exact ⟨(d_Q u ..).trans (by
        have hz : ‖z‖ ≤ R' := (d_aC ..).trans (by rw [abs_neg, abs_of_pos (half_pos hR')]; linarith)
        have h0 : ‖-d_e * (R' : ℂ)‖ = R' := by simp [abs_of_pos hR']
        nlinarith [u.2.1, u.2.2]),
      show (d_a ..).im ≤ c0.im - D by linarith [(abs_le.mp (show |c0.im| ≤ R' / 4 - 4 * D by linarith [hsi s0 hs0])).1], fun s hs =>
        (show 2 * D ≤ -(d_a u.1 (-d_e * R') z - s * R).im by
          rw [Complex.sub_im]; linarith [(abs_le.mp (show |(s * (R : ℂ)).im| ≤ R' / 4 - 4 * D by linarith [hsi s hs])).1]).trans
          ((neg_le_abs _).trans (Complex.abs_im_le_norm _))⟩
  · set u : I := ⟨2 * t.1 - 1, by linarith, by linarith [t.2.2]⟩; set y := (1 - u.1) * -(R' / 2) + u.1 * yt
    have hci := abs_le.mp (by linarith [hsi s0 hs0] : |c0.im| ≤ R' / 4 - 4 * D)
    have hy : -(R' / 2) ≤ y ∧ y ≤ yt := d_ac u ⟨le_rfl, by dsimp [yt]; linarith⟩ ⟨by dsimp [yt]; linarith, le_rfl⟩
    refine ⟨(d_aC c0.re y).trans (by linarith [abs_le.mpr ⟨hy.1, by dsimp [yt] at hy; linarith⟩]),
      show y ≤ _ by dsimp [yt] at hy; linarith, fun s hs => ?_⟩
    by_cases h0 : s = s0
    · subst h0; exact (show 2 * D ≤ -(y - c0.im) by dsimp [yt] at hy; linarith).trans
        ((neg_le_abs _).trans (Complex.abs_im_le_norm (⟨c0.re, y⟩ - c0)))
    · exact (by linarith [hsp s0 hs0 s hs (Ne.symm h0)] : 2 * D ≤ |c0.re - (s * (R : ℂ)).re|).trans
        (Complex.abs_re_le_norm (⟨c0.re, y⟩ - s * R))
lemma d_bd {m : ℕ} {al bt : Fin m → ℂ} {D R R' : ℝ} (hD : 0 < D) (hR : 0 < R) (hR' : 0 < R') (hbD : ∀ j, ‖bt j‖ < D / 2) (hsa : ∀ i j, al i ≠ al j → 8 * D ≤ ‖al i * (R : ℂ) - al j * R‖) (haR : ∀ j, ‖al j * (R : ℂ)‖ + 4 * D ≤ R' / 4) (hAR : ∀ u : ℂ, ‖u‖ ≤ R → ∀ j, ‖al j * u + bt j‖ < 3 * R') {v0 : d_l fun j => al j * (R : ℂ) + bt j} (hv0 : v0.1 = -d_e * (3 * R' : ℝ)) {rh : Path (d_t al bt R v0) (d_t al bt R v0) → ℂ × ℂ} (hho : ∀ {a b}, a.Homotopic b → rh a = rh b) (hrf : rh (.refl _) = (0, 1)) (htr : ∀ a b, rh (a.trans b) = d_m (rh a) (rh b)) : let F := d_l fun j => al j * (R : ℂ) + bt j
    ∃ (ph : C(F, F)) (h0 : v0 = ph v0),
      (∀ v : F, (∀ s ∈ univ.image al, 2 * D ≤ ‖v.1 - s * R‖) → (ph v).1 = d_h (d_K R' ‖v.1‖) * v.1) ∧
      (∀ v : F, ∀ s ∈ univ.image al, ‖v.1 - s * R‖ ≤ 2 * D →
        (ph v).1 = s * R + d_h (-d_K D ‖v.1 - s * R‖) * (v.1 - s * R)) ∧
      ∀ g : Path v0 v0, rh (g.map (d_t al bt R).2) = rh (((g.map ph.2).cast h0 h0).map (d_t al bt R).2) := by
  intro F; let Sa := univ.image al; have hmd : ∀ s ∈ Sa, ‖s * (R : ℂ)‖ + 4 * D ≤ R' / 4 := fun s hs => by obtain ⟨j, -, rfl⟩ := mem_image.mp hs; exact haR j
  let pO : ℝ → ℂ → ℂ := fun a v => d_h (a * d_K R' ‖v‖) * v
  let pI : ℝ → ℂ → ℂ := fun a v => v + ∑ s ∈ Sa, (d_h (-a * d_K D ‖v - s * R‖) - 1) * (v - s * R)
  have hIb : ∀ a v, ∀ s0 ∈ Sa, ‖v - s0 * R‖ ≤ 2 * D →
      pI a v = s0 * R + d_h (-a * d_K D ‖v - s0 * R‖) * (v - s0 * R) := fun a v s0 hs0 hv => by
    dsimp [pI]; rw [sum_eq_single s0 (fun s hs ne => by
      obtain ⟨i, -, rfl⟩ := mem_image.mp hs0; obtain ⟨j, -, rfl⟩ := mem_image.mp hs; have := d_B (al i * R) v (al j * R); rw [norm_sub_rev _ v] at this
      simp [d_as hD (by linarith [hsa i j ne.symm]), d_z]) fun h => (h hs0).elim]; ring
  have hIo : ∀ a v, (∀ s ∈ Sa, 2 * D ≤ ‖v - s * R‖) → pI a v = v := fun a v h => by
    dsimp [pI]; rw [sum_eq_zero fun s hs => by simp [d_as hD (h s hs), d_z], add_zero]
  have hIi : ∀ a v, pI (-a) (pI a v) = v := fun a v => by
    by_cases hx : ∃ s ∈ Sa, ‖v - s * R‖ ≤ 2 * D
    · obtain ⟨s, hs, hv⟩ := hx; have h1 := hIb a v s hs hv; have hn : ‖pI a v - s * R‖ = ‖v - s * R‖ := by simp [h1, d_q]
      rw [hIb (-a) _ s hs (hn.symm ▸ hv), hn, h1, add_sub_cancel_left, ← mul_assoc, ← d_aQ]; simp [d_z]
    · push Not at hx; rw [hIo a v fun s hs => (hx s hs).le, hIo (-a) v fun s hs => (hx s hs).le]
  have hU : ∀ a v, ((R : ℂ) * d_h a, pO a (pI a v)) ∈ d_W al bt ↔ v ∈ F := fun a v =>
    d_3.trans <| forall_congr' fun j => by
      have hi : pI a (al j * R + bt j) = al j * R + d_h (-a) * bt j := by
        rw [hIb a _ (al j) (mem_image_of_mem _ (mem_univ _)) (by simp; linarith [hbD j]),
          add_sub_cancel_left, d_aa hD (by linarith [hbD j]), mul_one]
      have hn : ‖pI a (al j * R + bt j)‖ ≤ R' := by have := norm_add_le (al j * (R : ℂ)) (d_h (-a) * bt j); rw [hi]; rw [norm_mul (d_h _), d_q, one_mul] at this; linarith [haR j, hbD j]
      rw [← show pO a (pI a (al j * R + bt j)) = al j * (R * d_h a) + bt j by
        dsimp [pO]; rw [d_aa hR' hn, mul_one, hi, mul_add, ← mul_assoc (d_h a) (d_h (-a)), ← d_aQ, add_neg_cancel, d_z, one_mul]; ring]
      exact ⟨fun h e => h (e ▸ rfl), fun h e => h (by
        simpa [show ∀ x, pO (-a) (pO a x) = x from fun _ => by simp [pO, d_q, ← mul_assoc, ← d_aQ, d_z], hIi]
          using congr_arg (fun u => pI (-a) (pO (-a) u)) e)⟩
  have hv0n : ‖v0.1‖ = 3 * R' := by simp [hv0, abs_of_pos hR']
  have hv0f : ∀ a, pO a (pI a v0.1) = v0.1 := fun a => by
    rw [hIo a v0.1 fun s hs => by linarith [norm_sub_norm_le v0.1 (s * R), hmd s hs]]
    simp [pO, d_as hR' (by linarith : 2 * R' ≤ ‖v0.1‖), d_z]
  have hrc : ∀ r, Continuous (d_K r) := fun _ => by unfold d_K; fun_prop
  have hpc : Continuous fun av : ℝ × ℂ => pO av.1 (pI av.1 av.2) := by
    have := d_2; exact (by fun_prop : Continuous fun av : ℝ × ℂ => pO av.1 av.2).comp
      (continuous_fst.prodMk (by fun_prop : Continuous fun av : ℝ × ℂ => pI av.1 av.2))
  have hpm : ∀ v : F, pO 1 (pI 1 v.1) ∈ F := fun v => by have h := (hU 1 v.1).mpr v.2; rwa [d_R, mul_one, d_3] at h
  let ph : C(F, F) := ⟨fun v => ⟨pO 1 (pI 1 v.1), hpm v⟩, (hpc.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk hpm⟩
  refine ⟨ph, Subtype.ext (hv0f 1).symm, fun v h => by change pO 1 (pI 1 v.1) = _; simp [pO, hIo 1 v.1 h],
    fun v s hs hv => by
      have hi := hIb 1 v.1 s hs hv; have hn : ‖pI 1 v.1‖ ≤ R' := by
        have := norm_add_le (pI 1 v.1 - s * R) (s * R); rw [sub_add_cancel, show ‖pI 1 v.1 - s * R‖ = ‖v.1 - s * R‖ by simp [hi, d_q]] at this; linarith [hmd s hs]
      change pO 1 (pI 1 v.1) = _; dsimp [pO]; rw [d_aa hR' hn, mul_one, d_R, one_mul, hi]; simp, fun g => ?_⟩
  let eR := d_t al bt R; have huo : ∀ u : ℂ, ‖u‖ ≤ R → (u, v0.1) ∈ d_W al bt :=
    fun u hu => d_3.mpr fun j e => ((hAR u hu j).trans_eq hv0n.symm).ne (congr_arg norm e).symm
  let Li : Path (eR v0) (eR v0) := ⟨⟨fun a => ⟨(R * d_h a.1, v0.1), huo _ (by simp [d_q, abs_of_pos hR])⟩,
    by have := d_2; fun_prop⟩, Subtype.ext (by simp [eR, d_t, d_z]), Subtype.ext (by simp [eR, d_t, d_R])⟩
  have hLn : rh Li = (0, 1) := by
    let Qn : C(I × I, d_W al bt) := ⟨fun as => ⟨(((1 - as.2.1) * R : ℝ) * d_h as.1.1, v0.1), huo _ <| by
      rw [norm_mul, d_q, mul_one, Complex.norm_real, Real.norm_of_nonneg (by nlinarith [as.2.2.2])]; nlinarith [as.2.2.1]⟩,
      by have := d_2; fun_prop⟩
    let rd : Path (eR v0) ⟨(0, v0.1), huo 0 (by simp [hR.le])⟩ := ⟨⟨fun s => Qn (0, s), by fun_prop⟩,
      Subtype.ext (by simp [Qn, eR, d_t, d_z]), Subtype.ext (by simp [Qn])⟩
    rw [hho ((d_af ((d_9 Qn rd (.refl _) Li rd (fun _ => rfl) (fun _ => Subtype.ext (by simp [Qn]))
      (fun _ => Subtype.ext (by simp [Qn, Li])) (fun _ => Subtype.ext (by simp [Qn, rd, d_z, d_R]))).symm.trans
      (Path.Homotopic.trans_refl rd))).trans (Path.Homotopic.trans_symm rd)), hrf]
  have hsq := hho <| d_9 ⟨fun ab => ⟨(R * d_h ab.1.1, pO ab.1.1 (pI ab.1.1 (g ab.2).1)), (hU ..).mpr (g ab.2).2⟩,
      ((by have := d_2; fun_prop : Continuous fun ab : I × I => (R : ℂ) * d_h ab.1.1).prodMk
        (hpc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp (g.continuous.comp continuous_snd))))).subtype_mk _⟩ (g.map eR.2) Li Li
    (((g.map ph.2).cast (Subtype.ext (hv0f 1).symm) (Subtype.ext (hv0f 1).symm)).map eR.2)
    (fun b => Subtype.ext (Prod.ext (by change (R : ℂ) = R * d_h 0; simp [d_z]) (by change (g b).1 = pO 0 (pI 0 (g b).1); simp [pO, pI, d_z])))
    (fun _ => Subtype.ext (Prod.ext rfl (by change v0.1 = pO _ (pI _ (g 1).1); rw [g.target, hv0f])))
    (fun _ => Subtype.ext (Prod.ext rfl (by change v0.1 = pO _ (pI _ (g 0).1); rw [g.source, hv0f])))
    (fun _ => Subtype.ext (Prod.ext (by change (R : ℂ) = R * d_h 1; simp [d_R]) rfl))
  rw [htr, htr, hLn] at hsq; obtain ⟨e1, e2⟩ := Prod.mk.inj hsq; exact Prod.ext (by simpa [d_m] using e1) (by simpa [d_m] using e2)
lemma d_aN {B : ℂ} {g n : ℂ × ℂ} (h : let u := d_m (B, -1) (d_D n); g = d_m u (d_m g (d_D u))) :
    (g = n ∧ g.2 = 1 → g = (0, 1)) ∧ ((g = n ∨ n = (0, 1)) ∧ g.2 = -1 → g = (B, -1)) := by
  have h1 := (Prod.mk.inj h).1; dsimp only [d_m, d_D] at h1; refine ⟨fun ⟨e, h2⟩ => ?_, fun ⟨e, h2⟩ => ?_⟩
  · subst e; rw [h2] at h1; exact Prod.ext ((mul_eq_zero.mp (show (2 : ℂ) * g.1 = 0 by linear_combination h1)).resolve_left two_ne_zero) h2
  · rcases e with rfl | rfl <;> (rw [h2] at h1; exact Prod.ext (sub_eq_zero.mp
      ((mul_eq_zero.mp (show (2 : ℂ) * (g.1 - B) = 0 by linear_combination h1)).resolve_left two_ne_zero)) h2)
lemma d_be {m : ℕ} {al bt : Fin m → ℂ} {D R r0 : ℝ} {B : ℂ} (hD : 0 < D) (hr0 : 0 < r0) (hrD : r0 ≤ D / 8) (hbD : ∀ k, ‖bt k‖ < D / 2) (hsa : ∀ i k, al i ≠ al k → 8 * D ≤ ‖al i * (R : ℂ) - al k * R‖) (hsr : ∀ i k, i ≠ k → 4 * r0 ≤ |(al i * (R : ℂ) + bt i).re - (al k * R + bt k).re|) (hcd : ∀ s, #(univ.filter fun k => al k = s) ≤ 2) {v0 : d_l fun k => al k * (R : ℂ) + bt k} {rR : Path v0 v0 → ℂ × ℂ} (hho : ∀ {a b}, a.Homotopic b → rR a = rR b) (hs2 : ∀ g, (rR g).2 = (-1 : ℂ) ^ d_f (g.map (d_t al bt R).2)) (j : Fin m) {q1 : d_l fun k => al k * (R : ℂ) + bt k} (hq1 : q1.1 = al j * R - d_e * D) (po : Path v0 q1) (hpi : ∀ t, (po t).1.im < (al j * (R : ℂ) + bt j).im) (Ci : Path q1 q1) (hCi : ∀ a, (Ci a).1 = al j * R + (-d_e * D) * d_h a.1) (hm : ∀ lm : Path q1 q1, (∀ t, ‖(lm t).1 - al j * R‖ ≤ D) → let u := d_m (B, -1) (d_D (rR (po.trans (Ci.trans po.symm))))
      let L := po.trans (lm.trans po.symm); rR L = d_m u (d_m (rR L) (d_D u))) :
    ∃ st : Path v0 _, (∀ t, (st t).1.im < (al j * (R : ℂ) + bt j).im) ∧
      rR (st.trans ((d_U hr0 hsr j).trans st.symm)) = (B, -1) := by
  let w := fun k => al k * (R : ℂ) + bt k; let c0 := al j * (R : ℂ)
  let ci := d_U hr0 hsr j; let nu := po.trans (Ci.trans po.symm); have hnm := d_aN (hm Ci fun t => by simp [hCi, d_q, abs_of_pos hD])
  have hns : (rR nu).2 = (-1 : ℂ) ^ (#(univ.filter fun k => al k = al j) : ℤ) := by
    have hnb : ∀ k, al k ≠ al j → 7 * D ≤ ‖c0 - w k‖ := fun k ne => by
      have := d_B c0 (w k) (al k * R); simp only [w, add_sub_cancel_left] at this; linarith [hsa j k ne.symm, hbD k]
    rw [hs2, d_aL po c0 hD (fun k => by
        by_cases h : al k = al j; · simp [c0, h]; linarith [hbD k]
        · linarith [hnb k h]) Ci hCi,
      show (univ.filter fun k => ‖c0 - w k‖ < D) = univ.filter fun k => al k = al j by
        ext k; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => by_contra fun ne => by linarith [hnb k ne], fun h => by simp [w, c0, h]; linarith [hbD k]⟩]
  have hciD : ∀ t, ‖(ci t).1 - c0‖ ≤ D := fun t => by
    change ‖w j + _ * d_h t.1 - c0‖ ≤ D; rw [show w j + (-d_e * r0) * d_h t.1 - c0 =
      bt j + (-d_e * r0) * d_h t.1 by dsimp [w, c0]; ring]
    exact (norm_add_le ..).trans (by simp [d_q, abs_of_pos hr0]; linarith [hbD j])
  have hfc : ∀ v : ℂ, ‖v - c0‖ ≤ D → (∀ k, al k = al j → v ≠ w k) → v ∈ d_l w := fun v hv hl k hk => by
    by_cases h : al k = al j; · exact hl k h hk
    · have := d_B (al k * R) (w k) c0; rw [show al k * R - w k = -bt k by simp [w], norm_neg, ← hk] at this
      linarith [hsa k j h, hbD k]
  have hbi := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt (hbD j)); have hbr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt (hbD j)); have : 0 < #(univ.filter fun k => al k = al j) := card_pos.mpr ⟨j, by simp⟩
  rcases (show #(univ.filter fun k => al k = al j) = 1 ∨ #(univ.filter fun k => al k = al j) = 2 by
      have := hcd (al j); omega) with hc1 | hc2
  · have hQ : ∀ sa : I × I, d_a sa.1.1 (Ci sa.2).1 (ci sa.2).1 ∈ d_l w := fun ⟨s, a⟩ => hfc _
      (by rw [d_6]; exact (d_Q s ..).trans
            (by rw [show ‖(Ci a).1 - c0‖ = D by rw [hCi, add_sub_cancel_left, norm_mul, d_q, mul_one]; simp [abs_of_pos hD]]; nlinarith [s.2.1, s.2.2, hciD a]))
      fun k hk e => by
        obtain ⟨x, hx⟩ := card_eq_one.mp hc1; obtain rfl : k = j := (mem_singleton.mp (hx ▸ mem_filter.mpr ⟨mem_univ k, hk⟩)).trans
          (mem_singleton.mp (hx ▸ mem_filter.mpr ⟨mem_univ j, rfl⟩)).symm
        have hn := congr_arg norm (show ((1 - s.1 : ℝ) : ℂ) * -bt k =
            d_e * ((1 - s.1) * D + s.1 * r0 : ℝ) * d_h a.1 by
          have h0 : (1 - (s.1 : ℂ)) * (al k * R + (-d_e * D) * d_h a.1) + (s.1 : ℂ) * (al k * R + bt k + (-d_e * r0) * d_h a.1) - (al k * R + bt k) = 0 := by simpa [d_a, hCi, ci, d_U, d_aS, w, c0] using sub_eq_zero.mpr e
          push_cast; linear_combination h0)
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr s.2.2), norm_neg, Complex.norm_I,
          one_mul, d_q, mul_one, Real.norm_of_nonneg (by nlinarith [s.2.1, s.2.2] : 0 ≤ (1 - s.1) * D + s.1 * r0)] at hn
        nlinarith [mul_le_mul_of_nonneg_left (hbD k).le (sub_nonneg.mpr s.2.2), s.2.1, s.2.2]
    let sb : Path q1 ⟨w j - d_e * r0, _⟩ := d_s q1 ⟨w j - d_e * r0, fun k h => d_J hr0 hsr j k (h ▸ ⟨rfl, le_rfl⟩)⟩ fun s => by simpa [Ci.source, ci.source] using hQ (s, 0)
    have hsq := d_9 ⟨fun sa => ⟨_, hQ sa⟩, by have := Ci.continuous; have := ci.continuous; fun_prop⟩ Ci sb sb ci
      (fun _ => Subtype.ext (by simp [d_a]))
      (fun s => Subtype.ext (by change d_a s.1 q1.1 _ = d_a s.1 (Ci 1).1 (ci 1).1; rw [Ci.target, ci.target]))
      (fun s => Subtype.ext (by change d_a s.1 q1.1 _ = d_a s.1 (Ci 0).1 (ci 0).1; rw [Ci.source, ci.source]))
      (fun _ => Subtype.ext (by simp [d_a]))
    exact ⟨po.trans sb, fun t => by rw [Path.trans_apply]; split_ifs; · exact hpi _
                                    exact (fun s : I => show (sb s).1.im < _ by change (d_a s.1 q1.1 _).im < _; simp [d_a, hq1, w]; nlinarith [s.2.1, s.2.2]) _,
      (hho (d_aj po sb ci)).symm.trans ((hho ((Path.Homotopic.refl po).hcomp (((d_af hsq).trans
        (Path.Homotopic.trans_assoc sb ci sb.symm)).hcomp (.refl po.symm)))).symm.trans
        (hnm.2 ⟨Or.inl rfl, by change (rR nu).2 = -1; simp [hns, hc1]⟩))⟩
  · have hbx : ∀ y : ℝ, |y - c0.im| ≤ 3 * D / 4 → ‖(⟨(w j).re, y⟩ : ℂ) - c0‖ ≤ D := fun y hy => by
      rw [← sq_le_sq₀ (norm_nonneg _) hD.le, Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im, show (w j).re - c0.re = (bt j).re by simp [w, c0]]
      nlinarith [abs_le.mp hy]
    let z3 : ℂ := ⟨(w j).re, c0.im - 3 * D / 4⟩; have h1d : ∀ s : I, ‖d_a s.1 q1.1 z3 - c0‖ ≤ D := fun s => by
      rw [d_6]; exact (d_Q s ..).trans (by
        have := hbx z3.im (by change |c0.im - 3 * D / 4 - c0.im| ≤ _; rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_pos (by linarith)])
        rw [hq1, d_x c0 hD.le]; nlinarith [s.2.1, s.2.2])
    have h1F : ∀ s : I, d_a s.1 q1.1 z3 ∈ d_l w := fun s => hfc _ (h1d s) fun k hk e => by
      have hi : (1 - s.1) * (c0.im - D) + s.1 * (c0.im - 3 * D / 4) = c0.im + (bt k).im := by simpa [d_a, hq1, z3, w, c0, hk] using congr_arg Complex.im e
      nlinarith [s.2.1, s.2.2, (neg_le_abs (bt k).im).trans (Complex.abs_im_le_norm (bt k)), hbD k]
    have h2d : ∀ s : I, ‖(⟨(w j).re, (1 - s.1) * z3.im + s.1 * ((w j).im - r0)⟩ : ℂ) - c0‖ ≤ D := fun s =>
      hbx _ (abs_le.mpr (by simp only [z3, w, c0, Complex.add_im]; constructor <;> nlinarith [s.2.1, s.2.2]))
    let sb : Path q1 ⟨w j - d_e * r0, fun k h => d_J hr0 hsr j k (h ▸ ⟨rfl, le_rfl⟩)⟩ := (d_s q1 ⟨z3, by simpa [d_a] using h1F 1⟩ h1F).trans
      ⟨⟨fun s => ⟨_, hfc _ (h2d s) fun k _ e => by
        by_cases h : k = j; · subst h; have hi := congr_arg Complex.im e; simp [z3, w, c0] at hi; nlinarith [s.2.1, s.2.2]
        · have := hsr k j h; rw [← congr_arg Complex.re e, sub_self, abs_zero] at this; linarith⟩,
        (d_ah continuous_const (by fun_prop)).subtype_mk _⟩, Subtype.ext (by simp [z3]),
        Subtype.ext (Complex.ext (by simp) (by simp))⟩
    have hsbD : ∀ t, ‖(sb t).1 - c0‖ ≤ D := fun t => by rw [Path.trans_apply]; split_ifs <;> [exact h1d _; exact h2d _]
    let lm := sb.trans (ci.trans sb.symm); refine ⟨po.trans sb, fun t => ?_, (hho (d_aj po sb ci)).symm.trans <| (d_aN (hm lm fun t => by
        simp only [lm, Path.trans_apply]; split_ifs; exacts [hsbD _, hciD _, hsbD _])).2
      ⟨Or.inr (hnm.1 ⟨rfl, by change (rR nu).2 = 1; norm_num [hns, hc2]⟩), by rw [hho (d_aj po sb ci), hs2, d_a3 hr0 hsr j]; norm_num⟩⟩
    rw [Path.trans_apply]; split_ifs; · exact hpi _
    dsimp only [sb]; rw [Path.trans_apply]; split_ifs
    · exact (fun s : I => show (d_a s.1 q1.1 z3).im < _ by simp [d_a, hq1, z3, w, c0]; nlinarith [s.2.1, s.2.2]) _
    · exact (fun s : I => show (1 - s.1) * z3.im + s.1 * ((w j).im - r0) < (w j).im by dsimp [z3, w, c0]; nlinarith [s.2.1, s.2.2]) _
lemma d_bu {X : Type*} [TopologicalSpace X] {v u q2 q1 : X} {eo eo' : Path v u} {Co : Path u u} {pd : Path u q2} {ei ei' : Path q2 q1} {Ci : Path q1 q1} (h1 : eo'.Homotopic (eo.trans Co)) (h2 : ei'.Homotopic (ei.trans Ci.symm)) : (eo'.trans (pd.trans ei')).Homotopic (((eo.trans (Co.trans eo.symm)).trans ((eo.trans (pd.trans ei)).trans (Ci.trans (eo.trans (pd.trans ei)).symm)).symm).trans (eo.trans (pd.trans ei))) := by
  let po := eo.trans (pd.trans ei); let Go := eo.trans (Co.trans eo.symm); let nu := po.trans (Ci.trans po.symm); have hns : nu.symm.Homotopic (po.trans (Ci.symm.trans po.symm)) := by
    dsimp [nu]; rw [Path.trans_symm, Path.trans_symm, Path.symm_symm]; exact Path.Homotopic.trans_assoc ..
  exact ((((h1.trans (d_a0 eo Co)).hcomp ((Path.Homotopic.refl pd).hcomp h2)).trans
    (Path.Homotopic.trans_assoc Go eo _)).trans ((Path.Homotopic.refl Go).hcomp
      ((((Path.Homotopic.refl eo).hcomp (Path.Homotopic.trans_assoc pd ei Ci.symm).symm).trans
        (Path.Homotopic.trans_assoc eo _ Ci.symm).symm).trans
          ((d_a0 po Ci.symm).trans (hns.symm.hcomp (.refl po)))))).trans (Path.Homotopic.trans_assoc Go nu.symm po).symm
lemma d_bv {X : Type*} [TopologicalSpace X] {v0 q1 : X} {ph : C(X, X)} (hv0 : v0 = ph v0) (hq1 : q1 = ph q1) {Go nu : Path v0 v0} {po : Path v0 q1} {lm : Path q1 q1} (hlm : ∀ t, ph (lm t) = lm t) (hpot : ((po.map ph.2).cast hv0 hq1).Homotopic ((Go.trans nu.symm).trans po)) {rR : Path v0 v0 → ℂ × ℂ} (hRh : ∀ {a b}, a.Homotopic b → rR a = rR b) (hRt : ∀ a b, rR (a.trans b) = d_m (rR a) (rR b)) (hRs : ∀ g, rR g.symm = d_D (rR g)) (hpi : ∀ g : Path v0 v0, rR g = rR ((g.map ph.2).cast hv0 hv0)) {B : ℂ} (hGo : rR Go = (B, -1)) : let u := d_m (B, -1) (d_D (rR nu)); let L := po.trans (lm.trans po.symm)
    rR L = d_m u (d_m (rR L) (d_D u)) := by
  intro u L; have heq : (L.map ph.2).cast hv0 hv0 = ((po.map ph.2).cast hv0 hq1).trans (lm.trans ((po.map ph.2).cast hv0 hq1).symm) :=
    Path.ext <| funext fun t => by
      change ph ((po.trans (lm.trans po.symm)) t) = _; rw [Path.trans_apply, Path.trans_apply]; split_ifs; · rfl
      rw [Path.trans_apply, Path.trans_apply]; split_ifs <;> [exact hlm _; rfl]
  conv_lhs => rw [hpi L, heq, hRh (d_bo (Go.trans nu.symm) po _ lm hpot), hRt, hRt, hRt,
    hRs (Go.trans nu.symm), hRt, hRs nu, hGo]
lemma d_bw {m : ℕ} {al bt : Fin m → ℂ} {D R R' r0 : ℝ} {B : ℂ} (hD : 0 < D) (hR' : 0 < R') (hr0 : 0 < r0) (hrD : r0 ≤ D / 8) (hbD : ∀ j, ‖bt j‖ < D / 2) (hsar : ∀ i j, al i ≠ al j → 8 * D ≤ |(al i * (R : ℂ)).re - (al j * R).re|) (hsa : ∀ i j, al i ≠ al j → 8 * D ≤ ‖al i * (R : ℂ) - al j * R‖) (hsr : ∀ i k, i ≠ k → 4 * r0 ≤ |(al i * (R : ℂ) + bt i).re - (al k * R + bt k).re|) (hcd : ∀ s, #(univ.filter fun j => al j = s) ≤ 2) (hSm : ∀ s ∈ univ.image al, ‖s * (R : ℂ)‖ + 4 * D ≤ R' / 4) {v0 u1 : d_l fun j => al j * (R : ℂ) + bt j} (hu1 : u1.1 = 0 - d_e * R') {eo : Path v0 u1} (heoi : ∀ t k, (eo t).1.im < (al k * (R : ℂ) + bt k).im) {Co : Path u1 u1} {ph : C(d_l fun j => al j * (R : ℂ) + bt j, d_l fun j => al j * (R : ℂ) + bt j)} (hv0f : v0 = ph v0) (hu1f : u1 = ph u1) (hpo : ∀ v, (∀ s ∈ univ.image al, 2 * D ≤ ‖v.1 - s * R‖) → (ph v).1 = d_h (d_K R' ‖v.1‖) * v.1) (hpb : ∀ v, ∀ s ∈ univ.image al, ‖v.1 - s * R‖ ≤ 2 * D → (ph v).1 = s * R + d_h (-d_K D ‖v.1 - s * R‖) * (v.1 - s * R)) (heot : ((eo.map ph.2).cast hv0f hu1f).Homotopic (eo.trans Co)) {rR : Path v0 v0 → ℂ × ℂ} (hRh : ∀ {a b}, a.Homotopic b → rR a = rR b) (hRt : ∀ a b, rR (a.trans b) = d_m (rR a) (rR b)) (hRs : ∀ g, rR g.symm = d_D (rR g)) (hR2 : ∀ g, (rR g).2 = (-1 : ℂ) ^ d_f (g.map (d_t al bt R).2)) (hpi : ∀ g : Path v0 v0, rR g = rR ((g.map ph.2).cast hv0f hv0f)) (hGo : rR (eo.trans (Co.trans eo.symm)) = (B, -1)) (j : Fin m) : ∃ st : Path v0 _, (∀ t, (st t).1.im < (al j * (R : ℂ) + bt j).im) ∧ rR (st.trans ((d_U hr0 hsr j).trans st.symm)) = (B, -1) := by
  let w : Fin m → ℂ := fun k => al k * R + bt k; let Go := eo.trans (Co.trans eo.symm)
  let c0 := al j * (R : ℂ); have hs0 : al j ∈ univ.image al := mem_image_of_mem _ (mem_univ j); obtain ⟨pd, hpd⟩ := d_bt (univ.image al) hs0 hD (fun a ha b hb ne => by
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha; obtain ⟨k, -, rfl⟩ := mem_image.mp hb; exact hsar i k ne) hSm
  have hai : ∀ v, D ≤ ‖v - c0‖ → ‖v - c0‖ ≤ 2 * D → v ∈ d_l w := fun v h1 h2 k e => by
    rw [e] at h1 h2; by_cases h : al k = al j; · simp [w, c0, h] at h1; linarith [hbD k]
    · have := d_B (al k * R) (w k) c0; rw [show al k * R - w k = -bt k by simp [w], norm_neg] at this
      linarith [hsa k j h, hbD k]
  let q2 : d_l w := ⟨c0 - d_e * (2 * D : ℝ), hai _ (by rw [d_x c0 (by linarith)]; linarith) (d_x c0 (by linarith)).le⟩
  let q1 : d_l w := ⟨c0 - d_e * D, hai _ (d_x c0 hD.le).ge (by rw [d_x c0 hD.le]; linarith)⟩
  let ei : Path q2 q1 := d_aK (w := w) c0 (2 * D) D fun y h1 h2 => hai _
    (by rw [d_x c0 (by linarith [min_eq_right (by linarith : D ≤ 2 * D)])]; linarith [min_eq_right (by linarith : D ≤ 2 * D)])
    (by rw [d_x c0 (by linarith [min_eq_right (by linarith : D ≤ 2 * D)])]; linarith [max_eq_left (by linarith : D ≤ 2 * D)])
  let pdF : Path u1 q2 := ⟨⟨fun t => ⟨pd t, fun k e => by
    have := (hpd t).2.2 (al k) (mem_image_of_mem _ (mem_univ k)); rw [e] at this; simp at this; linarith [hbD k]⟩,
    pd.continuous.subtype_mk _⟩, Subtype.ext (by change pd 0 = u1.1; simp [pd.source, hu1]), Subtype.ext pd.target⟩
  let Ci : Path q1 q1 := d_aS (w := w) c0 D fun v h => hai v (by rw [h, abs_of_pos hD]) (by rw [h, abs_of_pos hD]; linarith)
  have hq1 : q1.1 = c0 - d_e * D := rfl; have hpD : ∀ v : d_l w, ‖v.1 - c0‖ ≤ D → (ph v).1 = v.1 := fun v hv => by
    rw [hpb v (al j) hs0 (by linarith), d_aa hD hv, d_a7, d_R, inv_one, one_mul, add_sub_cancel]
  have hq1f : q1 = ph q1 := (Subtype.ext (hpD _ (d_x c0 hD.le).le)).symm; have hpdf : ∀ t, ph (pdF t) = pdF t := fun t => Subtype.ext <| by
    rw [hpo _ (hpd t).2.2, d_aa hR' (show ‖(pdF t).1‖ ≤ R' from (hpd t).1), d_R, one_mul]
  have hq2f : q2 = ph q2 := by have h := hpdf 1; rw [pdF.target] at h; exact h.symm
  have hei : ∀ t : I, (ei t).1 = c0 - d_e * ((2 - t.1) * D : ℝ) :=
    fun _ => by change c0 - d_e * _ = _; congr 2; push_cast; ring
  have hCis : ∀ a : I, (Ci.symm a).1 = c0 + d_h (-1 * a.1) * (-d_e * D) :=
    fun a => by change c0 + _ * d_h (1 - a.1) = _; rw [neg_one_mul, sub_eq_add_neg, d_aQ, d_R]; ring
  have hCi0 : ∀ t : I, (Ci t).1 = c0 + (-d_e * D) * d_h t.1 := fun _ => rfl
  have hpd1 : ∀ t, (pdF t).1.im ≤ c0.im - D := fun t => (hpd t).2.1
  clear_value pdF ei Ci q1 q2; have heip : ∀ t : I, (ph (ei t)).1 = c0 + d_h (-1 * d_K D ‖(ei t).1 - c0‖) * ((ei t).1 - c0) := fun t => by
    have hn : ‖(ei t).1 - c0‖ = (2 - t.1) * D := by rw [hei]; exact d_x c0 (by nlinarith [t.2.2, hD])
    rw [hpb (ei t) (al j) hs0 (by rw [hn]; nlinarith [t.2.1, hD]), neg_one_mul]
  have hti := d_bs c0 hD (-1) hai ((ei.map ph.2).cast hq2f hq1f) ei Ci.symm hei heip hCis
  let po := eo.trans (pdF.trans ei); let nu := po.trans (Ci.trans po.symm); have hpoi : ∀ t, (po t).1.im < (w j).im := fun t => by
    have hcD : c0.im - D < (w j).im :=
      by simp [w, c0]; linarith [(neg_le_abs (bt j).im).trans (Complex.abs_im_le_norm (bt j)), hbD j]
    rw [Path.trans_apply]; split_ifs; · exact heoi _ j
    · rw [Path.trans_apply]; split_ifs; · exact (hpd1 _).trans_lt hcD
      · exact (fun s : I => show (ei s).1.im < (w j).im by rw [hei]; simp [d_e]; nlinarith [s.2.2, hD, hcD]) _
  have hpot : ((po.map ph.2).cast hv0f hq1f).Homotopic ((Go.trans nu.symm).trans po) := by
    rw [show (po.map ph.2).cast hv0f hq1f = ((eo.map ph.2).cast hv0f hu1f).trans (pdF.trans ((ei.map ph.2).cast hq2f hq1f))
      from Path.ext <| funext fun t => by
        change ph ((eo.trans (pdF.trans ei)) t) = _; rw [Path.trans_apply, Path.trans_apply]; split_ifs; · rfl
        rw [Path.trans_apply, Path.trans_apply]; split_ifs <;> [exact hpdf _; rfl]]
    exact d_bu heot hti
  exact d_be hD hr0 hrD hbD hsa hsr hcd hRh hR2 j hq1 po hpoi Ci hCi0 fun lm hlm =>
    d_bv hv0f hq1f (fun t => Subtype.ext (hpD _ (hlm t))) hpot hRh hRt hRs hpi hGo
theorem dimH1Neg_eq_zero_of_mult_le_three
    {d : ℕ} (hd : 4 ≤ d) (heven : Even d) (a : Fin d → (Fin 3 → ℂ)) (ha : IsEssArr a)
    (h3 : ∀ p : z_P2, OMA.S_arxiv_1803_05386.mult a p ≤ 3) :
    OMA.S_arxiv_1803_05386.dimH1Neg a = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0); have hodd : Odd m := let ⟨k, hk⟩ := heven; ⟨k - 1, by omega⟩
  obtain ⟨al, bt, har, hbr, hcd, hdeq⟩ := d_a5 a ha h3; rw [hdeq]; by_contra hdim
  generalize hDd : (2 * (1 + ∑ j, ‖bt j‖) : ℝ) = D; let Am : ℝ := 1 + ∑ j, ‖al j‖; have hD : 0 < D := by rw [← hDd]; linarith [sum_nonneg fun (j : Fin m) (_ : j ∈ univ) => norm_nonneg (bt j)]
  have hbD : ∀ j, ‖bt j‖ < D / 2 :=
    fun j => by rw [← hDd]; linarith [single_le_sum (f := fun k => ‖bt k‖) (fun _ _ => norm_nonneg _) (mem_univ j)]
  clear hDd; have hAm : 0 < Am := by linarith [sum_nonneg fun (j : Fin m) (_ : j ∈ univ) => norm_nonneg (al j)]
  have hAl : ∀ j, ‖al j‖ < Am :=
    fun j => by linarith [single_le_sum (f := fun k => ‖al k‖) (fun _ _ => norm_nonneg _) (mem_univ j)]
  obtain ⟨R, hR, hsar⟩ : ∃ R : ℝ, 0 < R ∧ ∀ i j, al i ≠ al j → 8 * D ≤ |(al i * (R : ℂ)).re - (al j * R).re| := by
    by_cases hP : Nonempty {p : Fin m × Fin m // al p.1 ≠ al p.2}
    · obtain ⟨s, hs, hl⟩ := d_8 (fun p : {p : Fin m × Fin m // al p.1 ≠ al p.2} => |(al p.1.1).re - (al p.1.2).re|)
        continuous_of_discreteTopology fun p => abs_pos.mpr (sub_ne_zero.mpr (har _ _ p.2))
      refine ⟨8 * D / s, div_pos (by linarith) hs, fun i j h => ?_⟩
      simpa [← sub_mul, _root_.abs_mul, abs_of_pos (div_pos (by linarith : 0 < 8 * D) hs),
        mul_div_cancel₀ _ hs.ne'] using mul_le_mul_of_nonneg_right (hl ⟨(i, j), h⟩) (div_nonneg (by linarith) hs.le)
    · exact ⟨1, one_pos, fun i j h => (hP ⟨⟨(i, j), h⟩⟩).elim⟩
  have hsa : ∀ i j, al i ≠ al j → 8 * D ≤ ‖al i * (R : ℂ) - al j * R‖ :=
    fun i j h => (hsar i j h).trans (Complex.abs_re_le_norm (al i * R - al j * R))
  generalize hR'd : (20 * (Am * R + D + 1) : ℝ) = R'; have hR' : 0 < R' := by rw [← hR'd]; nlinarith
  let w : Fin m → ℂ := fun j => al j * R + bt j
  have hwr : ∀ i j, i ≠ j → (w i).re ≠ (w j).re := fun i j hij e => by
    by_cases h : al i = al j; · exact hbr i j hij h (by simpa [w, h] using e)
    have h1 := hsar i j h; simp only [w, Complex.add_re] at e; obtain ⟨a1, a2⟩ := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt (hbD i)); obtain ⟨b1, b2⟩ := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt (hbD j)); rw [show (al i * (R : ℂ)).re - (al j * R).re = (bt j).re - (bt i).re by linarith] at h1
    linarith [(abs_le.mpr ⟨by linarith, by linarith⟩ : |(bt j).re - (bt i).re| ≤ D)]
  have haR : ∀ j, ‖al j * (R : ℂ)‖ < Am * R := fun j => by
    simpa [abs_of_pos hR] using mul_lt_mul_of_pos_right (hAl j) hR
  have hwR : ∀ j, ‖w j‖ < R' / 2 := fun j => by rw [← hR'd]; linarith [norm_add_le (al j * (R : ℂ)) (bt j), haR j, hbD j]
  have hv0i : ∀ k, (0 - d_e * (3 * R' : ℝ)).im < (w k).im :=
    fun k => by simp; linarith [(neg_le_abs (w k).im).trans (Complex.abs_im_le_norm (w k)), hwR k]
  have hyF : ∀ y ≥ R', 0 - d_e * (y : ℂ) ∈ d_l w := fun y hy k hk =>
    ((hwR k).trans (show R' / 2 < y by linarith)).ne (by rw [← hk]; simp [abs_of_pos (hR'.trans_le hy)])
  let v0 : d_l w := ⟨0 - d_e * (3 * R' : ℝ), hyF _ (by linarith)⟩; have : Nonempty {p : Fin m × Fin m // p.1 ≠ p.2} := ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩⟩
  obtain ⟨sm, hsm, hsl⟩ := d_8 (fun p : {p : Fin m × Fin m // p.1 ≠ p.2} => |(w p.1.1).re - (w p.1.2).re|)
    continuous_of_discreteTopology fun p => abs_pos.mpr (sub_ne_zero.mpr (hwr _ _ p.2))
  let r0 := min (D / 8) (sm / 4); have hr0 : 0 < r0 := lt_min (by linarith) (by linarith); have hrD : r0 ≤ D / 8 := min_le_left ..; have hsr : ∀ i k, i ≠ k → 4 * r0 ≤ |(w i).re - (w k).re| :=
    fun i k h => by linarith [hsl ⟨(i, k), h⟩, min_le_right (D / 8) (sm / 4)]
  let eR := d_t al bt R; obtain ⟨rh, hrh, hrr, hrt, hrs, hr2, hrn⟩ := d_a8 hodd al bt (eR v0)
    ⟨_, d_a3 hr0 hsr ⟨0, by omega⟩ (d_j hv0i (d_J hr0 hsr _))⟩ hdim
  let rR : Path v0 v0 → ℂ × ℂ := fun g => rh (g.map eR.2)
  have hRh : ∀ {a b}, a.Homotopic b → rR a = rR b := fun h => hrh (d_bg eR.2 h)
  have hRt : ∀ a b, rR (a.trans b) = d_m (rR a) (rR b) := fun a b => by dsimp [rR]; rw [d_aP, hrt]
  let Sa := univ.image al; have hSm : ∀ s ∈ Sa, ‖s * (R : ℂ)‖ + 4 * D ≤ R' / 4 := fun s hs => by
    obtain ⟨j, -, rfl⟩ := mem_image.mp hs; rw [← hR'd]; linarith [haR j, mul_pos hAm hR]
  obtain ⟨ph, hv0f, hpo, hpb, hpi⟩ := d_bd hD hR hR' hbD hsa (fun j => hSm _ (mem_image_of_mem _ (mem_univ j)))
    (fun u hu j => by
      have : ‖al j * u‖ ≤ Am * R := by rw [norm_mul]; exact mul_le_mul (hAl j).le hu (norm_nonneg _) hAm.le
      rw [← hR'd]; linarith [norm_add_le (al j * u) (bt j), hbD j])
    (v0 := v0) (by simp [v0]) hrh hrr hrt
  clear hR'd; clear_value Am r0
  let e32 := d_aK (w := w) 0 (3 * R') (2 * R') fun y hy _ => hyF y (by linarith [min_eq_right (show 2 * R' ≤ 3 * R' by linarith)])
  let e21 := d_aK (w := w) 0 (2 * R') R' fun y hy _ => hyF y (by linarith [min_eq_right (show R' ≤ 2 * R' by linarith)])
  have hao : ∀ v : ℂ, R' ≤ ‖v - 0‖ → ‖v - 0‖ ≤ 2 * R' → v ∈ d_l w := fun v h _ k e => by rw [sub_zero, e] at h; linarith [hwR k]
  let Co := d_aS (w := w) 0 R' fun v h => hao v (by rw [h, abs_of_pos hR']) (by rw [h, abs_of_pos hR']; linarith)
  let eo : Path v0 _ := e32.trans e21; let Go := eo.trans (Co.trans eo.symm); generalize hBd : (rR Go).1 = B
  have hGo : rR Go = (B, -1) := Prod.ext hBd <| by
    have hlt : ∀ k, ‖(0 : ℂ) - w k‖ < R' := fun k => by simp; linarith [hwR k]
    change (rh (Go.map eR.2)).2 = -1; rw [hr2, d_aL eo 0 hR' (fun k => (hlt k).ne) Co (fun _ => rfl), filter_true_of_mem fun k _ => hlt k,
      card_univ, Fintype.card_fin]; obtain ⟨k, hk⟩ := hodd; push_cast [hk]; rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
  clear hBd; have hpo' : ∀ v : d_l w, R' ≤ ‖v.1‖ → (ph v).1 = d_h (d_K R' ‖v.1‖) * v.1 :=
    fun v hv => hpo v fun s hs => by linarith [norm_sub_norm_le v.1 (s * R), hSm s hs]
  have hu1f : (⟨0 - d_e * R', hyF _ le_rfl⟩ : d_l w) = ph ⟨0 - d_e * R', hyF _ le_rfl⟩ := (Subtype.ext <| by
    have hn : ‖(0 : ℂ) - d_e * R'‖ = R' := by simpa using d_x 0 hR'.le
    rw [hpo' _ hn.ge, hn, d_aa hR' le_rfl, d_R, one_mul]).symm
  have h32 : ∀ t, (ph (e32 t)).1 = (e32 t).1 := fun t => by
    have hn : ‖(e32 t).1‖ = (3 - t.1) * R' := by
      change ‖(0 : ℂ) - d_e * _‖ = _; rw [show (1 - t.1) * (3 * R') + t.1 * (2 * R') = (3 - t.1) * R' by ring]
      simpa using d_x 0 (by nlinarith [t.2.2] : 0 ≤ (3 - t.1) * R')
    rw [hpo' _ (by nlinarith [t.2.2]), hn, d_as hR' (by nlinarith [t.2.2]), d_z, one_mul]
  have hu2f : (⟨0 - d_e * (2 * R' : ℝ), hyF _ (by linarith)⟩ : d_l w) = ph ⟨0 - d_e * (2 * R' : ℝ), hyF _ (by linarith)⟩ := (Subtype.ext (by have := h32 1; rwa [e32.target] at this)).symm
  have heot : ((eo.map ph.2).cast hv0f hu1f).Homotopic (eo.trans Co) := by
    rw [show (eo.map ph.2).cast hv0f hu1f = e32.trans ((e21.map ph.2).cast hu2f hu1f) from Path.ext <| funext fun _ =>
      Subtype.ext (by change (ph ((e32.trans e21) _)).1 = _; simp only [Path.trans_apply]; split_ifs <;> [exact h32 _; rfl])]
    exact ((Path.Homotopic.refl e32).hcomp (d_bs 0 hR' 1 hao _ e21 Co
      (fun t => by change (0 : ℂ) - d_e * _ = _; congr 2; push_cast; ring)
      (fun t => by change (ph (e21 t)).1 = _; rw [hpo' _ (by
        have : ‖(e21 t).1‖ = (2 - t.1) * R' := by
          change ‖(0 : ℂ) - d_e * _‖ = _; rw [show (1 - t.1) * (2 * R') + t.1 * R' = (2 - t.1) * R' by ring]
          simpa using d_x 0 (by nlinarith [t.2.2] : 0 ≤ (2 - t.1) * R')
        nlinarith [t.2.2])]; simp)
      (fun a => by change 0 + (-d_e * R') * d_h a.1 = _; simp [mul_comm]))).trans (Path.Homotopic.trans_assoc ..).symm
  refine hrn B fun g => ?_
  obtain ⟨gR, hgR⟩ := d_bc (M := 3 * R') (by omega) (fun i j hij a' b' => hbr i j hij a' (by rw [b'])) (by linarith)
    (fun i j hij e => hwr i j hij (congr_arg Complex.re e)) (fun j => (hwR j).trans (by linarith [hR'])) (by simp [v0]) g
  have heoi : ∀ t k, (eo t).1.im < (w k).im := fun t k => by
    have hwi := (neg_le_abs (w k).im).trans (Complex.abs_im_le_norm (w k)); rw [Path.trans_apply]; split_ifs
    · exact (fun s : I => show (e32 s).1.im < (w k).im by
        change (0 - d_e * (((1 - s.1) * (3 * R') + s.1 * (2 * R') : ℝ) : ℂ)).im < _; simp [d_e]; nlinarith [s.2.1, s.2.2, hwR k, hwi]) _
    · exact (fun s : I => show (e21 s).1.im < (w k).im by
        change (0 - d_e * (((1 - s.1) * (2 * R') + s.1 * R' : ℝ) : ℂ)).im < _; simp [d_e]; nlinarith [s.2.1, s.2.2, hwR k, hwi]) _
  exact hrh hgR ▸ d_bb hr0 hsr hv0i hRh hrr hRt (fun g => hrs (g.map eR.2))
    (d_bw hD hR' hr0 hrD hbD hsar hsa hsr hcd hSm rfl heoi hv0f hu1f hpo hpb heot
      hRh hRt (fun g => hrs (g.map eR.2)) (fun g => hr2 (g.map eR.2)) hpi hGo) gR
end
theorem dimca_sticlaru_conjecture_1_4 :
    ∀ (d : ℕ), 3 ≤ d → ∀ (a : Fin d → (Fin 3 → ℂ)), (∀ i, a i ≠ 0) →
      (∀ i j, i ≠ j → ∀ c : ℂ, a i ≠ c • a j) →
      (∀ p : z_P2, OMA.S_arxiv_1803_05386.mult a p < d) →
      ((OMA.S_arxiv_1803_05386.freenessDefect a : ℚ) = OMA.S_arxiv_1803_05386.waltherBound a ↔
        (∃ p : z_P2, OMA.S_arxiv_1803_05386.mult a p = d - 1) ∨
          (∀ p : z_P2, OMA.S_arxiv_1803_05386.mult a p ≤ 3)) :=
  dimca_sticlaru_conjecture_1_4_of_slices
    (fun hd a ha => saturated_codim_eventually_eq_totalTjurina hd a ha)
    (fun hd a ha t ht => freenessDefect_eq_of_saturated_codim hd a ha t ht)
    (fun hd a ha t ht r hr hd' A B hA hB sA sB he => saito_free_tau_eq hd a ha t ht r hr hd' A B hA hB sA sB he)
    (fun hd he a ha hs => dimH1Neg_eq_zero_of_submaximal hd he a ha hs)
    (fun hd he a ha hm => dimH1Neg_eq_zero_of_mult_le_three hd he a ha hm)
end Arxiv180305386

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_05386.main :=
  Arxiv180305386.dimca_sticlaru_conjecture_1_4
