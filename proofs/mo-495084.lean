import OMAStatements.S_mo_495084
import Mathlib

namespace OMA.P495084

open Module OMA.S_mo_495084 OMA.S_mo_495084.GrassmannIncidence
open scoped Classical

section gen

variable {F : Type*} [Field F] [Finite F] {E : Type*} [AddCommGroup E] [Module F E]
  [Module.Finite F E]

lemma exists_equiv {ι : Type*} [Fintype ι] (v w : ι → E) (hv : LinearIndependent F v)
    (hw : LinearIndependent F w) : ∃ g : E ≃ₗ[F] E, ∀ i, g (v i) = w i := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Submodule.span F (Set.range v))
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (Submodule.span F (Set.range w))
  have h1 := Submodule.finrank_add_eq_of_isCompl hC
  have h2 := Submodule.finrank_add_eq_of_isCompl hC'
  have h3 := finrank_span_eq_card hv
  have h4 := finrank_span_eq_card hw
  have e1 : C ≃ₗ[F] C' := LinearEquiv.ofFinrankEq _ _ (by omega)
  refine ⟨(Submodule.prodEquivOfIsCompl _ _ hC).symm ≪≫ₗ
    (((Basis.span hv).equiv (Basis.span hw) (Equiv.refl ι)).prodCongr e1) ≪≫ₗ
    Submodule.prodEquivOfIsCompl _ _ hC', fun i => ?_⟩
  have hmem : v i ∈ Submodule.span F (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
  have hb : (⟨v i, hmem⟩ : Submodule.span F (Set.range v)) = Basis.span hv i :=
    (Basis.span_apply hv i).symm
  have h5 : (Submodule.prodEquivOfIsCompl _ _ hC).symm (v i) = (⟨v i, hmem⟩, 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left _ _ hC ⟨v i, hmem⟩
  simp only [LinearEquiv.trans_apply, h5, LinearEquiv.prodCongr_apply, hb, Basis.equiv_apply,
    Equiv.refl_apply, map_zero, Submodule.coe_prodEquivOfIsCompl']
  simp [Basis.span_apply]

lemma mu_map {d : ℕ} [Fintype (Grass F E d)] (g : E ≃ₗ[F] E) (x y : E) :
    (∑ W : Grass F E d, (if g x ∈ W.1 ∧ g y ∈ W.1 then (1:ℝ) else 0)) =
    ∑ W : Grass F E d, (if x ∈ W.1 ∧ y ∈ W.1 then (1:ℝ) else 0) := by
  have hinj : Function.Injective (fun W : Grass F E d =>
      (⟨W.1.map g.toLinearMap, by rw [LinearEquiv.finrank_map_eq]; exact W.2⟩ : Grass F E d)) := by
    intro W1 W2 h
    apply Subtype.ext
    exact Submodule.map_injective_of_injective g.injective (congrArg Subtype.val h)
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj))]
  apply Finset.sum_congr rfl
  intro W _
  simp [Equiv.ofBijective]

lemma consts {d : ℕ} [Fintype (Grass F E d)] : ∃ l1 l2 : ℝ,
    (∀ x : E, x ≠ 0 →
      (∑ W : Grass F E d, (if x ∈ W.1 ∧ x ∈ W.1 then (1:ℝ) else 0)) = l1) ∧
    (∀ x y : E, LinearIndependent F ![x, y] →
      (∑ W : Grass F E d, (if x ∈ W.1 ∧ y ∈ W.1 then (1:ℝ) else 0)) = l2) := by
  have A : ∃ l1 : ℝ, ∀ x : E, x ≠ 0 →
      (∑ W : Grass F E d, (if x ∈ W.1 ∧ x ∈ W.1 then (1:ℝ) else 0)) = l1 := by
    by_cases h : ∃ x0 : E, x0 ≠ 0
    · obtain ⟨x0, hx0⟩ := h
      refine ⟨∑ W : Grass F E d, (if x0 ∈ W.1 ∧ x0 ∈ W.1 then (1:ℝ) else 0), fun x hx => ?_⟩
      obtain ⟨g, hg⟩ := exists_equiv (fun _ : Unit => x0) (fun _ : Unit => x)
        (linearIndependent_unique_iff.mpr hx0 : LinearIndependent F (fun _ : Unit => x0)) (linearIndependent_unique_iff.mpr hx : LinearIndependent F (fun _ : Unit => x))
      have := mu_map (d := d) g x0 x0
      rw [hg ()] at this
      exact this
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ h⟩
  have B : ∃ l2 : ℝ, ∀ x y : E, LinearIndependent F ![x, y] →
      (∑ W : Grass F E d, (if x ∈ W.1 ∧ y ∈ W.1 then (1:ℝ) else 0)) = l2 := by
    by_cases h : ∃ x0 y0 : E, LinearIndependent F ![x0, y0]
    · obtain ⟨x0, y0, hx0⟩ := h
      refine ⟨∑ W : Grass F E d, (if x0 ∈ W.1 ∧ y0 ∈ W.1 then (1:ℝ) else 0), fun x y hx => ?_⟩
      obtain ⟨g, hg⟩ := exists_equiv ![x0, y0] ![x, y] hx0 hx
      have := mu_map (d := d) g x0 y0
      have e0 := hg 0
      have e1 := hg 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
      rw [e0, e1] at this
      exact this
    · exact ⟨0, fun x y hx => absurd ⟨x, y, hx⟩ h⟩
  obtain ⟨l1, h1⟩ := A
  obtain ⟨l2, h2⟩ := B
  exact ⟨l1, l2, h1, h2⟩

lemma dep_count [Fintype E] (x : E) (hx : x ≠ 0) :
    (∑ y : E, (if ∃ c : F, c ≠ 0 ∧ y = c • x then (1:ℝ) else 0)) = (Nat.card F : ℝ) - 1 := by
  rw [Finset.sum_boole]
  let _ := Fintype.ofFinite Fˣ
  have h : (Finset.univ.filter (fun y : E => ∃ c : F, c ≠ 0 ∧ y = c • x)) =
      (Finset.univ : Finset Fˣ).image (fun c : Fˣ => (c : F) • x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨Units.mk0 c hc, rfl⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, c.ne_zero, rfl⟩
  have hinj : Function.Injective (fun c : Fˣ => (c : F) • x) :=
    fun a b hab => Units.ext (smul_left_injective F hx hab)
  rw [h, Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_units]
  have h1 : 1 ≤ Nat.card F := Nat.card_pos
  push_cast [Nat.cast_sub h1]
  ring

lemma I1 [Fintype E] {d : ℕ} [Fintype (Grass F E d)] (S : E → Prop) (l1 : ℝ)
    (h1 : ∀ x : E, x ≠ 0 →
      (∑ W : Grass F E d, (if x ∈ W.1 ∧ x ∈ W.1 then (1:ℝ) else 0)) = l1)
    (hS0 : ∀ x, S x → x ≠ 0) :
    (∑ W : Grass F E d, ∑ x : E, (if S x ∧ x ∈ W.1 then (1:ℝ) else 0)) =
      l1 * ∑ x : E, (if S x then (1:ℝ) else 0) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : S x
  · simp only [hx, true_and, if_true, mul_one]
    rw [← h1 x (hS0 x hx)]
    simp
  · simp [hx]

lemma I2 [Fintype E] {d : ℕ} [Fintype (Grass F E d)] (S : E → Prop) (l1 l2 : ℝ)
    (h1 : ∀ x : E, x ≠ 0 →
      (∑ W : Grass F E d, (if x ∈ W.1 ∧ x ∈ W.1 then (1:ℝ) else 0)) = l1)
    (h2 : ∀ x y : E, LinearIndependent F ![x, y] →
      (∑ W : Grass F E d, (if x ∈ W.1 ∧ y ∈ W.1 then (1:ℝ) else 0)) = l2)
    (hS0 : ∀ x, S x → x ≠ 0) (hSs : ∀ x (c : F), c ≠ 0 → S x → S (c • x)) :
    (∑ W : Grass F E d, (∑ x : E, (if S x ∧ x ∈ W.1 then (1:ℝ) else 0)) ^ 2) =
      l1 * ((Nat.card F : ℝ) - 1) * (∑ x : E, (if S x then (1:ℝ) else 0)) +
      l2 * ((∑ x : E, (if S x then (1:ℝ) else 0)) ^ 2 -
        ((Nat.card F : ℝ) - 1) * (∑ x : E, (if S x then (1:ℝ) else 0))) := by
  have step1 : ∀ W : Grass F E d, (∑ x : E, (if S x ∧ x ∈ W.1 then (1:ℝ) else 0)) ^ 2 =
      ∑ x : E, ∑ y : E, (if S x ∧ S y then (if x ∈ W.1 ∧ y ∈ W.1 then (1:ℝ) else 0) else 0) := by
    intro W
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    by_cases hx : S x <;> by_cases hy : S y <;> by_cases hxW : x ∈ W.1 <;>
      by_cases hyW : y ∈ W.1 <;> simp [hx, hy, hxW, hyW]
  have step3 : ∀ x : E, S x → (∑ y : E, (if S y then
      (∑ W : Grass F E d, (if x ∈ W.1 ∧ y ∈ W.1 then (1:ℝ) else 0)) else 0)) =
      l1 * ((Nat.card F : ℝ) - 1) + l2 * ((∑ x : E, (if S x then (1:ℝ) else 0)) -
        ((Nat.card F : ℝ) - 1)) := by
    intro x hx
    have hpt : ∀ y : E, (if S y then
        (∑ W : Grass F E d, (if x ∈ W.1 ∧ y ∈ W.1 then (1:ℝ) else 0)) else 0) =
        l2 * (if S y then (1:ℝ) else 0) +
          (l1 - l2) * (if ∃ c : F, c ≠ 0 ∧ y = c • x then (1:ℝ) else 0) := by
      intro y
      by_cases hdep : ∃ c : F, c ≠ 0 ∧ y = c • x
      · obtain ⟨c, hc, rfl⟩ := hdep
        have hy : S (c • x) := hSs x c hc hx
        have hd' : ∃ c' : F, c' ≠ 0 ∧ c • x = c' • x := ⟨c, hc, rfl⟩
        simp only [hy, if_true, hd', mul_one]
        rw [← h1 x (hS0 x hx)]
        have : ∀ W : Grass F E d, (x ∈ W.1 ∧ c • x ∈ W.1) ↔ (x ∈ W.1 ∧ x ∈ W.1) := by
          intro W; rw [W.1.smul_mem_iff hc]
        simp only [this]
        ring
      · by_cases hy : S y
        · have hli : LinearIndependent F ![x, y] := by
            rw [LinearIndependent.pair_iff' (hS0 x hx)]
            intro a ha
            apply hdep
            refine ⟨a, ?_, ha.symm⟩
            rintro rfl
            rw [zero_smul] at ha
            exact hS0 y hy ha.symm
          simp only [hy, if_true, hdep, if_false, mul_one, mul_zero, add_zero]
          exact h2 x y hli
        · simp [hy, hdep]
    rw [Finset.sum_congr rfl (fun y _ => hpt y), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, dep_count x (hS0 x hx)]
    ring
  rw [Finset.sum_congr rfl (fun W _ => step1 W), Finset.sum_comm]
  have step2 : ∀ x : E, (∑ W : Grass F E d, ∑ y : E,
      (if S x ∧ S y then (if x ∈ W.1 ∧ y ∈ W.1 then (1:ℝ) else 0) else 0)) =
      (if S x then (1:ℝ) else 0) * (l1 * ((Nat.card F : ℝ) - 1) +
        l2 * ((∑ x : E, (if S x then (1:ℝ) else 0)) - ((Nat.card F : ℝ) - 1))) := by
    intro x
    rw [Finset.sum_comm]
    by_cases hx : S x
    · simp only [hx, true_and, if_true, one_mul]
      rw [← step3 x hx]
      apply Finset.sum_congr rfl; intro y _
      by_cases hy : S y <;> simp [hy]
    · simp [hx]
  rw [Finset.sum_congr rfl (fun x _ => step2 x), ← Finset.sum_mul]
  ring

end gen

end OMA.P495084

namespace OMA.P495084

open Module OMA.S_mo_495084 OMA.S_mo_495084.GrassmannIncidence
open scoped Classical

section gen2

variable {F : Type*} [Field F] [Finite F] {E : Type*} [AddCommGroup E] [Module F E]
  [Module.Finite F E]

lemma div_count [Fintype E] (S : E → Prop) (hS0 : ∀ x, S x → x ≠ 0)
    (hSs : ∀ x (c : F), c ≠ 0 → S x → S (c • x)) (W : Submodule F E) :
    ∃ k : ℕ, (∑ x : E, (if S x ∧ x ∈ W then (1:ℝ) else 0)) = ((Nat.card F : ℝ) - 1) * k := by
  have key : ∀ L ∈ Finset.image (fun x : E => Submodule.span F {x})
      (Finset.univ.filter (fun x => S x ∧ x ∈ W)),
      (((Finset.univ.filter (fun x => S x ∧ x ∈ W)).filter
        (fun x => Submodule.span F {x} = L)).card : ℝ) = (Nat.card F : ℝ) - 1 := by
    intro L hL
    obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hL
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0
    rw [← dep_count (F := F) x0 (hS0 x0 hx0.1), Finset.sum_boole]
    congr 2
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hy, hyW⟩, hsp⟩
      have hmem : y ∈ Submodule.span F {x0} := by
        rw [← hsp]; exact Submodule.mem_span_singleton_self y
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      refine ⟨c, ?_, hc.symm⟩
      rintro rfl
      rw [zero_smul] at hc
      exact hS0 y hy hc.symm
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨hSs x0 c hc hx0.1, W.smul_mem c hx0.2⟩,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) x0⟩
  rw [Finset.sum_boole, Finset.card_eq_sum_card_image (fun x : E => Submodule.span F {x}),
    Nat.cast_sum, Finset.sum_congr rfl key, Finset.sum_const, nsmul_eq_mul]
  exact ⟨_, mul_comm _ _⟩

end gen2

section prob

variable {Ω : Type*} [Fintype Ω]

lemma basics [Nonempty Ω] (f : Ω → ℝ) (p v : ℝ) (hp : DesignMoments.mean f = p)
    (hv : DesignMoments.mean (fun w => (f w - p) ^ 2) = v) :
    (0:ℝ) < Fintype.card Ω ∧ ∑ w, f w = p * Fintype.card Ω ∧
      ∑ w, (f w) ^ 2 = (v + p ^ 2) * Fintype.card Ω ∧ 0 ≤ v ∧
      ∑ w, (f w - p) ^ 2 = v * Fintype.card Ω := by
  unfold DesignMoments.mean at hp hv
  have hc : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ w, f w = p * Fintype.card Ω := by rw [← hp]; field_simp
  have h2 : ∑ w, (f w - p) ^ 2 = v * Fintype.card Ω := by rw [← hv]; field_simp
  have h3 : ∑ w, (f w - p) ^ 2 = ∑ w, (f w) ^ 2 - 2 * p * ∑ w, f w + Fintype.card Ω * p ^ 2 := by
    have : ∀ w, (f w - p) ^ 2 = (f w) ^ 2 - 2 * p * f w + p ^ 2 := fun w => by ring
    rw [Finset.sum_congr rfl (fun w _ => this w), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    simp
  have h4 : 0 ≤ v := by
    rw [← hv]; exact div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hc.le
  refine ⟨hc, h1, ?_, h4, h2⟩
  rw [h1] at h3
  linarith

lemma cantelli [Nonempty Ω] (f : Ω → ℝ) (p v s : ℝ) (hp : DesignMoments.mean f = p)
    (hv : DesignMoments.mean (fun w => (f w - p) ^ 2) = v) (hs : 0 < s) :
    DesignMoments.mean (fun w => if p + s ≤ f w then (1:ℝ) else 0) ≤ v / (v + s ^ 2) := by
  obtain ⟨hc, h1, -, hv0, h2⟩ := basics f p v hp hv
  obtain ⟨u, hu', hu⟩ : ∃ u : ℝ, u * s = v ∧ 0 ≤ u := ⟨v / s, by field_simp, div_nonneg hv0 hs.le⟩
  have key : ∀ w, (s + u) ^ 2 * (if p + s ≤ f w then (1:ℝ) else 0) ≤
      (f w - p) ^ 2 + 2 * u * (f w - p) + u ^ 2 := by
    intro w
    split_ifs with h
    · have h5 : s + u ≤ f w - p + u := by linarith
      have h6 : 0 ≤ s + u := by linarith
      nlinarith [mul_le_mul h5 h5 h6 (by linarith)]
    · nlinarith [sq_nonneg (f w - p + u)]
  have hT := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => key w)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, h2, h1] at hT
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hT
  unfold DesignMoments.mean
  rw [div_le_div_iff₀ hc (by positivity)]
  have h7 : (s ^ 2 + v) * ((∑ w, if p + s ≤ f w then (1:ℝ) else 0) * (v + s ^ 2)) ≤
      (s ^ 2 + v) * (v * Fintype.card Ω) := by
    have := mul_le_mul_of_nonneg_left hT (sq_nonneg s)
    rw [← hu']
    rw [← hu'] at this
    nlinarith [this]
  exact le_of_mul_le_mul_left h7 (by positivity)

lemma paley [Nonempty Ω] (f : Ω → ℝ) (p v : ℝ) (hf : ∀ w, 0 ≤ f w)
    (hp : DesignMoments.mean f = p)
    (hv : DesignMoments.mean (fun w => (f w - p) ^ 2) = v) (hp0 : 0 < p) :
    p ^ 2 / (v + p ^ 2) ≤ DesignMoments.mean (fun w => if 0 < f w then (1:ℝ) else 0) := by
  obtain ⟨hc, h1, h3, hv0, -⟩ := basics f p v hp hv
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun w => if 0 < f w then (1:ℝ) else 0)
  have e1 : ∀ w, f w * (if 0 < f w then (1:ℝ) else 0) = f w := by
    intro w
    split_ifs with h
    · ring
    · have := hf w
      have : f w = 0 := le_antisymm (not_lt.mp h) this
      rw [this]; ring
  have e2 : ∀ w, (if 0 < f w then (1:ℝ) else 0) ^ 2 = (if 0 < f w then (1:ℝ) else 0) := by
    intro w; split_ifs <;> norm_num
  rw [Finset.sum_congr rfl (fun w _ => e1 w), Finset.sum_congr rfl (fun w _ => e2 w), h1, h3]
    at hcs
  unfold DesignMoments.mean
  rw [div_le_div_iff₀ (by positivity) hc]
  have h7 : (Fintype.card Ω : ℝ) * (p ^ 2 * Fintype.card Ω) ≤
      (Fintype.card Ω : ℝ) * ((∑ w, if 0 < f w then (1:ℝ) else 0) * (v + p ^ 2)) := by
    nlinarith [hcs]
  exact le_of_mul_le_mul_left h7 hc

lemma markov [Nonempty Ω] (f : Ω → ℝ) (p v K : ℝ) (hp : DesignMoments.mean f = p)
    (hv : DesignMoments.mean (fun w => (f w - p) ^ 2) = v)
    (hpt : ∀ w, (if 0 < f w then (1:ℝ) else 0) ≤ K * f w) :
    DesignMoments.mean (fun w => if 0 < f w then (1:ℝ) else 0) ≤ K * p := by
  obtain ⟨hc, h1, -, -, -⟩ := basics f p v hp hv
  have hT := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hpt w)
  rw [← Finset.mul_sum, h1] at hT
  unfold DesignMoments.mean
  rw [div_le_iff₀ hc]
  linarith

lemma bonf [Nonempty Ω] (f : Ω → ℝ) (p v K : ℝ) (hp : DesignMoments.mean f = p)
    (hv : DesignMoments.mean (fun w => (f w - p) ^ 2) = v)
    (hpt : ∀ w, K * f w - (K ^ 2 * (f w) ^ 2 - K * f w) / 2 ≤ (if 0 < f w then (1:ℝ) else 0)) :
    K * p - (K ^ 2 * (v + p ^ 2) - K * p) / 2 ≤
      DesignMoments.mean (fun w => if 0 < f w then (1:ℝ) else 0) := by
  obtain ⟨hc, h1, h3, -, -⟩ := basics f p v hp hv
  have hT := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) => hpt w)
  have e : ∀ w, K * f w - (K ^ 2 * (f w) ^ 2 - K * f w) / 2 =
      (3 * K / 2) * f w - (K ^ 2 / 2) * (f w) ^ 2 := fun w => by ring
  rw [Finset.sum_congr rfl (fun w _ => e w), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, h1, h3] at hT
  unfold DesignMoments.mean
  rw [le_div_iff₀ hc]
  linarith

lemma nat_pt (k : ℕ) (y : ℝ) (hy : 0 < y ↔ 0 < k) :
    (if 0 < y then (1:ℝ) else 0) ≤ k ∧
      (k:ℝ) - ((k:ℝ) ^ 2 - k) / 2 ≤ (if 0 < y then (1:ℝ) else 0) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    have : ¬ (0 < y) := fun h' => absurd (hy.mp h') (lt_irrefl 0)
    simp [this]
  · have h' : 0 < y := hy.mpr h
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast h
    simp only [h', if_true]
    refine ⟨h1, ?_⟩
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · have : k = 1 := by omega
      subst this; norm_num
    · have h3 : (2:ℝ) ≤ k := by exact_mod_cast h2
      nlinarith

end prob

end OMA.P495084

namespace OMA.P495084

open Module OMA.S_mo_495084 OMA.S_mo_495084.GrassmannIncidence
open OMA.S_mo_495084.MatrixAnswer OMA.S_mo_495084.MatrixRankCounts
open scoped Classical

lemma var_alg (G R Q q l1 l2 c : ℝ) (hG : 0 < G) (hR : 1 < R) (hQ : 1 < Q) (hq : 1 < q)
    (hQq : q < Q)
    (K1 : G * (R - 1) = l1 * (Q - 1))
    (K2 : G * (R - 1) ^ 2 = l1 * (q - 1) * (Q - 1) + l2 * ((Q - 1) ^ 2 - (q - 1) * (Q - 1))) :
    ((l1 * (q - 1) * c + l2 * (c ^ 2 - (q - 1) * c)) / (R - 1) ^ 2
      - 2 * (c / (Q - 1)) * (l1 * c) / (R - 1) + G * (c / (Q - 1)) ^ 2) / G
    = (c / (Q - 1)) * (1 - c / (Q - 1)) * ((Q - 1) / (q - 1) - (R - 1) / (q - 1)) /
      ((R - 1) / (q - 1) * ((Q - 1) / (q - 1) - 1)) := by
  have a1 : R - 1 ≠ 0 := by linarith
  have a2 : Q - 1 ≠ 0 := by linarith
  have a3 : q - 1 ≠ 0 := by linarith
  have a4 : Q - q ≠ 0 := by linarith
  have a5 : G ≠ 0 := hG.ne'
  have hl1 : l1 = G * (R - 1) / (Q - 1) := by field_simp; linarith
  have e : (Q - 1) ^ 2 - (q - 1) * (Q - 1) = (Q - 1) * (Q - q) := by ring
  have hl2 : l2 = (G * (R - 1) ^ 2 - l1 * (q - 1) * (Q - 1)) / ((Q - 1) * (Q - q)) := by
    rw [eq_div_iff (mul_ne_zero a2 a4), ← e]; linarith
  have e2 : (Q - 1) / (q - 1) - 1 = (Q - q) / (q - 1) := by field_simp; ring
  rw [e2, hl2, hl1]
  field_simp
  ring

lemma bonf_alg (K N p v : ℝ) (hK : K ≠ 0) (hN : N - 1 ≠ 0)
    (hv : v = p * (1 - p) * (N - K) / (K * (N - 1))) :
    K * p - (K ^ 2 * (v + p ^ 2) - K * p) / 2 =
      K * p - K * (K - 1) / 2 * p * (N * p - 1) / (N - 1) := by
  rw [hv]
  field_simp
  ring

lemma card_mean {Ω : Type*} [Fintype Ω] (P : Ω → Prop) :
    (Nat.card {w : Ω // P w} : ℝ) / Nat.card Ω =
      DesignMoments.mean (fun w => if P w then (1:ℝ) else 0) := by
  unfold DesignMoments.mean
  rw [Finset.sum_boole, ← Fintype.card_subtype, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]


section gen3

variable {F : Type*} [Field F] [Finite F] {E : Type*} [AddCommGroup E] [Module F E]
  [Module.Finite F E]

lemma all_count [Fintype E] (S : E → Prop) (hS : ∀ x, S x ↔ x ≠ 0) (V : Submodule F E) :
    (∑ x : E, (if S x ∧ x ∈ V then (1:ℝ) else 0)) = (Nat.card V : ℝ) - 1 := by
  have h : ∀ x : E, (if S x ∧ x ∈ V then (1:ℝ) else 0) =
      (if x ∈ V then (1:ℝ) else 0) - (if x = 0 then 1 else 0) := by
    intro x
    by_cases h0 : x = 0
    · have : ¬ S x := fun h => (hS x).mp h h0
      subst h0; simp [this]
    · have : S x := (hS x).mpr h0
      by_cases hV : x ∈ V <;> simp [h0, hV, this]
  have e : ((Finset.univ.filter (fun x : E => x ∈ V)).card : ℝ) = (Nat.card V : ℝ) := by
    rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_sub_distrib, Finset.sum_boole, e]
  simp

lemma top_sum [Fintype E] (S : E → Prop) :
    (∑ x : E, (if S x ∧ x ∈ (⊤ : Submodule F E) then (1:ℝ) else 0)) =
      ∑ x : E, (if S x then (1:ℝ) else 0) := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : S x <;> simp [h]

lemma grass_nonempty {d : ℕ} (hd : d ≤ finrank F E) : Nonempty (Grass F E d) := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hd
  exact ⟨⟨Submodule.span F (Set.range f), by rw [finrank_span_eq_card hf, Fintype.card_fin]⟩⟩

end gen3

section mat

variable {F : Type*} [Field F] [Finite F] {n m : ℕ}

lemma rank_smul (c : F) (hc : c ≠ 0) (A : Mat F n m) : (c • A).rank = A.rank := by
  have h1 : ∀ (c : F) (A : Mat F n m), (c • A).rank ≤ A.rank := by
    intro c A
    have : c • A = (c • (1 : Matrix (Fin n) (Fin n) F)) * A := by simp
    rw [this]
    exact Matrix.rank_mul_le_right _ _
  apply le_antisymm (h1 c A)
  have := h1 c⁻¹ (c • A)
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

lemma no_def11 (A : Mat F 1 1) (hA : A ≠ 0) : ¬ Deficient A := by
  have h : A = (A 0 0) • (1 : Matrix (Fin 1) (Fin 1) F) := by
    ext i j
    fin_cases i; fin_cases j; simp
  have h0 : A 0 0 ≠ 0 := by
    intro h0; apply hA; rw [h, h0, zero_smul]
  unfold Deficient
  rw [h, rank_smul _ h0, Matrix.rank_one]
  simp

lemma S_empty (hm : 0 < m) (h : n * m = 1) (x : Mat F n m) : ¬ (x ≠ 0 ∧ Deficient x) := by
  have hm1 : m = 1 := by
    have := Nat.le_of_dvd (by omega) (Dvd.intro_left n h)
    omega
  subst hm1
  have hn1 : n = 1 := by simpa using h
  subst hn1
  exact fun h => no_def11 x h.1 h.2

lemma frac_eq [Fintype (Mat F n m)] (S : Mat F n m → Prop)
    (hS : ∀ x, S x ↔ (x ≠ 0 ∧ Deficient x)) (V : Submodule F (Mat F n m)) :
    fraction V = (∑ x : Mat F n m, (if S x ∧ x ∈ V then (1:ℝ) else 0)) /
      ((Nat.card V - 1 : ℕ) : ℝ) := by
  unfold fraction
  congr 1
  rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  congr 1
  apply Nat.card_congr
  exact
    { toFun := fun A => ⟨A.1.1, (hS _).mpr ⟨fun h => A.2.1 (Subtype.ext h), A.2.2⟩, A.1.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, fun h => ((hS _).mp x.2.1).1 (congrArg Subtype.val h),
        ((hS _).mp x.2.1).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma block_real (F : Type*) [Field F] [Finite F] (d : ℕ) :
    (GrassmannDesign.blockSize F d : ℝ) =
      ((Nat.card F : ℝ) ^ d - 1) / ((Nat.card F : ℝ) - 1) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  unfold GrassmannDesign.blockSize
  have h1 : 1 ≤ Nat.card F ^ d := Nat.one_le_pow _ _ (by omega)
  have hdvd : Nat.card F - 1 ∣ Nat.card F ^ d - 1 := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_sub (by omega), Nat.cast_sub h1]
    push_cast
    exact sub_one_dvd_pow_sub_one _ _
  have hne : ((Nat.card F - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < Nat.card F - 1 := by omega
    exact_mod_cast this.ne'
  rw [Nat.cast_div hdvd hne]
  push_cast [Nat.cast_sub h1, Nat.cast_sub (show 1 ≤ Nat.card F by omega)]
  rfl

lemma count_formula (F : Type*) [Field F] [Finite F] (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    fraction (⊤ : Submodule F (Mat F n m)) =
      ((Nat.card F ^ (n * m) - 1 - ∏ j : Fin m, (Nat.card F ^ n - Nat.card F ^ j.val) : ℕ) : ℝ) /
      (Nat.card F ^ (n * m) - 1 : ℕ) := by
  let _ : Fintype (Mat F n m) := Fintype.ofFinite _
  let _ : Fintype F := Fintype.ofFinite _
  have hfr : finrank F (Mat F n m) = n * m := by simp [Module.finrank_matrix]
  have hcT : Nat.card (⊤ : Submodule F (Mat F n m)) = Nat.card F ^ (n * m) := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := (⊤ : Submodule F (Mat F n m))), finrank_top,
      hfr]
  have hcard : Fintype.card (Mat F n m) = Nat.card F ^ (n * m) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := Mat F n m), hfr]
  have e1 : Nat.card {A : (⊤ : Submodule F (Mat F n m)) // A ≠ 0 ∧ Deficient A.val} =
      Nat.card {x : Mat F n m // x ≠ 0 ∧ x.rank < m} := by
    apply Nat.card_congr
    exact
      { toFun := fun A => ⟨A.1.1, fun h => A.2.1 (Subtype.ext h), A.2.2⟩
        invFun := fun x => ⟨⟨x.1, Submodule.mem_top⟩, fun h => x.2.1 (congrArg Subtype.val h),
          x.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have e2 : Nat.card {x : Mat F n m // x.rank = m} =
      ∏ j : Fin m, (Nat.card F ^ n - Nat.card F ^ j.val) := by
    have hk : m ≤ finrank F (Fin n → F) := by rw [Module.finrank_fin_fun]; exact hmn
    have := card_linearIndependent (K := F) (V := Fin n → F) hk
    rw [Module.finrank_fin_fun, ← Nat.card_eq_fintype_card] at this
    rw [← this]
    apply Nat.card_congr
    refine Equiv.subtypeEquiv ⟨fun x j i => x i j, fun s i j => s j i, fun _ => rfl,
      fun _ => rfl⟩ ?_
    intro x
    show x.rank = m ↔ LinearIndependent F x.col
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
      ← Matrix.rank_eq_finrank_span_cols]
    exact eq_comm
  have key : ∀ x : Mat F n m, (if x ≠ 0 ∧ x.rank < m then 1 else 0) +
      (if x.rank = m then 1 else 0) + (if x = 0 then 1 else 0) = (1:ℕ) := by
    intro x
    by_cases h0 : x = 0
    · subst h0
      have hm' : ¬ (0 = m) := by omega
      simp [hm']
    · have hle := Matrix.rank_le_width x
      by_cases h : x.rank = m
      · simp [h0, h]
      · have : x.rank < m := lt_of_le_of_ne hle h
        simp [h0, h, this]
  have hs : ∑ x : Mat F n m, ((if x ≠ 0 ∧ x.rank < m then 1 else 0) +
      (if x.rank = m then 1 else 0) + (if x = 0 then 1 else 0)) = ∑ x : Mat F n m, (1:ℕ) :=
    Finset.sum_congr rfl (fun x _ => key x)
  have h3 : ∑ x : Mat F n m, (if x = 0 then 1 else 0) = (1:ℕ) := by simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h3] at hs
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hs
  have e3 : Nat.card {x : Mat F n m // x ≠ 0 ∧ x.rank < m} +
      Nat.card {x : Mat F n m // x.rank = m} + 1 = Nat.card F ^ (n * m) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
    first
      | exact hs.trans hcard
      | convert hs.trans hcard using 3
  unfold fraction
  rw [hcT]
  congr 2
  rw [e1]
  rw [e2] at e3
  omega

theorem solution_aux (F : Type*) [Field F] [Finite F] (n m d : ℕ) (hm : 0 < m) (hmn : m ≤ n)
    (hd : 0 < d) (hle : d ≤ n * m) :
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
  intro p v
  let _ : Fintype (Mat F n m) := Fintype.ofFinite _
  have : Finite (Submodule F (Mat F n m)) := Finite.of_injective
    (fun L : Submodule F (Mat F n m) => (L : Set (Mat F n m))) SetLike.coe_injective
  let _ : Fintype (Space F n m d) := Fintype.ofFinite _
  have hfr : finrank F (Mat F n m) = n * m := by simp [Module.finrank_matrix]
  have : Nonempty (Space F n m d) := grass_nonempty (by rw [hfr]; exact hle)
  have hE : ∀ f : Space F n m d → ℝ, expectation f = DesignMoments.mean f := fun f => rfl
  have hqn : 1 < Nat.card F := Finite.one_lt_card
  have hq : (1:ℝ) < (Nat.card F : ℝ) := by exact_mod_cast hqn
  have hR : (1:ℝ) < (Nat.card F : ℝ) ^ d := one_lt_pow₀ hq hd.ne'
  have hnm : 0 < n * m := lt_of_lt_of_le hd hle
  have hQ : (1:ℝ) < (Nat.card F : ℝ) ^ (n * m) := one_lt_pow₀ hq hnm.ne'
  have hG : (0:ℝ) < Fintype.card (Space F n m d) := by exact_mod_cast Fintype.card_pos
  have a1 : (Nat.card F : ℝ) ^ d - 1 ≠ 0 := by linarith
  have a2 : (Nat.card F : ℝ) ^ (n * m) - 1 ≠ 0 := by linarith
  have a3 : (Nat.card F : ℝ) - 1 ≠ 0 := by linarith
  -- cardinalities
  have hcW' : ∀ W : Space F n m d, (Nat.card W.1 : ℝ) = (Nat.card F : ℝ) ^ d := by
    intro W
    rw [Module.natCard_eq_pow_finrank (K := F) (V := W.1), W.2]; push_cast; rfl
  have hcW : ∀ W : Space F n m d, ((Nat.card W.1 - 1 : ℕ) : ℝ) = (Nat.card F : ℝ) ^ d - 1 := by
    intro W
    have h1 : Nat.card W.1 = Nat.card F ^ d := by
      rw [Module.natCard_eq_pow_finrank (K := F) (V := W.1), W.2]
    have h2 : 1 ≤ Nat.card F ^ d := Nat.one_le_pow _ _ (by omega)
    rw [h1]; push_cast [Nat.cast_sub h2]; rfl
  have hcT : Nat.card (⊤ : Submodule F (Mat F n m)) = Nat.card F ^ (n * m) := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := (⊤ : Submodule F (Mat F n m))), finrank_top,
      hfr]
  have hcT' : ((Nat.card (⊤ : Submodule F (Mat F n m)) - 1 : ℕ) : ℝ) =
      (Nat.card F : ℝ) ^ (n * m) - 1 := by
    have h2 : 1 ≤ Nat.card F ^ (n * m) := Nat.one_le_pow _ _ (by omega)
    rw [hcT]; push_cast [Nat.cast_sub h2]; rfl
  -- the sets S and S'
  obtain ⟨S, hSdef⟩ : ∃ S : Mat F n m → Prop, ∀ x, S x ↔ (x ≠ 0 ∧ Deficient x) :=
    ⟨_, fun x => Iff.rfl⟩
  obtain ⟨S', hS'def⟩ : ∃ S' : Mat F n m → Prop, ∀ x, S' x ↔ x ≠ 0 := ⟨_, fun x => Iff.rfl⟩
  have hS0 : ∀ x : Mat F n m, S x → x ≠ 0 := fun x h => ((hSdef x).mp h).1
  have hSs : ∀ (x : Mat F n m) (c : F), c ≠ 0 → S x → S (c • x) := by
    intro x c hc hx
    rw [hSdef] at hx ⊢
    refine ⟨smul_ne_zero hc hx.1, ?_⟩
    have := hx.2
    unfold Deficient at this ⊢
    rw [rank_smul c hc]; exact this
  obtain ⟨l1, l2, h1, h2⟩ := consts (F := F) (E := Mat F n m) (d := d)
  have J1 := I1 (d := d) S l1 h1 hS0
  have J2 := I2 (d := d) S l1 l2 h1 h2 hS0 hSs
  have K1' := I1 (d := d) S' l1 h1 (fun x h => (hS'def x).mp h)
  have K2' := I2 (d := d) S' l1 l2 h1 h2 (fun x h => (hS'def x).mp h)
    (fun x c hc hx => (hS'def _).mpr (smul_ne_zero hc ((hS'def x).mp hx)))
  have hall : (∑ x : Mat F n m, (if S' x then (1:ℝ) else 0)) = (Nat.card F : ℝ) ^ (n * m) - 1 := by
    rw [← top_sum (F := F) S', all_count S' hS'def, hcT]; push_cast; rfl
  have hallW : ∀ W : Space F n m d,
      (∑ x : Mat F n m, (if S' x ∧ x ∈ W.1 then (1:ℝ) else 0)) = (Nat.card F : ℝ) ^ d - 1 := by
    intro W
    rw [all_count S' hS'def W.1, hcW' W]
  rw [Finset.sum_congr rfl (fun W _ => hallW W), hall] at K1'
  rw [Finset.sum_congr rfl (fun W _ => by rw [hallW W]), hall] at K2'
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at K1' K2'
  -- fractions
  have hf : ∀ W : Space F n m d, fraction W.1 =
      (∑ x : Mat F n m, (if S x ∧ x ∈ W.1 then (1:ℝ) else 0)) /
        ((Nat.card F : ℝ) ^ d - 1) := by
    intro W; rw [frac_eq S hSdef, hcW]
  have hp : p = (∑ x : Mat F n m, (if S x then (1:ℝ) else 0)) /
        ((Nat.card F : ℝ) ^ (n * m) - 1) := by
    show fraction (⊤ : Submodule F (Mat F n m)) = _
    rw [frac_eq S hSdef, hcT', top_sum]
  have hvdef : v = p * (1 - p) * ((GrassmannDesign.blockSize F (n * m) : ℝ) -
      (GrassmannDesign.blockSize F d : ℝ)) /
      ((GrassmannDesign.blockSize F d : ℝ) * ((GrassmannDesign.blockSize F (n * m) : ℝ) - 1)) := rfl
  rw [block_real, block_real] at hvdef
  have hc0 : n * m = 1 → (∑ x : Mat F n m, (if S x then (1:ℝ) else 0)) = 0 := by
    intro h
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    rw [hSdef]
    exact S_empty hm h x
  -- mean
  have M1 : DesignMoments.mean (fun W : Space F n m d => fraction W.1) = p := by
    unfold DesignMoments.mean
    rw [Finset.sum_congr rfl (fun W _ => hf W), ← Finset.sum_div, J1, hp]
    have hl1 : l1 = Fintype.card (Space F n m d) * ((Nat.card F : ℝ) ^ d - 1) /
        ((Nat.card F : ℝ) ^ (n * m) - 1) := by field_simp; linarith
    rw [hl1]
    field_simp
  have M2 : DesignMoments.mean (fun W : Space F n m d => (fraction W.1 - p) ^ 2) = v := by
    have hexp : ∀ W : Space F n m d, (fraction W.1 - p) ^ 2 =
        (∑ x : Mat F n m, (if S x ∧ x ∈ W.1 then (1:ℝ) else 0)) ^ 2 /
          ((Nat.card F : ℝ) ^ d - 1) ^ 2 -
        2 * p * (∑ x : Mat F n m, (if S x ∧ x ∈ W.1 then (1:ℝ) else 0)) /
          ((Nat.card F : ℝ) ^ d - 1) + p ^ 2 := by
      intro W; rw [hf W]; field_simp; ring
    unfold DesignMoments.mean
    rw [Finset.sum_congr rfl (fun W _ => hexp W), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, J2, J1]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hvdef, hp]
    by_cases hnm1 : 1 < n * m
    · have hQq : (Nat.card F : ℝ) < (Nat.card F : ℝ) ^ (n * m) := by
        calc (Nat.card F : ℝ) = (Nat.card F : ℝ) ^ 1 := (pow_one _).symm
          _ < (Nat.card F : ℝ) ^ (n * m) := pow_lt_pow_right₀ hq hnm1
      exact var_alg _ _ _ _ l1 l2 _ hG hR hQ hq hQq K1' K2'
    · have h1' : n * m = 1 := by omega
      rw [hc0 h1']
      simp
  have hf0 : ∀ W : Space F n m d, 0 ≤ fraction W.1 := by
    intro W
    rw [hf W]
    apply div_nonneg (Finset.sum_nonneg (fun x _ => by split_ifs <;> norm_num)) (by linarith)
  have hhit : hit F n m d =
      DesignMoments.mean (fun W : Space F n m d => if 0 < fraction W.1 then (1:ℝ) else 0) := by
    unfold hit
    exact card_mean _
  refine ⟨count_formula F n m hm hmn, (hE _).trans M1, (hE _).trans M2, ?_, ?_⟩
  · intro s hs
    have : tail F n m d (p + s) = DesignMoments.mean
        (fun W : Space F n m d => if p + s ≤ fraction W.1 then (1:ℝ) else 0) := by
      unfold tail
      exact card_mean _
    rw [this]
    exact cantelli _ p v s M1 M2 hs
  · intro N K
    have hK : K = ((Nat.card F : ℝ) ^ d - 1) / ((Nat.card F : ℝ) - 1) := block_real F d
    have hN : N = ((Nat.card F : ℝ) ^ (n * m) - 1) / ((Nat.card F : ℝ) - 1) := block_real F (n * m)
    have hKpos : 0 < K := by rw [hK]; apply div_pos <;> linarith
    have hpt : ∀ W : Space F n m d, ∃ k : ℕ, K * fraction W.1 = k ∧ (0 < fraction W.1 ↔ 0 < k) := by
      intro W
      obtain ⟨k, hk⟩ := div_count (F := F) S hS0 hSs W.1
      refine ⟨k, ?_, ?_⟩
      · rw [hf W, hk, hK]
        field_simp
      · rw [hf W, hk]
        constructor
        · intro h
          by_contra h0
          have : k = 0 := by omega
          subst this
          simp at h
        · intro h
          have hk' : (0:ℝ) < k := by exact_mod_cast h
          apply div_pos (mul_pos (by linarith) hk') (by linarith)
    refine ⟨fun hnm1 => ⟨?_, ?_⟩, fun hp0 => ?_⟩
    · rw [hhit]
      have hNne : N - 1 ≠ 0 := by
        have hq2 : (Nat.card F : ℝ) < (Nat.card F : ℝ) ^ (n * m) := by
          calc (Nat.card F : ℝ) = (Nat.card F : ℝ) ^ 1 := (pow_one _).symm
            _ < (Nat.card F : ℝ) ^ (n * m) := pow_lt_pow_right₀ hq hnm1
        have : 1 < N := by
          rw [hN, lt_div_iff₀ (by linarith)]; linarith
        linarith
      rw [← bonf_alg K N p v hKpos.ne' hNne (by rw [hK, hN]; exact hvdef)]
      apply bonf _ p v K M1 M2
      intro W
      obtain ⟨k, hk1, hk2⟩ := hpt W
      have := (nat_pt k _ hk2).2
      have e : K ^ 2 * (fraction W.1) ^ 2 = (K * fraction W.1) ^ 2 := by ring
      rw [e, hk1]
      exact this
    · rw [hhit]
      apply markov _ p v K M1 M2
      intro W
      obtain ⟨k, hk1, hk2⟩ := hpt W
      rw [hk1]
      exact (nat_pt k _ hk2).1
    · rw [hhit]
      exact paley _ p v hf0 M1 M2 hp0

end mat

end OMA.P495084

theorem OMA.solution : type_of% @OMA.S_mo_495084.main := by
  intro F _ _ n m d hm hmn hd hle
  exact OMA.P495084.solution_aux F n m d hm hmn hd hle
