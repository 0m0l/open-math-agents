import OMAStatements.S_mo_420210

/-!
Homogenize the affine forms to vectors in dimension `d + 1`. A large set of
vectors contains a block of disjoint bases of a common subspace. Positive
rescalings balance the evaluations on that block, so approximate basis
evaluations determine a uniform fraction of the signs in every round.
-/

open scoped BigOperators
open Finset Function Module

namespace OMA.MO420210

section Weights

variable {α : Type*} [Fintype α] {r : ℕ}

private noncomputable def mass (W : (Fin r → α) → ℝ) (w : α → ℝ) (b : Fin r → α) : ℝ :=
  W b * ∏ j, w (b j)

private noncomputable def total (W : (Fin r → α) → ℝ) (w : α → ℝ) : ℝ :=
  ∑ b, mass W w b

private noncomputable def marginal (W : (Fin r → α) → ℝ) (w : α → ℝ) (i : α) : ℝ :=
  ∑ b, @ite ℝ (i ∈ Set.range b) (Classical.propDecidable _) (mass W w b) 0

omit [Fintype α] in
private theorem mass_nonneg {W : (Fin r → α) → ℝ} (hW : ∀ b, 0 ≤ W b)
    {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) (b : Fin r → α) : 0 ≤ mass W w b :=
  mul_nonneg (hW _) (prod_nonneg fun _ _ => hw _)

private theorem total_halve [DecidableEq α] {W : (Fin r → α) → ℝ}
    (hW : ∀ b, W b ≠ 0 → Injective b) (w : α → ℝ) (i : α) :
    total W (update w i (w i / 2)) = total W w - marginal W w i / 2 := by
  classical
  unfold total marginal
  rw [sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  by_cases hb : W b = 0
  · simp [mass, hb]
  by_cases hi : i ∈ Set.range b
  · obtain ⟨j, rfl⟩ := hi
    have hj : j ∈ (univ : Finset (Fin r)) := mem_univ _
    have he (k : Fin r) (hk : k ∈ univ.erase j) : b k ≠ b j :=
      fun h => (mem_erase.mp hk).1 (hW b hb h)
    simp only [if_pos (Set.mem_range_self j), mass]
    rw [← mul_prod_erase _ (fun k => update w (b j) (w (b j) / 2) (b k)) hj,
      ← mul_prod_erase _ (fun k => w (b k)) hj, update_self]
    rw [prod_congr rfl (fun k hk => update_of_ne (he k hk) ..)]
    ring
  · have he (j : Fin r) : b j ≠ i := fun h => hi ⟨j, h⟩
    simp [hi, mass, update_of_ne, he]

/-- The product of the masses of the disjoint bases bounds the potential away from zero.
Halving the weight of an index with a large marginal would decrease the potential by a
fixed factor, so weights sufficiently close to the infimum have small marginals. -/
private theorem balanced_weights {k r : ℕ} (hk : 0 < k)
    (W : (Fin r → Fin k × Fin r) → ℝ) (hW : ∀ b, 0 ≤ W b)
    (hWi : ∀ b, W b ≠ 0 → Injective b)
    (hbase : ∀ a : Fin k, 0 < W (fun j => (a, j))) :
    ∃ w : Fin k × Fin r → ℝ, (∀ i, 0 < w i) ∧
      ∀ i, marginal W w i ≤ (4 / (k : ℝ)) * total W w := by
  classical
  obtain ⟨a, -, hmin⟩ := exists_min_image univ (fun a : Fin k => W (fun j => (a, j)))
    ⟨⟨0, hk⟩, mem_univ _⟩
  let δ := W (fun j => (a, j))
  have hδ : 0 < δ := hbase _
  let P (w : Fin k × Fin r → ℝ) := total W w ^ k / ∏ i, w i
  have hlow (w : Fin k × Fin r → ℝ) (hw : ∀ i, 0 < w i) : δ ^ k ≤ P w := by
    apply (le_div_iff₀ (prod_pos fun i _ => hw i)).2
    calc
      _ = ∏ j : Fin k, (δ * ∏ i : Fin r, w (j, i)) := by
        rw [prod_mul_distrib, Fintype.prod_prod_type]
        simp
      _ ≤ ∏ _j : Fin k, total W w := by
        apply prod_le_prod (fun j _ => mul_nonneg hδ.le (prod_nonneg fun i _ => (hw _).le))
        intro j _
        exact (mul_le_mul_of_nonneg_right (hmin j (mem_univ j))
          (prod_nonneg fun i _ => (hw (j, i)).le)).trans
            (single_le_sum (fun b _ => mass_nonneg hW (fun i => (hw i).le) b)
              (mem_univ (fun i => (j, i))))
      _ = _ := by simp
  let S := {p : ℝ | ∃ w, (∀ i, 0 < w i) ∧ P w = p}
  have hS : S.Nonempty := ⟨_, fun _ => 1, fun _ => zero_lt_one, rfl⟩
  have hbdd : BddBelow S := ⟨δ ^ k, by rintro _ ⟨w, hw, rfl⟩; exact hlow w hw⟩
  have hinf : 0 < sInf S := (pow_pos hδ k).trans_le (le_csInf hS fun _ hp => by
    obtain ⟨w, hw, rfl⟩ := hp
    exact hlow w hw)
  obtain ⟨p, ⟨w, hw, rfl⟩, hp⟩ := exists_lt_of_csInf_lt hS (show sInf S < (3/2 : ℝ) * sInf S by linarith)
  refine ⟨w, hw, fun i => le_of_not_gt fun hi => ?_⟩
  let w' := update w i (w i / 2)
  have hw' (j) : 0 < w' j := by
    by_cases h : j = i
    · subst j; simpa [w'] using half_pos (hw i)
    · simpa [w', update_of_ne h] using hw j
  have hprod : ∏ j, w' j = (∏ j, w j) / 2 := by
    rw [← mul_prod_erase _ w' (mem_univ i), ← mul_prod_erase _ w (mem_univ i)]
    simp only [w', update_self]
    rw [prod_congr rfl (fun j hj => update_of_ne (mem_erase.mp hj).1 ..)]
    ring
  have htot' : 0 ≤ total W w' := sum_nonneg fun b _ => mass_nonneg hW (fun j => (hw' j).le) b
  have htot : 0 ≤ total W w := sum_nonneg fun b _ => mass_nonneg hW (fun j => (hw j).le) b
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let a' : ℝ := 2 / k
  have ha : 0 ≤ a' := by positivity
  have hh : total W w' * (1 + a') ≤ total W w := by
    have h1 : total W w' ≤ (1 - a') * total W w := by
      change total W (update w i (w i / 2)) ≤ _
      rw [total_halve hWi]
      dsimp [a']
      simp only [div_eq_mul_inv] at hi ⊢
      linarith only [hi]
    calc
      _ ≤ ((1 - a') * total W w) * (1 + a') := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = (1 - a'^2) * total W w := by ring
      _ ≤ _ := mul_le_of_le_one_left htot (by nlinarith)
  have h3 : 3 ≤ (1 + a') ^ k := by
    have hh := one_add_mul_le_pow (a := a') (by linarith) k
    have ha' : (k : ℝ) * a' = 2 := by dsimp [a']; field_simp
    linarith
  have hpow : 3 * total W w' ^ k ≤ total W w ^ k := by
    rw [mul_comm]
    calc
      _ ≤ total W w' ^ k * (1 + a') ^ k := mul_le_mul_of_nonneg_left h3 (pow_nonneg htot' _)
      _ = (total W w' * (1 + a')) ^ k := (mul_pow ..).symm
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg htot' (by linarith)) hh _
  have hP : P w' ≤ (2/3 : ℝ) * P w := by
    dsimp [P]
    rw [hprod, div_div_eq_mul_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (prod_nonneg fun i _ => (hw i).le)
    linarith
  have hle := csInf_le hbdd (show P w' ∈ S from ⟨w', hw', rfl⟩)
  linarith

end Weights

section Determinants

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {α : Type*} [Fintype α] {r : ℕ}

private theorem sum_update_swap [DecidableEq α] (W : (Fin r → α) → ℝ)
    (f : α → ℝ) (i : α) (j : Fin r) :
    ∑ b, W (update b j i) * f (b j) = (∑ b, if b j = i then W b else 0) * ∑ l, f l := by
  let swap (p : (Fin r → α) × α) := (update p.1 j p.2, p.1 j)
  have hswap : Involutive swap := by
    intro ⟨b, l⟩
    simp [swap]
  let E : ((Fin r → α) × α) ≃ ((Fin r → α) × α) := ⟨swap, swap, hswap, hswap⟩
  have he := E.sum_comp (fun p => if p.1 j = i then W p.1 * f p.2 else 0)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  change (∑ b, ∑ l, if update b j l j = i then W (update b j l) * f (b j) else 0) = _ at he
  simp only [update_self] at he
  calc
    _ = ∑ b, ∑ l, if l = i then W (update b j l) * f (b j) else 0 := by
      apply sum_congr rfl
      intro b _
      rw [sum_ite_eq', if_pos (mem_univ i)]
    _ = _ := he
    _ = _ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro b _
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      split_ifs <;> simp

private theorem sum_positions [DecidableEq α] (W : (Fin r → α) → ℝ)
    (hW : ∀ b, W b ≠ 0 → Injective b) (i : α) :
    ∑ j, ∑ b, (if b j = i then W b else 0) = ∑ b, @ite ℝ (i ∈ Set.range b) (Classical.propDecidable _) (W b) 0 := by
  classical
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases hb : W b = 0
  · simp [hb]
  by_cases hi : i ∈ Set.range b
  · obtain ⟨j, rfl⟩ := hi
    simp only [Set.mem_range_self, if_true]
    simpa only [(hW b hb).eq_iff, mem_univ, if_true] using
      (sum_ite_eq' univ j (fun _ => W b))
  · have hh (j) : b j ≠ i := fun h => hi ⟨j, h⟩
    simp [hi, hh]

private theorem det_coord (e : Basis (Fin r) ℝ V) {v : Fin r → V}
    (hi : LinearIndependent ℝ v) (hs : Submodule.span ℝ (Set.range v) = ⊤)
    (j : Fin r) (y : V) :
    e.det v * (Basis.mk hi hs.ge).repr y j = e.det (update v j y) := by
  have h := congrArg (fun f : V →ₗ[ℝ] ℝ => f y) (e.det_smul_mk_coord_eq_det_update hi hs.ge j)
  exact h

omit [Fintype α] [AddCommGroup V] [Module ℝ V] in
private theorem det_update_comp (v : α → V) (b : Fin r → α) (j : Fin r) (i : α) :
    (v ∘ update b j i) = update (v ∘ b) j (v i) := by
  classical
  ext l
  by_cases h : l = j <;> simp [h]

omit [Fintype α] in
private theorem det_eval_bound (e : Basis (Fin r) ℝ V) (v : α → V)
    (L : V →ₗ[ℝ] ℝ) (b : Fin r → α) (i : α) :
    |e.det (v ∘ b)| * |L (v i)| ≤ ∑ j, |e.det (v ∘ update b j i)| * |L (v (b j))| := by
  classical
  by_cases hb : e.det (v ∘ b) = 0
  · simpa [hb] using (sum_nonneg fun j (_ : j ∈ univ) =>
      mul_nonneg (abs_nonneg (e.det (v ∘ update b j i))) (abs_nonneg (L (v (b j)))))
  obtain ⟨hi, hs⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hb)
  let B := Basis.mk hi hs.ge
  have hsum : L (v i) = ∑ j, B.repr (v i) j * L (v (b j)) := by
    simpa [B, Function.comp_def] using (congrArg L (B.sum_repr (v i))).symm
  calc
    _ = |∑ j, (e.det (v ∘ b) * B.repr (v i) j) * L (v (b j))| := by
      rw [← abs_mul, hsum, mul_sum]
      simp only [mul_assoc]
    _ ≤ _ := by
      refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun j _ => ?_)
      rw [abs_mul, det_coord e hi hs, det_update_comp]

/-- Expand an evaluation in each basis and sum the bounds weighted by their absolute
determinants. Swapping the evaluated index into a basis transfers each coefficient
to the determinant of the resulting basis. -/
private theorem det_marginal_bound (e : Basis (Fin r) ℝ V) (v : α → V)
    (L : V →ₗ[ℝ] ℝ) (i : α) :
    (∑ b : Fin r → α, |e.det (v ∘ b)|) * |L (v i)| ≤
      (∑ b : Fin r → α, @ite ℝ (i ∈ Set.range b) (Classical.propDecidable _) |e.det (v ∘ b)| 0) * ∑ l, |L (v l)| := by
  classical
  rw [sum_mul]
  refine (sum_le_sum fun b _ => det_eval_bound e v L b i).trans_eq ?_
  rw [sum_comm]
  simp_rw [sum_update_swap (fun b => |e.det (v ∘ b)|) (fun l => |L (v l)|), ← sum_mul]
  have hi (b : Fin r → α) (hb : |e.det (v ∘ b)| ≠ 0) : Injective b :=
    (e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (abs_ne_zero.mp hb))).1.injective.of_comp
  rw [sum_positions _ hi]

private theorem packed_geometry {k : ℕ} (hk : 0 < k) (e : Basis (Fin r) ℝ V)
    (v : Fin k × Fin r → V) (hbase : ∀ a : Fin k,
      LinearIndependent ℝ (fun j => v (a, j)) ∧ Submodule.span ℝ (Set.range (fun j => v (a, j))) = ⊤) :
    ∃ (w : Fin k × Fin r → ℝ) (b : Fin r → Fin k × Fin r) (c : Fin k × Fin r → Fin r → ℝ),
      (∀ i, 0 < w i) ∧ (∀ i j, |c i j| ≤ 1) ∧
      (∀ i, ∑ j, c i j • (w (b j) • v (b j)) = w i • v i) ∧
      ∀ (L : V →ₗ[ℝ] ℝ) i, |L (w i • v i)| ≤ (4 / (k : ℝ)) * ∑ l, |L (w l • v l)| := by
  classical
  let W (b : Fin r → Fin k × Fin r) := |e.det (v ∘ b)|
  have hW (a : Fin k) : 0 < W (fun j => (a, j)) :=
    abs_pos.mpr (e.is_basis_iff_det.mp (hbase a)).ne_zero
  have hWi (b : Fin r → Fin k × Fin r) (hb : W b ≠ 0) : Injective b := by
    have hb' : e.det (v ∘ b) ≠ 0 := abs_ne_zero.mp hb
    exact (e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hb')).1.injective.of_comp
  obtain ⟨w, hw, hbal⟩ := balanced_weights hk W (fun _ => abs_nonneg _) hWi hW
  let u (i : Fin k × Fin r) := w i • v i
  have hmass (b : Fin r → Fin k × Fin r) : |e.det (u ∘ b)| = mass W w b := by
    change |e.det (fun j => w (b j) • v (b j))| = _
    rw [e.det.map_smul_univ, smul_eq_mul, abs_mul, abs_of_nonneg (prod_nonneg fun j _ => (hw (b j)).le)]
    exact mul_comm _ _
  obtain ⟨b, -, hb⟩ := exists_max_image univ (fun b : Fin r → Fin k × Fin r => |e.det (u ∘ b)|)
    ⟨fun j => (⟨0, hk⟩, j), mem_univ _⟩
  have hpos : 0 < |e.det (u ∘ b)| := by
    apply lt_of_lt_of_le _ (hb (fun j => (⟨0, hk⟩, j)) (mem_univ _))
    rw [hmass]
    exact mul_pos (hW _) (prod_pos fun j _ => hw _)
  have hne : e.det (u ∘ b) ≠ 0 := abs_ne_zero.mp hpos.ne'
  obtain ⟨hi, hs⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hne)
  let B := Basis.mk hi hs.ge
  refine ⟨w, b, fun i j => B.repr (u i) j, hw, ?_, ?_, ?_⟩
  · intro i j
    have hh := hb (update b j i) (mem_univ _)
    rw [det_update_comp, ← det_coord e hi hs, abs_mul] at hh
    exact (mul_le_mul_iff_right₀ hpos).mp (by simpa only [mul_one] using hh)
  · intro i; simpa [B, Function.comp_def, u] using B.sum_repr (u i)
  · intro L i
    have hh := det_marginal_bound e u L i
    have htEq : total W w = ∑ j : Fin r → Fin k × Fin r, |e.det (u ∘ j)| := by
      simp only [total, hmass]
    have hmEq : marginal W w i = ∑ j : Fin r → Fin k × Fin r,
        @ite ℝ (i ∈ Set.range j) (Classical.propDecidable _) |e.det (u ∘ j)| 0 := by
      unfold marginal
      apply sum_congr rfl
      intro j _
      by_cases hj : i ∈ Set.range j <;> simp only [hj, if_true, if_false, hmass]
    rw [← htEq, ← hmEq] at hh
    have htot : 0 < total W w :=
      hpos.trans_le (hmass b ▸ single_le_sum (fun j _ => mass_nonneg (W := W) (fun _ => abs_nonneg _) (fun j => (hw j).le) j)
        (mem_univ b))
    apply (mul_le_mul_iff_right₀ htot).mp
    calc
      total W w * |L (u i)| ≤ _ := hh
      _ ≤ ((4 / (k : ℝ)) * total W w) * ∑ l, |L (u l)| :=
        mul_le_mul_of_nonneg_right (hbal i) (sum_nonneg fun _ _ => abs_nonneg _)
      _ = _ := by ring

end Determinants

section Packing

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
variable {α : Type*} [DecidableEq α]

private def vspan (v : α → V) (s : Finset α) : Submodule ℝ V := Submodule.span ℝ (v '' (s : Set α))

omit [FiniteDimensional ℝ V] [DecidableEq α] in
private theorem mem_vspan (v : α → V) {s : Finset α} {i : α} (hi : i ∈ s) :
    v i ∈ vspan v s := Submodule.subset_span ⟨i, hi, rfl⟩

private def hasBases (v : α → V) (s : Finset α) (p : Submodule ℝ V) (k : ℕ) : Prop :=
  ∃ f : Fin k × Fin (finrank ℝ p) ↪ α, (∀ a, f a ∈ s) ∧ ∀ a,
    LinearIndependent ℝ (fun j => v (f (a, j))) ∧
      Submodule.span ℝ (Set.range (fun j => v (f (a, j)))) = p

omit [FiniteDimensional ℝ V] [DecidableEq α] in
private theorem basis_indices (v : α → V) (s : Finset α) (p : Submodule ℝ V) (hp : vspan v s = p) :
    ∃ b : Fin (finrank ℝ p) ↪ α, (∀ j, b j ∈ s) ∧ LinearIndependent ℝ (v ∘ b) ∧
      Submodule.span ℝ (Set.range (v ∘ b)) = p := by
  classical
  obtain ⟨κ, a, hai, has, hal⟩ := exists_linearIndependent' ℝ (fun i : s => v i)
  let : Fintype κ := Fintype.ofInjective a hai
  have hspan : Submodule.span ℝ (Set.range ((fun i : s => v i) ∘ a)) = p := by
    rw [has, ← hp, vspan]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_image, mem_coe]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, i.property, hi⟩, fun ⟨i, hm, hi⟩ => ⟨⟨i, hm⟩, hi⟩⟩
  have hcard : Fintype.card κ = finrank ℝ p := by
    rw [← hspan, finrank_span_eq_card hal]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let b : Fin (finrank ℝ p) ↪ α := ⟨fun j => (a (e j)).val, Subtype.val_injective.comp (hai.comp e.injective)⟩
  refine ⟨b, fun j => (a (e j)).property, hal.comp e e.injective, ?_⟩
  convert hspan using 2
  exact e.surjective.range_comp ((fun i : s => v i) ∘ a)

omit [FiniteDimensional ℝ V] in
/-- Repeatedly removing a basis either gives disjoint bases or decreases the span. -/
private theorem pack_or_drop (v : α → V) (p : Submodule ℝ V) (k : ℕ)
    (s : Finset α) (hs : vspan v s ≤ p) :
    hasBases v s p k ∨ ∃ t ⊆ s, s.card ≤ t.card + k * finrank ℝ p ∧ vspan v t < p := by
  classical
  induction k generalizing s with
  | zero =>
    exact Or.inl ⟨⟨fun a => a.1.elim0, fun a => a.1.elim0⟩, fun a => a.1.elim0, fun a => a.elim0⟩
  | succ k ih =>
    by_cases he : vspan v s = p
    · obtain ⟨b, hb, hbi, hbs⟩ := basis_indices v s p he
      let a := univ.map b
      have ha : a ⊆ s := by
        intro i hi
        obtain ⟨j, -, rfl⟩ := mem_map.mp hi
        exact hb j
      have hac : a.card = finrank ℝ p := by simp [a]
      have ht : vspan v (s \ a) ≤ p :=
        (Submodule.span_mono (Set.image_mono (show (↑(s \ a) : Set α) ⊆ ↑s from sdiff_subset))).trans hs
      have hcs : (s \ a).card + finrank ℝ p = s.card := by
        rw [card_sdiff_of_subset ha, ← hac, Nat.sub_add_cancel (card_le_card ha)]
      rcases ih (s \ a) ht with ⟨f, hf, hfs⟩ | ⟨t, hts, hc, hlt⟩
      · let g (x : Fin (k + 1) × Fin (finrank ℝ p)) :=
          Fin.cases (motive := fun _ => α) (b x.2) (fun i => f (i, x.2)) x.1
        have hmem {i j} : f (i, j) ∉ a := (mem_sdiff.mp (hf _)).2
        have hgb (j : Fin (finrank ℝ p)) : b j ∈ a := by simp [a]
        have hgi : Injective g := by
          rintro ⟨i, j⟩ ⟨i', j'⟩ hh
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨a', rfl⟩ <;>
            simp only [g, Fin.cases_zero, Fin.cases_succ] at hh
          · rw [b.injective hh]
          · exact (hmem (hh ▸ hgb j)).elim
          · exact (hmem (hh.symm ▸ hgb j')).elim
          · cases f.injective hh
            rfl
        refine Or.inl ⟨⟨g, hgi⟩, ?_, ?_⟩
        · rintro ⟨i, j⟩
          exact Fin.cases (motive := fun i => g (i, j) ∈ s) (hb j)
            (fun i => (mem_sdiff.mp (hf (i, j))).1) i
        · intro i
          refine Fin.cases (motive := fun i => LinearIndependent ℝ (fun j => v (g (i, j))) ∧
            Submodule.span ℝ (Set.range (fun j => v (g (i, j)))) = p) ?_ ?_ i
          · simpa only [g, Fin.cases_zero, Function.comp_def] using And.intro hbi hbs
          · intro i; simpa only [g, Fin.cases_succ] using hfs i
      · refine Or.inr ⟨t, hts.trans sdiff_subset, ?_, hlt⟩
        rw [Nat.succ_mul]
        omega
    · exact Or.inr ⟨s, Subset.rfl, Nat.le_add_right .., lt_of_le_of_ne hs he⟩

omit [FiniteDimensional ℝ V] [DecidableEq α] in
private theorem hasBases_mono {v : α → V} {s t : Finset α} {p : Submodule ℝ V} {k : ℕ}
    (h : hasBases v s p k) (hst : s ⊆ t) : hasBases v t p k := by
  obtain ⟨f, hf, hb⟩ := h
  exact ⟨f, fun a => hst (hf a), hb⟩

private theorem pack (v : α → V) (k R : ℕ) (s : Finset α)
    (hnz : ∀ i ∈ s, v i ≠ 0) (hR : finrank ℝ (vspan v s) ≤ R)
    (hc : k * R ^ 2 < s.card) :
    ∃ p : Submodule ℝ V, 0 < finrank ℝ p ∧ finrank ℝ p ≤ R ∧ hasBases v s p k := by
  have pos (s : Finset α) (hnz : ∀ i ∈ s, v i ≠ 0) (h : 0 < s.card) : 0 < finrank ℝ (vspan v s) := by
    obtain ⟨i, hi⟩ := card_pos.mp h
    by_contra! hz
    have hb : vspan v s = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
    exact hnz i hi (by simpa only [hb, Submodule.mem_bot] using mem_vspan v hi)
  induction R generalizing s with
  | zero => exact (Nat.not_lt_of_ge hR (pos s hnz (by omega))).elim
  | succ R ih =>
    rcases pack_or_drop v (vspan v s) k s le_rfl with h | ⟨t, hts, ht, hlt⟩
    · exact ⟨_, pos s hnz (Nat.zero_le _ |>.trans_lt hc), hR, h⟩
    have htR : finrank ℝ (vspan v t) ≤ R := by
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    have hmul : k * finrank ℝ (vspan v s) ≤ k * (R + 1) := Nat.mul_le_mul_left _ hR
    have harith : k * R ^ 2 + k * (R + 1) ≤ k * (R + 1) ^ 2 := by
      have h : R ^ 2 + (R + 1) ≤ (R + 1) ^ 2 := by nlinarith
      simpa only [Nat.mul_add] using Nat.mul_le_mul_left k h
    obtain ⟨p, hp, hpR, hb⟩ := ih t (fun i hi => hnz i (hts hi)) htR (by omega)
    exact ⟨p, hp, hpR.trans (Nat.le_succ _), hasBases_mono hb hts⟩

end Packing

section Comparisons

variable {m : ℕ} {β γ : Type*}

private abbrev Term (m : ℕ) := Fin m × ℝ

private def value (u : Fin m → ℝ) (a : Term m) : ℝ := a.2 * u a.1

private inductive Probe (m : ℕ) (β : Type*) where
  | leaf (a : β)
  | fork (a b : Term m) (lt ge : Probe m β)

private noncomputable def read (u : Fin m → ℝ) : Probe m β → β
  | .leaf a => a
  | .fork a b l g => if value u a < value u b then read u l else read u g

private def cost : Probe m β → ℕ
  | .leaf _ => 0
  | .fork _ _ l g => 1 + max (cost l) (cost g)

private def bind : Probe m β → (β → Probe m γ) → Probe m γ
  | .leaf a, f => f a
  | .fork a b l g, f => .fork a b (bind l f) (bind g f)

private theorem read_bind (u : Fin m → ℝ) (P : Probe m β) (f : β → Probe m γ) :
    read u (bind P f) = read u (f (read u P)) := by
  induction P with
  | leaf => rfl
  | fork a b l g hl hg => simp only [bind, read]; split_ifs <;> assumption

private theorem cost_bind (P : Probe m β) (f : β → Probe m γ) (K : ℕ)
    (hf : ∀ a, cost (f a) ≤ K) : cost (bind P f) ≤ cost P + K := by
  induction P with
  | leaf a => simpa [bind, cost] using hf a
  | fork a b l g hl hg =>
    simp only [bind, cost]
    have h := max_le_max hl hg
    rw [max_add_add_right] at h
    omega

private def chooseMax (a : Term m) : List (Term m) → Probe m (Term m)
  | [] => .leaf a
  | b :: l => .fork a b (chooseMax b l) (chooseMax a l)

private theorem cost_chooseMax (a : Term m) (l : List (Term m)) : cost (chooseMax a l) ≤ l.length := by
  induction l generalizing a with
  | nil => simp [chooseMax, cost]
  | cons b l ih =>
    simp only [chooseMax, cost, List.length_cons]
    have := max_le (ih b) (ih a)
    omega

private theorem read_chooseMax (u : Fin m → ℝ) (a : Term m) (l : List (Term m)) :
    let v := value u (read u (chooseMax a l))
    value u a ≤ v ∧ (∀ b ∈ l, value u b ≤ v) ∧
      (∀ R : ℝ, value u a ≤ R → (∀ b ∈ l, value u b ≤ R) → v ≤ R) := by
  induction l generalizing a with
  | nil => simp [chooseMax, read]
  | cons b l ih =>
    simp only [chooseMax, read]
    split_ifs with h
    · obtain ⟨hb, hl, hu⟩ := ih b
      exact ⟨h.le.trans hb, List.forall_mem_cons.mpr ⟨hb, hl⟩,
        fun R _ hR => hu R (hR _ (by simp)) (fun d hd => hR d (by simp [hd]))⟩
    · obtain ⟨ha, hl, hu⟩ := ih a
      exact ⟨ha, List.forall_mem_cons.mpr ⟨(le_of_not_gt h).trans ha, hl⟩,
        fun R hA hR => hu R hA (fun d hd => hR d (by simp [hd]))⟩

private noncomputable def bisect (a b : Term m) : ℕ → ℝ → ℝ → Probe m ℝ
  | 0, c, _ => .leaf c
  | n + 1, c, e => .fork a (b.1, c * b.2)
      (bisect a b n (c - e / 2) (e / 2)) (bisect a b n (c + e / 2) (e / 2))

private theorem cost_bisect (a b : Term m) (n : ℕ) (c e : ℝ) : cost (bisect a b n c e) ≤ n := by
  induction n generalizing c e with
  | zero => rfl
  | succ n ih =>
    simp only [bisect, cost]
    have := max_le (ih (c - e / 2) (e / 2)) (ih (c + e / 2) (e / 2))
    omega

private theorem read_bisect (u : Fin m → ℝ) (a b : Term m) (n : ℕ) (c e : ℝ)
    (he : |value u a - c * value u b| ≤ e * value u b) :
    |value u a - read u (bisect a b n c e) * value u b| ≤ (e / (2 : ℝ)^n) * value u b := by
  induction n generalizing c e with
  | zero => simpa [bisect, read] using he
  | succ n ih =>
    have hd : e / (2 : ℝ)^(n+1) = (e / 2) / (2 : ℝ)^n := by rw [pow_succ, div_div, mul_comm 2]
    rw [hd]
    simp only [bisect, read, value, mul_assoc] at *
    have hA := (abs_le.mp he).1
    have hB := (abs_le.mp he).2
    split_ifs with h
    · apply ih
      apply abs_le.mpr
      constructor <;> linarith
    · apply ih
      apply abs_le.mpr
      constructor <;> linarith [le_of_not_gt h]

private def allProbe : {r : ℕ} → (Fin r → Probe m ℝ) → Probe m (Fin r → ℝ)
  | 0, _ => .leaf Fin.elim0
  | _ + 1, F => bind (F 0) fun a => bind (allProbe (fun j => F j.succ)) fun b => .leaf (Fin.cons a b)

private theorem read_allProbe {r : ℕ} (u : Fin m → ℝ) (F : Fin r → Probe m ℝ) (j : Fin r) :
    read u (allProbe F) j = read u (F j) := by
  induction r with
  | zero => exact j.elim0
  | succ r ih =>
    refine Fin.cases (motive := fun j => read u (allProbe F) j = read u (F j)) ?_ ?_ j
    · simp [allProbe, read_bind, read]
    · intro j
      simpa only [allProbe, read_bind, read, Fin.cons_succ] using ih (fun i => F i.succ) j

private theorem cost_allProbe {r : ℕ} (F : Fin r → Probe m ℝ) (n : ℕ) (h : ∀ j, cost (F j) ≤ n) :
    cost (allProbe F) ≤ r * n := by
  induction r with
  | zero => simp [allProbe, cost]
  | succ r ih =>
    simp only [allProbe, Nat.succ_mul]
    have hb := cost_bind (F 0) (fun a => bind (allProbe (fun j => F j.succ))
      (fun b => Probe.leaf (Fin.cons (α := fun _ => ℝ) a b))) (r * n) (fun _ =>
        (cost_bind _ _ 0 (fun _ => le_rfl)).trans (by
          simpa using ih (fun j => F j.succ) (fun j => h j.succ)))
    have := h 0
    omega

private noncomputable def observe {r : ℕ} (hr : 0 < r) (F : Fin r → Term m) (n : ℕ) :
    Probe m (Option (Term m × (Fin r → ℝ))) :=
  let zero := (F ⟨0, hr⟩ |>.1, 0)
  let l := List.ofFn F ++ List.ofFn (fun j => ((F j).1, -(F j).2))
  bind (chooseMax zero l) fun a => .fork zero a
    (bind (allProbe (fun j => bisect (F j) a n 0 1)) fun q => .leaf (some (a, q))) (.leaf none)

private theorem cost_observe {r : ℕ} (hr : 0 < r) (F : Fin r → Term m) (n : ℕ) :
    cost (observe hr F n) ≤ 2 * r + 1 + r * n := by
  unfold observe
  apply le_trans (cost_bind _ _ (1 + r * n) ?_) ?_
  · intro a
    simp only [cost, max_eq_left (Nat.zero_le _), Nat.add_le_add_iff_left]
    apply le_trans (cost_bind _ _ 0 (fun _ => le_rfl))
    simpa using cost_allProbe _ n (fun j => cost_bisect (F j) a n 0 1)
  · have h := cost_chooseMax ((F ⟨0, hr⟩).1, 0)
      (List.ofFn F ++ List.ofFn (fun j => ((F j).1, -(F j).2)))
    simp only [List.length_append, List.length_ofFn] at h
    omega

private theorem read_observe {r : ℕ} (hr : 0 < r) (F : Fin r → Term m) (n : ℕ)
    (u : Fin m → ℝ) (R : ℝ) (hR : 0 ≤ R) (hF : ∀ j, |value u (F j)| ≤ R) :
    match read u (observe hr F n) with
    | none => ∀ j, value u (F j) = 0
    | some (a, q) => 0 < value u a ∧ value u a ≤ R ∧
        ∀ j, |value u (F j) - q j * value u a| ≤ (1 / (2 : ℝ)^n) * value u a := by
  let zero : Term m := ((F ⟨0, hr⟩).1, 0)
  let l := List.ofFn F ++ List.ofFn (fun j => ((F j).1, -(F j).2))
  let a := read u (chooseMax zero l)
  obtain ⟨h0, hl, hu⟩ := read_chooseMax u zero l
  change value u zero ≤ value u a at h0
  have hz : value u zero = 0 := zero_mul _
  have hab (j) : |value u (F j)| ≤ value u a := by
    apply abs_le.mpr
    have hp := hl (F j) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
    have hn := hl ((F j).1, -(F j).2) (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
    change -((F j).2) * u (F j).1 ≤ value u a at hn
    exact ⟨by linarith [show value u (F j) = (F j).2 * u (F j).1 from rfl, neg_mul (F j).2 (u (F j).1)], hp⟩
  have hau : value u a ≤ R := by
    apply hu R (hz ▸ hR)
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      exact (le_abs_self _).trans (hF j)
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
      change -((F j).2) * u (F j).1 ≤ R
      rw [neg_mul]
      exact (neg_le_abs _).trans (hF j)
  unfold observe
  simp only [read_bind, read]
  split_ifs with ha
  · change value u zero < value u a at ha
    rw [hz] at ha
    refine ⟨ha, hau, fun j => ?_⟩
    rw [read_allProbe]
    apply read_bisect
    simpa using hab j
  · change ¬ value u zero < value u a at ha
    rw [hz] at ha
    intro j
    exact abs_eq_zero.mp (le_antisymm ((hab j).trans (le_of_not_gt ha)) (abs_nonneg _))

end Comparisons

section Certificates

private def estimate {α : Type*} {r : ℕ} (c : α → Fin r → ℝ) (q : Fin r → ℝ) (i : α) : ℝ :=
  ∑ j, c i j * q j

private noncomputable def certified {α : Type*} [Fintype α] {r : ℕ} (n : ℕ)
    (c : α → Fin r → ℝ) (q : Fin r → ℝ) : Finset α :=
  univ.filter (fun i => (r : ℝ) / (2 : ℝ)^n < |estimate c q i|)

/-- A substantial set of signs can be read from approximations to the basis evaluations. -/
private theorem certified_spec {α : Type*} [Fintype α] {k r n : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hn : 16 * (r : ℝ)^2 ≤ (2 : ℝ)^n) (hnα : Fintype.card α = k * r)
    (v : α → ℝ) (b : Fin r → α) (c : α → Fin r → ℝ) (q : Fin r → ℝ) (A : ℝ)
    (hc : ∀ i j, |c i j| ≤ 1) (hs : ∀ i, ∑ j, c i j * v (b j) = v i)
    (hbal : ∀ i, |v i| ≤ (4 / (k : ℝ)) * ∑ l, |v l|)
    (hA : 0 < A) (hmax : A ≤ (4 / (k : ℝ)) * ∑ l, |v l|)
    (hq : ∀ j, |v (b j) - q j * A| ≤ (1 / (2 : ℝ)^n) * A) :
    (∀ i ∈ certified n c q, (v i ≤ 0 ↔ estimate c q i ≤ 0)) ∧ k ≤ 8 * (certified n c q).card := by
  classical
  let E := (r : ℝ) / (2 : ℝ)^n
  let S := ∑ i, |v i|
  have he (i : α) : |v i - estimate c q i * A| ≤ E * A := by
    change |v i - (∑ j, c i j * q j) * A| ≤ _
    rw [← hs i, sum_mul, ← sum_sub_distrib]
    calc
      _ ≤ ∑ j, |c i j * v (b j) - c i j * q j * A| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin r, (1 / (2 : ℝ)^n) * A := by
        apply sum_le_sum
        intro j _
        rw [mul_assoc (c i j), ← mul_sub, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hc i j)).trans (hq j)
      _ = _ := by simp [E]; ring
  have hE : 0 ≤ E := by positivity
  constructor
  · intro i hi
    have hi' : E < |estimate c q i| := (mem_filter.mp hi).2
    have hp := mul_lt_mul_of_pos_right hi' hA
    have hlo := (abs_le.mp (he i)).1
    have hhi := (abs_le.mp (he i)).2
    rcases le_or_gt (estimate c q i) 0 with hz | hz
    · rw [abs_of_nonpos hz] at hp
      exact ⟨fun _ => hz, fun _ => by linarith⟩
    · rw [abs_of_pos hz] at hp
      exact ⟨fun h => by linarith, fun h => (hz.not_ge h).elim⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  have hS : 0 < S := by
    by_contra! h
    exact (hA.trans_le hmax).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
  let lim := S / (2 * ((k : ℝ) * (r : ℝ)))
  have hlim : 0 ≤ lim := by positivity
  have hsmall : 2 * E * A ≤ lim := calc
    _ ≤ 2 * E * ((4 / (k : ℝ)) * S) := mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = (16 * (r : ℝ)^2 / (2 : ℝ)^n) * lim := by
      dsimp [E, lim]
      field_simp
      ring
    _ ≤ lim := mul_le_of_le_one_left hlim ((div_le_iff₀ (by positivity)).2 (by simpa using hn))
  have hnot (i : α) (hi : i ∉ certified n c q) : |v i| ≤ lim := by
    have hi' : |estimate c q i| ≤ E := le_of_not_gt (fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩))
    calc
      _ = |(v i - estimate c q i * A) + estimate c q i * A| := by ring_nf
      _ ≤ |v i - estimate c q i * A| + |estimate c q i * A| := abs_add_le _ _
      _ ≤ 2 * E * A := by
        rw [abs_mul, abs_of_pos hA]
        linarith [he i, mul_le_mul_of_nonneg_right hi' hA.le]
      _ ≤ _ := hsmall
  have hcount : S ≤ (Fintype.card α : ℝ) * lim + ((certified n c q).card : ℝ) * ((4 / (k : ℝ)) * S) := by
    calc
      _ ≤ ∑ i, (lim + if i ∈ certified n c q then (4 / (k : ℝ)) * S else 0) := by
        apply sum_le_sum
        intro i _
        by_cases hi : i ∈ certified n c q
        · rw [if_pos hi]; exact (hbal i).trans (le_add_of_nonneg_left hlim)
        · simpa only [if_neg hi, add_zero] using hnot i hi
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp [nsmul_eq_mul]
  rw [hnα, Nat.cast_mul] at hcount
  have hcancel : (k : ℝ) * (r : ℝ) * lim = S / 2 := by
    dsimp [lim]
    field_simp
  rw [hcancel] at hcount
  have h1 : S / 2 ≤ (((certified n c q).card : ℝ) * (4 / (k : ℝ))) * S := by
    rw [mul_assoc]
    linarith
  have h2 := (le_div_iff₀ hk').mp (show (1/2 : ℝ) ≤ ((certified n c q).card : ℝ) * 4 / k by
    rw [mul_div_assoc]
    exact (mul_le_mul_iff_right₀ hS).mp (by simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1))
  exact_mod_cast (show (k : ℝ) ≤ 8 * ((certified n c q).card : ℝ) by linarith)

private theorem batch {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (v : Fin m → V) (s : Finset (Fin m)) {p : Submodule ℝ V} {k n : ℕ}
    (hk : 0 < k) (hr : 0 < finrank ℝ p) (hpack : hasBases v s p k)
    (hn : 16 * (finrank ℝ p : ℝ)^2 ≤ (2 : ℝ)^n) :
    ∃ P : Probe m (Finset (Fin m) × Bool), cost P ≤ 2 * finrank ℝ p + 1 + finrank ℝ p * n ∧
      ∀ L : V →ₗ[ℝ] ℝ, let y := read (L ∘ v) P
        y.1 ⊆ s ∧ k ≤ 8 * y.1.card ∧ (y.2 = true ↔ ∀ i ∈ y.1, L (v i) ≤ 0) := by
  classical
  let r := finrank ℝ p
  obtain ⟨f, hf, hbase⟩ := hpack
  have hp (i : Fin k × Fin r) : v (f i) ∈ p := by
    apply (hbase i.1).2.le
    exact Submodule.subset_span ⟨i.2, by cases i; rfl⟩
  let g (i : Fin k × Fin r) : p := ⟨v (f i), hp i⟩
  have hbase' (a : Fin k) : LinearIndependent ℝ (fun j => g (a, j)) ∧
      Submodule.span ℝ (Set.range (fun j => g (a, j))) = ⊤ := by
    have hli : LinearIndependent ℝ (fun j => g (a, j)) := (hbase a).1.of_comp p.subtype
    exact ⟨hli, hli.span_eq_top_of_card_eq_finrank' (by simp [r])⟩
  obtain ⟨w, b, c, hw, hc, hsum, hbal⟩ := packed_geometry hk (finBasis ℝ p) g hbase'
  let F (j : Fin r) : Term m := (f (b j), w (b j))
  let P := observe hr F n
  let answer : Option (Term m × (Fin r → ℝ)) → Finset (Fin m) × Bool
    | none => (univ.map f, true)
    | some (_, q) => ((certified n c q).map f, decide (∀ i ∈ certified n c q, estimate c q i ≤ 0))
  refine ⟨bind P (fun z => .leaf (answer z)), ?_, ?_⟩
  · exact (cost_bind _ _ 0 (fun _ => le_rfl)).trans (by simpa [P, r] using cost_observe hr F n)
  intro L
  let L' := L.comp p.subtype
  let u := L ∘ v
  let z (i : Fin k × Fin r) := L' (w i • g i)
  have hz (i : Fin k × Fin r) : z i = w i * L (v (f i)) := by simp [z, L', g]
  have hz' (i : Fin k × Fin r) : z i ≤ 0 ↔ L (v (f i)) ≤ 0 := by
    simpa only [hz, mul_zero] using (mul_le_mul_iff_right₀ (hw i) :
      w i * L (v (f i)) ≤ w i * 0 ↔ L (v (f i)) ≤ 0)
  have hs (i : Fin k × Fin r) : ∑ j, c i j * z (b j) = z i := by
    simpa [z] using congrArg L' (hsum i)
  have hv (j : Fin r) : value u (F j) = z (b j) := by rw [hz]; rfl
  have ho := read_observe hr F n u ((4 / (k : ℝ)) * ∑ l, |z l|)
    (by positivity) (fun j => hv j ▸ hbal L' (b j))
  dsimp only
  rw [read_bind, read]
  change (answer (read u P)).1 ⊆ s ∧ k ≤ 8 * (answer (read u P)).1.card ∧ _
  dsimp only [P]
  cases h : read u (observe hr F n) with
  | none =>
    rw [h] at ho
    simp only [answer, card_map, card_univ, Fintype.card_prod, Fintype.card_fin]
    refine ⟨fun i hi => ?_, ?_, ⟨fun _ i hi => ?_, fun _ => by trivial⟩⟩
    · obtain ⟨a, -, rfl⟩ := mem_map.mp hi
      exact hf a
    · have hkr := Nat.le_mul_of_pos_right k hr
      omega
    · obtain ⟨a, -, rfl⟩ := mem_map.mp hi
      apply (hz' a).mp
      rw [← hs a]
      simp only [← hv, ho, mul_zero, sum_const_zero, le_refl]
  | some obs =>
    obtain ⟨a, q⟩ := obs
    rw [h] at ho
    obtain ⟨ha, ham, haq⟩ := ho
    have hq (j : Fin r) : |z (b j) - q j * value u a| ≤ (1 / (2 : ℝ)^n) * value u a := hv j ▸ haq j
    obtain ⟨hsg, hcnt⟩ := certified_spec hk hr hn (by simp [r]) z b c q (value u a) hc hs (hbal L') ha ham hq
    simp only [answer, card_map, decide_eq_true_eq]
    refine ⟨fun i hi => ?_, hcnt, ⟨fun h i hi => ?_, fun h i hi => ?_⟩⟩
    · obtain ⟨j, -, rfl⟩ := mem_map.mp hi
      exact hf j
    · obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
      exact (hz' j).mp ((hsg j hj).mpr (h j hj))
    · exact (hsg i hi).mp ((hz' i).mpr (h (f i) (mem_map.mpr ⟨i, hi, rfl⟩)))

end Certificates

section Recursion

variable {m : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private def scan : List (Fin m) → Probe m Bool
  | [] => .leaf true
  | i :: l => .fork (i, 0) (i, 1) (.leaf false) (scan l)

private theorem cost_scan (l : List (Fin m)) : cost (scan l) ≤ l.length := by
  induction l with
  | nil => simp [scan, cost]
  | cons i l ih => simp [scan, cost]; omega

private theorem read_scan (u : Fin m → ℝ) (l : List (Fin m)) :
    read u (scan l) = true ↔ ∀ i ∈ l, u i ≤ 0 := by
  induction l with
  | nil => simp [scan, read]
  | cons i l ih =>
    simp only [scan, read, value, zero_mul, one_mul, List.forall_mem_cons]
    split_ifs with h
    · simp [h.not_ge]
    · simp [ih, le_of_not_gt h]

private def epochSize (D : ℕ) : ℕ := 32 * D ^ 2
private noncomputable def ratio (D : ℕ) : ℝ := 1 - 1 / (epochSize D : ℝ)
private def roundCost (D n : ℕ) : ℕ := 2 * D^2 + 2 * D + 1 + D * n

private theorem epoch_pos {D : ℕ} (hD : 0 < D) : 0 < epochSize D := by
  unfold epochSize
  positivity

private theorem ratio_nonneg {D : ℕ} (hD : 0 < D) : 0 ≤ ratio D := by
  have h : (1 : ℝ) ≤ epochSize D := by exact_mod_cast epoch_pos hD
  unfold ratio
  exact sub_nonneg.mpr (div_le_one_of_le₀ h (by linarith))

/-- Each round either finishes the search or removes at least a `1 / (32 * D²)` fraction of the constraints. -/
private theorem solve (v : Fin m → V) (D n : ℕ) (hD : 0 < D) (hV : finrank ℝ V ≤ D)
    (hn : 16 * (D : ℝ)^2 ≤ (2 : ℝ)^n) (t : ℕ)
    (s : Finset (Fin m)) (hnz : ∀ i ∈ s, v i ≠ 0)
    (ht : (s.card : ℝ) * ratio D ^ t < 1) :
    ∃ T : Probe m Bool, cost T ≤ roundCost D n * t ∧
      ∀ L : V →ₗ[ℝ] ℝ, read (L ∘ v) T = true ↔ ∀ i ∈ s, L (v i) ≤ 0 := by
  classical
  induction t generalizing s with
  | zero =>
    have h : s.card = 0 := by
      simp only [pow_zero, mul_one] at ht
      exact Nat.lt_one_iff.mp (by exact_mod_cast ht)
    simp only [card_eq_zero.mp h, notMem_empty, false_implies, implies_true]
    exact ⟨.leaf true, by simp [cost], fun _ => by simp [read]⟩
  | succ t ih =>
    by_cases hsmall : s.card < 2 * D^2
    · refine ⟨scan s.toList, (cost_scan _).trans ?_, ?_⟩
      · rw [length_toList, Nat.mul_succ]
        dsimp [roundCost]
        omega
      · intro L
        simpa [Function.comp_def] using (read_scan (L ∘ v) s.toList)
    have hden : 0 < 2 * D^2 := by positivity
    let k := s.card / (2 * D^2)
    have hk : 0 < k := Nat.div_pos (le_of_not_gt hsmall) hden
    have hks : (2 * D^2) * k ≤ s.card := Nat.mul_div_le _ _
    have hkn : k * D^2 < s.card := by
      have hp : 0 < k * D^2 := by positivity
      nlinarith only [hp, hks]
    have hnext : s.card < (2 * D^2) * (k + 1) := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hden).mp (Nat.lt_succ_self k)
    have hupper : s.card ≤ 4 * D^2 * k := by
      have h := Nat.mul_le_mul_left (2 * D^2) (show k + 1 ≤ 2 * k by omega)
      nlinarith only [h, hnext]
    have hfs : finrank ℝ (vspan v s) ≤ D :=
      (Submodule.finrank_le (vspan v s)).trans hV
    obtain ⟨p, hr, hp, hpack⟩ := pack v k D s hnz hfs hkn
    have hpn : 16 * (finrank ℝ p : ℝ)^2 ≤ (2 : ℝ)^n :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp) 2)
        (by norm_num : (0 : ℝ) ≤ 16)).trans hn
    obtain ⟨P, hP, hread⟩ := batch v s hk hr hpack hpn
    have hP' : cost P ≤ roundCost D n := by
      have hmul := Nat.mul_le_mul_right n hp
      dsimp [roundCost]
      omega
    have hcont (y : Finset (Fin m) × Bool) :
        ∃ Q : Probe m Bool, cost Q ≤ roundCost D n * t ∧
          ∀ L : V →ₗ[ℝ] ℝ, read (L ∘ v) P = y →
            (read (L ∘ v) Q = true ↔ ∀ i ∈ s, L (v i) ≤ 0) := by
      have hy (L : V →ₗ[ℝ] ℝ) (h : read (L ∘ v) P = y) := by
        simpa [h] using hread L
      by_cases hvalid : y.1 ⊆ s ∧ k ≤ 8 * y.1.card
      · by_cases hok : y.2 = true
        · have hsA : s.card ≤ epochSize D * y.1.card := calc
            _ ≤ 4 * D^2 * k := hupper
            _ ≤ 4 * D^2 * (8 * y.1.card) := Nat.mul_le_mul_left _ hvalid.2
            _ = _ := by unfold epochSize; ring
          have hsA' : (s.card : ℝ) ≤ (epochSize D : ℝ) * y.1.card := by exact_mod_cast hsA
          have hA : (0 : ℝ) < epochSize D := by exact_mod_cast epoch_pos hD
          have hs' : ((s \ y.1).card : ℝ) ≤ ratio D * s.card := by
            rw [card_sdiff_of_subset hvalid.1, Nat.cast_sub (card_le_card hvalid.1), ratio, sub_mul, one_mul]
            have h : (s.card : ℝ) / epochSize D ≤ y.1.card := (div_le_iff₀ hA).mpr (by rwa [mul_comm])
            rw [one_div, inv_mul_eq_div]
            exact sub_le_sub_left h _
          have ht' : ((s \ y.1).card : ℝ) * ratio D ^ t < 1 := calc
            _ ≤ (ratio D * s.card) * ratio D ^ t :=
              mul_le_mul_of_nonneg_right hs' (pow_nonneg (ratio_nonneg hD) _)
            _ = (s.card : ℝ) * ratio D ^ (t + 1) := by rw [pow_succ]; ring
            _ < 1 := ht
          obtain ⟨Q, hQ, hQr⟩ := ih (s \ y.1) (fun i hi => hnz i (mem_sdiff.mp hi).1) ht'
          refine ⟨Q, hQ, fun L h => ?_⟩
          have hgood := (hy L h).2.2.mp hok
          rw [hQr]
          exact ⟨fun h i hi => if hia : i ∈ y.1 then hgood i hia else h i (mem_sdiff.mpr ⟨hi, hia⟩),
            fun h i hi => h i (mem_sdiff.mp hi).1⟩
        · refine ⟨.leaf false, by simp [cost], fun L h => ?_⟩
          simp only [read, Bool.false_eq_true, false_iff]
          exact fun hs => hok ((hy L h).2.2.mpr fun i hi => hs i (hvalid.1 hi))
      · exact ⟨.leaf false, by simp [cost], fun L h => (hvalid ⟨(hy L h).1, (hy L h).2.1⟩).elim⟩
    choose Q hQc hQr using hcont
    refine ⟨bind P Q, ?_, fun L => ?_⟩
    · calc
        _ ≤ cost P + roundCost D n * t := cost_bind P Q _ hQc
        _ ≤ _ := by rw [Nat.mul_succ]; omega
    · rw [read_bind]
      exact hQr (read (L ∘ v) P) L rfl

private theorem epoch_half {D : ℕ} (hD : 0 < D) : ratio D ^ epochSize D ≤ (1/2 : ℝ) := by
  let A := epochSize D
  have hA : (0 : ℝ) < A := by exact_mod_cast epoch_pos hD
  let e : ℝ := 1 / A
  have he : 0 < e := by positivity
  have hpow : 2 ≤ (1 + e) ^ A := by
    have h := one_add_mul_le_pow (a := e) (by linarith) A
    have hh : (A : ℝ) * e = 1 := by dsimp [e]; field_simp
    linarith
  have hmul : ratio D * (1 + e) ≤ 1 := by
    change (1 - e) * (1 + e) ≤ 1
    nlinarith [sq_nonneg e]
  have h := pow_le_pow_left₀ (mul_nonneg (ratio_nonneg hD) (by positivity : 0 ≤ 1 + e)) hmul A
  rw [mul_pow, one_pow] at h
  have hh := (mul_le_mul_of_nonneg_left hpow (pow_nonneg (ratio_nonneg hD) A)).trans h
  linarith

private theorem enough_rounds (m D : ℕ) (hD : 0 < D) :
    (m : ℝ) * ratio D ^ (epochSize D * (1 + Nat.log 2 (m + 1))) < 1 := by
  let L := 1 + Nat.log 2 (m + 1)
  have hm : (m : ℝ) < (2 : ℝ)^L := by
    have hh : m + 1 < 2^L := by
      simpa only [L, Nat.succ_eq_add_one, Nat.add_comm 1] using
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 1))
    exact_mod_cast (Nat.lt_of_succ_lt hh)
  rw [pow_mul]
  calc
    _ ≤ (m : ℝ) * (1/2 : ℝ)^L := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg (ratio_nonneg hD) _) (epoch_half hD) _) (by positivity)
    _ < 1 := by
      rw [div_pow, one_pow, mul_one_div]
      exact (div_lt_one (by positivity)).mpr hm

end Recursion

open S_mo_420210

private def queryTree {m : ℕ} : Probe m Bool → QueryTree m
  | .leaf b => .leaf b
  | .fork a b l g => .compare a.1 b.1 a.2 b.2 (queryTree l) (queryTree g) (queryTree g)

private theorem depth_queryTree {m : ℕ} (T : Probe m Bool) : depth (queryTree T) = cost T := by
  induction T with
  | leaf => rfl
  | fork a b l g hl hg => simp only [queryTree, depth, cost, max_self, hl, hg]

private theorem run_queryTree {d m : ℕ} (H : Fin m → AffineForm d) (x : Fin d → ℝ) (T : Probe m Bool) :
    run H x (queryTree T) = read (fun i => evaluate (H i) x) T := by
  induction T with
  | leaf => rfl
  | fork a b l g hl hg =>
    simp only [queryTree, run, read, value, sub_lt_zero, ite_self, hl, hg]
    by_cases h : a.2 * evaluate (H a.1) x < b.2 * evaluate (H b.1) x <;> simp [h]

private def linearEvaluation {d : ℕ} (x : Fin d → ℝ) : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ :=
  ∑ j : Fin (d + 1), Fin.snoc (α := fun _ => ℝ) x 1 j • LinearMap.proj j

private theorem linearEvaluation_snoc {d : ℕ} (x : Fin d → ℝ) (A : AffineForm d) :
    linearEvaluation x (Fin.snoc A.normal A.constant) = evaluate A x := by
  unfold linearEvaluation evaluate
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  rw [Fin.sum_univ_castSucc]
  simp [mul_comm]

private def precision (D : ℕ) : ℕ := 2 * (1 + Nat.log 2 (D + 1)) + 4

private theorem precision_spec (D : ℕ) : 16 * (D : ℝ)^2 ≤ (2 : ℝ) ^ precision D := by
  have hD : (D : ℝ) ≤ (2 : ℝ)^(1 + Nat.log 2 (D + 1)) := by
    exact_mod_cast (show D ≤ 2 ^ (1 + Nat.log 2 (D + 1)) from
      (Nat.le_succ D).trans (by simpa only [Nat.succ_eq_add_one, add_comm 1] using
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (D + 1)).le))
  unfold precision
  rw [pow_add, mul_comm 2 (1 + Nat.log 2 (D + 1)), pow_mul]
  norm_num
  rw [mul_comm 16]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hD 2) (by norm_num : (0 : ℝ) ≤ 16)

private theorem cost_bound (D : ℕ) (hD : 0 < D) :
    roundCost D (precision D) ≤ 12 * D^2 * (1 + Nat.log 2 (D + 1)) := by
  let L := 1 + Nat.log 2 (D + 1)
  have h1 : 0 < L := by simp [L]
  have h2 : D ≤ D^2 := by nlinarith
  have h3 := Nat.mul_le_mul_right L h2
  have h4 : D^2 ≤ D^2 * L := Nat.le_mul_of_pos_right _ h1
  change 2 * D^2 + 2 * D + 1 + D * (2 * L + 4) ≤ 12 * D^2 * L
  nlinarith only [h2, h3, h4, hD]

end OMA.MO420210

open OMA.MO420210 OMA.S_mo_420210 in
theorem OMA.solution : type_of% @OMA.S_mo_420210.main := by
  classical
  refine ⟨384, by decide, fun d m H => ?_⟩
  let D := d + 1
  let v (i : Fin m) : Fin D → ℝ := Fin.snoc (H i).normal (H i).constant
  let s : Finset (Fin m) := univ.filter (fun i => v i ≠ 0)
  have hD : 0 < D := Nat.succ_pos d
  let t := epochSize D * (1 + Nat.log 2 (m + 1))
  have hs : s.card ≤ m := (card_le_card (filter_subset _ _)).trans (by simp)
  have ht : (s.card : ℝ) * ratio D ^ t < 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (pow_nonneg (ratio_nonneg hD) _)).trans_lt
      (enough_rounds m D hD)
  obtain ⟨T, hT, hTr⟩ := solve v D (precision D) hD (by simp) (precision_spec D)
    t s (fun i hi => (mem_filter.mp hi).2) ht
  refine ⟨queryTree T, ?_, ?_⟩
  · rw [depth_queryTree]
    calc
      _ ≤ roundCost D (precision D) * t := hT
      _ ≤ (12 * D^2 * (1 + Nat.log 2 (D + 1))) * t := Nat.mul_le_mul_right _ (cost_bound D hD)
      _ = _ := by dsimp [t, epochSize, D]; ring
  · intro x
    have he (i : Fin m) : linearEvaluation x (v i) = evaluate (H i) x := linearEvaluation_snoc x (H i)
    have he' : (fun i => evaluate (H i) x) = linearEvaluation x ∘ v := funext fun i => (he i).symm
    rw [run_queryTree, he', hTr]
    simp_rw [← he]
    refine ⟨fun h i => ?_, fun h i _ => h i⟩
    by_cases hn : v i = 0
    · rw [hn, map_zero]
    · exact h i (mem_filter.mpr ⟨mem_univ _, hn⟩)
