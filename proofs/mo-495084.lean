import OMAStatements.S_mo_495084
import Mathlib

namespace OMA.P495084

open Module Finset

section Generic
variable {F : Type*} [Field F] [Fintype F]
variable {E : Type*} [AddCommGroup E] [Module F E] [Fintype E]

abbrev Sp (F E : Type*) [Field F] [AddCommGroup E] [Module F E] (d : ℕ) :=
  {V : Submodule F E // finrank F V = d}

theorem exists_equiv_of_li {k : ℕ} {v w : Fin k → E} (hv : LinearIndependent F v)
    (hw : LinearIndependent F w) : ∃ g : E ≃ₗ[F] E, ∀ i, g (v i) = w i := by
  let f := hv.linearCombinationEquiv.symm ≪≫ₗ hw.linearCombinationEquiv
  have : FiniteDimensional F (Submodule.span F (Set.range v)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range _)
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, fun i => ?_⟩
  have h1 : hv.linearCombinationEquiv (Finsupp.single i 1) = ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ := by
    ext; simp
  have h2 : hw.linearCombinationEquiv (Finsupp.single i 1) = ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩ := by
    ext; simp
  have := hg ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  rw [← this, ← h1]
  simp [f, h2]

open Classical in
noncomputable def cnt2 (d : ℕ) [Fintype (Sp F E d)] (x y : E) : ℕ :=
  (univ.filter (fun W : Sp F E d => x ∈ W.1 ∧ y ∈ W.1)).card

def mapSp (d : ℕ) (g : E ≃ₗ[F] E) : Sp F E d ≃ Sp F E d where
  toFun W := ⟨W.1.map (g : E →ₗ[F] E), by rw [LinearEquiv.finrank_map_eq]; exact W.2⟩
  invFun W := ⟨W.1.map (g.symm : E →ₗ[F] E), by rw [LinearEquiv.finrank_map_eq]; exact W.2⟩
  left_inv W := by
    apply Subtype.ext
    ext x
    simp [Submodule.mem_map_equiv]
  right_inv W := by
    apply Subtype.ext
    ext x
    simp [Submodule.mem_map_equiv]

theorem cnt2_map (d : ℕ) [Fintype (Sp F E d)] (g : E ≃ₗ[F] E) (x y : E) :
    cnt2 (F := F) d (g x) (g y) = cnt2 (F := F) d x y := by
  classical
  unfold cnt2
  symm
  apply Finset.card_equiv (mapSp d g)
  intro W
  simp [mapSp, Submodule.mem_map_equiv]

theorem cnt2_const1 (d : ℕ) [Fintype (Sp F E d)] {x x' : E} (hx : x ≠ 0) (hx' : x' ≠ 0) :
    cnt2 (F := F) d x x = cnt2 (F := F) d x' x' := by
  have hv : LinearIndependent F ![x] := by
    rw [linearIndependent_unique_iff]; simpa using hx
  have hw : LinearIndependent F ![x'] := by
    rw [linearIndependent_unique_iff]; simpa using hx'
  obtain ⟨g, hg⟩ := exists_equiv_of_li hv hw
  have := hg 0
  simp only [Matrix.cons_val_fin_one] at this
  rw [← this, cnt2_map]

def LIP (x y : E) : Prop := x ≠ 0 ∧ y ∉ Submodule.span F {x}

omit [Fintype F] [Fintype E] in
theorem li_of_LIP {x y : E} (h : LIP (F := F) x y) : LinearIndependent F ![x, y] := by
  rw [LinearIndependent.pair_iff' h.1]
  intro a ha
  exact h.2 (Submodule.mem_span_singleton.mpr ⟨a, ha⟩)

theorem cnt2_const2 (d : ℕ) [Fintype (Sp F E d)] {x y x' y' : E} (h : LIP (F := F) x y)
    (h' : LIP (F := F) x' y') :
    cnt2 (F := F) d x y = cnt2 (F := F) d x' y' := by
  obtain ⟨g, hg⟩ := exists_equiv_of_li (li_of_LIP h) (li_of_LIP h')
  have h0 := hg 0
  have h1 := hg 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [← h0, ← h1, cnt2_map]

open Classical in
theorem card_mem (W : Submodule F E) :
    (univ.filter (fun x : E => x ∈ W)).card = Fintype.card F ^ finrank F W := by
  rw [← Module.card_eq_pow_finrank (K := F) (V := W)]
  rw [Fintype.card_subtype]

open Classical in
theorem card_mem_ne (W : Submodule F E) :
    (univ.filter (fun x : E => x ≠ 0 ∧ x ∈ W)).card = Fintype.card F ^ finrank F W - 1 := by
  rw [← card_mem W]
  have : univ.filter (fun x : E => x ≠ 0 ∧ x ∈ W) = (univ.filter (fun x : E => x ∈ W)).erase 0 := by
    ext x; simp [and_comm]
  rw [this, Finset.card_erase_of_mem (by simp)]

open Classical in
theorem card_span_ne {x : E} (hx : x ≠ 0) :
    (univ.filter (fun y : E => y ≠ 0 ∧ y ∈ Submodule.span F {x})).card = Fintype.card F - 1 := by
  rw [card_mem_ne, finrank_span_singleton hx, pow_one]

open Classical in
theorem inner_single (W : Submodule F E) :
    ∑ x ∈ univ.filter (fun x : E => x ≠ 0), (if x ∈ W then 1 else 0) =
      Fintype.card F ^ finrank F W - 1 := by
  rw [← Finset.sum_filter, Finset.filter_filter, ← Finset.card_eq_sum_ones, card_mem_ne]

open Classical in
theorem inner_pair_y (W : Submodule F E) {x : E} (hx : x ≠ 0) (hxW : x ∈ W) :
    (univ.filter (fun y : E => y ∉ Submodule.span F {x} ∧ y ∈ W)).card =
      Fintype.card F ^ finrank F W - Fintype.card F := by
  have hsub : univ.filter (fun y : E => y ∈ Submodule.span F {x}) ⊆ univ.filter (fun y : E => y ∈ W) := by
    intro y; simp only [mem_filter, mem_univ, true_and]
    intro hy
    exact (Submodule.span_le.mpr (by simpa using hxW)) hy
  have : univ.filter (fun y : E => y ∉ Submodule.span F {x} ∧ y ∈ W) =
      univ.filter (fun y : E => y ∈ W) \ univ.filter (fun y : E => y ∈ Submodule.span F {x}) := by
    ext y; simp [and_comm]
  rw [this, Finset.card_sdiff_of_subset hsub, card_mem, card_mem, finrank_span_singleton hx, pow_one]

open Classical in
theorem inner_pair (W : Submodule F E) :
    ∑ x ∈ univ.filter (fun x : E => x ≠ 0),
      ∑ y ∈ univ.filter (fun y : E => y ∉ Submodule.span F {x}),
        (if x ∈ W ∧ y ∈ W then 1 else 0) =
      (Fintype.card F ^ finrank F W - 1) * (Fintype.card F ^ finrank F W - Fintype.card F) := by
  have : ∀ x ∈ univ.filter (fun x : E => x ≠ 0),
      ∑ y ∈ univ.filter (fun y : E => y ∉ Submodule.span F {x}),
        (if x ∈ W ∧ y ∈ W then 1 else 0) =
      (if x ∈ W then Fintype.card F ^ finrank F W - Fintype.card F else 0) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    by_cases hxW : x ∈ W
    · simp only [hxW, true_and, if_true]
      rw [← Finset.sum_filter, Finset.filter_filter, ← Finset.card_eq_sum_ones]
      exact inner_pair_y W hx hxW
    · simp [hxW]
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
    Finset.filter_filter, card_mem_ne]

open Classical in
theorem sum_cnt1 (d : ℕ) [Fintype (Sp F E d)] :
    ∑ x ∈ univ.filter (fun x : E => x ≠ 0), cnt2 (F := F) d x x =
      Fintype.card (Sp F E d) * (Fintype.card F ^ d - 1) := by
  unfold cnt2
  simp_rw [Finset.card_filter, and_self]
  rw [Finset.sum_comm]
  have : ∀ W : Sp F E d, ∑ x ∈ univ.filter (fun x : E => x ≠ 0), (if x ∈ W.1 then 1 else 0) =
      Fintype.card F ^ d - 1 := by
    intro W; rw [inner_single, W.2]
  rw [Finset.sum_congr rfl (fun W _ => this W), Finset.sum_const, smul_eq_mul, Finset.card_univ]

open Classical in
theorem sum_cnt2 (d : ℕ) [Fintype (Sp F E d)] :
    ∑ x ∈ univ.filter (fun x : E => x ≠ 0),
      ∑ y ∈ univ.filter (fun y : E => y ∉ Submodule.span F {x}), cnt2 (F := F) d x y =
      Fintype.card (Sp F E d) *
        ((Fintype.card F ^ d - 1) * (Fintype.card F ^ d - Fintype.card F)) := by
  unfold cnt2
  simp_rw [Finset.card_filter]
  have h1 : ∀ x ∈ univ.filter (fun x : E => x ≠ 0),
      ∑ y ∈ univ.filter (fun y : E => y ∉ Submodule.span F {x}),
        ∑ W : Sp F E d, (if x ∈ W.1 ∧ y ∈ W.1 then 1 else 0) =
      ∑ W : Sp F E d, ∑ y ∈ univ.filter (fun y : E => y ∉ Submodule.span F {x}),
        (if x ∈ W.1 ∧ y ∈ W.1 then 1 else 0) := fun x _ => Finset.sum_comm
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have : ∀ W : Sp F E d, ∑ x ∈ univ.filter (fun x : E => x ≠ 0),
      ∑ y ∈ univ.filter (fun y : E => y ∉ Submodule.span F {x}),
        (if x ∈ W.1 ∧ y ∈ W.1 then 1 else 0) =
      (Fintype.card F ^ d - 1) * (Fintype.card F ^ d - Fintype.card F) := by
    intro W; rw [inner_pair, W.2]
  rw [Finset.sum_congr rfl (fun W _ => this W), Finset.sum_const, smul_eq_mul, Finset.card_univ]

open Classical in
theorem card_ne_zero_eq :
    (univ.filter (fun x : E => x ≠ 0)).card = Fintype.card F ^ finrank F E - 1 := by
  have := card_mem_ne (F := F) (E := E) ⊤
  rw [finrank_top] at this
  rw [← this]
  congr 1
  ext x; simp

open Classical in
theorem card_pairs :
    ∑ x ∈ univ.filter (fun x : E => x ≠ 0),
      (univ.filter (fun y : E => y ∉ Submodule.span F {x})).card =
      (Fintype.card F ^ finrank F E - 1) * (Fintype.card F ^ finrank F E - Fintype.card F) := by
  have := inner_pair (F := F) (E := E) ⊤
  rw [finrank_top] at this
  rw [← this]
  apply Finset.sum_congr rfl
  intro x _
  simp

theorem c1_eq (d : ℕ) [Fintype (Sp F E d)] {x : E} (hx : x ≠ 0) :
    cnt2 (F := F) d x x * (Fintype.card F ^ finrank F E - 1) =
      Fintype.card (Sp F E d) * (Fintype.card F ^ d - 1) := by
  classical
  rw [← sum_cnt1, ← card_ne_zero_eq, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro y hy
  simp only [mem_filter, mem_univ, true_and] at hy
  exact cnt2_const1 d hx hy

theorem c2_eq (d : ℕ) [Fintype (Sp F E d)] {x y : E} (h : LIP (F := F) x y) :
    cnt2 (F := F) d x y * ((Fintype.card F ^ finrank F E - 1) *
      (Fintype.card F ^ finrank F E - Fintype.card F)) =
      Fintype.card (Sp F E d) * ((Fintype.card F ^ d - 1) * (Fintype.card F ^ d - Fintype.card F)) := by
  classical
  rw [← sum_cnt2, ← card_pairs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x' hx'
  simp only [mem_filter, mem_univ, true_and] at hx'
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro y' hy'
  simp only [mem_filter, mem_univ, true_and] at hy'
  exact cnt2_const2 d h ⟨hx', hy'⟩

section DPart
variable (P : E → Prop)

open Classical in
noncomputable def acnt (W : Submodule F E) : ℕ :=
  (univ.filter (fun x : E => x ∈ W ∧ x ≠ 0 ∧ P x)).card

open Classical in
noncomputable def Dset : Finset E := univ.filter (fun x : E => x ≠ 0 ∧ P x)

open Classical in
theorem acnt_eq (W : Submodule F E) :
    acnt P W = ∑ x ∈ Dset P, (if x ∈ W then 1 else 0) := by
  unfold acnt Dset
  rw [← Finset.sum_filter, Finset.filter_filter, ← Finset.card_eq_sum_ones]
  congr 1; ext x; simp only [mem_filter, mem_univ, true_and]; tauto

open Classical in
theorem sum_acnt (d : ℕ) [Fintype (Sp F E d)] :
    ∑ W : Sp F E d, acnt P W.1 = ∑ x ∈ Dset P, cnt2 (F := F) d x x := by
  simp_rw [acnt_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  unfold cnt2
  rw [Finset.card_filter]
  simp

open Classical in
theorem sum_acnt_sq (d : ℕ) [Fintype (Sp F E d)] :
    ∑ W : Sp F E d, acnt P W.1 ^ 2 = ∑ x ∈ Dset P, ∑ y ∈ Dset P, cnt2 (F := F) d x y := by
  have h1 : ∀ W : Sp F E d, acnt P W.1 ^ 2 =
      ∑ x ∈ Dset P, ∑ y ∈ Dset P, (if x ∈ W.1 ∧ y ∈ W.1 then 1 else 0) := by
    intro W
    rw [acnt_eq, sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    by_cases hx : x ∈ W.1 <;> by_cases hy : y ∈ W.1 <;> simp [hx, hy]
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  unfold cnt2
  rw [Finset.card_filter]

variable {P}
variable (hP : ∀ c : F, c ≠ 0 → ∀ x : E, P x → P (c • x))
include hP

open Classical in
theorem dspan_eq {x : E} (hx : x ∈ Dset P) :
    (Dset P).filter (fun y => y ∈ Submodule.span F {x}) =
      univ.filter (fun y : E => y ≠ 0 ∧ y ∈ Submodule.span F {x}) := by
  unfold Dset at *
  simp only [mem_filter, mem_univ, true_and] at hx
  ext y
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h3
    have ha : a ≠ 0 := by rintro rfl; simp at h1
    exact hP a ha x hx.2

open Classical in
theorem card_dspan {x : E} (hx : x ∈ Dset P) :
    ((Dset P).filter (fun y => y ∈ Submodule.span F {x})).card = Fintype.card F - 1 := by
  rw [dspan_eq hP hx, card_span_ne]
  unfold Dset at hx
  simp only [mem_filter, mem_univ, true_and] at hx
  exact hx.1

end DPart

section Moments

theorem cast_pow_sub_one (k : ℕ) :
    ((Fintype.card F ^ k - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) ^ k - 1 := by
  rw [Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos)]
  push_cast; ring

theorem cast_pow_sub_q {k : ℕ} (hk : 1 ≤ k) :
    ((Fintype.card F ^ k - Fintype.card F : ℕ) : ℝ) = (Fintype.card F : ℝ) ^ k - Fintype.card F := by
  rw [Nat.cast_sub (Nat.le_self_pow (by omega) _)]
  push_cast; ring

theorem c1R (d : ℕ) [Fintype (Sp F E d)] {x : E} (hx : x ≠ 0) :
    (cnt2 (F := F) d x x : ℝ) * ((Fintype.card F : ℝ) ^ finrank F E - 1) =
      Fintype.card (Sp F E d) * ((Fintype.card F : ℝ) ^ d - 1) := by
  have := c1_eq (F := F) d hx
  have h := congrArg (fun n : ℕ => (n : ℝ)) this
  simp only [Nat.cast_mul, cast_pow_sub_one] at h
  exact h

theorem c2R (d : ℕ) [Fintype (Sp F E d)] (hd : 1 ≤ d) (hM : 1 ≤ finrank F E) {x y : E}
    (hxy : LIP (F := F) x y) :
    (cnt2 (F := F) d x y : ℝ) * (((Fintype.card F : ℝ) ^ finrank F E - 1) *
      ((Fintype.card F : ℝ) ^ finrank F E - Fintype.card F)) =
      Fintype.card (Sp F E d) * (((Fintype.card F : ℝ) ^ d - 1) *
        ((Fintype.card F : ℝ) ^ d - Fintype.card F)) := by
  have := c2_eq (F := F) d hxy
  have h := congrArg (fun n : ℕ => (n : ℝ)) this
  simp only [Nat.cast_mul, cast_pow_sub_one, cast_pow_sub_q hd, cast_pow_sub_q hM] at h
  exact h

omit [Fintype F] [Fintype E] in
theorem cnt2_span_aux {x y : E} {W : Submodule F E} (hy : y ∈ Submodule.span F {x}) :
    (x ∈ W ∧ y ∈ W) ↔ (x ∈ W ∧ x ∈ W) := by
  constructor
  · rintro ⟨h1, _⟩; exact ⟨h1, h1⟩
  · rintro ⟨h1, _⟩
    exact ⟨h1, (Submodule.span_le.mpr (by simpa using h1)) hy⟩

theorem cnt2_span (d : ℕ) [Fintype (Sp F E d)] {x y : E} (hy : y ∈ Submodule.span F {x}) :
    cnt2 (F := F) d x y = cnt2 (F := F) d x x := by
  classical
  unfold cnt2
  congr 1
  ext W
  simp only [mem_filter, mem_univ, true_and]
  exact cnt2_span_aux hy

variable {P : E → Prop}

theorem moment1 (d : ℕ) [Fintype (Sp F E d)] :
    (∑ W : Sp F E d, (acnt P W.1 : ℝ)) * ((Fintype.card F : ℝ) ^ finrank F E - 1) =
      ((Dset P).card : ℝ) * (Fintype.card (Sp F E d) * ((Fintype.card F : ℝ) ^ d - 1)) := by
  classical
  have h := sum_acnt (F := F) P d
  have hR : (∑ W : Sp F E d, (acnt P W.1 : ℝ)) = ∑ x ∈ Dset P, (cnt2 (F := F) d x x : ℝ) := by
    exact_mod_cast h
  rw [hR, Finset.sum_mul, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Nat.cast_one, one_mul]
  unfold Dset at hx
  simp only [mem_filter, mem_univ, true_and] at hx
  exact c1R d hx.1

theorem moment2 (hP : ∀ c : F, c ≠ 0 → ∀ x : E, P x → P (c • x))
    (d : ℕ) [Fintype (Sp F E d)] (hd : 1 ≤ d) (hM : 1 ≤ finrank F E) :
    (∑ W : Sp F E d, (acnt P W.1 : ℝ) ^ 2) * (((Fintype.card F : ℝ) ^ finrank F E - 1) *
      ((Fintype.card F : ℝ) ^ finrank F E - Fintype.card F)) =
      ((Dset P).card : ℝ) * (Fintype.card (Sp F E d) * (((Fintype.card F : ℝ) ^ d - 1) *
        ((Fintype.card F - 1) * ((Fintype.card F : ℝ) ^ finrank F E - Fintype.card F) +
          (((Dset P).card : ℝ) - (Fintype.card F - 1)) *
            ((Fintype.card F : ℝ) ^ d - Fintype.card F)))) := by
  classical
  have h := sum_acnt_sq (F := F) P d
  have hR : (∑ W : Sp F E d, (acnt P W.1 : ℝ) ^ 2) =
      ∑ x ∈ Dset P, ∑ y ∈ Dset P, (cnt2 (F := F) d x y : ℝ) := by
    exact_mod_cast h
  rw [hR, Finset.sum_mul]
  have key : ∀ x ∈ Dset P, (∑ y ∈ Dset P, (cnt2 (F := F) d x y : ℝ)) *
      (((Fintype.card F : ℝ) ^ finrank F E - 1) *
        ((Fintype.card F : ℝ) ^ finrank F E - Fintype.card F)) =
      (Fintype.card (Sp F E d) * (((Fintype.card F : ℝ) ^ d - 1) *
        ((Fintype.card F - 1) * ((Fintype.card F : ℝ) ^ finrank F E - Fintype.card F) +
          (((Dset P).card : ℝ) - (Fintype.card F - 1)) *
            ((Fintype.card F : ℝ) ^ d - Fintype.card F)))) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      unfold Dset at hx; simp only [mem_filter, mem_univ, true_and] at hx; exact hx.1
    rw [← Finset.sum_filter_add_sum_filter_not (Dset P) (fun y => y ∈ Submodule.span F {x}),
      add_mul, Finset.sum_mul, Finset.sum_mul]
    have e1 : ∀ y ∈ (Dset P).filter (fun y => y ∈ Submodule.span F {x}),
        (cnt2 (F := F) d x y : ℝ) * (((Fintype.card F : ℝ) ^ finrank F E - 1) *
          ((Fintype.card F : ℝ) ^ finrank F E - Fintype.card F)) =
        Fintype.card (Sp F E d) * ((Fintype.card F : ℝ) ^ d - 1) *
          ((Fintype.card F : ℝ) ^ finrank F E - Fintype.card F) := by
      intro y hy
      simp only [mem_filter] at hy
      rw [cnt2_span d hy.2, ← mul_assoc, c1R d hx0]
    have e2 : ∀ y ∈ (Dset P).filter (fun y => ¬ y ∈ Submodule.span F {x}),
        (cnt2 (F := F) d x y : ℝ) * (((Fintype.card F : ℝ) ^ finrank F E - 1) *
          ((Fintype.card F : ℝ) ^ finrank F E - Fintype.card F)) =
        Fintype.card (Sp F E d) * (((Fintype.card F : ℝ) ^ d - 1) *
          ((Fintype.card F : ℝ) ^ d - Fintype.card F)) := by
      intro y hy
      simp only [mem_filter] at hy
      exact c2R d hd hM ⟨hx0, hy.2⟩
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, card_dspan hP hx]
    have hc := Finset.card_filter_add_card_filter_not (s := Dset P)
      (fun y => y ∈ Submodule.span F {x})
    rw [card_dspan hP hx] at hc
    have hc' : (((Dset P).filter (fun y => ¬ y ∈ Submodule.span F {x})).card : ℝ) =
        ((Dset P).card : ℝ) - (Fintype.card F - 1) := by
      have hq : 1 ≤ Fintype.card F := Fintype.card_pos
      have : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
        rw [Nat.cast_sub hq]; simp
      rw [← hc]; push_cast; rw [this]; ring
    rw [hc', Nat.cast_sub Fintype.card_pos]
    push_cast
    ring

  rw [Finset.sum_congr rfl key, Finset.sum_const, nsmul_eq_mul]
end Moments

section Gap
variable {P : E → Prop}

open Classical in
theorem span_sub_acnt (hP : ∀ c : F, c ≠ 0 → ∀ x : E, P x → P (c • x)) (W : Submodule F E)
    {x : E} (hx : x ∈ univ.filter (fun x : E => x ∈ W ∧ x ≠ 0 ∧ P x)) :
    univ.filter (fun y : E => y ≠ 0 ∧ y ∈ Submodule.span F {x}) ⊆
      univ.filter (fun x : E => x ∈ W ∧ x ≠ 0 ∧ P x) := by
  simp only [mem_filter, mem_univ, true_and] at hx
  intro y hy
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy.2
  have ha : a ≠ 0 := by rintro rfl; simp at hy
  exact ⟨W.smul_mem a hx.1, hy.1, hP a ha x hx.2.2⟩

theorem acnt_gap (hP : ∀ c : F, c ≠ 0 → ∀ x : E, P x → P (c • x)) (W : Submodule F E) :
    acnt P W = 0 ∨ acnt P W = Fintype.card F - 1 ∨ 2 * (Fintype.card F - 1) ≤ acnt P W := by
  classical
  unfold acnt
  set A := univ.filter (fun x : E => x ∈ W ∧ x ≠ 0 ∧ P x) with hA
  rcases A.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · left; rw [h]; rfl
  right
  have hx0 : x ≠ 0 := by
    simp only [hA, mem_filter, mem_univ, true_and] at hx; exact hx.2.1
  have hLx := span_sub_acnt hP W hx
  by_cases hsub : A ⊆ univ.filter (fun y : E => y ≠ 0 ∧ y ∈ Submodule.span F {x})
  · left
    have := Finset.Subset.antisymm hsub hLx
    rw [this, card_span_ne hx0]
  · right
    obtain ⟨y, hyA, hyL⟩ := Finset.not_subset.mp hsub
    have hy0 : y ≠ 0 := by
      simp only [hA, mem_filter, mem_univ, true_and] at hyA; exact hyA.2.1
    have hyx : y ∉ Submodule.span F {x} := by
      intro h; apply hyL; simp only [mem_filter, mem_univ, true_and]; exact ⟨hy0, h⟩
    have hLy := span_sub_acnt hP W hyA
    have hdisj : Disjoint (univ.filter (fun z : E => z ≠ 0 ∧ z ∈ Submodule.span F {x}))
        (univ.filter (fun z : E => z ≠ 0 ∧ z ∈ Submodule.span F {y})) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [mem_filter, mem_univ, true_and] at hz1 hz2
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz2.2
      have ha : a ≠ 0 := by rintro rfl; simp at hz1
      apply hyx
      have := Submodule.smul_mem _ a⁻¹ hz1.2
      rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
    have hcard := Finset.card_le_card (Finset.union_subset hLx hLy)
    rw [Finset.card_union_of_disjoint hdisj, card_span_ne hx0, card_span_ne hy0, ← hA] at hcard
    omega

end Gap

section Prob
variable {ι : Type*} [Fintype ι]

theorem cantelli (X : ι → ℝ) (p v s : ℝ) (hs : 0 < s) (hv : 0 ≤ v)
    (h1 : ∑ i, (X i - p) = 0) (h2 : ∑ i, (X i - p) ^ 2 = Fintype.card ι * v) :
    ((univ.filter (fun i => p + s ≤ X i)).card : ℝ) ≤ Fintype.card ι * (v / (v + s ^ 2)) := by
  classical
  set a : ℝ := v / s with ha
  have ha0 : 0 ≤ a := div_nonneg hv hs.le
  have hsa : 0 < s + a := by linarith
  have hb : ∀ i, (if p + s ≤ X i then (1 : ℝ) else 0) ≤ (X i - p + a) ^ 2 / (s + a) ^ 2 := by
    intro i
    split_ifs with h
    · rw [le_div_iff₀ (by positivity), one_mul]
      have : s + a ≤ X i - p + a := by linarith
      nlinarith
    · positivity
  rw [Finset.natCast_card_filter]
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans (le_of_eq ?_)
  rw [← Finset.sum_div]
  have hexp : ∑ i, (X i - p + a) ^ 2 = ∑ i, (X i - p) ^ 2 + 2 * a * ∑ i, (X i - p) +
      Fintype.card ι * a ^ 2 := by
    rw [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    rw [show (Fintype.card ι : ℝ) * a ^ 2 = ∑ _i : ι, a ^ 2 by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hexp, h1, h2, ha]
  rcases hv.lt_or_eq with hv' | hv'
  · field_simp
    ring
  · subst hv'; simp

theorem bonf_term (Y : ℝ) (hY : Y = 0 ∨ Y = 1 ∨ 2 ≤ Y) :
    Y - Y * (Y - 1) / 2 ≤ (if 0 < Y then (1 : ℝ) else 0) ∧
      (if 0 < Y then (1 : ℝ) else 0) ≤ Y := by
  rcases hY with h | h | h
  · subst h; simp
  · subst h; norm_num
  · have : 0 < Y := by linarith
    simp only [this, if_true]
    constructor
    · nlinarith
    · linarith

theorem pz (X : ι → ℝ) (hX : ∀ i, 0 ≤ X i) :
    (∑ i, X i) ^ 2 ≤ ((univ.filter (fun i => 0 < X i)).card : ℝ) * ∑ i, X i ^ 2 := by
  classical
  have h1 : ∑ i, X i = ∑ i, (if 0 < X i then (1 : ℝ) else 0) * X i := by
    apply Finset.sum_congr rfl; intro i _
    split_ifs with h
    · ring
    · have : X i = 0 := le_antisymm (not_lt.mp h) (hX i)
      rw [this]; ring
  rw [h1, Finset.natCast_card_filter]
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => if 0 < X i then (1 : ℝ) else 0) X
  refine this.trans (le_of_eq ?_)
  congr 1
  apply Finset.sum_congr rfl; intro i _
  split_ifs <;> ring

end Prob

end Generic

end OMA.P495084

namespace OMA.P495084

open Module Finset
open OMA.S_mo_495084.MatrixRankCounts

section Mat
variable {F : Type*} [Field F] [Fintype F] {n m : ℕ}

theorem def_smul (c : F) (hc : c ≠ 0) (A : Mat F n m) (h : Deficient A) : Deficient (c • A) := by
  unfold Deficient at *
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]
  exact h

theorem finrank_mat : finrank F (Mat F n m) = n * m := by
  rw [Module.finrank_matrix, Module.finrank_self]; simp

theorem natcard_frac (V : Submodule F (Mat F n m)) :
    Nat.card {A : V // A ≠ 0 ∧ Deficient A.val} = acnt (fun A : Mat F n m => Deficient A) V := by
  classical
  unfold acnt
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact {
    toFun := fun A => ⟨A.1.1, A.1.2, fun h => A.2.1 (Subtype.ext h), A.2.2⟩
    invFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2.1 (congrArg Subtype.val h), x.2.2.2⟩
    left_inv := fun A => rfl
    right_inv := fun x => rfl }

theorem natcard_sub (V : Submodule F (Mat F n m)) :
    Nat.card V = Fintype.card F ^ finrank F V := by
  classical
  have := Module.card_eq_pow_finrank (K := F) (V := V)
  rw [Fintype.card_eq_nat_card] at this
  exact this

theorem fraction_eq (V : Submodule F (Mat F n m)) :
    fraction V = (acnt (fun A : Mat F n m => Deficient A) V : ℝ) /
      ((Fintype.card F : ℝ) ^ finrank F V - 1) := by
  unfold fraction
  rw [natcard_frac, natcard_sub, cast_pow_sub_one]

theorem card_full (hmn : m ≤ n) :
    ((univ.filter (fun A : Mat F n m => A.rank = m)).card) =
      ∏ j : Fin m, (Fintype.card F ^ n - Fintype.card F ^ j.val) := by
  classical
  have h := card_linearIndependent (K := F) (V := Fin n → F) (k := m)
    (by rw [Module.finrank_fin_fun]; exact hmn)
  rw [Module.finrank_fin_fun] at h
  rw [← h, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  have key : ∀ A : Mat F n m, A.rank = m ↔ LinearIndependent F (fun j i => A i j) := by
    intro A
    rw [linearIndependent_iff_card_eq_finrank_span, Matrix.rank_eq_finrank_span_cols,
      Fintype.card_fin, Set.finrank]
    constructor
    · intro h; exact h.symm
    · intro h; exact h.symm
  exact {
    toFun := fun A => ⟨fun j i => A.1 i j, (key A.1).mp A.2⟩
    invFun := fun s => ⟨Matrix.of (fun i j => s.1 j i), (key _).mpr s.2⟩
    left_inv := fun A => rfl
    right_inv := fun s => rfl }

theorem card_D (hm : 0 < m) (hmn : m ≤ n) :
    (Dset (fun A : Mat F n m => Deficient A)).card =
      Fintype.card F ^ (n * m) - 1 - ∏ j : Fin m, (Fintype.card F ^ n - Fintype.card F ^ j.val) := by
  classical
  have h1 := card_ne_zero_eq (F := F) (E := Mat F n m)
  rw [finrank_mat] at h1
  have h2 := Finset.card_filter_add_card_filter_not (s := univ.filter (fun A : Mat F n m => A ≠ 0))
    (fun A : Mat F n m => A.rank < m)
  have h1' : (univ.filter (fun A : Mat F n m => A ≠ 0)).card = Fintype.card F ^ (n * m) - 1 := by
    convert h1
  rw [Finset.filter_filter, Finset.filter_filter, h1'] at h2
  have e1 : univ.filter (fun A : Mat F n m => A ≠ 0 ∧ A.rank < m) =
      Dset (fun A : Mat F n m => Deficient A) := by
    unfold Dset Deficient; ext A; simp
  have e2 : univ.filter (fun A : Mat F n m => A ≠ 0 ∧ ¬ A.rank < m) =
      univ.filter (fun A : Mat F n m => A.rank = m) := by
    ext A
    simp only [mem_filter, mem_univ, true_and]
    have hle := Matrix.rank_le_width A
    constructor
    · rintro ⟨_, h⟩; omega
    · intro h
      refine ⟨?_, by omega⟩
      rintro rfl
      rw [Matrix.rank_zero] at h
      omega
  rw [e1, e2, card_full hmn] at h2
  omega

end Mat

end OMA.P495084

namespace OMA.P495084

open Module Finset
open OMA.S_mo_495084.MatrixRankCounts OMA.S_mo_495084.MatrixAnswer OMA.S_mo_495084.GrassmannDesign

theorem blockSize_cast {F : Type*} [Field F] [Fintype F] (k : ℕ) :
    (blockSize F k : ℝ) = ((Fintype.card F : ℝ) ^ k - 1) / ((Fintype.card F : ℝ) - 1) := by
  unfold blockSize
  rw [Nat.card_eq_fintype_card]
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hdvd : Fintype.card F - 1 ∣ Fintype.card F ^ k - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Fintype.card F) 1 k
  rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (by omega)), cast_pow_sub_one, Nat.cast_sub hq.le]
  simp

theorem exists_sub {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {d : ℕ} (hd : d ≤ finrank F E) : ∃ V : Submodule F E, finrank F V = d := by
  let b := Module.finBasis F E
  refine ⟨Submodule.span F (Set.range (b ∘ Fin.castLE hd)), ?_⟩
  rw [finrank_span_eq_card ((b.linearIndependent).comp _ (Fin.castLE_injective hd)), Fintype.card_fin]

theorem expectation_eq {F : Type*} [Field F] [Finite F] {n m d : ℕ}
    [inst : Fintype (Sp F (Mat F n m) d)] (f : Space F n m d → ℝ) :
    expectation f = (∑ W : Sp F (Mat F n m) d, f W) / Fintype.card (Sp F (Mat F n m) d) := by
  unfold expectation OMA.S_mo_495084.DesignMoments.mean
  convert rfl

theorem natcard_filter {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    Nat.card {i : ι // P i} = (univ.filter (fun i => P i)).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem alg_var (q Q t D S2 Ns : ℝ) (hq : 1 < q) (hQ : q < Q) (ht : 1 < t) (hNs : 0 < Ns)
    (h : S2 * ((Q - 1) * (Q - q)) = D * (Ns * ((t - 1) * ((q - 1) * (Q - q) +
      (D - (q - 1)) * (t - q))))) :
    S2 / (t - 1) ^ 2 = Ns * (D / (Q - 1) * (1 - D / (Q - 1)) *
      ((Q - 1) / (q - 1) - (t - 1) / (q - 1)) /
        ((t - 1) / (q - 1) * ((Q - 1) / (q - 1) - 1)) + (D / (Q - 1)) ^ 2) := by
  have h1 : Q - 1 ≠ 0 := by intro h; linarith
  have h2 : Q - q ≠ 0 := by intro h; linarith
  have h3 : t - 1 ≠ 0 := by intro h; linarith
  have h4 : q - 1 ≠ 0 := by intro h; linarith
  have h5 : (Q - 1) / (q - 1) - 1 = (Q - q) / (q - 1) := by field_simp; ring
  have hS2 : S2 = D * (Ns * ((t - 1) * ((q - 1) * (Q - q) + (D - (q - 1)) * (t - q)))) /
      ((Q - 1) * (Q - q)) := by
    rw [eq_div_iff (mul_ne_zero h1 h2)]; exact h
  rw [hS2, h5]
  field_simp
  ring

theorem alg_bonf (p v K N : ℝ) (hK : 0 < K) (hN : N - 1 ≠ 0) (hv : v = p * (1 - p) * (N - K) / (K * (N - 1))) :
    3 / 2 * (K * p) - K ^ 2 * (v + p ^ 2) / 2 = K * p - K * (K - 1) / 2 * p * (N * p - 1) / (N - 1) := by
  rw [hv]
  field_simp
  ring

end OMA.P495084

open OMA.P495084 in
open Module Finset in
open OMA.S_mo_495084.MatrixRankCounts OMA.S_mo_495084.MatrixAnswer OMA.S_mo_495084.GrassmannDesign in
theorem OMA.solution : type_of% @OMA.S_mo_495084.main := by
  intro F _ _ n m d hm hmn hd hle
  classical
  letI : Fintype F := Fintype.ofFinite F
  letI : Finite (Submodule F (Mat F n m)) := Finite.of_injective
    (fun L : Submodule F (Mat F n m) => (L : Set (Mat F n m))) SetLike.coe_injective
  letI instS : Fintype (Sp F (Mat F n m) d) := Fintype.ofFinite _
  intro p v
  have hp : p = fraction (⊤ : Submodule F (Mat F n m)) := rfl
  set P : Mat F n m → Prop := fun A => Deficient A with hPdef
  have hP : ∀ c : F, c ≠ 0 → ∀ x : Mat F n m, P x → P (c • x) := fun c hc x hx => def_smul c hc x hx
  have hqN : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hM : finrank F (Mat F n m) = n * m := finrank_mat
  have hnm : 1 ≤ n * m := by nlinarith
  have hQ1 : (1 : ℝ) < (Fintype.card F : ℝ) ^ (n * m) := one_lt_pow₀ hq1 (by omega)
  have ht1 : (1 : ℝ) < (Fintype.card F : ℝ) ^ d := one_lt_pow₀ hq1 (by omega)
  have ht0 : (Fintype.card F : ℝ) ^ d - 1 ≠ 0 := by linarith
  have hQ0 : (Fintype.card F : ℝ) ^ (n * m) - 1 ≠ 0 := by linarith
  have hq0 : (Fintype.card F : ℝ) - 1 ≠ 0 := by linarith
  -- the number of subspaces
  have hNs : 0 < Fintype.card (Sp F (Mat F n m) d) := by
    obtain ⟨V, hV⟩ := exists_sub (F := F) (E := Mat F n m) (d := d) (by rw [hM]; exact hle)
    exact Fintype.card_pos_iff.mpr ⟨⟨V, hV⟩⟩
  have hNsR : (0 : ℝ) < Fintype.card (Sp F (Mat F n m) d) := by exact_mod_cast hNs
  -- p in terms of the deficient set
  have hacntTop : acnt P (⊤ : Submodule F (Mat F n m)) = (Dset P).card := by
    unfold acnt Dset; congr 1; ext x; simp
  have hpD : p = ((Dset P).card : ℝ) / ((Fintype.card F : ℝ) ^ (n * m) - 1) := by
    rw [hp, fraction_eq, finrank_top, hM, hacntTop]
  have hX : ∀ W : Sp F (Mat F n m) d,
      fraction W.1 = (acnt P W.1 : ℝ) / ((Fintype.card F : ℝ) ^ d - 1) := by
    intro W; rw [fraction_eq, W.2]
  -- first moment
  have E1 : ∑ W : Sp F (Mat F n m) d, fraction W.1 = Fintype.card (Sp F (Mat F n m) d) * p := by
    simp_rw [hX]
    rw [← Finset.sum_div]
    have m1 := moment1 (P := P) (F := F) d
    rw [hM] at m1
    have hsum : (∑ W : Sp F (Mat F n m) d, (acnt P W.1 : ℝ)) = ((Dset P).card : ℝ) *
        (Fintype.card (Sp F (Mat F n m) d) * ((Fintype.card F : ℝ) ^ d - 1)) /
          ((Fintype.card F : ℝ) ^ (n * m) - 1) := by
      rw [eq_div_iff (by linarith)]; exact m1
    rw [hsum, hpD]
    field_simp
  have hvdef : v = p * (1 - p) * ((blockSize F (n * m) : ℝ) - blockSize F d) /
      ((blockSize F d : ℝ) * ((blockSize F (n * m) : ℝ) - 1)) := rfl
  -- second moment
  have E2 : ∑ W : Sp F (Mat F n m) d, fraction W.1 ^ 2 =
      Fintype.card (Sp F (Mat F n m) d) * (v + p ^ 2) := by
    rcases Nat.lt_or_ge 1 (n * m) with h2 | h1
    · simp_rw [hX, div_pow]
      rw [← Finset.sum_div]
      have m2 := moment2 (F := F) hP d (by omega) (by rw [hM]; omega)
      rw [hM] at m2
      have hQq : (Fintype.card F : ℝ) < (Fintype.card F : ℝ) ^ (n * m) := by
        calc (Fintype.card F : ℝ) = (Fintype.card F : ℝ) ^ 1 := (pow_one _).symm
          _ < _ := pow_lt_pow_right₀ hq1 h2
      have := alg_var _ _ _ _ _ _ hq1 hQq ht1 hNsR m2
      rw [this, hvdef, hpD, blockSize_cast, blockSize_cast]
    · have hnm1 : n * m = 1 := by omega
      have hd1 : d = 1 := by omega
      have hall : ∀ W : Sp F (Mat F n m) d, fraction W.1 = p := by
        intro W
        have : W.1 = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [W.2, hM]; omega)
        rw [this]
      have hv0 : v = 0 := by
        rw [hvdef]
        have : (blockSize F (n * m) : ℝ) - blockSize F d = 0 := by rw [hnm1, hd1]; ring
        rw [this]; ring
      simp_rw [hall]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hv0]; ring
  have hS1 : ∑ W : Sp F (Mat F n m) d, (fraction W.1 - p) = 0 := by
    rw [Finset.sum_sub_distrib, E1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hS2 : ∑ W : Sp F (Mat F n m) d, (fraction W.1 - p) ^ 2 =
      Fintype.card (Sp F (Mat F n m) d) * v := by
    have : ∀ W : Sp F (Mat F n m) d, (fraction W.1 - p) ^ 2 =
        fraction W.1 ^ 2 - 2 * p * fraction W.1 + p ^ 2 := fun W => by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, E2, ← Finset.mul_sum, E1,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hv0 : 0 ≤ v := by
    have : 0 ≤ ∑ W : Sp F (Mat F n m) d, (fraction W.1 - p) ^ 2 :=
      Finset.sum_nonneg (fun W _ => sq_nonneg _)
    rw [hS2] at this
    exact (mul_nonneg_iff_of_pos_left hNsR).mp this
  have hXnn : ∀ W : Sp F (Mat F n m) d, 0 ≤ fraction W.1 := by
    intro W; rw [hX]; exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hpD, card_D hm hmn, hqN, cast_pow_sub_one]
  · rw [expectation_eq, E1]; field_simp
  · rw [expectation_eq, hS2]; field_simp
  · intro s hs
    unfold tail
    rw [natcard_filter, Nat.card_eq_fintype_card]
    have := cantelli (fun W : Sp F (Mat F n m) d => fraction W.1) p v s hs hv0 hS1 hS2
    rw [div_le_iff₀ hNsR]
    linarith [this]
  · intro N K
    have hN : N = ((Fintype.card F : ℝ) ^ (n * m) - 1) / ((Fintype.card F : ℝ) - 1) :=
      blockSize_cast _
    have hK : K = ((Fintype.card F : ℝ) ^ d - 1) / ((Fintype.card F : ℝ) - 1) :=
      blockSize_cast _
    have hv' : v = p * (1 - p) * (N - K) / (K * (N - 1)) := hvdef
    have hKpos : 0 < K := by rw [hK]; exact div_pos (by linarith) (by linarith)
    have hhit : hit F n m d = ((univ.filter (fun W : Sp F (Mat F n m) d => 0 < fraction W.1)).card : ℝ) /
        Fintype.card (Sp F (Mat F n m) d) := by
      unfold hit
      rw [natcard_filter, Nat.card_eq_fintype_card]
    refine ⟨fun h2 => ?_, fun hp0 => ?_⟩
    · have hQq : (Fintype.card F : ℝ) < (Fintype.card F : ℝ) ^ (n * m) := by
        calc (Fintype.card F : ℝ) = (Fintype.card F : ℝ) ^ 1 := (pow_one _).symm
          _ < _ := pow_lt_pow_right₀ hq1 h2
      have hN1 : N - 1 ≠ 0 := by
        rw [hN]
        intro h
        have : ((Fintype.card F : ℝ) ^ (n * m) - 1) / ((Fintype.card F : ℝ) - 1) = 1 := by linarith
        rw [div_eq_one_iff_eq hq0] at this
        linarith
      have hYeq : ∀ W : Sp F (Mat F n m) d, K * fraction W.1 =
          (acnt P W.1 : ℝ) / ((Fintype.card F : ℝ) - 1) := by
        intro W; rw [hX, hK]; field_simp
      have hY : ∀ W : Sp F (Mat F n m) d,
          K * fraction W.1 = 0 ∨ K * fraction W.1 = 1 ∨ 2 ≤ K * fraction W.1 := by
        intro W
        rw [hYeq]
        rcases acnt_gap hP W.1 with h | h | h
        · left; rw [h]; simp
        · right; left
          rw [h, Nat.cast_sub Fintype.card_pos]
          push_cast
          exact div_self hq0
        · right; right
          rw [le_div_iff₀ (by linarith)]
          have : ((2 * (Fintype.card F - 1) : ℕ) : ℝ) ≤ (acnt P W.1 : ℝ) := by exact_mod_cast h
          rw [Nat.cast_mul, Nat.cast_sub Fintype.card_pos] at this
          push_cast at this
          linarith
      have hind : ∀ W : Sp F (Mat F n m) d,
          (if 0 < K * fraction W.1 then (1 : ℝ) else 0) =
            (if 0 < fraction W.1 then (1 : ℝ) else 0) := by
        intro W
        congr 1
        exact propext (mul_pos_iff_of_pos_left hKpos)
      have hcard : ((univ.filter (fun W : Sp F (Mat F n m) d => 0 < fraction W.1)).card : ℝ) =
          ∑ W : Sp F (Mat F n m) d, (if 0 < K * fraction W.1 then (1 : ℝ) else 0) := by
        rw [Finset.natCast_card_filter]
        exact Finset.sum_congr rfl (fun W _ => (hind W).symm)
      have hSY : ∑ W : Sp F (Mat F n m) d, K * fraction W.1 =
          K * (Fintype.card (Sp F (Mat F n m) d) * p) := by
        rw [← Finset.mul_sum, E1]
      have hSY2 : ∑ W : Sp F (Mat F n m) d, (K * fraction W.1) ^ 2 =
          K ^ 2 * (Fintype.card (Sp F (Mat F n m) d) * (v + p ^ 2)) := by
        simp_rw [mul_pow]
        rw [← Finset.mul_sum, E2]
      have hlow : ∑ W : Sp F (Mat F n m) d,
          (K * fraction W.1 - K * fraction W.1 * (K * fraction W.1 - 1) / 2) ≤
          ((univ.filter (fun W : Sp F (Mat F n m) d => 0 < fraction W.1)).card : ℝ) := by
        rw [hcard]
        exact Finset.sum_le_sum (fun W _ => (bonf_term _ (hY W)).1)
      have hup : ((univ.filter (fun W : Sp F (Mat F n m) d => 0 < fraction W.1)).card : ℝ) ≤
          ∑ W : Sp F (Mat F n m) d, K * fraction W.1 := by
        rw [hcard]
        exact Finset.sum_le_sum (fun W _ => (bonf_term _ (hY W)).2)
      have hlow' : ∑ W : Sp F (Mat F n m) d,
          (K * fraction W.1 - K * fraction W.1 * (K * fraction W.1 - 1) / 2) =
          Fintype.card (Sp F (Mat F n m) d) * (3 / 2 * (K * p) - K ^ 2 * (v + p ^ 2) / 2) := by
        have : ∀ W : Sp F (Mat F n m) d,
            (K * fraction W.1 - K * fraction W.1 * (K * fraction W.1 - 1) / 2) =
            3 / 2 * (K * fraction W.1) - (K * fraction W.1) ^ 2 / 2 := fun W => by ring
        simp_rw [this]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, hSY, hSY2]
        ring
      rw [hlow', alg_bonf p v K N hKpos hN1 hv'] at hlow
      rw [hSY] at hup
      rw [hhit]
      constructor
      · rw [le_div_iff₀ hNsR]; linarith
      · rw [div_le_iff₀ hNsR]; linarith
    · have hpz := pz (fun W : Sp F (Mat F n m) d => fraction W.1) hXnn
      rw [E1, E2] at hpz
      rw [hhit, div_le_div_iff₀ (by positivity) hNsR]
      have hc0 : (0 : ℝ) ≤ ((univ.filter (fun W : Sp F (Mat F n m) d => 0 < fraction W.1)).card : ℝ) :=
        Nat.cast_nonneg _
      nlinarith [hpz, hNsR, hv0]
