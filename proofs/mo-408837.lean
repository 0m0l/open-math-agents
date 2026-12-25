import OMAStatements.S_mo_408837
import Mathlib

open OMA.S_mo_408837

namespace OMAMo408837Proof

private def E1 (k : Type) [Field k] : (Fin 3 → k) × (Fin 3 → k) := (fun i => if i = 0 then 1 else 0, 0)
private def F1 (k : Type) [Field k] : (Fin 3 → k) × (Fin 3 → k) := (fun i => if i = 1 then 1 else 0, 0)
private def H1 (k : Type) [Field k] : (Fin 3 → k) × (Fin 3 → k) := (fun i => if i = 2 then 1 else 0, 0)
private def E2 (k : Type) [Field k] : (Fin 3 → k) × (Fin 3 → k) := (0, fun i => if i = 0 then 1 else 0)
private def F2 (k : Type) [Field k] : (Fin 3 → k) × (Fin 3 → k) := (0, fun i => if i = 1 then 1 else 0)
private def H2 (k : Type) [Field k] : (Fin 3 → k) × (Fin 3 → k) := (0, fun i => if i = 2 then 1 else 0)

private lemma rep4_isRep (k : Type) [Field k] : IsSl22Rep (rep4 k) := by
  intro X Y; apply LinearMap.ext; intro f; funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    (simp [rep4, extProd, sl2V1, sl22Br, sl2Br, LinearMap.sub_apply, LinearMap.comp_apply]; ring)

private lemma basis_span_mem {k : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : Submodule k (ι → k)) (h : ∀ i : ι, (fun j => if j = i then (1 : k) else 0) ∈ W) :
    W = ⊤ := by
  rw [eq_top_iff]; intro f _
  have hf : f = ∑ i : ι, f i • (fun j => if j = i then (1 : k) else 0) := by
    funext j; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hf]; exact Submodule.sum_mem W fun i _ => Submodule.smul_mem W (f i) (h i)

private lemma e2_mem_of_ne {k : Type} [Field k] [CharZero k]
    {W : Submodule k (Fin 2 × Fin 2 → k)} (hW : IsInv (rep4 k) W)
    {v : Fin 2 × Fin 2 → k} (hv : v ∈ W) (i j : Fin 2) (hij : v (i, j) ≠ 0) :
    (fun p : Fin 2 × Fin 2 => if p = (i, j) then (1 : k) else 0) ∈ W := by
  have hproj1 : ∀ (s : k) (w : Fin 2 × Fin 2 → k), w ∈ W →
      (fun p : Fin 2 × Fin 2 => if p.1 = i then w p else 0) ∈ W := by
    intro _ w hw
    have hact : ∀ (sgn : k), (rep4 k (H1 k) w) = fun p => (if p.1 = 0 then (1 : k) else -1) * w p := by
      intro _; funext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [rep4, extProd, H1, sl2V1]
    have hmem : (1 / 2 : k) • (w + (if i = 0 then (1 : k) else -1) • rep4 k (H1 k) w) ∈ W :=
      Submodule.smul_mem W _ (Submodule.add_mem W hw (Submodule.smul_mem W _ (hW (H1 k) w hw)))
    have heq : (1 / 2 : k) • (w + (if i = 0 then (1 : k) else -1) • rep4 k (H1 k) w) =
        fun p => if p.1 = i then w p else 0 := by
      rw [hact 1]; funext ⟨a, b⟩
      fin_cases i <;> fin_cases a <;> (simp [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; try field_simp; try ring)
    rwa [heq] at hmem
  have h1 := hproj1 1 v hv
  have hact2 : ∀ w : Fin 2 × Fin 2 → k, (rep4 k (H2 k) w) = fun p => (if p.2 = 0 then (1 : k) else -1) * w p := by
    intro w; funext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [rep4, extProd, H2, sl2V1]
  have h2mem : (1 / 2 : k) • ((fun p : Fin 2 × Fin 2 => if p.1 = i then v p else 0) +
      (if j = 0 then (1 : k) else -1) • rep4 k (H2 k) (fun p => if p.1 = i then v p else 0)) ∈ W :=
    Submodule.smul_mem W _ (Submodule.add_mem W h1 (Submodule.smul_mem W _ (hW (H2 k) _ h1)))
  have h2eq : (1 / 2 : k) • ((fun p : Fin 2 × Fin 2 => if p.1 = i then v p else 0) +
      (if j = 0 then (1 : k) else -1) • rep4 k (H2 k) (fun p => if p.1 = i then v p else 0)) =
      v (i, j) • (fun p : Fin 2 × Fin 2 => if p = (i, j) then (1 : k) else 0) := by
    rw [hact2]; funext ⟨a, b⟩
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      (simp [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; try field_simp; try ring)
  rw [h2eq] at h2mem
  have := Submodule.smul_mem W (v (i, j))⁻¹ h2mem
  simpa [smul_smul, inv_mul_cancel₀ hij] using this

private lemma rep4_irrep (k : Type) [Field k] [CharZero k] : IsIrrep (rep4 k) := by
  refine ⟨⟨0, fun _ => 1, fun h => by have := congrFun h (0, 0); norm_num at this⟩, ?_⟩
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hbot
  obtain ⟨⟨i0, j0⟩, hij⟩ : ∃ p : Fin 2 × Fin 2, v p ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  have hgen := e2_mem_of_ne hW hv i0 j0 hij
  have he : ∀ i j : Fin 2, (fun p : Fin 2 × Fin 2 => if p = (i, j) then (1 : k) else 0) ∈ W := by
    have hE1 : ∀ i j : Fin 2, rep4 k (E1 k) (fun p => if p = (i, j) then (1 : k) else 0) =
        if i = 1 then (fun p => if p = (0, j) then (1 : k) else 0) else 0 := by
      intro i j; funext ⟨a, b⟩; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [rep4, extProd, E1, sl2V1]
    have hF1 : ∀ i j : Fin 2, rep4 k (F1 k) (fun p => if p = (i, j) then (1 : k) else 0) =
        if i = 0 then (fun p => if p = (1, j) then (1 : k) else 0) else 0 := by
      intro i j; funext ⟨a, b⟩; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [rep4, extProd, F1, sl2V1]
    have hE2 : ∀ i j : Fin 2, rep4 k (E2 k) (fun p => if p = (i, j) then (1 : k) else 0) =
        if j = 1 then (fun p => if p = (i, 0) then (1 : k) else 0) else 0 := by
      intro i j; funext ⟨a, b⟩; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [rep4, extProd, E2, sl2V1]
    have hF2 : ∀ i j : Fin 2, rep4 k (F2 k) (fun p => if p = (i, j) then (1 : k) else 0) =
        if j = 0 then (fun p => if p = (i, 1) then (1 : k) else 0) else 0 := by
      intro i j; funext ⟨a, b⟩; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [rep4, extProd, F2, sl2V1]
    have h00 : (fun p : Fin 2 × Fin 2 => if p = (0, 0) then (1 : k) else 0) ∈ W := by
      fin_cases i0 <;> fin_cases j0
      · exact hgen
      · have := hW (E2 k) _ hgen; simpa [hE2] using this
      · have := hW (E1 k) _ hgen; simpa [hE1] using this
      · have h1 := hW (E1 k) _ hgen; simp [hE1] at h1
        have h2 := hW (E2 k) _ h1; simpa [hE2] using h2
    have h10 : (fun p : Fin 2 × Fin 2 => if p = (1, 0) then (1 : k) else 0) ∈ W := by
      have := hW (F1 k) _ h00; simpa [hF1] using this
    have h01 : (fun p : Fin 2 × Fin 2 => if p = (0, 1) then (1 : k) else 0) ∈ W := by
      have := hW (F2 k) _ h00; simpa [hF2] using this
    have h11 : (fun p : Fin 2 × Fin 2 => if p = (1, 1) then (1 : k) else 0) ∈ W := by
      have := hW (F2 k) _ h10; simpa [hF2] using this
    intro i j; fin_cases i <;> fin_cases j <;> assumption
  exact basis_span_mem W fun ⟨i, j⟩ => he i j

private lemma eig3_apply {k : Type} [Field k] [CharZero k] (i a : Fin 3) :
    let ev : Fin 3 → k := fun x => match x with | 0 => 2 | 1 => -2 | 2 => 0
    (match i with
      | 0 => (1 / 8 : k) * ev a * (ev a + 2)
      | 1 => (1 / 8 : k) * ev a * (ev a - 2)
      | 2 => -(1 / 4 : k) * (ev a - 2) * (ev a + 2)) = if a = i then 1 else 0 := by
  fin_cases i <;> fin_cases a <;> norm_num

private lemma sl2V2_H_diag {k : Type} [Field k] (v : Fin 3 → k) (a : Fin 3) :
    sl2V2 (fun i => if i = 2 then (1 : k) else 0) v a =
      (match a with | 0 => (2 : k) | 1 => -2 | 2 => 0) * v a := by
  fin_cases a <;> simp [sl2V2, sl2Br]

private lemma sl2V2_proj_mem {k : Type} [Field k] [CharZero k] {ι : Type}
    (ρ : (Fin 3 → k) × (Fin 3 → k) →ₗ[k] ((Fin 3 × ι → k) →ₗ[k] (Fin 3 × ι → k)))
    (hH : ∀ v a b, ρ (H1 k) v (a, b) = (match a with | 0 => (2 : k) | 1 => -2 | 2 => 0) * v (a, b))
    {W : Submodule k (Fin 3 × ι → k)} (hW : IsInv ρ W)
    {v : Fin 3 × ι → k} (hv : v ∈ W) (i : Fin 3) :
    (fun p : Fin 3 × ι => if p.1 = i then v p else 0) ∈ W := by
  let T := ρ (H1 k)
  have hT2 : T (T v) ∈ W := hW (H1 k) _ (hW (H1 k) v hv)
  fin_cases i
  · have hm : (1 / 8 : k) • (T (T v) + (2 : k) • T v) ∈ W :=
      Submodule.smul_mem W _ (Submodule.add_mem W hT2 (Submodule.smul_mem W 2 (hW (H1 k) v hv)))
    have heq : (1 / 8 : k) • (T (T v) + (2 : k) • T v) = fun p => if p.1 = 0 then v p else 0 := by
      funext ⟨a, b⟩; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, T, hH]
      fin_cases a <;> (change _ = _; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ite_true, ite_false, Fin.reduceEq]; field_simp; ring)
    rwa [heq] at hm
  · have hm : (1 / 8 : k) • (T (T v) + (-2 : k) • T v) ∈ W :=
      Submodule.smul_mem W _ (Submodule.add_mem W hT2 (Submodule.smul_mem W (-2) (hW (H1 k) v hv)))
    have heq : (1 / 8 : k) • (T (T v) + (-2 : k) • T v) = fun p => if p.1 = 1 then v p else 0 := by
      funext ⟨a, b⟩; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, T, hH]
      fin_cases a <;> (change _ = _; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ite_true, ite_false, Fin.reduceEq]; field_simp; ring)
    rwa [heq] at hm
  · have hm : (-(1 / 4 : k)) • (T (T v) + (-4 : k) • v) ∈ W :=
      Submodule.smul_mem W _ (Submodule.add_mem W hT2 (Submodule.smul_mem W (-4) hv))
    have heq : (-(1 / 4 : k)) • (T (T v) + (-4 : k) • v) = fun p => if p.1 = 2 then v p else 0 := by
      funext ⟨a, b⟩; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, T, hH]
      fin_cases a <;> (change _ = _; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ite_true, ite_false, Fin.reduceEq]; field_simp; ring)
    rwa [heq] at hm

private lemma sl2V2_proj_memR {k : Type} [Field k] [CharZero k] {ι : Type}
    (ρ : (Fin 3 → k) × (Fin 3 → k) →ₗ[k] ((ι × Fin 3 → k) →ₗ[k] (ι × Fin 3 → k)))
    (hH : ∀ v a b, ρ (H2 k) v (a, b) = (match b with | 0 => (2 : k) | 1 => -2 | 2 => 0) * v (a, b))
    {W : Submodule k (ι × Fin 3 → k)} (hW : IsInv ρ W)
    {v : ι × Fin 3 → k} (hv : v ∈ W) (j : Fin 3) :
    (fun p : ι × Fin 3 => if p.2 = j then v p else 0) ∈ W := by
  let T := ρ (H2 k)
  have hT2 : T (T v) ∈ W := hW (H2 k) _ (hW (H2 k) v hv)
  fin_cases j
  · have hm : (1 / 8 : k) • (T (T v) + (2 : k) • T v) ∈ W :=
      Submodule.smul_mem W _ (Submodule.add_mem W hT2 (Submodule.smul_mem W 2 (hW (H2 k) v hv)))
    have heq : (1 / 8 : k) • (T (T v) + (2 : k) • T v) = fun p => if p.2 = 0 then v p else 0 := by
      funext ⟨a, b⟩; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, T, hH]
      fin_cases b <;> (change _ = _; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ite_true, ite_false, Fin.reduceEq]; field_simp; ring)
    rwa [heq] at hm
  · have hm : (1 / 8 : k) • (T (T v) + (-2 : k) • T v) ∈ W :=
      Submodule.smul_mem W _ (Submodule.add_mem W hT2 (Submodule.smul_mem W (-2) (hW (H2 k) v hv)))
    have heq : (1 / 8 : k) • (T (T v) + (-2 : k) • T v) = fun p => if p.2 = 1 then v p else 0 := by
      funext ⟨a, b⟩; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, T, hH]
      fin_cases b <;> (change _ = _; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ite_true, ite_false, Fin.reduceEq]; field_simp; ring)
    rwa [heq] at hm
  · have hm : (-(1 / 4 : k)) • (T (T v) + (-4 : k) • v) ∈ W :=
      Submodule.smul_mem W _ (Submodule.add_mem W hT2 (Submodule.smul_mem W (-4) hv))
    have heq : (-(1 / 4 : k)) • (T (T v) + (-4 : k) • v) = fun p => if p.2 = 2 then v p else 0 := by
      funext ⟨a, b⟩; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, T, hH]
      fin_cases b <;> (change _ = _; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ite_true, ite_false, Fin.reduceEq]; field_simp; ring)
    rwa [heq] at hm

set_option maxHeartbeats 800000 in
private lemma rep9_irrep (k : Type) [Field k] [CharZero k] : IsIrrep (rep9 k) := by
  refine ⟨⟨0, fun _ => 1, fun h => by have := congrFun h (0, 0); norm_num at this⟩, ?_⟩
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hbot
  obtain ⟨⟨i0, j0⟩, hij⟩ : ∃ p : Fin 3 × Fin 3, v p ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  have h1 := sl2V2_proj_mem (rep9 k) (fun w a b => by
    fin_cases a <;> fin_cases b <;> (simp [rep9, extProd, H1, sl2V2, sl2Br]; try ring)) hW hv i0
  have h2 := sl2V2_proj_memR (rep9 k) (fun w a b => by
    fin_cases b <;> fin_cases a <;> (simp [rep9, extProd, H2, sl2V2, sl2Br]; try ring)) hW h1 j0
  have heq : (fun p : Fin 3 × Fin 3 => if p.2 = j0 then (if p.1 = i0 then v p else 0) else 0) =
      v (i0, j0) • (fun p : Fin 3 × Fin 3 => if p = (i0, j0) then (1 : k) else 0) := by
    funext ⟨a, b⟩; by_cases ha : a = i0 <;> by_cases hb : b = j0 <;> simp [ha, hb]
  rw [heq] at h2
  have hgen : (fun p : Fin 3 × Fin 3 => if p = (i0, j0) then (1 : k) else 0) ∈ W := by
    simpa [smul_smul, inv_mul_cancel₀ hij] using Submodule.smul_mem W (v (i0, j0))⁻¹ h2
  have hstep1E : ∀ a b : Fin 3, (fun p : Fin 3 × Fin 3 => if p = (a, b) then (1 : k) else 0) ∈ W →
      (a = 2 → (fun p : Fin 3 × Fin 3 => if p = (0, b) then (1 : k) else 0) ∈ W) ∧
      (a = 1 → (fun p : Fin 3 × Fin 3 => if p = (2, b) then (1 : k) else 0) ∈ W) := by
    intro a b hm; constructor
    · rintro rfl; have h := hW (E1 k) _ hm
      have he : rep9 k (E1 k) (fun p => if p = (2, b) then (1 : k) else 0) = (-2 : k) • (fun p => if p = (0, b) then (1 : k) else 0) := by
        funext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> fin_cases b <;> (simp [rep9, extProd, E1, sl2V2, sl2Br]; try ring)
      rw [he] at h; simpa [smul_smul, show (-2 : k)⁻¹ * (-2) = 1 by field_simp] using Submodule.smul_mem W (-2 : k)⁻¹ h
    · rintro rfl; have h := hW (E1 k) _ hm
      have he : rep9 k (E1 k) (fun p => if p = (1, b) then (1 : k) else 0) = (fun p => if p = (2, b) then (1 : k) else 0) := by
        funext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> fin_cases b <;> (simp [rep9, extProd, E1, sl2V2, sl2Br]; try ring)
      rwa [he] at h
  have hstep1F : ∀ a b : Fin 3, (fun p : Fin 3 × Fin 3 => if p = (a, b) then (1 : k) else 0) ∈ W →
      (a = 0 → (fun p : Fin 3 × Fin 3 => if p = (2, b) then (1 : k) else 0) ∈ W) ∧
      (a = 2 → (fun p : Fin 3 × Fin 3 => if p = (1, b) then (1 : k) else 0) ∈ W) := by
    intro a b hm; constructor
    · rintro rfl; have h := hW (F1 k) _ hm
      have he : rep9 k (F1 k) (fun p => if p = (0, b) then (1 : k) else 0) = (-1 : k) • (fun p => if p = (2, b) then (1 : k) else 0) := by
        funext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> fin_cases b <;> (simp [rep9, extProd, F1, sl2V2, sl2Br]; try ring)
      rw [he] at h; simpa using Submodule.smul_mem W (-1 : k) h
    · rintro rfl; have h := hW (F1 k) _ hm
      have he : rep9 k (F1 k) (fun p => if p = (2, b) then (1 : k) else 0) = (2 : k) • (fun p => if p = (1, b) then (1 : k) else 0) := by
        funext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> fin_cases b <;> (simp [rep9, extProd, F1, sl2V2, sl2Br]; try ring)
      rw [he] at h; simpa [smul_smul, show (2 : k)⁻¹ * 2 = 1 by field_simp] using Submodule.smul_mem W (2 : k)⁻¹ h
  have hstep2E : ∀ a b : Fin 3, (fun p : Fin 3 × Fin 3 => if p = (a, b) then (1 : k) else 0) ∈ W →
      (b = 2 → (fun p : Fin 3 × Fin 3 => if p = (a, 0) then (1 : k) else 0) ∈ W) ∧
      (b = 1 → (fun p : Fin 3 × Fin 3 => if p = (a, 2) then (1 : k) else 0) ∈ W) := by
    intro a b hm; constructor
    · rintro rfl; have h := hW (E2 k) _ hm
      have he : rep9 k (E2 k) (fun p => if p = (a, 2) then (1 : k) else 0) = (-2 : k) • (fun p => if p = (a, 0) then (1 : k) else 0) := by
        funext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> fin_cases a <;> (simp [rep9, extProd, E2, sl2V2, sl2Br]; try ring)
      rw [he] at h; simpa [smul_smul, show (-2 : k)⁻¹ * (-2) = 1 by field_simp] using Submodule.smul_mem W (-2 : k)⁻¹ h
    · rintro rfl; have h := hW (E2 k) _ hm
      have he : rep9 k (E2 k) (fun p => if p = (a, 1) then (1 : k) else 0) = (fun p => if p = (a, 2) then (1 : k) else 0) := by
        funext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> fin_cases a <;> (simp [rep9, extProd, E2, sl2V2, sl2Br]; try ring)
      rwa [he] at h
  have hstep2F : ∀ a b : Fin 3, (fun p : Fin 3 × Fin 3 => if p = (a, b) then (1 : k) else 0) ∈ W →
      (b = 0 → (fun p : Fin 3 × Fin 3 => if p = (a, 2) then (1 : k) else 0) ∈ W) ∧
      (b = 2 → (fun p : Fin 3 × Fin 3 => if p = (a, 1) then (1 : k) else 0) ∈ W) := by
    intro a b hm; constructor
    · rintro rfl; have h := hW (F2 k) _ hm
      have he : rep9 k (F2 k) (fun p => if p = (a, 0) then (1 : k) else 0) = (-1 : k) • (fun p => if p = (a, 2) then (1 : k) else 0) := by
        funext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> fin_cases a <;> (simp [rep9, extProd, F2, sl2V2, sl2Br]; try ring)
      rw [he] at h; simpa using Submodule.smul_mem W (-1 : k) h
    · rintro rfl; have h := hW (F2 k) _ hm
      have he : rep9 k (F2 k) (fun p => if p = (a, 2) then (1 : k) else 0) = (2 : k) • (fun p => if p = (a, 1) then (1 : k) else 0) := by
        funext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> fin_cases a <;> (simp [rep9, extProd, F2, sl2V2, sl2Br]; try ring)
      rw [he] at h; simpa [smul_smul, show (2 : k)⁻¹ * 2 = 1 by field_simp] using Submodule.smul_mem W (2 : k)⁻¹ h
  have h0j : (fun p : Fin 3 × Fin 3 => if p = (0, j0) then (1 : k) else 0) ∈ W := by
    fin_cases i0
    · exact hgen
    · exact (hstep1E 2 j0 ((hstep1E 1 j0 hgen).2 rfl)).1 rfl
    · exact (hstep1E 2 j0 hgen).1 rfl
  have h00 : (fun p : Fin 3 × Fin 3 => if p = (0, 0) then (1 : k) else 0) ∈ W := by
    fin_cases j0
    · exact h0j
    · exact (hstep2E 0 2 ((hstep2E 0 1 h0j).2 rfl)).1 rfl
    · exact (hstep2E 0 2 h0j).1 rfl
  have hcol : ∀ a : Fin 3, (fun p : Fin 3 × Fin 3 => if p = (a, 0) then (1 : k) else 0) ∈ W := by
    intro a; fin_cases a
    · exact h00
    · exact (hstep1F 2 0 ((hstep1F 0 0 h00).1 rfl)).2 rfl
    · exact (hstep1F 0 0 h00).1 rfl
  exact basis_span_mem W fun ⟨a, b⟩ => by
    fin_cases b
    · exact hcol a
    · exact (hstep2F a 2 ((hstep2F a 0 (hcol a)).1 rfl)).2 rfl
    · exact (hstep2F a 0 (hcol a)).1 rfl

private lemma rep3L_irrep (k : Type) [Field k] [CharZero k] : IsIrrep (rep3L k) := by
  refine ⟨⟨0, fun _ => 1, fun h => by have := congrFun h (0, 0); norm_num at this⟩, ?_⟩
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hbot
  obtain ⟨⟨i0, j0⟩, hij⟩ : ∃ p : Fin 3 × Fin 1, v p ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  have h1 := sl2V2_proj_mem (rep3L k) (fun w a b => by
    fin_cases a <;> simp [rep3L, extProd, H1, sl2V2, sl2Br]) hW hv i0
  have heq : (fun p : Fin 3 × Fin 1 => if p.1 = i0 then v p else 0) =
      v (i0, 0) • (fun p : Fin 3 × Fin 1 => if p = (i0, 0) then (1 : k) else 0) := by
    funext ⟨a, b⟩; fin_cases b; by_cases ha : a = i0 <;> simp [ha]
  rw [heq] at h1
  have hij0 : v (i0, 0) ≠ 0 := by fin_cases j0; exact hij
  have hgen : (fun p : Fin 3 × Fin 1 => if p = (i0, 0) then (1 : k) else 0) ∈ W := by
    simpa [smul_smul, inv_mul_cancel₀ hij0] using Submodule.smul_mem W (v (i0, 0))⁻¹ h1
  have hE : ∀ a : Fin 3, (fun p : Fin 3 × Fin 1 => if p = (a, 0) then (1 : k) else 0) ∈ W →
      (a = 2 → (fun p : Fin 3 × Fin 1 => if p = (0, 0) then (1 : k) else 0) ∈ W) ∧
      (a = 1 → (fun p : Fin 3 × Fin 1 => if p = (2, 0) then (1 : k) else 0) ∈ W) := by
    intro a hm; constructor
    · rintro rfl; have h := hW (E1 k) _ hm
      have he : rep3L k (E1 k) (fun p => if p = (2, 0) then (1 : k) else 0) = (-2 : k) • (fun p => if p = (0, 0) then (1 : k) else 0) := by
        funext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [rep3L, extProd, E1, sl2V2, sl2Br]
      rw [he] at h; simpa [smul_smul, show (-2 : k)⁻¹ * (-2) = 1 by field_simp] using Submodule.smul_mem W (-2 : k)⁻¹ h
    · rintro rfl; have h := hW (E1 k) _ hm
      have he : rep3L k (E1 k) (fun p => if p = (1, 0) then (1 : k) else 0) = (fun p => if p = (2, 0) then (1 : k) else 0) := by
        funext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [rep3L, extProd, E1, sl2V2, sl2Br]
      rwa [he] at h
  have hF : ∀ a : Fin 3, (fun p : Fin 3 × Fin 1 => if p = (a, 0) then (1 : k) else 0) ∈ W →
      (a = 0 → (fun p : Fin 3 × Fin 1 => if p = (2, 0) then (1 : k) else 0) ∈ W) ∧
      (a = 2 → (fun p : Fin 3 × Fin 1 => if p = (1, 0) then (1 : k) else 0) ∈ W) := by
    intro a hm; constructor
    · rintro rfl; have h := hW (F1 k) _ hm
      have he : rep3L k (F1 k) (fun p => if p = (0, 0) then (1 : k) else 0) = (-1 : k) • (fun p => if p = (2, 0) then (1 : k) else 0) := by
        funext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [rep3L, extProd, F1, sl2V2, sl2Br]
      rw [he] at h; simpa using Submodule.smul_mem W (-1 : k) h
    · rintro rfl; have h := hW (F1 k) _ hm
      have he : rep3L k (F1 k) (fun p => if p = (2, 0) then (1 : k) else 0) = (2 : k) • (fun p => if p = (1, 0) then (1 : k) else 0) := by
        funext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [rep3L, extProd, F1, sl2V2, sl2Br]
      rw [he] at h; simpa [smul_smul, show (2 : k)⁻¹ * 2 = 1 by field_simp] using Submodule.smul_mem W (2 : k)⁻¹ h
  have h0 : (fun p : Fin 3 × Fin 1 => if p = (0, 0) then (1 : k) else 0) ∈ W := by
    fin_cases i0
    · exact hgen
    · exact (hE 2 ((hE 1 hgen).2 rfl)).1 rfl
    · exact (hE 2 hgen).1 rfl
  exact basis_span_mem W fun ⟨a, b⟩ => by
    fin_cases b; fin_cases a
    · exact h0
    · exact (hF 2 ((hF 0 h0).1 rfl)).2 rfl
    · exact (hF 0 h0).1 rfl

private lemma rep3R_irrep (k : Type) [Field k] [CharZero k] : IsIrrep (rep3R k) := by
  refine ⟨⟨0, fun _ => 1, fun h => by have := congrFun h (0, 0); norm_num at this⟩, ?_⟩
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hbot
  obtain ⟨⟨i0, j0⟩, hij⟩ : ∃ p : Fin 1 × Fin 3, v p ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  have h1 := sl2V2_proj_memR (rep3R k) (fun w a b => by
    fin_cases b <;> simp [rep3R, extProd, H2, sl2V2, sl2Br]) hW hv j0
  have heq : (fun p : Fin 1 × Fin 3 => if p.2 = j0 then v p else 0) =
      v (0, j0) • (fun p : Fin 1 × Fin 3 => if p = (0, j0) then (1 : k) else 0) := by
    funext ⟨a, b⟩; fin_cases a; by_cases hb : b = j0 <;> simp [hb]
  rw [heq] at h1
  have hij0 : v (0, j0) ≠ 0 := by fin_cases i0; exact hij
  have hgen : (fun p : Fin 1 × Fin 3 => if p = (0, j0) then (1 : k) else 0) ∈ W := by
    simpa [smul_smul, inv_mul_cancel₀ hij0] using Submodule.smul_mem W (v (0, j0))⁻¹ h1
  have hE : ∀ b : Fin 3, (fun p : Fin 1 × Fin 3 => if p = (0, b) then (1 : k) else 0) ∈ W →
      (b = 2 → (fun p : Fin 1 × Fin 3 => if p = (0, 0) then (1 : k) else 0) ∈ W) ∧
      (b = 1 → (fun p : Fin 1 × Fin 3 => if p = (0, 2) then (1 : k) else 0) ∈ W) := by
    intro b hm; constructor
    · rintro rfl; have h := hW (E2 k) _ hm
      have he : rep3R k (E2 k) (fun p => if p = (0, 2) then (1 : k) else 0) = (-2 : k) • (fun p => if p = (0, 0) then (1 : k) else 0) := by
        funext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [rep3R, extProd, E2, sl2V2, sl2Br]
      rw [he] at h; simpa [smul_smul, show (-2 : k)⁻¹ * (-2) = 1 by field_simp] using Submodule.smul_mem W (-2 : k)⁻¹ h
    · rintro rfl; have h := hW (E2 k) _ hm
      have he : rep3R k (E2 k) (fun p => if p = (0, 1) then (1 : k) else 0) = (fun p => if p = (0, 2) then (1 : k) else 0) := by
        funext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [rep3R, extProd, E2, sl2V2, sl2Br]
      rwa [he] at h
  have hF : ∀ b : Fin 3, (fun p : Fin 1 × Fin 3 => if p = (0, b) then (1 : k) else 0) ∈ W →
      (b = 0 → (fun p : Fin 1 × Fin 3 => if p = (0, 2) then (1 : k) else 0) ∈ W) ∧
      (b = 2 → (fun p : Fin 1 × Fin 3 => if p = (0, 1) then (1 : k) else 0) ∈ W) := by
    intro b hm; constructor
    · rintro rfl; have h := hW (F2 k) _ hm
      have he : rep3R k (F2 k) (fun p => if p = (0, 0) then (1 : k) else 0) = (-1 : k) • (fun p => if p = (0, 2) then (1 : k) else 0) := by
        funext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [rep3R, extProd, F2, sl2V2, sl2Br]
      rw [he] at h; simpa using Submodule.smul_mem W (-1 : k) h
    · rintro rfl; have h := hW (F2 k) _ hm
      have he : rep3R k (F2 k) (fun p => if p = (0, 2) then (1 : k) else 0) = (2 : k) • (fun p => if p = (0, 1) then (1 : k) else 0) := by
        funext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> simp [rep3R, extProd, F2, sl2V2, sl2Br]
      rw [he] at h; simpa [smul_smul, show (2 : k)⁻¹ * 2 = 1 by field_simp] using Submodule.smul_mem W (2 : k)⁻¹ h
  have h0 : (fun p : Fin 1 × Fin 3 => if p = (0, 0) then (1 : k) else 0) ∈ W := by
    fin_cases j0
    · exact hgen
    · exact (hE 2 ((hE 1 hgen).2 rfl)).1 rfl
    · exact (hE 2 hgen).1 rfl
  exact basis_span_mem W fun ⟨a, b⟩ => by
    fin_cases a; fin_cases b
    · exact h0
    · exact (hF 2 ((hF 0 h0).1 rfl)).2 rfl
    · exact (hF 0 h0).1 rfl

private lemma rep1_irrep (k : Type) [Field k] : IsIrrep (rep1 k) := by
  refine ⟨⟨0, fun _ => 1, fun h => by have := congrFun h (0, 0); norm_num at this⟩, ?_⟩
  intro W _
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hbot
  have h0 : v (0, 0) ≠ 0 := fun h => hv0 (funext fun ⟨a, b⟩ => by fin_cases a; fin_cases b; exact h)
  exact basis_span_mem W fun ⟨a, b⟩ => by
    fin_cases a; fin_cases b
    have heq : v = v (0, 0) • (fun p : Fin 1 × Fin 1 => if p = (0, 0) then (1 : k) else 0) := by
      funext ⟨x, y⟩; fin_cases x; fin_cases y; simp
    rw [heq] at hv
    simpa [smul_smul, inv_mul_cancel₀ h0] using Submodule.smul_mem W (v (0, 0))⁻¹ hv

set_option maxHeartbeats 800000 in
private lemma rep44_decomp (k : Type) [Field k] [CharZero k] :
    ∃ φ : ((Fin 2 × Fin 2) × (Fin 2 × Fin 2) → k) ≃ₗ[k]
      ((Fin 3 × Fin 3 → k) × ((Fin 3 → k) × (Fin 3 → k)) × (Fin 1 × Fin 1 → k)),
      ∀ X v, φ (rep44 k X v) = repDecomp k X (φ v) := by
  -- Clebsch-Gordan on a single factor: (Fin 2 × Fin 2 → k) ≃ (Fin 3 → k) × k
  let cg : (Fin 2 × Fin 2 → k) → (Fin 3 → k) := fun u i => match i with
    | 0 => u (0, 0) | 1 => -u (1, 1) | 2 => -(u (0, 1) + u (1, 0)) / 2
  let tr : (Fin 2 × Fin 2 → k) → k := fun u => u (0, 1) - u (1, 0)
  let cginv : (Fin 3 → k) × k → (Fin 2 × Fin 2 → k) := fun ⟨s, t⟩ p => match p with
    | (0, 0) => s 0 | (1, 1) => -s 1 | (0, 1) => -s 2 + t / 2 | (1, 0) => -s 2 - t / 2
  let toF : ((Fin 2 × Fin 2) × (Fin 2 × Fin 2) → k) →
      (Fin 3 × Fin 3 → k) × ((Fin 3 → k) × (Fin 3 → k)) × (Fin 1 × Fin 1 → k) := fun v =>
    (fun ⟨a, b⟩ => cg (fun u1 => cg (fun u2 => v ((u1.1, u2.1), (u1.2, u2.2))) b) a,
     (fun a => cg (fun u1 => tr (fun u2 => v ((u1.1, u2.1), (u1.2, u2.2)))) a,
      fun b => tr (fun u1 => cg (fun u2 => v ((u1.1, u2.1), (u1.2, u2.2))) b)),
     fun _ => tr (fun u1 => tr (fun u2 => v ((u1.1, u2.1), (u1.2, u2.2)))))
  let invF : (Fin 3 × Fin 3 → k) × ((Fin 3 → k) × (Fin 3 → k)) × (Fin 1 × Fin 1 → k) →
      ((Fin 2 × Fin 2) × (Fin 2 × Fin 2) → k) := fun ⟨s9, ⟨sL, sR⟩, s1⟩ ⟨⟨i1, i2⟩, ⟨j1, j2⟩⟩ =>
    cginv (fun a => cginv (fun b => s9 (a, b), sL a) (i2, j2),
           cginv (fun b => sR b, s1 (0, 0)) (i2, j2)) (i1, j1)
  have h2 : (2 : k) ≠ 0 := by norm_num
  refine ⟨{
    toFun := toF
    invFun := invF
    map_add' := fun v w => by
      refine Prod.ext (funext fun ⟨a, b⟩ => ?_) (Prod.ext (Prod.ext (funext fun a => ?_) (funext fun b => ?_)) (funext fun ⟨a, b⟩ => ?_))
      · fin_cases a <;> fin_cases b <;> (dsimp only [toF, cg, Prod.fst_add, Prod.snd_add, Pi.add_apply]; try ring)
      · fin_cases a <;> (dsimp only [toF, cg, tr, Prod.fst_add, Prod.snd_add, Pi.add_apply]; try ring)
      · fin_cases b <;> (dsimp only [toF, cg, tr, Prod.fst_add, Prod.snd_add, Pi.add_apply]; try ring)
      · dsimp only [toF, tr, Prod.fst_add, Prod.snd_add, Pi.add_apply]; try ring
    map_smul' := fun c v => by
      refine Prod.ext (funext fun ⟨a, b⟩ => ?_) (Prod.ext (Prod.ext (funext fun a => ?_) (funext fun b => ?_)) (funext fun ⟨a, b⟩ => ?_))
      · fin_cases a <;> fin_cases b <;> (dsimp only [toF, cg, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; try ring)
      · fin_cases a <;> (dsimp only [toF, cg, tr, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; try ring)
      · fin_cases b <;> (dsimp only [toF, cg, tr, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; try ring)
      · dsimp only [toF, tr, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; try ring
    left_inv := fun v => by
      funext ⟨⟨i1, i2⟩, ⟨j1, j2⟩⟩
      fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
        simp only [invF, toF, cg, tr, cginv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        (field_simp [h2] <;> ring)
    right_inv := fun ⟨s9, ⟨sL, sR⟩, s1⟩ => by
      refine Prod.ext (funext fun ⟨a, b⟩ => ?_) (Prod.ext (Prod.ext (funext fun a => ?_) (funext fun b => ?_)) (funext fun ⟨a, b⟩ => ?_))
      · fin_cases a <;> fin_cases b <;>
          simp only [toF, invF, cg, tr, cginv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
          (field_simp [h2] <;> ring)
      · fin_cases a <;> (simp only [toF, invF, cg, tr, cginv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; first | rfl | (field_simp [h2] <;> ring))
      · fin_cases b <;> (simp only [toF, invF, cg, tr, cginv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; first | rfl | (field_simp [h2] <;> ring))
      · fin_cases a; fin_cases b; simp only [toF, invF, cg, tr, cginv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; field_simp [h2] <;> ring
  }, ?_⟩
  intro ⟨X1, X2⟩ v
  refine Prod.ext (funext fun ⟨a, b⟩ => ?_) (Prod.ext (Prod.ext (funext fun a => ?_) (funext fun b => ?_)) (funext fun ⟨a, b⟩ => ?_))
  · fin_cases a <;> fin_cases b <;>
      (simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply, LinearMap.zero_apply, toF, cg, repDecomp, sumRep, rep9, rep44, diagProd, rep4, extProd, sl2V1, sl2V2, sl2Br, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; first | rfl | (field_simp [h2] <;> ring))
  · fin_cases a <;>
      (simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply, LinearMap.zero_apply, toF, cg, tr, repDecomp, sumRep, repAd, rep44, diagProd, rep4, extProd, sl2V1, sl22Br, sl2Br, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; first | rfl | (field_simp [h2] <;> ring))
  · fin_cases b <;>
      (simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply, LinearMap.zero_apply, toF, cg, tr, repDecomp, sumRep, repAd, rep44, diagProd, rep4, extProd, sl2V1, sl22Br, sl2Br, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; first | rfl | (field_simp [h2] <;> ring))
  · simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply, LinearMap.zero_apply, toF, tr, repDecomp, sumRep, rep1, rep44, diagProd, rep4, extProd, sl2V1, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply]; ring

private lemma repAd_decomp (k : Type) [Field k] :
    ∃ ψ : ((Fin 3 → k) × (Fin 3 → k)) ≃ₗ[k] ((Fin 3 × Fin 1 → k) × (Fin 1 × Fin 3 → k)),
      ∀ X v, ψ (repAd k X v) = sumRep (rep3L k) (rep3R k) X (ψ v) := by
  refine ⟨{
    toFun := fun ⟨v1, v2⟩ => (fun p => v1 p.1, fun p => v2 p.2)
    invFun := fun ⟨w1, w2⟩ => (fun a => w1 (a, 0), fun b => w2 (0, b))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun ⟨v1, v2⟩ => rfl
    right_inv := fun ⟨w1, w2⟩ => Prod.ext (funext fun ⟨a, b⟩ => by fin_cases b; rfl) (funext fun ⟨a, b⟩ => by fin_cases a; rfl)
  }, fun ⟨X1, X2⟩ ⟨v1, v2⟩ => Prod.ext (funext fun ⟨a, b⟩ => by simp [repAd, sumRep, rep3L, rep3R, extProd, sl2V2, sl22Br]) (funext fun ⟨a, b⟩ => by simp [repAd, sumRep, rep3L, rep3R, extProd, sl2V2, sl22Br])⟩

private lemma tensorR_braided {k : Type} [CommRing k] {α β : Type} [Fintype α] [Fintype β]
    (R₁ : (α × α) → (α × α) → k) (R₂ : (β × β) → (β × β) → k)
    (h1 : IsBraidedYBE R₁) (h2 : IsBraidedYBE R₂) : IsBraidedYBE (tensorR R₁ R₂) := by
  intro v; funext ⟨⟨i1, j1⟩, ⟨i2, j2⟩, ⟨i3, j3⟩⟩
  have hact_sep : ∀ (f₁ : α × α × α → k) (f₂ : β × β × β → k),
      actL (tensorR R₁ R₂) (fun t => f₁ (t.1.1, t.2.1.1, t.2.2.1) * f₂ (t.1.2, t.2.1.2, t.2.2.2)) =
        fun t => actL R₁ f₁ (t.1.1, t.2.1.1, t.2.2.1) * actL R₂ f₂ (t.1.2, t.2.1.2, t.2.2.2) := by
    intro f₁ f₂; funext ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩; unfold actL tensorR
    calc ∑ x1 : α × β, ∑ x2 : α × β,
          R₁ (a1, a2) (x1.1, x2.1) * R₂ (b1, b2) (x1.2, x2.2) * (f₁ (x1.1, x2.1, a3) * f₂ (x1.2, x2.2, b3))
        = ∑ x1 : α, ∑ y1 : β, ∑ x2 : α, ∑ y2 : β,
            (R₁ (a1, a2) (x1, x2) * f₁ (x1, x2, a3)) * (R₂ (b1, b2) (y1, y2) * f₂ (y1, y2, b3)) := by
          simp only [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ x1 : α, ∑ x2 : α, ∑ y1 : β, ∑ y2 : β,
            (R₁ (a1, a2) (x1, x2) * f₁ (x1, x2, a3)) * (R₂ (b1, b2) (y1, y2) * f₂ (y1, y2, b3)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = (∑ x1 : α, ∑ x2 : α, R₁ (a1, a2) (x1, x2) * f₁ (x1, x2, a3)) *
          (∑ y1 : β, ∑ y2 : β, R₂ (b1, b2) (y1, y2) * f₂ (y1, y2, b3)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = _ := by simp only [Fintype.sum_prod_type]
  have hactR_sep : ∀ (f₁ : α × α × α → k) (f₂ : β × β × β → k),
      actR (tensorR R₁ R₂) (fun t => f₁ (t.1.1, t.2.1.1, t.2.2.1) * f₂ (t.1.2, t.2.1.2, t.2.2.2)) =
        fun t => actR R₁ f₁ (t.1.1, t.2.1.1, t.2.2.1) * actR R₂ f₂ (t.1.2, t.2.1.2, t.2.2.2) := by
    intro f₁ f₂; funext ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩; unfold actR tensorR
    calc ∑ x2 : α × β, ∑ x3 : α × β,
          R₁ (a2, a3) (x2.1, x3.1) * R₂ (b2, b3) (x2.2, x3.2) * (f₁ (a1, x2.1, x3.1) * f₂ (b1, x2.2, x3.2))
        = ∑ x2 : α, ∑ y2 : β, ∑ x3 : α, ∑ y3 : β,
            (R₁ (a2, a3) (x2, x3) * f₁ (a1, x2, x3)) * (R₂ (b2, b3) (y2, y3) * f₂ (b1, y2, y3)) := by
          simp only [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ x2 : α, ∑ x3 : α, ∑ y2 : β, ∑ y3 : β,
            (R₁ (a2, a3) (x2, x3) * f₁ (a1, x2, x3)) * (R₂ (b2, b3) (y2, y3) * f₂ (b1, y2, y3)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = (∑ x2 : α, ∑ x3 : α, R₁ (a2, a3) (x2, x3) * f₁ (a1, x2, x3)) *
          (∑ y2 : β, ∑ y3 : β, R₂ (b2, b3) (y2, y3) * f₂ (b1, y2, y3)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = _ := by simp only [Fintype.sum_prod_type]
  classical
  have hdec : v = fun s => ∑ t : (α × β) × (α × β) × (α × β), v t *
      ((if (s.1.1, s.2.1.1, s.2.2.1) = (t.1.1, t.2.1.1, t.2.2.1) then (1 : k) else 0) *
       (if (s.1.2, s.2.1.2, s.2.2.2) = (t.1.2, t.2.1.2, t.2.2.2) then (1 : k) else 0)) := by
    funext ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩
    have hiff : ∀ t : (α × β) × (α × β) × (α × β),
        ((a1, a2, a3) = (t.1.1, t.2.1.1, t.2.2.1) ∧ (b1, b2, b3) = (t.1.2, t.2.1.2, t.2.2.2)) ↔
        ((a1, b1), (a2, b2), (a3, b3)) = t := by
      rintro ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩; simp [Prod.mk.injEq]; tauto
    symm
    calc ∑ t : (α × β) × (α × β) × (α × β), v t *
            ((if (a1, a2, a3) = (t.1.1, t.2.1.1, t.2.2.1) then (1 : k) else 0) *
             (if (b1, b2, b3) = (t.1.2, t.2.1.2, t.2.2.2) then (1 : k) else 0))
        = ∑ t : (α × β) × (α × β) × (α × β),
            if ((a1, b1), (a2, b2), (a3, b3)) = t then v t else 0 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [mul_ite, mul_one, mul_zero, ← hiff t]; split_ifs <;> simp_all
      _ = v ((a1, b1), (a2, b2), (a3, b3)) := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hLsum : ∀ (g : ((α × β) × (α × β) × (α × β)) → ((α × β) × (α × β) × (α × β)) → k),
      actL (tensorR R₁ R₂) (fun s => ∑ t, g t s) = fun s => ∑ t, actL (tensorR R₁ R₂) (g t) s := by
    intro g; funext ⟨x1, x2, x3⟩; unfold actL; simp only [Finset.mul_sum]
    calc ∑ a1, ∑ a2, ∑ t, tensorR R₁ R₂ (x1, x2) (a1, a2) * g t (a1, a2, x3)
        = ∑ a1, ∑ t, ∑ a2, tensorR R₁ R₂ (x1, x2) (a1, a2) * g t (a1, a2, x3) :=
          Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
      _ = ∑ t, ∑ a1, ∑ a2, tensorR R₁ R₂ (x1, x2) (a1, a2) * g t (a1, a2, x3) := Finset.sum_comm
  have hRsum : ∀ (g : ((α × β) × (α × β) × (α × β)) → ((α × β) × (α × β) × (α × β)) → k),
      actR (tensorR R₁ R₂) (fun s => ∑ t, g t s) = fun s => ∑ t, actR (tensorR R₁ R₂) (g t) s := by
    intro g; funext ⟨x1, x2, x3⟩; unfold actR; simp only [Finset.mul_sum]
    calc ∑ a2, ∑ a3, ∑ t, tensorR R₁ R₂ (x2, x3) (a2, a3) * g t (x1, a2, a3)
        = ∑ a2, ∑ t, ∑ a3, tensorR R₁ R₂ (x2, x3) (a2, a3) * g t (x1, a2, a3) :=
          Finset.sum_congr rfl fun a2 _ => Finset.sum_comm
      _ = ∑ t, ∑ a2, ∑ a3, tensorR R₁ R₂ (x2, x3) (a2, a3) * g t (x1, a2, a3) := Finset.sum_comm
  have hLsmul : ∀ (c : k) g, actL (tensorR R₁ R₂) (fun s => c * g s) = fun s => c * actL (tensorR R₁ R₂) g s := fun c g => by
    funext ⟨x1, x2, x3⟩; unfold actL; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by ring
  have hRsmul : ∀ (c : k) g, actR (tensorR R₁ R₂) (fun s => c * g s) = fun s => c * actR (tensorR R₁ R₂) g s := fun c g => by
    funext ⟨x1, x2, x3⟩; unfold actR; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => by ring
  have htot : actL (tensorR R₁ R₂) (actR (tensorR R₁ R₂) (actL (tensorR R₁ R₂) v)) =
      actR (tensorR R₁ R₂) (actL (tensorR R₁ R₂) (actR (tensorR R₁ R₂) v)) := by
    conv_lhs => rw [hdec]
    conv_rhs => rw [hdec]
    simp only [hLsum, hRsum, hLsmul, hRsmul]
    have hsep : ∀ (f₁ : α × α × α → k) (f₂ : β × β × β → k),
        actL (tensorR R₁ R₂) (actR (tensorR R₁ R₂) (actL (tensorR R₁ R₂)
          (fun q => f₁ (q.1.1, q.2.1.1, q.2.2.1) * f₂ (q.1.2, q.2.1.2, q.2.2.2)))) =
        actR (tensorR R₁ R₂) (actL (tensorR R₁ R₂) (actR (tensorR R₁ R₂)
          (fun q => f₁ (q.1.1, q.2.1.1, q.2.2.1) * f₂ (q.1.2, q.2.1.2, q.2.2.2)))) := by
      intro f₁ f₂
      rw [hact_sep, hactR_sep, hact_sep, hactR_sep, hact_sep, hactR_sep, h1 f₁, h2 f₂]
    funext s; refine Finset.sum_congr rfl fun t _ => ?_; congr 1
    exact congrFun (hsep (fun u => if u = (t.1.1, t.2.1.1, t.2.2.1) then 1 else 0)
                         (fun u => if u = (t.1.2, t.2.1.2, t.2.2.2) then 1 else 0)) s
  exact congrFun htot ((i1, j1), (i2, j2), (i3, j3))

private lemma tensorR_unbraided {k : Type} [CommRing k] {α β : Type} [Fintype α] [Fintype β]
    (R₁ : (α × α) → (α × α) → k) (R₂ : (β × β) → (β × β) → k)
    (h1 : IsUnbraidedYBE R₁) (h2 : IsUnbraidedYBE R₂) : IsUnbraidedYBE (tensorR R₁ R₂) := by
  classical
  have hactL : ∀ (f₁ : α × α × α → k) (f₂ : β × β × β → k),
      actL (tensorR R₁ R₂) (fun t => f₁ (t.1.1, t.2.1.1, t.2.2.1) * f₂ (t.1.2, t.2.1.2, t.2.2.2)) =
        fun t => actL R₁ f₁ (t.1.1, t.2.1.1, t.2.2.1) * actL R₂ f₂ (t.1.2, t.2.1.2, t.2.2.2) := by
    intro f₁ f₂; funext ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩; unfold actL tensorR
    calc ∑ x1 : α × β, ∑ x2 : α × β,
          R₁ (a1, a2) (x1.1, x2.1) * R₂ (b1, b2) (x1.2, x2.2) * (f₁ (x1.1, x2.1, a3) * f₂ (x1.2, x2.2, b3))
        = ∑ x1 : α, ∑ y1 : β, ∑ x2 : α, ∑ y2 : β,
            (R₁ (a1, a2) (x1, x2) * f₁ (x1, x2, a3)) * (R₂ (b1, b2) (y1, y2) * f₂ (y1, y2, b3)) := by
          simp only [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ x1 : α, ∑ x2 : α, ∑ y1 : β, ∑ y2 : β,
            (R₁ (a1, a2) (x1, x2) * f₁ (x1, x2, a3)) * (R₂ (b1, b2) (y1, y2) * f₂ (y1, y2, b3)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = (∑ x1 : α, ∑ x2 : α, R₁ (a1, a2) (x1, x2) * f₁ (x1, x2, a3)) *
          (∑ y1 : β, ∑ y2 : β, R₂ (b1, b2) (y1, y2) * f₂ (y1, y2, b3)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = _ := by simp only [Fintype.sum_prod_type]
  have hactR : ∀ (f₁ : α × α × α → k) (f₂ : β × β × β → k),
      actR (tensorR R₁ R₂) (fun t => f₁ (t.1.1, t.2.1.1, t.2.2.1) * f₂ (t.1.2, t.2.1.2, t.2.2.2)) =
        fun t => actR R₁ f₁ (t.1.1, t.2.1.1, t.2.2.1) * actR R₂ f₂ (t.1.2, t.2.1.2, t.2.2.2) := by
    intro f₁ f₂; funext ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩; unfold actR tensorR
    calc ∑ x2 : α × β, ∑ x3 : α × β,
          R₁ (a2, a3) (x2.1, x3.1) * R₂ (b2, b3) (x2.2, x3.2) * (f₁ (a1, x2.1, x3.1) * f₂ (b1, x2.2, x3.2))
        = ∑ x2 : α, ∑ y2 : β, ∑ x3 : α, ∑ y3 : β,
            (R₁ (a2, a3) (x2, x3) * f₁ (a1, x2, x3)) * (R₂ (b2, b3) (y2, y3) * f₂ (b1, y2, y3)) := by
          simp only [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ x2 : α, ∑ x3 : α, ∑ y2 : β, ∑ y3 : β,
            (R₁ (a2, a3) (x2, x3) * f₁ (a1, x2, x3)) * (R₂ (b2, b3) (y2, y3) * f₂ (b1, y2, y3)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = (∑ x2 : α, ∑ x3 : α, R₁ (a2, a3) (x2, x3) * f₁ (a1, x2, x3)) *
          (∑ y2 : β, ∑ y3 : β, R₂ (b2, b3) (y2, y3) * f₂ (b1, y2, y3)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = _ := by simp only [Fintype.sum_prod_type]
  have hact13 : ∀ (f₁ : α × α × α → k) (f₂ : β × β × β → k),
      act13 (tensorR R₁ R₂) (fun t => f₁ (t.1.1, t.2.1.1, t.2.2.1) * f₂ (t.1.2, t.2.1.2, t.2.2.2)) =
        fun t => act13 R₁ f₁ (t.1.1, t.2.1.1, t.2.2.1) * act13 R₂ f₂ (t.1.2, t.2.1.2, t.2.2.2) := by
    intro f₁ f₂; funext ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩; unfold act13 tensorR
    calc ∑ x1 : α × β, ∑ x3 : α × β,
          R₁ (a1, a3) (x1.1, x3.1) * R₂ (b1, b3) (x1.2, x3.2) * (f₁ (x1.1, a2, x3.1) * f₂ (x1.2, b2, x3.2))
        = ∑ x1 : α, ∑ y1 : β, ∑ x3 : α, ∑ y3 : β,
            (R₁ (a1, a3) (x1, x3) * f₁ (x1, a2, x3)) * (R₂ (b1, b3) (y1, y3) * f₂ (y1, b2, y3)) := by
          simp only [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ x1 : α, ∑ x3 : α, ∑ y1 : β, ∑ y3 : β,
            (R₁ (a1, a3) (x1, x3) * f₁ (x1, a2, x3)) * (R₂ (b1, b3) (y1, y3) * f₂ (y1, b2, y3)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = (∑ x1 : α, ∑ x3 : α, R₁ (a1, a3) (x1, x3) * f₁ (x1, a2, x3)) *
          (∑ y1 : β, ∑ y3 : β, R₂ (b1, b3) (y1, y3) * f₂ (y1, b2, y3)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = _ := by simp only [Fintype.sum_prod_type]
  intro v
  have hdec : v = fun s => ∑ t : (α × β) × (α × β) × (α × β), v t *
      ((if (s.1.1, s.2.1.1, s.2.2.1) = (t.1.1, t.2.1.1, t.2.2.1) then (1 : k) else 0) *
       (if (s.1.2, s.2.1.2, s.2.2.2) = (t.1.2, t.2.1.2, t.2.2.2) then (1 : k) else 0)) := by
    funext ⟨⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩
    have hiff : ∀ t : (α × β) × (α × β) × (α × β),
        ((a1, a2, a3) = (t.1.1, t.2.1.1, t.2.2.1) ∧ (b1, b2, b3) = (t.1.2, t.2.1.2, t.2.2.2)) ↔
        ((a1, b1), (a2, b2), (a3, b3)) = t := by
      rintro ⟨⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩⟩; simp [Prod.mk.injEq]; tauto
    symm
    calc ∑ t : (α × β) × (α × β) × (α × β), v t *
            ((if (a1, a2, a3) = (t.1.1, t.2.1.1, t.2.2.1) then (1 : k) else 0) *
             (if (b1, b2, b3) = (t.1.2, t.2.1.2, t.2.2.2) then (1 : k) else 0))
        = ∑ t : (α × β) × (α × β) × (α × β),
            if ((a1, b1), (a2, b2), (a3, b3)) = t then v t else 0 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [mul_ite, mul_one, mul_zero, ← hiff t]; split_ifs <;> simp_all
      _ = v ((a1, b1), (a2, b2), (a3, b3)) := by
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hLsum : ∀ g : ((α × β) × (α × β) × (α × β)) → ((α × β) × (α × β) × (α × β)) → k, actL (tensorR R₁ R₂) (fun s => ∑ t, g t s) = fun s => ∑ t, actL (tensorR R₁ R₂) (g t) s := by
    intro g; funext ⟨x1, x2, x3⟩; unfold actL; simp only [Finset.mul_sum]
    calc ∑ a1, ∑ a2, ∑ t, tensorR R₁ R₂ (x1, x2) (a1, a2) * g t (a1, a2, x3)
        = ∑ a1, ∑ t, ∑ a2, tensorR R₁ R₂ (x1, x2) (a1, a2) * g t (a1, a2, x3) :=
          Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
      _ = ∑ t, ∑ a1, ∑ a2, tensorR R₁ R₂ (x1, x2) (a1, a2) * g t (a1, a2, x3) := Finset.sum_comm
  have hRsum : ∀ g : ((α × β) × (α × β) × (α × β)) → ((α × β) × (α × β) × (α × β)) → k, actR (tensorR R₁ R₂) (fun s => ∑ t, g t s) = fun s => ∑ t, actR (tensorR R₁ R₂) (g t) s := by
    intro g; funext ⟨x1, x2, x3⟩; unfold actR; simp only [Finset.mul_sum]
    calc ∑ a2, ∑ a3, ∑ t, tensorR R₁ R₂ (x2, x3) (a2, a3) * g t (x1, a2, a3)
        = ∑ a2, ∑ t, ∑ a3, tensorR R₁ R₂ (x2, x3) (a2, a3) * g t (x1, a2, a3) :=
          Finset.sum_congr rfl fun a2 _ => Finset.sum_comm
      _ = ∑ t, ∑ a2, ∑ a3, tensorR R₁ R₂ (x2, x3) (a2, a3) * g t (x1, a2, a3) := Finset.sum_comm
  have h13sum : ∀ g : ((α × β) × (α × β) × (α × β)) → ((α × β) × (α × β) × (α × β)) → k, act13 (tensorR R₁ R₂) (fun s => ∑ t, g t s) = fun s => ∑ t, act13 (tensorR R₁ R₂) (g t) s := by
    intro g; funext ⟨x1, x2, x3⟩; unfold act13; simp only [Finset.mul_sum]
    calc ∑ a1, ∑ a3, ∑ t, tensorR R₁ R₂ (x1, x3) (a1, a3) * g t (a1, x2, a3)
        = ∑ a1, ∑ t, ∑ a3, tensorR R₁ R₂ (x1, x3) (a1, a3) * g t (a1, x2, a3) :=
          Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
      _ = ∑ t, ∑ a1, ∑ a3, tensorR R₁ R₂ (x1, x3) (a1, a3) * g t (a1, x2, a3) := Finset.sum_comm
  have hLsm : ∀ (c : k) g, actL (tensorR R₁ R₂) (fun s => c * g s) = fun s => c * actL (tensorR R₁ R₂) g s := fun c g => by
    funext ⟨x1, x2, x3⟩; unfold actL; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a2 _ => by ring
  have hRsm : ∀ (c : k) g, actR (tensorR R₁ R₂) (fun s => c * g s) = fun s => c * actR (tensorR R₁ R₂) g s := fun c g => by
    funext ⟨x1, x2, x3⟩; unfold actR; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => by ring
  have h13sm : ∀ (c : k) g, act13 (tensorR R₁ R₂) (fun s => c * g s) = fun s => c * act13 (tensorR R₁ R₂) g s := fun c g => by
    funext ⟨x1, x2, x3⟩; unfold act13; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun a3 _ => by ring
  conv_lhs => rw [hdec]
  conv_rhs => rw [hdec]
  simp only [hLsum, hRsum, h13sum, hLsm, hRsm, h13sm]
  have hsep : ∀ (f₁ : α × α × α → k) (f₂ : β × β × β → k),
      actL (tensorR R₁ R₂) (act13 (tensorR R₁ R₂) (actR (tensorR R₁ R₂)
        (fun q => f₁ (q.1.1, q.2.1.1, q.2.2.1) * f₂ (q.1.2, q.2.1.2, q.2.2.2)))) =
      actR (tensorR R₁ R₂) (act13 (tensorR R₁ R₂) (actL (tensorR R₁ R₂)
        (fun q => f₁ (q.1.1, q.2.1.1, q.2.2.1) * f₂ (q.1.2, q.2.1.2, q.2.2.2)))) := by
    intro f₁ f₂
    rw [hactR, hact13, hactL, hactL, hact13, hactR, h1 f₁, h2 f₂]
  funext s; refine Finset.sum_congr rfl fun t _ => ?_; congr 1
  exact congrFun (hsep (fun u => if u = (t.1.1, t.2.1.1, t.2.2.1) then 1 else 0)
                       (fun u => if u = (t.1.2, t.2.1.2, t.2.2.2) then 1 else 0)) s

private lemma sumBraidedR_braided {k : Type} [CommRing k] {α β : Type}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (R₁ : (α × α) → (α × α) → k) (R₂ : (β × β) → (β × β) → k)
    (h1 : IsBraidedYBE R₁) (h2 : IsBraidedYBE R₂) : IsBraidedYBE (sumBraidedR R₁ R₂) := by
  have hL : ∀ (w : (α ⊕ β) × (α ⊕ β) × (α ⊕ β) → k) (i1 i2 i3 : α ⊕ β),
      actL (sumBraidedR R₁ R₂) w (i1, i2, i3) = match i1, i2 with
        | .inl a1, .inl a2 => ∑ x1 : α, ∑ x2 : α, R₁ (a1, a2) (x1, x2) * w (.inl x1, .inl x2, i3)
        | .inr b1, .inr b2 => ∑ y1 : β, ∑ y2 : β, R₂ (b1, b2) (y1, y2) * w (.inr y1, .inr y2, i3)
        | .inl a1, .inr b2 => w (.inr b2, .inl a1, i3)
        | .inr b1, .inl a2 => w (.inl a2, .inr b1, i3) := by
    intro w i1 i2 i3; unfold actL sumBraidedR
    cases i1 <;> cases i2 <;> simp [Fintype.sum_sum_type, ite_and]
  have hR : ∀ (w : (α ⊕ β) × (α ⊕ β) × (α ⊕ β) → k) (i1 i2 i3 : α ⊕ β),
      actR (sumBraidedR R₁ R₂) w (i1, i2, i3) = match i2, i3 with
        | .inl a2, .inl a3 => ∑ x2 : α, ∑ x3 : α, R₁ (a2, a3) (x2, x3) * w (i1, .inl x2, .inl x3)
        | .inr b2, .inr b3 => ∑ y2 : β, ∑ y3 : β, R₂ (b2, b3) (y2, y3) * w (i1, .inr y2, .inr y3)
        | .inl a2, .inr b3 => w (i1, .inr b3, .inl a2)
        | .inr b2, .inl a3 => w (i1, .inl a3, .inr b2) := by
    intro w i1 i2 i3; unfold actR sumBraidedR
    cases i2 <;> cases i3 <;> simp [Fintype.sum_sum_type, ite_and]
  intro v; funext ⟨i1, i2, i3⟩
  cases i1 with
  | inl a1 => cases i2 with
    | inl a2 => cases i3 with
      | inl a3 =>
        simp only [hL, hR]
        exact congrFun (h1 (fun t => v (.inl t.1, .inl t.2.1, .inl t.2.2))) (a1, a2, a3)
      | inr b3 => simp only [hL, hR]
    | inr b2 => cases i3 with
      | inl a3 => simp only [hL, hR]
      | inr b3 => simp only [hL, hR]
  | inr b1 => cases i2 with
    | inl a2 => cases i3 with
      | inl a3 => simp only [hL, hR]
      | inr b3 => simp only [hL, hR]
    | inr b2 => cases i3 with
      | inl a3 => simp only [hL, hR]
      | inr b3 =>
        simp only [hL, hR]
        exact congrFun (h2 (fun t => v (.inr t.1, .inr t.2.1, .inr t.2.2))) (b1, b2, b3)

private lemma sumUnbraidedR_unbraided {k : Type} [CommRing k] {α β : Type}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (R₁ : (α × α) → (α × α) → k) (R₂ : (β × β) → (β × β) → k)
    (h1 : IsUnbraidedYBE R₁) (h2 : IsUnbraidedYBE R₂) : IsUnbraidedYBE (sumUnbraidedR R₁ R₂) := by
  have hL : ∀ (w : (α ⊕ β) × (α ⊕ β) × (α ⊕ β) → k) (i1 i2 i3 : α ⊕ β),
      actL (sumUnbraidedR R₁ R₂) w (i1, i2, i3) = match i1, i2 with
        | .inl a1, .inl a2 => ∑ x1 : α, ∑ x2 : α, R₁ (a1, a2) (x1, x2) * w (.inl x1, .inl x2, i3)
        | .inr b1, .inr b2 => ∑ y1 : β, ∑ y2 : β, R₂ (b1, b2) (y1, y2) * w (.inr y1, .inr y2, i3)
        | .inl a1, .inr b2 => w (.inl a1, .inr b2, i3)
        | .inr b1, .inl a2 => w (.inr b1, .inl a2, i3) := by
    intro w i1 i2 i3; unfold actL sumUnbraidedR
    cases i1 <;> cases i2 <;> simp [Fintype.sum_sum_type, ite_and]
  have hR : ∀ (w : (α ⊕ β) × (α ⊕ β) × (α ⊕ β) → k) (i1 i2 i3 : α ⊕ β),
      actR (sumUnbraidedR R₁ R₂) w (i1, i2, i3) = match i2, i3 with
        | .inl a2, .inl a3 => ∑ x2 : α, ∑ x3 : α, R₁ (a2, a3) (x2, x3) * w (i1, .inl x2, .inl x3)
        | .inr b2, .inr b3 => ∑ y2 : β, ∑ y3 : β, R₂ (b2, b3) (y2, y3) * w (i1, .inr y2, .inr y3)
        | .inl a2, .inr b3 => w (i1, .inl a2, .inr b3)
        | .inr b2, .inl a3 => w (i1, .inr b2, .inl a3) := by
    intro w i1 i2 i3; unfold actR sumUnbraidedR
    cases i2 <;> cases i3 <;> simp [Fintype.sum_sum_type, ite_and]
  have h13 : ∀ (w : (α ⊕ β) × (α ⊕ β) × (α ⊕ β) → k) (i1 i2 i3 : α ⊕ β),
      act13 (sumUnbraidedR R₁ R₂) w (i1, i2, i3) = match i1, i3 with
        | .inl a1, .inl a3 => ∑ x1 : α, ∑ x3 : α, R₁ (a1, a3) (x1, x3) * w (.inl x1, i2, .inl x3)
        | .inr b1, .inr b3 => ∑ y1 : β, ∑ y3 : β, R₂ (b1, b3) (y1, y3) * w (.inr y1, i2, .inr y3)
        | .inl a1, .inr b3 => w (.inl a1, i2, .inr b3)
        | .inr b1, .inl a3 => w (.inr b1, i2, .inl a3) := by
    intro w i1 i2 i3; unfold act13 sumUnbraidedR
    cases i1 <;> cases i3 <;> simp [Fintype.sum_sum_type, ite_and]
  intro v; funext ⟨i1, i2, i3⟩
  cases i1 with
  | inl a1 => cases i2 with
    | inl a2 => cases i3 with
      | inl a3 =>
        simp only [hL, hR, h13]
        exact congrFun (h1 (fun t => v (.inl t.1, .inl t.2.1, .inl t.2.2))) (a1, a2, a3)
      | inr b3 => simp only [hL, hR, h13]
    | inr b2 => cases i3 with
      | inl a3 => simp only [hL, hR, h13]
      | inr b3 => simp only [hL, hR, h13]
  | inr b1 => cases i2 with
    | inl a2 => cases i3 with
      | inl a3 => simp only [hL, hR, h13]
      | inr b3 => simp only [hL, hR, h13]
    | inr b2 => cases i3 with
      | inl a3 => simp only [hL, hR, h13]
      | inr b3 =>
        simp only [hL, hR, h13]
        exact congrFun (h2 (fun t => v (.inr t.1, .inr t.2.1, .inr t.2.2))) (b1, b2, b3)

private lemma uqSl2R_braided {k : Type} [Field k] (q : k) (hq : q ≠ 0) :
    IsBraidedYBE (uqSl2R q) := by
  have hL : ∀ (w : Fin 2 × Fin 2 × Fin 2 → k) (i1 i2 i3 : Fin 2),
      actL (uqSl2R q) w (i1, i2, i3) = match i1, i2 with
        | 0, 0 => q * w (0, 0, i3)
        | 1, 1 => q * w (1, 1, i3)
        | 0, 1 => w (1, 0, i3)
        | 1, 0 => w (0, 1, i3) + (q - q⁻¹) * w (1, 0, i3) := by
    intro w i1 i2 i3
    fin_cases i1 <;> fin_cases i2 <;> (simp [actL, uqSl2R, Fin.sum_univ_two]; try ring)
  have hR : ∀ (w : Fin 2 × Fin 2 × Fin 2 → k) (i1 i2 i3 : Fin 2),
      actR (uqSl2R q) w (i1, i2, i3) = match i2, i3 with
        | 0, 0 => q * w (i1, 0, 0)
        | 1, 1 => q * w (i1, 1, 1)
        | 0, 1 => w (i1, 1, 0)
        | 1, 0 => w (i1, 0, 1) + (q - q⁻¹) * w (i1, 1, 0) := by
    intro w i1 i2 i3
    fin_cases i2 <;> fin_cases i3 <;> (simp [actR, uqSl2R, Fin.sum_univ_two]; try ring)
  intro v; funext ⟨i1, i2, i3⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;>
    (simp only [hL, hR]; try field_simp [hq]; try ring)

private lemma uqSl2R_unbraided_fail {k : Type} [Field k] (q : k) (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) :
    ¬ IsBraidedYBE (sumUnbraidedR (uqSl2R q) (uqSl2R q)) := by
  intro h
  let v : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2) → k :=
    fun t => if t = (.inl 0, .inl 0, .inr 0) then 1 else 0
  have heq := congrFun (h v) (.inl 0, .inl 0, .inr 0)
  have hL : actL (sumUnbraidedR (uqSl2R q) (uqSl2R q))
      (actR (sumUnbraidedR (uqSl2R q) (uqSl2R q))
        (actL (sumUnbraidedR (uqSl2R q) (uqSl2R q)) v)) (.inl 0, .inl 0, .inr 0) = q ^ 2 := by
    simp [actL, actR, sumUnbraidedR, uqSl2R, v, Fintype.sum_sum_type, Fin.sum_univ_two]; ring
  have hR : actR (sumUnbraidedR (uqSl2R q) (uqSl2R q))
      (actL (sumUnbraidedR (uqSl2R q) (uqSl2R q))
        (actR (sumUnbraidedR (uqSl2R q) (uqSl2R q)) v)) (.inl 0, .inl 0, .inr 0) = q := by
    simp [actL, actR, sumUnbraidedR, uqSl2R, v, Fintype.sum_sum_type, Fin.sum_univ_two]
  rw [hL, hR] at heq
  have hq1 : q = 1 := by
    have : q * (q - 1) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp this with h0 | h1
    · exact absurd h0 hq
    · exact sub_eq_zero.mp h1
  exact hq2 (by rw [hq1]; norm_num)

end OMAMo408837Proof

theorem OMA.solution : type_of% @OMA.S_mo_408837.main :=
  ⟨fun k _ _ =>
    ⟨OMAMo408837Proof.rep4_isRep k,
     OMAMo408837Proof.rep4_irrep k,
     OMAMo408837Proof.rep9_irrep k,
     OMAMo408837Proof.rep3L_irrep k,
     OMAMo408837Proof.rep3R_irrep k,
     OMAMo408837Proof.rep1_irrep k,
     OMAMo408837Proof.rep44_decomp k,
     OMAMo408837Proof.repAd_decomp k⟩,
   fun k _ α β _ _ _ _ R₁ R₂ =>
    ⟨fun h1 h2 => ⟨OMAMo408837Proof.tensorR_braided R₁ R₂ h1 h2, OMAMo408837Proof.sumBraidedR_braided R₁ R₂ h1 h2⟩,
     fun h1 h2 => ⟨OMAMo408837Proof.tensorR_unbraided R₁ R₂ h1 h2, OMAMo408837Proof.sumUnbraidedR_unbraided R₁ R₂ h1 h2⟩⟩,
   fun k _ q hq =>
    ⟨OMAMo408837Proof.uqSl2R_braided q hq,
     OMAMo408837Proof.tensorR_braided _ _ (OMAMo408837Proof.uqSl2R_braided q hq) (OMAMo408837Proof.uqSl2R_braided q hq),
     OMAMo408837Proof.sumBraidedR_braided _ _ (OMAMo408837Proof.uqSl2R_braided q hq) (OMAMo408837Proof.uqSl2R_braided q hq),
     OMAMo408837Proof.uqSl2R_unbraided_fail q hq⟩⟩
