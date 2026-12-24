import OMAReductions.R_mo_362233_R1_H2_R1_H3_R1_H2_R1
import Mathlib
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff
abbrev CS (X : Type) [TopologicalSpace X] (n : ℕ) := {s : Simplex X n // Continuous s}
abbrev Ch (X : Type) [TopologicalSpace X] (n : ℕ) := CS X n →₀ ℚ
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
def sx (s : CS X n) : Ch X n := Finsupp.single s 1
def face (s : CS X (n+1)) (i : Fin (n+2)) : CS X n :=
  ⟨s.1 ∘ stdSimplex.map i.succAbove, s.2.comp (stdSimplex.continuous_map _)⟩
def bd : Ch X (n+1) →ₗ[ℚ] Ch X n :=
  Finsupp.linearCombination ℚ fun s ↦
    ∑ i : Fin (n+2), (-1 : ℚ) ^ i.val • sx (face s i)
def ev (c : Cochain X n) : Ch X n →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ fun s ↦ c s.1
def push (g : C(X,Y)) : Ch X n →ₗ[ℚ] Ch Y n :=
  Finsupp.linearCombination ℚ fun s ↦ sx ⟨g ∘ s.1, g.continuous.comp s.2⟩
def pre (g : C(X,Y)) (c : Cochain Y n) : Cochain X n := fun s ↦ c (g ∘ s)
def ExactC (c : Cochain X (n+1)) : Prop :=
  ∃ b : Cochain X n, ∀ s, Continuous s → c s = delta b s
lemma sx_ext {V : Type*} [AddCommGroup V] [Module ℚ V] {f g : Ch X n →ₗ[ℚ] V}
    (h : ∀ s, f (sx s) = g (sx s)) : f = g := by
  refine Finsupp.lhom_ext fun s a ↦ ?_
  have e : Finsupp.single s a = a • sx s := by simp [sx]
  rw [e, map_smul, map_smul, h]
@[simp] lemma bd_sx (s : CS X (n+1)) :
    bd (sx s) = ∑ i : Fin (n+2), (-1 : ℚ) ^ i.val • sx (face s i) := by
  unfold bd
  rw [show sx s = Finsupp.single s 1 from rfl, Finsupp.linearCombination_single, one_smul]
@[simp] lemma ev_sx (c : Cochain X n) (s : CS X n) : ev c (sx s) = c s.1 := by
  simp [ev, sx]
@[simp] lemma push_sx (g : C(X,Y)) (s : CS X n) :
    push g (sx s) = sx ⟨g ∘ s.1, g.continuous.comp s.2⟩ := by
  simp [push, sx]
lemma bd_push (g : C(X,Y)) (z : Ch X (n+1)) : bd (push g z) = push g (bd z) := by
  suffices bd ∘ₗ push g = push g ∘ₗ (bd : Ch X (n+1) →ₗ[ℚ] Ch X n) from
    LinearMap.congr_fun this z
  apply sx_ext
  intro s
  simp only [LinearMap.comp_apply, bd_sx, push_sx, map_sum, map_smul]
  rfl
lemma ev_push (g : C(X,Y)) (c : Cochain Y n) (z : Ch X n) :
    ev c (push g z) = ev (pre g c) z := by
  suffices ev c ∘ₗ push g = ev (pre g c) from LinearMap.congr_fun this z
  apply sx_ext
  intro s
  rw [LinearMap.comp_apply, push_sx, ev_sx, ev_sx]
  rfl
lemma ev_bd (b : Cochain X n) (z : Ch X (n+1)) : ev b (bd z) = ev (delta b) z := by
  suffices ev b ∘ₗ bd = ev (delta b) from LinearMap.congr_fun this z
  apply sx_ext
  intro s
  simp [Rat.smul_def, delta, face]
lemma ev_onto (f : Ch X n →ₗ[ℚ] ℝ) : ∃ c, ev c = f := by
  classical
  refine ⟨fun s ↦ if hs : Continuous s then f (sx ⟨s, hs⟩) else 0, sx_ext fun s ↦ ?_⟩
  rw [ev_sx, dif_pos s.2]
lemma exact_iff (c : Cochain X (n+1)) :
    ExactC c ↔ ∀ z, bd z = 0 → ev c z = 0 := by
  constructor
  · rintro ⟨b, hb⟩ z hz
    have e : ev c = ev (delta b) := sx_ext fun s ↦ by rw [ev_sx, ev_sx, hb _ s.2]
    rw [e, ← ev_bd, hz, map_zero]
  · intro h
    let g := bd (X := X) (n := n)
    obtain ⟨s, hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
    obtain ⟨t, ht⟩ := (ev c ∘ₗ s).exists_extend
    obtain ⟨b, hb⟩ := ev_onto t
    refine ⟨b, fun σ hσ ↦ ?_⟩
    let z := sx (n := n+1) (X := X) ⟨σ,hσ⟩
    have h₁ : t (g z) = ev c (s (g.rangeRestrict z)) :=
      LinearMap.congr_fun ht (g.rangeRestrict z)
    have h₂ : g (s (g.rangeRestrict z)) = g z :=
      congrArg Subtype.val (LinearMap.congr_fun hs (g.rangeRestrict z))
    have h₃ := h (s (g.rangeRestrict z) - z) (by rw [map_sub]; exact sub_eq_zero.mpr h₂)
    rw [map_sub, sub_eq_zero] at h₃
    have h₄ : ev c z = ev b (bd z) := h₃.symm.trans (h₁.symm.trans (by rw [hb]))
    rw [ev_bd] at h₄
    unfold z at h₄
    rwa [ev_sx, ev_sx] at h₄
lemma cocycle_iff (c : Cochain X n) :
    Cocycle c ↔ ∀ z, ev c (bd z) = 0 := by
  constructor
  · intro h z
    have e : ev (delta c) = 0 := sx_ext fun s ↦ by
      rw [ev_sx]; exact h _ s.2
    rw [ev_bd, e]; rfl
  · intro h s hs
    have hn := h (sx ⟨s,hs⟩)
    rwa [ev_bd, ev_sx] at hn
lemma cocycle_pre (g : C(X,Y)) (c : Cochain Y n) (hc : Cocycle c) :
    Cocycle (pre g c) := by
  rw [cocycle_iff] at hc ⊢
  intro z
  rw [← ev_push, ← bd_push, hc]
lemma sep {V : Type*} [AddCommGroup V] [Module ℚ V] (p : Submodule ℚ V) {v : V}
    (hv : v ∉ p) : ∃ f : V →ₗ[ℚ] ℝ, f v ≠ 0 ∧ ∀ w ∈ p, f w = 0 := by
  obtain ⟨a, ha, hb⟩ := Submodule.exists_le_ker_of_notMem hv
  let f : V →ₗ[ℚ] ℝ := (Algebra.linearMap ℚ ℝ) ∘ₗ a
  refine ⟨f, ?_, fun w hw ↦ ?_⟩
  · change (a v : ℝ) ≠ 0
    exact_mod_cast ha
  · have h : a w = 0 := hb hw
    simp [f, h]
theorem span_detection (T : Set (Ch X n)) (v : Ch X n) :
    v ∈ LinearMap.range bd ⊔ Submodule.span ℚ T ↔
      ∀ c, Cocycle c → (∀ z ∈ T, ev c z = 0) → ev c v = 0 := by
  constructor
  · intro hv c hc h
    have le : LinearMap.range bd ⊔ Submodule.span ℚ T ≤ (ev c).ker :=
      sup_le (by rintro _ ⟨w, rfl⟩; exact (cocycle_iff c).1 hc w)
        (Submodule.span_le.2 fun z hz ↦ h z hz)
    exact le hv
  · intro h
    by_contra hv
    obtain ⟨f, hf, hp⟩ := sep _ hv
    obtain ⟨c, rfl⟩ := ev_onto f
    exact hf (h c ((cocycle_iff c).2 fun z ↦ hp _ (Submodule.mem_sup_left ⟨z,rfl⟩))
      fun z hz ↦ hp _ (Submodule.mem_sup_right (Submodule.subset_span hz)))
theorem bd_detection (v : Ch X n) :
    (∃ w, bd w = v) ↔ ∀ c, Cocycle c → ev c v = 0 := by
  have h := span_detection ∅ v
  simpa [LinearMap.mem_range] using h
lemma clear_rat {V : Type*} [AddCommGroup V] [Module ℚ V] {T : Set V} {v : V}
    (h : v ∈ Submodule.span ℚ T) : ∃ m : ℕ, 0 < m ∧ m • v ∈ AddSubgroup.closure T := by
  induction h using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_pos, by simpa using AddSubgroup.subset_closure hx⟩
  | zero => exact ⟨1, one_pos, by simp⟩
  | add x y _ _ h₁ h₂ =>
    obtain ⟨a, ha, hx⟩ := h₁
    obtain ⟨b, hb, hy⟩ := h₂
    refine ⟨a*b, Nat.mul_pos ha hb, ?_⟩
    rw [smul_add, mul_comm, mul_smul, mul_comm b a, mul_smul]
    exact add_mem ((AddSubgroup.closure T).nsmul_mem hx b)
      ((AddSubgroup.closure T).nsmul_mem hy a)
  | smul q x _ h =>
    obtain ⟨a, ha, hx⟩ := h
    refine ⟨a*q.den, Nat.mul_pos ha q.den_pos, ?_⟩
    have e : q.den • (q • x) = q.num • x := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
    rw [mul_smul, e, smul_comm]
    exact (AddSubgroup.closure T).zsmul_mem hx _
theorem integer_detection (T : Set (Ch X n)) (v : Ch X n)
    (h : ∀ c, Cocycle c → (∀ z ∈ T, ev c z = 0) → ev c v = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ w, m • v - bd w ∈ AddSubgroup.closure T := by
  obtain ⟨_, ⟨u, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 ((span_detection T v).2 h)
  obtain ⟨m, hm, he⟩ := clear_rat hz
  exact ⟨m, hm, m • u, by rwa [smul_add, map_nsmul, add_sub_cancel_left]⟩
end MO362233Gauss
end
namespace MO362233Top
open OMA.S_mo_362233
variable {X : Type}
noncomputable def pl {m n : ℕ} (s : Simplex X n) (f : Fin (m + 1) → Fin (n + 1)) : Simplex X m :=
  s ∘ stdSimplex.map f
lemma pl_pl {l m n : ℕ} (s : Simplex X n) (f : Fin (m + 1) → Fin (n + 1))
    (e : Fin (l + 1) → Fin (m + 1)) : pl (pl s f) e = pl s (f ∘ e) := by
  funext x
  simp only [pl, Function.comp_apply]
  rw [← stdSimplex.map_comp_apply]
def fr (p q : ℕ) (i : Fin (p + 1)) : Fin (p + q + 1) := ⟨i, by omega⟩
def bk (p q : ℕ) (i : Fin (q + 1)) : Fin (p + q + 1) := ⟨p + i, by omega⟩
noncomputable def cup {p q : ℕ} (u : Cochain X p) (v : Cochain X q) : Cochain X (p + q) :=
  fun s => u (pl s (fr p q)) * v (pl s (bk p q))
lemma sum_split (p q : ℕ) (F : ℕ → ℝ) :
    ∑ i : Fin (p + q + 1 + 1), F i = ∑ i : Fin (p + 1), F i + ∑ j : Fin (q + 1), F (p + 1 + j) := by
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range,
    Fin.sum_univ_eq_sum_range (fun j => F (p + 1 + j)), ← Finset.sum_range_add]
  congr 2; omega
theorem delta_cup {p q : ℕ} (u : Cochain X p) (v : Cochain X q) (s : Simplex X (p + q + 1)) :
    delta (cup u v) s =
      delta u (pl s fun i : Fin (p + 1 + 1) => ⟨i, by omega⟩) *
          v (pl s fun i : Fin (q + 1) => ⟨p + 1 + i, by omega⟩) +
        (-1) ^ p * (u (pl s fun i : Fin (p + 1) => ⟨i, by omega⟩) *
          delta v (pl s fun i : Fin (q + 1 + 1) => ⟨p + i, by omega⟩)) := by
  have key : ∀ i : Fin (p + q + 1 + 1), (-1 : ℝ) ^ i.val * cup u v (s ∘ stdSimplex.map i.succAbove)
      = if i.val < p + 1 then (-1) ^ i.val *
          (u (pl s fun j : Fin (p + 1) => i.succAbove (fr p q j)) *
            v (pl s fun j : Fin (q + 1) => ⟨p + 1 + j, by omega⟩))
        else (-1) ^ i.val * (u (pl s fun j : Fin (p + 1) => ⟨j, by omega⟩) *
            v (pl s fun j : Fin (q + 1) => i.succAbove (bk p q j))) := by
    intro i
    change _ * (u (pl (pl s i.succAbove) _) * v (pl (pl s i.succAbove) _)) = _
    rw [pl_pl, pl_pl]
    split_ifs with h
    · congr 4
      funext j
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, bk, Fin.lt_def, Fin.val_castSucc]
      split_ifs with h1
      · omega
      · simp only [Fin.val_succ]; omega
    · congr 4
      funext j
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, fr, Fin.lt_def, Fin.val_castSucc]
      split_ifs with h1
      · rfl
      · omega
  let T : ℕ → ℝ := fun i => if h : i < p + q + 1 + 1 then
    (-1 : ℝ) ^ i * cup u v (s ∘ stdSimplex.map (Fin.succAbove ⟨i, h⟩)) else 0
  have e1 : delta (cup u v) s = ∑ i : Fin (p + q + 1 + 1), T i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [T, dif_pos i.2]
  have e2 : delta u (pl s fun i : Fin (p + 1 + 1) => ⟨i, by omega⟩) = ∑ i : Fin (p + 1),
      (-1 : ℝ) ^ i.val * u (pl s fun j : Fin (p + 1) =>
        Fin.succAbove (⟨i, by omega⟩ : Fin (p + q + 1 + 1)) (fr p q j)) +
      (-1) ^ (p + 1) * u (pl s fun j : Fin (p + 1) => ⟨j, by omega⟩) := by
    rw [delta, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      change _ * u (pl (pl s _) _) = _
      rw [pl_pl]
      refine congrArg (fun f => _ * u (pl s f)) (funext fun j => Fin.ext ?_)
      simp only [Function.comp_apply, Fin.succAbove, fr, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp
    · change _ * u (pl (pl s _) _) = _
      rw [pl_pl]
      refine congrArg (fun f => _ * u (pl s f)) (funext fun j => Fin.ext ?_)
      simp
  have e3 : delta v (pl s fun i : Fin (q + 1 + 1) => ⟨p + i, by omega⟩) =
      v (pl s fun j : Fin (q + 1) => ⟨p + 1 + j, by omega⟩) + ∑ i : Fin (q + 1),
      (-1 : ℝ) ^ (i.val + 1) * v (pl s fun j : Fin (q + 1) =>
        Fin.succAbove (⟨p + 1 + i, by omega⟩ : Fin (p + q + 1 + 1)) (bk p q j)) := by
    rw [delta, Fin.sum_univ_succ]
    congr 1
    · change _ * v (pl (pl s _) _) = _
      rw [pl_pl]
      simp only [Fin.val_zero, pow_zero, one_mul]
      congr 2
      funext j
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove_zero, Fin.val_succ]
      omega
    · refine Finset.sum_congr rfl fun i _ => ?_
      change _ * v (pl (pl s _) _) = _
      rw [pl_pl]
      congr 3
      funext j
      apply Fin.ext
      simp only [Function.comp_apply, Fin.succAbove, bk, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> simp <;> omega
  rw [e1, sum_split, e2, e3, add_mul, mul_add, mul_add, Finset.sum_mul, Finset.mul_sum,
    Finset.mul_sum]
  have h1 : ∑ i : Fin (p + 1), T i = ∑ i : Fin (p + 1), (-1 : ℝ) ^ i.val *
      u (pl s fun j : Fin (p + 1) =>
        Fin.succAbove (⟨i, by omega⟩ : Fin (p + q + 1 + 1)) (fr p q j)) *
      v (pl s fun j : Fin (q + 1) => ⟨p + 1 + j, by omega⟩) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.val < p + q + 1 + 1 := by omega
    simp only [T, dif_pos hi]
    rw [key ⟨i, hi⟩, if_pos i.2, mul_assoc]
  have h2 : ∑ i : Fin (q + 1), T (p + 1 + i) = ∑ i : Fin (q + 1), (-1 : ℝ) ^ p *
      (u (pl s fun j : Fin (p + 1) => ⟨j, by omega⟩) * ((-1 : ℝ) ^ (i.val + 1) *
        v (pl s fun j : Fin (q + 1) =>
          Fin.succAbove (⟨p + 1 + i, by omega⟩ : Fin (p + q + 1 + 1)) (bk p q j)))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : p + 1 + i.val < p + q + 1 + 1 := by omega
    simp only [T, dif_pos hi]
    rw [key ⟨p + 1 + i, hi⟩, if_neg (by simp only; omega)]
    ring
  rw [h1, h2]
  ring
theorem signatureZero_iff [TopologicalSpace X] {a : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (q : {u : Cochain X (2 * (a + 1)) // Cocycle u} → V)
    (hq : Function.Surjective q) (hB : ∀ u v, CupVanishes a u.1 v.1 ↔ B (q u) (q v) = 0) :
    SignatureZero X a ↔ ∃ L : Submodule ℝ V, ∀ x, x ∈ L ↔ ∀ y ∈ L, B x y = 0 := by
  constructor
  · rintro ⟨L, hL⟩
    have hc : ∀ u ∈ L, Cocycle u := fun u hu => ((hL u).mp hu).1
    have key : ∀ x, (∃ u, ∃ h : u ∈ L, q ⟨u, hc u h⟩ = x) ↔
        ∀ u, ∀ h : u ∈ L, B x (q ⟨u, hc u h⟩) = 0 := by
      intro x
      constructor
      · rintro ⟨u, hu, rfl⟩ v hv
        exact (hB _ _).mp (((hL u).mp hu).2 v hv)
      · intro h
        obtain ⟨u, rfl⟩ := hq x
        exact ⟨u.1, (hL u.1).mpr ⟨u.2, fun v hv => (hB u ⟨v, hc v hv⟩).mpr (h v hv)⟩, rfl⟩
    let S : Submodule ℝ V :=
      { carrier := {x | ∀ u, ∀ h : u ∈ L, B x (q ⟨u, hc u h⟩) = 0}
        add_mem' := fun {x y} hx hy u hu => by
          rw [map_add, LinearMap.add_apply, hx u hu, hy u hu, add_zero]
        zero_mem' := fun u hu => by rw [map_zero, LinearMap.zero_apply]
        smul_mem' := fun c x hx u hu => by
          rw [map_smul, LinearMap.smul_apply, hx u hu, smul_zero] }
    refine ⟨S, fun x => ⟨fun hx y hy => ?_, fun hx u hu => ?_⟩⟩
    · obtain ⟨u, hu, rfl⟩ := (key y).mpr hy
      exact hx u hu
    · exact hx _ ((key _).mp ⟨u, hu, rfl⟩)
  · rintro ⟨L, hL⟩
    refine ⟨{u | ∃ h : Cocycle u, q ⟨u, h⟩ ∈ L}, fun u => ⟨?_, ?_⟩⟩
    · rintro ⟨h, hu⟩
      exact ⟨h, fun v ⟨h', hv⟩ => (hB ⟨u, h⟩ ⟨v, h'⟩).mpr ((hL _).mp hu _ hv)⟩
    · rintro ⟨h, hu⟩
      refine ⟨h, (hL _).mpr fun y hy => ?_⟩
      obtain ⟨v, rfl⟩ := hq y
      exact (hB ⟨u, h⟩ v).mp (hu v.1 ⟨v.2, hy⟩)
section CupOne
noncomputable def ps {m n : ℕ} (s : Simplex X n) (f : ℕ → ℕ) : Simplex X m :=
  pl s fun i => ⟨min (f i) n, by omega⟩
def skip (j i : ℕ) : ℕ := if i < j then i else i + 1
lemma ps_congr {m n : ℕ} (s : Simplex X n) {f f' : ℕ → ℕ} (h : ∀ t ≤ m, f t = f' t) :
    (ps s f : Simplex X m) = ps s f' := by
  refine congrArg (pl s) (funext fun i => Fin.ext ?_)
  simp only [h i (by omega)]
lemma succAbove_val {n : ℕ} (j : Fin (n + 1)) (i : Fin n) : (j.succAbove i).val = skip j i := by
  simp only [Fin.succAbove, skip, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp
lemma ps_face {m n : ℕ} (s : Simplex X (n + 1)) (j : Fin (n + 1 + 1)) {f : ℕ → ℕ}
    (hf : ∀ t ≤ m, f t ≤ n) :
    (ps (s ∘ stdSimplex.map j.succAbove) f : Simplex X m) = ps s fun t => skip j (f t) := by
  change pl (pl s _) _ = pl s _
  rw [pl_pl]
  refine congrArg (pl s) (funext fun i => Fin.ext ?_)
  have h := hf i (by omega)
  simp only [Function.comp_apply, succAbove_val, min_eq_left h]
  rw [min_eq_left]
  unfold skip; split_ifs <;> omega
lemma delta_ps {p n : ℕ} (u : Cochain X p) (s : Simplex X n) (f : ℕ → ℕ) :
    delta u (ps s f) = ∑ t ∈ Finset.range (p + 1 + 1),
      (-1 : ℝ) ^ t * u (ps s fun i => f (skip t i)) := by
  rw [← Fin.sum_univ_eq_sum_range (fun t => (-1 : ℝ) ^ t * u (ps s fun i => f (skip t i)))]
  refine Finset.sum_congr rfl fun t _ => ?_
  change _ * u (pl (pl s _) _) = _
  rw [pl_pl]
  refine congrArg (fun g => _ * u (pl s g)) (funext fun i => Fin.ext ?_)
  simp only [Function.comp_apply, succAbove_val]
lemma continuous_ps [TopologicalSpace X] {m n : ℕ} {s : Simplex X n} (hs : Continuous s)
    (f : ℕ → ℕ) : Continuous (ps s f : Simplex X m) :=
  hs.comp (stdSimplex.continuous_map _)
noncomputable def cup1 {p q : ℕ} (n : ℕ) (u : Cochain X p) (v : Cochain X q) : Cochain X n :=
  fun s => ∑ i ∈ Finset.range p, (-1 : ℝ) ^ i *
    (u (ps s fun t => if t ≤ i then t else t + q - 1) * v (ps s fun t => i + t))
theorem delta_cup1 {p q n : ℕ} (hn : n + 1 = p + q) (hq : Even q)
    (hq0 : 0 < q) {u : Cochain X p} {v : Cochain X q}
    {s : Simplex X (n + 1)} (hu : ∀ f, delta u (ps s f) = 0) (hv : ∀ f, delta v (ps s f) = 0) :
    delta (cup1 n u v) s = v (ps s fun t => t) * u (ps s fun t => q + t) -
      u (ps s fun t => t) * v (ps s fun t => p + t) := by
  let V : ℕ → ℝ := fun i => v (ps s fun t => i + t)
  let W : ℕ → ℝ := fun i => u (ps s fun t => if t ≤ i then t else t + q)
  let W' : ℕ → ℝ := fun i => u (ps s fun t => if t < i then t else t + q)
  let α : ℕ → ℕ → ℕ := fun i t => if t ≤ i then t else t + q - 1
  let A : ℕ → ℕ → ℝ := fun i t => u (ps s fun x => α i (skip t x))
  let Pi : ℕ → ℝ := fun i => ∑ t ∈ Finset.range i, (-1 : ℝ) ^ t * A i t
  let Qi : ℕ → ℝ := fun i => ∑ t ∈ Finset.range (p - i), (-1 : ℝ) ^ (i + 1 + 1 + t) * A i (i + 1 + 1 + t)
  have hAi : ∀ i, A i i = W' i := fun i => by
    refine congrArg u (ps_congr s fun x _ => ?_)
    simp only [α, skip]; split_ifs <;> omega
  have hAi1 : ∀ i, A i (i + 1) = W i := fun i => by
    refine congrArg u (ps_congr s fun x _ => ?_)
    simp only [α, skip]; split_ifs <;> omega
  have hW : ∀ i, W' (i + 1) = W i := fun i => by
    refine congrArg u (ps_congr s fun x _ => ?_)
    split_ifs <;> omega
  have hcu : ∀ i, i ≤ p → Pi i + (-1) ^ i * W' i + (-1) ^ (i + 1) * W i + Qi i = 0 := by
    intro i hi
    have h1 := hu (α i)
    rw [delta_ps, show p + 1 + 1 = i + 1 + 1 + (p - i) by omega, Finset.sum_range_add,
      Finset.sum_range_succ, Finset.sum_range_succ] at h1
    rw [← hAi, ← hAi1]
    exact h1
  have hcv : ∀ i, ∑ t ∈ Finset.range q, (-1 : ℝ) ^ (t + 1) * v (ps s fun x => i + skip (t + 1) x)
      = V i - V (i + 1) := by
    intro i
    have h1 := hv (fun t => i + t)
    rw [delta_ps, Finset.sum_range_succ, Finset.sum_range_succ'] at h1
    have h2 : v (ps s fun x => i + skip 0 x) = V (i + 1) := by
      refine congrArg v (ps_congr s fun x _ => ?_)
      simp only [skip]; split_ifs <;> omega
    have h3 : v (ps s fun x => i + skip (q + 1) x) = V i := by
      refine congrArg v (ps_congr s fun x hx => ?_)
      simp only [skip]; split_ifs <;> omega
    rw [h2, h3, pow_succ, hq.neg_one_pow] at h1
    linarith
  have hS : ∀ i, i < p → ∑ j ∈ Finset.range (n + 1 + 1), (-1 : ℝ) ^ j *
      (u (ps s fun t => skip j (α i t)) * v (ps s fun t => skip j (i + t))) =
      Pi (i + 1) * V (i + 1) + W i * ((-1) ^ i * (V i - V (i + 1))) - Qi i * V i := by
    intro i hi
    rw [show n + 1 + 1 = i + 1 + q + (p - i) by omega, Finset.sum_range_add, Finset.sum_range_add,
      ← hcv, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have h1 : u (ps s fun t => skip j (α i t)) = A (i + 1) j := by
          refine congrArg u (ps_congr s fun x _ => ?_)
          simp only [α, skip]; split_ifs <;> omega
        have h2 : v (ps s fun t => skip j (i + t)) = V (i + 1) := by
          refine congrArg v (ps_congr s fun x _ => ?_)
          simp only [skip]; split_ifs <;> omega
        rw [h1, h2]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have h1 : u (ps s fun t => skip (i + 1 + j) (α i t)) = W i := by
          refine congrArg u (ps_congr s fun x _ => ?_)
          simp only [α, skip]; split_ifs <;> omega
        have h2 : v (ps s fun t => skip (i + 1 + j) (i + t)) =
            v (ps s fun x => i + skip (j + 1) x) := by
          refine congrArg v (ps_congr s fun x _ => ?_)
          simp only [skip]; split_ifs <;> omega
        rw [h1, h2]; ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have h1 : u (ps s fun t => skip (i + 1 + q + j) (α i t)) = A i (i + 1 + 1 + j) := by
        refine congrArg u (ps_congr s fun x _ => ?_)
        simp only [α, skip]; split_ifs <;> omega
      have h2 : v (ps s fun t => skip (i + 1 + q + j) (i + t)) = V i := by
        refine congrArg v (ps_congr s fun x hx => ?_)
        simp only [skip]; split_ifs <;> omega
      have h3 : (-1 : ℝ) ^ (i + 1 + q + j) = -(-1) ^ (i + 1 + 1 + j) := by
        rw [show i + 1 + q + j = i + 1 + j + q by ring, pow_add _ _ q, hq.neg_one_pow]; ring
      rw [h1, h2, h3]; ring
  have hD : delta (cup1 n u v) s = ∑ i ∈ Finset.range p, (-1 : ℝ) ^ i *
      (Pi (i + 1) * V (i + 1) + W i * ((-1) ^ i * (V i - V (i + 1))) - Qi i * V i) := by
    have h1 : delta (cup1 n u v) s = ∑ j ∈ Finset.range (n + 1 + 1), ∑ i ∈ Finset.range p,
        (-1 : ℝ) ^ i * ((-1 : ℝ) ^ j *
          (u (ps s fun t => skip j (α i t)) * v (ps s fun t => skip j (i + t)))) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ Finset.range p, (-1 : ℝ) ^ i * ((-1 : ℝ) ^ j *
          (u (ps s fun t => skip j (α i t)) * v (ps s fun t => skip j (i + t)))))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cup1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [ps_face s j (f := fun t => if t ≤ i then t else t + q - 1)
        (fun t ht => by split_ifs <;> omega), ps_face s j (f := fun t => i + t) (fun t ht => by omega)]
      ring
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.mul_sum, hS i (Finset.mem_range.mp hi)]
  let G : ℕ → ℝ := fun i => W' i * V i + (-1) ^ i * Pi i * V i
  have hG : ∀ m, m ≤ p → ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i *
      (Pi (i + 1) * V (i + 1) + W i * ((-1) ^ i * (V i - V (i + 1))) - Qi i * V i) = G 0 - G m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ih (by omega)]
      have h1 := hcu m (by omega)
      have h2 : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
      simp only [G, hW]
      rw [pow_succ] at h1 ⊢
      linear_combination (-(-1 : ℝ) ^ m * V m) * h1 + (W m * (V m - V (m + 1)) + W' m * V m - W m * V m) * h2
  rw [hD, hG p le_rfl]
  have h1 := hcu p le_rfl
  have h2 : Qi p = 0 := by simp [Qi]
  have h3 : ((-1 : ℝ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
  have h4 : W p = u (ps s fun t => t) := congrArg u (ps_congr s fun x hx => by rw [if_pos hx])
  have h5 : W' 0 = u (ps s fun t => q + t) := congrArg u (ps_congr s fun x hx => by simp; ring)
  have h6 : V 0 = v (ps s fun t => t) := congrArg v (ps_congr s fun x hx => by simp)
  have h7 : G p = W p * V p := by
    simp only [G]
    rw [h2, pow_succ] at h1
    linear_combination ((-1 : ℝ) ^ p * V p) * h1 + (-W' p * V p + W p * V p) * h3
  rw [h7, h4]
  simp only [G]
  rw [h5, h6]
  simp only [Pi, Finset.range_zero, Finset.sum_empty]
  ring
end CupOne
end MO362233Top
namespace MO362233Small
open OMA.S_mo_362233
abbrev D (n : ℕ) := stdSimplex ℝ (Fin n)
abbrev Ch (n p : ℕ) := (Fin p → D n) →₀ ℝ
variable {n p m : ℕ}
noncomputable def aff (v : Fin p → D n) (w : D p) : D n :=
  ⟨∑ i, w.1 i • (v i).1, (convex_stdSimplex ℝ (Fin n)).sum_mem (fun i _ => w.2.1 i) w.2.2
    fun i _ => (v i).2⟩
lemma aff_aff (w : Fin p → D n) (v : Fin m → D p) (x : D m) :
    aff (fun i => aff w (v i)) x = aff w (aff v x) := by
  apply Subtype.ext
  simp only [aff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, Finset.sum_smul,
    smul_smul]
  exact Finset.sum_comm
lemma continuous_aff (v : Fin p → D n) : Continuous (aff v) := by
  refine Continuous.subtype_mk (continuous_finsetSum _ fun i _ => ?_) _
  exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
noncomputable def ctr (p : ℕ) : D (p + 1) :=
  ⟨fun _ => 1 / (p + 1), fun _ => by positivity, by simp; field_simp⟩
noncomputable def vtx (i : Fin p) : D p := ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩
lemma aff_vtx (v : Fin p → D n) (i : Fin p) : aff v (vtx i) = v i := by
  apply Subtype.ext
  simp [aff, vtx, Pi.single_apply]
lemma aff_id (x : D p) : aff vtx x = x := by
  apply Subtype.ext
  funext j
  simp [aff, vtx, Pi.single_apply]
noncomputable def bd : Ch n (p + 1) →ₗ[ℝ] Ch n p :=
  Finsupp.linearCombination ℝ fun v => ∑ i : Fin (p + 1),
    (-1 : ℝ) ^ (i : ℕ) • Finsupp.single (v ∘ i.succAbove) 1
noncomputable def cone (b : D n) : Ch n p →ₗ[ℝ] Ch n (p + 1) :=
  Finsupp.linearCombination ℝ fun v => Finsupp.single (Fin.cons b v : Fin (p + 1) → D n) 1
lemma ch_ext {M : Type*} [AddCommMonoid M] [Module ℝ M] {f g : Ch n p →ₗ[ℝ] M}
    (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) (c : Ch n p) : f c = g c :=
  LinearMap.congr_fun (Finsupp.lhom_ext' fun v => LinearMap.ext_ring (h v)) c
lemma bd_single (v : Fin (p + 1) → D n) : bd (Finsupp.single v 1) = ∑ i : Fin (p + 1),
    (-1 : ℝ) ^ (i : ℕ) • Finsupp.single (v ∘ i.succAbove) 1 := by simp [bd]
lemma cone_single (b : D n) (v : Fin p → D n) :
    cone b (Finsupp.single v 1) = Finsupp.single (Fin.cons b v : Fin (p + 1) → D n) 1 := by
  simp [cone]
lemma bd_cone0 (b : D n) (c : Ch n 0) : bd (cone b c) = c := by
  refine ch_ext (f := bd ∘ₗ cone b) (g := LinearMap.id) (fun v => ?_) c
  simp only [LinearMap.comp_apply, cone_single, bd_single, LinearMap.id_apply]
  simp
lemma bd_cone (b : D n) (c : Ch n (p + 1)) : bd (cone b c) = c - cone b (bd c) := by
  refine ch_ext (f := bd ∘ₗ cone b) (g := LinearMap.id - cone b ∘ₗ bd) (fun v => ?_) c
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, cone_single, bd_single, LinearMap.id_apply,
    map_sum, map_smul]
  rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul]
    congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have : (Fin.cons b v : Fin (p + 1 + 1) → D n) ∘ i.succ.succAbove =
        Fin.cons b (v ∘ i.succAbove) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j <;> simp
    rw [this, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
lemma bd_bd : ∀ {p : ℕ} (c : Ch n (p + 1 + 1)), bd (bd c) = 0 := by
  intro p
  induction p with
  | zero =>
    refine ch_ext (f := bd ∘ₗ bd) (g := 0) fun v => ?_
    have : Finsupp.single v (1 : ℝ) = cone (v 0) (Finsupp.single (Fin.tail v) 1) := by
      rw [cone_single, Fin.cons_self_tail]
    rw [LinearMap.comp_apply, this, bd_cone, map_sub, bd_cone0, sub_self, LinearMap.zero_apply]
  | succ p ih =>
    refine ch_ext (f := bd ∘ₗ bd) (g := 0) fun v => ?_
    have : Finsupp.single v (1 : ℝ) = cone (v 0) (Finsupp.single (Fin.tail v) 1) := by
      rw [cone_single, Fin.cons_self_tail]
    rw [LinearMap.comp_apply, this, bd_cone, map_sub, bd_cone, ih, map_zero, sub_zero, sub_self,
      LinearMap.zero_apply]
noncomputable def bar (v : Fin (p + 1) → D n) : D n := aff v (ctr p)
noncomputable def sd : ∀ p, Ch n p →ₗ[ℝ] Ch n p
  | 0 => LinearMap.id
  | p + 1 => Finsupp.linearCombination ℝ fun v => cone (bar v) (sd p (bd (Finsupp.single v 1)))
noncomputable def T : ∀ p, Ch n p →ₗ[ℝ] Ch n (p + 1)
  | 0 => 0
  | p + 1 => Finsupp.linearCombination ℝ fun v => cone (bar v)
      (Finsupp.single v 1 - sd (p + 1) (Finsupp.single v 1) - T p (bd (Finsupp.single v 1)))
lemma sd_single (v : Fin (p + 1) → D n) : sd (p + 1) (Finsupp.single v 1) =
    cone (bar v) (sd p (bd (Finsupp.single v 1))) := by simp [sd]
lemma T_single (v : Fin (p + 1) → D n) : T (p + 1) (Finsupp.single v 1) = cone (bar v)
      (Finsupp.single v 1 - sd (p + 1) (Finsupp.single v 1) - T p (bd (Finsupp.single v 1))) := by
  simp [T]
lemma bd_sd : ∀ {p : ℕ} (c : Ch n (p + 1)), bd (sd (p + 1) c) = sd p (bd c) := by
  intro p
  induction p with
  | zero =>
    refine ch_ext (f := bd ∘ₗ sd _) (g := sd _ ∘ₗ bd) fun v => ?_
    rw [LinearMap.comp_apply, sd_single, bd_cone0]; rfl
  | succ p ih =>
    refine ch_ext (f := bd ∘ₗ sd _) (g := sd _ ∘ₗ bd) fun v => ?_
    rw [LinearMap.comp_apply, sd_single, bd_cone, ih, bd_bd, map_zero, map_zero, sub_zero]; rfl
lemma bd_T : ∀ {p : ℕ} (c : Ch n (p + 1)), bd (T (p + 1) c) = c - sd (p + 1) c - T p (bd c) := by
  intro p
  induction p with
  | zero =>
    refine ch_ext (f := bd ∘ₗ T _) (g := LinearMap.id - sd _ - T _ ∘ₗ bd) fun v => ?_
    rw [LinearMap.comp_apply, T_single, bd_cone]
    simp only [map_sub, bd_sd]
    simp [T, sd]
  | succ p ih =>
    refine ch_ext (f := bd ∘ₗ T _) (g := LinearMap.id - sd _ - T _ ∘ₗ bd) fun v => ?_
    rw [LinearMap.comp_apply, T_single, bd_cone]
    simp only [map_sub, bd_sd, ih, bd_bd, map_zero, sub_zero, sub_self, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.comp_apply]
noncomputable def push (w : Fin m → D n) : Ch m p →ₗ[ℝ] Ch n p :=
  Finsupp.linearCombination ℝ fun v => Finsupp.single (fun i => aff w (v i)) 1
lemma push_single (w : Fin m → D n) (v : Fin p → D m) :
    push w (Finsupp.single v 1) = Finsupp.single (fun i => aff w (v i)) 1 := by simp [push]
lemma push_bd (w : Fin m → D n) (c : Ch m (p + 1)) : push w (bd c) = bd (push w c) := by
  refine ch_ext (f := push w ∘ₗ bd) (g := bd ∘ₗ push w) (fun v => ?_) c
  simp only [LinearMap.comp_apply, push_single, bd_single, map_sum, map_smul]
  rfl
lemma push_cone (w : Fin m → D n) (b : D m) (c : Ch m p) :
    push w (cone b c) = cone (aff w b) (push w c) := by
  refine ch_ext (f := push w ∘ₗ cone b) (g := cone (aff w b) ∘ₗ push w) (fun v => ?_) c
  simp only [LinearMap.comp_apply, push_single, cone_single]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp
lemma push_sd (w : Fin m → D n) : ∀ {p : ℕ} (c : Ch m p), push w (sd p c) = sd p (push w c) := by
  intro p
  induction p with
  | zero => intro c; rfl
  | succ p ih =>
    refine ch_ext (f := push w ∘ₗ sd _) (g := sd _ ∘ₗ push w) fun v => ?_
    simp only [LinearMap.comp_apply, push_single, sd_single, push_cone, ih, push_bd]
    rw [bar, ← aff_aff]; rfl
lemma push_T (w : Fin m → D n) : ∀ {p : ℕ} (c : Ch m p), push w (T p c) = T p (push w c) := by
  intro p
  induction p with
  | zero => intro c; simp [T]
  | succ p ih =>
    refine ch_ext (f := push w ∘ₗ T _) (g := T _ ∘ₗ push w) fun v => ?_
    simp only [LinearMap.comp_apply, push_single, T_single, push_cone, ih, push_bd, map_sub, push_sd]
    rw [bar, ← aff_aff]; rfl
abbrev Hull (v : Fin p → D n) : Set (Fin m → D n) := {w | ∀ i, w i ∈ Set.range (aff v)}
abbrev Fine (r : ℝ) : Set (Fin p → D n) := {w | ∀ i j, dist (w i) (w j) ≤ r}
lemma hull_face (v : Fin (p + 1) → D n) (i : Fin (p + 1)) (x : D p) :
    aff (v ∘ i.succAbove) x ∈ Set.range (aff v) := by
  refine ⟨aff (fun j => vtx (i.succAbove j)) x, ?_⟩
  rw [← aff_aff]
  simp only [aff_vtx]
  rfl
lemma dist_aff {v : Fin p → D n} {y : D n} {r : ℝ} (h : ∀ i, dist (v i) y ≤ r) (x : D p) :
    dist (aff v x) y ≤ r := by
  have := (convex_closedBall (y : Fin n → ℝ) r).sum_mem (t := Finset.univ) (w := x.1)
    (z := fun i => (v i).1) (fun i _ => x.2.1 i) x.2.2 fun i _ => h i
  exact this
lemma dist_bar {v : Fin (p + 1) → D n} {r : ℝ} (h : v ∈ Fine r) (x : D (p + 1)) :
    dist (aff v x) (bar v) ≤ p / (p + 1) * r := by
  refine dist_aff (fun i => ?_) x
  change dist (v i).1 (bar v).1 ≤ _
  have h1 : (v i).1 - (bar v).1 = (1 / (p + 1) : ℝ) • ∑ j, ((v i).1 - (v j).1) := by
    simp only [bar, aff, ctr, Finset.sum_sub_distrib, smul_sub, Finset.smul_sum]
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    push_cast
    rw [one_div, mul_comm, inv_mul_cancel₀ (by positivity), one_smul]
  rw [dist_eq_norm, h1, norm_smul, Fin.sum_univ_succAbove _ i, sub_self, zero_add,
    Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
  gcongr
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ r fun j _ => ?_).trans ?_)
  · rw [← dist_eq_norm]; exact h _ _
  · simp
lemma supp_bd {v : Fin (p + 1) → D n} {f : Ch n p →ₗ[ℝ] Ch n m}
    {B : Set (Fin m → D n)}
    (h : ∀ i : Fin (p + 1), f (Finsupp.single (v ∘ i.succAbove) 1) ∈ Finsupp.supported ℝ ℝ B) :
    f (bd (Finsupp.single v 1)) ∈ Finsupp.supported ℝ ℝ B := by
  rw [bd_single, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (h i)
lemma supp_map {A : Set (Fin p → D n)} {f : Ch n p →ₗ[ℝ] Ch n m} {B : Set (Fin m → D n)}
    (h : ∀ v ∈ A, f (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ B) {c : Ch n p}
    (hc : c ∈ Finsupp.supported ℝ ℝ A) : f c ∈ Finsupp.supported ℝ ℝ B := by
  rw [Finsupp.supported_eq_span_single] at hc
  induction hc using Submodule.span_induction with
  | mem x hx => obtain ⟨v, hv, rfl⟩ := hx; exact h v hv
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
lemma supp_cone {b : D n} {A : Set (Fin p → D n)} {B : Set (Fin (p + 1) → D n)}
    (h : ∀ v ∈ A, (Fin.cons b v : Fin (p + 1) → D n) ∈ B) {c : Ch n p}
    (hc : c ∈ Finsupp.supported ℝ ℝ A) : cone b c ∈ Finsupp.supported ℝ ℝ B :=
  supp_map (fun v hv => by rw [cone_single]; exact Finsupp.single_mem_supported ℝ _ (h v hv)) hc
lemma supp_sd {r : ℝ} (hr : 0 ≤ r) : ∀ {p : ℕ} (v : Fin p → D n), v ∈ Fine r →
    sd p (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ (Hull v ∩ Fine ((p - 1 : ℝ) / p * r)) := by
  intro p
  induction p with
  | zero =>
    intro v _
    exact Finsupp.single_mem_supported ℝ _ ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ p ih =>
    intro v hv
    rw [sd_single]
    have h1 : ((p : ℝ) - 1) / p * r ≤ p / (p + 1) * r := by
      refine mul_le_mul_of_nonneg_right ?_ hr
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · simp
      · rw [div_le_div_iff₀ (by exact_mod_cast hp) (by positivity)]; nlinarith
    refine supp_cone (A := Hull v ∩ Fine (((p : ℝ) - 1) / p * r)) (fun w hw => ?_)
      (supp_bd fun i => ?_)
    · have h2 : ∀ i, dist (w i) (bar v) ≤ p / (p + 1) * r := fun i => by
        obtain ⟨x, hx⟩ := hw.1 i
        rw [← hx]; exact dist_bar hv x
      have h3 : (((p + 1 : ℕ) : ℝ) - 1) / (p + 1 : ℕ) = p / (p + 1) := by push_cast; ring
      rw [h3]
      refine ⟨fun i => ?_, fun i j => ?_⟩
      · refine Fin.cases ⟨_, rfl⟩ (fun i => ?_) i
        simpa using hw.1 i
      · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · simp only [dist_self]; positivity
        · rw [dist_comm]; simpa using h2 j
        · simpa using h2 i
        · simpa using (hw.2 i j).trans h1
    · refine Finsupp.supported_mono ?_ (ih (v ∘ i.succAbove) fun a b => hv _ _)
      rintro w ⟨hw, hw'⟩
      refine ⟨fun j => ?_, hw'⟩
      obtain ⟨x, hx⟩ := hw j
      rw [← hx]; exact hull_face v i x
lemma fine_ex (v : Fin p → D n) : ∃ r : ℝ, 0 ≤ r ∧ v ∈ Fine r :=
  ⟨∑ i, ∑ j, dist (v i) (v j), by positivity, fun i j =>
    (Finset.single_le_sum (f := fun j => dist (v i) (v j)) (fun _ _ => dist_nonneg)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, dist (v i) (v j))
      (fun _ _ => by positivity) (Finset.mem_univ i))⟩
lemma supp_T : ∀ {p : ℕ} (v : Fin p → D n),
    T p (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ (Hull v) := by
  intro p
  induction p with
  | zero => intro v; simp [T]
  | succ p ih =>
    intro v
    rw [T_single]
    refine supp_cone (A := Hull v) (fun w hw i => ?_)
      (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) (supp_bd fun i => ?_))
    · refine Fin.cases ⟨_, rfl⟩ (fun i => ?_) i
      simpa using hw i
    · exact Finsupp.single_mem_supported ℝ _ fun i => ⟨vtx i, aff_vtx v i⟩
    · obtain ⟨r, hr, hv⟩ := fine_ex v
      exact Finsupp.supported_mono Set.inter_subset_left (supp_sd hr v hv)
    · refine Finsupp.supported_mono ?_ (ih (v ∘ i.succAbove))
      intro w hw j
      obtain ⟨x, hx⟩ := hw j
      rw [← hx]; exact hull_face v i x
variable {X : Type}
lemma map_eq (f : Fin p → Fin n) : (stdSimplex.map f : D p → D n) = aff fun i => vtx (f i) := by
  funext x
  apply Subtype.ext
  funext j
  change FunOnFinite.linearMap ℝ ℝ f x.1 j = _
  simp [aff, vtx, FunOnFinite.linearMap_apply_apply, Pi.single_apply, Finset.sum_filter, eq_comm]
noncomputable def ev (c : (D p → X) → ℝ) (s : D n → X) : Ch n p →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun w => c (s ∘ aff w)
lemma ev_single (c : (D p → X) → ℝ) (s : D n → X) (w : Fin p → D n) :
    ev c s (Finsupp.single w 1) = c (s ∘ aff w) := by simp [ev]
lemma ev_push (c : (D p → X) → ℝ) (s : D n → X) (w : Fin m → D n) (z : Ch m p) :
    ev c (s ∘ aff w) z = ev c s (push w z) := by
  refine ch_ext (f := ev c _) (g := ev c s ∘ₗ push w) (fun v => ?_) z
  rw [LinearMap.comp_apply, push_single, ev_single, ev_single]
  exact congrArg c (funext fun x => congrArg s (aff_aff w v x).symm)
lemma ev_zero {c : (D p → X) → ℝ} {s : D n → X} {A : Set (Fin p → D n)}
    (h : ∀ w ∈ A, c (s ∘ aff w) = 0) {z : Ch n p} (hz : z ∈ Finsupp.supported ℝ ℝ A) :
    ev c s z = 0 := by
  rw [ev, Finsupp.linearCombination_apply]
  exact Finset.sum_eq_zero fun w hw => by simp only [h w (hz hw), smul_zero]
lemma ev_bd [TopologicalSpace X] {k : ℕ} {c : Cochain X k} (hc : Cocycle c) {s : D n → X}
    (hs : Continuous s) (z : Ch n (k + 1 + 1)) : ev c s (bd z) = 0 := by
  refine ch_ext (f := ev c s ∘ₗ bd) (g := 0) (fun v => ?_) z
  rw [LinearMap.comp_apply, bd_single, map_sum, LinearMap.zero_apply,
    ← hc (s ∘ aff v) (hs.comp (continuous_aff v))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ev_single, smul_eq_mul, map_eq]
  refine congrArg (fun g => _ * c g) (funext fun x => congrArg s ?_)
  rw [← aff_aff]
  simp only [aff_vtx]
  rfl
noncomputable def sdi (N : ℕ) : Ch n p → Ch n p := (sd p)^[N]
lemma sdi_succ (N : ℕ) (c : Ch n p) : sdi (N + 1) c = sd p (sdi N c) :=
  Function.iterate_succ_apply' _ _ _
noncomputable def dm : ℕ → Ch n p → Ch n (p + 1)
  | 0, _ => 0
  | N + 1, c => dm N c + T p (sdi N c)
lemma sdi_lin (N : ℕ) : ∃ f : Ch n p →ₗ[ℝ] Ch n p, ∀ c, sdi N c = f c := by
  induction N with
  | zero => exact ⟨LinearMap.id, fun c => rfl⟩
  | succ N ih => obtain ⟨f, hf⟩ := ih; exact ⟨sd p ∘ₗ f, fun c => by rw [sdi_succ, hf]; rfl⟩
lemma dm_lin (N : ℕ) : ∃ f : Ch n p →ₗ[ℝ] Ch n (p + 1), ∀ c, dm N c = f c := by
  induction N with
  | zero => exact ⟨0, fun c => rfl⟩
  | succ N ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg⟩ := sdi_lin (n := n) (p := p) N
    exact ⟨f + T p ∘ₗ g, fun c => by rw [dm, hf, hg]; rfl⟩
lemma bd_sdi (N : ℕ) (c : Ch n (p + 1)) : bd (sdi N c) = sdi N (bd c) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [sdi_succ, sdi_succ, bd_sd, ih]
lemma bd_dm (N : ℕ) (c : Ch n (p + 1)) : bd (dm N c) = c - sdi N c - dm N (bd c) := by
  induction N with
  | zero => simp [dm, sdi]
  | succ N ih => rw [dm, dm, map_add, ih, bd_T, sdi_succ, bd_sdi]; abel
lemma push_sdi (w : Fin m → D n) (N : ℕ) (c : Ch m p) : push w (sdi N c) = sdi N (push w c) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [sdi_succ, sdi_succ, push_sd, ih]
lemma push_dm (w : Fin m → D n) (N : ℕ) (c : Ch m p) : push w (dm N c) = dm N (push w c) := by
  induction N with
  | zero => simp [dm]
  | succ N ih => rw [dm, dm, map_add, ih, push_T, push_sdi]
def Small (𝒰 : Set (Set X)) (s : D p → X) : Prop := ∃ U ∈ 𝒰, ∀ x, s x ∈ U
lemma supp_sdi {r : ℝ} (hr : 0 ≤ r) {v : Fin (p + 1) → D n} (hv : v ∈ Fine r) (N : ℕ) :
    sdi N (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ (Fine (((p : ℝ) / (p + 1)) ^ N * r)) := by
  induction N with
  | zero => exact Finsupp.single_mem_supported ℝ _ (by simpa using hv)
  | succ N ih =>
    rw [sdi_succ]
    refine supp_map (fun w hw => ?_) ih
    refine Finsupp.supported_mono ?_ (supp_sd (by positivity) w hw)
    rintro u ⟨-, hu⟩ i j
    refine (hu i j).trans (le_of_eq ?_)
    push_cast
    ring
lemma small_of_fine [TopologicalSpace X] {𝒰 : Set (Set X)} (ho : ∀ U ∈ 𝒰, IsOpen U)
    (hc : ∀ x, ∃ U ∈ 𝒰, x ∈ U) {s : D n → X} (hs : Continuous s) (v : Fin (p + 1) → D n) :
    ∃ m, ∀ N ≥ m,
      sdi N (Finsupp.single v 1) ∈ Finsupp.supported ℝ ℝ {w | Small 𝒰 (s ∘ aff w)} ∧
      T _ (sdi N (Finsupp.single v 1)) ∈ Finsupp.supported ℝ ℝ {w | Small 𝒰 (s ∘ aff w)} := by
  obtain ⟨δ, hδ, h1⟩ := lebesgue_number_lemma_of_metric_sUnion (s := (Set.univ : Set (D n)))
    (c := (s ⁻¹' ·) '' 𝒰) isCompact_univ
    (by rintro _ ⟨U, hU, rfl⟩; exact (ho U hU).preimage hs)
    (fun x _ => by obtain ⟨U, hU, hx⟩ := hc (s x); exact ⟨_, ⟨U, hU, rfl⟩, hx⟩)
  obtain ⟨r, hr, hv⟩ := fine_ex v
  have h2 : Filter.Tendsto (fun N : ℕ => ((p : ℝ) / (p + 1)) ^ N * r) Filter.atTop (nhds (0 * r)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).2 (by linarith))).mul_const r
  rw [zero_mul] at h2
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 (h2.eventually_lt_const hδ)
  have h3 : ∀ N ≥ m, ∀ w ∈ (Fine (((p : ℝ) / (p + 1)) ^ N * r) : Set (Fin (p + 1) → D n)),
      ∀ {q : ℕ} (w' : Fin q → D n), (∀ i, w' i ∈ Set.range (aff w)) → Small 𝒰 (s ∘ aff w') := by
    intro N hN w hw q w' hw'
    obtain ⟨_, ⟨U, hU, rfl⟩, h4⟩ := h1 (w 0) trivial
    refine ⟨U, hU, fun x => h4 (lt_of_le_of_lt (dist_aff (fun i => ?_) x) (hm N hN))⟩
    obtain ⟨y, hy⟩ := hw' i
    rw [← hy]
    exact dist_aff (fun j => hw j 0) y
  refine ⟨m, fun N hN => ⟨Finsupp.supported_mono (fun w hw => ?_) (supp_sdi hr hv N),
    supp_map (fun w hw => Finsupp.supported_mono (fun w' hw' => ?_) (supp_T w)) (supp_sdi hr hv N)⟩⟩
  · exact h3 N hN w hw w fun i => ⟨vtx i, aff_vtx w i⟩
  · exact h3 N hN w hw w' hw'
theorem small_acyclic [TopologicalSpace X] {𝒰 : Set (Set X)} (ho : ∀ U ∈ 𝒰, IsOpen U)
    (hc : ∀ x, ∃ U ∈ 𝒰, x ∈ U) {k : ℕ} {c : Cochain X (k + 1)} (hd : Cocycle c)
    (h0 : ∀ s, Continuous s → Small 𝒰 s → c s = 0) :
    ∃ b : Cochain X k, (∀ s, Continuous s → Small 𝒰 s → b s = 0) ∧
      ∀ s, Continuous s → delta b s = c s := by
  have hz : ∀ {n : ℕ} {s : D n → X}, Continuous s → ∀ {z},
      z ∈ Finsupp.supported ℝ ℝ {w | Small 𝒰 (s ∘ aff w)} → ev c s z = 0 := fun hs _ h =>
    ev_zero (fun w hw => h0 _ (hs.comp (continuous_aff w)) hw) h
  have h1 : ∀ s : Simplex X k, ∃ m, Continuous s → ∀ N ≥ m,
      ev c s (dm N (Finsupp.single vtx 1)) = ev c s (dm m (Finsupp.single vtx 1)) := by
    intro s
    by_cases hs : Continuous s
    · obtain ⟨m, hm⟩ := small_of_fine ho hc hs (vtx : Fin (k + 1) → D (k + 1))
      refine ⟨m, fun _ N hN => ?_⟩
      induction N, hN using Nat.le_induction with
      | base => rfl
      | succ N hN ih => rw [dm, map_add, ih, hz hs (hm N hN).2, add_zero]
    · exact ⟨0, fun h => absurd h hs⟩
  choose m hm using h1
  refine ⟨fun s => ev c s (dm (m s) (Finsupp.single vtx 1)), fun s hs hsm => ?_, fun s hs => ?_⟩
  · refine ev_zero (A := Set.univ) (fun w _ => h0 _ (hs.comp (continuous_aff w)) ?_)
      (by simp [Finsupp.supported_univ])
    obtain ⟨U, hU, h⟩ := hsm
    exact ⟨U, hU, fun x => h _⟩
  · obtain ⟨M, hM⟩ := small_of_fine ho hc hs (vtx : Fin (k + 1 + 1) → D (k + 1 + 1))
    let N := M + ∑ i : Fin (k + 2), m (s ∘ stdSimplex.map i.succAbove)
    have hN : ∀ i : Fin (k + 2), m (s ∘ stdSimplex.map i.succAbove) ≤ N := fun i =>
      (Finset.single_le_sum (f := fun i : Fin (k + 2) => m (s ∘ stdSimplex.map i.succAbove))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
    obtain ⟨f, hf⟩ := dm_lin (n := k + 1 + 1) (p := k + 1) N
    have h2 : delta (fun s => ev c s (dm (m s) (Finsupp.single vtx 1))) s =
        ev c s (dm N (bd (Finsupp.single vtx 1))) := by
      rw [hf, bd_single, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 : Continuous (s ∘ stdSimplex.map i.succAbove : Simplex X k) := by
        rw [map_eq]; exact hs.comp (continuous_aff _)
      beta_reduce
      rw [← hm _ h3 N (hN i), map_smul, map_smul, smul_eq_mul, ← hf]
      congr 1
      rw [map_eq, ev_push, push_dm, push_single]
      simp only [aff_vtx]
      rfl
    have h4 := bd_dm N (Finsupp.single (vtx : Fin (k + 1 + 1) → D (k + 1 + 1)) (1 : ℝ))
    have h5 : dm N (bd (Finsupp.single (vtx : Fin (k + 1 + 1) → D (k + 1 + 1)) (1 : ℝ))) =
        Finsupp.single vtx 1 - sdi N (Finsupp.single vtx 1) - bd (dm N (Finsupp.single vtx 1)) := by
      rw [h4]; abel
    rw [h2, h5, map_sub, map_sub, ev_bd hd hs, hz hs (hM N (Nat.le_add_right _ _)).1, ev_single]
    simp only [sub_zero]
    exact congrArg c (funext fun x => congrArg s (aff_id x))
end MO362233Small
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {X Y : Type} {p q r m n l : ℕ}
noncomputable def δ : Cochain X p →ₗ[ℝ] Cochain X (p + 1) where
  toFun := delta
  map_add' u v := by
    funext s; simp only [delta, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    funext s
    simp only [delta, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
lemma delta_ev (c : Cochain X p) (s : D n → X) (w : Fin (p + 1 + 1) → D n) :
    delta c (s ∘ aff w) = ev c s (bd (Finsupp.single w 1)) := by
  rw [bd_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ev_single, smul_eq_mul, map_eq]
  refine congrArg (fun g => _ * c g) (funext fun x => congrArg s ?_)
  rw [← aff_aff]
  simp only [aff_vtx]
  rfl
lemma δ_apply (c : Cochain X p) (s : Simplex X (p + 1)) :
    δ c s = ∑ i : Fin (p + 2), (-1 : ℝ) ^ i.val * c (s ∘ stdSimplex.map i.succAbove) := rfl
lemma ev_delta (c : Cochain X p) (s : D n → X) (z : Ch n (p + 1 + 1)) :
    ev (delta c) s z = ev c s (bd z) :=
  ch_ext (f := ev (delta c) s) (g := ev c s ∘ₗ bd) (fun w => by
    rw [ev_single, delta_ev]; rfl) z
@[simp] lemma δδ (c : Cochain X p) : δ (δ c) = 0 := by
  funext s
  have h : s = s ∘ aff vtx := funext fun x => congrArg s (aff_id x).symm
  change delta (delta c) s = 0
  rw [h, delta_ev, ev_delta, bd_bd, map_zero]
noncomputable def cu (n : ℕ) : Cochain X p →ₗ[ℝ] Cochain X q →ₗ[ℝ] Cochain X n :=
  LinearMap.mk₂ ℝ (fun u v s => u (ps s fun t => t) * v (ps s fun t => p + t))
    (fun _ _ _ => funext fun _ => add_mul _ _ _) (fun _ _ _ => funext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => funext fun _ => mul_add _ _ _) (fun _ _ _ => funext fun _ => mul_left_comm _ _ _)
lemma cu_apply (u : Cochain X p) (v : Cochain X q) (s : Simplex X n) :
    cu n u v s = u (ps s fun t => t) * v (ps s fun t => p + t) := rfl
lemma ps_ps (s : Simplex X n) (f g : ℕ → ℕ) (h : ∀ t ≤ l, g t ≤ m) :
    (ps (ps s f : Simplex X m) g : Simplex X l) = ps s fun t => f (g t) := by
  refine (pl_pl _ _ _).trans (congrArg (pl s) (funext fun i => Fin.ext ?_))
  simp only [Function.comp_apply, min_eq_left (h i (by omega))]
lemma ps_id (s : Simplex X n) : ps s (fun t => t) = s := by
  funext x
  have : (fun i : Fin (n + 1) => (⟨min (i : ℕ) n, by omega⟩ : Fin (n + 1))) = id :=
    funext fun i => Fin.ext (min_eq_left (by omega))
  simp only [ps, pl, this, Function.comp_apply, stdSimplex.map_id_apply]
lemma cu_assoc (u : Cochain X p) (v : Cochain X q) (w : Cochain X r) (hm : m = p + q)
    (hl : l = q + r) (hn : n = p + q + r) : cu n (cu m u v) w = cu n u (cu l v w) := by
  funext s
  simp only [cu_apply]
  rw [ps_ps _ _ _ (by omega), ps_ps _ _ _ (by omega), ps_ps _ _ _ (by omega), ps_ps _ _ _ (by omega),
    mul_assoc, hm]
  simp only [add_assoc]
lemma δ_cu (hn : n = p + q) (u : Cochain X p) (v : Cochain X q) :
    δ (cu n u v) = cu (n + 1) (δ u) v + (-1 : ℝ) ^ p • cu (n + 1) u (δ v) := by
  subst hn
  funext s
  have h : ∀ {m : ℕ} (f : ℕ → ℕ) (hf : ∀ t ≤ m, f t ≤ p + q + 1),
      (ps s f : Simplex X m) = pl s fun i => ⟨f i, by have := hf i (by omega); omega⟩ := fun f hf =>
    congrArg (pl s) (funext fun i => Fin.ext (min_eq_left (hf i (by omega))))
  have h1 := delta_cup u v s
  have h2 : cup u v = cu (p + q) u v := by
    funext s
    have h : ∀ {m : ℕ} (f : ℕ → ℕ) (hf : ∀ t ≤ m, f t ≤ p + q),
        (ps s f : Simplex X m) = pl s fun i => ⟨f i, by have := hf i (by omega); omega⟩ := fun f hf =>
      congrArg (pl s) (funext fun i => Fin.ext (min_eq_left (hf i (by omega))))
    rw [cu_apply, h _ (by omega), h _ (by omega)]
    rfl
  rw [h2] at h1
  refine h1.trans ?_
  simp only [Pi.add_apply, Pi.smul_apply, cu_apply, smul_eq_mul]
  rw [h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]
  rfl
noncomputable def cut (A : Set X) : Cochain X p →ₗ[ℝ] Cochain X p where
  toFun c s := A.indicator 1 (s (vtx 0)) * c s
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _
lemma cut_apply (A : Set X) (c : Cochain X p) (s : Simplex X p) :
    cut A c s = A.indicator 1 (s (vtx 0)) * c s := rfl
lemma cut_compl (A : Set X) (c : Cochain X p) : cut A c + cut Aᶜ c = c := by
  funext s
  simp only [Pi.add_apply, cut_apply, ← add_mul]
  by_cases h : s (vtx 0) ∈ A <;> simp [h]
noncomputable def chi (A : Set X) : Cochain X 0 := cut A fun _ => 1
lemma ps_vtx (s : Simplex X n) (f : ℕ → ℕ) : (ps s f : Simplex X m) (vtx 0) =
    s (vtx ⟨min (f 0) n, by omega⟩) := by
  change s (stdSimplex.map _ _) = _
  rw [map_eq, aff_vtx]; rfl
lemma cut_cu (A : Set X) (u : Cochain X p) (v : Cochain X q) :
    cut A (cu n u v) = cu n (cut A u) v := by
  funext s
  simp only [cut_apply, cu_apply, ps_vtx, mul_assoc]
  congr 3
lemma cu_chi (A : Set X) (c : Cochain X p) : cu p (chi A) c = cut A c := by
  funext s
  simp only [chi, cut_apply, cu_apply, ps_vtx, mul_one, zero_add, ps_id]
  congr 3
lemma δ_cut (A : Set X) (c : Cochain X p) :
    δ (cut A c) = cu (p + 1) (δ (chi A)) c + cut A (δ c) := by
  rw [← cu_chi, δ_cu (by omega), cu_chi]; simp
noncomputable def pull (g : Y → X) : Cochain X p →ₗ[ℝ] Cochain Y p where
  toFun c s := c (g ∘ s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma δ_pull (g : Y → X) (c : Cochain X p) : δ (pull g c) = pull g (δ c) := rfl
lemma pull_cu (g : Y → X) (u : Cochain X p) (v : Cochain X q) :
    pull g (cu n u v) = cu n (pull g u) (pull g v) := rfl
lemma pull_cut (g : Y → X) (A : Set X) (c : Cochain X p) :
    pull g (cut A c) = cut (g ⁻¹' A) (pull g c) := rfl
lemma pull_chi (g : Y → X) (A : Set X) : pull g (chi A) = chi (g ⁻¹' A) := rfl
variable [TopologicalSpace X] [TopologicalSpace Y]
def Van (c : Cochain X p) (x : X) : Prop :=
  ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ s, Continuous s → (∀ t, s t ∈ U) → c s = 0
def V (O : Set X) : Submodule ℝ (Cochain X p) where
  carrier := {c | ∀ x ∈ O, Van c x}
  add_mem' {a b} ha hb x hx := by
    obtain ⟨U, hU, hxU, h⟩ := ha x hx
    obtain ⟨U', hU', hxU', h'⟩ := hb x hx
    exact ⟨U ∩ U', hU.inter hU', ⟨hxU, hxU'⟩, fun s hs hst => by
      rw [Pi.add_apply, h s hs fun t => (hst t).1, h' s hs fun t => (hst t).2, add_zero]⟩
  zero_mem' _ _ := ⟨univ, isOpen_univ, trivial, fun _ _ _ => rfl⟩
  smul_mem' a b hb x hx := by
    obtain ⟨U, hU, hxU, h⟩ := hb x hx
    exact ⟨U, hU, hxU, fun s hs hst => by rw [Pi.smul_apply, h s hs hst, smul_zero]⟩
lemma V_mono {O O' : Set X} (h : O ⊆ O') : (V O' : Submodule ℝ (Cochain X p)) ≤ V O :=
  fun _ hc x hx => hc x (h hx)
lemma V_sub {O O' : Set X} {c : Cochain X p} (hc : c ∈ V O') (h : ∀ x ∈ O, x ∈ O') : c ∈ V O :=
  V_mono h hc
lemma V_pt {c : Cochain X p} {x : X} : c ∈ V {x} ↔ Van c x :=
  ⟨fun h => h x rfl, fun h y hy => by rwa [mem_singleton_iff.1 hy]⟩
lemma V_union {O O' : Set X} {c : Cochain X p} (h : c ∈ V O) (h' : c ∈ V O') : c ∈ V (O ∪ O') :=
  fun x hx => hx.elim (h x) (h' x)
lemma V_δ {O : Set X} {c : Cochain X p} (h : c ∈ V O) : δ c ∈ V O := fun x hx => by
  obtain ⟨U, hU, hxU, h⟩ := h x hx
  refine ⟨U, hU, hxU, fun s hs hst => ?_⟩
  rw [δ_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h _ (hs.comp (stdSimplex.continuous_map _)) fun t => hst _, mul_zero]
lemma V_cul {O : Set X} {u : Cochain X p} (h : u ∈ V O) (v : Cochain X q) : cu n u v ∈ V O :=
  fun x hx => by
    obtain ⟨U, hU, hxU, h⟩ := h x hx
    exact ⟨U, hU, hxU, fun s hs hst => by
      rw [cu_apply, h _ (continuous_ps hs _) fun t => hst _, zero_mul]⟩
lemma V_cur {O : Set X} (u : Cochain X p) {v : Cochain X q} (h : v ∈ V O) : cu n u v ∈ V O :=
  fun x hx => by
    obtain ⟨U, hU, hxU, h⟩ := h x hx
    exact ⟨U, hU, hxU, fun s hs hst => by
      rw [cu_apply, h _ (continuous_ps hs _) fun t => hst _, mul_zero]⟩
lemma V_cut {O : Set X} (A : Set X) {c : Cochain X p} (h : c ∈ V O) : cut A c ∈ V O := by
  rw [← cu_chi]; exact V_cur _ h
lemma V_cut_compl (A : Set X) (c : Cochain X p) : cut A c ∈ V (closure A)ᶜ := fun x hx =>
  ⟨(closure A)ᶜ, isClosed_closure.isOpen_compl, hx, fun s _ hst => by
    rw [cut_apply, indicator_of_notMem fun h => hst _ (subset_closure h), zero_mul]⟩
lemma V_cut' {O A : Set X} {c : Cochain X p} (h : c ∈ V (O ∩ closure A)) : cut A c ∈ V O :=
  V_mono (fun x hx => by
    by_cases h : x ∈ closure A
    exacts [Or.inl ⟨hx, h⟩, Or.inr h]) (V_union (V_cut A h) (V_cut_compl A c))
lemma V_pull {O : Set X} {c : Cochain X p} (h : c ∈ V O) {g : Y → X} {O' : Set Y} (hO' : IsOpen O')
    (hg : ContinuousOn g O') : pull g c ∈ V (O' ∩ g ⁻¹' O) := fun y hy => by
  obtain ⟨U, hU, hxU, h⟩ := h _ hy.2
  refine ⟨O' ∩ g ⁻¹' U, hg.isOpen_inter_preimage hO' hU, ⟨hy.1, hxU⟩, fun s hs hst => ?_⟩
  exact h _ (hg.comp_continuous hs fun t => (hst t).1) fun t => (hst t).2
lemma V_open {c : Cochain X p} : ∃ O, IsOpen O ∧ c ∈ V O ∧ ∀ x, Van c x → x ∈ O := by
  refine ⟨{x | Van c x}, isOpen_iff_forall_mem_open.2 ?_, fun x hx => hx, fun x hx => hx⟩
  rintro x ⟨U, hU, hx, h⟩
  exact ⟨U, fun y hy => ⟨U, hU, hy, h⟩, hU, hx⟩
noncomputable def Cy (O S : Set X) (p : ℕ) : Submodule ℝ (Cochain X p) := V (O \ S) ⊓ (V O).comap δ
noncomputable def Ex (O S : Set X) : ∀ p, Submodule ℝ (Cochain X p)
  | 0 => V O
  | _ + 1 => V O ⊔ (V (O \ S)).map δ
lemma mem_Ex {O S : Set X} {c : Cochain X (p + 1)} :
    c ∈ Ex O S (p + 1) ↔ ∃ b ∈ V (O \ S), c - δ b ∈ V O := by
  rw [Ex, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, hb, by simpa using hy⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨_, h, _, ⟨b, hb, rfl⟩, by simp⟩
lemma V_le_Ex (O S : Set X) : ∀ p, V O ≤ Ex O S p
  | 0 => le_rfl
  | _ + 1 => le_sup_left
lemma Ex_le_Cy (O S : Set X) : ∀ p, Ex O S p ≤ Cy O S p
  | 0 => fun c hc => ⟨V_mono sdiff_subset hc, V_δ hc⟩
  | p + 1 => sup_le (fun c hc => ⟨V_mono sdiff_subset hc, V_δ hc⟩) (by
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨V_δ hb, by simp⟩)
lemma Ex_mono {O S S' : Set X} (h : O ∩ S ⊆ S') : ∀ p, Ex O S p ≤ Ex O S' p
  | 0 => le_rfl
  | _ + 1 => sup_le_sup_left (Submodule.map_mono (V_mono (O := O \ S') (O' := O \ S) fun _ hx =>
      ⟨hx.1, fun hS => hx.2 (h ⟨hx.1, hS⟩)⟩)) _
theorem lift {S : Set X} (hS : IsClosed S) : ∀ {p : ℕ} {c : Cochain X p}, c ∈ Cy univ S p →
    ∃ c' : Cochain X p, Cocycle c' ∧ (∀ s, Continuous s → (∀ t, s t ∉ S) → c' s = 0) ∧
      c' - c ∈ Ex univ S p := by
  classical
  intro p c hc
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨c₁, h1, h2⟩ : ∃ c₁ : Cochain X p, Cocycle c₁ ∧ c₁ - c ∈ V univ := by
    let 𝒰 : Set (Set X) := {U | IsOpen U ∧ ∀ s, Continuous s → (∀ t, s t ∈ U) → δ c s = 0}
    let c₀ : Cochain X p := fun s => if Small 𝒰 s then c s else 0
    have h0 : ∀ s : Simplex X (p + 1), Continuous s → Small 𝒰 s → δ c₀ s = 0 := by
      rintro s hs ⟨U, hU, h⟩
      rw [← hU.2 s hs h, δ_apply, δ_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg _ (if_pos ⟨U, hU, fun t => h _⟩)
    have h3 : ∀ x, ∃ U ∈ 𝒰, x ∈ U := fun x => by
      obtain ⟨U, hU, hx, h⟩ := hc2 x trivial; exact ⟨U, ⟨hU, h⟩, hx⟩
    obtain ⟨e, he, he'⟩ := small_acyclic (fun U hU => hU.1) h3
      (fun s _ => congrFun (δδ c₀) s) h0
    refine ⟨c₀ - e, fun s hs => ?_, fun x _ => ?_⟩
    · change δ (c₀ - e) s = 0
      rw [map_sub, Pi.sub_apply, sub_eq_zero]; exact (he' s hs).symm
    · obtain ⟨U, hU, hx⟩ := h3 x
      refine ⟨U, hU.1, hx, fun s hs h => ?_⟩
      rw [Pi.sub_apply, Pi.sub_apply, he s hs ⟨U, hU, h⟩]
      simp only [c₀]
      rw [if_pos ⟨U, hU, h⟩, sub_zero, sub_self]
  have h3 : c₁ ∈ V Sᶜ := by
    have := (V Sᶜ).add_mem (V_mono (subset_univ _) h2)
      (V_mono (O' := univ \ S) (fun x hx => ⟨trivial, hx⟩) hc1)
    simpa using this
  let ι : ↥Sᶜ → X := Subtype.val
  have hι : Continuous ι := continuous_subtype_val
  let 𝒱 : Set (Set ↥Sᶜ) := {U | IsOpen U ∧ ∀ s, Continuous s → (∀ t, s t ∈ U) → c₁ (ι ∘ s) = 0}
  have h4 : ∀ x, ∃ U ∈ 𝒱, x ∈ U := fun x => by
    obtain ⟨U, hU, hx, h⟩ := h3 x.1 x.2
    exact ⟨ι ⁻¹' U, ⟨hU.preimage hι, fun s hs hst => h _ (hι.comp hs) hst⟩, hx⟩
  cases p with
  | zero =>
    refine ⟨c₁, h1, fun s hs hst => ?_, h2⟩
    obtain ⟨U, hU, hx⟩ := h4 ⟨s (vtx 0), hst _⟩
    refine hU.2 (fun t => ⟨s t, hst t⟩) (hs.subtype_mk _) fun t => ?_
    have : t = vtx 0 := Subsingleton.elim _ _
    rw [this]; exact hx
  | succ p =>
    obtain ⟨b, hb, hb'⟩ := small_acyclic (c := pull ι c₁) (fun U hU => hU.1) h4
      (fun s hs => h1 (ι ∘ s) (hι.comp hs)) (fun s hs ⟨U, hU, h⟩ => hU.2 s hs h)
    let b' : Cochain X p := fun s => if h : ∀ t, s t ∉ S then b fun t => ⟨s t, h t⟩ else 0
    have h5 : b' ∈ V (univ \ S) := fun x hx => by
      obtain ⟨U, hU, hxU⟩ := h4 ⟨x, hx.2⟩
      refine ⟨ι '' U, hS.isOpen_compl.isOpenMap_subtype_val _ hU.1, ⟨_, hxU, rfl⟩, fun s hs hst => ?_⟩
      have h : ∀ t, s t ∉ S := fun t => by obtain ⟨y, _, hy⟩ := hst t; rw [← hy]; exact y.2
      simp only [b']
      rw [dif_pos h]
      refine hb _ (hs.subtype_mk _) ⟨U, hU, fun t => ?_⟩
      obtain ⟨y, hy, hy'⟩ := hst t
      convert hy
      exact Subtype.ext hy'.symm
    refine ⟨c₁ - δ b', fun s hs => ?_, fun s hs hst => ?_, mem_Ex.2 ⟨-b', neg_mem h5, ?_⟩⟩
    · change δ (c₁ - δ b') s = 0
      rw [map_sub, δδ, sub_zero]; exact h1 s hs
    · rw [Pi.sub_apply, sub_eq_zero]
      refine (hb' (fun t => ⟨s t, hst t⟩) (hs.subtype_mk _)).symm.trans ?_
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      have h6 : ∀ t, (s ∘ stdSimplex.map i.succAbove) t ∉ S := fun t => hst _
      simp only [b']
      rw [dif_pos h6]; rfl
    · convert h2 using 1
      rw [map_neg]; abel
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {X Y : Type} {p q r m n l k : ℕ}
noncomputable def Q : ∀ p, (Fin p → D n) → (Fin p → D n) → Ch n (p + 1)
  | 0, _, _ => 0
  | p + 1, a, b => cone (a 0) (Finsupp.single b 1 - Finsupp.single a 1 -
      ∑ i : Fin (p + 1), (-1 : ℝ) ^ (i : ℕ) • Q p (a ∘ i.succAbove) (b ∘ i.succAbove))
lemma bd_Q : ∀ (p : ℕ) (a b : Fin (p + 1) → D n), bd (Q (p + 1) a b) =
    Finsupp.single b 1 - Finsupp.single a 1 -
      ∑ i : Fin (p + 1), (-1 : ℝ) ^ (i : ℕ) • Q p (a ∘ i.succAbove) (b ∘ i.succAbove) := by
  intro p
  induction p with
  | zero =>
    intro a b
    have : ∀ i : Fin (0 + 1), b ∘ i.succAbove = a ∘ i.succAbove := fun i => Subsingleton.elim _ _
    rw [Q, bd_cone]
    simp [Q, this, bd_single]
  | succ p ih =>
    intro a b
    let φ : Ch (p + 1 + 1) p →ₗ[ℝ] Ch n (p + 1) := Finsupp.linearCombination ℝ fun w =>
      Q p (fun i => aff a (w i)) (fun i => aff b (w i))
    have h : φ (bd (bd (Finsupp.single vtx 1))) = 0 := by rw [bd_bd, map_zero]
    suffices hz : bd (Finsupp.single b 1 - Finsupp.single a 1 - ∑ i : Fin (p + 1 + 1),
        (-1 : ℝ) ^ (i : ℕ) • Q (p + 1) (a ∘ i.succAbove) (b ∘ i.succAbove)) = 0 by
      rw [Q, bd_cone, hz, map_zero, sub_zero]
    rw [map_sub, map_sub, map_sum, bd_single, bd_single]
    simp only [map_smul, ih, smul_sub, Finset.sum_sub_distrib]
    rw [show ∀ x y z : Ch n (p + 1), x - y - (x - y - z) = z by intros; abel]
    simp only [bd_single, map_sum, map_smul, φ, Finsupp.linearCombination_single, one_smul,
      Function.comp_apply, aff_vtx] at h
    exact h
lemma push_Q (w : Fin m → D n) : ∀ (p : ℕ) (a b : Fin p → D m),
    push w (Q p a b) = Q p (fun i => aff w (a i)) (fun i => aff w (b i)) := by
  intro p
  induction p with
  | zero => intro a b; simp [Q]
  | succ p ih =>
    intro a b
    simp only [Q, push_cone, map_sub, map_sum, map_smul, push_single, ih]
    rfl
noncomputable def sl (s : D n → Y) (u : Fin m → D n) (h : Fin m → ℝ) (w : D m) : Y × ℝ :=
  (s (aff u w), ∑ j, w.1 j * h j)
lemma sl_aff (s : D n → Y) (u : Fin m → D n) (h : Fin m → ℝ) (f : Fin l → Fin m) :
    sl s u h ∘ aff (fun i => vtx (f i)) = sl s (fun i => u (f i)) fun i => h (f i) := by
  funext w
  refine Prod.ext (congrArg s ?_) ?_
  · rw [← aff_aff]; simp only [aff_vtx]
  · simp only [sl, Function.comp_apply, aff, vtx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [Pi.single_apply]
lemma sl_const (s : D n → Y) (t : ℝ) : sl s vtx (fun _ => t) = fun w => (s w, t) := by
  funext w
  refine Prod.ext (congrArg s (aff_id w)) ?_
  simp only [sl, ← Finset.sum_mul, w.2.2, one_mul]
variable [TopologicalSpace X] [TopologicalSpace Y]
lemma continuous_sl {s : D n → Y} (hs : Continuous s) (u : Fin m → D n) (h : Fin m → ℝ) :
    Continuous (sl s u h) :=
  (hs.comp (continuous_aff u)).prodMk (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).mul continuous_const)
lemma Ex_pull {O S : Set X} {O' S' : Set Y} {g : Y → X} (hO' : IsOpen O') (hg : ContinuousOn g O')
    (h : O' ⊆ g ⁻¹' O) (h' : O' ∩ g ⁻¹' S ⊆ S') : ∀ {p : ℕ} {c : Cochain X p}, c ∈ Ex O S p →
      pull g c ∈ Ex O' S' p
  | 0, _, hc => V_mono (O := O') (O' := O' ∩ g ⁻¹' O) (fun _ hx => ⟨hx, h hx⟩) (V_pull hc hO' hg)
  | p + 1, c, hc => by
    obtain ⟨b, hb, hb'⟩ := mem_Ex.1 hc
    exact mem_Ex.2 ⟨pull g b, V_mono (O := O' \ S') (O' := O' ∩ g ⁻¹' (O \ S))
      (fun x hx => ⟨hx.1, h hx.1, fun hS => hx.2 (h' ⟨hx.1, hS⟩)⟩) (V_pull hb hO' hg),
      V_mono (O := O') (O' := O' ∩ g ⁻¹' O) (fun _ hx => ⟨hx, h hx⟩) (V_pull hb' hO' hg)⟩
lemma Cy_pull {O S : Set X} {O' S' : Set Y} {g : Y → X} (hO' : IsOpen O') (hg : ContinuousOn g O')
    (h : O' ⊆ g ⁻¹' O) (h' : O' ∩ g ⁻¹' S ⊆ S') {c : Cochain X p} (hc : c ∈ Cy O S p) :
    pull g c ∈ Cy O' S' p :=
  ⟨V_mono (O := O' \ S') (O' := O' ∩ g ⁻¹' (O \ S))
      (fun x hx => ⟨hx.1, h hx.1, fun hS => hx.2 (h' ⟨hx.1, hS⟩)⟩) (V_pull hc.1 hO' hg),
    V_mono (O := O') (O' := O' ∩ g ⁻¹' O) (fun _ hx => ⟨hx, h hx⟩) (V_pull (c := δ c) hc.2 hO' hg)⟩
theorem hom {K : Set Y} (hK : IsClosed K) {c : Cochain (Y × ℝ) p} (hc : c ∈ Cy univ (K ×ˢ univ) p)
    (t₀ t₁ : ℝ) : pull (fun y => (y, t₁)) c - pull (fun y => (y, t₀)) c ∈ Ex univ K p := by
  obtain ⟨c', h1, h2, h3⟩ := lift (hK.prod isClosed_univ) hc
  suffices h : pull (fun y => (y, t₁)) c' - pull (fun y => (y, t₀)) c' ∈ Ex univ K p by
    have h4 : ∀ t : ℝ, pull (fun y => (y, t)) (c' - c) ∈ Ex univ K p := fun t =>
      Ex_pull (g := fun y : Y => (y, t)) (O' := univ) (S' := K) (O := univ) (S := K ×ˢ univ)
        isOpen_univ (Continuous.continuousOn (by fun_prop)) (fun _ _ => trivial)
        (fun x hx => hx.2.1) h3
    have := (Ex univ K p).add_mem ((Ex univ K p).sub_mem h (h4 t₁)) (h4 t₀)
    simpa using this
  let u : ∀ N, Fin (N + N) → D N := fun N => Fin.append vtx vtx
  let ht : ∀ N, Fin (N + N) → ℝ := fun N => Fin.append (fun _ => t₀) fun _ => t₁
  let a : ∀ N, Fin N → D (N + N) := fun N i => vtx (Fin.castAdd N i)
  let b : ∀ N, Fin N → D (N + N) := fun N i => vtx (Fin.natAdd N i)
  have key : ∀ s : Simplex Y p, Continuous s → c' (fun w => (s w, t₁)) - c' (fun w => (s w, t₀)) =
      ∑ i : Fin (p + 1), (-1 : ℝ) ^ (i : ℕ) * ev c' (sl s (u _) (ht _))
        (Q p (a _ ∘ i.succAbove) (b _ ∘ i.succAbove)) := by
    intro s hs
    have h4 := ev_bd h1 (continuous_sl hs (u (p + 1)) (ht (p + 1))) (Q (p + 1) (a _) (b _))
    rw [bd_Q, map_sub, map_sub, ev_single, ev_single, sub_eq_zero, map_sum] at h4
    simp only [map_smul, smul_eq_mul] at h4
    rw [← h4]
    simp only [a, b]
    rw [sl_aff, sl_aff]
    simp only [u, ht, Fin.append_left, Fin.append_right, sl_const]
  cases p with
  | zero =>
    refine fun x _ => ⟨univ, isOpen_univ, trivial, fun s hs _ => ?_⟩
    refine (key s hs).trans (Finset.sum_eq_zero fun i _ => ?_)
    rw [Q, map_zero, mul_zero]
  | succ k =>
    let B : Cochain Y k := fun s => ev c' (sl s (u _) (ht _)) (Q (k + 1) (a _) (b _))
    refine mem_Ex.2 ⟨B, fun x hx => ⟨Kᶜ, hK.isOpen_compl, hx.2, fun s hs hst => ?_⟩, fun x _ =>
      ⟨univ, isOpen_univ, trivial, fun s hs _ => sub_eq_zero.2 ((key s hs).trans ?_)⟩⟩
    · refine ev_zero (A := univ) (fun w _ => h2 _ ((continuous_sl hs _ _).comp (continuous_aff w))
        fun t ht => hst _ ht.1) (by simp [Finsupp.supported_univ])
    · rw [δ_apply]
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      let f : Fin (k + 1 + (k + 1)) → Fin (k + 1 + 1 + (k + 1 + 1)) :=
        Fin.append (fun j => Fin.castAdd _ (i.succAbove j)) fun j => Fin.natAdd _ (i.succAbove j)
      have h5 : sl (s ∘ stdSimplex.map i.succAbove) (u (k + 1)) (ht (k + 1)) =
          sl s (u _) (ht _) ∘ aff fun j => vtx (f j) := by
        have h6 : ∀ j, ht (k + 1) j = ht (k + 1 + 1) (f j) := fun j => by
          refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
            simp only [ht, f, Fin.append_left, Fin.append_right]
        rw [sl_aff, map_eq]
        funext w
        refine Prod.ext (congrArg s ?_) (by simp only [sl, h6])
        rw [← aff_aff]
        refine congrArg (fun g => aff g w) (funext fun j => ?_)
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
          simp only [u, f, Fin.append_left, Fin.append_right, aff_vtx]
      simp only [B]
      rw [h5, ev_push, push_Q]
      simp only [a, b, aff_vtx, f, Fin.append_left, Fin.append_right, Function.comp_def]
lemma hom_map {F : Y × ℝ → X} (hF : Continuous F) {S : Set X} {K : Set Y} (hK : IsClosed K)
    (hS : ∀ y t, F (y, t) ∈ S → y ∈ K) {c : Cochain X p} (hc : c ∈ Cy univ S p) (t₀ t₁ : ℝ) :
    pull (fun y => F (y, t₁)) c - pull (fun y => F (y, t₀)) c ∈ Ex univ K p :=
  hom hK (Cy_pull (g := F) (O := univ) (O' := univ) (S := S) (S' := K ×ˢ univ) isOpen_univ
    hF.continuousOn (fun _ _ => trivial)
    (fun y hy => ⟨hS _ _ hy.2, trivial⟩) hc) t₀ t₁
lemma slice {K : Set Y} (hK : IsClosed K) {c : Cochain (Y × ℝ) p} (hc : c ∈ Cy univ (K ×ˢ univ) p)
    (t : ℝ) : c - pull (fun y => (y.1, t)) c ∈ Ex univ (K ×ˢ univ) p := by
  have := hom_map (F := fun y : (Y × ℝ) × ℝ => (y.1.1, t + y.2 * (y.1.2 - t))) (by fun_prop)
    (K := K ×ˢ univ) (hK.prod isClosed_univ) (fun y t h => ⟨h.1, trivial⟩) hc 0 1
  simp only [zero_mul, one_mul, add_zero, add_sub_cancel] at this
  exact this
lemma slice_on {K : Set Y} (hK : IsClosed K) {I : Set ℝ} (hI : IsOpen I) {κ κ' : ℝ → ℝ}
    (h1 : Continuous κ) (h2 : ContinuousOn κ' I) (h3 : ∀ t, κ t ∈ I) (h4 : ∀ t ∈ I, κ (κ' t) = t)
    {c : Cochain (Y × ℝ) p} (hc : c ∈ Cy (univ ×ˢ I) (K ×ˢ univ) p) {t : ℝ} (ht : t ∈ I) :
    c - pull (fun y => (y.1, t)) c ∈ Ex (univ ×ˢ I) (K ×ˢ univ) p := by
  have h5 := slice hK (Cy_pull (g := fun y : Y × ℝ => (y.1, κ y.2)) (O' := univ)
    (O := univ ×ˢ I) (S := K ×ˢ univ) (S' := K ×ˢ univ) isOpen_univ (by fun_prop) (fun y _ => ⟨trivial, h3 _⟩)
    (fun y hy => ⟨hy.2.1, trivial⟩) hc) (κ' t)
  have h6 := Ex_pull (g := fun y : Y × ℝ => (y.1, κ' y.2)) (O' := univ ×ˢ I) (S' := K ×ˢ univ)
    (O := univ) (S := K ×ˢ univ) (isOpen_univ.prod hI) (continuous_fst.continuousOn.prodMk
      (h2.comp continuous_snd.continuousOn fun y hy => hy.2)) (fun _ _ => trivial)
    (fun y hy => ⟨hy.2.1, trivial⟩) h5
  have h7 : c - pull (fun y : Y × ℝ => (y.1, κ (κ' y.2))) c ∈ V (univ ×ˢ I) := fun x hx =>
    ⟨_, isOpen_univ.prod hI, hx, fun s _ hs => by
      have : (fun y : Y × ℝ => (y.1, κ (κ' y.2))) ∘ s = s := funext fun t =>
        Prod.ext rfl (h4 _ (hs t).2)
      change c s - c (_ ∘ s) = 0
      rw [this, sub_self]⟩
  have h8 := (Ex _ _ p).add_mem h6 (V_le_Ex _ (K ×ˢ univ) p h7)
  convert h8 using 1
  have h9 : pull (fun y : Y × ℝ => (y.1, κ' y.2)) (pull (fun y : Y × ℝ => (y.1, κ' t))
      (pull (fun y : Y × ℝ => (y.1, κ y.2)) c)) = pull (fun y => (y.1, t)) c := by
    change pull (fun y : Y × ℝ => (y.1, κ (κ' t))) c = _
    rw [h4 t ht]
  rw [map_sub, h9]
  change _ = pull (fun y : Y × ℝ => (y.1, κ (κ' y.2))) c - _ + (c - _)
  abel
lemma slice_lt {K : Set Y} (hK : IsClosed K) {a t : ℝ} (ht : t < a)
    {c : Cochain (Y × ℝ) p} (hc : c ∈ Cy (univ ×ˢ Iio a) (K ×ˢ univ) p) :
    c - pull (fun y => (y.1, t)) c ∈ Ex (univ ×ˢ Iio a) (K ×ˢ univ) p :=
  slice_on hK isOpen_Iio (κ := fun x => a - Real.exp x) (κ' := fun x => Real.log (a - x))
    (by fun_prop) (ContinuousOn.log (by fun_prop) fun x hx => (sub_pos.2 hx).ne')
    (fun x => by simpa using Real.exp_pos x)
    (fun x hx => by rw [Real.exp_log (sub_pos.2 hx)]; ring) hc ht
lemma slice_gt {K : Set Y} (hK : IsClosed K) {a t : ℝ} (ht : a < t)
    {c : Cochain (Y × ℝ) p} (hc : c ∈ Cy (univ ×ˢ Ioi a) (K ×ˢ univ) p) :
    c - pull (fun y => (y.1, t)) c ∈ Ex (univ ×ˢ Ioi a) (K ×ˢ univ) p :=
  slice_on hK isOpen_Ioi (κ := fun x => a + Real.exp x) (κ' := fun x => Real.log (x - a))
    (by fun_prop) (ContinuousOn.log (by fun_prop) fun x hx => (sub_pos.2 hx).ne')
    (fun x => by simpa using Real.exp_pos x)
    (fun x hx => by rw [Real.exp_log (sub_pos.2 hx)]; ring) hc ht
lemma extend {O S A : Set X} (hA : closure A ⊆ O) : ∀ {p : ℕ} {e : Cochain X p}, e ∈ Ex O S p →
    ∃ e', δ e' = 0 ∧ e' ∈ V (univ \ (S ∩ closure A)) ∧ e - e' ∈ V (interior A)
  | 0, e, he => ⟨0, map_zero _, zero_mem _, by
      rw [sub_zero]; exact V_mono ((interior_subset.trans subset_closure).trans hA) he⟩
  | p + 1, e, he => by
    obtain ⟨b, hb, hb'⟩ := mem_Ex.1 he
    refine ⟨δ (cut A b), δδ _, V_δ fun x hx => ?_, ?_⟩
    · by_cases h : x ∈ closure A
      · exact V_cut A hb x ⟨hA h, fun hS => hx.2 ⟨hS, h⟩⟩
      · exact V_cut_compl A b x h
    · have h1 : δ (cut Aᶜ b) ∈ V (interior A) := V_δ (V_mono
        (by rw [closure_compl, compl_compl]) (V_cut_compl Aᶜ b))
      have h2 := (V _).add_mem (V_mono ((interior_subset.trans subset_closure).trans hA) hb') h1
      convert h2 using 1
      have h3 := congrArg δ (cut_compl A b)
      rw [map_add] at h3
      rw [← h3]; abel
lemma V_one {O : Set X} (hO : IsOpen O) {c : Cochain X p} (h : ∀ s, (∀ t, s t ∈ O) → c s = 0) :
    c ∈ V O := fun _ hx => ⟨O, hO, hx, fun s _ => h s⟩
lemma cut_one {A : Set X} {s : Simplex X p} (h : s (vtx 0) ∈ A) (c : Cochain X p) :
    cut A c s = c s := by rw [cut_apply, indicator_of_mem h]; simp
lemma cut_zero {A : Set X} {s : Simplex X p} (h : s (vtx 0) ∉ A) (c : Cochain X p) :
    cut A c s = 0 := by rw [cut_apply, indicator_of_notMem h, zero_mul]
abbrev up : Set (Y × ℝ) := {y | 0 < y.2}
noncomputable abbrev θ : Cochain (Y × ℝ) 1 := δ (chi up)
lemma cut_up (c : Cochain (Y × ℝ) p) {a : ℝ} (ha : 0 ≤ a) :
    cut up c ∈ V (univ ×ˢ Iio (-a)) ∧ c - cut up c ∈ V (univ ×ˢ Ioi a) :=
  ⟨V_one (isOpen_univ.prod isOpen_Iio) fun s hs => cut_zero (A := up) (fun h => by
      have h1 : 0 < (s (vtx 0)).2 := h
      have h2 : (s (vtx 0)).2 < -a := (hs (vtx 0)).2
      linarith) c,
    V_one (isOpen_univ.prod isOpen_Ioi) fun s hs => by
      rw [Pi.sub_apply, cut_one (A := up) (ha.trans_lt (hs _).2), sub_self]⟩
theorem thom_surj {K : Set Y} (hK : IsClosed K) {a : ℝ} (ha : 0 ≤ a) : ∀ {p : ℕ}
    {z : Cochain (Y × ℝ) p}, z ∈ Cy univ (K ×ˢ Icc (-a) a) p → match p, z with
      | 0, z => z ∈ V univ
      | k + 1, z => ∃ v ∈ Cy univ K k, ∃ a' ≥ 0,
          z - cu (k + 1) θ (pull Prod.fst v) ∈ Ex univ (K ×ˢ Icc (-a') a') (k + 1) := by
  intro p z hz
  have hz1 : z ∈ Cy univ (K ×ˢ univ) p := ⟨V_sub hz.1 fun x hx => ⟨trivial, fun h =>
    hx.2 ⟨h.1, trivial⟩⟩, hz.2⟩
  have hi : ∀ t : ℝ, Continuous fun y : Y => (y, t) := fun t => by fun_prop
  have hsl : ∀ {q} {c : Cochain (Y × ℝ) q} {O : Set (Y × ℝ)} (t : ℝ), c ∈ V O → (∀ y, (y, t) ∈ O) →
      pull (fun y => (y, t)) c ∈ V univ := fun t hc hO =>
    V_sub (V_pull hc isOpen_univ (hi t).continuousOn) fun y _ => ⟨trivial, hO y⟩
  have hpr : ∀ {q} {c : Cochain Y q} {O : Set Y}, c ∈ V O →
      pull Prod.fst c ∈ V (O ×ˢ (univ : Set ℝ)) := fun hc =>
    V_sub (V_pull hc isOpen_univ continuous_fst.continuousOn) fun y hy => ⟨trivial, hy.1⟩
  have h0 : pull (fun y => (y, -a - 1)) z ∈ V univ := hsl _ hz.1 fun y => ⟨trivial, fun h => by
    have := h.2.1; simp only at this; linarith⟩
  have h1 := slice hK hz1 (-a - 1)
  have h2 : z ∈ Ex univ (K ×ˢ univ) p := by
    have := (Ex univ (K ×ˢ univ) p).add_mem h1 (V_le_Ex _ _ _
      (V_sub (hpr h0) fun y _ => ⟨trivial, trivial⟩))
    convert this using 1
    change z = z - pull (fun y => (y.1, -a - 1)) z + pull (fun y => (y.1, -a - 1)) z
    abel
  cases p with
  | zero => exact h2
  | succ k =>
    obtain ⟨e, he, he'⟩ := mem_Ex.1 h2
    let u := pull (fun y => (y, -a - 1)) e
    have hu : u ∈ Cy univ K k := ⟨V_sub (V_pull he isOpen_univ (hi _).continuousOn)
      fun y hy => ⟨trivial, trivial, fun h => hy.2 h.1⟩, by
        have := (V univ).sub_mem h0 (hsl (-a - 1) he' fun y => trivial)
        rw [map_sub, sub_sub_cancel] at this; exact this⟩
    let e₁ := e - pull Prod.fst u
    have h3 : z - δ e₁ ∈ V univ := by
      have := (V univ).add_mem he' (V_sub (hpr hu.2) fun y _ => ⟨trivial, trivial⟩)
      convert this using 1
      simp only [e₁, map_sub]
      change _ = _ + δ (pull Prod.fst u); abel
    have h4 : e₁ ∈ V (univ \ (K ×ˢ univ)) := sub_mem he
      (V_sub (hpr hu.1) fun y hy => ⟨⟨trivial, fun h => hy.2 ⟨h, trivial⟩⟩, trivial⟩)
    have h5 : ∀ {O : Set (Y × ℝ)}, z ∈ V O → δ e₁ ∈ V O := fun hO => by
      have := sub_mem hO (V_mono (subset_univ _) h3)
      rwa [sub_sub_cancel] at this
    have hO : ∀ {I : Set ℝ}, (∀ t ∈ I, t ∉ Icc (-a) a) → e₁ ∈ Cy (univ ×ˢ I) (K ×ˢ univ) k :=
      fun hI => ⟨V_sub h4 fun x hx => ⟨trivial, hx.2⟩,
        h5 (V_sub hz.1 fun x hx => ⟨trivial, fun h => hI _ hx.2 h.2⟩)⟩
    have h6 := slice_lt hK (a := -a) (t := -a - 1) (by linarith)
      (hO fun t ht h => absurd h.1 (not_le.2 ht))
    have h7 : pull (fun y : Y × ℝ => (y.1, -a - 1)) e₁ = 0 := by
      funext s
      exact sub_self (e fun t => ((s t).1, -a - 1))
    rw [h7, sub_zero] at h6
    let v := pull (fun y => (y, a + 1)) e₁
    have hv : v ∈ Cy univ K k := ⟨V_sub (V_pull h4 isOpen_univ (hi _).continuousOn)
      fun y hy => ⟨trivial, trivial, fun h => hy.2 h.1⟩, hsl (c := δ e₁) (a + 1)
        (h5 hz.1) fun y => ⟨trivial, fun h => by have := h.2.2; simp only at this; linarith⟩⟩
    have h8 := slice_gt hK (a := a) (t := a + 1) (by linarith)
      (hO fun t ht h => absurd h.2 (not_le.2 ht))
    obtain ⟨f, hf1, hf2, hf3⟩ := extend (A := univ ×ˢ Iic (-a - 1)) (by
      rw [(isClosed_univ.prod isClosed_Iic).closure_eq]
      exact prod_mono_right fun t ht => by rw [mem_Iio]; have : t ≤ _ := ht; linarith) h6
    obtain ⟨g, hg1, hg2, hg3⟩ := extend (A := univ ×ˢ Ici (a + 1)) (by
      rw [(isClosed_univ.prod isClosed_Ici).closure_eq]
      exact prod_mono_right fun t ht => by rw [mem_Ioi]; have : _ ≤ t := ht; linarith) h8
    rw [(isClosed_univ.prod isClosed_Iic).closure_eq] at hf2
    rw [(isClosed_univ.prod isClosed_Ici).closure_eq] at hg2
    rw [interior_prod_eq, interior_univ, interior_Iic] at hf3
    rw [interior_prod_eq, interior_univ, interior_Ici] at hg3
    let P := pull (Prod.fst : Y × ℝ → Y) v
    have hP : P ∈ V (Kᶜ ×ˢ (univ : Set ℝ)) :=
      V_sub (hpr hv.1) fun y hy => ⟨⟨trivial, hy.1⟩, trivial⟩
    have hc := cut_up P (a := a + 1) (by linarith)
    refine ⟨v, hv, a + 1, by linarith, mem_Ex.2 ⟨e₁ - cut up P - f - g, fun x hx => ?_, ?_⟩⟩
    · by_cases hxK : x.1 ∈ K
      · rcases not_and_or.1 fun h : -(a + 1) ≤ x.2 ∧ x.2 ≤ a + 1 => hx.2 ⟨hxK, h⟩ with h | h
        · have h : x.2 < -a - 1 := by linarith [not_le.1 h]
          have h9 := sub_mem (sub_mem hf3 (V_sub hc.1 fun y hy => ⟨trivial, by
            have : y.2 < _ := hy.2; rw [mem_Iio]; linarith⟩)) (V_sub hg2 fun y hy => ⟨trivial, fun h => by
              have h1 : a + 1 ≤ y.2 := h.2.2; have h2 : y.2 < -a - 1 := hy.2; linarith⟩)
          convert h9 x ⟨trivial, h⟩ using 1
          abel
        · have h : a + 1 < x.2 := not_le.1 h
          have h9 := sub_mem (add_mem hg3 hc.2) (V_sub hf2 fun y hy => ⟨trivial, fun h => by
              have h1 : y.2 ≤ -a - 1 := h.2.2; have h2 : a + 1 < y.2 := hy.2; linarith⟩)
          convert h9 x ⟨trivial, h⟩ using 1
          change _ = e₁ - P - g + (P - cut up P) - f
          abel
      · have h10 : ∀ {q : ℕ} {S : Set ℝ} {c : Cochain (Y × ℝ) q},
            c ∈ V (univ \ (K ×ˢ univ ∩ univ ×ˢ S)) → c ∈ V {x} := fun hc =>
          V_pt.2 (hc x ⟨trivial, fun h => hxK h.1.1⟩)
        exact V_pt.1 (sub_mem (sub_mem (sub_mem (V_pt.2 (h4 x ⟨trivial, fun h => hxK h.1⟩))
          (V_cut _ (V_pt.2 (hP x ⟨hxK, trivial⟩)))) (h10 hf2)) (h10 hg2))
    · have h11 : δ P ∈ V univ := V_sub (hpr hv.2) fun y _ => ⟨trivial, trivial⟩
      have := add_mem h3 (V_cut up h11)
      convert this using 1
      simp only [map_sub, δ_cut, hf1, hg1, sub_zero, e₁, P]
      abel
theorem thom_inj {K : Set Y} (hK : IsClosed K) {a : ℝ} (ha : 0 ≤ a) {v : Cochain Y k}
    (hv : v ∈ Cy univ K k)
    (h : cu (k + 1) θ (pull Prod.fst v) ∈ Ex univ (K ×ˢ Icc (-a) a) (k + 1)) : v ∈ Ex univ K k := by
  obtain ⟨w, hw, hw'⟩ := mem_Ex.1 h
  let P := pull (Prod.fst : Y × ℝ → Y) v
  have hpr : ∀ {q} {c : Cochain Y q} {O : Set Y}, c ∈ V O →
      pull Prod.fst c ∈ V (O ×ˢ (univ : Set ℝ)) := fun hc =>
    V_sub (V_pull hc isOpen_univ continuous_fst.continuousOn) fun y hy => ⟨trivial, hy.1⟩
  have h1 : cut up P - w ∈ Cy univ (K ×ˢ univ) k := by
    refine ⟨sub_mem (V_cut _ (V_sub (hpr hv.1) fun y hy =>
      ⟨⟨trivial, fun h => hy.2 ⟨h, trivial⟩⟩, trivial⟩))
      (V_sub hw fun y hy => ⟨trivial, fun h => hy.2 ⟨h.1, trivial⟩⟩), ?_⟩
    change δ (cut up P - w) ∈ V univ
    have := add_mem hw' (V_cut up (V_sub (hpr hv.2) fun y _ => ⟨trivial, trivial⟩) :
      cut up (δ P) ∈ V univ)
    convert this using 1
    rw [map_sub, δ_cut]; abel
  have h2 := hom hK h1 (-a - 1) (a + 1)
  have hsl : ∀ {q} {c : Cochain (Y × ℝ) q} {O : Set (Y × ℝ)} (t : ℝ), c ∈ V O → (∀ y, (y, t) ∈ O) →
      pull (fun y => (y, t)) c ∈ V univ := fun t hc hO =>
    V_sub (V_pull hc isOpen_univ (Continuous.continuousOn (by fun_prop)))
      fun y _ => ⟨trivial, hO y⟩
  have hc := cut_up P ha
  have h3 := hsl (a + 1) hc.2 fun y => ⟨trivial, by simp⟩
  have h4 := hsl (-a - 1) hc.1 fun y => ⟨trivial, by simp⟩
  have h5 := hsl (a + 1) hw fun y => ⟨trivial, fun h => by
    have := h.2.2; simp only at this; linarith⟩
  have h6 := hsl (-a - 1) hw fun y => ⟨trivial, fun h => by
    have := h.2.1; simp only at this; linarith⟩
  have := add_mem h2 (V_le_Ex univ K k (add_mem (add_mem h3 h5) (sub_mem h4 h6)))
  convert this using 1
  simp only [map_sub]
  change v = _ - (_ - _) + (v - _ + _ + _)
  abel
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {X Y : Type} {p q m n k : ℕ}
def one : Cochain X 0 := fun _ => 1
lemma cu_one (c : Cochain X p) : cu p one c = c := by
  funext s; simp only [cu_apply, one, one_mul, zero_add, ps_id]
lemma one_cu (c : Cochain X p) : cu p c one = c := by
  funext s; simp only [cu_apply, one, mul_one, ps_id]
lemma δ_const (γ : ℝ) : δ (fun _ => γ : Cochain X p) = fun _ => if Even p then 0 else γ := by
  funext s
  rw [δ_apply, ← Finset.sum_mul, Fin.sum_neg_one_pow]
  by_cases h : Even p <;> simp [h, parity_simps]
lemma δ_one : δ (one : Cochain X 0) = 0 :=
  (δ_const 1).trans (funext fun _ => if_pos (by simp))
noncomputable def ω : ∀ n, (Fin n → Cochain X 0) → Cochain X n
  | 0, _ => one
  | n + 1, a => cu (n + 1) (δ (a 0)) (ω n fun i => a i.succ)
lemma δ_ω : ∀ (n : ℕ) (a : Fin n → Cochain X 0), δ (ω n a) = 0
  | 0, _ => δ_one
  | n + 1, a => by rw [ω, δ_cu (by omega), δδ, δ_ω n]; simp
lemma pull_ω (g : Y → X) : ∀ (n : ℕ) (a : Fin n → Cochain X 0),
    pull g (ω n a) = ω n fun i => pull g (a i)
  | 0, _ => rfl
  | n + 1, a => by rw [ω, pull_cu, pull_ω g n, ω, δ_pull]
variable [TopologicalSpace X] [TopologicalSpace Y]
lemma V_ω {O : Set X} : ∀ {n : ℕ} {a : Fin n → Cochain X 0} (j : Fin n), δ (a j) ∈ V O → ω n a ∈ V O
  | 0, _, j, _ => j.elim0
  | n + 1, a, j, h => by
    rw [ω]
    refine Fin.cases (fun h => V_cul h _) (fun j h => V_cur _ (V_ω (a := fun i => a i.succ) j h)) j h
lemma Ex_sub {O O' S : Set X} (h : O' ⊆ O) : ∀ p, Ex O S p ≤ Ex O' S p
  | 0 => V_mono h
  | _ + 1 => sup_le_sup (V_mono h) (Submodule.map_mono (V_mono fun _ hx => ⟨h hx.1, hx.2⟩))
lemma cu_Ex_l {O O' S S' : Set X} (hm : m = p + q) {e : Cochain X p} (he : e ∈ Ex O S' p)
    {z : Cochain X q} (hz : δ z ∈ V O') (h : ∀ x ∈ O', Van z x ∨ x ∈ O ∧ (x ∉ S → x ∉ S')) :
    cu m e z ∈ Ex O' S m := by
  have key : ∀ {l} {c : Cochain X p}, c ∈ V O → cu l c z ∈ V O' := fun hc x hx =>
    V_pt.1 ((h x hx).elim (fun h => V_cur _ (V_pt.2 h)) fun h => V_cul (V_pt.2 (hc x h.1)) _)
  cases p with
  | zero => exact V_le_Ex _ _ _ (key he)
  | succ p =>
    obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨p + q, by omega⟩
    obtain ⟨b, hb, hb'⟩ := mem_Ex.1 he
    refine mem_Ex.2 ⟨cu m b z, fun x hx => V_pt.1 ((h x hx.1).elim (fun h => V_cur _ (V_pt.2 h))
      fun h => V_cul (V_pt.2 (hb x ⟨h.1, h.2 hx.2⟩)) _), ?_⟩
    have := sub_mem (key (l := m + 1) hb') (Submodule.smul_mem _ ((-1 : ℝ) ^ p)
      (V_cur (n := m + 1) b hz))
    convert this using 1
    rw [δ_cu (by omega), map_sub, LinearMap.sub_apply]; abel
lemma cu_Ex_r {O O' S S' : Set X} (hm : m = p + q) {e : Cochain X q} (he : e ∈ Ex O S' q)
    {z : Cochain X p} (hz : δ z ∈ V O') (h : ∀ x ∈ O', Van z x ∨ x ∈ O ∧ (x ∉ S → x ∉ S')) :
    cu m z e ∈ Ex O' S m := by
  have key : ∀ {l} {c : Cochain X q}, c ∈ V O → cu l z c ∈ V O' := fun hc x hx =>
    V_pt.1 ((h x hx).elim (fun h => V_cul (V_pt.2 h) _) fun h => V_cur _ (V_pt.2 (hc x h.1)))
  cases q with
  | zero => exact V_le_Ex _ _ _ (key he)
  | succ q =>
    obtain ⟨m, rfl⟩ : ∃ l, m = l + 1 := ⟨p + q, by omega⟩
    obtain ⟨b, hb, hb'⟩ := mem_Ex.1 he
    refine mem_Ex.2 ⟨(-1 : ℝ) ^ p • cu m z b, Submodule.smul_mem _ _ fun x hx =>
      V_pt.1 ((h x hx.1).elim (fun h => V_cul (V_pt.2 h) _)
      fun h => V_cur _ (V_pt.2 (hb x ⟨h.1, h.2 hx.2⟩))), ?_⟩
    have := sub_mem (key (l := m + 1) hb') (Submodule.smul_mem _ ((-1 : ℝ) ^ p)
      (V_cul (n := m + 1) hz b))
    convert this using 1
    have h2 : ((-1 : ℝ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
    rw [map_smul, δ_cu (by omega), map_sub, smul_add, smul_smul, h2, one_smul]; abel
lemma ω_diff {O : Set X} : ∀ (n : ℕ) (a a' : Fin n → Cochain X 0) (r κ : Fin n → ℝ) {S : Set X},
    (∀ x ∈ O, x ∉ S → ∀ i, Van (a i - r i • a' i - κ i • one) x ∨
      ∃ j ≠ i, Van (δ (a j)) x ∧ Van (δ (a' j)) x) → ω n a - (∏ i, r i) • ω n a' ∈ Ex O S n
  | 0, a, a', r, κ, S, h => by simp [ω]
  | n + 1, a, a', r, κ, S, h => by
    have h1 := ω_diff n (fun i => a i.succ) (fun i => a' i.succ) (fun i => r i.succ)
      (fun i => κ i.succ) (S := S ∪ {x | Van (δ (a 0)) x}) fun x hx hS i => by
        refine (h x hx (fun h => hS (Or.inl h)) i.succ).imp id ?_
        rintro ⟨j, hj, h1, h2⟩
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 by
          rintro rfl; exact hS (Or.inr h1))
        exact ⟨j, fun h => hj (h ▸ rfl), h1, h2⟩
    have h2 := cu_Ex_r (m := n + 1) (z := δ (a 0)) (S := S) (O' := O) (by omega) h1 (by simp)
      fun x hx => or_iff_not_imp_left.2 fun h => ⟨hx, fun hS hS' => hS'.elim hS h⟩
    have h3 : cu (n + 1) (δ (a 0) - r 0 • δ (a' 0)) (ω n fun i => a' i.succ) ∈ Ex O S (n + 1) := by
      refine mem_Ex.2 ⟨cu n (a 0 - r 0 • a' 0 - κ 0 • one) (ω n fun i => a' i.succ), fun x hx => ?_, ?_⟩
      · refine V_pt.1 ((h x hx.1 hx.2 0).elim (fun h => V_cul (V_pt.2 h) _) ?_)
        rintro ⟨j, hj, -, h2⟩
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
        exact V_cur _ (V_ω (a := fun i => a' i.succ) j (V_pt.2 h2))
      · rw [δ_cu (by omega), δ_ω]
        simp [δ_one]
    have h4 := add_mem h2 (Submodule.smul_mem _ (∏ i : Fin n, r i.succ) h3)
    convert h4 using 1
    rw [ω, ω, Fin.prod_univ_succ, map_sub, map_sub, map_smul, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_sub, smul_smul, mul_comm (r 0)]
    abel
abbrev po (f : X → ℝ) : Set X := {x | 0 < f x}
lemma chi_pos {f : X → ℝ} {N : Set X} (hN : IsOpen N) (hf : ContinuousOn f N) {x : X} (hx : x ∈ N)
    (h : 0 < f x) : Van (chi (po f) - one) x :=
  ⟨N ∩ f ⁻¹' Ioi 0, hf.isOpen_inter_preimage hN isOpen_Ioi, ⟨hx, h⟩, fun s _ hs => by
    rw [Pi.sub_apply, chi, cut_one (A := po f) (hs _).2]; exact sub_self _⟩
lemma chi_neg {f : X → ℝ} {N : Set X} (hN : IsOpen N) (hf : ContinuousOn f N) {x : X} (hx : x ∈ N)
    (h : f x < 0) : Van (chi (po f)) x :=
  ⟨N ∩ f ⁻¹' Iio 0, hf.isOpen_inter_preimage hN isOpen_Iio, ⟨hx, h⟩, fun s _ hs =>
    cut_zero (A := po f) (fun h => by
      have h1 : 0 < f (s (vtx 0)) := h
      have h2 : f (s (vtx 0)) < 0 := (hs (vtx 0)).2
      linarith) _⟩
lemma chi_ne {f : X → ℝ} {N : Set X} (hN : IsOpen N) (hf : ContinuousOn f N) {x : X} (hx : x ∈ N)
    (h : f x ≠ 0) : Van (δ (chi (po f))) x := by
  rcases lt_or_gt_of_ne h with h | h
  · exact V_pt.1 (V_δ (V_pt.2 (chi_neg hN hf hx h)))
  · have := V_δ (V_pt.2 (chi_pos hN hf hx h))
    rw [map_sub, δ_one, sub_zero] at this
    exact V_pt.1 this
lemma chi_same {f f' : X → ℝ} {N : Set X} (hN : IsOpen N) (hf : ContinuousOn f N)
    (hf' : ContinuousOn f' N) {x : X} (hx : x ∈ N) (h : 0 < f x * f' x) :
    Van (chi (po f) - (1 : ℝ) • chi (po f') - (0 : ℝ) • one) x := by
  rw [one_smul, zero_smul, sub_zero]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with h | h
  · have := sub_mem (V_pt.2 (chi_pos hN hf hx h.1)) (V_pt.2 (chi_pos hN hf' hx h.2))
    rw [sub_sub_sub_cancel_right] at this; exact V_pt.1 this
  · exact V_pt.1 (sub_mem (V_pt.2 (chi_neg hN hf hx h.1)) (V_pt.2 (chi_neg hN hf' hx h.2)))
noncomputable abbrev Ω (f : X → E n) : Cochain X n := ω n fun i => chi (po fun x => f x i)
lemma pull_Ω (g : Y → X) (f : X → E n) : pull g (Ω f) = Ω fun y => f (g y) := by
  rw [Ω, pull_ω]; rfl
lemma V_Ω {f : X → E n} {N : Set X} (hN : IsOpen N) (hf : ContinuousOn f N) :
    Ω f ∈ V (N \ {x | f x = 0}) := fun x hx => by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx.2
  exact V_pt.1 (V_ω j (V_pt.2 (chi_ne hN ((continuous_apply j).comp_continuousOn hf) hx.1 hj)))
lemma Ω_same {O S : Set X} (hO : IsOpen O) {f f' : X → E n} (hf : ContinuousOn f O)
    (hf' : ContinuousOn f' O) (h : ∀ x ∈ O, x ∉ S → ∃ j, 0 < f x j * f' x j) :
    Ω f - Ω f' ∈ Ex O S n := by
  have := ω_diff n (fun i => chi (po fun x => f x i)) (fun i => chi (po fun x => f' x i)) (fun _ => 1)
    (fun _ => 0) (O := O) (S := S) fun x hx hS i => by
      obtain ⟨j, hj⟩ := h x hx hS
      have h1 := (continuous_apply j).comp_continuousOn hf
      have h2 := (continuous_apply j).comp_continuousOn hf'
      by_cases hij : j = i
      · subst hij; exact Or.inl (chi_same hO h1 h2 hx hj)
      · exact Or.inr ⟨j, hij, chi_ne hO h1 hx (left_ne_zero_of_mul hj.ne'),
          chi_ne hO h2 hx (right_ne_zero_of_mul hj.ne')⟩
  simpa using this
noncomputable def sg (x : ℝ) : ℝ := x / |x|
lemma sg_mul (x y : ℝ) : sg (x * y) = sg x * sg y := by
  rw [sg, abs_mul, mul_div_mul_comm]; rfl
lemma sg_pos {x : ℝ} (h : 0 < x) : sg x = 1 := by rw [sg, abs_of_pos h, div_self h.ne']
open Matrix in
theorem Ω_lin (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) :
    Ω (fun x : E n => M *ᵥ x) - sg M.det • Ω (fun x : E n => x) ∈ Ex univ {0} n := by
  have hc : ∀ M : Matrix (Fin n) (Fin n) ℝ, Continuous fun x : E n => M *ᵥ x := fun M => by fun_prop
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero (fun M =>
    Ω (fun x : E n => M *ᵥ x) - sg M.det • Ω (fun x : E n => x) ∈ Ex univ {0} n) M hM
    (fun d hd => ?_) (fun t => ?_) (fun A B hA hB h1 h2 => ?_)
  · rw [det_diagonal] at hd ⊢
    have h1 : sg (∏ i, d i) = ∏ i, sg (d i) := by
      simp only [sg, Finset.prod_div_distrib, Finset.abs_prod]
    rw [h1]
    refine ω_diff n _ _ _ (fun i => if 0 < d i then 0 else 1) fun x _ hx i => ?_
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    have hdj : d j ≠ 0 := fun h => hd (Finset.prod_eq_zero (Finset.mem_univ j) h)
    have c1 : ∀ j, ContinuousOn (fun x : E n => (diagonal d *ᵥ x) j) univ := fun j =>
      ((continuous_apply j).comp (hc _)).continuousOn
    have c2 : ∀ j, ContinuousOn (fun x : E n => x j) univ := fun j => (continuous_apply j).continuousOn
    by_cases hij : j = i
    · subst hij
      left
      by_cases hd0 : 0 < d j
      · have h2 : (po fun x : E n => (diagonal d *ᵥ x) j) = po fun x : E n => x j := by
          ext x; simp [mulVec_diagonal, hd0]
        rw [h2, sg_pos hd0, if_pos hd0]
        simpa using V_pt.1 (zero_mem _)
      · have hd1 : d j < 0 := lt_of_le_of_ne (not_lt.1 hd0) hdj
        have h2 : sg (d j) = -1 := by rw [sg, abs_of_neg hd1, div_neg, div_self hdj]
        rw [h2, if_neg hd0, one_smul, neg_smul, one_smul, sub_neg_eq_add]
        rcases lt_or_gt_of_ne hj with h | h
        · have := add_mem (V_pt.2 (chi_pos isOpen_univ (c1 j) (mem_univ x)
            (by rw [mulVec_diagonal]; exact mul_pos_of_neg_of_neg hd1 h)))
            (V_pt.2 (chi_neg isOpen_univ (c2 j) (mem_univ x) h))
          refine V_pt.1 ?_
          convert this using 1; abel
        · have := add_mem (V_pt.2 (chi_neg isOpen_univ (c1 j) (mem_univ x)
            (by rw [mulVec_diagonal]; exact mul_neg_of_neg_of_pos hd1 h)))
            (V_pt.2 (chi_pos isOpen_univ (c2 j) (mem_univ x) h))
          refine V_pt.1 ?_
          convert this using 1; abel
    · exact Or.inr ⟨j, hij, chi_ne isOpen_univ (c1 j) (mem_univ x)
        (by rw [mulVec_diagonal]; exact mul_ne_zero hdj hj), chi_ne isOpen_univ (c2 j) (mem_univ x) hj⟩
  · rw [TransvectionStruct.det, sg_pos one_pos, one_smul]
    have ht : ∀ (x : E n) i, (t.toMatrix *ᵥ x) i = x i + if i = t.i then t.c * x t.j else 0 := by
      intro x i
      rw [TransvectionStruct.toMatrix, transvection, add_mulVec, one_mulVec, Pi.add_apply]
      congr 1
      simp only [mulVec, dotProduct, single_apply, ite_and, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      by_cases h : i = t.i
      · subst h; simp
      · simp [h, Ne.symm h]
    refine Ω_same isOpen_univ (hc _).continuousOn continuous_id.continuousOn fun x _ hx => ?_
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    by_cases h1 : ∃ j ≠ t.i, x j ≠ 0
    · obtain ⟨j, hj, hj'⟩ := h1
      exact ⟨j, by rw [ht, if_neg hj, add_zero]; exact mul_self_pos.2 hj'⟩
    · push Not at h1
      have h2 : j = t.i := by by_contra h; exact hj (h1 j h)
      exact ⟨j, by rw [ht, h1 t.j t.hij.symm, mul_zero, ite_self, add_zero]; exact mul_self_pos.2 hj⟩
  · rw [det_mul, sg_mul]
    have hB0 : ∀ x, B *ᵥ x = 0 → x = 0 := fun x hx => by
      by_contra h
      exact hB (exists_mulVec_eq_zero_iff.1 ⟨x, h, hx⟩)
    have h3 := Ex_pull (g := fun x : E n => B *ᵥ x) (O' := univ) (S' := {0}) (O := univ)
      (S := {0}) isOpen_univ (hc B).continuousOn (fun _ _ => trivial) (fun x hx => hB0 x hx.2) h1
    rw [map_sub, map_smul, pull_Ω, pull_Ω] at h3
    have h4 := add_mem h3 (Submodule.smul_mem _ (sg A.det) h2)
    convert h4 using 1
    simp only [mulVec_mulVec, smul_sub, smul_smul]
    abel
theorem Ω_diff {G : E n → E n} {O : Set (E n)} (hO : IsOpen O) {x₀ : E n} (hx : x₀ ∈ O)
    (hG : ContinuousOn G O) (h0 : G x₀ = 0) {L : E n →L[ℝ] E n} (hL : HasFDerivAt G L x₀)
    (hdet : 0 < LinearMap.det L.toLinearMap) :
    ∃ O' ⊆ O, IsOpen O' ∧ x₀ ∈ O' ∧ Ω G - Ω (fun x => x - x₀) ∈ Ex O' {x₀} n := by
  obtain ⟨c, hc, hcL⟩ : ∃ c > 0, ∀ v, c * ‖v‖ ≤ ‖L v‖ := by
    have h1 : Function.Injective L.toLinearMap :=
      (LinearMap.equivOfDetNeZero L.toLinearMap hdet.ne').injective
    obtain ⟨K, hK, h2⟩ := (LinearMap.injective_iff_antilipschitz L.toLinearMap).1 h1
    refine ⟨(K : ℝ)⁻¹, by positivity, fun v => ?_⟩
    have := h2.le_mul_dist v 0
    rw [map_zero, dist_zero_right, dist_zero_right] at this
    rw [inv_mul_le_iff₀ (by positivity)]; exact this
  have h1 := (hasFDerivAt_iff_isLittleO.1 hL).def (half_pos hc)
  obtain ⟨O₁, hO₁, hO₁', hx₁⟩ := eventually_nhds_iff.1 h1
  refine ⟨O ∩ O₁, inter_subset_left, hO.inter hO₁', ⟨hx, hx₁⟩, ?_⟩
  have h2 : Ω G - Ω (fun x => L (x - x₀)) ∈ Ex (O ∩ O₁) {x₀} n := by
    refine Ω_same (hO.inter hO₁') (hG.mono inter_subset_left)
      (Continuous.continuousOn (by fun_prop)) fun x hx hS => ?_
    have hv : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hS)
    have h3 := hcL (x - x₀)
    have : Nonempty (Fin n) := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hS (Subsingleton.elim _ _)
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖L (x - x₀) j‖) Finset.univ_nonempty
    have h4 : ‖L (x - x₀)‖ ≤ |L (x - x₀) j| :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => hj i (Finset.mem_univ i)
    have h5 := (norm_le_pi_norm (G x - G x₀ - L (x - x₀)) j).trans (hO₁ x hx.2)
    rw [h0, sub_zero, Pi.sub_apply, Real.norm_eq_abs] at h5
    refine ⟨j, ?_⟩
    have h6 : c * ‖x - x₀‖ ≤ |L (x - x₀) j| := h3.trans h4
    have h7 : 0 < c * ‖x - x₀‖ := by positivity
    rcases abs_cases (L (x - x₀) j) with h | h <;> rcases abs_le.1 h5 with ⟨h8, h9⟩
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have h3 := Ω_lin (LinearMap.toMatrix' L.toLinearMap) (by rw [LinearMap.det_toMatrix']; exact hdet.ne')
  rw [LinearMap.det_toMatrix', sg_pos hdet, one_smul] at h3
  have h4 := Ex_pull (g := fun x : E n => x - x₀) (O' := O ∩ O₁) (S' := {x₀}) (O := univ) (S := {0})
    (hO.inter hO₁') (Continuous.continuousOn (by fun_prop)) (fun _ _ => trivial) (fun x hx => sub_eq_zero.1 hx.2) h3
  rw [map_sub, pull_Ω, pull_Ω] at h4
  have h5 := add_mem h2 h4
  convert h5 using 1
  have : ∀ v, (LinearMap.toMatrix' L.toLinearMap).mulVec v = L v := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
  simp only [this]
  abel
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {X Y : Type} {p q m n k : ℕ}
lemma fsep {C : Type*} [AddCommGroup C] [Module ℝ C] (U : Submodule ℝ C) {x : C} (hx : x ∉ U) :
    ∃ f : C →ₗ[ℝ] ℝ, (∀ u ∈ U, f u = 0) ∧ f x = 1 := by
  obtain ⟨f, h1, h2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨(f x)⁻¹ • f, fun u hu => ?_, by simp [h1]⟩
  have : f u ∈ U.map f := ⟨u, hu, rfl⟩
  rw [h2, Submodule.mem_bot] at this
  simp [this]
section
variable [TopologicalSpace X]
lemma const_Ex (x₀ : X) (γ : ℝ) (h : (fun _ => γ : Cochain X (k + 1)) ∈ Cy univ univ (k + 1)) :
    (fun _ => γ : Cochain X (k + 1)) ∈ Ex univ univ (k + 1) := by
  by_cases hk : Even k
  · have h1 : δ (fun _ => γ : Cochain X (k + 1)) = fun _ => γ := by
      rw [δ_const]; simp [hk, parity_simps]
    have h2 := h.2
    change δ _ ∈ V univ at h2
    rw [h1] at h2
    obtain ⟨U, _, hU, h3⟩ := h2 x₀ trivial
    have h4 : γ = 0 := h3 (fun _ => x₀) continuous_const fun _ => hU
    rw [h4]; exact zero_mem _
  · refine mem_Ex.2 ⟨fun _ => γ, fun x hx => absurd trivial hx.2, ?_⟩
    rw [δ_const, if_neg hk, sub_self]; exact zero_mem _
lemma contr {c : Cochain (E n) p} (hc : c ∈ Cy univ univ p) :
    c - (fun _ => c fun _ => 0) ∈ Ex univ univ p := by
  have := hom_map (F := fun y : E n × ℝ => y.2 • y.1) (S := univ) (K := univ) (by fun_prop)
    isClosed_univ (fun _ _ _ => trivial) hc 0 1
  simp only [one_smul, zero_smul] at this
  exact this
lemma contr_pos {c : Cochain (E n) (k + 1)} (hc : c ∈ Cy univ univ (k + 1)) :
    c ∈ Ex univ univ (k + 1) := by
  have h1 := contr hc
  have h2 := const_Ex (0 : E n) (c fun _ => 0) (by
    have := sub_mem hc (Ex_le_Cy _ _ _ h1)
    rwa [sub_sub_cancel] at this)
  have := add_mem h1 h2
  rwa [sub_add_cancel] at this
end
def bx (n : ℕ) (a : ℝ) : Set (E n) := {x | ∀ i, x i ∈ Icc (-a) a}
lemma bx_closed (n : ℕ) (a : ℝ) : IsClosed (bx n a) := by
  simp only [bx, setOf_forall]
  exact isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)
lemma bx_mono {a b : ℝ} (h : a ≤ b) : bx n a ⊆ bx n b := fun _ hx i =>
  ⟨by linarith [(hx i).1], (hx i).2.trans h⟩
lemma bx_zero {a : ℝ} : bx 0 a = univ := eq_univ_of_forall fun _ i => i.elim0
noncomputable def ωq (n q : ℕ) : Cochain (E n) q :=
  if h : n = q then h ▸ Ω (fun x : E n => x) else 0
lemma ωq_self (n : ℕ) : ωq n n = Ω (fun x : E n => x) := by simp [ωq]
abbrev glu (y : E n × ℝ) : E (n + 1) := Fin.cons y.2 y.1
abbrev spl (x : E (n + 1)) : E n × ℝ := (Fin.tail x, x 0)
lemma pull_glu : pull glu (Ω fun x : E (n + 1) => x) =
    cu (n + 1) θ (pull Prod.fst (Ω fun x : E n => x)) := by
  rw [Ω, pull_ω, pull_Ω]; rfl
lemma pull_ωq : pull glu (ωq (n + 1) (k + 1)) = cu (k + 1) θ (pull Prod.fst (ωq n k)) := by
  by_cases h : n = k
  · subst h; rw [ωq_self, ωq_self, pull_glu]
  · simp [ωq, h]
lemma cont_glu : Continuous (glu : E n × ℝ → E (n + 1)) :=
  continuous_pi fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [glu] using continuous_snd
    · change Continuous fun y : E n × ℝ => y.1 i; fun_prop
lemma cont_spl : Continuous (spl : E (n + 1) → E n × ℝ) :=
  (continuous_pi fun i => continuous_apply _).prodMk (continuous_apply 0)
lemma glu_spl (x : E (n + 1)) : glu (spl x) = x := Fin.cons_self_tail x
lemma glu_bx {a : ℝ} {y : E n × ℝ} : glu y ∈ bx (n + 1) a ↔ y ∈ bx n a ×ˢ Icc (-a) a := by
  constructor
  · exact fun h => ⟨fun i => by simpa [glu] using h i.succ, by simpa [glu] using h 0⟩
  · intro h i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [glu] using h.2
    · simpa [glu] using h.1 i
lemma θ_off {x : Y × ℝ} [TopologicalSpace Y] (h : x.2 ≠ 0) : Van θ x :=
  chi_ne (f := Prod.snd) isOpen_univ continuous_snd.continuousOn trivial h
theorem box : ∀ (n q : ℕ) (a : ℝ), 0 ≤ a → ∀ z : Cochain (E n) q, z ∈ Cy univ (bx n a) q →
    ∃ a' ≥ 0, ∃ r : ℝ, z - r • ωq n q ∈ Ex univ (bx n a') q := by
  intro n
  induction n with
  | zero =>
    intro q a _ z hz
    rw [bx_zero] at hz
    refine ⟨0, le_rfl, z fun _ => 0, ?_⟩
    rw [bx_zero]
    cases q with
    | zero =>
      have : (z fun _ => 0) • ωq 0 0 = fun _ => z fun _ => 0 := by
        rw [ωq_self]; funext s; simp [ω, one]
      rw [this]; exact contr hz
    | succ q => simpa [ωq] using contr_pos hz
  | succ n ih =>
    intro q a ha z hz
    have h1 : pull glu z ∈ Cy univ (bx n a ×ˢ Icc (-a) a) q :=
      Cy_pull (O := univ) (S := bx (n + 1) a) isOpen_univ cont_glu.continuousOn (fun _ _ => trivial)
        (fun y hy => glu_bx.1 hy.2) hz
    have h2 := thom_surj (bx_closed n a) ha h1
    have h3 : pull spl (pull glu z) = z := by
      funext s; change z _ = _; congr 1; funext t; exact glu_spl _
    have back : ∀ {a' : ℝ} {c : Cochain (E n × ℝ) q}, c ∈ Ex univ (bx n a' ×ˢ Icc (-a') a') q →
        pull spl c ∈ Ex univ (bx (n + 1) a') q := fun {a' c} hc =>
      Ex_pull (O := univ) (S := bx n a' ×ˢ Icc (-a') a') isOpen_univ cont_spl.continuousOn
        (fun _ _ => trivial) (fun x hx => by rw [← glu_spl x]; exact glu_bx.2 hx.2) hc
    cases q with
    | zero =>
      refine ⟨a, ha, 0, ?_⟩
      rw [zero_smul, sub_zero, ← h3]
      exact back h2
    | succ k =>
      obtain ⟨v, hv, a₁, ha₁, h4⟩ := h2
      obtain ⟨a₂, ha₂, r, h5⟩ := ih k a ha v hv
      refine ⟨max a₁ (max a a₂), le_max_of_le_left ha₁, r, ?_⟩
      have hA : a₁ ≤ max a₁ (max a a₂) := le_max_left _ _
      have hB : a₂ ≤ max a₁ (max a a₂) := (le_max_right _ _).trans (le_max_right _ _)
      have hC : a ≤ max a₁ (max a a₂) := (le_max_left _ _).trans (le_max_right _ _)
      have h6 := Ex_pull (g := (Prod.fst : E n × ℝ → E n)) (O' := univ) (S' := bx n a₂ ×ˢ univ)
        (O := univ) (S := bx n a₂) isOpen_univ continuous_fst.continuousOn (fun _ _ => trivial)
        (fun x hx => ⟨hx.2, trivial⟩) h5
      have h7 := cu_Ex_r (m := k + 1) (z := (θ : Cochain (E n × ℝ) 1)) (O' := univ)
        (S := bx n a₂ ×ˢ Icc (-a₂) a₂) (by omega) h6 (by simp) fun x _ => by
          by_cases hx : x.2 = 0
          · exact Or.inr ⟨trivial, fun h h' => h ⟨h'.1, by rw [hx]; exact ⟨by linarith, ha₂⟩⟩⟩
          · exact Or.inl (θ_off hx)
      have h8 : ∀ {b c : ℝ}, b ≤ c → bx n a ×ˢ Icc (-b) b ⊆ bx n a ×ˢ Icc (-c) c := fun h =>
        prod_mono_right (Icc_subset_Icc (by linarith) h)
      have h9 := add_mem (Ex_mono (S' := bx n (max a₁ (max a a₂)) ×ˢ
          Icc (-(max a₁ (max a a₂))) (max a₁ (max a a₂)))
          (fun x hx => ⟨bx_mono hC hx.2.1, (h8 hA hx.2).2⟩) _ h4)
        (Ex_mono (S' := bx n (max a₁ (max a a₂)) ×ˢ
          Icc (-(max a₁ (max a a₂))) (max a₁ (max a a₂))) (fun x hx => ⟨bx_mono hB hx.2.1, Icc_subset_Icc (by linarith) hB hx.2.2⟩) _ h7)
      have h10 := back h9
      convert h10 using 1
      rw [map_sub, map_smul, map_sub, map_smul, ← pull_ωq, sub_add_sub_cancel, map_sub, map_smul, h3]
      congr 2
      funext s; symm; change ωq _ _ _ = _; congr 1; funext t; exact glu_spl _
theorem Ω_ne : ∀ (n : ℕ) (a : ℝ), 0 ≤ a → Ω (fun x : E n => x) ∉ Ex univ (bx n a) n := by
  intro n
  induction n with
  | zero =>
    intro a _ h
    obtain ⟨U, _, hU, h1⟩ := (h : _ ∈ V univ) 0 trivial
    exact one_ne_zero (h1 (fun _ => 0) continuous_const fun _ => hU : (1 : ℝ) = 0)
  | succ n ih =>
    intro a ha h
    refine ih a ha (thom_inj (bx_closed n a) ha ⟨?_, ?_⟩ ?_)
    · refine V_sub (V_Ω isOpen_univ continuous_id.continuousOn) fun x hx => ⟨trivial, fun h => hx.2 ?_⟩
      rw [show x = 0 from h]; exact fun i => ⟨by simpa using ha, by simpa using ha⟩
    · change δ _ ∈ V univ; rw [δ_ω]; exact zero_mem _
    · rw [← pull_glu]
      exact Ex_pull (O := univ) (S := bx (n + 1) a) isOpen_univ cont_glu.continuousOn
        (fun _ _ => trivial) (fun y hy => glu_bx.1 hy.2) h
theorem exists_Λ (n : ℕ) : ∃ Λ : Cochain (E n) n →ₗ[ℝ] ℝ,
    (∀ a, ∀ c ∈ Ex univ (bx n a) n, Λ c = 0) ∧ Λ (Ω fun x : E n => x) = 1 := by
  have hd : Directed (· ≤ ·) fun m : ℕ => Ex univ (bx n m) n := fun i j =>
    ⟨max i j, Ex_mono (fun x hx => bx_mono (by exact_mod_cast le_max_left i j) hx.2) _,
      Ex_mono (fun x hx => bx_mono (by exact_mod_cast le_max_right i j) hx.2) _⟩
  obtain ⟨f, h1, h2⟩ := fsep (⨆ m : ℕ, Ex univ (bx n m) n) (x := Ω fun x : E n => x) fun h => by
    obtain ⟨m, hm⟩ := (Submodule.mem_iSup_of_directed _ hd).1 h
    exact Ω_ne n m m.cast_nonneg hm
  refine ⟨f, fun a c hc => h1 c ?_, h2⟩
  obtain ⟨m, hm⟩ := exists_nat_ge a
  exact (Submodule.mem_iSup_of_directed _ hd).2 ⟨m, Ex_mono (fun x hx => bx_mono hm hx.2) _ hc⟩
lemma Ω_move (y₀ : E n) {a : ℝ} (ha : ∀ i, |y₀ i| ≤ a) :
    Ω (fun x : E n => x - y₀) - Ω (fun x : E n => x) ∈ Ex univ (bx n a) n :=
  Ω_same isOpen_univ (Continuous.continuousOn (by fun_prop)) continuous_id.continuousOn
    fun x _ hx => by
      obtain ⟨j, hj⟩ := not_forall.1 hx
      have h2 : a < |x j| := by by_contra h; exact hj (abs_le.1 (not_lt.1 h))
      refine ⟨j, ?_⟩
      have h1 := abs_le.1 (ha j)
      rw [Pi.sub_apply]
      rcases abs_cases (x j) with h | h
      · exact mul_pos (by linarith) (by linarith [abs_nonneg (y₀ j), ha j])
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {M X : Type} {p q m n k : ℕ}
section
variable [TopologicalSpace X]
lemma V_cut_int (A : Set X) (c : Cochain X p) : cut Aᶜ c ∈ V (interior A) :=
  V_sub (V_cut_compl Aᶜ c) fun x hx => by rwa [closure_compl, compl_compl]
lemma glob {O S A : Set X} (hS : S ⊆ interior A) (hA : closure A ⊆ O) {z : Cochain X q}
    (hz : z ∈ V (univ \ O)) (h : z ∈ Ex O S q) : z ∈ Ex univ S q := by
  have hu : ∀ {c : Cochain X q}, c ∈ V O → c ∈ V (univ \ O) → c ∈ V univ := fun h h' =>
    V_sub (V_union h h') fun x _ => by by_cases hx : x ∈ O <;> simp [hx]
  cases q with
  | zero => exact hu h hz
  | succ q =>
    obtain ⟨b, hb, hb'⟩ := mem_Ex.1 h
    have h1 : cut A b ∈ V (univ \ S) := fun x hx => by
      by_cases h : x ∈ closure A
      · exact V_cut A hb x ⟨hA h, hx.2⟩
      · exact V_cut_compl A b x h
    have h2 : cut Aᶜ b ∈ V O := fun x hx => by
      by_cases h : x ∈ S
      · exact V_cut_int A b x (hS h)
      · exact V_cut _ hb x ⟨hx, h⟩
    refine mem_Ex.2 ⟨cut A b, h1, hu ?_ (sub_mem hz (V_δ (V_sub h1 fun x hx =>
      ⟨trivial, fun h => hx.2 (hA (subset_closure (interior_subset (hS h))))⟩)))⟩
    have := add_mem hb' (V_δ h2)
    convert this using 1
    have h3 := congrArg δ (cut_compl A b)
    rw [map_add] at h3; rw [← h3]; abel
lemma Ω_congr {O : Set X} (hO : IsOpen O) {f f' : X → E n} (h : ∀ x ∈ O, f x = f' x) :
    Ω f - Ω f' ∈ V O := V_one hO fun s hs => by
  have h1 : ∀ f : X → E n, Ω f = pull f (Ω fun x : E n => x) := fun f =>
    (pull_Ω f fun x : E n => x).symm
  rw [h1 f, h1 f', Pi.sub_apply, sub_eq_zero]
  exact congrArg _ (funext fun t => h _ (hs t))
structure Cell (O : Set X) (φ : X → E n) (ψ : E n → X) : Prop where
  op : IsOpen O
  cφ : ContinuousOn φ O
  cψ : Continuous ψ
  mem : ∀ y, ψ y ∈ O
  l : ∀ y, φ (ψ y) = y
  r : ∀ x ∈ O, ψ (φ x) = x
variable {O : Set X} {φ : X → E n} {ψ : E n → X}
lemma Cell.pp (h : Cell O φ ψ) (w : Cochain X q) : w - pull φ (pull ψ w) ∈ V O :=
  V_one h.op fun s hs => by
    rw [Pi.sub_apply, sub_eq_zero]
    exact congrArg _ (funext fun t => (h.r _ (hs t)).symm)
lemma supp_closed (b : Cochain X q) : IsClosed {x | ¬ Van b x} := by
  obtain ⟨O, hO, h1, h2⟩ := V_open (c := b)
  have : {x | ¬ Van b x} = Oᶜ := by ext x; exact not_congr ⟨h2 x, h1 x⟩
  rw [this]; exact hO.isClosed_compl
lemma Cell.supp [CompactSpace X] (h : Cell O φ ψ) {b : Cochain X q} (hb : b ∈ V (univ \ O)) :
    ∃ a ≥ 0, pull ψ b ∈ V (univ \ bx n a) := by
  have h1 : IsCompact {x | ¬ Van b x} := (supp_closed b).isCompact
  have h2 : {x | ¬ Van b x} ⊆ O := fun x hx => by by_contra h; exact hx (hb x ⟨trivial, h⟩)
  obtain ⟨C, hC⟩ := (h1.image_of_continuousOn (h.cφ.mono h2)).isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right _ _, V_sub (V_pull (O := {x | Van b x}) (fun x hx => hx) isOpen_univ
    h.cψ.continuousOn) fun y hy => ⟨trivial, ?_⟩⟩
  by_contra h3
  have h4 := hC _ ⟨ψ y, h3, rfl⟩
  rw [h.l] at h4
  exact hy.2 fun i => abs_le.1 (((norm_le_pi_norm y i).trans h4).trans (le_max_left _ _))
lemma Cell.push [CompactSpace X] (h : Cell O φ ψ) {z : Cochain X q} (hz : z ∈ Ex univ O q) :
    ∃ a ≥ 0, pull ψ z ∈ Ex univ (bx n a) q := by
  have h1 : ∀ {q} {c : Cochain X q}, c ∈ V univ → pull ψ c ∈ V univ := fun hc =>
    V_sub (V_pull hc isOpen_univ h.cψ.continuousOn) fun _ _ => ⟨trivial, trivial⟩
  cases q with
  | zero => exact ⟨0, le_rfl, h1 hz⟩
  | succ q =>
    obtain ⟨b, hb, hb'⟩ := mem_Ex.1 hz
    obtain ⟨a, ha, h2⟩ := h.supp hb
    exact ⟨a, ha, mem_Ex.2 ⟨_, h2, h1 hb'⟩⟩
lemma Cell.back [CompactSpace X] [T2Space X] (h : Cell O φ ψ) {w : Cochain X q}
    (hw : w ∈ V (univ \ O)) {a : ℝ} (h1 : pull ψ w ∈ Ex univ (bx n a) q) : w ∈ Ex univ O q := by
  have hc : IsCompact (bx n (a + 1)) := by
    have : bx n (a + 1) = univ.pi fun _ => Icc (-(a + 1)) (a + 1) := by
      ext x; exact ⟨fun h i _ => h i, fun h i => h i trivial⟩
    rw [this]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have h2 : ψ '' bx n (a + 1) ⊆ O := by rintro _ ⟨y, -, rfl⟩; exact h.mem y
  have h3 : IsClosed (ψ '' bx n (a + 1)) := (hc.image h.cψ).isClosed
  have h4 := Ex_pull (O := univ) (S := bx n a) (O' := O) (S' := O ∩ φ ⁻¹' bx n a) h.op h.cφ
    (fun _ _ => trivial) (fun x hx => hx) h1
  have h5 := add_mem (V_le_Ex O (O ∩ φ ⁻¹' bx n a) q (h.pp w)) h4
  rw [sub_add_cancel] at h5
  refine Ex_mono (S := O ∩ φ ⁻¹' bx n a) (fun x hx => hx.2.1) _
    (glob (A := ψ '' bx n (a + 1)) ?_ (h3.closure_eq.trans_subset h2) hw h5)
  have h6 : IsOpen {y : E n | ∀ i, y i ∈ Ioo (-(a + 1)) (a + 1)} := by
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  refine (interior_maximal ?_ (h.cφ.isOpen_inter_preimage h.op h6)).trans' ?_
  · exact fun x hx => ⟨φ x, fun i => ⟨(hx.2 i).1.le, (hx.2 i).2.le⟩, h.r x hx.1⟩
  · exact fun x hx => ⟨hx.1, fun i => ⟨by linarith [(hx.2 i).1], by linarith [(hx.2 i).2]⟩⟩
lemma Cell.H_pos (h : Cell O φ ψ) {c : Cochain X (k + 1)} (hc : c ∈ Cy O univ (k + 1)) :
    c ∈ Ex O univ (k + 1) := by
  have h1 := contr_pos (Cy_pull (O' := univ) (S' := univ) isOpen_univ h.cψ.continuousOn
    (fun y _ => h.mem y) (fun _ _ => trivial) hc)
  have h2 := Ex_pull (O := univ) (S := univ) (O' := O) (S' := univ) h.op h.cφ (fun _ _ => trivial)
    (fun _ _ => trivial) h1
  have := add_mem (V_le_Ex O univ _ (h.pp c)) h2
  rwa [sub_add_cancel] at this
lemma Cell.H_zero (h : Cell O φ ψ) {c : Cochain X 0} (hc : c ∈ Cy O univ 0) :
    ∃ γ : ℝ, c - γ • one ∈ V O := by
  have h1 := contr (Cy_pull (O' := univ) (S' := univ) isOpen_univ h.cψ.continuousOn
    (fun y _ => h.mem y) (fun _ _ => trivial) hc)
  have h2 := V_pull (c := _) h1 h.op h.cφ
  refine ⟨pull ψ c fun _ => 0, ?_⟩
  have := add_mem (h.pp c) (V_sub h2 fun x hx => ⟨hx, trivial⟩)
  convert this using 1
  rw [map_sub, sub_add_sub_cancel]
  congr 1
  funext s; exact mul_one _
end
variable [TopologicalSpace M] [ChartedSpace (E n) M]
def Pt (x : M) (w : Cochain M n) : Prop := w ∈ V (univ \ {x}) ∧ ∃ O', IsOpen O' ∧ x ∈ O' ∧
  w - Ω (fun y => chartAt (E n) x y - chartAt (E n) x x) ∈ Ex O' {x} n
lemma nhd [CompactSpace M] [T2Space M] {O : Set M} (hO : IsOpen O) {x : M} (hx : x ∈ O) :
    ∃ A : Set M, {x} ⊆ interior A ∧ closure A ⊆ O := by
  obtain ⟨A, h1, h2, h3⟩ := exists_mem_nhds_isClosed_subset (hO.mem_nhds hx)
  exact ⟨A, singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 h1), h2.closure_eq.trans_subset h3⟩
lemma Pt.uniq [CompactSpace M] [T2Space M] {x : M} {w w' : Cochain M n} (h : Pt x w)
    (h' : Pt x w') : w - w' ∈ Ex univ {x} n := by
  obtain ⟨h1, O, hO, hx, h2⟩ := h
  obtain ⟨h1', O', hO', hx', h2'⟩ := h'
  obtain ⟨A, hA, hA'⟩ := nhd (hO.inter hO') ⟨hx, hx'⟩
  refine glob hA hA' (V_sub (sub_mem h1 h1') fun y hy => ⟨trivial, fun h => hy.2 ?_⟩) ?_
  · rw [mem_singleton_iff.1 h]; exact ⟨hx, hx'⟩
  · have := sub_mem (Ex_sub inter_subset_left _ h2) (Ex_sub inter_subset_right _ h2')
    rwa [sub_sub_sub_cancel_right] at this
lemma Pt.exists [CompactSpace M] [T2Space M] (x : M) : ∃ w : Cochain M n, Pt x w := by
  obtain ⟨A, hA, hA'⟩ := nhd (chartAt (E n) x).open_source (mem_chart_source _ x)
  let f : M → E n := fun y => chartAt (E n) x y - chartAt (E n) x x
  have hf : ContinuousOn f (chartAt (E n) x).source :=
    (chartAt (E n) x).continuousOn.sub continuousOn_const
  refine ⟨cut A (Ω f), V_cut' (V_sub (V_Ω (chartAt (E n) x).open_source hf) fun y hy =>
    ⟨hA' hy.2, fun h => hy.1.2 ?_⟩), interior A, isOpen_interior, hA rfl, V_le_Ex _ _ _ ?_⟩
  · exact (chartAt (E n) x).injOn (hA' hy.2) (mem_chart_source _ x) (sub_eq_zero.1 h)
  · have := neg_mem (V_cut_int A (Ω f))
    convert this using 1
    conv_lhs => rw [← cut_compl A (Ω f)]
    simp only [cut_compl]
    rw [← sub_eq_zero]
    have h1 := cut_compl A (Ω f)
    rw [sub_neg_eq_add, sub_add_eq_add_sub, h1, sub_self]
lemma chart_change (ha : PositiveAtlas n M) {x b : M} (hx : x ∈ (chartAt (E n) b).source) :
    ∃ O', IsOpen O' ∧ x ∈ O' ∧ Ω (fun y => chartAt (E n) b y - chartAt (E n) b x) -
      Ω (fun y => chartAt (E n) x y - chartAt (E n) x x) ∈ Ex O' {x} n := by
  let e := chartAt (E n) x
  let e' := chartAt (E n) b
  have hx' : x ∈ e.source := mem_chart_source _ x
  have h1 : IsOpen (e.target ∩ e.symm ⁻¹' e'.source) :=
    e.symm.continuousOn.isOpen_inter_preimage e.open_target e'.open_source
  have h2 : ContinuousOn (fun z => e' (e.symm z) - e' x) (e.target ∩ e.symm ⁻¹' e'.source) :=
    (e'.continuousOn.comp (e.symm.continuousOn.mono inter_subset_left) fun z hz => hz.2).sub
      continuousOn_const
  have hd : 0 < LinearMap.det (fderiv ℝ (fun z => e' (e.symm z)) (e x)).toLinearMap := ha x b x hx' hx
  have h3 : DifferentiableAt ℝ (fun z => e' (e.symm z)) (e x) := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at hd
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h (hasFDerivAt_of_subsingleton _ _).differentiableAt
    · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      simp [LinearMap.det_zero] at hd
  obtain ⟨O₁, h4, h5, h6, h7⟩ := Ω_diff h1 (x₀ := e x) ⟨e.map_source hx', by
    rw [mem_preimage, e.left_inv hx']; exact hx⟩ h2 (by rw [e.left_inv hx', sub_self])
    (h3.hasFDerivAt.sub_const (e' x)) hd
  have h8 : IsOpen (e.source ∩ e ⁻¹' O₁) := e.continuousOn.isOpen_inter_preimage e.open_source h5
  refine ⟨_, h8, ⟨hx', h6⟩, ?_⟩
  have h9 := Ex_pull (O := O₁) (S := {e x}) (O' := e.source ∩ e ⁻¹' O₁) (S' := {x}) h8 (e.continuousOn.mono inter_subset_left)
    (fun y hy => hy.2) (fun y hy => e.injOn hy.1.1 hx' hy.2) h7
  rw [map_sub, pull_Ω, pull_Ω] at h9
  have h10 := add_mem (V_le_Ex _ {x} n (Ω_congr h8 (f := fun y => e' y - e' x)
    (f' := fun y => e' (e.symm (e y)) - e' x) fun y hy => by rw [e.left_inv hy.1])) h9
  rwa [sub_add_sub_cancel] at h10
structure PA (n : ℕ) [ChartedSpace (E n) M] (O : Set M) : Prop where
  top : ∀ q, n < q → Cy univ O q ≤ Ex univ O q
  span : Cy univ O n ≤ Ex univ O n ⊔ Submodule.span ℝ {w | ∃ x ∈ O, Pt x w}
  ex : ∃ lam : Cochain M n →ₗ[ℝ] ℝ, (∀ c ∈ Ex univ O n, lam c = 0) ∧
    ∀ x ∈ O, ∀ w, Pt x w → lam w = 1
structure OCell (O : Set M) (φ : M → E n) (ψ : E n → M) : Prop extends Cell O φ ψ where
  nrm : ∀ x ∈ O, ∀ w, Pt x w → ∃ a, pull ψ w - Ω (fun y : E n => y) ∈ Ex univ (bx n a) n
variable [CompactSpace M] [T2Space M]
lemma OCell.span {O : Set M} {φ : M → E n} {ψ : E n → M} (h : OCell O φ ψ) {z : Cochain M n}
    (hz : z ∈ Cy univ O n) {x : M} (hx : x ∈ O) {w : Cochain M n} (hw : Pt x w) :
    ∃ r : ℝ, z - r • w ∈ Ex univ O n := by
  obtain ⟨a, ha, h1⟩ := h.supp hz.1
  obtain ⟨a₁, ha₁, r, h2⟩ := box n n a ha (pull ψ z) ⟨h1, V_sub
    (V_pull (c := δ z) hz.2 isOpen_univ h.cψ.continuousOn) fun _ _ => ⟨trivial, trivial⟩⟩
  obtain ⟨a₂, h3⟩ := h.nrm x hx w hw
  refine ⟨r, h.back (a := max a₁ a₂) (sub_mem hz.1 (Submodule.smul_mem _ _ (V_sub hw.1 fun y hy =>
    ⟨trivial, fun h => hy.2 (by rw [mem_singleton_iff.1 h]; exact hx)⟩))) ?_⟩
  have h4 := sub_mem (Ex_mono (S' := bx n (max a₁ a₂)) (fun x hx => bx_mono (le_max_left _ _) hx.2) _ h2)
    (Submodule.smul_mem _ r (Ex_mono (fun x hx => bx_mono (le_max_right _ _) hx.2) _ h3))
  convert h4 using 1
  rw [ωq_self, map_sub, map_smul, smul_sub]; abel
lemma OCell.ne {O : Set M} {φ : M → E n} {ψ : E n → M} (h : OCell O φ ψ) (hq : q ≠ n) :
    Cy univ O q ≤ Ex univ O q := fun z hz => by
  obtain ⟨a, ha, h1⟩ := h.supp hz.1
  obtain ⟨a₁, ha₁, r, h2⟩ := box n q a ha (pull ψ z) ⟨h1, V_sub
    (V_pull (c := δ z) hz.2 isOpen_univ h.cψ.continuousOn) fun _ _ => ⟨trivial, trivial⟩⟩
  refine h.back (a := a₁) hz.1 ?_
  simpa [ωq, hq.symm] using h2
theorem OCell.pa {O : Set M} {φ : M → E n} {ψ : E n → M} (h : OCell O φ ψ) : PA n O where
  top q hq := h.ne hq.ne'
  span z hz := by
    obtain ⟨w, hw⟩ := Pt.exists (n := n) (ψ 0)
    obtain ⟨r, hr⟩ := h.span hz (h.mem 0) hw
    rw [← sub_add_cancel z (r • w)]
    exact Submodule.add_mem_sup hr (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h.mem 0, hw⟩))
  ex := by
    obtain ⟨Λ, h1, h2⟩ := exists_Λ n
    refine ⟨Λ ∘ₗ pull ψ, fun c hc => ?_, fun x hx w hw => ?_⟩
    · obtain ⟨a, -, h3⟩ := h.push hc
      exact h1 a _ h3
    · obtain ⟨a, h3⟩ := h.nrm x hx w hw
      have := h1 a _ h3
      rw [map_sub, h2, sub_eq_zero] at this
      exact this
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {M X : Type} {p q m n k : ℕ}
lemma fac {C C' : Type*} [AddCommGroup C] [Module ℝ C] [AddCommGroup C'] [Module ℝ C']
    (Z : Submodule ℝ C) (f : C →ₗ[ℝ] C') (ν : C →ₗ[ℝ] ℝ) (U : Submodule ℝ C')
    (h : ∀ z ∈ Z, f z ∈ U → ν z = 0) :
    ∃ μ : C' →ₗ[ℝ] ℝ, (∀ u ∈ U, μ u = 0) ∧ ∀ z ∈ Z, μ (f z) = ν z := by
  let g : Z →ₗ[ℝ] C' ⧸ U := U.mkQ ∘ₗ f ∘ₗ Z.subtype
  obtain ⟨s, hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨t, ht⟩ := (ν ∘ₗ Z.subtype ∘ₗ s).exists_extend
  refine ⟨t ∘ₗ U.mkQ, fun u hu => by simp [(Submodule.Quotient.mk_eq_zero U).2 hu], fun z hz => ?_⟩
  have h1 : t (g ⟨z, hz⟩) = ν (s (g.rangeRestrict ⟨z, hz⟩)) :=
    LinearMap.congr_fun ht (g.rangeRestrict ⟨z, hz⟩)
  have h2 : g (s (g.rangeRestrict ⟨z, hz⟩)) = g ⟨z, hz⟩ :=
    congrArg Subtype.val (LinearMap.congr_fun hs (g.rangeRestrict ⟨z, hz⟩))
  have h3 := h _ (sub_mem (s (g.rangeRestrict ⟨z, hz⟩)).2 hz) ((Submodule.Quotient.mk_eq_zero U).1 (by
    have := sub_eq_zero.2 h2
    rw [← map_sub] at this; exact this))
  rw [map_sub, sub_eq_zero] at h3
  exact h1.trans h3
variable [TopologicalSpace X]
lemma part [CompactSpace X] [TopologicalSpace.MetrizableSpace X] {O₁ O₂ : Set X} (h₁ : IsOpen O₁)
    (h₂ : IsOpen O₂) : ∃ A : Set X, (O₁ ∪ O₂) ∩ closure A ⊆ O₁ ∧ (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂ := by
  letI := TopologicalSpace.metrizableSpaceMetric X
  have key : ∀ {O₁ O₂ : Set X}, IsOpen O₂ → (O₁ ∪ O₂) ∩
      {x | Metric.infEDist x O₂ᶜ ≤ Metric.infEDist x O₁ᶜ} ⊆ O₁ := by
    rintro O₁ O₂ h₂ x ⟨hx, h⟩
    by_contra h1
    have h3 : Metric.infEDist x O₂ᶜ = 0 := le_antisymm
      (h.trans (Metric.infEDist_zero_of_mem h1).le) bot_le
    exact (Metric.mem_iff_infEDist_zero_of_closed h₂.isClosed_compl).2 h3 (hx.resolve_left h1)
  refine ⟨{x | Metric.infEDist x O₂ᶜ ≤ Metric.infEDist x O₁ᶜ}, ?_, ?_⟩
  · rw [(isClosed_le Metric.continuous_infEDist Metric.continuous_infEDist).closure_eq]
    exact key h₂
  · refine Subset.trans (inter_subset_inter_right _ (closure_minimal (fun x hx => ?_)
      (isClosed_le Metric.continuous_infEDist Metric.continuous_infEDist))) (union_comm O₂ O₁ ▸ key h₁)
    exact (not_le.1 (show ¬ Metric.infEDist x O₂ᶜ ≤ Metric.infEDist x O₁ᶜ from hx)).le
variable {A O O₁ O₂ : Set X}
lemma V_off (h : (O₁ ∪ O₂) ∩ closure A ⊆ O₁) {z : Cochain X q} (hz : z ∈ V (univ \ (O₁ ∪ O₂))) :
    cut A z ∈ V (univ \ O₁) :=
  V_cut' (V_sub hz fun _ hx => ⟨trivial, fun h' => hx.1.2 (h ⟨h', hx.2⟩)⟩)
lemma Cy_univ {c : Cochain X p} : c ∈ Cy univ O p ↔ c ∈ V (univ \ O) ∧ δ c ∈ V univ := Iff.rfl
lemma Cy_open {c : Cochain X p} : c ∈ Cy O univ p ↔ δ c ∈ V O :=
  ⟨fun h => h.2, fun h => ⟨fun _ hx => absurd trivial hx.2, h⟩⟩
lemma V_nil {c : Cochain X p} : c ∈ V (O \ univ) := fun _ hx => absurd trivial hx.2
lemma V_cap {c : Cochain X p} (h1 : c ∈ V (univ \ O₁)) (h2 : c ∈ V (univ \ O₂)) :
    c ∈ V (univ \ (O₁ ∩ O₂)) :=
  V_sub (V_union h1 h2) fun x hx => by
    by_cases h : x ∈ O₁
    exacts [Or.inr ⟨trivial, fun h' => hx.2 ⟨h, h'⟩⟩, Or.inl ⟨trivial, h⟩]
lemma V_sup {c : Cochain X p} (h1 : c ∈ V O) (h2 : c ∈ V (univ \ O)) : c ∈ V univ :=
  V_sub (V_union h1 h2) fun x _ => by by_cases h : x ∈ O <;> simp [h]
lemma Ex_open {c : Cochain X (p + 1)} : c ∈ Ex O univ (p + 1) ↔ ∃ b, c - δ b ∈ V O :=
  mem_Ex.trans ⟨fun ⟨b, _, h⟩ => ⟨b, h⟩, fun ⟨b, h⟩ => ⟨b, V_nil, h⟩⟩
lemma Ex_cy {c : Cochain X p} (h : c ∈ Ex O univ p) : δ c ∈ V O := (Ex_le_Cy _ _ _ h).2
lemma split (h : (O₁ ∪ O₂) ∩ closure A ⊆ O₁) (h' : (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂) {z : Cochain X q}
    (hz : z ∈ Cy univ (O₁ ∪ O₂) q) : δ (cut A z) ∈ Cy univ (O₁ ∩ O₂) (q + 1) ∧
    (δ (cut A z) ∈ Ex univ (O₁ ∩ O₂) (q + 1) →
      ∃ z₁ ∈ Cy univ O₁ q, ∃ z₂ ∈ Cy univ O₂ q, z = z₁ + z₂) := by
  have h1 := V_off h hz.1
  have h2 : cut Aᶜ z ∈ V (univ \ O₂) := V_off (by rwa [union_comm]) (by rw [union_comm]; exact hz.1)
  have h3 : δ (cut A z) = δ z - δ (cut Aᶜ z) := by
    rw [← map_sub]; congr 1; exact eq_sub_of_add_eq (cut_compl A z)
  have hz2 : δ z ∈ V univ := hz.2
  refine ⟨⟨V_cap (V_δ h1) ?_, by change δ _ ∈ V univ; rw [δδ]; exact zero_mem _⟩, fun h4 => ?_⟩
  · rw [h3]; exact sub_mem (V_mono (subset_univ _) hz2) (V_δ h2)
  · obtain ⟨w, hw, hw'⟩ := mem_Ex.1 h4
    refine ⟨cut A z - w, ⟨sub_mem h1 (V_sub hw fun x hx => ⟨trivial, fun h => hx.2 h.1⟩), ?_⟩,
      cut Aᶜ z + w, ⟨add_mem h2 (V_sub hw fun x hx => ⟨trivial, fun h => hx.2 h.2⟩), ?_⟩, ?_⟩
    · change δ _ ∈ V univ; rw [map_sub]; exact hw'
    · change δ _ ∈ V univ
      have := sub_mem hz2 hw'
      rw [map_add]; convert this using 1; rw [h3]; abel
    · conv_lhs => rw [← cut_compl A z]
      abel
lemma glue0 (h : (O₁ ∪ O₂) ∩ closure A ⊆ O₁) (h' : (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂)
    {c₁ c₂ : Cochain X p} (hc : c₁ - c₂ ∈ V (O₁ ∩ O₂)) : ∃ c, c - c₁ ∈ V O₁ ∧ c - c₂ ∈ V O₂ := by
  refine ⟨cut A c₁ + cut Aᶜ c₂, ?_, ?_⟩
  · have h1 : cut Aᶜ (c₁ - c₂) ∈ V O₁ := V_cut' (V_sub hc fun x hx => ⟨hx.1, h' ⟨Or.inl hx.1, hx.2⟩⟩)
    have := neg_mem h1
    convert this using 1
    nth_rw 2 [← cut_compl A c₁]
    rw [map_sub]; abel
  · have h1 : cut A (c₁ - c₂) ∈ V O₂ := V_cut' (V_sub hc fun x hx => ⟨h ⟨Or.inr hx.1, hx.2⟩, hx.1⟩)
    convert h1 using 1
    nth_rw 2 [← cut_compl A c₂]
    rw [map_sub]; abel
lemma glue1 (h : (O₁ ∪ O₂) ∩ closure A ⊆ O₁) (h' : (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂)
    {c₁ c₂ : Cochain X p} (hc : c₁ - c₂ ∈ Ex (O₁ ∩ O₂) univ p) :
    ∃ c, c - c₁ ∈ Ex O₁ univ p ∧ c - c₂ ∈ Ex O₂ univ p := by
  cases p with
  | zero => exact glue0 h h' hc
  | succ p =>
    obtain ⟨b, hb⟩ := Ex_open.1 hc
    obtain ⟨c, h1, h2⟩ := glue0 h h' (c₁ := c₁ - δ (cut Aᶜ b)) (c₂ := c₂ + δ (cut A b)) (by
      convert hb using 1
      nth_rw 3 [← cut_compl A b]
      rw [map_add]; abel)
    refine ⟨c, Ex_open.2 ⟨-cut Aᶜ b, ?_⟩, Ex_open.2 ⟨cut A b, ?_⟩⟩
    · convert h1 using 1; rw [map_neg]; abel
    · convert h2 using 1; abel
def Inj (lam : Cochain X n →ₗ[ℝ] ℝ) (O : Set X) (p q : ℕ) : Prop := ∀ c : Cochain X p, δ c ∈ V O →
  (∀ z ∈ Cy univ O q, lam (cu n c z) = 0) → c ∈ Ex O univ p
def Sur (lam : Cochain X n →ₗ[ℝ] ℝ) (O : Set X) (p q : ℕ) : Prop := ∀ μ : Cochain X q →ₗ[ℝ] ℝ,
  (∀ z ∈ Ex univ O q, μ z = 0) → ∃ c : Cochain X p, δ c ∈ V O ∧ ∀ z ∈ Cy univ O q, μ z = lam (cu n c z)
def DU (lam : Cochain X n →ₗ[ℝ] ℝ) (O : Set X) : Prop := ∀ p q, p + q = n → Inj lam O p q ∧ Sur lam O p q
section pairing
variable {lam : Cochain X n →ₗ[ℝ] ℝ} (hl : ∀ c ∈ Ex univ univ n, lam c = 0)
include hl
lemma lam_V {c : Cochain X n} (h : c ∈ V univ) : lam c = 0 := hl _ (V_le_Ex _ _ _ h)
lemma lam_l {c : Cochain X p} {z : Cochain X q} (hc : c ∈ V O) (hz : z ∈ V (univ \ O)) :
    lam (cu n c z) = 0 := lam_V hl (V_sup (V_cul hc _) (V_cur _ hz))
lemma lam_congr {c c' : Cochain X p} {z : Cochain X q} (hc : c - c' ∈ V O) (hz : z ∈ V (univ \ O)) :
    lam (cu n c z) = lam (cu n c' z) := by
  have := lam_l hl hc hz
  rwa [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at this
lemma lam_r {c : Cochain X p} {z z' : Cochain X q} (hz : z - z' ∈ V univ) :
    lam (cu n c z) = lam (cu n c z') := by
  have := lam_V hl (V_cur (n := n) c hz)
  rwa [map_sub, map_sub, sub_eq_zero] at this
lemma stokes (hn : p + (q + 1) = n) (a : Cochain X p) (b : Cochain X q) :
    lam (cu n (δ a) b) = -(-1) ^ p * lam (cu n a (δ b)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
  have := hl (δ (cu m a b)) (mem_Ex.2 ⟨cu m a b, V_nil, by simp⟩)
  rw [δ_cu (by omega), map_add, map_smul, smul_eq_mul] at this
  linarith
lemma lam_Exl (hn : p + q = n) {c : Cochain X p} {z : Cochain X q} (hc : c ∈ Ex O univ p)
    (hz : z ∈ Cy univ O q) : lam (cu n c z) = 0 := by
  cases p with
  | zero => exact lam_l hl hc hz.1
  | succ p =>
    obtain ⟨b, hb⟩ := Ex_open.1 hc
    rw [lam_congr hl hb hz.1, stokes hl (by omega), lam_V hl (V_cur _ hz.2), mul_zero]
lemma lam_Exr (hn : p + q = n) {c : Cochain X p} {z : Cochain X q} (hc : δ c ∈ V O)
    (hz : z ∈ Ex univ O q) : lam (cu n c z) = 0 := by
  cases q with
  | zero => exact lam_V hl (V_cur _ hz)
  | succ q =>
    obtain ⟨b, hb, hb'⟩ := mem_Ex.1 hz
    have h1 := stokes hl hn c b
    rw [lam_l hl hc hb] at h1
    rw [lam_r hl hb']
    exact (mul_eq_zero.1 h1.symm).resolve_left (neg_ne_zero.2 (pow_ne_zero _ (by norm_num)))
theorem DU.union (h : (O₁ ∪ O₂) ∩ closure A ⊆ O₁) (h' : (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂)
    (h1 : DU lam O₁) (h2 : DU lam O₂) (h12 : DU lam (O₁ ∩ O₂))
    (ht : Cy univ (O₁ ∩ O₂) (n + 1) ≤ Ex univ (O₁ ∩ O₂) (n + 1)) : DU lam (O₁ ∪ O₂) := by
  have s1 : ∀ {q}, Cy univ O₁ q ≤ Cy univ (O₁ ∪ O₂) q := fun {q} z hz =>
    ⟨V_sub hz.1 fun x hx => ⟨trivial, fun h => hx.2 (Or.inl h)⟩, hz.2⟩
  have s2 : ∀ {q}, Cy univ O₂ q ≤ Cy univ (O₁ ∪ O₂) q := fun {q} z hz =>
    ⟨V_sub hz.1 fun x hx => ⟨trivial, fun h => hx.2 (Or.inr h)⟩, hz.2⟩
  have s3 : ∀ {q}, Cy univ (O₁ ∩ O₂) q ≤ Cy univ O₁ q := fun {q} z hz =>
    ⟨V_sub hz.1 fun x hx => ⟨trivial, fun h => hx.2 h.1⟩, hz.2⟩
  have s4 : ∀ {q}, Cy univ (O₁ ∩ O₂) q ≤ Cy univ O₂ q := fun {q} z hz =>
    ⟨V_sub hz.1 fun x hx => ⟨trivial, fun h => hx.2 h.2⟩, hz.2⟩
  intro p q hn
  constructor
  · intro c hc hcz
    have e1 := (h1 p q hn).1 c (V_mono subset_union_left hc) fun z hz => hcz z (s1 hz)
    have e2 := (h2 p q hn).1 c (V_mono subset_union_right hc) fun z hz => hcz z (s2 hz)
    cases p with
    | zero => exact V_union e1 e2
    | succ p =>
      obtain ⟨b₁, hb₁⟩ := Ex_open.1 e1
      obtain ⟨b₂, hb₂⟩ := Ex_open.1 e2
      have hn' : p + (q + 1) = n := by omega
      let F := lam ∘ₗ cu (q := q + 1) n (b₁ - b₂)
      obtain ⟨F₁, hF₁, hF₂⟩ := fac (Ex univ O₂ (q + 1)) LinearMap.id F (Ex univ O₁ (q + 1))
        fun y hy2 hy1 => by
          obtain ⟨w₁, hw₁, hw₁'⟩ := mem_Ex.1 hy1
          obtain ⟨w₂, hw₂, hw₂'⟩ := mem_Ex.1 hy2
          have e3 := hcz (w₁ - w₂) ⟨sub_mem
            (V_sub hw₁ fun x hx => ⟨trivial, fun h => hx.2 (Or.inl h)⟩)
            (V_sub hw₂ fun x hx => ⟨trivial, fun h => hx.2 (Or.inr h)⟩), by
              change δ _ ∈ V univ
              have := sub_mem hw₂' hw₁'
              convert this using 1; rw [map_sub, LinearMap.id_apply]; abel⟩
          rw [map_sub, map_sub, lam_congr hl hb₁ hw₁, lam_congr hl hb₂ hw₂, stokes hl hn',
            stokes hl hn', ← lam_r hl hw₁', ← lam_r hl hw₂', ← mul_sub] at e3
          have e4 := (mul_eq_zero.1 e3).resolve_left (neg_ne_zero.2 (pow_ne_zero _ (by norm_num)))
          simpa [F] using e4
      obtain ⟨a₁, ha₁, ha₁'⟩ := (h1 p (q + 1) hn').2 F₁ hF₁
      obtain ⟨a₂, ha₂, ha₂'⟩ := (h2 p (q + 1) hn').2 (F - F₁) fun z hz => by
        rw [LinearMap.sub_apply, sub_eq_zero]; exact (hF₂ z hz).symm
      have e5 : δ (b₁ - b₂) ∈ V (O₁ ∩ O₂) := by
        have := sub_mem (V_mono inter_subset_right hb₂) (V_mono inter_subset_left hb₁)
        convert this using 1; rw [map_sub]; abel
      obtain ⟨b, hb, hb'⟩ := glue1 h h' (c₁ := b₁ - a₁) (c₂ := b₂ + a₂) ((h12 p (q + 1) hn').1 _ (by
          have := sub_mem (sub_mem e5 (V_mono inter_subset_left ha₁)) (V_mono inter_subset_right ha₂)
          convert this using 1; simp only [map_sub, map_add]; abel) fun z hz => by
          have e6 := ha₁' z (s3 hz)
          have e7 := ha₂' z (s4 hz)
          simp only [F, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, map_add,
            LinearMap.add_apply] at e6 e7 ⊢
          linarith)
      refine Ex_open.2 ⟨b, V_union ?_ ?_⟩
      · have := sub_mem (add_mem hb₁ (neg_mem ha₁ |> neg_mem)) (Ex_cy hb)
        convert this using 1; simp only [map_sub]; abel
      · have := sub_mem (sub_mem hb₂ ha₂) (Ex_cy hb')
        convert this using 1; simp only [map_sub, map_add]; abel
  · intro μ hμ
    obtain ⟨c₁, hc₁, hc₁'⟩ := (h1 p q hn).2 μ fun z hz =>
      hμ z (Ex_mono (fun x hx => Or.inl hx.2) _ hz)
    obtain ⟨c₂, hc₂, hc₂'⟩ := (h2 p q hn).2 μ fun z hz =>
      hμ z (Ex_mono (fun x hx => Or.inr hx.2) _ hz)
    obtain ⟨c, hc, hc'⟩ := glue1 h h' (c₁ := c₁) (c₂ := c₂) ((h12 p q hn).1 _ (by
        rw [map_sub]
        exact sub_mem (V_mono inter_subset_left hc₁) (V_mono inter_subset_right hc₂)) fun z hz => by
        rw [map_sub, LinearMap.sub_apply, map_sub, ← hc₁' z (s3 hz), ← hc₂' z (s4 hz), sub_self])
    have hcO : δ c ∈ V (O₁ ∪ O₂) := V_union
      (by have := add_mem (Ex_cy hc) hc₁; rwa [map_sub, sub_add_cancel] at this)
      (by have := add_mem (Ex_cy hc') hc₂; rwa [map_sub, sub_add_cancel] at this)
    let ν := μ - lam ∘ₗ cu (q := q) n c
    have hν1 : ∀ z ∈ Cy univ O₁ q, ν z = 0 := fun z hz => by
      have := lam_Exl hl hn hc hz
      rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at this
      simp only [ν, LinearMap.sub_apply, LinearMap.comp_apply]
      rw [this, hc₁' z hz, sub_self]
    have hν2 : ∀ z ∈ Cy univ O₂ q, ν z = 0 := fun z hz => by
      have := lam_Exl hl hn hc' hz
      rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at this
      simp only [ν, LinearMap.sub_apply, LinearMap.comp_apply]
      rw [this, hc₂' z hz, sub_self]
    have hν : ∀ z ∈ Cy univ (O₁ ∪ O₂) q, δ (cut A z) ∈ Ex univ (O₁ ∩ O₂) (q + 1) → ν z = 0 :=
      fun z hz hz' => by
        obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := (split h h' hz).2 hz'
        rw [map_add, hν1 _ hz₁, hν2 _ hz₂, add_zero]
    cases p with
    | zero =>
      obtain rfl : q = n := by omega
      exact ⟨c, hcO, fun z hz => sub_eq_zero.1 (hν z hz (ht (split h h' hz).1))⟩
    | succ p =>
      have hn' : p + (q + 1) = n := by omega
      obtain ⟨μ', hμ1, hμ2⟩ := fac _ (δ ∘ₗ cut A) ν _ hν
      obtain ⟨b, hb, hb'⟩ := (h12 p (q + 1) hn').2 μ' hμ1
      obtain ⟨c₃, h3, h4⟩ := glue0 h h' (c₁ := δ (cut Aᶜ b)) (c₂ := -δ (cut A b)) (by
        convert hb using 1
        nth_rw 3 [← cut_compl A b]
        rw [map_add]; abel)
      have h5 : δ c₃ ∈ V (O₁ ∪ O₂) := V_union (by simpa using V_δ h3) (by simpa using V_δ h4)
      refine ⟨c + (-(-1) ^ p : ℝ) • c₃, ?_, fun z hz => ?_⟩
      · rw [map_add, map_smul]; exact add_mem hcO (Submodule.smul_mem _ _ h5)
      · have e1 : lam (cu n c₃ z) = -(-1) ^ p * ν z := by
          have e2 : δ (cut Aᶜ z) - -δ (cut A z) ∈ V univ := by
            have : δ z ∈ V univ := hz.2
            convert this using 1
            nth_rw 3 [← cut_compl A z]
            rw [map_add]; abel
          rw [← hμ2 z hz, LinearMap.comp_apply, hb' _ (split h h' hz).1]
          nth_rw 1 [← cut_compl A z]
          rw [map_add, map_add, lam_congr hl h3 (V_off h hz.1), lam_congr hl h4 (V_off (by
            rwa [union_comm]) (by rw [union_comm]; exact hz.1)), stokes hl hn', map_neg,
            LinearMap.neg_apply, map_neg, stokes hl hn', lam_r hl e2, map_neg, map_neg]
          nth_rw 3 [← cut_compl A b]
          rw [map_add, LinearMap.add_apply, map_add]; ring
        have e3 : ((-1 : ℝ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
        rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, e1,
          smul_eq_mul]
        simp only [ν, LinearMap.sub_apply, LinearMap.comp_apply]
        linear_combination (lam (cu n c z) - μ z) * e3
end pairing
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {M X : Type} {p q m n k : ℕ}
section
variable [TopologicalSpace X] {O : ℕ → Set X}
lemma glueN (hO : ∀ i, IsOpen (O i)) (hd : Pairwise fun i j => Disjoint (O i) (O j))
    (c : ℕ → Cochain X p) : ∃ c', ∀ i, c' - c i ∈ V (O i) := by
  classical
  refine ⟨fun s => if h : ∃ i, s (vtx 0) ∈ O i then c h.choose s else 0, fun i =>
    V_one (hO i) fun s hs => ?_⟩
  have h : ∃ i, s (vtx 0) ∈ O i := ⟨i, hs _⟩
  have h1 : h.choose = i := by
    by_contra h2
    exact (hd h2).le_bot ⟨h.choose_spec, hs _⟩
  rw [Pi.sub_apply, sub_eq_zero]
  simp only [dif_pos h, h1]
lemma cutO (hO : ∀ i, IsOpen (O i)) (hd : Pairwise fun i j => Disjoint (O i) (O j)) (i : ℕ)
    {z : Cochain X q} (hz : z ∈ V (univ \ ⋃ i, O i)) :
    cut (O i) z ∈ V (univ \ O i) ∧ z - cut (O i) z ∈ V (O i) ∧
      δ (cut (O i) z) - cut (O i) (δ z) ∈ V univ := by
  have h1 : ∀ {q} {z : Cochain X q}, z ∈ V (univ \ ⋃ i, O i) → cut (O i) z ∈ V (univ \ O i) :=
    fun hz => V_cut' (V_sub hz fun x hx => ⟨trivial, fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      have hij : j ≠ i := by rintro rfl; exact hx.1.2 hj
      exact (((hd hij).closure_right (hO j)).le_bot ⟨hj, hx.2⟩)⟩)
  have h2 : ∀ {q} (z : Cochain X q), z - cut (O i) z ∈ V (O i) := fun z => by
    have := V_cut_int (O i) z
    rw [(hO i).interior_eq] at this
    convert this using 1
    exact sub_eq_of_eq_add' (cut_compl _ z).symm
  refine ⟨h1 hz, h2 z, V_sup (O := O i) ?_ (sub_mem (V_δ (h1 hz)) (h1 (V_δ hz)))⟩
  have := sub_mem (h2 (δ z)) (V_δ (h2 z))
  convert this using 1; rw [map_sub]; abel
lemma cut_Cy (hO : ∀ i, IsOpen (O i)) (hd : Pairwise fun i j => Disjoint (O i) (O j)) (i : ℕ)
    {z : Cochain X q} (hz : z ∈ Cy univ (⋃ i, O i) q) : cut (O i) z ∈ Cy univ (O i) q := by
  obtain ⟨h1, -, h3⟩ := cutO hO hd i hz.1
  refine ⟨h1, ?_⟩
  have := add_mem h3 (V_cut (O i) hz.2)
  rw [sub_add_cancel] at this; exact this
lemma cut_Ex (hO : ∀ i, IsOpen (O i)) (hd : Pairwise fun i j => Disjoint (O i) (O j)) (i : ℕ)
    {z : Cochain X q} (hz : z ∈ Ex univ (⋃ i, O i) q) : cut (O i) z ∈ Ex univ (O i) q := by
  cases q with
  | zero => exact V_cut _ hz
  | succ q =>
    obtain ⟨b, hb, hb'⟩ := mem_Ex.1 hz
    obtain ⟨h1, -, h3⟩ := cutO hO hd i hb
    refine mem_Ex.2 ⟨_, h1, ?_⟩
    have := sub_mem (V_cut (O i) hb') h3
    convert this using 1; rw [map_sub]; abel
lemma fin_sum [CompactSpace X] (hO : ∀ i, IsOpen (O i))
    (hd : Pairwise fun i j => Disjoint (O i) (O j)) {z : Cochain X q}
    (hz : z ∈ V (univ \ ⋃ i, O i)) : ∃ F : Finset ℕ, z - ∑ i ∈ F, cut (O i) z ∈ V univ ∧
      ∀ i ∉ F, cut (O i) z ∈ V univ := by
  classical
  obtain ⟨F, hF⟩ := (supp_closed z).isCompact.elim_finite_subcover O hO fun x hx => by
    by_contra h; exact hx (hz x ⟨trivial, h⟩)
  have h1 : ∀ x ∉ ⋃ i ∈ F, O i, Van z x := fun x hx => by
    by_contra h; exact hx (hF h)
  have h2 : ∀ i ∉ F, cut (O i) z ∈ V univ := fun i hi =>
    V_sup (V_cut _ fun x hx => h1 x fun h => by
      simp only [mem_iUnion] at h
      obtain ⟨j, hj, hxj⟩ := h
      exact (hd (show j ≠ i by rintro rfl; exact hi hj)).le_bot ⟨hxj, hx⟩) (cutO hO hd i hz).1
  refine ⟨F, fun x _ => ?_, h2⟩
  by_cases hx : x ∈ ⋃ i ∈ F, O i
  · simp only [mem_iUnion] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    refine V_mono (singleton_subset_iff.2 hxj) ?_ x rfl
    rw [← Finset.add_sum_erase _ _ hj, ← sub_sub]
    refine sub_mem (cutO hO hd j hz).2.1 (sum_mem fun i hi => V_sub (cutO hO hd i hz).1
      fun y hy => ⟨trivial, fun h => (hd (Finset.ne_of_mem_erase hi)).le_bot ⟨h, hy⟩⟩)
  · refine V_pt.1 (sub_mem (V_pt.2 (h1 x hx)) (sum_mem fun i _ => V_cut _ (V_pt.2 (h1 x hx))))
theorem DU.disj [CompactSpace X] {lam : Cochain X n →ₗ[ℝ] ℝ} (hl : ∀ c ∈ Ex univ univ n, lam c = 0)
    (hO : ∀ i, IsOpen (O i)) (hd : Pairwise fun i j => Disjoint (O i) (O j))
    (h : ∀ i, DU lam (O i)) : DU lam (⋃ i, O i) := by
  have hV : ∀ {q} {c : Cochain X q}, (∀ i, c ∈ V (O i)) → c ∈ V (⋃ i, O i) := fun h x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx; exact h i x hi
  have hm : ∀ i, O i ⊆ ⋃ i, O i := fun i => subset_iUnion O i
  intro p q hn
  constructor
  · intro c hc hcz
    have h1 := fun i => (h i p q hn).1 c (V_mono (hm i) hc) fun z hz => hcz z
      ⟨V_sub hz.1 fun x hx => ⟨trivial, fun h => hx.2 (hm i h)⟩, hz.2⟩
    cases p with
    | zero => exact hV h1
    | succ p =>
      choose b hb using fun i => Ex_open.1 (h1 i)
      obtain ⟨b', hb'⟩ := glueN hO hd b
      refine Ex_open.2 ⟨b', hV fun i => ?_⟩
      have := sub_mem (hb i) (V_δ (hb' i))
      convert this using 1; rw [map_sub]; abel
  · intro μ hμ
    choose c hc hc' using fun i => (h i p q hn).2 μ fun z hz =>
      hμ z (Ex_mono (fun x hx => hm i hx.2) _ hz)
    obtain ⟨c', h1⟩ := glueN hO hd c
    refine ⟨c', hV fun i => ?_, fun z hz => ?_⟩
    · have := add_mem (V_δ (h1 i)) (hc i)
      rwa [map_sub, sub_add_cancel] at this
    · obtain ⟨F, hF, -⟩ := fin_sum hO hd hz.1
      have h2 := hμ _ (V_le_Ex _ _ _ hF)
      rw [map_sub, sub_eq_zero, map_sum] at h2
      rw [h2, lam_r hl hF, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h3 := cut_Cy hO hd i hz
      rw [hc' i _ h3, lam_congr hl (h1 i) h3.1]
lemma DU.empty {lam : Cochain X n →ₗ[ℝ] ℝ} : DU lam (∅ : Set X) := fun p q _ =>
  ⟨fun c _ _ => V_le_Ex _ _ _ fun _ h => h.elim, fun μ hμ => ⟨0, fun _ h => h.elim, fun z hz => by
    rw [hμ z (V_le_Ex _ _ _ (V_sub hz.1 fun _ _ => ⟨trivial, fun h => h⟩)), map_zero,
      LinearMap.zero_apply, map_zero]⟩⟩
end
variable [TopologicalSpace M] [ChartedSpace (E n) M] [CompactSpace M] [T2Space M]
lemma Pt.cy {x : M} {w : Cochain M n} (h : Pt x w) {O : Set M} (hx : x ∈ O) : w ∈ Cy univ O n := by
  obtain ⟨h1, O', hO', hx', h2⟩ := h
  refine ⟨V_sub h1 fun y hy => ⟨trivial, fun h => hy.2 (by rw [mem_singleton_iff.1 h]; exact hx)⟩, ?_⟩
  have h3 : δ w ∈ V O' := by
    have := (Ex_le_Cy _ _ _ h2).2
    change δ _ ∈ V O' at this
    rwa [map_sub, δ_ω, sub_zero] at this
  exact V_sup h3 (V_δ (V_sub h1 fun y hy => ⟨trivial, fun h => hy.2 (by
    rw [mem_singleton_iff.1 h]; exact hx')⟩))
lemma PA.empty : PA n (∅ : Set M) where
  top q _ z hz := V_le_Ex _ _ _ (V_sub hz.1 fun _ _ => ⟨trivial, fun h => h⟩)
  span z hz := Submodule.mem_sup_left (V_le_Ex _ _ _ (V_sub hz.1 fun _ _ => ⟨trivial, fun h => h⟩))
  ex := ⟨0, fun _ _ => rfl, fun _ h => h.elim⟩
lemma span_mono {O O' : Set M} (h : O ⊆ O') :
    Ex univ O n ⊔ Submodule.span ℝ {w | ∃ x ∈ O, Pt x w} ≤
      Ex univ O' n ⊔ Submodule.span ℝ {w | ∃ x ∈ O', Pt x w} :=
  sup_le_sup (Ex_mono (fun _ hx => h hx.2) _)
    (Submodule.span_mono fun _ ⟨x, hx, hw⟩ => ⟨x, h hx, hw⟩)
theorem PA.union {A O₁ O₂ : Set M} (h : (O₁ ∪ O₂) ∩ closure A ⊆ O₁)
    (h' : (O₁ ∪ O₂) ∩ closure Aᶜ ⊆ O₂) (h1 : PA n O₁) (h2 : PA n O₂) (h12 : PA n (O₁ ∩ O₂)) :
    PA n (O₁ ∪ O₂) where
  top q hq z hz := by
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := (split h h' hz).2 (h12.top _ (by omega) (split h h' hz).1)
    exact add_mem (Ex_mono (fun x hx => Or.inl hx.2) _ (h1.top q hq hz₁))
      (Ex_mono (fun x hx => Or.inr hx.2) _ (h2.top q hq hz₂))
  span z hz := by
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := (split h h' hz).2 (h12.top _ (by omega) (split h h' hz).1)
    exact add_mem (span_mono subset_union_left (h1.span hz₁))
      (span_mono subset_union_right (h2.span hz₂))
  ex := by
    obtain ⟨l₁, h3, h4⟩ := h1.ex
    obtain ⟨l₂, h5, h6⟩ := h2.ex
    obtain ⟨l, h7, h8⟩ := fac (Cy univ O₂ n) LinearMap.id (l₂ - l₁) (Cy univ O₁ n) fun z hz2 hz1 => by
      obtain ⟨e, he, w, hw, rfl⟩ := Submodule.mem_sup.1 (h12.span ⟨V_cap hz1.1 hz2.1, hz1.2⟩)
      have h9 : ∀ w ∈ Submodule.span ℝ {w | ∃ x ∈ O₁ ∩ O₂, Pt x w}, (l₂ - l₁) w = 0 := fun w hw => by
        induction hw using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨x, hx, hw⟩ := hw
          rw [LinearMap.sub_apply, h4 x hx.1 w hw, h6 x hx.2 w hw, sub_self]
        | zero => exact map_zero _
        | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
        | smul a x _ hx => rw [map_smul, hx, smul_zero]
      rw [map_add, h9 w hw, LinearMap.sub_apply, h3 e (Ex_mono (fun x hx => hx.2.1) _ he),
        h5 e (Ex_mono (fun x hx => hx.2.2) _ he), sub_self, add_zero]
    have e1 : ∀ z ∈ Cy univ O₁ n, (l₁ + l) z = l₁ z := fun z hz => by
      rw [LinearMap.add_apply, h7 z hz, add_zero]
    have e2 : ∀ z ∈ Cy univ O₂ n, (l₁ + l) z = l₂ z := fun z hz => by
      have := h8 z hz
      rw [LinearMap.id_apply, LinearMap.sub_apply] at this
      rw [LinearMap.add_apply, this]; ring
    refine ⟨l₁ + l, fun c hc => ?_, fun x hx w hw => ?_⟩
    · have e3 : ∀ {c}, c ∈ V univ → (l₁ + l) c = 0 := fun hc => by
        have := V_le_Ex univ O₁ n hc
        rw [e1 _ (Ex_le_Cy _ _ _ this), h3 _ this]
      cases n with
      | zero => exact e3 hc
      | succ n =>
        obtain ⟨b, hb, hb'⟩ := mem_Ex.1 hc
        have e4 : δ (cut A b) ∈ Ex univ O₁ (n + 1) := mem_Ex.2 ⟨_, V_off h hb, by simp⟩
        have e5 : δ (cut Aᶜ b) ∈ Ex univ O₂ (n + 1) := mem_Ex.2 ⟨_, V_off (by rwa [union_comm])
          (by rw [union_comm]; exact hb), by simp⟩
        rw [← sub_add_cancel c (δ b), map_add, e3 hb']
        nth_rw 1 [← cut_compl A b]
        rw [map_add, map_add, e1 _ (Ex_le_Cy _ _ _ e4), e2 _ (Ex_le_Cy _ _ _ e5), h3 _ e4, h5 _ e5]
        simp
    · rcases hx with hx | hx
      · rw [e1 w (hw.cy hx), h4 x hx w hw]
      · rw [e2 w (hw.cy hx), h6 x hx w hw]
theorem PA.disj {O : ℕ → Set M} (hO : ∀ i, IsOpen (O i))
    (hd : Pairwise fun i j => Disjoint (O i) (O j)) (h : ∀ i, PA n (O i)) : PA n (⋃ i, O i) where
  top q hq z hz := by
    obtain ⟨F, hF, -⟩ := fin_sum hO hd hz.1
    rw [← sub_add_cancel z (∑ i ∈ F, cut (O i) z)]
    exact add_mem (V_le_Ex _ _ _ hF) (sum_mem fun i _ =>
      Ex_mono (fun x hx => subset_iUnion O i hx.2) _ ((h i).top q hq (cut_Cy hO hd i hz)))
  span z hz := by
    obtain ⟨F, hF, -⟩ := fin_sum hO hd hz.1
    rw [← sub_add_cancel z (∑ i ∈ F, cut (O i) z)]
    exact add_mem (Submodule.mem_sup_left (V_le_Ex _ _ _ hF)) (sum_mem fun i _ =>
      span_mono (subset_iUnion O i) ((h i).span (cut_Cy hO hd i hz)))
  ex := by
    choose l h1 h2 using fun i => (h i).ex
    have hV : ∀ i, ∀ c ∈ V univ, l i c = 0 := fun i c hc => h1 i c (V_le_Ex _ _ _ hc)
    have hf : ∀ z ∈ Cy univ (⋃ i, O i) n, (Function.support fun i => l i (cut (O i) z)).Finite :=
      fun z hz => by
        obtain ⟨F, -, hF⟩ := fin_sum hO hd hz.1
        refine F.finite_toSet.subset fun i hi => ?_
        by_contra h; exact hi (hV i _ (hF i h))
    let g : Cy univ (⋃ i, O i) n →ₗ[ℝ] ℝ :=
      { toFun := fun z => ∑ᶠ i, l i (cut (O i) z.1)
        map_add' := fun a b => by
          rw [← finsum_add_distrib (hf a.1 a.2) (hf b.1 b.2)]
          exact finsum_congr fun i => by rw [Submodule.coe_add, map_add, map_add]
        map_smul' := fun r a => by
          rw [RingHom.id_apply, smul_finsum' _ (hf a.1 a.2)]
          exact finsum_congr fun i => by rw [Submodule.coe_smul, map_smul, map_smul] }
    obtain ⟨lam, hlam⟩ := g.exists_extend
    have h3 : ∀ z (hz : z ∈ Cy univ (⋃ i, O i) n), lam z = ∑ᶠ i, l i (cut (O i) z) := fun z hz =>
      LinearMap.congr_fun hlam ⟨z, hz⟩
    refine ⟨lam, fun c hc => ?_, fun x hx w hw => ?_⟩
    · rw [h3 c (Ex_le_Cy _ _ _ hc)]
      exact finsum_eq_zero_of_forall_eq_zero fun i => h1 i _ (cut_Ex hO hd i hc)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      have h4 := cutO hO hd i (hw.cy hx).1
      rw [h3 w (hw.cy hx), finsum_eq_single _ i]
      · have h5 := hV i _ (V_sup h4.2.1 (sub_mem (hw.cy hi).1 h4.1))
        rw [map_sub, sub_eq_zero] at h5
        rw [← h5]; exact h2 i x hi w hw
      · intro j hj
        refine hV j _ (V_sup (O := O j) (V_cut _ (V_sub hw.1 fun y hy => ⟨trivial, fun h => ?_⟩))
          (cutO hO hd j (hw.cy hx).1).1)
        rw [mem_singleton_iff.1 h] at hy
        exact (hd hj).le_bot ⟨hy, hi⟩
theorem OCell.du {O : Set M} {φ : M → E n} {ψ : E n → M} (h : OCell O φ ψ)
    {lam : Cochain M n →ₗ[ℝ] ℝ} (hl : ∀ c ∈ Ex univ univ n, lam c = 0)
    (hp : ∀ x w, Pt x w → lam w = 1) : DU lam O := by
  obtain ⟨w, hw⟩ := Pt.exists (n := n) (ψ 0)
  intro p q hn
  cases p with
  | zero =>
    obtain rfl : q = n := by omega
    refine ⟨fun c hc hcz => ?_, fun μ hμ => ⟨μ w • one, ?_, fun z hz => ?_⟩⟩
    · obtain ⟨γ, hγ⟩ := h.H_zero (Cy_open.2 hc)
      have h1 := hcz w (hw.cy (h.mem 0))
      rw [lam_congr hl hγ (hw.cy (h.mem 0)).1, map_smul, LinearMap.smul_apply, map_smul, cu_one,
        hp _ w hw, smul_eq_mul, mul_one] at h1
      rwa [h1, zero_smul, sub_zero] at hγ
    · rw [map_smul, δ_one, smul_zero]; exact zero_mem _
    · obtain ⟨r, hr⟩ := h.span hz (h.mem 0) hw
      have h1 := hμ _ hr
      have h2 := hl _ (Ex_mono (fun _ _ => trivial) _ hr)
      rw [map_sub, map_smul, sub_eq_zero] at h1 h2
      rw [hp _ w hw] at h2
      rw [map_smul, LinearMap.smul_apply, map_smul, cu_one, h1, h2]
      simp only [smul_eq_mul]; ring
  | succ p =>
    exact ⟨fun c hc _ => h.H_pos (Cy_open.2 hc), fun μ hμ => ⟨0, by simp, fun z hz => by
      rw [hμ z (h.ne (by omega) hz), map_zero, LinearMap.zero_apply, map_zero]⟩⟩
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
variable {M X : Type} {p q m n k : ℕ}
def uns (L : List (Set X)) : Set X := L.foldr (· ∪ ·) ∅
lemma uns_append (L L' : List (Set X)) : uns (L ++ L') = uns L ∪ uns L' := by
  induction L with
  | nil => simp [uns]
  | cons B L ih => change B ∪ uns (L ++ L') = B ∪ uns L ∪ uns L'; rw [ih, union_assoc]
lemma uns_map (B : Set X) (L : List (Set X)) : uns (L.map (B ∩ ·)) = B ∩ uns L := by
  induction L with
  | nil => simp [uns]
  | cons C L ih => change B ∩ C ∪ uns (L.map (B ∩ ·)) = B ∩ (C ∪ uns L); rw [ih, inter_union_distrib_left]
section
variable [TopologicalSpace X] (𝓑 : Set (Set X)) (P : Set X → Prop)
structure Br : Prop where
  op : ∀ B ∈ 𝓑, IsOpen B
  i : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, B ∩ B' ∈ 𝓑
  e : P ∅
  b : ∀ B ∈ 𝓑, P B
  u : ∀ O₁ O₂, IsOpen O₁ → IsOpen O₂ → P O₁ → P O₂ → P (O₁ ∩ O₂) → P (O₁ ∪ O₂)
  d : ∀ O : ℕ → Set X, (∀ i, IsOpen (O i)) → (Pairwise fun i j => Disjoint (O i) (O j)) →
    (∀ i, P (O i)) → P (⋃ i, O i)
variable {𝓑 P} (h : Br 𝓑 P)
include h
lemma Br.un_op {L : List (Set X)} (hL : ∀ B ∈ L, B ∈ 𝓑) : IsOpen (uns L) := by
  induction L with
  | nil => exact isOpen_empty
  | cons B L ih => exact (h.op B (hL B (by simp))).union (ih fun B hB => hL B (by simp [hB]))
lemma Br.un : ∀ (m : ℕ) (L : List (Set X)), L.length = m → (∀ B ∈ L, B ∈ 𝓑) → P (uns L) := by
  intro m
  induction m with
  | zero => intro L hL _; rw [List.length_eq_zero_iff.1 hL]; exact h.e
  | succ m ih =>
    intro L hL hB
    obtain ⟨B, L, rfl⟩ := List.exists_cons_of_length_eq_add_one hL
    have h1 : ∀ C ∈ L, C ∈ 𝓑 := fun C hC => hB C (by simp [hC])
    have h2 : L.length = m := by simpa using hL
    have h3 : B ∈ 𝓑 := hB B (by simp)
    refine h.u B (uns L) (h.op B h3) (h.un_op h1) (h.b B h3) (ih L h2 h1) ?_
    rw [← uns_map]
    refine ih _ (by simpa using h2) fun C hC => ?_
    obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hC
    exact h.i _ h3 _ (h1 C' hC')
lemma Br.un_inter {L L' : List (Set X)} (hL : ∀ B ∈ L, B ∈ 𝓑) (hL' : ∀ B ∈ L', B ∈ 𝓑) :
    ∃ L'', (∀ B ∈ L'', B ∈ 𝓑) ∧ uns L'' = uns L ∩ uns L' := by
  induction L with
  | nil => exact ⟨[], by simp, by simp [uns]⟩
  | cons B L ih =>
    obtain ⟨L₁, h1, h2⟩ := ih fun C hC => hL C (by simp [hC])
    refine ⟨L'.map (B ∩ ·) ++ L₁, fun C hC => ?_, ?_⟩
    · rcases List.mem_append.1 hC with hC | hC
      · obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hC
        exact h.i _ (hL B (by simp)) _ (hL' C' hC')
      · exact h1 C hC
    · rw [uns_append, uns_map, h2]; exact (union_inter_distrib_right _ _ _).symm
theorem Br.local [CompactSpace X] [TopologicalSpace.MetrizableSpace X] {O : Set X} (hO : IsOpen O)
    (hb : ∀ O' ⊆ O, IsOpen O' → ∀ x ∈ O', ∃ B ∈ 𝓑, x ∈ B ∧ B ⊆ O') : P O := by
  classical
  letI := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨K, hK0, hKc, hKi, hKO⟩ : ∃ K : ℕ → Set X, K 0 = ∅ ∧ (∀ i, IsCompact (K i)) ∧
      (∀ i, K i ⊆ interior (K (i + 1))) ∧ ⋃ i, K i = O := by
    let f : X → ENNReal := fun x => Metric.infEDist x Oᶜ
    have hf : Continuous f := Metric.continuous_infEDist
    refine ⟨fun i => match i with | 0 => ∅ | i + 1 => {x | ((i + 1 : ℕ) : ENNReal)⁻¹ ≤ f x}, rfl,
      fun i => ?_, fun i => ?_, ?_⟩
    · cases i with
      | zero => exact isCompact_empty
      | succ i => exact (isClosed_le continuous_const hf).isCompact
    · cases i with
      | zero => exact empty_subset _
      | succ i =>
        refine Subset.trans (fun x (hx : _ ≤ f x) => ?_) (interior_maximal (t := {x |
          ((i + 1 + 1 : ℕ) : ENNReal)⁻¹ < f x}) (fun x (hx : _ < f x) => (le_of_lt hx : _ ≤ f x))
          (isOpen_lt continuous_const hf))
        exact lt_of_lt_of_le (ENNReal.inv_lt_inv.2 (by exact_mod_cast Nat.lt_succ_self _)) hx
    · ext x
      rw [mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        cases i with
        | zero => exact hi.elim
        | succ i =>
          by_contra hx
          have h1 : f x = 0 := Metric.infEDist_zero_of_mem hx
          have h2 : ((i + 1 : ℕ) : ENNReal)⁻¹ ≤ f x := hi
          rw [h1, nonpos_iff_eq_zero, ENNReal.inv_eq_zero] at h2
          exact ENNReal.natCast_ne_top _ h2
      · intro hx
        have h1 : f x ≠ 0 := fun h1 =>
          ((Metric.mem_iff_infEDist_zero_of_closed hO.isClosed_compl).2 h1) hx
        obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt h1
        exact ⟨i + 1, le_trans (ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.le_succ i)) hi.le⟩
  have hKm : Monotone K := monotone_nat_of_le_succ fun i => (hKi i).trans interior_subset
  let N : ℕ → Set X := fun i => interior (K (i + 2)) \ K (i - 1)
  have hN : ∀ i, IsOpen (N i) := fun i => isOpen_interior.sdiff (hKc _).isClosed
  have hNO : ∀ i, N i ⊆ O := fun i x hx => hKO ▸ mem_iUnion.2 ⟨_, interior_subset hx.1⟩
  have hNd : ∀ i j, i + 3 ≤ j → Disjoint (N i) (N j) := fun i j hij =>
    Set.disjoint_left.2 fun x hx hx' => hx'.2 (hKm (by omega) (interior_subset hx.1))
  have hU : ∀ i, ∃ L : List (Set X), (∀ B ∈ L, B ∈ 𝓑) ∧ K (i + 1) \ interior (K i) ⊆ uns L ∧
      uns L ⊆ N i := by
    intro i
    have h1 : IsCompact (K (i + 1) \ interior (K i)) := (hKc _).diff isOpen_interior
    refine h1.induction_on (p := fun S => ∃ L : List (Set X), (∀ B ∈ L, B ∈ 𝓑) ∧ S ⊆ uns L ∧ uns L ⊆ N i)
      ⟨[], by simp, by simp, by simp [uns]⟩ (fun S T hST ⟨L, h1, h2, h3⟩ => ⟨L, h1, hST.trans h2, h3⟩)
      (fun S T ⟨L, h1, h2, h3⟩ ⟨L', h1', h2', h3'⟩ => ⟨L ++ L', fun B hB =>
        (List.mem_append.1 hB).elim (h1 B) (h1' B), by
          rw [uns_append]; exact union_subset_union h2 h2', by
          rw [uns_append]; exact union_subset h3 h3'⟩) fun x hx => ?_
    obtain ⟨B, hB, hxB, hBN⟩ := hb (N i) (hNO i) (hN i) x ⟨hKi _ hx.1, fun h2 => by
      cases i with
      | zero => rw [Nat.zero_sub, hK0] at h2; exact h2
      | succ i => exact hx.2 (hKi i h2)⟩
    exact ⟨B, mem_nhdsWithin_of_mem_nhds ((h.op B hB).mem_nhds hxB), [B], by simpa using hB,
      by simp [uns], by simpa [uns] using hBN⟩
  choose L hL1 hL2 hL3 using hU
  have hUo : ∀ i, IsOpen (uns (L i)) := fun i => h.un_op (hL1 i)
  have hfin : ∀ (J : ℕ → Prop) (m : ℕ), ∃ L' : List (Set X), (∀ B ∈ L', B ∈ 𝓑) ∧
      uns L' = ⋃ j, ⋃ (_ : J j ∧ j < m), uns (L j) := by
    intro J m
    induction m with
    | zero => exact ⟨[], by simp, by simp [uns]⟩
    | succ m ih =>
      obtain ⟨L', h1, h2⟩ := ih
      by_cases hJ : J m
      · refine ⟨L m ++ L', fun B hB => (List.mem_append.1 hB).elim (hL1 m B) (h1 B), ?_⟩
        rw [uns_append, h2]
        ext x
        simp only [mem_union, mem_iUnion, exists_prop]
        constructor
        · rintro (hx | ⟨j, hj, hx⟩)
          exacts [⟨m, ⟨hJ, by omega⟩, hx⟩, ⟨j, ⟨hj.1, by omega⟩, hx⟩]
        · rintro ⟨j, hj, hx⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj.2 with h | rfl
          exacts [Or.inr ⟨j, ⟨hj.1, h⟩, hx⟩, Or.inl hx]
      · refine ⟨L', h1, h2.trans ?_⟩
        ext x
        simp only [mem_iUnion, exists_prop]
        refine exists_congr fun j => and_congr_left fun _ => and_congr_right fun hj => ?_
        have : j ≠ m := by rintro rfl; exact hJ hj
        omega
  let Z : (ℕ → Prop) → Set X := fun J => ⋃ j, ⋃ (_ : J j), uns (L j)
  have hZo : ∀ J, IsOpen (Z J) := fun J => isOpen_iUnion fun j => isOpen_iUnion fun _ => hUo j
  have key : ∀ (r : ℕ) (J : ℕ → Prop), P (Z (fun j => j % 3 = r % 3) ∩ Z J) := by
    intro r J
    have h1 : Z (fun j => j % 3 = r % 3) ∩ Z J = ⋃ k, uns (L (3 * k + r % 3)) ∩ Z J := by
      rw [← iUnion_inter]
      congr 1
      ext x
      simp only [Z, mem_iUnion, exists_prop]
      constructor
      · rintro ⟨j, hj, hx⟩
        exact ⟨j / 3, by rwa [show 3 * (j / 3) + r % 3 = j by omega]⟩
      · rintro ⟨k, hx⟩; exact ⟨_, by omega, hx⟩
    rw [h1]
    refine h.d _ (fun k => (hUo _).inter (hZo J)) (fun i j hij => ?_) fun k => ?_
    · refine Disjoint.mono (inter_subset_left.trans (hL3 _)) (inter_subset_left.trans (hL3 _)) ?_
      rcases lt_or_gt_of_ne hij with h | h
      exacts [hNd _ _ (by omega), (hNd _ _ (by omega)).symm]
    · obtain ⟨L', h2, h3⟩ := hfin J (3 * k + r % 3 + 3)
      obtain ⟨L'', h4, h5⟩ := h.un_inter (hL1 (3 * k + r % 3)) h2
      have h6 : uns (L (3 * k + r % 3)) ∩ Z J = uns L'' := by
        rw [h5, h3]
        ext x
        simp only [Z, mem_inter_iff, mem_iUnion, exists_prop]
        refine and_congr_right fun hx => exists_congr fun j => ⟨fun h => ⟨⟨h.1, ?_⟩, h.2⟩, fun h =>
          ⟨h.1.1, h.2⟩⟩
        by_contra h7
        exact (hNd _ _ (not_lt.1 h7)).le_bot ⟨hL3 _ hx, hL3 _ h.2⟩
      rw [h6]; exact h.un _ L'' rfl h4
  have key' : ∀ r, P (Z fun j => j % 3 = r % 3) := fun r => by
    have := key r (fun j => j % 3 = r % 3); rwa [inter_self] at this
  have h2 := h.u _ _ (hZo _) (hZo _) (key' 0) (key' 1) (key 0 _)
  have h3 := h.u _ _ ((hZo _).union (hZo _)) (hZo _) h2 (key' 2) (by
    have := key 2 (fun j => j % 3 ≠ 2)
    convert this using 1
    rw [inter_comm]
    congr 1
    ext x
    simp only [Z, mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro (⟨j, hj, hx⟩ | ⟨j, hj, hx⟩) <;> exact ⟨j, by omega, hx⟩
    · rintro ⟨j, hj, hx⟩
      rcases (by omega : j % 3 = 0 % 3 ∨ j % 3 = 1 % 3) with h | h
      exacts [Or.inl ⟨j, h, hx⟩, Or.inr ⟨j, h, hx⟩])
  convert h3 using 1
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have h4 : ∃ i, x ∈ K i := by rw [← hKO] at hx; exact mem_iUnion.1 hx
    have h5 := Nat.find_spec h4
    have h6 : ∃ j, x ∈ uns (L j) := by
      cases h7 : Nat.find h4 with
      | zero => rw [h7, hK0] at h5; exact h5.elim
      | succ i =>
        rw [h7] at h5
        exact ⟨i, hL2 i ⟨h5, fun h8 => Nat.find_min h4 (by omega) (interior_subset h8)⟩⟩
    obtain ⟨j, hj⟩ := h6
    have h7 : ∀ r, j % 3 = r % 3 → x ∈ Z fun j => j % 3 = r % 3 := fun r hr => by
      simp only [Z, mem_iUnion, exists_prop]; exact ⟨j, hr, hj⟩
    rcases (by omega : j % 3 = 0 % 3 ∨ j % 3 = 1 % 3 ∨ j % 3 = 2 % 3) with h | h | h
    exacts [Or.inl (Or.inl (h7 0 h)), Or.inl (Or.inr (h7 1 h)), Or.inr (h7 2 h)]
  · have h8 : ∀ J, Z J ⊆ O := fun J => iUnion_subset fun j => iUnion_subset fun _ =>
      (hL3 j).trans (hNO j)
    exact union_subset (union_subset (h8 _) (h8 _)) (h8 _)
end
variable [TopologicalSpace M] [ChartedSpace (E n) M]
def bo (l r : E n) : Set (E n) := {x | ∀ i, x i ∈ Ioo (l i) (r i)}
lemma bo_open (l r : E n) : IsOpen (bo l r) := by
  simp only [bo, setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
def Bx (b : M) : Set (Set M) := {B | B = ∅ ∨ ∃ l r : E n, (∀ i, l i < r i) ∧
  bo l r ⊆ (chartAt (E n) b).target ∧ B = (chartAt (E n) b).source ∩ chartAt (E n) b ⁻¹' bo l r}
lemma Bx_inter {b : M} {B B' : Set M} (h : B ∈ Bx (n := n) b) (h' : B' ∈ Bx (n := n) b) :
    B ∩ B' ∈ Bx (n := n) b := by
  rcases h with rfl | ⟨l, r, h1, h2, rfl⟩
  · exact Or.inl (empty_inter _)
  rcases h' with rfl | ⟨l', r', h1', h2', rfl⟩
  · exact Or.inl (inter_empty _)
  have h3 : bo l r ∩ bo l' r' = bo (l ⊔ l') (r ⊓ r') := by
    ext x
    simp only [bo, mem_inter_iff, mem_setOf_eq, ← forall_and]
    refine forall_congr' fun i => ?_
    simp only [mem_Ioo, Pi.sup_apply, Pi.inf_apply, sup_lt_iff, lt_inf_iff]; tauto
  rw [← inter_inter_distrib_left, ← preimage_inter, h3]
  by_cases h4 : ∀ i, (l ⊔ l') i < (r ⊓ r') i
  · exact Or.inr ⟨_, _, h4, h3 ▸ inter_subset_left.trans h2, rfl⟩
  · left
    obtain ⟨i, hi⟩ := not_forall.1 h4
    refine eq_empty_of_forall_notMem fun x hx => hi ?_
    have := hx.2 i
    exact this.1.trans this.2
lemma Bx_basis (b : M) {O : Set M} (hO : IsOpen O) (h : O ⊆ (chartAt (E n) b).source) {x : M}
    (hx : x ∈ O) : ∃ B ∈ Bx (n := n) b, x ∈ B ∧ B ⊆ O := by
  let e := chartAt (E n) b
  have h1 : IsOpen (e.target ∩ e.symm ⁻¹' O) := e.symm.continuousOn.isOpen_inter_preimage e.open_target hO
  obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 h1 (e x) ⟨e.map_source (h hx), by
    rw [mem_preimage, e.left_inv (h hx)]; exact hx⟩
  have h3 : bo (fun i => e x i - ε) (fun i => e x i + ε) ⊆ Metric.ball (e x) ε := fun y hy => by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(hy i).1, (hy i).2]
  refine ⟨_, Or.inr ⟨_, _, fun i => by linarith, (h3.trans h2).trans inter_subset_left, rfl⟩,
    ⟨h hx, fun i => ⟨by linarith, by linarith⟩⟩, fun y hy => ?_⟩
  have := (h2 (h3 hy.2)).2
  rwa [mem_preimage, e.left_inv hy.1] at this
lemma Bx_cell [CompactSpace M] [T2Space M] (ha : PositiveAtlas n M) (b : M) {l r : E n}
    (h1 : ∀ i, l i < r i) (h2 : bo l r ⊆ (chartAt (E n) b).target) :
    ∃ φ ψ, OCell (n := n) ((chartAt (E n) b).source ∩ chartAt (E n) b ⁻¹' bo l r) φ ψ := by
  let e := chartAt (E n) b
  let g : ∀ _ : Fin n, ℝ → ℝ := fun i t => Real.tan (Real.pi * ((t - l i) / (r i - l i) - 1 / 2))
  let g' : ∀ _ : Fin n, ℝ → ℝ := fun i t => l i + (r i - l i) * (Real.arctan t / Real.pi + 1 / 2)
  have hr : ∀ i, 0 < r i - l i := fun i => sub_pos.2 (h1 i)
  have hπ := Real.pi_pos
  have h3 : ∀ i, ∀ t ∈ Ioo (l i) (r i), Real.pi * ((t - l i) / (r i - l i) - 1 / 2) ∈
      Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun i t ht => by
    have h4 : 0 < (t - l i) / (r i - l i) := div_pos (sub_pos.2 ht.1) (hr i)
    have h5 : (t - l i) / (r i - l i) < 1 := (div_lt_one (hr i)).2 (by linarith [ht.2])
    constructor <;> nlinarith
  have hg : ∀ i, ContinuousOn (g i) (Ioo (l i) (r i)) := fun i =>
    Real.continuousOn_tan_Ioo.comp (Continuous.continuousOn (by fun_prop)) (h3 i)
  have hg' : ∀ i t, g' i t ∈ Ioo (l i) (r i) := fun i t => by
    have h4 := Real.arctan_lt_pi_div_two t
    have h5 := Real.neg_pi_div_two_lt_arctan t
    have h6 : -(1 / 2) < Real.arctan t / Real.pi := by rw [lt_div_iff₀ hπ]; linarith
    have h7 : Real.arctan t / Real.pi < 1 / 2 := by rw [div_lt_iff₀ hπ]; linarith
    constructor <;> simp only [g'] <;> nlinarith [hr i]
  have hgg : ∀ i t, g i (g' i t) = t := fun i t => by
    simp only [g, g']
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hr i).ne', add_sub_cancel_right,
      mul_div_cancel₀ _ hπ.ne', Real.tan_arctan]
  have hg'g : ∀ i, ∀ t ∈ Ioo (l i) (r i), g' i (g i t) = t := fun i t ht => by
    simp only [g, g']
    rw [Real.arctan_tan (h3 i t ht).1 (h3 i t ht).2, mul_div_cancel_left₀ _ hπ.ne', sub_add_cancel,
      mul_div_cancel₀ _ (hr i).ne', add_sub_cancel]
  have hmono : ∀ i, StrictMonoOn (g i) (Ioo (l i) (r i)) := fun i s hs t ht hst => by
    refine Real.strictMonoOn_tan (h3 i s hs) (h3 i t ht) ?_
    have := (div_lt_div_iff_of_pos_right (hr i)).2 (sub_lt_sub_right hst (l i))
    nlinarith
  let O := e.source ∩ e ⁻¹' bo l r
  let φ : M → E n := fun x i => g i (e x i)
  let ψ : E n → M := fun y => e.symm fun i => g' i (y i)
  have hO : IsOpen O := e.continuousOn.isOpen_inter_preimage e.open_source (bo_open l r)
  have hc : Cell O φ ψ :=
    { op := hO
      cφ := continuousOn_pi.2 fun i => (hg i).comp (((continuous_apply i).comp_continuousOn
        e.continuousOn).mono inter_subset_left) fun x hx => hx.2 i
      cψ := e.symm.continuousOn.comp_continuous (continuous_pi fun i => by
        simp only [g']; exact (continuous_const.add (continuous_const.mul
          (((Real.continuous_arctan.comp (continuous_apply i)).div_const _).add continuous_const))))
        fun y => h2 fun i => hg' i _
      mem := fun y => ⟨e.map_target (h2 fun i => hg' i _), by
        rw [mem_preimage, e.right_inv (h2 fun i => hg' i _)]; exact fun i => hg' i _⟩
      l := fun y => funext fun i => by
        simp only [φ, ψ]; rw [e.right_inv (h2 fun i => hg' i _)]; exact hgg i _
      r := fun x hx => by
        have : (fun i => g' i (g i (e x i))) = e x := funext fun i => hg'g i _ (hx.2 i)
        simp only [φ, ψ, this]; exact e.left_inv hx.1 }
  refine ⟨φ, ψ, hc, fun x hx w hw => ?_⟩
  obtain ⟨hw1, O₁, hO₁, hx₁, hw2⟩ := hw
  obtain ⟨O₂, hO₂, hx₂, hw3⟩ := chart_change ha (x := x) (b := b) hx.1
  have hO₃ : IsOpen (O₁ ∩ O₂ ∩ O) := (hO₁.inter hO₂).inter hO
  have h4 : Ω (fun y => φ y - φ x) - Ω (fun y => e y - e x) ∈ Ex (O₁ ∩ O₂ ∩ O) {x} n := by
    refine Ω_same hO₃ ((hc.cφ.mono inter_subset_right).sub continuousOn_const)
      ((e.continuousOn.mono (inter_subset_right.trans inter_subset_left)).sub continuousOn_const)
      fun y hy hyx => ?_
    have h5 : e y ≠ e x := fun h => hyx (e.injOn hy.2.1 hx.1 h)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h5
    refine ⟨j, ?_⟩
    rcases lt_or_gt_of_ne hj with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (hmono j (hy.2.2 j) (hx.2 j) h)) (sub_neg.2 h)
    · exact mul_pos (sub_pos.2 (hmono j (hx.2 j) (hy.2.2 j) h)) (sub_pos.2 h)
  have h5 : w - Ω (fun y => φ y - φ x) ∈ Ex (O₁ ∩ O₂ ∩ O) {x} n := by
    have := sub_mem (sub_mem (Ex_sub (inter_subset_left.trans inter_subset_left) _ hw2)
      (Ex_sub (inter_subset_left.trans inter_subset_right) _ hw3)) h4
    convert this using 1; abel
  have h6 := Ex_pull (O := O₁ ∩ O₂ ∩ O) (S := {x}) (O' := ψ ⁻¹' (O₁ ∩ O₂ ∩ O)) (S' := {φ x})
    (hO₃.preimage hc.cψ) hc.cψ.continuousOn (fun _ h => h) (fun y hy => by
      have : ψ y = x := hy.2
      rw [mem_singleton_iff, ← this, hc.l]) h5
  have h7 : pull ψ (Ω fun y => φ y - φ x) = Ω fun y => y - φ x := by
    rw [pull_Ω]; simp only [hc.l]
  rw [map_sub, h7] at h6
  have hx3 : φ x ∈ ψ ⁻¹' (O₁ ∩ O₂ ∩ O) := by rw [mem_preimage, hc.r x hx]; exact ⟨⟨hx₁, hx₂⟩, hx⟩
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_mem_nhds_isClosed_subset ((hO₃.preimage hc.cψ).mem_nhds hx3)
  have h8 : pull ψ w - Ω (fun y => y - φ x) ∈ Ex univ {φ x} n := by
    refine glob (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hA1))
      (hA2.closure_eq.trans_subset hA3) (V_sub (O' := univ \ {φ x}) (sub_mem ?_ ?_) fun y hy =>
        ⟨trivial, fun h => hy.2 (by rw [mem_singleton_iff.1 h]; exact hx3)⟩) h6
    · exact V_sub (V_pull hw1 isOpen_univ hc.cψ.continuousOn) fun y hy => ⟨trivial, trivial, fun h =>
        hy.2 (by rw [mem_singleton_iff, ← hc.l y]; exact congrArg φ h)⟩
    · exact V_sub (V_Ω isOpen_univ (Continuous.continuousOn (by fun_prop))) fun y hy =>
        ⟨trivial, fun h => hy.2 (sub_eq_zero.1 h)⟩
  have h9 : ∀ i, |φ x i| ≤ ‖φ x‖ := fun i => norm_le_pi_norm (φ x) i
  refine ⟨‖φ x‖, ?_⟩
  have := add_mem (Ex_mono (S' := bx n ‖φ x‖) (fun y hy => by
    rw [mem_singleton_iff.1 hy.2]; exact fun i => abs_le.1 (h9 i)) _ h8) (Ω_move (φ x) h9)
  rwa [sub_add_sub_cancel] at this
theorem bredon [CompactSpace M] [T2Space M] (ha : PositiveAtlas n M) (P : Set M → Prop) (h0 : P ∅)
    (hc : ∀ O φ ψ, OCell (n := n) O φ ψ → P O)
    (hu : ∀ O₁ O₂, IsOpen O₁ → IsOpen O₂ → P O₁ → P O₂ → P (O₁ ∩ O₂) → P (O₁ ∪ O₂))
    (hd : ∀ O : ℕ → Set M, (∀ i, IsOpen (O i)) → (Pairwise fun i j => Disjoint (O i) (O j)) →
      (∀ i, P (O i)) → P (⋃ i, O i)) {O : Set M} (hO : IsOpen O) : P O := by
  classical
  haveI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (E n) M
  have h1 : ∀ b : M, Br (Bx (n := n) b) P := fun b =>
    { op := by
        rintro B (rfl | ⟨l, r, -, -, rfl⟩)
        exacts [isOpen_empty, (chartAt (E n) b).continuousOn.isOpen_inter_preimage
          (chartAt (E n) b).open_source (bo_open l r)]
      i := fun B hB B' hB' => Bx_inter hB hB'
      e := h0
      b := by
        rintro B (rfl | ⟨l, r, h1, h2, rfl⟩)
        · exact h0
        · obtain ⟨φ, ψ, h⟩ := Bx_cell ha b h1 h2
          exact hc _ φ ψ h
      u := hu
      d := hd }
  have h2 : ∀ (b : M) (O : Set M), IsOpen O → O ⊆ (chartAt (E n) b).source → P O := fun b O hO h =>
    (h1 b).local hO fun O' h' hO' x hx => Bx_basis b hO' (h'.trans h) hx
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun b : M => (chartAt (E n) b).source)
    (fun b => (chartAt (E n) b).open_source) fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩
  have h3 : ∀ (F : Finset M) (O : Set M), IsOpen O → O ⊆ ⋃ b ∈ F, (chartAt (E n) b).source → P O := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro O _ h; rw [show O = ∅ by simpa using h]; exact h0
    | insert b F _ ih =>
      intro O hO h
      have h4 : O = O ∩ (chartAt (E n) b).source ∪ O ∩ ⋃ b ∈ F, (chartAt (E n) b).source := by
        rw [← inter_union_distrib_left]
        exact (inter_eq_left.2 (by rwa [Finset.set_biUnion_insert] at h)).symm
      have h5 : IsOpen (O ∩ (chartAt (E n) b).source) := hO.inter (chartAt (E n) b).open_source
      have h6 : IsOpen (O ∩ ⋃ b ∈ F, (chartAt (E n) b).source) :=
        hO.inter (isOpen_biUnion fun b _ => (chartAt (E n) b).open_source)
      rw [h4]
      exact hu _ _ h5 h6 (h2 b _ h5 inter_subset_right) (ih _ h6 inter_subset_right)
        (h2 b _ (h5.inter h6) (inter_subset_left.trans inter_subset_right))
  exact h3 F O hO ((subset_univ _).trans hF)
theorem orient [CompactSpace M] [T2Space M] (ha : PositiveAtlas n M) :
    ∃ lam : Cochain M n →ₗ[ℝ] ℝ, (∀ c ∈ Ex univ univ n, lam c = 0) ∧
      (∀ x w, Pt x w → lam w = 1) ∧ (∀ O : Set M, IsOpen O → DU lam O) ∧
      PA n (univ : Set M) := by
  haveI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (E n) M
  have h1 : ∀ O : Set M, IsOpen O → PA n O := fun O hO => bredon ha (PA n) PA.empty
    (fun O φ ψ h => h.pa) (fun O₁ O₂ h₁ h₂ h1 h2 h12 => by
      obtain ⟨A, h, h'⟩ := part h₁ h₂; exact PA.union h h' h1 h2 h12)
    (fun O hO hd h => PA.disj hO hd h) hO
  obtain ⟨lam, h2, h3⟩ := (h1 univ isOpen_univ).ex
  have hp : ∀ x w, Pt x w → lam w = 1 := fun x w => h3 x trivial w
  refine ⟨lam, h2, hp, fun O hO => ?_, h1 _ isOpen_univ⟩
  exact bredon ha (DU lam) DU.empty (fun O φ ψ h => h.du h2 hp) (fun O₁ O₂ h₁ h₂ h3 h4 h34 => by
      obtain ⟨A, h, h'⟩ := part h₁ h₂
      exact DU.union h2 h h' h3 h4 h34 ((h1 _ (h₁.inter h₂)).top _ (Nat.lt_succ_self n)))
    (fun O hO hd h => DU.disj h2 hO hd h) hO
end MO362233Germ
namespace MO362233Lagr
def Lagr {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
    (L : Submodule ℝ V) : Prop := ∀ x, x ∈ L ↔ ∀ y ∈ L, B x y = 0
variable {ι : Type*} [Fintype ι]
noncomputable def dg (w : ι → ℝ) : LinearMap.BilinForm ℝ (ι → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, w i * x i * y i)
    (by
      intro x x' y
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring)
    (by
      intro c x y
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by
      intro x y y'
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring)
    (by
      intro c x y
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
lemma dg_apply (w x y : ι → ℝ) : dg w x y = ∑ i, w i * x i * y i := rfl
lemma dg_neg (w x y : ι → ℝ) : dg (-w) x y = - dg w x y := by
  rw [dg_apply, dg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp
lemma finrank_le (w : ι → ℝ) (hw : ∀ i, w i = 1 ∨ w i = -1) {L : Submodule ℝ (ι → ℝ)}
    (hL : Lagr (dg w) L) : Module.finrank ℝ L ≤ Fintype.card {i // w i = 1} := by
  classical
  let r : L →ₗ[ℝ] ({i // w i = 1} → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (Subtype.val : {i // w i = 1} → ι)).comp L.subtype
  have hr : Function.Injective r := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, hx⟩ h
    have h1 : ∀ i, w i = 1 → x i = 0 := fun i hi => congrFun h ⟨i, hi⟩
    have h2 : ∑ i, x i ^ 2 = 0 := by
      have h3 := (hL x).mp hx x hx
      rw [dg_apply] at h3
      rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← h3]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hw i with hi | hi
      · rw [h1 i hi]; ring
      · rw [hi]; ring
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).mp h2
    apply Subtype.ext
    funext i
    exact pow_eq_zero_iff two_ne_zero |>.mp (h4 i (Finset.mem_univ i))
  simpa using LinearMap.finrank_le_finrank_of_injective hr
lemma two_finrank (w : ι → ℝ) (hw : ∀ i, w i = 1 ∨ w i = -1) {L : Submodule ℝ (ι → ℝ)}
    (hL : Lagr (dg w) L) : 2 * Module.finrank ℝ L = Fintype.card ι := by
  classical
  have hrefl : (dg w).IsRefl := by
    intro x y h
    rw [dg_apply] at h ⊢
    rw [← h]; exact Finset.sum_congr rfl fun i _ => by ring
  have hnd : (dg w).Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl).mpr fun x hx => ?_
    funext i
    have h1 := hx (Pi.single i 1)
    rw [dg_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h1
    rcases hw i with h | h <;> simpa [h] using h1
  have h1 := LinearMap.BilinForm.finrank_orthogonal hnd L
  have h2 : (dg w).orthogonal L = L := by
    ext x
    rw [LinearMap.BilinForm.mem_orthogonal_iff, hL x]
    exact ⟨fun h y hy => hrefl _ _ (h y hy), fun h y hy => hrefl _ _ (h y hy)⟩
  have h3 := Submodule.finrank_le L
  rw [h2, Module.finrank_fintype_fun_eq_card] at h1
  rw [Module.finrank_fintype_fun_eq_card] at h3
  omega
lemma card_split (w : ι → ℝ) (hw : ∀ i, w i = 1 ∨ w i = -1) :
    Fintype.card {i // w i = 1} + Fintype.card {i // w i = -1} = Fintype.card ι := by
  classical
  have e : Fintype.card {i // w i = -1} = Fintype.card {i // ¬ w i = 1} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i => by
      rcases hw i with h | h <;> rw [h] <;> norm_num)
  have h1 := Fintype.card_subtype_compl (fun i => w i = 1)
  have h2 := Fintype.card_subtype_le (fun i => w i = 1)
  omega
theorem index_eq (w : ι → ℝ) (hw : ∀ i, w i = 1 ∨ w i = -1) {L : Submodule ℝ (ι → ℝ)}
    (hL : Lagr (dg w) L) : Fintype.card {i // w i = 1} = Fintype.card {i // w i = -1} := by
  have h1 := finrank_le w hw hL
  have h2 := finrank_le (-w) (fun i => by
    rcases hw i with h | h <;> simp [h]) (L := L) (fun x => by
      rw [hL x]; simp only [dg_neg, neg_eq_zero])
  have h3 := two_finrank w hw hL
  have h4 := card_split w hw
  have h5 : Fintype.card {i // (-w) i = 1} = Fintype.card {i // w i = -1} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp [neg_eq_iff_eq_neg])
  omega
theorem exists_lagr (w : ι → ℝ) (hw : ∀ i, w i = 1 ∨ w i = -1)
    (h : Fintype.card {i // w i = 1} = Fintype.card {i // w i = -1}) :
    ∃ L : Submodule ℝ (ι → ℝ), Lagr (dg w) L := by
  classical
  obtain ⟨σ⟩ : Nonempty ({i // w i = 1} ≃ {i // w i = -1}) := ⟨Fintype.equivOfCardEq h⟩
  have hsum : ∀ x y : ι → ℝ, dg w x y =
      ∑ i : {i // w i = 1}, (x i * y i - x (σ i) * y (σ i)) := by
    intro x y
    rw [dg_apply, ← Fintype.sum_subtype_add_sum_subtype (fun i => w i = 1), Finset.sum_sub_distrib,
      sub_eq_add_neg]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [i.2, one_mul]
    · let τ : {i // w i = -1} ≃ {i // ¬ w i = 1} := Equiv.subtypeEquivRight fun i => by
        rcases hw i with h | h <;> rw [h] <;> norm_num
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp (σ.trans τ)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : ((σ.trans τ) i).1 = (σ i).1 := rfl
      rw [h1, (σ i).2]; ring
  refine ⟨⨅ i : {i // w i = 1}, LinearMap.ker
    (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i.1 - LinearMap.proj (σ i).1), fun x => ?_⟩
  have hm : ∀ x : ι → ℝ, x ∈ (⨅ i : {i // w i = 1}, LinearMap.ker
      (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i.1 - LinearMap.proj (σ i).1)) ↔
      ∀ i : {i // w i = 1}, x i = x (σ i) := by
    intro x
    simp [Submodule.mem_iInf, sub_eq_zero]
  constructor
  · intro hx y hy
    rw [hm] at hx hy
    rw [hsum]
    exact Finset.sum_eq_zero fun i _ => by rw [hx i, hy i, sub_self]
  · intro hx
    rw [hm]
    intro i
    have hne : ∀ (a : {i // w i = 1}) (b : {i // w i = -1}), a.1 ≠ b.1 := by
      intro a b hab
      have h1 := a.2
      rw [hab, b.2] at h1
      norm_num at h1
    have h1 := hx (Pi.single i.1 1 + Pi.single (σ i).1 1) (by
      rw [hm]
      intro j
      by_cases hij : j = i
      · subst hij; simp [hne j (σ j), (hne j (σ j)).symm]
      · have h2 : j.1 ≠ i.1 := fun h => hij (Subtype.ext h)
        have h3 : (σ j).1 ≠ (σ i).1 := fun h => hij (σ.injective (Subtype.ext h))
        simp [h2, h3, hne j (σ i), (hne i (σ j)).symm])
    rw [hsum, Finset.sum_eq_single i] at h1
    · simpa [hne i (σ i), (hne i (σ i)).symm, sub_eq_zero] using h1
    · intro j _ hij
      have h2 : j.1 ≠ i.1 := fun h => hij (Subtype.ext h)
      have h3 : (σ j).1 ≠ (σ i).1 := fun h => hij (σ.injective (Subtype.ext h))
      simp [h2, h3, hne j (σ i), (hne i (σ j)).symm]
    · simp
lemma Lagr.congr {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    {B : LinearMap.BilinForm ℝ V} {B' : LinearMap.BilinForm ℝ V'} (e : V ≃ₗ[ℝ] V')
    (he : ∀ x y, B' (e x) (e y) = B x y) {L : Submodule ℝ V} (hL : Lagr B L) :
    Lagr B' (L.map e.toLinearMap) := by
  intro x
  obtain ⟨x, rfl⟩ := e.surjective x
  constructor
  · rintro ⟨x', hx', hxx⟩ _ ⟨y, hy, rfl⟩
    have : x' = x := e.injective hxx
    subst this
    exact (he _ _).trans ((hL _).mp hx' y hy)
  · intro h
    exact ⟨x, (hL x).mpr fun y hy => by rw [← he]; exact h _ ⟨y, hy, rfl⟩, rfl⟩
lemma sylvester {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hs : ∀ x y, B x y = B y x)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∃ (w : Fin (Module.finrank ℝ V) → ℝ) (e : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ)),
      (∀ i, w i = 1 ∨ w i = -1) ∧ ∀ x y, dg w (e x) (e y) = B x y := by
  let Q : QuadraticForm ℝ V := B.toQuadraticMap
  have hQ : ∀ x y, 2 * B x y = Q (x + y) - Q x - Q y := by
    intro x y
    simp only [Q, LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply]
    rw [hs y x]; ring
  have hsep : LinearMap.SeparatingLeft (QuadraticMap.associated (R := ℝ) Q) := by
    intro x hx
    refine hn x fun y => ?_
    have h1 := hx y
    rw [QuadraticMap.associated_apply, ← hQ] at h1
    simpa using h1
  obtain ⟨w, hw, ⟨e⟩⟩ := QuadraticForm.equivalent_one_neg_one_weighted_sum_squared Q hsep
  refine ⟨w, e.toLinearEquiv, fun i => (hw i).symm, fun x y => ?_⟩
  have h1 : ∀ z, QuadraticMap.weightedSumSquares ℝ w (e z) = Q z := e.map_app
  have h2 : ∀ u v : Fin (Module.finrank ℝ V) → ℝ, 2 * dg w u v =
      QuadraticMap.weightedSumSquares ℝ w (u + v) - QuadraticMap.weightedSumSquares ℝ w u -
        QuadraticMap.weightedSumSquares ℝ w v := by
    intro u v
    simp only [QuadraticMap.weightedSumSquares_apply, dg_apply, smul_eq_mul, Pi.add_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := h2 (e x) (e y)
  have h4 : e x + e y = e (x + y) := (map_add e.toLinearEquiv x y).symm
  rw [h4, h1, h1, h1, ← hQ] at h3
  exact mul_left_cancel₀ two_ne_zero h3
theorem lagr_divide {V N : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N] (B : LinearMap.BilinForm ℝ V)
    (C : LinearMap.BilinForm ℝ N) (hs : ∀ x y, B x y = B y x) (hs' : ∀ x y, C x y = C y x)
    (hn : ∀ x, (∀ y, B x y = 0) → x = 0) (hn' : ∀ x, (∀ y, C x y = 0) → x = 0) (r : ℕ)
    (L : Submodule ℝ ((Fin (r + 1) → V) × N))
    (hL : ∀ x, x ∈ L ↔ ∀ y ∈ L, ∑ i, B (x.1 i) (y.1 i) + C x.2 y.2 = 0)
    (LN : Submodule ℝ N) (hLN : Lagr C LN) : ∃ LV : Submodule ℝ V, Lagr B LV := by
  classical
  obtain ⟨w, e, hw, he⟩ := sylvester B hs hn
  obtain ⟨w', e', hw', he'⟩ := sylvester C hs' hn'
  let W : (Fin (r + 1) × Fin (Module.finrank ℝ V)) ⊕ Fin (Module.finrank ℝ N) → ℝ :=
    Sum.elim (fun p => w p.2) w'
  have hW : ∀ i, W i = 1 ∨ W i = -1 := by
    rintro (p | j)
    · exact hw p.2
    · exact hw' j
  let E : ((Fin (r + 1) → V) × N) ≃ₗ[ℝ]
      ((Fin (r + 1) × Fin (Module.finrank ℝ V)) ⊕ Fin (Module.finrank ℝ N) → ℝ) :=
    { toFun := fun x => Sum.elim (fun p => e (x.1 p.1) p.2) (e' x.2)
      invFun := fun u => (fun i => e.symm fun j => u (Sum.inl (i, j)), e'.symm fun j => u (Sum.inr j))
      map_add' := by
        intro x y; funext i
        rcases i with p | j <;> simp
      map_smul' := by
        intro c x; funext i
        rcases i with p | j <;> simp
      left_inv := by
        intro x
        refine Prod.ext (funext fun i => ?_) ?_
        · exact e.symm_apply_apply (x.1 i)
        · exact e'.symm_apply_apply x.2
      right_inv := by
        intro u; funext i
        rcases i with p | j <;> simp }
  have hE : ∀ x y, dg W (E x) (E y) = ∑ i, B (x.1 i) (y.1 i) + C x.2 y.2 := by
    intro x y
    rw [dg_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, ← he']
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [← he]; rfl
  have hLE : Lagr (dg W) (L.map E.toLinearMap) := by
    intro x
    obtain ⟨x, rfl⟩ := E.surjective x
    constructor
    · rintro ⟨x', hx', hxx⟩ _ ⟨y, hy, rfl⟩
      have : x' = x := E.injective hxx
      subst this
      exact (hE _ _).trans ((hL _).mp hx' y hy)
    · intro h
      exact ⟨x, (hL x).mpr fun y hy => by rw [← hE]; exact h _ ⟨y, hy, rfl⟩, rfl⟩
  have h1 := index_eq W hW hLE
  have h2 := index_eq w' hw' (hLN.congr e' he')
  have hc : ∀ c : ℝ, Fintype.card {i // W i = c} =
      (r + 1) * Fintype.card {i // w i = c} + Fintype.card {i // w' i = c} := by
    intro c
    simp only [Fintype.card_subtype, Finset.card_filter]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    change (∑ _x : Fin (r + 1), ∑ y, if w y = c then 1 else 0) +
      (∑ j, if w' j = c then 1 else 0) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hc, hc, h2] at h1
  have h3 : Fintype.card {i // w i = 1} = Fintype.card {i // w i = -1} :=
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos r) (Nat.add_right_cancel h1)
  obtain ⟨L', hL'⟩ := exists_lagr w hw h3
  exact ⟨_, hL'.congr e.symm fun x y => by
    rw [← he, e.apply_symm_apply, e.apply_symm_apply]⟩
theorem lagr_of_exact {HW HM HWM : Type*} [AddCommGroup HW] [Module ℝ HW] [AddCommGroup HM]
    [Module ℝ HM] [AddCommGroup HWM] [Module ℝ HWM] (i : HW →ₗ[ℝ] HM) (d : HM →ₗ[ℝ] HWM)
    (B : LinearMap.BilinForm ℝ HM) (P : HW →ₗ[ℝ] HWM →ₗ[ℝ] ℝ)
    (hex : ∀ x, d x = 0 ↔ ∃ w, i w = x) (hs : ∀ x y, B x y = B y x)
    (hadj : ∀ w x, B (i w) x = P w (d x)) (hP : ∀ z, (∀ w, P w z = 0) → z = 0) :
    Lagr B (LinearMap.range i) := by
  intro x
  constructor
  · intro hx y hy
    obtain ⟨w, rfl⟩ := hy
    rw [hs, hadj, (hex x).mpr hx, map_zero]
  · intro h
    exact (hex x).mp (hP _ fun w => by rw [← hadj, hs]; exact h _ ⟨w, rfl⟩)
theorem lagr_of_fiber {HN HP HQ HR : Type*} [AddCommGroup HN] [Module ℝ HN] [AddCommGroup HP]
    [Module ℝ HP] [AddCommGroup HQ] [Module ℝ HQ] [AddCommGroup HR] [Module ℝ HR]
    (rp : HN →ₗ[ℝ] HP) (rq : HN →ₗ[ℝ] HQ) (j : HR →ₗ[ℝ] HN) (B : LinearMap.BilinForm ℝ HN)
    (P : HR →ₗ[ℝ] HQ →ₗ[ℝ] ℝ) (hex : ∀ x, rp x = 0 ↔ ∃ z, j z = x)
    (hs : ∀ x y, B x y = B y x) (hadj : ∀ z x, B (j z) x = P z (rq x))
    (hP : ∀ y, (∀ z, P z y = 0) → y = 0) (hk : ∀ x, rp x = 0 ↔ rq x = 0) :
    Lagr B (LinearMap.ker rp) := by
  intro x
  rw [LinearMap.mem_ker]
  constructor
  · intro hx y hy
    obtain ⟨z, rfl⟩ := (hex y).mp hy
    rw [hs, hadj, (hk x).mp hx, map_zero]
  · intro h
    refine (hk x).mpr (hP _ fun z => ?_)
    rw [← hadj, hs]
    exact h _ ((hex _).mpr ⟨z, rfl⟩)
lemma Lagr.neg {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
    {L : Submodule ℝ V} (hL : Lagr B L) : Lagr (-B) L := by
  intro x
  rw [hL x]
  simp
end MO362233Lagr
namespace MO362233Lagr
lemma reduce {V : Type} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
    (hs : ∀ x y, B x y = B y x)
    (hr : ∀ f : V →ₗ[ℝ] ℝ, (∀ x, (∀ y, B x y = 0) → f x = 0) → ∃ u, ∀ v, f v = B u v) :
    ∃ (V₁ : Submodule ℝ V) (π : V →ₗ[ℝ] V₁), FiniteDimensional ℝ V₁ ∧ (∀ x : V₁, π x = x) ∧
      (∀ x y, B (π x) y = B x y) ∧ ∀ x : V₁, (∀ y : V₁, B x y = 0) → x = 0 := by
  obtain ⟨V₁, hV⟩ := (LinearMap.ker B).exists_isCompl
  let π := V₁.linearProjOfIsCompl _ hV.symm
  have h1 : ∀ x : V₁, π x = x := fun x => Submodule.linearProjOfIsCompl_apply_left _ _
  have h2 : ∀ x y, B (π x) y = B x y := fun x y => by
    have h3 : π (x - π x) = 0 := by rw [map_sub, h1, sub_self]
    have h4 : x - π x ∈ LinearMap.ker B := by
      exact (Submodule.linearProjOfIsCompl_apply_eq_zero_iff hV.symm).1 h3
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h4
    rw [← h4]
  have h5 : ∀ x : V₁, (∀ y : V₁, B x y = 0) → x = 0 := fun x hx => by
    have : (x : V) ∈ LinearMap.ker B := LinearMap.mem_ker.2 (LinearMap.ext fun y => by
      rw [LinearMap.zero_apply, hs, ← h2, hs]; exact hx _)
    exact Subtype.ext ((Submodule.disjoint_def.1 hV.symm.disjoint) x x.2 this)
  refine ⟨V₁, π, ?_, h1, h2, h5⟩
  by_contra h
  let Φ : V₁ →ₗ[ℝ] Module.Dual ℝ V₁ := (B.compl₁₂ V₁.subtype V₁.subtype)
  have h6 : Function.Surjective Φ := fun f => by
    obtain ⟨u, hu⟩ := hr (f ∘ₗ π) fun x hx => by
      have : π x = 0 := h5 _ fun y => by rw [h2]; exact hx _
      rw [LinearMap.comp_apply, this, map_zero]
    refine ⟨π u, LinearMap.ext fun v => ?_⟩
    change B (π u) v = f v
    rw [h2, ← hu, LinearMap.comp_apply, h1]
  have h7 : Cardinal.aleph0 ≤ Module.rank ℝ V₁ := by
    by_contra h8
    exact h (Module.rank_lt_aleph0_iff.1 (not_le.1 h8))
  exact absurd (LinearMap.rank_le_of_surjective Φ h6) (not_le.2 (rank_lt_rank_dual h7))
theorem lagr_div' {V N : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]
    (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ N)
    (hs : ∀ x y, B x y = B y x) (hs' : ∀ x y, C x y = C y x)
    (hr : ∀ f : V →ₗ[ℝ] ℝ, (∀ x, (∀ y, B x y = 0) → f x = 0) → ∃ u, ∀ v, f v = B u v)
    (hr' : ∀ f : N →ₗ[ℝ] ℝ, (∀ x, (∀ y, C x y = 0) → f x = 0) → ∃ u, ∀ v, f v = C u v) (r : ℕ)
    (L : Submodule ℝ ((Fin (r + 1) → V) × N))
    (hL : ∀ x, x ∈ L ↔ ∀ y ∈ L, ∑ i, B (x.1 i) (y.1 i) + C x.2 y.2 = 0)
    (LN : Submodule ℝ N) (hLN : ∀ x, x ∈ LN ↔ ∀ y ∈ LN, C x y = 0) :
    ∃ LV : Submodule ℝ V, ∀ x, x ∈ LV ↔ ∀ y ∈ LV, B x y = 0 := by
  obtain ⟨V₁, π, hf, h1, h2, h3⟩ := reduce B hs hr
  obtain ⟨N₁, ρ, hf', h1', h2', h3'⟩ := reduce C hs' hr'
  have e : ∀ x y, B x (π y) = B x y := fun x y => by rw [hs, h2, hs]
  have e' : ∀ x y, C x (ρ y) = C x y := fun x y => by rw [hs', h2', hs']
  let j : ((Fin (r + 1) → V₁) × N₁) →ₗ[ℝ] (Fin (r + 1) → V) × N :=
    (LinearMap.pi fun i => V₁.subtype ∘ₗ LinearMap.proj i).prodMap N₁.subtype
  obtain ⟨LV, hLV⟩ := lagr_divide (B.compl₁₂ V₁.subtype V₁.subtype) (C.compl₁₂ N₁.subtype N₁.subtype)
    (fun x y => hs x y) (fun x y => hs' x y) h3 h3' r (L.comap j) (fun x => by
      rw [Submodule.mem_comap, hL]
      constructor
      · exact fun h y hy => h _ hy
      · intro h y hy
        have hy' : ((fun i => π (y.1 i), ρ y.2) : (Fin (r + 1) → V₁) × N₁) ∈ L.comap j := by
          rw [Submodule.mem_comap, hL]
          intro z hz
          have := (hL y).1 hy z hz
          convert this using 2
          · exact Finset.sum_congr rfl fun i _ => h2 _ _
          · exact h2' _ _
        have := h _ hy'
        convert this using 2
        · exact Finset.sum_congr rfl fun i _ => (e _ _).symm
        · exact (e' _ _).symm)
    (LN.comap N₁.subtype) (fun x => by
      rw [Submodule.mem_comap, hLN]
      constructor
      · exact fun h y hy => h _ hy
      · intro h y hy
        have := h (ρ y) (by
          rw [Submodule.mem_comap, hLN]
          intro z hz
          exact (h2' _ _).trans ((hLN y).1 hy z hz))
        exact (e' _ _).symm.trans this)
  refine ⟨LV.comap π, fun x => ?_⟩
  rw [Submodule.mem_comap, hLV]
  constructor
  · intro h y hy
    have := h _ hy
    exact ((h2 _ _).symm.trans (e _ _).symm).trans this
  · intro h y hy
    have := h y (by rw [Submodule.mem_comap, h1]; exact hy)
    exact (h2 _ _).trans this
end MO362233Lagr
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
open scoped Manifold ContDiff
variable {M X Y : Type} {p q m n k : ℕ}
section
variable [TopologicalSpace X] [TopologicalSpace Y]
theorem hom_loc {N : Set Y} (hN : IsOpen N) {F : Y × ℝ → X} (hF : ContinuousOn F (N ×ˢ univ))
    {G : Set X} (hG : ∀ y ∈ N, ∀ t, F (y, t) ∈ G) {c : Cochain X p} (hc : δ c ∈ V G) :
    pull (fun y => F (y, 1)) c - pull (fun y => F (y, 0)) c ∈ Ex N univ p := by
  classical
  rcases N.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact V_le_Ex _ _ _ fun _ h => h.elim
  let F' : ↥N × ℝ → X := fun y => F (y.1, y.2)
  have hF' : Continuous F' := hF.comp_continuous (by fun_prop) fun y => ⟨y.1.2, trivial⟩
  have h1 : pull F' c ∈ Cy univ (univ ×ˢ univ) p := ⟨fun x hx => absurd ⟨trivial, trivial⟩ hx.2,
    V_sub (V_pull (c := δ c) hc isOpen_univ hF'.continuousOn) fun y _ => ⟨trivial, hG _ y.1.2 _⟩⟩
  have h2 := hom isClosed_univ h1 0 1
  let r : Y → ↥N := fun y => if h : y ∈ N then ⟨y, h⟩ else ⟨y₀, hy₀⟩
  have hr : ∀ y (h : y ∈ N), r y = ⟨y, h⟩ := fun y h => dif_pos h
  have hrc : ContinuousOn r N := by
    rw [continuousOn_iff_continuous_restrict]
    exact (continuous_id (X := ↥N)).congr fun y => (hr y.1 y.2).symm
  have h3 := Ex_pull (O := univ) (S := univ) (O' := N) (S' := univ) hN hrc (fun _ _ => trivial)
    (fun _ _ => trivial) h2
  have h4 : ∀ t : ℝ, pull (fun y => F (y, t)) c - pull r (pull (fun y => (y, t)) (pull F' c)) ∈ V N :=
    fun t => V_one hN fun s hs => sub_eq_zero.2 (congrArg c (funext fun x => by
      change F (s x, t) = F ((r (s x)).1, t); rw [hr _ (hs x)]))
  have := add_mem h3 (V_le_Ex N univ p (sub_mem (h4 1) (h4 0)))
  convert this using 1
  rw [map_sub]; abel
lemma V_pullc {O : Set X} {c : Cochain X p} (hc : c ∈ V O) {g : Y → X} (hg : Continuous g) :
    pull g c ∈ V (g ⁻¹' O) := V_sub (V_pull hc isOpen_univ hg.continuousOn) fun _ h => ⟨trivial, h⟩
lemma Ex_pullc {O : Set X} : ∀ {p : ℕ} {c : Cochain X p}, c ∈ Ex O univ p → ∀ {g : Y → X},
    Continuous g → pull g c ∈ Ex (g ⁻¹' O) univ p
  | 0, _, hc, _, hg => V_pullc hc hg
  | p + 1, _, hc, g, hg => by
    obtain ⟨b, hb⟩ := Ex_open.1 hc
    exact Ex_open.2 ⟨pull g b, V_pullc hb hg⟩
lemma Ex_nhd {O : Set X} {c : Cochain X p} (hc : c ∈ Ex O univ p) :
    ∃ O', IsOpen O' ∧ O ⊆ O' ∧ c ∈ Ex O' univ p := by
  cases p with
  | zero =>
    obtain ⟨O', h1, h2, h3⟩ := V_open (c := c)
    exact ⟨O', h1, fun x hx => h3 x (hc x hx), h2⟩
  | succ p =>
    obtain ⟨b, hb⟩ := Ex_open.1 hc
    obtain ⟨O', h1, h2, h3⟩ := V_open (c := c - δ b)
    exact ⟨O', h1, fun x hx => h3 x (hb x hx), Ex_open.2 ⟨b, h2⟩⟩
end
noncomputable def cl (t : ℝ) : ℝ := max 0 (min 1 t)
lemma cl_c : Continuous cl := by unfold cl; fun_prop
lemma cl0 : cl 0 = 0 := by simp [cl]
lemma cl1 : cl 1 = 1 := by simp [cl]
lemma cl_nn (t : ℝ) : 0 ≤ cl t := le_max_left _ _
lemma cl_le (t : ℝ) : cl t ≤ 1 := max_le zero_le_one (min_le_left _ _)
variable [TopologicalSpace M]
def LP {T : Type} (g : M → ℝ) (J : M → T) (O : Set M) (x₀ : M) : Prop :=
  ∃ (β : M → ℝ) (R : M × ℝ → M), Continuous β ∧ Continuous R ∧ (∀ x, 0 ≤ β x) ∧ 0 < β x₀ ∧
    (∀ x, R (x, 0) = x) ∧ (∀ x s, 0 ≤ s → s ≤ β x → g (R (x, s)) = g x + s) ∧
    (∀ x s, J (R (x, s)) = J x) ∧ ∀ x ∈ O, ∀ s, R (x, s) ∈ O
theorem round {T : Type} {g : M → ℝ} {J : M → T} {O S : Set M} (hS : IsCompact S)
    (h : ∀ x ∈ S, LP g J O x) : ∃ H : M × ℝ → M, Continuous H ∧ (∀ x, H (x, 0) = x) ∧
      (∀ x t, g x ≤ g (H (x, t))) ∧ (∀ x ∈ S, ∀ t, 0 < t → g x < g (H (x, t))) ∧
      (∀ x t, J (H (x, t)) = J x) ∧ ∀ x ∈ O, ∀ t, H (x, t) ∈ O := by
  suffices h' : ∃ (U : Set M) (H : M × ℝ → M), S ⊆ U ∧ Continuous H ∧ (∀ x, H (x, 0) = x) ∧
      (∀ x t, g x ≤ g (H (x, t))) ∧ (∀ x t, H (x, t) ≠ x → g x < g (H (x, t))) ∧
      (∀ x ∈ U, ∀ t, 0 < t → g x < g (H (x, t))) ∧
      (∀ x t, J (H (x, t)) = J x) ∧ ∀ x ∈ O, ∀ t, H (x, t) ∈ O by
    obtain ⟨U, H, h1, h2, h3, h4, -, h5, h6⟩ := h'
    exact ⟨H, h2, h3, h4, fun x hx => h5 x (h1 hx), h6⟩
  refine hS.induction_on (p := fun S => ∃ (U : Set M) (H : M × ℝ → M), S ⊆ U ∧ Continuous H ∧
      (∀ x, H (x, 0) = x) ∧ (∀ x t, g x ≤ g (H (x, t))) ∧ (∀ x t, H (x, t) ≠ x → g x < g (H (x, t))) ∧
      (∀ x ∈ U, ∀ t, 0 < t → g x < g (H (x, t))) ∧
      (∀ x t, J (H (x, t)) = J x) ∧ ∀ x ∈ O, ∀ t, H (x, t) ∈ O)
    ⟨∅, Prod.fst, subset_rfl, continuous_fst, fun _ => rfl, fun _ _ => le_rfl,
      fun _ _ h => absurd rfl h, fun _ h => h.elim, fun _ _ => rfl, fun _ h _ => h⟩
    (fun S S' hSS ⟨U, H, h1, h2⟩ => ⟨U, H, hSS.trans h1, h2⟩) ?_ ?_
  · rintro S S' ⟨U, H, h1, h2, h3, h4, h5, h6, h7, h8⟩ ⟨U', H', h1', h2', h3', h4', h5', h6', h7', h8'⟩
    refine ⟨U ∪ U', fun z => H' (H z, z.2), union_subset_union h1 h1', by fun_prop, fun x => by
      simp only [h3, h3'], fun x t => (h4 x t).trans (h4' _ t), fun x t hx => ?_, fun x hx t ht => ?_,
      fun x t => (h7' _ t).trans (h7 x t), fun x hx t => h8' _ (h8 x hx t) t⟩
    · by_cases h : H (x, t) = x
      · simp only [h] at hx ⊢; exact h5' x t hx
      · exact (h5 x t h).trans_le (h4' _ t)
    · by_cases h : H (x, t) = x
      · rcases hx with hx | hx
        · exact (h6 x hx t ht).trans_le (h4' _ t)
        · simp only [h]; exact h6' x hx t ht
      · exact (h5 x t h).trans_le (h4' _ t)
  · intro x₀ hx₀
    obtain ⟨β, R, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h x₀ hx₀
    have h9 : ∀ x t, 0 ≤ cl t * β x ∧ cl t * β x ≤ β x := fun x t =>
      ⟨mul_nonneg (cl_nn t) (h3 x), mul_le_of_le_one_left (h3 x) (cl_le t)⟩
    have h10 : ∀ x t, g (R (x, cl t * β x)) = g x + cl t * β x := fun x t =>
      h6 _ _ (h9 x t).1 (h9 x t).2
    refine ⟨{x | 0 < β x}, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const h1).mem_nhds h4),
      {x | 0 < β x}, fun z => R (z.1, cl z.2 * β z.1), subset_rfl, h2.comp (continuous_fst.prodMk
      ((cl_c.comp continuous_snd).mul (h1.comp continuous_fst))), fun x => by
        simp only [cl0, zero_mul, h5], fun x t => by simp only [h10]; linarith [(h9 x t).1],
      fun x t hx => ?_, fun x hx t ht => ?_, fun x t => h7 _ _, fun x hx t => h8 x hx _⟩
    · simp only [h10]
      have : cl t * β x ≠ 0 := fun h => hx (by simp only [h, h5])
      linarith [lt_of_le_of_ne (h9 x t).1 this.symm]
    · simp only [h10]
      have h11 : 0 < cl t := lt_max_of_lt_right (lt_min one_pos ht)
      linarith [mul_pos h11 (show 0 < β x from hx)]
theorem push_up [CompactSpace M] [T2Space M] {g : M → ℝ} (hg : Continuous g) {S G : Set M}
    (hS : IsClosed S) (h : ∀ x ∈ S, LP g (fun _ => ()) univ x) (hG : IsOpen G) (hSG : S ⊆ G)
    (h0 : ∀ x ∈ S, 0 ≤ g x) : ∃ η > 0, ∃ N, IsOpen N ∧ S ⊆ N ∧ N ⊆ G ∧ ∀ {p : ℕ} {c : Cochain M p},
      δ c ∈ V G → c ∈ Ex (G ∩ {x | η < g x}) univ p → c ∈ Ex N univ p := by
  obtain ⟨H, h1, h2, h3, h4, -, -⟩ := round hS.isCompact h
  obtain ⟨u, v, hu, hv, hSu, h0v, huv⟩ := generalized_tube_lemma hS.isCompact
    (isCompact_singleton (x := (0 : ℝ))) (hG.preimage h1) (by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      rw [mem_preimage, show t = 0 from ht, h2]; exact hSG hx)
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  have h5 : ∀ t, cl t * (ε / 2) ∈ v := fun t => hεv (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (mul_nonneg (cl_nn t) (by positivity))]
    nlinarith [cl_le t])
  have h6 : ∃ η > 0, ∀ x ∈ S, η < g (H (x, ε / 2)) := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun _ h => h.elim⟩
    · obtain ⟨x, hx, hx'⟩ := hS.isCompact.exists_isMinOn hne
        (f := fun x => g (H (x, ε / 2))) (by fun_prop)
      have h7 := (h0 x hx).trans_lt (h4 x hx (ε / 2) (by positivity))
      exact ⟨_, half_pos h7, fun y hy => (half_lt_self h7).trans_le (hx' hy)⟩
  obtain ⟨η, hη, h7⟩ := h6
  have hcH : Continuous fun x => H (x, ε / 2) := by fun_prop
  let N := u ∩ {x | η < g (H (x, ε / 2))} ∩ G
  have hN : IsOpen N := (hu.inter (isOpen_lt continuous_const (hg.comp hcH))).inter hG
  refine ⟨η, hη, N, hN, fun x hx => ⟨⟨hSu hx, h7 x hx⟩, hSG hx⟩, inter_subset_right,
    fun {p c} hc hc' => ?_⟩
  have h8 := hom_loc hN (F := fun y => H (y.1, cl y.2 * (ε / 2)))
    (Continuous.continuousOn (h1.comp (continuous_fst.prodMk
      ((cl_c.comp continuous_snd).mul continuous_const))))
    (fun y hy t => huv ⟨hy.1.1, h5 t⟩) hc
  simp only [cl0, cl1, zero_mul, one_mul, h2] at h8
  have h9 := Ex_sub (O := (fun x => H (x, ε / 2)) ⁻¹' (G ∩ {x | η < g x})) (O' := N) (fun x hx => ⟨huv (show (x, ε / 2) ∈ u ×ˢ v from ⟨hx.1.1, by
    simpa [cl1] using h5 1⟩), hx.1.2⟩) _ (Ex_pullc hc' hcH)
  have := sub_mem h9 h8
  rw [sub_sub_cancel] at this; exact this
theorem spread [CompactSpace M] [T2Space M] {T : Type} {g : M → ℝ} (hg : Continuous g) {J : M → T}
    {S O : Set M} (hS : IsClosed S) {a c : ℝ} (hSO : S ⊆ O)
    (hinv : ∀ x ∈ S, ∀ y ∈ O, J y = J x → g x ≤ g y → y ∈ S)
    (h : ∀ x ∈ S, a ≤ g x → g x ≤ c → LP g J O x) {u : Cochain M p} (hu : δ u ∈ V S)
    (hc : u ∈ Ex (S ∩ {x | c < g x}) univ p) : u ∈ Ex (S ∩ {x | a ≤ g x}) univ p := by
  let S' := S ∩ {x | a ≤ g x ∧ g x ≤ c}
  have hS' : IsCompact S' := (hS.inter ((isClosed_le continuous_const hg).inter
    (isClosed_le hg continuous_const))).isCompact
  obtain ⟨H, h1, h2, h3, h4, h5, h6⟩ := round hS' fun x hx => h x hx.1 hx.2.1 hx.2.2
  let Φ : M → M := fun x => H (x, 1)
  have hΦ : Continuous Φ := by fun_prop
  have hHS : ∀ x ∈ S, ∀ t, H (x, t) ∈ S := fun x hx t =>
    hinv x hx _ (h6 x (hSO hx) t) (h5 x t) (h3 x t)
  obtain ⟨G, hG, hG', hG''⟩ := V_open (c := δ u)
  obtain ⟨N, v, hN, hv, hSN, h0v, huv⟩ := generalized_tube_lemma hS.isCompact
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (hG.preimage h1) (by
      rintro ⟨x, t⟩ ⟨hx, ht⟩; exact hG'' _ (hu _ (hHS x hx t)))
  have h7 : u - pull Φ u ∈ Ex S univ p := by
    have := hom_loc hN (F := fun y => H (y.1, cl y.2)) (Continuous.continuousOn
      (h1.comp (continuous_fst.prodMk (cl_c.comp continuous_snd))))
      (fun y hy t => huv ⟨hy, h0v ⟨cl_nn t, cl_le t⟩⟩) hG'
    simp only [cl0, cl1, h2] at this
    have := neg_mem (Ex_sub hSN _ this)
    rw [neg_sub] at this; exact this
  obtain ⟨r, hr, h8⟩ : ∃ r > 0, ∀ x ∈ S', r ≤ g (Φ x) - g x := by
    rcases S'.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => by rw [he] at hx; exact hx.elim⟩
    · obtain ⟨x, hx, hx'⟩ := hS'.exists_isMinOn hne (f := fun x => g (Φ x) - g x) (by fun_prop)
      exact ⟨_, sub_pos.2 (h4 x hx 1 one_pos), fun y hy => hx' hy⟩
  have h9 : ∀ m : ℕ, u ∈ Ex (S ∩ {x | c < g (Φ^[m] x)}) univ p := by
    intro m
    induction m with
    | zero => exact hc
    | succ m ih =>
      have h10 := Ex_sub (O := Φ ⁻¹' (S ∩ {x | c < g (Φ^[m] x)}))
        (O' := S ∩ {x | c < g (Φ^[m + 1] x)}) (fun x hx => ⟨hHS x hx.1 1, by
        have := hx.2; rwa [mem_setOf_eq, Function.iterate_succ_apply] at this⟩) _ (Ex_pullc ih hΦ)
      have := add_mem (Ex_sub (O' := S ∩ {x | c < g (Φ^[m + 1] x)}) inter_subset_left _ h7) h10
      rwa [sub_add_cancel] at this
  have h11 : ∀ (m : ℕ), ∀ x ∈ S, a ≤ g x → Φ^[m] x ∈ S ∧ g x ≤ g (Φ^[m] x) ∧
      (c < g (Φ^[m] x) ∨ g x + m * r ≤ g (Φ^[m] x)) := by
    intro m x hx hax
    induction m with
    | zero => exact ⟨hx, le_rfl, Or.inr (by simp)⟩
    | succ m ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      rw [Function.iterate_succ_apply']
      have i4 := h3 (Φ^[m] x) 1
      refine ⟨hHS _ i1 1, i2.trans i4, ?_⟩
      by_cases h12 : c < g (Φ^[m] x)
      · exact Or.inl (h12.trans_le i4)
      · have i5 := h8 _ ⟨i1, hax.trans i2, not_lt.1 h12⟩
        refine Or.inr ?_
        push_cast
        linarith [i3.resolve_left h12]
  obtain ⟨m, hm⟩ := exists_nat_gt ((c - a) / r)
  rw [div_lt_iff₀ hr] at hm
  refine Ex_sub (O := S ∩ {x | c < g (Φ^[m] x)}) (O' := S ∩ {x | a ≤ g x})
    (fun x hx => ⟨hx.1, ?_⟩) _ (h9 m)
  have hax : a ≤ g x := hx.2
  rcases (h11 m x hx.1 hax).2.2 with h | h
  · exact h
  · exact (by linarith : c < g (Φ^[m] x))
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
open scoped Manifold ContDiff
variable {M X Y : Type} {p q m n k : ℕ}
variable [TopologicalSpace M] [ChartedSpace (E n) M]
theorem LP_of [CompactSpace M] [T2Space M] {Z T : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {G : M → Z} {x₀ : M} {f' : E n →L[ℝ] Z}
    (hf : HasStrictFDerivAt (G ∘ (chartAt (E n) x₀).symm) f' (chartAt (E n) x₀ x₀))
    (hr : f'.range = ⊤) {O : Set M} (hO : IsOpen O) (hx : x₀ ∈ O) {z₀ : Z} {φ : Z → ℝ} {j : Z → T}
    (hφ : ∀ z s, φ (z + s • z₀) = φ z + s) (hj : ∀ z (s : ℝ), j (z + s • z₀) = j z) {g : M → ℝ}
    {J : M → T} (hg : ∀ x ∈ O, g x = φ (G x)) (hJ : ∀ x ∈ O, J x = j (G x)) : LP g J O x₀ := by
  classical
  haveI := FiniteDimensional.complete ℝ Z
  let e := chartAt (E n) x₀
  let Ψ := (e.trans (hf.implicitToOpenPartialHomeomorph _ f' hr)).restrOpen O hO
  have hs1 : Ψ.source ⊆ O := fun x hx => hx.2
  have hs2 : Ψ.source ⊆ e.source := fun x hx => hx.1.1
  have hx₀ : x₀ ∈ Ψ.source := ⟨⟨mem_chart_source _ x₀,
    hf.mem_implicitToOpenPartialHomeomorph_source hr⟩, hx⟩
  have hΨ : ∀ x ∈ Ψ.source, (Ψ x).1 = G x := fun x hx => by
    change (hf.implicitToOpenPartialHomeomorph _ f' hr (e x)).1 = _
    rw [HasStrictFDerivAt.implicitToOpenPartialHomeomorph_fst, Function.comp_apply, e.left_inv (hs2 hx)]
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_mem_nhds_isClosed_subset (Ψ.open_source.mem_nhds hx₀)
  obtain ⟨β₀, hβ1, hβ2, -, hβ3⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := x₀))
    (isOpen_interior (s := A)).isClosed_compl (disjoint_singleton_left.2 fun h =>
      h (mem_interior_iff_mem_nhds.2 hA1))
  let v₀ : Z × f'.ker := (z₀, 0)
  obtain ⟨u, v, -, hv, hAu, h0v, huv⟩ := generalized_tube_lemma
    (hA2.isCompact.image_of_continuousOn (Ψ.continuousOn.mono hA3)) (isCompact_singleton (x := (0 : ℝ)))
    (Ψ.open_target.preimage (f := fun z : (Z × f'.ker) × ℝ => z.1 + z.2 • v₀) (by fun_prop)) (by
      rintro ⟨_, t⟩ ⟨⟨x, hx, rfl⟩, ht⟩
      rw [mem_preimage, show t = 0 from ht]
      simpa using Ψ.map_source (hA3 hx))
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  let β : M → ℝ := fun x => ε / 2 * β₀ x
  have hβ : ∀ x, 0 ≤ β x := fun x => mul_nonneg (by positivity) (hβ3 x).1
  have hβA : ∀ x ∉ A, β x = 0 := fun x hx => by
    have : β₀ x = 0 := hβ2 fun h => hx (interior_subset h)
    simp only [β, this, mul_zero]
  let c : M × ℝ → ℝ := fun z => max 0 (min (β z.1) z.2)
  have hβc : Continuous β := by fun_prop
  have hcc : Continuous c := by fun_prop
  have hc : ∀ x s, 0 ≤ c (x, s) ∧ c (x, s) ≤ β x := fun x s =>
    ⟨le_max_left _ _, max_le (hβ x) (min_le_left _ _)⟩
  have hc0 : ∀ x ∉ A, ∀ s, c (x, s) = 0 := fun x hx s => by
    have := hc x s; rw [hβA x hx] at this; exact le_antisymm this.2 this.1
  have ht : ∀ x ∈ Ψ.source, ∀ s, Ψ x + c (x, s) • v₀ ∈ Ψ.target := fun x hx s => by
    by_cases hxA : x ∈ A
    · refine huv (show (Ψ x, c (x, s)) ∈ u ×ˢ v from ⟨hAu ⟨x, hxA, rfl⟩, hεv ?_⟩)
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (hc x s).1]
      have : β x ≤ ε / 2 := mul_le_of_le_one_right (by positivity) (hβ3 x).2
      linarith [(hc x s).2]
    · rw [hc0 x hxA, zero_smul, add_zero]; exact Ψ.map_source hx
  let R : M × ℝ → M := fun z => if z.1 ∈ Ψ.source then Ψ.symm (Ψ z.1 + c z • v₀) else z.1
  have hR : ∀ x ∈ Ψ.source, ∀ s, R (x, s) = Ψ.symm (Ψ x + c (x, s) • v₀) := fun x hx s => if_pos hx
  have hR' : ∀ x ∉ Ψ.source, ∀ s, R (x, s) = x := fun x hx s => if_neg hx
  have hR0 : ∀ x s, c (x, s) = 0 → R (x, s) = x := fun x s h => by
    by_cases hx : x ∈ Ψ.source
    · rw [hR x hx, h, zero_smul, add_zero, Ψ.left_inv hx]
    · exact hR' x hx s
  have hRm : ∀ x ∈ Ψ.source, ∀ s, R (x, s) ∈ Ψ.source := fun x hx s => by
    rw [hR x hx]; exact Ψ.map_target (ht x hx s)
  have hGR : ∀ x ∈ Ψ.source, ∀ s, G (R (x, s)) = G x + c (x, s) • z₀ := fun x hx s => by
    rw [← hΨ _ (hRm x hx s), hR x hx, Ψ.right_inv (ht x hx s), Prod.fst_add, hΨ x hx]; rfl
  refine ⟨β, R, hβc, ?_, hβ, ?_, fun x => hR0 x 0 ?_, fun x s h0 hs => ?_, fun x s => ?_,
    fun x hx s => ?_⟩
  · refine continuous_iff_continuousAt.2 fun ⟨x, s⟩ => ?_
    by_cases hx : x ∈ Ψ.source
    · have h1 : ContinuousOn R (Ψ.source ×ˢ univ) := by
        refine ContinuousOn.congr (f := fun z : M × ℝ => Ψ.symm (Ψ z.1 + c z • v₀)) ?_
          fun z hz => if_pos hz.1
        exact Ψ.symm.continuousOn.comp ((Ψ.continuousOn.comp continuous_fst.continuousOn
          fun z hz => hz.1).add (hcc.smul continuous_const).continuousOn) fun z hz => ht z.1 hz.1 z.2
      exact h1.continuousAt ((Ψ.open_source.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)
    · have h1 : ContinuousOn R (Aᶜ ×ˢ univ) := continuous_fst.continuousOn.congr
        fun z hz => hR0 z.1 z.2 (hc0 z.1 hz.1 z.2)
      exact h1.continuousAt ((hA2.isOpen_compl.prod isOpen_univ).mem_nhds
        ⟨fun h => hx (hA3 h), trivial⟩)
  · have : β₀ x₀ = 1 := hβ1 rfl
    simp only [β, this, mul_one]; positivity
  · simp only [c]; rw [min_eq_right (hβ x), max_self]
  · by_cases hx : x ∈ Ψ.source
    · have h1 : c (x, s) = s := by simp only [c]; rw [min_eq_right hs, max_eq_right h0]
      rw [hg _ (hs1 (hRm x hx s)), hGR x hx, hφ, h1, hg x (hs1 hx)]
    · rw [hβA x fun h => hx (hA3 h)] at hs
      rw [hR' x hx, le_antisymm hs h0, add_zero]
  · by_cases hx : x ∈ Ψ.source
    · rw [hJ _ (hs1 (hRm x hx s)), hGR x hx, hj, hJ x (hs1 hx)]
    · rw [hR' x hx]
  · by_cases hx' : x ∈ Ψ.source
    · exact hs1 (hRm x hx' s)
    · rw [hR' x hx']; exact hx
lemma sd {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : M → Z} {x₀ : M}
    (hf : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, Z) ∞ f x₀) :
    HasStrictFDerivAt (f ∘ (chartAt (E n) x₀).symm)
      (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, Z) f x₀ : E n →L[ℝ] Z) (chartAt (E n) x₀ x₀) := by
  have h1 := (contMDiffAt_iff.1 hf).2
  simp only [mfld_simps] at h1
  have h2 := (h1.contDiffAt Filter.univ_mem).hasStrictFDerivAt (by simp)
  have h3 : mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, Z) f x₀ =
      fderiv ℝ (f ∘ (chartAt (E n) x₀).symm) (chartAt (E n) x₀ x₀) := by
    rw [(hf.mdifferentiableAt (by simp)).mfderiv]
    simp only [mfld_simps, fderivWithin_univ]
    rfl
  rw [h3]; exact h2
variable [CompactSpace M] [T2Space M]
lemma LP_h {h : M → ℝ} {x₀ : M} (hf : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ h x₀)
    (hs : Function.Surjective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) h x₀)) :
    LP h (fun _ => ()) univ x₀ ∧ LP (fun x => -h x) (fun _ => ()) univ x₀ :=
  ⟨LP_of (sd hf) (LinearMap.range_eq_top.2 hs) isOpen_univ trivial (z₀ := (1 : ℝ)) (φ := id)
      (j := fun _ => ()) (fun z s => by simp) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl,
    LP_of (sd hf) (LinearMap.range_eq_top.2 hs) isOpen_univ trivial (z₀ := (-1 : ℝ)) (φ := fun x => -x)
      (j := fun _ => ()) (fun z s => by simp; ring) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl⟩
lemma LP_g {h g : M → ℝ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : M → F} {x₀ : M}
    (hf : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) ∞ h x₀) (hP : ContMDiffAt 𝓘(ℝ, E n) 𝓘(ℝ, F) ∞ P x₀)
    (hs : Function.Surjective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) h x₀)) (b : F)
    (hw : ∃ w, mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) h x₀ w = 0 ∧
      inner ℝ b (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, F) P x₀ w : F) ≠ (0 : ℝ)) {O : Set M} (hO : IsOpen O)
    (hx : x₀ ∈ O) (hg : ∀ x ∈ O, g x = inner ℝ b (P x)) : LP g h O x₀ := by
  let A : E n →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, ℝ) h x₀
  let B : E n →L[ℝ] F := mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, F) P x₀
  have h1 : HasStrictFDerivAt ((fun x => (h x, (inner ℝ b (P x) : ℝ))) ∘ (chartAt (E n) x₀).symm)
      (A.prod ((innerSL ℝ b).comp B)) (chartAt (E n) x₀ x₀) :=
    (sd hf).prodMk ((innerSL ℝ b).hasStrictFDerivAt.comp _ (sd hP))
  refine LP_of h1 (LinearMap.range_eq_top.2 fun z => ?_) hO hx (z₀ := ((0 : ℝ), (1 : ℝ))) (φ := Prod.snd)
    (j := Prod.fst) (fun z s => by simp) (fun z s => by simp) hg fun _ _ => rfl
  obtain ⟨w, h2, h3⟩ : ∃ w : E n, A w = 0 ∧ (inner ℝ b (B w) : ℝ) ≠ 0 := hw
  obtain ⟨w', h4⟩ : ∃ w' : E n, A w' = z.1 := hs (z.1 : ℝ)
  refine ⟨w' + ((z.2 - inner ℝ b (B w')) / inner ℝ b (B w) : ℝ) • w, Prod.ext ?_ ?_⟩
  · change A _ = _; rw [map_add, map_smul, h2, h4, smul_zero, add_zero]
  · change (inner ℝ b (B _) : ℝ) = _
    rw [map_add, map_smul, inner_add_right, inner_smul_right, div_mul_cancel₀ _ h3]; ring
end MO362233Germ
namespace MO362233Germ
open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set
open scoped Manifold ContDiff
variable {W X Y : Type} {p q m n k d : ℕ}
section
variable [TopologicalSpace W]
noncomputable def θA (h : W → ℝ) (A : Set W) : Cochain W 1 := cut A (δ (chi (po h)))
lemma θA_off {h : W → ℝ} (hh : Continuous h) {A : Set W} (hA : IsClosed A) :
    θA h A ∈ V (univ \ {x | x ∈ A ∧ h x = 0}) := fun x hx => by
  by_cases h1 : x ∈ A
  · exact V_pt.1 (V_cut _ (V_pt.2 (chi_ne isOpen_univ hh.continuousOn trivial fun h => hx.2 ⟨h1, h⟩)))
  · exact V_cut_compl A _ x (by rwa [hA.closure_eq])
lemma θA_in (h : W → ℝ) (A : Set W) : δ (chi (po h)) - θA h A ∈ V (interior A) := by
  have := V_cut_int A (δ (chi (po h)))
  convert this using 1
  exact sub_eq_of_eq_add' (cut_compl _ _).symm
lemma θA_δ {h : W → ℝ} (hh : Continuous h) {A : Set W} (hA : IsClosed A)
    (hi : ∀ x ∈ A, h x = 0 → x ∈ interior A) : δ (θA h A) ∈ V univ := by
  have h1 := V_δ (θA_in h A)
  rw [map_sub, δδ, zero_sub] at h1
  have h2 := neg_mem h1
  rw [neg_neg] at h2
  exact V_sup (O := {x | x ∈ A ∧ h x = 0}) (V_sub h2 fun x hx => hi x hx.1 hx.2) (V_δ (θA_off hh hA))
end
structure Col [TopologicalSpace W] [TopologicalSpace X] (h : W → ℝ) (e : ℝ × X → W) (ρ : W → X)
    (C : Set W) (ε : ℝ) : Prop where
  ε0 : 0 < ε
  ce : Continuous e
  he : ∀ t, |t| < ε → ∀ x, h (e (t, x)) = t
  op : IsOpen C
  cρ : ContinuousOn ρ C
  r : ∀ y ∈ C, |h y| < ε ∧ e (h y, ρ y) = y
  l : ∀ t, |t| < ε → ∀ x, e (t, x) ∈ C ∧ ρ (e (t, x)) = x
section
variable [TopologicalSpace W] [TopologicalSpace X] {h : W → ℝ} {e : ℝ × X → W} {ρ : W → X}
  {C : Set W} {ε : ℝ}
lemma Col.j (H : Col h e ρ C ε) (x : X) : h (e (0, x)) = 0 ∧ e (0, x) ∈ C ∧ ρ (e (0, x)) = x :=
  ⟨H.he 0 (by simpa using H.ε0) x, H.l 0 (by simpa using H.ε0) x⟩
lemma Col.jr (H : Col h e ρ C ε) {y : W} (hy : y ∈ C) (h0 : h y = 0) : e (0, ρ y) = y := by
  have := (H.r y hy).2; rwa [h0] at this
lemma Col.pull_pull (H : Col h e ρ C ε) (z : Cochain X p) :
    pull (fun x => e (0, x)) (pull ρ z) = z :=
  funext fun s => congrArg z (funext fun t => (H.j (s t)).2.2)
theorem Col.retr [CompactSpace X] (hh : Continuous h) (H : Col h e ρ C ε) {c : Cochain W p}
    (hc : δ c ∈ V (range fun x => e (0, x))) :
    c - pull ρ (pull (fun x => e (0, x)) c) ∈ Ex (range fun x => e (0, x)) univ p := by
  obtain ⟨G, hG, hG', hG''⟩ := V_open (c := δ c)
  have hj : Continuous fun x => e (0, x) := H.ce.comp (by fun_prop)
  have hF : ContinuousOn (fun y : W × ℝ => e (y.2 * h y.1, ρ y.1)) (C ×ˢ univ) :=
    H.ce.comp_continuousOn ((Continuous.continuousOn (by fun_prop)).prodMk
      (H.cρ.comp continuous_fst.continuousOn fun y hy => hy.1))
  obtain ⟨u, v, hu, -, hSu, h0v, huv⟩ := generalized_tube_lemma (isCompact_range hj)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (hF.isOpen_inter_preimage (H.op.prod isOpen_univ) hG) (by
      rintro ⟨_, t⟩ ⟨⟨x, rfl⟩, -⟩
      refine ⟨⟨(H.j x).2.1, trivial⟩, ?_⟩
      simp only [mem_preimage, (H.j x).1, mul_zero, (H.j x).2.2]
      exact hG'' _ (hc _ ⟨x, rfl⟩))
  have huC : u ⊆ C := fun y hy =>
    (huv (show (y, (0 : ℝ)) ∈ u ×ˢ v from ⟨hy, h0v ⟨le_rfl, zero_le_one⟩⟩)).1.1
  have h1 := hom_loc hu (F := fun y => e (cl y.2 * h y.1, ρ y.1)) (c := c) (G := G)
    (ContinuousOn.comp (t := C ×ˢ univ) (g := fun y : W × ℝ => e (y.2 * h y.1, ρ y.1))
      (f := fun y : W × ℝ => (y.1, cl y.2)) hF
      (Continuous.continuousOn (continuous_fst.prodMk (cl_c.comp continuous_snd)))
      fun y hy => ⟨huC hy.1, trivial⟩)
    (fun y hy t => (huv (show (y, cl t) ∈ u ×ˢ v from ⟨hy, h0v ⟨cl_nn t, cl_le t⟩⟩)).2) hG'
  simp only [cl0, cl1, zero_mul, one_mul] at h1
  have h2 : c - pull (fun y => e (h y, ρ y)) c ∈ V u := V_one hu fun s hs =>
    sub_eq_zero.2 (congrArg c (funext fun t => ((H.r _ (huC (hs t))).2).symm))
  have := add_mem (V_le_Ex u univ p h2) h1
  rw [sub_add_sub_cancel] at this
  exact Ex_sub hSu _ this
end
variable [TopologicalSpace W] [ChartedSpace (E (d + 1)) W] [TopologicalSpace X] [ChartedSpace (E d) X]
def κh (d : ℕ) : ℝ × E d ≃ₜ E (d + 1) where
  toFun y := glu (y.2, y.1)
  invFun x := (x 0, Fin.tail x)
  left_inv _ := rfl
  right_inv x := glu_spl x
  continuous_toFun := cont_glu.comp (by fun_prop)
  continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply _)
variable {h : W → ℝ} {e : ℝ × X → W}
def Fc (e : ℝ × X → W) (x : X) (z : E (d + 1)) : E (d + 1) :=
  chartAt (E (d + 1)) (e (0, x)) (e (z 0, (chartAt (E d) x).symm fun i => z i.succ))
variable [IsManifold 𝓘(ℝ, E d) ∞ X] [IsManifold 𝓘(ℝ, E (d + 1)) ∞ W]
lemma Fc_smooth (hc : PositiveCollar (d := d) h e) (x : X) :
    ContDiffAt ℝ ∞ (Fc e x) (glu (chartAt (E d) x x, 0)) := by
  rw [← contMDiffAt_iff_contDiffAt]
  have h1 : ContMDiffAt 𝓘(ℝ, E (d + 1)) 𝓘(ℝ, E d) ∞ (fun z : E (d + 1) => (chartAt (E d) x).symm
      fun i => z i.succ) (glu (chartAt (E d) x x, 0)) := by
    refine ContMDiffAt.comp _ (I' := 𝓘(ℝ, E d)) (g := (chartAt (E d) x).symm)
      (f := fun z : E (d + 1) => (fun i => z i.succ : E d)) ?_ ?_
    · exact (contMDiffOn_chart_symm (x := x)).contMDiffAt ((chartAt (E d) x).open_target.mem_nhds
        ((chartAt (E d) x).map_source (mem_chart_source _ x)))
    · rw [contMDiffAt_iff_contDiffAt]; fun_prop
  have h2 : ContMDiffAt 𝓘(ℝ, E (d + 1)) 𝓘(ℝ, ℝ) ∞ (fun z : E (d + 1) => z 0)
      (glu (chartAt (E d) x x, 0)) := by
    rw [contMDiffAt_iff_contDiffAt]; fun_prop
  have h3 : ((chartAt (E d) x).symm fun i => (glu (chartAt (E d) x x, 0)) i.succ) = x :=
    (chartAt (E d) x).left_inv (mem_chart_source _ x)
  refine ContMDiffAt.comp _ (I' := 𝓘(ℝ, E (d + 1))) (g := chartAt (E (d + 1)) (e (0, x))) ?_
    (hc.1.contMDiffAt.comp _ (h2.prodMk h1))
  refine (contMDiffOn_chart (x := e (0, x))).contMDiffAt ((chartAt (E (d + 1)) _).open_source.mem_nhds ?_)
  change e (0, _) ∈ _
  rw [h3]; exact mem_chart_source _ _
lemma Fc_det (hc : PositiveCollar (d := d) h e) (x : X) :
    0 < LinearMap.det (fderiv ℝ (Fc e x) (glu (chartAt (E d) x x, 0))).toLinearMap := hc.2.2 x
lemma col_loc (hc : PositiveCollar (d := d) h e) (x : X) : ∃ Υ : OpenPartialHomeomorph (ℝ × X) W,
    (0, x) ∈ Υ.source ∧ ∀ y ∈ Υ.source, Υ y = e y := by
  have h1 := (Fc_smooth hc x).hasStrictFDerivAt (by simp)
  have h2 : (fderiv ℝ (Fc e x) (glu (chartAt (E d) x x, 0))).det ≠ 0 := (Fc_det hc x).ne'
  let A := chartAt (E d) x
  let B := chartAt (E (d + 1)) (e (0, x))
  have h3 : HasStrictFDerivAt (Fc e x) ((fderiv ℝ (Fc e x)
      (glu (chartAt (E d) x x, 0))).toContinuousLinearEquivOfDetNeZero h2 : E (d + 1) →L[ℝ] E (d + 1))
      (glu (A x, 0)) := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]; exact h1
  let Θ := h3.toOpenPartialHomeomorph (Fc e x)
  let E1 := ((OpenPartialHomeomorph.refl ℝ).prod A).trans (κh d).toOpenPartialHomeomorph
  have hD : IsOpen (e ⁻¹' B.source) := B.open_source.preimage hc.1.continuous
  have h4 : ∀ y ∈ E1.source, e y ∈ B.source → B.symm (Fc e x (E1 y)) = e y := fun y hy hy' => by
    have h5 : A.symm (A y.2) = y.2 := A.left_inv hy.1.2
    change B.symm (B (e (y.1, A.symm (A y.2)))) = _
    rw [h5]; exact B.left_inv hy'
  have hx : (0, x) ∈ E1.source := ⟨⟨trivial, mem_chart_source _ x⟩, trivial⟩
  refine ⟨((E1.trans Θ).trans B.symm).restrOpen _ hD, ⟨⟨⟨hx, ?_⟩, ?_⟩, mem_chart_source _ (e (0, x))⟩,
    fun y hy => h4 y hy.1.1.1 hy.2⟩
  · exact h3.mem_toOpenPartialHomeomorph_source
  · change B (e (0, A.symm (A x))) ∈ B.target
    rw [A.left_inv (mem_chart_source _ x)]; exact B.map_source (mem_chart_source _ _)
theorem col_ex [CompactSpace X] [Nonempty X] [T2Space W] (hc : PositiveCollar (d := d) h e)
    (hi : Function.Injective fun x => e (0, x)) : ∃ ρ C ε, Col h e ρ C ε := by
  choose Υ h1 h2 using col_loc hc
  have hce := hc.1.continuous
  have hK : IsCompact ({0} ×ˢ univ : Set (ℝ × X)) := isCompact_singleton.prod isCompact_univ
  have h3 : ∀ x, InjOn e (Υ x).source := fun x a ha b hb hab =>
    (Υ x).injOn ha hb (by rw [h2 x a ha, h2 x b hb, hab])
  obtain ⟨t, ht, ht'⟩ := InjOn.exists_mem_nhdsSet (f := e) (s := {0} ×ˢ univ) (by
      rintro ⟨_, x⟩ ⟨rfl, -⟩ ⟨_, y⟩ ⟨rfl, -⟩ hxy
      rw [hi hxy]) hK (fun _ _ => hce.continuousAt) (by
      rintro ⟨_, x⟩ ⟨rfl, -⟩
      exact ⟨_, (Υ x).open_source.mem_nhds (h1 x), h3 x⟩)
  obtain ⟨t', ht1, ht2, ht3⟩ := mem_nhdsSet_iff_exists.1 ht
  obtain ⟨u, v, hu, -, h0u, huv', huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (isCompact_univ (X := X)) (ht1.inter (isOpen_iUnion fun x => (Υ x).open_source)) (by
      rintro ⟨_, x⟩ ⟨rfl, -⟩
      exact ⟨ht2 ⟨rfl, trivial⟩, mem_iUnion.2 ⟨x, h1 x⟩⟩)
  obtain ⟨ε', hε', hεu⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
  let ε := min ε' 1
  have hε : 0 < ε := lt_min hε' one_pos
  let D : Set (ℝ × X) := {t | |t| < ε} ×ˢ univ
  have hDo : IsOpen D := (isOpen_lt continuous_abs continuous_const).prod isOpen_univ
  have hD : ∀ y ∈ D, y ∈ t ∧ ∃ x, y ∈ (Υ x).source := fun y hy => by
    have := huv (show y ∈ u ×ˢ v from ⟨hεu (by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hy.1 (min_le_left _ _)), huv' trivial⟩)
    exact ⟨ht3 this.1, mem_iUnion.1 this.2⟩
  have hinj : InjOn e D := ht'.mono fun y hy => (hD y hy).1
  have hopen : ∀ O ⊆ D, IsOpen O → IsOpen (e '' O) := fun O hOD hO => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx⟩ := (hD y (hOD hy)).2
    have h4 := (Υ x).isOpen_image_of_subset_source (hO.inter (Υ x).open_source) inter_subset_right
    refine Filter.mem_of_superset (h4.mem_nhds ⟨y, ⟨hy, hx⟩, h2 x y hx⟩) ?_
    rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact ⟨z, hz, (h2 x z hz').symm⟩
  let Ψ := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv e D)
    hce.continuousOn (fun O hO => by
      have : D.domRestrict e '' O = e '' (Subtype.val '' O) := by rw [image_image]; rfl
      change IsOpen (D.domRestrict e '' O)
      rw [this]
      exact hopen _ (Subtype.coe_image_subset _ _) (hDo.isOpenMap_subtype_val _ hO)) hDo
  have hΨ : ∀ y ∈ D, Ψ.symm (e y) = y := fun y hy => Ψ.left_inv hy
  refine ⟨fun y => (Ψ.symm y).2, e '' D, ε, hε, hce, fun t ht => hc.2.1 t (lt_of_lt_of_le ht (min_le_right _ _)),
    hopen D subset_rfl hDo, continuous_snd.comp_continuousOn Ψ.symm.continuousOn, ?_, fun t ht x => ?_⟩
  · rintro _ ⟨⟨t, x⟩, hy, rfl⟩
    have ht : |t| < ε := hy.1
    rw [hΨ _ hy, hc.2.1 t (lt_of_lt_of_le ht (min_le_right _ _))]
    exact ⟨ht, rfl⟩
  · have hy : (t, x) ∈ D := ⟨ht, trivial⟩
    exact ⟨⟨_, hy, rfl⟩, by rw [hΨ _ hy]⟩
variable {ρ : W → X} {C A : Set W} {ε : ℝ}
lemma glu_sub (a b : E d) (s t : ℝ) : glu (a, s) - glu (b, t) = glu (a - b, s - t) := by
  funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [glu]
theorem Col.pt [CompactSpace W] [T2Space W] [T2Space X] [CompactSpace X] (hh : Continuous h) (H : Col h e ρ C ε)
    (hc : PositiveCollar (d := d) h e) (hA : IsClosed A) (hAC : A ⊆ C) (hjA : ∀ x, e (0, x) ∈ interior A)
    {x : X} {w : Cochain X d} (hw : Pt x w) :
    Pt (e (0, x)) (cu (d + 1) (θA h A) (pull ρ w)) := by
  obtain ⟨hw1, O₁, hO₁, hx₁, hw2⟩ := hw
  have hS : ∀ y, y ∈ A ∧ h y = 0 → y = e (0, ρ y) := fun y hy => (H.jr (hAC hy.1) hy.2).symm
  let a := chartAt (E d) x
  let b := chartAt (E (d + 1)) (e (0, x))
  have hax : x ∈ a.source := mem_chart_source _ x
  refine ⟨fun y hy => ?_, ?_⟩
  · by_cases h1 : y ∈ A ∧ h y = 0
    · refine V_cur _ (V_pull hw1 H.op H.cρ) y ⟨hAC h1.1, trivial, fun h2 => hy.2 ?_⟩
      rw [mem_singleton_iff, hS y h1, show ρ y = x from h2]
    · exact V_cul (θA_off hh hA) _ y ⟨trivial, h1⟩
  let z₀ : E (d + 1) := glu (a x, 0)
  have hF := Fc_smooth hc x
  have hF1 : HasFDerivAt (fun z => Fc e x z - Fc e x z₀) (fderiv ℝ (Fc e x) z₀) z₀ :=
    ((hF.differentiableAt (by simp)).hasFDerivAt).sub_const _
  obtain ⟨U₁, hU₁, hzU₁, hcU₁⟩ : ∃ U₁, IsOpen U₁ ∧ z₀ ∈ U₁ ∧ ContinuousOn (Fc e x) U₁ := by
    have h1 : IsOpen ((fun z : E (d + 1) => (fun i => z i.succ : E d)) ⁻¹' a.target) :=
      a.open_target.preimage (by fun_prop)
    have h2 : ContinuousOn (fun z : E (d + 1) => e (z 0, a.symm fun i => z i.succ))
        ((fun z : E (d + 1) => (fun i => z i.succ : E d)) ⁻¹' a.target) :=
      H.ce.comp_continuousOn ((continuous_apply 0).continuousOn.prodMk
        (a.symm.continuousOn.comp (Continuous.continuousOn (by fun_prop)) fun z hz => hz))
    refine ⟨_, h2.isOpen_inter_preimage h1 b.open_source, ⟨a.map_source hax, ?_⟩,
      b.continuousOn.comp (h2.mono inter_subset_left) fun z hz => hz.2⟩
    change e (0, a.symm (a x)) ∈ b.source
    rw [a.left_inv hax]; exact mem_chart_source _ _
  obtain ⟨O₂, hO₂, hO₂', hz₂, h3⟩ := Ω_diff hU₁ hzU₁ (hcU₁.sub continuousOn_const) (sub_self _) hF1
    (Fc_det hc x)
  let κ : W → E (d + 1) := fun y => glu (a (ρ y), h y)
  have hC₁ : IsOpen (C ∩ ρ ⁻¹' a.source) := H.cρ.isOpen_inter_preimage H.op a.open_source
  have hκ : ContinuousOn κ (C ∩ ρ ⁻¹' a.source) := cont_glu.comp_continuousOn
    ((a.continuousOn.comp (H.cρ.mono inter_subset_left) fun y hy => hy.2).prodMk hh.continuousOn)
  have hC₂ : IsOpen (C ∩ ρ ⁻¹' a.source ∩ κ ⁻¹' O₂) := hκ.isOpen_inter_preimage hC₁ hO₂'
  have hjC := H.j x
  have h4 := Ex_pull (O := O₂) (S := {z₀}) (O' := C ∩ ρ ⁻¹' a.source ∩ κ ⁻¹' O₂) (S' := {e (0, x)}) hC₂
    (hκ.mono inter_subset_left) (fun y hy => hy.2) (fun y hy => by
      have h5 : glu (a (ρ y), h y) = glu (a x, 0) := hy.2
      have h6 : h y = 0 := congrFun h5 0
      have h7 : a (ρ y) = a x := funext fun i => by simpa [glu] using congrFun h5 i.succ
      rw [mem_singleton_iff, ← H.jr hy.1.1.1 h6, a.injOn hy.1.1.2 hax h7]) h3
  rw [map_sub, pull_Ω, pull_Ω] at h4
  have hC₃ : IsOpen (C ∩ ρ ⁻¹' O₁) := H.cρ.isOpen_inter_preimage H.op hO₁
  have h5 := Ex_pull (O := O₁) (S := {x}) (O' := C ∩ ρ ⁻¹' O₁) (S' := C ∩ ρ ⁻¹' {x}) hC₃
    (H.cρ.mono inter_subset_left) (fun y hy => hy.2) (fun y hy => ⟨hy.1.1, hy.2⟩) hw2
  have hδ := θA_δ hh hA fun y hy h0 => by rw [hS y ⟨hy, h0⟩]; exact hjA _
  have h6 := cu_Ex_r (m := d + 1) (z := θA h A) (O' := C ∩ ρ ⁻¹' O₁) (S := {e (0, x)}) (by omega) h5
    (V_mono (subset_univ _) hδ) fun y hy => by
      by_cases h1 : y ∈ A ∧ h y = 0
      · refine Or.inr ⟨hy, fun h2 h3 => h2 ?_⟩
        rw [mem_singleton_iff, hS y h1, show ρ y = x from h3.2]
      · exact Or.inl (θA_off hh hA y ⟨trivial, h1⟩)
  rw [map_sub, map_sub, pull_Ω] at h6
  let O := C ∩ ρ ⁻¹' a.source ∩ κ ⁻¹' O₂ ∩ (C ∩ ρ ⁻¹' O₁) ∩ interior A
  have hO : IsOpen O := (hC₂.inter hC₃).inter isOpen_interior
  refine ⟨O, hO, ⟨⟨⟨⟨hjC.2.1, by rw [mem_preimage, hjC.2.2]; exact hax⟩, ?_⟩, hjC.2.1, by
    rw [mem_preimage, hjC.2.2]; exact hx₁⟩, hjA x⟩, ?_⟩
  · change glu (a (ρ (e (0, x))), h (e (0, x))) ∈ O₂
    rw [hjC.2.2, hjC.1]; exact hz₂
  have g1 : cu (d + 1) (δ (chi (po h))) (Ω fun y => a (ρ y) - a x) = Ω fun y => κ y - z₀ := by
    have : (fun y => κ y - z₀) = fun y => glu (a (ρ y) - a x, h y) := funext fun y => by
      simp only [κ, z₀, glu_sub, sub_zero]
    rw [this]; rfl
  have g2 : Ω (fun y => Fc e x (κ y) - Fc e x z₀) - Ω (fun y => b y - b (e (0, x))) ∈ V O :=
    Ω_congr hO fun y hy => by
      have h7 : a.symm (a (ρ y)) = ρ y := a.left_inv hy.1.1.1.2
      have h8 : a.symm (a x) = x := a.left_inv hax
      change b (e (h y, a.symm (a (ρ y)))) - b (e (0, a.symm (a x))) = _
      rw [h7, h8, (H.r y hy.1.2.1).2]
  have g3 := V_cul (n := d + 1) (V_sub (θA_in h A) fun y (hy : y ∈ O) => hy.2) (Ω fun y => a (ρ y) - a x)
  have g4 := add_mem (Ex_sub (O' := O) (fun y hy => hy.1.2) _ h6) (sub_mem (V_le_Ex O {e (0, x)} _
    (sub_mem g2 g3)) (Ex_sub (O' := O) (fun y hy => hy.1.1) _ h4))
  convert g4 using 1
  rw [map_sub, LinearMap.sub_apply, g1]
  change _ - Ω (fun y => b y - b (e (0, x))) = _ - cu (d + 1) (θA h A) (Ω fun y => a (ρ y) - a x) +
    (_ - _ - (Ω (fun y => Fc e x (κ y) - Fc e x z₀) - _))
  abel
theorem Col.lam [CompactSpace W] [T2Space W] [T2Space X] [CompactSpace X] (hh : Continuous h)
    (H : Col h e ρ C ε) (hc : PositiveCollar (d := d) h e) (hA : IsClosed A) (hAC : A ⊆ C)
    (hjA : ∀ x, e (0, x) ∈ interior A) {lW : Cochain W (d + 1) →ₗ[ℝ] ℝ} {lX : Cochain X d →ₗ[ℝ] ℝ}
    (hW : ∀ c ∈ Ex univ univ (d + 1), lW c = 0) (hW' : ∀ x w, Pt x w → lW w = 1)
    (hX : ∀ c ∈ Ex univ univ d, lX c = 0) (hX' : ∀ x w, Pt x w → lX w = 1)
    (hs : PA d (univ : Set X)) {z : Cochain X d} (hz : z ∈ Cy univ univ d) :
    lW (cu (d + 1) (θA h A) (pull ρ z)) = lX z := by
  have hδ := θA_δ hh hA fun y hy h0 => by rw [← H.jr (hAC hy) h0]; exact hjA _
  let μ := lW ∘ₗ (cu (q := d) (d + 1) (θA h A)) ∘ₗ pull ρ - lX
  suffices h1 : μ z = 0 from sub_eq_zero.1 h1
  obtain ⟨c, hc1, w, hw, rfl⟩ := Submodule.mem_sup.1 (hs.span hz)
  rw [map_add]
  have h2 : μ c = 0 := by
    have h3 := Ex_pull (O := univ) (S := univ) (O' := C) (S' := univ) H.op H.cρ (fun _ _ => trivial)
      (fun _ _ => trivial) hc1
    have h4 := cu_Ex_r (m := d + 1) (z := θA h A) (O' := univ) (S := univ) (by omega) h3 hδ fun y _ => by
      by_cases h1 : y ∈ A ∧ h y = 0
      · exact Or.inr ⟨hAC h1.1, fun h2 => absurd trivial h2⟩
      · exact Or.inl (θA_off hh hA y ⟨trivial, h1⟩)
    simp only [μ, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [hW _ h4, hX c hc1, sub_self]
  have h5 : μ w = 0 := by
    clear hz
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, -, hw⟩ := hw
      simp only [μ, LinearMap.sub_apply, LinearMap.comp_apply]
      rw [hW' _ _ (H.pt hh hc hA hAC hjA hw), hX' x w hw, sub_self]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, hx, smul_zero]
  rw [h2, h5, add_zero]
theorem top1 [CompactSpace X] [T2Space X] [ConnectedSpace X] (ha : PositiveAtlas d X)
    {lX : Cochain X d →ₗ[ℝ] ℝ} (hD : DU lX univ) {z : Cochain X d} (hz : δ z ∈ V univ) (h0 : lX z = 0)
    (hX : ∀ c ∈ Ex univ univ d, lX c = 0) : z ∈ Ex univ univ d := by
  refine (hD d 0 (add_zero d)).1 z hz fun c hc => ?_
  let f : X → ℝ := fun x => c fun _ => x
  have h1 : ∀ x : X, ∃ O, IsOpen O ∧ x ∈ O ∧ ∃ γ : ℝ, c - γ • one ∈ V O := fun x => by
    obtain ⟨B, hB, hxB, -⟩ := Bx_basis (n := d) x (chartAt (E d) x).open_source subset_rfl
      (mem_chart_source _ x)
    rcases hB with rfl | ⟨l, r, h1, h2, rfl⟩
    · exact hxB.elim
    · obtain ⟨φ, ψ, h3⟩ := Bx_cell ha x h1 h2
      obtain ⟨γ, hγ⟩ := h3.H_zero (Cy_open.2 (V_mono (subset_univ _) hc.2))
      exact ⟨_, h3.op, hxB, γ, hγ⟩
  have h2 : ∀ {O : Set X} {γ : ℝ}, c - γ • one ∈ V O → ∀ x ∈ O, f x = γ := fun h x hx => by
    obtain ⟨U, _, hU, h3⟩ := h x hx
    have := h3 (fun _ => x) continuous_const fun _ => hU
    rw [Pi.sub_apply, sub_eq_zero] at this
    simpa [f, one] using this
  have h3 : IsLocallyConstant f := (IsLocallyConstant.iff_exists_open f).2 fun x => by
    obtain ⟨O, hO, hx, γ, hγ⟩ := h1 x
    exact ⟨O, hO, hx, fun y hy => by rw [h2 hγ y hy, h2 hγ x hx]⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have h4 : c - f x₀ • one ∈ V univ := fun x _ => by
    obtain ⟨O, hO, hx, γ, hγ⟩ := h1 x
    have : f x₀ = γ := by rw [← h2 hγ x hx]; exact h3.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
    rw [this]; exact hγ x hx
  rw [lam_r hX h4, map_smul, one_cu, map_smul, h0, smul_zero]
end MO362233Germ
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set MO362233Germ
open scoped Manifold
variable {X : Type} [TopologicalSpace X] {n : ℕ}
lemma ev_sub (a b : Cochain X n) (z : Ch X n) :
    ev (a-b) z = ev a z - ev b z := by
  suffices ev (a-b) = ev a - ev b from LinearMap.congr_fun this z
  exact sx_ext fun s ↦ by simp
lemma ev_smul (r : ℝ) (a : Cochain X n) (z : Ch X n) :
    ev (r • a) z = r * ev a z := by
  suffices ev (r • a) = r • ev a from LinearMap.congr_fun this z
  exact sx_ext fun s ↦ by simp
lemma cocycle_mod {a b : Cochain X n} (ha : Cocycle a) (hb : Cocycle b) (r : ℝ) :
    Cocycle (a - r • b) := by
  rw [cocycle_iff] at *
  intro z
  rw [ev_sub, ev_smul, ha, hb, mul_zero, sub_zero]
lemma exact_germ {a : Cochain X (n+1)} (ha : Cocycle a) :
    ExactC a ↔ a ∈ Ex univ univ (n+1) := by
  constructor
  · rintro ⟨b,hb⟩
    refine Ex_open.2 ⟨b, fun x _ ↦ ⟨univ, isOpen_univ, trivial, fun s hs _ ↦ ?_⟩⟩
    exact sub_eq_zero.mpr (hb s hs)
  · intro h
    obtain ⟨b, hb⟩ := Ex_open.1 h
    let c := a - δ b
    have hc : Cocycle c := fun s hs ↦ by
      change δ (a - δ b) s = 0
      rw [map_sub, δδ, sub_zero]
      exact ha s hs
    obtain ⟨b', -, hb'⟩ := MO362233Small.small_acyclic
      (𝒰 := {O | IsOpen O ∧ ∀ s, Continuous s → (∀ t, s t ∈ O) → c s = 0})
      (fun O hO ↦ hO.1) (fun x ↦ by
        obtain ⟨O, hO, hx, h3⟩ := hb x trivial
        exact ⟨O, ⟨hO, h3⟩, hx⟩) hc fun s hs ⟨O,hO,h3⟩ ↦ hO.2 s hs h3
    refine ⟨b + b', fun s hs ↦ ?_⟩
    have h4 : delta b' s = a s - δ b s := hb' s hs
    have h5 : delta (b + b') s = δ b s + delta b' s := congrFun (map_add δ b b') s
    rw [h5, h4, add_sub_cancel]
omit [TopologicalSpace X] in
lemma rat_ω (p : ℕ) (A : Fin p → Set X) (s : Simplex X p) :
    ∃ q : ℚ, ω p (fun i ↦ chi (A i)) s = (q : ℝ) := by
  classical
  induction p with
  | zero => exact ⟨1, (Rat.cast_one).symm⟩
  | succ m ih =>
    rw [ω, cu_apply]
    obtain ⟨q,hq⟩ := ih (fun i ↦ A i.succ) _
    have h : ∀ s : Simplex X 1, ∃ r : ℚ, δ (chi (A 0)) s = (r : ℝ) := by
      intro σ
      refine ⟨∑ i : Fin 2, (-1 : ℚ) ^ i.val *
        (if σ (stdSimplex.map i.succAbove (MO362233Small.vtx 0)) ∈ A 0 then 1 else 0), ?_⟩
      rw [δ_apply, Rat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [chi, cut_apply, indicator, apply_ite]
      exact fun h1 h2 ↦ (h2 h1).elim
    obtain ⟨r, hr⟩ := h _
    refine ⟨r*q, ?_⟩
    rw [Rat.cast_mul, ← hr, ← hq]
def pr (f : ℝ →ₗ[ℚ] ℝ) (c : Cochain X n) : Cochain X n := fun s ↦ f (c s)
omit [TopologicalSpace X] in
lemma pr_delta (f : ℝ →ₗ[ℚ] ℝ) (a : Cochain X n) : pr f (δ a) = δ (pr f a) := by
  funext s
  unfold pr
  rw [δ_apply, δ_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (-1 : ℝ)^i.val = ((↑((-1 : ℚ)^i.val)) : ℝ) by simp,
    ← Rat.smul_def, map_smul, Rat.smul_def]
lemma pr_V (f : ℝ →ₗ[ℚ] ℝ) {O : Set X} {a : Cochain X n} (ha : a ∈ V O) :
    pr f a ∈ V O := fun x hx ↦ by
  obtain ⟨U,hU,hxU,h⟩ := ha x hx
  exact ⟨U,hU,hxU,fun s hs hu ↦ (congrArg f (h s hs hu)).trans (map_zero _)⟩
omit [TopologicalSpace X] in
lemma pr_sub (f : ℝ →ₗ[ℚ] ℝ) (a b : Cochain X n) : pr f (a - b) = pr f a - pr f b :=
  funext fun _ ↦ map_sub _ _ _
lemma pr_Ex (f : ℝ →ₗ[ℚ] ℝ) {O S : Set X} {a : Cochain X (n+1)}
    (ha : a ∈ Ex O S _) : pr f a ∈ Ex O S _ := by
  obtain ⟨b,hb,h⟩ := mem_Ex.1 ha
  refine mem_Ex.2 ⟨_,pr_V f hb,?_⟩
  rw [← pr_delta, ← pr_sub]
  exact pr_V f h
lemma pr_ev (f : ℝ →ₗ[ℚ] ℝ) (a : Cochain X n) (z : Ch X n) :
    ev (pr f a) z = f (ev a z) := by
  suffices ev (pr f a) = f ∘ₗ ev a from LinearMap.congr_fun this z
  exact sx_ext fun s ↦ by rw [ev_sx, LinearMap.comp_apply, ev_sx]; rfl
lemma rat_pr : ∃ f : ℝ →ₗ[ℚ] ℝ, (∀ q : ℚ, f q = q) ∧ ∀ x : ℝ, ∃ q : ℚ, f x = q := by
  let i := Algebra.linearMap ℚ ℝ
  obtain ⟨g, hg⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (show Injective i from Rat.cast_injective))
  exact ⟨i ∘ₗ g, fun q ↦ congrArg i (LinearMap.congr_fun hg q), fun x ↦ ⟨g x,rfl⟩⟩
variable [ChartedSpace (E (n+1)) X]
lemma pr_Pt {f : ℝ →ₗ[ℚ] ℝ} (hf : ∀ q : ℚ, f q = q) {a : Cochain X (n+1)}
    {x : X} (ha : Pt x a) : Pt x (pr f a) := by
  obtain ⟨h1,O,hO,hx,h2⟩ := ha
  refine ⟨pr_V f h1,O,hO,hx,?_⟩
  have he : ∀ u : X → E (n+1), pr f (Ω u) = Ω u := by
    intro u
    funext s
    obtain ⟨q,hq⟩ := rat_ω (n+1) (fun i ↦ po fun y ↦ u y i) s
    exact (congrArg f hq).trans ((hf q).trans hq.symm)
  have e := pr_Ex f h2
  rwa [pr_sub, he] at e
variable [CompactSpace X] [T2Space X] [ConnectedSpace X]
structure Integral (l : Cochain X (n+1) →ₗ[ℝ] ℝ) : Prop where
  ex : ∀ c ∈ Ex univ univ (n+1), l c = 0
  pt : ∀ x w, Pt x w → l w = 1
  du : DU l univ
omit [ConnectedSpace X] in
lemma integral_exists (ha : PositiveAtlas (n+1) X) : ∃ l, Integral (n:=n) (X:=X) l := by
  obtain ⟨l,hl,hp,hd,-⟩ := orient ha
  exact ⟨l,hl,hp,hd _ isOpen_univ⟩
variable {l : Cochain X (n+1) →ₗ[ℝ] ℝ}
open scoped ContDiff
variable [IsManifold 𝓘(ℝ,E (n+1)) ∞ X]
lemma Integral.detect (hl : Integral l) (ha : PositiveAtlas (n+1) X) {a : Cochain X (n+1)}
    (hc : Cocycle a) : ExactC a ↔ l a = 0 := by
  rw [exact_germ hc]
  exact ⟨hl.ex a, fun h ↦ top1 ha hl.du (fun _ _ ↦
    ⟨univ,isOpen_univ,trivial,fun s hs _ ↦ hc s hs⟩) h hl.ex⟩
omit [IsManifold 𝓘(ℝ,E (n+1)) ∞ X] in
lemma Integral.unit (hl : Integral l) :
    ∃ a : Cochain X (n+1), Cocycle a ∧ l a = 1 ∧ ∀ z, ∃ q : ℚ, ev a z = (q : ℝ) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨w,hw⟩ := Pt.exists (n := n+1) x
  obtain ⟨a,ha,-,he⟩ := MO362233Germ.lift isClosed_univ (hw.cy (mem_univ x))
  obtain ⟨f,hf,hr⟩ := rat_pr
  refine ⟨pr f a, ?_, ?_, fun z ↦ (pr_ev f a z) ▸ ?_⟩
  · intro s hs
    change δ (pr f a) s = 0
    rw [← pr_delta]
    exact (congrArg f (ha s hs)).trans (map_zero _)
  · have h := hl.ex _ (pr_Ex f he)
    rwa [pr_sub, map_sub, sub_eq_zero, hl.pt _ _ (pr_Pt hf hw)] at h
  · exact hr _
theorem Integral.fund (hl : Integral l) (ha : PositiveAtlas (n+1) X) :
    ∃ z : Ch X (n+1), bd z = 0 ∧ ∀ a, Cocycle a → ev a z = l a := by
  obtain ⟨a,hc,h1,hq⟩ := hl.unit
  have hne : ¬ ExactC a := by rw [hl.detect ha hc, h1]; exact one_ne_zero
  rw [exact_iff] at hne
  push Not at hne
  obtain ⟨z,hz,he⟩ := hne
  obtain ⟨q,rq⟩ := hq z
  have nz : (q : ℝ) ≠ 0 := rq ▸ he
  let v := q⁻¹ • z
  have hv : bd v = 0 := by simp [v, hz]
  have hv1 : ev a v = 1 := by rw [show v = _ from rfl, map_smul, Rat.smul_def, rq,
    Rat.cast_inv, inv_mul_cancel₀ nz]
  refine ⟨v,hv,fun b hb ↦ ?_⟩
  have hex := (hl.detect ha (cocycle_mod hb hc (l b))).2
    (by rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_self])
  have he := (exact_iff _).1 hex v hv
  rwa [ev_sub, ev_smul, hv1, mul_one, sub_eq_zero] at he
theorem Integral.all_cycles (hl : Integral l) (ha : PositiveAtlas (n+1) X)
    {v : Ch X (n+1)} (hv : ∀ a, Cocycle a → ev a v = l a)
    {z : Ch X (n+1)} (hz : bd z = 0) :
    ∃ q : ℚ, ∃ w, bd w = z - q • v := by
  obtain ⟨a,hc,h1,hq⟩ := hl.unit
  obtain ⟨q,rq⟩ := hq z
  refine ⟨q, (bd_detection _).2 fun b hb ↦ ?_⟩
  have hex := (hl.detect ha (cocycle_mod hb hc (l b))).2
    (by rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_self])
  have he := (exact_iff _).1 hex z hz
  rw [ev_sub, ev_smul, rq, mul_comm] at he
  rwa [map_sub, map_smul, Rat.smul_def, hv b hb]
theorem Integral.pairing (hl : Integral l) (ha : PositiveAtlas (n+1) X)
    {v : Ch X (n+1)} (hv : ∀ a, Cocycle a → ev a v = l a)
    {Y : Type} [TopologicalSpace Y] (g : C(X,Y)) (b : Cochain Y (n+1)) (hb : Cocycle b) :
    ExactC (pre g b) ↔ ev b (push g v) = 0 := by
  have hc := cocycle_pre g b hb
  rw [ev_push, hv _ hc, hl.detect ha hc]
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff
abbrev D (d : ℕ) := E (4*d+4)
abbrev G (d : ℕ) := {p : D d →L[ℝ] D d // p ∘L p = p}
def Realized {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (E d) X]
    (g : C(X,G d)) : Prop :=
  ∃ j : ℝ × X → D d, ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,D d) ∞ j ∧
    ∀ x, let f := mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,D d) j (0,x)
         Injective f ∧ range (g x).1 = range f
def Test {n : ℕ} (X : Type) [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
    (c : Cochain (G (n+1)) (n+1)) : Prop :=
  ∀ j : ℝ × X → D (n+1),
    ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E (n+1))) 𝓘(ℝ,D (n+1)) ∞ j →
    ∀ g : C(X,G (n+1)),
      (∀ x, let f := mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E (n+1))) 𝓘(ℝ,D (n+1)) j (0,x)
            Injective f ∧ range (g x).1 = range f) → ExactC (pre g c)
abbrev ZG (n : ℕ) := Ch (G (n+1)) (n+1)
def Images (n : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (E (n+1)) X] :
    Set (ZG n) :=
  {z | ∃ g : C(X,G (n+1)), Realized g ∧ ∃ v : Ch X (n+1), bd v = 0 ∧
    (∃ l, Integral (n:=n) (X:=X) l ∧ ∀ a, Cocycle a → ev a v = l a) ∧ push g v = z}
def Examples (n k : ℕ) : Set (ZG n) :=
  {v | ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (_ : CompactSpace Z)
    (_ : ConnectedSpace Z) (_ : ChartedSpace (E (n+1)) Z)
    (_ : IsManifold 𝓘(ℝ,E (n+1)) ∞ Z), PositiveAtlas (n+1) Z ∧
    FiberedPart (d:=n) k (fun _ ↦ 0) (univ : Set Z) ∧ v ∈ Images n Z}
variable {n k : ℕ}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (E (n+1)) X] [ChartedSpace (E (n+1)) Y]
lemma image_bd {z : ZG n} (h : z ∈ Images n X) : bd z = 0 := by
  obtain ⟨g,-,v,hv,-,rfl⟩ := h
  rw [bd_push, hv, map_zero]
lemma examples_bd {z : ZG n} (h : z ∈ Examples n k) : bd z = 0 := by
  obtain ⟨Z,_,_,_,_,_,_,-,-,hz⟩ := h
  exact image_bd hz
lemma Test.for_g {c : Cochain (G (n+1)) (n+1)} (h : Test X c)
    (g : C(X,G (n+1))) (hg : Realized g) : ExactC (pre g c) := by
  obtain ⟨j,hj,hf⟩ := hg
  exact h j hj g hf
lemma Test.zero {c : Cochain (G (n+1)) (n+1)} (h : Test X c)
    {z : ZG n} (hz : z ∈ Images n X) : ev c z = 0 := by
  obtain ⟨g,hg,v,hv,-,rfl⟩ := hz
  rw [ev_push]
  exact (exact_iff _).1 (h.for_g g hg) _ hv
variable [CompactSpace X] [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℝ,E (n+1)) ∞ X]
lemma Images.of_realized (ha : PositiveAtlas (n+1) X)
    {g : C(X,G (n+1))} (hg : Realized g) : (Images n X).Nonempty := by
  obtain ⟨l,hl⟩ := integral_exists ha
  obtain ⟨v,hv,he⟩ := hl.fund ha
  exact ⟨_,g,hg,v,hv,⟨l,hl,he⟩,rfl⟩
lemma test_iff (ha : PositiveAtlas (n+1) X)
    {c : Cochain (G (n+1)) (n+1)} (hc : Cocycle c) :
    Test X c ↔ ∀ z ∈ Images n X, ev c z = 0 := by
  refine ⟨fun h _ hz ↦ h.zero hz, fun h j hj g hg ↦ ?_⟩
  obtain ⟨l,hl⟩ := integral_exists ha
  obtain ⟨v,hv,he⟩ := hl.fund ha
  exact (hl.pairing ha he g c hc).2 (h _ ⟨g,⟨j,hj,hg⟩,v,hv,⟨l,hl,he⟩,rfl⟩)
def Tests (k : ℕ) (c : Cochain (G (n+1)) (n+1)) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
    [ChartedSpace (E (n+1)) Z] [IsManifold 𝓘(ℝ,E (n+1)) ∞ Z], PositiveAtlas (n+1) Z →
    FiberedPart (d:=n) k (fun _ ↦ 0) (univ : Set Z) → Test Z c
lemma tests_iff {c : Cochain (G (n+1)) (n+1)} (hc : Cocycle c) :
    Tests k c ↔ ∀ v ∈ Examples n k, ev c v = 0 := by
  constructor
  · rintro h v ⟨Z,t,s,c0,co,at0,man,ha,hf,hv⟩
    exact (h Z ha hf).zero hv
  · intro h Z t s c0 co at0 man ha hf
    exact (test_iff ha hc).2 fun v hv ↦ h v ⟨Z,t,s,c0,co,at0,man,ha,hf,hv⟩
section Signed
variable {V : Type*} [AddCommGroup V]
def signed (u : List (ℤ × V)) : V := (u.map fun x ↦ x.1 • x.2).sum
lemma to_signed {S : Set V} {z : V} (hz : z ∈ AddSubgroup.closure S) :
    ∃ u : List (ℤ × V), (∀ x ∈ u, x.2 ∈ S) ∧ signed u = z := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨[(1,x)], by simpa, by simp [signed]⟩
  | zero => exact ⟨[], by simp, rfl⟩
  | add x y _ _ ih jh =>
    obtain ⟨s,hs,rfl⟩ := ih
    obtain ⟨t,ht,rfl⟩ := jh
    exact ⟨s++t, fun x hx ↦ (List.mem_append.1 hx).elim (hs x) (ht x), by simp [signed]⟩
  | neg x hx ih =>
    obtain ⟨s,hs,rfl⟩ := ih
    refine ⟨s.map (fun p ↦ (-p.1,p.2)), ?_, ?_⟩
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.1 hx
      exact hs p hp
    · clear hs hx
      induction s with
      | nil => simp [signed]
      | cons a s ih =>
        simp only [signed, List.map_cons, List.sum_cons] at *
        rw [neg_smul, ih, neg_add]
end Signed
variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [IsManifold 𝓘(ℝ,E (n+1)) ∞ Y]
def Detects (n k : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (E (n+1)) X] [ChartedSpace (E (n+1)) Y] : Prop :=
  ∀ c : Cochain (G (n+1)) (n+1), Cocycle c → Test Y c → Tests k c → Test X c
theorem rational_span (ha : PositiveAtlas (n+1) X) (hb : PositiveAtlas (n+1) Y) :
    Detects n k X Y ↔
      ∀ z ∈ Images n X, z ∈ LinearMap.range bd ⊔ Submodule.span ℚ (Images n Y ∪ Examples n k) := by
  constructor
  · intro h z hz
    refine (span_detection _ z).2 fun c hc h0 ↦ (h c hc ?_ ?_).zero hz
    · exact (test_iff hb hc).2 fun v hv ↦ h0 v (Or.inl hv)
    · exact (tests_iff hc).2 fun v hv ↦ h0 v (Or.inr hv)
  · intro h c hc hy hf
    refine (test_iff ha hc).2 fun v hv ↦ (span_detection _ v).1 (h v hv) c hc ?_
    exact fun w hw ↦ hw.elim (fun e ↦ hy.zero e) ((tests_iff hc).1 hf w)
omit [CompactSpace X] [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℝ,E (n+1)) ∞ X] in
theorem integer_relation (hb : PositiveAtlas (n+1) Y) (h : Detects n k X Y)
    {z : ZG n} (hz : z ∈ Images n X) :
    ∃ (m : ℕ) (_ : 0 < m) (u v : List (ℤ × ZG n)),
      (∀ x ∈ u, x.2 ∈ Images n Y) ∧ (∀ x ∈ v, x.2 ∈ Examples n k) ∧
      ∃ w, bd w = m • z - (signed u + signed v) := by
  obtain ⟨m,hm,w,hw⟩ := integer_detection (Images n Y ∪ Examples n k) z
    (fun c hc h0 ↦ (h c hc ((test_iff hb hc).2 fun v hv ↦ h0 v (Or.inl hv))
      ((tests_iff hc).2 fun v hv ↦ h0 v (Or.inr hv))).zero hz)
  rw [AddSubgroup.closure_union, AddSubgroup.mem_sup] at hw
  obtain ⟨a,ha,b,hb,e⟩ := hw
  obtain ⟨u,hu,rfl⟩ := to_signed ha
  obtain ⟨v,hv,rfl⟩ := to_signed hb
  exact ⟨m,hm,u,v,hu,hv,w,by rw [e,sub_sub_cancel]⟩
def UniqueImage (n : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (E (n+1)) Y] : Prop :=
  ∀ v ∈ Images n Y, ∀ w ∈ Images n Y, ∃ u, bd u = v - w
omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [IsManifold 𝓘(ℝ,E (n+1)) ∞ Y] in
theorem sum_image (hy : UniqueImage n Y) {v : ZG n} (hv : v ∈ Images n Y)
    (u : List (ℤ × ZG n)) (hu : ∀ x ∈ u, x.2 ∈ Images n Y) :
    ∃ p : ℤ, ∃ w, bd w = signed u - p • v := by
  induction u with
  | nil => exact ⟨0,0, by simp [signed]⟩
  | cons a s ih =>
    obtain ⟨p,w,hw⟩ := ih fun x hx ↦ hu x (by simp [hx])
    obtain ⟨t,ht⟩ := hy _ (hu a (by simp)) _ hv
    refine ⟨a.1+p, a.1 • t + w, ?_⟩
    rw [map_add, map_zsmul, ht, hw, smul_sub, add_smul]
    simp only [signed, List.map_cons, List.sum_cons]
    abel
omit [CompactSpace X] [T2Space X] [ConnectedSpace X] [IsManifold 𝓘(ℝ,E (n+1)) ∞ X] in
theorem integer_single (hb : PositiveAtlas (n+1) Y) (h : Detects n k X Y)
    {z y : ZG n} (hz : z ∈ Images n X) (hy : y ∈ Images n Y) (hu : UniqueImage n Y) :
    ∃ (m : ℕ) (_ : 0 < m) (p : ℤ) (v : List (ℤ × ZG n)), (∀ x ∈ v, x.2 ∈ Examples n k) ∧
      ∃ w, bd w = m • z - (p • y + signed v) := by
  obtain ⟨m,hm,u,v,huy,hv,w,hw⟩ := integer_relation hb h hz
  obtain ⟨p,t,ht⟩ := sum_image hu hy u huy
  exact ⟨m,hm,p,v,hv,w+t,by rw [map_add,hw,ht]; abel⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
open MeasureTheory
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/proofs/mo-300802.lean#L385-L619 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/statements/mo-300802.lean
lemma measure_image_eq_zero_of_lt {d D : ℕ} (hdD : d < D)
    {s : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → (Fin D → ℝ)}
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    volume (f '' s) = 0 := by
  let projL : (Fin D → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun v i => v ⟨i.1, Nat.lt_trans i.2 hdD⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let proj : (Fin D → ℝ) →L[ℝ] (Fin d → ℝ) := projL.toContinuousLinearMap
  let F : (Fin D → ℝ) → (Fin D → ℝ) := fun v => f (proj v)
  let S : Set (Fin D → ℝ) := proj ⁻¹' s
  have hImg : f '' s = F '' S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      let v : Fin D → ℝ := fun k => if hk : k.1 < d then x ⟨k.1, hk⟩ else 0
      have hpv : proj v = x := by
        ext i
        change (if hk : i.1 < d then x ⟨i.1, hk⟩ else 0) = x i
        simp [i.2]
      exact ⟨v, by simpa [S, hpv] using hx, by simp [F, hpv]⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨proj v, hv, rfl⟩
  rw [hImg]
  refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun v => (fderiv ℝ f (proj v)).comp proj)
    (fun v hv => ((hf (proj v) hv).hasFDerivAt.comp v proj.hasFDerivAt).hasFDerivWithinAt)
    (fun v _ => ?_)
  let e : Fin D → ℝ := Pi.single (M := fun _ : Fin D => ℝ) ⟨d, hdD⟩ (1 : ℝ)
  have hpe : proj e = 0 := by
    ext i
    change Pi.single (M := fun _ : Fin D => ℝ) (⟨d, hdD⟩ : Fin D) (1 : ℝ) ⟨i.1, Nat.lt_trans i.2 hdD⟩ = 0
    have hne : (⟨i.1, Nat.lt_trans i.2 hdD⟩ : Fin D) ≠ ⟨d, hdD⟩ := by
      intro h
      have := congrArg Fin.val h
      exact Nat.ne_of_lt i.2 this
    simp [Pi.single_eq_of_ne hne]
  have hker : ((fderiv ℝ f (proj v)).comp proj) e = 0 := by
    simp [hpe]
  change LinearMap.det (((fderiv ℝ f (proj v)).comp proj).toLinearMap) = 0
  rw [← LinearMap.det_toMatrix' (((fderiv ℝ f (proj v)).comp proj).toLinearMap)]
  refine Matrix.det_eq_zero_of_column_eq_zero ⟨d, hdD⟩ fun i => ?_
  rw [LinearMap.toMatrix'_apply]
  exact congrFun hker i
noncomputable def applyLin {R r : ℕ} (L : Fin R → E r) : (Fin R → ℝ) →L[ℝ] E r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ∑ k : Fin R, w k • L k
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
lemma applyLin_apply {R r : ℕ} (L : Fin R → E r) (w : Fin R → ℝ) :
    applyLin L w = ∑ k : Fin R, w k • L k := rfl
lemma measure_image_prod_eq_zero_of_lt {d D : ℕ} (hdD : d < D)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : V ≃L[ℝ] (Fin d → ℝ))
    {s : Set V} {f : V → (Fin D → ℝ)}
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    volume (f '' s) = 0 := by
  have hImg : f '' s = (f ∘ e.symm) '' (e '' s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨u, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp⟩
  rw [hImg]
  refine measure_image_eq_zero_of_lt hdD fun u hu => ?_
  rcases hu with ⟨x, hx, rfl⟩
  have h1 : DifferentiableAt ℝ f (e.symm (e x)) := by simpa using hf x hx
  exact h1.comp (e x) e.symm.differentiableAt
lemma solve_column {R' r : ℕ} (i : Fin (R' + 1)) (L : Fin (R' + 1) → E r)
    (w : Fin (R' + 1) → ℝ) (v : E r) (hwi : w i ≠ 0)
    (heq : applyLin L w = v) :
    L = Fin.insertNth i
      ((w i)⁻¹ • (v - ∑ k : Fin R', w (i.succAbove k) • (Fin.removeNth i L) k))
      (Fin.removeNth i L) := by
  have hsum : applyLin L w = w i • L i + ∑ k : Fin R', w (i.succAbove k) • (Fin.removeNth i L) k := by
    rw [applyLin_apply, Fin.sum_univ_succAbove _ i]
    rfl
  have hLi : L i = (w i)⁻¹ • (v - ∑ k : Fin R', w (i.succAbove k) • (Fin.removeNth i L) k) := by
    have h1 : w i • L i = v - ∑ k : Fin R', w (i.succAbove k) • (Fin.removeNth i L) k := by
      rw [← heq, hsum, add_sub_cancel_right]
    rw [← h1, inv_smul_smul₀ hwi]
  rw [← hLi]
  exact (Fin.insertNth_self_removeNth i L).symm
lemma differentiableAt_insertNth {R' r : ℕ} (i : Fin (R' + 1))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → E r} {h : V → (Fin R' → E r)} {x : V}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    DifferentiableAt ℝ (fun p => Fin.insertNth (α := fun _ => E r) i (g p) (h p)) x := by
  refine differentiableAt_pi.2 fun k => ?_
  refine Fin.succAboveCases i ?_ ?_ k
  · simpa using hg
  · intro j
    simpa using (differentiableAt_pi.1 hh j)
section
variable {ι : Type} [Countable ι] {r R : ℕ}
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
lemma low_image {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (h : Module.finrank ℝ V < r) {s : Set V} {f : V → E r}
    (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) : volume (f '' s) = 0 := by
  obtain ⟨e⟩ : Nonempty (V ≃L[ℝ] E (Module.finrank ℝ V)) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [E])
  exact measure_image_prod_eq_zero_of_lt h e hf
theorem linear_avoidance (hd : Module.finrank ℝ P < r)
    (s : ι → Set P) (w : ι → P → E R) (v : ι → P → E r)
    (hw : ∀ a, ∀ x ∈ s a, DifferentiableAt ℝ (w a) x)
    (hv : ∀ a, ∀ x ∈ s a, DifferentiableAt ℝ (v a) x) :
    ∃ L : E R →L[ℝ] E r, ∀ a, ∀ x ∈ s a, w a x ≠ 0 → L (w a x) ≠ v a x := by
  cases R with
  | zero => exact ⟨0, fun _ _ _ h ↦ (h (Subsingleton.elim _ _)).elim⟩
  | succ R =>
    obtain ⟨e⟩ : Nonempty ((Fin (R+1) → E r) ≃L[ℝ] E ((R+1)*r)) :=
      FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
        (by simp [E, Module.finrank_pi_fintype])
    let U (a : ι) (i : Fin (R+1)) : Set ((Fin R → E r) × P) :=
      {z | z.2 ∈ s a ∧ w a z.2 i ≠ 0}
    let φ (a : ι) (i : Fin (R+1)) (z : (Fin R → E r) × P) :=
      e (Fin.insertNth i ((w a z.2 i)⁻¹ •
        (v a z.2 - ∑ k : Fin R, w a z.2 (i.succAbove k) • z.1 k)) z.1)
    let Bad := ⋃ a, ⋃ i, φ a i '' U a i
    have hBad : volume Bad = 0 := by
      refine measure_iUnion_null fun a ↦ measure_iUnion_null fun i ↦ low_image ?_ ?_
      · simp only [Module.finrank_prod, E, Module.finrank_pi_fintype, Module.finrank_self,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_id, mul_one]
        rw [add_mul, one_mul]
        omega
      · intro z hz
        have hwz : DifferentiableAt ℝ (fun x : (Fin R → E r) × P ↦ w a x.2) z :=
          (hw a _ hz.1).comp z differentiableAt_snd
        have hvz : DifferentiableAt ℝ (fun x : (Fin R → E r) × P ↦ v a x.2) z :=
          (hv a _ hz.1).comp z differentiableAt_snd
        have hsum : DifferentiableAt ℝ (fun x : (Fin R → E r) × P ↦
            ∑ k : Fin R, w a x.2 (i.succAbove k) • x.1 k) z :=
          DifferentiableAt.fun_sum fun k _ ↦
            (differentiableAt_pi.1 hwz (i.succAbove k)).smul
              (differentiableAt_pi.1 differentiableAt_fst k)
        exact e.differentiableAt.comp z (differentiableAt_insertNth i
          (((differentiableAt_pi.1 hwz i).inv hz.2).smul (hvz.sub hsum)) differentiableAt_fst)
    have hc : Badᶜ.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
      rw [h] at hBad
      exact isOpen_univ.measure_ne_zero volume univ_nonempty hBad
    obtain ⟨A,hA⟩ := hc
    let L := e.symm A
    refine ⟨applyLin L, fun a x hx hn he ↦ hA ?_⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    change w a x i ≠ 0 at hi
    refine mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨i, (Fin.removeNth i L, x), ⟨hx,hi⟩, ?_⟩⟩
    dsimp only [φ]
    rw [← solve_column i L (w a x) (v a x) hi he]
    exact e.apply_symm_apply A
end
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/proofs/mo-300802.lean#L385-L619 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/statements/mo-300802.lean
lemma mfderiv_chartAt_bijective {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace B M] [IsManifold (𝓘(ℝ, B)) ∞ M]
    (p x : M) (hx : x ∈ (chartAt B p).source) :
    Bijective (mfderiv (𝓘(ℝ, B)) (𝓘(ℝ, B)) (chartAt B p) x) := by
  let φ := chartAt B p
  have hφ : MDifferentiableAt (𝓘(ℝ, B)) (𝓘(ℝ, B)) φ x :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, B)) (n := ∞) (x := p)).contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hφs : MDifferentiableAt (𝓘(ℝ, B)) (𝓘(ℝ, B)) φ.symm (φ x) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, B)) (n := ∞) (x := p)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hx))).mdifferentiableAt (by simp)
  have hleft : ∀ u : TangentSpace (𝓘(ℝ, B)) x,
      mfderiv (𝓘(ℝ, B)) (𝓘(ℝ, B)) φ.symm (φ x) (mfderiv (𝓘(ℝ, B)) (𝓘(ℝ, B)) φ x u) = u := by
    intro u
    have h1 := mfderiv_comp_apply x hφs hφ u
    have hev : (φ.symm ∘ φ) =ᶠ[𝓝 x] id := by
      filter_upwards [φ.open_source.mem_nhds hx] with y hy
      exact φ.left_inv hy
    rw [← h1, hev.mfderiv_eq, mfderiv_id]
    rfl
  have hright : ∀ v : TangentSpace (𝓘(ℝ, B)) (φ x),
      mfderiv (𝓘(ℝ, B)) (𝓘(ℝ, B)) φ x (mfderiv (𝓘(ℝ, B)) (𝓘(ℝ, B)) φ.symm (φ x) v) = v := by
    intro v
    have h1 := mfderiv_comp_apply_of_eq (φ x) hφ hφs (φ.left_inv hx) v
    have hev : (φ ∘ φ.symm) =ᶠ[𝓝 (φ x)] id := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hx)] with y hy
      exact φ.right_inv hy
    rw [← h1, hev.mfderiv_eq, mfderiv_id]
    rfl
  exact ⟨fun u v huv => by rw [← hleft u, ← hleft v, huv],
    fun v => ⟨mfderiv (𝓘(ℝ, B)) (𝓘(ℝ, B)) φ.symm (φ x) v, hright v⟩⟩
lemma mfderiv_eq_fderiv_comp_chart {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace B M] [IsManifold (𝓘(ℝ, B)) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (hf : ContMDiff (𝓘(ℝ, B)) 𝓘(ℝ, F) ∞ f)
    (p x : M) (hx : x ∈ (chartAt B p).source) :
    mfderiv (𝓘(ℝ, B)) 𝓘(ℝ, F) f x =
      (fderiv ℝ (f ∘ (chartAt B p).symm) (chartAt B p x)).comp
        (mfderiv (𝓘(ℝ, B)) (𝓘(ℝ, B)) (chartAt B p) x) := by
  let φ := chartAt B p
  have hφ : MDifferentiableAt (𝓘(ℝ, B)) (𝓘(ℝ, B)) φ x :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, B)) (n := ∞) (x := p)).contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hφs : MDifferentiableAt (𝓘(ℝ, B)) (𝓘(ℝ, B)) φ.symm (φ x) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, B)) (n := ∞) (x := p)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hx))).mdifferentiableAt (by simp)
  have hf_diff : MDifferentiableAt (𝓘(ℝ, B)) 𝓘(ℝ, F) f (φ.symm (φ x)) := by
    rw [φ.left_inv hx]; exact (hf x).mdifferentiableAt (by simp)
  have hcomp_diff : MDifferentiableAt (𝓘(ℝ, B)) 𝓘(ℝ, F) (f ∘ φ.symm) (φ x) :=
    hf_diff.comp (φ x) hφs
  have hev : f =ᶠ[𝓝 x] (f ∘ φ.symm) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hx] with y hy
    simp [φ.left_inv hy]
  rw [hev.mfderiv_eq, mfderiv_comp x hcomp_diff hφ, mfderiv_eq_fderiv]
  rfl
lemma contDiffOn_comp_chart_symm {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace B M] [IsManifold (𝓘(ℝ, B)) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (hf : ContMDiff (𝓘(ℝ, B)) 𝓘(ℝ, F) ∞ f) (p : M) :
    ContDiffOn ℝ ∞ (f ∘ (chartAt B p).symm) (chartAt B p).target := by
  let φ := chartAt B p
  have hmd : ContMDiffOn (𝓘(ℝ, B)) 𝓘(ℝ, F) ∞ (f ∘ φ.symm) φ.target :=
    hf.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, B)) (x := p))
  exact (contMDiffOn_iff_contDiffOn.1 hmd)
lemma contDiffAt_comp_chart_symm {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace B M] [IsManifold (𝓘(ℝ, B)) ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (hf : ContMDiff (𝓘(ℝ, B)) 𝓘(ℝ, F) ∞ f) (p : M)
    {y : B} (hy : y ∈ (chartAt B p).target) :
    ContDiffAt ℝ ∞ (f ∘ (chartAt B p).symm) y :=
  (contDiffOn_comp_chart_symm hf p).contDiffAt ((chartAt B p).open_target.mem_nhds hy)
lemma differentiableAt_fderiv_apply_of_contDiffAt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {y v : E} (hg : ContDiffAt ℝ ∞ g y) :
    DifferentiableAt ℝ (fun p : E × E => fderiv ℝ g p.1 p.2) (y, v) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := (1 : ℕ∞)) (by norm_cast)).differentiableAt (by simp)
  exact (hfd.comp (y, v) differentiableAt_fst).clm_apply differentiableAt_snd
section
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {M : Type} [TopologicalSpace M] [ChartedSpace B M] [IsManifold 𝓘(ℝ,B) ∞ M]
    {s : Set M} {R r : ℕ} {ι : Type} [Countable ι]
theorem avoid_jet (hs : IsCompact s) (hd : 2 * Module.finrank ℝ B + 1 < r)
    {f : M → E R} (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E R) ∞ f)
    {g : ι → M → E r} (hg : ∀ i, ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E r) ∞ (g i)) :
    ∃ L : E R →L[ℝ] E r, ∀ x ∈ s, ∀ u,
      mfderiv 𝓘(ℝ,B) 𝓘(ℝ,E R) f x u ≠ 0 →
      ∀ i (a : ℝ), L (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,E R) f x u) ≠
        a • mfderiv 𝓘(ℝ,B) 𝓘(ℝ,E r) (g i) x u := by
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover (fun x ↦ (chartAt B x).source)
    (fun x ↦ (chartAt B x).open_source) (fun x _ ↦ mem_iUnion.2 ⟨x, mem_chart_source B x⟩)
  let U (p : ↥t × ι) : Set ((B × B) × ℝ) :=
    {z | z.1.1 ∈ (chartAt B p.1.val).target}
  let F (p : ↥t × ι) (z : (B × B) × ℝ) :=
    fderiv ℝ (f ∘ (chartAt B p.1.val).symm) z.1.1 z.1.2
  let H (p : ↥t × ι) (z : (B × B) × ℝ) :=
    z.2 • fderiv ℝ (g p.2 ∘ (chartAt B p.1.val).symm) z.1.1 z.1.2
  have hdim : Module.finrank ℝ ((B × B) × ℝ) < r := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, ← two_mul]
    exact hd
  obtain ⟨L,hL⟩ := linear_avoidance hdim U F H
    (by
      intro p z hz
      have hv := differentiableAt_fderiv_apply_of_contDiffAt (v := z.1.2)
        (contDiffAt_comp_chart_symm hf p.1.val (y := z.1.1) hz)
      have h0 := hv.comp (f := Prod.fst) z (show DifferentiableAt ℝ Prod.fst z from differentiableAt_fst)
      exact h0)
    (by
      intro p z hz
      have hv := differentiableAt_fderiv_apply_of_contDiffAt (v := z.1.2)
        (contDiffAt_comp_chart_symm (hg p.2) p.1.val (y := z.1.1) hz)
      have h0 := hv.comp (f := Prod.fst) z (show DifferentiableAt ℝ Prod.fst z from differentiableAt_fst)
      exact (show DifferentiableAt ℝ Prod.snd z from differentiableAt_snd).smul h0)
  refine ⟨L, fun x hx u hu i a ↦ ?_⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.1 (ht hx)
  rw [mfderiv_eq_fderiv_comp_chart hf y x hxy] at hu ⊢
  rw [mfderiv_eq_fderiv_comp_chart (hg i) y x hxy]
  exact hL (⟨y,hy⟩,i) ((chartAt B y x, mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B y) x u),a)
    ((chartAt B y).map_source hxy) hu
lemma post_mfderiv {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f : M → P} (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,P) ∞ f)
    (L : P →L[ℝ] Q) (x : M) :
    mfderiv 𝓘(ℝ,B) 𝓘(ℝ,Q) (L ∘ f) x = L.comp (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,P) f x) := by
  rw [mfderiv_comp x (L.contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _)
    (hf.mdifferentiable (by simp) _), mfderiv_eq_fderiv, L.fderiv]
  rfl
lemma jet_project (hs : IsCompact s) (hd : 2 * Module.finrank ℝ B + 1 < r)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : M → F} (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,F) ∞ f)
    (hi : ∀ x ∈ s, Injective (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,F) f x)) :
    ∃ j : M → E r, ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,E r) ∞ j ∧
      ∀ x ∈ s, Injective (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,E r) j x) := by
  let e : F ≃L[ℝ] E (Module.finrank ℝ F) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [E])
  have he := e.toContinuousLinearMap.contMDiff.comp hf
  obtain ⟨L,hL⟩ := avoid_jet hs hd he (g := fun _ : Unit ↦ fun _ ↦ (0 : E r))
    (fun _ ↦ contMDiff_const)
  refine ⟨_,L.contMDiff.comp he, fun x hx ↦ ?_⟩
  rw [post_mfderiv he]
  intro u v huv
  by_contra h
  have hn : mfderiv 𝓘(ℝ,B) 𝓘(ℝ,E (Module.finrank ℝ F))
      (e.toContinuousLinearMap ∘ f) x (u - v) ≠ 0 := by
    erw [post_mfderiv hf, map_sub]
    exact sub_ne_zero.mpr fun ee ↦ h (hi x hx (e.injective ee))
  apply hL x hx (u-v) hn () 0
  erw [zero_smul, map_sub, map_sub, sub_eq_zero]
  exact huv
end
theorem jet_exists {d : ℕ} (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (E d) X] [IsManifold 𝓘(ℝ,E d) ∞ X] :
    ∃ j : ℝ × X → D d, ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,D d) ∞ j ∧
      ∀ x, Injective (mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,D d) j (0,x)) := by
  obtain ⟨n,e,he,-,hi⟩ := exists_embedding_euclidean_of_compact (I:=𝓘(ℝ,E d)) (M:=X)
  have hp : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ∞
      (fun x : ℝ × X ↦ (x.1,e x.2)) :=
    contMDiff_fst.prodMk_space (he.comp contMDiff_snd)
  letI : ChartedSpace (ℝ × E d) (ℝ × X) := prodChartedSpace ℝ ℝ (E d) X
  have hm : IsManifold 𝓘(ℝ,ℝ × E d) ∞ (ℝ × X) := by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) ∞ (ℝ × X))
  have hd : 2 * Module.finrank ℝ (ℝ × E d) + 1 < 4*d+4 := by
    simp [Module.finrank_prod, E]
    omega
  have hs := isCompact_range (show Continuous (fun x : X ↦ ((0 : ℝ),x)) by fun_prop)
  have hp' : ContMDiff 𝓘(ℝ,ℝ × E d) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) ∞
      (fun x : ℝ × X ↦ (x.1,e x.2)) := by
    rw [modelWithCornersSelf_prod]
    exact hp
  obtain ⟨j,hj,hij⟩ := jet_project hs hd hp' (by
    intro x _ u v huv
    have aux (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
        (L : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] P) :
        mfderiv 𝓘(ℝ,ℝ × E d) 𝓘(ℝ,P) (L ∘ fun y : ℝ × X ↦ (y.1,e y.2)) x u =
        mfderiv 𝓘(ℝ,ℝ × E d) 𝓘(ℝ,P) (L ∘ fun y : ℝ × X ↦ (y.1,e y.2)) x v := by
      rw [post_mfderiv hp']
      exact congrArg L huv
    have h₁ := aux _ (ContinuousLinearMap.fst ℝ _ _)
    have h₂ := aux _ (ContinuousLinearMap.snd ℝ _ _)
    rw [modelWithCornersSelf_prod] at h₁ h₂
    change mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,ℝ) Prod.fst x u =
      mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,ℝ) Prod.fst x v at h₁
    change mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) (e ∘ Prod.snd) x u =
      mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) (e ∘ Prod.snd) x v at h₂
    rw [mfderiv_fst] at h₁
    rw [mfderiv_comp x (he.mdifferentiable (by simp) _) mdifferentiableAt_snd, mfderiv_snd] at h₂
    exact Prod.ext h₁ (hi x.2 h₂))
  rw [← modelWithCornersSelf_prod]
  exact ⟨j,hj,fun x ↦ hij _ ⟨x,rfl⟩⟩
end MO362233Gauss
end
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/proofs/PoincareConjecture.poincare_conjecture.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.lean#L347-L355 (via LTS Wiki)
-- Source: PoincareMT/Proofs/M76/Mathlib/OrthogonalKernelProjection.lean
section
open Set
namespace ContinuousLinearMap
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem isInvertible_self_comp_adjoint_of_surjective (Q : E →L[ℝ] F)
    (hQ : Function.Surjective Q) : (Q.comp (adjoint Q)).IsInvertible := by
  have hker : (Q.comp (adjoint Q)).ker = ⊥ := by
    rw [ker_self_comp_adjoint, ← orthogonal_range,
      LinearMap.range_eq_top.mpr hQ, Submodule.top_orthogonal_eq_bot]
  have hinj : Function.Injective (Q.comp (adjoint Q)) := LinearMap.ker_eq_bot.mp hker
  have hsurj : Function.Surjective (Q.comp (adjoint Q)) :=
    LinearMap.injective_iff_surjective.mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective (Q.comp (adjoint Q)) hker
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩
noncomputable def kernelProjectionFormula (Q : E →L[ℝ] F) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - ((adjoint Q).comp (Q.comp (adjoint Q)).inverse).comp Q
theorem starProjection_ker_eq_formula (Q : E →L[ℝ] F) (hQ : Function.Surjective Q) :
    Q.ker.starProjection = Q.kernelProjectionFormula := by
  have hS := Q.isInvertible_self_comp_adjoint_of_surjective hQ
  ext x
  change Q.ker.starProjection x = x - (adjoint Q) ((Q.comp (adjoint Q)).inverse (Q x))
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change Q (x - (adjoint Q) ((Q.comp (adjoint Q)).inverse (Q x))) = 0
    have he := hS.self_apply_inverse (Q x)
    change Q ((adjoint Q) ((Q.comp (adjoint Q)).inverse (Q x))) = Q x at he
    rw [map_sub, he, sub_self]
  · intro w hw
    have hw' : Q w = 0 := hw
    rw [sub_sub_cancel, adjoint_inner_left, hw', inner_zero_right]
theorem continuousAt_kernelProjectionFormula (Q : E →L[ℝ] F) (hQ : Function.Surjective Q) :
    ContinuousAt (kernelProjectionFormula : (E →L[ℝ] F) → E →L[ℝ] E) Q := by
  have hadj : ContinuousAt (adjoint : (E →L[ℝ] F) → F →L[ℝ] E) Q :=
    adjoint.continuous.continuousAt
  have hS : ContinuousAt (fun R : E →L[ℝ] F => R.comp (adjoint R)) Q :=
    continuousAt_id.clm_comp hadj
  have hinverse : ContinuousAt (inverse : (F →L[ℝ] F) → F →L[ℝ] F)
      (Q.comp (adjoint Q)) :=
    (Q.isInvertible_self_comp_adjoint_of_surjective hQ).contDiffAt_map_inverse
      (n := 0) |>.continuousAt
  have hi : ContinuousAt (fun R : E →L[ℝ] F => (R.comp (adjoint R)).inverse) Q :=
    hinverse.comp (f := fun R : E →L[ℝ] F => R.comp (adjoint R)) hS
  exact continuousAt_const.sub ((hadj.clm_comp hi).clm_comp continuousAt_id)
theorem continuous_kernel_starProjection :
    Continuous (fun Q : {Q : E →L[ℝ] F // Function.Surjective Q} => Q.val.ker.starProjection) := by
  have he : (fun Q : {Q : E →L[ℝ] F // Function.Surjective Q} => Q.val.ker.starProjection) =
      (fun Q => Q.val.kernelProjectionFormula) :=
    funext (fun Q => Q.val.starProjection_ker_eq_formula Q.property)
  rw [he]
  exact continuous_iff_continuousAt.mpr (fun Q =>
    (Q.val.continuousAt_kernelProjectionFormula Q.property).comp
      continuous_subtype_val.continuousAt)
end ContinuousLinearMap
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
section
open ContinuousLinearMap
variable {B F : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ B] [FiniteDimensional ℝ F]
set_option maxHeartbeats 650000 in
theorem star_range_continuous :
    Continuous (fun Q : {Q : B →L[ℝ] F // Function.Injective Q} ↦
      Q.val.range.starProjection) := by
  have hs (Q : {Q : B →L[ℝ] F // Function.Injective Q}) : Surjective (adjoint Q.val) := by
    change Surjective (adjoint Q.val).toLinearMap
    rw [← LinearMap.range_eq_top, ← Submodule.orthogonal_eq_bot_iff, orthogonal_range,
      adjoint_adjoint, LinearMap.ker_eq_bot]
    exact Q.2
  have h := (continuous_kernel_starProjection (E:=F) (F:=B)).comp
    (show Continuous (fun Q : {Q : B →L[ℝ] F // Injective Q} ↦ (⟨adjoint Q.val, hs Q⟩ : {Q : F →L[ℝ] B // Surjective Q})) from
      (adjoint.continuous.comp continuous_subtype_val).subtype_mk _)
  have e (Q : {Q : B →L[ℝ] F // Injective Q}) :
      Q.val.range.starProjection = ContinuousLinearMap.id ℝ F -
        (adjoint Q.val).ker.starProjection := by
    have hq := congrArg (fun W : Submodule ℝ F ↦ W.starProjection)
      (orthogonal_range Q.val)
    rw [← hq, Submodule.starProjection_orthogonal, sub_sub_cancel]
  simp_rw [e]
  exact continuous_const.sub h
end
variable {d : ℕ}
abbrev EC (d : ℕ) := EuclideanSpace ℝ (Fin (4*d+4))
abbrev ec (d : ℕ) : D d ≃L[ℝ] EC d := (EuclideanSpace.equiv _ ℝ).symm
def project (W : Submodule ℝ (D d)) : D d →L[ℝ] D d :=
  (ec d).symm.toContinuousLinearMap.comp
    ((W.map (ec d).toLinearEquiv.toLinearMap).starProjection.comp
      (ec d).toContinuousLinearMap)
lemma project_mem (W : Submodule ℝ (D d)) (x : D d) : project W x ∈ W := by
  obtain ⟨y,hy,e⟩ := Submodule.mem_map.1
    ((W.map (ec d).toLinearEquiv.toLinearMap).starProjection_apply_mem (ec d x))
  change ec d y = _ at e
  change (ec d).symm ((W.map (ec d).toLinearEquiv.toLinearMap).starProjection (ec d x)) ∈ W
  rw [← e, ContinuousLinearEquiv.symm_apply_apply]
  exact hy
lemma project_fixes {W : Submodule ℝ (D d)} {x : D d} (hx : x ∈ W) :
    project W x = x := by
  have h : ec d x ∈ W.map (ec d).toLinearEquiv.toLinearMap :=
    Submodule.mem_map.2 ⟨_,hx,rfl⟩
  change (ec d).symm ((W.map (ec d).toLinearEquiv.toLinearMap).starProjection (ec d x)) = _
  rw [Submodule.starProjection_eq_self_iff.2 h, ContinuousLinearEquiv.symm_apply_apply]
def plane (W : Submodule ℝ (D d)) : G d :=
  ⟨project W, ContinuousLinearMap.ext (fun x ↦ project_fixes (project_mem W x))⟩
lemma plane_range (W : Submodule ℝ (D d)) : range (plane W).val = W := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact project_mem _ _
  · intro h
    exact ⟨x,project_fixes (W:=W) h⟩
section
variable {A B : Type} [TopologicalSpace A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [FiniteDimensional ℝ B]
set_option maxHeartbeats 650000 in
lemma map_range_basis {U H V : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : B →L[ℝ] U) (e : H ≃L[ℝ] B) (u : U ≃L[ℝ] V) :
    T.range.map u.toLinearEquiv.toLinearMap =
      (u.toContinuousLinearMap.comp (T.comp e.toContinuousLinearMap)).range := by
  ext y
  constructor
  · intro hy
    obtain ⟨w,hw,hw'⟩ := Submodule.mem_map.1 hy
    obtain ⟨z,hz⟩ := LinearMap.mem_range.1 hw
    change T z = w at hz
    change u w = y at hw'
    exact LinearMap.mem_range.2 ⟨e.symm z, show u (T (e (e.symm z))) = y by
      rw [e.apply_symm_apply, hz, hw']⟩
  · intro hy
    obtain ⟨w,hw⟩ := LinearMap.mem_range.1 hy
    exact Submodule.mem_map.2 ⟨T (e w),LinearMap.mem_range.2 ⟨_,rfl⟩,hw⟩
set_option maxHeartbeats 650000 in
lemma star_map_cont {U H V : Type}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {f : A → B →L[ℝ] U} (hf : Continuous f) (hi : ∀ x, Injective (f x))
    (e : H ≃L[ℝ] B) (u : U ≃L[ℝ] V) :
    Continuous (fun x ↦ ((f x).range.map u.toLinearEquiv.toLinearMap).starProjection) := by
  let J := fun x ↦ u.toContinuousLinearMap.comp ((f x).comp e.toContinuousLinearMap)
  have hj : Continuous J :=
    (continuous_const (y:=u.toContinuousLinearMap)).clm_comp
      (hf.clm_comp (continuous_const (y:=e.toContinuousLinearMap)))
  have hJ (x : A) : Injective (J x) := u.injective.comp ((hi x).comp e.injective)
  have he (x : A) : (f x).range.map u.toLinearEquiv.toLinearMap = (J x).range := by
    exact map_range_basis (f x) e u
  have hd : Continuous (fun x ↦ (⟨J x,hJ x⟩ : {L : H →L[ℝ] V // Injective L})) :=
    hj.subtype_mk _
  have hc := (star_range_continuous (B:=H) (F:=V)).comp hd
  refine hc.congr fun x ↦ ?_
  exact congrArg (fun W : Submodule ℝ V ↦ W.starProjection) (he x).symm
set_option maxHeartbeats 650000 in
lemma cont_plane {f : A → B →L[ℝ] D d} (hf : Continuous f) (hi : ∀ x, Injective (f x)) :
    Continuous (fun x ↦ plane (d:=d) (f x).range) := by
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ B))
  let e : H ≃L[ℝ] B := ContinuousLinearEquiv.ofFinrankEq (by simp [H])
  have hc := star_map_cont hf hi e (ec d)
  have ht := (continuous_const (y:=(ec d).symm.toContinuousLinearMap)).clm_comp
    (hc.clm_comp (continuous_const (y:=(ec d).toContinuousLinearMap)))
  exact ht.subtype_mk _
end
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
section
variable {A B M : Type} [TopologicalSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace M] [ChartedSpace B M] [IsManifold 𝓘(ℝ,B) ∞ M] {d : ℕ}
omit [FiniteDimensional ℝ B] in
lemma fderiv_cont {f : M → D d} (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ f)
    (p : M) {x : A → M} (hx : Continuous x) (hs : ∀ a, x a ∈ (chartAt B p).source) :
    Continuous fun a ↦ fderiv ℝ (f ∘ (chartAt B p).symm) (chartAt B p (x a)) := by
  have hc := (chartAt B p).continuousOn.comp_continuous hx hs
  refine continuous_iff_continuousAt.2 fun a ↦ ?_
  exact ((contDiffAt_comp_chart_symm hf p ((chartAt B p).map_source (hs a))).fderiv_right
    (m := (1 : ℕ∞)) (by norm_cast)).continuousAt.comp (f := (chartAt B p) ∘ x) hc.continuousAt
abbrev jet (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    {N : Type} [TopologicalSpace N] [ChartedSpace B N] (f : N → D d) (x : N) :
    TangentSpace 𝓘(ℝ,B) x →L[ℝ] D d :=
  mfderiv 𝓘(ℝ,B) 𝓘(ℝ,D d) f x
theorem plane_linear {f g : M → D d} (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ f)
    (hg : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ g)
    {x : A → M} (hx : Continuous x) {u v : A → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hi : ∀ a, Injective (u a • jet B f (x a) +
      v a • jet B g (x a))) :
    Continuous (fun a ↦ plane (u a • jet B f (x a) +
      v a • jet B g (x a)).range) := by
  refine continuous_iff_continuousAt.2 fun b ↦ ?_
  let p := x b
  let U := x ⁻¹' (chartAt B p).source
  have hU : U ∈ 𝓝 b :=
    ((chartAt B p).open_source.preimage hx).mem_nhds (mem_chart_source B p)
  refine ContinuousOn.continuousAt ?_ hU
  rw [continuousOn_iff_continuous_domRestrict]
  let T (a : U) := u a • fderiv ℝ (f ∘ (chartAt B p).symm) (chartAt B p (x a)) +
    v a • fderiv ℝ (g ∘ (chartAt B p).symm) (chartAt B p (x a))
  have hx' : Continuous (fun a : U ↦ x a) := hx.comp continuous_subtype_val
  have hs (a : U) : x a ∈ (chartAt B p).source := a.prop
  have hT : Continuous T :=
    ((hu.comp continuous_subtype_val).smul (fderiv_cont hf p hx' hs)).add
      ((hv.comp continuous_subtype_val).smul (fderiv_cont hg p hx' hs))
  have he (a : U) : u a • jet B f (x a) +
      v a • jet B g (x a) =
      (T a).comp (mfderiv 𝓘(ℝ,B) 𝓘(ℝ,B) (chartAt B p) (x a)) := by
    unfold jet
    rw [mfderiv_eq_fderiv_comp_chart hf p _ (hs a), mfderiv_eq_fderiv_comp_chart hg p _ (hs a)]
    rfl
  have hi' (a : U) : Injective (T a) := by
    have he' := hi a
    rw [he a] at he'
    intro z w h
    obtain ⟨y,rfl⟩ := (mfderiv_chartAt_bijective p _ (hs a)).2 z
    obtain ⟨q,rfl⟩ := (mfderiv_chartAt_bijective p _ (hs a)).2 w
    rw [he' h]
  refine (cont_plane hT hi').congr fun a ↦ ?_
  dsimp only [domRestrict]
  rw [he a]
  congr 1
  symm
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨y,rfl⟩ := (mfderiv_chartAt_bijective p _ (hs a)).2 z
    exact ⟨y,rfl⟩
theorem plane_cont {f : M → D d} (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ f)
    {x : A → M} (hx : Continuous x)
    (hi : ∀ a, Injective (jet B f (x a))) :
    Continuous (fun a ↦ plane (jet B f (x a)).range) := by
  simpa using plane_linear hf hf hx (continuous_const (y:=(1:ℝ))) (continuous_const (y:=(0:ℝ)))
    (fun a ↦ by simpa using hi a)
lemma plane_hom {f g : M → D d} (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ f)
    (hg : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ g)
    {x : A → M} (hx : Continuous x)
    (hi : ∀ a, Injective (jet B f (x a)))
    (hj : ∀ a, Injective (jet B g (x a)))
    (hne : ∀ a w, w ≠ 0 → ∀ t : ℝ, jet B g (x a) w ≠
      t • jet B f (x a) w) :
    ContinuousMap.Homotopic ⟨_,plane_cont hf hx hi⟩ ⟨_,plane_cont hg hx hj⟩ := by
  let u := fun z : unitInterval × A ↦ 1 - (z.1 : ℝ)
  let v := fun z : unitInterval × A ↦ (z.1 : ℝ)
  have H := plane_linear hf hg (hx.comp continuous_snd) (show Continuous u by unfold u; fun_prop)
    (show Continuous v by unfold v; fun_prop)
  refine ⟨⟨⟨_,H ?_⟩,?_,?_⟩⟩
  · intro z p q e
    by_cases h : v z = 0
    · have he : u z = 1 := by change 1 - v z = 1; rw [h,sub_zero]
      simpa [he,h] using hi z.2 (by simpa [he,h] using e)
    by_contra hn
    apply hne z.2 (p-q) (sub_ne_zero.mpr hn) (-(u z) / v z)
    have he := (map_sub _ p q).trans (sub_eq_zero.mpr e)
    rw [add_apply, smul_apply,
      smul_apply] at he
    apply (smul_right_inj h).mp
    rw [smul_smul, mul_div_cancel₀ _ h, neg_smul]
    exact eq_neg_of_add_eq_zero_right he
  · intro a
    dsimp only [u,v,comp_apply]
    simp
  · intro a
    dsimp only [u,v,comp_apply]
    simp
end
section
variable {A B M : Type} [TopologicalSpace A] {d : ℕ}
lemma idemp_mix {P Q : G d} (h : range P.val = range Q.val) (t : ℝ) :
    let K := (1-t) • P.val + t • Q.val
    K.comp K = K := by
  have hp (x : D d) : P.val (Q.val x) = Q.val x := by
    obtain ⟨z,hz⟩ := (show Q.val x ∈ range P.val from h.symm ▸ mem_range_self x)
    rw [← hz]
    exact congrArg (fun T : D d →L[ℝ] D d ↦ T z) P.prop
  have hq (x : D d) : Q.val (P.val x) = P.val x := by
    obtain ⟨z,hz⟩ := (show P.val x ∈ range Q.val from h ▸ mem_range_self x)
    rw [← hz]
    exact congrArg (fun T : D d →L[ℝ] D d ↦ T z) Q.prop
  have ha (x : D d) : P.val (P.val x) = P.val x :=
    congrArg (fun T : D d →L[ℝ] D d ↦ T x) P.prop
  have hb (x : D d) : Q.val (Q.val x) = Q.val x :=
    congrArg (fun T : D d →L[ℝ] D d ↦ T x) Q.prop
  intro K
  ext1 x
  simp only [K, ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_add,
    map_smul, ha, hb, hp, hq, ← add_smul, sub_add_cancel, one_smul]
lemma hom_of_range {p q : C(A,G d)} (h : ∀ a, range (p a).val = range (q a).val) :
    p.Homotopic q := by
  let K := fun z : unitInterval × A ↦ (1 - (z.1 : ℝ)) • (p z.2).val + (z.1 : ℝ) • (q z.2).val
  have hc : Continuous K := by unfold K; fun_prop
  refine ⟨⟨⟨_,hc.subtype_mk (fun z ↦ idemp_mix (h z.2) z.1)⟩,?_,?_⟩⟩
  · intro a
    apply Subtype.ext
    simp [K]
  · intro a
    apply Subtype.ext
    simp [K]
variable [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace M] [ChartedSpace B M] [IsManifold 𝓘(ℝ,B) ∞ M]
lemma jets_homotopic [CompactSpace A] {x : A → M} (hx : Continuous x)
    (hd : 2 * Module.finrank ℝ B + 1 < 4*d+4)
    {f g : M → D d} (hf : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ f)
    (hg : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ g)
    (hi : ∀ a, Injective (jet B f (x a))) (hj : ∀ a, Injective (jet B g (x a))) :
    ContinuousMap.Homotopic ⟨_,plane_cont hf hx hi⟩ ⟨_,plane_cont hg hx hj⟩ := by
  let b := fun i : Bool ↦ if i then f else g
  have hb (i : Bool) : ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,D d) ∞ (b i) := by
    cases i
    · exact hg
    · exact hf
  obtain ⟨L,hL⟩ := avoid_jet (isCompact_range hx) hd hf hb
  have hL' (a : A) (w : TangentSpace 𝓘(ℝ,B) (x a)) (hw : w ≠ 0) (i : Bool) (t : ℝ) :
      jet B (L ∘ f) (x a) w ≠ t • jet B (b i) (x a) w := by
    have hw' : jet B f (x a) w ≠ 0 := fun e ↦ hw (hi a (e.trans (map_zero _).symm))
    unfold jet
    rw [post_mfderiv hf]
    exact hL (x a) (mem_range_self a) w hw' i t
  have hJ (a : A) : Injective (jet B (L ∘ f) (x a)) := by
    intro p q e
    by_contra hn
    apply hL' a (p-q) (sub_ne_zero.mpr hn) true 0
    rw [map_sub, e, sub_self, zero_smul]
  exact (plane_hom hf (L.contMDiff.comp hf) hx hi hJ (fun a w hw ↦ hL' a w hw true)).trans
    (plane_hom hg (L.contMDiff.comp hf) hx hj hJ (fun a w hw ↦ hL' a w hw false)).symm
end
section
variable {d : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
  [ChartedSpace (E d) X] [IsManifold 𝓘(ℝ,E d) ∞ X]
theorem realized_exists [T2Space X] : ∃ g : C(X,G d), Realized g := by
  obtain ⟨j,hj,hij⟩ := jet_exists (d:=d) X
  let : ChartedSpace (ℝ × E d) (ℝ × X) := prodChartedSpace ℝ ℝ (E d) X
  have hm : IsManifold 𝓘(ℝ,ℝ × E d) ∞ (ℝ × X) := by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) ∞ (ℝ × X))
  unfold Realized
  rw [← modelWithCornersSelf_prod] at hj hij ⊢
  have hc := plane_cont hj (show Continuous (fun x : X ↦ ((0:ℝ),x)) by fun_prop) hij
  exact ⟨⟨_,hc⟩,j,hj,fun x ↦ ⟨hij x, plane_range _⟩⟩
theorem Realized.homotopic {p q : C(X,G d)} (hp : Realized p) (hq : Realized q) :
    p.Homotopic q := by
  obtain ⟨f,hf,hi⟩ := hp
  obtain ⟨g,hg,hj⟩ := hq
  let : ChartedSpace (ℝ × E d) (ℝ × X) := prodChartedSpace ℝ ℝ (E d) X
  have hm : IsManifold 𝓘(ℝ,ℝ × E d) ∞ (ℝ × X) := by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E d)) ∞ (ℝ × X))
  rw [← modelWithCornersSelf_prod] at hf hi hg hj
  have hd : 2 * Module.finrank ℝ (ℝ × E d) + 1 < 4*d+4 := by
    simp [Module.finrank_prod, E]
    omega
  have he := jets_homotopic (show Continuous (fun x : X ↦ ((0:ℝ),x)) by fun_prop)
    hd hf hg (fun a ↦ (hi a).1) (fun a ↦ (hj a).1)
  refine (hom_of_range ?_).trans (he.trans (hom_of_range ?_))
  · exact fun a ↦ (hi a).2.trans (plane_range (jet (ℝ × E d) f (0,a)).range).symm
  · exact fun a ↦ (plane_range (jet (ℝ × E d) g (0,a)).range).trans (hj a).2.symm
end
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
open MO362233Germ
variable {n k : ℕ}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
lemma homotopic_ex {p q : C(X,Y)} (he : p.Homotopic q) {a : Cochain Y n} (ha : Cocycle a) :
    pre q a - pre p a ∈ Ex univ univ n := by
  obtain ⟨H⟩ := he
  let F := fun u : X × ℝ ↦ H (projIcc 0 1 zero_le_one u.2, u.1)
  have hF : Continuous F := H.continuous.comp
    ((continuous_projIcc.comp continuous_snd).prodMk continuous_fst)
  have h := hom_loc isOpen_univ hF.continuousOn (G:=univ) (fun _ _ _ ↦ trivial)
    (show δ a ∈ V univ from fun _ _ ↦ ⟨univ,isOpen_univ,trivial,fun s hs _ ↦ ha s hs⟩)
  have h0 : (fun x ↦ F (x,0)) = p := funext fun x ↦ by
    dsimp only [F]
    rw [projIcc_left]
    exact H.apply_zero x
  have h1 : (fun x ↦ F (x,1)) = q := funext fun x ↦ by
    dsimp only [F]
    rw [projIcc_right]
    exact H.apply_one x
  rw [h1,h0] at h
  exact h
variable [ChartedSpace (E (n+1)) X] [CompactSpace X] [T2Space X]
  [ConnectedSpace X] [IsManifold 𝓘(ℝ,E (n+1)) ∞ X]
theorem Integral.agree {l r : Cochain X (n+1) →ₗ[ℝ] ℝ} (hl : Integral l) (hr : Integral r)
    (ha : PositiveAtlas (n+1) X) {a : Cochain X (n+1)} (hc : Cocycle a) : l a = r a := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨w,hw⟩ := Pt.exists (n := n+1) x
  have hm : a - l a • w ∈ Cy univ univ (n+1) :=
    sub_mem (Cy_open.2 fun _ _ ↦ ⟨univ,isOpen_univ,trivial,fun s hs _ ↦ hc s hs⟩)
      (Submodule.smul_mem _ _ (hw.cy (mem_univ x)))
  have h := hr.ex _ (top1 ha hl.du (Cy_open.1 hm) (by simp [hl.pt x w hw]) hl.ex)
  rw [map_sub, map_smul, hr.pt x w hw, smul_eq_mul, mul_one, sub_eq_zero] at h
  exact h.symm
theorem image_nonempty (ha : PositiveAtlas (n+1) X) : (Images n X).Nonempty := by
  obtain ⟨g,hg⟩ := realized_exists (X:=X) (d:=n+1)
  exact Images.of_realized ha hg
theorem unique_image (ha : PositiveAtlas (n+1) X) : UniqueImage n X := by
  rintro _ ⟨p,hp,v,hv,⟨l,hl,hev⟩,rfl⟩ _ ⟨q,hq,w,hw,⟨r,hr,hew⟩,rfl⟩
  refine (bd_detection _).2 fun a hc ↦ ?_
  rw [map_sub, ev_push, ev_push, hev _ (cocycle_pre _ _ hc), hew _ (cocycle_pre _ _ hc),
    ← hl.agree hr ha (cocycle_pre _ _ hc), ← map_sub]
  exact hl.ex _ (homotopic_ex (hq.homotopic hp) hc)
theorem test_single (ha : PositiveAtlas (n+1) X) {z : ZG n} (hz : z ∈ Images n X)
    {c : Cochain (G (n+1)) (n+1)} (hc : Cocycle c) :
    Test X c ↔ ev c z = 0 := by
  refine ⟨fun h ↦ h.zero hz, fun h ↦ (test_iff ha hc).2 fun w hw ↦ ?_⟩
  have he := (bd_detection _).1 (unique_image ha w hw z hz) c hc
  rwa [map_sub, h, sub_zero] at he
variable [ChartedSpace (E (n+1)) Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] [IsManifold 𝓘(ℝ,E (n+1)) ∞ Y]
def Relation (n k : ℕ) (z y : ZG n) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (p : ℤ) (v : List (ℤ × ZG n)), (∀ x ∈ v, x.2 ∈ Examples n k) ∧
    ∃ w, bd w = m • z - (p • y + signed v)
theorem ev_signed_zero {c : Cochain (G (n+1)) (n+1)} {v : List (ℤ × ZG n)}
    (hv : ∀ x ∈ v, ev c x.2 = 0) : ev c (signed v) = 0 := by
  rw [signed, map_list_sum]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.1 hx
  obtain ⟨u,hu,rfl⟩ := List.mem_map.1 hw
  rw [map_zsmul,hv u hu, smul_zero]
theorem detects_iff_relation (ha : PositiveAtlas (n+1) X) (hb : PositiveAtlas (n+1) Y)
    {z y : ZG n} (hz : z ∈ Images n X) (hy : y ∈ Images n Y) :
    Detects n k X Y ↔ Relation n k z y := by
  refine ⟨fun h ↦ integer_single hb h hz hy (unique_image hb), ?_⟩
  rintro ⟨m,hm,p,v,hv,w,hw⟩ c hc hcy hce
  apply (test_single ha hz hc).2
  have he := (cocycle_iff _).1 hc w
  have hv0 := ev_signed_zero (c:=c) (v:=v) fun u hu ↦ (tests_iff hc).1 hce _ (hv u hu)
  rw [hw, map_sub, map_add, map_nsmul, map_zsmul, hv0, hcy.zero hy, smul_zero, add_zero,
    sub_zero, nsmul_eq_mul] at he
  exact (mul_eq_zero.1 he).resolve_left (by positivity)
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
variable {n k : ℕ}
variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
  [ChartedSpace (E (n+1)) X] [ChartedSpace (E (n+2)) W]
abbrev BallV (k : ℕ) := EuclideanSpace ℝ (Fin (k+1))
def SmoothSlice {n : ℕ} {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
    [ChartedSpace (E (n+1)) X] [ChartedSpace (E (n+2)) W]
    (h : W → ℝ) (e : X → W) : Prop :=
  ContMDiff 𝓘(ℝ,E (n+1)) 𝓘(ℝ,E (n+2)) ∞ e ∧
  (∀ x, h (e x) = 0) ∧
  ∃ (U : Set W) (ρ : W → X), IsOpen U ∧ range e ⊆ U ∧
    ContMDiffOn 𝓘(ℝ,E (n+2)) 𝓘(ℝ,E (n+1)) ∞ ρ U ∧ LeftInverse ρ e
def Ready (n k : ℕ) {W : Type} [TopologicalSpace W] [ChartedSpace (E (n+2)) W]
    (h : W → ℝ) (S : Set W) : Prop :=
  ∃ U : Set W, IsOpen U ∧ S ⊆ U ∧ ∃ p : W → BallV k,
    ContMDiffOn 𝓘(ℝ,E (n+2)) 𝓘(ℝ,BallV k) ∞ p U ∧
    ∀ y ∈ S, ‖p y‖ = 1 ∧
      ∀ v, inner ℝ (p y) v = 0 → ∃ w,
        mfderiv 𝓘(ℝ,E (n+2)) 𝓘(ℝ,ℝ) h y w = 0 ∧
        mfderiv 𝓘(ℝ,E (n+2)) 𝓘(ℝ,BallV k) p y w = v
variable {h : W → ℝ} {e : X → W}
lemma SmoothSlice.inj (he : SmoothSlice (n:=n) h e) : Injective e := by
  obtain ⟨-, -, _, ρ, -, -, -, hinv⟩ := he
  exact hinv.injective
theorem SmoothSlice.ready (he : SmoothSlice (n:=n) h e)
    (hh : ContMDiff 𝓘(ℝ,E (n+2)) 𝓘(ℝ,ℝ) ∞ h)
    (hb : FiberedPart (d:=n) k (fun _ ↦ 0) (univ : Set X)) : Ready n k h (range e) := by
  obtain ⟨p,hp,hp0⟩ := hb
  rw [contMDiffOn_univ] at hp
  obtain ⟨hs,he0,U,ρ,hU,hsub,hρ,hl⟩ := he
  have ht : ContMDiffOn 𝓘(ℝ,E (n+2)) 𝓘(ℝ,BallV k) ∞ (p ∘ ρ) U :=
    hp.comp_contMDiffOn hρ
  refine ⟨U,hU,hsub,p ∘ ρ,ht,?_⟩
  rintro _ ⟨x,rfl⟩
  have hxe := hp0 x trivial rfl
  have heq : (p ∘ ρ) (e x) = p x := congrArg p (hl x)
  refine ⟨heq.symm ▸ hxe.1, fun v hv ↦ ?_⟩
  rw [heq] at hv
  obtain ⟨u,-,hu⟩ := hxe.2 v hv
  have hde := hs.contMDiffAt (x:=x) |>.mdifferentiableAt (by simp)
  refine ⟨mfderiv 𝓘(ℝ,E (n+1)) 𝓘(ℝ,E (n+2)) e x u,?_,?_⟩
  · have hd := mfderiv_comp x (hh.contMDiffAt.mdifferentiableAt (by simp)) hde
    have hz : h ∘ e = fun _ ↦ (0 : ℝ) := funext he0
    rw [hz,mfderiv_const] at hd
    rw [← ContinuousLinearMap.comp_apply, ← hd]
    rfl
  · have hd := mfderiv_comp x ((ht.contMDiffAt (hU.mem_nhds (hsub (mem_range_self x)))).mdifferentiableAt (by simp)) hde
    have hz : (p ∘ ρ) ∘ e = p := funext fun z ↦ congrArg p (hl z)
    rw [hz] at hd
    rw [← ContinuousLinearMap.comp_apply, ← hd]
    exact hu
theorem disjoint_refinement {ι : Type} [Finite ι] [NormalSpace W]
    {S U : ι → Set W} (hc : ∀ i, IsClosed (S i)) (ho : ∀ i, IsOpen (U i))
    (hs : ∀ i, S i ⊆ U i) (hd : univ.PairwiseDisjoint S) :
    ∃ V : ι → Set W, (∀ i, IsOpen (V i)) ∧ (∀ i, S i ⊆ V i) ∧
      (∀ i, V i ⊆ U i) ∧ univ.PairwiseDisjoint V := by
  have hn : univ.PairwiseDisjoint (fun i ↦ 𝓝ˢ (S i)) :=
    fun i hi j hj hij ↦ disjoint_nhdsSet_nhdsSet (hc i) (hc j) (hd hi hj hij)
  obtain ⟨T,hT,hD⟩ := hn.exists_mem_filter Set.finite_univ
  choose P hop hsp hpt using fun i ↦ mem_nhdsSet_iff_exists.1 (hT i)
  exact ⟨fun i ↦ P i ∩ U i, fun i ↦ (hop i).inter (ho i), fun i ↦ subset_inter (hsp i) (hs i),
    fun _ ↦ inter_subset_right, hD.mono_on fun i _ ↦ inter_subset_left.trans (hpt i)⟩
omit [TopologicalSpace W] in
theorem disjoint_glue {ι : Type} {V : ι → Set W} (hd : univ.PairwiseDisjoint V)
    (p : ι → W → BallV k) : ∃ g : W → BallV k, ∀ i, EqOn g (p i) (V i) := by
  classical
  let g := fun x ↦ if h : ∃ i, x ∈ V i then p h.choose x else 0
  refine ⟨g, fun i x hx ↦ ?_⟩
  have h : ∃ i, x ∈ V i := ⟨i,hx⟩
  have he : h.choose = i := pairwiseDisjoint_iff.1 hd trivial trivial ⟨x,h.choose_spec,hx⟩
  simp only [g,dif_pos h,he]
section
variable [NormalSpace W]
lemma ready_union {ι : Type} [Finite ι] {S : ι → Set W}
    (hc : ∀ i, IsClosed (S i)) (hd : univ.PairwiseDisjoint S)
    (hr : ∀ i, Ready n k h (S i)) : Ready n k h (⋃ i, S i) := by
  choose U ho hs p hp h0 using hr
  obtain ⟨V,hov,hsv,hvu,hD⟩ := disjoint_refinement hc ho hs hd
  obtain ⟨g,hg⟩ := disjoint_glue hD p
  have he : ∀ i, ∀ x ∈ S i, g =ᶠ[𝓝 x] p i :=
    fun i _ hx ↦ Filter.eventually_of_mem ((hov i).mem_nhds (hsv i hx))
      (fun _ hy ↦ hg i hy)
  refine ⟨⋃ i, V i, isOpen_iUnion hov, iUnion_mono hsv, g, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 hx
    exact (((hp i).congr_mono (hg i) (hvu i)).contMDiffAt
      ((hov i).mem_nhds hi)).contMDiffWithinAt
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.1 hx
    rw [(he i x hi).eq_of_nhds, (he i x hi).mfderiv_eq]
    exact h0 i x hi
end
lemma Ready.fibered {S A : Set W} (hr : Ready n k h S) (hc : IsClosed A)
    (he : ∀ y, h y = 0 → (y ∈ S ↔ y ∉ A)) :
    ∃ U, IsOpen U ∧ (∀ y, h y = 0 → (y ∈ U ↔ y ∉ A)) ∧ FiberedPart (d:=n+1) k h U := by
  obtain ⟨V,ho,hv,p,hp,h0⟩ := hr
  refine ⟨V ∩ Aᶜ,ho.inter hc.isOpen_compl, ?_,p, hp.mono inter_subset_left,?_⟩
  · intro y hy
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hv ((he y hy).2 h),h⟩⟩
  · exact fun y hy h0y ↦ h0 y ((he y h0y).2 hy.2)
def rim {X W : Type} {r : ℕ} (e : Fin (r+1) → ℝ × X → W) (z : Fin (r+1) × X) :=
  e z.1 (0,z.2)
def Sheets (n : ℕ) {W : Type} [TopologicalSpace W] [ChartedSpace (E (n+2)) W]
    (h : W → ℝ) (S : Set W) (X : Type) [TopologicalSpace X] [ChartedSpace (E (n+1)) X]
    (a : ℤ) : Prop :=
  (a = 0 ∧ S = ∅) ∨
  (a ≠ 0 ∧ ∃ (r : ℕ) (e : Fin (r+1) → ℝ × X → W),
    Injective (rim e) ∧ range (rim e) = S ∧
    (∀ i, SmoothSlice (n:=n) h (fun x ↦ e i (0,x))) ∧
    (0 < a → ∀ i, PositiveCollar (d:=n+1) h (e i)) ∧
    ∃ (_ : ChartedSpace (E (n+1)) X) (_ : IsManifold 𝓘(ℝ,E (n+1)) ∞ X),
      PositiveAtlas (n+1) X ∧ ∀ i, PositiveCollar (d:=n+1) h (e i))
lemma Sheets.zero {S : Set W} (hs : Sheets n h S X 0) : S = ∅ :=
  hs.elim And.right fun h ↦ (h.1 rfl).elim
lemma Sheets.pos {S : Set W} {a : ℤ} (hs : Sheets n h S X a) (ha : 0 < a) :
    ∃ (r : ℕ) (e : Fin (r+1) → ℝ × X → W), Injective (rim e) ∧ range (rim e) = S ∧
      ∀ i, PositiveCollar (d:=n+1) h (e i) := by
  obtain ⟨-,r,e,hi,he,-,hp,-⟩ := hs.resolve_left fun t ↦ ha.ne' t.1
  exact ⟨r,e,hi,he,hp ha⟩
lemma Sheets.ne_zero {S : Set W} {a : ℤ} (hs : Sheets n h S X a) (ha : a ≠ 0) :
    ∃ (_ : ChartedSpace (E (n+1)) X) (_ : IsManifold 𝓘(ℝ,E (n+1)) ∞ X),
      PositiveAtlas (n+1) X ∧ ∃ (r : ℕ) (e : Fin (r+1) → ℝ × X → W),
      Injective (rim e) ∧ range (rim e) = S ∧ ∀ i, PositiveCollar (d:=n+1) h (e i) := by
  obtain ⟨-,r,e,hi,he,-,-,c,m,hx,hp⟩ := hs.resolve_left fun t ↦ ha t.1
  exact ⟨c,m,hx,r,e,hi,he,hp⟩
variable [T2Space W] [CompactSpace X]
omit [TopologicalSpace X] [TopologicalSpace W] [T2Space W] [CompactSpace X] in
lemma rim_union {r : ℕ} (f : Fin (r+1) → ℝ × X → W) :
    range (rim f) = ⋃ i, range (fun x ↦ f i (0,x)) := by
  ext y
  simp only [mem_range,Prod.exists,rim,mem_iUnion]
lemma Sheets.closed {S : Set W} {a : ℤ} (hs : Sheets n h S X a) : IsClosed S := by
  rcases hs with ⟨-,rfl⟩ | ⟨-,r,f,-,rfl,he,-⟩
  · exact isClosed_empty
  · rw [rim_union]
    exact isClosed_iUnion_of_finite fun i ↦ (isCompact_range (he i).1.continuous).isClosed
lemma Sheets.ready [NormalSpace W] {S : Set W} {a : ℤ} (hs : Sheets n h S X a)
    (hh : ContMDiff 𝓘(ℝ,E (n+2)) 𝓘(ℝ,ℝ) ∞ h)
    (hb : FiberedPart (d:=n) k (fun _ ↦ 0) (univ : Set X)) : Ready n k h S := by
  rcases hs with ⟨-,rfl⟩ | ⟨-,r,f,hi,rfl,he,-⟩
  · exact ⟨∅,isOpen_empty,subset_rfl,0,fun _ hz ↦ hz.elim,fun _ hz ↦ hz.elim⟩
  rw [rim_union]
  refine ready_union (fun i ↦ (isCompact_range (he i).1.continuous).isClosed)
    (pairwiseDisjoint_iff.2 ?_) (fun i ↦ (he i).ready hh hb)
  rintro i _ j _ ⟨_, ⟨x, rfl⟩, ⟨y,hy⟩⟩
  exact congrArg Prod.fst (hi (a₁:=(i,x)) (a₂:=(j,y)) hy.symm)
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
structure ClosedM (n : ℕ) where
  X : Type
  [top : TopologicalSpace X]
  [t2 : T2Space X]
  [cmp : CompactSpace X]
  [cnn : ConnectedSpace X]
  [cht : ChartedSpace (E (n+1)) X]
  [mfd : IsManifold 𝓘(ℝ,E (n+1)) ∞ X]
  pos : PositiveAtlas (n+1) X
  z : ZG n
  im : z ∈ Images n X
instance {n} (M : ClosedM n) : TopologicalSpace M.X := M.top
instance {n} (M : ClosedM n) : T2Space M.X := M.t2
instance {n} (M : ClosedM n) : CompactSpace M.X := M.cmp
instance {n} (M : ClosedM n) : ConnectedSpace M.X := M.cnn
instance {n} (M : ClosedM n) : ChartedSpace (E (n+1)) M.X := M.cht
instance {n} (M : ClosedM n) : IsManifold 𝓘(ℝ,E (n+1)) ∞ M.X := M.mfd
def ClosedM.fibered {n} (M : ClosedM n) (k : ℕ) : Prop :=
  FiberedPart (d:=n) k (fun _ ↦ 0) (univ : Set M.X)
def Bounds {n} {ι : Type} (M : ι → ClosedM n) (a : ι → ℤ) : Prop :=
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
    (_ : ChartedSpace (E (n+2)) W) (_ : IsManifold 𝓘(ℝ,E (n+2)) ∞ W),
    PositiveAtlas (n+2) W ∧ ∃ h : W → ℝ,
    ContMDiff 𝓘(ℝ,E (n+2)) 𝓘(ℝ,ℝ) ∞ h ∧
    (∀ y, h y = 0 → Surjective (mfderiv 𝓘(ℝ,E (n+2)) 𝓘(ℝ,ℝ) h y)) ∧
    ∃ S : ι → Set W, univ.PairwiseDisjoint S ∧
      (∀ i, Sheets n h (S i) (M i).X (a i)) ∧ (∀ y, h y = 0 → ∃ i, y ∈ S i)
def Thom : Prop :=
  ∀ (n : ℕ) (ι : Type) [Fintype ι] (M : ι → ClosedM n) (a : ι → ℤ),
    (∃ w, bd w = ∑ i, a i • (M i).z) → Bounds M a
variable {n k : ℕ}
lemma closed_of_example {v : ZG n} (hv : v ∈ Examples n k) :
    ∃ M : ClosedM n, M.z = v ∧ M.fibered k := by
  obtain ⟨Z,t,s,c,d,a,f,hZ,hb,hv⟩ := hv
  exact ⟨{ X := Z, pos := hZ, z := v, im := hv },rfl,hb⟩
def prefixTwo {ι α : Type*} (x y : α) (s : ι → α) : Option (Option ι) → α
  | none => x
  | some none => y
  | some (some i) => s i
lemma signed_fin {α : Type*} [AddCommGroup α] (v : List (ℤ × α)) :
    signed v = ∑ i : Fin v.length, (v.get i).1 • (v.get i).2 := by
  unfold signed
  have e := List.map_ofFn (f:=v.get) (g:=fun z ↦ z.1 • z.2)
  rw [List.ofFn_get] at e
  rw [e,List.sum_ofFn]
  rfl
theorem bounds_of_relation (t : Thom) (A B : ClosedM n) (h : Relation n k A.z B.z) :
    ∃ (m : ℤ) (_ : 0 < m) (p : ℤ) (b : ℕ) (F : Fin b → ClosedM n) (u : Fin b → ℤ),
      (∀ i, (F i).fibered k) ∧ Bounds (prefixTwo A B F) (prefixTwo m p u) := by
  obtain ⟨m,hm,p,v,hv,w,hw⟩ := h
  choose F hF hf using fun i ↦ closed_of_example (hv _ (List.get_mem v i))
  refine ⟨m,by exact_mod_cast hm,-p,v.length,F,fun i ↦ -(v.get i).1,hf,?_⟩
  apply t
  refine ⟨w,?_⟩
  rw [hw,signed_fin,Fintype.sum_option,Fintype.sum_option]
  simp only [prefixTwo, hF, neg_smul, Finset.sum_neg_distrib, natCast_zsmul]
  abel
theorem lastPieces {ι W : Type} {S : Option (Option ι) → Set W} {h : W → ℝ}
    (hd : univ.PairwiseDisjoint S) (ha : ∀ y, h y = 0 → ∃ i, y ∈ S i) :
    ∀ y, h y = 0 → (y ∈ ⋃ i, S (some (some i)) ↔ y ∉ S none ∪ S (some none)) := by
  intro y hy
  constructor
  · intro h0 h1
    obtain ⟨i,hi⟩ := mem_iUnion.1 h0
    rcases h1 with h2|h2
    · have e := pairwiseDisjoint_iff.1 hd (mem_univ _) (mem_univ _) ⟨y,hi,h2⟩
      cases e
    · have e := pairwiseDisjoint_iff.1 hd (mem_univ _) (mem_univ _) ⟨y,hi,h2⟩
      cases e
  · intro h0
    obtain ⟨_|(_|i),hi⟩ := ha y hy
    · exact (h0 (Or.inl hi)).elim
    · exact (h0 (Or.inr hi)).elim
    · exact mem_iUnion.2 ⟨i,hi⟩
theorem lastReady {ι W : Type} [Finite ι] [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (E (n+2)) W] {h : W → ℝ} {S : Option (Option ι) → Set W}
    (A B : ClosedM n) (F : ι → ClosedM n) (m p : ℤ) (u : ι → ℤ)
    (hf : ∀ i, (F i).fibered k) (hh : ContMDiff 𝓘(ℝ,E (n+2)) 𝓘(ℝ,ℝ) ∞ h)
    (hd : univ.PairwiseDisjoint S)
    (hs : ∀ i, Sheets n h (S i) (prefixTwo A B F i).X (prefixTwo m p u i))
    (ha : ∀ y, h y = 0 → ∃ i, y ∈ S i) :
    ∃ U, IsOpen U ∧ (∀ y, h y = 0 → (y ∈ U ↔ y ∉ S none ∪ S (some none))) ∧
      FiberedPart (d:=n+1) k h U := by
  have hS : ∀ i, Sheets n h (S (some (some i))) (F i).X (u i) :=
    fun i ↦ hs (some (some i))
  have hD : univ.PairwiseDisjoint (fun i ↦ S (some (some i))) := by
    intro i _ j _ hij
    exact hd trivial trivial (by simpa)
  have hR := ready_union (fun i ↦ (hS i).closed) hD (fun i ↦ (hS i).ready hh (hf i))
  exact hR.fibered ((hs none).closed.union (hs (some none)).closed) (lastPieces hd ha)
theorem of_thom (t : Thom) : OMA.R_mo_362233_R1_H2_R1.H2 := by
  intro n k _ d D₀ G₀ I J P X Y tX tY sX sY cX cY dX dY aX aY mX mY hx hy h
  obtain ⟨x,hzx⟩ := image_nonempty hx
  obtain ⟨y,hzy⟩ := image_nonempty hy
  let A : ClosedM n := { X := X, pos := hx, z := x, im := hzx }
  let B : ClosedM n := { X := Y, pos := hy, z := y, im := hzy }
  have hr : Relation n k A.z B.z := (detects_iff_relation hx hy hzx hzy).1 h
  obtain ⟨m,hm,p,b,F,u,hf,W,tW,sW,cW,aW,mW,hW,g,hg,hg0,S,hd,hs,ha⟩ :=
    bounds_of_relation t A B hr
  have hA : Sheets n g (S none) X m := hs none
  have hB : Sheets n g (S (some none)) Y p := hs (some none)
  obtain ⟨r,e,hi,he,hc⟩ := hA.pos hm
  obtain ⟨U,hU,hu,hb⟩ := lastReady A B F m p u hf hg hd hs ha
  by_cases hp : p = 0
  · left
    subst p
    refine ⟨W,tW,sW,cW,aW,mW,hW,g,hg,hg0,r,e,hc,hi,U,hU,?_,hb⟩
    intro z hz
    rw [hu z hz,hB.zero,union_empty,← he]
    simp only [mem_range,Prod.exists,rim]
  · right
    obtain ⟨aY',mY',hpY,s,f,hj,he',hc'⟩ := hB.ne_zero hp
    have hAB : Disjoint (S none) (S (some none)) := hd trivial trivial (by simp)
    rw [← he,← he'] at hAB
    have hin : Injective (Sum.elim (rim e) (rim f)) := hi.sumElim hj
      fun i j h ↦ disjoint_left.1 hAB (mem_range_self i) ⟨j,h.symm⟩
    refine ⟨aY',mY',hpY,W,tW,sW,cW,aW,mW,hW,g,hg,hg0,r,s,e,f,hc,hc',hin,U,hU,?_,hb⟩
    intro z hz
    change z ∈ U ↔ z ∉ range (Sum.elim (rim e) (rim f))
    rw [Sum.elim_range,he,he',hu z hz]
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set PowerSeries
open scoped Manifold ContDiff
abbrev R := MvPolynomial ℕ ℚ
abbrev Four (a : ℕ) := 4*a+3
abbrev Man (a : ℕ) := ClosedM (Four a)
abbrev Values := ∀ a : ℕ, Man a → R
def ser : R⟦X⟧ := PowerSeries.mk fun j ↦ Nat.casesOn j 1 MvPolynomial.X
def qser := Nat.rec (motive := fun _ ↦ R⟦X⟧) ser fun n u ↦
  ser * PowerSeries.mk fun j ↦ (2*(j : R) - ↑(n+1)) * coeff j u
def Homog (φ : Values) : Prop :=
  ∀ a (M : Man a), MvPolynomial.IsWeightedHomogeneous (fun i : ℕ ↦ i+1) (φ a M) (a+1)
def Complete (φ : Values) : Prop :=
  ∀ a (u : Man a →₀ ℚ), Finsupp.linearCombination ℚ (φ a) u = 0 →
    ∃ w, bd w = Finsupp.linearCombination ℚ (fun M : Man a ↦ M.z) u
def SphereClasses (φ : Values) (k : ℕ) : Set R :=
  {p | ∃ a, ∃ M : Man a, M.fibered k ∧ φ a M = p}
def Planes (φ : Values) : Prop :=
  ∀ a, ∃ M : Man a, ¬ SignatureZero M.X a ∧ ∃ u : ℚ, u ≠ 0 ∧
    φ a M = u • (MvPolynomial.X 0 ^ (a+1))
def Products (φ : Values) : Prop :=
  ∃ B : R⟦X⟧, ser * B = 1 ∧ ∀ k, 0 < k → ∀ i p, p ∈ SphereClasses φ k →
    p * coeff i B ∈ SphereClasses φ k
def Bundles (φ : Values) : Prop :=
  ∀ k, 0 < k → ∀ n j, k ≤ n → n+1 < j →
    ∃ u : ℚ, u ≠ 0 ∧ u • coeff j (qser n) ∈ SphereClasses φ k
variable {φ : Values} {a k : ℕ}
lemma factor_ev {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (e : V →ₗ[ℚ] ℝ) (he : LinearMap.ker f ≤ LinearMap.ker e) :
    ∃ l : W →ₗ[ℚ] ℝ, ∀ x, l (f x) = e x := by
  let l := (f.ker.liftQ e he).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g,hg⟩ := l.exists_extend
  refine ⟨g, fun x ↦ ?_⟩
  have heq := LinearMap.congr_fun hg (f.quotKerEquivRange (Submodule.Quotient.mk x))
  simpa only [l, LinearMap.comp_apply, Submodule.subtype_apply,
    LinearMap.quotKerEquivRange_apply_mk, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Submodule.liftQ_apply] using heq
lemma Complete.extend (h : Complete φ) (c : Cochain (G (Four a+1)) (Four a+1))
    (hc : Cocycle c) : ∃ l : R →ₗ[ℚ] ℝ, ∀ M, l (φ a M) = ev c M.z := by
  let f := Finsupp.linearCombination ℚ (φ a)
  let g := Finsupp.linearCombination ℚ (fun M : Man a ↦ M.z)
  have hker : LinearMap.ker f ≤ LinearMap.ker ((ev c).comp g) := by
    intro x hx
    change ev c (g x) = 0
    obtain ⟨w,hw⟩ := h a x hx
    rw [← show bd w = g x from hw]
    exact (cocycle_iff c).1 hc w
  obtain ⟨l,hl⟩ := factor_ev _ _ hker
  exact ⟨l,fun M ↦ by simpa [f, g] using hl (Finsupp.single M 1)⟩
def proj (a : ℕ) : R →ₗ[ℚ] R :=
  MvPolynomial.weightedHomogeneousComponent (fun i : ℕ ↦ i+1) (a+1)
lemma Complete.functional (h : Complete φ) (hh : Homog φ)
    (c : Cochain (G (Four a+1)) (Four a+1)) :
    ∃ l : R →ₗ[ℚ] ℝ, Cocycle c →
      (∀ M, l (φ a M) = ev c M.z) ∧
      ∀ k, Tests k c → SphereClasses φ k ⊆ LinearMap.ker l := by
  by_cases hc : Cocycle c
  · obtain ⟨l,hl⟩ := h.extend c hc
    refine ⟨l.comp (proj a), fun _ ↦ ⟨fun M ↦ ?_, ?_⟩⟩
    · rw [LinearMap.comp_apply, proj, (hh _ M).weightedHomogeneousComponent_same, hl]
    rintro k hk _ ⟨b,M,hb,rfl⟩
    change l (proj a (φ b M)) = 0
    by_cases e : a = b
    · subst b
      rw [proj, (hh _ M).weightedHomogeneousComponent_same, hl]
      exact (hk M.X M.pos hb).zero M.im
    rw [proj, (hh _ M).weightedHomogeneousComponent_ne _ (by omega),map_zero]
  exact ⟨0,fun h ↦ (hc h).elim⟩
lemma ser_zero : coeff 0 ser = 1 := by simp [ser]
lemma ser_succ (n : ℕ) : coeff (n+1) ser = MvPolynomial.X n := by simp [ser]
lemma first_of_inverse {B : R⟦X⟧} (hB : ser * B = 1) : coeff 0 B = 1 := by
  have h := congrArg constantCoeff hB
  rw [map_mul, ← coeff_zero_eq_constantCoeff_apply, ser_zero, one_mul, map_one] at h
  rwa [coeff_zero_eq_constantCoeff_apply]
lemma recursion_of_inverse {B : R⟦X⟧} (hB : ser * B = 1) (n : ℕ) :
    MvPolynomial.X n =
      -(coeff (n+1) B + ∑ i ∈ Finset.range n, MvPolynomial.X i * coeff (n-i) B) := by
  have h := congrArg (coeff (n+1)) hB
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, ser_zero, one_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ coeff (i+1) ser * coeff j B),
    Finset.sum_range_succ, Nat.sub_self, first_of_inverse hB, mul_one,
    coeff_one, if_neg (by omega)] at h
  simp only [ser_succ] at h
  linear_combination h
lemma closed_variables {B : R⟦X⟧} (hB : ser * B = 1) (T : Submodule ℚ R)
    (ht : ∀ i x, x ∈ T → x * coeff i B ∈ T) (n : ℕ) (x : R) (hx : x ∈ T) :
    x * MvPolynomial.X n ∈ T := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [recursion_of_inverse hB n, mul_neg, mul_add, Finset.mul_sum]
    refine T.neg_mem (T.add_mem (ht _ x hx) (T.sum_mem fun i hi ↦ ?_))
    rw [← mul_assoc]
    exact ht _ _ (ih i (Finset.mem_range.1 hi))
lemma closed_products {B : R⟦X⟧} (hB : ser * B = 1) (T : Submodule ℚ R)
    (ht : ∀ i x, x ∈ T → x * coeff i B ∈ T) (r x : R) (hx : x ∈ T) : r * x ∈ T := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.smul_eq_C_mul]
    exact T.smul_mem _ hx
  | add p q hp hq =>
    rw [add_mul]
    exact T.add_mem hp hq
  | mul_X p n hp =>
    rw [mul_right_comm]
    exact closed_variables hB T ht _ _ hp
def sp (φ : Values) (k : ℕ) := Submodule.span ℚ (SphereClasses φ k)
lemma Products.ideal (h : Products φ) (hk : 0 < k) (r x : R)
    (hx : x ∈ sp φ k) : r * x ∈ sp φ k := by
  obtain ⟨B,hB,hc⟩ := h
  refine closed_products hB (sp φ k) ?_ r x hx
  intro i p hp
  induction hp using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (hc k hk i x hx)
  | zero => simpa using (sp φ k).zero_mem
  | add x y _ _ hx hy => rw [add_mul]; exact (sp φ k).add_mem hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact (sp φ k).smul_mem a hx
lemma Bundles.inc (h : Bundles φ) (hp : Products φ) (hk : 0 < k) :
    (Ideal.span {x | ∃ n j, k ≤ n ∧ n+1 < j ∧ x = coeff j (qser n)} : Set R) ⊆ sp φ k := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n,j,hn,hj,rfl⟩ := hx
    obtain ⟨u,hu,hm⟩ := h k hk n j hn hj
    have hh : u • coeff j (qser n) ∈ sp φ k := Submodule.subset_span hm
    simpa [smul_smul,hu] using (sp φ k).smul_mem u⁻¹ hh
  | zero => exact (sp φ k).zero_mem
  | add x y _ _ hx hy => exact (sp φ k).add_mem hx hy
  | smul r x _ hx => exact hp.ideal hk r x hx
theorem of_values (hh : Homog φ) (hc : Complete φ) (hy : Planes φ)
    (hp : Products φ) (hb : Bundles φ) : OMA.R_mo_362233_R1_H2_R1.H3 := by
  intro a
  obtain ⟨M,hM,u,hu,he⟩ := hy a
  choose L hL using hc.functional (a:=a) hh
  refine ⟨M.X,M.top,M.t2,M.cmp,M.cnn,M.cht,M.mfd,M.pos,hM,L,?_,?_,?_⟩
  · intro c hcc hcy
    have hl := (hL c hcc).1 M
    rw [he, map_smul, Test.zero hcy M.im] at hl
    exact (smul_eq_zero.1 hl).resolve_left hu
  · intro Z t s cp cn ct mf hZ
    obtain ⟨z,hz⟩ := image_nonempty hZ
    let N : Man a := { X := Z, pos := hZ, z := z, im := hz }
    refine ⟨φ a N, hh a N, fun c hcc ↦ ?_⟩
    rw [(hL c hcc).1]
    exact test_single hZ hz hcc
  · intro k hk c hcc htest x hx
    exact Submodule.span_le.mpr ((hL c hcc).2 k htest) (hb.inc hp hk hx)
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
open MvPolynomial
def posL (l : List ℕ) := ∀ k ∈ l, 0 < k
def keyL : List ℕ → ℕ →₀ ℕ
  | [] => 0
  | k::l => keyL l + Finsupp.single (k-1) 1
abbrev wt := fun i : ℕ ↦ i+1
abbrev Wh (p : R) (m : ℕ) := IsWeightedHomogeneous wt p m
def factM (u : ℕ →₀ ℕ) : ℚ := u.prod fun _ n ↦ (n.factorial : ℚ)
def md (l : List ℕ) : R →ₗ[ℚ] ℚ :=
  factM (keyL l) • lcoeff ℚ (keyL l)
lemma md_eq (l : List ℕ) (p : R) : md l p = factM (keyL l) * coeff (keyL l) p := rfl
lemma md_nil (p : R) : md [] p = constantCoeff p := by
  simp [md_eq,keyL,factM,constantCoeff_eq]
lemma factM_ne (u) : factM u ≠ 0 :=
  Finsupp.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
lemma factM_single (u : ℕ →₀ ℕ) (i : ℕ) :
    factM (u + Finsupp.single i 1) = factM u * ((u i : ℚ)+1) := by
  let s := insert i u.support
  have h : (u + Finsupp.single i 1).support ⊆ s := by
    apply Finsupp.support_add.trans
    exact Finset.union_subset (Finset.subset_insert _ _)
      (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
  have hh : u.support ⊆ s := Finset.subset_insert _ _
  unfold factM
  rw [Finsupp.prod_of_support_subset _ h _ (by simp),
    Finsupp.prod_of_support_subset _ hh _ (by simp)]
  rw [← Finset.prod_ite_eq_of_mem (s:=s) (a:=i) (b:=fun j ↦ (u j : ℚ)+1)
    (Finset.mem_insert_self i u.support),← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases he : i = j
  · subst i; simp [Nat.factorial_succ,mul_comm]
  simp [he]
lemma md_cons (k : ℕ) (l : List ℕ) (p : R) :
    md (k::l) p = md l (pderiv (k-1) p) := by
  rw [md_eq,keyL,md_eq,coeff_pderiv,factM_single]
  ring
variable {l : List ℕ} {m n : ℕ} {p q : R}
lemma posL.wt_key (h : posL l) : Finsupp.weight wt (keyL l) = l.sum := by
  induction l with
  | nil => simp [keyL]
  | cons k l ih =>
    rw [keyL,map_add,Finsupp.weight_single,one_smul,
      ih (fun _ hi ↦ h _ (List.mem_cons_of_mem _ hi)),List.sum_cons]
    exact (congrArg _ (Nat.sub_add_cancel (h k (by simp)))).trans (add_comm _ _)
lemma md_off (hp : Wh p m) (hl : posL l) (he : l.sum ≠ m) :
    md l p = 0 := by
  rw [md_eq,hp.coeff_eq_zero (keyL l) (by rwa [hl.wt_key]),mul_zero]
lemma fin_keys (m : ℕ) : {x | ∃ l, posL l ∧ l.sum = m ∧ keyL l = x}.Finite := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    refine ((Set.finite_singleton 0).union
      ((Finset.range m).finite_toSet.biUnion (fun j hj ↦
        (ih j (Finset.mem_range.mp hj)).image (fun u ↦ u + Finsupp.single (m-j-1) 1)))).subset ?_
    rintro _ ⟨_|⟨k,l⟩,hp,hs,rfl⟩
    · exact .inl rfl
    have hk := hp k (by simp)
    rw [List.sum_cons] at hs
    refine .inr (mem_biUnion (show l.sum ∈ Finset.range m from Finset.mem_range.mpr (by omega))
      ⟨keyL l, ⟨l,fun i hi ↦ hp i (List.mem_cons_of_mem _ hi),rfl,rfl⟩,?_⟩)
    rw [keyL,show m-l.sum=k by omega]
variable {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    {x y : ℕ → A} {t s : A}
def prodL (x : ℕ → A) (l : List ℕ) := (l.map x).prod
lemma prodL_key (x : ℕ → A) (hl : posL l) :
    prodL x l = (keyL l).prod (fun i a ↦ x (i+1) ^ a) := by
  unfold prodL
  induction l with
  | nil => simp [keyL]
  | cons k l ih =>
    rw [keyL,Finsupp.prod_add_index' (fun a ↦ pow_zero _) (fun a ↦ pow_add _),
      Finsupp.prod_single_index (h:=fun i n ↦ x (i+1) ^ n) (pow_zero _),pow_one,Nat.sub_add_cancel (hl k (by simp)),
      List.map_cons,List.prod_cons,ih (fun i hi ↦ hl i (List.mem_cons_of_mem _ hi)),mul_comm]
lemma md_exists (h : ∀ l, posL l → l.sum = m → ∃ r : ℚ, prodL x l = r • t) :
    ∃ p : R, Wh p m ∧ ∀ l, posL l → l.sum = m → prodL x l = md l p • t := by
  classical
  let S := (fin_keys m).toFinset
  have h1 (a) (ha : a ∈ S) :
      ∃ r : ℚ, a.prod (fun i n ↦ x (i+1) ^ n) = r • t := by
    obtain ⟨l,hl,he,rfl⟩ := (fin_keys m).mem_toFinset.mp ha
    rw [← prodL_key x hl]
    exact h _ hl he
  choose! r hr using h1
  refine ⟨∑ a ∈ S, monomial a (r a / factM a),IsWeightedHomogeneous.sum _ _ _ ?_,?_⟩
  · intro a ha
    obtain ⟨l,hl,he,rfl⟩ := (fin_keys m).mem_toFinset.mp ha
    exact isWeightedHomogeneous_monomial _ _ _ (hl.wt_key.trans he)
  intro l hl he
  have hm : keyL l ∈ S := (fin_keys m).mem_toFinset.mpr ⟨l,hl,he,rfl⟩
  rw [prodL_key x hl,hr _ hm,md_eq,coeff_sum]
  simp only [coeff_monomial,Finset.sum_ite_eq',if_pos hm,mul_div_cancel₀ _ (factM_ne _)]
def Mom (x : ℕ → A) (m : ℕ) (p : R) (t : A) : Prop :=
  Wh p m ∧ ∀ l, posL l → m ≤ l.sum → prodL x l = md l p • t
lemma Mom.map (h : Mom x m p t) (f : A →ₐ[ℚ] B) :
    Mom (f ∘ x) m p (f t) := by
  refine ⟨h.1,fun l hl he ↦ ?_⟩
  rw [← map_smul,← h.2 l hl he,prodL,prodL,map_list_prod,List.map_map]
lemma prodL_cons (x : ℕ → A) (k : ℕ) (l : List ℕ) :
    prodL x (k::l) = x k * prodL x l := by simp [prodL]
lemma Moment_aux (h : Mom x m p t) (g : Mom y n q s) (a b : List ℕ)
    (ha : posL a) (hb : posL b) (l : List ℕ) (hl : posL l) (he : m+n ≤ a.sum+b.sum+l.sum)
    {u v : R} (hu : ∀ z, md z u = md (a++z) p) (hv : ∀ z, md z v = md (b++z) q) :
    prodL x a * prodL y b * prodL (x+y) l = md l (u*v) • (t*s) := by
  induction l generalizing a b u v with
  | nil =>
    have eq : md [] (u*v) = md a p * md b q := by
      rw [md_nil,map_mul,← md_nil,← md_nil,hu,hv,List.append_nil,List.append_nil]
    rw [eq,show prodL (x+y) [] = 1 by simp [prodL],mul_one]
    rw [mul_smul,← mul_smul_comm,← smul_mul_assoc]
    rw [List.sum_nil] at he
    rcases lt_or_ge a.sum m with h1|h1
    · rw [g.2 b hb (by omega),md_off g.1 hb (by omega),zero_smul,mul_zero,mul_zero]
    rcases lt_or_ge b.sum n with h2|h2
    · rw [h.2 a ha h1,md_off h.1 ha (by omega),zero_smul,zero_mul,zero_mul]
    rw [h.2 a ha h1,g.2 b hb h2]
  | cons k l ih =>
    have hk := hl k (by simp)
    have hl' : posL l := fun _ hi ↦ hl _ (List.mem_cons_of_mem _ hi)
    have hs (a : List ℕ) (ha : posL a) : posL (a++[k]) := by
      intro i hi
      rcases List.mem_append.mp hi with h|h
      · exact ha i h
      simpa [List.mem_singleton.mp h] using hk
    rw [List.sum_cons] at he
    have h1 := ih (a++[k]) b (hs _ ha) hb hl' (by simp; omega)
      (u:=pderiv (k-1) u) (v:=v) (fun z ↦ by rw [← md_cons,hu,List.append_assoc]; rfl) hv
    have h2 := ih a (b++[k]) ha (hs _ hb) hl' (by simp; omega)
      (u:=u) (v:=pderiv (k-1) v) hu (fun z ↦ by rw [← md_cons,hv,List.append_assoc]; rfl)
    rw [md_cons,Derivation.leibniz,map_add,smul_eq_mul,smul_eq_mul,add_smul,
      mul_comm v,← h1,← h2,prodL_cons,Pi.add_apply]
    simp only [prodL,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
    ring
lemma Mom.add (h : Mom x m p t) (g : Mom y n q s) : Mom (x+y) (m+n) (p*q) (t*s) := by
  refine ⟨h.1.mul g.1, fun l hl he ↦ ?_⟩
  simpa [prodL] using Moment_aux h g [] [] (by simp [posL]) (by simp [posL]) l hl (by simpa)
    (u:=p) (v:=q) (fun _ ↦ rfl) (fun _ ↦ rfl)
lemma Mom.congr {x y : ℕ → A} (h : Mom x m p t) (he : ∀ k, 0 < k → x k = y k) :
    Mom y m p t := by
  refine ⟨h.1, fun l hl hs ↦ ?_⟩
  rw [← h.2 l hl hs,prodL,prodL]
  exact congrArg List.prod (List.map_congr_left fun i hi ↦ (he i (hl i hi)).symm)
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
open PowerSeries
def LogS : R⟦X⟧ := PowerSeries.mk fun n ↦ Nat.casesOn n 0 MvPolynomial.X
def Qexp : R⟦X⟧ := subst LogS (exp R)
lemma log_zero : constantCoeff LogS = 0 := by simp [LogS]
lemma log_sub : HasSubst LogS := HasSubst.of_constantCoeff_zero' log_zero
lemma Qexp_diff : derivative R Qexp = Qexp * derivative R LogS := by
  rw [Qexp,derivative_subst log_sub,derivative_exp]
lemma sub_range {a : R⟦X⟧} (h : constantCoeff a = 0) (f : R⟦X⟧) (n m : ℕ) (hn : n < m) :
    coeff n (subst a f) = ∑ i ∈ Finset.range m, coeff i f * coeff n (a^i) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' h)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra he
  have hle : m ≤ i := le_of_not_gt (mt Finset.mem_range.mpr he)
  have hi' := (order_le n (right_ne_zero_of_mul (show coeff i f * coeff n (a^i) ≠ 0 from hi)))
  have h1 : (i : ℕ∞) ≤ n := (le_order_pow_of_constantCoeff_eq_zero i h).trans hi'
  exact (not_lt_of_ge (ENat.coe_le_coe.mp h1)) (hn.trans_le hle)
lemma Qexp_zero : constantCoeff Qexp = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,Qexp,sub_range log_zero _ 0 1 (by decide)]
  simp [coeff_exp]
def WeightS (a : R⟦X⟧) := ∀ n, Wh (coeff n a) n
lemma WeightS.mul {a b} (ha : WeightS a) (hb : WeightS b) : WeightS (a*b) := by
  intro n
  rw [coeff_mul]
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro ij hij
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij]
  exact (ha _).mul (hb _)
lemma WeightS.pow {a} (ha : WeightS a) (r : ℕ) : WeightS (a^r) := by
  induction r with
  | zero =>
    intro n
    rw [pow_zero,coeff_one]
    split
    · subst n; exact MvPolynomial.isWeightedHomogeneous_one _ _
    exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  | succ r ih => rw [pow_succ]; exact ih.mul ha
lemma LogS_wh : WeightS LogS := by
  rintro (_|i) <;> rw [LogS,coeff_mk]
  · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
  exact MvPolynomial.isWeightedHomogeneous_X _ wt i
lemma Qexp_wh : WeightS Qexp := by
  intro n
  rw [Qexp,sub_range log_zero _ n (n+1) (by omega)]
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro i _
  rw [coeff_exp]
  simpa only [zero_add] using (show Wh (algebraMap ℚ R (1 / (i.factorial : ℚ))) 0 from
    MvPolynomial.isWeightedHomogeneous_C _ _).mul (LogS_wh.pow i n)
def varD (i : ℕ) : Derivation ℚ R⟦X⟧ R⟦X⟧ where
  toFun f := PowerSeries.mk fun n ↦ MvPolynomial.pderiv i (coeff n f)
  map_add' a b := by ext n : 1; simp
  map_smul' a b := by ext n : 1; simp
  map_one_eq_zero' := by ext n : 1; simp [coeff_one]; split <;> simp
  leibniz' a b := by
    rw [smul_eq_mul,smul_eq_mul,mul_comm b]
    ext n : 1
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    simp only [coeff_mk,coeff_mul,map_sum,Derivation.leibniz,smul_eq_mul,map_add,
      Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intros; ring
lemma varD_coeff (i n : ℕ) (f : R⟦X⟧) :
    coeff n (varD i f) = MvPolynomial.pderiv i (coeff n f) := coeff_mk n (fun j ↦ MvPolynomial.pderiv i (coeff j f))
lemma varD_log (i : ℕ) : varD i LogS = X^(i+1) := by
  ext n : 1
  rw [varD_coeff,LogS,coeff_mk,coeff_X_pow]
  cases n with
  | zero => simp
  | succ n =>
    by_cases h : n = i
    · subst n; simp
    simp [h,MvPolynomial.pderiv_X_of_ne h]
lemma varD_pow (i n r : ℕ) :
    MvPolynomial.pderiv i (coeff n (LogS ^ (r+1))) =
      (r+1) • coeff n (LogS ^ r * X ^ (i+1)) := by
  rw [← varD_coeff,Derivation.leibniz_pow,varD_log,Nat.add_sub_cancel,
    smul_eq_mul,map_nsmul]
lemma varD_Q (i : ℕ) : varD i Qexp = Qexp * X^(i+1) := by
  ext n : 1
  rw [varD_coeff,Qexp,sub_range log_zero _ n (n+1) (by omega),coeff_mul_X_pow',
    Finset.sum_range_succ',map_add,map_sum]
  simp only [pow_zero,coeff_exp,coeff_one,← Algebra.smul_def,Derivation.map_smul_of_tower,
    show MvPolynomial.pderiv i (if n = 0 then (1 : R) else 0) = 0 by split <;> simp,
    smul_zero,add_zero]
  split_ifs with h
  · rw [sub_range log_zero _ (n-(i+1)) n (by omega)]
    apply Finset.sum_congr rfl
    intro r _
    rw [varD_pow,coeff_mul_X_pow',if_pos h,← Nat.cast_smul_eq_nsmul ℚ,
      smul_smul,coeff_exp,← Algebra.smul_def,Nat.factorial_succ]
    push_cast
    congr 1
    have hn : (r : ℚ)+1 ≠ 0 := by positivity
    field_simp
  apply Finset.sum_eq_zero
  intro r _
  rw [varD_pow,coeff_mul_X_pow',if_neg h,smul_zero,smul_zero]
lemma varD_Qpow (i r : ℕ) :
    varD i (Qexp^r) = r • (Qexp^r * X^(i+1)) := by
  rw [Derivation.leibniz_pow,varD_Q,smul_eq_mul]
  cases r with
  | zero => simp
  | succ r => rw [Nat.add_sub_cancel,← mul_assoc,pow_succ Qexp]
lemma md_Qpow (r : ℕ) (l : List ℕ) (h : posL l) (n : ℕ) :
    md l (coeff n (Qexp^r)) = if l.sum = n then (r : ℚ)^l.length else 0 := by
  by_cases he : l.sum = n
  · rw [if_pos he]
    subst n
    induction l with
    | nil =>
      rw [md_nil,List.sum_nil,coeff_zero_eq_constantCoeff_apply,map_pow,Qexp_zero]
      simp
    | cons k l ih =>
      have hk := h k (by simp)
      rw [md_cons,← varD_coeff,varD_Qpow,map_nsmul,map_nsmul,Nat.sub_add_cancel hk,
        List.sum_cons,coeff_mul_X_pow',if_pos (by omega),Nat.add_sub_cancel_left,
        ih (fun j hj ↦ h j (List.mem_cons_of_mem k hj)),List.length_cons,pow_succ',nsmul_eq_mul]
  rw [if_neg he]
  exact md_off (Qexp_wh.pow r n) h he
abbrev cpVal (i : ℕ) := coeff i (Qexp^(2*i+1))
lemma cp_mom {A : Type} [CommRing A] [Algebra ℚ A] {x : A} {i : ℕ}
    (hx : x ^ (2*i+1) = 0) :
    Mom (fun k ↦ (2*i+1 : ℕ) • x^(2*k)) i (cpVal i) (x^(2*i)) := by
  refine ⟨Qexp_wh.pow _ _,fun l hl hs ↦ ?_⟩
  have eq (a : List ℕ) : prodL (fun k ↦ (2*i+1 : ℕ) • x^(2*k)) a =
      ((↑(2*i+1 : ℕ) : ℚ)^a.length) • x^(2*a.sum) := by
    induction a with
    | nil => simp [prodL]
    | cons k a ih =>
      rw [prodL_cons,ih,List.sum_cons,List.length_cons,pow_succ',mul_add,pow_add,mul_smul,
        ← mul_smul_comm,← smul_mul_assoc,Nat.cast_smul_eq_nsmul]
  rw [eq,cpVal,md_Qpow _ _ hl]
  split_ifs with he
  · rw [he]
  rw [pow_eq_zero_of_le (by omega : 2*i+1 ≤ 2*l.sum) hx,smul_zero,zero_smul]
end MO362233Gauss
end
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8824649b30c0d17088b5efd16199a0f5dfe11be3/proofs/oeis-a261440.lean#L128-L146 (via LTS Wiki)
section
open Finset PowerSeries
namespace MO362233Gauss
section
variable {R : Type*} [CommRing R]
theorem coeff_subst_X_mul (f u : PowerSeries R) (n : ℕ) :
    coeff n (f.subst (X*u)) =
      ∑ k ∈ range (n+1), coeff k f * coeff (n-k) (u^k) := by
  have hsubst : HasSubst (X*u) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [coeff_subst' hsubst]
  classical
  rw [finsum_eq_sum_of_support_subset (s := range (n+1))]
  · apply sum_congr rfl
    intro k hk
    have hkn : k  ≤  n := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [mul_pow, coeff_X_pow_mul', if_pos hkn, smul_eq_mul]
  · intro k hk
    by_contra hm
    have hkn : ¬ k  ≤  n := by simpa [mem_range, Nat.lt_succ_iff] using hm
    apply hk
    change coeff k f • coeff n ((X*u)^k) = 0
    rw [mul_pow, coeff_X_pow_mul', if_neg hkn, smul_zero]
theorem coeff_mul_subst_X_mul (P f u : PowerSeries R) (n : ℕ) :
    coeff n (P * f.subst (X*u)) =
      ∑ k ∈ range (n+1), coeff k f * coeff (n-k) (P*u^k) := by
  let G : PowerSeries R := ∑ k ∈ range (n+1), C (coeff k f) * (X*u)^k
  have hG (m : ℕ) (hm : m  ≤  n) : coeff m (f.subst (X*u)) = coeff m G := by
    rw [coeff_subst_X_mul, show G = _ from rfl, map_sum]
    rw [← sum_subset (range_mono (Nat.succ_le_succ hm))]
    · apply sum_congr rfl
      intro k hk
      have hkm : k  ≤  m := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [coeff_C_mul, mul_pow, coeff_X_pow_mul', if_pos hkm]
    · intro k hk hkm
      have hkn : ¬ k  ≤  m := by simpa [mem_range, Nat.lt_succ_iff] using hkm
      rw [coeff_C_mul, mul_pow, coeff_X_pow_mul', if_neg hkn, mul_zero]
  have he : coeff n (P * f.subst (X*u)) = coeff n (P*G) := by
    rw [coeff_mul, coeff_mul]
    apply sum_congr rfl
    intro ij hij
    rw [hG ij.2 ((Nat.le_add_left _ _).trans_eq (Finset.HasAntidiagonal.mem_antidiagonal.mp hij))]
  rw [he, show G = _ from rfl, mul_sum, map_sum]
  apply sum_congr rfl
  intro k hk
  have hkn : k  ≤  n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hterm : P * (C (coeff k f) * (X*u)^k) =
      C (coeff k f) * (X^k * (P*u^k)) := by rw [mul_pow]; ring
  rw [hterm, coeff_C_mul, coeff_X_pow_mul', if_pos hkn]
end
section
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
omit [IsDomain R] [CharZero R] in
private theorem pow_inv_product (f u : PowerSeries R) (hf : f*u = 1)
    {k j : ℕ} (hj : j ≤ k) :
    f^k*u^j = f^(k-j) := by
  calc
    _ = f^(k-j)*(f^j*u^j) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    _ = _ := by rw [← mul_pow, hf, one_pow, mul_one]
private theorem change_of_variable_term (f u : PowerSeries R) (hf : f*u = 1)
    (a : ℕ) :
    coeff a (f^(a+1)*(PowerSeries.derivative R) (X*u)) = if a=0 then 1 else 0 := by
  have hh : f * PowerSeries.derivative R (X*u) =
      1 - X * u * PowerSeries.derivative R f := by
    have he := congrArg (PowerSeries.derivative R) (show f * (X*u) = X by
      rw [mul_left_comm,hf,mul_one])
    rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul] at he
    exact eq_sub_of_add_eq he
  cases a with
  | zero =>
    simp only [zero_add, pow_one, if_true]
    rw [hh, mul_assoc, map_sub, coeff_zero_X_mul, sub_zero, coeff_zero_eq_constantCoeff, map_one]
  | succ a =>
    have he : f^(a+1+1)*(PowerSeries.derivative R) (X*u) =
        f^(a+1)-X*(f^a*(PowerSeries.derivative R) f) := by
      rw [pow_succ, mul_assoc, hh, mul_sub, mul_one]
      apply congrArg (fun z : PowerSeries R ↦ f^(a+1) - z)
      rw [pow_succ]
      calc
        _ = X*(f^a*((f*u)*(PowerSeries.derivative R) f)) := by ring
        _ = _ := by rw [hf,one_mul]
    have hd := PowerSeries.coeff_derivative (f^(a+1)) a
    rw [PowerSeries.derivative_pow, Nat.add_sub_cancel] at hd
    have hn : ((a+1 : ℕ) : PowerSeries R) = C (a+1 : R) := by
      simp
    rw [hn, mul_assoc, coeff_C_mul] at hd
    have heq : coeff (a+1) (f^(a+1)) = coeff a (f^a*(PowerSeries.derivative R) f) := by
      have hne : (a:R)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
      exact (mul_left_cancel₀ hne (by simpa only [mul_comm] using hd)).symm
    rw [he, map_sub, coeff_succ_X_mul, heq, sub_self, if_neg (Nat.succ_ne_zero a)]
theorem coefficient_change (f u g : PowerSeries R) (hf : f*u = 1) (n : ℕ) :
    coeff n (f^(n+1) * (PowerSeries.derivative R) (X*u) * g.subst (X*u)) = coeff n g := by
  classical
  rw [coeff_mul_subst_X_mul]
  rw [sum_eq_single n]
  · have he : f^(n+1)*(PowerSeries.derivative R) (X*u)*(u)^n = f^(0+1)*(PowerSeries.derivative R) (X*u) := by
      calc
        _ = (f^(n+1)*(u)^n)*(PowerSeries.derivative R) (X*u) := by ring
        _ = _ := by rw [pow_inv_product f u hf (by omega), show n+1-n=0+1 by omega]
    rw [he, Nat.sub_self, change_of_variable_term f u hf, if_pos rfl, mul_one]
  · intro j hj hne
    have hle : j ≤ n := by have := mem_range.mp hj; omega
    have hn : n-j≠0 := by omega
    have he : f^(n+1)*(PowerSeries.derivative R) (X*u)*(u)^j = f^(n-j+1)*(PowerSeries.derivative R) (X*u) := by
      calc
        _ = (f^(n+1)*(u)^j)*(PowerSeries.derivative R) (X*u) := by ring
        _ = _ := by rw [pow_inv_product f u hf (by omega), show n+1-j=n-j+1 by omega]
    rw [he, change_of_variable_term f u hf, if_neg hn, mul_zero]
  · simp
end
section
variable {R : Type*} [CommRing R] [Algebra ℚ R] [IsDomain R]
omit [IsDomain R] in
lemma primitive (F : PowerSeries R) (hF : constantCoeff F = 1) :
    ∃ G : PowerSeries R, constantCoeff G = 0 ∧ coeff 1 G = 1 ∧ PowerSeries.derivative R G = F := by
  let U := PowerSeries.mk (fun n ↦
    coeff n F * algebraMap ℚ R (↑(n+1 : ℕ) : ℚ)⁻¹)
  refine ⟨X * U, by simp, ?_, ?_⟩
  · simpa [U, coeff_zero_eq_constantCoeff, hF] using coeff_succ_X_mul 0 U
  ext n
  rw [coeff_derivative, coeff_succ_X_mul]
  dsimp [U]
  rw [coeff_mk, mul_assoc]
  have hne : ((n+1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [show (n:R) + 1 = algebraMap ℚ R (↑(n+1 : ℕ) : ℚ) by simp,
    ← map_mul, inv_mul_cancel₀ hne, map_one, mul_one]
lemma solution_ode {S : PowerSeries R} (hS : constantCoeff S = 1) :
    ∃ Q U B : PowerSeries R, Q * U = 1 ∧ S * B = 1 ∧
      PowerSeries.derivative R (X*U) = S.subst ((X*U)^2) := by
  obtain ⟨B,hB⟩ := (isUnit_iff_constantCoeff.mpr (hS.symm ▸ isUnit_one)).exists_right_inv
  have hB1 : constantCoeff B = 1 := by
    simpa [hS] using congrArg constantCoeff hB
  have h0 : constantCoeff (B.subst (X^2) : PowerSeries R) = 1 := by
    rw [constantCoeff_subst_X_pow (by decide), hB1, map_one]
  obtain ⟨G,hG,hG1,hG'⟩ := primitive _ h0
  have hunit : IsUnit (coeff 1 G) := hG1.symm ▸ isUnit_one
  let f := G.substInvOfIsUnit hunit
  have hfg : G.subst f = X := subst_substInvOfIsUnit_right G hG hunit
  have hf : HasSubst f := HasSubst.substInvOfIsUnit G hunit
  have hf0 : constantCoeff f = 0 := constantCoeff_substInvOfIsUnit G hunit
  have hs : HasSubst ((X : PowerSeries R)^2) := .of_constantCoeff_zero' (by simp)
  have hsq : HasSubst (f^2) := .of_constantCoeff_zero' (by simp [hf0])
  have hd : PowerSeries.derivative R f = S.subst (f^2) := by
    have he := congrArg (PowerSeries.derivative R) hfg
    rw [PowerSeries.derivative_X, derivative_subst hf, hG', subst_comp_subst_apply hs hf,
      subst_pow hf, subst_X hf] at he
    have hu : (S.subst (f^2)) * (B.subst (f^2)) = 1 := by
      rw [← subst_mul hsq, hB]
      simpa only [coe_substAlgHom] using map_one (substAlgHom (R := R) hsq)
    calc
      _ = (S.subst (f^2) * B.subst (f^2)) * PowerSeries.derivative R f := by rw [hu, one_mul]
      _ = _ := by rw [mul_assoc,he,mul_one]
  obtain ⟨U,hU⟩ : ∃ U : PowerSeries R, f = X * U :=
    ⟨_, by simpa [hf0] using sub_const_eq_X_mul_shift f⟩
  obtain ⟨V,hV⟩ : ∃ V : PowerSeries R, G = X * V :=
    ⟨_, by simpa [hG] using sub_const_eq_X_mul_shift G⟩
  refine ⟨V.subst f,U,B,?_,hB,by rwa [← hU]⟩
  rw [hV, subst_mul hf, subst_X hf] at hfg
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := R))
  rw [mul_one, mul_comm (V.subst f), ← mul_assoc, ← hU, hfg]
end
section
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
theorem coefficient_square (Q U H : R⟦X⟧) (h : Q*U = 1) (n : ℕ) :
    coeff (2*n) (Q^(2*n+1) * (PowerSeries.derivative R) (X*U) * H.subst ((X*U)^2)) =
      coeff n H := by
  have h0 : HasSubst ((X : R⟦X⟧)^2) := .of_constantCoeff_zero' (by simp)
  have hf : HasSubst (X*U) := .of_constantCoeff_zero' (by simp)
  have he := coefficient_change Q U (H.subst (X^2)) h (2*n)
  rw [subst_comp_subst_apply h0 hf, subst_pow hf, subst_X hf,
    coeff_subst_X_pow (by decide), if_pos (dvd_mul_right 2 n),
    Nat.mul_div_cancel_left n (by decide : 0 < 2)] at he
  exact he
end
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
open PowerSeries
section Basic
variable {R : Type*} [CommRing R]
noncomputable def g (N : ℕ) (q : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun j => (2 * (j : R) - N) * coeff j q
noncomputable def qs (S : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => S
  | n + 1 => S * g (n + 1) (qs S n)
@[simp] lemma coeff_g (N j : ℕ) (q : R⟦X⟧) :
    coeff j (g N q) = (2 * (j : R) - N) * coeff j q := by
  simp [g]
lemma g_eq (N : ℕ) (q : R⟦X⟧) :
    g N q = 2 * (X * PowerSeries.derivative R q) - (N : R⟦X⟧) * q := by
  ext j
  have h2 : (2 : R⟦X⟧) = C (2 : R) := (map_ofNat C 2).symm
  have hN : (N : R⟦X⟧) = C (N : R) := by simp
  rw [coeff_g, map_sub, h2, hN, coeff_C_mul, coeff_C_mul]
  cases j with
  | zero => simp
  | succ j => rw [coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring
end Basic
section Genus
variable {R : Type*} [CommRing R]
noncomputable def lg (f : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => PowerSeries.derivative R f
  | n + 1 => f * PowerSeries.derivative R (lg f n) -
      ((n + 1 : ℕ) : R⟦X⟧) * (PowerSeries.derivative R f * lg f n)
theorem lg_eq {f S : R⟦X⟧} (h0 : constantCoeff f = 0)
    (hf : PowerSeries.derivative R f = S.subst (f ^ 2)) (n : ℕ) :
    lg f n = (qs S n).subst (f ^ 2) := by
  have hs : HasSubst (f ^ 2) := HasSubst.of_constantCoeff_zero' (by rw [map_pow, h0]; simp)
  induction n with
  | zero => exact hf
  | succ n ih =>
    have h2 : PowerSeries.derivative R (f ^ 2) = 2 * f * PowerSeries.derivative R f := by
      rw [pow_two, Derivation.leibniz, smul_eq_mul]; ring
    have e : ∀ a : R⟦X⟧, subst (f ^ 2) a = substAlgHom (R := R) hs a := fun a => by
      rw [coe_substAlgHom]
    rw [lg, ih, derivative_subst hs, h2, hf, qs, g_eq]
    simp only [e, map_mul, map_sub, map_natCast, map_ofNat, substAlgHom_X]
    ring
end Genus
structure Solution (Q U : R⟦X⟧) : Prop where
  unit : Q * U = 1
  ode : PowerSeries.derivative R (X*U) = ser.subst ((X*U)^2)
lemma ser_const : constantCoeff ser = 1 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [ser]
lemma solution_exists : ∃ Q U, Solution Q U := by
  obtain ⟨Q,U,_,hQ,_,hU⟩ := solution_ode ser_const
  exact ⟨Q,U,hQ,hU⟩
def cp (Q : R⟦X⟧) (j : ℕ) : R := coeff (2*j) (Q^(2*j+1))
def pv (Q U : R⟦X⟧) (j n : ℕ) : R := coeff (2*j) (Q^(2*j+1)*lg (X*U) (n+1))
variable {Q U : R⟦X⟧}
lemma Solution.cp_coeff (h : Solution Q U) {B : R⟦X⟧} (hB : ser * B = 1) (j : ℕ) :
    cp Q j = coeff j B := by
  have hh := coefficient_square Q U B h.unit j
  have hs : HasSubst ((X*U)^2) := .of_constantCoeff_zero' (by simp)
  rw [h.ode, mul_assoc, ← subst_mul hs, hB] at hh
  have he : (1 : R⟦X⟧).subst ((X*U)^2) = 1 := by
    simpa only [coe_substAlgHom] using map_one (substAlgHom (R := R) hs)
  rwa [he, mul_one] at hh
lemma Solution.pv_coeff (h : Solution Q U) (j n : ℕ) :
    pv Q U j n = (2*(j:ℚ) - ↑(n+1:ℕ)) • coeff j (qser n) := by
  have hq : qs ser n = qser n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [qs, ih]; rfl
  have hs : HasSubst ((X*U)^2) := .of_constantCoeff_zero' (by simp)
  have hh := coefficient_square Q U (g (n+1) (qser n)) h.unit j
  rw [h.ode, mul_assoc, ← subst_mul hs, ← hq, ← qs, ← lg_eq (by simp) h.ode,
    coeff_g, hq] at hh
  rw [pv, hh, Algebra.smul_def]
  rw [map_sub, map_mul, map_ofNat, map_natCast, map_natCast]
lemma Solution.cp_series (h : Solution Q U) : ser * PowerSeries.mk (cp Q) = 1 := by
  obtain ⟨B,hB⟩ := (isUnit_iff_constantCoeff.mpr (ser_const.symm ▸ isUnit_one)).exists_right_inv
  have he : PowerSeries.mk (cp Q) = B := by ext j; rw [coeff_mk,h.cp_coeff hB]
  rwa [he]
lemma Solution.cp_one (h : Solution Q U) : cp Q 1 = - MvPolynomial.X 0 := by
  simpa using congrArg Neg.neg (recursion_of_inverse h.cp_series 0).symm
lemma Solution.cp_zero (h : Solution Q U) : cp Q 0 = 1 := by
  simpa using first_of_inverse h.cp_series
def CPProduct (φ : Values) (Q : R⟦X⟧) : Prop :=
  ∀ (a i : ℕ) (M : Man a), ∃ N : Man (a+i),
    φ (a+i) N = φ a M * cp Q i ∧ ∀ k, M.fibered k → N.fibered k
def PVExample (φ : Values) (Q U : R⟦X⟧) : Prop :=
  ∀ (k n j : ℕ), 0 < k → k ≤ n → n+1 < j →
    ∃ M : Man (j-1), M.fibered k ∧ ∃ u : ℚ, u ≠ 0 ∧ φ (j-1) M = u • pv Q U j n
def PlaneExample (φ : Values) (Q : R⟦X⟧) : Prop :=
  ∀ a, ∃ M : Man a, ¬ SignatureZero M.X a ∧ φ a M = cp Q 1 ^ (a+1)
variable {φ : Values}
theorem CPProduct.products (hp : CPProduct φ Q) (hs : Solution Q U) : Products φ := by
  refine ⟨PowerSeries.mk (cp Q), hs.cp_series, ?_⟩
  rintro k hk i _ ⟨a,M,hM,rfl⟩
  obtain ⟨N,he,hN⟩ := hp a i M
  rw [coeff_mk]
  exact ⟨a+i,N,hN k hM,he⟩
theorem PVExample.bundles (hp : PVExample φ Q U) (hs : Solution Q U) : Bundles φ := by
  intro k hk n j hn hj
  obtain ⟨M,hM,u,hu,he⟩ := hp k n j hk hn hj
  have ht : 0 < 2*(j:ℚ) - ↑(n+1:ℕ) := by
    rw [sub_pos]
    exact_mod_cast (by omega : n+1 < 2*j)
  rw [hs.pv_coeff, smul_smul] at he
  exact ⟨_,mul_ne_zero hu ht.ne',j-1,M,hM,he⟩
theorem PlaneExample.planes (hp : PlaneExample φ Q) (hs : Solution Q U) : Planes φ := by
  intro a
  obtain ⟨M,hM,he⟩ := hp a
  refine ⟨M,hM,(-1:ℚ)^(a+1),pow_ne_zero _ (by norm_num),?_⟩
  rw [he, hs.cp_one, Algebra.smul_def, map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]
theorem of_examples (hs : Solution Q U) (hh : Homog φ) (hc : Complete φ)
    (hp : CPProduct φ Q) (hb : PVExample φ Q U) (hy : PlaneExample φ Q) :
    OMA.R_mo_362233_R1_H2_R1.H3 :=
  of_values hh hc (hy.planes hs) (hp.products hs) (hb.bundles hs)
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
open PowerSeries
def jetL : ℕ → R⟦X⟧
  | 0 => 1 - 2 * X * derivative R LogS
  | n+1 => g (n+1) (jetL n)
structure AlgebraQ (S U : R⟦X⟧) : Prop where
  unit : Qexp * U = 1
  ode : subst (X * U^2) S = U * jetL 0
lemma algebraQ_exists : ∃ S U, AlgebraQ S U := by
  obtain ⟨U,hU⟩ := (isUnit_iff_constantCoeff.mpr (Qexp_zero.symm ▸ isUnit_one)).exists_right_inv
  have hu : constantCoeff U = 1 := by simpa [Qexp_zero] using congrArg constantCoeff hU
  let W := X * U^2
  have hw : constantCoeff W = 0 := by simp [W]
  have h1 : coeff 1 W = 1 := by rw [show W = X*U^2 from rfl,coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff_apply,map_pow,hu,one_pow]
  have hi : IsUnit (coeff 1 W) := by rw [h1]; exact isUnit_one
  let V := W.substInvOfIsUnit hi
  have hv : HasSubst V := .substInvOfIsUnit W hi
  have e : subst W V = X := subst_substInvOfIsUnit_left W hw hi
  refine ⟨subst V (U * jetL 0),U,hU,?_⟩
  rw [subst_comp_subst_apply hv (HasSubst.of_constantCoeff_zero' hw), e]
  ext n : 1
  simpa using coeff_subst_X_pow (S := R) (by decide : (1 : ℕ) ≠ 0) (U * jetL 0) n
variable {S U : R⟦X⟧}
lemma AlgebraQ.du (a : AlgebraQ S U) : derivative R U = -(U * derivative R LogS) := by
  apply mul_left_cancel₀ (left_ne_zero_of_mul (a.unit ▸ one_ne_zero : Qexp * U ≠ 0))
  have h := congrArg (derivative R) a.unit
  rw [Derivation.map_one_eq_zero,Derivation.leibniz,Qexp_diff,smul_eq_mul,smul_eq_mul] at h
  linear_combination h
lemma AlgebraQ.dw (a : AlgebraQ S U) :
    derivative R (X*U^2) = U * subst (X*U^2) S := by
  rw [a.ode,jetL,pow_two,Derivation.leibniz,Derivation.leibniz,derivative_X,a.du]
  simp only [smul_eq_mul]
  ring
lemma AlgebraQ.sub (a : AlgebraQ S U) (n : ℕ) :
    subst (X*U^2) (qs S n) = U^(n+1) * jetL n := by
  let W := X * U^2
  have hw : HasSubst W := HasSubst.of_constantCoeff_zero' (by simp [W])
  induction n with
  | zero => rw [qs,pow_one,a.ode]
  | succ n ih =>
    have h : derivative R (subst W (qs S n)) = derivative R (U^(n+1) * jetL n) :=
      congrArg (derivative R) ih
    rw [derivative_subst hw,a.dw,Derivation.leibniz,derivative_pow,Nat.add_sub_cancel,
      a.du,smul_eq_mul,smul_eq_mul] at h
    have he : ∀ x : R⟦X⟧, subst W x = substAlgHom (R := R) hw x :=
      fun x ↦ by rw [coe_substAlgHom]
    rw [qs,subst_mul hw,g_eq,he (_ - _),map_sub,map_mul,map_mul,map_mul,map_ofNat,
      map_natCast,substAlgHom_X,← he,← he,ih,jetL,g_eq]
    simp only [W,a.ode,jetL] at h ⊢
    linear_combination 2 * X * U * h
lemma AlgebraQ.change (a : AlgebraQ S U) (b : R⟦X⟧) (j : ℕ) :
    coeff j b = coeff j (Qexp^(2*j+1)*subst (X*U^2) S*subst (X*U^2) b) := by
  have e := coefficient_change (Qexp^2) (U^2) b (by rw [← mul_pow,a.unit,one_pow]) j
  rw [a.dw,← pow_mul,show 2*(j+1)=2*j+1+1 by omega,pow_succ,mul_assoc _ Qexp,
    ← mul_assoc Qexp U,a.unit,one_mul] at e
  exact e.symm
lemma AlgebraQ.inv (a : AlgebraQ S U) : S * PowerSeries.mk cpVal = 1 := by
  have hU : constantCoeff U = 1 := by simpa [Qexp_zero] using congrArg constantCoeff a.unit
  have hS : constantCoeff S = 1 := by
    have h := congrArg constantCoeff a.ode
    rw [← coeff_zero_eq_constantCoeff_apply,
      sub_range (by simp : constantCoeff (X*U^2) = 0) _ 0 1 (by omega)] at h
    simpa [jetL,hU,coeff_zero_eq_constantCoeff] using h
  obtain ⟨b,hb⟩ := (isUnit_iff_constantCoeff.mpr (hS.symm ▸ isUnit_one)).exists_right_inv
  have h : b = PowerSeries.mk cpVal := by
    ext n : 1
    have hw : HasSubst (X*U^2) := HasSubst.of_constantCoeff_zero' (by simp)
    rw [a.change b,mul_assoc,← subst_mul hw,hb,coeff_mk,cpVal]
    have he : subst (X*U^2) (1 : R⟦X⟧) = 1 := by
      simpa only [coe_substAlgHom] using map_one (substAlgHom (R := R) hw)
    rw [he,mul_one]
  rwa [← h]
def jetVal (j n : ℕ) := coeff j (Qexp^(2*j-(n+1)) * jetL (n+1))
lemma AlgebraQ.bundle (a : AlgebraQ S U) (j n : ℕ) (h : n+1 < j) :
    jetVal j n = (2*(j:ℚ)-↑(n+1:ℕ)) • coeff j (qs S n) := by
  have e := a.change (g (n+1) (qs S n)) j
  have hw : HasSubst (X*U^2) := HasSubst.of_constantCoeff_zero' (by simp)
  have hp : Qexp^(2*j+1) * U^(n+1+1) = Qexp^(2*j-(n+1)) := by
    rw [show 2*j+1=2*j-(n+1)+(n+1+1) by omega,pow_add,mul_assoc,
      ← mul_pow,a.unit,one_pow,mul_one]
  rw [mul_assoc,← subst_mul hw,← qs,a.sub,← mul_assoc,hp,coeff_g] at e
  rw [jetVal,← e,Algebra.smul_def,map_sub,map_mul,map_ofNat,map_natCast,map_natCast]
def repl (S : R⟦X⟧) : R →ₐ[ℚ] R := MvPolynomial.aeval fun i ↦ coeff (i+1) S
lemma repl_X (n : ℕ) : repl S (MvPolynomial.X n) = coeff (n+1) S :=
  MvPolynomial.aeval_X _ _
lemma AlgebraQ.repl_ser (a : AlgebraQ S U) :
    PowerSeries.map (repl S).toRingHom ser = S := by
  have h := congrArg constantCoeff a.inv
  have hs : constantCoeff S = 1 := by simpa [cpVal,coeff_zero_eq_constantCoeff,Qexp_zero] using h
  ext n : 1
  rw [coeff_map, AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
  cases n with
  | zero => rw [ser_zero,map_one,coeff_zero_eq_constantCoeff_apply,hs]
  | succ n => rw [ser_succ,repl_X]
lemma AlgebraQ.repl_q (a : AlgebraQ S U) (n : ℕ) :
    PowerSeries.map (repl S).toRingHom (qser n) = qs S n := by
  induction n with
  | zero => exact a.repl_ser
  | succ n ih =>
    change PowerSeries.map _ (ser * g (n+1) (qser n)) = _
    rw [map_mul,a.repl_ser,qs,← ih]
    congr 1
    ext k : 1
    rw [coeff_g,coeff_map,coeff_g,coeff_map,map_mul,map_sub,map_mul,map_ofNat,
      map_natCast,map_natCast]
lemma AlgebraQ.repl_b (a : AlgebraQ S U) {B : R⟦X⟧} (h : ser*B=1) (n : ℕ) :
    repl S (coeff n B) = cpVal n := by
  have he := congrArg (PowerSeries.map (repl S).toRingHom) h
  rw [map_mul,a.repl_ser,map_one] at he
  have hn : S ≠ 0 := left_ne_zero_of_mul (a.inv ▸ one_ne_zero : S * _ ≠ 0)
  have h' := congrArg (coeff n) (mul_left_cancel₀ hn (he.trans a.inv.symm))
  rw [coeff_map,coeff_mk] at h'
  exact h'
lemma AlgebraQ.repl_j (a : AlgebraQ S U) (n j : ℕ) (h : n+1 < j) :
    jetVal j n = (2*(j:ℚ)-↑(n+1:ℕ)) • repl S (coeff j (qser n)) := by
  rw [a.bundle _ _ h,← a.repl_q,coeff_map]
  rfl
lemma cp_one_val : cpVal 1 = (3 : ℚ) • MvPolynomial.X 0 := by
  have h : coeff 1 Qexp = MvPolynomial.X 0 := by
    have he := congrArg (coeff 0) Qexp_diff
    rw [coeff_derivative,coeff_zero_eq_constantCoeff_apply,map_mul,Qexp_zero,
      ← coeff_zero_eq_constantCoeff_apply (derivative R LogS),coeff_derivative,LogS,coeff_mk] at he
    simpa using he
  have he := congrArg (coeff 0) (derivative_pow Qexp 3)
  rw [coeff_derivative,coeff_zero_eq_constantCoeff_apply,map_mul,map_mul,map_pow constantCoeff,Qexp_zero,
    ← coeff_zero_eq_constantCoeff_apply (derivative R Qexp),coeff_derivative,h] at he
  simpa [cpVal,Algebra.smul_def,map_ofNat] using he
lemma AlgebraQ.repl_one (a : AlgebraQ S U) :
    repl S (MvPolynomial.X 0) = -cpVal 1 := by
  obtain ⟨B,hB⟩ := (isUnit_iff_constantCoeff.mpr (ser_const.symm ▸ isUnit_one)).exists_right_inv
  have e := congrArg (repl S) (recursion_of_inverse hB 0)
  simpa [a.repl_b hB] using e
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
open PowerSeries
variable {S U B : R⟦X⟧}
lemma wh_smul {p : R} {n : ℕ} (hp : Wh p n) (c : ℚ) : Wh (c • p) n := by
  rw [MvPolynomial.smul_eq_C_mul]
  simpa only [zero_add] using (MvPolynomial.isWeightedHomogeneous_C wt c).mul hp
lemma inv_wh (h : ser * B = 1) : WeightS B := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [first_of_inverse h]; exact MvPolynomial.isWeightedHomogeneous_one _ _
    | succ n =>
      rw [show coeff (n+1) B = -MvPolynomial.X n -
        ∑ i ∈ Finset.range n, MvPolynomial.X i * coeff (n-i) B by
          linear_combination recursion_of_inverse h n]
      refine (MvPolynomial.isWeightedHomogeneous_X ℚ wt n).neg.sub
        (MvPolynomial.IsWeightedHomogeneous.sum _ _ _ ?_)
      intro i hi
      have he := Finset.mem_range.mp hi
      have hm := (MvPolynomial.isWeightedHomogeneous_X ℚ wt i).mul (ih (n-i) (by omega))
      rwa [show wt i + (n-i) = n+1 by unfold wt; omega] at hm
lemma cpVal_pderiv (i : ℕ) :
    MvPolynomial.pderiv i (cpVal (i+1)) = (↑(2*(i+1)+1 : ℕ) : R) := by
  rw [cpVal,← varD_coeff,varD_Qpow,map_nsmul,coeff_mul_X_pow',if_pos le_rfl,
    Nat.sub_self,coeff_zero_eq_constantCoeff_apply,map_pow,Qexp_zero,one_pow,nsmul_eq_mul,mul_one]
section
open MvPolynomial
lemma lift_aux {m : ℕ} {p : R} (h : Wh p m)
    (hu : ∀ u ∈ p.support, ∀ i ∈ u.support, ∃ q : R, Wh q (i+1) ∧ repl S q = MvPolynomial.X i) :
    ∃ q : R, Wh q m ∧ repl S q = p := by
  have hl (u) (hup : u ∈ p.support) :
      ∃ q : R, Wh q m ∧ repl S q = monomial u (MvPolynomial.coeff u p) := by
    choose! q hq hq' using hu u hup
    have hw : Finsupp.weight wt u = m :=
      of_not_not fun hh ↦ mem_support_iff.mp hup (h.coeff_eq_zero u hh)
    refine ⟨MvPolynomial.coeff u p • ∏ i ∈ u.support, q i ^ u i,wh_smul ?_ _,?_⟩
    · rw [← hw,Finsupp.weight_apply,Finsupp.sum]
      exact IsWeightedHomogeneous.prod _ _ _ fun i hi ↦ (hq i hi).pow _
    rw [map_smul,map_prod,MvPolynomial.smul_eq_C_mul,monomial_eq,Finsupp.prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [map_pow,hq' i hi]
  choose! q hq hq' using hl
  refine ⟨∑ u ∈ p.support, q u,IsWeightedHomogeneous.sum _ _ _ hq,?_⟩
  rw [map_sum]
  exact (Finset.sum_congr rfl hq').trans (as_sum p).symm
lemma lt_of_pd {m : ℕ} {p : R} (hp : Wh p (m+1)) (hd : pderiv m p = 0)
    {u} (hu : u ∈ p.support) {i} (hi : i ∈ u.support) : i < m := by
  have hw : Finsupp.weight wt u = m+1 :=
    of_not_not fun hh ↦ mem_support_iff.mp hu (hp.coeff_eq_zero u hh)
  let v := u - Finsupp.single i 1
  have e : v + Finsupp.single i 1 = u :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr
      (Finsupp.mem_support_iff.mp hi)))
  rw [← e,map_add,Finsupp.weight_single,one_smul] at hw
  unfold wt at hw
  by_cases he : i = m
  · subst i
    have hd' := coeff_pderiv (i:=m) p v
    rw [hd,coeff_zero,e] at hd'
    exact False.elim ((mul_ne_zero (mem_support_iff.mp hu) (by positivity)) hd'.symm)
  omega
end
lemma AlgebraQ.lift_X (a : AlgebraQ S U) (h : ser * B = 1) (m : ℕ) :
    ∃ q : R, Wh q (m+1) ∧ repl S q = MvPolynomial.X m := by
  induction m using Nat.strong_induction_on with
  | h i ih =>
    let r : ℚ := ↑(2*(i+1)+1 : ℕ)
    have hr : r ≠ 0 := by unfold r; positivity
    let p := cpVal (i+1) - r • (MvPolynomial.X i : R)
    have hp : Wh p (i+1) := (Qexp_wh.pow _ _).sub
      (wh_smul (MvPolynomial.isWeightedHomogeneous_X _ wt _) r)
    have hd : MvPolynomial.pderiv i p = 0 := by
      unfold p
      rw [map_sub,cpVal_pderiv,Derivation.map_smul_of_tower,MvPolynomial.pderiv_X]
      unfold r
      rw [Nat.cast_smul_eq_nsmul,nsmul_eq_mul,Pi.single_eq_same,mul_one,sub_self]
    obtain ⟨q,hq,eq⟩ := lift_aux (S:=S) hp fun _ hu j hj ↦ ih j (lt_of_pd hp hd hu hj)
    refine ⟨r⁻¹ • (coeff (i+1) B - q),wh_smul ((inv_wh h _).sub hq) _,?_⟩
    rw [map_smul,map_sub,a.repl_b h,eq]
    unfold p
    rw [sub_sub_cancel,inv_smul_smul₀ hr]
lemma AlgebraQ.lift (a : AlgebraQ S U) {p m} (h : Wh p m) :
    ∃ q : R, Wh q m ∧ repl S q = p := by
  obtain ⟨B,hB⟩ := (isUnit_iff_constantCoeff.mpr (ser_const.symm ▸ isUnit_one)).exists_right_inv
  exact lift_aux h fun _ _ i _ ↦ a.lift_X hB i
def jc (n : ℕ) : ℚ := (-1)^n * n.factorial
lemma jet_zero (n : ℕ) : coeff 0 (jetL n) = algebraMap ℚ R (jc n) := by
  induction n with
  | zero => simp [jetL,jc,coeff_zero_eq_constantCoeff]
  | succ n ih =>
    rw [jetL,coeff_g,ih]
    simp [jc,pow_succ,Nat.factorial_succ]
    ring
lemma desc_next (n k : ℕ) : (↑(n.descFactorial (k+1)) : R) =
    (↑n - (k : R)) * ↑(n.descFactorial k) := by
  rcases le_or_gt k n with h|h
  · rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub h]
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr h,
    Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,mul_zero]
lemma jet_succ (n i : ℕ) :
    coeff (i+1) (jetL n) = -(↑((2*(i+1)).descFactorial (n+1)) : R) * MvPolynomial.X i := by
  induction n with
  | zero =>
    rw [jetL,mul_assoc,← map_ofNat (PowerSeries.C (R:=R)) 2,map_sub,coeff_C_mul,
      coeff_succ_X_mul,coeff_derivative,LogS,coeff_mk,Nat.descFactorial_succ]
    simp
    ring
  | succ n ih =>
    rw [jetL,coeff_g,ih,desc_next _ (n+1)]
    push_cast
    ring
lemma jet_wh (n : ℕ) : WeightS (jetL n) := by
  rintro (_|i)
  · rw [jet_zero]
    exact MvPolynomial.isWeightedHomogeneous_C _ _
  rw [jet_succ]
  simpa only [Algebra.smul_def,map_neg,map_natCast] using
    wh_smul (MvPolynomial.isWeightedHomogeneous_X ℚ wt i)
      (-↑((2*(i+1)).descFactorial (n+1)) : ℚ)
lemma jet_d (i n : ℕ) :
    varD i (jetL n) = -(↑((2*(i+1)).descFactorial (n+1)) : R⟦X⟧) * X^(i+1) := by
  ext j : 1
  rw [varD_coeff,neg_mul,← map_natCast (PowerSeries.C (R:=R)),map_neg,coeff_C_mul,coeff_X_pow]
  cases j with
  | zero =>
    rw [jet_zero]
    simp
  | succ j =>
    rw [jet_succ,Derivation.leibniz]
    by_cases e : j = i
    · subst j; simp
    simp [e,MvPolynomial.pderiv_X_of_ne e]
lemma jetVal_wh (j n : ℕ) : Wh (jetVal j n) j :=
  ((Qexp_wh.pow _).mul (jet_wh _)) _
def jetCoeff (r n m : ℕ) := coeff m (Qexp^r * jetL n)
lemma md_jet_cons (k r n : ℕ) (hk : 0 < k) (l : List ℕ) (he : posL l) :
    md (k::l) (jetCoeff r n (k+l.sum)) =
      r * md l (jetCoeff r n l.sum) -
        ((2*k).descFactorial (n+1)) * (r:ℚ)^l.length := by
  have hs : k+l.sum-k=l.sum := by omega
  rw [md_cons,jetCoeff,← varD_coeff,Derivation.leibniz,jet_d,varD_Qpow,
    smul_eq_mul,smul_eq_mul,Nat.sub_add_cancel hk,neg_mul,mul_neg,
    ← mul_assoc,mul_comm (Qexp^r) (↑((2*k).descFactorial (n+1)) : R⟦X⟧),
    mul_assoc,← nsmul_eq_mul,add_comm (-( _ • _ )),mul_smul_comm,← mul_assoc,mul_comm (jetL n),map_add,map_neg,
    map_nsmul,map_nsmul,coeff_mul_X_pow',coeff_mul_X_pow',if_pos (by omega),if_pos (by omega),hs,
    map_add,map_neg,map_nsmul,map_nsmul,md_Qpow r l he,if_pos rfl,nsmul_eq_mul,nsmul_eq_mul,
    sub_eq_add_neg,jetCoeff]
lemma md_jet_nil (r n : ℕ) : md [] (jetCoeff r n 0) = jc n := by
  rw [jetCoeff,coeff_zero_eq_constantCoeff_apply,map_mul,map_pow,Qexp_zero,one_pow,one_mul,
    ← coeff_zero_eq_constantCoeff_apply,jet_zero,md_nil]
  simp
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
variable {A : Type} [CommRing A] [Algebra ℚ A] {x u : A} {p : ℕ → A} {r n : ℕ}
structure JetData (p : ℕ → A) (x u : A) (r n : ℕ) : Prop where
  sq : u * u = 0
  rel : x^r = jc n • (u * x^(r-(n+1)))
  form : ∀ k : ℕ, 0 < k → p k = (r:ℚ) • x^(2*k) -
    (((2*k).descFactorial (n+1) : ℕ) : ℚ) • (u * x^(2*k-(n+1)))
namespace JetData
variable (h : JetData p x u r n)
include h
lemma aux (l : List ℕ) (hl : posL l) :
    u * prodL p l = (r:ℚ)^l.length • (u * x^(2*l.sum)) := by
  induction l with
  | nil => simp [prodL]
  | cons k l ih =>
    rw [prodL_cons,h.form _ (hl _ (by simp)),sub_mul,mul_sub,smul_mul_assoc,
      smul_mul_assoc,mul_smul_comm,mul_smul_comm,mul_left_comm u,
      ih (fun i hi ↦ hl i (List.mem_cons_of_mem _ hi)),
      ← mul_assoc u,← mul_assoc u,h.sq,zero_mul,zero_mul,smul_zero,sub_zero,
      List.length_cons,pow_succ',List.sum_cons,mul_add,pow_add,mul_smul,
      mul_smul_comm,mul_left_comm (x^_) u]
lemma total (l : List ℕ) (hl : posL l) (a : ℕ) (ha : n+1 ≤ a+2*l.sum) :
    x^a * prodL p l = (r:ℚ)^l.length • x^(a+2*l.sum) +
      (md l (jetCoeff r n l.sum) - r^l.length * jc n) • (u * x^(a+2*l.sum-(n+1))) := by
  induction l generalizing a with
  | nil => simp [prodL,md_jet_nil]
  | cons k l ih =>
    have hk := hl k (by simp)
    have he : posL l := fun i hi ↦ hl i (List.mem_cons_of_mem _ hi)
    rw [List.sum_cons] at ha
    have hd : (((2*k).descFactorial (n+1) : ℕ) : ℚ) •
        (x^a * ((u * x^(2*k-(n+1))) * prodL p l)) =
        ((((2*k).descFactorial (n+1) : ℕ) : ℚ) * r^l.length) •
          (u * x^(a+2*(k+l.sum)-(n+1))) := by
      rcases lt_or_ge (2*k) (n+1) with ht|ht
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr ht,Nat.cast_zero,zero_mul,zero_smul,zero_smul]
      rw [mul_comm u, mul_assoc (x^_),h.aux l he,mul_smul_comm,mul_smul_comm,mul_smul,
        ← mul_assoc,← pow_add,mul_left_comm _ u,← pow_add,show
          a+(2*k-(n+1))+2*l.sum = a+2*(k+l.sum)-(n+1) by omega]
    rw [prodL_cons,h.form _ hk,sub_mul,mul_sub,smul_mul_assoc,smul_mul_assoc,
      mul_smul_comm,mul_smul_comm,hd,← mul_assoc,← pow_add,ih he _ (by omega),
      List.sum_cons,md_jet_cons k r n hk l he,List.length_cons,
      show a+2*k+2*l.sum = a+2*(k+l.sum) by omega,pow_succ',smul_add,← mul_smul,← mul_smul,
      add_sub_assoc,← sub_smul]
    congr 2
    ring
lemma top (l : List ℕ) (hl : posL l) (hr : n+1 ≤ r) (he : r+n ≤ 2*l.sum) :
    prodL p l = md l (jetCoeff r n l.sum) • (u * x^(2*l.sum-(n+1))) := by
  have hx : x^(2*l.sum) = jc n • (u * x^(2*l.sum-(n+1))) := by
    calc
      _ = x^r * x^(2*l.sum-r) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
      _ = _ := by
        rw [h.rel,smul_mul_assoc,mul_assoc,← pow_add,show
          r-(n+1)+(2*l.sum-r) = 2*l.sum-(n+1) by omega]
  have hy := h.total l hl 0 (by omega)
  rwa [pow_zero,one_mul,zero_add,hx,← mul_smul,← add_smul,add_sub_cancel] at hy
omit h in
lemma mom {j : ℕ} (hj : n+1 < j) (he : r = 2*j-(n+1))
    (hg : JetData p x u r (n+1)) : Mom p j (jetVal j n) (u * x^(r-1)) := by
  refine ⟨jetVal_wh _ _,fun l hl hs ↦ ?_⟩
  rw [hg.top l hl (by omega) (by omega)]
  rcases hs.eq_or_lt with h1|h1
  · rw [← h1,show 2*j-(n+1+1) = r-1 by omega]
    subst r
    rfl
  have ht : u * x^(2*l.sum-(n+1+1)) = 0 := by
    rw [show 2*l.sum-(n+1+1)=r+(2*l.sum-(n+1+1)-r) by omega,pow_add,hg.rel,
      smul_mul_assoc,mul_smul_comm,← mul_assoc,← mul_assoc,hg.sq,zero_mul,zero_mul,smul_zero]
  rw [ht,smul_zero,md_off (jetVal_wh _ _) hl h1.ne',zero_smul]
end JetData
open PowerSeries
def knot (n : ℕ) : ℚ := (jc n * (n+1 : ℚ))⁻¹
lemma jc_nz (n : ℕ) : jc n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
lemma knot_ne (n : ℕ) : knot n ≠ 0 := inv_ne_zero (mul_ne_zero (jc_nz _) (by positivity))
lemma knot_sign (k n : ℕ) : -((k.descFactorial (n+1) : ℕ) : ℚ) * knot n =
    (-1:ℚ)^(n+1) * k.choose (n+1) := by
  rw [knot,Nat.descFactorial_eq_factorial_mul_choose,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_succ,jc]
  have h : (-1:ℚ)^n * (-1)^n = 1 := by rw [← mul_pow]; norm_num
  have hf : (n.factorial:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn : (n:ℚ)+1 ≠ 0 := by positivity
  rw [pow_succ]
  field_simp
  linear_combination (k.choose (n+1) : ℚ) * h
lemma jetData_make (hs : u*u = 0)
    (he : x^r = ((n+1:ℚ)⁻¹) • (u*x^(r-(n+1))))
    (hf : ∀ k : ℕ, 0 < k → p k = (r:ℚ) • x^(2*k) +
      ((-1:ℚ)^(n+1) * (2*k).choose (n+1)) • (u*x^(2*k-(n+1)))) :
    JetData p x (knot n • u) r n := by
  constructor
  · rw [smul_mul_assoc,mul_smul_comm,hs,smul_zero,smul_zero]
  · rw [smul_mul_assoc,← mul_smul,knot,mul_inv,← mul_assoc,
      mul_inv_cancel₀ (jc_nz n),one_mul,he]
  intro k hk
  rw [hf k hk,← knot_sign,smul_mul_assoc,neg_mul,neg_smul,mul_smul,sub_eq_add_neg]
def cpList (l : List ℕ) : R := prodL cpVal l
lemma wh_cpList (l : List ℕ) : Wh (cpList l) l.sum := by
  induction l with
  | nil => simpa [cpList,prodL] using MvPolynomial.isWeightedHomogeneous_one ℚ wt
  | cons k l ih =>
    rw [cpList,prodL_cons,List.sum_cons]
    exact (Qexp_wh.pow (2*k+1) k).mul ih
variable {S U : R⟦X⟧} {k : ℕ}
lemma AlgebraQ.kill (a : AlgebraQ S U) (L : R →ₗ[ℚ] ℝ)
    (h : ∀ n j, k ≤ n → n+1 < j → ∀ l, L (jetVal j n * cpList l) = 0)
    (x : R) (hx : x ∈ Ideal.span {x | ∃ n j, k ≤ n ∧ n+1 < j ∧ x = coeff j (qser n)}) :
    L (repl S x) = 0 := by
  obtain ⟨B,hB⟩ := (isUnit_iff_constantCoeff.mpr (ser_const.symm ▸ isUnit_one)).exists_right_inv
  let T : Submodule ℚ R :=
    { carrier := {x | ∀ l, L (repl S x * cpList l) = 0}
      add_mem' := fun {x y} hx hy l ↦ by rw [map_add,add_mul,map_add,hx l,hy l,zero_add]
      zero_mem' := fun _ ↦ by rw [map_zero,zero_mul,map_zero]
      smul_mem' := fun r x hx l ↦ by rw [map_smul,smul_mul_assoc,map_smul,hx l,smul_zero] }
  have ht (i : ℕ) (y : R) (hy : y ∈ T) : y * coeff i B ∈ T := by
    intro l
    rw [map_mul (repl S),a.repl_b hB,mul_assoc]
    simpa only [cpList,prodL_cons] using hy (i::l)
  have hm : x ∈ T := by
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨n,j,hn,hj,rfl⟩ := hz
      intro l
      have hh := h n j hn hj l
      rw [a.repl_j _ _ hj,smul_mul_assoc,map_smul] at hh
      apply (smul_eq_zero.mp hh).resolve_left
      exact ne_of_gt (sub_pos.mpr (by exact_mod_cast (by omega : n+1 < 2*j)))
    | zero => exact T.zero_mem
    | add z w _ _ hz hw => exact T.add_mem hz hw
    | smul r z _ hz => exact closed_products hB T ht r z hz
  simpa [cpList,prodL] using hm []
lemma AlgebraQ.kill_one (a : AlgebraQ S U) (L : R →ₗ[ℚ] ℝ)
    (d : ℕ) (h : L (cpVal 1 ^ d) = 0) :
    L (repl S (MvPolynomial.X 0 ^ d)) = 0 := by
  rw [map_pow,a.repl_one,show -(cpVal 1) = (-1:ℚ) • cpVal 1 by simp,
    smul_pow,map_smul,h,smul_zero]
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
open MvPolynomial
abbrev Ky (m : ℕ) := {u : ℕ →₀ ℕ // ∃ l, posL l ∧ l.sum = m ∧ keyL l = u}
instance (m) : Fintype (Ky m) := (fin_keys m).fintype
abbrev FuncR := R →ₗ[ℚ] ℝ
abbrev cutW (m : ℕ) := weightedHomogeneousComponent (R:=ℚ) wt m
variable {m n : ℕ}
lemma ky_w (u : Ky m) : Finsupp.weight wt u.val = m := by
  obtain ⟨l,h,e,f⟩ := u.property
  rw [← f,h.wt_key,e]
def kfun (u : Ky m) : FuncR := (Algebra.linearMap ℚ ℝ).comp (lcoeff ℚ u.val)
def funR (m : ℕ) : (Ky m → ℝ) →ₗ[ℝ] FuncR :=
  ∑ u, (LinearMap.proj (R:=ℝ) u).smulRight (kfun u)
lemma funR_sum (t : Ky m → ℝ) : funR m t = ∑ u, t u • kfun u := by
  simp [funR,LinearMap.sum_apply]
lemma funR_cut (t : Ky m → ℝ) : funR m t = (funR m t).comp (cutW m) := by
  apply LinearMap.ext
  intro p
  simp only [funR_sum,LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.smul_apply,kfun,
    lcoeff_apply,cutW,coeff_weightedHomogeneousComponent,if_pos (ky_w _)]
lemma funR_mon (t : Ky m → ℝ) (u : Ky m) (q : ℚ) :
    funR m t (monomial u.val q) = t u * (q : ℝ) := by
  classical
  rw [funR_sum,LinearMap.sum_apply,Finset.sum_eq_single u]
  · simp [kfun]
  · intro v _ hv
    have he : u.val ≠ v.val := fun h ↦ hv (Subtype.ext h.symm)
    simp [kfun,coeff_monomial,he]
  simp
lemma funR_zero (t : Ky m → ℝ) (h : ∀ p, Wh p m → funR m t p = 0) :
    t = 0 := by
  funext u
  have e := h _ (isWeightedHomogeneous_monomial _ u.val 1 (ky_w u))
  simpa [funR_mon] using e
variable {X : Type} [TopologicalSpace X]
def evLR (z : Ch X n) : Cochain X n →ₗ[ℝ] ℝ :=
  { toFun := fun c ↦ ev c z
    map_add' := by
      intro a b
      have e : ev (a+b) = ev a + ev b := sx_ext fun s ↦ by simp
      simp [e]
    map_smul' := fun r a ↦ ev_smul r a z }
lemma ev_rat {c : Cochain X n} (h : ∀ s, ∃ r : ℚ, c s = r)
    (z : Ch X n) : ∃ q : ℚ, ev c z = q := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add x y hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [map_add,ha,hb,Rat.cast_add]⟩
  | single s b =>
    obtain ⟨a,ha⟩ := h s.val
    exact ⟨b*a,by rw [ev,Finsupp.linearCombination_single,ha,Rat.cast_mul,Rat.smul_def]⟩
lemma funR_rep (C : FuncR →ₗ[ℝ] Cochain X n)
    (hr : ∀ l : R →ₗ[ℚ] ℚ, ∀ s, ∃ r : ℚ, C ((Algebra.linearMap ℚ ℝ).comp l) s = r)
    (z : Ch X n) (m : ℕ) :
    ∃ p, Wh p m ∧ ∀ t, ev (C (funR m t)) z = funR m t p := by
  choose q hq using fun u : Ky m ↦ ev_rat (hr (lcoeff ℚ u.val)) z
  refine ⟨∑ u : Ky m, monomial u.val (q u),IsWeightedHomogeneous.sum _ _ _
    (fun u _ ↦ isWeightedHomogeneous_monomial _ _ _ (ky_w u)),fun t ↦ ?_⟩
  change evLR z (C (funR m t)) = _
  rw [map_sum,funR_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_smul,map_smul,smul_eq_mul,← funR_sum,funR_mon]
  exact congrArg (t u * ·) (hq u)
variable {V : Type} [AddCommGroup V] [Module ℝ V]
lemma coverR {ι : Type} [Fintype ι] (F : (ι → ℝ) →ₗ[ℝ] V) (h : ∀ t, F t = 0 → t = 0)
    (b : ι → V) (hs : ∀ t, F t ∈ Submodule.span ℝ (range b)) :
    Submodule.span ℝ (range b) ≤ LinearMap.range F := by
  have hh : LinearMap.range F ≤ Submodule.span ℝ (range b) := by
    rintro _ ⟨t,rfl⟩
    exact hs _
  have he : Injective F := fun s t hst ↦ sub_eq_zero.mp (h _ (by rw [map_sub,hst,sub_self]))
  apply le_of_eq
  symm
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range b)
  apply Submodule.eq_of_le_of_finrank_le hh
  rw [LinearMap.finrank_range_of_inj he,Module.finrank_pi]
  exact finrank_range_le_card b
abbrev Gco (n : ℕ) := Cochain (G (n+1)) (n+1)
def Whole (c : Gco n) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
    [ChartedSpace (E (n+1)) Z] [IsManifold 𝓘(ℝ,E (n+1)) ∞ Z], PositiveAtlas (n+1) Z →
    Test Z c
def Upper (n m : ℕ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (A : Gco n →ₗ[ℝ] V) (b : Ky m → V),
    ∀ c, Cocycle c → A c ∈ Submodule.span ℝ (range b) ∧ (A c = 0 → Whole c)
lemma cocycle_subG {a b : Cochain X n} (ha : Cocycle a) (hb : Cocycle b) :
    Cocycle (a-b) :=
  (cocycle_iff _).2 fun z ↦ by
    rw [ev_sub,(cocycle_iff _).1 ha z,(cocycle_iff _).1 hb z,sub_self]
lemma Upper.coord (h : Upper n m) (C : FuncR →ₗ[ℝ] Gco n)
    (hc : ∀ l, Cocycle (C l))
    (hi : ∀ l, Whole (C l) → ∀ p, Wh p m → l p = 0) :
    ∃ t : Gco n → Ky m → ℝ, ∀ c, Cocycle c → Whole (c - C (funR m (t c))) := by
  obtain ⟨U,_,_,A,b,ha⟩ := h
  let F := A.comp (C.comp (funR m))
  have hf : ∀ t, F t = 0 → t = 0 := fun t he ↦
    funR_zero t (hi _ ((ha _ (hc _)).2 he))
  have hv := coverR F hf b fun t ↦ (ha _ (hc _)).1
  have he (c : Gco n) (h : Cocycle c) : ∃ t, F t = A c := hv (ha c h).1
  choose! t ht using he
  refine ⟨t, fun c hx ↦ (ha _ (cocycle_subG hx (hc _))).2 ?_⟩
  rw [map_sub,sub_eq_zero]
  exact (ht c hx).symm
lemma Upper.test (h : Upper n m) (C : FuncR →ₗ[ℝ] Gco n)
    (hc : ∀ l, Cocycle (C l))
    (hr : ∀ l : R →ₗ[ℚ] ℚ, ∀ s, ∃ r : ℚ, C ((Algebra.linearMap ℚ ℝ).comp l) s = r)
    (hi : ∀ l, Whole (C l) → ∀ p, Wh p m → l p = 0) :
    ∃ L : Gco n → FuncR,
      (∀ c, Cocycle c → L c = (L c).comp (cutW m)) ∧
      ∀ (Z : Type) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
        [ChartedSpace (E (n+1)) Z] [IsManifold 𝓘(ℝ,E (n+1)) ∞ Z], PositiveAtlas (n+1) Z →
        ∃ p, Wh p m ∧ ∀ c, Cocycle c → (Test Z c ↔ Test Z (C (L c))) ∧ (Test Z c ↔ L c p = 0) := by
  obtain ⟨t,ht⟩ := h.coord C hc hi
  refine ⟨fun c ↦ funR m (t c),fun c _ ↦ funR_cut _,?_⟩
  intro Z _ _ _ _ _ _ hz
  obtain ⟨z,hz'⟩ := image_nonempty hz
  obtain ⟨p,hp,he⟩ := funR_rep C hr z m
  refine ⟨p,hp,fun c h ↦ ?_⟩
  have eq := (ht c h Z hz).zero hz'
  rw [ev_sub,sub_eq_zero] at eq
  rw [test_single hz hz' h,test_single hz hz' (hc _),eq,he]
  exact ⟨Iff.rfl,Iff.rfl⟩
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
open MvPolynomial
variable {m n : ℕ}
lemma key_add (a b : List ℕ) : keyL (a++b) = keyL a + keyL b := by
  induction a with
  | nil => simp [keyL]
  | cons i a ih => simp [keyL,ih,add_right_comm]
lemma key_surj (u : ℕ →₀ ℕ) : ∃ l, posL l ∧ keyL l = u := by
  induction u using Finsupp.induction_linear with
  | zero => exact ⟨[],by simp [posL],rfl⟩
  | add x y hx hy =>
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    refine ⟨a++b,fun i hi ↦ ?_,key_add _ _⟩
    exact (List.mem_append.mp hi).elim (ha i) (hb i)
  | single i n =>
    induction n with
    | zero => exact ⟨[],by simp [posL],by simp [keyL]⟩
    | succ n ih =>
      obtain ⟨l,h,e⟩ := ih
      refine ⟨(i+1)::l,fun j hj ↦ ?_,by simp [keyL,e,Finsupp.single_add]⟩
      rcases List.mem_cons.mp hj with rfl|hh
      · exact Nat.succ_pos _
      exact h j hh
lemma ky_ex (u : ℕ →₀ ℕ) (h : Finsupp.weight wt u = m) :
    ∃ a : Ky m, a.val = u := by
  obtain ⟨l,hl,rfl⟩ := key_surj u
  exact ⟨⟨_,l,hl,hl.wt_key.symm.trans h,rfl⟩,rfl⟩
abbrev Wt (m : ℕ) := weightedHomogeneousSubmodule ℚ wt m
lemma ky_expand {p : R} (h : Wh p m) :
    p = ∑ a : Ky m, coeff a.val p • monomial a.val (1:ℚ) := by
  classical
  apply MvPolynomial.ext
  intro u
  rw [coeff_sum]
  by_cases hu : Finsupp.weight wt u = m
  · obtain ⟨x,rfl⟩ := ky_ex u hu
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      have hn : b.val ≠ x.val := fun e ↦ hb (Subtype.ext e)
      simp [coeff_smul,coeff_monomial,hn]
    simp
  rw [h.coeff_eq_zero _ hu]
  symm
  apply Finset.sum_eq_zero
  intro b _
  have hn : b.val ≠ u := fun e ↦ hu (e ▸ ky_w b)
  simp [coeff_smul,coeff_monomial,hn]
lemma wt_finite (m : ℕ) : FiniteDimensional ℚ (Wt m) := by
  let f : Wt m →ₗ[ℚ] (Ky m → ℚ) :=
    LinearMap.pi fun a ↦ (lcoeff ℚ a.val).comp (Wt m).subtype
  apply FiniteDimensional.of_injective f
  intro p q hpq
  apply Subtype.ext
  calc
    _ = _ := ky_expand (m:=m) (p:=p.val) p.property
    _ = _ := Finset.sum_congr rfl fun a _ ↦
      congrArg (fun x : ℚ ↦ x • monomial a.val (1:ℚ)) (congrFun hpq a)
    _ = _ := (ky_expand (m:=m) (p:=q.val) q.property).symm
section
open PowerSeries
variable {S U : R⟦X⟧}
lemma AlgebraQ.weight (a : AlgebraQ S U) : WeightS S := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have h := congrArg (PowerSeries.coeff i) a.inv
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i S * PowerSeries.coeff j (PowerSeries.mk cpVal)),
      Finset.sum_range_succ, Nat.sub_self,coeff_mk,
      show cpVal 0 = 1 by simp [cpVal,PowerSeries.coeff_zero_eq_constantCoeff_apply,Qexp_zero],
      mul_one,PowerSeries.coeff_one] at h
    rw [eq_sub_of_add_eq' h]
    apply IsWeightedHomogeneous.sub
    · split
      · subst i; exact isWeightedHomogeneous_one _ _
      exact isWeightedHomogeneous_zero _ _ _
    apply IsWeightedHomogeneous.sum
    intro j hj
    have lt := Finset.mem_range.mp hj
    rw [coeff_mk]
    have he := (ih j lt).mul (Qexp_wh.pow (2*(i-j)+1) (i-j))
    rw [Nat.add_sub_of_le lt.le] at he
    exact he
lemma AlgebraQ.repl_w (a : AlgebraQ S U) {p : R} (hp : Wh p m) :
    Wh (repl S p) m := by
  rw [ky_expand hp,map_sum]
  apply IsWeightedHomogeneous.sum
  intro u _
  rw [map_smul,monomial_eq,C_1,one_mul,Finsupp.prod,map_prod]
  apply wh_smul
  have he := ky_w u
  generalize u.val = v at he ⊢
  rw [← he,Finsupp.weight_apply,Finsupp.sum]
  apply IsWeightedHomogeneous.prod
  intro i _
  rw [map_pow,repl_X]
  exact (a.weight (i+1)).pow _
lemma AlgebraQ.cut (a : AlgebraQ S U) (p : R) (m : ℕ) :
    cutW m (repl S p) = repl S (cutW m p) := by
  rw [as_sum p,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro u _
  have hw := isWeightedHomogeneous_monomial wt u (MvPolynomial.coeff u p) rfl
  rw [cutW,weightedHomogeneousComponent_of_mem (n:=Finsupp.weight wt u)
    (show repl S _ ∈ Wt _ from a.repl_w hw),
    weightedHomogeneousComponent_of_mem (n:=Finsupp.weight wt u)
    (show MvPolynomial.monomial _ _ ∈ Wt _ from hw)]
  split <;> simp
lemma AlgebraQ.transfer (a : AlgebraQ S U) (m : ℕ) :
    ∃ D : R →ₗ[ℚ] R, (∀ p, Wh (D p) m) ∧
      (∀ p, D (repl S p) = cutW m p) ∧ ∀ p, repl S (D p) = cutW m p := by
  haveI := wt_finite m
  let f : Wt m →ₗ[ℚ] Wt m :=
    (repl S).toLinearMap.restrict (fun _ h ↦ a.repl_w (m:=m) h)
  have hs : Surjective f := by
    intro x
    obtain ⟨p,hp,e⟩ := a.lift (m:=m) (p:=x.val) x.property
    exact ⟨⟨p,hp⟩,Subtype.ext e⟩
  let g := (LinearEquiv.ofBijective f ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩).symm
  let b := (cutW m).codRestrict (Wt m) fun p ↦ weightedHomogeneousComponent_mem wt p m
  refine ⟨(Wt m).subtype.comp (g.toLinearMap.comp b),
    fun p ↦ (g (b p)).property, fun p ↦ ?_, fun p ↦ ?_⟩
  · have e : b (repl S p) = f (b p) := Subtype.ext (a.cut p m)
    change (g (b (repl S p))).val = _
    rw [e]
    exact congrArg Subtype.val (g.apply_symm_apply (b p))
  exact congrArg Subtype.val (g.symm_apply_apply (b p))
end
def keyList (u : Ky m) := u.property.choose
lemma keyList_ok (u : Ky m) :
    posL (keyList u) ∧ (keyList u).sum = m ∧ keyL (keyList u) = u.val :=
  u.property.choose_spec
abbrev FuncL := List ℕ →₀ ℝ
def probeL (m : ℕ) (D : R →ₗ[ℚ] R) : FuncR →ₗ[ℝ] FuncL :=
  ∑ a : Ky m, (Finsupp.lsingle (keyList a)).comp
    (LinearMap.applyₗ' ℝ (D ((factM a.val)⁻¹ • monomial a.val (1:ℚ))))
lemma probe_eq (D : R →ₗ[ℚ] R) (l : FuncR) :
    probeL m D l = ∑ a : Ky m, Finsupp.single (keyList a)
      (l (D ((factM a.val)⁻¹ • monomial a.val (1:ℚ)))) := by
  simp [probeL,LinearMap.sum_apply]
lemma probe_support (D : R →ₗ[ℚ] R) (l : FuncR) (w : List ℕ)
    (h : w ∈ (probeL m D l).support) : posL w ∧ w.sum = m := by
  by_contra hc
  apply Finsupp.mem_support_iff.mp h
  rw [probe_eq,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a _
  apply Finsupp.single_eq_of_ne
  rintro rfl
  exact hc ⟨(keyList_ok a).1,(keyList_ok a).2.1⟩
lemma probe_eval {A : Type} [CommRing A] [Algebra ℝ A] [Algebra ℚ A]
    (D : R →ₗ[ℚ] R) (l : FuncR) {x : ℕ → A} {t : A} {p : R} (h : Mom x m p t) :
    Finsupp.linearCombination ℝ (prodL x) (probeL m D l) = l (D p) • t := by
  rw [probe_eq,map_sum]
  conv_rhs => rw [ky_expand h.1,map_sum,map_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  obtain ⟨hl,hs,hk⟩ := keyList_ok a
  rw [Finsupp.linearCombination_single,h.2 _ hl hs.ge,md_eq,hk,
    ← Rat.cast_smul_eq_qsmul ℝ _ t,← mul_smul,map_smul,map_smul,map_smul,map_smul,
    Rat.smul_def,Rat.smul_def,Rat.cast_inv,Rat.cast_mul]
  congr 1
  have hn : (factM a.val : ℝ) ≠ 0 := by exact_mod_cast factM_ne a.val
  field_simp
lemma linear_detect {A : Type} [CommRing A] [Algebra ℝ A] [Algebra ℚ A]
    (D : R →ₗ[ℚ] R) (l : FuncR) {x : ℕ → A} {t : A} {p : R}
    (h : Mom x m p t) (ht : t ≠ 0)
    (he : Finsupp.linearCombination ℝ (prodL x) (probeL m D l) = 0) :
    l (D p) = 0 :=
  (smul_eq_zero.mp ((probe_eval D l h).symm.trans he)).resolve_right ht
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
open PowerSeries
variable {S U : R⟦X⟧} {m : ℕ}
def casesW (m : ℕ) := {a : ℕ × ℕ × ℕ × List ℕ |
    posL a.2.2.2 ∧ a.2.2.1 + a.2.2.2.sum = m ∧
    (a.1=0 ∧ a.2.1=0 ∧ a.2.2.1=0 ∨ 0<a.1 ∧ a.1≤a.2.1 ∧ a.2.1+1<a.2.2.1)}
lemma finite_pos (m : ℕ) : {l : List ℕ | posL l ∧ l.sum = m}.Finite := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    refine ((Set.finite_singleton []).union
      ((Finset.range m).finite_toSet.biUnion (fun j hj ↦
        (ih j (Finset.mem_range.mp hj)).image (List.cons (m-j))))).subset ?_
    rintro (_|⟨k,l⟩) ⟨hp,hs⟩
    · exact .inl rfl
    have hk := hp k (by simp)
    rw [List.sum_cons] at hs
    refine .inr (mem_biUnion (show l.sum ∈ Finset.range m from Finset.mem_range.mpr (by omega))
      ⟨l, ⟨fun i hi ↦ hp i (List.mem_cons_of_mem _ hi),rfl⟩,?_⟩)
    rw [show m-l.sum=k by omega]
instance (m : ℕ) : Finite (casesW m) := by
  have h := Set.finite_Iic m
  have l := h.biUnion (fun j _ ↦ finite_pos j)
  refine ((h.prod (h.prod (h.prod l))).subset ?_).to_subtype
  rintro ⟨k,n,j,v⟩ ⟨hp,hs,hk⟩
  change posL v at hp
  change j + v.sum = m at hs
  change (k=0 ∧ n=0 ∧ j=0 ∨ 0<k ∧ k≤n ∧ n+1<j) at hk
  exact ⟨show k ≤ m by omega,show n ≤ m by omega,show j ≤ m by omega,
    mem_biUnion (show v.sum ∈ Set.Iic m from show v.sum ≤ m by omega) ⟨hp,rfl⟩⟩
abbrev Cases (m : ℕ) := Option ↥(casesW m)
def testK : Cases m → ℕ
  | none => 0
  | some a => a.val.1
def jetTerm (n j : ℕ) := if j=0 then (1:R) else jetVal j n
def testP (D : R →ₗ[ℚ] R) : Cases m → R
  | none => cutW m (MvPolynomial.X 0 ^ m)
  | some a => D (jetTerm a.val.2.1 a.val.2.2.1 * cpList a.val.2.2.2)
structure DualW (m : ℕ) (S : R⟦X⟧) (D : R →ₗ[ℚ] R) : Prop where
  wh : ∀ p, Wh (D p) m
  left : ∀ p, D (repl S p) = cutW m p
  right : ∀ p, repl S (D p) = cutW m p
variable {D : R →ₗ[ℚ] R}
lemma DualW.test_mem (d : DualW m S D) (i : Cases m) : testP D i ∈ Wt m := by
  cases i
  · exact MvPolynomial.weightedHomogeneousComponent_mem _ _ _
  exact d.wh _
lemma DualW.off (d : DualW m S D) {n : ℕ} {p : R} (h : Wh p n) (hne : m ≠ n) :
    D p = 0 := by
  have e := d.left (D p)
  rw [d.right,cutW,MvPolynomial.weightedHomogeneousComponent_of_mem
    (show p ∈ Wt n from h), if_neg hne,map_zero,
    MvPolynomial.weightedHomogeneousComponent_of_mem
    (show D p ∈ Wt m from d.wh _),if_pos rfl] at e
  exact e.symm
lemma cp_clean (l : List ℕ) :
    ∃ t, posL t ∧ cpList t = cpList l := by
  induction l with
  | nil => exact ⟨[],by simp [posL],rfl⟩
  | cons i l ih =>
    obtain ⟨t,h,e⟩ := ih
    rw [cpList,prodL_cons,← cpList,← e]
    by_cases hi : i = 0
    · subst i
      exact ⟨t,h,by simp [cpVal,coeff_zero_eq_constantCoeff_apply,Qexp_zero]⟩
    refine ⟨i::t,fun j hj ↦ ?_,prodL_cons _ _ _⟩
    rcases List.mem_cons.mp hj with rfl|hj
    · exact Nat.pos_of_ne_zero hi
    exact h j hj
lemma AlgebraQ.test_ideal (a : AlgebraQ S U) (d : DualW m S D)
    (h : ℕ) (hh : 0 < h) (L : FuncR) (hl : ∀ i : Cases m, testK i=h → L (testP D i)=0)
    (x : R) (hx : x ∈ Ideal.span {x | ∃ n j, h ≤ n ∧ n+1 < j ∧ x = coeff j (qser n)}) :
    L (cutW m x) = 0 := by
  rw [← d.left]
  apply a.kill (L.comp D) _ x hx
  intro n j hn hj l
  rw [LinearMap.comp_apply]
  obtain ⟨t,ht,et⟩ := cp_clean l
  rw [← et]
  by_cases e : m = j+t.sum
  · have hh' := hl (some ⟨(h,n,j,t),ht,e.symm,Or.inr ⟨hh,hn,hj⟩⟩) rfl
    simpa [testP,jetTerm,show j ≠ 0 by omega] using hh'
  rw [d.off ((jetVal_wh j n).mul (wh_cpList t)) e,map_zero]
lemma AlgebraQ.test_all (a : AlgebraQ S U) (d : DualW m S D)
    (L : FuncR) (hl : ∀ i : Cases m, L (testP D i)=0)
    (x : R) (hx : x ∈ Wt m) : L x = 0 := by
  obtain ⟨B,hB⟩ := (isUnit_iff_constantCoeff.mpr (ser_const.symm ▸ isUnit_one)).exists_right_inv
  let T : Submodule ℚ R :=
    { carrier := {x | ∀ l, L (D (repl S x * cpList l)) = 0}
      add_mem' := fun {x y} hx hy l ↦ by rw [map_add,add_mul,map_add,map_add,hx l,hy l,zero_add]
      zero_mem' := fun _ ↦ by rw [map_zero,zero_mul,map_zero,map_zero]
      smul_mem' := fun r x hx l ↦ by rw [map_smul,smul_mul_assoc,map_smul,map_smul,hx l,smul_zero] }
  have ht (i : ℕ) (y : R) (hy : y ∈ T) : y * coeff i B ∈ T := by
    intro l
    rw [map_mul (repl S),a.repl_b hB,mul_assoc]
    simpa only [cpList,prodL_cons] using hy (i::l)
  have ho : (1:R) ∈ T := by
    intro l
    obtain ⟨t,ht',e⟩ := cp_clean l
    rw [map_one,one_mul,← e]
    by_cases he : m = t.sum
    · have h := hl (some ⟨(0,0,0,t),ht',by simpa using he.symm,Or.inl ⟨rfl,rfl,rfl⟩⟩)
      simpa [testP,jetTerm] using h
    rw [d.off (wh_cpList t) he,map_zero]
  have hv := closed_products hB T ht x 1 ho []
  rw [mul_one,show cpList [] = 1 by rfl,mul_one,d.left,
    cutW,MvPolynomial.weightedHomogeneousComponent_of_mem hx,if_pos rfl] at hv
  exact hv
lemma AlgebraQ.test_one (a : AlgebraQ S U) (d : DualW m S D)
    (L : FuncR) (h : L (D (cpList (List.replicate m 1))) = 0) :
    L (testP D (none : Cases m)) = 0 := by
  rw [testP,← d.left]
  apply a.kill_one (L.comp D)
  simpa [cpList,prodL] using h
end MO362233Gauss
end
noncomputable section
namespace MO362233Gauss
open OMA.S_mo_362233 Function Set
open scoped Manifold ContDiff Topology
open PowerSeries
variable {A : Type} [CommRing A] [Algebra ℚ A]
lemma empty_mom : Mom (0 : ℕ → A) 0 1 1 := by
  have h := MvPolynomial.isWeightedHomogeneous_one ℚ wt
  refine ⟨h, ?_⟩
  intro l hl _
  cases l with
  | nil => simp [md_nil,prodL]
  | cons i l =>
    have hi := hl i (by simp)
    rw [prodL_cons,Pi.zero_apply,zero_mul,md_off h hl (by rw [List.sum_cons]; omega),zero_smul]
def cpSums (v : List (ℕ × A)) (i : ℕ) :=
  (v.map fun p ↦ (2*p.1+1) • p.2^(2*i)).sum
def cpTop (v : List (ℕ × A)) := (v.map fun p ↦ p.2^(2*p.1)).prod
lemma cp_moment (v : List (ℕ × A)) (hv : ∀ p ∈ v, p.2^(2*p.1+1) = 0) :
    Mom (cpSums v) (v.map Prod.fst).sum (cpList (v.map Prod.fst)) (cpTop v) := by
  induction v with
  | nil => exact empty_mom
  | cons p v ih =>
    have h := cp_mom (hv p (by simp))
    have hv := ih fun z hz ↦ hv z (List.mem_cons_of_mem _ hz)
    rw [List.map_cons,List.sum_cons,cpList,prodL_cons,← cpList]
    exact (h.add hv).congr fun k _ ↦ by simp [cpSums]
def jetSum (x s : A) (n j i : ℕ) : A :=
  let r := 2*j-(n+1)
  let c := n+2
  if j=0 then 0 else (r:ℚ) • x^(2*i) +
    ((-1:ℚ)^c * (2*i).choose c) • (s*x^(2*i-c))
def jetTop (x s : A) (n j : ℕ) : A :=
  if j=0 then 1 else s*x^(2*j-(n+1)-1)
def jetScale (n j : ℕ) : ℚ := if j=0 then 1 else knot (n+1)
lemma scale_ne (n j) : jetScale n j ≠ 0 := by
  unfold jetScale
  split
  · exact one_ne_zero
  exact knot_ne _
lemma jet_moment (x s : A) (n j : ℕ) (hj : j≠0 → n+1<j)
    (hx : j≠0 → s*s=0 ∧ x^(2*j-(n+1)) =
      ((↑(n+2):ℚ)⁻¹) • (s*x^(2*j-(n+1)-(n+2)))) :
    Mom (jetSum x s n j) j (jetTerm n j) (jetScale n j • jetTop x s n j) := by
  by_cases h : j=0
  · subst j
    simpa [jetTerm,jetScale,jetTop] using
      (empty_mom (A:=A)).congr (y:=jetSum x s n 0) (by simp [jetSum])
  rw [jetTerm,jetScale,jetTop,if_neg h,if_neg h,if_neg h,← smul_mul_assoc]
  refine JetData.mom (hj h) rfl (jetData_make (hx h).1 ?_ ?_)
  · simpa only [Nat.cast_succ] using (hx h).2
  intro i hi
  simp only [jetSum,if_neg h]
lemma test_rep {m : ℕ} {S U : R⟦X⟧} {D : R →ₗ[ℚ] R} (a : AlgebraQ S U)
    (d : DualW m S D) (i : Cases m) :
    ∃ (n j : ℕ) (l : List ℕ), posL l ∧ j+l.sum=m ∧
    (testK i=0 ∧ n=0 ∧ j=0 ∨ 0<testK i ∧ testK i≤n ∧ n+1<j) ∧
    (i=none → j=0 ∧ l=List.replicate m 1) ∧
    ∀ L : FuncR, L (D (jetTerm n j * cpList l)) = 0 → L (testP D i)=0 := by
  cases i with
  | none =>
    refine ⟨0,0,List.replicate m 1,?_,by simp [List.sum_replicate],
      .inl ⟨rfl,rfl,rfl⟩,fun _ ↦ ⟨rfl,rfl⟩,?_⟩
    · intro k hk
      rw [List.eq_of_mem_replicate hk]
      decide
    intro L h
    exact a.test_one d L (by simpa [jetTerm] using h)
  | some i =>
    exact ⟨_,_,_,i.property.1,i.property.2.1,i.property.2.2,by simp,fun L h ↦ h⟩
lemma detect_test [Algebra ℝ A] {D : R →ₗ[ℚ] R} {m n j : ℕ}
    (hj : j≠0 → n+1<j) (x s : A) (v : List (ℕ × A)) (hm : j+(v.map Prod.fst).sum=m)
    (hv : ∀ p ∈ v, p.2^(2*p.1+1) = 0)
    (hx : j≠0 → s*s=0 ∧ x^(2*j-(n+1)) =
      ((↑(n+2):ℚ)⁻¹) • (s*x^(2*j-(n+1)-(n+2))))
    (ht : jetTop x s n j * cpTop v ≠ 0) (L : FuncR)
    (he : Finsupp.linearCombination ℝ (prodL (jetSum x s n j + cpSums v))
      (probeL m D L) = 0) :
    L (D (jetTerm n j * cpList (v.map Prod.fst)))=0 := by
  subst m
  apply linear_detect D L ((jet_moment x s n j hj hx).add (cp_moment v hv)) _ he
  rw [smul_mul_assoc]
  exact smul_ne_zero (scale_ne _ _) ht
theorem algebra_main :∀ a : ℕ,
  let R := MvPolynomial ℕ ℚ
  let W := MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ ↦ i+1) (a+1)
  let B := MvPolynomial.weightedHomogeneousComponent (R:=ℚ) (fun i : ℕ ↦ i+1) (a+1)
  let S : R⟦X⟧ := PowerSeries.mk fun j ↦ Nat.casesOn j 1 MvPolynomial.X
  let q := Nat.rec (motive := fun _ ↦ R⟦X⟧) S fun n u ↦
    S * PowerSeries.mk fun j ↦ (2*(j : R) - ↑(n+1)) * coeff j u
  ∃ (N : Type) (_:Finite N) (k : N → ℕ) (b : N → Prop) (p : N → R)
    (L : (R →ₗ[ℚ] ℝ) →ₗ[ℝ] (List ℕ →₀ ℝ)),
    (∀ i, p i ∈ W) ∧ (∃ i, b i ∧ p i = B (MvPolynomial.X 0^(a+1))) ∧
    (∀ l : R →ₗ[ℚ] ℝ, (∀ i, l (p i)=0) → ∀ x ∈ W, l x=0) ∧
    (∀ h : ℕ, 0<h → ∀ l : R →ₗ[ℚ] ℝ, (∀ i, k i=h → l (p i)=0) →
      ∀ x ∈ Ideal.span {x | ∃ n j, h ≤ n ∧ n+1 < j ∧ x = coeff j (q n)}, l (B x)=0) ∧
    ∀ i, ∃ (n j : ℕ) (l : List ℕ), (∀ z ∈ l, 0 < z) ∧ j+l.sum = a+1 ∧
    (k i=0 ∧ n=0 ∧ j=0 ∨ 0<k i ∧ k i≤n ∧ n+1<j) ∧
    (b i → j=0 ∧ l=List.replicate (a+1) 1) ∧
    ∀ (A : Type) [CommRing A] [Algebra ℝ A] [Algebra ℚ A] (x s : A) (v : List (ℕ × A)),
    let r := 2*j-(n+1)
    let c := n+2
    let f := fun i : ℕ ↦ (if j=0 then 0 else (r:ℚ) • x^(2*i) +
      ((-1:ℚ)^c * (2*i).choose c) • (s*x^(2*i-c))) +
      (v.map fun p ↦ (2*p.1+1) • p.2^(2*i)).sum
    v.map Prod.fst = l → (∀ p ∈ v, p.2^(2*p.1+1) = 0) →
    (j≠0 → s*s=0 ∧ x^r = (c:ℚ)⁻¹ • (s*x^(r-c))) →
    (if j=0 then 1 else s*x^(r-1)) * (v.map fun p ↦ p.2^(2*p.1)).prod ≠ 0 →
    ∀ u, (∀ w ∈ (L u).support, (∀ z ∈ w, 0<z) ∧ w.sum=a+1) ∧
    (Finsupp.linearCombination ℝ (fun w : List ℕ ↦ (w.map f).prod) (L u) = 0 → u (p i) = 0) := by
  intro a
  obtain ⟨S,U,A⟩ := algebraQ_exists
  obtain ⟨D,h1,h2,h3⟩ := A.transfer (a+1)
  have d : DualW (a+1) S D := ⟨h1,h2,h3⟩
  refine ⟨Cases (a+1), inferInstance, testK, (·=none), testP D, probeL (a+1) D,
    d.test_mem, ⟨none,rfl,rfl⟩, A.test_all d, A.test_ideal d, ?_⟩
  intro i
  obtain ⟨n,j,l,hp,hs,hk,hb,hq⟩ := test_rep A d i
  refine ⟨n,j,l,hp,hs,hk,hb,?_⟩
  intro B _ _ _ x s v
  dsimp only
  intro e hv hx ht u
  subst l
  refine ⟨probe_support D u,fun he ↦ hq u ?_⟩
  exact detect_test (n:=n) (j:=j) (by omega) x s v hs hv hx ht u he
end MO362233Gauss
end

theorem OMA.solution : OMA.R_mo_362233_R1_H2_R1_H3_R1_H2_R1.H2 := MO362233Gauss.algebra_main
