import OMAReductions.R_mo_362233_R1_H2_R1
import Mathlib

namespace MO362233Top
open OMA.S_mo_362233

variable {X : Type}

/-- Pull back of a simplex along a map of vertices. -/
noncomputable def pl {m n : ℕ} (s : Simplex X n) (f : Fin (m + 1) → Fin (n + 1)) : Simplex X m :=
  s ∘ stdSimplex.map f

lemma pl_pl {l m n : ℕ} (s : Simplex X n) (f : Fin (m + 1) → Fin (n + 1))
    (e : Fin (l + 1) → Fin (m + 1)) : pl (pl s f) e = pl s (f ∘ e) := by
  funext x
  simp only [pl, Function.comp_apply]
  rw [← stdSimplex.map_comp_apply]

/-- Front face and back face. -/
def fr (p q : ℕ) (i : Fin (p + 1)) : Fin (p + q + 1) := ⟨i, by omega⟩
def bk (p q : ℕ) (i : Fin (q + 1)) : Fin (p + q + 1) := ⟨p + i, by omega⟩

noncomputable def cup {p q : ℕ} (u : Cochain X p) (v : Cochain X q) : Cochain X (p + q) :=
  fun s => u (pl s (fr p q)) * v (pl s (bk p q))

lemma sum_split (p q : ℕ) (F : ℕ → ℝ) :
    ∑ i : Fin (p + q + 1 + 1), F i = ∑ i : Fin (p + 1), F i + ∑ j : Fin (q + 1), F (p + 1 + j) := by
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range,
    Fin.sum_univ_eq_sum_range (fun j => F (p + 1 + j)), ← Finset.sum_range_add]
  congr 2; omega

/-- Leibniz rule for the Alexander-Whitney product. -/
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

/-- `SignatureZero` in terms of the middle form: it holds iff the form has a subspace equal to its
own orthogonal complement. Here `q` is any surjection from cocycles that computes cup products. -/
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

/-- Pull back along a vertex map with natural number values, clipped at the top vertex. -/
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

/-- The Steenrod product `u ∪₁ v` (for `v` of even degree). -/
noncomputable def cup1 {p q : ℕ} (n : ℕ) (u : Cochain X p) (v : Cochain X q) : Cochain X n :=
  fun s => ∑ i ∈ Finset.range p, (-1 : ℝ) ^ i *
    (u (ps s fun t => if t ≤ i then t else t + q - 1) * v (ps s fun t => i + t))

/-- `δ (u ∪₁ v) = v ∪ u - u ∪ v` for cocycles, `v` of positive even degree. -/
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
  -- one summand of `cup1`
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

/-- Barycentric subdivision. -/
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

/-- Push a chain forward along an affine map. -/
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

/-! ### Size of the simplices -/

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

/-! ### Small simplices -/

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

/-- Iterated subdivision and its homotopy. -/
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

/-- **Small simplices**: a cocycle that vanishes on small simplices is the coboundary of a cochain
that vanishes on small simplices. -/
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

/-! ### Operations on cochains -/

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

/-- Multiplication by the indicator of `A` at the first vertex. -/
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

/-! ### Germs -/

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- `c` vanishes near `x`. -/
def Van (c : Cochain X p) (x : X) : Prop :=
  ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ s, Continuous s → (∀ t, s t ∈ U) → c s = 0

/-- Cochains vanishing near every point of `O`. -/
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

/-- Cocycles on `O` with support in `S`. -/
noncomputable def Cy (O S : Set X) (p : ℕ) : Submodule ℝ (Cochain X p) := V (O \ S) ⊓ (V O).comap δ

/-- Coboundaries on `O` of cochains with support in `S`. -/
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

/-! ### From germs to genuine cocycles -/

theorem lift {S : Set X} (hS : IsClosed S) : ∀ {p : ℕ} {c : Cochain X p}, c ∈ Cy univ S p →
    ∃ c' : Cochain X p, Cocycle c' ∧ (∀ s, Continuous s → (∀ t, s t ∉ S) → c' s = 0) ∧
      c' - c ∈ Ex univ S p := by
  classical
  intro p c hc
  obtain ⟨hc1, hc2⟩ := hc
  -- a genuine cocycle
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

/-! ### Prism -/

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

/-- **Homotopy invariance with supports.** -/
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

/-- A cocycle on `Y × ℝ` is cohomologous to the pull back of its restriction to a slice. -/
lemma slice {K : Set Y} (hK : IsClosed K) {c : Cochain (Y × ℝ) p} (hc : c ∈ Cy univ (K ×ˢ univ) p)
    (t : ℝ) : c - pull (fun y => (y.1, t)) c ∈ Ex univ (K ×ˢ univ) p := by
  have := hom_map (F := fun y : (Y × ℝ) × ℝ => (y.1.1, t + y.2 * (y.1.2 - t))) (by fun_prop)
    (K := K ×ˢ univ) (hK.prod isClosed_univ) (fun y t h => ⟨h.1, trivial⟩) hc 0 1
  simp only [zero_mul, one_mul, add_zero, add_sub_cancel] at this
  exact this

/-- The same on `Y × I`, where `I` is an open set homeomorphic to `ℝ`. -/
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

/-- Extension of a coboundary from an open set. -/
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

/-! ### The Thom isomorphism for a trivial line -/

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

/-! ### Point classes -/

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

/-- Comparison of two products of one-dimensional classes. -/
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

/-- Same sign at `x` implies same indicator near `x`. -/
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

/-- If at each point off `S` some coordinates of `f` and `f'` have the same nonzero sign, then the
products are cohomologous. -/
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

/-- Coordinates with positive Jacobian give the same point class. -/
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

/-! ### Cohomology of `ℝ^n` with compact support -/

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

/-- Cohomology of `ℝ^n`. -/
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

/-- `H_c^q(ℝ^n)` is spanned by the point class. -/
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

/-- The integral on `ℝ^n`. -/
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

/-- Moving the point does not change the class with compact support. -/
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

/-! ### Cells and point classes in a manifold -/

section
variable [TopologicalSpace X]

lemma V_cut_int (A : Set X) (c : Cochain X p) : cut Aᶜ c ∈ V (interior A) :=
  V_sub (V_cut_compl Aᶜ c) fun x hx => by rwa [closure_compl, compl_compl]

/-- A cochain that is exact near its support is exact. -/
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

/-- An open set homeomorphic to `ℝ^n`. -/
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

/-- `w` represents the class of the point `x`. -/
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

/-- The three properties of top cohomology with compact support. -/
structure PA (n : ℕ) [ChartedSpace (E n) M] (O : Set M) : Prop where
  top : ∀ q, n < q → Cy univ O q ≤ Ex univ O q
  span : Cy univ O n ≤ Ex univ O n ⊔ Submodule.span ℝ {w | ∃ x ∈ O, Pt x w}
  ex : ∃ lam : Cochain M n →ₗ[ℝ] ℝ, (∀ c ∈ Ex univ O n, lam c = 0) ∧
    ∀ x ∈ O, ∀ w, Pt x w → lam w = 1

/-- A cell adapted to the orientation. -/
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

/-! ### Gluing -/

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

/-! ### Duality -/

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

/-! ### Disjoint unions -/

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

/-! ### The orientation functional -/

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

/-! ### Bredon's principle -/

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
  -- exhaustion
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

/-! ### Boxes in charts -/

variable [TopologicalSpace M] [ChartedSpace (E n) M]

def bo (l r : E n) : Set (E n) := {x | ∀ i, x i ∈ Ioo (l i) (r i)}

lemma bo_open (l r : E n) : IsOpen (bo l r) := by
  simp only [bo, setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)

/-- Boxes in the chart at `b`. -/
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

/-- **Bredon's principle** for manifolds. -/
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

/-- **Orientation and duality.** -/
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

/-- `L` equals its own orthogonal complement. -/
def Lagr {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
    (L : Submodule ℝ V) : Prop := ∀ x, x ∈ L ↔ ∀ y ∈ L, B x y = 0

variable {ι : Type*} [Fintype ι]

/-- Diagonal form. -/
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

/-- Lagrangian implies equal inertia indices. -/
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

/-- Equal inertia indices give a Lagrangian. -/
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

/-- Transport of a Lagrangian along an isometry. -/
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

/-- Sylvester normal form of a symmetric nondegenerate form. -/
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

/-- Division step: if `(r+1) V ⊕ N` and `N` have Lagrangians, then so does `V`. -/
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

/-- The boundary step: exactness `HW → HM → HWM` together with the adjunction of the pairings and
nondegeneracy of the pairing of `HW` and `HWM` on the right makes the image of `HW` Lagrangian. -/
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

/-- The fibering step: `N = N₊ ∪ N₋` over the two hemispheres. If classes vanishing on `N₊` come
from the relative group `HR`, the pairing of `HR` with `H(N₋)` is nondegenerate on the right, and
the restrictions to `N₊` and `N₋` have the same kernel, then this kernel is Lagrangian. -/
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

/-- A Lagrangian of `B ⊕ -C` is a Lagrangian of `B ⊕ C` after exchanging `C` with `-C`:
the property of having a Lagrangian does not see the sign of the form. -/
lemma Lagr.neg {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
    {L : Submodule ℝ V} (hL : Lagr B L) : Lagr (-B) L := by
  intro x
  rw [hL x]
  simp

end MO362233Lagr

namespace MO362233Lagr

/-- The part of a form that is orthogonal to nothing. -/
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

/-! ### Homotopies defined near a set -/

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

/-! ### Pushing along a function without critical points -/

noncomputable def cl (t : ℝ) : ℝ := max 0 (min 1 t)
lemma cl_c : Continuous cl := by unfold cl; fun_prop
lemma cl0 : cl 0 = 0 := by simp [cl]
lemma cl1 : cl 1 = 1 := by simp [cl]
lemma cl_nn (t : ℝ) : 0 ≤ cl t := le_max_left _ _
lemma cl_le (t : ℝ) : cl t ≤ 1 := max_le zero_le_one (min_le_left _ _)

variable [TopologicalSpace M]

/-- A local push at `x₀` inside `O`: it increases `g` and preserves `J`. -/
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

/-- Classes near a set without critical points are determined by the upper side. -/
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

/-- Exactness spreads downwards along `g`. -/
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

/-! ### The class of a level set -/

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

/-! ### Collars -/

/-- A topological collar of `j : X → W` in the level set `h = 0`. -/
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

/-- The collar in charts. -/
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
  -- the coordinates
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

/-- On a connected manifold the integral detects the top cohomology. -/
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

namespace MO362233Germ

open OMA.S_mo_362233 MO362233Top MO362233Small Topology Set

variable {W X Y T : Type} {p q m n k d : ℕ}

variable [TopologicalSpace W]

lemma LP_open {g : W → ℝ} {J : W → T} {O : Set W} {x₀ : W} (h : LP g J O x₀) :
    ∃ N, IsOpen N ∧ x₀ ∈ N ∧ ∀ x ∈ N, LP g J O x := by
  obtain ⟨β, R, h1, h2, h3, h4, h5⟩ := h
  exact ⟨{x | 0 < β x}, isOpen_lt continuous_const h1, h4, fun x hx => ⟨β, R, h1, h2, h3, hx, h5⟩⟩

variable [CompactSpace W] [T2Space W]

lemma LP_shrink {g g' : W → ℝ} {J : W → T} {O O' : Set W} {x₀ : W} (h : LP g J univ x₀)
    (hO : IsOpen O) (hx : x₀ ∈ O) (hOO : O ⊆ O') (hg : ∀ x ∈ O, g' x = g x) : LP g' J O' x₀ := by
  obtain ⟨β, R, h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  obtain ⟨u, v, hu, hv, h0u, h0v, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := x₀))
    (isCompact_singleton (x := (0 : ℝ))) (hO.preimage h2) (by
      rintro ⟨x, t⟩ ⟨hx', ht⟩
      rw [mem_preimage, show x = x₀ from hx', show t = 0 from ht, h5]; exact hx)
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  obtain ⟨A, hA1, hA2, hA3⟩ := exists_mem_nhds_isClosed_subset ((hu.inter hO).mem_nhds ⟨h0u rfl, hx⟩)
  obtain ⟨β₀, hβ1, hβ2, -, hβ3⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := x₀))
    (isOpen_interior (s := A)).isClosed_compl (disjoint_singleton_left.2 fun h =>
      h (mem_interior_iff_mem_nhds.2 hA1))
  let β' : W → ℝ := fun x => min (β x) (ε / 2 * β₀ x)
  have hb0 : ∀ x, 0 ≤ β' x := fun x => le_min (h3 x) (mul_nonneg (by positivity) (hβ3 x).1)
  have hbA : ∀ x ∉ A, β' x = 0 := fun x hx => by
    have : β₀ x = 0 := hβ2 fun h => hx (interior_subset h)
    simp only [β', this, mul_zero]; exact min_eq_right (h3 x)
  have hbε : ∀ x, β' x ≤ ε / 2 := fun x =>
    (min_le_right _ _).trans (mul_le_of_le_one_right (by positivity) (hβ3 x).2)
  let c : W → ℝ → ℝ := fun x s => max 0 (min (β' x) s)
  have hc : ∀ x s, 0 ≤ c x s ∧ c x s ≤ β' x := fun x s =>
    ⟨le_max_left _ _, max_le (hb0 x) (min_le_left _ _)⟩
  have hc0 : ∀ x ∉ A, ∀ s, c x s = 0 := fun x hx s => by
    have := hc x s; rw [hbA x hx] at this; exact le_antisymm this.2 this.1
  have hR : ∀ x ∈ O, ∀ s, R (x, c x s) ∈ O := fun x hx s => by
    by_cases hxA : x ∈ A
    · refine huv (show (x, c x s) ∈ u ×ˢ v from ⟨(hA3 hxA).1, hεv ?_⟩)
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (hc x s).1]
      linarith [(hc x s).2, hbε x]
    · rw [hc0 x hxA, h5]; exact hx
  have hβ'c : Continuous β' := by fun_prop
  refine ⟨β', fun z => R (z.1, c z.1 z.2), hβ'c, h2.comp (by fun_prop), hb0, ?_, fun x => ?_,
    fun x s h0 hs => ?_, fun x s => h7 _ _, fun x hx s => ?_⟩
  · have : β₀ x₀ = 1 := hβ1 rfl
    simp only [β', this, mul_one]; exact lt_min h4 (by positivity)
  · have : c x 0 = 0 := by simp only [c]; rw [min_eq_right (hb0 x), max_self]
    simp only [this, h5]
  · have h8 : c x s = s := by simp only [c]; rw [min_eq_right hs, max_eq_right h0]
    by_cases hx' : x ∈ O
    · have := hR x hx' s
      rw [h8] at this
      simp only [h8]
      rw [hg _ this, hg x hx', h6 x s h0 (hs.trans (min_le_left _ _))]
    · rw [hbA x fun h => hx' (hA3 h).2] at hs
      have h9 : s = 0 := le_antisymm hs h0
      simp only [h8]; rw [h9, h5, add_zero]
  · by_cases hxA : x ∈ A
    · exact hOO (hR x (hA3 hxA).2 s)
    · simp only [hc0 x hxA, h5]; exact hx

/-- A neighbourhood of a slice of the zero set contains a tube. -/
lemma tube {h : W → ℝ} (hh : Continuous h) {A G : Set W} (hA : IsClosed A) (hG : IsOpen G)
    (hAG : ∀ x ∈ A, h x = 0 → x ∈ G) : ∃ η > 0, ∀ x ∈ A, |h x| ≤ η → x ∈ G := by
  rcases (A ∩ Gᶜ).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x hx _ => by
      by_contra h1; exact (he ▸ (⟨hx, h1⟩ : x ∈ A ∩ Gᶜ) : x ∈ (∅ : Set W)).elim⟩
  · obtain ⟨x, hx, hx'⟩ := (hA.inter hG.isClosed_compl).isCompact.exists_isMinOn hne
      (f := fun x => |h x|) (by fun_prop)
    have h1 : 0 < |h x| := abs_pos.2 fun h0 => hx.2 (hAG x hx.1 h0)
    refine ⟨|h x| / 2, by positivity, fun y hy hy' => ?_⟩
    by_contra h2
    have : |h x| ≤ |h y| := hx' ⟨hy, h2⟩
    linarith

/-- Regular points of `h`. -/
def Rg (h : W → ℝ) (x : W) : Prop :=
  LP h (fun _ => ()) univ x ∧ LP (fun x => -h x) (fun _ => ()) univ x

lemma Rg_tube {h : W → ℝ} (hh : Continuous h) (hr : ∀ x, h x = 0 → Rg h x) :
    ∃ η > 0, ∀ x, |h x| ≤ η → Rg h x := by
  have : IsOpen {x | Rg h x} := isOpen_iff_forall_mem_open.2 fun x hx => by
    obtain ⟨N, hN, hx1, h1⟩ := LP_open hx.1
    obtain ⟨N', hN', hx2, h2⟩ := LP_open hx.2
    exact ⟨N ∩ N', fun y hy => ⟨h1 y hy.1, h2 y hy.2⟩, hN.inter hN', hx1, hx2⟩
  obtain ⟨η, hη, h1⟩ := tube hh isClosed_univ this fun x _ hx => hr x hx
  exact ⟨η, hη, fun x => h1 x trivial⟩

variable {h : W → ℝ}

lemma cut_h (hh : Continuous h) (u : Cochain W k) : cut (po h) u ∈ V {x | h x < 0} ∧
    u - cut (po h) u ∈ V {x | 0 < h x} :=
  ⟨V_one (isOpen_lt hh continuous_const) fun s hs => cut_zero (A := po h) (fun h1 =>
      lt_asymm (show 0 < h (s (vtx 0)) from h1) (hs (vtx 0))) u,
    V_one (isOpen_lt continuous_const hh) fun s hs => by
      rw [Pi.sub_apply, cut_one (A := po h) (hs _), sub_self]⟩

/-- If `θ ∪ u = δ w` near a part of the level set, then `u` is determined by `w` on both sides. -/
theorem inj0 (hh : Continuous h) {S G : Set W} (hS : IsClosed S) (hS0 : ∀ x ∈ S, h x = 0)
    (hr : ∀ x ∈ S, Rg h x) (hG : IsOpen G) (hSG : S ⊆ G) {u : Cochain W k} (hu : δ u ∈ V G) :
    ∃ η > 0, ∀ w : Cochain W k, cu (k + 1) (δ (chi (po h))) u - δ w ∈ V G →
      (w ∈ Ex (G ∩ {x | η < h x}) univ k → u - (cut (po h) u - w) ∈ Ex S univ k) ∧
      (w ∈ Ex (G ∩ {x | η < -h x}) univ k → cut (po h) u - w ∈ Ex S univ k) := by
  obtain ⟨η₁, h1, N₁, -, h2, -, h3⟩ := push_up hh hS (fun x hx => (hr x hx).1) hG hSG
    fun x hx => (hS0 x hx).ge
  obtain ⟨η₂, h1', N₂, -, h2', -, h3'⟩ := push_up hh.neg hS (fun x hx => (hr x hx).2) hG hSG
    fun x hx => by simp [hS0 x hx]
  refine ⟨min η₁ η₂, lt_min h1 h1', fun w hw => ?_⟩
  have h4 : δ (cut (po h) u - w) ∈ V G := by
    have := add_mem hw (V_cut (po h) hu)
    convert this using 1; rw [map_sub, δ_cut]; abel
  refine ⟨fun hw1 => Ex_sub h2 _ (h3 (by rw [map_sub]; exact sub_mem hu h4) ?_),
    fun hw1 => Ex_sub h2' _ (h3' h4 ?_)⟩
  · have h5 := V_le_Ex (G ∩ {x | η₁ < h x}) univ k (V_sub (cut_h hh u).2 fun x hx => h1.trans hx.2)
    have := add_mem h5 (Ex_sub (O := G ∩ {x | min η₁ η₂ < h x}) (O' := G ∩ {x | η₁ < h x})
      (fun x hx => ⟨hx.1, (min_le_left η₁ η₂).trans_lt (show η₁ < h x from hx.2)⟩) _ hw1)
    convert this using 1; abel
  · have h5 := V_le_Ex (G ∩ {x | η₂ < -h x}) univ k (V_sub (cut_h hh u).1 fun x hx => by
      have : η₂ < -h x := hx.2
      exact (by linarith : h x < 0))
    exact sub_mem h5 (Ex_sub (O := G ∩ {x | min η₁ η₂ < -h x}) (O' := G ∩ {x | η₂ < -h x})
      (fun x hx => ⟨hx.1, (min_le_right η₁ η₂).trans_lt (show η₂ < -h x from hx.2)⟩) _ hw1)

/-! ### The form on a closed and open part of the level set -/

/-- `A` cuts out a closed and open part of the level set. -/
structure Part (h : W → ℝ) (A : Set W) : Prop where
  hh : Continuous h
  cl : IsClosed A
  i : ∀ x ∈ A, h x = 0 → x ∈ interior A
  r : ∀ x, h x = 0 → Rg h x

abbrev LS (h : W → ℝ) (A : Set W) : Set W := {x | x ∈ A ∧ h x = 0}

variable {A : Set W} (H : Part h A)
include H

lemma Part.sc : IsClosed (LS h A) := H.cl.inter (isClosed_eq H.hh continuous_const)
lemma Part.off : θA h A ∈ V (univ \ LS h A) := θA_off H.hh H.cl
lemma Part.d0 : δ (θA h A) ∈ V univ := θA_δ H.hh H.cl H.i
lemma Part.si : LS h A ⊆ interior A := fun x hx => H.i x hx.1 hx.2

lemma Part.cuCy {v : Cochain W q} (hv : δ v ∈ V (LS h A)) {O : Set W} (hO : LS h A ⊆ O) :
    cu (q + 1) (θA h A) v ∈ Cy univ O (q + 1) := by
  refine ⟨V_cul (V_sub H.off fun x hx => ⟨trivial, fun h => hx.2 (hO h)⟩) _, ?_⟩
  change δ _ ∈ V univ
  rw [δ_cu (by omega)]
  exact add_mem (V_cul H.d0 _) (Submodule.smul_mem _ _ (V_sup (V_cur _ hv) (V_cul H.off _)))

lemma Part.cuEx {v : Cochain W q} (hv : v ∈ Ex (LS h A) univ q) :
    cu (q + 1) (θA h A) v ∈ Ex univ univ (q + 1) :=
  cu_Ex_r (by omega) hv H.d0 fun x _ => by
    by_cases h1 : x ∈ LS h A
    · exact Or.inr ⟨h1, fun h2 => absurd trivial h2⟩
    · exact Or.inl (H.off x ⟨trivial, h1⟩)

variable {lam : Cochain W n →ₗ[ℝ] ℝ} (hl : ∀ c ∈ Ex univ univ n, lam c = 0)
include hl

lemma Part.comm (hn : p + q + 1 = n) {c : Cochain W p} {v : Cochain W q} (hc : δ c ∈ V (LS h A))
    (hv : δ v ∈ V (LS h A)) : lam (cu n c (cu (q + 1) (θA h A) v)) =
      (-1) ^ p * lam (cu n (cu (p + 1) (θA h A) c) v) := by
  let χ : Cochain W 0 := chi (po h)
  let D : Cochain W p := cu p c χ - cu p χ c
  have hD : ∀ x, h x ≠ 0 → Van D x := fun x hx => by
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, Van (χ - γ • one) x := by
      rcases lt_or_gt_of_ne hx with h1 | h1
      · exact ⟨0, by rw [zero_smul, sub_zero]; exact chi_neg isOpen_univ H.hh.continuousOn trivial h1⟩
      · exact ⟨1, by rw [one_smul]; exact chi_pos isOpen_univ H.hh.continuousOn trivial h1⟩
    have := sub_mem (V_cur (n := p) c (V_pt.2 hγ)) (V_cul (n := p) (V_pt.2 hγ) c)
    refine V_pt.1 ?_
    convert this using 1
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, one_cu, cu_one, D]
    abel
  have h1 : cut A D ∈ V (univ \ LS h A) := fun x hx => by
    by_cases h1 : x ∈ A
    · exact V_pt.1 (V_cut _ (V_pt.2 (hD x fun h => hx.2 ⟨h1, h⟩)))
    · exact V_cut_compl A _ x (by rwa [H.cl.closure_eq])
  have h2 : δ (cut A D) - ((-1 : ℝ) ^ p • cu (p + 1) c (θA h A) - cu (p + 1) (θA h A) c) ∈ V univ := by
    refine V_sup (O := LS h A) ?_ (sub_mem (V_δ h1) (sub_mem (Submodule.smul_mem _ _ (V_cur _ H.off))
      (V_cul H.off _)))
    have h3 := V_sub (V_δ (V_cut_int A D)) H.si
    have h4 := V_sub (θA_in h A) H.si
    have h5 : δ (cut A D) = δ D - δ (cut Aᶜ D) := by
      rw [← map_sub]; congr 1; exact eq_sub_of_add_eq (cut_compl A D)
    have := sub_mem (add_mem (sub_mem (V_cul (n := p + 1) hc χ) (V_cur (n := p + 1) χ hc))
      (sub_mem (Submodule.smul_mem _ ((-1 : ℝ) ^ p) (V_cur (n := p + 1) c h4))
        (V_cul (n := p + 1) h4 c))) h3
    convert this using 1
    rw [h5]
    simp only [D, map_sub, LinearMap.sub_apply]
    rw [δ_cu (by omega), δ_cu (by omega)]
    simp only [χ, pow_zero, one_smul, smul_sub]
    abel
  have h3 := stokes hl (p := p) (q := q) (by omega) (cut A D) v
  rw [lam_V hl (V_sup (V_cur _ hv) (V_cul h1 _)), mul_zero] at h3
  have h4 := lam_V hl (V_cul (n := n) h2 v)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h4
  rw [h3, cu_assoc c (θA h A) v rfl (l := q + 1) (by omega) (by omega)] at h4
  have e : ((-1 : ℝ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; simp
  linear_combination (-(-1 : ℝ) ^ p) * h4 - lam (cu n c (cu (q + 1) (θA h A) v)) * e

theorem Part.rep (hD : ∀ O : Set W, IsOpen O → DU lam O) (hd : p + q = d) (hn : d + 1 = n)
    (f : Cochain W q →ₗ[ℝ] ℝ) (hf : ∀ v ∈ Ex (LS h A) univ q, f v = 0) : ∃ u : Cochain W p,
      δ u ∈ V (LS h A) ∧ ∀ v, δ v ∈ V (LS h A) → f v = lam (cu n (θA h A) (cu d u v)) := by
  obtain ⟨η₀, hη₀, hr⟩ := Rg_tube H.hh H.r
  let O := {x | |h x| < η₀} ∩ interior A
  have hO : IsOpen O := (isOpen_lt H.hh.abs continuous_const).inter isOpen_interior
  have hSO : LS h A ⊆ O := fun x hx => ⟨by rw [mem_setOf_eq, hx.2, abs_zero]; exact hη₀, H.si hx⟩
  have hθ0 : ∀ v : Cochain W q, cu (q + 1) (θA h A) v ∈ V {x | h x ≠ 0} := fun v =>
    V_cul (V_sub (O := {x | h x ≠ 0}) (O' := univ \ LS h A) H.off fun x hx =>
      ⟨trivial, fun h => hx h.2⟩) _
  have key : ∀ v ∈ (V (LS h A)).comap (δ : Cochain W q →ₗ[ℝ] _),
      cu (q + 1) (θA h A) v ∈ Ex univ O (q + 1) → f v = 0 := by
    intro v hv hv'
    refine hf v ?_
    obtain ⟨w, hw, hw'⟩ := mem_Ex.1 hv'
    have hδw : δ w ∈ V {x | h x ≠ 0} := by
      have := sub_mem (hθ0 v) (V_mono (subset_univ _) hw')
      rwa [sub_sub_cancel] at this
    obtain ⟨G₀, hG₀, h1, h2⟩ := V_open (c := δ v)
    obtain ⟨η, hη, h3⟩ := inj0 H.hh H.sc (fun x hx => hx.2) (fun x hx => hr x (by
      rw [hx.2, abs_zero]; exact hη₀.le)) (hG₀.inter isOpen_interior)
      (fun x hx => ⟨h2 x (hv x hx), H.si hx⟩) (V_mono inter_subset_left h1)
    have h4 := h3 w (by
      have := add_mem (V_mono (subset_univ _) hw')
        (V_cul (n := q + 1) (V_sub (θA_in h A) fun x (hx : x ∈ G₀ ∩ interior A) => hx.2) v)
      convert this using 1
      rw [map_sub, LinearMap.sub_apply]; abel)
    have side : ∀ g : W → ℝ, Continuous g → (∀ x, |g x| = |h x|) → (∀ x, |h x| ≤ η₀ →
        LP g (fun _ => ()) univ x) → w ∈ Ex {x | η ≤ g x} univ q := by
      intro g hg hgh hgr
      have h5 := spread hg (J := fun _ => ()) (S := {x | η ≤ g x}) (O := univ) (a := η) (c := η₀) (u := w)
        (isClosed_le continuous_const hg) (subset_univ _) (fun x hx y _ _ hxy => le_trans hx hxy)
        (fun x hx _ hx' => hgr x (by rw [← hgh, abs_of_nonneg (hη.le.trans hx)]; exact hx'))
        (V_sub hδw fun x hx h0 => by
          have := hgh x; rw [h0, abs_zero, abs_eq_zero] at this
          have h6 : η ≤ g x := hx; linarith)
        (V_le_Ex _ _ _ (V_sub hw fun x hx => ⟨trivial, fun hxO => by
          have h6 : |h x| < η₀ := hxO.1
          rw [← hgh] at h6
          exact absurd (le_abs_self (g x)) (not_le.2 (h6.trans hx.2))⟩))
      rwa [inter_self] at h5
    have h5 := (h4.1 (Ex_sub (O := {x | η ≤ h x}) (fun x hx => le_of_lt (show η < h x from hx.2)) _ (side h H.hh (fun _ => rfl)
      fun x hx => (hr x hx).1)))
    have h6 := (h4.2 (Ex_sub (O := {x | η ≤ -h x}) (fun x hx => le_of_lt (show η < -h x from hx.2)) _ (side (fun x => -h x) H.hh.neg
      (fun _ => abs_neg _) fun x hx => (hr x hx).2)))
    have := add_mem h5 h6
    rwa [sub_add_cancel] at this
  obtain ⟨μ, h1, h2⟩ := fac _ (cu (q + 1) (θA h A)) f _ key
  obtain ⟨c, hc, hc'⟩ := (hD O hO p (q + 1) (by omega)).2 μ h1
  have hcS : δ c ∈ V (LS h A) := V_mono hSO hc
  refine ⟨(-1 : ℝ) ^ p • c, by rw [map_smul]; exact Submodule.smul_mem _ _ hcS, fun v hv => ?_⟩
  rw [← h2 v hv, hc' _ (H.cuCy hv hSO), H.comm hl (by omega) hcS hv,
    cu_assoc (θA h A) c v (m := p + 1) (l := d) (by omega) (by omega) (by omega), map_smul,
    LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul]

lemma Part.ker (hD : ∀ O : Set W, IsOpen O → DU lam O) (hd : p + q = d) (hn : d + 1 = n)
    {v : Cochain W q} (hv : δ v ∈ V (LS h A)) (h0 : ∀ u : Cochain W p, δ u ∈ V (LS h A) →
      lam (cu n (θA h A) (cu d u v)) = 0) : v ∈ Ex (LS h A) univ q := by
  by_contra h1
  obtain ⟨f, h2, h3⟩ := fsep _ h1
  obtain ⟨u, hu, h4⟩ := H.rep hl hD hd hn f h2
  rw [h4 v hv, h0 u hu] at h3
  exact zero_ne_one h3

omit H [CompactSpace W] [T2Space W] hl in
/-- Graded symmetry of the cup product of germs. -/
lemma cup_symm {O : Set W} (hq : Even q) (hq0 : 0 < q) (hd : q + q = d) {u v : Cochain W q}
    (hu : δ u ∈ V O) (hv : δ v ∈ V O) : cu d v u - cu d u v ∈ Ex O univ d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨q + q - 1, by omega⟩
  refine Ex_open.2 ⟨cup1 m u v, fun x hx => ?_⟩
  obtain ⟨U, hU, hxU, h1⟩ := hu x hx
  obtain ⟨U', hU', hxU', h2⟩ := hv x hx
  refine ⟨U ∩ U', hU.inter hU', ⟨hxU, hxU'⟩, fun s hs hst => sub_eq_zero.2 ?_⟩
  exact (delta_cup1 (by omega) hq hq0 (fun f => h1 _ (continuous_ps hs f) fun t => (hst _).1)
    (fun f => h2 _ (continuous_ps hs f) fun t => (hst _).2)).symm

lemma Part.symm (hq : Even q) (hq0 : 0 < q) (hd : q + q = d) (hn : d + 1 = n) {u v : Cochain W q}
    (hu : δ u ∈ V (LS h A)) (hv : δ v ∈ V (LS h A)) :
    lam (cu n (θA h A) (cu d u v)) = lam (cu n (θA h A) (cu d v u)) := by
  subst hn
  have := hl _ (H.cuEx (cup_symm hq hq0 hd hu hv))
  rw [map_sub, map_sub, sub_eq_zero] at this
  exact this.symm

end MO362233Germ

namespace MO362233Germ

open OMA.S_mo_362233 MO362233Top MO362233Small MO362233Lagr Topology Set

variable {W F : Type} {p q m n k d : ℕ} [TopologicalSpace W]

/-! ### The Lagrangian of a fibered part -/

lemma fd_span {V : Type} [AddCommGroup V] [Module ℝ V] (V₁ : Submodule ℝ V)
    (_ : FiniteDimensional ℝ V₁) : ∃ (m : ℕ) (B : Fin m → V₁), ∀ v : V₁, ∃ c : Fin m → ℝ,
      v = ∑ i, c i • B i :=
  ⟨_, Module.finBasis ℝ V₁, fun v => ⟨_, ((Module.finBasis ℝ V₁).sum_repr v).symm⟩⟩

lemma fd_sep {V : Type} [AddCommGroup V] [Module ℝ V] (V₁ : Submodule ℝ V)
    (_ : FiniteDimensional ℝ V₁) (Λ : Submodule ℝ (Module.Dual ℝ V₁)) {φ : Module.Dual ℝ V₁}
    (h : φ ∉ Λ) : ∃ v : V₁, (∀ ψ ∈ Λ, ψ v = 0) ∧ φ v = 1 := by
  obtain ⟨f, h2, h3⟩ := fsep _ h
  have h4 : ∀ φ : Module.Dual ℝ V₁, f φ = φ ((Module.evalEquiv ℝ V₁).symm f) := fun φ =>
    (Module.apply_evalEquiv_symm_apply (R := ℝ) (M := V₁) φ f).symm
  exact ⟨_, fun ψ hψ => by rw [← h4]; exact h2 ψ hψ, by rw [← h4]; exact h3⟩

noncomputable abbrev VN (S : Set W) (q : ℕ) : Submodule ℝ (Cochain W q) := (V S).comap δ

noncomputable def Cf (lam : Cochain W n →ₗ[ℝ] ℝ) (h : W → ℝ) (A : Set W) (d q : ℕ) :
    LinearMap.BilinForm ℝ (VN (LS h A) q) :=
  LinearMap.mk₂ ℝ (fun u v => lam (cu n (θA h A) (cu d u.1 v.1)))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)

variable [CompactSpace W] [T2Space W] {h : W → ℝ} {A : Set W}
  {lam : Cochain W n →ₗ[ℝ] ℝ} (hl : ∀ c ∈ Ex univ univ n, lam c = 0)
  (hD : ∀ O : Set W, IsOpen O → DU lam O)

lemma Part.repr (H : Part h A) (hl : ∀ c ∈ Ex univ univ n, lam c = 0)
    (hD : ∀ O : Set W, IsOpen O → DU lam O) (hq : Even q) (hq0 : 0 < q) (hd : q + q = d)
    (hn : d + 1 = n) (f : VN (LS h A) q →ₗ[ℝ] ℝ)
    (hf : ∀ x, (∀ y, Cf lam h A d q x y = 0) → f x = 0) : ∃ u, ∀ v, f v = Cf lam h A d q u v := by
  obtain ⟨f', hf'⟩ := f.exists_extend
  have h1 : ∀ v (hv : v ∈ VN (LS h A) q), f' v = f ⟨v, hv⟩ := fun v hv =>
    LinearMap.congr_fun hf' ⟨v, hv⟩
  obtain ⟨u, hu, h2⟩ := H.rep hl hD hd hn f' fun v hv => by
    rw [h1 v (Ex_cy hv)]
    refine hf _ fun y => ?_
    subst hn
    exact hl _ (H.cuEx (cu_Ex_l (O' := LS h A) (by omega) hv y.2 fun x hx =>
      Or.inr ⟨hx, fun h => absurd trivial h⟩))
  exact ⟨⟨u, hu⟩, fun v => by rw [← h1 v.1 v.2, h2 v.1 v.2]; rfl⟩

lemma rnd {O : Set W} (hl : ∀ c ∈ Ex univ univ n, lam c = 0) (hD : DU lam O) (hn : p + q = n)
    {z : Cochain W q} (hz : z ∈ Cy univ O q) (h0 : ∀ c : Cochain W p, δ c ∈ V O → lam (cu n c z) = 0) :
    z ∈ Ex univ O q := by
  by_contra h1
  obtain ⟨f, h2, h3⟩ := fsep _ h1
  obtain ⟨c, hc, h4⟩ := (hD p q hn).2 f h2
  rw [h4 z hz, h0 c hc] at h3
  exact zero_ne_one h3

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : W → F}

/-- The part `A` of the level set is fibered over the unit sphere by `P`. -/
structure Fbr (h : W → ℝ) (A : Set W) (P : W → F) : Prop extends Part h A where
  cP : Continuous P
  n1 : ∀ x ∈ LS h A, ‖P x‖ = 1
  lp : ∀ b : F, ‖b‖ = 1 → ∀ x ∈ LS h A, P x ≠ b → P x ≠ -b →
    LP (fun y => (inner ℝ b (P y) : ℝ)) h (interior A) x
  b0 : ∃ b : F, ‖b‖ = 1
  b1 : ∀ b : F, ‖b‖ = 1 → ∃ b' : F, ‖b'‖ = 1 ∧ (inner ℝ b b' : ℝ) = 0

abbrev Sb (h : W → ℝ) (A : Set W) (P : W → F) (b : F) : Set W := LS h A ∩ {x | P x = b}

variable (H : Fbr h A P)
include H

lemma Fbr.spread {b : F} (hb : ‖b‖ = 1) {u : Cochain W q} (hu : δ u ∈ V (LS h A))
    (hub : u ∈ Ex (Sb h A P b) univ q) {a : ℝ} (ha : -1 < a) :
    u ∈ Ex (LS h A ∩ {x | a ≤ inner ℝ b (P x)}) univ q := by
  have hg : Continuous fun x => (inner ℝ b (P x) : ℝ) := continuous_const.inner H.cP
  obtain ⟨O', hO', h1, h2⟩ := Ex_nhd hub
  obtain ⟨c, hc1, hc⟩ : ∃ c < 1, ∀ x ∈ LS h A, c < inner ℝ b (P x) → x ∈ O' := by
    rcases (LS h A ∩ O'ᶜ).eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, fun x hx _ => by
        by_contra h3; exact (he ▸ (⟨hx, h3⟩ : x ∈ LS h A ∩ O'ᶜ) : x ∈ (∅ : Set W)).elim⟩
    · obtain ⟨x, hx, hx'⟩ := (H.sc.inter hO'.isClosed_compl).isCompact.exists_isMaxOn hne hg.continuousOn
      refine ⟨inner ℝ b (P x), ?_, fun y hy hy' => ?_⟩
      · refine lt_of_le_of_ne ((real_inner_le_norm _ _).trans (by rw [hb, H.n1 x hx.1, one_mul])) fun h3 => ?_
        exact hx.2 (h1 ⟨hx.1, ((inner_eq_one_iff_of_norm_eq_one hb (H.n1 x hx.1)).1 h3).symm⟩)
      · by_contra h3; exact absurd (hx' ⟨hy, h3⟩) (not_le.2 hy')
  refine MO362233Germ.spread hg (J := h) (O := interior A) (c := c) H.sc H.si
    (fun x hx y hy hxy _ => ⟨interior_subset hy, hxy.trans hx.2⟩) (fun x hx h3 h4 => ?_) hu
    (Ex_sub (O := O') (fun x hx => hc x hx.1 hx.2) _ h2)
  refine H.lp b hb x hx (fun h5 => ?_) fun h5 => ?_
  · rw [h5, real_inner_self_eq_norm_sq, hb] at h4; linarith
  · rw [h5, inner_neg_right, real_inner_self_eq_norm_sq, hb] at h3; linarith

lemma Fbr.any {b b' : F} (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) {u : Cochain W q} (hu : δ u ∈ V (LS h A))
    (hub : u ∈ Ex (Sb h A P b) univ q) : u ∈ Ex (Sb h A P b') univ q := by
  have key : ∀ {b b' : F}, ‖b‖ = 1 → u ∈ Ex (Sb h A P b) univ q → -1 < (inner ℝ b b' : ℝ) →
      u ∈ Ex (Sb h A P b') univ q := fun {b b'} hb hub h1 =>
    Ex_sub (O := LS h A ∩ {x | inner ℝ b b' ≤ (inner ℝ b (P x) : ℝ)}) (fun x hx => ⟨hx.1, by
      rw [mem_setOf_eq, show P x = b' from hx.2]⟩) _ (H.spread hb hu hub h1)
  by_cases h1 : -1 < (inner ℝ b b' : ℝ)
  · exact key hb hub h1
  · obtain ⟨b₁, h2, h3⟩ := H.b1 b hb
    have h4 : (inner ℝ b (-b') : ℝ) = 1 := by
      have := neg_le_of_abs_le ((abs_real_inner_le_norm b b').trans (by rw [hb, hb', one_mul]))
      rw [inner_neg_right]; linarith [not_lt.1 h1]
    have h5 : b = -b' := (inner_eq_one_iff_of_norm_eq_one hb (by rwa [norm_neg])).1 h4
    refine key h2 (key hb hub (by rw [h3]; norm_num)) ?_
    rw [show b' = -b by rw [h5, neg_neg], inner_neg_right, real_inner_comm, h3]; norm_num

lemma Fbr.iso {b : F} (hb : ‖b‖ = 1) (hq0 : 0 < q) (hd : q + q = d) {u v : Cochain W q}
    (hu : δ u ∈ V (LS h A)) (hv : δ v ∈ V (LS h A)) (hub : u ∈ Ex (Sb h A P b) univ q)
    (hvb : v ∈ Ex (Sb h A P b) univ q) : cu d u v ∈ Ex (LS h A) univ d := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hb' : ‖-b‖ = 1 := by rwa [norm_neg]
  obtain ⟨α, hα⟩ := Ex_open.1 (H.spread hb hu hub (a := 0) (by norm_num))
  obtain ⟨β, hβ⟩ := Ex_open.1 (H.spread hb' hv (H.any hb hb' hv hvb) (a := 0) (by norm_num))
  have h1 : cu d (u - δ α) (v - δ β) ∈ V (LS h A) := fun x hx => by
    rcases le_total 0 (inner ℝ b (P x) : ℝ) with h1 | h1
    · exact V_cul hα _ x ⟨hx, h1⟩
    · exact V_cur _ hβ x ⟨hx, by rw [mem_setOf_eq, inner_neg_left]; linarith⟩
  have h2 : ∀ γ : Cochain W k, δ γ ∈ Ex (LS h A) univ (k + 1) := fun γ => Ex_open.2 ⟨γ, by simp⟩
  have e : ∀ x ∈ LS h A, ∀ {r} (z : Cochain W r), Van z x ∨ x ∈ LS h A ∧ (x ∉ univ → x ∉ (univ : Set W)) :=
    fun x hx _ _ => Or.inr ⟨hx, fun h => h⟩
  have h3 := cu_Ex_l (m := d) (S := univ) hd.symm (h2 α) hv fun x hx => e x hx v
  have h4 := cu_Ex_r (m := d) (S := univ) hd.symm (h2 β) (z := u - δ α) (O' := LS h A) (by
    rw [map_sub, δδ, sub_zero]; exact hu) fun x hx => e x hx _
  have := add_mem (V_le_Ex _ univ _ h1) (add_mem h3 h4)
  convert this using 1
  simp only [map_sub, LinearMap.sub_apply]; abel

theorem Fbr.max {b : F} (hb : ‖b‖ = 1) (hl : ∀ c ∈ Ex univ univ n, lam c = 0)
    (hD : ∀ O : Set W, IsOpen O → DU lam O) (hq : Even q) (hq0 : 0 < q) (hd : q + q = d)
    (hn : d + 1 = n) (u : VN (LS h A) q)
    (h0 : ∀ v : VN (LS h A) q, v.1 ∈ Ex (Sb h A P b) univ q → Cf lam h A d q u v = 0) :
    u.1 ∈ Ex (Sb h A P b) univ q := by
  have hs : ∀ x y, Cf lam h A d q x y = Cf lam h A d q y x := fun x y => H.symm hl hq hq0 hd hn x.2 y.2
  have hb' : ‖-b‖ = 1 := by rwa [norm_neg]
  have hg : Continuous fun x => (inner ℝ b (P x) : ℝ) := continuous_const.inner H.cP
  obtain ⟨V₁, π, hf, p1, p2, p3⟩ := reduce (Cf lam h A d q) hs (H.repr hl hD hq hq0 hd hn)
  -- a tube on which everything is a cocycle
  obtain ⟨Gu, hGu, hu1, hu2⟩ := V_open (c := δ u.1)
  have hGbo : IsOpen {x | (inner ℝ b (P x) : ℝ) < 0} := isOpen_lt hg continuous_const
  obtain ⟨η₁, hη₁, hi⟩ := inj0 H.hh (S := Sb h A P (-b))
    (G := Gu ∩ interior A ∩ {x | (inner ℝ b (P x) : ℝ) < 0})
    (H.sc.inter (isClosed_eq H.cP continuous_const)) (fun x hx => hx.1.2) (fun x hx => H.r x hx.1.2)
    ((hGu.inter isOpen_interior).inter hGbo) (fun x hx => ⟨⟨hu2 x (u.2 x hx.1), H.si hx.1⟩, by
      rw [mem_setOf_eq, show P x = -b from hx.2, inner_neg_right, real_inner_self_eq_norm_sq, hb]
      norm_num⟩) (u := u.1) (V_mono (inter_subset_left.trans inter_subset_left) hu1)
  obtain ⟨G₁, hG₁, hSG₁, hV₁⟩ : ∃ G₁, IsOpen G₁ ∧ LS h A ⊆ G₁ ∧ ∀ v : V₁, δ v.1.1 ∈ V G₁ := by
    obtain ⟨m, B, hB⟩ := fd_span V₁ hf
    choose G g1 g2 g3 using fun i => V_open (c := δ (B i).1.1)
    refine ⟨⋂ i, G i, isOpen_iInter_of_finite g1, fun x hx => mem_iInter.2 fun i =>
      g3 i x ((B i).1.2 x hx), fun v => ?_⟩
    obtain ⟨c, hc⟩ := hB v
    have h1 : v.1.1 = ∑ i, c i • (B i).1.1 := by rw [hc]; simp
    rw [h1, map_sum]
    exact sum_mem fun i _ => by
      rw [map_smul]; exact Submodule.smul_mem _ _ (V_mono (iInter_subset G i) (g2 i))
  obtain ⟨η₂, hη₂, ht⟩ := tube H.hh H.cl (hG₁.inter isOpen_interior) fun x hx hx' =>
    ⟨hSG₁ ⟨hx, hx'⟩, H.i x hx hx'⟩
  obtain ⟨η₀, hη₀, hr⟩ := Rg_tube H.hh H.r
  let η := min η₁ (min η₂ η₀)
  have hη : 0 < η := lt_min hη₁ (lt_min hη₂ hη₀)
  have e1 : η ≤ η₁ := min_le_left _ _
  have e2 : η ≤ η₂ := (min_le_right _ _).trans (min_le_left _ _)
  have e0 : η ≤ η₀ := (min_le_right _ _).trans (min_le_right _ _)
  let O₁ := {x | |h x| < η} ∩ interior A
  have hO₁ : IsOpen O₁ := (isOpen_lt H.hh.abs continuous_const).inter isOpen_interior
  have hSO₁ : LS h A ⊆ O₁ := fun x hx => ⟨by rw [mem_setOf_eq, hx.2, abs_zero]; exact hη, H.si hx⟩
  have hOG : O₁ ⊆ G₁ := fun x hx => (ht x (interior_subset hx.2) (hx.1.le.trans e2)).1
  let O := {x | |h x| < η / 2} ∩ interior A ∩ {x | (0 : ℝ) < inner ℝ b (P x)}
  have hO : IsOpen O := ((isOpen_lt H.hh.abs continuous_const).inter isOpen_interior).inter
    (isOpen_lt continuous_const hg)
  have hOO : O ⊆ O₁ := fun x hx => ⟨(show |h x| < η / 2 from hx.1.1).trans (half_lt_self hη), hx.1.2⟩
  have hbO : Sb h A P b ⊆ O := fun x hx => ⟨⟨by rw [mem_setOf_eq, hx.1.2, abs_zero]; positivity, H.si hx.1⟩, by
    rw [mem_setOf_eq, show P x = b from hx.2, real_inner_self_eq_norm_sq, hb]; norm_num⟩
  -- the functional of `u` is given by a class supported in `O`
  let Tz : Cy univ O (q + 1) →ₗ[ℝ] Module.Dual ℝ V₁ := LinearMap.mk₂ ℝ
    (fun z v => lam (cu n v.1.1 z.1)) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  obtain ⟨z, hz⟩ : (Cf lam h A d q u ∘ₗ V₁.subtype) ∈ LinearMap.range Tz := by
    by_contra h1
    obtain ⟨v, h2, h3⟩ := fd_sep V₁ hf _ h1
    have h5 : v.1.1 ∈ Ex O univ q := (hD O hO q (q + 1) (by omega)).1 _
      (V_mono (hOO.trans hOG) (hV₁ v)) fun z hz => by
        exact h2 _ ⟨⟨z, hz⟩, rfl⟩
    exact zero_ne_one ((h0 v.1 (Ex_sub hbO _ h5)).symm.trans h3)
  have hz' : ∀ v : V₁, lam (cu n v.1.1 z.1) = Cf lam h A d q u v.1 := fun v => LinearMap.congr_fun hz v
  have hθu := H.cuCy u.2 hSO₁
  have hzO₁ : z.1 ∈ Cy univ O₁ (q + 1) :=
    ⟨V_sub z.2.1 fun x hx => ⟨trivial, fun h => hx.2 (hOO h)⟩, z.2.2⟩
  have key : cu (q + 1) (θA h A) u.1 - z.1 ∈ Ex univ O₁ (q + 1) := by
    refine rnd hl (hD O₁ hO₁) (p := q) (by omega) (sub_mem hθu hzO₁) fun c hc => ?_
    let c' : VN (LS h A) q := ⟨c, V_mono hSO₁ hc⟩
    have k1 : ∀ y, Cf lam h A d q (c' - (π c').1) y = 0 := fun y => by
      rw [map_sub, LinearMap.sub_apply, p2, sub_self]
    have k2 : (c' - (π c').1).1 ∈ Ex (LS h A) univ q := H.ker hl hD hd hn (c' - (π c').1).2
      fun w hw => (hs ⟨w, hw⟩ _).trans (k1 _)
    have k3 : (c' - (π c').1).1 ∈ Ex O univ q := by
      obtain ⟨O', hO', h1, h2⟩ := Ex_nhd k2
      obtain ⟨a, ha, h3⟩ := tube H.hh H.cl hO' fun x hx hx' => h1 ⟨hx, hx'⟩
      have h4 := MO362233Germ.spread (g := fun x => -|h x|) H.hh.abs.neg (J := fun _ => ())
        (S := A ∩ {x | |h x| ≤ η / 2}) (O := interior A) (a := -(η / 2)) (c := -a)
        (H.cl.inter (isClosed_le H.hh.abs continuous_const))
        (fun x hx => (ht x hx.1 (hx.2.trans (by linarith))).2)
        (fun x hx y hy _ hxy => ⟨interior_subset hy, (neg_le_neg_iff.1 hxy).trans hx.2⟩)
        (fun x hx _ hxa => by
          have h5 : a ≤ |h x| := neg_le_neg_iff.1 hxa
          have h6 := hr x (hx.2.trans (by linarith))
          have h7 := (ht x hx.1 (hx.2.trans (by linarith))).2
          rcases lt_trichotomy (h x) 0 with h8 | h8 | h8
          · exact LP_shrink h6.1 (isOpen_interior.inter (isOpen_lt H.hh continuous_const)) ⟨h7, h8⟩
              inter_subset_left fun y hy => by rw [abs_of_neg hy.2, neg_neg]
          · rw [h8, abs_zero] at h5; linarith
          · exact LP_shrink h6.2 (isOpen_interior.inter (isOpen_lt continuous_const H.hh)) ⟨h7, h8⟩
              inter_subset_left fun y hy => by rw [abs_of_pos hy.2]) (u := (c' - (π c').1).1) (by
          have h9 : ∀ x ∈ A ∩ {x | |h x| ≤ η / 2}, x ∈ O₁ ∧ x ∈ G₁ := fun x hx => by
            have h10 := ht x hx.1 (hx.2.trans (by linarith))
            exact ⟨⟨lt_of_le_of_lt hx.2 (half_lt_self hη), h10.2⟩, h10.1⟩
          have := sub_mem (V_mono (fun x hx => (h9 x hx).1) hc) (V_mono (fun x hx => (h9 x hx).2) (hV₁ (π c')))
          rw [← map_sub] at this; exact this)
        (Ex_sub (O := O') (fun x hx => h3 x hx.1.1 (neg_lt_neg_iff.1 hx.2).le) _ h2)
      exact Ex_sub (O := A ∩ {x | |h x| ≤ η / 2} ∩ {x | -(η / 2) ≤ -|h x|}) (fun x hx => by
        have h5 : |h x| < η / 2 := hx.1.1
        exact ⟨⟨interior_subset hx.1.2, h5.le⟩, neg_le_neg h5.le⟩) _ h4
    have k4 := lam_Exl hl (p := q) (q := q + 1) (by omega) k3 z.2
    have k5 : lam (cu n c (cu (q + 1) (θA h A) u.1)) = Cf lam h A d q u c' := by
      rw [H.comm hl (by omega) c'.2 u.2, hq.neg_one_pow, one_mul, cu_assoc (θA h A) c u.1 (l := d)
        (by omega) (by omega) (by omega), hs]
      rfl
    have k6 : Cf lam h A d q u c' = Cf lam h A d q u (π c') := by rw [hs, ← p2, hs]
    have k7 : (c' - (π c').1).1 = c - (π c').1.1 := rfl
    rw [k7, map_sub, LinearMap.sub_apply, map_sub, hz'] at k4
    rw [map_sub, map_sub, k5, k6]; linarith
  obtain ⟨w, hw, hw'⟩ := mem_Ex.1 key
  have h1 := hi w (by
    have h2 := V_cul (n := q + 1) (V_sub (θA_in h A) fun x
      (hx : x ∈ Gu ∩ interior A ∩ {x | (inner ℝ b (P x) : ℝ) < 0}) => hx.1.2) u.1
    have h3 : z.1 ∈ V (Gu ∩ interior A ∩ {x | (inner ℝ b (P x) : ℝ) < 0}) :=
      V_sub z.2.1 fun x hx => ⟨trivial, fun h => lt_asymm (show (inner ℝ b (P x) : ℝ) < 0 from hx.2) h.2⟩
    have := add_mem (add_mem h2 (V_mono (subset_univ _) hw')) h3
    convert this using 1
    rw [map_sub, LinearMap.sub_apply]; abel)
  have h2 : ∀ x, η₁ < |h x| → x ∉ O₁ := fun x hx hx' =>
    absurd ((show |h x| < η from hx'.1).trans_le e1) (not_lt.2 hx.le)
  have h3 := h1.1 (V_le_Ex _ _ _ (V_sub hw fun x hx => ⟨trivial, h2 x (lt_of_lt_of_le
    (show η₁ < h x from hx.2) (le_abs_self _))⟩))
  have h4 := h1.2 (V_le_Ex _ _ _ (V_sub hw fun x hx => ⟨trivial, h2 x (lt_of_lt_of_le
    (show η₁ < -h x from hx.2) (neg_le_abs _))⟩))
  have h5 := add_mem h3 h4
  rw [sub_add_cancel] at h5
  have := H.any hb' hb u.2 h5
  exact this

theorem Fbr.lagr (hl : ∀ c ∈ Ex univ univ n, lam c = 0)
    (hD : ∀ O : Set W, IsOpen O → DU lam O) (hq : Even q) (hq0 : 0 < q) (hd : q + q = d)
    (hn : d + 1 = n) : ∃ LN : Submodule ℝ (VN (LS h A) q),
      ∀ x, x ∈ LN ↔ ∀ y ∈ LN, Cf lam h A d q x y = 0 := by
  obtain ⟨b, hb⟩ := H.b0
  refine ⟨(Ex (Sb h A P b) univ q).comap (VN (LS h A) q).subtype, fun x => ⟨fun hx y hy => ?_, fun hx =>
    H.max hb hl hD hq hq0 hd hn x hx⟩⟩
  subst hn
  exact hl _ (H.cuEx (H.iso hb hq0 hd x.2 y.2 hx hy))
end MO362233Germ

namespace MO362233Germ

open OMA.S_mo_362233 MO362233Top MO362233Small MO362233Lagr Topology Set
open scoped Manifold ContDiff

variable {W X : Type} {p q m n k d r : ℕ}

section
variable [TopologicalSpace X]

/-- Genuine cocycles. -/
def ZC (X : Type) [TopologicalSpace X] (q : ℕ) : Submodule ℝ (Cochain X q) where
  carrier := {c | Cocycle c}
  add_mem' {a b} ha hb s hs := by
    change δ (a + b) s = 0
    rw [map_add, Pi.add_apply]
    exact (congrArg₂ (· + ·) (ha s hs) (hb s hs)).trans (add_zero _)
  zero_mem' s _ := by change δ (0 : Cochain X q) s = 0; rw [map_zero]; rfl
  smul_mem' a b hb s hs := by
    change δ (a • b) s = 0
    rw [map_smul, Pi.smul_apply, show δ b s = 0 from hb s hs, smul_zero]

lemma ZC_V {c : Cochain X q} (h : c ∈ ZC X q) : δ c ∈ V univ := fun _ _ =>
  ⟨univ, isOpen_univ, trivial, fun s hs _ => h s hs⟩

lemma ZC_lift {c : Cochain X q} (h : δ c ∈ V univ) : ∃ c' ∈ ZC X q, c' - c ∈ Ex univ univ q := by
  obtain ⟨c', h1, -, h2⟩ := lift isClosed_univ (Cy_open.2 h)
  exact ⟨c', h1, h2⟩

variable {lX : Cochain X d →ₗ[ℝ] ℝ} (hX : ∀ c ∈ Ex univ univ d, lX c = 0)
include hX

lemma lX_congr (hd : q + q = d) {a a' b b' : Cochain X q} (ha : δ a ∈ V univ) (hb' : δ b' ∈ V univ)
    (h1 : a - a' ∈ Ex univ univ q) (h2 : b - b' ∈ Ex univ univ q) :
    lX (cu d a b) = lX (cu d a' b') := by
  have e1 := lam_Exr hX hd ha h2
  have e2 := lam_Exl hX hd h1 (Cy_open.2 hb')
  rw [map_sub, map_sub, sub_eq_zero] at e1
  rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at e2
  exact e1.trans e2

omit hX in
noncomputable def BX (lX : Cochain X d →ₗ[ℝ] ℝ) (q : ℕ) : LinearMap.BilinForm ℝ (ZC X q) :=
  LinearMap.mk₂ ℝ (fun u v => lX (cu d u.1 v.1))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)

lemma BX_symm (hq : Even q) (hq0 : 0 < q) (hd : q + q = d) (u v : ZC X q) :
    BX lX q u v = BX lX q v u := by
  have := hX _ (cup_symm hq hq0 hd (ZC_V u.2) (ZC_V v.2))
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

lemma BX_repr (hD : DU lX univ) (hd : q + q = d) (f : ZC X q →ₗ[ℝ] ℝ)
    (hf : ∀ x, (∀ y, BX lX q x y = 0) → f x = 0) : ∃ u, ∀ v, f v = BX lX q u v := by
  obtain ⟨f', hf'⟩ := f.exists_extend
  have h1 : ∀ v (hv : v ∈ ZC X q), f' v = f ⟨v, hv⟩ := fun v hv => LinearMap.congr_fun hf' ⟨v, hv⟩
  obtain ⟨μ, h2, h3⟩ := fac (ZC X q) LinearMap.id f' (Ex univ univ q) fun v hv hv' => by
    rw [h1 v hv]
    exact hf _ fun y => lam_Exl hX hd hv' (Cy_open.2 (ZC_V y.2))
  obtain ⟨c, hc, h4⟩ := (hD q q hd).2 μ h2
  obtain ⟨c', hc', h5⟩ := ZC_lift hc
  refine ⟨⟨c', hc'⟩, fun v => ?_⟩
  rw [← h1 v.1 v.2, ← h3 v.1 v.2, LinearMap.id_apply, h4 _ (Cy_open.2 (ZC_V v.2))]
  exact (lX_congr hX hd (ZC_V hc') (ZC_V v.2) h5 (by rw [sub_self]; exact zero_mem _)).symm

end

/-- Germs along disjoint closed sets can be glued. -/
lemma glueF [TopologicalSpace W] [NormalSpace W] {ι : Type} (F : Finset ι) (S : ι → Set W)
    (hS : ∀ i, IsClosed (S i)) (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (c : ι → Cochain W p) :
    ∃ c', ∀ i ∈ F, c' - c i ∈ V (S i) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => by simp at h⟩
  | insert i F hi ih =>
    obtain ⟨c₁, h1⟩ := ih
    obtain ⟨U, V', hU, hV, hSU, hSV, hUV⟩ := normal_separation
      (isClosed_biUnion_finset fun j (_ : j ∈ F) => hS j) (hS i) (by
        rw [disjoint_iUnion₂_left]; exact fun j hj => hd j i (by rintro rfl; exact hi hj))
    have e1 : ∀ (O : Set W), IsOpen O → ∀ c : Cochain W p, cut O c - c ∈ V O := fun O hO c => by
      have := neg_mem (V_cut_int O c)
      rw [hO.interior_eq] at this
      convert this using 1
      nth_rw 2 [← cut_compl O c]; abel
    refine ⟨cut U c₁ + cut V' (c i), fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · have h2 := V_sub (V_cut_compl U c₁) fun x (hx : x ∈ S j) h =>
        ((hUV.closure_left hV).le_bot ⟨h, hSV hx⟩)
      have := add_mem h2 (V_mono hSV (e1 V' hV (c j)))
      convert this using 1; abel
    · have hjU : S j ⊆ U := (subset_biUnion_of_mem (u := fun j => S j) hj).trans hSU
      have h2 := V_sub (V_cut_compl V' (c i)) fun x (hx : x ∈ S j) h =>
        ((hUV.closure_right hU).le_bot ⟨hjU hx, h⟩)
      have := add_mem (add_mem h2 (V_mono hjU (e1 U hU c₁))) (h1 j hj)
      convert this using 1; abel


section
variable [TopologicalSpace W] [CompactSpace W] [T2Space W] [ChartedSpace (E (d + 1)) W]
  [IsManifold 𝓘(ℝ, E (d + 1)) ∞ W] [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace (E d) X] [IsManifold 𝓘(ℝ, E d) ∞ X]

theorem cancel_lagr (hq : Even q) (hq0 : 0 < q)
    (hd : q + q = d) {h : W → ℝ} (hh : Continuous h) (hr : ∀ x, h x = 0 → Rg h x)
    {e : Fin (r + 1) → ℝ × X → W} (hc : ∀ i, PositiveCollar (d := d) h (e i))
    (hi : Function.Injective fun z : Fin (r + 1) × X => e z.1 (0, z.2))
    {A : Set W} (HS : Part h A)
    (hSe : ∀ y, h y = 0 → (y ∈ LS h A ↔ ¬ ∃ i x, e i (0, x) = y))
    {lW : Cochain W (d + 1) →ₗ[ℝ] ℝ} (hW : ∀ c ∈ Ex univ univ (d + 1), lW c = 0)
    (hW' : ∀ x w, Pt x w → lW w = 1) (hD : ∀ O, IsOpen O → DU lW O)
    (hN : ∃ LN, Lagr (Cf lW h A d q) LN)
    {lX : Cochain X d →ₗ[ℝ] ℝ} (hX : ∀ c ∈ Ex univ univ d, lX c = 0) (hX' : ∀ x w, Pt x w → lX w = 1)
    (hDX : DU lX univ) (hPX : PA d (univ : Set X)) :
    ∃ LV : Submodule ℝ (ZC X q), ∀ x, x ∈ LV ↔ ∀ y ∈ LV, BX lX q x y = 0 := by
  classical
  have hS := HS.sc
  have hinj : ∀ i, Function.Injective fun x => e i (0, x) := fun i x y hxy =>
    congrArg Prod.snd (hi (a₁ := (i, x)) (a₂ := (i, y)) hxy)
  choose ρ C ε Hc using fun i => col_ex (hc i) (hinj i)
  let j : Fin (r + 1) → X → W := fun i x => e i (0, x)
  have hj : ∀ i, Continuous (j i) := fun i => (Hc i).ce.comp (by fun_prop)
  let R : Fin (r + 1) → Set W := fun i => range (j i)
  have hR : ∀ i, IsClosed (R i) := fun i => (isCompact_range (hj i)).isClosed
  have hRC : ∀ i, ∀ y ∈ C i, h y = 0 → y ∈ R i := fun i y hy h0 => ⟨ρ i y, (Hc i).jr hy h0⟩
  have hR0 : ∀ i, ∀ y ∈ R i, h y = 0 ∧ y ∈ C i := by
    rintro i _ ⟨x, rfl⟩; exact ⟨((Hc i).j x).1, ((Hc i).j x).2.1⟩
  choose A' hA1 hA2 hA3 using fun i => normal_exists_closure_subset (hR i) (Hc i).op
    fun y hy => (hR0 i y hy).2
  let B : Fin (r + 1) → Set W := fun i => closure (A' i)
  have hBi : ∀ i, R i ⊆ interior (B i) := fun i => (hA2 i).trans (interior_maximal subset_closure (hA1 i))
  have hBS : ∀ i, LS h (B i) = R i := fun i => Subset.antisymm (fun y hy => hRC i y (hA3 i hy.1) hy.2)
    fun y hy => ⟨interior_subset (hBi i hy), (hR0 i y hy).1⟩
  have HB : ∀ i, Part h (B i) := fun i => ⟨hh, isClosed_closure, fun x hx h0 => hBi i (by
    rw [← hBS i]; exact ⟨hx, h0⟩), hr⟩
  have HU : Part h (univ : Set W) := ⟨hh, isClosed_univ, fun x _ _ => by rw [interior_univ]; trivial, hr⟩
  have hcov : ∀ y, h y = 0 → y ∈ LS h A ∨ ∃ i, y ∈ R i := fun y hy => by
    by_cases h1 : y ∈ LS h A
    · exact Or.inl h1
    · obtain ⟨i, x, h2⟩ := not_not.1 (mt (hSe y hy).2 h1)
      exact Or.inr ⟨i, x, h2⟩
  have hdS : ∀ i, Disjoint (LS h A) (R i) := fun i => disjoint_left.2 fun y hy hy' => by
    obtain ⟨x, hx⟩ := hy'
    exact (hSe y hy.2).1 hy ⟨i, x, hx⟩
  have hdd : ∀ i i', i ≠ i' → Disjoint (R i) (R i') := fun i i' hii => disjoint_left.2 fun y hy hy' => by
    obtain ⟨x, hx⟩ := hy
    obtain ⟨x', hx'⟩ := hy'
    exact hii (congrArg Prod.fst (hi (a₁ := (i, x)) (a₂ := (i', x')) (hx.trans hx'.symm)))
  let Z0 : Set W := LS h univ
  have hSZ : LS h A ⊆ Z0 := fun x hx => ⟨trivial, hx.2⟩
  have hRZ : ∀ i, R i ⊆ Z0 := fun i x hx => ⟨trivial, (hR0 i x hx).1⟩
  have hjZ : ∀ i x, j i x ∈ Z0 := fun i x => hRZ i ⟨x, rfl⟩
  -- decomposition of the class of the level set
  have hdec : θA h univ - (∑ i, θA h (B i) + θA h A) ∈ V univ := by
    intro y _
    have i1 : ∀ {K : Set W}, y ∈ interior K → θA h univ - θA h K ∈ V {y} := fun {K} hy => by
      have h1 : δ (chi (po h)) - θA h K ∈ V {y} := V_mono (singleton_subset_iff.2 hy) (θA_in h K)
      have h2 : δ (chi (po h)) - θA h univ ∈ V {y} :=
        V_mono (singleton_subset_iff.2 (by rw [interior_univ]; trivial)) (θA_in h univ)
      have := sub_mem h1 h2
      rwa [sub_sub_sub_cancel_left] at this
    have i2 : ∀ i, y ∉ R i → θA h (B i) ∈ V {y} := fun i hy =>
      V_pt.2 ((HB i).off y ⟨trivial, by rw [hBS i]; exact hy⟩)
    have i3 : y ∉ LS h A → θA h A ∈ V {y} := fun hy => V_pt.2 (HS.off y ⟨trivial, hy⟩)
    refine V_pt.1 ?_
    by_cases h0 : h y = 0
    · rcases hcov y h0 with hy | ⟨i, hy⟩
      · have := sub_mem (i1 (HS.si hy)) (sum_mem fun i (_ : i ∈ Finset.univ) =>
          i2 i fun h' => (hdS i).le_bot ⟨hy, h'⟩)
        convert this using 1; abel
      · have := sub_mem (sub_mem (i1 (hBi i hy)) (i3 fun h' => (hdS i).le_bot ⟨h', hy⟩))
          (sum_mem fun i' (hi' : i' ∈ Finset.univ.erase i) =>
            i2 i' fun h' => (hdd i' i (Finset.ne_of_mem_erase hi')).le_bot ⟨h', hy⟩)
        convert this using 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; abel
    · exact sub_mem (V_pt.2 (HU.off y ⟨trivial, fun h => h0 h.2⟩)) (add_mem (sum_mem fun i _ =>
        i2 i fun h => h0 (hR0 i y h).1) (i3 fun h => h0 h.2))
  have hcuδ : ∀ {O : Set W} {u v : Cochain W q}, δ u ∈ V O → δ v ∈ V O → δ (cu d u v) ∈ V O :=
    fun hu hv => by
      rw [δ_cu hd.symm]
      exact add_mem (V_cul hu _) (Submodule.smul_mem _ _ (V_cur _ hv))
  have hXi : ∀ i (c : Cochain W d), δ c ∈ V Z0 →
      lW (cu (d + 1) (θA h (B i)) c) = lX (pull (j i) c) := fun i c hc' => by
    have h1 := (Hc i).retr hh (c := c) (V_mono (hRZ i) hc')
    have h2 := hW _ ((HB i).cuEx (by rw [hBS i]; exact h1))
    rw [map_sub, map_sub, sub_eq_zero] at h2
    rw [h2]
    refine (Hc i).lam hh (hc i) isClosed_closure (hA3 i) (fun x => hBi i ⟨x, rfl⟩) hW hW' hX hX' hPX ?_
    exact Cy_open.2 (V_sub (V_pullc (c := δ c) hc' (hj i)) fun x _ => hjZ i x)
  have hMF : ∀ u v : Cochain W q, δ u ∈ V Z0 → δ v ∈ V Z0 → lW (cu (d + 1) (θA h univ) (cu d u v)) =
      ∑ i, lX (cu d (pull (j i) u) (pull (j i) v)) + lW (cu (d + 1) (θA h A) (cu d u v)) :=
    fun u v hu hv => by
      have h1 := lam_V hW (V_cul (n := d + 1) hdec (cu d u v))
      rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at h1
      rw [h1, map_add, LinearMap.add_apply, map_add, map_sum, LinearMap.sum_apply, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => hXi i _ (hcuδ hu hv)
  have hCI : ∀ {a a' b b' : Cochain W q}, δ b ∈ V (LS h A) → δ a' ∈ V (LS h A) →
      a - a' ∈ Ex (LS h A) univ q → b - b' ∈ Ex (LS h A) univ q →
      lW (cu (d + 1) (θA h A) (cu d a b)) = lW (cu (d + 1) (θA h A) (cu d a' b')) := by
    intro a a' b b' hb ha' h1 h2
    have e0 : ∀ x ∈ LS h A, ∀ (z : Cochain W q), Van z x ∨ x ∈ LS h A ∧ (x ∉ univ → x ∉ (univ : Set W)) :=
      fun x hx _ => Or.inr ⟨hx, fun h => h⟩
    have h3 := add_mem (cu_Ex_l (m := d) (S := univ) hd.symm h1 hb fun x hx => e0 x hx b)
      (cu_Ex_r (m := d) (S := univ) hd.symm h2 ha' fun x hx => e0 x hx a')
    have h4 := hW _ (HS.cuEx h3)
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    convert h4 using 3
    simp only [map_sub, LinearMap.sub_apply]; abel
  -- the Lagrangian
  let N0 : Set W := {x | h x ≤ 0}
  have hZN : Z0 ⊆ N0 := fun x hx => le_of_eq hx.2
  let L : Submodule ℝ ((Fin (r + 1) → ZC X q) × VN (LS h A) q) :=
    { carrier := {x | ∃ w : Cochain W q, δ w ∈ V N0 ∧ (∀ i, (x.1 i).1 - pull (j i) w ∈ Ex univ univ q) ∧
        x.2.1 - w ∈ Ex (LS h A) univ q}
      add_mem' := by
        rintro x y ⟨w, h1, h2, h3⟩ ⟨w', h1', h2', h3'⟩
        refine ⟨w + w', by rw [map_add]; exact add_mem h1 h1', fun i => ?_, ?_⟩
        · have := add_mem (h2 i) (h2' i)
          convert this using 1
          rw [map_add]; change (x.1 i).1 + (y.1 i).1 - _ = _; abel
        · have := add_mem h3 h3'
          convert this using 1
          change x.2.1 + y.2.1 - _ = _; abel
      zero_mem' := ⟨0, by rw [map_zero]; exact zero_mem _, fun i => by
        rw [map_zero, sub_zero]; exact zero_mem _, by rw [sub_zero]; exact zero_mem _⟩
      smul_mem' := by
        rintro a x ⟨w, h1, h2, h3⟩
        refine ⟨a • w, by rw [map_smul]; exact Submodule.smul_mem _ _ h1, fun i => ?_, ?_⟩
        · have := Submodule.smul_mem _ a (h2 i)
          rw [smul_sub, ← map_smul] at this; exact this
        · have := Submodule.smul_mem _ a h3
          rw [smul_sub] at this; exact this }
  have hjδ : ∀ i {w : Cochain W q}, δ w ∈ V Z0 → δ (pull (j i) w) ∈ V univ := fun i w hw =>
    V_sub (V_pullc (c := δ w) hw (hj i)) fun x _ => hjZ i x
  have hform : ∀ (x y : (Fin (r + 1) → ZC X q) × VN (LS h A) q) (u v : Cochain W q), δ u ∈ V Z0 →
      δ v ∈ V Z0 → (∀ i, (x.1 i).1 - pull (j i) u ∈ Ex univ univ q) → x.2.1 - u ∈ Ex (LS h A) univ q →
      (∀ i, (y.1 i).1 - pull (j i) v ∈ Ex univ univ q) → y.2.1 - v ∈ Ex (LS h A) univ q →
      ∑ i, BX lX q (x.1 i) (y.1 i) + Cf lW h A d q x.2 y.2 = lW (cu (d + 1) (θA h univ) (cu d u v)) :=
    fun x y u v hu hv h1 h2 h3 h4 => by
      rw [hMF u v hu hv]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => lX_congr hX hd (ZC_V (x.1 i).2) (hjδ i hv) (h1 i) (h3 i)
      · exact hCI y.2.2 (V_mono hSZ hu) h2 h4
  have hL : ∀ x, x ∈ L ↔ ∀ y ∈ L, ∑ i, BX lX q (x.1 i) (y.1 i) + Cf lW h A d q x.2 y.2 = 0 := by
    intro x
    constructor
    · rintro ⟨u, hu, h1, h2⟩ y ⟨v, hv, h3, h4⟩
      rw [hform x y u v (V_mono hZN hu) (V_mono hZN hv) h1 h2 h3 h4]
      let c := cu d u v
      have h5 : δ (cut (po h)ᶜ c) + cu (d + 1) (θA h univ) c ∈ V univ := by
        have h6 : cut (po h)ᶜ (δ c) ∈ V univ := by
          refine V_sup (O := N0) (V_cut _ (hcuδ hu hv)) (V_sub (V_cut_compl (po h)ᶜ (δ c)) fun x hx => ?_)
          rw [closure_compl, compl_compl, (isOpen_lt continuous_const hh).interior_eq]
          exact not_le.1 (show ¬ h x ≤ 0 from hx.2)
        have h7 := V_cul (n := d + 1) (V_mono (O := univ) (by rw [interior_univ]) (θA_in h univ)) c
        have := sub_mem h6 h7
        convert this using 1
        have e1 := δ_cut (po h) c
        have e2 := congrArg δ (cut_compl (po h) c)
        have e3 := cut_compl (po h) (δ c)
        rw [map_add] at e2
        rw [map_sub, LinearMap.sub_apply, eq_sub_of_add_eq' e2, e1, eq_sub_of_add_eq' e3]; abel
      have h8 := lam_V hW h5
      rw [map_add, hW _ (mem_Ex.2 ⟨_, V_nil, by rw [sub_self]; exact zero_mem _⟩), zero_add] at h8
      exact h8
    · intro hx
      -- a germ with the given restrictions
      let Sf : Option (Fin (r + 1)) → Set W := fun o => o.elim (LS h A) R
      let cf : Option (Fin (r + 1)) → Cochain W q := fun o =>
        o.elim x.2.1 fun i => pull (ρ i) (x.1 i).1
      obtain ⟨u, hu⟩ := glueF Finset.univ Sf (by rintro (_ | i); exacts [hS, hR i]) (by
        rintro (_ | i) (_ | i') hii
        · exact absurd rfl hii
        · exact hdS i'
        · exact (hdS i).symm
        · exact hdd i i' fun h => hii (by rw [h])) cf
      have hu0 : u - x.2.1 ∈ V (LS h A) := hu none (Finset.mem_univ _)
      have hui : ∀ i, u - pull (ρ i) (x.1 i).1 ∈ V (R i) := fun i => hu (some i) (Finset.mem_univ _)
      have huZ : δ u ∈ V Z0 := fun y hy => by
        rcases hcov y hy.2 with hy' | ⟨i, hy'⟩
        · have := add_mem (V_δ hu0) x.2.2
          rw [map_sub, sub_add_cancel] at this; exact this y hy'
        · have h1 := V_pull (c := δ (x.1 i).1) (ZC_V (x.1 i).2) (Hc i).op (Hc i).cρ
          have := add_mem (V_δ (hui i)) (V_sub h1 fun z hz => ⟨(hR0 i z hz).2, trivial⟩)
          rw [map_sub, δ_pull, sub_add_cancel] at this; exact this y hy'
      have hxi : ∀ i, (x.1 i).1 - pull (j i) u ∈ Ex univ univ q := fun i => by
        have h1 := neg_mem (V_sub (V_pullc (hui i) (hj i)) fun y _ => ⟨y, rfl⟩ : pull (j i) _ ∈ V univ)
        rw [map_sub, neg_sub] at h1
        have h2 : pull (j i) (pull (ρ i) (x.1 i).1) = (x.1 i).1 := (Hc i).pull_pull _
        rw [h2] at h1
        exact V_le_Ex _ _ _ h1
      have hx2 : x.2.1 - u ∈ Ex (LS h A) univ q := V_le_Ex _ _ _ (by
        have := neg_mem hu0; rwa [neg_sub] at this)
      have hperp : ∀ v : Cochain W q, δ v ∈ V N0 → lW (cu (d + 1) (θA h univ) (cu d u v)) = 0 := by
        intro v hv
        choose y hy hy' using fun i => ZC_lift (hjδ i (V_mono hZN hv))
        let y' : (Fin (r + 1) → ZC X q) × VN (LS h A) q :=
          (fun i => ⟨y i, hy i⟩, ⟨v, V_mono (hSZ.trans hZN) hv⟩)
        have h1 : v - v ∈ Ex (LS h A) univ q := by rw [sub_self]; exact zero_mem _
        rw [← hform x y' u v huZ (V_mono hZN hv) hxi hx2 hy' h1]
        exact hx y' ⟨v, hv, hy', h1⟩
      obtain ⟨G, hG, hG1, hG2⟩ := V_open (c := δ u)
      obtain ⟨η, hη, hin⟩ := inj0 hh HU.sc (fun x hx => hx.2) (fun x hx => hr x hx.2) hG
        (fun x hx => hG2 x (huZ x hx)) hG1
      let O : Set W := {x | h x < η}
      have hO : IsOpen O := isOpen_lt hh continuous_const
      have hNO : N0 ⊆ O := fun x hx => lt_of_le_of_lt hx hη
      have hθu := HU.cuCy huZ (hZN.trans hNO)
      have hex : cu (q + 1) (θA h univ) u ∈ Ex univ O (q + 1) := by
        refine rnd hW (hD O hO) (p := q) (by omega) hθu fun c hc' => ?_
        have hcN : δ c ∈ V N0 := V_mono hNO hc'
        rw [HU.comm hW (by omega) (V_mono hZN hcN) huZ, cu_assoc (θA h univ) c u (l := d)
          (by omega) (by omega) (by omega), HU.symm hW hq hq0 hd rfl (V_mono hZN hcN) huZ,
          hperp c hcN, mul_zero]
      obtain ⟨w, hw, hw'⟩ := mem_Ex.1 hex
      have hθ : cu (q + 1) (δ (chi (po h))) u - cu (q + 1) (θA h univ) u ∈ V univ := by
        have := V_cul (n := q + 1) (V_mono (O := univ) (by rw [interior_univ]) (θA_in h univ)) u
        rwa [map_sub, LinearMap.sub_apply] at this
      have hθw := add_mem hθ hw'
      rw [sub_add_sub_cancel] at hθw
      have h3 := (hin w (V_mono (subset_univ _) hθw)).1 (V_le_Ex _ _ _ (V_sub hw fun x hx =>
        ⟨trivial, fun h' => lt_asymm (show h x < η from h') hx.2⟩))
      refine ⟨cut (po h) u - w, ?_, fun i => ?_, ?_⟩
      · have h4 : cut (po h) (δ u) ∈ V N0 := fun y hy => by
          rcases lt_or_eq_of_le (show h y ≤ 0 from hy) with h5 | h5
          · exact (cut_h hh (δ u)).1 y h5
          · exact V_cut _ huZ y ⟨trivial, h5⟩
        have := add_mem h4 (V_mono (subset_univ _) hθw)
        convert this using 1
        rw [map_sub, δ_cut]; abel
      · have h4 := Ex_sub (O := j i ⁻¹' Z0) (O' := univ) (fun y _ => hjZ i y) _ (Ex_pullc h3 (hj i))
        have := add_mem (hxi i) h4
        rwa [map_sub, sub_add_sub_cancel] at this
      · have := add_mem hx2 (Ex_sub hSZ _ h3)
        rwa [sub_add_sub_cancel] at this
  obtain ⟨LN, hLN⟩ := hN
  exact lagr_div' (BX lX q) (Cf lW h A d q) (BX_symm hX hq hq0 hd)
    (fun x y => HS.symm hW hq hq0 hd rfl x.2 y.2) (BX_repr hX hDX hd) (HS.repr hW hD hq hq0 hd rfl)
    r L hL LN hLN
end

theorem sig_BX {a : ℕ} [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (E (4 * (a + 1))) X] [IsManifold 𝓘(ℝ, E (4 * (a + 1))) ∞ X]
    (haX : PositiveAtlas (4 * (a + 1)) X)
    {lX : Cochain X (4 * (a + 1)) →ₗ[ℝ] ℝ} (hX : ∀ c ∈ Ex univ univ _, lX c = 0)
    (hDX : ∀ O, IsOpen O → DU lX O) :
    SignatureZero X a ↔ ∃ L, Lagr (BX lX (2 * (a + 1))) L := by
  refine (signatureZero_iff (BX lX (2 * (a + 1))) (fun u => ⟨u.1, u.2⟩) (fun u => ⟨⟨u.1, u.2⟩, rfl⟩)
    fun u v => ?_)
  have hcu : ∀ s : Simplex X (4 * (a + 1)), cu (4 * (a + 1)) u.1 v.1 s =
      u.1 (s ∘ stdSimplex.map (fun i => ⟨i.val, by omega⟩)) *
        v.1 (s ∘ stdSimplex.map (fun i => ⟨2 * (a + 1) + i.val, by omega⟩)) := fun s => by
    have key : ∀ {m N : ℕ} (s : Simplex X N) (f : ℕ → ℕ) (g : Fin (m + 1) → Fin (N + 1)),
        (∀ i : Fin (m + 1), min (f i) N = g i) → ps s f = s ∘ stdSimplex.map g := fun s f g h =>
      congrArg (fun g => s ∘ stdSimplex.map g) (funext fun i => Fin.ext (h i))
    rw [cu_apply, key s _ (fun i => ⟨i.val, by omega⟩) fun i => min_eq_left (by omega),
      key s (fun t => 2 * (a + 1) + t) (fun i => ⟨2 * (a + 1) + i.val, by omega⟩) fun i => min_eq_left (by omega)]
  have hu : δ u.1 ∈ V univ := ZC_V u.2
  have hv : δ v.1 ∈ V univ := ZC_V v.2
  constructor
  · rintro ⟨b, hb⟩
    refine hX _ (Ex_open.2 ⟨b, fun x _ => ⟨univ, isOpen_univ, trivial, fun s hs _ => ?_⟩⟩)
    rw [Pi.sub_apply, sub_eq_zero, hcu]; exact hb s hs
  · intro h0
    have h1 : δ (cu (4 * (a + 1)) u.1 v.1) ∈ V univ := by
      rw [δ_cu (by omega)]
      exact add_mem (V_cul hu _) (Submodule.smul_mem _ _ (V_cur _ hv))
    obtain ⟨b, hb⟩ := Ex_open.1 (top1 haX (hDX _ isOpen_univ) h1 h0 hX)
    let c := cu (4 * (a + 1)) u.1 v.1 - δ b
    have h2 : Cocycle c := fun s hs => by
      change δ (_ - δ b) s = 0
      rw [map_sub, δδ, sub_zero, δ_cu (by omega), Pi.add_apply, Pi.smul_apply, cu_apply, cu_apply]
      have e1 : δ u.1 (ps s fun t => t) = 0 := u.2 _ (continuous_ps hs _)
      have e2 : δ v.1 (ps s fun t => 2 * (a + 1) + t) = 0 := v.2 _ (continuous_ps hs _)
      rw [e1, e2]; simp
    obtain ⟨b', -, hb'⟩ := small_acyclic (𝒰 := {O | IsOpen O ∧ ∀ s, Continuous s → (∀ t, s t ∈ O) →
      c s = 0}) (fun O hO => hO.1) (fun x => by
        obtain ⟨O, hO, hx, h3⟩ := hb x trivial; exact ⟨O, ⟨hO, h3⟩, hx⟩) h2
      fun s hs ⟨O, hO, h3⟩ => hO.2 s hs h3
    refine ⟨b + b', fun s hs => ?_⟩
    have h3 := hcu s
    have h4 : delta b' s = cu (4 * (a + 1)) u.1 v.1 s - δ b s := hb' s hs
    have h5 : delta (b + b') s = δ b s + delta b' s := congrFun (map_add δ b b') s
    rw [h5, h4, add_sub_cancel]; exact h3.symm

end MO362233Germ

namespace MO362233Germ

open OMA.S_mo_362233 MO362233Top MO362233Small MO362233Lagr Topology Set
open scoped Manifold ContDiff

variable {W X Y : Type} {p q m n k d r : ℕ}


lemma lagr_sum_rel {U V N : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup N]
    [Module ℝ U] [Module ℝ V] [Module ℝ N] (A : LinearMap.BilinForm ℝ U)
    (B : LinearMap.BilinForm ℝ V) (C : LinearMap.BilinForm ℝ N)
    (hB : ∃ L, Lagr B L) (hC : ∃ L, Lagr C L)
    (R : U → (Fin (r + 1) → V) × N → Prop)
    (hadd : ∀ u x v y, R u x → R v y → R (u + v) (x + y))
    (hz : R 0 0) (hsm : ∀ (a : ℝ) u x, R u x → R (a • u) (a • x))
    (hl : ∀ u, ∃ x, R u x) (hr : ∀ x, ∃ u, R u x)
    (he : ∀ u x v y, R u x → R v y →
      A u v = ∑ i, B (x.1 i) (y.1 i) + C x.2 y.2) : ∃ L, Lagr A L := by
  obtain ⟨L, hL⟩ := hB
  obtain ⟨M, hM⟩ := hC
  let T : Submodule ℝ U :=
    { carrier := {u | ∃ x, R u x ∧ (∀ i, x.1 i ∈ L) ∧ x.2 ∈ M}
      add_mem' := by
        rintro u v ⟨x, hx, h1, h2⟩ ⟨y, hy, h3, h4⟩
        exact ⟨x + y, hadd u x v y hx hy, fun i ↦ add_mem (h1 i) (h3 i), add_mem h2 h4⟩
      zero_mem' := ⟨0, hz, fun _ ↦ zero_mem _, zero_mem _⟩
      smul_mem' := by
        rintro a u ⟨x, hx, h1, h2⟩
        exact ⟨a • x, hsm a u x hx, fun i ↦ L.smul_mem a (h1 i), M.smul_mem a h2⟩ }
  refine ⟨T, fun u ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, h1, h2⟩ v ⟨y, hy, h3, h4⟩
    rw [he u x v y hx hy, (hM _).1 h2 _ h4, add_zero]
    exact Finset.sum_eq_zero fun i _ ↦ (hL _).1 (h1 i) _ (h3 i)
  · intro hu
    obtain ⟨x, hx⟩ := hl u
    have test : ∀ (z : Fin (r + 1) → V) (w : N), (∀ i, z i ∈ L) → w ∈ M →
        ∑ i, B (x.1 i) (z i) + C x.2 w = 0 := by
      intro z w hz' hw
      obtain ⟨v, hv⟩ := hr (z, w)
      exact (he u x v (z, w) hx hv).symm.trans (hu v ⟨(z, w), hv, hz', hw⟩)
    refine ⟨x, hx, fun i ↦ (hL _).2 ?_, (hM _).2 ?_⟩
    · intro b hb
      have ht := test (fun j ↦ if j = i then b else 0) 0
        (fun j ↦ by split <;> first | exact hb | exact zero_mem _) (zero_mem _)
      simpa [apply_ite (B _), Finset.sum_ite_eq'] using ht
    · intro b hb
      simpa using test (fun _ ↦ 0) b (fun _ ↦ zero_mem _) hb

section
variable [TopologicalSpace W] [CompactSpace W] [T2Space W] [ChartedSpace (E (d + 1)) W]
  [IsManifold 𝓘(ℝ, E (d + 1)) ∞ W] [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace (E d) X] [IsManifold 𝓘(ℝ, E d) ∞ X]

theorem sum_lagr (hd : q + q = d) {h : W → ℝ}
    {e : Fin (r + 1) → ℝ × X → W} (hc : ∀ i, PositiveCollar (d := d) h (e i))
    (hi : Function.Injective fun z : Fin (r + 1) × X => e z.1 (0, z.2))
    {A D : Set W} (HS : Part h A) (HU : Part h D)
    (hSe : ∀ y ∈ LS h A, ¬ ∃ i x, e i (0, x) = y)
    (hcD : ∀ y, y ∈ LS h D ↔ y ∈ LS h A ∨ ∃ i x, e i (0, x) = y)
    {lW : Cochain W (d + 1) →ₗ[ℝ] ℝ} (hW : ∀ c ∈ Ex univ univ (d + 1), lW c = 0)
    (hW' : ∀ x w, Pt x w → lW w = 1) (hN : ∃ LN, Lagr (Cf lW h A d q) LN)
    {lX : Cochain X d →ₗ[ℝ] ℝ} (hX : ∀ c ∈ Ex univ univ d, lX c = 0) (hX' : ∀ x w, Pt x w → lX w = 1)
    (hPX : PA d (univ : Set X)) (hLV : ∃ L, Lagr (BX lX q) L) :
    ∃ L, Lagr (Cf lW h D d q) L := by
  classical
  have hh := HS.hh
  have hr := HS.r
  have hS := HS.sc
  have hinj : ∀ i, Function.Injective fun x => e i (0, x) := fun i x y hxy =>
    congrArg Prod.snd (hi (a₁ := (i, x)) (a₂ := (i, y)) hxy)
  choose ρ C ε Hc using fun i => col_ex (hc i) (hinj i)
  let j : Fin (r + 1) → X → W := fun i x => e i (0, x)
  have hj : ∀ i, Continuous (j i) := fun i => (Hc i).ce.comp (by fun_prop)
  let R : Fin (r + 1) → Set W := fun i => range (j i)
  have hR : ∀ i, IsClosed (R i) := fun i => (isCompact_range (hj i)).isClosed
  have hRC : ∀ i, ∀ y ∈ C i, h y = 0 → y ∈ R i := fun i y hy h0 => ⟨ρ i y, (Hc i).jr hy h0⟩
  have hR0 : ∀ i, ∀ y ∈ R i, h y = 0 ∧ y ∈ C i := by
    rintro i _ ⟨x, rfl⟩; exact ⟨((Hc i).j x).1, ((Hc i).j x).2.1⟩
  choose A' hA1 hA2 hA3 using fun i => normal_exists_closure_subset (hR i) (Hc i).op
    fun y hy => (hR0 i y hy).2
  let B : Fin (r + 1) → Set W := fun i => closure (A' i)
  have hBi : ∀ i, R i ⊆ interior (B i) := fun i => (hA2 i).trans (interior_maximal subset_closure (hA1 i))
  have hBS : ∀ i, LS h (B i) = R i := fun i => Subset.antisymm (fun y hy => hRC i y (hA3 i hy.1) hy.2)
    fun y hy => ⟨interior_subset (hBi i hy), (hR0 i y hy).1⟩
  have HB : ∀ i, Part h (B i) := fun i => ⟨hh, isClosed_closure, fun x hx h0 => hBi i (by
    rw [← hBS i]; exact ⟨hx, h0⟩), hr⟩
  let Z0 : Set W := LS h D
  have hcov : ∀ y, y ∈ Z0 → y ∈ LS h A ∨ ∃ i, y ∈ R i := fun y ↦ (hcD y).1
  have hdS : ∀ i, Disjoint (LS h A) (R i) := fun i => disjoint_left.2 fun y hy hy' => by
    obtain ⟨x, hx⟩ := hy'
    exact hSe y hy ⟨i, x, hx⟩
  have hdd : ∀ i i', i ≠ i' → Disjoint (R i) (R i') := fun i i' hii => disjoint_left.2 fun y hy hy' => by
    obtain ⟨x, hx⟩ := hy
    obtain ⟨x', hx'⟩ := hy'
    exact hii (congrArg Prod.fst (hi (a₁ := (i, x)) (a₂ := (i', x')) (hx.trans hx'.symm)))
  have hSZ : LS h A ⊆ Z0 := fun x hx ↦ (hcD x).2 (.inl hx)
  have hRZ : ∀ i, R i ⊆ Z0 := fun i x hx ↦ (hcD x).2 (.inr ⟨i, hx⟩)
  have hjZ : ∀ i x, j i x ∈ Z0 := fun i x => hRZ i ⟨x, rfl⟩
  -- decomposition of the class of the level set
  have hdec : θA h D - (∑ i, θA h (B i) + θA h A) ∈ V univ := by
    intro y _
  -- Compare the two cuts at each germ.
    by_cases h0 : y ∈ Z0
    · have i1 : ∀ {K : Set W}, y ∈ interior K → θA h D - θA h K ∈ V {y} := fun {K} hy ↦ by
        have h1 : δ (chi (po h)) - θA h K ∈ V {y} := V_mono (singleton_subset_iff.2 hy) (θA_in h K)
        have h2 : δ (chi (po h)) - θA h D ∈ V {y} :=
          V_mono (singleton_subset_iff.2 (HU.si h0)) (θA_in h D)
        have := sub_mem h1 h2
        rwa [sub_sub_sub_cancel_left] at this
      have i2 : ∀ i, y ∉ R i → θA h (B i) ∈ V {y} := fun i hy ↦
        V_pt.2 ((HB i).off y ⟨trivial, by rw [hBS i]; exact hy⟩)
      have i3 : y ∉ LS h A → θA h A ∈ V {y} := fun hy ↦ V_pt.2 (HS.off y ⟨trivial, hy⟩)
      refine V_pt.1 ?_
      rcases hcov y h0 with hy | ⟨i, hy⟩
      · have := sub_mem (i1 (HS.si hy)) (sum_mem fun i (_ : i ∈ Finset.univ) =>
          i2 i fun h' => (hdS i).le_bot ⟨hy, h'⟩)
        convert this using 1; abel
      · have := sub_mem (sub_mem (i1 (hBi i hy)) (i3 fun h' => (hdS i).le_bot ⟨h', hy⟩))
          (sum_mem fun i' (hi' : i' ∈ Finset.univ.erase i) =>
            i2 i' fun h' => (hdd i' i (Finset.ne_of_mem_erase hi')).le_bot ⟨h', hy⟩)
        convert this using 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; abel
    · refine V_pt.1 (sub_mem (V_pt.2 (HU.off y ⟨trivial, h0⟩)) (add_mem (sum_mem fun i _ ↦ ?_)
        (V_pt.2 (HS.off y ⟨trivial, fun hy ↦ h0 (hSZ hy)⟩))))
      exact V_pt.2 ((HB i).off y ⟨trivial, by rw [hBS i]; exact fun hy ↦ h0 (hRZ i hy)⟩)
  have hcuδ : ∀ {O : Set W} {u v : Cochain W q}, δ u ∈ V O → δ v ∈ V O → δ (cu d u v) ∈ V O :=
    fun hu hv => by
      rw [δ_cu hd.symm]
      exact add_mem (V_cul hu _) (Submodule.smul_mem _ _ (V_cur _ hv))
  have hXi : ∀ i (c : Cochain W d), δ c ∈ V Z0 →
      lW (cu (d + 1) (θA h (B i)) c) = lX (pull (j i) c) := fun i c hc' => by
    have h1 := (Hc i).retr hh (c := c) (V_mono (hRZ i) hc')
    have h2 := hW _ ((HB i).cuEx (by rw [hBS i]; exact h1))
    rw [map_sub, map_sub, sub_eq_zero] at h2
    rw [h2]
    refine (Hc i).lam hh (hc i) isClosed_closure (hA3 i) (fun x => hBi i ⟨x, rfl⟩) hW hW' hX hX' hPX ?_
    exact Cy_open.2 (V_sub (V_pullc (c := δ c) hc' (hj i)) fun x _ => hjZ i x)
  have hMF : ∀ u v : Cochain W q, δ u ∈ V Z0 → δ v ∈ V Z0 → lW (cu (d + 1) (θA h D) (cu d u v)) =
      ∑ i, lX (cu d (pull (j i) u) (pull (j i) v)) + lW (cu (d + 1) (θA h A) (cu d u v)) :=
    fun u v hu hv => by
      have h1 := lam_V hW (V_cul (n := d + 1) hdec (cu d u v))
      rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at h1
      rw [h1, map_add, LinearMap.add_apply, map_add, map_sum, LinearMap.sum_apply, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => hXi i _ (hcuδ hu hv)
  have hCI : ∀ {a a' b b' : Cochain W q}, δ b ∈ V (LS h A) → δ a' ∈ V (LS h A) →
      a - a' ∈ Ex (LS h A) univ q → b - b' ∈ Ex (LS h A) univ q →
      lW (cu (d + 1) (θA h A) (cu d a b)) = lW (cu (d + 1) (θA h A) (cu d a' b')) := by
    intro a a' b b' hb ha' h1 h2
    have e0 : ∀ x ∈ LS h A, ∀ (z : Cochain W q), Van z x ∨ x ∈ LS h A ∧ (x ∉ univ → x ∉ (univ : Set W)) :=
      fun x hx _ => Or.inr ⟨hx, fun h => h⟩
    have h3 := add_mem (cu_Ex_l (m := d) (S := univ) hd.symm h1 hb fun x hx => e0 x hx b)
      (cu_Ex_r (m := d) (S := univ) hd.symm h2 ha' fun x hx => e0 x hx a')
    have h4 := hW _ (HS.cuEx h3)
    rw [← sub_eq_zero, ← map_sub, ← map_sub]
    convert h4 using 3
    simp only [map_sub, LinearMap.sub_apply]; abel
  have hjδ : ∀ i {w : Cochain W q}, δ w ∈ V Z0 → δ (pull (j i) w) ∈ V univ := fun i w hw =>
    V_sub (V_pullc (c := δ w) hw (hj i)) fun x _ => hjZ i x
  have hform : ∀ (x y : (Fin (r + 1) → ZC X q) × VN (LS h A) q) (u v : Cochain W q), δ u ∈ V Z0 →
      δ v ∈ V Z0 → (∀ i, (x.1 i).1 - pull (j i) u ∈ Ex univ univ q) → x.2.1 - u ∈ Ex (LS h A) univ q →
      (∀ i, (y.1 i).1 - pull (j i) v ∈ Ex univ univ q) → y.2.1 - v ∈ Ex (LS h A) univ q →
      ∑ i, BX lX q (x.1 i) (y.1 i) + Cf lW h A d q x.2 y.2 = lW (cu (d + 1) (θA h D) (cu d u v)) :=
    fun x y u v hu hv h1 h2 h3 h4 => by
      rw [hMF u v hu hv]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => lX_congr hX hd (ZC_V (x.1 i).2) (hjδ i hv) (h1 i) (h3 i)
      · exact hCI y.2.2 (V_mono hSZ hu) h2 h4
  let T := fun (u : VN Z0 q) (x : (Fin (r + 1) → ZC X q) × VN (LS h A) q) ↦
    (∀ i, (x.1 i).1 - pull (j i) u.1 ∈ Ex univ univ q) ∧ x.2.1 - u.1 ∈ Ex (LS h A) univ q
  refine lagr_sum_rel _ _ _ hLV hN T ?_ ?_ ?_ ?_ ?_ ?_
  · rintro u x v y ⟨h2, h3⟩ ⟨h2', h3'⟩
    constructor
    · intro i
      have := add_mem (h2 i) (h2' i)
      change (x.1 i).1 + (y.1 i).1 - pull (j i) (u.1 + v.1) ∈ _
      rw [map_add]
      convert this using 1
      abel
    · have := add_mem h3 h3'
      change x.2.1 + y.2.1 - (u.1 + v.1) ∈ _
      convert this using 1
      abel
  · refine ⟨fun i ↦ ?_, ?_⟩
    · change (0 : Cochain X q) - pull (j i) 0 ∈ Ex univ univ q
      simp
    · change (0 : Cochain W q) - 0 ∈ Ex (LS h A) univ q
      simp
  · rintro a u x ⟨h2, h3⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · have := Submodule.smul_mem _ a (h2 i)
      rw [smul_sub, ← map_smul] at this; exact this
    · have := Submodule.smul_mem _ a h3
      rw [smul_sub] at this; exact this
  · intro u
    choose y hy hy' using fun i ↦ ZC_lift (hjδ i u.2)
    exact ⟨(fun i ↦ ⟨y i, hy i⟩, ⟨u.1, V_mono hSZ u.2⟩), hy', by
      change u.1 - u.1 ∈ _
      rw [sub_self]
      exact zero_mem _⟩
  · intro x
    let Sf : Option (Fin (r + 1)) → Set W := fun o => o.elim (LS h A) R
    let cf : Option (Fin (r + 1)) → Cochain W q := fun o =>
      o.elim x.2.1 fun i => pull (ρ i) (x.1 i).1
    obtain ⟨u, hu⟩ := glueF Finset.univ Sf (by rintro (_ | i); exacts [hS, hR i]) (by
      rintro (_ | i) (_ | i') hii
      · exact absurd rfl hii
      · exact hdS i'
      · exact (hdS i).symm
      · exact hdd i i' fun h => hii (by rw [h])) cf
    have hu0 : u - x.2.1 ∈ V (LS h A) := hu none (Finset.mem_univ _)
    have hui : ∀ i, u - pull (ρ i) (x.1 i).1 ∈ V (R i) := fun i => hu (some i) (Finset.mem_univ _)
    have huZ : δ u ∈ V Z0 := fun y hy => by
      rcases hcov y hy with hy' | ⟨i, hy'⟩
      · have := add_mem (V_δ hu0) x.2.2
        rw [map_sub, sub_add_cancel] at this; exact this y hy'
      · have h1 := V_pull (c := δ (x.1 i).1) (ZC_V (x.1 i).2) (Hc i).op (Hc i).cρ
        have := add_mem (V_δ (hui i)) (V_sub h1 fun z hz => ⟨(hR0 i z hz).2, trivial⟩)
        rw [map_sub, δ_pull, sub_add_cancel] at this; exact this y hy'
    have hxi : ∀ i, (x.1 i).1 - pull (j i) u ∈ Ex univ univ q := fun i => by
      have h1 := neg_mem (V_sub (V_pullc (hui i) (hj i)) fun y _ => ⟨y, rfl⟩ : pull (j i) _ ∈ V univ)
      rw [map_sub, neg_sub] at h1
      have h2 : pull (j i) (pull (ρ i) (x.1 i).1) = (x.1 i).1 := (Hc i).pull_pull _
      rw [h2] at h1
      exact V_le_Ex _ _ _ h1
    have hx2 : x.2.1 - u ∈ Ex (LS h A) univ q := V_le_Ex _ _ _ (by
      have := neg_mem hu0; rwa [neg_sub] at this)
    exact ⟨⟨u, huZ⟩, hxi, hx2⟩
  · rintro u x v y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact (hform x y _ _ u.2 v.2 h1 h2 h3 h4).symm

end

end MO362233Germ

namespace MO362233Germ

open OMA.S_mo_362233 MO362233Top MO362233Small MO362233Lagr Topology Set
open scoped Manifold ContDiff

variable {W X Y : Type} {p q m n k d r : ℕ}

section
variable [TopologicalSpace W] [CompactSpace W] [T2Space W] [ChartedSpace (E (d + 1)) W]
  [IsManifold 𝓘(ℝ, E (d + 1)) ∞ W] [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [ChartedSpace (E d) X] [IsManifold 𝓘(ℝ, E d) ∞ X]

theorem collars_rem {h : W → ℝ} (hh : Continuous h)
    (hr : ∀ x, h x = 0 → Rg h x) {e : Fin (r + 1) → ℝ × X → W}
    (hc : ∀ i, PositiveCollar (d := d) h (e i))
    (hi : Function.Injective fun z : Fin (r + 1) × X ↦ e z.1 (0, z.2)) :
    ∃ D : Set W, Part h D ∧ (∀ y, h y = 0 →
        (y ∈ LS h D ↔ ¬ ∃ i x, e i (0, x) = y)) ∧ ∀ i x, h (e i (0, x)) = 0 := by
  choose ρ C ε Hc using fun i ↦ col_ex (hc i) fun x y hxy ↦
    congrArg Prod.snd (hi (a₁ := (i, x)) (a₂ := (i, y)) hxy)
  let B := {y | h y = 0} ∩ (⋃ i, C i)ᶜ
  have hB : IsClosed B :=
    (isClosed_eq hh continuous_const).inter (isOpen_iUnion fun i ↦ (Hc i).op).isClosed_compl
  let T := ⋃ i, range (fun x ↦ e i (0, x))
  have ht : IsClosed T := isClosed_iUnion_of_finite fun i ↦
    (isCompact_range ((Hc i).ce.comp (continuous_const.prodMk continuous_id))).isClosed
  have hBT : B ⊆ Tᶜ := by
    intro y hy ht'
    obtain ⟨i, x, rfl⟩ := mem_iUnion.1 ht'
    exact hy.2 (mem_iUnion.2 ⟨i, ((Hc i).j x).2.1⟩)
  obtain ⟨V, hV, hBV, hVT⟩ := normal_exists_closure_subset hB ht.isOpen_compl hBT
  have hB' : ∀ y ∈ closure V, h y = 0 → y ∈ B := by
    intro y hy h0
    refine ⟨h0, fun hC ↦ ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hC
    exact hVT hy (mem_iUnion.2 ⟨i, _, (Hc i).jr hi h0⟩)
  refine ⟨closure V, ⟨hh, isClosed_closure, fun y hy h0 ↦ ?_, hr⟩, ?_,
    fun i x ↦ ((Hc i).j x).1⟩
  · exact interior_maximal subset_closure hV (hBV (hB' y hy h0))
  · intro y h0
    constructor
    · rintro hy ⟨i, x, rfl⟩
      exact hVT hy.1 (mem_iUnion.2 ⟨i, x, rfl⟩)
    · intro hne
      refine ⟨subset_closure (hBV ⟨h0, fun hC ↦ ?_⟩), h0⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hC
      exact hne ⟨i, _, (Hc i).jr hi h0⟩

end

set_option maxHeartbeats 1400000 in
theorem two_copies : OMA.R_mo_362233_R1_H2_R1.H4 := by
  intro a k hk d I X Y _ _ _ _ _ _ _ _ _ _ _ _ haX haY sigX hf
  obtain ⟨W, _, _, _, _, _, haW, h, hs, hreg, r, s, e, f, hc, hc', hinj,
    U, hU, hUe, p, hp, hpf⟩ := hf
  have hh : Continuous h := hs.continuous
  have hr : ∀ x, h x = 0 → Rg h x := fun x hx ↦ LP_h hs.contMDiffAt (hreg x hx)
  have hi : Function.Injective fun z : Fin (r + 1) × X ↦ e z.1 (0, z.2) :=
    fun x y hxy ↦ Sum.inl.inj (hinj (a₁ := Sum.inl x) (a₂ := Sum.inl y) hxy)
  have hi' : Function.Injective fun z : Fin (s + 1) × Y ↦ f z.1 (0, z.2) :=
    fun x y hxy ↦ Sum.inr.inj (hinj (a₁ := Sum.inr x) (a₂ := Sum.inr y) hxy)
  have hdis : ∀ i x j y, e i (0, x) ≠ f j (0, y) := by
    intro i x j y hxy
    have := hinj (a₁ := Sum.inl (i, x)) (a₂ := Sum.inr (j, y)) hxy
    contradiction
  obtain ⟨D, HD, hDe, -⟩ := collars_rem hh hr hc' hi'
  obtain ⟨B, HB, hBe, hej⟩ := collars_rem hh hr hc hi
  let S : Set W := {y | h y = 0} ∩ U
  have hSe : ∀ y, y ∈ S ↔ y ∈ LS h B ∧ y ∈ LS h D := by
    intro y
    constructor
    · rintro ⟨h0, hy⟩
      have h1 := (hUe y h0).1 hy
      refine ⟨(hBe y h0).2 ?_, (hDe y h0).2 ?_⟩
      · rintro ⟨i, x, hx⟩
        exact h1 ⟨Sum.inl (i, x), hx⟩
      · rintro ⟨i, x, hx⟩
        exact h1 ⟨Sum.inr (i, x), hx⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1.2, (hUe y h1.2).2 ?_⟩
      rintro ⟨(⟨i, x⟩ | ⟨j, z⟩), hz⟩
      · exact (hBe y h1.2).1 h1 ⟨i, x, hz⟩
      · exact (hDe y h1.2).1 h2 ⟨j, z, hz⟩
  have hS : IsClosed S := (Set.ext hSe).symm ▸ HB.sc.inter HD.sc
  obtain ⟨V₁, hV₁, hSV, hV₁U⟩ := normal_exists_closure_subset hS hU inter_subset_right
  obtain ⟨V₂, hV₂, hVV, hV₂U⟩ := normal_exists_closure_subset isClosed_closure hU hV₁U
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed hV₂.isClosed_compl
    (isClosed_closure (s := V₁)) (disjoint_left.2 fun x hx hx' => hx (hVV hx'))
  let A := closure V₁
  let P : W → EuclideanSpace ℝ (Fin (k + 1)) := fun y => χ y • p y
  have hP : Continuous P := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ closure V₂
    · exact χ.continuous.continuousAt.smul (hp.continuousOn.continuousAt (hU.mem_nhds (hV₂U hy)))
    · refine (continuousAt_const (y := (0 : EuclideanSpace ℝ (Fin (k + 1))))).congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
      have : χ z = 0 := hχ0 fun h => hz (subset_closure h)
      simp only [P, this, zero_smul]
  have hPp : ∀ y ∈ A, P y = p y := fun y hy => by
    have : χ y = 1 := hχ1 hy
    simp only [P, this, one_smul]
  have hAi : V₁ ⊆ interior A := interior_maximal subset_closure hV₁
  have hAS : LS h A = S := Subset.antisymm (fun y hy => ⟨hy.2, hV₁U hy.1⟩)
    fun y hy => ⟨subset_closure (hSV hy), hy.1⟩
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) := ⟨by simp⟩
  have HS : Fbr h A P :=
    { hh := hh
      cl := isClosed_closure
      i := fun x hx h0 => hAi (hSV ⟨h0, hV₁U hx⟩)
      r := hr
      cP := hP
      n1 := fun x hx => by rw [hPp x hx.1]; exact (hpf x (hV₁U hx.1) hx.2).1
      lp := fun b hb x hx h1 h2 => by
        rw [hPp x hx.1] at h1 h2
        have h3 := hpf x (hV₁U hx.1) hx.2
        have h4 : (inner ℝ b b : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
        have h5 : (inner ℝ (p x) (p x) : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, h3.1]; norm_num
        obtain ⟨w, hw1, hw2⟩ := h3.2 (b - (inner ℝ b (p x) : ℝ) • p x) (by
          rw [inner_sub_right, inner_smul_right, h5, real_inner_comm]; ring)
        refine LP_g hs.contMDiffAt (hp.contMDiffAt (hU.mem_nhds (hV₁U hx.1))) (hreg x hx.2) b
          ⟨w, hw1, ?_⟩ isOpen_interior (hAi (hSV ⟨hx.2, hV₁U hx.1⟩))
          fun y hy => by rw [hPp y (interior_subset hy)]
        intro h6
        have h7 : (inner ℝ b (b - (inner ℝ b (p x) : ℝ) • p x) : ℝ) = 0 := by rw [← hw2]; exact h6
        rw [inner_sub_right, inner_smul_right, h4] at h7
        have h8 : ((inner ℝ b (p x) : ℝ) - 1) * ((inner ℝ b (p x) : ℝ) + 1) = 0 := by linarith
        rcases mul_eq_zero.1 h8 with h9 | h9
        · exact h1 ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hb h3.1).1 (sub_eq_zero.1 h9)).symm
        · refine h2 (neg_eq_iff_eq_neg.1 ?_)
          exact ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hb (by rw [norm_neg]; exact h3.1)).1 (by
            rw [inner_neg_right, eq_neg_of_add_eq_zero_left h9, neg_neg])).symm
      b0 := ⟨EuclideanSpace.single 0 1, by simp⟩
      b1 := fun b hb => by
        have h1 : b ≠ 0 := fun h => by rw [h, norm_zero] at hb; exact zero_ne_one hb
        have h2 := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := k) h1
        have h3 : 0 < Module.finrank ℝ (Submodule.span ℝ {b})ᗮ := by rw [h2]; omega
        haveI := Module.nontrivial_of_finrank_pos h3
        obtain ⟨v, hv⟩ := exists_ne (0 : (Submodule.span ℝ {b})ᗮ)
        have h4 : (v : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 := fun h => hv (Subtype.ext h)
        have h5 : (inner ℝ b (v : EuclideanSpace ℝ (Fin (k + 1))) : ℝ) = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.2
        exact ⟨(‖(v : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ : ℝ) • v, norm_smul_inv_norm (𝕜 := ℝ) h4, by
          rw [inner_smul_right, h5, mul_zero]⟩ }
  obtain ⟨lX, hX, hX', hDX, hPX⟩ := orient haX
  have hq : Even (2 * (a + 1)) := even_two_mul _
  have hd : 2 * (a + 1) + 2 * (a + 1) = 4 * (a + 1) := by omega
  obtain ⟨lW, hW, hW', hDW, -⟩ := orient haW
  obtain ⟨lY, hY, hY', hDY, hPY⟩ := orient haY
  have hN := HS.lagr hW hDW hq (by omega) hd rfl
  have hL := (sig_BX (a := a) haX hX hDX).1 sigX
  have hSep : ∀ y ∈ LS h A, ¬ ∃ i x, e i (0, x) = y := by
    rw [hAS]
    intro y hy
    exact (hBe y hy.1).1 ((hSe y).1 hy).1
  have hcD : ∀ y, y ∈ LS h D ↔ y ∈ LS h A ∨ ∃ i x, e i (0, x) = y := by
    rw [hAS]
    intro y
    rw [hSe]
    constructor
    · intro hy
      by_cases h : ∃ i x, e i (0, x) = y
      · exact Or.inr h
      · exact Or.inl ⟨(hBe y hy.2).2 h, hy⟩
    · rintro (⟨-, hy⟩ | ⟨i, x, rfl⟩)
      · exact hy
      · refine (hDe _ (hej i x)).2 ?_
        rintro ⟨j, y, hy⟩
        exact hdis i x j y hy.symm
  have hD := sum_lagr hd hc hi HS.toPart HD hSep hcD hW hW' hN hX hX' hPX hL
  exact (sig_BX (a := a) haY hY hDY).2
    (cancel_lagr hq (by omega) hd hh hr hc' hi' HD hDe hW hW' hDW hD hY hY'
      (hDY _ isOpen_univ) hPY)

end MO362233Germ

theorem OMA.solution : OMA.R_mo_362233_R1_H2_R1.H4 := MO362233Germ.two_copies
