import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Mixed Hodge-Riemann relations for the Boolean arrangement in every dimension.

The algebra of the arrangement is `R[x_1, ..., x_n] / (x_i ^ 2)`. It is built one variable at a
time as a trivial square-zero extension `B[x] / (x ^ 2)`. The mixed Hodge-Riemann relations pass
from `B` to `B[x] / (x ^ 2)` by an explicit identity, with no continuity argument:
write the primitive class as `p + q x`, the ample classes as `m_i + a_i x`, the tail product as
`L0 + L1 x`, and `p = p0 + m_0 r` with `p0 * L0 = 0`. Then the Hodge form is
`p0 ^ 2 L1 - r ^ 2 m_0 ^ 2 L1 - 2 a_0 r ^ 2 m_0 L0`, and every term has the right sign by induction.
-/


namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H2

open OMA.S_arxiv_2504_16678

section Algebra

/-- Positive linear forms. -/
def amp {n : ℕ} {B : Type} [CommRing B] [Algebra ℝ B] (v : Fin n → B) : Set B :=
  {y | ∃ a : Fin n → ℝ, (∀ j, 0 < a j) ∧ y = ∑ j, a j • v j}

/-- The mixed Hodge-Riemann relations. -/
def HR (n : ℕ) {B : Type} [CommRing B] [Algebra ℝ B] (v : Fin n → B)
    (deg : ℕ → Submodule ℝ B) (I : B →ₗ[ℝ] ℝ) : Prop :=
  ∀ (k : ℕ) (l : List B) (y x : B), 2 * k + l.length = n → y ∈ amp v → (∀ z ∈ l, z ∈ amp v) →
    x ∈ deg k → x * y * l.prod = 0 →
    0 ≤ (-1 : ℝ) ^ k * I (x * x * l.prod) ∧ ((-1 : ℝ) ^ k * I (x * x * l.prod) = 0 → x = 0)

structure IsModel (n : ℕ) (B : Type) [CommRing B] [Algebra ℝ B] (v : Fin n → B)
    (deg : ℕ → Submodule ℝ B) (I : B →ₗ[ℝ] ℝ) (st : B →ₗ[ℝ] B) : Prop where
  fin : Module.Finite ℝ B
  one_deg : (1 : B) ∈ deg 0
  mul_v : ∀ k x j, x ∈ deg k → x * v j ∈ deg (k + 1)
  deg_big : ∀ k x, x ∈ deg k → n < k → x = 0
  st_inj : ∀ x, st x = 0 → x = 0
  st_deg : ∀ i j x, i + j = n → x ∈ deg i → st x ∈ deg j
  hr : HR n v deg I
  sq : ∀ j, v j * v j = 0
  top : I (∏ j, v j) = 1
  func : ∀ W : Finset (Fin n) → ℝ, ∃ Φ : B →ₗ[ℝ] ℝ, ∀ S, Φ (∏ j ∈ S, v j) = W S

variable {n : ℕ} {B : Type} [CommRing B] [Algebra ℝ B] {v : Fin n → B}
  {deg : ℕ → Submodule ℝ B} {I : B →ₗ[ℝ] ℝ} {st : B →ₗ[ℝ] B}

lemma mul_amp (h : IsModel n B v deg I st) {k : ℕ} {x y : B} (hx : x ∈ deg k) (hy : y ∈ amp v) :
    x * y ∈ deg (k + 1) := by
  obtain ⟨a, _, rfl⟩ := hy
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mul_smul_comm]
  exact Submodule.smul_mem _ _ (h.mul_v k x j hx)

lemma mul_list (h : IsModel n B v deg I st) : ∀ (l : List B), (∀ z ∈ l, z ∈ amp v) →
    ∀ (k : ℕ) (x : B), x ∈ deg k → x * l.prod ∈ deg (k + l.length)
  | [], _, k, x, hx => by simpa using hx
  | z :: l, hl, k, x, hx => by
    have h1 := mul_list h l (fun w hw => hl w (List.mem_cons_of_mem _ hw)) (k + 1) (x * z)
      (mul_amp h hx (hl z List.mem_cons_self))
    have e : k + (z :: l).length = k + 1 + l.length := by rw [List.length_cons]; omega
    rw [e, List.prod_cons, ← mul_assoc]
    exact h1

lemma hl_inj (h : IsModel n B v deg I st) {k : ℕ} (l : List B) (hl : ∀ z ∈ l, z ∈ amp v)
    (hn : 2 * k + l.length = n) {x : B} (hx : x ∈ deg k) (h0 : x * l.prod = 0) : x = 0 := by
  cases l with
  | nil => simpa using h0
  | cons a l =>
    refine (h.hr k (a :: l) a x hn (hl a List.mem_cons_self) hl hx ?_).2 ?_
    · linear_combination a * h0
    · rw [mul_assoc, h0, mul_zero, map_zero, mul_zero]

lemma hl_surj (h : IsModel n B v deg I st) {k : ℕ} (l : List B) (hl : ∀ z ∈ l, z ∈ amp v)
    (hn : 2 * k + l.length = n) {y : B} (hy : y ∈ deg (k + l.length)) :
    ∃ x ∈ deg k, x * l.prod = y := by
  haveI := h.fin
  let T0 : B →ₗ[ℝ] B := st ∘ₗ LinearMap.mulRight ℝ l.prod
  have hT0 : ∀ x, T0 x = st (x * l.prod) := fun x => rfl
  have hT : ∀ x ∈ deg k, T0 x ∈ deg k := fun x hx =>
    h.st_deg (k + l.length) k _ (by omega) (mul_list h l hl k x hx)
  let T : deg k →ₗ[ℝ] deg k := T0.restrict hT
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : T0 x.1 = 0 := congrArg Subtype.val hx
    exact Subtype.ext (hl_inj h l hl hn x.2 (h.st_inj _ h1))
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 hinj
    ⟨st y, h.st_deg (k + l.length) k _ (by omega) hy⟩
  have h1 : T0 x.1 = st y := congrArg Subtype.val hx
  refine ⟨x.1, x.2, ?_⟩
  rw [← sub_eq_zero]
  apply h.st_inj
  rw [map_sub, ← hT0, h1, sub_self]

abbrev T (B : Type) := TrivSqZeroExt B B

lemma fmul (x y : T B) : (x * y).fst = x.fst * y.fst := TrivSqZeroExt.fst_mul x y

lemma smul' (x y : T B) : (x * y).snd = x.fst * y.snd + x.snd * y.fst := by
  rw [TrivSqZeroExt.snd_mul]; simp

variable (B) in
def fL : T B →ₗ[ℝ] B where
  toFun x := x.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (B) in
def sL : T B →ₗ[ℝ] B where
  toFun x := x.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (B) in
def iL : B →ₗ[ℝ] T B where
  toFun x := TrivSqZeroExt.inl x
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

variable (B) in
def rL : B →ₗ[ℝ] T B where
  toFun x := TrivSqZeroExt.inr x
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

lemma fL_apply (x : T B) : fL B x = x.fst := rfl
lemma sL_apply (x : T B) : sL B x = x.snd := rfl
lemma iL_apply (x : B) : iL B x = TrivSqZeroExt.inl x := rfl
lemma rL_apply (x : B) : rL B x = TrivSqZeroExt.inr x := rfl

def v' (v : Fin n → B) : Fin (n + 1) → T B :=
  Fin.cons (TrivSqZeroExt.inr 1) (fun j => TrivSqZeroExt.inl (v j))

lemma v'_zero : v' v 0 = TrivSqZeroExt.inr 1 := rfl
lemma v'_succ (j : Fin n) : v' v j.succ = TrivSqZeroExt.inl (v j) := rfl

def deg' (deg : ℕ → Submodule ℝ B) : ℕ → Submodule ℝ (T B)
  | 0 => (deg 0).comap (fL B) ⊓ LinearMap.ker (sL B)
  | k + 1 => (deg (k + 1)).comap (fL B) ⊓ (deg k).comap (sL B)

lemma mem_deg'_zero (x : T B) : x ∈ deg' deg 0 ↔ x.fst ∈ deg 0 ∧ x.snd = 0 := Iff.rfl
lemma mem_deg'_succ (k : ℕ) (x : T B) :
    x ∈ deg' deg (k + 1) ↔ x.fst ∈ deg (k + 1) ∧ x.snd ∈ deg k := Iff.rfl

def st' (st : B →ₗ[ℝ] B) : T B →ₗ[ℝ] T B :=
  iL B ∘ₗ st ∘ₗ sL B + rL B ∘ₗ st ∘ₗ fL B

lemma st'_fst (x : T B) : (st' st x).fst = st x.snd := by
  simp [st', iL_apply, rL_apply, fL_apply, sL_apply]
lemma st'_snd (x : T B) : (st' st x).snd = st x.fst := by
  simp [st', iL_apply, rL_apply, fL_apply, sL_apply]

lemma amp_succ {y : T B} (hy : y ∈ amp (v' v)) :
    y.fst ∈ amp v ∧ ∃ c : ℝ, 0 < c ∧ y.snd = algebraMap ℝ B c := by
  obtain ⟨a, ha, rfl⟩ := hy
  constructor
  · refine ⟨fun j => a j.succ, fun j => ha _, ?_⟩
    rw [← fL_apply, map_sum, Fin.sum_univ_succ]
    simp only [map_smul, fL_apply, v'_zero, v'_succ, TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.fst_inl, smul_zero, zero_add]
  · refine ⟨a 0, ha 0, ?_⟩
    rw [← sL_apply, map_sum, Fin.sum_univ_succ]
    simp only [map_smul, sL_apply, v'_zero, v'_succ, TrivSqZeroExt.snd_inr,
      TrivSqZeroExt.snd_inl, smul_zero, Finset.sum_const_zero, add_zero]
    rw [Algebra.algebraMap_eq_smul_one]

lemma fst_prod (l : List (T B)) : l.prod.fst = (l.map TrivSqZeroExt.fst).prod := by
  induction l with
  | nil => simp
  | cons z l ih => rw [List.prod_cons, fmul, ih, List.map_cons, List.prod_cons]

lemma amp_map {l : List (T B)} (hl : ∀ z ∈ l, z ∈ amp (v' v)) :
    ∀ z ∈ l.map TrivSqZeroExt.fst, z ∈ amp v := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
  exact (amp_succ (hl w hw)).1

lemma I_scal (I : B →ₗ[ℝ] ℝ) (c : ℝ) (z : B) : I (algebraMap ℝ B c * z) = c * I z := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

lemma core (h : IsModel n B v deg I st) {k : ℕ} {p : B} (hp : p ∈ deg k) :
    ∀ (l : List (T B)) (M : List B), (∀ z ∈ l, z ∈ amp (v' v)) → (∀ z ∈ M, z ∈ amp v) →
      2 * k + M.length + l.length = n + 1 → p * (M.prod * l.prod.fst) = 0 →
      0 ≤ (-1 : ℝ) ^ k * I (p * p * (M.prod * l.prod.snd)) ∧
        (l ≠ [] → (-1 : ℝ) ^ k * I (p * p * (M.prod * l.prod.snd)) = 0 → p = 0)
  | [], M, _, _, _, _ => by simp
  | z :: l, M, hl, hM, hlen, h0 => by
    obtain ⟨hz, c, hc, hzs⟩ := amp_succ (hl z List.mem_cons_self)
    have hl' : ∀ w ∈ l, w ∈ amp (v' v) := fun w hw => hl w (List.mem_cons_of_mem _ hw)
    rw [List.length_cons] at hlen
    rw [List.prod_cons, fmul] at h0
    have h1 := (core h hp l (z.fst :: M) hl' (by
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hz
      · exact hM w hw) (by rw [List.length_cons]; omega)
      (by rw [List.prod_cons]; linear_combination h0)).1
    have h2 := h.hr k (M ++ l.map TrivSqZeroExt.fst) z.fst p
      (by rw [List.length_append, List.length_map]; omega) hz (by
        intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact hM w hw
        · exact amp_map hl' w hw) hp
      (by rw [List.prod_append, ← fst_prod]; linear_combination h0)
    rw [List.prod_append, ← fst_prod] at h2
    rw [List.prod_cons] at h1
    have e : (-1 : ℝ) ^ k * I (p * p * (M.prod * (z :: l).prod.snd)) =
        (-1 : ℝ) ^ k * I (p * p * (z.fst * M.prod * l.prod.snd)) +
          c * ((-1 : ℝ) ^ k * I (p * p * (M.prod * l.prod.fst))) := by
      have e1 : p * p * (M.prod * (z :: l).prod.snd) =
          p * p * (z.fst * M.prod * l.prod.snd) +
            algebraMap ℝ B c * (p * p * (M.prod * l.prod.fst)) := by
        rw [List.prod_cons, smul', hzs]; ring
      rw [e1, map_add, I_scal]; ring
    rw [e]
    have h3 := mul_nonneg hc.le h2.1
    refine ⟨add_nonneg h1 h3, fun _ hs => h2.2 ?_⟩
    have h4 : c * ((-1 : ℝ) ^ k * I (p * p * (M.prod * l.prod.fst))) = 0 := by linarith
    exact (mul_eq_zero.1 h4).resolve_left hc.ne'

lemma step_hr (h : IsModel n B v deg I st) : HR (n + 1) (v' v) (deg' deg) (I ∘ₗ sL B) := by
  intro k l y x hlen hy hl hx hxy
  obtain ⟨hm, c, hc, hys⟩ := amp_succ hy
  have H1 : x.fst * y.fst * l.prod.fst = 0 := by
    have := congrArg TrivSqZeroExt.fst hxy
    rwa [fmul, fmul, TrivSqZeroExt.fst_zero] at this
  have H2 : x.fst * y.fst * l.prod.snd +
      (x.fst * algebraMap ℝ B c + x.snd * y.fst) * l.prod.fst = 0 := by
    have := congrArg TrivSqZeroExt.snd hxy
    rwa [smul', fmul, smul', hys, TrivSqZeroExt.snd_zero] at this
  have HI : (I ∘ₗ sL B) (x * x * l.prod) = I (x.fst * x.fst * l.prod.snd +
      (x.fst * x.snd + x.snd * x.fst) * l.prod.fst) := by
    rw [LinearMap.comp_apply, sL_apply, smul', fmul, smul']
  rw [HI]
  have hlm : (l.map TrivSqZeroExt.fst).length = l.length := List.length_map _
  cases k with
  | zero =>
    obtain ⟨hp, hq⟩ := (mem_deg'_zero x).1 hx
    have hL : x.fst * l.prod.fst = 0 := by
      rw [fst_prod]
      exact h.deg_big _ _ (mul_list h _ (amp_map hl) 0 _ hp) (by omega)
    have c1 := core h hp l [] hl (by simp) (by simp only [List.length_nil]; omega)
      (by rw [List.prod_nil, one_mul]; exact hL)
    rw [List.prod_nil, one_mul] at c1
    have e : x.fst * x.fst * l.prod.snd + (x.fst * x.snd + x.snd * x.fst) * l.prod.fst =
        x.fst * x.fst * l.prod.snd := by rw [hq]; ring
    rw [e]
    refine ⟨c1.1, fun h0 => TrivSqZeroExt.ext ?_ hq⟩
    refine c1.2 ?_ h0
    rintro rfl
    simp at hlen
  | succ j =>
    obtain ⟨hp, hq⟩ := (mem_deg'_succ j x).1 hx
    have hml : ∀ z ∈ y.fst :: l.map TrivSqZeroExt.fst, z ∈ amp v := by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hm
      · exact amp_map hl z hz
    have hmlen : 2 * j + (y.fst :: l.map TrivSqZeroExt.fst).length = n := by
      rw [List.length_cons, hlm]; omega
    have hmprod : (y.fst :: l.map TrivSqZeroExt.fst).prod = y.fst * l.prod.fst := by
      rw [List.prod_cons, fst_prod]
    obtain ⟨r, hr, hre⟩ := hl_surj h (y.fst :: l.map TrivSqZeroExt.fst) hml hmlen
      (y := x.fst * l.prod.fst) (by
        have := mul_list h _ (amp_map hl) (j + 1) _ hp
        rw [← fst_prod] at this
        have e : j + (y.fst :: l.map TrivSqZeroExt.fst).length =
          j + 1 + (l.map TrivSqZeroExt.fst).length := by rw [List.length_cons]; omega
        rw [e]; exact this)
    rw [hmprod] at hre
    have hp0 : x.fst - r * y.fst ∈ deg (j + 1) := Submodule.sub_mem _ hp (mul_amp h hr hm)
    have hp0L : (x.fst - r * y.fst) * l.prod.fst = 0 := by linear_combination -hre
    have c1 := core h hp0 l [] hl (by simp) (by simp only [List.length_nil]; omega)
      (by rw [List.prod_nil, one_mul]; exact hp0L)
    have c2 := (core h hr l [y.fst, y.fst] hl (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hz
      rw [hz]; exact hm) (by simp only [List.length_cons, List.length_nil]; omega)
      (by simp only [List.prod_cons, List.prod_nil, mul_one]
          linear_combination y.fst * hre + H1)).1
    have c3 := h.hr j (y.fst :: l.map TrivSqZeroExt.fst) y.fst r hmlen hm hml hr
      (by rw [hmprod]; linear_combination y.fst * hre + H1)
    rw [hmprod] at c3
    simp only [List.prod_cons, List.prod_nil, mul_one, one_mul] at c1 c2
    have key : x.fst * x.fst * l.prod.snd + (x.fst * x.snd + x.snd * x.fst) * l.prod.fst =
        (x.fst - r * y.fst) * (x.fst - r * y.fst) * l.prod.snd
          - r * r * (y.fst * y.fst * l.prod.snd)
          - algebraMap ℝ B c * (r * r * (y.fst * l.prod.fst))
          - algebraMap ℝ B c * (r * r * (y.fst * l.prod.fst)) := by
      linear_combination 2 * r * H2 + (2 * algebraMap ℝ B c * r - 2 * x.snd) * hre
    have val : (-1 : ℝ) ^ (j + 1) * I (x.fst * x.fst * l.prod.snd +
        (x.fst * x.snd + x.snd * x.fst) * l.prod.fst) =
        (-1 : ℝ) ^ (j + 1) * I ((x.fst - r * y.fst) * (x.fst - r * y.fst) * l.prod.snd) +
        (-1 : ℝ) ^ j * I (r * r * (y.fst * y.fst * l.prod.snd)) +
        2 * c * ((-1 : ℝ) ^ j * I (r * r * (y.fst * l.prod.fst))) := by
      rw [key, map_sub, map_sub, map_sub, I_scal, pow_succ]; ring
    rw [val]
    have h3 := mul_nonneg (mul_nonneg zero_le_two hc.le) c3.1
    refine ⟨by linarith [c1.1], fun h0 => ?_⟩
    have z1 : (-1 : ℝ) ^ (j + 1) *
        I ((x.fst - r * y.fst) * (x.fst - r * y.fst) * l.prod.snd) = 0 := by
      linarith [c1.1]
    have z3 : 2 * c * ((-1 : ℝ) ^ j * I (r * r * (y.fst * l.prod.fst))) = 0 := by
      linarith [c1.1]
    have hr0 : r = 0 := c3.2 ((mul_eq_zero.1 z3).resolve_left (by positivity))
    have hpz : x.fst - r * y.fst = 0 := by
      by_cases hln : l = []
      · subst hln
        simpa using hp0L
      · exact c1.2 hln z1
    have hpz' : x.fst = 0 := by rw [hr0, zero_mul, sub_zero] at hpz; exact hpz
    refine TrivSqZeroExt.ext hpz' ?_
    refine hl_inj h (y.fst :: l.map TrivSqZeroExt.fst) hml hmlen hq ?_
    rw [hmprod]
    rw [hpz'] at H2
    linear_combination H2

lemma prod_inl {α : Type*} (S : Finset α) (f : α → B) :
    ∏ j ∈ S, (TrivSqZeroExt.inl (f j) : T B) = TrivSqZeroExt.inl (∏ j ∈ S, f j) :=
  (map_prod (TrivSqZeroExt.inlHom B B) f S).symm

lemma step (h : IsModel n B v deg I st) :
    IsModel (n + 1) (T B) (v' v) (deg' deg) (I ∘ₗ sL B) (st' st) where
  fin := by
    haveI := h.fin
    refine Module.Finite.of_surjective (LinearMap.coprod (iL B) (rL B)) fun z =>
      ⟨(z.fst, z.snd), ?_⟩
    rw [LinearMap.coprod_apply, iL_apply, rL_apply]
    exact TrivSqZeroExt.inl_fst_add_inr_snd_eq z
  one_deg := (mem_deg'_zero _).2 ⟨by simpa using h.one_deg, by simp⟩
  mul_v := by
    intro k x j hx
    rw [mem_deg'_succ, fmul, smul']
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [v'_zero, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, mul_zero, mul_zero, mul_one,
        add_zero]
      refine ⟨Submodule.zero_mem _, ?_⟩
      cases k with
      | zero => exact hx.1
      | succ k => exact hx.1
    · rw [v'_succ, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, mul_zero, zero_add]
      cases k with
      | zero =>
        obtain ⟨h1, h2⟩ := (mem_deg'_zero x).1 hx
        rw [h2, zero_mul]
        exact ⟨h.mul_v _ _ _ h1, Submodule.zero_mem _⟩
      | succ k => exact ⟨h.mul_v _ _ _ hx.1, h.mul_v _ _ _ hx.2⟩
  deg_big := by
    intro k x hx hk
    cases k with
    | zero => omega
    | succ k =>
      exact TrivSqZeroExt.ext (h.deg_big _ _ hx.1 (by omega)) (h.deg_big _ _ hx.2 (by omega))
  st_inj := by
    intro x hx
    refine TrivSqZeroExt.ext (h.st_inj _ ?_) (h.st_inj _ ?_)
    · rw [← st'_snd, hx, TrivSqZeroExt.snd_zero]
    · rw [← st'_fst, hx, TrivSqZeroExt.fst_zero]
  st_deg := by
    intro i j x hij hx
    cases i with
    | zero =>
      obtain rfl : j = n + 1 := by omega
      obtain ⟨h1, h2⟩ := (mem_deg'_zero x).1 hx
      rw [mem_deg'_succ, st'_fst, st'_snd, h2, map_zero]
      exact ⟨Submodule.zero_mem _, h.st_deg 0 n _ (by omega) h1⟩
    | succ i =>
      obtain ⟨h1, h2⟩ := (mem_deg'_succ i x).1 hx
      cases j with
      | zero =>
        rw [mem_deg'_zero, st'_fst, st'_snd, h.deg_big _ _ h1 (by omega), map_zero]
        exact ⟨h.st_deg i 0 _ (by omega) h2, rfl⟩
      | succ j =>
        rw [mem_deg'_succ, st'_fst, st'_snd]
        exact ⟨h.st_deg i (j + 1) _ (by omega) h2, h.st_deg (i + 1) j _ (by omega) h1⟩
  hr := step_hr h
  sq := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [v'_zero, TrivSqZeroExt.inr_mul_inr]
    · rw [v'_succ, ← TrivSqZeroExt.inl_mul, h.sq, TrivSqZeroExt.inl_zero]
  top := by
    rw [Fin.prod_univ_succ, v'_zero]
    simp only [v'_succ]
    rw [prod_inl, LinearMap.comp_apply, sL_apply, smul', TrivSqZeroExt.fst_inr,
      TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inl, zero_mul, zero_add, one_mul, h.top]
  func := by
    classical
    intro W
    obtain ⟨Φ1, h1⟩ := h.func fun S => W (S.map (Fin.succEmb n))
    obtain ⟨Φ2, h2⟩ := h.func fun S => W (insert 0 (S.map (Fin.succEmb n)))
    refine ⟨Φ1 ∘ₗ fL B + Φ2 ∘ₗ sL B, fun S => ?_⟩
    have hP : ∀ S' : Finset (Fin n), ∏ j ∈ S'.map (Fin.succEmb n), v' v j =
        TrivSqZeroExt.inl (∏ j ∈ S', v j) := by
      intro S'
      rw [Finset.prod_map, ← prod_inl]
      rfl
    have h0S : ∀ S' : Finset (Fin n), (0 : Fin (n + 1)) ∉ S'.map (Fin.succEmb n) := by
      intro S' h0
      obtain ⟨a, _, ha⟩ := Finset.mem_map.1 h0
      exact Fin.succ_ne_zero a ha
    have hms : ∀ (S' : Finset (Fin n)) (j : Fin n),
        j.succ ∈ S'.map (Fin.succEmb n) ↔ j ∈ S' := fun S' j =>
      Finset.mem_map' (Fin.succEmb n)
    let S' : Finset (Fin n) := Finset.univ.filter fun j => j.succ ∈ S
    have hS' : ∀ j, j ∈ S' ↔ j.succ ∈ S := fun j => by simp [S']
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, fL_apply, sL_apply]
    by_cases h0 : (0 : Fin (n + 1)) ∈ S
    · have hS : S = insert 0 (S'.map (Fin.succEmb n)) := by
        ext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp [h0]
        · rw [Finset.mem_insert, hms, hS']
          simp [Fin.succ_ne_zero]
      rw [hS, Finset.prod_insert (h0S _), hP, v'_zero, fmul, smul', TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inl, zero_mul, zero_mul, zero_add, one_mul,
        map_zero, zero_add, h2]
    · have hS : S = S'.map (Fin.succEmb n) := by
        ext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp only [h0, false_iff]; exact h0S _
        · rw [hms, hS']
      rw [hS, hP, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, map_zero, add_zero, h1]

lemma base : IsModel 0 ℝ (fun _ => 0) (fun k => if k = 0 then ⊤ else ⊥) LinearMap.id
    LinearMap.id where
  fin := inferInstance
  one_deg := by simp
  mul_v := fun _ _ j => j.elim0
  deg_big := by
    intro k x hx hk
    simp only [if_neg hk.ne'] at hx
    exact (Submodule.mem_bot ℝ).1 hx
  st_inj := fun x hx => hx
  st_deg := by
    intro i j x hij hx
    obtain rfl : j = 0 := by omega
    simp
  hr := by
    intro k l y x hlen _ _ _ _
    obtain rfl : k = 0 := by omega
    obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [pow_zero, one_mul, List.prod_nil, mul_one, LinearMap.id_apply]
    exact ⟨mul_self_nonneg x, fun h => mul_self_eq_zero.1 h⟩
  sq := fun j => j.elim0
  top := by simp
  func := by
    intro W
    refine ⟨W ∅ • LinearMap.id, fun S => ?_⟩
    obtain rfl : S = ∅ := Subsingleton.elim _ _
    simp

theorem exists_model : ∀ n : ℕ, ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℝ B) (v : Fin n → B)
    (deg : ℕ → Submodule ℝ B) (I : B →ₗ[ℝ] ℝ) (st : B →ₗ[ℝ] B), IsModel n B v deg I st
  | 0 => ⟨ℝ, inferInstance, inferInstance, _, _, _, _, base⟩
  | n + 1 => by
    obtain ⟨B, _, _, v, deg, I, st, h⟩ := exists_model n
    exact ⟨T B, inferInstance, inferInstance, _, _, _, _, step h⟩

/-- The interface used by the translation, over an arbitrary index type. -/
theorem exists_alg (n : ℕ) (ι : Type) [Fintype ι] (hc : Fintype.card ι = n) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℝ B) (V : ι → B) (I : B →ₗ[ℝ] ℝ),
      (∀ i, V i * V i = 0) ∧ I (∏ i, V i) = 1 ∧
      (∀ W : Finset ι → ℝ, ∃ Φ : B →ₗ[ℝ] ℝ, ∀ S, Φ (∏ i ∈ S, V i) = W S) ∧
      (∀ (k : ℕ) (l : List B) (y x : B), 2 * k + l.length = n →
        (∃ a : ι → ℝ, (∀ i, 0 < a i) ∧ y = ∑ i, a i • V i) →
        (∀ z ∈ l, ∃ a : ι → ℝ, (∀ i, 0 < a i) ∧ z = ∑ i, a i • V i) →
        x ∈ Submodule.span ℝ (Set.range fun h : Fin k → ι => ∏ i, V (h i)) →
        x * y * l.prod = 0 →
        0 ≤ (-1 : ℝ) ^ k * I (x * x * l.prod) ∧
          ((-1 : ℝ) ^ k * I (x * x * l.prod) = 0 → x = 0)) := by
  classical
  obtain ⟨B, _, _, v, deg, I, st, h⟩ := exists_model n
  let e : ι ≃ Fin n := Fintype.equivFinOfCardEq hc
  have hamp : ∀ y : B, (∃ a : ι → ℝ, (∀ i, 0 < a i) ∧ y = ∑ i, a i • v (e i)) → y ∈ amp v := by
    rintro y ⟨a, ha, rfl⟩
    refine ⟨fun j => a (e.symm j), fun j => ha _, ?_⟩
    rw [← e.sum_comp]
    simp
  refine ⟨B, inferInstance, inferInstance, fun i => v (e i), I, fun i => h.sq _, ?_, ?_, ?_⟩
  · rw [e.prod_comp v]; exact h.top
  · intro W
    obtain ⟨Φ, hΦ⟩ := h.func fun S => W (S.map e.symm.toEmbedding)
    refine ⟨Φ, fun S => ?_⟩
    have h1 := hΦ (S.map e.toEmbedding)
    rw [Finset.prod_map] at h1
    have h2 : (S.map e.toEmbedding).map e.symm.toEmbedding = S := by
      ext i; simp
    rw [h2] at h1
    exact h1
  · intro k l y x hlen hy hl hx hxy
    refine h.hr k l y x hlen (hamp y hy) (fun z hz => hamp z (hl z hz)) ?_ hxy
    refine (Submodule.span_le.2 ?_) hx
    rintro _ ⟨f, rfl⟩
    show ∏ i, v (e (f i)) ∈ deg k
    clear hx hxy hlen
    induction k with
    | zero => simpa using h.one_deg
    | succ k ih =>
      rw [Fin.prod_univ_castSucc]
      exact h.mul_v _ _ _ (ih fun i => f i.castSucc)

end Algebra

/-! ### Copies of the definitions of the reduction -/

def rows {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => u (f i)

noncomputable def evenTop {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (l : List (Space n → ℝ)) : ℝ :=
  ∑ f : Fin n → ι, |(rows u f).det| *
    ∏ i : Fin n, (l.getD i.val 0) (u (f i))

def ray {n : ℕ} {ι : Type} (u : ι → Space n) (p : ι × Bool) : Space n :=
  if p.2 then u p.1 else -u p.1

open Classical in
noncomputable def density {n : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (F : Submodule ℝ (Space n)) (η : Space n) (l : List (Space n → ℝ)) : ℝ :=
  ∑ f : Fin l.length → ι × Bool,
    if Submodule.span ℝ (Set.range fun i => ray u (f i)) = F ∧
        ∃ t : Fin l.length → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (f i) then
      Real.sqrt (Matrix.det (Matrix.of fun i j => dot (ray u (f i)) (ray u (f j)))) *
        ∏ i, l.get i (ray u (f i))
    else 0

def cycleZero {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (x : List (ℝ × (Fin k → Space n → ℝ))) (tail : List (Space n → ℝ)) : Prop :=
  ∀ F : Submodule ℝ (Space n), Module.finrank ℝ F = k + tail.length →
    ∀ η ∈ F, (∀ T : Set ι, Submodule.span ℝ (u '' T) < F → η ∉ Submodule.span ℝ (u '' T)) →
      (x.map fun a => a.1 * density u F η (List.ofFn a.2 ++ tail)).sum = 0

noncomputable def evenHodge {n k : ℕ} {ι : Type} [Fintype ι] (u : ι → Space n)
    (x : List (ℝ × (Fin k → Space n → ℝ))) (tail : List (Space n → ℝ)) : ℝ :=
  (x.map fun a => (x.map fun b => (-1 : ℝ) ^ k * a.1 * b.1 *
    evenTop u (List.ofFn a.2 ++ (List.ofFn b.2 ++ tail))).sum).sum

/-! ### Translation -/

section Translate

variable {n : ℕ} {ι : Type} [Fintype ι] {B : Type} [CommRing B] [Algebra ℝ B]

/-- The linear form of a mass. -/
def lin (u : ι → Space n) (V : ι → B) (w : Space n → ℝ) : B := ∑ i, w (u i) • V i

/-- The product of the linear forms of a list of masses. -/
def pr (u : ι → Space n) (V : ι → B) (l : List (Space n → ℝ)) : B := (l.map (lin u V)).prod

lemma pr_append (u : ι → Space n) (V : ι → B) (l l' : List (Space n → ℝ)) :
    pr u V (l ++ l') = pr u V l * pr u V l' := by
  unfold pr; rw [List.map_append, List.prod_append]

lemma get_getD (l : List (Space n → ℝ)) (i : Fin l.length) : l.get i = l.getD i.val 0 := by
  rw [List.getD_eq_getElem _ _ i.2]; rfl

lemma pr_expand (u : ι → Space n) (V : ι → B) (r : ℕ) (l : List (Space n → ℝ))
    (hl : l.length = r) :
    pr u V l = ∑ h : Fin r → ι, (∏ i, (l.getD i.val 0) (u (h i))) • ∏ i, V (h i) := by
  classical
  subst hl
  have h1 : pr u V l = ∏ i : Fin l.length, lin u V (l.get i) := by
    unfold pr
    conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn, List.prod_ofFn]
    rfl
  rw [h1]
  unfold lin
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.prod_smul]
  simp only [get_getD]

lemma prod_noninj {V : ι → B} (hV : ∀ i, V i * V i = 0) {r : ℕ} (h : Fin r → ι)
    (hh : ¬ Function.Injective h) : ∏ i, V (h i) = 0 := by
  classical
  simp only [Function.Injective, not_forall] at hh
  obtain ⟨i, j, hij, hne⟩ := hh
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _
      (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ j⟩), ← mul_assoc, hij, hV, zero_mul]

lemma prod_inj [DecidableEq ι] (V : ι → B) {r : ℕ} (h : Fin r → ι) (hh : Function.Injective h) :
    ∏ i, V (h i) = ∏ i ∈ Finset.univ.image h, V i :=
  (Finset.prod_image fun a _ b _ hab => hh hab).symm

lemma evenTop_eq (u : ι → Space n) (hc : Fintype.card ι = n) (hli : LinearIndependent ℝ u)
    {V : ι → B} (hV : ∀ i, V i * V i = 0) {I : B →ₗ[ℝ] ℝ} (hI : I (∏ i, V i) = 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ l : List (Space n → ℝ), l.length = n → evenTop u l = D * I (pr u V l) := by
  classical
  let g : Fin n ≃ ι := (Fintype.equivFinOfCardEq hc).symm
  have hdet : (rows u g).det ≠ 0 := by
    have h1 : LinearIndependent ℝ (rows u g).row := hli.comp g g.injective
    have h2 := Matrix.linearIndependent_rows_iff_isUnit.1 h1
    exact ((Matrix.isUnit_iff_isUnit_det _).1 h2).ne_zero
  refine ⟨|(rows u g).det|, abs_pos.2 hdet, fun l hl => ?_⟩
  rw [pr_expand u V n l hl, map_sum, Finset.mul_sum]
  unfold evenTop
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_smul, smul_eq_mul]
  by_cases hf : Function.Injective f
  · have hb : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by rw [Fintype.card_fin, hc]⟩
    have h1 : ∏ i, V (f i) = ∏ i, V i := hb.prod_comp V
    have h2 : |(rows u f).det| = |(rows u g).det| := by
      have h3 : rows u f = (rows u g).submatrix ((Equiv.ofBijective f hb).trans g.symm)
          (Equiv.refl _) := by
        ext i j
        simp [rows]
      rw [h3, Matrix.abs_det_submatrix_equiv_equiv]
    rw [h1, hI, h2, mul_one]
  · have h1 : (rows u f).det = 0 := by
      have hf' := hf
      simp only [Function.Injective, not_forall] at hf'
      obtain ⟨i, j, hij, hne⟩ := hf'
      refine Matrix.det_zero_of_row_eq hne ?_
      show u (f i) = u (f j)
      rw [hij]
    rw [h1, prod_noninj hV f hf, map_zero, abs_zero, zero_mul, mul_zero, mul_zero]

/-- The class of a combination times a tail. -/
def cls {k : ℕ} (u : ι → Space n) (V : ι → B) (x : List (ℝ × (Fin k → Space n → ℝ)))
    (tail : List (Space n → ℝ)) : B :=
  (x.map fun a => a.1 • pr u V (List.ofFn a.2 ++ tail)).sum

lemma cls_tail {k : ℕ} (u : ι → Space n) (V : ι → B) (x : List (ℝ × (Fin k → Space n → ℝ)))
    (tail : List (Space n → ℝ)) : cls u V x tail = cls u V x [] * pr u V tail := by
  unfold cls
  induction x with
  | nil => simp
  | cons a x ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_mul, List.append_nil]
    rw [pr_append, smul_mul_assoc]

lemma apply_cls {k : ℕ} (u : ι → Space n) (V : ι → B) (x : List (ℝ × (Fin k → Space n → ℝ)))
    (tail : List (Space n → ℝ)) (Φ : B →ₗ[ℝ] ℝ) :
    Φ (cls u V x tail) = (x.map fun a => a.1 * Φ (pr u V (List.ofFn a.2 ++ tail))).sum := by
  unfold cls
  induction x with
  | nil => simp
  | cons a x ih => simp only [List.map_cons, List.sum_cons, map_add, ih, map_smul, smul_eq_mul]

lemma quad_aux {α : Type*} (I : B →ₗ[ℝ] ℝ) (G : α → B) (t : B) (c D : ℝ) (x y : List (ℝ × α)) :
    (x.map fun a => (y.map fun b => c * a.1 * b.1 * (D * I (G a.2 * (G b.2 * t)))).sum).sum =
      D * (c * I ((x.map fun a => a.1 • G a.2).sum * (y.map fun a => a.1 • G a.2).sum * t)) := by
  have h1 : ∀ (r : ℝ) (g : B), (y.map fun b => c * r * b.1 * (D * I (g * (G b.2 * t)))).sum =
      D * (c * (r * I (g * ((y.map fun a => a.1 • G a.2).sum * t)))) := by
    intro r g
    induction y with
    | nil => simp
    | cons b y ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul, mul_add, map_add, smul_mul_assoc,
        mul_smul_comm, map_smul, smul_eq_mul]
      ring
  simp only [h1]
  induction x with
  | nil => simp
  | cons a x ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_mul, mul_add, map_add, smul_mul_assoc,
      map_smul, smul_eq_mul, mul_assoc]

lemma evenHodge_eq {k : ℕ} (u : ι → Space n) {V : ι → B} {I : B →ₗ[ℝ] ℝ} {D : ℝ}
    (hD : ∀ l : List (Space n → ℝ), l.length = n → evenTop u l = D * I (pr u V l))
    (x : List (ℝ × (Fin k → Space n → ℝ))) (tail : List (Space n → ℝ))
    (hlen : 2 * k + tail.length = n) :
    evenHodge u x tail =
      D * ((-1 : ℝ) ^ k * I (cls u V x [] * cls u V x [] * pr u V tail)) := by
  have h1 : ∀ a b : Fin k → Space n → ℝ,
      evenTop u (List.ofFn a ++ (List.ofFn b ++ tail)) =
        D * I (pr u V (List.ofFn a) * (pr u V (List.ofFn b) * pr u V tail)) := by
    intro a b
    rw [hD _ (by simp only [List.length_append, List.length_ofFn]; omega), pr_append, pr_append]
  unfold evenHodge
  simp only [h1]
  have h2 := quad_aux I (fun a : Fin k → Space n → ℝ => pr u V (List.ofFn a)) (pr u V tail)
    ((-1 : ℝ) ^ k) D x x
  rw [h2]
  simp only [cls, List.append_nil]

/-! ### Densities -/

open Classical in
noncomputable def wt (u : ι → Space n) (F : Submodule ℝ (Space n)) (η : Space n) (r : ℕ)
    (h : Fin r → ι) : ℝ :=
  ∑ b : Fin r → Bool,
    if Submodule.span ℝ (Set.range fun i => ray u (h i, b i)) = F ∧
        ∃ t : Fin r → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (h i, b i) then
      Real.sqrt (Matrix.det (Matrix.of fun i j => dot (ray u (h i, b i)) (ray u (h j, b j))))
    else 0

lemma density_wt (u : ι → Space n) (F : Submodule ℝ (Space n)) (η : Space n)
    (l : List (Space n → ℝ)) (hl : ∀ w ∈ l, ∀ j, w (-u j) = w (u j)) :
    density u F η l = ∑ h : Fin l.length → ι,
      wt u F η l.length h * ∏ i : Fin l.length, (l.getD i.val 0) (u (h i)) := by
  classical
  unfold density
  rw [← (Equiv.arrowProdEquivProdArrow (Fin l.length) (fun _ => ι) (fun _ => Bool)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  unfold wt
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hP : ∏ i, l.get i (ray u (h i, b i)) = ∏ i : Fin l.length, (l.getD i.val 0) (u (h i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← get_getD]
    unfold ray
    cases b i with
    | true => simp
    | false => simpa using hl _ (List.get_mem l i) (h i)
  rw [ite_mul, zero_mul, ← hP]
  rfl

lemma wt_comp (u : ι → Space n) (F : Submodule ℝ (Space n)) (η : Space n) (r : ℕ)
    (h : Fin r → ι) (σ : Equiv.Perm (Fin r)) :
    wt u F η r (fun i => h (σ i)) = wt u F η r h := by
  classical
  unfold wt
  rw [← (Equiv.arrowCongr σ.symm (Equiv.refl Bool)).sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : ∀ i, (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) b i = b (σ i) := fun i => by
    simp [Equiv.arrowCongr]
  simp only [hb]
  have h1 : (Set.range fun i => ray u (h (σ i), b (σ i))) =
      Set.range fun i => ray u (h i, b i) :=
    σ.surjective.range_comp fun i => ray u (h i, b i)
  have h2 : (∃ t : Fin r → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (h (σ i), b (σ i))) ↔
      ∃ t : Fin r → ℝ, (∀ i, 0 < t i) ∧ η = ∑ i, t i • ray u (h i, b i) := by
    constructor
    · rintro ⟨t, ht, he⟩
      refine ⟨fun i => t (σ.symm i), fun i => ht _, ?_⟩
      rw [he, ← Equiv.sum_comp σ fun i => t (σ.symm i) • ray u (h i, b i)]
      simp
    · rintro ⟨t, ht, he⟩
      refine ⟨fun i => t (σ i), fun i => ht _, ?_⟩
      rw [he]
      exact (Equiv.sum_comp σ fun i => t i • ray u (h i, b i)).symm
  have h3 : Matrix.det (Matrix.of fun i j =>
      dot (ray u (h (σ i), b (σ i))) (ray u (h (σ j), b (σ j)))) =
      Matrix.det (Matrix.of fun i j => dot (ray u (h i, b i)) (ray u (h j, b j))) :=
    Matrix.det_submatrix_equiv_self σ
      (Matrix.of fun i j => dot (ray u (h i, b i)) (ray u (h j, b j)))
  simp only [h1, h2, h3]

lemma span_ray (u : ι → Space n) {r : ℕ} (h : Fin r → ι) (b : Fin r → Bool) :
    Submodule.span ℝ (Set.range fun i => ray u (h i, b i)) =
      Submodule.span ℝ (Set.range fun i => u (h i)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : u (h i) ∈ Submodule.span ℝ (Set.range fun i => u (h i)) :=
      Submodule.subset_span ⟨i, rfl⟩
    show ray u (h i, b i) ∈ _
    unfold ray
    cases b i with
    | true => simpa using this
    | false => simpa using this
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : ray u (h i, b i) ∈ Submodule.span ℝ (Set.range fun i => ray u (h i, b i)) :=
      Submodule.subset_span ⟨i, rfl⟩
    show u (h i) ∈ _
    revert this
    generalize Submodule.span ℝ (Set.range fun i => ray u (h i, b i)) = Q
    unfold ray
    cases b i with
    | true => simp
    | false => simp

lemma wt_noninj (u : ι → Space n) (F : Submodule ℝ (Space n)) (η : Space n) (r : ℕ)
    (hF : Module.finrank ℝ F = r) (h : Fin r → ι) (hh : ¬ Function.Injective h) :
    wt u F η r h = 0 := by
  classical
  unfold wt
  refine Finset.sum_eq_zero fun b _ => if_neg ?_
  rintro ⟨hs, _⟩
  rw [span_ray] at hs
  have h1 : (Set.range fun i => u (h i)) = ((Finset.univ.image h).image u : Finset (Space n)) := by
    ext z; simp
  have h2 : Module.finrank ℝ F ≤ ((Finset.univ.image h).image u).card := by
    rw [← hs, h1]
    exact finrank_span_finset_le_card _
  have h3 : (Finset.univ.image h).card ≤ r := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin r))) (f := h)
  have h4 : (Finset.univ.image h).card ≠ r := by
    intro h5
    apply hh
    have h6 : (Finset.univ.image h).card = (Finset.univ : Finset (Fin r)).card := by
      rw [h5, Finset.card_univ, Fintype.card_fin]
    have h7 := Finset.card_image_iff.1 h6
    intro i j hij
    exact h7 (by simp) (by simp) hij
  have h5 := Finset.card_image_le (s := Finset.univ.image h) (f := u)
  omega

lemma exists_perm [DecidableEq ι] {r : ℕ} (h h' : Fin r → ι) (hi : Function.Injective h)
    (hi' : Function.Injective h') (he : Finset.univ.image h = Finset.univ.image h') :
    ∃ σ : Equiv.Perm (Fin r), h' = fun i => h (σ i) := by
  have hr : Set.range h' = Set.range h := by
    ext z
    have := Finset.ext_iff.1 he z
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at this
    exact this.symm
  refine ⟨(Equiv.ofInjective h' hi').trans
    ((Equiv.setCongr hr).trans (Equiv.ofInjective h hi).symm), ?_⟩
  funext i
  exact (Equiv.apply_ofInjective_symm hi
    ((Equiv.setCongr hr) (Equiv.ofInjective h' hi' i))).symm

lemma functional (u : ι → Space n) {V : ι → B} (hV : ∀ i, V i * V i = 0)
    (hW : ∀ W : Finset ι → ℝ, ∃ Φ : B →ₗ[ℝ] ℝ, ∀ S, Φ (∏ i ∈ S, V i) = W S)
    (F : Submodule ℝ (Space n)) (η : Space n) (r : ℕ) (hF : Module.finrank ℝ F = r) :
    ∃ Φ : B →ₗ[ℝ] ℝ,
      (∀ l : List (Space n → ℝ), l.length = r → (∀ w ∈ l, ∀ j, w (-u j) = w (u j)) →
        density u F η l = Φ (pr u V l)) ∧
      ∀ h : Fin r → ι, Φ (∏ i, V (h i)) = wt u F η r h := by
  classical
  obtain ⟨Φ, hΦ⟩ := hW fun S =>
    if hS : ∃ h : Fin r → ι, Function.Injective h ∧ Finset.univ.image h = S then
      wt u F η r hS.choose else 0
  have key : ∀ h : Fin r → ι, Φ (∏ i, V (h i)) = wt u F η r h := by
    intro h
    by_cases hh : Function.Injective h
    · rw [prod_inj V h hh, hΦ]
      have hS : ∃ h' : Fin r → ι, Function.Injective h' ∧
          Finset.univ.image h' = Finset.univ.image h := ⟨h, hh, rfl⟩
      rw [dif_pos hS]
      obtain ⟨σ, hσ⟩ := exists_perm h hS.choose hh hS.choose_spec.1 hS.choose_spec.2.symm
      rw [hσ, wt_comp]
    · rw [prod_noninj hV h hh, map_zero, wt_noninj u F η r hF h hh]
  refine ⟨Φ, fun l hl hev => ?_, key⟩
  rw [pr_expand u V r l hl, map_sum]
  subst hl
  rw [density_wt u F η l hev]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_smul, smul_eq_mul, key, mul_comm]

lemma cls_to_zero {k : ℕ} (u : ι → Space n) {V : ι → B} (hV : ∀ i, V i * V i = 0)
    (hW : ∀ W : Finset ι → ℝ, ∃ Φ : B →ₗ[ℝ] ℝ, ∀ S, Φ (∏ i ∈ S, V i) = W S)
    (x : List (ℝ × (Fin k → Space n → ℝ)))
    (hx : ∀ a ∈ x, ∀ i j, a.2 i (-u j) = a.2 i (u j)) (h0 : cls u V x [] = 0) :
    cycleZero u x [] := by
  intro F hF η _ _
  obtain ⟨Φ, hΦ, _⟩ := functional u hV hW F η (k + ([] : List (Space n → ℝ)).length) hF
  have h1 := apply_cls u V x [] Φ
  rw [h0, map_zero] at h1
  rw [h1]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  rw [hΦ _ (by simp) ?_]
  intro w hw j
  rw [List.append_nil] at hw
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hw
  exact hx a ha i j

lemma pr_mem (u : ι → Space n) (V : ι → B) (r : ℕ) (l : List (Space n → ℝ)) (hl : l.length = r) :
    pr u V l ∈ Submodule.span ℝ (Set.range fun h : Fin r → ι => ∏ i, V (h i)) := by
  rw [pr_expand u V r l hl]
  exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)

lemma cls_mem {k : ℕ} (u : ι → Space n) (V : ι → B) (x : List (ℝ × (Fin k → Space n → ℝ)))
    (tail : List (Space n → ℝ)) :
    cls u V x tail ∈
      Submodule.span ℝ (Set.range fun h : Fin (k + tail.length) → ι => ∏ i, V (h i)) := by
  unfold cls
  refine list_sum_mem fun z hz => ?_
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hz
  exact Submodule.smul_mem _ _ (pr_mem u V _ _ (by simp))

lemma gram_pos {r : ℕ} (w : Fin r → Space n) (hw : LinearIndependent ℝ w) :
    0 < Matrix.det (Matrix.of fun i j => dot (w i) (w j)) := by
  let e : Space n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have h1 : LinearIndependent ℝ (fun i => e (w i)) := hw.map' e.toLinearMap e.ker
  have h2 := (Matrix.posDef_gram_of_linearIndependent h1).det_pos
  have h3 : Matrix.gram ℝ (fun i => e (w i)) = Matrix.of fun i j => dot (w i) (w j) := by
    ext i j
    simp [Matrix.gram_apply, e, dot, PiLp.inner_apply, mul_comm]
  rwa [h3] at h2

lemma cycle_to_cls {k : ℕ} (u : ι → Space n) (hli : LinearIndependent ℝ u)
    (hsp : Submodule.span ℝ (Set.range u) = ⊤) {V : ι → B} (hV : ∀ i, V i * V i = 0)
    (hW : ∀ W : Finset ι → ℝ, ∃ Φ : B →ₗ[ℝ] ℝ, ∀ S, Φ (∏ i ∈ S, V i) = W S)
    (x : List (ℝ × (Fin k → Space n → ℝ))) (tail : List (Space n → ℝ))
    (hx : ∀ a ∈ x, ∀ i j, a.2 i (-u j) = a.2 i (u j))
    (ht : ∀ w ∈ tail, ∀ j, w (-u j) = w (u j)) (hz : cycleZero u x tail) :
    cls u V x tail = 0 := by
  classical
  -- coordinates
  let bs : Module.Basis ι ℝ (Space n) := Module.Basis.mk hli hsp.ge
  have hco : ∀ i j, bs.coord i (u j) = if j = i then (1 : ℝ) else 0 := by
    intro i j
    have : u j = bs j := by simp [bs]
    rw [this, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hker : ∀ (i : ι) (A : Set ι), i ∉ A → ∀ z ∈ Submodule.span ℝ (u '' A),
      bs.coord i z = 0 := by
    intro i A hi z hzA
    have : Submodule.span ℝ (u '' A) ≤ LinearMap.ker (bs.coord i) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      show bs.coord i (u j) = 0
      rw [hco, if_neg]
      rintro rfl
      exact hi hj
    exact this hzA
  set r := k + tail.length with hr
  have hmem : cls u V x tail ∈ Submodule.span ℝ ((fun S : Finset ι => ∏ i ∈ S, V i) ''
      ((Finset.powersetCard r Finset.univ : Finset (Finset ι)) : Set (Finset ι))) := by
    refine (Submodule.span_le.2 ?_) (cls_mem u V x tail)
    rintro _ ⟨h, rfl⟩
    show ∏ i, V (h i) ∈ _
    by_cases hh : Function.Injective h
    · rw [prod_inj V h hh]
      refine Submodule.subset_span ⟨Finset.univ.image h, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ hh, Finset.card_univ, Fintype.card_fin]
    · rw [prod_noninj hV h hh]
      exact Submodule.zero_mem _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).1 hmem
  rw [← hc]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hpar : ∀ S' : Finset ι, S'.card = r → ∃ h : Fin r → ι, Function.Injective h ∧
      Finset.univ.image h = S' := by
    intro S' hS'
    let e := S'.equivFinOfCardEq hS'
    refine ⟨fun i => (e.symm i).1, fun i j hij => e.symm.injective (Subtype.ext hij), ?_⟩
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hz'
      exact ⟨e ⟨z, hz'⟩, by simp⟩
  have hScard : S.card = r := (Finset.mem_powersetCard.1 hS).2
  obtain ⟨g, hg, hgS⟩ := hpar S hScard
  have hgli : LinearIndependent ℝ fun i => u (g i) := hli.comp g hg
  let F : Submodule ℝ (Space n) := Submodule.span ℝ (Set.range fun i => u (g i))
  let η : Space n := ∑ i, u (g i)
  have hF : Module.finrank ℝ F = r := by
    have := finrank_span_eq_card hgli
    rwa [Fintype.card_fin] at this
  have hηF : η ∈ F := Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, rfl⟩
  have hηc : ∀ i, bs.coord (g i) η = 1 := by
    intro i
    show bs.coord (g i) (∑ j, u (g j)) = 1
    rw [map_sum, Finset.sum_eq_single i]
    · rw [hco, if_pos rfl]
    · intro j _ hj
      rw [hco, if_neg fun h => hj (hg h)]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hgen : ∀ A : Set ι, Submodule.span ℝ (u '' A) < F → η ∉ Submodule.span ℝ (u '' A) := by
    intro A hA hηA
    refine absurd hA (not_lt_of_ge ?_)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨g i, ?_, rfl⟩
    by_contra hi
    have := hker (g i) A hi η hηA
    rw [hηc] at this
    exact one_ne_zero this
  obtain ⟨Φ, hΦ, hΦw⟩ := functional u hV hW F η r hF
  have hzero : Φ (cls u V x tail) = 0 := by
    rw [apply_cls, ← hz F hF η hηF hgen]
    congr 1
    refine List.map_congr_left fun a ha => ?_
    rw [hΦ _ (by simp [hr]) ?_]
    intro w hw j
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hw
      exact hx a ha i j
    · exact ht w hw j
  have hother : ∀ S' ∈ Finset.powersetCard r Finset.univ, S' ≠ S →
      Φ (c S' • ∏ i ∈ S', V i) = 0 := by
    intro S' hS' hne
    obtain ⟨g', hg', hgS'⟩ := hpar S' (Finset.mem_powersetCard.1 hS').2
    have h1 : Φ (∏ i ∈ S', V i) = 0 := by
      rw [← hgS', ← prod_inj V g' hg', hΦw]
      unfold wt
      refine Finset.sum_eq_zero fun b _ => if_neg ?_
      rintro ⟨hs, _⟩
      rw [span_ray] at hs
      apply hne
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hzS
        rw [← hgS] at hzS
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hzS
        by_contra hi
        have h2 : η ∈ Submodule.span ℝ (u '' (S' : Set ι)) := by
          have h3 : (Set.range fun i => u (g' i)) = u '' (S' : Set ι) := by
            rw [← hgS']
            ext z
            simp
          rw [← h3, hs]
          exact hηF
        have h4 := hker (g i) _ (by simpa using hi) η h2
        rw [hηc] at h4
        exact one_ne_zero h4
      · rw [hScard, (Finset.mem_powersetCard.1 hS').2]
    rw [map_smul, h1, smul_zero]
  have hself : 0 < Φ (∏ i ∈ S, V i) := by
    rw [← hgS, ← prod_inj V g hg, hΦw]
    unfold wt
    refine Finset.sum_pos' (fun b _ => ?_) ⟨fun _ => true, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact Real.sqrt_nonneg _
      · exact le_rfl
    · have hray : ∀ i, ray u (g i, true) = u (g i) := fun i => by simp [ray]
      simp only [hray]
      rw [if_pos]
      · exact Real.sqrt_pos.2 (gram_pos _ hgli)
      · exact ⟨rfl, fun _ => 1, fun _ => one_pos, by simp [η]⟩
  rw [← hc, map_sum, Finset.sum_eq_single_of_mem S hS hother, map_smul, smul_eq_mul] at hzero
  rw [(mul_eq_zero.1 hzero).resolve_right hself.ne', zero_smul]

end Translate

theorem result (n k : ℕ) (hkn : 2 * k ≤ n) (ι : Type) [Fintype ι]
    (hcard : Fintype.card ι = n) (u : ι → Space n)
    (hli : LinearIndependent ℝ u) (hsp : Submodule.span ℝ (Set.range u) = ⊤)
    (c₀ : Space n → ℝ) (c : Fin (n - 2 * k) → Space n → ℝ)
    (hc₀ : ∀ i, c₀ (-u i) = c₀ (u i) ∧ 0 < c₀ (u i))
    (hc : ∀ j i, c j (-u i) = c j (u i) ∧ 0 < c j (u i))
    (x : List (ℝ × (Fin k → Space n → ℝ)))
    (hx : ∀ a ∈ x, ∀ i j, a.2 i (-u j) = a.2 i (u j))
    (hz : cycleZero u x (c₀ :: List.ofFn c)) :
    0 ≤ evenHodge u x (List.ofFn c) ∧
      (evenHodge u x (List.ofFn c) = 0 → cycleZero u x []) := by
  obtain ⟨B, _, _, V, I, hV, hI, hW, hHR⟩ := exists_alg n ι hcard
  obtain ⟨D, hD, htop⟩ := evenTop_eq u hcard hli hV hI
  have hlen : 2 * k + (List.ofFn c).length = n := by rw [List.length_ofFn]; omega
  have hc' : ∀ w ∈ List.ofFn c, (∀ j, w (-u j) = w (u j)) ∧ ∀ j, 0 < w (u j) := by
    intro w hw
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hw
    exact ⟨fun j => (hc i j).1, fun j => (hc i j).2⟩
  have h1 := cycle_to_cls u hli hsp hV hW x (c₀ :: List.ofFn c) hx (by
    intro w hw j
    rcases List.mem_cons.1 hw with rfl | hw
    · exact (hc₀ j).1
    · exact (hc' w hw).1 j) hz
  rw [cls_tail] at h1
  have h2 := hHR k ((List.ofFn c).map (lin u V)) (lin u V c₀) (cls u V x [])
    (by rw [List.length_map]; exact hlen) ⟨fun i => c₀ (u i), fun i => (hc₀ i).2, rfl⟩ (by
      intro z hz'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz'
      exact ⟨fun i => w (u i), (hc' w hw).2, rfl⟩) (cls_mem u V x []) (by
      rw [mul_assoc]
      exact h1)
  rw [evenHodge_eq u htop x _ hlen]
  refine ⟨mul_nonneg hD.le h2.1, fun h0 => ?_⟩
  exact cls_to_zero u hV hW x hx (h2.2 ((mul_eq_zero.1 h0).resolve_left hD.ne'))

end OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1.H2 := by
  intro n k _ _ hkn ι _ hcard u hli hsp c₀ c hc₀ hc x hx hz
  exact OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H2.result n k hkn ι hcard u hli hsp c₀ c
    hc₀ hc x hx hz
