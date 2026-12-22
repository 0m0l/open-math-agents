import OMAStatements.S_mo_338294

-- Problem: Finite subquotients of R. Thompson's group $F$
-- Upstream: formal-conjectures statements/mo-338294.lean:0 (declaration OMA.S_mo_338294.main)
-- Credit: @oddscope11 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

section T1

namespace H338294

open OMA.S_mo_338294 hiding main

abbrev Rels : Set (FreeGroup (Fin 2)) :=
  {OMA.S_mo_338294.comm (A * B⁻¹) (A⁻¹ * B * A), OMA.S_mo_338294.comm (A * B⁻¹) (A⁻¹ ^ 2 * B * A ^ 2)}

/-- Lift a pair satisfying the two relations to a homomorphism. -/
lemma exists_hom {K : Type*} [Group K] (a b : K)
    (h1 : (a * b⁻¹) * (a⁻¹ * b * a) = (a⁻¹ * b * a) * (a * b⁻¹))
    (h2 : (a * b⁻¹) * (a⁻¹ ^ 2 * b * a ^ 2) = (a⁻¹ ^ 2 * b * a ^ 2) * (a * b⁻¹)) :
    ∃ f : ThompsonF →* K, f (PresentedGroup.of 0) = a ∧ f (PresentedGroup.of 1) = b := by
  let v : Fin 2 → K := ![a, b]
  have hA : FreeGroup.lift v A = a := by simp [A, v]
  have hB : FreeGroup.lift v B = b := by simp [B, v]
  have key : ∀ x y : K, x * y = y * x → x * y * x⁻¹ * y⁻¹ = 1 := by
    intro x y h; rw [h]; group
  have hr : ∀ r ∈ Rels, FreeGroup.lift v r = 1 := by
    intro r hr
    rcases hr with hr | hr
    · rw [hr]; simp only [OMA.S_mo_338294.comm, map_mul, map_inv, hA, hB]; exact key _ _ h1
    · rw [Set.mem_singleton_iff.1 hr]
      simp only [OMA.S_mo_338294.comm, map_mul, map_inv, map_pow, hA, hB]; exact key _ _ h2
  refine ⟨PresentedGroup.toGroup hr, ?_, ?_⟩
  · rw [PresentedGroup.toGroup.of]; rfl
  · rw [PresentedGroup.toGroup.of]; rfl

noncomputable abbrev a : ThompsonF := PresentedGroup.of 0
noncomputable abbrev b : ThompsonF := PresentedGroup.of 1

lemma rel_aux (r : FreeGroup (Fin 2)) (hr : r ∈ Rels) : (PresentedGroup.mk Rels r) = 1 :=
  PresentedGroup.one_of_mem hr

lemma rel1 : (a * b⁻¹) * (a⁻¹ * b * a) = (a⁻¹ * b * a) * (a * b⁻¹) := by
  have h := rel_aux (OMA.S_mo_338294.comm (A * B⁻¹) (A⁻¹ * B * A)) (Or.inl rfl)
  simp only [OMA.S_mo_338294.comm, map_mul, map_inv] at h
  have := mul_inv_eq_one.1 h
  exact mul_inv_eq_iff_eq_mul.1 this

lemma rel2 : (a * b⁻¹) * (a⁻¹ ^ 2 * b * a ^ 2) = (a⁻¹ ^ 2 * b * a ^ 2) * (a * b⁻¹) := by
  have h := rel_aux (OMA.S_mo_338294.comm (A * B⁻¹) (A⁻¹ ^ 2 * B * A ^ 2)) (Or.inr rfl)
  simp only [OMA.S_mo_338294.comm, map_mul, map_inv, map_pow] at h
  have := mul_inv_eq_one.1 h
  exact mul_inv_eq_iff_eq_mul.1 this

/-- The infinite generating family. -/
noncomputable def x : ℕ → ThompsonF
  | 0 => a
  | n + 1 => (a ^ n)⁻¹ * b * a ^ n

lemma x_zero : x 0 = a := rfl
lemma x_one : x 1 = b := by simp [x]
lemma x_succ (n : ℕ) : x (n + 1) = (a ^ n)⁻¹ * b * a ^ n := rfl

lemma conj_a (n : ℕ) : a⁻¹ * x (n + 1) * a = x (n + 2) := by
  rw [x_succ, x_succ, pow_succ a n]; group

lemma conj_apow (n k : ℕ) : (a ^ k)⁻¹ * x (n + 1) * a ^ k = x (n + 1 + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ a k, mul_inv_rev]
    calc a⁻¹ * (a ^ k)⁻¹ * x (n + 1) * (a ^ k * a) = a⁻¹ * ((a ^ k)⁻¹ * x (n + 1) * a ^ k) * a := by
          group
      _ = _ := by rw [ih, show n + 1 + k = (n + k) + 1 by ring, conj_a]; congr 1; omega

lemma conj_b2 : b⁻¹ * x 2 * b = x 3 := by
  have h := rel1
  have h2 : x 2 = a⁻¹ * b * a := by rw [← conj_a 0, x_one]
  have h3 : x 3 = a⁻¹ * x 2 * a := (conj_a 1).symm
  rw [← h2] at h
  rw [h3]
  have : b⁻¹ * x 2 = a⁻¹ * x 2 * a * b⁻¹ := by
    calc b⁻¹ * x 2 = a⁻¹ * ((a * b⁻¹) * x 2) := by group
      _ = _ := by rw [h]; group
  rw [this]; group

lemma conj_b3 : b⁻¹ * x 3 * b = x 4 := by
  have h := rel2
  have h2 : x 3 = a⁻¹ ^ 2 * b * a ^ 2 := by rw [x_succ]; group
  have h3 : x 4 = a⁻¹ * x 3 * a := (conj_a 2).symm
  rw [← h2] at h
  rw [h3]
  have : b⁻¹ * x 3 = a⁻¹ * x 3 * a * b⁻¹ := by
    calc b⁻¹ * x 3 = a⁻¹ * ((a * b⁻¹) * x 3) := by group
      _ = _ := by rw [h]; group
  rw [this]; group

lemma conj_shift {i j k : ℕ} (h : (x (i + 1))⁻¹ * x (j + 1) * x (i + 1) = x (k + 1)) (m : ℕ) :
    (x (i + 1 + m))⁻¹ * x (j + 1 + m) * x (i + 1 + m) = x (k + 1 + m) := by
  rw [← conj_apow i m, ← conj_apow j m, ← conj_apow k m, ← h]; group

lemma conj_b (n : ℕ) : b⁻¹ * x (n + 2) * b = x (n + 3) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact conj_b2
    | 1 => exact conj_b3
    | n + 2 =>
      have h0 : (x 1)⁻¹ * x (n + 2) * x 1 = x (n + 3) := by rw [x_one]; exact ih n (by omega)
      have h1 := conj_shift (i := 0) (j := n + 1) (k := n + 2) h0 1
      have h2 := conj_shift (i := 0) (j := n + 1) (k := n + 2) h0 2
      have e2 := conj_b2
      have e1 : (x 2)⁻¹ * x (n + 3) * x 2 = x (n + 4) := h1
      have e3 : (x 3)⁻¹ * x (n + 4) * x 3 = x (n + 5) := h2
      have e4 : b⁻¹ * x (n + 3) * b = x (n + 4) := ih (n + 1) (by omega)
      show b⁻¹ * x (n + 4) * b = x (n + 5)
      calc b⁻¹ * x (n + 4) * b = b⁻¹ * ((x 2)⁻¹ * x (n + 3) * x 2) * b := by rw [e1]
        _ = (b⁻¹ * x 2 * b)⁻¹ * (b⁻¹ * x (n + 3) * b) * (b⁻¹ * x 2 * b) := by group
        _ = _ := by rw [e2, e4, e3]

lemma conj_x {k n : ℕ} (h : k < n) : (x k)⁻¹ * x n * x k = x (n + 1) := by
  match k, n with
  | 0, n + 1 => exact conj_a n
  | k + 1, n + 2 =>
    obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    have h0 : (x 1)⁻¹ * x (m + 2) * x 1 = x (m + 3) := by rw [x_one]; exact conj_b m
    have := conj_shift (i := 0) (j := m + 1) (k := m + 2) h0 k
    have e1 : 0 + 1 + k = k + 1 := by ring
    have e2 : m + 1 + 1 + k = k + m + 2 := by ring
    have e3 : m + 2 + 1 + k = k + m + 2 + 1 := by ring
    rw [e1, e2, e3] at this
    exact this

lemma x_mul_x {k n : ℕ} (h : k < n) : x n * x k = x k * x (n + 1) := by
  rw [← conj_x h]; group

/-- Evaluation of positive words. -/
noncomputable def ev (l : List ℕ) : ThompsonF := (l.map x).prod

lemma ev_nil : ev [] = 1 := rfl
lemma ev_cons (n : ℕ) (l : List ℕ) : ev (n :: l) = x n * ev l := by simp [ev]
lemma ev_append (l m : List ℕ) : ev (l ++ m) = ev l * ev m := by simp [ev]

lemma inv_mul_ev (p : List ℕ) : ∀ k : ℕ, ∃ p' r : List ℕ, (x k)⁻¹ * ev p = ev p' * (ev r)⁻¹ := by
  induction p with
  | nil => intro k; exact ⟨[], [k], by simp [ev]⟩
  | cons n p ih =>
    intro k
    rcases lt_trichotomy k n with h | h | h
    · obtain ⟨p', r, e⟩ := ih k
      refine ⟨(n + 1) :: p', r, ?_⟩
      rw [ev_cons, ev_cons, ← conj_x h, mul_assoc _ (ev p'), ← e]; group
    · subst h
      exact ⟨p, [], by rw [ev_cons, ev_nil]; group⟩
    · obtain ⟨p', r, e⟩ := ih (k + 1)
      refine ⟨n :: p', r, ?_⟩
      rw [ev_cons, ev_cons, mul_assoc _ (ev p'), ← e, ← conj_x h]; group

lemma exists_fraction (g : ThompsonF) : ∃ p q : List ℕ, g = ev p * (ev q)⁻¹ := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := Rels))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  have hof : ∀ i : Fin 2, ∃ k : ℕ, (PresentedGroup.of i : ThompsonF) = x k := by
    intro i; fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, x_one.symm⟩
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨[], [], by simp [ev]⟩
  | mul_left y hy z hz ih =>
    obtain ⟨i, rfl⟩ := hy
    obtain ⟨k, hk⟩ := hof i
    obtain ⟨p, q, e⟩ := ih
    exact ⟨k :: p, q, by rw [hk, e, ev_cons]; group⟩
  | inv_mul_cancel y hy z hz ih =>
    obtain ⟨i, rfl⟩ := hy
    obtain ⟨k, hk⟩ := hof i
    obtain ⟨p, q, e⟩ := ih
    obtain ⟨p', r, e'⟩ := inv_mul_ev p k
    refine ⟨p', q ++ r, ?_⟩
    rw [hk, e, ev_append, mul_inv_rev, ← mul_assoc, ← mul_assoc, e']

/-- The shift endomorphism. -/
lemma exists_shift : ∃ σ : ThompsonF →* ThompsonF, ∀ n, σ (x n) = x (n + 1) := by
  have c12 : (x 1)⁻¹ * x 2 * x 1 = x 3 := conj_x (by norm_num)
  have c13 : (x 1)⁻¹ * x 3 * x 1 = x 4 := conj_x (by norm_num)
  have c14 : (x 1)⁻¹ * x 4 * x 1 = x 5 := conj_x (by norm_num)
  have c23 : (x 2)⁻¹ * x 3 * x 2 = x 4 := conj_x (by norm_num)
  have c24 : (x 2)⁻¹ * x 4 * x 2 = x 5 := conj_x (by norm_num)
  have key : ∀ u v w : ThompsonF, (x 1)⁻¹ * u * x 1 = v → (x 2)⁻¹ * u * x 2 = v →
      (x 1 * (x 2)⁻¹) * u = u * (x 1 * (x 2)⁻¹) := by
    intro u v w h1 h2
    have e1 : u = x 1 * v * (x 1)⁻¹ := by rw [← h1]; group
    have e2 : (x 2)⁻¹ * u = v * (x 2)⁻¹ := by rw [← h2]; group
    calc (x 1 * (x 2)⁻¹) * u = x 1 * ((x 2)⁻¹ * u) := by group
      _ = (x 1 * v * (x 1)⁻¹) * (x 1 * (x 2)⁻¹) := by rw [e2]; group
      _ = _ := by rw [← e1]
  have p1 : (x 1)⁻¹ * x 2 * x 1 = x 3 := c12
  have p2 : (x 1)⁻¹ ^ 2 * x 2 * x 1 ^ 2 = x 4 := by
    rw [← c13, ← c12]; simp only [pow_two (x 1), pow_two (x 1)⁻¹, mul_assoc]
  obtain ⟨σ, h0, h1⟩ := exists_hom (x 1) (x 2)
    (by rw [p1]; exact key _ _ 1 c13 c23) (by rw [p2]; exact key _ _ 1 c14 c24)
  refine ⟨σ, ?_⟩
  intro n
  match n with
  | 0 => exact h0
  | n + 1 =>
    rw [x_succ, map_mul, map_mul, map_inv, map_pow]
    rw [show σ a = x 1 from h0, show σ b = x 2 from h1]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← conj_x (show 1 < n + 1 + 1 by omega), ← ih, pow_succ (x 1) n]; group

end H338294

end T1

section T2

namespace H338294

open OMA.S_mo_338294 hiding main

open Filter Topology

/-- Formula for the first generator. -/
noncomputable def aFun (t : ℝ) : ℝ := min t (max (t / 2) (max (t - 1 / 4) (2 * t - 1)))
noncomputable def aInv (t : ℝ) : ℝ := max t (min (2 * t) (min (t + 1 / 4) ((t + 1) / 2)))

lemma aFun_le {t : ℝ} (h : t ≤ 0) : aFun t = t := by
  unfold aFun; rw [min_eq_left]; exact le_max_of_le_left (by linarith)
lemma aFun_ge {t : ℝ} (h : 1 ≤ t) : aFun t = t := by
  unfold aFun; rw [min_eq_left]; exact le_max_of_le_right (le_max_of_le_right (by linarith))
lemma aFun_1 {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1 / 2) : aFun t = t / 2 := by
  unfold aFun
  rw [max_eq_left (a := t / 2) (max_le (by linarith) (by linarith)), min_eq_right (by linarith)]
lemma aFun_2 {t : ℝ} (h0 : 1 / 2 ≤ t) (h : t ≤ 3 / 4) : aFun t = t - 1 / 4 := by
  unfold aFun
  rw [max_eq_left (a := t - 1 / 4) (by linarith), max_eq_right (by linarith),
    min_eq_right (by linarith)]
lemma aFun_3 {t : ℝ} (h0 : 3 / 4 ≤ t) (h : t ≤ 1) : aFun t = 2 * t - 1 := by
  unfold aFun
  rw [max_eq_right (a := t - 1 / 4) (by linarith), max_eq_right (by linarith),
    min_eq_right (by linarith)]

lemma aInv_le {t : ℝ} (h : t ≤ 0) : aInv t = t := by
  unfold aInv; rw [max_eq_left]; exact min_le_of_left_le (by linarith)
lemma aInv_ge {t : ℝ} (h : 1 ≤ t) : aInv t = t := by
  unfold aInv; rw [max_eq_left]; exact min_le_of_right_le (min_le_of_right_le (by linarith))
lemma aInv_1 {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1 / 4) : aInv t = 2 * t := by
  unfold aInv
  rw [min_eq_left (a := 2 * t) (le_min (by linarith) (by linarith)), max_eq_right (by linarith)]
lemma aInv_2 {t : ℝ} (h0 : 1 / 4 ≤ t) (h : t ≤ 1 / 2) : aInv t = t + 1 / 4 := by
  unfold aInv
  rw [min_eq_left (a := t + 1 / 4) (by linarith), min_eq_right (by linarith),
    max_eq_right (by linarith)]
lemma aInv_3 {t : ℝ} (h0 : 1 / 2 ≤ t) (h : t ≤ 1) : aInv t = (t + 1) / 2 := by
  unfold aInv
  rw [min_eq_right (a := t + 1 / 4) (by linarith), min_eq_right (by linarith),
    max_eq_right (by linarith)]

lemma aInv_aFun (t : ℝ) : aInv (aFun t) = t := by
  rcases le_total t 0 with h | h
  · rw [aFun_le h, aInv_le h]
  rcases le_total 1 t with h1 | h1
  · rw [aFun_ge h1, aInv_ge h1]
  rcases le_total t (1 / 2) with h2 | h2
  · rw [aFun_1 h h2, aInv_1 (by linarith) (by linarith)]; ring
  rcases le_total t (3 / 4) with h3 | h3
  · rw [aFun_2 h2 h3, aInv_2 (by linarith) (by linarith)]; ring
  · rw [aFun_3 h3 h1, aInv_3 (by linarith) (by linarith)]; ring

lemma aFun_aInv (t : ℝ) : aFun (aInv t) = t := by
  rcases le_total t 0 with h | h
  · rw [aInv_le h, aFun_le h]
  rcases le_total 1 t with h1 | h1
  · rw [aInv_ge h1, aFun_ge h1]
  rcases le_total t (1 / 4) with h2 | h2
  · rw [aInv_1 h h2, aFun_1 (by linarith) (by linarith)]; ring
  rcases le_total t (1 / 2) with h3 | h3
  · rw [aInv_2 h2 h3, aFun_2 (by linarith) (by linarith)]; ring
  · rw [aInv_3 h3 h1, aFun_3 (by linarith) (by linarith)]; ring

lemma aFun_mono : Monotone aFun := by
  intro s t h; unfold aFun
  exact min_le_min h (max_le_max (by linarith) (max_le_max (by linarith) (by linarith)))

lemma aInv_mono : Monotone aInv := by
  intro s t h; unfold aInv
  exact max_le_max h (min_le_min (by linarith) (min_le_min (by linarith) (by linarith)))

abbrev Hom := ℝ ≃o ℝ

noncomputable def α : Hom where
  toFun := aFun
  invFun := aInv
  left_inv := aInv_aFun
  right_inv := aFun_aInv
  map_rel_iff' := by
    intro s t
    constructor
    · intro h
      have := aInv_mono h
      simpa [aInv_aFun] using this
    · intro h; exact aFun_mono h

/-- The affine map `t ↦ (t+1)/2`. -/
noncomputable def ς : Hom where
  toFun t := (t + 1) / 2
  invFun t := 2 * t - 1
  left_inv t := by simp; ring
  right_inv t := by simp
  map_rel_iff' := by
    intro s t
    show (s + 1) / 2 ≤ (t + 1) / 2 ↔ s ≤ t
    constructor <;> intro h <;> linarith

lemma α_apply (t : ℝ) : α t = aFun t := rfl
lemma α_inv_apply (t : ℝ) : α⁻¹ t = aInv t := rfl
lemma ς_apply (t : ℝ) : ς t = (t + 1) / 2 := rfl
lemma ς_inv_apply (t : ℝ) : ς⁻¹ t = 2 * t - 1 := rfl
lemma mul_app (f g : Hom) (t : ℝ) : (f * g) t = f (g t) := rfl
lemma inv_app_self (f : Hom) (t : ℝ) : f⁻¹ (f t) = t := f.symm_apply_apply t
lemma app_inv_self (f : Hom) (t : ℝ) : f (f⁻¹ t) = t := f.apply_symm_apply t
lemma one_app (t : ℝ) : (1 : Hom) t = t := rfl

/-- conjugation by the affine map -/
noncomputable def shf (f : Hom) : Hom := ς * f * ς⁻¹

lemma shf_apply (f : Hom) (t : ℝ) : shf f t = (f (2 * t - 1) + 1) / 2 := rfl

/-- `f` is the identity outside `[0,1]`. -/
def Supp (f : Hom) : Prop := (∀ t ≤ 0, f t = t) ∧ ∀ t ≥ 1, f t = t

lemma supp_α : Supp α := ⟨fun _ h => aFun_le h, fun _ h => aFun_ge h⟩

lemma inv_fix {f : Hom} {t : ℝ} (h : f t = t) : f⁻¹ t = t := by
  conv_lhs => rw [← h]
  exact inv_app_self f t

lemma Supp.mul {f g : Hom} (hf : Supp f) (hg : Supp g) : Supp (f * g) :=
  ⟨fun t h => by rw [mul_app, hg.1 t h, hf.1 t h], fun t h => by rw [mul_app, hg.2 t h, hf.2 t h]⟩
lemma Supp.inv {f : Hom} (hf : Supp f) : Supp f⁻¹ :=
  ⟨fun t h => inv_fix (hf.1 t h), fun t h => inv_fix (hf.2 t h)⟩
lemma supp_one : Supp 1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma shf_le {f : Hom} (hf : Supp f) {t : ℝ} (h : t ≤ 1 / 2) : shf f t = t := by
  rw [shf_apply, hf.1 _ (by linarith)]; ring
lemma Supp.shf {f : Hom} (hf : Supp f) : Supp (shf f) :=
  ⟨fun t h => shf_le hf (by linarith), fun t h => by rw [shf_apply, hf.2 _ (by linarith)]; ring⟩

/-- `α⁻¹ (shf f) α = shf (shf f)`. -/
lemma conj_shf {f : Hom} (hf : Supp f) : α⁻¹ * shf f * α = shf (shf f) := by
  ext t
  rw [mul_app, mul_app]
  rcases le_total t (3 / 4) with h | h
  · have h1 : α t ≤ 1 / 2 := by
      have : α t ≤ α (3 / 4) := α.monotone h
      rw [α_apply (3 / 4), aFun_2 (by norm_num) (by norm_num)] at this; linarith
    rw [shf_le hf h1, inv_app_self, shf_apply, shf_le hf (by linarith)]; ring
  rcases le_total 1 t with h1 | h1
  · rw [supp_α.2 t h1, hf.shf.2 t h1, supp_α.inv.2 t h1, hf.shf.shf.2 t h1]
  · rw [α_apply, aFun_3 h h1, shf_apply (shf f)]
    set u := shf f (2 * t - 1)
    have hu1 : 1 / 2 ≤ u := by
      have h2 : shf f (1 / 2) ≤ shf f (2 * t - 1) := (shf f).monotone (by linarith)
      rwa [shf_le hf le_rfl] at h2
    have hu2 : u ≤ 1 := by
      have h2 : shf f (2 * t - 1) ≤ shf f 1 := (shf f).monotone (by linarith)
      rwa [hf.shf.2 1 (by norm_num)] at h2
    rw [α_inv_apply, aInv_3 hu1 hu2]

lemma commute_of_supp {f g : Hom} (c : ℝ) (hf : ∀ t ≥ c, f t = t) (hg : ∀ t ≤ c, g t = t) :
    f * g = g * f := by
  ext t
  rw [mul_app, mul_app]
  rcases le_total t c with h | h
  · have : f t ≤ c := by
      have := f.monotone h
      rwa [hf c le_rfl] at this
    rw [hg t h, hg _ this]
  · have : c ≤ g t := by
      have := g.monotone h
      rwa [hg c le_rfl] at this
    rw [hf t h, hf _ this]

lemma exists_rho : ∃ ρ : ThompsonF →* Hom, ρ (PresentedGroup.of 0) = α ∧
    ρ (PresentedGroup.of 1) = shf α := by
  have e1 : α⁻¹ * shf α * α = shf (shf α) := conj_shf supp_α
  have e2 : α⁻¹ ^ 2 * shf α * α ^ 2 = shf (shf (shf α)) := by
    rw [← conj_shf supp_α.shf, ← e1]; simp only [pow_two, mul_assoc]
  have hf : ∀ t ≥ (3 / 4 : ℝ), (α * (shf α)⁻¹) t = t := by
    intro t ht
    rw [mul_app]
    rcases le_total 1 t with h1 | h1
    · rw [supp_α.shf.inv.2 t h1, supp_α.2 t h1]
    · have : (shf α)⁻¹ t = (t + 1) / 2 := by
        rw [show (shf α)⁻¹ = ς * α⁻¹ * ς⁻¹ by simp [shf, mul_assoc], mul_app, mul_app, ς_inv_apply,
          α_inv_apply, aInv_3 (by linarith) (by linarith), ς_apply]; ring
      rw [this, α_apply, aFun_3 (by linarith) (by linarith)]; ring
  apply exists_hom
  · rw [e1]
    refine commute_of_supp (3 / 4) hf ?_
    intro t ht
    rw [shf_apply, shf_le supp_α (by linarith)]; ring
  · rw [e2]
    refine commute_of_supp (3 / 4) hf ?_
    intro t ht
    rw [shf_apply, shf_apply, shf_le supp_α (by linarith)]; ring

noncomputable def ρ : ThompsonF →* Hom := exists_rho.choose
lemma ρ_a : ρ a = α := exists_rho.choose_spec.1
lemma ρ_b : ρ b = shf α := exists_rho.choose_spec.2

lemma supp_ρ (g : ThompsonF) : Supp (ρ g) := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := Rels))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    fin_cases i
    · show Supp (ρ a); rw [ρ_a]; exact supp_α
    · show Supp (ρ b); rw [ρ_b]; exact supp_α.shf
  | one => rw [map_one]; exact supp_one
  | mul y z _ _ h1 h2 => rw [map_mul]; exact h1.mul h2
  | inv y _ h => rw [map_inv]; exact h.inv

lemma ρ_x_succ (n : ℕ) : ρ (x (n + 1)) = shf (ρ (x n)) := by
  induction n with
  | zero => rw [x_one, ρ_b, x_zero, ρ_a]
  | succ n ih =>
    rw [← conj_a n, map_mul, map_mul, map_inv, ρ_a, ih, conj_shf (supp_ρ _)]

lemma shf_mul (f g : Hom) : shf (f * g) = shf f * shf g := by unfold shf; group
lemma shf_one : shf 1 = 1 := by unfold shf; group
lemma shf_inj {f g : Hom} (h : shf f = shf g) : f = g := by
  unfold shf at h; exact mul_left_cancel (mul_right_cancel h)

lemma ρ_ev_succ (p : List ℕ) : ρ (ev (p.map (· + 1))) = shf (ρ (ev p)) := by
  induction p with
  | nil => simp [ev, shf_one]
  | cons n p ih => rw [List.map_cons, ev_cons, ev_cons, map_mul, map_mul, ih, ρ_x_succ, shf_mul]

lemma x_mul_pow (n i : ℕ) : x (n + 1) * x 0 ^ i = x 0 ^ i * x (n + 1 + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ (x 0) i, ← mul_assoc, ih, mul_assoc, x_mul_x (show 0 < n + 1 + i by omega)]
    exact (mul_assoc (x 0 ^ i) (x 0) _).symm

lemma extract (p : List ℕ) : ∃ (i : ℕ) (p' : List ℕ),
    ev p = x 0 ^ i * ev (p'.map (· + 1)) ∧ p'.length + i = p.length ∧
      (i = 0 → p'.sum + p.length = p.sum) := by
  induction p with
  | nil => exact ⟨0, [], by simp, by simp, by simp⟩
  | cons n p ih =>
    obtain ⟨i, p', h1, h2, h3⟩ := ih
    cases n with
    | zero =>
      refine ⟨i + 1, p', ?_, ?_, ?_⟩
      · rw [ev_cons, h1, pow_succ' (x 0) i]; exact (mul_assoc (x 0) (x 0 ^ i) _).symm
      · simp; omega
      · intro h; omega
    | succ n =>
      refine ⟨i, (n + i) :: p', ?_, ?_, ?_⟩
      · rw [ev_cons, h1, ← mul_assoc, x_mul_pow, mul_assoc, List.map_cons, ev_cons,
          show n + 1 + i = n + i + 1 by ring]
      · simp; omega
      · intro h; have := h3 h; simp; omega

lemma α_pow (i : ℕ) : (α ^ i) (1 / 4) = 1 / 4 / 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_app, ih, α_apply, aFun_1 (by positivity), pow_succ]
    · field_simp
    · have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      rw [div_le_iff₀ (by positivity)]; linarith

lemma extract_exp {i : ℕ} {p' : List ℕ} :
    ρ (x 0 ^ i * ev (p'.map (· + 1))) (1 / 4) = 1 / 4 / 2 ^ i := by
  rw [map_mul, mul_app, ρ_ev_succ, shf_le (supp_ρ _) (by norm_num), map_pow, x_zero, ρ_a, α_pow]

lemma ev_inj (N : ℕ) : ∀ (K : ℕ) (p q : List ℕ), p.length + q.length ≤ N → p.sum + q.sum ≤ K →
    ρ (ev p) = ρ (ev q) → ev p = ev q := by
  obtain ⟨σ, hσ⟩ := exists_shift
  have hσev : ∀ l : List ℕ, σ (ev l) = ev (l.map (· + 1)) := by
    intro l
    induction l with
    | nil => simp [ev]
    | cons n l ih => rw [ev_cons, map_mul, ih, hσ, List.map_cons, ev_cons]
  induction N with
  | zero =>
    intro K p q h _ _
    have hp : p = [] := List.length_eq_zero_iff.1 (by omega)
    have hq : q = [] := List.length_eq_zero_iff.1 (by omega)
    rw [hp, hq]
  | succ N ihN =>
    intro K
    induction K using Nat.strong_induction_on with
    | _ K ihK =>
      intro p q hl hs he
      by_cases h0 : p.length + q.length = 0
      · have hp : p = [] := List.length_eq_zero_iff.1 (by omega)
        have hq : q = [] := List.length_eq_zero_iff.1 (by omega)
        rw [hp, hq]
      obtain ⟨i, p', e1, l1, s1⟩ := extract p
      obtain ⟨j, q', e2, l2, s2⟩ := extract q
      have hij : i = j := by
        have h1 := @extract_exp i p'
        have h2 := @extract_exp j q'
        rw [← e1, he, e2, h2] at h1
        have h3 : (2 : ℝ) ^ j = 2 ^ i := by
          have e := h1
          rw [div_eq_div_iff (by positivity) (by positivity)] at e
          linarith
        exact (pow_right_injective₀ (by norm_num) (by norm_num) h3).symm
      subst hij
      have hρ : ρ (ev p') = ρ (ev q') := by
        rw [e1, e2, map_mul, map_mul] at he
        have := mul_left_cancel he
        rw [ρ_ev_succ, ρ_ev_succ] at this
        exact shf_inj this
      have hev : ev p' = ev q' := by
        by_cases hi : i = 0
        · have a1 := s1 hi
          have a2 := s2 hi
          exact ihK (p'.sum + q'.sum) (by omega) p' q' (by omega) le_rfl hρ
        · exact ihN (p'.sum + q'.sum) p' q' (by omega) le_rfl hρ
      rw [e1, e2, ← hσev, ← hσev, hev]

theorem ρ_injective : Function.Injective ρ := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨p, q, rfl⟩ := exists_fraction g
  rw [map_mul, map_inv, mul_inv_eq_one] at hg
  rw [ev_inj _ _ p q le_rfl le_rfl hg, mul_inv_cancel]

end H338294

end T2

section T3

namespace H338294

open OMA.S_mo_338294 hiding main

open Filter Topology

/-- One-sided affine germs along a family of filters. -/
def Ger (l : ℝ → Filter ℝ) (f : Hom) : Prop :=
  ∀ p, ∃ c : ℝ, ∀ᶠ t in l p, f t = f p + c * (t - p)

/-- A good family of one-sided neighbourhood filters. -/
structure Good (l : ℝ → Filter ℝ) : Prop where
  tend : ∀ (f : Hom) (p : ℝ), Tendsto f (l p) (l (f p))
  ne : ∀ p, (l p).NeBot
  off : ∀ p, ∀ᶠ t in l p, t ≠ p

lemma good_gt : Good (fun p => 𝓝[>] p) where
  tend f p := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (f.continuous.tendsto p).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact f.strictMono ht
  ne p := inferInstance
  off p := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ne_of_gt ht

lemma good_lt : Good (fun p => 𝓝[<] p) where
  tend f p := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (f.continuous.tendsto p).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact f.strictMono ht
  ne p := inferInstance
  off p := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ne_of_lt ht

variable {l : ℝ → Filter ℝ}

lemma ger_one : Ger l 1 := fun p => ⟨1, Eventually.of_forall fun t => by simp [one_app]⟩

lemma Ger.mul (hl : Good l) {f g : Hom} (hf : Ger l f) (hg : Ger l g) : Ger l (f * g) := by
  intro p
  obtain ⟨c, hc⟩ := hg p
  obtain ⟨d, hd⟩ := hf (g p)
  refine ⟨d * c, ?_⟩
  filter_upwards [hc, (hl.tend g p).eventually hd] with t h1 h2
  rw [mul_app, mul_app, h2, h1]; ring

lemma Ger.inv (hl : Good l) {f : Hom} (hf : Ger l f) : Ger l f⁻¹ := by
  intro q
  obtain ⟨c, hc⟩ := hf (f⁻¹ q)
  have hq : f (f⁻¹ q) = q := app_inv_self f q
  rw [hq] at hc
  have hc0 : c ≠ 0 := by
    intro h0
    have := hl.ne (f⁻¹ q)
    obtain ⟨t, h1, h2⟩ := (hc.and (hl.off _)).exists
    rw [h0] at h1
    apply h2
    apply f.injective
    rw [h1, hq]; ring
  refine ⟨c⁻¹, ?_⟩
  filter_upwards [(hl.tend f⁻¹ q).eventually hc] with t ht
  rw [app_inv_self] at ht
  have e : t - q = c * (f⁻¹ t - f⁻¹ q) := by linarith
  rw [e, ← mul_assoc, inv_mul_cancel₀ hc0]; ring

/-- Germs at a common fixed point commute. -/
lemma Ger.comm (hl : Good l) {f g : Hom} (hf : Ger l f) (hg : Ger l g) {p : ℝ}
    (hfp : f p = p) (hgp : g p = p) : ∀ᶠ t in l p, (f * g * f⁻¹ * g⁻¹) t = t := by
  obtain ⟨c, hc⟩ := hf p
  obtain ⟨d, hd⟩ := hg p
  rw [hfp] at hc; rw [hgp] at hd
  have hfl : Tendsto f (l p) (l p) := by simpa [hfp] using hl.tend f p
  have hgl : Tendsto g (l p) (l p) := by simpa [hgp] using hl.tend g p
  have hcomm : ∀ᶠ t in l p, f (g t) = g (f t) := by
    filter_upwards [hc, hd, hgl.eventually hc, hfl.eventually hd] with t h1 h2 h3 h4
    rw [h3, h4, h1, h2]; ring
  have hinv : Tendsto (fun t => f⁻¹ (g⁻¹ t)) (l p) (l p) := by
    have h1 : Tendsto (fun t => (f⁻¹ : Hom) t) (l p) (l p) := by
      have := hl.tend (f⁻¹ : Hom) p
      rwa [inv_fix hfp] at this
    have h2 : Tendsto (fun t => (g⁻¹ : Hom) t) (l p) (l p) := by
      have := hl.tend (g⁻¹ : Hom) p
      rwa [inv_fix hgp] at this
    exact h1.comp h2
  filter_upwards [hinv.eventually hcomm] with t ht
  rw [mul_app, mul_app, mul_app, ht, app_inv_self, app_inv_self]

/-- local formula gives a germ -/
lemma ger_of_local {f : Hom} {p c : ℝ} {s : Set ℝ} (hs : s ∈ l p)
    (h : ∀ t ∈ s, f t = f p + c * (t - p)) : ∃ c : ℝ, ∀ᶠ t in l p, f t = f p + c * (t - p) :=
  ⟨c, Filter.mem_of_superset hs h⟩

lemma ger_α_gt : Ger (fun p => 𝓝[>] p) α := by
  intro p
  simp only [α_apply]
  rcases lt_or_ge p 0 with h | h
  · refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT h] with t ht
    rw [aFun_le ht.2.le, aFun_le h.le]; ring
  rcases lt_or_ge p (1 / 2) with h1 | h1
  · refine ⟨1 / 2, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT h1] with t ht
    rw [aFun_1 (by linarith [ht.1]) ht.2.le, aFun_1 h h1.le]; ring
  rcases lt_or_ge p (3 / 4) with h2 | h2
  · refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT h2] with t ht
    rw [aFun_2 (by linarith [ht.1]) ht.2.le, aFun_2 h1 h2.le]; ring
  rcases lt_or_ge p 1 with h3 | h3
  · refine ⟨2, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT h3] with t ht
    rw [aFun_3 (by linarith [ht.1]) ht.2.le, aFun_3 h2 h3.le]; ring
  · refine ⟨1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [aFun_ge (by linarith [Set.mem_Ioi.1 ht]), aFun_ge h3]; ring

lemma ger_α_lt : Ger (fun p => 𝓝[<] p) α := by
  intro p
  simp only [α_apply]
  rcases lt_or_ge 1 p with h | h
  · refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT h] with t ht
    rw [aFun_ge ht.1.le, aFun_ge h.le]; ring
  rcases lt_or_ge (3 / 4) p with h1 | h1
  · refine ⟨2, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT h1] with t ht
    rw [aFun_3 ht.1.le (by linarith [ht.2]), aFun_3 h1.le h]; ring
  rcases lt_or_ge (1 / 2) p with h2 | h2
  · refine ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT h2] with t ht
    rw [aFun_2 ht.1.le (by linarith [ht.2]), aFun_2 h2.le h1]; ring
  rcases lt_or_ge 0 p with h3 | h3
  · refine ⟨1 / 2, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT h3] with t ht
    rw [aFun_1 ht.1.le (by linarith [ht.2]), aFun_1 h3.le h2]; ring
  · refine ⟨1, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [aFun_le (by linarith [Set.mem_Iio.1 ht]), aFun_le h3]; ring

lemma ger_ς : Ger l ς := fun p => ⟨1 / 2, Eventually.of_forall fun t => by
  rw [ς_apply, ς_apply]; ring⟩

lemma ger_shf (hl : Good l) {f : Hom} (hf : Ger l f) : Ger l (shf f) :=
  (ger_ς.mul hl hf).mul hl (ger_ς.inv hl)

lemma ger_ρ (hl : Good l) (hα : Ger l α) (g : ThompsonF) : Ger l (ρ g) := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := Rels))) := by
    rw [PresentedGroup.closure_range_of]; trivial
  induction hg using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    fin_cases i
    · show Ger l (ρ a); rw [ρ_a]; exact hα
    · show Ger l (ρ b); rw [ρ_b]; exact ger_shf hl hα
  | one => rw [map_one]; exact ger_one
  | mul y z _ _ h1 h2 => rw [map_mul]; exact h1.mul hl h2
  | inv y _ h => rw [map_inv]; exact h.inv hl

lemma ger_gt (g : ThompsonF) : Ger (fun p => 𝓝[>] p) (ρ g) := ger_ρ good_gt ger_α_gt g
lemma ger_lt (g : ThompsonF) : Ger (fun p => 𝓝[<] p) (ρ g) := ger_ρ good_lt ger_α_lt g

end H338294

end T3

section T4

namespace H338294

open OMA.S_mo_338294 hiding main

open Filter Topology
open scoped commutatorElement

section
variable {G P : Type*} [Group G] [Group P] (θ : G →* Hom) (φ : G →* P)

def Full (W : Subgroup G) : Prop := W.map φ = ⊤

/-- Pointwise fixator. -/
def fixS (S : Set ℝ) : Subgroup G where
  carrier := {g | ∀ s ∈ S, θ g s = s}
  one_mem' := fun s _ => by rw [map_one]; rfl
  mul_mem' := fun {g h} hg hh s hs => by rw [map_mul, mul_app, hh s hs, hg s hs]
  inv_mem' := fun {g} hg s hs => by rw [map_inv]; exact inv_fix (hg s hs)

/-- Elements acting trivially along a filter. -/
def germS (F : Filter ℝ) : Subgroup G where
  carrier := {g | ∀ᶠ s in F, θ g s = s}
  one_mem' := Eventually.of_forall fun s => by rw [map_one]; rfl
  mul_mem' := fun {g h} hg hh => by
    filter_upwards [hg, hh] with s h1 h2
    rw [map_mul, mul_app, h2, h1]
  inv_mem' := fun {g} hg => by
    filter_upwards [hg] with s h1
    rw [map_inv]; exact inv_fix h1

lemma mem_fixS {S : Set ℝ} {g : G} : g ∈ fixS θ S ↔ ∀ s ∈ S, θ g s = s := Iff.rfl
lemma mem_germS {F : Filter ℝ} {g : G} : g ∈ germS θ F ↔ ∀ᶠ s in F, θ g s = s := Iff.rfl

variable {φ}

lemma Full.mono {W V : Subgroup G} (h : Full φ W) (hWV : W ≤ V) : Full φ V := by
  unfold Full at *
  exact top_le_iff.1 (h ▸ Subgroup.map_mono hWV)

lemma Full.sec {W : Subgroup G} (h : Full φ W) : ∃ m : P → G, ∀ y, m y ∈ W ∧ φ (m y) = y := by
  have : ∀ y : P, ∃ g, g ∈ W ∧ φ g = y := by
    intro y
    have hy : y ∈ W.map φ := by rw [h]; trivial
    exact Subgroup.mem_map.1 hy
  choose m hm using this
  exact ⟨m, hm⟩

lemma full_of_comm (hP : ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆ = ⊤) {V V' W : Subgroup G}
    (hV : Full φ V) (hV' : Full φ V') (h : ∀ y ∈ V, ∀ z ∈ V', ⁅y, z⁆ ∈ W) : Full φ W := by
  have h1 : ⁅V, V'⁆ ≤ W := Subgroup.commutator_le.2 h
  have h2 : Full φ ⁅V, V'⁆ := by
    unfold Full at *
    rw [Subgroup.map_commutator, hV, hV', hP]
  exact h2.mono h1

lemma full_closure {m : P → G} (hm : ∀ y, φ (m y) = y) :
    Full φ (Subgroup.closure (Set.range m)) := by
  unfold Full
  rw [eq_top_iff]
  intro y _
  exact Subgroup.mem_map.2 ⟨m y, Subgroup.subset_closure ⟨y, rfl⟩, hm y⟩

variable {θ}

lemma full_germ (hP : ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆ = ⊤) {l : ℝ → Filter ℝ} (hl : Good l)
    (hg : ∀ g, Ger l (θ g)) {W : Subgroup G} (hW : Full φ W) {p : ℝ} (hp : ∀ g ∈ W, θ g p = p) :
    Full φ (W ⊓ germS θ (l p)) := by
  refine full_of_comm hP hW hW ?_
  intro y hy z hz
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · rw [commutatorElement_def]
    exact W.mul_mem (W.mul_mem (W.mul_mem hy hz) (W.inv_mem hy)) (W.inv_mem hz)
  · rw [mem_germS, commutatorElement_def]
    simp only [map_mul, map_inv]
    exact (hg y).comm hl (hg z) (hp y hy) (hp z hz)

variable [Finite P]

/-- Extend the trivial region to the right of a point. -/
lemma full_right (hP : ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆ = ⊤)
    (hg : ∀ g, Ger (fun p => 𝓝[>] p) (θ g)) {L : Subgroup G} {t : ℝ}
    (h : Full φ (L ⊓ fixS θ (Set.Iic t))) : ∃ u > t, Full φ (L ⊓ fixS θ (Set.Iic u)) := by
  have h1 := full_germ hP good_gt hg h (p := t) (fun g hgm => (Subgroup.mem_inf.1 hgm).2 t (Set.mem_Iic.2 le_rfl))
  obtain ⟨m, hm⟩ := h1.sec
  have h2 : ∀ᶠ s in 𝓝[>] t, ∀ y, θ (m y) s = s := by
    rw [eventually_all]
    intro y
    exact (Subgroup.mem_inf.1 (hm y).1).2
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h2
  have hu' : t < u := hu
  refine ⟨(t + u) / 2, by linarith, ?_⟩
  refine (full_closure (fun y => (hm y).2)).mono ?_
  rw [Subgroup.closure_le]
  rintro _ ⟨y, rfl⟩
  have hy := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 (hm y).1).1)
  refine Subgroup.mem_inf.2 ⟨hy.1, ?_⟩
  intro s hs
  rcases le_or_gt s t with hst | hst
  · exact hy.2 s hst
  · exact hsub ⟨hst, by have : s ≤ (t + u) / 2 := hs; linarith⟩ y

/-- In a component, some element moves `c` beyond `d`. -/
lemma exists_move {L : Subgroup G} {a b c d : ℝ}
    (hac : a < c) (hdb : d < b)
    (hno : ∀ s, a < s → s < b → ∃ g ∈ L, θ g s ≠ s) : ∃ h ∈ L, d < θ h c := by
  by_contra hcon
  push Not at hcon
  let S : Set ℝ := {s | ∃ h ∈ L, θ h c = s}
  have hne : S.Nonempty := ⟨c, 1, L.one_mem, by rw [map_one]; rfl⟩
  have hbd : BddAbove S := ⟨d, by rintro s ⟨h, hh, rfl⟩; exact hcon h hh⟩
  have h1 : c ≤ sSup S := le_csSup hbd ⟨1, L.one_mem, by rw [map_one]; rfl⟩
  have h2 : sSup S ≤ d := csSup_le hne (by rintro s ⟨h, hh, rfl⟩; exact hcon h hh)
  have hle : ∀ g ∈ L, θ g (sSup S) ≤ sSup S := by
    intro g hg
    have : sSup S ≤ (θ g)⁻¹ (sSup S) := by
      apply csSup_le hne
      rintro s ⟨h, hh, rfl⟩
      have h3 : θ (g * h) c ≤ sSup S := le_csSup hbd ⟨g * h, L.mul_mem hg hh, rfl⟩
      have h4 := ((θ g)⁻¹).monotone h3
      rwa [map_mul, mul_app, inv_app_self] at h4
    have h5 := (θ g).monotone this
    rwa [app_inv_self] at h5
  obtain ⟨g, hg, hgs⟩ := hno (sSup S) (by linarith) (by linarith)
  apply hgs
  apply le_antisymm (hle g hg)
  have h3 := hle g⁻¹ (L.inv_mem hg)
  have h4 := (θ g).monotone h3
  rwa [map_inv, app_inv_self] at h4

/-- Pass a whole component. -/
lemma full_component (hP : ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆ = ⊤)
    (hg : ∀ g, Ger (fun p => 𝓝[>] p) (θ g)) (hg' : ∀ g, Ger (fun p => 𝓝[<] p) (θ g))
    {L : Subgroup G} {a b : ℝ} (hab : a < b) (hb : ∀ g ∈ L, θ g b = b)
    (hno : ∀ s, a < s → s < b → ∃ g ∈ L, θ g s ≠ s)
    (h : Full φ (L ⊓ fixS θ (Set.Iic a))) : Full φ (L ⊓ fixS θ (Set.Iic b)) := by
  obtain ⟨c₀, hc₀, h1⟩ := full_right hP hg h
  -- choose `c` in `(a, b)`
  obtain ⟨c, hac, hcb, h1⟩ : ∃ c, a < c ∧ c < b ∧ Full φ (L ⊓ fixS θ (Set.Iic c)) := by
    refine ⟨min c₀ ((a + b) / 2), lt_min hc₀ (by linarith),
      lt_of_le_of_lt (min_le_right _ _) (by linarith), h1.mono ?_⟩
    intro g hgm
    obtain ⟨e1, e2⟩ := Subgroup.mem_inf.1 hgm
    exact Subgroup.mem_inf.2 ⟨e1, fun s hs =>
      e2 s (Set.mem_Iic.2 (le_trans (Set.mem_Iic.1 hs) (min_le_left _ _)))⟩
  have h2 := full_germ hP good_lt hg' h1 (p := b) (fun g hgm => hb g (Subgroup.mem_inf.1 hgm).1)
  obtain ⟨m, hm⟩ := h2.sec
  have h3 : ∀ᶠ s in 𝓝[<] b, ∀ y, θ (m y) s = s := by
    rw [eventually_all]
    intro y
    exact (Subgroup.mem_inf.1 (hm y).1).2
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 h3
  have hu' : u < b := hu
  let d := (u + b) / 2
  have hdb : d < b := by show (u + b) / 2 < b; linarith
  have hud : u < d := by show u < (u + b) / 2; linarith
  let V : Subgroup G := L ⊓ fixS θ (Set.Iic c) ⊓ fixS θ (Set.Icc d b)
  have hV : Full φ V := by
    refine (full_closure (fun y => (hm y).2)).mono ?_
    rw [Subgroup.closure_le]
    rintro _ ⟨y, rfl⟩
    have hy := Subgroup.mem_inf.1 (hm y).1
    refine Subgroup.mem_inf.2 ⟨hy.1, ?_⟩
    intro s hs
    rcases lt_or_eq_of_le hs.2 with h4 | h4
    · exact hsub ⟨lt_of_lt_of_le hud hs.1, h4⟩ y
    · rw [h4]; exact hb _ (Subgroup.mem_inf.1 hy.1).1
  obtain ⟨k, hk, hkc⟩ := exists_move hac hdb hno
  let V' : Subgroup G := V.map (MulAut.conj k).toMonoidHom
  have hV' : Full φ V' := by
    unfold Full
    rw [eq_top_iff]
    intro y _
    obtain ⟨g, hgV, hgy⟩ : ∃ g ∈ V, φ g = (φ k)⁻¹ * y * φ k := by
      have : (φ k)⁻¹ * y * φ k ∈ V.map φ := by rw [hV]; trivial
      exact Subgroup.mem_map.1 this
    refine Subgroup.mem_map.2 ⟨k * g * k⁻¹, Subgroup.mem_map.2 ⟨g, hgV, ?_⟩, ?_⟩
    · simp
    · rw [map_mul, map_mul, map_inv, hgy]; group
  refine full_of_comm hP hV hV' ?_
  intro y hy z hz
  obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.1 hz
  have ew : (MulAut.conj k).toMonoidHom w = k * w * k⁻¹ := by simp
  rw [ew]
  obtain ⟨hy1, hy3⟩ := Subgroup.mem_inf.1 hy
  obtain ⟨hy1, hy2⟩ := Subgroup.mem_inf.1 hy1
  obtain ⟨hw1, hw3⟩ := Subgroup.mem_inf.1 hw
  obtain ⟨hw1, hw2⟩ := Subgroup.mem_inf.1 hw1
  set z := k * w * k⁻¹ with hzdef
  have hzL : z ∈ L := L.mul_mem (L.mul_mem hk hw1) (L.inv_mem hk)
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
  · rw [commutatorElement_def]
    exact L.mul_mem (L.mul_mem (L.mul_mem hy1 hzL) (L.inv_mem hy1)) (L.inv_mem hzL)
  -- `z` is trivial on `(-∞, d]`
  have hzd : ∀ s ≤ d, θ z s = s := by
    intro s hs
    have h5 : θ k⁻¹ s ≤ c := by
      have h6 := ((θ k)⁻¹).monotone (hs.trans hkc.le)
      rw [inv_app_self] at h6
      rwa [map_inv]
    rw [hzdef, map_mul, map_mul, mul_app, mul_app, hw2 _ h5, map_inv, app_inv_self]
  have hyd : ∀ s, d ≤ s → s ≤ b → θ y s = s := fun s h5 h6 => hy3 s ⟨h5, h6⟩
  have hcomm : ∀ s ≤ b, θ y (θ z s) = θ z (θ y s) := by
    intro s hs
    rcases le_total s d with h5 | h5
    · have h6 : θ y s ≤ d := by
        have := (θ y).monotone h5
        rwa [hyd d le_rfl hdb.le] at this
      rw [hzd s h5, hzd _ h6]
    · have h6 : d ≤ θ z s := by
        have := (θ z).monotone h5
        rwa [hzd d le_rfl] at this
      have h7 : θ z s ≤ b := by
        have := (θ z).monotone hs
        rwa [hb z hzL] at this
      rw [hyd s h5 hs, hyd _ h6 h7]
  intro s hs
  have hs' : s ≤ b := hs
  rw [commutatorElement_def]
  simp only [map_mul, map_inv, mul_app]
  have h8 : (θ y)⁻¹ ((θ z)⁻¹ s) ≤ b := by
    have h9 := ((θ z)⁻¹).monotone hs'
    rw [inv_fix (hb z hzL)] at h9
    have h10 := ((θ y)⁻¹).monotone h9
    rwa [inv_fix (hb y hy1)] at h10
  rw [hcomm _ h8, app_inv_self, app_inv_self]

end

end H338294

end T4

section T5

namespace H338294

open OMA.S_mo_338294 hiding main

open Filter Topology
open scoped commutatorElement

section
variable {G P : Type*} [Group G] [Group P] {θ : G →* Hom} {φ : G →* P}

lemma full_down {L : Subgroup G} {s t : ℝ} (hst : s ≤ t)
    (h : Full φ (L ⊓ fixS θ (Set.Iic t))) : Full φ (L ⊓ fixS θ (Set.Iic s)) := by
  refine h.mono ?_
  intro g hg
  obtain ⟨e1, e2⟩ := Subgroup.mem_inf.1 hg
  exact Subgroup.mem_inf.2 ⟨e1, fun r hr => e2 r (Set.mem_Iic.2 (le_trans (Set.mem_Iic.1 hr) hst))⟩

variable [Finite P]

theorem exists_full_trivial (hP : ⁅(⊤ : Subgroup P), (⊤ : Subgroup P)⁆ = ⊤)
    (hg : ∀ g, Ger (fun p => 𝓝[>] p) (θ g)) (hg' : ∀ g, Ger (fun p => 𝓝[<] p) (θ g))
    (hs : ∀ g, Supp (θ g)) (hφ : Function.Surjective φ) :
    ∃ W : Subgroup G, Full φ W ∧ ∀ g ∈ W, θ g = 1 := by
  choose m hm using hφ
  let L : Subgroup G := Subgroup.closure (Set.range m)
  have hL : Full φ L := full_closure hm
  have hmL : ∀ y, m y ∈ L := fun y => Subgroup.subset_closure ⟨y, rfl⟩
  let T : Set ℝ := {t | Full φ (L ⊓ fixS θ (Set.Iic t))}
  have h0 : (0 : ℝ) ∈ T := by
    show Full φ _
    refine hL.mono ?_
    intro g hgL
    exact Subgroup.mem_inf.2 ⟨hgL, fun r hr => (hs g).1 r hr⟩
  have hdown : ∀ t ∈ T, ∀ s ≤ t, s ∈ T := fun t ht s hst => full_down hst ht
  have h1 : (1 : ℝ) ∈ T := by
    by_contra h1
    have hlt : ∀ t ∈ T, t ≤ 1 := by
      intro t ht
      by_contra hcon
      exact h1 (hdown t ht 1 (not_le.1 hcon).le)
    have hbdd : BddAbove T := ⟨1, hlt⟩
    let s := sSup T
    have hs0 : 0 ≤ s := le_csSup hbdd h0
    have hs1 : s ≤ 1 := csSup_le ⟨0, h0⟩ hlt
    have hTs : ∀ u < s, u ∈ T := by
      intro u hu
      obtain ⟨t, ht, hut⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ hu
      exact hdown t ht u hut.le
    -- the common fixed points
    let Fx : Set ℝ := {t | ∀ g ∈ L, θ g t = t}
    have hcl : IsClosed Fx := by
      have : Fx = ⋂ g ∈ L, {t | θ g t = t} := by
        ext t; simp [Fx]
      rw [this]
      exact isClosed_biInter fun g _ => isClosed_eq (θ g).continuous continuous_id
    have hF0 : (0 : ℝ) ∈ Fx := fun g _ => (hs g).1 0 le_rfl
    have hF1 : (1 : ℝ) ∈ Fx := fun g _ => (hs g).2 1 le_rfl
    have hbelow : ∀ q : ℝ, 0 ≤ q → ∃ a ∈ Fx, a ≤ q ∧ ∀ u ∈ Fx, u ≤ q → u ≤ a := by
      intro q hq
      have hbd : BddAbove (Fx ∩ Set.Iic q) := ⟨q, fun u hu => hu.2⟩
      have := (hcl.inter isClosed_Iic).csSup_mem ⟨0, hF0, hq⟩ hbd
      exact ⟨_, this.1, this.2, fun u hu huq => le_csSup hbd ⟨hu, huq⟩⟩
    have habove : ∀ q : ℝ, q ≤ 1 → ∃ a ∈ Fx, q ≤ a ∧ ∀ u ∈ Fx, q ≤ u → a ≤ u := by
      intro q hq
      have hbd : BddBelow (Fx ∩ Set.Ici q) := ⟨q, fun u hu => hu.2⟩
      have := (hcl.inter isClosed_Ici).csInf_mem ⟨1, hF1, hq⟩ hbd
      exact ⟨_, this.1, this.2, fun u hu huq => csInf_le hbd ⟨hu, huq⟩⟩
    have hsT : s ∈ T := by
      by_cases hsF : s ∈ Fx
      · rcases eq_or_lt_of_le hs0 with hs00 | hs00
        · rw [← hs00]; exact h0
        by_cases hall : ∀ᶠ t in 𝓝[<] s, ∀ y, θ (m y) t = t
        · obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hall
          have hu' : u < s := hu
          have hLfix : L ≤ fixS θ (Set.Ioo u s) := by
            rw [Subgroup.closure_le]
            rintro _ ⟨y, rfl⟩ r hr
            exact hsub hr y
          have ht := hTs ((u + s) / 2) (by linarith)
          show Full φ _
          refine Full.mono ht ?_
          intro g hgm
          obtain ⟨e1, e2⟩ := Subgroup.mem_inf.1 hgm
          refine Subgroup.mem_inf.2 ⟨e1, ?_⟩
          intro r hr
          have hr' : r ≤ s := hr
          rcases eq_or_lt_of_le hr' with h3 | h3
          · rw [h3]; exact hsF g e1
          rcases le_or_gt r ((u + s) / 2) with h4 | h4
          · exact e2 r h4
          · exact hLfix e1 r ⟨by linarith, h3⟩
        · rw [eventually_all] at hall
          push Not at hall
          obtain ⟨y, hy⟩ := hall
          obtain ⟨c, hc⟩ := hg' (m y) s
          rw [hsF (m y) (hmL y)] at hc
          have hc1 : c ≠ 1 := by
            rintro rfl
            have hev : ∀ᶠ t in 𝓝[<] s, θ (m y) t = t := by
              filter_upwards [hc] with t ht
              rw [ht]; ring
            exact hy (hev.mono fun t ht h => h ht)
          have hne : ∀ᶠ t in 𝓝[<] s, θ (m y) t ≠ t := by
            filter_upwards [hc, good_lt.off s] with t ht hts hcon
            rw [hcon] at ht
            have : (c - 1) * (t - s) = 0 := by linarith
            rcases mul_eq_zero.1 this with h5 | h5
            · exact hc1 (by linarith)
            · exact hts (by linarith)
          obtain ⟨u, hu, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hne
          have hu' : u < s := hu
          obtain ⟨a, haF, haq, hamax⟩ := hbelow (max u 0) (le_max_right _ _)
          have has : a < s := lt_of_le_of_lt haq (max_lt hu' hs00)
          refine full_component hP hg hg' has hsF ?_ (hTs a has)
          intro r har hrs
          by_cases hrq : r ≤ max u 0
          · by_contra hcon
            push Not at hcon
            exact absurd (hamax r hcon hrq) (not_le.2 har)
          · exact ⟨m y, hmL y, hsub ⟨lt_of_le_of_lt (le_max_left _ _) (not_le.1 hrq), hrs⟩⟩
      · obtain ⟨a, haF, haq, hamax⟩ := hbelow s hs0
        obtain ⟨b, hbF, hbq, hbmin⟩ := habove s hs1
        have has : a < s := lt_of_le_of_ne haq (fun h => hsF (h ▸ haF))
        have hsb : s < b := lt_of_le_of_ne hbq (fun h => hsF (h ▸ hbF))
        have hbT : b ∈ T := by
          refine full_component hP hg hg' (has.trans hsb) hbF ?_ (hTs a has)
          intro r har hrb
          by_contra hcon
          push Not at hcon
          rcases le_total r s with h3 | h3
          · exact absurd (hamax r hcon h3) (not_le.2 har)
          · exact absurd (hbmin r hcon h3) (not_le.2 hrb)
        exact absurd (le_csSup hbdd hbT) (not_le.2 hsb)
    obtain ⟨u, hu, huT⟩ := full_right hP hg hsT
    exact absurd (le_csSup hbdd huT) (not_le.2 hu)
  refine ⟨_, h1, ?_⟩
  intro g hgm
  obtain ⟨e1, e2⟩ := Subgroup.mem_inf.1 hgm
  ext t
  rcases le_total t 1 with h | h
  · exact e2 t h
  · exact (hs g).2 t h

end

theorem main : ∀ (H : Subgroup ThompsonF) (N : Subgroup H) [N.Normal],
    Finite (H ⧸ N) → Group.IsSolvable (H ⧸ N) := by
  intro H N _ hfin
  by_contra hns
  -- the derived series stabilises
  obtain ⟨n, hn⟩ : ∃ n, derivedSeries (H ⧸ N) (n + 1) = derivedSeries (H ⧸ N) n := by
    by_contra hcon
    push Not at hcon
    have hanti : StrictAnti (derivedSeries (H ⧸ N)) := by
      apply strictAnti_nat_of_succ_lt
      intro n
      exact lt_of_le_of_ne (by
        rw [derivedSeries_succ]
        exact Subgroup.commutator_le_right _ _) (hcon n)
    exact not_injective_infinite_finite _ hanti.injective
  set D := derivedSeries (H ⧸ N) n with hD
  have hDne : D ≠ ⊥ := fun h => hns ⟨⟨n, h⟩⟩
  have hDD : ⁅D, D⁆ = D := by rw [derivedSeries_succ] at hn; exact hn
  have hP : ⁅(⊤ : Subgroup D), (⊤ : Subgroup D)⁆ = ⊤ := by
    apply Subgroup.map_injective D.subtype_injective
    rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype, hDD]
  let K : Subgroup H := D.comap (QuotientGroup.mk' N)
  let φ : K →* D := (QuotientGroup.mk' N).subgroupComap D
  have hφ : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨⟨g, hy⟩, rfl⟩
  let θ : K →* Hom := (ρ.comp H.subtype).comp K.subtype
  have hθ : Function.Injective θ :=
    (ρ_injective.comp H.subtype_injective).comp K.subtype_injective
  obtain ⟨W, hW, hW1⟩ := exists_full_trivial (θ := θ) (φ := φ) hP
    (fun g => ger_gt _) (fun g => ger_lt _) (fun g => supp_ρ _) hφ
  have hWb : W = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro g hgW
    apply hθ
    rw [hW1 g hgW, map_one]
  rw [hWb] at hW
  unfold Full at hW
  rw [Subgroup.map_bot] at hW
  apply hDne
  rw [Subgroup.eq_bot_iff_forall]
  intro y hy
  have : (⟨y, hy⟩ : D) ∈ (⊥ : Subgroup D) := by rw [hW]; trivial
  simpa using this

end H338294

end T5

theorem OMA.solution : type_of% @OMA.S_mo_338294.main :=
  H338294.main
