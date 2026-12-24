import OMAStatements.S_mo_425698
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_425698

variable {n : ℕ} {g ginv : Fin n → Fin n → (Fin n → ℝ) → ℝ}

lemma G_ir (i : Fin n) (u : Unit) : coneG n g (Sum.inl i) (Sum.inr u) = fun _ => 0 := rfl
lemma G_ri (i : Fin n) (u : Unit) : coneG n g (Sum.inr u) (Sum.inl i) = fun _ => 0 := rfl
lemma G_rr (u v : Unit) : coneG n g (Sum.inr u) (Sum.inr v) = fun _ => 1 := rfl
lemma I_ii (i j : Fin n) (x t) : coneInv n ginv (Sum.inl i) (Sum.inl j) (x, t) = (t ^ 2)⁻¹ * ginv i j x := rfl
lemma I_ir (i : Fin n) (u : Unit) (p) : coneInv n ginv (Sum.inl i) (Sum.inr u) p = 0 := rfl
lemma I_ri (i : Fin n) (u : Unit) (p) : coneInv n ginv (Sum.inr u) (Sum.inl i) p = 0 := rfl
lemma I_rr (u v : Unit) (p) : coneInv n ginv (Sum.inr u) (Sum.inr v) p = 1 := rfl

lemma D_const (a : Fin n ⊕ Unit) (c : ℝ) (p) : cDeriv a (fun _ => c) p = 0 := by
  cases a <;> simp [cDeriv]

lemma D_i (a i j : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    cDeriv (Sum.inl a) (coneG n g (Sum.inl i) (Sum.inl j)) (x, t) = t ^ 2 * bDeriv a (g i j) x := by
  simp only [cDeriv, bDeriv, coneG]
  exact deriv_const_mul_field _

lemma D_r (u : Unit) (i j : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    cDeriv (Sum.inr u) (coneG n g (Sum.inl i) (Sum.inl j)) (x, t) = 2 * t * g i j x := by
  simp only [cDeriv, coneG]
  rw [deriv_mul_const_field]; simp

section
variable (hs : ∀ i j y, g i j y = g j i y)
  (hi : ∀ i j y, (∑ k : Fin n, g i k y * ginv k j y) = if i = j then 1 else 0)
include hi

lemma inv' (i j : Fin n) (y) : (∑ k : Fin n, ginv i k y * g k j y) = if i = j then 1 else 0 := by
  have h : (Matrix.of fun i j => g i j y) * (Matrix.of fun i j => ginv i j y) = 1 := by
    ext a b; simp [Matrix.mul_apply, Matrix.one_apply, hi]
  have h2 := mul_eq_one_comm.mp h
  have h3 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) h2
  simpa [Matrix.mul_apply, Matrix.one_apply] using h3

omit hi in
lemma C_rrr (u v w : Unit) (x : Fin n → ℝ) (t : ℝ) :
    cChris n (coneG n g) (coneInv n ginv) (Sum.inr u) (Sum.inr v) (Sum.inr w) (x, t) = 0 := by
  simp [cChris, G_ir, G_ri, G_rr, I_ii, I_ir, I_ri, I_rr, D_const]
omit hi in
lemma C_rri (u v : Unit) (i : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    cChris n (coneG n g) (coneInv n ginv) (Sum.inr u) (Sum.inr v) (Sum.inl i) (x, t) = 0 := by
  simp [cChris, G_ir, G_ri, G_rr, I_ii, I_ir, I_ri, I_rr, D_const]
omit hi in
lemma C_rir (u v : Unit) (i : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    cChris n (coneG n g) (coneInv n ginv) (Sum.inr u) (Sum.inl i) (Sum.inr v) (x, t) = 0 := by
  simp [cChris, G_ir, G_ri, G_rr, I_ii, I_ir, I_ri, I_rr, D_const]
omit hi in
lemma C_irr (u v : Unit) (i : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    cChris n (coneG n g) (coneInv n ginv) (Sum.inl i) (Sum.inr u) (Sum.inr v) (x, t) = 0 := by
  simp [cChris, G_ir, G_ri, G_rr, I_ii, I_ir, I_ri, I_rr, D_const]
omit hi in
lemma C_rii (u : Unit) (i j : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    cChris n (coneG n g) (coneInv n ginv) (Sum.inr u) (Sum.inl i) (Sum.inl j) (x, t) = -t * g i j x := by
  simp [cChris, G_ir, G_ri, G_rr, I_ii, I_ir, I_ri, I_rr, D_const, D_r]
  ring
omit hi in
lemma C_iii (k i j : Fin n) (x : Fin n → ℝ) (t : ℝ) (ht : t ≠ 0) :
    cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inl i) (Sum.inl j) (x, t) = bChris n g ginv k i j x := by
  simp only [cChris, bChris, Fintype.sum_sum_type, I_ii, I_ir, D_i, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  field_simp
include hs
lemma C_iri (u : Unit) (k j : Fin n) (x : Fin n → ℝ) (t : ℝ) (ht : t ≠ 0) :
    cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inr u) (Sum.inl j) (x, t) = if k = j then t⁻¹ else 0 := by
  have h : ∀ d, (t ^ 2)⁻¹ * ginv k d x * (2 * t * g j d x) = 2 * t⁻¹ * (ginv k d x * g d j x) := by
    intro d; rw [hs j d]; field_simp
  simp only [cChris, Fintype.sum_sum_type, I_ii, I_ir, G_ri, G_ir, D_const, D_r, zero_mul, Finset.sum_const_zero, add_zero, sub_zero, h, ← Finset.mul_sum, inv' hi]
  split_ifs <;> ring
lemma C_iir (u : Unit) (k j : Fin n) (x : Fin n → ℝ) (t : ℝ) (ht : t ≠ 0) :
    cChris n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inl j) (Sum.inr u) (x, t) = if k = j then t⁻¹ else 0 := by
  have h : ∀ d, (t ^ 2)⁻¹ * ginv k d x * (2 * t * g j d x) = 2 * t⁻¹ * (ginv k d x * g d j x) := by
    intro d; rw [hs j d]; field_simp
  simp only [cChris, Fintype.sum_sum_type, I_ii, I_ir, G_ri, G_ir, D_const, D_r, zero_mul, Finset.sum_const_zero, add_zero, zero_add, sub_zero, h, ← Finset.mul_sum, inv' hi]
  split_ifs <;> ring

omit hi in
lemma bC_symm (k i j : Fin n) (x : Fin n → ℝ) : bChris n g ginv k i j x = bChris n g ginv k j i x := by
  have : g i j = g j i := funext (hs i j)
  simp only [bChris, this]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

lemma lower (i j k : Fin n) (x : Fin n → ℝ) :
    ∑ e, g i e x * bChris n g ginv e j k x =
      1 / 2 * (bDeriv j (g k i) x + bDeriv k (g j i) x - bDeriv i (g j k) x) := by
  simp only [bChris, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ d e, g i e x * (1 / 2 * (ginv e d x * (bDeriv j (g k d) x + bDeriv k (g j d) x - bDeriv d (g j k) x)))
     = (g i e x * ginv e d x) * (1 / 2 * (bDeriv j (g k d) x + bDeriv k (g j d) x - bDeriv d (g j k) x)) := by
    intros; ring
  simp only [this, ← Finset.sum_mul, hi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
end

lemma Dr_congr (u : Unit) (f h : (Fin n → ℝ) × ℝ → ℝ) (x : Fin n → ℝ) (t : ℝ) (ht : 0 < t)
    (H : ∀ s, s ≠ 0 → f (x, s) = h (x, s)) : cDeriv (Sum.inr u) f (x, t) = cDeriv (Sum.inr u) h (x, t) := by
  simp only [cDeriv]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [lt_mem_nhds ht] with s hs using H s hs.ne'

lemma Di_congr (i : Fin n) (f h : (Fin n → ℝ) × ℝ → ℝ) (x : Fin n → ℝ) (t : ℝ)
    (H : ∀ y, f (y, t) = h (y, t)) : cDeriv (Sum.inl i) f (x, t) = cDeriv (Sum.inl i) h (x, t) := by
  simp only [cDeriv, H]

lemma Dr_inv (u : Unit) (k j : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    cDeriv (Sum.inr u) (fun p : (Fin n → ℝ) × ℝ => if k = j then p.2⁻¹ else 0) (x, t) = if k = j then -(t ^ 2)⁻¹ else 0 := by
  simp only [cDeriv]; split_ifs <;> simp
lemma Di_inv (i : Fin n) (k j : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    cDeriv (Sum.inl i) (fun p : (Fin n → ℝ) × ℝ => if k = j then p.2⁻¹ else 0) (x, t) = 0 := by
  simp [cDeriv]
lemma Dr_g (u : Unit) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    cDeriv (Sum.inr u) (fun p : (Fin n → ℝ) × ℝ => -p.2 * f p.1) (x, t) = - f x := by
  simp only [cDeriv]; rw [deriv_mul_const_field]; simp
lemma Di_g (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    cDeriv (Sum.inl i) (fun p : (Fin n → ℝ) × ℝ => -p.2 * f p.1) (x, t) = -t * bDeriv i f x := by
  simp only [cDeriv, bDeriv]; exact deriv_const_mul_field _
lemma Dr_b (u : Unit) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    cDeriv (Sum.inr u) (fun p : (Fin n → ℝ) × ℝ => f p.1) (x, t) = 0 := by
  simp [cDeriv]
lemma Di_b (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    cDeriv (Sum.inl i) (fun p : (Fin n → ℝ) × ℝ => f p.1) (x, t) = bDeriv i f x := by
  simp [cDeriv, bDeriv]

section
variable (hs : ∀ i j y, g i j y = g j i y)
  (hi : ∀ i j y, (∑ k : Fin n, g i k y * ginv k j y) = if i = j then 1 else 0)
include hs hi

/-- closed form of the cone Christoffel symbols -/
noncomputable def CF (n : ℕ) (g ginv : Fin n → Fin n → (Fin n → ℝ) → ℝ) :
    Fin n ⊕ Unit → Fin n ⊕ Unit → Fin n ⊕ Unit → (Fin n → ℝ) × ℝ → ℝ
  | Sum.inr _, Sum.inr _, Sum.inr _ => fun _ => 0
  | Sum.inr _, Sum.inr _, Sum.inl _ => fun _ => 0
  | Sum.inr _, Sum.inl _, Sum.inr _ => fun _ => 0
  | Sum.inl _, Sum.inr _, Sum.inr _ => fun _ => 0
  | Sum.inr _, Sum.inl i, Sum.inl j => fun p => -p.2 * g i j p.1
  | Sum.inl k, Sum.inl i, Sum.inl j => fun p => bChris n g ginv k i j p.1
  | Sum.inl k, Sum.inr _, Sum.inl j => fun p => if k = j then p.2⁻¹ else 0
  | Sum.inl k, Sum.inl j, Sum.inr _ => fun p => if k = j then p.2⁻¹ else 0

lemma C_eq (c a b : Fin n ⊕ Unit) (x : Fin n → ℝ) (t : ℝ) (ht : t ≠ 0) :
    cChris n (coneG n g) (coneInv n ginv) c a b (x, t) = CF n g ginv c a b (x, t) := by
  rcases c with c | c <;> rcases a with a | a <;> rcases b with b | b <;> simp only [CF]
  · exact C_iii _ _ _ _ _ ht
  · exact C_iir hs hi _ _ _ _ _ ht
  · exact C_iri hs hi _ _ _ _ _ ht
  · exact C_irr _ _ _ _ _
  · exact C_rii _ _ _ _ _
  · exact C_rir _ _ _ _ _
  · exact C_rri _ _ _ _ _
  · exact C_rrr _ _ _ _ _

lemma R_eq (d c a b : Fin n ⊕ Unit) (x : Fin n → ℝ) (t : ℝ) (ht : 0 < t) :
    cRiem n (coneG n g) (coneInv n ginv) d c a b (x, t) =
      cDeriv a (CF n g ginv d b c) (x, t) - cDeriv b (CF n g ginv d a c) (x, t) +
      ((∑ e : Fin n, (CF n g ginv d a (Sum.inl e) (x, t) * CF n g ginv (Sum.inl e) b c (x, t) -
                         CF n g ginv d b (Sum.inl e) (x, t) * CF n g ginv (Sum.inl e) a c (x, t))) +
       (CF n g ginv d a (Sum.inr ()) (x, t) * CF n g ginv (Sum.inr ()) b c (x, t) -
                         CF n g ginv d b (Sum.inr ()) (x, t) * CF n g ginv (Sum.inr ()) a c (x, t))) := by
  have hD : ∀ a b, cDeriv a (cChris n (coneG n g) (coneInv n ginv) d b c) (x, t) = cDeriv a (CF n g ginv d b c) (x, t) := by
    intro a b
    rcases a with a | a
    · exact Di_congr _ _ _ _ _ fun y => C_eq hs hi _ _ _ _ _ ht.ne'
    · exact Dr_congr _ _ _ _ _ ht fun s h => C_eq hs hi _ _ _ _ _ h
  simp only [cRiem, hD, C_eq hs hi _ _ _ _ _ ht.ne', Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]

omit hs hi in
lemma R_anti (d c a b : Fin n ⊕ Unit) (x : Fin n → ℝ) (t : ℝ) :
    cRiem n (coneG n g) (coneInv n ginv) d c a b (x, t) = - cRiem n (coneG n g) (coneInv n ginv) d c b a (x, t) := by
  simp only [cRiem, Finset.sum_sub_distrib]; ring

lemma R_c (a b d : Fin n ⊕ Unit) (x : Fin n → ℝ) (t : ℝ) (ht : 0 < t) :
    cRiem n (coneG n g) (coneInv n ginv) d (Sum.inr ()) a b (x, t) = 0 := by
  have h0 := ht.ne'
  rw [R_eq hs hi _ _ _ _ _ _ ht]
  rcases d with d | d <;> rcases a with a | a <;> rcases b with b | b <;>
    simp [CF, Dr_inv, Di_inv, Dr_g, Di_g, Dr_b, Di_b, D_const, ite_mul, mul_ite, Finset.sum_sub_distrib]
  · rw [bC_symm hs d a b]; ring
  · split_ifs <;> ring
  · split_ifs <;> ring
  · rw [hs a b]; ring

lemma R_trj (j k : Fin n) (x : Fin n → ℝ) (t : ℝ) (ht : 0 < t) :
    cRiem n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl k) (Sum.inr ()) (Sum.inl j) (x, t) = 0 := by
  have h0 := ht.ne'
  rw [R_eq hs hi _ _ _ _ _ _ ht]
  simp only [CF, Dr_g, D_const]
  simp
  rw [mul_right_comm, mul_inv_cancel₀ h0]; ring

lemma R_tij (i j k : Fin n) (x : Fin n → ℝ) (t : ℝ) (ht : 0 < t) :
    cRiem n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl k) (Sum.inl i) (Sum.inl j) (x, t) = 0 := by
  rw [R_eq hs hi _ _ _ _ _ _ ht]
  simp only [CF, Di_g, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, lower hs hi]
  have e1 : g k i = g i k := funext (hs k i)
  have e2 : g k j = g j k := funext (hs k j)
  have e3 : g j i = g i j := funext (hs j i)
  rw [e1, e2, e3]; ring

lemma R_lrj (l j k : Fin n) (x : Fin n → ℝ) (t : ℝ) (ht : 0 < t) :
    cRiem n (coneG n g) (coneInv n ginv) (Sum.inl l) (Sum.inl k) (Sum.inr ()) (Sum.inl j) (x, t) = 0 := by
  rw [R_eq hs hi _ _ _ _ _ _ ht]
  simp [CF, Dr_inv, Di_inv, Dr_g, Di_g, Dr_b, Di_b, D_const, ite_mul, mul_ite, Finset.sum_sub_distrib]
  try ring

lemma R_base (i j k l : Fin n) (x : Fin n → ℝ) (t : ℝ) (ht : 0 < t) :
    cRiem n (coneG n g) (coneInv n ginv) (Sum.inl l) (Sum.inl k) (Sum.inl i) (Sum.inl j) (x, t) = bRiem n g ginv l k i j x - ((if l = i then g j k x else 0) - (if l = j then g i k x else 0)) := by
  have h0 := ht.ne'
  rw [R_eq hs hi _ _ _ _ _ _ ht]
  simp only [CF, bRiem, Di_b]
  split_ifs <;> field_simp <;> ring

lemma Ric_c (b : Fin n ⊕ Unit) (x : Fin n → ℝ) (t : ℝ) (ht : 0 < t) :
    cRic n (coneG n g) (coneInv n ginv) (Sum.inr ()) b (x, t) = 0 := by
  simp only [cRic, R_c hs hi _ _ _ _ _ ht, Finset.sum_const_zero]

lemma Ric_jt (j : Fin n) (x : Fin n → ℝ) (t : ℝ) (ht : 0 < t) :
    cRic n (coneG n g) (coneInv n ginv) (Sum.inl j) (Sum.inr ()) (x, t) = 0 := by
  have h : cRiem n (coneG n g) (coneInv n ginv) (Sum.inr ()) (Sum.inl j) (Sum.inr ()) (Sum.inr ()) (x, t) = 0 := by
    have := R_anti (g := g) (ginv := ginv) (Sum.inr ()) (Sum.inl j) (Sum.inr ()) (Sum.inr ()) x t
    linarith
  have h2 : ∀ l : Fin n, cRiem n (coneG n g) (coneInv n ginv) (Sum.inl l) (Sum.inl j) (Sum.inl l) (Sum.inr ()) (x, t) = 0 := by
    intro l
    rw [R_anti, R_lrj hs hi _ _ _ _ _ ht, neg_zero]
  simp [cRic, h, h2]

lemma Ric_kj (k j : Fin n) (x : Fin n → ℝ) (t : ℝ) (ht : 0 < t) :
    cRic n (coneG n g) (coneInv n ginv) (Sum.inl k) (Sum.inl j) (x, t) = bRic n g ginv k j x - ((n : ℝ) - 1) * g k j x := by
  simp [cRic, bRic, R_trj hs hi _ _ _ _ ht, R_base hs hi _ _ _ _ _ _ ht, Finset.sum_sub_distrib]
  rw [hs j k]; ring
end

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma J_sq (φ : V →ₗ[ℝ] V) (ξ : V) (η : V →ₗ[ℝ] ℝ) (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (t : ℝ) (ht : 0 < t)
    (h : IsAlmostContactMetric φ ξ η g) (u : V × ℝ) : coneJ φ ξ η t (coneJ φ ξ η t u) = -u := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have h0 := ht.ne'
  ext
  · simp [coneJ, h2, h4, h0]
  · simp [coneJ, h1, h3]; field_simp

lemma J_mul (φ φ' φ'' : V →ₗ[ℝ] V) (ξ ξ' ξ'' : V) (η η' η'' : V →ₗ[ℝ] ℝ) (t : ℝ) (ht : 0 < t)
    (h1 : η ξ' = 0) (h2 : φ ξ' = ξ'') (h3 : ∀ v, φ (φ' v) = φ'' v + η' v • ξ) (h4 : ∀ v, η (φ' v) = η'' v)
    (u : V × ℝ) : coneJ φ ξ η t (coneJ φ' ξ' η' t u) = coneJ φ'' ξ'' η'' t u := by
  have h0 := ht.ne'
  ext
  · simp [coneJ, h2, h3, h0]; abel
  · simp [coneJ, h1, h4]
end
end OMA_Helpers

open OMA.S_mo_425698 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_425698.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n g ginv x t ht hs hi
    have h0 := ht.ne'
    refine ⟨?_, ?_, ?_⟩
    · rintro (a | a) (b | b)
      · have h : ∀ c, t ^ 2 * g a c x * ((t ^ 2)⁻¹ * ginv c b x) = g a c x * ginv c b x := by
          intro c; field_simp
        simp [coneG, coneInv, h, hi]
      · simp [coneG, coneInv]
      · simp [coneG, coneInv]
      · simp [coneG, coneInv]
    · have h : (Matrix.of fun a b => coneG n g a b (x, t)) =
          Matrix.fromBlocks (t ^ 2 • Matrix.of fun i j => g i j x) 0 0 (1 : Matrix Unit Unit ℝ) := by
        ext (a | a) (b | b) <;> simp [coneG]
      rw [h, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul]
      simp [pow_mul]
    · rintro lam hl (a | a) (b | b) <;> simp [coneG] <;> ring
  · intro n g ginv x t ht _ _ hs hi
    have h0 := ht.ne'
    refine ⟨fun i j k => ⟨C_rrr _ _ _ _ _, C_rri _ _ _ _ _, C_irr _ _ _ _ _, C_rii _ _ _ _ _,
      C_iri hs hi _ _ _ _ _ h0, C_iir hs hi _ _ _ _ _ h0, C_iii _ _ _ _ _ h0⟩, ?_⟩
    intro lam hl c a b
    have hl0 := hl.ne'
    rw [C_eq hs hi _ _ _ _ _ h0, C_eq hs hi _ _ _ _ _ (mul_ne_zero hl0 h0)]
    rcases c with c | c <;> rcases a with a | a <;> rcases b with b | b <;> simp [CF]
    · split_ifs <;> field_simp
    · split_ifs <;> field_simp
    · ring
  · intro n g ginv x t ht _ _ hs hi
    exact ⟨fun a b d => ⟨R_c hs hi _ _ _ _ _ ht, R_c hs hi _ _ _ _ _ ht⟩,
      fun i j k => ⟨R_trj hs hi _ _ _ _ ht, R_tij hs hi _ _ _ _ _ ht⟩,
      fun i j k l => R_base hs hi _ _ _ _ _ _ ht⟩
  · intro n g ginv x t ht _ _ hs hi
    refine ⟨Ric_c hs hi _ _ _ ht, fun j => ⟨Ric_c hs hi _ _ _ ht, Ric_jt hs hi _ _ _ ht⟩,
      fun k j => Ric_kj hs hi _ _ _ _ ht, ?_, ?_⟩
    · intro h k j
      have := h (Sum.inl k) (Sum.inl j)
      rw [Ric_kj hs hi _ _ _ _ ht] at this
      linarith
    · rintro h (a | a) (b | b)
      · rw [Ric_kj hs hi _ _ _ _ ht, h]; ring
      · exact Ric_jt hs hi _ _ _ ht
      · exact Ric_c hs hi _ _ _ ht
      · exact Ric_c hs hi _ _ _ ht
  · intro V _ _ φ ξ η g t lam ht hl h
    refine ⟨J_sq φ ξ η g t ht h, ?_, ?_, ?_⟩
    all_goals obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    all_goals have h0 := ht.ne'
    all_goals have hl0 := hl.ne'
    · intro u v
      have e : g (φ u.1) ξ = 0 := by rw [h7, h6, h3]
      simp [coneJ, h5, h6, h1, h3, e]
      field_simp; ring
    · intro u
      have e : g (φ u.1) u.1 = 0 := by
        have a1 := h5 u.1 (φ u.1)
        have e2 : g (φ u.1) ξ = 0 := by rw [h7, h6, h3]
        rw [h4, h3] at a1
        simp [e2] at a1
        rw [h7 u.1] at a1
        linarith
      simp [coneJ, h6, e]
      field_simp; ring
    · intro u
      ext
      · simp only [coneJ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [mul_div_mul_left _ _ hl0]
      · simp only [coneJ, LinearMap.coe_mk, AddHom.coe_mk]; ring
  · intro V _ _ φ ξ η g t ht h a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 e1 e2 e3 u
    have k1 := J_mul (φ 0) (φ 1) (φ 2) (ξ 0) (ξ 1) (ξ 2) (η 0) (η 1) (η 2) t ht a1 c1 d1 e1
    have k2 := J_mul (φ 1) (φ 2) (φ 0) (ξ 1) (ξ 2) (ξ 0) (η 1) (η 2) (η 0) t ht a2 c2 d2 e2
    have k3 := J_mul (φ 2) (φ 0) (φ 1) (ξ 2) (ξ 0) (ξ 1) (η 2) (η 0) (η 1) t ht a3 c3 d3 e3
    refine ⟨k1 u, k2 u, k3 u, ?_⟩
    rw [k2]
    exact J_sq _ _ _ g t ht (h 0) u
