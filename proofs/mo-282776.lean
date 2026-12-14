import OMAStatements.S_mo_282776
import Mathlib

-- Problem: mo-282776
-- Upstream: https://mathoverflow.net/questions/282776
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux282776
open OMA.S_mo_282776 Matrix Sum

variable {k : Type} [Field k]

lemma mulJ (n : ℕ) (X : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    (X * subdiagJordan k n) i j = if h : j.val + 1 < n then X i ⟨j.val+1, h⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j.val+1, h⟩ : Fin n)]
    · simp [subdiagJordan]
    · intro l _ hl
      have : l.val ≠ j.val + 1 := fun e => hl (Fin.ext e)
      simp [subdiagJordan, this]
    · simp
  · apply Finset.sum_eq_zero
    intro l _
    have : l.val ≠ j.val + 1 := by have := l.isLt; omega
    simp [subdiagJordan, this]

lemma Jmul (n : ℕ) (X : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    (subdiagJordan k n * X) i j =
      if h : 0 < i.val then X ⟨i.val-1, by have := i.isLt; omega⟩ j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i.val-1, by have := i.isLt; omega⟩ : Fin n)]
    · simp only [subdiagJordan, Matrix.of_apply]
      rw [if_pos (by omega)]; simp
    · intro l _ hl
      have : i.val ≠ l.val + 1 := fun e => hl (Fin.ext (by simp; omega))
      simp [subdiagJordan, this]
    · simp
  · apply Finset.sum_eq_zero
    intro l _
    have : i.val ≠ l.val + 1 := by omega
    simp [subdiagJordan, this]

omit [Field k] in
lemma Xeq {n : ℕ} (X : Matrix (Fin n) (Fin n) k) (a b a' b' : Fin n)
    (ha : a.val = a'.val) (hb : b.val = b'.val) : X a b = X a' b' := by
  obtain rfl := Fin.ext ha
  obtain rfl := Fin.ext hb
  rfl

lemma shift (n : ℕ) (X : Matrix (Fin n) (Fin n) k)
    (h : X * subdiagJordan k n = subdiagJordan k n * X) :
    ∀ d i j (hi : i + d < n) (hj : j + d < n),
      X ⟨i + d, hi⟩ ⟨j + d, hj⟩ = X ⟨i, by omega⟩ ⟨j, by omega⟩ := by
  intro d
  induction d with
  | zero => intros; rfl
  | succ d ih =>
    intro i j hi hj
    have h1 := congrFun (congrFun h ⟨i + d + 1, by omega⟩) ⟨j + d, by omega⟩
    rw [mulJ, Jmul] at h1
    have hj' : j + d + 1 < n := hj
    simp [hj'] at h1
    exact h1.trans (ih i j _ _)

lemma row0 (n : ℕ) (X : Matrix (Fin n) (Fin n) k)
    (h : X * subdiagJordan k n = subdiagJordan k n * X) (j : ℕ) (hj : j + 1 < n) :
    X ⟨0, by omega⟩ ⟨j + 1, hj⟩ = 0 := by
  have h1 := congrFun (congrFun h ⟨0, by omega⟩) ⟨j, by omega⟩
  rw [mulJ, Jmul] at h1
  simpa [hj] using h1

lemma ker_scalar (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (X : Matrix (Fin (r+s)) (Fin (r+s)) k)
    (hX : X ∈ ParabolicSubalg k r s)
    (h : X * subdiagJordan k (r+s) = subdiagJordan k (r+s) * X) (i j : Fin (r+s)) :
    X i j = X ⟨0, by omega⟩ ⟨0, by omega⟩ * (1 : Matrix _ _ k) i j := by
  have sh := shift _ X h
  have hX' : ∀ i j : Fin (r+s), r ≤ i.val → j.val < r → X i j = 0 := hX
  have hi := i.isLt
  have hj := j.isLt
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · have e := sh i.val 0 (j.val - i.val) (by omega) (by omega)
    have e2 := row0 _ X h (j.val - i.val - 1) (by omega)
    have ne : i ≠ j := fun e => by rw [e] at hij; omega
    rw [Matrix.one_apply_ne ne, mul_zero]
    exact (Xeq X _ _ _ _ (by simp) (by simp; omega)).trans
      (e.trans ((Xeq X _ _ _ _ rfl (by simp; omega)).trans e2))
  · obtain rfl : i = j := Fin.ext hij
    have e := sh i.val 0 0 (by omega) (by omega)
    rw [Matrix.one_apply_eq, mul_one]
    exact (Xeq X _ _ _ _ (by simp) (by simp)).trans e
  · have e := sh j.val (i.val - j.val) 0 (by omega) (by omega)
    have ne : i ≠ j := fun e => by rw [e] at hij; omega
    rw [Matrix.one_apply_ne ne, mul_zero]
    refine (Xeq X _ _ _ _ (by simp; omega) (by simp)).trans (e.trans ?_)
    by_cases hm : r ≤ i.val - j.val
    · exact hX' _ _ hm (by simp; omega)
    · have e3 := sh (r - (i.val - j.val)) (i.val - j.val) 0 (by omega) (by omega)
      exact e3.symm.trans (hX' _ _ (by simp; omega) (by simp; omega))

lemma finrank_parabolic (r s : ℕ) :
    Module.finrank k (ParabolicSubalg k r s) + r * s = (r+s)*(r+s) := by
  let π : Matrix (Fin (r+s)) (Fin (r+s)) k →ₗ[k] (Fin s → Fin r → k) :=
    { toFun := fun X a b => X (Fin.natAdd r a) (Fin.castAdd s b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker π = ParabolicSubalg k r s := by
    ext X
    rw [LinearMap.mem_ker]
    constructor
    · intro h i j hi hj
      have hi' := i.isLt
      have : X (Fin.natAdd r ⟨i.val - r, by omega⟩) (Fin.castAdd s ⟨j.val, hj⟩) = 0 :=
        congrFun (congrFun h ⟨i.val - r, by omega⟩) ⟨j.val, hj⟩
      exact (Xeq X _ _ _ _ (by simp; omega) (by simp)).trans this
    · intro h; funext a b; exact h _ _ (by simp) (by simp)
  have hsurj : Function.Surjective π := by
    intro f
    refine ⟨Matrix.of fun i j => if h : r ≤ i.val ∧ j.val < r then
      f ⟨i.val - r, by have := i.isLt; omega⟩ ⟨j.val, h.2⟩ else 0, ?_⟩
    funext a b
    show Matrix.of _ (Fin.natAdd r a) (Fin.castAdd s b) = f a b
    simp
  have h1 := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker] at h1
  rw [Module.finrank_pi_fintype, Module.finrank_matrix] at h1
  simp at h1
  linarith [mul_comm r s]

lemma part1 (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Module.finrank k (LinearMap.ker (adParabolic k r s (subdiagJordan k (r + s)))) = 1 ∧
    Module.finrank k (LinearMap.range (adParabolic k r s (subdiagJordan k (r + s)))) +
      (r * s + 1) = (r + s) * (r + s) := by
  have one_mem : (1 : Matrix (Fin (r+s)) (Fin (r+s)) k) ∈ ParabolicSubalg k r s :=
    fun i j hi hj => Matrix.one_apply_ne (fun e => by rw [e] at hi; omega)
  have hk : Module.finrank k
      (LinearMap.ker (adParabolic k r s (subdiagJordan k (r + s)))) = 1 := by
    refine finrank_eq_one (⟨⟨1, one_mem⟩, ?_⟩ :
      ↥(LinearMap.ker (adParabolic k r s (subdiagJordan k (r + s))))) ?_ ?_
    · rw [LinearMap.mem_ker]
      show (1 : Matrix (Fin (r+s)) (Fin (r+s)) k) * _ - _ * 1 = 0
      simp
    · intro e
      have := congrArg (fun v => (v.1.1 : Matrix _ _ k) ⟨0, by omega⟩ ⟨0, by omega⟩) e
      simp at this
    · rintro ⟨⟨X, hX⟩, hk⟩
      have hc : X * subdiagJordan k (r+s) = subdiagJordan k (r+s) * X :=
        sub_eq_zero.mp (LinearMap.mem_ker.mp hk)
      refine ⟨X ⟨0, by omega⟩ ⟨0, by omega⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      ext i j
      show X ⟨0, by omega⟩ ⟨0, by omega⟩ * (1 : Matrix _ _ k) i j = X i j
      exact (ker_scalar r s hr hs X hX hc i j).symm
  refine ⟨hk, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (adParabolic k r s (subdiagJordan k (r + s)))
  have h2 := finrank_parabolic (k := k) r s
  omega

lemma part2 (r : ℕ) (A B C D : Matrix (Fin r) (Fin r) k) (hC : IsUnit C) :
    ∃ B' D' : Matrix (Fin r) (Fin r) k,
      IsParabolicConj (Matrix.fromBlocks A B C D) (Matrix.fromBlocks 0 B' 1 D') := by
  obtain ⟨u, rfl⟩ := hC
  refine ⟨u * B + (-(u * A * (↑(u⁻¹) : Matrix (Fin r) (Fin r) k))) * D, D - (-(u * A * (↑(u⁻¹) : Matrix (Fin r) (Fin r) k))), u, -(u * A * (↑(u⁻¹) : Matrix (Fin r) (Fin r) k)), 1, ?_⟩
  simp only [Matrix.fromBlocks_multiply, Units.val_one]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_assoc]

lemma part3 (r : ℕ) (B₁ D₁ B₂ D₂ : Matrix (Fin r) (Fin r) k) :
    IsParabolicConj (Matrix.fromBlocks 0 B₁ 1 D₁) (Matrix.fromBlocks 0 B₂ 1 D₂) ↔
      ∃ P : (Matrix (Fin r) (Fin r) k)ˣ,
        (P : Matrix (Fin r) (Fin r) k) * B₁ = B₂ * (P : Matrix (Fin r) (Fin r) k) ∧
        (P : Matrix (Fin r) (Fin r) k) * D₁ = D₂ * (P : Matrix (Fin r) (Fin r) k) := by
  constructor
  · rintro ⟨P, Q, R, h⟩
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at h
    simp at h
    obtain ⟨hQ, h2, h3, h4⟩ := h
    subst hQ
    rw [h3] at h2 h4
    exact ⟨P, by simpa using h2, by simpa using h4⟩
  · rintro ⟨P, h1, h2⟩
    refine ⟨P, 0, P, ?_⟩
    simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj]
    simp [h1, h2]

lemma unit_ne (P : (Matrix (Fin 1) (Fin 1) k)ˣ) : (P : Matrix (Fin 1) (Fin 1) k) 0 0 ≠ 0 := by
  intro h
  have := congrFun (congrFun P.mul_inv 0) 0
  simp [Matrix.mul_apply, h] at this

def u1 (p : k) (hp : p ≠ 0) : (Matrix (Fin 1) (Fin 1) k)ˣ :=
  ⟨Matrix.of fun _ _ => p, Matrix.of fun _ _ => p⁻¹,
    by ext i j; simp [Matrix.mul_apply, hp, Matrix.one_apply, Subsingleton.elim i j],
    by ext i j; simp [Matrix.mul_apply, hp, Matrix.one_apply, Subsingleton.elim i j]⟩

lemma conj2_iff (M N : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) :
    IsParabolicConj M N ↔ ∃ p q r : k, p ≠ 0 ∧ r ≠ 0 ∧
      p * M (inl 0) (inl 0) + q * M (inr 0) (inl 0) = N (inl 0) (inl 0) * p ∧
      p * M (inl 0) (inr 0) + q * M (inr 0) (inr 0) =
        N (inl 0) (inl 0) * q + N (inl 0) (inr 0) * r ∧
      r * M (inr 0) (inl 0) = N (inr 0) (inl 0) * p ∧
      r * M (inr 0) (inr 0) = N (inr 0) (inl 0) * q + N (inr 0) (inr 0) * r := by
  constructor
  · rintro ⟨P, Q, R, h⟩
    refine ⟨P.val 0 0, Q 0 0, R.val 0 0, unit_ne P, unit_ne R, ?_, ?_, ?_, ?_⟩
    · have := congrFun (congrFun h (inl 0)) (inl 0)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type] using this
    · have := congrFun (congrFun h (inl 0)) (inr 0)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type] using this
    · have := congrFun (congrFun h (inr 0)) (inl 0)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type] using this
    · have := congrFun (congrFun h (inr 0)) (inr 0)
      simpa [Matrix.mul_apply, Fintype.sum_sum_type] using this
  · rintro ⟨p, q, r, hp, hr, h1, h2, h3, h4⟩
    refine ⟨u1 p hp, Matrix.of fun _ _ => q, u1 r hr, ?_⟩
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      obtain rfl : i = 0 := Subsingleton.elim _ _ <;>
      obtain rfl : j = 0 := Subsingleton.elim _ _
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, u1] using h1
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, u1] using h2
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, u1] using h3
    · simpa [Matrix.mul_apply, Fintype.sum_sum_type, u1] using h4

open Classical in
noncomputable def canon (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) :
    ParabolicNormalForm2 k :=
  if M (inr 0) (inl 0) ≠ 0 then
    .companion (M (inl 0) (inr 0) * M (inr 0) (inl 0) - M (inl 0) (inl 0) * M (inr 0) (inr 0))
      (M (inl 0) (inl 0) + M (inr 0) (inr 0))
  else if h : M (inl 0) (inl 0) ≠ M (inr 0) (inr 0) then .diagDistinct _ _ h
  else if M (inl 0) (inr 0) ≠ 0 then .jordan (M (inl 0) (inl 0))
  else .scalar (M (inl 0) (inl 0))

lemma canon_conj (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) :
    IsParabolicConj M (canon M).toMatrix := by
  rw [conj2_iff]
  by_cases hc : M (inr 0) (inl 0) ≠ 0
  · rw [canon, if_pos hc]
    refine ⟨M (inr 0) (inl 0), -M (inl 0) (inl 0), 1, hc, one_ne_zero, ?_, ?_, ?_, ?_⟩ <;>
      simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply_eq] <;> ring
  · rw [canon, if_neg hc]
    have hc0 : M (inr 0) (inl 0) = 0 := not_not.mp hc
    by_cases had : M (inl 0) (inl 0) ≠ M (inr 0) (inr 0)
    · rw [dif_pos had]
      have hne : M (inl 0) (inl 0) - M (inr 0) (inr 0) ≠ 0 := sub_ne_zero.mpr had
      refine ⟨1, M (inl 0) (inr 0) / (M (inl 0) (inl 0) - M (inr 0) (inr 0)), 1,
        one_ne_zero, one_ne_zero, ?_, ?_, ?_, ?_⟩ <;>
      simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply_eq, hc0]
      · ring
      · field_simp; ring
      · ring
      · ring
    · rw [dif_neg had]
      have hd : M (inr 0) (inr 0) = M (inl 0) (inl 0) := (not_not.mp had).symm
      by_cases hb : M (inl 0) (inr 0) ≠ 0
      · rw [if_pos hb]
        refine ⟨1, 0, M (inl 0) (inr 0), one_ne_zero, hb, ?_, ?_, ?_, ?_⟩ <;>
        simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply_eq, hc0, hd] <;> ring
      · rw [if_neg hb]
        have hb0 : M (inl 0) (inr 0) = 0 := not_not.mp hb
        refine ⟨1, 0, 1, one_ne_zero, one_ne_zero, ?_, ?_, ?_, ?_⟩ <;>
        simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply_eq, hc0, hd, hb0] <;> ring

lemma canon_unique (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) k) (nf : ParabolicNormalForm2 k)
    (h : IsParabolicConj M nf.toMatrix) : nf = canon M := by
  rw [conj2_iff] at h
  obtain ⟨p, q, r, hp, hr, h1, h2, h3, h4⟩ := h
  cases nf with
  | companion b' d' =>
    simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply_eq] at h1 h2 h3 h4
    have hc : M (inr 0) (inl 0) ≠ 0 := by
      intro hc; rw [hc] at h3; apply hp; linear_combination -h3
    have hd : d' = M (inl 0) (inl 0) + M (inr 0) (inr 0) := by
      apply mul_left_cancel₀ (mul_ne_zero hr hc)
      linear_combination -h1 - M (inl 0) (inl 0) * h3 - M (inr 0) (inl 0) * h4
    subst hd
    have hb : b' = M (inl 0) (inr 0) * M (inr 0) (inl 0) - M (inl 0) (inl 0) * M (inr 0) (inr 0) := by
      apply mul_left_cancel₀ hr
      linear_combination -h2 - M (inl 0) (inr 0) * h3 - M (inr 0) (inr 0) * h4
    subst hb
    rw [canon, if_pos hc]
  | diagDistinct a' d' hne =>
    simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply_eq] at h1 h2 h3 h4
    have hc : M (inr 0) (inl 0) = 0 := by
      apply mul_left_cancel₀ hr; linear_combination h3
    have ha : a' = M (inl 0) (inl 0) := by
      apply mul_left_cancel₀ hp; rw [hc] at h1; linear_combination -h1
    have hd : d' = M (inr 0) (inr 0) := by
      apply mul_left_cancel₀ hr; linear_combination -h4
    subst ha hd
    simp [canon, hc, hne]
  | jordan a' =>
    simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply_eq] at h1 h2 h3 h4
    have hc : M (inr 0) (inl 0) = 0 := by
      apply mul_left_cancel₀ hr; linear_combination h3
    have ha : a' = M (inl 0) (inl 0) := by
      apply mul_left_cancel₀ hp; rw [hc] at h1; linear_combination -h1
    have hd : M (inr 0) (inr 0) = a' := by
      apply mul_left_cancel₀ hr; linear_combination h4
    subst ha
    have hb : M (inl 0) (inr 0) ≠ 0 := by
      intro hb; rw [hb, hd] at h2; apply hr; linear_combination -h2
    simp [canon, hc, hd, hb]
  | scalar a' =>
    simp only [ParabolicNormalForm2.toMatrix, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply_eq] at h1 h2 h3 h4
    have hc : M (inr 0) (inl 0) = 0 := by
      apply mul_left_cancel₀ hr; linear_combination h3
    have ha : a' = M (inl 0) (inl 0) := by
      apply mul_left_cancel₀ hp; rw [hc] at h1; linear_combination -h1
    have hd : M (inr 0) (inr 0) = a' := by
      apply mul_left_cancel₀ hr; linear_combination h4
    subst ha
    have hb : M (inl 0) (inr 0) = 0 := by
      apply mul_left_cancel₀ hp; rw [hd] at h2; linear_combination h2
    simp [canon, hc, hd, hb]

end OMA.Aux282776

theorem OMA.solution : type_of% @OMA.S_mo_282776.main := by
  intro k _
  exact ⟨fun r s hr hs => OMA.Aux282776.part1 r s hr hs,
    fun r A B C D h => OMA.Aux282776.part2 r A B C D h,
    fun r B₁ D₁ B₂ D₂ => OMA.Aux282776.part3 r B₁ D₁ B₂ D₂,
    fun M => ⟨OMA.Aux282776.canon M, OMA.Aux282776.canon_conj M,
      fun y hy => OMA.Aux282776.canon_unique M y hy⟩⟩
