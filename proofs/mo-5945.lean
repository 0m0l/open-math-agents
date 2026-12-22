import OMAStatements.S_mo_5945
import Mathlib

-- Problem: mo-5945
-- Upstream: https://mathoverflow.net/questions/5945
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P5945
open OMA.S_mo_5945
open scoped Matrix TensorProduct

lemma flip_flip {k : ℕ} (j : Fin k) (v : SpinorIndex k) : flipBit j (flipBit j v) = v := by
  funext i
  by_cases h : i = j
  · subst h; simp [flipBit]
  · simp [flipBit, h]

lemma flip_comm {k : ℕ} (i j : Fin k) (v : SpinorIndex k) :
    flipBit i (flipBit j v) = flipBit j (flipBit i v) := by
  by_cases h : i = j
  · subst h; rfl
  · funext l
    by_cases h1 : l = i
    · subst h1; simp [flipBit, h]
    · by_cases h2 : l = j
      · subst h2; simp [flipBit, h1]
      · simp [flipBit, h1, h2]

lemma eq_flip_iff {k : ℕ} (j : Fin k) (u v : SpinorIndex k) :
    u = flipBit j v ↔ v = flipBit j u := by
  constructor <;> (rintro rfl; rw [flip_flip])

lemma flip_same {k : ℕ} (j : Fin k) (v : SpinorIndex k) : flipBit j v j = !v j := by
  simp [flipBit]

lemma flip_ne {k : ℕ} {i j : Fin k} (h : i ≠ j) (v : SpinorIndex k) : flipBit j v i = v i := by
  simp [flipBit, h]

lemma pre_sq {k : ℕ} (j : Fin k) (v : SpinorIndex k) :
    prefixSign j v * prefixSign j v = 1 := by
  unfold prefixSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun l _ => ?_
  split_ifs <;> norm_num

lemma pre_star {k : ℕ} (j : Fin k) (v : SpinorIndex k) :
    star (prefixSign j v) = prefixSign j v := by
  unfold prefixSign
  rw [star_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs <;> simp

lemma pre_flip_le {k : ℕ} {i j : Fin k} (h : j ≤ i) (v : SpinorIndex k) :
    prefixSign j (flipBit i v) = prefixSign j v := by
  unfold prefixSign
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases hl : l = i
  · subst hl
    have : ¬ (l.1 < j.1) := by have := Fin.le_def.1 h; omega
    simp [this]
  · rw [flip_ne hl]

lemma pre_flip_gt {k : ℕ} {i j : Fin k} (h : i < j) (v : SpinorIndex k) :
    prefixSign j (flipBit i v) = - prefixSign j v := by
  unfold prefixSign
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i, ← neg_mul]
  congr 1
  · rw [flip_same]
    have : i.1 < j.1 := h
    cases v i <;> simp [this]
  · refine Finset.prod_congr rfl fun l hl => ?_
    rw [flip_ne (by simpa using hl)]

lemma par_flip {k : ℕ} (i : Fin k) (v : SpinorIndex k) :
    paritySign (flipBit i v) = - paritySign v := by
  unfold paritySign
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i, ← neg_mul]
  congr 1
  · rw [flip_same]
    cases v i <;> simp
  · refine Finset.prod_congr rfl fun l hl => ?_
    rw [flip_ne (by simpa using hl)]

lemma par_sq {k : ℕ} (v : SpinorIndex k) : paritySign v * paritySign v = 1 := by
  unfold paritySign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun l _ => ?_
  split_ifs <;> norm_num

lemma par_star {k : ℕ} (v : SpinorIndex k) : star (paritySign v) = paritySign v := by
  unfold paritySign
  rw [star_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs <;> simp

lemma par_zero {k : ℕ} : paritySign (fun _ : Fin k => false) = 1 := by
  simp [paritySign]

noncomputable def bf (m : ℕ) (b : Bool) : ℂ :=
  if m % 2 = 0 then 1 else if b then Complex.I else -Complex.I

def ix {k : ℕ} (r : Fin (2 * k)) : Fin k := ⟨r.1 / 2, by omega⟩

noncomputable def cf {k : ℕ} (r : Fin (2 * k)) (v : SpinorIndex k) : ℂ :=
  bf r.1 (v (ix r)) * prefixSign (ix r) v

lemma jw_apply {k : ℕ} (r : Fin (2 * k)) (u v : SpinorIndex k) :
    jwMat k r u v = if u = flipBit (ix r) v then cf r v else 0 := by
  unfold jwMat cf bf ix
  by_cases h : r.1 % 2 = 0 <;> simp [h]

lemma jw_mul {k : ℕ} (r s : Fin (2 * k)) (u v : SpinorIndex k) :
    (jwMat k r * jwMat k s) u v =
      if u = flipBit (ix r) (flipBit (ix s) v) then cf r (flipBit (ix s) v) * cf s v else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (flipBit (ix s) v)]
  · rw [jw_apply, jw_apply]; simp
  · intro b _ hb
    rw [jw_apply s, if_neg hb, mul_zero]
  · simp

lemma cf_lt {k : ℕ} {r s : Fin (2 * k)} (h : ix r < ix s) (v : SpinorIndex k) :
    cf r (flipBit (ix s) v) * cf s v + cf s (flipBit (ix r) v) * cf r v = 0 := by
  unfold cf
  rw [pre_flip_le h.le, pre_flip_gt h, flip_ne h.ne, flip_ne h.ne']
  ring

lemma cf_anti {k : ℕ} (r s : Fin (2 * k)) (v : SpinorIndex k) :
    cf r (flipBit (ix s) v) * cf s v + cf s (flipBit (ix r) v) * cf r v
      = if r = s then 2 else 0 := by
  rcases lt_trichotomy (ix r) (ix s) with h | h | h
  · rw [cf_lt h, if_neg (by rintro rfl; exact lt_irrefl _ h)]
  · have h2 : r.1 / 2 = s.1 / 2 := congrArg Fin.val h
    unfold cf
    rw [h, pre_flip_le le_rfl, flip_same]
    have e : ∀ a b c d p : ℂ, p * p = 1 → a * p * (b * p) + c * p * (d * p) = a * b + c * d := by
      intro a b c d p hp
      linear_combination (a * b + c * d) * hp
    rw [e _ _ _ _ _ (pre_sq _ _)]
    unfold bf
    by_cases hrs : r = s
    · subst hrs
      rw [if_pos rfl]
      by_cases hr : r.1 % 2 = 0
      · simp only [hr, if_true]; norm_num
      · cases v (ix r) <;> simp [hr] <;> norm_num
    · have : r.1 ≠ s.1 := fun h => hrs (Fin.ext h)
      rw [if_neg hrs]
      by_cases hr : r.1 % 2 = 0
      · have hs : ¬ s.1 % 2 = 0 := by omega
        cases v (ix s) <;> simp [hr, hs]
      · have hs : s.1 % 2 = 0 := by omega
        cases v (ix s) <;> simp [hr, hs]
  · rw [add_comm, cf_lt h, if_neg (by rintro rfl; exact lt_irrefl _ h)]

lemma jw_car {k : ℕ} (r s : Fin (2 * k)) :
    jwMat k r * jwMat k s + jwMat k s * jwMat k r = if r = s then (2 : ℂ) • 1 else 0 := by
  ext u v
  rw [Matrix.add_apply, jw_mul, jw_mul, flip_comm (ix s) (ix r)]
  have h := cf_anti r s v
  by_cases hu : u = flipBit (ix r) (flipBit (ix s) v)
  · rw [if_pos hu, if_pos hu, h]
    by_cases hrs : r = s
    · subst hrs
      rw [flip_flip] at hu
      subst hu
      simp
    · simp [hrs]
  · rw [if_neg hu, if_neg hu]
    by_cases hrs : r = s
    · subst hrs
      rw [flip_flip] at hu
      simp [hu]
    · simp [hrs]

lemma jw_herm {k : ℕ} (r : Fin (2 * k)) : (jwMat k r)ᴴ = jwMat k r := by
  ext u v
  rw [Matrix.conjTranspose_apply, jw_apply, jw_apply]
  by_cases h : u = flipBit (ix r) v
  · rw [if_pos h, if_pos ((eq_flip_iff _ _ _).1 h), h]
    unfold cf
    rw [pre_flip_le le_rfl, flip_same, star_mul', pre_star]
    congr 1
    unfold bf
    by_cases hr : r.1 % 2 = 0
    · simp [hr]
    · cases v (ix r) <;> simp [hr]
  · rw [if_neg h, if_neg (fun h' => h ((eq_flip_iff _ _ _).1 h')), star_zero]

lemma par_jw {k : ℕ} (r : Fin (2 * k)) :
    Matrix.diagonal (paritySign (k := k)) * jwMat k r =
      -(jwMat k r * Matrix.diagonal (paritySign (k := k))) := by
  ext u v
  rw [Matrix.neg_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, jw_apply]
  by_cases h : u = flipBit (ix r) v
  · rw [if_pos h, h, par_flip]; ring
  · simp [h]

noncomputable def pcf {k : ℕ} (j : Fin k) (v : SpinorIndex k) : ℂ := if v j then -1 else 1

lemma jw_pair {k : ℕ} (j : Fin k) :
    Complex.I • (jwMat k ⟨2 * j.1, by omega⟩ * jwMat k ⟨2 * j.1 + 1, by omega⟩) =
      Matrix.diagonal (pcf j) := by
  have h1 : ix (⟨2 * j.1, by omega⟩ : Fin (2 * k)) = j := by
    apply Fin.ext; simp [ix]
  have h2 : ix (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k)) = j := by
    apply Fin.ext; simp only [ix]; omega
  ext u v
  rw [Matrix.smul_apply, jw_mul, h1, h2, flip_flip, Matrix.diagonal_apply]
  by_cases h : u = v
  · subst h
    rw [if_pos rfl, if_pos rfl]
    unfold cf
    rw [h1, h2, pre_flip_le le_rfl]
    have e : ∀ a b p : ℂ, p * p = 1 → a * p * (b * p) = a * b := by
      intro a b p hp
      linear_combination (a * b) * hp
    rw [e _ _ _ (pre_sq _ _)]
    have h3 : (2 * j.1 + 1) % 2 = 1 := by omega
    unfold bf pcf
    cases u j <;> simp [h3]
  · simp [h]

lemma list_diag {k : ℕ} (f : Fin k → SpinorIndex k → ℂ) :
    ((List.finRange k).map (fun j => (Matrix.diagonal (f j) : SpinorMat k))).prod =
      Matrix.diagonal (∏ j, f j) := by
  rw [Fin.prod_univ_def]
  have := map_list_prod (Matrix.diagonalRingHom (SpinorIndex k) ℂ) ((List.finRange k).map f)
  rw [List.map_map] at this
  exact this.symm

lemma prod_half {k : ℕ} : (∏ j : Fin k, fun v : SpinorIndex k => (2 : ℂ)⁻¹ * (1 + pcf j v)) =
    fun v => if v = (fun _ => false) then (1 : ℂ) else 0 := by
  funext v
  rw [Finset.prod_apply]
  by_cases h : v = fun _ => false
  · rw [if_pos h]
    refine Finset.prod_eq_one fun j _ => ?_
    subst h; simp only [pcf]; norm_num
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have : v j = true := by simpa using hj
    simp [pcf, this]

lemma half_diag {k : ℕ} (j : Fin k) : (2 : ℂ)⁻¹ • (1 + Matrix.diagonal (pcf j)) =
    (Matrix.diagonal (fun v : SpinorIndex k => (2 : ℂ)⁻¹ * (1 + pcf j v)) : SpinorMat k) := by
  ext u v
  by_cases h : u = v
  · subst h; simp
  · simp [h]

lemma zeroProj_eq {k : ℕ} : zeroProj k = Matrix.single (fun _ => false) (fun _ => false) 1 := by
  ext u v
  unfold zeroProj
  rw [Matrix.diagonal_apply, Matrix.single_apply]
  by_cases h : u = v
  · subst h
    by_cases h2 : u = fun _ => false
    · simp [h2]
    · simp [h2, Ne.symm h2]
  · rw [if_neg h, if_neg]
    rintro ⟨rfl, rfl⟩; exact h rfl

lemma jw_single {k : ℕ} (r : Fin (2 * k)) (u v : SpinorIndex k) :
    jwMat k r * Matrix.single u v 1 = cf r u • Matrix.single (flipBit (ix r) u) v 1 := by
  ext a b
  rw [Matrix.smul_apply, Matrix.single_apply]
  by_cases hb : v = b
  · subst hb
    rw [Matrix.mul_single_apply_same, jw_apply]
    by_cases ha : a = flipBit (ix r) u
    · simp [ha]
    · simp [ha, Ne.symm ha]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm hb)]
    simp [hb]

lemma bits_ind {k : ℕ} (P : SpinorIndex k → Prop) (h0 : P (fun _ => false))
    (hs : ∀ j v, P v → P (flipBit j v)) (v : SpinorIndex k) : P v := by
  have key : ∀ s : Finset (Fin k), P (fun i => decide (i ∈ s)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      have := hs a _ ih
      convert this using 1
      funext i
      by_cases h : i = a
      · subst h; simp [flipBit, ha]
      · simp [flipBit, h]
  have := key (Finset.univ.filter fun i => v i = true)
  simpa using this

lemma top_of_jw {k : ℕ} (S : Subalgebra ℂ (SpinorMat k)) (hS : ∀ r, jwMat k r ∈ S) : S = ⊤ := by
  have hz : zeroProj k ∈ S := by
    have : zeroProj k = ((List.finRange k).map (fun j => (2 : ℂ)⁻¹ •
        (1 + Matrix.diagonal (pcf j) : SpinorMat k))).prod := by
      simp_rw [half_diag]
      rw [list_diag, prod_half]; rfl
    rw [this]
    refine S.list_prod_mem ?_
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    refine S.smul_mem (S.add_mem S.one_mem ?_) _
    rw [← jw_pair]
    exact S.smul_mem (S.mul_mem (hS _) (hS _)) _
  have hl : ∀ (j : Fin k) (u v : SpinorIndex k), Matrix.single u v (1 : ℂ) ∈ S →
      Matrix.single (flipBit j u) v (1 : ℂ) ∈ S := by
    intro j u v h
    have h1 : ix (⟨2 * j.1, by omega⟩ : Fin (2 * k)) = j := by
      apply Fin.ext; simp [ix]
    have h2 := jw_single ⟨2 * j.1, by omega⟩ u v
    have hc : cf (⟨2 * j.1, by omega⟩ : Fin (2 * k)) u = prefixSign j u := by
      unfold cf; rw [h1]; simp [bf]
    rw [h1, hc] at h2
    have h3 := S.smul_mem (S.mul_mem (hS ⟨2 * j.1, by omega⟩) h) (prefixSign j u)
    rwa [h2, smul_smul, pre_sq, one_smul] at h3
  have hr : ∀ (j : Fin k) (u v : SpinorIndex k), Matrix.single u v (1 : ℂ) ∈ S →
      Matrix.single u (flipBit j v) (1 : ℂ) ∈ S := by
    intro j u v h
    have h1 : ix (⟨2 * j.1, by omega⟩ : Fin (2 * k)) = j := by
      apply Fin.ext; simp [ix]
    have h2 := congrArg Matrix.conjTranspose (jw_single ⟨2 * j.1, by omega⟩ v u)
    have hc : cf (⟨2 * j.1, by omega⟩ : Fin (2 * k)) v = prefixSign j v := by
      unfold cf; rw [h1]; simp [bf]
    rw [h1, hc, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, jw_herm, pre_star,
      Matrix.conjTranspose_single, Matrix.conjTranspose_single, star_one] at h2
    have h3 := S.smul_mem (S.mul_mem h (hS ⟨2 * j.1, by omega⟩)) (prefixSign j v)
    rwa [h2, smul_smul, pre_sq, one_smul] at h3
  have ha : ∀ u v : SpinorIndex k, Matrix.single u v (1 : ℂ) ∈ S := by
    intro u v
    refine bits_ind (fun u => Matrix.single u v (1 : ℂ) ∈ S) ?_ (fun j u h => hl j u v h) u
    refine bits_ind (fun v => Matrix.single (fun _ => false) v (1 : ℂ) ∈ S) ?_
      (fun j v h => hr j _ v h) v
    rw [← zeroProj_eq]; exact hz
  rw [eq_top_iff]
  intro A _
  rw [Matrix.matrix_eq_sum_single A]
  refine S.sum_mem fun u _ => S.sum_mem fun v _ => ?_
  have := S.smul_mem (ha u v) (A u v)
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at this

noncomputable def jwLin (k : ℕ) : (Fin (2 * k) → ℂ) →ₗ[ℂ] SpinorMat k :=
  ∑ r, (LinearMap.proj r : (Fin (2 * k) → ℂ) →ₗ[ℂ] ℂ).smulRight (jwMat k r)

lemma jwLin_apply (k : ℕ) (v : Fin (2 * k) → ℂ) : jwLin k v = ∑ r, v r • jwMat k r := by
  simp [jwLin]

lemma quad_apply (k : ℕ) (v : Fin (2 * k) → ℂ) : cliffordQuad k v = ∑ r, v r * v r := by
  simp [cliffordQuad, QuadraticMap.weightedSumSquares_apply]

lemma jwLin_sq (k : ℕ) (v : Fin (2 * k) → ℂ) :
    jwLin k v * jwLin k v = algebraMap ℂ (SpinorMat k) (cliffordQuad k v) := by
  have h1 : jwLin k v * jwLin k v = ∑ r, ∑ s, (v r * v s) • (jwMat k r * jwMat k s) := by
    rw [jwLin_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [smul_mul_smul_comm]
  have h2 : jwLin k v * jwLin k v = ∑ r, ∑ s, (v r * v s) • (jwMat k s * jwMat k r) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [mul_comm (v s)]
  have h3 : (2 : ℂ) • (jwLin k v * jwLin k v) =
      (2 : ℂ) • algebraMap ℂ (SpinorMat k) (cliffordQuad k v) := by
    rw [two_smul]
    nth_rw 1 [h1]
    rw [h2, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← smul_add, jw_car]
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [quad_apply, Algebra.algebraMap_eq_smul_one, Finset.sum_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_comm]
  exact smul_right_injective _ (two_ne_zero (α := ℂ)) h3

noncomputable def rho (k : ℕ) : CliffEven k →ₐ[ℂ] SpinorMat k :=
  CliffordAlgebra.lift (cliffordQuad k) ⟨jwLin k, jwLin_sq k⟩

lemma rho_gen (k : ℕ) (r : Fin (2 * k)) : rho k (cliffordGen k r) = jwMat k r := by
  unfold rho cliffordGen
  rw [CliffordAlgebra.lift_ι_apply, jwLin_apply]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma rho_surj (k : ℕ) : Function.Surjective (rho k) := by
  rw [← AlgHom.range_eq_top]
  exact top_of_jw _ fun r => ⟨_, rho_gen k r⟩

lemma gen_sq (k : ℕ) (r : Fin (2 * k)) : cliffordGen k r * cliffordGen k r = 1 := by
  unfold cliffordGen
  rw [CliffordAlgebra.ι_sq_scalar, quad_apply, Finset.sum_eq_single r]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma gen_anti (k : ℕ) {r s : Fin (2 * k)} (h : r ≠ s) :
    cliffordGen k r * cliffordGen k s = -(cliffordGen k s * cliffordGen k r) := by
  rw [eq_neg_iff_add_eq_zero]
  unfold cliffordGen
  rw [CliffordAlgebra.ι_mul_ι_add_swap]
  have : QuadraticMap.polar (cliffordQuad k) (Pi.single r 1) (Pi.single s 1) = 0 := by
    unfold QuadraticMap.polar
    rw [quad_apply, quad_apply, quad_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : i = r
    · subst h1; simp [h]
    · simp [h1]
  rw [this, map_zero]

lemma iota_eq (k : ℕ) (v : Fin (2 * k) → ℂ) :
    CliffordAlgebra.ι (cliffordQuad k) v = ∑ r, v r • cliffordGen k r := by
  have hv : v = ∑ r, v r • (Pi.single r (1 : ℂ) : Fin (2 * k) → ℂ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul]; rfl

lemma exists_span (k : ℕ) (n : ℕ) (hn : n ≤ 2 * k) : ∃ B : Submodule ℂ (CliffEven k),
    Module.Finite ℂ B ∧ Module.finrank ℂ B ≤ 2 ^ n ∧ (1 : CliffEven k) ∈ B ∧
    ∀ r : Fin (2 * k), r.1 < n → ∀ b ∈ B, cliffordGen k r * b ∈ B := by
  induction n with
  | zero =>
    refine ⟨Submodule.span ℂ {1}, inferInstance, ?_, Submodule.mem_span_singleton_self _, ?_⟩
    · simpa using finrank_span_le_card (R := ℂ) ({1} : Set (CliffEven k))
    · intro r hr; omega
  | succ n ih =>
    obtain ⟨B, hf, hd, h1, hB⟩ := ih (by omega)
    let e := cliffordGen k ⟨n, by omega⟩
    let L : CliffEven k →ₗ[ℂ] CliffEven k := LinearMap.mulLeft ℂ e
    haveI : Module.Finite ℂ (B.map L) := inferInstance
    refine ⟨B ⊔ B.map L, inferInstance, ?_, Submodule.mem_sup_left h1, ?_⟩
    · have a := Submodule.finrank_add_le_finrank_add_finrank B (B.map L)
      have b := Submodule.finrank_map_le L B
      rw [pow_succ]; omega
    · intro r hr b hb
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hb
      obtain ⟨z, hz, rfl⟩ := hy
      rw [mul_add]
      by_cases hrn : r.1 = n
      · have hre : cliffordGen k r = e := congrArg (cliffordGen k) (Fin.ext hrn)
        refine Submodule.add_mem _ (Submodule.mem_sup_right ⟨x, hx, ?_⟩) (Submodule.mem_sup_left ?_)
        · rw [hre]; rfl
        · have : cliffordGen k r * L z = z := by
            rw [hre]
            change e * (e * z) = z
            rw [← mul_assoc, gen_sq, one_mul]
          rw [this]; exact hz
      · have hlt : r.1 < n := by omega
        refine Submodule.add_mem _ (Submodule.mem_sup_left (hB r hlt x hx))
          (Submodule.mem_sup_right ⟨-(cliffordGen k r * z), B.neg_mem (hB r hlt z hz), ?_⟩)
        change e * (-(cliffordGen k r * z)) = cliffordGen k r * (e * z)
        have hne : r ≠ ⟨n, by omega⟩ := fun h => hrn (congrArg Fin.val h)
        rw [← mul_assoc, gen_anti k hne, mul_neg, neg_mul, mul_assoc]

lemma finite_cliff (k : ℕ) : Module.Finite ℂ (CliffEven k) ∧
    Module.finrank ℂ (CliffEven k) ≤ 2 ^ (2 * k) := by
  obtain ⟨B, hf, hd, h1, hB⟩ := exists_span k (2 * k) le_rfl
  have ht : B = ⊤ := by
    rw [eq_top_iff]
    intro x _
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact B.smul_mem _ h1
    | add x y hx hy => exact B.add_mem (hx trivial) (hy trivial)
    | ι_mul x m hx =>
      rw [iota_eq, Finset.sum_mul]
      refine B.sum_mem fun r _ => ?_
      rw [smul_mul_assoc]
      exact B.smul_mem _ (hB r r.2 x (hx trivial))
  subst ht
  exact ⟨Module.finite_def.2 (Module.Finite.iff_fg.1 hf), by rwa [finrank_top] at hd⟩

lemma rho_bij (k : ℕ) : Function.Bijective (rho k) := by
  obtain ⟨hf, hd⟩ := finite_cliff k
  have hm : Module.finrank ℂ (SpinorMat k) = 2 ^ (2 * k) := by
    rw [Module.finrank_matrix]
    simp [two_mul, pow_add]
  have hs := rho_surj k
  have h1 : Module.finrank ℂ (SpinorMat k) ≤ Module.finrank ℂ (CliffEven k) :=
    LinearMap.finrank_le_finrank_of_surjective (f := (rho k).toLinearMap) hs
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (rho k).toLinearMap) (by omega)).2 hs, hs⟩

noncomputable def rhoE (k : ℕ) : CliffEven k ≃ₐ[ℂ] SpinorMat k :=
  AlgEquiv.ofBijective (rho k) (rho_bij k)

lemma rhoE_gen (k : ℕ) (r : Fin (2 * k)) : rhoE k (cliffordGen k r) = jwMat k r := rho_gen k r

lemma rhoE_pair (k : ℕ) (j : Fin k) : rhoE k (pairChirality k j) = Matrix.diagonal (pcf j) := by
  unfold pairChirality
  rw [map_smul, map_mul, rhoE_gen, rhoE_gen, jw_pair]

lemma rhoE_vol (k : ℕ) : rhoE k (volumeElem k) = Matrix.diagonal (paritySign (k := k)) := by
  unfold volumeElem
  rw [map_list_prod, List.map_map]
  have : (rhoE k ∘ pairChirality k) = fun j => (Matrix.diagonal (pcf j) : SpinorMat k) :=
    funext fun j => rhoE_pair k j
  rw [this, list_diag]
  congr 1
  funext v
  rw [Finset.prod_apply]; rfl

lemma rhoE_proj (k : ℕ) : rhoE k (minimalProj k) = zeroProj k := by
  unfold minimalProj
  rw [map_list_prod, List.map_map]
  have : (rhoE k ∘ fun j => ((2 : ℂ)⁻¹) • (1 + pairChirality k j)) =
      fun j => (Matrix.diagonal (fun v : SpinorIndex k => (2 : ℂ)⁻¹ * (1 + pcf j v)) :
        SpinorMat k) := by
    funext j
    rw [← half_diag, ← rhoE_pair]
    simp only [Function.comp, map_smul, map_add, map_one]
  rw [this, list_diag, prod_half]; rfl

lemma om_sq (k : ℕ) : (Matrix.diagonal (paritySign (k := k)) : SpinorMat k) *
    Matrix.diagonal (paritySign (k := k)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext v; exact par_sq v

lemma twist (k : ℕ) (γ : SpinorMat k) (h : ∀ r, γ * jwMat k r = -(jwMat k r * γ))
    (x : CliffEven k) : γ * rhoE k x = rhoE k (CliffordAlgebra.involute x) * γ := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgEquiv.commutes]
    exact (Algebra.commutes r γ).symm
  | add x y hx hy => rw [map_add, map_add, map_add, mul_add, add_mul, hx, hy]
  | ι_mul x m hx =>
    have hm : γ * rhoE k (CliffordAlgebra.ι (cliffordQuad k) m) =
        -(rhoE k (CliffordAlgebra.ι (cliffordQuad k) m) * γ) := by
      rw [iota_eq, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul, rhoE_gen, mul_smul_comm, smul_mul_assoc, h, smul_neg]
    rw [map_mul, map_mul, map_mul, CliffordAlgebra.involute_ι, map_neg, ← mul_assoc, hm,
      neg_mul, neg_mul, neg_mul, mul_assoc, hx, mul_assoc]

lemma even_iff (k : ℕ) (x : CliffEven k) :
    (x ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 0 ↔ CliffordAlgebra.involute x = x) ∧
    (x ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 1 ↔ CliffordAlgebra.involute x = -x) := by
  have hc := (CliffordAlgebra.evenOdd_isCompl (Q := cliffordQuad k)).sup_eq_top
  have hx : x ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 0 ⊔
      CliffordAlgebra.evenOdd (cliffordQuad k) 1 := by rw [hc]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  have h1 := CliffordAlgebra.involute_eq_of_mem_even ha
  have h2 := CliffordAlgebra.involute_eq_of_mem_odd hb
  have z : ∀ c : CliffEven k, c = -c → c = 0 := by
    intro c hc
    have : (2 : ℂ) • c = 0 := by rw [two_smul]; nth_rw 2 [hc]; exact add_neg_cancel c
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  refine ⟨⟨CliffordAlgebra.involute_eq_of_mem_even, fun h => ?_⟩,
    ⟨CliffordAlgebra.involute_eq_of_mem_odd, fun h => ?_⟩⟩
  · rw [map_add, h1, h2] at h
    have := z b (add_left_cancel h).symm
    rw [this, add_zero]; exact ha
  · rw [map_add, h1, h2, neg_add] at h
    have := z a (add_right_cancel h)
    rw [this, zero_add]; exact hb

lemma grade_iff (k : ℕ) (x : CliffEven k) :
    (x ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 0 ↔
      rhoE k (volumeElem k) * rhoE k x = rhoE k x * rhoE k (volumeElem k)) ∧
    (x ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 1 ↔
      rhoE k (volumeElem k) * rhoE k x = -(rhoE k x * rhoE k (volumeElem k))) := by
  have hu : ∀ a b : SpinorMat k, a * Matrix.diagonal (paritySign (k := k)) =
      b * Matrix.diagonal (paritySign (k := k)) → a = b := by
    intro a b h
    have := congrArg (· * Matrix.diagonal (paritySign (k := k))) h
    simpa only [mul_assoc, om_sq, mul_one] using this
  rw [(even_iff k x).1, (even_iff k x).2, rhoE_vol, twist k _ par_jw]
  refine ⟨⟨fun h => by rw [h], fun h => (rhoE k).injective (hu _ _ h)⟩,
    ⟨fun h => by rw [h, map_neg, neg_mul], fun h => (rhoE k).injective (hu _ _ ?_)⟩⟩
  rw [h, map_neg, neg_mul]

lemma gamma_iff (k : ℕ) (γ : SpinorMat k) :
    (γ * γ = 1 ∧ ∀ r : Fin (2 * k), γ * jwMat k r = -(jwMat k r * γ)) ↔
      (γ = Matrix.diagonal (paritySign (k := k)) ∨
        γ = -(Matrix.diagonal (paritySign (k := k)))) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨ω, hω⟩ : ∃ ω : SpinorMat k, ω = Matrix.diagonal (paritySign (k := k)) := ⟨_, rfl⟩
    have hp : ∀ r, ω * jwMat k r = -(jwMat k r * ω) := by rw [hω]; exact par_jw
    have hs : ω * ω = 1 := by rw [hω, om_sq]
    rw [← hω]
    have hS : Subalgebra.centralizer ℂ {γ * ω} = (⊤ : Subalgebra ℂ (SpinorMat k)) := by
      refine top_of_jw _ fun r => ?_
      rw [Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      rw [mul_assoc, hp, mul_neg, ← mul_assoc, h2, neg_mul, neg_neg, mul_assoc]
    have hc : ∀ A : SpinorMat k, γ * ω * A = A * (γ * ω) := by
      intro A
      have : A ∈ Subalgebra.centralizer ℂ {γ * ω} := by rw [hS]; exact Algebra.mem_top
      exact (Subalgebra.mem_centralizer_iff ℂ).1 this _ rfl
    obtain ⟨c, hcc⟩ := Matrix.mem_range_scalar_of_commute_single (M := γ * ω)
      (fun i j _ => (hc _).symm)
    have hg : γ = c • ω := by
      have : γ = γ * ω * ω := by rw [mul_assoc, hs, mul_one]
      rw [this, ← hcc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_mul_assoc, one_mul]
    have hc2 : c * c = 1 := by
      rw [hg, smul_mul_smul_comm, hs] at h1
      have := congrFun (congrFun h1 (fun _ => false)) (fun _ => false)
      simpa using this
    rcases mul_self_eq_one_iff.1 hc2 with h | h
    · left; rw [hg, h, one_smul]
    · right; rw [hg, h, neg_smul, one_smul]
  · rintro (rfl | rfl)
    · exact ⟨om_sq k, par_jw⟩
    · refine ⟨by rw [neg_mul_neg, om_sq], fun r => ?_⟩
      rw [neg_mul, par_jw, mul_neg]

lemma zp_sq (k : ℕ) : zeroProj k * zeroProj k = zeroProj k := by
  rw [zeroProj_eq, Matrix.single_mul_single_same, one_mul]

lemma zp_herm (k : ℕ) : (zeroProj k)ᴴ = zeroProj k := by
  rw [zeroProj_eq, Matrix.conjTranspose_single, star_one]

lemma zp_om (k : ℕ) : zeroProj k * Matrix.diagonal (paritySign (k := k)) = zeroProj k := by
  unfold zeroProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext v
  by_cases h : v = fun _ => false
  · rw [h, par_zero]; simp
  · simp [h]

lemma om_zp (k : ℕ) : Matrix.diagonal (paritySign (k := k)) * zeroProj k = zeroProj k := by
  unfold zeroProj
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext v
  by_cases h : v = fun _ => false
  · rw [h, par_zero]; simp
  · simp [h]

lemma zp_tr (k : ℕ) : Matrix.trace (zeroProj k) = 1 := by
  rw [zeroProj_eq, Matrix.trace_single_eq_same]

lemma zp_mul_apply (k : ℕ) (B : SpinorMat k) (u v : SpinorIndex k) :
    (zeroProj k * B) u v = if u = (fun _ => false) then B u v else 0 := by
  unfold zeroProj
  rw [Matrix.diagonal_mul]; split_ifs <;> simp

lemma full (k : ℕ) (x : CliffEven k) : ∃ n : ℕ, ∃ a b : Fin n → CliffEven k,
    x = ∑ i : Fin n, a i * minimalProj k * b i := by
  let e := Fintype.equivFin (SpinorIndex k)
  refine ⟨_, fun i => (rhoE k).symm (Matrix.single (e.symm i) (fun _ => false) 1),
    fun i => (rhoE k).symm (Matrix.single (fun _ => false) (e.symm i) 1) * x, ?_⟩
  rw [e.symm.sum_comp (fun u => (rhoE k).symm (Matrix.single u (fun _ => false) 1) *
    minimalProj k * ((rhoE k).symm (Matrix.single (fun _ => false) u 1) * x))]
  apply (rhoE k).injective
  simp_rw [map_sum, map_mul, AlgEquiv.apply_symm_apply, rhoE_proj, zeroProj_eq, ← mul_assoc,
    Matrix.single_mul_single_same, one_mul]
  rw [← Finset.sum_mul]
  have : ∑ u : SpinorIndex k, Matrix.single u u (1 : ℂ) = 1 := by
    ext a b
    rw [Matrix.sum_apply]
    simp only [Matrix.single_apply, Matrix.one_apply]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun c _ => if_neg ?_
      rintro ⟨rfl, rfl⟩; exact h rfl
  rw [this, one_mul]

lemma corner_row {k : ℕ} (b : cornerSubmodule k (zeroProj k)) {u : SpinorIndex k}
    (hu : u ≠ fun _ => false) (v : SpinorIndex k) : b.1 u v = 0 := by
  have h : zeroProj k * b.1 = b.1 := b.2
  rw [← h, zp_mul_apply, if_neg hu]

noncomputable def cornerE (k : ℕ) : cornerSubmodule k (zeroProj k) ≃ₗ[ℂ] (SpinorIndex k → ℂ) where
  toFun b := b.1 (fun _ => false)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨Matrix.of fun u v => if u = (fun _ => false) then r v else 0, by
    change zeroProj k * _ = _
    ext u v
    rw [zp_mul_apply]
    by_cases h : u = fun _ => false <;> simp [h]⟩
  left_inv b := by
    apply Subtype.ext
    ext u v
    by_cases h : u = fun _ => false
    · simp [h]
    · simp [h, corner_row b h]
  right_inv r := by
    funext v; simp

noncomputable def psiL (k : ℕ) :
    (SpinorSpace k ⊗[ℂ] cornerSubmodule k (zeroProj k)) →ₗ[ℂ] SpinorMat k :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun (w : SpinorSpace k) (b : cornerSubmodule k (zeroProj k)) =>
      (Matrix.of fun u v => w u * b.1 (fun _ => false) v : SpinorMat k))
    (by intros; ext; simp [add_mul])
    (by intros; ext; simp [mul_assoc])
    (by intros; ext; simp [mul_add])
    (by intros; ext; simp [mul_left_comm]))

lemma psiL_apply (k : ℕ) (w : SpinorSpace k) (b : cornerSubmodule k (zeroProj k))
    (u v : SpinorIndex k) : psiL k (w ⊗ₜ[ℂ] b) u v = w u * b.1 (fun _ => false) v := by
  simp [psiL]

lemma psiL_surj (k : ℕ) : Function.Surjective (psiL k) := by
  intro A
  refine ⟨∑ u, (Pi.single u 1 : SpinorSpace k) ⊗ₜ[ℂ] (cornerE k).symm (A u), ?_⟩
  ext a b
  rw [map_sum, Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [psiL_apply]
    simp [cornerE]
  · intro c _ hc
    rw [psiL_apply]; simp [Ne.symm hc]
  · simp

lemma psiL_bij (k : ℕ) : Function.Bijective (psiL k) := by
  haveI : Module.Finite ℂ (cornerSubmodule k (zeroProj k)) := inferInstance
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 (psiL_surj k),
    psiL_surj k⟩
  rw [Module.finrank_tensorProduct, (cornerE k).finrank_eq, Module.finrank_matrix]
  simp

lemma morita (k : ℕ) (P Γ : SpinorMat k) (hP : P = zeroProj k)
    (hΓ : Γ = Matrix.diagonal (paritySign (k := k))) :
    ∃ (hPΓ : P * Γ = Γ * P)
      (Ψ : (SpinorSpace k ⊗[ℂ] cornerSubmodule k P) ≃ₗ[ℂ] SpinorMat k),
      (∀ (a : SpinorMat k) (w : SpinorSpace k) (b : cornerSubmodule k P),
        Ψ ((a *ᵥ w) ⊗ₜ[ℂ] b) = a * Ψ (w ⊗ₜ[ℂ] b)) ∧
      (∀ (w : SpinorSpace k) (b : cornerSubmodule k P) (c : SpinorMat k),
        Ψ (w ⊗ₜ[ℂ] cornerRightMul b c) = Ψ (w ⊗ₜ[ℂ] b) * c) ∧
      (∀ (w : SpinorSpace k) (b : cornerSubmodule k P),
        Ψ ((Γ *ᵥ w) ⊗ₜ[ℂ] cornerGrade hPΓ b) = Γ * Ψ (w ⊗ₜ[ℂ] b) * Γ) ∧
      (∀ (w₁ w₂ : SpinorSpace k) (b₁ b₂ : cornerSubmodule k P),
        (Ψ (w₁ ⊗ₜ[ℂ] b₁))ᴴ * Ψ (w₂ ⊗ₜ[ℂ] b₂) =
          (∑ u : SpinorIndex k, star (w₁ u) * w₂ u) • (b₁.1ᴴ * b₂.1)) := by
  subst hP hΓ
  refine ⟨by rw [zp_om, om_zp], LinearEquiv.ofBijective (psiL k) (psiL_bij k), ?_, ?_, ?_, ?_⟩
  · intro a w b
    simp only [LinearEquiv.ofBijective_apply]
    ext u v
    rw [psiL_apply, Matrix.mul_apply]
    simp_rw [psiL_apply]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  · intro w b c
    simp only [LinearEquiv.ofBijective_apply]
    ext u v
    rw [psiL_apply, Matrix.mul_apply]
    simp_rw [psiL_apply]
    simp only [cornerRightMul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  · intro w b
    simp only [LinearEquiv.ofBijective_apply]
    ext u v
    rw [psiL_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, psiL_apply, Matrix.mulVec_diagonal]
    simp only [cornerGrade]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, par_zero]
    ring
  · intro w₁ w₂ b₁ b₂
    simp only [LinearEquiv.ofBijective_apply]
    ext u v
    rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Finset.sum_eq_single (fun _ => false : SpinorIndex k)
        (f := fun j => (b₁.1ᴴ) u j * b₂.1 j v)]
    · simp_rw [Matrix.conjTranspose_apply, psiL_apply, star_mul', smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · intro c _ hc
      rw [corner_row b₂ hc, mul_zero]
    · simp

lemma kron_par (k l : ℕ) : kroneckerSpinor k l (Matrix.diagonal (paritySign (k := k)))
    (Matrix.diagonal (paritySign (k := l))) = Matrix.diagonal (paritySign (k := k + l)) ∧
    kroneckerSpinor k l (zeroProj k) (zeroProj l) = zeroProj (k + l) := by
  have split : ∀ u v : SpinorIndex (k + l), u = v ↔
      ((fun i : Fin k => u ⟨i.1, by omega⟩) = (fun i : Fin k => v ⟨i.1, by omega⟩) ∧
       (fun j : Fin l => u ⟨k + j.1, by omega⟩) = (fun j : Fin l => v ⟨k + j.1, by omega⟩)) := by
    intro u v
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      funext i
      exact Fin.addCases (motive := fun i => u i = v i)
        (fun a => congrFun h1 a) (fun b => congrFun h2 b) i
  constructor
  · ext u v
    simp only [kroneckerSpinor, Matrix.of_apply, Matrix.diagonal_apply]
    rw [ite_zero_mul_ite_zero]
    refine if_congr (split u v).symm ?_ rfl
    unfold paritySign
    rw [Fin.prod_univ_add]; rfl
  · ext u v
    simp only [kroneckerSpinor, zeroProj, Matrix.of_apply, Matrix.diagonal_apply]
    rw [ite_zero_mul_ite_zero]
    refine if_congr (split u v).symm ?_ rfl
    rw [ite_zero_mul_ite_zero, one_mul]
    exact if_congr (split u (fun _ => false)).symm rfl rfl

lemma part2 : (let u : CliffEven 1 := 1 + pairChirality 1 ⟨0, by omega⟩
      u * u = (2 : ℂ) • u ∧ u * u ≠ u) ∧
      ∀ v : SpinorSpace 1,
        zeroProj 1 *ᵥ v = v ↔ Matrix.diagonal (paritySign (k := 1)) *ᵥ v = v := by
  constructor
  · intro u
    have hu : rhoE 1 u = Matrix.diagonal (fun v => 1 + pcf 0 v) := by
      change rhoE 1 (1 + pairChirality 1 ⟨0, _⟩) = _
      rw [map_add, map_one, rhoE_pair, ← Matrix.diagonal_one, Matrix.diagonal_add]; rfl
    have h1 : u * u = (2 : ℂ) • u := by
      apply (rhoE 1).injective
      rw [map_mul, map_smul, hu, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
      congr 1; funext v
      simp only [Pi.smul_apply, smul_eq_mul, pcf]
      split_ifs <;> norm_num
    refine ⟨h1, fun h => ?_⟩
    rw [h1, two_smul, add_eq_left] at h
    rw [h, map_zero] at hu
    have := congrFun (congrFun hu (fun _ => false)) (fun _ => false)
    rw [Matrix.diagonal_apply_eq] at this
    simp only [pcf, Matrix.zero_apply] at this
    norm_num at this
  · intro v
    rw [funext_iff, funext_iff]
    unfold zeroProj
    refine forall_congr' fun u => ?_
    rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
    have h0 : u = (fun _ => false) ↔ u 0 = false := by
      rw [funext_iff]; simp [Fin.forall_fin_one]
    unfold paritySign
    rw [Fin.prod_univ_one]
    cases h : u 0
    · rw [if_pos (h0.2 h)]; simp
    · rw [if_neg (fun h' => by simp [h0.1 h'] at h)]
      simp only [zero_mul, if_true, neg_mul, one_mul]
      constructor
      · intro h; rw [← h]; simp
      · intro h; linear_combination (1/2 : ℂ) * h

end OMA.P5945

open OMA.S_mo_5945 OMA.P5945
open scoped Matrix TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_5945.main := by
  refine ⟨fun k => ⟨rhoE k, fun r => ⟨rhoE_gen k r, jw_herm r⟩, jw_car, ?_, ?_, ?_, ?_, ?_⟩,
    part2, kron_par⟩
  · refine ⟨(grade_iff k _).1.2 rfl, rhoE_vol k, ?_, ?_, grade_iff k⟩
    · rw [rhoE_vol, om_sq]
    · rw [rhoE_vol, Matrix.diagonal_conjTranspose]
      congr 1; funext v; exact par_star v
  · have hi : minimalProj k * minimalProj k = minimalProj k := by
      apply (rhoE k).injective
      rw [map_mul, rhoE_proj, zp_sq]
    refine ⟨(grade_iff k _).1.2 ?_, rhoE_proj k, hi, ?_, fun z w => ⟨?_, ?_, ?_⟩, full k⟩
    · rw [rhoE_proj, rhoE_vol, zp_om, om_zp]
    · rw [rhoE_proj, zp_herm]
    · unfold periodicityMorph
      rw [smul_mul_smul_comm, hi]
    · exact add_smul _ _ _
    · unfold periodicityMorph
      rw [map_smul, map_smul, rhoE_proj, Matrix.conjTranspose_smul, zp_herm]
  · intro γ
    rw [rhoE_vol]
    exact gamma_iff k γ
  · rw [rhoE_proj, rhoE_vol]
    refine ⟨by rw [zp_om, zp_tr], by rw [mul_neg, zp_om, Matrix.trace_neg, zp_tr], fun v => ?_⟩
    rw [Matrix.mulVec_mulVec, om_zp]
  · obtain ⟨h, Ψ, h1, h2, h3, h4⟩ := morita k _ _ (rhoE_proj k) (rhoE_vol k)
    exact ⟨h, Ψ, fun a w b => h1 _ w b, fun w b c => h2 w b _, h3, h4⟩
