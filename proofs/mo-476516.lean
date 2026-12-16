import OMAStatements.S_mo_476516
import Mathlib

-- Problem: mo-476516
-- Upstream: https://mathoverflow.net/questions/476516
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open scoped Matrix

namespace P476516
open OMA.S_mo_476516

/-! Part 1 -/

def Good {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ g : Fin m → ℝ, (∀ c, ∑ r, g r * A r c = 0) → g = 0

lemma good_of_surj {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (h : Function.Surjective A.mulVecLin) : Good A := by
  intro g hg
  have h0 : Matrix.vecMul g A = 0 := by
    funext c
    simpa [Matrix.vecMul, dotProduct] using hg c
  obtain ⟨x, hx⟩ := h g
  have h1 : g ⬝ᵥ (A.mulVec x) = 0 := by
    rw [Matrix.dotProduct_mulVec, h0, zero_dotProduct]
  have h2 : A.mulVec x = g := hx
  rw [h2] at h1
  exact dotProduct_self_eq_zero.mp h1

lemma surj_of_good {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (h : Good A) : Function.Surjective A.mulVecLin := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  apply hf
  have hg : (fun r => f (Pi.single r 1)) = 0 := by
    apply h
    intro c
    have h1 : f (A.mulVecLin (Pi.single c 1)) = 0 := hle ⟨_, rfl⟩
    have h2 : A.mulVecLin (Pi.single c 1) = ∑ r, A r c • (Pi.single r 1 : Fin m → ℝ) := by
      funext s
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h2, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  apply LinearMap.pi_ext'
  intro r
  ext
  simpa using congrFun hg r

def mv {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : Fin m) (w : Fin n → ℝ) (t : ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun r c => A r c + (if r = k then t * (w c - A r c) else 0)

lemma good_mv {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : Good A) (k : Fin m)
    (w : Fin n → ℝ) (hw : ¬ ∃ g : Fin m → ℝ, ∀ c, ∑ r, g r * A r c = w c) (t : ℝ) :
    Good (mv A k w t) := by
  intro g hg
  have key : ∀ c, ∑ r, g r * A r c + g k * t * (w c - A k c) = 0 := by
    intro c
    rw [← hg c]
    simp only [mv, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  by_cases hs : g k * t = 0
  · apply hA
    intro c
    have := key c
    rw [hs] at this
    linarith
  · exfalso
    apply hw
    refine ⟨fun r => (if r = k then 1 else 0) - g r / (g k * t), fun c => ?_⟩
    have h1 : ∑ r, ((if r = k then (1:ℝ) else 0) - g r / (g k * t)) * A r c
        = A k c - (∑ r, g r * A r c) / (g k * t) := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [h1]
    have h2 : ∑ r, g r * A r c = - (g k * t * (w c - A k c)) := by linarith [key c]
    rw [h2, neg_div, mul_div_cancel_left₀ _ hs]
    ring

lemma joined_mv {n m : ℕ} (A : LinearSurj n m) (k : Fin m)
    (w : Fin n → ℝ) (hw : ¬ ∃ g : Fin m → ℝ, ∀ c, ∑ r, g r * A.1 r c = w c) :
    ∃ A' : LinearSurj n m, Joined A A' ∧ A'.1 = mv A.1 k w 1 := by
  have hg := fun t => surj_of_good _ (good_mv A.1 (good_of_surj _ A.2) k w hw t)
  refine ⟨⟨_, hg 1⟩, ⟨⟨⟨fun t => ⟨mv A.1 k w t, hg t⟩, ?_⟩, ?_, ?_⟩⟩, rfl⟩
  · refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun r => continuous_pi fun c => ?_
    unfold mv
    by_cases h : r = k
    · simp only [h, if_true]
      fun_prop
    · simp only [h, if_false]
      fun_prop
  · apply Subtype.ext
    funext r c
    simp [mv]
  · apply Subtype.ext
    funext r c
    simp [mv]

lemma exists_avoid {n m : ℕ} (h : m < n) (A B : Matrix (Fin m) (Fin n) ℝ) :
    ∃ w : Fin n → ℝ, (¬ ∃ g : Fin m → ℝ, ∀ c, ∑ r, g r * A r c = w c) ∧
      (¬ ∃ g : Fin m → ℝ, ∀ c, ∑ r, g r * B r c = w c) := by
  have hne : ∀ A : Matrix (Fin m) (Fin n) ℝ, ∃ w, w ∉ LinearMap.range A.vecMulLinear := by
    intro A
    by_contra hcon
    have htop : LinearMap.range A.vecMulLinear = ⊤ :=
      eq_top_iff.mpr fun w _ => by
        by_contra hh
        exact hcon ⟨w, hh⟩
    have h1 := LinearMap.finrank_range_le A.vecMulLinear
    rw [htop, finrank_top] at h1
    simp at h1
    omega
  have hconv : ∀ (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ),
      w ∉ LinearMap.range A.vecMulLinear → ¬ ∃ g : Fin m → ℝ, ∀ c, ∑ r, g r * A r c = w c := by
    rintro A w hw ⟨g, hg⟩
    apply hw
    refine ⟨g, ?_⟩
    funext c
    simpa [Matrix.vecMul, dotProduct] using hg c
  obtain ⟨x, hx⟩ := hne A
  obtain ⟨y, hy⟩ := hne B
  by_cases hxB : x ∈ LinearMap.range B.vecMulLinear
  · by_cases hyA : y ∈ LinearMap.range A.vecMulLinear
    · refine ⟨x + y, hconv _ _ fun hh => hx ?_, hconv _ _ fun hh => hy ?_⟩
      · exact (Submodule.add_mem_iff_left _ hyA).mp hh
      · exact (Submodule.add_mem_iff_right _ hxB).mp hh
    · exact ⟨y, hconv _ _ hyA, hconv _ _ hy⟩
  · exact ⟨x, hconv _ _ hx, hconv _ _ hxB⟩

lemma joined_all {n m : ℕ} (h : m < n) (A B : LinearSurj n m) : Joined A B := by
  have key : ∀ s : Finset (Fin m), ∃ A' B' : LinearSurj n m, Joined A A' ∧ Joined B B' ∧
      ∀ r ∈ s, ∀ c, A'.1 r c = B'.1 r c := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨A, B, Joined.refl _, Joined.refl _, by simp⟩
    | insert k s hk ih =>
      obtain ⟨A', B', hA, hB, hs⟩ := ih
      obtain ⟨w, hwA, hwB⟩ := exists_avoid h A'.1 B'.1
      obtain ⟨A2, hA2, eA⟩ := joined_mv A' k w hwA
      obtain ⟨B2, hB2, eB⟩ := joined_mv B' k w hwB
      refine ⟨A2, B2, hA.trans hA2, hB.trans hB2, ?_⟩
      intro r hr c
      rw [eA, eB]
      by_cases hrk : r = k
      · simp [mv, hrk]
      · simp only [mv, hrk, if_false, add_zero]
        exact hs r ((Finset.mem_insert.mp hr).resolve_left hrk) c
  obtain ⟨A', B', hA, hB, hs⟩ := key Finset.univ
  have : A' = B' := by
    apply Subtype.ext
    funext r c
    exact hs r (Finset.mem_univ _) c
  subst this
  exact hA.trans hB.symm

lemma nonempty_surj {n m : ℕ} (h : m ≤ n) : Nonempty (LinearSurj n m) := by
  refine ⟨⟨fun r c => if c = Fin.castLE h r then 1 else 0, surj_of_good _ ?_⟩⟩
  intro g hg
  funext r
  have h1 := hg (Fin.castLE h r)
  have h2 : ∀ s : Fin m, (Fin.castLE h r = Fin.castLE h s) ↔ r = s := fun s =>
    (Fin.castLE_injective h).eq_iff
  simp only [h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
  exact h1

lemma part1 (n m : ℕ) (h : m < n) : IsPathConnected (Set.univ : Set (LinearSurj n m)) := by
  obtain ⟨A⟩ := nonempty_surj (n := n) (m := m) h.le
  exact ⟨A, Set.mem_univ _, fun {B} _ => joinedIn_univ.mpr (joined_all h A B)⟩

/-! Part 2 -/

abbrev O (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

lemma tmul {n : ℕ} (Q : O n) : Q.1ᵀ * Q.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.2
lemma mult {n : ℕ} (Q : O n) : Q.1 * Q.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Q.2

lemma inv_val {n : ℕ} (Q : O n) : (Q⁻¹).1 = Q.1ᵀ := by
  have h2 : Q.1 * (Q⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel Q)
  calc (Q⁻¹).1 = (Q.1ᵀ * Q.1) * (Q⁻¹).1 := by rw [tmul, Matrix.one_mul]
    _ = Q.1ᵀ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]

lemma refl_rel {n i : ℕ} (Q : O n)
    (hQ : ∀ h, h ∈ blockOrthSubgroup n i → Q * h * Q⁻¹ ∈ blockOrthSubgroup n i)
    (u : Fin n → ℝ) (c : ℝ) (hc : c ≠ 0) (hu : c * (u ⬝ᵥ u) = 2)
    (hb : ∀ j k : Fin n, (j.1 < i ↔ ¬ k.1 < i) → u j * u k = 0)
    (r s : Fin n) (hr : r.1 < i) (hs : ¬ s.1 < i) :
    Q.1.mulVec u r * Q.1.mulVec u s = 0 := by
  have hsq : Matrix.vecMulVec u u * Matrix.vecMulVec u u = (u ⬝ᵥ u) • Matrix.vecMulVec u u := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have ht : (Matrix.vecMulVec u u)ᵀ = Matrix.vecMulVec u u := by
    ext a b
    simp [Matrix.vecMulVec_apply, mul_comm]
  have hO : (1 - c • Matrix.vecMulVec u u) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    change (1 - c • Matrix.vecMulVec u u) * (1 - c • Matrix.vecMulVec u u)ᵀ = 1
    rw [Matrix.transpose_sub, Matrix.transpose_smul, ht, Matrix.transpose_one, sub_mul, mul_sub,
      mul_sub, smul_mul_smul_comm, hsq, smul_smul, mul_assoc, hu]
    simp only [Matrix.one_mul, Matrix.mul_one]
    rw [mul_comm c 2, mul_smul, two_smul]
    abel
  have hmem := hQ ⟨_, hO⟩ (by
    intro j k hjk
    have hne : j ≠ k := fun h => by
      subst h
      exact iff_not_self hjk
    simp [Matrix.sub_apply, Matrix.one_apply_ne hne, Matrix.vecMulVec_apply, hb j k hjk])
  have h1 := hmem r s (by tauto)
  have h2 : (Q * ⟨_, hO⟩ * Q⁻¹ : O n).1 = 1 - c • Matrix.vecMulVec (Q.1.mulVec u) (Q.1.mulVec u) := by
    change Q.1 * (1 - c • Matrix.vecMulVec u u) * (Q⁻¹).1 = _
    rw [inv_val, mul_sub, sub_mul, Matrix.mul_one, mult, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.mulVec,
      dotProduct]
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  rw [h2] at h1
  have hne : r ≠ s := fun h => hs (h ▸ hr)
  simp only [Matrix.sub_apply, Matrix.one_apply_ne hne, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, zero_sub, neg_eq_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left hc

lemma col_rel {n i : ℕ} (Q : O n)
    (hQ : ∀ h, h ∈ blockOrthSubgroup n i → Q * h * Q⁻¹ ∈ blockOrthSubgroup n i)
    (j : Fin n) (r s : Fin n) (hr : r.1 < i) (hs : ¬ s.1 < i) :
    Q.1 r j * Q.1 s j = 0 := by
  have := refl_rel Q hQ (Pi.single j 1) 2 two_ne_zero (by simp) (by
    intro a b hab
    by_cases ha : a = j
    · by_cases hb : b = j
      · subst ha; subst hb; exact absurd hab iff_not_self
      · simp [Pi.single_apply, hb]
    · simp [Pi.single_apply, ha]) r s hr hs
  simpa using this

lemma col_rel2 {n i : ℕ} (Q : O n)
    (hQ : ∀ h, h ∈ blockOrthSubgroup n i → Q * h * Q⁻¹ ∈ blockOrthSubgroup n i)
    (j k : Fin n) (hjk : j.1 < i ↔ k.1 < i) (r s : Fin n) (hr : r.1 < i) (hs : ¬ s.1 < i) :
    Q.1 r j * Q.1 s k + Q.1 r k * Q.1 s j = 0 := by
  have hj := col_rel Q hQ j r s hr hs
  have hk := col_rel Q hQ k r s hr hs
  by_cases he : j = k
  · subst he; linarith
  have := refl_rel Q hQ (Pi.single j 1 - Pi.single k 1) 1 one_ne_zero (by
      simp [sub_dotProduct, dotProduct_sub, Pi.single_apply, he, Ne.symm he]
      norm_num) (by
    intro a b hab
    have hz : ∀ x : Fin n, ¬ (x.1 < i ↔ j.1 < i) →
        (Pi.single j 1 - Pi.single k 1 : Fin n → ℝ) x = 0 := by
      intro x hx
      have h1 : x ≠ j := fun h => hx (by rw [h])
      have h2 : x ≠ k := fun h => hx (by rw [h]; exact hjk.symm)
      simp [Pi.single_apply, h1, h2]
    by_cases ha : (a.1 < i ↔ j.1 < i)
    · rw [hz b (by tauto), mul_zero]
    · rw [hz a ha, zero_mul]) r s hr hs
  rw [Matrix.mulVec_sub] at this
  simp only [Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col_apply] at this
  nlinarith [this]

lemma colnorm {n : ℕ} (Q : O n) (j : Fin n) : ∑ r, Q.1 r j ^ 2 = 1 := by
  have := congrFun (congrFun (tmul Q) j) j
  simpa [Matrix.mul_apply, sq] using this
lemma rownorm {n : ℕ} (Q : O n) (j : Fin n) : ∑ r, Q.1 j r ^ 2 = 1 := by
  have := congrFun (congrFun (mult Q) j) j
  simpa [Matrix.mul_apply, sq] using this

lemma dich {n i : ℕ} (Q : O n)
    (hQ : ∀ h, h ∈ blockOrthSubgroup n i → Q * h * Q⁻¹ ∈ blockOrthSubgroup n i) (p : Prop) :
    (∀ j : Fin n, (j.1 < i ↔ p) → ∀ r : Fin n, ¬ r.1 < i → Q.1 r j = 0) ∨
    (∀ j : Fin n, (j.1 < i ↔ p) → ∀ r : Fin n, r.1 < i → Q.1 r j = 0) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  apply h1
  intro j hj s hs
  by_contra hsj
  apply h2
  intro k hk r hr
  have hjr := (mul_eq_zero.mp (col_rel Q hQ j r s hr hs)).resolve_right hsj
  have := col_rel2 Q hQ j k (hj.trans hk.symm) r s hr hs
  rw [hjr, zero_mul, zero_add] at this
  exact (mul_eq_zero.mp this).resolve_right hsj

lemma cardlt {n i : ℕ} (hi : i ≤ n) : ∑ j : Fin n, (if j.1 < i then (1:ℝ) else 0) = i := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < i then (1:ℝ) else 0) n, ← Finset.sum_filter]
  have : (Finset.range n).filter (· < i) = Finset.range i := by
    ext x; simp; omega
  rw [this]; simp

lemma part2 (n i : ℕ) (h1 : 1 ≤ i) (h2 : i < n) (h3 : i ≠ n - i) :
    Subgroup.normalizer (blockOrthSubgroup n i) = blockOrthSubgroup n i := by
  apply le_antisymm
  · intro Q hQ'
    have hQ : ∀ h, h ∈ blockOrthSubgroup n i → Q * h * Q⁻¹ ∈ blockOrthSubgroup n i :=
      fun h hh => (Subgroup.mem_normalizer_iff.mp hQ' h).mp hh
    have row : ∀ r : Fin n, ¬ ∀ j, Q.1 r j = 0 := by
      intro r hr
      have := rownorm Q r
      simp [hr] at this
    rcases dich Q hQ True with ha | ha
    · rcases dich Q hQ False with hb | hb
      · exfalso
        apply row ⟨i, h2⟩
        intro j
        by_cases hj : j.1 < i
        · exact ha j (by simp [hj]) _ (by simp)
        · exact hb j (by simp [hj]) _ (by simp)
      · intro r j hrj
        by_cases hj : j.1 < i
        · exact ha j (by simp [hj]) _ (by tauto)
        · exact hb j (by simp [hj]) _ (by tauto)
    · rcases dich Q hQ False with hb | hb
      · exfalso
        have e : ∀ r j : Fin n, (if j.1 < i then (1:ℝ) else 0) * Q.1 r j ^ 2
            = (if r.1 < i then 0 else 1) * Q.1 r j ^ 2 := by
          intro r j
          by_cases hj : j.1 < i
          · by_cases hr : r.1 < i
            · simp [ha j (by simp [hj]) r hr]
            · simp [hj, hr]
          · by_cases hr : r.1 < i
            · simp [hj, hr]
            · simp [hb j (by simp [hj]) r hr]
        have s1 : ∑ j : Fin n, ∑ r : Fin n, (if j.1 < i then (1:ℝ) else 0) * Q.1 r j ^ 2 = i := by
          rw [← cardlt h2.le]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum, colnorm, mul_one]
        have s2 : ∑ r : Fin n, ∑ j : Fin n, (if r.1 < i then (0:ℝ) else 1) * Q.1 r j ^ 2
            = n - i := by
          have : ∀ r : Fin n, ∑ j : Fin n, (if r.1 < i then (0:ℝ) else 1) * Q.1 r j ^ 2
              = 1 - (if r.1 < i then (1:ℝ) else 0) := by
            intro r
            rw [← Finset.mul_sum, rownorm, mul_one]
            split_ifs <;> simp
          rw [Finset.sum_congr rfl fun r _ => this r, Finset.sum_sub_distrib, cardlt h2.le]
          simp
        rw [Finset.sum_comm] at s1
        rw [Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => e r j] at s1
        rw [s2] at s1
        have h5 : (n:ℝ) = ((i + i : ℕ) : ℝ) := by push_cast; linarith
        have h6 : n = i + i := by exact_mod_cast h5
        omega
      · exfalso
        apply row ⟨0, by omega⟩
        intro j
        by_cases hj : j.1 < i
        · exact ha j (by simp [hj]) _ (by simp; omega)
        · exact hb j (by simp [hj]) _ (by simp; omega)
  · exact Subgroup.le_normalizer

/-! Part 3 -/

lemma adj_mul {n : ℕ} (g h : O n) (X : SkewSymm n) :
    adjConjugate n (g * h) X = adjConjugate n g (adjConjugate n h X) := by
  apply Subtype.ext
  change (g.1 * h.1) * X.1 * (g.1 * h.1)ᵀ = g.1 * (h.1 * X.1 * h.1ᵀ) * g.1ᵀ
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

lemma adj_one {n : ℕ} (X : SkewSymm n) : adjConjugate n 1 X = X := by
  apply Subtype.ext
  change (1 : Matrix (Fin n) (Fin n) ℝ) * X.1 * (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ = X.1
  simp

lemma part3 (n i : ℕ) (Z : Type) (act : blockOrthSubgroup n i → Z → Z) :
      ∃ Φ : (Matrix.orthogonalGroup (Fin n) ℝ × Z) × SkewSymm n ≃
            (Matrix.orthogonalGroup (Fin n) ℝ × Z) × SkewSymm n,
        ∀ (h : blockOrthSubgroup n i) (g : Matrix.orthogonalGroup (Fin n) ℝ) (z : Z) (X : SkewSymm n),
          Φ ((g * h.1⁻¹, act h z), adjConjugate n h.1 X) =
            ((g * h.1⁻¹, act h z), (Φ ((g, z), X)).2) := by
  refine ⟨⟨fun p => (p.1, adjConjugate n p.1.1 p.2), fun p => (p.1, adjConjugate n p.1.1⁻¹ p.2),
    ?_, ?_⟩, ?_⟩
  · rintro ⟨⟨g, z⟩, X⟩
    simp only [← adj_mul, inv_mul_cancel, adj_one]
  · rintro ⟨⟨g, z⟩, X⟩
    simp only [← adj_mul, mul_inv_cancel, adj_one]
  · intro h g z X
    simp only [Equiv.coe_fn_mk, ← adj_mul, inv_mul_cancel_right]

/-! Part 4 -/

lemma sum_split {n i : ℕ} (hi : i ≤ n) (f : Fin n → ℝ) :
    ∑ l, f l = ∑ r : Fin i, f (Fin.castLE hi r) + ∑ r : Fin (n - i), f ⟨i + r.1, by omega⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Fin.sum_univ_add]
  have h1 : ∑ r : Fin (i + k - i), f ⟨i + r.1, by omega⟩ = ∑ r : Fin k, f (Fin.natAdd i r) :=
    Fintype.sum_equiv (finCongr (Nat.add_sub_cancel_left i k)) _ _ (fun r => rfl)
  rw [h1]
  rfl

lemma upper_mul {n i : ℕ} (hi : i ≤ n) (P Q : O n) (hQ : Q ∈ blockOrthSubgroup n i) :
    blockUpper n i hi (P * Q) = blockUpper n i hi P * blockUpper n i hi Q := by
  ext r c
  change (P.1 * Q.1) _ _ = _
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_split hi]
  refine add_eq_left.mpr (Finset.sum_eq_zero fun l _ => ?_)
  rw [hQ _ _ (by simp), mul_zero]

lemma lower_mul {n i : ℕ} (hi : i ≤ n) (P Q : O n) (hQ : Q ∈ blockOrthSubgroup n i) :
    blockLower n i hi (P * Q) = blockLower n i hi P * blockLower n i hi Q := by
  ext r c
  change (P.1 * Q.1) _ _ = _
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_split hi]
  refine add_eq_right.mpr (Finset.sum_eq_zero fun l _ => ?_)
  rw [hQ _ _ (by simp), mul_zero]

lemma upper_one {n i : ℕ} (hi : i ≤ n) : blockUpper n i hi 1 = 1 := by
  ext r c
  change (1 : Matrix (Fin n) (Fin n) ℝ) _ _ = _
  simp [Matrix.one_apply, Fin.ext_iff]

lemma lower_one {n i : ℕ} (hi : i ≤ n) : blockLower n i hi 1 = 1 := by
  ext r c
  change (1 : Matrix (Fin n) (Fin n) ℝ) _ _ = _
  simp [Matrix.one_apply, Fin.ext_iff]

lemma part4a (n m₁ m₂ i : ℕ) (hi : i ≤ n) : Equivalence (SummandRel n m₁ m₂ i hi) := by
  refine ⟨fun x => ⟨1, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp
  · rw [OneMemClass.coe_one, upper_one, Matrix.mul_one]
  · rw [OneMemClass.coe_one, lower_one, Matrix.mul_one]
  · rintro x y ⟨h, e1, e2, e3⟩
    refine ⟨h⁻¹, ?_, ?_, ?_⟩
    · rw [e1]; simp
    · rw [e2, Matrix.mul_assoc, ← upper_mul hi _ _ (h⁻¹).2, InvMemClass.coe_inv, mul_inv_cancel,
        upper_one, Matrix.mul_one]
    · rw [e3, Matrix.mul_assoc, ← lower_mul hi _ _ (h⁻¹).2, InvMemClass.coe_inv, mul_inv_cancel,
        lower_one, Matrix.mul_one]
  · rintro x y z ⟨h, e1, e2, e3⟩ ⟨k, f1, f2, f3⟩
    refine ⟨h * k, ?_, ?_, ?_⟩
    · rw [f1, e1, mul_assoc]; rfl
    · rw [f2, e2, Matrix.mul_assoc, ← upper_mul hi _ _ k.2]; rfl
    · rw [f3, e3, Matrix.mul_assoc, ← lower_mul hi _ _ k.2]; rfl

lemma part4b (n m₁ m₂ : ℕ) (h : m₁ + m₂ < n) :
        2 ≤ (Finset.Icc m₁ (n - m₂)).card ∧
        ∀ i ∈ Finset.Icc m₁ (n - m₂), ∃ hi : i ≤ n, Nonempty (SummandSpace n m₁ m₂ i hi) := by
  refine ⟨by rw [Nat.card_Icc]; omega, fun i hi => ?_⟩
  rw [Finset.mem_Icc] at hi
  obtain ⟨A⟩ := nonempty_surj (n := i) (m := m₁) hi.1
  obtain ⟨B⟩ := nonempty_surj (n := n - i) (m := m₂) (by omega)
  exact ⟨by omega, ⟨Quot.mk _ (1, A, B)⟩⟩

lemma choose_add (a b : ℕ) : (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.choose_succ_succ' (a + b) 1, Nat.choose_succ_succ' b 1, ih]
    simp only [Nat.choose_one_right]
    ring

lemma part4c (n m₁ m₂ i : ℕ) (h1 : m₁ ≤ i) (h2 : i + m₂ ≤ n) :
        summandDim n m₁ m₂ i = stiefelDim n (m₁ + m₂) + (i - m₁) * (n - i - m₂) := by
  unfold summandDim stiefelDim
  have e : n - (m₁ + m₂) = (i - m₁) + (n - i - m₂) := by omega
  have h3 : (n - (m₁ + m₂)).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega)
  rw [e, choose_add] at h3
  rw [e, choose_add]
  omega

/-! Part 5 -/

noncomputable def glue (n m₁ m₂ : ℕ) (p : FinSurjSplit n m₁ m₂) : Fin n → Fin (m₁ + m₂) :=
  fun x => if h : x ∈ p.2.1.1 then Fin.castAdd m₂ (p.2.2.1.1 ⟨x, h⟩)
    else Fin.natAdd m₁ (p.2.2.2.1 ⟨x, h⟩)

lemma glue_pos {n m₁ m₂ : ℕ} (p : FinSurjSplit n m₁ m₂) (x : Fin n) (h : x ∈ p.2.1.1) :
    glue n m₁ m₂ p x = Fin.castAdd m₂ (p.2.2.1.1 ⟨x, h⟩) := dif_pos h
lemma glue_neg {n m₁ m₂ : ℕ} (p : FinSurjSplit n m₁ m₂) (x : Fin n) (h : x ∉ p.2.1.1) :
    glue n m₁ m₂ p x = Fin.natAdd m₁ (p.2.2.2.1 ⟨x, h⟩) := dif_neg h

lemma glue_surj {n m₁ m₂ : ℕ} (p : FinSurjSplit n m₁ m₂) : Function.Surjective (glue n m₁ m₂ p) := by
  intro y
  refine Fin.addCases (fun a => ?_) (fun b => ?_) y
  · obtain ⟨x, hx⟩ := p.2.2.1.2 a
    exact ⟨x.1, by rw [glue_pos p x.1 x.2, ← hx]⟩
  · obtain ⟨x, hx⟩ := p.2.2.2.2 b
    exact ⟨x.1, by rw [glue_neg p x.1 x.2, ← hx]⟩

lemma glue_mem {n m₁ m₂ : ℕ} (p : FinSurjSplit n m₁ m₂) (x : Fin n) :
    x ∈ p.2.1.1 ↔ (glue n m₁ m₂ p x).1 < m₁ := by
  by_cases h : x ∈ p.2.1.1
  · rw [glue_pos p x h]; simp [h]
  · rw [glue_neg p x h]; simp [h]

lemma glue_inj {n m₁ m₂ : ℕ} : Function.Injective (glue n m₁ m₂) := by
  intro p q hpq
  have hS : p.2.1.1 = q.2.1.1 := by
    ext x
    rw [glue_mem, glue_mem, hpq]
  obtain ⟨⟨i, hi⟩, ⟨S, hc⟩, ⟨f1, hf1⟩, ⟨f2, hf2⟩⟩ := p
  obtain ⟨⟨j, hj⟩, ⟨T, hd⟩, ⟨g1, hg1⟩, ⟨g2, hg2⟩⟩ := q
  simp only at hS hc hd
  subst hS
  subst hc
  subst hd
  have e1 : f1 = g1 := by
    funext x
    have := congrFun hpq x.1
    rw [glue_pos _ x.1 x.2, glue_pos _ x.1 x.2] at this
    exact Fin.castAdd_injective _ _ this
  have e2 : f2 = g2 := by
    funext x
    have := congrFun hpq x.1
    rw [glue_neg _ x.1 x.2, glue_neg _ x.1 x.2] at this
    exact Fin.natAdd_injective _ _ this
  subst e1
  subst e2
  rfl

lemma glue_onto {n m₁ m₂ : ℕ} (f : Fin n → Fin (m₁ + m₂)) (hf : Function.Surjective f) :
    ∃ p, glue n m₁ m₂ p = f := by
  let S : Finset (Fin n) := Finset.univ.filter fun x => (f x).1 < m₁
  have hS : ∀ x, x ∈ S ↔ (f x).1 < m₁ := fun x => by simp [S]
  let f1 : S → Fin m₁ := fun x => ⟨(f x.1).1, (hS x.1).mp x.2⟩
  let f2 : { x : Fin n // x ∉ S } → Fin m₂ := fun x => ⟨(f x.1).1 - m₁, by
    have h1 := x.2
    rw [hS] at h1
    have h2 := (f x.1).2
    omega⟩
  have h1 : Function.Surjective f1 := by
    intro a
    obtain ⟨x, hx⟩ := hf (Fin.castAdd m₂ a)
    exact ⟨⟨x, (hS x).mpr (by rw [hx]; simp)⟩, Fin.ext (by simp [f1, hx])⟩
  have h2 : Function.Surjective f2 := by
    intro a
    obtain ⟨x, hx⟩ := hf (Fin.natAdd m₁ a)
    exact ⟨⟨x, fun h => by rw [hS, hx] at h; simp at h⟩, Fin.ext (by simp [f2, hx])⟩
  refine ⟨⟨⟨S.card, by have := Finset.card_le_univ S; simp at this; omega⟩, ⟨S, rfl⟩,
    ⟨f1, h1⟩, ⟨f2, h2⟩⟩, ?_⟩
  funext x
  by_cases h : x ∈ S
  · rw [glue_pos _ x h]
    exact Fin.ext rfl
  · rw [glue_neg _ x h]
    apply Fin.ext
    have h3 := h
    rw [hS] at h3
    change m₁ + ((f x).1 - m₁) = (f x).1
    omega

lemma part5 (n m₁ m₂ : ℕ) : Nonempty (FinSurj n (m₁ + m₂) ≃ FinSurjSplit n m₁ m₂) := by
  refine ⟨(Equiv.ofBijective (fun p => (⟨glue n m₁ m₂ p, glue_surj p⟩ : FinSurj n (m₁ + m₂)))
    ⟨fun p q h => glue_inj (congrArg Subtype.val h), fun f => ?_⟩).symm⟩
  obtain ⟨p, hp⟩ := glue_onto f.1 f.2
  exact ⟨p, Subtype.ext hp⟩

end P476516

theorem OMA.solution : type_of% @OMA.S_mo_476516.main := by
  exact ⟨P476516.part1, P476516.part2, P476516.part3,
    ⟨P476516.part4a, P476516.part4b, P476516.part4c⟩, P476516.part5⟩
