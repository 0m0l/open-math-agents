import OMAStatements.S_mo_384989
open OMA.S_mo_384989

namespace Hermitian384989

variable {K : Type} [Field K]
variable {m : Type} [Fintype m] [DecidableEq m]

def adj (s : K ≃+* K) (H : Matrix m m K) : Matrix m m K :=
  (H.map s).transpose

lemma adj_mul (s : K ≃+* K) (A B : Matrix m m K) :
    adj s (A * B) = adj s B * adj s A := by
  simp [adj, Matrix.map_mul, Matrix.transpose_mul]

lemma adj_adj (s : K ≃+* K) (hs : Function.Involutive s) (A : Matrix m m K) :
    adj s (adj s A) = A := by
  ext i j
  exact hs (A i j)

lemma herm_congr (s : K ≃+* K) (hs : Function.Involutive s)
    (A T : Matrix m m K) (hA : adj s A = A) :
    adj s (T * A * adj s T) = T * A * adj s T := by
  simp [adj_mul, adj_adj s hs, hA, mul_assoc]

def shear (i : m) (v : m → K) : Matrix m m K :=
  1 + Matrix.of (fun j k => if k = i then v j else 0)

lemma shear_left (i : m) (v : m → K) (A : Matrix m m K) (j k : m) :
    (shear i v * A) j k = A j k + v j * A i k := by
  rw [shear, add_mul, one_mul]
  simp [Matrix.mul_apply, ite_mul]

lemma shear_right (s : K ≃+* K) (i : m) (v : m → K)
    (A : Matrix m m K) (j k : m) :
    (A * adj s (shear i v)) j k = A j k + A j i * s (v k) := by
  have he : adj s (shear i v) = 1 + Matrix.of (fun j k => if j = i then s (v k) else 0) := by
    ext a b
    change s (shear i v b a) = _
    by_cases hab : a = b
    · subst b
      by_cases hai : a = i <;> simp [shear, hai]
    · have hba : b ≠ a := Ne.symm hab
      by_cases hai : a = i
      · subst a
        simp [shear, hab, hba]
      · simp [shear, hab, hba, hai]
  rw [he, mul_add, mul_one]
  simp [Matrix.mul_apply, mul_ite]

lemma shear_congr (s : K ≃+* K) (i : m) (v : m → K)
    (A : Matrix m m K) (j k : m) :
    (shear i v * A * adj s (shear i v)) j k =
      A j k + v j * A i k + (A j i + v j * A i i) * s (v k) := by
  rw [shear_right, shear_left, shear_left]

lemma shear_unit (i : m) (v : m → K) (hv : v i = 0) : IsUnit (shear i v) := by
  have aux (w : m → K) (hw : w i = 0) : shear i w * shear i (-w) = 1 := by
    ext j k
    rw [shear_left]
    by_cases h : k = i
    · subst k
      simp [shear, hw]
    · have h' : i ≠ k := Ne.symm h
      simp [shear, Matrix.one_apply, h, h']
  exact ⟨⟨shear i v, shear i (-v), aux v hv, by
    simpa using aux (-v) (by simp [hv])⟩, rfl⟩

lemma herm_entry (s : K ≃+* K) {A : Matrix m m K} (hA : adj s A = A) (i j : m) :
    s (A j i) = A i j :=
  congrFun (congrFun hA i) j

def cleared (S : Finset m) (A : Matrix m m K) : Prop :=
  ∀ j ∉ S, ∀ k, j ≠ k → A j k = 0

lemma shear_cleared (s : K ≃+* K) (S : Finset m) {A : Matrix m m K}
    (hc : cleared S A) {i : m} (hi : i ∈ S)
    (v : m → K) (hv : ∀ j ∉ S, v j = 0) :
    cleared S (shear i v * A * adj s (shear i v)) := by
  intro j hj k hjk
  have hji : j ≠ i := fun e => hj (e ▸ hi)
  simp [shear_congr, hc j hj k hjk, hv j hj, hc j hj i hji]

lemma adj_one (s : K ≃+* K) : adj s (1 : Matrix m m K) = 1 := by
  ext i j
  change s ((1 : Matrix m m K) j i) = (1 : Matrix m m K) i j
  have hij : (j = i) = (i = j) := propext eq_comm
  simp [Matrix.one_apply, apply_ite, hij]

lemma find_pivot (s : K ≃+* K) (h2 : (2 : K) ≠ 0)
    (S : Finset m) (A : Matrix m m K) (hA : adj s A = A) (hc : cleared S A)
    (hoff : ∃ i j, i ≠ j ∧ A i j ≠ 0) :
    ∃ T : Matrix m m K, IsUnit T ∧ cleared S (T * A * adj s T) ∧
      ∃ i ∈ S, (T * A * adj s T) i i ≠ 0 := by
  by_cases hp : ∃ i ∈ S, A i i ≠ 0
  · exact ⟨1, isUnit_one, by simpa [adj_one] using hc,
      by simpa [adj_one] using hp⟩
  · push_neg at hp
    obtain ⟨i, j, hij, ha⟩ := hoff
    have hb : A j i ≠ 0 := by
      rw [← herm_entry s hA j i]
      exact fun he => ha (s.injective (he.trans (map_zero s).symm))
    have hi : i ∈ S := by
      by_contra hn
      exact ha (hc i hn j hij)
    have hj : j ∈ S := by
      by_contra hn
      exact hb (hc j hn i hij.symm)
    let v : m → K := fun k => if k = i then A i j else 0
    refine ⟨shear j v, shear_unit j v (by simp [v, hij.symm]), ?_, i, hi, ?_⟩
    · apply shear_cleared s S hc hj
      intro k hk
      have hki : k ≠ i := fun e => hk (e ▸ hi)
      simp [v, hki]
    · rw [shear_congr]
      simp only [v, if_pos rfl, hp i hi, hp j hj, zero_add, mul_zero, add_zero,
        herm_entry s hA j i]
      rw [← two_mul]
      exact mul_ne_zero h2 (mul_ne_zero ha hb)

lemma remove_pivot (s : K ≃+* K) (hs : Function.Involutive s) (S : Finset m)
    (A : Matrix m m K) (hA : adj s A = A) (hc : cleared S A)
    (i : m) (hi : i ∈ S) (hp : A i i ≠ 0) :
    ∃ T : Matrix m m K, IsUnit T ∧ cleared (S.erase i) (T * A * adj s T) := by
  let v : m → K := fun j => if j = i then 0 else -(A j i) / A i i
  have hv : v i = 0 := by simp [v]
  let T := shear i v
  let B := T * A * adj s T
  have hB : adj s B = B := herm_congr s hs A T hA
  have hbc : cleared S B := by
    apply shear_cleared s S hc hi
    intro j hj
    have hji : j ≠ i := fun e => hj (e ▸ hi)
    simp [v, hji, hc j hj i hji]
  have hz (j : m) (hji : j ≠ i) : B j i = 0 := by
    change (shear i v * A * adj s (shear i v)) j i = 0
    rw [shear_congr]
    simp [hv, v, hji, hp]
  refine ⟨T, shear_unit i v hv, ?_⟩
  intro j hj k hjk
  by_cases hji : j = i
  · subst j
    change B i k = 0
    rw [← herm_entry s hB i k, hz k hjk.symm, map_zero]
  · exact hbc j (fun h => hj (Finset.mem_erase.mpr ⟨hji, h⟩)) k hjk

lemma diagonalize (s : K ≃+* K) (hs : Function.Involutive s) (h2 : (2 : K) ≠ 0)
    (S : Finset m) (A : Matrix m m K) (hA : adj s A = A) (hc : cleared S A) :
    ∃ T : Matrix m m K, IsUnit T ∧
      ∀ i j, i ≠ j → (T * A * adj s T) i j = 0 := by
  revert A
  refine Finset.strongInductionOn S ?_
  clear S
  intro S IH A hA hc
  by_cases hoff : ∃ i j, i ≠ j ∧ A i j ≠ 0
  · obtain ⟨T, hT, hcT, i, hi, hp⟩ := find_pivot s h2 S A hA hc hoff
    let B := T * A * adj s T
    have hB : adj s B = B := herm_congr s hs A T hA
    obtain ⟨U, hU, hcU⟩ := remove_pivot s hs S B hB hcT i hi hp
    let C := U * B * adj s U
    have hC : adj s C = C := herm_congr s hs B U hB
    obtain ⟨V, hV, hd⟩ := IH (S.erase i) (Finset.erase_ssubset hi) C hC hcU
    refine ⟨V * (U * T), hV.mul (hU.mul hT), ?_⟩
    intro j k hjk
    simpa only [C, B, adj_mul, mul_assoc] using hd j k hjk
  · refine ⟨1, isUnit_one, ?_⟩
    intro i j hij
    simpa [adj_one] using (show A i j = 0 from
      by
      by_contra hn
      exact hoff ⟨i, j, hij, hn⟩)

section Extension

variable {F : Type} [Field F] [Algebra F K]

lemma quadratic_involutive [FiniteDimensional F K]
    (hd : Module.finrank F K = 2) (s : K ≃ₐ[F] K) (hne : s ≠ AlgEquiv.refl) :
    Function.Involutive s := by
  classical
  have hn : s.trans s ≠ s := by
    intro h
    apply hne
    ext x
    exact s.injective (congrArg (fun e : K ≃ₐ[F] K => e x) h)
  have he : s.trans s = AlgEquiv.refl := by
    by_contra h
    let S : Finset (K ≃ₐ[F] K) := {s.trans s, s, AlgEquiv.refl}
    have hc : S.card = 3 := by
      change ({s.trans s, s, AlgEquiv.refl} : Finset (K ≃ₐ[F] K)).card = 3
      rw [Finset.card_insert_of_notMem (by simp [hn, h]),
        Finset.card_insert_of_notMem (by simp [hne])]
      rfl
    have hh := Finset.card_le_univ S
    have hb := AlgEquiv.card_le (F := F) (K := K)
    omega
  intro x
  exact congrArg (fun e : K ≃ₐ[F] K => e x) he

lemma quadratic_fixed [FiniteDimensional F K]
    (hd : Module.finrank F K = 2) (s : K ≃ₐ[F] K) (hne : s ≠ AlgEquiv.refl)
    (x : K) (hx : s x = x) : ∃ a : F, algebraMap F K a = x := by
  let D : K →ₗ[F] K := s.toLinearEquiv.toLinearMap - LinearMap.id
  have hD : D ≠ 0 := by
    intro he
    apply hne
    ext y
    have hy := LinearMap.congr_fun he y
    change s y - y = 0 at hy
    exact sub_eq_zero.mp hy
  have hk : Module.finrank F D.ker < 2 := by
    rw [← hd]
    exact Submodule.finrank_lt (fun he => hD (LinearMap.ker_eq_top.mp he))
  let L := Algebra.linearMap F K
  have hL : Module.finrank F L.range = 1 := by
    rw [LinearMap.finrank_range_of_inj (f := L) (algebraMap F K).injective, Module.finrank_self]
  have hle : L.range ≤ D.ker := by
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.mem_ker]
    change s (algebraMap F K a) - algebraMap F K a = 0
    rw [s.commutes, sub_self]
  have he : L.range = D.ker := Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hh : x ∈ D.ker := by
    rw [LinearMap.mem_ker]
    change s x - x = 0
    rw [hx, sub_self]
  rwa [← he] at hh

end Extension

end Hermitian384989

theorem OMA.solution : type_of% @OMA.S_mo_384989.main := by
  classical
  intro F K _ _ _ _ hd s hne H hH
  letI : FiniteDimensional F K := FiniteDimensional.of_finrank_pos (by omega)
  let t := s.toRingEquiv
  have ht : Function.Involutive t := Hermitian384989.quadratic_involutive hd s hne
  have h2 : (2 : K) ≠ 0 := by
    intro h
    exact (two_ne_zero : (2 : F) ≠ 0) ((algebraMap F K).injective (by simpa only [map_ofNat, map_zero] using h))
  obtain ⟨G, hG, hz⟩ := Hermitian384989.diagonalize t ht h2 Finset.univ H hH (by simp [Hermitian384989.cleared])
  let B := G * H * Hermitian384989.adj t G
  have hB : Hermitian384989.adj t B = B := Hermitian384989.herm_congr t ht H G hH
  have hf (i : Fin 3) : ∃ a : F, algebraMap F K a = B i i :=
    Hermitian384989.quadratic_fixed hd s hne _ (Hermitian384989.herm_entry t hB i i)
  choose μ hμ using hf
  refine ⟨G, hG, μ, ?_⟩
  change B = _
  ext i j
  by_cases hij : i = j
  · subst j
    simpa using (hμ i).symm
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact hz i j hij
