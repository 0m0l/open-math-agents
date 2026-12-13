import OMAStatements.S_mo_48366
import Mathlib

-- Problem: discrete Laplace equation with mixed boundary conditions (MathOverflow 48366)
-- Uniqueness: a homogeneous solution has interior maximum ≤ 0 (a positive maximum propagates
-- along its row down to the Dirichlet side i = 0, where the value is 0), and likewise minimum ≥ 0.
-- Existence: the interior values determine the extension; the residual map on interior values is
-- linear and injective by uniqueness, hence surjective on this finite-dimensional space.

namespace OMA.P48366

open OMA.S_mo_48366

/-- The interior nodes. -/
noncomputable def S (m n : ℕ) : Finset (ℤ × ℤ) := (Finset.Icc (1 : ℤ) m) ×ˢ (Finset.Icc (1 : ℤ) n)

theorem mem_S {m n : ℕ} {i j : ℤ} : (i, j) ∈ S m n ↔ 1 ≤ i ∧ i ≤ m ∧ 1 ≤ j ∧ j ≤ n := by
  simp [S, and_assoc]

/-- Homogeneous solutions are ≤ 0 at interior nodes. -/
theorem hom_le (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (w : ℤ → ℤ → ℝ)
    (hw : IsSol m n 0 0 0 0 w) : ∀ i j : ℤ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → w i j ≤ 0 := by
  obtain ⟨hD, hN, hL⟩ := hw
  have hne : (S m n).Nonempty := ⟨(1, 1), mem_S.2 ⟨le_rfl, by exact_mod_cast hm, le_rfl,
    by exact_mod_cast hn⟩⟩
  obtain ⟨⟨i0, j0⟩, h0, hmax⟩ := Finset.exists_max_image (S m n) (fun p => w p.1 p.2) hne
  set M := w i0 j0 with hMdef
  have hmax' : ∀ i j : ℤ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → w i j ≤ M := fun i j a b c d =>
    hmax (i, j) (mem_S.2 ⟨a, b, c, d⟩)
  intro i j hi1 hi2 hj1 hj2
  by_contra hpos
  push_neg at hpos
  have hM : 0 < M := lt_of_lt_of_le hpos (hmax' i j hi1 hi2 hj1 hj2)
  obtain ⟨hi01, hi02, hj01, hj02⟩ := mem_S.1 h0
  -- bounds on the four neighbours of an interior node
  have nb : ∀ i j : ℤ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n →
      w (i - 1) j ≤ M ∧ w (i + 1) j ≤ M ∧ w i (j - 1) ≤ M ∧ w i (j + 1) ≤ M := by
    intro i j a b c d
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases eq_or_lt_of_le a with h | h
      · rw [← h, sub_self, (hD j c d).1]; exact hM.le
      · exact hmax' _ _ (by omega) (by omega) c d
    · rcases eq_or_lt_of_le b with h | h
      · rw [h, (hD j c d).2]; exact hM.le
      · exact hmax' _ _ (by omega) (by omega) c d
    · rcases eq_or_lt_of_le c with h | h
      · rw [← h, sub_self]
        have := (hN i a b).1
        simp only [Pi.zero_apply, sub_eq_zero] at this
        rw [this]; exact hmax' _ _ a b le_rfl (by omega)
      · exact hmax' _ _ a b (by omega) (by omega)
    · rcases eq_or_lt_of_le d with h | h
      · rw [h]
        have := (hN i a b).2
        simp only [Pi.zero_apply, sub_eq_zero] at this
        rw [this]; exact hmax' _ _ a b (by omega) le_rfl
      · exact hmax' _ _ a b (by omega) (by omega)
  have prop : ∀ i : ℤ, 1 ≤ i → i ≤ m → w i j0 = M → w (i - 1) j0 = M := by
    intro i a b h
    have e := hL i j0 a b hj01 hj02
    obtain ⟨n1, n2, n3, n4⟩ := nb i j0 a b hj01 hj02
    linarith
  have chain : ∀ k : ℕ, (k : ℤ) < i0 → w (i0 - k) j0 = M := by
    intro k
    induction k with
    | zero => intro _; simp [hMdef]
    | succ k ih =>
      intro hk
      have h := prop (i0 - k) (by push_cast at hk; omega) (by omega) (ih (by push_cast at hk; omega))
      rw [show i0 - k - 1 = i0 - ((k + 1 : ℕ) : ℤ) by push_cast; ring] at h
      exact h
  have h1 := chain (i0 - 1).toNat (by omega)
  rw [show i0 - ((i0 - 1).toNat : ℤ) = 1 by omega] at h1
  have h2 := prop 1 le_rfl (by exact_mod_cast hm) h1
  rw [sub_self, (hD j0 hj01 hj02).1] at h2
  simp at h2
  linarith

theorem neg_sol (m n : ℕ) (w : ℤ → ℤ → ℝ) (hw : IsSol m n 0 0 0 0 w) :
    IsSol m n 0 0 0 0 (fun i j => -w i j) := by
  obtain ⟨hD, hN, hL⟩ := hw
  refine ⟨fun j a b => ?_, fun i a b => ?_, fun i j a b c d => ?_⟩
  · have := hD j a b; simp only [Pi.zero_apply] at *; constructor <;> linarith [this.1, this.2]
  · have := hN i a b; simp only [Pi.zero_apply] at *; constructor <;> linarith [this.1, this.2]
  · have := hL i j a b c d; linarith

theorem hom_zero (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (w : ℤ → ℤ → ℝ)
    (hw : IsSol m n 0 0 0 0 w) : ∀ i j : ℤ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ n → w i j = 0 := by
  intro i j a b c d
  have h1 := hom_le m n hm hn w hw i j a b c d
  have h2 : -w i j ≤ 0 := hom_le m n hm hn _ (neg_sol m n w hw) i j a b c d
  linarith

theorem sub_sol (m n : ℕ) (a b c d : ℤ → ℝ) (u v : ℤ → ℤ → ℝ) (hu : IsSol m n a b c d u)
    (hv : IsSol m n a b c d v) : IsSol m n 0 0 0 0 (fun i j => v i j - u i j) := by
  obtain ⟨hD, hN, hL⟩ := hu
  obtain ⟨hD', hN', hL'⟩ := hv
  refine ⟨fun j x y => ?_, fun i x y => ?_, fun i j x y z t => ?_⟩
  · have := hD j x y; have := hD' j x y; simp only [Pi.zero_apply]; constructor <;> linarith
  · have := hN i x y; have := hN' i x y; simp only [Pi.zero_apply]; constructor <;> linarith
  · have := hL i j x y z t; have := hL' i j x y z t; linarith

/-- The extension of interior values `w` by the boundary data. -/
noncomputable def ext (m n : ℕ) (a b c d : ℤ → ℝ) (w : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  if 1 ≤ i ∧ i ≤ m then
    (if 1 ≤ j ∧ j ≤ n then w (i, j) else if j = 0 then w (i, 1) + c i
      else if j = n + 1 then w (i, n) + d i else 0)
  else if i = 0 then a j else if i = m + 1 then b j else 0

theorem ext_in {m n : ℕ} {a b c d : ℤ → ℝ} {w : ℤ × ℤ → ℝ} {i j : ℤ} (hi : 1 ≤ i ∧ i ≤ m)
    (hj : 1 ≤ j ∧ j ≤ n) : ext m n a b c d w i j = w (i, j) := by
  rw [ext, if_pos hi, if_pos hj]

theorem ext_j0 {m n : ℕ} {a b c d : ℤ → ℝ} {w : ℤ × ℤ → ℝ} {i : ℤ} (hi : 1 ≤ i ∧ i ≤ m) :
    ext m n a b c d w i 0 = w (i, 1) + c i := by
  rw [ext, if_pos hi, if_neg (by omega), if_pos rfl]

theorem ext_jn {m n : ℕ} {a b c d : ℤ → ℝ} {w : ℤ × ℤ → ℝ} {i : ℤ} (hi : 1 ≤ i ∧ i ≤ m) :
    ext m n a b c d w i (n + 1) = w (i, n) + d i := by
  rw [ext, if_pos hi, if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem ext_i0 {m n : ℕ} {a b c d : ℤ → ℝ} {w : ℤ × ℤ → ℝ} {j : ℤ} :
    ext m n a b c d w 0 j = a j := by
  rw [ext, if_neg (by omega), if_pos rfl]

theorem ext_im {m n : ℕ} {a b c d : ℤ → ℝ} {w : ℤ × ℤ → ℝ} {j : ℤ} :
    ext m n a b c d w (m + 1) j = b j := by
  rw [ext, if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem ext_sol_bdry (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (a b c d : ℤ → ℝ) (w : ℤ × ℤ → ℝ) :
    (∀ j : ℤ, 1 ≤ j → j ≤ n → ext m n a b c d w 0 j = a j ∧
        ext m n a b c d w (m + 1) j = b j) ∧
      (∀ i : ℤ, 1 ≤ i → i ≤ m → ext m n a b c d w i 0 - ext m n a b c d w i 1 = c i ∧
        ext m n a b c d w i (n + 1) - ext m n a b c d w i n = d i) := by
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  refine ⟨fun j x y => ⟨ext_i0, ext_im⟩, fun i x y => ⟨?_, ?_⟩⟩
  · rw [ext_j0 ⟨x, y⟩, ext_in ⟨x, y⟩ ⟨le_rfl, hn'⟩]
    ring
  · rw [ext_jn ⟨x, y⟩, ext_in ⟨x, y⟩ ⟨hn', le_rfl⟩]
    ring

/-- The residual of the Laplace equation at an interior node. -/
noncomputable def res (u : ℤ → ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  u (p.1 - 1) p.2 + u (p.1 + 1) p.2 + u p.1 (p.2 - 1) + u p.1 (p.2 + 1) - 4 * u p.1 p.2

theorem ext_add (m n : ℕ) (a b c d : ℤ → ℝ) (w : ℤ × ℤ → ℝ) (i j : ℤ) :
    ext m n a b c d w i j = ext m n a b c d 0 i j + ext m n 0 0 0 0 w i j := by
  unfold ext
  split_ifs <;> simp <;> ring

theorem ext_lin_add (m n : ℕ) (w w' : ℤ × ℤ → ℝ) (i j : ℤ) :
    ext m n 0 0 0 0 (w + w') i j = ext m n 0 0 0 0 w i j + ext m n 0 0 0 0 w' i j := by
  unfold ext
  split_ifs <;> simp <;> ring

theorem ext_lin_smul (m n : ℕ) (r : ℝ) (w : ℤ × ℤ → ℝ) (i j : ℤ) :
    ext m n 0 0 0 0 (r • w) i j = r * ext m n 0 0 0 0 w i j := by
  unfold ext
  split_ifs <;> simp

/-- Interior values extended by zero. -/
noncomputable def lift {m n : ℕ} (w : S m n → ℝ) (q : ℤ × ℤ) : ℝ :=
  if h : q ∈ S m n then w ⟨q, h⟩ else 0

theorem lift_add {m n : ℕ} (w w' : S m n → ℝ) : lift (w + w') = lift w + lift w' := by
  funext q; unfold lift; by_cases h : q ∈ S m n <;> simp [h]

theorem lift_smul {m n : ℕ} (r : ℝ) (w : S m n → ℝ) : lift (r • w) = r • lift w := by
  funext q; unfold lift; by_cases h : q ∈ S m n <;> simp [h]

/-- The residual map on interior values. -/
noncomputable def L (m n : ℕ) : (S m n → ℝ) →ₗ[ℝ] (S m n → ℝ) where
  toFun w p := res (ext m n 0 0 0 0 (lift w)) p.1
  map_add' w w' := by
    funext p
    simp only [lift_add, res, ext_lin_add, Pi.add_apply]
    ring
  map_smul' r w := by
    funext p
    simp only [lift_smul, res, ext_lin_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

end OMA.P48366

open OMA.S_mo_48366 OMA.P48366 in
theorem OMA.solution : type_of% @OMA.S_mo_48366.main := by
  intro m n hm hn a b c d
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  -- injectivity of L
  have hinj : Function.Injective (L m n) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    set w' : ℤ × ℤ → ℝ := lift w
    have hsol : IsSol m n 0 0 0 0 (ext m n 0 0 0 0 w') := by
      obtain ⟨hD, hN⟩ := ext_sol_bdry m n hm hn 0 0 0 0 w'
      refine ⟨hD, hN, fun i j x y z t => ?_⟩
      have := congrFun hw ⟨(i, j), mem_S.2 ⟨x, y, z, t⟩⟩
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, res, Pi.zero_apply] at this
      linarith
    funext p
    obtain ⟨⟨i, j⟩, hp⟩ := p
    obtain ⟨x, y, z, t⟩ := mem_S.1 hp
    have h := hom_zero m n hm hn _ hsol i j x y z t
    rw [ext_in ⟨x, y⟩ ⟨z, t⟩] at h
    simpa [w', lift, hp] using h
  have hsurj : Function.Surjective (L m n) := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨w, hw⟩ := hsurj (fun p => -res (ext m n a b c d 0) p.1)
  set w' : ℤ × ℤ → ℝ := lift w
  have hsol : IsSol m n a b c d (ext m n a b c d w') := by
    obtain ⟨hD, hN⟩ := ext_sol_bdry m n hm hn a b c d w'
    refine ⟨hD, hN, fun i j x y z t => ?_⟩
    have := congrFun hw ⟨(i, j), mem_S.2 ⟨x, y, z, t⟩⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, res] at this
    simp only [ext_add m n a b c d w']
    linarith
  refine ⟨_, hsol, fun v hv i j hi0 hi1 hj0 hj1 hij => ?_⟩
  have hdiff := sub_sol m n a b c d _ v hsol hv
  have hz := hom_zero m n hm hn _ hdiff
  rcases hij with ⟨x, y⟩ | ⟨z, t⟩
  · -- interior column range
    by_cases hj : 1 ≤ j ∧ j ≤ n
    · have := hz i j x y hj.1 hj.2; linarith
    · have hj' : j = 0 ∨ j = n + 1 := by omega
      rcases hj' with rfl | rfl
      · have e1 := (hv.2.1 i x y).1
        have e2 := (hsol.2.1 i x y).1
        have := hz i 1 x y le_rfl hn'
        linarith
      · have e1 := (hv.2.1 i x y).2
        have e2 := (hsol.2.1 i x y).2
        have := hz i n x y hn' le_rfl
        linarith
  · by_cases hi : 1 ≤ i ∧ i ≤ m
    · have := hz i j hi.1 hi.2 z t; linarith
    · have hi' : i = 0 ∨ i = m + 1 := by omega
      rcases hi' with rfl | rfl
      · rw [(hv.1 j z t).1, (hsol.1 j z t).1]
      · rw [(hv.1 j z t).2, (hsol.1 j z t).2]
