import OMAStatements.S_mo_499644
import Mathlib

namespace OMA.R_mo_499644_R1

open OMA.S_mo_499644 (WedgeIndex indices act orbit)

-- Credit: @bigdegenenergy.
/-- In degree one, the orbits are zero and its complement. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    orbit (0 : WedgeIndex n 1 → ℝ) = {0} ∧
      ∀ x : WedgeIndex n 1 → ℝ, x ≠ 0 → orbit x = ({0} : Set (WedgeIndex n 1 → ℝ))ᶜ

/-- The remaining exterior degrees, starting at degree two. -/
def H2 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k ≤ n →
    ((Set.range (orbit (n := n) (k := k))).Finite ↔
      ∃ x : WedgeIndex n k → ℝ, IsOpen (orbit x))

theorem singleton_index {n : ℕ} (I : WedgeIndex n 1) :
    I.val = {indices I 0} := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp I.property
  have hm : indices I 0 ∈ I.val := (I.val.orderIsoOfFin I.property 0).property
  rw [hi] at hm
  rw [hi, Finset.mem_singleton.mp hm]

theorem degree_one : H1 := by
  intro n hn
  classical
  let e : WedgeIndex n 1 ≃ Fin n :=
    { toFun := fun I => indices I 0
      invFun := fun i => ⟨{i}, Finset.card_singleton i⟩
      left_inv := fun I => Subtype.ext (singleton_index I).symm
      right_inv := fun i => by
        have hm : indices (⟨{i}, Finset.card_singleton i⟩ : WedgeIndex n 1) 0 ∈
            ({i} : Finset (Fin n)) := (({i} : Finset (Fin n)).orderIsoOfFin
                (Finset.card_singleton i) 0).property
        exact Finset.mem_singleton.mp hm }
  have hact (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (x : WedgeIndex n 1 → ℝ) :
      (fun i => act g x (e.symm i)) =
        (Matrix.GeneralLinearGroup.toLin g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
          (fun i => x (e.symm i)) := by
    funext i
    rw [Matrix.GeneralLinearGroup.coe_toLin]
    simp only [act, Matrix.det_fin_one, Matrix.submatrix_apply]
    change (∑ J, (g : Matrix (Fin n) (Fin n) ℝ) (e (e.symm i)) (e J) * x J) =
      ∑ j, (g : Matrix (Fin n) (Fin n) ℝ) i j * x (e.symm j)
    rw [e.apply_symm_apply]
    exact Fintype.sum_equiv e _ _ (fun J => by rw [e.symm_apply_apply])
  have hzero (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
      act g (0 : WedgeIndex n 1 → ℝ) = 0 := by
    ext I
    simp [act]
  constructor
  · ext y
    change (∃ g, y = act g (0 : WedgeIndex n 1 → ℝ)) ↔ y ∈ ({0} : Set (WedgeIndex n 1 → ℝ))
    simp only [hzero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨1, h⟩⟩
  · intro x hx
    have hne (z : WedgeIndex n 1 → ℝ) (hz : z ≠ 0) : (fun i => z (e.symm i)) ≠ 0 := by
      intro h
      apply hz
      funext I
      simpa using congrFun h (e I)
    ext y
    change (∃ g, y = act g x) ↔ y ∈ ({0} : Set (WedgeIndex n 1 → ℝ))ᶜ
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, rfl⟩ h
      apply hne x hx
      apply (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.injective
      change (Matrix.GeneralLinearGroup.toLin g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
          (fun i => x (e.symm i)) =
        (Matrix.GeneralLinearGroup.toLin g : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) 0
      rw [← hact g x, h]
      exact (LinearMap.map_zero _).symm
    · intro hy
      obtain ⟨A, hA⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq
        (R := ℝ) (hne x hx) (hne y hy)
      let u := LinearMap.GeneralLinearGroup.ofLinearEquiv A.toLinearEquiv
      let g := Matrix.GeneralLinearGroup.toLin.symm u
      refine ⟨g, ?_⟩
      have h := (hact g x).symm
      rw [show Matrix.GeneralLinearGroup.toLin g = u from
        Matrix.GeneralLinearGroup.toLin.apply_symm_apply u] at h
      have he : (fun i => y (e.symm i)) = (fun i => act g x (e.symm i)) := hA.symm.trans h
      funext I
      simpa using congrFun he (e I)

theorem main : H1 → H2 → type_of% @OMA.S_mo_499644.main := by
  intro h₁ h₂ n k hk hkn
  by_cases h : k = 1
  · subst k
    obtain ⟨hz, ho⟩ := h₁ n hkn
    have hf : (Set.range (orbit (n := n) (k := 1))).Finite := by
      refine (Set.finite_singleton ({0}ᶜ : Set (WedgeIndex n 1 → ℝ))).insert {0} |>.subset ?_
      rintro s ⟨x, rfl⟩
      by_cases hx : x = 0
      · subst x
        simp [hz]
      · simp [ho x hx]
    have hopen : ∃ x : WedgeIndex n 1 → ℝ, IsOpen (orbit x) := by
      let i : Fin n := ⟨0, by omega⟩
      let x : WedgeIndex n 1 → ℝ := fun _ => 1
      have hx : x ≠ 0 := by
        intro he
        have hcoord := congrFun he (⟨{i}, Finset.card_singleton i⟩ : WedgeIndex n 1)
        simpa [x] using hcoord
      exact ⟨x, ho x hx ▸ isClosed_singleton.isOpen_compl⟩
    exact ⟨fun _ => hopen, fun _ => hf⟩
  · exact h₂ n k (by omega) hkn

end OMA.R_mo_499644_R1
