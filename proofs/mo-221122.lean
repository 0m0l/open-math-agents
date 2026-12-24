import OMAStatements.S_mo_221122

-- Problem: Regular functions on nilpotent orbits and their covers
-- Credit: @vavo

open OMA.S_mo_221122

namespace OrbitWeights

variable {I : Type} (w : I → ℤ)

abbrev Slot (n : ℕ) :=
  {p : I × Fin (n+1) // w p.1 = (n : ℤ) - 2 * (p.2.val : ℤ)}

/-- Restricting to matching weights loses no entries, since all other entries vanish. -/
theorem dimension [Fintype I] (n : ℕ) :
    Module.finrank ℂ (torusHom w n) = Fintype.card (Slot w n) := by
  classical
  let R : torusHom w n →ₗ[ℂ] (Slot w n → ℂ) :=
    { toFun := fun M p => M.val p.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have vanish (M : torusHom w n) (i : I) (j : Fin (n+1))
      (h : w i ≠ (n : ℤ) - 2 * (j.val : ℤ)) : M.val (i,j) = 0 := by
    by_contra hne
    have e := mul_right_cancel₀ hne (M.property 2 (by norm_num) i j)
    apply h
    have d := congrArg (fun z : ℂ => ‖z‖) e
    simp only [norm_zpow] at d
    exact (zpow_right_strictMono₀ (show (1 : ℝ) < ‖(2 : ℂ)‖ by norm_num)).injective d
  have bij : Function.Bijective R := by
    constructor
    · intro M N h
      apply Subtype.ext
      funext ⟨i,j⟩
      by_cases he : w i = (n : ℤ) - 2 * (j.val : ℤ)
      · exact congrFun h (⟨(i,j), he⟩ : Slot w n)
      · rw [vanish M i j he, vanish N i j he]
    · intro f
      let M : I × Fin (n+1) → ℂ := fun p =>
        if h : w p.1 = (n : ℤ) - 2 * (p.2.val : ℤ) then f ⟨p,h⟩ else 0
      have hm : M ∈ torusHom w n := by
        intro t _ i j
        by_cases h : w i = (n : ℤ) - 2 * (j.val : ℤ)
        · rw [h]
        · simp [M,h]
      refine ⟨⟨M,hm⟩, ?_⟩
      funext p
      change M p.val = f p
      simp [M,p.property]
  exact (LinearEquiv.ofBijective R bij).finrank_eq.trans (Module.finrank_pi ℂ)

def Fits (n : ℕ) (z : ℤ) : Prop :=
  -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ) ∧ ((n : ℤ) - z) % 2 = 0

theorem slot_iff {n : ℕ} {z : ℤ} :
    (∃ j : Fin (n+1), z = (n : ℤ) - 2 * (j.val : ℤ)) ↔ Fits n z := by
  unfold Fits
  constructor
  · rintro ⟨j, hj⟩
    omega
  · intro h
    refine ⟨⟨((n : ℤ) - z).toNat / 2, by omega⟩, ?_⟩
    change z = (n : ℤ) - 2 * ((((n : ℤ) - z).toNat / 2 : ℕ) : ℤ)
    omega

variable [Fintype I]

theorem one (n : ℕ) :
    Module.finrank ℂ (torusHom w n) = 1 ↔ ∃! i, Fits n (w i) := by
  rw [dimension, Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨⟨⟨i,j⟩, he⟩, uniq⟩
    refine ⟨i, slot_iff.mp ⟨j,he⟩, ?_⟩
    intro k hk
    obtain ⟨l,hl⟩ := slot_iff.mpr hk
    exact congrArg (fun p : Slot w n => p.val.1) (uniq ⟨(k,l),hl⟩)
  · rintro ⟨i, hi, uniq⟩
    obtain ⟨j,hj⟩ := slot_iff.mpr hi
    refine ⟨⟨(i,j),hj⟩, ?_⟩
    rintro ⟨⟨k,l⟩,hl⟩
    change w k = (n : ℤ) - 2 * (l.val : ℤ) at hl
    have e := uniq k (slot_iff.mp ⟨l,hl⟩)
    subst k
    have : l=j := by apply Fin.ext; omega
    subst l
    rfl

theorem zero (n : ℕ) :
    Module.finrank ℂ (torusHom w n) = 0 ↔ ∀ i, ¬ Fits n (w i) := by
  rw [dimension, Fintype.card_eq_zero_iff]
  constructor
  · intro h i hi
    obtain ⟨j,hj⟩ := slot_iff.mpr hi
    exact h.false ⟨(i,j),hj⟩
  · intro h
    constructor
    rintro ⟨⟨i,j⟩,he⟩
    exact h i (slot_iff.mp ⟨j,he⟩)
end OrbitWeights

open OrbitWeights

theorem OMA.solution : type_of% @OMA.S_mo_221122.main := by
  intro I inst w cover
  have f0 (z : ℤ) : Fits 0 z ↔ z = 0 := by unfold Fits; omega
  have f1 (z : ℤ) : Fits 1 z ↔ z = -1 ∨ z = 1 := by unfold Fits; omega
  constructor
  · intro h
    have hzero : ∃! i, w i = 0 := by
      have aux := (one w 0).mp (by rw [h, if_pos (Or.inl rfl)])
      simpa only [f0] using aux
    have small (i : I) : -1 ≤ w i ∧ w i ≤ 1 := by
      let n := (w i).natAbs
      have hi : Fits n (w i) := by unfold Fits n; omega
      by_cases par : n % 2 = 0
      · obtain ⟨j,hj,_⟩ := hzero
        have u := (one w n).mp (by rw [h, if_pos (Or.inl par)])
        have fit : Fits n (w j) := by unfold Fits; omega
        have e := u.unique hi fit
        rw [e,hj]
        omega
      · by_cases c : cover = true
        · have u := (one w n).mp (by rw [h, if_pos (Or.inr c)])
          obtain ⟨j,hj,_⟩ := (one w 1).mp (by rw [h, if_pos (Or.inr c)])
          have hs := (f1 _).mp hj
          have fit : Fits n (w j) := by unfold Fits; omega
          have e := u.unique hi fit
          rw [e]
          omega
        · have none := (zero w n).mp (by rw [h, if_neg (not_or.mpr ⟨par,c⟩)])
          exact (none i hi).elim
    refine ⟨small,hzero,?_⟩
    split
    · next c =>
        have hi := (one w 1).mp (by rw [h, if_pos (Or.inr c)])
        simpa only [f1] using hi
    · next c =>
        intro i
        have none := (zero w 1).mp (by rw [h, if_neg (not_or.mpr ⟨by decide,c⟩)])
        have hi := none i
        rw [f1] at hi
        have := small i
        omega
  · rintro ⟨small, hzero, hcover⟩ n
    by_cases par : n % 2 = 0
    · rw [if_pos (Or.inl par), one]
      have e (i : I) : Fits n (w i) ↔ w i = 0 := by
        have := small i
        unfold Fits
        omega
      simpa only [e] using hzero
    · by_cases c : cover = true
      · rw [if_pos (Or.inr c), one]
        rw [if_pos c] at hcover
        have e (i : I) : Fits n (w i) ↔ w i = -1 ∨ w i = 1 := by
          have := small i
          unfold Fits
          omega
        simpa only [e] using hcover
      · rw [if_neg (not_or.mpr ⟨par,c⟩), zero]
        rw [if_neg c] at hcover
        intro i
        rw [hcover i]
        unfold Fits
        omega
