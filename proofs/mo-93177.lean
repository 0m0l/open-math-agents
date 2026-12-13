import OMAStatements.S_mo_93177
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

open OMA.S_mo_93177

theorem OMA.solution : type_of% @OMA.S_mo_93177.main := by
  classical
  intro W M _ _ _ p σ τ F V L hσ hH
  rcases hσ with ⟨σa, σm, τa, τm, στ, τσ, σp⟩
  rcases hH with ⟨⟨Fa, Fs, Va, Vs, FV, VF, reg⟩, ⟨L0, La, Ls⟩, gen, inter⟩
  have σ0 : σ 0 = 0 := (AddMonoidHom.mk' σ σa).map_zero
  have p_inj : Function.Injective (fun x : M => p • x) := by
    intro x y h
    apply sub_eq_zero.mp
    apply reg
    change p • x = p • y at h
    rw [smul_sub, h, sub_self]
  have Fi : Function.Injective F := by
    intro x y h
    apply p_inj
    simpa only [VF] using congrArg V h
  have Vi : Function.Injective V := by
    intro x y h
    apply p_inj
    simpa only [FV] using congrArg F h
  have linF : ∀ φ : M → W, IsWLinear W φ → IsWLinear W (dualF σ V φ) := by
    intro φ ⟨ha, hs⟩
    constructor
    · intro x y
      simp only [dualF, Va, ha, σa]
    · intro a x
      simp only [dualF, Vs, hs, smul_eq_mul, σm, στ]
  have linV : ∀ φ : M → W, IsWLinear W φ → IsWLinear W (dualV τ F φ) := by
    intro φ ⟨ha, hs⟩
    constructor
    · intro x y
      simp only [dualV, Fa, ha, τa]
    · intro a x
      simp only [dualV, Fs, hs, smul_eq_mul, τm, τσ]
  have comp : ∀ φ : M → W, IsWLinear W φ → ∀ x : M,
      dualF σ V (dualV τ F φ) x = p * φ x ∧
      dualV τ F (dualF σ V φ) x = p * φ x := by
    intro φ h x
    simp only [dualF, dualV, στ, τσ, FV, VF, h.2, smul_eq_mul, and_self]
  refine ⟨⟨?_, ?_⟩, ⟨Fi, Vi, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro φ h
    exact ⟨linF φ h, linV φ h, fun a x => σm a (φ (V x)),
      fun a x => τm a (φ (F x)), fun x => (comp φ h x).1, fun x => (comp φ h x).2⟩
  · intro φ ψ x
    exact ⟨σa (φ (V x)) (ψ (V x)), τa (φ (F x)) (ψ (F x))⟩
  · intro l m hl h
    have e : l = F m := Vi (h.trans (VF m).symm)
    obtain ⟨l', hl', e'⟩ := inter l m hl e
    refine ⟨l', hl', ?_⟩
    have τp : τ p = p := by simpa only [σp] using τσ p
    rw [e', Vs, τp]
  · intro φ h
    exact ⟨dualV τ F φ, linV φ h.1, fun x => (comp φ h.1 x).1.symm⟩
  · intro ψ φ hψ hφ e
    have van : ∀ l : M, L l → φ (V l) = 0 := by
      intro l hl
      have h : σ (φ (V l)) = σ 0 := (e l).symm.trans ((hψ.2 l hl).trans σ0.symm)
      simpa only [τσ] using congrArg τ h
    choose l y hl hx using gen
    let η : M → W := fun x => σ (φ (y x))
    have char : ∀ (x u v : M), L u → x = u + F v → η x = σ (φ v) := by
      intro x u v hu he
      have hsub : F (y x - v) = u - l x := by
        rw [show F (y x - v) = F (y x) - F v from
          (AddMonoidHom.mk' F Fa).map_sub _ _]
        calc
          F (y x) - F v = ((l x + F (y x)) - (u + F v)) + (u - l x) := by abel
          _ = u - l x := by rw [← hx x, ← he, sub_self, zero_add]
      have hL : L (u - l x) := by
        rw [sub_eq_add_neg, ← neg_one_smul W (l x)]
        exact La _ _ hu (Ls _ _ (hl x))
      obtain ⟨w, hw, ew⟩ := inter _ _ hL hsub.symm
      have ev : y x - v = V w := Fi (hsub.trans (ew.trans (FV w).symm))
      have ev' : φ (y x) - φ v = 0 :=
        ((AddMonoidHom.mk' φ hφ.1).map_sub _ _).symm.trans
          ((congrArg φ ev).trans (van w hw))
      exact congrArg σ (sub_eq_zero.mp ev')
    refine ⟨η, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro x z
      have h : x + z = (l x + l z) + F (y x + y z) := by
        calc
          _ = (l x + F (y x)) + (l z + F (y z)) := congrArg₂ (· + ·) (hx x) (hx z)
          _ = _ := by rw [Fa]; abel
      rw [char _ _ _ (La _ _ (hl x) (hl z)) h, hφ.1, σa]
    · intro a x
      have h : a • x = a • l x + F (τ a • y x) := by
        calc
          _ = a • (l x + F (y x)) := congrArg (a • ·) (hx x)
          _ = _ := by rw [smul_add, Fs, στ]
      rw [char _ _ _ (Ls _ _ (hl x)) h, hφ.2, smul_eq_mul, σm, στ]
      rfl
    · intro u hu
      have F0 : F 0 = 0 := (AddMonoidHom.mk' F Fa).map_zero
      have φ0 : φ 0 = 0 := (AddMonoidHom.mk' φ hφ.1).map_zero
      rw [char u u 0 hu (by rw [F0, add_zero]), φ0, σ0]
    · intro x
      have h : V x = V (l x) + p • y x :=
        (congrArg V (hx x)).trans (by rw [Va, VF])
      rw [e x, dualF, h, hφ.1, van _ (hl x), zero_add, hφ.2, smul_eq_mul, σm, σp]
  · intro π hπ ran fix χ hχ
    choose r hr er using ran
    have ra : ∀ x y : M, r (x + y) = r x + r y := by
      intro x y
      apply Vi
      rw [← er, Va, ← er, ← er, hπ.1]
    have rs : ∀ a : W, ∀ x : M, r (a • x) = σ a • r x := by
      intro a x
      apply Vi
      rw [← er, Vs, τσ, ← er, hπ.2]
    let φ : M → W := fun x => τ (χ (r x))
    have hφ : IsWLinear W φ := by
      constructor
      · intro x y
        simp only [φ, ra, hχ.1, τa]
      · intro a x
        simp only [φ, rs, hχ.2, smul_eq_mul, τm, τσ]
    refine ⟨fun x => χ x - dualF σ V φ x, φ, ⟨⟨?_, ?_⟩, ?_⟩, hφ, ?_⟩
    · intro x y
      dsimp only
      rw [hχ.1, (linF φ hφ).1]
      abel
    · intro a x
      dsimp only
      rw [hχ.2, (linF φ hφ).2, smul_sub]
    · intro l hl
      have h : r (V l) = l := Vi ((er (V l)).symm.trans (fix l hl))
      simp only [dualF, φ, στ, h, sub_self]
    · intro x
      rw [sub_add_cancel]
  · intro M₂ _ _ F₂ V₂ L₂ f hf
    rcases hf with ⟨⟨fa, fs⟩, fF, fV, fL⟩
    have lin : ∀ φ : M₂ → W, IsWLinear W φ → IsWLinear W (dualMap f φ) := by
      intro φ h
      exact ⟨fun x y => (congrArg φ (fa x y)).trans (h.1 _ _),
        fun a x => (congrArg φ (fs a x)).trans (h.2 _ _)⟩
    refine ⟨?_, fun φ h => ⟨lin φ h.1, fun l hl => h.2 _ (fL _ hl)⟩⟩
    intro φ h
    exact ⟨lin φ h, fun x => by simp only [dualMap, dualF, fV],
      fun x => by simp only [dualMap, dualV, fF]⟩
  · intro x φ
    simp only [evalMap, dualF, dualV, στ, τσ, and_self]
  · exact fun l hl φ h => h.2 l hl
