import OMAStatements.S_mo_421866
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.GroupWithZero.Action.Units

open OMA.S_mo_421866

namespace OMA.P_mo_421866

variable {p : Nat} {A : Type} [AddCommGroup A]

private theorem tate_zero {x : TateModule p A} (h : ∀ n, x.seq n = 0) :
    x = tateZero p A := by
  cases x
  simp only [tateZero]
  congr
  funext n
  exact h n

private theorem shift (x : TateModule p A) (n r : Nat) :
    (p ^ r) • x.seq (n + r) = x.seq n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_smul]
    change (p ^ r) • (p • x.seq (n + r + 1)) = x.seq n
    rw [x.compat (n + r), ih]

private theorem rat_zero (x : TateModule p A) (k : Nat) :
    ratTateEquiv (x, k) (tateZero p A, 0) ↔ x = tateZero p A := by
  constructor
  · intro h
    apply tate_zero
    intro n
    simpa [tateZero] using h n
  · rintro rfl n
    simp [tateZero]

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [DistribMulAction G V] [SMulCommClass G k V]

private theorem char_zero {W : Submodule k V} {χ : G → kˣ}
    (ha : ActsByCharacter W χ) (hn : ∃ g, χ g ≠ 1)
    {v : V} (hw : v ∈ W) (hf : v ∈ GaloisFixed k G V) : v = 0 := by
  obtain ⟨g, hg⟩ := hn
  have hc : (χ g : k) - 1 ≠ 0 := fun h => hg (Units.ext (sub_eq_zero.mp h))
  have hz : ((χ g : k) - 1) • v = 0 := by
    rw [sub_smul, one_smul, ← ha g v hw, hf g, sub_self]
  have h := congrArg (fun w : V => ((χ g : k) - 1)⁻¹ • w) hz
  simpa only [← mul_smul, inv_mul_cancel₀ hc, one_smul, smul_zero] using h

private theorem split_zero {W₁ W₂ : Submodule k V} {χ₁ χ₂ : G → kˣ}
    (hs : W₁ ⊔ W₂ = ⊤) (hi : W₁ ⊓ W₂ = ⊥)
    (ha : ActsByCharacter W₁ χ₁) (hb : ActsByCharacter W₂ χ₂)
    (hn : ∃ g, χ₁ g ≠ 1) (hm : ∃ g, χ₂ g ≠ 1) :
    GaloisFixed k G V = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  have hv' : v ∈ W₁ ⊔ W₂ := by rw [hs]; exact Submodule.mem_top
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv'
  have fx : x ∈ GaloisFixed k G V := by
    intro g
    have e : g • x - x = y - g • y := by
      rw [sub_eq_sub_iff_add_eq_add, ← smul_add, hv g, add_comm x y]
    have h : g • x - x ∈ W₁ ⊓ W₂ := by
      constructor
      · rw [ha g x hx]
        exact W₁.sub_mem (W₁.smul_mem _ hx) hx
      · rw [e, hb g y hy]
        exact W₂.sub_mem hy (W₂.smul_mem _ hy)
    rw [hi, Submodule.mem_bot] at h
    exact sub_eq_zero.mp h
  have fy : y ∈ GaloisFixed k G V := by
    intro g
    have h : g • (x + y) = x + y := hv g
    rw [smul_add, fx g] at h
    exact add_left_cancel h
  rw [Submodule.mem_bot, char_zero ha hn hx fx, char_zero hb hm hy fy, add_zero]

end OMA.P_mo_421866

open OMA.P_mo_421866

theorem OMA.solution : type_of% @OMA.S_mo_421866.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p A _ x h
    apply tate_zero
    intro n
    rw [← x.compat n]
    exact congrArg (fun y => y.seq (n + 1)) h
  · intro G _ p A _ _ h
    obtain ⟨m, hm⟩ := h
    have vanish (x : TateModule p A) (hf : ∀ g : G, ∀ n, g • x.seq n = x.seq n) :
        x = tateZero p A := by
      apply tate_zero
      intro n
      rw [← shift x n m]
      exact hm _ (fun g => hf g (n + m)) ⟨n + m, x.torsion (n + m)⟩
    constructor
    · intro x hx
      exact vanish x (fun g n => congrArg (fun y => y.seq n) (hx g))
    · rintro ⟨x, k⟩ hv
      apply (rat_zero x k).mpr
      apply vanish
      intro g n
      have h : (p ^ k) • (tateGSmul g x).seq (n + k) = (p ^ k) • x.seq (n + k) :=
        hv g (n + k)
      rw [shift, shift] at h
      exact h
  · intro G _ p A _ _ h
    obtain ⟨x, hx, hf⟩ := h
    refine ⟨(x, 0), ?_, fun hz => hx ((rat_zero x 0).mp hz)⟩
    intro g n
    simp only [hf g]
  · intro k G V _ _ _ _ _ _
    refine ⟨?_, ?_, ?_⟩
    · intro g w hw
      rw [hw g]
      exact hw
    · intro W χ ha hn
      apply eq_bot_iff.mpr
      rintro v ⟨hw, hf⟩
      rw [Submodule.mem_bot]
      exact char_zero ha hn hw hf
    · intro W₁ W₂ χ₁ χ₂ hs hi ha hb hn hm
      exact split_zero hs hi ha hb hn hm
  · let U := (⊤ : Submodule Rat Rat).prod (⊥ : Submodule Rat Rat)
    let W := (⊥ : Submodule Rat Rat).prod (⊤ : Submodule Rat Rat)
    have stable (S : Submodule Rat (Rat × Rat)) : IsGaloisStable (G := Ratˣ) S :=
      fun g _ hw => S.smul_mem (g : Rat) hw
    refine ⟨Ratˣ, inferInstance, Rat × Rat, inferInstance, inferInstance, inferInstance,
      inferInstance, U, W, stable U, stable W, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [U, Submodule.prod_eq_bot_iff]
    · simp [U, Submodule.prod_eq_top_iff]
    · simp [W, Submodule.prod_eq_bot_iff]
    · simp [W, Submodule.prod_eq_top_iff]
    · simp [U, W, Submodule.prod_sup_prod, Submodule.prod_top]
    · simp [U, W, Submodule.prod_inf_prod, Submodule.prod_bot]
    · apply eq_bot_iff.mpr
      intro v hv
      have ha : ActsByCharacter (⊤ : Submodule Rat (Rat × Rat)) (fun g : Ratˣ => g) :=
        fun _ _ _ => rfl
      have hn : ∃ g : Ratˣ, g ≠ 1 := by
        refine ⟨-1, fun h => ?_⟩
        have h' : (-1 : Rat) = 1 := congrArg Units.val h
        norm_num at h'
      rw [Submodule.mem_bot]
      exact char_zero ha hn Submodule.mem_top hv
