import OMAStatements.S_mo_68785
import Mathlib

open OMA.S_mo_68785

theorem OMA.solution : type_of% @OMA.S_mo_68785.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h1 h1D N hN hstep hD hzero n hn hnN
    have hdown : ∀ k : ℕ, k ≤ N - 1 → h1 (N - k) = 0 := by
      intro k
      induction k with
      | zero => intro _; simpa using hzero
      | succ k ih =>
        intro hk
        have hpos : 1 ≤ N - (k + 1) := by omega
        have hst := hstep (N - (k + 1)) hpos
        rw [show N - (k + 1) + 1 = N - k by omega, ih (by omega), hD _ hpos] at hst
        omega
    have := hdown (N - n) (by omega)
    rwa [show N - (N - n) = n by omega] at this
  · intro K H0L H0D H1LD _ _ _ _ _ _ _ _ r δ hex y
    change y ∈ LinearMap.range r
    rw [hex]
    exact Subsingleton.elim (δ y) 0
  · intro I R _ g s t htrans hst
    let u : I → Rˣ := fun i =>
      { val := s i
        inv := t i
        val_inv := hst i
        inv_val := by rw [mul_comm]; exact hst i }
    refine ⟨u, fun i j => ?_⟩
    apply Units.ext
    have h := htrans i j
    change (g i j : R) = s i * t j
    rw [h, mul_assoc, hst j, mul_one]
  · refine ⟨?_, by simp [p1p1Restr], by decide, ?_⟩
    · intro hinj
      have := hinj (show p1p1Restr (1, -1) = p1p1Restr (0, 0) by simp [p1p1Restr])
      norm_num at this
    · refine ⟨{
        toFun := fun x => x.1.1
        invFun := fun k => ⟨(k, -k), by change k + -k = 0; ring⟩
        left_inv := fun ⟨⟨a, b⟩, hab⟩ => by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · change a + b = 0 at hab; change -a = b; omega
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }⟩
  · decide
