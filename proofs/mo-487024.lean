import OMAStatements.S_mo_487024
import Mathlib

-- Problem: mo-487024
-- Upstream: https://mathoverflow.net/questions/487024
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_487024.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K G R E P _ _ _ _ _ A B i p z l m pa ps pg aa asmul sur ker za zs zg zi pz ne
    let q : E →ₗ[K] P := ⟨⟨p, pa⟩, ps⟩
    let Z : E →ₗ[K] E := ⟨⟨z, za⟩, zs⟩
    let T : E →ₗ[K] E := (m - l)⁻¹ • (Z - l • LinearMap.id)
    have formula (e : E) : T e = (m - l)⁻¹ • (z e - l • e) := rfl
    have equiv (g : G) (e : E) : T (A g e) = A g (T e) := by
      let F : E →ₗ[K] E := ⟨⟨A g, aa g⟩, asmul g⟩
      rw [formula, formula, zg]
      change _ = F _
      rw [map_smul, map_sub, map_smul]
      rfl
    have kill (y : R) : T (i y) = 0 := by
      rw [formula, zi, sub_self, smul_zero]
    have proj (e : E) : q (T e) = q e := by
      rw [formula, map_smul, map_sub, map_smul, show q (z e) = m • q e from pz e,
        ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm ne))]
    have fiber {u v : E} (h : q u = q v) : T u = T v := by
      obtain ⟨y, hy⟩ := ker (u - v) (by change q _ = 0; rw [map_sub, h, sub_self])
      apply sub_eq_zero.mp
      rw [← map_sub, ← hy, kill]
    refine ⟨⟨map_add T, fun c e => map_smul T c e, equiv, kill, proj, ?_,
      fun e => fiber (proj e)⟩, ?_⟩
    · intro e
      obtain ⟨y, hy⟩ := ker (z e - m • e) (by
        change q _ = 0
        rw [map_sub, map_smul, show q (z e) = m • q e from pz e, sub_self])
      rw [← hy, zi, sub_self]
    · choose f hf using sur
      have lift (x : P) : q (f x) = x := hf x
      refine ⟨fun x => T (f x), fun x => (proj _).trans (lift x), ?_, ?_, ?_⟩
      · intro x y
        rw [← map_add]
        apply fiber
        rw [lift, map_add, lift, lift]
      · intro c x
        rw [← map_smul]
        apply fiber
        rw [lift, map_smul, lift]
      · intro g x
        rw [← equiv]
        apply fiber
        rw [lift]
        exact ((pg g (f x)).trans (congrArg (B g) (hf x))).symm
  · intro K _ a b c d
    constructor
    · rintro ⟨hs, hp⟩
      have h : (a - c) * (a - d) = 0 := by
        linear_combination a * hs - hp
      rcases mul_eq_zero.mp h with h | h
      · left
        exact ⟨sub_eq_zero.mp h, by linear_combination hs - h⟩
      · right
        exact ⟨sub_eq_zero.mp h, by linear_combination hs - h⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · exact ⟨add_comm .., mul_comm ..⟩
  · intro K _ l
    refine ⟨fun x => by simp [OMA.S_mo_487024.jordanAction], fun _ => rfl, ?_⟩
    rintro ⟨s, hs, hz⟩
    have h : l * (s 1).1 + (s 1).2 = l * (s 1).1 := congrArg Prod.fst (hz 1)
    rw [hs] at h
    exact one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))
