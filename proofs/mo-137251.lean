import OMAStatements.S_mo_137251
import Mathlib
-- Credit: @pankajarm

namespace OMA.X158w8A

open OMA.S_mo_137251

theorem idx (M : SmoothProjMorphism) : HasExactIndex M.fStar M.fiberCompCount := by
  have hmul := M.act_mul
  refine ⟨M.liftComp, ?_, ?_⟩
  · intro h
    refine ⟨M.monodromy h M.baseComp, ?_⟩
    have : M.monodromy (M.pi1B.mul (M.pi1B.inv (M.liftComp (M.monodromy h M.baseComp))) h)
        M.baseComp = M.baseComp := by
      rw [hmul]
      have h3 := hmul (M.pi1B.inv (M.liftComp (M.monodromy h M.baseComp)))
        (M.liftComp (M.monodromy h M.baseComp)) M.baseComp
      rw [M.pi1B.inv_mul, M.act_one, M.h_liftComp] at h3
      exact h3.symm
    obtain ⟨g, hg⟩ := (M.exact_at_pi1B _).2 this
    refine ⟨g, ?_⟩
    rw [hg, ← M.pi1B.mul_assoc, M.pi1B.mul_inv, M.pi1B.one_mul]
  · intro j k hjk
    have h1 := (M.exact_at_pi1B _).1 (by obtain ⟨g, hg⟩ := hjk; exact ⟨g, hg.symm⟩)
    rw [hmul, M.h_liftComp] at h1
    have h2 := congrArg (M.monodromy (M.liftComp j)) h1
    rw [← hmul, M.pi1B.mul_inv, M.act_one, M.h_liftComp] at h2
    exact h2.symm

theorem surj (M : SmoothProjMorphism) : IsSurjective M.fStar ↔ M.fiberCompCount = 1 := by
  constructor
  · intro hs
    have hall : ∀ c, c = M.baseComp := by
      intro c
      have := (M.exact_at_pi1B (M.liftComp c)).1 (hs _)
      rw [M.h_liftComp] at this
      exact this
    have hpos := M.h_comp_pos
    by_contra hne
    have h0 := hall ⟨0, hpos⟩
    have h1 := hall ⟨1, by omega⟩
    have := h0.trans h1.symm
    simp [Fin.ext_iff] at this
  · intro h1 γ
    apply (M.exact_at_pi1B γ).2
    apply Fin.ext
    have a := (M.monodromy γ M.baseComp).isLt
    have b := M.baseComp.isLt
    omega

theorem inv_map {G H : Grp} (φ : GrpHom G H) (a : G.Carrier) :
    φ.toFun (G.inv a) = H.inv (φ.toFun a) := by
  have h : H.mul (φ.toFun (G.inv a)) (φ.toFun a) = H.one := by
    rw [← φ.map_mul, G.inv_mul, φ.map_one]
  calc φ.toFun (G.inv a) = H.mul (φ.toFun (G.inv a)) (H.mul (φ.toFun a) (H.inv (φ.toFun a))) := by
        rw [H.mul_inv, H.mul_one]
    _ = H.inv (φ.toFun a) := by rw [← H.mul_assoc, h, H.one_mul]

theorem sect (M : SmoothProjMorphism) (sStar : GrpHom M.pi1B M.pi1X)
    (hs : ∀ γ : M.pi1B.Carrier, M.fStar.toFun (sStar.toFun γ) = γ) :
    IsSurjective M.fStar ∧ M.fiberCompCount = 1 ∧
      ∀ x : M.pi1X.Carrier, ∃ y : M.pi1F.Carrier,
        M.pi1X.mul (M.iStar.toFun y) (sStar.toFun (M.fStar.toFun x)) = x := by
  have hsurj : IsSurjective M.fStar := fun γ => ⟨_, hs γ⟩
  refine ⟨hsurj, (surj M).1 hsurj, ?_⟩
  intro x
  set z := sStar.toFun (M.fStar.toFun x)
  have hk : M.fStar.toFun (M.pi1X.mul x (M.pi1X.inv z)) = M.pi1B.one := by
    rw [M.fStar.map_mul, inv_map, hs, M.pi1B.mul_inv]
  obtain ⟨y, hy⟩ := (M.exact_at_pi1X _).1 hk
  refine ⟨y, ?_⟩
  rw [hy, M.pi1X.mul_assoc, M.pi1X.inv_mul, M.pi1X.mul_one]

theorem cast_surj (g : SmoothProjMorphism) (hg : g.fiberCompCount = 1) (G : Grp)
    (heq : g.pi1B = G) : IsSurjective (heq ▸ g.fStar) := by
  subst heq
  exact (surj g).2 hg

theorem comp_surj {G H K : Grp} (φ : GrpHom G H) (ψ : GrpHom H K) (hφ : IsSurjective φ) :
    (∀ γ : K.Carrier, (∃ x, (grpHomComp ψ φ).toFun x = γ) ↔ (∃ b, ψ.toFun b = γ)) ∧
    (∀ d, HasExactIndex ψ d → HasExactIndex (grpHomComp ψ φ) d) := by
  refine ⟨fun γ => ⟨fun ⟨x, hx⟩ => ⟨φ.toFun x, hx⟩, fun ⟨b, hb⟩ => ?_⟩, ?_⟩
  · obtain ⟨x, hx⟩ := hφ b
    exact ⟨x, by simp only [grpHomComp]; rw [hx, hb]⟩
  · rintro d ⟨reps, h1, h2⟩
    refine ⟨reps, fun h => ?_, fun j k ⟨g, hg⟩ => h2 j k ⟨φ.toFun g, hg⟩⟩
    obtain ⟨j, b, hb⟩ := h1 h
    obtain ⟨x, hx⟩ := hφ b
    exact ⟨j, x, by simp only [grpHomComp]; rw [hx, hb]⟩

def trivG : Grp where
  Carrier := Unit
  one := ()
  mul _ _ := ()
  inv _ := ()
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul _ := rfl
  mul_inv _ := rfl

abbrev finG (m : ℕ) : Grp where
  Carrier := Fin (m + 2)
  one := 0
  mul a b := a + b
  inv a := -a
  mul_assoc a b c := add_assoc a b c
  one_mul a := zero_add a
  mul_one a := add_zero a
  inv_mul a := neg_add_cancel a
  mul_inv a := add_neg_cancel a

def exM (n m : ℕ) : SmoothProjMorphism where
  relDim := n
  pi1F := trivG
  pi1X := trivG
  pi1B := finG m
  iStar := ⟨fun _ => (), rfl, fun _ _ => rfl⟩
  fStar := ⟨fun _ => (0 : Fin (m + 2)), rfl, fun _ _ => (add_zero (0 : Fin (m + 2))).symm⟩
  fiberCompCount := m + 2
  h_comp_pos := by omega
  baseComp := 0
  monodromy γ c := (γ : Fin (m + 2)) + c
  act_one c := zero_add c
  act_mul a b c := add_assoc a b c
  liftComp c := c
  h_liftComp c := add_zero c
  exact_at_pi1X _ := ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
  exact_at_pi1B γ := by
    show (∃ _ : Unit, (0 : Fin (m + 2)) = γ) ↔ γ + 0 = 0
    rw [add_zero]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(), h.symm⟩⟩

end OMA.X158w8A

open OMA.S_mo_137251 OMA.X158w8A in
theorem OMA.solution : type_of% @OMA.S_mo_137251.main := by
  refine ⟨idx, surj, sect, ?_, ?_⟩
  · intro g h heq hg
    exact ⟨(comp_surj _ h.fStar (cast_surj g hg _ heq)).1,
      (comp_surj _ h.fStar (cast_surj g hg _ heq)).2 _ (idx h)⟩
  · intro n d hd
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
    refine ⟨exM n m, rfl, rfl, ?_, idx _⟩
    intro hs
    have := (surj (exM n m)).1 hs
    simp [exM] at this
