import OMAStatements.S_mo_61707
import Mathlib

open OMA.S_mo_61707

namespace OMA.P_mo_61707

lemma part1 {n : Nat} (F : CompleteToricFan n) : NumEquivDiv F = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  induction x using Submodule.Quotient.induction_on with
  | H m =>
  rw [Submodule.Quotient.mk_eq_zero]
  have hw : ∀ τ, m.1 (F.wallLeft τ) = m.1 (F.wallRight τ) := fun τ =>
    sub_eq_zero.1 <| F.wall_span τ _
      (fun ρ hρ => (sub_dotProduct _ _ _).trans <| sub_eq_zero.2 <|
        m.2 _ _ ρ (F.wall_subset τ ρ hρ).1 (F.wall_subset τ ρ hρ).2)
      (by simpa [picCurvePair, interPair, Pi.single_apply] using! LinearMap.congr_fun hx (Pi.single τ 1))
  have key : ∀ a c, WallReach F.wallLeft F.wallRight a c → m.1 a = m.1 c := by
    intro a c h
    induction h with
    | refl => rfl
    | step τ h _ ih => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [← ih, hw]
  exact ⟨_, fun σ => key _ ⟨0, F.maxCones_nonempty⟩ (F.wall_connected σ _)⟩

lemma bij1 {n : Nat} (F : CompleteToricFan n) : Function.Bijective (picToN1Upper F) :=
  ⟨LinearMap.ker_eq_bot.1 <| (Submodule.ker_mkQ _).trans (part1 F), Submodule.mkQ_surjective _⟩

lemma bij2 {n : Nat} (F : CompleteToricFan n) : Function.Bijective (n1LowerToPicDual F) := by
  refine ⟨LinearMap.ker_eq_bot.1 <| Submodule.ker_liftQ_eq_bot _ _ _ le_rfl, fun φ => ?_⟩
  obtain ⟨c, h⟩ := (LinearMap.flip_surjective_iff₁.2 <| LinearMap.ker_eq_bot.1 (part1 F)) φ
  exact ⟨Submodule.Quotient.mk c, h⟩

abbrev fan : CompleteToricFan 2 where
  numRays := 1
  rayGen _ := ![1, 0]
  numMaxCones := 3
  maxCones_nonempty := by decide
  coneHasRay _ _ := true
  numWalls := 3 * 3
  wallLeft τ := (finProdFinEquiv.symm τ).1
  wallRight τ := (finProdFinEquiv.symm τ).2
  wallHasRay _ _ := true
  wallStep _ := ![0, 1]
  wall_subset _ _ _ := ⟨rfl, rfl⟩
  wall_span τ m h1 h2 := by
    have h3 := h1 0 rfl
    simp [dotQ] at h3 h2
    funext i
    fin_cases i <;> assumption
  wall_connected a b := .step (finProdFinEquiv (a, b)) (by simp) (.refl _)

def Φ : CartierData fan →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.pi (fun i : Fin 2 => LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 => ℚ) 1 ∘ₗ 
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => Fin 2 → ℚ) i.succ -
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 => Fin 2 → ℚ) (0 : Fin 3))) ∘ₗ
    (CartierData fan).subtype

noncomputable def picEquiv : PicQ fan ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  (Submodule.quotEquivOfEq (PrincipalData fan) (LinearMap.ker Φ) (by
    ext m
    constructor
    · rintro ⟨m₀, h⟩
      funext i
      show m.1 i.succ 1 - m.1 (0 : Fin 3) 1 = 0
      rw [h, h, sub_self]
    · intro h
      refine ⟨m.1 (0 : Fin 3), fun σ => ?_⟩
      funext j
      fin_cases j
      · simpa [dotQ, fan] using m.2 σ (0 : Fin 3) (0 : Fin 1) rfl rfl
      · refine Fin.cases rfl (fun i => ?_) σ
        exact sub_eq_zero.1 (congr_fun h i))).trans <| Φ.quotKerEquivOfSurjective fun v =>
    ⟨⟨fun σ => ![0, Fin.cons (α := fun _ => ℚ) 0 v σ], fun _ _ _ _ _ => by simp [dotQ, fan]⟩, by
      funext i
      simp [Φ]⟩

end OMA.P_mo_61707

open OMA.P_mo_61707 in
theorem OMA.solution : type_of% @OMA.S_mo_61707.main := by
  refine ⟨fun F => ⟨part1 F, bij1 F⟩, bij2, fun F R hR => ?_, ?_⟩
  · refine ⟨fun hb => le_antisymm hR fun x hx => ?_, ?_⟩
    · refine (Submodule.Quotient.mk_eq_zero R).1 (hb.1 ?_)
      simpa [curveQuotToN1Lower] using! hx
    · rintro rfl
      rw [curveQuotToN1Lower, Submodule.mapQ_id]
      exact Function.bijective_id
  refine ⟨fan, ⟨picEquiv⟩, ⟨(LinearEquiv.ofBijective (picToN1Upper fan) (bij1 fan)).symm.trans
    picEquiv⟩, ⟨?_⟩⟩
  exact ((LinearEquiv.ofBijective (n1LowerToPicDual fan) (bij2 fan)).trans
    picEquiv.symm.dualMap).trans (Pi.basisFun ℚ (Fin 2)).toDualEquiv.symm
