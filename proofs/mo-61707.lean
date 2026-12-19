import OMAStatements.S_mo_61707
import Mathlib

open OMA.S_mo_61707

namespace OMA.P_mo_61707

lemma dotQ_sub {n : Nat} (u v w : Fin n → ℚ) : dotQ (u - v) w = dotQ u w - dotQ v w := by
  unfold dotQ
  simp [sub_mul, Finset.sum_sub_distrib]

lemma reach_eq {n : Nat} (F : CompleteToricFan n) (m : Fin F.numMaxCones → Fin n → ℚ)
    (hw : ∀ τ, m (F.wallLeft τ) = m (F.wallRight τ)) {a c : Fin F.numMaxCones}
    (h : WallReach F.wallLeft F.wallRight a c) : m a = m c := by
  induction h with
  | refl a => rfl
  | step τ h _ ih =>
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← ih, ← h1, ← h2, hw τ]
    · rw [← ih, ← h1, ← h2, hw τ]

lemma part1 {n : Nat} (F : CompleteToricFan n) : NumEquivDiv F = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H m =>
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  have hx' : interPair F m = 0 := hx
  have hw : ∀ τ, m.1 (F.wallLeft τ) = m.1 (F.wallRight τ) := by
    intro τ
    have h1 := LinearMap.congr_fun hx' (Pi.single τ 1)
    have h2 : dotQ (m.1 (F.wallLeft τ) - m.1 (F.wallRight τ)) (F.wallStep τ) = 0 := by
      have : interPair F m (Pi.single τ 1) =
          dotQ (m.1 (F.wallLeft τ) - m.1 (F.wallRight τ)) (F.wallStep τ) := by
        change ∑ τ' : Fin F.numWalls, (Pi.single τ (1:ℚ) : Fin F.numWalls → ℚ) τ' *
          dotQ (m.1 (F.wallLeft τ') - m.1 (F.wallRight τ')) (F.wallStep τ') = _
        simp [Pi.single_apply]
      rw [← this, h1]; rfl
    have h3 := F.wall_span τ (m.1 (F.wallLeft τ) - m.1 (F.wallRight τ)) (by
      intro ρ hρ
      rw [dotQ_sub, sub_eq_zero]
      exact m.2 _ _ ρ (F.wall_subset τ ρ hρ).1 (F.wall_subset τ ρ hρ).2) h2
    exact sub_eq_zero.mp h3
  refine ⟨m.1 ⟨0, F.maxCones_nonempty⟩, fun σ => ?_⟩
  exact reach_eq F m.1 hw (F.wall_connected σ _)

lemma inj1 {n : Nat} (F : CompleteToricFan n) : Function.Injective (picCurvePair F) := by
  rw [← LinearMap.ker_eq_bot]; exact part1 F

lemma bij1 {n : Nat} (F : CompleteToricFan n) : Function.Bijective (picToN1Upper F) := by
  refine ⟨?_, Submodule.mkQ_surjective _⟩
  rw [← LinearMap.ker_eq_bot]
  unfold picToN1Upper
  rw [Submodule.ker_mkQ]; exact part1 F

lemma bij2 {n : Nat} (F : CompleteToricFan n) : Function.Bijective (n1LowerToPicDual F) := by
  constructor
  · rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ (le_refl _)
  · intro φ
    obtain ⟨ψ, hψ⟩ := LinearMap.dualMap_surjective_of_injective (inj1 F) φ
    obtain ⟨c, hc⟩ := (Module.evalEquiv ℚ (CurveSpace F)).surjective ψ
    refine ⟨Submodule.Quotient.mk c, ?_⟩
    rw [← hψ, ← hc]
    exact LinearMap.ext fun p => rfl

lemma part3 {n : Nat} (F : CompleteToricFan n) (R : Submodule ℚ (CurveSpace F))
    (hR : R ≤ NumEquivCurve F) :
    Function.Bijective (curveQuotToN1Lower F R hR) ↔ R = NumEquivCurve F := by
  constructor
  · intro hb
    refine le_antisymm hR ?_
    intro x hx
    have h0 : curveQuotToN1Lower F R hR (R.mkQ x) = 0 := by
      unfold curveQuotToN1Lower
      rw [Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.id_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx
    have h1 : R.mkQ x = 0 := hb.1 (h0.trans (map_zero _).symm)
    rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  · intro h
    subst h
    have : curveQuotToN1Lower F (NumEquivCurve F) hR = LinearMap.id := by
      apply Submodule.linearMap_qext
      exact LinearMap.ext fun x => rfl
    rw [this]
    exact Function.bijective_id

abbrev fan : CompleteToricFan 2 where
  numRays := 1
  rayGen := fun _ => ![1, 0]
  numMaxCones := 3
  maxCones_nonempty := by decide
  coneHasRay := fun _ _ => true
  numWalls := 2
  wallLeft := fun τ => ⟨τ.val, by omega⟩
  wallRight := fun τ => ⟨τ.val + 1, by omega⟩
  wallHasRay := fun _ _ => true
  wallStep := fun _ => ![0, 1]
  wall_subset := fun _ _ _ => ⟨rfl, rfl⟩
  wall_span := by
    intro τ m h1 h2
    have h3 := h1 0 rfl
    simp [dotQ, Fin.sum_univ_two] at h3 h2
    funext i
    fin_cases i <;> simp [h2, h3]
  wall_connected := by
    intro σ₁ σ₂
    fin_cases σ₁ <;> fin_cases σ₂
    all_goals first
      | exact WallReach.refl _
      | exact WallReach.step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (WallReach.refl _)
      | exact WallReach.step (0 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (WallReach.refl _)
      | exact WallReach.step (1 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (WallReach.refl _)
      | exact WallReach.step (1 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (WallReach.refl _)
      | exact WallReach.step (0 : Fin 2) (Or.inl ⟨rfl, rfl⟩)
          (WallReach.step (1 : Fin 2) (Or.inl ⟨rfl, rfl⟩) (WallReach.refl _))
      | exact WallReach.step (1 : Fin 2) (Or.inr ⟨rfl, rfl⟩)
          (WallReach.step (0 : Fin 2) (Or.inr ⟨rfl, rfl⟩) (WallReach.refl _))

def Φ : CartierData fan →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun m := fun i => m.1 i.succ 1 - m.1 (0 : Fin 3) 1
  map_add' a b := by
    funext i
    first | (simp only [Submodule.coe_add, Pi.add_apply]; ring) | (simp; ring) | simp
  map_smul' c a := by
    funext i
    first | (simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) | (simp; ring) | simp

lemma Φ_surj : Function.Surjective Φ := by
  intro v
  let w : Fin 3 → ℚ := ![0, v 0, v 1]
  have hm : (fun σ : Fin 3 => (![0, w σ] : Fin 2 → ℚ)) ∈ CartierData fan := by
    intro σ₁ σ₂ ρ _ _
    simp [dotQ, Fin.sum_univ_two, fan]
  refine ⟨⟨_, hm⟩, ?_⟩
  funext i
  fin_cases i <;> simp [Φ, w]

lemma Φ_ker : LinearMap.ker Φ = PrincipalData fan := by
  ext m
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp [Φ] at h0 h1
    have hc : ∀ σ : Fin 3, m.1 σ 0 = m.1 (0 : Fin 3) 0 := by
      intro σ
      have := m.2 σ (0 : Fin 3) (0 : Fin 1) rfl rfl
      simpa [dotQ, Fin.sum_univ_two, fan] using this
    refine ⟨m.1 (0 : Fin 3), fun σ => ?_⟩
    funext j
    fin_cases j
    · exact hc σ
    · fin_cases σ
      · rfl
      · show m.1 (1 : Fin 3) 1 = m.1 (0 : Fin 3) 1; linarith
      · show m.1 (2 : Fin 3) 1 = m.1 (0 : Fin 3) 1; linarith
  · rintro ⟨m₀, hm₀⟩
    funext i
    show m.1 i.succ 1 - m.1 (0 : Fin 3) 1 = 0
    rw [hm₀, hm₀, sub_self]

noncomputable def picEquiv : PicQ fan ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  (Submodule.quotEquivOfEq _ _ Φ_ker.symm).trans (Φ.quotKerEquivOfSurjective Φ_surj)

end OMA.P_mo_61707

open OMA.P_mo_61707 in
theorem OMA.solution : type_of% @OMA.S_mo_61707.main := by
  refine ⟨fun F => ⟨part1 F, bij1 F⟩, fun F => bij2 F, fun F R hR => part3 F R hR, ?_⟩
  refine ⟨fan, ⟨picEquiv⟩, ⟨(LinearEquiv.ofBijective (picToN1Upper fan) (bij1 fan)).symm.trans
    picEquiv⟩, ⟨?_⟩⟩
  exact ((LinearEquiv.ofBijective (n1LowerToPicDual fan) (bij2 fan)).trans
    picEquiv.symm.dualMap).trans (Pi.basisFun ℚ (Fin 2)).toDualEquiv.symm
