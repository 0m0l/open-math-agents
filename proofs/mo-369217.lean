import OMAStatements.S_mo_369217
import Mathlib

namespace OMA.S_mo_369217

theorem aux_ext_sum {Q₁ Q₂ k : Type} [Group Q₁] [Fintype Q₁] [Group Q₂] [Fintype Q₂]
    [Field k] [CharZero k] (π : Q₂ →* Q₁) (hπ : Function.Surjective π) (g : Q₁ → k) :
    (Fintype.card Q₂ : k)⁻¹ * ∑ x : Q₂, g (π x) = (Fintype.card Q₁ : k)⁻¹ * ∑ y : Q₁, g y := by
  haveI : DecidableEq Q₁ := Classical.decEq Q₁
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ y : Q₁, (Finset.univ.filter (fun x : Q₂ => π x = y)).card = c :=
    ⟨_, fun y => MonoidHom.card_fiber_eq_of_mem_range π (hπ y) (hπ 1)⟩
  have hsum : ∀ h : Q₁ → k, ∑ x : Q₂, h (π x) = (c : k) * ∑ y : Q₁, h y := by
    intro h
    rw [← Finset.sum_fiberwise' Finset.univ (⇑π) h, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_const, hc y, nsmul_eq_mul]
  have hcard : (Fintype.card Q₂ : k) = (c : k) * (Fintype.card Q₁ : k) := by
    have h1 := hsum (fun _ => (1 : k))
    simpa using h1
  have hc0 : (c : k) ≠ 0 := by
    have hpos : 0 < c := by
      rw [← hc 1]
      exact Finset.card_pos.mpr ⟨1, by simp⟩
    exact_mod_cast hpos.ne'
  rw [hsum g, hcard, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hc0]

theorem aux_card_ne {Q k : Type} [Group Q] [Fintype Q] [Field k] [CharZero k] :
    (Fintype.card Q : k) ≠ 0 := by
  exact_mod_cast (Fintype.card_ne_zero : Fintype.card Q ≠ 0)

theorem aux_sum_single {Q k : Type} [Fintype Q] [Field k] (a : Q) (F : Q → k)
    (h : ∀ y, y ≠ a → F y = 0) : ∑ y, F y = F a :=
  Finset.sum_eq_single a (fun y _ hy => h y hy) (fun h => absurd (Finset.mem_univ a) h)

theorem aux_assoc {Q k : Type} [Group Q] [Fintype Q] [Field k] (f₁ f₂ f₃ : Q → k) :
    groupConv (groupConv f₁ f₂) f₃ = groupConv f₁ (groupConv f₂ f₃) := by
  funext x
  simp only [groupConv, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  refine Fintype.sum_equiv (Equiv.mulLeft z⁻¹) _ _ (fun y => ?_)
  have e : (z⁻¹ * y)⁻¹ * (z⁻¹ * x) = y⁻¹ * x := by group
  simp only [Equiv.coe_mulLeft, e]
  ring

theorem aux_unit_left {Q k : Type} [Group Q] [Fintype Q] [DecidableEq Q] [Field k] [CharZero k]
    (f : Q → k) : groupConv convUnit f = f := by
  funext x
  have hn0 : (Fintype.card Q : k) ≠ 0 := aux_card_ne
  have key : (∑ y : Q, convUnit y * f (y⁻¹ * x)) = (Fintype.card Q : k) * f x := by
    rw [aux_sum_single 1 (fun y : Q => convUnit y * f (y⁻¹ * x))
      (fun y hy => by simp [convUnit, hy])]
    simp [convUnit]
  show (Fintype.card Q : k)⁻¹ * (∑ y : Q, convUnit y * f (y⁻¹ * x)) = f x
  rw [key, inv_mul_cancel_left₀ hn0]

theorem aux_unit_right {Q k : Type} [Group Q] [Fintype Q] [DecidableEq Q] [Field k] [CharZero k]
    (f : Q → k) : groupConv f convUnit = f := by
  funext x
  have hn0 : (Fintype.card Q : k) ≠ 0 := aux_card_ne
  have key : (∑ y : Q, f y * convUnit (y⁻¹ * x)) = (Fintype.card Q : k) * f x := by
    rw [aux_sum_single x (fun y : Q => f y * convUnit (y⁻¹ * x))
      (fun y hy => by simp [convUnit, inv_mul_eq_one, hy])]
    simp [convUnit, mul_comm]
  show (Fintype.card Q : k)⁻¹ * (∑ y : Q, f y * convUnit (y⁻¹ * x)) = f x
  rw [key, inv_mul_cancel_left₀ hn0]

theorem aux_left_equiv {Q k : Type} [Group Q] [Fintype Q] [Field k] (h : Q) (f₁ f₂ : Q → k) :
    leftReg h (groupConv f₁ f₂) = groupConv (leftReg h f₁) f₂ := by
  funext x
  show (Fintype.card Q : k)⁻¹ * ∑ y : Q, f₁ y * f₂ (y⁻¹ * (h⁻¹ * x)) =
    (Fintype.card Q : k)⁻¹ * ∑ y : Q, f₁ (h⁻¹ * y) * f₂ (y⁻¹ * x)
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun y => ?_)
  have e1 : h⁻¹ * (h * y) = y := by group
  have e2 : (h * y)⁻¹ * x = y⁻¹ * (h⁻¹ * x) := by group
  show f₁ y * f₂ (y⁻¹ * (h⁻¹ * x)) = f₁ (h⁻¹ * (h * y)) * f₂ ((h * y)⁻¹ * x)
  rw [e1, e2]

theorem aux_right_equiv {Q k : Type} [Group Q] [Fintype Q] [Field k] (h : Q) (f₁ f₂ : Q → k) :
    rightReg h (groupConv f₁ f₂) = groupConv f₁ (rightReg h f₂) := by
  funext x
  show (Fintype.card Q : k)⁻¹ * ∑ y : Q, f₁ y * f₂ (y⁻¹ * (x * h)) =
    (Fintype.card Q : k)⁻¹ * ∑ y : Q, f₁ y * f₂ (y⁻¹ * x * h)
  simp only [mul_assoc]

theorem aux_central {Q k : Type} [Group Q] [Fintype Q] [Field k] (f₁ f₂ : Q → k)
    (hc : IsClassFn f₁) : groupConv f₁ f₂ = groupConv f₂ f₁ := by
  funext x
  show (Fintype.card Q : k)⁻¹ * ∑ y : Q, f₁ y * f₂ (y⁻¹ * x) =
    (Fintype.card Q : k)⁻¹ * ∑ y : Q, f₂ y * f₁ (y⁻¹ * x)
  congr 1
  refine Fintype.sum_equiv ((Equiv.inv Q).trans (Equiv.mulRight x)) _ _ (fun y => ?_)
  have e1 : (y⁻¹ * x)⁻¹ * x = x⁻¹ * y * x⁻¹⁻¹ := by group
  have e2 : f₁ (x⁻¹ * y * x⁻¹⁻¹) = f₁ y := hc x⁻¹ y
  show f₁ y * f₂ (y⁻¹ * x) = f₂ (y⁻¹ * x) * f₁ ((y⁻¹ * x)⁻¹ * x)
  rw [e1, e2, mul_comm]

theorem aux_idem_left {Q k : Type} [Group Q] [Fintype Q] [Field k] (d : k) (χ f : Q → k) (x : Q) :
    groupConv (plancherelIdem d χ) f x = d * groupConv χ f x := by
  simp only [groupConv, plancherelIdem, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

theorem aux_idem_right {Q k : Type} [Group Q] [Fintype Q] [Field k] (d : k) (χ f : Q → k) (x : Q) :
    groupConv f (plancherelIdem d χ) x = d * groupConv f χ x := by
  simp only [groupConv, plancherelIdem, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

def auxSub (G k : Type) [Group G] [Field k] : Subalgebra k (G → k) where
  carrier := {f | IsLocallyConstant f}
  mul_mem' := by
    rintro f g ⟨N₁, hN₁, hF₁, h₁⟩ ⟨N₂, hN₂, hF₂, h₂⟩
    haveI := hN₁
    haveI := hN₂
    haveI : N₁.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hF₁
    haveI : N₂.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hF₂
    refine ⟨N₁ ⊓ N₂, inferInstance, inferInstance, ?_⟩
    intro x n hn
    show f (x * n) * g (x * n) = f x * g x
    rw [h₁ x n (Subgroup.mem_inf.mp hn).1, h₂ x n (Subgroup.mem_inf.mp hn).2]
  add_mem' := by
    rintro f g ⟨N₁, hN₁, hF₁, h₁⟩ ⟨N₂, hN₂, hF₂, h₂⟩
    haveI := hN₁
    haveI := hN₂
    haveI : N₁.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hF₁
    haveI : N₂.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr hF₂
    refine ⟨N₁ ⊓ N₂, inferInstance, inferInstance, ?_⟩
    intro x n hn
    show f (x * n) + g (x * n) = f x + g x
    rw [h₁ x n (Subgroup.mem_inf.mp hn).1, h₂ x n (Subgroup.mem_inf.mp hn).2]
  algebraMap_mem' := by
    intro r
    haveI : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
    refine ⟨⊤, inferInstance, inferInstance, ?_⟩
    intro x n _
    first
      | rfl
      | simp

end OMA.S_mo_369217

open OMA.S_mo_369217 in
theorem OMA.solution : type_of% @OMA.S_mo_369217.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G k _ _
    refine ⟨⟨auxSub G k, fun f => Iff.rfl⟩, ?_, ?_⟩
    · intro h f hf
      obtain ⟨N, hN, hF, hfN⟩ := hf
      refine ⟨⟨N, hN, hF, fun g n hn => ?_⟩, ⟨N, hN, hF, fun g n hn => ?_⟩⟩
      · show f (h⁻¹ * (g * n)) = f (h⁻¹ * g)
        rw [← mul_assoc]
        exact hfN _ n hn
      · show f (g * n * h) = f (g * h)
        have e : g * n * h = g * h * (h⁻¹ * n * h⁻¹⁻¹) := by group
        rw [e]
        exact hfN _ _ (hN.conj_mem n hn h⁻¹)
    · intro x y f
      refine ⟨?_, ?_, ?_⟩
      · funext g
        show f (x⁻¹ * g * y) = f (x⁻¹ * (g * y))
        rw [mul_assoc]
      · funext g
        show f ((x * y)⁻¹ * g) = f (y⁻¹ * (x⁻¹ * g))
        rw [mul_inv_rev, mul_assoc]
      · funext g
        show f (g * (x * y)) = f (g * x * y)
        rw [mul_assoc]
  · intro Q₁ Q₂ k _ _ _ _ _ _ π hπ f
    exact aux_ext_sum π hπ f
  · intro Q k _ _ _ _ h f
    have hn0 : (Fintype.card Q : k) ≠ 0 := aux_card_ne
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (Fintype.card Q : k)⁻¹ * ∑ _x : Q, (1 : k) = 1
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn0]
    · show (Fintype.card Q : k)⁻¹ * ∑ x : Q, f (h⁻¹ * x) = (Fintype.card Q : k)⁻¹ * ∑ x : Q, f x
      congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ (fun x => rfl)
    · show (Fintype.card Q : k)⁻¹ * ∑ x : Q, f (x * h) = (Fintype.card Q : k)⁻¹ * ∑ x : Q, f x
      congr 1
      exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun x => rfl)
    · show (Fintype.card Q : k)⁻¹ * ∑ x : Q, f x⁻¹ = (Fintype.card Q : k)⁻¹ * ∑ x : Q, f x
      congr 1
      exact Fintype.sum_equiv (Equiv.inv Q) _ _ (fun x => rfl)
  · intro Q k _ _ _ _ _ h f₁ f₂ f₃
    exact ⟨aux_assoc f₁ f₂ f₃, aux_unit_left f₁, aux_unit_right f₁, aux_left_equiv h f₁ f₂,
      aux_right_equiv h f₁ f₂, fun hc => aux_central f₁ f₂ hc⟩
  · intro Q k _ _ _ d χ hd hχ hconv
    have hcls : IsClassFn (plancherelIdem d χ) := by
      intro h x
      show d * χ (h * x * h⁻¹) = d * χ x
      rw [hχ h x]
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext x
      have h3 : groupConv χ χ x = d⁻¹ * χ x := by
        rw [hconv]
        rfl
      rw [aux_idem_left, aux_idem_right, h3]
      show d * (d * (d⁻¹ * χ x)) = d * χ x
      rw [mul_inv_cancel_left₀ hd]
    · intro f
      exact aux_central _ f hcls
    · intro h f
      refine ⟨?_, aux_right_equiv h _ f⟩
      rw [aux_central _ f hcls, aux_left_equiv, aux_central _ (leftReg h f) hcls]
    · intro d' ψ hψ
      funext x
      rw [aux_idem_left, aux_idem_right, hψ]
      simp
  · intro Q k ι _ _ _ _ _ _ d χ hsum
    have hn0 : (Fintype.card Q : k) ≠ 0 := aux_card_ne
    have hpt : ∀ y : Q, ∑ i : ι, d i * χ i y = convUnit y := by
      intro y
      have h0 := congrFun hsum y
      simpa [Finset.sum_apply, plancherelIdem] using h0
    refine ⟨?_, ?_⟩
    · intro f
      have h1 : ∑ i : ι, d i * haarAvg (fun y : Q => χ i y * f y⁻¹) =
          (Fintype.card Q : k)⁻¹ * ∑ y : Q, convUnit y * f y⁻¹ := by
        simp only [haarAvg, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [← hpt y, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      have h2 : ∑ y : Q, convUnit y * f y⁻¹ = (Fintype.card Q : k) * f 1 := by
        rw [aux_sum_single 1 (fun y : Q => convUnit y * f y⁻¹)
          (fun y hy => by simp [convUnit, hy])]
        simp [convUnit]
      rw [h1, h2, inv_mul_cancel_left₀ hn0]
    · intro hχ
      have h0 := hpt 1
      simp only [hχ] at h0
      rw [h0]
      simp [convUnit]
  · intro Q₁ Q₂ k _ _ _ _ _ _ π hπ
    have hinf : ∀ f₁ f₂ : Q₁ → k, groupConv (f₁ ∘ π) (f₂ ∘ π) = (groupConv f₁ f₂) ∘ π := by
      intro f₁ f₂
      funext x
      have key : (Fintype.card Q₂ : k)⁻¹ * ∑ y : Q₂, f₁ (π y) * f₂ ((π y)⁻¹ * π x) =
          (Fintype.card Q₁ : k)⁻¹ * ∑ z : Q₁, f₁ z * f₂ (z⁻¹ * π x) :=
        aux_ext_sum π hπ (fun z => f₁ z * f₂ (z⁻¹ * π x))
      show (Fintype.card Q₂ : k)⁻¹ * ∑ y : Q₂, f₁ (π y) * f₂ (π (y⁻¹ * x)) =
        (Fintype.card Q₁ : k)⁻¹ * ∑ z : Q₁, f₁ z * f₂ (z⁻¹ * π x)
      simp only [map_mul, map_inv]
      exact key
    refine ⟨hinf, ?_⟩
    intro d χ hidem
    refine ⟨?_, ?_⟩
    · have e : plancherelIdem d (χ ∘ π) = (plancherelIdem d χ) ∘ π := rfl
      rw [e, hinf, hidem]
    · show χ (π 1) = χ 1
      rw [map_one]
