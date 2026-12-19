import OMAStatements.S_mo_425165
import Mathlib

namespace OMA.MO425165

open OMA.S_mo_425165

open OMA.S_mo_425165

theorem main' : 
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (B : V → V → ℝ),
      (∀ v : V, v ≠ 0 → 0 < B v v) →
      ∀ W : Submodule ℝ V, IsNondegenerateOn B W) ∧
    (∃ T : ℝ → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)),
      (∀ t x y, lorentzForm (T t x) (T t y) = lorentzForm x y) ∧
      (T 0 = LinearMap.id ∧ ∀ s t, T (s + t) = (T s).comp (T t)) ∧
      (∃ L : Submodule ℝ (Fin 3 → ℝ),
        L ≠ ⊥ ∧ L ≠ ⊤ ∧ (∀ t, ∀ v ∈ L, T t v ∈ L) ∧ (∀ v ∈ L, lorentzForm v v = 0)) ∧
      (∀ W : Submodule ℝ (Fin 3 → ℝ),
        (∀ t, ∀ v ∈ W, T t v ∈ W) → IsNondegenerateOn lorentzForm W → W ≠ ⊥ → W = ⊤))
    := by
  refine ⟨fun V _ _ B hB W => ?_, ?_⟩
  · intro w hwW hw
    by_contra hne
    exact (hB w hne).ne' (hw w hwW)
  · obtain ⟨T, T0, T1, T2⟩ : ∃ T : ℝ → ((Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)),
        (∀ t x, T t x 0 = x 0) ∧ (∀ t x, T t x 1 = t * x 0 + x 1) ∧
        (∀ t x, T t x 2 = -(t ^ 2 / 2) * x 0 - t * x 1 + x 2) :=
      ⟨fun t =>
        { toFun := fun x => ![x 0, t * x 0 + x 1, -(t ^ 2 / 2) * x 0 - t * x 1 + x 2]
          map_add' := fun x y => by
            funext i
            fin_cases i
            · rfl
            · show t * (x 0 + y 0) + (x 1 + y 1) = (t * x 0 + x 1) + (t * y 0 + y 1)
              ring
            · show -(t ^ 2 / 2) * (x 0 + y 0) - t * (x 1 + y 1) + (x 2 + y 2) =
                (-(t ^ 2 / 2) * x 0 - t * x 1 + x 2) + (-(t ^ 2 / 2) * y 0 - t * y 1 + y 2)
              ring
          map_smul' := fun c x => by
            funext i
            fin_cases i
            · rfl
            · show t * (c * x 0) + c * x 1 = c * (t * x 0 + x 1)
              ring
            · show -(t ^ 2 / 2) * (c * x 0) - t * (c * x 1) + c * x 2 =
                c * (-(t ^ 2 / 2) * x 0 - t * x 1 + x 2)
              ring },
        fun t x => rfl, fun t x => rfl, fun t x => rfl⟩
    have ext3 : ∀ a b : Fin 3 → ℝ, a 0 = b 0 → a 1 = b 1 → a 2 = b 2 → a = b := by
      intro a b h0 h1 h2
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    have inv : ∀ t x y, OMA.S_mo_425165.lorentzForm (T t x) (T t y) =
        OMA.S_mo_425165.lorentzForm x y := by
      intro t x y
      unfold OMA.S_mo_425165.lorentzForm
      rw [T0, T0, T1, T1, T2, T2]
      ring
    have hid : T 0 = LinearMap.id := by
      refine LinearMap.ext fun x => ext3 _ _ ?_ ?_ ?_
      · exact T0 0 x
      · exact (T1 0 x).trans (by ring : (0 : ℝ) * x 0 + x 1 = x 1)
      · exact (T2 0 x).trans (by ring : -((0 : ℝ) ^ 2 / 2) * x 0 - 0 * x 1 + x 2 = x 2)
    have hadd : ∀ s t, T (s + t) = (T s).comp (T t) := by
      intro s t
      refine LinearMap.ext fun x => ext3 _ _ ?_ ?_ ?_
      · show T (s + t) x 0 = T s (T t x) 0
        rw [T0, T0, T0]
      · show T (s + t) x 1 = T s (T t x) 1
        rw [T1, T1, T0, T1]
        ring
      · show T (s + t) x 2 = T s (T t x) 2
        rw [T2, T2, T0, T1, T2]
        ring
    obtain ⟨L, hLmem⟩ : ∃ L : Submodule ℝ (Fin 3 → ℝ), ∀ v, v ∈ L ↔ v 0 = 0 ∧ v 1 = 0 :=
      ⟨{ carrier := {v | v 0 = 0 ∧ v 1 = 0}
         add_mem' := fun {a b} ha hb =>
           ⟨by rw [Pi.add_apply, ha.1, hb.1, add_zero], by rw [Pi.add_apply, ha.2, hb.2, add_zero]⟩
         zero_mem' := ⟨rfl, rfl⟩
         smul_mem' := fun c v hv =>
           ⟨by rw [Pi.smul_apply, hv.1, smul_zero], by rw [Pi.smul_apply, hv.2, smul_zero]⟩ },
        fun v => Iff.rfl⟩
    have hL1 : L ≠ ⊥ := by
      intro h
      have h1 : (![0, 0, 1] : Fin 3 → ℝ) ∈ L := (hLmem _).mpr ⟨rfl, rfl⟩
      rw [h, Submodule.mem_bot] at h1
      have h2 : (1 : ℝ) = 0 := congrFun h1 2
      exact one_ne_zero h2
    have hL2 : L ≠ ⊤ := by
      intro h
      have h1 : (![1, 0, 0] : Fin 3 → ℝ) ∈ L := by
        rw [h]
        exact Submodule.mem_top
      have h2 : (1 : ℝ) = 0 := ((hLmem _).mp h1).1
      exact one_ne_zero h2
    have hL3 : ∀ t, ∀ v ∈ L, T t v ∈ L := by
      intro t v hv
      obtain ⟨h0, h1⟩ := (hLmem v).mp hv
      refine (hLmem _).mpr ⟨?_, ?_⟩
      · rw [T0, h0]
      · rw [T1, h0, h1, mul_zero, add_zero]
    have hL4 : ∀ v ∈ L, OMA.S_mo_425165.lorentzForm v v = 0 := by
      intro v hv
      obtain ⟨h0, h1⟩ := (hLmem v).mp hv
      unfold OMA.S_mo_425165.lorentzForm
      rw [h0, h1]
      ring
    have indec : ∀ W : Submodule ℝ (Fin 3 → ℝ), (∀ t, ∀ v ∈ W, T t v ∈ W) →
        OMA.S_mo_425165.IsNondegenerateOn OMA.S_mo_425165.lorentzForm W → W ≠ ⊥ → W = ⊤ := by
      intro W hinv hnd hne
      have dA : ∀ v ∈ W, (![0, v 0, -(1 / 2) * v 0 - v 1] : Fin 3 → ℝ) ∈ W := by
        intro v hv
        have h := W.sub_mem (hinv 1 v hv) hv
        have e : T 1 v - v = ![0, v 0, -(1 / 2) * v 0 - v 1] := by
          refine ext3 _ _ ?_ ?_ ?_
          · show T 1 v 0 - v 0 = 0
            rw [T0, sub_self]
          · show T 1 v 1 - v 1 = v 0
            rw [T1]
            ring
          · show T 1 v 2 - v 2 = -(1 / 2) * v 0 - v 1
            rw [T2]
            ring
        rw [e] at h
        exact h
      have sc : ∀ w ∈ W, w 0 = 0 → w 1 = 0 → w 2 ≠ 0 → (![0, 0, 1] : Fin 3 → ℝ) ∈ W := by
        intro w hw h0 h1 h2
        have e : (![0, 0, 1] : Fin 3 → ℝ) = (w 2)⁻¹ • w := by
          refine ext3 _ _ ?_ ?_ ?_
          · show (0 : ℝ) = (w 2)⁻¹ * w 0
            rw [h0, mul_zero]
          · show (0 : ℝ) = (w 2)⁻¹ * w 1
            rw [h1, mul_zero]
          · show (1 : ℝ) = (w 2)⁻¹ * w 2
            exact (inv_mul_cancel₀ h2).symm
        rw [e]
        exact W.smul_mem _ hw
      have he2 : (![0, 0, 1] : Fin 3 → ℝ) ∈ W := by
        obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hne
        by_cases h0 : v 0 = 0
        · by_cases h1 : v 1 = 0
          · exact sc v hv h0 h1 fun h2 => hv0 (ext3 _ _ h0 h1 h2)
          · refine sc _ (dA v hv) rfl h0 ?_
            show -(1 / 2) * v 0 - v 1 ≠ 0
            rw [h0, mul_zero, zero_sub, neg_ne_zero]
            exact h1
        · refine sc _ (dA _ (dA v hv)) rfl rfl ?_
          show -(1 / 2) * (0 : ℝ) - v 0 ≠ 0
          rw [mul_zero, zero_sub, neg_ne_zero]
          exact h0
      obtain ⟨u, hu, hu0⟩ : ∃ u ∈ W, u 0 ≠ 0 := by
        by_contra hcon
        have hz : (![0, 0, 1] : Fin 3 → ℝ) = 0 := by
          refine hnd _ he2 fun u hu => ?_
          have hu0 : u 0 = 0 := by
            by_contra h
            exact hcon ⟨u, hu, h⟩
          show (0 : ℝ) * u 2 + 1 * u 0 + 0 * u 1 = 0
          rw [hu0]
          ring
        have h2 : (1 : ℝ) = 0 := congrFun hz 2
        exact one_ne_zero h2
      have he1 : (![0, 1, 0] : Fin 3 → ℝ) ∈ W := by
        have e : (![0, 1, 0] : Fin 3 → ℝ) =
            (u 0)⁻¹ • ((![0, u 0, -(1 / 2) * u 0 - u 1] : Fin 3 → ℝ) -
              (-(1 / 2) * u 0 - u 1) • (![0, 0, 1] : Fin 3 → ℝ)) := by
          refine ext3 _ _ ?_ ?_ ?_
          · show (0 : ℝ) = (u 0)⁻¹ * (0 - (-(1 / 2) * u 0 - u 1) * 0)
            ring
          · show (1 : ℝ) = (u 0)⁻¹ * (u 0 - (-(1 / 2) * u 0 - u 1) * 0)
            linear_combination (-1 : ℝ) * (inv_mul_cancel₀ hu0)
          · show (0 : ℝ) = (u 0)⁻¹ * ((-(1 / 2) * u 0 - u 1) - (-(1 / 2) * u 0 - u 1) * 1)
            ring
        rw [e]
        exact W.smul_mem _ (W.sub_mem (dA u hu) (W.smul_mem _ he2))
      have he0 : (![1, 0, 0] : Fin 3 → ℝ) ∈ W := by
        have e : (![1, 0, 0] : Fin 3 → ℝ) =
            (u 0)⁻¹ • (u - u 1 • (![0, 1, 0] : Fin 3 → ℝ) - u 2 • (![0, 0, 1] : Fin 3 → ℝ)) := by
          refine ext3 _ _ ?_ ?_ ?_
          · show (1 : ℝ) = (u 0)⁻¹ * (u 0 - u 1 * 0 - u 2 * 0)
            linear_combination (-1 : ℝ) * (inv_mul_cancel₀ hu0)
          · show (0 : ℝ) = (u 0)⁻¹ * (u 1 - u 1 * 1 - u 2 * 0)
            ring
          · show (0 : ℝ) = (u 0)⁻¹ * (u 2 - u 1 * 0 - u 2 * 1)
            ring
        rw [e]
        exact W.smul_mem _ (W.sub_mem (W.sub_mem hu (W.smul_mem _ he1)) (W.smul_mem _ he2))
      refine eq_top_iff.mpr fun x _ => ?_
      have e : x = x 0 • (![1, 0, 0] : Fin 3 → ℝ) + x 1 • (![0, 1, 0] : Fin 3 → ℝ) +
          x 2 • (![0, 0, 1] : Fin 3 → ℝ) := by
        refine ext3 _ _ ?_ ?_ ?_
        · show x 0 = x 0 * 1 + x 1 * 0 + x 2 * 0
          ring
        · show x 1 = x 0 * 0 + x 1 * 1 + x 2 * 0
          ring
        · show x 2 = x 0 * 0 + x 1 * 0 + x 2 * 1
          ring
      rw [e]
      exact W.add_mem (W.add_mem (W.smul_mem _ he0) (W.smul_mem _ he1)) (W.smul_mem _ he2)
    exact ⟨T, inv, ⟨hid, hadd⟩, ⟨L, hL1, hL2, hL3, hL4⟩, indec⟩

end OMA.MO425165

theorem OMA.solution : type_of% @OMA.S_mo_425165.main := by
  exact OMA.MO425165.main'
