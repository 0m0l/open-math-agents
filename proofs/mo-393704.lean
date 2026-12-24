import OMAStatements.S_mo_393704
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finite.Prod

open OMA.S_mo_393704
open TensorProduct

namespace OMA.P_mo_393704

noncomputable abbrev row (f : MvPowerSeries (Fin 2) (ZMod 2)) (m n : ℕ) : ZMod 2 :=
  MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 n) f

theorem finiteRows (t : PowerSeries (ZMod 2) ⊗[ZMod 2] PowerSeries (ZMod 2)) :
    (Set.range (row (prodSeriesMap (ZMod 2) t))).Finite := by
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero]
    have hz : row (0 : MvPowerSeries (Fin 2) (ZMod 2)) = fun _ _ => 0 := by
      funext m n
      exact map_zero _
    rw [hz]
    exact Set.finite_range_const
  | tmul f g =>
    apply (Set.finite_range (fun a : ZMod 2 => fun n => a * PowerSeries.coeff n g)).subset
    rintro _ ⟨m, rfl⟩
    refine ⟨PowerSeries.coeff m f, ?_⟩
    funext n
    unfold row prodSeriesMap
    rw [TensorProduct.lift.tmul]
    change PowerSeries.coeff m f * PowerSeries.coeff n g =
      PowerSeries.coeff ((Finsupp.single 0 m + Finsupp.single 1 n : Fin 2 →₀ ℕ) 0) f *
        PowerSeries.coeff ((Finsupp.single 0 m + Finsupp.single 1 n : Fin 2 →₀ ℕ) 1) g
    simp [Finsupp.add_apply, Finsupp.single_apply]
  | add x y hx hy =>
    apply (Set.Finite.image2 (fun (a b : ℕ → ZMod 2) => fun n => a n + b n) hx hy).subset
    rintro _ ⟨m, rfl⟩
    refine ⟨_, ⟨m, rfl⟩, _, ⟨m, rfl⟩, ?_⟩
    funext n
    simp [row]

def diagonal : MvPowerSeries (Fin 2) (ZMod 2) :=
  fun s => if s 0 = s 1 then 1 else 0

theorem row_diagonal (m n : ℕ) : row diagonal m n = if m = n then 1 else 0 := by
  simp [row, MvPowerSeries.coeff_apply, diagonal, Finsupp.add_apply, Finsupp.single_apply]

theorem diagonal_injective : Function.Injective (row diagonal) := by
  intro a b hab
  by_contra hne
  have h := congrFun hab a
  rw [row_diagonal, row_diagonal, if_pos rfl, if_neg (Ne.symm hne)] at h
  exact one_ne_zero h

end OMA.P_mo_393704

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393704.main) := by
  intro h
  obtain ⟨t, ht⟩ := h (ZMod 2) OMA.P_mo_393704.diagonal
  have hf := OMA.P_mo_393704.finiteRows t
  rw [ht] at hf
  exact Set.infinite_range_of_injective OMA.P_mo_393704.diagonal_injective hf
