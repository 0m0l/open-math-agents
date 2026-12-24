import OMAStatements.S_mo_289577
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

open OMA.S_mo_289577

namespace CechHelpers

private lemma half (x : ℤ) (hx : (x : ZMod 2) = 0) :
    ∃ y : ℤ, 2 * y = x := by
  obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hx
  exact ⟨y, by simpa using hy.symm⟩

end CechHelpers

open CechHelpers

theorem OMA.solution : type_of% @OMA.S_mo_289577.main := by
  intro I c f r hc hf hr
  have he (i j k l : I) : ∃ y : ℤ, 2 * y = cech2 f i j k l := by
    apply half
    simp only [cech2, Int.cast_sub, Int.cast_add, hf]
    exact hc i j k l
  choose β hβ using he
  have hb (i j k : I) : ∃ z : ℤ, 2 * r i j k = (f i j k : ℝ) + 2 * z := by
    obtain ⟨m, hm⟩ := hr i j k
    obtain ⟨n, hn⟩ := half (f i j k - (c i j k).val) (by
      rw [Int.cast_sub, Int.cast_natCast, hf, ZMod.natCast_zmod_val, sub_self])
    have hn' := congrArg (fun x : ℤ => (x : ℝ)) hn
    refine ⟨m - n, ?_⟩
    change r i j k - ((c i j k).val : ℝ) / 2 = (m : ℝ) at hm
    push_cast at hn' ⊢
    linarith
  choose b h using hb
  have closed (i j k l t : I) : cech3 β i j k l t = 0 := by
    unfold cech3
    unfold cech2 at hβ
    linarith only [hβ j k l t, hβ i k l t, hβ i j l t, hβ i j k t, hβ i j k l]
  refine ⟨β, fun i j k l => β i j k l + cech2 b i j k l, hβ, closed, ?_, ?_, b, ?_⟩
  · intro i j k l
    have e := congrArg (fun x : ℤ => (x : ℝ)) (hβ i j k l)
    unfold cech2 at e ⊢
    push_cast at e ⊢
    linarith only [e, h j k l, h i k l, h i j l, h i j k]
  · intro i j k l t
    have e := closed i j k l t
    unfold cech3 at e ⊢
    unfold cech2
    linarith only [e]
  · intro i j k l
    exact add_sub_cancel_left _ _
