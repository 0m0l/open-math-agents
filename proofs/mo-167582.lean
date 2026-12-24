import OMAStatements.S_mo_167582
import Mathlib

namespace OMA_H_S
open OMA.S_mo_167582

theorem fac_comm {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (S : Module.End K V) (T : Module.End K W) (h : ∀ x, f (S x) = T (f x))
    (l : List K) : ∀ x, f (factors S l x) = factors T l (f x) := by
  induction l with
  | nil => intro x; rfl
  | cons a as ih =>
    intro x
    simp only [factors]
    rw [ih, map_sub, map_smul, h]

theorem eig {K W : Type} [Field K] [AddCommGroup W] [Module K W] (T : Module.End K W)
    (l : List K) : ∀ y, y ≠ 0 → factors T l y = 0 → ∃ a ∈ l, ∃ z, z ≠ 0 ∧ T z = a • z := by
  induction l with
  | nil => intro y hy h; exact absurd h hy
  | cons a as ih =>
    intro y hy h
    by_cases h0 : T y - a • y = 0
    · exact ⟨a, List.mem_cons_self, y, hy, sub_eq_zero.mp h0⟩
    · obtain ⟨b, hb, z, hz⟩ := ih _ h0 h
      exact ⟨b, List.mem_cons_of_mem _ hb, z, hz⟩

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_167582.main := by
  intro K _ P H _ _ res hres
  have key : ∀ q, Function.Surjective (res q) ↔ P.d 0 0 q = 0 := by
    intro q
    rw [← LinearMap.range_eq_top, hres q, LinearMap.ker_eq_top]
  have deg : P.Degenerate ↔ ∀ q, P.d 0 0 q = 0 := by
    constructor
    · intro h q; exact h 0 0 q
    · intro h r p q
      match r, p with
      | 0, 0 => exact h q
      | 0, p+1 =>
        have := P.width 0 (p+1+0+2) q (by omega)
        exact LinearMap.ext fun x => Subsingleton.elim _ _
      | r+1, p =>
        have := P.width (r+1) (p+(r+1)+2) q (by omega)
        exact LinearMap.ext fun x => Subsingleton.elim _ _
  refine ⟨deg.trans (forall_congr' fun q => (key q).symm), ?_⟩
  intro base sec hsec hbase S T roots hcomm hroots hnd
  rw [deg, not_forall] at hnd
  obtain ⟨q, hq⟩ := hnd
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · exfalso
      apply hq
      apply LinearMap.ext
      intro x
      have := congrArg sec (hbase x)
      rw [hsec, map_zero] at this
      exact this
    · exact h
  refine ⟨q, hq0, fun hs => hq ((key q).mp hs), ?_⟩
  have : ∃ x, P.d 0 0 q x ≠ 0 := by
    by_contra h
    push Not at h
    exact hq (LinearMap.ext h)
  obtain ⟨x, hx⟩ := this
  apply OMA_H_S.eig (T q) (roots q) _ hx
  rw [← OMA_H_S.fac_comm (P.d 0 0 q) (S q) (T q) (hcomm q), hroots, map_zero]
