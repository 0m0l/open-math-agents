import OMAStatements.S_mo_71586
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open OMA.S_mo_71586

namespace OMA.P_mo_71586

lemma uniq {ι : Type} [Fintype ι] [DecidableEq ι] {k : Type} [CommRing k]
    {H : FinHopfAlg ι k} {l r : ι → k} (L : IsLeftHaar H l) (R : IsRightHaar H r) :
    l = r := by
  funext a
  calc
    l a = ∑ c, (∑ b, H.comul a b c * l b) * r c := by
      simp_rw [L.2, mul_assoc, ← Finset.mul_sum, R.1, mul_one]
    _ = ∑ b, (∑ c, H.comul a b c * r c) * l b := by
      simp only [Finset.sum_mul, mul_right_comm]
      exact Finset.sum_comm
    _ = r a := by simp_rw [R.2, mul_assoc, ← Finset.mul_sum, L.1, mul_one]

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {k : Type} [CommRing k]

lemma haar : IsHaar (groupHopfAlg G k) (groupHaar G k) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intros <;> simp [groupHopfAlg, groupHaar, ite_and] <;> grind

lemma diag (a : G) (f : G → G → k) :
    ∑ i, ∑ j, (groupHopfAlg G k).comul a i j * f i j = f a a := by
  simp [groupHopfAlg, ite_and]

def form (hc : ∀ a b : G, a * b = b * a) (r : G → G → k)
    (hi : ∀ a b, r a b * r a b = 1)
    (hl : ∀ a b c, r (a * b) c = r a c * r b c)
    (hr : ∀ a b c, r a (b * c) = r a c * r a b) :
    Coquasitriangular (groupHopfAlg G k) := by
  refine ⟨r, r, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [mul_assoc, ← Finset.mul_sum, diag] <;>
    simp [groupHopfAlg, hi, hl, hr, hc, mul_comm]

lemma abel [Nontrivial k] (C : Coquasitriangular (groupHopfAlg G k)) (a b : G) :
    a * b = b * a := by
  by_contra h
  have e := C.braided_comm a b (a * b)
  have i := C.conv_right_inv a b
  simp only [mul_assoc, ← Finset.mul_sum, diag] at e i
  simp [groupHopfAlg, Ne.symm h] at e i
  simp [e] at i

end OMA.P_mo_71586

open OMA.P_mo_71586

theorem OMA.solution : type_of% @OMA.S_mo_71586.main := by
  refine ⟨fun _ _ _ _ _ _ _ _ => uniq, fun k _ _ h2 => ?_,
    fun _ _ _ _ _ _ => ⟨haar, fun _ h => uniq h.1 haar.2⟩, fun G _ _ _ x hx => ?_,
    fun _ _ _ _ _ _ _ => ⟨fun ⟨C⟩ => abel C, fun h => ⟨form h 1 (by simp) (by simp) (by simp)⟩⟩,
    ⟨haar, ⟨fun C => ?_⟩⟩, ?_⟩
  · let f : Fin 2 → Fin 2 → k := fun a b => if a = 0 ∧ b = 0 then 1 else 0
    refine ⟨⟨⟨f, f, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩ <;>
      simp [f, IsLeftHaar, Fin.forall_fin_two, dualNumbersHopf, Fin.sum_univ_two]
    intros
    simp [*]
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
    simp [evalFun, groupHaar, mulVec, groupHopfAlg, groupStar, mul_eq_one_iff_inv_eq]
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨a⁻¹, Finset.mem_univ _, mul_self_pos.mpr (by simpa using ha)⟩
  · exact absurd (abel C (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)
  · have hc : ∀ a b : Equiv.Perm (Fin 2), a * b = b * a := by decide
    refine ⟨form hc 1 (by simp) (by simp) (by simp),
      form hc (fun a b => if a = 1 ∨ b = 1 then 1 else -1) (by decide +kernel) (by decide +kernel)
        (by decide +kernel), fun h => ?_, fun _ h => uniq h.1 haar.2⟩
    have := congrFun (congrFun h (Equiv.swap 0 1)) (Equiv.swap 0 1)
    revert this
    simp only [form]
    decide +kernel
