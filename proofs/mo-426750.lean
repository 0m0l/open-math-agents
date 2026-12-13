import OMAStatements.S_mo_426750
import Mathlib

-- Disproof. The hypotheses hold with beta = 0 and eta = 0 for every complex, so the claim would give
-- a uniform overlap constant for all complexes. A disjoint union of n edges (d = 1), mapped to the
-- line with the i-th edge sent to the point i, has every point covered by at most one face.

namespace OMA.P426750

open OMA.S_mo_426750

def K (n : ℕ) : OMA.S_mo_426750.Complex 1 (Fin n × Fin 2) (Fin n) where
  vertices s := ⟨fun i => (s, i), fun a b h => (Prod.mk.inj h).2⟩
  distinct := by
    intro s s' h
    have h' : Set.range (fun i : Fin 2 => (s, i)) = Set.range (fun i : Fin 2 => (s', i)) := h
    have hm : (s, (0 : Fin 2)) ∈ Set.range (fun i : Fin 2 => (s', i)) := h' ▸ ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := hm
    exact (Prod.mk.inj hi).1.symm

theorem sum_eq (n : ℕ) (s : Fin n) (x : Fin n × Fin 2 → ℝ) (hsum : ∑ v, x v = 1)
    (hx : (K n).InFace s x) : ∑ v, x v * ((v.1 : ℕ) : ℝ) = ((s : ℕ) : ℝ) := by
  have h1 : ∀ v : Fin n × Fin 2, x v * ((v.1 : ℕ) : ℝ) = x v * ((s : ℕ) : ℝ) := by
    intro v
    by_cases hv : v.1 = s
    · rw [hv]
    · have : x v = 0 := by
        apply hx
        rintro ⟨i, hi⟩
        apply hv
        rw [← hi]
        rfl
      rw [this, zero_mul, zero_mul]
  rw [Finset.sum_congr rfl (fun v _ => h1 v), ← Finset.sum_mul, hsum, one_mul]

end OMA.P426750

open OMA.P426750 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426750.main) := by
  intro h
  obtain ⟨δ, hδ, H⟩ := h 1 one_pos
  set n : ℕ := ⌈1 / δ⌉₊ + 1 with hn
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hov := H (Fin n × Fin 2) (Fin n) (K n) (fun _ => 0) 0
    (by intro f _; simp) (by simp)
  unfold OMA.S_mo_426750.Complex.HasOverlap at hov
  let f : C((K n).Realization, Fin 1 → ℝ) :=
    ⟨fun x _ => ∑ v, x.val v * ((v.1 : ℕ) : ℝ), by
      refine continuous_pi fun _ => ?_
      refine continuous_finset_sum _ fun v _ => ?_
      exact ((continuous_apply v).comp continuous_subtype_val).mul continuous_const⟩
  obtain ⟨y, hy⟩ := hov f
  have key : ∀ (P : Fin n → Prop) {_ : DecidablePred P},
      (∀ s, P s → ∃ x : (K n).Realization, (K n).InFace s x.val ∧ f x = y) →
      (((Finset.univ.filter P).card : ℕ) : ℝ) ≤ 1 := by
    intro P _ hmemT
    have hcard : (Finset.univ.filter P).card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      obtain ⟨x, hxa, hfx⟩ := hmemT a (Finset.mem_filter.1 ha).2
      obtain ⟨x', hxb, hfx'⟩ := hmemT b (Finset.mem_filter.1 hb).2
      have e1 := congrFun hfx 0
      have e2 := congrFun hfx' 0
      have ea : f x 0 = ((a : ℕ) : ℝ) := sum_eq n a x.val x.property.2.1 hxa
      have eb : f x' 0 = ((b : ℕ) : ℝ) := sum_eq n b x'.val x'.property.2.1 hxb
      have : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by rw [← ea, ← eb, e1, e2]
      exact Fin.ext (Nat.cast_injective this)
    exact_mod_cast hcard
  have hc := le_trans hy (key _ (fun s hs => hs))
  have hS : (Fintype.card (Fin n) : ℝ) = (n : ℝ) := by simp
  rw [hS] at hc
  have hceil : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hnr : (n : ℝ) = (⌈1 / δ⌉₊ : ℝ) + 1 := by rw [hn]; push_cast; ring
  have h1 : δ * (1 / δ) = 1 := by field_simp
  have : 1 < δ * (n : ℝ) := by
    rw [hnr]
    nlinarith
  linarith
