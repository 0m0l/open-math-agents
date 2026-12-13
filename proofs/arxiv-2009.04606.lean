import OMAStatements.S_arxiv_2009_04606
import Mathlib

namespace OMA.P_arxiv_2009_04606

open OMA.S_arxiv_2009_04606
open scoped ENat SimpleGraph

theorem turan_colorable (n k : ℕ) (hk : 0 < k) :
    (SimpleGraph.turanGraph n k).Colorable k := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(v : ℕ) % k, Nat.mod_lt _ hk⟩) ?_⟩
  intro v w h
  rw [SimpleGraph.turanGraph_adj] at h
  intro e
  apply h
  have := congrArg Fin.val e
  simpa using this

theorem embed_turan (h k : ℕ) (H : SimpleGraph (Fin h)) (hc : H.Colorable k) :
    H ⊑ SimpleGraph.turanGraph (h * k) k := by
  obtain ⟨c⟩ := hc
  have hk : ∀ v : Fin h, (c v : ℕ) + k * (v : ℕ) < h * k := by
    intro v
    have h1 := (c v).isLt
    have h2 := v.isLt
    have : k * ((v : ℕ) + 1) ≤ k * h := Nat.mul_le_mul_left _ h2
    rw [Nat.mul_comm h k]
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have hmod : ∀ v : Fin h, ((c v : ℕ) + k * (v : ℕ)) % k = (c v : ℕ) := by
    intro v
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (c v).isLt
  let f : H →g SimpleGraph.turanGraph (h * k) k :=
    { toFun := fun v => ⟨(c v : ℕ) + k * (v : ℕ), hk v⟩
      map_rel' := by
        intro a b hab
        rw [SimpleGraph.turanGraph_adj]
        show ((c a : ℕ) + k * (a : ℕ)) % k ≠ ((c b : ℕ) + k * (b : ℕ)) % k
        rw [hmod a, hmod b]
        intro e
        exact c.valid hab (Fin.ext e) }
  refine ⟨f.toCopy ?_⟩
  intro a b e
  have e1 : (c a : ℕ) + k * (a : ℕ) = (c b : ℕ) + k * (b : ℕ) := congrArg Fin.val e
  have e2 : (c a : ℕ) = (c b : ℕ) := by
    rw [← hmod a, ← hmod b, e1]
  have hkpos : 0 < k := by
    have := (c a).isLt
    omega
  have e3 : k * (a : ℕ) = k * (b : ℕ) := by omega
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hkpos e3)

theorem admissible_iff (F : Set FiniteGraph) (k : ℕ) (hk : 0 < k) :
    admissible F k ↔ ∀ H ∈ F, (k : ℕ∞) < H.2.chromaticNumber := by
  constructor
  · intro ha H hH
    by_contra hlt
    rw [not_lt, SimpleGraph.chromaticNumber_le_iff_colorable] at hlt
    obtain ⟨G, hTG, hno⟩ := ha (H.1 * k)
    exact hno H hH ((embed_turan H.1 k H.2 hlt).trans hTG)
  · intro hall n
    refine ⟨SimpleGraph.turanGraph n k, SimpleGraph.IsContained.refl _, ?_⟩
    intro H hH hc
    obtain ⟨f⟩ := hc
    have hcol : H.2.Colorable k := SimpleGraph.Colorable.of_hom f.toHom (turan_colorable n k hk)
    have := hcol.chromaticNumber_le
    exact absurd (hall H hH) (not_lt.mpr this)

theorem lt_sInf_iff_nat (s : Set ℕ∞) (k : ℕ) : (k : ℕ∞) < sInf s ↔ ∀ a ∈ s, (k : ℕ∞) < a := by
  rw [← ENat.add_one_le_iff (ENat.natCast_ne_top k), le_sInf_iff]
  refine forall₂_congr fun a _ => ?_
  exact ENat.add_one_le_iff (ENat.natCast_ne_top k)

theorem solution_main : type_of% @OMA.S_arxiv_2009_04606.main := by
  intro F
  set m := sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F) with hm
  have hS : {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ admissible F k}
      = {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ (k : ℕ∞) < m} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    refine or_congr Iff.rfl (exists_congr fun k => ?_)
    constructor
    · rintro ⟨hk, hr, ha⟩
      refine ⟨hk, hr, ?_⟩
      rw [hm, lt_sInf_iff_nat]
      rintro a ⟨H, hH, rfl⟩
      exact (admissible_iff F k hk).mp ha H hH
    · rintro ⟨hk, hr, ha⟩
      refine ⟨hk, hr, ?_⟩
      rw [admissible_iff F k hk]
      intro H hH
      rw [hm, lt_sInf_iff_nat] at ha
      exact ha _ ⟨H, hH, rfl⟩
  unfold abstractChromatic
  rw [hS]
  clear_value m
  clear hS hm
  induction m using ENat.recTopCoe with
  | top =>
    have : sSup {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ (k : ℕ∞) < ⊤} = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro j
      have hmem : ((j + 1 : ℕ) : ℕ∞) ∈
          {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ (k : ℕ∞) < ⊤} :=
        Or.inr ⟨j + 1, Nat.succ_pos j, rfl, ENat.natCast_lt_top _⟩
      refine le_trans ?_ (le_sSup hmem)
      exact Nat.cast_le.mpr (Nat.le_succ j)
    rw [this]
    simp
  | coe j =>
    have hG : IsGreatest {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ (k : ℕ∞) < (j : ℕ∞)}
        ((j - 1 : ℕ) : ℕ∞) := by
      constructor
      · by_cases hj : j - 1 = 0
        · left
          rw [hj]
          rfl
        · right
          refine ⟨j - 1, Nat.pos_of_ne_zero hj, rfl, ?_⟩
          exact Nat.cast_lt.mpr (by omega)
      · rintro r (hr | ⟨k, hk, rfl, hlt⟩)
        · rw [hr]
          exact bot_le
        · have := Nat.cast_lt.mp hlt
          exact Nat.cast_le.mpr (by omega)
    rw [IsGreatest.csSup_eq hG]
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      simp
    · have h1 : ((j - 1 : ℕ) : ℕ∞) + 1 = (j : ℕ∞) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℕ∞) (Nat.sub_add_cancel hpos)
      rw [h1]
      symm
      apply max_eq_left
      exact Nat.one_le_cast.mpr hpos

end OMA.P_arxiv_2009_04606

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04606.main :=
  OMA.P_arxiv_2009_04606.solution_main
