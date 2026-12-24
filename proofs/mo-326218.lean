import OMAStatements.S_mo_326218
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_326218

namespace OMA.X243w3_326218

theorem triples_fits (u v x : Seq) (h : triples u v x) : fits u v x := by
  by_cases hC : ∃ i j, u i * v j - v i * u j ≠ 0
  · obtain ⟨i, j, hD⟩ := hC
    obtain ⟨a, b, hi, hj, -⟩ := h i j i
    refine ⟨a, b, fun n => ?_⟩
    obtain ⟨a', b', hi', hj', hn'⟩ := h i j n
    have ha : (a - a') * (u i * v j - v i * u j) = 0 := by
      linear_combination v j * hi - v j * hi' - v i * hj + v i * hj'
    have hb : (b - b') * (u i * v j - v i * u j) = 0 := by
      linear_combination -(u j) * hi + u j * hi' + u i * hj - u i * hj'
    have ha' : a = a' := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hD)
    have hb' : b = b' := sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right hD)
    rw [ha', hb']
    exact hn'
  push Not at hC
  by_cases hB : ∃ i, u i ≠ 0 ∨ v i ≠ 0
  · obtain ⟨i, hi0⟩ := hB
    obtain ⟨a, b, hi, -, -⟩ := h i i i
    refine ⟨a, b, fun n => ?_⟩
    obtain ⟨a', b', hi', hn', -⟩ := h i n n
    have hdet := hC i n
    have t1 : (a * u n + b * v n - x n) * u i = 0 := by
      linear_combination (u n) * hi - (u n) * hi' + u i * hn' + (b - b') * hdet
    have t2 : (a * u n + b * v n - x n) * v i = 0 := by
      linear_combination (v n) * hi - (v n) * hi' + v i * hn' - (a - a') * hdet
    rcases hi0 with h0 | h0
    · exact sub_eq_zero.mp ((mul_eq_zero.mp t1).resolve_right h0)
    · exact sub_eq_zero.mp ((mul_eq_zero.mp t2).resolve_right h0)
  · push Not at hB
    refine ⟨0, 0, fun n => ?_⟩
    obtain ⟨a, b, hn, -, -⟩ := h n n n
    rw [(hB n).1, (hB n).2] at hn
    simpa using hn

theorem part_one (u v x : Seq) : fits u v x ↔ triples u v x := by
  constructor
  · rintro ⟨a, b, hab⟩ i j k
    exact ⟨a, b, hab i, hab j, hab k⟩
  · exact triples_fits u v x

section E

variable (E : Submodule ℂ Seq) [FiniteDimensional ℂ E] (P : ℕ → E)

noncomputable def S (i j : ℕ) : Submodule ℂ E :=
  LinearMap.range (LinearMap.coprod (LinearMap.toSpanSingleton ℂ E (P i))
    (LinearMap.toSpanSingleton ℂ E (P j)))

omit [FiniteDimensional ℂ E] in
theorem mem_S (i j : ℕ) (x : E) : x ∈ S E P i j ↔ fits (P i) (P j) x := by
  simp only [S, LinearMap.mem_range, Prod.exists, LinearMap.coprod_apply,
    LinearMap.toSpanSingleton_apply]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b, fun n => ?_⟩
    rw [← hab]
    rfl
  · rintro ⟨a, b, hab⟩
    refine ⟨a, b, ?_⟩
    apply Subtype.ext
    funext n
    exact hab n

theorem finrank_S (i j : ℕ) : Module.finrank ℂ (S E P i j) ≤ 2 := by
  calc Module.finrank ℂ (S E P i j) ≤ Module.finrank ℂ (ℂ × ℂ) := LinearMap.finrank_range_le _
    _ = 2 := by simp

theorem baire : BaireSpace E := by
  haveI := LocallyCompactSpace.of_finiteDimensional_of_complete ℂ E
  exact BaireSpace.of_t2Space_locallyCompactSpace

theorem closed_S (i j : ℕ) : IsClosed (S E P i j : Set E) :=
  Submodule.closed_of_finiteDimensional _

theorem part_two (h : ∀ x : E, ∃ i j, fits (P i) (P j) x) :
    ∃ i j, ∀ x : E, fits (P i) (P j) x := by
  have := baire E
  have hU : ⋃ p : ℕ × ℕ, (S E P p.1 p.2 : Set E) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, j, hij⟩ := h x
    exact Set.mem_iUnion.mpr ⟨(i, j), (mem_S E P i j x).mpr hij⟩
  obtain ⟨p, hp⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun p : ℕ × ℕ => (S E P p.1 p.2 : Set E)) (fun p => closed_S E P p.1 p.2) hU
  have htop := Submodule.eq_top_of_nonempty_interior' (S E P p.1 p.2) hp
  refine ⟨p.1, p.2, fun x => (mem_S E P p.1 p.2 x).mp ?_⟩
  rw [htop]
  trivial

theorem part_three (hd : 2 < Module.finrank ℂ E) :
    Dense {x : E | ∀ i j, ¬ fits (P i) (P j) x} := by
  have := baire E
  have hset : {x : E | ∀ i j, ¬ fits (P i) (P j) x} =
      ⋂ p : ℕ × ℕ, (S E P p.1 p.2 : Set E)ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, SetLike.mem_coe, mem_S,
      Prod.forall]
  rw [hset]
  apply dense_iInter_of_isOpen
  · intro p
    exact (closed_S E P p.1 p.2).isOpen_compl
  · intro p
    rw [← interior_eq_empty_iff_dense_compl]
    by_contra hne
    have htop := Submodule.eq_top_of_nonempty_interior' (S E P p.1 p.2)
      (Set.nonempty_iff_ne_empty.mpr hne)
    have h2 := finrank_S E P p.1 p.2
    rw [htop, finrank_top] at h2
    omega

end E

end OMA.X243w3_326218

theorem OMA.solution : type_of% @OMA.S_mo_326218.main :=
  ⟨OMA.X243w3_326218.part_one, fun E _ P =>
    ⟨⟨OMA.X243w3_326218.part_two E P, fun ⟨i, j, h⟩ x => ⟨i, j, h x⟩⟩,
     OMA.X243w3_326218.part_three E P⟩⟩
