import OMAStatements.S_mo_353925

open OMA.S_mo_353925
open MvPolynomial

namespace OMA.P_mo_353925

theorem finite_tests {V I : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (F : I → Submodule ℂ V) (T : Submodule ℂ V)
    (h : ∀ x, (∀ i, x ∈ F i) → x ∈ T) (S : Submodule ℂ V) :
    ∃ s : Finset I, s.card ≤ Module.finrank ℂ S ∧
      ∀ x ∈ S, (∀ i ∈ s, x ∈ F i) → x ∈ T := by
  classical
  suffices aux : ∀ k (S : Submodule ℂ V), Module.finrank ℂ S = k →
      ∃ s : Finset I, s.card ≤ k ∧ ∀ x ∈ S, (∀ i ∈ s, x ∈ F i) → x ∈ T by
    exact aux _ S rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hk
    by_cases hST : S ≤ T
    · exact ⟨∅, Nat.zero_le _, fun x hx _ => hST hx⟩
    · have hex : ∃ x ∈ S, x ∉ T := by
        by_contra! hn
        exact hST (fun {x} hx => hn x hx)
      obtain ⟨x, hxS, hxT⟩ := hex
      obtain ⟨i, hi⟩ := not_forall.mp (fun hall => hxT (h x hall))
      have hlt : S ⊓ F i < S := by
        refine lt_of_le_not_ge inf_le_left ?_
        exact fun hle => hi (hle hxS).2
      have hdim := Submodule.finrank_lt_finrank_of_lt hlt
      rw [hk] at hdim
      obtain ⟨s, hs, ht⟩ := ih _ hdim _ rfl
      refine ⟨insert i s, (Finset.card_insert_le i s).trans (by omega), ?_⟩
      intro y hy hytests
      exact ht y ⟨hy, hytests i (Finset.mem_insert_self _ _)⟩
        (fun j hj => hytests j (Finset.mem_insert_of_mem hj))

theorem conormal_eq_zeroLocus {n : ℕ} {U : Type} (Y : U → Mat n) :
    conormal Y = zeroLocus ℂ (J Y) := by
  rw [J, zeroLocus_span]
  ext z
  change (∀ u, (∑ i, ∑ j, z (Sum.inr i) * Y u i j * z (Sum.inl j)) = 0) ↔
    ∀ p ∈ Set.range (fun u => moment (Y u)), aeval z p = 0
  have heval (u : U) : aeval z (moment (Y u)) =
      ∑ i, ∑ j, z (Sum.inr i) * Y u i j * z (Sum.inl j) := by
    simp [moment, map_sum, map_mul, aeval_X, aeval_C]
  constructor
  · rintro h _ ⟨u, rfl⟩
    rw [heval]
    exact h u
  · intro h u
    rw [← heval]
    exact h _ ⟨u, rfl⟩

theorem all_tests {n : ℕ} {G U : Type} [Group G] (R : G → Mat n) (Y : U → Mat n)
    (p : P n) :
    (∀ i, p ∈ test R Y i) ↔ (∀ g, p ∈ fixed R Y g) ∧ p ∈ (J Y).radical := by
  have hrad : p ∈ (J Y).radical ↔ ∀ z : ↥(conormal Y), aeval z.val p = 0 := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (J Y),
      ← conormal_eq_zeroLocus Y, mem_vanishingIdeal_iff]
    exact ⟨fun h z => h z.val z.property, fun h z hz => h ⟨z, hz⟩⟩
  constructor
  · intro h
    exact ⟨fun g => h (.inl g), hrad.mpr (fun z => h (.inr z))⟩
  · rintro ⟨hg, hp⟩ (g | z)
    · exact hg g
    · exact hrad.mp hp z

theorem reduced_iff_all_tests {n : ℕ} {G U : Type} [Group G]
    (R : G → Mat n) (Y : U → Mat n) :
    IsReduced (reduction R Y) ↔ ∀ p, (∀ i, p ∈ test R Y i) → p ∈ J Y := by
  have hzero (p : P n) : proj Y p = 0 ↔ p ∈ J Y := Ideal.Quotient.eq_zero_iff_mem
  rw [isReduced_iff]
  constructor
  · intro h p hp
    obtain ⟨hg, hrad⟩ := (all_tests R Y p).mp hp
    obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hrad
    have hm : proj Y p ∈ reduction R Y :=
      Subalgebra.mem_map.mpr ⟨p, Algebra.mem_iInf.mpr hg, rfl⟩
    let q : reduction R Y := ⟨proj Y p, hm⟩
    have hq : IsNilpotent q := by
      refine ⟨k, Subtype.ext ?_⟩
      change (proj Y p) ^ k = 0
      rw [← map_pow]
      exact (hzero (p ^ k)).mpr hk
    exact (hzero p).mp (congrArg Subtype.val (h q hq))
  · intro h q hq
    obtain ⟨p, hp, heq⟩ := Subalgebra.mem_map.mp q.property
    obtain ⟨k, hk⟩ := hq
    have hk' : (q.val : P n ⧸ J Y) ^ k = 0 := congrArg Subtype.val hk
    have hrad : p ∈ (J Y).radical := by
      refine Ideal.mem_radical_iff.mpr ⟨k, (hzero (p ^ k)).mp ?_⟩
      rw [map_pow, heq]
      exact hk'
    have hpJ := h p ((all_tests R Y p).mpr ⟨Algebra.mem_iInf.mp hp, hrad⟩)
    exact Subtype.ext (heq.symm.trans ((hzero p).mpr hpJ))

end OMA.P_mo_353925

open OMA.P_mo_353925

theorem OMA.solution : type_of% @OMA.S_mo_353925.main := by
  intro n G U _ R Y
  rw [reduced_iff_all_tests]
  constructor
  · intro h d
    let D := restrictTotalDegree (Coord n) ℂ d
    let F := fun i => (test R Y i).comap D.subtype
    let T := (J Y).restrictScalars ℂ |>.comap D.subtype
    have hD (x : D) (hx : ∀ i, x ∈ F i) : x ∈ T := h x.val hx
    obtain ⟨s, hs, ht⟩ := finite_tests F T hD (⊤ : Submodule ℂ D)
    rw [finrank_top] at hs
    refine ⟨s, hs, fun p hp hps => ?_⟩
    let x : D := ⟨p, (mem_restrictTotalDegree (Coord n) d p).mpr hp⟩
    exact ht x Submodule.mem_top hps
  · intro h p hp
    obtain ⟨s, _, hs⟩ := h p.totalDegree
    exact hs p le_rfl (fun i _ => hp i)
