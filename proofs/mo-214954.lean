import OMAStatements.S_mo_214954
import Mathlib

open Classical Finset in
theorem fiber_card_aux {G : Type} [Group G] [Fintype G] [DecidableEq G] (d : ℕ) (g0 : G)
    (hg0 : orderOf g0 = d) :
    #{g : G | orderOf g = d ∧ Subgroup.zpowers g = Subgroup.zpowers g0} = Nat.totient d := by
  classical
  set H := Subgroup.zpowers g0 with hH
  have hcardH : Fintype.card H = d := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hg0]
  have htot := IsCyclic.card_orderOf_eq_totient (α := H) (d := d) (by rw [hcardH])
  rw [← htot]
  symm
  refine Finset.card_bij (fun a _ => (a : G)) ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    refine ⟨by rw [Subgroup.orderOf_coe, ha], ?_⟩
    apply Subgroup.eq_of_le_of_card_ge
    · exact (Subgroup.zpowers_le).2 a.2
    · rw [Nat.card_zpowers, Nat.card_zpowers, Subgroup.orderOf_coe, ha, hg0]
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg
    have hgH : g ∈ H := by rw [← hg.2]; exact Subgroup.mem_zpowers g
    refine ⟨⟨g, hgH⟩, ?_, rfl⟩
    exact Finset.mem_filter.2 ⟨mem_univ _, by rw [← Subgroup.orderOf_coe]; exact hg.1⟩

open Classical Finset in
theorem totient_dvd_aux {G : Type} [Group G] [Fintype G] [DecidableEq G] (d : ℕ) :
    ∃ x : ℕ, #{g : G | orderOf g = d} = x * Nat.totient d := by
  classical
  set S : Finset G := {g : G | orderOf g = d} with hS
  refine ⟨#(S.image (fun g => Subgroup.zpowers g)), ?_⟩
  rw [Finset.card_eq_sum_card_image (fun g => Subgroup.zpowers g) S, ← smul_eq_mul,
    ← Finset.sum_const]
  refine Finset.sum_congr rfl fun K hK => ?_
  obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.1 hK
  have hg0' : orderOf g0 = d := (Finset.mem_filter.1 hg0).2
  rw [← fiber_card_aux d g0 hg0']
  congr 1
  ext g
  simp [hS]

theorem OMA.solution : type_of% @OMA.S_mo_214954.main := by
  intro G _ _
  classical
  haveI := Fintype.ofFinite G
  have hc : ∀ d, Nat.card {g : G // orderOf g = d} = (Finset.univ.filter (fun g : G => orderOf g = d)).card := by
    intro d
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  choose x hx using fun d => totient_dvd_aux (G := G) d
  refine ⟨x, fun d _ => by rw [hc, hx], ?_⟩
  have hsum : ∑ d ∈ (Nat.card G).divisors, (Finset.univ.filter (fun g : G => orderOf g = d)).card
      = Nat.card G := by
    have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := (Nat.card G).divisors)
      (f := fun g : G => orderOf g)
      (fun g _ => Nat.mem_divisors.2 ⟨orderOf_dvd_natCard g, Nat.card_pos.ne'⟩)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at this
    exact this.symm
  exact (Finset.sum_congr rfl fun d _ => (hx d).symm).trans hsum
