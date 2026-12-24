import OMAReductions.R_Erdos668_erdos_668_parts_i_R1

-- Step Erdos668.erdos_668.parts.i.R1.H1
-- Credit: @xor2k

open Filter Erdos90
open scoped EuclideanGeometry Classical

private lemma dist_out_eq_of_mk {a b : ℝ²} :
    dist (s(a, b) : Sym2 ℝ²).out.1 (s(a, b) : Sym2 ℝ²).out.2 = dist a b := by
  have hmk : s((s(a, b) : Sym2 ℝ²).out.1, (s(a, b) : Sym2 ℝ²).out.2) = s(a, b) :=
    Quot.out_eq s(a, b)
  rcases Sym2.eq_iff.mp hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

private lemma card_offDiag_dist_eq_two_mul (s : Finset ℝ²) :
    (s.offDiag.filter (fun p => dist p.1 p.2 = 1)).card = 2 * unitDistNum s := by
  set O := s.offDiag.filter (fun p => dist p.1 p.2 = 1)
  set U := s.sym2.filter (fun e => dist e.out.1 e.out.2 = 1)
  have hmaps : ∀ p ∈ O, (s(p.1, p.2) : Sym2 ℝ²) ∈ U := by
    intro p hp
    obtain ⟨hoff, hdist⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2, _⟩ := Finset.mem_offDiag.mp hoff
    refine Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hp1, hp2⟩, ?_⟩
    rw [dist_out_eq_of_mk]
    exact hdist
  have hfiber : ∀ e ∈ U, (O.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
    intro e he
    obtain ⟨hes, hdist⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      rw [dist_out_eq_of_mk] at hdist
      obtain ⟨ha, hb⟩ := Finset.mk_mem_sym2_iff.mp hes
      have hab : a ≠ b := by
        intro h; subst h; rw [dist_self] at hdist; norm_num at hdist
      have hset : O.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [O, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, hxy⟩
          exact hxy
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨ha, hb, hab⟩, hdist⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨⟨hb, ha, hab.symm⟩, by rw [dist_comm]; exact hdist⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset]
      exact Finset.card_pair (fun h => hab (Prod.mk.inj h).1)
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun p : ℝ² × ℝ² => s(p.1, p.2))
    (s := O) (t := U) hmaps
  rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

theorem OMA.solution : OMA.R_Erdos668_erdos_668_parts_i_R1.H1 := by
  intro h m
  filter_upwards [h m] with n ⟨A, hA, hincong⟩
  refine ⟨A, fun i => ?_, hincong⟩
  obtain ⟨hcard, _, hmax⟩ := hA i
  refine ⟨hcard, ?_⟩
  have hgreat : IsGreatest (unitDistanceCounts n) (unitDistNum (A i)) := by
    refine ⟨⟨A i, hcard, rfl⟩, ?_⟩
    rintro _ ⟨B, hB, rfl⟩
    have hle := hmax B hB
    rw [card_offDiag_dist_eq_two_mul B, card_offDiag_dist_eq_two_mul (A i)] at hle
    omega
  exact hgreat.csSup_eq.symm
