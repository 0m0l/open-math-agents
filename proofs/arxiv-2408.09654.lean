import OMAStatements.S_arxiv_2408_09654
import Mathlib
open Matroid OMA.S_arxiv_2408_09654
private noncomputable def M : Matroid (Fin 2) := Matroid.ofExistsFiniteIsBase Set.univ (fun B => ∃ e, B = {e}) (by exact ⟨{0},⟨0,rfl⟩,Set.finite_singleton _⟩) (by
  rintro B C ⟨b,rfl⟩ ⟨c,rfl⟩ e he
  obtain rfl := he.1
  refine ⟨c, ?_, c, ?_⟩ <;> simp_all [ne_comm]) (by simp)
private lemma single (e : Fin 2) : M.IsBase {e} := ⟨e,rfl⟩
private lemma mlp : M.Loopless := by
  rw [loopless_iff_forall_isNonloop]
  intro e he
  exact (single e).indep.isNonloop
private lemma nc : ¬ ∃ e, M.IsColoop e := by
  rintro ⟨e, he⟩
  have hm := he.mem_of_isBase (single (e+1))
  fin_cases e <;> revert hm <;> decide
private lemma rk : rank M = 1 := by simp [rank, ← (single 0).encard_eq_eRank]
private lemma gr : M.E = Set.univ := rfl
private lemma allfl : flats M = {∅,Finset.univ} := by
  classical
  ext S
  simp [flats, ground, gr]
  constructor
  · intro hf
    by_cases hh : S.Nonempty
    · right
      obtain ⟨e,he⟩ := hh
      have hh := (single e).closure_eq
      have hh' := M.closure_subset_closure (Set.singleton_subset_iff.mpr he)
      rw [hh,hf.closure] at hh'
      simpa [gr, Finset.eq_univ_iff_forall] using hh'
    · simp_all
  · rintro (rfl|rfl)
    · rw [isFlat_iff_closure_eq]
      simp only [Finset.coe_empty]
      rw [M.closure_empty]
      exact mlp.loops_eq_empty
    · simpa [← gr] using M.ground_isFlat
private lemma md : M.eRank.toNat = 1 := rk
private lemma emptyNe : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
private lemma resU : M ↾ Set.univ = M := by rw [← gr]; simp
private lemma chr : characteristic M = Polynomial.X - 1 := by
  classical
  have ps : (Finset.univ : Finset (Fin 2)).powerset = {∅,{0},{1},Finset.univ} := by decide
  have er (e : Fin 2) : M.eRk {e} = 1 := by simpa using (single e).indep.eRk_eq_encard
  unfold characteristic
  simp [ground, gr, ps, Finset.sum_insert, rk, er, md, Polynomial.monomial_zero_left, Polynomial.X, show ({0} : Finset (Fin 2)) ≠ {1} by decide, show ({0} : Finset (Fin 2)) ≠ Finset.univ by decide, show ({1} : Finset (Fin 2)) ≠ Finset.univ by decide, emptyNe, sub_eq_add_neg]

private lemma kl : kazhdanLusztig M = 1 := by
  classical
  simp [kazhdanLusztig, rk, kazhdanLusztigAux, allfl, Finset.filter_insert, Finset.filter_singleton, Finset.univ_nonempty, resU, chr, Polynomial.coeff_one]
private lemma hc : M ／ Set.univ = emptyOn (Fin 2) := by
  apply ground_eq_empty_iff.mp
  simp
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2408_09654.main) := by
  intro h
  apply nc
  apply (h 2 M mlp).2.mp
  simp [microlocalMultiplicity, allfl, rk, Finset.sum_insert, emptyNe, resU, chr, md, kl, hc]
  norm_num [kazhdanLusztig, rank, kazhdanLusztigAux, characteristic, ground]
