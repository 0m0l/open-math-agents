import OMAStatements.S_mo_124640

-- Gregory Fairweather | AI-assisted proof
-- Catalogue statement by jh005479-sudo | https://lefttosolve.com/p/mo-124640
-- Prior proof by jh005479-sudo, using the same minimum principle and Poisson equation:
-- https://github.com/jh005479-sudo/open-math-agents/blob/215a633fa2f79279df121c6b5f253e9bb870e9b8/proofs/mo-124640.lean
-- Source question: https://mathoverflow.net/questions/124640

namespace FairweatherWalk
open OMA.S_mo_124640
open Matrix
variable {n k : ℕ}

def act (p : Equiv.Perm (Fin (n+1))) (a : State n k) : State n k :=
  ⟨a.val.map p.toEmbedding, (Finset.card_map _).trans a.property⟩

theorem propagate (F : State n k → Prop)
    (h : ∀ a, F a → ∀ i, F (step i a)) (s t : State n k) (hs : F s) : F t := by
  let e : {x // x ∈ s.val} ≃ {x // x ∈ t.val} :=
    Fintype.equivOfCardEq (by simp [s.property,t.property])
  have he : act e.extendSubtype s = t := by
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact e.extendSubtype_mem a ha
    · exact le_of_eq (t.property.trans (act e.extendSubtype s).property.symm)
  have hm : e.extendSubtype ∈ Submonoid.closure
      (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top _
  have hh : ∀ a, F a → F (act e.extendSubtype a) := by
    generalize e.extendSubtype = p at hm ⊢
    induction hm using Submonoid.closure_induction with
    | mem p hp =>
      obtain ⟨i,rfl⟩ := hp
      exact fun a ha => h a ha i
    | one =>
      intro a ha
      have ho : act 1 a = a := by
        apply Subtype.ext
        ext x
        simp [act]
        rfl
      rwa [ho]
    | mul p q _ _ hp hq =>
      intro a ha
      have hm' : act (p*q) a = act p (act q a) := by
        apply Subtype.ext
        simp only [act, Finset.map_map]
        rfl
      rw [hm']
      exact hp _ (hq a ha)
  exact he ▸ hh s hs

theorem row (t : State n k) (u : State n k → ℝ) (x : State n k) :
    (ground t *ᵥ u) x = if x=t then u x else
      (n : ℝ)*u x - ∑ i : Fin n, u (step i x) := by
  by_cases hx : x=t
  · simp [ground, mulVec, dotProduct, hx, ite_mul]
  · simp only [ground, mulVec, dotProduct, of_apply, ite_eq_right hx, sub_mul,
      Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin n)))]
    simp [ite_mul]

theorem nonneg (t : State n k) (u : State n k → ℝ)
    (h : ∀ x, 0 ≤ (ground t *ᵥ u) x) (s : State n k) : 0 ≤ u s := by
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ u ⟨s, Finset.mem_univ _⟩
  have le : ∀ x, u a ≤ u x := fun x => ha x (Finset.mem_univ _)
  by_contra! hs
  have ht := h t
  rw [FairweatherWalk.row, ite_eq_left rfl] at ht
  have neg := lt_of_le_of_lt (le s) hs
  have closed : ∀ x, u x = u a → ∀ i, u (step i x) = u a := by
    intro x hx i
    have ne : x ≠ t := by intro he; rw [he] at hx; linarith
    have hx' := h x
    rw [FairweatherWalk.row, ite_eq_right ne, hx] at hx'
    by_contra hne
    have hh : (∑ _j : Fin n, u a) < ∑ j : Fin n, u (step j x) :=
      Finset.sum_lt_sum (fun j _ => le _) ⟨i,Finset.mem_univ _,lt_of_le_of_ne (le _) (Ne.symm hne)⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    linarith
  have hta := propagate (fun x => u x = u a) closed a t rfl
  linarith

end FairweatherWalk

open FairweatherWalk OMA.S_mo_124640 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_124640.main := by
  intro n k hn s t
  have hd : (ground t).det ≠ 0 := by
    intro h
    obtain ⟨v,hv,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    apply hv
    funext x
    have hp := nonneg t v (by simp [h0]) x
    have hm := nonneg t (-v) (by simp [Matrix.mulVec_neg,h0]) x
    simp only [Pi.neg_apply,Pi.zero_apply] at *
    linarith
  refine ⟨hd, ?_⟩
  let u := (ground t).det⁻¹ • (ground t).cramer (load t)
  have hu : ground t *ᵥ u = load t := by
    simp only [u, Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ hd]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu0 : ∀ x, 0 ≤ u x := nonneg t u (by rw [hu]; intro x; unfold load; split <;> positivity)
  have hn0 : ∀ j x, 0 ≤ survival t j x := by
    intro j
    induction j with
    | zero => intro x; simp [survival]; split <;> simp
    | succ j ih =>
      intro x
      rw [survival]
      split
      · exact le_rfl
      · exact div_nonneg (Finset.sum_nonneg fun i _ => ih _) hn'.le
  have formula (x) (hx : x ≠ t) : u x = 1 + (∑ i : Fin n, u (step i x)) / n := by
    have h := congrFun hu x
    rw [FairweatherWalk.row, ite_eq_right hx,load, ite_eq_right hx] at h
    field_simp
    linarith
  have bound : ∀ m x, (∑ j ∈ Finset.range m, survival t j x) ≤ u x := by
    intro m
    induction m with
    | zero => simpa using hu0
    | succ m ih =>
      intro x
      rw [Finset.sum_range_succ']
      by_cases hx : x=t
      · simp [survival,hx,hu0]
      · simp only [survival, ite_eq_right hx, ← Finset.sum_div]
        rw [Finset.sum_comm, formula x hx, add_comm]
        exact add_le_add le_rfl (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ih _) hn'.le)
  have sm (x) : Summable (fun j => survival t j x) :=
    summable_of_sum_range_le (fun j => hn0 j x) (fun m => bound m x)
  let v := fun x => ∑' j, survival t j x
  have hv : ground t *ᵥ v = load t := by
    funext x
    rw [FairweatherWalk.row,load]
    by_cases hx : x=t
    · have z : ∀ j, survival t j t = 0 := by intro j; cases j <;> simp [survival]
      simp [hx,v,z]
    rw [ite_eq_right hx,ite_eq_right hx]
    have h : v x = 1 + (∑ i : Fin n, v (step i x)) / n := by
      unfold v
      rw [(sm x).tsum_eq_zero_add]
      simp only [survival, ite_eq_right hx]
      rw [tsum_div_const, Summable.tsum_finsetSum (fun i _ => sm (step i x))]
    rw [h]
    field_simp
    ring
  have he : v = u := Matrix.mulVec_injective_of_det_ne_zero hd (hv.trans hu.symm)
  have he' : v s = ((ground t).updateCol s (load t)).det / (ground t).det := by
    rw [he, div_eq_inv_mul]
    simp [u,Matrix.cramer_apply]
  rw [← he']
  exact (sm s).hasSum
