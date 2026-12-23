import OMAStatements.S_mo_208081
import Mathlib

namespace OMA.S_mo_208081.Pf

open MvPolynomial

variable {k : Type} [Field k] {n : ℕ}

lemma restrict_hom (j : Fin n) {p : MvPolynomial (Fin n) k} {a : ℕ} (hp : p.IsHomogeneous a) :
    (restrict j p).IsHomogeneous a := by
  have := hp.aeval (fun i => if i = j then (0 : MvPolynomial (Fin n) k) else X i) (n := 1)
    (fun i => by
      split_ifs
      · exact isHomogeneous_zero _ _ _
      · exact isHomogeneous_X _ _)
  rw [one_mul] at this
  exact this

lemma restrict_of_mod (j : Fin n) (r : MvPolynomial (Fin n) k)
    (hr : ∀ s, coeff s r ≠ 0 → s j = 0) : restrict j r = r := by
  have h2 : (bind₁ (X : Fin n → MvPolynomial (Fin n) k)) r = r := by simp
  conv_rhs => rw [← h2]
  unfold restrict
  refine hom_congr_vars (f₁ := (bind₁ (fun i => if i = j then 0 else X i)).toRingHom)
    (f₂ := (bind₁ (X : Fin n → MvPolynomial (Fin n) k)).toRingHom) ?_ ?_ rfl
  · ext c : 1
    simp
  · intro i hi _
    have hij : i ≠ j := by
      rintro rfl
      rw [mem_vars_iff_mem_support] at hi
      obtain ⟨s, hs, his⟩ := hi
      rw [mem_support_iff] at hs
      have := hr s hs
      rw [Finsupp.mem_support_iff] at his
      exact his this
    simp [hij]

lemma decomp (j : Fin n) {f : MvPolynomial (Fin n) k} {d : ℕ} (hf : f.IsHomogeneous d) :
    ∃ g : MvPolynomial (Fin n) k, g.IsHomogeneous (d - 1) ∧ f = restrict j f + X j * g := by
  set g := f.divMonomial (Finsupp.single j 1)
  set r := f.modMonomial (Finsupp.single j 1)
  have h1 : X j * g + r = f := divMonomial_add_modMonomial_single f j
  have hr : restrict j r = r := by
    apply restrict_of_mod
    intro s hs
    by_contra hne
    apply hs
    apply coeff_modMonomial_of_le
    rw [Finsupp.single_le_iff]
    omega
  refine ⟨g, ?_, ?_⟩
  · intro s hs
    have := hf hs
    simp only [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one] at this
    show (Finsupp.weight 1) s = d - 1
    omega
  · have : restrict j f = r := by
      rw [← h1, restrict, map_add, map_mul, bind₁_X_right, if_pos rfl, zero_mul, zero_add]
      exact hr
    rw [this, add_comm]
    exact h1.symm

lemma rep_restrict (j : Fin n) {f : MvPolynomial (Fin n) k} {h : ℕ} (H : IsRep f h) :
    IsRep (restrict j f) h := by
  obtain ⟨u, v, hu, hv, hf⟩ := H
  refine ⟨fun i => restrict j (u i), fun i => restrict j (v i), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨a, ha, hu'⟩ := hu i
    exact ⟨a, ha, restrict_hom j hu'⟩
  · intro i
    obtain ⟨a, ha, hu'⟩ := hv i
    exact ⟨a, ha, restrict_hom j hu'⟩
  · rw [hf, restrict, map_sum]
    simp only [map_mul]
    rfl

lemma rep_succ (j : Fin n) {f : MvPolynomial (Fin n) k} {d h : ℕ} (hf : f.IsHomogeneous d)
    (hd : 2 ≤ d) (H : IsRep (restrict j f) h) : IsRep f (h + 1) := by
  obtain ⟨g, hg, hfg⟩ := decomp j hf
  obtain ⟨u, v, hu, hv, hf'⟩ := H
  refine ⟨Fin.cons (X j) u, Fin.cons g v, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨1, le_rfl, isHomogeneous_X _ _⟩
    · simpa using hu i
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨d - 1, by omega, hg⟩
    · simpa using hv i
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← hf', add_comm]
    exact hfg

noncomputable def R (m : ℕ) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  bind₁ (fun i : Fin n => if i.val < m then 0 else X i)

lemma R_hom (m : ℕ) {p : MvPolynomial (Fin n) k} {a : ℕ} (hp : p.IsHomogeneous a) :
    (R m p).IsHomogeneous a := by
  have := hp.aeval (fun i : Fin n => if i.val < m then (0 : MvPolynomial (Fin n) k) else X i)
    (n := 1)
    (fun i => by
      split_ifs
      · exact isHomogeneous_zero _ _ _
      · exact isHomogeneous_X _ _)
  rw [one_mul] at this
  exact this

lemma R_succ (m : ℕ) (hm : m < n) (p : MvPolynomial (Fin n) k) :
    restrict ⟨m, hm⟩ (R m p) = R (m + 1) p := by
  unfold restrict R
  rw [bind₁_bind₁]
  congr 2
  funext i
  by_cases h1 : i.val < m
  · have h2 : i.val < m + 1 := by omega
    simp [h1, h2]
  · by_cases h3 : i.val = m
    · have h2 : i.val < m + 1 := by omega
      have h4 : i = ⟨m, hm⟩ := Fin.ext h3
      simp [h1, h2, h4]
    · have h2 : ¬ i.val < m + 1 := by omega
      have h4 : i ≠ ⟨m, hm⟩ := fun h => h3 (by rw [h])
      simp [h1, h2, h4]

lemma R_zero (p : MvPolynomial (Fin n) k) : R 0 p = p := by
  unfold R
  simp

lemma R_n {p : MvPolynomial (Fin n) k} {d : ℕ} (hp : p.IsHomogeneous d) (hd : 1 ≤ d) :
    R n p = 0 := by
  unfold R
  have : (fun i : Fin n => if i.val < n then (0 : MvPolynomial (Fin n) k) else X i) =
      fun _ => 0 := by
    funext i
    simp [i.isLt]
  rw [this]
  change aeval (fun _ => (0 : MvPolynomial (Fin n) k)) p = 0
  rw [aeval_zero']
  have : constantCoeff p = 0 := by
    rw [constantCoeff_eq]
    apply hp.coeff_eq_zero
    simp
    omega
  rw [this, map_zero]

lemma rep_all {f : MvPolynomial (Fin n) k} {d : ℕ} (hf : f.IsHomogeneous d) (hd : 2 ≤ d) :
    IsRep f n := by
  have key : ∀ t, t ≤ n → IsRep (R (n - t) f) t := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [Nat.sub_zero, R_n hf (by omega)]
      exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
    | succ t ih =>
      intro ht
      have hlt : n - (t + 1) < n := by omega
      apply rep_succ ⟨n - (t + 1), hlt⟩ (R_hom _ hf) hd
      rw [R_succ _ hlt]
      have : n - (t + 1) + 1 = n - t := by omega
      rw [this]
      exact ih (by omega)
  have := key n le_rfl
  rwa [Nat.sub_self, R_zero] at this

end OMA.S_mo_208081.Pf

open OMA.S_mo_208081 OMA.S_mo_208081.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_208081.main := by
  intro k _ n f d hd hf j
  have hA : IsRep f n := rep_all hf hd
  have hB : IsRep (restrict j f) n := rep_restrict j hA
  have hf0 : IsRep f (schmidtRank f) := Nat.sInf_mem (s := {h | IsRep f h}) ⟨n, hA⟩
  have hr0 : IsRep (restrict j f) (schmidtRank (restrict j f)) := Nat.sInf_mem (s := {h | IsRep (restrict j f) h}) ⟨n, hB⟩
  refine ⟨?_, ?_, Nat.sInf_le hA⟩
  · have : schmidtRank f ≤ schmidtRank (restrict j f) + 1 :=
      Nat.sInf_le (rep_succ j hf hd hr0)
    omega
  · exact Nat.sInf_le (rep_restrict j hf0)
