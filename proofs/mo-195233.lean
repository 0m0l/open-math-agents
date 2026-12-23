import OMAStatements.S_mo_195233
import Mathlib
-- Credit: @pankajarm

namespace OMA.X310w1C
open OMA.S_mo_195233 TrivSqZeroExt

lemma prod_tsze {R ι : Type*} [CommRing R] [DecidableEq ι] (s : Finset ι)
    (f : ι → TrivSqZeroExt R R) :
    (∏ i ∈ s, f i).fst = ∏ i ∈ s, (f i).fst ∧
    (∏ i ∈ s, f i).snd = ∑ r ∈ s, (∏ i ∈ s.erase r, (f i).fst) * (f r).snd := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨by rw [fst_mul, ih.1], ?_⟩
    rw [snd_mul, ih.1, ih.2, Finset.erase_insert ha, smul_eq_mul, op_smul_eq_mul,
      Finset.mul_sum]
    have : ∀ r ∈ s, (∏ i ∈ (insert a s).erase r, (f i).fst) * (f r).snd =
        (f a).fst * ((∏ i ∈ s.erase r, (f i).fst) * (f r).snd) := by
      intro r hr
      have hra : r ≠ a := fun h => ha (h ▸ hr)
      rw [Finset.erase_insert_of_ne (Ne.symm hra), Finset.prod_insert
        (fun h => ha (Finset.mem_of_mem_erase h))]
      ring
    rw [Finset.sum_congr rfl this]
    ring

lemma det_tsze {R : Type*} [CommRing R] {k : ℕ} (M : Matrix (Fin k) (Fin k) (TrivSqZeroExt R R)) :
    TrivSqZeroExt.fst M.det = (Matrix.of fun i j => TrivSqZeroExt.fst (M i j)).det ∧
    TrivSqZeroExt.snd M.det =
      ∑ r, ((Matrix.of fun i j => TrivSqZeroExt.fst (M i j)).updateRow r
        (fun j => TrivSqZeroExt.snd (M r j))).det := by
  set A : Matrix (Fin k) (Fin k) R := Matrix.of fun i j => TrivSqZeroExt.fst (M i j) with hA
  rw [← Matrix.det_transpose, Matrix.det_apply']
  constructor
  · rw [← Matrix.det_transpose A, Matrix.det_apply', fst_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [fst_mul, fst_intCast, (prod_tsze _ _).1]
    rfl
  · rw [snd_sum]
    simp_rw [← Matrix.det_transpose (A.updateRow _ _), Matrix.det_apply']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [snd_mul, fst_intCast, snd_intCast, (prod_tsze _ _).2, smul_eq_mul, op_smul_eq_mul,
      zero_mul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.transpose_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    simp only [Matrix.updateRow_self]
    have : ∏ x ∈ Finset.univ.erase r, A.updateRow r (fun j => TrivSqZeroExt.snd (M r j)) x (σ x) =
        ∏ x ∈ Finset.univ.erase r, A x (σ x) := by
      refine Finset.prod_congr rfl fun x hx => ?_
      rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hx)]
    rw [this]; simp only [hA, Matrix.of_apply]; ring

@[simp] lemma jp_fst {k : ℕ} (a b : Roots k) : TrivSqZeroExt.fst (jetPair (k := k) a b) = a := rfl
@[simp] lemma jp_snd {k : ℕ} (a b : Roots k) : TrivSqZeroExt.snd (jetPair (k := k) a b) = b := rfl

lemma jp_mul {k : ℕ} (a b c d : Roots k) :
    jetPair (k := k) a b * jetPair c d = jetPair (a * c) (a * d + b * c) := by
  apply TrivSqZeroExt.ext
  · rfl
  · show a • d + MulOpposite.op c • b = a * d + b * c
    rw [smul_eq_mul, op_smul_eq_mul]

lemma powA {k : ℕ} (x : Roots k) (n : ℕ) :
    jetPair (k := k) x (-x ^ 2 / 2) ^ n = jetPair (x ^ n) (-(n : Roots k) * x ^ (n + 1) / 2) := by
  induction n with
  | zero => apply TrivSqZeroExt.ext <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    apply TrivSqZeroExt.ext
    · simp [pow_succ]
    · simp only [jp_fst, jp_snd, snd_mul, fst_mul, smul_eq_mul, op_smul_eq_mul]
      push_cast; ring

lemma powB {k : ℕ} (x : Roots k) (n : ℕ) :
    jetPair (k := k) 1 (-x) ^ n = jetPair 1 (-(n : Roots k) * x) := by
  induction n with
  | zero => apply TrivSqZeroExt.ext <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    apply TrivSqZeroExt.ext
    · simp
    · simp only [jp_fst, jp_snd, snd_mul, fst_mul, smul_eq_mul, op_smul_eq_mul]
      push_cast; ring

noncomputable def amat {k : ℕ} (shape : Fin k → ℕ) : Matrix (Fin k) (Fin k) (Roots k) :=
  Matrix.of fun i j => root j ^ rowPower shape i

lemma entry {k : ℕ} (shape : Fin k → ℕ) (i j : Fin k) :
    (jetPair (k := k) (root j) (-root j ^ 2 / 2) ^ rowPower shape i *
      jetPair (k := k) 1 (-root j) ^ i.val *
      jetPair (k := k) 1 (((k - 1 : ℕ) : Roots k) * root j / 2)) =
    jetPair (root j ^ rowPower shape i)
      ((boxWeight shape i : Roots k) * root j ^ (rowPower shape i + 1)) := by
  rw [powA, powB, jp_mul, jp_mul]
  have hi : i.val ≤ k - 1 := by omega
  congr 1
  · ring
  · simp only [boxWeight, rowPower]
    push_cast [Nat.cast_sub hi]
    ring

lemma groth_eq {k : ℕ} (shape : Fin k → ℕ) :
    (grothJet shape).fst = alternant shape ∧
    (grothJet shape).snd = ∑ r, (boxWeight shape r : Roots k) * alternant (addBox shape r) := by
  have hm : (Matrix.of (fun i j : Fin k =>
    let x := root j
    jetPair (k := k) x (-x ^ 2 / 2) ^ rowPower shape i *
      jetPair (k := k) 1 (-x) ^ i.val *
      jetPair (k := k) 1 (((k - 1 : ℕ) : Roots k) * x / 2)) : Matrix (Fin k) (Fin k) (Jet k)) =
      Matrix.of (fun i j => jetPair (root j ^ rowPower shape i)
      ((boxWeight shape i : Roots k) * root j ^ (rowPower shape i + 1))) := by
    refine Matrix.ext fun i j => ?_
    exact entry shape i j
  have hg : grothJet shape = Matrix.det (Matrix.of (fun i j => jetPair (root j ^ rowPower shape i)
      ((boxWeight shape i : Roots k) * root j ^ (rowPower shape i + 1)))) := by
    rw [grothJet, hm]
  have hd := det_tsze (Matrix.of (fun i j => jetPair (k := k) (root j ^ rowPower shape i)
      ((boxWeight shape i : Roots k) * root j ^ (rowPower shape i + 1))))
  simp only [Matrix.of_apply, jp_fst, jp_snd] at hd
  rw [hg]
  refine ⟨hd.1, ?_⟩
  rw [hd.2]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hf : (fun j : Fin k => (boxWeight shape r : Roots k) * root j ^ (rowPower shape r + 1)) =
      (boxWeight shape r : Roots k) • (fun j : Fin k => root j ^ (rowPower shape r + 1)) := by
    funext j; simp
  rw [hf, Matrix.det_updateRow_smul, alternant]
  refine congrArg _ (congrArg Matrix.det ?_)
  refine Matrix.ext fun i j => ?_
  by_cases h : i = r
  · subst h
    simp [addBox, rowPower, Matrix.updateRow_self]
    ring_nf
  · simp [addBox, rowPower, Matrix.updateRow_ne h, h]

lemma alt_addBox_zero {k : ℕ} (shape : Fin k → ℕ) (r : Fin k) (hr : 0 < r.val)
    (h : shape ⟨r.val - 1, by omega⟩ = shape r) : alternant (addBox shape r) = 0 := by
  have hne : (⟨r.val - 1, by omega⟩ : Fin k) ≠ r := by
    intro e; have := congrArg Fin.val e; simp at this; omega
  apply Matrix.det_zero_of_row_eq hne
  funext j
  simp only [Matrix.of_apply, rowPower, addBox, hne, if_false, if_true, h]
  congr 1
  simp only [add_zero]
  omega

lemma groth0_snd {k : ℕ} : (grothJet (fun _ : Fin k => 0)).snd = 0 := by
  rw [(groth_eq _).2]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : r.val = 0
  · simp [boxWeight, hr]
  · rw [alt_addBox_zero _ r (by omega) rfl, mul_zero]

lemma chern_eq {k : ℕ} (shape : Fin k → ℕ) :
    (chernJet shape).fst = schur shape ∧
    (chernJet shape).snd = ∑ r, (boxWeight shape r : Roots k) * schur (addBox shape r) := by
  have h0 := (groth_eq (k := k) (fun _ => 0)).1
  constructor
  · rw [chernJet, fst_mul, fst_inv, (groth_eq _).1, h0, schur, div_eq_mul_inv]
  · rw [chernJet, snd_mul, snd_inv, fst_inv, groth0_snd, (groth_eq _).2, h0]
    simp only [smul_zero, neg_zero, op_smul_eq_mul, smul_eq_mul, zero_add, Finset.sum_mul]
    simp only [mul_zero, zero_mul, neg_zero, zero_add]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [schur, div_eq_mul_inv]; ring

lemma antitone_addBox {k : ℕ} (shape : Fin k → ℕ) (ha : Antitone shape) (r : Fin k)
    (hn : ¬ Antitone (addBox shape r)) :
    ∃ hr : 0 < r.val, shape ⟨r.val - 1, by omega⟩ = shape r := by
  by_contra hc
  apply hn
  intro a b hab
  simp only [addBox]
  by_cases hb : b = r
  · subst hb
    by_cases ha' : a = b
    · subst ha'; simp
    · have hlt : a.val < b.val := lt_of_le_of_ne hab (fun e => ha' (Fin.ext e))
      have h1 : shape b ≤ shape a := ha hab
      have h2 : shape ⟨b.val - 1, by omega⟩ ≤ shape a := ha (by simp [Fin.le_def]; omega)
      have h3 : shape b ≤ shape ⟨b.val - 1, by omega⟩ := ha (by simp [Fin.le_def])
      have h4 : shape ⟨b.val - 1, by omega⟩ ≠ shape b := fun e => hc ⟨by omega, e⟩
      simp [ha']
      omega
  · simp only [hb, if_false, add_zero]
    have := ha hab
    split_ifs <;> omega

theorem sol : type_of% @OMA.S_mo_195233.main := by
  intro k n _ shape ha hfit
  refine ⟨by rw [(chern_eq shape).1]; rfl, ?_⟩
  rw [(chern_eq shape).2, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← smul_eq_mul, map_ratCast_smul (outsideRectangle k n).mkQ (Roots k) ℚ, Rat.cast_id]
  split_ifs with hc
  · rfl
  · rw [not_and_or] at hc
    rcases hc with hc | hc
    · obtain ⟨hr, he⟩ := antitone_addBox shape ha r hc
      rw [schur, alt_addBox_zero shape r hr he, zero_div, map_zero, smul_zero]
    · by_cases hA : Antitone (addBox shape r)
      · have hm : schur (addBox shape r) ∈ outsideRectangle k n :=
          Submodule.subset_span ⟨addBox shape r, ⟨hA, hc⟩, rfl⟩
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hm, smul_zero]
      · obtain ⟨hr, he⟩ := antitone_addBox shape ha r hA
        rw [schur, alt_addBox_zero shape r hr he, zero_div, map_zero, smul_zero]

end OMA.X310w1C

theorem OMA.solution : type_of% @OMA.S_mo_195233.main := OMA.X310w1C.sol
