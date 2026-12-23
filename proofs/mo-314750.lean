import OMAStatements.S_mo_314750

open OMA.S_mo_314750
open Matrix
open scoped BigOperators

namespace OMA.P_mo_314750

variable {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

lemma reindex_mem (e : α ≃ β) (A : Matrix α α ℂ) (h : A ∈ Matrix.specialUnitaryGroup α ℂ) :
    reindex e e A ∈ Matrix.specialUnitaryGroup β ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff] at h ⊢
  refine ⟨?_, by rw [det_reindex_self, h.2]⟩
  change reindexAlgEquiv ℂ ℂ e A * reindexAlgEquiv ℂ ℂ e (star A) = 1
  rw [← map_mul, h.1, map_one]

def block (e : α ⊕ γ ≃ β) : SU α →* SU β where
  toFun x := ⟨reindex e e (fromBlocks x.val 0 0 1), reindex_mem e _ (by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    have hx := (mem_unitaryGroup_iff.mp x.prop.1)
    refine ⟨?_, by rw [det_fromBlocks_zero₂₁, det_one, mul_one]; exact x.prop.2⟩
    rw [star_eq_conjTranspose, fromBlocks_conjTranspose]
    simp [fromBlocks_multiply, ← star_eq_conjTranspose, hx])⟩
  map_one' := by
    apply Subtype.ext
    change reindexAlgEquiv ℂ ℂ e (fromBlocks (1 : Matrix α α ℂ) 0 0 1) = 1
    rw [fromBlocks_one, map_one]
  map_mul' x y := by
    apply Subtype.ext
    change reindexAlgEquiv ℂ ℂ e (fromBlocks (x.val * y.val) 0 0 1) =
      reindexAlgEquiv ℂ ℂ e (fromBlocks x.val 0 0 1) *
      reindexAlgEquiv ℂ ℂ e (fromBlocks y.val 0 0 1)
    rw [← map_mul]
    simp [fromBlocks_multiply]

lemma block_entry (e : α ⊕ γ ≃ β) (x : SU α) (i j : α) :
    (block e x).val (e (.inl i)) (e (.inl j)) = x.val i j := by
  simp [block, reindex_apply, submatrix_apply]

lemma block_inj (e : α ⊕ γ ≃ β) : Function.Injective (block e) := by
  intro x y h
  apply Subtype.ext
  ext i j
  simpa only [block_entry] using congrArg (fun z : SU β => z.val (e (.inl i)) (e (.inl j))) h

lemma block_out (e : α ⊕ γ ≃ β) (x : SU α) (i : β)
    (hi : i ∉ Set.range (fun a : α => e (.inl a))) (j : β) :
    (block e x).val i j = (1 : Matrix β β ℂ) i j ∧
      (block e x).val j i = (1 : Matrix β β ℂ) j i := by
  obtain ⟨a | c, rfl⟩ := e.surjective i
  · exact (hi ⟨a, rfl⟩).elim
  obtain ⟨b | d, rfl⟩ := e.surjective j <;>
    simp [block, reindex_apply, submatrix_apply, Matrix.one_apply]

lemma noncomm (k : ℕ) (hk : 2 ≤ k) :
    ∃ a b : SU (Fin k), a * b ≠ b * a := by
  let A : SU (Fin 2) := ⟨!![Complex.I, 0; 0, -Complex.I], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, star_eq_conjTranspose, Complex.I_mul_I]
    · simp [det_fin_two, Complex.I_mul_I]⟩
  let B : SU (Fin 2) := ⟨!![0, 1; -1, 0], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, star_eq_conjTranspose]
    · simp [det_fin_two]⟩
  have hAB : A * B ≠ B * A := by
    intro h
    have h' := congrArg (fun x : SU (Fin 2) => x.val 0 1) h
    change (A.val * B.val) 0 1 = (B.val * A.val) 0 1 at h'
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h'
    have := congrArg Complex.im h'
    simp at this
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 + m := ⟨k - 2, by omega⟩
  let e : Fin 2 ⊕ Fin m ≃ Fin (2 + m) := finSumFinEquiv
  exact ⟨block e A, block e B, fun h => hAB (block_inj e (by simpa only [map_mul] using h))⟩

end OMA.P_mo_314750

open OMA.P_mo_314750

theorem OMA.solution : type_of% @OMA.S_mo_314750.main := by
  classical
  constructor
  · intro n hn
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : b ≠ a := by intro h; have := congrArg Fin.val h; simp [a, b] at this
    let u : Fin 2 → Qubits n := fun i q => if q = a then i else 0
    have hu : Function.Injective u := by
      intro i j h
      simpa [u] using congrFun h a
    let e := ((Equiv.ofInjective u hu).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range u))
    have he (i : Fin 2) : e (Sum.inl i) = u i := by simp [e]
    refine ⟨block e, block_inj e, ?_⟩
    intro x g h
    have hout (v : Qubits n) (hv : v b = 1) (w : Qubits n) :
        (localProduct g) v w = (1 : Matrix (Qubits n) (Qubits n) ℂ) v w ∧
        (localProduct g) w v = (1 : Matrix (Qubits n) (Qubits n) ℂ) w v := by
      rw [← h]
      apply block_out
      rintro ⟨i, hi⟩
      change e (Sum.inl i) = v at hi
      rw [he] at hi
      have := congrFun hi b
      simp [u, hab, hv] at this
    let v : Qubits n := fun _ => 1
    have hv : ∏ q, (g q).val 1 1 = 1 := by
      simpa [localProduct, v] using (hout v rfl v).1
    have hne (q : Fin n) : (g q).val 1 1 ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero) q (Finset.mem_univ q)
    have hoff (q : Fin n) : (g q).val 1 0 = 0 ∧ (g q).val 0 1 = 0 := by
      let w := Function.update v q 0
      have hw : w ≠ v := by intro h; have := congrFun h q; simp [w, v] at this
      have hh := hout v rfl w
      simp [Matrix.one_apply, hw, Ne.symm hw, localProduct, v] at hh
      constructor
      · obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hh.1
        by_cases hq : j = q
        · simpa [w, hq] using hj
        · exact (hne j (by simpa [w, Function.update_of_ne hq, v] using hj)).elim
      · obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hh.2
        by_cases hq : j = q
        · simpa [w, hq] using hj
        · exact (hne j (by simpa [w, Function.update_of_ne hq, v] using hj)).elim
    have hd (q : Fin n) : (g q).val 0 0 * (g q).val 1 1 = 1 := by
      have := (g q).prop.2
      change (g q).val.det = 1 at this
      simpa [det_fin_two, (hoff q).1, (hoff q).2] using this
    have hdiag (i : Fin 2) : (localProduct g) (u i) (u i) = 1 := by
      have h' := (hout (fun q => 1 - u i q) (by simp [u, hab]) (fun q => 1 - u i q)).1
      simp [localProduct, Matrix.one_apply] at h'
      have hh : ∏ q, (g q).val (u i q) (u i q) * (g q).val (1 - u i q) (1 - u i q) = 1 := by
        apply Finset.prod_eq_one
        intro q _
        generalize u i q = z
        fin_cases z <;> simp [hd, mul_comm]
      rw [Finset.prod_mul_distrib, h', mul_one] at hh
      exact hh
    have hx : x = 1 := by
      apply Subtype.ext
      ext i j
      change x.val i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      have hij := congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ => M (e (Sum.inl i)) (e (Sum.inl j))) h
      change (block e x).val (e (Sum.inl i)) (e (Sum.inl j)) =
        (localProduct g) (e (Sum.inl i)) (e (Sum.inl j)) at hij
      rw [block_entry, he, he] at hij
      rw [hij]
      by_cases hh : i = j
      · subst j
        simp [hdiag, Matrix.one_apply]
      · rw [Matrix.one_apply_ne hh]
        apply Finset.prod_eq_zero (Finset.mem_univ a)
        fin_cases i <;> fin_cases j <;> simp_all [u]
    simp [hx]
  · intro n hn ⟨k, f, hk, hf, h⟩
    have hs (x : SU (Fin k)) : ∃ t : ℂ, (f x).val = t • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
      interval_cases n
      · let i : Qubits 0 := fun q => Fin.elim0 q
        refine ⟨(f x).val i i, ?_⟩
        ext j l
        rw [Subsingleton.elim j i, Subsingleton.elim l i]
        simp [Matrix.one_apply]
      · let e : Qubits 1 ≃ Fin 2 := Equiv.funUnique _ _
        let g : SU (Fin 2) := ⟨reindex e e (f x).val, reindex_mem e _ (f x).prop⟩
        apply h x (fun _ => g)
        ext i j
        simp only [localProduct, Fin.prod_univ_one]
        change (f x).val i j = (f x).val (e.symm (i 0)) (e.symm (j 0))
        have hi : e i = i 0 := rfl
        have hj : e j = j 0 := rfl
        rw [← hi, ← hj, e.symm_apply_apply, e.symm_apply_apply]
    obtain ⟨a, b, hab⟩ := noncomm k hk
    obtain ⟨s, ha⟩ := hs a
    obtain ⟨t, hb⟩ := hs b
    apply hab
    apply hf
    rw [map_mul, map_mul]
    apply Subtype.ext
    change (f a).val * (f b).val = (f b).val * (f a).val
    rw [ha, hb]
    simp [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm s t]
