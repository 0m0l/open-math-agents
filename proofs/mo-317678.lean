import OMAStatements.S_mo_317678
import Mathlib

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups commutatorElement


namespace OMA.Aux317678
open OMA.S_mo_317678 Polynomial


section QS
variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι] [Fintype ι]

lemma comm_tv {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a : F) :
    ⁅(transvection hij a : SpecialLinearGroup ι F), transvection hjk (1 : F)⁆ =
      transvection hik a := by
  rw [commutatorElement_def, transvection_inv, transvection_inv]
  exact Subtype.ext <| by
    simp [transvection_coe, mul_add, add_mul, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hij.symm,
      single_mul_single_of_ne _ _ _ _ hjk.symm, single_mul_single_of_ne _ _ _ _ hik.symm,
      single_mul_single_of_ne _ _ _ _ hjk, single_mul_single_of_ne _ _ _ _ hij,
      single_mul_single_of_ne _ _ _ _ hik, add_assoc]
    simp only [← single_neg]
    abel

lemma w_coe {i j : ι} (hij : i ≠ j) (a : F) (ha : a ≠ 0) :
    ((transvection hij a * transvection hij.symm (-a⁻¹) * transvection hij a :
      SpecialLinearGroup ι F) : Matrix ι ι F) =
      1 - single i i 1 - single j j 1 + single i j a + single j i (-a⁻¹) := by
  simp [transvection_coe, mul_add, add_mul, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hij.symm, single_mul_single_of_ne _ _ _ _ hij, ha]
  simp only [← single_neg]
  abel

lemma w_mul_w {i j : ι} (hij : i ≠ j) (a : F) (ha : a ≠ 0) :
    (1 - single i i 1 - single j j 1 + single i j a + single j i (-a⁻¹) : Matrix ι ι F) *
      (1 - single i i 1 - single j j 1 + single i j (-1) + single j i (-(-1 : F)⁻¹)) =
      diagonal (fun k ↦ if k = i then a else if k = j then a⁻¹ else 1) := by
  simp [mul_add, add_mul, mul_sub, sub_mul, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hij.symm, single_mul_single_of_ne _ _ _ _ hij, ha]
  ext k l
  simp only [Matrix.sub_apply, Matrix.add_apply, single_apply, one_apply, diagonal_apply]
  by_cases h1 : k = l
  · subst h1
    by_cases h2 : k = i
    · subst h2; simp [hij, Ne.symm hij]
    · by_cases h3 : k = j
      · subst h3; simp [h2, Ne.symm h2]
      · simp [h2, h3, Ne.symm h2, Ne.symm h3]
  · simp only [h1, if_false]
    by_cases h2 : i = k <;> by_cases h3 : j = k <;> simp_all

lemma diag2n_eq {i j : ι} (hij : i ≠ j) (a : F) (ha : a ≠ 0) :
    diag2n hij a ha = (transvection hij a * transvection hij.symm (-a⁻¹) * transvection hij a) *
      (transvection hij (-1) * transvection hij.symm (-(-1 : F)⁻¹) * transvection hij (-1)) := by
  have H : ((transvection hij a * transvection hij.symm (-a⁻¹) * transvection hij a :
      SpecialLinearGroup ι F) : Matrix ι ι F) *
      ((transvection hij (-1) * transvection hij.symm (-(-1 : F)⁻¹) * transvection hij (-1) :
      SpecialLinearGroup ι F) : Matrix ι ι F) =
      ((diag2n hij a ha : SpecialLinearGroup ι F) : Matrix ι ι F) := by
    rw [w_coe hij a ha, w_coe hij (-1) (by simp), w_mul_w hij a ha, diag2n_coe]
  exact Subtype.ext H.symm

lemma mem_of_tv [Nontrivial ι] (H : Subgroup (SpecialLinearGroup ι F))
    (hT : ∀ (i j : ι) (hij : i ≠ j) (a : F), transvection hij a ∈ H)
    (M : SpecialLinearGroup ι F) : M ∈ H := by
  refine diagonal_transvection_induction' (· ∈ H) M (fun i j hij c hc => ?_) hT
    (fun A B hA hB => mul_mem hA hB)
  rw [diag2n_eq hij c hc]
  exact mul_mem (mul_mem (mul_mem (hT _ _ _ _) (hT _ _ _ _)) (hT _ _ _ _))
    (mul_mem (mul_mem (hT _ _ _ _) (hT _ _ _ _)) (hT _ _ _ _))

lemma exists_third (h3 : 3 ≤ Fintype.card ι) (i k : ι) : ∃ j : ι, j ≠ i ∧ j ≠ k := by
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset ι) ⊆ {i, k} := by
    intro j _
    by_cases hj : j = i
    · simp [hj]
    · simp [hcon j hj]
  have := Finset.card_le_card hsub
  have h2 : ({i, k} : Finset ι).card ≤ 2 := Finset.card_le_two
  simp only [Finset.card_univ] at this
  omega

lemma tv_mem_comm (h3 : 3 ≤ Fintype.card ι) (i k : ι) (hik : i ≠ k) (a : F) :
    transvection hik a ∈ commutator (SpecialLinearGroup ι F) := by
  obtain ⟨j, hji, hjk⟩ := exists_third h3 i k
  rw [← comm_tv (Ne.symm hji) hjk hik a]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma nontriv_of_three (h3 : 3 ≤ Fintype.card ι) : Nontrivial ι :=
  Fintype.one_lt_card_iff_nontrivial.1 (by omega)

lemma SL_perfect (h3 : 3 ≤ Fintype.card ι) : commutator (SpecialLinearGroup ι F) = ⊤ := by
  haveI := nontriv_of_three h3
  exact eq_top_iff.2 fun M _ => mem_of_tv _ (fun i k hik a => tv_mem_comm h3 i k hik a) M

lemma PSL_perfect (h3 : 3 ≤ Fintype.card ι) :
    commutator (Matrix.ProjectiveSpecialLinearGroup ι F) = ⊤ := by
  have : Group.IsPerfect (SpecialLinearGroup ι F) := ⟨SL_perfect h3⟩
  have : Group.IsPerfect (Matrix.ProjectiveSpecialLinearGroup ι F) := inferInstance
  exact this.commutator_eq_top

open scoped LinearAlgebra.Projectivization

lemma iSup_lineStab (h3 : 3 ≤ Fintype.card ι) :
    (⨆ p : ℙ F (ι → F), lineStab p.submodule) =
      (⊤ : Subgroup (SpecialLinearGroup ι F)) := by
  haveI := nontriv_of_three h3
  refine eq_top_iff.2 fun M _ => mem_of_tv _ (fun i j hij a => ?_) M
  have hmem := SL2Gen.transvection_mem_lineStab (F := F) hij a
  rw [← Projectivization.submodule_mk (K := F) _ (Pi.single_ne_zero_iff.2 one_ne_zero)] at hmem
  exact Subgroup.mem_iSup_of_mem _ hmem

noncomputable abbrev PSLIwasawa (h3 : 3 ≤ Fintype.card ι) : MulAction.IwasawaStructure
    (Matrix.ProjectiveSpecialLinearGroup ι F) (ℙ F (ι → F)) where
  T := PSL.iwasawaT
  is_comm p := by
    have hSL : IsMulCommutative (lineStab (F := F) (ι := ι) p.submodule) := by
      rw [← Projectivization.mk_rep p, Projectivization.submodule_mk]
      exact lineStab_isMulCommutative_of_span p.rep p.rep_nonzero
    exact Subgroup.map_isMulCommutative _ _
  is_conj g p := by
    obtain ⟨g_SL, rfl⟩ := QuotientGroup.mk_surjective g
    rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
    change Subgroup.map _ _ = _
    rw [PSL.smul_submodule, Matrix.SpecialLinearGroup.lineStab_smul,
      PSL.iwasawaT_map_conj]
  is_generator := by
    have step1 : iSup (PSL.iwasawaT (F := F) (ι := ι)) =
        Subgroup.map (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup ι F)))
          (⨆ p : ℙ F (ι → F), lineStab (F := F) (ι := ι) p.submodule) := by
      rw [Subgroup.map_iSup]
    rw [step1, iSup_lineStab h3]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)

theorem PSL_simple (h3 : 3 ≤ Fintype.card ι) :
    IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup ι F) := by
  haveI := nontriv_of_three h3
  exact MulAction.IwasawaStructure.isSimpleGroup (PSL_perfect h3) (PSLIwasawa h3) inferInstance

lemma comm_central_left {G : Type*} [Group G] (a y z : G) (hz : z ∈ Subgroup.center G) :
    ⁅a * z, y⁆ = ⁅a, y⁆ := by
  have h : z * y * z⁻¹ = y := by
    rw [← (Subgroup.mem_center_iff.1 hz y)]; group
  calc ⁅a * z, y⁆ = a * (z * y * z⁻¹) * a⁻¹ * y⁻¹ := by rw [commutatorElement_def]; group
    _ = ⁅a, y⁆ := by rw [h, commutatorElement_def]

lemma comm_central_right {G : Type*} [Group G] (x b w : G) (hw : w ∈ Subgroup.center G) :
    ⁅x, b * w⁆ = ⁅x, b⁆ := by
  have h : w * x⁻¹ * w⁻¹ = x⁻¹ := by
    rw [← (Subgroup.mem_center_iff.1 hw x⁻¹)]; group
  calc ⁅x, b * w⁆ = x * b * (w * x⁻¹ * w⁻¹) * b⁻¹ := by rw [commutatorElement_def]; group
    _ = ⁅x, b⁆ := by rw [h, commutatorElement_def]

/-- Every normal subgroup of `SL(ι, F)` (with at least three indices) is central or everything. -/
theorem normal_central_or_top (h3 : 3 ≤ Fintype.card ι) (N : Subgroup (SpecialLinearGroup ι F))
    [hN : N.Normal] : N ≤ Subgroup.center _ ∨ N = ⊤ := by
  haveI := PSL_simple (F := F) h3
  set π := QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup ι F))
  have hn : (N.map π).Normal := Subgroup.Normal.map hN π (QuotientGroup.mk'_surjective _)
  rcases hn.eq_bot_or_eq_top with h | h
  · left
    intro x hx
    have : π x ∈ N.map π := Subgroup.mem_map_of_mem _ hx
    rw [h, Subgroup.mem_bot] at this
    exact (QuotientGroup.eq_one_iff x).1 this
  · right
    have key : ∀ x : SpecialLinearGroup ι F, ∃ n ∈ N, ∃ z ∈ Subgroup.center _, x = n * z := by
      intro x
      have hx : π x ∈ N.map π := by rw [h]; exact Subgroup.mem_top _
      obtain ⟨n, hn, hnx⟩ := hx
      refine ⟨n, hn, n⁻¹ * x, ?_, by group⟩
      have : π n = π x := hnx
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at this
      exact this
    rw [eq_top_iff, ← SL_perfect (F := F) h3]
    rw [commutator, Subgroup.commutator_le]
    intro x _ y _
    obtain ⟨n, hn, z, hz, rfl⟩ := key x
    obtain ⟨n', hn', z', hz', rfl⟩ := key y
    rw [comm_central_left _ _ _ hz, comm_central_right _ _ _ hz', commutatorElement_def]
    exact N.mul_mem (N.mul_mem (N.mul_mem hn hn') (N.inv_mem hn)) (N.inv_mem hn')
end QS


section Rep
variable {F : Type*} [Field F]

lemma pk_pos (k : ℕ) : 0 < 3 ^ k := by positivity

def fmod (k n : ℕ) : Fin (3 ^ k) := ⟨n % 3 ^ k, Nat.mod_lt _ (pk_pos k)⟩

/-- `T k A` applies the matrix `A` to every block of `3 ^ k` consecutive entries. -/
def T (k : ℕ) (A : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F) (v : ℕ → F) : ℕ → F :=
  fun n => ∑ j : Fin (3 ^ k), A (fmod k n) j * v (j + 3 ^ k * (n / 3 ^ k))

lemma fmod_add (k : ℕ) (j : Fin (3 ^ k)) (q : ℕ) : fmod k (j + 3 ^ k * q) = j := by
  ext; simp [fmod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]

lemma div_add' (k : ℕ) (j : Fin (3 ^ k)) (q : ℕ) : ((j : ℕ) + 3 ^ k * q) / 3 ^ k = q := by
  rw [Nat.add_mul_div_left _ _ (pk_pos k), Nat.div_eq_of_lt j.2, zero_add]

lemma T_mul (k : ℕ) (A B : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F) (v : ℕ → F) :
    T k (A * B) v = T k A (T k B v) := by
  funext n
  simp only [T, fmod_add, div_add', Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

lemma T_one (k : ℕ) (v : ℕ → F) : T k 1 v = v := by
  funext n
  simp only [T, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  congr 1
  simp only [fmod]
  exact Nat.mod_add_div n (3 ^ k)

lemma T_smul (k : ℕ) (A : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F) (c : F) (v : ℕ → F) :
    T k A (fun n => c * v n) = fun n => c * T k A v n := by
  funext n; simp only [T, Finset.mul_sum]; congr 1; funext j; ring

lemma T_single (k : ℕ) (A : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F) (i j : Fin (3 ^ k)) :
    T k A (Pi.single (j : ℕ) 1) i = A i j := by
  have h1 : fmod k i = i := by ext; simp [fmod, Nat.mod_eq_of_lt i.2]
  have h2 : (i : ℕ) / 3 ^ k = 0 := Nat.div_eq_of_lt i.2
  simp only [T, h1, h2, mul_zero, add_zero, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The block representation of `SL(3^k, F)` by permutations of `ℕ → F`. -/
def ρ (k : ℕ) : Matrix.SpecialLinearGroup (Fin (3 ^ k)) F →* Equiv.Perm (ℕ → F) where
  toFun A :=
    { toFun := T k (A : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F)
      invFun := T k ((A⁻¹ : Matrix.SpecialLinearGroup (Fin (3 ^ k)) F) : Matrix _ _ F)
      left_inv := fun v => by
        have h : ((A⁻¹ : Matrix.SpecialLinearGroup (Fin (3 ^ k)) F) :
            Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F) * (A : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F) = 1 :=
          congrArg Subtype.val (inv_mul_cancel A)
        rw [← T_mul, h, T_one]
      right_inv := fun v => by
        have h : (A : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F) *
            ((A⁻¹ : Matrix.SpecialLinearGroup (Fin (3 ^ k)) F) :
            Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F) = 1 :=
          congrArg Subtype.val (mul_inv_cancel A)
        rw [← T_mul, h, T_one] }
  map_one' := by ext v n; simp [T_one]
  map_mul' A B := by ext v n; simp [T_mul]

lemma ρ_apply (k : ℕ) (A : Matrix.SpecialLinearGroup (Fin (3 ^ k)) F) (v : ℕ → F) :
    ρ k A v = T k (A : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F) v := rfl

lemma ρ_injective (k : ℕ) : Function.Injective (ρ (F := F) k) := by
  intro A B h
  ext i j
  have := congrArg (fun g : Equiv.Perm (ℕ → F) => g (Pi.single (j : ℕ) 1) i) h
  simpa [ρ_apply, T_single] using this

def eqv (k : ℕ) : Fin (3 ^ k) × Fin 3 ≃ Fin (3 ^ (k + 1)) where
  toFun p := ⟨p.1 + 3 ^ k * p.2, by
    have h1 := p.1.2; have h2 := p.2.2; rw [pow_succ]; nlinarith⟩
  invFun r := (⟨r % 3 ^ k, Nat.mod_lt _ (pk_pos k)⟩, ⟨r / 3 ^ k, by
    rw [Nat.div_lt_iff_lt_mul (pk_pos k)]
    have h1 : (r : ℕ) < 3 ^ k * 3 := lt_of_lt_of_eq r.2 (pow_succ 3 k)
    linarith⟩)
  left_inv p := by
    ext
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.2]
    · simp [Nat.add_mul_div_left _ _ (pk_pos k), Nat.div_eq_of_lt p.1.2]
  right_inv r := by ext; simp [Nat.mod_add_div]

lemma eqv_val (k : ℕ) (p : Fin (3 ^ k) × Fin 3) : ((eqv k p : Fin _) : ℕ) = p.1 + 3 ^ k * p.2 := rfl

lemma eqv_symm_fst (k : ℕ) (r : Fin (3 ^ (k + 1))) : ((eqv k).symm r).1 = fmod k r := rfl

lemma eqv_symm_snd_val (k : ℕ) (r : Fin (3 ^ (k + 1))) : (((eqv k).symm r).2 : ℕ) = r / 3 ^ k := rfl

/-- Three copies of `A` on the diagonal, as a matrix of size `3^(k+1)`. -/
def blk (k : ℕ) (A : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F) :
    Matrix (Fin (3 ^ (k + 1))) (Fin (3 ^ (k + 1))) F :=
  Matrix.reindex (eqv k) (eqv k) (Matrix.blockDiagonal (fun _ : Fin 3 => A))

lemma blk_det (k : ℕ) (A : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F) : (blk k A).det = A.det ^ 3 := by
  simp [blk, Matrix.det_blockDiagonal, Finset.prod_const]

def liftSL (k : ℕ) (A : Matrix.SpecialLinearGroup (Fin (3 ^ k)) F) :
    Matrix.SpecialLinearGroup (Fin (3 ^ (k + 1))) F :=
  ⟨blk k A, by rw [blk_det, A.2, one_pow]⟩

lemma div_split (k n : ℕ) :
    3 ^ k * (n / 3 ^ k) = 3 ^ k * (n % 3 ^ (k + 1) / 3 ^ k) + 3 ^ (k + 1) * (n / 3 ^ (k + 1)) := by
  have hn := Nat.div_add_mod n (3 ^ (k + 1))
  set q := n / 3 ^ (k + 1)
  set r := n % 3 ^ (k + 1)
  have e : n = 3 ^ k * (3 * q) + r := by rw [← hn, pow_succ]; ring
  have e2 : n / 3 ^ k = 3 * q + r / 3 ^ k := by rw [e, Nat.mul_add_div (pk_pos k)]
  rw [e2, pow_succ]; ring

lemma ρ_lift (k : ℕ) (A : Matrix.SpecialLinearGroup (Fin (3 ^ k)) F) :
    ρ (k + 1) (liftSL k A) = ρ k A := by
  ext v n
  rw [ρ_apply, ρ_apply]
  show T (k + 1) (blk k (A : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F)) v n =
    T k (A : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F) v n
  simp only [T, blk]
  rw [← Equiv.sum_comp (eqv k), Fintype.sum_prod_type]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.blockDiagonal_apply]
  have hf : fmod k (fmod (k + 1) n) = fmod k n := by
    ext; simp [fmod, Nat.mod_mod_of_dvd n (pow_dvd_pow 3 (Nat.le_succ k))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_eq_single (((eqv k).symm (fmod (k + 1) n)).2)]
  · simp only [if_true, eqv_symm_fst, hf]
    congr 2
    rw [eqv_val, eqv_symm_snd_val]
    show (j : ℕ) + 3 ^ k * (n % 3 ^ (k + 1) / 3 ^ k) + 3 ^ (k + 1) * (n / 3 ^ (k + 1)) =
      (j : ℕ) + 3 ^ k * (n / 3 ^ k)
    rw [div_split k n]; ring
  · intro t _ ht
    rw [if_neg (Ne.symm ht), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma range_le_succ (k : ℕ) : (ρ (F := F) k).range ≤ (ρ (F := F) (k + 1)).range := by
  rintro _ ⟨A, rfl⟩
  exact ⟨liftSL k A, ρ_lift k A⟩

lemma range_mono : Monotone (fun k => (ρ (F := F) k).range) :=
  monotone_nat_of_le_succ range_le_succ

/-- The union of the nested images. -/
def Gs : Subgroup (Equiv.Perm (ℕ → F)) := ⨆ k, (ρ (F := F) k).range

lemma mem_Gs {g : Equiv.Perm (ℕ → F)} : g ∈ (Gs (F := F)) ↔ ∃ k, g ∈ (ρ (F := F) k).range :=
  Subgroup.mem_iSup_of_directed range_mono.directed_le

lemma mem_Gs_ge {g : Equiv.Perm (ℕ → F)} (hg : g ∈ (Gs (F := F))) (k₀ : ℕ) :
    ∃ k, k₀ ≤ k ∧ ∃ A, ρ (F := F) k A = g := by
  obtain ⟨k, hk⟩ := mem_Gs.1 hg
  obtain ⟨A, hA⟩ := range_mono (le_max_left k k₀) hk
  exact ⟨max k k₀, le_max_right _ _, A, hA⟩

lemma ρ_mem (k : ℕ) (A : Matrix.SpecialLinearGroup (Fin (3 ^ k)) F) : ρ k A ∈ (Gs (F := F)) :=
  mem_Gs.2 ⟨k, A, rfl⟩

/-- `ρ k` with values in the subgroup. -/
def ρG (k : ℕ) : Matrix.SpecialLinearGroup (Fin (3 ^ k)) F →* Gs (F := F) :=
  (ρ k).codRestrict _ (ρ_mem k)

lemma ρG_coe (k : ℕ) (A : Matrix.SpecialLinearGroup (Fin (3 ^ k)) F) : ((ρG k A : Gs (F := F)) :
    Equiv.Perm (ℕ → F)) = ρ k A := rfl

lemma ρG_injective (k : ℕ) : Function.Injective (ρG (F := F) k) := by
  intro A B h
  exact ρ_injective k (congrArg Subtype.val h)

end Rep

section Center
variable {F : Type*} [Field F]

/-- Multiplication by a nonzero scalar, as a permutation of `ℕ → F`. -/
def sc (ζ : F) (hζ : ζ ≠ 0) : Equiv.Perm (ℕ → F) where
  toFun v n := ζ * v n
  invFun v n := ζ⁻¹ * v n
  left_inv v := by funext n; simp [hζ]
  right_inv v := by funext n; simp [hζ]

lemma sc_apply (ζ : F) (hζ : ζ ≠ 0) (v : ℕ → F) (n : ℕ) : sc ζ hζ v n = ζ * v n := rfl

lemma sc_inj {ζ η : F} {hζ : ζ ≠ 0} {hη : η ≠ 0} (h : sc ζ hζ = sc η hη) : ζ = η := by
  have := congrArg (fun g : Equiv.Perm (ℕ → F) => g (fun _ => 1) 0) h
  simpa [sc_apply] using this

lemma T_smulA (k : ℕ) (c : F) (A : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F) (v : ℕ → F) :
    T k (c • A) v = fun n => c * T k A v n := by
  funext n; simp only [T, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma ne_zero_of_pow {ζ : F} {k : ℕ} (h : ζ ^ (3 ^ k) = 1) : ζ ≠ 0 := by
  rintro rfl
  rw [zero_pow (pow_ne_zero k (by norm_num))] at h
  exact zero_ne_one h

def scalarSL (k : ℕ) (ζ : F) (h : ζ ^ (3 ^ k) = 1) : Matrix.SpecialLinearGroup (Fin (3 ^ k)) F :=
  ⟨Matrix.scalar (Fin (3 ^ k)) ζ, by simp [Matrix.scalar_apply, Matrix.det_diagonal, h]⟩

lemma ρ_scalar (k : ℕ) (ζ : F) (h : ζ ^ (3 ^ k) = 1) :
    ρ k (scalarSL k ζ h) = sc ζ (ne_zero_of_pow h) := by
  ext v n
  rw [ρ_apply, sc_apply]
  show T k (Matrix.scalar (Fin (3 ^ k)) ζ) v n = ζ * v n
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, T_smulA, T_one]

lemma sc_comm (ζ : F) (hζ : ζ ≠ 0) (k : ℕ) (A : Matrix.SpecialLinearGroup (Fin (3 ^ k)) F) :
    sc ζ hζ * ρ k A = ρ k A * sc ζ hζ := by
  ext v n
  simp only [Equiv.Perm.mul_apply, sc_apply, ρ_apply]
  have := congrFun (T_smul k (A : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F) ζ v) n
  have e : (sc ζ hζ v) = fun n => ζ * v n := rfl
  rw [e, this]

lemma sc_mem (k : ℕ) (ζ : F) (h : ζ ^ (3 ^ k) = 1) : sc ζ (ne_zero_of_pow h) ∈ (Gs (F := F)) := by
  rw [← ρ_scalar k ζ h]; exact ρ_mem _ _

lemma sc_central (ζ : F) (hζ : ζ ≠ 0) (hmem : sc ζ hζ ∈ (Gs (F := F))) :
    (⟨sc ζ hζ, hmem⟩ : Gs (F := F)) ∈ Subgroup.center (Gs (F := F)) := by
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨k, A, hA⟩ := mem_Gs.1 g.2
  apply Subtype.ext
  show (g : Equiv.Perm (ℕ → F)) * sc ζ hζ = sc ζ hζ * g
  rw [← hA, sc_comm]

lemma center_char (z : Gs (F := F)) (hz : z ∈ Subgroup.center (Gs (F := F))) :
    ∃ k : ℕ, ∃ ζ : F, ∃ h : ζ ^ (3 ^ k) = 1, (z : Equiv.Perm (ℕ → F)) = sc ζ (ne_zero_of_pow h) := by
  obtain ⟨k, -, A, hA⟩ := mem_Gs_ge z.2 0
  have hzA : z = ρG k A := Subtype.ext hA.symm
  have hA' : A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin (3 ^ k)) F) := by
    rw [Subgroup.mem_center_iff]
    intro B
    apply ρG_injective k
    rw [map_mul, map_mul, ← hzA]
    exact (Subgroup.mem_center_iff.1 hz (ρG k B))
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA'
  rw [Fintype.card_fin] at hr
  refine ⟨k, r, hr, ?_⟩
  have : A = scalarSL k r hr := Subtype.ext hrA.symm
  rw [← hA, this, ρ_scalar]

end Center



section Pruefer
variable {F : Type*} [Field F] [IsAlgClosed F]

lemma exists_prim_cube (h3 : (3 : F) ≠ 0) : ∃ ε : F, ε ^ 3 = 1 ∧ ε ≠ 1 := by
  have hdeg : (X ^ 2 + X + 1 : F[X]).degree ≠ 0 := by
    rw [show (X ^ 2 + X + 1 : F[X]).degree = 2 by compute_degree!]; norm_num
  obtain ⟨ε, hε⟩ := IsAlgClosed.exists_root _ hdeg
  have h2 : ε ^ 2 + ε + 1 = 0 := by simpa using hε
  refine ⟨ε, ?_, ?_⟩
  · have : ε ^ 3 = (ε - 1) * (ε ^ 2 + ε + 1) + 1 := by ring
    rw [this, h2, mul_zero, zero_add]
  · rintro rfl
    apply h3
    have : (1 : F) ^ 2 + 1 + 1 = 3 := by norm_num
    rw [← this]; exact h2

noncomputable def cr (x : F) : F :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq x (by norm_num : 0 < 3))

lemma cr_pow (x : F) : cr x ^ 3 = x :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x (by norm_num : 0 < 3))

/-- A compatible tower of roots: `tw ε (k+1) ^ 3 = tw ε k`, `tw ε 1 = ε`. -/
noncomputable def tw (ε : F) : ℕ → F
  | 0 => 1
  | k + 1 => cr^[k] ε

lemma tw_one (ε : F) : tw ε 1 = ε := rfl

lemma tw_succ_pow (ε : F) (hε : ε ^ 3 = 1) (k : ℕ) : tw ε (k + 1) ^ 3 = tw ε k := by
  cases k with
  | zero => exact hε
  | succ k =>
    show (cr^[k + 1] ε) ^ 3 = cr^[k] ε
    rw [Function.iterate_succ_apply', cr_pow]

lemma tw_pow_pow (ε : F) (hε : ε ^ 3 = 1) (k j : ℕ) : tw ε (k + j) ^ (3 ^ j) = tw ε k := by
  induction j with
  | zero => simp
  | succ j ih => rw [← add_assoc, pow_succ', pow_mul, tw_succ_pow ε hε, ih]

lemma tw_pow_self (ε : F) (hε : ε ^ 3 = 1) (k : ℕ) : tw ε k ^ (3 ^ k) = 1 := by
  have := tw_pow_pow ε hε 0 k
  rw [zero_add] at this
  rw [this]; rfl

lemma tw_ne_zero (ε : F) (hε : ε ^ 3 = 1) (k : ℕ) : tw ε k ≠ 0 := by
  intro h
  have := tw_pow_self ε hε k
  rw [h, zero_pow (pow_ne_zero k (by norm_num))] at this
  exact zero_ne_one this

lemma orderOf_tw (ε : F) (hε : ε ^ 3 = 1) (hε1 : ε ≠ 1) (k : ℕ) : orderOf (tw ε k) = 3 ^ k := by
  cases k with
  | zero => simp [tw]
  | succ n =>
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    apply orderOf_eq_prime_pow
    · rw [show n + 1 = 1 + n by ring, tw_pow_pow ε hε 1 n, tw_one]; exact hε1
    · exact tw_pow_self ε hε (n + 1)

noncomputable def E (ε : F) (L : ℕ) (m : ℤ) : F := tw ε L ^ m

lemma E_ne_zero (ε : F) (hε : ε ^ 3 = 1) (L : ℕ) (m : ℤ) : E ε L m ≠ 0 :=
  zpow_ne_zero _ (tw_ne_zero ε hε L)

lemma E_level (ε : F) (hε : ε ^ 3 = 1) (L j : ℕ) (m : ℤ) :
    E ε (L + j) (3 ^ j * m) = E ε L m := by
  unfold E
  rw [_root_.zpow_mul, show ((3 : ℤ) ^ j) = ((3 ^ j : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    tw_pow_pow ε hε]

lemma E_period (ε : F) (hε : ε ^ 3 = 1) (L : ℕ) (m t : ℤ) :
    E ε L (m + 3 ^ L * t) = E ε L m := by
  unfold E
  rw [zpow_add₀ (tw_ne_zero ε hε L), _root_.zpow_mul,
    show ((3 : ℤ) ^ L) = ((3 ^ L : ℕ) : ℤ) by push_cast; ring, zpow_natCast, tw_pow_self ε hε,
    _root_.one_zpow, mul_one]

lemma E_add (ε : F) (hε : ε ^ 3 = 1) (L : ℕ) (m m' : ℤ) :
    E ε L (m + m') = E ε L m * E ε L m' := by
  unfold E; rw [zpow_add₀ (tw_ne_zero ε hε L)]

lemma E_eq (ε : F) (hε : ε ^ 3 = 1) {L L' : ℕ} {m m' t : ℤ}
    (h : m * 3 ^ L' = m' * 3 ^ L + t * 3 ^ (L + L')) : E ε L m = E ε L' m' := by
  have e1 : E ε L m = E ε (L + L') (3 ^ L' * m) := (E_level ε hε L L' m).symm
  have e2 : E ε L' m' = E ε (L + L') (3 ^ L * m') := by
    rw [add_comm L L']; exact (E_level ε hε L' L m').symm
  rw [e1, e2, show (3 : ℤ) ^ L' * m = 3 ^ L * m' + 3 ^ (L + L') * t by linear_combination h,
    E_period ε hε]

abbrev qc (q : ℚ) : AddCircle (1 : ℚ) := (q : AddCircle (1 : ℚ))

lemma qc_eq_iff (a b : ℚ) : qc a = qc b ↔ ∃ t : ℤ, a = b + t := by
  constructor
  · intro h
    have h' : qc (a - b) = 0 := by rw [qc, AddCircle.coe_sub]; exact sub_eq_zero.2 h
    obtain ⟨t, ht⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 h'
    exact ⟨t, by simp at ht; linarith⟩
  · rintro ⟨t, rfl⟩
    rw [qc, qc, AddCircle.coe_add]
    have : ((t : ℚ) : AddCircle (1 : ℚ)) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℚ)).2 ⟨t, by simp⟩
    rw [this, add_zero]

lemma pr_rep (x : AddCircle (1 : ℚ)) (hx : x ∈ pruefer 3) :
    ∃ L : ℕ, ∃ m : ℤ, x = qc ((m : ℚ) / 3 ^ L) := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hn' : qc ((3 ^ n : ℕ) • q) = 0 := by rw [qc, AddCircle.coe_nsmul]; exact hn
  obtain ⟨t, ht⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ)).1 hn'
  refine ⟨n, t, ?_⟩
  have h3 : (3 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have : q = (t : ℚ) / 3 ^ n := by
    rw [eq_div_iff h3]; simp [nsmul_eq_mul] at ht; linarith
  rw [this]

lemma rep_eq (ε : F) (hε : ε ^ 3 = 1) {L L' : ℕ} {m m' : ℤ}
    (h : qc ((m : ℚ) / 3 ^ L) = qc ((m' : ℚ) / 3 ^ L')) : E ε L m = E ε L' m' := by
  obtain ⟨t, ht⟩ := (qc_eq_iff _ _).1 h
  apply E_eq ε hε (t := t)
  have h3 : (3 : ℚ) ^ L ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3' : (3 : ℚ) ^ L' ≠ 0 := pow_ne_zero _ (by norm_num)
  have : (m : ℚ) * 3 ^ L' = m' * 3 ^ L + t * 3 ^ (L + L') := by
    field_simp at ht; rw [pow_add]; linear_combination ht
  exact_mod_cast this

/-- The identification of `pruefer 3` with the `3`-power roots of unity. -/
noncomputable def θ (ε : F) (x : pruefer 3) : F :=
  E ε (Classical.choose (pr_rep x.1 x.2)) (Classical.choose (Classical.choose_spec (pr_rep x.1 x.2)))

lemma θ_spec (ε : F) (hε : ε ^ 3 = 1) (x : pruefer 3) {L : ℕ} {m : ℤ}
    (hx : (x : AddCircle (1 : ℚ)) = qc ((m : ℚ) / 3 ^ L)) : θ ε x = E ε L m := by
  have hc := Classical.choose_spec (Classical.choose_spec (pr_rep x.1 x.2))
  exact rep_eq ε hε (hc.symm.trans hx)

lemma θ_add (ε : F) (hε : ε ^ 3 = 1) (x y : pruefer 3) : θ ε (x + y) = θ ε x * θ ε y := by
  obtain ⟨L, m, hx⟩ := pr_rep x.1 x.2
  obtain ⟨L', m', hy⟩ := pr_rep y.1 y.2
  have hxy : ((x + y : pruefer 3) : AddCircle (1 : ℚ)) =
      qc (((m * 3 ^ L' + m' * 3 ^ L : ℤ) : ℚ) / 3 ^ (L + L')) := by
    rw [AddSubgroup.coe_add, hx, hy, qc, qc, qc, ← AddCircle.coe_add]
    congr 1
    have h3 : (3 : ℚ) ^ L ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3' : (3 : ℚ) ^ L' ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast; rw [pow_add]; field_simp
  rw [θ_spec ε hε _ hxy, θ_spec ε hε _ hx, θ_spec ε hε _ hy, E_add ε hε,
    show (3 : ℤ) ^ L = 3 ^ L * 1 by ring]
  rw [mul_comm m, mul_comm m', ← E_level ε hε L L' m, ← E_level ε hε L' L m', add_comm L' L, mul_one]

lemma θ_ne_zero (ε : F) (hε : ε ^ 3 = 1) (x : pruefer 3) : θ ε x ≠ 0 := E_ne_zero ε hε _ _

lemma θ_pow (ε : F) (hε : ε ^ 3 = 1) (x : pruefer 3) : ∃ k : ℕ, θ ε x ^ (3 ^ k) = 1 := by
  obtain ⟨L, m, hx⟩ := pr_rep x.1 x.2
  refine ⟨L, ?_⟩
  rw [θ_spec ε hε x hx, E, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
    tw_pow_self ε hε, _root_.one_zpow]

lemma θ_eq_one (ε : F) (hε : ε ^ 3 = 1) (hε1 : ε ≠ 1) (x : pruefer 3) (h : θ ε x = 1) : x = 0 := by
  obtain ⟨L, m, hx⟩ := pr_rep x.1 x.2
  rw [θ_spec ε hε x hx, E] at h
  haveI : NeZero (3 ^ L) := ⟨pow_ne_zero _ (by norm_num)⟩
  have hp : IsPrimitiveRoot (tw ε L) (3 ^ L) := by
    rw [← orderOf_tw ε hε hε1 L]; exact IsPrimitiveRoot.orderOf _
  have hd := (hp.zpow_eq_one_iff_dvd m).1 h
  push_cast at hd
  obtain ⟨t, rfl⟩ := hd
  apply Subtype.ext
  rw [hx, AddSubgroup.coe_zero, qc]
  apply (AddCircle.coe_eq_zero_iff (1 : ℚ)).2
  refine ⟨t, ?_⟩
  have h3 : (3 : ℚ) ^ L ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [zsmul_eq_mul, mul_one]; push_cast; field_simp

lemma θ_surj (ε : F) (hε : ε ^ 3 = 1) (hε1 : ε ≠ 1) (k : ℕ) (ζ : F) (hζ : ζ ^ (3 ^ k) = 1) :
    ∃ x : pruefer 3, θ ε x = ζ := by
  have : NeZero (3 ^ k) := ⟨pow_ne_zero _ (by norm_num)⟩
  have hp : IsPrimitiveRoot (tw ε k) (3 ^ k) := by
    rw [← orderOf_tw ε hε hε1 k]; exact IsPrimitiveRoot.orderOf _
  obtain ⟨i, -, hi⟩ := hp.eq_pow_of_pow_eq_one hζ
  have hmem : qc (((i : ℤ) : ℚ) / 3 ^ k) ∈ pruefer 3 := by
    refine ⟨k, ?_⟩
    rw [qc, ← AddCircle.coe_nsmul]
    apply (AddCircle.coe_eq_zero_iff (1 : ℚ)).2
    refine ⟨i, ?_⟩
    have h3 : (3 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    simp [nsmul_eq_mul]; field_simp
  refine ⟨⟨_, hmem⟩, ?_⟩
  rw [θ_spec ε hε ⟨_, hmem⟩ rfl, E, zpow_natCast, hi]

end Pruefer

section Frob
variable {F : Type*} [Field F]

/-- Apply a field automorphism entrywise. -/
def Φ (σ : F ≃+* F) : Equiv.Perm (ℕ → F) where
  toFun v n := σ (v n)
  invFun v n := σ.symm (v n)
  left_inv v := by funext n; simp
  right_inv v := by funext n; simp

lemma Φ_inv (σ : F ≃+* F) : (Φ σ)⁻¹ = Φ σ.symm := by
  ext v n; rfl

lemma Φ_conj (σ : F ≃+* F) (k : ℕ) (A : Matrix.SpecialLinearGroup (Fin (3 ^ k)) F) :
    Φ σ * ρ k A * (Φ σ)⁻¹ = ρ k (Matrix.SpecialLinearGroup.map (σ : F →+* F) A) := by
  ext v n
  rw [Φ_inv]
  simp only [Equiv.Perm.mul_apply, ρ_apply]
  show σ (T k (A : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F) (fun n => σ.symm (v n)) n) =
    T k ((σ : F →+* F).mapMatrix (A : Matrix (Fin (3 ^ k)) (Fin (3 ^ k)) F)) v n
  simp only [T, map_sum, map_mul, RingEquiv.apply_symm_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  rfl

lemma Φ_conj_mem (σ : F ≃+* F) {g : Equiv.Perm (ℕ → F)} (hg : g ∈ (Gs (F := F))) :
    Φ σ * g * (Φ σ)⁻¹ ∈ (Gs (F := F)) := by
  obtain ⟨k, A, rfl⟩ := mem_Gs.1 hg
  rw [Φ_conj]; exact ρ_mem _ _

lemma Φ_conj_mem' (σ : F ≃+* F) {g : Equiv.Perm (ℕ → F)} (hg : g ∈ (Gs (F := F))) :
    (Φ σ)⁻¹ * g * Φ σ ∈ (Gs (F := F)) := by
  have := Φ_conj_mem σ.symm hg
  rwa [Φ_inv σ.symm, RingEquiv.symm_symm, ← Φ_inv] at this

/-- Conjugation by the entrywise field automorphism, as an automorphism of the union. -/
def α (σ : F ≃+* F) : MulAut (Gs (F := F)) where
  toFun g := ⟨Φ σ * g * (Φ σ)⁻¹, Φ_conj_mem σ g.2⟩
  invFun g := ⟨(Φ σ)⁻¹ * g * Φ σ, Φ_conj_mem' σ g.2⟩
  left_inv g := Subtype.ext (by simp only; group)
  right_inv g := Subtype.ext (by simp only; group)
  map_mul' g h := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

lemma α_coe (σ : F ≃+* F) (g : Gs (F := F)) :
    ((α σ g : Gs (F := F)) : Equiv.Perm (ℕ → F)) = Φ σ * g * (Φ σ)⁻¹ := rfl

lemma sc_congr {ζ η : F} (h : ζ = η) (hζ : ζ ≠ 0) (hη : η ≠ 0) : sc ζ hζ = sc η hη := by
  subst h; rfl

lemma Φ_sc (σ : F ≃+* F) (ζ : F) (hζ : ζ ≠ 0) (h' : σ ζ ≠ 0) :
    Φ σ * sc ζ hζ * (Φ σ)⁻¹ = sc (σ ζ) h' := by
  ext v n
  rw [Φ_inv]
  show σ (ζ * σ.symm (v n)) = σ ζ * v n
  rw [map_mul, RingEquiv.apply_symm_apply]

lemma α_pow_sc (σ : F ≃+* F) (m : ℕ) (ζ : F) (hζ : ζ ≠ 0) (hm : sc ζ hζ ∈ (Gs (F := F))) :
    ∃ h : (σ^[m]) ζ ≠ 0,
      (((α σ ^ m) ⟨sc ζ hζ, hm⟩ : Gs (F := F)) : Equiv.Perm (ℕ → F)) = sc ((σ^[m]) ζ) h := by
  induction m with
  | zero => exact ⟨hζ, rfl⟩
  | succ m ih =>
    obtain ⟨h, hEq⟩ := ih
    have h' : σ ((σ^[m]) ζ) ≠ 0 := by simpa using h
    refine ⟨by rw [Function.iterate_succ_apply']; exact h', ?_⟩
    rw [pow_succ', MulAut.mul_apply, α_coe, hEq, Φ_sc σ _ h h']
    exact sc_congr (Function.iterate_succ_apply' _ _ _).symm _ _

end Frob

section Main
variable {F : Type*} [Field F]
open OMA.S_mo_317678

lemma ρG_central (k : ℕ) (A : Matrix.SpecialLinearGroup (Fin (3 ^ k)) F)
    (hA : A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin (3 ^ k)) F)) :
    ρG k A ∈ Subgroup.center (Gs (F := F)) := by
  obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hA
  rw [Fintype.card_fin] at hr
  have hAeq : A = scalarSL k r hr := Subtype.ext hrA.symm
  have hz : ρG k A = ⟨sc r (ne_zero_of_pow hr), sc_mem k r hr⟩ := by
    apply Subtype.ext; rw [ρG_coe, hAeq, ρ_scalar]
  rw [hz]; exact sc_central _ _ _

lemma three_le (k : ℕ) (hk : 1 ≤ k) : 3 ≤ Fintype.card (Fin (3 ^ k)) := by
  rw [Fintype.card_fin]
  calc 3 = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk

lemma normal_Gs (N : Subgroup (Gs (F := F))) [hN : N.Normal] :
    N ≤ Subgroup.center (Gs (F := F)) ∨ N = ⊤ := by
  by_cases h : N ≤ Subgroup.center (Gs (F := F))
  · exact Or.inl h
  · right
    obtain ⟨g, hgN, hgZ⟩ := Set.not_subset.1 h
    obtain ⟨k₀, hk₀, A₀, hA₀⟩ := mem_Gs_ge g.2 1
    have key : ∀ k, k₀ ≤ k → N.comap (ρG k) = ⊤ := by
      intro k hk
      have : (N.comap (ρG k)).Normal := hN.comap _
      rcases normal_central_or_top (three_le k (le_trans hk₀ hk)) (N.comap (ρG k)) with hc | ht
      · exfalso
        obtain ⟨A, hA⟩ := range_mono hk ⟨A₀, hA₀⟩
        have hgA : g = ρG k A := Subtype.ext hA.symm
        have hAN : A ∈ N.comap (ρG k) := by rw [Subgroup.mem_comap, ← hgA]; exact hgN
        exact hgZ (hgA ▸ ρG_central k A (hc hAN))
      · exact ht
    rw [eq_top_iff]
    intro x _
    obtain ⟨k, hk, B, hB⟩ := mem_Gs_ge x.2 k₀
    have hxB : x = ρG k B := Subtype.ext hB.symm
    have hBN : B ∈ N.comap (ρG k) := by rw [key k hk]; exact Subgroup.mem_top _
    rw [hxB]; exact hBN

lemma h01 : (0 : Fin (3 ^ 1)) ≠ 1 := by decide

lemma tv_not_central (a : F) (ha : a ≠ 0) :
    ρG 1 (Matrix.SpecialLinearGroup.transvection h01 a) ∉ Subgroup.center (Gs (F := F)) := by
  intro hc
  obtain ⟨k, ζ, h, hEq⟩ := center_char _ hc
  have e := congrArg (fun g : Equiv.Perm (ℕ → F) => g (Pi.single ((1 : Fin (3 ^ 1)) : ℕ) 1)
    ((0 : Fin (3 ^ 1)) : ℕ)) hEq
  simp only [ρG_coe, ρ_apply, T_single, sc_apply] at e
  rw [Matrix.SpecialLinearGroup.transvection_coe] at e
  simp [Matrix.single_apply] at e
  exact ha e

lemma perfect_Gs : commutator (Gs (F := F)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨k, hk, A, hA⟩ := mem_Gs_ge x.2 1
  have hA' : A ∈ commutator (Matrix.SpecialLinearGroup (Fin (3 ^ k)) F) := by
    rw [SL_perfect (three_le k hk)]; exact Subgroup.mem_top _
  have hmap : ρG k A ∈ (commutator (Matrix.SpecialLinearGroup (Fin (3 ^ k)) F)).map (ρG k) :=
    Subgroup.mem_map_of_mem _ hA'
  rw [commutator, Subgroup.map_commutator] at hmap
  have hx : x = ρG k A := Subtype.ext hA.symm
  rw [hx]
  exact Subgroup.commutator_mono le_top le_top hmap

lemma simple_quot : IsSimpleGroup (Gs (F := F) ⧸ Subgroup.center (Gs (F := F))) where
  exists_pair_ne := by
    refine ⟨QuotientGroup.mk (ρG 1 (Matrix.SpecialLinearGroup.transvection h01 (1 : F))), 1, ?_⟩
    intro h
    exact tv_not_central (1 : F) one_ne_zero ((QuotientGroup.eq_one_iff _).1 h)
  eq_bot_or_eq_top_of_normal H hH := by
    have : (H.comap (QuotientGroup.mk' (Subgroup.center (Gs (F := F))))).Normal := hH.comap _
    rcases normal_Gs (H.comap (QuotientGroup.mk' (Subgroup.center (Gs (F := F))))) with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      rw [Subgroup.mem_bot]
      exact (QuotientGroup.eq_one_iff g).2 (h hx)
    · right
      rw [eq_top_iff]
      intro x _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      have : g ∈ H.comap (QuotientGroup.mk' (Subgroup.center (Gs (F := F)))) := by
        rw [h]; exact Subgroup.mem_top _
      exact this

lemma infinite_quot [Infinite F] : Infinite (Gs (F := F) ⧸ Subgroup.center (Gs (F := F))) := by
  refine Infinite.of_injective
    (fun a : F => (QuotientGroup.mk (ρG 1 (Matrix.SpecialLinearGroup.transvection h01 a)) :
      Gs (F := F) ⧸ Subgroup.center (Gs (F := F)))) ?_
  intro a b hab
  simp only at hab
  rw [QuotientGroup.eq, ← map_inv, ← map_mul, Matrix.SpecialLinearGroup.transvection_inv,
    ← Matrix.SpecialLinearGroup.transvection_add] at hab
  by_contra hne
  exact tv_not_central (-a + b) (by intro h; apply hne; linear_combination -h) hab

end Main

section Final
open OMA.S_mo_317678

abbrev FF := AlgebraicClosure (ZMod 2)

lemma three_ne_zero_FF : (3 : FF) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : FF) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff FF 2] at h'
  norm_num at h'

lemma θ_zero (ε : FF) (hε : ε ^ 3 = 1) : θ ε (0 : pruefer 3) = 1 := by
  have h := θ_add ε hε 0 0
  rw [add_zero] at h
  have hne := θ_ne_zero ε hε 0
  have : θ ε 0 * (θ ε 0 - 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 hne
  · linear_combination h1

noncomputable def Ψ (ε : FF) (hε : ε ^ 3 = 1) :
    Multiplicative (pruefer 3) →* Subgroup.center (Gs (F := FF)) where
  toFun x := ⟨⟨sc (θ ε (Multiplicative.toAdd x)) (θ_ne_zero ε hε _), by
      obtain ⟨k, hk⟩ := θ_pow ε hε (Multiplicative.toAdd x)
      exact sc_mem k _ hk⟩, sc_central _ _ _⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext
    ext v n
    show θ ε 0 * v n = v n
    rw [θ_zero ε hε, one_mul]
  map_mul' x y := by
    apply Subtype.ext; apply Subtype.ext
    ext v n
    show θ ε (Multiplicative.toAdd x + Multiplicative.toAdd y) * v n =
      θ ε (Multiplicative.toAdd x) * (θ ε (Multiplicative.toAdd y) * v n)
    rw [θ_add ε hε, mul_assoc]

lemma Ψ_bij (ε : FF) (hε : ε ^ 3 = 1) (hε1 : ε ≠ 1) : Function.Bijective (Ψ ε hε) := by
  constructor
  · intro x y hxy
    have h1 : sc (θ ε (Multiplicative.toAdd x)) (θ_ne_zero ε hε _) =
        sc (θ ε (Multiplicative.toAdd y)) (θ_ne_zero ε hε _) :=
      congrArg (fun z : Subgroup.center (Gs (F := FF)) =>
        ((z : Gs (F := FF)) : Equiv.Perm (ℕ → FF))) hxy
    have h2 : θ ε (Multiplicative.toAdd x) = θ ε (Multiplicative.toAdd y) := sc_inj h1
    have h3 : θ ε (Multiplicative.toAdd x - Multiplicative.toAdd y) = 1 := by
      have := θ_add ε hε (Multiplicative.toAdd x - Multiplicative.toAdd y) (Multiplicative.toAdd y)
      rw [sub_add_cancel, h2] at this
      have hne := θ_ne_zero ε hε (Multiplicative.toAdd y)
      exact mul_right_cancel₀ hne (this.symm.trans (one_mul _).symm)
    have h4 := θ_eq_one ε hε hε1 _ h3
    exact Multiplicative.toAdd.injective (sub_eq_zero.1 h4)
  · intro z
    obtain ⟨k, ζ, h, hEq⟩ := center_char z.1 z.2
    obtain ⟨x, hx⟩ := θ_surj ε hε hε1 k ζ h
    refine ⟨Multiplicative.ofAdd x, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    show sc (θ ε x) (θ_ne_zero ε hε x) = ((z : Gs (F := FF)) : Equiv.Perm (ℕ → FF))
    rw [hEq]; exact sc_congr hx (θ_ne_zero ε hε x) _

theorem final : ∃ (G : Type) (group : Group G),
      letI := group
      commutator G = ⊤ ∧
        (∃ p : ℕ, p.Prime ∧ Nonempty (Subgroup.center G ≃* Multiplicative (pruefer p))) ∧
        ((Infinite (G ⧸ Subgroup.center G) ∧ IsSimpleGroup (G ⧸ Subgroup.center G)) ∨
          isInfiniteProductOfFiniteSimpleGroups (G ⧸ Subgroup.center G)) ∧
        ∃ α : MulAut G, ∀ m : ℕ, 0 < m →
          ∃ z : Subgroup.center G, (α ^ m) (z : G) ≠ (z : G) := by
  obtain ⟨ε, hε, hε1⟩ := exists_prim_cube (F := FF) three_ne_zero_FF
  refine ⟨Gs (F := FF), inferInstance, perfect_Gs,
    ⟨3, Nat.prime_three, ⟨(MulEquiv.ofBijective (Ψ ε hε) (Ψ_bij ε hε hε1)).symm⟩⟩,
    Or.inl ⟨infinite_quot, simple_quot⟩, α (frobeniusEquiv FF 2), ?_⟩
  intro m hm
  have hζ : tw ε m ^ (3 ^ m) = 1 := tw_pow_self ε hε m
  refine ⟨⟨⟨sc (tw ε m) (ne_zero_of_pow hζ), sc_mem m _ hζ⟩, sc_central _ _ _⟩, ?_⟩
  intro hfix
  obtain ⟨h, hEq⟩ := α_pow_sc (frobeniusEquiv FF 2) m (tw ε m) (ne_zero_of_pow hζ)
    (sc_mem m _ hζ)
  have h1 := congrArg Subtype.val hfix
  rw [hEq] at h1
  have h1' : sc (((frobeniusEquiv FF 2)^[m]) (tw ε m)) h = sc (tw ε m) (ne_zero_of_pow hζ) := h1
  have h2 : ((frobeniusEquiv FF 2)^[m]) (tw ε m) = tw ε m := sc_inj h1'
  have h3 : ((frobeniusEquiv FF 2)^[m]) (tw ε m) = tw ε m ^ (2 ^ m) := by
    have e : (⇑(frobeniusEquiv FF 2)) = ⇑(frobenius FF 2) := funext (frobeniusEquiv_apply FF 2)
    rw [e, iterate_frobenius]
  rw [h3] at h2
  have hne : tw ε m ≠ 0 := ne_zero_of_pow hζ
  have h4 : tw ε m ^ (2 ^ m - 1) = 1 := by
    have e : 2 ^ m = (2 ^ m - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
    rw [e, pow_succ] at h2
    exact mul_right_cancel₀ hne (h2.trans (one_mul _).symm)
  have h5 := orderOf_dvd_of_pow_eq_one h4
  rw [orderOf_tw ε hε hε1] at h5
  have h6 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h7 := Nat.le_of_dvd (by omega) h5
  have h8 : 2 ^ m < 3 ^ m := Nat.pow_lt_pow_left (by norm_num) (by omega)
  omega

end Final

end OMA.Aux317678

theorem OMA.solution : type_of% @OMA.S_mo_317678.main := OMA.Aux317678.final
