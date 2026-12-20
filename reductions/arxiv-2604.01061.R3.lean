import OMAStatements.S_arxiv_2604_01061

/-! The two hypotheses cover the remaining ranges of the number of hyperplanes.
The intermediate case of exactly two more hyperplanes than dimensions is proved below. -/

open OMA.S_arxiv_2604_01061
namespace OMA.R_arxiv_2604_01061_R3

/-- Arrangements with at most one more hyperplane than dimensions. -/
def H1 : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → n ≤ d + 1 →
    ∀ (normal : Fin n → Fin d → ℝ) (offset : Fin n → ℝ),
      GeneralPosition normal offset →
      ∀ selected : Finset (Fin n → Bool), selected ⊆ chambers normal offset →
        2 * selected.card ≤ (chambers normal offset).card →
        ∀ k : ℝ, (d : ℝ) - 1 ≤ k →
          (selected.card : ℝ) = binomialSum k (d + 1) →
          binomialSum k d ≤ (boundaryCard (chambers normal offset) selected : ℝ)

/-- Arrangements with at least three more hyperplanes than dimensions. -/
def H2 : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → d + 3 ≤ n →
    ∀ (normal : Fin n → Fin d → ℝ) (offset : Fin n → ℝ),
      GeneralPosition normal offset →
      ∀ selected : Finset (Fin n → Bool), selected ⊆ chambers normal offset →
        2 * selected.card ≤ (chambers normal offset).card →
        ∀ k : ℝ, (d : ℝ) - 1 ≤ k →
          (selected.card : ℝ) = binomialSum k (d + 1) →
          binomialSum k d ≤ (boundaryCard (chambers normal offset) selected : ℝ)

open Finset
open scoped BigOperators

/-! ## The real binomial parameter -/

private theorem factor_nonneg {d i j : ℕ} {x : ℝ} (hi : i ≤ d)
    (hj : j ∈ range i) (hx : (d : ℝ) - 1 ≤ x) : 0 ≤ x - j := by
  have hjd : j + 1 ≤ d := by have := mem_range.mp hj; omega
  have : (j : ℝ) + 1 ≤ d := by exact_mod_cast hjd
  linarith

private theorem choose_nonneg {d i : ℕ} {x : ℝ} (hi : i ≤ d)
    (hx : (d : ℝ) - 1 ≤ x) : 0 ≤ realChoose x i := by
  unfold realChoose
  exact div_nonneg (prod_nonneg fun j hj => factor_nonneg hi hj hx) (by positivity)

private theorem choose_mono {d i : ℕ} {x y : ℝ} (hi : i ≤ d)
    (hx : (d : ℝ) - 1 ≤ x) (hxy : x ≤ y) : realChoose x i ≤ realChoose y i := by
  unfold realChoose
  exact div_le_div_of_nonneg_right
    (prod_le_prod (fun j hj => factor_nonneg hi hj hx) (fun _ _ => sub_le_sub_right hxy _))
    (by positivity)

private theorem sum_strict {d : ℕ} {x y : ℝ} (hd : 1 ≤ d)
    (hx : (d : ℝ) - 1 ≤ x) (hxy : x < y) : binomialSum x (d+1) < binomialSum y (d+1) := by
  unfold binomialSum
  apply sum_lt_sum
  · intro i hi
    exact choose_mono (Nat.le_of_lt_succ (mem_range.mp hi)) hx hxy.le
  · exact ⟨1, mem_range.mpr (by omega), by simpa [realChoose] using hxy⟩

private theorem choose_at_nat (n i : ℕ) (hi : i ≤ n+1) :
    realChoose (n : ℝ) i = (n.choose i : ℝ) := by
  have hp : (∏ j ∈ range i, ((n : ℝ) - j)) = (n.descFactorial i : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    apply prod_congr rfl
    intro j hj
    exact (Nat.cast_sub (by have := mem_range.mp hj; omega : j ≤ n)).symm
  unfold realChoose
  rw [hp, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  apply (div_eq_iff (by positivity)).2
  ring

private theorem endpoint (d : ℕ) :
    binomialSum (↑(d+1) : ℝ) (d+1) + 1 = (2:ℝ)^(d+1) ∧
    binomialSum (↑(d+1) : ℝ) d + ((d:ℝ) + 2) = (2:ℝ)^(d+1) := by
  have hall : binomialSum (↑(d+1) : ℝ) ((d+1)+1) = (2:ℝ)^(d+1) := by
    unfold binomialSum
    calc
      _ = ∑ i ∈ range ((d+1)+1), (((d+1).choose i : ℕ) : ℝ) := by
        apply sum_congr rfl
        intro i hi
        exact choose_at_nat _ _ (Nat.le_of_lt (mem_range.mp hi))
      _ = _ := by exact_mod_cast Nat.sum_range_choose (d+1)
  have htop : realChoose (↑(d+1) : ℝ) (d+1) = 1 := by
    rw [choose_at_nat _ _ (by omega), Nat.choose_self, Nat.cast_one]
  have hnext : realChoose (↑(d+1) : ℝ) d = (d:ℝ)+1 := by
    rw [choose_at_nat _ _ (by omega), Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
  have h₁ : binomialSum (↑(d+1) : ℝ) (d+1) + 1 = (2:ℝ)^(d+1) := by
    simpa only [binomialSum, sum_range_succ _ (d+1), htop] using hall
  refine ⟨h₁, ?_⟩
  unfold binomialSum at h₁ ⊢
  rw [sum_range_succ, hnext] at h₁
  linarith

private theorem parameter_bound {d : ℕ} {s k : ℝ} (hd : 1 ≤ d) (hk : (d:ℝ)-1 ≤ k)
    (hs : s = binomialSum k (d+1)) (hhalf : 2*s + ((d:ℝ)+3) ≤ (2:ℝ)^(d+2)) :
    binomialSum k d ≤ min s ((2:ℝ)^(d+1) - ((d:ℝ)+2)) := by
  obtain ⟨h₁, h₂⟩ := endpoint d
  have hk' : k ≤ (↑(d+1) : ℝ) := by
    by_contra! h
    have hlt := sum_strict hd (x := (↑(d+1) : ℝ)) (by push_cast; linarith) h
    rw [show d+2 = (d+1)+1 by omega, pow_succ] at hhalf
    linarith [show (0:ℝ) ≤ d by positivity]
  apply le_min
  · rw [hs, binomialSum, binomialSum, sum_range_succ]
    linarith [choose_nonneg (le_refl d) hk]
  · have hmono : binomialSum k d ≤ binomialSum (↑(d+1) : ℝ) d := by
      apply sum_le_sum
      intro i hi
      exact choose_mono (Nat.le_of_lt (mem_range.mp hi)) hk hk'
    linarith

private theorem of_chain_cut {d : ℕ} (hd : 1 ≤ d)
    (normal : Fin (d+2) → Fin d → ℝ) (offset : Fin (d+2) → ℝ)
    (selected : Finset (Fin (d+2) → Bool))
    (hcount : (chambers normal offset).card + (d+3) = 2^(d+2))
    (hhalf : 2*selected.card ≤ (chambers normal offset).card)
    (hcut : min selected.card (2^(d+1)-(d+2)) ≤ boundaryCard (chambers normal offset) selected)
    (k : ℝ) (hk : (d:ℝ)-1 ≤ k)
    (hs : (selected.card : ℝ) = binomialSum k (d+1)) :
    binomialSum k d ≤ (boundaryCard (chambers normal offset) selected : ℝ) := by
  have hsize : 2*selected.card+(d+3) ≤ 2^(d+2) := by omega
  have hreal : 2*(selected.card:ℝ)+((d:ℝ)+3) ≤ (2:ℝ)^(d+2) := by exact_mod_cast hsize
  have hcap : d+2 ≤ 2^(d+1) := Nat.lt_two_pow_self (n := d+1)
  have hcut' : min (selected.card : ℝ) ((2^(d+1)-(d+2) : ℕ) : ℝ) ≤
      (boundaryCard (chambers normal offset) selected : ℝ) := by exact_mod_cast hcut
  rw [Nat.cast_sub hcap, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_ofNat] at hcut'
  exact (parameter_bound hd hk hs hreal).trans hcut'

/-! ## Affine coordinates in the quotient plane -/

private theorem frameAt (t : (Fin 2 → ℝ)) (i j : Fin 2) (hi : t i ≠ 0)
    (hcover : ∀ k, k = i ∨ k = j) :
    ∃ A C : (Fin 2 → ℝ) →ₗ[ℝ] ℝ, A t = 1 ∧ C t = 0 ∧
      ∀ x y, A x = A y → C x = C y → x = y := by
  let A : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := (t i)⁻¹ • LinearMap.proj i
  let C : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j - t j • A
  have ha (x : (Fin 2 → ℝ)) : A x = (t i)⁻¹ * x i := rfl
  have hc (x : (Fin 2 → ℝ)) : C x = x j - t j * A x := rfl
  have hA : A t = 1 := by rw [ha, inv_mul_cancel₀ hi]
  refine ⟨A, C, hA, by rw [hc, hA, mul_one, sub_self], ?_⟩
  intro x y he hf
  funext k
  rcases hcover k with rfl | rfl
  · exact mul_left_cancel₀ (inv_ne_zero hi) (by simpa only [ha] using he)
  · simp only [hc, he] at hf
    linarith

private theorem plane_frame (t : (Fin 2 → ℝ)) (ht : t ≠ 0) :
    ∃ A C : (Fin 2 → ℝ) →ₗ[ℝ] ℝ, A t = 1 ∧ C t = 0 ∧
      ∀ x y, A x = A y → C x = C y → x = y := by
  by_cases h : t 0 = 0
  · have h₁ : t 1 ≠ 0 := by
      intro hz
      apply ht
      funext k
      fin_cases k <;> assumption
    exact frameAt t 1 0 h₁ (by intro k; fin_cases k <;> decide)
  · exact frameAt t 0 1 h (by intro k; fin_cases k <;> decide)

private theorem eval_coeff {n : ℕ} (F : (Fin n → ℝ) →ₗ[ℝ] ℝ) (y : Fin n → ℝ) :
    ∑ i, F (Pi.single i 1) * y i = F y := by
  have he : (∑ i, y i • (Pi.single i 1 : Fin n → ℝ)) = y := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_rhs => rw [← he]
  simp [mul_comm, smul_eq_mul]

private theorem dual_coefficients {n : ℕ} (hn : 2 ≤ n) (U : (Fin n → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (t : (Fin 2 → ℝ)) (hpair : ∀ i j : Fin n, i ≠ j → ∀ u v : ℝ,
      u • U (Pi.single i 1) + v • U (Pi.single j 1) = 0 → u = 0 ∧ v = 0)
    (havoid : ∀ (i : Fin n) (u : ℝ), u • U (Pi.single i 1) ≠ t) :
    ∃ a c : Fin n → ℝ, (∀ i, c i ≠ 0) ∧ Function.Injective (fun i => a i / c i) ∧
      ∀ y, U y = t ↔ (∑ i, c i * y i) = 0 ∧ (∑ i, a i * y i) = 1 := by
  let first : Fin n := ⟨0, by omega⟩
  let second : Fin n := ⟨1, by omega⟩
  have hfs : first ≠ second := by intro h; have := congrArg Fin.val h; simp [first, second] at this
  have ht : t ≠ 0 := by intro h; exact havoid first 0 (by rw [h, zero_smul])
  obtain ⟨A, C, hAt, hCt, hinj⟩ := plane_frame t ht
  let w (i : Fin n) : (Fin 2 → ℝ) := U (Pi.single i 1)
  let a (i : Fin n) := A (w i)
  let c (i : Fin n) := C (w i)
  have hc (i : Fin n) : c i ≠ 0 := by
    intro hz
    have he : w i = a i • t := by
      apply hinj
      · simp [a, hAt]
      · simpa [hCt] using hz
    have hne : a i ≠ 0 := by
      intro hzero
      have hwi : w i = 0 := by rw [he, hzero, zero_smul]
      obtain ⟨j, hj⟩ : ∃ j, i ≠ j := by
        by_cases hi : i = first
        · exact ⟨second, hi ▸ hfs⟩
        · exact ⟨first, hi⟩
      have h := (hpair i j hj 1 0 (by change 1 • w i + 0 • w j = 0; simp [hwi])).1
      norm_num at h
    apply havoid i ((a i)⁻¹)
    change (a i)⁻¹ • w i = t
    rw [he, smul_smul, inv_mul_cancel₀ hne, one_smul]
  refine ⟨a, c, hc, ?_, ?_⟩
  · intro i j heq
    by_contra hij
    have he : a i * c j = a j * c i := (div_eq_div_iff (hc i) (hc j)).mp heq
    have hz : c j • w i + (-c i) • w j = 0 := by
      apply hinj
      · simp only [map_add, map_smul, map_zero, smul_eq_mul]
        change c j * a i + -c i * a j = 0
        linarith only [he, mul_comm (a i) (c j), mul_comm (a j) (c i), neg_mul (c i) (a j)]
      · simp only [map_add, map_smul, map_zero, smul_eq_mul]
        change c j * c i + -c i * c j = 0
        ring
    exact hc j (hpair i j hij _ _ hz).1
  · intro y
    have heA : ∑ i, a i * y i = A (U y) := eval_coeff (A.comp U) y
    have heC : ∑ i, c i * y i = C (U y) := eval_coeff (C.comp U) y
    rw [heA, heC]
    exact ⟨fun h => h ▸ ⟨hCt, hAt⟩, fun h => hinj _ _ (h.2.trans hAt.symm) (h.1.trans hCt.symm)⟩

private theorem slice_of_dual_pair {d n : ℕ} (normal : Fin n → Fin d → ℝ)
    (offset a c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
    (hdual : ∀ y : Fin n → ℝ,
      (∃ x : Fin d → ℝ, ∀ i, y i = affineForm normal offset i x) ↔
      (∑ i, c i * y i) = 0 ∧ (∑ i, a i * y i) = 1)
    (z : Fin n → ℝ) :
    (∃ x : Fin d → ℝ, ∀ i, z i = c i * affineForm normal offset i x) ↔
      (∑ i, z i) = 0 ∧ (∑ i, (a i / c i) * z i) = 1 := by
  let y (i : Fin n) := z i / c i
  have h₀ (i : Fin n) : c i * y i = z i := by
    dsimp [y]
    field_simp [hc i]
  have h₁ (i : Fin n) : a i * y i = (a i / c i) * z i := by
    dsimp [y]
    ring
  have he := hdual y
  simp_rw [h₀, h₁] at he
  rw [← he]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun i => ?_⟩
    exact (div_eq_iff (hc i)).mpr (by rw [hx i, mul_comm])
  · rintro ⟨x, hx⟩
    exact ⟨x, fun i => (h₀ i).symm.trans (congrArg (fun t => c i * t) (hx i))⟩

private theorem exists_normalized_slice {d : ℕ} (normal : Fin (d+2) → Fin d → ℝ)
    (offset : Fin (d+2) → ℝ) (hgp : GeneralPosition normal offset) :
    ∃ c r : Fin (d+2) → ℝ, (∀ i, c i ≠ 0) ∧ Function.Injective r ∧
      ∀ z : Fin (d+2) → ℝ,
        (∃ x : Fin d → ℝ, ∀ i, z i = c i * affineForm normal offset i x) ↔
          (∑ i, z i) = 0 ∧ (∑ i, r i * z i) = 1 := by
  let normalMap {d n : ℕ} (normal : Fin n → Fin d → ℝ) :
      (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    Matrix.mulVecLin (Matrix.of normal)
  have eq_of_agree_on_rows {d n : ℕ} (normal : Fin n → Fin d → ℝ)
      (offset : Fin n → ℝ) (hgp : GeneralPosition normal offset)
      (I : Finset (Fin n)) (hI : I.card = d) {x y : Fin d → ℝ}
      (h : ∀ i ∈ I, normalMap normal x i = normalMap normal y i) : x = y := by
    classical
    let e : I ≃ Fin d := Finset.equivFinOfCardEq hI
    let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun j => normal (e.symm j).val)
    have hind : LinearIndependent ℝ M.row :=
      (hgp.1 I hI.le).comp e.symm e.symm.injective
    have hinj : Function.Injective M.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.linearIndependent_rows_iff_isUnit.mp hind)
    apply hinj
    funext j
    exact h (e.symm j).val (e.symm j).property
  have exists_affine_dual {d : ℕ} (normal : Fin (d+2) → Fin d → ℝ)
      (offset : Fin (d+2) → ℝ) (hgp : GeneralPosition normal offset) :
      ∃ U : (Fin (d+2) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
        Function.Surjective U ∧ LinearMap.ker U = LinearMap.range (normalMap normal) ∧
        ∀ y : Fin (d+2) → ℝ,
          (∃ x : Fin d → ℝ, ∀ i, y i = affineForm normal offset i x) ↔ U y = -(U offset) := by
    classical
    let A := normalMap normal
    let L := LinearMap.range A
    have hcard : d ≤ (Finset.univ : Finset (Fin (d+2))).card := by simp
    obtain ⟨I, _, hI⟩ := Finset.exists_subset_card_eq hcard
    have hinj : Function.Injective A := by
      intro x y he
      exact eq_of_agree_on_rows normal offset hgp I hI (fun i _ => congrFun he i)
    have hdim : Module.finrank ℝ L = d :=
      (LinearMap.finrank_range_of_inj hinj).trans (Module.finrank_fin_fun ℝ)
    have hsum := L.finrank_quotient_add_finrank
    rw [hdim, Module.finrank_fin_fun] at hsum
    let e : ((Fin (d+2) → ℝ) ⧸ L) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun]; omega)
    let U := e.toLinearMap.comp L.mkQ
    have hker : LinearMap.ker U = L := by
      change LinearMap.ker (e.toLinearMap.comp L.mkQ) = L
      rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]
    refine ⟨U, e.surjective.comp L.mkQ_surjective, hker, ?_⟩
    intro y
    have hmem : (∃ x : Fin d → ℝ, ∀ i, y i = affineForm normal offset i x) ↔
        y + offset ∈ L := by
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x, funext fun i => ?_⟩
        change (∑ j, normal i j * x j) = y i + offset i
        rw [hx i, affineForm, sub_add_cancel]
      · rintro ⟨x, hx⟩
        refine ⟨x, fun i => ?_⟩
        have h := congrFun hx i
        change (∑ j, normal i j * x j) = y i + offset i at h
        change y i = (∑ j, normal i j * x j) - offset i
        exact eq_sub_iff_add_eq.mpr h.symm
    rw [hmem, ← hker, LinearMap.mem_ker, map_add, add_eq_zero_iff_eq_neg]
  classical
  obtain ⟨U, _, hker, hslice⟩ := exists_affine_dual normal offset hgp
  let e (i : Fin (d+2)) : Fin (d+2) → ℝ := Pi.single i 1
  have hpair (i j : Fin (d+2)) (hij : i ≠ j) (u v : ℝ)
      (hz : u • U (e i) + v • U (e j) = 0) : u = 0 ∧ v = 0 := by
    let z := u • e i + v • e j
    have hmem : z ∈ LinearMap.ker U := by
      change U (u • e i + v • e j) = 0
      simpa only [map_add, map_smul] using hz
    rw [hker] at hmem
    obtain ⟨x, hx⟩ := hmem
    let I : Finset (Fin (d+2)) := (univ.erase i).erase j
    have hI : I.card = d := by
      simp [I, card_erase_of_mem, hij.symm]
    have hx0 : x = 0 := by
      apply eq_of_agree_on_rows normal offset hgp I hI
      intro k hk
      have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
      have hkj : k ≠ j := (mem_erase.mp hk).1
      rw [hx, map_zero]
      simp [z, e, hki, hkj]
    have hz0 : z = 0 := by simpa [hx0] using hx.symm
    constructor
    · simpa [z, e, Pi.single_apply, hij, hij.symm] using congrFun hz0 i
    · simpa [z, e, Pi.single_apply, hij, hij.symm] using congrFun hz0 j
  have havoid (i : Fin (d+2)) (u : ℝ) : u • U (e i) ≠ -(U offset) := by
    intro he
    obtain ⟨x, hx⟩ := (hslice (u • e i)).mpr (by simpa only [map_smul] using he)
    apply hgp.2 (univ.erase i) (by simp)
    refine ⟨x, fun k hk => ?_⟩
    have hki := (mem_erase.mp hk).1
    rw [← hx]
    simp [e, hki]
  obtain ⟨a, c, hc, hr, hdual⟩ := dual_coefficients (by omega) U (-(U offset)) hpair havoid
  exact ⟨c, fun i => a i / c i, hc, hr, slice_of_dual_pair normal offset a c hc
    (fun y => (hslice y).trans (hdual y))⟩

/-! ## The chambers as a cube with its prefix chain removed -/

private theorem normalized_signs {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (r : α → ℝ) (S : Finset α) :
    (∃ z : α → ℝ, (∑ i, z i) = 0 ∧ (∑ i, r i * z i) = 1 ∧
      (∀ i ∈ S, 0 < z i) ∧ (∀ i ∉ S, z i < 0)) ↔
      ∃ i ∈ S, ∃ j ∉ S, r j < r i := by
  constructor
  · rintro ⟨z, hz, hr, hp, hn⟩
    have hS : S.Nonempty := by
      by_contra he
      have h := Finset.sum_neg (s := (univ : Finset α))
        (fun i _ => hn i (fun hi => he ⟨i, hi⟩)) univ_nonempty
      linarith
    obtain ⟨i, hi, hmax⟩ := S.exists_max_image r hS
    refine ⟨i, hi, ?_⟩
    by_contra! h
    have hsum : ∑ j, (r j - r i) * z j ≤ 0 := by
      apply sum_nonpos
      intro j _
      by_cases hj : j ∈ S
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax j hj)) (hp j hj).le
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h j hj)) (hn j hj).le
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hr, hz, mul_zero, sub_zero] at hsum
    norm_num at hsum
  · rintro ⟨i, hi, j, hj, hgap⟩
    let b (x : α) : ℝ := if x ∈ S then 1 else -1
    let B : ℝ := ∑ x, b x
    let C : ℝ := (∑ x, r x * b x) - r j * B
    let a : ℝ := max (|B| + 1) ((1-C)/(r i-r j))
    have ha : |B| + 1 ≤ a := le_max_left _ _
    have ha' : 0 ≤ a := by linarith [abs_nonneg B]
    have hab : 0 ≤ a+B := by linarith [neg_le_abs B]
    have ht : 0 < C+(r i-r j)*a := by
      have h := (div_le_iff₀ (sub_pos.mpr hgap)).mp
        (show (1-C)/(r i-r j) ≤ a from le_max_right _ _)
      linarith only [h, mul_comm a (r i-r j)]
    let v (x : α) : ℝ := b x + (if x=i then a else 0) - (if x=j then a+B else 0)
    have hv : (∑ x, v x) = 0 := by
      simp [v, sum_sub_distrib, sum_add_distrib, B]
      ring
    have hw : (∑ x, r x * v x) = C+(r i-r j)*a := by
      simp only [v, mul_sub, mul_add, mul_ite, mul_zero, sum_sub_distrib, sum_add_distrib]
      simp [C]
      ring
    let T := C+(r i-r j)*a
    refine ⟨fun x => v x/T, ?_, ?_, ?_, ?_⟩
    · rw [← sum_div, hv, zero_div]
    · simp only [← mul_div_assoc, ← sum_div, hw]
      exact div_self ht.ne'
    · intro x hx
      apply div_pos _ ht
      have hxj : x ≠ j := by rintro rfl; exact hj hx
      simp only [v, b, if_pos hx, if_neg hxj, sub_zero]
      split <;> linarith
    · intro x hx
      apply div_neg_of_neg_of_pos _ ht
      have hxi : x ≠ i := by rintro rfl; exact hx hi
      simp only [v, b, if_neg hx, if_neg hxi, add_zero]
      split <;> linarith

private theorem scaled_sign (c y : ℝ) (s : Bool) (hc : c ≠ 0) :
    (if s then 0 < y else y < 0) ↔
      (if s = decide (0 < c) then 0 < c*y else c*y < 0) := by
  rcases lt_or_gt_of_ne hc with h | h <;> cases s <;>
    simp [mul_pos_iff, mul_neg_iff, h, h.not_gt]

private theorem strictMono_sorted_slopes {n : ℕ} (r : Fin n → ℝ) (hr : Function.Injective r) :
    StrictMono (r ∘ Tuple.sort r) :=
  (Tuple.monotone_sort r).strictMono_of_injective (hr.comp (Tuple.sort r).injective)

private theorem chamber_graph_equiv {d : ℕ} (normal : Fin (d+2) → Fin d → ℝ)
    (offset : Fin (d+2) → ℝ) (hgp : GeneralPosition normal offset) :
    let chainCube (n : ℕ) : Finset (Finset (Fin n)) :=
      univ.filter fun S => ∃ i ∈ S, ∃ j ∉ S, j < i
    ∃ E : (Fin (d+2) → Bool) ≃ Finset (Fin (d+2)),
      (∀ s, s ∈ chambers normal offset ↔ E s ∈ chainCube (d+2)) ∧
      ∀ s t, (∃! i, s i ≠ t i) ↔ ∃! i, ¬ (i ∈ E s ↔ i ∈ E t) := by
  intro chainCube
  let normalizedChambers {n : ℕ} (r : Fin n → ℝ) : Finset (Finset (Fin n)) := by
    classical
    exact univ.filter fun S => ∃ z : Fin n → ℝ, (∑ i, z i) = 0 ∧ (∑ i, r i * z i) = 1 ∧
      (∀ i ∈ S, 0 < z i) ∧ (∀ i ∉ S, z i < 0)
  let positiveSet {n : ℕ} (c : Fin n → ℝ) (s : Fin n → Bool) : Finset (Fin n) :=
    univ.filter fun i => s i = decide (0 < c i)
  have sign_adjacency {n : ℕ} (c : Fin n → ℝ) (s t : Fin n → Bool) :
      (∃! i, s i ≠ t i) ↔
        ∃! i, ¬ (i ∈ positiveSet c s ↔ i ∈ positiveSet c t) := by
    have h (i : Fin n) : (s i ≠ t i) ↔ ¬ (i ∈ positiveSet c s ↔ i ∈ positiveSet c t) := by
      simp only [positiveSet, mem_filter, mem_univ, true_and]
      cases s i <;> cases t i <;> cases decide (0 < c i) <;> decide
    simp_rw [h]
  have mem_chambers_iff_normalized {d n : ℕ}
      (normal : Fin n → Fin d → ℝ) (offset c r : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
      (hslice : ∀ z : Fin n → ℝ,
        (∃ x : Fin d → ℝ, ∀ i, z i = c i * affineForm normal offset i x) ↔
        (∑ i, z i) = 0 ∧ (∑ i, r i * z i) = 1)
      (s : Fin n → Bool) :
      s ∈ chambers normal offset ↔ positiveSet c s ∈ normalizedChambers r := by
    classical
    have test (x : Fin d → ℝ) (i : Fin n) :
        (if s i then 0 < affineForm normal offset i x else affineForm normal offset i x < 0) ↔
        (if i ∈ positiveSet c s then 0 < c i * affineForm normal offset i x
          else c i * affineForm normal offset i x < 0) := by
      simpa [positiveSet] using scaled_sign (c i) (affineForm normal offset i x) (s i) (hc i)
    simp only [chambers, normalizedChambers, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, hx⟩
      let z := fun i => c i * affineForm normal offset i x
      obtain ⟨hz, hr⟩ := (hslice z).mp ⟨x, fun _ => rfl⟩
      refine ⟨z, hz, hr, ?_, ?_⟩
      · intro i hi
        simpa only [if_pos hi] using (test x i).mp (hx i)
      · intro i hi
        simpa only [if_neg hi] using (test x i).mp (hx i)
    · rintro ⟨z, hz, hr, hp, hn⟩
      obtain ⟨x, hx⟩ := (hslice z).mpr ⟨hz, hr⟩
      refine ⟨x, fun i => (test x i).mpr ?_⟩
      rw [← hx i]
      split
      · exact hp i ‹_›
      · exact hn i ‹_›
  have mem_reindex_of_mem {n : ℕ} (r : Fin n → ℝ)
      (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (h : S ∈ normalizedChambers r) :
      σ.symm.finsetCongr S ∈ normalizedChambers (r ∘ σ) := by
    classical
    simp only [normalizedChambers, mem_filter, mem_univ, true_and] at h ⊢
    obtain ⟨z, hz, hr, hp, hn⟩ := h
    refine ⟨z ∘ σ, (Equiv.sum_comp σ z).trans hz,
      (Equiv.sum_comp σ (fun i => r i * z i)).trans hr, ?_, ?_⟩
    · intro j hj
      exact hp (σ j) (by simpa using hj)
    · intro j hj
      exact hn (σ j) (by simpa using hj)
  have mem_normalized_reindex {n : ℕ} (r : Fin n → ℝ)
      (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
      S ∈ normalizedChambers r ↔ σ.symm.finsetCongr S ∈ normalizedChambers (r ∘ σ) := by
    refine ⟨mem_reindex_of_mem r σ S, ?_⟩
    intro h
    have hr : (r ∘ σ) ∘ σ.symm = r := by funext i; simp
    have h' := mem_reindex_of_mem (r ∘ σ) σ.symm (σ.symm.finsetCongr S) h
    rw [hr] at h'
    change σ.finsetCongr (σ.finsetCongr.symm S) ∈ normalizedChambers r at h'
    simpa only [Equiv.apply_symm_apply] using h'
  let signEquiv {n : ℕ} (c : Fin n → ℝ) : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := positiveSet c
      invFun S i := if i ∈ S then decide (0 < c i) else !(decide (0 < c i))
      left_inv s := by
        funext i
        simp only [positiveSet, mem_filter, mem_univ, true_and]
        cases s i <;> cases decide (0 < c i) <;> decide
      right_inv S := by
        ext i
        by_cases hi : i ∈ S <;> simp [positiveSet, hi] }
  have mem_chainCube_iff {n : ℕ} [Nonempty (Fin n)] (r : Fin n → ℝ)
      (hr : StrictMono r) (S : Finset (Fin n)) :
      S ∈ normalizedChambers r ↔ S ∈ chainCube n := by
    simp only [normalizedChambers, chainCube, mem_filter, mem_univ, true_and, normalized_signs,
      hr.lt_iff_lt]
  classical
  obtain ⟨c, r, hc, hr, hslice⟩ := exists_normalized_slice normal offset hgp
  let σ := Tuple.sort r
  let E := (signEquiv c).trans σ.symm.finsetCongr
  refine ⟨E, ?_, ?_⟩
  · intro s
    exact (mem_chambers_iff_normalized normal offset c r hc hslice s).trans
      ((mem_normalized_reindex r σ _).trans (mem_chainCube_iff _ (strictMono_sorted_slopes r hr) _))
  · intro s t
    rw [sign_adjacency c s t]
    apply σ.symm.existsUnique_congr
    intro i
    change (¬ (i ∈ positiveSet c s ↔ i ∈ positiveSet c t)) ↔
      ¬ (σ.symm i ∈ σ.symm.finsetCongr (positiveSet c s) ↔
         σ.symm i ∈ σ.symm.finsetCongr (positiveSet c t))
    simp [Equiv.finsetCongr_apply]

/-! ## Coordinate cuts and their cardinal inequalities -/

private theorem two_layer_cut (H m u v p c w : ℕ)
    (hm : m ≤ H) (hu : u < H) (hv : v ≤ 2 * H - m - 1)
    (hp : u ≤ p) (hnear : H - m < u → H - 1 ≤ p)
    (hc : min (min v (2 * H - m - 1 - v)) (H - m) ≤ c)
    (hw : v ≤ u + w) :
    min (u + v) (2 * H - m - 1) ≤ p + c + w := by
  rcases le_total (min v (2 * H - m - 1 - v)) (H - m) with h | h
  · rw [min_eq_left h] at hc
    rcases le_total v (2 * H - m - 1 - v) with hside | hside
    · rw [min_eq_left hside] at hc
      exact (min_le_left _ _).trans (by omega)
    · rw [min_eq_right hside] at hc
      exact (min_le_right _ _).trans (by omega)
  · rw [min_eq_right h] at hc
    by_cases hsmall : u ≤ H - m
    · exact (min_le_left _ _).trans (by omega)
    · have hstrong := hnear (by omega)
      exact (min_le_right _ _).trans (by omega)

private theorem matched_card {α : Type*} [DecidableEq α] (A B X : Finset α)
    (h : X ⊆ A ∪ B) : X.card ≤ A.card + (B ∩ X).card := by
  have hsub : X ⊆ A ∪ (B ∩ X) := by
    intro x hx
    rcases Finset.mem_union.mp (h hx) with ha | hb
    · exact Finset.mem_union_left _ ha
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb, hx⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem partitioned_layer_cut {α : Type*} [DecidableEq α] (H m p c : ℕ)
    (L R U V : Finset α) (hH : 0 < H) (hm : m ≤ H)
    (hP : L.card + R.card = 2 * H - 1)
    (hG : U.card + V.card = 2 * H - m - 1)
    (hcover : U ∪ V ⊆ L ∪ R)
    (hp : min L.card R.card ≤ p)
    (hnear : H - m < min L.card R.card → H - 1 ≤ p)
    (hc : min (min U.card V.card) (H - m) ≤ c) :
    min (min (L.card + U.card) (R.card + V.card)) (2 * H - m - 1) ≤
      p + c + ((L ∩ V).card + (R ∩ U).card) := by
  rcases le_total L.card R.card with hs | hs
  · rw [min_eq_left hs] at hp hnear
    have hV : 2 * H - m - 1 - U.card = V.card := by omega
    have hmatch := matched_card L R U (fun x hx => hcover (Finset.mem_union_left _ hx))
    have hcut := two_layer_cut H m L.card U.card p c ((L ∩ V).card + (R ∩ U).card)
      hm (by omega) (by omega) hp hnear (by simpa only [hV] using hc) (by omega)
    exact (min_le_min_right _ (min_le_left _ _)).trans hcut
  · rw [min_eq_right hs] at hp hnear
    have hU : 2 * H - m - 1 - V.card = U.card := by omega
    have hVsub : V ⊆ R ∪ L := by
      intro x hx
      rw [Finset.union_comm]
      exact hcover (Finset.mem_union_right _ hx)
    have hmatch := matched_card R L V hVsub
    have hcut := two_layer_cut H m R.card V.card p c ((L ∩ V).card + (R ∩ U).card)
      hm (by omega) (by omega) hp hnear
      (by simpa only [hU, min_comm V.card U.card] using hc) (by omega)
    exact (min_le_min_right _ (min_le_right _ _)).trans hcut

private theorem cube_profile_step (h m δ l r u v p c w : ℕ) (hm : 1 ≤ m) (hmh : m ≤ h)
    (hδ : δ ≤ 1) (hlayer : l+r+δ = 2*h) (hupper : u+v = 2*h)
    (hp : min l r ≤ p) (hnearP : h-m < min l r → h-δ ≤ p)
    (hc : min u v ≤ c) (hnearC : h-m < min u v → h ≤ c)
    (hmatchL : l ≤ u+w) (hmatchU : u ≤ l+w+δ) :
    min (l+u) (r+v) ≤ p+c+w ∧
      (2*h-(m+1) < min (l+u) (r+v) → 2*h-δ ≤ p+c+w) := by
  by_cases hL : l ≤ r <;> by_cases hU : u ≤ v <;>
    by_cases hnL : h-m < min l r <;> by_cases hnU : h-m < min u v <;> constructor <;> omega

private theorem card_le_matching {α : Type*} [DecidableEq α] (X A B Z : Finset α)
    (h : X ⊆ (A ∪ B) ∪ Z) : X.card ≤ A.card + (B ∩ X).card + Z.card := by
  have hs : X ⊆ (A ∪ (B ∩ X)) ∪ Z := by
    intro x hx
    rcases Finset.mem_union.mp (h hx) with hab | hz
    · apply Finset.mem_union_left
      rcases Finset.mem_union.mp hab with ha | hb
      · exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb,hx⟩)
    · exact Finset.mem_union_right _ hz
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

private theorem powFacts (m : ℕ) (hm : 1 ≤ m) :
    m ≤ 2^(m-1) ∧ 2^m = 2*2^(m-1) := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [Nat.succ_sub_one, pow_succ]
    exact ⟨Nat.lt_two_pow_self, Nat.mul_comm _ _⟩

set_option maxHeartbeats 1600000 in
private theorem coordinate_split :
    let liftLayer {n : ℕ} (b : Bool) (S : Finset (Fin n)) : Finset (Fin (n+1)) :=
      if b then insert 0 (S.map (Fin.succEmb n)) else S.map (Fin.succEmb n)
    let fiber {n : ℕ} (b : Bool) (X : Finset (Finset (Fin (n+1)))) : Finset (Finset (Fin n)) :=
      univ.filter fun S => liftLayer b S ∈ X
    let cubeBoundary {n : ℕ} (G X : Finset (Finset (Fin n))) : ℕ :=
      ((X ×ˢ (G \ X)).filter fun p : Finset (Fin n) × Finset (Fin n) =>
        ((univ : Finset (Fin n)).filter fun i => ¬ (i ∈ p.1 ↔ i ∈ p.2)).card = 1).card
    (∀ {n : ℕ} (X : Finset (Finset (Fin (n+1)))),
      X.card = (fiber false X).card + (fiber true X).card) ∧
    (∀ {n : ℕ} (G X : Finset (Finset (Fin (n+1)))),
      cubeBoundary G X =
        cubeBoundary (fiber false G) (fiber false X) + cubeBoundary (fiber true G) (fiber true X) +
        ((fiber false X ∩ fiber true (G \ X)).card + (fiber false (G \ X) ∩ fiber true X).card)) := by
  intro liftLayer fiber cubeBoundary
  have mem_fiber {n : ℕ} {b : Bool} {X : Finset (Finset (Fin (n+1)))}
      {S : Finset (Fin n)} : S ∈ fiber b X ↔ liftLayer b S ∈ X := by
    simp [fiber]
  have succ_mem_liftLayer {n : ℕ} (b : Bool) (S : Finset (Fin n)) (i : Fin n) :
      i.succ ∈ liftLayer b S ↔ i ∈ S := by
    cases b <;> simp [liftLayer, Finset.mem_map]
  have zero_mem_liftLayer {n : ℕ} (b : Bool) (S : Finset (Fin n)) :
      0 ∈ liftLayer b S ↔ b = true := by
    cases b <;> simp [liftLayer, Finset.mem_map]
  have fiber_sdiff {n : ℕ} (b : Bool) (G X : Finset (Finset (Fin (n+1)))) :
      fiber b (G \ X) = fiber b G \ fiber b X := by
    ext S
    simp [mem_fiber]
  let layerEquiv (n : ℕ) : Bool × Finset (Fin n) ≃ Finset (Fin (n+1)) :=
    { toFun p := liftLayer p.1 p.2
      invFun S := (decide (0 ∈ S), univ.filter fun i => i.succ ∈ S)
      left_inv := by
        rintro ⟨b,S⟩
        apply Prod.ext
        · change decide (0 ∈ liftLayer b S) = b
          cases b <;> simp [zero_mem_liftLayer]
        · apply Finset.ext
          intro i
          simp [succ_mem_liftLayer]
      right_inv := by
        intro S
        apply Finset.ext
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [zero_mem_liftLayer]
        · simp [succ_mem_liftLayer] }
  have sum_fibers {n : ℕ} (X : Finset (Finset (Fin (n+1))))
      (f : Finset (Fin (n+1)) → ℕ) :
      ∑ S ∈ X, f S = (∑ S ∈ fiber false X, f (liftLayer false S)) +
        ∑ S ∈ fiber true X, f (liftLayer true S) := by
    let F (S : Finset (Fin (n+1))) := if S ∈ X then f S else 0
    calc
      _ = ∑ S, F S := (Fintype.sum_extend_by_zero X f).symm
      _ = ∑ p : Bool × Finset (Fin n), F (layerEquiv n p) := ((layerEquiv n).sum_comp F).symm
      _ = _ := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
        simp only [fiber, sum_filter]
        rfl
  have card_eq_fiber_add {n : ℕ} (X : Finset (Finset (Fin (n+1)))) :
      X.card = (fiber false X).card + (fiber true X).card := by
    simpa using sum_fibers X (fun _ => 1)
  let changes {n : ℕ} (S T : Finset (Fin n)) : ℕ :=
    (univ.filter fun i => ¬ (i ∈ S ↔ i ∈ T)).card
  have changes_zero {n : ℕ} (S T : Finset (Fin n)) :
      changes S T = 0 ↔ S = T := by
    classical
    simp [changes, Finset.ext_iff]
  have changes_lift {n : ℕ} (b c : Bool) (S T : Finset (Fin n)) :
      changes (liftLayer b S) (liftLayer c T) = (if b = c then 0 else 1) + changes S T := by
    dsimp only [changes]
    rw [Fin.card_filter_univ_succ']
    cases b <;> cases c <;> simp [succ_mem_liftLayer, zero_mem_liftLayer]
  let edge {n : ℕ} (S T : Finset (Fin n)) : ℕ := if changes S T = 1 then 1 else 0
  have edge_lift_same {n : ℕ} (b : Bool) (S T : Finset (Fin n)) :
      edge (liftLayer b S) (liftLayer b T) = edge S T := by
    simp [edge, changes_lift]
  have edge_lift_ne {n : ℕ} (b c : Bool) (h : b ≠ c) (S T : Finset (Fin n)) :
      edge (liftLayer b S) (liftLayer c T) = if S = T then 1 else 0 := by
    have he : changes (liftLayer b S) (liftLayer c T) = 1 ↔ S = T := by
      rw [changes_lift, if_neg h, ← changes_zero]
      omega
    simp only [edge, he]
  let between {n : ℕ} (A B : Finset (Finset (Fin n))) : ℕ :=
    ∑ S ∈ A, ∑ T ∈ B, edge S T
  have cubeBoundary_eq_between {n : ℕ} (G X : Finset (Finset (Fin n))) :
      cubeBoundary G X = between X (G \ X) := by
    dsimp only [cubeBoundary, between]
    rw [Finset.card_filter, Finset.sum_product]
  let layerPair {n : ℕ} (b c : Bool) (A B : Finset (Finset (Fin n))) : ℕ :=
    ∑ S ∈ A, ∑ T ∈ B, edge (liftLayer b S) (liftLayer c T)
  have between_split {n : ℕ} (X Y : Finset (Finset (Fin (n+1)))) :
      between X Y =
        (layerPair false false (fiber false X) (fiber false Y) +
         layerPair false true (fiber false X) (fiber true Y)) +
        (layerPair true false (fiber true X) (fiber false Y) +
         layerPair true true (fiber true X) (fiber true Y)) := by
    dsimp only [between, layerPair]
    rw [sum_fibers X]
    simp_rw [sum_fibers Y, sum_add_distrib]
  have layerPair_same {n : ℕ} (b : Bool) (A B : Finset (Finset (Fin n))) :
      layerPair b b A B = between A B := by
    simp only [layerPair, between, edge_lift_same]
  have layerPair_ne {n : ℕ} (b c : Bool) (h : b ≠ c) (A B : Finset (Finset (Fin n))) :
      layerPair b c A B = (A ∩ B).card := by
    calc
      _ = ∑ S ∈ A, if S ∈ B then 1 else 0 := by
        dsimp only [layerPair]
        apply Finset.sum_congr rfl
        intro S _
        simp only [edge_lift_ne b c h, sum_ite_eq]
      _ = _ := by rw [← card_filter, filter_mem_eq_inter]
  have cubeBoundary_split {n : ℕ} (G X : Finset (Finset (Fin (n+1)))) :
      cubeBoundary G X =
        cubeBoundary (fiber false G) (fiber false X) + cubeBoundary (fiber true G) (fiber true X) +
        ((fiber false X ∩ fiber true (G \ X)).card + (fiber false (G \ X) ∩ fiber true X).card) := by
    rw [cubeBoundary_eq_between G X, between_split]
    simp only [layerPair_same, layerPair_ne false true (by decide), layerPair_ne true false (by decide),
      cubeBoundary_eq_between, fiber_sdiff, inter_comm (fiber true X) (fiber false G \ fiber false X)]
    omega
  exact ⟨@card_eq_fiber_add, @cubeBoundary_split⟩

/-! ## Induction for the full, punctured and chain-deleted cubes -/

set_option maxHeartbeats 2400000 in
private theorem graph_estimate :
    let chainCube (n : ℕ) : Finset (Finset (Fin n)) :=
      univ.filter fun S => ∃ i ∈ S, ∃ j ∉ S, j < i
    let cubeBoundary {n : ℕ} (G X : Finset (Finset (Fin n))) : ℕ :=
      ((X ×ˢ (G \ X)).filter fun p : Finset (Fin n) × Finset (Fin n) =>
        ((univ : Finset (Fin n)).filter fun i => ¬ (i ∈ p.1 ↔ i ∈ p.2)).card = 1).card
    (∀ n : ℕ, (chainCube n).card + (n+1) = 2^n) ∧
    (∀ (m : ℕ), 2 ≤ m → ∀ X ⊆ chainCube m,
      min (min X.card (chainCube m \ X).card) (2^(m-1)-m) ≤ cubeBoundary (chainCube m) X) := by
  intro chainCube cubeBoundary
  let liftLayer {n : ℕ} (b : Bool) (S : Finset (Fin n)) : Finset (Fin (n+1)) :=
    if b then insert 0 (S.map (Fin.succEmb n)) else S.map (Fin.succEmb n)
  let fiber {n : ℕ} (b : Bool) (X : Finset (Finset (Fin (n+1)))) : Finset (Finset (Fin n)) :=
    univ.filter fun S => liftLayer b S ∈ X
  have mem_fiber {n : ℕ} {b : Bool} {X : Finset (Finset (Fin (n+1)))}
      {S : Finset (Fin n)} : S ∈ fiber b X ↔ liftLayer b S ∈ X := by
    simp [fiber]
  have succ_mem_liftLayer {n : ℕ} (b : Bool) (S : Finset (Fin n)) (i : Fin n) :
      i.succ ∈ liftLayer b S ↔ i ∈ S := by
    cases b <;> simp [liftLayer, Finset.mem_map]
  have zero_mem_liftLayer {n : ℕ} (b : Bool) (S : Finset (Fin n)) :
      0 ∈ liftLayer b S ↔ b = true := by
    cases b <;> simp [liftLayer, Finset.mem_map]
  have fiber_sdiff {n : ℕ} (b : Bool) (G X : Finset (Finset (Fin (n+1)))) :
      fiber b (G \ X) = fiber b G \ fiber b X := by
    ext S
    simp [mem_fiber]
  have card_eq_fiber_add {n : ℕ} (X : Finset (Finset (Fin (n+1)))) :
      X.card = (fiber false X).card + (fiber true X).card := coordinate_split.1 X
  have cubeBoundary_split {n : ℕ} (G X : Finset (Finset (Fin (n+1)))) :
      cubeBoundary G X =
        cubeBoundary (fiber false G) (fiber false X) + cubeBoundary (fiber true G) (fiber true X) +
        ((fiber false X ∩ fiber true (G \ X)).card + (fiber false (G \ X) ∩ fiber true X).card) := coordinate_split.2 G X
  let holeCube (hole : Bool) (n : ℕ) : Finset (Finset (Fin n)) :=
    if hole then univ.erase ∅ else univ
  let holeCount (b : Bool) : ℕ := if b then 1 else 0
  have hole_card (b : Bool) (n : ℕ) : (holeCube b n).card + holeCount b = 2^n := by
    cases b <;> simp [holeCube, holeCount, Finset.card_erase_of_mem, Nat.one_le_two_pow]
  have fiber_mono {n : ℕ} (b : Bool) {X G : Finset (Finset (Fin (n+1)))} (hx : X ⊆ G) :
      fiber b X ⊆ fiber b G := fun _ h => mem_fiber.mpr (hx (mem_fiber.mp h))
  have fiber_chain_false (n : ℕ) : fiber false (chainCube (n+1)) = holeCube true n := by
    ext S
    simp [mem_fiber, succ_mem_liftLayer, zero_mem_liftLayer, chainCube, holeCube, Fin.exists_fin_succ, ← Finset.nonempty_iff_ne_empty, Finset.Nonempty]
  have fiber_chain_true (n : ℕ) : fiber true (chainCube (n+1)) = chainCube n := by
    ext S
    simp [mem_fiber, succ_mem_liftLayer, zero_mem_liftLayer, chainCube, Fin.exists_fin_succ]
  have lift_empty_iff {n : ℕ} (b : Bool) (S : Finset (Fin n)) :
      liftLayer b S = ∅ ↔ b = false ∧ S = ∅ := by
    cases b <;> simp [liftLayer]
  have fiber_hole_false (b : Bool) (n : ℕ) : fiber false (holeCube b (n+1)) = holeCube b n := by
    ext S
    cases b <;> simp [mem_fiber, holeCube, lift_empty_iff]
  have fiber_hole_true (b : Bool) (n : ℕ) : fiber true (holeCube b (n+1)) = holeCube false n := by
    ext S
    cases b <;> simp [mem_fiber, holeCube, lift_empty_iff]
  have chain_sub_punctured (n : ℕ) : chainCube n ⊆ holeCube true n := by
    intro S h
    obtain ⟨i, hi, _⟩ := (mem_filter.mp h).2
    simpa [holeCube] using (show S ≠ ∅ from fun he => by simp [he] at hi)
  have chain_count (n : ℕ) : (chainCube n).card+(n+1) = 2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      have hs := card_eq_fiber_add (chainCube (n+1))
      rw [fiber_chain_false, fiber_chain_true] at hs
      have hp := hole_card true n
      change (holeCube true n).card + 1 = 2^n at hp
      rw [pow_succ]
      omega
  let SmallCut {n : ℕ} (G X : Finset (Finset (Fin n))) : ℕ :=
    min X.card (G \ X).card
  let HoleBounds (m : ℕ) (b : Bool) : Prop :=
    ∀ X ⊆ holeCube b m, SmallCut (holeCube b m) X ≤ cubeBoundary (holeCube b m) X ∧
      (2^(m-1)-m < SmallCut (holeCube b m) X →
        2^(m-1)-holeCount b ≤ cubeBoundary (holeCube b m) X)
  let ChainBounds (m : ℕ) : Prop := ∀ X ⊆ chainCube m,
    min (SmallCut (chainCube m) X) (2^(m-1)-m) ≤ cubeBoundary (chainCube m) X
  have split_facts {m : ℕ} (G X : Finset (Finset (Fin (m+1)))) (hX : X ⊆ G)
      (P Q : Finset (Finset (Fin m))) (hP : fiber false G = P) (hQ : fiber true G = Q) :
      let L := fiber false X
      let U := fiber true X
      L ⊆ P ∧ U ⊆ Q ∧ X.card = L.card+U.card ∧
        (G \ X).card = (P \ L).card+(Q \ U).card ∧
        cubeBoundary G X = cubeBoundary P L + cubeBoundary Q U +
          ((L ∩ (Q \ U)).card+((P \ L) ∩ U).card) := by
    dsimp only
    refine ⟨hP ▸ fiber_mono false hX, hQ ▸ fiber_mono true hX, card_eq_fiber_add X, ?_, ?_⟩
    · simpa only [fiber_sdiff,hP,hQ] using card_eq_fiber_add (G \ X)
    · simpa only [fiber_sdiff,hP,hQ] using cubeBoundary_split G X
  have hole_bounds_succ (m : ℕ) (hm : 1 ≤ m) (prev : ∀ b, HoleBounds m b)
      (b : Bool) : HoleBounds (m+1) b := by
    intro X hx
    let P := holeCube b m
    let Q := holeCube false m
    let L := fiber false X
    let U := fiber true X
    let R := P \ L
    let V := Q \ U
    let w := (L ∩ V).card + (R ∩ U).card
    obtain ⟨hl,hu,hs,hcomp,he⟩ := split_facts _ X hx P Q (fiber_hole_false b m) (fiber_hole_true b m)
    change L ⊆ P at hl
    change U ⊆ Q at hu
    have hlr : L ∪ R = P := by rw [union_comm]; exact sdiff_union_of_subset hl
    have huv : U ∪ V = Q := by rw [union_comm]; exact sdiff_union_of_subset hu
    have hPsubQ : P ⊆ Q := by simp [Q,holeCube]
    have hdelta : (Q \ P).card = holeCount b := by
      have hp : P.card + holeCount b = 2^m := hole_card b m
      have hq : Q.card + 0 = 2^m := hole_card false m
      have hdiff := card_sdiff_add_card_eq_card hPsubQ
      omega
    have hcrossL : L.card ≤ U.card + w := by
      have hcov : L ⊆ (U ∪ V) ∪ (∅ : Finset (Finset (Fin m))) := by simpa [huv] using hl.trans hPsubQ
      have h := card_le_matching L U V ∅ hcov
      simp only [card_empty, add_zero, inter_comm V L] at h
      dsimp [w]; omega
    have hcrossU : U.card ≤ L.card + w + holeCount b := by
      have hcov : U ⊆ (L ∪ R) ∪ (Q \ P) := by
        rw [hlr, union_comm, sdiff_union_of_subset hPsubQ]
        exact hu
      have h := card_le_matching U L R (Q \ P) hcov
      rw [hdelta] at h
      dsimp [w]; omega
    have ⟨hmh, hpw⟩ := powFacts m hm
    have hp := hole_card b m
    have hq := hole_card false m
    change P.card + holeCount b = 2^m at hp
    change Q.card + 0 = 2^m at hq
    have hls : R.card+L.card = P.card := card_sdiff_add_card_eq_card hl
    have hus : V.card+U.card = Q.card := card_sdiff_add_card_eq_card hu
    have hδ : holeCount b ≤ 1 := by cases b <;> decide
    obtain ⟨hpl, hpn⟩ := prev b L hl
    obtain ⟨hqu, hqn⟩ := prev false U hu
    have h := cube_profile_step (2^(m-1)) m (holeCount b) L.card R.card U.card V.card
      (cubeBoundary P L) (cubeBoundary Q U) w hm hmh hδ (by omega) (by omega)
      hpl hpn hqu (fun ht => by simpa only [show holeCount false = 0 by rfl, Nat.sub_zero] using hqn ht) hcrossL hcrossU
    simpa only [SmallCut,hs,hcomp,he,Nat.add_sub_cancel,hpw,L,R,U,V,w] using h
  have hole_bounds (m : ℕ) (hm : 1 ≤ m) : ∀ b, HoleBounds m b := by
    induction m, hm using Nat.le_induction with
    | base => intro b; cases b <;> dsimp only [HoleBounds] <;> decide +kernel
    | succ k hk ih => exact hole_bounds_succ k hk ih
  have chain_bounds_succ (m : ℕ) (hm : 2 ≤ m) (prev : ChainBounds m) : ChainBounds (m+1) := by
    intro X hx
    let P := holeCube true m
    let Q := chainCube m
    let L := fiber false X
    let U := fiber true X
    let R := P \ L
    let V := Q \ U
    obtain ⟨hl,hu,hs,hcomp,he⟩ := split_facts _ X hx P Q (fiber_chain_false m) (fiber_chain_true m)
    change L ⊆ P at hl
    change U ⊆ Q at hu
    have hlr : L ∪ R = P := by rw [union_comm]; exact sdiff_union_of_subset hl
    have huv : U ∪ V = Q := by rw [union_comm]; exact sdiff_union_of_subset hu
    have hcov : U ∪ V ⊆ L ∪ R := by rw [hlr,huv]; exact chain_sub_punctured _
    have ⟨hmh,hpw⟩ := powFacts m (by omega)
    have hp := hole_card true m
    change P.card + 1 = 2^m at hp
    have hq := chain_count m
    change Q.card + (m+1) = 2^m at hq
    have hr : R.card+L.card = P.card := card_sdiff_add_card_eq_card hl
    have hv : V.card+U.card = Q.card := card_sdiff_add_card_eq_card hu
    obtain ⟨hpl,hpn⟩ := hole_bounds m (by omega) true L hl
    have h := partitioned_layer_cut (2^(m-1)) m (cubeBoundary P L) (cubeBoundary Q U)
      L R U V (by positivity) hmh (by omega) (by omega) hcov hpl hpn (prev U hu)
    have hcap : 2^((m+1)-1)-(m+1) = 2*2^(m-1)-m-1 := by rw [Nat.add_sub_cancel,hpw]; omega
    simpa only [SmallCut,hs,hcomp,he,hcap,L,R,U,V] using h
  have chain_bounds (m : ℕ) (hm : 2 ≤ m) : ChainBounds m := by
    induction m, hm using Nat.le_induction with
    | base => intro X _; simp
    | succ k hk ih => exact chain_bounds_succ k hk ih
  exact ⟨chain_count, chain_bounds⟩

/-! ## The corank-two case and the reduction -/

private theorem marc_corank_two {d : ℕ} (hd : 1 ≤ d)
    (normal : Fin (d+2) → Fin d → ℝ) (offset : Fin (d+2) → ℝ)
    (hgp : GeneralPosition normal offset) (S : Finset (Fin (d+2) → Bool))
    (hsub : S ⊆ chambers normal offset) (hhalf : 2*S.card ≤ (chambers normal offset).card)
    (k : ℝ) (hk : (d:ℝ)-1 ≤ k) (hs : (S.card:ℝ) = binomialSum k (d+1)) :
    binomialSum k d ≤ (boundaryCard (chambers normal offset) S : ℝ) := by
  let chainCube (n : ℕ) : Finset (Finset (Fin n)) :=
    univ.filter fun S => ∃ i ∈ S, ∃ j ∉ S, j < i
  let cubeBoundary {n : ℕ} (G X : Finset (Finset (Fin n))) : ℕ :=
    ((X ×ˢ (G \ X)).filter fun p : Finset (Fin n) × Finset (Fin n) =>
      ((univ : Finset (Fin n)).filter fun i => ¬ (i ∈ p.1 ↔ i ∈ p.2)).card = 1).card
  have boundary_transport {n : ℕ} (E : (Fin n → Bool) ≃ Finset (Fin n))
      (all selected : Finset (Fin n → Bool)) (G : Finset (Finset (Fin n)))
      (hG : ∀ s, s ∈ all ↔ E s ∈ G)
      (hE : ∀ s t, (∃! i, s i ≠ t i) ↔ ∃! i, ¬ (i ∈ E s ↔ i ∈ E t)) :
      boundaryCard all selected = cubeBoundary G (selected.map E.toEmbedding) := by
    classical
    dsimp only [boundaryCard, cubeBoundary]
    apply card_equiv (E.prodCongr E)
    rintro ⟨s,t⟩
    simp only [card_eq_one_iff_existsUnique, mem_filter, mem_univ, true_and, mem_product,
      mem_sdiff, Equiv.prodCongr_apply, Prod.map_apply, mem_map_equiv, Equiv.symm_apply_apply, hG, hE]
  obtain ⟨E, hmem, hadj⟩ := chamber_graph_equiv normal offset hgp
  have hmem' : ∀ s, s ∈ chambers normal offset ↔ E s ∈ chainCube (d+2) := hmem
  have hcard := card_equiv E hmem'
  let X := S.map E.toEmbedding
  have hX : X ⊆ chainCube (d+2) := by
    intro x hx
    rw [mem_map_equiv] at hx
    simpa using (hmem' (E.symm x)).mp (hsub hx)
  have hhalf' : 2*X.card ≤ (chainCube (d+2)).card := by simpa [X, ← hcard] using hhalf
  have hcut := graph_estimate.2 (d+2) (by omega) X hX
  have hsize := card_sdiff_add_card_eq_card hX
  have hle : X.card ≤ (chainCube (d+2) \ X).card := by omega
  change min (min X.card (chainCube (d+2) \ X).card) (2^(d+2-1)-(d+2)) ≤
    cubeBoundary (chainCube (d+2)) X at hcut
  rw [min_eq_left hle, show d+2-1 = d+1 by omega, ← boundary_transport E _ S _ hmem' hadj] at hcut
  have hcount : (chambers normal offset).card + (d+3) = 2^(d+2) := by
    rw [hcard]
    exact graph_estimate.1 (d+2)
  exact of_chain_cut hd normal offset S hcount hhalf (by simpa only [X, card_map] using hcut) k hk hs

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2604_01061.main := by
  intro small large d n hd
  by_cases hs : n ≤ d + 1
  · exact small d n hd hs
  by_cases hl : d + 3 ≤ n
  · exact large d n hd hl
  have he : n = d + 2 := by omega
  subst n
  exact marc_corank_two hd

end OMA.R_arxiv_2604_01061_R3
