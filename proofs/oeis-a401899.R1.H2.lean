import OMAReductions.R_oeis_a401899_R1

-- Parent proof proofs/oeis-a401899.lean by @manolosake reused below (OMA.solution renamed OMA.reusedParent).

-- Credit: @manolosake

/-!
# Spectrum of the Fibonacci-weighted cycle

Scott Foltz conjectured the finite and infinite formulas in OEIS A401899.
The periodic and twisted boundary problems give the two spectral counts.
Cayley–Hamilton and the Fibonacci substitution detect all multiple eigenvalues
at the infinite family of lengths. For the remaining finite lengths an integer
certificate and a bound on the roots of a monic polynomial exclude any
additional common zero of the four transfer entries.
-/

namespace FibcycleFloquet

open Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

def forward (M : ℕ → Matrix ι ι K) : ℕ → Matrix ι ι K
  | 0 => 1
  | k+1 => M k * forward M k

theorem forward_as_product (M : ℕ → Matrix ι ι K) (n : ℕ) :
    forward M n = ((List.range n).map M).reverse.prod := by
  induction n with
  | zero => rfl
  | succ n h => simp [forward,h,List.range_succ]

def phase (z : K) {N : ℕ} (k : Fin (N+1)) : K := if k=Fin.last N then z else 1

def paths (N : ℕ) (M : ℕ → Matrix ι ι K) (z : K) : Submodule K (Fin (N+1) → ι → K) where
  carrier := {v | ∀ k, (M k.val) *ᵥ v k = phase z k • v (finRotate (N+1) k)}
  zero_mem' := by intro k; simp
  add_mem' := by intro a b ha hb k; simpa only [Pi.add_apply,Matrix.mulVec_add,smul_add] using congrArg₂ (·+·) (ha k) (hb k)
  smul_mem' := by
    intro t a ha k
    change (M k.val) *ᵥ (t • a k) = phase z k • (t • a (finRotate (N+1) k))
    rw [Matrix.mulVec_smul, ha k, smul_comm]

def fixed (N : ℕ) (M : ℕ → Matrix ι ι K) (z : K) : Submodule K (ι → K) where
  carrier := {u | forward M (N+1) *ᵥ u = z • u}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change forward M (N+1) *ᵥ (a+b) = z • (a+b)
    simpa only [Matrix.mulVec_add,smul_add] using congrArg₂ (·+·) ha hb
  smul_mem' := by
    intro t a ha
    change forward M (N+1) *ᵥ (t • a) = z • t • a
    rw [Matrix.mulVec_smul, show forward M (N+1) *ᵥ a = z • a from ha, smul_comm]

theorem interior {N : ℕ} (j : Fin N) : finRotate (N+1) j.castSucc = j.succ := finRotate_of_lt j.isLt

theorem path_from_initial {N : ℕ} {M : ℕ → Matrix ι ι K} {z : K} (u : paths N M z) (k : Fin (N+1)) :
    u.val k = forward M k.val *ᵥ u.val 0 := by
  induction k using Fin.induction with
  | zero => simp [forward]
  | succ j ih =>
    have h := u.prop j.castSucc
    rw [interior, phase, if_neg (Fin.castSucc_ne_last j), one_smul] at h
    rw [← h, ih, Matrix.mulVec_mulVec]
    rfl

theorem initial_fixed {N : ℕ} {M : ℕ → Matrix ι ι K} {z : K} (u : paths N M z) :
    u.val 0 ∈ fixed N M z := by
  have h := u.prop (Fin.last N)
  rw [finRotate_last, phase, if_pos rfl, path_from_initial u (Fin.last N), Matrix.mulVec_mulVec] at h
  exact h

theorem path_of_fixed {N : ℕ} {M : ℕ → Matrix ι ι K} {z : K} (u : fixed N M z) :
    (fun k : Fin (N+1) => forward M k.val *ᵥ u.val) ∈ paths N M z := by
  intro k
  induction k using Fin.lastCases with
  | last =>
    rw [finRotate_last, phase, if_pos rfl, Matrix.mulVec_mulVec]
    simpa [forward] using (show forward M (N+1) *ᵥ u.val = z • u.val from u.prop)
  | cast j =>
    rw [interior, phase, if_neg (Fin.castSucc_ne_last j), one_smul, Matrix.mulVec_mulVec]
    rfl

/-- Evaluation at the initial vertex is a linear equivalence, including at singular spectral values. -/
def initialEquiv (N : ℕ) (M : ℕ → Matrix ι ι K) (z : K) : paths N M z ≃ₗ[K] fixed N M z where
  toFun u := ⟨u.val 0, initial_fixed u⟩
  invFun u := ⟨fun k => forward M k.val *ᵥ u.val, path_of_fixed u⟩
  left_inv u := by apply Subtype.ext; funext k; exact (path_from_initial u k).symm
  right_inv u := by apply Subtype.ext; simp [forward]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end FibcycleFloquet

namespace FibcycleOperator

open Matrix Fintype
open scoped BigOperators

variable {K ι : Type*} [RCLike K] [Fintype ι] [DecidableEq ι]

noncomputable def column (ρ : Equiv.Perm ι) (φ : ι → K) (j : ι) : ι → K :=
  (Pi.single j 1 : ι → K) - star (φ j) • Pi.single (ρ j) 1

noncomputable def row (ρ : Equiv.Perm ι) (φ : ι → K) (j : ι) : ι → K :=
  (Pi.single j 1 : ι → K) - φ j • Pi.single (ρ j) 1

noncomputable def lap (ρ : Equiv.Perm ι) (φ : ι → K) (w : ι → ℝ) : Matrix ι ι K :=
  ∑ j : ι, (w j : K) • vecMulVec (column ρ φ j) (row ρ φ j)

omit [Fintype ι] in
theorem colstar (ρ : Equiv.Perm ι) (φ : ι → K) (i j : ι) :
    star (column ρ φ j i) = row ρ φ j i := by
  have singleFixed (k : ι) : star ((Pi.single k 1 : ι → K) i) = (Pi.single k 1 : ι → K) i := by
    rw [Pi.single_apply]; split <;> simp
  simp only [column,row,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,star_sub,star_mul,
    star_star,singleFixed]
  ring

theorem hermitian (ρ : Equiv.Perm ι) (φ : ι → K) (w : ι → ℝ) : (lap ρ φ w).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [lap,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,map_sum,RCLike.star_def]
  apply Finset.sum_congr rfl
  intro k _
  have h₁ := colstar ρ φ j k
  have h₂ : star (row ρ φ k i) = column ρ φ k i := by rw [←colstar,star_star]
  have hw : star (w k : K) = (w k : K) := RCLike.conj_ofReal _
  change star ((w k : K)*(column ρ φ k j * row ρ φ k i)) = _
  rw [star_mul,star_mul,h₁,h₂,hw]
  ring

theorem row_dot (ρ : Equiv.Perm ι) (φ : ι → K) (j : ι) (v : ι → K) :
    row ρ φ j ⬝ᵥ v = v j - φ j * v (ρ j) := by
  simp [row,sub_dotProduct,smul_dotProduct,single_dotProduct]

noncomputable def flux (ρ : Equiv.Perm ι) (φ : ι → K) (w : ι → ℝ) (v : ι → K) (j : ι) : K :=
  (w j : K)*(φ j*v (ρ j)-v j)

theorem mul_apply (ρ : Equiv.Perm ι) (φ : ι → K) (w : ι → ℝ) (v : ι → K) (i : ι) :
    (lap ρ φ w *ᵥ v) i = star (φ (ρ.symm i))*flux ρ φ w v (ρ.symm i) - flux ρ φ w v i := by
  simp only [lap,Matrix.sum_mulVec,Finset.sum_apply,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,row_dot,
    Pi.smul_apply,smul_eq_mul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op]
  have expand (j : ι) :
      (w j : K)*(column ρ φ j i*(v j-φ j*v (ρ j))) =
      (if j=ρ.symm i then star (φ j)*flux ρ φ w v j else 0) -
        (if j=i then flux ρ φ w v j else 0) := by
    have hi : i = ρ j ↔ j = ρ.symm i := (eq_comm.trans ρ.eq_symm_apply.symm)
    simp only [column,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,hi,
      eq_comm (a:=i) (b:=j),flux]
    split_ifs <;> ring
  simp_rw [expand,Finset.sum_sub_distrib]
  simp

end FibcycleOperator

namespace FibcycleCoordinates

open Matrix FibcycleFloquet FibcycleOperator

variable {K : Type*} [RCLike K]

noncomputable def step (w : ℕ → ℝ) (r : K) (j : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  let s : K := (w j : K)⁻¹
  !![1-s*r,s;-r,1]

abbrev rot (N : ℕ) : Equiv.Perm (Fin (N+1)) := finRotate (N+1)

noncomputable def operator (N : ℕ) (z : K) (w : ℕ → ℝ) :=
  lap (rot N) (phase z) (fun k => w k.val)

noncomputable def current {N : ℕ} (z : K) (w : ℕ → ℝ) (v : Fin (N+1) → K) (k : Fin (N+1)) : K :=
  star (phase z ((rot N).symm k)) * flux (rot N) (phase z) (fun i => w i.val) v ((rot N).symm k)

noncomputable def field {N : ℕ} (z : K) (w : ℕ → ℝ) (v : Fin (N+1) → K) (k : Fin (N+1)) : Fin 2 → K :=
  ![v k,current z w v k]

theorem unit_phase {N : ℕ} {z : K} (hz : z*star z = 1) (k : Fin (N+1)) :
    phase z k * star (phase z k) = 1 := by
  by_cases h : k = Fin.last N
  · simp only [phase,if_pos h,hz]
  · simp only [phase,if_neg h,star_one,mul_one]

theorem current_next {N : ℕ} {z : K} (hz : z*star z = 1) (w : ℕ → ℝ) (v : Fin (N+1) → K)
    (k : Fin (N+1)) : phase z k*current z w v (rot N k) =
      flux (rot N) (phase z) (fun i => w i.val) v k := by
  simp only [current,Equiv.symm_apply_apply,←mul_assoc,unit_phase hz,one_mul]

theorem coord {N : ℕ} (z r : K) (w : ℕ → ℝ) (x : Fin (N+1) → Fin 2 → K) :
    x ∈ paths N (step w r) z ↔ ∀ k : Fin (N+1),
      ((1-(w k.val : K)⁻¹*r)*x k 0+(w k.val : K)⁻¹*x k 1 = phase z k*x (rot N k) 0) ∧
      (-r*x k 0+x k 1 = phase z k*x (rot N k) 1) := by
  constructor
  · intro h k
    have h₀ := congrFun (h k) 0
    have h₁ := congrFun (h k) 1
    simpa [step,Matrix.mulVec, dotProduct,Fin.sum_univ_two,rot] using And.intro h₀ h₁
  · intro h k
    obtain ⟨a,b⟩ := h k
    funext i; fin_cases i
    · simpa [step,Matrix.mulVec,dotProduct,Fin.sum_univ_two,rot] using a
    · simpa [step,Matrix.mulVec,dotProduct,Fin.sum_univ_two,rot] using b

theorem field_is_path {N : ℕ} {z : K} (hz : z*star z = 1) {r : K} {w : ℕ → ℝ}
    (hw : ∀ j, (w j : K) ≠ 0) {v : Fin (N+1) → K}
    (hv : v ∈ Module.End.eigenspace (operator N z w).mulVecLin r) : field z w v ∈ paths N (step w r) z := by
  rw [coord]
  intro k
  have e := congrFun (Module.End.mem_eigenspace_iff.mp hv) k
  change (lap (rot N) (phase z) (fun i => w i.val) *ᵥ v) k = r*v k at e
  rw [FibcycleOperator.mul_apply] at e
  change current z w v k - flux (rot N) (phase z) (fun i => w i.val) v k = r*v k at e
  have eqf : -r*v k+current z w v k = flux (rot N) (phase z) (fun i => w i.val) v k := by linear_combination e
  change (_ * v k + _ * current z w v k = phase z k * v (rot N k)) ∧
    (-r * v k + current z w v k = phase z k * current z w v (rot N k))
  refine ⟨?_,eqf.trans (current_next hz w v k).symm⟩
  dsimp only [flux] at eqf
  field_simp [hw k.val]
  linear_combination eqf

theorem path_recovers {N : ℕ} {z r : K} (hz : z*star z = 1) {w : ℕ → ℝ}
    (hw : ∀ j, (w j : K) ≠ 0) {x : Fin (N+1) → Fin 2 → K} (hx : x ∈ paths N (step w r) z) :
    (∀ k, x k 1 = current z w (fun j => x j 0) k) ∧
    (fun j => x j 0) ∈ Module.End.eigenspace (operator N z w).mulVecLin r := by
  have equations := (coord z r w x).mp hx
  let v := fun j => x j 0
  have fluxOut (k : Fin (N+1)) (hw : (w k.val : K) ≠ 0) :
      flux (rot N) (phase z) (fun i => w i.val) v k = -r*v k+x k 1 := by
    have a := (equations k).1
    dsimp only [flux,v]
    field_simp [hw] at a
    linear_combination -a
  have recovered (k : Fin (N+1)) : x k 1 = current z w v k := by
    let p := (rot N).symm k
    have e : rot N p = k := (rot N).apply_symm_apply k
    have a := (equations p).2
    have b := fluxOut p (hw p.val)
    change flux (rot N) (phase z) (fun i => w i.val) v p = -r*x p 0+x p 1 at b
    rw [←b,e] at a
    change x k 1 = star (phase z p)*flux (rot N) (phase z) (fun i => w i.val) v p
    rw [a,←mul_assoc,mul_comm (star _) _,unit_phase hz,one_mul]
  refine ⟨recovered,Module.End.mem_eigenspace_iff.mpr ?_⟩
  funext k
  change (lap (rot N) (phase z) (fun i => w i.val) *ᵥ v) k = r*v k
  rw [FibcycleOperator.mul_apply]
  change current z w v k - flux (rot N) (phase z) (fun i => w i.val) v k = r*v k
  rw [←recovered,fluxOut _ (hw k.val)]
  ring

noncomputable def coordEquiv {N : ℕ} {z : K} (r : K) (hz : z*star z = 1) {w : ℕ → ℝ}
    (hw : ∀ j, (w j : K) ≠ 0) :
    Module.End.eigenspace (operator N z w).mulVecLin r ≃ₗ[K] paths N (step w r) z where
  toFun v := ⟨field z w v.val,field_is_path hz hw v.prop⟩
  invFun x := ⟨fun j => x.val j 0,(path_recovers hz hw x.prop).2⟩
  left_inv v := rfl
  right_inv x := by
    apply Subtype.ext
    funext k i
    fin_cases i
    · rfl
    · exact ((path_recovers hz hw x.prop).1 k).symm
  map_add' v u := by
    apply Subtype.ext
    funext k i
    fin_cases i
    · rfl
    · simp [field,current,flux]; ring
  map_smul' t v := by
    apply Subtype.ext
    funext k i
    fin_cases i
    · rfl
    · simp [field,current,flux]; ring

theorem rank_eq {N : ℕ} {z : K} (r : K) (hz : z*star z = 1) {w : ℕ → ℝ}
    (hw : ∀ j, (w j : K) ≠ 0) :
    Module.finrank K (Module.End.eigenspace (operator N z w).mulVecLin r) =
    Module.finrank K (Module.End.eigenspace (forward (step w r) (N+1)).mulVecLin z) := by
  let iso := (coordEquiv (N:=N) r hz hw).trans (initialEquiv N (step w r) z)
  have e : fixed N (step w r) z = Module.End.eigenspace (forward (step w r) (N+1)).mulVecLin z := by
    ext v
    change (forward (step w r) (N+1) *ᵥ v = z • v) ↔ _
    exact (Module.End.mem_eigenspace_iff (f:=(forward (step w r) (N+1)).mulVecLin) (μ:=z) (x:=v)).symm
  rw [←e]
  exact iso.finrank_eq

end FibcycleCoordinates

namespace FibcycleFixedRank

open Matrix Module

variable {K : Type*} [Field K]

abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K

theorem mem_eig {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (z : K) (v : ι → K) :
    v ∈ Module.End.eigenspace M.mulVecLin z ↔ M *ᵥ v = z • v := Module.End.mem_eigenspace_iff

theorem dim_le (M : Mat K) (z : K) : finrank K (Module.End.eigenspace M.mulVecLin z) ≤ 2 := by
  simpa using (Module.End.eigenspace M.mulVecLin z).finrank_le

theorem dim_two (M : Mat K) (z : K) : finrank K (Module.End.eigenspace M.mulVecLin z) = 2 ↔ M = z • 1 := by
  have eqtop : Module.End.eigenspace M.mulVecLin z = ⊤ ↔ M = z • 1 := by
    constructor
    · intro ht
      ext i j
      have e : (Pi.single j 1 : Fin 2 → K) ∈ Module.End.eigenspace M.mulVecLin z := ht ▸ Submodule.mem_top
      have h := congrFun ((mem_eig M z _).mp e) i
      by_cases h' : i=j <;> simpa [Matrix.mulVec_single_one,Matrix.col_apply,Matrix.smul_apply,Matrix.one_apply,Pi.single_apply,h',eq_comm] using h
    · rintro rfl
      apply top_unique
      intro u _
      rw [mem_eig,Matrix.smul_mulVec,Matrix.one_mulVec]
  constructor
  · intro h
    exact eqtop.mp (Submodule.eq_top_of_finrank_eq (by simpa using h))
  · intro h
    rw [eqtop.mpr h]; simp

theorem det_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (z : K) :
    (M-z • 1).det = 0 ↔ 0 < finrank K (Module.End.eigenspace M.mulVecLin z) := by
  classical
  rw [←Matrix.exists_mulVec_eq_zero_iff,Module.finrank_pos_iff]
  constructor
  · rintro ⟨v,hv,h⟩
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at h
    exact ⟨⟨⟨v,(mem_eig _ _ _).mpr h⟩,0,fun e => hv (congrArg Subtype.val e)⟩⟩
  · intro h
    obtain ⟨v,hv⟩ := exists_ne (0 : Module.End.eigenspace M.mulVecLin z)
    refine ⟨v.val,(fun h => hv (Subtype.ext h)),?_⟩
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,(mem_eig _ _ _).mp v.prop,sub_self]

theorem complex_twist (T : Mat ℝ) (ht : T.det=1) :
    let M := T.map (algebraMap ℝ ℂ)
    finrank ℂ (Module.End.eigenspace M.mulVecLin Complex.I) ≤ 1 ∧
    (0 < finrank ℂ (Module.End.eigenspace M.mulVecLin Complex.I) ↔ T.trace=0) := by
  let M := T.map (algebraMap ℝ ℂ)
  change finrank ℂ (Module.End.eigenspace M.mulVecLin Complex.I) ≤ 1 ∧
    (0 < finrank ℂ (Module.End.eigenspace M.mulVecLin Complex.I) ↔ T.trace=0)
  have hm : M.det = 1 := by simpa [M] using ((algebraMap ℝ ℂ).map_det T).symm.trans (by rw [ht,map_one])
  constructor
  · have h := dim_le M Complex.I
    have hn : M ≠ Complex.I • 1 := by
      intro he
      rw [he,Matrix.det_smul] at hm
      norm_num [Complex.I_sq] at hm
    have h' := (dim_two M Complex.I).not.mpr hn
    omega
  · rw [←det_zero]
    have he : (M - Complex.I • 1).det = -(Complex.I * (T.trace : ℂ)) := by
      have hh := congrArg (algebraMap ℝ ℂ) ht
      simp [Matrix.det_fin_two] at hh
      simp [Matrix.det_fin_two,Matrix.trace_fin_two,M,Matrix.map_apply]
      linear_combination hh + Complex.I_sq
    rw [he,neg_eq_zero,mul_eq_zero]
    simp

end FibcycleFixedRank

namespace FibcycleSpectralCount

open Finset

end FibcycleSpectralCount

namespace FibcycleEigenCount

open Matrix Module Finset

variable {K : Type*} [RCLike K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}

noncomputable def levels (hA : A.IsHermitian) : Fin n → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace_fin

noncomputable def euclidean (r : K) :
    Module.End.eigenspace A.toEuclideanLin r ≃ₗ[K] Module.End.eigenspace A.mulVecLin r where
  toFun v := ⟨WithLp.ofLp v.val, Module.End.mem_eigenspace_iff.mpr
    (congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp v.prop))⟩
  invFun v := ⟨WithLp.toLp 2 v.val, Module.End.mem_eigenspace_iff.mpr
    (congrArg (WithLp.toLp 2) (Module.End.mem_eigenspace_iff.mp v.prop))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_smul' _ _ := rfl
  map_add' _ _ := rfl

theorem count (hA : A.IsHermitian) (r : ℝ) :
    (univ.filter (fun j => levels hA j = r)).card =
      finrank K (Module.End.eigenspace A.mulVecLin (r:K)) := by
  classical
  have c := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).card_filter_eigenvalues_eq
    finrank_euclideanSpace_fin (r:K)
  rw [←(euclidean (A:=A) (r:K)).finrank_eq]
  refine Eq.trans (congrArg Finset.card (Finset.filter_congr ?_)) c
  intro j _
  exact (RCLike.ofReal_inj (K:=K)).symm

theorem in_range (hA : A.IsHermitian) (r : ℝ) :
    r ∈ Set.range (levels hA) ↔ 0 < finrank K (Module.End.eigenspace A.mulVecLin (r:K)) := by
  classical
  rw [←count hA,Finset.card_pos]
  simp [Finset.Nonempty,Set.mem_range]

theorem simple_count (hA : A.IsHermitian) (h : ∀ r : ℝ, finrank K (Module.End.eigenspace A.mulVecLin (r:K)) ≤ 1) :
    (Set.range (levels hA)).ncard = n := by
  classical
  apply (Set.ncard_range_of_injective ?_).trans (Nat.card_fin n)
  intro i j he
  by_contra ne
  have hi : i ∈ univ.filter (fun k => levels hA k = levels hA i) := by simp
  have hj : j ∈ univ.filter (fun k => levels hA k = levels hA i) := by simp [he]
  have b := Finset.one_lt_card.mpr ⟨i,hi,j,hj,ne⟩
  rw [count] at b
  have a := h (levels hA i)
  omega

end FibcycleEigenCount

namespace FibcycleSpectrum

open OMA.S_oeis_a401899 Matrix FibcycleFloquet FibcycleCoordinates Module
open FibcycleFixedRank (Mat)

theorem binary : ∀ j : ℕ, ∀ c ∈ fibStr j, c=0 ∨ c=1 :=
  Nat.twoStepInduction (by simp [fibStr]) (by simp [fibStr]) fun j h h' c hc => by
    change c ∈ fibStr (j+1) ++ fibStr j at hc
    rcases List.mem_append.mp hc with a | a
    · exact h' c a
    · exact h c a

theorem letter (j : ℕ) : fibWord j = 0 ∨ fibWord j = 1 := by
  unfold fibWord
  by_cases h : j < (fibStr (j+2)).length
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]; simp only [Option.getD_some]; exact binary _ _ (List.getElem_mem h)
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h)]

def weight (j : ℕ) : ℝ := ((1+fibWord j : ℕ):ℝ)

theorem nonzero {K : Type*} [RCLike K] (j : ℕ) : (weight j : K) ≠ 0 := by
  have p : 0 < weight j := by unfold weight; positivity
  exact_mod_cast p.ne'

noncomputable def edge (r : ℝ) (j : ℕ) : Mat ℝ :=
  let s : ℝ := if fibWord j=0 then 1 else 1/2
  !![1-s*r,s;-r,1]

noncomputable def raw (n : ℕ) (r : ℝ) : Mat ℝ := ((List.range n).map (edge r)).reverse.prod

theorem forward_real (n : ℕ) (r : ℝ) : forward (step weight r) n = raw n r := by
  have e : step weight r = edge r := by
    funext j
    rcases letter j with h | h <;> norm_num [step,edge,weight,h]
  rw [e,forward_as_product]; rfl

theorem forward_complex (n : ℕ) (r : ℝ) :
    forward (step weight (r:ℂ)) n = (raw n r).map (algebraMap ℝ ℂ) := by
  rw [←forward_real]
  induction n with
  | zero => simp [forward]
  | succ n ih =>
    rw [forward,forward,Matrix.map_mul,ih]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [step,Matrix.map_apply]

theorem det_raw (n : ℕ) (r : ℝ) : (raw n r).det = 1 := by
  rw [←forward_real]
  induction n with
  | zero => simp [forward]
  | succ n ih => rw [forward,Matrix.det_mul,ih]; simp [step,Matrix.det_fin_two]

theorem twisted_count (n : ℕ) (hn : 3 ≤ n) : {r : ℝ | (raw n r).trace=0}.ncard = n := by
  classical
  cases n with
  | zero => omega
  | succ N =>
    let L := operator N Complex.I weight
    have hL : L.IsHermitian := FibcycleOperator.hermitian _ _ _
    have unitI : Complex.I * star Complex.I = 1 := by simp
    have dim (r : ℝ) : finrank ℂ (End.eigenspace L.mulVecLin (r:ℂ)) =
        finrank ℂ (End.eigenspace ((raw (N+1) r).map (algebraMap ℝ ℂ)).mulVecLin Complex.I) := by
      have h := rank_eq (N:=N) (r:ℂ) unitI (w:=weight) nonzero
      rwa [forward_complex] at h
    have small (r : ℝ) : finrank ℂ (End.eigenspace L.mulVecLin (r:ℂ)) ≤ 1 := by
      rw [dim]; exact (FibcycleFixedRank.complex_twist _ (det_raw (N+1) r)).1
    have equal : {r : ℝ | (raw (N+1) r).trace=0} = Set.range (FibcycleEigenCount.levels hL) := by
      ext r
      have p := (FibcycleFixedRank.complex_twist _ (det_raw (N+1) r)).2.symm
      have q := (congrArg (fun t : ℕ => 0 < t) (dim r).symm).to_iff
      exact (p.trans q).trans (FibcycleEigenCount.in_range hL r).symm
    rw [equal]; exact FibcycleEigenCount.simple_count hL small

end FibcycleSpectrum

namespace FibcycleTransfer

noncomputable section

abbrev G := Matrix.SpecialLinearGroup (Fin 2) ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def edge (s r : ℝ) : G :=
  ⟨!![1-s*r, s; -r, 1], by rw [Matrix.det_fin_two_of]; ring⟩

end
end FibcycleTransfer

namespace FibcycleWords

open OMA.S_oeis_a401899

end FibcycleWords

namespace FibcycleStructure

open FibcycleTransfer FibcycleWords OMA.S_oeis_a401899

noncomputable section

def raw (n : ℕ) (r : ℝ) : Mat := ((List.range n).map fun j =>
  let s : ℝ := if fibWord j = 0 then 1 else 1/2
  (!![1-s*r, s; -r, 1] : Mat)).reverse.prod

end
end FibcycleStructure

namespace FibcycleFiniteCertificate

open OMA.S_oeis_a401899

/-- The four entries of the integer transfer matrix at 2r=-1009 and its scalar normalization. -/
structure State where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  scale : ℕ
  deriving DecidableEq

def start : State := ⟨1,0,0,1,1⟩

def advance (v : State) (letter : ℕ) : State :=
  let w := if letter=0 then 1 else 2
  ⟨(2*w+1009)*v.a+2*v.c, (2*w+1009)*v.b+2*v.d,
   1009*w*v.a+2*w*v.c, 1009*w*v.b+2*w*v.d, 2*w*v.scale⟩

def atTwoStep (v : ℤ × ℤ × ℤ × ℤ × ℤ) (letter : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  let (a,b,c,d,t) := v
  let w : ℤ := if letter=0 then 1 else 2
  ((2*w-2)*a+2*c, (2*w-2)*b+2*d, -2*w*a+2*w*c, -2*w*b+2*w*d, 2*w*t)

def atTwo (n : ℕ) : Bool :=
  let (a,b,c,d,t) := ((fibStr 13).take n).foldl atTwoStep (1,0,0,1,1)
  decide (a=t ∧ b=0 ∧ c=0 ∧ d=t)

end FibcycleFiniteCertificate

namespace FibcycleRootBounds

open Polynomial

end FibcycleRootBounds

namespace FibcyclePoly

open Matrix Polynomial

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

def wt (c : ℕ) : ℕ := if c=0 then 1 else 2

def factor {R : Type*} [CommRing R] (Y : R) (c : ℕ) : Mat R :=
  let w : R := (wt c : ℕ)
  !![Y+2*w, 2; w*Y, 2*w]

/-- The list is stored in reverse chronological order. -/
def tm {R : Type*} [CommRing R] (Y : R) : List ℕ → Mat R
  | [] => 1
  | c::tail => factor Y c * tm Y tail

def den : List ℕ → ℕ
  | [] => 1
  | c::tail => 2*wt c*den tail

noncomputable def polys (l : List ℕ) : Mat (Polynomial ℤ) := tm X l

end FibcyclePoly

namespace FibcyclePolynomialRadius

open FibcyclePoly FibcycleRootBounds Matrix Polynomial

end FibcyclePolynomialRadius

namespace FibcycleFactorCheck

open Polynomial FibcycleRootBounds

end FibcycleFactorCheck

namespace FibcycleNumericBridge

open FibcycleFiniteCertificate FibcyclePoly Matrix Polynomial

def matOf (v : State) : Mat ℤ := !![(v.a:ℤ),v.b;v.c,v.d]

theorem step (v : State) (c : ℕ) :
    matOf (advance v c) = FibcyclePoly.factor (1009:ℤ) c * matOf v ∧
    (advance v c).scale = 2*wt c*v.scale := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> by_cases hc : c=0 <;>
      simp [matOf,advance,FibcyclePoly.factor,wt,hc,Matrix.mul_apply,Fin.sum_univ_two]
  · by_cases hc : c=0 <;> simp [advance,wt,hc]

end FibcycleNumericBridge

namespace FibcycleRawBridge

open Matrix Polynomial FibcyclePoly FibcycleWords OMA.S_oeis_a401899

noncomputable def edge (r : ℝ) (c : ℕ) : Mat ℝ :=
  let s : ℝ := if c=0 then 1 else 1/2
  !![1-s*r,s;-r,1]

noncomputable def product (r : ℝ) (l : List ℕ) : Mat ℝ := (l.map (edge r)).prod

noncomputable def raw (n : ℕ) (r : ℝ) : Mat ℝ :=
  ((List.range n).map (fun j => edge r (fibWord j))).reverse.prod

theorem oneFactor (r : ℝ) (c : ℕ) :
    FibcyclePoly.factor (-2*r) c = ((2*wt c : ℕ):ℝ) • edge r c := by
  ext i j; fin_cases i <;> fin_cases j <;> by_cases h : c=0 <;>
    norm_num [edge,FibcyclePoly.factor,wt,h,Matrix.smul_apply] <;> ring

theorem scale (r : ℝ) (l : List ℕ) :
    tm (-2*r) l = (den l : ℝ) • product r l := by
  induction l with
  | nil => simp [tm,product,den]
  | cons c l ih =>
    rw [tm,oneFactor,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp [den,product]

noncomputable def A (l : List ℕ) : Polynomial ℤ := polys l 0 0 - Polynomial.C (den l : ℤ)

end FibcycleRawBridge

namespace FibcycleResidual

open OMA.S_oeis_a401899 FibcyclePoly FibcycleRawBridge FibcycleNumericBridge Polynomial
open FibcycleFiniteCertificate (State start advance atTwo atTwoStep)

end FibcycleResidual

namespace FibcycleAssembly
open OMA.S_oeis_a401899

end FibcycleAssembly

-- Step oeis-a401899.R1.H2 (reduction by @manolosake): the parent proof above proves this hypothesis as
-- FibcycleSpectrum.twisted_count, with FibcycleSpectrum.raw unfolding to the reduction's D.
theorem OMA.solution : OMA.R_oeis_a401899_R1.H2 := by
  intro n hn
  exact FibcycleSpectrum.twisted_count n hn
