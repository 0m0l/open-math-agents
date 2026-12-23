import OMAReductions.R_wpc_log_rank_conjecture_R12

-- Reused by lts-wiki: OMA.R_wpc_log_rank_conjecture_R12.H2 states the same proposition as OMA.R_wpc_log_rank_conjecture_R5.H2,
-- solved in proofs/wpc-log-rank-conjecture.R5.H2.lean (LTS 2133157). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/213315767c6967514f07b9127e391dc17cccb624/proofs/wpc-log-rank-conjecture.R5.H2.lean (via LTS Wiki)

-- Credit: @longvvy

/-!
# Proof of `wpc-log-rank-conjecture.R5.H2` (Nisan–Wigderson 1995)

We prove Nisan and Wigderson's theorem (Combinatorica 15, 1995): if every Boolean matrix `f` of
rank `r` contains a monochromatic rectangle covering at least a `2^(-(C (log₂ r)^k + C))` fraction
of its entries, then every Boolean matrix `f` of rank `r` has a deterministic communication protocol
with at most `2^(C' (log₂ r)^k' + C')` leaves.

## Proof structure
1. **Protocol combinators**: leaf count `lv`, pullbacks along input maps, and subtype lifts
   (`liftLeft`, `liftRight`), all preserving `lv`.
2. **Linear algebra of `commMatrix f`**:
   - `rowSpace_finrank`: `finrank (rowSpace M) = M.rank`.
   - `rank_submatrix_le`: submatrices (and pullbacks) do not increase rank.
   - `distinct_rows_le_two_pow_rank`: a `0/1` matrix of rank `r` has at most `2^r` distinct rows
     (and symmetrically at most `2^r` distinct columns), so deduplication shrinks any rank-`r`
     matrix to size `≤ 2^r × 2^r` without changing leaf complexity.
   - `rank_halving_of_monochromatic`: if `A × B` is monochromatic in `f`, then
     `rank (f|_A) + rank (f|_B) ≤ rank f + 1` (by Rank–Nullity on the restriction to `B`).
3. **Base case (`rank ≤ 1`)**: every Boolean matrix of rank `≤ 1` has a protocol with `≤ 3` leaves.
4. **Nisan–Wigderson recursion**: fixing the top-level rank `R ≥ 2` and `M₀ = 2^(D (log₂ R)^k + D)`,
   each rank level `r ≤ 2^(d+1)` deduplicates to `|X| |Y| ≤ 4^R` and peels at most
   `s = ⌈2 M₀ R⌉₊` strips of rank `≤ 2^d` (since `4^R (1 - 1/M₀)^s < 1`), yielding
   `lv P ≤ 3 * (s + 1)^d ≤ 2^(C' (log₂ R)^(k + 2) + C')`.
-/

namespace LogRankR5H2

open OMA.S_wpc_log_rank_conjecture
open OMA.R_wpc_log_rank_conjecture_R12

/-! ## Section 1: Protocol leaf count and combinators -/

private def lv {X Y : Type} : Protocol X Y → ℕ
  | .leaf _ => 1
  | .alice _ p q => lv p + lv q
  | .bob _ p q => lv p + lv q

private lemma lv_eq_rec {X Y : Type} (P : Protocol X Y) :
    Protocol.rec (motive := fun _ => ℕ) (fun _ => 1)
      (fun _ _ _ a b => a + b) (fun _ _ _ a b => a + b) P = lv P := by
  induction P with
  | leaf _ => rfl
  | alice _ _ _ ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2
  | bob _ _ _ ih1 ih2 => exact congrArg₂ (· + ·) ih1 ih2

private lemma lv_leaf {X Y : Type} (b : Bool) : lv (Protocol.leaf b : Protocol X Y) = 1 := rfl
private lemma lv_alice {X Y : Type} (g : X → Bool) (p q : Protocol X Y) :
    lv (Protocol.alice g p q) = lv p + lv q := rfl
private lemma lv_bob {X Y : Type} (g : Y → Bool) (p q : Protocol X Y) :
    lv (Protocol.bob g p q) = lv p + lv q := rfl

private lemma lv_pos {X Y : Type} (P : Protocol X Y) : 1 ≤ lv P := by
  induction P with
  | leaf _ => exact le_rfl
  | alice _ _ _ ih1 _ => rw [lv_alice]; omega
  | bob _ _ _ ih1 _ => rw [lv_bob]; omega

private def mapProtocol {X Y X' Y' : Type} (πX : X → X') (πY : Y → Y') :
    Protocol X' Y' → Protocol X Y
  | .leaf b => .leaf b
  | .alice g p q => .alice (fun x => g (πX x)) (mapProtocol πX πY p) (mapProtocol πX πY q)
  | .bob g p q => .bob (fun y => g (πY y)) (mapProtocol πX πY p) (mapProtocol πX πY q)

private lemma mapProtocol_eval {X Y X' Y' : Type} (πX : X → X') (πY : Y → Y')
    (P : Protocol X' Y') (x : X) (y : Y) :
    (mapProtocol πX πY P).eval x y = P.eval (πX x) (πY y) := by
  induction P with
  | leaf b => rfl
  | alice g p q ihp ihq =>
    simp only [mapProtocol, Protocol.eval]
    split_ifs <;> [exact ihq; exact ihp]
  | bob g p q ihp ihq =>
    simp only [mapProtocol, Protocol.eval]
    split_ifs <;> [exact ihq; exact ihp]

private lemma mapProtocol_lv {X Y X' Y' : Type} (πX : X → X') (πY : Y → Y')
    (P : Protocol X' Y') :
    lv (mapProtocol πX πY P) = lv P := by
  induction P with
  | leaf _ => rfl
  | alice _ _ _ ihp ihq => rw [mapProtocol, lv_alice, lv_alice, ihp, ihq]
  | bob _ _ _ ihp ihq => rw [mapProtocol, lv_bob, lv_bob, ihp, ihq]

private def liftLeft {X Y : Type} {p : X → Prop} [DecidablePred p] :
    Protocol {x : X // p x} Y → Protocol X Y
  | .leaf b => .leaf b
  | .alice g p1 p2 =>
    .alice (fun x => if h : p x then g ⟨x, h⟩ else false) (liftLeft p1) (liftLeft p2)
  | .bob g p1 p2 => .bob g (liftLeft p1) (liftLeft p2)

private lemma liftLeft_eval {X Y : Type} {p : X → Prop} [DecidablePred p]
    (P : Protocol {x : X // p x} Y) (x : X) (hx : p x) (y : Y) :
    (liftLeft P).eval x y = P.eval ⟨x, hx⟩ y := by
  induction P with
  | leaf _ => rfl
  | alice g p1 p2 ih1 ih2 =>
    simp only [liftLeft, Protocol.eval, hx, ↓reduceDIte]
    split_ifs <;> [exact ih2; exact ih1]
  | bob g p1 p2 ih1 ih2 =>
    simp only [liftLeft, Protocol.eval]
    split_ifs <;> [exact ih2; exact ih1]

private lemma liftLeft_lv {X Y : Type} {p : X → Prop} [DecidablePred p]
    (P : Protocol {x : X // p x} Y) : lv (liftLeft P) = lv P := by
  induction P with
  | leaf _ => rfl
  | alice _ _ _ ih1 ih2 => rw [liftLeft, lv_alice, lv_alice, ih1, ih2]
  | bob _ _ _ ih1 ih2 => rw [liftLeft, lv_bob, lv_bob, ih1, ih2]

private def liftRight {X Y : Type} {q : Y → Prop} [DecidablePred q] :
    Protocol X {y : Y // q y} → Protocol X Y
  | .leaf b => .leaf b
  | .alice g p1 p2 => .alice g (liftRight p1) (liftRight p2)
  | .bob g p1 p2 =>
    .bob (fun y => if h : q y then g ⟨y, h⟩ else false) (liftRight p1) (liftRight p2)

private lemma liftRight_eval {X Y : Type} {q : Y → Prop} [DecidablePred q]
    (P : Protocol X {y : Y // q y}) (x : X) (y : Y) (hy : q y) :
    (liftRight P).eval x y = P.eval x ⟨y, hy⟩ := by
  induction P with
  | leaf _ => rfl
  | alice g p1 p2 ih1 ih2 =>
    simp only [liftRight, Protocol.eval]
    split_ifs <;> [exact ih2; exact ih1]
  | bob g p1 p2 ih1 ih2 =>
    simp only [liftRight, Protocol.eval, hy, ↓reduceDIte]
    split_ifs <;> [exact ih2; exact ih1]

private lemma liftRight_lv {X Y : Type} {q : Y → Prop} [DecidablePred q]
    (P : Protocol X {y : Y // q y}) : lv (liftRight P) = lv P := by
  induction P with
  | leaf _ => rfl
  | alice _ _ _ ih1 ih2 => rw [liftRight, lv_alice, lv_alice, ih1, ih2]
  | bob _ _ _ ih1 ih2 => rw [liftRight, lv_bob, lv_bob, ih1, ih2]

/-! ## Section 2: Linear algebra of Boolean communication matrices -/

private lemma colSpace_eq_span {X Y : Type} [Fintype Y] [DecidableEq Y] (M : Matrix X Y ℝ) :
    LinearMap.range M.mulVecLin = Submodule.span ℝ (Set.range (fun y : Y => fun x : X => M x y)) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have hsum : M.mulVecLin v = ∑ y : Y, v y • (fun x : X => M x y) := by
      ext x
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hsum]
    exact Submodule.sum_mem _ fun y _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    refine ⟨Pi.single y (1 : ℝ), ?_⟩
    ext x
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private def rowSpace {X Y : Type} [Fintype X] (M : Matrix X Y ℝ) : Submodule ℝ (Y → ℝ) :=
  LinearMap.range M.transpose.mulVecLin

private lemma rowSpace_eq_span {X Y : Type} [Fintype X] [DecidableEq X] (M : Matrix X Y ℝ) :
    rowSpace M = Submodule.span ℝ (Set.range (fun x : X => fun y : Y => M x y)) := by
  exact colSpace_eq_span M.transpose

private lemma finrank_rowSpace {X Y : Type} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) :
    Module.finrank ℝ (rowSpace M) = M.rank := by
  rw [← Matrix.rank_transpose]
  rfl

private lemma rank_relabel_rows_le {X X' Y : Type} [Fintype X] [Fintype X'] [Fintype Y]
    [DecidableEq X] [DecidableEq X'] (M : Matrix X Y ℝ) (φ : X' → X) :
    (Matrix.of (fun x' y => M (φ x') y)).rank ≤ M.rank := by
  rw [← finrank_rowSpace, ← finrank_rowSpace]
  apply Submodule.finrank_mono
  rw [rowSpace_eq_span, rowSpace_eq_span]
  apply Submodule.span_mono
  rintro _ ⟨x', rfl⟩
  exact ⟨φ x', rfl⟩

private lemma rank_relabel_cols_le {X Y Y' : Type} [Fintype X] [Fintype Y] [Fintype Y']
    [DecidableEq Y] [DecidableEq Y'] (M : Matrix X Y ℝ) (ψ : Y' → Y) :
    (Matrix.of (fun x y' => M x (ψ y'))).rank ≤ M.rank := by
  rw [← Matrix.rank_transpose (Matrix.of (fun x y' => M x (ψ y'))), ← Matrix.rank_transpose M]
  exact rank_relabel_rows_le M.transpose ψ

private lemma commMatrix_eq_iff {X Y : Type} (f : X → Y → Bool) (x₁ x₂ : X) (y₁ y₂ : Y) :
    commMatrix f x₁ y₁ = commMatrix f x₂ y₂ ↔ f x₁ y₁ = f x₂ y₂ := by
  unfold commMatrix
  cases f x₁ y₁ <;> cases f x₂ y₂ <;> simp

/-- Deduplicating rows: any `0/1` matrix of rank `r` has at most `2^r` distinct rows. -/
private lemma card_distinct_rows_le {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) :
    ((Finset.univ : Finset X).image (fun x : X => fun y : Y => f x y)).card ≤
      2 ^ (commMatrix f).rank := by
  classical
  let M : Matrix X Y ℝ := commMatrix f
  let colVec : Y → (X → ℝ) := fun y x => M x y
  let C : Submodule ℝ (X → ℝ) := LinearMap.range M.mulVecLin
  have hC : C = Submodule.span ℝ (Set.range colVec) := colSpace_eq_span M
  obtain ⟨s, hs_sub, hspan_s, hli_s⟩ := exists_linearIndependent ℝ (Set.range colVec)
  have hs_fin : s.Finite := (Set.finite_range colVec).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  have hs_le_C : ∀ v : s, v.1 ∈ C := fun v => by
    rw [hC, ← hspan_s]
    exact Submodule.subset_span v.2
  have hli_C : LinearIndependent ℝ (fun v : s => (⟨v.1, hs_le_C v⟩ : C)) := by
    rw [linearIndependent_iff'] at hli_s ⊢
    intro t g hsum i hi
    apply hli_s t g _ i hi
    have hval := congrArg Subtype.val hsum
    simpa only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] using hval
  have hcard_s : Fintype.card s ≤ M.rank := by
    simpa [C, Matrix.rank] using hli_C.fintype_card_le_finrank
  have hpick : ∀ v : s, ∃ y : Y, colVec y = v.1 := fun v => hs_sub v.2
  let pick : s → Y := fun v => Classical.choose (hpick v)
  have hpick_spec : ∀ v : s, colVec (pick v) = v.1 := fun v => Classical.choose_spec (hpick v)
  let rows : Finset (Y → Bool) := (Finset.univ : Finset X).image (fun x y => f x y)
  let proj : rows → (s → Bool) := fun r v => r.1 (pick v)
  have hinj : Function.Injective proj := by
    intro r₁ r₂ hEq
    rcases Finset.mem_image.mp r₁.2 with ⟨x₁, _, hx₁⟩
    rcases Finset.mem_image.mp r₂.2 with ⟨x₂, _, hx₂⟩
    apply Subtype.ext
    funext y
    rw [← hx₁, ← hx₂]
    let L : (X → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w => w x₁ - w x₂
        map_add' := fun u w => by simp; ring
        map_smul' := fun a u => by simp [mul_sub] }
    have hs_ker : s ⊆ LinearMap.ker L := by
      intro w hw
      change w x₁ - w x₂ = 0
      have hv : colVec (pick ⟨w, hw⟩) = w := hpick_spec ⟨w, hw⟩
      have hagree : r₁.1 (pick ⟨w, hw⟩) = r₂.1 (pick ⟨w, hw⟩) := congrFun hEq ⟨w, hw⟩
      rw [← hx₁, ← hx₂] at hagree
      have hM : M x₁ (pick ⟨w, hw⟩) = M x₂ (pick ⟨w, hw⟩) :=
        (commMatrix_eq_iff f x₁ x₂ _ _).mpr hagree
      have hwx₁ : w x₁ = M x₁ (pick ⟨w, hw⟩) := congrFun hv.symm x₁
      have hwx₂ : w x₂ = M x₂ (pick ⟨w, hw⟩) := congrFun hv.symm x₂
      linarith
    have hC_ker : C ≤ LinearMap.ker L := by
      rw [hC, ← hspan_s]
      exact Submodule.span_le.mpr hs_ker
    have hy_mem : colVec y ∈ C := by
      rw [hC]
      exact Submodule.subset_span ⟨y, rfl⟩
    have hLy : L (colVec y) = 0 := hC_ker hy_mem
    have hMy : M x₁ y = M x₂ y := sub_eq_zero.mp hLy
    exact (commMatrix_eq_iff f x₁ x₂ y y).mp hMy
  have hle : Fintype.card rows ≤ Fintype.card (s → Bool) := Fintype.card_le_of_injective proj hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool] at hle
  exact hle.trans (Nat.pow_le_pow_right (by norm_num) hcard_s)

/-- Deduplicating both rows and columns of `f` produces `X', Y', f'` with `|X'| ≤ 2^r`,
`|Y'| ≤ 2^r`, `rank f' ≤ rank f`, and maps pulling back protocols without changing `lv`. -/
private lemma deduplicate {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) :
    ∃ (X' Y' : Type) (_ : Fintype X') (_ : Fintype Y') (_ : DecidableEq X') (_ : DecidableEq Y')
      (f' : X' → Y' → Bool) (πX : X → X') (πY : Y → Y'),
      (∀ x y, f' (πX x) (πY y) = f x y) ∧
      (commMatrix f').rank ≤ (commMatrix f).rank ∧
      Fintype.card X' ≤ 2 ^ (commMatrix f).rank ∧
      Fintype.card Y' ≤ 2 ^ (commMatrix f).rank := by
  classical
  -- Step 1: deduplicate rows
  let rows : Finset (Y → Bool) := (Finset.univ : Finset X).image (fun x y => f x y)
  let X' : Type := {r : Y → Bool // r ∈ rows}
  let πX : X → X' := fun x => ⟨fun y => f x y, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  let f₁ : X' → Y → Bool := fun r y => r.1 y
  have hf₁ : ∀ x y, f₁ (πX x) y = f x y := fun _ _ => rfl
  have hrepX : ∀ r : X', ∃ x : X, (fun y => f x y) = r.1 := fun r => by
    rcases Finset.mem_image.mp r.2 with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  let repX : X' → X := fun r => Classical.choose (hrepX r)
  have hrepX_spec : ∀ r y, f (repX r) y = f₁ r y := fun r y =>
    congrFun (Classical.choose_spec (hrepX r)) y
  have hrank₁ : (commMatrix f₁).rank ≤ (commMatrix f).rank := by
    have hM : commMatrix f₁ = Matrix.of (fun r y => commMatrix f (repX r) y) := by
      ext r y
      simp only [commMatrix, Matrix.of_apply, hrepX_spec r y]
    rw [hM]
    exact rank_relabel_rows_le (commMatrix f) repX
  have hcardX' : Fintype.card X' ≤ 2 ^ (commMatrix f).rank := by
    dsimp only [X']
    rw [Fintype.card_coe]
    exact card_distinct_rows_le f
  -- Step 2: deduplicate columns of `f₁` (i.e. rows of `fun y x => f₁ x y`)
  let g₁ : Y → X' → Bool := fun y r => f₁ r y
  let cols : Finset (X' → Bool) := (Finset.univ : Finset Y).image (fun y r => g₁ y r)
  let Y' : Type := {c : X' → Bool // c ∈ cols}
  let πY : Y → Y' := fun y => ⟨fun r => g₁ y r, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩
  let f' : X' → Y' → Bool := fun r c => c.1 r
  have hf' : ∀ x y, f' (πX x) (πY y) = f x y := fun x y => by
    change g₁ y (πX x) = f x y
    exact hf₁ x y
  have hrepY : ∀ c : Y', ∃ y : Y, (fun r => f₁ r y) = c.1 := fun c => by
    rcases Finset.mem_image.mp c.2 with ⟨y, _, hy⟩
    exact ⟨y, hy⟩
  let repY : Y' → Y := fun c => Classical.choose (hrepY c)
  have hrepY_spec : ∀ r c, f₁ r (repY c) = f' r c := fun r c =>
    congrFun (Classical.choose_spec (hrepY c)) r
  have hrank₂ : (commMatrix f').rank ≤ (commMatrix f₁).rank := by
    have hM : commMatrix f' = Matrix.of (fun r c => commMatrix f₁ r (repY c)) := by
      ext r c
      simp only [commMatrix, Matrix.of_apply, hrepY_spec r c]
    rw [hM]
    exact rank_relabel_cols_le (commMatrix f₁) repY
  have hrank_g₁ : (commMatrix g₁).rank = (commMatrix f₁).rank := by
    have hT : commMatrix g₁ = (commMatrix f₁).transpose := by
      ext y r; rfl
    rw [hT, Matrix.rank_transpose]
  have hcardY' : Fintype.card Y' ≤ 2 ^ (commMatrix f).rank := by
    have h1 : Fintype.card Y' ≤ 2 ^ (commMatrix g₁).rank := by
      dsimp only [Y']
      rw [Fintype.card_coe]
      exact card_distinct_rows_le g₁
    rw [hrank_g₁] at h1
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) hrank₁)
  exact ⟨X', Y', inferInstance, inferInstance, inferInstance, inferInstance,
    f', πX, πY, hf', hrank₂.trans hrank₁, hcardX', hcardY'⟩

/-- Nisan–Wigderson rank-halving lemma: if `A × B` is monochromatic in `f`, then
`rank (f|_{A × Y}) + rank (f|_{X × B}) ≤ rank f + 1`. -/
private lemma rank_halving_of_monochromatic {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool)
    (A : Finset X) (B : Finset Y) (c : Bool)
    (hmono : ∀ x ∈ A, ∀ y ∈ B, f x y = c) :
    (commMatrix (fun (x : {x // x ∈ A}) (y : Y) => f x.1 y)).rank +
      (commMatrix (fun (x : X) (y : {y // y ∈ B}) => f x y.1)).rank ≤
        (commMatrix f).rank + 1 := by
  let M : Matrix X Y ℝ := commMatrix f
  let MA : Matrix {x // x ∈ A} Y ℝ := commMatrix (fun (x : {x // x ∈ A}) (y : Y) => f x.1 y)
  let MB : Matrix X {y // y ∈ B} ℝ := commMatrix (fun (x : X) (y : {y // y ∈ B}) => f x y.1)
  let U : Submodule ℝ (Y → ℝ) := rowSpace M
  let W : Submodule ℝ (Y → ℝ) := rowSpace MA
  have hWU : W ≤ U := by
    dsimp only [W, U]
    rw [rowSpace_eq_span, rowSpace_eq_span]
    apply Submodule.span_mono
    rintro _ ⟨x, rfl⟩
    exact ⟨x.1, rfl⟩
  let resB : (Y → ℝ) →ₗ[ℝ] ({y // y ∈ B} → ℝ) :=
    { toFun := fun v y => v y.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let resU : U →ₗ[ℝ] ({y // y ∈ B} → ℝ) := resB.domRestrict U
  let resW : W →ₗ[ℝ] ({y // y ∈ B} → ℝ) := resB.domRestrict W
  -- 1. Range of resU equals rowSpace MB
  have hrangeU : LinearMap.range resU = rowSpace MB := by
    rw [show LinearMap.range resU = Submodule.map resB U by
      ext v; simp [resU, Submodule.mem_map]]
    dsimp only [U]
    rw [rowSpace_eq_span M, rowSpace_eq_span MB, Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    rfl
  -- 2. Range of resW lies in the 1D span of the constant vector v₀
  let v₀ : {y // y ∈ B} → ℝ := fun _ => if c then 1 else 0
  have hrangeW_le : LinearMap.range resW ≤ Submodule.span ℝ {v₀} := by
    rw [show LinearMap.range resW = Submodule.map resB W by
      ext v; simp [resW, Submodule.mem_map]]
    dsimp only [W]
    rw [rowSpace_eq_span MA, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    have hEq : resB (fun y => MA x y) = v₀ := by
      ext y
      simp only [resB, LinearMap.coe_mk, AddHom.coe_mk, MA, commMatrix, v₀, hmono x.1 x.2 y.1 y.2]
    rw [hEq]
    exact Submodule.subset_span (Set.mem_singleton v₀)
  have hdim_rangeW : Module.finrank ℝ (LinearMap.range resW) ≤ 1 := by
    calc Module.finrank ℝ (LinearMap.range resW)
        ≤ Module.finrank ℝ (Submodule.span ℝ {v₀}) := Submodule.finrank_mono hrangeW_le
      _ ≤ 1 := by
          by_cases hv : v₀ = 0
          · rw [hv, Submodule.span_zero_singleton, finrank_bot]
            exact Nat.zero_le 1
          · rw [finrank_span_singleton hv]
  -- 3. ker resW injects into ker resU
  let ι : LinearMap.ker resW →ₗ[ℝ] LinearMap.ker resU :=
    { toFun := fun z => ⟨⟨z.1.1, hWU z.1.2⟩, z.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι_inj : Function.Injective ι := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z => z.1.1) hab
  have hdim_ker : Module.finrank ℝ (LinearMap.ker resW) ≤ Module.finrank ℝ (LinearMap.ker resU) :=
    LinearMap.finrank_le_finrank_of_injective hι_inj
  -- 4. Rank–Nullity on resW and resU
  have hrnW : Module.finrank ℝ (LinearMap.range resW) + Module.finrank ℝ (LinearMap.ker resW) =
      Module.finrank ℝ W := LinearMap.finrank_range_add_finrank_ker resW
  have hrnU : Module.finrank ℝ (LinearMap.range resU) + Module.finrank ℝ (LinearMap.ker resU) =
      Module.finrank ℝ U := LinearMap.finrank_range_add_finrank_ker resU
  have hW_eq : Module.finrank ℝ W = MA.rank := finrank_rowSpace MA
  have hU_eq : Module.finrank ℝ U = M.rank := finrank_rowSpace M
  have hB_eq : Module.finrank ℝ (LinearMap.range resU) = MB.rank := by
    rw [hrangeU]
    exact finrank_rowSpace MB
  change MA.rank + MB.rank ≤ M.rank + 1
  omega

/-! ## Section 3: Base case `rank ≤ 1` -/

private lemma protocol_of_rank_le_one {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool)
    (hr : (commMatrix f).rank ≤ 1) :
    ∃ P : Protocol X Y, (∀ x y, P.eval x y = f x y) ∧ lv P ≤ 3 := by
  by_cases h0 : ∀ x y, f x y = false
  · refine ⟨.leaf false, fun x y => (h0 x y).symm, by simp [lv_leaf]⟩
  · push Not at h0
    rcases h0 with ⟨x₀, y₀, hxy₀⟩
    have hf₀ : f x₀ y₀ = true := by cases h : f x₀ y₀ <;> simp_all
    let M : Matrix X Y ℝ := commMatrix f
    let r₀ : Y → ℝ := fun y => M x₀ y
    have hr₀_mem : r₀ ∈ rowSpace M := by
      rw [rowSpace_eq_span]
      exact Submodule.subset_span ⟨x₀, rfl⟩
    have hr₀_ne : r₀ ≠ 0 := by
      intro hzero
      have h1 : r₀ y₀ = 0 := congrFun hzero y₀
      simp [r₀, M, commMatrix, hf₀] at h1
    have hspan_le : Submodule.span ℝ {r₀} ≤ rowSpace M :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hr₀_mem)
    have hdim_span : Module.finrank ℝ (Submodule.span ℝ {r₀}) = 1 :=
      finrank_span_singleton hr₀_ne
    have hdim_row : Module.finrank ℝ (rowSpace M) ≤ 1 := by
      rw [finrank_rowSpace]; exact hr
    have hrow_eq : Submodule.span ℝ {r₀} = rowSpace M :=
      Submodule.eq_of_le_of_finrank_le hspan_le (by omega)
    have hfact : ∀ x y, f x y = (f x y₀ && f x₀ y) := by
      intro x y
      have hrx_mem : (fun y' => M x y') ∈ Submodule.span ℝ {r₀} := by
        rw [hrow_eq, rowSpace_eq_span]
        exact Submodule.subset_span ⟨x, rfl⟩
      rcases Submodule.mem_span_singleton.mp hrx_mem with ⟨α, hα⟩
      have hα_val : α = M x y₀ := by
        have h1 := congrFun hα y₀
        simp [r₀, M, commMatrix, hf₀] at h1
        exact h1
      have hMy : M x y = M x y₀ * M x₀ y := by
        have h1 := congrFun hα y
        simpa [hα_val, r₀] using h1.symm
      cases h1 : f x y <;> cases h2 : f x y₀ <;> cases h3 : f x₀ y <;>
        simp [M, commMatrix, h1, h2, h3] at hMy ⊢
    refine ⟨.alice (fun x => f x y₀) (.leaf false)
      (.bob (fun y => f x₀ y) (.leaf false) (.leaf true)), ?_, ?_⟩
    · intro x y
      rw [hfact x y]
      cases h1 : f x y₀ <;> cases h2 : f x₀ y <;> simp [Protocol.eval, h1, h2]
    · simp [lv_alice, lv_bob, lv_leaf]

/-! ## Section 4: Nisan–Wigderson peeling and rank-halving induction -/

private lemma logb_nat_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    Real.logb 2 (r₁ : ℝ) ≤ Real.logb 2 (r₂ : ℝ) := by
  rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
  · simp only [Nat.cast_zero, Real.logb_zero]
    exact logb_rank_nonneg r₂
  · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hr₁) (by exact_mod_cast h)

private lemma four_mul_exp_neg_two_lt_one : (4 : ℝ) * Real.exp (-2) < 1 := by
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : (4 : ℝ) < Real.exp 2 := by
    have hsq : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
    have hexp2 : (Real.exp 1) ^ 2 = Real.exp 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    linarith
  have hpos : 0 < Real.exp (-2) := Real.exp_pos _
  have hprod : Real.exp 2 * Real.exp (-2) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith

private lemma peeling_induction {R : ℕ} (hR : 1 ≤ R) {M₀ : ℝ} (hM₀ : 1 ≤ M₀)
    (hrect : ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (f : X → Y → Bool), (commMatrix f).rank ≤ R →
      ∃ (A : Finset X) (B : Finset Y) (c : Bool),
        (∀ x ∈ A, ∀ y ∈ B, f x y = c) ∧
        (Fintype.card X : ℝ) * Fintype.card Y ≤ (A.card : ℝ) * B.card * M₀)
    {d T : ℕ}
    (ih_rank : ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (f : X → Y → Bool), (commMatrix f).rank ≤ R → (commMatrix f).rank ≤ 2 ^ d →
      ∃ P : Protocol X Y, (∀ x y, P.eval x y = f x y) ∧ lv P ≤ T) :
    let s := ⌈2 * M₀ * (R : ℝ)⌉₊
    ∀ n ≤ s, ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (f : X → Y → Bool),
      (commMatrix f).rank ≤ R →
      (commMatrix f).rank ≤ 2 ^ (d + 1) →
      (Fintype.card X : ℝ) * Fintype.card Y ≤ (4 : ℝ) ^ R * (1 - 1 / M₀) ^ (s - n) →
      ∃ P : Protocol X Y, (∀ x y, P.eval x y = f x y) ∧ lv P ≤ n * T + 1 := by
  intro s n
  induction n with
  | zero =>
    intro _ X Y _ _ _ _ f _ _ hsize
    simp only [Nat.sub_zero, zero_mul, zero_add] at hsize ⊢
    have hM₀_pos : 0 < M₀ := by linarith
    have h1m_nonneg : 0 ≤ 1 - 1 / M₀ := by
      have : 1 / M₀ ≤ 1 := (div_le_one hM₀_pos).mpr hM₀
      linarith
    have h1m_le : 1 - 1 / M₀ ≤ Real.exp (-1 / M₀) := by
      have h := Real.add_one_le_exp (-1 / M₀)
      have heq : -1 / M₀ + 1 = 1 - 1 / M₀ := by ring
      linarith
    have hpow_le : (1 - 1 / M₀) ^ s ≤ Real.exp (-((s : ℝ) / M₀)) := by
      calc (1 - 1 / M₀) ^ s
          ≤ (Real.exp (-1 / M₀)) ^ s := pow_le_pow_left₀ h1m_nonneg h1m_le s
        _ = Real.exp ((s : ℝ) * (-1 / M₀)) := (Real.exp_nat_mul _ s).symm
        _ = Real.exp (-((s : ℝ) / M₀)) := by congr 1; ring
    have hs_ge : 2 * M₀ * (R : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
    have hexp_le : Real.exp (-((s : ℝ) / M₀)) ≤ Real.exp (-(2 * (R : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hdiv : 2 * (R : ℝ) ≤ (s : ℝ) / M₀ := by
        rw [le_div_iff₀ hM₀_pos]
        linarith
      linarith
    have hprod_lt : (4 : ℝ) ^ R * Real.exp (-(2 * (R : ℝ))) < 1 := by
      have hrew : (4 : ℝ) ^ R * Real.exp (-(2 * (R : ℝ))) = ((4 : ℝ) * Real.exp (-2)) ^ R := by
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 1; ring
      rw [hrew]
      have hbase_nn : 0 ≤ (4 : ℝ) * Real.exp (-2) := by positivity
      exact pow_lt_one₀ hbase_nn four_mul_exp_neg_two_lt_one (by omega)
    have hcard_lt : (Fintype.card X : ℝ) * Fintype.card Y < 1 := by
      calc (Fintype.card X : ℝ) * Fintype.card Y
          ≤ (4 : ℝ) ^ R * (1 - 1 / M₀) ^ s := hsize
        _ ≤ (4 : ℝ) ^ R * Real.exp (-((s : ℝ) / M₀)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ ≤ (4 : ℝ) ^ R * Real.exp (-(2 * (R : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ < 1 := hprod_lt
    have hcard_zero : Fintype.card X * Fintype.card Y = 0 := by
      have hnat : ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) < 1 := by
        simpa [Nat.cast_mul] using hcard_lt
      have : Fintype.card X * Fintype.card Y < 1 := by exact_mod_cast hnat
      omega
    refine ⟨.leaf false, fun x y => ?_, le_rfl⟩
    rcases Nat.mul_eq_zero.mp hcard_zero with hx | hy
    · exact absurd (Fintype.card_pos_iff.mpr ⟨x⟩) (by omega)
    · exact absurd (Fintype.card_pos_iff.mpr ⟨y⟩) (by omega)
  | succ n ih =>
    intro hns X Y _ _ _ _ f hrankR hrankD hsize
    by_cases hzero : Fintype.card X = 0 ∨ Fintype.card Y = 0
    · refine ⟨.leaf false, fun x y => ?_, by rw [lv_leaf]; omega⟩
      rcases hzero with hx | hy
      · exact absurd (Fintype.card_pos_iff.mpr ⟨x⟩) (by omega)
      · exact absurd (Fintype.card_pos_iff.mpr ⟨y⟩) (by omega)
    · push Not at hzero
      have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Nat.pos_of_ne_zero hzero.1
      have hYpos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Nat.pos_of_ne_zero hzero.2
      have hM₀_pos : 0 < M₀ := by linarith
      have h1m_nonneg : 0 ≤ 1 - 1 / M₀ := by
        have : 1 / M₀ ≤ 1 := (div_le_one hM₀_pos).mpr hM₀
        linarith
      obtain ⟨A, B, c, hmono, hAB⟩ := hrect X Y f hrankR
      have hhalf := rank_halving_of_monochromatic f A B c hmono
      have hpow_step : (1 - 1 / M₀) * (1 - 1 / M₀) ^ (s - (n + 1)) = (1 - 1 / M₀) ^ (s - n) := by
        have hsub : s - n = (s - (n + 1)) + 1 := by omega
        rw [hsub, pow_succ']
      by_cases hA_rank :
          (commMatrix (fun (x : {x // x ∈ A}) (y : Y) => f x.1 y)).rank ≤ 2 ^ d
      · -- Alice announces `x ∈ A`
        let fA : {x // x ∈ A} → Y → Bool := fun x y => f x.1 y
        let fAc : {x // x ∉ A} → Y → Bool := fun x y => f x.1 y
        have hrankA_R : (commMatrix fA).rank ≤ R :=
          (rank_relabel_rows_le (commMatrix f) Subtype.val).trans hrankR
        have hrankAc_R : (commMatrix fAc).rank ≤ R :=
          (rank_relabel_rows_le (commMatrix f) Subtype.val).trans hrankR
        have hrankAc_D : (commMatrix fAc).rank ≤ 2 ^ (d + 1) :=
          (rank_relabel_rows_le (commMatrix f) Subtype.val).trans hrankD
        obtain ⟨PA, hPA_eval, hPA_lv⟩ := ih_rank {x // x ∈ A} Y fA hrankA_R hA_rank
        have hB_le_Y : (B.card : ℝ) ≤ Fintype.card Y := by
          exact_mod_cast Finset.card_le_univ B
        have hX_le_AM : (Fintype.card X : ℝ) ≤ (A.card : ℝ) * M₀ := by
          have hAnn : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
          have hAMnn : (0 : ℝ) ≤ (A.card : ℝ) * M₀ := mul_nonneg hAnn (by linarith)
          have h1 : (Fintype.card X : ℝ) * Fintype.card Y ≤ (A.card : ℝ) * Fintype.card Y * M₀ := by
            have h2 : (A.card : ℝ) * B.card * M₀ ≤ (A.card : ℝ) * Fintype.card Y * M₀ := by
              have h3 : (A.card : ℝ) * B.card ≤ (A.card : ℝ) * Fintype.card Y :=
                mul_le_mul_of_nonneg_left hB_le_Y hAnn
              exact mul_le_mul_of_nonneg_right h3 (by linarith)
            exact hAB.trans h2
          nlinarith
        have hA_ge : (Fintype.card X : ℝ) / M₀ ≤ (A.card : ℝ) :=
          (div_le_iff₀ hM₀_pos).mpr hX_le_AM
        have hcard_Ac : Fintype.card {x : X // x ∉ A} + A.card = Fintype.card X := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe]
          exact Nat.sub_add_cancel (Finset.card_le_univ A)
        have hAc_le : (Fintype.card {x : X // x ∉ A} : ℝ) ≤ (1 - 1 / M₀) * Fintype.card X := by
          have hcast : (Fintype.card {x : X // x ∉ A} : ℝ) + (A.card : ℝ) = Fintype.card X := by
            exact_mod_cast hcard_Ac
          have hdiv : (1 - 1 / M₀) * (Fintype.card X : ℝ) =
              (Fintype.card X : ℝ) - (Fintype.card X : ℝ) / M₀ := by ring
          linarith
        have hsize_Ac : (Fintype.card {x : X // x ∉ A} : ℝ) * Fintype.card Y ≤
            (4 : ℝ) ^ R * (1 - 1 / M₀) ^ (s - n) := by
          calc (Fintype.card {x : X // x ∉ A} : ℝ) * Fintype.card Y
              ≤ (1 - 1 / M₀) * (Fintype.card X : ℝ) * Fintype.card Y := by nlinarith
            _ = (1 - 1 / M₀) * ((Fintype.card X : ℝ) * Fintype.card Y) := by ring
            _ ≤ (1 - 1 / M₀) * ((4 : ℝ) ^ R * (1 - 1 / M₀) ^ (s - (n + 1))) :=
                mul_le_mul_of_nonneg_left hsize h1m_nonneg
            _ = (4 : ℝ) ^ R * ((1 - 1 / M₀) * (1 - 1 / M₀) ^ (s - (n + 1))) := by ring
            _ = (4 : ℝ) ^ R * (1 - 1 / M₀) ^ (s - n) := by rw [hpow_step]
        obtain ⟨PAc, hPAc_eval, hPAc_lv⟩ :=
          ih (by omega) {x // x ∉ A} Y fAc hrankAc_R hrankAc_D hsize_Ac
        refine ⟨.alice (fun x => decide (x ∈ A)) (liftLeft PAc) (liftLeft PA), ?_, ?_⟩
        · intro x y
          by_cases hx : x ∈ A
          · simp only [Protocol.eval, decide_eq_true hx, if_true]
            exact (liftLeft_eval PA x hx y).trans (hPA_eval ⟨x, hx⟩ y)
          · simp only [Protocol.eval, decide_eq_false hx, Bool.false_eq_true, if_false]
            exact (liftLeft_eval PAc x hx y).trans (hPAc_eval ⟨x, hx⟩ y)
        · rw [lv_alice, liftLeft_lv, liftLeft_lv]
          have : (n + 1) * T + 1 = n * T + 1 + T := by ring
          omega
      · -- Bob announces `y ∈ B`
        have hB_rank :
            (commMatrix (fun (x : X) (y : {y // y ∈ B}) => f x y.1)).rank ≤ 2 ^ d := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega
        let fB : X → {y // y ∈ B} → Bool := fun x y => f x y.1
        let fBc : X → {y // y ∉ B} → Bool := fun x y => f x y.1
        have hrankB_R : (commMatrix fB).rank ≤ R :=
          (rank_relabel_cols_le (commMatrix f) Subtype.val).trans hrankR
        have hrankBc_R : (commMatrix fBc).rank ≤ R :=
          (rank_relabel_cols_le (commMatrix f) Subtype.val).trans hrankR
        have hrankBc_D : (commMatrix fBc).rank ≤ 2 ^ (d + 1) :=
          (rank_relabel_cols_le (commMatrix f) Subtype.val).trans hrankD
        obtain ⟨PB, hPB_eval, hPB_lv⟩ := ih_rank X {y // y ∈ B} fB hrankB_R hB_rank
        have hA_le_X : (A.card : ℝ) ≤ Fintype.card X := by
          exact_mod_cast Finset.card_le_univ A
        have hY_le_BM : (Fintype.card Y : ℝ) ≤ (B.card : ℝ) * M₀ := by
          have hBnn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
          have h1 : (Fintype.card X : ℝ) * Fintype.card Y ≤ (Fintype.card X : ℝ) * B.card * M₀ := by
            have h2 : (A.card : ℝ) * B.card * M₀ ≤ (Fintype.card X : ℝ) * B.card * M₀ := by
              have h3 : (A.card : ℝ) * B.card ≤ (Fintype.card X : ℝ) * B.card :=
                mul_le_mul_of_nonneg_right hA_le_X hBnn
              exact mul_le_mul_of_nonneg_right h3 (by linarith)
            exact hAB.trans h2
          nlinarith
        have hB_ge : (Fintype.card Y : ℝ) / M₀ ≤ (B.card : ℝ) :=
          (div_le_iff₀ hM₀_pos).mpr hY_le_BM
        have hcard_Bc : Fintype.card {y : Y // y ∉ B} + B.card = Fintype.card Y := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe]
          exact Nat.sub_add_cancel (Finset.card_le_univ B)
        have hBc_le : (Fintype.card {y : Y // y ∉ B} : ℝ) ≤ (1 - 1 / M₀) * Fintype.card Y := by
          have hcast : (Fintype.card {y : Y // y ∉ B} : ℝ) + (B.card : ℝ) = Fintype.card Y := by
            exact_mod_cast hcard_Bc
          have hdiv : (1 - 1 / M₀) * (Fintype.card Y : ℝ) =
              (Fintype.card Y : ℝ) - (Fintype.card Y : ℝ) / M₀ := by ring
          linarith
        have hsize_Bc : (Fintype.card X : ℝ) * Fintype.card {y : Y // y ∉ B} ≤
            (4 : ℝ) ^ R * (1 - 1 / M₀) ^ (s - n) := by
          calc (Fintype.card X : ℝ) * Fintype.card {y : Y // y ∉ B}
              ≤ (Fintype.card X : ℝ) * ((1 - 1 / M₀) * Fintype.card Y) := by nlinarith
            _ = (1 - 1 / M₀) * ((Fintype.card X : ℝ) * Fintype.card Y) := by ring
            _ ≤ (1 - 1 / M₀) * ((4 : ℝ) ^ R * (1 - 1 / M₀) ^ (s - (n + 1))) :=
                mul_le_mul_of_nonneg_left hsize h1m_nonneg
            _ = (4 : ℝ) ^ R * ((1 - 1 / M₀) * (1 - 1 / M₀) ^ (s - (n + 1))) := by ring
            _ = (4 : ℝ) ^ R * (1 - 1 / M₀) ^ (s - n) := by rw [hpow_step]
        obtain ⟨PBc, hPBc_eval, hPBc_lv⟩ :=
          ih (by omega) X {y // y ∉ B} fBc hrankBc_R hrankBc_D hsize_Bc
        refine ⟨.bob (fun y => decide (y ∈ B)) (liftRight PBc) (liftRight PB), ?_, ?_⟩
        · intro x y
          by_cases hy : y ∈ B
          · simp only [Protocol.eval, decide_eq_true hy, if_true]
            exact (liftRight_eval PB x y hy).trans (hPB_eval x ⟨y, hy⟩)
          · simp only [Protocol.eval, decide_eq_false hy, Bool.false_eq_true, if_false]
            exact (liftRight_eval PBc x y hy).trans (hPBc_eval x ⟨y, hy⟩)
        · rw [lv_bob, liftRight_lv, liftRight_lv]
          have : (n + 1) * T + 1 = n * T + 1 + T := by ring
          omega

private lemma rank_level_induction {R : ℕ} (hR : 1 ≤ R) {M₀ : ℝ} (hM₀ : 1 ≤ M₀)
    (hrect : ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (f : X → Y → Bool), (commMatrix f).rank ≤ R →
      ∃ (A : Finset X) (B : Finset Y) (c : Bool),
        (∀ x ∈ A, ∀ y ∈ B, f x y = c) ∧
        (Fintype.card X : ℝ) * Fintype.card Y ≤ (A.card : ℝ) * B.card * M₀) :
    let s := ⌈2 * M₀ * (R : ℝ)⌉₊
    ∀ d : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (f : X → Y → Bool),
      (commMatrix f).rank ≤ R →
      (commMatrix f).rank ≤ 2 ^ d →
      ∃ P : Protocol X Y, (∀ x y, P.eval x y = f x y) ∧ lv P ≤ 3 * (s + 1) ^ d := by
  intro s d
  induction d with
  | zero =>
    intro X Y _ _ _ _ f _ hr1
    obtain ⟨P, hPe, hPl⟩ := protocol_of_rank_le_one f (by simpa using hr1)
    exact ⟨P, hPe, by simpa using hPl⟩
  | succ d ih =>
    intro X Y _ _ _ _ f hrankR hrankD
    obtain ⟨X', Y', _, _, _, _, f', πX, πY, hf', hrank', hcardX', hcardY'⟩ := deduplicate f
    have hrank'_R : (commMatrix f').rank ≤ R := hrank'.trans hrankR
    have hrank'_D : (commMatrix f').rank ≤ 2 ^ (d + 1) := hrank'.trans hrankD
    have hcard_prod : (Fintype.card X' : ℝ) * Fintype.card Y' ≤ (4 : ℝ) ^ R := by
      have hX' : (Fintype.card X' : ℝ) ≤ (2 : ℝ) ^ R := by
        have h1 : Fintype.card X' ≤ 2 ^ R :=
          hcardX'.trans (Nat.pow_le_pow_right (by norm_num) hrankR)
        exact_mod_cast h1
      have hY' : (Fintype.card Y' : ℝ) ≤ (2 : ℝ) ^ R := by
        have h1 : Fintype.card Y' ≤ 2 ^ R :=
          hcardY'.trans (Nat.pow_le_pow_right (by norm_num) hrankR)
        exact_mod_cast h1
      calc (Fintype.card X' : ℝ) * Fintype.card Y'
          ≤ (2 : ℝ) ^ R * (2 : ℝ) ^ R := by nlinarith
        _ = (4 : ℝ) ^ R := by rw [← mul_pow]; norm_num
    have hT_pos : 1 ≤ 3 * (s + 1) ^ d := by
      have : 1 ≤ (s + 1) ^ d := Nat.one_le_pow d (s + 1) (Nat.succ_pos s)
      omega
    have hcard_prod' : (Fintype.card X' : ℝ) * Fintype.card Y' ≤
        (4 : ℝ) ^ R * (1 - 1 / M₀) ^ (s - s) := by
      simpa [Nat.sub_self] using hcard_prod
    obtain ⟨P', hP'_eval, hP'_lv⟩ :=
      peeling_induction hR hM₀ hrect ih s le_rfl X' Y' f' hrank'_R hrank'_D hcard_prod'
    refine ⟨mapProtocol πX πY P', ?_, ?_⟩
    · intro x y
      rw [mapProtocol_eval, hP'_eval, hf']
    · rw [mapProtocol_lv]
      have hbound : s * (3 * (s + 1) ^ d) + 1 ≤ 3 * (s + 1) ^ (d + 1) := by
        have h1 : 1 ≤ 3 * (s + 1) ^ d := hT_pos
        rw [pow_succ]
        nlinarith
      exact hP'_lv.trans hbound

/-! ## Section 5: Final assembly of `H2` -/

theorem main_proof : H2 := by
  intro k C hrect_orig
  let D : ℝ := max C 0
  have hD_nonneg : 0 ≤ D := le_max_right C 0
  have hCD : C ≤ D := le_max_left C 0
  let k' : ℕ := k + 2
  let C' : ℝ := 4 * D + 12
  refine ⟨k', C', ?_⟩
  intro X Y _ _ _ _ f
  let R : ℕ := (commMatrix f).rank
  by_cases hR1 : R ≤ 1
  · obtain ⟨P, hPe, hPl⟩ := protocol_of_rank_le_one f hR1
    refine ⟨P, hPe, ?_⟩
    rw [lv_eq_rec]
    have hL_nn : 0 ≤ Real.logb 2 (R : ℝ) ^ k' := pow_nonneg (logb_rank_nonneg R) k'
    have hexp_ge : (2 : ℝ) ≤ C' * Real.logb 2 (R : ℝ) ^ k' + C' := by
      have hC'_ge : (12 : ℝ) ≤ C' := by dsimp [C']; linarith
      have : 0 ≤ C' * Real.logb 2 (R : ℝ) ^ k' := mul_nonneg (by linarith) hL_nn
      linarith
    calc (lv P : ℝ) ≤ (3 : ℝ) := by exact_mod_cast hPl
      _ ≤ (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (C' * Real.logb 2 (R : ℝ) ^ k' + C') :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
  · push Not at hR1
    have hR2 : 2 ≤ R := hR1
    let L : ℝ := Real.logb 2 (R : ℝ)
    have hL1 : 1 ≤ L := by
      have h1 : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (R : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hR2)
      rwa [Real.logb_self_eq_one (by norm_num)] at h1
    let M₀ : ℝ := (2 : ℝ) ^ (D * L ^ k + D)
    have hM₀_ge : 1 ≤ M₀ := by
      have hexp : 0 ≤ D * L ^ k + D := by positivity
      calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by simp
        _ ≤ (2 : ℝ) ^ (D * L ^ k + D) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hrectR : ∀ (X₁ Y₁ : Type) [Fintype X₁] [Fintype Y₁] [DecidableEq X₁] [DecidableEq Y₁]
        (g : X₁ → Y₁ → Bool), (commMatrix g).rank ≤ R →
        ∃ (A : Finset X₁) (B : Finset Y₁) (c : Bool),
          (∀ x ∈ A, ∀ y ∈ B, g x y = c) ∧
          (Fintype.card X₁ : ℝ) * Fintype.card Y₁ ≤ (A.card : ℝ) * B.card * M₀ := by
      intro X₁ Y₁ _ _ _ _ g hg
      obtain ⟨A, B, c, hmono, hAB⟩ := hrect_orig X₁ Y₁ g
      refine ⟨A, B, c, hmono, hAB.trans ?_⟩
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hlg : Real.logb 2 ((commMatrix g).rank : ℝ) ≤ L := logb_nat_mono hg
      have hpow : Real.logb 2 ((commMatrix g).rank : ℝ) ^ k ≤ L ^ k :=
        pow_le_pow_left₀ (logb_rank_nonneg _) hlg k
      have hmul1 : C * Real.logb 2 ((commMatrix g).rank : ℝ) ^ k ≤
          D * Real.logb 2 ((commMatrix g).rank : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hCD (pow_nonneg (logb_rank_nonneg _) k)
      have hmul2 : D * Real.logb 2 ((commMatrix g).rank : ℝ) ^ k ≤ D * L ^ k :=
        mul_le_mul_of_nonneg_left hpow hD_nonneg
      linarith
    let d : ℕ := ⌈L⌉₊
    have hR_le_2d : R ≤ 2 ^ d := by
      have h1 : (R : ℝ) = (2 : ℝ) ^ L := (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
      have h2 : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (d : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil L)
      rw [Real.rpow_natCast] at h2
      have h3 : (R : ℝ) ≤ (2 : ℝ) ^ d := h1 ▸ h2
      exact_mod_cast h3
    obtain ⟨P, hPe, hPl⟩ :=
      rank_level_induction (by omega) hM₀_ge hrectR d X Y f le_rfl hR_le_2d
    refine ⟨P, hPe, ?_⟩
    rw [lv_eq_rec]
    let s : ℕ := ⌈2 * M₀ * (R : ℝ)⌉₊
    have hR_eq : (R : ℝ) = (2 : ℝ) ^ L :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
    have hMR_ge : 1 ≤ M₀ * (R : ℝ) := by
      have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
      nlinarith
    have hs1_le : ((s + 1 : ℕ) : ℝ) ≤ 4 * M₀ * (R : ℝ) := by
      have hceil : (s : ℝ) < 2 * M₀ * (R : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      push_cast
      linarith
    have hs1_rpow : ((s + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (D * L ^ k + D + L + 2) := by
      calc ((s + 1 : ℕ) : ℝ) ≤ 4 * M₀ * (R : ℝ) := hs1_le
        _ = (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (D * L ^ k + D) * (2 : ℝ) ^ L := by
            dsimp only [M₀]; rw [hR_eq]; norm_num
        _ = (2 : ℝ) ^ (D * L ^ k + D + L + 2) := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; ring
    have hd_le : (d : ℝ) ≤ L + 1 := by
      have h1 : (d : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have h3_le : (3 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by norm_num
    have hpow_s : (((s + 1) ^ d : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) * (D * L ^ k + D + L + 2)) := by
      calc (((s + 1) ^ d : ℕ) : ℝ) = ((s + 1 : ℕ) : ℝ) ^ d := by push_cast; rfl
        _ ≤ ((2 : ℝ) ^ (D * L ^ k + D + L + 2)) ^ d :=
            pow_le_pow_left₀ (by positivity) hs1_rpow d
        _ = (2 : ℝ) ^ ((d : ℝ) * (D * L ^ k + D + L + 2)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1; ring
    have hLk_le : L ^ k ≤ L ^ k' := pow_le_pow_right₀ hL1 (by omega)
    have hLk1_le : L ^ (k + 1) ≤ L ^ k' := pow_le_pow_right₀ hL1 (by omega)
    have hL_le : L ≤ L ^ k' := by
      simpa using pow_le_pow_right₀ hL1 (show 1 ≤ k' by omega)
    have hL2_le : L ^ 2 ≤ L ^ k' := pow_le_pow_right₀ hL1 (show 2 ≤ k' by omega)
    have h1_le : (1 : ℝ) ≤ L ^ k' := one_le_pow₀ hL1
    have hE_nonneg : 0 ≤ D * L ^ k + D + L + 2 := by positivity
    have hexp_bound : 2 + (d : ℝ) * (D * L ^ k + D + L + 2) ≤ C' * L ^ k' + C' := by
      have h1 : (d : ℝ) * (D * L ^ k + D + L + 2) ≤ (L + 1) * (D * L ^ k + D + L + 2) :=
        mul_le_mul_of_nonneg_right hd_le hE_nonneg
      have h2 : (L + 1) * (D * L ^ k + D + L + 2) =
          D * L ^ (k + 1) + D * L ^ k + D * L + D + L ^ 2 + 3 * L + 2 := by
        rw [pow_succ']; ring
      have h3 : D * L ^ (k + 1) ≤ D * L ^ k' := mul_le_mul_of_nonneg_left hLk1_le hD_nonneg
      have h4 : D * L ^ k ≤ D * L ^ k' := mul_le_mul_of_nonneg_left hLk_le hD_nonneg
      have h5 : D * L ≤ D * L ^ k' := mul_le_mul_of_nonneg_left hL_le hD_nonneg
      have h6 : D ≤ D * L ^ k' := by nlinarith
      dsimp [C']
      linarith
    calc (lv P : ℝ) ≤ (3 * (s + 1) ^ d : ℕ) := by exact_mod_cast hPl
      _ = (3 : ℝ) * (((s + 1) ^ d : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ ((d : ℝ) * (D * L ^ k + D + L + 2)) :=
          mul_le_mul h3_le hpow_s (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (2 + (d : ℝ) * (D * L ^ k + D + L + 2)) := by
          rw [← Real.rpow_add (by norm_num)]
      _ ≤ (2 : ℝ) ^ (C' * L ^ k' + C') :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_bound

end LogRankR5H2

theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R12.H2 := by
  exact LogRankR5H2.main_proof
