import OMAStatements.S_mo_2100

/-!
# Doubling and tracial matrix coordinates

Source: https://mathoverflow.net/questions/2100
Credit: @Cameron-Lyons

* Embed matrices as blocks to control operator norms. Regrouping two
  row indices is an isometric change of coordinates. This makes doubling
  functorial on unital state-preserving complete contractions.
* From a coalgebra, iterate the step and evaluate the state entrywise.
  State preservation gives compatibility under normalized partial trace.
  Applying complete contractivity with one additional index at each
  step gives a uniform bound at every matrix level.
* The coalgebra square forces each successive observation once the
  scalar one is fixed. This gives uniqueness and hence the inverse to
  the final structure map.
* To identify the object with the hyperfinite tower, truncate a family
  and then double its last matrix. The trace pairing is unchanged when
  both test vectors move one step up and the operator moves one step
  down by partial trace. Compactness of the product of the finite balls
  identifies the weak closure exactly, and matrix units recover every
  entry from the pairings.
-/

namespace Qubit
open OMA.S_mo_2100 Set
open scoped Matrix.Norms.L2Operator
noncomputable section
universe u v

section
open Matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The injection matrix that places the i-th coordinate at e i. -/
def put (e : I → J) : Matrix J I ℂ :=
  Matrix.of fun j i => if j = e i then 1 else 0

omit [Fintype I] [DecidableEq I] in
lemma put_left (e : I → J) (M : Matrix J I ℂ) (i k : I) :
    ((put e)ᴴ * M) i k = M (e i) k := by
  simp [Matrix.mul_apply,put]

omit [Fintype I] [DecidableEq I] in
lemma put_right (e : I → J) (M : Matrix J J ℂ) (j : J) (i : I) :
    (M * put e) j i = M j (e i) := by
  simp [Matrix.mul_apply,put]

omit [Fintype I] in
lemma put_isometry {e : I → J} (he : Function.Injective e) :
    (put e)ᴴ * put e = 1 := by
  ext i k
  rw [put_left,Matrix.one_apply]
  simp [put,he.eq_iff]

lemma unit_le (I : Type) [Fintype I] [DecidableEq I] :
    ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix I I ℂ)
  rw [conjTranspose_one,one_mul] at h
  nlinarith

lemma put_le {e : I → J} (he : Function.Injective e) :
    ‖put e‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (put e)
  rw [put_isometry he] at h
  nlinarith [unit_le I]

lemma submatrix_le (M : Matrix J J ℂ) {e f : I → J}
    (he : Function.Injective e) (hf : Function.Injective f) :
    ‖M.submatrix e f‖ ≤ ‖M‖ := by
  have eq : M.submatrix e f = (put e)ᴴ * (M * put f) := by
    ext i j
    rw [put_left,put_right]
    rfl
  rw [eq]
  apply (Matrix.l2_opNorm_mul _ _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) (by
    rw [Matrix.l2_opNorm_conjTranspose]; exact put_le he)).trans
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (put_le hf))

lemma submatrix_norm (M : Matrix J J ℂ) (e : I ≃ J) :
    ‖M.submatrix e e‖ = ‖M‖ := by
  apply le_antisymm (submatrix_le M e.injective e.injective)
  have h := submatrix_le (M.submatrix e e) e.symm.injective e.symm.injective
  rw [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id] at h
  exact h

end

section
open Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

def tile (B : Bit → Bit → Matrix I I ℂ) : Matrix (Bit × I) (Bit × I) ℂ :=
  Matrix.of fun i j => B i.1 j.1 i.2 j.2

def row (i : Bit) : I → Bit × I := fun k => (i,k)

omit [Fintype I] [DecidableEq I] in
lemma row_inj (i : Bit) : Function.Injective (row (I := I) i) :=
  fun _ _ h => congrArg Prod.snd h

lemma piece (i j a b : Bit) (x : Matrix I I ℂ) (k l : I) :
    (put (row (I := I) i) * x * (put (row (I := I) j))ᴴ : Matrix (Bit × I) (Bit × I) ℂ) (a,k) (b,l) =
      if a=i then if b=j then x k l else 0 else 0 := by
  by_cases ha : a=i <;> by_cases hb : b=j <;>
    simp [Matrix.mul_apply,put,row,ha,hb]

lemma piece_le (i j : Bit) (x : Matrix I I ℂ) :
    ‖put (row (I := I) i) * x * (put (row (I := I) j))ᴴ‖ ≤ ‖x‖ := by
  apply (Matrix.l2_opNorm_mul _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (by
    rw [Matrix.l2_opNorm_conjTranspose]; exact put_le (row_inj j))).trans
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (put_le (row_inj i)))

lemma tile_le (B : Bit → Bit → Matrix I I ℂ) :
    ‖tile B‖ ≤ ∑ i, ∑ j, ‖B i j‖ := by
  have h : tile B = ∑ i, ∑ j, put (row (I := I) i) * B i j * (put (row (I := I) j))ᴴ := by
    apply Matrix.ext
    rintro ⟨a,k⟩ ⟨b,l⟩
    simp only [Matrix.sum_apply,piece,tile,Matrix.of_apply]
    simp
  rw [h]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum fun j _ => piece_le i j (B i j)

end

section
lemma snoc_inj (n : ℕ) (i j : Ix n) (a b : Bit) :
    snoc n i a = snoc n j b ↔ i = j ∧ a = b := by
  induction n with
  | zero =>
    change (a,()) = (b,()) ↔ i = j ∧ a = b
    simp [show i = j from @Subsingleton.elim Unit inferInstance i j]
  | succ n ih =>
    obtain ⟨i,k⟩ := i
    obtain ⟨j,l⟩ := j
    change (i,snoc n k a) = (j,snoc n l b) ↔ (i,k) = (j,l) ∧ a = b
    simp only [Prod.mk.injEq,ih,and_assoc]

lemma snoc_surj (n : ℕ) (i : Ix (n+1)) : ∃ j a, snoc n j a = i := by
  induction n with
  | zero =>
    obtain ⟨a,⟨⟩⟩ := i
    exact ⟨(),a,rfl⟩
  | succ n ih =>
    obtain ⟨a,k⟩ := i
    obtain ⟨j,b,h⟩ := ih k
    exact ⟨(a,j),b,congrArg (Prod.mk a) h⟩

def lastBit (n : ℕ) : Ix n × Bit ≃ Ix (n+1) :=
  Equiv.ofBijective (fun p => snoc n p.1 p.2) (by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ h
      exact Prod.ext ((snoc_inj n i j a b).mp h).1 ((snoc_inj n i j a b).mp h).2
    · intro p
      obtain ⟨i,a,h⟩ := snoc_surj n p
      exact ⟨(i,a),h⟩)

lemma snoc_fixed (n : ℕ) (a : Bit) : Function.Injective (fun i => snoc n i a) :=
  fun i j h => ((snoc_inj n i j a a).mp h).1

lemma coherent_one : coherent 1 := by
  intro n
  ext i j
  simp [trim,Matrix.one_apply,snoc_inj,avg]

lemma bounded_one : boundedBy 1 1 :=
  fun n => unit_le (Ix n)

lemma corners_coherent {x : Family} (hx : coherent x) (a b : Bit) :
    coherent (corner x a b) := by
  intro n
  ext i j
  exact congrArg (fun m : Level (n+1) => m (a,i) (b,j)) (hx (n+1))

lemma corner_bound {x : Family} {c : ℝ} (h : boundedBy c x) (a b : Bit) :
    boundedBy c (corner x a b) := by
  intro n
  exact (submatrix_le (x (n+1)) (row_inj a) (row_inj b)).trans (h (n+1))

end

section
variable {X : Type u} [AddCommGroup X] [Module ℂ X]
variable {Y : Type v} [AddCommGroup Y] [Module ℂ Y]

lemma double_succ (T : Frame X) (z : Block X) (n : ℕ) (i j : Bit) (k l : Ix n) :
    (double T).obs z (n+1) (i,k) (j,l) = T.obs (z i j) n k l := rfl

lemma double_tr (T : Frame X) (z : Block X) :
    tr ((double T).obs z) = avg (tr (T.obs (z 0 0))) (tr (T.obs (z 1 1))) := rfl

lemma double_faithful {T : Frame X} (h : admissible T) : Function.Injective (double T).obs := by
  intro x y e
  funext i j
  apply h.2.1
  funext n
  ext k l
  exact congrArg (fun v : Family => v (n+1) (i,k) (j,l)) e

lemma level_one (n : ℕ) (i j : Ix n) : (1 : Family) n i j = if i = j then 1 else 0 :=
  Matrix.one_apply

lemma tr_one : tr 1 = 1 := by
  change (1 : Family) 0 () () = 1
  exact (level_one 0 () ()).trans (if_pos rfl)

lemma double_unit {T : Frame X} (h : admissible T) : (double T).obs (double T).unit = 1 := by
  funext n
  cases n with
  | zero =>
    ext i j
    change avg (tr (T.obs T.unit)) (tr (T.obs T.unit)) =
      (1 : Family) 0 i j
    have e : i = j := @Subsingleton.elim Unit inferInstance i j
    rw [h.1,tr_one,level_one,if_pos e]
    simp [avg]
  | succ n =>
    apply Matrix.ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    refine Eq.trans (double_succ T (double T).unit n i j k l) ?_
    refine Eq.trans ?_ (level_one (n+1) (i,k) (j,l)).symm
    change T.obs (if i = j then T.unit else 0) n k l =
      if (i,k) = (j,l) then 1 else 0
    split
    · rename_i e
      subst j
      rw [h.1,level_one]
      simp
    · rename_i e
      simp [e]

lemma double_bounded {T : Frame X} (h : admissible T) (z : Block X) :
    ∃ c : ℝ, boundedBy c ((double T).obs z) := by
  choose C hc using fun i j => h.2.2 (z i j)
  refine ⟨max ‖(double T).obs z 0‖ (∑ i, ∑ j, C i j),?_⟩
  intro n
  cases n with
  | zero => exact le_max_left _ _
  | succ n =>
    apply le_max_of_le_right
    exact (tile_le (fun i j => T.obs (z i j) n)).trans
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hc i j n)

theorem double_admissible (T : Frame X) (h : admissible T) : admissible (double T) :=
  ⟨double_unit h,double_faithful h,double_bounded h⟩

end

section
variable {X : Type u} [AddCommGroup X] [Module ℂ X]
variable {Y : Type v} [AddCommGroup Y] [Module ℂ Y]

variable {ι : Type}

def flatten (z : ι → ι → Block X) : ι × Bit → ι × Bit → X :=
  fun i j => z i.1 j.1 i.2 j.2

lemma norm_flat [Fintype ι] [DecidableEq ι] (T : Frame X)
    (z : ι → ι → Block X) (n : ℕ) :
    ‖atLevel (double T) z (n+1)‖ = ‖atLevel T (flatten z) n‖ := by
  let e : (ι × Bit) × Ix n ≃ ι × Ix (n+1) := Equiv.prodAssoc ι Bit (Ix n)
  exact (submatrix_norm (atLevel (double T) z (n+1)) e).symm

lemma trace_level {S : Frame X} {T : Frame Y} {f : X →ₗ[ℂ] Y}
    (ht : ∀ x, tr (T.obs (f x)) = tr (S.obs x)) (z : ι → ι → X) :
    atLevel T (fun i j => f (z i j)) 0 = atLevel S z 0 := by
  apply Matrix.ext
  rintro ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  exact ht (z i j)

lemma amp_state {S : Frame X} {T : Frame Y} {f : X →ₗ[ℂ] Y}
    (hf : arrow S T f) (z : Block X) :
    tr ((double T).obs (amp f z)) = tr ((double S).obs z) :=
  congrArg₂ avg (hf.2.1 (z 0 0)) (hf.2.1 (z 1 1))

theorem double_arrow (S : Frame X) (T : Frame Y) (f : X →ₗ[ℂ] Y)
    (hf : arrow S T f) : arrow (double S) (double T) (amp f) := by
  refine ⟨?_,amp_state hf,?_⟩
  · funext i j
    change f (if i = j then S.unit else 0) = if i = j then T.unit else 0
    split
    · exact hf.1
    · exact map_zero f
  · intro ι _ _ z c h n
    cases n with
    | zero =>
      rw [trace_level (amp_state hf)]
      exact h 0
    | succ n =>
      rw [norm_flat]
      apply hf.2.2 (ι × Bit) (flatten z) c _ n
      intro m
      rw [← norm_flat]
      exact h (m+1)

theorem amp_id (X : Type*) [AddCommGroup X] [Module ℂ X] :
    amp (LinearMap.id (R := ℂ) (M := X)) = LinearMap.id := rfl

theorem amp_comp {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    (f : X →ₗ[ℂ] Y) (g : Y →ₗ[ℂ] Z) :
    amp (g.comp f) = (amp g).comp (amp f) := rfl

end

section
def tower : Frame R where
  unit := ⟨1,coherent_one,1,bounded_one⟩
  obs := martingales.subtype

theorem tower_admissible : admissible tower :=
  ⟨rfl,Subtype.val_injective,fun x => x.property.2⟩

def out : R →ₗ[ℂ] Block R where
  toFun x a b := ⟨corner x.val a b,corners_coherent x.property.1 a b, by
    obtain ⟨c,hc⟩ := x.property.2
    exact ⟨c,corner_bound hc a b⟩⟩
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

theorem reassemble (x : R) : (double tower).obs (out x) = tower.obs x := by
  funext n
  cases n with
  | zero =>
    apply Matrix.ext
    rintro ⟨⟩ ⟨⟩
    exact congrArg (fun m : Level 0 => m () ()) (x.property.1 0)
  | succ => rfl

/-- All coordinates, including the distinguished state, survive the split. -/
theorem out_arrow : arrow tower (double tower) out := by
  refine ⟨?_,fun x => congrArg tr (reassemble x),?_⟩
  · apply (double_admissible tower tower_admissible).2.1
    rw [reassemble,double_unit tower_admissible]
    rfl
  · intro ι _ _ z c h n
    have e : atLevel (double tower) (fun i j => out (z i j)) n = atLevel tower z n := by
      ext i j
      simp only [atLevel,Matrix.of_apply,reassemble]
    rw [e]
    exact h n

end

section
variable {X : Type u} [AddCommGroup X] [Module ℂ X]
variable {Y : Type v} [AddCommGroup Y] [Module ℂ Y]

def tileL (n : ℕ) : Block (Level n) →ₗ[ℂ] Level (n+1) where
  toFun := tile
  map_add' := by intro x y; rfl
  map_smul' := by intro c x; rfl

/-- Observe n bits of a coalgebra, starting from its scalar state. -/
def stages (S : Frame X) (a : X →ₗ[ℂ] Block X) : ∀ n, X →ₗ[ℂ] Level n
  | 0 => (LinearMap.proj 0).comp S.obs
  | n+1 => (tileL n).comp ((amp (stages S a n)).comp a)

def observe (S : Frame X) (a : X →ₗ[ℂ] Block X) : X →ₗ[ℂ] Family :=
  LinearMap.pi (stages S a)

def seen (S : Frame X) (a : X →ₗ[ℂ] Block X) : Frame X where
  unit := S.unit
  obs := observe S a

lemma observe_zero (S : Frame X) (a : X →ₗ[ℂ] Block X) (x : X) :
    observe S a x 0 = S.obs x 0 := rfl

lemma observe_succ (S : Frame X) (a : X →ₗ[ℂ] Block X) (x : X) (n : ℕ)
    (i j : Bit) (k l : Ix n) :
    observe S a x (n+1) (i,k) (j,l) = observe S a (a x i j) n k l := rfl

lemma observe_coherent {S : Frame X} {a : X →ₗ[ℂ] Block X}
    (ha : arrow S (double S) a) (x : X) : coherent (observe S a x) := by
  intro n
  induction n generalizing x with
  | zero =>
    apply Matrix.ext
    rintro ⟨⟩ ⟨⟩
    exact ha.2.1 x
  | succ n ih =>
    apply Matrix.ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    exact congrArg (fun m : Level n => m k l) (ih (a x i j))

lemma observe_split {S : Frame X} {a : X →ₗ[ℂ] Block X}
    (ha : arrow S (double S) a) (x : X) :
    (double (seen S a)).obs (a x) = observe S a x := by
  funext n
  cases n with
  | zero =>
    apply Matrix.ext
    rintro ⟨⟩ ⟨⟩
    exact ha.2.1 x
  | succ => rfl

lemma observe_one {S : Frame X} {a : X →ₗ[ℂ] Block X}
    (hs : admissible S) (ha : arrow S (double S) a) : observe S a S.unit = 1 := by
  funext n
  induction n with
  | zero => exact congrFun hs.1 0
  | succ n ih =>
    apply Matrix.ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    refine (observe_succ S a S.unit n i j k l).trans ?_
    rw [ha.1]
    refine Eq.trans ?_ (level_one (n+1) (i,k) (j,l)).symm
    change observe S a (if i=j then S.unit else 0) n k l =
      if (i,k) = (j,l) then 1 else 0
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,ih,level_one]
      simp
    · rw [if_neg h,map_zero]
      simp [h]

end

section
variable {X : Type u} [AddCommGroup X] [Module ℂ X]
variable {Y : Type v} [AddCommGroup Y] [Module ℂ Y]

/-- Complete contractivity propagates to every observation. In the
successor step the old row index and one bit form the new row index. -/
lemma level_bound {S : Frame X} {a : X →ₗ[ℂ] Block X} (ha : arrow S (double S) a)
    (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (z : ι → ι → X) (c : ℝ)
    (hc : ∀ k, ‖atLevel S z k‖ ≤ c) : ‖atLevel (seen S a) z n‖ ≤ c := by
  induction n generalizing ι with
  | zero => exact hc 0
  | succ n ih =>
    let z' (i j : ι) := a (z i j)
    have eq : atLevel (seen S a) z (n+1) =
        atLevel (double (seen S a)) z' (n+1) := rfl
    rw [eq,norm_flat]
    apply ih (ι × Bit) (flatten z')
    intro m
    rw [← norm_flat]
    exact ha.2.2 ι z c hc (m+1)

lemma level_single (S : Frame X) (x : X) (n : ℕ) :
    ‖atLevel S (fun _ _ : Unit => x) n‖ = ‖S.obs x n‖ := by
  let e : Unit × Ix n ≃ Ix n := Equiv.punitProd (Ix n)
  exact submatrix_norm (S.obs x n) e

lemma observation_bounded {S : Frame X} {a : X →ₗ[ℂ] Block X}
    (hs : admissible S) (ha : arrow S (double S) a) (x : X) :
    ∃ c, boundedBy c (observe S a x) := by
  obtain ⟨c,hc⟩ := hs.2.2 x
  refine ⟨c,fun n => ?_⟩
  have e := level_bound ha n Unit (fun _ _ => x) c (by
    intro m
    rw [level_single]
    exact hc m)
  rw [level_single] at e
  exact e

def unfoldMap {S : Frame X} {a : X →ₗ[ℂ] Block X}
    (hs : admissible S) (ha : arrow S (double S) a) : X →ₗ[ℂ] R :=
  (observe S a).codRestrict martingales fun x =>
    ⟨observe_coherent ha x,observation_bounded hs ha x⟩

lemma unfold_arrow {S : Frame X} {a : X →ₗ[ℂ] Block X}
    (hs : admissible S) (ha : arrow S (double S) a) : arrow S tower (unfoldMap hs ha) := by
  refine ⟨Subtype.ext (observe_one hs ha),fun _ => rfl,?_⟩
  intro ι _ _ z c hc n
  exact level_bound ha n ι z c hc

end

section
variable {X : Type u} [AddCommGroup X] [Module ℂ X]
variable {Y : Type v} [AddCommGroup Y] [Module ℂ Y]

lemma unfold_square {S : Frame X} {a : X →ₗ[ℂ] Block X}
    (hs : admissible S) (ha : arrow S (double S) a) :
    out.comp (unfoldMap hs ha) = (amp (unfoldMap hs ha)).comp a := by
  apply LinearMap.ext
  intro x
  funext i j
  apply Subtype.ext
  funext n
  ext k l
  exact observe_succ S a x n i j k l

/-- Equality of the state and the coalgebra square force equality
of all finite coordinates. -/
lemma forced {S : Frame X} {a : X →ₗ[ℂ] Block X} {f : X →ₗ[ℂ] R}
    (hf : arrow S tower f) (e : out.comp f = (amp f).comp a) (x : X) (n : ℕ) :
    (f x).val n = observe S a x n := by
  induction n generalizing x with
  | zero =>
    apply Matrix.ext
    rintro ⟨⟩ ⟨⟩
    exact hf.2.1 x
  | succ n ih =>
    apply Matrix.ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    have eq : out (f x) i j = f (a x i j) :=
      congrArg (fun g : X →ₗ[ℂ] Block R => g x i j) e
    exact (congrArg (fun y : R => y.val n k l) eq).trans
      (congrArg (fun y : Level n => y k l) (ih (a x i j)))

theorem final_tower : isFinal.{0,u} tower out := by
  refine ⟨tower_admissible,out_arrow,?_⟩
  intro Z _ _ T ht a ha
  refine ⟨unfoldMap ht ha,⟨unfold_arrow ht ha,unfold_square ht ha⟩,?_⟩
  rintro f ⟨hf,e⟩
  apply LinearMap.ext
  intro x
  exact Subtype.ext (funext (forced hf e x))

end

section
variable {X : Type u} [AddCommGroup X] [Module ℂ X]
variable {Y : Type v} [AddCommGroup Y] [Module ℂ Y]

lemma arrow_id (S : Frame X) : arrow S S LinearMap.id :=
  ⟨rfl,fun _ => rfl,fun _ _ _ _ _ h => h⟩

lemma arrow_comp {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    {S : Frame X} {T : Frame Y} {U : Frame Z}
    {f : X →ₗ[ℂ] Y} {g : Y →ₗ[ℂ] Z} (hf : arrow S T f) (hg : arrow T U g) :
    arrow S U (g.comp f) := by
  refine ⟨?_,fun x => (hg.2.1 (f x)).trans (hf.2.1 x),?_⟩
  · rw [LinearMap.comp_apply,hf.1,hg.1]
  · intro ι _ _ z c hc
    exact hg.2.2 ι (fun i j => f (z i j)) c (hf.2.2 ι z c hc)

/-- The fixed point property follows from finality. -/
theorem splitting_iso :
    ∃ join : Block R →ₗ[ℂ] R, arrow (double tower) tower join ∧
      join.comp out = LinearMap.id ∧ out.comp join = LinearMap.id := by
  have hd := double_admissible tower tower_admissible
  have ha := double_arrow _ _ _ out_arrow
  obtain ⟨join,⟨hj,he⟩,_⟩ :=
    final_tower.{0} |>.2.2 (double tower) hd (amp out) ha
  have e : join.comp out = LinearMap.id := by
    have hs : out.comp (join.comp out) = (amp (join.comp out)).comp out := by
      rw [← LinearMap.comp_assoc,he,amp_comp,LinearMap.comp_assoc]
    have hu := final_tower.{0} |>.2.2 tower tower_admissible out out_arrow
    exact hu.unique ⟨arrow_comp out_arrow hj,hs⟩ ⟨arrow_id tower,rfl⟩
  refine ⟨join,hj,e,?_⟩
  rw [he,← amp_comp,e,amp_id]

end

section
open Matrix
open scoped Kronecker

/-- The usual doubling *-homomorphism before reindexing binary words. -/
def twoCopies (I : Type) [Fintype I] [DecidableEq I] :
    Matrix I I ℂ →⋆ₙₐ[ℂ] Matrix (I × Bit) (I × Bit) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix Bit Bit ℂ)
  map_zero' := by simp
  map_add' A B := add_kronecker A B _
  map_mul' := by
    intro A B
    rw [← mul_kronecker_mul,one_mul]
  map_smul' c A := smul_kronecker c A _
  map_star' := by
    intro A
    rw [star_eq_conjTranspose,star_eq_conjTranspose,conjTranspose_kronecker,
      conjTranspose_one]

def grow (n : ℕ) (A : Level n) : Level (n+1) :=
  (twoCopies (Ix n) A).submatrix (lastBit n).symm (lastBit n).symm

lemma grow_le (n : ℕ) (A : Level n) : ‖grow n A‖ ≤ ‖A‖ := by
  unfold grow
  rw [submatrix_norm]
  exact NonUnitalStarAlgHom.norm_apply_le _ _

lemma grow_entry (n : ℕ) (A : Level n) (i j : Ix n) (a b : Bit) :
    grow n A (snoc n i a) (snoc n j b) = if a=b then A i j else 0 := by
  change twoCopies (Ix n) A ((lastBit n).symm (lastBit n (i,a)))
    ((lastBit n).symm (lastBit n (j,b))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  change (A ⊗ₖ (1 : Matrix Bit Bit ℂ)) (i,a) (j,b) = _
  rw [kronecker_apply,Matrix.one_apply]
  split <;> simp

lemma trim_grow (n : ℕ) (A : Level n) : trim n (grow n A) = A := by
  ext i j
  simp [trim,grow_entry,avg]

lemma grow_one (n : ℕ) : grow n 1 = 1 := by
  apply Matrix.ext
  intro u v
  obtain ⟨i,a,rfl⟩ := snoc_surj n u
  obtain ⟨j,b,rfl⟩ := snoc_surj n v
  by_cases h : a = b <;> simp [grow_entry,Matrix.one_apply,snoc_inj,h]

end

section
open Filter Topology

/-- Truncate at the m-th matrix and then embed by the finite tensor inclusions. -/
def cut (x : Family) (m : ℕ) : Family
  | 0 => x 0
  | n+1 => if n < m then x (n+1) else grow n (cut x m n)

lemma cut_low (x : Family) (m n : ℕ) (h : n ≤ m) : cut x m n = x n := by
  cases n with
  | zero => rfl
  | succ n => exact if_pos (Nat.lt_of_succ_le h)

lemma cut_high (x : Family) (m n : ℕ) (h : m ≤ n) :
    cut x m (n+1) = grow n (cut x m n) := by
  rw [cut,if_neg (not_lt.mpr h)]

lemma cut_local (x : Family) (m : ℕ) : localFamily (cut x m) := by
  refine ⟨m,?_⟩
  intro n hn i j a b
  rw [cut_high x m n hn,grow_entry]

lemma cut_coherent {x : Family} (hx : coherent x) (m : ℕ) : coherent (cut x m) := by
  intro n
  rcases lt_or_ge n m with h|h
  · rw [cut_low x m (n+1) h,cut_low x m n h.le,hx]
  · rw [cut_high x m n h,trim_grow]

lemma cut_bound {x : Family} {c : ℝ} (h : boundedBy c x) (m : ℕ) :
    boundedBy c (cut x m) := by
  intro n
  induction n with
  | zero => exact h 0
  | succ n ih =>
    rcases lt_or_ge n m with e|e
    · rw [cut_low x m (n+1) e]
      exact h (n+1)
    · rw [cut_high x m n e]
      exact (grow_le n _).trans ih

lemma cut_converges (x : Family) : Tendsto (cut x) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro n
  apply tendsto_const_nhds.congr'
  exact (eventually_ge_atTop n).mono fun m hm => (cut_low x m n hm).symm

lemma trim_continuous (n : ℕ) : Continuous (trim n) := by
  apply continuous_matrix
  intro i j
  exact ((continuous_id.matrix_elem (snoc n i 0) (snoc n j 0)).add
    (continuous_id.matrix_elem (snoc n i 1) (snoc n j 1))).div_const 2

lemma compatible_closed (c : ℝ) :
    IsClosed {x : Family | coherent x ∧ boundedBy c x} := by
  have hc : IsClosed {x : Family | coherent x} := by
    simp only [coherent,ofPred_forall]
    exact isClosed_iInter fun n => isClosed_eq
      ((trim_continuous n).comp (continuous_apply (n+1))) (continuous_apply n)
  have hb : IsClosed {x : Family | boundedBy c x} := by
    simp only [boundedBy,ofPred_forall]
    exact isClosed_iInter fun n => isClosed_le (continuous_apply n).norm continuous_const
  exact hc.inter hb

theorem closure_of_matrices : locallyGenerated := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx,hb⟩
    exact mem_closure_of_tendsto (cut_converges x) (Eventually.of_forall fun m =>
      ⟨cut_coherent hx m,cut_bound hb m,cut_local x m⟩)
  · exact closure_minimal (fun _ hx => ⟨hx.1,hx.2.1⟩) (compatible_closed 1)

end

section
lemma trim_le (n : ℕ) (A : Level (n+1)) : ‖trim n A‖ ≤ ‖A‖ := by
  let M (a : Bit) := A.submatrix (fun i => snoc n i a) (fun i => snoc n i a)
  have h (a : Bit) : ‖M a‖ ≤ ‖A‖ := submatrix_le A (snoc_fixed n a) (snoc_fixed n a)
  have e : trim n A = (2 : ℂ)⁻¹ • (M 0 + M 1) := by
    ext i j
    simp only [trim,Matrix.of_apply,avg,Matrix.smul_apply,Matrix.add_apply,
      smul_eq_mul,M,Matrix.submatrix_apply,div_eq_mul_inv,mul_comm]
  rw [e,norm_smul,norm_inv,Complex.norm_ofNat]
  linarith [norm_add_le (M 0) (M 1),h 0,h 1]

lemma finite_prefix (n : ℕ) (A : Level n) :
    ∃ x : Family, x n = A ∧ (∀ k < n, trim k (x (k+1)) = x k) ∧
      ∀ k ≤ n, ‖x k‖ ≤ ‖A‖ := by
  induction n with
  | zero =>
    refine ⟨Function.update 0 0 A,by simp,fun k hk => (Nat.not_lt_zero k hk).elim,?_⟩
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simp
  | succ n ih =>
    obtain ⟨x,hx,ht,hb⟩ := ih (trim n A)
    refine ⟨Function.update x (n+1) A,by simp,?_,?_⟩
    · intro k hk
      rw [Function.update_of_ne (ne_of_lt hk)]
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with h|h
      · subst k
        rw [Function.update_self,hx]
      · rw [Function.update_of_ne (ne_of_lt (Nat.succ_lt_succ h)),ht k h]
    · intro k hk
      rcases hk.eq_or_lt with h|h
      · subst k
        exact (congrArg norm (Function.update_self _ _ _)).le
      · rw [Function.update_of_ne (ne_of_lt h)]
        exact (hb k (Nat.le_of_lt_succ h)).trans (trim_le n A)

/-- Every finite matrix actually occurs, already in the eventually
local part, with no increase in its norm. -/
theorem realize_matrix (m : ℕ) (A : Level m) :
    ∃ x : Family, coherent x ∧ boundedBy ‖A‖ x ∧ doublesFrom m x ∧ x m = A := by
  obtain ⟨y,hy,ht,hb⟩ := finite_prefix m A
  refine ⟨cut y m,?_,?_,?_,(cut_low y m m le_rfl).trans hy⟩
  · intro n
    rcases lt_or_ge n m with h|h
    · rw [cut_low y m (n+1) h,cut_low y m n h.le,ht n h]
    · rw [cut_high y m n h,trim_grow]
  · intro n
    induction n with
    | zero => exact hb 0 (Nat.zero_le _)
    | succ n ih =>
      rcases lt_or_ge n m with h|h
      · rw [cut_low y m (n+1) h]
        exact hb (n+1) h
      · rw [cut_high y m n h]
        exact (grow_le n _).trans ih
  · intro n hn i j a b
    rw [cut_high y m n hn,grow_entry]

end

section
open Matrix

lemma grow_star (n : ℕ) (A : Level n) :
    star (grow n A) = grow n (star A) := by
  unfold grow
  rw [map_star,star_eq_conjTranspose,star_eq_conjTranspose,conjTranspose_submatrix]

lemma grow_mul (n : ℕ) (A B : Level n) :
    grow n A * grow n B = grow n (A * B) := by
  unfold grow
  rw [map_mul]
  exact Matrix.submatrix_mul_equiv (twoCopies (Ix n) A) (twoCopies (Ix n) B)
    (lastBit n).symm (lastBit n).symm (lastBit n).symm

lemma sum_last (n : ℕ) (f : Ix (n+1) → ℂ) :
    ∑ u, f u = ∑ i, ∑ a, f (snoc n i a) :=
  ((lastBit n).sum_comp f).symm.trans (Fintype.sum_prod_type _)

lemma grow_row (n : ℕ) (A : Level n) (T : Level (n+1)) (i : Ix n) (a : Bit) :
    (grow n A * T) (snoc n i a) (snoc n i a) =
      ∑ j, A i j * T (snoc n j a) (snoc n i a) := by
  rw [Matrix.mul_apply,sum_last n]
  simp [grow_entry]

lemma trace_level_mul (n : ℕ) (A : Level n) (T : Level (n+1)) :
    Matrix.trace (grow n A * T) = 2 * Matrix.trace (A * trim n T) := by
  change (∑ i, (grow n A * T) i i) = 2 * ∑ i, (A * trim n T) i i
  rw [sum_last n,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two,grow_row,grow_row,← Finset.sum_add_distrib,
    Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [trim,Matrix.of_apply,avg]
  ring

lemma cycle (n : ℕ) (A x B : Level n) :
    pairing n A x B = Matrix.trace (B * star A * x) / (2 : ℂ)^n := by
  unfold pairing
  rw [← mul_assoc,Matrix.trace_mul_cycle]

/-- Normalized partial trace is adjoint to the tensor inclusion. -/
lemma pairing_next (n : ℕ) (A B : Level n) (T : Level (n+1)) :
    pairing (n+1) (grow n A) T (grow n B) = pairing n A (trim n T) B := by
  rw [cycle,cycle n A,grow_star,grow_mul,trace_level_mul,pow_succ]
  rw [mul_comm ((2 : ℂ)^n),mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0)]

end

section
lemma grow_eq {T : Family} {k : ℕ} (ht : doublesFrom k T) {n : ℕ} (hn : k ≤ n) :
    T (n+1) = grow n (T n) := by
  apply Matrix.ext
  intro u v
  obtain ⟨i,a,rfl⟩ := snoc_surj n u
  obtain ⟨j,b,rfl⟩ := snoc_surj n v
  rw [ht n hn,grow_entry]

lemma tail_agrees {T U : Family} {k : ℕ} (ht : doublesFrom k T) (hu : doublesFrom k U)
    (h : T k = U k) {m : ℕ} (hm : k ≤ m) : T m = U m := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ n hn ih => rw [grow_eq ht hn,grow_eq hu hn,ih]

lemma pairing_agrees {x : Family} (hx : coherent x)
    {n : ℕ} {A B : Family} (ha : doublesFrom n A) (hb : doublesFrom n B)
    {m : ℕ} (hm : n ≤ m) :
    pairing n (A n) (x n) (B n) = pairing m (A m) (x m) (B m) := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [grow_eq ha hk,grow_eq hb hk,pairing_next,hx k]
    exact ih

lemma finite_coefficients {x : Family} (hx : coherent x) (hc : boundedBy 1 x)
    (hl : localFamily x) : matrixElements x ∈ finiteLeft := by
  obtain ⟨k,hk⟩ := hl
  exact ⟨k,x,hk,hc k,fun _ _ _ ha hb _ hm =>
    pairing_agrees hx ha hb ((le_max_left _ _).trans hm)⟩

/-- Even if a left multiplier is specified only from stage k on, the
normalized partial traces determine all its lower coordinates. -/
lemma lift_finite {y : WeakCoordinates} (hy : y ∈ finiteLeft) :
    ∃ x : Family, (coherent x ∧ boundedBy 1 x) ∧ matrixElements x = y := by
  obtain ⟨k,T,hT,hb,he⟩ := hy
  obtain ⟨x,hx,hc,hl,h⟩ := realize_matrix k (T k)
  refine ⟨x,⟨hx,fun n => (hc n).trans hb⟩,?_⟩
  funext n A B
  obtain ⟨U,_,_,hu,ea⟩ := realize_matrix n A
  obtain ⟨V,_,_,hv,eb⟩ := realize_matrix n B
  subst A B
  let m := max n k
  have ht : x m = T m := tail_agrees hl hT h (le_max_right n k)
  have hm := he n U V hu hv m le_rfl
  rw [← ht] at hm
  exact (pairing_agrees hx hu hv (le_max_left n k)).trans hm.symm

end

section
open Matrix

lemma coefficients_injective : Function.Injective matrixElements := by
  intro x y e
  funext n
  ext i j
  let B : Level n := Matrix.single j i 1
  have h : pairing n (star B) (x n) 1 = pairing n (star B) (y n) 1 :=
    congrArg (fun f : WeakCoordinates => f n (star B) 1) e
  unfold pairing at h
  rw [star_star,mul_one,mul_one,div_left_inj' (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))] at h
  unfold B at h
  simpa only [Matrix.trace_single_mul,one_smul] using h

lemma coefficients_continuous : Continuous matrixElements := by
  apply continuous_pi
  intro n
  apply continuous_pi
  intro A
  apply continuous_pi
  intro B
  exact (continuous_const.mul ((continuous_apply n).mul continuous_const)).matrix_trace.div_const _

lemma ball_compact : IsCompact {x : Family | coherent x ∧ boundedBy 1 x} := by
  have h (n : ℕ) : IsCompact {A : Level n | ‖A‖ ≤ 1} := by
    simpa only [Metric.closedBall,dist_zero_right] using isCompact_closedBall (0 : Level n) 1
  exact (isCompact_pi_infinite h).of_isClosed_subset (compatible_closed 1)
    (fun _ hx => hx.2)

theorem tracial_model : tracialModel := by
  refine Set.BijOn.mk ?_ coefficients_injective.injOn ?_
  · intro x hx
    rw [show {x : Family | coherent x ∧ boundedBy 1 x} =
      closure {x : Family | coherent x ∧ boundedBy 1 x ∧ localFamily x}
      from closure_of_matrices] at hx
    refine closure_mono ?_ (image_closure_subset_closure_image coefficients_continuous
      ⟨x,hx,rfl⟩)
    rintro _ ⟨v,⟨hv,hb,hl⟩,rfl⟩
    exact finite_coefficients hv hb hl
  · apply closure_minimal
    · exact fun _ hy => lift_finite hy
    · exact (ball_compact.image coefficients_continuous).isClosed

end

end
end Qubit

theorem OMA.solution : type_of% @OMA.S_mo_2100.main := by
  exact ⟨Qubit.tracial_model,Qubit.closure_of_matrices,Qubit.realize_matrix,
    Qubit.double_admissible,Qubit.double_arrow,Qubit.tower,Qubit.out,
    ⟨rfl,Qubit.tower_admissible⟩,fun _ _ _ => rfl,Qubit.final_tower,Qubit.splitting_iso⟩
