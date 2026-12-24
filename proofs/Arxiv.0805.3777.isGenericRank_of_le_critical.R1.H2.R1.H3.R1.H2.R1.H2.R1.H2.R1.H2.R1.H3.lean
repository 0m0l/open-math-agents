import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/- Tangent spanning for the 39 by 249 by 285 format.

Each split is a direct application of augmented tangent induction.
The matrix leaves and the final list are checked in the kernel. -/

namespace CriticalTensor

def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

end CriticalTensor

namespace CriticalTensor.Growth

open MvPolynomial

/-- A single surjective specialization gives a polynomial whose nonvanishing
guarantees surjectivity. Its determinant uses a fixed right inverse at that point. -/
lemma surjectivity_polynomial {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (x₀ : V → ℂ)
    (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q ≠ 0 ∧ ∀ x : V → ℂ,
      eval x Q ≠ 0 → Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let D := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have specialize (x : V → ℂ) : eval x D.det = (M.map (eval x) * B).det := by
    have hconst : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hconst]
  have hvalue : eval x₀ D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [specialize] at hx
    have hprod : Function.Surjective (M.map (eval x) * B).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro y
    obtain ⟨z, hz⟩ := hprod y
    refine ⟨B.mulVec z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz

lemma avoid_two {V : Type} {P Q : MvPolynomial V ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
  by_contra! h
  apply (mul_ne_zero hP hQ)
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_zero]
  by_cases hx : eval x P = 0
  · exact mul_eq_zero.mpr (Or.inl hx)
  · exact mul_eq_zero.mpr (Or.inr (h x hx))

end CriticalTensor.Growth

namespace CriticalAugmented

/-- Coordinates for ordinary rank-one tensors and the pairs that define full coordinate fibers. -/
structure Factors (A B C R U V W K : Type) where
  x : R → A → K
  y : R → B → K
  z : R → C → K
  ay : U → B → K
  az : U → C → K
  bx : V → A → K
  bz : V → C → K
  cx : W → A → K
  cy : W → B → K

/-- The full ordinary tangents and the extra coordinate fibers have zero joint annihilator. -/
def Detect {A B C R U V W K : Type} [Fintype A] [Fintype B] [Fintype C] [CommSemiring K]
    (F : Factors A B C R U V W K) : Prop :=
  ∀ H : A → B → C → K,
    (∀ t i, ∑ j, ∑ k, F.y t j * F.z t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.x t i * F.z t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.x t i * F.y t j * H i j k = 0) →
    (∀ t i, ∑ j, ∑ k, F.ay t j * F.az t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.bx t i * F.bz t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.cx t i * F.cy t j * H i j k = 0) → H = 0

/-- Existence of full augmented tangent span for three complex vector spaces. -/
def Aug (a b c r α β γ : ℕ) : Prop :=
  ∃ F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ, Detect F

end CriticalAugmented

namespace CriticalAugmented

variable {A B C R U V W K L : Type}

def Factors.map (F : Factors A B C R U V W K) (p : K → L) : Factors A B C R U V W L :=
  ⟨fun t i => p (F.x t i), fun t j => p (F.y t j), fun t k => p (F.z t k),
   fun t j => p (F.ay t j), fun t k => p (F.az t k), fun t i => p (F.bx t i),
   fun t k => p (F.bz t k), fun t i => p (F.cx t i), fun t j => p (F.cy t j)⟩

abbrev Row (A B C R U V W : Type) := ((R ⊕ U) × A) ⊕ (((R ⊕ V) × B) ⊕ ((R ⊕ W) × C))

/-- Each row tests a single coordinate direction in an ordinary tangent or extra fiber. -/
def rows [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K]
    (F : Factors A B C R U V W K) : Matrix (Row A B C R U V W) (A × B × C) K :=
  fun row d => row.elim
    (fun q => if d.1=q.2 then q.1.elim F.y F.ay d.2.1 * q.1.elim F.z F.az d.2.2 else 0)
    (Sum.elim (fun q => if d.2.1=q.2 then q.1.elim F.x F.bx d.1 * q.1.elim F.z F.bz d.2.2 else 0)
      (fun q => if d.2.2=q.2 then q.1.elim F.x F.cx d.1 * q.1.elim F.y F.cy d.2.1 else 0))

theorem rows_map [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K] [CommSemiring L]
    (F : Factors A B C R U V W K) (p : K →+* L) : (rows F).map p = rows (F.map p) := by
  ext q d
  rcases q with ⟨t|t,i⟩|⟨t|t,j⟩|⟨t|t,k⟩ <;> simp [Matrix.map_apply,rows,Factors.map,apply_ite] <;> split <;> simp_all

theorem injective_rows_iff [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Field K]
    (F : Factors A B C R U V W K) : Function.Injective (rows F).mulVec ↔ Detect F := by
  classical
  let pack (H : A → B → C → K) (d : A × B × C) := H d.1 d.2.1 d.2.2
  have testA (H : A → B → C → K) (t : R ⊕ U) (i : A) :
      (rows F).mulVec (pack H) (.inl (t,i)) =
      ∑ j, ∑ k,t.elim F.y F.ay j*t.elim F.z F.az k*H i j k := by
    change (∑ d : A × B × C, (rows F) (.inl (t,i)) d * pack H d) = _
    simp [rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testB (H : A → B → C → K) (t : R ⊕ V) (j : B) :
      (rows F).mulVec (pack H) (.inr (.inl (t,j))) =
      ∑ i, ∑ k,t.elim F.x F.bx i*t.elim F.z F.bz k*H i j k := by
    change (∑ d : A × B × C, (rows F) (.inr (.inl (t,j))) d * pack H d) = _
    simp [rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testC (H : A → B → C → K) (t : R ⊕ W) (k : C) :
      (rows F).mulVec (pack H) (.inr (.inr (t,k))) =
      ∑ i, ∑ j,t.elim F.x F.cx i*t.elim F.y F.cy j*H i j k := by
    change (∑ d : A × B × C, (rows F) (.inr (.inr (t,k))) d * pack H d) = _
    simp [rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_eq']
  constructor
  · intro inject H a b c a' b' c'
    have zero : (rows F).mulVec (pack H)=0 := by
      funext row
      rcases row with ⟨t|t,i⟩|⟨t|t,j⟩|⟨t|t,k⟩
      · exact (testA H _ _).trans (a t i)
      · exact (testA H _ _).trans (a' t i)
      · exact (testB H _ _).trans (b t j)
      · exact (testB H _ _).trans (b' t j)
      · exact (testC H _ _).trans (c t k)
      · exact (testC H _ _).trans (c' t k)
    have vanish := inject (zero.trans (Matrix.mulVec_zero (rows F)).symm)
    exact funext fun i => funext fun j => funext fun k => congrFun vanish (i,j,k)
  · intro detect
    change Function.Injective (rows F).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f hf
    let H (i : A) (j : B) (k : C) := f (i,j,k)
    have zero : (rows F).mulVec (pack H)=0 := hf
    have vanish := detect H
      (fun t i => (testA H (.inl t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inl t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inl t) k).symm.trans (congrFun zero _))
      (fun t i => (testA H (.inr t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inr t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inr t) k).symm.trans (congrFun zero _))
    exact funext fun ⟨i,j,k⟩ => congrFun (congrFun (congrFun vanish i) j) k

/-- The open condition on a list of independently named scalar coordinates. -/
theorem eval_rows_iff {Z : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (names : Factors A B C R U V W Z) (p : Z → ℂ) :
    Function.Injective ((rows (names.map (MvPolynomial.X : Z → MvPolynomial Z ℂ))).map
      (MvPolynomial.eval p)).mulVec ↔ Detect (names.map p) := by
  rw [rows_map, injective_rows_iff]
  have coord : (fun t : Z => MvPolynomial.eval p (MvPolynomial.X t))=p := by simp
  change Detect (names.map (fun t => MvPolynomial.eval p (MvPolynomial.X t))) ↔ _
  rw [coord]

end CriticalAugmented

namespace CriticalAugmented

/-- Coordinates belonging to just one side of a first-axis splitting. -/
inductive SideCoord (a b c r β γ : ℕ) where
  | x (t : Fin r) (i : Fin a)
  | y (t : Fin r) (j : Fin b)
  | z (t : Fin r) (k : Fin c)
  | bx (t : Fin β) (i : Fin a)
  | bz (t : Fin β) (k : Fin c)
  | cx (t : Fin γ) (i : Fin a)
  | cy (t : Fin γ) (j : Fin b)

variable {a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ}

abbrev Scalars (a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ) :=
  SideCoord a₁ b c r₁ β₁ γ₁ ⊕ (SideCoord a₂ b c r₂ β₂ γ₂ ⊕ (Fin α × (Fin b ⊕ Fin c)))

/-- The additional A-fibers on the first side share their second and third
factors with exactly the ordinary points on the second side, including their labels. -/
def leftNames : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) :=
  ⟨fun t i => .inl (.x t i), fun t j => .inl (.y t j), fun t k => .inl (.z t k),
   Fin.append (fun t j => .inr (.inr (t,.inl j))) (fun t j => .inr (.inl (.y t j))),
   Fin.append (fun t k => .inr (.inr (t,.inr k))) (fun t k => .inr (.inl (.z t k))),
   fun t i => .inl (.bx t i), fun t k => .inl (.bz t k),
   fun t i => .inl (.cx t i), fun t j => .inl (.cy t j)⟩

def rightNames : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) :=
  ⟨fun t i => .inr (.inl (.x t i)), fun t j => .inr (.inl (.y t j)), fun t k => .inr (.inl (.z t k)),
   Fin.append (fun t j => .inr (.inr (t,.inl j))) (fun t j => .inl (.y t j)),
   Fin.append (fun t k => .inr (.inr (t,.inr k))) (fun t k => .inl (.z t k)),
   fun t i => .inr (.inl (.bx t i)), fun t k => .inr (.inl (.bz t k)),
   fun t i => .inr (.inl (.cx t i)), fun t j => .inr (.inl (.cy t j))⟩

def SideCoord.read {a b c r α β γ : ℕ} {K : Type}
    (F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) K) :
    SideCoord a b c r β γ → K
  | .x t i => F.x t i
  | .y t j => F.y t j
  | .z t k => F.z t k
  | .bx t i => F.bx t i
  | .bz t k => F.bz t k
  | .cx t i => F.cx t i
  | .cy t j => F.cy t j

def extendLeft (F : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) ℂ) :
    (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ
  | .inl q => SideCoord.read F q
  | .inr (.inl (.y t j)) => F.ay (Fin.natAdd α t) j
  | .inr (.inl (.z t k)) => F.az (Fin.natAdd α t) k
  | .inr (.inl _) => 0
  | .inr (.inr (t,.inl j)) => F.ay (Fin.castAdd r₂ t) j
  | .inr (.inr (t,.inr k)) => F.az (Fin.castAdd r₂ t) k

def extendRight (F : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) ℂ) :
    (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ
  | .inr (.inl q) => SideCoord.read F q
  | .inl (.y t j) => F.ay (Fin.natAdd α t) j
  | .inl (.z t k) => F.az (Fin.natAdd α t) k
  | .inl _ => 0
  | .inr (.inr (t,.inl j)) => F.ay (Fin.castAdd r₁ t) j
  | .inr (.inr (t,.inr k)) => F.az (Fin.castAdd r₁ t) k

theorem left_realizes
    (F : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) ℂ) :
    leftNames.map (extendLeft (a₂:=a₂) (β₂:=β₂) (γ₂:=γ₂) (α:=α) F) = F := by
  cases F
  unfold Factors.map leftNames
  congr 1 <;> try rfl
  all_goals
    funext t j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) t <;>
      simp [extendLeft]

theorem right_realizes
    (F : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) ℂ) :
    rightNames.map (extendRight (a₁:=a₁) (β₁:=β₁) (γ₁:=γ₁) (α:=α) F) = F := by
  cases F
  unfold Factors.map rightNames
  congr 1 <;> try rfl
  all_goals
    funext t j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) t <;>
      simp [extendRight]

private theorem transpose_onto_iff {I J K : Type} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) : Function.Surjective M.transpose.mulVec ↔ Function.Injective M.mulVec := by
  classical
  constructor
  · intro onto
    obtain ⟨B,inverse⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
    have left : B.transpose*M = 1 := by simpa using congrArg Matrix.transpose inverse
    intro f g equal
    have both := congrArg B.transpose.mulVec equal
    simpa only [Matrix.mulVec_mulVec,left,Matrix.one_mulVec] using both
  · intro inject
    have eq := LinearMap.finrank_range_of_inj (f:=M.mulVecLin) inject
    change M.rank = Module.finrank K (J → K) at eq
    rw [← Matrix.rank_transpose] at eq
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq eq)

private theorem common_pair {Z I₁ J₁ I₂ J₂ : Type} [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂]
    (M₁ : Matrix I₁ J₁ (MvPolynomial Z ℂ)) (M₂ : Matrix I₂ J₂ (MvPolynomial Z ℂ))
    (h₁ : ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec)
    (h₂ : ∃ p : Z → ℂ, Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec) :
    ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec ∧
      Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec := by
  classical
  obtain ⟨p,hp⟩ := h₁
  obtain ⟨q,hq⟩ := h₂
  obtain ⟨P,nzP,hP⟩ := CriticalTensor.Growth.surjectivity_polynomial M₁.transpose p
    ((transpose_onto_iff _).mpr hp)
  obtain ⟨Q,nzQ,hQ⟩ := CriticalTensor.Growth.surjectivity_polynomial M₂.transpose q
    ((transpose_onto_iff _).mpr hq)
  obtain ⟨x,hx,hy⟩ := CriticalTensor.Growth.avoid_two nzP nzQ
  exact ⟨x,(transpose_onto_iff _).mp (hP x hx),(transpose_onto_iff _).mp (hQ x hy)⟩

/-- The two child witnesses can be chosen with all shared factor coordinates identical. -/
theorem common_children (one : Aug a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug a₂ b c r₂ (α+r₁) β₂ γ₂) :
    ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Detect (leftNames.map p) ∧ Detect (rightNames.map p) := by
  let X : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → MvPolynomial (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) ℂ := MvPolynomial.X
  let L : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) := leftNames
  let R : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) := rightNames
  obtain ⟨F,hF⟩ := one
  obtain ⟨G,hG⟩ := two
  have hL : ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Function.Injective ((rows (L.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendLeft F,(eval_rows_iff L _).mpr ?_⟩
    simpa only [L,left_realizes] using hF
  have hR : ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Function.Injective ((rows (R.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendRight G,(eval_rows_iff R _).mpr ?_⟩
    simpa only [R,right_realizes] using hG
  obtain ⟨p,l,r⟩ := common_pair (rows (L.map X)) (rows (R.map X)) hL hR
  exact ⟨p,(eval_rows_iff L p).mp l,(eval_rows_iff R p).mp r⟩

end CriticalAugmented

namespace CriticalAugmented

variable {a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ}

/-- Place each ordinary mark and each B- or C-fiber on its own summand of the first axis.
The A-fibers retain both first-axis summands. -/
def parentFactors (p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ) :
    Factors (Fin (a₁+a₂)) (Fin b) (Fin c) (Fin (r₁+r₂)) (Fin α) (Fin (β₁+β₂)) (Fin (γ₁+γ₂)) ℂ :=
  ⟨Fin.append (fun t => Fin.append (fun i => p (.inl (.x t i))) 0)
      (fun t => Fin.append 0 (fun i => p (.inr (.inl (.x t i))))),
   Fin.append (fun t j => p (.inl (.y t j))) (fun t j => p (.inr (.inl (.y t j)))),
   Fin.append (fun t k => p (.inl (.z t k))) (fun t k => p (.inr (.inl (.z t k)))),
   (fun t j => p (.inr (.inr (t,.inl j)))), (fun t k => p (.inr (.inr (t,.inr k)))),
   Fin.append (fun t => Fin.append (fun i => p (.inl (.bx t i))) 0)
      (fun t => Fin.append 0 (fun i => p (.inr (.inl (.bx t i))))),
   Fin.append (fun t k => p (.inl (.bz t k))) (fun t k => p (.inr (.inl (.bz t k)))),
   Fin.append (fun t => Fin.append (fun i => p (.inl (.cx t i))) 0)
      (fun t => Fin.append 0 (fun i => p (.inr (.inl (.cx t i))))),
   Fin.append (fun t j => p (.inl (.cy t j))) (fun t j => p (.inr (.inl (.cy t j))))⟩

/-- A normal annihilating the assembled parent restricts to a normal in
each child. Cross directions of ordinary tangents supply the other child's additional A-fibers. -/
theorem detect_parent (p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ) (left : Detect (leftNames.map p)) (right : Detect (rightNames.map p)) :
    Detect (parentFactors p) := by
  intro H ha hb hc hα hβ hγ
  have hl : (fun i : Fin a₁ => H (Fin.castAdd a₂ i))=0 := by
    apply left
    · intro t i
      simpa [parentFactors,Factors.map,leftNames] using ha (Fin.castAdd r₂ t) (Fin.castAdd a₂ i)
    · intro t j
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hb (Fin.castAdd r₂ t) j
    · intro t k
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hc (Fin.castAdd r₂ t) k
    · intro t i
      refine Fin.addCases (fun q => ?_) (fun q => ?_) t
      · simpa [parentFactors,Factors.map,leftNames] using hα q (Fin.castAdd a₂ i)
      · simpa [parentFactors,Factors.map,leftNames] using ha (Fin.natAdd r₁ q) (Fin.castAdd a₂ i)
    · intro t j
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hβ (Fin.castAdd β₂ t) j
    · intro t k
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hγ (Fin.castAdd γ₂ t) k
  have hr : (fun i : Fin a₂ => H (Fin.natAdd a₁ i))=0 := by
    apply right
    · intro t i
      simpa [parentFactors,Factors.map,rightNames] using ha (Fin.natAdd r₁ t) (Fin.natAdd a₁ i)
    · intro t j
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hb (Fin.natAdd r₁ t) j
    · intro t k
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hc (Fin.natAdd r₁ t) k
    · intro t i
      refine Fin.addCases (fun q => ?_) (fun q => ?_) t
      · simpa [parentFactors,Factors.map,rightNames] using hα q (Fin.natAdd a₁ i)
      · simpa [parentFactors,Factors.map,rightNames] using ha (Fin.castAdd r₂ q) (Fin.natAdd a₁ i)
    · intro t j
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hβ (Fin.natAdd β₁ t) j
    · intro t k
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hγ (Fin.natAdd γ₁ t) k
  funext i
  exact Fin.addCases (congrFun hl) (congrFun hr) i

/-- The full-span three-factor superabundance splitting theorem of Abo, Ottaviani and Peterson. -/
theorem split_first (one : Aug a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug a₂ b c r₂ (α+r₁) β₂ γ₂) :
    Aug (a₁+a₂) b c (r₁+r₂) α (β₁+β₂) (γ₁+γ₂) := by
  obtain ⟨p,left,right⟩ := common_children one two
  exact ⟨parentFactors p,detect_parent p left right⟩

end CriticalAugmented



namespace CriticalAugmented

/-- The primal augmented tangent expression with unrestricted coefficients in every tangent direction. -/
def Full {A B C R U V W K : Type} [Fintype R] [Fintype U] [Fintype V] [Fintype W] [CommSemiring K]
    (F : Factors A B C R U V W K) : Prop :=
  ∀ T : A → B → C → K,
    ∃ u : R → A → K, ∃ v : R → B → K, ∃ w : R → C → K,
    ∃ a : U → A → K, ∃ b : V → B → K, ∃ c : W → C → K, ∀ i j k,
      T i j k = (∑ t, (u t i*(F.y t j*F.z t k) + F.x t i*(v t j*F.z t k) +
        F.x t i*(F.y t j*w t k))) + (∑ t,a t i*(F.ay t j*F.az t k)) +
        (∑ t,F.bx t i*(b t j*F.bz t k)) + (∑ t,F.cx t i*(F.cy t j*c t k))

/-- Finite-dimensional duality identifies the six annihilation tests with
the actual primal spans of ordinary tangents and of all three kinds of extra fibers. -/
theorem detect_iff_full {A B C R U V W K : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype R] [Fintype U] [Fintype V] [Fintype W] [Field K]
    (F : Factors A B C R U V W K) : Detect F ↔ Full F := by
  classical
  rw [← injective_rows_iff,← transpose_onto_iff]
  let E := Row A B C R U V W
  let pack (u : R → A → K) (v : R → B → K) (w : R → C → K)
      (a : U → A → K) (b : V → B → K) (c : W → C → K) (q : E) :=
    q.elim (fun p => p.1.elim u a p.2) (Sum.elim (fun p => p.1.elim v b p.2) (fun p => p.1.elim w c p.2))
  have action (f : E → K) (i : A) (j : B) (k : C) :
      (rows F).transpose.mulVec f (i,j,k) =
      (∑ t, (f (.inl (.inl t,i))*(F.y t j*F.z t k) + F.x t i*(f (.inr (.inl (.inl t,j)))*F.z t k) +
        F.x t i*(F.y t j*f (.inr (.inr (.inl t,k)))))) +
        (∑ t,f (.inl (.inr t,i))*(F.ay t j*F.az t k)) +
        (∑ t,F.bx t i*(f (.inr (.inl (.inr t,j)))*F.bz t k)) +
        (∑ t,F.cx t i*(F.cy t j*f (.inr (.inr (.inr t,k))))) := by
    change (∑ q : Row A B C R U V W,rows F q (i,j,k)*f q)=_
    simp only [Row,Fintype.sum_sum_type,Fintype.sum_prod_type,rows,Sum.elim_inl,Sum.elim_inr,ite_mul,
      zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_add_distrib]
    simp only [mul_left_comm,mul_comm]
    abel
  constructor
  · intro onto T
    obtain ⟨f,hf⟩ := onto (fun q => T q.1 q.2.1 q.2.2)
    exact ⟨fun t i => f (.inl (.inl t,i)),fun t j => f (.inr (.inl (.inl t,j))),
      fun t k => f (.inr (.inr (.inl t,k))),fun t i => f (.inl (.inr t,i)),
      fun t j => f (.inr (.inl (.inr t,j))),fun t k => f (.inr (.inr (.inr t,k))),
      fun i j k => (congrFun hf (i,j,k)).symm.trans (action f i j k)⟩
  · intro full T
    obtain ⟨u,v,w,a,b,c,eq⟩ := full fun i j k => T (i,j,k)
    refine ⟨pack u v w a b c,?_⟩
    funext ⟨i,j,k⟩
    exact (action _ i j k).trans (eq i j k).symm

theorem zero_iff_spans {a b c r : ℕ} :
    Aug a b c r 0 0 0 ↔ CriticalTensor.Spans a b c r := by
  constructor
  · rintro ⟨F,detect⟩
    refine ⟨F.x,F.y,F.z,fun T => ?_⟩
    obtain ⟨u,v,w,_,_,_,eq⟩ := (detect_iff_full F).mp detect T
    exact ⟨u,v,w,fun i j k => by simpa using eq i j k⟩
  · rintro ⟨x,y,z,onto⟩
    let F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin 0) (Fin 0) (Fin 0) ℂ :=
      ⟨x,y,z,0,0,0,0,0,0⟩
    refine ⟨F,(detect_iff_full F).mpr (fun T => ?_)⟩
    obtain ⟨u,v,w,eq⟩ := onto T
    exact ⟨u,v,w,0,0,0,fun i j k => by simpa [F] using eq i j k⟩

end CriticalAugmented

namespace CriticalAugmented

/-- Interchange the first and second axes, together with their partial tangent counts. -/
theorem swap_first_second {a b c r α β γ : ℕ} (h : Aug a b c r α β γ) : Aug b a c r β α γ := by
  classical
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin b) (Fin a) (Fin c) (Fin r) (Fin β) (Fin α) (Fin γ) ℂ :=
    ⟨F.y,F.x,F.z,F.bx,F.bz,F.ay,F.az,F.cy,F.cx⟩
  refine ⟨G,(detect_iff_full G).mpr (fun T => ?_)⟩
  obtain ⟨u,v,w,l,m,n,eq⟩ := (detect_iff_full F).mp detect (fun i j k => T j i k)
  refine ⟨v,u,w,m,l,n,fun j i k => ?_⟩
  rw [eq i j k]
  simp only [G,Finset.sum_add_distrib,mul_comm,mul_left_comm,mul_assoc]
  abel

/-- Interchange the last two axes, together with their partial tangent counts. -/
theorem swap_last_two {a b c r α β γ : ℕ} (h : Aug a b c r α β γ) : Aug a c b r α γ β := by
  classical
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin a) (Fin c) (Fin b) (Fin r) (Fin α) (Fin γ) (Fin β) ℂ :=
    ⟨F.x,F.z,F.y,F.az,F.ay,F.cx,F.cy,F.bx,F.bz⟩
  refine ⟨G,(detect_iff_full G).mpr (fun T => ?_)⟩
  obtain ⟨u,v,w,l,m,n,eq⟩ := (detect_iff_full F).mp detect (fun i j k => T i k j)
  refine ⟨u,w,v,l,n,m,fun i k j => ?_⟩
  rw [eq i j k]
  simp only [G,Finset.sum_add_distrib,mul_comm,mul_left_comm]
  abel

theorem split_second {a b₁ b₂ c r₁ r₂ α₁ α₂ β γ₁ γ₂ : ℕ}
    (one : Aug a b₁ c r₁ α₁ (β+r₂) γ₁) (two : Aug a b₂ c r₂ α₂ (β+r₁) γ₂) :
    Aug a (b₁+b₂) c (r₁+r₂) (α₁+α₂) β (γ₁+γ₂) :=
  swap_first_second (split_first (swap_first_second one) (swap_first_second two))

theorem split_third {a b c₁ c₂ r₁ r₂ α₁ α₂ β₁ β₂ γ : ℕ}
    (one : Aug a b c₁ r₁ α₁ β₁ (γ+r₂)) (two : Aug a b c₂ r₂ α₂ β₂ (γ+r₁)) :
    Aug a b (c₁+c₂) (r₁+r₂) (α₁+α₂) (β₁+β₂) γ :=
  swap_last_two (split_second (swap_last_two one) (swap_last_two two))

end CriticalAugmented

namespace CriticalAugmented

/-- On a one-dimensional first factor, the ordinary points and the extra
row and column fibers cover the matrix outside one rectangle. One first-axis
fiber for each position of the remaining rectangle suffices. -/
theorem matrix_leaf {b c r α β γ : ℕ} (room : (b-r-γ)*(c-r-β)≤α) :
    Aug 1 b c r α β γ := by
  classical
  let rows := b-r-γ
  let cols := c-r-β
  let coord {n : ℕ} (s : ℕ) (i : Fin n) : ℂ := if i.val=s then 1 else 0
  let F : Factors (Fin 1) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ :=
    { x := fun _ _ => 1
      y := fun t => coord t.val
      z := fun t => coord t.val
      ay := fun t => coord (r+γ+t.val/cols)
      az := fun t => coord (r+β+t.val%cols)
      bx := fun _ _ => 1
      bz := fun t => coord (r+t.val)
      cx := fun _ _ => 1
      cy := fun t => coord (r+t.val) }
  refine ⟨F,?_⟩
  intro H _ ordinaryCol ordinaryRow remaining extraCol extraRow
  have pick {n : ℕ} (j : Fin n) (v : Fin n→ℂ) : (∑ i,coord j.val i*v i)=v j := by
    simp [coord,Fin.val_inj,ite_mul,Finset.sum_ite_eq']
  have row (j : Fin b) (k : Fin c) : (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord j.val x*H i x k)=H 0 j k := by
    simp only [one_mul,Fin.sum_univ_one,pick]
  have col (j : Fin b) (k : Fin c) : (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord k.val x*H i j x)=H 0 j k := by
    simp only [one_mul,Fin.sum_univ_one,pick]
  have cell (j : Fin b) (k : Fin c) :
      (∑ x : Fin b,∑ y : Fin c,coord j.val x*coord k.val y*H 0 x y)=H 0 j k := by
    calc
      _ = ∑ x : Fin b,coord j.val x*(∑ y : Fin c,coord k.val y*H 0 x y) := by
        simp only [Finset.mul_sum,mul_assoc]
      _ = _ := by simp only [pick]
  funext i j k
  have ei : i=0 := Subsingleton.elim _ _
  subst i
  change H 0 j k=0
  by_cases jr : j.val<r
  · exact (row j k).symm.trans (ordinaryRow ⟨j.val,jr⟩ k)
  by_cases jg : j.val<r+γ
  · let t : Fin γ := ⟨j.val-r,by omega⟩
    have index : r+t.val=j.val := by dsimp [t]; omega
    have h := extraRow t k
    change (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord (r+t.val) x*H i x k)=0 at h
    rwa [index,row] at h
  by_cases kr : k.val<r
  · exact (col j k).symm.trans (ordinaryCol ⟨k.val,kr⟩ j)
  by_cases kb : k.val<r+β
  · let t : Fin β := ⟨k.val-r,by omega⟩
    have index : r+t.val=k.val := by dsimp [t]; omega
    have h := extraCol t j
    change (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord (r+t.val) x*H i j x)=0 at h
    rwa [index,col] at h
  let y : Fin rows := ⟨j.val-(r+γ),by have := j.isLt; dsimp [rows]; omega⟩
  let z : Fin cols := ⟨k.val-(r+β),by have := k.isLt; dsimp [cols]; omega⟩
  let t : Fin α := ⟨(finProdFinEquiv (y,z)).val,(finProdFinEquiv (y,z)).isLt.trans_le room⟩
  have positive : 0<cols := Nat.zero_lt_of_lt z.isLt
  have ri : r+γ+t.val/cols=j.val := by
    change r+γ+(z.val+cols*y.val)/cols=j.val
    rw [Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt z.isLt,Nat.zero_add]
    dsimp [y]
    omega
  have ci : r+β+t.val%cols=k.val := by
    change r+β+(z.val+cols*y.val)%cols=k.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z.isLt]
    dsimp [z]
    omega
  have h := remaining t 0
  change (∑ x : Fin b,∑ q : Fin c,coord (r+γ+t.val/cols) x*coord (r+β+t.val%cols) q*H 0 x q)=0 at h
  rwa [ri,ci,cell] at h

end CriticalAugmented

namespace CriticalAugmented

/-- A small configuration whose six partials detect all twelve coordinates. -/
private def tiny : Factors (Fin 2) (Fin 2) (Fin 3) (Fin 0) (Fin 3) (Fin 3) (Fin 0) ℂ where
  x i := i.elim0
  y i := i.elim0
  z i := i.elim0
  ay := ![![1,0], ![0,1], ![1,1]]
  az := ![![1,0,0], ![0,1,0], ![0,0,1]]
  bx := ![![1,0], ![0,1], ![1,1]]
  bz := ![![1,1,0], ![1,0,1], ![0,1,1]]
  cx i := i.elim0
  cy i := i.elim0

theorem two_two_three : Aug 2 2 3 0 3 3 0 := by
  refine ⟨tiny, ?_⟩
  intro H _ _ _ A B _
  have a00 := A 0 0
  have a01 := A 0 1
  have a10 := A 1 0
  have a11 := A 1 1
  have a20 := A 2 0
  have a21 := A 2 1
  have b00 := B 0 0
  have b01 := B 0 1
  have b10 := B 1 0
  have b11 := B 1 1
  have b20 := B 2 0
  have b21 := B 2 1
  simp [tiny, Fin.sum_univ_succ] at a00 a01 a10 a11 a20 a21 b00 b01 b10 b11 b20 b21
  simp only [a00, a01, a10, add_zero, zero_add] at b00 b01 b10
  simp only [b10, zero_add] at a21
  simp only [a21, a10, a11, add_zero, zero_add] at b11 b21
  simp only [b21, add_zero] at a20
  simp only [b00, a20, b10, add_zero, zero_add] at b20
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [a00, a01, a10, a11, a20, a21, b00, b01, b10, b11, b20, b21]

end CriticalAugmented

namespace CriticalAugmented.Masked

/-- Further prescribed zero entries of the normal, indexed from zero. -/
abbrev Mask := ℕ → ℕ → ℕ → Bool

/-- The full ordinary tangents and the extra coordinate fibers have zero joint annihilator. -/
def Detect {A B C R U V W K : Type} [Fintype A] [Fintype B] [Fintype C] [CommSemiring K]
    (S : A → B → C → Bool) (F : Factors A B C R U V W K) : Prop :=
  ∀ H : A → B → C → K,
    (∀ t i, ∑ j, ∑ k, F.y t j * F.z t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.x t i * F.z t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.x t i * F.y t j * H i j k = 0) →
    (∀ t i, ∑ j, ∑ k, F.ay t j * F.az t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.bx t i * F.bz t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.cx t i * F.cy t j * H i j k = 0) →
    (∀ i j k, S i j k = true → H i j k = 0) → H = 0

/-- Existence of full augmented tangent span for three complex vector spaces. -/
def Aug (s : Mask) (a b c r α β γ : ℕ) : Prop :=
  ∃ F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ,
    Detect (fun i j k => s i.val j.val k.val) F


theorem ordinary {s : Mask} {a b c r x y z : ℕ} (h : CriticalAugmented.Aug a b c r x y z) :
    Aug s a b c r x y z := by
  obtain ⟨F,hF⟩ := h
  exact ⟨F, fun H u v w l m n _ => hF H u v w l m n⟩

variable {A B C R U V W K L : Type}

def entries [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K]
    (S : A → B → C → Bool) (F : Factors A B C R U V W K) :
    Matrix (Row A B C R U V W ⊕ (A × B × C)) (A × B × C) K :=
  fun row d => row.elim (fun r => rows F r d)
    (fun t => if S t.1 t.2.1 t.2.2 then if d=t then 1 else 0 else 0)

theorem entries_map [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K] [CommSemiring L]
    (S : A → B → C → Bool) (F : Factors A B C R U V W K) (p : K →+* L) :
    (entries S F).map p = entries S (F.map p) := by
  ext (q|d) e
  · exact congrFun (congrFun (rows_map F p) q) e
  · by_cases hi : S d.1 d.2.1 d.2.2 = true <;> by_cases he : e=d <;> simp [Matrix.map_apply,entries,hi,he]

theorem injective_entries_iff [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Field K]
    (S : A → B → C → Bool) (F : Factors A B C R U V W K) : Function.Injective (entries S F).mulVec ↔ Detect S F := by
  classical
  let pack (H : A → B → C → K) (d : A × B × C) := H d.1 d.2.1 d.2.2
  have testA (H : A → B → C → K) (t : R ⊕ U) (i : A) :
      (entries S F).mulVec (pack H) (.inl (.inl (t,i))) =
      ∑ j, ∑ k,t.elim F.y F.ay j*t.elim F.z F.az k*H i j k := by
    change (∑ d : A × B × C, (entries S F) (.inl (.inl (t,i))) d * pack H d) = _
    simp [entries,rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testB (H : A → B → C → K) (t : R ⊕ V) (j : B) :
      (entries S F).mulVec (pack H) (.inl (.inr (.inl (t,j)))) =
      ∑ i, ∑ k,t.elim F.x F.bx i*t.elim F.z F.bz k*H i j k := by
    change (∑ d : A × B × C, (entries S F) (.inl (.inr (.inl (t,j)))) d * pack H d) = _
    simp [entries,rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testC (H : A → B → C → K) (t : R ⊕ W) (k : C) :
      (entries S F).mulVec (pack H) (.inl (.inr (.inr (t,k)))) =
      ∑ i, ∑ j,t.elim F.x F.cx i*t.elim F.y F.cy j*H i j k := by
    change (∑ d : A × B × C, (entries S F) (.inl (.inr (.inr (t,k)))) d * pack H d) = _
    simp [entries,rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_eq']
  have testD (H : A → B → C → K) (i : A) (j : B) (k : C) :
      (entries S F).mulVec (pack H) (.inr (i,j,k)) =
        if S i j k then H i j k else 0 := by
    change (∑ d : A × B × C, entries S F (.inr (i,j,k)) d * pack H d) = _
    simp [entries,pack,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  constructor
  · intro inject H a b c a' b' c' m
    have zero : (entries S F).mulVec (pack H)=0 := by
      funext row
      rcases row with (⟨t|t,i⟩|⟨t|t,j⟩|⟨t|t,k⟩)|⟨i,j,k⟩
      · exact (testA H _ _).trans (a t i)
      · exact (testA H _ _).trans (a' t i)
      · exact (testB H _ _).trans (b t j)
      · exact (testB H _ _).trans (b' t j)
      · exact (testC H _ _).trans (c t k)
      · exact (testC H _ _).trans (c' t k)
      · rw [testD]
        split
        · exact m i j k (by assumption)
        · rfl
    have vanish := inject (zero.trans (Matrix.mulVec_zero (entries S F)).symm)
    exact funext fun i => funext fun j => funext fun k => congrFun vanish (i,j,k)
  · intro detect
    change Function.Injective (entries S F).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f hf
    let H (i : A) (j : B) (k : C) := f (i,j,k)
    have zero : (entries S F).mulVec (pack H)=0 := hf
    have vanish := detect H
      (fun t i => (testA H (.inl t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inl t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inl t) k).symm.trans (congrFun zero _))
      (fun t i => (testA H (.inr t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inr t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inr t) k).symm.trans (congrFun zero _))
      (fun i j k e => by simpa only [e, if_true, Pi.zero_apply] using (testD H i j k).symm.trans (congrFun zero _))
    exact funext fun ⟨i,j,k⟩ => congrFun (congrFun (congrFun vanish i) j) k

/-- The open condition on a list of independently named scalar coordinates. -/
theorem eval_entries_iff {Z : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (S : A → B → C → Bool) (names : Factors A B C R U V W Z) (p : Z → ℂ) :
    Function.Injective ((entries S (names.map (MvPolynomial.X : Z → MvPolynomial Z ℂ))).map
      (MvPolynomial.eval p)).mulVec ↔ Detect S (names.map p) := by
  rw [entries_map, injective_entries_iff]
  have coord : (fun t : Z => MvPolynomial.eval p (MvPolynomial.X t))=p := by simp
  change Detect S (names.map (fun t => MvPolynomial.eval p (MvPolynomial.X t))) ↔ _
  rw [coord]

variable {a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ}

private theorem transpose_onto_iff {I J K : Type} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) : Function.Surjective M.transpose.mulVec ↔ Function.Injective M.mulVec := by
  classical
  constructor
  · intro onto
    obtain ⟨B,inverse⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
    have left : B.transpose*M = 1 := by simpa using congrArg Matrix.transpose inverse
    intro f g equal
    have both := congrArg B.transpose.mulVec equal
    simpa only [Matrix.mulVec_mulVec,left,Matrix.one_mulVec] using both
  · intro inject
    have eq := LinearMap.finrank_range_of_inj (f:=M.mulVecLin) inject
    change M.rank = Module.finrank K (J → K) at eq
    rw [← Matrix.rank_transpose] at eq
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq eq)

private theorem common_pair {Z I₁ J₁ I₂ J₂ : Type} [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂]
    (M₁ : Matrix I₁ J₁ (MvPolynomial Z ℂ)) (M₂ : Matrix I₂ J₂ (MvPolynomial Z ℂ))
    (h₁ : ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec)
    (h₂ : ∃ p : Z → ℂ, Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec) :
    ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec ∧
      Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec := by
  classical
  obtain ⟨p,hp⟩ := h₁
  obtain ⟨q,hq⟩ := h₂
  obtain ⟨P,nzP,hP⟩ := CriticalTensor.Growth.surjectivity_polynomial M₁.transpose p
    ((transpose_onto_iff _).mpr hp)
  obtain ⟨Q,nzQ,hQ⟩ := CriticalTensor.Growth.surjectivity_polynomial M₂.transpose q
    ((transpose_onto_iff _).mpr hq)
  obtain ⟨x,hx,hy⟩ := CriticalTensor.Growth.avoid_two nzP nzQ
  exact ⟨x,(transpose_onto_iff _).mp (hP x hx),(transpose_onto_iff _).mp (hQ x hy)⟩

/-- The two child witnesses can be chosen with all shared factor coordinates identical. -/
theorem common_children {s t : Mask} (one : Aug s a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug t a₂ b c r₂ (α+r₁) β₂ γ₂) :
    ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Detect (fun i j k => s i.val j.val k.val) (leftNames.map p) ∧ Detect (fun i j k => t i.val j.val k.val) (rightNames.map p) := by
  let S (i : Fin a₁) (j : Fin b) (k : Fin c) := s i.val j.val k.val
  let T (i : Fin a₂) (j : Fin b) (k : Fin c) := t i.val j.val k.val
  let X : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → MvPolynomial (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) ℂ := MvPolynomial.X
  let L : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) := leftNames
  let R : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) := rightNames
  obtain ⟨F,hF⟩ := one
  obtain ⟨G,hG⟩ := two
  have hL : ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Function.Injective ((entries S (L.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendLeft F,(eval_entries_iff S L _).mpr ?_⟩
    simpa only [L,left_realizes] using hF
  have hR : ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Function.Injective ((entries T (R.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendRight G,(eval_entries_iff T R _).mpr ?_⟩
    simpa only [R,right_realizes] using hG
  obtain ⟨p,l,r⟩ := common_pair (entries S (L.map X)) (entries T (R.map X)) hL hR
  exact ⟨p,(eval_entries_iff S L p).mp l,(eval_entries_iff T R p).mp r⟩

/-- A normal annihilating the assembled parent restricts to a normal in
each child. Cross directions of ordinary tangents supply the other child's additional A-fibers. -/
theorem detect_parent {s : Mask} (p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ)
    (left : Detect (fun i j k => s i.val j.val k.val) (leftNames.map p))
    (right : Detect (fun i j k => s (a₁+i.val) j.val k.val) (rightNames.map p)) :
    Detect (fun i j k => s i.val j.val k.val) (parentFactors p) := by
  intro H ha hb hc hα hβ hγ mask
  have hl : (fun i : Fin a₁ => H (Fin.castAdd a₂ i))=0 := by
    apply left
    · intro t i
      simpa [parentFactors,Factors.map,leftNames] using ha (Fin.castAdd r₂ t) (Fin.castAdd a₂ i)
    · intro t j
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hb (Fin.castAdd r₂ t) j
    · intro t k
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hc (Fin.castAdd r₂ t) k
    · intro t i
      refine Fin.addCases (fun q => ?_) (fun q => ?_) t
      · simpa [parentFactors,Factors.map,leftNames] using hα q (Fin.castAdd a₂ i)
      · simpa [parentFactors,Factors.map,leftNames] using ha (Fin.natAdd r₁ q) (Fin.castAdd a₂ i)
    · intro t j
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hβ (Fin.castAdd β₂ t) j
    · intro t k
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hγ (Fin.castAdd γ₂ t) k
    · exact fun i j k => mask (Fin.castAdd a₂ i) j k
  have hr : (fun i : Fin a₂ => H (Fin.natAdd a₁ i))=0 := by
    apply right
    · intro t i
      simpa [parentFactors,Factors.map,rightNames] using ha (Fin.natAdd r₁ t) (Fin.natAdd a₁ i)
    · intro t j
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hb (Fin.natAdd r₁ t) j
    · intro t k
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hc (Fin.natAdd r₁ t) k
    · intro t i
      refine Fin.addCases (fun q => ?_) (fun q => ?_) t
      · simpa [parentFactors,Factors.map,rightNames] using hα q (Fin.natAdd a₁ i)
      · simpa [parentFactors,Factors.map,rightNames] using ha (Fin.castAdd r₂ q) (Fin.natAdd a₁ i)
    · intro t j
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hβ (Fin.natAdd β₁ t) j
    · intro t k
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hγ (Fin.natAdd γ₁ t) k
    · exact fun i j k => mask (Fin.natAdd a₁ i) j k
  funext i
  exact Fin.addCases (congrFun hl) (congrFun hr) i

/-- The full-span three-factor superabundance splitting theorem of Abo, Ottaviani and Peterson. -/
theorem split_first {s : Mask} (one : Aug s a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug (fun i j k => s (a₁+i) j k) a₂ b c r₂ (α+r₁) β₂ γ₂) :
    Aug s (a₁+a₂) b c (r₁+r₂) α (β₁+β₂) (γ₁+γ₂) := by
  obtain ⟨p,left,right⟩ := common_children one two
  exact ⟨parentFactors p,detect_parent p left right⟩

end CriticalAugmented.Masked

namespace CriticalAugmented.Masked

theorem swap_first_second {s : Mask} {a b c r α β γ : ℕ} (h : Aug s a b c r α β γ) :
    Aug (fun i j k => s j i k) b a c r β α γ := by
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin b) (Fin a) (Fin c) (Fin r) (Fin β) (Fin α) (Fin γ) ℂ :=
    ⟨F.y,F.x,F.z,F.bx,F.bz,F.ay,F.az,F.cy,F.cx⟩
  refine ⟨G, ?_⟩
  intro H ha hb hc hα hβ hγ mask
  have eq : (fun i j k => H j i k) = 0 := by
    refine detect _ hb ha ?_ hβ hα ?_ (fun i j k => mask j i k)
    · intro t k
      rw [Finset.sum_comm]
      simpa only [G,mul_comm,mul_left_comm] using hc t k
    · intro t k
      rw [Finset.sum_comm]
      simpa only [G,mul_comm,mul_left_comm] using hγ t k
  exact funext fun i => funext fun j => funext fun k => congrFun (congrFun (congrFun eq j) i) k

theorem swap_last_two {s : Mask} {a b c r α β γ : ℕ} (h : Aug s a b c r α β γ) :
    Aug (fun i j k => s i k j) a c b r α γ β := by
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin a) (Fin c) (Fin b) (Fin r) (Fin α) (Fin γ) (Fin β) ℂ :=
    ⟨F.x,F.z,F.y,F.az,F.ay,F.cx,F.cy,F.bx,F.bz⟩
  refine ⟨G, ?_⟩
  intro H ha hb hc hα hβ hγ mask
  have eq : (fun i j k => H i k j) = 0 := by
    refine detect _ ?_ hc hb ?_ hγ hβ (fun i j k => mask i k j)
    · intro t i
      rw [Finset.sum_comm]
      simpa only [G,mul_comm,mul_left_comm] using ha t i
    · intro t i
      rw [Finset.sum_comm]
      simpa only [G,mul_comm,mul_left_comm] using hα t i
  exact funext fun i => funext fun j => funext fun k => congrFun (congrFun (congrFun eq i) k) j

theorem split_second {s : Mask} {a b₁ b₂ c r₁ r₂ α₁ α₂ β γ₁ γ₂ : ℕ}
    (one : Aug s a b₁ c r₁ α₁ (β+r₂) γ₁)
    (two : Aug (fun i j k => s i (b₁+j) k) a b₂ c r₂ α₂ (β+r₁) γ₂) :
    Aug s a (b₁+b₂) c (r₁+r₂) (α₁+α₂) β (γ₁+γ₂) :=
  swap_first_second (split_first (swap_first_second one) (swap_first_second two))

theorem split_third {s : Mask} {a b c₁ c₂ r₁ r₂ α₁ α₂ β₁ β₂ γ : ℕ}
    (one : Aug s a b c₁ r₁ α₁ β₁ (γ+r₂))
    (two : Aug (fun i j k => s i j (c₁+k)) a b c₂ r₂ α₂ β₂ (γ+r₁)) :
    Aug s a b (c₁+c₂) (r₁+r₂) (α₁+α₂) (β₁+β₂) γ :=
  swap_last_two (split_second (swap_last_two one) (swap_last_two two))

end CriticalAugmented.Masked

namespace CriticalAugmented.Masked

/-- The row and column directions use the last basis vectors. Among the
remaining cells, only those outside the prescribed mask need first-axis fibers. -/
theorem matrix_leaf {s : Mask} {b c r α β γ : ℕ}
    (room : Fintype.card {p : Fin (b-r-γ) × Fin (c-r-β) // s 0 p.1.val p.2.val = false} ≤ α) :
    Aug s 1 b c r α β γ := by
  classical
  let rows := b-r-γ
  let cols := c-r-β
  let U := {p : Fin rows × Fin cols // s 0 p.1.val p.2.val = false}
  let index (u : U) : Fin α := Fin.castLE room (Fintype.equivFin U u)
  have inject : Function.Injective index := by
    intro u v h
    exact (Fintype.equivFin U).injective (Fin.ext (congrArg (Fin.val (n := α)) h))
  let cellAt := Function.extend index (fun u : U => (u.val.1.val,u.val.2.val)) (fun _ => (0,0))
  let coord {n : ℕ} (s : ℕ) (i : Fin n) : ℂ := if i.val=s then 1 else 0
  let F : Factors (Fin 1) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ :=
    { x := fun _ _ => 1
      y := fun t => coord (rows+t.val)
      z := fun t => coord (cols+t.val)
      ay := fun t => coord (cellAt t).1
      az := fun t => coord (cellAt t).2
      bx := fun _ _ => 1
      bz := fun t => coord (cols+r+t.val)
      cx := fun _ _ => 1
      cy := fun t => coord (rows+r+t.val) }
  refine ⟨F,?_⟩
  intro H _ ordinaryCol ordinaryRow remaining extraCol extraRow prescribed
  have pick {n : ℕ} (j : Fin n) (v : Fin n→ℂ) : (∑ i,coord j.val i*v i)=v j := by
    simp [coord,Fin.val_inj,ite_mul,Finset.sum_ite_eq']
  have row (j : Fin b) (k : Fin c) : (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord j.val x*H i x k)=H 0 j k := by
    simp only [one_mul,Fin.sum_univ_one,pick]
  have col (j : Fin b) (k : Fin c) : (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord k.val x*H i j x)=H 0 j k := by
    simp only [one_mul,Fin.sum_univ_one,pick]
  have cell (j : Fin b) (k : Fin c) :
      (∑ x : Fin b,∑ y : Fin c,coord j.val x*coord k.val y*H 0 x y)=H 0 j k := by
    calc
      _ = ∑ x : Fin b,coord j.val x*(∑ y : Fin c,coord k.val y*H 0 x y) := by
        simp only [Finset.mul_sum,mul_assoc]
      _ = _ := by simp only [pick]
  funext i j k
  have ei : i=0 := Subsingleton.elim _ _
  subst i
  change H 0 j k=0

  by_cases jr : rows ≤ j.val
  · by_cases jt : j.val < rows+r
    · let t : Fin r := ⟨j.val-rows, by omega⟩
      have index' : rows+t.val = j.val := by dsimp [t]; omega
      have h := ordinaryRow t k
      change (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord (rows+t.val) x*H i x k)=0 at h
      rwa [index',row] at h
    · let t : Fin γ := ⟨j.val-(rows+r), by dsimp [rows] at *; omega⟩
      have index' : rows+r+t.val=j.val := by dsimp [t]; omega
      have h := extraRow t k
      change (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord (rows+r+t.val) x*H i x k)=0 at h
      rwa [index',row] at h
  by_cases kr : cols ≤ k.val
  · by_cases kt : k.val < cols+r
    · let t : Fin r := ⟨k.val-cols, by omega⟩
      have index' : cols+t.val = k.val := by dsimp [t]; omega
      have h := ordinaryCol t j
      change (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord (cols+t.val) x*H i j x)=0 at h
      rwa [index',col] at h
    · let t : Fin β := ⟨k.val-(cols+r), by dsimp [cols] at *; omega⟩
      have index' : cols+r+t.val=k.val := by dsimp [t]; omega
      have h := extraCol t j
      change (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord (cols+r+t.val) x*H i j x)=0 at h
      rwa [index',col] at h
  cases hmask : s 0 j.val k.val with
  | true => exact prescribed 0 j k hmask
  | false =>
    let u : U := ⟨(⟨j.val,by omega⟩,⟨k.val,by omega⟩),hmask⟩
    have here : cellAt (index u)=(j.val,k.val) := inject.extend_apply _ _ _
    have h := remaining (index u) 0
    change (∑ x : Fin b,∑ y : Fin c,coord (cellAt (index u)).1 x *
      coord (cellAt (index u)).2 y*H 0 x y)=0 at h
    rw [here] at h
    exact (cell j k).symm.trans h

end CriticalAugmented.Masked

namespace CriticalAugmented.Masked

/-- Left block at a fixed first-axis position. The diagonal fibers run
through the whole block. At position zero the first two rows and columns vanish. -/
def firstMask (i j k : ℕ) : Bool :=
  (j < 2 && j == k) || (i == 0 && (j < 2 || k < 2))

/-- On the right, the diagonal fibers and two additional cross entries vanish. -/
def secondMask (i j k : ℕ) : Bool :=
  (j < 2 && j == k) || (i == 0 && (j < 2 && k < 2))

private def unitVec {n : ℕ} (u i : Fin n) : ℂ := if i = u then 1 else 0

private theorem pick {m n : ℕ} (u : Fin m) (v : Fin n) (H : Fin m → Fin n → ℂ) :
    (∑ i, ∑ j, unitVec u i * unitVec v j * H i j) = H u v := by
  simp [unitVec,ite_mul,Finset.sum_ite_eq']

private theorem pick_add {m n : ℕ} (u v : Fin m) (w : Fin n) (H : Fin m → Fin n → ℂ) :
    (∑ i, ∑ j, (unitVec u + unitVec v) i * unitVec w j * H i j) = H u w + H v w := by
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,pick]

/-- Use two additional points (u, y₀, z₀) and (u+v, y₁, z₁), with u
and v in different summands. Their cross equations give two entries
on the right before the left normal has been determined. -/
theorem coupled {a₁ a₂ b c r₁ r₂ : ℕ} (size : 0 < a₁ ∧ 0 < a₂ ∧ 2 ≤ b ∧ 2 ≤ c)
    (one : Aug firstMask a₁ b c r₁ r₂ 0 0)
    (two : Aug secondMask a₂ b c r₂ r₁ 0 0) :
    CriticalAugmented.Aug (a₁+a₂) b c (r₁+r₂+2) 0 0 0 := by
  obtain ⟨ha₁,ha₂,hb,hc⟩ := size
  obtain ⟨p,left,right⟩ := common_children (s := firstMask) (t := secondMask)
    (a₁ := a₁) (a₂ := a₂) (b := b) (c := c) (r₁ := r₁) (r₂ := r₂)
    (α := 0) (β₁ := 0) (β₂ := 0) (γ₁ := 0) (γ₂ := 0)
    (by simpa using one) (by simpa using two)
  let G := parentFactors p
  let u : Fin (a₁+a₂) := Fin.castAdd a₂ ⟨0,ha₁⟩
  let v : Fin (a₁+a₂) := Fin.natAdd a₁ ⟨0,ha₂⟩
  let y₀ : Fin b := ⟨0,by omega⟩
  let y₁ : Fin b := ⟨1,by omega⟩
  let z₀ : Fin c := ⟨0,by omega⟩
  let z₁ : Fin c := ⟨1,by omega⟩
  let F : Factors (Fin (a₁+a₂)) (Fin b) (Fin c) (Fin (r₁+r₂+2)) (Fin 0) (Fin 0) (Fin 0) ℂ :=
    ⟨Fin.append G.x ![unitVec u, unitVec u + unitVec v],
     Fin.append G.y ![unitVec y₀, unitVec y₁],
     Fin.append G.z ![unitVec z₀, unitVec z₁], G.ay,G.az,G.bx,G.bz,G.cx,G.cy⟩
  refine ⟨F,?_⟩
  intro H a b' c' _ _ _
  have ha (t : Fin (r₁+r₂)) (i : Fin (a₁+a₂)) :
      ∑ j, ∑ k, G.y t j * G.z t k * H i j k = 0 := by
    simpa [F] using a (Fin.castAdd 2 t) i
  have hy (t : Fin (r₁+r₂)) (j : Fin b) :
      ∑ i, ∑ k, G.x t i * G.z t k * H i j k = 0 := by
    simpa [F] using b' (Fin.castAdd 2 t) j
  have hz (t : Fin (r₁+r₂)) (k : Fin c) :
      ∑ i, ∑ j, G.x t i * G.y t j * H i j k = 0 := by
    simpa [F] using c' (Fin.castAdd 2 t) k
  have d₀ (i) : H i y₀ z₀ = 0 := by
    rw [← pick y₀ z₀ (H i)]
    simpa [F] using a (Fin.natAdd (r₁+r₂) 0) i
  have d₁ (i) : H i y₁ z₁ = 0 := by
    rw [← pick y₁ z₁ (H i)]
    simpa [F] using a (Fin.natAdd (r₁+r₂) 1) i
  have col₀ (j) : H u j z₀ = 0 := by
    exact (pick u z₀ (fun i k => H i j k)).symm.trans (by
      simpa [F] using b' (Fin.natAdd (r₁+r₂) 0) j)
  have row₀ (k) : H u y₀ k = 0 := by
    exact (pick u y₀ (fun i j => H i j k)).symm.trans (by
      simpa [F] using c' (Fin.natAdd (r₁+r₂) 0) k)
  have col₁ (j) : H u j z₁ + H v j z₁ = 0 := by
    exact (pick_add u v z₁ (fun i k => H i j k)).symm.trans (by
      simpa [F] using b' (Fin.natAdd (r₁+r₂) 1) j)
  have row₁ (k) : H u y₁ k + H v y₁ k = 0 := by
    exact (pick_add u v y₁ (fun i j => H i j k)).symm.trans (by
      simpa [F] using c' (Fin.natAdd (r₁+r₂) 1) k)
  have e₀₁ : H v y₀ z₁ = 0 := by simpa only [row₀,zero_add] using col₁ y₀
  have e₁₀ : H v y₁ z₀ = 0 := by simpa only [col₀,zero_add] using row₁ z₀
  have diag (i : Fin (a₁+a₂)) (j : Fin b) (k : Fin c) (h : j.val < 2 ∧ j.val = k.val) :
      H i j k = 0 := by
    rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0|h1
    · have ej : j = y₀ := Fin.ext h0
      have ek : k = z₀ := Fin.ext (h.2.symm.trans h0)
      rw [ej,ek,d₀]
    · have ej : j = y₁ := Fin.ext h1
      have ek : k = z₁ := Fin.ext (h.2.symm.trans h1)
      rw [ej,ek,d₁]
  have hr : (fun i : Fin a₂ => H (Fin.natAdd a₁ i))=0 := by
    apply right
    · intro t i
      simpa [G,parentFactors,Factors.map,rightNames] using ha (Fin.natAdd r₁ t) (Fin.natAdd a₁ i)
    · intro t j
      simpa [G,parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hy (Fin.natAdd r₁ t) j
    · intro t k
      simpa [G,parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hz (Fin.natAdd r₁ t) k
    · intro t i
      refine Fin.addCases (fun q => Fin.elim0 q) (fun q => ?_) t
      simpa only [G,parentFactors,Factors.map,rightNames,Fin.append_left,Fin.append_right] using ha (Fin.castAdd r₂ q) (Fin.natAdd a₁ i)
    · exact fun t => t.elim0
    · exact fun t => t.elim0
    · intro i j k h
      simp [secondMask] at h
      rcases h with h|⟨hi,hj,hk⟩
      · exact diag _ _ _ ⟨by omega,h.2⟩
      have ei : i = ⟨0,ha₂⟩ := Fin.ext hi
      subst i
      have ys : j=y₀ ∨ j=y₁ := by simp [Fin.ext_iff,y₀,y₁]; omega
      have zs : k=z₀ ∨ k=z₁ := by simp [Fin.ext_iff,z₀,z₁]; omega
      rcases ys with rfl|rfl <;> rcases zs with rfl|rfl
      · exact d₀ _
      · exact e₀₁
      · exact e₁₀
      · exact d₁ _
  have hv (j k) : H v j k=0 := congrFun (congrFun (congrFun hr ⟨0,ha₂⟩) j) k
  have hl : (fun i : Fin a₁ => H (Fin.castAdd a₂ i))=0 := by
    apply left
    · intro t i
      simpa [G,parentFactors,Factors.map,leftNames] using ha (Fin.castAdd r₂ t) (Fin.castAdd a₂ i)
    · intro t j
      simpa [G,parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hy (Fin.castAdd r₂ t) j
    · intro t k
      simpa [G,parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hz (Fin.castAdd r₂ t) k
    · intro t i
      refine Fin.addCases (fun q => Fin.elim0 q) (fun q => ?_) t
      simpa only [G,parentFactors,Factors.map,leftNames,Fin.append_left,Fin.append_right] using ha (Fin.natAdd r₁ q) (Fin.castAdd a₂ i)
    · exact fun t => t.elim0
    · exact fun t => t.elim0
    · intro i j k h
      simp [firstMask] at h
      rcases h with h|⟨hi,hjk⟩
      · exact diag _ _ _ ⟨by omega,h.2⟩
      have ei : i = ⟨0,ha₁⟩ := Fin.ext hi
      subst i
      rcases hjk with hj|hk
      · have ys : j=y₀ ∨ j=y₁ := by simp [Fin.ext_iff,y₀,y₁]; omega
        rcases ys with rfl|rfl
        · exact row₀ k
        · simpa only [hv,add_zero] using row₁ k
      · have zs : k=z₀ ∨ k=z₁ := by simp [Fin.ext_iff,z₀,z₁]; omega
        rcases zs with rfl|rfl
        · exact col₀ j
        · simpa only [hv,add_zero] using col₁ j
  funext i
  exact Fin.addCases (congrFun hl) (congrFun hr) i

end CriticalAugmented.Masked

namespace Anchor17.Trees
open CriticalAugmented

/-- Split the first, second, or third dimension. The explicit argument
k counts extra partials in the split direction. The other two explicit
arguments count ordinary samples in the two children. -/
private theorem X {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Aug (a+d) b c (r+s) k (m+u) (n+v) := split_first f g

private theorem Y {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Aug a (b+d) c (r+s) (m+u) k (n+v) := split_second f g

private theorem Z {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := split_third f g

/-- Adjacent transpositions. -/
private theorem U {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Aug b a c r y x z :=
  swap_first_second p

private theorem V {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Aug a c b r x z y :=
  swap_last_two p


/-- A rectangular restriction of one of the two prescribed masks.
The final four indices are side, then the three initial offsets. -/
private def region (e x y z : ℕ) : Masked.Mask := fun i j k =>
  (if e = 1 then Masked.firstMask else Masked.secondMask) (x+i) (y+j) (z+k)

private def M (a b c r l m n e x y z : ℕ) : Prop := Masked.Aug (region e x y z) a b c r l m n

private theorem N {a b c r l m n : ℕ} (e x y z : ℕ) (h : Aug a b c r l m n) :
    M a b c r l m n e x y z := Masked.ordinary h

private theorem I {a d b c m n u v e x y z : ℕ} (s : ℕ) {k r : ℕ}
    (f : M a b c r (k+s) m n e x y z) (g : M d b c s (k+r) u v e (x+a) y z) :
    M (a+d) b c (r+s) k (m+u) (n+v) e x y z := by
  refine Masked.split_first (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem J {a d b c m n u v e x y z : ℕ} (s : ℕ) {k r : ℕ}
    (f : M a b c r m (k+s) n e x y z) (g : M a d c s u (k+r) v e x (y+b) z) :
    M a (b+d) c (r+s) (m+u) k (n+v) e x y z := by
  refine Masked.split_second (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem K {a d b c m n u v e x y z : ℕ} (s : ℕ) {k r : ℕ}
    (f : M a b c r m n (k+s) e x y z) (g : M a b d s u v (k+r) e x y (z+c)) :
    M a b (c+d) (r+s) (m+u) (n+v) k e x y z := by
  refine Masked.split_third (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem P {b c r l m n e x y z : ℕ}
    (h : Fintype.card {p : Fin (b-r-n) × Fin (c-r-m) // region e x y z 0 p.1.val p.2.val = false} ≤ l) :
    M 1 b c r l m n e x y z := Masked.matrix_leaf h

private theorem Q {a c r l m n e x y z : ℕ}
    (h : Fintype.card {p : Fin (a-r-n) × Fin (c-r-l) // region e x y z p.1.val 0 p.2.val = false} ≤ m) :
    M a 1 c r l m n e x y z :=
  Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j i k) h)

private theorem R {a b r l m n e x y z : ℕ}
    (h : Fintype.card {p : Fin (a-r-m) × Fin (b-r-l) // region e x y z p.1.val p.2.val 0 = false} ≤ n) :
    M a b 1 r l m n e x y z :=
  Masked.swap_last_two (Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j k i) h))

private theorem combine {a d b c r s : ℕ} (h : 0 < a ∧ 0 < d ∧ 2 ≤ b ∧ 2 ≤ c)
    (f : M a b c r s 0 0 1 0 0 0) (g : M d b c s r 0 0 0 0 0 0) :
    Aug (a+d) b c (r+s+2) 0 0 0 := by
  delta M region at f g
  apply Masked.coupled h
  · simpa using f
  · simpa using g

private theorem A {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug d a b s (k+r) u v) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V (U f)) (V (U g))

private theorem B {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a d b s u (k+r) v) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V (U f)) (V g)

private theorem C {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a d b s u (k+r) v) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V f) (V g)

private theorem D {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug d a c s (k+r) u v) :
    Aug a (b+d) c (r+s) (m+u) k (n+v) := Y k r s (U f) (U g)

private theorem E {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V (U f)) g

private theorem F {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s f g

private theorem G {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Aug (a+d) b c (r+s) k (m+u) (n+v) := X k r s f g

private theorem H {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Aug a (b+d) c (r+s) (m+u) k (n+v) := Y k r s f g

private theorem L {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a b d s u v (k+r)) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V f) g

private theorem O {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug a d c s u (k+r) v) :
    Aug a (b+d) c (r+s) (m+u) k (n+v) := Y k r s (U f) g

/- Reused subtrees share a name. Each local proof is ordered by dependency. -/
lemma paP:Aug 1 2 2 0 2 0 1:=matrix_leaf (by decide)
abbrev pk:=Z 2 0 0 (U (V (U paP))) (V (U paP))
lemma pe:Aug 1 2 2 0 0 0 2:=matrix_leaf (by decide)
abbrev pa:=X 0 0 0 pe (V pe)
abbrev po:=F 0 pk pa
abbrev pH:=D 0 po po
abbrev pp:=F 0 pk pk
abbrev pm:=C 0 pk pk
abbrev pek:=Y 2 0 0 pp (U pm)
abbrev paf:=D 0 pek pH
abbrev pel:=B 0 pH paf
abbrev pI:=A 0 pe pa
abbrev pg:=E 0 paP pk
abbrev paQ:=B 0 pI pg
abbrev pem:=B 0 pm paQ
abbrev pq:=H 0 po po
lemma pli:Aug 1 2 2 1 1 0 0:=matrix_leaf (by decide)
abbrev pag:=D 0 pli paP
abbrev paR:=Z 1 0 1 (V (U paP)) (U pag)
abbrev pbs:=Z 1 1 0 (V paR) (V (U pI))
lemma pw:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev pn:=C 0 pw pw
abbrev pgV:=A 0 pbs pn
abbrev pen:=Z 1 0 1 (V (U pq)) (U (V (U pgV)))
abbrev plj:=B 1 pem pen
abbrev paw:=L 0 pw pn
lemma pus:Aug 1 2 3 0 0 3 0:=matrix_leaf (by decide)
abbrev pc:=E 0 paP pa
abbrev pJ:=D 0 pus pc
abbrev pK:=A 0 pJ pJ
lemma peo:Aug 1 2 3 0 2 2 0:=matrix_leaf (by decide)
abbrev pah:=O 0 peo pg
abbrev pgW:=A 0 pah pah
abbrev pgX:=C 0 pK pgW
abbrev plk:=B 0 paw pgX
abbrev pQ:=A 0 pg pg
lemma put:Aug 1 3 4 0 6 2 0:=matrix_leaf (by decide)
abbrev paS:=D 1 put pbs
abbrev pll:=A 1 pQ paS
abbrev pR:=C 0 pg pg
lemma pgY:Aug 1 2 3 0 3 0 1:=matrix_leaf (by decide)
abbrev pt:=B 0 pgY pw
abbrev paT:=A 0 pt pt
abbrev pbV:=A 0 pR paT
abbrev paU:=L 0 pg pah
abbrev pep:=O 1 peo paR
lemma peq:Aug 1 3 3 0 3 0 2:=matrix_leaf (by decide)
abbrev pax:=D 0 peq pah
abbrev pgZ:=E 0 pep pax
abbrev pg0:=D 1 paU pgZ
lemma puu:Aug 1 2 2 0 4 0 0:=matrix_leaf (by decide)
abbrev pb:=G 0 pe pe
abbrev pd:=E 0 puu pb
abbrev pbW:=B 0 pc pd
abbrev pcP:=A 0 pah pt
abbrev paV:=A 0 pbW pcP
abbrev per:=L 0 pc pt
abbrev pbX:=B 0 pt pax
abbrev pay:=D 0 per pbX
abbrev pcQ:=B 0 pg pt
lemma pg1:Aug 1 3 3 0 6 0 1:=matrix_leaf (by decide)
abbrev paz:=X 6 0 0 (V pg1) pg1
abbrev pcR:=E 0 pg paz
abbrev paW:=E 1 paP pag
abbrev pes:=O 1 pgY paW
abbrev pS:=A 0 pg1 paz
abbrev plm:=A 0 pes pS
abbrev pu:=O 0 pgY pc
lemma puv:Aug 1 3 3 0 0 0 3:=matrix_leaf (by decide)
abbrev pr:=G 0 puv pu
abbrev p7:=A 0 pu pr
lemma pln:Aug 1 2 3 0 0 0 2:=matrix_leaf (by decide)
abbrev ps:=D 0 pln pc
abbrev plo:=B 0 pc ps
lemma pg2:Aug 1 2 3 1 2 0 0:=matrix_leaf (by decide)
abbrev paX:=B 0 pg2 pw
abbrev pcS:=E 0 paX pax
abbrev plp:=Z 5 1 0 (V pcS) (V (U p7))
abbrev plq:=let i:=C 0 plo plo;D 1 i plp
abbrev pcT:=L 0 pw pt
lemma plr:Aug 1 5 5 0 10 0 3:=matrix_leaf (by decide)
abbrev pet:=F 0 pk pg
abbrev pbY:=E 0 pI pah
abbrev pbZ:=O 0 pet pbY
abbrev paY:=G 0 plr pbZ
abbrev pls:=A 0 paY paY
abbrev peu:=A 0 pa pa
abbrev pcU:=C 0 peu pQ
abbrev pg3:=Z 1 0 0 (U (V pk)) (V pk)
abbrev pb0:=E 0 pe pw
abbrev pf:=Z 3 0 0 (V pg3) (V (U pb0))
lemma puw:Aug 1 4 4 0 8 0 2:=matrix_leaf (by decide)
abbrev pT:=G 0 puw pf
abbrev pL:=A 0 pf pT
abbrev pg4:=B 0 pcU pL
abbrev pcV:=L 1 pc pes
abbrev pB:=D 0 peq pt
abbrev paA:=B 0 ps pB
abbrev pev:=D 0 pcV paA
abbrev pew:=L 0 pc pu
abbrev pg5:=B 0 ps pr
abbrev paZ:=D 0 pew pg5
abbrev plt:=A 0 paZ paZ
abbrev pcW:=A 0 pes pB
abbrev pex:=Z 0 0 0 (V pb) (V (U pa))
lemma pux:Aug 1 2 4 0 2 3 0:=matrix_leaf (by decide)
abbrev pai:=D 0 pux pm
abbrev pcX:=B 0 pex pai
abbrev pU:=F 0 pb pb
abbrev pi:=F 0 pa pa
abbrev paB:=Y 0 0 0 pU (U pi)
abbrev pg6:=A 0 pai pai
abbrev pey:=A 0 paB pg6
abbrev plu:=B 0 pcX pey
abbrev pcY:=F 0 pa pg
abbrev pb1:=C 0 pi pR
abbrev plv:=C 0 pcY pb1
abbrev paj:=A 0 pc pc
abbrev pb2:=A 0 pu pu
abbrev pak:=B 0 paj pb2
abbrev pez:=A 0 pll pak
abbrev plw:=D 1 plv pez
lemma puy:Aug 1 2 4 0 0 0 2:=matrix_leaf (by decide)
abbrev pbt:=O 0 puy pn
abbrev pbu:=Z 1 1 0 (U pag) pa
abbrev pg7:=D 0 pbu pm
abbrev plx:=C 0 pax pB
abbrev pb3:=F 0 pB pB
abbrev ply:=let i:=C 0 pS pS;D 0 pb3 i
abbrev pg8:=A 0 paW pg
abbrev p8:=D 0 pi pi
abbrev py:=A 0 p8 pT
abbrev pb4:=let i:=C 1 peu pg8;B 0 i py
lemma plz:Aug 1 5 5 0 15 0 2:=matrix_leaf (by decide)
abbrev peA:=L 0 pb pw
abbrev pcZ:=B 0 peA pcR
abbrev pbv:=G 0 plz pcZ
abbrev plA:=B 0 pem py
abbrev peB:=A 0 pbs paj
abbrev peC:=A 1 pbt peB
abbrev plB:=L 1 pw paX
abbrev pg9:=O 1 pcY plB
abbrev peD:=D 0 pbZ paY
abbrev pc0:=E 0 pg9 peD
lemma puz:Aug 1 3 4 1 6 0 0:=matrix_leaf (by decide)
abbrev pha:=D 0 puz pai
abbrev pbw:=B 0 pn paT
abbrev pa0:=D 0 pb1 pbw
abbrev phb:=A 0 paY pa0
abbrev pb5:=A 0 pT pT
abbrev paC:=let i:=F 0 pJ pah;D 0 paw i
abbrev pC:=A 0 pt ps
abbrev pal:=C 0 pC pC
abbrev plC:=D 0 paC pal
abbrev pc1:=F 0 pg pc
abbrev pv:=C 0 pc pc
abbrev peE:=C 0 pv pR
abbrev phc:=H 0 pc1 peE
abbrev plD:=O 1 pg2 paW
abbrev paD:=C 0 paR pg
abbrev phd:=C 1 pi paD
abbrev pV:=C 0 pw pc
abbrev pW:=A 0 paz pJ
abbrev peF:=B 0 pV pW
abbrev plE:=C 0 pU pn
abbrev phe:=A 0 paz paz
abbrev paE:=B 0 pR phe
abbrev peG:=A 0 plE paE
abbrev peH:=A 0 pbv peG
abbrev pX:=C 0 pI pI
abbrev plF:=A 1 pX paS
abbrev plG:=B 0 paj paT
abbrev phf:=let i:=X 3 0 0 peq (V pt);E 0 pah i
abbrev pa1:=F 0 pS pr
abbrev pa2:=C 0 paW pc
abbrev peI:=C 1 pi pa2
abbrev peJ:=A 0 pI pI
abbrev plH:=F 0 pJ peJ
abbrev plI:=let i:=L 0 pbW paB;H 0 plH i
lemma puA:Aug 1 7 7 0 21 0 4:=matrix_leaf (by decide)
abbrev plJ:=F 0 pt pn
abbrev plK:=L 0 paj pH
abbrev phg:=H 0 plJ plK
abbrev pc2:=G 0 puA phg
abbrev plL:=G 0 plI pc2
lemma puB:Aug 1 3 6 0 3 5 0:=matrix_leaf (by decide)
lemma puC:Aug 1 3 3 1 4 0 0:=matrix_leaf (by decide)
abbrev plM:=E 0 puC pB
abbrev peK:=A 1 pR plM
abbrev peL:=B 0 pQ pgW
lemma puD:Aug 1 4 5 0 12 2 0:=matrix_leaf (by decide)
abbrev plN:=B 1 pex pbs
abbrev peM:=G 1 puD plN
abbrev pam:=D 0 pv pv
abbrev pb6:=A 0 pT pam
abbrev pan:=B 0 paw paC
abbrev phh:=let i:=L 0 pb pI;O 0 i pbY
abbrev pc3:=G 0 plz phh
abbrev peN:=G 0 phh pcZ
abbrev paF:=A 0 pV pcP
abbrev plO:=let i:=L 0 pg3 pf;O 0 i pb6
abbrev phi:=C 0 po pq
abbrev paG:=D 0 pR pR
abbrev phj:=A 0 paG pT
abbrev peO:=H 0 pb3 pb3
abbrev plP:=B 0 pah pax
abbrev plQ:=D 0 paU plP
abbrev phk:=A 0 pbv paZ
abbrev pb7:=O 0 pcY pcT
abbrev paH:=G 0 plr pb7
abbrev pa3:=E 0 pJ pr
abbrev paI:=D 0 pew pa3
abbrev pb8:=A 0 paH paI
abbrev pc4:=B 0 pc pJ
abbrev pao:=B 0 pi pn
abbrev pY:=A 1 pq pgV
abbrev pc5:=B 1 pao pY
abbrev plR:=let i:=C 0 pc4 paU;D 1 i pc5
abbrev pbx:=B 0 pt pB
abbrev phl:=C 0 pbx pbx
abbrev peP:=E 0 paz pS
abbrev pc6:=B 0 pcT pbw
abbrev peQ:=D 0 pb7 paY
abbrev peR:=L 1 pw pes
abbrev plS:=O 1 peA peR
abbrev plT:=F 1 pa paR
abbrev pb9:=H 0 pet per
abbrev pZ:=E 0 pJ pS
abbrev phm:=O 0 paU pZ
abbrev plU:=C 0 pQ pQ
lemma puE:Aug 1 2 4 0 0 4 0:=matrix_leaf (by decide)
abbrev pap:=O 0 puE pn
abbrev pc7:=A 0 pm pex
abbrev p9:=A 0 pc7 pap
abbrev pby:=E 0 pap p9
abbrev plV:=A 0 pc3 peG
abbrev phn:=E 1 pI pep
abbrev plW:=O 1 plT phn
abbrev pc8:=L 0 pI ps
abbrev peS:=O 0 pc8 phf
abbrev pho:=let i:=L 0 pg pR;G 0 puB i
abbrev plX:=let i:=Z 6 0 0 (U pS) pS;O 0 pho i
abbrev pca:=C 0 pB pB
abbrev pc9:=let i:=F 0 pS pS;D 0 i pca
abbrev plY:=D 0 plX pc9
abbrev plZ:=let i:=B 1 pg paX;C 0 i pao
abbrev pl0:=let i:=B 0 p7 paF;D 0 plZ i
abbrev pM:=A 1 pH peB
abbrev pa4:=A 0 pW pC
abbrev php:=let i:=C 0 pX pn;D 0 i pa4
abbrev pa5:=D 0 peE paC
abbrev peT:=B 1 paj paS
abbrev pl1:=A 0 peT peL
abbrev pl2:=C 0 pd ps
abbrev pl3:=D 1 pl2 pcS
abbrev pda:=C 0 paA paA
abbrev pbz:=C 0 pB pr
abbrev phq:=D 0 pa1 pbz
abbrev phr:=A 0 paY paH
abbrev pl4:=E 1 pa5 plR
lemma puF:Aug 1 4 4 0 0 0 4:=matrix_leaf (by decide)
abbrev pa6:=D 0 pn pn
abbrev paJ:=G 0 puF pa6
abbrev phs:=C 0 p7 p7
abbrev pl5:=F 0 pb pd
abbrev pl6:=H 0 pl5 pc8
abbrev pht:=G 0 pb9 pl6
abbrev pl7:=C 0 pbz pho
abbrev pl8:=A 0 paI paI
abbrev pl9:=A 0 pay paY
abbrev phu:=F 0 pr pr
abbrev pma:=H 0 phu pb3
abbrev pbA:=H 0 pp pp
abbrev pdb:=D 0 pV pV
abbrev pa7:=A 0 pbA pdb
abbrev phv:=H 0 pcY paU
abbrev pcb:=G 0 phv peS
lemma phw:Aug 1 5 5 0 20 0 1:=matrix_leaf (by decide)
abbrev phx:=let i:=X 20 0 0 (V phw) phw;G 0 phw i
abbrev phy:=B 0 pm pai
abbrev pmb:=A 0 pbV pak
abbrev phz:=D 0 plB pbY
abbrev pmc:=let i:=B 1 pbY phz;let j:=C 0 phf pa3;D 0 i j
abbrev pmd:=let i:=C 0 pgZ pa3;D 0 i phl
abbrev peU:=F 0 pa pc
abbrev pdc:=E 0 pI pJ
abbrev pcc:=O 0 peU pdc
abbrev paa:=G 0 pcZ pcc
abbrev peV:=A 0 paZ paa
abbrev peW:=A 0 paB pdb
abbrev pl:=G 0 pq pq
abbrev phA:=E 0 paG pl
abbrev paK:=A 0 ps ps
abbrev pa8:=A 0 pv paK
abbrev pme:=B 0 pa8 peW
abbrev peX:=F 0 pag pa
abbrev pcd:=H 0 peX pi
abbrev pmf:=L 1 pv pcd
abbrev paq:=B 0 pe pb
abbrev phB:=A 0 paq pc
abbrev phC:=C 0 pb pb
abbrev phD:=D 0 phC pi
abbrev pa9:=G 0 pbZ pb7
abbrev phE:=A 0 paY pa9
abbrev peY:=C 0 pb2 pb2
abbrev ph:=A 0 pf p8
abbrev pbB:=let i:=D 0 peX po;B 0 i ph
lemma puG:Aug 1 6 6 0 18 0 3:=matrix_leaf (by decide)
abbrev pmg:=E 0 pb0 pf
abbrev phF:=O 0 pc1 pmg
abbrev peZ:=G 0 puG phF
abbrev pmh:=H 0 paw paw
abbrev par:=G 0 phF pmh
abbrev pmi:=A 0 peZ par
abbrev phG:=let i:=B 1 peY pbB;A 0 i pmi
abbrev pe0:=B 0 pg7 ph
abbrev pmj:=O 1 pet phn
abbrev pe1:=E 0 pmj peD
lemma puH:Aug 1 5 6 1 20 0 0:=matrix_leaf (by decide)
abbrev pdd:=B 0 phC pn
abbrev phH:=B 0 peA pdd
abbrev phI:=G 0 puH phH
abbrev pde:=H 0 pU pU
abbrev pba:=A 0 pde pa6
abbrev phJ:=A 0 plE pba
abbrev pmk:=A 0 phI phJ
abbrev pdf:=O 0 per peP
lemma puI:Aug 1 4 5 0 4 4 0:=matrix_leaf (by decide)
lemma phK:Aug 1 4 4 0 12 0 1:=matrix_leaf (by decide)
abbrev pe2:=X 12 0 0 (V phK) phK
abbrev pml:=G 0 phK pe2
abbrev phL:=let i:=A 0 phD pml;O 0 puI i
abbrev pmm:=C 0 pi pv
abbrev pce:=B 0 peJ paK
abbrev pbb:=D 0 pmm pce
abbrev phM:=A 0 paI pbb
abbrev phN:=D 1 phH phI
abbrev pmn:=C 0 pm pR
abbrev pe3:=B 0 pX pgW
abbrev pdg:=D 0 pmn pe3
abbrev p0:=A 0 pv pK
abbrev pe4:=A 0 peK p0
abbrev pF:=O 0 pln pd
abbrev pmo:=let i:=C 0 pd pF;D 0 i pg5
abbrev pmp:=let i:=A 0 phx pmo;A 0 phN i
abbrev pmq:=X 2 0 0 (V pan) pma
abbrev pbC:=A 0 pa2 pC
abbrev pbD:=A 0 pZ paA
lemma puJ:Aug 1 4 4 1 9 0 0:=matrix_leaf (by decide)
abbrev phO:=G 0 puJ pap
abbrev paL:=A 1 pap phO
abbrev pe5:=A 0 pF pr
abbrev pmr:=B 0 pX pK
abbrev pbc:=D 0 pmm pmr
abbrev pms:=A 0 paZ pbc
abbrev pcf:=B 0 pH pl
abbrev pcg:=A 0 pa2 pW
abbrev pmt:=A 0 pcg paF
abbrev pmu:=A 0 p0 peL
abbrev pbE:=B 0 pi peJ
abbrev phP:=A 1 pbE peM
abbrev pmv:=C 0 pc4 pc4
abbrev pdh:=D 0 pbz pbz
abbrev pch:=F 0 paJ paJ
abbrev pas:=H 0 pi pi
abbrev pbd:=D 0 pX pX
abbrev pD:=A 0 pas pbd
abbrev pbe:=C 0 pD pD
abbrev pE:=D 0 pH pbt
abbrev pe6:=B 0 pbt pE
abbrev pe7:=A 0 pcW p7
abbrev p1:=A 0 pcc pbv
abbrev pmw:=H 0 peU pew
abbrev phQ:=O 0 pc8 pa3
abbrev pci:=G 0 pmw phQ
abbrev phR:=O 0 peU pc8
abbrev pG:=D 0 phR paH
abbrev pe8:=C 0 pp paQ
abbrev pmx:=C 0 pbE pe8
abbrev pbF:=C 0 paW pw
abbrev pmy:=C 0 pao pao
abbrev pe9:=let i:=B 1 pm pbF;let j:=C 0 i pbE;G 0 j pmy
abbrev pN:=A 0 pas pa6
abbrev pbf:=C 0 pN pN
abbrev pz:=A 0 pe9 pbf
abbrev pdi:=B 1 pmx pz
abbrev pmz:=C 0 pm pQ
abbrev phS:=let i:=A 0 paD pbW;A 1 pap i
abbrev p2:=C 0 paq paq
abbrev pbG:=D 0 p2 pv
abbrev pbg:=D 0 paB pbA
abbrev pat:=B 0 pbG pbg
abbrev pbH:=B 0 pbV pN
abbrev pmA:=B 0 pat pbH
abbrev pmB:=F 0 pr pK
abbrev pmC:=D 0 pbF pX
abbrev phT:=let i:=L 1 pC pmC;H 1 pmB i
abbrev pfa:=let i:=Z 0 0 0 (U (V (U pr))) (V (U pr));C 0 i pa4
abbrev pmD:=B 0 pa2 pT
abbrev pcj:=A 0 pcd ph
abbrev pmE:=let i:=L 0 pb0 pbt;let j:=O 0 i phj;G 0 phc j
abbrev pbh:=D 0 plN pbE
abbrev pA:=G 0 pb7 phR
abbrev pdj:=A 0 paI pA
abbrev phU:=C 0 pn peJ
abbrev pdk:=A 0 pC pC
abbrev pfb:=D 0 phU pdk
abbrev pmF:=B 0 pag pk
abbrev pmG:=A 0 pmF pb0
abbrev pbi:=A 0 pu pF
abbrev pbj:=A 0 pbd pa6
abbrev phV:=B 0 pdk pbj
abbrev pfc:=F 0 p1 p1
abbrev pck:=F 0 pG pG
abbrev phW:=D 0 pfc pck
abbrev pcl:=B 1 pcR pcW
abbrev phX:=B 0 pcl p1
abbrev pdl:=A 0 pA pbb
abbrev pmH:=C 0 phX pdl
abbrev pmI:=A 0 paH paH
abbrev pfd:=C 0 pW pW
abbrev phY:=D 0 peE pfd
abbrev phZ:=D 0 peE pal
abbrev pfe:=B 1 pX plM
abbrev pmJ:=A 0 pfe pbw
abbrev pcm:=B 0 pai pC
abbrev ph0:=D 0 pm pm
abbrev pbI:=A 0 ph0 pf
abbrev pmK:=F 0 pbI pl
abbrev ph1:=B 0 pH pE
abbrev pdm:=C 0 pp pV
abbrev pmL:=A 0 pan pmq
abbrev pff:=A 0 pa8 pa8
abbrev pmM:=C 0 pc4 pe8
abbrev pcn:=E 0 pam ph
abbrev pfg:=C 0 pcn pcn
abbrev pdn:=let i:=B 1 p7 pbC;B 0 i pdj
abbrev pmN:=B 0 pdd pba
abbrev pbJ:=H 0 po pg3
abbrev pdo:=D 0 pX pQ
abbrev p3:=A 0 pbJ pdo
abbrev pdp:=B 0 p0 p3
abbrev pmO:=L 0 pb2 pam
abbrev pmP:=L 0 paT pa6
abbrev pbk:=A 0 paH pa0
abbrev pmQ:=Z 13 1 0 (U (V (U pl3))) pG
abbrev pdq:=E 0 pem pa5
abbrev pO:=B 0 pao pN
abbrev pdr:=A 0 pmt pO
abbrev pmR:=B 1 pdq pdr
abbrev pmS:=C 0 pr pr
abbrev pmT:=C 0 pG pG
abbrev ph2:=A 0 pak pak
abbrev pmU:=let i:=A 1 pcQ plm;E 0 i pG
abbrev pds:=A 0 paa pbc
abbrev px:=C 0 pd pd
abbrev pfh:=D 0 pv px
abbrev pco:=let i:=A 0 pe2 phD;E 0 pfh i
abbrev pbl:=let i:=C 1 p7 pcg;B 0 i peV
abbrev pfi:=let i:=E 0 pa pw;C 0 i pao
abbrev pdt:=D 0 pfi pO
abbrev pau:=D 0 pb7 paH
abbrev pmV:=C 0 pau pG
abbrev pfj:=L 0 pao pfi
abbrev pcp:=let i:=F 0 pcc pbZ;G 0 pfj i
abbrev pmW:=let i:=F 0 pu pv;H 1 i pmf
abbrev ph3:=D 0 pmT pck
abbrev pdu:=C 0 pY pN
abbrev ph4:=A 0 pa5 pa5
abbrev pmX:=C 0 peu paj
abbrev pmY:=L 0 phU phF
abbrev pmZ:=let i:=F 0 pcU pmX;H 0 i pmY
abbrev pm0:=A 0 pbb pbb
abbrev ph5:=let i:=D 0 plp phs;E 1 pO i
abbrev pdv:=C 0 pZ pZ
abbrev pm1:=D 0 pda pdv
abbrev pfk:=A 1 pV pha
abbrev pab:=A 0 pbA pdo
abbrev pm2:=B 1 pe8 paL
lemma puK:M 1 2 3 0 0 0 0 1 0 0 0:=P (by decide)
lemma puL:M 2 2 1 0 0 0 2 1 1 0 0:=R (by decide)
lemma puM:M 2 2 1 0 0 0 2 1 1 0 1:=R (by decide)
lemma puN:M 1 2 3 0 2 0 0 1 0 2 0:=P (by decide)
lemma puO:M 3 4 1 0 2 0 4 1 0 0 3:=R (by decide)
lemma puP:M 2 2 1 0 0 0 2 1 3 0 0:=R (by decide)
lemma puQ:M 2 2 1 0 0 0 2 1 3 0 1:=R (by decide)
lemma puR:M 2 2 1 0 0 0 2 1 5 0 0:=R (by decide)
lemma puS:M 2 2 1 0 0 0 2 1 5 0 1:=R (by decide)
abbrev puT:=let i:=K 0 puM (N 1 1 0 2 (V (U paP)));let j:=K 0 puL i;let k:=I 0 puK j;let l:=I 0 puN (N 1 1 2 0 (U pg));let m:=J 0 k l;let n:=K 0 m puO;let o:=K 0 puP puQ;let p:=K 0 o (N 1 3 0 2 pk);let q:=J 0 p (N 1 3 2 0 (U po));let r:=K 0 puR puS;let s:=K 0 r (N 1 5 0 2 pk);let t:=J 0 s (N 1 5 2 0 (U po));let u:=I 0 q t;I 0 n u
lemma puU:M 1 2 2 0 0 0 0 1 0 0 4:=P (by decide)
lemma puV:M 1 2 2 0 0 0 0 1 0 0 6:=P (by decide)
abbrev pj:=G 0 pas pas
lemma puW:M 1 2 2 0 0 0 0 1 0 4 0:=P (by decide)
lemma puX:M 1 3 3 0 3 0 0 1 0 6 0:=P (by decide)
abbrev pcq:=A 1 p0 pY
abbrev puY:=let i:=I 0 puU (N 1 1 0 4 pb);let j:=I 0 puV (N 1 1 0 6 pb);let k:=K 0 i j;let l:=J 0 k (N 1 0 2 4 (U px));let m:=I 0 l (N 1 3 0 4 (U pj));let n:=K 0 puT m;let o:=I 0 puW (N 1 1 4 0 pe);let p:=K 0 o (N 1 0 4 2 (U pa));let q:=I 0 puX (N 1 1 6 0 peq);let r:=K 0 q (N 1 0 6 3 (V (U peo)));let s:=J 0 p r;let t:=I 0 s (N 1 2 4 0 (U (V (U paa))));let u:=K 1 t (N 1 0 4 4 (U (V (U pcq))));J 1 n u
lemma puZ:M 2 2 1 0 0 0 2 1 7 0 0:=R (by decide)
lemma pu0:M 2 2 1 0 0 0 2 1 7 0 1:=R (by decide)
lemma pu1:M 2 2 1 0 0 0 2 1 9 0 0:=R (by decide)
lemma pu2:M 2 2 1 0 0 0 2 1 9 0 1:=R (by decide)
abbrev pac:=X 2 0 0 (V pq) pq
lemma pu3:M 2 2 1 0 0 0 2 1 11 0 0:=R (by decide)
lemma pu4:M 2 2 1 0 0 0 2 1 11 0 1:=R (by decide)
lemma pu5:M 2 2 1 0 0 0 2 1 13 0 0:=R (by decide)
lemma pu6:M 2 2 1 0 0 0 2 1 13 0 1:=R (by decide)
abbrev pu7:=let i:=K 0 puZ pu0;let j:=K 0 i (N 1 7 0 2 pa);let k:=J 0 j (N 1 7 2 0 (U pm));let l:=K 0 pu1 pu2;let m:=K 0 l (N 1 9 0 2 pk);let n:=J 0 m (N 1 9 2 0 (U po));let o:=I 0 k n;let p:=K 0 o (N 1 7 0 4 (U pac));let q:=K 0 pu3 pu4;let r:=K 0 q (N 1 11 0 2 pa);let s:=J 0 r (N 1 11 2 0 (U pm));let t:=K 0 pu5 pu6;let u:=K 0 t (N 1 13 0 2 pa);let v:=J 0 u (N 1 13 2 0 (U pm));let w:=I 0 s v;let x:=K 0 w (N 1 11 0 4 (U (V paf)));I 0 p x
abbrev pfl:=E 0 pbC pA
abbrev pfm:=let i:=D 0 pbF pQ;A 1 pek i
lemma pu8:M 1 2 2 0 0 0 0 1 0 0 8:=P (by decide)
lemma pu9:M 1 2 2 0 0 0 0 1 0 0 10:=P (by decide)
lemma pva:M 1 3 2 0 2 0 0 1 0 0 12:=P (by decide)
lemma pvb:M 3 3 1 0 0 2 1 1 0 0 14:=R (by decide)
lemma pvc:M 1 3 2 0 2 0 0 1 0 0 15:=P (by decide)
lemma pm3:Aug 1 3 5 0 6 3 0:=matrix_leaf (by decide)
abbrev pbm:=B 1 pdp pl0
abbrev pvd:=let i:=I 0 pu8 (N 1 1 0 8 pb);let j:=I 0 pu9 (N 1 1 0 10 pb);let k:=K 0 i j;let l:=J 0 k (N 1 0 2 8 (U px));let m:=I 0 l (N 1 3 0 8 (U (V ph)));let n:=I 0 pva (N 1 1 0 12 (V (U pg)));let o:=I 0 pvc (N 1 1 0 15 (V (U pg)));let p:=K 0 pvb o;let q:=K 0 n p;let r:=J 0 q (N 1 0 3 12 (U pm3));let s:=I 1 r (N 1 3 0 12 (U paL));let t:=K 1 m s;J 1 t (N 1 0 4 8 (U pbm))
abbrev pfn:=C 0 pl pl
abbrev ph6:=C 0 pL pL
abbrev pbK:=let i:=A 0 pa9 pa9;B 0 pdu i
abbrev pm4:=let i:=C 0 pfn ph6;D 1 i pbK
lemma pve:M 1 2 2 0 0 0 0 1 0 9 0:=P (by decide)
lemma pvf:M 1 3 2 0 0 0 0 1 0 11 0:=P (by decide)
abbrev pm5:=A 0 pde pbd
abbrev pm6:=let i:=E 0 paW paz;C 0 i pdd
abbrev pm7:=B 0 paq pJ
abbrev pfo:=let i:=C 0 pm7 phy;G 0 pm6 i
lemma pvg:M 1 2 4 0 4 0 0 1 0 14 0:=P (by decide)
lemma pvh:M 1 3 2 0 0 0 0 1 0 16 0:=P (by decide)
abbrev pm8:=G 0 plZ pmM
abbrev pvi:=let i:=I 0 pve (N 1 1 9 0 pb);let j:=K 0 i (N 1 0 9 2 (U (V pI)));let k:=I 0 pvf (N 1 1 11 0 (V pc));let l:=K 0 k (N 1 0 11 2 (U (V (U ps))));let m:=J 0 j l;let n:=I 0 m (N 1 3 9 0 (V pm5));let o:=K 1 n (N 1 0 9 4 (U (V (U pfo))));let p:=I 0 pvg (N 1 1 14 0 (U pm));let q:=I 0 pvh (N 1 1 16 0 (V pc));let r:=K 0 q (N 1 0 16 2 (U (V (U ps))));let s:=J 0 p r;let t:=I 0 s (N 1 3 14 0 (V pD));let u:=K 1 t (N 1 0 14 4 (U (V (U pm8))));J 1 o u
abbrev pfp:=C 0 pY pa7
abbrev pm9:=E 0 paV pA
abbrev ph7:=D 0 pfp pm9
abbrev pna:=B 0 pbX paV
abbrev pbL:=let i:=A 1 phs plj;B 1 pna i
abbrev pnb:=A 0 paE pab
abbrev pfq:=B 0 pnb phb
abbrev pnc:=A 0 pbL pfq
abbrev pbM:=C 0 ph ph
abbrev ph8:=C 0 pbM ph6
abbrev ph9:=A 0 pe2 pe2
abbrev pnd:=Z 2 0 0 (U (V (U pq))) (V ph9)
abbrev pia:=A 1 pb1 phS
abbrev pvj:=let i:=A 0 pfm pab;let j:=D 1 pfl i;let k:=J 2 pu7 (N 1 7 4 0 (U j));let l:=I 2 puY k;let m:=I 1 pvd (N 1 7 0 8 pm4);let n:=K 3 l m;let o:=A 1 ph7 ph7;let p:=I 2 pvi (N 1 7 9 0 (V o));let q:=A 0 pnd pnd;let r:=A 0 pce pce;let s:=A 0 pia r;let t:=A 1 q s;let u:=A 1 ph8 t;let v:=A 1 pnc u;let w:=K 2 p (N 1 0 9 8 (U (V (U v))));J 6 n w
lemma pvk:M 1 4 4 0 8 0 0 1 0 0 17:=P (by decide)
lemma pvl:M 1 2 2 0 0 0 0 1 0 0 21:=P (by decide)
lemma pvm:M 1 2 3 0 0 0 0 1 0 0 23:=P (by decide)
abbrev pib:=A 1 paE pbh
abbrev p4:=B 0 pib pdj
abbrev pic:=C 0 py py
abbrev pne:=C 0 pbM pic
abbrev pid:=A 0 pY pD
abbrev pcr:=A 0 pA pA
abbrev pcs:=B 0 pid pcr
abbrev pdw:=D 1 pne pcs
lemma pvn:M 1 4 4 0 8 0 0 1 0 0 26:=P (by decide)
lemma pvo:M 1 2 2 0 0 0 0 1 0 0 30:=P (by decide)
lemma pvp:M 1 2 3 0 0 0 0 1 0 0 32:=P (by decide)
abbrev pvq:=let i:=I 0 pvk (N 1 1 0 17 pf);let j:=I 0 i (N 1 3 0 17 (U (V ph)));let k:=I 0 pvl (N 1 1 0 21 pb);let l:=J 0 k (N 1 0 2 21 (U (V pd)));let m:=I 0 pvm (N 1 1 0 23 pd);let n:=J 0 m (N 1 0 2 23 (U (V pF)));let o:=K 0 l n;let p:=I 1 o (N 1 3 0 21 (U pM));let q:=K 1 j p;let r:=J 1 q (N 1 0 4 17 (U p4));let s:=I 1 r (N 1 7 0 17 pdw);let t:=I 0 pvn (N 1 1 0 26 pf);let u:=I 0 t (N 1 3 0 26 (U (V ph)));let v:=I 0 pvo (N 1 1 0 30 pb);let w:=J 0 v (N 1 0 2 30 (U (V pd)));let x:=I 0 pvp (N 1 1 0 32 pd);let y:=J 0 x (N 1 0 2 32 (U (V pF)));let z:=K 0 w y;let q18:=I 1 z (N 1 3 0 30 (U pM));let q19:=K 1 u q18;let q20:=J 1 q19 (N 1 0 4 26 (U p4));let q21:=I 1 q20 (N 1 7 0 26 pdw);K 3 s q21
abbrev pbn:=A 0 p0 pD
abbrev pnf:=C 0 pc4 pbE
lemma pvr:Aug 1 3 5 0 3 4 0:=matrix_leaf (by decide)
abbrev pie:=E 1 pli pag
abbrev pif:=let i:=D 2 peo pie;let j:=E 0 i pB;let k:=D 2 pvr j;let l:=B 2 pe5 k;let m:=D 2 pnf l;B 2 pbn m
abbrev pfr:=B 1 pbV pY
abbrev png:=B 0 pfr peV
abbrev pig:=A 1 pif png
abbrev pfs:=A 0 pa0 pa0
abbrev pdx:=B 0 pbf pfs
abbrev pft:=A 0 pdx pdx
abbrev pfu:=A 0 pig pft
abbrev pih:=A 3 pfu pfu
lemma pvs:M 1 2 4 0 4 0 0 1 0 19 0:=P (by decide)
lemma pvt:M 1 3 2 0 0 0 0 1 0 21 0:=P (by decide)
lemma pvu:M 1 2 3 0 2 0 0 1 0 24 0:=P (by decide)
lemma pvv:M 3 1 3 0 0 1 2 1 0 26 0:=Q (by decide)
lemma pvw:M 1 2 3 0 2 0 0 1 0 27 0:=P (by decide)
abbrev pad:=B 0 pa8 pD
abbrev pvx:=let i:=I 0 pvs (N 1 1 19 0 (U pm));let j:=I 0 pvt (N 1 1 21 0 (V pc));let k:=K 0 j (N 1 0 21 2 (U (V (U ps))));let l:=J 0 i k;let m:=I 0 l (N 1 3 19 0 (V pD));let n:=K 1 m (N 1 0 19 4 (U (V (U pm8))));let o:=I 0 pvu (N 1 1 24 0 (U pg));let p:=I 0 pvw (N 1 1 27 0 (U pg));let q:=J 0 pvv p;let r:=J 0 o q;let s:=K 0 r (N 1 0 24 3 (V (U pm3)));let t:=I 0 s (N 1 3 24 0 (V p3));let u:=K 0 t (N 1 0 24 4 (U (V (U pad))));J 0 n u
abbrev p5:=F 0 ph ph
abbrev pii:=F 0 pac pac
abbrev pbo:=A 0 pq pac
abbrev pfv:=B 0 pcj pbo
abbrev pnh:=D 1 pfv pfv
abbrev pij:=let i:=H 0 p5 pii;A 2 i pnh
abbrev pct:=A 1 p4 png
abbrev pni:=B 1 pm9 pmQ
abbrev pnj:=E 0 paF paa
abbrev pik:=B 0 pg0 p1
abbrev pil:=B 1 pnj pik
lemma pvy:M 1 2 3 0 2 0 0 1 0 29 0:=P (by decide)
lemma pvz:M 3 1 3 0 0 1 2 1 0 31 0:=Q (by decide)
lemma pvA:M 1 2 3 0 2 0 0 1 0 32 0:=P (by decide)
lemma pvB:M 1 2 3 0 2 0 0 1 0 34 0:=P (by decide)
lemma pvC:M 3 1 3 0 0 1 2 1 0 36 0:=Q (by decide)
lemma pvD:M 1 2 3 0 2 0 0 1 0 37 0:=P (by decide)
abbrev pvE:=let i:=I 0 pvy (N 1 1 29 0 (U pg));let j:=I 0 pvA (N 1 1 32 0 (U pg));let k:=J 0 pvz j;let l:=J 0 i k;let m:=I 1 l (N 1 3 29 0 (V (U peM)));let n:=K 0 m (N 1 0 29 3 (U (V pbk)));let o:=I 0 pvB (N 1 1 34 0 (U pg));let p:=I 0 pvD (N 1 1 37 0 (U pg));let q:=J 0 pvC p;let r:=J 0 o q;let s:=I 1 r (N 1 3 34 0 (V (U peM)));let t:=K 0 s (N 1 0 34 3 (U (V pbk)));J 1 n t
abbrev pnk:=F 0 p9 p9
abbrev pdy:=D 0 pbJ paB
abbrev pnl:=F 0 pE pdy
abbrev pfw:=Z 2 0 0 (U (V (U pq))) (V (U pbg))
abbrev pim:=let i:=A 0 pcd pE;C 0 i pfw
abbrev pnm:=let i:=H 0 pnk pnl;let j:=D 1 pim pim;A 2 i j
abbrev pdz:=E 0 pe8 paa
abbrev pin:=A 0 paH pA
abbrev pcu:=B 0 pdz pin
abbrev pio:=A 0 p4 pcu
abbrev pdA:=A 0 pD pD
abbrev pnn:=let i:=A 0 phL phL;B 0 pdA i
abbrev pno:=let i:=A 0 pbK pnn;A 1 pio i
abbrev pip:=let i:=A 1 pbW pha;let j:=B 1 pbx i;D 1 pnf j
abbrev pfx:=B 1 pbn pip
abbrev pfy:=E 0 pem pa9
abbrev pfz:=B 0 pfy peV
abbrev pcv:=A 0 pfx pfz
abbrev pdB:=D 0 pcV pZ
abbrev pnp:=B 0 pdB pcb
abbrev pdC:=B 1 pbf pnp
abbrev piq:=A 1 pdC pdC
abbrev pfA:=A 2 pcv piq
abbrev pdD:=A 3 pfA pfA
abbrev pnq:=A 6 pdD pdD
lemma pvF:M 1 2 2 0 0 0 0 1 0 0 35:=P (by decide)
lemma pvG:M 1 2 2 0 0 0 0 1 0 0 37:=P (by decide)
lemma pvH:M 1 2 2 0 0 0 0 1 0 0 39:=P (by decide)
lemma pvI:M 1 2 3 0 0 0 0 1 0 0 41:=P (by decide)
abbrev pvJ:=let i:=I 0 pvF (N 1 1 0 35 pb);let j:=I 0 pvG (N 1 1 0 37 pb);let k:=K 0 i j;let l:=J 0 k (N 1 0 2 35 (U pv));let m:=I 0 l (N 1 3 0 35 pbG);let n:=I 0 pvH (N 1 1 0 39 pb);let o:=J 0 n (N 1 0 2 39 (U (V paq)));let p:=I 0 o (N 1 3 0 39 (V (U pn)));let q:=I 0 pvI (N 1 1 0 41 pd);let r:=J 0 q (N 1 0 2 41 (U pu));let s:=I 0 r (N 1 3 0 41 (V pbi));let t:=K 0 p s;K 0 m t
abbrev pnr:=A 1 paX paX
abbrev pns:=B 2 pn pnr
abbrev pbN:=let i:=D 2 pb1 pns;let j:=A 2 pg9 i;B 3 pO j
abbrev pnt:=F 0 pC paA
abbrev pnu:=let i:=F 0 pJ pJ;H 0 paw i
abbrev pir:=let i:=C 0 pai phB;let j:=O 0 pc1 i;G 0 j pnu
abbrev pis:=A 0 pnu pir
abbrev pdE:=let i:=A 0 paA paA;let j:=C 0 pdk i;let k:=O 0 pnt j;let l:=H 0 pa1 pa1;let m:=C 0 pa1 l;let n:=B 0 pc9 pis;let o:=D 0 m n;A 0 k o
lemma pvK:M 1 3 3 0 3 0 0 1 0 0 44:=P (by decide)
lemma pvL:M 1 2 3 0 0 0 0 1 0 0 47:=P (by decide)
lemma pvM:M 1 2 3 0 0 0 0 1 0 0 50:=P (by decide)
abbrev pfB:=C 0 pbi pbi
abbrev pit:=C 0 pa4 pbD
abbrev pnv:=B 0 pbt paJ
abbrev pdF:=A 0 p0 p0
abbrev pfC:=let i:=F 0 pW pZ;let j:=O 0 i pit;let k:=B 0 pnv pdF;let l:=E 0 pb0 pap;let m:=C 0 l pmv;let n:=B 0 pbz pdh;let o:=G 0 m n;let p:=A 0 k o;D 0 j p
abbrev pvN:=let i:=J 3 pvJ (N 1 0 4 35 (U pbN));let j:=I 0 i (N 1 6 0 35 (U pdE));let k:=I 0 pvK (N 1 1 0 44 pt);let l:=I 0 k (N 1 3 0 44 (U pr));let m:=J 0 l (N 1 0 3 44 (U (V (U pdh))));let n:=I 0 pvL (N 1 1 0 47 pd);let o:=J 0 n (N 1 0 2 47 (U pu));let p:=I 0 pvM (N 1 1 0 50 pd);let q:=J 0 p (N 1 0 2 50 (U pu));let r:=K 0 o q;let s:=I 0 r (N 1 3 0 47 pfB);let t:=J 0 s (N 1 0 4 47 (U pdt));let u:=K 0 m t;let v:=I 0 u (N 1 6 0 44 (U pfC));K 0 j v
abbrev paM:=F 0 ph pj
abbrev pnw:=H 1 peX peX
abbrev pbO:=H 0 pbu po
abbrev piu:=A 0 pbO pbI
abbrev pfD:=A 0 pbd pbd
abbrev pnx:=A 0 pbj pbj
abbrev piv:=L 0 pb1 plv
abbrev pny:=let i:=C 0 peS phQ;G 0 piv i
abbrev pcw:=L 0 pN pO
abbrev pdG:=D 0 pfj pcp
abbrev pdH:=let i:=A 0 phV phV;let j:=A 0 pfg i;let k:=G 2 pq pnw;let l:=F 2 pj k;let m:=H 2 paM l;let n:=A 0 piu pfD;let o:=A 0 n pnx;let p:=A 1 m o;let q:=B 3 j p;let r:=D 0 pny pny;let s:=F 0 pci pci;let t:=H 0 s pck;let u:=B 0 pcw pdG;let v:=G 0 t u;let w:=E 0 r v;B 0 q w
lemma pvO:M 1 2 2 0 0 0 0 1 0 0 53:=P (by decide)
lemma pvP:M 1 2 2 0 0 0 0 1 0 0 55:=P (by decide)
lemma pvQ:M 1 2 2 0 0 0 0 1 0 0 57:=P (by decide)
lemma pvR:M 1 2 3 0 0 0 0 1 0 0 59:=P (by decide)
abbrev pvS:=let i:=I 0 pvO (N 1 1 0 53 pb);let j:=I 0 pvP (N 1 1 0 55 pb);let k:=K 0 i j;let l:=J 0 k (N 1 0 2 53 (U pv));let m:=I 0 l (N 1 3 0 53 pbG);let n:=I 0 pvQ (N 1 1 0 57 pb);let o:=J 0 n (N 1 0 2 57 (U (V paq)));let p:=I 0 o (N 1 3 0 57 (V (U pn)));let q:=I 0 pvR (N 1 1 0 59 pd);let r:=J 0 q (N 1 0 2 59 (U pu));let s:=I 0 r (N 1 3 0 59 (V pbi));let t:=K 0 p s;K 0 m t
lemma pvT:M 1 3 3 0 3 0 0 1 0 0 62:=P (by decide)
lemma pvU:M 1 2 3 0 0 0 0 1 0 0 65:=P (by decide)
lemma pvV:M 1 2 3 0 0 0 0 1 0 0 68:=P (by decide)
abbrev pvW:=let i:=J 3 pvS (N 1 0 4 53 (U pbN));let j:=I 0 i (N 1 6 0 53 (U pdE));let k:=I 0 pvT (N 1 1 0 62 pt);let l:=I 0 k (N 1 3 0 62 (U pr));let m:=J 0 l (N 1 0 3 62 (U (V (U pdh))));let n:=I 0 pvU (N 1 1 0 65 pd);let o:=J 0 n (N 1 0 2 65 (U pu));let p:=I 0 pvV (N 1 1 0 68 pd);let q:=J 0 p (N 1 0 2 68 (U pu));let r:=K 0 o q;let s:=I 0 r (N 1 3 0 65 pfB);let t:=J 0 s (N 1 0 4 65 (U pdt));let u:=K 0 m t;let v:=I 0 u (N 1 6 0 62 (U pfC));K 0 j v
abbrev pnz:=C 0 pat pat
abbrev pdI:=A 0 pK paK
abbrev pfE:=let i:=B 1 pdI pcj;let j:=A 0 pa4 pbo;let k:=A 0 i j;A 1 pnz k
abbrev piw:=let i:=C 0 pcg p0;O 0 i pds
abbrev pnA:=A 1 piw piw
abbrev pnB:=H 0 pfc pfc
abbrev pnC:=H 0 pck pck
abbrev pnD:=let i:=G 0 pnB pnC;B 0 phW i
abbrev pnE:=let i:=A 2 pfE pnA;let j:=B 0 i pnD;A 3 j pdH
abbrev pnF:=C 6 pnE pnE
abbrev pvX:=let i:=J 6 pvq (N 1 0 9 17 (U pih));let j:=K 12 pvj i;let k:=I 2 pvx (N 1 7 19 0 (V pij));let l:=A 1 pni pil;let m:=A 2 pct l;let n:=K 4 k (N 1 0 19 8 (U (V (U m))));let o:=I 2 pvE (N 1 7 29 0 (V pnm));let p:=K 2 o (N 1 0 29 8 (U (V (U pno))));let q:=J 6 n p;let r:=K 12 q (N 1 0 19 17 (V pnq));let s:=J 25 j r;let t:=J 3 pvN (N 1 0 9 35 (U pdH));let u:=J 3 pvW (N 1 0 9 53 (U pdH));let v:=K 6 t u;let w:=J 12 v (N 1 0 19 35 pnF);K 24 s w
lemma pvY:M 1 2 2 0 0 0 0 1 0 0 71:=P (by decide)
lemma pvZ:M 1 2 2 0 0 0 0 1 0 0 73:=P (by decide)
lemma pv0:M 1 2 2 0 0 0 0 1 0 0 75:=P (by decide)
lemma pv1:M 1 2 2 0 0 0 0 1 0 0 77:=P (by decide)
abbrev pdJ:=A 0 pbn pbn
abbrev pbP:=F 0 pl pl
abbrev pix:=let i:=F 0 paf paf;let j:=H 0 pbP i;let k:=B 0 pY p3;let l:=D 0 k pdq;A 1 j l
abbrev pv2:=let i:=I 0 pvY (N 1 1 0 71 pb);let j:=I 0 pvZ (N 1 1 0 73 pb);let k:=K 0 i j;let l:=J 0 k (N 1 0 2 71 (U px));let m:=I 0 l (N 1 3 0 71 (U pj));let n:=I 0 pv0 (N 1 1 0 75 pb);let o:=I 0 pv1 (N 1 1 0 77 pb);let p:=K 0 n o;let q:=J 0 p (N 1 0 2 75 (U px));let r:=I 0 q (N 1 3 0 75 (U pj));let s:=K 0 m r;let t:=J 0 s (N 1 0 4 71 (U pdJ));I 1 t (N 1 7 0 71 (V (U pix)))
lemma pv3:M 1 4 4 0 8 0 0 1 0 0 79:=P (by decide)
lemma pv4:M 1 4 2 0 4 0 0 1 0 0 83:=P (by decide)
lemma pv5:M 1 4 3 0 6 0 0 1 0 0 85:=P (by decide)
abbrev pcx:=D 1 per pcS
abbrev piy:=A 1 pcx pcl
abbrev piz:=B 2 pO piy
abbrev pnG:=O 0 pnt pit
abbrev pdK:=E 0 pn pa6
abbrev pnH:=let i:=C 0 pdK pc6;let j:=G 0 pan pan;let k:=B 0 phq j;let l:=D 0 i k;A 0 pnG l
abbrev piA:=F 0 pdb pam
abbrev pP:=F 0 pE pE
abbrev pfF:=O 0 piA pP
abbrev pcy:=A 0 pa6 pa6
abbrev pnI:=B 0 pdI pcy
abbrev pdL:=let i:=Z 2 0 0 (V phe) (V (U paT));let j:=A 1 i piu;let k:=A 0 j pnI;A 1 pfF k
abbrev pnJ:=F 0 pcd pq
abbrev pav:=let i:=F 0 pas pq;H 0 pnJ i
abbrev piB:=C 0 pl pE
abbrev pdM:=C 0 pE pE
abbrev pnK:=let i:=D 0 piB piB;let j:=D 0 pbM pdM;let k:=A 0 i j;A 0 pav k
abbrev p6:=E 0 pam pj
abbrev piC:=B 0 peT pL
abbrev pfG:=A 0 pa4 pbj
abbrev pnL:=let i:=A 0 peP pbx;let j:=A 0 i pfb;A 0 pfG j
abbrev pnM:=let i:=C 1 p6 piC;A 0 i pnL
lemma pv6:Aug 1 4 4 0 1 0 4:=matrix_leaf (by decide)
abbrev pdN:=A 0 pa0 pA
abbrev pv7:=let i:=I 0 pv3 (N 1 1 0 79 pf);let j:=I 0 i (N 1 3 0 79 pT);let k:=I 0 pv4 (N 1 1 0 83 (V (U pm)));let l:=I 1 pv5 (N 1 1 0 85 (V pbs));let m:=K 1 k l;let n:=I 0 m (N 1 3 0 83 pak);let o:=K 1 j n;let p:=J 2 o (N 1 0 4 79 (U piz));let q:=I 0 p (N 1 6 0 79 (U pnH));let r:=K 3 pv2 q;let s:=A 1 pdL pnK;let t:=Z 1 0 0 (V (U pv6)) (U (V (U ph)));let u:=A 0 pY t;let v:=B 0 u pdN;let w:=A 1 pdC v;let x:=A 2 pnM w;let y:=A 3 s x;J 5 r (N 1 0 9 71 (U y))
lemma pv8:M 1 4 4 0 8 0 0 1 0 0 88:=P (by decide)
lemma pv9:M 1 2 2 0 0 0 0 1 0 0 92:=P (by decide)
lemma pwa:M 1 2 3 0 0 0 0 1 0 0 94:=P (by decide)
abbrev piD:=D 1 ph8 pdC
lemma pwb:M 1 3 3 0 3 0 0 1 0 0 97:=P (by decide)
lemma pwc:M 1 3 3 0 3 0 0 1 0 0 100:=P (by decide)
lemma pwd:M 1 3 3 0 3 0 0 1 0 0 103:=P (by decide)
abbrev piE:=B 0 pfa pmi
abbrev pnN:=D 0 pne pdx
abbrev pwe:=let i:=I 0 pv8 (N 1 1 0 88 pf);let j:=I 0 i (N 1 3 0 88 (U (V ph)));let k:=I 0 pv9 (N 1 1 0 92 pb);let l:=J 0 k (N 1 0 2 92 (U (V pd)));let m:=I 0 pwa (N 1 1 0 94 pd);let n:=J 0 m (N 1 0 2 94 (U (V pF)));let o:=K 0 l n;let p:=I 1 o (N 1 3 0 92 (U pM));let q:=K 1 j p;let r:=J 1 q (N 1 0 4 88 (U p4));let s:=I 1 r (N 1 7 0 88 piD);let t:=I 0 pwb (N 1 1 0 97 ps);let u:=I 0 t (N 1 3 0 97 (U (V pC)));let v:=I 0 pwc (N 1 1 0 100 ps);let w:=I 0 pwd (N 1 1 0 103 ps);let x:=K 0 v w;let y:=I 0 x (N 1 3 0 100 (U pal));let z:=K 0 u y;let q18:=J 0 z (N 1 0 3 97 (U piE));let q19:=I 0 q18 (N 1 7 0 97 pnN);K 0 s q19
abbrev pbQ:=let i:=A 0 pfG pfG;A 0 pfg i
abbrev paN:=Z 7 0 0 pac (V ph)
abbrev pcz:=A 0 pq pl
abbrev pfH:=C 0 pcy pcz
abbrev pnO:=D 0 pfH pfH
abbrev pfI:=let i:=H 0 paM paN;A 0 i pnO
abbrev pnP:=A 0 pbQ pfI
abbrev piF:=B 1 pad pe1
abbrev pcA:=A 1 pfx piF
abbrev piG:=C 0 pN pa7
abbrev piH:=B 1 piG pmU
abbrev pnQ:=let i:=E 1 paU phI;let j:=A 0 pbC paV;let k:=A 0 j pmN;let l:=B 1 i k;A 1 l piH
abbrev piI:=A 3 pcA pnQ
abbrev pfJ:=A 5 pnP piI
abbrev pdO:=E 0 paa p1
abbrev piJ:=B 0 pA pG
abbrev piK:=A 0 pdO piJ
abbrev pnR:=C 0 piJ piJ
abbrev piL:=let i:=C 0 pdO pdO;let j:=D 0 pnR i;E 0 piK j
abbrev piM:=A 0 piI piL
lemma pwf:M 2 4 1 0 0 1 2 1 0 0 106:=R (by decide)
lemma pwg:M 2 4 1 0 2 0 2 1 0 0 107:=R (by decide)
lemma pwh:M 1 2 2 0 0 0 0 1 0 0 108:=P (by decide)
lemma pwi:M 1 2 2 0 0 0 0 1 0 0 110:=P (by decide)
lemma pwj:M 2 4 1 0 2 0 2 1 0 0 112:=R (by decide)
lemma pwk:M 1 2 2 0 0 0 0 1 0 0 113:=P (by decide)
abbrev pwl:=let i:=K 0 pwf pwg;let j:=I 0 pwh (N 1 1 0 108 pe);let k:=J 0 j (N 1 0 2 108 (U (V pb)));let l:=K 0 i k;let m:=I 0 l (N 1 2 0 106 (U paJ));let n:=I 0 pwi (N 1 1 0 110 pe);let o:=J 0 n (N 1 0 2 110 (U (V pb)));let p:=I 0 pwk (N 1 1 0 113 (V pe));let q:=J 1 p (N 1 0 2 113 pag);let r:=K 1 pwj q;let s:=K 1 o r;let t:=I 1 s (N 1 2 0 110 (U paL));K 2 m t
abbrev piN:=B 1 pff plq
lemma pwm:M 2 4 1 0 0 1 2 1 0 0 115:=R (by decide)
lemma pwn:M 2 4 1 0 2 0 2 1 0 0 116:=R (by decide)
lemma pwo:M 1 2 2 0 0 0 0 1 0 0 117:=P (by decide)
lemma pwp:M 1 2 2 0 0 0 0 1 0 0 119:=P (by decide)
lemma pwq:M 2 4 1 0 2 0 2 1 0 0 121:=R (by decide)
lemma pwr:M 2 4 1 0 0 1 2 1 0 0 122:=R (by decide)
lemma pws:M 2 4 1 0 2 0 2 1 0 0 123:=R (by decide)
abbrev pwt:=let i:=K 0 pwm pwn;let j:=I 0 pwo (N 1 1 0 117 pe);let k:=J 0 j (N 1 0 2 117 (U (V pb)));let l:=K 0 i k;let m:=I 0 l (N 1 2 0 115 (U pl));let n:=I 0 pwp (N 1 1 0 119 pe);let o:=J 0 n (N 1 0 2 119 (U (V pb)));let p:=K 0 pwr pws;let q:=K 0 pwq p;let r:=K 0 o q;let s:=I 0 r (N 1 2 0 119 (U pL));let t:=K 0 m s;let u:=B 0 pa5 pls;J 0 t (N 1 0 4 115 (U u))
abbrev pnS:=let i:=G 0 phv pb9;L 0 py i
abbrev pnT:=let i:=F 0 ph pL;H 0 i pnS
abbrev piO:=L 0 pD pbb
lemma pwu:M 2 4 1 0 0 1 2 1 0 0 124:=R (by decide)
lemma pwv:M 2 4 1 0 2 0 2 1 0 0 125:=R (by decide)
lemma pww:M 1 2 2 0 0 0 0 1 0 0 126:=P (by decide)
lemma pwx:M 1 2 2 0 0 0 0 1 0 0 128:=P (by decide)
lemma pwy:M 2 4 1 0 2 0 2 1 0 0 130:=R (by decide)
lemma pwz:M 2 4 1 0 0 1 2 1 0 0 131:=R (by decide)
lemma pwA:M 2 4 1 0 2 0 2 1 0 0 132:=R (by decide)
lemma pwB:Aug 1 4 4 0 9 0 2:=matrix_leaf (by decide)
abbrev pwC:=let i:=K 0 pwu pwv;let j:=I 0 pww (N 1 1 0 126 pe);let k:=J 0 j (N 1 0 2 126 (U (V pb)));let l:=K 0 i k;let m:=I 0 l (N 1 2 0 124 (U pE));let n:=I 0 pwx (N 1 1 0 128 pe);let o:=J 0 n (N 1 0 2 128 (U (V pb)));let p:=K 0 pwz pwA;let q:=K 0 pwy p;let r:=K 0 o q;let s:=E 0 pwB pE;let t:=I 0 r (N 1 2 0 128 (U s));K 0 m t
abbrev piP:=B 0 pe4 pmI
abbrev pnU:=L 0 pao pb7
abbrev pnV:=let i:=F 0 phD pcX;H 0 i pnU
abbrev pnW:=F 0 p8 pmX
abbrev pnX:=E 0 pbD pm1
abbrev pnY:=let i:=L 0 pZ pdv;O 0 i pnX
lemma pwD:M 1 3 3 0 3 0 0 1 0 0 133:=P (by decide)
lemma pwE:M 1 3 3 0 3 0 0 1 0 0 136:=P (by decide)
lemma pwF:M 1 3 3 0 3 0 0 1 0 0 139:=P (by decide)
abbrev pbp:=F 0 pj pj
abbrev pfK:=C 0 pbp pic
abbrev piQ:=B 0 pdB p1
abbrev pfL:=B 1 pdA piQ
abbrev pwG:=let i:=I 0 pwD (N 1 1 0 133 ps);let j:=I 0 i (N 1 3 0 133 (U (V pC)));let k:=I 0 pwE (N 1 1 0 136 ps);let l:=I 0 pwF (N 1 1 0 139 ps);let m:=K 0 k l;let n:=I 0 m (N 1 3 0 136 (U pal));let o:=K 0 j n;let p:=A 2 pbw pns;let q:=A 2 pbD p;let r:=A 2 pnI q;let s:=J 2 o (N 1 0 3 133 (U r));let t:=D 1 pfK pfL;I 1 s (N 1 7 0 133 t)
abbrev pfM:=C 0 pbj pbj
abbrev pnZ:=A 0 php php
abbrev piR:=let i:=A 0 pfM pnZ;A 0 pfK i
lemma pwH:Aug 1 3 9 0 3 8 0:=matrix_leaf (by decide)
abbrev pfN:=let i:=F 0 pB pb3;D 0 pwH i
abbrev pn0:=F 0 pj py
abbrev piS:=O 0 pfN pn0
abbrev pwI:=let i:=B 0 plD pS;let j:=C 1 paW paW;let k:=B 0 j phe;let l:=C 2 i k;let m:=B 1 l pmk;let n:=A 0 m pcu;let o:=A 0 n piR;let p:=A 0 pbx pbx;let q:=A 0 p php;let r:=A 0 phV q;let s:=A 0 piS r;let t:=A 0 s piR;A 0 o t
abbrev pwJ:=let i:=J 1 pwl (N 1 0 4 106 (U piN));let j:=I 0 i (N 1 6 0 106 (U pnH));let k:=O 0 pcT plP;let l:=G 0 phv k;let m:=E 0 pdg l;let n:=O 0 piO m;let o:=G 0 pnT n;let p:=I 0 pwt (N 1 6 0 115 (U o));let q:=K 0 j p;let r:=J 6 q (N 1 0 9 106 (U pdD));let s:=J 1 pwC (N 1 0 4 124 (U piP));let t:=L 0 pbE pcc;let u:=H 0 pnW t;let v:=G 0 pnV u;let w:=A 0 v pnY;let x:=I 0 s (N 1 6 0 124 (U w));let y:=K 3 x pwG;let z:=J 5 y (N 1 0 9 124 (U pwI));K 9 r z
abbrev pcB:=A 0 paE pba
abbrev pcC:=A 0 pcB pcB
abbrev pbR:=A 0 pbH pbH
abbrev piT:=A 0 pcC pbR
abbrev pn1:=F 0 pay paZ
abbrev pfO:=let i:=F 0 pdf paI;let j:=L 0 pba pmN;let k:=D 0 i j;let l:=D 0 pn1 pcw;D 0 k l
abbrev pn2:=let i:=D 1 paD paD;let j:=A 2 p8 i;C 2 pL j
abbrev piU:=A 0 phz pcm
abbrev piV:=let i:=C 0 paX pt;let j:=Z 1 0 0 (U (V (U pB))) (V (U pS));D 0 i j
abbrev pfP:=let i:=C 0 pdc pc8;let j:=D 1 i piV;A 1 pbD j
abbrev piW:=B 0 pcq pin
abbrev pn3:=A 1 piW piW
abbrev pdP:=B 0 pcx p1
abbrev piX:=B 1 pid pdP
abbrev piY:=A 1 piX pdC
abbrev pdQ:=A 0 piS pnL
abbrev pn4:=let i:=A 0 pfb pfb;let j:=A 0 pnx i;let k:=A 0 pfK j;A 0 pdQ k
abbrev pn5:=let i:=A 3 pn3 piY;A 0 i pn4
abbrev pcD:=E 0 pbc p1
abbrev pn6:=B 0 pA pau
abbrev pn7:=let i:=D 0 phd peF;let j:=E 0 i pau;let k:=C 0 j pcD;let l:=C 0 pn6 pn6;D 0 k l
abbrev pfQ:=E 1 piK pn7
abbrev pwK:=let i:=A 1 piT pnK;let j:=C 2 ph6 pn2;let k:=A 1 piU piU;let l:=A 1 k pfP;let m:=D 3 j l;let n:=A 5 pfO m;let o:=B 5 i n;let p:=A 3 pfA pfu;let q:=A 6 o p;let r:=A 1 pfQ pfQ;let s:=A 2 pn5 r;let t:=C 7 q s;J 19 pwJ (N 1 0 19 106 t)
lemma pwL:M 1 2 2 0 0 0 0 1 0 0 142:=P (by decide)
lemma pwM:M 1 2 2 0 0 0 0 1 0 0 144:=P (by decide)
lemma pwN:M 1 2 2 0 0 0 0 1 0 0 146:=P (by decide)
lemma pwO:M 1 2 2 0 0 0 0 1 0 0 148:=P (by decide)
abbrev pn8:=H 0 pch pP
abbrev pwP:=let i:=I 0 pwL (N 1 1 0 142 pb);let j:=I 0 pwM (N 1 1 0 144 pb);let k:=K 0 i j;let l:=J 0 k (N 1 0 2 142 (U px));let m:=I 0 l (N 1 3 0 142 (U (V ph)));let n:=I 0 pwN (N 1 1 0 146 pb);let o:=I 0 pwO (N 1 1 0 148 pb);let p:=K 0 n o;let q:=J 0 p (N 1 0 2 146 (U px));let r:=I 0 q (N 1 3 0 146 (U (V ph)));let s:=K 0 m r;let t:=J 1 s (N 1 0 4 142 (U pdn));let u:=Z 1 0 1 (V (U pn8)) (U (V (U pz)));I 1 t (N 1 7 0 142 (V u))
lemma pwQ:M 1 2 2 0 0 0 0 1 0 0 150:=P (by decide)
lemma pwR:M 1 2 2 0 0 0 0 1 0 0 152:=P (by decide)
lemma pwS:M 1 2 2 0 0 0 0 1 0 0 154:=P (by decide)
lemma pwT:M 2 4 1 0 2 0 2 1 0 0 156:=R (by decide)
lemma pwU:M 2 4 1 1 0 0 1 1 0 0 157:=R (by decide)
lemma pwV:M 2 4 1 0 2 0 2 1 0 0 158:=R (by decide)
abbrev pwW:=let i:=I 0 pwQ (N 1 1 0 150 (V pe));let j:=J 1 i (N 1 0 2 150 pag);let k:=I 0 pwR (N 1 1 0 152 pe);let l:=J 0 k (N 1 0 2 152 (U (V pb)));let m:=K 0 j l;let n:=I 0 m (N 1 2 0 150 (U pbI));let o:=I 0 pwS (N 1 1 0 154 pe);let p:=J 0 o (N 1 0 2 154 (U (V pb)));let q:=K 0 pwU pwV;let r:=K 1 pwT q;let s:=K 1 p r;let t:=I 0 s (N 1 2 0 154 (U py));K 1 n t
abbrev pn9:=let i:=D 1 pfi piV;B 1 pO i
abbrev poa:=F 0 pK pZ
abbrev pob:=let i:=L 0 pbz pl7;H 0 poa i
abbrev piZ:=D 0 paC paC
abbrev poc:=A 0 piZ pm1
abbrev pod:=O 0 pit poc
abbrev poe:=G 0 pob pod
abbrev pfR:=C 0 pb6 pb6
abbrev pi0:=A 0 par par
abbrev pof:=A 0 pba pab
abbrev pcE:=B 0 pof pdl
abbrev pfS:=let i:=B 0 piG pds;A 0 i pcE
abbrev pcF:=E 0 phy pA
abbrev pog:=A 0 pbv paa
abbrev poh:=B 0 pcF pog
abbrev pcG:=A 0 p4 poh
abbrev pdR:=let i:=C 1 pa2 pa2;let j:=D 0 i paC;A 2 pO j
abbrev pfT:=let i:=C 0 paF pa8;B 2 i pdR
abbrev poi:=let i:=A 2 pfT pfT;A 4 pcG i
lemma pwX:M 2 4 1 0 0 1 2 1 0 0 159:=R (by decide)
lemma pwY:M 2 4 1 0 2 0 2 1 0 0 160:=R (by decide)
lemma pwZ:M 1 2 2 0 0 0 0 1 0 0 161:=P (by decide)
lemma pw0:M 1 2 2 0 0 0 0 1 0 0 163:=P (by decide)
lemma pw1:M 2 4 1 0 2 0 2 1 0 0 165:=R (by decide)
lemma pw2:M 2 4 1 0 0 1 2 1 0 0 166:=R (by decide)
lemma pw3:M 2 4 1 0 2 0 2 1 0 0 167:=R (by decide)
abbrev pfU:=A 1 pcl pcl
abbrev pfV:=B 2 pe4 pfU
abbrev pw4:=let i:=K 0 pwX pwY;let j:=I 0 pwZ (N 1 1 0 161 pe);let k:=J 0 j (N 1 0 2 161 (U (V pb)));let l:=K 0 i k;let m:=I 0 l (N 1 2 0 159 (U pl));let n:=I 0 pw0 (N 1 1 0 163 pe);let o:=J 0 n (N 1 0 2 163 (U (V pb)));let p:=K 0 pw2 pw3;let q:=K 0 pw1 p;let r:=K 0 o q;let s:=I 0 r (N 1 2 0 163 (U pL));let t:=K 0 m s;J 3 t (N 1 0 4 159 (U pfV))
abbrev poj:=let i:=L 0 pbV pbv;H 0 pfN i
abbrev pfW:=D 0 pca pb3
abbrev pok:=let i:=G 0 phc plO;B 0 pfW i
abbrev pdS:=let i:=C 0 pa1 pl7;let j:=D 0 i pok;A 0 poj j
lemma pw5:M 1 4 4 0 8 0 0 1 0 0 168:=P (by decide)
lemma pw6:M 1 2 2 0 0 0 0 1 0 0 172:=P (by decide)
lemma pw7:M 1 2 3 0 0 0 0 1 0 0 174:=P (by decide)
abbrev pw8:=let i:=I 0 pw4 (N 1 6 0 159 (U pdS));let j:=I 0 pw5 (N 1 1 0 168 pf);let k:=I 0 j (N 1 3 0 168 (U (V ph)));let l:=I 0 pw6 (N 1 1 0 172 pb);let m:=J 0 l (N 1 0 2 172 (U (V pd)));let n:=I 0 pw7 (N 1 1 0 174 pd);let o:=J 0 n (N 1 0 2 174 (U (V pF)));let p:=K 0 m o;let q:=I 1 p (N 1 3 0 172 (U pM));let r:=K 1 k q;let s:=J 1 r (N 1 0 4 168 (U p4));let t:=I 1 s (N 1 7 0 168 pdw);K 3 i t
abbrev pi1:=E 0 pdm peN
abbrev pi2:=let i:=B 0 pi1 pdj;A 0 i pfz
abbrev pfX:=B 1 pof phX
abbrev pi3:=let i:=A 1 piH pfX;A 2 pi2 i
abbrev pdT:=A 0 pct pfS
abbrev pol:=A 2 pi3 pdT
abbrev pi4:=A 0 p2 pK
abbrev pom:=D 0 paD pV
abbrev pfY:=A 1 pH pom
abbrev pon:=A 1 pi4 pfY
abbrev poo:=A 0 pon pbn
abbrev pi5:=A 1 pek pom
abbrev pop:=B 1 p0 pi5
abbrev pdU:=A 0 pop pad
abbrev pi6:=A 1 poo pdU
abbrev poq:=C 0 pcj pcz
abbrev pi7:=let i:=H 0 pP pbP;let j:=D 1 poq poq;A 2 i j
abbrev por:=A 2 pi6 pi7
abbrev pi8:=A 0 pcs pdx
abbrev pdV:=A 1 pcv pi8
abbrev pos:=H 0 p5 p5
abbrev pot:=C 0 pbo pbo
abbrev pou:=D 0 pfM pot
abbrev pi9:=A 0 pos pou
abbrev pov:=let i:=A 0 peF pcm;let j:=A 0 pbD i;let k:=A 0 pfa j;let l:=A 0 pfF k;let m:=A 0 l pi9;A 5 m piI
abbrev pfZ:=C 0 paJ paJ
abbrev pow:=F 0 pap pap
abbrev pja:=D 0 pV pbW
abbrev pox:=let i:=F 0 pja pfh;D 0 pow i
abbrev pf0:=C 0 pfZ pox
abbrev poy:=let i:=C 0 pcy pcy;A 1 i pfP
abbrev pdW:=A 1 pf0 poy
abbrev pf1:=A 1 pcA pdW
abbrev pdX:=O 0 piA pch
abbrev poz:=A 0 pa3 pg5
abbrev pdY:=let i:=A 1 poz pmJ;let j:=A 1 pfa i;A 1 pdX j
abbrev pjb:=D 0 pfc pmT
abbrev pjc:=let i:=F 0 pb9 pmw;let j:=L 0 pbw pc6;G 0 i j
abbrev poA:=D 0 pjc pjc
abbrev pjd:=let i:=A 2 pdY pij;let j:=D 0 poA pjb;let k:=B 0 pjb j;B 0 i k
abbrev pw9:=let i:=J 1 pwW (N 1 0 4 150 (U pn9));let j:=I 0 i (N 1 6 0 150 (U poe));let k:=K 3 pwP j;let l:=A 0 pfR pi0;let m:=B 0 l pfS;let n:=A 5 m poi;let o:=J 5 k (N 1 0 9 142 (U n));let p:=J 4 pw8 (N 1 0 9 159 (U pol));let q:=K 10 o p;let r:=A 2 por pdV;let s:=A 5 r pov;let t:=A 3 pf1 pf1;let u:=A 3 t pjd;let v:=C 9 s u;J 20 q (N 1 0 19 142 v)
lemma pxa:M 2 4 1 0 0 1 2 1 0 0 177:=R (by decide)
lemma pxb:M 2 4 1 0 2 0 2 1 0 0 178:=R (by decide)
lemma pxc:M 1 2 2 0 0 0 0 1 0 0 179:=P (by decide)
lemma pxd:M 1 2 2 0 0 0 0 1 0 0 181:=P (by decide)
lemma pxe:M 2 4 1 0 2 0 2 1 0 0 183:=R (by decide)
lemma pxf:M 2 4 1 1 0 0 1 1 0 0 184:=R (by decide)
lemma pxg:M 2 4 1 0 2 0 2 1 0 0 185:=R (by decide)
abbrev poB:=A 1 pcl pdB
abbrev poC:=B 2 phY poB
abbrev pxh:=let i:=K 0 pxa pxb;let j:=I 0 pxc (N 1 1 0 179 pe);let k:=J 0 j (N 1 0 2 179 (U (V pb)));let l:=K 0 i k;let m:=I 0 l (N 1 2 0 177 (U pl));let n:=I 0 pxd (N 1 1 0 181 pe);let o:=J 0 n (N 1 0 2 181 (U (V pb)));let p:=K 0 pxf pxg;let q:=K 1 pxe p;let r:=K 1 o q;let s:=I 0 r (N 1 2 0 181 (U py));let t:=K 1 m s;J 2 t (N 1 0 4 177 (U poC))
abbrev pje:=G 0 pde pas
abbrev pjf:=L 0 pN pa0
abbrev pcH:=let i:=L 0 pje pey;let j:=O 0 i pjf;A 0 j pnY
lemma pxi:M 1 2 2 0 0 0 0 1 0 0 186:=P (by decide)
lemma pxj:M 1 2 2 0 0 0 0 1 0 0 188:=P (by decide)
lemma pxk:M 1 2 2 0 0 0 0 1 0 0 190:=P (by decide)
lemma pxl:M 1 2 3 0 0 0 0 1 0 0 192:=P (by decide)
abbrev pae:=A 0 p8 pam
abbrev pbS:=B 0 pbn phM
abbrev pxm:=let i:=I 0 pxi (N 1 1 0 186 pb);let j:=I 0 pxj (N 1 1 0 188 pb);let k:=K 0 i j;let l:=J 0 k (N 1 0 2 186 (U px));let m:=I 0 l (N 1 3 0 186 (U pj));let n:=I 0 pxk (N 1 1 0 190 pb);let o:=J 0 n (N 1 0 2 190 (U (V pd)));let p:=I 0 pxl (N 1 1 0 192 pd);let q:=J 0 p (N 1 0 2 192 (U (V pF)));let r:=K 0 o q;let s:=I 0 r (N 1 3 0 190 (U pae));let t:=K 0 m s;J 0 t (N 1 0 4 186 (U pbS))
abbrev pbq:=A 0 pam pam
abbrev poD:=C 0 pbq ph2
abbrev pjg:=B 0 pdF pl8
abbrev poE:=let i:=F 0 p8 pcU;let j:=H 0 i pnU;let k:=D 0 poD pjg;G 0 j k
abbrev pjh:=C 0 pbB pbq
abbrev poF:=C 1 paM pjh
abbrev poG:=B 0 po pf
abbrev poH:=E 0 poG par
abbrev poI:=D 0 pdK pdK
abbrev pji:=A 0 par poI
abbrev poJ:=let i:=B 0 poH pji;D 0 poF i
abbrev pjj:=let i:=A 0 pds pdl;E 1 i poJ
abbrev poK:=F 0 py py
abbrev pdZ:=G 0 pmh peZ
abbrev poL:=let i:=C 0 pg4 ph2;let j:=H 0 poK i;let k:=L 0 pbo par;let l:=A 0 pdZ pdZ;let m:=O 0 k l;let n:=G 0 j m;B 0 pjb n
abbrev pjk:=B 0 pjj poL
lemma pxn:M 2 4 1 0 0 1 2 1 0 0 195:=R (by decide)
lemma pxo:M 2 4 1 0 2 0 2 1 0 0 196:=R (by decide)
lemma pxp:M 1 2 2 0 0 0 0 1 0 0 197:=P (by decide)
lemma pxq:M 1 2 2 0 0 0 0 1 0 0 199:=P (by decide)
lemma pxr:M 2 4 1 0 2 0 2 1 0 0 201:=R (by decide)
lemma pxs:M 2 4 1 0 0 1 2 1 0 0 202:=R (by decide)
lemma pxt:M 2 4 1 0 2 0 2 1 0 0 203:=R (by decide)
abbrev pxu:=let i:=K 0 pxn pxo;let j:=I 0 pxp (N 1 1 0 197 pe);let k:=J 0 j (N 1 0 2 197 (U (V pb)));let l:=K 0 i k;let m:=I 0 l (N 1 2 0 195 (U pl));let n:=I 0 pxq (N 1 1 0 199 pe);let o:=J 0 n (N 1 0 2 199 (U (V pb)));let p:=K 0 pxs pxt;let q:=K 0 pxr p;let r:=K 0 o q;let s:=I 0 r (N 1 2 0 199 (U pL));let t:=K 0 m s;J 3 t (N 1 0 4 195 (U pfV))
lemma pxv:M 1 2 2 0 0 0 0 1 0 0 204:=P (by decide)
lemma pxw:M 1 2 2 0 0 0 0 1 0 0 206:=P (by decide)
lemma pxx:M 1 2 2 0 0 0 0 1 0 0 208:=P (by decide)
lemma pxy:M 1 2 3 0 0 0 0 1 0 0 210:=P (by decide)
abbrev pxz:=let i:=I 0 pxv (N 1 1 0 204 pb);let j:=I 0 pxw (N 1 1 0 206 pb);let k:=K 0 i j;let l:=J 0 k (N 1 0 2 204 (U px));let m:=I 0 l (N 1 3 0 204 (U pj));let n:=I 0 pxx (N 1 1 0 208 pb);let o:=J 0 n (N 1 0 2 208 (U (V pd)));let p:=I 0 pxy (N 1 1 0 210 pd);let q:=J 0 p (N 1 0 2 210 (U (V pF)));let r:=K 0 o q;let s:=I 0 r (N 1 3 0 208 (U pae));let t:=K 0 m s;J 0 t (N 1 0 4 204 (U pbS))
abbrev poM:=F 0 ph py
abbrev pf2:=O 0 poM pjf
abbrev pf3:=let i:=E 0 plW peQ;let j:=B 2 pad i;A 2 pif j
abbrev poN:=C 0 p9 p9
abbrev pjl:=A 0 peI py
abbrev poO:=let i:=C 0 poN pox;let j:=A 0 pe3 pe3;let k:=A 0 pjl j;let l:=A 1 pfM k;A 1 i l
abbrev pjm:=A 1 pf3 poO
abbrev pjn:=B 0 pbb pG
abbrev poP:=A 0 pcD pjn
abbrev poQ:=let i:=C 0 pjn pjn;let j:=C 0 pcD pcD;D 0 i j
abbrev pxA:=let i:=I 0 pxh (N 1 6 0 177 (U pcH));let j:=I 0 pxm (N 1 7 0 186 poE);let k:=K 0 i j;let l:=J 1 k (N 1 0 9 177 (U pjk));let m:=I 0 pxu (N 1 6 0 195 (U pcH));let n:=F 0 pj pae;let o:=O 0 n piO;let p:=G 0 o pf2;let q:=I 0 pxz (N 1 7 0 204 p);let r:=K 0 m q;let s:=E 0 poP poQ;let t:=A 0 pjm s;let u:=J 5 r (N 1 0 9 195 (U t));K 8 l u
abbrev pbr:=let i:=C 0 pcQ pdm;B 1 i pmk
abbrev pd0:=A 0 pbr pcC
abbrev poR:=A 1 pz pz
abbrev pcI:=B 0 pcp pdG
abbrev pjo:=let i:=X 4 0 0 pcI (V pcI);E 0 ph3 i
abbrev poS:=let i:=A 2 pd0 poR;B 0 i pjo
abbrev poT:=A 3 poS poS
lemma pxB:M 1 2 2 0 0 0 0 1 0 0 213:=P (by decide)
lemma pxC:M 1 2 2 0 0 0 0 1 0 0 215:=P (by decide)
lemma pxD:M 1 2 2 0 0 0 0 1 0 0 217:=P (by decide)
lemma pxE:M 1 2 3 0 0 0 0 1 0 0 219:=P (by decide)
abbrev pxF:=let i:=I 0 pxB (N 1 1 0 213 pb);let j:=I 0 pxC (N 1 1 0 215 pb);let k:=K 0 i j;let l:=J 0 k (N 1 0 2 213 (U pv));let m:=I 0 l (N 1 3 0 213 pbG);let n:=I 0 pxD (N 1 1 0 217 pb);let o:=J 0 n (N 1 0 2 217 (U (V paq)));let p:=I 0 o (N 1 3 0 217 (V (U pn)));let q:=I 0 pxE (N 1 1 0 219 pd);let r:=J 0 q (N 1 0 2 219 (U pu));let s:=I 0 r (N 1 3 0 219 (V pbi));let t:=K 0 p s;K 0 m t
lemma pxG:M 1 3 3 0 3 0 0 1 0 0 222:=P (by decide)
lemma pxH:M 1 2 3 0 0 0 0 1 0 0 225:=P (by decide)
lemma pxI:M 1 2 3 0 0 0 0 1 0 0 228:=P (by decide)
abbrev pxJ:=let i:=J 3 pxF (N 1 0 4 213 (U pbN));let j:=I 0 i (N 1 6 0 213 (U pdE));let k:=I 0 pxG (N 1 1 0 222 pt);let l:=I 0 k (N 1 3 0 222 (U pr));let m:=J 0 l (N 1 0 3 222 (U (V (U pdh))));let n:=I 0 pxH (N 1 1 0 225 pd);let o:=J 0 n (N 1 0 2 225 (U pu));let p:=I 0 pxI (N 1 1 0 228 pd);let q:=J 0 p (N 1 0 2 228 (U pu));let r:=K 0 o q;let s:=I 0 r (N 1 3 0 225 pfB);let t:=J 0 s (N 1 0 4 225 (U pdt));let u:=K 0 m t;let v:=I 0 u (N 1 6 0 222 (U pfC));K 0 j v
lemma pxK:M 1 2 2 0 0 0 0 1 0 0 231:=P (by decide)
lemma pxL:M 1 2 2 0 0 0 0 1 0 0 233:=P (by decide)
lemma pxM:M 1 2 2 0 0 0 0 1 0 0 235:=P (by decide)
lemma pxN:M 1 2 3 0 0 0 0 1 0 0 237:=P (by decide)
abbrev pxO:=let i:=I 0 pxK (N 1 1 0 231 pb);let j:=I 0 pxL (N 1 1 0 233 pb);let k:=K 0 i j;let l:=J 0 k (N 1 0 2 231 (U pv));let m:=I 0 l (N 1 3 0 231 pbG);let n:=I 0 pxM (N 1 1 0 235 pb);let o:=J 0 n (N 1 0 2 235 (U (V paq)));let p:=I 0 o (N 1 3 0 235 (V (U pn)));let q:=I 0 pxN (N 1 1 0 237 pd);let r:=J 0 q (N 1 0 2 237 (U pu));let s:=I 0 r (N 1 3 0 237 (V pbi));let t:=K 0 p s;K 0 m t
lemma pxP:M 1 3 3 0 3 0 0 1 0 0 240:=P (by decide)
lemma pxQ:M 1 2 3 0 0 0 0 1 0 0 243:=P (by decide)
lemma pxR:M 1 2 3 0 0 0 0 1 0 0 246:=P (by decide)
abbrev pxS:=let i:=J 3 pxO (N 1 0 4 231 (U pbN));let j:=I 0 i (N 1 6 0 231 (U pdE));let k:=I 0 pxP (N 1 1 0 240 pt);let l:=I 0 k (N 1 3 0 240 (U pr));let m:=J 0 l (N 1 0 3 240 (U (V (U pdh))));let n:=I 0 pxQ (N 1 1 0 243 pd);let o:=J 0 n (N 1 0 2 243 (U pu));let p:=I 0 pxR (N 1 1 0 246 pd);let q:=J 0 p (N 1 0 2 246 (U pu));let r:=K 0 o q;let s:=I 0 r (N 1 3 0 243 pfB);let t:=J 0 s (N 1 0 4 243 (U pdt));let u:=K 0 m t;let v:=I 0 u (N 1 6 0 240 (U pfC));K 0 j v
lemma pxT:M 2 4 1 0 0 1 2 1 0 0 249:=R (by decide)
lemma pxU:M 2 4 1 0 2 0 2 1 0 0 250:=R (by decide)
lemma pxV:M 1 2 2 0 0 0 0 1 0 0 251:=P (by decide)
lemma pxW:M 1 2 2 0 0 0 0 1 0 0 253:=P (by decide)
lemma pxX:M 1 2 3 0 0 0 0 1 0 0 255:=P (by decide)
abbrev poU:=B 2 pmt piy
abbrev pxY:=let i:=K 0 pxT pxU;let j:=I 0 pxV (N 1 1 0 251 pe);let k:=J 0 j (N 1 0 2 251 (U (V pb)));let l:=K 0 i k;let m:=I 0 l (N 1 2 0 249 (U pl));let n:=I 0 pxW (N 1 1 0 253 pb);let o:=J 0 n (N 1 0 2 253 (U (V pd)));let p:=I 0 pxX (N 1 1 0 255 pc);let q:=J 0 p (N 1 0 2 255 (U pah));let r:=K 0 o q;let s:=I 0 r (N 1 3 0 253 plG);let t:=K 0 m s;J 3 t (N 1 0 4 249 (U poU))
lemma poV:Aug 1 4 7 0 16 3 0:=matrix_leaf (by decide)
abbrev pjp:=E 0 poV pdX
lemma pxZ:M 1 2 2 0 0 0 0 1 0 0 258:=P (by decide)
lemma px0:M 1 2 2 0 0 0 0 1 0 0 260:=P (by decide)
lemma px1:M 2 4 1 0 0 1 2 1 0 0 262:=R (by decide)
lemma px2:M 2 4 1 0 2 0 2 1 0 0 263:=R (by decide)
lemma px3:M 2 4 1 0 2 0 2 1 0 0 264:=R (by decide)
lemma px4:M 2 4 1 0 0 1 2 1 0 0 265:=R (by decide)
lemma px5:M 2 4 1 0 2 0 2 1 0 0 266:=R (by decide)
abbrev poW:=B 0 pc5 pl9
abbrev px6:=let i:=I 0 pxZ (N 1 1 0 258 (V pe));let j:=J 1 i (N 1 0 2 258 pag);let k:=I 0 px0 (N 1 1 0 260 pe);let l:=J 0 k (N 1 0 2 260 (U (V pb)));let m:=K 0 j l;let n:=I 0 m (N 1 2 0 258 (U p9));let o:=K 0 px1 px2;let p:=K 0 px4 px5;let q:=K 0 px3 p;let r:=K 0 o q;let s:=I 1 r (N 1 2 0 262 (U phS));let t:=K 1 n s;J 1 t (N 1 0 4 258 (U poW))
abbrev pbT:=A 1 pq pmC
abbrev pf4:=A 1 paF pbT
abbrev pbU:=B 0 pf4 phb
abbrev pd1:=A 1 pbU pbU
abbrev pjq:=B 0 pD p3
abbrev poX:=B 0 pcl pcb
abbrev pf5:=B 1 pjq poX
abbrev poY:=let i:=A 2 pR pnr;B 0 i pN
abbrev pd2:=B 0 poY phE
abbrev poZ:=let i:=A 1 pf5 pf5;let j:=A 2 pd1 i;let k:=A 2 pd2 pd2;let l:=A 0 k pft;A 4 j l
lemma px7:M 2 4 1 0 0 1 2 1 0 0 267:=R (by decide)
lemma px8:M 2 4 1 0 2 0 2 1 0 0 268:=R (by decide)
lemma px9:M 1 2 2 0 0 0 0 1 0 0 269:=P (by decide)
lemma pya:M 1 2 2 0 0 0 0 1 0 0 271:=P (by decide)
lemma pyb:M 2 4 1 0 2 0 2 1 0 0 273:=R (by decide)
lemma pyc:M 2 4 1 0 0 1 2 1 0 0 274:=R (by decide)
lemma pyd:M 2 4 1 0 2 0 2 1 0 0 275:=R (by decide)
abbrev pye:=let i:=K 0 px7 px8;let j:=I 0 px9 (N 1 1 0 269 pe);let k:=J 0 j (N 1 0 2 269 (U (V pb)));let l:=K 0 i k;let m:=I 0 l (N 1 2 0 267 (U pl));let n:=I 0 pya (N 1 1 0 271 pe);let o:=J 0 n (N 1 0 2 271 (U (V pb)));let p:=K 0 pyc pyd;let q:=K 0 pyb p;let r:=K 0 o q;let s:=I 0 r (N 1 2 0 271 (U pL));let t:=K 0 m s;J 3 t (N 1 0 4 267 (U pfV))
lemma pyf:M 1 4 4 0 8 0 0 1 0 0 276:=P (by decide)
lemma pyg:M 1 2 2 0 0 0 0 1 0 0 280:=P (by decide)
lemma pyh:M 1 2 3 0 0 0 0 1 0 0 282:=P (by decide)
abbrev pyi:=let i:=I 0 pye (N 1 6 0 267 (U pdS));let j:=I 0 pyf (N 1 1 0 276 pf);let k:=I 0 j (N 1 3 0 276 (U (V ph)));let l:=I 0 pyg (N 1 1 0 280 pb);let m:=J 0 l (N 1 0 2 280 (U (V pd)));let n:=I 0 pyh (N 1 1 0 282 pd);let o:=J 0 n (N 1 0 2 282 (U (V pF)));let p:=K 0 m o;let q:=I 1 p (N 1 3 0 280 (U pM));let r:=K 1 k q;let s:=J 1 r (N 1 0 4 276 (U p4));let t:=I 1 s (N 1 7 0 276 pdw);K 3 i t
abbrev pf6:=let i:=A 1 peK pY;B 0 i phb
abbrev po0:=A 1 pf6 pbm
abbrev po1:=A 3 po0 pnQ
abbrev pcJ:=B 1 pbH pc0
abbrev po2:=C 0 pcR pdd
abbrev po3:=let i:=B 1 pe5 pll;let j:=D 1 po2 i;B 1 pcB j
abbrev pf7:=A 1 pcJ po3
abbrev pjr:=A 0 pbZ plQ
abbrev po4:=B 0 pg0 pjr
abbrev pf8:=B 1 pbe po4
abbrev po5:=A 0 phh pc3
abbrev po6:=let i:=O 0 peR pZ;A 0 i po5
abbrev po7:=let i:=B 1 pdA po6;A 1 pf8 i
abbrev po8:=A 2 pf7 po7
abbrev pf9:=let i:=A 0 pay pdg;B 0 pad i
abbrev po9:=let i:=A 0 pdf phL;B 0 pbn i
abbrev pjs:=A 0 pf9 po9
abbrev ppa:=let i:=C 0 pfk pbV;B 2 i pdR
abbrev pjt:=A 3 pfX ppa
abbrev pd3:=A 4 pjs pjt
abbrev pju:=H 1 pet peR
abbrev ppb:=B 0 pju po5
abbrev pd4:=let i:=E 0 plS pcb;B 1 pcF i
abbrev pjv:=let i:=B 1 pib ppb;A 1 i pd4
abbrev ppc:=E 0 pcg paa
abbrev ppd:=let i:=B 1 ppc piQ;A 1 i pcs
abbrev pjw:=A 1 pdQ pi8
abbrev pyj:=let i:=F 0 pH pmz;let j:=O 0 i pjp;let k:=L 0 pab pa9;let l:=O 0 k pdO;let m:=G 0 j l;let n:=I 0 pxY (N 1 6 0 249 (U m));let o:=I 0 px6 (N 1 6 0 258 (U poe));let p:=K 3 n o;let q:=J 8 p (N 1 0 9 249 (U poZ));let r:=A 1 po1 pfQ;let s:=J 7 pyi (N 1 0 9 267 (U r));let t:=K 13 q s;let u:=A 4 po8 pd3;let v:=A 8 u poZ;let w:=A 3 pjv ppd;let x:=A 1 w pjw;let y:=A 4 x pol;let z:=C 11 v y;J 27 t (N 1 0 19 249 z)
abbrev pyk:=let i:=J 6 pwe (N 1 0 9 88 (U pih));let j:=K 9 pv7 i;let k:=A 5 pfJ pfJ;let l:=A 5 piM piM;let m:=C 10 k l;let n:=J 20 j (N 1 0 19 71 m);let o:=K 37 n pwK;let p:=K 75 pvX o;let q:=C 6 poT poT;let r:=J 12 pxA (N 1 0 19 177 q);let s:=K 24 pw9 r;let t:=J 3 pxJ (N 1 0 9 213 (U pdH));let u:=J 3 pxS (N 1 0 9 231 (U pdH));let v:=K 6 t u;let w:=J 12 v (N 1 0 19 213 pnF);let x:=K 54 w pyj;let y:=K 78 s x;K 142 p y
lemma pyl:M 1 2 2 0 0 0 0 0 0 0 0:=P (by decide)
lemma pym:M 2 2 1 0 0 0 2 0 1 0 0:=R (by decide)
lemma pyn:M 2 2 1 0 0 0 2 0 1 0 1:=R (by decide)
lemma pyo:M 2 2 1 0 0 0 2 0 3 0 0:=R (by decide)
lemma pyp:M 2 2 1 0 0 0 2 0 3 0 1:=R (by decide)
lemma pyq:M 1 2 2 0 2 0 0 0 5 0 0:=P (by decide)
lemma pyr:M 1 2 2 0 2 0 0 0 6 0 0:=P (by decide)
abbrev pjx:=E 0 pT pl
abbrev pys:=let i:=K 0 pym pyn;let j:=I 0 pyl i;let k:=K 0 j (N 0 0 0 2 (U (V pg)));let l:=J 1 k (N 0 0 2 0 (U pa2));let m:=K 0 pyo pyp;let n:=K 0 m (N 0 3 0 2 (U pa));let o:=J 0 n (N 0 3 2 0 (U pi));let p:=I 0 pyq pyr;let q:=K 0 p (N 0 5 0 2 (V (U pa)));let r:=J 0 q (N 0 5 2 0 pp);let s:=I 0 o r;let t:=I 0 l s;K 0 t (N 0 0 0 4 (U (V pjx)))
lemma pyt:M 3 2 1 0 0 0 3 0 7 0 0:=R (by decide)
lemma pyu:M 3 2 1 0 0 0 3 0 7 0 1:=R (by decide)
lemma pyv:M 2 2 1 0 0 0 2 0 10 0 0:=R (by decide)
lemma pyw:M 2 2 1 0 0 0 2 0 10 0 1:=R (by decide)
lemma pyx:M 2 2 1 0 0 0 2 0 12 0 0:=R (by decide)
lemma pyy:M 2 2 1 0 0 0 2 0 12 0 1:=R (by decide)
abbrev pyz:=let i:=K 0 pyt pyu;let j:=K 0 i (N 0 7 0 2 (U (V pc)));let k:=J 0 j (N 0 7 2 0 (U p2));let l:=K 0 pyv pyw;let m:=K 0 l (N 0 10 0 2 (U pa));let n:=J 0 m (N 0 10 2 0 pU);let o:=K 0 pyx pyy;let p:=K 0 o (N 0 12 0 2 pa);let q:=J 0 p (N 0 12 2 0 pp);let r:=I 0 n q;let s:=I 0 k r;let t:=K 0 s (N 0 7 0 4 (U (V pat)));J 1 t (N 0 7 4 0 (U pbr))
abbrev ppe:=B 0 pfk py
abbrev pjy:=G 0 pb9 pdf
abbrev ppf:=Z 5 1 0 (U (V (U pju))) (V pjy)
abbrev ppg:=let i:=G 0 pbJ pbJ;let j:=A 0 pdo i;let k:=C 1 j ppe;let l:=B 1 pnb ppf;D 1 k l
abbrev pjz:=A 0 pib pi1
abbrev pjA:=A 0 pfr pfy
abbrev pph:=A 1 pjz pjA
abbrev ppi:=let i:=E 0 plS peD;B 1 pfy i
abbrev ppj:=B 1 pi1 ppb
abbrev ppk:=A 1 ppi ppj
lemma pyA:M 1 2 4 0 2 2 0 0 14 0 0:=P (by decide)
lemma pyB:M 2 2 1 0 0 0 2 0 15 0 0:=R (by decide)
lemma pyC:M 2 2 1 0 0 0 2 0 15 0 1:=R (by decide)
lemma pyD:M 2 2 1 0 0 0 2 0 17 0 0:=R (by decide)
lemma pyE:M 2 2 1 0 0 0 2 0 17 0 1:=R (by decide)
lemma pyF:M 1 2 2 0 2 0 0 0 19 0 0:=P (by decide)
lemma pyG:M 1 2 2 0 2 0 0 0 20 0 0:=P (by decide)
abbrev pyH:=let i:=K 0 pyB pyC;let j:=K 0 i (N 0 15 0 2 (U pa));let k:=I 0 pyA j;let l:=J 0 k (N 0 14 2 0 (U pR));let m:=K 0 pyD pyE;let n:=K 0 m (N 0 17 0 2 (U pa));let o:=J 0 n (N 0 17 2 0 (U pi));let p:=I 0 pyF pyG;let q:=K 0 p (N 0 19 0 2 (V (U pa)));let r:=J 0 q (N 0 19 2 0 pp);let s:=I 0 o r;let t:=I 0 l s;K 0 t (N 0 14 0 4 (U (V phA)))
abbrev ppl:=L 0 paq pF
abbrev ppm:=D 0 ppl pa3
abbrev pjB:=let i:=B 0 pcV phx;let j:=A 0 ppm pht;B 0 i j
lemma pyI:M 2 2 1 0 0 0 2 0 21 0 0:=R (by decide)
lemma pyJ:M 2 2 1 0 0 0 2 0 21 0 1:=R (by decide)
lemma pyK:M 2 2 1 0 0 0 2 0 23 0 0:=R (by decide)
lemma pyL:M 2 2 1 0 0 0 2 0 23 0 1:=R (by decide)
lemma pyM:M 2 2 1 0 0 0 2 0 25 0 0:=R (by decide)
lemma pyN:M 2 2 1 0 0 0 2 0 25 0 1:=R (by decide)
lemma pyO:M 2 2 1 0 0 0 2 0 27 0 0:=R (by decide)
lemma pyP:M 2 2 1 0 0 0 2 0 27 0 1:=R (by decide)
abbrev pyQ:=let i:=K 0 pyI pyJ;let j:=J 0 i (N 0 21 2 0 (U pa));let k:=K 0 pyK pyL;let l:=J 0 k (N 0 23 2 0 (U pa));let m:=I 0 j l;let n:=K 0 m (N 0 21 0 2 (V (U pf)));let o:=K 0 n (N 0 21 0 4 (U pbI));let p:=K 0 pyM pyN;let q:=J 0 p (N 0 25 2 0 (U pa));let r:=K 0 pyO pyP;let s:=J 0 r (N 0 27 2 0 (U pa));let t:=I 0 q s;let u:=K 0 t (N 0 25 0 2 (V (U pf)));let v:=K 0 u (N 0 25 0 4 (U pbI));I 0 o v
abbrev ppn:=C 0 pab pab
abbrev pjC:=E 0 pg7 pac
abbrev ppo:=C 1 pjC pl1
abbrev pga:=B 0 paD pW
abbrev pgb:=A 0 pmr pce
abbrev ppp:=let i:=C 0 pbj pfb;let j:=A 0 peS phm;let k:=B 0 pgb j;let l:=D 0 i k;G 0 pob l
abbrev pcK:=A 0 pbA pg6
abbrev pjD:=let i:=A 0 pi4 pcK;A 0 pfo i
abbrev ppq:=F 0 paf pac
abbrev ppr:=H 1 pbu pbu
abbrev pjE:=let i:=X 2 0 2 pbA (V ppr);let j:=F 2 pac i;H 2 ppq j
abbrev pps:=Z 2 1 0 (U (V (U pbO))) (V (U paf))
abbrev ppt:=A 0 pdo pdo
abbrev ppu:=C 0 pcz pcz
abbrev ppv:=let i:=C 0 pps ppt;D 0 i ppu
abbrev ppw:=A 0 paF p3
abbrev pd5:=B 1 ppw pe1
abbrev pjF:=B 0 paQ pcP
abbrev ppx:=D 0 pdm pjF
abbrev ppy:=A 0 pay ppx
abbrev pjG:=let i:=B 0 pfy ppy;A 0 pd5 i
abbrev pjH:=A 2 pcE pfT
abbrev pyR:=let i:=J 1 pyH (N 0 14 4 0 (U pjB));let j:=C 1 pbh pbh;let k:=D 2 ppn j;let l:=J 2 pyQ (N 0 21 4 0 (U k));let m:=I 2 i l;let n:=A 1 pga pga;let o:=B 2 n pfU;let p:=D 4 ppo o;let q:=B 0 p ppp;let r:=K 6 m (N 0 14 0 8 (U (V q)));let s:=C 1 pcW pga;let t:=B 0 s peH;let u:=A 1 t pjD;let v:=Z 8 2 1 (U (V (U pjE))) (V (U ppv));let w:=A 3 u v;let x:=A 2 pjG pjH;let y:=A 3 w x;J 9 r (N 0 14 9 0 (U y))
abbrev ppz:=B 1 pn paS
abbrev pjI:=D 1 pmn ppz
abbrev ppA:=let i:=C 1 pp pbF;let j:=B 1 pbs paS;D 2 i j
abbrev ppB:=Z 4 0 0 (U pax) pax
abbrev ppC:=H 0 pa1 ppB
abbrev pgc:=let i:=B 1 paF paL;let j:=C 1 pcn i;D 1 j pbm
abbrev pgd:=E 0 pT ph
abbrev ppD:=let i:=B 1 pak pM;C 1 pgd i
abbrev pcL:=D 1 ppD p4
abbrev pjJ:=let i:=B 0 pfk pab;B 0 i peH
abbrev ppE:=A 1 pbL pjJ
abbrev ppF:=A 2 pf6 pf6
abbrev pjK:=B 0 pju pjy
abbrev ppG:=B 1 pdz pjK
abbrev ppH:=let i:=B 0 peL p3;B 0 i peH
abbrev ppI:=A 0 ppG ppH
abbrev ppJ:=A 1 ppF ppI
abbrev pyS:=let i:=L 1 pM pjI;let j:=B 0 ppA pcb;let k:=D 3 i j;let l:=C 0 pa1 ppC;let m:=B 0 pc9 plY;let n:=D 0 l m;let o:=A 0 poj n;let p:=B 0 k o;let q:=A 2 pgc pcL;let r:=C 4 p q;let s:=A 4 ppE pf3;let t:=A 5 s ppJ;A 11 r t
abbrev ppK:=E 0 phO paJ
abbrev ppL:=let i:=A 0 ph0 paG;let j:=C 0 phS i;C 1 pdM j
abbrev pge:=A 1 pgc piD
abbrev pyT:=let i:=B 1 peL pi5;let j:=C 1 ppK i;let k:=B 1 pcq pjK;let l:=D 2 j k;let m:=D 1 ppL pbK;let n:=A 2 l m;let o:=C 3 n pge;let p:=A 0 pcK pcK;let q:=B 0 p pcr;let r:=A 0 pf8 q;let s:=A 1 pjs r;let t:=A 1 po1 s;A 7 o t
abbrev pjL:=A 1 pd5 pd5
abbrev ppM:=A 0 pc5 pmu
abbrev ppN:=let i:=A 0 paF paF;A 0 pff i
abbrev ppO:=A 0 ppM ppN
abbrev ppP:=A 0 p3 p3
abbrev pjM:=D 0 pfl ppP
abbrev pjN:=C 0 pen pab
abbrev pjO:=D 0 pjN piG
abbrev ppQ:=A 0 pcJ pf9
abbrev pyU:=let i:=B 0 pna pbk;let j:=A 0 pjA i;let k:=A 1 pi6 j;let l:=A 2 pjL pn3;let m:=A 4 k l;let n:=A 1 pjM pjO;let o:=B 2 ppO n;let p:=B 1 paV pbT;let q:=B 0 p plV;let r:=A 1 pbU q;let s:=A 1 r ppQ;let t:=A 3 o s;A 6 m t
abbrev ppR:=A 1 pjO pjO
abbrev pgf:=A 0 pcq pdz
abbrev pjP:=B 1 pa8 pbh
abbrev ppS:=A 0 pjP pcF
abbrev pjQ:=A 1 pgf ppS
abbrev ppT:=B 0 pdp phE
abbrev pjR:=C 0 pbh pD
abbrev ppU:=let i:=A 0 paa paa;B 0 pjR i
abbrev ppV:=A 1 ppU pcs
abbrev pjS:=Z 2 1 0 (U (V (U pbO))) (V (U pbI))
abbrev ppW:=C 0 pjS pbo
abbrev pjT:=C 0 pa7 pae
abbrev pyV:=let i:=A 1 pcx pcx;let j:=C 2 pls i;let k:=A 0 pay pay;let l:=C 0 plq k;let m:=D 1 j l;let n:=C 1 pfY pfY;let o:=C 2 pjT n;let p:=A 0 pjS pcz;let q:=L 0 pk pm;let r:=C 0 paD pQ;let s:=O 1 q r;let t:=D 0 plx plx;let u:=A 0 t ply;let v:=B 0 s u;let w:=B 1 p v;let x:=D 2 o w;A 4 m x
abbrev ppX:=A 1 paE pfm
abbrev pjU:=B 1 ppX pc0
abbrev pjV:=let i:=O 1 pcQ pgZ;let j:=B 0 i pjr;B 1 pjN j
abbrev ppY:=let i:=B 0 pbV pa7;B 0 i plV
abbrev pgg:=A 1 pbK pbK
abbrev pyW:=let i:=A 1 plF pbh;let j:=B 0 i pbk;let k:=A 1 j pbU;let l:=Z 8 1 0 (U (V (U pg0))) (V pjr);let m:=B 1 pjR l;let n:=A 0 pM peW;let o:=B 1 n pdP;let p:=A 2 m o;let q:=A 4 k p;let r:=A 1 pjU pd5;let s:=A 4 r pjt;let t:=A 7 q s;let u:=A 2 pjV pjV;let v:=A 4 ppF u;let w:=A 0 pbL ppY;let x:=A 2 w pgg;let y:=A 3 v x;A 11 t y
abbrev pyX:=let i:=A 2 pfE ppR;let j:=A 4 i pd3;let k:=B 2 pjQ ppR;let l:=A 0 pc3 peN;let m:=B 0 pme l;let n:=A 0 ppT m;let o:=A 2 n ppV;let p:=A 2 k o;let q:=A 6 j p;let r:=A 13 pyU q;let s:=C 0 pe0 pel;let t:=A 1 pfW pmc;let u:=A 1 s t;let v:=B 0 pbo ppt;let w:=D 0 ppW v;let x:=Z 8 2 1 (U (V (U pjE))) (V (U w));let y:=A 3 u x;let z:=B 7 y pyV;let q18:=A 3 pjv pjv;let q19:=A 5 q18 ppJ;let q20:=A 11 z q19;let q21:=A 25 q20 pyW;A 48 r q21
abbrev pyY:=let i:=A 2 pdp poY;let j:=J 2 pys (N 0 0 4 0 (U i));let k:=I 1 j pyz;let l:=A 2 ppg ppg;let m:=K 4 k (N 0 0 0 8 (U (V l)));let n:=A 2 pph pph;let o:=A 2 ppk ppk;let p:=A 4 n o;let q:=J 8 m (N 0 0 9 0 (U p));let r:=I 18 q pyR;let s:=A 16 pyS pyT;let t:=K 36 r (N 0 0 0 17 (U (V (U s))));J 74 t (N 0 0 19 0 (U pyX))
lemma pyZ:M 1 2 4 0 2 2 0 0 29 0 0:=P (by decide)
lemma py0:M 2 2 1 0 0 0 2 0 30 0 0:=R (by decide)
lemma py1:M 2 2 1 0 0 0 2 0 30 0 1:=R (by decide)
lemma py2:M 2 2 1 0 0 0 2 0 32 0 0:=R (by decide)
lemma py3:M 2 2 1 0 0 0 2 0 32 0 1:=R (by decide)
lemma py4:M 2 2 1 0 0 0 2 0 34 0 0:=R (by decide)
lemma py5:M 2 2 1 0 0 0 2 0 34 0 1:=R (by decide)
abbrev py6:=let i:=K 0 py0 py1;let j:=K 1 i (N 0 30 0 2 (U pag));let k:=I 1 pyZ j;let l:=J 0 k (N 0 29 2 0 (U pV));let m:=K 0 py2 py3;let n:=K 0 m (N 0 32 0 2 pk);let o:=J 0 n (N 0 32 2 0 (U po));let p:=K 0 py4 py5;let q:=K 0 p (N 0 34 0 2 pk);let r:=J 0 q (N 0 34 2 0 (U po));let s:=I 0 o r;let t:=I 0 l s;K 0 t (N 0 29 0 4 (U (V pcn)))
lemma py7:M 3 2 1 0 0 0 3 0 36 0 0:=R (by decide)
lemma py8:M 3 2 1 0 0 0 3 0 36 0 1:=R (by decide)
lemma py9:M 2 2 1 0 0 0 2 0 39 0 0:=R (by decide)
lemma pza:M 2 2 1 0 0 0 2 0 39 0 1:=R (by decide)
lemma pzb:M 2 2 1 0 0 0 2 0 41 0 0:=R (by decide)
lemma pzc:M 2 2 1 0 0 0 2 0 41 0 1:=R (by decide)
abbrev pzd:=let i:=K 0 py7 py8;let j:=K 0 i (N 0 36 0 2 (U (V pc)));let k:=J 0 j (N 0 36 2 0 (U p2));let l:=K 0 py9 pza;let m:=K 0 l (N 0 39 0 2 (U pa));let n:=J 0 m (N 0 39 2 0 pU);let o:=K 0 pzb pzc;let p:=K 0 o (N 0 41 0 2 pa);let q:=J 0 p (N 0 41 2 0 pp);let r:=I 0 n q;let s:=I 0 k r;let t:=K 0 s (N 0 36 0 4 (U (V pat)));J 1 t (N 0 36 4 0 (U pbr))
abbrev pgh:=B 0 pbq pO
abbrev ppZ:=C 0 paj paj
abbrev pp0:=B 0 pbz phq
abbrev pcM:=let i:=C 0 ppZ pfi;G 0 i pp0
abbrev pd6:=A 0 pgh pcM
abbrev pp1:=C 0 pfY py
abbrev pp2:=C 1 pii pp1
abbrev pp3:=B 1 pjN pmU
abbrev pp4:=let i:=D 2 pp2 pp3;A 3 pd6 i
abbrev pp5:=A 1 pcq pcq
abbrev pp6:=A 2 pcC pp5
abbrev pjW:=A 0 ppw pad
abbrev pjX:=A 0 pjD pjW
abbrev pgi:=let i:=A 1 pcg pbT;B 0 i pdj
lemma pze:M 3 2 1 0 0 0 3 0 43 0 0:=R (by decide)
lemma pzf:M 3 2 1 0 0 0 3 0 43 0 1:=R (by decide)
lemma pzg:M 2 2 1 0 0 0 2 0 46 0 0:=R (by decide)
lemma pzh:M 2 2 1 0 0 0 2 0 46 0 1:=R (by decide)
lemma pzi:M 2 2 1 0 0 0 2 0 48 0 0:=R (by decide)
lemma pzj:M 2 2 1 0 0 0 2 0 48 0 1:=R (by decide)
abbrev pzk:=let i:=K 0 pze pzf;let j:=K 0 i (N 0 43 0 2 (U (V pw)));let k:=J 0 j (N 0 43 2 0 (U pV));let l:=K 0 pzg pzh;let m:=K 0 l (N 0 46 0 2 pa);let n:=J 0 m (N 0 46 2 0 pp);let o:=K 0 pzi pzj;let p:=K 0 o (N 0 48 0 2 pa);let q:=J 0 p (N 0 48 2 0 pp);let r:=I 0 n q;let s:=I 0 k r;let t:=K 0 s (N 0 43 0 4 (U (V p6)));J 0 t (N 0 43 4 0 (U pjW))
lemma pzl:M 2 2 1 0 0 0 2 0 50 0 0:=R (by decide)
lemma pzm:M 2 2 1 0 0 0 2 0 50 0 1:=R (by decide)
lemma pzn:M 2 2 1 0 0 0 2 0 52 0 0:=R (by decide)
lemma pzo:M 2 2 1 0 0 0 2 0 52 0 1:=R (by decide)
lemma pzp:M 1 2 4 0 2 2 0 0 54 0 0:=P (by decide)
lemma pzq:M 3 2 1 0 0 0 3 0 55 0 0:=R (by decide)
lemma pzr:M 3 2 1 0 0 0 3 0 55 0 1:=R (by decide)
abbrev pzs:=let i:=K 0 pzl pzm;let j:=J 0 i (N 0 50 2 0 (U pa));let k:=K 0 pzn pzo;let l:=J 0 k (N 0 52 2 0 (U pa));let m:=I 0 j l;let n:=K 0 m (N 0 50 0 2 (U (V (U pf))));let o:=K 0 n (N 0 50 0 4 (U ph));let p:=K 0 pzq pzr;let q:=K 0 p (N 0 55 0 2 (U (V pc)));let r:=I 0 pzp q;let s:=J 0 r (N 0 54 2 0 (U pq));let t:=K 0 s (N 0 54 0 4 (U pac));I 0 o t
abbrev pd7:=A 1 pgc pm4
abbrev pd8:=A 1 pbm pbm
abbrev pzt:=let i:=J 1 py6 (N 0 29 4 0 (U pdU));let j:=I 1 i pzd;let k:=K 3 j (N 0 29 0 8 (U (V pp4)));let l:=A 1 pp6 pjX;let m:=A 0 pcu pcu;let n:=A 2 pgi pgi;let o:=A 4 m n;let p:=A 4 l o;let q:=J 7 k (N 0 29 9 0 (U p));let r:=B 1 pbu pbF;let s:=C 2 pao r;let t:=O 1 s pdr;let u:=J 3 pzs (N 0 50 4 0 (U t));let v:=I 3 pzk u;let w:=K 3 v (N 0 43 0 8 (U (V pd7)));let x:=A 1 pjM pjM;let y:=A 2 pdL x;let z:=A 2 pd8 piq;let q18:=A 4 y z;let q19:=J 7 w (N 0 43 9 0 (U q18));I 13 q q19
abbrev pjY:=A 0 pf paG
abbrev pp7:=A 0 pbT p3
abbrev pjZ:=B 1 pp7 poX
abbrev pzu:=let i:=E 0 paG pbI;let j:=B 1 paV peC;let k:=C 1 i j;let l:=D 1 k pbL;let m:=A 2 l pcL;let n:=A 0 pax pax;let o:=C 0 n pan;let p:=D 0 pgX pgX;let q:=C 0 peP peP;let r:=D 0 phl q;let s:=A 0 p r;let t:=D 0 o s;let u:=C 0 pfm pjY;let v:=C 1 pii u;let w:=D 2 v pjZ;let x:=A 3 t w;C 3 m x
abbrev pp8:=A 1 ppG pd4
abbrev pp9:=A 0 pbU ppT
abbrev pj0:=let i:=C 0 pM pae;C 1 p5 i
abbrev pqa:=D 0 pj0 pcE
abbrev pgj:=A 1 pcL pqa
abbrev pqb:=A 2 pcA pjH
abbrev pd9:=C 0 pcf pbq
abbrev pqc:=A 0 piZ par
abbrev pqd:=A 0 pd9 pqc
abbrev pj1:=let i:=F 0 pcd pas;let j:=F 0 pas pas;H 0 i j
abbrev pj2:=F 0 pf pap
abbrev pgk:=F 0 p8 p8
abbrev pgl:=let i:=H 0 pj2 pj2;let j:=H 0 pgk pow;let k:=G 0 i j;let l:=D 0 pfZ pbp;let m:=A 0 k l;A 0 pj1 m
abbrev pqe:=A 1 pqd pgl
abbrev pgm:=C 1 pcf pb4
abbrev pqf:=let i:=D 0 pc6 pc6;A 0 piZ i
abbrev pj3:=let i:=A 0 pgm pqf;A 1 i pdW
abbrev pqg:=A 2 pqe pj3
abbrev pqh:=let i:=E 0 pcQ pbv;B 0 i pdj
abbrev pj4:=A 0 pqh pqh
abbrev pqi:=let i:=L 0 pq pbJ;H 0 pnJ i
abbrev pqj:=G 0 pbJ pbA
abbrev pj5:=A 2 pio po7
abbrev pqk:=A 0 pcu poh
abbrev pj6:=let i:=A 0 pa9 pa0;B 0 pjq i
abbrev pzv:=let i:=C 0 paf pl;let j:=C 0 pqj p9;let k:=D 0 i j;let l:=D 0 pfn pfn;let m:=A 0 k l;let n:=A 0 pqi m;let o:=A 1 pj4 n;let p:=A 3 o pj5;let q:=D 0 pmK ppq;let r:=D 0 pbP pbP;let s:=D 0 q r;let t:=A 0 pqi s;let u:=B 1 pd0 t;let v:=A 0 pni pj6;let w:=A 1 pqk v;let x:=A 1 u w;A 3 p x
abbrev pql:=C 0 pbB pcf
abbrev pqm:=F 0 paX pt
abbrev pqn:=let i:=F 0 paz paz;let j:=H 0 pqm i;let k:=E 0 j pmE;let l:=A 1 pql k;let m:=A 1 pjE ppv;A 3 l m
abbrev pqo:=A 0 pay pa9
abbrev pgn:=B 1 pop pe1
abbrev pqp:=A 1 pbL pbL
abbrev pj7:=A 1 pgi piW
abbrev pzw:=let i:=F 1 pk paR;let j:=H 1 i peR;let k:=G 0 pb9 phm;let l:=B 0 j k;let m:=C 2 pbk l;let n:=C 0 pc0 pqo;let o:=D 1 m n;let p:=C 1 pc0 pc0;let q:=C 0 pjK pin;let r:=D 1 p q;let s:=A 3 o r;let t:=B 6 pqn s;let u:=A 1 pgn ppj;let v:=A 2 u pqp;let w:=A 2 pj7 pp8;let x:=A 5 v w;A 10 t x
abbrev pzx:=let i:=B 0 pe5 paV;let j:=D 0 pm6 i;let k:=B 1 pfo j;let l:=A 2 pd2 k;let m:=B 1 pfl po4;let n:=B 1 ppc po6;let o:=A 2 m n;let p:=A 4 l o;let q:=A 3 p pj5;let r:=A 2 pjU pjU;let s:=A 2 piX piX;let t:=A 4 r s;let u:=A 1 pcs pcs;let v:=A 2 ppI u;let w:=A 3 t v;A 11 q w
abbrev pzy:=let i:=A 2 pd8 pd8;let j:=A 1 pp8 pp9;let k:=A 3 i j;let l:=A 7 pzu k;let m:=C 1 pbB pm2;let n:=D 1 m pn9;let o:=B 0 n pdS;let p:=C 3 o pgj;let q:=A 4 pd3 pqb;let r:=A 8 p q;let s:=A 14 l r;let t:=K 28 pzt (N 0 29 0 17 (U (V (U s))));let u:=A 3 pqg pqg;let v:=A 7 u pzv;let w:=A 22 pzw pzx;let x:=A 43 v w;J 56 t (N 0 29 19 0 (U x))
abbrev pea:=D 1 pmy pe9
abbrev pqq:=A 1 pfR pea
abbrev pqr:=H 0 pP pP
abbrev pqs:=B 0 pbp pbf
abbrev pj8:=A 1 pqs pqq
abbrev pj9:=let i:=E 1 pb0 pmG;let j:=O 1 pc1 i;let k:=E 0 j pmq;A 1 pd9 k
abbrev pcN:=F 0 pl ph
abbrev pqt:=let i:=D 0 pcN pcN;let j:=D 0 pP p5;D 0 i j
abbrev pgo:=Z 4 1 0 (U (V (U pav))) (V (U pqt))
abbrev pka:=A 1 pj9 pgo
abbrev pqu:=let i:=C 0 pcr pcr;D 0 pdi i
abbrev pqv:=let i:=D 1 ph5 ph5;let j:=A 1 i pqu;B 3 pka j
abbrev pqw:=let i:=D 0 peY peY;A 0 i pdt
abbrev pqx:=let i:=C 1 paV pcx;let j:=B 0 pca ply;let k:=C 0 i j;let l:=B 0 pcM pqw;D 0 k l
abbrev pqy:=let i:=L 1 pE pM;let j:=L 1 pN pjI;let k:=O 1 i j;E 1 k pqx
abbrev pqz:=L 0 pcP pT
abbrev pqA:=A 0 pot pnZ
abbrev pqB:=let i:=F 0 pC pC;let j:=C 0 pal pal;let k:=C 0 i j;D 0 k pqA
abbrev pqC:=B 0 pnj pdN
abbrev pqD:=let i:=A 0 piH pqC;A 1 pct i
abbrev pqE:=let i:=E 0 pev pG;B 1 pbe i
abbrev pgp:=A 1 pqE pfL
abbrev pqF:=A 2 ppQ pgp
abbrev pqG:=let i:=D 1 pdu pdu;let j:=Z 2 0 2 (V (U pqr)) (U (V (U i)));let k:=B 2 pqq j;let l:=A 0 plu phr;let m:=A 0 pmb pl9;let n:=A 0 l m;let o:=A 1 n pj8;let p:=B 1 k o;let q:=A 5 p pqv;let r:=E 0 paU pc3;let s:=C 0 pqz r;let t:=D 0 pp0 pgh;let u:=A 0 s t;let v:=A 0 u pqB;let w:=C 0 pqy v;let x:=A 3 pqD pqF;let y:=A 6 w x;A 9 q y
abbrev pqH:=C 1 pb5 pez
abbrev pkb:=let i:=A 0 pqH pok;A 2 i pgp
abbrev pgq:=B 0 pO phr
abbrev pkc:=A 0 pgq pgq
abbrev pkd:=A 2 pkc pgg
abbrev pke:=A 2 pkb pkd
abbrev pqI:=let i:=A 0 paE paE;A 0 pe4 i
abbrev pkf:=A 0 pav pqt
abbrev pgr:=A 0 pbw pbw
abbrev pqJ:=C 0 pjl pgr
abbrev pkg:=let i:=L 1 ph pbB;let j:=O 1 i pqJ;let k:=G 0 pcI pcI;B 0 j k
abbrev pkh:=let i:=L 0 pr pC;let j:=C 0 phu pal;C 0 i j
abbrev pki:=G 0 phg plI
abbrev pqK:=let i:=G 0 phg pc2;A 0 pki i
abbrev pkj:=A 0 pkh pqK
abbrev pgs:=let i:=A 0 ph8 pqA;A 0 pkj i
abbrev pqL:=let i:=A 0 pqI ppN;let j:=A 1 i pkf;let k:=B 2 j pkg;let l:=A 4 pke k;let m:=A 0 poi pgs;let n:=A 5 piM m;A 10 l n
abbrev pqM:=let i:=A 18 pqG pqG;let j:=A 19 pqL pqL;A 38 i j
lemma pzz:M 1 3 4 0 4 2 0 0 58 0 0:=P (by decide)
lemma pzA:M 2 1 2 0 1 0 0 0 59 0 0:=Q (by decide)
lemma pzB:M 1 2 2 0 1 0 1 0 59 1 0:=P (by decide)
lemma pzC:M 1 2 2 0 1 0 1 0 60 1 0:=P (by decide)
lemma pzD:Aug 1 3 4 0 4 0 2:=matrix_leaf (by decide)
lemma pzE:M 2 2 1 0 0 0 2 0 61 0 0:=R (by decide)
lemma pzF:M 2 2 1 0 0 0 2 0 61 0 1:=R (by decide)
lemma pzG:M 2 2 1 0 0 0 2 0 63 0 0:=R (by decide)
lemma pzH:M 2 2 1 0 0 0 2 0 63 0 1:=R (by decide)
abbrev pzI:=let i:=I 0 pzB pzC;let j:=J 0 pzA i;let k:=K 1 j (N 0 59 0 2 (V paR));let l:=I 1 pzz k;let m:=J 0 l (N 0 58 3 0 (U pzD));let n:=K 0 pzE pzF;let o:=K 0 n (N 0 61 0 2 pa);let p:=J 0 o (N 0 61 2 0 (U pm));let q:=K 0 pzG pzH;let r:=K 0 q (N 0 63 0 2 pk);let s:=J 0 r (N 0 63 2 0 (U po));let t:=I 0 p s;I 0 m t
lemma pzJ:M 1 2 4 0 2 2 0 0 65 0 0:=P (by decide)
lemma pzK:M 2 2 1 0 0 0 2 0 66 0 0:=R (by decide)
lemma pzL:M 2 2 1 0 0 0 2 0 66 0 1:=R (by decide)
lemma pzM:M 2 2 1 0 0 0 2 0 68 0 0:=R (by decide)
lemma pzN:M 2 2 1 0 0 0 2 0 68 0 1:=R (by decide)
lemma pzO:M 1 2 2 0 2 0 0 0 70 0 0:=P (by decide)
lemma pzP:M 1 2 2 0 2 0 0 0 71 0 0:=P (by decide)
abbrev pzQ:=let i:=K 0 pzK pzL;let j:=K 0 i (N 0 66 0 2 (U pa));let k:=I 0 pzJ j;let l:=J 0 k (N 0 65 2 0 (U pR));let m:=K 0 pzM pzN;let n:=K 0 m (N 0 68 0 2 (U pa));let o:=J 0 n (N 0 68 2 0 (U pi));let p:=I 0 pzO pzP;let q:=K 0 p (N 0 70 0 2 (V (U pa)));let r:=J 0 q (N 0 70 2 0 pp);let s:=I 0 o r;let t:=I 0 l s;K 0 t (N 0 65 0 4 (U (V phA)))
abbrev pqN:=B 1 pe9 pnp
abbrev pzR:=let i:=K 0 pzI (N 0 58 0 4 (U (V pjx)));let j:=A 0 pfe pey;let k:=A 0 j pcB;let l:=J 1 i (N 0 58 4 0 (U k));let m:=J 1 pzQ (N 0 65 4 0 (U pjB));let n:=I 1 l m;let o:=C 0 pfd pdv;let p:=D 0 o poc;let q:=D 2 ppL pqN;let r:=A 3 p q;let s:=K 3 n (N 0 58 0 8 (U (V r)));let t:=C 1 pbX peK;let u:=B 0 t peH;let v:=A 0 pdp pdp;let w:=A 0 u v;let x:=A 1 pjQ w;let y:=A 0 plQ ppx;let z:=B 0 pcF y;let q18:=A 0 ppi z;let q19:=A 1 pct q18;let q20:=A 3 x q19;J 6 s (N 0 58 9 0 (U q20))
lemma pzS:M 3 2 1 0 0 0 3 0 72 0 0:=R (by decide)
lemma pzT:M 3 2 1 0 0 0 3 0 72 0 1:=R (by decide)
lemma pzU:M 2 2 1 0 0 0 2 0 75 0 0:=R (by decide)
lemma pzV:M 2 2 1 0 0 0 2 0 75 0 1:=R (by decide)
lemma pzW:M 2 2 1 0 0 0 2 0 77 0 0:=R (by decide)
lemma pzX:M 2 2 1 0 0 0 2 0 77 0 1:=R (by decide)
abbrev pzY:=let i:=K 0 pzS pzT;let j:=K 0 i (N 0 72 0 2 (U (V pc)));let k:=J 0 j (N 0 72 2 0 (U p2));let l:=K 0 pzU pzV;let m:=K 0 l (N 0 75 0 2 (U pa));let n:=J 0 m (N 0 75 2 0 pU);let o:=K 0 pzW pzX;let p:=K 0 o (N 0 77 0 2 pa);let q:=J 0 p (N 0 77 2 0 pp);let r:=I 0 n q;let s:=I 0 k r;let t:=K 0 s (N 0 72 0 4 (U (V pat)));J 1 t (N 0 72 4 0 (U pbr))
lemma pzZ:M 2 2 1 0 0 0 2 0 79 0 0:=R (by decide)
lemma pz0:M 2 2 1 0 0 0 2 0 79 0 1:=R (by decide)
lemma pz1:M 2 2 1 0 0 0 2 0 81 0 0:=R (by decide)
lemma pz2:M 2 2 1 0 0 0 2 0 81 0 1:=R (by decide)
lemma pz3:M 1 2 4 0 2 2 0 0 83 0 0:=P (by decide)
lemma pz4:M 3 2 1 0 0 0 3 0 84 0 0:=R (by decide)
lemma pz5:M 3 2 1 0 0 0 3 0 84 0 1:=R (by decide)
abbrev pz6:=let i:=K 0 pzZ pz0;let j:=J 0 i (N 0 79 2 0 (U pa));let k:=K 0 pz1 pz2;let l:=J 0 k (N 0 81 2 0 (U pa));let m:=I 0 j l;let n:=K 0 m (N 0 79 0 2 (U (V (U pf))));let o:=K 0 n (N 0 79 0 4 (U pj));let p:=K 0 pz4 pz5;let q:=K 0 p (N 0 84 0 2 (U (V pc)));let r:=I 0 pz3 q;let s:=J 0 r (N 0 83 2 0 (U pq));let t:=K 0 s (N 0 83 0 4 (U (V ph)));I 0 o t
abbrev pkk:=F 0 p9 paJ
abbrev pkl:=A 0 pcd p9
abbrev pqO:=C 0 pkl pbj
abbrev pqP:=let i:=H 0 pkk pmK;let j:=D 1 pqO ppW;A 2 i j
abbrev pqQ:=let i:=A 1 pgf pgf;A 2 i pqP
abbrev pqR:=D 1 pbF pbF
abbrev pgt:=let i:=C 1 pjx ppe;D 1 i pbU
abbrev pkm:=let i:=A 0 pgr pgr;A 0 pfP i
abbrev pkn:=let i:=C 0 pjC pb5;let j:=C 1 paM i;D 1 j pkm
abbrev pz7:=let i:=A 2 paB pqR;let j:=L 2 pbg i;let k:=L 1 pY pjI;let l:=O 2 j k;let m:=L 1 paG peK;let n:=B 0 pca pfW;let o:=C 0 m n;let p:=A 0 pcM pcM;let q:=D 0 o p;let r:=E 1 l q;let s:=A 2 pgt pgt;let t:=C 4 r s;let u:=C 1 pm2 pb4;let v:=A 1 pmd plw;let w:=D 2 u v;let x:=A 2 w pkn;let y:=B 6 pqn x;A 11 t y
abbrev pcO:=D 0 pkh piE
abbrev pko:=C 0 paK paK
abbrev pqS:=let i:=C 0 pa4 pdI;B 0 i pi0
abbrev pkp:=let i:=F 0 pC paK;let j:=C 0 pko pal;let k:=C 0 i j;D 0 k pqS
abbrev pqT:=let i:=A 0 pcO pkp;C 0 pgj i
abbrev pqU:=A 1 pjw pjw
abbrev pkq:=let i:=C 0 pQ paj;let j:=O 0 pc1 i;let k:=F 0 ps ps;let l:=H 0 k paw;G 0 j l
abbrev pgu:=A 0 pkq pkq
abbrev pqV:=A 0 pfq ppY
abbrev pkr:=A 1 p4 p4
abbrev peb:=let i:=D 0 pcN paN;let j:=D 0 p5 p5;let k:=D 0 i j;Z 4 1 0 (U (V (U pav))) (V (U k))
abbrev pks:=A 1 pbQ peb
abbrev pgv:=A 3 pks pfA
abbrev pz8:=let i:=A 0 pjh pgu;let j:=B 1 i pkf;let k:=A 2 pqV pct;let l:=A 2 j k;let m:=A 0 pir pir;let n:=A 0 pjh m;let o:=A 1 n pkf;let p:=A 0 pfq pfq;let q:=A 2 p pkr;let r:=A 2 o q;let s:=A 4 l r;let t:=A 4 pfJ pgv;A 9 s t
abbrev pqW:=let i:=A 2 pd1 pd1;let j:=A 4 pi2 pf3;A 4 i j
abbrev pqX:=A 1 pd2 po3
abbrev pqY:=let i:=E 0 pga peN;B 1 i phX
abbrev pz9:=let i:=O 2 pmx pdR;let j:=J 2 pz6 (N 0 79 4 0 (U i));let k:=I 2 pzY j;let l:=K 3 k (N 0 72 0 8 (U (V pd7)));let m:=A 2 pqQ pno;let n:=J 6 l (N 0 72 9 0 (U m));let o:=I 12 pzR n;let p:=A 2 pqT pqU;let q:=A 5 pz7 p;let r:=K 25 o (N 0 58 0 17 (U (V (U q))));let s:=A 8 pqW pqW;let t:=A 2 pjZ pjZ;let u:=A 4 pqX t;let v:=A 2 u pdV;let w:=A 2 pp3 pqY;let x:=A 4 po0 w;let y:=A 2 x pi3;let z:=A 9 v y;let q18:=A 18 s z;let q19:=A 34 pz8 q18;J 51 r (N 0 58 19 0 (U q19))
lemma pAa:M 3 2 1 0 0 0 3 0 87 0 0:=R (by decide)
lemma pAb:M 3 2 1 0 0 0 3 0 87 0 1:=R (by decide)
lemma pAc:M 2 2 1 0 0 0 2 0 90 0 0:=R (by decide)
lemma pAd:M 2 2 1 0 0 0 2 0 90 0 1:=R (by decide)
lemma pAe:M 2 2 1 0 0 0 2 0 92 0 0:=R (by decide)
lemma pAf:M 2 2 1 0 0 0 2 0 92 0 1:=R (by decide)
abbrev pAg:=let i:=K 0 pAa pAb;let j:=K 0 i (N 0 87 0 2 (U (V pc)));let k:=J 0 j (N 0 87 2 0 (U pv));let l:=K 0 pAc pAd;let m:=K 0 l (N 0 90 0 2 (U pa));let n:=J 0 m (N 0 90 2 0 (U pi));let o:=K 0 pAe pAf;let p:=K 0 o (N 0 92 0 2 (U pa));let q:=J 0 p (N 0 92 2 0 (U pi));let r:=I 0 n q;let s:=I 0 k r;let t:=K 0 s (N 0 87 0 4 (U (V p6)));J 0 t (N 0 87 4 0 (U pdJ))
lemma pAh:M 1 2 4 0 2 2 0 0 94 0 0:=P (by decide)
lemma pAi:M 3 2 1 0 0 0 3 0 95 0 0:=R (by decide)
lemma pAj:M 3 2 1 0 0 0 3 0 95 0 1:=R (by decide)
lemma pAk:M 2 2 1 0 0 0 2 0 98 0 0:=R (by decide)
lemma pAl:M 2 2 1 0 0 0 2 0 98 0 1:=R (by decide)
lemma pAm:M 2 1 2 0 0 2 0 0 100 0 0:=Q (by decide)
lemma pAn:M 2 1 2 0 0 2 0 0 100 1 0:=Q (by decide)
abbrev pAo:=let i:=K 0 pAi pAj;let j:=K 0 i (N 0 95 0 2 (U (V pc)));let k:=I 0 pAh j;let l:=J 0 k (N 0 94 2 0 (U pq));let m:=K 0 l (N 0 94 0 4 (U (V ph)));let n:=K 0 pAk pAl;let o:=J 0 pAm pAn;let p:=I 0 n o;let q:=J 0 p (N 0 98 2 0 (U (V pm)));let r:=K 0 q (N 0 98 0 2 (U (V (U pH))));let s:=K 0 r (N 0 98 0 4 (U (V pl)));let t:=I 0 m s;let u:=D 0 pdq pdq;J 0 t (N 0 94 4 0 (U u))
abbrev pqZ:=L 1 pD phP
abbrev pq0:=let i:=L 1 paJ peC;let j:=O 1 i pqZ;E 1 j pqx
abbrev pq1:=A 2 pj4 pnA
abbrev pq2:=let i:=A 0 pdf pht;let j:=B 0 pcB i;A 0 pbm j
lemma pAp:M 3 2 1 0 0 0 3 0 102 0 0:=R (by decide)
lemma pAq:M 3 2 1 0 0 0 3 0 102 0 1:=R (by decide)
lemma pAr:M 2 2 1 0 0 0 2 0 105 0 0:=R (by decide)
lemma pAs:M 2 2 1 0 0 0 2 0 105 0 1:=R (by decide)
lemma pAt:M 2 2 1 0 0 0 2 0 107 0 0:=R (by decide)
lemma pAu:M 2 2 1 0 0 0 2 0 107 0 1:=R (by decide)
abbrev pkt:=B 0 pg6 pdy
abbrev pq3:=E 0 pcX pht
abbrev pAv:=let i:=K 0 pAp pAq;let j:=K 0 i (N 0 102 0 2 (U (V pw)));let k:=J 0 j (N 0 102 2 0 (U pV));let l:=K 0 pAr pAs;let m:=K 0 l (N 0 105 0 2 (U pa));let n:=J 0 m (N 0 105 2 0 pU);let o:=K 0 pAt pAu;let p:=K 0 o (N 0 107 0 2 pa);let q:=J 0 p (N 0 107 2 0 pp);let r:=I 0 n q;let s:=I 0 k r;let t:=K 0 s (N 0 102 0 4 (U (V pkt)));let u:=A 0 pq3 pq3;J 0 t (N 0 102 4 0 (U u))
lemma pAw:M 2 2 1 0 0 0 2 0 109 0 0:=R (by decide)
lemma pAx:M 2 2 1 0 0 0 2 0 109 0 1:=R (by decide)
lemma pAy:M 2 2 1 0 0 0 2 0 111 0 0:=R (by decide)
lemma pAz:M 2 2 1 0 0 0 2 0 111 0 1:=R (by decide)
lemma pAA:M 2 2 1 0 0 0 2 0 113 0 0:=R (by decide)
lemma pAB:M 2 2 1 0 0 0 2 0 113 0 1:=R (by decide)
lemma pAC:M 2 2 1 0 0 0 2 0 115 0 0:=R (by decide)
lemma pAD:M 2 2 1 0 0 0 2 0 115 0 1:=R (by decide)
abbrev pAE:=let i:=K 0 pAw pAx;let j:=J 0 i (N 0 109 2 0 (U pa));let k:=K 0 pAy pAz;let l:=J 0 k (N 0 111 2 0 (U pa));let m:=I 0 j l;let n:=K 0 m (N 0 109 0 2 (U (V (U pf))));let o:=K 0 n (N 0 109 0 4 (U pj));let p:=K 0 pAA pAB;let q:=J 0 p (N 0 113 2 0 (U pa));let r:=K 0 pAC pAD;let s:=J 0 r (N 0 115 2 0 (U pa));let t:=I 0 q s;let u:=K 0 t (N 0 113 0 2 (U (V (U pf))));let v:=K 0 u (N 0 113 0 4 (U pj));I 0 o v
abbrev pq4:=L 0 paK pbd
abbrev pq5:=Z 1 0 0 (V (U pB)) (U (V (U pB)))
abbrev pku:=let i:=C 1 pq5 pmD;let j:=D 0 phu pmS;let k:=A 0 j par;B 0 i k
abbrev pq6:=let i:=C 1 paA pfe;let j:=C 1 pq4 i;D 1 j pku
abbrev pq7:=C 0 pK pK
abbrev pkv:=C 0 pdy pje
abbrev pq8:=A 0 pZ pZ
lemma pAF:Aug 1 5 6 0 20 2 0:=matrix_leaf (by decide)
abbrev pAG:=let i:=A 0 pcC pcC;let j:=D 0 pkv pkv;let k:=C 0 pje pbg;let l:=D 0 poN k;let m:=A 0 j l;let n:=A 0 pav m;let o:=A 1 i n;let p:=A 1 pfx pfx;let q:=A 0 pfD pfD;let r:=C 0 pdc pdc;let s:=C 0 phn pm7;let t:=G 1 pAF s;let u:=D 1 r t;let v:=A 1 pq8 u;let w:=A 1 q v;let x:=A 1 pf0 w;let y:=A 1 p x;A 3 o y
abbrev pAH:=let i:=I 0 pAg pAo;let j:=K 3 i (N 0 87 0 8 (U (V pq0)));let k:=A 0 paK paK;let l:=C 0 pdk k;let m:=D 0 pko pko;let n:=D 0 pal pal;let o:=A 0 m n;let p:=B 0 l o;let q:=A 0 pf0 p;let r:=A 0 pq2 q;let s:=A 1 pq1 r;let t:=J 3 j (N 0 87 9 0 (U s));let u:=J 1 pAE (N 0 109 4 0 (U pz));let v:=I 1 pAv u;let w:=F 0 pW pK;let x:=C 0 pq7 pfd;let y:=C 0 w x;let z:=D 1 y poy;let q18:=A 1 pq6 z;let q19:=K 3 v (N 0 102 0 8 (U (V q18)));let q20:=J 4 q19 (N 0 102 9 0 (U pAG));I 8 t q20
abbrev pq9:=B 0 pjP pog
abbrev pgw:=D 1 piS pq9
abbrev pkw:=let i:=F 0 pam pak;let j:=L 0 p0 paI;let k:=H 0 i j;G 0 k pf2
abbrev pra:=let i:=C 0 pae pae;let j:=A 0 i pm0;let k:=C 0 pby pby;let l:=A 1 k pea;A 1 j l
abbrev prb:=D 0 pbe pbe
abbrev pec:=D 0 pbf pbf
abbrev prc:=A 0 prb pec
abbrev pkx:=A 0 pbQ prc
abbrev prd:=let i:=B 2 pp7 pdR;let j:=C 1 pdP pdP;let k:=D 2 i j;let l:=A 5 pfO k;B 5 pkx l
abbrev pre:=let i:=B 0 peY pcf;let j:=A 0 pe7 phY;let k:=A 1 i j;let l:=E 1 k pgw;let m:=L 0 pai pc7;let n:=C 0 m pmM;let o:=E 0 n pkw;let p:=A 1 o pra;let q:=B 1 l p;A 5 q prd
lemma pAI:Aug 1 7 7 0 28 0 3:=matrix_leaf (by decide)
abbrev prf:=let i:=L 0 phB pc7;H 0 plJ i
abbrev pgx:=G 0 pAI prf
abbrev prg:=let i:=D 0 pmP pgd;let j:=D 0 pc2 i;let k:=Z 2 1 0 (V (U phT)) (U (V (U j)));let l:=B 1 k pd0;let m:=B 0 l pjo;let n:=D 0 pmP pat;let o:=A 0 pgx n;let p:=A 0 phT o;let q:=A 0 pbr pbR;let r:=B 1 p q;let s:=B 0 r pnD;A 2 m s
abbrev pky:=A 0 pdz pdz
abbrev prh:=A 0 pdU pky
abbrev ped:=A 1 piw pz
abbrev pri:=L 0 p0 pdf
abbrev prj:=O 0 pqZ pdO
abbrev pee:=let i:=B 1 phJ phN;let j:=O 1 pri i;let k:=Z 2 1 1 (V (U j)) (U (V (U prj)));A 2 pkc k
abbrev pgy:=D 0 phd pcm
abbrev prk:=let i:=L 0 pen pa5;let j:=F 0 pgy pA;H 1 i j
abbrev pef:=D 0 pfj pn1
abbrev pkz:=C 0 pef pef
abbrev peg:=let i:=L 0 peF pda;G 0 piv i
abbrev pgz:=F 0 pH p8
abbrev prl:=F 0 pbt pbt
abbrev pkA:=let i:=H 0 pgz pgz;let j:=H 0 prl pgk;let k:=G 0 i j;let l:=D 0 pbp pch;let m:=D 0 k l;A 0 pj1 m
abbrev pgA:=G 0 pcI pnB
abbrev prm:=let i:=C 2 pb8 poB;let j:=D 1 i ph5;B 0 j pgA
abbrev pgB:=D 0 pcw pcp
abbrev prn:=let i:=C 0 pds pds;D 0 i pgB
abbrev pgC:=C 0 pdl pdl
abbrev pkB:=let i:=B 1 pbf pea;D 0 i pgC
abbrev pAJ:=let i:=A 0 pdL piT;let j:=F 0 p1 pci;let k:=H 0 j peg;let l:=G 0 pkz k;let m:=B 0 prk l;let n:=B 2 i m;let o:=A 0 pcG pkj;let p:=A 1 pkd o;let q:=A 3 n p;let r:=A 0 pkA prc;let s:=B 3 r prm;let t:=E 0 pj9 prn;let u:=A 1 pkB pkB;let v:=B 2 t u;let w:=A 3 s v;A 7 q w
abbrev pro:=B 0 pak pae
abbrev prp:=C 0 p6 pro
abbrev pkC:=D 0 prp pbS
abbrev pkD:=A 0 pcO pkC
abbrev prq:=L 0 paA pda
abbrev prr:=let i:=F 0 pbd pce;H 0 i prq
abbrev pgD:=A 0 pO pO
abbrev pgE:=A 0 pgD pgD
abbrev peh:=let i:=H 0 pgz pj2;let j:=H 0 pgk pgk;let k:=G 0 i j;let l:=D 0 pbp pbp;let m:=A 0 k l;A 0 pj1 m
abbrev prs:=let i:=B 1 pgE peh;B 2 i pkg
abbrev prt:=let i:=H 1 peU pcV;let j:=L 1 peI i;let k:=C 0 pcT pcX;let l:=E 0 k plL;let m:=O 0 j l;let n:=L 0 pq5 peZ;let o:=A 0 poI pdZ;let p:=O 0 n o;let q:=G 0 prr p;let r:=B 0 m q;let s:=C 2 pkD r;A 3 s prs
abbrev pru:=let i:=C 0 paT pb2;B 0 i pby
abbrev pAK:=let i:=C 0 pgd pgd;let j:=A 0 i pbR;let k:=H 0 pbp pbp;let l:=A 0 k pec;let m:=B 0 j l;let n:=E 0 pml ph9;let o:=B 1 n pfo;let p:=A 0 p7 p7;let q:=C 0 p2 pX;let r:=B 1 paQ pgV;let s:=D 1 q r;let t:=A 1 p s;let u:=A 1 pru t;let v:=A 1 o u;let w:=A 1 v pj8;B 3 m w
abbrev pkE:=A 1 pdY pkA
abbrev paO:=A 0 pcZ pbv
abbrev prv:=let i:=F 0 paO p1;D 0 pef i
abbrev pgF:=F 0 pau pau
abbrev prw:=let i:=H 0 pck pgF;let j:=G 0 i pkz;let k:=B 0 prv j;let l:=B 0 pkE k;let m:=A 2 pAK l;A 5 prt m
abbrev pgG:=let i:=C 0 pe6 pe6;A 0 i pi0
abbrev prx:=let i:=A 0 pgG pi9;let j:=A 1 pdB pdB;let k:=C 2 pl8 j;let l:=D 2 pdG k;let m:=A 1 l pqu;B 3 i m
abbrev pkF:=B 0 phY pb8
abbrev pry:=let i:=A 0 pgq pkF;A 1 i pdW
abbrev prz:=let i:=F 0 pcc pcc;H 0 pfj i
abbrev prA:=let i:=F 0 pap pmg;let j:=H 0 i pmY;G 0 j prz
abbrev prB:=G 0 prz prA
abbrev pkG:=let i:=C 0 phk phk;D 0 pdG i
abbrev prC:=let i:=E 0 pmp prB;let j:=D 0 pda pda;let k:=B 0 pb4 j;let l:=C 1 k pmp;let m:=A 0 pkG pkG;let n:=B 0 l m;B 2 i n
abbrev prD:=let i:=A 1 pry pry;let j:=A 2 prx i;let k:=A 3 prC prC;A 6 j k
abbrev pgH:=A 0 pcO pnN
abbrev prE:=let i:=A 1 pcL piD;let j:=C 0 i pgH;A 6 j pih
abbrev prF:=A 9 prE prE
abbrev pgI:=C 0 pau pau
abbrev prG:=let i:=F 1 pac pe0;let j:=C 0 piU pgr;let k:=O 1 i j;let l:=D 0 pgI pgI;let m:=D 0 pef pmV;let n:=A 0 l m;B 0 k n
abbrev prH:=A 1 pcG pcG
abbrev pAL:=let i:=A 0 peb pfI;let j:=D 1 pdi pdi;let k:=A 0 pgb pgb;let l:=A 0 pfP k;let m:=D 1 poF l;let n:=A 2 j m;let o:=B 4 i n;let p:=A 2 pi9 ped;let q:=C 2 pmI pfU;let r:=D 1 q pl4;let s:=B 0 r pgA;let t:=B 3 p s;A 5 o t
abbrev prI:=let i:=B 2 pka prG;let j:=A 2 prH prH;let k:=A 4 i j;A 10 k pAL
abbrev pAM:=let i:=A 8 pre pre;let j:=K 16 pAH (N 0 87 0 17 (U (V (U i))));let k:=A 2 prh ped;let l:=A 4 k pqb;let m:=A 2 por pee;let n:=A 6 l m;let o:=A 13 prg n;let p:=A 13 o pAJ;let q:=J 30 j (N 0 87 19 0 (U p));let r:=I 60 pz9 q;let s:=A 10 prw prw;let t:=A 11 prD prD;let u:=A 22 s t;let v:=A 18 prF prF;let w:=A 18 prI prI;let x:=A 36 v w;let y:=A 72 u x;K 114 r (N 0 58 0 35 (U (V (U y))))
abbrev prJ:=let i:=C 0 pkt pkt;let j:=A 0 ppX pbH;A 1 i j
abbrev prK:=D 0 ppD pcu
abbrev pkH:=A 1 prK prK
abbrev prL:=let i:=A 1 pfg pdn;B 1 i pix
abbrev prM:=B 0 pa9 peD
abbrev pkI:=let i:=C 0 pbq pg4;let j:=D 3 i pbN;let k:=O 0 pjf prM;let l:=G 0 pnT k;E 0 j l
abbrev prN:=let i:=A 0 pqr pou;A 0 piT i
abbrev prO:=let i:=A 0 pbh pab;B 1 i pik
abbrev prP:=A 1 prO pf5
abbrev prQ:=A 3 pkr prP
abbrev pAN:=let i:=A 1 prJ prJ;let j:=B 2 i pkH;let k:=D 0 paN paN;let l:=D 0 p5 pbM;let m:=A 0 k l;let n:=Z 4 1 0 (U (V (U pav))) (V (U m));let o:=B 1 ppO n;let p:=A 1 pcA pjG;let q:=A 3 o p;let r:=A 5 j q;let s:=B 3 prL pkI;let t:=A 5 prN prQ;let u:=A 5 s t;A 10 r u
abbrev prR:=D 0 prl piA
abbrev prS:=H 0 paM paM
abbrev prT:=let i:=A 1 pfF ppS;let j:=Z 1 0 1 (V (U prS)) (U (V (U pz)));B 1 i j
abbrev prU:=C 0 pbq pbq
abbrev prV:=A 0 prU pgD
abbrev prW:=let i:=B 1 p7 plF;let j:=C 1 pqz i;let k:=B 1 pmD pcj;let l:=D 2 pfa k;let m:=A 2 phT l;let n:=A 3 j m;let o:=A 0 pqs prV;let p:=A 0 n o;B 4 prT p
abbrev prX:=A 2 pee pee
abbrev pAO:=let i:=C 0 pch prR;let j:=C 0 pbC pa8;let k:=A 1 pbC pbC;let l:=A 2 pff k;let m:=B 2 j l;let n:=D 3 i m;let o:=A 3 pd6 n;let p:=C 2 o pkH;let q:=A 3 pkb pkb;let r:=A 6 p q;let s:=A 4 prW prX;let t:=A 10 r s;A 21 pAN t
abbrev prY:=A 1 pdn pdn
abbrev prZ:=B 1 paN pfv
abbrev pr0:=A 0 pmJ pgb
abbrev pr1:=C 0 pbY pbY
abbrev pr2:=A 1 pd8 pcv
abbrev pr3:=let i:=B 1 pcg pfm;A 2 pbH i
abbrev pr4:=A 1 pr3 pjA
abbrev pr5:=D 0 pbe ppP
abbrev pr6:=B 1 pfp pmQ
abbrev pr7:=A 1 pr6 pf5
abbrev pr8:=A 1 pf4 pf4
abbrev pr9:=C 1 pY pY
abbrev pAP:=let i:=A 2 ppr pqR;let j:=C 4 pN i;let k:=D 4 pdq j;let l:=Z 4 0 4 (V (U pr5)) (U (V (U k)));let m:=B 4 pr4 l;let n:=A 1 pd2 pcJ;let o:=A 3 n pr7;let p:=A 6 m o;let q:=A 2 pr8 pr8;let r:=C 0 pba pba;let s:=D 0 r ppn;let t:=D 2 pr9 pr9;let u:=A 4 s t;let v:=A 4 q u;let w:=A 4 v po8;A 12 p w
abbrev pAQ:=let i:=A 1 prY pdL;let j:=A 1 pif p4;let k:=A 3 pnc j;let l:=A 4 i k;let m:=C 0 pe0 pb6;let n:=C 1 paM m;let o:=E 0 pr1 pdZ;let p:=A 0 pr0 o;let q:=D 1 n p;let r:=E 2 prZ q;let s:=A 3 r pr2;let t:=A 6 l s;A 25 t pAP
abbrev psa:=let i:=A 0 pcF pcF;A 0 pky i
abbrev psb:=D 1 pb1 pfe
abbrev psc:=E 0 psb pau
abbrev pgJ:=E 0 pbc pci
abbrev psd:=C 0 psc pgJ
abbrev pse:=D 0 psd pnR
abbrev psf:=let i:=A 0 pbQ psa;let j:=A 1 ph3 pse;B 1 i j
abbrev psg:=let i:=A 1 psf psf;let j:=A 1 pjk pjk;let k:=A 2 i j;let l:=A 4 pAQ k;A 42 pAO l
abbrev pkJ:=D 1 pjp piF
abbrev pkK:=A 1 pkJ pkJ
abbrev psh:=C 0 pP pjT
abbrev psi:=D 1 psh pfX
abbrev psj:=B 0 pad pms
abbrev pkL:=A 0 pbS psj
abbrev psk:=let i:=D 2 pj0 pfT;let j:=A 3 pd6 i;let k:=C 2 j pkK;let l:=A 5 k pke;let m:=A 1 pgc psi;let n:=C 3 m pqy;let o:=A 3 pct pr7;let p:=C 0 pD peW;let q:=A 0 peN peG;let r:=B 0 p q;let s:=A 0 r pj6;let t:=A 0 pkL s;let u:=A 0 o t;let v:=A 5 n u;A 11 l v
abbrev psl:=A 0 pbS pbS
abbrev psm:=let i:=A 0 pbN pgq;A 0 i pfS
abbrev psn:=let i:=D 1 phi pe0;let j:=X 4 0 0 (V plk) peO;E 0 i j
abbrev pso:=C 0 pik pdN
abbrev psp:=C 0 pfs pfs
abbrev pAR:=let i:=B 1 pf4 ppf;let j:=Z 10 1 0 (U (V (U pmj))) pcb;let k:=A 1 pme j;let l:=A 1 i k;let m:=A 0 l psl;let n:=A 3 m psm;let o:=D 0 pbu pex;let p:=E 0 o pE;let q:=O 1 plU p;let r:=L 1 ph1 q;let s:=D 1 r psn;let t:=D 0 pso psp;let u:=A 1 s t;let v:=B 3 pka u;A 5 n v
abbrev pkM:=let i:=A 1 pfv pr0;A 2 pj0 i
abbrev psq:=let i:=A 0 pdg pdg;B 0 pbe i
abbrev psr:=let i:=A 1 pgi pq9;let j:=A 3 i pkM;let k:=A 0 pbK psq;let l:=A 1 pkj k;A 1 j l
abbrev pkN:=let i:=A 0 pcE pcE;A 0 pkr i
abbrev pss:=let i:=A 2 pkN pkN;let j:=A 4 psr i;A 11 pAR j
abbrev pst:=let i:=A 21 psk psk;let j:=A 22 pss pss;A 44 i j
abbrev pgK:=L 0 pv pas
abbrev psu:=L 0 pv pq
abbrev psv:=C 0 pn p8
abbrev psw:=let i:=L 0 paj p8;H 0 plH i
abbrev psx:=let i:=C 0 paw ppZ;let j:=C 0 psv psv;let k:=L 0 i j;let l:=F 0 pJ paQ;let m:=L 0 pQ pH;let n:=H 0 l m;let o:=F 0 psw n;G 0 k o
abbrev psy:=let i:=A 0 pcS pe5;let j:=D 1 pmv i;let k:=B 1 pdF j;A 1 piN k
abbrev pkO:=let i:=A 0 pf0 pqS;A 0 psy i
abbrev psz:=let i:=H 0 pkk pkk;A 1 i pz
abbrev pgL:=A 0 pcO pkw
abbrev pAS:=let i:=C 0 pgK pgK;let j:=C 0 psu psu;let k:=C 0 i j;let l:=D 0 psx psx;let m:=D 0 k l;let n:=B 2 m pkH;let o:=A 1 pgG pgo;let p:=A 2 o pkO;let q:=A 3 n p;let r:=C 0 pcf pcf;let s:=A 1 r ppM;let t:=A 1 s psz;let u:=B 0 t pgL;let v:=C 0 pcj pcy;let w:=B 1 paM v;let x:=D 0 pgB pgB;let y:=E 0 w x;let z:=A 0 pcv pdQ;let q18:=A 1 y z;let q19:=A 2 u q18;A 4 q q19
abbrev psA:=let i:=C 1 pew peI;C 1 pgK i
abbrev psB:=D 0 pq4 p6
abbrev psC:=let i:=A 0 psB plL;D 0 psA i
abbrev pgM:=let i:=A 0 pjg pjg;A 3 i piY
abbrev pgN:=let i:=C 1 pcy pjl;let j:=B 1 pn0 i;E 0 j poQ
abbrev psD:=A 0 pdr ph4
abbrev pei:=let i:=D 0 paN piB;let j:=D 0 pbM pbM;let k:=A 0 i j;Z 4 1 0 (U (V (U pav))) (V (U k))
abbrev psE:=B 0 phZ phk
abbrev psF:=let i:=A 0 psE pkF;A 2 i pgp
abbrev psG:=let i:=A 1 pfE pfE;let j:=A 3 i pgM;let k:=A 1 psD pei;let l:=A 2 k psF;A 4 j l
abbrev psH:=C 0 phM phM
abbrev pAT:=let i:=O 2 pg2 pie;let j:=A 0 i ps;let k:=B 0 j pW;let l:=C 0 k pdI;let m:=D 0 l pfM;let n:=A 3 pdX m;let o:=A 0 pdJ pdJ;let p:=A 0 n o;let q:=D 0 psH psH;let r:=A 0 pfO q;let s:=B 0 p r;let t:=A 1 pgN pgN;A 2 s t
abbrev pAU:=let i:=A 1 psC psC;let j:=C 2 pp4 i;let k:=A 3 pgM pgM;let l:=A 6 j k;let m:=C 0 pgL pgL;let n:=A 0 pkc pft;let o:=A 0 pgN n;let p:=A 1 m o;let q:=A 1 l p;let r:=A 12 pAS q;let s:=A 9 psG psG;let t:=A 1 pqd pei;let u:=B 2 t pkg;let v:=A 0 pdQ pdQ;let w:=A 2 v pkO;let x:=A 2 u w;let y:=A 5 x pAT;let z:=A 10 s y;A 28 r z
abbrev psI:=D 0 psh pqC
abbrev pgO:=D 0 pfl pbe
abbrev psJ:=B 0 pak pa7
lemma pAV:Aug 1 3 7 0 3 6 0:=matrix_leaf (by decide)
abbrev psK:=A 0 par pdZ
abbrev psL:=let i:=C 0 pdI pbD;O 0 i psK
abbrev pAW:=let i:=A 1 pn8 pgO;let j:=H 0 pbP pbP;let k:=A 0 j pr5;let l:=A 0 i k;let m:=C 0 ppK psJ;let n:=E 1 paS phO;let o:=O 2 pAV n;let p:=D 2 po2 o;let q:=B 2 pcB p;let r:=D 2 m q;let s:=C 0 pq7 pdv;let t:=H 0 poa s;let u:=G 0 t psL;let v:=B 0 r u;B 3 l v
abbrev psM:=let i:=L 0 pbT pA;O 0 i pcD
abbrev pkP:=O 1 piO psc
abbrev pkQ:=Z 2 1 1 (V (U psM)) (U (V (U pkP)))
abbrev psN:=A 2 pcG pkQ
abbrev pAX:=let i:=C 0 pb5 pb5;let j:=A 1 i pdr;let k:=E 0 j psI;let l:=C 0 pbP pjT;let m:=D 1 l pil;let n:=A 1 pgt m;let o:=B 3 k n;let p:=A 0 psa pfI;let q:=A 3 pjL piY;let r:=A 5 p q;let s:=A 5 o r;let t:=A 1 peb peb;let u:=A 3 t psN;let v:=A 5 pAW u;A 9 s v
abbrev pkR:=D 1 pkh pku
abbrev pAY:=let i:=F 0 pbg pbg;let j:=A 2 pI pie;let k:=A 2 pai j;let l:=A 2 paB k;let m:=C 2 pey l;let n:=C 2 i m;let o:=C 0 pde paB;let p:=E 0 paQ paC;let q:=D 0 o p;let r:=L 1 pg pep;let s:=H 1 plT r;let t:=E 1 s phN;let u:=B 3 q t;D 3 n u
abbrev psO:=H 0 pch pch
abbrev pkS:=C 0 pdP pcr
abbrev psP:=let i:=B 0 pdu ph4;let j:=D 1 i pkS;A 2 pkn j
abbrev pAZ:=let i:=A 0 psO pec;let j:=Z 31 1 0 (V pix) (V (U i));let k:=B 0 pgh pqw;let l:=E 0 pj pN;let m:=C 0 l pgh;let n:=B 1 phy peC;let o:=A 2 n pfU;let p:=A 0 ph2 plt;let q:=A 0 o p;let r:=A 3 m q;let s:=E 3 k r;let t:=B 3 j s;let u:=A 0 pec pec;let v:=C 0 peh u;let w:=B 4 v psP;A 5 t w
abbrev pA0:=let i:=D 0 pnG pd6;let j:=E 0 pd6 i;let k:=A 5 pkR pAY;let l:=C 6 j k;let m:=C 1 pcW pcW;let n:=D 2 phs m;let o:=E 2 pe7 n;let p:=A 0 o psE;let q:=B 2 p pkQ;let r:=A 0 q pgs;let s:=A 5 l r;let t:=A 9 s pAZ;A 20 pAX t
abbrev pkT:=A 1 piq pi8
abbrev psQ:=let i:=A 0 pkA pfI;A 3 i pkT
abbrev psR:=A 3 pkT pkT
abbrev psS:=A 2 pqk pgp
abbrev psT:=let i:=A 0 pcO pqB;let j:=C 0 pq0 i;let k:=A 2 pdT psS;let l:=A 4 j k;A 7 prt l
abbrev psU:=B 1 paM pqO
abbrev psV:=L 1 pN pc5
abbrev psW:=let i:=E 0 psU prn;let j:=F 0 phP pbb;let k:=H 1 psV j;let l:=B 0 k pgA;B 2 i l
abbrev psX:=let i:=A 3 psW psW;let j:=A 2 pn5 pqU;A 7 i j
abbrev psY:=A 2 pdT pdT
abbrev psZ:=let i:=B 0 peB pl;let j:=C 1 i piC;let k:=D 2 j pf6;let l:=C 1 p5 pp1;let m:=D 1 l pfX;let n:=A 2 k m;let o:=C 6 pgH n;let p:=A 2 pig pgg;let q:=A 0 p pgs;let r:=A 5 o q;let s:=C 3 pgj pgj;let t:=A 4 s psY;A 10 r t
abbrev ps0:=A 1 psD pgl
abbrev ps1:=let i:=A 0 paG paG;let j:=C 0 i pby;C 0 pdM j
abbrev ps2:=let i:=C 1 pmF pg8;let j:=D 1 i peT;let k:=L 3 pae j;let l:=H 3 poM k;let m:=A 0 l pod;A 3 pi2 m
abbrev ps3:=A 3 ps2 ps2
abbrev pgP:=C 0 peQ pau
abbrev pA1:=let i:=A 0 piV poz;let j:=A 1 phq i;let k:=A 1 pd9 j;let l:=E 1 k poJ;let m:=C 0 paS pb2;let n:=E 0 paQ pT;let o:=D 0 m n;let p:=L 1 pel o;let q:=A 1 pmc pmd;let r:=D 2 p q;let s:=D 0 pgP pgP;let t:=C 0 paO paO;let u:=D 0 pgF t;let v:=A 0 s u;let w:=B 0 r v;B 3 l w
abbrev ps4:=let i:=B 0 pcY pcX;let j:=D 1 i pe7;let k:=C 0 j pb8;let l:=D 1 k pl4;let m:=D 1 ps1 pkm;let n:=A 1 l m;let o:=B 3 ps0 n;let p:=A 5 o pke;let q:=A 5 ps3 pA1;A 11 p q
abbrev pA2:=let i:=A 4 pgv pgv;let j:=A 4 psQ psQ;let k:=A 8 i j;let l:=A 6 psR psR;let m:=A 12 pnq l;let n:=A 24 k m;let o:=A 40 pA0 n;let p:=A 78 pAU o;let q:=A 12 psT psT;let r:=A 13 psX psX;let s:=A 26 q r;let t:=A 21 psZ psZ;let u:=A 21 ps4 ps4;let v:=A 42 t u;let w:=A 84 s v;A 134 p w
lemma pA3:M 3 2 1 0 0 0 3 0 117 0 0:=R (by decide)
lemma pA4:M 3 2 1 0 0 0 3 0 117 0 1:=R (by decide)
lemma pA5:M 1 4 4 0 10 1 0 0 120 0 0:=P (by decide)
lemma pA6:M 1 4 4 0 10 0 1 0 121 0 0:=P (by decide)
lemma pA7:M 1 2 2 0 2 0 0 0 122 0 0:=P (by decide)
lemma pA8:M 1 2 2 0 2 0 0 0 123 0 0:=P (by decide)
lemma pA9:M 3 2 1 0 0 0 3 0 124 0 0:=R (by decide)
lemma pBa:M 3 2 1 0 0 0 3 0 124 0 1:=R (by decide)
lemma pBb:M 1 4 4 0 10 1 0 0 127 0 0:=P (by decide)
lemma pBc:M 1 4 4 0 10 0 1 0 128 0 0:=P (by decide)
lemma pBd:M 1 2 2 0 2 0 0 0 129 0 0:=P (by decide)
lemma pBe:M 1 2 2 0 2 0 0 0 130 0 0:=P (by decide)
abbrev pBf:=let i:=K 0 pA3 pA4;let j:=K 0 i (N 0 117 0 2 (U (V pc)));let k:=J 0 j (N 0 117 2 0 (U px));let l:=I 0 pA5 pA6;let m:=I 0 pA7 pA8;let n:=K 0 m (N 0 122 0 2 (U (V pb)));let o:=J 0 n (N 0 122 2 0 (U pi));let p:=I 0 l o;let q:=I 0 k p;let r:=K 0 q (N 0 117 0 4 (U (V pco)));let s:=J 1 r (N 0 117 4 0 (U pbl));let t:=K 0 pA9 pBa;let u:=K 0 t (N 0 124 0 2 (U (V pc)));let v:=J 0 u (N 0 124 2 0 (U px));let w:=I 0 pBb pBc;let x:=I 0 pBd pBe;let y:=K 0 x (N 0 129 0 2 (U (V pb)));let z:=J 0 y (N 0 129 2 0 (U pi));let q18:=I 0 w z;let q19:=I 0 v q18;let q20:=K 0 q19 (N 0 124 0 4 (U (V pco)));let q21:=J 1 q20 (N 0 124 4 0 (U pbl));I 1 s q21
abbrev ps5:=C 0 pbX pbX
abbrev ps6:=Z 10 0 0 (U (V (U pc7))) (V (U pc7))
abbrev pkU:=let i:=C 0 ppB ppC;let j:=L 0 po pbJ;let k:=A 0 pja paG;let l:=D 0 j k;let m:=D 0 ps5 ps5;let n:=A 0 l m;let o:=D 0 i n;let p:=F 0 ps6 ps6;let q:=C 0 pbT pcK;let r:=C 1 p q;let s:=D 2 r pjV;A 3 o s
abbrev pkV:=let i:=A 1 pjX pjX;let j:=A 1 pqp pq2;A 3 i j
lemma pBg:M 3 2 1 0 0 0 3 0 131 0 0:=R (by decide)
lemma pBh:M 3 2 1 0 0 0 3 0 131 0 1:=R (by decide)
lemma pBi:M 2 2 1 0 0 0 2 0 134 0 0:=R (by decide)
lemma pBj:M 2 2 1 0 0 0 2 0 134 0 1:=R (by decide)
lemma pBk:M 2 2 1 0 0 0 2 0 136 0 0:=R (by decide)
lemma pBl:M 2 2 1 0 0 0 2 0 136 0 1:=R (by decide)
abbrev pBm:=let i:=K 0 pBg pBh;let j:=K 0 i (N 0 131 0 2 (U (V pc)));let k:=J 0 j (N 0 131 2 0 (U p2));let l:=K 0 pBi pBj;let m:=K 0 l (N 0 134 0 2 (U pa));let n:=J 0 m (N 0 134 2 0 pU);let o:=K 0 pBk pBl;let p:=K 0 o (N 0 136 0 2 pa);let q:=J 0 p (N 0 136 2 0 pp);let r:=I 0 n q;let s:=I 0 k r;let t:=K 0 s (N 0 131 0 4 (U (V pat)));J 1 t (N 0 131 4 0 (U pbr))
lemma pBn:M 2 2 1 0 0 0 2 0 138 0 0:=R (by decide)
lemma pBo:M 2 2 1 0 0 0 2 0 138 0 1:=R (by decide)
lemma pBp:M 2 2 1 0 0 0 2 0 140 0 0:=R (by decide)
lemma pBq:M 2 2 1 0 0 0 2 0 140 0 1:=R (by decide)
lemma pBr:M 2 2 1 0 0 0 2 0 142 0 0:=R (by decide)
lemma pBs:M 2 2 1 0 0 0 2 0 142 0 1:=R (by decide)
lemma pBt:M 2 2 1 0 0 0 2 0 144 0 0:=R (by decide)
lemma pBu:M 2 2 1 0 0 0 2 0 144 0 1:=R (by decide)
abbrev pBv:=let i:=K 0 pBn pBo;let j:=J 0 i (N 0 138 2 0 (U pa));let k:=K 0 pBp pBq;let l:=J 0 k (N 0 140 2 0 (U pa));let m:=I 0 j l;let n:=K 0 m (N 0 138 0 2 (U (V (U pf))));let o:=K 0 n (N 0 138 0 4 (U pj));let p:=K 0 pBr pBs;let q:=J 0 p (N 0 142 2 0 (U pa));let r:=K 0 pBt pBu;let s:=J 0 r (N 0 144 2 0 (U pa));let t:=I 0 q s;let u:=K 0 t (N 0 142 0 2 (U (V (U pf))));let v:=K 0 u (N 0 142 0 4 (U pj));I 0 o v
abbrev pkW:=let i:=A 2 pbR pp5;let j:=A 2 i pij;A 2 j pdT
abbrev ps7:=A 1 pgw pgw
abbrev ps8:=let i:=F 0 pl pL;let j:=E 0 pD pdg;let k:=O 0 i j;let l:=C 0 paV pay;let m:=B 0 l pcM;D 0 k m
abbrev pgQ:=let i:=C 2 ps7 ps7;let j:=A 5 i pqv;let k:=D 1 pfK pqE;let l:=A 1 pq6 k;let m:=C 1 pjC pez;let n:=D 1 m poW;let o:=E 0 n ps8;let p:=C 3 l o;let q:=A 7 p psr;A 13 j q
abbrev ps9:=A 0 poo pky
abbrev pta:=let i:=D 0 pca pca;let j:=O 0 plU pby;let k:=G 0 phc j;E 0 i k
abbrev ptb:=let i:=A 1 ps9 ps9;let j:=A 0 pgm pta;let k:=A 1 pfL pfL;let l:=A 2 j k;A 3 i l
abbrev ptc:=let i:=A 0 pr pr;B 0 i pdk
abbrev ptd:=let i:=A 0 pa3 pa3;let j:=A 1 i pia;let k:=A 1 ptc j;A 1 pdX k
abbrev pBw:=let i:=A 1 ptd ptd;let j:=A 0 pi4 pm5;let k:=C 0 phC px;let l:=D 0 k pce;let m:=A 0 ppm l;let n:=B 0 j m;let o:=A 0 pbS n;let p:=A 0 peF peW;let q:=B 1 p pip;let r:=A 1 pd5 q;let s:=A 2 o r;let t:=A 2 i s;A 4 ptb t
abbrev pte:=let i:=A 1 pr3 pjz;let j:=G 1 pbO pbO;let k:=F 2 pl j;let l:=H 2 pP k;let m:=A 0 pq pbg;let n:=C 0 pkl m;let o:=C 0 pfw pfw;let p:=D 0 n o;let q:=A 1 l p;A 3 i q
abbrev ptf:=B 0 pcx pcb
abbrev pej:=B 1 pdu ptf
abbrev ptg:=D 1 pfp pfp
abbrev pth:=let i:=A 1 pfr pfr;let j:=A 1 i pjB;let k:=A 2 ptg ptg;let l:=A 4 j k;let m:=A 3 pqX prP;A 6 l m
abbrev pBx:=let i:=B 1 pon pip;let j:=A 2 pgn i;let k:=A 0 pbh pba;let l:=O 1 pcT pcS;let m:=L 0 pb paq;let n:=O 0 m pdc;let o:=A 0 n phx;let p:=Z 3 1 0 (U (V (U l))) (V o);let q:=B 1 k p;let r:=A 2 pej q;let s:=A 4 j r;let t:=A 8 pte s;A 13 t pth
abbrev pti:=L 0 pa8 pay
abbrev pkX:=let i:=C 0 pri pti;let j:=C 1 pgJ piP;let k:=C 0 pcD pkF;let l:=D 0 j k;E 1 i l
abbrev ptj:=A 1 pkX pkX
abbrev pkY:=let i:=A 0 prA pkG;B 0 prv i
abbrev ptk:=let i:=D 0 paN pkv;let j:=D 0 pdM pdM;let k:=A 0 i j;A 0 pav k
abbrev pkZ:=let i:=A 27 pBw pBx;let j:=A 2 ptj ptj;let k:=B 0 pqQ pkY;let l:=A 1 pj4 ptk;let m:=D 0 peg peg;let n:=D 0 m phW;let o:=B 0 phW n;let p:=B 0 l o;let q:=A 1 k p;let r:=A 5 j q;A 9 i r
lemma pBy:M 3 2 1 0 0 0 3 0 146 0 0:=R (by decide)
lemma pBz:M 3 2 1 0 0 0 3 0 146 0 1:=R (by decide)
lemma pBA:M 1 4 4 0 10 1 0 0 149 0 0:=P (by decide)
lemma pBB:M 1 4 4 0 10 0 1 0 150 0 0:=P (by decide)
lemma pBC:M 1 2 2 0 2 0 0 0 151 0 0:=P (by decide)
lemma pBD:M 1 2 2 0 2 0 0 0 152 0 0:=P (by decide)
lemma pBE:M 3 2 1 0 0 0 3 0 153 0 0:=R (by decide)
lemma pBF:M 3 2 1 0 0 0 3 0 153 0 1:=R (by decide)
lemma pBG:M 1 4 4 0 10 1 0 0 156 0 0:=P (by decide)
lemma pBH:M 1 4 4 0 10 0 1 0 157 0 0:=P (by decide)
lemma pBI:M 1 2 2 0 2 0 0 0 158 0 0:=P (by decide)
lemma pBJ:M 1 2 2 0 2 0 0 0 159 0 0:=P (by decide)
abbrev pBK:=let i:=K 0 pBy pBz;let j:=K 0 i (N 0 146 0 2 (U (V pc)));let k:=J 0 j (N 0 146 2 0 (U px));let l:=I 0 pBA pBB;let m:=I 0 pBC pBD;let n:=K 0 m (N 0 151 0 2 (U (V pb)));let o:=J 0 n (N 0 151 2 0 (U pi));let p:=I 0 l o;let q:=I 0 k p;let r:=K 0 q (N 0 146 0 4 (U (V pco)));let s:=J 1 r (N 0 146 4 0 (U pbl));let t:=K 0 pBE pBF;let u:=K 0 t (N 0 153 0 2 (U (V pc)));let v:=J 0 u (N 0 153 2 0 (U px));let w:=I 0 pBG pBH;let x:=I 0 pBI pBJ;let y:=K 0 x (N 0 158 0 2 (U (V pb)));let z:=J 0 y (N 0 158 2 0 (U pi));let q18:=I 0 w z;let q19:=I 0 v q18;let q20:=K 0 q19 (N 0 153 0 4 (U (V pco)));let q21:=J 1 q20 (N 0 153 4 0 (U pbl));I 1 s q21
lemma pBL:M 3 2 1 0 0 0 3 0 160 0 0:=R (by decide)
lemma pBM:M 3 2 1 0 0 0 3 0 160 0 1:=R (by decide)
lemma pBN:M 2 2 1 0 0 0 2 0 163 0 0:=R (by decide)
lemma pBO:M 2 2 1 0 0 0 2 0 163 0 1:=R (by decide)
lemma pBP:M 2 2 1 0 0 0 2 0 165 0 0:=R (by decide)
lemma pBQ:M 2 2 1 0 0 0 2 0 165 0 1:=R (by decide)
abbrev pBR:=let i:=K 0 pBL pBM;let j:=K 0 i (N 0 160 0 2 (U (V pc)));let k:=J 0 j (N 0 160 2 0 (U p2));let l:=K 0 pBN pBO;let m:=K 0 l (N 0 163 0 2 (U pa));let n:=J 0 m (N 0 163 2 0 pU);let o:=K 0 pBP pBQ;let p:=K 0 o (N 0 165 0 2 pa);let q:=J 0 p (N 0 165 2 0 pp);let r:=I 0 n q;let s:=I 0 k r;let t:=K 0 s (N 0 160 0 4 (U (V pat)));J 1 t (N 0 160 4 0 (U pbr))
lemma pBS:M 2 2 1 0 0 0 2 0 167 0 0:=R (by decide)
lemma pBT:M 2 2 1 0 0 0 2 0 167 0 1:=R (by decide)
lemma pBU:M 2 2 1 0 0 0 2 0 169 0 0:=R (by decide)
lemma pBV:M 2 2 1 0 0 0 2 0 169 0 1:=R (by decide)
lemma pBW:M 2 2 1 0 0 0 2 0 171 0 0:=R (by decide)
lemma pBX:M 2 2 1 0 0 0 2 0 171 0 1:=R (by decide)
lemma pBY:M 2 2 1 0 0 0 2 0 173 0 0:=R (by decide)
lemma pBZ:M 2 2 1 0 0 0 2 0 173 0 1:=R (by decide)
abbrev pB0:=let i:=K 0 pBS pBT;let j:=J 0 i (N 0 167 2 0 (U pa));let k:=K 0 pBU pBV;let l:=J 0 k (N 0 169 2 0 (U pa));let m:=I 0 j l;let n:=K 0 m (N 0 167 0 2 (U (V (U pf))));let o:=K 0 n (N 0 167 0 4 (U pj));let p:=K 0 pBW pBX;let q:=J 0 p (N 0 171 2 0 (U pa));let r:=K 0 pBY pBZ;let s:=J 0 r (N 0 173 2 0 (U pa));let t:=I 0 q s;let u:=K 0 t (N 0 171 0 2 (U (V (U pf))));let v:=K 0 u (N 0 171 0 4 (U pj));I 0 o v
abbrev pB1:=let i:=K 3 pBf (N 0 117 0 8 (U (V pkU)));let j:=J 5 i (N 0 117 9 0 (U pkV));let k:=J 1 pBv (N 0 138 4 0 (U pz));let l:=I 1 pBm k;let m:=K 3 l (N 0 131 0 8 (U (V pge)));let n:=J 6 m (N 0 131 9 0 (U pkW));let o:=I 11 j n;let p:=K 22 o (N 0 117 0 17 (U (V (U pgQ))));let q:=J 45 p (N 0 117 19 0 (U pkZ));let r:=K 3 pBK (N 0 146 0 8 (U (V pkU)));let s:=J 5 r (N 0 146 9 0 (U pkV));let t:=J 1 pB0 (N 0 167 4 0 (U pz));let u:=I 1 pBR t;let v:=K 3 u (N 0 160 0 8 (U (V pge)));let w:=J 6 v (N 0 160 9 0 (U pkW));let x:=I 11 s w;let y:=K 22 x (N 0 146 0 17 (U (V (U pgQ))));let z:=J 45 y (N 0 146 19 0 (U pkZ));I 88 q z
abbrev pk0:=B 0 pb6 par
abbrev ptl:=H 0 pcw pcw
abbrev pk1:=G 0 pmZ ptl
abbrev ptm:=D 1 pcU peT
abbrev ptn:=let i:=O 0 poK pcp;let j:=B 1 pL psb;let k:=B 0 j pcM;D 1 i k
abbrev pto:=let i:=A 1 pej pf8;A 3 pig i
abbrev ptp:=let i:=F 0 paI paI;let j:=F 0 paZ paZ;let k:=H 0 i j;let l:=G 0 pmZ k;G 0 ptl l
abbrev pB2:=let i:=L 1 pM ptm;let j:=C 1 pm paD;let k:=A 1 pep paX;let l:=B 2 paQ k;let m:=D 2 j l;let n:=B 0 m p1;let o:=D 3 i n;let p:=E 1 o ptn;let q:=C 3 p pkI;let r:=B 1 pai pha;let s:=D 1 pdm r;let t:=B 0 s paO;let u:=A 0 t prM;let v:=E 0 u ptp;let w:=A 1 pto v;A 7 q w
abbrev ptq:=let i:=A 0 phZ phZ;A 0 pdr i
abbrev pk2:=C 0 pbk pbk
abbrev ptr:=let i:=D 2 pgm poC;let j:=B 0 i pcH;let k:=A 0 pkC poE;C 0 j k
abbrev pB3:=let i:=C 2 pkK pkK;let j:=B 1 ptq pei;let k:=C 0 pl0 phE;let l:=C 0 ppy peV;let m:=D 0 k l;let n:=C 0 pe1 pms;let o:=D 0 n pk2;let p:=A 1 m o;let q:=B 2 j p;let r:=A 4 i q;let s:=A 2 pkL ppV;let t:=A 2 psS s;let u:=A 4 ptr t;A 7 r u
abbrev pts:=let i:=O 0 pbu pp;let j:=B 0 i p9;D 1 phi j
abbrev ptt:=let i:=A 2 pj9 ped;let j:=C 0 pb4 pg4;let k:=G 0 pma pan;let l:=E 0 pts k;let m:=D 1 j l;let n:=C 0 pdN pdN;let o:=D 0 pkS n;let p:=A 1 m o;B 3 i p
abbrev ptu:=let i:=F 0 pA pA;let j:=H 0 psV i;let k:=G 0 pcI pnC;let l:=B 0 j k;B 1 pqe l
abbrev pk3:=let i:=C 0 pkD pkD;let j:=E 0 pk0 pk1;let k:=C 0 pk0 pk0;let l:=A 0 pk1 pk1;let m:=B 0 k l;let n:=B 0 j m;let o:=A 0 i n;let p:=A 16 o pB2;let q:=A 15 p pB3;let r:=A 6 ptt ptt;let s:=A 3 pf1 pj5;let t:=A 6 s pdD;let u:=A 12 r t;let v:=A 2 ptu ptu;let w:=A 2 prY pi7;let x:=B 0 w pkY;let y:=B 0 pks poL;let z:=A 1 x y;let q18:=A 5 v z;let q19:=A 9 u q18;A 33 q q19
abbrev ptv:=A 64 pk3 pk3
lemma pB4:M 3 2 1 0 0 0 3 0 175 0 0:=R (by decide)
lemma pB5:M 3 2 1 0 0 0 3 0 175 0 1:=R (by decide)
lemma pB6:M 1 4 4 0 10 1 0 0 178 0 0:=P (by decide)
lemma pB7:M 1 4 4 0 10 0 1 0 179 0 0:=P (by decide)
lemma pB8:M 1 2 2 0 2 0 0 0 180 0 0:=P (by decide)
lemma pB9:M 1 2 2 0 2 0 0 0 181 0 0:=P (by decide)
lemma pCa:M 3 2 1 0 0 0 3 0 182 0 0:=R (by decide)
lemma pCb:M 3 2 1 0 0 0 3 0 182 0 1:=R (by decide)
lemma pCc:M 1 4 4 0 10 1 0 0 185 0 0:=P (by decide)
lemma pCd:M 1 4 4 0 10 0 1 0 186 0 0:=P (by decide)
lemma pCe:M 1 2 2 0 2 0 0 0 187 0 0:=P (by decide)
lemma pCf:M 1 2 2 0 2 0 0 0 188 0 0:=P (by decide)
abbrev pCg:=let i:=K 0 pB4 pB5;let j:=K 0 i (N 0 175 0 2 (U (V pc)));let k:=J 0 j (N 0 175 2 0 (U px));let l:=I 0 pB6 pB7;let m:=I 0 pB8 pB9;let n:=K 0 m (N 0 180 0 2 (U (V pb)));let o:=J 0 n (N 0 180 2 0 (U pi));let p:=I 0 l o;let q:=I 0 k p;let r:=K 0 q (N 0 175 0 4 (U (V pco)));let s:=J 1 r (N 0 175 4 0 (U pbl));let t:=K 0 pCa pCb;let u:=K 0 t (N 0 182 0 2 (U (V pc)));let v:=J 0 u (N 0 182 2 0 (U px));let w:=I 0 pCc pCd;let x:=I 0 pCe pCf;let y:=K 0 x (N 0 187 0 2 (U (V pb)));let z:=J 0 y (N 0 187 2 0 (U pi));let q18:=I 0 w z;let q19:=I 0 v q18;let q20:=K 0 q19 (N 0 182 0 4 (U (V pco)));let q21:=J 1 q20 (N 0 182 4 0 (U pbl));I 1 s q21
lemma pCh:M 3 2 1 0 0 0 3 0 189 0 0:=R (by decide)
lemma pCi:M 3 2 1 0 0 0 3 0 189 0 1:=R (by decide)
lemma pCj:M 2 2 1 0 0 0 2 0 192 0 0:=R (by decide)
lemma pCk:M 2 2 1 0 0 0 2 0 192 0 1:=R (by decide)
lemma pCl:M 2 2 1 0 0 0 2 0 194 0 0:=R (by decide)
lemma pCm:M 2 2 1 0 0 0 2 0 194 0 1:=R (by decide)
abbrev pCn:=let i:=K 0 pCh pCi;let j:=K 0 i (N 0 189 0 2 (U (V pc)));let k:=J 0 j (N 0 189 2 0 (U p2));let l:=K 0 pCj pCk;let m:=K 0 l (N 0 192 0 2 (U pa));let n:=J 0 m (N 0 192 2 0 pU);let o:=K 0 pCl pCm;let p:=K 0 o (N 0 194 0 2 pa);let q:=J 0 p (N 0 194 2 0 pp);let r:=I 0 n q;let s:=I 0 k r;let t:=K 0 s (N 0 189 0 4 (U (V pat)));J 1 t (N 0 189 4 0 (U pbr))
lemma pCo:M 2 2 1 0 0 0 2 0 196 0 0:=R (by decide)
lemma pCp:M 2 2 1 0 0 0 2 0 196 0 1:=R (by decide)
lemma pCq:M 2 2 1 0 0 0 2 0 198 0 0:=R (by decide)
lemma pCr:M 2 2 1 0 0 0 2 0 198 0 1:=R (by decide)
lemma pCs:M 2 2 1 0 0 0 2 0 200 0 0:=R (by decide)
lemma pCt:M 2 2 1 0 0 0 2 0 200 0 1:=R (by decide)
lemma pCu:M 2 2 1 0 0 0 2 0 202 0 0:=R (by decide)
lemma pCv:M 2 2 1 0 0 0 2 0 202 0 1:=R (by decide)
abbrev pCw:=let i:=K 0 pCo pCp;let j:=J 0 i (N 0 196 2 0 (U pa));let k:=K 0 pCq pCr;let l:=J 0 k (N 0 198 2 0 (U pa));let m:=I 0 j l;let n:=K 0 m (N 0 196 0 2 (U (V (U pf))));let o:=K 0 n (N 0 196 0 4 (U pj));let p:=K 0 pCs pCt;let q:=J 0 p (N 0 200 2 0 (U pa));let r:=K 0 pCu pCv;let s:=J 0 r (N 0 202 2 0 (U pa));let t:=I 0 q s;let u:=K 0 t (N 0 200 0 2 (U (V (U pf))));let v:=K 0 u (N 0 200 0 4 (U pj));I 0 o v
lemma pCx:M 3 2 1 0 0 0 3 0 204 0 0:=R (by decide)
lemma pCy:M 3 2 1 0 0 0 3 0 204 0 1:=R (by decide)
lemma pCz:M 2 2 1 0 0 0 2 0 207 0 0:=R (by decide)
lemma pCA:M 2 2 1 0 0 0 2 0 207 0 1:=R (by decide)
lemma pCB:M 2 2 1 0 0 0 2 0 209 0 0:=R (by decide)
lemma pCC:M 2 2 1 0 0 0 2 0 209 0 1:=R (by decide)
abbrev pCD:=let i:=K 0 pCx pCy;let j:=J 0 i (N 0 204 2 0 (U (V pc)));let k:=K 1 j (N 0 204 0 2 (V (U pbs)));let l:=K 0 pCz pCA;let m:=K 0 l (N 0 207 0 2 pk);let n:=J 0 m (N 0 207 2 0 (U po));let o:=K 0 pCB pCC;let p:=K 0 o (N 0 209 0 2 pk);let q:=J 0 p (N 0 209 2 0 (U po));let r:=I 0 n q;let s:=I 0 k r;let t:=K 0 s (N 0 204 0 4 (U (V p6)));J 0 t (N 0 204 4 0 (U pcC))
lemma pCE:M 2 2 1 0 0 0 2 0 211 0 0:=R (by decide)
lemma pCF:M 2 2 1 0 0 0 2 0 211 0 1:=R (by decide)
lemma pCG:M 2 2 1 0 0 0 2 0 213 0 0:=R (by decide)
lemma pCH:M 2 2 1 0 0 0 2 0 213 0 1:=R (by decide)
lemma pCI:M 2 2 1 0 0 0 2 0 215 0 0:=R (by decide)
lemma pCJ:M 2 2 1 0 0 0 2 0 215 0 1:=R (by decide)
lemma pCK:M 2 2 1 0 0 0 2 0 217 0 0:=R (by decide)
lemma pCL:M 2 2 1 0 0 0 2 0 217 0 1:=R (by decide)
abbrev pCM:=let i:=K 0 pCE pCF;let j:=K 0 i (N 0 211 0 2 pk);let k:=J 0 j (N 0 211 2 0 (U po));let l:=K 0 pCG pCH;let m:=K 0 l (N 0 213 0 2 pk);let n:=J 0 m (N 0 213 2 0 (U po));let o:=I 0 k n;let p:=K 0 o (N 0 211 0 4 (U pl));let q:=K 0 pCI pCJ;let r:=K 0 q (N 0 215 0 2 pa);let s:=J 0 r (N 0 215 2 0 (U pm));let t:=K 0 pCK pCL;let u:=K 0 t (N 0 217 0 2 pk);let v:=J 0 u (N 0 217 2 0 (U po));let w:=I 0 s v;let x:=K 0 w (N 0 215 0 4 (U paf));I 0 p x
abbrev ptw:=C 0 p3 p3
abbrev pk4:=let i:=D 2 pgm piz;let j:=G 0 prr psL;B 0 i j
lemma pCN:M 3 2 1 0 0 0 3 0 219 0 0:=R (by decide)
lemma pCO:M 3 2 1 0 0 0 3 0 219 0 1:=R (by decide)
lemma pCP:M 2 2 1 0 0 0 2 0 222 0 0:=R (by decide)
lemma pCQ:M 2 2 1 0 0 0 2 0 222 0 1:=R (by decide)
lemma pCR:M 2 2 1 0 0 0 2 0 224 0 0:=R (by decide)
lemma pCS:M 2 2 1 0 0 0 2 0 224 0 1:=R (by decide)
abbrev pCT:=let i:=K 0 pCN pCO;let j:=K 0 i (N 0 219 0 2 (U (V pw)));let k:=J 0 j (N 0 219 2 0 (U pV));let l:=K 0 pCP pCQ;let m:=K 0 l (N 0 222 0 2 pa);let n:=J 0 m (N 0 222 2 0 pp);let o:=K 0 pCR pCS;let p:=K 0 o (N 0 224 0 2 pa);let q:=J 0 p (N 0 224 2 0 pp);let r:=I 0 n q;let s:=I 0 k r;let t:=K 0 s (N 0 219 0 4 (U (V p6)));J 0 t (N 0 219 4 0 (U pjW))
lemma pCU:M 2 2 1 0 0 0 2 0 226 0 0:=R (by decide)
lemma pCV:M 2 2 1 0 0 0 2 0 226 0 1:=R (by decide)
lemma pCW:M 2 2 1 0 0 0 2 0 228 0 0:=R (by decide)
lemma pCX:M 2 2 1 0 0 0 2 0 228 0 1:=R (by decide)
lemma pCY:M 2 2 1 0 0 0 2 0 230 0 0:=R (by decide)
lemma pCZ:M 2 2 1 0 0 0 2 0 230 0 1:=R (by decide)
lemma pC0:M 2 2 1 0 0 0 2 0 232 0 0:=R (by decide)
lemma pC1:M 2 2 1 0 0 0 2 0 232 0 1:=R (by decide)
abbrev pC2:=let i:=K 0 pCU pCV;let j:=J 0 i (N 0 226 2 0 (U pa));let k:=K 0 pCW pCX;let l:=J 0 k (N 0 228 2 0 (U pa));let m:=I 0 j l;let n:=K 0 m (N 0 226 0 2 (U (V (U pf))));let o:=K 0 n (N 0 226 0 4 (U pj));let p:=K 0 pCY pCZ;let q:=J 0 p (N 0 230 2 0 (U pa));let r:=K 0 pC0 pC1;let s:=J 0 r (N 0 232 2 0 (U pa));let t:=I 0 q s;let u:=K 0 t (N 0 230 0 2 (U (V (U pf))));let v:=K 0 u (N 0 230 0 4 (U pj));I 0 o v
abbrev ptx:=A 1 pcL psi
abbrev pty:=A 3 pd1 ppd
abbrev ptz:=C 1 peu paD
abbrev pC3:=let i:=B 1 ptz paL;let j:=C 2 pe6 i;let k:=D 1 j piP;let l:=B 0 k pcH;let m:=B 0 p6 pbn;let n:=B 0 pfZ pbf;let o:=C 0 m n;let p:=C 1 pcV peI;let q:=G 0 prf pgx;let r:=B 0 p q;let s:=A 1 pic piQ;let t:=C 1 r s;let u:=D 3 o t;C 3 l u
abbrev pC4:=let i:=D 0 pjR ptw;let j:=J 1 pCM (N 0 211 4 0 (U i));let k:=I 1 pCD j;let l:=K 3 k (N 0 204 0 8 (U (V pk4)));let m:=J 5 l (N 0 204 9 0 (U pov));let n:=J 1 pC2 (N 0 226 4 0 (U pgO));let o:=I 1 pCT n;let p:=K 3 o (N 0 219 0 8 (U (V ptx)));let q:=A 5 prN pty;let r:=J 5 p (N 0 219 9 0 (U q));let s:=I 9 m r;let t:=A 5 pC3 prd;let u:=B 0 pek paf;let v:=C 0 u plA;let w:=D 3 v poU;let x:=B 0 w pdS;let y:=C 3 x ptx;let z:=A 1 pjG pdW;let q18:=A 2 z pi3;let q19:=A 4 y q18;let q20:=A 10 t q19;K 21 s (N 0 204 0 17 (U (V (U q20))))
abbrev ptA:=let i:=X 1 1 1 (V pbO) pbO;let j:=F 2 pac i;H 2 p5 j
abbrev ptB:=let i:=Z 9 1 0 (V pps) (V (U pbo));let j:=D 0 i pfH;Z 4 2 1 (U (V (U ptA))) (V (U j))
abbrev ptC:=B 3 pr4 ptB
abbrev ptD:=A 0 pcJ po9
abbrev ptE:=let i:=A 1 pd1 ptD;let j:=A 1 psy poO;A 3 i j
abbrev ptF:=Z 0 1 1 (U (V (U pz))) (V (U pz))
abbrev pk5:=B 1 pmu plR
abbrev pC5:=let i:=A 2 pr2 pkd;let j:=A 5 ptE i;let k:=Z 36 2 1 (V ptF) (V (U peh));let l:=C 2 phr piy;let m:=D 1 l pk5;let n:=C 0 pef pgP;let o:=H 0 pgF pgF;let p:=G 0 n o;let q:=B 0 m p;let r:=B 3 k q;let s:=A 1 pqP ptk;let t:=B 3 s prm;let u:=A 6 r t;A 12 j u
abbrev pC6:=let i:=K 3 pCg (N 0 175 0 8 (U (V pkU)));let j:=J 5 i (N 0 175 9 0 (U pkV));let k:=J 1 pCw (N 0 196 4 0 (U pz));let l:=I 1 pCn k;let m:=K 3 l (N 0 189 0 8 (U (V pge)));let n:=J 6 m (N 0 189 9 0 (U pkW));let o:=I 11 j n;let p:=K 22 o (N 0 175 0 17 (U (V (U pgQ))));let q:=J 45 p (N 0 175 19 0 (U pkZ));let r:=A 0 pf9 pf9;let s:=A 3 r pkM;let t:=A 3 ptC s;let u:=A 0 psq pnn;let v:=A 0 pj7 u;let w:=A 3 pte v;let x:=A 9 t w;let y:=A 4 x prg;let z:=A 23 y pC5;let q18:=J 45 pC4 (N 0 204 19 0 (U z));I 85 q q18
abbrev pgR:=A 0 pjm piL
abbrev ptG:=let i:=A 5 pqT pgR;let j:=A 1 pcL pdw;let k:=A 0 pkw pkp;let l:=C 0 j k;let m:=A 4 l prX;A 7 i m
abbrev ptH:=let i:=C 0 piC pro;let j:=C 0 pa2 pv;let k:=D 0 j pby;let l:=A 1 pc9 k;let m:=B 1 pfG l;D 1 i m
abbrev ptI:=let i:=B 1 pe9 pea;let j:=D 1 i pmH;let k:=A 3 ptH j;let l:=B 5 pkx k;let m:=D 0 peg pgP;let n:=F 0 pbc pbc;let o:=H 0 n pcw;let p:=A 0 o prB;let q:=B 0 m p;let r:=B 0 pkE q;A 2 l r
abbrev ptJ:=let i:=A 2 pdV pdV;let j:=A 4 i psY;A 7 j ptI
abbrev ptK:=let i:=A 15 ptG ptG;let j:=A 15 ptJ ptJ;let k:=A 30 i j;A 60 pk3 k
abbrev ptL:=A 0 pad pad
abbrev ptM:=let i:=C 0 phA psJ;D 1 i pbU
abbrev ptN:=F 0 pbg p9
abbrev pk6:=B 0 pa0 peQ
abbrev ptO:=let i:=A 0 pcZ pc3;let j:=E 0 peG i;let k:=A 0 j pk6;let l:=A 1 pkP psM;A 2 k l
abbrev pC7:=let i:=A 1 pfg pbl;let j:=C 0 p6 p6;let k:=A 0 j ptL;let l:=A 0 i k;let m:=A 1 ptM ptM;let n:=B 2 l m;let o:=A 0 pdm pa7;let p:=A 0 pO o;let q:=A 0 pqI p;let r:=D 0 pcN ptN;let s:=D 0 pnk pP;let t:=D 0 r s;let u:=A 0 pav t;let v:=A 1 q u;let w:=A 2 v ptO;A 4 n w
abbrev ptP:=let i:=A 0 pnz pbR;let j:=A 0 psO prb;A 0 i j
abbrev ptQ:=let i:=B 0 pfZ pdA;let j:=C 0 pmA i;let k:=E 0 pZ pbD;let l:=B 0 paL pA;let m:=D 1 k l;let n:=C 1 paL paL;let o:=A 0 n pcr;let p:=C 2 m o;let q:=D 3 j p;let r:=B 3 ptP q;let s:=C 1 pbq pb4;let t:=A 0 s psK;let u:=A 2 t pkQ;let v:=A 3 pjj u;A 4 r v
abbrev ptR:=let i:=C 0 pK pbd;D 0 i p6
abbrev pk7:=let i:=G 0 psw pgx;let j:=A 0 ptR i;D 0 psA j
abbrev pgS:=A 2 pdV pee
abbrev pk8:=Z 0 1 1 (V (U pgO)) (U (V (U pz)))
abbrev pC8:=let i:=A 0 pfR pgu;let j:=B 2 i pk8;let k:=A 1 pcJ pcJ;let l:=A 1 k pcG;let m:=A 3 j l;let n:=A 2 pgG ped;let o:=A 1 pf7 pio;let p:=A 3 n o;let q:=A 5 m p;let r:=A 5 pnP pjm;let s:=A 3 pks pfu;let t:=A 4 r s;A 9 q t
abbrev ptS:=let i:=C 0 pb8 pb8;let j:=D 0 i pdG;let k:=D 0 pgB pgC;A 0 j k
abbrev pk9:=let i:=A 7 pC7 ptQ;let j:=A 1 pkJ pk7;let k:=C 2 pgL j;let l:=A 3 k prx;let m:=C 2 pbM pn2;let n:=D 3 m ppa;let o:=A 5 pkR n;let p:=C 6 pgH o;let q:=A 4 p pgS;let r:=A 10 l q;let s:=A 15 i r;let t:=Z 2 1 1 (U (V (U pkP))) (V (U prj));let u:=A 2 piK t;let v:=A 1 u pgN;let w:=B 0 ps0 ptS;let x:=A 2 v w;let y:=A 3 pjd pjd;let z:=A 6 x y;let q18:=A 11 pC8 z;A 30 s q18
abbrev ptT:=A 1 prh pgo
abbrev ptU:=A 0 pkC pkp
abbrev ptV:=let i:=A 0 pbc pbc;let j:=B 0 pbe i;let k:=B 0 pdA pm0;let l:=A 0 j k;let m:=A 0 pkL l;A 0 m piL
abbrev pC9:=let i:=D 0 pjp pfz;let j:=A 0 i psI;let k:=B 0 prL j;let l:=A 0 pe3 pcK;let m:=B 0 l pbk;let n:=A 0 m ppH;let o:=A 1 n pdW;let p:=A 1 ptT o;let q:=A 3 k p;let r:=A 7 q ptQ;let s:=C 0 ptU ptU;let t:=A 0 s ptV;let u:=B 2 pjq pdR;let v:=D 1 u pkS;let w:=A 3 ptH v;let x:=B 5 pkE w;let y:=A 7 prW x;let z:=A 13 t y;A 13 r z
abbrev pla:=A 0 pdJ ptL
abbrev ptW:=A 0 pW pW
abbrev ptX:=C 0 pgJ pgJ
abbrev pDa:=let i:=A 1 ptT pfQ;let j:=A 3 pgv i;let k:=B 2 pla poR;let l:=E 1 poP pse;let m:=A 1 k l;let n:=C 0 p2 pn;let o:=D 0 n ptW;let p:=E 0 paL o;let q:=A 0 pG pG;let r:=O 0 p q;let s:=D 0 ptX ptX;let t:=E 0 r s;let u:=A 1 pq1 t;let v:=A 3 m u;A 6 j v
abbrev plb:=A 2 pj3 pj3
abbrev ptY:=let i:=B 0 phP paO;let j:=B 0 pbb pci;let k:=C 0 i j;let l:=D 1 k psd;A 2 poA l
abbrev ptZ:=A 0 pos pnO
abbrev pt0:=D 1 pdi pmH
abbrev pDb:=let i:=D 0 pcp pcp;let j:=D 0 pdi i;let k:=E 1 prZ j;let l:=B 2 k ptY;let m:=A 4 plb l;let n:=A 0 pgl ptZ;let o:=A 2 pt0 pt0;let p:=B 4 n o;let q:=A 1 pgl pei;let r:=C 0 p5 pd9;let s:=A 0 pkl pcz;let t:=B 0 s pgu;let u:=D 1 r t;let v:=A 1 u pkB;let w:=B 2 q v;let x:=A 4 p w;A 9 m x
abbrev pDc:=let i:=I 110 pyY pzy;let j:=A 74 pqM pqM;let k:=K 148 i (N 0 0 0 35 (U (V (U j))));let l:=I 274 k pAM;let m:=A 82 psg psg;let n:=A 86 pst pst;let o:=A 172 m n;let p:=C 261 o pA2;let q:=K 597 l (N 0 0 0 71 (U (V p)));let r:=K 128 pB1 (N 0 117 0 35 (U (V (U ptv))));let s:=K 124 pC6 (N 0 175 0 35 (U (V (U ptK))));let t:=I 297 r s;let u:=A 59 pk9 pk9;let v:=A 128 u ptv;let w:=A 17 pDa pDb;let x:=A 30 pC9 w;let y:=A 55 pk9 x;let z:=A 124 y ptK;let q18:=C 238 v z;let q19:=K 484 t (N 0 117 0 71 (U (V q18)));I 1085 q q19
abbrev pt1:=let i:=A 0 pdb pqj;let j:=C 0 i pcn;A 1 j pjz
abbrev plc:=C 0 paC pc6
abbrev pt2:=let i:=A 0 pbW pbi;let j:=A 0 paB pbG;let k:=B 0 i j;let l:=A 0 pF pF;let m:=A 0 px l;let n:=D 0 p2 p2;let o:=A 0 pde n;let p:=B 0 m o;let q:=A 0 k p;A 0 pjD q
abbrev pDd:=let i:=A 1 pt1 pt1;let j:=D 0 plc pta;let k:=D 2 pp2 pqY;let l:=A 3 j k;let m:=B 3 i l;let n:=A 1 pt2 pt2;let o:=A 1 pjJ pjJ;let p:=C 0 pbx paE;let q:=C 0 ps pF;let r:=D 0 q pho;let s:=A 0 r phJ;let t:=B 0 p s;let u:=A 0 pbm t;let v:=A 1 o u;let w:=A 3 n v;A 5 m w
abbrev pt3:=let i:=C 0 pmf pgK;let j:=A 0 pki psB;A 0 i j
abbrev pt4:=Z 9 0 0 (U pdy) pE
abbrev pDe:=let i:=H 0 pt4 pt4;let j:=A 1 i ph7;let k:=B 1 pt3 j;let l:=A 0 pfh pfh;let m:=C 0 l plu;let n:=D 3 m pbN;let o:=E 0 n ppp;let p:=B 3 k o;let q:=A 2 pp6 pnm;let r:=A 2 q pkN;let s:=A 6 p r;let t:=A 11 pDd s;A 22 t pgQ
abbrev pt5:=A 0 pdY pbQ
abbrev pt6:=let i:=F 0 pL py;let j:=O 1 i pqJ;let k:=C 0 pG pci;let l:=L 0 pcm pdv;let m:=G 0 piv l;let n:=C 0 k m;let o:=X 6 0 0 (V pkz) n;let p:=B 0 j o;B 1 pt5 p
abbrev pt7:=let i:=F 0 paO paO;D 0 i pgI
abbrev pDf:=let i:=A 1 pdY pdY;let j:=A 2 psl pjL;let k:=A 2 i j;let l:=A 4 ptb k;let m:=A 2 pgn pgn;let n:=A 2 pej pej;let o:=A 4 m n;let p:=A 8 ptC o;let q:=A 13 p pth;let r:=A 27 l q;let s:=A 2 pt6 pt6;let t:=D 0 pjc peg;let u:=D 0 t pt7;let v:=B 0 pt7 u;let w:=B 0 pjj v;let x:=A 1 pgS w;let y:=A 5 s x;A 9 r y
abbrev pDg:=let i:=C 0 ph1 ph1;let j:=A 0 i ph4;let k:=A 1 j psz;let l:=C 0 pU pX;let m:=D 1 l ppz;let n:=E 0 m pau;let o:=D 1 pnS n;let p:=B 0 o pcH;let q:=B 1 k p;let r:=A 0 pdb pbG;let s:=C 0 r pnv;let t:=A 0 s pqc;let u:=D 0 ptN paN;let v:=D 0 pP pP;let w:=D 0 u v;let x:=A 0 pav w;let y:=A 1 t x;let z:=A 2 y ptO;A 3 q z
abbrev pt8:=A 0 ppU pdx
abbrev pDh:=let i:=A 1 pk7 pk7;let j:=L 1 pae ptm;let k:=E 0 paa paO;let l:=D 0 j k;let m:=B 0 l pcH;let n:=C 1 i m;let o:=A 0 pdF pdF;let p:=A 0 o pgD;let q:=A 2 p pk8;let r:=B 0 prk pgA;let s:=B 2 q r;let t:=A 4 n s;let u:=F 0 peB pam;let v:=C 0 pa4 pa4;let w:=C 0 u v;let x:=A 2 w ped;let y:=E 3 psU x;let z:=B 0 y pkY;let q18:=A 4 ptr z;A 7 t q18
abbrev pDi:=let i:=C 0 poG phU;let j:=C 0 pgz i;let k:=C 0 prU pfR;let l:=C 0 pji pji;let m:=D 0 k l;let n:=E 0 j m;let o:=A 3 n psm;let p:=A 0 pbQ pbQ;let q:=A 2 p pkO;let r:=A 2 o q;let s:=B 1 pfk pen;let t:=A 2 pad s;let u:=A 1 t pgf;let v:=B 3 u ptB;let w:=A 3 v pqD;let x:=B 1 pd0 peb;let y:=A 6 x pto;let z:=A 8 w y;A 17 r z
abbrev pt9:=let i:=A 0 pbR pbR;let j:=A 0 pla i;let k:=A 1 ph3 pn7;B 1 j k
abbrev pua:=let i:=C 0 phG pgE;let j:=A 1 phG phG;let k:=A 0 pgE pgE;let l:=A 0 j k;B 2 i l
abbrev pgT:=let i:=B 0 phB pbi;let j:=A 0 pjF i;let k:=C 0 pe6 j;let l:=D 3 k pfV;let m:=B 0 l pdE;let n:=B 3 ptP m;let o:=B 1 pgG pt8;let p:=A 3 o pf1;let q:=A 4 n p;let r:=A 7 pDg q;let s:=A 14 r pDh;let t:=A 1 pt9 pt9;let u:=A 0 pua ptV;let v:=A 3 t u;let w:=A 5 pDi v;A 27 s w
abbrev pub:=C 0 pmS pfd
abbrev pld:=let i:=F 0 pr pW;C 0 i pub
abbrev puc:=D 1 pld pku
abbrev pud:=A 0 pcm pcm
abbrev pDj:=let i:=E 0 pmG pdy;let j:=F 1 pE i;let k:=C 0 pia pud;let l:=O 1 j k;let m:=H 0 pl5 ppl;let n:=G 0 m phQ;let o:=D 0 pl6 phm;let p:=C 0 n o;let q:=D 0 pgI p;let r:=L 0 pdd phH;let s:=D 0 pl2 pbX;let t:=F 0 s pmo;let u:=D 0 r t;let v:=D 0 u pmV;let w:=A 0 q v;B 0 l w
abbrev pDk:=let i:=A 1 pgw puc;let j:=D 0 pmz plG;let k:=L 0 pae j;let l:=B 0 pgy paO;let m:=D 1 k l;let n:=L 0 paE paH;let o:=H 0 pfN n;let p:=D 0 plc pqf;let q:=D 0 o p;let r:=E 0 m q;let s:=C 1 i r;let t:=A 0 pq8 pud;let u:=A 0 ptc t;let v:=A 0 pfF u;let w:=B 0 pnw ph9;let x:=A 2 ptW w;let y:=A 0 pK pK;let z:=A 0 y pfD;let q18:=A 0 x z;let q19:=A 2 pdX q18;let q20:=A 2 v q19;let q21:=B 2 q20 pDj;A 4 s q21
abbrev pDl:=let i:=C 1 pb5 pl1;let j:=C 0 pcR pcR;let k:=B 1 paU peM;let l:=D 1 j k;let m:=B 1 pe4 l;let n:=D 2 i m;let o:=B 0 n pdS;let p:=C 0 o pgH;let q:=A 0 pil pj6;let r:=A 1 ptD q;let s:=A 2 r pee;let t:=A 4 p s;A 7 pDk t
abbrev pDm:=let i:=A 1 prS pz;let j:=B 1 prV i;let k:=B 1 pbB pc5;let l:=X 2 0 0 (V pan) pan;let m:=A 0 pan l;let n:=A 0 k m;let o:=A 1 n pj8;let p:=B 3 j o;let q:=B 0 pe7 pb8;let r:=A 1 q pea;let s:=A 2 r pk8;let t:=B 0 s ptS;A 4 p t
abbrev pDn:=let i:=O 0 pmO p6;let j:=C 0 p7 p0;let k:=D 0 j pad;let l:=A 0 i k;let m:=B 1 l pt3;let n:=O 0 pmB pmO;let o:=D 0 n pki;let p:=A 0 pmW o;let q:=B 1 pmA p;let r:=A 1 q pra;let s:=B 2 m r;let t:=A 3 s pua;A 6 pDm t
abbrev pDo:=let i:=A 1 pcv pcv;let j:=A 2 i psF;let k:=B 2 pt5 prG;let l:=A 3 j k;let m:=A 7 l ptI;let n:=A 3 pkX pgM;let o:=A 0 plC pkq;let p:=A 0 pd9 o;let q:=A 1 p peh;let r:=B 2 q ptY;let s:=A 3 n r;let t:=A 4 pgS pgS;let u:=A 8 s t;A 15 m u
abbrev pgU:=let i:=A 14 pDl pDn;A 29 i pDo
lemma pDp:Aug 1 9 9 0 36 0 5:=matrix_leaf (by decide)
abbrev pDq:=let i:=C 1 paR paR;let j:=A 1 i paS;let k:=A 0 j pak;let l:=C 3 pb5 k;let m:=A 1 pev pev;let n:=B 2 plj m;let o:=D 3 l n;let p:=B 0 pi pX;let q:=L 0 p phR;let r:=H 0 pnW q;let s:=F 0 pH pcU;let t:=L 0 pbE pbZ;let u:=H 0 s t;let v:=G 0 pDp u;let w:=G 0 r v;let x:=D 0 pf2 w;E 0 o x
abbrev pue:=let i:=O 0 prq pnX;D 0 pf2 i
abbrev puf:=let i:=C 0 pby pmb;let j:=D 1 phd phz;let k:=A 2 pg9 j;let l:=B 3 pa5 k;let m:=D 3 i l;E 0 m pue
abbrev pDr:=let i:=B 1 pbC pbT;let j:=L 2 pw plD;let k:=O 2 peA j;let l:=E 0 k peQ;let m:=B 2 i l;let n:=G 0 pb9 peS;let o:=E 0 plW n;let p:=B 2 pjP o;let q:=A 3 m p;let r:=A 0 q piR;let s:=A 0 piF pfz;let t:=A 1 s pt8;A 2 r t
abbrev pDs:=let i:=D 0 pld piE;let j:=D 0 prp psj;let k:=A 0 i j;let l:=C 0 pcQ pao;let m:=C 0 plK l;let n:=A 0 pgx ptR;let o:=A 0 pmW n;let p:=A 1 m o;let q:=A 1 puc p;let r:=C 2 k q;let s:=A 3 r prs;let t:=C 3 pDq puf;let u:=A 9 t pDr;A 18 s u
abbrev pDt:=let i:=B 0 pc9 pmE;let j:=D 0 plc i;let k:=C 0 peC pcK;let l:=C 1 pnl k;let m:=D 2 l pej;let n:=A 3 j m;let o:=A 0 ph0 pja;let p:=B 0 pjF o;let q:=C 0 pcn p;let r:=D 1 q pd4;let s:=L 0 pQ pbA;let t:=B 0 poV pru;let u:=B 0 s t;let v:=D 1 u pbL;let w:=A 1 r v;C 2 n w
abbrev ple:=B 0 pbH pqo
abbrev pug:=let i:=A 0 pbm ple;A 1 ppE i
abbrev puh:=let i:=A 1 pqN pbK;A 3 pd8 i
abbrev pui:=A 0 ple ple
abbrev pDu:=let i:=A 3 pug pug;let j:=A 6 pDt i;let k:=C 1 pbB pb4;let l:=D 1 k piN;let m:=E 0 l pue;let n:=C 0 pjY pjY;let o:=C 0 pfn n;let p:=D 1 o pf8;let q:=A 1 pgt p;let r:=C 3 m q;let s:=A 0 pui pft;let t:=A 0 puh s;let u:=A 5 r t;A 11 j u
abbrev pDv:=let i:=L 0 pel plO;let j:=G 0 peO peO;let k:=E 0 pts j;let l:=D 1 i k;let m:=E 0 pg7 paf;let n:=C 0 m phj;let o:=C 1 paN n;let p:=A 0 piu pfw;let q:=F 0 pt pt;let r:=H 0 pqm q;let s:=G 0 plk peO;let t:=B 0 r s;let u:=B 1 p t;let v:=D 2 o u;A 3 l v
abbrev puj:=A 4 pd3 pd3
abbrev pDw:=let i:=A 4 plb plb;let j:=A 2 pdL pi7;let k:=D 0 pk2 pk2;let l:=D 0 phi phj;let m:=A 0 l plC;let n:=B 0 poH m;let o:=D 0 ps1 n;let p:=A 0 k o;let q:=B 0 j p;let r:=A 3 pdD q;let s:=A 9 i r;let t:=A 1 pfW plw;let u:=A 1 pql t;let v:=A 1 pz pgO;let w:=A 2 u v;let x:=B 4 w pDv;let y:=A 2 pf7 pf7;let z:=A 0 pj7 pjs;let q18:=A 3 y z;let q19:=A 7 x q18;let q20:=A 8 puj puj;let q21:=A 16 q19 q20;A 31 s q21
abbrev plf:=let i:=A 22 pDs pDu;let j:=A 48 i pDw;A 93 pgU j
abbrev puk:=A 2 pui pgg
abbrev pDx:=let i:=B 3 prT pkI;let j:=A 5 i pfJ;let k:=C 0 pdK paC;let l:=A 0 k pgu;let m:=E 1 l pqa;let n:=B 3 m puf;let o:=A 5 pkx prQ;let p:=A 5 n o;let q:=A 9 j p;let r:=C 3 pk4 pk4;let s:=A 5 r pgR;let t:=C 3 pd7 pd7;let u:=A 2 puk puk;let v:=A 4 t u;let w:=A 10 s v;A 21 q w
abbrev pul:=let i:=D 0 pim ppu;A 1 ptA i
abbrev pDy:=let i:=B 0 pla ptZ;let j:=A 0 pk6 pk6;let k:=E 0 j ptp;let l:=A 0 i k;let m:=G 0 pc2 pc2;let n:=B 0 pub m;let o:=A 0 pld pqK;let p:=B 0 n o;let q:=D 0 pgC pgC;let r:=A 0 pfO q;let s:=B 0 p r;let t:=A 0 l s;let u:=A 3 pi6 pul;let v:=A 4 pp9 pjt;let w:=A 5 u v;let x:=A 1 pdU pdU;let y:=B 3 x pul;let z:=A 1 pd4 pd4;let q18:=A 3 z pkM;let q19:=A 5 y q18;let q20:=A 10 w q19;A 20 t q20
abbrev pum:=A 1 pcA pnM
abbrev pun:=H 0 pcN pcN
abbrev pDz:=let i:=A 2 pun pnh;let j:=A 1 i pei;let k:=D 1 pmR pso;let l:=A 2 k pkn;let m:=B 4 j l;let n:=E 0 pl3 pG;let o:=B 1 ptw n;let p:=A 0 pa7 pa7;let q:=B 0 p pfs;let r:=A 0 o q;let s:=A 1 pjH r;let t:=A 3 psN s;A 6 m t
abbrev pDA:=let i:=A 3 pum pum;let j:=B 2 ptq ptF;let k:=C 0 pez plA;let l:=D 1 k psn;let m:=C 0 pel pb6;let n:=C 0 p5 m;let o:=D 1 n pkm;let p:=A 1 l o;let q:=B 3 j p;let r:=A 6 i q;let s:=A 13 r pDz;let t:=A 25 pDy s;A 45 pDx t
lemma pDB:Aug 1 9 9 0 45 0 4:=matrix_leaf (by decide)
abbrev puo:=G 0 pDB pnV
abbrev pDC:=let i:=B 0 pa1 peZ;let j:=O 0 paw pdK;let k:=F 0 j pan;let l:=C 0 pis pis;let m:=D 0 k l;let n:=E 0 i m;let o:=C 0 pmL pmL;let p:=B 0 pff plt;let q:=D 0 poD p;let r:=G 0 puo puo;let s:=A 0 q r;let t:=B 0 o s;B 0 n t
abbrev pDD:=let i:=B 0 pg8 pcP;let j:=D 1 ptz i;let k:=L 2 py j;let l:=B 0 ppA p1;let m:=D 3 k l;let n:=E 1 m ptn;let o:=D 2 pqH piz;let p:=E 0 o ps8;let q:=C 3 n p;let r:=A 2 pr6 prO;let s:=A 4 pf3 r;let t:=A 3 s pqF;A 11 q t
abbrev pDE:=let i:=B 0 plm phf;let j:=D 1 pr1 i;let k:=B 1 pa5 j;let l:=D 1 ppo k;let m:=H 0 pfN pti;let n:=C 0 paT paT;let o:=C 0 n phl;let p:=B 0 plX plY;let q:=D 0 o p;let r:=A 0 m q;let s:=B 0 l r;let t:=C 3 s pd7;let u:=C 0 pi5 p3;let v:=E 0 pev pjy;let w:=B 1 u v;let x:=A 0 pab pab;let y:=B 1 x ptf;let z:=A 1 w y;let q18:=A 3 pcA z;let q19:=A 0 pqV pfS;let q20:=A 0 q18 q19;A 5 t q20
abbrev pDF:=let i:=C 0 pP prR;let j:=D 0 i pcE;let k:=A 0 pcO j;let l:=C 1 pM pM;let m:=C 2 pP l;let n:=A 1 pgy pgy;let o:=B 2 pid n;let p:=D 3 m o;let q:=A 5 pkR p;let r:=C 6 k q;let s:=A 0 pty pn4;let t:=A 5 r s;A 11 t pDE
abbrev pDG:=let i:=A 1 pjQ pd0;let j:=D 1 pk5 pk5;let k:=D 0 pmR psp;let l:=A 1 j k;let m:=B 3 i l;let n:=A 6 ptE m;let o:=B 1 pcj pjS;let p:=D 2 pfH o;let q:=A 2 pun p;let r:=A 1 q pgo;let s:=B 4 r psP;let t:=A 6 s ps3;A 13 n t
abbrev pup:=A 0 puh pgs
abbrev plg:=let i:=A 1 pdn pbl;let j:=B 1 i peh;let k:=B 0 j pjo;let l:=A 3 pDC k;let m:=A 20 l pDD;let n:=A 22 m pDF;let o:=A 5 pup pup;let p:=A 5 pgR pgR;let q:=A 10 o p;let r:=A 20 pDG q;let s:=A 45 n r;A 90 pgU s
abbrev puq:=let i:=A 85 pgT pDA;A 147 i plg
abbrev pur:=A 147 plg plg
abbrev plh:=A 57 pgU pgU
abbrev pDH:=let i:=A 45 pDe pDf;let j:=A 53 i pgT;let k:=A 150 j plf;let l:=C 285 k puq;let m:=A 150 plf plf;let n:=C 294 m pur;let o:=C 594 l n;let p:=A 53 pgT pgT;let q:=A 114 p plh;let r:=C 285 q puq;let s:=A 114 plh plh;let t:=C 294 s pur;let u:=C 522 r t;C 1027 o u
lemma pDI:Aug 39 249 285 4847 0 0 0:=let i:=K 2197 pDc (N 0 0 0 142 (U (V pDH)));(U (combine (by decide) pyk i))
end Anchor17.Trees

namespace Anchor17

theorem span_39_249 : CriticalTensor.Spans 39 249 285 4847 :=
  CriticalAugmented.zero_iff_spans.mp Trees.pDI

end Anchor17

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  exact Anchor17.span_39_249
