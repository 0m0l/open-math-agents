import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R2_H2_R1

/- Tangent spanning for the selected deficit-21 formats.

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

namespace Deficit21A.Trees
open CriticalAugmented

/-- The child proof fixes the arguments before the parent is matched. -/
private abbrev Via {P : Prop} (_ : P) (Q : Prop) := Q

/-- Split the first, second, or third dimension. The explicit argument
k counts extra partials in the split direction. The other two explicit
arguments count ordinary samples in the two children. -/
private theorem X {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := split_first f g

private theorem Y {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := split_second f g

private theorem Z {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := split_third f g

/-- Adjacent transpositions. -/
private theorem U {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Via p (Aug b a c r y x z) :=
  swap_first_second p

private theorem V {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Via p (Aug a c b r x z y) :=
  swap_last_two p


/-- A rectangular restriction of one of the two prescribed masks.
The final four indices are side, then the three initial offsets. -/
private def region (e x y z : ℕ) : Masked.Mask := fun i j k =>
  (if e = 1 then Masked.firstMask else Masked.secondMask) (x+i) (y+j) (z+k)

private def M (a b c r l m n e x y z : ℕ) : Prop := Masked.Aug (region e x y z) a b c r l m n

private theorem N {a b c r l m n : ℕ} {e x y z : ℕ} (h : Aug a b c r l m n) :
    M a b c r l m n e x y z := Masked.ordinary h

private theorem I (s : ℕ) {a d b c m n u v e x y z : ℕ} {k r : ℕ}
    (f : M a b c r (k+s) m n e x y z) (g : M d b c s (k+r) u v e (x+a) y z) :
    Via g (M (a+d) b c (r+s) k (m+u) (n+v) e x y z) := by
  refine Masked.split_first (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem J (s : ℕ) {a d b c m n u v e x y z : ℕ} {k r : ℕ}
    (f : M a b c r m (k+s) n e x y z) (g : M a d c s u (k+r) v e x (y+b) z) :
    Via g (M a (b+d) c (r+s) (m+u) k (n+v) e x y z) := by
  refine Masked.split_second (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem K (s : ℕ) {a d b c m n u v e x y z : ℕ} {k r : ℕ}
    (f : M a b c r m n (k+s) e x y z) (g : M a b d s u v (k+r) e x y (z+c)) :
    Via g (M a b (c+d) (r+s) (m+u) (n+v) k e x y z) := by
  refine Masked.split_third (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem P {b c r l m n e x y z : ℕ}
    (h : decide (Fintype.card {p : Fin (b-r-n) × Fin (c-r-m) // region e x y z 0 p.1.val p.2.val = false} ≤ l) = true) :
    M 1 b c r l m n e x y z := Masked.matrix_leaf (of_decide_eq_true h)

private theorem Q {a c r l m n e x y z : ℕ}
    (h : decide (Fintype.card {p : Fin (a-r-n) × Fin (c-r-l) // region e x y z p.1.val 0 p.2.val = false} ≤ m) = true) :
    M a 1 c r l m n e x y z :=
  Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j i k) (of_decide_eq_true h))

private theorem R {a b r l m n e x y z : ℕ}
    (h : decide (Fintype.card {p : Fin (a-r-m) × Fin (b-r-l) // region e x y z p.1.val p.2.val 0 = false} ≤ n) = true) :
    M a b 1 r l m n e x y z :=
  Masked.swap_last_two (Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j k i) (of_decide_eq_true h)))

private theorem combine {a d b c r s : ℕ} (h : 0 < a ∧ 0 < d ∧ 2 ≤ b ∧ 2 ≤ c)
    (f : M a b c r s 0 0 1 0 0 0) (g : M d b c s r 0 0 0 0 0 0) :
    Aug (a+d) b c (r+s+2) 0 0 0 := by
  delta M region at f g
  apply Masked.coupled h
  · simpa using f
  · simpa using g

private theorem A (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f g

private theorem B (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := X k r s f g

private theorem C (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s f g

private theorem D (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug d a c s (k+r) u v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) (U g)

private theorem E (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) g

private theorem F (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) (V g)

private theorem G (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) g

private theorem H (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) g

private theorem L (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug d a b s (k+r) u v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V (U g))

private theorem O (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V g)

private theorem S (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r n m (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (U f) g

private theorem T (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug b a d s v u (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f (U g)
abbrev a:=@A 0
abbrev b:=@B 0
abbrev c:=@C 0
abbrev d:=@D 0
abbrev e:=@A 1
abbrev f:=@E 0
abbrev g:=@A 3
abbrev h:=@F 0
abbrev i:=@A 2
abbrev j:=@C 3
abbrev k:=@E 3
abbrev l:=@B 3
abbrev m:=@C 2
abbrev n:=@G 0
abbrev o:=@H 0
abbrev p:=@K 0
abbrev q:=@D 3
abbrev r:=@C 6
abbrev s:=@C 1
abbrev t:=@D 1
abbrev u:=@E 2
abbrev v:=@F 3
abbrev w:=@C 4
abbrev x:=@B 5
abbrev y:=@I 0
abbrev z:=@S 0
abbrev W:=@L 0

lemma pmM:Aug 1 10 62 0 0 62 0:=matrix_leaf (by decide)
lemma aD:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aX:=h aD aD
abbrev aI:=n aD aX
abbrev aC:=a aI aI
abbrev aG:=n aD aC
abbrev m7:=a aG aG
abbrev bF:=n aD m7
abbrev aB:=a aX aX
abbrev aS:=a aB aB
abbrev JQ:=a aS aS
abbrev sP:=a bF JQ
abbrev JR:=d sP sP
lemma Aw:Aug 1 6 31 0 93 0 3:=matrix_leaf (by decide)
abbrev JS:=b Aw Aw
abbrev JT:=b Aw (b JS JS)
abbrev pmN:=a JT JT
abbrev JU:=d pmN pmN
abbrev JV:=d JU JU
lemma dF:Aug 1 2 2 0 0 0 2:=matrix_leaf (by decide)
abbrev j1:=X 0 0 0 dF (V dF)
abbrev b4:=o j1 aD
lemma bN:Aug 1 2 6 0 6 3 0:=matrix_leaf (by decide)
abbrev sQ:=d bN bN
abbrev eS:=a b4 sQ
lemma d1:Aug 1 2 12 0 12 6 0:=matrix_leaf (by decide)
abbrev pmO:=d d1 d1
abbrev d2:=a eS pmO
abbrev sR:=c d2 d2
abbrev cF:=c d2 sR
abbrev Ax:=c cF cF
abbrev sS:=c d2 Ax
lemma pmP:Aug 1 14 24 0 182 11 0:=matrix_leaf (by decide)
abbrev JW:=a sS (b pmP pmP)
lemma q3H:Aug 1 7 47 0 119 30 0:=matrix_leaf (by decide)
lemma b5:Aug 1 2 3 1 2 0 0:=matrix_leaf (by decide)
abbrev Ay:=o b5 aX
lemma JX:Aug 1 3 6 0 0 0 3:=matrix_leaf (by decide)
lemma JY:Aug 1 3 6 0 0 6 0:=matrix_leaf (by decide)
abbrev aY:=b JX JY
abbrev m8:=a Ay aY
abbrev JZ:=a m8 aC
lemma bG:Aug 1 2 3 0 3 0 1:=matrix_leaf (by decide)
abbrev aE:=O 0 bG aD
abbrev aZ:=a aE aE
abbrev bO:=o bG aZ
abbrev m9:=a Ay bO
abbrev pmQ:=e m9 m9
abbrev pmR:=i JZ pmQ
lemma cG:Aug 1 2 11 0 11 0 1:=matrix_leaf (by decide)
abbrev bV:=d cG cG
lemma cU:Aug 1 2 6 1 5 0 0:=matrix_leaf (by decide)
lemma nA:Aug 1 2 6 0 6 0 1:=matrix_leaf (by decide)
abbrev pmS:=d cU nA
abbrev aF:=d nA nA
abbrev dG:=z pmS aF
abbrev J0:=T 1 bV dG
lemma bW:Aug 1 2 2 0 2 0 1:=matrix_leaf (by decide)
lemma nB:Aug 1 2 2 1 1 0 0:=matrix_leaf (by decide)
abbrev J1:=d nB bW
abbrev hE:=Z 1 0 1 (V (U bW)) (U J1)
abbrev cH:=d bG bG
abbrev j2:=a hE cH
abbrev hF:=z j2 aF
lemma Az:Aug 1 2 12 0 12 0 1:=matrix_leaf (by decide)
abbrev a8:=d Az Az
abbrev pmT:=z hF a8
abbrev AA:=e J0 pmT
abbrev pmU:=B 7 q3H (w pmR (D 2 AA AA))
lemma J2:Aug 1 7 47 0 224 15 0:=matrix_leaf (by decide)
lemma pmV:Aug 1 4 24 0 52 11 0:=matrix_leaf (by decide)
lemma J3:Aug 1 5 47 0 90 29 0:=matrix_leaf (by decide)
abbrev pmW:=b J3 J3
lemma AB:Aug 1 2 47 0 40 27 0:=matrix_leaf (by decide)
abbrev hG:=d b5 bG
abbrev hH:=z hG cH
abbrev J4:=z hH aF
abbrev pmX:=e bV J4
abbrev sT:=a hF a8
abbrev pmY:=u AB (u AB (u AB (e pmX sT)))
abbrev pmZ:=u (a sR (b pmV pmV)) (B 2 pmW pmY)
abbrev pm0:=D 2 pmZ pmZ
abbrev J5:=w pm0 pm0
abbrev pm1:=C 8 (B 7 JW (B 7 JW (c pmU (b J2 (b J2 J2))))) J5
abbrev pm2:=C 8 J5 J5
lemma nC:Aug 1 7 47 0 154 25 0:=matrix_leaf (by decide)
lemma AC:Aug 1 3 47 0 66 25 0:=matrix_leaf (by decide)
abbrev a0:=o bG aX
abbrev nD:=t b5 b5
abbrev j3:=u b5 nD
abbrev fM:=H 3 bG j3
abbrev hI:=G 3 aD fM
abbrev AD:=g a0 hI
abbrev j4:=a aC aC
abbrev pm3:=q AC (a (a AD aC) j4)
lemma q3I:Aug 1 4 47 0 88 25 0:=matrix_leaf (by decide)
lemma dH:Aug 1 2 23 0 23 0 1:=matrix_leaf (by decide)
abbrev nE:=d dH dH
abbrev dI:=z cH cH
abbrev dJ:=a dI aF
lemma sU:Aug 1 2 12 1 11 0 0:=matrix_leaf (by decide)
abbrev AE:=i nE (i dJ (t sU sU))
lemma sV:Aug 1 9 47 0 180 27 0:=matrix_leaf (by decide)
abbrev J6:=b sV sV
abbrev J7:=b sV J6
lemma pm4:Aug 1 3 47 0 45 32 0:=matrix_leaf (by decide)
lemma AF:Aug 1 2 47 0 34 30 0:=matrix_leaf (by decide)
abbrev pm5:=u AF AA
abbrev pm6:=D 2 (b pm4 pm4) pm5
abbrev AG:=c sR sR
lemma J8:Aug 1 8 24 0 88 13 0:=matrix_leaf (by decide)
abbrev pm7:=b J8 J8
abbrev pm8:=a AG pm7
abbrev pm9:=f pm6 (b pm8 pm8)
abbrev pnA:=B 2 pm9 pm9
abbrev J9:=D 4 pnA pnA
abbrev pnB:=F 16 (C 8 (B 7 JW (d (E 7 nC (E 7 nC (D 7 nC (B 7 nC (B 7 nC (B 7 nC (E 4 pm3 (B 4 q3I (D 2 AE AE))))))))) (b sV (b J7 J7)))) J9) (C 8 J9 J9)
lemma pnC:Aug 1 6 62 0 0 62 0:=matrix_leaf (by decide)
abbrev pnD:=b Aw JS
abbrev pnE:=a pnD pnD
abbrev Ka:=d pnE pnE
abbrev Kb:=d Ka Ka
abbrev pnF:=D 62 (B 62 (c (c (d (b pmM (b pmM (f sP (c JR JR)))) JU) JV) (c JV JV)) (F 32 (B 15 pm1 pm1) (B 16 pm2 pm2))) (B 31 pnB (B 31 (c (c (d (b pnC (b pnC (f sP JR))) Ka) Kb) (c Kb Kb)) pnB))
lemma Kc:Aug 1 3 47 0 60 27 0:=matrix_leaf (by decide)
abbrev cI:=o bG aI
abbrev cJ:=o bG cI
abbrev a9:=o bG cJ
abbrev pnG:=a a9 aG
abbrev hJ:=a hI aZ
abbrev Kd:=a hJ aC
abbrev Ke:=g pnG Kd
abbrev Kf:=b cF cF
abbrev sW:=d Kf Kf
abbrev pnH:=b J8 pm7
abbrev pnI:=f (d (k Kc (k Kc (q Kc Ke))) (b J3 pmW)) (a sW (b pnH pnH))
abbrev pnJ:=j pnI pnI
abbrev pnK:=F 6 pnJ pnJ
lemma bH:Aug 1 2 5 0 5 0 1:=matrix_leaf (by decide)
abbrev aT:=f bH b4
abbrev cK:=f bH aT
abbrev cL:=O 0 bH cK
abbrev sX:=o bH cL
lemma nF:Aug 1 4 6 0 12 3 0:=matrix_leaf (by decide)
lemma Kg:Aug 1 4 6 0 12 0 2:=matrix_leaf (by decide)
abbrev sY:=b nF Kg
abbrev pnL:=f hH sY
lemma Kh:Aug 1 7 11 0 49 4 0:=matrix_leaf (by decide)
abbrev AH:=b Kh Kh
abbrev pnM:=h (G 1 sX pnL) AH
lemma pnN:Aug 1 6 11 0 48 3 0:=matrix_leaf (by decide)
abbrev fN:=o bH sX
lemma fO:Aug 1 2 7 1 6 0 0:=matrix_leaf (by decide)
lemma q3J:Aug 1 2 7 0 7 4 0:=matrix_leaf (by decide)
lemma pnO:Aug 1 2 4 0 8 0 0:=matrix_leaf (by decide)
abbrev bX:=c b4 b4
abbrev pnP:=o (d pnO pnO) bX
lemma pnQ:Aug 1 11 13 0 78 0 5:=matrix_leaf (by decide)
abbrev cV:=h aE aE
abbrev nG:=h cV cV
lemma hK:Aug 1 6 7 0 21 0 3:=matrix_leaf (by decide)
abbrev eT:=b hK hK
abbrev pnR:=a nG eT
abbrev pnS:=c pnR pnR
lemma sZ:Aug 1 2 4 0 4 0 1:=matrix_leaf (by decide)
abbrev bP:=d sZ sZ
abbrev j5:=z hG bP
abbrev fP:=T 1 aF j5
abbrev bY:=Z 2 0 0 (U (V (U bW))) j1
abbrev j6:=a bY bY
lemma bI:Aug 1 2 7 0 7 0 1:=matrix_leaf (by decide)
abbrev bQ:=d bI bI
abbrev hL:=z j6 bQ
abbrev Ki:=a fP hL
abbrev aL:=d nA bN
abbrev bJ:=Y 3 0 0 dI (U aL)
abbrev AI:=d hH aL
lemma Kj:Aug 1 2 4 0 0 4 0:=matrix_leaf (by decide)
abbrev fQ:=f Kj aX
abbrev AJ:=a fQ fQ
abbrev pnT:=E 1 Ki (e (a bJ bJ) (a AI AJ))
lemma pnU:Aug 1 6 23 0 48 15 0:=matrix_leaf (by decide)
abbrev aU:=o bG aE
abbrev bZ:=h aU aU
abbrev aK:=T 0 aF aF
lemma bR:Aug 1 2 4 1 3 0 0:=matrix_leaf (by decide)
lemma j7:Aug 1 2 4 0 4 2 0:=matrix_leaf (by decide)
abbrev j8:=d sZ j7
abbrev fR:=f bR j8
abbrev Kk:=F 1 fR fR
abbrev Kl:=d j7 j7
abbrev s0:=f bR Kl
abbrev dK:=W bY bY
abbrev nH:=h s0 dK
abbrev aM:=h b4 bX
abbrev d3:=o bH aM
lemma Km:Aug 1 3 6 0 12 0 1:=matrix_leaf (by decide)
lemma Kn:Aug 1 3 6 0 12 2 0:=matrix_leaf (by decide)
abbrev s1:=b Km Kn
lemma pnV:Aug 1 4 6 0 20 1 0:=matrix_leaf (by decide)
abbrev Ko:=b pnV pnV
abbrev pnW:=h d3 (h s1 Ko)
abbrev j9:=c cI cI
abbrev nI:=h j9 j9
abbrev pnX:=c (l pnU (l pnU (g (n bZ eT) (j aK (e Kk nH))))) (a (b pnW pnW) (b nI nI))
lemma q3K:Aug 1 3 5 0 0 0 3:=matrix_leaf (by decide)
lemma q3L:Aug 1 3 5 0 0 5 0:=matrix_leaf (by decide)
abbrev b6:=b q3K q3L
abbrev s2:=a b6 aB
lemma AK:Aug 1 6 13 0 39 0 3:=matrix_leaf (by decide)
abbrev AL:=b AK AK
abbrev pnY:=a s2 s2
lemma q3M:Aug 1 2 26 0 10 21 0:=matrix_leaf (by decide)
abbrev pnZ:=D 2 q3M (e fP fP)
abbrev pn0:=B 2 (a (c s2 s2) AL) (m pnY pnZ)
lemma q3N:Aug 1 3 7 0 0 0 3:=matrix_leaf (by decide)
lemma q3O:Aug 1 3 7 0 0 7 0:=matrix_leaf (by decide)
abbrev a1:=b q3N q3O
abbrev s3:=a aI a1
lemma pn1:Aug 1 2 12 0 2 11 0:=matrix_leaf (by decide)
abbrev b7:=O 0 bH bX
abbrev AM:=a b7 b7
abbrev s4:=n b4 AM
lemma Kp:Aug 1 2 6 0 0 6 0:=matrix_leaf (by decide)
abbrev AN:=f Kp aM
abbrev nJ:=Z 2 0 0 (U (V (U bW))) (V (U bW))
abbrev AO:=Z 1 0 0 (U (V nJ)) aL
abbrev AP:=d bR sZ
abbrev kA:=z AP bP
abbrev pn2:=s kA kA
abbrev pn3:=m (a (c s3 s3) AL) (i (f pn1 s4) (i AN (u AO pn2)))
abbrev pn4:=A 4 (m pn0 pn0) (B 2 pn3 pn3)
lemma pn5:Aug 1 6 24 0 90 9 0:=matrix_leaf (by decide)
lemma q3P:Aug 1 3 23 0 0 0 3:=matrix_leaf (by decide)
lemma q3Q:Aug 1 3 23 0 0 23 0:=matrix_leaf (by decide)
abbrev cM:=b q3P q3Q
abbrev nK:=n hG aU
abbrev kB:=e nK nK
abbrev pn6:=a nK aY
abbrev Kq:=e kB pn6
abbrev Kr:=g cM Kq
lemma pn7:Aug 1 14 24 0 210 9 0:=matrix_leaf (by decide)
abbrev pn8:=c (r (a cF (b pn5 pn5)) (j Kr Kr)) (a sS (b pn7 pn7))
abbrev pn9:=F 6 pn8 pn8
abbrev poA:=c d2 AG
lemma poB:Aug 1 10 24 0 110 13 0:=matrix_leaf (by decide)
abbrev AQ:=a poA (b poB poB)
abbrev AR:=f pm6 (b AQ AQ)
abbrev poC:=m AR AR
abbrev poD:=F 4 poC poC
abbrev poE:=u AF (u AF (u AF pm5))
lemma AS:Aug 1 5 47 0 85 30 0:=matrix_leaf (by decide)
lemma Ks:Aug 1 9 47 0 153 30 0:=matrix_leaf (by decide)
lemma poF:Aug 1 3 47 0 96 15 0:=matrix_leaf (by decide)
abbrev hM:=a aX a1
abbrev poG:=t cU cU
abbrev dL:=u cU poG
abbrev AT:=a dL aZ
lemma q3R:Aug 1 3 11 0 0 0 3:=matrix_leaf (by decide)
lemma q3S:Aug 1 3 11 0 0 11 0:=matrix_leaf (by decide)
abbrev aN:=b q3R q3S
abbrev d4:=a aZ aZ
abbrev s5:=a aN d4
abbrev poH:=a aK dJ
abbrev AU:=f bR bP
abbrev s6:=h AU dK
lemma nL:Aug 1 4 5 0 10 0 2:=matrix_leaf (by decide)
abbrev hN:=b nL nL
abbrev Kt:=o bR hN
lemma q3T:Aug 1 4 6 0 0 6 0:=matrix_leaf (by decide)
lemma q3U:Aug 1 4 6 0 0 0 4:=matrix_leaf (by decide)
abbrev fS:=b q3T q3U
abbrev cW:=a Kl b4
abbrev nM:=c cW cW
abbrev Ku:=c nM nM
lemma a2:Aug 1 2 9 0 9 0 1:=matrix_leaf (by decide)
abbrev fT:=c cW nM
abbrev Kv:=f a2 fT
abbrev AV:=f a2 Kv
abbrev Kw:=O 0 a2 AV
abbrev poI:=n nM (n cW Kw)
abbrev poJ:=n Ku poI
abbrev hO:=f a2 nM
abbrev Kx:=n cW (h hO hO)
abbrev AW:=s j2 j2
abbrev Ky:=e j2 j2
abbrev Kz:=a hI aY
abbrev poK:=D 24 (B 2 AR AR) (D 15 (D 5 (B 2 poE poE) (d (x AS (k AA pmR)) (b AS (b AS AS)))) (B 9 (B 6 Ks (r (b poF poF) (g (c (g hM AT) s5) (j poH (e (e s6 s6) (a Kt fS)))))) (B 9 Ks (B 9 Ks (A 9 poJ (A 9 Kx (C 5 (i AW AW) (j Ky Kz))))))))
abbrev poL:=D 28 poK poK
abbrev poM:=F 56 poL poL
abbrev s7:=a nK aZ
abbrev AX:=e s7 s7
abbrev KA:=i JZ AX
lemma KB:Aug 1 5 47 0 160 15 0:=matrix_leaf (by decide)
lemma q3V:Aug 1 5 47 0 75 32 0:=matrix_leaf (by decide)
abbrev hP:=Z 2 0 0 (U (V (U bW))) bP
abbrev hQ:=z hP aF
abbrev AY:=e hQ hF
abbrev KC:=a J4 aK
abbrev KD:=e AY KC
lemma KE:Aug 1 5 47 0 150 17 0:=matrix_leaf (by decide)
abbrev poN:=x AQ (x AQ (c (x q3V (k KD KA)) (b KE (b KE KE))))
abbrev poO:=c sW sW
lemma KF:Aug 1 18 24 0 234 11 0:=matrix_leaf (by decide)
abbrev poP:=b KF KF
abbrev poQ:=b KF poP
lemma q3W:Aug 1 9 47 0 198 25 0:=matrix_leaf (by decide)
lemma poR:Aug 1 3 47 0 111 10 0:=matrix_leaf (by decide)
abbrev kC:=e hQ dG
abbrev poS:=t kC kC
abbrev fU:=o b5 a0
abbrev poT:=e fU fU
lemma q3X:Aug 1 3 8 0 0 0 3:=matrix_leaf (by decide)
lemma q3Y:Aug 1 3 8 0 0 8 0:=matrix_leaf (by decide)
abbrev aO:=b q3X q3Y
abbrev kD:=a aU aO
abbrev poU:=a aC kD
lemma q3Z:Aug 1 9 47 0 243 20 0:=matrix_leaf (by decide)
abbrev b8:=o b5 aE
abbrev KG:=a b8 aB
abbrev AZ:=e aN KG
lemma poV:Aug 1 6 6 0 36 0 0:=matrix_leaf (by decide)
abbrev poW:=b poV poV
lemma poX:Aug 1 6 12 0 48 4 0:=matrix_leaf (by decide)
abbrev A0:=b poX poX
lemma poY:Aug 1 6 24 0 108 6 0:=matrix_leaf (by decide)
abbrev poZ:=b poY poY
abbrev po0:=c AG AG
abbrev po1:=a (c d2 po0) poP
abbrev po2:=C 9 (B 10 (C 7 (f KA (b KB (b KB KB))) pmU) (D 5 poN poN)) (B 9 (a (f cF poO) (b poQ poQ)) (b (j (B 6 q3W (r (b poR poR) (g (u kC poS) (c (e poT s7) poU)))) (l q3Z (c (i AZ AX) (a (a (n aM poW) A0) poZ)))) (b po1 po1)))
abbrev po3:=B 29 po2 po2
abbrev po4:=L 58 po3 po3
abbrev q30:=D 232 (B 224 (B 69 (A 12 pnK pnK) (B 16 (A 24 (C 16 (A 6 (w (e (B 1 pnM pnM) (b (F 1 (b pnN pnN) (F 1 fN (f (d fO q3J) pnP))) (b pnQ pnQ))) (B 4 (a pnS pnS) (m pnT pnT))) (v pnX pnX)) (C 8 pn4 pn4)) (B 12 pn9 pn9)) (A 8 poD poD))) (A 112 poM poM)) (A 116 po4 po4)
lemma nN:Aug 1 15 47 0 345 24 0:=matrix_leaf (by decide)
abbrev kE:=f cG eS
lemma q31:Aug 1 3 12 0 24 0 1:=matrix_leaf (by decide)
lemma s8:Aug 1 3 12 0 24 4 0:=matrix_leaf (by decide)
abbrev hR:=b q31 s8
abbrev po5:=a kE hR
lemma nO:Aug 1 2 6 0 4 4 0:=matrix_leaf (by decide)
abbrev A1:=d cU bN
abbrev po6:=a (t nO A1) s1
abbrev fV:=a cV cV
abbrev po7:=a po6 fV
abbrev KH:=e po5 po7
abbrev A2:=e aN s7
abbrev nP:=a fU aY
abbrev A3:=e nP nP
abbrev po8:=i A2 A3
abbrev A4:=c eS eS
abbrev fW:=c eS A4
lemma po9:Aug 1 6 12 0 54 3 0:=matrix_leaf (by decide)
abbrev KI:=a fW (b po9 po9)
lemma ppA:Aug 1 6 24 0 96 8 0:=matrix_leaf (by decide)
abbrev KJ:=b ppA ppA
abbrev ppB:=c po8 (a KI KJ)
abbrev KK:=b nN nN
abbrev KL:=b nN KK
lemma fX:Aug 1 7 47 0 147 26 0:=matrix_leaf (by decide)
abbrev cN:=a aD Kl
abbrev cX:=c cN cN
abbrev kF:=h cX cX
abbrev hS:=n cN kF
abbrev dM:=c cN cX
lemma q32:Aug 1 3 4 0 0 0 3:=matrix_leaf (by decide)
lemma q33:Aug 1 3 4 0 0 4 0:=matrix_leaf (by decide)
abbrev fY:=b q32 q33
abbrev nQ:=a j3 fY
abbrev KM:=E 6 fO (j nQ nQ)
abbrev A5:=h dM dM
abbrev ppC:=B 7 fX (a (A 7 hS (G 7 dM KM)) (a A5 A5))
abbrev ppD:=B 7 fX (B 7 fX ppC)
abbrev KN:=b fX fX
abbrev ppE:=b fX (b KN KN)
abbrev ppF:=B 7 (b (x nN (j (s KH KH) ppB)) KL) (f ppD (d ppE ppE))
abbrev ppG:=D 12 ppF ppF
lemma eU:Aug 1 13 47 0 273 26 0:=matrix_leaf (by decide)
abbrev A6:=b eU eU
abbrev ppH:=b A6 A6
lemma q34:Aug 1 6 47 0 126 26 0:=matrix_leaf (by decide)
abbrev a3:=n aD aS
abbrev s9:=a a0 a3
abbrev ppI:=g s9 Kd
abbrev ppJ:=B 13 eU (B 13 eU (B 13 eU (B 13 eU (B 13 eU (B 13 eU (C 7 (B 6 q34 (j ppI ppI)) ppC))))))
abbrev ppK:=D 13 ppH (B 13 A6 ppJ)
lemma ppL:Aug 1 6 24 0 84 10 0:=matrix_leaf (by decide)
abbrev ppM:=b ppL ppL
abbrev tA:=a (a fW A0) ppM
abbrev aV:=o bG aU
abbrev A7:=a aV aV
lemma q35:Aug 1 3 13 0 0 0 3:=matrix_leaf (by decide)
lemma q36:Aug 1 3 13 0 0 13 0:=matrix_leaf (by decide)
abbrev cY:=b q35 q36
abbrev tB:=a A7 cY
abbrev A8:=a Kz kD
abbrev ppN:=g tB A8
abbrev ppO:=c ppN tA
abbrev KO:=l nN (j tA ppO)
abbrev ppP:=b KK KK
lemma tC:Aug 1 7 47 0 161 24 0:=matrix_leaf (by decide)
lemma q37:Aug 1 3 47 0 69 24 0:=matrix_leaf (by decide)
abbrev kG:=G 3 aD j3
abbrev kH:=G 3 aD kG
abbrev KP:=G 3 aD kH
abbrev KQ:=a KP aC
abbrev nR:=n aD j4
lemma q38:Aug 1 2 23 0 22 12 0:=matrix_leaf (by decide)
abbrev tD:=T 2 j1 nD
lemma A9:Aug 1 2 24 0 24 12 0:=matrix_leaf (by decide)
lemma ppQ:Aug 1 2 24 0 24 0 1:=matrix_leaf (by decide)
abbrev KR:=d ppQ ppQ
abbrev ppR:=a (u q38 (a (a tD aF) a8)) (f A9 KR)
lemma tE:Aug 1 9 47 0 216 23 0:=matrix_leaf (by decide)
abbrev ppS:=b tE tE
abbrev KS:=b tE ppS
abbrev ppT:=b KS KS
lemma q39:Aug 1 2 47 0 46 24 0:=matrix_leaf (by decide)
abbrev kI:=f dH d2
abbrev ppU:=f dH kI
abbrev Ba:=a bZ bZ
abbrev d5:=d bR j7
abbrev KT:=Z 0 0 1 (V nJ) (U d5)
abbrev nS:=a KT aL
abbrev ppV:=c (u q39 (i ppU (i Ba (s nS nS)))) ppS
abbrev ppW:=B 2 ppV ppV
abbrev ppX:=A 50 (F 24 ppG ppG) (F 24 (D 13 ppK ppK) (D 15 (l (l KO KO) (b KO ppP)) (D 8 (f (B 7 tC (B 7 tC (E 4 (q q37 (a KQ nR)) (D 2 ppR ppR)))) (b tE ppT)) (B 4 ppW ppW))))
lemma tF:Aug 1 3 23 0 36 11 0:=matrix_leaf (by decide)
lemma b0:Aug 1 3 3 0 3 0 2:=matrix_leaf (by decide)
abbrev nT:=Z 3 0 0 (V (U aE)) (U (V (U aE)))
abbrev KU:=o b0 nT
lemma tG:Aug 1 3 3 0 0 0 3:=matrix_leaf (by decide)
abbrev ppY:=X 0 0 0 (V tG) tG
abbrev cO:=b tG ppY
abbrev d6:=h cO cO
abbrev nU:=a KU d6
lemma b1:Aug 1 3 6 0 9 3 0:=matrix_leaf (by decide)
abbrev kJ:=d b1 aI
abbrev tH:=a kJ kJ
lemma q4A:Aug 1 3 23 0 12 19 0:=matrix_leaf (by decide)
abbrev KV:=g aN hJ
abbrev ppZ:=b tF tF
lemma KW:Aug 1 13 23 0 143 12 0:=matrix_leaf (by decide)
lemma KX:Aug 1 23 26 0 286 0 12:=matrix_leaf (by decide)
abbrev KY:=b KX KX
lemma pp0:Aug 1 4 23 0 48 11 0:=matrix_leaf (by decide)
abbrev kK:=f cG kE
lemma kL:Aug 1 4 4 0 4 0 3:=matrix_leaf (by decide)
abbrev nV:=b kL kL
abbrev hT:=O 0 bR dK
abbrev pp1:=u pp0 (i (b kK kK) (i (b bZ bZ) (L 2 nV (t hT hT))))
lemma pp2:Aug 1 8 23 0 88 12 0:=matrix_leaf (by decide)
abbrev pp3:=b pp2 pp2
abbrev pp4:=c pp1 (b pp3 pp3)
lemma KZ:Aug 1 4 5 0 15 0 1:=matrix_leaf (by decide)
abbrev fZ:=b KZ KZ
lemma d7:Aug 1 2 4 0 2 3 0:=matrix_leaf (by decide)
abbrev a4:=o nB bY
abbrev f0:=t d7 a4
abbrev K0:=h f0 aU
abbrev pp5:=e fZ K0
lemma pp6:Aug 1 4 11 0 24 5 0:=matrix_leaf (by decide)
abbrev pp7:=f d1 fV
abbrev pp8:=a (d pp5 (b pp6 pp6)) (b pp7 pp7)
lemma pp9:Aug 1 9 23 0 99 12 0:=matrix_leaf (by decide)
abbrev pqA:=b pp9 pp9
abbrev pqB:=b pqA pqA
abbrev pqC:=f (t pp8 pp8) (b pqB pqB)
abbrev pqD:=F 2 pqC pqC
abbrev pqE:=b hK eT
abbrev pqF:=h pqE pqE
abbrev pqG:=a pqF pqF
lemma nW:Aug 1 3 6 0 6 4 0:=matrix_leaf (by decide)
abbrev K1:=l nW hI
abbrev pqH:=z K1 d6
lemma Bb:Aug 1 4 12 0 24 0 2:=matrix_leaf (by decide)
abbrev pqI:=d sU d1
abbrev pqJ:=t pqI pqI
abbrev K2:=B 2 Bb pqJ
abbrev nX:=b hK dM
abbrev Bc:=b hK nX
abbrev pqK:=h Bc Bc
abbrev K3:=b AK AL
abbrev Bd:=f AK (d K3 K3)
abbrev pqL:=d Bd Bd
abbrev pqM:=a Bd Bd
abbrev pqN:=d pqM pqM
abbrev nY:=o bG aC
abbrev pqO:=c nY nY
abbrev pqP:=c pqO pqO
abbrev pqQ:=h pqP pqP
abbrev pqR:=b pqQ pqQ
lemma q4B:Aug 1 2 24 1 23 0 0:=matrix_leaf (by decide)
abbrev pqS:=d q4B A9
abbrev pqT:=t pqS pqS
lemma pqU:Aug 1 3 24 0 36 12 0:=matrix_leaf (by decide)
abbrev K4:=b pqU pqU
abbrev pqV:=d pqT (d K4 K4)
lemma pqW:Aug 1 4 24 0 48 12 0:=matrix_leaf (by decide)
abbrev pqX:=b pqW pqW
abbrev pqY:=d pqX pqX
abbrev pqZ:=c pqY pqY
abbrev pq0:=F 4 (b pqR pqR) (f (D 2 pqV pqV) (d pqZ pqZ))
lemma pq1:Aug 1 24 26 0 260 0 14:=matrix_leaf (by decide)
abbrev nZ:=h (n d2 (h Ax Ax)) (b pq1 pq1)
lemma q4C:Aug 1 6 23 0 69 0 3:=matrix_leaf (by decide)
lemma K5:Aug 1 6 24 0 60 14 0:=matrix_leaf (by decide)
abbrev d8:=d Az d1
abbrev K6:=z nS d8
abbrev pq2:=g (b q4C cF) (l K5 (u K6 (t K6 K6)))
lemma q4D:Aug 1 7 47 0 98 33 0:=matrix_leaf (by decide)
abbrev kM:=o b5 aU
abbrev eV:=a kM aZ
abbrev n0:=a eV d4
abbrev pq3:=e kC (a hF aK)
lemma K7:Aug 1 7 47 0 203 18 0:=matrix_leaf (by decide)
lemma f1:Aug 1 13 47 0 260 27 0:=matrix_leaf (by decide)
abbrev K8:=b f1 f1
abbrev pq4:=b K8 K8
lemma q4E:Aug 1 6 47 0 120 27 0:=matrix_leaf (by decide)
lemma kN:Aug 1 7 47 0 140 27 0:=matrix_leaf (by decide)
abbrev tI:=f bI cX
lemma pq5:Aug 1 4 18 0 36 0 2:=matrix_leaf (by decide)
abbrev pq6:=b pq5 pq5
abbrev tJ:=c a3 pq6
abbrev pq7:=B 7 kN (A 7 (n tI tJ) (a (w AT (i Kk Kk)) A5))
abbrev K9:=B 13 f1 (C 7 (B 6 q4E (j Ke Ke)) pq7)
abbrev pq8:=B 13 K8 (B 13 f1 (B 13 f1 (B 13 f1 (B 13 f1 (B 13 f1 K9)))))
abbrev pq9:=B 7 kN (B 7 kN pq7)
abbrev prA:=b kN kN
abbrev prB:=b kN (b prA prA)
lemma tK:Aug 1 15 47 0 360 23 0:=matrix_leaf (by decide)
abbrev La:=b tK tK
abbrev Be:=b tK La
abbrev prC:=B 63 ppX (A 33 (C 15 (B 8 (B 4 (a (h (j (f tF (f tF (f tF (a nU tH)))) (c (l q4A KV) (d ppZ ppZ))) (b KW (b KW KW))) (b KX KY)) (A 4 (b KY KY) (F 2 pp4 pp4))) (A 4 pqD pqD)) (B 8 (a (h (E 7 (b pqG pqG) (d (E 4 (a pqH tH) (i K2 K2)) (a pqK pqK))) (h pqL pqL)) (c pqN pqN)) (A 4 pq0 pq0))) (F 20 (B 13 nZ (B 13 nZ (B 13 nZ (B 13 nZ (B 13 nZ (B 13 nZ (j (C 7 pq2 (B 7 q4D (w (i n0 AX) (D 2 pq3 pq3)))) (c pq2 (b K7 (b K7 K7)))))))))) (D 7 (D 13 pq4 pq8) (b (f pq9 (d prB prB)) (b tK (b Be Be))))))
lemma prD:Aug 1 2 23 0 36 5 0:=matrix_leaf (by decide)
lemma prE:Aug 1 2 3 0 6 0 0:=matrix_leaf (by decide)
abbrev cP:=a aD (d prE prE)
abbrev tL:=a sQ cP
lemma prF:Aug 1 2 12 0 18 3 0:=matrix_leaf (by decide)
abbrev tM:=a tL (d prF prF)
abbrev a5:=d bH bH
abbrev d9:=z a5 aF
abbrev Bf:=T 1 d9 dG
abbrev Lb:=a dG aK
abbrev prG:=e Bf Lb
abbrev prH:=E 4 (a (d prD prD) tM) (m prG prG)
lemma prI:Aug 1 6 12 0 24 8 0:=matrix_leaf (by decide)
abbrev prJ:=a (a fW (b prI prI)) (b K5 K5)
abbrev prK:=c prJ prJ
lemma Lc:Aug 1 3 47 0 54 29 0:=matrix_leaf (by decide)
abbrev kO:=a b6 aI
abbrev Bg:=a kO aC
abbrev Bh:=a aU aB
abbrev prL:=q Lc (g Bg (a hJ Bh))
lemma Ld:Aug 1 5 47 0 100 27 0:=matrix_leaf (by decide)
lemma Le:Aug 1 8 24 0 104 11 0:=matrix_leaf (by decide)
abbrev prM:=b Le (b Le Le)
lemma prN:Aug 1 5 47 0 115 24 0:=matrix_leaf (by decide)
abbrev prO:=b prN prN
abbrev Lf:=a fV fV
abbrev prP:=i pp1 (d pqT (d Lf Lf))
abbrev Lg:=c (w (b prO prO) prP) ppP
lemma prQ:Aug 1 3 47 0 42 33 0:=matrix_leaf (by decide)
lemma Lh:Aug 1 5 47 0 120 23 0:=matrix_leaf (by decide)
abbrev prR:=b Lh (b Lh Lh)
lemma kP:Aug 1 5 5 0 15 0 2:=matrix_leaf (by decide)
abbrev tN:=n (b dF dF) aD
lemma eW:Aug 1 3 3 0 6 0 1:=matrix_leaf (by decide)
abbrev Bi:=X 6 0 0 (V eW) eW
abbrev n1:=o bY Bi
abbrev Li:=O 0 tN n1
abbrev b2:=b kP Li
abbrev bA:=O 0 aE cO
abbrev hU:=W bA bA
abbrev kQ:=n b2 hU
lemma tO:Aug 1 5 12 0 35 5 0:=matrix_leaf (by decide)
abbrev bS:=Z 6 0 0 (U (V (U eW))) cO
abbrev f2:=W bS bS
abbrev Bj:=a f2 f2
abbrev prS:=f s8 Bj
abbrev prT:=a (B 1 tO (f nS (b s8 s8))) prS
abbrev prU:=e (a kQ (a hU hU)) prT
lemma Lj:Aug 1 13 47 0 299 24 0:=matrix_leaf (by decide)
abbrev prV:=b Lj Lj
abbrev prW:=x Lg (c (m (d (k prQ (q prQ prL)) prR) (t prU prU)) (b Lj (b prV prV)))
lemma tP:Aug 1 7 47 0 168 23 0:=matrix_leaf (by decide)
lemma Bk:Aug 1 3 47 0 72 23 0:=matrix_leaf (by decide)
lemma q4F:Aug 1 3 47 0 24 39 0:=matrix_leaf (by decide)
abbrev prX:=k Bk (l q4F po8)
abbrev prY:=c (E 7 (b tP tP) (E 7 tP (D 7 tP (B 7 tP (D 4 (k Bk prX) prP))))) (b nN (b KL KL))
abbrev n2:=B 8 prY (B 4 Lg Lg)
abbrev Lk:=D 15 (B 9 (j (b (w prH prH) (b prK prK)) (f (d (k Lc (k Lc prL)) (b Ld (b Ld Ld))) (a sW (b prM prM)))) prW) n2
lemma Ll:Aug 1 7 23 0 91 10 0:=matrix_leaf (by decide)
abbrev Lm:=b Ll Ll
abbrev prZ:=b Ll (b Lm Lm)
lemma tQ:Aug 1 5 11 0 22 0 3:=matrix_leaf (by decide)
abbrev pr0:=a dI j6
lemma tR:Aug 1 3 12 0 21 5 0:=matrix_leaf (by decide)
abbrev tS:=L 3 aE j3
abbrev Ln:=H 3 aE tS
lemma pr1:Aug 1 5 23 0 50 13 0:=matrix_leaf (by decide)
abbrev pr2:=b pr1 pr1
abbrev Lo:=b pr2 pr2
abbrev Bl:=b b1 b1
lemma f3:Aug 1 6 9 0 27 0 3:=matrix_leaf (by decide)
abbrev n3:=b f3 f3
lemma pr3:Aug 1 6 17 0 51 0 3:=matrix_leaf (by decide)
lemma q4G:Aug 1 3 30 0 6 28 0:=matrix_leaf (by decide)
lemma q4H:Aug 1 5 30 0 60 0 3:=matrix_leaf (by decide)
abbrev pr4:=o bH d3
abbrev eX:=o bH pr4
abbrev n4:=n b4 eX
abbrev Lp:=n bX n4
abbrev pr5:=a Lp Lp
abbrev pr6:=b (a (n (f cU Bl) n3) (b pr3 pr3)) (f q4G (b q4H pr5))
abbrev pr7:=s pr6 pr6
abbrev Lq:=F 4 (v (c prZ prZ) (c (d (g (b tQ (b tQ (f cG A4))) (q (c pr0 pr0) (k tR (g d6 Ln)))) Lo) (d Lo Lo))) (m pr7 pr7)
abbrev pr8:=B 14 Lq (B 7 Lq Lq)
lemma pr9:Aug 1 12 24 0 156 11 0:=matrix_leaf (by decide)
lemma Bm:Aug 1 6 24 0 78 11 0:=matrix_leaf (by decide)
abbrev psA:=b Bm Bm
lemma q4I:Aug 1 3 12 0 0 0 3:=matrix_leaf (by decide)
lemma q4J:Aug 1 3 12 0 0 12 0:=matrix_leaf (by decide)
abbrev aP:=b q4I q4J
abbrev psB:=g cM (a Kz aP)
lemma f4:Aug 1 3 5 1 8 0 0:=matrix_leaf (by decide)
lemma b9:Aug 1 3 5 0 9 2 0:=matrix_leaf (by decide)
abbrev hV:=b f4 b9
abbrev tT:=O 1 tN hV
abbrev cZ:=h a0 a0
abbrev tU:=a cZ cZ
abbrev psC:=a (a (n tT cZ) tU) (a tU tU)
lemma psD:Aug 1 16 24 0 208 11 0:=matrix_leaf (by decide)
lemma q4K:Aug 1 12 47 0 216 29 0:=matrix_leaf (by decide)
lemma f5:Aug 1 2 5 1 4 0 0:=matrix_leaf (by decide)
abbrev Lr:=f f5 b4
abbrev Ls:=a Lr s1
abbrev psE:=a (a Ls fV) Lf
abbrev psF:=s psE psE
abbrev Bn:=c (k (b Bk Bk) prX) (b tC (b tC tC))
lemma Lt:Aug 1 25 47 0 575 24 0:=matrix_leaf (by decide)
abbrev psG:=B 7 (F 2 (r (a Ax (b pr9 pr9)) (r (a cF psA) (j psB psB))) (c (s psC psC) (a po0 (b psD psD)))) (h (j (B 4 q4K (m psF psF)) Bn) (b Lt (b Lt Lt)))
abbrev psH:=B 15 psG psG
lemma q4L:Aug 1 2 23 0 18 14 0:=matrix_leaf (by decide)
abbrev tV:=e bV dG
abbrev psI:=s tV tV
lemma psJ:Aug 1 6 23 0 84 9 0:=matrix_leaf (by decide)
abbrev psK:=b psJ psJ
lemma Lu:Aug 1 11 23 0 110 13 0:=matrix_leaf (by decide)
abbrev Lv:=f cG fW
lemma psL:Aug 1 3 4 0 8 0 1:=matrix_leaf (by decide)
abbrev psM:=n hE (b psL psL)
abbrev psN:=c psM aZ
lemma psO:Aug 1 8 12 0 56 5 0:=matrix_leaf (by decide)
abbrev psP:=b psO psO
lemma Lw:Aug 1 14 23 0 154 12 0:=matrix_leaf (by decide)
abbrev Lx:=b Kn Kn
abbrev psQ:=a (f A1 Lx) cZ
abbrev cQ:=a aM aM
abbrev psR:=b psQ cQ
abbrev Bo:=b hK (b eT eT)
abbrev psS:=h Bo Bo
abbrev Bp:=a Bo Bo
abbrev psT:=c Bp Bp
lemma psU:Aug 1 24 30 0 300 0 14:=matrix_leaf (by decide)
abbrev psV:=b AC AC
lemma q4M:Aug 1 2 12 0 8 8 0:=matrix_leaf (by decide)
abbrev psW:=e kI (a (t q4M nS) hR)
abbrev psX:=t psW psW
lemma Bq:Aug 1 15 47 0 375 22 0:=matrix_leaf (by decide)
abbrev psY:=b Bq (b Bq Bq)
abbrev psZ:=F 7 (F 2 (F 2 (b (c (u q4L psI) psK) (b Lu (b Lu Lu))) (b (F 2 (h Lv Lv) (h (F 1 psN psN) psP)) (b Lw (b Lw Lw)))) (h (f (e psR psR) (a psS psS)) (h psT psT))) (B 7 (h (n d2 (h sS sS)) (b psU psU)) (c (w (c pm3 (d psV psV)) (m psX psX)) psY))
abbrev ps0:=B 13 psZ psZ
abbrev ps1:=B 7 fX ppD
lemma ps2:Aug 1 10 24 0 100 14 0:=matrix_leaf (by decide)
abbrev ps3:=a poA (b ps2 ps2)
abbrev ps4:=b ps3 ps3
abbrev ps5:=d (E 7 KN (E 7 fX (D 7 fX ps1))) (b ps4 ps4)
lemma ps6:Aug 1 6 12 0 42 5 0:=matrix_leaf (by decide)
abbrev ps7:=a (a fW (b ps6 ps6)) KJ
abbrev ps8:=g tB Kq
abbrev ps9:=c ps8 ps7
abbrev Ly:=f dH sR
lemma ptA:Aug 1 2 6 0 10 1 0:=matrix_leaf (by decide)
abbrev ptB:=d ptA ptA
abbrev ptC:=f ptB s1
lemma q4N:Aug 1 2 11 0 8 7 0:=matrix_leaf (by decide)
abbrev hW:=T 1 a5 hH
abbrev Br:=E 1 q4N hW
abbrev ptD:=f d1 a8
lemma tW:Aug 1 2 12 0 6 9 0:=matrix_leaf (by decide)
abbrev tX:=d tW d8
abbrev Lz:=d tR (b tR tR)
abbrev ptE:=f tX Lz
lemma tY:Aug 1 4 12 0 24 6 0:=matrix_leaf (by decide)
abbrev n5:=f bN cV
abbrev cA:=d aL cP
abbrev Bs:=a n5 cA
abbrev Bt:=b tY Bs
abbrev ptF:=d (b tY tY) Bt
lemma LA:Aug 1 6 24 0 66 13 0:=matrix_leaf (by decide)
abbrev tZ:=E 1 nO nK
abbrev LB:=a tZ bJ
abbrev LC:=C 5 (b (j ps7 ps9) Be) (E 4 (d (e Ly (a psQ (a ptC ptC))) prR) (g (b (c (a Br ptD) Lm) (a (c kQ kQ) (c ptE ptE))) (k (a ptF ptF) (l LA (l LA (l LA (k tM (e (e tZ tZ) LB))))))))
abbrev ptG:=B 24 (C 7 ps5 ps5) (B 16 LC (B 8 LC LC))
abbrev ptH:=e bV hF
abbrev ptI:=e ptH sT
abbrev ptJ:=C 7 (c tA tA) (C 7 tA (w ppN (m ptI ptI)))
abbrev ptK:=B 7 ptJ ptJ
lemma q4O:Aug 1 2 23 0 10 18 0:=matrix_leaf (by decide)
abbrev eY:=T 1 a5 j2
abbrev ptL:=e eY hF
lemma LD:Aug 1 5 23 0 46 0 3:=matrix_leaf (by decide)
lemma q4P:Aug 1 5 24 0 50 14 0:=matrix_leaf (by decide)
abbrev ptM:=d bX bX
lemma kR:Aug 1 3 4 0 6 2 0:=matrix_leaf (by decide)
abbrev LF:=O 3 kR tS
abbrev ptN:=L 3 (t a4 a4) LF
abbrev ptO:=O 5 bX ptN
abbrev Bu:=b tO tO
abbrev ptP:=d tO (b Bu Bu)
lemma ptQ:Aug 1 2 23 0 28 9 0:=matrix_leaf (by decide)
abbrev ptR:=d ptQ ptQ
lemma LG:Aug 1 5 47 0 130 21 0:=matrix_leaf (by decide)
lemma Bv:Aug 1 5 11 0 33 0 2:=matrix_leaf (by decide)
abbrev ptS:=b Bv Bv
abbrev LH:=z A1 aL
abbrev Bw:=c LH kD
lemma LI:Aug 1 5 23 0 45 14 0:=matrix_leaf (by decide)
lemma ptT:Aug 1 2 24 0 14 17 0:=matrix_leaf (by decide)
abbrev ptU:=g (b (e ptS Bw) (b LI (b LI LI))) (t (u ptT (e LB LB)) prT)
lemma t0:Aug 1 5 11 0 30 5 0:=matrix_leaf (by decide)
abbrev LJ:=b t0 t0
abbrev ptV:=d t0 (b LJ LJ)
abbrev ptW:=d ptV ptV
lemma n6:Aug 1 5 5 0 0 0 5:=matrix_leaf (by decide)
abbrev LK:=X 0 0 0 (V n6) n6
abbrev t1:=b n6 LK
abbrev ptX:=Z 0 0 0 (U (V (U t1))) (V (U t1))
abbrev LL:=h ptX ptX
abbrev aA:=n aD aB
abbrev hX:=d aA aA
abbrev ptY:=f aA (c hX hX)
abbrev Bx:=a t1 t1
lemma LM:Aug 1 5 24 0 65 11 0:=matrix_leaf (by decide)
abbrev ptZ:=b LM LM
abbrev pt0:=d LM (b ptZ ptZ)
abbrev pt1:=d pt0 pt0
abbrev pt2:=b tO Bu
abbrev pt3:=c pt2 pt2
abbrev pt4:=b pt3 pt3
lemma pt5:Aug 1 3 24 0 42 10 0:=matrix_leaf (by decide)
abbrev pt6:=b pt5 pt5
abbrev pt7:=j (a cF ppM) (g (f dH (f dH (f dH cF))) (j pt6 (c A8 pt6)))
lemma t2:Aug 1 15 47 0 315 26 0:=matrix_leaf (by decide)
abbrev pt8:=b t2 t2
abbrev pt9:=b t2 (b pt8 pt8)
abbrev puA:=e kI (t ptT (a nS d8))
abbrev By:=x t2 (j (s puA puA) ps9)
abbrev LN:=x t2 By
abbrev puB:=C 5 LN LN
abbrev puC:=F 26 (l (C 9 (A 5 (f (t (E 4 q4O (D 2 ptL ptL)) (a (n (d (f f5 a5) bA) hU) prS)) (d LD (b Ly Ly))) (Y 45 5 0 (D 5 q4P (a (G 5 ptM (H 5 bX ptO)) (b s4 s4))) (U (a ptP ptP)))) (E 8 (d (E 1 (a ptR tM) KH) (b LG (b LG LG))) (D 4 ptU ptU))) (j (a (a (d ptW ptW) (W (d LL LL) (b ptY (c Bx Bx)))) (d pt1 pt1)) (q (a (f cF sW) (a pt4 pt4)) (d (b ppO J7) (b sV (b J6 J6)))))) (B 20 (b (j pt7 pt7) (c pt9 pt9)) (B 10 puB puB))
abbrev puD:=B 48 puC puC
abbrev puE:=L 96 puD puD
abbrev LO:=d Lz Lz
abbrev puF:=b Bm psA
abbrev puG:=a (a (d fW (b fW fW)) (d LO LO)) (d puF puF)
abbrev puH:=e kI po7
abbrev puI:=s puH puH
lemma puJ:Aug 1 12 47 0 228 28 0:=matrix_leaf (by decide)
abbrev puK:=b puJ puJ
abbrev puL:=d cF Kf
abbrev puM:=c puL puL
lemma LP:Aug 1 12 13 0 65 0 7:=matrix_leaf (by decide)
abbrev puN:=b LP (b LP LP)
abbrev puO:=a puN puN
abbrev puP:=b puO puO
abbrev Bz:=e aN m9
abbrev LQ:=i Bz A3
lemma puQ:Aug 1 6 6 0 30 0 1:=matrix_leaf (by decide)
abbrev puR:=b puQ puQ
abbrev BA:=c LQ (a (a (h aM puR) A0) KJ)
lemma q4Q:Aug 1 2 24 0 16 16 0:=matrix_leaf (by decide)
abbrev puS:=t q4Q (z LH d8)
abbrev puT:=e po5 puS
abbrev puU:=j (s puT puT) BA
abbrev puV:=x tK puU
abbrev LR:=b puV Be
abbrev LS:=x By By
abbrev puW:=e kE po6
abbrev puX:=j (s puW puW) (c KV KI)
lemma BB:Aug 1 23 30 0 330 0 12:=matrix_leaf (by decide)
abbrev LU:=b BB BB
lemma puY:Aug 1 2 6 0 12 0 0:=matrix_leaf (by decide)
abbrev BC:=d puY puY
abbrev eA:=a aD BC
abbrev cB:=a ptB eA
lemma n7:Aug 1 3 15 0 30 0 1:=matrix_leaf (by decide)
lemma t3:Aug 1 3 15 0 30 5 0:=matrix_leaf (by decide)
abbrev f6:=b n7 t3
abbrev LV:=f cB f6
lemma cR:Aug 1 2 15 0 15 0 1:=matrix_leaf (by decide)
lemma eZ:Aug 1 2 8 0 8 4 0:=matrix_leaf (by decide)
abbrev BD:=d eZ eZ
abbrev kS:=a cN BD
abbrev BE:=c kS kS
abbrev f7:=f cR BE
abbrev n8:=c bO bO
abbrev LW:=a fM fY
abbrev t4:=n hG aI
abbrev t5:=e a1 t4
lemma n9:Aug 1 2 15 0 10 10 0:=matrix_leaf (by decide)
lemma kT:Aug 1 3 15 0 15 10 0:=matrix_leaf (by decide)
lemma oA:Aug 1 3 15 0 15 0 2:=matrix_leaf (by decide)
abbrev BF:=f n9 (b kT oA)
lemma puZ:Aug 1 8 15 0 80 5 0:=matrix_leaf (by decide)
abbrev pu0:=c BF (b puZ puZ)
abbrev oB:=k nA dL
abbrev BG:=h oB bZ
abbrev BH:=g eT BG
lemma BI:Aug 1 2 15 0 6 12 0:=matrix_leaf (by decide)
abbrev pu1:=Z 2 0 0 (U (V (U bW))) aF
lemma BJ:Aug 1 2 8 0 8 0 1:=matrix_leaf (by decide)
abbrev aJ:=d BJ BJ
abbrev dN:=z pu1 aJ
abbrev hY:=d BI dN
abbrev pu2:=c BH (c hY hY)
lemma pu3:Aug 1 6 15 0 72 3 0:=matrix_leaf (by decide)
abbrev e0:=z j1 a5
abbrev pu4:=e a4 a4
abbrev BK:=i e0 pu4
abbrev pu5:=d dN dN
abbrev BL:=f cU aL
abbrev BM:=b Km Km
abbrev pu6:=a BL BM
abbrev kU:=a cA cA
abbrev oC:=O 0 aL cA
abbrev BN:=o aL oC
abbrev LX:=h BN BN
lemma pu7:Aug 1 3 30 0 30 0 2:=matrix_leaf (by decide)
abbrev LY:=c (b pu7 pu7) bF
lemma pu8:Aug 1 6 30 0 90 0 3:=matrix_leaf (by decide)
abbrev LZ:=c LY (b pu8 pu8)
lemma pu9:Aug 1 12 30 0 180 0 6:=matrix_leaf (by decide)
abbrev pvA:=c LZ (b pu9 pu9)
lemma L0:Aug 1 6 15 0 60 5 0:=matrix_leaf (by decide)
abbrev bK:=z e0 aJ
abbrev pvB:=c bK bK
lemma e1:Aug 1 2 8 1 7 0 0:=matrix_leaf (by decide)
lemma q4R:Aug 1 5 8 0 0 0 5:=matrix_leaf (by decide)
lemma q4S:Aug 1 5 8 0 0 8 0:=matrix_leaf (by decide)
abbrev oD:=b q4R q4S
lemma pvC:Aug 1 6 15 0 66 4 0:=matrix_leaf (by decide)
lemma q4T:Aug 1 12 30 0 180 15 0:=matrix_leaf (by decide)
lemma kV:Aug 1 6 6 0 18 0 3:=matrix_leaf (by decide)
abbrev hZ:=b kV kV
abbrev L1:=h hZ AN
abbrev e2:=k bN dL
abbrev t6:=v sQ e2
abbrev eB:=f Kp aI
abbrev BO:=a bJ eB
lemma oE:Aug 1 6 15 0 45 0 3:=matrix_leaf (by decide)
abbrev pvD:=b oE oE
abbrev BP:=b oE pvD
abbrev pvE:=a BP BP
abbrev t7:=a dK dK
abbrev pvF:=a (a Bi t7) hR
abbrev pvG:=e pvF puS
abbrev pvH:=u AB pmY
abbrev pvI:=B 2 pvH pvH
lemma pvJ:Aug 1 14 24 0 154 13 0:=matrix_leaf (by decide)
abbrev pvK:=a sS (b pvJ pvJ)
lemma q4U:Aug 1 7 47 0 105 32 0:=matrix_leaf (by decide)
lemma L2:Aug 1 7 47 0 210 17 0:=matrix_leaf (by decide)
abbrev t8:=d tN tN
abbrev pvL:=a (a (h (h hV t8) j9) nI) (a nI nI)
abbrev pvM:=B 1 pvL pvL
abbrev pvN:=D 2 pvM pvM
abbrev q4V:=F 192 (L 120 (B 35 (B 21 (h (w (c puG puG) (b (m puI puI) (b puK puK))) (h (o cF (h puM puM)) (c puP puP))) (F 9 (C 9 (d (b (l tE BA) KS) ppT) (B 6 Bn (l Bn Bn))) prW)) (F 15 (D 10 (x LR LR) (x LR (b puV (b La La)))) n2)) (L 65 (D 15 (D 20 (B 10 LS LS) (B 10 LS (x By LN))) n2) (B 35 (F 15 (x (b (F 5 puX puX) (b LU LU)) (b (x BB (c (C 5 (a LV f7) (i (g n8 (c LW aO)) (s t5 t5))) (a pu0 pu0))) (b BB LU))) (B 6 (b (j (g pu2 pu2) (e (m (b pu3 pu3) (f BK pu5)) (h (c pu6 kU) LX))) (b pvA pvA)) (j (l LZ (b (e (m (b L0 L0) (c (i e0 (S 1 a4 a4)) pvB)) (c (e eT (f e1 oD)) (b pvC pvC))) LZ)) (b (l q4T (g (h L1 L1) (G 3 L1 (c (a t6 hZ) (f dJ BO))))) (c pvE pvE))))) (B 15 (C 15 (b (x Bq (j (s pvG pvG) (c (i AZ A3) (a KI poZ)))) psY) (C 8 (B 7 kN pq9) (D 4 pvI pvI))) (C 8 (B 7 pvK (B 7 pvK (c (B 7 q4U (w KA (D 2 KD KD))) (b L2 (b L2 L2))))) (w pvN pvN)))))) puE
abbrev pvO:=D 13 (b f1 pq4) pq8
abbrev pvP:=C 13 K9 K9
abbrev pvQ:=B 26 pvP pvP
lemma BQ:Aug 1 33 47 0 891 20 0:=matrix_leaf (by decide)
abbrev pvR:=b BQ (b BQ BQ)
abbrev pvS:=b pvR pvR
abbrev pvT:=b BQ (b pvS pvS)
lemma q4W:Aug 1 2 23 0 12 17 0:=matrix_leaf (by decide)
lemma L3:Aug 1 3 11 0 22 0 1:=matrix_leaf (by decide)
abbrev L4:=b L3 L3
abbrev pvU:=E 1 q4W (e L4 (f sU d8))
abbrev pvV:=s pvU pvU
abbrev pvW:=f d1 nI
abbrev pvX:=h pvW pvW
abbrev pvY:=E 1 nO hH
abbrev L5:=E 1 nO pvY
lemma BR:Aug 1 4 6 0 16 2 0:=matrix_leaf (by decide)
abbrev t9:=b BR BR
abbrev pvZ:=h n5 n5
abbrev pv0:=h (h (h L5 t9) pvZ) psP
abbrev pv1:=F 2 (b pvX pvX) (B 1 pv0 pv0)
lemma BS:Aug 1 9 47 0 207 24 0:=matrix_leaf (by decide)
abbrev pv2:=b BS BS
abbrev L6:=b pv2 pv2
abbrev L7:=d (b (l BS (l BS ppB)) L6) (b L6 L6)
abbrev pv3:=E 6 (A 4 (b (m pvV pvV) poO) (B 2 pv1 pv1)) (q L7 L7)
lemma kW:Aug 1 33 47 0 792 23 0:=matrix_leaf (by decide)
abbrev L8:=r puU (j BA BA)
abbrev L9:=b kW kW
abbrev pv4:=b L9 L9
abbrev pv5:=b pv4 pv4
abbrev pv6:=b kW L9
abbrev pv7:=b kW (b pv6 pv6)
lemma pv8:Aug 1 2 23 0 30 8 0:=matrix_leaf (by decide)
abbrev pv9:=d pv8 pv8
abbrev Ma:=a pv9 tM
abbrev pwA:=d Ma Ma
abbrev pwB:=r (c pwA pwA) (E 6 Ma (j LQ LQ))
abbrev pwC:=l (B 6 pwB pwB) L7
abbrev pwD:=D 15 pwC pwC
abbrev pwE:=b (B 22 kW (B 11 L8 L8)) pv5
abbrev pwF:=f dH ppU
abbrev pwG:=d A9 A9
abbrev Mb:=a dL aY
abbrev pwH:=g pwF (j pwG (a Mb aP))
abbrev pwI:=l pwH pwH
abbrev pwJ:=D 6 pwI pwI
abbrev Mc:=a d2 pwG
abbrev Md:=c Mc Mc
abbrev pwK:=c Mc Md
abbrev pwL:=b pwK pwK
abbrev pwM:=d pwL pwL
abbrev pwN:=d Md Md
abbrev pwO:=c pwN pwN
abbrev pwP:=d pwO pwO
abbrev pwQ:=c pwP pwP
abbrev pwR:=f (b (C 12 pwJ pwJ) (c pwM pwM)) (d pwQ pwQ)
lemma Me:Aug 1 27 47 0 567 26 0:=matrix_leaf (by decide)
lemma uA:Aug 1 3 11 0 9 8 0:=matrix_leaf (by decide)
abbrev pwS:=d uA (b uA kO)
abbrev Mf:=f uA pwS
abbrev uB:=d kJ kJ
abbrev Mg:=f hH cA
abbrev pwT:=g (a (f uA Mf) (h uB uB)) (l Bm (e (e Mg Mg) (a Mg oC)))
lemma q4X:Aug 1 3 23 0 23 0 2:=matrix_leaf (by decide)
lemma q4Y:Aug 1 3 24 0 30 14 0:=matrix_leaf (by decide)
abbrev pwU:=g (d q4X kI) (q q4Y Kd)
lemma pwV:Aug 1 3 23 0 21 16 0:=matrix_leaf (by decide)
abbrev pwW:=b pwV pwV
abbrev kX:=a ppY aB
abbrev c0:=Z 6 0 0 (U (V (U eW))) bS
abbrev bB:=a cO cO
abbrev uC:=a c0 bB
abbrev f8:=a bB bB
abbrev pwX:=a uC f8
lemma dO:Aug 1 3 9 0 9 6 0:=matrix_leaf (by decide)
abbrev kY:=g aE hI
abbrev Mh:=l dO kY
lemma kZ:Aug 1 3 9 0 9 0 2:=matrix_leaf (by decide)
abbrev bT:=f a2 cW
abbrev Mi:=d kZ bT
abbrev Mj:=f Mh Mi
abbrev oF:=b dO kZ
abbrev Mk:=b dO oF
abbrev pwY:=h Mj (Y 9 0 0 Mi (U Mk))
abbrev pwZ:=b Me Me
abbrev Ml:=b pwZ pwZ
lemma BT:Aug 1 11 47 0 286 21 0:=matrix_leaf (by decide)
abbrev pw0:=b BT (b BT BT)
abbrev pw1:=f ps1 (b BT (b pw0 pw0))
abbrev pw2:=F 200 (D 39 (h (D 104 (D 13 pvO pvO) (B 52 pvQ pvQ)) (b pvT pvT)) (F 11 (D 14 pv3 pv3) (b (b (B 11 kW L8) pv5) (b kW (b pv7 pv7))))) (D 96 (F 44 (D 30 pwD pwD) (B 22 pwE pwE)) (F 48 (D 24 pwR pwR) (D 27 (b (b (B 21 Me (C 15 (j pwT pwT) (C 9 (q pwU pwU) (A 6 (j (d pwW pwW) (f (g kX AT) pwX)) (g pwY pwY))))) Ml) (b Ml Ml)) (D 14 (D 13 (b eU ppH) (B 13 (b eU A6) ppJ)) (B 7 pw1 pw1)))))
abbrev Mm:=A 1458 (F 679 (F 549 (F 124 pnF pnF) q30) (F 357 (D 161 prC prC) (D 210 (A 77 (L 35 Lk Lk) (O 42 Lk (D 21 pr8 pr8))) (B 112 ppX (A 52 (B 30 psH psH) (B 26 ps0 ps0)))))) (C 738 (A 372 (F 192 (D 80 (F 38 ptG ptG) (F 50 (D 15 n2 n2) (D 35 n2 (B 28 prY (B 14 ptK ptK))))) puE) q4V) (A 369 pw2 pw2))
lemma rwE:Aug 47 375 419 8802 0 0 0:=C 5868 Mm (C 2934 Mm Mm)
lemma pw3:Aug 1 5 25 0 60 13 0:=matrix_leaf (by decide)
abbrev pw4:=b pw3 pw3
abbrev Mn:=b pw4 pw4
lemma k0:Aug 1 5 6 0 15 3 0:=matrix_leaf (by decide)
abbrev BU:=b aM aM
abbrev BV:=d k0 BU
abbrev pw5:=a BV BV
lemma oG:Aug 1 5 5 0 10 0 3:=matrix_leaf (by decide)
abbrev uD:=b oG oG
abbrev uE:=X 10 0 0 (V oG) uD
lemma Mo:Aug 1 5 7 0 5 6 0:=matrix_leaf (by decide)
abbrev pw6:=O 5 nL ptN
abbrev BW:=E 5 Mn (A 5 pw5 (A 5 (W uE uE) (x Mo (H 5 nL (H 5 nL pw6)))))
abbrev Mp:=C 5 (d Mn Mn) BW
lemma q4Z:Aug 1 5 8 0 5 7 0:=matrix_leaf (by decide)
abbrev h0:=X 15 0 0 (V kP) b2
abbrev h1:=b kP kP
abbrev pw7:=d q4Z (Z 15 0 0 (U (V (U h0))) (V (U (b h1 h1))))
lemma f9:Aug 1 5 13 0 30 7 0:=matrix_leaf (by decide)
abbrev uF:=o bH cQ
abbrev pw8:=a (h pw7 pw7) (f f9 (f f9 (f f9 (d f9 (b f9 (b f9 uF))))))
lemma Mq:Aug 1 9 25 0 117 12 0:=matrix_leaf (by decide)
abbrev pw9:=b Mq Mq
abbrev pxA:=b Mq (b pw9 pw9)
abbrev pxB:=c pw8 pxA
abbrev oH:=Z 1 0 0 (U (V nJ)) j8
abbrev pxC:=f oH Lx
abbrev pxD:=b pxC pxC
lemma c1:Aug 1 2 13 0 13 0 1:=matrix_leaf (by decide)
abbrev c2:=a sQ cN
abbrev uG:=c c2 c2
abbrev k1:=f c1 uG
abbrev pxE:=a (a pxD pxD) (b k1 k1)
abbrev Mr:=A 10 (h Mp pxB) (F 5 (C 5 (d pxE pxE) BW) (c BW pxA))
abbrev pxF:=a bO aA
abbrev pxG:=a pxF pxF
abbrev pxH:=a pxG pxG
abbrev uH:=a aX bF
abbrev h2:=a b8 b6
abbrev k2:=e aB h2
abbrev h3:=a b8 aV
abbrev h4:=a a9 a9
abbrev pxI:=a (e aB h3) h4
abbrev Ms:=e uH pxI
abbrev Mt:=i (e pxH (e uH (a k2 a3))) (e Ms Ms)
abbrev pxJ:=E 6 Mt (q Mt Mt)
abbrev Mu:=B 9 pxJ pxJ
lemma q40:Aug 1 6 275 0 123 255 0:=matrix_leaf (by decide)
abbrev oI:=b eW eW
abbrev k3:=W oI oI
abbrev oJ:=a k3 k3
abbrev pxK:=d oJ oJ
lemma BX:Aug 1 2 6 0 2 5 0:=matrix_leaf (by decide)
abbrev oK:=d BX j6
abbrev pxL:=d oK oK
abbrev h5:=O 3 aX tS
abbrev Mv:=O 3 a0 h5
abbrev Mw:=v pxL Mv
lemma uI:Aug 1 6 9 0 9 0 5:=matrix_leaf (by decide)
abbrev Mx:=b uI (b uI uI)
abbrev BY:=z bS k3
abbrev uJ:=b kZ kZ
abbrev c3:=d kZ uJ
abbrev BZ:=a BY c3
abbrev pxM:=c BZ BZ
abbrev B0:=a (g (d pxK pxK) (b Mw Mx)) (b pxM pxM)
abbrev dP:=o bG aV
abbrev pxN:=a dP aN
abbrev pxO:=c pxN pxN
abbrev B1:=k bN oB
lemma q41:Aug 1 6 7 0 0 7 0:=matrix_leaf (by decide)
lemma q42:Aug 1 6 7 0 0 0 6:=matrix_leaf (by decide)
abbrev B2:=b q41 q42
abbrev k4:=d cP cP
lemma k5:Aug 1 4 6 0 18 0 1:=matrix_leaf (by decide)
abbrev oL:=d k4 k4
abbrev k6:=f k5 oL
abbrev oM:=b k5 k4
abbrev My:=f k5 (d k5 oM)
lemma k7:Aug 1 4 9 0 9 0 3:=matrix_leaf (by decide)
abbrev Mz:=b k7 k7
abbrev pxP:=b k7 Mz
abbrev pxQ:=a pxP pxP
abbrev pxR:=d pxQ pxQ
abbrev pxS:=g B0 (b (g pxO (a (v fS B1) (n aL B2))) (a (a (O 0 k4 k6) (h My My)) pxR))
abbrev bC:=a cH dI
abbrev bL:=d a2 a2
abbrev MA:=a bC bL
abbrev B3:=a a4 a5
lemma q43:Aug 1 4 5 0 0 5 0:=matrix_leaf (by decide)
lemma q44:Aug 1 4 5 0 0 0 4:=matrix_leaf (by decide)
abbrev uK:=b q43 q44
abbrev B4:=a hT uK
abbrev MB:=e (s B3 B3) B4
abbrev pxT:=W oM oM
lemma MC:Aug 1 3 4 0 9 1 0:=matrix_leaf (by decide)
abbrev oN:=b MC MC
abbrev B5:=d MC oN
abbrev oO:=W B5 B5
abbrev pxU:=h oL oL
lemma pxV:Aug 1 2 137 0 228 23 0:=matrix_leaf (by decide)
lemma pxW:Aug 1 2 34 0 60 4 0:=matrix_leaf (by decide)
lemma pxX:Aug 1 2 17 0 28 3 0:=matrix_leaf (by decide)
lemma pxY:Aug 1 2 9 0 18 0 0:=matrix_leaf (by decide)
abbrev MD:=d pxY pxY
abbrev gA:=a cW MD
abbrev pxZ:=a (d pxX pxX) gA
lemma px0:Aug 1 2 69 0 116 11 0:=matrix_leaf (by decide)
abbrev h6:=z bP a5
abbrev gB:=T 0 aJ h6
abbrev ME:=a gB gB
abbrev k8:=T 0 aJ bC
abbrev k9:=z a4 a5
abbrev B6:=z k9 bL
abbrev MF:=e k8 B6
abbrev lA:=T 0 bP bP
abbrev B7:=a lA bL
abbrev b3:=z bC bC
abbrev px1:=a k8 b3
abbrev px2:=e (e (a ME ME) (e (a k8 k8) MF)) (a (e ME MF) (a (a B7 B7) px1))
abbrev px3:=D 2 px2 px2
abbrev px4:=E 4 (a (d pxV pxV) (a (a (d pxW pxW) pxZ) (d px0 px0))) px3
abbrev c4:=n aD b6
abbrev B8:=a c4 aA
abbrev MG:=a B8 B8
abbrev gC:=n aD aY
abbrev lB:=a aB gC
abbrev B9:=a k2 h4
abbrev px5:=e MG B9
abbrev px6:=w (i (e (a MG MG) (e (a lB h4) B9)) (e px5 px5)) px3
abbrev uL:=h bA bA
lemma MH:Aug 1 5 9 0 18 0 3:=matrix_leaf (by decide)
abbrev MI:=b MH MH
lemma MJ:Aug 1 5 17 0 34 0 3:=matrix_leaf (by decide)
abbrev uM:=b MJ (b MJ MJ)
abbrev MK:=a uM uM
lemma ML:Aug 1 5 18 0 18 0 4:=matrix_leaf (by decide)
abbrev gD:=a bC bC
abbrev px7:=F 1 hG hG
abbrev MM:=a px7 a0
abbrev Ca:=e MM h2
abbrev px8:=g MK (g uM (l ML (j gD Ca)))
lemma eC:Aug 1 5 5 0 5 0 4:=matrix_leaf (by decide)
abbrev oP:=b eC cL
abbrev uN:=o b9 oP
abbrev MN:=b tQ tQ
abbrev px9:=f f4 bA
abbrev uO:=b oG uD
abbrev pyA:=n px9 uO
abbrev pyB:=e pyA pyA
abbrev MO:=i (a uN (b tQ MN)) pyB
lemma q45:Aug 1 3 68 0 0 0 3:=matrix_leaf (by decide)
lemma q46:Aug 1 3 68 0 0 68 0:=matrix_leaf (by decide)
lemma q47:Aug 1 3 34 0 0 0 3:=matrix_leaf (by decide)
lemma q48:Aug 1 3 34 0 0 34 0:=matrix_leaf (by decide)
abbrev pyC:=b q47 q48
lemma q49:Aug 1 3 9 0 0 0 3:=matrix_leaf (by decide)
lemma q5A:Aug 1 3 9 0 0 9 0:=matrix_leaf (by decide)
abbrev bM:=b q49 q5A
abbrev Cb:=a aB bM
abbrev dQ:=O 0 b5 aD
abbrev oQ:=a dQ aZ
abbrev lC:=a oQ bM
lemma q5B:Aug 1 3 17 0 0 0 3:=matrix_leaf (by decide)
lemma q5C:Aug 1 3 17 0 0 17 0:=matrix_leaf (by decide)
abbrev uP:=b q5B q5C
abbrev Cc:=e uP lC
abbrev pyD:=e pyC Cc
abbrev pyE:=i (e (b q45 q46) (e pyC (e Cb lC))) (e pyD pyD)
abbrev pyF:=q pyE pyE
abbrev pyG:=C 12 (A 5 (g (a (a (a (o hV uL) (b MH MI)) uM) MK) px8) (i px8 (i MK MO))) (r pyF pyF)
abbrev pyH:=e uH B9
abbrev MP:=i (e pxH Ms) (e pyH pyH)
abbrev MQ:=a aJ bC
abbrev Cd:=a MQ MQ
lemma MR:Aug 1 2 10 0 10 0 1:=matrix_leaf (by decide)
abbrev aW:=d MR MR
abbrev MS:=a e0 aW
lemma h7:Aug 1 2 17 0 17 0 1:=matrix_leaf (by decide)
abbrev uQ:=d h7 h7
abbrev Ce:=z B3 bL
abbrev MT:=e uQ B6
abbrev pyI:=e (e (a Cd Cd) (e (a MS MS) (e uQ Ce))) (a (e Cd MT) (a Cd (a uQ gD)))
abbrev pyJ:=C 7 (j MP MP) (w MP (D 2 pyI pyI))
abbrev MU:=C 13 pyJ pyJ
abbrev MV:=a (a KP aG) m7
lemma MW:Aug 1 6 51 0 156 25 0:=matrix_leaf (by decide)
abbrev pyK:=f MV (b MW (b MW MW))
lemma q5D:Aug 1 7 51 0 84 39 0:=matrix_leaf (by decide)
lemma q5E:Aug 1 2 51 0 36 33 0:=matrix_leaf (by decide)
abbrev oR:=a hE bP
abbrev eD:=T 1 aF oR
abbrev uR:=T 1 a8 eD
abbrev MX:=i aY (n nD a0)
abbrev Cf:=a fU a1
abbrev MY:=e MX Cf
abbrev lD:=a a0 aO
abbrev pyL:=a lD lD
lemma MZ:Aug 1 9 51 0 234 25 0:=matrix_leaf (by decide)
abbrev pyM:=C 9 (j pyK pyK) (c (E 6 MV (B 6 q5D (E 6 q5E (g (m uR (s uR uR)) (c MY pyL))))) (b MZ (b MZ MZ)))
lemma M0:Aug 1 7 51 0 126 33 0:=matrix_leaf (by decide)
lemma pyN:Aug 1 3 51 0 36 39 0:=matrix_leaf (by decide)
abbrev M1:=o f4 oP
abbrev Cg:=g aY kH
abbrev h8:=z cO k3
abbrev M2:=T 0 bB h8
abbrev pyO:=f Cg M2
abbrev oS:=g aE fM
abbrev M3:=g aZ oS
abbrev M4:=a bS c3
abbrev e3:=f b9 bA
abbrev uS:=o b9 uN
abbrev pyP:=B 9 M0 (E 9 pyN (E 9 pyN (A 5 (g (a M1 uN) pyO) (i (f M3 M4) (a (O 0 (B 1 f4 f4) e3) uS)))))
abbrev h9:=O 0 a2 Ku
abbrev pyQ:=n nM Kx
abbrev pyR:=T 2 cH (t bR bR)
abbrev M5:=i aF pyR
lemma M6:Aug 1 5 6 0 0 0 5:=matrix_leaf (by decide)
lemma q5F:Aug 1 5 6 0 0 6 0:=matrix_leaf (by decide)
abbrev uT:=b M6 q5F
abbrev Ch:=t f5 f5
abbrev Ci:=E 4 f5 (m Ch Ch)
abbrev M7:=G 5 b4 Ci
abbrev pyS:=A 9 (a h9 pyQ) (a (C 5 (m M5 M5) (A 5 uT M7)) (o a2 (h fT fT)))
lemma M8:Aug 1 9 51 0 171 32 0:=matrix_leaf (by decide)
abbrev Cj:=B 9 M8 pyS
abbrev pyT:=B 9 pyS (B 9 M8 (B 9 M8 Cj))
abbrev pyU:=d fO bI
abbrev oT:=T 1 aF pyU
abbrev pyV:=e a8 oT
abbrev c5:=d c1 c1
abbrev pyW:=z eD c5
abbrev M9:=e pyV pyW
abbrev Na:=D 2 M9 M9
lemma Nb:Aug 1 2 51 0 38 32 0:=matrix_leaf (by decide)
abbrev pyX:=u Nb (u Nb (u Nb M9))
abbrev pyY:=o b5 aI
abbrev uU:=e aY pyY
abbrev iA:=a fU bO
abbrev pyZ:=e iA iA
abbrev py0:=e uR Ki
lemma py1:Aug 1 2 13 0 20 3 0:=matrix_leaf (by decide)
abbrev Nc:=d py1 py1
abbrev iB:=a tL Nc
abbrev iC:=d d7 j8
abbrev py2:=a hR (a iC bT)
lemma Nd:Aug 1 2 14 0 14 0 1:=matrix_leaf (by decide)
lemma iD:Aug 1 2 14 0 14 7 0:=matrix_leaf (by decide)
abbrev dR:=d Nd iD
lemma py3:Aug 1 5 26 0 90 8 0:=matrix_leaf (by decide)
abbrev py4:=e (f iB (f iB py2)) (f (a LH dR) (b py3 py3))
lemma Nf:Aug 1 14 51 0 448 19 0:=matrix_leaf (by decide)
lemma Ng:Aug 1 7 51 0 224 19 0:=matrix_leaf (by decide)
abbrev py5:=b Ng Ng
abbrev py6:=b Ng (b py5 py5)
abbrev py7:=c py6 py6
lemma Ck:Aug 1 19 51 0 361 32 0:=matrix_leaf (by decide)
abbrev py8:=b Ck (b Ck Ck)
abbrev py9:=b Ck (b py8 py8)
lemma e4:Aug 1 27 51 0 675 26 0:=matrix_leaf (by decide)
lemma pzA:Aug 1 3 51 0 75 26 0:=matrix_leaf (by decide)
abbrev Cl:=q pzA MV
lemma q5G:Aug 1 2 25 0 24 13 0:=matrix_leaf (by decide)
abbrev Nh:=z nD bP
abbrev pzB:=i aF Nh
lemma pzC:Aug 1 2 26 0 26 13 0:=matrix_leaf (by decide)
lemma Ni:Aug 1 2 26 0 26 0 1:=matrix_leaf (by decide)
abbrev pzD:=d Ni Ni
abbrev Nj:=a (u q5G (i a8 pzB)) (f pzC pzD)
abbrev Nk:=E 4 Cl (D 2 Nj Nj)
abbrev pzE:=C 7 (q Cl Cl) Nk
abbrev Cm:=C 14 pzE (C 7 Nk Nk)
abbrev Nl:=B 27 e4 (B 27 e4 (B 27 e4 (B 27 e4 (B 27 e4 Cm))))
abbrev pzF:=B 81 Nl (B 54 Cm (B 27 Cm Cm))
abbrev Nm:=b e4 e4
abbrev Nn:=b e4 Nm
abbrev pzG:=b Nn Nn
abbrev pzH:=B 27 Nn Nl
abbrev No:=D 27 pzF (B 27 pzG pzH)
abbrev pzI:=L 135 (B 2 (B 69 (B 15 pyM pyM) (C 33 (C 18 (D 9 pyP pyP) pyT) (C 18 (D 7 (E 4 Na (B 2 pyX pyX)) (B 7 M0 (B 7 M0 (w (i (e aC uU) pyZ) (D 2 py0 py0))))) pyT))) (c (d (b (s py4 py4) (b Nf (b Nf Nf))) (b py7 py7)) (b py9 py9))) No
abbrev pzJ:=L 135 No No
abbrev Cn:=b e4 pzG
abbrev pzK:=F 135 (D 27 (b e4 (b Cn Cn)) (B 27 Cn (B 27 (b Nm Nm) Nl))) (D 27 pzF (B 27 Cn pzH))
lemma iE:Aug 1 13 51 0 325 26 0:=matrix_leaf (by decide)
abbrev Np:=b iE iE
lemma uV:Aug 1 19 51 0 494 25 0:=matrix_leaf (by decide)
abbrev Nq:=b uV uV
abbrev pzL:=b uV Nq
abbrev pzM:=b pzL pzL
abbrev pzN:=c (D 13 (b Np Np) (B 13 Np (B 13 iE (B 13 iE (B 13 iE (B 13 iE (B 13 iE (B 13 iE pzE)))))))) (b uV (b pzM pzM))
lemma uW:Aug 1 35 51 0 665 32 0:=matrix_leaf (by decide)
lemma pzO:Aug 1 2 25 0 30 10 0:=matrix_leaf (by decide)
abbrev pzP:=d pzO pzO
lemma pzQ:Aug 1 2 13 0 16 5 0:=matrix_leaf (by decide)
abbrev pzR:=a pzP (a c2 (d pzQ pzQ))
abbrev pzS:=d pzR pzR
abbrev Cp:=e a8 fP
abbrev pzT:=a fP c5
abbrev Nr:=e Cp pzT
lemma q5H:Aug 1 3 14 0 0 0 3:=matrix_leaf (by decide)
lemma q5I:Aug 1 3 14 0 0 14 0:=matrix_leaf (by decide)
abbrev cC:=b q5H q5I
abbrev Cq:=a hM cC
abbrev pzU:=g aY oS
abbrev oU:=a aU bM
abbrev pzV:=a pzU oU
abbrev Ns:=g Cq pzV
abbrev oV:=c c2 uG
lemma Nt:Aug 1 6 26 0 90 11 0:=matrix_leaf (by decide)
abbrev uX:=b Nt Nt
abbrev pzW:=c Ns (a (a A0 oV) uX)
abbrev pzX:=B 15 uW (r (C 9 (c pzS pzS) (C 5 (m Nr Nr) (j Nr Ns))) (j pzW pzW))
abbrev pzY:=b uW (b uW uW)
lemma q5J:Aug 1 8 51 0 152 32 0:=matrix_leaf (by decide)
abbrev pzZ:=B 35 (B 15 pzX pzX) (B 35 pzY (B 35 uW (C 18 (C 9 (B 8 q5J (w Na Na)) Cj) (C 9 Cj Cj))))
lemma pz0:Aug 1 8 51 0 208 25 0:=matrix_leaf (by decide)
lemma Nu:Aug 1 3 51 0 78 25 0:=matrix_leaf (by decide)
lemma q5K:Aug 1 6 25 0 0 25 0:=matrix_leaf (by decide)
lemma q5L:Aug 1 6 25 0 0 0 6:=matrix_leaf (by decide)
lemma Nv:Aug 1 6 6 0 0 0 6:=matrix_leaf (by decide)
abbrev uY:=X 0 0 0 Nv (V Nv)
lemma q5M:Aug 1 6 13 0 0 13 0:=matrix_leaf (by decide)
lemma q5N:Aug 1 6 13 0 0 0 6:=matrix_leaf (by decide)
abbrev Nw:=b q5M q5N
abbrev pz1:=r (b pz0 pz0) (r (b Nu Nu) (A 6 (b q5K q5L) (a (A 6 uY (H 6 bN (j dL dL))) Nw)))
lemma pz2:Aug 1 35 51 0 910 25 0:=matrix_leaf (by decide)
lemma pz3:Aug 1 5 51 0 125 26 0:=matrix_leaf (by decide)
lemma Nx:Aug 1 5 51 0 130 25 0:=matrix_leaf (by decide)
abbrev pz4:=b Nx Nx
abbrev pz5:=d Nx (b pz4 pz4)
abbrev gE:=f bN aF
abbrev lE:=h aV aV
abbrev eE:=z J1 cH
abbrev e5:=T 1 bP eE
abbrev uZ:=z e5 bL
lemma pz6:Aug 1 2 17 0 24 5 0:=matrix_leaf (by decide)
lemma pz7:Aug 1 2 9 0 12 3 0:=matrix_leaf (by decide)
abbrev pz8:=a cW (d pz7 pz7)
abbrev iF:=a (d pz6 pz6) pz8
abbrev oW:=T 1 aJ e5
lemma Ny:Aug 1 3 10 0 0 0 3:=matrix_leaf (by decide)
lemma q5O:Aug 1 3 10 0 0 10 0:=matrix_leaf (by decide)
abbrev aQ:=b Ny q5O
abbrev lF:=a bO aQ
lemma q5P:Aug 1 4 8 0 16 4 0:=matrix_leaf (by decide)
lemma Nz:Aug 1 4 8 0 16 0 2:=matrix_leaf (by decide)
abbrev pz9:=b q5P Nz
lemma e6:Aug 1 2 9 0 6 6 0:=matrix_leaf (by decide)
abbrev u0:=f e6 oF
abbrev pAA:=a pz9 u0
abbrev gF:=T 1 aJ B3
abbrev pAB:=s gF gF
abbrev lG:=a aL (z aL aL)
abbrev pAC:=c lG lG
abbrev pAD:=C 5 (j (e oW uZ) (g lF Ca)) (g (m pAA pAB) (c MB pAC))
lemma pAE:Aug 1 2 8 0 4 6 0:=matrix_leaf (by decide)
abbrev u1:=d BJ eZ
abbrev NA:=d pAE u1
lemma lH:Aug 1 3 9 0 18 0 1:=matrix_leaf (by decide)
lemma gG:Aug 1 3 9 0 18 3 0:=matrix_leaf (by decide)
abbrev c6:=b lH gG
abbrev iG:=a bT bT
abbrev pAF:=B 30 (h (r pz1 pz1) (b pz2 pz2)) (F 25 (c (c (D 5 pz3 (x pz3 (q Nj Cl))) (d pz5 pz5)) (b uV (b Nq Nq))) (b (F 10 (C 10 (c (g (i (h gE lE) (s h2 h2)) (m uZ (s uZ uZ))) (f iF (d iF iF))) pAD) (C 10 (f iF (f iF (f iF (f iF (f iF (a (a NA c6) iG)))))) pAD)) pzY))
abbrev oX:=a pmO c2
abbrev Cr:=c oX oX
abbrev oY:=c oX Cr
abbrev Cs:=c oX (c oY oY)
abbrev pAG:=d oY (b oY oY)
abbrev pAH:=f oY (c pAG pAG)
abbrev pAI:=d Cs (b pAH pAH)
lemma Ct:Aug 1 13 17 0 85 0 8:=matrix_leaf (by decide)
abbrev pAJ:=b Ct (b Ct Ct)
abbrev pAK:=b Ct (b pAJ pAJ)
abbrev pAL:=a pAK pAK
abbrev pAM:=d pAL pAL
abbrev u2:=a pzP (a c2 Nc)
abbrev pAN:=d u2 u2
abbrev NB:=e pyV (a oT c5)
abbrev pAO:=e Cf Cf
abbrev pAP:=i (a nP cY) pAO
abbrev pAQ:=k u2 pAP
abbrev pAR:=k u2 (k u2 pAQ)
lemma u3:Aug 1 35 51 0 735 30 0:=matrix_leaf (by decide)
abbrev NC:=b u3 u3
abbrev pAS:=b u3 NC
abbrev ND:=F 255 (D 162 pzK pzK) (D 99 (F 130 (B 13 pzN pzN) (B 65 pzZ pzZ)) (B 15 (B 42 pAF pAF) (F 15 (h (o (b Cs Cs) (o Cs (h pAI pAI))) (d pAM pAM)) (b (b (r (C 9 (c pAN pAN) (C 5 (m NB NB) (j NB pAP))) (j pAR pAR)) (b u3 (b NC NC))) (b u3 (b pAS pAS))))))
abbrev pAT:=A 1158 (F 579 (F 540 (L 236 pzI pzI) (L 270 pzJ pzJ)) ND) (F 579 ND ND)
lemma rwF:Aug 51 227 275 5778 0 0 0:=E 5498 (C 142 (B 78 (A 30 (A 15 (A 5 (F 5 Mp Mp) (h (C 5 pw8 BW) pxB)) Mr) (A 15 Mr Mr)) (C 42 (D 18 Mu Mu) (E 24 Mu (D 24 q40 (A 12 (A 6 (g B0 B0) pxS) (A 6 (g B0 (b (g pxO (j MA MB)) (a (a pxT (o oO pxU)) pxR))) pxS)))))) (B 78 (B 42 (C 14 (w px4 px4) (C 7 px6 px6)) (C 21 pyG pyG)) (B 52 MU (B 26 MU MU)))) (C 2749 pAT pAT)
lemma q5Q:M 4 1 2 0 0 3 0 1 0 0 0:=Q rfl
lemma q5R:M 4 1 2 0 0 3 0 1 0 1 0:=Q rfl
lemma q5S:M 1 10 2 0 0 0 0 1 0 2 0:=P rfl
lemma q5T:M 2 6 1 0 3 0 4 1 0 0 2:=R rfl
lemma q5U:M 2 4 1 0 2 0 2 1 0 0 3:=R rfl
lemma q5V:M 1 2 2 0 0 0 0 1 0 0 4:=P rfl
abbrev pAU:=f nO dP
abbrev u4:=T 0 j1 j1
abbrev iH:=f d7 u4
abbrev pAV:=h iH iH
lemma q5W:M 3 1 2 0 0 3 0 1 4 0 0:=Q rfl
lemma q5X:M 3 1 2 0 0 3 0 1 4 1 0:=Q rfl
lemma q5Y:M 3 2 1 0 0 0 3 1 7 0 0:=R rfl
lemma q5Z:M 3 2 1 0 0 0 3 1 7 0 1:=R rfl
lemma lI:Aug 1 3 4 0 3 3 0:=matrix_leaf (by decide)
abbrev iI:=b lI aU
abbrev u5:=h iI iI
abbrev pAW:=a u5 u5
lemma q50:Aug 1 4 12 0 12 9 0:=matrix_leaf (by decide)
lemma q51:M 3 1 2 0 0 3 0 1 10 0 0:=Q rfl
lemma q52:M 3 1 2 0 0 3 0 1 10 1 0:=Q rfl
lemma Cu:Aug 1 2 3 0 0 0 2:=matrix_leaf (by decide)
lemma q53:M 3 2 1 0 0 0 3 1 13 0 0:=R rfl
lemma q54:M 3 2 1 0 0 0 3 1 13 0 1:=R rfl
lemma q55:M 3 1 2 0 0 3 0 1 16 0 0:=Q rfl
lemma q56:M 3 1 2 0 0 3 0 1 16 1 0:=Q rfl
lemma q57:M 3 2 1 0 0 0 3 1 19 0 0:=R rfl
lemma q58:M 3 2 1 0 0 0 3 1 19 0 1:=R rfl
abbrev NE:=d b1 oK
abbrev NF:=X 3 0 0 b0 (V b0)
abbrev pAX:=o NF iI
abbrev pAY:=d pAX pAX
lemma u6:Aug 1 3 6 0 6 0 2:=matrix_leaf (by decide)
abbrev pAZ:=b nW nW
abbrev pA0:=b u6 pAZ
abbrev pA1:=a pA0 NE
abbrev pA2:=d pA1 pA1
lemma q59:M 3 1 2 0 0 3 0 1 22 0 0:=Q rfl
lemma q6A:M 3 1 2 0 0 3 0 1 22 1 0:=Q rfl
lemma q6B:M 3 2 1 0 0 0 3 1 25 0 0:=R rfl
lemma q6C:M 3 2 1 0 0 0 3 1 25 0 1:=R rfl
lemma q6D:M 3 1 2 0 0 3 0 1 28 0 0:=Q rfl
lemma q6E:M 3 1 2 0 0 3 0 1 28 1 0:=Q rfl
lemma q6F:M 3 2 1 0 0 0 3 1 31 0 0:=R rfl
lemma q6G:M 3 2 1 0 0 0 3 1 31 0 1:=R rfl
lemma q6H:M 2 2 1 0 0 0 2 1 34 0 0:=R rfl
lemma q6I:M 2 2 1 0 0 0 2 1 34 0 1:=R rfl
lemma q6J:M 3 1 2 0 0 3 0 1 36 0 0:=Q rfl
lemma q6K:M 3 1 2 0 0 3 0 1 36 1 0:=Q rfl
lemma q6L:M 2 1 2 0 0 2 0 1 39 0 0:=Q rfl
lemma q6M:M 2 1 2 0 0 2 0 1 39 1 0:=Q rfl
lemma q6N:M 2 1 2 0 0 2 0 1 41 0 0:=Q rfl
lemma q6O:M 2 1 2 0 0 2 0 1 41 1 0:=Q rfl
lemma q6P:M 3 2 1 0 0 0 3 1 43 0 0:=R rfl
lemma q6Q:M 3 2 1 0 0 0 3 1 43 0 1:=R rfl
abbrev pA3:=a L5 sY
abbrev pA4:=b tY Bb
lemma NG:Aug 1 6 12 0 36 0 3:=matrix_leaf (by decide)
lemma u7:Aug 1 6 12 0 36 6 0:=matrix_leaf (by decide)
abbrev NH:=b NG u7
abbrev pA5:=X 18 0 0 hZ (V hZ)
abbrev NI:=a pA5 pA5
abbrev gH:=c aK aK
abbrev pA6:=f dG gH
lemma q6R:M 2 4 1 0 2 0 2 1 0 0 6:=R rfl
lemma q6S:M 2 4 1 0 0 1 2 1 0 0 7:=R rfl
lemma q6T:M 2 4 1 0 2 0 2 1 0 0 8:=R rfl
lemma q6U:M 2 4 1 0 2 0 2 1 0 0 9:=R rfl
lemma q6V:M 2 4 1 0 2 0 2 1 0 0 10:=R rfl
lemma q6W:M 2 4 1 0 2 0 2 1 0 0 11:=R rfl
lemma q6X:M 1 2 2 0 0 0 0 1 0 0 12:=P rfl
lemma pA7:Aug 1 2 5 0 10 0 0:=matrix_leaf (by decide)
abbrev pA8:=d pA7 pA7
abbrev pA9:=a aD pA8
abbrev pBA:=Z 1 0 0 (U (V nJ)) (V nJ)
abbrev NJ:=o dF aD
abbrev Cv:=Z 3 0 0 (V pBA) (V (U NJ))
abbrev dS:=b Kg Kg
lemma pBB:Aug 1 8 8 0 32 0 4:=matrix_leaf (by decide)
abbrev pBC:=O 0 (o Cv (d dS dS)) (b (h AO (h BM aM)) (b pBB pBB))
abbrev u8:=o Kj bX
abbrev NK:=O 0 bN cZ
abbrev pBD:=h oH u8
abbrev pBE:=Z 0 0 0 (U (V (U cO))) (V (U cO))
abbrev u9:=h pBE pBE
abbrev pBF:=b pBD u9
abbrev pBG:=d (h (h KT u8) NK) (d u7 (h pBF pBF))
abbrev NL:=a dJ dJ
abbrev NM:=f bN bZ
abbrev Cw:=b NG NG
abbrev NN:=a (n NM n8) Cw
abbrev Cx:=E 1 BX fU
abbrev pBH:=e Cx Cx
lemma NO:Aug 1 2 6 0 0 0 2:=matrix_leaf (by decide)
abbrev NP:=f NO aM
abbrev Cy:=a NP NP
abbrev lJ:=f bN aY
abbrev NQ:=d fY fY
abbrev pBI:=W (d lI iI) NQ
abbrev pBJ:=d lJ pBI
abbrev pBK:=a pBJ pBJ
lemma q6Y:M 2 4 1 0 0 1 2 1 0 0 14:=R rfl
lemma q6Z:M 2 4 1 0 0 1 2 1 0 0 15:=R rfl
lemma q60:M 2 4 1 0 2 0 2 1 0 0 16:=R rfl
lemma q61:M 2 4 1 0 0 1 2 1 0 0 17:=R rfl
lemma q62:M 2 4 1 0 0 1 2 1 0 0 18:=R rfl
lemma q63:M 2 4 1 0 2 0 2 1 0 0 19:=R rfl
lemma q64:M 1 2 2 0 0 0 0 1 0 0 20:=P rfl
lemma q65:M 2 4 1 0 0 1 2 1 0 0 22:=R rfl
lemma q66:M 2 4 1 0 2 0 2 1 0 0 23:=R rfl
lemma q67:M 1 2 2 0 0 0 0 1 0 0 24:=P rfl
lemma q68:M 2 4 1 0 0 1 2 1 0 0 26:=R rfl
lemma q69:M 2 4 1 0 2 0 2 1 0 0 27:=R rfl
lemma q7A:M 2 4 1 0 0 1 2 1 0 0 28:=R rfl
lemma q7B:M 2 4 1 0 2 0 2 1 0 0 29:=R rfl
abbrev pBL:=a BD pA9
abbrev pBM:=d pBL pBL
abbrev Cz:=d Bl Bl
abbrev iJ:=h Cz Cz
abbrev vA:=a iJ iJ
abbrev NR:=d vA vA
lemma CA:Aug 1 6 16 0 48 8 0:=matrix_leaf (by decide)
lemma q7C:Aug 1 2 16 1 15 0 0:=matrix_leaf (by decide)
lemma CB:Aug 1 2 16 0 16 8 0:=matrix_leaf (by decide)
abbrev NS:=d q7C CB
abbrev pBN:=u NS (t NS NS)
abbrev pBO:=l CA pBN
abbrev pBP:=c (d pBO vA) NR
abbrev eF:=o bG aA
abbrev NT:=c eF eF
abbrev NU:=h NT NT
abbrev pBQ:=b u7 u7
abbrev pBR:=d fV fV
abbrev pBS:=G 2 (b NU NU) (F 2 (b pBQ pBQ) (D 2 pBR (B 2 tY pqJ)))
abbrev pBT:=B 2 pBS pBS
abbrev q7D:=K 16 (K 9 (I 3 (y (y (K 2 (J 0 q5Q (J 0 q5R (y q5S (N (V (U aA)))))) (J 1 (y (K 1 q5T (J 0 (K 1 q5U (J 0 (J 1 (y q5V (N (V dF))) (N (U nB))) (N (U bW)))) (N bY))) (N (V pAU))) (N (V (U (d AI pAV)))))) (p (J 0 (J 0 (y (J 0 q5W q5X) (p q5Y q5Z)) (N (U (V dI)))) (N (V (U BN)))) (N (V (U (d pAW (b q50 Ba))))))) (J 0 (p (J 0 (y (y (J 0 (p (J 0 q51 q52) (N (U (V (U Cu))))) (N (U b0))) (p (J 0 (p q53 q54) (N (U (V Cu)))) (N (V (U b0))))) (y (J 0 (p (J 0 q55 q56) (N (U (V (U Cu))))) (N (U b0))) (p (J 0 (p q57 q58) (N (U (V Cu)))) (N (V (U b0)))))) (N (U (V (a NE NE))))) (N (U (V (U (h pAY pAY)))))) (N (U (V (d pA2 pA2)))))) (K 2 (J 0 (J 1 (y (y (y (J 0 q59 q6A) (p q6B q6C)) (y (J 0 q6D q6E) (p q6F q6G))) (y (y (p q6H q6I) (J 0 q6J q6K)) (y (J 0 q6L q6M) (y (J 0 q6N q6O) (p q6P q6Q))))) (N (U (V (U (a pA3 pA4)))))) (N (U (V (U (a (n sY (O 0 aL (f aL bJ))) NH)))))) (N (U (V (U (Z 10 0 2 (c NI NI) (V (m NI (B 1 pA6 pA6)))))))))) (I 6 (I 2 (y (J 0 (J 0 (K 1 (p q6R (p q6S q6T)) (K 1 q6U (K 1 q6V (K 1 q6W (J 0 (J 1 (y q6X (N (V dF))) (N (U nB))) (N (U bW))))))) (N (U pA9))) (N (h pAU t9))) (N (V (U (d pBC pBC))))) (N (U (V (U (L 1 pBG pBG)))))) (N (U (V (U (q (d (b (k NL (e (e nH nH) (a nH dS))) NN) (b NN NN)) (d (b (k poH (e pBH (a Cx bJ))) (a Cy Cy)) (a pBK pBK))))))))) (I 8 (I 6 (y (y (J 0 (K 1 (K 1 (p q6Y (p q6Z q60)) (K 1 q61 (K 1 q62 (K 1 q63 (J 0 (J 1 (y q64 (N (V dF))) (N (U nB))) (N (U bW))))))) (p (K 1 q65 (K 1 q66 (J 0 (J 1 (y q67 (N (V dF))) (N (U nB))) (N (U bW))))) (p q68 (p q69 (p q7A q7B))))) (N (c pBM pBM))) (N (c vA vA))) (N (d NR NR))) (N (U (l pBP pBP)))) (N (U (V (D 4 pBT pBT)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma q7E:M 1 3 30 0 30 0 0 1 0 0 30:=P rfl
abbrev bD:=a c4 aB
abbrev CC:=d oA bD
abbrev pBU:=a CC CC
lemma q7F:Aug 1 7 15 0 15 0 6:=matrix_leaf (by decide)
abbrev cS:=f cR kS
abbrev oZ:=f cR cS
abbrev pBV:=f cR oZ
abbrev vB:=f cR pBV
abbrev CD:=f cR vB
abbrev pBW:=b q7F CD
lemma q7G:Aug 1 3 30 0 30 20 0:=matrix_leaf (by decide)
abbrev o0:=e b8 b8
abbrev vC:=n hG aV
abbrev pBX:=a vC aB
abbrev NV:=e (i bO o0) pBX
abbrev vD:=b oA oA
abbrev e7:=d oA vD
abbrev lK:=a e7 e7
abbrev pBY:=c lK lK
lemma pBZ:Aug 1 5 15 0 15 12 0:=matrix_leaf (by decide)
abbrev CE:=a d3 oD
abbrev NW:=b pBZ CE
abbrev vE:=d aG aG
abbrev o1:=W aE aE
abbrev pB0:=G 3 o1 h5
abbrev iK:=d aB aB
abbrev pB1:=k (a hY hY) (g vE (a pB0 iK))
abbrev o2:=d aI aI
abbrev pB2:=f b1 o2
abbrev o3:=f aA hX
abbrev CF:=n pB2 o3
lemma CG:Aug 1 3 11 0 15 6 0:=matrix_leaf (by decide)
abbrev pB3:=d CG eF
lemma eG:Aug 1 3 10 0 15 5 0:=matrix_leaf (by decide)
abbrev pB4:=h (f CG (f CG pB3)) (o eG ptY)
abbrev o4:=f aI o2
abbrev CH:=c bB bB
abbrev CI:=b o4 CH
abbrev pB5:=h CI CI
abbrev CJ:=b kR kR
abbrev o5:=h fM CJ
abbrev NX:=k cP o5
abbrev NY:=X 15 0 3 kV (V NX)
abbrev CK:=d d6 d6
abbrev pB6:=v (b pB4 pB4) (v pB5 (f (a NY CK) pB5))
lemma NZ:Aug 1 5 11 0 0 0 5:=matrix_leaf (by decide)
lemma q7H:Aug 1 5 11 0 0 11 0:=matrix_leaf (by decide)
abbrev lL:=b NZ q7H
abbrev N0:=b NZ lL
lemma pB7:Aug 1 8 11 0 11 0 7:=matrix_leaf (by decide)
abbrev N1:=f cG kK
abbrev CL:=f cG N1
abbrev vF:=f cG CL
abbrev pB8:=f cG vF
abbrev N2:=b pB7 pB8
lemma e8:Aug 1 3 7 0 3 6 0:=matrix_leaf (by decide)
abbrev N3:=b e8 c4
abbrev pB9:=c N3 N3
abbrev pCA:=h pB9 pB9
abbrev pCB:=e AW s6
abbrev pCC:=k tL pCB
lemma pCD:Aug 1 6 12 0 24 0 4:=matrix_leaf (by decide)
lemma CM:Aug 1 3 12 0 12 0 2:=matrix_leaf (by decide)
abbrev CN:=b CM CM
abbrev N4:=d CN CN
abbrev N5:=d N4 N4
lemma CO:Aug 1 2 5 0 4 3 0:=matrix_leaf (by decide)
abbrev gI:=E 1 CO eE
abbrev o6:=X 5 0 0 eC (V cL)
lemma iL:Aug 1 3 5 0 5 0 2:=matrix_leaf (by decide)
abbrev o7:=b iL iL
abbrev pCE:=d o7 o7
abbrev pCF:=h pCE pCE
abbrev pCG:=a (O 0 gI o6) pCF
abbrev gJ:=b u6 u6
abbrev vG:=d gJ gJ
abbrev N6:=f aZ vG
abbrev vH:=O 0 oK o2
lemma pCH:Aug 1 5 9 0 0 9 0:=matrix_leaf (by decide)
lemma N7:Aug 1 5 9 0 0 0 5:=matrix_leaf (by decide)
abbrev gK:=b N7 pCH
abbrev iM:=h o2 o2
abbrev vI:=o b1 iM
abbrev CP:=n (b N6 vH) (b (f gG (b pCH gK)) vI)
abbrev pCI:=i (v (h (d (s Br Br) (d N0 N0)) (b N2 N2)) (v (b pCA pCA) (d (b pCC (b pCD pCD)) N5))) (h (f (t pCG pCG) CP) (c CP CP))
lemma q7I:M 2 2 1 0 0 0 2 1 46 0 0:=R rfl
lemma q7J:M 2 2 1 0 0 0 2 1 46 0 1:=R rfl
lemma q7K:M 2 2 1 0 0 0 2 1 48 0 0:=R rfl
lemma q7L:M 2 2 1 0 0 0 2 1 48 0 1:=R rfl
lemma q7M:M 3 2 1 0 0 0 3 1 50 0 0:=R rfl
lemma q7N:M 3 2 1 0 0 0 3 1 50 0 1:=R rfl
lemma q7O:M 2 2 1 0 0 0 2 1 53 0 0:=R rfl
lemma q7P:M 2 2 1 0 0 0 2 1 53 0 1:=R rfl
lemma q7Q:M 2 2 1 0 0 0 2 1 55 0 0:=R rfl
lemma q7R:M 2 2 1 0 0 0 2 1 55 0 1:=R rfl
lemma q7S:M 2 2 1 0 0 0 2 1 57 0 0:=R rfl
lemma q7T:M 2 2 1 0 0 0 2 1 57 0 1:=R rfl
lemma q7U:M 2 2 1 0 0 0 2 1 59 0 0:=R rfl
lemma q7V:M 2 2 1 0 0 0 2 1 59 0 1:=R rfl
lemma q7W:M 2 2 1 0 0 0 2 1 61 0 0:=R rfl
lemma q7X:M 2 2 1 0 0 0 2 1 61 0 1:=R rfl
lemma q7Y:M 2 2 1 0 0 0 2 1 63 0 0:=R rfl
lemma q7Z:M 2 2 1 0 0 0 2 1 63 0 1:=R rfl
lemma q70:M 2 2 1 0 0 0 2 1 65 0 0:=R rfl
lemma q71:M 2 2 1 0 0 0 2 1 65 0 1:=R rfl
lemma iN:Aug 1 2 21 0 21 0 1:=matrix_leaf (by decide)
abbrev N8:=d iN iN
lemma q72:M 2 2 1 0 0 0 2 1 67 0 0:=R rfl
lemma q73:M 2 2 1 0 0 0 2 1 67 0 1:=R rfl
lemma q74:M 2 2 1 0 0 0 2 1 69 0 0:=R rfl
lemma q75:M 2 2 1 0 0 0 2 1 69 0 1:=R rfl
lemma q76:M 2 2 1 0 0 0 2 1 71 0 0:=R rfl
lemma q77:M 2 2 1 0 0 0 2 1 71 0 1:=R rfl
lemma q78:M 2 2 1 0 0 0 2 1 73 0 0:=R rfl
lemma q79:M 2 2 1 0 0 0 2 1 73 0 1:=R rfl
lemma q8A:M 2 2 1 0 0 0 2 1 75 0 0:=R rfl
lemma q8B:M 2 2 1 0 0 0 2 1 75 0 1:=R rfl
lemma q8C:M 2 2 1 0 0 0 2 1 77 0 0:=R rfl
lemma q8D:M 2 2 1 0 0 0 2 1 77 0 1:=R rfl
lemma q8E:M 3 2 1 0 0 0 3 1 79 0 0:=R rfl
lemma q8F:M 3 2 1 0 0 0 3 1 79 0 1:=R rfl
lemma q8G:M 3 2 1 0 0 0 3 1 82 0 0:=R rfl
lemma q8H:M 3 2 1 0 0 0 3 1 82 0 1:=R rfl
lemma q8I:M 1 2 4 0 2 2 0 1 85 0 0:=P rfl
lemma q8J:M 2 2 1 0 0 0 2 1 86 0 0:=R rfl
lemma q8K:M 2 2 1 0 0 0 2 1 86 0 1:=R rfl
lemma q8L:M 2 2 1 0 0 0 2 1 88 0 0:=R rfl
lemma q8M:M 2 2 1 0 0 0 2 1 88 0 1:=R rfl
lemma q8N:M 2 2 1 0 0 0 2 1 90 0 0:=R rfl
lemma q8O:M 2 2 1 0 0 0 2 1 90 0 1:=R rfl
abbrev pCJ:=a bY aF
abbrev N9:=a pCJ a8
lemma e9:Aug 1 2 25 0 25 0 1:=matrix_leaf (by decide)
abbrev Oa:=d e9 e9
abbrev CQ:=f dH (f dH (f dH pwF))
lemma vJ:Aug 1 2 8 0 6 5 0:=matrix_leaf (by decide)
abbrev vK:=h bY bY
abbrev gL:=O 0 bR vK
abbrev Ob:=e gL gL
abbrev o8:=h lJ lJ
abbrev Oc:=h o8 o8
abbrev pCK:=c CQ CQ
abbrev Od:=z d5 j8
abbrev pCL:=h (f Od gC) o8
abbrev eH:=d cR cR
abbrev CR:=a nQ aO
abbrev pCM:=j eH CR
lemma q8P:Aug 1 6 15 0 0 15 0:=matrix_leaf (by decide)
lemma q8Q:Aug 1 6 15 0 0 0 6:=matrix_leaf (by decide)
abbrev CS:=b q8P q8Q
lemma q8R:Aug 1 3 15 0 0 0 3:=matrix_leaf (by decide)
lemma q8S:Aug 1 3 15 0 0 15 0:=matrix_leaf (by decide)
abbrev bE:=b q8R q8S
abbrev pCN:=f cR CD
abbrev CT:=f cR pCN
abbrev pCO:=c bE CT
lemma q8T:Aug 1 8 15 0 0 15 0:=matrix_leaf (by decide)
lemma q8U:Aug 1 8 15 0 0 0 8:=matrix_leaf (by decide)
lemma q8V:Aug 1 11 15 0 0 0 11:=matrix_leaf (by decide)
lemma q8W:Aug 1 11 15 0 0 15 0:=matrix_leaf (by decide)
abbrev pCP:=h oZ (b q8V q8W)
abbrev o9:=a u4 bQ
abbrev pCQ:=c o9 o9
abbrev lM:=a aZ bM
abbrev pCR:=c lM lM
abbrev Oe:=c pCR pCR
abbrev pCS:=h (h (h (h kM t8) n8) (c pCQ pCQ)) Oe
abbrev pCT:=m (a (h (c pCM CS) pCO) (n (b q8T q8U) pCP)) (e pCS pCS)
lemma pCU:Aug 1 14 23 0 42 20 0:=matrix_leaf (by decide)
lemma pCV:Aug 1 7 14 0 0 0 7:=matrix_leaf (by decide)
lemma pCW:Aug 1 13 14 0 14 0 12:=matrix_leaf (by decide)
lemma pCX:Aug 1 2 7 0 14 0 0:=matrix_leaf (by decide)
abbrev dT:=a cN (d pCX pCX)
abbrev pCY:=d dR dT
abbrev cD:=f bI cN
abbrev c7:=f bI cD
abbrev Of:=b c7 c7
lemma Og:Aug 1 4 7 0 21 0 1:=matrix_leaf (by decide)
abbrev gM:=b Og Og
abbrev pCZ:=d gM gM
abbrev Oh:=a Of pCZ
lemma pC0:Aug 1 6 14 0 12 12 0:=matrix_leaf (by decide)
abbrev pA:=T 1 cH AP
abbrev pB:=a pA bQ
abbrev pC1:=s pB pB
abbrev pC2:=m pB pC1
lemma Oi:Aug 1 6 14 0 0 14 0:=matrix_leaf (by decide)
abbrev pC3:=f aG vE
abbrev pC4:=b Oi pC3
abbrev Oj:=d e8 N3
abbrev pC5:=d Oj Oj
abbrev Ok:=h pC5 pC5
lemma Ol:Aug 1 4 12 0 12 0 3:=matrix_leaf (by decide)
abbrev CU:=O 0 j7 fY
abbrev pC6:=O 0 d5 CU
abbrev Om:=e pC6 pC6
abbrev pC7:=B 2 Ol Om
lemma pC8:Aug 1 4 24 0 24 0 3:=matrix_leaf (by decide)
abbrev On:=b pC8 pC8
abbrev pC9:=a bV aK
abbrev vL:=a d9 a8
abbrev a6:=z a5 a5
lemma lN:Aug 1 2 10 0 10 5 0:=matrix_leaf (by decide)
abbrev iO:=d MR lN
abbrev eI:=Y 5 0 0 a6 (U iO)
abbrev lO:=a eB eB
abbrev pDA:=a eI lO
abbrev pDB:=E 1 (a pC9 vL) (e pDA (a (d dG d8) lO))
abbrev pDC:=B 1 pDB pDB
lemma Oo:Aug 1 6 11 0 33 0 3:=matrix_leaf (by decide)
abbrev CV:=b Oo Oo
abbrev Op:=L 1 d5 d5
abbrev CW:=l nF (H 2 d5 Op)
abbrev Oq:=d cV cV
abbrev Os:=c s9 s9
lemma CX:Aug 1 6 6 0 12 0 4:=matrix_leaf (by decide)
abbrev CY:=c dI bJ
abbrev pDD:=b CX CY
abbrev Ot:=a u9 u9
lemma q8X:Aug 1 6 24 0 72 12 0:=matrix_leaf (by decide)
abbrev q8Y:=K 14 (J 10 (K 2 (K 2 (p (y (p (y (y (p q7I q7J) (y (p q7K q7L) (p q7M q7N))) (y (y (p q7O q7P) (p q7Q q7R)) (y (p q7S q7T) (y (p q7U q7V) (y (p q7W q7X) (y (p q7Y q7Z) (p q70 q71))))))) (N (U (V N8)))) (y (p (y (p q72 q73) (y (p q74 q75) (y (p q76 q77) (y (p q78 q79) (p q8A q8B))))) (N (U (V aW)))) (y (p (y (p q8C q8D) (p q8E q8F)) (N (U (V a5)))) (y (p (p q8G q8H) (N (U (V cH)))) (y q8I (p (y (p q8J q8K) (y (p q8L q8M) (p q8N q8O))) (N (U (V aF))))))))) (N (U (V (a N9 Oa))))) (N (U (V (i CQ (a (h (u vJ Ob) o8) Oc)))))) (N (U (V (i pCK (h (F 1 pCL pCL) (h Oc Oc))))))) (N (U (V (x pCT pCT))))) (N (U (V (C 7 (B 7 (a (b pCU pCU) (h (c aG (b pCV pCV)) (b pCW pCW))) (A 4 (v (f pCY (c Oh Oh)) (c (l pC0 (l pC0 pC2)) pC4)) (w (a Ok Ok) (f (i pC7 pC7) (d On On))))) (j (D 2 pDC pDC) (d (a (g (b CV CV) (g (b hZ hZ) (W CW Oq))) (b Os Os)) (a (a (o n5 (o bJ (X 12 0 0 (V CX) pDD))) (b u7 Ot)) (b q8X (a Ot Ot)))))))))
abbrev lP:=f bI c7
abbrev pDE:=f bI lP
abbrev Ou:=O 0 bI pDE
abbrev pDF:=o bI Ou
lemma q8Z:Aug 1 7 13 0 0 0 7:=matrix_leaf (by decide)
lemma q80:Aug 1 7 13 0 0 13 0:=matrix_leaf (by decide)
lemma q81:Aug 1 7 25 0 0 0 7:=matrix_leaf (by decide)
lemma q82:Aug 1 7 25 0 0 25 0:=matrix_leaf (by decide)
abbrev lQ:=a bY aJ
abbrev pDG:=c lQ lQ
abbrev pDH:=k Az Mb
lemma q83:Aug 1 4 12 0 0 12 0:=matrix_leaf (by decide)
lemma q84:Aug 1 4 12 0 0 0 4:=matrix_leaf (by decide)
abbrev CZ:=b q83 q84
abbrev pDI:=g (c pDG pDG) (c pDH CZ)
abbrev C0:=h cL cL
abbrev pDJ:=c iO C0
abbrev pC:=o bH fN
abbrev pDK:=v (f n9 (h pDJ (h pC pC))) (v (h n8 n8) (c (k d1 Mb) CZ))
lemma pD:Aug 1 4 11 0 11 0 3:=matrix_leaf (by decide)
abbrev pE:=b pD kK
abbrev gN:=c dP dP
abbrev vM:=h gN gN
abbrev pDL:=a (d pE pE) (b vM (a gN gN))
lemma pDM:Aug 1 2 4 0 0 0 2:=matrix_leaf (by decide)
abbrev pF:=f pDM aX
abbrev pG:=a pF pF
abbrev pH:=d gC gC
abbrev iP:=d pG pG
abbrev pDN:=O 0 pG (f pH iP)
abbrev C1:=f d7 aU
abbrev gO:=n C1 fZ
abbrev pDO:=O 0 gO pDN
abbrev pDP:=o gO pDO
lemma Ov:Aug 1 3 5 0 6 3 0:=matrix_leaf (by decide)
abbrev Ow:=f Ov KU
abbrev pDQ:=b lI lI
abbrev Ox:=W pDQ pDQ
abbrev Oy:=a Ox Ox
abbrev C2:=d eB eB
abbrev pI:=h C2 C2
abbrev Oz:=n pI (h iP (b pC pC))
abbrev pDR:=d cB bK
abbrev pDS:=h (f (a (o fR Ow) Oy) Oz) (f pDR (f pDR Oz))
abbrev pDT:=B 2 (r (r (a (a pDF (b q8Z q80)) (b q81 q82)) (g pDI pDI)) (g pDK pDK)) (m (c (a pDL pDL) (a (n pDN (n (d gO gO) pDO)) (a pDP pDP))) (e pDS pDS))
lemma q85:M 1 3 12 0 12 0 0 1 0 0 60:=P rfl
lemma q86:M 1 3 6 0 6 0 0 1 0 0 72:=P rfl
lemma q87:M 1 3 3 0 3 0 0 1 0 0 78:=P rfl
abbrev c8:=b b0 b0
lemma q88:M 1 3 2 0 2 0 0 1 0 0 81:=P rfl
lemma pDU:Aug 1 2 3 0 4 1 0:=matrix_leaf (by decide)
abbrev pJ:=d pDU pDU
lemma q89:M 3 3 1 0 1 0 4 1 0 0 83:=R rfl
lemma q9A:M 3 3 1 0 1 0 4 1 0 0 84:=R rfl
lemma q9B:M 3 3 1 0 1 0 4 1 0 0 85:=R rfl
lemma q9C:M 3 3 1 0 1 0 4 1 0 0 86:=R rfl
lemma q9D:M 3 3 1 0 1 0 4 1 0 0 87:=R rfl
lemma q9E:M 3 3 1 0 0 1 4 1 0 0 88:=R rfl
lemma q9F:M 1 3 14 0 14 0 0 1 0 0 89:=P rfl
lemma pDV:Aug 1 3 14 0 14 0 2:=matrix_leaf (by decide)
abbrev pDW:=b pDV pDV
lemma q9G:M 1 3 7 0 7 0 0 1 0 0 103:=P rfl
lemma vN:Aug 1 3 7 0 7 0 2:=matrix_leaf (by decide)
abbrev pDX:=b vN vN
lemma q9H:M 1 3 3 0 3 0 0 1 0 0 110:=P rfl
lemma q9I:M 1 3 2 0 2 0 0 1 0 0 113:=P rfl
lemma q9J:M 3 3 1 0 1 0 4 1 0 0 115:=R rfl
lemma q9K:M 3 3 1 0 1 0 4 1 0 0 116:=R rfl
lemma q9L:M 3 3 1 0 1 0 4 1 0 0 117:=R rfl
lemma q9M:M 3 3 1 0 1 0 4 1 0 0 118:=R rfl
lemma q9N:M 3 3 1 0 1 0 4 1 0 0 119:=R rfl
lemma q9O:M 3 3 1 0 0 1 4 1 0 0 120:=R rfl
abbrev c9:=a bD bD
abbrev OA:=f c9 pBY
abbrev OB:=c e7 e7
abbrev OC:=f bD OB
lemma pDY:Aug 1 3 8 1 14 0 0:=matrix_leaf (by decide)
lemma vO:Aug 1 3 8 0 15 3 0:=matrix_leaf (by decide)
abbrev iQ:=o aE d6
abbrev pDZ:=O 0 pDY (f vO (c iQ iQ))
lemma vP:Aug 1 2 7 0 6 4 0:=matrix_leaf (by decide)
abbrev C3:=u vP Nh
abbrev pD0:=D 2 vN C3
lemma q9P:Aug 1 3 8 0 8 0 2:=matrix_leaf (by decide)
abbrev gP:=z a4 bP
abbrev C4:=E 1 vJ gP
abbrev OD:=e pD0 (t q9P C4)
abbrev pD1:=c (c OD e7) OB
lemma iR:Aug 1 3 6 0 3 5 0:=matrix_leaf (by decide)
abbrev OE:=b iR gE
abbrev pD2:=n OE (f d4 N4)
abbrev C5:=d vD vD
lemma q9Q:Aug 1 3 6 1 10 0 0:=matrix_leaf (by decide)
abbrev OF:=d uJ uJ
abbrev pD3:=e (f bD C5) (a (o q9Q (h (o b0 bA) OE)) (f a9 OF))
lemma pK:Aug 1 5 15 0 15 0 4:=matrix_leaf (by decide)
abbrev OG:=b pK pBV
lemma q9R:Aug 1 4 5 0 8 3 0:=matrix_leaf (by decide)
lemma C6:Aug 1 2 5 0 2 4 0:=matrix_leaf (by decide)
abbrev dU:=z j1 cH
abbrev C7:=d C6 dU
abbrev OH:=d C7 C7
lemma pD4:Aug 1 3 3 1 4 0 0:=matrix_leaf (by decide)
abbrev gQ:=d b0 aE
abbrev lR:=T 0 gQ gQ
abbrev OI:=o pD4 lR
abbrev eJ:=d kZ a9
abbrev pD5:=e pBU (e CC (a OI eJ))
abbrev OJ:=s pD5 pD5
lemma pD6:Aug 1 11 15 0 30 0 9:=matrix_leaf (by decide)
abbrev OK:=c cS pCN
abbrev C8:=b pD6 OK
lemma OL:Aug 1 7 15 0 0 0 7:=matrix_leaf (by decide)
lemma q9S:Aug 1 7 15 0 0 15 0:=matrix_leaf (by decide)
abbrev OM:=b OL (b OL q9S)
abbrev pD7:=j (a C8 C8) (c (f NV lK) (a OM OM))
lemma pD8:Aug 1 15 23 0 30 21 0:=matrix_leaf (by decide)
lemma q9T:Aug 1 10 15 0 0 15 0:=matrix_leaf (by decide)
lemma q9U:Aug 1 10 15 0 0 0 10:=matrix_leaf (by decide)
abbrev ON:=a hV cV
abbrev OO:=a bA d6
abbrev C9:=a OO tH
abbrev pD9:=f (a ON hR) (c C9 C9)
abbrev pEA:=s pD9 pD9
abbrev q9V:=I 13 (I 7 (I 5 (I 2 (p (p (y q85 (N CN)) (p (y q86 (N gJ)) (p (y q87 (N c8)) (p (y q88 (N (V pJ))) (p q89 (p q9A (p q9B (p q9C (p q9D q9E))))))))) (p (y q9F (N pDW)) (p (y q9G (N pDX)) (p (y q9H (N c8)) (p (y q9I (N (V pJ))) (p q9J (p q9K (p q9L (p q9M (p q9N q9O)))))))))) (N (U (i OA (i OC (e pDZ pDZ)))))) (N (U (i (a pD1 (c pD2 pD2)) (s pD3 pD3))))) (N (U (w (m (e (a OG OG) (e OG (a (h (B 1 q9R (E 1 CO gI)) OH) (h OH OH)))) OJ) (m OJ OJ))))) (N (U (F 7 (v pD7 pD7) (w (a (v C8 pD1) (b pD8 (h CT (c oZ (b q9T q9U))))) (i pEA pEA)))))
abbrev vQ:=e dQ dQ
abbrev fA:=o bG aB
lemma OP:Aug 1 3 5 0 10 0 1:=matrix_leaf (by decide)
abbrev pEB:=b OP OP
abbrev Da:=d OP pEB
abbrev vR:=o NF Da
abbrev pEC:=h (c (f (a vQ fA) (a vR (a nT nT))) (n vH (h pA0 vH))) (h (h vH vH) (h vI vI))
abbrev pED:=F 2 pEC pEC
lemma Db:Aug 1 4 15 0 15 0 3:=matrix_leaf (by decide)
lemma pL:Aug 1 6 15 0 15 0 5:=matrix_leaf (by decide)
abbrev gR:=b pL vB
lemma q9W:Aug 1 3 16 0 24 8 0:=matrix_leaf (by decide)
lemma pEE:Aug 1 3 8 0 16 0 1:=matrix_leaf (by decide)
abbrev OQ:=b pEE pEE
abbrev OR:=d aS aS
lemma pM:Aug 1 3 7 0 6 5 0:=matrix_leaf (by decide)
abbrev pEF:=o b9 uL
abbrev pEG:=a (f pM pEF) iM
lemma OS:Aug 1 3 12 0 18 6 0:=matrix_leaf (by decide)
abbrev vS:=d aC aC
abbrev pEH:=c vS vS
abbrev pEI:=j (e (c (f kT (b Db oZ)) gR) (c (t q9W (a C4 OQ)) (c OR OR))) (g (c pEG pEG) (h (c (k OS pqH) vS) pEH))
abbrev pEJ:=F 8 (F 4 pED pED) (F 4 pEI pEI)
abbrev OT:=d eF eF
abbrev pEK:=h (k eF (k CG (n tS iK))) (c OT OT)
abbrev vT:=b n7 n7
abbrev OU:=d vT vT
abbrev pN:=d t3 (b t3 t3)
abbrev pEL:=f n7 pN
abbrev pEM:=f n7 pEL
abbrev pEN:=b hK Bc
abbrev Dc:=d iQ iQ
abbrev pEO:=a (d hK pEN) (d Dc Dc)
abbrev pEP:=h (b pEK (c OU (f vT pEM))) (c pEO pEO)
abbrev pEQ:=f n9 BF
abbrev OV:=c kS BE
abbrev pER:=b oE OV
abbrev pES:=d cV pAZ
abbrev pET:=d u8 pES
abbrev pEU:=W pET pET
lemma vU:Aug 1 6 8 0 24 4 0:=matrix_leaf (by decide)
abbrev OW:=h o5 cA
abbrev pEV:=l vU OW
abbrev pEW:=d pEV iJ
abbrev Dd:=W c8 c8
abbrev vV:=a Dd Dd
abbrev pEX:=d vV vV
lemma pEY:Aug 1 6 31 0 24 27 0:=matrix_leaf (by decide)
abbrev pEZ:=d e1 BJ
abbrev lS:=z pEZ aJ
abbrev vW:=e eH lS
abbrev pE0:=s vW vW
abbrev pO:=a aU aU
abbrev De:=a pO pO
abbrev pE1:=a bE De
abbrev pE2:=b (l pEY (m vW pE0)) (b pEY (c pE1 pE1))
abbrev pE3:=A 9 (v pEP pEP) (r (g (f (b (f n9 pEQ) BP) (d pvD (b oE pER))) (k (a pEU pEU) (a pEW (d pEX pEX)))) (j pE2 pE2))
abbrev pE4:=C 15 pE3 pE3
lemma q9X:M 1 3 4 0 4 0 0 1 0 0 121:=P rfl
lemma OX:Aug 1 3 4 0 4 0 2:=matrix_leaf (by decide)
abbrev OY:=b OX OX
lemma q9Y:M 1 3 2 0 2 0 0 1 0 0 125:=P rfl
lemma q9Z:M 3 3 1 0 1 0 4 1 0 0 127:=R rfl
lemma q90:M 3 3 1 0 1 0 4 1 0 0 128:=R rfl
lemma q91:M 3 3 1 0 1 0 4 1 0 0 129:=R rfl
lemma q92:M 3 3 1 0 1 0 4 1 0 0 130:=R rfl
lemma q93:M 3 3 1 0 1 0 4 1 0 0 131:=R rfl
lemma q94:M 3 3 1 0 1 0 4 1 0 0 132:=R rfl
lemma q95:M 3 3 1 0 0 1 4 1 0 0 133:=R rfl
lemma q96:M 1 3 6 0 6 0 0 1 0 0 134:=P rfl
lemma q97:M 1 3 3 0 3 0 0 1 0 0 140:=P rfl
lemma q98:M 3 3 1 0 1 0 4 1 0 0 143:=R rfl
lemma q99:M 3 3 1 0 1 0 4 1 0 0 144:=R rfl
lemma raA:M 3 3 1 0 1 0 4 1 0 0 145:=R rfl
lemma raB:M 3 3 1 0 1 0 4 1 0 0 146:=R rfl
lemma raC:M 3 3 1 0 1 0 4 1 0 0 147:=R rfl
lemma raD:M 3 3 1 0 1 0 4 1 0 0 148:=R rfl
lemma raE:M 3 3 1 0 0 1 4 1 0 0 149:=R rfl
lemma raF:M 1 3 5 0 5 0 0 1 0 0 150:=P rfl
lemma raG:M 1 3 3 0 3 0 0 1 0 0 155:=P rfl
lemma raH:M 3 3 1 0 1 0 4 1 0 0 158:=R rfl
lemma raI:M 3 3 1 0 1 0 4 1 0 0 159:=R rfl
lemma raJ:M 3 3 1 0 1 0 4 1 0 0 160:=R rfl
lemma raK:M 3 3 1 0 1 0 4 1 0 0 161:=R rfl
lemma raL:M 3 3 1 0 1 0 4 1 0 0 162:=R rfl
lemma raM:M 3 3 1 0 1 0 4 1 0 0 163:=R rfl
lemma raN:M 3 3 1 0 0 1 4 1 0 0 164:=R rfl
lemma raO:M 1 3 6 0 6 0 0 1 0 0 165:=P rfl
lemma raP:M 1 3 3 0 3 0 0 1 0 0 171:=P rfl
lemma raQ:M 1 3 2 0 2 0 0 1 0 0 174:=P rfl
lemma raR:M 3 3 1 0 1 0 4 1 0 0 176:=R rfl
lemma raS:M 3 3 1 0 1 0 4 1 0 0 177:=R rfl
lemma raT:M 3 3 1 0 1 0 4 1 0 0 178:=R rfl
lemma raU:M 3 3 1 0 1 0 4 1 0 0 179:=R rfl
lemma raV:M 3 3 1 0 1 0 4 1 0 0 180:=R rfl
lemma raW:M 3 3 1 0 0 1 4 1 0 0 181:=R rfl
lemma raX:M 1 3 4 0 4 0 0 1 0 0 182:=P rfl
lemma raY:M 1 3 2 0 2 0 0 1 0 0 186:=P rfl
lemma raZ:M 3 3 1 0 1 0 4 1 0 0 188:=R rfl
lemma ra0:M 3 3 1 0 1 0 4 1 0 0 189:=R rfl
lemma ra1:M 3 3 1 0 1 0 4 1 0 0 190:=R rfl
lemma ra2:M 3 3 1 0 1 0 4 1 0 0 191:=R rfl
lemma ra3:M 3 3 1 0 1 0 4 1 0 0 192:=R rfl
lemma ra4:M 3 3 1 0 1 0 4 1 0 0 193:=R rfl
lemma ra5:M 3 3 1 0 0 1 4 1 0 0 194:=R rfl
lemma ra6:M 1 3 6 0 6 0 0 1 0 0 195:=P rfl
lemma ra7:M 1 3 3 0 3 0 0 1 0 0 201:=P rfl
lemma ra8:M 3 3 1 0 1 0 4 1 0 0 204:=R rfl
lemma ra9:M 3 3 1 0 1 0 4 1 0 0 205:=R rfl
lemma rbA:M 3 3 1 0 1 0 4 1 0 0 206:=R rfl
lemma rbB:M 3 3 1 0 1 0 4 1 0 0 207:=R rfl
lemma rbC:M 3 3 1 0 1 0 4 1 0 0 208:=R rfl
lemma rbD:M 3 3 1 0 1 0 4 1 0 0 209:=R rfl
lemma rbE:M 3 3 1 0 0 1 4 1 0 0 210:=R rfl
lemma rbF:M 1 3 5 0 5 0 0 1 0 0 211:=P rfl
lemma rbG:M 1 3 3 0 3 0 0 1 0 0 216:=P rfl
lemma rbH:M 3 3 1 0 1 0 4 1 0 0 219:=R rfl
lemma rbI:M 3 3 1 0 1 0 4 1 0 0 220:=R rfl
lemma rbJ:M 3 3 1 0 1 0 4 1 0 0 221:=R rfl
lemma rbK:M 3 3 1 0 1 0 4 1 0 0 222:=R rfl
lemma rbL:M 3 3 1 0 1 0 4 1 0 0 223:=R rfl
lemma rbM:M 3 3 1 0 1 0 4 1 0 0 224:=R rfl
lemma rbN:M 3 3 1 0 0 1 4 1 0 0 225:=R rfl
lemma rbO:M 1 3 6 0 6 0 0 1 0 0 226:=P rfl
lemma rbP:M 1 3 3 0 3 0 0 1 0 0 232:=P rfl
lemma rbQ:M 1 3 2 0 2 0 0 1 0 0 235:=P rfl
lemma rbR:M 3 3 1 0 1 0 4 1 0 0 237:=R rfl
lemma rbS:M 3 3 1 0 1 0 4 1 0 0 238:=R rfl
lemma rbT:M 3 3 1 0 1 0 4 1 0 0 239:=R rfl
lemma rbU:M 3 3 1 0 1 0 4 1 0 0 240:=R rfl
lemma rbV:M 3 3 1 0 1 0 4 1 0 0 241:=R rfl
lemma rbW:M 3 3 1 0 0 1 4 1 0 0 242:=R rfl
abbrev vX:=a (f fO bQ) aB
abbrev OZ:=a vX bD
abbrev vY:=a (f e1 aJ) aB
abbrev pE5:=e bD vY
abbrev O0:=f b5 cH
abbrev vZ:=a O0 aV
abbrev iS:=e o0 vZ
lemma pE6:Aug 1 4 16 0 16 12 0:=matrix_leaf (by decide)
lemma O1:Aug 1 4 16 0 16 0 3:=matrix_leaf (by decide)
abbrev O2:=b O1 O1
abbrev O3:=b pE6 O2
abbrev pE7:=f iS O3
abbrev pE8:=g (a gR gR) (g gR pE7)
lemma pE9:Aug 1 3 30 0 45 15 0:=matrix_leaf (by decide)
lemma O4:Aug 1 4 30 0 30 0 3:=matrix_leaf (by decide)
lemma pFA:Aug 1 2 15 0 20 5 0:=matrix_leaf (by decide)
abbrev v0:=a (d pFA pFA) cB
abbrev pFB:=b O4 (c v0 v0)
lemma O5:Aug 1 3 31 0 45 16 0:=matrix_leaf (by decide)
abbrev gS:=a aA aA
abbrev dV:=n aD gS
abbrev pFC:=n Mv iM
abbrev Df:=a iM iM
abbrev pFD:=j (a (f pE9 pFB) (f O5 (f O5 (d O5 (a fA dV))))) (a (a pFC Df) (a Df Df))
abbrev rbX:=J 6 (I 6 (I 3 (p (p (p (p (y q9X (N OY)) (p (y q9Y (N (V pJ))) (p q9Z (p q90 (p q91 (p q92 (p q93 (p q94 q95)))))))) (p (y q96 (N gJ)) (p (y q97 (N c8)) (p q98 (p q99 (p raA (p raB (p raC (p raD raE))))))))) (p (p (y raF (N o7)) (p (y raG (N c8)) (p raH (p raI (p raJ (p raK (p raL (p raM raN)))))))) (p (y raO (N gJ)) (p (y raP (N c8)) (p (y raQ (N (V pJ))) (p raR (p raS (p raT (p raU (p raV raW)))))))))) (p (p (p (y raX (N OY)) (p (y raY (N (V pJ))) (p raZ (p ra0 (p ra1 (p ra2 (p ra3 (p ra4 ra5)))))))) (p (y ra6 (N gJ)) (p (y ra7 (N c8)) (p ra8 (p ra9 (p rbA (p rbB (p rbC (p rbD rbE))))))))) (p (p (y rbF (N o7)) (p (y rbG (N c8)) (p rbH (p rbI (p rbJ (p rbK (p rbL (p rbM rbN)))))))) (p (y rbO (N gJ)) (p (y rbP (N c8)) (p (y rbQ (N (V pJ))) (p rbR (p rbS (p rbT (p rbU (p rbV rbW))))))))))) (N (e (e OZ pE5) (e c9 pE5)))) (N (U (g pE8 pE8)))) (N (U (g pFD pFD)))
lemma rbY:Aug 1 2 60 0 60 0 1:=matrix_leaf (by decide)
lemma rbZ:Aug 1 2 60 0 60 30 0:=matrix_leaf (by decide)
abbrev O6:=z aL u1
lemma O7:Aug 1 2 16 0 16 0 1:=matrix_leaf (by decide)
abbrev pFE:=d O7 CB
abbrev pFF:=a AO AO
lemma O8:Aug 1 2 30 0 30 0 1:=matrix_leaf (by decide)
abbrev O9:=d O8 O8
lemma pFG:Aug 1 2 61 0 61 0 1:=matrix_leaf (by decide)
abbrev pFH:=a (e O9 vW) (d pFG pFG)
abbrev Pa:=f bN fS
lemma rb0:Aug 1 6 10 0 0 10 0:=matrix_leaf (by decide)
lemma Pb:Aug 1 6 10 0 0 0 6:=matrix_leaf (by decide)
abbrev Pc:=b rb0 Pb
abbrev pFI:=n Pa Pc
abbrev Dg:=n aL uY
lemma Pd:Aug 1 6 30 0 0 30 0:=matrix_leaf (by decide)
lemma pFJ:Aug 1 6 30 0 0 0 6:=matrix_leaf (by decide)
abbrev pFK:=b Pd pFJ
abbrev pP:=a kA aJ
abbrev pFL:=s pP pP
lemma rb1:Aug 1 2 60 0 32 44 0:=matrix_leaf (by decide)
abbrev v1:=o bG aG
abbrev pFM:=a v1 bE
abbrev iT:=z cH bP
abbrev Pe:=a iT lA
abbrev dA:=a lA lA
abbrev pFN:=a Pe dA
lemma rb2:Aug 1 2 62 0 62 0 1:=matrix_leaf (by decide)
lemma rb3:Aug 1 2 62 0 62 31 0:=matrix_leaf (by decide)
abbrev pFO:=d rb2 rb3
lemma eK:Aug 1 4 4 1 9 0 0:=matrix_leaf (by decide)
abbrev Pf:=B 1 eK eK
lemma rb4:Aug 1 2 18 0 0 0 2:=matrix_leaf (by decide)
abbrev Pg:=f rb4 a3
abbrev v2:=d Pg Pg
abbrev pFP:=a (a (L 2 fQ Pf) iP) v2
abbrev Ph:=L 2 Pf Pf
abbrev v3:=a pG pG
abbrev pFQ:=d v3 v3
abbrev pFR:=a v3 v3
abbrev v4:=a bK bK
abbrev Pj:=e v4 vW
lemma Pk:Aug 1 4 15 0 30 0 2:=matrix_leaf (by decide)
abbrev Pl:=b Pk Pk
abbrev bU:=c u4 u4
abbrev pFS:=a (f bR fY) bU
abbrev pQ:=b Nz Nz
lemma pFT:Aug 1 2 14 0 0 0 2:=matrix_leaf (by decide)
abbrev Dh:=f pFT aG
abbrev pFU:=a Dh Dh
abbrev Pm:=s a4 a4
abbrev Pn:=d Pm nV
abbrev iU:=d pF pF
abbrev Po:=a Pn iU
abbrev pFV:=a (a Po iP) pFQ
lemma rb5:Aug 1 2 30 0 0 0 2:=matrix_leaf (by decide)
abbrev v5:=f rb5 bF
abbrev Pp:=d v5 v5
abbrev pFW:=o k0 (d aM BU)
abbrev lT:=b k0 k0
abbrev pFX:=b lT lT
abbrev pFY:=a pFW (W pFX pFX)
abbrev fB:=a aV aA
abbrev gT:=a fM aU
abbrev pFZ:=a gT aB
abbrev pF0:=g (a nG n3) (c pFZ lB)
abbrev v6:=d b8 OY
abbrev pF1:=L 1 v6 v6
abbrev pF2:=o pDM bX
abbrev pF3:=h pF2 pF2
abbrev pF4:=a pF3 pF3
abbrev pF5:=E 10 (a (a pFY pFY) JT) (A 7 (d (c (a (a oS aB) v1) (a fB fB)) (b LY LY)) (D 4 pF0 (a (A 4 (O 0 pES (d u8 u8)) (F 2 pF1 pF1)) (b pF4 pF4))))
lemma rb6:Aug 1 3 30 0 0 0 3:=matrix_leaf (by decide)
lemma rb7:Aug 1 3 30 0 0 30 0:=matrix_leaf (by decide)
abbrev pR:=b rb6 rb7
lemma rb8:Aug 1 3 16 0 0 0 3:=matrix_leaf (by decide)
lemma rb9:Aug 1 3 16 0 0 16 0:=matrix_leaf (by decide)
abbrev eL:=b rb8 rb9
lemma rcA:Aug 1 3 33 0 0 0 3:=matrix_leaf (by decide)
lemma rcB:Aug 1 3 33 0 0 33 0:=matrix_leaf (by decide)
abbrev pF6:=b rcA rcB
abbrev Pq:=a (a kD eL) pF6
lemma Di:Aug 1 6 6 0 6 0 5:=matrix_leaf (by decide)
abbrev Dj:=h dL gE
abbrev pF7:=l Di (X 3 0 3 Di (V Dj))
abbrev pF8:=a pI pI
abbrev Pr:=a (a pF7 pI) pF8
abbrev Dk:=f bF (d bF bF)
abbrev pF9:=b pFJ Dk
abbrev v7:=a j3 a0
abbrev Dl:=W oN oN
lemma pGA:Aug 1 2 30 0 30 15 0:=matrix_leaf (by decide)
abbrev pGB:=d O8 pGA
abbrev lU:=z bK bK
abbrev pGC:=Y 15 0 0 lU (U pGB)
abbrev Ps:=f pGB pGC
lemma pGD:Aug 1 6 31 0 72 19 0:=matrix_leaf (by decide)
abbrev pGE:=a (a a1 aB) aS
abbrev pGF:=g (d Ps (b Ps Ps)) (d (l pGD pF0) (b pGD (c pGE pGE)))
abbrev Dm:=a bK eH
lemma Pt:Aug 1 6 30 0 30 0 5:=matrix_leaf (by decide)
lemma rcC:Aug 1 6 30 0 30 25 0:=matrix_leaf (by decide)
abbrev pGG:=b Pt rcC
abbrev pGH:=h e2 bZ
abbrev Pu:=g B2 pGH
abbrev pGI:=a vC aO
abbrev v8:=c bK pvB
abbrev pGJ:=a v8 CS
abbrev Pv:=a j5 aJ
lemma Pw:Aug 1 4 7 0 0 7 0:=matrix_leaf (by decide)
lemma rcD:Aug 1 4 7 0 0 0 4:=matrix_leaf (by decide)
abbrev gU:=b Pw rcD
abbrev v9:=a gL bU
abbrev pS:=T 1 bQ gP
abbrev pGK:=a pS eH
lemma pGL:Aug 1 23 30 0 115 25 0:=matrix_leaf (by decide)
lemma rcE:Aug 1 7 7 0 7 0 6:=matrix_leaf (by decide)
lemma lV:Aug 1 3 7 0 9 4 0:=matrix_leaf (by decide)
abbrev pGM:=o b1 o4
lemma pGN:Aug 1 4 8 0 12 5 0:=matrix_leaf (by decide)
abbrev lW:=f NO aI
abbrev iV:=d lW lW
lemma Px:Aug 1 4 8 0 20 3 0:=matrix_leaf (by decide)
abbrev pGO:=c iP iP
abbrev pGP:=o Px pGO
abbrev pGQ:=n Oz (c (a (b rcE (f lV pGM)) (f pGN pI)) (n (h iV iV) pGP))
abbrev iW:=O 0 cP cA
abbrev pT:=b f3 fT
abbrev pGR:=b f3 pT
abbrev pGS:=b NM NM
abbrev pGT:=W pGS pGS
lemma Py:Aug 1 3 15 0 6 13 0:=matrix_leaf (by decide)
abbrev wA:=b Py lM
abbrev pGU:=d wA wA
abbrev pGV:=l CX (X 9 0 3 CX (V t6))
abbrev Pz:=d vG vG
abbrev pGW:=W Oq Oq
abbrev pGX:=k (a (a (b iW CK) (b f3 pGR)) (a pGT pGT)) (g (d pGU pGU) (a (W pGV Pz) (W pGW pGW)))
lemma pGY:Aug 1 3 12 0 3 11 0:=matrix_leaf (by decide)
abbrev wB:=b b9 b9
abbrev PA:=d wB wB
abbrev pGZ:=h PA PA
abbrev pG0:=O 0 NP (W uB u9)
lemma rcF:Aug 1 6 8 0 0 8 0:=matrix_leaf (by decide)
lemma rcG:Aug 1 6 8 0 0 0 6:=matrix_leaf (by decide)
abbrev Dn:=b rcF rcG
abbrev wC:=W dK dK
lemma pG1:Aug 1 2 4 0 6 1 0:=matrix_leaf (by decide)
abbrev cE:=W j8 (d pG1 pG1)
abbrev pG2:=o cE iU
abbrev pG3:=h (W wC wC) pG2
abbrev pG4:=e CP (b (a (h (f cU gE) bZ) Dn) (a pG3 pG3))
abbrev pG5:=F 11 (b (F 5 (C 5 (c Dm (c Dm pGG)) (c (i Pu (s pGI pGI)) pGJ)) (m (c (j Dm (e (s Pv Pv) (e gU v9))) pGJ) (m pGG (m Dm (s pGK pGK))))) (h (b pGL (b pGL (h (c (c kI kI) CQ) pCK))) (h pGQ pGQ))) (F 5 (j pGX (g (h (d (a NK NK) (b Cy Cy)) (f (f pGY (n e3 pGZ)) (a CI CI))) (h (h pEW (d iJ iJ)) (h pG0 pG0)))) (m pGX (s pG4 pG4)))
abbrev pG6:=c hM hM
abbrev PB:=h BL aY
abbrev pG7:=e pG6 (a PB gN)
abbrev iX:=a aE aO
abbrev pU:=a iX aC
abbrev pG8:=a pU cM
abbrev pG9:=i hM kB
abbrev pHA:=f cR (c cS cS)
abbrev pHB:=c cS pHA
abbrev pV:=f cR OV
lemma rcH:Aug 1 15 23 0 0 0 15:=matrix_leaf (by decide)
lemma rcI:Aug 1 15 23 0 0 23 0:=matrix_leaf (by decide)
abbrev eM:=a aF bC
abbrev Do:=d eM eM
abbrev Dp:=H 3 CJ h5
abbrev wD:=h aL lE
abbrev wE:=a wD Dn
lemma iY:Aug 1 2 15 0 12 9 0:=matrix_leaf (by decide)
lemma rcJ:Aug 1 5 10 0 0 0 5:=matrix_leaf (by decide)
lemma rcK:Aug 1 5 10 0 0 10 0:=matrix_leaf (by decide)
abbrev PC:=b rcJ rcK
lemma PD:Aug 1 5 7 0 0 0 5:=matrix_leaf (by decide)
lemma rcL:Aug 1 5 7 0 0 7 0:=matrix_leaf (by decide)
abbrev wF:=b PD rcL
abbrev PE:=n b4 wF
abbrev pHC:=f iY (h (f lN PC) (h PE PE))
abbrev Dq:=d u6 aZ
abbrev PF:=o pD4 Dq
lemma pHD:Aug 1 2 8 0 2 7 0:=matrix_leaf (by decide)
abbrev pHE:=a fZ bZ
abbrev pHF:=d pHE pHE
abbrev pHG:=h (o (t e8 PF) (f (f pHD cJ) (b oD oD))) (c pHF pHF)
abbrev PG:=a a4 bP
abbrev pHH:=T 1 bQ PG
abbrev PH:=a pHH bK
abbrev wG:=a cI aO
abbrev pHI:=c wG wG
lemma rcM:Aug 1 4 14 0 0 14 0:=matrix_leaf (by decide)
lemma rcN:Aug 1 4 14 0 0 0 4:=matrix_leaf (by decide)
abbrev Dr:=b rcM rcN
abbrev PI:=f iD Dr
lemma rcO:Aug 1 12 16 0 48 0 9:=matrix_leaf (by decide)
lemma rcP:Aug 1 12 16 0 48 12 0:=matrix_leaf (by decide)
abbrev PJ:=c c4 c4
abbrev pHJ:=h PJ PJ
abbrev pHK:=b pHJ pHJ
abbrev PK:=b Bb Bb
abbrev Ds:=Z 2 0 0 (U (V (U bW))) cH
abbrev pHL:=O 1 Ds (W d5 NJ)
abbrev pHM:=d pHL dS
abbrev pHN:=B 10 (c (j (e pG7 pG7) (j pG8 (c (e pG9 A2) pG8))) (a (h pHB (c oZ (f cR (f cR pV)))) (b rcH rcI))) (F 5 (F 2 (h (c (q Do (a Dp (d aO aO))) (b wE wE)) (b pHC pHC)) (F 1 pHG pHG)) (m (b (c (m PH (s PH PH)) (a v8 pHI)) (a (c PI (h Ou Ou)) (b rcO rcP))) (i (b Oe Oe) (F 2 pHK (m (d PK PK) (e pHM pHM))))))
abbrev eN:=b k5 k5
abbrev wH:=a eN gO
abbrev PL:=c wH (c Do Do)
lemma Dt:Aug 1 5 7 0 15 4 0:=matrix_leaf (by decide)
abbrev PM:=Z 0 0 1 (V (U (d b7 uO))) (U (b (f fO cX) (b Dt (b Dt Dt))))
lemma pHO:Aug 1 3 12 0 15 7 0:=matrix_leaf (by decide)
abbrev pHP:=b pHO pHO
abbrev pHQ:=d pHP pHP
lemma pHR:Aug 1 2 6 0 8 2 0:=matrix_leaf (by decide)
abbrev pHS:=z (d pHR pHR) cP
abbrev pHT:=d pHS pHS
abbrev pHU:=c pHT pHT
abbrev pHV:=h pHU pHU
abbrev pHW:=b pHV pHV
abbrev PN:=d lV cI
abbrev pW:=a PN vV
abbrev pHX:=c (g BP (a (h (k b1 Ln) pxL) iJ)) (a (d pW pW) (a Dc Dc))
abbrev pHY:=l pHX pHX
abbrev pHZ:=E 12 (a (l (b PL PL) (l PL (F 2 PM (s PM PM)))) (b (h (c pHQ pHQ) (c Bt Bt)) (b pHW pHW))) (D 6 pHY pHY)
abbrev pH0:=F 30 (B 15 pHN pHN) (F 15 pHZ pHZ)
lemma rcQ:M 1 14 2 0 0 0 0 1 0 12 0:=P rfl
lemma PO:Aug 1 2 14 0 0 14 0:=matrix_leaf (by decide)
lemma PP:Aug 1 3 14 0 21 7 0:=matrix_leaf (by decide)
abbrev Du:=o bI kF
abbrev pH1:=h Du Du
lemma pH2:Aug 1 4 14 0 14 0 3:=matrix_leaf (by decide)
lemma pH3:Aug 1 7 14 0 42 0 4:=matrix_leaf (by decide)
abbrev pH4:=c (c aG (b pH2 pH2)) (b pH3 pH3)
abbrev pH5:=b pH4 pH4
lemma PQ:Aug 1 7 14 0 35 9 0:=matrix_leaf (by decide)
lemma pH6:Aug 1 3 14 0 15 9 0:=matrix_leaf (by decide)
abbrev PR:=a oS cI
lemma pH7:Aug 1 2 14 0 10 9 0:=matrix_leaf (by decide)
abbrev pH8:=u pH7 (e j5 j5)
abbrev pH9:=b PQ PQ
abbrev pIA:=b pH9 pH9
lemma Dv:Aug 1 7 7 0 21 0 4:=matrix_leaf (by decide)
abbrev pIB:=b Dv (b Dv Dv)
abbrev pIC:=b pIB pIB
abbrev pID:=W pIC pIC
lemma pIE:Aug 1 5 6 0 25 1 0:=matrix_leaf (by decide)
abbrev Dw:=c cD cD
abbrev pIF:=a (O 0 j2 (b pIE pIE)) Dw
abbrev Dx:=o a4 fZ
lemma pIG:Aug 1 7 8 0 48 0 1:=matrix_leaf (by decide)
abbrev PS:=h tI tI
abbrev pIH:=n cN PS
abbrev gV:=d a0 a0
abbrev wI:=H 3 aX h5
abbrev pII:=g gV wI
abbrev wJ:=d aU aU
abbrev lX:=W wJ Dl
abbrev wK:=a lX lX
abbrev pIJ:=d pII wK
lemma pIK:Aug 1 3 14 0 18 8 0:=matrix_leaf (by decide)
abbrev pIL:=g aI v7
lemma PT:Aug 1 3 14 0 27 5 0:=matrix_leaf (by decide)
abbrev pIM:=b PT PT
lemma pIN:Aug 1 6 14 0 54 5 0:=matrix_leaf (by decide)
abbrev Dy:=b pIN pIN
lemma rcR:Aug 1 8 14 0 48 8 0:=matrix_leaf (by decide)
abbrev pIO:=f eZ t7
abbrev pIP:=a pHL pIO
lemma PU:Aug 1 7 7 0 28 0 3:=matrix_leaf (by decide)
abbrev PV:=b PU PU
abbrev pIQ:=b PV PV
abbrev pIR:=W pIQ pIQ
lemma pIS:Aug 1 7 14 0 56 0 3:=matrix_leaf (by decide)
abbrev pIT:=b pIS pIS
abbrev pIU:=b pIT pIT
abbrev pIV:=d pIU pIU
lemma rcS:Aug 1 6 22 0 66 0 3:=matrix_leaf (by decide)
lemma PW:Aug 1 6 22 0 66 11 0:=matrix_leaf (by decide)
lemma PX:Aug 1 4 24 0 72 0 1:=matrix_leaf (by decide)
lemma pIW:Aug 1 4 24 0 72 6 0:=matrix_leaf (by decide)
lemma rcT:Aug 1 2 23 0 8 19 0:=matrix_leaf (by decide)
lemma pIX:Aug 1 3 12 0 12 8 0:=matrix_leaf (by decide)
abbrev Dz:=f rcT (a L4 (b pIX CM))
abbrev pIY:=a (e (a (O 0 d7 bU) eN) (a K0 eN)) Dz
abbrev pIZ:=m (e (b rcS PW) (f (a dG a8) (b PX pIW))) (s pIY pIY)
abbrev pI0:=l pIZ pIZ
abbrev pI1:=B 6 pI0 pI0
lemma DA:Aug 1 7 11 0 42 5 0:=matrix_leaf (by decide)
abbrev pI2:=d cD cD
lemma PY:Aug 1 5 7 0 25 2 0:=matrix_leaf (by decide)
abbrev DB:=b PY PY
abbrev pI3:=b PU (h iT DB)
abbrev PZ:=n pI2 pI3
abbrev pI4:=d DA (b PZ PZ)
lemma rcU:Aug 1 7 14 0 28 10 0:=matrix_leaf (by decide)
abbrev DC:=O 0 bI dM
lemma DD:Aug 1 7 7 0 14 0 5:=matrix_leaf (by decide)
abbrev P0:=O 0 bI Dw
abbrev pI5:=X 14 0 0 DD (V P0)
abbrev DE:=b DD (b DD DD)
abbrev pI6:=b DE DE
abbrev pI7:=F 7 (W pI4 pI4) (d (b (B 7 rcU (A 7 DC KM)) (h pI5 pI5)) (h pI6 pI6))
lemma pI8:Aug 1 7 11 0 7 10 0:=matrix_leaf (by decide)
lemma rcV:Aug 1 7 8 0 0 0 7:=matrix_leaf (by decide)
lemma rcW:Aug 1 7 8 0 0 8 0:=matrix_leaf (by decide)
abbrev pI9:=b rcV rcW
abbrev pJA:=b pI8 (n cD pI9)
abbrev pJB:=b pI8 (b pJA pJA)
abbrev pJC:=h pJB pJB
lemma DF:Aug 1 14 14 0 56 0 10:=matrix_leaf (by decide)
lemma P1:Aug 1 2 14 1 13 0 0:=matrix_leaf (by decide)
abbrev P2:=c nQ a1
lemma pJD:Aug 1 7 14 0 49 7 0:=matrix_leaf (by decide)
abbrev aH:=z bQ bQ
abbrev pJE:=Y 7 0 0 aH (U dR)
abbrev pJF:=c aH pJE
abbrev pJG:=b DF (c aH (c aH (c aH (c aH pJF))))
abbrev pJH:=a DE DE
lemma pJI:Aug 1 7 22 0 88 0 3:=matrix_leaf (by decide)
lemma pJJ:Aug 1 4 22 0 66 0 1:=matrix_leaf (by decide)
lemma pJK:Aug 1 4 7 0 20 2 0:=matrix_leaf (by decide)
abbrev pJL:=c (T 1 aL (d e1 eZ)) (a cX (b pJK pJK))
abbrev pJM:=s pJL pJL
abbrev pJN:=A 4 (c (b pJI pJI) (c dV (b pJJ pJJ))) (F 2 pJM pJM)
abbrev P3:=B 4 pJN pJN
lemma pJO:Aug 1 11 14 0 99 5 0:=matrix_leaf (by decide)
abbrev pJP:=b pJO pJO
abbrev wL:=c dI dI
abbrev P4:=h wL wL
abbrev pJQ:=a oC P4
abbrev wM:=h iC iC
abbrev pJR:=c m9 (a wM wM)
abbrev pJS:=i (h pJP (c pJQ Dy)) (F 2 pJP (F 1 pJR pJR))
abbrev pJT:=B 4 P3 (B 2 pJS pJS)
abbrev wN:=a dN dN
abbrev pJU:=a dN eM
abbrev pJV:=a pS bK
abbrev wO:=T 1 bQ kA
abbrev pJW:=a lK lK
abbrev pJX:=d pJW pJW
lemma rcX:Aug 1 6 30 0 60 0 4:=matrix_leaf (by decide)
lemma pJY:Aug 1 2 15 0 18 6 0:=matrix_leaf (by decide)
abbrev pJZ:=d pJY pJY
lemma pJ0:Aug 1 2 8 0 14 1 0:=matrix_leaf (by decide)
abbrev pJ1:=d pJ0 pJ0
abbrev pX:=a cN pJ1
abbrev DG:=O 0 bR CJ
abbrev pJ2:=a DG bU
abbrev pJ3:=e (s wO wO) (e gU pJ2)
abbrev pJ4:=l rcX (k (a pJZ pX) pJ3)
abbrev pJ5:=c (d BH (d C5 C5)) (b gR gR)
abbrev pJ6:=g pJ5 pJ5
lemma P5:Aug 1 11 15 0 15 0 10:=matrix_leaf (by decide)
abbrev DH:=b P5 (c eH CT)
abbrev iZ:=n fR bU
abbrev DI:=i iZ pn2
abbrev pJ7:=b Db Db
abbrev pJ8:=c (f DI (d pJ7 pJ7)) (b pL gR)
abbrev P6:=v (b P5 DH) pJ8
abbrev pJ9:=B 6 (j (a OK OK) (c (c (a CR bE) (f pGA O9)) pFK)) (v P6 P6)
abbrev pKA:=b pK NW
abbrev pKB:=F 2 pHK (m (b Ba Ba) (D 2 PK pBH))
abbrev pKC:=i pKB pKB
lemma P7:Aug 1 3 5 0 3 4 0:=matrix_leaf (by decide)
abbrev pKD:=b P7 aV
abbrev P8:=d P7 pKD
abbrev P9:=W P8 P8
lemma pKE:Aug 1 4 7 0 14 0 2:=matrix_leaf (by decide)
abbrev pY:=b pKE pKE
abbrev pKF:=a hT bU
abbrev pKG:=e (t wO wO) (e pY pKF)
abbrev wP:=d pE9 bF
abbrev pKH:=c (f pKG Pp) (b Pt (c wP wP))
abbrev pKI:=f e1 aO
abbrev pKJ:=a (e pY pKI) Pl
abbrev pKK:=u v5 (t pKJ pKJ)
abbrev pKL:=a oO oO
abbrev pKM:=a pwS pKL
abbrev pKN:=b cK cK
abbrev pKO:=d eN eN
abbrev pKP:=a pKN pKO
lemma Qa:Aug 1 4 11 0 33 0 1:=matrix_leaf (by decide)
abbrev pZ:=b Qa Qa
abbrev Qb:=e pZ pA3
abbrev pKQ:=i (a pKP wK) (t Qb Qb)
abbrev pKR:=a (o d5 fQ) (f PO aG)
lemma pKS:Aug 1 2 26 0 0 26 0:=matrix_leaf (by decide)
abbrev pKT:=f pKS nR
abbrev Qc:=w (u (a pKM pKM) pKQ) (m pKQ (a (t pKR pKR) (d pKT pKT)))
abbrev Qd:=t kR f0
abbrev pKU:=O 1 kR Qd
abbrev DJ:=L 1 pF pKU
abbrev wQ:=O 0 j7 dK
abbrev Qe:=O 0 wQ iU
abbrev Qf:=O 0 (d iR kJ) Qe
abbrev Qg:=b pM bO
abbrev pKV:=h bS bS
lemma pKW:Aug 1 3 6 0 15 1 0:=matrix_leaf (by decide)
abbrev wR:=h dK dK
abbrev pKX:=h (b pKW pKW) wR
abbrev pKY:=b pKX pKX
abbrev pKZ:=a (L 2 (f pM (f pM (d pM Qg))) (L 2 pKV (t Kt Kt))) (W pKY pKY)
abbrev pK0:=D 2 pKZ pKZ
abbrev pK1:=L 8 (d (l DH (c (i (O 1 P8 DJ) (F 1 DJ DJ)) (a Qf (h Qe Qe)))) (b P5 (b DH DH))) (D 4 pK0 pK0)
abbrev wS:=d f5 bH
abbrev Qh:=h wS cK
lemma p0:Aug 1 6 9 0 18 6 0:=matrix_leaf (by decide)
abbrev pK2:=a (d Qh P9) (b p0 (d OF OF))
abbrev pK3:=f nW vG
abbrev pK4:=B 1 Ov Lr
abbrev pK5:=b b7 b7
abbrev Qi:=d oG pK5
lemma pK6:Aug 1 5 10 0 10 0 4:=matrix_leaf (by decide)
abbrev pK7:=a Qi (b (b pK6 pK6) (h o6 o6))
abbrev pK8:=a kG aA
abbrev Qj:=k hY (d pK8 hY)
abbrev pK9:=q gR (l pL Qj)
lemma i0:Aug 1 7 15 0 30 0 5:=matrix_leaf (by decide)
abbrev pLA:=c pK9 (b i0 (b i0 (b i0 (b i0 pHA))))
lemma rcY:Aug 1 12 15 0 15 0 11:=matrix_leaf (by decide)
abbrev DK:=b rcY pCO
abbrev wT:=o eK iU
abbrev pLB:=G 2 wT (F 1 wT wT)
abbrev Qk:=O 0 eB lX
abbrev Ql:=o eB Qk
abbrev pLC:=l DK (h (k kU pLB) (h Ql Ql))
abbrev pLD:=g pLC pLC
abbrev pLE:=F 21 (F 11 pK1 pK1) (D 12 (B 6 (s (e pK2 pK2) (d (a (e pK3 (n pK4 pK3)) (f kT C5)) (a pK7 pK7))) (g pLA pLA)) (D 6 pLD pLD))
abbrev pLF:=c Qj CF
lemma Qm:Aug 1 11 15 0 33 12 0:=matrix_leaf (by decide)
abbrev Qn:=c eS vF
abbrev DL:=a (a aA d4) (a Bh Bh)
lemma rcZ:Aug 1 3 46 0 57 27 0:=matrix_leaf (by decide)
abbrev pLG:=a eV aC
abbrev Qo:=d (e (i eF poT) pLG) DL
lemma Qp:Aug 1 3 11 0 11 0 2:=matrix_leaf (by decide)
abbrev Qq:=b Qp Qp
abbrev pLH:=a (d Br Qq) vS
abbrev pLI:=i Qo (e pLH pLH)
abbrev pLJ:=C 5 pLI pLI
lemma pLK:Aug 1 15 23 0 45 20 0:=matrix_leaf (by decide)
lemma pLL:Aug 1 4 12 0 36 0 1:=matrix_leaf (by decide)
abbrev DM:=b pLL pLL
abbrev pLM:=a pKP (d DM DM)
lemma pLN:Aug 1 4 23 0 64 7 0:=matrix_leaf (by decide)
abbrev pLO:=f pLN pLM
abbrev pLP:=a (b (h (j (c eM eM) (k iY Pu)) (c wE wE)) (b pLK pLK)) (c pLM (f pLN (c pLO pLO)))
abbrev pLQ:=a (d pZ pZ) wK
abbrev pLR:=a pLQ pLQ
lemma pLS:Aug 1 4 92 0 252 29 0:=matrix_leaf (by decide)
lemma pLT:Aug 1 4 23 0 69 0 1:=matrix_leaf (by decide)
abbrev pLU:=b pLT pLT
abbrev DN:=f cU cV
abbrev pLV:=d gI aT
abbrev pLW:=a (a pLV oO) pKL
lemma pLX:Aug 1 5 23 0 15 20 0:=matrix_leaf (by decide)
abbrev pLY:=h cK cK
abbrev lY:=n aT pLY
lemma rc0:Aug 1 5 12 0 0 0 5:=matrix_leaf (by decide)
lemma rc1:Aug 1 5 12 0 0 12 0:=matrix_leaf (by decide)
abbrev Qr:=b rc0 rc1
lemma Qs:Aug 1 5 23 0 0 23 0:=matrix_leaf (by decide)
lemma rc2:Aug 1 5 23 0 0 0 5:=matrix_leaf (by decide)
abbrev pLZ:=f (e pLW pLW) (a (b pLX (b pLX (a lY Qr))) (b Qs (b Qs (b rc2 Qs))))
abbrev pL0:=B 12 (C 20 (A 6 (g (v pEK pLF) (v (b Qm (h CL Qn)) pLF)) (j (k DL (k rcZ Qo)) (c Qo (d DL DL)))) (C 10 pLJ pLJ)) (r (g pLP pLP) (w (m (a pLR pLR) (D 2 pLS (B 2 pLS (e (a Qb pLU) (a (e pZ (a DN eN)) pLU))))) (i pLZ pLZ)))
abbrev pL1:=B 47 pL0 pL0
lemma pL2:Aug 1 7 92 0 147 71 0:=matrix_leaf (by decide)
lemma Qt:Aug 1 5 92 0 225 47 0:=matrix_leaf (by decide)
abbrev Qu:=a cQ cQ
lemma rc3:Aug 1 2 46 0 0 46 0:=matrix_leaf (by decide)
lemma rc4:Aug 1 2 46 0 0 0 2:=matrix_leaf (by decide)
abbrev pL3:=f rc3 (f rc4 (a dV j4))
abbrev pL4:=x (b pL2 pL2) (D 5 (b Qt (b Qt Qt)) (a (a (a (G 5 ptM ptO) (b cQ cQ)) (b Qu Qu)) (b pL3 pL3)))
abbrev pL5:=B 8 P3 P3
abbrev DO:=a d6 d6
abbrev pL6:=a OO DO
lemma Qv:Aug 1 3 7 0 14 0 1:=matrix_leaf (by decide)
abbrev wU:=b Qv Qv
abbrev DP:=d Qv wU
lemma Qw:Aug 1 3 23 0 46 0 1:=matrix_leaf (by decide)
abbrev DQ:=d Qw (b Qw Qw)
lemma rc5:Aug 1 3 22 1 42 0 0:=matrix_leaf (by decide)
abbrev pL7:=a Bi iC
lemma rc6:Aug 1 3 24 0 48 8 0:=matrix_leaf (by decide)
lemma pL8:Aug 1 3 24 0 48 0 1:=matrix_leaf (by decide)
abbrev DR:=a (d rc5 (a pL7 f6)) (d rc6 (b pL8 pL8))
abbrev pL9:=m (a pL6 DQ) (s DR DR)
lemma fC:Aug 1 4 6 0 6 0 3:=matrix_leaf (by decide)
abbrev wV:=c cP cP
abbrev wW:=b fC wV
abbrev pMA:=a wW wW
abbrev Qx:=d pY pY
abbrev Qy:=o Op Qx
lemma Qz:Aug 1 4 14 0 28 0 2:=matrix_leaf (by decide)
abbrev DS:=b Qz Qz
abbrev QA:=d DS DS
abbrev QB:=f a9 c3
abbrev QC:=o b9 QB
abbrev DT:=o b9 QC
abbrev pMB:=L 1 dQ dQ
abbrev QD:=H 2 dQ pMB
abbrev lZ:=k aI QD
abbrev DU:=O 3 b1 lZ
abbrev DV:=h kJ kJ
lemma pMC:Aug 1 7 9 0 0 9 0:=matrix_leaf (by decide)
lemma pMD:Aug 1 7 9 0 0 0 7:=matrix_leaf (by decide)
abbrev DW:=b pMD pMC
abbrev DX:=b pMC DW
abbrev pME:=g (w (u (a (b Qa pZ) pMA) (a Qy QA)) (a (m Qy Qy) (c QA QA))) (l pD8 (c (g (f uA DT) (a DU DV)) (a (O 0 c6 DX) (h DX DX))))
abbrev pMF:=h (c (k vD OD) OB) DK
abbrev pMG:=b Og gM
abbrev wX:=E 1 d7 b8
abbrev wY:=O 1 d7 wX
abbrev pMH:=a (E 1 (n wJ pMG) (a (d wY hN) C2)) (h Qf Qf)
abbrev pMI:=b lJ lJ
abbrev pMJ:=a (a DJ pMI) (d lO lO)
abbrev pMK:=s pMJ pMJ
abbrev pML:=B 6 (g pMF pMF) (w (e pMH pMH) (i pMK pMK))
abbrev pMM:=C 94 (C 51 (D 32 (D 5 pL4 pL4) (A 16 pL5 pL5)) (B 24 (B 18 (w (m (a (g pL6 (a (o j3 DP) (a DP DP))) (a DQ DQ)) (e DR DR)) (i pL9 pL9)) (A 9 pME pME)) (A 12 pML pML))) pL1
abbrev rc7:=J 734 (K 238 (K 119 (I 56 (K 29 q7D (J 14 (I 6 (J 6 (I 3 (y (y q7E (N (U pBU))) (N (U (a pBW pBW)))) (N (U (c (f (l q7G NV) lK) pBY)))) (N (U (j (j (a NW NW) pB1) (c pB1 (a CF CF)))))) (N (U (v pB6 pB6)))) (N (U (V (C 7 pCI pCI)))))) (J 28 q8Y (N (U (F 14 pDT pDT))))) (J 60 (J 32 q9V (N (U (V (F 16 pEJ pEJ))))) (N (U (V (F 30 pE4 pE4)))))) (I 120 (J 42 (I 38 (I 23 rbX (N (U (B 15 (r (m (a (d rbY rbZ) (a (a O6 pFE) (a pFF pFF))) (s pFH pFH)) (g (g (a pFI pFI) (g CS (a (h e2 fS) Dg))) (g pFK (g CS (m pP pFL))))) (C 7 (E 8 (a (f rb1 (a pFM pFM)) (Y 31 0 0 (z pFN pFN) (U pFO))) (A 4 (i pFP pFP) (a (a (a (H 4 fQ Ph) iP) pFQ) (d pFR pFR)))) (E 4 (e (t Pj Pj) (e (d v4 v4) (e Pl (a pFS pQ)))) (i (i (d pFU pFU) pFV) (i Pp pFV)))))))) (N (U (C 18 (A 10 pF5 pF5) (r (B 9 (c (a (g pR (g bE (a gT aO))) Pq) (a Pq Pq)) (A 6 (a Pr pF9) (A 6 pF9 (a (a (d (q v7 v7) (a Dl Dl)) pI) pF8)))) (g pGF pGF)))))) (N (U (A 21 pG5 pG5)))) (N (U (A 60 pH0 pH0))))) (K 374 (K 180 (I 90 (K 45 (K 24 (I 14 (I 7 (y (p (p (y rcQ (N (V PO))) (N (V (b PP PP)))) (N (V pH1))) (N (b pH5 pH5))) (N (W (f (B 7 PQ (w (q pH6 PR) (D 2 pH8 pH8))) (d pIA pIA)) (W pID pID)))) (N (U (V (D 2 (B 9 (F 1 (s pIF pIF) (h (n Dx (b pIG pIG)) pIH)) (v (v pIJ pIJ) (c (d (k pIK (q pIK pIL)) (d pIM pIM)) (b Dy Dy)))) (n (d (B 2 rcR (s pIP pIP)) (W pIR pIR)) (d pIV pIV))))))) (N (U (V (D 12 pI1 pI1))))) (N (U (V (C 24 (A 7 (D 7 pI7 pI7) (L 7 (d pJC pJC) (b (b (X 49 0 7 DF (V (h (E 6 P1 (g P2 P2)) (b pJD pJD)))) pJG) (b pJG (c pJH pJH))))) (D 12 pJT pJT)))))) (N (U (B 51 (C 18 (C 12 (E 6 (b (k (a wN pJU) (e (t pJV pJV) (d (a wO bK) v4))) pJX) (D 6 pJX (g pJ4 pJ4))) (A 6 pJ6 pJ6)) (A 9 pJ9 pJ9)) (B 24 (F 13 (F 7 (w (j (a pKA pKA) Pr) pKC) (w (j (a (a P9 (d pG pH)) (d v3 (a pH pH))) Pr) pKC)) (F 7 (j (c (d pKG v5) (f pGC Pp)) pKH) (j (m pKK pKK) pKH))) (F 12 (r (g (v (b pD6 C8) pJ8) P6) Qc) (r Qc Qc))))))) (N (U (V (C 94 (A 43 pLE pLE) pL1))))) (N (U (F 187 pMM pMM))))
lemma rc8:M 1 2 2 0 0 0 0 1 0 26 0:=P rfl
lemma rc9:M 1 3 3 0 3 0 0 1 0 28 0:=P rfl
lemma rdA:M 1 2 2 0 0 0 0 1 0 31 0:=P rfl
lemma rdB:M 1 2 2 0 0 0 0 1 0 33 0:=P rfl
lemma rdC:M 1 3 3 0 3 0 0 1 0 35 0:=P rfl
abbrev QE:=a oH oH
lemma rdD:M 1 15 2 0 0 0 0 1 0 38 0:=P rfl
lemma rdE:Aug 1 2 15 0 0 15 0:=matrix_leaf (by decide)
abbrev QF:=c uG uG
lemma pMN:Aug 1 10 14 0 80 6 0:=matrix_leaf (by decide)
abbrev p1:=g bO gT
abbrev pMO:=k pX (j dN p1)
abbrev DY:=c dN dN
abbrev pMP:=a DC pI9
abbrev QG:=f c1 oV
abbrev l0:=f c1 (f c1 QG)
abbrev l1:=h uG (c c2 l0)
abbrev pMQ:=a l1 l1
abbrev QH:=h nQ dM
abbrev pMR:=o bI DC
abbrev gW:=o bI pMR
abbrev DZ:=n cX (n cN gW)
abbrev pMS:=a cP MD
abbrev pMT:=f pMS Lp
abbrev gX:=f c1 c2
abbrev p2:=f c1 gX
abbrev p3:=f c1 p2
abbrev QI:=f c1 p3
abbrev pMU:=c c5 (f c1 (f c1 QI))
lemma pMV:Aug 1 4 14 0 42 0 1:=matrix_leaf (by decide)
abbrev D0:=b pMV pMV
lemma pMW:Aug 1 8 14 0 70 0 3:=matrix_leaf (by decide)
abbrev pMX:=b pMW pMW
abbrev pMY:=h (h p3 pMU) (h (c aG D0) pMX)
abbrev pMZ:=h pMY pMY
abbrev QJ:=d bK bK
abbrev pM0:=c QJ QJ
abbrev pM1:=c LV pM0
abbrev pM2:=c oZ CT
abbrev pM3:=h Bl lE
abbrev QK:=a vZ aB
lemma pM4:Aug 1 4 16 0 52 3 0:=matrix_leaf (by decide)
abbrev QL:=a bD eL
abbrev D1:=a c9 QL
lemma pM5:Aug 1 2 31 0 46 8 0:=matrix_leaf (by decide)
abbrev pM6:=d pM5 pM5
abbrev pM7:=a v0 pM6
abbrev wZ:=z gP aJ
abbrev pM8:=m D1 (D 2 pM7 (e (z pS bK) (T 1 bK wZ)))
abbrev pM9:=w (e (a pM1 pM1) (e pM2 (s (a pM3 pM3) (c QK (b pM4 pM4))))) (m pM8 pM8)
abbrev w0:=f eZ aJ
abbrev QM:=a C1 C1
lemma rdF:Aug 1 2 30 0 20 20 0:=matrix_leaf (by decide)
abbrev QN:=a bD bE
abbrev pNA:=a Od u1
abbrev p4:=a eM eM
abbrev pNB:=c a4 pBA
abbrev QO:=a pNB C1
lemma rdG:Aug 1 2 30 0 14 23 0:=matrix_leaf (by decide)
abbrev w1:=a cV c6
abbrev pNC:=f rdG (a f6 w1)
abbrev pND:=d pNC pNC
lemma pNE:Aug 1 2 16 0 22 5 0:=matrix_leaf (by decide)
abbrev pNF:=d pNE pNE
abbrev pNG:=d pFO (a pM6 (a cB pNF))
lemma rdH:Aug 1 3 31 0 48 15 0:=matrix_leaf (by decide)
abbrev l2:=a o1 o1
abbrev pNH:=a l2 l2
abbrev pNI:=a wA pNH
abbrev D2:=b eK cE
abbrev gY:=W cE cE
abbrev D3:=a gY gY
abbrev pNJ:=k (a pFB (f rdH pNI)) (g (d O4 (b O4 (c lU lU))) (i (a (Z 9 1 0 (U (V (U D2))) gY) D3) (i D3 (T 2 gY Pn))))
lemma rdI:Aug 1 3 14 1 26 0 0:=matrix_leaf (by decide)
abbrev D4:=d iT iT
abbrev pNK:=a D4 D4
abbrev QP:=h D4 D4
abbrev pNL:=h QP QP
lemma pNM:Aug 1 7 15 0 70 5 0:=matrix_leaf (by decide)
lemma pNN:Aug 1 7 31 0 133 12 0:=matrix_leaf (by decide)
lemma rdJ:Aug 1 2 31 0 24 19 0:=matrix_leaf (by decide)
abbrev pNO:=a Ds Ds
abbrev w2:=a pNO pNO
abbrev i1:=d O7 O7
abbrev QQ:=a p4 (a dN i1)
abbrev pNP:=e p4 (e eH wZ)
abbrev pNQ:=d QQ QQ
abbrev pNR:=B 2 (i (a (h (c (b rdI PT) pNK) pNL) (c (b pNM pNM) (f n9 v8))) (m (b pNN pNN) (u rdJ (m (a eM w2) pE0)))) (c (u QQ (t pNP pNP)) (c pNQ pNQ))
abbrev w3:=z PG aJ
abbrev QR:=e (a lU lU) (e lU (T 1 bK w3))
abbrev p5:=a dQ aV
abbrev D5:=a p5 aO
abbrev QS:=e bE QK
abbrev QT:=e c9 QS
abbrev pNS:=a p5 aB
abbrev pNT:=e bE pNS
abbrev QU:=i (e (a c9 QN) (e c9 pNT)) (e QT QT)
lemma QV:Aug 1 8 121 0 728 30 0:=matrix_leaf (by decide)
abbrev pNU:=b QV (b QV QV)
lemma pNV:Aug 1 2 61 0 92 15 0:=matrix_leaf (by decide)
abbrev p6:=a pM7 (d pNV pNV)
abbrev pNW:=c p6 (c p6 p6)
abbrev pNX:=b pNW pNW
lemma rdK:Aug 1 14 243 0 868 181 0:=matrix_leaf (by decide)
lemma pNY:Aug 1 4 30 0 0 0 4:=matrix_leaf (by decide)
abbrev dW:=d vN pDX
abbrev QW:=T 0 dW BY
abbrev w4:=f iY eM
lemma QX:Aug 1 4 7 0 7 0 3:=matrix_leaf (by decide)
abbrev QY:=d fR aU
abbrev w5:=o aT b2
abbrev pNZ:=d w5 w5
lemma D6:Aug 1 7 15 0 45 0 4:=matrix_leaf (by decide)
abbrev pN0:=b D6 D6
abbrev QZ:=c (x (c bF (b pNY pNY)) (C 5 (a QW e7) (i (d p1 w4) (i (b QX c7) (e QY QY))))) (a (o w5 (h pNZ pNZ)) (b D6 (b pN0 pN0)))
abbrev pN1:=E 1 vP oR
abbrev pN2:=d pN1 (o tG (W cO cO))
abbrev Q0:=e pN2 pN2
abbrev i2:=d nV nV
abbrev Q1:=Z 4 0 0 (U (V (U kL))) (V i2)
abbrev Q2:=W e3 Q1
abbrev Q3:=a Q2 Q2
abbrev D7:=O 0 bA b2
abbrev D8:=a hU D7
abbrev Q4:=b i0 i0
abbrev pN3:=b i0 Q4
lemma D9:Aug 1 5 7 0 21 0 2:=matrix_leaf (by decide)
abbrev pN4:=d D9 Q2
abbrev pN5:=f Q0 (a pN4 pN4)
lemma rdL:Aug 1 5 31 0 20 27 0:=matrix_leaf (by decide)
abbrev w6:=H 3 bG fM
abbrev Ea:=O 3 b9 (k b9 (l P7 w6))
abbrev Q5:=G 3 bA Ea
lemma pN6:Aug 1 3 5 0 12 1 0:=matrix_leaf (by decide)
abbrev Q6:=b pN6 pN6
abbrev pN7:=d Q6 Q6
abbrev Q7:=h pN7 pN7
abbrev l3:=d wV f2
abbrev pN8:=W l3 l3
abbrev pN9:=k rdL (g (b v8 (b pL (b pL pL))) (a (d Q5 Q7) pN8))
abbrev pOA:=a M1 QB
abbrev Eb:=e vZ vZ
abbrev l4:=Z 6 0 0 (U (V (U eW))) bB
abbrev Q8:=z l4 oJ
abbrev pOB:=a bS bS
abbrev Ec:=a pOB pOB
lemma rdM:Aug 1 4 61 0 60 46 0:=matrix_leaf (by decide)
lemma p7:Aug 1 4 4 0 12 0 1:=matrix_leaf (by decide)
abbrev p8:=Z 12 0 0 (U (V (U p7))) i2
lemma Q9:Aug 1 4 8 0 8 0 3:=matrix_leaf (by decide)
abbrev Ra:=b Q9 Q9
lemma pOC:Aug 1 4 32 0 32 0 3:=matrix_leaf (by decide)
abbrev pOD:=b pOC pOC
abbrev pOE:=d (g (e pOA pOA) (f (i vX Eb) (a Q8 Ec))) (f rdM (a (a (a p8 (d Ra Ra)) (d O2 O2)) (d pOD pOD)))
abbrev pOF:=A 21 (A 11 (A 5 QZ QZ) (A 7 (i (h (d Q0 Q3) (d Q3 Q3)) (h (D 2 D8 Q0) (f D8 (d D8 D8)))) (A 4 (b (c pMO pMP) (c pN3 pN3)) (F 2 pN5 pN5)))) (A 10 (A 6 QZ (j pN9 pN9)) (C 5 pOE pOE))
abbrev rdN:=I 57 (K 19 (K 10 (y (K 3 (K 6 (p (J 0 (p (J 0 (J 0 (p (y rc8 (N dF)) (N (U (V (U bW))))) (y rc9 (N b0))) (J 0 (p (y rdA (N dF)) (N (U (V (U bW))))) (J 0 (p (y rdB (N dF)) (N (U (V (U bW))))) (y rdC (N b0))))) (N (V QE))) (p (y rdD (N (V rdE))) (N (V cS)))) (N (V (a (c c2 QF) (b pMN pMN))))) (N (V (v (j pHI pMO) (c (c p1 DY) pMP))))) (N (j pMQ (c (a (G 3 dM QH) DZ) (a pMT pMT))))) (N (a pMZ pMZ))) (N (x pM9 pM9))) (N (C 10 (r (d (i (a (e (f iD cC) (a (f e1 w0) QM)) (f rdF QN)) (e (c (T 1 dR pNA) p4) (a (a QO (f eZ aO)) (b O1 pE6)))) (a (a pND pND) (d pNG pNG))) (g pNJ pNJ)) (A 5 pNR pNR)))) (N (C 42 (f (B 9 (g (m QR (s QR QR)) (c (e (e (a t5 bD) (e bD D5)) QT) (a D1 D1))) (E 6 QU (q QU QU))) (a (b pNU pNU) (d pNX pNX))) (B 42 rdK pOF)))
lemma Rb:Aug 1 15 27 0 195 14 0:=matrix_leaf (by decide)
abbrev Rc:=Z 6 0 0 (U (V (U eW))) (V (U oI))
abbrev Rd:=W gQ Rc
abbrev Ed:=Z 1 0 0 (V (U gQ)) (U (V (U gQ)))
lemma Ee:Aug 1 3 9 0 12 5 0:=matrix_leaf (by decide)
abbrev l5:=d Ee (a Bi cV)
abbrev Re:=a Ed l5
abbrev Rf:=a (a Rd Rd) Re
lemma Rg:Aug 1 9 27 0 117 14 0:=matrix_leaf (by decide)
abbrev pOG:=c (c Rf Rf) (b Rg (b Rg Rg))
abbrev Rh:=h (b Rb (b Rb Rb)) pOG
lemma pOH:Aug 1 3 27 0 42 13 0:=matrix_leaf (by decide)
abbrev p9:=a d6 PN
lemma rdO:Aug 1 3 14 0 9 11 0:=matrix_leaf (by decide)
abbrev Ri:=a oS c4
abbrev pOI:=l rdO Ri
lemma Rj:Aug 1 10 27 0 130 14 0:=matrix_leaf (by decide)
abbrev pOJ:=c (k pOH (k pOH (g p9 pOI))) (b Rj (b Rj Rj))
abbrev pOK:=a iI iI
abbrev pOL:=a pOK pOK
abbrev Rk:=h e3 e3
lemma qA:Aug 1 3 7 0 12 3 0:=matrix_leaf (by decide)
abbrev Rl:=f qA vR
abbrev Rm:=h Rl Rl
abbrev pOM:=h (k pO Q5) Rm
abbrev pON:=F 9 pOJ (F 6 (j (d pOL pOL) (f iS (a Rk Rk))) (v pOM pOM))
abbrev pOO:=A 12 (h pOJ pOG) pON
abbrev pOP:=A 30 (A 12 (a Rh Rh) (A 12 Rh pON)) (A 15 pOO pOO)
abbrev pOQ:=B 42 pOP pOP
abbrev Rn:=B 84 pOQ pOQ
lemma pOR:Aug 1 6 121 0 546 30 0:=matrix_leaf (by decide)
lemma rdP:Aug 1 6 60 0 270 15 0:=matrix_leaf (by decide)
lemma pOS:Aug 1 3 30 0 90 0 0:=matrix_leaf (by decide)
abbrev pOT:=c bF (b pOS pOS)
abbrev pOU:=b iR iR
abbrev pOV:=d pOU pOU
abbrev pOW:=a (f e8 (f e8 Oj)) (h pOV pOV)
lemma w7:Aug 1 6 15 0 75 0 1:=matrix_leaf (by decide)
lemma Ro:Aug 1 6 16 0 66 5 0:=matrix_leaf (by decide)
abbrev Ef:=o cP iW
lemma Eg:Aug 1 3 122 0 33 111 0:=matrix_leaf (by decide)
abbrev w8:=a aV aQ
abbrev pOX:=i w8 Eb
abbrev pOY:=i (a w8 w8) pOX
abbrev pOZ:=a v1 v1
abbrev pO0:=a v7 aB
lemma rdQ:Aug 1 3 121 0 165 66 0:=matrix_leaf (by decide)
abbrev pO1:=a bF bF
abbrev Eh:=T 1 bQ pEZ
abbrev i3:=n hG a0
abbrev Ei:=a i3 aO
abbrev pO2:=a Ei bE
abbrev i4:=a wG wG
abbrev Ej:=a vX bE
abbrev Rp:=a CE CE
lemma rdR:Aug 1 5 31 0 0 0 5:=matrix_leaf (by decide)
lemma rdS:Aug 1 5 31 0 0 31 0:=matrix_leaf (by decide)
abbrev pO3:=e eH w3
lemma rdT:Aug 1 2 30 0 0 30 0:=matrix_leaf (by decide)
abbrev pO4:=f rdT v5
abbrev l6:=h bX bX
abbrev w9:=a l6 l6
lemma rdU:Aug 1 3 61 0 33 50 0:=matrix_leaf (by decide)
abbrev Rq:=a i4 QL
abbrev Rr:=e AU AU
abbrev pO5:=i lM (i cJ Rr)
abbrev pO6:=l (f (e p4 pO3) (a pO4 (a (a cL PC) w9))) (k (b rdU Rq) (d (i (a pBX bE) pO5) Rq))
abbrev i5:=a fM b6
lemma rdV:Aug 1 4 9 0 0 9 0:=matrix_leaf (by decide)
lemma rdW:Aug 1 4 9 0 0 0 4:=matrix_leaf (by decide)
abbrev xA:=b rdV rdW
abbrev l7:=f a2 bT
abbrev fD:=f a2 l7
abbrev pO7:=f a2 fD
abbrev Rs:=f a2 pO7
abbrev Ek:=f a2 Rs
lemma rdX:Aug 1 9 10 0 0 0 9:=matrix_leaf (by decide)
lemma rdY:Aug 1 9 10 0 0 10 0:=matrix_leaf (by decide)
abbrev Rt:=b rdX rdY
abbrev pO8:=n fD Rt
lemma l8:Aug 1 3 15 0 18 9 0:=matrix_leaf (by decide)
abbrev El:=d l8 fB
abbrev pO9:=o oK o4
abbrev pPA:=a pO9 pO9
abbrev Ru:=f e6 u0
abbrev l9:=b fC wL
abbrev Em:=d l9 l9
abbrev pPB:=h (O 0 (o Lr uE) pFW) (f Ru (b uI (O 0 l9 Em)))
abbrev qB:=a t4 aO
abbrev Rv:=e bE qB
lemma rdZ:Aug 1 3 16 0 3 15 0:=matrix_leaf (by decide)
abbrev Rw:=a dP aQ
abbrev Rx:=H 3 kR LF
abbrev pPC:=k iR (H 3 kR Rx)
abbrev Ry:=W BU BU
abbrev Rz:=a Ry Ry
abbrev pPD:=e O9 pO3
abbrev pPE:=k (e pPD pPD) (e (i bF (i fB (e t4 t4))) (e bF (a vX aS)))
abbrev RA:=n aT AM
lemma pPF:Aug 1 2 18 0 0 18 0:=matrix_leaf (by decide)
abbrev i6:=f pPF Pg
abbrev pPG:=a RA i6
abbrev pPH:=a wG eL
lemma rd0:Aug 1 3 15 0 3 14 0:=matrix_leaf (by decide)
abbrev RB:=b rd0 w8
lemma rd1:Aug 1 9 60 0 45 55 0:=matrix_leaf (by decide)
abbrev qC:=c bT bT
abbrev xB:=f a2 qC
abbrev RC:=h bT xB
abbrev En:=n hO RC
lemma rd2:Aug 1 9 15 0 0 0 9:=matrix_leaf (by decide)
lemma pPI:Aug 1 9 15 0 0 15 0:=matrix_leaf (by decide)
abbrev pPJ:=b rd2 pPI
lemma rd3:Aug 1 9 30 0 0 0 9:=matrix_leaf (by decide)
lemma rd4:Aug 1 9 30 0 0 30 0:=matrix_leaf (by decide)
lemma rd5:Aug 1 9 15 0 9 14 0:=matrix_leaf (by decide)
abbrev RD:=b rd5 pO8
abbrev pPK:=f dO c3
abbrev pPL:=h (f kY (c c3 c3)) (c pPK pPK)
abbrev pPM:=c eJ eJ
lemma RE:Aug 1 9 9 0 9 0 8:=matrix_leaf (by decide)
abbrev pPN:=X 9 0 0 RE (V (O 0 a2 Ek))
abbrev pPO:=h pPM pPN
abbrev RF:=b pPI pPJ
abbrev RG:=g RF pPL
abbrev pPP:=g (a pPO pPO) RG
lemma pPQ:Aug 1 9 121 0 90 111 0:=matrix_leaf (by decide)
lemma rd6:Aug 1 3 121 0 69 98 0:=matrix_leaf (by decide)
abbrev pPR:=q lV kH
abbrev RH:=f pPR dW
abbrev pPS:=a RH iM
lemma RI:Aug 1 3 61 0 30 51 0:=matrix_leaf (by decide)
abbrev Eo:=f NO lW
abbrev pPT:=b Eo Eo
abbrev RJ:=W pPT pPT
abbrev RK:=a RJ RJ
lemma RL:Aug 1 3 61 0 27 52 0:=matrix_leaf (by decide)
abbrev RM:=f vT pEL
abbrev RN:=e (a (a (e bQ kA) eH) p4) (e p4 (e eH pP))
abbrev gZ:=f eA c6
abbrev RO:=b eC eC
abbrev RP:=b eC RO
abbrev xC:=o oP (W RP RP)
abbrev pPU:=O 0 Q5 (d Q7 Q7)
abbrev RQ:=b pK pK
abbrev pPV:=b pK RQ
abbrev pPW:=f (b pK CE) (d pPV pPV)
abbrev RR:=a (v (f gZ xC) pPU) pPW
abbrev pPX:=b gZ gZ
abbrev pPY:=B 12 (C 5 (m RN RN) (j RN (i (a Ej pR) pOY))) (A 6 (g RR RR) (g RR (g pPW (h pPU (d pPX pPX)))))
abbrev dB:=f Kp eB
abbrev RS:=n kG dB
lemma xD:Aug 1 7 9 0 42 3 0:=matrix_leaf (by decide)
abbrev RT:=o Kj k4
abbrev pPZ:=h pL7 RT
lemma RU:Aug 1 7 7 0 35 0 2:=matrix_leaf (by decide)
abbrev RV:=b RU RU
abbrev pP0:=b pPZ RV
abbrev qD:=o c7 pP0
abbrev pP1:=b xD qD
abbrev pP2:=h (d (k eA RS) pP1) (d qD qD)
abbrev Ep:=b eK fQ
lemma RW:Aug 1 7 9 0 56 1 0:=matrix_leaf (by decide)
abbrev RX:=h qD qD
abbrev pP3:=d xD (b xD pP1)
abbrev Er:=f fO cD
abbrev pP4:=b RV RV
abbrev pP5:=O 0 (F 1 Er Er) (W pP4 pP4)
abbrev RY:=L 2 pP5 pP5
abbrev pP6:=A 8 (L 4 (W pP3 pP3) RY) (L 4 RY RY)
abbrev qE:=b lH lH
abbrev eO:=d lH qE
abbrev dC:=d gG (b gG gG)
abbrev fE:=f lH dC
abbrev qF:=f qE fE
abbrev pP7:=l (n (c eO eO) (h eO qF)) (f DI (b OL OM))
lemma rd7:Aug 1 2 30 0 18 21 0:=matrix_leaf (by decide)
abbrev RZ:=i cI Rr
lemma pP8:Aug 1 7 30 0 60 0 5:=matrix_leaf (by decide)
abbrev pP9:=b i0 (b Q4 Q4)
abbrev pQA:=C 84 (D 21 (A 11 (A 5 (i (b (a (h (c i5 xA) Ek) pO8) (c (a El pW) (a pC3 pPA))) (e pPB pPB)) (k (d (e (a t5 bE) Rv) (a (a wA wA) (a pW (b rdZ Rw)))) (a (a (n (q aM pPC) Ry) Rz) (a Rz Rz)))) (E 6 (b pPE (a (a pO4 pr5) (a pPG pPG))) (t pPE (d (a (e i4 Rv) (a i4 pPH)) (a (a wP pNI) (a wP (a RB pNH))))))) (B 12 (A 6 (g (b rd1 (a (a En pPJ) (b rd3 rd4))) (g (a RD RD) (g RD pPL))) (g pPP pPP)) (A 6 (B 6 pPQ (B 6 pPQ (r (b rd6 (a (a i4 i4) Rq)) (g (a (a pPS CF) Dk) (g Dk (a pPS Df)))))) (g (f (k RI (q RI (l RI (i Ej pO5)))) (a (b Pd (b Pd Dk)) (a (a pEN RJ) RK))) (f (k RL (q RL (l RL (i Ej (i lM Eb))))) (a (a (b Oi pC4) (b v8 RM)) (a RK RK))))))) (A 42 (D 21 pPY pPY) (A 21 (A 12 (g (q pP2 pP2) (W (b (h (F 2 (O 1 bS Ep) (B 2 Dt (u vP (u vP C3)))) (b RW (b RW RW))) RX) (b RX RX))) pP6) (A 12 (q (g pP7 pP7) (d (b (j i4 (k rd7 (e RZ t5))) (b pP8 pP8)) (a pP9 pP9))) pP6)))
abbrev pQB:=B 252 (C 42 (C 16 (l (a (b pOR pOR) (f p6 (d p6 p6))) (g (a (b rdP (a pOT pOT)) (a (a pOW pOW) (a (b w7 (b w7 w7)) (b Ro (a Ef Ef))))) (k Eg (k Eg (q Eg (l Eg (e pOY (e pR QS)))))))) (A 8 (D 5 (f (g (a pOZ pOZ) (g bF (g bD pO0))) (d rdQ (a pO1 (a bF (a lM aS))))) (b (j (e (a (a Eh eH) v4) Pj) (i (a pO2 i4) (e Ej QS))) (a (a Rp Rp) (a Rp (b rdR rdS))))) (A 4 pO6 pO6))) pOF) (B 126 pQA pQA)
lemma rd8:M 1 2 2 0 0 0 0 0 0 0 0:=P rfl
lemma rd9:M 2 2 1 0 0 0 2 0 1 0 0:=R rfl
lemma reA:M 2 2 1 0 0 0 2 0 1 0 1:=R rfl
lemma reB:M 2 1 2 0 0 2 0 0 3 0 0:=Q rfl
lemma reC:M 2 1 2 0 0 2 0 0 3 1 0:=Q rfl
lemma reD:M 2 2 1 0 0 0 2 0 5 0 0:=R rfl
lemma reE:M 2 2 1 0 0 0 2 0 5 0 1:=R rfl
lemma reF:M 2 2 1 0 0 0 2 0 7 0 0:=R rfl
lemma reG:M 2 2 1 0 0 0 2 0 7 0 1:=R rfl
lemma reH:M 3 1 2 0 0 3 0 0 9 0 0:=Q rfl
lemma reI:M 3 1 2 0 0 3 0 0 9 1 0:=Q rfl
lemma reJ:M 2 1 2 0 0 2 0 0 12 0 0:=Q rfl
lemma reK:M 2 1 2 0 0 2 0 0 12 1 0:=Q rfl
lemma reL:M 3 2 1 0 0 0 3 0 14 0 0:=R rfl
lemma reM:M 3 2 1 0 0 0 3 0 14 0 1:=R rfl
lemma reN:M 3 2 1 0 0 0 3 0 17 0 0:=R rfl
lemma reO:M 3 2 1 0 0 0 3 0 17 0 1:=R rfl
lemma reP:M 2 2 1 0 0 0 2 0 20 0 0:=R rfl
lemma reQ:M 2 2 1 0 0 0 2 0 20 0 1:=R rfl
lemma reR:M 3 1 2 0 0 3 0 0 22 0 0:=Q rfl
lemma reS:M 3 1 2 0 0 3 0 0 22 1 0:=Q rfl
lemma reT:M 2 1 2 0 0 2 0 0 25 0 0:=Q rfl
lemma reU:M 2 1 2 0 0 2 0 0 25 1 0:=Q rfl
lemma reV:M 3 2 1 0 0 0 3 0 27 0 0:=R rfl
lemma reW:M 3 2 1 0 0 0 3 0 27 0 1:=R rfl
lemma reX:M 2 2 1 0 0 0 2 0 30 0 0:=R rfl
lemma reY:M 2 2 1 0 0 0 2 0 30 0 1:=R rfl
lemma reZ:M 2 1 2 0 0 2 0 0 32 0 0:=Q rfl
lemma re0:M 2 1 2 0 0 2 0 0 32 1 0:=Q rfl
lemma re1:M 3 2 1 0 0 0 3 0 34 0 0:=R rfl
lemma re2:M 3 2 1 0 0 0 3 0 34 0 1:=R rfl
lemma re3:M 2 1 2 0 0 2 0 0 37 0 0:=Q rfl
lemma re4:M 2 1 2 0 0 2 0 0 37 1 0:=Q rfl
lemma re5:M 3 2 1 0 0 0 3 0 39 0 0:=R rfl
lemma re6:M 3 2 1 0 0 0 3 0 39 0 1:=R rfl
lemma re7:M 3 2 1 0 0 0 3 0 42 0 0:=R rfl
lemma re8:M 3 2 1 0 0 0 3 0 42 0 1:=R rfl
lemma re9:M 2 2 1 0 0 0 2 0 45 0 0:=R rfl
lemma rfA:M 2 2 1 0 0 0 2 0 45 0 1:=R rfl
lemma rfB:M 3 1 2 0 0 3 0 0 47 0 0:=Q rfl
lemma rfC:M 3 1 2 0 0 3 0 0 47 1 0:=Q rfl
lemma rfD:M 2 1 2 0 0 2 0 0 50 0 0:=Q rfl
lemma rfE:M 2 1 2 0 0 2 0 0 50 1 0:=Q rfl
lemma rfF:M 3 2 1 0 0 0 3 0 52 0 0:=R rfl
lemma rfG:M 3 2 1 0 0 0 3 0 52 0 1:=R rfl
lemma rfH:M 2 2 1 0 0 0 2 0 55 0 0:=R rfl
lemma rfI:M 2 2 1 0 0 0 2 0 55 0 1:=R rfl
lemma rfJ:M 2 1 2 0 0 2 0 0 57 0 0:=Q rfl
lemma rfK:M 2 1 2 0 0 2 0 0 57 1 0:=Q rfl
lemma rfL:M 3 2 1 0 0 0 3 0 59 0 0:=R rfl
lemma rfM:M 3 2 1 0 0 0 3 0 59 0 1:=R rfl
lemma rfN:M 2 1 2 0 0 2 0 0 62 0 0:=Q rfl
lemma rfO:M 2 1 2 0 0 2 0 0 62 1 0:=Q rfl
lemma rfP:M 3 2 1 0 0 0 3 0 64 0 0:=R rfl
lemma rfQ:M 3 2 1 0 0 0 3 0 64 0 1:=R rfl
lemma rfR:M 3 2 1 0 0 0 3 0 67 0 0:=R rfl
lemma rfS:M 3 2 1 0 0 0 3 0 67 0 1:=R rfl
lemma rfT:M 2 2 1 0 0 0 2 0 70 0 0:=R rfl
lemma rfU:M 2 2 1 0 0 0 2 0 70 0 1:=R rfl
lemma rfV:M 3 1 2 0 0 3 0 0 72 0 0:=Q rfl
lemma rfW:M 3 1 2 0 0 3 0 0 72 1 0:=Q rfl
lemma rfX:M 2 1 2 0 0 2 0 0 75 0 0:=Q rfl
lemma rfY:M 2 1 2 0 0 2 0 0 75 1 0:=Q rfl
lemma rfZ:M 3 2 1 0 0 0 3 0 77 0 0:=R rfl
lemma rf0:M 3 2 1 0 0 0 3 0 77 0 1:=R rfl
lemma rf1:M 3 2 1 0 0 0 3 0 80 0 0:=R rfl
lemma rf2:M 3 2 1 0 0 0 3 0 80 0 1:=R rfl
lemma rf3:M 2 2 1 0 0 0 2 0 83 0 0:=R rfl
lemma rf4:M 2 2 1 0 0 0 2 0 83 0 1:=R rfl
lemma rf5:M 3 1 2 0 0 3 0 0 85 0 0:=Q rfl
lemma rf6:M 3 1 2 0 0 3 0 0 85 1 0:=Q rfl
lemma rf7:M 2 1 2 0 0 2 0 0 88 0 0:=Q rfl
lemma rf8:M 2 1 2 0 0 2 0 0 88 1 0:=Q rfl
lemma rf9:M 3 2 1 0 0 0 3 0 90 0 0:=R rfl
lemma rgA:M 3 2 1 0 0 0 3 0 90 0 1:=R rfl
lemma rgB:M 3 2 1 0 0 0 3 0 93 0 0:=R rfl
lemma rgC:M 3 2 1 0 0 0 3 0 93 0 1:=R rfl
lemma rgD:M 2 2 1 0 0 0 2 0 96 0 0:=R rfl
lemma rgE:M 2 2 1 0 0 0 2 0 96 0 1:=R rfl
lemma rgF:M 3 1 2 0 0 3 0 0 98 0 0:=Q rfl
lemma rgG:M 3 1 2 0 0 3 0 0 98 1 0:=Q rfl
lemma R0:Aug 1 2 25 0 10 20 0:=matrix_leaf (by decide)
abbrev a7:=a aK hL
abbrev Es:=d R0 a7
abbrev Et:=f R0 Es
lemma R1:Aug 1 2 51 0 18 42 0:=matrix_leaf (by decide)
abbrev pQC:=a a7 (a hL hL)
abbrev pQD:=f R1 (d R1 pQC)
lemma pQE:Aug 1 3 101 0 246 19 0:=matrix_leaf (by decide)
abbrev R2:=a a7 a7
abbrev pQF:=e R2 (e a7 pyW)
abbrev pQG:=a aC oU
abbrev qG:=a kO aG
abbrev qH:=a aI aY
abbrev Eu:=a bO bO
abbrev pQH:=a qH Eu
abbrev pQI:=a qG pQH
lemma pQJ:Aug 1 5 101 0 410 19 0:=matrix_leaf (by decide)
lemma rgH:Aug 1 26 101 0 1327 50 0:=matrix_leaf (by decide)
lemma pQK:Aug 1 6 26 0 102 9 0:=matrix_leaf (by decide)
abbrev pQL:=b pQK pQK
lemma pQM:Aug 1 3 26 0 51 9 0:=matrix_leaf (by decide)
abbrev pQN:=b pQM pQM
abbrev R3:=n s0 bU
abbrev pQO:=e fS R3
abbrev pQP:=m pQL (m pQN (e pQO pQO))
abbrev R4:=m (c (e NH (n pnL P4)) pQL) pQP
abbrev pQQ:=c j5 pnP
abbrev pQR:=n c7 gW
abbrev pQS:=c (e puR pQQ) pQR
abbrev pQT:=e pQS pQS
abbrev pQU:=A 7 (v R4 R4) (G 4 R4 (m pQT pQT))
abbrev pQV:=e Cp Cp
abbrev qI:=T 0 aF e0
abbrev xE:=a a8 qI
abbrev R5:=a xE xE
abbrev pQW:=d R5 R5
lemma pQX:Aug 1 2 13 0 24 1 0:=matrix_leaf (by decide)
abbrev pQY:=d pQX pQX
abbrev xF:=a (a cP BC) pQY
abbrev R6:=f PO Dh
abbrev R7:=f xF (a lY R6)
abbrev pQZ:=f xF (d xE xE)
lemma pQ0:Aug 1 2 50 0 10 45 0:=matrix_leaf (by decide)
abbrev pQ1:=m (a pQZ pQZ) (c (D 2 pQ0 pQV) pQW)
abbrev pQ2:=m (c (f pQV pQW) (a R7 R7)) pQ1
abbrev pQ3:=a qG pnY
lemma pQ4:Aug 1 2 26 0 42 5 0:=matrix_leaf (by decide)
abbrev pQ5:=a xF (d pQ4 pQ4)
abbrev pQ6:=j (c pQ3 pQ3) (k pQ5 (k pQ5 (i (e aC iA) pyZ)))
lemma pQ7:Aug 1 24 26 0 336 12 0:=matrix_leaf (by decide)
lemma pQ8:Aug 1 12 26 0 168 12 0:=matrix_leaf (by decide)
lemma xG:Aug 1 6 26 0 84 12 0:=matrix_leaf (by decide)
abbrev pQ9:=b xG xG
abbrev pRA:=n w6 aM
abbrev R8:=v (c a9 a9) (k eA pRA)
abbrev pRB:=A 9 (B 4 pQ2 pQ2) (l (j pQ6 pQ6) (G 3 (b pQ7 pQ7) (v (b pQ8 pQ8) (j pQ9 (a R8 l0)))))
abbrev pRC:=B 17 pRB pRB
lemma xH:Aug 1 15 26 0 135 17 0:=matrix_leaf (by decide)
abbrev xI:=d qI qI
abbrev pRD:=c xI xI
abbrev pRE:=B 2 xH (c (c pnZ (a xI xI)) (a pRD pRD))
abbrev R9:=B 2 pRE pRE
abbrev pRF:=a eT o8
abbrev Sa:=b xH xH
abbrev Sb:=b xH Sa
lemma pRG:Aug 1 2 26 1 25 0 0:=matrix_leaf (by decide)
lemma pRH:Aug 1 4 26 0 52 13 0:=matrix_leaf (by decide)
abbrev Sc:=b pRH pRH
abbrev pRI:=a dL a1
abbrev pRJ:=a (c pRI oV) l0
abbrev pRK:=j (c (t pRG pRG) Sc) pRJ
abbrev pRL:=D 8 (B 4 R9 R9) (x (b (h (j (f BI pu5) (k dN BH)) (f BI (c pRF pRF))) Sb) (b pRK (b Sb Sb)))
lemma Sd:Aug 1 7 26 0 63 17 0:=matrix_leaf (by decide)
abbrev Se:=b Sd (b Sd Sd)
abbrev Sf:=b Se Se
abbrev pRM:=i j6 pyR
abbrev pRN:=w Cg (m pRM pRM)
abbrev Sg:=o bI A5
lemma pRO:Aug 1 12 26 0 204 9 0:=matrix_leaf (by decide)
abbrev pRP:=m (b pRO pRO) pQP
abbrev pRQ:=B 2 pRP pRP
abbrev pRR:=x R9 (b pRK (b xH (b Sa Sa)))
abbrev pRS:=A 33 (F 16 pRL pRL) (G 18 (B 8 (C 7 (d Sf Sf) (D 7 Sf (B 7 Se (b (a pRN Sg) (a (h Dw Dw) (n tI gW)))))) (B 4 pRQ pRQ)) (L 9 pRR pRR))
abbrev rgI:=K 65 (K 34 (K 26 (p (J 2 (J 2 (J 0 (y (y (y (y (y rd8 (y (p rd9 reA) (J 0 reB reC))) (y (p reD reE) (y (p reF reG) (J 0 reH reI)))) (y (y (J 0 reJ reK) (p reL reM)) (y (p reN reO) (y (p reP reQ) (J 0 reR reS))))) (y (y (y (J 0 reT reU) (p reV reW)) (y (p reX reY) (y (J 0 reZ re0) (p re1 re2)))) (y (y (J 0 re3 re4) (p re5 re6)) (y (p re7 re8) (y (p re9 rfA) (J 0 rfB rfC)))))) (y (y (y (y (J 0 rfD rfE) (p rfF rfG)) (y (p rfH rfI) (y (J 0 rfJ rfK) (p rfL rfM)))) (y (y (J 0 rfN rfO) (p rfP rfQ)) (y (p rfR rfS) (y (p rfT rfU) (J 0 rfV rfW))))) (y (y (y (J 0 rfX rfY) (p rfZ rf0)) (y (p rf1 rf2) (y (p rf3 rf4) (J 0 rf5 rf6)))) (y (y (J 0 rf7 rf8) (p rf9 rgA)) (y (p rgB rgC) (y (p rgD rgE) (J 0 rgF rgG))))))) (N (U (V (U (a (a Et Et) pQD)))))) (N (U (V (U (m (b pQE pQE) (t pQF pQF))))))) (N (U (V (U (m (a (a (c pQG pQG) (f a7 (d a7 a7))) (c pQI pQI)) (f (e (a (e aK (a hH bQ)) a7) (e a7 Ki)) (b pQJ pQJ)))))))) (N (U (V (U rgH))))) (N (U (V (U (B 13 pQU pQU)))))) (N (U (V (U pRC))))) (N (U (V (U pRS))))
lemma i7:Aug 1 3 13 0 18 7 0:=matrix_leaf (by decide)
lemma rgJ:Aug 1 6 7 0 14 0 4:=matrix_leaf (by decide)
lemma Ev:Aug 1 5 7 0 20 3 0:=matrix_leaf (by decide)
abbrev pRT:=b Ev (b Ev Ev)
abbrev pRU:=i (f i7 (f i7 (f i7 (f i7 (d i7 nY))))) (h (B 2 rgJ (s i3 i3)) (O 0 cI pRT))
abbrev pRV:=B 2 pRU pRU
lemma qJ:Aug 1 5 13 0 39 0 2:=matrix_leaf (by decide)
lemma pRW:Aug 1 5 6 0 18 0 2:=matrix_leaf (by decide)
abbrev pRX:=b pRW pRW
abbrev pRY:=s oR oR
abbrev pRZ:=u vP pRY
lemma Ew:Aug 1 5 26 0 65 13 0:=matrix_leaf (by decide)
abbrev pR0:=b Ew Ew
lemma Sh:Aug 1 6 13 0 54 4 0:=matrix_leaf (by decide)
abbrev pR1:=b Sh Sh
abbrev pR2:=c eD pR1
lemma pR3:Aug 1 5 26 0 55 15 0:=matrix_leaf (by decide)
abbrev pR4:=b pR3 pR3
abbrev pR5:=b pR4 pR4
abbrev pR6:=w (D 4 pRV pRV) (u (f (i (b qJ qJ) (i pRX pRZ)) (d Ew (b pR0 pR0))) (b (e pR2 pR2) (d pR5 pR5)))
lemma Si:Aug 1 6 51 0 252 9 0:=matrix_leaf (by decide)
abbrev pR7:=a aE aS
lemma rgK:Aug 1 4 51 0 51 0 3:=matrix_leaf (by decide)
abbrev pR8:=f fO a1
abbrev xJ:=e dS pR8
abbrev Sj:=b nF nF
abbrev Sk:=q nF CW
abbrev Sl:=a (O 3 Sj Sk) (b j9 j9)
abbrev Ex:=e fS iZ
lemma rgL:Aug 1 4 13 0 0 13 0:=matrix_leaf (by decide)
lemma rgM:Aug 1 4 13 0 0 0 4:=matrix_leaf (by decide)
abbrev Sm:=b rgL rgM
abbrev xK:=e aF pA
abbrev pR9:=s xK xK
abbrev pSA:=i (e CZ Ex) (i Sm pR9)
lemma rgN:Aug 1 5 25 0 100 5 0:=matrix_leaf (by decide)
lemma Sn:Aug 1 5 25 0 100 0 1:=matrix_leaf (by decide)
lemma rgO:Aug 1 5 10 0 40 2 0:=matrix_leaf (by decide)
lemma xL:Aug 1 5 5 0 20 0 1:=matrix_leaf (by decide)
abbrev pSB:=b xL xL
abbrev xM:=b xL pSB
abbrev pSC:=b rgO (a xM xM)
abbrev pSD:=o e3 pSC
lemma xN:Aug 1 3 13 0 21 6 0:=matrix_leaf (by decide)
abbrev So:=b xN xN
abbrev pSE:=d xN So
abbrev Ey:=d pSE pSE
abbrev pSF:=v Ey (k i7 pFC)
lemma pSG:Aug 1 12 13 0 84 6 0:=matrix_leaf (by decide)
lemma Sp:Aug 1 6 13 0 42 6 0:=matrix_leaf (by decide)
abbrev Sq:=b Sp Sp
abbrev pSH:=f eZ Dn
abbrev pSI:=n pRZ pSH
abbrev pSJ:=F 2 Sq pSI
abbrev pSK:=G 2 (b pSG pSG) pSJ
lemma Sr:Aug 1 13 13 0 91 0 6:=matrix_leaf (by decide)
abbrev pSL:=b Sr Sr
abbrev pSM:=i pSL pSJ
lemma Ss:Aug 1 12 26 0 180 11 0:=matrix_leaf (by decide)
abbrev Ez:=b Ss Ss
lemma St:Aug 1 3 26 0 45 11 0:=matrix_leaf (by decide)
abbrev EA:=b St St
abbrev pSN:=d nY nY
abbrev Su:=b pDY vO
lemma pSO:Aug 1 3 26 0 33 15 0:=matrix_leaf (by decide)
abbrev pSP:=b pSO pSO
abbrev pSQ:=f (a (e aT Su) gX) (d pSP pSP)
lemma Sv:Aug 1 6 26 0 66 15 0:=matrix_leaf (by decide)
lemma Sw:Aug 1 7 26 0 105 11 0:=matrix_leaf (by decide)
abbrev pSR:=j (s pSQ pSQ) (c (l Sv (c MY pQN)) (b Sw (b Sw Sw)))
abbrev pSS:=o eW c0
abbrev pST:=a DO p9
lemma Sx:Aug 1 7 25 0 100 0 3:=matrix_leaf (by decide)
lemma pSU:Aug 1 3 26 0 12 22 0:=matrix_leaf (by decide)
abbrev mA:=d aY aY
abbrev pSV:=k pyL (k pSU (a (g mA wI) (d oU oU)))
lemma Sy:Aug 1 13 25 0 200 0 5:=matrix_leaf (by decide)
abbrev pSW:=X 3 0 0 b0 (V aE)
abbrev Sz:=a pSW pSW
abbrev pSX:=a Sz DP
abbrev pSY:=d pSX pSX
abbrev pSZ:=a s6 gU
abbrev SA:=m Ez (m uX (m EA (e pSZ pSZ)))
abbrev dX:=b p7 p7
abbrev pS0:=n b8 dX
lemma pS1:Aug 1 6 8 0 40 0 1:=matrix_leaf (by decide)
abbrev SB:=c c2 (c k1 k1)
lemma EB:Aug 1 13 26 0 195 11 0:=matrix_leaf (by decide)
abbrev pS2:=b EB EB
abbrev pS3:=e qG (e aC (a fU cJ))
lemma pS4:Aug 1 2 26 0 48 2 0:=matrix_leaf (by decide)
abbrev pS5:=a xF (d pS4 pS4)
abbrev pS6:=a cQ (a b7 oD)
lemma rgP:Aug 1 2 26 0 0 0 2:=matrix_leaf (by decide)
abbrev pS7:=f pKS (f rgP nR)
abbrev pS8:=c (s pS3 pS3) (f pS5 (a pS6 pS7))
abbrev pS9:=A 4 (F 1 SA (c (a (c (e bZ pS0) (h (b pS1 pS1) kF)) SB) pS2)) (m pS8 pS8)
abbrev SC:=a pzU cY
lemma pTA:Aug 1 3 26 0 42 12 0:=matrix_leaf (by decide)
abbrev pTB:=h eE wB
abbrev i8:=h bU bU
abbrev xO:=f eZ i8
abbrev pTC:=n pTB xO
lemma pTD:Aug 1 8 26 0 112 12 0:=matrix_leaf (by decide)
lemma xP:Aug 1 5 25 0 25 20 0:=matrix_leaf (by decide)
lemma rgQ:Aug 1 5 25 0 25 0 4:=matrix_leaf (by decide)
lemma pTE:Aug 1 8 25 0 120 10 0:=matrix_leaf (by decide)
abbrev pTF:=c (b xP rgQ) (b pTE pTE)
lemma pTG:Aug 1 12 13 0 108 4 0:=matrix_leaf (by decide)
abbrev SD:=b pTG pTG
abbrev pTH:=h BL fS
lemma EC:Aug 1 7 13 0 63 4 0:=matrix_leaf (by decide)
abbrev SE:=b EC EC
abbrev pTI:=h (e nG pTH) SE
abbrev pTJ:=G 2 (b SD SD) (B 1 pTI pTI)
abbrev ED:=a eD hL
abbrev SF:=e a7 ED
lemma pTK:Aug 1 4 51 0 164 10 0:=matrix_leaf (by decide)
lemma rgR:Aug 1 2 51 0 20 41 0:=matrix_leaf (by decide)
abbrev dD:=z aF bQ
abbrev mB:=z dD dD
abbrev pTL:=a aC s3
abbrev pTM:=c mB mB
abbrev SG:=e aK xK
lemma pTN:Aug 1 5 51 0 205 10 0:=matrix_leaf (by decide)
abbrev pTO:=m (m (f SF (b pTK pTK)) (u rgR (u (a (T 0 a8 dD) mB) (t SF SF)))) (m (a (c pTL pTL) (c mB pTM)) (f (e SG ED) (b pTN pTN)))
abbrev pTP:=A 10 (F 4 (b (m (c (c SC (b pTA pTA)) pQ9) (c (e pTC pTC) (b pTD pTD))) (h pTF pTF)) (F 2 pTJ pTJ)) (x pTO pTO)
abbrev pTQ:=k (b Qj gR) pK9
abbrev pTR:=i a1 o0
abbrev pTS:=k wP (d (e pTR Ei) QN)
abbrev qK:=h l1 l1
lemma pTT:Aug 1 7 26 0 56 18 0:=matrix_leaf (by decide)
abbrev SH:=e bZ Dx
abbrev pTU:=f SH (b Sq Sq)
abbrev pTV:=B 9 qK (m (B 7 pTT (B 7 pTT (A 7 (n cD PS) pRN))) (e pTU pTU))
abbrev pTW:=F 9 pTV pTV
abbrev pTX:=b Sv Sv
lemma pTY:Aug 1 9 26 0 81 17 0:=matrix_leaf (by decide)
lemma pTZ:Aug 1 15 26 0 165 15 0:=matrix_leaf (by decide)
abbrev pT0:=b pTZ pTZ
abbrev SI:=a nK a1
abbrev pT1:=e MX SI
abbrev EE:=d So So
abbrev SJ:=c EE EE
abbrev pT2:=c (c (l pSU pT1) (a EE EE)) (a SJ SJ)
abbrev pT3:=v pT2 pT2
abbrev pT4:=b qK qK
lemma qL:Aug 1 3 26 0 39 13 0:=matrix_leaf (by decide)
lemma rgS:Aug 1 4 26 0 26 0 3:=matrix_leaf (by decide)
abbrev SK:=a (a BC cN) Nc
abbrev pT5:=d qL nR
lemma SM:Aug 1 15 26 0 195 13 0:=matrix_leaf (by decide)
abbrev pT6:=a (O 1 vK D2) pI2
lemma pT7:Aug 1 9 13 0 54 7 0:=matrix_leaf (by decide)
abbrev pT8:=b pT7 pT7
abbrev xQ:=h (t pT6 pT6) (b pT8 pT8)
abbrev pT9:=B 4 qK (F 2 xQ xQ)
lemma rgT:Aug 1 6 13 0 12 11 0:=matrix_leaf (by decide)
abbrev pUA:=v aY e2
abbrev pUB:=g gN pUA
abbrev pUC:=h (k xN (l rgT pUB)) SJ
lemma rgU:Aug 1 13 30 0 180 0 7:=matrix_leaf (by decide)
lemma qM:Aug 1 5 15 0 45 6 0:=matrix_leaf (by decide)
lemma SN:Aug 1 5 15 0 45 0 2:=matrix_leaf (by decide)
abbrev pUD:=f BI (b qM SN)
abbrev i9:=n AU bU
lemma rgV:Aug 1 4 8 0 0 8 0:=matrix_leaf (by decide)
lemma rgW:Aug 1 4 8 0 0 0 4:=matrix_leaf (by decide)
abbrev xR:=b rgV rgW
abbrev pUE:=o sZ hN
abbrev pUF:=a (d pUE pUE) (o NQ pBI)
abbrev pUG:=c (d (a i9 xR) pUF) (d (d bD vD) pUF)
abbrev pUH:=F 1 pUG pUG
abbrev pUI:=a (f e8 uS) iJ
abbrev SO:=d pUI pUI
abbrev pUJ:=g dS (G 3 CJ o5)
lemma SP:Aug 1 4 4 0 8 0 2:=matrix_leaf (by decide)
abbrev jA:=b SP Cv
abbrev pUK:=c Q8 Q8
lemma rgX:Aug 1 3 15 0 9 12 0:=matrix_leaf (by decide)
abbrev qN:=Y 3 0 0 (U (V b0)) (U c8)
abbrev xS:=d nW gJ
abbrev EF:=o dQ xS
abbrev qO:=e (i qN pMB) EF
abbrev pUL:=q rgX qO
abbrev SQ:=d bE bE
lemma SR:Aug 1 7 13 0 52 0 3:=matrix_leaf (by decide)
abbrev EG:=b SR (b SR SR)
lemma xT:Aug 1 3 13 0 12 9 0:=matrix_leaf (by decide)
abbrev pUM:=B 6 (v (c SO SO) (j SO (l (f iY wE) (k (a c7 (a cE cE)) (d pUJ (a (n iI jA) (a jA jA))))))) (v (l (c pUK pUK) (c (d pUL SQ) (b vB vB))) (O 3 (b EG EG) (q EG (b (k xT (k xT (k xT (q xT (l xT M3))))) EG))))
lemma xU:Aug 1 7 13 0 49 6 0:=matrix_leaf (by decide)
abbrev EH:=b xU xU
abbrev pUN:=b xU EH
abbrev SS:=o j8 dX
abbrev pUO:=d SS SS
abbrev EI:=W pKV pUO
lemma EJ:Aug 1 13 15 0 90 0 7:=matrix_leaf (by decide)
abbrev pUP:=b EJ (b EJ EJ)
lemma jB:Aug 1 3 15 0 21 8 0:=matrix_leaf (by decide)
abbrev xV:=d jB v1
abbrev pUQ:=q (B 2 l1 xQ) (b (j (d xV xV) (k xV (l Db DI))) (b l1 l1))
abbrev pUR:=F 21 (F 9 pUM pUM) (C 10 (D 7 (B 4 pMQ (i xQ xQ)) (a (F 7 (d xU (b pUN pUN)) (d (F 7 EI (B 7 Dv (E 4 pPR (D 2 C3 C3)))) (b xU (n nX pI3)))) (b EJ (b pUP pUP)))) (A 5 pUQ pUQ))
abbrev pUS:=c (i Cw (s iA iA)) R7
abbrev pUT:=w pQ1 (i pUS pUS)
abbrev pUU:=B 6 pUT pUT
lemma rgY:Aug 1 12 26 0 156 13 0:=matrix_leaf (by decide)
abbrev EK:=G 1 nG (h fU Ko)
abbrev pUV:=s EK EK
lemma rgZ:Aug 1 6 26 0 78 13 0:=matrix_leaf (by decide)
abbrev xW:=d l4 l4
lemma SU:Aug 1 7 7 0 42 0 1:=matrix_leaf (by decide)
abbrev pUW:=n sY BN
lemma pUX:Aug 1 12 13 0 117 0 3:=matrix_leaf (by decide)
abbrev pUY:=a PS DZ
abbrev pUZ:=h (a (c pUW pUW) (b pUX pUX)) (c pUY pUY)
abbrev pU0:=x pUZ pSR
abbrev pU1:=c oV oV
abbrev pU2:=T 1 d8 (a KT u1)
abbrev SV:=f d1 aP
abbrev pU3:=E 1 vJ vZ
abbrev pU4:=v (a pU1 SD) (j (a oV pR1) (s (s pU2 pU2) (e SV (e bJ pU3))))
abbrev pU5:=l pU4 pU4
abbrev pU6:=A 23 (B 12 pUU pUU) (G 12 (x (m (B 4 rgY (i pUV pUV)) (c (B 2 rgZ (e EK EK)) (a (h xW (b RU pPZ)) (h xW (X 42 0 0 (V SU) (b SU SU)))))) pU0) (B 6 pU5 pU5))
abbrev pU7:=x pUZ pU0
abbrev SW:=b EH EH
lemma pU8:Aug 1 13 14 0 98 0 6:=matrix_leaf (by decide)
abbrev pU9:=b pU8 pU8
abbrev pVA:=n (c (t SH SH) SW) (b pU9 pU9)
lemma pVB:Aug 1 13 15 0 105 0 6:=matrix_leaf (by decide)
abbrev pVC:=b pVB pVB
abbrev pVD:=b pVC pVC
abbrev pVE:=e (B 2 pVA pVA) (n (d (f (a BL wU) Ey) (d SW SW)) (b pVD pVD))
abbrev pVF:=a tH p9
lemma rg0:Aug 1 6 26 0 72 14 0:=matrix_leaf (by decide)
lemma pVG:Aug 1 6 28 0 84 0 3:=matrix_leaf (by decide)
abbrev pVH:=a Os (b pVG pVG)
abbrev pVI:=d (g (d pVF pVF) (l rg0 (a (a t6 eT) AL))) (b pVH pVH)
lemma SX:Aug 1 2 51 0 30 36 0:=matrix_leaf (by decide)
abbrev SY:=d hP hP
abbrev pVJ:=n d5 SY
abbrev xX:=e fS pVJ
lemma SZ:Aug 1 7 51 0 153 0 4:=matrix_leaf (by decide)
abbrev pVK:=b SZ SZ
abbrev pVL:=a kM aB
abbrev qP:=e aP pVL
lemma S0:Aug 1 3 51 0 30 41 0:=matrix_leaf (by decide)
lemma rg1:Aug 1 2 51 0 48 27 0:=matrix_leaf (by decide)
abbrev qQ:=a a8 eM
lemma pVM:Aug 1 7 51 0 204 0 3:=matrix_leaf (by decide)
abbrev pVN:=b pVM pVM
lemma S1:Aug 1 4 6 1 15 0 0:=matrix_leaf (by decide)
abbrev pVO:=b fC fC
abbrev EL:=d pVO pVO
abbrev pVP:=c (e N5 (e Pz (o S1 (f wL EL)))) (a qD (n EI (f (n vK gU) pSC)))
abbrev pVQ:=n lT n8
abbrev S2:=a hH aF
lemma pVR:Aug 1 13 14 0 112 0 5:=matrix_leaf (by decide)
abbrev pVS:=h (G 1 (c pVQ pVQ) (h (f S2 BO) (c BO BO))) (h (h c2 pU1) (b pVR pVR))
abbrev pVT:=G 2 (F 1 pVP pVP) (B 1 pVS pVS)
abbrev pVU:=A 20 (B 10 (F 5 pU7 pU7) (C 5 pVE pVE)) (B 8 (r (q pVI (d (k SX (k SX (k SX (i (e gH xX) (e xX xX))))) (b SZ (b pVK pVK)))) (q pVI (d (f (i qP pAO) (f S0 (d (b S0 S0) (f rg1 (a KR qQ))))) (b pVN pVN)))) (B 4 pVT pVT))
abbrev pVV:=a pvY wU
abbrev pVW:=b f9 (b f9 f9)
abbrev pVX:=d (s pVV pVV) (d pVW pVW)
abbrev pVY:=D 2 pVX pVX
lemma S3:Aug 1 6 14 0 42 0 3:=matrix_leaf (by decide)
lemma S4:Aug 1 6 14 0 42 7 0:=matrix_leaf (by decide)
abbrev pVZ:=a NY (d vR vR)
abbrev S5:=l Sp pVZ
abbrev pV0:=D 6 (b xG (b xG (a (a oC oC) (b S3 S4)))) (g S5 S5)
lemma rg2:Aug 1 2 13 0 8 9 0:=matrix_leaf (by decide)
abbrev pV1:=E 1 rg2 xX
lemma S6:Aug 1 5 13 0 45 4 0:=matrix_leaf (by decide)
abbrev pV2:=b S6 S6
lemma S7:Aug 1 5 8 0 24 0 2:=matrix_leaf (by decide)
lemma pV3:Aug 1 8 26 0 104 13 0:=matrix_leaf (by decide)
abbrev pV4:=e eN Er
abbrev pV5:=s pV4 pV4
abbrev pV6:=d Sc Sc
abbrev S8:=g hZ pUA
abbrev pV7:=a oT qI
lemma pV8:Aug 1 5 26 0 100 6 0:=matrix_leaf (by decide)
abbrev pV9:=s (g S8 S8) (f pV7 (b pV8 pV8))
abbrev pWA:=B 7 pV9 pV9
lemma rg3:Aug 1 4 26 0 16 22 0:=matrix_leaf (by decide)
abbrev EM:=W aE c8
abbrev xY:=O 0 iC EM
abbrev xZ:=e v6 v6
lemma qR:Aug 1 3 4 1 6 0 0:=matrix_leaf (by decide)
abbrev qS:=d gJ aZ
abbrev pWB:=j (b Ez Ez) (j (b uX uX) (k (d EA EA) (l rg3 (e (i xY xZ) (e l9 (o qR qS))))))
abbrev pWC:=l pWB pWB
abbrev pWD:=L 12 (D 33 (D 12 (A 4 pVY pVY) (D 6 pV0 pV0)) (D 28 (E 4 (a (d pV1 (d S6 (b pV2 pV2))) (o (W b2 h0) (f S7 (d D7 D7)))) (b (B 4 pV3 (i pV5 pV5)) (c pV6 pV6))) (B 14 pWA pWA))) (B 6 pWC pWC)
lemma S9:Aug 1 7 26 0 77 15 0:=matrix_leaf (by decide)
abbrev Ta:=b S9 (b S9 S9)
abbrev Tb:=b Ta Ta
abbrev EN:=b dM dM
abbrev Tc:=t eE eE
abbrev pWE:=O 7 cX (O 4 Rx (D 2 Tc Tc))
abbrev pWF:=E 7 Tb (D 7 Ta (A 7 (b Sg Sg) (G 7 EN pWE)))
abbrev pWG:=B 2 SA SA
abbrev pWH:=b EB pS2
abbrev x0:=f cU lJ
abbrev pWI:=b D9 D9
lemma EO:Aug 1 5 13 0 25 8 0:=matrix_leaf (by decide)
abbrev pWJ:=b EO EO
abbrev pWK:=b (a x0 pWI) pWJ
lemma pWL:Aug 1 6 8 0 32 0 2:=matrix_leaf (by decide)
abbrev pWM:=h (b pWL pWL) kF
abbrev pWN:=h pWK (b pWM pWM)
abbrev pWO:=B 1 pWN pWN
abbrev pWP:=i pWO pWO
lemma Td:Aug 1 3 5 0 15 0 0:=matrix_leaf (by decide)
abbrev qT:=Z 0 0 0 (U (V (U tG))) (d Td (b Td Td))
abbrev pWQ:=W qT qT
abbrev jC:=d gE gE
abbrev pWR:=g pWQ (O 0 QD jC)
lemma EP:Aug 1 5 6 0 5 5 0:=matrix_leaf (by decide)
abbrev pWS:=b EP (b EP EP)
abbrev pWT:=h pWS pWS
abbrev pWU:=o dM (W EN EN)
abbrev pWV:=h (q pWR pWR) (O 0 (d pWT pWT) pWU)
abbrev Te:=X 3 0 3 Di (V DU)
lemma Tf:Aug 1 3 16 0 27 7 0:=matrix_leaf (by decide)
abbrev pWW:=d Tf (b Tf Tf)
lemma pWX:Aug 1 4 4 0 0 0 4:=matrix_leaf (by decide)
abbrev pWY:=X 0 0 0 pWX (V pWX)
abbrev pWZ:=a gL pWY
abbrev Tg:=n Op dX
abbrev Th:=b (O 0 oH t9) AN
lemma Ti:Aug 1 4 7 1 18 0 0:=matrix_leaf (by decide)
abbrev jD:=X 12 0 0 (V p7) dX
abbrev pW0:=E 1 Ti (d Ti (O 0 EM jD))
abbrev pW1:=b EC (b SE SE)
abbrev Tj:=d gE qT
abbrev pW2:=G 3 uB (O 0 dL Tj)
abbrev fF:=d iL o7
abbrev mC:=a fF fF
abbrev pW3:=d mC mC
abbrev pW4:=d pW3 pW3
abbrev pW5:=h (q pW2 pW2) (O 0 pW4 pWU)
abbrev pW6:=L 3 Ea Ea
lemma Tk:Aug 1 5 13 0 20 9 0:=matrix_leaf (by decide)
abbrev pW7:=b Tk (b Tk Tk)
abbrev pW8:=c pW7 pW7
abbrev pW9:=b KZ fZ
abbrev mD:=W jD jD
abbrev pXA:=G 2 (O 0 wL (W pW9 pW9)) (O 1 Ti (O 0 (o qR xY) mD))
lemma pXB:Aug 1 4 8 0 4 7 0:=matrix_leaf (by decide)
abbrev Tl:=d aI oK
abbrev pXC:=d pXB (b pXB (o iH Tl))
lemma Tm:Aug 1 8 9 0 27 0 5:=matrix_leaf (by decide)
abbrev pXD:=b Tm Tm
abbrev Tn:=b Tm (b pXD pXD)
lemma x1:Aug 1 6 8 0 24 0 3:=matrix_leaf (by decide)
abbrev pXE:=f xN p9
abbrev pXF:=d S5 (d pXE pXE)
abbrev To:=z bB dW
abbrev pXG:=z To M2
lemma pXH:Aug 1 2 7 0 12 1 0:=matrix_leaf (by decide)
abbrev pXI:=a cP (d pXH pXH)
abbrev pXJ:=c pXI pXI
abbrev pXK:=b (h BG (f vJ o8)) (c pXJ pXJ)
abbrev pXL:=B 6 (f MY (c pXG pXG)) (g pXK pXK)
abbrev pXM:=B 18 (r (q (g (a (l kV NY) Th) (g Th (l x1 (l x1 OW)))) (l xG (a pVZ (d p9 p9)))) (g pXF pXF)) (C 9 pXL pXL)
abbrev pXN:=C 276 (D 40 pVU pVU) (A 146 (L 65 pWD pWD) (D 116 (G 15 (B 8 (C 7 (d Tb Tb) pWF) (B 4 pWG pWG)) (B 8 (h pWF (b EB (b pWH pWH))) (w pWP pWP))) (G 66 (L 25 (O 13 (B 6 pWV pWV) (B 7 (j (a (W Te Em) (W Em Em)) (q (d pWW pWW) (a (D 2 pWZ (d Tg AJ)) (o n5 Th)))) (O 0 (B 7 EC (H 4 (q DB (k e8 (q e8 (l e8 nQ)))) (L 2 pW0 pW0))) (d pW1 pW1)))) (O 13 (B 6 pW5 pW5) (B 7 (h (D 6 Sh (o pW6 (W k6 k6))) (b pW8 pW8)) (v (D 2 pXA pXA) (b (k dD S8) (o pXC Tn)))))) (D 33 pXM pXM))))
abbrev rg4:=K 712 (K 330 (K 156 rgI (N (U (V (D 69 (B 34 (A 29 (F 12 pR6 pR6) (C 14 (B 12 (j (b Si (b Si Si)) (k (d pzA (a pR7 JQ)) (l rgK (i (e gH xJ) (e xJ xJ))))) (j (A 6 (g (b Cw Cw) Sl) (g Sl Sl)) (f pSA (a (b rgN (b Sn (b Sn Sn))) (a pSD pSD))))) (A 7 (B 4 (G 3 (c Ey Ey) pSF) (B 2 pSK pSK)) (B 4 (a pSF (b Sr pSL)) (B 2 pSM pSM))))) pRC) (B 38 (B 14 (A 9 (F 5 (j (b Ss Ez) (j (b Nt uX) (k (d St EA) (a (g o2 Dp) pSN)))) pSR) (j (j (g (d (a (a pSS pSS) M4) pST) (a (g u9 RH) K3)) (g (b Sx (b Sx Sx)) pSV)) (g (b Sy (b Sy Sy)) (j (a pSY pSY) pSV)))) (B 7 pS9 pS9)) (B 19 pTP pTP))))))) (N (U (V (C 159 (A 78 (L 45 (B 9 (B 18 (C 9 (A 6 pTQ pTQ) (E 6 (b (l Pt (j pJU pJ3)) (a RM RM)) (l pTS pTS))) pTW) (B 6 (l (h qK qK) (h (j (b pTX pTX) (l pTY (l pTY pRJ))) (b pT0 pT0))) (b pT3 (h pT4 pT4)))) (B 21 (B 18 (B 6 (h (c (f qL (f qL (b rgS (c SK SK)))) (f (b qL qL) (f qL (c pT5 pT5)))) (b SM (b SM SM))) pT3) pTW) (B 13 (F 4 pT9 pT9) (B 4 (j (g pUC pUC) (l rgU (j (a pUD pUD) (c NV (d wN wN))))) (F 2 pUH pUH))))) (B 39 pUR pUR)) (D 94 pRS (B 47 pU6 pU6))))))) (N (U (F 356 pXN pXN)))
abbrev pXO:=a iH OQ
abbrev pXP:=d pXO pXO
abbrev pXQ:=h (k tR (h (f K1 bB) CH)) (c pXP pXP)
abbrev x2:=a h8 oJ
lemma rg5:Aug 1 3 15 0 12 11 0:=matrix_leaf (by decide)
abbrev Tp:=c (c x2 x2) (f rg5 (a oP QC))
abbrev Tq:=a (T 0 k3 k3) BY
abbrev Tr:=f (i OZ (e vX vY)) (a lK (a e7 Tq))
abbrev pXR:=a cJ aO
abbrev Ts:=k (a c9 (a bD pXR)) Tr
abbrev pXS:=f iS Ec
abbrev pXT:=g (a pXQ Tp) (g DK (c pXS (a Rm Rm)))
abbrev x3:=t OX b8
abbrev pXU:=T 1 x3 x3
abbrev jE:=z cO cO
abbrev pXV:=b N7 gK
abbrev pXW:=n (h jE l9) (f a9 pXV)
abbrev pXX:=c (c (z (i PF pXU) CC) (a x2 x2)) (a pXW pXW)
abbrev Tt:=f bD e7
abbrev pXY:=g (a Tt Tt) (g Tt pXS)
abbrev pXZ:=a gT gC
abbrev pX0:=j Tr (g OA (g OC (f pXZ (c Tq Tq))))
abbrev pX1:=C 24 (A 12 (A 6 (a (a pXQ DK) (a Tp Tp)) (j Tr Ts)) (A 6 pXT pXT)) (A 12 (A 6 (g pXX pXX) (j pXY (g OA (g OC (f iS (c Ec Ec)))))) (A 6 pX0 pX0))
abbrev pX2:=C 45 pX1 pX1
abbrev pX3:=d dW dW
abbrev pX4:=d pX3 pX3
lemma pX5:Aug 1 6 6 0 24 0 2:=matrix_leaf (by decide)
abbrev EQ:=f dL oM
abbrev pX6:=l pX5 EQ
abbrev pX7:=W f2 f2
abbrev pX8:=Z 21 3 0 (U (V (U pX6))) (V (U pX7))
abbrev pX9:=d e7 e7
abbrev x4:=d pX9 pX9
abbrev ER:=a (T 3 pX4 pX8) x4
abbrev pYA:=m lS (s lS lS)
abbrev pYB:=h wV wV
abbrev pYC:=a pYB pYB
abbrev pYD:=b pYC pYC
abbrev Tu:=g x4 (d pYA pYD)
abbrev pYE:=g ER Tu
abbrev Tv:=e (a wN wN) (e lU (e bK lS))
abbrev pYF:=d (i (a (a Ei bD) c9) (e OZ (e bD qB))) (a (a c9 c9) D1)
lemma rg6:Aug 1 6 13 0 48 5 0:=matrix_leaf (by decide)
abbrev Tw:=d eO eO
abbrev pYG:=a d6 vR
abbrev pYH:=f s8 DO
abbrev pYI:=o lI pYH
abbrev pYJ:=d pYI pYI
abbrev pYK:=h (k rg6 (d (n CW Tw) (d pYG pYG))) (d pYJ pYJ)
abbrev pYL:=g pYK pYK
abbrev Tx:=Z 21 3 0 (U (V (U EQ))) (V (U CK))
abbrev pYM:=g (b CH CH) (H 3 CK Tx)
abbrev pYN:=a c3 c3
abbrev pYO:=a M4 pYN
abbrev pYP:=d pYO pYO
abbrev pYQ:=k (a c9 (a w8 aS)) pXY
abbrev pYR:=d xW xW
abbrev ES:=g (a (g pYR (d pGH pxU)) x4) Tu
abbrev Ty:=c (e (e (a (a i3 aB) bE) pNT) (e c9 Rv)) (a (a c9 pPH) (a i4 (a fB eL)))
abbrev pYS:=r ES (l Ts Ts)
abbrev pYT:=A 45 (C 24 (C 9 (A 6 (g ER ER) pYE) (D 6 (u Tv (t Tv Tv)) (q pYF pYF))) (A 12 (A 6 pYL pYL) (r (a (g pYM pYM) (d pYP pYP)) (l pYQ pYQ)))) (C 24 (C 9 (A 6 ES ES) (B 6 Ty (l Ty Ty))) (A 12 pYS pYS))
lemma rg7:Aug 1 6 243 0 426 172 0:=matrix_leaf (by decide)
abbrev pYU:=d BM BM
abbrev pYV:=A 12 (A 6 (g ER (a (g pX4 (Z 21 3 0 (U (V (U pX6))) (V (U (d pYU pYU))))) x4)) pYE) (A 6 (g (a (g pYR pX8) x4) Tu) ES)
abbrev pYW:=E 48 rg7 (C 24 pYV pYV)
abbrev pYX:=C 186 (B 90 pX2 pX2) (C 96 pYT (C 48 pYW pYW))
lemma rg8:Aug 1 3 60 0 120 0 1:=matrix_leaf (by decide)
lemma rg9:Aug 1 3 60 0 120 20 0:=matrix_leaf (by decide)
lemma rhA:Aug 1 3 30 0 60 0 1:=matrix_leaf (by decide)
lemma rhB:Aug 1 3 30 0 60 10 0:=matrix_leaf (by decide)
abbrev Tz:=b rhA rhB
abbrev pYY:=a t7 t7
lemma TA:Aug 1 2 16 0 10 11 0:=matrix_leaf (by decide)
lemma rhC:Aug 1 2 16 0 8 12 0:=matrix_leaf (by decide)
abbrev pYZ:=d rhC pFE
abbrev TB:=e (a (b rg8 rg9) (a Tz (a w1 pYY))) (a (e Tz (e f6 (t TA pNA))) (a Tz (a f6 pYZ)))
abbrev pY0:=t TB TB
abbrev pY1:=a pW (d n7 vT)
lemma TC:Aug 1 3 31 0 62 0 1:=matrix_leaf (by decide)
lemma rhD:Aug 1 3 122 0 18 116 0:=matrix_leaf (by decide)
lemma rhE:Aug 1 3 31 0 0 0 3:=matrix_leaf (by decide)
lemma rhF:Aug 1 3 31 0 0 31 0:=matrix_leaf (by decide)
abbrev pY2:=g (a (a pY1 pY1) (a (a RB RB) (d TC (b TC TC)))) (l rhD (e (i pR pOX) (a pO2 (b rhE rhF))))
lemma rhG:Aug 1 9 30 0 9 29 0:=matrix_leaf (by decide)
lemma rhH:Aug 1 9 17 0 0 0 9:=matrix_leaf (by decide)
lemma rhI:Aug 1 9 17 0 0 17 0:=matrix_leaf (by decide)
abbrev TD:=b rhG (a (n bM (h bL Ek)) (b rhH rhI))
lemma TE:Aug 1 9 9 0 0 0 9:=matrix_leaf (by decide)
abbrev pY3:=h pPM (b TE (X 0 0 0 (V TE) TE))
abbrev pY4:=g (a pY3 pY3) RG
abbrev TF:=C 15 (j pY0 (u TB pY0)) (C 9 (j pY2 pY2) (A 6 (g (a TD TD) (g TD RG)) (g pY4 pY4)))
abbrev TG:=B 110 (B 20 TF TF) (B 90 TF pYT)
lemma TH:Aug 1 7 15 0 60 0 3:=matrix_leaf (by decide)
abbrev TI:=b TH (b TH TH)
abbrev TJ:=a TI TI
lemma rhJ:Aug 1 3 16 0 12 12 0:=matrix_leaf (by decide)
lemma rhK:Aug 1 3 60 0 0 0 3:=matrix_leaf (by decide)
lemma rhL:Aug 1 3 60 0 0 60 0:=matrix_leaf (by decide)
abbrev pY5:=b rhK rhL
abbrev pY6:=d pY5 pY5
abbrev pY7:=d pR pR
lemma TK:Aug 1 3 15 0 24 7 0:=matrix_leaf (by decide)
abbrev pY8:=d TK (b TK TK)
lemma pY9:Aug 1 9 15 0 54 9 0:=matrix_leaf (by decide)
abbrev pZA:=g gU (a (O 3 j7 fM) bU)
abbrev x5:=b qM qM
abbrev ET:=l pY9 (c pZA x5)
abbrev pZB:=v (d pY8 pY8) ET
lemma TL:Aug 1 15 15 0 120 0 7:=matrix_leaf (by decide)
abbrev EU:=b TL (b TL TL)
lemma x6:Aug 1 5 9 0 30 3 0:=matrix_leaf (by decide)
abbrev TM:=b x6 x6
lemma x7:Aug 1 3 8 0 9 5 0:=matrix_leaf (by decide)
abbrev pZC:=b lV lV
abbrev pZD:=d pZC pZC
lemma pZE:Aug 1 3 8 0 12 4 0:=matrix_leaf (by decide)
lemma rhM:Aug 1 3 8 0 6 6 0:=matrix_leaf (by decide)
abbrev TN:=l rhM gT
abbrev TO:=c BE BE
abbrev x8:=h TO TO
lemma pZF:Aug 1 4 62 0 124 0 2:=matrix_leaf (by decide)
lemma pZG:Aug 1 8 62 0 248 0 4:=matrix_leaf (by decide)
abbrev x9:=d cS pN
abbrev EV:=f cS x9
abbrev pZH:=k oA OD
abbrev EW:=d cS cS
abbrev pZI:=c pZH EW
abbrev pZJ:=c EW EW
abbrev pZK:=h EV pZJ
abbrev TP:=a (v EV pZI) pZK
abbrev TQ:=n kS x8
abbrev pZL:=a (n OV (n cS x8)) (a TQ TQ)
lemma rhN:Aug 1 3 122 0 180 62 0:=matrix_leaf (by decide)
lemma rhO:Aug 1 4 122 0 240 62 0:=matrix_leaf (by decide)
lemma pZM:Aug 1 4 16 0 32 0 2:=matrix_leaf (by decide)
abbrev TR:=b pZM pZM
lemma pZN:Aug 1 4 32 0 64 0 2:=matrix_leaf (by decide)
abbrev pZO:=b pZN pZN
abbrev TS:=a (a (a Tc pQ) TR) pZO
lemma rhP:Aug 1 4 61 0 120 31 0:=matrix_leaf (by decide)
abbrev pZP:=B 2 rhP TS
abbrev pZQ:=m pZP pZP
abbrev pZR:=A 15 (B 12 (a (a (n (c CR TO) x8) (a x8 x8)) (c (c sP (b pZF pZF)) (b pZG pZG))) (A 6 (g TP TP) (g TP (g pZK (h pZI pZJ))))) (B 15 (a pZL pZL) (C 8 (E 4 (q rhN (g pO1 (g bF (a pO0 aS)))) (B 4 rhO (i TS TS))) (A 4 pZQ pZQ)))
abbrev pZS:=B 60 (A 15 (j (g (a TJ TJ) (g TJ (g TI (f (l rhJ iS) O3)))) (g (c pY6 pY6) (g (c pY7 pY7) (g (c SQ SQ) (c (d iS De) O3))))) (A 6 (g (g pZB pZB) (g EU (v (n xW (f bT (b x6 TM))) ET))) (A 6 (a EU EU) (A 6 EU (j (a (k cJ (k x7 pB0)) (h pZD pZD)) (a (h (k pZE TN) (h wJ wJ)) (c pH pH))))))) (B 30 pZR pZR)
lemma rwG:Aug 53 193 243 5104 0 0 0:=(U (combine (by decide) (J 1225 rc7 (I 626 (I 336 (I 168 rdN (N Rn)) (N (B 168 Rn Rn))) (N (U (D 313 pQB pQB))))) (J 1344 rg4 (N (U (B 612 (B 366 pYX pYX) (C 312 (C 150 TG TG) (C 162 TG (D 81 pZS pZS)))))))))
lemma TT:Aug 1 27 27 0 324 0 15:=matrix_leaf (by decide)
lemma rhQ:Aug 1 27 28 0 252 0 18:=matrix_leaf (by decide)
lemma eP:Aug 1 2 27 0 27 0 1:=matrix_leaf (by decide)
abbrev TU:=a pRI cC
abbrev TV:=d iD iD
abbrev qU:=a c2 TV
abbrev pZT:=c qU qU
abbrev EX:=c qU pZT
abbrev EY:=B 9 rhQ (h (j (E 6 eP (j TU TU)) (c TU pZT)) (c qU (c EX EX)))
lemma TW:Aug 1 27 28 0 336 0 15:=matrix_leaf (by decide)
abbrev pZU:=a EY (b TW (b TW TW))
abbrev EZ:=A 27 (A 9 (A 9 (b TT (b TT TT)) EY) pZU) (A 9 (A 9 EY EY) pZU)
abbrev E0:=a pQY dT
lemma pZV:Aug 1 6 28 0 126 7 0:=matrix_leaf (by decide)
abbrev pZW:=b pZV pZV
lemma pZX:Aug 1 6 56 0 252 14 0:=matrix_leaf (by decide)
lemma pZY:Aug 1 6 112 0 504 28 0:=matrix_leaf (by decide)
abbrev E1:=a d4 bD
abbrev TX:=a aI aO
abbrev pZZ:=a vC a1
abbrev TY:=a pZZ aG
abbrev pZ0:=a aG cC
abbrev dE:=d Nd Nd
abbrev TZ:=a (f P1 dE) aG
abbrev pZ1:=a TZ pZ0
abbrev T0:=i (e (a E1 (a TX TX)) (a TY pZ0)) (e pZ1 pZ1)
abbrev T1:=a dU aJ
abbrev g0:=a T1 aH
abbrev pZ2:=a iT iT
abbrev dY:=z pyU bQ
abbrev qV:=a aH aH
abbrev yA:=z j5 bQ
abbrev pZ3:=a yA aH
abbrev pZ4:=e (e (T 0 g0 (a pZ2 pZ2)) (a (a dY aH) qV)) (a (a pZ3 qV) (a qV qV))
abbrev T2:=D 2 pZ4 pZ4
abbrev pZ5:=C 15 (r (a (a (a (f E0 (d E0 E0)) pZW) (b pZX pZX)) (b pZY pZY)) (j T0 T0)) (C 8 (w T0 T2) (w T2 T2))
abbrev E2:=B 45 pZ5 EZ
abbrev T3:=B 45 EZ EZ
lemma T4:Aug 1 3 27 0 36 15 0:=matrix_leaf (by decide)
lemma T5:Aug 1 3 27 0 45 12 0:=matrix_leaf (by decide)
lemma T6:Aug 1 7 27 0 77 16 0:=matrix_leaf (by decide)
abbrev pZ6:=c (e xK pB) (a (f tW kU) f7)
lemma rhR:Aug 1 6 14 0 28 0 4:=matrix_leaf (by decide)
abbrev pZ7:=b rhR pJF
abbrev pZ8:=f iD dE
abbrev pZ9:=z dW dW
abbrev E3:=f pZ8 pZ9
abbrev qW:=a cD cD
abbrev jF:=z oR bQ
abbrev yB:=s jF jF
abbrev E4:=m jF yB
lemma p0A:Aug 1 7 14 0 28 0 5:=matrix_leaf (by decide)
abbrev p0B:=B 7 (n (c pZ7 pZ7) (h E3 (c E3 E3))) (b (G 7 (c (f iD qW) pH1) (w E4 (m yB yB))) (h (c (c pDW aG) (b p0A p0A)) (b DF DF)))
abbrev p0C:=F 7 (E 4 (d (Y 36 0 0 (d T4 (a tX cS)) (U (d T5 (b T5 T5)))) (b EX EX)) (B 4 (b T6 (b T6 T6)) (B 2 pZ6 pZ6))) p0B
abbrev T7:=d nO oH
abbrev p0D:=d b1 T7
abbrev p0E:=d t3 f6
lemma T8:Aug 1 3 27 0 24 19 0:=matrix_leaf (by decide)
abbrev p0F:=k (a (a p0D p0D) p0E) (k T8 (S 1 (T 2 xS pD0) (e xS (Z 3 1 0 (U (V (U dQ))) xS))))
lemma p0G:Aug 1 2 27 0 18 18 0:=matrix_leaf (by decide)
lemma yC:Aug 1 3 27 0 27 18 0:=matrix_leaf (by decide)
lemma yD:Aug 1 3 27 0 27 0 2:=matrix_leaf (by decide)
abbrev p0H:=b yC yD
abbrev p0I:=f p0G p0H
abbrev p0J:=W p8 p8
lemma p0K:Aug 1 4 8 0 8 6 0:=matrix_leaf (by decide)
lemma p0L:Aug 1 3 4 0 12 0 0:=matrix_leaf (by decide)
abbrev p0M:=f p0I (a (n (b kP b2) p0J) (a l3 (d p0K (d (n cE (X 12 0 0 (V p7) p7)) (n (b p0L p0L) bX)))))
abbrev T9:=b (j p0F p0F) (c p0M p0M)
abbrev p0N:=n b2 D7
abbrev Ua:=t vJ Od
abbrev p0O:=O 0 bS jA
abbrev p0P:=e (f gX p0N) (c (e (b nW cV) (t pZE Ua)) (a p0O p0O))
lemma p0Q:Aug 1 6 7 0 30 2 0:=matrix_leaf (by decide)
lemma rhS:Aug 1 2 14 0 11 9 0:=matrix_leaf (by decide)
lemma p0R:Aug 1 13 14 0 84 0 7:=matrix_leaf (by decide)
lemma rhT:Aug 1 3 4 0 5 0 2:=matrix_leaf (by decide)
abbrev E5:=W f0 aX
abbrev p0S:=n u4 fZ
abbrev p0T:=a (d (H 1 iH (O 1 rhT E5)) (d p0S p0S)) (f QX Bc)
lemma rhU:Aug 1 3 27 0 51 10 0:=matrix_leaf (by decide)
lemma p0U:Aug 1 3 16 0 32 0 1:=matrix_leaf (by decide)
abbrev p0V:=b p0U p0U
abbrev p0W:=a wI (d c4 c4)
lemma p0X:Aug 1 7 27 0 91 14 0:=matrix_leaf (by decide)
abbrev p0Y:=b p0X p0X
abbrev p0Z:=d (k (d rhU (a (a NF OQ) p0V)) (g (d cY cY) p0W)) (b p0Y p0Y)
abbrev p00:=j p0Z p0Z
abbrev qX:=f eP qU
abbrev p01:=d yD qX
abbrev Ub:=a aV aB
abbrev Uc:=a oS bO
lemma yE:Aug 1 3 27 0 54 9 0:=matrix_leaf (by decide)
abbrev p02:=b yE yE
abbrev p03:=d yE p02
lemma rhV:Aug 1 7 27 0 63 18 0:=matrix_leaf (by decide)
abbrev p04:=b rhV (f g0 (f g0 E1))
lemma p05:Aug 1 5 14 0 25 9 0:=matrix_leaf (by decide)
abbrev Ud:=b p05 p05
abbrev p06:=i (b QG QG) (f (e Dx Dx) (b Ud Ud))
abbrev p07:=m p06 p06
lemma Ue:Aug 1 5 27 0 70 13 0:=matrix_leaf (by decide)
abbrev p08:=b Ue Ue
abbrev p09:=B 2 (a (c QE Bu) pV) (d (c (e fP jF) p02) (d Ue (b p08 p08)))
abbrev p1A:=F 4 p0B (m p09 p09)
abbrev Uf:=A 22 (B 11 (F 6 p00 p00) (B 8 (h (c (j p01 (d (g Ub Uc) E1)) (f p0H (d qX p03))) (c p04 p04)) (F 4 p07 p07))) (B 11 p1A p1A)
abbrev Ug:=C 399 (D 180 (B 156 EZ (B 90 E2 T3)) (A 90 (A 45 (A 23 (B 11 p0C p0C) (F 11 (D 6 T9 T9) (D 5 T9 (l (s p0P p0P) (F 2 (b (s (a dM (b p0Q p0Q)) (c (E 1 rhS pB) (c O6 O6))) (b p0R p0R)) (s p0T p0T)))))) Uf) (A 45 Uf Uf))) (D 219 (B 90 T3 T3) (B 153 E2 (B 132 pZ5 (B 66 E2 E2))))
lemma rhW:Aug 1 14 223 0 1218 136 0:=matrix_leaf (by decide)
abbrev p1B:=a jF dE
abbrev jG:=a aH dE
lemma rhX:Aug 1 3 27 0 0 0 3:=matrix_leaf (by decide)
lemma rhY:Aug 1 3 27 0 0 27 0:=matrix_leaf (by decide)
abbrev p1C:=b rhX rhY
abbrev Uh:=e p1C (a (a fU aB) cC)
abbrev E6:=a pyY a1
abbrev E7:=a E6 cC
lemma rhZ:Aug 1 5 14 0 0 0 5:=matrix_leaf (by decide)
lemma rh0:Aug 1 5 14 0 0 14 0:=matrix_leaf (by decide)
abbrev Ui:=b rhZ rh0
lemma rh1:Aug 1 5 28 0 0 0 5:=matrix_leaf (by decide)
lemma rh2:Aug 1 5 28 0 0 28 0:=matrix_leaf (by decide)
abbrev p1D:=a fN fN
abbrev p1E:=a p1D p1D
abbrev p1F:=a (a (a (n cK eX) Ui) (b rh1 rh2)) (a p1E p1E)
abbrev Uj:=a (a yA dE) jG
abbrev E8:=a Uj (a jG jG)
abbrev p1G:=s E8 E8
abbrev p1H:=A 5 (c (j (e (e g0 (a pB dE)) (a p1B jG)) (i Uh (e E7 E7))) p1F) (j p1G (m E8 p1G))
abbrev p1I:=a TZ m7
abbrev yF:=i (e (a (a oU aG) m7) (a TY m7)) (e p1I p1I)
abbrev Uk:=q yF yF
abbrev E9:=r Uk Uk
abbrev p1J:=B 25 p1H (B 15 p1H (E 12 yF E9))
abbrev p1K:=a e0 e0
abbrev Ul:=a qQ (a p1K p1K)
abbrev Um:=a dY dE
abbrev p1L:=e (e Ul (a Um jG)) E8
abbrev p1M:=w yF (D 2 p1L p1L)
abbrev p1N:=B 7 p1M p1M
abbrev p1O:=D 14 p1N p1N
abbrev p1P:=C 28 p1O p1O
lemma rh3:Aug 1 3 28 0 0 0 3:=matrix_leaf (by decide)
lemma rh4:Aug 1 3 28 0 0 28 0:=matrix_leaf (by decide)
abbrev Un:=b rh3 rh4
abbrev p1Q:=a (a nY cC) Un
abbrev p1R:=a Cf cC
abbrev Fa:=a i3 a1
abbrev yG:=c iT iT
lemma rh5:Aug 1 6 14 0 0 0 6:=matrix_leaf (by decide)
abbrev p1S:=b Oi rh5
abbrev p1T:=a (c dY (a yG yG)) p1S
abbrev Fb:=a TX cC
abbrev p1U:=a Fb Fb
abbrev mE:=e vC vC
abbrev p1V:=a i3 bO
abbrev p1W:=e (a (a Ub cC) Un) (a TZ Un)
abbrev Uo:=a iZ gU
abbrev Up:=a (o bR dS) gU
abbrev p1X:=a Up Dr
abbrev p1Y:=c aH aH
abbrev Fc:=o bN uY
abbrev p1Z:=a Fc Fc
abbrev p10:=s Uj Uj
abbrev p11:=a R3 gU
abbrev p12:=a (a p11 Dr) (c jG jG)
abbrev p13:=s p12 p12
abbrev p14:=h (f cU aF) bZ
abbrev p15:=F 2 (c CD CD) (h (e p14 p14) (h Rs Rs))
abbrev p16:=a wD B2
abbrev Uq:=e mE pZZ
abbrev p17:=A 15 (C 5 (A 5 (j (s Uh Uh) (j p1Q (c (i p1R (e Fa Fa)) p1Q))) (j (e p1T p1T) (j p1U (c (e (i cC mE) (a p1V cC)) p1U)))) (j (s p1W p1W) (c (i (e (c g0 g0) (a Uo Dr)) (e p1X p1X)) p1F))) (A 7 (w (w (a (a (c aH p1Y) p1S) (a p1Z p1Z)) (m p10 p10)) (m p13 p13)) (v (F 2 p15 p15) (h (j (a p16 p16) (j Fb (c Uq Fb))) (n pM2 pCP))))
abbrev p18:=B 75 p17 (B 45 p17 (C 24 (C 12 (E 6 yF Uk) E9) (C 12 E9 E9)))
abbrev p19:=C 210 (E 112 (B 70 rhW (D 35 p1J p1J)) (B 56 p1P p1P)) (B 105 p18 p18)
abbrev Ur:=B 392 p19 p19
lemma rwH:Aug 55 171 223 4692 0 0 0:=C 3128 (B 784 Ug Ur) (B 1568 (C 780 Ug Ug) (C 784 Ur Ur))
lemma qY:Aug 1 25 57 0 450 39 0:=matrix_leaf (by decide)
abbrev Us:=i E7 (i cC RZ)
abbrev p2A:=j Us Us
lemma p2B:Aug 1 2 29 0 34 12 0:=matrix_leaf (by decide)
abbrev Ut:=a (a TV dT) (d p2B p2B)
abbrev p2C:=d Ut Ut
abbrev p2D:=B 15 qY (j (r p2A p2A) (c (k Ut Us) (c p2C p2C)))
abbrev Uu:=B 15 p2D p2D
lemma rh6:Aug 1 12 57 0 216 39 0:=matrix_leaf (by decide)
abbrev Uv:=a dP aB
abbrev p2E:=i Uv RZ
abbrev Uw:=i (a Fa aG) p2E
abbrev p2F:=j Uw Uw
lemma Ux:Aug 1 13 57 0 234 39 0:=matrix_leaf (by decide)
abbrev p2G:=B 13 Ux (a (C 7 (g E4 E4) (w (e mE E6) (i yB yB))) (n SB (h k1 SB)))
abbrev p2H:=B 25 (b qY (b qY qY)) (B 25 qY (C 13 (B 12 rh6 (r p2F p2F)) p2G))
lemma p2I:Aug 1 7 12 0 56 4 0:=matrix_leaf (by decide)
abbrev p2J:=f dR pJE
abbrev p2K:=F 2 EH pSI
lemma qZ:Aug 1 2 25 0 20 15 0:=matrix_leaf (by decide)
abbrev Uy:=f qZ xE
abbrev Uz:=f qZ Uy
abbrev Fd:=g (e PB PB) pUB
abbrev p2L:=B 20 qY (A 15 (w (a (h (h pQQ PJ) (b p2I p2I)) (c p2J p2J)) (i p2K p2K)) (F 10 (C 5 (f qZ (f qZ (f qZ Uz))) (E 5 qZ Fd)) (C 5 Fd (C 5 Uy Fd))))
abbrev p2M:=B 25 (B 20 p2L p2L) p2H
lemma p2N:Aug 1 6 57 0 210 22 0:=matrix_leaf (by decide)
lemma UA:Aug 1 3 3 1 2 0 1:=matrix_leaf (by decide)
abbrev p2O:=X 2 1 0 (V UA) b0
abbrev p2P:=a p2O aU
abbrev Fe:=e dE Eh
abbrev UB:=e Um Fe
lemma p2Q:Aug 1 2 57 0 44 35 0:=matrix_leaf (by decide)
lemma p2R:Aug 1 9 57 0 315 22 0:=matrix_leaf (by decide)
lemma p2S:Aug 1 26 28 0 286 17 0:=matrix_leaf (by decide)
abbrev yH:=a TV kS
abbrev q0:=c yH (c yH yH)
abbrev UC:=c q0 q0
abbrev Ff:=a (b p2S p2S) (c yH (c UC UC))
abbrev p2T:=b Ff Ff
abbrev UD:=a nX nX
abbrev p2U:=h jE jC
abbrev p2V:=b vO vO
lemma p2W:Aug 1 3 8 0 3 7 0:=matrix_leaf (by decide)
abbrev UE:=g (a UD UD) (g UD (g p2U (k p2V (k vO (l p2W LW)))))
abbrev p2X:=e (a qW qW) (e qW (a (f cU sQ) c6))
abbrev p2Y:=t p2X p2X
abbrev p2Z:=C 7 (j UE UE) (w UE (m p2Y p2Y))
abbrev UF:=B 13 Ff p2Z
abbrev p20:=B 13 Ff UF
lemma Fg:Aug 1 13 28 0 143 17 0:=matrix_leaf (by decide)
abbrev p21:=b Fg (b Fg Fg)
abbrev p22:=b Fg (b p21 p21)
abbrev p23:=c p22 p22
abbrev p24:=d q0 (b q0 q0)
abbrev p25:=f q0 (c p24 p24)
abbrev p26:=b p25 p25
abbrev UG:=D 74 (E 130 (B 55 (B 30 Uu Uu) (B 25 Uu p2H)) (D 65 p2M p2M)) (E 39 (B 26 (b (m (C 7 (b p2N p2N) (w (i E7 (e (a p2P a1) Ei)) (m UB UB))) (c (u p2Q (u p2Q UB)) (b p2R p2R))) (b p2T p2T)) (B 13 p20 p20)) (D 13 (B 13 UF UF) (b p2Z (a (b p23 p23) (f (c yH UC) (d p26 p26))))))
lemma Fh:Aug 1 11 57 0 385 22 0:=matrix_leaf (by decide)
abbrev UH:=b Fh (b Fh Fh)
abbrev p27:=b UH UH
lemma UI:Aug 1 7 57 0 119 40 0:=matrix_leaf (by decide)
abbrev p28:=i TY p2E
abbrev p29:=e pZ3 (e aH pS)
abbrev p3A:=b UI UI
abbrev p3B:=b p3A p3A
lemma Fi:Aug 1 13 57 0 286 35 0:=matrix_leaf (by decide)
abbrev p3C:=b Fi Fi
abbrev p3D:=b Fi (b p3C p3C)
lemma rh7:Aug 1 3 57 0 51 40 0:=matrix_leaf (by decide)
lemma UJ:Aug 1 8 57 0 320 17 0:=matrix_leaf (by decide)
abbrev p3E:=d (b (f (l rh7 p28) (b UJ (b UJ UJ))) UH) (b Fh p27)
abbrev p3F:=r (c (D 7 p27 (f (B 7 UI (w p28 (D 2 p29 p29))) (d p3B p3B))) (b Fi (b p3D p3D))) (j p3E p3E)
lemma rh8:Aug 1 2 26 0 14 19 0:=matrix_leaf (by decide)
abbrev UK:=c dD dD
abbrev p3G:=c (u rh8 (e oT oT)) (a UK UK)
abbrev UM:=c e0 e0
abbrev p3H:=c (H 1 bY hV) UM
abbrev p3I:=E 1 pH7 yA
abbrev p3J:=n pTH PV
lemma UN:Aug 1 2 14 0 8 10 0:=matrix_leaf (by decide)
abbrev p3K:=d dD dD
abbrev p3L:=s (e p3J p3J) (c (e hR (t UN (d P1 iD))) (a p3K p3K))
abbrev mF:=d Ni pzC
abbrev Fj:=a oT dD
abbrev Fk:=t Fj Fj
abbrev p3M:=m (u mF Fk) (m pTM Fk)
lemma rh9:Aug 1 2 52 0 26 39 0:=matrix_leaf (by decide)
abbrev p3N:=d mF SK
abbrev UO:=Y 13 0 0 mB (U mF)
abbrev Fl:=F 13 (F 6 (v (m p3G p3G) (F 1 (m pJQ (e p3H p3H)) (s Dy (c p3I (a UM UM))))) (v p3L p3L)) (C 5 (A 4 p3M p3M) (w (c (t rh9 (a Fj mB)) (a p3N p3N)) (w (a UO UO) (i Fk Fk))))
lemma Fm:Aug 1 2 28 0 28 14 0:=matrix_leaf (by decide)
lemma UP:Aug 1 2 28 0 28 0 1:=matrix_leaf (by decide)
lemma riA:Aug 1 2 29 0 28 15 0:=matrix_leaf (by decide)
lemma riB:Aug 1 3 57 0 84 29 0:=matrix_leaf (by decide)
abbrev p3O:=a (a j3 aB) aS
abbrev p3P:=q (i (f Fm (d UP UP)) (u riA (i dE (a Nh aJ)))) (q riB (a p3O bF))
lemma Fn:Aug 1 5 57 0 140 29 0:=matrix_leaf (by decide)
abbrev p3Q:=b Fn (b Fn Fn)
abbrev p3R:=C 5 (d p3P p3Q) (D 5 p3Q (x Fn p3P))
lemma UQ:Aug 1 3 57 0 54 39 0:=matrix_leaf (by decide)
abbrev p3S:=k UQ (q UQ (l UQ Uw))
lemma UR:Aug 1 7 57 0 203 28 0:=matrix_leaf (by decide)
abbrev p3T:=b UR UR
abbrev Fo:=C 19 (C 10 p3R p3R) (r (B 13 Ux (B 13 Ux p2G)) (c (q p3S p3S) (b UR (b p3T p3T))))
abbrev q1:=B 39 Fl Fo
abbrev p3U:=B 65 q1 q1
abbrev US:=B 234 (B 130 p3F p3U) (B 130 (B 65 Fo q1) p3U)
abbrev p3V:=B 143 p3F (B 65 (B 52 Fl (B 26 Fl Fl)) q1)
abbrev p3W:=F 39 Fo Fo
abbrev p3X:=B 78 p3W p3W
abbrev UT:=B 442 (F 156 p3V p3V) (B 286 p3X (B 156 (F 65 q1 q1) p3X))
lemma rwI:Aug 57 153 207 4350 0 0 0:=E 2900 (A 754 (F 377 UG US) UT) (A 1508 (L 754 (L 319 UG UG) (L 377 US US)) (D 754 UT UT))
abbrev UU:=b f3 n3
abbrev p3Y:=a (h wW wW) UU
abbrev p3Z:=a k3 c0
lemma UV:Aug 1 3 9 0 3 8 0:=matrix_leaf (by decide)
abbrev dZ:=n aD a1
abbrev mG:=b UV dZ
abbrev p30:=a mG mG
abbrev UW:=v Cz lZ
abbrev p31:=a UW UU
abbrev jH:=d b9 wB
abbrev yI:=h jH jH
abbrev p32:=f UV (n bA yI)
lemma riC:Aug 1 4 70 0 200 20 0:=matrix_leaf (by decide)
lemma p33:Aug 1 2 17 0 32 1 0:=matrix_leaf (by decide)
lemma Fp:Aug 1 2 18 0 18 0 1:=matrix_leaf (by decide)
abbrev yJ:=d Fp Fp
abbrev UX:=a gB yJ
lemma p34:Aug 1 4 35 0 105 0 1:=matrix_leaf (by decide)
lemma riD:Aug 1 4 18 0 48 6 0:=matrix_leaf (by decide)
abbrev p35:=o a4 gM
lemma riE:Aug 1 4 36 0 108 9 0:=matrix_leaf (by decide)
lemma p36:Aug 1 4 36 0 108 0 1:=matrix_leaf (by decide)
abbrev p37:=i (b riC (a (d (a (d p33 p33) (a eA MD)) UX) (b p34 p34))) (a (i (a jD (a jD (d UV (d gG qE)))) (B 2 riD (e p35 p35))) (b riE (b p36 p36)))
abbrev p38:=m p37 p37
abbrev p39:=w (A 6 (a (g p3Y (a Mw UU)) (d (a BZ (a p3Z p3Z)) (a (a iQ eO) p30))) (g (g p3Y p31) (a p31 (a p32 p32)))) p38
abbrev p4A:=b jB jB
abbrev UY:=d p4A p4A
abbrev p4B:=k jB (a h5 hX)
lemma UZ:Aug 1 9 15 0 72 7 0:=matrix_leaf (by decide)
abbrev U0:=b UZ (b UZ UZ)
abbrev U1:=h (j (d hY hY) (k jB (k jB (q jB pK8)))) U0
abbrev p4C:=g (v (c UY UY) (j UY p4B)) U1
lemma U2:Aug 1 15 17 0 136 0 7:=matrix_leaf (by decide)
abbrev p4D:=A 12 (g p4C (g (b U2 (b U2 U2)) (h (j (f jB xV) p4B) U0))) (A 6 p4C (g U1 U1))
abbrev p4E:=C 42 (B 13 p39 p39) (B 21 p4D p4D)
abbrev p4F:=B 68 p4E p4E
lemma U3:Aug 1 7 35 0 175 10 0:=matrix_leaf (by decide)
abbrev p4G:=b U3 U3
abbrev p4H:=b U3 (b p4G p4G)
abbrev p4I:=c p4H p4H
lemma U4:Aug 1 7 17 0 84 5 0:=matrix_leaf (by decide)
abbrev p4J:=b U4 U4
abbrev p4K:=b U4 (b p4J p4J)
abbrev p4L:=c p4K p4K
lemma U5:Aug 1 7 9 0 63 0 0:=matrix_leaf (by decide)
abbrev p4M:=b U5 U5
abbrev p4N:=b U5 (b p4M p4M)
abbrev p4O:=h p4N p4N
lemma U6:Aug 1 7 71 0 357 20 0:=matrix_leaf (by decide)
abbrev p4P:=b U6 U6
abbrev p4Q:=b U6 (b p4P p4P)
abbrev p4R:=c p4Q p4Q
abbrev Fq:=a aB dZ
abbrev p4S:=o b5 aB
abbrev jI:=a p4S bM
abbrev p4T:=e Fq jI
abbrev Fr:=a pO aA
abbrev Fs:=a uP Fr
abbrev p4U:=e Cb jI
abbrev U7:=a a0 a0
abbrev p4V:=a t4 U7
lemma riF:Aug 1 3 18 0 0 0 3:=matrix_leaf (by decide)
lemma riG:Aug 1 3 18 0 0 18 0:=matrix_leaf (by decide)
abbrev g1:=b riF riG
abbrev p4W:=a p4V g1
abbrev U8:=i (a p4T Fs) (e p4U p4W)
abbrev p4X:=q U8 U8
abbrev p4Y:=E 12 U8 (r p4X p4X)
abbrev mH:=a lA bC
abbrev eQ:=z e5 bC
abbrev Ft:=e mH eQ
abbrev mI:=a h3 a9
lemma riH:Aug 1 5 18 0 0 0 5:=matrix_leaf (by decide)
lemma riI:Aug 1 5 18 0 0 18 0:=matrix_leaf (by decide)
abbrev U9:=a (a b7 s4) (b riH riI)
abbrev q2:=a gB b3
abbrev yK:=a eQ b3
abbrev Va:=e q2 yK
abbrev p4Z:=t Va Va
abbrev Vb:=A 5 (c (k (e Ft Ft) (e (e k2 jI) (e Fq mI))) (a (a (a pr4 gK) i6) U9)) (j p4Z (u Va p4Z))
lemma riJ:Aug 1 3 18 0 36 0 1:=matrix_leaf (by decide)
lemma riK:Aug 1 3 18 0 36 6 0:=matrix_leaf (by decide)
abbrev yL:=b riJ riK
abbrev p40:=a (a n1 fV) yL
lemma riL:Aug 1 2 36 0 18 27 0:=matrix_leaf (by decide)
lemma riM:Aug 1 2 36 0 36 0 1:=matrix_leaf (by decide)
lemma p41:Aug 1 2 36 0 36 18 0:=matrix_leaf (by decide)
abbrev Vc:=e (a p40 p40) (a (a (a Su bT) yL) (d riL (d riM p41)))
abbrev p42:=t Vc Vc
lemma riN:Aug 1 6 70 0 300 20 0:=matrix_leaf (by decide)
abbrev Vd:=b x1 vU
abbrev p43:=a Vd Ef
lemma p44:Aug 1 3 18 0 54 0 0:=matrix_leaf (by decide)
abbrev Ve:=c a3 (b p44 p44)
lemma Fu:Aug 1 3 71 0 24 63 0:=matrix_leaf (by decide)
abbrev Fv:=a h3 bM
abbrev p45:=e Fv Fv
abbrev p46:=l Fu (i Cc p45)
abbrev Vf:=w (g (b riN (a (a p43 Ve) (a Ve Ve))) (k Fu (k Fu (q Fu p46)))) p38
abbrev p47:=B 7 Vf Vf
abbrev p48:=c p0E pEM
abbrev Vg:=b e2 wV
lemma Vh:Aug 1 9 15 0 18 13 0:=matrix_leaf (by decide)
abbrev p49:=A 9 (F 6 (b p48 p48) (D 6 (d OU OU) (B 6 L0 (A 6 (W f2 oL) (L 3 Vg Vg))))) (h (b (C 9 xV (a (E 6 kH (q kH kH)) iM)) (b Vh (b Vh Vh))) (b RF RF))
abbrev p5A:=z BY c3
abbrev p5B:=T 2 bP tD
abbrev p5C:=i aJ p5B
lemma Fw:Aug 1 4 5 0 5 0 3:=matrix_leaf (by decide)
abbrev p5D:=b Fw Fw
abbrev Fx:=d p5D p5D
abbrev Vi:=z i2 Fx
abbrev p5E:=a (T 0 i2 i2) Vi
abbrev yM:=z bS fF
abbrev p5F:=c yM yM
abbrev p5G:=H 2 bR Pm
abbrev Fy:=g bU p5G
abbrev p5H:=b pMD DW
abbrev p5I:=a (q p5F (f Fy (d Mz Mz))) (b p5H p5H)
abbrev yN:=e aJ e5
abbrev p5J:=a e5 bL
abbrev p5K:=e yN p5J
abbrev p5L:=d (m p5K p5K) (a p5E (a Vi Vi))
lemma riO:Aug 1 2 3 0 2 2 0:=matrix_leaf (by decide)
abbrev Vj:=E 1 riO hE
abbrev p5M:=L 1 Vj dQ
lemma riP:Aug 1 6 7 0 28 0 2:=matrix_leaf (by decide)
abbrev p5N:=W (W (Z 1 0 2 (V bS) (V (U p5M))) oL) (b riP EI)
abbrev p5O:=d S1 (W Dd Dd)
abbrev Vk:=f BR pUO
abbrev p5P:=W (L 1 p5O p5O) (W Vk Vk)
abbrev p5Q:=i p5P p5P
abbrev p5R:=A 30 (A 15 p49 p49) (A 15 (C 8 (g (D 4 (d p5A p5A) (d (m p5C p5C) p5E)) p5I) (D 4 p5L p5L)) (C 8 (g (i p5N p5N) p5I) (A 4 p5Q p5Q)))
lemma riQ:Aug 1 3 35 0 15 30 0:=matrix_leaf (by decide)
abbrev Vl:=g (a (b riQ (a Fq g1)) (a (a l2 eO) p30)) p46
abbrev p5S:=j Vl Vl
abbrev Vm:=b f7 f7
abbrev p5T:=d Vm Vm
lemma p5U:Aug 1 4 15 0 40 5 0:=matrix_leaf (by decide)
abbrev Vn:=e O0 O0
abbrev p5V:=C 5 (b p5U p5U) (g (h Vn n5) BG)
abbrev yO:=d qM (b x5 x5)
lemma p5W:Aug 1 5 15 0 30 0 3:=matrix_leaf (by decide)
lemma yP:Aug 1 9 15 0 81 6 0:=matrix_leaf (by decide)
abbrev Vo:=b yP yP
abbrev p5X:=h (E 5 Vm (d (A 5 aM (G 5 b4 M7)) (b p5W f7))) (b yP (b Vo Vo))
abbrev p5Y:=A 10 (L 5 (d p5T p5T) (b (x (c f7 f7) p5V) (c yO yO))) (x p5X p5X)
abbrev Vp:=d f7 yO
abbrev p5Z:=O 0 yO (f yO Vp)
abbrev p50:=h p5Z p5Z
lemma p51:Aug 1 10 15 0 60 9 0:=matrix_leaf (by decide)
abbrev p52:=b p51 p51
abbrev p53:=b p52 p52
lemma riR:Aug 1 10 30 0 120 18 0:=matrix_leaf (by decide)
lemma riS:Aug 1 4 15 0 12 12 0:=matrix_leaf (by decide)
abbrev p54:=d Sj Sj
abbrev p55:=m Pe (s Eh Eh)
lemma p56:Aug 1 5 30 0 60 18 0:=matrix_leaf (by decide)
abbrev p57:=f (b p56 p56) (a Vp Vp)
abbrev p58:=h gV gV
lemma p59:Aug 1 3 10 0 12 6 0:=matrix_leaf (by decide)
abbrev p6A:=d aX aX
abbrev mJ:=l fC e2
abbrev p6B:=g p6A mJ
abbrev p6C:=k p59 p6B
abbrev p6D:=f eZ xR
abbrev p6E:=e p6D (c e5 oF)
abbrev Fz:=B 1 p6E p6E
abbrev p6F:=D 2 Fz Fz
abbrev p6G:=D 8 (B 4 (v (h p58 p58) (j (a Ow Ow) p6C)) (m Fz Fz)) (D 4 p6F p6F)
lemma riT:Aug 1 9 30 0 90 20 0:=matrix_leaf (by decide)
abbrev p6H:=j DY (k pX p1)
abbrev FA:=c aG (b S3 S3)
abbrev p6I:=o a2 FA
lemma FB:Aug 1 9 15 0 90 5 0:=matrix_leaf (by decide)
abbrev FC:=b FB FB
abbrev p6J:=b FB (b FC FC)
abbrev FD:=b kV pBD
lemma mK:Aug 1 3 9 0 15 4 0:=matrix_leaf (by decide)
abbrev Vq:=d mK (b mK mK)
abbrev Vr:=Y 12 0 0 l5 (U Vq)
abbrev Vs:=n FD Vr
abbrev p6K:=b TQ (h Vs (c Vs Vs))
abbrev Vt:=b (c (B 15 riT (B 9 (g p6H p6H) (a (C 5 (m BK BK) (j BK (g a1 v7))) p6I))) (a p6J p6J)) (h p6K p6K)
abbrev p6L:=b l8 l8
abbrev Vu:=d p6L p6L
abbrev yQ:=c Vu Vu
abbrev p6M:=a wU w0
abbrev Vv:=a Dp iK
abbrev Vw:=j (d p6M p6M) (k l8 Vv)
abbrev Vx:=b yP Vo
abbrev p6N:=h Vw Vx
abbrev Vy:=d x7 cJ
abbrev p6O:=f x7 (c Vy Vy)
lemma Vz:Aug 1 7 9 0 45 0 2:=matrix_leaf (by decide)
abbrev p6P:=b Vz Vz
abbrev p6Q:=b Vz p6P
abbrev yR:=a cJ bM
abbrev p6R:=d yR yR
abbrev p6S:=c (a p6O p6Q) (c p6R p6R)
lemma p6T:Aug 1 10 15 0 90 6 0:=matrix_leaf (by decide)
abbrev p6U:=h (f iY (c w4 w4)) (b p6T p6T)
abbrev p6V:=k iY pZA
lemma p6W:Aug 1 7 15 0 63 6 0:=matrix_leaf (by decide)
lemma riU:Aug 1 6 9 0 18 0 4:=matrix_leaf (by decide)
abbrev p6X:=b p0 riU
abbrev yS:=T 1 bP wS
abbrev mL:=a aX b6
abbrev p6Y:=c mL mL
abbrev p6Z:=c yS p6Y
abbrev p60:=g (g p6U (h (j (f iY w4) p6V) (c eM (b p6W p6W)))) (g p6U (m (a (h iZ DB) (f e6 p6X)) (e p6Z p6Z)))
abbrev VA:=h Vw (c (f l8 El) (b qM x5))
lemma VB:Aug 1 7 17 0 85 0 2:=matrix_leaf (by decide)
abbrev p61:=b VB VB
abbrev p62:=e (d mH mH) (f eQ b3)
abbrev p63:=h yG DB
abbrev p64:=a p63 p63
lemma p65:Aug 1 4 9 0 18 0 2:=matrix_leaf (by decide)
abbrev yT:=b p65 p65
abbrev p66:=a B4 yT
abbrev p67:=d h6 h6
abbrev p68:=a p67 p67
abbrev p69:=g (m (e p61 (a (s p2V pFS) pDJ)) (s p62 p62)) (j (a p64 p64) (c (e (t eQ eQ) p66) (a p68 p68)))
lemma VC:Aug 1 7 141 0 203 112 0:=matrix_leaf (by decide)
abbrev VD:=b VC (b VC VC)
abbrev VE:=e mH Ce
abbrev VF:=a VE q2
abbrev p7A:=i B9 (e mI mI)
abbrev p7B:=g (u VF (t VF VF)) (c p7A (a (a yR h4) (a h4 h4)))
lemma riV:Aug 1 3 17 0 9 14 0:=matrix_leaf (by decide)
lemma q3:Aug 1 3 9 0 6 7 0:=matrix_leaf (by decide)
abbrev VG:=o b9 Rk
abbrev FE:=a UW (f q3 VG)
abbrev p7C:=g (f riV (a pGZ QB)) FE
lemma riW:Aug 1 3 35 0 21 28 0:=matrix_leaf (by decide)
lemma riX:Aug 1 5 35 0 35 0 4:=matrix_leaf (by decide)
lemma riY:Aug 1 6 18 0 36 0 4:=matrix_leaf (by decide)
lemma mM:Aug 1 2 18 0 18 9 0:=matrix_leaf (by decide)
abbrev VH:=d Fp mM
abbrev FF:=Y 9 0 0 b3 (U VH)
abbrev p7D:=c b3 FF
abbrev p7E:=C 21 (A 21 (B 12 (g (g (v yQ Vw) p6N) (g p6S p6N)) (B 6 p60 p60)) (B 12 (A 6 (g p6S VA) (g VA VA)) (B 6 p69 p69))) (E 21 (b VD VD) (D 21 VD (D 15 p7B (B 9 p7B (A 6 (a p7C (f riW (b riX U9))) (g p7C (a FE (b riY p7D))))))))
lemma FG:Aug 1 2 20 0 10 15 0:=matrix_leaf (by decide)
lemma VI:Aug 1 2 20 0 20 0 1:=matrix_leaf (by decide)
lemma q4:Aug 1 2 20 0 20 10 0:=matrix_leaf (by decide)
abbrev VJ:=d FG (d VI q4)
lemma p7F:Aug 1 2 17 0 22 6 0:=matrix_leaf (by decide)
abbrev VK:=a (d p7F p7F) gA
lemma riZ:Aug 1 5 35 0 70 0 3:=matrix_leaf (by decide)
lemma FH:Aug 1 5 35 0 70 21 0:=matrix_leaf (by decide)
abbrev p7G:=f VK (b riZ FH)
lemma ri0:Aug 1 2 35 0 18 26 0:=matrix_leaf (by decide)
abbrev p7H:=a lA h6
abbrev FI:=T 1 p7H eQ
abbrev p7I:=b S7 S7
abbrev VL:=c bC bC
abbrev FJ:=f e6 VL
abbrev p7J:=c (E 1 ri0 FI) (a (a p7I FJ) (a FJ FJ))
abbrev p7K:=b dO dO
abbrev yU:=d bT p7K
abbrev p7L:=a f2 yU
abbrev p7M:=h (c p7L p7L) U0
abbrev p7N:=A 6 p7M (v ET ET)
lemma ri1:Aug 1 7 71 0 217 40 0:=matrix_leaf (by decide)
abbrev FK:=a hS hS
abbrev p7O:=a (n cX pIH) FK
lemma ri2:Aug 1 2 71 0 62 40 0:=matrix_leaf (by decide)
abbrev q5:=a (a pu1 aW) gD
abbrev p7P:=e q5 (a (a k9 bL) yJ)
abbrev p7Q:=u ri2 (s p7P p7P)
abbrev p7R:=B 2 p7Q p7Q
abbrev p7S:=a oQ a9
lemma ri3:Aug 1 3 35 0 0 0 3:=matrix_leaf (by decide)
lemma ri4:Aug 1 3 35 0 0 35 0:=matrix_leaf (by decide)
abbrev p7T:=i (a (e uP p7S) (b ri3 ri4)) (e Cc (a jI g1))
abbrev VM:=e h2 h2
abbrev p7U:=e VM (a h2 bM)
abbrev p7V:=a yM yM
lemma ri5:Aug 1 3 70 0 21 63 0:=matrix_leaf (by decide)
lemma ri6:Aug 1 3 3 1 5 0 0:=matrix_leaf (by decide)
abbrev p7W:=b ri6 eW
abbrev VN:=Z 5 1 0 (U (V (U p7W))) (V (U oI))
abbrev p7X:=a VN c0
abbrev p7Y:=a yR g1
abbrev p7Z:=a dZ dZ
lemma p70:Aug 1 3 141 0 42 127 0:=matrix_leaf (by decide)
lemma ri7:Aug 1 3 141 0 270 51 0:=matrix_leaf (by decide)
lemma ri8:Aug 1 3 19 0 3 18 0:=matrix_leaf (by decide)
abbrev p71:=a c4 aP
lemma VO:Aug 1 3 35 0 70 0 1:=matrix_leaf (by decide)
abbrev p72:=d VO (b VO VO)
lemma ri9:Aug 1 3 18 0 9 15 0:=matrix_leaf (by decide)
abbrev FL:=g fY kG
abbrev p73:=k ri7 (g (a (a (a iQ iQ) (b ri8 p71)) p72) (g p72 (a (l ri9 (a FL dZ)) (a eO eO))))
abbrev p74:=a qS qS
abbrev VP:=d qR iC
abbrev FM:=n VP qS
abbrev p75:=i (a xY p74) (e FM FM)
abbrev FN:=b kL bU
abbrev FO:=a v6 FN
abbrev q6:=d a9 uJ
abbrev p76:=a FM q6
abbrev VQ:=A 4 (e p75 (a (a FO q6) (a q6 q6))) (i p75 (e p76 p76))
lemma p77:Aug 1 6 70 0 192 38 0:=matrix_leaf (by decide)
lemma VR:Aug 1 2 35 0 35 0 1:=matrix_leaf (by decide)
abbrev VS:=d VR VR
lemma p78:Aug 1 4 17 0 34 0 2:=matrix_leaf (by decide)
abbrev p79:=a hT hN
abbrev p8A:=e lC lC
abbrev p8B:=a mL mL
lemma p8C:Aug 1 3 71 0 150 21 0:=matrix_leaf (by decide)
abbrev p8D:=b p8C p8C
abbrev p8E:=h jA jA
abbrev FP:=a fE fE
abbrev p8F:=h cE cE
lemma rjA:Aug 1 3 71 0 138 25 0:=matrix_leaf (by decide)
lemma rjB:Aug 1 3 35 0 66 13 0:=matrix_leaf (by decide)
abbrev p8G:=a Ua c6
abbrev VT:=d gG c6
abbrev VU:=a VT VT
abbrev VV:=e (a (a (a p8E fE) FP) (a (a (b Px p8F) fE) FP)) (E 1 rjA (a (t rjB (a p8G yL)) (a VU VU)))
lemma VW:Aug 1 2 141 0 14 134 0:=matrix_leaf (by decide)
abbrev p8H:=a B6 yJ
lemma p8I:Aug 1 10 17 0 85 0 5:=matrix_leaf (by decide)
abbrev q7:=o bH l6
lemma VX:Aug 1 4 10 0 20 5 0:=matrix_leaf (by decide)
abbrev p8J:=b VX VX
lemma VY:Aug 1 2 10 1 9 0 0:=matrix_leaf (by decide)
abbrev p8K:=s wS wS
abbrev p8L:=F 5 (h q7 q7) (C 5 p8J (E 4 VY (i p8K p8K)))
lemma VZ:Aug 1 2 10 0 0 10 0:=matrix_leaf (by decide)
lemma p8M:Aug 1 2 10 0 0 0 2:=matrix_leaf (by decide)
abbrev q8:=f p8M aA
abbrev yV:=f VZ q8
abbrev mN:=o bH yV
abbrev p8N:=a mN Qu
abbrev p8O:=c p8N p8N
lemma p8P:Aug 1 10 18 0 90 0 5:=matrix_leaf (by decide)
abbrev p8Q:=C 10 (u VW (u VW (D 2 VW (e (a MT VS) (e VS p8H))))) (A 5 (a (A 5 (b p8I p8I) p8L) p8O) (A 5 p8O (a p8L (b p8P p8P))))
abbrev p8R:=B 12 p8Q p8Q
lemma rjC:Aug 1 4 12 0 36 3 0:=matrix_leaf (by decide)
abbrev p8S:=o o1 (b rjC DM)
lemma V0:Aug 1 4 10 0 28 3 0:=matrix_leaf (by decide)
abbrev p8T:=b V0 (a cE eN)
abbrev p8U:=i lF VM
abbrev p8V:=b kT kT
abbrev p8W:=d cS p8V
abbrev FQ:=f pN pER
abbrev FR:=a yS bL
abbrev p8X:=a MS gD
abbrev V1:=c (e B7 FR) (c p8X p8X)
lemma rjD:Aug 1 5 17 0 65 4 0:=matrix_leaf (by decide)
abbrev FS:=b RO RO
abbrev V2:=b cL cL
abbrev p8Y:=b n6 (b n6 t1)
abbrev V3:=f x6 (O 0 V2 p8Y)
abbrev p8Z:=B 1 V1 V1
abbrev p80:=b FB FC
abbrev FT:=f cS (d pN pN)
lemma V4:Aug 1 3 4 0 6 1 1:=matrix_leaf (by decide)
lemma V5:Aug 1 7 9 0 36 0 3:=matrix_leaf (by decide)
lemma rjE:Aug 1 4 8 0 9 6 0:=matrix_leaf (by decide)
abbrev V6:=d b6 b6
abbrev p81:=h (B 1 rjE pU3) (h V6 V6)
abbrev p82:=h (c (E 1 n9 pS) pEQ) FC
abbrev FU:=d bC bC
abbrev FV:=c FU FU
abbrev p83:=h (f k9 gZ) FV
abbrev V7:=E 1 e6 e5
lemma p84:Aug 1 5 18 0 75 3 0:=matrix_leaf (by decide)
lemma p85:Aug 1 6 7 0 42 0 0:=matrix_leaf (by decide)
lemma p86:Aug 1 5 6 0 30 0 0:=matrix_leaf (by decide)
abbrev FW:=h aM (b p86 p86)
lemma p87:Aug 1 6 18 0 108 0 0:=matrix_leaf (by decide)
abbrev p88:=d UX UX
abbrev V8:=c p88 p88
lemma p89:Aug 1 6 8 0 6 7 0:=matrix_leaf (by decide)
abbrev p9A:=b p89 p89
abbrev p9B:=B 1 qR qR
abbrev p9C:=F 6 (q (b (k iY p6V) (a dM p9A)) (k (c pX pX) (i (o eK pG2) (T 2 iU Pn)))) (B 6 (b pY9 poI) (c (i (G 4 EM (L 2 p9B p9B)) xZ) x9))
lemma rjF:Aug 1 2 30 0 10 25 0:=matrix_leaf (by decide)
abbrev V9:=a pV pV
abbrev p9D:=B 1 i9 i9
abbrev p9E:=d (G 4 (f i9 (b Ev w5)) (L 2 p9D p9D)) (b D6 (b pV pV))
lemma Wa:Aug 1 5 18 0 15 15 0:=matrix_leaf (by decide)
lemma p9F:Aug 1 6 18 0 18 15 0:=matrix_leaf (by decide)
lemma Wb:Aug 1 6 18 0 18 0 5:=matrix_leaf (by decide)
abbrev p9G:=b Wb Wb
abbrev p9H:=b Wa Wa
abbrev p9I:=b p9H p9H
lemma FX:Aug 1 4 18 0 54 0 1:=matrix_leaf (by decide)
abbrev Wc:=b FX FX
lemma p9J:Aug 1 8 18 0 72 0 4:=matrix_leaf (by decide)
abbrev p9K:=c (c a3 Wc) (b p9J p9J)
abbrev p9L:=b p9K p9K
abbrev p9M:=b (c (f Wa (b p9F (b p9G p9G))) (d p9I p9I)) (b p9L p9L)
lemma Wd:Aug 1 3 35 0 18 29 0:=matrix_leaf (by decide)
abbrev We:=g p6A Rx
abbrev p9N:=a We (d dZ dZ)
lemma Wf:Aug 1 5 8 0 25 3 0:=matrix_leaf (by decide)
abbrev p9O:=b Wf (b Wf Wf)
abbrev yW:=d Ee fA
abbrev p9P:=d q3 yW
abbrev p9Q:=j (k (b Wd Wd) (k Wd (g (d lF lF) p9N))) (g (n p6O (h p9O p9O)) (c p9N (a p9P p9P)))
lemma rjG:Aug 1 3 36 0 51 19 0:=matrix_leaf (by decide)
abbrev Wg:=g aX hI
abbrev p9R:=a (g aB Wg) a3
lemma rjH:Aug 1 4 36 0 68 19 0:=matrix_leaf (by decide)
lemma Wh:Aug 1 4 10 0 20 0 2:=matrix_leaf (by decide)
abbrev Wi:=b Wh Wh
abbrev p9S:=a (e DG DG) Wi
lemma rjI:Aug 1 7 36 0 119 19 0:=matrix_leaf (by decide)
abbrev p9T:=h (d tZ wR) (b sX sX)
abbrev p9U:=t p9T p9T
abbrev p9V:=i p9U p9U
abbrev p9W:=A 15 (B 6 p9Q p9Q) (C 8 (b (E 4 (q rjG p9R) (B 4 rjH (i p9S p9S))) (b rjI p7O)) (A 4 p9V p9V))
lemma FY:Aug 1 15 17 0 153 0 6:=matrix_leaf (by decide)
abbrev p9X:=b FY (b FY FY)
lemma q9:Aug 1 7 15 0 42 9 0:=matrix_leaf (by decide)
abbrev p9Y:=b q9 q9
abbrev p9Z:=H 7 cX pWE
lemma p90:Aug 1 5 15 0 40 7 0:=matrix_leaf (by decide)
abbrev p91:=c (a oR aJ) (b p90 p90)
abbrev p92:=d (B 1 p91 p91) (b q9 (b q9 (b q9 DZ)))
abbrev p93:=F 2 p92 p92
abbrev p94:=A 8 (A 7 (b FY (b p9X p9X)) (h (D 7 (b p9Y p9Y) (B 7 q9 (G 7 EN p9Z))) (b yP (b Vx Vx)))) (A 4 p93 p93)
abbrev rjJ:=D 525 (D 235 (B 136 p4F p4F) (B 170 (C 65 (a (a (b p4I p4I) (a (b p4L p4L) (W (b (f aG (c vE vE)) (d Bp Bp)) (d p4O p4O)))) (b p4R p4R)) (D 35 (B 15 p4Y p4Y) (B 25 Vb (B 15 Vb (x Vb (j p42 (u Vc p42))))))) (D 135 (D 28 Vf (B 14 p47 p47)) (B 75 p5R (B 60 (C 9 p5S (r Vl p5S)) p5R))))) (D 279 (B 126 (A 75 (A 15 (C 15 p5Y p5Y) (F 15 (b p50 p50) (d (B 15 (a p53 p53) (B 15 riR (E 9 (g (l riS pZH) (q Pk pUL)) (A 4 (g (O 0 (F 1 f0 f0) p54) (v p54 (k nF Sk))) (B 2 p55 p55))))) (d p57 p57)))) (A 30 (F 15 (F 15 p6G p6G) Vt) (F 15 Vt Vt))) (B 63 p7E p7E)) (B 144 (C 57 (B 48 (A 15 (B 12 (m (a (f VE (f pxZ (a f6 VJ))) p7G) (e p7J p7J)) (A 6 p7N p7N)) (C 8 (B 7 ri1 (b (a (A 7 (n cN (o bI (c aG DS))) (A 7 Du (G 7 cN KM))) p7O) (a (a (a kF DW) tJ) (a tJ tJ)))) (D 4 p7R p7R))) (B 27 (C 9 (E 9 p7T (A 5 (i MO MO) (g (i uM pyB) (d p7U (a p7V p7V))))) (j (g (q ri5 (e (e (e oJ (z VN c0)) (z p7X c3)) (e BZ (z (z VN fF) c3)))) (g (d p7Y p7Y) (d p7U (a p7Z p7Z)))) (q p70 (l p70 p7T)))) (C 21 (q p73 p73) (E 14 VQ (D 7 VQ VQ))))) (B 48 (j (g (l p77 (l p77 (k (a q5 VS) (e (i (b p78 p78) (e p79 p79)) (a (a pJ2 yT) pq6))))) (d (d (i p4U p8A) (a Fs (a p8B p8B))) (d p8D p8D))) (u VV (t VV VV))) (B 24 p8R p8R))) (A 84 (A 39 (B 11 (C 5 (b (w (e (b VB p61) (a (O 0 (B 1 pM pN1) (c l4 l4)) p6Q)) (w (a p8S (a p8T p8T)) (D 2 p8U p8U))) (a (h (c p8W p8W) FQ) (h FQ FQ))) (w (d V1 (a (f rjD (a (W FS FS) xC)) (a V3 V3))) (D 2 p8Z p8Z))) (x (j (a (h (c (q kT (l kT (g cI gT))) EW) p80) (h FT (c x9 x9))) (g p7M (m (a (h (O 0 (t V4 f0) wJ) (f lV (f lV PN))) (b V5 (b V5 V5))) (e p81 p81)))) (b (v (F 1 p82 p82) (F 1 (F 1 p83 p83) (s (a gW gW) (c (a V7 qE) (b p84 p84))))) (c (c (a (a (b p85 p85) FW) (b p87 p87)) V8) (c V8 V8))))) (h (B 15 (F 12 p9C p9C) (C 10 (d (b (E 5 rjF (i BH (i eT (F 1 DN DN)))) V9) (b V9 V9)) (A 5 p9E p9E))) (h p9M p9M))) (B 30 (C 27 p9W p9W) (C 15 p94 p94)))))
lemma Wj:Aug 1 18 70 0 180 60 0:=matrix_leaf (by decide)
abbrev Wk:=a MF q5
abbrev FZ:=s Wk Wk
abbrev Wl:=e aJ yS
lemma p95:Aug 1 3 35 0 90 5 0:=matrix_leaf (by decide)
abbrev p96:=f (e Wl FR) (b p95 p95)
abbrev p97:=X 5 0 0 (V eC) RP
lemma Wm:Aug 1 5 9 0 5 8 0:=matrix_leaf (by decide)
abbrev p98:=b Wm PE
abbrev Wn:=b Wm (b Wm p98)
lemma Wo:Aug 1 9 17 0 18 15 0:=matrix_leaf (by decide)
lemma F0:Aug 1 5 9 0 9 0 4:=matrix_leaf (by decide)
lemma p99:Aug 1 10 70 0 30 67 0:=matrix_leaf (by decide)
abbrev Wp:=o b5 aA
abbrev F1:=a B8 a3
abbrev qaA:=a (a Wp j4) F1
abbrev Wq:=a o4 o4
abbrev qaB:=a (a (a (O 3 aI Mv) o3) (a vI vI)) (a pPA (a pGM Wq))
abbrev qaC:=C 12 (B 9 (b Wj Wj) (B 9 Wj (C 5 (m FZ FZ) (j FZ (m Wk FZ))))) (C 5 (g (f (B 2 p96 p96) (a (a (W p97 p97) Wn) (a Wn Wn))) (g (b Wo (b Wo (b Wo (n xB Rt)))) (h (f (l F0 (k Ee (H 3 aX wI))) (d F0 (b F0 (b F0 fD)))) (b RE (b RE pPN))))) (x (b p99 p99) (j (t qaA qaA) qaB)))
lemma Wr:Aug 1 18 71 0 216 59 0:=matrix_leaf (by decide)
abbrev Ws:=e q2 (a p5J gD)
abbrev F2:=s Ws Ws
lemma qaD:Aug 1 9 35 0 36 31 0:=matrix_leaf (by decide)
abbrev F3:=d fA fA
lemma rjK:Aug 1 5 9 0 10 7 0:=matrix_leaf (by decide)
abbrev Wt:=n b4 fN
abbrev F4:=b rjK Wt
abbrev Wu:=a fA fA
abbrev qaE:=j (a yW yW) (k Wu (g iK p6B))
lemma Wv:Aug 1 3 9 0 27 0 0:=matrix_leaf (by decide)
abbrev Ww:=a dC (d Wv (b Wv Wv))
abbrev qaF:=o Eo (O 0 Eo (W h1 h0))
abbrev qaG:=a qaF qaF
lemma rjL:Aug 1 5 71 0 225 26 0:=matrix_leaf (by decide)
lemma qaH:Aug 1 4 71 0 20 66 0:=matrix_leaf (by decide)
abbrev qaI:=d F1 F1
abbrev Wx:=a We F3
abbrev qaJ:=d a3 a3
abbrev qaK:=q rjL (q (b qaH qaH) (g qaI (a Wx qaJ)))
abbrev qaL:=C 12 (B 9 (b Wr Wr) (B 9 Wr (C 5 (m F2 F2) (j F2 (m Ws F2))))) (r (g (l qaD (l qaD (g (n (c F3 F3) (h F3 F4)) qaE))) (f (d (e VM lC) (a Ww Ww)) (a qaG qaG))) (j qaK qaK))
abbrev yX:=a uZ b3
abbrev yY:=e q5 yX
abbrev Wy:=e (a VE q5) yY
abbrev fG:=i (a Cc Fs) (e (e uP mI) (a p7S g1))
abbrev F5:=j Wy fG
abbrev mO:=C 5 (m Wy Wy) F5
abbrev yZ:=C 9 mO mO
abbrev qaM:=C 5 F5 F5
abbrev y0:=C 19 yZ (C 10 mO qaM)
abbrev qaN:=B 37 y0 y0
abbrev F6:=B 18 yZ yZ
abbrev F7:=q fG fG
abbrev Wz:=o fQ gY
abbrev F8:=W cE fQ
abbrev qaO:=q lI (l lI fM)
abbrev WA:=o qaO iV
abbrev qaP:=g (a (a (o eK Wz) (d q8 q8)) v2) (a (g (a F8 F8) WA) v2)
abbrev qaQ:=w qaP qaP
abbrev WB:=d AJ AJ
abbrev qaR:=e Ep Ep
abbrev WC:=F 4 WB (D 2 Tg qaR)
abbrev g2:=d fC l9
abbrev WD:=a g2 iV
abbrev WE:=a iV WD
abbrev WF:=a WE v2
abbrev qaS:=a (A 8 (A 4 pGO WC) (A 4 WC WC)) (c WF WF)
abbrev qaT:=C 46 F6 (E 40 F7 (A 24 (C 8 qaQ qaQ) (C 12 qaS qaS)))
lemma qaU:Aug 1 2 35 0 42 14 0:=matrix_leaf (by decide)
lemma qaV:Aug 1 2 71 0 92 25 0:=matrix_leaf (by decide)
abbrev WG:=j fG fG
abbrev qaW:=C 36 (C 18 yZ yZ) (C 21 (C 12 (k (a (a (d qaU qaU) VK) (d qaV qaV)) fG) (r WG WG)) (C 11 qaM (r F5 WG)))
lemma WH:Aug 1 17 141 0 374 119 0:=matrix_leaf (by decide)
abbrev qaX:=e oQ oQ
abbrev qaY:=a yR a3
abbrev WI:=t yY yY
abbrev WJ:=g (c (e (i B8 qaX) pxI) (a qaY qaY)) (u yY WI)
abbrev F9:=B 9 WJ (E 6 fG F7)
lemma WK:Aug 1 5 141 0 110 119 0:=matrix_leaf (by decide)
abbrev qaZ:=E 15 (b WK (b WK WK)) F9
abbrev y1:=D 15 qaZ qaZ
abbrev qa0:=C 60 (B 51 (b WH (b WH WH)) (C 30 (D 15 WJ F9) (D 15 F9 F9))) (C 30 y1 y1)
lemma rA:Aug 1 9 141 0 198 119 0:=matrix_leaf (by decide)
abbrev qa1:=B 9 rA mO
abbrev Ga:=B 9 rA (B 9 rA qa1)
abbrev qa2:=B 18 F6 (C 9 Ga Ga)
abbrev fH:=a BD cW
abbrev Gb:=f h7 fH
abbrev WL:=f h7 Gb
abbrev qa3:=b l7 l7
abbrev qa4:=n hT fZ
lemma rjM:Aug 1 4 35 0 72 17 0:=matrix_leaf (by decide)
abbrev qa5:=o d7 i8
abbrev qa6:=a l7 l7
abbrev qa7:=c (i (b WL WL) (i qa3 (t qa4 qa4))) (f rjM (a (a (h gY gY) (b qa5 qa5)) (b qa6 qa6)))
lemma qa8:Aug 1 5 35 0 90 17 0:=matrix_leaf (by decide)
abbrev qa9:=b qa8 qa8
abbrev qbA:=b qa9 qa9
lemma WM:Aug 1 5 17 0 51 0 2:=matrix_leaf (by decide)
abbrev qbB:=b WM WM
lemma rB:Aug 1 2 18 0 6 15 0:=matrix_leaf (by decide)
abbrev qbC:=a qbB (f rB (d gD gD))
abbrev qbD:=b WM qbB
lemma rjN:Aug 1 5 18 0 36 0 3:=matrix_leaf (by decide)
lemma Gc:Aug 1 2 18 0 12 12 0:=matrix_leaf (by decide)
abbrev rC:=b kP h1
abbrev qbE:=n (O 0 b8 nT) rC
lemma rjO:Aug 1 2 71 0 22 60 0:=matrix_leaf (by decide)
abbrev WN:=t rjO yY
abbrev qbF:=m WN (s WN WN)
lemma qbG:Aug 1 6 8 0 42 1 0:=matrix_leaf (by decide)
abbrev qbH:=b qbG qbG
abbrev qbI:=n (h cJ qbH) (h eX eX)
lemma WO:Aug 1 3 35 0 35 0 2:=matrix_leaf (by decide)
lemma rjP:Aug 1 8 8 0 40 0 3:=matrix_leaf (by decide)
abbrev Gd:=d dC dC
abbrev WP:=f bT Gd
abbrev mP:=a (q Ee KP) mG
lemma jJ:Aug 1 3 18 0 27 9 0:=matrix_leaf (by decide)
abbrev rD:=b jJ jJ
abbrev Ge:=d jJ rD
abbrev qbJ:=O 0 dC pT
abbrev rjQ:=B 213 (B 72 qaW qaW) (C 102 qa0 (C 48 qa2 (C 30 (A 9 (x (i qa7 qa7) (E 5 (a qbA qbA) (D 5 (a qbC qbC) (i (g qbD (l rjN (k Gc (k Gc Ca)))) (i qbD (e qbE qbE)))))) (D 6 (b qbF (a (f VK p7G) (a qbI qbI))) (l qbF (g (f WO (a (n (b rjP (f (a bY a5) Ef)) WP) (a WP WP))) (a (c mP (c Ge Ge)) (h qbJ qbJ)))))) y1)))
lemma qbK:Aug 1 8 35 0 200 10 0:=matrix_leaf (by decide)
lemma qbL:Aug 1 2 35 0 20 25 0:=matrix_leaf (by decide)
lemma rjR:Aug 1 2 17 0 8 13 0:=matrix_leaf (by decide)
abbrev WQ:=f f5 aT
abbrev qbM:=a mH b3
lemma qbN:Aug 1 8 17 0 96 5 0:=matrix_leaf (by decide)
abbrev rE:=d gA gA
abbrev qbO:=e (m (b qbK qbK) (m (f qbL (f qbL px1)) (s Ft Ft))) (c (c (e (f rjR (a w0 qE)) (a (e dX WQ) u0)) (c qbM qbM)) (a (b qbN qbN) (c rE rE)))
abbrev qbP:=l qbO qbO
lemma rjS:Aug 1 4 17 0 4 16 0:=matrix_leaf (by decide)
abbrev qbQ:=f mM g1
abbrev qbR:=a (e QM (a pNB eB)) (f pPF a3)
lemma qbS:Aug 1 4 71 0 152 33 0:=matrix_leaf (by decide)
abbrev qbT:=b qbS qbS
abbrev qbU:=c (i (a (B 1 rjS (a (o f0 gV) hX)) (b qbQ qbQ)) (t qbR qbR)) (d qbT qbT)
abbrev qbV:=l qbU qbU
abbrev qbW:=B 9 mO mO
abbrev WR:=B 9 rA (B 9 rA (B 9 rA Ga))
abbrev y2:=O 1 n1 pK4
abbrev Gf:=f lH fE
abbrev qbX:=d rB gD
abbrev qbY:=f qbX Ge
lemma WS:Aug 1 2 35 0 28 21 0:=matrix_leaf (by decide)
abbrev qbZ:=f WS (f WS (f WS q5))
lemma rjT:Aug 1 5 71 0 125 46 0:=matrix_leaf (by decide)
lemma rjU:Aug 1 2 36 1 35 0 0:=matrix_leaf (by decide)
abbrev qb0:=a fH (d mM mM)
abbrev WT:=f VR (c qb0 qb0)
lemma qb1:Aug 1 5 70 0 140 42 0:=matrix_leaf (by decide)
lemma rjV:Aug 1 4 36 1 105 0 0:=matrix_leaf (by decide)
lemma qb2:Aug 1 4 18 0 52 5 0:=matrix_leaf (by decide)
abbrev qb3:=a (b qb2 qb2) rE
lemma WU:Aug 1 3 141 0 66 119 0:=matrix_leaf (by decide)
abbrev qb4:=k fG (k WU (q WU (l WU fG)))
lemma qb5:Aug 1 3 141 0 357 22 0:=matrix_leaf (by decide)
abbrev WV:=r (b qb5 qb5) WJ
abbrev qb6:=a yU yU
abbrev qb7:=a (a (b pGN pIO) fE) qb6
abbrev WW:=a p8E yU
abbrev WX:=e (a qb7 qb7) (e (a WW FP) (a (a (H 1 bS (b S1 t9)) fE) FP))
lemma WY:Aug 1 6 141 0 714 22 0:=matrix_leaf (by decide)
abbrev qb8:=o a4 dX
lemma qb9:Aug 1 4 17 0 48 5 0:=matrix_leaf (by decide)
lemma WZ:Aug 1 4 8 0 24 0 1:=matrix_leaf (by decide)
abbrev rF:=b WZ WZ
abbrev qcA:=d rF rF
lemma W0:Aug 1 4 9 0 27 0 1:=matrix_leaf (by decide)
abbrev qcB:=b W0 W0
abbrev qcC:=b W0 qcB
abbrev qcD:=a qcC qcC
abbrev qcE:=a (f (a qb8 pZ) (f qb9 (f qb9 (a qcA (n i2 Q1))))) (f rE (d qcD qcD))
lemma Gg:Aug 1 4 35 0 100 10 0:=matrix_leaf (by decide)
lemma qcF:Aug 1 4 17 0 51 0 1:=matrix_leaf (by decide)
abbrev qcG:=b qcF qcF
abbrev qcH:=a (n wX fZ) qcB
abbrev qcI:=i (d qcG qcG) (t qcH qcH)
abbrev qcJ:=A 4 (s qcE qcE) (w (f Gg (f Gg (f Gg (f Gg (a (a qcA (n i2 pKN)) (d Wc Wc)))))) (m qcI qcI))
lemma rjW:Aug 1 4 17 0 0 17 0:=matrix_leaf (by decide)
lemma rjX:Aug 1 4 17 0 0 0 4:=matrix_leaf (by decide)
abbrev qcK:=b rjW rjX
abbrev Gh:=c dU dU
abbrev W1:=a gL Gh
abbrev qcL:=a W1 xA
abbrev W2:=d cB cB
abbrev g3:=a b4 pA8
lemma qcM:Aug 1 2 10 0 20 0 0:=matrix_leaf (by decide)
abbrev qcN:=a g3 (d qcM qcM)
lemma rjY:Aug 1 4 20 0 60 0 1:=matrix_leaf (by decide)
lemma rjZ:Aug 1 4 20 0 60 5 0:=matrix_leaf (by decide)
abbrev qcO:=f qcN (b rjY rjZ)
lemma qcP:Aug 1 6 9 0 45 0 1:=matrix_leaf (by decide)
abbrev Gi:=n aI poW
abbrev qcQ:=b qcP (b qcP Gi)
abbrev qcR:=a qcQ qcQ
abbrev qcS:=f (i (e qcK (a (a gL hN) xA)) (e qcL qcL)) (a (a (b w7 (b w7 (f cB W2))) (b qcO qcO)) (a qcR qcR))
abbrev qcT:=q qcS qcS
abbrev qcU:=e (d gB gB) (a W1 yT)
abbrev qcV:=t qcU qcU
abbrev qcW:=m qcV qcV
abbrev qcX:=a lW lW
abbrev qcY:=d qcX qcX
abbrev qcZ:=a q8 q8
abbrev W3:=a (g Po WA) v2
abbrev qc0:=w (a W3 WF) (D 2 WI WI)
abbrev qc1:=A 18 (C 10 (A 4 qcW qcW) (C 10 (a (a (o cE qcY) (d qcZ qcZ)) (a WE WE)) (A 5 W3 W3))) (C 9 qc0 qc0)
abbrev W4:=C 111 (B 72 (C 9 WR WR) (B 36 F6 F6)) (E 96 (j (r F7 F7) (f fG (b WY (b WY WY)))) (B 72 (A 12 (B 6 qcJ qcJ) (r qcT qcT)) (B 36 qc1 qc1)))
abbrev rj0:=B 756 (F 357 (B 312 (F 42 (F 21 qaC qaC) (F 21 qaL qaL)) (C 164 (B 74 qaN qaN) (B 82 qaT qaT))) rjQ) (F 402 (C 201 (C 84 (D 45 (A 12 (B 6 qbP qbP) (D 6 qbV qbV)) (D 9 (B 18 qbW qbW) WR)) (B 51 (C 15 (B 9 mO Ga) (D 12 (t (e (a (a (a (O 1 c0 y2) Gf) qbY) (b FH qbZ)) (B 1 rjT (e qbZ (f rjU (f p41 (a iG iG)))))) (e (b (a WT WT) (b qb1 qb1)) (e (b WT (b FH FH)) (f rjV (d qb3 qb3))))) (B 6 qb4 qb4))) (C 21 y1 (D 15 WV (B 9 WV (l WV (u WX (t WX WX)))))))) W4) (C 201 W4 W4))
lemma rj1:Aug 1 6 141 0 390 76 0:=matrix_leaf (by decide)
abbrev mQ:=g (a uH (a Wu Wu)) (g F1 p9R)
abbrev W5:=q mQ mQ
abbrev y3:=r W5 W5
lemma rj2:Aug 1 9 17 0 34 0 7:=matrix_leaf (by decide)
abbrev qc2:=b rj2 (c fH (f h7 (f h7 (f h7 WL))))
abbrev W6:=f a3 qaJ
abbrev W7:=a aE aG
lemma qc3:Aug 1 2 3 0 3 2 0:=matrix_leaf (by decide)
abbrev W8:=d b5 qc3
abbrev W9:=a (a (h W8 aD) a0) a9
lemma rj3:Aug 1 3 71 0 87 42 0:=matrix_leaf (by decide)
lemma y4:Aug 1 3 141 0 195 76 0:=matrix_leaf (by decide)
abbrev Xa:=k y4 (q y4 mQ)
abbrev qc4:=k y4 Xa
abbrev qc5:=O 3 aI lZ
abbrev y5:=b uI pO7
abbrev qc6:=A 6 qaB (g (a (g iM Mw) W6) (a (a (H 3 aI qc5) y5) W6))
abbrev qc7:=C 9 qc6 qc6
abbrev Gj:=E 24 mQ (C 12 y3 y3)
lemma Xb:Aug 1 9 141 0 684 65 0:=matrix_leaf (by decide)
abbrev Xc:=b Xb (b Xb Xb)
abbrev Xd:=E 12 mQ y3
abbrev qc8:=E 6 y4 W5
abbrev qc9:=C 39 (C 21 Gj (C 15 (j Xa Xa) (E 15 y4 Xd))) (C 12 Gj (C 12 Xc (r qc8 qc8)))
abbrev Xe:=b h9 h9
lemma y6:Aug 1 9 9 0 36 0 5:=matrix_leaf (by decide)
abbrev Xf:=b y6 y6
abbrev qdA:=b Xf Xf
abbrev Xg:=d y6 (b qdA qdA)
abbrev qdB:=O 0 (b Xe Xe) Xg
lemma Xh:Aug 1 6 18 0 54 0 3:=matrix_leaf (by decide)
abbrev qdC:=b Xh Xh
abbrev Xi:=c a3 qdC
lemma Xj:Aug 1 2 18 1 17 0 0:=matrix_leaf (by decide)
abbrev Xk:=u mM (t Xj Xj)
abbrev qdD:=q Xk mP
abbrev qdE:=D 9 Xi (B 9 Xi (B 9 Xi (C 5 (D 2 Xk Xk) qdD)))
abbrev qdF:=A 9 qdB qdE
abbrev Xl:=b fT fT
lemma Gk:Aug 1 5 9 0 27 0 2:=matrix_leaf (by decide)
abbrev rG:=d bT dC
abbrev Gl:=b Gk rG
abbrev qdG:=C 37 y0 y0
lemma Xm:Aug 1 37 141 0 814 119 0:=matrix_leaf (by decide)
abbrev qdH:=B 37 Xm (B 37 Xm (B 37 Xm y0))
abbrev qdI:=B 453 (F 174 (C 84 (C 48 (C 21 (E 24 rj1 (B 12 y3 y3)) (B 9 (A 6 (g (g qc2 (c mP W6)) (g qc2 qaE)) (j (d (i (e W7 W9) (e W9 W9)) (a (a lF a3) (a a3 a3))) (k rj3 (g qaI (d (e qaX p4V) (a Fr Fr)))))) qa1)) (C 36 (D 6 (j mQ mQ) (q qc4 qc4)) (B 18 qc7 qc7))) (C 30 (B 27 Gj Gj) (C 30 (b Xc Xc) (B 15 Xd Xd)))) (B 87 qc9 qc9)) (F 222 (C 111 (C 66 qa2 (C 30 (A 27 (a qdF (a qdB (h Xg Xg))) (A 18 qdF (A 9 (G 9 (d (b y6 Xf) (O 0 f3 (d Xl Xl))) (D 9 Xe (B 9 y6 (c (H 8 eK (A 4 Ph Ph)) Gl)))) qdE))) y1)) qa0) (B 74 (B 74 qdG qdG) (C 37 qdH qdH)))
lemma rwJ:Aug 59 141 197 4149 0 0 0:=H 3117 rjJ (B 1608 rj0 (B 804 qdI qdI))
abbrev y7:=a lR lR
abbrev Xn:=a Dq Dq
abbrev qdJ:=a Xn Xn
abbrev Xo:=D 2 iL (n nD aE)
abbrev qdK:=a Xo lR
abbrev qdL:=a m9 aP
abbrev qdM:=e A2 qdL
abbrev rH:=a pn6 aC
abbrev qdN:=e cM rH
abbrev qdO:=a qH qH
abbrev Xp:=d (e qdM qdN) (a (a tB qdO) (a cM poU))
abbrev qdP:=Z 12 0 0 (U (V (U dX))) p8
abbrev qdQ:=a i2 qdP
abbrev Gm:=T 0 d8 d8
lemma qdR:Aug 1 7 24 0 48 0 5:=matrix_leaf (by decide)
lemma rj4:Aug 1 4 11 0 0 11 0:=matrix_leaf (by decide)
lemma rj5:Aug 1 4 11 0 0 0 4:=matrix_leaf (by decide)
abbrev qdS:=b rj4 rj5
abbrev qdT:=a S2 aK
abbrev Xq:=a j6 j6
abbrev qdU:=a Xq Xq
abbrev qdV:=e (a qdS gH) (c qdT qdU)
abbrev qdW:=B 1 qdV qdV
abbrev qdX:=w (g (d (a (o fR (f gG eO)) pYH) (T 0 qdQ (a mD mD))) (b (c Kq (c Gm Gm)) (b qdR qdR))) (D 2 qdW qdW)
lemma qdY:Aug 1 5 15 0 30 9 0:=matrix_leaf (by decide)
abbrev qdZ:=b p5W (b qdY qdY)
abbrev Xr:=c El El
lemma rj6:Aug 1 6 15 0 36 9 0:=matrix_leaf (by decide)
abbrev Xs:=c Qg Qg
lemma rj7:Aug 1 4 6 1 10 0 1:=matrix_leaf (by decide)
abbrev qd0:=a (a (b rj7 (f BX aZ)) u5) pAW
abbrev qd1:=m (a (h (O 0 (o Vj (d V4 aX)) jC) Xs) (h Xs Xs)) (s qd0 qd0)
abbrev qd2:=k (a iC kE) Vv
abbrev mR:=h jC jC
abbrev qd3:=a p2U mR
abbrev Xt:=Z 2 0 0 (U (V (U bW))) a5
abbrev qd4:=a Xt Xt
abbrev Xu:=a qd4 qd4
abbrev qd5:=a (a (a pCJ dE) NL) (a Xu Xu)
abbrev qd6:=b LD LD
lemma qd7:Aug 1 5 12 0 24 0 3:=matrix_leaf (by decide)
abbrev qd8:=b qd7 qd7
abbrev Xv:=b qd8 qd8
abbrev qd9:=h B5 B5
abbrev qeA:=d Om (a qd9 qd9)
lemma Xw:Aug 1 4 6 0 4 5 0:=matrix_leaf (by decide)
lemma Gn:Aug 1 4 5 0 12 2 0:=matrix_leaf (by decide)
abbrev Go:=O 0 a4 oN
abbrev Xx:=B 1 Gn Go
lemma Xy:Aug 1 5 12 0 12 0 4:=matrix_leaf (by decide)
abbrev qeB:=f cU aY
abbrev mS:=e hN qeB
abbrev qeC:=b pD pD
abbrev Xz:=a g2 g2
abbrev qeD:=i Xz (i iU Po)
abbrev qeE:=A 4 (a (a (d mS qeC) qcY) (a WD WD)) (i qeD qeD)
lemma rj8:Aug 1 3 189 0 204 121 0:=matrix_leaf (by decide)
abbrev XA:=a p2O aE
abbrev qeF:=e Bg (a (a XA aZ) d4)
abbrev Gp:=a eF aP
abbrev jK:=a d4 d4
lemma qeG:Aug 1 3 189 0 177 130 0:=matrix_leaf (by decide)
abbrev qeH:=e pU rH
abbrev XB:=a pU jK
abbrev qeI:=a hM aC
abbrev qeJ:=e qeI rH
abbrev Gq:=a (f sU a8) aC
abbrev qeK:=q qeG (l qeG (i (a qeH XB) (e qeJ (a Gq jK))))
abbrev qeL:=a aN aC
lemma rj9:Aug 1 3 95 0 90 65 0:=matrix_leaf (by decide)
abbrev Gr:=o p7W bS
lemma rkA:Aug 1 4 189 0 36 180 0:=matrix_leaf (by decide)
abbrev qeM:=a nE Xu
abbrev qeN:=e (a (e nE sT) qeM) (e qeM (a sT KR))
abbrev qeO:=i nE (i a8 Ky)
abbrev XC:=z p8 EL
abbrev XD:=b Ol Ol
abbrev XE:=d XD XD
abbrev qeP:=a XC XE
abbrev qeQ:=a EL mD
abbrev qeR:=a Fx qdP
abbrev qeS:=d (m AE AE) (a qeP (a qeR qeR))
abbrev qeT:=i N5 (i Pz (f AW mD))
abbrev qeU:=A 8 (A 4 (d (m qeO qeO) (a qeP (a qeQ qeQ))) qeS) (A 4 qeS (i qeT qeT))
lemma rkB:Aug 1 2 189 0 66 156 0:=matrix_leaf (by decide)
abbrev y8:=a o9 aK
abbrev qeV:=e y8 qdT
abbrev XF:=a qeV (a y8 qdU)
abbrev Gs:=t XF XF
abbrev qeW:=u XF Gs
abbrev qeX:=a nP aC
abbrev qeY:=i qeJ (e qeX qeX)
abbrev qeZ:=a XB (a jK jK)
abbrev XG:=c qeY qeZ
abbrev qe0:=g qeW XG
abbrev qe1:=C 18 (E 12 rkB (r qe0 qe0)) (A 9 (C 5 (m Gs Gs) (j Gs qeW)) (j (j qeY XG) (j qeZ XG)))
lemma Gt:Aug 1 3 189 0 81 162 0:=matrix_leaf (by decide)
abbrev g4:=z fF bB
abbrev g5:=T 0 bB bB
abbrev XH:=a g4 g5
abbrev XI:=a g5 g5
abbrev qe2:=d qdM (a XH XI)
abbrev Gu:=i aP kB
abbrev XJ:=a s7 aP
abbrev y9:=a jE bB
abbrev qe3:=a g5 y9
abbrev Gv:=A 5 (i qe2 qe2) (g (d (i tB (i kD kB)) (a (a g4 f8) XI)) (d (e Gu XJ) (a qe3 qe3)))
abbrev qe4:=a cM qdO
lemma rkC:Aug 1 3 24 0 0 0 3:=matrix_leaf (by decide)
lemma rkD:Aug 1 3 24 0 0 24 0:=matrix_leaf (by decide)
abbrev XK:=b rkC rkD
abbrev qe5:=e (e cM Gq) (a rH XK)
abbrev XL:=a uC g5
abbrev qe6:=d (e A2 XJ) (a XL XI)
abbrev jL:=z c0 bB
abbrev qe7:=a jL g5
abbrev qe8:=a (z Gr bB) g5
abbrev rkE:=C 108 (C 51 (A 27 (B 16 (r (k (i (a (a (a (d iL (o qc3 aU)) lR) y7) qdJ) (a (a qdK y7) qdJ)) Xp) (j Xp Xp)) (A 8 qdX qdX)) (B 15 (A 6 (g (v (c qdZ Xr) (c (l rj6 (k pX DI)) Xr)) qd1) (g (h (c qd2 Xr) (c qd3 qd3)) qd1)) (C 10 (E 5 (c qd5 qd5) (g (i (b qd6 qd6) (i Xv qeA)) (e (i Xv (i (f Xw mD) (L 1 Xx Xx))) (a (b Bw (b Xy Xy)) Xv)))) (D 5 qeE qeE)))) (B 36 (C 9 (k (q rj8 (i (a qeF (a Gp j4)) (e qeF (a (a (a (n W8 aX) aY) aC) jK)))) qeK) (j (g (d (e (e n0 rH) qeH) (a XB (a qeL jK))) (k rj9 (g (a pwX (a f8 f8)) (e (i f8 (e Gr Gr)) (a (a Gr bB) f8))))) qeK)) (E 32 (B 4 rkA (m qeN qeN)) (C 16 qeU qeU)))) (B 78 qe1 (B 48 qe1 (C 27 (C 12 (E 9 (b Gt Gt) Gv) (E 9 (l Gt (i (a qdN qe4) qe5)) (A 5 (i qe6 qe6) (q qe5 (i (e qe7 (a (z (z (d UA c8) cO) bB) g5)) (e qe8 qe8)))))) (C 18 Gv (E 18 Gt (C 9 Gv Gv))))))
abbrev qe9:=e qeL Gq
abbrev qfA:=i (a qe9 (a Gp jK)) (e qe9 (a qdL jK))
abbrev qfB:=a hQ aK
abbrev XM:=a aK aK
abbrev Gw:=a qfB XM
abbrev XN:=e (a (e (a d9 aK) Lb) Gw) (e Gw (a Lb XM))
abbrev XO:=D 2 XN XN
abbrev qfC:=C 8 (w qfA XO) (w XO XO)
abbrev XP:=a m8 d4
abbrev qfD:=a KG aP
abbrev rI:=d Qp Qq
abbrev XQ:=a y9 y9
abbrev qfE:=a (a rI g5) XQ
abbrev qfF:=f (e XP qfD) qfE
abbrev qfG:=a uL uL
abbrev XR:=O 0 f4 e3
abbrev qfH:=a XR pEF
abbrev XS:=A 5 (i qfF qfF) (g (i (a DT qfG) (e qfH qfH)) (f (e AX Gq) (a XQ (a y9 f8))))
abbrev qfI:=D 9 XS XS
abbrev Gx:=C 27 qfI (E 18 XS qfI)
abbrev qfJ:=B 45 qfC Gx
abbrev qfK:=E 150 (B 60 qfJ qfJ) (D 105 Gx (B 90 qfC (B 45 Gx Gx)))
abbrev qfL:=B 270 qfK qfK
lemma rkF:Aug 1 3 23 0 3 22 0:=matrix_leaf (by decide)
abbrev Gy:=a dZ cC
abbrev qfM:=h gQ gQ
abbrev XT:=a qfM qfM
abbrev qfN:=a (b rkF Gy) (a XT XT)
lemma rkG:Aug 1 3 95 0 21 88 0:=matrix_leaf (by decide)
abbrev qfO:=a m8 aP
abbrev qfP:=a nP aP
abbrev qfQ:=g (a qfN qfN) (l rkG (i (a qfO XK) (e qfP qfP)))
lemma qfR:Aug 1 3 94 0 21 87 0:=matrix_leaf (by decide)
abbrev qfS:=b qfR qfR
abbrev qfT:=h rG pT
abbrev Gz:=h Gd Gd
abbrev XU:=C 9 (q qfQ qfQ) (A 6 (j (d qfS qfS) (d (e (i Gy Gu) (e cM XJ)) (a qfE (a (a jL f8) XQ)))) (g (g (a qfT Gz) (a (h Mj Gd) Gz)) (a (a (h Mj pT) Gz) (a (h rG (f bT rG)) Gz))))
abbrev qfU:=B 15 XU XU
lemma qfV:Aug 1 2 47 0 70 12 0:=matrix_leaf (by decide)
lemma qfW:Aug 1 2 23 0 38 4 0:=matrix_leaf (by decide)
abbrev GA:=a (d qfV qfV) (a (d qfW qfW) tM)
lemma qfX:Aug 1 2 95 0 146 22 0:=matrix_leaf (by decide)
abbrev qfY:=a GA (d qfX qfX)
lemma qfZ:Aug 1 6 95 0 438 22 0:=matrix_leaf (by decide)
abbrev qf0:=j (f XN (d qfY qfY)) (c qfA (a (f GA (d GA GA)) (b qfZ qfZ)))
abbrev qf1:=x qf0 qf0
abbrev qf2:=B 10 qf1 qf1
abbrev qf3:=C 40 (D 60 XU (B 30 qfU qfU)) (D 20 qf2 qf2)
abbrev qf4:=o bI hS
lemma rkH:Aug 1 7 12 0 0 0 7:=matrix_leaf (by decide)
lemma rkI:Aug 1 7 12 0 0 12 0:=matrix_leaf (by decide)
abbrev qf5:=a qf4 (b rkH rkI)
abbrev XV:=o eK F8
abbrev qf6:=a XV g2
abbrev zA:=h g2 g2
abbrev GB:=f Tg WB
abbrev qf7:=Z 8 0 0 (V (U wC)) (U (V (U wC)))
abbrev qf8:=F 2 Ok (m (a qf7 qf7) (D 2 XD Om))
abbrev qf9:=A 4 (w (b qf5 qf5) (i (s qf6 qf6) (F 2 zA GB))) (F 2 qf8 qf8)
abbrev XW:=o eK gY
abbrev XX:=s dG dG
abbrev qgA:=c Gw Gw
abbrev qgB:=c (A 4 (a (a XW iV) Xz) (D 4 On (i XX XX))) (b qgA qgA)
abbrev qgC:=C 10 qf9 (C 5 qgB qgB)
lemma XY:Aug 1 4 23 0 23 0 3:=matrix_leaf (by decide)
abbrev qgD:=b XY XY
abbrev XZ:=d qgD qgD
abbrev qgE:=H 1 Qd Ep
abbrev qgF:=a qeB dS
abbrev qgG:=h Wz Wz
abbrev qgH:=C 10 qf9 (A 6 (w (c XZ XZ) (Y 19 0 4 XZ (U (D 4 pp0 (i (i wC qgE) K2))))) (F 4 (F 2 (h zA zA) (Y 10 0 2 XE (U (t qgF qgF)))) (w (a qgG qgG) (i GB GB))))
abbrev qgI:=F 36 (B 18 qgC qgC) (B 18 qgH qgH)
abbrev qgJ:=a y8 XM
lemma rkJ:Aug 1 4 11 0 8 9 0:=matrix_leaf (by decide)
lemma qgK:Aug 1 5 24 0 24 0 4:=matrix_leaf (by decide)
abbrev X0:=a a5 dI
abbrev GC:=a X0 aK
abbrev qgL:=e (d GC GC) (a (a (h fR fY) dS) gH)
abbrev qgM:=t qgL qgL
lemma X1:Aug 1 6 8 0 18 5 0:=matrix_leaf (by decide)
abbrev qgN:=b X1 X1
abbrev qgO:=i (b pB7 N2) (F 2 (b qgN qgN) GB)
abbrev GD:=Z 10 0 0 (V (U fQ)) (U gY)
abbrev qgP:=h fR dK
abbrev qgQ:=F 2 (h GD GD) (Z 4 0 2 (V EL) (V (U (t qgP qgP))))
lemma qgR:Aug 1 6 16 0 18 13 0:=matrix_leaf (by decide)
abbrev qgS:=b (c (g lM iS) QL) (a (c cB (c cB cB)) (b qgR qgR))
lemma rkK:Aug 1 12 15 0 12 14 0:=matrix_leaf (by decide)
abbrev X2:=F 2 aD nD
abbrev qgT:=O 1 X2 E5
abbrev GF:=b Nv o4
abbrev qgU:=f (d dJ dJ) (a GF GF)
abbrev qgV:=j (j qgS qgS) (a (l rkK (h (j tH (a qgT Tl)) pEH)) (h qgU qgU))
abbrev qgW:=A 18 (C 10 (w (E 4 (c qgJ qgJ) (i (i (f rkJ qdQ) qeA) (B 2 (b qgK qgK) (e Bw Bw)))) (D 2 qgM qgM)) (A 6 (m qgO qgO) (F 4 (m (a zA zA) (i (W GD GD) (Z 2 0 2 (V mD) (V (U (t nH nH)))))) (F 2 qgQ qgQ)))) (F 9 qgV qgV)
abbrev qgX:=B 36 qgW qgW
abbrev qgY:=A 144 (F 72 qgI qgI) (C 72 qgX qgX)
abbrev qgZ:=B 806 (C 540 qfL qfL) (B 576 (C 115 qf3 qf3) (B 288 qgY qgY))
lemma rwK:Aug 61 131 189 3985 0 0 0:=E 3772 rkE (C 1886 qgZ qgZ)
lemma qg0:Aug 1 4 115 0 60 100 0:=matrix_leaf (by decide)
abbrev X3:=a Fe (a dE Pe)
abbrev qg1:=g (k (a jG (a aH (a hP aW))) (i (a (a pR8 pY) DS) (t Fe Fe))) (u X3 (t X3 X3))
abbrev qg2:=E 12 (b qg0 qg0) (B 6 qg1 qg1)
lemma rkL:Aug 1 2 115 0 153 39 0:=matrix_leaf (by decide)
lemma qg3:Aug 1 4 57 0 76 38 0:=matrix_leaf (by decide)
lemma qg4:Aug 1 2 29 0 38 10 0:=matrix_leaf (by decide)
abbrev qg5:=a (d qg4 qg4) (a dT pJZ)
abbrev qg6:=a (b qg3 qg3) (c qg5 qg5)
abbrev GG:=d cI cI
abbrev qg7:=h GG pRT
abbrev qg8:=h qg7 qg7
lemma X4:Aug 1 3 29 0 39 16 0:=matrix_leaf (by decide)
abbrev qg9:=b X4 X4
abbrev qhA:=g (a qg8 qg8) (j (d qg9 qg9) (k X4 (g vE Vv)))
lemma rkM:Aug 1 9 58 0 171 39 0:=matrix_leaf (by decide)
lemma qhB:Aug 1 2 58 0 40 38 0:=matrix_leaf (by decide)
abbrev qhC:=e PI (a (n eE (X 5 0 0 eC (V eC))) p7I)
abbrev qhD:=l rkM (m (E 1 qhB (E 1 qhB (a (e aH Pv) (a aH (a j6 bL))))) (e qhC qhC))
lemma X5:Aug 1 18 115 0 270 100 0:=matrix_leaf (by decide)
lemma X6:Aug 1 5 7 0 14 0 3:=matrix_leaf (by decide)
abbrev GH:=b X6 (b X6 X6)
abbrev GI:=a GH GH
abbrev qhE:=o f4 uN
abbrev qhF:=a c4 c4
abbrev X7:=z h8 l4
abbrev qhG:=f o0 oJ
abbrev X8:=A 5 (i (i GI (e qhE qhE)) (d (i qhF pTR) (z X7 QW))) (i (g GI (f p1 x2)) (i GI (i uS qhG)))
abbrev qhH:=E 18 X8 (D 9 X8 X8)
abbrev qhI:=C 54 (C 12 (D 12 qg2 qg2) (B 12 (f rkL (c qg6 qg6)) (A 6 (l qhA qhA) (l qhD qhD)))) (B 54 X5 (B 54 X5 (B 54 X5 (C 27 qhH qhH))))
abbrev qhJ:=B 90 qhI qhI
lemma rkN:Aug 1 2 16 0 4 14 0:=matrix_leaf (by decide)
lemma X9:Aug 1 4 8 0 24 2 0:=matrix_leaf (by decide)
abbrev qhK:=f pJ1 (b WZ X9)
abbrev zB:=c fH (c fH fH)
abbrev rJ:=a (f rkN (a qhK qhK)) (f h7 zB)
abbrev qhL:=c rJ rJ
abbrev Ya:=i aO (i aE vQ)
abbrev qhM:=i qB Ya
abbrev mT:=T 1 aJ k9
abbrev Yb:=i (a (n s0 SY) xR) (s mT mT)
abbrev qhN:=r rJ (j qhM Yb)
abbrev qhO:=F 12 (c qhL qhL) (r qhN (r rJ (j Yb Yb)))
lemma qhP:Aug 1 14 16 0 126 7 0:=matrix_leaf (by decide)
abbrev qhQ:=b qhP qhP
lemma rkO:Aug 1 2 14 0 6 11 0:=matrix_leaf (by decide)
abbrev qhR:=c (k rkO PR) pNK
lemma qhS:Aug 1 16 29 0 261 0 7:=matrix_leaf (by decide)
abbrev qhT:=e aH pHH
lemma qhU:Aug 1 2 28 0 42 7 0:=matrix_leaf (by decide)
lemma qhV:Aug 1 2 15 0 24 3 0:=matrix_leaf (by decide)
abbrev qhW:=a (d qhU qhU) (a dT (d qhV qhV))
abbrev qhX:=a qV (a aH dN)
abbrev qhY:=a (a tX w1) (a tX yL)
lemma qhZ:Aug 1 4 27 0 54 0 2:=matrix_leaf (by decide)
abbrev Yc:=b qhZ qhZ
lemma qh0:Aug 1 2 57 0 30 42 0:=matrix_leaf (by decide)
lemma rkP:Aug 1 4 14 0 28 7 0:=matrix_leaf (by decide)
abbrev qh1:=b rkP Qz
abbrev qh2:=a qh1 (a wM rF)
abbrev qh3:=a gM pz9
lemma rkQ:Aug 1 9 57 0 228 0 5:=matrix_leaf (by decide)
lemma qh4:Aug 1 3 27 0 18 21 0:=matrix_leaf (by decide)
lemma rK:Aug 1 3 27 0 54 0 1:=matrix_leaf (by decide)
lemma rkR:Aug 1 4 30 0 90 0 1:=matrix_leaf (by decide)
abbrev Yd:=a h8 h8
abbrev qh5:=C 9 (l (a (F 6 qhQ (v qhR qhR)) (b qhS qhS)) (c (c (i (a (a (n fR pWY) pY) p1Y) (t qhT qhT)) (d qhW qhX)) (f qhW (c qhY qhY)))) (r (d (d (g Yc (a pUJ Pl)) (f qh0 (f qh0 qhX))) (a (d qh2 qh2) (a Oh (d qh3 qh3)))) (B 6 rkQ (r (a (d qh4 (d yE (b rK yE))) (b rkR (d v0 v0))) (g (f (e mE Fa) (a pZ9 Yd)) (f (g qhF p1) (a Yd QW))))))
lemma qh6:Aug 1 14 33 0 308 11 0:=matrix_leaf (by decide)
abbrev qh7:=b qh6 qh6
lemma zC:Aug 1 2 33 0 22 22 0:=matrix_leaf (by decide)
lemma qh8:Aug 1 3 33 0 33 22 0:=matrix_leaf (by decide)
lemma rkS:Aug 1 3 33 0 33 0 2:=matrix_leaf (by decide)
abbrev qh9:=b qh8 rkS
abbrev qiA:=f zC qh9
abbrev rL:=a cJ cJ
abbrev GJ:=g aB i5
lemma Ye:Aug 1 5 33 0 110 11 0:=matrix_leaf (by decide)
lemma jM:Aug 1 2 33 0 33 0 1:=matrix_leaf (by decide)
abbrev jN:=a (d CB CB) fH
abbrev mU:=f jM jN
lemma Yf:Aug 1 3 33 0 66 11 0:=matrix_leaf (by decide)
abbrev mV:=d Yf (b Yf Yf)
abbrev qiB:=d mU mV
abbrev zD:=f mU qiB
abbrev qiC:=c (f (g rL GJ) (b Ye (b Ye Ye))) zD
abbrev Yg:=c jN jN
abbrev qiD:=c Yg Yg
abbrev qiE:=f jM qiD
lemma rkT:Aug 1 2 15 1 14 0 0:=matrix_leaf (by decide)
abbrev qiF:=f rkT kS
abbrev qiG:=i (d qW qW) (t qiF qiF)
abbrev qiH:=m qiG qiG
lemma rkU:Aug 1 8 29 0 80 19 0:=matrix_leaf (by decide)
abbrev qiI:=e yA pS
abbrev qiJ:=D 2 qiI qiI
lemma rkV:Aug 1 9 29 0 117 16 0:=matrix_leaf (by decide)
lemma qiK:Aug 1 3 29 0 66 7 0:=matrix_leaf (by decide)
lemma qiL:Aug 1 14 33 0 280 13 0:=matrix_leaf (by decide)
lemma qiM:Aug 1 7 33 0 140 13 0:=matrix_leaf (by decide)
abbrev GK:=a i8 i8
abbrev rM:=e i1 gF
abbrev Yh:=s rM rM
lemma qiN:Aug 1 5 33 0 100 13 0:=matrix_leaf (by decide)
abbrev qiO:=c rM (b qiN qiN)
lemma qiP:Aug 1 3 33 0 60 13 0:=matrix_leaf (by decide)
lemma qiQ:Aug 1 8 33 0 160 13 0:=matrix_leaf (by decide)
abbrev qiR:=F 4 (m (b qiL qiL) (m (b qiM qiM) (m (a GK pAA) Yh))) (m (s qiO qiO) (c (m (b qiP qiP) Yh) (b qiQ qiQ)))
abbrev qiS:=B 6 qiR qiR
lemma qiT:Aug 1 4 7 0 16 3 0:=matrix_leaf (by decide)
abbrev qiU:=d pS0 (b qiT qiT)
abbrev Yi:=L 1 qiU qiU
lemma rkW:Aug 1 7 9 0 18 0 5:=matrix_leaf (by decide)
abbrev Yj:=k b1 QD
abbrev Yk:=k b1 Yj
abbrev Yl:=O 3 b1 Yk
abbrev qiV:=v h8 (H 3 b1 Yl)
lemma zE:Aug 1 5 33 0 60 21 0:=matrix_leaf (by decide)
abbrev qiW:=d (A 5 (i Yi Yi) (g Yi (l rkW qiV))) (f zE (d zE (b zE (b zE (b zE (a w9 (a l6 gK)))))))
lemma rkX:Aug 1 15 33 0 210 19 0:=matrix_leaf (by decide)
abbrev qiX:=f qA Rl
abbrev qiY:=f e1 u1
abbrev qiZ:=t qiY qiY
abbrev qi0:=F 4 (h (t qA (n hE pEB)) qiX) (m qiZ qiZ)
lemma qi1:Aug 1 2 7 0 4 5 0:=matrix_leaf (by decide)
abbrev Ym:=E 1 qi1 pA
abbrev GM:=d f4 wB
abbrev Yn:=L 1 aT GM
abbrev qi2:=o aT (a b2 b2)
lemma rkY:Aug 1 7 17 0 35 12 0:=matrix_leaf (by decide)
lemma rkZ:Aug 1 2 17 0 10 12 0:=matrix_leaf (by decide)
abbrev qi3:=u rkZ (e kA yS)
abbrev qi4:=D 2 qi3 qi3
abbrev Yo:=a c7 c7
abbrev qi5:=b Yo Yo
abbrev qi6:=E 1 d7 f0
abbrev qi7:=Z 1 1 0 qi6 (V bU)
abbrev qi8:=e gM qi7
abbrev GN:=a lP lP
abbrev qi9:=m (i qi5 (t qi8 qi8)) (i (b GN GN) (i (b lP lP) (F 1 XV XV)))
abbrev Yp:=B 4 qi9 qi9
lemma qjA:Aug 1 9 14 0 70 0 4:=matrix_leaf (by decide)
lemma rk0:Aug 1 2 15 0 5 13 0:=matrix_leaf (by decide)
abbrev GO:=h aT aT
abbrev fI:=o bH GO
abbrev jO:=n aT fI
abbrev qjB:=a b7 jO
abbrev qjC:=i (b qjA qjA) (c (u rk0 (i cI o0)) qjB)
abbrev qjD:=i GN (i lP (F 1 wY wY))
lemma qjE:Aug 1 5 29 0 75 14 0:=matrix_leaf (by decide)
abbrev GP:=d aT aT
abbrev Yq:=h GP GP
lemma GQ:Aug 1 9 14 0 27 11 0:=matrix_leaf (by decide)
abbrev qjF:=a Dp GG
abbrev qjG:=b GQ (b GQ (h qC Ek))
abbrev Yr:=b (l GQ (j (d Uv Uv) (k pH6 qjF))) qjG
abbrev qjH:=o e3 My
abbrev zF:=g lB GJ
abbrev GR:=a dA mH
abbrev qjI:=f jM (c mU mU)
lemma qjJ:Aug 1 7 33 0 147 12 0:=matrix_leaf (by decide)
abbrev Ys:=b qjJ qjJ
lemma qjK:Aug 1 14 15 0 105 0 7:=matrix_leaf (by decide)
lemma qjL:Aug 1 9 14 0 63 7 0:=matrix_leaf (by decide)
lemma zG:Aug 1 3 33 0 42 19 0:=matrix_leaf (by decide)
abbrev qjM:=g aB FL
lemma rk1:Aug 1 2 33 0 16 25 0:=matrix_leaf (by decide)
lemma Yt:Aug 1 5 33 0 95 14 0:=matrix_leaf (by decide)
lemma qjN:Aug 1 6 8 0 48 0 0:=matrix_leaf (by decide)
lemma qjO:Aug 1 6 17 0 102 0 0:=matrix_leaf (by decide)
abbrev zH:=h cW Ku
abbrev qjP:=o a2 zH
abbrev qjQ:=a h9 h9
abbrev Yu:=a qjP qjQ
abbrev qjR:=h (c (a (n eB (b qjN qjN)) (b qjO qjO)) Yu) (c Yu Yu)
lemma qjS:Aug 1 2 16 0 24 4 0:=matrix_leaf (by decide)
abbrev qjT:=d qjS qjS
lemma qjU:Aug 1 2 8 0 12 2 0:=matrix_leaf (by decide)
abbrev GS:=a qjT (a (d qjU qjU) eA)
abbrev qjV:=j (e gP gP) pXZ
lemma Yv:Aug 1 3 33 0 75 8 0:=matrix_leaf (by decide)
abbrev qjW:=a De Cb
lemma rk2:Aug 1 3 16 0 16 0 2:=matrix_leaf (by decide)
lemma rk3:Aug 1 3 17 0 17 0 2:=matrix_leaf (by decide)
lemma rk4:Aug 1 2 17 0 12 11 0:=matrix_leaf (by decide)
abbrev qjX:=e (D 2 rk2 (e C4 C4)) (t rk3 (E 1 rk4 oW))
abbrev qjY:=l k7 Fy
abbrev Yw:=c W2 W2
lemma Yx:Aug 1 15 33 0 345 10 0:=matrix_leaf (by decide)
lemma zI:Aug 1 2 33 0 24 21 0:=matrix_leaf (by decide)
abbrev Yy:=a w2 gB
abbrev qjZ:=f zI (f zI (f zI Yy))
lemma qj0:Aug 1 9 33 0 189 12 0:=matrix_leaf (by decide)
abbrev Yz:=i (a pKF xR) (s oW oW)
abbrev qj1:=r Ys (j Yz Yz)
abbrev YA:=r (c qjZ (b qj0 qj0)) qj1
lemma rk5:Aug 1 2 33 0 30 18 0:=matrix_leaf (by decide)
abbrev qj2:=f rk5 (a eH MA)
lemma GU:Aug 1 7 33 0 105 18 0:=matrix_leaf (by decide)
abbrev YB:=b GU (a DZ tJ)
lemma rk6:Aug 1 8 33 0 144 15 0:=matrix_leaf (by decide)
lemma qj3:Aug 1 2 33 0 6 30 0:=matrix_leaf (by decide)
abbrev GV:=T 0 cH dU
abbrev qj4:=a (a GV GV) uQ
abbrev qj5:=j YB (l rk6 (c (g TR (g pQ Fy)) (f qj3 (d qj3 qj4))))
lemma qj6:Aug 1 14 33 0 294 12 0:=matrix_leaf (by decide)
abbrev YC:=r (b qj6 qj6) qj1
abbrev YD:=f mM yJ
abbrev qj7:=A 48 (F 24 (C 9 (A 6 (L 3 Yr Yr) (L 3 Yr (l qjG (l GQ (h (k gO (q gO (q q3 (l q3 FL)))) (f gO qjH)))))) (B 6 (c (b (c zF (d GR GR)) qjI) (b Ys Ys)) (l (g (b qjK qjK) (h (h QH gW) (b qjL qjL))) (c (k zG (k zG (k zG (k zG (q zG (g aS qjM)))))) (f (d rk1 (a dA p7H)) (b Yt (b Yt Yt))))))) (B 24 (b qjR qjR) (c (B 12 (C 9 (k GS zF) (a (C 5 (i Ob Ob) qjV) (n hO Kx))) (C 9 (k (d Yv (b Yv Yv)) (d (i vY Ya) qjW)) (E 6 qjX (A 4 (e FO FO) (g FO qjY))))) (b (a (h Yw Yw) (h Yw En)) (b Yx (b Yx Yx)))))) (F 24 (B 12 (B 6 YA YA) (B 6 YA (j (c (f (e (e EF EF) (a EF (d dO uJ))) (d qj2 qj2)) YB) qj5))) (B 12 (B 6 YC YC) (B 6 YC (j (c (f qhM (a (b SN x5) (d YD Ww))) YB) qj5))))
abbrev rk7:=D 186 (A 104 (B 45 (B 18 (B 12 qhO qhO) qh5) (B 27 qh5 (F 22 (l (m qh7 (m (f zC (f zC (f zC qiA))) (c (u zC (e wZ mT)) qiA))) (c qiC (c zD zD))) (B 22 (c (f jM (c jN qiD)) (c qiE qiE)) (F 14 (w qiH qiH) (r (B 8 rkU (w qiJ qiJ)) (B 6 rkV (r (b qiK qiK) (g (j aH (e (s pA pA) R3)) (g j9 BG)))))))))) (B 80 (B 12 qiS qiS) (F 32 (C 30 (D 9 qiW qiW) (B 15 (B 15 rkX (A 5 (F 5 qi0 qi0) (v (e (d Ym (d qA (b qA qA))) (O 1 c0 Yn)) (v (f kD qi2) (h (l X1 (h o5 bJ)) (h mA mA)))))) (B 15 (n (c (f cB LV) pM0) (h En En)) (A 15 (h EV FQ) (C 8 (B 7 rkY (a (E 6 e1 (v oB oB)) Du)) (w qi4 qi4)))))) (F 16 (D 8 Yp Yp) (D 8 Yp (D 4 (B 2 qjC qjC) (d (B 2 qjD qjD) (d qjE (b qjE (a (n GP (n GP b2)) (a Yq Yq))))))))))) (B 93 qj7 qj7)
lemma YE:Aug 1 3 65 0 117 26 0:=matrix_leaf (by decide)
lemma rk8:Aug 1 3 65 0 15 60 0:=matrix_leaf (by decide)
abbrev YF:=g eL (g aO kY)
abbrev qj8:=k YE (l rk8 (g (a Rw Rw) YF))
abbrev qj9:=b YE YE
lemma YG:Aug 1 9 65 0 234 39 0:=matrix_leaf (by decide)
lemma YH:Aug 1 5 65 0 130 39 0:=matrix_leaf (by decide)
abbrev qkA:=c qj8 (b YH (b YH YH))
lemma qkB:Aug 1 4 32 0 80 12 0:=matrix_leaf (by decide)
abbrev qkC:=a pNF fH
abbrev qkD:=a (b qkB qkB) (d qkC qkC)
abbrev GW:=a gC gC
abbrev qkE:=i aO MM
abbrev qkF:=i (a qB eL) (i GW qkE)
lemma qkG:Aug 1 6 32 0 120 12 0:=matrix_leaf (by decide)
abbrev qkH:=a lS i1
abbrev YI:=e qkH rM
abbrev qkI:=C 5 (m YI YI) (j YI qkF)
abbrev qkJ:=C 18 (j (c qkD qkD) (c qkF (a (b qkG qkG) (a (b Ro Ro) zB)))) (C 9 qkI qkI)
abbrev qkK:=B 42 (r (c (c qj8 (d qj9 qj9)) (b YG (b YG YG))) (j qkA qkA)) (B 21 qkJ qkJ)
abbrev qkL:=h AI cA
abbrev qkM:=h b8 oN
abbrev qkN:=e (a (f e1 t7) rF) (a (h wX bU) rF)
lemma rk9:Aug 1 8 14 0 56 7 0:=matrix_leaf (by decide)
lemma rlA:Aug 1 8 14 0 56 0 4:=matrix_leaf (by decide)
abbrev qkO:=h (b rk9 rlA) (f dR (f dR pCY))
abbrev qkP:=b (w (e (e qkL qkL) (a (h qkM cA) Vd)) (m qkN qkN)) (a qkO qkO)
lemma qkQ:Aug 1 14 32 0 238 15 0:=matrix_leaf (by decide)
abbrev qkR:=b qkQ qkQ
abbrev qkS:=a (a cZ gZ) (a gZ gZ)
abbrev qkT:=f (e w3 gF) qkS
abbrev GX:=g aS (g aB kY)
abbrev qkU:=j (B 2 qkT qkT) (k (c GS GS) (q (c GR GR) (q (a pYZ Gb) GX)))
abbrev qkV:=a qhQ (c fH (c zB zB))
lemma qkW:Aug 1 14 32 0 252 14 0:=matrix_leaf (by decide)
abbrev zJ:=c jN Yg
abbrev qkX:=c zJ zJ
lemma rlB:Aug 1 7 65 0 168 41 0:=matrix_leaf (by decide)
abbrev qkY:=z kA aJ
abbrev YJ:=a qkY w2
abbrev qkZ:=e YJ (e w2 oW)
lemma YK:Aug 1 7 65 0 315 20 0:=matrix_leaf (by decide)
abbrev YL:=B 7 (A 7 qkP qkU) (B 7 (a (b qkW qkW) (c jN qkX)) (c (B 7 rlB (w (i (a vY aS) (i rL (a o0 a9))) (D 2 qkZ qkZ))) (b YK (b YK YK))))
abbrev qk0:=C 42 (D 21 (A 7 (b qkP (b qkR qkR)) (b qkU (b qkV qkV))) YL) (D 21 YL YL)
abbrev YM:=c (k l8 qO) Vu
abbrev qk1:=a aZ aA
abbrev qk2:=o bN j9
abbrev GY:=v bZ B1
abbrev qk3:=g (c (a pFZ qk1) (a rL rL)) (g (a qk2 qk2) (g (b x1 x1) GY))
lemma rlC:Aug 1 6 32 0 72 20 0:=matrix_leaf (by decide)
abbrev GZ:=h bJ bJ
abbrev qk4:=a GZ GZ
abbrev rN:=a mR mR
abbrev YN:=d dP dP
abbrev qk5:=k mK (a tS bA)
abbrev YO:=k mK qk5
lemma qk6:Aug 1 3 65 0 171 8 0:=matrix_leaf (by decide)
lemma YP:Aug 1 9 65 0 324 29 0:=matrix_leaf (by decide)
lemma YQ:Aug 1 2 65 0 58 36 0:=matrix_leaf (by decide)
abbrev qk7:=a pP i1
lemma qk8:Aug 1 10 65 0 360 29 0:=matrix_leaf (by decide)
abbrev qk9:=c (u YQ (u YQ (u YQ (e qk7 (e i1 Wl))))) (b qk8 qk8)
lemma YR:Aug 1 5 65 0 145 36 0:=matrix_leaf (by decide)
abbrev qlA:=j pu4 gT
lemma YS:Aug 1 5 65 0 180 29 0:=matrix_leaf (by decide)
abbrev qlB:=b YS YS
abbrev qlC:=d YS (b qlB qlB)
lemma rlD:Aug 1 9 65 0 135 50 0:=matrix_leaf (by decide)
lemma qlD:Aug 1 3 65 0 108 29 0:=matrix_leaf (by decide)
lemma rlE:Aug 1 4 16 0 0 16 0:=matrix_leaf (by decide)
lemma rlF:Aug 1 4 16 0 0 0 4:=matrix_leaf (by decide)
abbrev qlE:=v bZ (k nA oB)
abbrev qlF:=g Dn qlE
lemma rlG:Aug 1 9 65 0 198 43 0:=matrix_leaf (by decide)
lemma G0:Aug 1 2 32 0 32 16 0:=matrix_leaf (by decide)
abbrev G1:=a (d G0 G0) jN
abbrev YT:=c G1 (c G1 G1)
abbrev G2:=b GK GK
abbrev YU:=a (o a4 eN) i8
abbrev qlG:=i G2 (t YU YU)
lemma qlH:Aug 1 10 32 0 90 23 0:=matrix_leaf (by decide)
abbrev YV:=a w3 dA
abbrev qlI:=t YV YV
abbrev qlJ:=n xB Kw
abbrev qlK:=k a2 i5
abbrev qlL:=G 3 AV (h qlK fD)
lemma YW:Aug 1 8 18 0 36 0 6:=matrix_leaf (by decide)
abbrev qlM:=c a3 (b ML ML)
lemma qlN:Aug 1 17 18 0 90 0 12:=matrix_leaf (by decide)
abbrev qlO:=b qlN qlN
abbrev YX:=A 9 (C 5 (m qlG qlG) (x qlH (x qlH (j qlI (u YV qlI))))) (b (F 6 (h (h (c i5 hO) AV) qlJ) (v qlL qlL)) (h (c (b YW YW) qlM) qlO))
lemma rlH:Aug 1 14 65 0 364 39 0:=matrix_leaf (by decide)
abbrev qlP:=e (a w3 i1) rM
abbrev YY:=w (g (a aS lB) (g aS GJ)) (D 2 qlP qlP)
lemma rlI:Aug 1 7 65 0 182 39 0:=matrix_leaf (by decide)
lemma YZ:Aug 1 7 65 0 329 18 0:=matrix_leaf (by decide)
abbrev qlQ:=c (B 7 rlI YY) (b YZ (b YZ YZ))
lemma rlJ:Aug 1 15 65 0 495 32 0:=matrix_leaf (by decide)
lemma qlR:Aug 1 4 6 0 24 0 0:=matrix_leaf (by decide)
abbrev qlS:=b qlR qlR
abbrev qlT:=h RT RT
abbrev qlU:=i (f pHD pMR) (m (o NJ bJ) (t gP gP))
lemma Y0:Aug 1 2 33 0 12 27 0:=matrix_leaf (by decide)
abbrev qlV:=f Y0 (d Y0 (a dA B7))
abbrev G3:=C 17 (C 7 (B 14 rlH (C 7 YY YY)) qlQ) (C 10 qlQ (B 10 rlJ (A 5 (w (a (a (O 0 j5 (h aI qlS)) QP) (a qlT qlT)) (i qlU qlU)) (j (c (D 2 Y0 (e wZ oW)) qlV) (c (i (a v9 pQ) (t mT mT)) qlV)))))
lemma rlK:Aug 1 57 65 0 1881 32 0:=matrix_leaf (by decide)
lemma qlW:Aug 1 5 14 0 56 0 1:=matrix_leaf (by decide)
lemma qlX:Aug 1 14 16 0 154 5 0:=matrix_leaf (by decide)
abbrev qlY:=a (a (h pMX (c aG (b qlW qlW))) (b qlX qlX)) qh7
abbrev G4:=e aO oQ
abbrev qlZ:=e qB G4
abbrev ql0:=i (a QK eL) qlZ
abbrev ql1:=e dA yN
abbrev ql2:=e (a pP dA) ql1
abbrev ql3:=w ql0 (m ql2 ql2)
lemma rlL:Aug 1 2 32 0 16 24 0:=matrix_leaf (by decide)
lemma rlM:Aug 1 2 32 0 32 0 1:=matrix_leaf (by decide)
abbrev Y1:=a (f e1 BD) c6
abbrev ql4:=e (d rlL (d rlM G0)) (e pYY Y1)
abbrev ql5:=b vU vU
lemma ql6:Aug 1 3 6 0 18 0 0:=matrix_leaf (by decide)
abbrev ql7:=a ql5 (h (b ql6 ql6) aM)
lemma ql8:Aug 1 6 16 0 72 4 0:=matrix_leaf (by decide)
lemma ql9:Aug 1 6 33 0 132 11 0:=matrix_leaf (by decide)
abbrev qmA:=b ql9 ql9
abbrev Y2:=C 5 (C 14 qlY (C 7 ql3 ql3)) (C 5 qlY (j (s ql4 ql4) (c ql0 (a (a ql7 (b ql8 ql8)) qmA))))
abbrev qmB:=B 19 rlK Y2
abbrev qmC:=B 38 G3 (B 19 qmB qmB)
abbrev Y3:=B 76 qmC qmC
abbrev qmD:=B 19 Y2 Y2
lemma rlN:Aug 1 3 65 0 123 24 0:=matrix_leaf (by decide)
abbrev qmE:=a vV vV
lemma rlO:Aug 1 3 33 0 9 30 0:=matrix_leaf (by decide)
lemma Y4:Aug 1 5 65 0 120 41 0:=matrix_leaf (by decide)
lemma G5:Aug 1 9 65 0 216 41 0:=matrix_leaf (by decide)
abbrev qmF:=a (n hT dX) i8
abbrev qmG:=i G2 (t qmF qmF)
lemma qmH:Aug 1 10 32 0 100 22 0:=matrix_leaf (by decide)
abbrev Y5:=a qkY dA
abbrev qmI:=t Y5 Y5
abbrev Y6:=h (c qlK l7) AV
lemma Y7:Aug 1 4 18 0 36 9 0:=matrix_leaf (by decide)
abbrev qmJ:=h h9 h9
lemma qmK:Aug 1 8 18 0 54 0 5:=matrix_leaf (by decide)
abbrev qmL:=A 9 (C 5 (m qmG qmG) (x qmH (x qmH (j qmI (u Y5 qmI))))) (b (v (v Y6 Y6) (c (c (k Fp (a i5 bM)) (b Y7 Y7)) qmJ)) (h (c qlM (b qmK qmK)) qlO))
abbrev Y8:=B 18 (c (c (k rlN (g (a qmE qmE) (l rlO YF))) (b Y4 (b Y4 Y4))) (b G5 (b G5 G5))) qmL
lemma rlP:Aug 1 9 65 0 153 48 0:=matrix_leaf (by decide)
lemma qmM:Aug 1 3 65 0 114 27 0:=matrix_leaf (by decide)
abbrev Y9:=a wZ i1
abbrev qmN:=s yN yN
lemma rlQ:Aug 1 3 32 0 0 0 3:=matrix_leaf (by decide)
lemma rlR:Aug 1 3 32 0 0 32 0:=matrix_leaf (by decide)
abbrev qmO:=b rlQ rlR
lemma qmP:Aug 1 6 32 0 108 14 0:=matrix_leaf (by decide)
lemma rlS:Aug 1 2 32 1 31 0 0:=matrix_leaf (by decide)
abbrev Za:=d rlS G0
abbrev Zb:=t Za Za
abbrev qmQ:=u Za Zb
lemma rlT:Aug 1 14 32 0 224 0 7:=matrix_leaf (by decide)
lemma rlU:Aug 1 14 32 0 224 16 0:=matrix_leaf (by decide)
lemma rlV:Aug 1 14 33 0 231 0 7:=matrix_leaf (by decide)
lemma rlW:Aug 1 2 33 1 32 0 0:=matrix_leaf (by decide)
abbrev qmR:=f rlW jN
abbrev qmS:=t qmR qmR
lemma rlX:Aug 1 3 65 0 93 34 0:=matrix_leaf (by decide)
lemma rlY:Aug 1 4 65 0 124 34 0:=matrix_leaf (by decide)
abbrev qmT:=i i1 (i aJ (T 2 bP Ch))
lemma Zc:Aug 1 3 65 0 156 13 0:=matrix_leaf (by decide)
abbrev qmU:=i (a pNS eL) qlZ
lemma rlZ:Aug 1 3 65 0 102 31 0:=matrix_leaf (by decide)
lemma rl0:Aug 1 3 65 0 30 55 0:=matrix_leaf (by decide)
abbrev qmV:=a vY eL
abbrev qmW:=e rF (n wX cK)
lemma zK:Aug 1 5 65 0 110 43 0:=matrix_leaf (by decide)
abbrev Zd:=e (a (a gP aJ) dA) ql1
lemma Ze:Aug 1 2 9 1 8 0 0:=matrix_leaf (by decide)
abbrev Zf:=t Ze Ze
abbrev qmX:=k Zd (i (a qB aS) (i rL (i aB (u a2 Zf))))
abbrev qmY:=D 5 (D 4 (k rlZ (l rl0 (i qmV (i GW Ya)))) (i (i G2 (i (b i8 i8) (D 2 Px qaR))) (i G2 (t qmW qmW)))) (E 5 zK (D 5 zK (x zK (x zK (x zK qmX)))))
abbrev qmZ:=C 24 (B 13 (A 7 (b (w qmQ (m Zb Zb)) (b rlT rlU)) (B 7 rlV (w (g rN (g mR (v jC pPC))) (m qmS qmS)))) (B 13 (c G1 (c YT YT)) (r (E 4 (q rlX (g JQ GX)) (B 4 rlY (A 4 pZO (D 2 qmT qmT)))) (E 6 (d Zc (b Zc Zc)) (q qmU qmU))))) (D 12 qmY qmY)
lemma rl1:Aug 1 3 65 0 120 25 0:=matrix_leaf (by decide)
lemma rl2:Aug 1 3 65 0 12 61 0:=matrix_leaf (by decide)
lemma Zg:Aug 1 5 65 0 125 40 0:=matrix_leaf (by decide)
abbrev Zh:=c (k rl1 (l rl2 (g qmO (g eL (g pO FL))))) (b Zg (b Zg Zg))
lemma Zi:Aug 1 9 65 0 225 40 0:=matrix_leaf (by decide)
abbrev rO:=a hT Gh
abbrev Zj:=e (e rO rO) (a (a gL uK) yT)
abbrev qm0:=a FF FF
lemma G6:Aug 1 4 36 0 72 18 0:=matrix_leaf (by decide)
lemma rl3:Aug 1 4 36 0 72 0 2:=matrix_leaf (by decide)
abbrev qm1:=b G6 rl3
abbrev rP:=a b3 b3
abbrev qm2:=Y 16 0 2 rP (U (e eQ eQ))
abbrev qm3:=c b3 b3
abbrev qm4:=f eQ (c b3 qm3)
abbrev qm5:=s qm4 qm4
abbrev qm6:=c rP rP
abbrev G7:=e h3 h3
abbrev qm7:=F 9 (w (m (c Zj qm0) (m qm1 qm2)) (i qm5 qm5)) (r (s (m qm0 qm2) (c (f yK rP) qm1)) (j (c Zj qm6) (j qm6 (j rP (e G7 mI)))))
abbrev Zk:=B 18 qm7 qm7
abbrev Zl:=B 36 (j (j Zh Zh) (c Zh (b Zi (b Zi Zi)))) Zk
abbrev rl4:=A 741 (L 304 (D 182 (B 77 (B 51 qkK qkK) qk0) (B 105 qk0 (C 63 (D 9 (B 15 (A 9 (g (v YM YM) (h YM yQ)) (A 9 (h yQ yQ) (F 9 yQ (r qO (j qO qO))))) (r (l qk3 (g (b rlC (a qk4 qk4)) (g rN (g (h YN YN) (k mK YO))))) (b (r (b qk6 qk6) qk3) (b YP (b YP YP))))) (x (B 2 qk9 qk9) (c (D 5 YR (x YR (x YR (A 5 (a (a d3 d3) i6) (A 5 w9 (a qlA q7)))))) (d qlC qlC)))) (B 36 (B 18 (j (B 6 rlD (r (b qlD qlD) (g (m qk7 (i (b rlE rlF) pFL)) (g (a Dg Dg) qlF)))) (l rlG (c (a (a (a LW aO) eL) pF6) YT))) YX) (B 18 YX YX))))) (B 152 Y3 Y3)) (L 399 (B 152 (B 114 (B 38 qmD qmD) (B 76 G3 (B 38 G3 G3))) Y3) (D 207 (D 102 (D 48 (B 21 Y8 Y8) (B 27 Y8 (B 18 (j (B 6 rlP (r (b qmM qmM) (g (m Y9 (s Y9 Y9)) (j qj4 (i (a v9 xR) qmN))))) (l G5 (c (g qmO YF) (a (b qmP qmP) zJ)))) qmL))) (B 51 qmZ qmZ)) (B 117 (B 45 Zl Zl) (B 72 Zl (B 36 Zk Zk)))))
lemma G8:Aug 1 35 65 0 770 43 0:=matrix_leaf (by decide)
lemma rl5:Aug 1 17 65 0 374 43 0:=matrix_leaf (by decide)
abbrev Zm:=D 2 Zd Zd
abbrev Zn:=C 5 Zm qmX
lemma rl6:Aug 1 18 65 0 396 43 0:=matrix_leaf (by decide)
abbrev qm8:=B 35 G8 (C 18 (B 17 rl5 (C 9 (w Zm Zm) Zn)) (B 18 rl6 (C 9 Zn Zn)))
abbrev Zo:=B 35 (b G8 (b G8 G8)) qm8
abbrev G9:=e qkH (e w2 Wl)
abbrev qm9:=m G9 G9
abbrev qnA:=w qm9 qm9
lemma qnB:Aug 1 7 65 0 280 25 0:=matrix_leaf (by decide)
lemma qnC:Aug 1 6 65 0 240 25 0:=matrix_leaf (by decide)
lemma qnD:Aug 1 2 65 0 80 25 0:=matrix_leaf (by decide)
abbrev qnE:=C 10 (m qnA (c G9 (b qnB qnB))) (C 8 (c G9 (b qnC qnC)) (E 8 (d qnD qnD) qnA))
abbrev qnF:=B 110 (B 35 Zo Zo) (B 75 Zo (B 35 (B 20 qnE qnE) qm8))
lemma rl7:Aug 1 8 9 0 18 0 6:=matrix_leaf (by decide)
abbrev qnG:=b k7 l7
abbrev qnH:=d k7 qnG
abbrev qnI:=b (B 2 rl7 (s rO rO)) (c qnH qnH)
lemma Zp:Aug 1 9 16 0 45 11 0:=matrix_leaf (by decide)
abbrev qnJ:=b (l Zp (h (j bC GY) (c u0 u0))) (b Zp (b Zp qlJ))
abbrev qnK:=v qnJ qnJ
lemma qnL:Aug 1 8 9 0 36 0 4:=matrix_leaf (by decide)
abbrev qnM:=a (c k9 (c dZ dZ)) (b qnL qnL)
abbrev qnN:=B 1 qnM qnM
abbrev qnO:=D 2 qnN qnN
abbrev qnP:=L 14 (B 6 (v (F 2 qnI qnI) (b (m YU (u TA (e v9 v9))) (h Tn Tn))) qnK) (B 8 qnK (D 4 qnO qnO))
abbrev Ha:=F 27 qnP qnP
abbrev qnQ:=D 54 Ha Ha
abbrev qnR:=c (f eQ qm3) (c b3 p7D)
abbrev qnS:=B 1 qnR qnR
abbrev qnT:=h qi7 pC
abbrev qnU:=b N7 pXV
abbrev qnV:=a qnU qnU
lemma qnW:Aug 1 3 18 0 21 11 0:=matrix_leaf (by decide)
abbrev Zq:=d qnW Fr
lemma Hb:Aug 1 4 18 0 18 0 3:=matrix_leaf (by decide)
abbrev qnX:=b Hb Hb
abbrev qnY:=d qnX qnX
abbrev qnZ:=F 5 (B 2 qnS qnS) (k (b (e qnT qnT) (d qnV qnV)) (d (l YW (c Wx (f qnW Zq))) (d qnY qnY)))
abbrev qn0:=F 9 qnZ qnZ
abbrev Hc:=a DG Gh
abbrev qn1:=a a9 bM
abbrev qn2:=f Gc qn1
abbrev qn3:=a lG VH
abbrev qn4:=b (a qn2 qn2) (c qn3 qn3)
lemma rl8:Aug 1 2 18 0 8 14 0:=matrix_leaf (by decide)
abbrev qn5:=a (E 1 rl8 mI) FF
abbrev qn6:=t qn5 qn5
abbrev qn7:=c MA (b Wb p9F)
abbrev qn8:=e (e B4 B4) (a Hc xA)
abbrev qn9:=d gI o7
abbrev Hd:=f C6 C7
abbrev qoA:=O 0 (W qn9 (d Hd Hd)) (b Mo (b fN fN))
lemma rl9:Aug 1 9 9 0 18 0 7:=matrix_leaf (by decide)
abbrev qoB:=g (F 1 qoA qoA) (b (j w4 Pu) (h p5F (b rl9 (f e6 (c VL VL)))))
abbrev qoC:=C 5 qoB qoB
abbrev qoD:=B 20 (C 9 (w (f (e (t FR FR) (a Hc yT)) qn4) (m qn6 qn6)) (r (f (e (t Fv Fv) (a (E 1 q3 p7X) (d bM bM))) qn4) (B 6 (a qn7 qn7) (j qn8 qn8)))) (F 10 qoC qoC)
abbrev qoE:=L 432 (D 180 qnF qnF) (L 216 (L 108 qnQ qnQ) (B 108 (F 54 Ha Ha) (B 72 (F 18 qn0 qn0) (F 36 qoD qoD))))
lemma rwL:Aug 65 115 177 3727 0 0 0:=H 2990 (D 377 (B 180 qhJ qhJ) rk7) (D 1584 rl4 (A 792 qoE qoE))
lemma qoF:Aug 1 2 13 0 18 4 0:=matrix_leaf (by decide)
abbrev He:=a (d qoF qoF) dT
lemma qoG:Aug 1 2 27 0 42 6 0:=matrix_leaf (by decide)
abbrev jP:=a He (d qoG qoG)
lemma rmA:Aug 1 2 54 0 54 0 1:=matrix_leaf (by decide)
lemma rmB:Aug 1 2 54 0 54 27 0:=matrix_leaf (by decide)
abbrev qoH:=d rmA rmB
abbrev Zr:=i (d Fj mF) (D 2 (d UP Fm) (e dY dY))
abbrev qoI:=T 1 dD dY
abbrev qoJ:=e (s qoI qoI) (e xI Up)
abbrev Zs:=d jP jP
abbrev Hf:=c qoJ Zs
lemma rmC:Aug 1 2 7 1 4 2 0:=matrix_leaf (by decide)
lemma Zt:Aug 1 12 67 0 492 26 0:=matrix_leaf (by decide)
abbrev qoK:=b Zt Zt
lemma rmD:Aug 1 15 67 0 420 39 0:=matrix_leaf (by decide)
abbrev qoL:=e aO p4S
abbrev Hg:=i (e De qoL) (e G4 G4)
abbrev qoM:=j Hg Hg
lemma qoN:Aug 1 2 8 0 16 0 0:=matrix_leaf (by decide)
abbrev qoO:=a (d qoN qoN) cW
lemma qoP:Aug 1 2 17 0 26 4 0:=matrix_leaf (by decide)
abbrev jQ:=a qoO (d qoP qoP)
abbrev qoQ:=d jQ jQ
abbrev qoR:=f jQ qoQ
abbrev Zu:=C 9 (b Zt qoK) (B 9 rmD (j qoM (c Hg (a qmA qoR))))
lemma qoS:Aug 1 6 67 0 246 26 0:=matrix_leaf (by decide)
lemma qoT:Aug 1 3 67 0 123 26 0:=matrix_leaf (by decide)
abbrev qoU:=a p5 bM
abbrev qoV:=r qoK (r (b qoS qoS) (r (b qoT qoT) (g (m rM Yh) (c (e qkE qoU) (a lF lF)))))
abbrev qoW:=B 9 qoV Zu
abbrev qoX:=e lS (e lA yS)
abbrev Zv:=d Gc lG
abbrev Zw:=a qjT qoO
abbrev qoY:=d Zw Zw
abbrev qoZ:=m qjW (D 2 Zw qoX)
abbrev qo0:=w (c (f qoX (a f6 Zv)) (c qoY qoY)) (m qoZ qoZ)
abbrev qo1:=f GS qkS
lemma rmE:Aug 1 6 33 0 99 0 3:=matrix_leaf (by decide)
lemma zL:Aug 1 3 34 0 51 17 0:=matrix_leaf (by decide)
lemma rmF:Aug 1 3 17 0 24 9 0:=matrix_leaf (by decide)
abbrev Zx:=a kH aA
abbrev Zy:=a (q rmF Zx) (a l2 mG)
lemma rmG:Aug 1 4 34 0 34 0 3:=matrix_leaf (by decide)
abbrev Hh:=c jQ jQ
abbrev qo2:=c (k zL Zy) (f zL (b rmG Hh))
lemma qo3:Aug 1 7 34 0 119 17 0:=matrix_leaf (by decide)
abbrev qo4:=b qo3 qo3
lemma qo5:Aug 1 4 34 0 68 0 2:=matrix_leaf (by decide)
lemma rmH:Aug 1 2 34 0 34 17 0:=matrix_leaf (by decide)
lemma qo6:Aug 1 2 34 1 33 0 0:=matrix_leaf (by decide)
abbrev qo7:=u rmH (t qo6 qo6)
abbrev Zz:=D 7 (b qo4 qo4) (B 7 (c uH (b qo5 qo5)) (E 4 Zy (D 2 qo7 qo7)))
abbrev qo8:=B 54 qoV (A 27 (B 15 (B 6 qo0 qo0) (l (r (c (j zF zF) qo1) (r qo1 (j zF (i (a pWZ pQ) (t gF gF))))) (j (c (b rmE zJ) zD) (c (c qjX (d mU mU)) zD)))) (C 14 (D 7 (l qo2 qo2) Zz) (D 7 Zz Zz)))
abbrev ZA:=C 60 qo8 qo8
lemma Hi:Aug 1 3 33 0 45 18 0:=matrix_leaf (by decide)
abbrev qo9:=b Hi Hi
abbrev qpA:=g OR (g iK We)
abbrev qpB:=j (d qo9 qo9) (k Hi qpA)
abbrev qpC:=b GU GU
abbrev ZB:=a kF kF
abbrev qpD:=d cX cX
abbrev ZC:=D 7 (b qpC qpC) (B 7 GU (A 7 (b ZB ZB) (A 7 (h qpD qpD) p9Z)))
abbrev ZD:=a kX aS
lemma Hj:Aug 1 5 27 0 75 12 0:=matrix_leaf (by decide)
abbrev ZE:=g Ub PR
lemma Hk:Aug 1 2 27 0 24 15 0:=matrix_leaf (by decide)
abbrev ZF:=f Hk qQ
abbrev zM:=f Hk ZF
abbrev qpE:=g s2 Uc
lemma qpF:Aug 1 2 27 0 20 17 0:=matrix_leaf (by decide)
abbrev qpG:=j (k (f T4 (d T4 ZD)) (l Hj (l Hj (k E0 ZE)))) (k (b zM zM) (q zM (d qpE (f qpF (a c5 aH)))))
lemma qpH:Aug 1 13 34 0 247 15 0:=matrix_leaf (by decide)
lemma qpI:Aug 1 7 9 0 35 4 0:=matrix_leaf (by decide)
lemma ZG:Aug 1 2 9 0 8 5 0:=matrix_leaf (by decide)
abbrev qpJ:=u bN poG
abbrev qpK:=m aF qpJ
lemma qpL:Aug 1 7 17 0 70 7 0:=matrix_leaf (by decide)
abbrev ZH:=d a1 a1
lemma rmI:Aug 1 4 27 0 52 14 0:=matrix_leaf (by decide)
lemma ZI:Aug 1 3 27 0 15 22 0:=matrix_leaf (by decide)
abbrev qpM:=b ZI ZI
abbrev qpN:=j (c (g (d lD lD) (a wI ZH)) (b rmI (a (d lQ lQ) TR))) (j (d qpM qpM) (f (g lD Ri) (a To Yd)))
lemma rmJ:Aug 1 3 33 0 48 17 0:=matrix_leaf (by decide)
abbrev qpO:=o Rc Ed
lemma rmK:Aug 1 4 34 0 68 17 0:=matrix_leaf (by decide)
lemma rmL:Aug 1 2 34 0 26 21 0:=matrix_leaf (by decide)
abbrev ZJ:=e (f rmJ (a Re (a qpO qpO))) (B 1 rmK (E 1 rmL (a p8G Gb)))
abbrev Hl:=t ZJ ZJ
abbrev ZK:=C 5 (m Hl Hl) (j Hl (u ZJ Hl))
abbrev ZL:=r (j (e (e dA mT) (a gF mH)) Hg) qoM
abbrev ZM:=C 11 ZL ZL
abbrev ZN:=B 22 ZM ZM
lemma zN:Aug 1 11 67 0 165 52 0:=matrix_leaf (by decide)
abbrev ZO:=B 11 zN (B 11 zN (B 11 zN (B 11 zN ZL)))
abbrev qpP:=B 11 zN ZO
lemma qpQ:Aug 1 3 67 0 108 31 0:=matrix_leaf (by decide)
lemma rmM:Aug 1 6 16 0 0 16 0:=matrix_leaf (by decide)
lemma rmN:Aug 1 6 16 0 0 0 6:=matrix_leaf (by decide)
abbrev qpR:=g (g (b rmM rmN) qlF) (m (a yN uQ) (i qcK qmN))
abbrev ZP:=r (b qpQ qpQ) qpR
abbrev ZQ:=h jD jD
lemma qpS:Aug 1 3 17 0 18 11 0:=matrix_leaf (by decide)
lemma rmO:Aug 1 2 17 1 16 0 0:=matrix_leaf (by decide)
lemma rmP:Aug 1 4 34 0 102 0 1:=matrix_leaf (by decide)
abbrev ZR:=a (e (a ZQ ZQ) (t qpS (B 1 qpS (f rmO fH)))) (b rmP qoQ)
abbrev qpT:=B 6 ZP ZP
abbrev ZS:=c gH gH
lemma qpU:Aug 1 6 16 0 24 12 0:=matrix_leaf (by decide)
abbrev qpV:=a (b qpU qpU) (a p9A fT)
abbrev qpW:=c qpV qpV
abbrev qpX:=b BR SS
abbrev qpY:=W qpX qpX
abbrev qpZ:=h e2 cZ
abbrev ZT:=c dC dC
abbrev qp0:=a (O 0 dP (c jE jE)) qF
lemma ZU:Aug 1 6 34 0 126 13 0:=matrix_leaf (by decide)
abbrev qp1:=b ZU (b ZU ZU)
lemma qp2:Aug 1 6 67 0 216 31 0:=matrix_leaf (by decide)
abbrev qp3:=r (b qp2 qp2) qpR
abbrev qp4:=B 6 qp3 qp3
abbrev qp5:=D 30 (D 24 (l ZP (u ZR (t ZR ZR))) (B 12 qpT qpT)) (D 24 (g (b (g (h ZS ZS) (v ZS (j pA4 (j aK hJ)))) (b qpW qpW)) (c (a (g (W qpY qpY) (b (l p0 qpZ) ZT)) (b qp0 qp0)) (d qp1 qp1))) (B 12 qp4 qp4))
lemma rmQ:Aug 1 2 67 0 23 56 0:=matrix_leaf (by decide)
abbrev ZV:=e (e dA (a gP bL)) (a mT gB)
abbrev ZW:=i (e aS qoL) (e k2 k2)
abbrev qp6:=j ZW ZW
lemma qp7:Aug 1 8 22 0 66 0 5:=matrix_leaf (by decide)
lemma ZX:Aug 1 5 22 0 44 0 3:=matrix_leaf (by decide)
abbrev ZY:=b ZX ZX
lemma qp8:Aug 1 17 22 0 132 0 11:=matrix_leaf (by decide)
lemma qp9:Aug 1 22 34 0 264 22 0:=matrix_leaf (by decide)
abbrev zO:=a (h (c (b qp7 qp7) (c dV ZY)) (b qp8 qp8)) (b qp9 qp9)
abbrev qqA:=a w1 Zv
abbrev qqB:=e qqA (a Y1 Gb)
abbrev ZZ:=g (c (b qh8 qh9) (a Re (a l5 l5))) (c Zy (d zL (b zL zL)))
abbrev Z0:=r (j (t qqB qqB) ZZ) (j ZZ ZZ)
abbrev qqC:=B 11 zO (B 11 zO Z0)
abbrev rmR:=F 470 (B 240 (B 120 (B 30 (B 18 (F 15 (r (r (f jP (f jP (d qoH jP))) (j Zr Zr)) (j Hf (j Zs (k qoH (e (e (e aZ (f rmC e0)) (a p2P bO)) (a uU Eu)))))) (C 9 (j Hf Hf) (r Hf (j Zr (k jP qoJ))))) (C 9 Zu Zu)) (C 15 qoW qoW)) ZA) (B 120 ZA ZA)) (D 191 (D 198 (B 27 (A 27 (C 14 (D 7 (l qpB qpB) ZC) (D 7 ZC ZC)) (B 15 (F 6 qpG qpG) (B 12 (j (b qpH qpH) (e (F 2 pNL (F 2 (b qpI qpI) (u ZG (F 2 fS qpK)))) (c (e pSH (c e5 FJ)) (b qpL qpL)))) (F 6 qpN qpN)))) (B 18 ZK (B 9 ZK ZK))) (D 110 (B 22 (B 44 ZM ZN) (C 11 qpP qpP)) (B 88 (C 11 ZO ZO) (B 44 ZN ZN)))) (D 65 (D 63 qp5 qp5) (D 22 (B 22 (b (C 12 (C 7 (D 2 rmQ ZV) (w ZW (D 2 ZV ZV))) (r qp6 qp6)) (b zO zO)) (B 22 zO (B 11 Z0 Z0))) (B 11 qqC qqC))))
abbrev qqD:=c qiB (f mU (d mV mV))
abbrev qqE:=E 6 mV (i (i xZ xZ) (a xZ q6))
abbrev qqF:=g aM pRA
abbrev qqG:=b rJ rJ
lemma qqH:Aug 1 5 10 0 40 0 1:=matrix_leaf (by decide)
lemma qqI:Aug 1 8 10 0 60 0 2:=matrix_leaf (by decide)
lemma qqJ:Aug 1 10 17 0 110 6 0:=matrix_leaf (by decide)
abbrev qqK:=r (c qqA (a (h (c aA (b qqH qqH)) (b qqI qqI)) (b qqJ qqJ))) qhN
abbrev Z1:=F 12 (c (b (A 6 (j (c fB fB) (k pMS qqF)) (v R8 R8)) (f jM qkX)) (c qqG qqG)) (B 6 qqK qqK)
abbrev Z2:=B 21 Z1 Z1
lemma rmS:Aug 1 7 33 0 70 23 0:=matrix_leaf (by decide)
lemma rmT:Aug 1 7 10 0 0 0 7:=matrix_leaf (by decide)
lemma rmU:Aug 1 7 10 0 0 10 0:=matrix_leaf (by decide)
abbrev qqL:=b rmT rmU
abbrev qqM:=d cJ cJ
abbrev qqN:=g (a qqM qqM) (g iK (g NQ h5))
lemma Hm:Aug 1 3 33 0 36 21 0:=matrix_leaf (by decide)
abbrev qqO:=b Hm Hm
lemma rmV:Aug 1 4 33 0 40 23 0:=matrix_leaf (by decide)
abbrev qqP:=a dA gB
abbrev qqQ:=b rmV (d qqP qqP)
abbrev Z3:=r (j (b rmS (a ZB (a P0 qqL))) (c qqN (d qqO qqO))) (j (c qqN qqQ) (c (k Hm (q Hm (g rL qjM))) qqQ))
abbrev qqR:=a wQ wQ
abbrev qqS:=c GV GV
abbrev qqT:=c qqS qqS
abbrev qqU:=n Ds bJ
abbrev qqV:=c qqU qqU
abbrev qqW:=j (j (f zI (f zI qjZ)) (j Yy (j Yy Yz))) (i (c (Z 1 1 0 (f PG qbH) (V (c qqR qqR))) (a qqT qqT)) (F 2 (a qqV qqV) (c (e QO QO) (a d3 gK))))
abbrev Z4:=B 12 Z3 (B 6 qqW qqW)
lemma Z5:Aug 1 7 33 0 126 15 0:=matrix_leaf (by decide)
lemma rmW:Aug 1 4 33 0 28 26 0:=matrix_leaf (by decide)
abbrev qqX:=a dA k8
lemma rmX:Aug 1 7 33 0 42 27 0:=matrix_leaf (by decide)
lemma rmY:Aug 1 2 17 0 14 10 0:=matrix_leaf (by decide)
lemma qqY:Aug 1 8 33 0 120 18 0:=matrix_leaf (by decide)
abbrev qqZ:=b qqY qqY
abbrev qq0:=c mV mV
lemma rmZ:Aug 1 3 33 0 66 0 1:=matrix_leaf (by decide)
lemma qq1:Aug 1 2 33 0 18 24 0:=matrix_leaf (by decide)
abbrev qq2:=i (a pKI pQ) pAB
abbrev qq3:=C 12 (B 6 (j (b Z5 (b Z5 Z5)) (c qpA (b rmW (c qqX qqX)))) (c (B 6 rmX (j (q Hi GX) (d GX (a p0V (f rmY MQ))))) (b qqZ qqZ))) (B 12 (c qq0 (c mV (f rmZ qq0))) (b (r (E 6 qq1 (E 6 qq1 (g pYA (c GJ Cb)))) (j qq2 qq2)) (c qjI (f jM (f jM (f jM zJ))))))
abbrev qq4:=B 21 qq3 qq3
lemma qq5:Aug 1 8 54 0 216 0 4:=matrix_leaf (by decide)
abbrev qq6:=a nR m7
lemma qq7:Aug 1 5 54 0 162 0 2:=matrix_leaf (by decide)
lemma qq8:Aug 1 17 54 0 486 0 8:=matrix_leaf (by decide)
abbrev qq9:=c (c (b qq5 qq5) (c qq6 (b qq7 qq7))) (b qq8 qq8)
lemma Z6:Aug 1 3 54 0 135 9 0:=matrix_leaf (by decide)
abbrev qrA:=F 1 GM GM
abbrev Z7:=f Ri X7
abbrev qrB:=A 4 (g (a qrA uS) Z7) (g (a M1 GH) Z7)
lemma rm0:Aug 1 4 54 0 162 0 1:=matrix_leaf (by decide)
abbrev Z8:=b rm0 Zs
lemma rm1:Aug 1 3 54 0 27 45 0:=matrix_leaf (by decide)
lemma qrC:Aug 1 4 27 0 27 0 3:=matrix_leaf (by decide)
lemma rm2:Aug 1 5 27 0 54 0 3:=matrix_leaf (by decide)
lemma Z9:Aug 1 2 27 0 12 21 0:=matrix_leaf (by decide)
abbrev qrD:=d qQ qQ
abbrev paA:=c qrD qrD
abbrev qrE:=h eN aM
lemma qrF:Aug 1 6 16 0 54 7 0:=matrix_leaf (by decide)
abbrev qrG:=a (b qrF qrF) zB
abbrev qrH:=i bP tD
abbrev paB:=i GK (i (o d7 c7) (u ZG (u ZG qrH)))
abbrev qrI:=w qrG (m paB paB)
abbrev qrJ:=l iR dL
abbrev paC:=k iR (q iR qrJ)
abbrev Hn:=l qrG (g rN (g mR (v jC paC)))
lemma qrK:Aug 1 3 16 0 15 11 0:=matrix_leaf (by decide)
abbrev qrL:=b qrK qrK
abbrev qrM:=f (a gT cJ) (a l4 c3)
abbrev paD:=W iH iH
abbrev qrN:=a QY paD
abbrev qrO:=D 5 paB (g (e qrN qrN) (g (a paD paD) (q kZ Mh)))
abbrev qrP:=C 14 Hn (D 7 qrO qrO)
abbrev qrQ:=A 66 (B 27 qq9 (B 27 qq9 (C 18 (c (E 9 (d Z6 (b Z6 Z6)) qrB) (c Z8 Z8)) (C 9 (E 6 (l rm1 (e (i lD mE) (e cY p1V))) (g (k ZI (l qrC (i xJ (e iZ iZ)))) (l rm2 (k Z9 (i (e dS i9) (t dY dY)))))) (C 9 Z8 qrB))))) (B 55 (F 8 (v (c paA paA) (j paA (g (h qrE qrE) (j Do (g dB RS))))) (w qrI qrI)) (F 34 (C 15 (j Hn Hn) (C 12 Hn (B 9 (g (h FV FV) (v FV (j FU RS))) (A 6 (j (d qrL qrL) qrM) (G 3 (c (q dO Mh) (d oF oF)) (j (d dO dC) (f kY c3))))))) (C 17 qrP qrP)))
lemma qrR:Aug 1 6 54 0 180 24 0:=matrix_leaf (by decide)
abbrev Ho:=a qU (d Fm Fm)
abbrev paE:=c Ho Ho
abbrev qrS:=a (b qrR qrR) (c Ho paE)
lemma rm3:Aug 1 3 54 0 0 0 3:=matrix_leaf (by decide)
lemma rm4:Aug 1 3 54 0 0 54 0:=matrix_leaf (by decide)
lemma qrT:Aug 1 18 54 0 540 24 0:=matrix_leaf (by decide)
abbrev qrU:=c paE paE
abbrev paF:=B 93 (c (j qrS (c (g (b rm3 rm4) (g p1C Uq)) qrS)) (a (b qrT qrT) (c Ho (c qrU qrU)))) qrQ
lemma rm5:Aug 1 2 109 0 88 65 0:=matrix_leaf (by decide)
abbrev paG:=a dD dE
abbrev qrV:=u rm5 (e (a (e c5 yA) paG) (e paG p1B))
abbrev paH:=e c5 jF
lemma rm6:Aug 1 5 27 0 0 0 5:=matrix_leaf (by decide)
lemma rm7:Aug 1 5 27 0 0 27 0:=matrix_leaf (by decide)
abbrev qrW:=C 10 (m qrV qrV) (A 5 (c (j (e paH paH) (e (i oU mE) p1R)) (a (a RA Ui) (b rm6 rm7))) (j (m Ul (e paH Um)) (j Ul (i (e Sm (a pVJ gU)) (e Uo Uo)))))
abbrev qrX:=B 14 qrW qrW
abbrev qrY:=B 28 qrX qrX
lemma qrZ:Aug 1 4 27 0 68 10 0:=matrix_leaf (by decide)
abbrev qr0:=d gX gX
abbrev qr1:=d dT dT
lemma paI:Aug 1 4 13 0 39 0 1:=matrix_leaf (by decide)
abbrev qr2:=b paI paI
abbrev qr3:=e qr2 (a Er gM)
abbrev qr4:=t qr3 qr3
abbrev paJ:=f rK p03
abbrev qr5:=l (w (f qrZ (f qrZ (a (d qr0 qr0) (f qr1 (d D0 D0))))) (m qr4 qr4)) (b (c (j qQ (g Nw pC2)) (c zM zM)) (c (c (d rK (b rK rK)) (f rK paJ)) (c paJ paJ)))
abbrev qr6:=a (a pAV gM) D0
lemma qr7:Aug 1 6 13 0 30 8 0:=matrix_leaf (by decide)
lemma qr8:Aug 1 6 27 0 54 18 0:=matrix_leaf (by decide)
abbrev qr9:=a (a (b qr7 qr7) (c dT (c dT dT))) (b qr8 qr8)
lemma rm8:Aug 1 8 54 0 113 40 0:=matrix_leaf (by decide)
abbrev Hp:=f eP qX
abbrev qsA:=b Hp Hp
abbrev qsB:=b p2 p2
abbrev qsC:=h c7 c7
abbrev qsD:=h (c p5 QM) qsC
lemma qsE:Aug 1 9 14 0 84 0 3:=matrix_leaf (by decide)
abbrev qsF:=a (h (s V7 V7) (b xD xD)) (b qsE qsE)
abbrev qsG:=B 2 qsF qsF
abbrev qsH:=B 4 qsG qsG
abbrev zP:=f eP Hp
abbrev qsI:=c pZ8 GN
lemma qsJ:Aug 1 16 55 0 176 44 0:=matrix_leaf (by decide)
abbrev qsK:=e g0 (a jF aH)
lemma qsL:Aug 1 3 55 0 132 11 0:=matrix_leaf (by decide)
abbrev qsM:=b qsL qsL
abbrev qsN:=d (s qsK qsK) (d qsM qsM)
abbrev qsO:=D 2 qsN qsN
abbrev paK:=o b9 uS
abbrev qsP:=d paK paK
abbrev qsQ:=d x6 (b TM TM)
abbrev paL:=b Y6 (n V3 (h qsQ qsQ))
lemma qsR:Aug 1 5 8 0 16 0 3:=matrix_leaf (by decide)
abbrev qsS:=b qsR qsR
abbrev qsT:=b qsS qsS
abbrev qsU:=B 2 (n (f gG ZT) (h dC qF)) (u (a D3 D3) (i qsT (D 2 Ra (t p5 p5))))
abbrev qsV:=q paL paL
abbrev qsW:=B 65 (C 56 qrY qrY) (A 33 (C 18 (A 7 qr5 qr5) (D 16 (D 2 (f (a qr6 qr6) (b qr9 qr9)) (B 2 rm8 (i (c qsA qsA) (i (c qsB qsB) (B 1 qsD qsD))))) (A 8 qsH qsH))) (C 22 (B 8 (b (g (c (f eP (c qX qX)) (f eP (f eP (f eP (f eP zP))))) (h (c (c iS (f TA pXR)) (a DC DW)) (h qsI qsI))) (b qsJ qsJ)) (w qsO qsO)) (A 12 (F 4 (q (d (a (h Vg lX) Ql) (a qsP qsP)) paL) (D 2 qsU qsU)) (F 6 qsV qsV))))
lemma qsX:Aug 1 34 109 0 1904 53 0:=matrix_leaf (by decide)
abbrev qsY:=h n1 t8
abbrev qsZ:=c (e hR (e cD Su)) (a p3 (a qsY qsY))
abbrev Hq:=d He He
lemma paM:Aug 1 5 27 0 45 18 0:=matrix_leaf (by decide)
abbrev qs0:=d n1 n1
abbrev qs1:=t c4 PF
abbrev qs2:=e dD dY
abbrev Hr:=a uF Ui
abbrev qs3:=m (c Hq Hq) (c (s qs2 qs2) Hr)
lemma rm9:Aug 1 6 12 0 60 0 1:=matrix_leaf (by decide)
lemma rnA:Aug 1 6 12 0 60 2 0:=matrix_leaf (by decide)
abbrev qs4:=o Xt (b rm9 rnA)
abbrev qs5:=g cQ qqF
abbrev qs6:=j (f (e UK p11) (a (n pX7 EI) (b qs4 qs4))) (k (a (a pKO Of) qi5) (b qs5 (f p0G p0I)))
lemma qs7:Aug 1 7 8 0 49 1 0:=matrix_leaf (by decide)
abbrev qs8:=h pvZ (b qs7 qs7)
abbrev qs9:=o QX pP0
abbrev paN:=h qs9 qs9
abbrev paO:=a dP dP
lemma qtA:Aug 1 6 27 0 90 12 0:=matrix_leaf (by decide)
abbrev qtB:=b qtA qtA
abbrev qtC:=f dT qr1
abbrev qtD:=a (a dD aH) qV
lemma qtE:Aug 1 6 13 0 60 3 0:=matrix_leaf (by decide)
abbrev qtF:=j (c (e (f Z9 (d Z9 (a qI aH))) (a (E 1 UN (E 1 UN dY)) qh1)) (d qtD qtD)) (c (i (a iA Eu) (e E6 E6)) (a (a (b qtE qtE) qtC) pZW))
abbrev qtG:=A 17 (F 8 (F 4 (j (B 1 qsZ qsZ) (k (d Hq Hq) (l paM (i (a y2 (h qs0 qs0)) (e qs1 qs1))))) (B 2 qs3 qs3)) (F 4 qs6 qs6)) (C 8 (C 9 (a (a (b qs8 qs8) paN) (a paN paN)) (l (a (a (h (j i5 i5) Kv) FA) (a zH qjQ)) (c (g (a paO bE) Uq) (a qtB (a (b S4 S4) qtC))))) (B 4 qtF qtF))
abbrev qtH:=B 34 qsX qtG
lemma Hs:Aug 1 3 54 0 81 27 0:=matrix_leaf (by decide)
lemma rnB:Aug 1 3 27 0 9 24 0:=matrix_leaf (by decide)
abbrev paP:=g (d Hs qq6) (g (b rnB (a s3 cC)) (a pOI (d PP aG)))
lemma rnC:Aug 1 4 13 0 28 6 0:=matrix_leaf (by decide)
abbrev qtI:=j (d Yc Yc) (g (f rnC (a (W FN FN) Of)) (b (k (Z 1 0 0 (U (V nJ)) d8) Uc) Ud))
lemma rnD:Aug 1 9 55 0 72 47 0:=matrix_leaf (by decide)
abbrev qtJ:=g (d ZD ZD) (a qjF (a GG GG))
lemma rnE:Aug 1 3 55 0 69 32 0:=matrix_leaf (by decide)
lemma rnF:Aug 1 5 14 0 35 7 0:=matrix_leaf (by decide)
abbrev qtK:=b rnF R6
abbrev qtL:=a (a Yn Yq) qtK
abbrev Ht:=X 10 0 0 (V oG) b7
abbrev qtM:=a (o gI Ht) w5
abbrev paQ:=g (e qtL qtL) (i (a (B 1 qJ (a (s dU hV) (h t8 t8))) qtK) (e qtM qtM))
abbrev qtN:=E 10 paQ (D 5 paQ paQ)
abbrev qtO:=E 30 (B 12 (r paP (j paP paP)) (A 6 (g qtI qtI) (B 6 rnD (j qtJ (k rnE qtJ))))) (D 15 qtN qtN)
abbrev qtP:=C 51 qtO qtO
abbrev qtQ:=D 660 (E 381 (A 165 (B 84 (B 42 (B 21 (v (C 12 qqD (r qqE qqE)) (j qqD qiC)) Z1) Z2) (B 42 Z2 Z2)) (L 84 (B 42 (B 21 (B 9 Z3 Z3) Z4) (B 21 Z4 Z4)) (B 42 qq4 qq4))) (D 192 (B 96 qrQ paF) (B 96 paF paF))) (D 306 (D 177 qsW qsW) (B 170 (B 102 (B 34 qsX qtH) qtP) (B 102 (B 34 qtG qtH) qtP)))
lemma rwM:Aug 67 109 173 3641 0 0 0:=H 2736 rmR (L 1368 qtQ qtQ)
lemma zQ:Aug 1 3 69 0 63 48 0:=matrix_leaf (by decide)
abbrev paR:=i (a k2 Fq) (e k2 mI)
lemma paS:Aug 1 7 69 0 336 21 0:=matrix_leaf (by decide)
abbrev qtR:=a qhG VG
lemma qtS:Aug 1 3 18 0 18 0 2:=matrix_leaf (by decide)
abbrev paT:=a kY a9
abbrev Hu:=A 5 (i qtR qtR) (E 5 (b WO WO) (g (a (e x3 x3) eJ) (q qtS paT)))
lemma qtT:Aug 1 3 35 0 39 22 0:=matrix_leaf (by decide)
abbrev paU:=e (a WW WW) (t qtT (B 1 qtT (a (a Ua bT) iG)))
abbrev paV:=t paU paU
abbrev paW:=u paU paV
abbrev Hv:=w paW (m paV paV)
abbrev qtU:=B 14 (C 18 (f (l zQ paR) (b paS (b paS paS))) (E 18 zQ (C 9 Hu Hu))) (B 7 Hv Hv)
abbrev qtV:=b zQ zQ
lemma qtW:Aug 1 6 34 0 42 27 0:=matrix_leaf (by decide)
abbrev paX:=a gF k8
abbrev qtX:=s paX paX
abbrev zR:=m paX qtX
abbrev qtY:=i G4 G7
abbrev qtZ:=c qtY Fs
lemma qt0:Aug 1 6 17 0 18 14 0:=matrix_leaf (by decide)
abbrev Hw:=c gA gA
abbrev qt1:=g zR qtZ
lemma qt2:Aug 1 6 35 0 36 29 0:=matrix_leaf (by decide)
abbrev qt3:=E 15 (g (l qtW (l qtW zR)) (b qtZ (a (b qt0 qt0) (c gA Hw)))) (D 9 qt1 (B 9 (a (c jQ Hh) (b qt2 qt2)) (E 9 zQ Hu)))
abbrev Hx:=d pD pE
abbrev qt4:=v (c Hx Hx) (v qjH (k gO (o LF C2)))
lemma Hy:Aug 1 4 22 0 22 0 3:=matrix_leaf (by decide)
abbrev qt5:=e mS mS
abbrev paY:=B 2 Hy qt5
abbrev jR:=z d9 d9
abbrev paZ:=c jR jR
abbrev qt6:=b Hy paZ
abbrev qt7:=d Hy qt6
abbrev rQ:=i b6 vQ
abbrev zS:=a kO kO
abbrev qt8:=j (a Hx Hx) (q paZ (d (e rQ eV) zS))
abbrev qt9:=b NZ N0
abbrev quA:=a hO hO
abbrev pa0:=a kY fA
abbrev quB:=k rB pa0
abbrev quC:=j (b quA quA) (d (l Y7 quB) (d g1 g1))
abbrev Hz:=e gF Ce
abbrev quD:=A 11 (r (j qtX zR) (j zR zR)) (w (m (j Hz qtY) (c Hz (c q2 q2))) (w U9 (w q2 (m Hz Hz))))
abbrev pa1:=i aV Vn
abbrev pa2:=i hM pa1
abbrev pa3:=z g4 g4
abbrev pa4:=c pa3 pa3
abbrev pa5:=c pa3 pa4
abbrev quE:=c (f pa2 pa4) pa5
abbrev pa6:=B 11 quD (A 7 (F 2 quE quE) (v (c (w qt6 (D 2 pa2 pa2)) pa5) (c (f (a (g bA K1) nU) pa4) pa5)))
abbrev pa7:=F 134 (C 35 qtU qtU) (C 77 (E 42 (D 6 (C 9 (d qtV qtV) Hu) (l paW paW)) (D 21 qt3 qt3)) (B 55 (A 11 (F 5 (v qt4 qt4) (j (f paY (f Hy qt7)) qt8)) (F 6 (j (f paY (a qt9 qt9)) qt8) (v quC quC))) (B 33 quD pa6)))
abbrev pa8:=C 7 Hv Hv
lemma pa9:Aug 1 2 69 0 42 48 0:=matrix_leaf (by decide)
abbrev quF:=a dX sY
abbrev quG:=c quF quF
lemma quH:Aug 1 5 18 0 65 5 0:=matrix_leaf (by decide)
lemma pbA:Aug 1 7 17 0 49 10 0:=matrix_leaf (by decide)
abbrev quI:=b pbA pbA
abbrev quJ:=b pbA (b quI quI)
abbrev quK:=d quJ quJ
abbrev quL:=h Cv Cv
lemma quM:Aug 1 9 9 0 45 0 4:=matrix_leaf (by decide)
abbrev pbB:=c Hw Hw
abbrev quN:=a Y1 yL
lemma pbC:Aug 1 7 35 0 98 21 0:=matrix_leaf (by decide)
abbrev quO:=b pbC (b pbC pbC)
lemma quP:Aug 1 6 35 0 174 6 0:=matrix_leaf (by decide)
abbrev pbD:=r (a qoR (b quP quP)) (j paR paR)
abbrev quQ:=B 12 pbD (B 6 pbD pbD)
abbrev quR:=c jQ (c Hh Hh)
lemma quS:Aug 1 22 35 0 132 29 0:=matrix_leaf (by decide)
lemma quT:Aug 1 2 11 0 16 3 0:=matrix_leaf (by decide)
abbrev g6:=a (a (d quT quT) (a b4 BC)) pv9
abbrev rR:=a aT aT
abbrev quU:=f g6 (f g6 (f g6 (a (a rR hR) pvF)))
abbrev quV:=d g6 g6
abbrev HA:=T 1 a5 pmS
abbrev quW:=a HA hQ
abbrev pbE:=e quW kC
abbrev quX:=C 5 (m pbE pbE) (j pbE (i (a Wp aN) pG9))
abbrev quY:=C 9 (c quV quV) quX
abbrev pbF:=F 18 (C 9 (f g6 (f g6 (f g6 (f g6 quU)))) quY) (C 9 quY (C 9 quU quX))
abbrev quZ:=b x7 x7
abbrev qu0:=d quZ quZ
abbrev qu1:=n Vy (h qu0 qu0)
lemma pbG:Aug 1 8 11 0 55 0 3:=matrix_leaf (by decide)
abbrev pbH:=b pbG pbG
abbrev qu2:=c (d hJ CN) pBR
lemma qu3:Aug 1 3 45 0 18 39 0:=matrix_leaf (by decide)
abbrev pbI:=d qu3 (b qu3 (a zS cM))
abbrev qu4:=a iX iX
abbrev HB:=z g4 jL
abbrev qu5:=j pbI (d (g qu4 KV) (a HB qe7))
abbrev qu6:=j (c pbI pbI) qu5
abbrev pbJ:=d iX iX
abbrev pbK:=d aN aN
lemma qu7:Aug 1 5 45 0 135 18 0:=matrix_leaf (by decide)
lemma pbL:Aug 1 5 45 0 135 0 2:=matrix_leaf (by decide)
abbrev qu8:=c (g (a pbJ pbJ) (g pbK (d hJ d4))) (b qu7 (b pbL pbL))
abbrev pbM:=F 9 (j (j (g (a qu1 qu1) (g (b pbG pbH) qu2)) qu5) qu6) (r qu6 (j qu8 qu8))
abbrev rS:=B 18 pbF pbM
abbrev pbN:=B 45 rS rS
lemma rnG:Aug 1 4 45 0 36 36 0:=matrix_leaf (by decide)
abbrev qu9:=a eV kX
abbrev fJ:=a fY aI
abbrev HC:=a fJ d4
lemma qvA:Aug 1 2 45 0 18 36 0:=matrix_leaf (by decide)
abbrev qvB:=a lQ aK
abbrev qvC:=f qvA (d qvA (a jR qvB))
abbrev zT:=o bR CU
abbrev HD:=h vK vK
abbrev pbO:=a zT HD
lemma qvD:Aug 1 4 11 0 22 0 2:=matrix_leaf (by decide)
abbrev qvE:=c (i (a pbO (b qvD qvD)) poS) (b qu7 pbL)
lemma qvF:Aug 1 4 45 0 120 15 0:=matrix_leaf (by decide)
lemma qvG:Aug 1 2 45 0 60 15 0:=matrix_leaf (by decide)
lemma rnH:Aug 1 2 6 1 4 1 0:=matrix_leaf (by decide)
lemma rnI:Aug 1 2 6 0 5 1 1:=matrix_leaf (by decide)
lemma rnJ:Aug 1 2 45 0 30 30 0:=matrix_leaf (by decide)
abbrev qvH:=a b8 cI
abbrev qvI:=a qvH aN
lemma rnK:Aug 1 2 11 1 7 3 0:=matrix_leaf (by decide)
lemma qvJ:Aug 1 5 45 0 150 15 0:=matrix_leaf (by decide)
lemma qvK:Aug 1 2 45 0 6 42 0:=matrix_leaf (by decide)
lemma HF:Aug 1 3 21 0 42 0 1:=matrix_leaf (by decide)
lemma rnL:Aug 1 2 24 0 6 21 0:=matrix_leaf (by decide)
lemma qvL:Aug 1 2 22 0 22 0 1:=matrix_leaf (by decide)
abbrev qvM:=d qvL qvL
abbrev qvN:=e qvM tV
lemma rnM:Aug 1 3 4 0 6 0 2:=matrix_leaf (by decide)
lemma rnN:Aug 1 2 5 0 5 3 0:=matrix_leaf (by decide)
lemma rnO:Aug 1 2 35 0 22 24 0:=matrix_leaf (by decide)
abbrev HG:=e k8 Ce
abbrev qvO:=s HG HG
lemma qvP:Aug 1 6 35 0 144 11 0:=matrix_leaf (by decide)
abbrev qvQ:=b qvP qvP
abbrev pbP:=c (u rnO qvO) qvQ
abbrev qvR:=F 5 (m pbP pbP) (j pbP (c (m HG qvO) qvQ))
abbrev rnP:=B 108 pbN (B 63 rS (B 36 pbF (F 18 (C 9 (r (d (l rnG (d (i qu9 (i kX kB)) (a HC pU))) (d qvC qvC)) (l qvE qvE)) (B 4 (j (m (b qvF qvF) (u (d qvG qvG) (e (a (T 1 a5 (d rnH rnI)) hQ) AY))) (c (k rnJ (i qvI (e (f rnK X0) nP))) (b qvJ qvJ))) (m (m (f qvK (a (b HF HF) (d rnL NL))) (t qvN qvN)) (m (f qvK (a (a (a a0 (n aD (b V4 rnM))) eF) pnG)) (i (a mN mN) (i mN (a (F 2 aT (u rnN Ch)) aM))))))) (B 9 qvR qvR))))
abbrev qvS:=B 117 pbN (B 72 rS (B 45 pbF rS))
abbrev rnQ:=A 783 (B 357 (B 204 pa7 pa7) (B 153 pa7 (F 111 (B 28 pa8 (B 14 pa8 pa8)) (C 66 (E 36 (k (E 6 pa9 (E 6 pa9 (E 6 pa9 qt1))) (i (b (e (h quG quG) (c (a (n hV dB) fD) (b quH quH))) (a quK quK)) (D 2 (a (h (O 0 quL (W Qx Qx)) (b (c (o j8 gM) q7) (b quM quM))) (f FX (b pbB pbB))) (f (s quN quN) (b quO quO))))) (D 18 quQ quQ)) (B 33 pa6 (B 33 (a (c jQ (c quR quR)) (b quS quS)) pa6)))))) (L 378 (B 207 rnP qvS) (B 207 (B 81 pbN (B 36 rS (B 18 pbM pbM))) qvS))
abbrev g7:=a a6 hQ
abbrev rT:=i (a (f f5 b6) hN) (s eY eY)
abbrev HH:=j g7 rT
abbrev pbQ:=a bS bB
abbrev qvT:=d pbQ pbQ
abbrev zU:=W c0 c0
abbrev mW:=e aQ Wp
abbrev qvU:=e m8 m8
abbrev pbR:=i mW qvU
abbrev qvV:=c aI (b JX JX)
abbrev HI:=a qvV qvV
abbrev qvW:=a HI HI
abbrev qvX:=g Pc (G 3 lE Dj)
abbrev qvY:=b pD qeC
abbrev qvZ:=h fF fF
abbrev qv0:=d qvZ qvZ
abbrev qv1:=c jL jL
abbrev qv2:=g (b qvX (a (h k6 k6) (d qvY qvY))) (a (Z 21 0 3 (V (U qv0)) (U Tx)) (b qv1 qv1))
abbrev jS:=e aQ qvH
lemma rnR:Aug 1 3 21 0 0 0 3:=matrix_leaf (by decide)
lemma rnS:Aug 1 3 21 0 0 21 0:=matrix_leaf (by decide)
abbrev zV:=b rnR rnS
abbrev qv3:=a mL aP
abbrev rU:=a kM aY
abbrev pbS:=e rU rU
abbrev qv4:=i (a jS zV) (i qv3 pbS)
abbrev eR:=a aA hM
abbrev aR:=T 0 aW hQ
abbrev qv5:=z J1 bY
abbrev qv6:=a qv5 aF
abbrev zW:=e aR (a qv6 bV)
abbrev pbT:=a dU dU
abbrev rV:=z pbT bV
abbrev HJ:=a zW (a rV (a lQ lQ))
abbrev qv7:=s HJ HJ
abbrev qv8:=m HJ qv7
lemma rW:Aug 1 4 42 0 42 0 3:=matrix_leaf (by decide)
abbrev zX:=c a6 a6
abbrev zY:=e zX mS
abbrev qv9:=e zY zY
lemma rnT:Aug 1 4 43 0 43 0 3:=matrix_leaf (by decide)
lemma pbU:Aug 1 4 85 0 85 0 3:=matrix_leaf (by decide)
abbrev rX:=f aR eR
abbrev qwA:=a rX rX
lemma rnU:Aug 1 2 22 0 0 22 0:=matrix_leaf (by decide)
lemma rnV:Aug 1 2 22 0 0 0 2:=matrix_leaf (by decide)
abbrev qwB:=f rnU (f rnV dV)
abbrev qwC:=a (a yV lL) qwB
lemma qwD:Aug 1 5 6 0 6 0 4:=matrix_leaf (by decide)
abbrev pbV:=l qwD B1
abbrev qwE:=l qwD pbV
lemma qwF:Aug 1 5 6 0 12 0 3:=matrix_leaf (by decide)
abbrev qwG:=b qwF qwF
abbrev qwH:=a qwE (b qwG qwG)
abbrev qwI:=g (b MI MI) qwH
abbrev qwJ:=t Go Go
abbrev pbW:=O 2 Gn qwJ
abbrev qwK:=i pbW pbW
abbrev pbX:=a aA aN
lemma rnW:Aug 1 3 22 0 0 0 3:=matrix_leaf (by decide)
lemma rnX:Aug 1 3 22 0 0 22 0:=matrix_leaf (by decide)
abbrev qwL:=b rnW rnX
abbrev qwM:=a pbX qwL
abbrev qwN:=b (m zW (s zW zW)) (c qwM qwM)
abbrev qwO:=b Pb (b Pb o3)
abbrev qwP:=g qwO (o paC pN8)
abbrev pbY:=b dB dB
abbrev qwQ:=W paC l3
abbrev qwR:=H 3 pbY qwQ
abbrev qwS:=n gE gN
abbrev pbZ:=A 18 (D 10 (d (g (B 2 rW qv9) (l rnT (i zY qt5))) (b pbU (b pbU pbU))) (D 10 (a qwA qwC) (A 4 (g qwI qwI) (a (a qwK (b MN MN)) (b ZY ZY))))) (D 12 (g qwN qwN) (A 6 (g qwP (a qwR (o Tj (W pbY pbY)))) (g qwP (a qwR (o dB (b qwS Mx))))))
abbrev mX:=z fF fF
abbrev rY:=a mX uC
lemma rZ:Aug 1 3 21 0 21 0 2:=matrix_leaf (by decide)
abbrev pb0:=d rZ (b rZ rZ)
abbrev qwT:=a rY (a jL rI)
lemma qwU:Aug 1 4 10 0 10 0 3:=matrix_leaf (by decide)
abbrev pb1:=b qwU zX
abbrev pb2:=i aV vQ
abbrev qwV:=D 2 Qq pb2
abbrev qwW:=o qR FN
abbrev pb3:=a qwW qS
abbrev qwX:=e pb3 pb3
abbrev qwY:=i (e pb1 pb3) qwX
abbrev qwZ:=a g4 uC
abbrev qw0:=a xY xY
abbrev qw1:=i qw0 qwV
abbrev pb4:=A 7 (r (a (a rY pb0) qwT) (g (e (i pb1 qwV) (a FM p74)) qwY)) (C 7 (a qwT (a pb0 qwZ)) (g (i qw1 qwX) qwY))
lemma pb5:Aug 1 5 171 0 345 102 0:=matrix_leaf (by decide)
abbrev pb6:=a aR N8
abbrev qw2:=e (e pb6 zW) HJ
abbrev qw3:=a eR eR
abbrev pb7:=a dQ cI
abbrev qw4:=e eR (a pb7 aC)
abbrev pb8:=k qw2 (i (e qw3 (a (a oQ aC) dV)) (e qw4 qw4))
abbrev qw5:=E 15 pb5 (E 15 pb5 (E 15 pb5 (D 10 pb8 (x pb8 pb8))))
lemma pb9:Aug 1 2 171 0 138 102 0:=matrix_leaf (by decide)
abbrev pcA:=a eE aF
lemma rnY:Aug 1 5 21 0 0 0 5:=matrix_leaf (by decide)
lemma rnZ:Aug 1 5 21 0 0 21 0:=matrix_leaf (by decide)
abbrev qw6:=b rnY rnZ
lemma rn0:Aug 1 5 24 0 0 0 5:=matrix_leaf (by decide)
lemma rn1:Aug 1 5 24 0 0 24 0:=matrix_leaf (by decide)
abbrev qw7:=b rn0 rn1
abbrev qw8:=C 10 (u pb9 (u pb9 (u pb9 qw2))) (A 5 (c (j (e (a (a (a eE a5) bV) aR) (e aR (a pcA bV))) qv4) (a (a rX qw6) (a (a fN Qr) qw7))) (j qv7 qv8))
abbrev qw9:=B 12 qw8 qw8
abbrev qxA:=B 24 qw9 qw9
abbrev qxB:=g aA AD
lemma qxC:Aug 1 2 42 0 18 33 0:=matrix_leaf (by decide)
abbrev pcB:=a g7 g7
abbrev HK:=a (z Fx Fx) XC
lemma zZ:Aug 1 4 21 0 21 0 3:=matrix_leaf (by decide)
abbrev HL:=b zZ zZ
abbrev qxD:=d rT HL
abbrev qxE:=f qxD HK
lemma rn2:Aug 1 4 10 0 0 10 0:=matrix_leaf (by decide)
lemma rn3:Aug 1 4 10 0 0 0 4:=matrix_leaf (by decide)
abbrev qxF:=b rn2 rn3
abbrev qxG:=e qxF mS
abbrev qxH:=Z 12 0 0 (U (V (U dX))) (V (U Ox))
abbrev qxI:=z (a qxH qxH) XC
abbrev qxJ:=c (D 2 qw1 (B 1 qxG qxG)) (c qxI qxI)
abbrev pcC:=l Qm (j f7 (c CR bE))
abbrev pcD:=l Qm pcC
abbrev qxK:=A 6 qxJ (v pcD (j (d wH wH) (k wH (q wH (q Py (l Py (g a1 gT)))))))
abbrev HN:=i fJ pa1
abbrev qxL:=a a6 X0
abbrev HO:=c qxL qxL
abbrev pcE:=c HO HO
lemma rn4:Aug 1 7 11 0 0 0 7:=matrix_leaf (by decide)
lemma rn5:Aug 1 7 11 0 0 11 0:=matrix_leaf (by decide)
abbrev qxM:=a hS (b rn4 rn5)
lemma qxN:Aug 1 2 5 1 3 1 0:=matrix_leaf (by decide)
abbrev z0:=c aR aR
lemma rn6:Aug 1 2 5 0 2 0 2:=matrix_leaf (by decide)
abbrev pcF:=c d9 d9
abbrev qxO:=a HA d9
abbrev qxP:=e aR qxO
lemma rn7:Aug 1 15 85 0 255 0 12:=matrix_leaf (by decide)
abbrev HQ:=a kM b6
abbrev qxQ:=a HQ aN
abbrev d0:=e a6 eY
abbrev qxR:=e (a d0 aR) (e aR quW)
abbrev pcG:=m qxR qxR
abbrev HR:=a eR qu4
abbrev qxS:=a dZ cY
abbrev HS:=a eR qxS
lemma rn8:Aug 1 15 21 0 63 0 12:=matrix_leaf (by decide)
abbrev qxT:=l rn8 (v pHB (c pCM vB))
abbrev qxU:=c HB HB
abbrev r0:=b k0 lT
abbrev qxV:=G 3 r0 DU
abbrev qxW:=a qxV (n r0 DV)
lemma rn9:Aug 1 3 21 0 3 20 0:=matrix_leaf (by decide)
abbrev HT:=a gC cY
abbrev qxX:=b rn9 HT
abbrev qxY:=d L3 L4
lemma roA:Aug 1 3 86 0 21 79 0:=matrix_leaf (by decide)
abbrev qxZ:=a eV aN
lemma pcH:Aug 1 3 171 0 306 69 0:=matrix_leaf (by decide)
abbrev qx0:=d pcH (b pcH pcH)
abbrev pcI:=E 36 pbZ (D 33 (c (g (a (a qxX qxX) (a (a (a Da Da) pB3) (a qxY nU))) (l roA (e (i HT pbS) (e zV qxZ)))) (c qx0 qx0)) pbZ)
abbrev qx1:=C 255 (C 129 (B 69 (E 39 (A 12 (A 6 (g (d HH (n k6 pYD)) (g (d qvT qvT) (H 3 (W zU zU) Tx))) (d (j pbR pbR) (a (a (o k5 pxT) (b HI HI)) (b qvW qvW)))) (A 6 qv2 qv2)) (E 33 (g (c qv4 (a (a eR zV) (a p71 XK))) qv8) pbZ)) (E 30 (D 26 pb4 (B 13 pb4 pb4)) (D 15 qw5 qw5))) (D 81 qxA (B 42 (A 20 (A 10 (r (f (d (a qxB (a a0 aS)) (d qxC pcB)) (a HK HK)) (g qxE qxE)) (A 6 qxJ (v pcD pcD))) (A 10 qxK qxK)) (A 21 (B 15 (g (c (c (e HN jS) (a HO HO)) (a pcE pcE)) (m (e qxM (a (h (o qxN Pa) pDE) (n cD pDF))) (m (a z0 (a (a (f C6 (d rn6 dU)) HD) pcF)) (s qxP qxP)))) (B 15 rn7 (C 8 (w (i (a qxQ eR) (e jS qvI)) pcG) (w pcG pcG)))) (B 15 (g (j (c HR HR) (j HR (c pbR HR))) (j (c HS HS) (j HS (c (i jS qvU) HS)))) (A 6 (A 6 qxT (v pcC pcC)) (g qxT (j qxU (j HB qxW))))))))) (C 138 (D 69 qxA pcI) (D 69 pcI pcI))
abbrev qx2:=B 516 qx1 qx1
lemma rwN:Aug 69 105 171 3612 0 0 0:=D 2064 rnQ (B 1032 qx2 qx2)
lemma g8:Aug 1 19 71 0 418 49 0:=matrix_leaf (by decide)
abbrev pcJ:=e HG yX
abbrev pcK:=k pcJ p7A
abbrev pcL:=B 19 g8 (C 10 (C 5 (D 2 pcJ pcJ) pcK) (C 5 pcK pcK))
abbrev qx3:=B 19 pcL pcL
abbrev qx4:=b g8 g8
abbrev qx5:=D 19 (B 38 qx3 qx3) (B 19 (b g8 qx4) (B 19 qx4 (B 19 g8 (B 19 g8 (B 19 g8 (B 19 g8 (B 19 g8 pcL)))))))
lemma roB:Aug 1 5 25 0 75 10 0:=matrix_leaf (by decide)
lemma qx6:Aug 1 5 25 0 75 0 2:=matrix_leaf (by decide)
abbrev qx7:=c (t SG SG) (b roB qx6)
lemma qx8:Aug 1 2 25 0 40 5 0:=matrix_leaf (by decide)
abbrev qx9:=f (d qx8 qx8) (f R0 (c Es Es))
abbrev qyA:=c (j Es (k a7 (i (a s6 dS) (t eD eD)))) qx9
abbrev pcM:=A 5 (v (m (c Et Et) qx7) qyA) (F 2 qyA (m qx9 qx7))
lemma qyB:Aug 1 3 25 0 15 20 0:=matrix_leaf (by decide)
abbrev HU:=a Bh cY
abbrev pcN:=b qyB HU
abbrev qyC:=d qyB pcN
abbrev pcO:=a qyC qyC
lemma roC:Aug 1 4 50 0 128 18 0:=matrix_leaf (by decide)
abbrev qyD:=e DM (e eN (h f0 bU))
abbrev qyE:=a HU HU
abbrev qyF:=e (T 1 (q CM hJ) (e Dq OI)) (e Xn (e lR OI))
abbrev qyG:=i qH MX
lemma roD:Aug 1 3 50 0 30 40 0:=matrix_leaf (by decide)
lemma roE:Aug 1 5 50 0 150 20 0:=matrix_leaf (by decide)
abbrev qyH:=f xF qG
abbrev qyI:=C 5 (j pcO (d (e qyG (e aP iA)) (a pcN pcN))) (c (D 5 roD qyF) (b roE (a qyH qyH)))
lemma roF:Aug 1 18 25 0 200 0 10:=matrix_leaf (by decide)
lemma pcP:Aug 1 3 25 0 45 10 0:=matrix_leaf (by decide)
lemma qyJ:Aug 1 9 25 0 135 10 0:=matrix_leaf (by decide)
lemma roG:Aug 1 4 16 0 48 4 0:=matrix_leaf (by decide)
lemma qyK:Aug 1 4 16 0 48 0 1:=matrix_leaf (by decide)
abbrev pcQ:=W jH jH
abbrev qyL:=s (a (d q3 (d mK (n bY wU))) (b roG (b qyK qyK))) (e (a pcQ pcQ) (e pcQ (h (o dQ qN) gV)))
abbrev pcR:=B 30 (C 10 pcM pcM) (F 15 (C 8 (C 5 (m pcO (B 2 roC (e qyD qyD))) (C 5 pcO (D 5 qyE qyF))) qyI) (C 7 qyI (i (x roF (c (C 5 (b pcP pcP) Fd) (b qyJ qyJ))) (s qyL qyL))))
lemma roH:Aug 1 3 71 0 33 60 0:=matrix_leaf (by decide)
abbrev pcS:=l roH (i (e uP jI) p8A)
abbrev qyM:=q pcS pcS
abbrev pcT:=e gQ (z (d UA aE) gQ)
lemma roI:Aug 1 7 18 0 72 0 3:=matrix_leaf (by decide)
abbrev qyN:=k e6 Fy
abbrev qyO:=k e6 (k e6 qyN)
abbrev qyP:=O 0 (H 1 qN Qd) nX
abbrev qyQ:=e qyP qyP
abbrev qyR:=B 27 pcM (C 13 (C 8 qyM (D 5 pcS (g (a (a pXU eJ) (a eJ eJ)) (e (e pcT pcT) (a pcT eJ))))) (C 7 qyM (A 4 (g (n nX PZ) (l roI (a qyO p6P))) (i qyQ qyQ))))
abbrev qyS:=B 224 (C 95 qx5 qx5) (B 124 (B 50 pcR pcR) (B 74 pcR (C 37 qyR qyR)))
lemma jT:Aug 1 9 71 0 270 41 0:=matrix_leaf (by decide)
abbrev qyT:=i (a qoU g1) p45
lemma qyU:Aug 1 6 35 0 114 16 0:=matrix_leaf (by decide)
lemma qyV:Aug 1 2 18 0 24 6 0:=matrix_leaf (by decide)
abbrev mY:=a pz8 (d qyV qyV)
abbrev qyW:=l jT (c qyT (a (b qyU qyU) (f mY (d mY mY))))
abbrev qyX:=l qyW qyW
abbrev pcU:=b jT jT
abbrev qyY:=b jT pcU
abbrev qyZ:=m Zf Zf
abbrev qy0:=B 9 qyY (B 9 jT (B 9 jT (B 9 jT (a (A 9 (n cW p6I) (A 9 h9 (E 8 Ze (w qyZ qyZ)))) (a pyQ (a zH zH))))))
abbrev qy1:=i p4T (e jI jI)
abbrev qy2:=C 9 (q qy1 qy1) (A 6 (g (a (f p2W paK) y5) FE) (g (a UW y5) FE))
abbrev qy3:=B 15 qy2 qy2
lemma qy4:Aug 1 10 17 0 60 11 0:=matrix_leaf (by decide)
abbrev qy5:=c gA pbB
lemma qy6:Aug 1 10 36 0 80 28 0:=matrix_leaf (by decide)
abbrev z1:=a (a (b qy4 qy4) qy5) (b qy6 qy6)
lemma roJ:Aug 1 5 71 0 35 64 0:=matrix_leaf (by decide)
lemma pcV:Aug 1 5 71 0 150 41 0:=matrix_leaf (by decide)
abbrev pcW:=C 5 (D 30 qy3 qy3) (E 5 z1 (D 5 z1 (x z1 (x z1 (x z1 (c (x roJ (j (e MT p8H) qyT)) (b pcV (b pcV pcV))))))))
abbrev qy7:=D 130 (B 65 (C 9 (D 6 qyX qyX) (D 9 (b jT (b pcU pcU)) qy0)) pcW) (B 65 pcW pcW)
lemma qy8:Aug 1 3 71 0 159 18 0:=matrix_leaf (by decide)
lemma pcX:Aug 1 13 71 0 533 30 0:=matrix_leaf (by decide)
abbrev qy9:=b pcX pcX
abbrev qzA:=b qy9 qy9
lemma roK:Aug 1 10 26 0 60 20 0:=matrix_leaf (by decide)
lemma roL:Aug 1 5 26 0 10 24 0:=matrix_leaf (by decide)
abbrev qzB:=b EO pWJ
abbrev qzC:=n cK gK
abbrev qzD:=c pWK (b qzC qzC)
lemma pcY:Aug 1 2 13 0 10 8 0:=matrix_leaf (by decide)
abbrev qzE:=E 1 pcY Ex
lemma z2:Aug 1 5 13 0 15 10 0:=matrix_leaf (by decide)
abbrev r1:=a aM wF
abbrev qzF:=b z2 (b z2 (b z2 r1))
abbrev qzG:=d (B 1 qzE qzE) qzF
abbrev qzH:=D 2 qzG qzG
abbrev qzI:=f p7K Mi
lemma pcZ:Aug 1 5 18 0 25 13 0:=matrix_leaf (by decide)
abbrev qzJ:=b pcZ (b pcZ pcZ)
abbrev qzK:=c qzJ qzJ
abbrev qzL:=b fD fD
abbrev qzM:=O 0 WQ V2
lemma qzN:Aug 1 5 7 0 10 5 0:=matrix_leaf (by decide)
abbrev qzO:=b qzN (b fI fI)
abbrev pc0:=h qzO qzO
abbrev qzP:=F 2 (b (h YO p98) (h qzL qzL)) (d (F 1 qzM qzM) pc0)
lemma roM:Aug 1 10 18 0 50 13 0:=matrix_leaf (by decide)
abbrev qzQ:=h W1 p6X
abbrev pc1:=d VH gA
abbrev qzR:=d pc1 pc1
abbrev qzS:=b (j pAC (j lG MB)) (f pc1 (c qzR qzR))
lemma roN:Aug 1 10 36 0 90 27 0:=matrix_leaf (by decide)
abbrev qzT:=s yK yK
abbrev qzU:=o qn9 Vk
abbrev qzV:=F 2 (b RC RC) (F 1 qzU qzU)
abbrev qzW:=D 9 (g qzS qzS) (B 4 (x roN (j qzT (m yK qzT))) (i qzV qzV))
abbrev pc2:=A 30 (F 15 (D 8 (B 2 (x roK (c (x roL (j (i c5 M5) SC)) (a qzB qzB))) (e qzD qzD)) (A 4 qzH qzH)) (F 7 (D 5 (b (c (f paT pYN) (a qzI qzI)) qzK) qzP) (D 5 (B 2 qzK (B 2 roM (F 1 qzQ qzQ))) qzP))) (C 15 qzW qzW)
abbrev qzX:=D 120 (B 60 (c (D 9 (b (r (b qy8 qy8) (g (m FI (s FI FI)) (j rP Zj))) qyY) qy0) (b pcX (b qzA qzA))) pc2) (B 60 pc2 pc2)
abbrev qzY:=d pQ0 R5
lemma roO:Aug 1 3 25 0 12 21 0:=matrix_leaf (by decide)
abbrev qzZ:=g aP M3
abbrev qz0:=f qzY (a (a Bj (n jA fE)) (a Bj (n jA yU)))
abbrev qz1:=c (k qzY (a (l roO qzZ) pST)) qz0
lemma roP:Aug 1 5 50 0 25 45 0:=matrix_leaf (by decide)
lemma roQ:Aug 1 5 13 0 0 0 5:=matrix_leaf (by decide)
lemma roR:Aug 1 5 13 0 0 13 0:=matrix_leaf (by decide)
abbrev qz2:=b roQ roR
abbrev pc3:=a s4 qz2
lemma roS:Aug 1 5 25 0 0 0 5:=matrix_leaf (by decide)
lemma roT:Aug 1 5 25 0 0 25 0:=matrix_leaf (by decide)
lemma roU:Aug 1 6 50 0 66 39 0:=matrix_leaf (by decide)
lemma roV:Aug 1 2 50 0 46 27 0:=matrix_leaf (by decide)
abbrev qz3:=a S2 c5
abbrev qz4:=u roV (e qz3 qz3)
lemma qz5:Aug 1 3 13 0 26 0 1:=matrix_leaf (by decide)
lemma roW:Aug 1 3 25 0 42 11 0:=matrix_leaf (by decide)
lemma roX:Aug 1 6 12 0 12 0 5:=matrix_leaf (by decide)
lemma qz6:Aug 1 6 12 0 12 10 0:=matrix_leaf (by decide)
abbrev qz7:=a iH qE
lemma roY:Aug 1 5 51 0 30 45 0:=matrix_leaf (by decide)
abbrev qz8:=a eD c5
abbrev qz9:=f e9 oX
abbrev qAA:=f e9 (f e9 qz9)
lemma roZ:Aug 1 6 26 0 48 18 0:=matrix_leaf (by decide)
abbrev qAB:=c (x roY (j (e (e a8 eD) qz8) (g Cq pT1))) (a (f pcP (b xP qAA)) (b roZ (a (n bJ GZ) (c dR Yo))))
lemma ro0:Aug 1 23 51 0 230 41 0:=matrix_leaf (by decide)
lemma qAC:Aug 1 2 26 0 32 10 0:=matrix_leaf (by decide)
abbrev qAD:=a oX (d qAC qAC)
lemma ro1:Aug 1 3 25 0 0 0 3:=matrix_leaf (by decide)
lemma ro2:Aug 1 3 25 0 0 25 0:=matrix_leaf (by decide)
abbrev z3:=b ro1 ro2
abbrev qAE:=e z3 (a uU cY)
abbrev qAF:=s qAE qAE
lemma HV:Aug 1 3 101 0 171 44 0:=matrix_leaf (by decide)
lemma ro3:Aug 1 3 101 0 33 90 0:=matrix_leaf (by decide)
abbrev HW:=i (a qP z3) (i Cq (i lD (a Vn c4)))
abbrev qAG:=k HV (l ro3 HW)
lemma ro4:Aug 1 6 101 0 66 90 0:=matrix_leaf (by decide)
abbrev qAH:=j HW HW
abbrev qAI:=k (b HV HV) qAG
abbrev qAJ:=r (r (k HV qAG) (B 6 ro4 qAH)) (j qAI qAI)
abbrev pc4:=C 30 (A 18 (C 9 (j qz1 qz1) (C 5 (w (b roP (a pc3 (b roS roT))) (B 4 roU (m qz4 qz4))) (C 5 qz0 (e (k (a pu6 (b qz5 qz5)) (k roW (g DO (q i7 (a kG aB))))) (e (b roX (b qz6 qz6)) (f (a s0 c6) (d qz7 qz7))))))) (C 8 (C 5 qAB qAB) (B 8 ro0 (w (j (e (f e9 Cr) (a (n tT (f pAE p8F)) k1)) (k qAD pSA)) (m qAF qAF))))) (C 15 qAJ qAJ)
lemma ro5:Aug 1 5 25 0 50 0 3:=matrix_leaf (by decide)
lemma ro6:Aug 1 5 25 0 50 15 0:=matrix_leaf (by decide)
abbrev pc5:=s qP qP
abbrev qAK:=m (b ro5 ro6) pc5
lemma ro7:Aug 1 2 50 0 30 35 0:=matrix_leaf (by decide)
abbrev qAL:=c a7 a7
abbrev qAM:=w (c py2 (c qAL qAL)) (m pc5 pc5)
lemma ro8:Aug 1 6 11 0 0 11 0:=matrix_leaf (by decide)
lemma ro9:Aug 1 6 11 0 0 0 6:=matrix_leaf (by decide)
abbrev qAN:=b ro8 ro9
abbrev HX:=j dJ pCB
abbrev HY:=g (i qAN (s rU rU)) (g qAN HX)
lemma r2:Aug 1 2 45 0 40 25 0:=matrix_leaf (by decide)
abbrev pc6:=f r2 (a qvM vL)
abbrev qAO:=C 5 (c pc6 pc6) (E 5 r2 HY)
abbrev qAP:=A 25 (C 8 (j (i qAK qAK) (j (f ro7 (c R2 R2)) (c (e qyG qP) qyE))) (A 4 qAM qAM)) (F 10 (C 5 (C 5 HY HY) qAO) (C 5 (c HY (f r2 (f r2 (f r2 (f r2 pc6))))) qAO))
lemma qAQ:Aug 1 45 101 0 990 79 0:=matrix_leaf (by decide)
abbrev pc7:=i (a (e aP (o b5 aC)) HU) (e qP (a pVL cY))
abbrev pc8:=j pc7 pc7
abbrev pc9:=r (j (e (a (e aK eD) a7) (e a7 pV7)) pc7) pc8
abbrev qAR:=e aP uU
abbrev pdA:=a qH cY
abbrev pdB:=c qzZ pdA
abbrev qAS:=c qz9 (f e9 (f e9 (f e9 qAA)))
abbrev qAT:=h oN bU
abbrev qAU:=e vM (G 1 gN (c pA qAT))
abbrev qAV:=B 1 qAU qAU
abbrev qAW:=m qAV qAV
lemma qAX:Aug 1 5 12 0 45 3 0:=matrix_leaf (by decide)
abbrev qAY:=n x0 gN
abbrev qAZ:=A 5 (j (a (c (b qAX qAX) (a CY CY)) (c gX (c p2 p2))) (c pdB (c pdA pdA))) (h (G 3 (F 1 qAY qAY) (j (c dJ dJ) (j dJ HX))) (n (c p3 p3) (h cY pMU)))
abbrev qA0:=C 16 (C 8 (b (r (j (a Gm (z d8 dR)) (e (i aP (a (G 2 aD px7) bO)) qAR)) (g pdB pdB)) (a qAS qAS)) (A 4 qAW qAW)) (B 8 qAZ qAZ)
lemma z4:Aug 1 5 51 0 110 29 0:=matrix_leaf (by decide)
abbrev qA1:=d Mo (Z 15 0 0 (V (U rC)) (U (V (U h0))))
lemma rpA:Aug 1 6 26 0 52 0 4:=matrix_leaf (by decide)
abbrev qA2:=d tL tL
lemma rpB:Aug 1 2 51 0 16 43 0:=matrix_leaf (by decide)
abbrev pdC:=a dI bQ
lemma rpC:Aug 1 2 51 0 42 30 0:=matrix_leaf (by decide)
lemma rpD:Aug 1 3 25 0 30 15 0:=matrix_leaf (by decide)
lemma rpE:Aug 1 3 26 0 21 19 0:=matrix_leaf (by decide)
abbrev qA3:=u (d Nu (d rpB (a a7 (a pdC pdC)))) (d (u rpC (e Cp qz8)) (a (d rpD qG) (b rpE pQH)))
abbrev qA4:=d aP aP
abbrev qA5:=g (d qA4 qA4) (g (d mA mA) (O 3 mA Sk))
abbrev qA6:=b Fc Fc
abbrev qA7:=a Te (d ZH ZH)
abbrev qA8:=A 9 (q qA5 qA5) (A 6 (h (q ql5 (l vU pEV)) (W qA6 qA6)) (q qA7 qA7))
abbrev qA9:=C 30 (D 4 (f z4 (a (a (h qA1 qA1) (f z2 (d z2 qzF))) (f Ew (b rpA (a (f kU (d qA2 qA2)) (n (b kV FD) (f X9 p0J))))))) (B 2 qA3 qA3)) (D 15 qA8 qA8)
abbrev qBA:=a kC GC
abbrev pdD:=e (e jR J0) qBA
abbrev qBB:=C 5 (D 2 pdD pdD) (k pdD (i (e HC XP) (e n0 n0)))
lemma qBC:Aug 1 9 10 0 30 0 6:=matrix_leaf (by decide)
abbrev qBD:=b qBC qBC
abbrev pdE:=L 4 nV (D 2 X2 X2)
lemma qBE:Aug 1 9 23 0 69 0 6:=matrix_leaf (by decide)
abbrev qBF:=b qBE qBE
lemma qBG:Aug 1 9 46 0 138 0 6:=matrix_leaf (by decide)
abbrev qBH:=b qBG qBG
abbrev HZ:=B 12 qBB (a (a (A 12 (b qBD qBD) (C 12 XE (G 8 pdE (F 4 pdE pdE)))) (b qBF qBF)) (b qBH qBH))
abbrev qBI:=a dV s5
abbrev qBJ:=d (i (e zS XP) (e AZ AZ)) (a qBI (a s5 s5))
lemma rpF:Aug 1 3 91 0 69 68 0:=matrix_leaf (by decide)
abbrev H0:=j qBJ (k rpF qBJ)
abbrev qBK:=B 6 H0 H0
lemma rpG:Aug 1 3 45 0 15 40 0:=matrix_leaf (by decide)
lemma H1:Aug 1 3 45 0 45 0 2:=matrix_leaf (by decide)
abbrev qBL:=a pE (d paO ptD)
abbrev qBM:=i (a uO uL) (B 2 Xy (e Qh Qh))
abbrev pdF:=C 7 (a (d rpG (d H1 qBI)) (a qBL qBL)) (A 4 (d (i qxZ (i iX kB)) (a (a g4 g4) XH)) (i qBM qBM))
abbrev qBN:=T 2 g2 (L 1 D2 D2)
abbrev qBO:=i (z XW g2) qBN
abbrev H2:=a (o eK (Z 10 0 0 (U (V (U cE))) (V (U cE)))) g2
lemma rpH:Aug 1 5 91 0 175 56 0:=matrix_leaf (by decide)
abbrev pdG:=O 0 f4 PA
abbrev r3:=a yI yI
abbrev qBP:=a (e pdG pdG) r3
abbrev qBQ:=B 14 pdF (E 7 (A 4 (T 3 qt7 qBO) (g (z H2 Xz) qBO)) (B 7 rpH (i (g qBP (a (a Ea yI) r3)) (a qBP (a r3 r3)))))
abbrev qBR:=C 42 (D 12 HZ qBK) (D 21 HZ qBQ)
abbrev H3:=r H0 H0
lemma rpI:Aug 1 18 91 0 504 63 0:=matrix_leaf (by decide)
abbrev qBS:=e jR tV
abbrev qBT:=c (t qBS qBS) (a (a jO (a GO GO)) (a (n aT oD) cQ))
abbrev qBU:=c iG iG
abbrev qBV:=f AY (a (n cD P0) pQR)
abbrev qBW:=A 5 (m qBT qBT) (i (F 2 (c (f Xj (f mM iG)) qBU) (m qBU (m iG (a Rr aQ)))) (s qBV qBV))
lemma qBX:Aug 1 9 91 0 252 63 0:=matrix_leaf (by decide)
lemma qBY:Aug 1 3 45 0 45 30 0:=matrix_leaf (by decide)
lemma rpJ:Aug 1 3 45 0 60 25 0:=matrix_leaf (by decide)
abbrev qBZ:=a mL aC
abbrev pdH:=b D9 pWI
abbrev qB0:=Z 2 0 0 (U (V (U qN))) (Z 2 0 0 (V Rc) (V (U qN)))
abbrev qB1:=c qB0 qB0
abbrev qB2:=a (c (B 1 pD mS) (n gV pdH)) (h qB1 qB1)
abbrev qB3:=D 14 (B 2 (B 9 qBX qBB) (i (f (d qBY (b H1 H1)) (Y 30 0 0 (a qwZ XL) (U (d rpJ (a qBZ j4))))) (e qB2 qB2))) (B 7 pdF (B 7 qBX pdF))
lemma qB4:Aug 1 9 25 0 144 9 0:=matrix_leaf (by decide)
lemma qB5:Aug 1 3 25 0 48 9 0:=matrix_leaf (by decide)
abbrev qB6:=g nG P2
abbrev r4:=d jJ a3
lemma qB7:Aug 1 13 18 0 117 9 0:=matrix_leaf (by decide)
abbrev pdI:=a Vr (f dO rG)
lemma pdJ:Aug 1 3 18 0 33 7 0:=matrix_leaf (by decide)
abbrev pdK:=b pdJ pdJ
abbrev pdL:=d pdJ pdK
abbrev qB8:=F 6 (c pdI pdI) (r (d pdL pdL) (k pa0 (f pa0 (z Mk Mk))))
lemma rpK:Aug 1 12 18 0 120 8 0:=matrix_leaf (by decide)
lemma pdM:Aug 1 6 10 0 30 0 3:=matrix_leaf (by decide)
lemma pdN:Aug 1 6 10 0 30 5 0:=matrix_leaf (by decide)
abbrev qB9:=b pdM pdN
abbrev qCA:=a (h cA cA) qB9
abbrev qCB:=b rpK (c qCA qCA)
abbrev qCC:=d Zq Zq
abbrev qCD:=a (b dO bT) VT
abbrev qCE:=e MM h3
lemma rpL:Aug 1 2 18 0 14 11 0:=matrix_leaf (by decide)
abbrev H4:=z bY aF
lemma rpM:Aug 1 6 18 0 66 7 0:=matrix_leaf (by decide)
abbrev qCF:=d pdK pdK
abbrev qCG:=c qCF qCF
abbrev qCH:=f (l rpM (k rB (k rB quB))) (b qCG qCG)
abbrev qCI:=f e6 Ru
lemma rpN:Aug 1 3 18 0 18 12 0:=matrix_leaf (by decide)
abbrev qCJ:=b rpN qtS
abbrev qCK:=b Hb Hw
abbrev pdO:=f jJ qCK
abbrev qCL:=j qCC (k (d jJ qbX) (l Hb (g (b Q9 p0K) (g (X 4 0 0 (V kL) kL) e2))))
lemma rpO:Aug 1 9 25 0 100 0 5:=matrix_leaf (by decide)
lemma qCM:Aug 1 5 25 0 40 17 0:=matrix_leaf (by decide)
lemma rpP:Aug 1 2 25 0 15 18 0:=matrix_leaf (by decide)
abbrev pdP:=e aK fP
lemma qCN:Aug 1 5 25 0 70 11 0:=matrix_leaf (by decide)
abbrev z5:=f b1 wW
abbrev pdQ:=a z5 z5
lemma pdR:Aug 1 5 13 0 52 0 1:=matrix_leaf (by decide)
lemma rpQ:Aug 1 2 9 1 9 0 0:=matrix_leaf (by decide)
lemma qCO:Aug 1 2 9 0 10 4 0:=matrix_leaf (by decide)
abbrev H5:=a pT pT
abbrev qCP:=v (c (f (a (f rpQ (d qCO qCO)) bT) qb6) H5) (j H5 (k (a dC dC) (d paT h4)))
abbrev pdS:=B 4 qCP qCP
lemma jU:Aug 1 9 11 0 33 0 6:=matrix_leaf (by decide)
abbrev qCQ:=b jU (f cG (f cG Lv))
abbrev qCR:=W (b (l jU (v Ru GY)) qCQ) (b jU (b jU (b jU qCQ)))
lemma rpR:Aug 1 9 12 0 48 0 5:=matrix_leaf (by decide)
lemma qCS:Aug 1 6 9 0 36 3 0:=matrix_leaf (by decide)
abbrev qCT:=b qCS qCS
abbrev qCU:=d yW yW
abbrev pdT:=h qCU qCU
abbrev qCV:=b (l rpR (h GY qCT)) pdT
lemma rpS:Aug 1 12 18 0 96 10 0:=matrix_leaf (by decide)
abbrev qCW:=O 9 (L 3 qCR qCR) (q (v qCV qCV) (b (l rpS (v (c Bs Bs) (j Bs pCC))) (h pdT pdT)))
abbrev H6:=f rD qCK
abbrev qCX:=c (c mP r4) H6
abbrev qCY:=d rD rD
abbrev qCZ:=f rD pdO
lemma rpT:Aug 1 3 23 0 9 20 0:=matrix_leaf (by decide)
abbrev pdU:=k (a XH XL) (a (g (b Oo CV) (a Yl DV)) (f rpT (a DT r3)))
abbrev qC0:=a pU pU
abbrev qC1:=j qC0 (c (e (i eF kB) n0) qC0)
abbrev qC2:=B 6 pdU (l qC1 qC1)
lemma rpU:Aug 1 2 46 0 36 28 0:=matrix_leaf (by decide)
abbrev pdV:=e (b qBY H1) (E 1 rpU (a tV vL))
abbrev qC3:=m pdV (s pdV pdV)
abbrev qC4:=D 21 qBK qBQ
abbrev rpV:=B 504 (B 322 (B 63 pc4 pc4) (B 259 pc4 (C 134 (B 45 (B 40 qAP qAP) (B 45 qAQ (B 45 qAQ (C 23 (C 11 pc9 pc9) (C 12 pc9 (r pc8 pc8)))))) (A 68 (B 33 qA0 qA0) (C 34 qA9 qA9))))) (F 259 (C 95 (B 75 qBR qBR) (D 50 (B 21 (B 12 H3 H3) (B 9 H3 (B 9 rpI qBW))) (D 25 qB3 qB3))) (C 135 (A 63 (F 31 (D 15 (B 9 (b (r (b qB4 qB4) (r (b qB5 qB5) (g HX qB6))) (h (c (f qn1 (d YD YD)) (d r4 r4)) (b qB7 (n c2 (h QF QF))))) (l qB8 (v qCB (j qCC (k qCD (d qCE (f rpL (a H4 H4)))))))) (F 9 (q qCH qCH) (B 6 (b (j (a qCI qCI) (j qCJ (e (s k9 k9) rO))) (c qbY (c Ge pdO))) (l qCL qCL)))) (D 16 (B 8 (m (b (E 5 iB (E 5 iB (j (e dG eD) (g qH Cg)))) (b rpO (f e9 (c Cr Cr)))) (d (B 2 (b qCM qCM) (u rpP (s pdP pdP))) (d (b qCN qCN) (a pdQ (b pdR (b pdR pdR)))))) pdS) (B 8 pdS pdS))) (D 33 (A 15 qCW qCW) (B 18 (B 6 (g (v (c (k jJ (k jJ mP)) H6) qCX) (v (c qCY qCZ) qCX)) (j pdU pdU)) (C 9 qC2 qC2)))) (D 66 (B 27 (C 21 HZ HZ) (B 15 H3 (B 6 qBW (j qC3 qC3)))) (D 33 qC4 qC4))))
lemma pdW:Aug 1 6 22 0 48 14 0:=matrix_leaf (by decide)
abbrev H7:=z eY bV
abbrev qC5:=a mJ YN
lemma qC6:Aug 1 3 23 0 42 9 0:=matrix_leaf (by decide)
abbrev qC7:=b qC6 qC6
abbrev pdX:=h AP dK
abbrev qC8:=a (a eF aN) cM
abbrev qC9:=e d9 dG
lemma rpW:Aug 1 12 23 0 69 0 9:=matrix_leaf (by decide)
abbrev pdY:=h aL bZ
abbrev qDA:=B 9 (j (g (l pdW (l pdW (u H7 (t H7 H7)))) (d (g pbK qC5) (d qC7 qC7))) (b (j (a (a o9 o9) vL) (i (a (a pdX HD) qdS) psI)) (c qC8 qC8))) (B 6 (c (j (a jR qfB) (i (f qxO jR) (s qC9 qC9))) (a (c jR paZ) (c Gp Gp))) (g (c qxW qxU) (l rpW (c (m Bf (s Bf Bf)) (a (n lT uY) (a pdY pdY))))))
abbrev qDB:=D 18 qDA qDA
lemma rpX:Aug 1 3 45 0 27 36 0:=matrix_leaf (by decide)
abbrev qDC:=i oP qrA
lemma z6:Aug 1 3 21 0 21 14 0:=matrix_leaf (by decide)
abbrev H8:=b z6 rZ
abbrev pdZ:=b z6 H8
abbrev H9:=d iL aT
abbrev qDD:=a H9 H9
abbrev qDE:=z qN xS
abbrev qDF:=d qDE qDE
abbrev qDG:=h qDF qDF
lemma qDH:Aug 1 4 45 0 45 0 3:=matrix_leaf (by decide)
lemma qDI:Aug 1 2 45 0 45 0 1:=matrix_leaf (by decide)
lemma pd0:Aug 1 2 22 0 22 11 0:=matrix_leaf (by decide)
lemma rpY:Aug 1 7 45 0 70 35 0:=matrix_leaf (by decide)
abbrev qDJ:=a eV kO
abbrev qDK:=D 15 (b (C 9 (d rpX (a (a eJ y7) (a y7 y7))) (A 5 (i qDC qDC) (g (f rQ jL) (f AT y9)))) (a (c pdZ (c (a qDD nU) pdZ)) (a qDG qDG))) (D 10 (f (g paY (l XY (i mS XX))) (d qDH (b qDH (f qDI (f qDI (a (d pd0 pd0) d2)))))) (B 10 rpY (E 5 (g (t qDJ qDJ) (g (d kX kX) qC5)) (g (e H2 H2) (i H2 qBN)))))
abbrev qDL:=D 24 qDK qDK
abbrev qDM:=b xP (b xP pc3)
abbrev qDN:=W e3 e3
abbrev qDO:=b qJ p0N
lemma rpZ:Aug 1 6 18 0 72 6 0:=matrix_leaf (by decide)
lemma rp0:Aug 1 6 18 0 72 0 2:=matrix_leaf (by decide)
abbrev qDP:=v qCB (l qB7 (j (b rpZ rp0) (a QH gW)))
abbrev qDQ:=l qDP qDP
lemma Ia:Aug 1 5 18 0 35 11 0:=matrix_leaf (by decide)
abbrev qDR:=b Ia Ia
abbrev qDS:=d (c (e e5 e5) Zv) (b qDR qDR)
lemma pd1:Aug 1 9 18 0 99 7 0:=matrix_leaf (by decide)
abbrev qDT:=b pd1 pd1
abbrev qDU:=D 10 (B 6 (c (D 5 qDM (x xP (b (j (e hF fP) (g paO Cg)) pc3))) (d qDM (d qx6 (a (a qDN qDN) qDO)))) qDQ) (B 6 (h (m qDS qDS) (f (b Ia (b Ia (a d3 n4))) (b pd1 (b qDT qDT)))) qDQ)
lemma rp1:Aug 1 9 11 0 22 0 7:=matrix_leaf (by decide)
abbrev pd2:=b jU (b jU jU)
abbrev pd3:=f lH ZT
abbrev pd4:=h Gf pd3
abbrev pd5:=b (g (b rp1 Qn) (h (v (h nT nT) pbV) (c l5 l5))) (a pd2 pd4)
abbrev qDV:=j pd5 pd5
abbrev qDW:=k a3 mP
lemma z7:Aug 1 5 18 0 45 9 0:=matrix_leaf (by decide)
abbrev qDX:=b z7 z7
abbrev qDY:=b z7 qDX
abbrev qDZ:=c qDY qCZ
abbrev qD0:=h (h pd2 pd2) (h pd4 pd4)
lemma mZ:Aug 1 9 11 0 27 8 0:=matrix_leaf (by decide)
lemma qD1:Aug 1 7 9 0 27 0 4:=matrix_leaf (by decide)
abbrev pd6:=b qD1 Kv
abbrev qD2:=q pd5 (g (b mZ (b mZ (O 0 rG (d Gl Gl)))) (W (b (l qD1 qyO) pd6) (b pd6 pd6)))
abbrev qD3:=D 6 qD2 qD2
abbrev qD4:=c rD qmJ
lemma pd7:Aug 1 3 36 0 81 9 0:=matrix_leaf (by decide)
lemma qD5:Aug 1 3 36 0 75 11 0:=matrix_leaf (by decide)
lemma qD6:Aug 1 6 18 0 54 9 0:=matrix_leaf (by decide)
abbrev qD7:=q (c (e G7 lC) (b qD5 qD5)) (b (a (a qpZ n3) qdC) (a (a (b p0 p0) fT) (b qD6 qD6)))
abbrev qD8:=b f3 Xl
lemma qD9:Aug 1 3 18 0 39 5 0:=matrix_leaf (by decide)
abbrev qEA:=b qD9 qD9
abbrev qEB:=k (a qD8 qD8) (d (l Xh (c qCE qEA)) H5)
lemma pd8:Aug 1 7 11 0 11 0 6:=matrix_leaf (by decide)
lemma rp2:Aug 1 2 11 0 10 6 0:=matrix_leaf (by decide)
abbrev qEC:=d (B 2 (b pd8 pd8) (u rp2 (n qpK uY))) (b pd8 (b vF vF))
abbrev qED:=F 2 qEC qEC
lemma Ib:Aug 1 5 18 0 30 12 0:=matrix_leaf (by decide)
lemma g9:Aug 1 5 9 0 15 6 0:=matrix_leaf (by decide)
abbrev pd9:=b g9 (b g9 (f dO qnG))
abbrev qEE:=f g9 (d g9 pd9)
abbrev qEF:=d (b (c fP (c hL hL)) QI) (f qJ (d qJ qDO))
abbrev qEG:=B 2 (c (D 5 Ib (x Ib (x Ib (x Ib (a (G 5 cK Ci) q7))))) (a qEE qEE)) (F 1 qEF qEF)
abbrev qEH:=F 7 qEG qEG
lemma qEI:Aug 1 4 12 0 48 0 0:=matrix_leaf (by decide)
abbrev qEJ:=c (a (b qEI qEI) (a Ko cX)) pS6
lemma rp3:Aug 1 8 26 0 104 0 4:=matrix_leaf (by decide)
lemma peA:Aug 1 13 18 0 143 7 0:=matrix_leaf (by decide)
lemma qEK:Aug 1 3 51 0 15 46 0:=matrix_leaf (by decide)
abbrev qEL:=f hI bB
abbrev peB:=g yI (H 3 b9 qEL)
abbrev qEM:=g r3 peB
abbrev qEN:=a jE dW
lemma rp4:Aug 1 9 51 0 216 27 0:=matrix_leaf (by decide)
abbrev qEO:=a (a aK c5) pzD
abbrev peC:=b SV SV
abbrev qEP:=e pMI (b iZ c7)
abbrev qEQ:=g qG (g aC pIL)
abbrev qER:=f R1 pQD
abbrev qES:=B 15 (B 9 (a (c qEJ qEJ) (c (b pV3 rp3) (f mF (f mF (f mF UO))))) (g qB8 (h (j pdI (k pdL Wx)) (b peA (b peA peA))))) (r (b (r (q qEK (l qEK Ns)) (g qEM (d pzV (a To qEN)))) (b rp4 (a poJ (a FA FA)))) (q (k (d qEO qEO) (i (e peC (b xJ p2)) (e qEP qEP))) (d (k pS5 qEQ) (b qER qER))))
abbrev qET:=h (e h1 x0) (c pcF pcF)
abbrev qEU:=i (c Uy (c Uz Uz)) (e qET qET)
abbrev qEV:=b z4 (a (a cQ r1) pS7)
abbrev qEW:=H 5 bH Ci
lemma rp5:Aug 1 5 51 0 60 39 0:=matrix_leaf (by decide)
lemma rp6:Aug 1 6 51 0 108 33 0:=matrix_leaf (by decide)
lemma qEX:Aug 1 2 26 0 34 9 0:=matrix_leaf (by decide)
abbrev qEY:=i (e gH Ex) (s ED ED)
abbrev qEZ:=X 24 0 0 pX5 (V iW)
lemma peD:Aug 1 6 26 0 96 10 0:=matrix_leaf (by decide)
abbrev qE0:=a (f iB (d iB iB)) (b peD peD)
abbrev qE1:=b qE0 qE0
lemma rp7:Aug 1 4 51 0 132 18 0:=matrix_leaf (by decide)
lemma rp8:Aug 1 4 24 0 60 9 0:=matrix_leaf (by decide)
lemma rp9:Aug 1 4 27 0 72 9 0:=matrix_leaf (by decide)
abbrev qE2:=o nV Q1
abbrev qE3:=f rp7 (a (f rp8 (a wK wK)) (f rp9 (a (a lX pCZ) (a qE2 qE2))))
abbrev peE:=a pbW qsT
lemma rqA:Aug 1 2 24 0 18 15 0:=matrix_leaf (by decide)
lemma rqB:Aug 1 4 51 0 12 48 0:=matrix_leaf (by decide)
abbrev qE4:=C 9 (D 12 qE3 (D 9 pAQ (A 4 (i qwH peE) (i peE peE)))) (D 9 qE3 (D 9 (f qAD (a (f rqA Gm) qX)) (D 9 rqB (A 4 (g (e wT wT) (g iV WA)) (g (a XW iP) (g iV (o qaO F8)))))))
abbrev qE5:=D 42 (D 6 (x (B 2 qEU qEU) (C 5 (d z4 (b z4 qEV)) (d (x z4 (a (A 5 cQ (a qEW d3)) (a uF uF))) qEV))) (l (j (b rp5 (a (a cQ qz2) (a r1 r1))) (l rp6 (k (a iB (d qEX qEX)) qEY))) (f (g (a (a qEZ qEZ) (a pWQ (O 0 qT jC))) (l peD (g (a iW iW) (g iW OW)))) (d qE1 qE1)))) (B 21 qE4 qE4)
lemma Ic:Aug 1 9 25 0 36 21 0:=matrix_leaf (by decide)
lemma rqC:Aug 1 9 13 0 0 0 9:=matrix_leaf (by decide)
lemma rqD:Aug 1 9 13 0 0 13 0:=matrix_leaf (by decide)
abbrev peF:=c mG mG
abbrev qE6:=f eJ (d yM eJ)
abbrev qE7:=b qE6 qE6
abbrev peG:=b g9 g9
abbrev qE8:=b peG peG
abbrev qE9:=g (l (b Ic (b Ic (a (h qC qC) (b rqC rqD)))) (l Ic (l Ic (g (h peF peF) (v peF qiV))))) (g (W qE7 qE7) (d (v pGR (d qk5 qa3)) (h (d g9 (b eX eX)) (d qE8 qE8))))
abbrev qFA:=D 6 qE9 qE9
lemma rqE:Aug 1 9 51 0 207 28 0:=matrix_leaf (by decide)
abbrev peH:=b paI qr2
lemma rqF:Aug 1 4 51 0 92 28 0:=matrix_leaf (by decide)
abbrev qFB:=i (a o9 dE) (i T1 pzB)
lemma rqG:Aug 1 5 51 0 115 28 0:=matrix_leaf (by decide)
abbrev peI:=a d3 i6
abbrev qFC:=A 5 peI (A 5 uF (a Ci l6))
abbrev qFD:=D 9 (B 9 rqE (C 9 (a (a pMA peH) (a peH peH)) (A 6 qEM (g peB peB)))) (B 9 (a (a (h Gi Gi) l0) (a l0 l0)) (C 5 (B 4 rqF (D 2 qFB qFB)) (x rqG qFC)))
abbrev qFE:=D 18 qFD qFD
abbrev qFF:=A 72 (C 12 qFA qFA) (C 36 qFE qFE)
lemma qFG:Aug 1 3 101 0 240 21 0:=matrix_leaf (by decide)
abbrev Ie:=a pdP a7
abbrev peJ:=a eD qI
abbrev peK:=g (u Ie (t Ie Ie)) (k (a (a aK T1) mB) (i (e gH (e dS iZ)) (t peJ peJ)))
abbrev qFH:=r (b qFG qFG) peK
abbrev qFI:=r qFH qFH
lemma rqH:Aug 1 4 101 0 84 80 0:=matrix_leaf (by decide)
lemma rqI:Aug 1 2 101 0 86 58 0:=matrix_leaf (by decide)
abbrev qFJ:=e SI SI
lemma qFK:Aug 1 7 101 0 560 21 0:=matrix_leaf (by decide)
abbrev qFL:=f (e Ie (e a7 peJ)) (b qFK qFK)
lemma rqJ:Aug 1 2 101 0 94 54 0:=matrix_leaf (by decide)
abbrev qFM:=u rqJ (e (a (e a8 xK) Oa) (e Oa pzT))
abbrev qFN:=m qFM qFM
abbrev qFO:=w qFN qFN
abbrev qFP:=C 8 qFO qFO
abbrev peL:=a uR a7
lemma peM:Aug 1 3 101 0 198 35 0:=matrix_leaf (by decide)
lemma peN:Aug 1 3 25 0 50 0 1:=matrix_leaf (by decide)
abbrev peO:=d peN (b peN peN)
lemma rqK:Aug 1 3 26 0 6 24 0:=matrix_leaf (by decide)
abbrev qFQ:=l (g (m peL (s peL peL)) (j pQC qEY)) (k (b peM peM) (k peM (g (a peO peO) (g peO (l rqK SC)))))
lemma rqL:Aug 1 3 101 0 183 41 0:=matrix_leaf (by decide)
lemma If:Aug 1 3 101 0 183 40 0:=matrix_leaf (by decide)
lemma rqM:Aug 1 3 101 0 21 94 0:=matrix_leaf (by decide)
abbrev z8:=a aE a1
abbrev qFR:=k (b If If) (k If (l rqM (i (a qAR z3) (i (a z8 bE) qFJ))))
lemma rqN:Aug 1 3 101 0 63 80 0:=matrix_leaf (by decide)
lemma rqO:Aug 1 3 101 0 141 54 0:=matrix_leaf (by decide)
lemma rqP:Aug 1 5 101 0 235 54 0:=matrix_leaf (by decide)
abbrev qFS:=C 5 (q rqN (q rqO (g (a j4 nR) qEQ))) (x rqP (A 5 (a peI peI) qFC))
abbrev qFT:=B 8 qFS qFS
abbrev qFU:=D 16 qFT qFT
abbrev qFV:=B 64 (B 33 (B 16 qFP qFP) (C 15 (C 9 qFQ qFQ) (B 6 (j qAH (c HW (b rqL If))) (j qFR qFR)))) (C 32 qFU qFU)
abbrev rqQ:=C 493 (A 225 (L 87 (B 96 (C 36 qDB qDB) (C 48 qDL qDL)) (L 45 (L 21 qDU qDU) (D 24 (B 9 (F 6 qDV qDV) (b (c (j (g qDW qDW) (c (a mP r4) (a r4 r4))) (a qDZ qDZ)) (h qD0 qD0))) (F 12 qD3 qD3)))) (D 114 (B 48 (F 28 (C 14 (B 12 (B 9 (a qD4 qD4) (c (E 6 (e G7 jI) (g (a qjY q6) (e (G 2 EM (F 1 VP VP)) (B 1 k7 rO)))) (d (a qCD VU) (d pd7 (b pd7 pd7))))) (D 6 qD7 qD7)) (D 8 (g qEB qEB) (A 4 qED qED))) (F 14 qEH qEH)) (C 24 qES qES)) (D 57 qE5 qE5))) (D 258 (B 139 qFF (B 96 (C 19 (B 12 qFI qFI) (w (E 12 (l rqH (k rqI (i (a (e aP (a XA bO)) z3) (i Cq qFJ)))) (B 6 peK peK)) (B 2 qFL qFL))) qFF)) (D 129 qFV qFV))
lemma rwO:Aug 71 101 169 3575 0 0 0:=F 1925 (L 822 (L 414 qyS qyS) (B 390 (F 216 qy7 qy7) (F 195 qzX qzX))) (B 973 rpV rqQ)
abbrev peP:=n zT h1
abbrev qFW:=d (a peP (b Gk Gk)) qDY
abbrev peQ:=s qFW qFW
abbrev peR:=F 2 peQ peQ
lemma r5:Aug 1 2 19 0 19 0 1:=matrix_leaf (by decide)
abbrev peS:=d lN lN
abbrev m0:=a cW peS
abbrev peT:=c m0 (c m0 m0)
abbrev qFX:=f r5 (f r5 (f r5 peT))
abbrev r6:=d VI VI
abbrev peU:=f q4 r6
lemma qFY:Aug 1 2 5 0 4 1 1:=matrix_leaf (by decide)
abbrev qFZ:=a mX mX
lemma Ig:Aug 1 5 10 0 25 5 0:=matrix_leaf (by decide)
abbrev qF0:=b Ig (b Ig Ig)
abbrev peV:=a o6 o6
abbrev qF1:=e gI gI
abbrev peW:=m peV (f qF1 mC)
abbrev qF2:=F 5 peQ (C 5 (d z7 (b i6 i6)) (d qdD (b z7 i6)))
abbrev peX:=c z0 z0
abbrev peY:=a (o bR (b SP SP)) uK
abbrev qF3:=s hW hW
abbrev qF4:=i peY qF3
abbrev peZ:=j aR qF4
abbrev qF5:=j z0 peZ
abbrev r7:=T 1 aW hW
abbrev qF6:=s r7 r7
lemma r8:Aug 1 2 21 0 14 14 0:=matrix_leaf (by decide)
abbrev qF7:=f r8 H8
abbrev pe0:=f r8 qF7
abbrev qF8:=c r7 H8
abbrev Ih:=s qF8 qF8
abbrev qF9:=F 4 (j peX qF5) (m (c qF6 pe0) Ih)
lemma rqR:Aug 1 21 37 0 189 28 0:=matrix_leaf (by decide)
lemma rqS:Aug 1 10 73 0 225 51 0:=matrix_leaf (by decide)
lemma qGA:Aug 1 10 36 0 110 25 0:=matrix_leaf (by decide)
abbrev qGB:=a qv5 a5
abbrev pe1:=T 1 bL qGB
abbrev pe2:=a w6 a0
lemma qGC:Aug 1 10 19 0 70 12 0:=matrix_leaf (by decide)
abbrev qGD:=h jE pDD
abbrev qGE:=j (a pd9 pd9) (b (c Ca qCJ) (a qGD qGD))
lemma rqT:Aug 1 5 37 0 15 34 0:=matrix_leaf (by decide)
abbrev qGF:=a fN lL
abbrev Ii:=O 0 p8 (X 20 0 0 (V xL) xM)
abbrev Ij:=f VZ aA
abbrev qGG:=f VZ Ij
lemma qGH:Aug 1 5 19 0 50 9 0:=matrix_leaf (by decide)
abbrev qGI:=b qGH qGH
abbrev qGJ:=C 13 (B 10 rqS (A 5 (x qGA (x qGA (j (t yX yX) (k (a b3 gD) (e (e Hc Hc) p66))))) (b (c (k (e B6 pe1) (g h4 (g a9 pe2))) (a i6 (a pLY lL))) (a qy5 (b qGC qGC))))) (A 7 (g qGE qGE) (m (x rqT (A 5 (b qGF qGF) (A 5 (b gK gK) (a pw6 V2)))) (e (d (c eQ qEA) (a Ii Ii)) (d (a (h wY cL) qGG) (b qGI qGI)))))
lemma rqU:Aug 1 5 36 0 90 18 0:=matrix_leaf (by decide)
lemma qGK:Aug 1 5 18 0 54 0 2:=matrix_leaf (by decide)
lemma rqV:Aug 1 3 37 0 27 28 0:=matrix_leaf (by decide)
lemma rqW:Aug 1 4 37 0 64 21 0:=matrix_leaf (by decide)
abbrev hA:=z wS a5
abbrev Ik:=T 1 bL hA
abbrev qGL:=e yJ Ik
abbrev pe3:=i (B 2 rqU (i (b qGK qGK) (e peP peP))) (u rqV (B 2 rqW (t qGL qGL)))
lemma qGM:Aug 1 6 37 0 96 21 0:=matrix_leaf (by decide)
abbrev jV:=b k0 aM
abbrev pe4:=h l9 jV
abbrev qGN:=a pe4 pe4
lemma qGO:Aug 1 6 10 0 18 7 0:=matrix_leaf (by decide)
abbrev pe5:=a w6 b6
abbrev pe6:=b eG eG
abbrev qGP:=D 4 pe3 pe3
abbrev qGQ:=C 16 (k pe3 (l (a (c mY (c mY mY)) (b qGM qGM)) (g (a qGN qGN) (g H5 (g pe4 (l qGO (c pe5 pe6))))))) (C 8 qGP qGP)
abbrev qGR:=C 23 qGQ qGQ
abbrev pe7:=G 1 Gh tT
abbrev qGS:=b g9 peG
abbrev qGT:=h qGS qGS
lemma Il:Aug 1 5 11 0 25 6 0:=matrix_leaf (by decide)
abbrev m1:=a peS eS
abbrev Im:=c m1 m1
abbrev r9:=f iN Im
abbrev qGU:=h Gf Gf
abbrev qGV:=b (c (k iN (a pe5 aN)) r9) (a qGU (h fE pd3))
abbrev pe8:=a pbT pbT
abbrev Io:=e (z pe8 aR) (z r7 aR)
abbrev qGW:=u Io (t Io Io)
abbrev hB:=a aA aQ
abbrev Ip:=e aA rU
abbrev pe9:=i (e hB Ip) (e mW mW)
lemma rqX:Aug 1 3 83 0 66 61 0:=matrix_leaf (by decide)
abbrev qGX:=k rqX (d pe9 (a (a (a gC aP) eR) qw3))
abbrev qGY:=q qGX qGX
abbrev qGZ:=D 15 (A 6 (g (b (i (h Wt Wt) (F 1 pe7 pe7)) (a qGT qGT)) (d (d rT (b zZ HL)) (a (h Qi Qi) (d Il (b mN mN))))) (g qGV qGV)) (D 6 (B 6 qGW (j pe9 pe9)) qGY)
abbrev qG0:=D 26 qGZ qGZ
lemma pfA:Aug 1 5 7 0 28 0 1:=matrix_leaf (by decide)
abbrev qG1:=b pfA pfA
lemma sA:Aug 1 5 21 0 21 0 4:=matrix_leaf (by decide)
abbrev z9:=a kG b6
abbrev pfB:=a c0 c0
abbrev pfC:=f z9 pfB
abbrev pfD:=g a0 dL
abbrev qG2:=f pfD uC
abbrev qG3:=b sA sA
abbrev pfE:=f (B 6 sA (g pfC qG2)) (d sA (b qG3 qG3))
abbrev qG4:=c (b Ny Ny) aA
abbrev qG5:=a qG4 qG4
abbrev Iq:=e kM kM
abbrev sB:=a Ay b6
abbrev qG6:=e Iq sB
abbrev Ir:=f qG6 (a mX mC)
abbrev pfF:=z c0 fF
abbrev sC:=a pfF rI
abbrev qG7:=E 6 (d sC sC) (A 6 pW4 (Z 18 0 6 (V (U qv0)) (U (L 3 EQ EQ))))
lemma rqY:Aug 1 2 83 0 44 61 0:=matrix_leaf (by decide)
abbrev pfG:=E 1 rqY Io
abbrev Aa:=d eG aA
abbrev qG8:=c mX (d Aa Aa)
lemma rqZ:Aug 1 9 21 0 84 0 5:=matrix_leaf (by decide)
lemma qG9:Aug 1 2 12 0 20 2 0:=matrix_leaf (by decide)
abbrev pfH:=a eA (d qG9 qG9)
lemma qHA:Aug 1 3 42 0 21 35 0:=matrix_leaf (by decide)
lemma qHB:Aug 1 3 42 0 63 21 0:=matrix_leaf (by decide)
abbrev Is:=a gS dV
abbrev qHC:=d qHB Is
abbrev pfI:=e aQ eV
abbrev sD:=e (i aQ pb2) pfI
lemma qHD:Aug 1 6 83 0 132 61 0:=matrix_leaf (by decide)
abbrev pfJ:=v eX (G 3 Lx NX)
lemma fK:Aug 1 9 11 0 45 6 0:=matrix_leaf (by decide)
abbrev pfK:=b fK fK
abbrev qHE:=b pfJ (b fK pfK)
abbrev qHF:=d qHE (b fK (b pfK pfK))
lemma qHG:Aug 1 5 10 0 20 0 3:=matrix_leaf (by decide)
abbrev pfL:=b qHG qHG
abbrev It:=h r0 r0
lemma qHH:Aug 1 10 19 0 90 10 0:=matrix_leaf (by decide)
lemma qHI:Aug 1 3 10 0 10 0 2:=matrix_leaf (by decide)
abbrev qHJ:=q p59 Wg
abbrev Iu:=h b2 b2
abbrev qHK:=F 2 Iu (f qF1 qDD)
lemma pfM:Aug 1 5 19 0 45 10 0:=matrix_leaf (by decide)
abbrev pfN:=b pfM (b pfM pfM)
abbrev pfO:=c pfN pfN
lemma qHL:Aug 1 9 19 0 90 9 0:=matrix_leaf (by decide)
abbrev qHM:=h dI CY
lemma jW:Aug 1 2 21 0 12 15 0:=matrix_leaf (by decide)
abbrev Iv:=f jW g7
abbrev Iw:=d Iv Iv
abbrev Ix:=h Ht Ht
abbrev qHN:=g Ix (G 3 Ht Yk)
abbrev qHO:=j Iw qHN
lemma rq0:Aug 1 10 21 0 90 12 0:=matrix_leaf (by decide)
abbrev qHP:=k jW rT
abbrev sE:=f jW (f jW Iv)
abbrev qHQ:=c qHP sE
lemma rq1:Aug 1 6 19 0 18 16 0:=matrix_leaf (by decide)
abbrev qHR:=v pfO (j pfN (l rq1 (g p6Y (h B1 uT))))
abbrev qHS:=B 6 (B 6 (h (b qHL qHL) (h (h qHM qHM) (h N1 (f cG (c kE kE))))) (j qHO (l rq0 qHQ))) (l qHR qHR)
lemma rq2:Aug 1 2 6 0 3 5 0:=matrix_leaf (by decide)
lemma Iy:Aug 1 2 21 0 18 12 0:=matrix_leaf (by decide)
abbrev pfP:=a bL dJ
abbrev m2:=f Iy pfP
lemma rq3:Aug 1 2 10 1 8 1 0:=matrix_leaf (by decide)
lemma rq4:Aug 1 2 10 0 9 1 1:=matrix_leaf (by decide)
lemma pfQ:Aug 1 11 21 0 63 0 8:=matrix_leaf (by decide)
abbrev qHT:=c g7 g7
abbrev hC:=f iN m1
abbrev sF:=f iN hC
abbrev pfR:=b (j qHT (k jW HH)) (b pfQ (c hC (c sF sF)))
abbrev qHU:=f b1 (d T7 T7)
abbrev qHV:=h qHU qHU
abbrev qHW:=h z5 z5
abbrev qHX:=G 3 z5 DU
abbrev qHY:=g qHW qHX
abbrev qHZ:=j (a qFZ rY) (g (a qHV qHV) qHY)
abbrev pfS:=f lN aW
lemma Iz:Aug 1 5 9 0 20 5 0:=matrix_leaf (by decide)
lemma rq5:Aug 1 9 21 0 42 0 7:=matrix_leaf (by decide)
abbrev qH0:=f r8 peX
abbrev qH1:=a (g (f pfS (c mX pb1)) (v (b Iz (b Iz Iz)) (v (h o1 o1) qEL))) (b rq5 qH0)
abbrev qH2:=A 6 (j qHZ qHZ) (j qH1 qH1)
abbrev qH3:=C 12 qH2 qH2
abbrev qH4:=h (n p5M Tl) (h vG (h H9 H9))
abbrev qH5:=F 2 qH4 qH4
abbrev Ab:=a (q Ov kG) bA
lemma rq6:Aug 1 9 10 0 45 5 0:=matrix_leaf (by decide)
lemma rq7:Aug 1 10 21 0 63 0 7:=matrix_leaf (by decide)
abbrev sG:=g b6 hI
abbrev IA:=g aA sG
abbrev qH6:=k g7 IA
abbrev qH7:=a aM uT
abbrev IB:=a eX qH7
abbrev qH8:=l rq7 (c qH6 IB)
abbrev pfT:=v (h (c qCY H6) (c pdO H6)) (j (a (b rq6 zH) qfT) qH8)
abbrev qH9:=A 6 (v (F 8 (F 4 qH5 qH5) (C 5 (a (h (G 3 pKD lZ) F4) (h F4 F4)) (i (h (k aA Ab) (f eG hX)) peW))) pfT) (v pfT pfT)
abbrev qIA:=C 50 (B 24 qH3 qH3) (B 25 qH9 qH9)
lemma rq8:Aug 1 9 11 0 11 0 8:=matrix_leaf (by decide)
abbrev qIB:=T 2 (a x3 lR) qdK
lemma Ac:Aug 1 6 21 0 21 0 5:=matrix_leaf (by decide)
abbrev qIC:=o bR wQ
abbrev pfU:=a qIC uK
abbrev pfV:=i pfU qF3
abbrev IC:=j rV pfV
abbrev qID:=r (a (f (a Da KU) (h zU zU)) (b rq8 (f cG pB8))) (j qIB (l Ac IC))
lemma rq9:Aug 1 3 21 0 18 15 0:=matrix_leaf (by decide)
abbrev qIE:=a (l Fw p5G) qS
abbrev qIF:=g fJ pfD
abbrev qIG:=g fJ sG
abbrev ID:=z pfB rI
abbrev qIH:=f qIG ID
lemma qII:Aug 1 9 11 0 0 0 9:=matrix_leaf (by decide)
lemma rrA:Aug 1 9 11 0 0 11 0:=matrix_leaf (by decide)
abbrev qIJ:=b qII rrA
lemma rrB:Aug 1 3 84 0 63 63 0:=matrix_leaf (by decide)
lemma rrC:Aug 1 2 84 0 70 49 0:=matrix_leaf (by decide)
lemma rrD:Aug 1 6 84 0 294 35 0:=matrix_leaf (by decide)
lemma rrE:Aug 1 2 84 0 28 70 0:=matrix_leaf (by decide)
abbrev qIK:=f pfH eR
abbrev qIL:=a qIK qIK
abbrev qIM:=f (b rrB (f rrC (a pb6 pb6))) (b rrD (f rrE (a qIL qIL)))
lemma rrF:Aug 1 2 22 0 18 13 0:=matrix_leaf (by decide)
abbrev qIN:=i (a (f VY pfS) eI) (u rrF pbS)
abbrev qIO:=i fJ rQ
abbrev qIP:=e qIO mW
abbrev qIQ:=j (l rW qIN) (f qIP (a ID sC))
abbrev qIR:=a ID ID
lemma rrG:Aug 1 6 42 0 42 0 5:=matrix_leaf (by decide)
abbrev qIS:=a m2 m2
lemma rrH:Aug 1 4 84 0 84 63 0:=matrix_leaf (by decide)
lemma qIT:Aug 1 4 84 0 84 0 3:=matrix_leaf (by decide)
abbrev qIU:=a (e XR XR) DT
abbrev Ad:=a aA iX
abbrev IE:=d Ad Ad
abbrev pfW:=j IE (g (n OE N6) (a (v Rd qrJ) N6))
abbrev pfX:=C 42 (c (A 9 (A 6 qID qID) (g (r (c sC (f rq9 (a VG qfG))) (j (g qw0 qIE) (f qIF sC))) (c (j (d m2 m2) qIH) (a qGU (b qII qIJ))))) (c qIM qIM)) (C 21 (A 9 (r qIQ qIQ) (j (r qIR (B 6 rrG (g IC IC))) (j (d qIS qIS) (f (e HN mW) qIR)))) (C 12 (C 9 (b rrH (b qIT qIT)) (A 4 (i qIH (f HN rY)) (i qIU qIU))) (A 6 (g pfW pfW) (g pfW qH8))))
abbrev qIV:=B 63 pfX pfX
abbrev qIW:=t d0 d0
abbrev qIX:=e zX (a qIC wR)
abbrev pfY:=m (d pcB pcB) (u qxC (e qIX qIX))
lemma qIY:Aug 1 36 42 0 504 0 24:=matrix_leaf (by decide)
abbrev qIZ:=h uT lT
lemma qI0:Aug 1 18 21 0 126 0 12:=matrix_leaf (by decide)
lemma rrI:Aug 1 4 9 0 20 4 0:=matrix_leaf (by decide)
lemma rrJ:Aug 1 4 9 0 12 6 0:=matrix_leaf (by decide)
lemma pfZ:Aug 1 9 11 0 44 0 5:=matrix_leaf (by decide)
abbrev pf0:=b pfZ pfZ
lemma qI1:Aug 1 4 21 0 12 18 0:=matrix_leaf (by decide)
lemma qI2:Aug 1 9 37 0 153 20 0:=matrix_leaf (by decide)
abbrev qI3:=b qI2 qI2
abbrev qI4:=c qDX (a xB xB)
abbrev qI5:=o aU pMG
lemma qI6:Aug 1 6 19 0 48 11 0:=matrix_leaf (by decide)
abbrev qI7:=b qI6 qI6
abbrev qI8:=F 9 (b (w (m (c (e qIW (e Wi pbO)) (a IB IB)) pfY) (m pfY pfY)) (b qIY qIY)) (v (v (b (c (j Iv HH) (f jW (f jW (f jW (a qIZ pG6))))) (b qI0 qI0)) (j (a (o rrI (f rrJ pGP)) (b pf0 pf0)) (c (q qI1 qxD) (f qI1 HK)))) (j (b qI3 qI3) (g (b qI4 qI4) (c (g (d qI5 qI5) (h (q fC (l fC Yj)) P9)) (b qI7 qI7)))))
lemma qI9:Aug 1 2 73 0 30 58 0:=matrix_leaf (by decide)
abbrev qJA:=e yX (e b3 Ik)
abbrev qJB:=u qI9 (D 2 qI9 qJA)
lemma qJC:Aug 1 3 73 0 45 58 0:=matrix_leaf (by decide)
abbrev IF:=e bM pb7
abbrev IG:=i p4W (e lC IF)
abbrev qJD:=q qJC (l qJC IG)
abbrev qJE:=q qJD qJD
lemma qJF:Aug 1 21 73 0 315 58 0:=matrix_leaf (by decide)
abbrev pf1:=j qJA IG
abbrev qJG:=C 21 (C 12 (s (D 2 qJB qJB) (e (d (b G6 G6) (b G6 (Y 27 0 0 (z lG lG) (U mY)))) (e (f FX (d rE rE)) (e Ii (d (o AP quL) (d pe6 pe6)))))) (r qJE qJE)) (B 21 qJF (B 21 qJF (C 11 (C 5 pf1 pf1) (r pf1 (j IG IG)))))
abbrev qJH:=A 427 (B 196 (C 110 (C 52 qG0 qG0) (C 47 (D 15 (D 27 (A 12 (A 6 (a (h (q gZ (o w6 (b pfA qG1))) xC) (h xC xC)) pfE) (A 6 pfE pfE)) (A 15 (A 6 (D 6 (b qG5 qG5) (q Ir Ir)) qG7) (A 6 (A 6 (O 0 (O 3 oL (d e2 f2)) (d Tw Tw)) (O 0 (L 6 k6 pW6) (b qF qF))) qG7))) (D 9 (l (m pfG (s pfG pfG)) (g (a (a qG8 qG8) (b rqZ (f aR (f pfH rX)))) (j (d qHA qHC) (f sD (z rY rY))))) (D 6 (l qHD (l qHD qGW)) qGY))) (A 24 (A 12 (L 5 (O 3 qHF (L 3 (f (b pfL pfL) (h BV BV)) (W (b (v cA (k aL o5)) It) LL))) (d (x qHH (x qHH (G 2 (c (q qHI qHJ) Iu) qHK))) (b pfO pfO))) qHS) (A 12 (D 6 (l (b (m (e C0 (G 1 cL (E 1 rq2 AI))) (m m2 (u Iy (e (d rq3 rq4) qv6)))) (b pfQ pfQ)) pfR) (l pfR pfR)) qHS)))) (B 98 qIA qIA)) (B 238 (B 126 pfX qIV) (B 112 qIV (F 76 (B 18 qI8 qI8) (B 38 qJG qJG))))
abbrev qJI:=B 837 qJH qJH
lemma rwP:Aug 73 97 167 3530 0 0 0:=E 3348 (A 92 (F 46 (C 28 (A 8 (F 4 peR peR) (F 4 peR (B 4 (h qFX (c m0 qFX)) (m (m (d peU peU) (f (i z8 (i aV (u qFY tD))) qFZ)) (i (h qF0 qF0) peW))))) (A 14 (F 7 qF2 qF2) (B 7 qF9 (B 7 rqR qF9)))) (C 23 qGJ qGJ)) (F 46 qGR qGR)) (D 1674 qJI qJI)
lemma qJJ:Aug 1 2 12 0 16 4 0:=matrix_leaf (by decide)
lemma qJK:Aug 1 2 47 0 54 20 0:=matrix_leaf (by decide)
abbrev qJL:=a (a (a eS (d qJJ qJJ)) ptR) (d qJK qJK)
abbrev IH:=i (a Bz cM) (i tB Gu)
abbrev qJM:=k qJL IH
abbrev qJN:=j qJM qJM
abbrev qJO:=a bV Xq
abbrev qJP:=e (a ptH qJO) (e qJO sT)
abbrev qJQ:=j qJP IH
lemma rrK:Aug 1 2 93 0 77 55 0:=matrix_leaf (by decide)
abbrev qJR:=C 18 (r qJN qJN) (C 11 (m qJQ (u rrK (u qJL qJP))) (r qJQ (j IH IH)))
lemma pf2:Aug 1 3 93 0 171 36 0:=matrix_leaf (by decide)
abbrev qJS:=a qxY XT
lemma rrL:Aug 1 3 24 0 9 21 0:=matrix_leaf (by decide)
abbrev qJT:=g (a qJS qJS) (g DQ (l rrL A8))
abbrev pf3:=k pf2 (k pf2 qJT)
abbrev qJU:=j pf3 pf3
abbrev qJV:=a NA f6
lemma rrM:Aug 1 2 47 0 24 35 0:=matrix_leaf (by decide)
lemma rrN:Aug 1 2 47 1 47 0 0:=matrix_leaf (by decide)
lemma rrO:Aug 1 2 47 0 48 23 0:=matrix_leaf (by decide)
abbrev qJW:=e (a qJV qJV) (t rrM (d rrN rrO))
lemma pf4:Aug 1 8 93 0 288 57 0:=matrix_leaf (by decide)
abbrev qJX:=C 8 (r qJU qJU) (j (j (t qJW qJW) (k pf2 pf3)) (c qJT (b pf4 (b pf4 pf4))))
lemma rrP:Aug 1 4 93 0 76 74 0:=matrix_leaf (by decide)
abbrev qJY:=e qBA (e GC KC)
abbrev qJZ:=d dV dV
abbrev qJ0:=n lZ DV
abbrev qJ1:=C 9 (B 4 rrP (m qJY qJY)) (A 6 (k (a s9 s9) (g qJZ (a pII vS))) (g (a qJ0 Wq) (a (G 3 pB2 qc5) Wq)))
lemma rrQ:Aug 1 21 93 0 672 61 0:=matrix_leaf (by decide)
lemma qJ2:Aug 1 3 93 0 174 35 0:=matrix_leaf (by decide)
abbrev pf5:=a J0 vL
abbrev qJ3:=g (m pf5 (s pf5 pf5)) (c (i qfO A3) qe4)
lemma qJ4:Aug 1 6 93 0 348 35 0:=matrix_leaf (by decide)
abbrev qJ5:=C 12 (C 13 qJ1 qJ1) (B 12 rrQ (r (r (b qJ2 qJ2) qJ3) (r (b qJ4 qJ4) qJ3)))
abbrev qJ6:=B 38 qJ5 qJ5
lemma qJ7:Aug 1 2 93 0 86 50 0:=matrix_leaf (by decide)
lemma qJ8:Aug 1 3 93 0 156 41 0:=matrix_leaf (by decide)
lemma rrR:Aug 1 3 47 0 18 41 0:=matrix_leaf (by decide)
abbrev qJ9:=l (k qJ7 (k qJ7 (i (a (e aN (a XA aY)) cM) (i cM Gu)))) (k qJ8 (k qJ8 (g (a C9 C9) (l rrR ps8))))
abbrev qKA:=r qJ9 qJ9
lemma qKB:Aug 1 5 12 0 36 0 2:=matrix_leaf (by decide)
lemma II:Aug 1 5 23 0 60 11 0:=matrix_leaf (by decide)
abbrev qKC:=d (a (a (E 1 CO zT) pRX) (b qKB qKB)) (b II (b II II))
abbrev pf6:=b n6 (b LK LK)
abbrev qKD:=o pK5 (O 0 b7 pf6)
abbrev pf7:=C 5 (s qKC qKC) (C 5 (a qKD pw5) (E 5 II (A 5 qKD (D 5 cQ (A 5 jV (q qpJ Ln))))))
abbrev qKE:=f pfS mX
abbrev qKF:=a Vj w0
abbrev qKG:=e qKE (f qKF jL)
abbrev qKH:=t qKG qKG
abbrev qKI:=c pbX pbX
lemma rrS:Aug 1 6 11 0 24 7 0:=matrix_leaf (by decide)
abbrev qKJ:=G 3 cZ t6
abbrev pf8:=A 14 (A 7 pf7 pf7) (A 7 pf7 (v (m qKH qKH) (l (c qKI qKI) (v (c pdQ pdQ) (h (l rrS qKJ) (c rI rI))))))
lemma qKK:Aug 1 3 46 0 69 23 0:=matrix_leaf (by decide)
lemma rrT:Aug 1 2 5 0 3 4 0:=matrix_leaf (by decide)
abbrev qKL:=a (o bS ZQ) Bj
lemma rrU:Aug 1 3 11 0 18 5 0:=matrix_leaf (by decide)
abbrev IJ:=a Ed Ed
abbrev qKM:=e (a qKL qKL) (E 1 AC (a (a (t rrU Ls) IJ) (a IJ IJ)))
lemma rrV:Aug 1 10 93 0 180 75 0:=matrix_leaf (by decide)
abbrev pf9:=e (a kC y8) (e y8 KC)
abbrev IK:=i (a Bz s5) (e Bz qfD)
abbrev pgA:=j pf9 IK
abbrev qKN:=C 5 pgA pgA
lemma qKO:Aug 1 21 93 0 378 75 0:=matrix_leaf (by decide)
abbrev Ae:=C 11 qKN (r pgA (j IK IK))
abbrev qKP:=B 21 qKO Ae
abbrev qKQ:=C 21 (C 10 (u (a (b qKK qKK) (a (a (a (d rrT tN) (b JY JY)) (b OS OS)) K4)) (s qKM qKM)) (B 10 rrV qKN)) qKP
lemma rrW:Aug 1 42 93 0 756 75 0:=matrix_leaf (by decide)
abbrev qKR:=B 42 rrW (C 21 Ae Ae)
abbrev sH:=i (a n0 qeI) (e JZ rH)
abbrev qKS:=q sH sH
lemma pgB:Aug 1 3 93 0 186 31 0:=matrix_leaf (by decide)
abbrev Af:=d pgB (b pgB pgB)
abbrev pgC:=d Af Af
abbrev pgD:=f sH pgC
abbrev pgE:=w IK (m pf9 pf9)
lemma pgF:Aug 1 7 93 0 126 75 0:=matrix_leaf (by decide)
abbrev pgG:=D 7 (B 7 pgE pgE) (B 7 pgF (B 7 pgF pgE))
lemma rrX:Aug 1 3 93 0 108 57 0:=matrix_leaf (by decide)
abbrev pgH:=i (a pLG Bg) (i Bg pmQ)
abbrev qKT:=B 9 pgF (r (q rrX pgH) (q pgH pgH))
abbrev qKU:=B 81 (r (j (r qKS qKS) pgD) (j pgD pgD)) (C 39 (C 21 pgG pgG) (C 18 pgG (D 9 qKT qKT)))
abbrev pgI:=B 102 qKU qKU
abbrev pgJ:=g (a Gy Gy) (g cM A8)
lemma qKV:Aug 1 6 47 0 150 22 0:=matrix_leaf (by decide)
abbrev qKW:=j pgJ pgJ
abbrev qKX:=C 12 (c pgJ (a (a cF psK) (b qKV qKV))) (r qKW qKW)
abbrev qKY:=B 15 qKX qKX
abbrev pgK:=B 30 qKY qKY
abbrev qKZ:=h qb8 wR
lemma qK0:Aug 1 6 8 0 30 3 0:=matrix_leaf (by decide)
abbrev qK1:=e (i pbH (F 1 qKZ qKZ)) (e pbH (h (h L5 HD) (b qK0 qK0)))
abbrev qK2:=i (a (o pKU WB) peC) (i peC (G 2 iU (h (B 1 gL gL) iU)))
abbrev qK3:=j sH sH
abbrev qK4:=D 6 (A 6 (l qK1 qK1) (q qK2 qK2)) (d qK3 (d pgC pgC))
abbrev qK5:=C 18 qK4 qK4
abbrev qK6:=C 36 qK5 qK5
abbrev qK7:=a (a (a (Y 1 1 1 a4 (U d5)) eB) lO) (a lO lO)
lemma rrY:Aug 1 6 22 0 0 22 0:=matrix_leaf (by decide)
lemma qK8:Aug 1 10 46 0 70 39 0:=matrix_leaf (by decide)
abbrev pgL:=T 1 bV hF
abbrev pgM:=a pgL pC9
abbrev qK9:=s pgM pgM
abbrev pgN:=a HT z3
abbrev IL:=a (n gI p6D) (f d1 CZ)
abbrev qLA:=m (c (i nE (i bV Ky)) pgN) (e IL IL)
abbrev qLB:=B 1 IL IL
lemma rrZ:Aug 1 2 12 0 4 10 0:=matrix_leaf (by decide)
abbrev qLC:=E 1 rrZ m9
abbrev qLD:=b (j (e pmX (a J4 a8)) Kr) (a (a n4 Qr) qw7)
lemma qLE:Aug 1 10 47 0 40 43 0:=matrix_leaf (by decide)
abbrev pgO:=e nE pmT
abbrev qLF:=s pgO pgO
abbrev qLG:=x (C 5 qLD qLD) (x qLE (x qLE (j qLF (m pgO qLF))))
lemma pgP:Aug 1 21 93 0 651 62 0:=matrix_leaf (by decide)
abbrev pgQ:=k (e (a AY qvB) qeV) sH
abbrev pgR:=c Af Af
abbrev qLH:=C 21 (A 30 (B 15 (C 5 (r (D 2 qK7 qK7) (A 6 (b rrY (f dV qJZ)) (a (v Te (k lW (d o5 lW))) (h GF GF)))) (x qK8 (x qK8 (j qK9 (m pgM qK9))))) (C 7 (B 4 qLA qLA) (j (i qLB qLB) (d (i (e eI (E 1 pn1 KG)) (e qLC qLC)) (d pgN pgN))))) (C 15 qLG qLG)) (b (B 21 pgP (B 21 pgP (C 11 (C 5 pgQ pgQ) (r pgQ qK3)))) (b pgP (c pgR (c Af (c pgR pgR)))))
abbrev qLI:=C 162 (B 72 qK6 qK6) (B 81 qLH qLH)
abbrev m3:=b zZ sF
abbrev qLJ:=b rW rW
abbrev qLK:=c (f rT (d HL HL)) (d m3 m3)
abbrev pgS:=f iN sF
abbrev qLL:=b Ac (b Ac (f iN pgS))
abbrev qLM:=B 1 zZ zY
abbrev qLN:=t qLM qLM
abbrev qLO:=F 4 (c (d zY m3) qLL) (m qLN qLN)
lemma rr0:Aug 1 2 42 0 26 29 0:=matrix_leaf (by decide)
abbrev pgT:=e zX pbO
abbrev pgU:=a U7 aN
abbrev pgV:=c pgU pgU
abbrev qLP:=c pgT pcE
abbrev qLQ:=v (n Qn (h CL CL)) (c (c qIG pgU) pgV)
abbrev qLR:=F 6 (m (c (u rr0 (e pgT pgT)) (a pgV pgV)) (e qLP qLP)) (v qLQ qLQ)
abbrev qLS:=B 20 (F 10 (r (j (d qv9 (a m3 m3)) (f qIN (d qLJ qLJ))) (g qLK qLK)) (F 5 qLO qLO)) (B 10 qLR qLR)
abbrev qLT:=B 41 qLS qLS
abbrev qLU:=B 82 qLT qLT
lemma pgW:Aug 1 11 16 0 121 5 0:=matrix_leaf (by decide)
abbrev qLV:=f pIX (a Sz Sz)
abbrev pgX:=v (b pgW (b pgW pgW)) (h qu2 (c qLV qLV))
abbrev pgY:=l (m (c Dz Dz) (m Dz (t pgL pgL))) pgX
abbrev qLW:=D 11 (x pgY pgY) (B 6 pgY (l pgX pgX))
abbrev qLX:=c rV rV
abbrev qLY:=c IE IE
abbrev qLZ:=d (b IC (b Ac Ac)) qLL
lemma qL0:Aug 1 12 21 0 63 0 9:=matrix_leaf (by decide)
abbrev qL1:=b (c qvX (a qC (h nG oC))) (b qL0 qL0)
abbrev qL2:=l qL1 qL1
lemma qL3:Aug 1 5 21 0 50 11 0:=matrix_leaf (by decide)
abbrev qL4:=b Fw cK
abbrev qL5:=a (a (O 0 s0 iI) qL4) pE
abbrev qL6:=o cA (h lX lX)
abbrev qL7:=v (m (b qL3 (b qL3 (a b7 w9))) (t qL5 qL5)) (v (h qL6 qL6) (c pLB (h Qk Qk)))
abbrev qL8:=x qL7 qL7
abbrev qL9:=L 41 (L 21 qLW qLW) (L 20 (L 12 (B 6 (b (c (c pfV (a (a Hd Hd) kK)) (c qLX qLX)) (c qLY qLY)) (j qLZ qLZ)) (D 6 qL2 qL2)) (B 10 qL8 qL8))
abbrev qMA:=L 83 qL9 qL9
abbrev pgZ:=b Gn Gn
lemma qMB:Aug 1 5 8 0 30 2 0:=matrix_leaf (by decide)
abbrev qMC:=h (h (h zT pgZ) (b qMB qMB)) (h xO xO)
abbrev qMD:=e qMC qMC
abbrev qME:=e Eb D5
abbrev qMF:=c qME (a GW GW)
abbrev pg0:=d dU dU
abbrev qMG:=l sA (k Iy (g qxF (g pg0 oB)))
lemma pg1:Aug 1 2 21 0 16 13 0:=matrix_leaf (by decide)
abbrev pg2:=a a6 bV
abbrev sI:=d aV aV
abbrev qMH:=h sI sI
lemma rr1:Aug 1 8 21 0 64 13 0:=matrix_leaf (by decide)
abbrev qMI:=d pg2 pg2
abbrev pg3:=c (g (h qMH qMH) (h (k aB TN) (c l2 l2))) (b rr1 (c qMI qMI))
abbrev pg4:=A 6 (v (j (j sC qMG) (c (d qIF (f pg1 pg2)) IE)) pg3) (v pg3 pg3)
lemma qMJ:Aug 1 8 10 0 30 0 5:=matrix_leaf (by decide)
lemma qMK:Aug 1 5 16 0 50 6 0:=matrix_leaf (by decide)
abbrev qML:=c eI eI
abbrev qMM:=a (n (t iL gI) b2) pCF
lemma rr2:Aug 1 3 16 0 21 9 0:=matrix_leaf (by decide)
abbrev qMN:=d rr2 qk1
abbrev qMO:=F 5 (x (h (b qMJ qMJ) (c aA pfL)) (b (c qjV (b qMK qMK)) (h (f iO eI) (f iO qML)))) (k (t qMM qMM) (d (a (h Yj Cz) iJ) (d qMN qMN)))
lemma rr3:Aug 1 8 21 0 40 16 0:=matrix_leaf (by decide)
abbrev qMP:=s d0 d0
lemma qMQ:Aug 1 3 10 0 20 0 1:=matrix_leaf (by decide)
abbrev qMR:=s (B 4 rr3 (m qMP qMP)) (f (e (b qMQ qMQ) qKF) (c pdZ (a l5 IJ)))
abbrev pg5:=g sI mJ
lemma qMS:Aug 1 3 21 0 24 13 0:=matrix_leaf (by decide)
abbrev qMT:=q qMS (g aA pfD)
abbrev qMU:=c (k qMS qMT) Iw
lemma rr4:Aug 1 8 21 0 48 15 0:=matrix_leaf (by decide)
abbrev qMV:=d g7 g7
lemma rr5:Aug 1 10 32 0 120 20 0:=matrix_leaf (by decide)
abbrev pg6:=f lN (h d3 d3)
abbrev qMW:=f Ls (c nU nU)
abbrev qMX:=C 5 (x rr5 (a (h (h qlA pC) pg6) (h pg6 pg6))) (i (j (d lB lB) (k lB qrM)) (F 1 qMW qMW))
lemma IM:Aug 1 6 16 0 48 0 3:=matrix_leaf (by decide)
abbrev qMY:=h tZ t9
abbrev qMZ:=D 2 (l (b IM IM) pBO) (b (e qMY qMY) rN)
abbrev qM0:=a rN rN
abbrev qM1:=l IM pBN
abbrev qM2:=a (b CA CA) ql7
abbrev qM3:=h oO oO
lemma rr6:Aug 1 12 16 0 112 0 5:=matrix_leaf (by decide)
abbrev qM4:=h wM wM
abbrev qM5:=a qM4 qM4
abbrev qM6:=l (c qM2 qM2) (a (c pE7 (a qM3 qM3)) (b rr6 (c qM5 qM5)))
lemma qM7:Aug 1 3 64 0 105 29 0:=matrix_leaf (by decide)
lemma rr7:Aug 1 3 32 0 15 27 0:=matrix_leaf (by decide)
abbrev qM8:=a l2 iQ
abbrev qM9:=k qM7 (k qM7 (a (l rr7 qME) (a qM8 qM8)))
abbrev qNA:=q qM9 qM9
abbrev qNB:=a (b IM CA) p43
lemma rr8:Aug 1 12 16 0 108 7 0:=matrix_leaf (by decide)
abbrev qNC:=X 6 0 0 (V Di) (h qT qT)
abbrev qND:=W qNC qNC
abbrev qNE:=h (d (b HX vM) (b vM vM)) (W qND qND)
abbrev qNF:=B 6 (l (c qNB qNB) (a (h (c (a mJ mA) (a oM oM)) (h mR mR)) (b rr8 (h LX LX)))) (g qNE qNE)
abbrev qNG:=D 18 (B 12 (g qM6 qM6) (r qNA qNA)) (A 9 qNF qNF)
abbrev qNH:=C 72 (D 78 (B 30 (B 15 (C 11 (i qMD qMD) (r (j (e YJ YJ) (e (e D5 D5) qmV)) (g qMF qMF))) pg4) (B 15 pg4 pg4)) (A 39 (B 19 (F 10 qMO qMO) (B 9 (F 5 qMR qMR) (v (j (c (g hX pg5) Iw) qMU) (c qMU (b rr4 (c qMV qMV)))))) (B 19 (B 10 qMX qMX) (C 9 (A 5 qMZ qMZ) (E 6 (b qmQ qM0) (D 6 qM0 (g qM1 qM1))))))) (D 36 qNG qNG)
abbrev qNI:=B 210 qNH qNH
lemma rwQ:Aug 75 93 165 3477 0 0 0:=B 2967 (F 258 (B 152 (B 40 (C 30 qJR qJR) (C 20 qJX qJX)) (C 76 qJ6 qJ6)) (B 150 (C 56 (C 28 (C 12 qKA qKA) pf8) (C 28 pf8 pf8)) (C 84 (B 33 qKQ qKQ) (B 42 qKR qKR)))) (F 1500 (B 612 (C 447 (D 204 pgI pgI) (D 243 pgI (D 120 (B 60 (B 21 (B 21 Ae Ae) (B 21 qKO qKP)) pgK) (B 60 pgK pgK)))) (B 306 qLI qLI)) (L 840 (L 332 (L 164 qLU qLU) (L 166 qMA qMA)) (L 420 qNI qNI)))
lemma pg7:Aug 1 5 22 0 35 15 0:=matrix_leaf (by decide)
lemma sJ:Aug 1 6 22 0 78 9 0:=matrix_leaf (by decide)
lemma rr9:Aug 1 5 7 1 24 0 0:=matrix_leaf (by decide)
abbrev qNJ:=n bX wF
abbrev qNK:=c (G 1 SY (b rr9 PY)) qNJ
abbrev pg8:=e pb2 eV
lemma pg9:Aug 1 5 22 0 75 7 0:=matrix_leaf (by decide)
abbrev qNL:=b pg9 (b pg9 pg9)
lemma phA:Aug 1 11 19 0 132 7 0:=matrix_leaf (by decide)
abbrev qNM:=b phA phA
lemma phB:Aug 1 5 19 0 60 7 0:=matrix_leaf (by decide)
abbrev qNN:=b phB phB
abbrev qNO:=F 1 x0 x0
abbrev qNP:=b EP sX
abbrev qNQ:=h lZ qNP
lemma IN:Aug 1 3 22 0 39 9 0:=matrix_leaf (by decide)
lemma rsA:Aug 1 3 11 0 6 9 0:=matrix_leaf (by decide)
lemma phC:Aug 1 5 22 0 85 5 0:=matrix_leaf (by decide)
abbrev qNR:=b phC phC
abbrev phD:=j (l (n (f eA gW) l0) (g (b pfZ pf0) (h YO (b p0 qC)))) (d (l (a mN lL) (k IN (k IN (a (l rsA sG) OO)))) (d phC (b qNR qNR)))
lemma qNS:Aug 1 6 10 0 10 0 5:=matrix_leaf (by decide)
lemma qNT:Aug 1 10 10 0 30 0 7:=matrix_leaf (by decide)
lemma qNU:Aug 1 10 20 0 50 15 0:=matrix_leaf (by decide)
abbrev qNV:=a (h (c aA (b qNS qNS)) (b qNT qNT)) (b qNU qNU)
abbrev phE:=e c6 (a hV aT)
abbrev qNW:=a phE VJ
abbrev qNX:=f gE jE
abbrev phF:=a qF (h qNX qNX)
lemma rsB:Aug 1 6 20 0 36 14 0:=matrix_leaf (by decide)
abbrev phG:=a cK cK
abbrev phH:=c iO phG
lemma qNY:Aug 1 6 39 0 126 18 0:=matrix_leaf (by decide)
abbrev qNZ:=a eO Aa
lemma qN0:Aug 1 6 20 0 60 0 3:=matrix_leaf (by decide)
lemma rsC:Aug 1 2 20 1 19 0 0:=matrix_leaf (by decide)
abbrev phI:=d rsC q4
abbrev phJ:=l qNY (l qNY (g (d qNZ qNZ) (l qN0 (u phI (t phI phI)))))
lemma qN1:Aug 1 3 39 0 63 18 0:=matrix_leaf (by decide)
lemma rsD:Aug 1 3 20 0 9 17 0:=matrix_leaf (by decide)
abbrev qN2:=k qN1 (k qN1 (g (a mG Aa) (l rsD (a z9 z8))))
abbrev qN3:=f eG (f eG (f eG (b qwU (c g3 g3))))
lemma phK:Aug 1 3 20 0 15 15 0:=matrix_leaf (by decide)
lemma rsE:Aug 1 4 20 0 20 15 0:=matrix_leaf (by decide)
lemma qN4:Aug 1 4 20 0 20 0 3:=matrix_leaf (by decide)
lemma rsF:Aug 1 5 39 0 60 27 0:=matrix_leaf (by decide)
lemma rsG:Aug 1 2 39 0 24 27 0:=matrix_leaf (by decide)
abbrev m4:=z qGB aW
lemma rsH:Aug 1 5 39 0 45 30 0:=matrix_leaf (by decide)
abbrev qN5:=a gK yV
abbrev qN6:=a cL cL
abbrev phL:=a qN6 qN6
abbrev qN7:=c (l rsF (k rsG (i (e (c h6 h6) peY) (s m4 m4)))) (b rsH (a qN5 phL))
abbrev phM:=A 25 (F 12 (x (C 5 (k (b pg7 (b pg7 pg7)) (l sJ (l sJ (l sJ (g (n dI (h k4 k4)) (k tW (k tW (k tW hJ)))))))) (l (e qNK qNK) (c (f pg8 (a pbQ f8)) qNL))) (l (F 2 qNM (m qNN (i qwS qNO))) (h (j (b phB qNN) (g y5 qNQ)) (b phA qNM)))) (B 6 phD phD)) (C 11 (D 9 (x qNV (j (t qNW qNW) (g phF (l rsB (a (v bJ t6) phH))))) (D 6 phJ (q qN2 qN2))) (D 6 (x qNV (g (G 2 (f eG (f eG qN3)) peW) (c Ir (f phK (b rsE (b qN4 qN4)))))) (l qN7 qN7)))
abbrev phN:=d eA eA
abbrev qN8:=h phN gW
lemma qN9:Aug 1 8 9 0 48 3 0:=matrix_leaf (by decide)
abbrev qOA:=h oF (b qN9 qN9)
lemma rsI:Aug 1 5 22 0 65 9 0:=matrix_leaf (by decide)
lemma rsJ:Aug 1 2 22 0 5 20 0:=matrix_leaf (by decide)
abbrev qOB:=a tT lE
abbrev qOC:=m (b rsI (f rsJ pDA)) (B 2 ZX (e qOB qOB))
abbrev qOD:=B 7 phD (w (l (a qN8 qN8) (a (l fK (h (l g9 qyN) (d Vq Vq))) (b qOA qOA))) (B 2 qOC qOC))
abbrev qOE:=h eX Gi
lemma rsK:Aug 1 2 22 0 10 17 0:=matrix_leaf (by decide)
lemma rsL:Aug 1 4 10 1 27 0 0:=matrix_leaf (by decide)
abbrev qOF:=b rsL V0
lemma qOG:Aug 1 5 10 0 45 1 0:=matrix_leaf (by decide)
abbrev qOH:=h (F 1 (b qOG qOG) (n K0 AN)) (c lY lY)
lemma phO:Aug 1 5 39 0 125 14 0:=matrix_leaf (by decide)
abbrev qOI:=a (a fA aQ) gS
abbrev IP:=a mL aA
abbrev qOJ:=a h5 sI
lemma phP:Aug 1 11 39 0 275 14 0:=matrix_leaf (by decide)
abbrev Ag:=n aV dB
abbrev qOK:=G 3 (d pgZ pgZ) qwE
abbrev qOL:=f r5 m0
abbrev qOM:=a iC s1
abbrev qON:=a qOL (a qOM qOM)
abbrev qOO:=a Zx dV
abbrev qOP:=k qON (q qON qOO)
lemma qOQ:Aug 1 6 9 0 12 7 0:=matrix_leaf (by decide)
lemma phQ:Aug 1 6 20 0 30 15 0:=matrix_leaf (by decide)
lemma rsM:Aug 1 3 20 0 6 18 0:=matrix_leaf (by decide)
abbrev qOR:=l rsM (a z9 aQ)
abbrev qOS:=a jH jH
abbrev qOT:=a phF (b phQ (a phH phH))
abbrev qOU:=D 103 (B 50 phM phM) (B 53 phM (A 27 (F 13 qOD qOD) (B 21 (l (F 2 (s (a qOE qOE) (c (E 1 rsK (a qOF kU)) (a lY lY))) (F 1 qOH qOH)) (c (j (b phO (b phO phO)) (k qOI (g (d IP IP) (a qOJ (a gV gV))))) (b phP (b phP phP)))) (j (D 6 (D 12 (a (a Ag fD) pgS) (A 6 (A 4 (n qwJ (b uD uD)) qwK) (g qOK qOK))) (l qOP qOP)) (d (l (a (a (b qOQ qOQ) (h aM (b M6 M6))) (b phQ phQ)) (g phF (c qOR (a qOS qOS)))) (b qOT qOT))))))
abbrev phR:=T 1 bC hA
abbrev IQ:=a bC a6
abbrev Ah:=a hA a6
abbrev qOV:=e IQ Ah
abbrev phS:=a h3 fJ
abbrev qOW:=a phS (a dZ aA)
abbrev Ai:=a (f VY aW) aA
abbrev IR:=i qOW (e phS Ai)
abbrev phT:=k (e (a phR IQ) qOV) IR
abbrev qOX:=C 5 phT phT
lemma rsN:Aug 1 10 77 0 220 55 0:=matrix_leaf (by decide)
abbrev qOY:=B 10 rsN qOX
lemma IT:Aug 1 5 77 0 110 55 0:=matrix_leaf (by decide)
abbrev qOZ:=d (x IT phT) (b IT (b IT IT))
abbrev phU:=D 10 (B 10 qOX qOY) (D 5 qOZ qOZ)
lemma phV:Aug 1 9 11 0 63 4 0:=matrix_leaf (by decide)
abbrev Aj:=b phV phV
abbrev qO0:=a pTB Pa
abbrev qO1:=h uE uE
abbrev qO2:=l (F 2 Aj (s qO0 qO0)) (v (b phV Aj) (v qO1 qNQ))
abbrev phW:=s eE eE
lemma rsO:Aug 1 6 10 0 12 8 0:=matrix_leaf (by decide)
abbrev phX:=b eC (b eC o6)
abbrev qO3:=h phX phX
abbrev qO4:=a qO3 qO3
abbrev cT:=z eE a5
abbrev qO5:=f cT (a pg0 pg0)
lemma IU:Aug 1 6 10 0 20 0 4:=matrix_leaf (by decide)
abbrev IV:=b IU (c a6 eI)
abbrev qO6:=j IR IR
lemma rsP:Aug 1 6 77 0 132 55 0:=matrix_leaf (by decide)
lemma qO7:Aug 1 3 77 0 66 55 0:=matrix_leaf (by decide)
abbrev qO8:=b qO7 qO7
abbrev qO9:=f IR (d qO8 qO8)
abbrev qPA:=C 68 (D 30 phU phU) (E 38 phU (D 18 (A 10 (A 5 qO2 qO2) (A 5 (k (i (d Gk Gl) (Z 3 0 2 (V p8Y) (V (U (b (u qFY phW) oP))))) (g (b f3 (b n3 n3)) (l rsO (G 3 (d cA cA) pF7)))) (E 5 qO4 (l (e qO5 qO5) (a (h lZ r0) IV))))) (D 6 (B 6 qO6 (B 6 rsP qO6)) (q qO9 qO9))))
lemma IW:Aug 1 5 77 0 115 54 0:=matrix_leaf (by decide)
abbrev phY:=a H4 a6
abbrev IX:=a cT a6
abbrev IY:=a h2 aA
abbrev IZ:=i qOW (e IY Ai)
abbrev I0:=k (e (a phR phY) (e IQ IX)) IZ
abbrev qPB:=d (x IW I0) (b IW (b IW IW))
abbrev qPC:=D 5 qPB qPB
abbrev qPD:=C 10 qPC qPC
abbrev I1:=d iO g3
abbrev qPE:=f hA I1
lemma rsQ:Aug 1 6 20 0 60 10 0:=matrix_leaf (by decide)
abbrev qPF:=b (i (e Vd (n qkM iW)) (e qPE qPE)) (a (f rB (a Ag Ag)) (b qN0 rsQ))
lemma qPG:Aug 1 6 19 0 66 8 0:=matrix_leaf (by decide)
lemma rsR:Aug 1 2 77 0 68 43 0:=matrix_leaf (by decide)
abbrev qPH:=e bL hA
abbrev jX:=d r5 r5
abbrev qPI:=e (a qPH jX) (e jX (z hA aW))
lemma qPJ:Aug 1 5 77 0 65 64 0:=matrix_leaf (by decide)
abbrev I2:=z bC aW
abbrev I3:=z cT aW
lemma rsS:Aug 1 3 19 0 0 0 3:=matrix_leaf (by decide)
lemma rsT:Aug 1 3 19 0 0 19 0:=matrix_leaf (by decide)
abbrev I4:=b rsS rsT
abbrev qPK:=a IY I4
abbrev sK:=a b8 aZ
abbrev phZ:=e bM sK
abbrev ph0:=a sK aQ
lemma qPL:Aug 1 3 77 0 69 54 0:=matrix_leaf (by decide)
abbrev qPM:=b qPL qPL
abbrev qPN:=f IZ (d qPM qPM)
abbrev qPO:=C 15 (A 6 (k qPF (q (a peT (b qPG qPG)) qPF)) (q phJ phJ)) (E 6 (D 5 (E 4 rsR (m qPI qPI)) (x qPJ (x qPJ (j (e (a (T 1 bL cT) I2) (e I2 I3)) (i qPK (e phZ ph0)))))) (q qPN qPN))
abbrev qPP:=C 54 (B 20 qPD qPD) (B 27 qPO qPO)
lemma qPQ:Aug 1 2 38 0 46 15 0:=matrix_leaf (by decide)
lemma qPR:Aug 1 2 20 0 26 7 0:=matrix_leaf (by decide)
abbrev I5:=a (d qPQ qPQ) (a m0 (d qPR qPR))
abbrev qPS:=a pO aN
abbrev ph1:=i aQ Iq
abbrev qPT:=i qPS ph1
abbrev ph2:=i (a phZ I4) qPT
abbrev ph3:=e (a pe1 jX) (e jX m4)
abbrev qPU:=w ph2 (m ph3 ph3)
abbrev qPV:=d I5 I5
lemma I6:Aug 1 3 77 0 132 33 0:=matrix_leaf (by decide)
lemma rsU:Aug 1 3 77 0 24 69 0:=matrix_leaf (by decide)
abbrev qPW:=k I6 (k I6 (l rsU ph2))
lemma rsV:Aug 1 5 77 0 40 69 0:=matrix_leaf (by decide)
lemma ph4:Aug 1 5 77 0 165 44 0:=matrix_leaf (by decide)
lemma ph5:Aug 1 21 77 0 483 54 0:=matrix_leaf (by decide)
abbrev qPX:=C 21 (B 11 (C 7 (E 7 I5 qPU) (C 7 qPV qPU)) (C 5 (j qPW qPW) (c (x rsV (j ph3 ph2)) (b ph4 (b ph4 ph4))))) (B 21 ph5 (B 21 ph5 (B 21 ph5 (C 11 (C 5 I0 I0) (r I0 (j IZ IZ))))))
lemma rsW:Aug 1 20 77 0 380 58 0:=matrix_leaf (by decide)
lemma qPY:Aug 1 2 77 0 98 28 0:=matrix_leaf (by decide)
abbrev qPZ:=a bL a6
abbrev I7:=a Ik qPZ
abbrev ph6:=e I7 (e qPZ I3)
abbrev qP0:=m ph6 ph6
abbrev qP1:=E 8 (d qPY qPY) (w qP0 qP0)
abbrev qP2:=B 16 rsW (C 8 qP1 qP1)
lemma rsX:Aug 1 10 77 0 140 63 0:=matrix_leaf (by decide)
abbrev qP3:=a pe1 I2
abbrev ph7:=e qP3 (e I2 m4)
abbrev jY:=a pb7 aQ
abbrev ph8:=i qPK (e phZ jY)
abbrev Ak:=j ph7 ph8
abbrev qP4:=B 10 rsX (C 5 Ak Ak)
lemma ph9:Aug 1 5 77 0 195 38 0:=matrix_leaf (by decide)
abbrev qP5:=b ph9 (b ph9 ph9)
lemma Al:Aug 1 3 77 0 114 39 0:=matrix_leaf (by decide)
lemma rsY:Aug 1 4 77 0 56 63 0:=matrix_leaf (by decide)
abbrev qP6:=w qP4 (w qP5 (E 4 (b Al Al) (B 4 rsY (m ph7 ph7))))
lemma rsZ:Aug 1 5 77 0 70 63 0:=matrix_leaf (by decide)
abbrev qP7:=C 5 qP4 (c (x rsZ Ak) qP5)
abbrev piA:=q Al (a (a Zx gS) (a gS gS))
abbrev qP8:=k Al (k Al piA)
abbrev I8:=q qP8 qP8
lemma rs0:Aug 1 6 77 0 228 39 0:=matrix_leaf (by decide)
lemma qP9:Aug 1 4 77 0 44 66 0:=matrix_leaf (by decide)
lemma rs1:Aug 1 4 4 0 9 0 2:=matrix_leaf (by decide)
abbrev qQA:=d wQ pF
abbrev qQB:=a qQA (Y 4 0 0 (U (V kL)) (U Dl))
abbrev qQC:=o rs1 qQB
abbrev qQD:=o qi6 qQB
abbrev qQE:=e qQC qQD
abbrev qQF:=g qQA (q fC mJ)
lemma qQG:Aug 1 3 38 0 57 19 0:=matrix_leaf (by decide)
lemma rs2:Aug 1 4 38 0 38 0 3:=matrix_leaf (by decide)
lemma qQH:Aug 1 2 19 0 28 5 0:=matrix_leaf (by decide)
lemma qQI:Aug 1 2 9 0 14 2 0:=matrix_leaf (by decide)
abbrev I9:=a (d qQH qQH) (a (d qQI qQI) g3)
lemma Ja:Aug 1 3 39 0 57 20 0:=matrix_leaf (by decide)
abbrev qQJ:=g (f qQG (f qQG (b rs2 (c I9 I9)))) (k Ja (k Ja (k Ja (q Ja qOO))))
abbrev qQK:=a bO aC
abbrev qQL:=a (a h3 aA) IP
abbrev qQM:=n W8 aE
abbrev qQN:=a qQM aV
lemma rs3:Aug 1 3 5 1 4 2 0:=matrix_leaf (by decide)
lemma qQO:Aug 1 3 77 0 198 11 0:=matrix_leaf (by decide)
abbrev qQP:=q piA piA
abbrev piB:=r I8 I8
lemma rs4:Aug 1 10 77 0 290 48 0:=matrix_leaf (by decide)
abbrev qQQ:=e jX I3
abbrev qQR:=c (e (a Ik jX) qQQ) (b I6 I6)
lemma rs5:Aug 1 11 77 0 154 63 0:=matrix_leaf (by decide)
abbrev qQS:=C 11 (B 4 rs4 (m qQR qQR)) (B 11 rs5 (r Ak (j ph8 ph8)))
abbrev qQT:=B 15 qQS qQS
abbrev qQU:=C 60 (D 24 (B 12 (B 12 (j (g (u I7 (t I7 I7)) (c (g qQK (a pe2 U7)) qOI)) (c (i qQL (e (e fA qQN) (a (a (b rs3 iL) aV) aA))) (b qQO qQO))) (r qQP qQP)) piB) (B 12 piB piB)) (B 30 qQT qQT)
abbrev qQV:=B 234 (B 117 (F 46 qPX qPX) (F 57 (C 28 (B 16 qP2 qP2) (B 14 qP6 qP6)) (C 27 (B 15 qP7 qP7) (C 15 (D 6 I8 I8) (E 6 (B 9 rs0 (D 9 (b qP9 qP9) (A 5 (g qQE (g qQC qQF)) (A 4 qQE (g qQD qQF))))) (l qQJ qQJ)))))) (F 117 qQU qQU)
abbrev Jb:=T 1 bC cT
abbrev Jc:=a h6 a6
abbrev piC:=a Jb Jc
abbrev qQW:=e sB sB
abbrev qQX:=a yV PC
lemma rs6:Aug 1 5 77 0 90 59 0:=matrix_leaf (by decide)
abbrev piD:=e (a Jb IQ) qOV
abbrev qQY:=a bM aA
abbrev qQZ:=a IF qQY
lemma rs7:Aug 1 3 77 0 102 43 0:=matrix_leaf (by decide)
lemma rs8:Aug 1 4 77 0 72 59 0:=matrix_leaf (by decide)
abbrev qQ0:=B 9 (A 5 (j (t piC piC) (j (z Jc Jc) (e (s Jb Jb) (e FU peY)))) (c (k (e phR Ah) (i IY qQW)) (a qN5 qQX))) (w (x rs6 (j piD (i qQZ (e IF jY)))) (E 4 rs7 (B 4 rs8 (m piD piD))))
lemma rs9:Aug 1 2 77 0 50 52 0:=matrix_leaf (by decide)
abbrev qQ1:=e qP3 (e phY m4)
abbrev qQ2:=E 4 rs9 (m qQ1 qQ1)
lemma rtA:Aug 1 2 77 0 38 58 0:=matrix_leaf (by decide)
abbrev qQ3:=e Jc Ah
abbrev piE:=e piC qQ3
lemma rtB:Aug 1 5 77 0 140 49 0:=matrix_leaf (by decide)
abbrev Jd:=e sK sK
abbrev piF:=i qQZ (e phS jY)
abbrev piG:=j piF piF
lemma rtC:Aug 1 6 77 0 114 58 0:=matrix_leaf (by decide)
abbrev piH:=f I5 qPV
abbrev qQ4:=b piH piH
lemma qQ5:Aug 1 4 39 0 108 12 0:=matrix_leaf (by decide)
lemma rtD:Aug 1 4 38 0 108 11 0:=matrix_leaf (by decide)
lemma qQ6:Aug 1 4 19 0 57 0 1:=matrix_leaf (by decide)
lemma qQ7:Aug 1 2 9 0 4 7 0:=matrix_leaf (by decide)
lemma piI:Aug 1 4 10 0 30 0 1:=matrix_leaf (by decide)
abbrev qQ8:=D 2 Ak (D 2 (a (d I9 I9) (b qQ5 qQ5)) (a (B 2 rtD (i (b qQ6 qQ6) (a (u qQ7 (D 2 qQ7 p5B)) (b piI piI)))) (a p8S (b pIW (b PX PX)))))
lemma Am:Aug 1 21 77 0 399 58 0:=matrix_leaf (by decide)
abbrev piJ:=j piE piF
abbrev qQ9:=r piJ piG
abbrev qRA:=B 21 Am (B 21 Am (C 11 (C 5 piJ piJ) qQ9))
abbrev piK:=C 21 (C 14 (f piH (d qQ4 qQ4)) (D 7 qQ8 qQ8)) (B 21 (b Am Am) qRA)
abbrev piL:=B 35 (C 39 (C 19 qQ0 qQ0) (C 21 (B 10 (w qQ2 qQ2) qOY) (C 12 (D 5 (E 4 rtA (D 2 piE piE)) (x rtB (k ph6 (i qQL (i IP Jd))))) (B 6 piG (B 6 rtC piG))))) piK
abbrev qRB:=a pe7 C0
lemma rtE:Aug 1 2 10 0 4 8 0:=matrix_leaf (by decide)
lemma piM:Aug 1 2 19 0 14 12 0:=matrix_leaf (by decide)
lemma rtF:Aug 1 6 9 0 0 9 0:=matrix_leaf (by decide)
lemma rtG:Aug 1 6 9 0 0 0 6:=matrix_leaf (by decide)
abbrev qRC:=c (u piM (u piM (u piM (i H4 (i dU tD))))) (a (b rtF rtG) qIZ)
lemma qRD:Aug 1 2 21 0 28 7 0:=matrix_leaf (by decide)
abbrev piN:=d qRD qRD
lemma rtH:Aug 1 6 21 0 42 14 0:=matrix_leaf (by decide)
lemma rtI:Aug 1 6 21 0 42 0 4:=matrix_leaf (by decide)
abbrev qRE:=f piN (f r8 (b rtH rtI))
abbrev qRF:=m Ih Ih
lemma piO:Aug 1 21 77 0 504 53 0:=matrix_leaf (by decide)
abbrev qRG:=C 14 (B 21 Am qRA) (b (A 7 (w (e (s qRB qRB) (G 1 (h fD fD) (c (E 1 rtE qOF) jO))) (i qRC qRC)) (F 4 (j qRE (j qF7 peZ)) qRF)) (b piO (b piO piO)))
lemma rtJ:Aug 1 10 77 0 90 68 0:=matrix_leaf (by decide)
abbrev qRH:=a h6 aW
abbrev piP:=e (a qPH qRH) (e qRH (a hA aW))
abbrev An:=i (a IF I4) qPT
abbrev piQ:=j piP An
abbrev qRI:=C 5 piQ piQ
lemma piR:Aug 1 5 77 0 170 43 0:=matrix_leaf (by decide)
lemma Je:Aug 1 3 77 0 129 34 0:=matrix_leaf (by decide)
lemma rtK:Aug 1 4 77 0 36 68 0:=matrix_leaf (by decide)
lemma rtL:Aug 1 10 77 0 240 53 0:=matrix_leaf (by decide)
lemma qRJ:Aug 1 2 77 0 76 39 0:=matrix_leaf (by decide)
lemma rtM:Aug 1 2 38 0 38 19 0:=matrix_leaf (by decide)
lemma qRK:Aug 1 2 38 0 38 0 1:=matrix_leaf (by decide)
lemma rtN:Aug 1 2 39 0 38 20 0:=matrix_leaf (by decide)
abbrev qRL:=u qRJ (u qRJ (i (f rtM (d qRK qRK)) (u rtN (a (a qrH aW) r6))))
lemma rtO:Aug 1 3 77 0 27 68 0:=matrix_leaf (by decide)
lemma piS:Aug 1 6 77 0 204 43 0:=matrix_leaf (by decide)
abbrev qRM:=C 7 (w (B 10 rtJ qRI) (w (b piR (b piR piR)) (E 4 (b Je Je) (B 4 rtK (m piP piP))))) (j (B 4 rtL (m qRL qRL)) (c (k Je (k Je (l rtO An))) (b piS (b piS piS))))
abbrev qRN:=B 21 qRM qRM
abbrev qRO:=B 42 qRG qRN
lemma qRP:Aug 1 6 10 0 42 3 0:=matrix_leaf (by decide)
lemma qRQ:Aug 1 6 19 0 72 7 0:=matrix_leaf (by decide)
lemma qRR:Aug 1 6 39 0 138 16 0:=matrix_leaf (by decide)
abbrev qRS:=a NA kE
lemma rtP:Aug 1 2 20 0 12 14 0:=matrix_leaf (by decide)
abbrev qRT:=z d5 aL
abbrev qRU:=t rtP (a qRT iO)
abbrev qRV:=e (a qRS qRS) (e qOL qRU)
abbrev qRW:=s qRV qRV
abbrev piT:=C 21 (w (c An (a (a (a fT (b qRP qRP)) (b qRQ qRQ)) (b qRR qRR))) (m qRW qRW)) (C 11 qRI (r piQ (j An An)))
abbrev qRX:=B 56 piT (B 28 piT piT)
lemma piU:Aug 1 5 77 0 215 34 0:=matrix_leaf (by decide)
abbrev Jf:=b Ig yV
abbrev qRY:=a (o GM jV) Jf
lemma rtQ:Aug 1 5 39 0 117 0 2:=matrix_leaf (by decide)
lemma qRZ:Aug 1 2 19 0 34 2 0:=matrix_leaf (by decide)
abbrev qR0:=a pe2 aA
lemma Ao:Aug 1 6 21 0 63 0 3:=matrix_leaf (by decide)
abbrev qR1:=b Ao Ao
abbrev qR2:=g pR7 qR0
lemma rtR:Aug 1 6 19 0 57 0 3:=matrix_leaf (by decide)
abbrev piV:=b rtR peT
lemma rtS:Aug 1 6 20 0 42 13 0:=matrix_leaf (by decide)
abbrev piW:=z qRT iO
abbrev piX:=l (A 6 (a (c W7 W7) qR1) (j qR2 qR2)) (g (a piV piV) (g piV (l rtS (m piW (s piW piW)))))
abbrev qR3:=C 18 (E 9 (D 5 piU (x piU (g (e qRY qRY) (l rtQ (k (a (d qRZ qRZ) qcN) (g qQK qR0)))))) piX) (C 9 piX piX)
abbrev qR4:=B 32 qR3 qR3
abbrev piY:=a cT aW
abbrev qR5:=e (a (e bL cT) jX) (e jX piY)
abbrev qR6:=m qR5 qR5
lemma rtT:Aug 1 4 77 0 16 73 0:=matrix_leaf (by decide)
abbrev qR7:=D 8 piU (D 4 qR6 (B 4 rtT qR6))
lemma piZ:Aug 1 11 77 0 209 58 0:=matrix_leaf (by decide)
lemma rtU:Aug 1 3 38 0 0 0 3:=matrix_leaf (by decide)
lemma rtV:Aug 1 3 38 0 0 38 0:=matrix_leaf (by decide)
abbrev qR8:=e Iq HQ
abbrev Jg:=g (b rtU rtV) (g I4 qR8)
lemma qR9:Aug 1 6 38 0 132 16 0:=matrix_leaf (by decide)
abbrev qSA:=d q4 q4
abbrev pi0:=a m0 qSA
abbrev qSB:=a (b qR9 qR9) (c pi0 (c pi0 pi0))
abbrev qSC:=c Jg qSB
abbrev pi1:=j Jg Jg
abbrev pi2:=C 12 qSC (r pi1 pi1)
abbrev pi3:=B 30 pi2 (B 15 pi2 pi2)
abbrev qSD:=D 162 (B 64 qR4 qR4) (D 90 (B 45 (C 11 (C 8 qR7 qR7) (B 11 piZ (B 11 piZ (B 11 piZ qQ9)))) pi3) (B 45 pi3 pi3))
abbrev Jh:=r qSC (r qSB pi1)
lemma rtW:Aug 1 5 21 0 30 15 0:=matrix_leaf (by decide)
abbrev pi4:=c qHN (b rtW IB)
abbrev pi5:=j qHO pi4
lemma qSE:Aug 1 3 77 0 144 29 0:=matrix_leaf (by decide)
lemma rtX:Aug 1 3 77 0 12 73 0:=matrix_leaf (by decide)
lemma pi6:Aug 1 5 77 0 145 48 0:=matrix_leaf (by decide)
lemma pi7:Aug 1 11 77 0 319 48 0:=matrix_leaf (by decide)
abbrev qSF:=c (c (k qSE (k qSE (l rtX Jg))) (b pi6 (b pi6 pi6))) (b pi7 (b pi7 pi7))
abbrev qSG:=B 18 Jh (B 9 Jh Jh)
abbrev qSH:=D 54 (B 6 (B 24 Jh (A 12 (F 6 pi5 pi5) (F 6 pi5 (j pi4 pi4)))) (l qSF qSF)) (B 27 qSG qSG)
abbrev qSI:=D 93 qSH qSH
lemma rwR:Aug 77 91 165 3493 0 0 0:=F 1757 (L 886 (B 444 (F 203 qOU qOU) (B 188 (F 128 qPA qPA) (F 94 qPP qPP))) (B 443 qQV qQV)) (L 952 (L 399 (D 182 (B 112 piL piL) (B 70 piL (B 35 piK piK))) (D 245 (B 77 qRO qRO) (B 126 (B 84 qRG qRX) (B 84 qRN qRX)))) (L 372 (D 290 qSD qSD) (D 186 qSI qSI)))
lemma Ji:Aug 1 3 79 0 150 29 0:=matrix_leaf (by decide)
lemma Jj:Aug 1 3 39 0 78 13 0:=matrix_leaf (by decide)
lemma Jk:Aug 1 3 39 0 78 0 1:=matrix_leaf (by decide)
abbrev qSJ:=d Jk (b Jk Jk)
lemma rtY:Aug 1 3 40 0 72 16 0:=matrix_leaf (by decide)
abbrev Jl:=a bA bA
abbrev qSK:=a qOR (a Jl Jl)
abbrev pi8:=k Ji (g (f Jj qSJ) (k rtY qSK))
abbrev qSL:=g qSJ qSK
abbrev qSM:=j qSL qSL
lemma pi9:Aug 1 20 79 0 580 50 0:=matrix_leaf (by decide)
abbrev qSN:=j pi8 pi8
lemma pjA:Aug 1 21 79 0 609 50 0:=matrix_leaf (by decide)
abbrev qSO:=F 12 (c (C 12 (k Ji (k Ji (k Ji pi8))) (r qSM qSM)) (b pi9 (b pi9 pi9))) (c (r qSN qSN) (b pjA (b pjA pjA)))
lemma rtZ:Aug 1 4 40 0 100 15 0:=matrix_leaf (by decide)
abbrev Jm:=a peS g3
abbrev qSP:=d (a I1 I1) (d Jm Jm)
abbrev pjB:=d g3 g3
abbrev pjC:=f piI (d pjB pjB)
lemma rt0:Aug 1 2 81 0 48 57 0:=matrix_leaf (by decide)
abbrev fL:=a a6 a6
abbrev m5:=T 1 aW eY
abbrev pjD:=e fL m5
abbrev qSQ:=k rt0 (i (a (a (a pdX uK) zX) (c fL fL)) (s pjD pjD))
abbrev qSR:=a pfF pfF
abbrev Jn:=a uO uO
abbrev pjE:=g aQ AD
abbrev qSS:=f pjE (a pfB g4)
abbrev pjF:=D 6 qSQ (g (d (e ph1 (a HQ aQ)) (a qSR qSR)) (g (a Jn Jn) qSS))
lemma rt1:Aug 1 5 20 0 0 0 5:=matrix_leaf (by decide)
lemma rt2:Aug 1 5 20 0 0 20 0:=matrix_leaf (by decide)
abbrev pjG:=C 9 (A 7 (x (a qQX (b rt1 rt2)) (i Ir (f Jd (a mC mC)))) (D 6 (e (a jO jO) (a (n WQ GO) lY)) (g (a pfC Jn) (g Jn qG2)))) pjF
lemma rt3:Aug 1 10 81 0 240 57 0:=matrix_leaf (by decide)
abbrev sL:=e fL r7
abbrev pjH:=e (a pe8 pe8) sL
abbrev qST:=t pjH pjH
abbrev qSU:=a sB aA
abbrev qSV:=a HQ aA
abbrev qSW:=k (e (a I3 fL) sL) (i (a qSU hB) (e qSV mW))
lemma rt4:Aug 1 2 40 0 20 30 0:=matrix_leaf (by decide)
lemma rt5:Aug 1 2 40 0 40 0 1:=matrix_leaf (by decide)
lemma pjI:Aug 1 2 40 0 40 20 0:=matrix_leaf (by decide)
abbrev qSX:=a c6 fV
lemma rt6:Aug 1 3 81 0 81 54 0:=matrix_leaf (by decide)
lemma rt7:Aug 1 2 81 0 81 0 1:=matrix_leaf (by decide)
abbrev qSY:=C 12 (B 15 rt3 (B 10 (j qST (u pjH qST)) (C 5 qSW qSW))) (Y 114 9 3 pjF (U (b qSQ (f (a (d rt4 (d rt5 pjI)) (a VJ qSX)) (b rt6 (f rt7 (a (d pjI pjI) (a qSA m1))))))))
abbrev pjJ:=C 69 (C 27 (C 21 (E 9 (a (f rtZ (a qSP qSP)) (a (a pjC pjC) (a pjC (n (b b7 uD) l3)))) pjF) pjG) qSY) (C 27 (C 21 pjG pjG) qSY)
abbrev qSZ:=B 126 qSO pjJ
lemma pjK:Aug 1 7 79 0 231 46 0:=matrix_leaf (by decide)
abbrev qS0:=i (a IY gS) (i gS Jd)
abbrev qS1:=e qQQ (a m4 r6)
abbrev pjL:=w qS0 (D 2 qS1 qS1)
abbrev qS2:=B 7 (b pjK pjK) (B 7 pjK pjL)
abbrev qS3:=C 7 pjL pjL
lemma rt8:Aug 1 14 79 0 462 46 0:=matrix_leaf (by decide)
abbrev qS4:=B 28 (C 7 qS2 qS2) (B 14 qS3 (B 14 rt8 qS3))
lemma pjM:Aug 1 3 79 0 138 33 0:=matrix_leaf (by decide)
abbrev pjN:=a y5 o3
abbrev pjO:=a (f qHJ mC) o3
lemma rt9:Aug 1 3 79 0 99 46 0:=matrix_leaf (by decide)
abbrev qS5:=q rt9 qS0
abbrev qS6:=j qS5 qS5
abbrev qS7:=f r8 z0
abbrev qS8:=A 7 (F 5 (m qRE Ih) (c (j qF6 peZ) (c aR peX))) (v qRF (c qF5 (c qS7 qS7)))
abbrev qS9:=B 28 (C 12 (E 9 (d pjM (b pjM pjM)) (A 6 (g pjN pjO) (g pjO pjO))) (r qS6 qS6)) (B 14 qS8 qS8)
abbrev qTA:=C 98 (D 42 qS4 qS4) (B 49 qS9 qS9)
abbrev qTB:=e jY jY
lemma qTC:Aug 1 4 79 0 212 26 0:=matrix_leaf (by decide)
lemma qTD:Aug 1 8 79 0 424 26 0:=matrix_leaf (by decide)
lemma ruA:Aug 1 9 15 0 75 0 4:=matrix_leaf (by decide)
abbrev qTE:=b z6 hC
lemma pjP:Aug 1 3 21 0 42 7 0:=matrix_leaf (by decide)
abbrev jZ:=d pjP (b pjP pjP)
abbrev qTF:=b Ao (c m1 Im)
lemma qTG:Aug 1 11 15 0 110 5 0:=matrix_leaf (by decide)
lemma qTH:Aug 1 10 15 0 100 5 0:=matrix_leaf (by decide)
abbrev qTI:=f cB bD
abbrev qTJ:=c qTI qTI
lemma ruB:Aug 1 15 20 0 180 0 6:=matrix_leaf (by decide)
lemma qTK:Aug 1 8 20 0 120 5 0:=matrix_leaf (by decide)
abbrev qTL:=b qM (b SN (a dB Ag))
abbrev qTM:=c qTL qTL
abbrev qTN:=b (x ruB (c (E 5 FG (E 5 FG (k (e hA hA) (e Iq sK)))) (b qTK qTK))) (h qTM qTM)
abbrev qTO:=h FT (f pN FT)
lemma ruC:Aug 1 7 10 0 14 8 0:=matrix_leaf (by decide)
abbrev qTP:=w z9 (i phW phW)
abbrev Jo:=n hE oI
abbrev qTQ:=t Jo Jo
abbrev qTR:=F 2 qTQ qTQ
lemma qTS:Aug 1 3 20 0 33 9 0:=matrix_leaf (by decide)
lemma Jp:Aug 1 4 20 0 40 10 0:=matrix_leaf (by decide)
abbrev pjQ:=f lN rR
abbrev qTT:=a pjQ I1
abbrev Jq:=b Jp qTT
abbrev pjR:=e (f Jk (d Jj (b Jj Jj))) (a (E 1 qTS (t qTS qRU)) Jq)
abbrev qTU:=t pjR pjR
abbrev qTV:=j qTU (u pjR qTU)
abbrev qTW:=x qTV qTV
abbrev Jr:=B 10 (a (A 15 qTO (h (F 8 (B 7 ruC qTP) (F 4 qTR qTR)) (f p8V FT))) (a qTO (h p80 (c x9 EV)))) qTW
lemma Ap:Aug 1 21 79 0 399 60 0:=matrix_leaf (by decide)
abbrev qTX:=b Ap Ap
abbrev pjS:=i (e qQY Ai) qTB
abbrev pjT:=j (e qQ3 (a IX fL)) pjS
abbrev qTY:=B 21 Ap (B 21 Ap (C 11 (C 5 pjT pjT) (r pjT (j pjS pjS))))
lemma qTZ:Aug 1 3 79 0 156 27 0:=matrix_leaf (by decide)
abbrev pjU:=a a6 aW
abbrev pjV:=a IX pjU
abbrev pjW:=g (j (a phY pjU) (i (e xA (a zT hN)) (e pfU pfU))) (m pjV (s pjV pjV))
abbrev pjX:=A 557 (B 306 (B 252 qSO (B 126 pjJ pjJ)) (B 153 qSZ qSZ)) (B 193 (F 182 qTA qTA) (F 85 (C 60 (D 25 (B 20 (c (c (i (e (a a9 aQ) (a qQN aQ)) qTB) (b qTC qTC)) (b qTD qTD)) (A 10 (B 10 (a (h (f pW (b oE (f cB QJ))) (b ruA (f cB (f cB qjB)))) (c (d qTE qTE) (f jZ qTF))) (A 5 (b (j (s phE phE) (c (g a9 z9) (a qCT FW))) (h (c BF BF) (b qTG qTG))) (b (h p5V (b qTH qTH)) (h qTJ qTJ)))) (A 5 qTN qTN))) Jr) (B 39 (B 21 qTX (B 21 Ap qTY)) (B 18 qTY (B 18 qTX (C 12 (r (b qTZ qTZ) pjW) (r pjW pjW)))))) (C 50 (D 25 qTW Jr) (D 25 Jr Jr))))
lemma rwS:Aug 79 87 163 3426 0 0 0:=D 2284 pjX (B 1142 pjX pjX)
lemma pjY:Aug 1 7 21 0 91 8 0:=matrix_leaf (by decide)
abbrev pjZ:=c qMT (b pjY (b pjY pjY))
lemma qT0:Aug 1 2 12 0 24 0 0:=matrix_leaf (by decide)
abbrev qT1:=d pfP pfP
abbrev Js:=f (a eA (d qT0 qT0)) (c qT1 qT1)
lemma ruD:Aug 1 13 21 0 78 15 0:=matrix_leaf (by decide)
abbrev qT2:=h (m r1 (i dB (c (t fO fO) cD))) (h N1 (c kK kK))
abbrev qT3:=B 4 ruD (B 2 qT2 qT2)
abbrev pj0:=f phK (b Jp (a eI Ij))
lemma ruE:Aug 1 3 20 0 27 11 0:=matrix_leaf (by decide)
abbrev qT4:=h Li Li
abbrev qT5:=a qT4 qT4
lemma qT6:Aug 1 5 20 0 70 6 0:=matrix_leaf (by decide)
abbrev qT7:=v (c qT5 qT5) (j (b qT6 qT6) (c qG6 (a A7 A7)))
abbrev qT8:=B 6 (v (c pj0 pj0) (j pj0 (d (q ruE (a Wg aA)) (b phK hB)))) (l qT7 qT7)
abbrev qT9:=B 9 qT8 qT8
lemma qUA:Aug 1 5 21 0 75 6 0:=matrix_leaf (by decide)
abbrev pj1:=b qUA qUA
lemma qUB:Aug 1 5 21 0 45 12 0:=matrix_leaf (by decide)
lemma qUC:Aug 1 3 10 0 9 7 0:=matrix_leaf (by decide)
lemma pj2:Aug 1 3 10 0 21 3 0:=matrix_leaf (by decide)
abbrev qUD:=d pj2 (b pj2 pj2)
lemma pj3:Aug 1 6 21 0 48 13 0:=matrix_leaf (by decide)
abbrev qUE:=j (b pj3 (b pj3 pj3)) (g DX (h RH (c dW dW)))
abbrev qUF:=l (c (c r7 aR) qH0) qUE
abbrev qUG:=A 35 (L 18 (D 8 (q (l pjZ pjZ) (l Js (l Js pjZ))) (B 4 qT3 qT3)) qT9) (L 18 (D 8 (D 6 (b (c qHP pj1) (c (a Ii (a l3 l3)) (b qUB (b qUB (a eX cQ))))) (b (g (c pfC (h xM xM)) (h (k qUC qOJ) (d qUD qUD))) (b Js Js))) (B 4 qUF qUF)) qT9)
abbrev qUH:=k He (i iA mE)
abbrev qUI:=f qpE (a qEN (a dW dW))
lemma ruF:Aug 1 3 27 0 30 17 0:=matrix_leaf (by decide)
lemma qUJ:Aug 1 5 27 0 50 17 0:=matrix_leaf (by decide)
abbrev pj4:=c qUI (b qUJ (a r1 R6))
lemma sM:Aug 1 5 13 0 13 0 4:=matrix_leaf (by decide)
lemma sN:Aug 1 5 13 0 26 0 3:=matrix_leaf (by decide)
abbrev qUK:=D 4 (a (d sM (b sM (b sM p3))) (d (f pFT Dh) E3)) (q (a (a (o f5 b7) fI) (a fI fI)) (g (b sN (b sN sN)) Z7))
abbrev qUL:=o b2 pf6
abbrev qUM:=D 6 (c (d qs5 (f (b yC yC) p01)) (b paM (b paM (f yC (b qrC Hp))))) (D 6 (f qUJ (a (a pf6 qUL) (a (W b2 b2) qUL))) (g (d pyO (b sM (b sM sM))) (a qwQ (O 0 dB (W cL FS)))))
abbrev qUN:=D 18 (B 8 (B 6 (c (c qUH Hr) (c Hr Hr)) (j (c qUI (f T8 (d T8 (d ruF (a s3 aG))))) pj4)) (w qUK qUK)) (D 9 qUM qUM)
lemma ruG:Aug 1 10 13 0 31 10 0:=matrix_leaf (by decide)
abbrev qUO:=c uU (n lP qsC)
abbrev qUP:=B 2 ruG (B 1 qUO qUO)
lemma ruH:Aug 1 5 20 0 40 0 3:=matrix_leaf (by decide)
lemma ruI:Aug 1 2 4 0 3 1 1:=matrix_leaf (by decide)
abbrev qUQ:=b qzN fI
abbrev qUR:=i (d sN (b sN (b sN k1))) (b (i fI (F 2 aT (O 2 ruI Pm))) (a qUQ qUQ))
abbrev qUS:=m qUR qUR
abbrev qUT:=T 1 c5 dY
abbrev qUU:=u qpF (s qUT qUT)
abbrev qUV:=a M2 X7
abbrev qUW:=b yD yD
abbrev qUX:=b (m qUU qUU) (c (f qh4 qUV) (f (d yC qUW) qUV))
abbrev qUY:=w qUX qUX
lemma sO:Aug 1 5 27 0 27 0 4:=matrix_leaf (by decide)
abbrev qUZ:=b sO sO
lemma ruJ:Aug 1 3 27 0 39 14 0:=matrix_leaf (by decide)
lemma qU0:Aug 1 3 14 0 28 0 1:=matrix_leaf (by decide)
abbrev qU1:=f p3O (d ruJ (a (f pcY pdC) (b qU0 qU0)))
abbrev qU2:=D 6 (f (l qUZ qU1) (d sO (b sO (b sO zP)))) (l pj4 pj4)
abbrev qU3:=D 9 qU2 qU2
abbrev pj5:=a (f E1 (d yD qUW)) (a (n bA QC) GI)
abbrev qU4:=b (c (a (e c5 dY) (d eP eP)) (a ZF ZF)) pj5
abbrev qU5:=Y 5 0 0 (U (V eC)) (U FS)
abbrev pj6:=f (e (d (a pV1 PI) (b sO qUZ)) (a (e qU5 (o tT qU5)) (d pBZ (b RQ RQ)))) (d pj5 pj5)
abbrev qU6:=w (m (t qU4 qU4) pj6) (m pj6 pj6)
abbrev qU7:=B 8 qU6 qU6
lemma ruK:Aug 1 10 27 0 54 0 8:=matrix_leaf (by decide)
abbrev qU8:=l zP qU1
abbrev qU9:=B 6 (B 9 (c zP zP) (B 9 ruK (r (i xX (e i9 i9)) (g qB6 E4)))) (j qU8 qU8)
lemma qVA:Aug 1 5 54 0 165 21 0:=matrix_leaf (by decide)
abbrev qVB:=j paG (i Ex pC1)
lemma ruL:Aug 1 2 54 0 36 36 0:=matrix_leaf (by decide)
abbrev qVC:=d ruL (a (a QE dR) (z dR dR))
lemma ruM:Aug 1 4 54 0 54 0 3:=matrix_leaf (by decide)
abbrev qVD:=c (d qVC qVC) (f (b Hs Hs) (f Hs (b ruM (c jP jP))))
abbrev qVE:=e hL jF
lemma qVF:Aug 1 4 13 0 26 0 2:=matrix_leaf (by decide)
abbrev qVG:=c ZE (d g0 g0)
abbrev qVH:=f qi1 qAT
abbrev qVI:=h qVH qVH
lemma qVJ:Aug 1 5 27 0 60 15 0:=matrix_leaf (by decide)
abbrev qVK:=z jH jH
abbrev pj7:=c qVK qVK
abbrev qVL:=c (a (f i7 pSN) (a pdH pdH)) (b qVJ (a n4 w9))
abbrev qVM:=b (A 9 (h pj7 pj7) (F 9 pj7 (r Ab (j Ab Ab)))) qVL
lemma qVN:Aug 1 10 13 0 65 0 5:=matrix_leaf (by decide)
abbrev qVO:=c pe5 p8J
abbrev qVP:=C 15 (D 9 (B 6 (a (c gX (f c1 (c gX gX))) (h qVI qVI)) (j (d ZE Rf) (l qVJ qUH))) qVM) (D 9 (b (A 6 (b qVN qVN) (v qVO qVO)) qVL) qVM)
abbrev Jt:=k Hk (g Sm (e pRY i9))
abbrev pj8:=G 3 uT Dj
abbrev qVQ:=s pcA pcA
abbrev qVR:=a sG iX
abbrev qVS:=h (o (f CO hP) (X 15 0 0 (V kP) h1)) (c h8 h8)
lemma ruN:Aug 1 7 21 0 42 15 0:=matrix_leaf (by decide)
abbrev qVT:=f Iy (c m2 m2)
lemma ruO:Aug 1 2 22 0 12 16 0:=matrix_leaf (by decide)
lemma pj9:Aug 1 2 22 1 21 0 0:=matrix_leaf (by decide)
abbrev qVU:=n qwW qiX
abbrev qVV:=g (b ruN qVT) (u (t ruO (d pj9 pd0)) (e qVU qVU))
lemma qVW:Aug 1 6 21 0 84 7 0:=matrix_leaf (by decide)
lemma qVX:Aug 1 6 11 0 36 5 0:=matrix_leaf (by decide)
abbrev pkA:=g qv3 qVR
abbrev pkB:=e aW eY
abbrev qVY:=e pkB (a eY bV)
abbrev pkC:=m qVY qVY
abbrev qVZ:=f A1 dP
abbrev qV0:=d vN cD
lemma ruP:Aug 1 6 13 0 13 0 5:=matrix_leaf (by decide)
lemma ruQ:Aug 1 13 22 0 65 17 0:=matrix_leaf (by decide)
lemma qV1:Aug 1 3 11 1 20 0 0:=matrix_leaf (by decide)
lemma Ju:Aug 1 3 11 0 21 4 0:=matrix_leaf (by decide)
lemma ruR:Aug 1 14 22 0 56 18 0:=matrix_leaf (by decide)
abbrev pkD:=z hW bV
abbrev pkE:=s pkD pkD
abbrev qV2:=F 41 (B 12 (F 9 (C 9 (c Jt (b Hj Hj)) (A 7 (c (u pcY pR9) (a pdY B2)) (F 4 pj8 (m qVQ qVQ)))) (j (j Jt (k Hk Jt)) (c Jt qtB))) (r (g qUE (c (l pdW (c qVR (b IN IN))) (a qVS qVS))) (j qVV qVV))) (B 20 (C 15 (r (a (b qVW qVW) (a fW (b qVX qVX))) (j pkA pkA)) (C 8 (w pkA pkC) (w pkC pkC))) (F 11 (w (g (h (B 2 qGO (F 1 qVZ qVZ)) (f eG o3)) (h (c Ab hX) qN3)) (j (e (b EO RA) (f p3I (a qV0 qV0))) (g (b ruP QI) (k Eu p0W)))) (F 7 (B 4 ruQ (s (c (e rQ rU) (a kO aN)) (a (c (b qV1 Ju) (d d9 d9)) vF))) (B 7 ruR (w (m pkD pkE) (m pkE pkE))))))
lemma ruS:Aug 1 5 11 1 40 0 0:=matrix_leaf (by decide)
lemma qV3:Aug 1 5 21 0 63 0 2:=matrix_leaf (by decide)
abbrev Aq:=d hC jZ
abbrev qV4:=b qV3 Aq
abbrev qV5:=a Ag (a dB dB)
abbrev qV6:=E 1 BX Cx
lemma qV7:Aug 1 5 43 0 135 16 0:=matrix_leaf (by decide)
abbrev pkF:=i (a (e (h h0 h0) (b ruS (a (X 20 0 0 (V xL) pSB) Tj))) qV4) (b (i qV5 (i qGG (e qV6 qV6))) (b qV7 qV7))
lemma qV8:Aug 1 5 10 0 10 8 0:=matrix_leaf (by decide)
abbrev qV9:=Z 12 0 0 (V (U dX)) (U (V (U dX)))
abbrev qWA:=a (f (n Jo qG1) (b qV8 (f V0 (o CU (h qV9 qV9))))) (f Bv (d kQ kQ))
abbrev qWB:=n Ym (h yG yG)
lemma pkG:Aug 1 7 43 0 84 31 0:=matrix_leaf (by decide)
abbrev qWC:=i (e qWA qWA) (b (i qVT (e qWB qWB)) (b pkG (b pkG pkG)))
abbrev pkH:=w qWC qWC
abbrev qWD:=C 16 (C 8 (E 6 pkF (q pkF pkF)) pkH) (C 8 pkH pkH)
abbrev qWE:=B 33 qWD qWD
abbrev pkI:=a (n E5 u5) pE
abbrev pkJ:=d Ay C7
abbrev qWF:=a pkJ u5
abbrev pkK:=g (e pkI pkI) (i pkI (e qWF qWF))
abbrev pkL:=D 5 pkK pkK
abbrev pkM:=C 20 (E 10 pkK pkL) (C 10 pkL pkL)
abbrev qWG:=B 35 pkM pkM
abbrev pkN:=d rZ hC
abbrev qWH:=f IA pkN
lemma ruT:Aug 1 5 21 0 42 0 3:=matrix_leaf (by decide)
abbrev qWI:=q rZ IA
abbrev qWJ:=v (c qWH (f z6 m3)) (j (b ruT r9) (k jZ qWI))
lemma ruU:Aug 1 6 21 0 36 15 0:=matrix_leaf (by decide)
lemma pkO:Aug 1 5 11 0 44 0 1:=matrix_leaf (by decide)
abbrev qWK:=b pkO (b pkO pkO)
abbrev pkP:=a (b qV8 C0) qWK
abbrev qWL:=g IV qJ0
abbrev qWM:=j pkP qWL
lemma qWN:Aug 1 5 43 0 80 27 0:=matrix_leaf (by decide)
abbrev Ar:=e aW HA
abbrev pkQ:=d (x qWN (k (e Ar H7) (g qBZ (a AD kX)))) (b qWN qwC)
lemma ruV:Aug 1 6 22 0 54 13 0:=matrix_leaf (by decide)
abbrev qWO:=a qKJ NT
abbrev qWP:=g (c pkN pkN) (l ruV qWO)
abbrev pkR:=B 70 (A 21 (A 9 (B 6 qWJ qWJ) (r (d (l ruU (b (u d0 qIW) (c Ad Ad))) (d pkP pkP)) (l qWM qWM))) (C 11 (D 5 pkQ pkQ) (D 6 pkQ (q qWP qWP)))) qWG
abbrev ruW:=D 573 (F 285 (D 139 (D 70 qUG qUG) (F 69 (L 35 qUN qUN) (B 36 (B 16 (F 8 (F 5 (F 2 qUP qUP) (c (D 5 (a Ix Ix) (x ruH (D 5 peU (e (i Xo Xo) (t qHI sK))))) (a pc0 pc0))) (w qUS qUS)) (F 8 qUY qUY)) (F 18 qU3 qU3)))) (B 253 (B 16 qU7 qU7) (B 148 (C 60 (C 15 (A 15 qU9 qU9) (B 9 (b (r (b qVA qVA) (g qVB qVB)) qVD) (b (r (e (t qVE qVE) (e (b qVF qVF) Up)) (g qVG qVG)) qVD))) (A 30 qVP qVP)) (B 74 qV2 qV2)))) (B 441 (B 66 qWE qWE) (C 224 (D 112 (B 70 pkM qWG) pkR) (D 112 pkR pkR)))
abbrev qWQ:=n px9 uN
abbrev pkS:=e qWQ qWQ
abbrev qWR:=A 5 (i pkS pkS) (g pkS qSS)
lemma pkT:Aug 1 11 81 0 693 18 0:=matrix_leaf (by decide)
abbrev pkU:=c (C 9 qWR qWR) (b pkT (b pkT pkT))
lemma pkV:Aug 1 2 81 0 36 63 0:=matrix_leaf (by decide)
abbrev qWS:=t sL sL
abbrev pkW:=u sL qWS
abbrev qWT:=g (c (e Jd Ai) (a (a fJ fJ) hB)) pkW
abbrev qWU:=E 6 pkV (E 6 pkV (E 6 pkV qWT))
lemma qWV:Aug 1 6 81 0 378 18 0:=matrix_leaf (by decide)
abbrev As:=r qWU (r (b qWV qWV) qWT)
abbrev qWW:=b Ju Ju
abbrev pkX:=e (a Jq Jq) (e Jq (e (n jD f2) (f qV1 (d Ju qWW))))
lemma qWX:Aug 1 3 40 0 78 14 0:=matrix_leaf (by decide)
lemma qWY:Aug 1 6 40 0 156 14 0:=matrix_leaf (by decide)
abbrev pkY:=a (d qTT (b Jp Jp)) (b (f q4 (a rR rR)) (c Jm Jm))
lemma qWZ:Aug 1 6 41 0 192 9 0:=matrix_leaf (by decide)
lemma qW0:Aug 1 12 41 0 264 19 0:=matrix_leaf (by decide)
abbrev qW1:=b qW0 qW0
abbrev qW2:=r (l qWU (u pkX (t pkX pkX))) (g (b (c (c (e ph1 jY) (b qWX qWX)) (b qWY qWY)) (f pkY (d pkY pkY))) (b (c pkW (b qWZ qWZ)) (b qW1 qW1)))
abbrev qW3:=B 27 pkU (B 15 As qW2)
abbrev qW4:=B 12 As As
abbrev pkZ:=B 24 qW4 qW4
abbrev qW5:=B 48 pkZ pkZ
lemma ruX:Aug 1 3 20 0 0 0 3:=matrix_leaf (by decide)
lemma ruY:Aug 1 3 20 0 0 20 0:=matrix_leaf (by decide)
abbrev Jv:=b ruX ruY
abbrev pk0:=i (a qSU Jv) (e ph0 jS)
abbrev qW6:=a (b pdN pdN) FW
lemma qW7:Aug 1 6 20 0 90 5 0:=matrix_leaf (by decide)
lemma qW8:Aug 1 6 41 0 162 14 0:=matrix_leaf (by decide)
abbrev qW9:=a (a qW6 (b qW7 qW7)) (b qW8 qW8)
lemma qXA:Aug 1 10 40 0 270 13 0:=matrix_leaf (by decide)
lemma qXB:Aug 1 5 40 0 135 13 0:=matrix_leaf (by decide)
lemma qXC:Aug 1 6 10 0 40 0 2:=matrix_leaf (by decide)
abbrev pk1:=c Ij (b qXC qXC)
lemma qXD:Aug 1 10 10 0 70 0 3:=matrix_leaf (by decide)
lemma ruZ:Aug 1 2 20 0 13 14 0:=matrix_leaf (by decide)
abbrev qXE:=E 1 ruZ (a (a wX lJ) eI)
lemma ru0:Aug 1 4 5 1 9 1 0:=matrix_leaf (by decide)
lemma qXF:Aug 1 7 10 0 50 0 2:=matrix_leaf (by decide)
abbrev qXG:=C 12 As As
abbrev qXH:=B 24 qXG qXG
abbrev Jw:=B 48 qW2 pkZ
abbrev pk2:=i (a jY hB) (e jY jS)
abbrev qXI:=e (a m4 fL) sL
abbrev pk3:=w pk2 (m qXI qXI)
abbrev Jx:=C 14 (C 7 (j pk2 pk2) pk3) (C 7 pk3 pk3)
abbrev qXJ:=B 27 Jx Jx
lemma hD:Aug 1 27 81 0 486 63 0:=matrix_leaf (by decide)
abbrev qXK:=C 126 (B 27 (B 81 qXJ (B 54 Jx qXJ)) (B 27 (b hD (b hD hD)) (B 27 hD (B 27 hD (B 27 hD (B 27 hD (B 27 hD (B 27 hD Jx)))))))) (D 63 Jw Jw)
abbrev ru1:=F 576 (D 273 (B 192 (C 45 qW3 qW3) (C 96 qW5 qW5)) (B 126 (B 96 (B 36 (r (r (c pk0 qW9) (r qW9 (j pk0 pk0))) (g (j (b qXA qXA) (j (b qXB qXB) (c (e qQW ph0) (a (a aA A7) Jv)))) (F 2 (F 1 (h pk1 (b qXD qXD)) (c qXE (a (o cP P4) qB9))) (s (e pk1 (h (Z 2 1 0 (E 1 C6 (b ru0 nL)) (V cL)) (o aL GZ))) (G 1 (h Ij (b qXF qXF)) (F 1 qNJ (h (o qxN h1) iW))))))) (C 18 pkU pkU)) (B 48 qXH qXH)) (C 63 Jw Jw))) (B 288 qXK qXK)
abbrev qXL:=d jZ jZ
abbrev qXM:=f hC qXL
lemma ru2:Aug 1 5 41 0 95 22 0:=matrix_leaf (by decide)
abbrev qXN:=G 5 bX M7
abbrev pk4:=x ru2 (a (A 5 l6 qXN) qwB)
lemma ru3:Aug 1 3 41 0 57 22 0:=matrix_leaf (by decide)
abbrev qXO:=g gS qxB
abbrev qXP:=q ru3 qXO
abbrev Jy:=A 21 (n (c qXM (f jZ qXM)) (h (f jZ qXL) (c Aq (f hC Aq)))) (C 11 (C 5 pk4 pk4) (r pk4 (q qXP qXP)))
abbrev pk5:=B 21 Jy Jy
lemma j0:Aug 1 21 81 0 924 37 0:=matrix_leaf (by decide)
abbrev qXQ:=B 21 j0 Jy
abbrev qXR:=B 21 j0 (B 21 j0 qXQ)
abbrev qXS:=n (Z 1 0 1 (V (U CU)) (U (V (U E5)))) (d fC (d bJ bJ))
abbrev pk6:=e qXS qXS
lemma ru4:Aug 1 3 81 0 132 37 0:=matrix_leaf (by decide)
abbrev qXT:=a Aa Jl
lemma ru5:Aug 1 3 41 0 18 35 0:=matrix_leaf (by decide)
abbrev pk7:=g (a z8 z8) pjE
abbrev qXU:=k ru4 (g (a qXT qXT) (l ru5 pk7))
abbrev pk8:=r (A 5 (i pk6 pk6) (g pk6 (d rT m3))) (q qXU qXU)
abbrev qXV:=D 30 pk8 (B 15 pk8 pk8)
abbrev qXW:=B 21 j0 (B 21 j0 qXR)
abbrev qXX:=l (c w1 (c DY DY)) (v (b DA (b DA DA)) (n TN (c iK iK)))
abbrev qXY:=l qXX qXX
abbrev qXZ:=L 6 qXY qXY
lemma qX0:Aug 1 15 41 0 150 31 0:=matrix_leaf (by decide)
abbrev qX1:=k fB qO
lemma ru6:Aug 1 5 15 0 20 11 0:=matrix_leaf (by decide)
abbrev pk9:=b ru6 (a wF l6)
lemma qX2:Aug 1 7 41 0 70 31 0:=matrix_leaf (by decide)
abbrev qX3:=e Ah d0
lemma ru7:Aug 1 4 41 0 40 31 0:=matrix_leaf (by decide)
abbrev qX4:=e fL d0
abbrev qX5:=B 2 ru7 (s qX4 qX4)
abbrev qX6:=D 2 qX5 qX5
abbrev qX7:=A 24 (A 12 qXZ qXZ) (B 15 (B 9 (b qX0 qX0) (A 6 (h (c qX1 pk9) (c pk9 pk9)) (v (c qX1 qdZ) (j (f l8 (d fB fB)) qd2)))) (C 8 (b (B 7 qX2 (w (i Ai HN) (m qX3 qX3))) (b qX2 (a (a hS qqL) qxM))) (D 4 qX6 qX6)))
abbrev qX8:=B 159 (C 90 (B 21 pk5 qXR) (D 45 qXV qXV)) (C 96 (B 21 pk5 (B 21 j0 qXW)) (D 48 qX7 qX7))
abbrev plA:=B 21 Jy qXQ
abbrev plB:=b j0 j0
abbrev qX9:=B 21 (b plB plB) (B 21 plB qXW)
lemma qYA:Aug 1 11 39 0 195 0 6:=matrix_leaf (by decide)
abbrev qYB:=b t0 LJ
abbrev qYC:=F 5 Jf (x IU (h qEW lT))
abbrev qYD:=s ON ON
lemma plC:Aug 1 11 21 0 105 0 6:=matrix_leaf (by decide)
abbrev qYE:=b (G 4 pfJ (F 2 qYD qYD)) (b plC (b plC plC))
abbrev plD:=A 14 (B 13 qYA (B 13 qYA (A 10 (h (l fK pfJ) (c qYB qYB)) (F 5 qYC qYC)))) (A 7 qYE qYE)
lemma ru8:Aug 1 2 81 0 74 44 0:=matrix_leaf (by decide)
lemma qYF:Aug 1 8 81 0 352 37 0:=matrix_leaf (by decide)
abbrev qYG:=c (u ru8 (e (a piY r6) (e r6 pkB))) (b qYF qYF)
abbrev plE:=B 2 qYG qYG
lemma plF:Aug 1 7 81 0 259 44 0:=matrix_leaf (by decide)
abbrev qYH:=b plF plF
abbrev qYI:=b qYH qYH
abbrev qYJ:=f (B 7 plF (A 7 (a FK FK) (A 7 FK (a qTP qf4)))) (d qYI qYI)
abbrev qYK:=D 54 plE (B 27 plD plD)
abbrev qYL:=C 116 (C 14 (D 8 plD (B 4 plE plE)) (D 7 qYJ qYJ)) (C 58 qYK qYK)
lemma rwT:Aug 81 85 163 3432 0 0 0:=H 2295 ruW (D 1164 ru1 (F 540 (D 312 qX8 qX8) (B 330 (C 105 (D 21 (B 42 pk5 plA) qX9) (D 21 (B 42 plA plA) qX9)) (B 165 qYL qYL))))
lemma ru9:Aug 1 3 41 0 36 29 0:=matrix_leaf (by decide)
abbrev qYM:=i qSV qIO
lemma plG:Aug 1 5 41 0 145 12 0:=matrix_leaf (by decide)
lemma qYN:Aug 1 10 41 0 210 20 0:=matrix_leaf (by decide)
lemma rvA:Aug 1 3 11 0 12 7 0:=matrix_leaf (by decide)
abbrev qYO:=g gV mJ
lemma qYP:Aug 1 3 21 0 12 17 0:=matrix_leaf (by decide)
lemma rvB:Aug 1 4 21 0 40 11 0:=matrix_leaf (by decide)
abbrev qYQ:=x qYN (g (i (h Iu Iu) qHK) (c (g (a rC rC) (k rvA qYO)) (f qYP (b rvB (d N9 N9)))))
lemma Jz:Aug 1 5 41 0 105 20 0:=matrix_leaf (by decide)
lemma rvC:Aug 1 5 41 0 20 37 0:=matrix_leaf (by decide)
abbrev qYR:=E 5 (b Jz Jz) (x rvC (b (j (e piY (e aW hW)) (g Jv pjE)) (a phL qw6)))
lemma qYS:Aug 1 2 11 0 18 2 0:=matrix_leaf (by decide)
abbrev qYT:=a g3 (d qYS qYS)
abbrev qYU:=f qYT Ad
abbrev qYV:=c (q qHT (q qSX KQ)) (b qYU qYU)
abbrev qYW:=q (l (c qWH Aq) qYV) (l (n (h dC pd3) (c Bt LO)) qYV)
abbrev plH:=b sE sE
abbrev qYX:=d (g Ix (G 2 Xx (u e8 qgE))) plH
abbrev qYY:=b Bv ptS
abbrev qYZ:=A 18 (D 10 (x (c (k ru9 (d qYM (a hB eR))) (b plG (b plG plG))) qYQ) (D 5 qYR qYR)) (A 9 qYW (q (q qYX qYX) (b (a (h p6C (h rC rC)) (c qYY qYY)) (c plH plH))))
lemma plI:Aug 1 20 21 0 210 0 10:=matrix_leaf (by decide)
abbrev qY0:=h b7 b7
lemma qY1:Aug 1 6 7 0 35 0 1:=matrix_leaf (by decide)
abbrev JA:=G 1 (h qY0 qY0) (F 1 AM (n psM (b qY1 qY1)))
abbrev qY2:=j (e cT cT) qR8
lemma qY3:Aug 1 5 20 0 65 7 0:=matrix_leaf (by decide)
abbrev qY4:=a Go cK
lemma qY5:Aug 1 7 20 0 91 7 0:=matrix_leaf (by decide)
abbrev qY6:=F 2 (c qY2 (b qY3 qY3)) (c (e qY4 qY4) (b qY5 qY5))
abbrev JB:=c m1 (c Im Im)
lemma rvD:Aug 1 10 20 0 90 11 0:=matrix_leaf (by decide)
lemma plJ:Aug 1 7 10 0 35 5 0:=matrix_leaf (by decide)
abbrev qY7:=h rR (b plJ plJ)
lemma rvE:Aug 1 11 20 0 120 0 5:=matrix_leaf (by decide)
lemma qY8:Aug 1 6 10 0 36 4 0:=matrix_leaf (by decide)
lemma rvF:Aug 1 7 21 0 36 16 0:=matrix_leaf (by decide)
abbrev qY9:=a (h Ym wD) (h wD wD)
abbrev plK:=B 2 rvF (B 1 qY9 qY9)
lemma plL:Aug 1 3 21 0 48 5 0:=matrix_leaf (by decide)
abbrev qZA:=F 5 (D 2 plK plK) (q plK (d (k (d plL (b plL plL)) qIB) (b Ao qTF)))
abbrev qZB:=h fI fI
lemma rvG:Aug 1 3 21 0 33 10 0:=matrix_leaf (by decide)
lemma plM:Aug 1 3 21 0 9 18 0:=matrix_leaf (by decide)
abbrev qZC:=a fJ aN
abbrev qZD:=b plM qZC
abbrev qZE:=f rvG qZD
abbrev qZF:=q (i (b qZB qZB) (o (t i3 i3) (f X9 (d Oy Oy)))) (d (g (h hU hU) (n (k u6 CW) uB)) (d qZE qZE))
lemma qZG:Aug 1 8 21 0 104 8 0:=matrix_leaf (by decide)
abbrev qZH:=b qZG qZG
abbrev qZI:=l (c (E 1 pg1 Ar) qZH) (k (d qV3 qV4) (d qMG (f HF (f HF jZ))))
abbrev qZJ:=D 4 qZI qZI
abbrev JC:=z d0 aR
abbrev qZK:=t JC JC
abbrev qZL:=A 5 (c (k (e IX d0) qYM) (a phL rX)) (j qZK (u JC qZK))
abbrev qZM:=e jS jS
abbrev plN:=i (e hB mW) qZM
abbrev qZN:=a IV IV
abbrev qZO:=g qHW qxV
lemma plO:Aug 1 7 83 0 133 64 0:=matrix_leaf (by decide)
abbrev plP:=e a6 hW
abbrev qZP:=e (e fL plP) JC
abbrev qZQ:=b plO plO
abbrev qZR:=b qZQ qZQ
abbrev qZS:=C 7 (B 25 qZL (B 15 qZL (C 9 (q plN plN) (A 6 (g qZN qWL) (g qHY qZO))))) (f (B 7 plO (w plN (m qZP qZP))) (d qZR qZR))
lemma rvH:Aug 1 2 42 0 42 21 0:=matrix_leaf (by decide)
lemma qZT:Aug 1 2 42 0 42 0 1:=matrix_leaf (by decide)
abbrev qZU:=d qZT qZT
abbrev qZV:=f rvH qZU
abbrev plQ:=d (a (e aQ (a qQM aZ)) qZC) (b qHA qZV)
lemma JD:Aug 1 5 42 0 105 21 0:=matrix_leaf (by decide)
lemma rvI:Aug 1 2 42 0 0 42 0:=matrix_leaf (by decide)
lemma rvJ:Aug 1 2 42 0 0 0 2:=matrix_leaf (by decide)
abbrev JE:=b JD (f rvI (f rvJ Is))
abbrev qZW:=d sD qHC
abbrev qZX:=c qZW JE
lemma rvK:Aug 1 4 42 0 126 0 1:=matrix_leaf (by decide)
abbrev JF:=a piN pfH
abbrev qZY:=j qZX (j JE (f sD (b rvK (d JF JF))))
abbrev qZZ:=z aR aR
lemma qZ0:Aug 1 10 21 0 150 6 0:=matrix_leaf (by decide)
abbrev qZ1:=b qZ0 qZ0
abbrev qZ2:=j sE HH
abbrev qZ3:=j (c sE sE) qZ2
abbrev qZ4:=A 6 (G 3 (c qHQ qZ1) (v qZ1 qZ2)) (g qZ3 qZ3)
abbrev qZ5:=C 12 qZ4 qZ4
lemma qZ6:Aug 1 20 39 0 520 13 0:=matrix_leaf (by decide)
abbrev qZ7:=e cT eY
abbrev qZ8:=c qZ7 H8
abbrev qZ9:=m qZ8 qZ8
abbrev q0A:=F 7 (w (c (u piN qZ7) pe0) qZ9) (j qZ9 (c (k r8 qF4) pe0))
lemma q0B:Aug 1 21 39 0 546 13 0:=matrix_leaf (by decide)
abbrev At:=A 13 (F 13 (b qZ6 qZ6) q0A) (h q0A (b q0B q0B))
lemma rvL:Aug 1 3 83 0 15 78 0:=matrix_leaf (by decide)
lemma rvM:Aug 1 3 10 0 3 9 0:=matrix_leaf (by decide)
abbrev q0C:=a (a h5 V6) pbK
lemma rvN:Aug 1 3 83 0 126 41 0:=matrix_leaf (by decide)
lemma rvO:Aug 1 3 83 0 42 69 0:=matrix_leaf (by decide)
abbrev plR:=e aA m8
abbrev q0D:=e Jv plR
abbrev plS:=i q0D (e pfI pfI)
abbrev plT:=k rvN (l rvO plS)
abbrev q0E:=E 6 plT (q plT plT)
lemma plU:Aug 1 7 83 0 98 69 0:=matrix_leaf (by decide)
abbrev q0F:=b plU plU
abbrev q0G:=b plU (b q0F q0F)
abbrev plV:=e pjU plP
abbrev q0H:=t plV plV
abbrev q0I:=A 5 (j q0H (u plV q0H)) (c (k (e m5 m5) (e (i aA rQ) plR)) qwA)
abbrev q0J:=B 25 q0I (B 15 q0I (C 9 (q plS plS) (A 6 (g qZN (g It (G 3 qNP Yl))) (g qZO (g It qHX)))))
lemma rvP:Aug 1 39 83 0 1638 41 0:=matrix_leaf (by decide)
abbrev q0K:=B 26 rvP At
lemma q0L:Aug 1 19 83 0 798 41 0:=matrix_leaf (by decide)
lemma plW:Aug 1 2 41 0 22 30 0:=matrix_leaf (by decide)
abbrev JG:=e a6 HA
lemma q0M:Aug 1 4 42 0 48 30 0:=matrix_leaf (by decide)
lemma rvQ:Aug 1 2 42 0 30 27 0:=matrix_leaf (by decide)
abbrev plX:=g (B 2 (a (f FG (a eI eI)) qV5) (u plW (u plW (u plW (e Ah JG))))) (q q0M (l q0M (d (e (i aA pa1) Ip) (f rvQ (a rV rV)))))
lemma q0N:Aug 1 5 83 0 210 41 0:=matrix_leaf (by decide)
abbrev q0O:=E 5 q0N (D 5 q0N plX)
abbrev q0P:=D 5 q0O q0O
abbrev q0Q:=C 20 (B 19 q0L (B 19 q0L (C 10 q0E (C 5 plX plX)))) (C 10 q0P q0P)
abbrev q0R:=B 26 At At
lemma rvR:Aug 1 4 41 0 84 20 0:=matrix_leaf (by decide)
abbrev q0S:=a phG phG
abbrev q0T:=b VX Wh
abbrev q0U:=e q0T pp5
abbrev plY:=i (b q0S q0S) (t q0U q0U)
abbrev q0V:=u rvR plY
lemma plZ:Aug 1 10 41 0 120 29 0:=matrix_leaf (by decide)
abbrev q0W:=x qYN qYQ
abbrev pl0:=D 5 q0W q0W
lemma q0X:Aug 1 4 21 0 42 0 2:=matrix_leaf (by decide)
lemma rvS:Aug 1 2 21 1 20 0 0:=matrix_leaf (by decide)
abbrev q0Y:=f rvS m1
abbrev q0Z:=t q0Y q0Y
abbrev q00:=m (b r9 r9) (D 2 (b q0X q0X) q0Z)
lemma q01:Aug 1 2 42 1 41 0 0:=matrix_leaf (by decide)
abbrev q02:=t q01 q01
lemma rvT:Aug 1 3 21 0 30 11 0:=matrix_leaf (by decide)
abbrev q03:=a (q rvT KQ) qZD
lemma Au:Aug 1 10 21 0 105 0 5:=matrix_leaf (by decide)
abbrev JH:=d (x Au (x Au (j q0Z (g (h jV jV) (v jV (l kV NX)))))) (b Au (b JB JB))
abbrev q04:=D 5 JH JH
abbrev JI:=B 78 (B 78 q0K (B 52 At q0R)) (A 39 (C 20 (D 10 (x (m q0V q0V) (x plZ (x plZ (x plZ (j qWS pkW))))) pl0) (D 10 pl0 pl0)) (C 20 (D 10 (x (i q00 q00) (l (m (a r9 r9) (c q02 (a hC hC))) (c (k Is q03) (b JD (b JD JD))))) (A 5 JH JH)) (A 10 q04 q04)))
abbrev q05:=n pLV jV
abbrev pl1:=d (x Jz (g (e q05 q05) (k plM (q plM qWI)))) (b Jz (a (a Jf Jf) (a (b Iz q7) qi2)))
abbrev pl2:=D 5 pl1 pl1
abbrev q06:=e q0T (e fZ DN)
abbrev q07:=m (b sF sF) (t q06 q06)
lemma q08:Aug 1 4 42 0 84 21 0:=matrix_leaf (by decide)
abbrev JJ:=B 2 (b (c qH6 (f qYT (a c6 tX))) (b Au Au)) (B 1 JA JA)
abbrev q09:=C 5 JJ JJ
abbrev q1A:=B 182 (B 91 (A 39 (C 20 (C 10 (D 5 (m plY plY) pl1) pl2) (C 10 pl2 pl2)) (C 20 (C 10 (D 5 (i q07 q07) (l (m (b q08 q08) (m qZU q02)) (c (k qHB q03) (b rW (c JF JF))))) (A 5 JJ JJ)) (A 10 q09 q09))) (B 39 q0R q0Q)) JI
abbrev rvU:=F 715 (D 351 (B 182 (B 65 (B 91 At (C 70 (c (B 9 (E 9 (l rvL (g (a qPS qwL) (a (g aQ sG) HT))) (A 9 (a (a (f rvM (n bA GH)) It) (b Ao qR1)) (E 6 (e (i aQ rQ) qxQ) (g q0C q0C)))) q0E) (d q0G q0G)) (C 35 q0J q0J))) (B 39 q0K q0Q)) JI) q1A) (D 364 q1A (B 182 JI JI))
abbrev JK:=e pjD (a JG aR)
abbrev JL:=k JK (i (e hB plR) (e Ip Ip))
abbrev q1B:=C 5 (D 2 JK JK) JL
lemma rvV:Aug 1 3 83 0 147 34 0:=matrix_leaf (by decide)
lemma rvW:Aug 1 3 83 0 21 76 0:=matrix_leaf (by decide)
abbrev q1C:=a sB aN
abbrev q1D:=i (a (a sB aQ) zV) (e q1C q1C)
lemma pl3:Aug 1 5 83 0 170 49 0:=matrix_leaf (by decide)
lemma JM:Aug 1 2 83 0 50 58 0:=matrix_leaf (by decide)
abbrev q1E:=u JM (u JM (u JM (u JM JK)))
lemma JN:Aug 1 5 83 0 125 58 0:=matrix_leaf (by decide)
abbrev q1F:=D 9 (l q1B (c (k rvV (l rvW q1D)) (b pl3 (b pl3 pl3)))) (D 5 (B 2 q1E q1E) (D 5 JN (x JN (x JN (x JN JL)))))
abbrev q1G:=D 21 q1F q1F
abbrev q1H:=D 42 q1G q1G
abbrev q1I:=C 84 q1H q1H
abbrev q1J:=b PD (b PD wF)
abbrev q1K:=b hS hS
abbrev q1L:=d (f p8M q8) qKE
abbrev pl4:=O 5 (W (f pjB (h q1J q1J)) (f plJ (d q1K q1K))) (L 5 (c q1L q1L) (d (x IU (x IU (E 5 rR (g (t b8 b8) mJ)))) (d Bx Bx)))
lemma pl5:Aug 1 5 11 0 20 7 0:=matrix_leaf (by decide)
abbrev m6:=b pl5 n4
abbrev q1M:=n Jo xO
abbrev q1N:=A 10 (L 5 pl4 pl4) (O 5 pl4 (q (F 2 (f n4 (f pl5 (d m6 m6))) (b (s q1M q1M) (c m6 m6))) (d (a (b qlE Mx) qwO) (b pjN pjN))))
abbrev q1O:=D 20 q1N q1N
lemma rvX:Aug 1 2 21 0 6 18 0:=matrix_leaf (by decide)
abbrev q1P:=G 3 cZ Dj
abbrev q1Q:=k rvX (g (b pdM pdM) q1P)
abbrev pl6:=r (e (t m5 m5) (e Wi (a pdX wR))) (g q1Q q1Q)
lemma rvY:Aug 1 5 42 0 55 31 0:=matrix_leaf (by decide)
lemma q1R:Aug 1 4 42 0 120 12 0:=matrix_leaf (by decide)
abbrev q1S:=m (x rvY (b (j (e JG JG) qIP) (a rX (a AM lL)))) (b (c (e d0 d0) (b q1R q1R)) (a (a Vr (h FD FD)) (f z6 Aq)))
abbrev q1T:=D 14 (B 18 (B 9 pl6 pl6) (B 9 pl6 (r qZW (E 6 qZV (q sD sD))))) (B 7 q1S q1S)
abbrev q1U:=D 50 q1T q1T
lemma q1V:Aug 1 6 22 0 60 12 0:=matrix_leaf (by decide)
abbrev q1W:=k (a (b pjQ pjQ) (d kU kU)) (l q1V (l q1V (a (n (k bN e2) hZ) CV)))
lemma pl7:Aug 1 20 22 0 220 11 0:=matrix_leaf (by decide)
lemma q1X:Aug 1 10 10 0 60 0 4:=matrix_leaf (by decide)
lemma rvZ:Aug 1 5 20 0 20 16 0:=matrix_leaf (by decide)
abbrev q1Y:=h (n wY dB) (h cZ cZ)
lemma rv0:Aug 1 10 11 0 55 0 5:=matrix_leaf (by decide)
abbrev q1Z:=b rv0 (c eS (c A4 A4))
abbrev q10:=B 2 (E 5 qO4 (d (x rvZ qY2) (a peV peV))) (b (F 1 q1Y q1Y) (h q1Z q1Z))
abbrev q11:=o h0 phX
abbrev q12:=b cZ cZ
lemma q13:Aug 1 6 10 0 24 6 0:=matrix_leaf (by decide)
abbrev q14:=L 3 (W q11 q11) (q (h q12 q12) (l (b q13 q13) (h Yk r0)))
abbrev q15:=n Q6 xO
lemma rv1:Aug 1 3 22 0 12 18 0:=matrix_leaf (by decide)
abbrev q16:=d t0 (o qL4 pXC)
lemma q17:Aug 1 4 10 0 32 2 0:=matrix_leaf (by decide)
abbrev q18:=F 1 jO (f cT (b q17 q17))
lemma rv2:Aug 1 3 22 0 21 15 0:=matrix_leaf (by decide)
abbrev q19:=b mZ mZ
abbrev q2A:=d (l mZ (l mZ (c qIE m6))) (b mZ (b q19 q19))
lemma q2B:Aug 1 4 11 0 44 0 0:=matrix_leaf (by decide)
abbrev q2C:=a kQ kQ
abbrev q2D:=b Kh (b AH AH)
abbrev q2E:=f (n Yn zU) q2D
abbrev q2F:=c (u pg1 (i (a hP hP) (i hP (e hE hE)))) qZH
lemma rv3:Aug 1 2 21 0 15 14 0:=matrix_leaf (by decide)
lemma q2G:Aug 1 2 10 0 16 2 0:=matrix_leaf (by decide)
abbrev Av:=a (d q2G q2G) eS
abbrev q2H:=k Av pfV
lemma rv4:Aug 1 11 21 0 132 9 0:=matrix_leaf (by decide)
lemma q2I:Aug 1 6 11 0 42 4 0:=matrix_leaf (by decide)
abbrev q2J:=b q2I q2I
lemma pl8:Aug 1 5 11 0 35 4 0:=matrix_leaf (by decide)
abbrev q2K:=b pl8 pl8
lemma JO:Aug 1 10 21 0 30 18 0:=matrix_leaf (by decide)
abbrev q2L:=a jO lL
abbrev q2M:=D 5 (l JO (l JO (c (f IA pb0) (b sA pgS)))) (b (x JO (j (s Ar Ar) (g (h lE lE) pj8))) (b JO (c q2L q2L)))
lemma pl9:Aug 1 5 21 0 65 8 0:=matrix_leaf (by decide)
abbrev q2N:=b pl9 (b pl9 pl9)
lemma rv5:Aug 1 5 10 0 15 7 0:=matrix_leaf (by decide)
abbrev q2O:=b rv5 jO
abbrev pmA:=b qUC fJ
abbrev q2P:=i (h q2O q2O) (h (f (i aU vQ) pmA) (c pmA pmA))
abbrev q2Q:=D 9 (G 3 qHF (W qHE (b fK (b fK (b fK (b fK qjP)))))) (D 4 (f (g (D 2 (n aX (b Pw Pw)) (e pkJ pkJ)) (g h0 (q (b Xw Xw) qgT))) (d q2N q2N)) (B 2 q2P q2P))
abbrev pmB:=a gZ tU
abbrev q2R:=j pmB q2H
lemma rv6:Aug 1 4 21 0 24 15 0:=matrix_leaf (by decide)
abbrev q2S:=g (a sI sI) pg5
abbrev q2T:=e (b (c hW qWW) (b Il (b Il Il))) (t (n (o d7 cE) tI) (n pdG hU))
lemma q2U:Aug 1 3 22 0 33 11 0:=matrix_leaf (by decide)
lemma rv7:Aug 1 3 22 0 27 13 0:=matrix_leaf (by decide)
abbrev q2V:=B 6 (j (b pj1 pj1) (d q2S Iw)) (B 6 (n Aj (c qH7 NH)) (c (A 4 (e y2 y2) (g y2 pbV)) (f qYP (a qO1 qWK))))
abbrev q2W:=c (a oI w0) AH
lemma pmC:Aug 1 6 11 0 18 8 0:=matrix_leaf (by decide)
abbrev q2X:=q (b q2W q2W) (d (l pmC (l pmC (l pmC q1P))) (d Mf Mf))
abbrev q2Y:=g q2X q2X
lemma pmD:Aug 1 7 22 0 63 13 0:=matrix_leaf (by decide)
abbrev q2Z:=b (G 3 (c a6 qML) (c (k d1 pDH) tU)) (c (a Jl (b pGY kD)) (b pmD (b pmD pmD)))
abbrev pmE:=a eY hQ
abbrev q20:=g (c pg8 zS) (u pmE (t pmE pmE))
lemma q21:Aug 1 3 44 0 72 20 0:=matrix_leaf (by decide)
abbrev q22:=c (a (a sG aN) qxS) (b q21 q21)
abbrev q23:=B 39 (A 18 (B 9 (v (l q2R q2R) (j (b pmB pmB) (k (c Av Av) (l rv6 q2S)))) (C 5 (D 2 q2T q2T) (l (c (c (t pj9 pj9) (b q2U q2U)) (b PW PW)) (c (k rv7 (a qYO OT)) (b sJ (b sJ sJ)))))) (F 9 q2V q2V)) (E 27 (A 6 q2Y q2Y) (D 21 (g q2Z q2Z) (E 12 (l q20 q22) (D 9 q22 (B 6 (c (e (e eV eV) qu9) (a HC zS)) q20)))))
abbrev rv8:=D 429 (B 280 q1I (F 200 (F 40 q1O q1O) (F 100 q1U q1U))) (B 261 q1I (F 150 (C 61 (A 25 (B 14 (x (j q1W q1W) (x (b pl7 pl7) (x pl7 (F 5 (h (b q1X q1X) pk1) (c (i (m cT (s cT cT)) qNO) qW6))))) (F 7 q10 q10)) (D 11 (E 8 (g q14 q14) (D 5 (d (q (a q15 q15) (k rv1 (a pg5 pbJ))) (a q16 q16)) (l (e q18 q18) (c (k rv2 (d pg8 HC)) qNL)))) (E 5 (g q2A q2A) (D 2 (b (j (a (a bX qlS) (b q2B q2B)) qWO) (c q2C q2C)) (e q2E q2E))))) (A 30 (B 16 (B 8 (l (F 2 q2F q2F) (h (j (f rv3 (d Av Av)) q2H) (n (h c6 (c phN phN)) NU))) (F 5 (l rv4 (G 3 (b Aj Aj) (h (v (b k0 jV) pGV) (b q2J q2J)))) (G 5 (f m6 q2D) (O 5 (d pl8 (b q2K q2K)) (d (x pl5 qXN) m6))))) (F 8 q2M q2M)) (L 15 q2Q q2Q))) (C 75 q23 q23)))
abbrev q24:=c pk7 (a hB zV)
abbrev pmF:=a pkB aR
abbrev JP:=s pmF pmF
abbrev q25:=m pmF JP
lemma rv9:Aug 1 9 83 0 63 76 0:=matrix_leaf (by decide)
abbrev pmG:=e (e r6 m5) (a m5 N8)
lemma q26:Aug 1 9 83 0 144 67 0:=matrix_leaf (by decide)
lemma q27:Aug 1 3 83 0 129 40 0:=matrix_leaf (by decide)
lemma rwA:Aug 1 6 20 0 0 20 0:=matrix_leaf (by decide)
lemma rwB:Aug 1 6 20 0 0 0 6:=matrix_leaf (by decide)
abbrev q28:=g Pc pj8
lemma pmH:Aug 1 19 83 0 475 58 0:=matrix_leaf (by decide)
abbrev pmI:=B 19 pmH (B 19 pmH (B 19 pmH (C 10 q1B (C 5 JL JL))))
lemma rwC:Aug 1 18 83 0 450 58 0:=matrix_leaf (by decide)
lemma q29:Aug 1 3 83 0 156 31 0:=matrix_leaf (by decide)
abbrev q3A:=r (b q29 q29) (g q24 q25)
abbrev pmJ:=e (e fL Ar) (a plP aR)
abbrev q3B:=j pmJ (i q0D qZM)
abbrev q3C:=B 9 q26 (C 5 (m pmJ pmJ) q3B)
lemma pmK:Aug 1 3 83 0 120 43 0:=matrix_leaf (by decide)
abbrev pmL:=k pmK (k pmK (q pmK (a qXO Is)))
lemma rwD:Aug 1 5 83 0 80 67 0:=matrix_leaf (by decide)
abbrev q3D:=r q3C (j pmL pmL)
abbrev q3E:=C 30 (C 17 (B 12 rwC (r q3A q3A)) (C 8 q3C (C 5 pmL (x rwD q3B)))) (C 15 q3D q3D)
abbrev q3F:=B 118 (C 38 (C 19 (B 15 (A 9 (j (j pk7 q24) (g (a Kw qIJ) (g Rt (v hO (c i5 bM))))) (C 5 (m JP JP) (j JP q25))) (r (B 9 rv9 (C 5 (m pmG pmG) (j pmG q1D))) (B 6 q26 (r (b q27 q27) (g (g (b rwA rwB) q28) (a q28 (a Dg Nw))))))) pmI) (C 19 pmI pmI)) (B 59 q3E q3E)
abbrev q3G:=B 208 q3F q3F
lemma rwU:Aug 83 83 163 3434 0 0 0:=H 3139 (C 153 (C 70 (D 36 qYZ qYZ) (A 35 (F 18 (B 8 (B 7 (B 2 plI (s JA JA)) (b qY6 (c JB JB))) (B 7 (F 1 (b rvD (a qY7 qY7)) (B 1 rvE (c qXE (a (b qY8 qY8) FW)))) (B 7 plI (B 7 plI qY6)))) (B 9 qZA qZA)) (D 16 (A 9 (D 5 qZF qZF) qYW) (A 8 qZJ qZJ)))) (B 69 (C 42 qZS qZS) (B 48 (F 11 (r (j (c plQ JE) qZX) qZY) (C 5 qZY (j (s plQ plQ) (j JE (f sD (b rW (c qZZ qZZ))))))) (B 24 qZ5 qZ5)))) (D 1709 rvU (F 832 rv8 (B 416 q3G q3G)))

end Deficit21A.Trees

namespace Deficit21A

theorem span_47_375 : CriticalTensor.Spans 47 375 419 8802 := CriticalAugmented.zero_iff_spans.mp Trees.rwE
theorem span_51_227 : CriticalTensor.Spans 51 227 275 5778 := CriticalAugmented.zero_iff_spans.mp Trees.rwF
theorem span_53_193 : CriticalTensor.Spans 53 193 243 5104 := CriticalAugmented.zero_iff_spans.mp Trees.rwG
theorem span_55_171 : CriticalTensor.Spans 55 171 223 4692 := CriticalAugmented.zero_iff_spans.mp Trees.rwH
theorem span_57_153 : CriticalTensor.Spans 57 153 207 4350 := CriticalAugmented.zero_iff_spans.mp Trees.rwI
theorem span_59_141 : CriticalTensor.Spans 59 141 197 4149 := CriticalAugmented.zero_iff_spans.mp Trees.rwJ
theorem span_61_131 : CriticalTensor.Spans 61 131 189 3985 := CriticalAugmented.zero_iff_spans.mp Trees.rwK
theorem span_65_115 : CriticalTensor.Spans 65 115 177 3727 := CriticalAugmented.zero_iff_spans.mp Trees.rwL
theorem span_67_109 : CriticalTensor.Spans 67 109 173 3641 := CriticalAugmented.zero_iff_spans.mp Trees.rwM
theorem span_69_105 : CriticalTensor.Spans 69 105 171 3612 := CriticalAugmented.zero_iff_spans.mp Trees.rwN
theorem span_71_101 : CriticalTensor.Spans 71 101 169 3575 := CriticalAugmented.zero_iff_spans.mp Trees.rwO
theorem span_73_97 : CriticalTensor.Spans 73 97 167 3530 := CriticalAugmented.zero_iff_spans.mp Trees.rwP
theorem span_75_93 : CriticalTensor.Spans 75 93 165 3477 := CriticalAugmented.zero_iff_spans.mp Trees.rwQ
theorem span_77_91 : CriticalTensor.Spans 77 91 165 3493 := CriticalAugmented.zero_iff_spans.mp Trees.rwR
theorem span_79_87 : CriticalTensor.Spans 79 87 163 3426 := CriticalAugmented.zero_iff_spans.mp Trees.rwS
theorem span_81_85 : CriticalTensor.Spans 81 85 163 3432 := CriticalAugmented.zero_iff_spans.mp Trees.rwT
theorem span_83_83 : CriticalTensor.Spans 83 83 163 3434 := CriticalAugmented.zero_iff_spans.mp Trees.rwU

def cases : List (ℕ × ℕ × ℕ × ℕ) := [
  (47,375,419,8802),
  (51,227,275,5778),
  (53,193,243,5104),
  (55,171,223,4692),
  (57,153,207,4350),
  (59,141,197,4149),
  (61,131,189,3985),
  (65,115,177,3727),
  (67,109,173,3641),
  (69,105,171,3612),
  (71,101,169,3575),
  (73,97,167,3530),
  (75,93,165,3477),
  (77,91,165,3493),
  (79,87,163,3426),
  (81,85,163,3432),
  (83,83,163,3434)]

theorem count : cases.length = 17 ∧ cases.Nodup := by decide +kernel

theorem spans (a b c r : ℕ) (mem : (a,b,c,r) ∈ cases) : CriticalTensor.Spans a b c r := by
  have all : ∀ p ∈ cases, CriticalTensor.Spans p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [cases,List.forall_mem_cons]
    exact ⟨span_47_375,
      span_51_227,
      span_53_193,
      span_55_171,
      span_57_153,
      span_59_141,
      span_61_131,
      span_65_115,
      span_67_109,
      span_69_105,
      span_71_101,
      span_73_97,
      span_75_93,
      span_77_91,
      span_79_87,
      span_81_85,
      span_83_83,by simp⟩
  exact all _ mem

end Deficit21A

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R2_H2_R1.H2 := by
  exact Deficit21A.spans
