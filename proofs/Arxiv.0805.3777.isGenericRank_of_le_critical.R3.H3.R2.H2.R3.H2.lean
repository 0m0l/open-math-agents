import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2_H2_R3

/- Tangent spanning for the initial case at deficit 49.

Each split is a direct application of augmented tangent induction.
Lean checks the matrix leaves and all split applications in the kernel. -/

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

namespace SmallFortyNine.Trees
open CriticalAugmented

private theorem my (b c y : ℕ) :
    Aug 1 b c 0 (b*(c-y)) y 0 := matrix_leaf (by simp)

private theorem mz (b c z : ℕ) :
    Aug 1 b c 0 ((b-z)*c) 0 z := matrix_leaf (by simp)

private theorem mr (b c : ℕ) :
    Aug 1 b c 1 ((b-1)*(c-1)) 0 0 := matrix_leaf (by simp)

private theorem ml (b c r x y z : ℕ) (room : (b-r-z)*(c-r-y) ≤ x := by decide) :
    Aug 1 b c r x y z := matrix_leaf room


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
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s f g

private theorem C (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := X k r s f g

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
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) g

private theorem H (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) g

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

private theorem W (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r (k+s) n m) (g : Aug d b c s (k+r) u v) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := X k r s (V f) g
abbrev a:=@A 0
abbrev b:=@C 0
abbrev c:=@B 0
abbrev d:=@D 0
abbrev e:=@E 0
abbrev f:=@F 0
abbrev g:=@A 1
abbrev h:=@K 0
abbrev i:=@I 0
abbrev j:=@A 2
abbrev k:=@A 3
abbrev l:=@B 3
abbrev m:=@B 2
abbrev n:=@G 0
abbrev o:=@C 3
abbrev p:=@H 0
abbrev q:=@B 1
abbrev r:=@L 0
abbrev s:=@J 0
abbrev t:=@E 3
abbrev u:=@B 6
abbrev v:=@O 0
abbrev w:=@D 1
abbrev x:=@D 3
abbrev y:=@S 0
abbrev z:=@F 2

lemma qV3:M 2 1 3 0 0 2 0 1 0 0 0:=Q rfl
lemma qV4:M 2 2 1 0 0 1 0 1 0 1 0:=R rfl
lemma qV5:M 1 2 2 0 1 0 0 1 0 1 1:=P rfl
lemma qV6:M 1 2 2 0 1 1 0 1 1 1 1:=P rfl
lemma qV7:M 2 1 3 0 1 2 0 1 2 0 0:=Q rfl
abbrev dG:=mz 2 2 1
lemma qV8:M 2 2 1 0 0 0 2 1 2 1 1:=R rfl
lemma qV9:M 4 1 3 0 0 4 2 1 0 3 0:=Q rfl
lemma qWA:M 1 2 3 0 0 1 0 1 0 4 0:=P rfl
abbrev d7:=mz 3 3 2
abbrev aO:=b d7 d7
lemma qWB:M 4 1 3 0 0 4 2 1 0 6 0:=Q rfl
lemma qWC:M 4 1 3 0 0 4 2 1 0 7 0:=Q rfl
lemma qWD:M 4 1 3 0 0 4 2 1 0 8 0:=Q rfl
lemma qWE:M 4 1 3 0 0 4 2 1 0 9 0:=Q rfl
lemma qWF:M 1 2 3 0 2 0 0 1 0 10 0:=P rfl
abbrev pjL:=my 2 3 2
abbrev Kp:=mr 2 2
abbrev Kq:=d Kp dG
abbrev Kr:=Z 1 0 1 (V (U dG)) (U Kq)
abbrev sI:=E 1 pjL Kr
lemma qWG:M 1 12 4 0 28 0 3 1 0 0 3:=P rfl
abbrev jI:=my 3 12 7
abbrev pjM:=b jI jI
abbrev AZ:=d pjM pjM
lemma qWH:M 1 12 3 0 18 0 4 1 0 0 7:=P rfl
abbrev b8:=my 3 6 3
abbrev mU:=my 2 6 4
abbrev hB:=Z 2 0 0 (U (V (U dG))) (V (U dG))
abbrev hC:=mz 2 4 1
abbrev jJ:=my 2 4 2
abbrev dH:=d hC jJ
abbrev jK:=Z 1 0 0 (U (V hB)) dH
abbrev Ks:=d mU jK
abbrev Kt:=d b8 Ks
lemma qWI:M 1 5 5 0 15 0 0 1 0 0 10:=P rfl
abbrev hD:=mz 5 5 2
abbrev sJ:=b hD hD
abbrev bG:=mz 2 7 1
lemma aF:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev Ku:=d jJ jJ
abbrev cS:=a aF Ku
abbrev jL:=c cS cS
abbrev fC:=e bG jL
abbrev Kv:=b fC fC
lemma qWJ:M 2 6 1 0 4 0 2 1 0 0 15:=R rfl
lemma qWK:M 2 6 1 0 4 0 2 1 0 0 16:=R rfl
lemma qWL:M 2 6 1 0 4 0 2 1 0 0 17:=R rfl
lemma qWM:M 2 6 1 0 4 0 2 1 0 0 18:=R rfl
lemma qWN:M 2 6 1 0 4 0 2 1 0 0 19:=R rfl
lemma qWO:M 1 4 2 0 4 0 0 1 0 0 20:=P rfl
lemma qWP:M 1 2 2 0 0 0 0 1 0 0 22:=P rfl
abbrev bH:=mz 2 2 2
abbrev pjN:=my 2 4 0
abbrev pjO:=d pjN pjN
lemma qWQ:M 2 6 1 0 4 0 2 1 0 0 24:=R rfl
lemma qWR:M 2 6 1 0 4 0 2 1 0 0 25:=R rfl
lemma qWS:M 2 6 1 0 4 0 2 1 0 0 26:=R rfl
lemma qWT:M 2 6 1 0 4 0 2 1 0 0 27:=R rfl
lemma qWU:M 2 6 1 0 4 0 2 1 0 0 28:=R rfl
lemma qWV:M 1 4 2 0 4 0 0 1 0 0 29:=P rfl
abbrev Kw:=my 2 6 5
abbrev fD:=X 0 0 0 bH (V bH)
abbrev aZ:=Z 2 0 0 (U (V (U dG))) fD
abbrev pjP:=a aZ aZ
abbrev mV:=d Kw pjP
abbrev pjQ:=mz 3 10 1
abbrev fE:=b pjQ pjQ
abbrev pjR:=a mV fE
abbrev Kx:=c pjR pjR
abbrev aT:=my 2 6 3
abbrev aM:=mz 2 3 1
abbrev aP:=f aF aF
abbrev aG:=p aF aP
abbrev b9:=n aM aG
abbrev mW:=c b9 b9
abbrev A0:=n aT mW
abbrev A1:=a A0 A0
abbrev sK:=b A1 A1
lemma qWW:M 2 4 1 0 2 0 2 1 0 0 31:=R rfl
lemma qWX:M 2 4 1 0 0 1 2 1 0 0 32:=R rfl
lemma qWY:M 2 4 1 0 2 0 2 1 0 0 33:=R rfl
lemma qWZ:M 2 4 1 0 2 0 2 1 0 0 34:=R rfl
lemma qW0:M 2 4 1 0 2 0 2 1 0 0 35:=R rfl
lemma qW1:M 2 4 1 0 2 0 2 1 0 0 36:=R rfl
lemma qW2:M 1 2 2 0 0 0 0 1 0 0 37:=P rfl
lemma qW3:M 2 4 1 0 2 0 2 1 0 0 39:=R rfl
lemma qW4:M 2 4 1 0 0 1 2 1 0 0 40:=R rfl
lemma qW5:M 2 4 1 0 2 0 2 1 0 0 41:=R rfl
lemma qW6:M 2 4 1 0 2 0 2 1 0 0 42:=R rfl
lemma qW7:M 2 4 1 0 0 1 2 1 0 0 43:=R rfl
lemma qW8:M 2 4 1 0 2 0 2 1 0 0 44:=R rfl
lemma qW9:M 2 4 1 0 0 1 2 1 0 0 45:=R rfl
lemma qXA:M 2 4 1 0 2 0 2 1 0 0 46:=R rfl
lemma qXB:M 1 4 16 0 32 0 0 1 0 0 47:=P rfl
abbrev A2:=mz 4 16 2
abbrev pjS:=my 2 32 29
abbrev d8:=mz 6 7 3
abbrev sL:=b d8 d8
abbrev dI:=n aM b9
abbrev dJ:=n aM dI
abbrev Ky:=c dJ dJ
abbrev mX:=a sL Ky
abbrev sM:=a mX mX
abbrev cT:=mr 2 3
abbrev mY:=d cT aM
abbrev cU:=d aM aM
abbrev jM:=y mY cU
abbrev pjT:=E 1 mU (E 1 mU jM)
abbrev A3:=f aZ aZ
abbrev sN:=f A3 A3
abbrev Kz:=mz 3 6 3
abbrev jN:=b Kz (my 3 6 6)
abbrev fF:=e aT jN
abbrev A4:=f fF fF
abbrev pjU:=my 8 12 5
abbrev pjV:=mz 12 16 5
abbrev qXD:=K 2 (h (h (h (J 1 (s (i (s qV3 (h qV4 (i qV5 qV6))) (s qV7 (h (N (V (U dG))) (h qV8 (N (V (U dG))))))) qV9) (J 1 (i qWA (N (U aO))) (J 1 qWB (J 1 qWC (J 1 qWD (J 1 qWE (I 1 qWF (N (U sI))))))))) (i qWG (N (V AZ)))) (h (i qWH (N (V (U (a Kt Kt))))) (s (i (i qWI (N (V hD))) (N sJ)) (N (V Kv))))) (s (i (h (h qWJ (h qWK (h qWL (h qWM (h qWN (s (i qWO (N (V hC))) (N hB))))))) (h (s (i qWP (N bH)) (N (V (U pjO)))) (h qWQ (h qWR (h qWS (h qWT (h qWU (s (i qWV (N (V hC))) (N hB))))))))) (N Kx)) (N sK))) (I 1 (s (s (s (h (h (K 1 (h qWW (h qWX qWY)) (K 1 qWZ (K 1 qW0 (K 1 qW1 (s (J 1 (i qW2 (N (V bH))) (N (U Kp))) (N (U dG))))))) (h (h qW3 (h qW4 qW5)) (h qW6 (h qW7 (h qW8 (h qW9 qXA)))))) (i qXB (N A2))) (N (U pjS))) (N (U pjS))) (N sM)) (N (a (f (f (f pjT sN) A4) (b pjU pjU)) (b pjV pjV))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma qXE:M 1 6 63 0 189 0 1 1 0 0 63:=P rfl
abbrev A5:=mz 6 63 3
abbrev pjW:=my 2 6 1
abbrev pjX:=d pjW pjW
abbrev pjY:=my 2 6 0
abbrev KA:=d pjY pjY
abbrev sO:=a aF KA
abbrev d9:=a pjX sO
abbrev pjZ:=my 2 16 4
abbrev pj0:=d pjZ pjZ
abbrev pj1:=my 2 32 4
abbrev a0:=mz 2 5 1
abbrev a1:=d a0 a0
abbrev pj2:=y fD a1
abbrev A6:=mz 2 8 1
abbrev cA:=d A6 A6
abbrev cB:=y pj2 cA
abbrev bI:=d hC hC
abbrev sP:=T 0 bI bI
abbrev a2:=a sP sP
abbrev A7:=Z 2 0 0 (U (V (U dG))) cU
abbrev KB:=a A7 A7
abbrev fG:=a KB KB
abbrev a3:=a fG fG
abbrev sQ:=a (a cB a2) a3
abbrev bS:=mz 2 15 1
abbrev hE:=d bS bS
abbrev sR:=a hE fG
abbrev pj3:=c sR sR
abbrev bT:=mr 2 4
abbrev A8:=e bT Ku
abbrev eA:=Z 2 0 0 (U (V (U dG))) bI
abbrev KC:=d eA eA
abbrev mZ:=b (my 4 8 8) (mz 4 8 4)
abbrev A9:=a (p A8 KC) mZ
abbrev Ba:=b (my 4 16 16) (mz 4 16 4)
abbrev jO:=e bT dH
abbrev aE:=v aM aF
abbrev aQ:=n aM aE
abbrev Bb:=d jO aQ
abbrev pj4:=my 3 4 4
abbrev hF:=b (mz 3 4 3) pj4
abbrev jP:=v jJ hF
abbrev KD:=my 2 4 4
abbrev m0:=e KD aP
abbrev m1:=a m0 m0
abbrev jQ:=d m1 m1
abbrev pj5:=a (v Bb (b jP jP)) jQ
abbrev hG:=my 2 16 8
abbrev bU:=b (mz 3 16 3) (my 3 16 16)
abbrev pj6:=e hG bU
abbrev KE:=b pj6 pj6
abbrev a4:=r aZ aZ
abbrev jR:=v jJ a4
abbrev sS:=mz 2 4 2
abbrev m2:=e sS aP
abbrev Bc:=d jR m2
abbrev pj7:=f Bc Bc
abbrev KF:=a pj7 pj7
abbrev KG:=a KF KF
lemma qXM:M 1 2 2 0 0 0 0 1 0 12 0:=P rfl
lemma qXN:M 1 2 2 0 0 0 0 1 0 14 0:=P rfl
lemma qXO:M 1 2 4 0 4 0 0 1 0 16 0:=P rfl
abbrev bV:=n fD aF
lemma qXP:M 1 6 3 0 6 0 0 1 0 18 0:=P rfl
abbrev m3:=my 3 6 4
abbrev Bd:=my 3 6 2
abbrev sT:=b Bd Bd
abbrev sU:=mz 2 6 1
abbrev aH:=d sU aT
abbrev jS:=y aH aH
abbrev KH:=c jS jS
abbrev jT:=c KH KH
abbrev sV:=d aT aT
abbrev pj8:=my 2 3 0
abbrev a5:=a aF (d pj8 pj8)
abbrev fH:=a sV a5
abbrev jU:=d fH fH
abbrev pj9:=c jU jU
abbrev Be:=f pj9 pj9
abbrev dK:=f aE aE
abbrev hH:=e aT dK
abbrev aU:=d aH a5
abbrev hI:=a hH aU
abbrev KI:=c hI hI
abbrev pkA:=f KI KI
abbrev pkB:=a pkA pkA
abbrev pkC:=my 3 6 0
abbrev hJ:=c aG (b pkC pkC)
abbrev KJ:=n jM hJ
abbrev KK:=mz 6 8 3
abbrev KL:=my 6 8 4
abbrev fI:=b KK KL
abbrev Bf:=b b8 b8
abbrev aV:=n aM aQ
abbrev fJ:=f aV aV
abbrev pkD:=f Bf fJ
abbrev pkE:=a pkD pkD
abbrev pkF:=c (a KJ fI) pkE
abbrev sW:=a pkF Be
abbrev pkG:=my 2 31 0
abbrev pkH:=my 2 3 1
abbrev dL:=d pkH pkH
abbrev pkI:=my 2 8 0
abbrev pkJ:=my 2 16 0
abbrev KM:=a (d pkG pkG) (a (y (a dL bV) (d pkI pkI)) (d pkJ pkJ))
abbrev KN:=mz 2 18 1
abbrev KO:=d KN KN
abbrev bW:=a (a (a eA cA) KO) a3
abbrev Bg:=d bW bW
abbrev m4:=e KM Bg
abbrev KP:=d bT hC
abbrev m5:=y KP bI
abbrev cV:=a m5 cA
abbrev m6:=y m5 cA
abbrev KQ:=mz 2 16 1
abbrev eB:=d KQ KQ
abbrev Bh:=a m6 eB
abbrev pkK:=m m4 (e (g (g hE cV) Bh) Bg)
lemma qXQ:M 1 2 4 0 2 2 0 1 4 0 0:=P rfl
lemma qXR:M 2 2 1 0 0 0 2 1 5 0 0:=R rfl
lemma qXS:M 2 2 1 0 0 0 2 1 5 0 1:=R rfl
lemma qXT:M 2 2 1 0 0 0 2 1 7 0 0:=R rfl
lemma qXU:M 2 2 1 0 0 0 2 1 7 0 1:=R rfl
abbrev cC:=my 3 5 2
abbrev m7:=b cC cC
abbrev dM:=my 2 8 4
abbrev pkL:=e dM mZ
abbrev KR:=e hG Ba
abbrev sX:=my 2 32 16
abbrev KS:=e sX (b (my 4 32 32) (mz 4 32 4))
abbrev fK:=y Kq cU
abbrev KT:=my 2 5 4
abbrev fL:=y fD cU
abbrev Bi:=d fL fL
abbrev Bj:=e KT Bi
abbrev Bk:=a (a (a (p fK Bj) pkL) KR) KS
abbrev Bl:=my 5 63 55
abbrev KU:=mz 5 7 5
abbrev Bm:=b KU (my 5 7 7)
abbrev bJ:=c bV bV
abbrev Bn:=f bJ bJ
abbrev pkM:=a Bm Bn
abbrev jV:=b (mz 5 16 5) (my 5 16 16)
abbrev pkN:=a pkM jV
abbrev bX:=e a0 bV
abbrev cD:=e a0 bX
abbrev cW:=v a0 cD
abbrev m8:=n a0 cW
abbrev KV:=n a0 m8
abbrev cX:=n a0 KV
abbrev pkO:=a cX cX
abbrev dN:=n Kp aZ
abbrev m9:=y dN bI
abbrev jW:=y m9 cA
abbrev hK:=a jW eB
abbrev nA:=g sR hK
abbrev KW:=mz 6 17 3
abbrev KX:=b KW KW
abbrev pkP:=a (a mW mW) KX
abbrev sY:=f hH hH
abbrev Bo:=a sY sY
abbrev pkQ:=a Bo Bo
abbrev pkR:=my 3 63 53
abbrev fM:=mz 5 5 4
abbrev Bp:=b fM cW
abbrev Bq:=n cC (n cC Bp)
abbrev KY:=mz 5 17 3
abbrev eC:=mz 3 3 3
abbrev KZ:=W 0 eC eC
abbrev cE:=b eC KZ
abbrev a6:=v aE cE
abbrev dO:=e cC a6
abbrev Br:=f dO dO
abbrev sZ:=a Br Br
abbrev dP:=b (mz 3 5 3) (my 3 5 5)
abbrev nB:=p aF dP
abbrev pkS:=b (mz 3 17 3) (my 3 17 17)
abbrev Bs:=a aQ aQ
abbrev K0:=a Bs Bs
abbrev hL:=a K0 K0
abbrev pkT:=b pkR (a (a (a nB nB) pkS) hL)
abbrev nC:=my 2 63 45
abbrev jX:=c cB cB
abbrev jY:=v bT A3
abbrev pkU:=mz 4 4 4
abbrev K1:=mz 4 8 2
abbrev Bt:=b K1 K1
abbrev pkV:=a (a jY (X 0 0 0 pkU (V pkU))) Bt
abbrev pkW:=a jW a2
abbrev bY:=d sU sU
abbrev fN:=y cU cU
abbrev a7:=a cU fN
abbrev s0:=a bY a7
abbrev Bu:=a s0 a2
abbrev s1:=a a2 a2
abbrev K2:=a Bu s1
abbrev Bv:=f a6 a6
abbrev Bw:=n cC Bv
abbrev Bx:=e (my 3 7 5) Bw
abbrev K3:=d Bf Bf
abbrev dQ:=f K3 K3
abbrev hM:=a dQ dQ
abbrev s2:=a (a Bx dQ) hM
abbrev fO:=a hM hM
abbrev hN:=my 3 63 21
abbrev pkX:=b hN hN
abbrev nD:=mz 3 63 1
abbrev nE:=b nD nD
abbrev eD:=d nD nE
abbrev jZ:=e pkX eD
abbrev K4:=d jZ jZ
abbrev hO:=b (mz 3 15 3) (my 3 15 15)
abbrev By:=a hO K0
abbrev hP:=p aF jN
abbrev pkY:=a hP hP
abbrev Bz:=a pkY pkY
abbrev pkZ:=a By Bz
abbrev nF:=mz 3 9 2
abbrev s3:=b nF nF
abbrev bZ:=d nF s3
abbrev K5:=e dJ bZ
abbrev s4:=n cC K5
abbrev BA:=T 0 fD fD
abbrev bK:=c BA BA
abbrev fP:=my 2 4 3
abbrev fQ:=e fP BA
abbrev K6:=r fQ fQ
abbrev pk0:=r bK K6
abbrev pk1:=f pk0 pk0
abbrev pk2:=my 2 8 7
abbrev K7:=e pk2 dI
abbrev K8:=a K7 K7
abbrev pk3:=a K8 K8
abbrev fR:=b (mz 3 32 3) (my 3 32 32)
abbrev qYA:=I 11 (J 5 (K 2 qXD (J 2 (i qXE (N (b A5 (e (a (a d9 pj0) (d pj1 pj1)) (d sQ sQ))))) (N (w (g pj3 (a A9 Ba)) (a (a pj5 KE) KG))))) (I 4 (K 1 (h (h (h (s (h (s (h (i qXM (N bH)) (N (U fD))) (s (h (i qXN (N bH)) (N (U fD))) (i qXO (N hC)))) (N (V (U (n bH bV))))) (h (i qXP (N (V m3))) (N (V sT)))) (N (V jT))) (N Be)) (N pkB)) (N (a sW pkB))) (N (j pkK pkK)))) (K 5 (J 3 (s (J 2 (h (h (h (h (I 1 qXQ (K 1 (h (i (h qXR qXS) (h qXT qXU)) (N (U (V (U hC))))) (N (U (V (U bT)))))) (N (U (V m7)))) (N (U pkL))) (N (U KR))) (N (U KS))) (N (U (C 1 Bk Bk)))) (N (d Bl (b Bl (b Bl (b Bl (a pkN (a pkO pkO)))))))) (N (b (c (E 2 nA (w nA nA)) (a pkP pkQ)) (c (e pkR (a (a (a Bq Bq) (b KY (b KY KY))) (a sZ sZ))) (d pkT pkT))))) (N (m (b (c (t nC (t nC (j (g jX pkV) (q pkW pkW)))) (e nC (e nC (e nC (e nC K2))))) (a (c s2 s2) (c fO fO))) (m K4 (d (c (g (g cB cV) (a m6 fG)) pkZ) (a (a (b (my 5 15 13) (a Bp s4)) (a pk1 pk1)) (d pk3 (d fR fR))))))))
lemma qYB:M 2 2 1 0 0 0 2 1 9 0 0:=R rfl
lemma qYC:M 2 2 1 0 0 0 2 1 9 0 1:=R rfl
lemma qYD:M 2 2 1 0 0 0 2 1 11 0 0:=R rfl
lemma qYE:M 2 2 1 0 0 0 2 1 11 0 1:=R rfl
lemma qYF:M 2 2 1 0 0 0 2 1 13 0 0:=R rfl
lemma qYG:M 2 2 1 0 0 0 2 1 13 0 1:=R rfl
lemma qYH:M 2 2 1 0 0 0 2 1 15 0 0:=R rfl
lemma qYI:M 2 2 1 0 0 0 2 1 15 0 1:=R rfl
lemma qYJ:M 2 2 1 0 0 0 2 1 17 0 0:=R rfl
lemma qYK:M 2 2 1 0 0 0 2 1 17 0 1:=R rfl
abbrev pk4:=mz 2 10 2
abbrev K9:=mz 3 10 2
abbrev BB:=b K9 K9
abbrev La:=d BB BB
abbrev s5:=mz 4 5 3
abbrev fS:=b s5 cD
abbrev hQ:=a fS fS
abbrev pk5:=c hQ hQ
abbrev pk6:=my 5 17 17
abbrev pk7:=b (mz 5 17 5) pk6
abbrev pk8:=b pk6 pk7
abbrev Lb:=c pk8 pk8
abbrev nG:=mz 3 5 2
abbrev cY:=b nG nG
abbrev BC:=d cY cY
abbrev s6:=f BC BC
abbrev pk9:=a s6 s6
abbrev BD:=my 2 5 3
abbrev j0:=E 1 BD fK
abbrev Lc:=w nG j0
abbrev eE:=mz 5 5 5
abbrev Ld:=W 0 eE eE
abbrev s7:=b eE Ld
abbrev s8:=a s7 s7
abbrev cF:=a aE aE
abbrev BE:=b (mz 3 9 3) (my 3 9 9)
abbrev plA:=a cF BE
abbrev s9:=r aO aO
abbrev tA:=a s9 s9
abbrev j1:=a tA tA
abbrev j2:=r aE aO
abbrev plB:=a j2 j2
abbrev tB:=a plB plB
abbrev plC:=a (a (b (my 3 15 13) plA) j1) (a tB tB)
abbrev nH:=Z 2 0 0 (U (V (U dG))) bY
abbrev nI:=y nH cA
abbrev plD:=a nI a2
abbrev plE:=a plD a3
abbrev tC:=b (my 4 63 52) (c plE plE)
abbrev aK:=a aP aP
abbrev aD:=a aK aK
abbrev aR:=p aF aD
abbrev aA:=p aF aK
abbrev aS:=a aA aA
abbrev aJ:=a aR aS
abbrev Le:=a (a b9 aR) aJ
abbrev a8:=a aG aG
abbrev cZ:=p aF a8
abbrev tD:=p aF (a cZ cZ)
abbrev aL:=a aD aD
abbrev nJ:=a tD aL
abbrev tE:=r aE aE
abbrev BF:=w cT cT
abbrev BG:=E 2 cT BF
abbrev BH:=L 3 aE BG
abbrev nK:=O 3 aP BH
abbrev plF:=H 3 tE nK
abbrev j3:=d aK aK
abbrev tF:=d aD aD
abbrev BI:=d aL aL
abbrev fT:=mz 6 6 3
abbrev hR:=G 3 aM BG
abbrev nL:=my 3 4 2
abbrev Lf:=b nL nL
abbrev BJ:=f hR Lf
abbrev Lg:=t a5 BJ
abbrev BK:=X 15 0 3 fT (V Lg)
abbrev Lh:=b fT fT
abbrev plG:=t (d tC tC) (a (a (a (r BK (b Lh Lh)) (d dQ dQ)) (d hM hM)) (d fO fO))
abbrev Li:=k plG plG
abbrev qYR:=J 12 (J 6 (J 3 (K 2 (K 2 (h (h (h (s (i (h qYB qYC) (i (h qYD qYE) (i (h qYF qYG) (i (h qYH qYI) (h qYJ qYK))))) (N (U (V pk4)))) (N (U (V La)))) (N (U (V pk5)))) (N (U Lb))) (N (U (j (c pk9 pk9) (z pk5 (c (g Lc Lc) s8)))))) (N (U (c (C 2 (my 4 63 58) (q nA nA)) (c plC plC))))) (N (U (l (a tC tC) (t (a Le Le) (k (d nJ nJ) (a (a (a plF j3) tF) BI))))))) (N (U Li))) (N (D 6 Li Li))
lemma qYS:M 3 1 2 0 0 3 0 1 19 0 0:=Q rfl
lemma qYT:M 3 1 2 0 0 3 0 1 19 1 0:=Q rfl
lemma qYU:M 2 2 1 0 0 0 2 1 22 0 0:=R rfl
lemma qYV:M 2 2 1 0 0 0 2 1 22 0 1:=R rfl
lemma qYW:M 2 2 1 0 0 0 2 1 24 0 0:=R rfl
lemma qYX:M 2 2 1 0 0 0 2 1 24 0 1:=R rfl
lemma qYY:M 2 1 2 0 0 2 0 1 26 0 0:=Q rfl
lemma qYZ:M 2 1 2 0 0 2 0 1 26 1 0:=Q rfl
lemma qY0:M 2 2 1 0 0 0 2 1 28 0 0:=R rfl
lemma qY1:M 2 2 1 0 0 0 2 1 28 0 1:=R rfl
lemma qY2:M 2 1 2 0 0 2 0 1 30 0 0:=Q rfl
lemma qY3:M 2 1 2 0 0 2 0 1 30 1 0:=Q rfl
lemma qY4:M 2 1 2 0 0 2 0 1 32 0 0:=Q rfl
lemma qY5:M 2 1 2 0 0 2 0 1 32 1 0:=Q rfl
lemma qY6:M 2 2 1 0 0 0 2 1 34 0 0:=R rfl
lemma qY7:M 2 2 1 0 0 0 2 1 34 0 1:=R rfl
lemma qY8:M 2 1 2 0 0 2 0 1 36 0 0:=Q rfl
lemma qY9:M 2 1 2 0 0 2 0 1 36 1 0:=Q rfl
abbrev dR:=n aM aK
abbrev Lj:=mz 3 10 3
abbrev a9:=b Lj (my 3 10 10)
abbrev eF:=a dR a9
abbrev BL:=mz 3 6 2
abbrev plH:=d BL cF
abbrev plI:=n (mr 3 3) plH
abbrev hS:=my 3 7 6
abbrev tG:=b hS nB
abbrev cG:=my 3 10 5
abbrev j4:=mz 4 10 3
abbrev plJ:=my 2 5 0
abbrev plK:=d plJ plJ
abbrev eG:=a bV plK
abbrev plL:=c eG eG
abbrev j5:=b j4 plL
abbrev bA:=mz 2 9 1
abbrev fU:=a Ku bV
abbrev b0:=e bA fU
abbrev dS:=my 3 9 3
abbrev nM:=d dS (b dS dS)
abbrev tH:=d b0 nM
abbrev plM:=f tH (e b0 tH)
abbrev Lk:=d m7 m7
abbrev Ll:=f Lk Lk
abbrev fV:=mz 3 3 1
abbrev BM:=W 0 fV fV
abbrev BN:=n aZ BM
abbrev plN:=mz 5 10 3
abbrev BO:=v a0 bJ
abbrev BP:=a BO BO
abbrev tI:=e bA b0
abbrev tJ:=e bA tI
abbrev Lm:=c b0 b0
abbrev BQ:=e bA Lm
abbrev plO:=f tJ BQ
abbrev nN:=f aU aU
abbrev plP:=n aH nN
abbrev Ln:=my 2 19 13
abbrev Lo:=y aZ bY
abbrev cH:=y a1 a1
abbrev fW:=a Lo cH
abbrev plQ:=e Ln fW
abbrev plR:=c plQ plQ
abbrev plS:=f (f plO (f plP plP)) (c plR plR)
abbrev j6:=f mW mW
abbrev plT:=my 2 4 1
abbrev plU:=d plT plT
abbrev hT:=d bT jJ
abbrev Lp:=L 1 hT hT
abbrev plV:=O 2 plU Lp
abbrev fX:=mz 4 6 1
abbrev fY:=b fX fX
abbrev Lq:=r BC BC
abbrev plW:=mz 12 12 7
abbrev plX:=b plW plW
abbrev plY:=b plX plX
abbrev plZ:=c (j (b j6 j6) (e (a plV fY) (a Lq Lq))) (f plY plY)
abbrev pl0:=f jO hF
abbrev Lr:=W 0 hJ hJ
abbrev pl1:=d s6 s6
abbrev pl2:=my 6 9 2
abbrev pl3:=b pl2 pl2
abbrev tK:=y cE cE
abbrev Ls:=c tK tK
abbrev Lt:=my 3 5 0
abbrev nO:=Z 0 0 0 (U (V (U eC))) (d Lt (b Lt Lt))
abbrev nP:=f nO nO
abbrev Lu:=d nP nP
abbrev pl4:=v Ls Lu
abbrev pl5:=e pl3 pl4
abbrev nQ:=my 3 8 3
abbrev hU:=f cE cE
abbrev eH:=n aE hU
abbrev nR:=c eH eH
abbrev pl6:=e nQ nR
abbrev pl7:=v nN (b pl6 pl6)
abbrev Lv:=d jM aH
abbrev Lw:=my 2 6 6
abbrev bL:=f bV bJ
abbrev c0:=e Lw bL
abbrev Lx:=p jK c0
abbrev pl8:=b Lx Lx
abbrev c1:=n aM aP
abbrev hV:=f c1 c1
abbrev BR:=b hV hV
abbrev pl9:=r BR BR
abbrev pmA:=r (n (f Lv aU) (r pl8 pl8)) (r pl9 pl9)
abbrev pmB:=m (a (r (r (n pl0 Lr) pl1) pl5) (r pl7 pl7)) (g pmA pmA)
abbrev BS:=o pmB pmB
abbrev tL:=c fU fU
abbrev pmC:=c fU tL
abbrev pmD:=v bA (e bA (e bA pmC))
abbrev pmE:=p fU pmD
abbrev Ly:=b (mz 9 16 9) (my 9 16 16)
abbrev pmF:=a (p tL pmE) Ly
abbrev tM:=my 3 5 3
abbrev tN:=H 3 aF BG
abbrev pmG:=a (x tM tN) a6
abbrev c2:=d aA aA
abbrev hW:=c c2 c2
abbrev hX:=f hW hW
abbrev j7:=a aP tD
abbrev pmH:=d j7 j7
abbrev pmI:=e j7 (c pmH pmH)
abbrev pmJ:=a (a (f (t aA pmG) hW) hX) pmI
abbrev pmK:=l (b (my 9 63 52) (a pmF (a (p BQ pmD) Ly))) pmJ
abbrev Lz:=o pmK pmK
abbrev pmL:=C 6 Lz Lz
abbrev pmM:=my 9 15 13
abbrev LA:=p (b bH bH) aF
abbrev cI:=b hD (v LA BN)
abbrev nS:=n a0 bL
abbrev tO:=n a0 nS
abbrev j8:=n a0 tO
abbrev pmN:=b j8 j8
abbrev fZ:=mz 4 4 1
abbrev bM:=b fZ fZ
abbrev BT:=n dH bM
abbrev tP:=mz 3 7 2
abbrev LB:=b tP tP
abbrev pmO:=d LB LB
abbrev pmP:=d pmO pmO
abbrev BU:=n BT pmP
abbrev pmQ:=d BU BU
abbrev j9:=n KD bJ
abbrev tQ:=f j9 j9
abbrev pmR:=b tQ tQ
abbrev nT:=my 5 6 5
abbrev BV:=b nT m8
abbrev LC:=b nT BV
abbrev pmS:=r pmR (r LC LC)
abbrev pmT:=f pmS pmS
abbrev pmU:=my 10 63 59
abbrev hY:=mz 2 31 1
abbrev BW:=d hY hY
abbrev nU:=mr 2 8
abbrev kA:=y (d nU A6) cA
abbrev pmV:=a kA eB
abbrev pmW:=g BW pmV
abbrev pmX:=a s0 eB
abbrev dT:=d bA bA
abbrev pmY:=a pj2 dT
abbrev LD:=a pmY pmY
abbrev b1:=a pmX LD
abbrev tR:=b (my 4 15 15) (mz 4 15 4)
abbrev BX:=a jY bK
abbrev LF:=a BX mZ
abbrev pmZ:=g tR LF
abbrev LG:=a (e bT hF) bK
abbrev LH:=a LG mZ
abbrev pm0:=b (mz 5 32 5) (my 5 32 32)
abbrev pm1:=a pkN pm0
abbrev qZL:=K 23 (K 12 (K 6 (K 4 (h (s (J 1 (s (h (i (i (s qYS qYT) (i (h qYU qYV) (i (h qYW qYX) (s qYY qYZ)))) (i (i (h qY0 qY1) (s qY2 qY3)) (i (s qY4 qY5) (i (h qY6 qY7) (s qY8 qY9))))) (N (U (V (U (my 2 19 15)))))) (N (U (V (U (b (my 3 19 15) eF)))))) (N (U (V (U (a (v plI (d tG tG)) (e cG (e cG (e cG j5))))))))) (N (U (V (U (f plM (c (p dO Ll) (n BN (b plN BP))))))))) (N (V (U (b plS plS))))) (N (V (U (C 2 plZ plZ))))) (N (V (U BS)))) (N (L 6 BS BS))) (N (D 11 pmL (C 5 Lz (B 5 (a (a (b pmM (p (n cI (r cI cI)) (v j8 (d pmN pmN)))) (f pmQ pmQ)) (a pmT pmT)) (b (C 5 pmU (l (q pmW pmW) (l b1 (j pmZ (g LH LH))))) (b pmU (c pm1 pm1)))))))
lemma qZM:M 3 1 3 0 1 4 0 1 0 24 0:=Q rfl
lemma qZN:M 3 1 3 0 0 4 1 1 0 25 0:=Q rfl
lemma qZO:M 3 1 3 0 1 4 0 1 0 26 0:=Q rfl
lemma qZP:M 3 1 3 0 0 4 1 1 0 27 0:=Q rfl
lemma qZQ:M 3 1 3 0 1 4 0 1 0 28 0:=Q rfl
lemma qZR:M 3 1 3 0 0 4 1 1 0 29 0:=Q rfl
lemma qZS:M 3 1 3 0 1 4 0 1 0 30 0:=Q rfl
lemma qZT:M 3 1 3 0 0 4 1 1 0 31 0:=Q rfl
lemma qZU:M 3 1 3 0 1 4 0 1 0 32 0:=Q rfl
lemma qZV:M 3 1 3 0 0 4 1 1 0 33 0:=Q rfl
lemma qZW:M 3 1 3 0 1 4 0 1 0 34 0:=Q rfl
lemma qZX:M 3 1 3 0 0 4 1 1 0 35 0:=Q rfl
lemma qZY:M 3 1 3 0 1 4 0 1 0 36 0:=Q rfl
lemma qZZ:M 3 1 3 0 1 4 0 1 0 37 0:=Q rfl
lemma qZ0:M 3 1 3 0 0 4 1 1 0 38 0:=Q rfl
lemma qZ1:M 3 1 3 0 1 4 0 1 0 39 0:=Q rfl
lemma qZ2:M 3 1 3 0 0 4 1 1 0 40 0:=Q rfl
lemma qZ3:M 3 1 3 0 1 4 0 1 0 41 0:=Q rfl
lemma qZ4:M 3 1 3 0 0 4 1 1 0 42 0:=Q rfl
lemma qZ5:M 3 1 3 0 1 4 0 1 0 43 0:=Q rfl
lemma qZ6:M 3 1 3 0 1 4 0 1 0 44 0:=Q rfl
lemma qZ7:M 3 1 3 0 0 4 1 1 0 45 0:=Q rfl
lemma qZ8:M 3 1 3 0 1 4 0 1 0 46 0:=Q rfl
lemma qZ9:M 3 1 3 0 0 4 1 1 0 47 0:=Q rfl
abbrev pm2:=mz 6 12 4
abbrev nV:=d d7 aE
abbrev tS:=Z 1 0 0 (V (U nV)) (U (V (U nV)))
abbrev eI:=e aT bY
abbrev hZ:=n aM aV
abbrev pm3:=d hZ hZ
abbrev nW:=my 9 12 7
abbrev LI:=e bA tL
abbrev pm4:=f LI LI
abbrev pm5:=b nW (p fU pm4)
abbrev f0:=my 3 9 6
abbrev LJ:=b f0 b0
abbrev pm6:=d LJ LJ
abbrev LK:=mr 3 5
abbrev nX:=b LK cC
abbrev pm7:=a nX bX
abbrev h0:=a bX bX
abbrev pm8:=a c1 c1
abbrev tT:=a pm8 pm8
abbrev pm9:=d tT tT
abbrev BY:=Z 3 0 0 (V (U aE)) (U (V (U aE)))
abbrev nY:=n d7 BY
abbrev pnA:=a nY nY
abbrev pnB:=a pnA pnA
abbrev BZ:=d cC m7
abbrev pnC:=r BZ BZ
abbrev pnD:=a pnC pnC
abbrev pnE:=c pnD pnD
abbrev c3:=w fP dN
abbrev B0:=w nL c3
abbrev pnF:=a (p B0 (f tE tE)) c2
abbrev LL:=mz 3 11 1
abbrev LM:=b LL LL
abbrev pnG:=a (a fQ fQ) LM
abbrev tU:=d pnG pnG
abbrev tV:=mz 4 19 3
abbrev dU:=mz 2 19 1
abbrev f1:=my 2 10 5
abbrev LN:=d f1 f1
abbrev kB:=a fU LN
abbrev nZ:=e dU kB
abbrev tW:=e dU nZ
abbrev n0:=b tV tW
abbrev pnH:=a (d pnF tU) (d n0 n0)
abbrev pnI:=q pnH pnH
abbrev LO:=mz 3 4 2
abbrev c4:=n cT aE
abbrev B1:=w LO c4
abbrev kC:=d mV mV
abbrev kD:=mz 3 9 1
abbrev f2:=b kD kD
abbrev kE:=d f2 f2
abbrev n1:=d dJ s3
abbrev B2:=a n1 n1
abbrev LP:=mz 2 10 1
abbrev bN:=d LP LP
abbrev aW:=a cH bN
abbrev bB:=d LP f1
abbrev cJ:=Y 5 0 0 cH (U bB)
abbrev LQ:=my 2 10 10
abbrev c5:=e LQ aA
abbrev cK:=a cJ c5
abbrev pnJ:=mz 12 20 7
abbrev pnK:=b (e aW (e aW (e aW (e aW cK)))) (b pnJ pnJ)
abbrev LR:=a (c (d (a (p B1 kC) kE) B2) (d B2 B2)) pnK
abbrev B3:=E 1 fP c4
abbrev B4:=O 1 fP B3
abbrev pnL:=my 4 9 8
abbrev B5:=d BT BT
abbrev pnM:=e pnL (f B5 Lq)
abbrev pnN:=f (n B4 (b nS nS)) pnM
abbrev pnO:=my 10 24 13
abbrev pnP:=b pnO pnO
abbrev pnQ:=c (g pnN pnN) (b pnP pnP)
abbrev pnR:=C 4 (q LR LR) (z pnQ pnQ)
abbrev tX:=b (mz 3 7 3) (my 3 7 7)
abbrev n2:=p aF tX
abbrev c6:=a n2 aA
abbrev B6:=c c6 c6
abbrev B7:=mz 6 19 3
abbrev c7:=b B7 B7
abbrev B8:=G 2 hT Lp
abbrev LS:=t a5 B8
abbrev n3:=d aG aG
abbrev n4:=e aG n3
abbrev c8:=a cE cE
abbrev n5:=c c8 c8
abbrev tY:=b n4 n5
abbrev B9:=a tY tY
abbrev pnS:=t (a B6 c7) (a (n LS B9) (a B9 B9))
abbrev h1:=mz 6 9 3
abbrev h2:=b h1 h1
abbrev pnT:=b h1 h2
abbrev pnU:=b (my 6 18 9) (a pnT pnT)
abbrev pnV:=mz 6 18 3
abbrev pnW:=b pnV pnV
abbrev LU:=r nY nY
abbrev n6:=my 5 6 3
abbrev Ca:=b n6 bL
abbrev LV:=b d8 (b sL sL)
abbrev LW:=n Ca LV
abbrev tZ:=b (mz 5 6 5) (my 5 6 6)
abbrev n7:=b n6 n6
abbrev eJ:=f tZ n7
abbrev pnX:=d hQ hQ
abbrev pnY:=c pnS (a (d pnU (b pnW pnW)) (a (d (f LU LU) LW) (d eJ (d (c cH cJ) pnX))))
abbrev Cb:=o pnY pnY
abbrev pnZ:=D 6 Cb Cb
abbrev c9:=y fK a1
abbrev LX:=T 1 dT c9
abbrev f3:=d dU dU
abbrev LY:=a LX f3
abbrev LZ:=n aM cF
abbrev eK:=a LZ a8
abbrev h3:=c eK eK
abbrev n8:=b h3 h3
abbrev pn0:=d n8 n8
abbrev pn1:=c (d (b (E 2 LY (w LY LY)) (a h3 h3)) (a n8 n8)) (a pn0 pn0)
abbrev bC:=r dH plU
abbrev L0:=mz 2 6 2
abbrev kF:=e L0 aG
abbrev kG:=d kF kF
abbrev L1:=d nH nH
abbrev Cc:=b LO LO
abbrev pn2:=p Cc bJ
abbrev L2:=v (n bC kG) (b (v dM (f L1 L1)) (f pn2 pn2))
abbrev Cd:=my 4 12 6
abbrev L3:=b Cd Cd
abbrev eL:=my 2 12 6
abbrev Ce:=d eL eL
abbrev dV:=mr 2 6
abbrev pn3:=w dV dV
abbrev h4:=E 2 dV pn3
abbrev L4:=a h4 jN
abbrev pn4:=mz 6 10 4
abbrev n9:=c BB aA
abbrev t0:=f (b pn4 pn4) n9
abbrev kH:=a dK dK
abbrev L5:=e eL kH
abbrev Cf:=c fH fH
abbrev pn5:=b L5 Cf
abbrev pn6:=p pn5 (f L2 L2)
abbrev dA:=f aQ aQ
abbrev Cg:=e aT dA
abbrev Ch:=f Cg Cg
abbrev Ci:=a h2 Ch
abbrev t1:=c Ci Ci
abbrev pn7:=a t1 t1
abbrev pn8:=b pn7 pn7
abbrev L6:=mz 3 5 1
abbrev t2:=b L6 L6
abbrev t3:=d t2 t2
abbrev eM:=d a5 a5
abbrev f4:=b fX eM
abbrev L7:=r f4 f4
abbrev L8:=n fX L7
abbrev t4:=n fY L8
abbrev Cj:=mz 6 10 3
abbrev f5:=b Cj Cj
abbrev pn9:=f n9 f5
abbrev poA:=f (f (v (C 1 (my 4 6 4) (n A8 K6)) (r t3 t3)) t4) (b pn9 pn9)
abbrev poB:=D 5 (o pn1 pn1) (D 2 (b (a (F 3 L2 (b (l L3 (l Ce (t eL L4))) t0)) pn6) pn8) (C 2 pn8 (g poA poA)))
abbrev q0H:=K 23 (K 12 (K 6 (K 4 (I 1 (i (i (s (s (s (s qZM qZN) (s qZO (s qZP (s qZQ qZR)))) (s (s qZS qZT) (s qZU (s qZV (s qZW qZX))))) (s (s qZY (s qZZ (s qZ0 (s qZ1 qZ2)))) (s (s qZ3 qZ4) (s qZ5 (s qZ6 (s qZ7 (s qZ8 qZ9))))))) (N (V (U (a (b (my 6 12 8) (b pm2 pm2)) (p tS (p tS (e eI pm3)))))))) (N (V (U (a pm5 (f pm6 pm6)))))) (N (V (U (f (c (e (a pm7 h0) pm9) (c pnB pnB)) (f pnE pnE)))))) (N (U (V (U (m pnI pnI)))))) (N (U (V (U pnR))))) (N (U (V (U pnZ))))) (N (U (V (D 11 pnZ poB))))
abbrev poC:=a Kr bI
abbrev t5:=b (my 4 6 6) (mz 4 6 4)
abbrev L9:=e aT t5
abbrev eN:=e bG cS
abbrev t6:=e bG eN
abbrev Ma:=f t6 t6
abbrev poD:=mz 7 11 7
abbrev t7:=b poD (my 7 11 11)
abbrev poE:=a Ma t7
abbrev t8:=mz 4 4 3
abbrev Ck:=b t8 t8
abbrev f6:=d Ck Ck
abbrev t9:=Z 4 0 0 (U (V (U t8))) (V f6)
abbrev poF:=r dO t9
abbrev poG:=d (b (a (c poC (n BD L9)) (e eL (b (my 6 12 12) (mz 6 12 6)))) (b poE poE)) (b (my 7 19 17) (a (r poF poF) (b poD (b t7 t7))))
abbrev Mb:=my 3 4 1
abbrev uA:=b Mb Mb
abbrev Cl:=f c4 uA
abbrev Mc:=e fH hI
abbrev uB:=e bB cJ
abbrev uC:=mr 2 5
abbrev Md:=d uC a0
abbrev eO:=y Md a1
abbrev Me:=e eO cJ
abbrev poH:=mz 12 19 6
abbrev poI:=b poH poH
abbrev poJ:=my 6 10 6
abbrev Cm:=mz 5 7 3
abbrev poK:=b Cm (b Cm Cm)
abbrev Cn:=e (my 3 10 9) (p a6 poK)
abbrev poL:=d cJ cJ
abbrev poM:=a (b poJ Cn) (e cJ poL)
abbrev poN:=a pnU poM
abbrev uD:=v aH aU
abbrev dB:=n aH uD
abbrev Mf:=v aT hV
abbrev uE:=v Mf tY
abbrev Mg:=f uE uE
abbrev poO:=c pnS (a (n dB Mg) (a Mg Mg))
abbrev poP:=F 12 (u (x (g poG poG) (b (b (j (F 1 jT (c (a Cl dA) Mc)) (m (a uB uB) (g Me Me))) (a (c B6 B6) poI)) (c poN poN))) (o poO poO)) (u Cb Cb)
lemma q0P:M 2 1 2 0 0 2 0 1 38 0 0:=Q rfl
lemma q0Q:M 2 1 2 0 0 2 0 1 38 1 0:=Q rfl
lemma q0R:M 2 1 2 0 0 2 0 1 40 0 0:=Q rfl
lemma q0S:M 2 1 2 0 0 2 0 1 40 1 0:=Q rfl
lemma q0T:M 2 1 2 0 0 2 0 1 42 0 0:=Q rfl
lemma q0U:M 2 1 2 0 0 2 0 1 42 1 0:=Q rfl
lemma q0V:M 2 1 2 0 0 2 0 1 44 0 0:=Q rfl
lemma q0W:M 2 1 2 0 0 2 0 1 44 1 0:=Q rfl
lemma q0X:M 2 1 2 0 0 2 0 1 46 0 0:=Q rfl
lemma q0Y:M 2 1 2 0 0 2 0 1 46 1 0:=Q rfl
lemma q0Z:M 2 1 2 0 0 2 0 1 48 0 0:=Q rfl
lemma q00:M 2 1 2 0 0 2 0 1 48 1 0:=Q rfl
lemma q01:M 2 1 2 0 0 2 0 1 50 0 0:=Q rfl
lemma q02:M 2 1 2 0 0 2 0 1 50 1 0:=Q rfl
lemma q03:M 2 1 2 0 0 2 0 1 52 0 0:=Q rfl
lemma q04:M 2 1 2 0 0 2 0 1 52 1 0:=Q rfl
lemma q05:M 3 2 1 0 0 0 3 1 54 0 0:=R rfl
lemma q06:M 3 2 1 0 0 0 3 1 54 0 1:=R rfl
abbrev poQ:=my 2 19 11
lemma q07:M 2 1 2 0 0 2 0 1 57 0 0:=Q rfl
lemma q08:M 2 1 2 0 0 2 0 1 57 1 0:=Q rfl
lemma q09:M 2 1 2 0 0 2 0 1 59 0 0:=Q rfl
lemma q1A:M 2 1 2 0 0 2 0 1 59 1 0:=Q rfl
lemma q1B:M 2 1 2 0 0 2 0 1 61 0 0:=Q rfl
lemma q1C:M 2 1 2 0 0 2 0 1 61 1 0:=Q rfl
lemma q1D:M 3 1 2 0 0 3 0 1 63 0 0:=Q rfl
lemma q1E:M 3 1 2 0 0 3 0 1 63 1 0:=Q rfl
lemma q1F:M 2 1 2 0 0 2 0 1 66 0 0:=Q rfl
lemma q1G:M 2 1 2 0 0 2 0 1 66 1 0:=Q rfl
lemma q1H:M 2 1 2 0 0 2 0 1 68 0 0:=Q rfl
lemma q1I:M 2 1 2 0 0 2 0 1 68 1 0:=Q rfl
lemma q1J:M 2 1 2 0 0 2 0 1 70 0 0:=Q rfl
lemma q1K:M 2 1 2 0 0 2 0 1 70 1 0:=Q rfl
lemma q1L:M 2 2 1 0 0 0 2 1 72 0 0:=R rfl
lemma q1M:M 2 2 1 0 0 0 2 1 72 0 1:=R rfl
lemma q1N:M 3 1 2 0 0 3 0 1 74 0 0:=Q rfl
lemma q1O:M 3 1 2 0 0 3 0 1 74 1 0:=Q rfl
abbrev Cp:=my 3 39 30
abbrev poR:=e dS (e kD (c nM nM))
abbrev Mh:=y hT aH
abbrev poS:=mz 5 6 2
abbrev uF:=Z 6 0 0 (U (V (U fV))) c8
abbrev Cq:=mz 8 8 3
abbrev kI:=v a5 aU
abbrev Mi:=n a5 kI
abbrev Cr:=b Cq (e (a aZ a1) Mi)
abbrev poT:=my 3 9 8
abbrev poU:=b poT n2
abbrev cL:=d cG aA
abbrev Mj:=a poU cL
abbrev Mk:=e (my 3 19 9) Mj
abbrev Ml:=my 9 19 10
abbrev Mm:=mz 5 9 3
abbrev Mn:=b Mm Mm
abbrev poV:=c (C 1 (mz 5 13 3) (a (v uC bJ) tO)) (p dO (b Mm Mn))
abbrev poW:=T 1 a7 eO
abbrev oA:=y bI a1
abbrev kJ:=a oA cH
abbrev uG:=d kJ kJ
abbrev poX:=my 5 6 0
abbrev Mo:=f bL (b poX poX)
abbrev dC:=a BE aA
abbrev uH:=c dC dC
abbrev poY:=W 0 fT fT
abbrev poZ:=p Lv poY
abbrev uI:=f fJ fJ
abbrev Mp:=f poZ uI
abbrev po0:=c cJ cJ
abbrev oB:=f cJ po0
abbrev po1:=f Mp oB
abbrev oC:=a aP dP
abbrev dW:=a oC aA
abbrev Mq:=c dW dW
abbrev uJ:=a eJ f5
abbrev po2:=a Mq uJ
abbrev po3:=c po2 po2
abbrev kK:=my 4 6 2
abbrev uK:=b kK BT
abbrev Mr:=d kK uK
abbrev po4:=mz 3 11 2
abbrev po5:=b po4 po4
abbrev po6:=d po5 po5
abbrev po7:=d po6 po6
abbrev Cs:=a (f Mr Mr) po7
abbrev po8:=d Cs Cs
abbrev oD:=mr 4 6
abbrev Ms:=q dN dN
abbrev po9:=v Ms f6
abbrev Ct:=e kK B5
abbrev ppA:=n uK pmP
abbrev ppB:=my 2 19 5
abbrev ppC:=d ppB ppB
abbrev ppD:=my 2 10 0
abbrev uL:=a eG (d ppD ppD)
abbrev ppE:=a ppC uL
abbrev f7:=a dT cH
abbrev cM:=a cH cH
abbrev eP:=a f7 cM
abbrev Mt:=d eP eP
abbrev uM:=e ppE Mt
abbrev Cu:=f BZ BZ
abbrev oE:=b n6 n7
abbrev h5:=f oE oE
abbrev Mu:=a (e poT (p a6 Cu)) h5
abbrev uN:=a h5 h5
abbrev ppF:=a Mu uN
abbrev ppG:=e uM (d ppF ppF)
abbrev Cv:=d (k po8 (a (r (r (E 2 oD po9) Ct) pl1) (d ppA ppA))) ppG
abbrev ppH:=x Cv Cv
abbrev Mv:=D 6 ppH ppH
abbrev q1T:=K 24 (K 12 (K 6 (K 3 (J 2 (J 1 (h (i (s (i (i (s q0P q0Q) (i (s q0R q0S) (i (s q0T q0U) (s q0V q0W)))) (i (i (s q0X q0Y) (s q0Z q00)) (i (s q01 q02) (i (s q03 q04) (h q05 q06))))) (N (U (V poQ)))) (s (i (i (s q07 q08) (i (s q09 q1A) (i (s q1B q1C) (s q1D q1E)))) (i (i (s q1F q1G) (s q1H q1I)) (i (s q1J q1K) (i (h q1L q1M) (s q1N q1O))))) (N (U (V (my 2 20 11)))))) (N (U (V (U Cp))))) (N (U (V (U (a (g poR (C 1 (my 8 10 5) (c Mh (f bL (b poS poS))))) (a poR (v (n fV uF) Cr)))))))) (N (U (V (U (j (c Mk (b Ml (b Ml Ml))) (F 1 poV poV))))))) (N (U (V (U (b (z (f (c (e poW uG) (a pl3 Mo)) (c uH uH)) (F 1 po1 po1)) (c po3 po3))))))) (N (U (V (U (l Cv Cv)))))) (N (U (V (U Mv))))) (N (U (V (D 12 Mv Mv))))
abbrev Cw:=my 2 63 51
abbrev kL:=d bG bG
abbrev ppI:=a kL sP
abbrev ppJ:=a ppI a2
abbrev Cx:=T 0 cU fL
abbrev Mw:=a Cx Cx
abbrev Cy:=a ppJ (a Mw Mw)
abbrev Cz:=d Cw Cy
abbrev oF:=mz 3 15 1
abbrev h6:=my 3 15 5
abbrev oG:=b oF h6
abbrev kM:=a a4 a4
abbrev Mx:=a kM kM
abbrev oH:=d A6 dM
abbrev ppK:=T 0 oH oH
abbrev ppL:=my 3 63 33
abbrev ppM:=a aV aK
abbrev h7:=a (a ppM aD) j7
abbrev kN:=d ppL h7
abbrev b2:=e aA c2
abbrev CA:=e cG b2
abbrev uO:=e cG CA
abbrev My:=a hX hX
abbrev ppN:=a (a (f (c pmG c2) uO) hX) My
abbrev ppO:=a (a (a (k aE hR) aK) aD) aL
abbrev Mz:=my 3 31 17
abbrev oI:=a ppM aR
abbrev MA:=d oI oI
abbrev CB:=e Mz MA
abbrev h8:=d c1 c1
abbrev uP:=f h8 h8
abbrev kO:=a uP uP
abbrev uQ:=a kO kO
abbrev MB:=a CB uQ
abbrev CC:=e cG c2
abbrev ppP:=f CC CC
abbrev ppQ:=p cL ppP
abbrev CD:=c (c (e ppO kN) MB) (a (a ppQ hX) pmI)
abbrev ppR:=l (l (c (d Cz Cz) (e (a (a oG Mx) (e (my 2 32 20) (a ppK ppK))) kN)) ppN) CD
abbrev ppS:=C 6 ppR ppR
abbrev ppT:=C 12 ppS ppS
abbrev oJ:=my 9 12 9
abbrev CE:=b oJ oJ
abbrev MC:=b oJ (b oJ plO)
abbrev ppU:=b oJ MC
abbrev ppV:=b eE (b Ld Ld)
abbrev MD:=mz 4 5 1
abbrev f8:=b MD MD
abbrev ppW:=n dH f8
abbrev uR:=mz 7 7 3
abbrev ppX:=b uR (b uR uR)
abbrev ME:=b (c b9 ppW) ppX
abbrev ppY:=v (v BO ppV) ME
abbrev kP:=a hV hV
abbrev MF:=c kP kP
abbrev oK:=my 2 12 9
abbrev kQ:=H 3 aF hR
abbrev eQ:=a kQ cF
abbrev ppZ:=e Mc (r (X 0 0 0 n5 (V n5)) tY)
abbrev CF:=f jL jL
abbrev uS:=n bG CF
abbrev MG:=mz 7 10 7
abbrev CG:=b MG (my 7 10 10)
abbrev MH:=a uS CG
abbrev pp0:=b (my 7 19 15) MH
abbrev CH:=y hT dH
abbrev pp1:=mz 3 4 1
abbrev kR:=b KK KK
abbrev MI:=b n7 n7
abbrev oL:=r MI MI
abbrev uT:=b f5 f5
abbrev MJ:=d uT uT
abbrev pp2:=q (b pp0 pp0) (a (r (b (c CH (p (b pp1 pp1) bJ)) kR) oL) MJ)
abbrev CI:=b L5 L5
abbrev MK:=my 6 12 6
abbrev oM:=d b8 aG
abbrev ML:=d oM oM
abbrev pp3:=f (d CI CI) (e Cf (b MK (f ML ML)))
abbrev MM:=mz 6 16 3
abbrev CJ:=b MM (my 6 16 8)
abbrev MN:=a fI dB
abbrev pp4:=a CJ MN
abbrev pp5:=f (t b8 (G 3 aE BH)) kC
abbrev pp6:=a pp5 dQ
abbrev MO:=a hZ a9
abbrev CK:=b (my 3 16 15) MO
abbrev MP:=a tB CK
abbrev MQ:=c (a pp6 hM) (d MP MP)
abbrev pp7:=a mW h2
abbrev pp8:=c pp7 pp7
abbrev uU:=d dV aT
abbrev pp9:=w mU uU
abbrev MR:=E 1 mU pp9
abbrev pqA:=mz 6 8 2
abbrev pqB:=a (f MR sN) (b pqA pqA)
abbrev pqC:=f fQ fQ
abbrev MS:=f pqC pqC
abbrev pqD:=a pqB (a MS MS)
abbrev MT:=a (a b9 b9) aR
abbrev pqE:=e (my 3 32 17) (d MT MT)
abbrev MU:=d pqE pqE
abbrev kS:=b kP kP
abbrev MV:=d kS kS
abbrev pqF:=d MV MV
abbrev oN:=c kS kS
abbrev pqG:=n bH aF
abbrev uV:=r hT pqG
abbrev uW:=O 1 A7 uV
abbrev aX:=Y 3 0 0 fN (U aH)
abbrev CL:=c fN aX
abbrev pqH:=p uW CL
abbrev uX:=n cT aQ
abbrev uY:=a uX dP
abbrev CM:=my 4 10 3
abbrev aY:=Z 6 0 0 (U (V (U fV))) cE
abbrev eR:=Z 6 0 0 (U (V (U fV))) aY
abbrev oO:=r eR eR
abbrev pqI:=g (L 2 pqF (C 2 oN (C 2 MF (F 1 pqH pqH)))) (r (b (f (e uY (b CM (a bC fY))) (f oO oO)) (f LW LW)) pqF)
abbrev pqJ:=A 11 (L 6 (L 2 (L 3 (r (b CE ppU) (b MC MC)) (L 3 (d ppY ppY) (o MF (e (t oK (t oK (t oK eQ))) ppZ)))) (C 1 pp2 pp2)) BS) (C 6 (m (o (a pp3 pp3) (o (c pp4 pp4) MQ)) (b (C 2 (a pp8 pp8) (q pqD pqD)) (c MU MU))) (l pqI pqI))
abbrev pqK:=mr 3 4
abbrev oP:=b BL BL
abbrev f9:=d oP cF
abbrev oQ:=e bG t6
abbrev CN:=e bG oQ
abbrev MW:=b KU Bm
abbrev pqL:=a CA CA
abbrev MX:=n a5 fI
abbrev CO:=b MX MX
abbrev pqM:=a CO CO
abbrev oR:=e fP aQ
abbrev MY:=a oR oR
abbrev h9:=d fP dH
abbrev uZ:=f h9 h9
abbrev oS:=e L0 bL
abbrev pqN:=b oS oS
abbrev pqO:=n uZ pqN
abbrev pqP:=f (v (e m5 MY) (d pqO pqO)) (d CO CO)
abbrev pqQ:=e dV fF
abbrev CP:=f a4 a4
abbrev oT:=d m2 m2
abbrev kT:=n bC oT
abbrev CQ:=f kT kT
abbrev CR:=e f1 bN
abbrev pqR:=f CR CG
abbrev eS:=e pk4 aA
abbrev CS:=d s5 fS
abbrev pqS:=mz 4 5 2
abbrev oU:=b pqS pqS
abbrev kU:=a CS (d oU oU)
abbrev pqT:=e eS kU
abbrev MZ:=e eS pqT
abbrev pqU:=p (b (f pqQ tZ) (n CP CQ)) (b pqR (e eS MZ))
abbrev pqV:=F 1 pqU pqU
abbrev pqW:=mz 10 63 9
abbrev kV:=a sR a3
abbrev pqX:=p mY c1
abbrev b3:=b (mz 3 8 3) (my 3 8 8)
abbrev pqY:=a (a pqX b3) bU
abbrev kW:=v cT aF
abbrev CT:=a kW aV
abbrev CU:=a CT b3
abbrev pqZ:=g CU CU
abbrev CV:=j pqY pqZ
abbrev pq0:=p bV j8
abbrev pq1:=p bJ pq0
abbrev u0:=a (a pq1 jV) pm0
abbrev pq2:=c (l kV CV) u0
abbrev M0:=o pqW pq2
abbrev M1:=d nE nE
abbrev CW:=d hN pkX
abbrev pq3:=e nD CW
abbrev CX:=e nE pq3
abbrev pq4:=c M1 CX
abbrev pq5:=b M0 pq4
abbrev pq6:=C 6 (A 4 (z (c (b (a (f (n pqK f9) (b (mz 6 7 5) CN)) (f MW MW)) pqL) (d pqM pqM)) (F 1 pqP pqP)) (z pqV pqV)) (l pq5 pq5)
abbrev gA:=mz 2 63 1
abbrev M2:=d gA gA
abbrev pq7:=d dM dM
abbrev gB:=a cS pq7
abbrev oV:=a gB (d hG hG)
abbrev pq8:=a oV (d sX sX)
abbrev M3:=e gA (e gA pq8)
abbrev pq9:=e gA M3
abbrev prA:=e gA pq9
abbrev prB:=e gA prA
abbrev prC:=e gA prB
abbrev prD:=b pqW (c M2 prC)
abbrev prE:=b M0 prD
abbrev prF:=x prE prE
abbrev u1:=b (mz 3 31 3) (my 3 31 31)
abbrev prG:=my 3 7 4
abbrev CY:=a (d prG b9) tA
abbrev u2:=a CY j1
abbrev prH:=q cV cV
abbrev prI:=l (e (my 3 63 25) (b (my 3 63 59) (a u1 Bz))) (k (c u2 u2) (a (o (my 6 16 14) (m cV prH)) (a nR nR)))
abbrev prJ:=b prI pq4
abbrev prK:=x prJ prJ
abbrev prL:=D 6 prK prK
lemma q18:M 1 2 2 0 2 0 0 1 77 0 0:=P rfl
lemma q19:M 1 2 2 0 2 0 0 1 78 0 0:=P rfl
abbrev u3:=mz 2 3 2
lemma q2A:M 1 3 3 0 4 0 1 1 79 0 0:=P rfl
lemma q2B:M 1 3 3 0 4 0 1 1 80 0 0:=P rfl
lemma q2C:M 1 3 3 0 4 0 1 1 81 0 0:=P rfl
lemma q2D:M 1 3 3 0 4 0 1 1 82 0 0:=P rfl
lemma q2E:M 1 3 3 0 4 1 0 1 83 0 0:=P rfl
lemma q2F:M 1 3 3 0 4 0 1 1 84 0 0:=P rfl
lemma q2G:M 3 2 1 0 0 0 3 1 85 0 0:=R rfl
lemma q2H:M 3 2 1 0 0 0 3 1 85 0 1:=R rfl
lemma q2I:M 1 3 3 0 4 0 1 1 88 0 0:=P rfl
lemma q2J:M 1 3 3 0 4 0 1 1 89 0 0:=P rfl
lemma q2K:M 1 3 3 0 4 0 1 1 90 0 0:=P rfl
lemma q2L:M 1 3 3 0 4 0 1 1 91 0 0:=P rfl
lemma q2M:M 1 3 3 0 4 0 1 1 92 0 0:=P rfl
lemma q2N:M 1 3 3 0 4 1 0 1 93 0 0:=P rfl
lemma q2O:M 1 3 3 0 4 0 1 1 94 0 0:=P rfl
lemma q2P:M 1 2 2 0 2 0 0 1 95 0 0:=P rfl
lemma q2Q:M 1 2 2 0 2 0 0 1 96 0 0:=P rfl
lemma q2R:M 1 3 3 0 4 0 1 1 97 0 0:=P rfl
lemma q2S:M 1 3 3 0 4 0 1 1 98 0 0:=P rfl
lemma q2T:M 1 3 3 0 4 0 1 1 99 0 0:=P rfl
lemma q2U:M 1 3 3 0 4 0 1 1 100 0 0:=P rfl
lemma q2V:M 1 3 3 0 4 0 1 1 101 0 0:=P rfl
lemma q2W:M 1 3 3 0 4 1 0 1 102 0 0:=P rfl
lemma q2X:M 1 3 3 0 4 0 1 1 103 0 0:=P rfl
lemma q2Y:M 1 3 3 0 4 0 1 1 104 0 0:=P rfl
lemma q2Z:M 1 3 3 0 4 0 1 1 105 0 0:=P rfl
lemma q20:M 1 3 3 0 4 0 1 1 106 0 0:=P rfl
lemma q21:M 1 3 3 0 4 1 0 1 107 0 0:=P rfl
lemma q22:M 1 3 3 0 4 0 1 1 108 0 0:=P rfl
lemma q23:M 1 3 3 0 4 0 1 1 109 0 0:=P rfl
lemma q24:M 1 3 3 0 4 0 1 1 110 0 0:=P rfl
lemma q25:M 1 3 3 0 4 0 1 1 111 0 0:=P rfl
lemma q26:M 1 3 3 0 4 0 1 1 112 0 0:=P rfl
lemma q27:M 1 3 3 0 4 0 1 1 113 0 0:=P rfl
lemma q28:M 1 3 3 0 4 1 0 1 114 0 0:=P rfl
lemma q29:M 1 3 3 0 4 0 1 1 115 0 0:=P rfl
lemma q3A:M 1 2 2 0 2 0 0 1 116 0 0:=P rfl
lemma q3B:M 1 2 2 0 2 0 0 1 117 0 0:=P rfl
lemma q3C:M 1 3 3 0 4 0 1 1 118 0 0:=P rfl
lemma q3D:M 1 3 3 0 4 0 1 1 119 0 0:=P rfl
lemma q3E:M 1 3 3 0 4 0 1 1 120 0 0:=P rfl
lemma q3F:M 1 3 3 0 4 0 1 1 121 0 0:=P rfl
lemma q3G:M 1 3 3 0 4 1 0 1 122 0 0:=P rfl
lemma q3H:M 1 3 3 0 4 0 1 1 123 0 0:=P rfl
lemma q3I:M 3 2 1 0 0 0 3 1 124 0 0:=R rfl
lemma q3J:M 3 2 1 0 0 0 3 1 124 0 1:=R rfl
lemma q3K:M 1 3 3 0 4 0 1 1 127 0 0:=P rfl
lemma q3L:M 1 3 3 0 4 0 1 1 128 0 0:=P rfl
lemma q3M:M 1 3 3 0 4 0 1 1 129 0 0:=P rfl
lemma q3N:M 1 3 3 0 4 0 1 1 130 0 0:=P rfl
lemma q3O:M 1 3 3 0 4 0 1 1 131 0 0:=P rfl
lemma q3P:M 1 3 3 0 4 1 0 1 132 0 0:=P rfl
lemma q3Q:M 1 3 3 0 4 0 1 1 133 0 0:=P rfl
lemma q3R:M 1 2 2 0 2 0 0 1 134 0 0:=P rfl
lemma q3S:M 1 2 2 0 2 0 0 1 135 0 0:=P rfl
lemma q3T:M 1 3 3 0 4 0 1 1 136 0 0:=P rfl
lemma q3U:M 1 3 3 0 4 0 1 1 137 0 0:=P rfl
lemma q3V:M 1 3 3 0 4 0 1 1 138 0 0:=P rfl
lemma q3W:M 1 3 3 0 4 0 1 1 139 0 0:=P rfl
lemma q3X:M 1 3 3 0 4 0 1 1 140 0 0:=P rfl
lemma q3Y:M 1 3 3 0 4 1 0 1 141 0 0:=P rfl
lemma q3Z:M 1 3 3 0 4 0 1 1 142 0 0:=P rfl
lemma q30:M 1 2 2 0 2 0 0 1 143 0 0:=P rfl
lemma q31:M 1 2 2 0 2 0 0 1 144 0 0:=P rfl
lemma q32:M 1 2 2 0 2 0 0 1 145 0 0:=P rfl
lemma q33:M 1 2 2 0 2 0 0 1 146 0 0:=P rfl
lemma q34:M 1 2 2 0 2 0 0 1 147 0 0:=P rfl
lemma q35:M 1 2 2 0 2 0 0 1 148 0 0:=P rfl
lemma q36:M 1 3 3 0 4 0 1 1 149 0 0:=P rfl
lemma q37:M 1 3 3 0 4 0 1 1 150 0 0:=P rfl
lemma q38:M 1 3 3 0 4 0 1 1 151 0 0:=P rfl
lemma q39:M 1 3 3 0 4 0 1 1 152 0 0:=P rfl
lemma q4A:M 1 3 3 0 4 1 0 1 153 0 0:=P rfl
lemma q4B:M 1 3 3 0 4 0 1 1 154 0 0:=P rfl
abbrev oW:=a dJ a9
abbrev iA:=b (mz 3 20 3) (my 3 20 20)
abbrev oX:=a oW iA
abbrev eT:=b (mz 3 39 3) (my 3 39 39)
abbrev M4:=b (my 3 78 75) (a oX eT)
abbrev prM:=mz 6 11 3
abbrev M5:=a sY (b prM prM)
abbrev M6:=b M5 M5
abbrev iB:=my 4 6 3
abbrev oY:=b iB iB
abbrev kX:=t aT h4
abbrev M7:=F 3 sV kX
abbrev CZ:=f hV hV
abbrev M8:=a CZ CZ
abbrev prN:=my 6 39 13
abbrev oZ:=mz 3 39 1
abbrev M9:=b oZ oZ
abbrev dD:=d oZ M9
abbrev prO:=d dD dD
abbrev Na:=b prN prO
abbrev prP:=c (k M6 (b (a (H 3 oY M7) CZ) M8)) Na
abbrev u4:=a kW b9
abbrev prQ:=g u4 u4
abbrev prR:=j eK prQ
abbrev prS:=a c4 dP
abbrev gC:=a prS aA
abbrev kY:=a gC aS
abbrev prT:=g prR kY
abbrev prU:=a eK eK
abbrev C0:=a aV aV
abbrev o0:=a aA C0
abbrev iC:=a prU (a aS o0)
abbrev C1:=a dD dD
abbrev u5:=b kK kK
abbrev kZ:=b (v jK u5) c0
abbrev u6:=b (my 4 5 5) (mz 4 5 4)
abbrev u7:=n jJ u6
abbrev o1:=d aG mV
abbrev Nb:=d u7 o1
abbrev prV:=my 6 20 10
abbrev prW:=b prV uN
abbrev Nc:=mz 2 20 1
abbrev C2:=d Nc Nc
abbrev prX:=a aW C2
abbrev C3:=mz 4 10 2
abbrev Nd:=b (my 4 10 5) C3
abbrev u8:=mz 4 10 1
abbrev gD:=b u8 u8
abbrev iD:=a c5 c5
abbrev prY:=d (a Nd gD) iD
abbrev Nf:=d (d (d prT iC) (e (my 3 78 26) C1)) (a (a (a kZ (e (my 4 12 11) (a Nb Nb))) prW) (d (c prX prX) (a prY prY)))
abbrev q4M:=K 6 (K 6 (s (s (i (i (i (i (s (h (i q18 q19) (N (U (V (U bH))))) (N (U u3))) (i q2A (i q2B (i q2C (i q2D (i q2E q2F)))))) (i (s (h (h q2G q2H) (N (U (V (U aM))))) (N (U (V eC)))) (i q2I (i q2J (i q2K (i q2L (i q2M (i q2N q2O)))))))) (i (i (s (h (i q2P q2Q) (N (U (V (U bH))))) (N (U u3))) (i q2R (i q2S (i q2T (i q2U (i q2V (i q2W q2X))))))) (i (i q2Y (i q2Z (i q20 (i q21 q22)))) (i q23 (i q24 (i q25 (i q26 (i q27 (i q28 q29))))))))) (i (i (i (s (h (i q3A q3B) (N (U (V (U bH))))) (N (U u3))) (i q3C (i q3D (i q3E (i q3F (i q3G q3H)))))) (i (s (h (h q3I q3J) (N (U (V (U aM))))) (N (U (V eC)))) (i q3K (i q3L (i q3M (i q3N (i q3O (i q3P q3Q)))))))) (i (i (s (h (i q3R q3S) (N (U (V (U bH))))) (N (U u3))) (i q3T (i q3U (i q3V (i q3W (i q3X (i q3Y q3Z))))))) (i (s (h (i q30 (i q31 (i q32 q33))) (N (U (V (U sS))))) (N (U (V pj4)))) (i (s (h (i q34 q35) (N (U (V (U bH))))) (N (U u3))) (i q36 (i q37 (i q38 (i q39 (i q4A q4B)))))))))) (N (U (V M4)))) (N (U (V (U (d M4 M4)))))) (N (U (V (U (k prP prP)))))) (N (U (V (U (x Nf Nf)))))
abbrev u9:=y c9 bN
abbrev C4:=g f7 u9
abbrev prZ:=q C4 C4
abbrev Ng:=mz 3 19 1
abbrev gE:=b Ng Ng
abbrev Nh:=d gE gE
abbrev k0:=mr 4 4
abbrev k1:=b k0 m0
abbrev Ni:=d eI eI
abbrev pr0:=d fE fE
abbrev pr1:=g Nh (a (a k1 Ni) pr0)
abbrev dX:=y a7 bN
abbrev pr2:=a dX aW
abbrev pr3:=c pr2 pr2
abbrev o2:=a a7 bN
abbrev vA:=a o2 aW
abbrev o3:=c vA vA
abbrev pr4:=my 3 39 35
abbrev b4:=b (mz 3 19 3) (my 3 19 19)
abbrev pr5:=a C0 C0
abbrev k2:=a b4 pr5
abbrev pr6:=c (b (my 4 39 35) o3) (e (my 3 39 17) (b pr4 k2))
abbrev pr7:=l Nf (b (c (g (C 2 (my 4 39 33) prZ) pr1) (b (my 4 78 67) (a pr3 pr3))) (a pr6 pr6))
abbrev dY:=d nG cY
abbrev o4:=y aY dY
abbrev dZ:=a dY dY
abbrev pr8:=y o4 dZ
abbrev C5:=a dZ dZ
abbrev d0:=a pr8 C5
abbrev eU:=a o4 dZ
abbrev iE:=a eU C5
abbrev pr9:=a d0 iE
abbrev psA:=c pr9 pr9
abbrev C6:=mr 2 10
abbrev C7:=a (e C6 bN) aA
abbrev o5:=g c6 C7
abbrev psB:=l (e (my 3 78 55) psA) (e (g (g gC C7) o5) psA)
abbrev psC:=o psB psB
abbrev psD:=e dJ (c bZ bZ)
abbrev iF:=e f1 a9
abbrev Nj:=b s5 s5
abbrev C8:=d Nj Nj
abbrev gF:=y C8 C8
abbrev k3:=e iF gF
abbrev psE:=a (b psD psD) (d k3 k3)
abbrev vB:=d aU aU
abbrev vC:=r vB vB
abbrev psF:=b n5 n5
abbrev gG:=d eH eH
abbrev psG:=b nN gG
abbrev C9:=r psG psG
abbrev Nk:=k (c psE psE) (f (f (O 3 vC (v M7 psF)) C9) (f C9 C9))
abbrev psH:=o Nk Nk
abbrev b5:=mz 2 11 1
abbrev k4:=d b5 b5
abbrev o6:=a KB k4
abbrev vD:=a o6 aW
abbrev bD:=a dX C2
abbrev aI:=a vD bD
abbrev iG:=g f3 u9
abbrev psI:=w iG iG
abbrev Nl:=mz 4 19 2
abbrev o7:=b Nl Nl
abbrev vE:=mz 4 4 2
abbrev vF:=a (n bT (b vE vE)) u6
abbrev k5:=b C3 C3
abbrev Da:=d aI aI
abbrev Nm:=e aI Da
abbrev gH:=y kJ kJ
abbrev Nn:=mz 2 38 1
abbrev vG:=my 2 38 19
abbrev o8:=d Nn vG
abbrev vH:=Y 19 0 0 gH (U o8)
abbrev psJ:=c vH vH
abbrev k6:=c aA fE
abbrev psK:=mz 6 10 2
abbrev psL:=b psK psK
abbrev psM:=f k6 psL
abbrev psN:=b (c (t aI (g psI (g o7 (a vF k5)))) Nm) (a (c vH psJ) (a (f oB oB) (f (c jS KI) psM)))
abbrev iH:=a oA bN
abbrev o9:=y eO bN
abbrev k7:=g iH o9
abbrev vI:=c iH iH
abbrev k8:=a (e uC dP) oU
abbrev gI:=b (my 4 10 10) (mz 4 10 4)
abbrev No:=a k8 gI
abbrev Db:=my 2 78 39
abbrev psO:=b (mz 3 78 3) (my 3 78 78)
abbrev psP:=e Db psO
abbrev bE:=p aF aS
abbrev eV:=a (a LZ aA) bE
abbrev psQ:=c eV eV
abbrev psR:=b psQ psQ
abbrev iI:=a fN bY
abbrev psS:=a dT iI
abbrev gJ:=a KO psS
abbrev gK:=mz 2 39 1
abbrev gL:=d gK gK
abbrev Dc:=a gJ gL
abbrev Dd:=a aH jS
abbrev pA:=my 2 20 10
abbrev gM:=d Nc pA
abbrev Np:=a Dd gM
abbrev Nq:=d (mz 2 40 1) (my 2 40 20)
abbrev psT:=a Np Nq
abbrev De:=b k0 bC
abbrev psU:=Z 9 1 0 (U (V (U De))) kG
abbrev eW:=d eS eS
abbrev vJ:=c cH cH
abbrev eX:=b j4 vJ
abbrev bF:=d j4 eX
abbrev bO:=a bF eW
abbrev Nr:=a (a psU eW) bO
abbrev k9:=a m2 m2
abbrev Df:=a jR jR
abbrev Ns:=d k9 Df
abbrev vK:=r uA uA
abbrev Nt:=Y 4 0 0 (U (V t8)) (U vK)
abbrev psV:=a Bc Nt
abbrev Nu:=a psV (y Nt Ns)
abbrev Dg:=my 4 8 6
abbrev Nv:=a vK vK
abbrev psW:=d iI iI
abbrev Nw:=a kF kF
abbrev psX:=d psW Nw
abbrev psY:=a (d Dg Nv) psX
abbrev psZ:=q (g Nr Nr) (a (a (g Ns (n uV psV)) Nu) (a psY psY))
abbrev Nx:=x (d (d (g (q k7 k7) (g vI No)) (b psP psP)) (a psR psR)) (o (c Dc (c Dc (c Dc psT))) psZ)
abbrev Ny:=D 6 (o psN psN) Nx
abbrev ps0:=B 12 Ny (D 6 Nx Nx)
abbrev ps1:=C 24 ps0 ps0
abbrev Dh:=b B7 c7
abbrev ps2:=c Dh Dh
abbrev Nz:=y jM bY
abbrev ps3:=q Nz Nz
abbrev vL:=mz 4 6 3
abbrev Di:=c a5 a5
abbrev Dj:=e b8 (b vL Di)
abbrev NA:=a Dj Dj
abbrev NB:=f Cn Cn
abbrev ps4:=a NB NB
abbrev ps5:=my 3 39 36
abbrev Dk:=mz 5 5 3
abbrev ps6:=b Dk (b Dk Dk)
abbrev vM:=a ps6 ps6
abbrev ps7:=a K5 vM
abbrev ps8:=a vM vM
abbrev ps9:=e ps5 (a ps7 ps8)
abbrev ptA:=c ps9 ps9
abbrev ptB:=c ptA ptA
abbrev NC:=a oS oS
abbrev ptC:=b NC (a Mf Mf)
abbrev pB:=c dR dR
abbrev ND:=b pB pB
abbrev Dl:=mz 6 20 3
abbrev vN:=b Dl Dl
abbrev ptD:=a uJ vN
abbrev pC:=f KP a4
abbrev pD:=a pC u6
abbrev ptE:=a pD gI
abbrev ptF:=d aW aW
abbrev vO:=a eS eS
abbrev Dm:=d ptF vO
abbrev NE:=d ptE Dm
abbrev ptG:=g NE NE
abbrev ptH:=j (a (c (a (d (n c3 (d aP aP)) f9) ptC) (a ND ND)) pnK) (m (b ptD ptD) ptG)
abbrev NF:=e dV Bf
abbrev Dn:=n sS bJ
abbrev Do:=b k6 k6
abbrev ptI:=c h3 h3
abbrev Dp:=b ptI ptI
abbrev ptJ:=d iF kU
abbrev ptK:=a ptJ ptJ
abbrev vP:=mr 2 12
abbrev ptL:=d vP eL
abbrev Dq:=d kH kH
abbrev ptM:=z (c ptK ptK) (z oN (m kS (d (w ptL ptL) Dq)))
abbrev ptN:=z (f (c (a (v (b NF Dn) (r fS fS)) Do) n8) Dp) ptM
abbrev ptO:=o ptN ptN
abbrev q42:=K 93 (K 48 (J 24 (K 12 q4M (N (U (V (C 6 pr7 pr7))))) (N (U (V (B 12 (C 6 psC psC) (A 6 psH psH)))))) (N (U (V ps1)))) (N (U (V (B 48 (D 24 (C 12 (C 6 (a (F 3 (f ps2 ps2) (c (c (o (my 5 24 18) (t (my 2 24 15) (g ps3 (a (f jO a4) t5)))) (a NA NA)) ps4)) ptB) (l ptH ptH)) (A 6 ptO ptO)) (D 12 Ny Ny)) ps1))))
abbrev ptP:=o iB B8
abbrev NG:=d oY oY
abbrev ptQ:=b kR kR
abbrev NH:=b MM MM
abbrev ptR:=b NH NH
abbrev NI:=mz 6 32 3
abbrev Dr:=b NI NI
abbrev lA:=a dR bE
abbrev NJ:=d lA lA
abbrev NK:=e (my 3 31 16) NJ
abbrev ptS:=a NK uQ
abbrev ptT:=d (o (my 6 63 32) (a (a (a (v ptP NG) ptQ) ptR) (b Dr Dr))) (d ptS ptS)
abbrev ptU:=x ptT ptT
abbrev ptV:=B 12 pmL (D 6 ptU ptU)
abbrev NL:=mz 5 11 3
abbrev iJ:=a aA a9
abbrev vQ:=y dY dY
abbrev gN:=a vQ dZ
abbrev ptW:=e iJ gN
abbrev NM:=mz 5 39 3
abbrev ptX:=e (my 3 78 71) (a (a (a Br (b NL (b NL NL))) ptW) (b NM (b NM NM)))
abbrev NN:=mz 3 18 1
abbrev ptY:=my 3 18 6
abbrev iK:=b NN ptY
abbrev NO:=mz 3 12 1
abbrev NP:=my 3 12 4
abbrev NQ:=b NO NP
abbrev vR:=a c6 iJ
abbrev ptZ:=c (g iK (a (g a4 nX) NQ)) vR
abbrev pE:=a eO bN
abbrev NR:=a aP tX
abbrev NS:=a aA NR
abbrev lB:=a aR NS
abbrev eY:=c lB lB
abbrev NT:=c eY eY
abbrev pt0:=mz 3 18 2
abbrev vS:=c (b pt0 pt0) aR
abbrev pt1:=a vS vS
abbrev pt2:=b vS vS
abbrev Ds:=mz 2 12 1
abbrev pt3:=t Ds L4
abbrev Dt:=b vL (c fN fN)
abbrev pF:=d vL Dt
abbrev pt4:=a pF kG
abbrev pt5:=d pt3 pt4
abbrev NU:=a kJ cM
abbrev NV:=e (my 2 39 29) NU
abbrev lC:=d lB NV
abbrev pt6:=a lC lC
abbrev pt7:=d (k (b pt1 pt1) (k pt2 (a pt5 (b NC NC)))) (d pt6 pt6)
abbrev pt8:=G 3 aM hR
abbrev pt9:=a (a pt8 c1) aA
abbrev puA:=c pt9 o0
abbrev NW:=b eY eY
abbrev puB:=c (d (b (k M5 puA) eY) NW) (d NW NW)
abbrev Du:=o puB puB
abbrev puC:=u Du Du
abbrev puD:=mz 4 15 2
abbrev puE:=b puD puD
abbrev puF:=a BX Bt
abbrev Dv:=a dN bI
abbrev Dw:=y Dv cA
abbrev puG:=a Dw eB
abbrev puH:=j (g puE puF) (w puG puG)
abbrev puI:=t kV puH
abbrev Dx:=a plA aD
abbrev vT:=a Dx aL
abbrev NX:=c vT vT
abbrev puJ:=my 3 14 0
abbrev puK:=c cZ (b puJ puJ)
abbrev iL:=b oF oF
abbrev lD:=d oF iL
abbrev Dy:=e h6 lD
abbrev puL:=n aQ Dy
abbrev puM:=a nN nN
abbrev vU:=a puM puM
abbrev vV:=b vU vU
abbrev puN:=c (b puI NX) (a (a (b puK puK) (d puL puL)) vV)
abbrev puO:=my 2 9 0
abbrev puP:=d puO puO
abbrev vW:=a a5 puP
abbrev puQ:=my 2 32 8
abbrev puR:=d puQ puQ
abbrev iM:=a (a vW pj0) puR
abbrev NY:=e iM (a Dx hL)
abbrev NZ:=c NY (b (mz 7 63 3) (my 7 63 27))
abbrev puS:=a NZ NZ
abbrev N0:=mz 12 15 5
abbrev puT:=b N0 (b N0 N0)
abbrev vX:=b Cd hI
abbrev puU:=c vX vX
abbrev N1:=my 9 12 5
abbrev Dz:=b N1 (b N1 N1)
abbrev puV:=a (f vX Dz) (f Dz Dz)
abbrev puW:=C 6 puS (k (k (a puT (f puU puU)) MQ) (k puV MQ))
abbrev N2:=a aY aY
abbrev pG:=a N2 N2
abbrev N3:=a pG pG
abbrev vY:=a (a (a aY bZ) (a bZ bZ)) N3
abbrev DA:=a b9 b3
abbrev N4:=a DA bU
abbrev puX:=a N4 fR
abbrev cN:=b (my 3 63 60) puX
abbrev N5:=d cN cN
abbrev puY:=c (d vY cN) N5
abbrev puZ:=my 6 63 14
abbrev N6:=T 1 cB kA
abbrev pu0:=E 2 N6 (w N6 N6)
abbrev pu1:=g CT CT
abbrev lE:=a (e cT cU) aV
abbrev gO:=a lE aK
abbrev pu2:=g pu1 gO
abbrev pu3:=a aD MO
abbrev pu4:=C 6 (b NZ puY) (b (u (b puZ puZ) (k pu0 (c pu2 pu3))) puY)
abbrev pu5:=d cB cB
abbrev pu6:=e d9 pu5
abbrev N7:=mz 6 15 2
abbrev N8:=b N7 N7
abbrev pu7:=mz 3 30 1
abbrev pu8:=b pu7 pu7
abbrev pH:=c tD pu8
abbrev pu9:=my 6 32 16
abbrev DB:=my 6 10 5
abbrev pvA:=a kZ (b DB h5)
abbrev pvB:=a pvA pvA
abbrev bP:=a nB aK
abbrev lF:=a bP aD
abbrev pvC:=a lF aL
abbrev pvD:=H 3 (r KZ KZ) nK
abbrev pvE:=k NJ (a (a pvD j3) tF)
abbrev pvF:=t pvC pvE
abbrev DC:=a (a tX aK) aD
abbrev b6:=a DC aL
abbrev N9:=d b6 b6
abbrev Oa:=e b6 N9
abbrev DD:=a hR aQ
abbrev pvG:=a DD b3
abbrev pvH:=o (my 3 32 30) (a pvG bU)
abbrev Ob:=k u2 pvH
abbrev pvI:=a Ob cN
abbrev Oc:=a cN cN
abbrev Od:=E 6 (a (a (b (a pu6 N8) pH) (b pu9 fO)) (a pvB pvB)) (o (a pvF Oa) (c pvI Oc))
abbrev vZ:=a CT aK
abbrev DE:=g vZ vZ
abbrev pvJ:=j lF DE
abbrev pvK:=p mY aV
abbrev pvL:=a (a pvK aK) aD
abbrev Oe:=a aK hP
abbrev DF:=a aD Oe
abbrev Of:=a pvL DF
abbrev Og:=e hN eD
abbrev DG:=a aV a9
abbrev pvM:=a j1 j1
abbrev v0:=a (a (b (my 3 15 14) DG) j1) pvM
abbrev pvN:=d (d (g pvJ Of) (a vT vT)) (a Og (e (my 3 63 22) v0))
abbrev pvO:=u Od (t pvN (x (e (my 2 126 99) (a NY NY)) pvN))
abbrev pvP:=C 12 pvO pvO
abbrev v1:=a aQ aK
abbrev b7:=e Lw aG
abbrev v2:=a aX b7
abbrev v3:=a b7 v2
abbrev pI:=a (e (my 2 12 11) v1) v3
abbrev q5F:=I 375 (I 189 (J 92 (I 46 (I 25 qYA qYR) qZL) (K 46 q0H (N (U (C 23 poP poP))))) (K 93 (J 48 q1T (N (U (C 24 ppT ppT)))) (N (C 49 (B 22 pqJ pqJ) (B 24 (D 12 pq6 (D 6 prF prF)) (D 12 prL prL)))))) (J 186 q42 (N (U (C 93 (F 45 (F 24 ptV ptV) (B 24 (B 12 (D 6 (o (c ptX ptX) (b (q (g ptZ ptZ) (g (c gH vH) (e (a pE cM) (a (a cJ cJ) cK)))) (a NT NT))) (x pt7 pt7)) (A 6 Du Du)) (A 12 puC puC))) (B 45 (B 24 (D 12 (C 6 (k puN puN) puW) (A 6 pu4 pu4)) pvP) (B 24 (D 12 (C 6 (b (j (g (c pI (c pI pI)) sW) (g sW sW)) puS) puW) (D 6 Od Od)) pvP))))))
lemma q5G:M 1 3 3 0 4 1 0 1 155 0 0:=P rfl
lemma q5H:M 1 3 3 0 4 1 0 1 156 0 0:=P rfl
lemma q5I:M 1 3 3 0 4 0 1 1 157 0 0:=P rfl
lemma q5J:M 1 3 3 0 4 1 0 1 158 0 0:=P rfl
lemma q5K:M 1 3 3 0 4 1 0 1 159 0 0:=P rfl
lemma q5L:M 1 3 3 0 4 1 0 1 160 0 0:=P rfl
lemma q5M:M 1 3 3 0 4 1 0 1 161 0 0:=P rfl
lemma q5N:M 1 3 3 0 4 0 1 1 162 0 0:=P rfl
lemma q5O:M 1 3 3 0 4 1 0 1 163 0 0:=P rfl
lemma q5P:M 1 3 3 0 4 1 0 1 164 0 0:=P rfl
lemma q5Q:M 1 3 3 0 4 1 0 1 165 0 0:=P rfl
lemma q5R:M 1 3 3 0 4 0 1 1 166 0 0:=P rfl
lemma q5S:M 1 3 3 0 4 1 0 1 167 0 0:=P rfl
lemma q5T:M 1 3 3 0 4 0 1 1 168 0 0:=P rfl
lemma q5U:M 1 3 3 0 4 1 0 1 169 0 0:=P rfl
lemma q5V:M 1 3 3 0 4 1 0 1 170 0 0:=P rfl
lemma q5W:M 1 3 3 0 4 1 0 1 171 0 0:=P rfl
lemma q5X:M 1 3 3 0 4 1 0 1 172 0 0:=P rfl
lemma q5Y:M 1 3 3 0 4 0 1 1 173 0 0:=P rfl
lemma q5Z:M 1 3 3 0 4 1 0 1 174 0 0:=P rfl
lemma q50:M 1 3 3 0 4 1 0 1 175 0 0:=P rfl
lemma q51:M 1 3 3 0 4 0 1 1 176 0 0:=P rfl
lemma q52:M 1 3 3 0 4 1 0 1 177 0 0:=P rfl
lemma q53:M 1 3 3 0 4 1 0 1 178 0 0:=P rfl
lemma q54:M 1 3 3 0 4 1 0 1 179 0 0:=P rfl
lemma q55:M 1 3 3 0 4 1 0 1 180 0 0:=P rfl
lemma q56:M 1 3 3 0 4 0 1 1 181 0 0:=P rfl
lemma q57:M 1 3 3 0 4 1 0 1 182 0 0:=P rfl
lemma q58:M 1 3 3 0 4 1 0 1 183 0 0:=P rfl
lemma q59:M 1 3 3 0 4 1 0 1 184 0 0:=P rfl
lemma q6A:M 1 3 3 0 4 0 1 1 185 0 0:=P rfl
lemma q6B:M 1 3 3 0 4 1 0 1 186 0 0:=P rfl
lemma q6C:M 1 3 3 0 4 0 1 1 187 0 0:=P rfl
lemma q6D:M 1 3 3 0 4 1 0 1 188 0 0:=P rfl
lemma q6E:M 1 3 3 0 4 1 0 1 189 0 0:=P rfl
lemma q6F:M 1 3 3 0 4 1 0 1 190 0 0:=P rfl
lemma q6G:M 1 3 3 0 4 1 0 1 191 0 0:=P rfl
lemma q6H:M 1 3 3 0 4 0 1 1 192 0 0:=P rfl
lemma q6I:M 1 3 3 0 4 1 0 1 193 0 0:=P rfl
lemma q6J:M 1 3 3 0 4 1 0 1 194 0 0:=P rfl
lemma q6K:M 1 3 3 0 4 0 1 1 195 0 0:=P rfl
lemma q6L:M 1 3 3 0 4 1 0 1 196 0 0:=P rfl
lemma q6M:M 1 3 3 0 4 1 0 1 197 0 0:=P rfl
lemma q6N:M 1 3 3 0 4 1 0 1 198 0 0:=P rfl
lemma q6O:M 1 3 3 0 4 1 0 1 199 0 0:=P rfl
lemma q6P:M 1 3 3 0 4 0 1 1 200 0 0:=P rfl
lemma q6Q:M 1 3 3 0 4 1 0 1 201 0 0:=P rfl
lemma q6R:M 1 3 3 0 4 1 0 1 202 0 0:=P rfl
lemma q6S:M 1 3 3 0 4 1 0 1 203 0 0:=P rfl
lemma q6T:M 1 3 3 0 4 0 1 1 204 0 0:=P rfl
lemma q6U:M 1 3 3 0 4 1 0 1 205 0 0:=P rfl
lemma q6V:M 1 3 3 0 4 0 1 1 206 0 0:=P rfl
lemma q6W:M 1 3 3 0 4 1 0 1 207 0 0:=P rfl
lemma q6X:M 1 3 3 0 4 1 0 1 208 0 0:=P rfl
lemma q6Y:M 1 3 3 0 4 1 0 1 209 0 0:=P rfl
lemma q6Z:M 1 3 3 0 4 1 0 1 210 0 0:=P rfl
lemma q60:M 1 3 3 0 4 0 1 1 211 0 0:=P rfl
lemma q61:M 1 3 3 0 4 1 0 1 212 0 0:=P rfl
lemma q62:M 1 3 3 0 4 1 0 1 213 0 0:=P rfl
lemma q63:M 1 3 3 0 4 0 1 1 214 0 0:=P rfl
lemma q64:M 1 3 3 0 4 1 0 1 215 0 0:=P rfl
lemma q65:M 1 3 3 0 4 1 0 1 216 0 0:=P rfl
lemma q66:M 1 3 3 0 4 1 0 1 217 0 0:=P rfl
lemma q67:M 1 3 3 0 4 1 0 1 218 0 0:=P rfl
lemma q68:M 1 3 3 0 4 1 0 1 219 0 0:=P rfl
lemma q69:M 1 3 3 0 4 0 1 1 220 0 0:=P rfl
lemma q7A:M 1 3 3 0 4 1 0 1 221 0 0:=P rfl
lemma q7B:M 1 3 3 0 4 1 0 1 222 0 0:=P rfl
lemma q7C:M 1 3 3 0 4 1 0 1 223 0 0:=P rfl
lemma q7D:M 1 3 3 0 4 0 1 1 224 0 0:=P rfl
lemma q7E:M 1 3 3 0 4 1 0 1 225 0 0:=P rfl
lemma q7F:M 1 3 3 0 4 0 1 1 226 0 0:=P rfl
lemma q7G:M 1 3 3 0 4 1 0 1 227 0 0:=P rfl
lemma q7H:M 1 3 3 0 4 1 0 1 228 0 0:=P rfl
lemma q7I:M 1 3 3 0 4 1 0 1 229 0 0:=P rfl
lemma q7J:M 1 3 3 0 4 1 0 1 230 0 0:=P rfl
lemma q7K:M 1 3 3 0 4 0 1 1 231 0 0:=P rfl
lemma q7L:M 1 3 3 0 4 1 0 1 232 0 0:=P rfl
lemma q7M:M 1 3 3 0 4 1 0 1 233 0 0:=P rfl
lemma q7N:M 1 3 3 0 4 0 1 1 234 0 0:=P rfl
lemma q7O:M 1 3 3 0 4 1 0 1 235 0 0:=P rfl
lemma q7P:M 1 3 3 0 4 1 0 1 236 0 0:=P rfl
lemma q7Q:M 1 3 3 0 4 1 0 1 237 0 0:=P rfl
lemma q7R:M 1 3 3 0 4 1 0 1 238 0 0:=P rfl
lemma q7S:M 1 3 3 0 4 0 1 1 239 0 0:=P rfl
lemma q7T:M 1 3 3 0 4 1 0 1 240 0 0:=P rfl
lemma q7U:M 1 3 3 0 4 1 0 1 241 0 0:=P rfl
lemma q7V:M 1 3 3 0 4 1 0 1 242 0 0:=P rfl
lemma q7W:M 1 3 3 0 4 0 1 1 243 0 0:=P rfl
lemma q7X:M 1 3 3 0 4 1 0 1 244 0 0:=P rfl
lemma q7Y:M 1 3 3 0 4 0 1 1 245 0 0:=P rfl
lemma q7Z:M 1 3 3 0 4 1 0 1 246 0 0:=P rfl
lemma q70:M 1 3 3 0 4 1 0 1 247 0 0:=P rfl
lemma q71:M 1 3 3 0 4 1 0 1 248 0 0:=P rfl
lemma q72:M 1 3 3 0 4 1 0 1 249 0 0:=P rfl
lemma q73:M 1 3 3 0 4 0 1 1 250 0 0:=P rfl
lemma q74:M 1 3 3 0 4 1 0 1 251 0 0:=P rfl
lemma q75:M 1 3 3 0 4 1 0 1 252 0 0:=P rfl
lemma q76:M 1 3 3 0 4 1 0 1 253 0 0:=P rfl
lemma q77:M 1 3 3 0 4 0 1 1 254 0 0:=P rfl
lemma q78:M 1 3 3 0 4 1 0 1 255 0 0:=P rfl
lemma q79:M 1 3 3 0 4 0 1 1 256 0 0:=P rfl
lemma q8A:M 1 3 3 0 4 1 0 1 257 0 0:=P rfl
lemma q8B:M 1 3 3 0 4 1 0 1 258 0 0:=P rfl
lemma q8C:M 1 3 3 0 4 1 0 1 259 0 0:=P rfl
lemma q8D:M 1 3 3 0 4 0 1 1 260 0 0:=P rfl
lemma q8E:M 1 3 3 0 4 1 0 1 261 0 0:=P rfl
lemma q8F:M 1 3 3 0 4 1 0 1 262 0 0:=P rfl
lemma q8G:M 1 3 3 0 4 1 0 1 263 0 0:=P rfl
lemma q8H:M 1 3 3 0 4 0 1 1 264 0 0:=P rfl
lemma q8I:M 1 3 3 0 4 1 0 1 265 0 0:=P rfl
lemma q8J:M 1 3 3 0 4 0 1 1 266 0 0:=P rfl
lemma q8K:M 1 3 3 0 4 1 0 1 267 0 0:=P rfl
lemma q8L:M 1 3 3 0 4 1 0 1 268 0 0:=P rfl
lemma q8M:M 1 3 3 0 4 1 0 1 269 0 0:=P rfl
lemma q8N:M 1 3 3 0 4 0 1 1 270 0 0:=P rfl
lemma q8O:M 1 3 3 0 4 1 0 1 271 0 0:=P rfl
lemma q8P:M 1 3 3 0 4 1 0 1 272 0 0:=P rfl
lemma q8Q:M 1 3 3 0 4 0 1 1 273 0 0:=P rfl
lemma q8R:M 1 3 3 0 4 1 0 1 274 0 0:=P rfl
lemma q8S:M 1 3 3 0 4 1 0 1 275 0 0:=P rfl
lemma q8T:M 1 3 3 0 4 1 0 1 276 0 0:=P rfl
lemma q8U:M 1 3 3 0 4 1 0 1 277 0 0:=P rfl
lemma q8V:M 1 3 3 0 4 0 1 1 278 0 0:=P rfl
lemma q8W:M 1 3 3 0 4 1 0 1 279 0 0:=P rfl
lemma q8X:M 1 3 3 0 4 1 0 1 280 0 0:=P rfl
lemma q8Y:M 1 3 3 0 4 1 0 1 281 0 0:=P rfl
lemma q8Z:M 1 3 3 0 4 0 1 1 282 0 0:=P rfl
lemma q80:M 1 3 3 0 4 1 0 1 283 0 0:=P rfl
lemma q81:M 1 3 3 0 4 0 1 1 284 0 0:=P rfl
lemma q82:M 1 3 3 0 4 1 0 1 285 0 0:=P rfl
lemma q83:M 1 3 3 0 4 1 0 1 286 0 0:=P rfl
lemma q84:M 1 3 3 0 4 1 0 1 287 0 0:=P rfl
lemma q85:M 1 3 3 0 4 1 0 1 288 0 0:=P rfl
lemma q86:M 1 3 3 0 4 0 1 1 289 0 0:=P rfl
lemma q87:M 1 3 3 0 4 1 0 1 290 0 0:=P rfl
lemma q88:M 1 3 3 0 4 1 0 1 291 0 0:=P rfl
lemma q89:M 1 3 3 0 4 0 1 1 292 0 0:=P rfl
lemma q9A:M 1 3 3 0 4 1 0 1 293 0 0:=P rfl
lemma q9B:M 1 3 3 0 4 1 0 1 294 0 0:=P rfl
lemma q9C:M 1 3 3 0 4 1 0 1 295 0 0:=P rfl
lemma q9D:M 1 3 3 0 4 1 0 1 296 0 0:=P rfl
lemma q9E:M 1 3 3 0 4 1 0 1 297 0 0:=P rfl
lemma q9F:M 1 3 3 0 4 0 1 1 298 0 0:=P rfl
lemma q9G:M 1 3 3 0 4 1 0 1 299 0 0:=P rfl
lemma q9H:M 1 3 3 0 4 1 0 1 300 0 0:=P rfl
lemma q9I:M 1 3 3 0 4 1 0 1 301 0 0:=P rfl
lemma q9J:M 1 3 3 0 4 0 1 1 302 0 0:=P rfl
lemma q9K:M 1 3 3 0 4 1 0 1 303 0 0:=P rfl
lemma q9L:M 1 3 3 0 4 0 1 1 304 0 0:=P rfl
lemma q9M:M 1 3 3 0 4 1 0 1 305 0 0:=P rfl
lemma q9N:M 1 3 3 0 4 1 0 1 306 0 0:=P rfl
lemma q9O:M 1 3 3 0 4 1 0 1 307 0 0:=P rfl
lemma q9P:M 1 3 3 0 4 1 0 1 308 0 0:=P rfl
lemma q9Q:M 1 3 3 0 4 0 1 1 309 0 0:=P rfl
abbrev lG:=b (mz 3 38 3) (my 3 38 38)
abbrev Oh:=a uY aA
abbrev eZ:=g b4 Oh
abbrev Oi:=g lG eZ
abbrev pJ:=n cT aP
abbrev DH:=a pJ dP
abbrev v4:=g b4 (a DH aA)
abbrev Oj:=a v4 eT
abbrev pvQ:=g Oi Oj
abbrev iN:=a a7 cH
abbrev e0:=a fW aW
abbrev Ok:=a (a iN iN) e0
abbrev DI:=a fW cM
abbrev pK:=a Ok (a DI DI)
abbrev Ol:=my 2 155 93
abbrev lH:=a o2 o2
abbrev lI:=a (a lH e0) aI
abbrev DJ:=a dC b4
abbrev Om:=g eZ eZ
abbrev pvR:=my 3 155 75
abbrev pvS:=b pvR pvR
abbrev pvT:=c (o (my 3 155 131) (j (g DJ eZ) Om)) (d pvS pvS)
abbrev DK:=g c6 Oh
abbrev On:=a c4 aV
abbrev DL:=a On aA
abbrev DM:=a DL tT
abbrev pvU:=g DM DM
abbrev pL:=a eF aS
abbrev bQ:=a aJ pL
abbrev aB:=a oW aS
abbrev pvV:=a prU aB
abbrev pvW:=b (c (j (g aJ DK) pvU) (a bQ (a pL pL))) (a (c pvV pvV) Nm)
abbrev pvX:=l pvW pvW
abbrev Oo:=C 6 pvX pvX
abbrev q9W:=K 12 (J 6 (s (K 4 (i (i (i (i (i (i q5G (i q5H q5I)) (i q5J (i q5K (i q5L (i q5M q5N))))) (i (i q5O (i q5P (i q5Q q5R))) (i (i q5S q5T) (i q5U (i q5V (i q5W (i q5X q5Y))))))) (i (i (i q5Z (i q50 q51)) (i q52 (i q53 (i q54 (i q55 q56))))) (i (i q57 (i q58 (i q59 q6A))) (i (i q6B q6C) (i q6D (i q6E (i q6F (i q6G q6H)))))))) (i (i (i (i q6I (i q6J q6K)) (i q6L (i q6M (i q6N (i q6O q6P))))) (i (i q6Q (i q6R (i q6S q6T))) (i (i q6U q6V) (i q6W (i q6X (i q6Y (i q6Z q60))))))) (i (i (i q61 (i q62 q63)) (i q64 (i q65 (i q66 (i q67 (i q68 q69)))))) (i (i q7A (i q7B (i q7C q7D))) (i (i q7E q7F) (i q7G (i q7H (i q7I (i q7J q7K))))))))) (i (i (i (i (i q7L (i q7M q7N)) (i q7O (i q7P (i q7Q (i q7R q7S))))) (i (i q7T (i q7U (i q7V q7W))) (i (i q7X q7Y) (i q7Z (i q70 (i q71 (i q72 q73))))))) (i (i (i q74 (i q75 (i q76 q77))) (i (i q78 q79) (i q8A (i q8B (i q8C q8D))))) (i (i q8E (i q8F (i q8G q8H))) (i (i q8I q8J) (i q8K (i q8L (i q8M q8N))))))) (i (i (i (i q8O (i q8P q8Q)) (i q8R (i q8S (i q8T (i q8U q8V))))) (i (i q8W (i q8X (i q8Y q8Z))) (i (i q80 q81) (i q82 (i q83 (i q84 (i q85 q86))))))) (i (i (i q87 (i q88 q89)) (i q9A (i q9B (i q9C (i q9D (i q9E q9F)))))) (i (i q9G (i q9H (i q9I q9J))) (i (i q9K q9L) (i q9M (i q9N (i q9O (i q9P q9Q)))))))))) (N (U (V (D 2 pvQ pvQ))))) (N (U (V (e (d (my 2 155 124) pK) (b (my 5 155 93) (e Ol (e Ol (e Ol lI))))))))) (N (U (V (o pvT pvT))))) (N (U (V (U Oo))))
abbrev lJ:=e dU tW
abbrev Op:=e dU lJ
abbrev pvY:=e dU Op
abbrev pvZ:=c Op (c kB pvY)
abbrev pv0:=b (mz 15 19 12) pvZ
abbrev pv1:=b f0 nF
abbrev pv2:=b f0 pv1
abbrev pM:=d (my 2 9 7) oA
abbrev DN:=d pM pM
abbrev pv3:=v aT tZ
abbrev pN:=d s3 s3
abbrev Oq:=e f0 pN
abbrev pv4:=F 1 (f (c pv2 DN) (c DN DN)) (f (C 1 (my 6 10 8) (f (f c3 aQ) pv3)) (f Oq Oq))
abbrev Os:=c nZ nZ
abbrev lK:=d bB eG
abbrev v5:=W 0 hD cI
abbrev lL:=X 5 0 0 fM (V cW)
abbrev Ot:=b fM lL
abbrev Ou:=b fM Ot
abbrev pv5:=Z 0 0 0 (U (V (U s7))) (V (U s7))
abbrev pv6:=f pv5 pv5
abbrev Ov:=d dW dW
abbrev DO:=d aV aV
abbrev Ow:=a nK DO
abbrev pv7:=a h8 h8
abbrev Ox:=my 2 39 27
abbrev pv8:=e Ox eP
abbrev bR:=a iN cM
abbrev DP:=c bR bR
abbrev pv9:=c DP DP
abbrev pwA:=my 3 38 35
abbrev Oy:=b (mz 3 12 3) (my 3 12 12)
abbrev pwB:=a nB Oy
abbrev pwC:=b (my 3 19 18) pwB
abbrev pwD:=a pwC (a cL cL)
abbrev pwE:=a (b pwA (a oW b4)) pwD
abbrev DQ:=e (my 3 77 33) pwE
abbrev Oz:=a (p j2 Dt) eX
abbrev pwF:=v h9 j2
abbrev OA:=a pwF pwF
abbrev DR:=a n1 OA
abbrev OB:=a OA OA
abbrev pO:=g iH pE
abbrev OC:=g lH pO
abbrev aN:=a iH aW
abbrev OD:=a lH aN
abbrev pwG:=e OC (d OD OD)
abbrev OE:=C 1 pwG pwG
abbrev OF:=b (my 6 39 23) eY
abbrev OG:=a aN bD
abbrev OH:=y Kq aZ
abbrev DS:=a OH a1
abbrev v6:=y DS bN
abbrev dE:=g f3 v6
abbrev iO:=a (n bT jR) u6
abbrev pwH:=a iO k5
abbrev DT:=g o7 pwH
abbrev pwI:=mz 3 20 2
abbrev OI:=b pwI pwI
abbrev lM:=a c4 cF
abbrev lN:=g lM lM
abbrev DU:=mz 3 19 2
abbrev DV:=b DU DU
abbrev OJ:=d gC DV
abbrev pwJ:=a OJ OB
abbrev pwK:=g (j DR (D 2 OI lN)) pwJ
abbrev gP:=a dW iJ
abbrev OK:=a gP gP
abbrev OL:=d OK OK
abbrev DW:=c pwK OL
abbrev DX:=c e0 e0
abbrev v7:=c DX DX
abbrev DY:=b (my 8 39 33) v7
abbrev pwL:=T 1 dT eO
abbrev pwM:=a c8 c8
abbrev v8:=a uF pwM
abbrev OM:=e (E 1 (my 2 19 12) pwL) (c v8 v8)
abbrev DZ:=mz 8 20 7
abbrev v9:=Z 1 0 0 (U (V hB)) (V hB)
abbrev D0:=c dN v9
abbrev pwN:=Z 2 1 0 D0 (V jP)
abbrev wA:=mz 6 6 6
abbrev pwO:=f pwN (p aH (X 0 0 0 wA (V wA)))
abbrev pwP:=g pwO pwO
abbrev pwQ:=d gP gP
abbrev pwR:=b (c (j OM (C 2 DZ pwP)) (c pwQ pwQ)) (b (my 16 39 33) (c v7 v7))
abbrev pwS:=A 12 (u (k (C 2 (a pv0 pv0) (g pv4 pv4)) (l (d (a Os (a (c h0 h0) (e bB lK))) (a (e (my 5 19 15) (a (n v5 Ou) (a Ou Ou))) (a pv6 pv6))) (b (c (k Ov (a Ow pv7)) (d pv8 pv8)) (b (my 8 39 30) pv9)))) (B 4 (D 2 (d DQ (a (a Oz Oz) (a DR OB))) OE) (D 2 OE OE))) (u (l (x (a OF OF) (b (t OG (g (w dE dE) DT)) (a eY eY))) (b DW (a DY DY))) (k pwR pwR))
abbrev ON:=C 23 pwS pwS
abbrev pwT:=c pM pM
abbrev wB:=my 2 10 7
abbrev pwU:=E 1 wB eO
abbrev pwV:=my 3 10 3
abbrev OO:=f (c pwU (b pwV pwV)) uI
abbrev pwW:=F 1 (f pwT pwT) OO
abbrev pwX:=b nW nW
abbrev pP:=b nW pwX
abbrev OP:=b pP pP
abbrev D1:=n kZ tY
abbrev pwY:=f OP (r D1 D1)
abbrev pwZ:=b (F 1 pwW pwW) (f pwY pwY)
abbrev pw0:=D 10 poB (C 6 (z pwZ pwZ) pnR)
abbrev D2:=my 6 9 3
abbrev cO:=d kD f2
abbrev OQ:=b D2 (d cO cO)
abbrev pw1:=f (F 3 NG (t iB (x iB ptP))) OQ
abbrev OR:=my 3 9 4
abbrev pw2:=e OR poU
abbrev pw3:=d pw2 pw2
abbrev D3:=my 3 8 7
abbrev pw4:=e D3 (n cC Bq)
abbrev OS:=r kZ kZ
abbrev pQ:=v pw4 OS
abbrev pw5:=c hZ hZ
abbrev pw6:=e aH aX
abbrev pR:=a aU aU
abbrev pS:=d jU jU
abbrev wC:=e pR pS
abbrev pw7:=e jU wC
abbrev pw8:=f pw7 pw7
abbrev OT:=r (r (b pw1 (f pw3 pw3)) (r pQ pQ)) (b (f (c jS (p pw5 pw6)) jT) (b pw8 pw8))
abbrev pw9:=my 10 12 5
abbrev OU:=b pw9 pw9
abbrev OV:=b OU OU
abbrev OW:=p jY aX
abbrev pxA:=b CM CM
abbrev pxB:=d OW (d pxA pxA)
abbrev pxC:=L 2 (b OV OV) (C 2 OV (F 1 pxB pxB))
abbrev pxD:=mz 4 9 2
abbrev D4:=b pxD pxD
abbrev pxE:=t e0 (j (g D4 k8) (w u9 u9))
abbrev D5:=c pL pL
abbrev pxF:=b pxE D5
abbrev gQ:=d eM eM
abbrev D6:=f gQ gQ
abbrev iP:=n fX D6
abbrev D7:=b s5 Nj
abbrev wD:=a D7 D7
abbrev pxG:=d wD wD
abbrev pxH:=a iP pxG
abbrev OX:=d fX f4
abbrev pxI:=e fX OX
abbrev wE:=f pxI pxI
abbrev pxJ:=b Kz Kz
abbrev D8:=c aG pxJ
abbrev OY:=a D8 D8
abbrev pxK:=b OY OY
abbrev pT:=a L8 pxK
abbrev D9:=c (b Lj Lj) aA
abbrev OZ:=a D9 D9
abbrev wF:=b OZ OZ
abbrev O0:=a pT wF
abbrev O1:=c O0 O0
abbrev pxL:=b (c pxF (a pxH (a wE wE))) O1
abbrev pxM:=D 6 (A 4 OT (L 2 pxC pxC)) (x pxL pxL)
abbrev O2:=a h2 uI
abbrev pxN:=c O2 O2
abbrev wG:=p mY aQ
abbrev O3:=g wG wG
abbrev pxO:=a wG jN
abbrev O4:=a f4 f4
abbrev Ea:=my 5 24 15
abbrev pxP:=b Ea (b Ea Ea)
abbrev wH:=my 10 24 15
abbrev pxQ:=b wH (b wH wH)
abbrev pxR:=b pxQ pxQ
abbrev O5:=b hH hH
abbrev pxS:=a O5 vB
abbrev O6:=d pR jU
abbrev pxT:=d pxS O6
abbrev pxU:=e (f (f pjT u5) nN) (d pxT pxT)
abbrev pxV:=F 1 pxU pxU
abbrev pxW:=n bT jP
abbrev pU:=a pxW oU
abbrev d1:=b kD dS
abbrev Eb:=d Ds eL
abbrev wI:=d oK Eb
abbrev O7:=a d1 wI
abbrev pV:=a iK O7
abbrev iQ:=d KT fL
abbrev pxX:=a iQ iQ
abbrev pxY:=a pxX pxX
abbrev O8:=a gE pxY
abbrev O9:=e (my 2 39 35) O8
abbrev pxZ:=d vA vA
abbrev px0:=b MK MK
abbrev lO:=n aM aA
abbrev px1:=c lO lO
abbrev px2:=f px1 px1
abbrev Pa:=b vN vN
abbrev px3:=b (b (c (t eP (j (g D4 iO) (g pU pU))) (c pV pV)) (c O9 (c pxZ pxZ))) (a (f (e hI (b px0 px0)) (b px2 px2)) (c Pa Pa))
abbrev px4:=l Ce L4
abbrev px5:=my 10 12 6
abbrev Pb:=b px5 px5
abbrev Pc:=my 2 20 15
abbrev Ec:=e Pc cM
abbrev Ed:=a f7 aW
abbrev Pd:=d Ed Ed
abbrev lP:=a aE aD
abbrev px6:=c lP lP
abbrev px7:=c px6 px6
abbrev pW:=my 5 12 9
abbrev px8:=b pW (b pW (a bL tZ))
abbrev Pe:=my 5 12 6
abbrev px9:=b Pe Pe
abbrev pyA:=b px9 px9
abbrev Pf:=c px8 pyA
abbrev Ee:=my 6 10 10
abbrev wJ:=mz 6 10 6
abbrev Ef:=b Ee wJ
abbrev pyB:=a eJ Ef
abbrev pyC:=g (b (my 8 19 19) (mz 8 19 8)) (c o9 pyB)
abbrev pX:=mz 8 9 7
abbrev Eg:=e bA tJ
abbrev pyD:=e bA Eg
abbrev iR:=e bA pyD
abbrev wK:=b pX (b pX iR)
abbrev pyE:=c eW eW
abbrev Eh:=a wK pyE
abbrev wL:=my 4 8 3
abbrev Ei:=e wL jQ
abbrev pY:=f Ei Ei
abbrev Ej:=a Eh (a pY pY)
abbrev pyF:=b pyC Ej
abbrev pyG:=m (b (b (k poI (f (l kP px4) Pb)) (c (e (my 2 39 34) (a gE Ec)) (c Pd Pd))) (a (b px7 px7) (f Pf (b Pb Pb)))) (w pyF pyF)
abbrev pZ:=W 0 fZ bM
abbrev wM:=f pZ pZ
abbrev Ek:=d gG gG
abbrev pyH:=a (v (e lE wM) Ek) C9
abbrev pyI:=c eA eA
abbrev Pg:=c DS (a pyI pyI)
abbrev Ph:=a Pg f5
abbrev p0:=mz 6 6 2
abbrev pyJ:=f dY dY
abbrev pyK:=d dZ dZ
abbrev pyL:=e Ph (a (r (b p0 (b p0 (X 24 0 0 p0 (V kI)))) (d pyJ pyJ)) (d pyK pyK))
abbrev Pj:=mz 3 18 3
abbrev Pk:=c (b Pj Pj) aR
abbrev El:=b Pk Pk
abbrev Em:=b D9 D9
abbrev En:=mz 4 7 3
abbrev pyM:=b En En
abbrev pyN:=b En pyM
abbrev pyO:=d pyN pyN
abbrev Pl:=a El (a Em (p gQ pyO))
abbrev Pm:=e vG lG
abbrev wN:=y f6 C8
abbrev Eo:=my 3 4 3
abbrev pyP:=b Eo Eo
abbrev lQ:=r pyP pyP
abbrev wO:=Z 12 0 0 (U (V (U bM))) (V (U lQ))
abbrev p1:=a wO wO
abbrev Ep:=a wN p1
abbrev pyQ:=y Ep Ep
abbrev p2:=a k3 k3
abbrev Pn:=d aQ aQ
abbrev Po:=r Pn vK
abbrev pyR:=f Po Po
abbrev p3:=b wJ b2
abbrev Er:=d pT pT
abbrev e1:=f eM eM
abbrev Es:=r nO nO
abbrev Pp:=n h4 Es
abbrev Pq:=o e1 Pp
abbrev p4:=e fX gQ
abbrev p5:=r p4 p4
abbrev gR:=r p5 p5
abbrev pyS:=k Er (a (r Pq p5) gR)
abbrev wP:=mz 6 39 3
abbrev Et:=b wP wP
abbrev Pr:=a eY Et
abbrev p6:=e b8 n3
abbrev pyT:=d p6 p6
abbrev gS:=mz 6 9 5
abbrev p7:=b gS Eg
abbrev wQ:=a p7 b2
abbrev pyU:=a b2 b2
abbrev Eu:=a wQ pyU
abbrev iS:=b (my 4 19 19) (mz 4 19 4)
abbrev pyV:=q c9 c9
abbrev Ps:=j gI pyV
abbrev Ev:=c o6 o6
abbrev Pt:=a kU (d k5 k5)
abbrev Pu:=a (b Ev Ev) Pt
abbrev pyW:=d gJ gJ
abbrev Ew:=d (g (j iS Ps) (g iS (a iO gI))) (a Pu (d pyW pyW))
abbrev Pv:=a Dh Dh
abbrev pyX:=l (t Pr (a (k (d Mu Mu) (a (r (o fT (o fT BK)) pyT) (d h5 h5))) (b Eu Eu))) (d Ew (a (b (my 6 38 19) Pv) (a prW poM)))
abbrev Pw:=C 6 pyX pyX
abbrev pyY:=B 24 (D 12 (C 6 (k (j (q pyH pyH) (q pyL pyL)) Nk) (u (d (a Pl Pl) (a (e Pm pyQ) (a p2 (a (n aU pyR) p3)))) (k pyS pyS))) Pw) (D 12 Pw Pw)
abbrev Ex:=a iH iH
abbrev Px:=a (a Ex aN) aI
abbrev Ey:=g lH dE
abbrev iT:=a Ex bD
abbrev pyZ:=g o7 (a pD k5)
abbrev Ez:=a aR tT
abbrev py0:=a Ez aB
abbrev py1:=a (c py0 py0) Nm
abbrev EA:=c (t Px (j (d Ey iT) (g pyZ pyZ))) py1
abbrev Py:=mz 12 77 7
abbrev Pz:=mz 12 19 7
abbrev PA:=a Bp Bp
abbrev EB:=a tN dP
abbrev wR:=a eR eR
abbrev PB:=my 5 12 7
abbrev py2:=b PB (b PB PB)
abbrev wS:=mz 12 39 7
abbrev py3:=o EA EA
abbrev PC:=C 6 py3 py3
abbrev py4:=D 12 PC PC
abbrev PD:=e fH Mc
abbrev EC:=n hH kZ
abbrev PE:=r uE uE
abbrev py5:=e CZ D1
abbrev PF:=r py5 py5
abbrev py6:=f PF PF
abbrev PG:=b (a Ky h2) vS
abbrev py7:=a (c (k pqN pt5) PG) pn6
abbrev ED:=r cE cE
abbrev PH:=a ED ED
abbrev py8:=a (f (d (e eQ (d PH PH)) PE) PF) py6
abbrev EE:=b NN NN
abbrev iU:=c aR EE
abbrev EF:=b iU iU
abbrev PI:=my 3 5 4
abbrev py9:=o PI pt8
abbrev pzA:=t cC py9
abbrev EG:=b c0 c0
abbrev pzB:=r EG EG
abbrev pzC:=v (t D3 (f pzA Lk)) pzB
abbrev PJ:=a c0 c0
abbrev PK:=b PJ PJ
abbrev lR:=d a7 a7
abbrev p8:=e sO lR
abbrev PL:=mz 6 9 2
abbrev pzD:=b (a p8 (b PL PL)) iU
abbrev PM:=d D6 D6
abbrev wT:=r gQ gQ
abbrev pzE:=L 3 wT Pq
abbrev PN:=mz 3 22 3
abbrev EH:=c (b PN PN) bE
abbrev pzF:=b EH EH
abbrev pzG:=d pN pN
abbrev wU:=p eI pw5
abbrev pzH:=b gS wU
abbrev PO:=f Di Di
abbrev pzI:=a PO PO
abbrev pzJ:=b pzI pzI
abbrev pzK:=o (c (k (d EF EF) (a pzC (d PK PK))) (a (d pzD pzD) (a pQ (f OS OS)))) (c (a (k PM pzE) (d pzF pzF)) (a (d El (a pzG (b gS pzH))) (d (a (f Ct Ct) po7) (p p4 pzJ))))
abbrev pzL:=B 48 (B 24 (D 12 (C 6 EA (o EA (k (b Py (b Py Py)) (a (k (b Pz (b Pz Pz)) (f (F 3 PA (t C0 (e EB wR))) (c py2 py2))) (b wS (b wS wS)))))) PC) py4) (B 24 py4 (A 12 (A 6 (D 6 (a (n (b PD (f EC EC)) (r PE PE)) py6) (o py7 py7)) (x py8 py8)) (A 6 pzK pzK)))
abbrev pzM:=C 93 pzL pzL
abbrev raI:=K 372 (K 189 (J 92 (J 46 (K 24 q9W (N (U (V (D 12 Oo Oo))))) (N (U (V ON)))) (N (U (V (C 46 ON ON))))) (N (U (V (U (A 98 (F 49 (L 21 pw0 pw0) (C 23 (F 13 pxM pxM) (C 10 (F 6 (F 4 (o (f pxN pxN) (c (d (o (my 6 24 9) (e (g O3 pxO) (a O4 O4))) (d pxP pxP)) pxR)) (z pxV pxV)) (l px3 px3)) (F 5 pyG pyG)))) (C 49 pyY pyY))))))) (N (U (V (C 186 pzM pzM))))
lemma raJ:M 3 3 1 0 1 0 4 1 0 0 126:=R rfl
lemma raK:M 3 3 1 0 1 0 4 1 0 0 127:=R rfl
lemma raL:M 3 3 1 0 1 0 4 1 0 0 128:=R rfl
lemma raM:M 3 3 1 0 1 0 4 1 0 0 129:=R rfl
lemma raN:M 3 3 1 0 1 0 4 1 0 0 130:=R rfl
lemma raO:M 3 3 1 0 0 1 4 1 0 0 131:=R rfl
lemma raP:M 1 3 2 0 2 0 0 1 0 0 132:=P rfl
lemma raQ:M 3 3 1 0 1 0 4 1 0 0 134:=R rfl
lemma raR:M 3 3 1 0 1 0 4 1 0 0 135:=R rfl
lemma raS:M 3 3 1 0 1 0 4 1 0 0 136:=R rfl
lemma raT:M 3 3 1 0 1 0 4 1 0 0 137:=R rfl
lemma raU:M 3 3 1 0 1 0 4 1 0 0 138:=R rfl
lemma raV:M 3 3 1 0 0 1 4 1 0 0 139:=R rfl
lemma raW:M 3 3 1 0 1 0 4 1 0 0 140:=R rfl
lemma raX:M 3 3 1 0 1 0 4 1 0 0 141:=R rfl
lemma raY:M 3 3 1 0 1 0 4 1 0 0 142:=R rfl
lemma raZ:M 3 3 1 0 1 0 4 1 0 0 143:=R rfl
lemma ra0:M 3 3 1 0 1 0 4 1 0 0 144:=R rfl
lemma ra1:M 3 3 1 0 1 0 4 1 0 0 145:=R rfl
lemma ra2:M 3 3 1 0 0 1 4 1 0 0 146:=R rfl
lemma ra3:M 3 3 1 0 1 0 4 1 0 0 147:=R rfl
lemma ra4:M 3 3 1 0 1 0 4 1 0 0 148:=R rfl
lemma ra5:M 3 3 1 0 1 0 4 1 0 0 149:=R rfl
lemma ra6:M 3 3 1 0 0 1 4 1 0 0 150:=R rfl
lemma ra7:M 3 3 1 0 1 0 4 1 0 0 151:=R rfl
lemma ra8:M 3 3 1 0 1 0 4 1 0 0 152:=R rfl
lemma ra9:M 3 3 1 0 1 0 4 1 0 0 153:=R rfl
lemma rbA:M 3 3 1 0 1 0 4 1 0 0 154:=R rfl
lemma rbB:M 3 3 1 0 1 0 4 1 0 0 155:=R rfl
lemma rbC:M 3 3 1 0 0 1 4 1 0 0 156:=R rfl
lemma rbD:M 3 3 1 0 1 0 4 1 0 0 157:=R rfl
lemma rbE:M 3 3 1 0 1 0 4 1 0 0 158:=R rfl
lemma rbF:M 3 3 1 0 1 0 4 1 0 0 159:=R rfl
lemma rbG:M 3 3 1 0 1 0 4 1 0 0 160:=R rfl
lemma rbH:M 3 3 1 0 1 0 4 1 0 0 161:=R rfl
lemma rbI:M 3 3 1 0 0 1 4 1 0 0 162:=R rfl
lemma rbJ:M 1 3 2 0 2 0 0 1 0 0 163:=P rfl
lemma rbK:M 3 3 1 0 1 0 4 1 0 0 165:=R rfl
lemma rbL:M 3 3 1 0 1 0 4 1 0 0 166:=R rfl
lemma rbM:M 3 3 1 0 1 0 4 1 0 0 167:=R rfl
lemma rbN:M 3 3 1 0 1 0 4 1 0 0 168:=R rfl
lemma rbO:M 3 3 1 0 1 0 4 1 0 0 169:=R rfl
lemma rbP:M 3 3 1 0 1 0 4 1 0 0 170:=R rfl
lemma rbQ:M 3 3 1 0 0 1 4 1 0 0 171:=R rfl
lemma rbR:M 3 3 1 0 1 0 4 1 0 0 172:=R rfl
lemma rbS:M 3 3 1 0 1 0 4 1 0 0 173:=R rfl
lemma rbT:M 3 3 1 0 1 0 4 1 0 0 174:=R rfl
lemma rbU:M 3 3 1 0 1 0 4 1 0 0 175:=R rfl
lemma rbV:M 3 3 1 0 1 0 4 1 0 0 176:=R rfl
lemma rbW:M 3 3 1 0 1 0 4 1 0 0 177:=R rfl
lemma rbX:M 3 3 1 0 0 1 4 1 0 0 178:=R rfl
lemma rbY:M 3 3 1 0 1 0 4 1 0 0 179:=R rfl
lemma rbZ:M 3 3 1 0 1 0 4 1 0 0 180:=R rfl
lemma rb0:M 3 3 1 0 1 0 4 1 0 0 181:=R rfl
lemma rb1:M 3 3 1 0 0 1 4 1 0 0 182:=R rfl
lemma rb2:M 3 3 1 0 1 0 4 1 0 0 183:=R rfl
lemma rb3:M 3 3 1 0 1 0 4 1 0 0 184:=R rfl
lemma rb4:M 3 3 1 0 1 0 4 1 0 0 185:=R rfl
lemma rb5:M 3 3 1 0 1 0 4 1 0 0 186:=R rfl
lemma rb6:M 3 3 1 0 1 0 4 1 0 0 187:=R rfl
lemma rb7:M 3 3 1 0 0 1 4 1 0 0 188:=R rfl
lemma rb8:M 3 3 1 0 1 0 4 1 0 0 189:=R rfl
lemma rb9:M 3 3 1 0 1 0 4 1 0 0 190:=R rfl
lemma rcA:M 3 3 1 0 1 0 4 1 0 0 191:=R rfl
lemma rcB:M 3 3 1 0 1 0 4 1 0 0 192:=R rfl
lemma rcC:M 3 3 1 0 1 0 4 1 0 0 193:=R rfl
lemma rcD:M 3 3 1 0 0 1 4 1 0 0 194:=R rfl
lemma rcE:M 1 3 2 0 2 0 0 1 0 0 195:=P rfl
lemma rcF:M 3 3 1 0 1 0 4 1 0 0 197:=R rfl
lemma rcG:M 3 3 1 0 1 0 4 1 0 0 198:=R rfl
lemma rcH:M 3 3 1 0 1 0 4 1 0 0 199:=R rfl
lemma rcI:M 3 3 1 0 1 0 4 1 0 0 200:=R rfl
lemma rcJ:M 3 3 1 0 1 0 4 1 0 0 201:=R rfl
lemma rcK:M 3 3 1 0 0 1 4 1 0 0 202:=R rfl
lemma rcL:M 3 3 1 0 1 0 4 1 0 0 203:=R rfl
lemma rcM:M 3 3 1 0 1 0 4 1 0 0 204:=R rfl
lemma rcN:M 3 3 1 0 1 0 4 1 0 0 205:=R rfl
lemma rcO:M 3 3 1 0 1 0 4 1 0 0 206:=R rfl
lemma rcP:M 3 3 1 0 1 0 4 1 0 0 207:=R rfl
lemma rcQ:M 3 3 1 0 1 0 4 1 0 0 208:=R rfl
lemma rcR:M 3 3 1 0 0 1 4 1 0 0 209:=R rfl
lemma rcS:M 3 3 1 0 1 0 4 1 0 0 210:=R rfl
lemma rcT:M 3 3 1 0 1 0 4 1 0 0 211:=R rfl
lemma rcU:M 3 3 1 0 1 0 4 1 0 0 212:=R rfl
lemma rcV:M 3 3 1 0 0 1 4 1 0 0 213:=R rfl
lemma rcW:M 3 3 1 0 1 0 4 1 0 0 214:=R rfl
lemma rcX:M 3 3 1 0 1 0 4 1 0 0 215:=R rfl
lemma rcY:M 3 3 1 0 1 0 4 1 0 0 216:=R rfl
lemma rcZ:M 3 3 1 0 1 0 4 1 0 0 217:=R rfl
lemma rc0:M 3 3 1 0 1 0 4 1 0 0 218:=R rfl
lemma rc1:M 3 3 1 0 0 1 4 1 0 0 219:=R rfl
lemma rc2:M 3 3 1 0 1 0 4 1 0 0 220:=R rfl
lemma rc3:M 3 3 1 0 1 0 4 1 0 0 221:=R rfl
lemma rc4:M 3 3 1 0 1 0 4 1 0 0 222:=R rfl
lemma rc5:M 3 3 1 0 1 0 4 1 0 0 223:=R rfl
lemma rc6:M 3 3 1 0 1 0 4 1 0 0 224:=R rfl
lemma rc7:M 3 3 1 0 0 1 4 1 0 0 225:=R rfl
lemma rc8:M 1 3 2 0 2 0 0 1 0 0 226:=P rfl
lemma rc9:M 3 3 1 0 1 0 4 1 0 0 228:=R rfl
lemma rdA:M 3 3 1 0 1 0 4 1 0 0 229:=R rfl
lemma rdB:M 3 3 1 0 1 0 4 1 0 0 230:=R rfl
lemma rdC:M 3 3 1 0 1 0 4 1 0 0 231:=R rfl
lemma rdD:M 3 3 1 0 1 0 4 1 0 0 232:=R rfl
lemma rdE:M 3 3 1 0 1 0 4 1 0 0 233:=R rfl
lemma rdF:M 3 3 1 0 0 1 4 1 0 0 234:=R rfl
lemma rdG:M 3 3 1 0 1 0 4 1 0 0 235:=R rfl
lemma rdH:M 3 3 1 0 1 0 4 1 0 0 236:=R rfl
lemma rdI:M 3 3 1 0 1 0 4 1 0 0 237:=R rfl
lemma rdJ:M 3 3 1 0 1 0 4 1 0 0 238:=R rfl
lemma rdK:M 3 3 1 0 1 0 4 1 0 0 239:=R rfl
lemma rdL:M 3 3 1 0 1 0 4 1 0 0 240:=R rfl
lemma rdM:M 3 3 1 0 0 1 4 1 0 0 241:=R rfl
lemma rdN:M 3 3 1 0 1 0 4 1 0 0 242:=R rfl
lemma rdO:M 3 3 1 0 1 0 4 1 0 0 243:=R rfl
lemma rdP:M 3 3 1 0 1 0 4 1 0 0 244:=R rfl
lemma rdQ:M 3 3 1 0 0 1 4 1 0 0 245:=R rfl
lemma rdR:M 3 3 1 0 1 0 4 1 0 0 246:=R rfl
lemma rdS:M 3 3 1 0 1 0 4 1 0 0 247:=R rfl
lemma rdT:M 3 3 1 0 1 0 4 1 0 0 248:=R rfl
lemma rdU:M 3 3 1 0 1 0 4 1 0 0 249:=R rfl
lemma rdV:M 3 3 1 0 1 0 4 1 0 0 250:=R rfl
lemma rdW:M 3 3 1 0 0 1 4 1 0 0 251:=R rfl
abbrev PP:=mz 3 31 1
abbrev wV:=b PP PP
abbrev PQ:=d PP wV
abbrev pzN:=q hK hK
abbrev pzO:=c vY vY
abbrev pzP:=b Oa Oa
abbrev pzQ:=g hE jW
abbrev PR:=a bP bU
abbrev pzR:=b (mz 5 8 5) (my 5 8 8)
abbrev EI:=a nS pzR
abbrev pzS:=mz 5 15 5
abbrev pzT:=my 5 15 15
abbrev PS:=b pzS pzT
abbrev PT:=my 2 30 15
abbrev PU:=Z 3 0 0 (V v9) (V (U pqG))
abbrev EJ:=d hF hF
abbrev pzU:=d (c (g pzQ hK) (a PR fR)) (a (b (a EI PS) (e PT (b (my 4 30 30) (mz 4 30 4)))) (a (d K8 (d bU bU)) (a (d K7 (d b3 b3)) (p (r PU EJ) (X 5 0 0 fM (V lL))))))
abbrev EK:=d LA LA
abbrev iV:=c fL fL
abbrev lS:=f iV iV
abbrev wW:=a lS lS
abbrev pzV:=a cB fG
abbrev pzW:=a pzV a3
abbrev pzX:=e (my 2 63 40) (c pzW pzW)
abbrev PV:=my 2 63 42
abbrev PW:=my 3 63 42
abbrev wX:=mz 3 63 2
abbrev pzY:=b A5 (b A5 A5)
abbrev pzZ:=w (j pzU pzU) (a (d (a (a (a (f uX EK) lS) wW) (a wW wW)) (b pzX pzX)) (b (e PV (e PV (e PV (b PW wX)))) pzY))
abbrev rd3:=I 5 (I 3 (J 3 (h (h (h (h (h raJ (h raK (h raL (h raM (h raN raO))))) (h (i raP (N (V dL))) (h raQ (h raR (h raS (h raT (h raU raV))))))) (h (h raW (h raX (h raY (h raZ (h ra0 (h ra1 ra2)))))) (h (h ra3 (h ra4 (h ra5 ra6))) (h ra7 (h ra8 (h ra9 (h rbA (h rbB rbC)))))))) (h (h (h rbD (h rbE (h rbF (h rbG (h rbH rbI))))) (h (i rbJ (N (V dL))) (h rbK (h rbL (h rbM (h rbN (h rbO (h rbP rbQ)))))))) (h (h rbR (h rbS (h rbT (h rbU (h rbV (h rbW rbX)))))) (h (h rbY (h rbZ (h rb0 rb1))) (h rb2 (h rb3 (h rb4 (h rb5 (h rb6 rb7))))))))) (h (h (h (h rb8 (h rb9 (h rcA (h rcB (h rcC rcD))))) (h (i rcE (N (V dL))) (h rcF (h rcG (h rcH (h rcI (h rcJ rcK))))))) (h (h rcL (h rcM (h rcN (h rcO (h rcP (h rcQ rcR)))))) (h (h rcS (h rcT (h rcU rcV))) (h rcW (h rcX (h rcY (h rcZ (h rc0 rc1)))))))) (h (h (h rc2 (h rc3 (h rc4 (h rc5 (h rc6 rc7))))) (h (i rc8 (N (V dL))) (h rc9 (h rdA (h rdB (h rdC (h rdD (h rdE rdF)))))))) (h (h rdG (h rdH (h rdI (h rdJ (h rdK (h rdL rdM)))))) (h (h rdN (h rdO (h rdP rdQ))) (h rdR (h rdS (h rdT (h rdU (h rdV rdW)))))))))) (N (U pvI))) (N (U (a (b (k (c PQ PQ) (o (my 6 32 29) (m hK pzN))) pzO) pzP)))) (N (U pzZ))
abbrev EL:=v bG CN
abbrev PX:=d dR dR
abbrev EM:=c PX PX
abbrev pz0:=f (b (my 7 9 7) (p cS EL)) EM
abbrev wY:=f EM EM
abbrev pz1:=b wY wY
abbrev PY:=b fV fV
abbrev p9:=r PY PY
abbrev gT:=y aY p9
abbrev d2:=a p9 p9
abbrev PZ:=a gT d2
abbrev pz2:=t dI plF
abbrev pz3:=d Ks Ks
abbrev wZ:=v bA iR
abbrev EN:=p BQ wZ
abbrev pz4:=k (a (b pz0 pz0) pz1) (a (b (l PZ (a pz2 (f pz3 pz3))) (b (my 9 16 13) EN)) pz1)
abbrev pz5:=X 3 0 0 d7 (V d7)
abbrev lT:=d L6 t2
abbrev P0:=a (n pz5 lT) (a BY BY)
abbrev gU:=v mV n3
abbrev iW:=f n3 n3
abbrev P1:=n b8 iW
abbrev w0:=a gU P1
abbrev EO:=c P0 w0
abbrev P2:=f EO EO
abbrev pz6:=a P2 (f EO (c w0 w0))
abbrev pz7:=k aE kQ
abbrev P3:=a (a pz7 aA) aS
abbrev pz8:=my 2 39 31
abbrev EP:=a dX cM
abbrev P4:=d pz8 EP
abbrev P5:=c EP EP
abbrev P6:=d eV eV
abbrev P7:=c P6 P6
abbrev pz9:=c (c (d P3 P4) (b (my 4 39 31) P5)) P7
abbrev pAA:=l pz6 pz9
abbrev P8:=my 3 8 4
abbrev P9:=o (my 3 8 6) DD
abbrev lU:=d aS aS
abbrev w1:=c lU lU
abbrev pAB:=F 3 pAA (c (c (a (a (f (t P8 P9) uP) hW) w1) (b (my 8 39 31) (c P5 P5))) (c P7 P7))
abbrev pAC:=C 6 pAB pAB
abbrev pAD:=A 12 pAC pAC
abbrev Qa:=b h2 h2
abbrev Qb:=b h1 Qa
abbrev pAE:=a Qb Qb
abbrev w2:=mz 7 21 6
abbrev w3:=mz 2 21 1
abbrev gV:=a bV sV
abbrev Qc:=e w3 (a LN gV)
abbrev pAF:=b w2 (e w3 (e w3 (e w3 (e w3 Qc))))
abbrev pAG:=a c1 aD
abbrev w4:=b (mz 5 11 5) (my 5 11 11)
abbrev pAH:=n cC Br
abbrev pAI:=e (my 3 9 7) pAH
abbrev Qd:=a pAI h5
abbrev pAJ:=a Qd uN
abbrev lV:=my 2 39 30
abbrev pAK:=j (g D4 pD) (Y 8 0 2 cM (U (g eO eO)))
abbrev Qe:=g BE lM
abbrev qA:=a oW iJ
abbrev pAL:=my 3 39 12
abbrev pAM:=b pAL pAL
abbrev pAN:=a c7 M8
abbrev Qf:=b pAN pAN
abbrev Qg:=c (d (d (d (j Qe (g DH DH)) qA) (d pAM pAM)) Qf) (d Qf Qf)
abbrev pAO:=l (l (a (d (a p8 p8) pAE) (b pAF (e pAG (b (my 5 21 17) (a BP w4))))) (x pAJ (b (t lV (t lV pAK)) pAJ))) Qg
abbrev iX:=mz 5 9 2
abbrev EQ:=b iX iX
abbrev Qh:=b EQ EQ
abbrev pAP:=d iX (b iX tH)
abbrev pAQ:=e iX pAP
abbrev Qi:=e iX (e iX pAQ)
abbrev Qj:=v EQ Qi
abbrev ER:=mz 9 9 9
abbrev Qk:=W 0 ER ER
abbrev pAR:=b ER (b Qk Qk)
abbrev pAS:=a pAR pAR
abbrev Ql:=mz 4 6 2
abbrev pAT:=x iB (o Ql B8)
abbrev qB:=b Eo aQ
abbrev Qm:=d Eo qB
abbrev qC:=r Qm EJ
abbrev pAU:=d fF qC
abbrev pAV:=r pAU pAU
abbrev pAW:=e (a (v uW MI) ND) (a pAV pAV)
abbrev ES:=my 5 6 2
abbrev pAX:=b ES ES
abbrev lW:=my 5 8 7
abbrev Qn:=b sJ sJ
abbrev Qo:=Z 15 0 0 (U (V (U v5))) (V (U Qn))
abbrev ET:=d lW Qo
abbrev Qp:=r oE oE
abbrev Qq:=b iX EQ
abbrev pAY:=d Qq Qq
abbrev pAZ:=F 1 (F 1 pAW pAW) (c (d (a (f (e uU hZ) pAX) uB) (a ET (a Qp Qp))) (b (my 9 20 19) (p Qi (f pAY pAY))))
abbrev lX:=mz 6 31 3
abbrev w5:=mz 5 31 2
abbrev lY:=e bS gB
abbrev pA0:=d h6 (b h6 h6)
abbrev Qr:=v a6 cI
abbrev pA1:=e lX (b (mz 8 31 7) (e w5 (e w5 (e w5 (d w5 (b w5 (a (d lY pA0) (a Qr Qr))))))))
abbrev Qs:=G 3 aP nK
abbrev pA2:=G 3 aP Qs
abbrev w6:=my 3 9 5
abbrev qD:=mz 4 9 3
abbrev Qt:=b qD tI
abbrev pA3:=f dA n7
abbrev pA4:=b pA3 pA3
abbrev Qu:=d pA4 pA4
abbrev Qv:=f Qu Qu
abbrev pA5:=my 2 63 39
abbrev EU:=a (a s0 fG) a3
abbrev Qw:=c EU EU
abbrev pA6:=my 3 63 49
abbrev qE:=p mY aG
abbrev w7:=a qE b3
abbrev EV:=b hD sJ
abbrev pA7:=Z 15 0 0 (U (V (U cI))) (V (U EV))
abbrev EW:=b KW (b KX KX)
abbrev Qx:=l (k pA1 (a (f (b (c pA2 (e w6 pv2)) (c Qt Qt)) Qu) Qv)) (d (x (e pA5 Qw) (x (d iM K2) (x pA6 (o pA6 (j (g bP CU) (g w7 w7)))))) (a (a (d (my 5 12 11) (a pA7 (r EV EV))) EW) (a EW EW)))
abbrev gW:=v aH pw6
abbrev pA8:=a gW fI
abbrev pA9:=b pA8 pA8
abbrev pBA:=a (b lX (b lX (c oV (c oV oV)))) (a pA9 pA9)
abbrev qF:=b lX lX
abbrev Qy:=t sU h4
abbrev pBB:=a (f Qy oY) kR
abbrev pBC:=k qF (a pBB NH)
abbrev pBD:=a dR aS
abbrev pBE:=mz 6 34 3
abbrev Qz:=n aM cZ
abbrev pBF:=c Qz Qz
abbrev pBG:=mz 6 33 3
abbrev pBH:=b pBG pBG
abbrev QA:=a (a pBF pBF) pBH
abbrev pBI:=b lX (b qF qF)
abbrev pBJ:=F 3 aU (t aH BJ)
abbrev pBK:=o Cj pBJ
abbrev pBL:=d (o DB pBK) uT
abbrev qG:=a oL oL
abbrev pBM:=k (d pBI pBI) (a (f pBL MJ) (d qG qG))
abbrev pBN:=mz 7 15 7
abbrev pBO:=my 7 15 15
abbrev QB:=b pBN pBO
abbrev QC:=e bS lY
abbrev QD:=e bS QC
abbrev pBP:=e bS QD
abbrev QE:=e bS pBP
abbrev QF:=e bS QE
abbrev QG:=c hE QF
abbrev QH:=f QB (c hO QG)
abbrev pBQ:=b QH (b QH QH)
abbrev pBR:=G 2 kW (L 1 kW kW)
abbrev QI:=t b8 pBR
abbrev pBS:=t b8 QI
abbrev pBT:=f pBS oE
abbrev EX:=p dK sL
abbrev pBU:=a EX EX
abbrev QJ:=b pBU pBU
abbrev pBV:=d QJ QJ
abbrev pBW:=v hT jP
abbrev pBX:=p pBW c0
abbrev QK:=r pyT Qp
abbrev pBY:=e pBX QK
abbrev QL:=b EX EX
abbrev pBZ:=r LV LV
abbrev w8:=d aR aR
abbrev QM:=e (my 3 18 9) w8
abbrev EY:=u Qx (k (F 3 pBQ (c (d (o (my 6 20 11) (a pBT h5)) QJ) pBV)) (c (g (F 1 pBY pBY) (f (d pBX QL) (v (d cL cL) pBZ))) (a (n (n aH gW) (f QK QK)) (d (d QM QM) pAE))))
abbrev pB0:=F 12 EY EY
abbrev lZ:=a c6 iA
abbrev e2:=a DJ lZ
abbrev l0:=g b4 C7
abbrev EZ:=a b4 iJ
abbrev E0:=a l0 EZ
abbrev iY:=b vE PU
abbrev pB1:=a iY iY
abbrev E1:=mz 4 11 3
abbrev qH:=e b5 gV
abbrev qI:=e b5 qH
abbrev pB2:=a pB1 (b E1 qI)
abbrev pB3:=a pB2 pB2
abbrev E2:=mz 4 12 2
abbrev QN:=mz 4 20 2
abbrev pB4:=b QN cK
abbrev w9:=a (a (p qB iY) (b E2 v2)) pB4
abbrev l1:=d nF dJ
abbrev xA:=a B1 (T 0 nV nV)
abbrev pB5:=g l1 xA
abbrev pB6:=E 1 (g e2 E0) (g (a pB3 w9) (a (a (w (my 3 19 16) pB5) pB4) w9))
abbrev E3:=d w6 dR
abbrev pB7:=a E3 (a lT nY)
abbrev pB8:=a (a pB7 pB7) (d (my 3 39 21) eV)
abbrev pB9:=n aM a8
abbrev E4:=a a8 a8
abbrev xB:=a pB9 (p aF E4)
abbrev pCA:=a (k c7 (a (F 3 hV (t aT kX)) f5)) (c xB xB)
abbrev E5:=d Nn Nn
abbrev pCB:=a c9 bN
abbrev xC:=g f3 pE
abbrev E6:=a dC eF
abbrev QO:=a E6 qA
abbrev xD:=a b4 o0
abbrev d3:=a xD lZ
abbrev pCC:=a QO d3
abbrev QP:=d Ds Ds
abbrev pCD:=a nH QP
abbrev d4:=a (a pCD pCD) aN
abbrev QQ:=a pO bD
abbrev QR:=g d4 QQ
abbrev QS:=w QR QR
abbrev E7:=a aJ lB
abbrev QT:=a dC aS
abbrev pCE:=a QT QT
abbrev xE:=a E7 pCE
abbrev pCF:=b (E 2 QR QS) (c xE xE)
abbrev E8:=x pCF pCF
abbrev QU:=D 6 E8 E8
abbrev pCG:=u E8 E8
abbrev pCH:=B 12 pCG pCG
abbrev pCI:=B 48 (B 24 (D 12 (C 5 (m pB6 pB6) (C 5 (my 12 155 90) (m (k (d pB8 pB8) (o (my 6 78 41) pCA)) (e (E 2 (my 2 155 81) (g (g E5 (g f3 pCB)) (a xC gL))) (d pCC pCC))))) QU) (D 12 QU QU)) (C 24 pCH pCH)
abbrev pCJ:=B 93 pCI pCI
abbrev pCK:=T 1 bI fK
abbrev pCL:=my 2 9 6
abbrev E9:=c a7 a7
abbrev pCM:=e f1 Ef
abbrev qJ:=c cS jL
abbrev iZ:=v bG qJ
abbrev xF:=n bG iZ
abbrev QV:=a xF t7
abbrev Fa:=b qJ qJ
abbrev pCN:=d (b (a (c pCK (e pCL E9)) pCM) (b QV QV)) (a (n d8 (n d8 (v d8 (d qJ Fa)))) pBZ)
abbrev Fb:=y a7 a7
abbrev QW:=my 2 18 9
abbrev Fc:=d KN QW
abbrev Fd:=Y 9 0 0 Fb (U Fc)
abbrev pCO:=a O2 Mq
abbrev pCP:=d Ec Ec
abbrev pCQ:=a (b (my 6 18 12) (b (mz 6 18 4) (c Fb Fd))) (d (a hQ hQ) pCP)
abbrev xG:=f cD cD
abbrev QX:=p bX xG
abbrev pCR:=a tO QX
abbrev QY:=f bX bX
abbrev QZ:=p bX (n a0 QY)
abbrev Q0:=a pCR (a QZ QZ)
abbrev pCS:=b (my 5 39 27) Q0
abbrev pCT:=d pxF (b D5 D5)
abbrev pCU:=l (d D5 (d pCS pCS)) pCT
abbrev pCV:=a f7 f7
abbrev d5:=a pCV e0
abbrev Fe:=d d5 d5
abbrev Ff:=e d5 Fe
abbrev pCW:=d (b (c (j (a DL dW) (j dW lN)) (a (a dW dW) aB)) Ff) (b Ff Ff)
abbrev pCX:=x pCW pCW
abbrev pCY:=mz 6 38 4
abbrev pCZ:=mz 3 38 2
abbrev pC0:=c (b pCY pCY) (c (b pCZ pCZ) aJ)
abbrev Q1:=e pR (c pS pS)
abbrev pC1:=k (b pC0 pC0) (a (f (l pS (o pW (o pW px4))) Q1) (f Q1 Q1))
abbrev pC2:=o pC1 pC1
abbrev pC3:=D 6 pC2 pC2
abbrev pC4:=B 24 (B 12 (A 6 (x (g pCN pCN) (b (b (j (c (e (y pCK a7) Fd) (e Fc Fd)) (F 1 Mp Mp)) (c pCO pCO)) (c pCQ pCQ))) (o pCU pCU)) (D 6 pCX pCX)) (B 12 pC3 pC3)
abbrev xH:=a tE tE
abbrev Q2:=a xH xH
abbrev Fg:=a Q2 Q2
abbrev pC5:=a kN (a (b (my 3 31 26) PR) Fg)
abbrev pC6:=E 1 (my 2 16 10) m6
abbrev pC7:=g iL pC6
abbrev pC8:=mz 3 16 1
abbrev qK:=b pC8 pC8
abbrev Q3:=d (my 2 30 25) (a cB cB)
abbrev pC9:=d tD tD
abbrev Fh:=a lO bE
abbrev pDA:=e (d (my 2 33 27) (a a2 (a sP dT))) (d Fh Fh)
abbrev qL:=n cT c1
abbrev pDB:=a qL aA
abbrev pDC:=e (j nJ (j aL (g pDB pDB))) pC5
abbrev Q4:=a EI jV
abbrev pDD:=a xG xG
abbrev Q5:=a pDD pDD
abbrev pDE:=a Q4 Q5
abbrev pDF:=c pmJ (b (my 10 63 52) (c pDE pDE))
abbrev pDG:=v aG kC
abbrev Fi:=Y 3 0 0 (U (V d7)) (U aO)
abbrev Q6:=Z 2 0 0 (U (V (U Fi))) (V (U Fi))
abbrev pDH:=f Q6 pDG
abbrev Q7:=p pDG pDH
abbrev pDI:=c P0 Q7
abbrev Q8:=my 2 18 15
abbrev Q9:=a a7 a7
abbrev Fj:=d Q8 Q9
abbrev pDJ:=n cT cZ
abbrev pDK:=B 5 (B 4 (l pC5 (a (j (e pC7 NJ) (E 1 (a pC6 qK) (a (n c3 c2) lU))) (a (e Q3 pC9) pDA))) (m pDC pDC)) (j pDF (m (a (c (d Q3 Q3) (e (my 3 30 15) pC9)) (a pDI (c (d Fj Fj) QM))) (e (a (g pDJ pDJ) Fh) (a (a EO wY) (a wY wY)))))
abbrev pDL:=B 12 pDK pDK
abbrev Ra:=my 3 126 49
abbrev pDM:=o (my 3 32 29) (a pvG MO)
abbrev i0:=a cF aA
abbrev pDN:=a i0 bU
abbrev xI:=a u1 pDN
abbrev Rb:=b (mz 3 63 3) (my 3 63 63)
abbrev pDO:=l (d Ra (b Ra Ra)) (c (a (k u2 pDM) cN) (b (my 3 126 119) (a xI Rb)))
abbrev Fk:=d hU hU
abbrev Rc:=b kI Fk
abbrev pDP:=b Cg Cg
abbrev Rd:=r pDP pDP
abbrev pDQ:=a Rc Rc
abbrev pDR:=g KJ KJ
abbrev pDS:=b oD kK
abbrev pDT:=f pDS eM
abbrev pDU:=a pDT fI
abbrev Fl:=a gG gG
abbrev Re:=k (a (a Rc Rd) (n (d n6 (b n6 Ca)) pDQ)) (b (g pDR pDU) (a Fl Fl))
abbrev pDV:=my 2 15 0
abbrev pDW:=d pDV pDV
abbrev pDX:=my 2 33 2
abbrev pDY:=a (a vW pDW) (d pDX pDX)
abbrev Fm:=e pDY (d b1 b1)
abbrev pDZ:=my 3 63 56
abbrev i1:=b pDZ xI
abbrev qM:=d i1 (d hN nE)
abbrev pD0:=d Re (b Fm qM)
abbrev Fn:=k pD0 pD0
abbrev Fo:=my 2 63 49
abbrev Fp:=a ppJ s1
abbrev pD1:=e Fo (e Fo (e Fo (d Fo Fp)))
abbrev pD2:=a pD1 pD1
abbrev xJ:=a w7 aD
abbrev Rf:=g DC xJ
abbrev pD3:=my 3 126 18
abbrev pD4:=a qM qM
abbrev pD5:=j pmZ (j Ba prH)
abbrev pD6:=d fY fY
abbrev Rg:=p f6 t9
abbrev Fq:=n dH fY
abbrev pD7:=d Fq Fq
abbrev Fr:=a pD7 pD7
abbrev pD8:=a Fr Fr
abbrev pD9:=e (d pD5 (a (a (a pD6 Rg) Fr) pD8)) (d Fm (b Fm Fm))
abbrev Rh:=b (my 5 63 56) (a (b (mz 5 31 5) (my 5 31 31)) (a (p bJ (p bV BP)) jV))
abbrev pEA:=my 5 63 63
abbrev pEB:=mz 5 63 5
abbrev pEC:=b pEB pEA
abbrev Ri:=b pEA pEC
abbrev pED:=a Rh Ri
abbrev re6:=J 373 (J 186 (J 93 (I 48 (I 24 (I 11 rd3 (N (U (B 5 (k pz4 pz4) pzZ)))) (N (U pAD))) (N (U (B 24 pAD (A 12 (F 6 pAO (l Qg Qg)) (F 6 pAO (F 3 (l (b (my 9 32 31) (a (n Qh Qj) pAS)) (d (o (my 6 32 17) (k ptR (k ptQ (F 3 NG pAT)))) MU)) pAZ))))))) (N (U (V (F 48 (B 24 (B 9 (A 6 Qx Qx) (u (x (a pBA pBA) (b (a pBC (a (c pBD pBD) (b pBE pBE))) (b (my 6 126 65) (a QA QA)))) (k pBM pBM))) (A 12 EY EY)) (F 24 pB0 pB0)))))) (N (U (V pCJ)))) (N (U (V (C 186 (F 93 (F 47 pC4 pC4) (C 45 (C 24 pDL pDL) (B 21 (B 12 (u (o pDO pDO) Fn) (u Fn Fn)) (B 12 (u (x (b pD2 pD2) (b (c (g (g (g bP vZ) xJ) Rf) (b pD3 pD3)) pD4)) Fn) (u (k pD9 pD9) (D 6 (d pED pED) (k Re Re))))))) pCJ))))
abbrev pEE:=my 3 155 141
abbrev pEF:=a lM a9
abbrev xK:=g b4 pEF
abbrev pEG:=j (g lG v4) (g xK xK)
abbrev Rj:=my 3 78 72
abbrev Fs:=a oX oX
abbrev Rk:=a pwE (b Rj Fs)
abbrev l2:=a dE bD
abbrev pEH:=d dS d1
abbrev pEI:=a pEH pEH
abbrev xL:=e uC bV
abbrev Ft:=mz 3 6 1
abbrev pEJ:=d Ft sT
abbrev i2:=my 3 39 13
abbrev Rl:=b oZ i2
abbrev pEK:=n nV pEJ
abbrev pEL:=a pEK pEK
abbrev l3:=my 3 21 7
abbrev qN:=mz 3 21 1
abbrev Rm:=b qN l3
abbrev pEM:=a pEL (d l3 Rm)
abbrev Rn:=c o2 o2
abbrev Ro:=d M9 M9
abbrev pEN:=mz 3 78 1
abbrev pEO:=b pEN pEN
abbrev pEP:=a a6 a6
abbrev l4:=a cO pEP
abbrev pEQ:=e (my 3 19 7) l4
abbrev Fu:=e i2 dD
abbrev Rp:=a (a pEQ pEQ) Fu
abbrev qO:=a BM h9
abbrev pER:=d (mr 3 7) qO
abbrev Rq:=b NO NO
abbrev pES:=a dO dO
abbrev pET:=j Rp (j Fu (a (E 1 (mr 3 19) (a pER (d NP Rq))) (a pES pES)))
abbrev xM:=my 3 39 15
abbrev xN:=b (mz 3 11 3) (my 3 11 11)
abbrev l5:=a Bs xN
abbrev Rr:=b (my 3 19 17) l5
abbrev qP:=a lT lT
abbrev xO:=a qP qP
abbrev Fv:=e xM (a Rr xO)
abbrev pEU:=my 4 155 143
abbrev pEV:=a o6 o6
abbrev xP:=g f3 o9
abbrev pEW:=a xP bD
abbrev pEX:=g (g pEV dE) pEW
abbrev pEY:=B 4 (a DQ (a Fv Fv)) (C 4 pEU (m pEX pEX))
abbrev e3:=a E5 vD
abbrev Rs:=a e3 Dc
abbrev Rt:=d (my 2 155 150) Rs
abbrev pEZ:=mz 3 38 1
abbrev pE0:=b pEZ pEZ
abbrev pE1:=E 2 wB (g OH OH)
abbrev l6:=a pwC xO
abbrev Ru:=a (a l4 l4) l6
abbrev pE2:=e (my 3 77 28) Ru
abbrev Rv:=d EE EE
abbrev Rw:=b Ft Ft
abbrev Rx:=d Rw Rw
abbrev qQ:=my 3 6 5
abbrev pE3:=b qQ eI
abbrev pE4:=my 6 12 10
abbrev pE5:=my 5 21 21
abbrev e4:=e kD nM
abbrev Ry:=a e4 e4
abbrev cP:=r aY aY
abbrev pE6:=p iY cP
abbrev Fw:=a Ry (a e4 vX)
abbrev pE7:=b i2 i2
abbrev Fx:=d i2 pE7
abbrev Fy:=e oZ Fx
abbrev pE8:=a Fy Fy
abbrev pE9:=a (a (a Ry (a pE6 pE6)) Fw) pE8
abbrev gX:=mz 5 19 2
abbrev qR:=b gX gX
abbrev Rz:=b gX qR
abbrev pFA:=my 3 20 16
abbrev qS:=g uX uX
abbrev pFB:=g qS uY
abbrev pFC:=a BN BN
abbrev pFD:=a pFC pFC
abbrev qT:=a (a iK pFD) pV
abbrev pFE:=d Ng gE
abbrev qU:=a (a pFE l4) (b ps5 oX)
abbrev pFF:=e qT qU
abbrev Fz:=b (mz 7 20 7) (my 7 20 20)
abbrev pFG:=my 2 19 4
abbrev gY:=a (d pFG pFG) uL
abbrev pFH:=my 2 39 4
abbrev RA:=a gY (d pFH pFH)
abbrev RB:=my 2 39 36
abbrev RC:=d RB bD
abbrev FA:=e RB RC
abbrev FB:=a bC bC
abbrev pFI:=mz 4 11 1
abbrev pFJ:=a FB (b pFI pFI)
abbrev RD:=b cD cD
abbrev i3:=a RD (d f8 f8)
abbrev RE:=a i3 (d gD gD)
abbrev RF:=a (d pFJ pFJ) RE
abbrev pFK:=k (d (t (my 3 77 73) (k (a Rz Rz) (k Rz (t pFA (d pFB pr5))))) (d pFF pFF)) (o (e (my 2 78 42) (a (a QV Fz) (b (mz 7 39 7) (my 7 39 39)))) (c (b (t Db (a (a (a (a hR dP) a9) iA) eT)) (c RA RA)) (a (d FA FA) RF)))
abbrev pFL:=u pFK pFK
abbrev pFM:=B 24 (B 13 (C 5 (m (c (o pEE pEG) (e (my 3 155 65) Rk)) (e (D 2 (my 2 155 141) (g Ey l2)) (c Rk Rk))) (B 4 (c (a (a (g pEI (g LJ (a (C 1 tM xL) pEJ))) (d i2 Rl)) (a pEM pEM)) (a (a (b (my 4 38 35) (a Rn Rn)) Ro) (d pEO pEO))) (m pET pET))) (C 5 (B 4 pEY pEY) (c (E 5 Rt (k (e (j pE0 (j gE (j fE pE1))) pE2) (a (t pV (k Rv (k kE (a QI Rx)))) (a (p (f (n d7 a6) pE3) (b (mz 6 12 5) (b pE4 pE4))) (e l3 (b pE5 (b (mz 5 21 5) pE5))))))) (e Rt (e Rt pE9))))) (B 12 pFL pFL)
abbrev RG:=mr 2 7
abbrev pFN:=e RG kL
abbrev FC:=a (a pFN aK) aD
abbrev RH:=g gO gO
abbrev pFO:=my 3 63 9
abbrev pFP:=b pFO pFO
abbrev RI:=d pFP pFP
abbrev pFQ:=c (d (d (j FC RH) (a lA hL)) RI) (d RI RI)
abbrev FD:=mz 6 15 1
abbrev RJ:=b FD FD
abbrev RK:=b FD RJ
abbrev pFR:=my 6 16 4
abbrev xQ:=a e1 e1
abbrev pFS:=G 3 a5 LS
abbrev pFT:=b qQ qQ
abbrev pFU:=d pFT pFT
abbrev RL:=f pFU pFU
abbrev pFV:=my 3 10 0
abbrev qV:=c aA (b pFV pFV)
abbrev pFW:=a qV qV
abbrev RM:=c (o (e iM (d iM iM)) (k (a RK (b pFR xQ)) (a (a (o (my 6 8 3) pFS) RL) (a RL RL)))) (b (my 6 63 20) (a (a (n cP wT) (b pFW pFW)) vV))
abbrev xR:=o RM RM
abbrev pFX:=b pW pW
abbrev RN:=b pFX pFX
abbrev RO:=mz 12 17 3
abbrev pFY:=b RO RO
abbrev RP:=b RO (b pFY pFY)
abbrev RQ:=k h8 Qs
abbrev RR:=b CE CE
abbrev RS:=b RR RR
abbrev RT:=r RS RS
abbrev FE:=mz 12 19 9
abbrev RU:=b FE FE
abbrev pFZ:=b FE RU
abbrev RV:=a hF aG
abbrev xS:=a aY c8
abbrev pF0:=a xS xS
abbrev pF1:=e (g qS lM) pF0
abbrev pF2:=mz 8 10 8
abbrev pF3:=f eS (b pF2 pF2)
abbrev pF4:=f pF3 pF3
abbrev pF5:=b (l (a s4 s4) (t (a RV RV) pF1)) (b pF4 pF4)
abbrev FF:=mz 7 7 6
abbrev pF6:=b FF FF
abbrev RW:=W 0 FF (b FF (b pF6 pF6))
abbrev pF7:=my 4 6 0
abbrev pF8:=f aG (b pF7 pF7)
abbrev qW:=v nO f4
abbrev pF9:=r RW (r pF8 (b pF8 qW))
abbrev xT:=my 7 12 3
abbrev pGA:=b xT xT
abbrev gZ:=c dX dX
abbrev pGB:=c LX gZ
abbrev RX:=mz 6 19 5
abbrev RY:=b RX (b RX RX)
abbrev pGC:=e pGB (d RY RY)
abbrev FG:=mz 6 6 1
abbrev RZ:=W 0 (b FG FG) Es
abbrev FH:=b nT (b nT nT)
abbrev R0:=r FH FH
abbrev R1:=a (e Pg (Z 30 0 0 (U (V (U RZ))) (V (U R0)))) gR
abbrev xU:=g pGC R1
abbrev FI:=f OX OX
abbrev FJ:=d Mb uA
abbrev FK:=r FJ FJ
abbrev l7:=a FI (n FK D6)
abbrev pGD:=d l7 l7
abbrev R2:=g xU (g pGD R1)
abbrev R3:=x R2 R2
abbrev R4:=b tV tV
abbrev FL:=b j4 j4
abbrev qX:=d FL FL
abbrev xV:=a gF qX
abbrev pGE:=a (d R4 R4) xV
abbrev xW:=a pT (a Em pxG)
abbrev pGF:=n f4 L8
abbrev pGG:=a pGF pGF
abbrev FM:=a l7 pGG
abbrev pGH:=l R2 (d (e (q (g dE iG) (g (y Dd gM) (y (a (T 1 dH uU) bB) gM))) (a pGE pGE)) (a xW FM))
abbrev pGI:=C 6 pGH pGH
abbrev R5:=a oW oW
abbrev pGJ:=a (a R5 lZ) d3
abbrev pGK:=my 2 38 14
abbrev pGL:=my 2 19 6
abbrev R6:=a (d pGL pGL) (a LN eG)
abbrev FN:=a (d pGK pGK) R6
abbrev pGM:=my 6 78 25
abbrev qY:=a dE aN
abbrev FO:=g d4 qY
abbrev pGN:=a bQ (a eV aB)
abbrev FP:=b (E 2 FO (w FO FO)) (c pGN pGN)
abbrev FQ:=x FP FP
abbrev R7:=D 6 FQ FQ
abbrev pGO:=u FQ FQ
abbrev pGP:=B 12 pGO pGO
abbrev pGQ:=B 48 (B 24 (D 12 (C 6 (o (my 12 155 91) (c (c (j (g R5 v4) Om) pGJ) (a (e FN (d FN FN)) (b pGM pGM)))) (l FP FP)) R7) (D 12 R7 R7)) (C 24 pGP pGP)
abbrev pGR:=C 186 (C 93 (C 47 pFM pFM) (A 48 (F 24 (B 9 (D 6 (o pFQ RM) xR) (D 6 (b pFQ (a (a (v px8 (d RN RN)) RP) (a RP RP))) xR)) (B 12 (D 6 (a (a (r (b (l RQ (a pBS LU)) RR) RS) RT) (a RT RT)) xR) (D 6 xR xR))) (B 24 (B 12 (D 6 (k (k (b FE (b pFZ pFZ)) pF5) (k (p pF9 (v (b xT pGA) (e xT (e xT pF9)))) pF5)) R3) (D 6 R3 R3)) (B 12 pGI pGI)))) (C 93 pGQ pGQ)
lemma rfT:M 3 2 1 0 0 0 3 1 310 0 0:=R rfl
lemma rfU:M 3 2 1 0 0 0 3 1 310 0 1:=R rfl
lemma rfV:M 2 1 2 0 0 2 0 1 313 0 0:=Q rfl
lemma rfW:M 2 1 2 0 0 2 0 1 313 1 0:=Q rfl
lemma rfX:M 3 2 1 0 0 0 3 1 315 0 0:=R rfl
lemma rfY:M 3 2 1 0 0 0 3 1 315 0 1:=R rfl
lemma rfZ:M 2 2 1 0 0 0 2 1 318 0 0:=R rfl
lemma rf0:M 2 2 1 0 0 0 2 1 318 0 1:=R rfl
lemma rf1:M 2 2 1 0 0 0 2 1 320 0 0:=R rfl
lemma rf2:M 2 2 1 0 0 0 2 1 320 0 1:=R rfl
lemma rf3:M 2 2 1 0 0 0 2 1 322 0 0:=R rfl
lemma rf4:M 2 2 1 0 0 0 2 1 322 0 1:=R rfl
lemma rf5:M 2 1 2 0 0 2 0 1 324 0 0:=Q rfl
lemma rf6:M 2 1 2 0 0 2 0 1 324 1 0:=Q rfl
lemma rf7:M 3 2 1 0 0 0 3 1 326 0 0:=R rfl
lemma rf8:M 3 2 1 0 0 0 3 1 326 0 1:=R rfl
lemma rf9:M 3 2 1 0 0 0 3 1 329 0 0:=R rfl
lemma rgA:M 3 2 1 0 0 0 3 1 329 0 1:=R rfl
lemma rgB:M 2 1 2 0 0 2 0 1 332 0 0:=Q rfl
lemma rgC:M 2 1 2 0 0 2 0 1 332 1 0:=Q rfl
lemma rgD:M 3 2 1 0 0 0 3 1 334 0 0:=R rfl
lemma rgE:M 3 2 1 0 0 0 3 1 334 0 1:=R rfl
lemma rgF:M 2 2 1 0 0 0 2 1 337 0 0:=R rfl
lemma rgG:M 2 2 1 0 0 0 2 1 337 0 1:=R rfl
lemma rgH:M 2 2 1 0 0 0 2 1 339 0 0:=R rfl
lemma rgI:M 2 2 1 0 0 0 2 1 339 0 1:=R rfl
lemma rgJ:M 2 2 1 0 0 0 2 1 341 0 0:=R rfl
lemma rgK:M 2 2 1 0 0 0 2 1 341 0 1:=R rfl
lemma rgL:M 2 1 2 0 0 2 0 1 343 0 0:=Q rfl
lemma rgM:M 2 1 2 0 0 2 0 1 343 1 0:=Q rfl
lemma rgN:M 3 2 1 0 0 0 3 1 345 0 0:=R rfl
lemma rgO:M 3 2 1 0 0 0 3 1 345 0 1:=R rfl
lemma rgP:M 3 2 1 0 0 0 3 1 348 0 0:=R rfl
lemma rgQ:M 3 2 1 0 0 0 3 1 348 0 1:=R rfl
lemma rgR:M 2 1 2 0 0 2 0 1 351 0 0:=Q rfl
lemma rgS:M 2 1 2 0 0 2 0 1 351 1 0:=Q rfl
lemma rgT:M 3 2 1 0 0 0 3 1 353 0 0:=R rfl
lemma rgU:M 3 2 1 0 0 0 3 1 353 0 1:=R rfl
lemma rgV:M 2 2 1 0 0 0 2 1 356 0 0:=R rfl
lemma rgW:M 2 2 1 0 0 0 2 1 356 0 1:=R rfl
lemma rgX:M 2 2 1 0 0 0 2 1 358 0 0:=R rfl
lemma rgY:M 2 2 1 0 0 0 2 1 358 0 1:=R rfl
lemma rgZ:M 2 2 1 0 0 0 2 1 360 0 0:=R rfl
lemma rg0:M 2 2 1 0 0 0 2 1 360 0 1:=R rfl
lemma rg1:M 2 1 2 0 0 2 0 1 362 0 0:=Q rfl
lemma rg2:M 2 1 2 0 0 2 0 1 362 1 0:=Q rfl
lemma rg3:M 3 2 1 0 0 0 3 1 364 0 0:=R rfl
lemma rg4:M 3 2 1 0 0 0 3 1 364 0 1:=R rfl
lemma rg5:M 3 2 1 0 0 0 3 1 367 0 0:=R rfl
lemma rg6:M 3 2 1 0 0 0 3 1 367 0 1:=R rfl
lemma rg7:M 2 2 1 0 0 0 2 1 370 0 0:=R rfl
lemma rg8:M 2 2 1 0 0 0 2 1 370 0 1:=R rfl
lemma rg9:M 2 2 1 0 0 0 2 1 372 0 0:=R rfl
lemma rhA:M 2 2 1 0 0 0 2 1 372 0 1:=R rfl
lemma rhB:M 2 1 2 0 0 2 0 1 374 0 0:=Q rfl
lemma rhC:M 2 1 2 0 0 2 0 1 374 1 0:=Q rfl
lemma rhD:M 2 2 1 0 0 0 2 1 376 0 0:=R rfl
lemma rhE:M 2 2 1 0 0 0 2 1 376 0 1:=R rfl
lemma rhF:M 2 2 1 0 0 0 2 1 378 0 0:=R rfl
lemma rhG:M 2 2 1 0 0 0 2 1 378 0 1:=R rfl
lemma rhH:M 2 2 1 0 0 0 2 1 380 0 0:=R rfl
lemma rhI:M 2 2 1 0 0 0 2 1 380 0 1:=R rfl
lemma rhJ:M 2 1 2 0 0 2 0 1 382 0 0:=Q rfl
lemma rhK:M 2 1 2 0 0 2 0 1 382 1 0:=Q rfl
lemma rhL:M 3 2 1 0 0 0 3 1 384 0 0:=R rfl
lemma rhM:M 3 2 1 0 0 0 3 1 384 0 1:=R rfl
lemma rhN:M 3 2 1 0 0 0 3 1 387 0 0:=R rfl
lemma rhO:M 3 2 1 0 0 0 3 1 387 0 1:=R rfl
lemma rhP:M 2 1 2 0 0 2 0 1 390 0 0:=Q rfl
lemma rhQ:M 2 1 2 0 0 2 0 1 390 1 0:=Q rfl
lemma rhR:M 3 2 1 0 0 0 3 1 392 0 0:=R rfl
lemma rhS:M 3 2 1 0 0 0 3 1 392 0 1:=R rfl
lemma rhT:M 2 2 1 0 0 0 2 1 395 0 0:=R rfl
lemma rhU:M 2 2 1 0 0 0 2 1 395 0 1:=R rfl
lemma rhV:M 2 2 1 0 0 0 2 1 397 0 0:=R rfl
lemma rhW:M 2 2 1 0 0 0 2 1 397 0 1:=R rfl
lemma rhX:M 2 2 1 0 0 0 2 1 399 0 0:=R rfl
lemma rhY:M 2 2 1 0 0 0 2 1 399 0 1:=R rfl
lemma rhZ:M 2 1 2 0 0 2 0 1 401 0 0:=Q rfl
lemma rh0:M 2 1 2 0 0 2 0 1 401 1 0:=Q rfl
lemma rh1:M 3 2 1 0 0 0 3 1 403 0 0:=R rfl
lemma rh2:M 3 2 1 0 0 0 3 1 403 0 1:=R rfl
lemma rh3:M 3 2 1 0 0 0 3 1 406 0 0:=R rfl
lemma rh4:M 3 2 1 0 0 0 3 1 406 0 1:=R rfl
lemma rh5:M 2 2 1 0 0 0 2 1 409 0 0:=R rfl
lemma rh6:M 2 2 1 0 0 0 2 1 409 0 1:=R rfl
lemma rh7:M 2 2 1 0 0 0 2 1 411 0 0:=R rfl
lemma rh8:M 2 2 1 0 0 0 2 1 411 0 1:=R rfl
lemma rh9:M 2 1 2 0 0 2 0 1 413 0 0:=Q rfl
lemma riA:M 2 1 2 0 0 2 0 1 413 1 0:=Q rfl
lemma riB:M 2 2 1 0 0 0 2 1 415 0 0:=R rfl
lemma riC:M 2 2 1 0 0 0 2 1 415 0 1:=R rfl
lemma riD:M 2 2 1 0 0 0 2 1 417 0 0:=R rfl
lemma riE:M 2 2 1 0 0 0 2 1 417 0 1:=R rfl
lemma riF:M 2 2 1 0 0 0 2 1 419 0 0:=R rfl
lemma riG:M 2 2 1 0 0 0 2 1 419 0 1:=R rfl
lemma riH:M 2 2 1 0 0 0 2 1 421 0 0:=R rfl
lemma riI:M 2 2 1 0 0 0 2 1 421 0 1:=R rfl
lemma riJ:M 3 1 2 0 0 3 0 1 423 0 0:=Q rfl
lemma riK:M 3 1 2 0 0 3 0 1 423 1 0:=Q rfl
lemma riL:M 3 2 1 0 0 0 3 1 426 0 0:=R rfl
lemma riM:M 3 2 1 0 0 0 3 1 426 0 1:=R rfl
lemma riN:M 2 1 2 0 0 2 0 1 429 0 0:=Q rfl
lemma riO:M 2 1 2 0 0 2 0 1 429 1 0:=Q rfl
lemma riP:M 3 2 1 0 0 0 3 1 431 0 0:=R rfl
lemma riQ:M 3 2 1 0 0 0 3 1 431 0 1:=R rfl
lemma riR:M 2 2 1 0 0 0 2 1 434 0 0:=R rfl
lemma riS:M 2 2 1 0 0 0 2 1 434 0 1:=R rfl
lemma riT:M 2 2 1 0 0 0 2 1 436 0 0:=R rfl
lemma riU:M 2 2 1 0 0 0 2 1 436 0 1:=R rfl
lemma riV:M 2 2 1 0 0 0 2 1 438 0 0:=R rfl
lemma riW:M 2 2 1 0 0 0 2 1 438 0 1:=R rfl
lemma riX:M 2 1 2 0 0 2 0 1 440 0 0:=Q rfl
lemma riY:M 2 1 2 0 0 2 0 1 440 1 0:=Q rfl
lemma riZ:M 3 2 1 0 0 0 3 1 442 0 0:=R rfl
lemma ri0:M 3 2 1 0 0 0 3 1 442 0 1:=R rfl
lemma ri1:M 3 2 1 0 0 0 3 1 445 0 0:=R rfl
lemma ri2:M 3 2 1 0 0 0 3 1 445 0 1:=R rfl
lemma ri3:M 2 2 1 0 0 0 2 1 448 0 0:=R rfl
lemma ri4:M 2 2 1 0 0 0 2 1 448 0 1:=R rfl
lemma ri5:M 2 2 1 0 0 0 2 1 450 0 0:=R rfl
lemma ri6:M 2 2 1 0 0 0 2 1 450 0 1:=R rfl
lemma ri7:M 2 1 2 0 0 2 0 1 452 0 0:=Q rfl
lemma ri8:M 2 1 2 0 0 2 0 1 452 1 0:=Q rfl
lemma ri9:M 2 2 1 0 0 0 2 1 454 0 0:=R rfl
lemma rjA:M 2 2 1 0 0 0 2 1 454 0 1:=R rfl
lemma rjB:M 2 2 1 0 0 0 2 1 456 0 0:=R rfl
lemma rjC:M 2 2 1 0 0 0 2 1 456 0 1:=R rfl
lemma rjD:M 2 2 1 0 0 0 2 1 458 0 0:=R rfl
lemma rjE:M 2 2 1 0 0 0 2 1 458 0 1:=R rfl
lemma rjF:M 2 1 2 0 0 2 0 1 460 0 0:=Q rfl
lemma rjG:M 2 1 2 0 0 2 0 1 460 1 0:=Q rfl
lemma rjH:M 3 2 1 0 0 0 3 1 462 0 0:=R rfl
lemma rjI:M 3 2 1 0 0 0 3 1 462 0 1:=R rfl
lemma rjJ:M 3 2 1 0 0 0 3 1 465 0 0:=R rfl
lemma rjK:M 3 2 1 0 0 0 3 1 465 0 1:=R rfl
lemma rjL:M 2 1 2 0 0 2 0 1 468 0 0:=Q rfl
lemma rjM:M 2 1 2 0 0 2 0 1 468 1 0:=Q rfl
lemma rjN:M 3 2 1 0 0 0 3 1 470 0 0:=R rfl
lemma rjO:M 3 2 1 0 0 0 3 1 470 0 1:=R rfl
lemma rjP:M 2 2 1 0 0 0 2 1 473 0 0:=R rfl
lemma rjQ:M 2 2 1 0 0 0 2 1 473 0 1:=R rfl
lemma rjR:M 2 2 1 0 0 0 2 1 475 0 0:=R rfl
lemma rjS:M 2 2 1 0 0 0 2 1 475 0 1:=R rfl
lemma rjT:M 2 2 1 0 0 0 2 1 477 0 0:=R rfl
lemma rjU:M 2 2 1 0 0 0 2 1 477 0 1:=R rfl
lemma rjV:M 2 1 2 0 0 2 0 1 479 0 0:=Q rfl
lemma rjW:M 2 1 2 0 0 2 0 1 479 1 0:=Q rfl
lemma rjX:M 3 2 1 0 0 0 3 1 481 0 0:=R rfl
lemma rjY:M 3 2 1 0 0 0 3 1 481 0 1:=R rfl
lemma rjZ:M 3 2 1 0 0 0 3 1 484 0 0:=R rfl
lemma rj0:M 3 2 1 0 0 0 3 1 484 0 1:=R rfl
lemma rj1:M 2 2 1 0 0 0 2 1 487 0 0:=R rfl
lemma rj2:M 2 2 1 0 0 0 2 1 487 0 1:=R rfl
lemma rj3:M 2 2 1 0 0 0 2 1 489 0 0:=R rfl
lemma rj4:M 2 2 1 0 0 0 2 1 489 0 1:=R rfl
lemma rj5:M 2 1 2 0 0 2 0 1 491 0 0:=Q rfl
lemma rj6:M 2 1 2 0 0 2 0 1 491 1 0:=Q rfl
lemma rj7:M 2 2 1 0 0 0 2 1 493 0 0:=R rfl
lemma rj8:M 2 2 1 0 0 0 2 1 493 0 1:=R rfl
lemma rj9:M 2 2 1 0 0 0 2 1 495 0 0:=R rfl
lemma rkA:M 2 2 1 0 0 0 2 1 495 0 1:=R rfl
lemma rkB:M 2 2 1 0 0 0 2 1 497 0 0:=R rfl
lemma rkC:M 2 2 1 0 0 0 2 1 497 0 1:=R rfl
lemma rkD:M 2 2 1 0 0 0 2 1 499 0 0:=R rfl
lemma rkE:M 2 2 1 0 0 0 2 1 499 0 1:=R rfl
lemma rkF:M 3 1 2 0 0 3 0 1 501 0 0:=Q rfl
lemma rkG:M 3 1 2 0 0 3 0 1 501 1 0:=Q rfl
lemma rkH:M 3 2 1 0 0 0 3 1 504 0 0:=R rfl
lemma rkI:M 3 2 1 0 0 0 3 1 504 0 1:=R rfl
lemma rkJ:M 2 1 2 0 0 2 0 1 507 0 0:=Q rfl
lemma rkK:M 2 1 2 0 0 2 0 1 507 1 0:=Q rfl
lemma rkL:M 3 2 1 0 0 0 3 1 509 0 0:=R rfl
lemma rkM:M 3 2 1 0 0 0 3 1 509 0 1:=R rfl
lemma rkN:M 2 2 1 0 0 0 2 1 512 0 0:=R rfl
lemma rkO:M 2 2 1 0 0 0 2 1 512 0 1:=R rfl
lemma rkP:M 2 2 1 0 0 0 2 1 514 0 0:=R rfl
lemma rkQ:M 2 2 1 0 0 0 2 1 514 0 1:=R rfl
lemma rkR:M 2 2 1 0 0 0 2 1 516 0 0:=R rfl
lemma rkS:M 2 2 1 0 0 0 2 1 516 0 1:=R rfl
lemma rkT:M 2 1 2 0 0 2 0 1 518 0 0:=Q rfl
lemma rkU:M 2 1 2 0 0 2 0 1 518 1 0:=Q rfl
lemma rkV:M 3 2 1 0 0 0 3 1 520 0 0:=R rfl
lemma rkW:M 3 2 1 0 0 0 3 1 520 0 1:=R rfl
lemma rkX:M 3 2 1 0 0 0 3 1 523 0 0:=R rfl
lemma rkY:M 3 2 1 0 0 0 3 1 523 0 1:=R rfl
lemma rkZ:M 2 2 1 0 0 0 2 1 526 0 0:=R rfl
lemma rk0:M 2 2 1 0 0 0 2 1 526 0 1:=R rfl
lemma rk1:M 2 2 1 0 0 0 2 1 528 0 0:=R rfl
lemma rk2:M 2 2 1 0 0 0 2 1 528 0 1:=R rfl
lemma rk3:M 2 1 2 0 0 2 0 1 530 0 0:=Q rfl
lemma rk4:M 2 1 2 0 0 2 0 1 530 1 0:=Q rfl
lemma rk5:M 2 2 1 0 0 0 2 1 532 0 0:=R rfl
lemma rk6:M 2 2 1 0 0 0 2 1 532 0 1:=R rfl
lemma rk7:M 2 2 1 0 0 0 2 1 534 0 0:=R rfl
lemma rk8:M 2 2 1 0 0 0 2 1 534 0 1:=R rfl
lemma rk9:M 2 2 1 0 0 0 2 1 536 0 0:=R rfl
lemma rlA:M 2 2 1 0 0 0 2 1 536 0 1:=R rfl
lemma rlB:M 2 1 2 0 0 2 0 1 538 0 0:=Q rfl
lemma rlC:M 2 1 2 0 0 2 0 1 538 1 0:=Q rfl
lemma rlD:M 3 2 1 0 0 0 3 1 540 0 0:=R rfl
lemma rlE:M 3 2 1 0 0 0 3 1 540 0 1:=R rfl
lemma rlF:M 3 2 1 0 0 0 3 1 543 0 0:=R rfl
lemma rlG:M 3 2 1 0 0 0 3 1 543 0 1:=R rfl
lemma rlH:M 2 1 2 0 0 2 0 1 546 0 0:=Q rfl
lemma rlI:M 2 1 2 0 0 2 0 1 546 1 0:=Q rfl
lemma rlJ:M 3 2 1 0 0 0 3 1 548 0 0:=R rfl
lemma rlK:M 3 2 1 0 0 0 3 1 548 0 1:=R rfl
lemma rlL:M 2 2 1 0 0 0 2 1 551 0 0:=R rfl
lemma rlM:M 2 2 1 0 0 0 2 1 551 0 1:=R rfl
lemma rlN:M 2 2 1 0 0 0 2 1 553 0 0:=R rfl
lemma rlO:M 2 2 1 0 0 0 2 1 553 0 1:=R rfl
lemma rlP:M 2 2 1 0 0 0 2 1 555 0 0:=R rfl
lemma rlQ:M 2 2 1 0 0 0 2 1 555 0 1:=R rfl
lemma rlR:M 2 1 2 0 0 2 0 1 557 0 0:=Q rfl
lemma rlS:M 2 1 2 0 0 2 0 1 557 1 0:=Q rfl
lemma rlT:M 3 2 1 0 0 0 3 1 559 0 0:=R rfl
lemma rlU:M 3 2 1 0 0 0 3 1 559 0 1:=R rfl
lemma rlV:M 3 2 1 0 0 0 3 1 562 0 0:=R rfl
lemma rlW:M 3 2 1 0 0 0 3 1 562 0 1:=R rfl
lemma rlX:M 2 2 1 0 0 0 2 1 565 0 0:=R rfl
lemma rlY:M 2 2 1 0 0 0 2 1 565 0 1:=R rfl
lemma rlZ:M 2 2 1 0 0 0 2 1 567 0 0:=R rfl
lemma rl0:M 2 2 1 0 0 0 2 1 567 0 1:=R rfl
lemma rl1:M 2 1 2 0 0 2 0 1 569 0 0:=Q rfl
lemma rl2:M 2 1 2 0 0 2 0 1 569 1 0:=Q rfl
lemma rl3:M 2 2 1 0 0 0 2 1 571 0 0:=R rfl
lemma rl4:M 2 2 1 0 0 0 2 1 571 0 1:=R rfl
lemma rl5:M 2 2 1 0 0 0 2 1 573 0 0:=R rfl
lemma rl6:M 2 2 1 0 0 0 2 1 573 0 1:=R rfl
lemma rl7:M 2 2 1 0 0 0 2 1 575 0 0:=R rfl
lemma rl8:M 2 2 1 0 0 0 2 1 575 0 1:=R rfl
lemma rl9:M 2 2 1 0 0 0 2 1 577 0 0:=R rfl
lemma rmA:M 2 2 1 0 0 0 2 1 577 0 1:=R rfl
lemma rmB:M 3 1 2 0 0 3 0 1 579 0 0:=Q rfl
lemma rmC:M 3 1 2 0 0 3 0 1 579 1 0:=Q rfl
lemma rmD:M 3 2 1 0 0 0 3 1 582 0 0:=R rfl
lemma rmE:M 3 2 1 0 0 0 3 1 582 0 1:=R rfl
lemma rmF:M 2 1 2 0 0 2 0 1 585 0 0:=Q rfl
lemma rmG:M 2 1 2 0 0 2 0 1 585 1 0:=Q rfl
lemma rmH:M 3 2 1 0 0 0 3 1 587 0 0:=R rfl
lemma rmI:M 3 2 1 0 0 0 3 1 587 0 1:=R rfl
lemma rmJ:M 2 2 1 0 0 0 2 1 590 0 0:=R rfl
lemma rmK:M 2 2 1 0 0 0 2 1 590 0 1:=R rfl
lemma rmL:M 2 2 1 0 0 0 2 1 592 0 0:=R rfl
lemma rmM:M 2 2 1 0 0 0 2 1 592 0 1:=R rfl
lemma rmN:M 2 2 1 0 0 0 2 1 594 0 0:=R rfl
lemma rmO:M 2 2 1 0 0 0 2 1 594 0 1:=R rfl
lemma rmP:M 2 1 2 0 0 2 0 1 596 0 0:=Q rfl
lemma rmQ:M 2 1 2 0 0 2 0 1 596 1 0:=Q rfl
lemma rmR:M 3 2 1 0 0 0 3 1 598 0 0:=R rfl
lemma rmS:M 3 2 1 0 0 0 3 1 598 0 1:=R rfl
lemma rmT:M 3 2 1 0 0 0 3 1 601 0 0:=R rfl
lemma rmU:M 3 2 1 0 0 0 3 1 601 0 1:=R rfl
lemma rmV:M 2 2 1 0 0 0 2 1 604 0 0:=R rfl
lemma rmW:M 2 2 1 0 0 0 2 1 604 0 1:=R rfl
lemma rmX:M 2 2 1 0 0 0 2 1 606 0 0:=R rfl
lemma rmY:M 2 2 1 0 0 0 2 1 606 0 1:=R rfl
lemma rmZ:M 2 1 2 0 0 2 0 1 608 0 0:=Q rfl
lemma rm0:M 2 1 2 0 0 2 0 1 608 1 0:=Q rfl
lemma rm1:M 2 2 1 0 0 0 2 1 610 0 0:=R rfl
lemma rm2:M 2 2 1 0 0 0 2 1 610 0 1:=R rfl
lemma rm3:M 2 2 1 0 0 0 2 1 612 0 0:=R rfl
lemma rm4:M 2 2 1 0 0 0 2 1 612 0 1:=R rfl
lemma rm5:M 2 2 1 0 0 0 2 1 614 0 0:=R rfl
lemma rm6:M 2 2 1 0 0 0 2 1 614 0 1:=R rfl
lemma rm7:M 2 1 2 0 0 2 0 1 616 0 0:=Q rfl
lemma rm8:M 2 1 2 0 0 2 0 1 616 1 0:=Q rfl
lemma rm9:M 3 2 1 0 0 0 3 1 618 0 0:=R rfl
lemma rnA:M 3 2 1 0 0 0 3 1 618 0 1:=R rfl
abbrev xX:=a k7 aN
abbrev l8:=a aN aN
abbrev R8:=a l8 l8
abbrev R9:=my 4 311 100
abbrev pGS:=my 2 38 1
abbrev pGT:=my 2 19 2
abbrev FR:=a (d pGT pGT) uL
abbrev pGU:=a (d pGS pGS) FR
abbrev Sa:=d pGU d4
abbrev pGV:=d Sa Sa
abbrev pGW:=mz 4 19 1
abbrev Sb:=b pGW pGW
abbrev Sc:=e uC bX
abbrev Sd:=a (g Sb (a (a Sc f8) gD)) FA
abbrev pGX:=my 2 39 2
abbrev qZ:=a FR (d pGX pGX)
abbrev Se:=d qZ aI
abbrev xY:=d Se Se
abbrev pGY:=E 1 wB pwU
abbrev pGZ:=g Sb (a pGY gD)
abbrev FS:=c d4 d4
abbrev Sf:=a pU gI
abbrev xZ:=g iS Sf
abbrev pG0:=mz 4 9 1
abbrev Sg:=b pG0 pG0
abbrev q0:=a (d Sg Sg) i3
abbrev pG1:=p fQ fY
abbrev Sh:=d pG1 pG1
abbrev q1:=r bK vK
abbrev FT:=a q1 q1
abbrev pG2:=a (a Sh i3) (a FT FT)
abbrev pG3:=d (j (g FS (a xZ o3)) (m (a aI aI) (g l2 l2))) (a (a (a (a q0 q0) pG2) xY) (a xY xY))
abbrev pG4:=d (my 2 77 66) d5
abbrev FU:=my 2 39 33
abbrev FV:=d FU e0
abbrev FW:=g (d pG4 pG4) (a pr1 (d FV FV))
abbrev pG5:=q FW FW
abbrev pG6:=e kD e4
abbrev e5:=c cO pG6
abbrev pG7:=a e5 e5
abbrev pG8:=f e5 e5
abbrev pG9:=n kW Fi
abbrev pHA:=p pG9 (e tM h8)
abbrev pHB:=b tM tM
abbrev pHC:=d pHB pHB
abbrev FX:=c gT gT
abbrev pHD:=a FX FX
abbrev pHE:=c dD (e oZ Fy)
abbrev pHF:=c pHE pHE
abbrev pHG:=p aZ t2
abbrev pHH:=f (d pHG pHG) (v aY iY)
abbrev pHI:=f FX FX
abbrev x0:=d c4 Cc
abbrev FY:=b t8 bK
abbrev FZ:=a x0 FY
abbrev Si:=a FZ (a FY FY)
abbrev pHJ:=c Si pHD
abbrev pHK:=my 7 19 19
abbrev pHL:=my 2 20 13
abbrev Sj:=y Mh bB
abbrev pHM:=w pHL Sj
abbrev pHN:=e f2 e4
abbrev F0:=f cO pHN
abbrev Sk:=b cG cG
abbrev Sl:=e cG (c cL cL)
abbrev x1:=d Pc gM
abbrev pHO:=c (g (b pHK (b (mz 7 19 7) pHK)) (e pHM (a CC CC))) (a (p F0 (e Sk Sl)) (e x1 (e x1 (e x1 (a cL qP)))))
abbrev pHP:=g pHO pHO
abbrev pHQ:=j pHP pHP
abbrev Sm:=my 3 311 136
abbrev q2:=a DL aS
abbrev i4:=a dW aS
abbrev F1:=a q2 i4
abbrev pHR:=g bQ F1
abbrev Sn:=a aS aS
abbrev pHS:=a bQ (a Ez Sn)
abbrev So:=d (j pHR (g F1 F1)) (a pHS (a iC iC))
abbrev Sp:=my 15 311 260
abbrev pHT:=a Ru (a l6 l6)
abbrev x2:=r a6 a6
abbrev pHU:=d l6 l6
abbrev pHV:=o (my 6 311 113) (k (d pHT pHT) (a (a (k (d l4 l4) (a pBK (f x2 x2))) prO) (a pHU pHU)))
abbrev pHW:=x pHV pHV
abbrev rnH:=J 21 (K 15 (K 6 (J 4 (K 1 (i (i (i (i (i (i (h rfT rfU) (i (s rfV rfW) (h rfX rfY))) (i (i (h rfZ rf0) (h rf1 rf2)) (i (h rf3 rf4) (i (s rf5 rf6) (h rf7 rf8))))) (i (i (h rf9 rgA) (i (s rgB rgC) (h rgD rgE))) (i (i (h rgF rgG) (h rgH rgI)) (i (h rgJ rgK) (i (s rgL rgM) (h rgN rgO)))))) (i (i (i (h rgP rgQ) (i (s rgR rgS) (h rgT rgU))) (i (i (h rgV rgW) (h rgX rgY)) (i (h rgZ rg0) (i (s rg1 rg2) (h rg3 rg4))))) (i (i (h rg5 rg6) (i (h rg7 rg8) (i (h rg9 rhA) (s rhB rhC)))) (i (i (h rhD rhE) (h rhF rhG)) (i (h rhH rhI) (i (s rhJ rhK) (h rhL rhM))))))) (i (i (i (i (h rhN rhO) (i (s rhP rhQ) (h rhR rhS))) (i (i (h rhT rhU) (h rhV rhW)) (i (h rhX rhY) (i (s rhZ rh0) (h rh1 rh2))))) (i (i (h rh3 rh4) (i (h rh5 rh6) (i (h rh7 rh8) (s rh9 riA)))) (i (i (h riB riC) (h riD riE)) (i (h riF riG) (i (h riH riI) (s riJ riK)))))) (i (i (i (h riL riM) (i (s riN riO) (h riP riQ))) (i (i (h riR riS) (h riT riU)) (i (h riV riW) (i (s riX riY) (h riZ ri0))))) (i (i (h ri1 ri2) (i (h ri3 ri4) (i (h ri5 ri6) (s ri7 ri8)))) (i (i (h ri9 rjA) (h rjB rjC)) (i (h rjD rjE) (i (s rjF rjG) (h rjH rjI)))))))) (i (i (i (i (i (h rjJ rjK) (i (s rjL rjM) (h rjN rjO))) (i (i (h rjP rjQ) (h rjR rjS)) (i (h rjT rjU) (i (s rjV rjW) (h rjX rjY))))) (i (i (h rjZ rj0) (i (h rj1 rj2) (i (h rj3 rj4) (s rj5 rj6)))) (i (i (h rj7 rj8) (h rj9 rkA)) (i (h rkB rkC) (i (h rkD rkE) (s rkF rkG)))))) (i (i (i (h rkH rkI) (i (s rkJ rkK) (h rkL rkM))) (i (i (h rkN rkO) (h rkP rkQ)) (i (h rkR rkS) (i (s rkT rkU) (h rkV rkW))))) (i (i (h rkX rkY) (i (h rkZ rk0) (i (h rk1 rk2) (s rk3 rk4)))) (i (i (h rk5 rk6) (h rk7 rk8)) (i (h rk9 rlA) (i (s rlB rlC) (h rlD rlE))))))) (i (i (i (i (h rlF rlG) (i (s rlH rlI) (h rlJ rlK))) (i (i (h rlL rlM) (h rlN rlO)) (i (h rlP rlQ) (i (s rlR rlS) (h rlT rlU))))) (i (i (h rlV rlW) (i (h rlX rlY) (i (h rlZ rl0) (s rl1 rl2)))) (i (i (h rl3 rl4) (h rl5 rl6)) (i (h rl7 rl8) (i (h rl9 rmA) (s rmB rmC)))))) (i (i (i (h rmD rmE) (i (s rmF rmG) (h rmH rmI))) (i (i (h rmJ rmK) (h rmL rmM)) (i (h rmN rmO) (i (s rmP rmQ) (h rmR rmS))))) (i (i (h rmT rmU) (i (h rmV rmW) (i (h rmX rmY) (s rmZ rm0)))) (i (i (h rm1 rm2) (h rm3 rm4)) (i (h rm5 rm6) (i (s rm7 rm8) (h rm9 rnA))))))))) (N (U (V (g (b (my 5 155 124) (mz 5 155 4)) (c (a xX l8) (e (my 2 156 96) R8))))))) (N (U (V (E 4 R9 (E 4 R9 (E 4 R9 (j (j pGV (w Sd Sd)) (j xY (j RF (w pGZ pGZ))))))))))) (N (U (V (x pG3 pG3))))) (N (U (V (A 8 (o (m pG5 pG5) (j (a (g (c pG7 pG7) (F 1 pG8 (c (a pHA (f pHC pHC)) pHD))) pHF) (j pHF (j (f (a pHH pHH) (f pHI pHI)) (F 1 pHJ pHJ))))) (C 4 pHQ pHQ)))))) (N (U (V (B 12 (b (u (t (d Sm (b Sm Sm)) So) (l So So)) (b Sp (b Sp Sp))) (u pHW pHW)))))
abbrev F2:=my 3 77 47
abbrev pHX:=a DL eK
abbrev Sq:=c i4 i4
abbrev Sr:=a (a h3 c7) Sq
abbrev pHY:=b (my 3 19 13) c6
abbrev x3:=mz 3 39 2
abbrev q3:=a kB (d pA pA)
abbrev x4:=e gK q3
abbrev x5:=b x3 x3
abbrev l9:=d x3 x5
abbrev pHZ:=b pmM (p pAP Qj)
abbrev mA:=my 7 10 5
abbrev mB:=p cS CF
abbrev Ss:=b mA mB
abbrev St:=b lW cX
abbrev F3:=f St St
abbrev pH0:=my 2 8 1
abbrev pH1:=d pH0 pH0
abbrev Su:=a cS pH1
abbrev Sv:=E 2 (my 2 7 4) (y BF bI)
abbrev Sw:=mz 3 8 2
abbrev x6:=my 2 8 5
abbrev Sx:=E 1 x6 m9
abbrev pH2:=w Sw Sx
abbrev pH3:=my 3 15 9
abbrev F4:=a aV aA
abbrev Sy:=a (r Ca Ca) Qb
abbrev pH4:=k (f pHZ (f (b mA (b mA (b mA Ss))) (b F3 F3))) (f (d (o (e Su (c nI nI)) (d (g (D 2 tP Sv) pH2) (d pH3 F4))) Sy) (d Sy Sy))
abbrev q4:=d aJ aJ
abbrev pH5:=d dP dP
abbrev Sz:=a (a (r c3 aP) pH5) c2
abbrev pH6:=g q4 (a Sz (d o0 o0))
abbrev pH7:=w pH6 pH6
abbrev q5:=d lP lP
abbrev SA:=k q5 (a Ow c2)
abbrev F5:=mz 4 38 3
abbrev pH8:=my 2 9 2
abbrev x7:=a ppC (a (d pH8 pH8) eG)
abbrev SB:=b F5 (c x7 x7)
abbrev pH9:=my 3 39 22
abbrev F6:=a iH cM
abbrev mC:=a gH F6
abbrev pIA:=a p7 (n mV iW)
abbrev pIB:=f p6 p6
abbrev SC:=a pIB pIB
abbrev SD:=a iG bD
abbrev mD:=a bD bD
abbrev pIC:=c SD mD
abbrev pID:=e QW KO
abbrev pIE:=y oA dT
abbrev F7:=b QN QN
abbrev SE:=d cK F7
abbrev pIF:=w pIC (a (a (b (e (mr 2 18) pID) (c pIE pIE)) SE) (a SE SE))
abbrev pIG:=D 2 pIF pIF
abbrev pIH:=k Ew Ew
abbrev pII:=g prR q2
abbrev pIJ:=my 2 78 60
abbrev pIK:=a bR bR
abbrev SF:=d pIJ pIK
abbrev q6:=a eP eP
abbrev pIL:=c q6 q6
abbrev pIM:=b (c (d pII SF) (d SF SF)) (b (my 8 78 63) (c pIL pIL))
abbrev pIN:=a gJ gJ
abbrev pIO:=g o7 (a pU k5)
abbrev pIP:=mz 4 39 2
abbrev SG:=b pIP pIP
abbrev aC:=a o2 cM
abbrev q7:=d aC aC
abbrev pIQ:=e gY q7
abbrev F8:=a (c NV NV) pIQ
abbrev pIR:=d Ew (b F8 F8)
abbrev pIS:=A 27 (B 15 (A 6 (l (d (t (b F2 F2) (t F2 (x F2 (j pHX (j eK lN))))) (b Sr Sr)) (b (t (a (a pHY pHY) (d x3 x4)) (e (j (a gC c6) (g gC Oh)) (a (a v8 v8) l9))) (c DQ DQ))) (k pH4 pH4)) (A 8 (l (D 2 pH7 pH7) (b (c (k q4 SA) (a SB (e pH9 (d pH9 i4)))) (e (e (my 2 77 55) mC) (a (a pIA pIA) (a (a p7 (e (my 3 10 7) s4)) SC))))) (B 4 pIG pIG))) (B 15 (u (D 6 (b (my 6 156 85) (a Pr Pr)) pIH) (k pIM pIM)) (u (x pIH (b (t (a (a bD gJ) pIN) (g (g pIO pIO) (a DT SG))) (a F8 F8))) (k pIR pIR)))
abbrev SH:=a Ex aC
abbrev pIT:=g iT (a pO aC)
abbrev pIU:=E 2 (a SH OG) (w pIT pIT)
abbrev pIV:=e (mz 2 38 2) aJ
abbrev pIW:=d pIV pIV
abbrev SI:=g pIW Nr
abbrev cQ:=d k9 k9
abbrev SJ:=a (n k0 cQ) bF
abbrev g0:=d vO vO
abbrev pIX:=a SJ g0
abbrev SK:=r cP gQ
abbrev pIY:=r cP cP
abbrev SM:=a SK (a pIY pIY)
abbrev pIZ:=my 4 5 1
abbrev pI0:=b pIZ pIZ
abbrev x8:=v fK pI0
abbrev SN:=f x8 QY
abbrev pI1:=mz 6 10 1
abbrev pI2:=a SN (b pI1 pI1)
abbrev SO:=mz 6 20 2
abbrev SP:=g SM (b pI2 (b SO SO))
abbrev pI3:=j (g (a SM SM) SP) (g SP SP)
abbrev pI4:=D 6 (x (C 2 pIU pIU) (x (c Rs Rs) (j SI (g pIX pIX)))) (x pI3 pI3)
abbrev pI5:=D 13 pI4 pI4
abbrev pI6:=D 26 pI5 pI5
abbrev SQ:=a xP gJ
abbrev pI7:=e SQ (a (e (my 2 38 36) Ez) (a cK iD))
abbrev pI8:=C 1 pI7 pI7
abbrev pI9:=D 2 pI8 pI8
abbrev SR:=d bE bE
abbrev pJA:=b (my 4 39 32) (c F6 F6)
abbrev SS:=mz 8 19 7
abbrev pJB:=d gX (b gX (a tH (f cI cI)))
abbrev pJC:=e gX (e gX pJB)
abbrev SU:=e gX pJC
abbrev SV:=b SS SU
abbrev x9:=n hH EC
abbrev pJD:=d x9 x9
abbrev pJE:=b Cj DB
abbrev pJF:=Z 0 0 0 (U (V (U cE))) (V (U cE))
abbrev pJG:=b Ee p3
abbrev pJH:=g SV (e (a (p Cl kI) pJE) (a (n oS (v oS (r ML (f pJF pJF)))) (b Ee pJG)))
abbrev pJI:=B 5 (B 4 pI9 pI9) (j (c (b (c (a (a Qs c2) SR) pJA) (b (my 8 39 35) (c o3 o3))) (a SV (a pJD pJD))) (q pJH pJH))
abbrev pJJ:=A 13 pJI pJI
abbrev pJK:=C 26 pJJ pJJ
abbrev pJL:=d Mj Mj
abbrev SW:=c pJL pJL
abbrev pJM:=X 3 0 0 d7 (V aE)
abbrev pJN:=a pJM pJM
abbrev F9:=a x2 x2
abbrev Ga:=b h1 pmC
abbrev pJO:=r dO dO
abbrev Gb:=a (b h1 Ga) (f pJO pJO)
abbrev pJP:=c q3 (c q3 q3)
abbrev pJQ:=a (a Gb Gb) (b wP (b wP pJP))
abbrev SX:=a aJ gP
abbrev pJR:=j lP lN
abbrev pJS:=b (t SX (t SX (d (j pHX pJR) SX))) (c Rp Rp)
abbrev SY:=x pJS pJS
abbrev SZ:=D 6 SY SY
abbrev pJT:=B 24 (B 12 (D 6 (b (k (a SW SW) (k SW (f (c (e eQ (a pJN pJN)) F9) (c F9 F9)))) (c pJQ pJQ)) SY) SZ) (B 12 SZ SZ)
abbrev Gc:=a cO cL
abbrev S0:=d (mr 2 20) pA
abbrev pJU:=w S0 S0
abbrev pJV:=a Nh pCP
abbrev S1:=c Ed Ed
abbrev yA:=c S1 S1
abbrev pJW:=b (my 8 39 34) yA
abbrev pJX:=b pJW pJW
abbrev yB:=b iF iF
abbrev mE:=d c5 c5
abbrev e6:=a yB mE
abbrev pJY:=d ptE e6
abbrev S2:=l (c (d (k (d Gc Gc) (o Dl (E 2 S0 pJU))) (d pJV pJV)) pJX) (c (j (a (v (n (e dV sV) (f Q6 Q6)) pzB) (d Do Do)) (w pJY pJY)) pJX)
abbrev S3:=e bS QF
abbrev pJZ:=b (my 15 19 17) (f QE (c hO S3))
abbrev S4:=b pBN QB
abbrev pJ0:=mz 10 15 9
abbrev S5:=b pJ0 QG
abbrev pJ1:=my 16 39 34
abbrev e7:=e gK x4
abbrev pJ2:=b (my 4 39 39) (mz 4 39 4)
abbrev S6:=mr 2 39
abbrev pJ3:=C 5 S2 (m (k (b pJZ pJZ) (f (e (o (mz 6 15 4) (k sL (f Qy dA))) (b S4 S4)) (b S5 S5))) (C 2 (b pJ1 (c yA yA)) (C 2 pJ1 (m (c e7 e7) (m pJ2 (m gL (w S6 S6)))))))
abbrev S7:=mz 6 19 2
abbrev pJ4:=c (d (o prN (g (C 2 S7 (j (b D2 PL) (F 1 x8 x8))) (C 1 SO pI2))) (d Ro Ro)) (d Na Na)
abbrev pJ5:=my 3 78 7
abbrev pJ6:=c prT (b pJ5 pJ5)
abbrev S8:=a cK cK
abbrev Gd:=a (a v3 iD) S8
abbrev S9:=my 6 78 26
abbrev pJ7:=b S9 (d C1 C1)
abbrev pJ8:=e aR w8
abbrev Ta:=a (a kW cF) aA
abbrev pJ9:=e Fj w8
abbrev pKA:=f tS gU
abbrev pKB:=m (a pJ8 (a P1 (a gU gU))) (c (a (w Ta Ta) lU) (a pJ9 (a pKA (f gU gU))))
abbrev yC:=d dK dK
abbrev pKC:=f yC yC
abbrev pKD:=r (b (f BJ aU) pKC) oL
abbrev pKE:=a pKD (d QL QL)
abbrev Ge:=d lV bR
abbrev pKF:=n b8 n4
abbrev yD:=a pKF (a n4 n4)
abbrev Tb:=e Ge (a yD SC)
abbrev Gf:=e c9 (a Bi Bi)
abbrev pKG:=e dR DN
abbrev pKH:=a (a pKG pKG) (a pDH (e a8 (a kC kC)))
abbrev pKI:=e (g c7 (a Gf f5)) (b pKH pKH)
abbrev pKJ:=q pKI pKI
abbrev Tc:=e f2 pG6
abbrev pKK:=c e4 e4
abbrev pKL:=f Tc pKK
abbrev Td:=p f4 Es
abbrev pKM:=my 6 10 2
abbrev pKN:=b pKM Td
abbrev pKO:=my 6 10 3
abbrev pKP:=b pKO pKO
abbrev pKQ:=k pl5 (d (n kX wT) (b pKP pKP))
abbrev Gg:=my 6 19 5
abbrev pKR:=b xQ xQ
abbrev Te:=n cP pKR
abbrev Tf:=e Gg (e Gg (d Gg (b Gg Te)))
abbrev pKS:=a dI dI
abbrev Tg:=a pKS pKS
abbrev Gh:=my 3 63 7
abbrev pKT:=d Gh (b Gh Gh)
abbrev pKU:=d (k (d lF lF) (d (g (g qE qE) gO) Tg)) (e Gh pKT)
abbrev pKV:=my 2 16 6
abbrev pKW:=d pKV pKV
abbrev pKX:=my 2 32 12
abbrev pKY:=d pKX pKX
abbrev q8:=a (a Su pKW) pKY
abbrev Th:=my 3 63 12
abbrev Gi:=d kN (d Th (b Th Th))
abbrev Gj:=f lT lT
abbrev Ti:=d Gj Gj
abbrev Tj:=d tA tA
abbrev pKZ:=d j1 j1
abbrev pK0:=a pv3 Ef
abbrev pK1:=b (my 6 32 31) (a pK0 pK0)
abbrev pK2:=a (a (a (r CL Ti) (d Tj Tj)) (d pKZ pKZ)) (b pK1 pK1)
abbrev Gk:=e pKU pK2
abbrev pK3:=l (d pKU (b (e q8 (d q8 q8)) Gi)) Gk
abbrev pK4:=e Cw Cz
abbrev Tk:=d Cy Cy
abbrev Tl:=mz 12 15 7
abbrev pK5:=b Tl (b Tl Tl)
abbrev pK6:=f QI K3
abbrev pK7:=f cP cP
abbrev Tm:=my 3 12 5
abbrev Tn:=b Tm Tm
abbrev To:=d Tm Tn
abbrev pK8:=o (c pK4 (c Tk Tk)) (a (k pK5 (c (a pK6 dQ) (a pK7 pK7))) (a (f (e wI To) pP) (f pP pP)))
abbrev Tp:=o pK8 pK8
abbrev pK9:=D 6 Tp Tp
abbrev pLA:=a nI eB
abbrev i5:=a pLA a3
abbrev Gl:=v bT a4
abbrev pLB:=a Gl bK
abbrev pLC:=a pLB Bt
abbrev i6:=a (a (a aQ BE) (b Pj (my 3 18 18))) hL
abbrev Tq:=e q8 i6
abbrev pLD:=Z 15 0 0 (V (U EV)) (U (V (U v5)))
abbrev pLE:=r Qn Qn
abbrev pLF:=r v5 v5
abbrev Tr:=n cI ppV
abbrev Ts:=b hD cI
abbrev pLG:=r Ts Ts
abbrev Tt:=my 2 63 54
abbrev pLH:=a nI fG
abbrev cR:=a pLH a3
abbrev yE:=d cR cR
abbrev Tu:=mz 7 63 4
abbrev Gm:=b Tu (b Tu Tu)
abbrev pLI:=my 2 39 23
abbrev Tv:=e pLI vD
abbrev Tw:=mz 2 78 1
abbrev pLJ:=d Tw Tw
abbrev Tx:=e Db pLJ
abbrev pLK:=a xX aI
abbrev pLL:=m (b (my 3 156 123) (a (a Tv Tv) Tx)) (C 2 (my 4 156 140) (q pLK pLK))
abbrev pLM:=C 2 pLL pLL
abbrev Ty:=mz 3 7 1
abbrev yF:=b Ty Ty
abbrev mF:=p aZ yF
abbrev q9:=d OR mF
abbrev Tz:=Z 6 0 0 (U (V (U fV))) (V (U PY))
abbrev pLN:=Z 2 0 0 (V Tz) (V (U Fi))
abbrev pLO:=a q9 (a pLN pLN)
abbrev Gn:=a k7 bD
abbrev pLP:=C 2 (e (my 3 78 45) (e iC (d iC iC))) (m (a (a (a q9 q9) pLO) (a (b (my 3 18 15) pID) pLO)) (C 2 (my 4 78 70) (q Gn Gn)))
abbrev pLQ:=d qQ oM
abbrev pLR:=e qQ pLQ
abbrev TA:=my 3 20 15
abbrev pLS:=my 4 20 10
abbrev pLT:=c OF (a (a Ga (f pLR pLR)) (e TA (e TA (b pLS cK))))
abbrev Go:=f fJ n7
abbrev pLU:=a Go Go
abbrev pLV:=c (a poZ qV) pLU
abbrev pLW:=a pB9 E4
abbrev pLX:=c pLW pLW
abbrev pLY:=mz 12 41 6
abbrev i7:=e (my 2 18 18) aR
abbrev TB:=a i7 cK
abbrev pLZ:=e QQ (a TB S8)
abbrev pL0:=a (d FR aN) FA
abbrev pL1:=q (g pLZ pLZ) (e (a qY aI) (a pL0 pL0))
abbrev pL2:=my 6 39 9
abbrev TC:=a c9 cH
abbrev pL3:=d bR bR
abbrev TD:=g iN TC
abbrev pL4:=e TD (d DI DI)
abbrev pL5:=my 6 9 1
abbrev pL6:=my 6 20 5
abbrev pL7:=b pL6 pL6
abbrev TE:=mz 6 18 2
abbrev pL8:=c iU (b TE TE)
abbrev TF:=c cK (c cK cK)
abbrev pL9:=y uU aH
abbrev pMA:=c (a (p Cl uD) qV) M8
abbrev pMB:=my 9 12 3
abbrev pMC:=n aH (f aX aX)
abbrev pMD:=f pMC pMC
abbrev pME:=a (f (b pMB pMB) pMD) (b (my 12 20 10) (mz 12 20 6))
abbrev pMF:=C 6 (o pL1 pL1) (k (b (g (m (b pL2 pL2) (e (g poW TC) pL3)) (c pL4 (a (a (b pL5 pL5) Mo) pL7))) (a (a pL8 TF) (a TF TF))) (b (j (g pL8 (f (e pL9 PD) oB)) (g pMA pMA)) (a pME pME)))
abbrev pMG:=c O8 O8
abbrev rA:=a h3 uJ
abbrev pMH:=E 1 (my 2 10 6) DS
abbrev pMI:=g gE (a pMH fE)
abbrev pMJ:=m rA (q pMI pMI)
abbrev pMK:=my 19 24 9
abbrev pML:=my 10 24 9
abbrev pMM:=g (m (c pMG pMG) pMJ) (F 1 (b pMK pMK) (c (a (f c9 (f iF (f m8 m8))) pMD) (b pML pML)))
abbrev pMN:=o pMM pMM
abbrev pMO:=C 6 pMN pMN
abbrev Gp:=C 12 pMO pMO
abbrev pMP:=D 24 Gp Gp
abbrev roA:=K 363 (K 208 (J 108 rnH (N (U (V (C 54 pIS pIS))))) (N (U (V (A 104 (D 52 pI6 pI6) (C 52 pJK pJK)))))) (N (U (V (A 183 (A 90 (C 45 pJT pJT) (C 45 (B 23 (A 11 pJ3 pJ3) (C 11 (u (k pJ4 pJ4) (l (d (b pJ6 (e qZ Gd)) pJ7) (d (b pJ6 (b S9 S9)) pJ7))) (B 4 (k (C 2 pKB pKB) (c (k (d M6 M6) pKE) (b Tb Tb))) (j pKJ pKJ)))) (F 21 (B 12 (C 6 (k (F 3 (f (b pKL pKL) (f (d Td Td) (e pKM (d pKN pKN)))) (c pKQ Tf)) (f (c pKQ (d Te Te)) (c Tf Tf))) pK3) pK9) (B 12 (D 6 (b (b (c (t i5 (j (g puE (a LG Bt)) (g pLC pLC))) (e i5 (d i5 i5))) (c Tq (e q8 Tq))) (e (a (a (a pLD pLE) (a pLF Tr)) (a (a Tr Tr) (a pLG pLG))) (b (e Tt (e cR yE)) Gm))) Tp) pK9)))) (B 96 (D 48 (C 24 (B 7 (D 4 pLM pLM) (k (D 2 pLP pLP) (o (a pLT pLT) (b (j (c (a (g h2 Gf) Mq) (a (a fI qV) (e uL cK))) (g pLV pLV)) (a (c pLX pLX) (b pLY pLY)))))) (B 12 pMF pMF)) (A 24 Gp Gp)) (A 48 pMP pMP))))))
abbrev Gq:=my 3 38 19
abbrev TG:=d Gq aJ
abbrev pMQ:=my 7 9 9
abbrev TH:=b (mz 7 9 7) pMQ
abbrev TI:=a TH mB
abbrev pMR:=b Sw Sw
abbrev pMS:=d iQ iQ
abbrev TJ:=f pMS pMS
abbrev pMT:=a pz5 yF
abbrev pMU:=d pMT pMT
abbrev yG:=c pMU pMU
abbrev pMV:=k (c (e Gq q4) (c TG (e Gq (c TG TG)))) (l (b (my 7 39 34) (a TI Fz)) (k (c tU tU) (a (f (x pMR (a BH BY)) TJ) yG)))
abbrev pMW:=o pMV pMV
abbrev pMX:=a aE tX
abbrev pMY:=o (my 3 20 17) (a EB pMX)
abbrev pMZ:=a xG w4
abbrev pM0:=a pMZ pMZ
abbrev TK:=b (mz 5 10 5) (my 5 10 10)
abbrev pM1:=b (mz 5 20 5) (my 5 20 20)
abbrev pM2:=a (a (n a0 Bn) TK) pM1
abbrev pM3:=d aR Fj
abbrev pM4:=a K6 o1
abbrev Gr:=e BD eA
abbrev TL:=a Gr Gr
abbrev pM5:=d pAG (a TL LM)
abbrev yH:=a pM3 pM5
abbrev pM6:=a (a pM3 (a pM4 pM4)) yH
abbrev pM7:=b (c (k (a Rr Rr) (k Gc pMY)) (b (my 5 77 69) (a pM0 pM2))) (c pM6 pM6)
abbrev pM8:=x pM7 pM7
abbrev g1:=d b7 b7
abbrev TM:=n jR g1
abbrev TN:=Z 1 0 0 (U (V hB)) aH
abbrev pM9:=mz 8 8 4
abbrev pNA:=v TM (b (f TN (f Rw bL)) (b pM9 pM9))
abbrev pNB:=d eQ PH
abbrev TO:=r ET ET
abbrev pNC:=a pQ TO
abbrev pND:=d pNC pNC
abbrev Gs:=d (O 3 (d pNA pNA) (d (d (o Pe pNB) pyA) ppZ)) pND
abbrev TP:=F 3 Gs Gs
abbrev pNE:=a TO TO
abbrev pNF:=F 1 (m pNE (D 2 Pa (C 2 vN (g SN SN)))) (c (e (a (f (c jM sT) m8) psL) (d uN uN)) pNE)
abbrev pNG:=B 24 (B 12 (C 6 pMW pMW) (D 6 pM8 pM8)) (A 12 (F 6 TP TP) (F 6 TP (o pNF pNF)))
abbrev pNH:=C 6 S2 S2
abbrev pNI:=d Qh Qh
abbrev TQ:=b (my 9 32 29) (a (b EN (f e5 pKK)) (f pNI pNI))
abbrev TR:=b wJ pJG
abbrev pNJ:=n LS TR
abbrev pNK:=a TR TR
abbrev pNL:=a u7 gI
abbrev pNM:=f g1 g1
abbrev Gt:=e Df pNM
abbrev TS:=e mX (b (c pNL pNL) (a Gt Gt))
abbrev pNN:=F 3 (l TQ (t (b sM sM) (a pNJ pNK))) (f (f (t mX (e pBB (n kZ B9))) TS) (f TS TS))
abbrev pNO:=C 6 pNN pNN
abbrev pNP:=F 24 (C 12 pNH pNH) (C 12 pNO pNO)
abbrev rB:=mz 3 15 2
abbrev Gu:=d rB bP
abbrev yI:=f (E 1 mU wG) u5
abbrev pNQ:=f kC kC
abbrev pNR:=a w0 (a pNQ pNQ)
abbrev TT:=d cZ cZ
abbrev pNS:=c Gu S4
abbrev TU:=a fK a1
abbrev TV:=b (c TU (p eI (b (my 6 7 7) (mz 6 7 6)))) (e c5 (e c5 i3))
abbrev pNT:=m (e (g (d CY Gu) (C 1 (mz 6 16 4) (a yI (f sN sN)))) (b pNR pNR)) (j (b (n cG (e cZ (c TT TT))) pNS) (F 1 TV TV))
abbrev pNU:=o pNT pNT
abbrev pNV:=my 9 12 6
abbrev pNW:=t oK (g (F 1 jO jO) (f A8 a4))
abbrev Gv:=f x9 x9
abbrev pNX:=d Mk Mk
abbrev pNY:=F 3 (d (b (f (o pNV (o pNV (l pR pNW))) Gv) (c pNX pNX)) pND) Gs
abbrev yJ:=b rB rB
abbrev g2:=d rB yJ
abbrev TW:=a g2 pG
abbrev pNZ:=a (e bP g2) sZ
abbrev pN0:=a (f (b mA (b mA mA)) hW) hX
abbrev pN1:=a j0 t2
abbrev TX:=d pN1 aA
abbrev pN2:=my 3 10 1
abbrev pN3:=b pN2 pN2
abbrev TY:=f BR BR
abbrev pN4:=b (f (d TX (d pN3 pN3)) TY) Gv
abbrev pN5:=L 1 pN4 pN4
abbrev pN6:=A 4 (d (d (b pu0 (d TW TW)) (d pNZ pNZ)) (b pN0 pN0)) (j pN5 pN5)
abbrev TZ:=c QC QC
abbrev pN7:=b (my 15 39 35) (a (f TZ (c lY QF)) (b (mz 15 20 15) (my 15 20 20)))
abbrev T0:=d Dn (e b8 Kt)
abbrev pN8:=r T0 T0
abbrev pN9:=a k6 k6
abbrev T1:=b pN9 pN9
abbrev pOA:=a (a pzC (r pN8 pN8)) (d T1 T1)
abbrev pOB:=u (b pN7 pN7) (l pOA pOA)
abbrev pOC:=C 6 pOB pOB
abbrev pOD:=my 5 9 9
abbrev pOE:=mz 5 9 5
abbrev Gw:=b pOE pOD
abbrev yK:=b pOD Gw
abbrev Gx:=b n9 n9
abbrev pOF:=a (d f9 f9) Gx
abbrev Gy:=e (e cV (a Df Df)) (d pOF pOF)
abbrev pOG:=F 1 Gy Gy
abbrev pOH:=F 4 (m (a (f pQ pQ) (p (b (e dS yK) P1) (e Cn D1))) (g Gy Gy)) (z pOG pOG)
abbrev pOI:=C 6 pOH pOH
abbrev T2:=mz 7 19 6
abbrev pOJ:=b T2 pJC
abbrev pOK:=my 5 7 6
abbrev Gz:=d pOK pLD
abbrev T3:=r Gz Gz
abbrev pOL:=my 3 12 8
abbrev pOM:=f Lh c0
abbrev pON:=my 2 6 2
abbrev pOO:=y (d pON pON) a5
abbrev pOP:=d pOO pOO
abbrev pOQ:=c (Z 1 0 0 (U (V hB)) bB) (c pOP pOP)
abbrev pOR:=f f5 k6
abbrev pOS:=f pOR pOR
abbrev T4:=a (a (v (d j9 j9) T0) pnX) T1
abbrev pOT:=c (d (d SA (d RC RC)) T4) (b DY DY)
abbrev T5:=o pOT pOT
abbrev pOU:=u (x (k (d pOJ pOJ) (f (b (l F9 pNB) Gv) (r T3 T3))) (b (a (f (e (x pOL (o pOL eQ)) (b pOM pOM)) (b pOQ pOQ)) (b pOS pOS)) (c T4 T4))) T5
abbrev pOV:=D 6 T5 T5
abbrev pOW:=u (a (b (my 9 31 30) (a (n Qq Qj) pAS)) TQ) (o prI M0)
abbrev pOX:=c gB gB
abbrev yL:=c gB pOX
abbrev pOY:=my 6 16 10
abbrev rC:=mz 6 15 3
abbrev pOZ:=b rC rC
abbrev T6:=a (a Gz Gz) EW
abbrev pO0:=a F3 F3
abbrev pO1:=f (e (w wB (d C6 f1)) (b (my 5 10 9) (p bX Bm))) (b (my 9 10 9) (f dT iR))
abbrev pO2:=e CH hP
abbrev d6:=f cX cX
abbrev GA:=c aW aW
abbrev T7:=e pA iA
abbrev T8:=a poL yB
abbrev pO3:=k (c (d (o (a yL (b pOY pOY)) (k (b rC pOZ) pp6)) T6) (d T6 T6)) (F 1 (C 2 (c pO0 pO0) (F 1 pO1 pO1)) (c (b (a (f pO2 cX) d6) (c (b GA T7) T8)) pBV))
abbrev GB:=c cB jX
abbrev pO4:=a (a GB Bo) pkQ
abbrev pO5:=b pO4 pO4
abbrev pO6:=a DD aK
abbrev T9:=a DA aD
abbrev dF:=a T9 aL
abbrev pO7:=a F4 bU
abbrev GC:=a pO7 hL
abbrev pO8:=T 0 (d tP LB) gT
abbrev Ua:=T 0 p9 p9
abbrev pO9:=a Ua Ua
abbrev Ub:=a (a pO8 pO9) N3
abbrev pPA:=a g2 g2
abbrev pPB:=d pPA pPA
abbrev pPC:=d g2 g2
abbrev pPD:=d pPC pPC
abbrev pPE:=e h4 f4
abbrev pPF:=d bZ bZ
abbrev Uc:=t pO5 (k (d pPB pPB) (k pPD (a (G 3 Fk (Z 21 3 0 (U (V (U pPE))) (V (U Fk)))) (d pPF pPF))))
abbrev pPG:=u (l (x pO5 (d (e (k oI (a pO6 i0)) (d (my 3 63 36) dF)) (e GC Ub))) Uc) (l Uc Uc)
abbrev pPH:=A 195 (A 96 (C 48 pNG pNG) (F 48 pNP pNP)) (A 96 (F 48 (D 27 (A 12 (D 6 pNU pNU) (D 6 pNY pNY)) (D 13 (D 7 pN6 pN6) pq6)) (F 24 (C 12 pOC pOC) (C 12 pOI pOI))) (F 48 (F 24 (C 12 pOU pOU) (D 12 pOV pOV)) (C 24 (B 12 (C 6 pOW pOW) (C 6 pO3 pO3)) (C 12 pPG pPG))))
abbrev pPI:=mz 15 19 15
abbrev Ud:=d h6 iL
abbrev pPJ:=e oF pA0
abbrev GD:=e iL pPJ
abbrev yM:=d iL iL
abbrev i8:=c yM GD
abbrev pPK:=a (b pPI (b pPI (my 15 19 19))) (f (c Ud GD) i8)
abbrev Ue:=c eX eX
abbrev yN:=e oF pPJ
abbrev pPL:=c yM (e iL yN)
abbrev Uf:=f (c yM yM) pPL
abbrev Ug:=mz 8 39 7
abbrev Uh:=b (my 4 9 9) (mz 4 9 4)
abbrev pPM:=j (g Uh vF) (q o9 o9)
abbrev pPN:=l aN pPM
abbrev g3:=a bZ wR
abbrev mG:=a g3 gN
abbrev pPO:=d f0 s3
abbrev pPP:=a lL lL
abbrev pPQ:=b (mz 15 39 14) (c e7 (b (mz 11 39 11) (my 11 39 39)))
abbrev pPR:=j gC lN
abbrev Ui:=d x5 x5
abbrev pPS:=c (c (d pPR x5) Ui) (c Ui Ui)
abbrev pPT:=d DU DV
abbrev Uj:=a eU pPT
abbrev pPU:=a Uj d0
abbrev GF:=a x0 Dt
abbrev Uk:=g n1 GF
abbrev pPV:=a Uk OB
abbrev Ul:=d x5 aB
abbrev pPW:=a pPV Ul
abbrev Um:=q pPW pPW
abbrev pPX:=j (e (E 1 (my 2 77 48) (g Ex C4)) (c pPU pPU)) Um
abbrev pPY:=l pPX pPX
abbrev pPZ:=B 12 (A 6 (k (l pPK (g (q OM OM) (f (c (a pER q9) (c tB tB)) (f Ue Ue)))) (l (a Uf (f i8 i8)) (c (o Ug (l aN pPN)) (c mG (a (a (d oC pPO) (b plN (a Bj Bj))) (a pPP pPP)))))) (u (a pPQ pPQ) (k pPS pPS))) (u pPY pPY)
abbrev Un:=b d8 qJ
abbrev Uo:=b d8 Un
abbrev Up:=a (a (a Uo vC) pKR) vV
abbrev Uq:=my 5 63 51
abbrev pP0:=d h7 Cz
abbrev GG:=e (a d9 pDW) pI
abbrev pP1:=a lD lD
abbrev pP2:=b GG (d pP1 pP1)
abbrev Ur:=a a6 cO
abbrev pP3:=a pP2 (a (b (a poY e1) (d Ur Ur)) (a (b d8 Uo) pDQ))
abbrev pP4:=my 5 15 14
abbrev pP5:=e h6 yM
abbrev pP6:=d (b pP4 (a cW TK)) pP5
abbrev pP7:=f Cl aU
abbrev Us:=a pP7 e1
abbrev pP8:=g pDR Us
abbrev Ut:=a cO cO
abbrev yO:=a Ur Ut
abbrev Uu:=d yO yO
abbrev Uv:=D 6 pP3 (k (k pP6 (b (a (f BJ eM) Mi) Fl)) (b pP8 Uu))
abbrev pP9:=d Gi Gi
abbrev pQA:=e Cw (e Cw pK4)
abbrev pQB:=u (u (d (b pQA pQA) pP3) Uv) (u (e Up pP9) Uv)
abbrev pQC:=C 45 (C 24 pPZ pPZ) (A 24 (F 12 (l (u (d Up (d Uq (b Uq (b Uq (e ppL pP0))))) Uv) (l (e Gi pP9) Gk)) (u pK3 (l Gk Gk))) (F 12 pQB pQB))
abbrev Uw:=c lD GD
abbrev GH:=b pzT PS
abbrev pQD:=c GH GH
abbrev Ux:=f pQD pQD
abbrev Uy:=a dJ dJ
abbrev yP:=b pOE Gw
abbrev Uz:=a yP yP
abbrev rD:=n bG xF
abbrev pQE:=l (a (f Uw i8) Ux) (l (a (e Uy Uz) (b w2 (a rD (b (mz 7 12 7) (my 7 12 12))))) (c (j pB5 (g xA xA)) (c d0 d0)))
abbrev pQF:=o pQE pQE
abbrev pQG:=b m3 m3
abbrev pQH:=b BL pQG
abbrev yQ:=mz 5 5 1
abbrev rE:=b yQ yQ
abbrev UA:=b eE s7
abbrev rF:=b eE UA
abbrev pQI:=a Gj Gj
abbrev rG:=E 1 Kw qL
abbrev pQJ:=d Cc Cc
abbrev pQK:=r pQJ pQJ
abbrev pQL:=mz 3 8 1
abbrev GI:=b pQL pQL
abbrev UB:=d GI GI
abbrev pQM:=Z 12 0 0 (U (V (U lQ))) (V (U lQ))
abbrev GJ:=e fF pQM
abbrev pQN:=r GJ GJ
abbrev pQO:=e (a (r (d rG oY) pQK) (d UB UB)) (a pQN pQN)
abbrev pQP:=j (c (d (e (g q9 (a B0 pQH)) eU) (a (e pOK (Z 20 0 0 (U (V (U rE))) rF)) (d pQI pQI))) po8) (F 1 pQO pQO)
abbrev UC:=d pqK h9
abbrev pQQ:=p UC f9
abbrev UD:=a pQQ eX
abbrev pQR:=a (d lM BB) eX
abbrev pQS:=a n1 eX
abbrev UE:=g pQS pQR
abbrev pQT:=a aB gP
abbrev pQU:=c oA oA
abbrev e8:=Z 12 0 0 (U (V (U fZ))) f6
abbrev GK:=a f6 e8
abbrev GM:=d La La
abbrev pQV:=a (e pQU GK) GM
abbrev GN:=d OI OI
abbrev pQW:=a pQV (d GN GN)
abbrev pQX:=a pQW pQW
abbrev UF:=a TD bR
abbrev pQY:=c vR vR
abbrev yR:=a (a wI iK) (a (a dK d1) iK)
abbrev pQZ:=l (c cN (e yR (d yR yR))) (l (e (my 3 63 24) cN) (c Ob cN))
abbrev pQ0:=a lD (a eH eH)
abbrev UG:=d pQ0 pQ0
abbrev pQ1:=t (b (my 6 63 24) N5) (d (k UG (a (a (f (o vL kX) (r s9 s9)) Tj) Fl)) N5)
abbrev pQ2:=u (o pQZ pQZ) (l pQ1 pQ1)
abbrev pQ3:=F 24 (B 12 (A 6 pQF pQF) (u (k pQP pQP) (l (d (d (g (g UD pQR) UE) (d pQT pQT)) pQX) (d (b (E 2 UF (w UF UF)) (a pQY pQY)) pQX)))) (F 12 pQ2 pQ2)
abbrev yS:=my 2 39 24
abbrev UH:=c aN aN
abbrev pQ4:=c yN yN
abbrev GO:=a n9 n9
abbrev pQ5:=a (a (b gS p7) Gx) (b GO GO)
abbrev pQ6:=a pzH (d o4 l1)
abbrev UI:=my 6 8 2
abbrev UJ:=o UI (o UI Pp)
abbrev pQ7:=a (r UJ p5) gR
abbrev UK:=k Er pQ7
abbrev pQ8:=my 3 39 27
abbrev GP:=mz 3 21 2
abbrev UM:=b GP GP
abbrev i9:=e Lw b7
abbrev GQ:=b fM fM
abbrev pQ9:=b GQ GQ
abbrev pRA:=a tK c8
abbrev UN:=d pRA pRA
abbrev pRB:=b OY UN
abbrev GR:=a (v i9 (r cW pQ9)) pRB
abbrev rH:=d Di cP
abbrev pRC:=f h4 eI
abbrev pRD:=r rH rH
abbrev UO:=n i9 pRD
abbrev rI:=T 0 GK p1
abbrev UP:=e gZ rI
abbrev yT:=a gF gF
abbrev pRE:=a UP (e GA yT)
abbrev yU:=a (n De kG) bF
abbrev UQ:=r bC m0
abbrev rJ:=n k0 UQ
abbrev UR:=g rJ rJ
abbrev pRF:=y Ep xV
abbrev pRG:=b (c (x o3 (j yU (j bF UR))) (d o3 pRF)) (a (c Cs Cs) (f (v bF (e bF gF)) (f GM GM)))
abbrev pRH:=x pRG pRG
abbrev pRI:=F 12 (C 6 (l (b (o (my 15 39 33) (c (t yS pPN) (c UH UH))) (a (f Uw pQ4) (f i8 pQ4))) (c pCT (d pQ5 pQ5))) (l (l (a (d pQ6 (a iP iP)) (b w2 (b w2 (b w2 pAF)))) UK) (c (x (e pQ8 (a (a Bw (n cC s4)) (e NS (d GP UM)))) (k GR (a (G 3 rH (b pRC nP)) UO))) (d pRE pRE)))) (u pRH pRH)
abbrev pRJ:=a pmX a3
abbrev pRK:=c pRJ pRJ
abbrev pRL:=b (my 4 126 115) (a pRK pRK)
abbrev yV:=a tQ tQ
abbrev pRM:=mz 3 34 1
abbrev US:=b pRM pRM
abbrev UT:=c j7 US
abbrev UU:=a CY CK
abbrev pRN:=a (k UU pDM) (b (my 3 63 57) (a pO7 fR))
abbrev pRO:=b dB dB
abbrev pRP:=d UU UU
abbrev pRQ:=mz 6 6 4
abbrev pRR:=d oP oP
abbrev pRS:=r (o pRQ (X 9 0 3 pRQ (V M7))) (d pRR pRR)
abbrev pRT:=b D3 hP
abbrev pRU:=c pRT pRT
abbrev UV:=c CK CK
abbrev pRV:=t (a (a (b rC (b rC yL)) (a pRO pRO)) vV) (k (d pRP pRP) (a (a pRS (b pRU pRU)) (b UV UV)))
abbrev pRW:=a CW CW
abbrev pRX:=j oI DE
abbrev pRY:=my 3 126 11
abbrev pRZ:=c (g pRX Of) (b pRY pRY)
abbrev yW:=a eD eD
abbrev pR0:=b pRZ (d yW yW)
abbrev pR1:=x (b (my 6 126 42) (d pRW pRW)) pR0
abbrev UW:=T 1 kL m5
abbrev UX:=my 4 16 4
abbrev pR2:=my 4 6 1
abbrev pR3:=b pR2 pR2
abbrev pR4:=mz 6 8 1
abbrev pR5:=b pR4 pR4
abbrev pR6:=a (f rG pR3) pR5
abbrev pR7:=f uZ uZ
abbrev rK:=o (mz 6 63 2) (g (C 2 (mz 6 31 2) (e (g UW jW) (a (d vW vW) (b UX UX)))) (C 1 (mz 6 32 2) (a pR6 (a pR7 pR7))))
abbrev pR8:=d eD eD
abbrev pR9:=d pR8 pR8
abbrev pSA:=e rK pR9
abbrev pSB:=a pO6 aD
abbrev UY:=c pSB DF
abbrev pSC:=mz 5 30 1
abbrev UZ:=mz 5 15 1
abbrev yX:=p oR f8
abbrev GS:=my 3 63 55
abbrev U0:=b GS pkZ
abbrev pSD:=b (c (k qF UY) (e (my 2 63 60) (a (b pSC pSC) (a (b UZ UZ) (e Q8 (a yX yX)))))) (c (d U0 U0) (e GS (e GS (d GS U0))))
abbrev pSE:=k pSD pSD
abbrev pSF:=C 6 pSE pSE
abbrev pSG:=A 189 (B 93 pQC pQC) (F 93 (C 48 pQ3 pQ3) (B 45 (A 24 pRI pRI) (B 24 (C 9 (u (D 6 (d pRL pRL) (C 6 (a (a (a Lx yV) UT) (a UT UT)) (x pRN pRN))) (k pRV pRV)) (u pR1 (k pSA pSA))) (D 12 pSF pSF))))
abbrev pSH:=C 375 pSG pSG
lemma rpD:M 1 3 5 0 5 0 0 1 0 0 252:=P rfl
lemma rpE:M 1 3 2 0 2 0 0 1 0 0 257:=P rfl
lemma rpF:M 3 3 1 0 1 0 4 1 0 0 259:=R rfl
lemma rpG:M 3 3 1 0 1 0 4 1 0 0 260:=R rfl
lemma rpH:M 3 3 1 0 1 0 4 1 0 0 261:=R rfl
lemma rpI:M 3 3 1 0 1 0 4 1 0 0 262:=R rfl
lemma rpJ:M 3 3 1 0 1 0 4 1 0 0 263:=R rfl
lemma rpK:M 3 3 1 0 1 0 4 1 0 0 264:=R rfl
lemma rpL:M 3 3 1 0 0 1 4 1 0 0 265:=R rfl
lemma rpM:M 1 3 6 0 6 0 0 1 0 0 266:=P rfl
lemma rpN:M 1 3 3 0 3 0 0 1 0 0 272:=P rfl
lemma rpO:M 3 3 1 0 1 0 4 1 0 0 275:=R rfl
lemma rpP:M 3 3 1 0 1 0 4 1 0 0 276:=R rfl
lemma rpQ:M 3 3 1 0 1 0 4 1 0 0 277:=R rfl
lemma rpR:M 3 3 1 0 1 0 4 1 0 0 278:=R rfl
lemma rpS:M 3 3 1 0 1 0 4 1 0 0 279:=R rfl
lemma rpT:M 3 3 1 0 1 0 4 1 0 0 280:=R rfl
lemma rpU:M 3 3 1 0 0 1 4 1 0 0 281:=R rfl
lemma rpV:M 1 3 5 0 5 0 0 1 0 0 282:=P rfl
lemma rpW:M 1 3 3 0 3 0 0 1 0 0 287:=P rfl
lemma rpX:M 3 3 1 0 1 0 4 1 0 0 290:=R rfl
lemma rpY:M 3 3 1 0 1 0 4 1 0 0 291:=R rfl
lemma rpZ:M 3 3 1 0 1 0 4 1 0 0 292:=R rfl
lemma rp0:M 3 3 1 0 1 0 4 1 0 0 293:=R rfl
lemma rp1:M 3 3 1 0 1 0 4 1 0 0 294:=R rfl
lemma rp2:M 3 3 1 0 1 0 4 1 0 0 295:=R rfl
lemma rp3:M 3 3 1 0 0 1 4 1 0 0 296:=R rfl
lemma rp4:M 1 3 2 0 2 0 0 1 0 0 297:=P rfl
lemma rp5:M 3 3 1 0 1 0 4 1 0 0 299:=R rfl
lemma rp6:M 3 3 1 0 1 0 4 1 0 0 300:=R rfl
lemma rp7:M 3 3 1 0 1 0 4 1 0 0 301:=R rfl
lemma rp8:M 3 3 1 0 1 0 4 1 0 0 302:=R rfl
lemma rp9:M 3 3 1 0 1 0 4 1 0 0 303:=R rfl
lemma rqA:M 3 3 1 0 0 1 4 1 0 0 304:=R rfl
lemma rqB:M 1 3 3 0 3 0 0 1 0 0 305:=P rfl
lemma rqC:M 3 3 1 0 1 0 4 1 0 0 308:=R rfl
lemma rqD:M 3 3 1 0 1 0 4 1 0 0 309:=R rfl
lemma rqE:M 3 3 1 0 1 0 4 1 0 0 310:=R rfl
lemma rqF:M 3 3 1 0 1 0 4 1 0 0 311:=R rfl
lemma rqG:M 3 3 1 0 1 0 4 1 0 0 312:=R rfl
lemma rqH:M 3 3 1 0 1 0 4 1 0 0 313:=R rfl
lemma rqI:M 3 3 1 0 0 1 4 1 0 0 314:=R rfl
lemma rqJ:M 1 3 5 0 5 0 0 1 0 0 315:=P rfl
lemma rqK:M 1 3 2 0 2 0 0 1 0 0 320:=P rfl
lemma rqL:M 3 3 1 0 1 0 4 1 0 0 322:=R rfl
lemma rqM:M 3 3 1 0 1 0 4 1 0 0 323:=R rfl
lemma rqN:M 3 3 1 0 1 0 4 1 0 0 324:=R rfl
lemma rqO:M 3 3 1 0 1 0 4 1 0 0 325:=R rfl
lemma rqP:M 3 3 1 0 1 0 4 1 0 0 326:=R rfl
lemma rqQ:M 3 3 1 0 1 0 4 1 0 0 327:=R rfl
lemma rqR:M 3 3 1 0 0 1 4 1 0 0 328:=R rfl
lemma rqS:M 1 3 6 0 6 0 0 1 0 0 329:=P rfl
lemma rqT:M 1 3 3 0 3 0 0 1 0 0 335:=P rfl
lemma rqU:M 3 3 1 0 1 0 4 1 0 0 338:=R rfl
lemma rqV:M 3 3 1 0 1 0 4 1 0 0 339:=R rfl
lemma rqW:M 3 3 1 0 1 0 4 1 0 0 340:=R rfl
lemma rqX:M 3 3 1 0 1 0 4 1 0 0 341:=R rfl
lemma rqY:M 3 3 1 0 1 0 4 1 0 0 342:=R rfl
lemma rqZ:M 3 3 1 0 1 0 4 1 0 0 343:=R rfl
lemma rq0:M 3 3 1 0 0 1 4 1 0 0 344:=R rfl
lemma rq1:M 1 3 5 0 5 0 0 1 0 0 345:=P rfl
lemma rq2:M 1 3 3 0 3 0 0 1 0 0 350:=P rfl
lemma rq3:M 3 3 1 0 1 0 4 1 0 0 353:=R rfl
lemma rq4:M 3 3 1 0 1 0 4 1 0 0 354:=R rfl
lemma rq5:M 3 3 1 0 1 0 4 1 0 0 355:=R rfl
lemma rq6:M 3 3 1 0 1 0 4 1 0 0 356:=R rfl
lemma rq7:M 3 3 1 0 1 0 4 1 0 0 357:=R rfl
lemma rq8:M 3 3 1 0 1 0 4 1 0 0 358:=R rfl
lemma rq9:M 3 3 1 0 0 1 4 1 0 0 359:=R rfl
lemma rrA:M 1 3 2 0 2 0 0 1 0 0 360:=P rfl
lemma rrB:M 3 3 1 0 1 0 4 1 0 0 362:=R rfl
lemma rrC:M 3 3 1 0 1 0 4 1 0 0 363:=R rfl
lemma rrD:M 3 3 1 0 1 0 4 1 0 0 364:=R rfl
lemma rrE:M 3 3 1 0 1 0 4 1 0 0 365:=R rfl
lemma rrF:M 3 3 1 0 1 0 4 1 0 0 366:=R rfl
lemma rrG:M 3 3 1 0 0 1 4 1 0 0 367:=R rfl
lemma rrH:M 1 3 3 0 3 0 0 1 0 0 368:=P rfl
lemma rrI:M 3 3 1 0 1 0 4 1 0 0 371:=R rfl
lemma rrJ:M 3 3 1 0 1 0 4 1 0 0 372:=R rfl
lemma rrK:M 3 3 1 0 1 0 4 1 0 0 373:=R rfl
lemma rrL:M 3 3 1 0 1 0 4 1 0 0 374:=R rfl
lemma rrM:M 3 3 1 0 1 0 4 1 0 0 375:=R rfl
lemma rrN:M 3 3 1 0 1 0 4 1 0 0 376:=R rfl
lemma rrO:M 3 3 1 0 0 1 4 1 0 0 377:=R rfl
lemma rrP:M 1 3 5 0 5 0 0 1 0 0 378:=P rfl
lemma rrQ:M 1 3 2 0 2 0 0 1 0 0 383:=P rfl
lemma rrR:M 3 3 1 0 1 0 4 1 0 0 385:=R rfl
lemma rrS:M 3 3 1 0 1 0 4 1 0 0 386:=R rfl
lemma rrT:M 3 3 1 0 1 0 4 1 0 0 387:=R rfl
lemma rrU:M 3 3 1 0 1 0 4 1 0 0 388:=R rfl
lemma rrV:M 3 3 1 0 1 0 4 1 0 0 389:=R rfl
lemma rrW:M 3 3 1 0 1 0 4 1 0 0 390:=R rfl
lemma rrX:M 3 3 1 0 0 1 4 1 0 0 391:=R rfl
lemma rrY:M 1 3 6 0 6 0 0 1 0 0 392:=P rfl
lemma rrZ:M 1 3 3 0 3 0 0 1 0 0 398:=P rfl
lemma rr0:M 3 3 1 0 1 0 4 1 0 0 401:=R rfl
lemma rr1:M 3 3 1 0 1 0 4 1 0 0 402:=R rfl
lemma rr2:M 3 3 1 0 1 0 4 1 0 0 403:=R rfl
lemma rr3:M 3 3 1 0 1 0 4 1 0 0 404:=R rfl
lemma rr4:M 3 3 1 0 1 0 4 1 0 0 405:=R rfl
lemma rr5:M 3 3 1 0 1 0 4 1 0 0 406:=R rfl
lemma rr6:M 3 3 1 0 0 1 4 1 0 0 407:=R rfl
lemma rr7:M 1 3 5 0 5 0 0 1 0 0 408:=P rfl
lemma rr8:M 1 3 3 0 3 0 0 1 0 0 413:=P rfl
lemma rr9:M 3 3 1 0 1 0 4 1 0 0 416:=R rfl
lemma rsA:M 3 3 1 0 1 0 4 1 0 0 417:=R rfl
lemma rsB:M 3 3 1 0 1 0 4 1 0 0 418:=R rfl
lemma rsC:M 3 3 1 0 1 0 4 1 0 0 419:=R rfl
lemma rsD:M 3 3 1 0 1 0 4 1 0 0 420:=R rfl
lemma rsE:M 3 3 1 0 1 0 4 1 0 0 421:=R rfl
lemma rsF:M 3 3 1 0 0 1 4 1 0 0 422:=R rfl
lemma rsG:M 1 3 2 0 2 0 0 1 0 0 423:=P rfl
lemma rsH:M 3 3 1 0 1 0 4 1 0 0 425:=R rfl
lemma rsI:M 3 3 1 0 1 0 4 1 0 0 426:=R rfl
lemma rsJ:M 3 3 1 0 1 0 4 1 0 0 427:=R rfl
lemma rsK:M 3 3 1 0 1 0 4 1 0 0 428:=R rfl
lemma rsL:M 3 3 1 0 1 0 4 1 0 0 429:=R rfl
lemma rsM:M 3 3 1 0 0 1 4 1 0 0 430:=R rfl
lemma rsN:M 1 3 3 0 3 0 0 1 0 0 431:=P rfl
lemma rsO:M 3 3 1 0 1 0 4 1 0 0 434:=R rfl
lemma rsP:M 3 3 1 0 1 0 4 1 0 0 435:=R rfl
lemma rsQ:M 3 3 1 0 1 0 4 1 0 0 436:=R rfl
lemma rsR:M 3 3 1 0 1 0 4 1 0 0 437:=R rfl
lemma rsS:M 3 3 1 0 1 0 4 1 0 0 438:=R rfl
lemma rsT:M 3 3 1 0 1 0 4 1 0 0 439:=R rfl
lemma rsU:M 3 3 1 0 0 1 4 1 0 0 440:=R rfl
lemma rsV:M 1 3 5 0 5 0 0 1 0 0 441:=P rfl
lemma rsW:M 1 3 3 0 3 0 0 1 0 0 446:=P rfl
lemma rsX:M 3 3 1 0 1 0 4 1 0 0 449:=R rfl
lemma rsY:M 3 3 1 0 1 0 4 1 0 0 450:=R rfl
lemma rsZ:M 3 3 1 0 1 0 4 1 0 0 451:=R rfl
lemma rs0:M 3 3 1 0 1 0 4 1 0 0 452:=R rfl
lemma rs1:M 3 3 1 0 1 0 4 1 0 0 453:=R rfl
lemma rs2:M 3 3 1 0 1 0 4 1 0 0 454:=R rfl
lemma rs3:M 3 3 1 0 0 1 4 1 0 0 455:=R rfl
lemma rs4:M 3 3 1 0 1 0 4 1 0 0 456:=R rfl
lemma rs5:M 3 3 1 0 1 0 4 1 0 0 457:=R rfl
lemma rs6:M 3 3 1 0 1 0 4 1 0 0 458:=R rfl
lemma rs7:M 3 3 1 0 1 0 4 1 0 0 459:=R rfl
lemma rs8:M 3 3 1 0 1 0 4 1 0 0 460:=R rfl
lemma rs9:M 3 3 1 0 1 0 4 1 0 0 461:=R rfl
lemma rtA:M 3 3 1 0 0 1 4 1 0 0 462:=R rfl
lemma rtB:M 1 3 3 0 3 0 0 1 0 0 463:=P rfl
lemma rtC:M 3 3 1 0 1 0 4 1 0 0 466:=R rfl
lemma rtD:M 3 3 1 0 1 0 4 1 0 0 467:=R rfl
lemma rtE:M 3 3 1 0 1 0 4 1 0 0 468:=R rfl
lemma rtF:M 3 3 1 0 1 0 4 1 0 0 469:=R rfl
lemma rtG:M 3 3 1 0 1 0 4 1 0 0 470:=R rfl
lemma rtH:M 3 3 1 0 1 0 4 1 0 0 471:=R rfl
lemma rtI:M 3 3 1 0 0 1 4 1 0 0 472:=R rfl
lemma rtJ:M 1 3 5 0 5 0 0 1 0 0 473:=P rfl
lemma rtK:M 1 3 3 0 3 0 0 1 0 0 478:=P rfl
lemma rtL:M 3 3 1 0 1 0 4 1 0 0 481:=R rfl
lemma rtM:M 3 3 1 0 1 0 4 1 0 0 482:=R rfl
lemma rtN:M 3 3 1 0 1 0 4 1 0 0 483:=R rfl
lemma rtO:M 3 3 1 0 1 0 4 1 0 0 484:=R rfl
lemma rtP:M 3 3 1 0 1 0 4 1 0 0 485:=R rfl
lemma rtQ:M 3 3 1 0 1 0 4 1 0 0 486:=R rfl
lemma rtR:M 3 3 1 0 0 1 4 1 0 0 487:=R rfl
lemma rtS:M 3 3 1 0 1 0 4 1 0 0 488:=R rfl
lemma rtT:M 3 3 1 0 1 0 4 1 0 0 489:=R rfl
lemma rtU:M 3 3 1 0 1 0 4 1 0 0 490:=R rfl
lemma rtV:M 3 3 1 0 1 0 4 1 0 0 491:=R rfl
lemma rtW:M 3 3 1 0 1 0 4 1 0 0 492:=R rfl
lemma rtX:M 3 3 1 0 1 0 4 1 0 0 493:=R rfl
lemma rtY:M 3 3 1 0 0 1 4 1 0 0 494:=R rfl
lemma rtZ:M 1 3 3 0 3 0 0 1 0 0 495:=P rfl
lemma rt0:M 3 3 1 0 1 0 4 1 0 0 498:=R rfl
lemma rt1:M 3 3 1 0 1 0 4 1 0 0 499:=R rfl
lemma rt2:M 3 3 1 0 1 0 4 1 0 0 500:=R rfl
lemma rt3:M 3 3 1 0 1 0 4 1 0 0 501:=R rfl
lemma rt4:M 3 3 1 0 1 0 4 1 0 0 502:=R rfl
lemma rt5:M 3 3 1 0 1 0 4 1 0 0 503:=R rfl
lemma rt6:M 3 3 1 0 0 1 4 1 0 0 504:=R rfl
abbrev pSI:=a pO9 PZ
abbrev pSJ:=my 3 7 3
abbrev pSK:=b pSJ pSJ
abbrev pSL:=d pSK pSK
abbrev pSM:=f pSL pSL
abbrev pSN:=a pSM pSM
abbrev ruA:=s (s (h (h (h (h (h (i rpD (N cY)) (h (i rpE (N (V dL))) (h rpF (h rpG (h rpH (h rpI (h rpJ (h rpK rpL)))))))) (h (i rpM (N oP)) (h (i rpN (N aO)) (h rpO (h rpP (h rpQ (h rpR (h rpS (h rpT rpU))))))))) (h (h (i rpV (N cY)) (h (i rpW (N aO)) (h rpX (h rpY (h rpZ (h rp0 (h rp1 (h rp2 rp3)))))))) (h (h (i rp4 (N (V dL))) (h rp5 (h rp6 (h rp7 (h rp8 (h rp9 rqA)))))) (h (i rqB (N aO)) (h rqC (h rqD (h rqE (h rqF (h rqG (h rqH rqI)))))))))) (h (h (h (i rqJ (N cY)) (h (i rqK (N (V dL))) (h rqL (h rqM (h rqN (h rqO (h rqP (h rqQ rqR)))))))) (h (i rqS (N oP)) (h (i rqT (N aO)) (h rqU (h rqV (h rqW (h rqX (h rqY (h rqZ rq0))))))))) (h (h (i rq1 (N cY)) (h (i rq2 (N aO)) (h rq3 (h rq4 (h rq5 (h rq6 (h rq7 (h rq8 rq9)))))))) (h (h (i rrA (N (V dL))) (h rrB (h rrC (h rrD (h rrE (h rrF rrG)))))) (h (i rrH (N aO)) (h rrI (h rrJ (h rrK (h rrL (h rrM (h rrN rrO))))))))))) (h (h (h (h (i rrP (N cY)) (h (i rrQ (N (V dL))) (h rrR (h rrS (h rrT (h rrU (h rrV (h rrW rrX)))))))) (h (i rrY (N oP)) (h (i rrZ (N aO)) (h rr0 (h rr1 (h rr2 (h rr3 (h rr4 (h rr5 rr6))))))))) (h (h (i rr7 (N cY)) (h (i rr8 (N aO)) (h rr9 (h rsA (h rsB (h rsC (h rsD (h rsE rsF)))))))) (h (h (i rsG (N (V dL))) (h rsH (h rsI (h rsJ (h rsK (h rsL rsM)))))) (h (i rsN (N aO)) (h rsO (h rsP (h rsQ (h rsR (h rsS (h rsT rsU)))))))))) (h (h (h (i rsV (N cY)) (h (i rsW (N aO)) (h rsX (h rsY (h rsZ (h rs0 (h rs1 (h rs2 rs3)))))))) (h (h rs4 (h rs5 (h rs6 (h rs7 (h rs8 (h rs9 rtA)))))) (h (i rtB (N aO)) (h rtC (h rtD (h rtE (h rtF (h rtG (h rtH rtI))))))))) (h (h (i rtJ (N cY)) (h (i rtK (N aO)) (h rtL (h rtM (h rtN (h rtO (h rtP (h rtQ rtR)))))))) (h (h rtS (h rtT (h rtU (h rtV (h rtW (h rtX rtY)))))) (h (i rtZ (N aO)) (h rt0 (h rt1 (h rt2 (h rt3 (h rt4 (h rt5 rt6)))))))))))) (N (U (a (b (mz 3 126 3) (my 3 126 126)) (a Rb (a pDN fR)))))) (N (a (a Gm Gm) (a Gm (a (e (my 3 32 25) (c pSI pSI)) (a pSN pSN)))))
abbrev U1:=mz 12 31 7
abbrev U2:=b U1 (b U1 U1)
abbrev pSO:=t Bs pvD
abbrev U3:=f aY aY
abbrev pSP:=d Tn Tn
abbrev yY:=c pSP pSP
abbrev rL:=f yY yY
abbrev pSQ:=a (f (f pSO (f U3 U3)) yY) rL
abbrev U4:=k U2 pSQ
abbrev yZ:=my 6 12 5
abbrev pSR:=b uD uD
abbrev pSS:=b yY yY
abbrev pST:=b rL rL
abbrev mH:=a d2 d2
abbrev GU:=a (a (y cE p9) d2) mH
abbrev pSU:=c GU GU
abbrev pSV:=b pSU pSU
abbrev pSW:=d d2 d2
abbrev pSX:=a (Z 21 3 0 (U (V (U (o p0 pPE)))) (V (U (d Rx Rx)))) (d pSW pSW)
abbrev U5:=d mH mH
abbrev pSY:=d U5 U5
abbrev pSZ:=a s2 fO
abbrev pS0:=b yZ yZ
abbrev pS1:=a (f (d (o yZ (a BK Fk)) (b pS0 pS0)) pSS) pST
abbrev U6:=mz 12 31 5
abbrev pS2:=b U6 U6
abbrev pS3:=b pS2 pS2
abbrev U7:=my 5 12 5
abbrev pS4:=b U7 (b U7 U7)
abbrev pS5:=a (d KL oL) uE
abbrev pS6:=b (f (t jI (t jI (t jI (x jI (a tN b9))))) (c pS4 pS4)) (d pS5 pS5)
abbrev pS7:=k puV (k puT (f (f pK6 pKC) Dz))
abbrev rM:=a iW iW
abbrev pS8:=a (a Bx iW) rM
abbrev U8:=a rM rM
abbrev jA:=a pS8 U8
abbrev pS9:=a (e nU oH) GI
abbrev pTA:=mz 3 32 1
abbrev pTB:=b pTA pTA
abbrev pTC:=g nE (a (a pS9 qK) pTB)
abbrev U9:=m (a (c b6 b6) (a (c lA lA) pBH)) (q pTC pTC)
abbrev pTD:=c (d jI v1) AZ
abbrev GV:=c AZ AZ
abbrev GW:=f GV GV
abbrev pTE:=a GW GW
abbrev pTF:=d (my 3 8 5) dI
abbrev pTG:=a FC DF
abbrev pTH:=my 3 126 13
abbrev pTI:=d v0 v0
abbrev pTJ:=a dB qV
abbrev pTK:=a (a pP7 fI) xQ
abbrev pTL:=k (b (c (g pvJ pTG) (b pTH pTH)) (a pTI pTI)) (k (a pP2 (a pP6 (b pTJ (d Ut Ut)))) (b (g (g Us Us) pTK) (a Uu Uu)))
abbrev pTM:=mz 2 17 1
abbrev pTN:=d pTM pTM
abbrev pTO:=j (a (a nH nH) pTN) (j eB (g Dv Dv))
abbrev Va:=Z 12 0 0 (U (V (U bM))) e8
abbrev pTP:=mz 4 8 3
abbrev pTQ:=b pTP pTP
abbrev y0:=d pTQ pTQ
abbrev pTR:=y Va y0
abbrev pTS:=mz 4 16 3
abbrev pTT:=b pTS pTS
abbrev GX:=d pTT pTT
abbrev pTU:=Z 12 0 0 (U (V (U fZ))) (V (U lQ))
abbrev pTV:=a pTU pTU
abbrev Vb:=a pTV pTV
abbrev Vc:=a Vb Vb
abbrev pTW:=a Dv cA
abbrev GY:=mz 4 18 3
abbrev pTX:=b GY GY
abbrev pTY:=a Va y0
abbrev pTZ:=mz 3 16 2
abbrev Vd:=b pTZ pTZ
abbrev pT0:=d Vd Vd
abbrev pT1:=f (d oD uK) pQK
abbrev pT2:=j (d pT0 pT0) (g pT1 pT1)
abbrev Ve:=d (m kA (q kA kA)) pzJ
abbrev pT3:=k pPD Ve
abbrev pT4:=a Ve pSY
abbrev y1:=a uF bZ
abbrev pT5:=d y1 y1
abbrev pT6:=d pT5 pT5
abbrev pT7:=a Ve pT6
abbrev pT8:=D 35 (D 6 pTL pTL) (E 21 (A 7 (k (d (m pTO pTO) (a (a pTR GX) Vc)) (d (k (b (my 4 31 31) (mz 4 31 4)) (g (q pTW pTW) LH)) (a (a (a e8 y0) (d pTX pTX)) Vc))) (A 4 (d pD5 (a (a pTY Vb) Vc)) (j pT2 pT2))) (A 12 (k (k pT3 pT4) (k pSV pT4)) (A 6 (k pT3 (a pSX pT6)) (k pT7 pT7))))
abbrev jB:=a lF hL
abbrev pT9:=a gO aD
abbrev pUA:=d (j (a Rf jB) (g (g T9 xJ) (a pT9 hL))) (a (a jB jB) (a jB (a aL pu3)))
abbrev pUB:=my 3 253 235
abbrev pUC:=e nU cA
abbrev GZ:=a pUC aK
abbrev pUD:=a GZ bU
abbrev pUE:=g u1 pUD
abbrev Vf:=a gO bU
abbrev pUF:=a Vf fR
abbrev pUG:=g pUE pUF
abbrev pUH:=a (a DG DG) (b (mz 3 33 3) (my 3 33 33))
abbrev pUI:=a xI pUH
abbrev pUJ:=a aQ b3
abbrev Vg:=a Bz Bz
abbrev pUK:=a pSB aL
abbrev pUL:=k h7 pUK
abbrev y2:=a aL aL
abbrev pUM:=a nJ y2
abbrev Vh:=a i0 i0
abbrev pUN:=c (k (a h7 h7) pUL) (a pUM (a b6 (a Vh Vh)))
abbrev rN:=t aG pBR
abbrev pUO:=a d2 N2
abbrev pUP:=a PQ MP
abbrev pUQ:=k (a (k (b lX qF) (a (a (F 3 oM rN) dQ) hM)) pzY) (k (d (a GU (a pUO pUO)) pUP) (a (a (a pSO dQ) hM) fO))
abbrev Vi:=C 6 pUN pUQ
abbrev Vj:=B 9 Vi Vi
abbrev pUR:=c (a ppO h7) (a Le b6)
abbrev pUS:=d (mz 2 62 1) (my 2 62 31)
abbrev Vk:=a v9 Eb
abbrev Vl:=d KQ hG
abbrev Vm:=mz 2 32 1
abbrev pUT:=d Vm sX
abbrev pUU:=a pUS (a (y Vk Vl) pUT)
abbrev pUV:=my 2 16 5
abbrev pUW:=d pUV pUV
abbrev pUX:=a Su pUW
abbrev pUY:=a pUX puR
abbrev pUZ:=e pUY Fp
abbrev Vn:=c (a b1 M2) pUU
abbrev pU0:=a b6 y2
abbrev pU1:=o (my 6 127 67) (b (k QA (c pUK (a aL DF))) (c pU0 pU0))
abbrev pU2:=A 6 (t (b pUR (e pUU (a pUZ pUZ))) (d pUR (d Vn (b Vn Vn)))) (x pU1 pU1)
abbrev pU3:=D 24 (C 18 (l (x pUA pUA) (o (my 6 253 102) (t pUB (t pUB (d (j (a (a (a (a pvK b3) bU) fR) xI) pUG) (a pUI (a (a (a pUJ pkS) (b (mz 3 34 3) (my 3 34 34))) Vg))))))) Vj) (D 12 pU2 pU2)
abbrev pU4:=my 2 63 30
abbrev pU5:=my 2 32 13
abbrev Vo:=a (d pU4 pU4) (a oV (d pU5 pU5))
abbrev pU6:=my 6 127 66
abbrev pU7:=a (c Vo (c Vo Vo)) (b pU6 pU6)
abbrev pU8:=b pUN pU7
abbrev pU9:=l pU8 pU8
abbrev pVA:=a m6 a2
abbrev Vp:=g (a cR cR) (g sQ (a pVA a3))
abbrev G0:=a jW fG
abbrev pVB:=g (d (my 2 126 105) (a sQ sQ)) (g (d Tt cR) (w (my 2 64 55) (a G0 a3)))
abbrev Vq:=q pVB pVB
abbrev G1:=a mH mH
abbrev Vr:=a y1 y1
abbrev pVC:=d (k (b (my 3 126 123) (a puX Rb)) (k pUP (a pvH pvM))) (a (a (a (a (y uF d2) mH) G1) (a GU G1)) (a vY (a Vr Vr)))
abbrev pVD:=l pVC pVC
abbrev pVE:=B 18 Vj Vj
abbrev pVF:=a (a (a (n c3 DO) j3) tF) BI
abbrev Vs:=a (a pp5 iW) rM
abbrev pVG:=a (k (a (p p6 iW) pJ8) Vs) jA
abbrev pVH:=a FC aL
abbrev pVI:=a pVH y2
abbrev pVJ:=g pUM (g dF (a pT9 aL))
abbrev pVK:=k jA (a Vs (a rM (a iW (e dI (d dI dI)))))
abbrev pVL:=B 15 (D 6 Vi (C 6 pU7 pUQ)) (C 5 (A 5 (l (g pVF pVF) pVG) (l (w pVI pVI) (k jA (a Vs U8)))) (l (w pVJ pVJ) (k (a jA jA) pVK)))
abbrev pVM:=C 30 pVL pVL
abbrev ruP:=I 225 (I 102 (I 94 (J 18 (I 18 ruA (N (A 9 (k (o U4 U4) (k (b U2 U2) (a (f (d (o yZ (o yZ (p Lg kI))) (a pSR pSR)) pSS) pST))) (A 6 (d (k pSV (a pSX pSY)) (d pSZ pSZ)) (k pS1 pS1))))) (N (A 9 (k (A 6 (b U6 (b pS3 pS3)) (k pS6 pS6)) (b pS7 (d pK2 (b jA jA)))) (C 5 (C 2 U9 U9) (o U9 (k (a (a (f pTD GV) GW) pTE) (a (a (f (f pz2 (c pTF pTF)) GV) GW) pTE))))))) (N (B 47 pT8 pT8))) (N (D 51 pU3 pU3))) (N (U (D 120 (C 72 (C 21 (u pU9 pU9) (C 12 (B 4 (m (E 2 Vp (w Vp Vp)) Vq) (m Vq Vq)) (u pVD pVD))) (C 36 pVE pVE)) (D 60 pVM pVM))))
abbrev pVN:=f oQ oQ
abbrev pVO:=a pVN pVN
abbrev Vt:=a TI pVO
abbrev pVP:=d eK eK
abbrev Vu:=c pVP pVP
abbrev Vv:=c Vu Vu
abbrev pVQ:=a P9 xH
abbrev G2:=l (c (b (my 7 39 30) Vt) Tb) (k Vv (f (c (t aD pVQ) kO) hX))
abbrev pVR:=d Qa Qa
abbrev pVS:=f pVR pVR
abbrev Vw:=a qG qG
abbrev pVT:=g yI yI
abbrev pVU:=d Fg Fg
abbrev Vx:=d (mr 2 32) sX
abbrev pVV:=E 2 Vx (w Vx Vx)
abbrev pVW:=a Rd Rd
abbrev Vy:=n fP cD
abbrev pVX:=f uW Vy
abbrev pVY:=a pVX tQ
abbrev G3:=p gU (f pQH gU)
abbrev pVZ:=c Q7 Q7
abbrev pV0:=g f2 (e C6 bB)
abbrev Vz:=f BV BV
abbrev pV1:=a b2 Vz
abbrev VA:=e Ec pV1
abbrev pV2:=a (e pV0 wQ) VA
abbrev pV3:=mz 5 19 4
abbrev pV4:=b pV3 lJ
abbrev pV5:=a (c (w DU gC) pV4) w1
abbrev VB:=q pV5 pV5
abbrev pV6:=F 4 (m (a P2 (f (c P0 G3) pVZ)) (q pV2 pV2)) (m VB VB)
abbrev y3:=b c7 c7
abbrev G4:=d y3 y3
abbrev y4:=e hY (e hY (e hY oV))
abbrev pV7:=b (mz 5 31 4) y4
abbrev VC:=w x6 CH
abbrev pV8:=d Gr Gr
abbrev pV9:=g pP5 (a (e VC xH) (f pV8 pV8))
abbrev pWA:=C 2 (c pV7 pV7) (q pV9 pV9)
abbrev pWB:=a (f (v pC CS) (b fJ fJ)) uT
abbrev pWC:=g y3 pWB
abbrev pWD:=w pWC pWC
abbrev pWE:=m pWD pWD
abbrev pWF:=b gW gW
abbrev pWG:=a pWF pWF
abbrev y5:=my 6 8 6
abbrev pWH:=a (a (o y5 (o PO (f kX dA))) oL) qG
abbrev pWI:=g (p j2 FY) pQQ
abbrev VD:=f (e bT bI) a4
abbrev pWJ:=b A0 A0
abbrev pWK:=v (f VD u5) (d pWJ pWJ)
abbrev pWL:=e (my 3 16 9) (d i0 i0)
abbrev VE:=e Mz (c MA MA)
abbrev VF:=e pM PX
abbrev pWM:=f (e dR VF) EM
abbrev pWN:=g CB (a (a pHA uP) kO)
abbrev VG:=n fQ o1
abbrev pWO:=a VG VG
abbrev pWP:=a (d pS9 i0) pWO
abbrev VH:=a G3 G3
abbrev pWQ:=c (g (d pC7 lA) pWP) (a VH pDA)
abbrev pWR:=B 4 (m (a VE (a pWM pWM)) (q pWN pWN)) (m pWQ pWQ)
abbrev pWS:=a qL aK
abbrev VI:=a iZ TH
abbrev pWT:=b (my 7 16 13) VI
abbrev pWU:=my 5 16 13
abbrev pWV:=b pWU (a nS Gw)
abbrev VJ:=c pWV pWV
abbrev pWW:=c (e (a pWS aR) (a pWT pWT)) (a VJ VJ)
abbrev VK:=my 3 20 10
abbrev pWX:=c w1 w1
abbrev pWY:=g j0 j0
abbrev VL:=e aA hW
abbrev VM:=e aR (c w8 w8)
abbrev pWZ:=B 5 (g pWW pWW) (j (f (c (c (t VK (o pFA pFB)) lU) w1) pWX) (f (c (D 2 aS (j fE pWY)) (a VL VL)) (f VM VM)))
abbrev pW0:=F 14 (F 6 pWR pWR) (F 7 pWZ pWZ)
abbrev pW1:=A 52 (F 27 (F 12 (F 9 (o G2 G2) (F 5 (B 4 (a pVS pVS) (D 4 Vw (b (j pVT pVT) pVU))) (m (d (b pVV fO) Vw) (D 2 (a pVW pVW) (b (g pVY pVY) fO))))) (C 6 pV6 pV6)) (F 12 (F 8 (F 4 (F 3 (b (mz 15 19 14) (e (b qR qR) (e qR (e gX SU)))) (c (d (o B7 (k Ga (o DB pBJ))) y3) G4)) (m pWA pWA)) (B 4 pWE pWE)) (u (l (k pA1 (x (a pWG pWG) pWH)) (b (c (j (g (d bP yJ) Si) (g pWI pWI)) (c (a TW N3) (a (T 0 Gu (y plH l1)) (a Gu (T 0 l1 l1))))) (c jZ jZ))) (k (F 3 pBQ (F 1 (F 1 pWK pWK) (d (b (a (p (Z 0 0 1 (V hB) (U hT)) c0) (f Vy Vy)) (a pw4 dQ)) (d pWL pWL)))) pAZ)))) (C 26 pW0 pW0)
abbrev pW2:=C 106 pW1 pW1
abbrev pW3:=my 6 15 5
abbrev pW4:=d Ty yF
abbrev pW5:=d pW4 pW4
abbrev y6:=mr 6 8
abbrev pW6:=b y6 e1
abbrev pW7:=my 6 7 5
abbrev pW8:=p (e L0 kF) (b pW7 pW7)
abbrev pW9:=d (f pW6 gG) (d (n (Z 12 0 0 (U (V (U fZ))) C8) (r kT kT)) (b pW8 pW8))
abbrev VN:=L 1 pW9 pW9
abbrev pXA:=a m9 cA
abbrev pXB:=a pXA a2
abbrev G5:=g pzV pXB
abbrev pXC:=q G5 G5
abbrev pXD:=my 10 63 53
abbrev pXE:=b pXD pXD
abbrev G6:=my 5 63 53
abbrev pXF:=a KV KV
abbrev pXG:=d G6 (b G6 (b G6 (b G6 (a (a pXF pk7) Q5))))
abbrev pXH:=my 4 10 2
abbrev pXI:=g Lm (e c9 (b pXH pXH))
abbrev pXJ:=k (z (b (mz 15 19 13) (c pJB (e qR SU))) (m G4 (D 2 y3 (C 1 pXI pXI)))) (l TQ (d (d (e pu2 Vr) uQ) (a (d pWU (y pLF Qo)) qG)))
abbrev pXK:=D 10 (D 5 (A 4 (j (b (c (d CY Ud) (b pW3 N8)) (d (d pW3 (d GH GH)) (a (d pW5 pW5) (d dB EC)))) VN) (j VN VN)) (d (b (l pXC (m G5 pXC)) (b pXE pXE)) (d pXG pXG))) (C 5 pXJ pXJ)
abbrev pXL:=mz 12 31 6
abbrev pXM:=c UY sM
abbrev pXN:=a pu8 (d (my 2 33 30) (a Mw pTN))
abbrev pXO:=c pXN pXN
abbrev pXP:=mz 12 15 3
abbrev G7:=a dB e1
abbrev pXQ:=c (a (a (b pXP pXP) (c G7 G7)) (c vU vU)) (c NX NX)
abbrev G8:=my 15 24 9
abbrev G9:=b G8 G8
abbrev pXR:=my 3 24 15
abbrev pXS:=a fN pjP
abbrev pXT:=d pXS pXS
abbrev pXU:=b (my 4 24 17) (a pXT pXT)
abbrev Ha:=my 8 24 9
abbrev pXV:=b Ha Ha
abbrev pXW:=b Ha pXV
abbrev VO:=my 16 24 9
abbrev pXX:=C 6 (b (c (k (b pXL pXL) pXM) (c pXO pXO)) pXQ) (C 6 pXQ (k (F 3 (b G8 G9) (c (c (t pXR (x pXR (a eQ v1))) pXU) pXW)) (f (c (c (a (d eQ (a cF cF)) (d v1 v1)) pXU) pXW) (b VO (b VO VO)))))
abbrev pXY:=mz 3 62 1
abbrev pXZ:=c nJ (b pXY pXY)
abbrev pX0:=a yV yV
abbrev VP:=e dM cA
abbrev VQ:=e nU VP
abbrev pX1:=a dB dB
abbrev pX2:=a pX1 pX1
abbrev pX3:=a B8 b7
abbrev pX4:=t iI pX3
abbrev y7:=my 2 63 56
abbrev VR:=d y7 i5
abbrev VS:=c VR VR
abbrev y8:=a b7 b7
abbrev pX5:=e (my 2 16 15) i0
abbrev VT:=a pX5 pX5
abbrev pX6:=a (a y8 v3) VT
abbrev VU:=a VT VT
abbrev pX7:=e (a (g BW hK) bW) (a pX6 VU)
abbrev y9:=c bW bW
abbrev zA:=c bW y9
abbrev pX8:=b (my 6 32 32) (mz 6 32 6)
abbrev jC:=a m1 m1
abbrev zB:=a jC jC
abbrev pX9:=v Bb oT
abbrev VV:=e dM b3
abbrev g4:=d jC jC
abbrev pYA:=a (a pX9 (b VV VV)) g4
abbrev pYB:=a pYA KG
abbrev VW:=t (C 1 pX7 pX7) (o (a zA (a (c N4 N4) pX8)) (E 2 (g pX6 (a (a (d kA Vl) jC) zB)) (g pYB pYB)))
abbrev VX:=mz 9 9 5
abbrev VY:=v bA (c tL tL)
abbrev VZ:=v (a aY dY) (b VX VY)
abbrev pYC:=b VZ VZ
abbrev pYD:=my 8 12 6
abbrev pYE:=d (b (F 1 yI yI) (b pYD pYD)) MV
abbrev V0:=mz 4 8 1
abbrev V1:=my 4 8 2
abbrev pYF:=b V0 V1
abbrev Hb:=my 7 16 15
abbrev pYG:=d OQ OQ
abbrev pYH:=d (e (a (b y6 UI) (e pH1 pYF)) (b Hb (b Hb (b Hb (b Hb (p CN CG)))))) (f pYG pYG)
abbrev rO:=a pLB mZ
abbrev pYI:=a (b (my 3 31 27) By) Fg
abbrev pYJ:=d pYI pYI
abbrev pYK:=e (w (g pj3 (a rO Ba)) (a (a pj5 KF) KG)) (d pYJ pYJ)
abbrev pYL:=t (a (a (a Uo wT) (a vC vC)) vV) (k (d UG UG) (a (a pRS Ek) (a Ek Ek)))
abbrev V2:=a pOZ pkE
abbrev pYM:=my 5 6 4
abbrev Hc:=f Dn Dn
abbrev pYN:=a (p (b (e dV hH) (b pYM pYM)) (b Hc Hc)) pt2
abbrev pYO:=f NF dA
abbrev pYP:=a pYO kR
abbrev pYQ:=a Hc Hc
abbrev pYR:=a pYQ pYQ
abbrev pYS:=b pYR pYR
abbrev V3:=e hG eB
abbrev V4:=mz 3 32 2
abbrev pYT:=mz 5 15 4
abbrev pYU:=e (my 3 31 28) (a (b pYT EI) (a Ll Ll))
abbrev pYV:=d o1 o1
abbrev pYW:=r pYV pYV
abbrev pYX:=a pYW pYW
abbrev pYY:=B 11 (D 4 (j (A 4 (n VZ (r pYC pYC)) (L 2 pYE pYE)) (g pYH pYH)) (D 2 pYK pYK)) (C 5 (l pYL pYL) (q (j (E 2 V2 (w pYN pYN)) (e (g pYP pYP) (d pYS pYS))) (e (d (g (d Dx Dx) (d (a (a Sx GI) V3) (b V4 V4))) tC) (a (d pYU pYU) (a pYX pYX)))))
abbrev jD:=g pLA pmV
abbrev zC:=e y7 VR
abbrev pYZ:=c (e jD zC) VS
abbrev V5:=C 1 pYZ pYZ
abbrev pY0:=e y7 (e y7 zC)
abbrev pY1:=a i5 i5
abbrev pY2:=d i1 pKT
abbrev pY3:=q jD jD
abbrev pY4:=c i1 i1
abbrev pY5:=d i1 i1
abbrev pY6:=o V5 (d (b (o (my 6 63 56) (m jD pY3)) pY4) (d pY5 pY5))
abbrev pY7:=a jD i5
abbrev pY8:=a zC zC
abbrev pY9:=a uV oR
abbrev pZA:=a pYA (d zB zB)
abbrev pZB:=t (d (q pY7 pY7) (d pY8 pY8)) (o (a (c b1 (c b1 b1)) (b (my 6 63 63) (mz 6 63 6))) (E 2 (g (e (my 2 62 62) nJ) (a (a (a pY9 MY) jC) zB)) (g pZA pZA)))
abbrev pZC:=D 5 pZB pZB
abbrev pZD:=C 39 (A 21 pYY pYY) (B 20 (D 10 (C 5 (j V5 V5) (o (m (a pY0 pY0) (e (g jD jD) (d pY1 pY1))) (c (d (a (o pDZ CV) i1) (a Ub Ub)) (a pY2 pY2)))) (A 5 pY6 pY6)) (D 10 pZC pZC))
abbrev pZE:=b pwX (b nW pm5)
abbrev V6:=b (mz 9 10 9) (my 9 10 10)
abbrev V7:=b (my 9 15 14) (p tJ V6)
abbrev pZF:=b V7 V7
abbrev g5:=my 9 24 15
abbrev zD:=T 0 bY bY
abbrev zE:=a pJ LZ
abbrev V8:=b g5 g5
abbrev Hd:=b g5 V8
abbrev pZG:=d (b (o g5 (o g5 (l (b (my 4 24 12) (mz 4 24 2)) (l (a zD zD) (g O3 zE))))) (b V8 V8)) (b Hd (b g5 (b g5 (b g5 (a pmE (p b0 pm4))))))
abbrev pZH:=d (a aX aX) KH
abbrev pZI:=a pS pS
abbrev pZJ:=F 3 (b G8 (b G9 G9)) (c (d (o Ea (a (a (O 3 m7 pzA) Cu) (a Cu Cu))) (e (my 4 24 15) (a pZH pZH))) (b Ha (d pZI pZI)))
abbrev V9:=o pZJ pZJ
abbrev pZK:=b p7 p7
abbrev rP:=a Ce fH
abbrev Wa:=d rP rP
abbrev He:=a Kr cU
abbrev pZL:=a He bY
abbrev pZM:=l Wa (t rP (g (q pZL pZL) (a VD t5)))
abbrev pZN:=a Pf Pf
abbrev pZO:=d (b pZM pxR) (b pZN pZN)
abbrev Wb:=F 3 pZO pZO
abbrev pZP:=F 21 (L 12 (C 6 (F 3 (f (r OP (b pP pZE)) (d pZF pZF)) pZG) V9) (C 6 V9 V9)) (L 12 (C 6 (f pZG (d (b g5 (b Hd Hd)) (b Hd (a pZE (r pZK pZK))))) Wb) (C 6 Wb Wb))
abbrev Hf:=d pM dR
abbrev pZQ:=c Hf Hf
abbrev Wc:=f pZQ pZQ
abbrev zF:=a pvL Vh
abbrev pZR:=d F4 F4
abbrev pZS:=m (a VE (a Wc Wc)) (c (w zF zF) (a VH (a (e (a yF VP) pZR) (a VF VF))))
abbrev pZT:=a (a Hf Hf) pM5
abbrev pZU:=c pZT pZT
abbrev pZV:=F 6 (m pZS pZS) (F 3 pAA (c pz9 (c pZU pZU)))
abbrev pZW:=e (my 6 16 9) (d sK sK)
abbrev pZX:=d (my 5 16 15) (a Qo pLE)
abbrev e9:=e dU pvY
abbrev Wd:=b SS e9
abbrev pZY:=c Wd Wd
abbrev pZZ:=a TJ TJ
abbrev pZ0:=a pZZ pZZ
abbrev We:=my 3 19 11
abbrev pZ1:=e We wQ
abbrev pZ2:=a (e We pZ1) (a uO uO)
abbrev pZ3:=c (k G4 pKE) (b pZ2 pZ2)
abbrev pZ4:=mz 6 38 3
abbrev pZ5:=b pZ4 pZ4
abbrev pZ6:=a (b vI vI) Pt
abbrev pZ7:=g (b pZ5 pZ5) (d xZ pZ6)
abbrev pZ8:=w pZ7 pZ7
abbrev pZ9:=e (x (my 3 10 6) (k aP kQ)) dZ
abbrev zG:=c gH gH
abbrev Hg:=c aC aC
abbrev p0A:=c (t (d (my 2 77 61) (a gH aC)) (k (a yD yD) (k yD (a pZ9 b2)))) (b (my 8 77 61) (a (c zG zG) (c Hg Hg)))
abbrev Wf:=c eN eN
abbrev p0B:=a (a MH pVO) (a (a iZ (f Wf Wf)) Fz)
abbrev p0C:=b (my 7 78 63) p0B
abbrev p0D:=mz 6 21 3
abbrev p0E:=a (a pB pB) (b p0D p0D)
abbrev Wg:=a p0E p0E
abbrev p0F:=b pCA Wg
abbrev p0G:=a uM uM
abbrev p0H:=d p0F (b p0G p0G)
abbrev p0I:=k G4 (a pKD MJ)
abbrev Wh:=c p0I ppG
abbrev p0J:=b uM uM
abbrev Wi:=c p0I (d p0J p0J)
abbrev p0K:=l Wi Wh
abbrev p0L:=A 6 p0K p0K
abbrev p0M:=b KL dQ
abbrev p0N:=n aX p0M
abbrev p0O:=d p0N p0N
abbrev p0P:=a SV (a p0O p0O)
abbrev Wj:=my 9 10 5
abbrev p0Q:=c cO cO
abbrev p0R:=p (e d1 p0Q) (f kE Tc)
abbrev p0S:=f (c g3 (p (b Wj (b Wj Wj)) VL)) (c p0R p0R)
abbrev p0T:=f V7 (b (my 10 15 12) (c QD QD))
abbrev Wk:=c g3 g3
abbrev p0U:=a Wk Wk
abbrev Wl:=a g3 g3
abbrev rQ:=a On RV
abbrev p0V:=l p0U (l Wl (e (g (j oC qS) rQ) p0U))
abbrev p0W:=e yR cN
abbrev p0X:=mz 6 10 5
abbrev Hh:=b p0X p0X
abbrev p0Y:=c eS Hh
abbrev Hi:=my 5 9 6
abbrev p0Z:=b Hi (b Hi Hi)
abbrev p00:=f yK p0Z
abbrev p01:=f yK yK
abbrev zH:=a p00 p01
abbrev Wm:=b DZ (c GA GA)
abbrev p02:=g dT c9
abbrev Wn:=a (f (e dS nM) yK) (f kE pHN)
abbrev p03:=mz 9 19 9
abbrev p04:=b p03 (b p03 (my 9 19 19))
abbrev p05:=n aE lT
abbrev p06:=e qO p05
abbrev p07:=f (n c4 t3) (f tK Dt)
abbrev p08:=a F0 p01
abbrev p09:=c (j (a (e dJ yP) (f p06 p06)) (g p07 p07)) (a p08 zH)
abbrev Wo:=a eU eU
abbrev p1A:=a Wo mG
abbrev p1B:=e (E 1 (my 2 77 46) (g lH k7)) (c p1A p1A)
abbrev p1C:=q p1B p1B
abbrev p1D:=a Uf Ux
abbrev Wp:=c DW (c OL OL)
abbrev Hj:=c iE iE
abbrev p1E:=a Hj Hj
abbrev p1F:=l p1E (c pwK p1E)
abbrev p1G:=e b5 qI
abbrev Wq:=e b5 p1G
abbrev p1H:=my 4 8 7
abbrev Wr:=b p1H VV
abbrev Ws:=c g2 g2
abbrev p1I:=e bP Ws
abbrev p1J:=p Wr p1I
abbrev p1K:=f (f (e (a (G 1 aZ nX) d1) UV) (b (my 11 16 15) (p w4 (f k4 (e b5 (e b5 (e b5 Wq))))))) (c p1J p1J)
abbrev p1L:=b pBO QB
abbrev p1M:=c Ud p1L
abbrev Hk:=mz 10 10 9
abbrev p1N:=g p1M (f (f (n jO dO) (c tG tG)) (W 0 Hk (b Hk Hk)))
abbrev p1O:=q p1N p1N
abbrev p1P:=B 4 (g p1K p1K) (j p1O p1O)
abbrev p1Q:=F 21 (F 11 (F 6 (F 3 (f p0S p0S) (l (a p0T p0T) p0V)) (l (c (c Ob (c cN cN)) (c p0W p0W)) (k (f (c gN (b (my 10 20 15) (a p0Y p0Y))) (c zH zH)) (f (c (e (g qS DH) ptW) zH) (c Wm Wm))))) (B 4 (A 4 (l pPK (c (g (q Uk Uk) (e (E 1 poQ p02) Wk)) (a Wn p04))) (m p09 p09)) (m p1C p1C))) (F 12 (u (l (a p1D p1D) Wp) (l p1F p1F)) (F 6 p1P p1P))
abbrev p1R:=C 82 (F 42 (F 21 (C 10 pZV pZV) (B 10 (A 6 (z (l (a pZW pZW) (d pWH (a pZX pZX))) (C 2 (f pZY pZY) (c (c (D 2 V4 RH) (c G1 G1)) (c pZ0 pZ0)))) (l pZ3 pZ3)) (u (m pZ8 pZ8) (o p0A p0A)))) (F 21 (B 12 (u (l (b p0C p0C) p0H) (k Wh Wh)) p0L) (B 9 p0L (l (k Wi Wi) (c (d p0F (b Wg Wg)) (a p0P p0P)))))) (C 41 p1Q p1Q)
abbrev rvP:=F 330 (F 165 (B 81 (D 39 (A 21 pXK pXK) (C 21 (A 9 pXX pXX) (B 10 (D 5 (t (k (b pXZ pXZ) (k (b pX0 pX0) (k (b yV yV) (k pmR (D 2 LG (C 1 VQ VQ)))))) (x (a (a (a (a hJ fI) CJ) vU) (a pX2 pX2)) (b (k (a pH pH) (k pH (a (k c0 pX4) iU))) (a VS m4)))) VW) (D 5 VW VW)))) pZD) (B 81 (A 42 pZP pZP) pZD)) (C 165 p1R p1R)
abbrev p1S:=f yX (c lR lR)
abbrev p1T:=b p1S p1S
abbrev p1U:=r (b nW OP) (b p1T p1T)
abbrev Wt:=my 5 24 9
abbrev p1V:=b Wt Wt
abbrev p1W:=d Wt (b p1V p1V)
abbrev p1X:=o wH pZM
abbrev p1Y:=a oB oB
abbrev p1Z:=c oC oC
abbrev p10:=my 6 19 7
abbrev p11:=b Ci Ci
abbrev p12:=d p11 p11
abbrev p13:=d (b (b (c (k p1Z (f (t aT Qy) tZ)) (b p10 p10)) t1) (b t1 t1)) (d p12 p12)
abbrev p14:=l (a Qv Qv) (d (b pVV pVU) Vw)
abbrev p15:=o p14 p14
abbrev p16:=A 12 (L 6 (D 5 (f p1U p1U) (x (b (g OO OO) (c p1W p1W)) (b (o wH p1X) (b p1Y p1Y)))) (L 3 p13 p13)) (D 6 p15 p15)
abbrev p17:=D 23 p16 p16
abbrev p18:=c pVQ rM
abbrev Wu:=c CB CB
abbrev p19:=f qB qB
abbrev p2A:=f p19 p19
abbrev p2B:=c kO kO
abbrev p2C:=c (g (a (d Qz (d (my 2 15 12) nI)) pWO) pWP) (a VH (a (p gU pKA) pJ9))
abbrev p2D:=m (q (k VE (a p18 Wc)) (g Wu (a (c (a (d Sx pMR) j3) (a p2A p2A)) p2B))) (q p2C p2C)
abbrev p2E:=C 6 p2D p2D
abbrev p2F:=mz 6 14 3
abbrev p2G:=a EN EN
abbrev p2H:=a pLH s1
abbrev p2I:=l (b (my 9 63 50) (a (a (n bA (c cZ (b p2F p2F))) Ly) p2G)) (l (d pvC (d (my 2 63 50) p2H)) pvF)
abbrev Hl:=my 3 15 10
abbrev p2J:=c (c (t (my 3 63 34) pvE) (a (a (e bP (d rB lY)) kO) uQ)) (a (a (c (e Hl g2) (b (mz 6 15 5) pBP)) hX) My)
abbrev p2K:=u (o p2I p2I) (o p2J p2J)
abbrev p2L:=a (f (f pYO dB) jT) Be
abbrev Wv:=a hJ hJ
abbrev p2M:=a (a (a (n aH Wv) CJ) (b NI pu9)) (b (mz 6 64 3) (my 6 64 32))
abbrev p2N:=a wV (d (my 2 32 28) a3)
abbrev p2O:=c (k pkP UY) (c p2N p2N)
abbrev p2P:=b (my 3 126 108) (a i6 i6)
abbrev p2Q:=d p2P p2P
abbrev Ww:=g lE lE
abbrev p2R:=c (t aL (o (my 3 32 26) (g Ww w7))) uQ
abbrev p2S:=b (k (c NK NK) p2R) (c Rh Rh)
abbrev Hm:=x p2S p2S
abbrev p2T:=D 6 Hm Hm
abbrev p2U:=c Qd Qd
abbrev p2V:=my 9 24 9
abbrev p2W:=my 6 10 4
abbrev p2X:=f L9 L9
abbrev p2Y:=my 19 24 14
abbrev Hn:=z (b (q (b p2V p2V) (a (f Pg (b p2W p2W)) (f p2X p2X))) (b p2Y p2Y)) ptM
abbrev Wx:=k Hn Hn
abbrev p2Z:=v A7 PU
abbrev p20:=b fT (b fT (f jK j9))
abbrev p21:=p (d p2Z p2Z) p20
abbrev p22:=a p21 p21
abbrev Wy:=d dK pQG
abbrev p23:=d j9 Wy
abbrev p24:=f p23 p23
abbrev p25:=a p24 p24
abbrev p26:=d MR pLQ
abbrev p27:=j Gx (F 1 p26 p26)
abbrev p28:=j LR (m (a p22 p22) (j p25 p27))
abbrev p29:=o p28 p28
abbrev p3A:=D 6 p29 p29
abbrev p3B:=o Hn Hn
abbrev p3C:=C 6 p3B p3B
abbrev p3D:=D 12 p3C p3C
abbrev p3E:=B 48 (D 24 (C 12 (C 6 (a (F 3 (f p2U p2U) (c p1X ps4)) ptB) Wx) (C 6 Wx Wx)) (D 12 p3A p3A)) (A 24 p3D p3D)
abbrev p3F:=c gH zG
abbrev p3G:=c o4 o4
abbrev Wz:=my 10 12 9
abbrev p3H:=b Wz (f eJ eJ)
abbrev Ho:=y eR dY
abbrev p3I:=k (f (f pAI p3G) p3H) (f (f (f rN oE) (c Ho Ho)) p3H)
abbrev WA:=mz 12 39 9
abbrev zI:=a eO cH
abbrev zJ:=T 1 kJ zI
abbrev zK:=a p1Z eJ
abbrev WB:=a eJ eJ
abbrev p3J:=a zK WB
abbrev p3K:=b Wz Wz
abbrev zL:=b p3K p3K
abbrev p3L:=f (f iP iP) zL
abbrev p3M:=b WA WA
abbrev zM:=T 1 mC (a zJ bR)
abbrev zN:=y bR bR
abbrev p3N:=c (m zM (q zM zM)) (a (c QO QO) (c zN (c zN zN)))
abbrev p3O:=o p3N p3N
abbrev p3P:=n fX pxK
abbrev p3Q:=a EH EH
abbrev p3R:=a (a p3P wF) (b p3Q p3Q)
abbrev p3S:=c p3R p3R
abbrev p3T:=p gQ p3P
abbrev p3U:=mz 12 22 9
abbrev p3V:=b p3U p3U
abbrev p3W:=a (c p3T p3T) (b p3V p3V)
abbrev p3X:=b RU RU
abbrev p3Y:=L 3 UJ UJ
abbrev p3Z:=A 12 (b p3S p3S) (A 12 (b p3W p3W) (A 12 (b p3X p3X) (F 12 (b zL zL) (L 6 p3Y p3Y))))
abbrev WC:=D 12 p3Z p3Z
abbrev p30:=p uV pYF
abbrev p31:=my 4 12 9
abbrev Hp:=a cP cP
abbrev WD:=my 8 12 9
abbrev p32:=e p30 (b WD (c Hp Hp))
abbrev p33:=n b7 (f vB vB)
abbrev p34:=b (j (p (e p30 (b p31 Hp)) (b (mz 12 12 9) (c UN UN))) (F 1 p32 p32)) (a (f (e jU (f GJ GJ)) (f p33 p33)) (c p2 p2))
abbrev p35:=x p34 p34
abbrev rR:=T 0 bZ Ho
abbrev p36:=c rR rR
abbrev p37:=a eH cO
abbrev WE:=my 3 32 11
abbrev p38:=e WE yO
abbrev p39:=e WE p38
abbrev p4A:=c (k p1M (l p37 (t (my 3 17 6) (a (v kQ n5) p0Q)))) (c p39 p39)
abbrev p4B:=F 3 (f (e eF (c p36 p36)) (c Wn Wn)) p4A
abbrev p4C:=o p4B p4B
abbrev Hq:=a u4 a9
abbrev g6:=g dC Hq
abbrev rS:=a eF iJ
abbrev p4D:=a rS rS
abbrev WF:=b wJ (b wJ p3)
abbrev WG:=a WF WF
abbrev p4E:=T 2 fD BF
abbrev p4F:=a Mh bB
abbrev p4G:=a rI yT
abbrev p4H:=l (e (c (g (g rQ Hq) g6) p4D) (a (a (a (r Lr Lr) WF) WG) (a WG WG))) (d (e (q (a (a (a (j bI p4E) bN) C2) gL) (g o8 (a p4F gM))) (a p4G p4G)) (a (a (a pyR k3) p2) (a p2 p2)))
abbrev p4I:=C 6 p4H p4H
abbrev jE:=b Ft Bd
abbrev WH:=e Kw jE
abbrev p4J:=b pDT (f WH WH)
abbrev WI:=b lW St
abbrev zO:=d lW (b lW WI)
abbrev WJ:=r zO zO
abbrev p4K:=c (a (r p4J zO) WJ) (d UP UP)
abbrev p4L:=a t4 Em
abbrev rT:=T 0 o4 wR
abbrev rU:=y rT (a wR wR)
abbrev p4M:=e xD (c rU rU)
abbrev p4N:=e nQ (v hZ Ls)
abbrev p4O:=p p4N (f nR nR)
abbrev WK:=mz 4 20 3
abbrev WL:=my 4 20 15
abbrev p4P:=b WK WK
abbrev Hr:=d p4P p4P
abbrev WM:=e (b WK WL) Hr
abbrev p4Q:=c UK (a (b p4O p4O) (d WM WM))
abbrev p4R:=A 6 (k (g p4K p4K) (c (k (d p4L p4L) pQ7) (b p4M p4M))) (k p4Q p4Q)
abbrev Hs:=a d5 l8
abbrev p4S:=d F5 (b F5 zG)
abbrev WN:=n k1 pF
abbrev WO:=a WN bF
abbrev g7:=a bF bF
abbrev WP:=a WO g7
abbrev p4T:=a (a (Z 9 1 0 (U (V (U De))) pF) bF) g7
abbrev p4U:=x (c Hs Hs) (j (g p4S WP) (g p4T p4T))
abbrev p4V:=x p4U p4U
abbrev p4W:=u p4V p4V
abbrev p4X:=my 2 77 35
abbrev p4Y:=d p4X p4X
abbrev p4Z:=my 2 39 18
abbrev p40:=d p4Z p4Z
abbrev zP:=e LQ eS
abbrev p41:=a Gw zP
abbrev p42:=mz 5 19 5
abbrev p43:=b p42 (my 5 19 19)
abbrev p44:=mz 5 39 5
abbrev p45:=my 5 39 39
abbrev WQ:=b p44 p45
abbrev WR:=my 4 155 60
abbrev g8:=d iD iD
abbrev p46:=a iD iD
abbrev p47:=n c3 (d b9 b9)
abbrev p48:=d i7 i7
abbrev p49:=O 3 nL BH
abbrev p5A:=d y8 y8
abbrev p5B:=c aJ pE0
abbrev WS:=a bL bL
abbrev p5C:=a tO WS
abbrev p5D:=g (b p5B p5B) (a (a (d p47 (d mF mF)) Do) (e (my 4 20 19) (b p5C p5C)))
abbrev p5E:=e bE SR
abbrev p5F:=a (a pKF b2) p5E
abbrev p5G:=c dD dD
abbrev p5H:=a hZ xN
abbrev p5I:=b PN (my 3 22 22)
abbrev p5J:=a p5H p5I
abbrev WT:=k (w p5D p5D) (e (k (a iU iU) (k iU (a pX4 PJ))) (b (a p5F p5F) (a p5G (b (my 6 39 38) (c p5J p5J)))))
abbrev p5K:=B 5 (C 5 (e (a p4Y (a q3 p40)) (a (a (a p41 p43) WQ) (b (mz 5 78 5) (my 5 78 78)))) (E 5 WR (E 5 WR (E 5 WR (A 4 (a (a (a pX9 mE) g8) (d p46 p46)) (k (a (a (C 1 pnL p47) mE) g8) (k p48 (a (n p49 g1) p5A)))))))) WT
abbrev p5L:=mz 5 38 2
abbrev p5M:=n NF EG
abbrev p5N:=mz 3 22 1
abbrev p5O:=c bE (b p5N p5N)
abbrev zQ:=a yD pV1
abbrev p5P:=a vF gI
abbrev p5Q:=g vI p5P
abbrev p5R:=b h1 (b h1 p8)
abbrev p5S:=a EF (a p5R PK)
abbrev p5T:=k (E 2 (E 1 (my 2 77 69) (g (b p5L p5L) (g qR (c pE (a TL TL))))) (a (D 2 (a (a (c mF mF) uB) (b S7 S7)) (a (g p5M p5M) (b p5O p5O))) (b (e i2 (b p45 WQ)) zQ))) (d (d (g (q dE dE) p5Q) (a pG2 (d O9 O9))) (a p5S p5S))
abbrev WU:=D 6 p5T p5T
abbrev p5U:=k OT OT
abbrev p5V:=b pX Qi
abbrev p5W:=c Cf Cf
abbrev Ht:=e wI (c To To)
abbrev p5X:=b p5W Ht
abbrev p5Y:=d (b (f pw1 Gv) (c Gb Gb)) (f (r p5V p5V) (d p5X p5X))
abbrev p5Z:=f yG yG
abbrev p50:=f t3 t3
abbrev p51:=a p50 p50
abbrev p52:=v jM CL
abbrev p53:=e k6 (r (d nT pA7) Ti)
abbrev p54:=F 1 (z (b p5Z p5Z) (D 2 (d p51 p51) (b (g p52 p52) U5))) (f (f TV (b yG yG)) (f p53 p53))
abbrev WV:=F 6 (F 3 p5Y p5Y) (o p54 p54)
abbrev p55:=a fW fW
abbrev p56:=g fW v6
abbrev WW:=g fW TC
abbrev p57:=a WW aC
abbrev WX:=D 5 (e (my 3 155 55) (a Ru (a l6 dD))) (D 2 (k (a Fh (a bE bE)) (a P3 xB)) (D 2 (my 2 155 126) (g (g p55 p56) p57)))
abbrev WY:=j a9 qS
abbrev WZ:=j pwB WY
abbrev zR:=a (a On a9) iA
abbrev p58:=e (my 3 77 35) (a (b (my 3 38 33) DJ) pwD)
abbrev p59:=e gY aB
abbrev p6A:=e (my 2 78 65) (a p59 p59)
abbrev p6B:=d WX (a (d p58 p58) (b p6A p6A))
abbrev p6C:=B 22 (D 10 (C 5 (B 5 WX WX) (m (o (my 6 155 61) (k (d qU qU) (t Rj (t Rj (d (g WZ zR) Fs))))) (w FW FW))) (D 5 WT WT)) (D 12 (D 5 p6B p6B) WU)
abbrev p6D:=F 373 (F 186 (B 93 (A 46 p17 p17) (C 45 (A 24 (C 12 p2E p2E) (C 12 p2K p2K)) (B 24 (D 12 (C 6 (b (j (c (g GG pTK) (a V2 V2)) (g p2L p2L)) (c p2M p2M)) (b (k p2O p2O) (c p2Q p2Q))) (A 6 Hm Hm)) (A 12 p2T p2T)))) (F 93 p3E p3E)) (C 186 (B 94 (B 48 (B 24 (D 12 (b (A 6 (k (b (mz 12 38 9) (c p3F p3F)) p3I) (k p3I (o WA (c (m zJ (q zJ zJ)) p3J)))) (a (a (a p3L p3L) (b p3M p3M)) (a O1 O1))) (C 6 p3O p3O)) WC) (A 24 (A 12 (u p35 p35) (C 6 p4C p4C)) (B 12 p4I p4I))) (B 48 (C 24 (B 11 p4R p4R) (B 12 p4W p4W)) (B 24 WC WC))) (B 94 (B 48 (B 24 (C 10 p5K p5K) (D 12 WU WU)) (A 24 (A 12 (u p5U p5U) WV) (A 12 WV WV))) (B 47 p6C p6C)))
abbrev p6E:=b Hl rB
abbrev p6F:=a (a p6E qK) pTB
abbrev p6G:=c p6F p6F
abbrev p6H:=a eA bN
abbrev p6I:=mz 2 33 1
abbrev zS:=a b1 (a (a p6H p6H) (d p6I p6I))
abbrev zT:=a i7 i7
abbrev p6J:=b (c (c (g pRX zF) (a dF vT)) (a p6G p6G)) (e zS (e zS (e zS (e zS (a (a (a (p v9 b7) i7) zT) VU)))))
abbrev p6K:=d hI L3
abbrev p6L:=Y 21 0 0 (y O5 O5) (U p6K)
abbrev p6M:=c Wa Wa
abbrev W0:=c p6M p6M
abbrev W1:=mz 4 16 1
abbrev W2:=c (e cV (b W1 UX)) Bo
abbrev p6N:=e eL j6
abbrev zU:=f p6N p6N
abbrev p6O:=c (a W2 Be) (a zU zU)
abbrev p6P:=f (c (a (O 1 a5 pDS) (n aH e1)) A1) zU
abbrev p6Q:=b p0 p0
abbrev p6R:=f c0 p6Q
abbrev p6S:=f (e pL9 p6R) jT
abbrev Hu:=f eI fJ
abbrev p6T:=a Hu kR
abbrev p6U:=g (F 1 p6P p6P) (f (f p6S (c p6T p6T)) W0)
abbrev W3:=j (a zF jB) (g (g DC (a GZ aD)) (a xJ Tg))
abbrev p6V:=a dF (a MT hL)
abbrev p6W:=k (a pK5 (f Ht Ht)) pSQ
abbrev W4:=a dI b3
abbrev W5:=a Ua gT
abbrev p6X:=my 2 63 0
abbrev p6Y:=a KM (d p6X p6X)
abbrev p6Z:=my 2 127 6
abbrev W6:=d Vm Vm
abbrev p60:=g zS (g b1 (a Bh W6))
abbrev W7:=p aV i9
abbrev p61:=n bX (n bX cI)
abbrev p62:=f EK EK
abbrev p63:=my 3 33 11
abbrev W8:=mz 3 33 1
abbrev p64:=d p63 (b W8 W8)
abbrev p65:=C 1 (E 2 (a p6Y (d p6Z p6Z)) (w p60 p60)) (g (a qM (a (b (mz 6 30 2) GG) (e (my 3 33 30) (a (b (mz 5 15 2) (a i9 W7)) (a p61 p61))))) (g qM (a (a (E 1 (my 3 13 12) (C 1 (mz 5 13 2) (a (q fL nX) p62))) (b TE pTJ)) (d (a Q2 (b (my 3 17 16) p5H)) p64))))
abbrev W9:=u (C 12 (u (c W3 (a (a (a DC Tg) jB) p6V)) (l W3 W3)) (A 6 (k p6W p6W) (k U4 (a (a (l (a poK K5) (t W4 (e (a DD hP) W5))) rL) (a rL rL))))) (l p65 p65)
abbrev p66:=my 2 63 14
abbrev p67:=my 2 127 29
abbrev p68:=a (y Fp Fp) (a p2H (a s1 s1))
abbrev p69:=j (a (a pqY fR) xI) pUG
abbrev p7A:=a lE b3
abbrev Xa:=a dF dF
abbrev p7B:=my 3 253 23
abbrev p7C:=b p7B p7B
abbrev p7D:=l (C 6 (e (a (a pUY (d p66 p66)) (d p67 p67)) (d p68 p68)) (t p69 (d p69 (a pUI (a pUH Vg))))) (o (my 6 253 86) (d (d (j (a pTG dF) (g Of (a (a p7A aD) aL))) (a Xa p6V)) (d p7C p7C)))
abbrev p7E:=a cV eB
abbrev Xb:=a (g BW p7E) b1
abbrev zV:=c lF lF
abbrev p7F:=b (my 6 63 34) (a zV Dr)
abbrev p7G:=b (my 3 16 13) W4
abbrev p7H:=a p7G p7G
abbrev p7I:=e (j h7 (j aL DE)) (a (d (my 3 63 35) b6) (a p7H p7H))
abbrev p7J:=A 4 (b (E 2 Xb (w Xb Xb)) (a p7F p7F)) (D 2 p7I p7I)
abbrev p7K:=D 7 p7J p7J
abbrev p7L:=C 46 (C 27 (A 9 (l p6J p6J) (A 6 (j (f (c (e (a (a (e (mr 3 6) (r nV Tz)) yC) Dq) (T 0 CI CI)) (a p6L p6L)) (b W0 W0)) (C 1 p6O p6O)) (o p6U p6U))) W9) (B 28 (C 9 p7D p7D) (D 14 p7K p7K))
abbrev p7M:=my 2 63 16
abbrev Hv:=y cU bI
abbrev Xc:=a (T 1 (a (a Hv sP) a2) (a kA a2)) K2
abbrev p7N:=my 2 31 8
abbrev p7O:=a WH lK
abbrev p7P:=a p7O p7O
abbrev p7Q:=q (E 2 (a (d p7M p7M) iM) (w Xc Xc)) (e Xc (a (d pUS (a (d p7N p7N) (a d9 pUW))) (a p7P p7P)))
abbrev p7R:=c zV zV
abbrev p7S:=c mX mX
abbrev p7T:=c sW (a p7S p7S)
abbrev p7U:=a (c oI oI) Dr
abbrev p7V:=c p7U p7U
abbrev p7W:=b rC pu6
abbrev Xd:=c (C 1 pFR pR6) (d W5 W5)
abbrev p7X:=j (g (c p7W p7W) Xd) (g Xd Xd)
abbrev p7Y:=C 6 (c p7V p7V) (l p7X p7X)
abbrev p7Z:=d (b pBC (d kN kN)) (d MB MB)
abbrev p70:=x p7Z p7Z
abbrev p71:=u p70 p70
abbrev p72:=my 2 32 10
abbrev Hw:=a pUX (d p72 p72)
abbrev p73:=a BX (a bK bK)
abbrev p74:=my 2 16 12
abbrev p75:=a (a lY (d p74 Vl)) (d (my 2 32 24) pUT)
abbrev p76:=d Hw Hw
abbrev mI:=b V0 V0
abbrev Xe:=a sV cS
abbrev p77:=e (mz 2 13 1) (c Xe (c Xe Xe))
abbrev Xf:=my 16 24 11
abbrev p78:=b Xf Xf
abbrev p79:=mz 24 33 11
abbrev p8A:=my 4 12 5
abbrev p8B:=c (E 1 (my 2 12 7) pxO) (b p8A p8A)
abbrev p8C:=n dN bM
abbrev p8D:=my 8 12 4
abbrev p8E:=my 3 12 6
abbrev Hx:=a dA dA
abbrev Hy:=f dB dB
abbrev p8F:=e hS Bq
abbrev Xg:=my 8 24 11
abbrev p8G:=b Xg (b Xg Xg)
abbrev Xh:=mz 24 32 11
abbrev Xi:=b (k (F 3 G9 (F 1 (F 1 p8B p8B) (f (f (f p8C CP) A4) (b p8D p8D)))) (F 1 (F 1 W2 W2) (c (a (c (e vP (b p8E p8E)) Hx) Hy) pXV))) (a (f (c (a (f p8F p8F) pTD) p8G) (b Xf p78)) (b Xh (b Xh Xh)))
abbrev Xj:=b oJ CE
abbrev p8H:=d xS xS
abbrev zW:=d eG eG
abbrev jF:=b u8 zW
abbrev p8I:=b KU MW
abbrev p8J:=f (d p8H p8H) (W 0 pqR (v jF (f p8I p8I)))
abbrev p8K:=L 3 Gs (r (r (b (c pt3 kP) (b Xj Xj)) (b Xj ppU)) (d p8J p8J))
abbrev p8L:=L 6 p8K p8K
abbrev p8M:=C 27 W9 W9
abbrev p8N:=n cT aG
abbrev p8O:=a b6 b6
abbrev p8P:=a aL j7
abbrev p8Q:=g (d p8O p8O) (a (a (a (a (d j0 cY) j3) tF) BI) (d p8P p8P))
abbrev p8R:=c gB QE
abbrev p8S:=f b2 b2
abbrev p8T:=f (p TX p8S) VJ
abbrev p8U:=d y2 y2
abbrev p8V:=my 5 63 54
abbrev mJ:=c cR i6
abbrev p8W:=f fS fS
abbrev Xk:=a p8W p8W
abbrev p8X:=g (b p8V mJ) (a (a (a (p Lc cI) s6) Xk) (a Xk Xk))
abbrev p8Y:=B 10 (B 4 (u (b (my 3 253 203) (a (a GC GC) (a GC Vg))) (k pVG pVK)) (E 2 (g (a (a (a p8N aR) aJ) b6) (g b6 (a (a pWS aD) j7))) (q p8Q p8Q))) (A 5 (j pDF (g (F 1 (b (my 15 20 15) (f p8R (c lY TZ))) p8T) (f p8T (c VA VA)))) (m (e pUL (a (c N9 N9) (c p8U p8U))) (q p8X p8X)))
abbrev p8Z:=e (my 3 31 12) u2
abbrev Xl:=b dA dA
abbrev p80:=r Xl Xl
abbrev p81:=my 3 11 4
abbrev Xm:=e p81 (a a6 hU)
abbrev p82:=f Pn Pn
abbrev p83:=a p82 p82
abbrev p84:=g Og (a (g Dy (a (C 1 (my 4 6 5) (e dV eI)) Xm)) (a p83 p83))
abbrev p85:=my 3 126 17
abbrev p86:=a w7 bU
abbrev Xn:=n Ck RD
abbrev p87:=d mI mI
abbrev p88:=a (a Xn p87) Fr
abbrev p89:=my 4 64 16
abbrev p9A:=mz 4 64 1
abbrev Xo:=b p9A p9A
abbrev Hz:=k (b (c (g (g FC xJ) Rf) (b p85 p85)) (d Oc Oc)) (d (l (a kV (a LD LD)) (j pUE (g p86 p86))) (a (e (my 4 63 20) (a p88 pD8)) (e p89 (d Xo Xo))))
abbrev p9B:=my 2 127 8
abbrev p9C:=g (a b1 b1) (g b1 (a p7E W6))
abbrev p9D:=x Hz (C 1 (E 2 (a p6Y (d p9B p9B)) (w p9C p9C)) (g pD4 (g qM (e pUF (b p89 Xo)))))
abbrev p9E:=C 39 (C 20 p8Y p8Y) (B 21 (B 9 (D 6 (j (a (g (d p8Z p8Z) (a (a (n pBW (b hJ hJ)) vC) (a p80 p80))) Up) (w p84 p84)) Hz) p9D) (B 12 p9D (D 6 Hz Hz)))
abbrev p9F:=my 3 253 87
abbrev p9G:=a (e (my 3 126 42) yW) (a Og (b (my 4 64 56) (e (my 2 64 32) (b (mz 3 64 3) (my 3 64 64)))))
abbrev Xp:=a hK W6
abbrev p9H:=l (a (a v0 v0) (a eD (a yO yO))) (t p9F (k (c yW yW) (k (c eD eD) (o (my 6 64 61) (m Xp (q Xp Xp))))))
abbrev p9I:=e nQ Wr
abbrev p9J:=a p9I p9I
abbrev p9K:=a p9J p9J
abbrev p9L:=a (a jZ jZ) (a jZ (a p9K p9K))
abbrev Xq:=c kE kE
abbrev zX:=p (b pMQ TH) F0
abbrev Xr:=p dH t5
abbrev HA:=a h9 jE
abbrev p9M:=d HA HA
abbrev p9N:=g FZ FZ
abbrev p9O:=a (c d2 d2) (d gT gT)
abbrev p9P:=k (k pNS (f (o (my 8 10 9) (F 3 Xr (f kX t5))) (c p9M p9M))) (c (g p9N Si) (a p9O p9O))
abbrev p9Q:=u (a (a (f Tc e5) (f Xq Xq)) (a zX pG8)) p9P
abbrev p9R:=a zX zX
abbrev p9S:=n h9 f9
abbrev p9T:=j p9S (g x0 x0)
abbrev p9U:=a PZ mH
abbrev p9V:=c p9U p9U
abbrev p9W:=a hU hU
abbrev Xs:=a eH p9W
abbrev Xt:=my 3 20 7
abbrev p9X:=o D3 (a hR hF)
abbrev Xu:=my 8 20 13
abbrev p9Y:=e (mr 3 20) (e Xt (c Xs Xs))
abbrev p9Z:=q p9Y p9Y
abbrev p90:=z p9Z p9Z
abbrev Xv:=A 4 (F 3 (f p1I (c Ws Ws)) (c (l Xs (t Xt (t Xt (a p9X p9W)))) (b Xu (b Xu Xu)))) p90
abbrev p91:=a pG y1
abbrev Xw:=c p91 p91
abbrev p92:=C 53 (l (l (e p9F (c p9G p9G)) p9H) (c p9H (c p9L p9L))) (B 28 (A 13 (A 6 p9Q p9Q) (B 13 (a (c vY pzO) (a p9R p9R)) (A 7 p9P (c (k (j p9T p9T) (g p9N (d gO Vd))) (a p9V p9V))))) (A 14 (A 7 Xv Xv) (A 7 Xv (k p90 (c (e (g pu1 GZ) Xw) (c Xw Xw))))))
abbrev p93:=C 59 p92 p92
abbrev p94:=B 394 (B 198 (D 88 p7L p7L) (D 108 (A 45 (C 24 (C 12 (o (l p7Q p7Q) (j (c (c (g GG (a pDU xQ)) (a zV zV)) (a p7R p7R)) (g p7T p7T))) (A 6 p7Y p7Y)) (A 12 p71 p71)) (A 24 (C 12 (C 6 (b (c (c (t Hw (j (g jX p73) (g A9 A9))) (c p75 p75)) (c (e Hw Cy) (c p76 p76))) (a (f (f (c (a uZ mI) (a iZ iZ)) (f p77 p77)) p78) (b p79 p79))) Xi) (C 6 Xi Xi)) (A 12 p8L p8L))) (C 54 p8M p8M))) (C 236 (B 79 p9E p9E) (B 118 p93 p93))
abbrev p95:=p jO bK
abbrev p96:=a UQ UQ
abbrev p97:=a p96 p96
abbrev g9:=r bC bC
abbrev p98:=d Ms Ck
abbrev p99:=j (a (a (d p95 pyM) cQ) p97) (j p97 (j cQ (T 2 g9 p98)))
abbrev Xx:=r a4 a4
abbrev qaA:=a k1 Xx
abbrev qaB:=d (g (d wV wV) (a (a qaA UB) (d qK qK))) (d dF dF)
abbrev Xy:=q qaB qaB
abbrev qaC:=B 4 (m (c (x y9 p99) (b m4 m4)) Xy) (m Xy Xy)
abbrev qaD:=j lA DE
abbrev Xz:=a bW bW
abbrev XA:=g sR Bh
abbrev XB:=c dF dF
abbrev qaE:=e XA (d KM bW)
abbrev qaF:=m (c XB XB) (q qaE qaE)
abbrev XC:=my 15 48 19
abbrev qaG:=b XC (b XC XC)
abbrev qaH:=g (g zE zE) (a zE a8)
abbrev qaI:=my 3 48 29
abbrev qaJ:=b qaI qaI
abbrev XD:=my 8 48 27
abbrev qaK:=a jS Eb
abbrev qaL:=a qaK qaK
abbrev qaM:=d qaL qaL
abbrev qaN:=b XD (c qaM qaM)
abbrev qaO:=d a8 a8
abbrev qaP:=my 3 24 13
abbrev qaQ:=b qaP qaP
abbrev qaR:=a xH eH
abbrev qaS:=d qaR qaR
abbrev XE:=c qaS qaS
abbrev qaT:=my 3 24 16
abbrev XF:=a kH kH
abbrev qaU:=f gG gG
abbrev qaV:=f XE XE
abbrev qaW:=F 3 (f (c (c (a RQ qaO) (d qaQ qaQ)) p8G) (f (f (b WD (c Hx Hx)) Ht) XE)) (f (c (c (x qaT (o qaT (g (g qL qL) (a wG cF)))) (d XF XF)) (a qaU qaU)) qaV)
abbrev XG:=my 6 48 19
abbrev qaX:=mz 12 17 6
abbrev mK:=my 3 63 54
abbrev XH:=a gT gT
abbrev XI:=b mK i6
abbrev qaY:=b (k (a (f j6 j6) (b qaX qaX)) pXM) (c (e mK (d i6 (a (T 0 pO8 XH) (a XH XH)))) (d XI XI))
abbrev qaZ:=my 12 15 5
abbrev XJ:=v bG Wf
abbrev XK:=my 15 24 11
abbrev zY:=d eI nO
abbrev HB:=my 6 7 2
abbrev rV:=b HB SK
abbrev XL:=my 6 24 10
abbrev qa0:=my 2 12 0
abbrev qa1:=l (a (f (r zY rH) rV) (f rV rV)) (t (a (a oO zY) (a oO oO)) (o XL (o XL (o XL (t (a fH (d qa0 qa0)) (g (g rG rG) (a rG aX)))))))
abbrev qa2:=a hI pR
abbrev qa3:=c qa2 qa2
abbrev XM:=u (l qaY qaY) (k (F 3 (b (f (b qaZ qaZ) (f (p oQ XJ) Hy)) (b XK (b XK XK))) qa1) (f qa1 (b (c qa3 qa3) qaV)))
abbrev XN:=C 12 XM XM
abbrev XO:=f Hy Hy
abbrev qa4:=o (a (a (f pGA (f gW gW)) (c MN MN)) (a XO XO)) pS7
abbrev qa5:=o qa4 qa4
abbrev rW:=c u0 u0
abbrev qa6:=b (my 10 63 57) rW
abbrev qa7:=a (v bT Lf) bK
abbrev qa8:=g LF LF
abbrev XP:=f g9 g9
abbrev HC:=a XP XP
abbrev qa9:=a FB FB
abbrev qbA:=u (b qa6 qa6) (t (d (j (g tR (a qa7 mZ)) qa8) (a p88 (a HC HC))) (d (j (g N8 pqB) (e (g cV cV) (a qa9 qa9))) (a (b pH pH) (a (a EG p5R) EF))))
abbrev XQ:=b (c (g qaD pVH) (a b6 dF)) (a XB (a qF sM))
abbrev qbB:=f aH dA
abbrev qbC:=a gW gW
abbrev qbD:=a qbC qbC
abbrev qbE:=u (t XQ (a (k (d s2 s2) (d (a (a (f kX oY) kR) A1) (a sK sK))) pzP)) (t XQ (x (a (a (b (mz 6 30 3) (my 6 30 15)) (a (p aX (f qbB qbB)) CJ)) (a qbD qbD)) XQ))
abbrev qbF:=D 24 (A 12 (D 6 qa5 qa5) (C 6 qbA qbA)) (C 12 qbE qbE)
abbrev qbG:=B 48 qbF qbF
abbrev qbH:=c bP bP
abbrev qbI:=f pkF XO
abbrev qbJ:=my 15 48 18
abbrev qbK:=f dK dK
abbrev qbL:=f jT (c jS (f qbK uD))
abbrev qbM:=f qbL qbL
abbrev qbN:=a fI Mi
abbrev qbO:=f jT PD
abbrev qbP:=a (f p6S (c qbN qbN)) (f qbO qbO)
abbrev XR:=d v2 L3
abbrev qbQ:=a (b pVX MS) p0M
abbrev qbR:=z (f (d XR XR) (d XR pxS)) (q qbQ qbQ)
abbrev qbS:=C 24 (C 12 (F 6 (b (m (a (f (c (e UW bP) (e d9 (a BO QZ))) (c qbH qbH)) (b (mz 15 24 5) (my 15 24 8))) (g qbI qbI)) (c (b qbJ qbJ) (a qbM qbM))) (B 4 (C 1 qbP qbP) (j qbR qbR))) XM) XN
abbrev qbT:=D 186 (C 96 (C 48 (C 27 (A 9 qaC qaC) (C 18 (B 4 (m (c (c (g qaD zF) (d (my 2 126 117) Xz)) (c Xa Xa)) (m (a m4 m4) (e (g XA XA) (d Xz Xz)))) (j qaF qaF)) (A 9 (F 6 (l qaG (c (c (d qaH (a E4 (a a8 pUJ))) (d qaJ qaJ)) qaN)) qaW) (F 6 (l qaG (c (e qaH (b XG (b XG XG))) qaN)) qaW)))) (A 24 XN XN)) qbG) (C 96 (A 45 qbS qbS) qbG)
abbrev qbU:=w K9 lM
abbrev qbV:=t (b Cp Cp) (t Cp (j (T 1 l1 qbU) (T 1 xA xA)))
abbrev qbW:=b Et Et
abbrev zZ:=mz 5 39 2
abbrev XS:=b Ug (e zZ (e zZ (e zZ (d zZ (b zZ (d x4 Fx))))))
abbrev XT:=l (c (d qbV qbW) XS) (c (d (o wP qbV) qbW) XS)
abbrev XU:=e cG uO
abbrev qbX:=b (p c2 (v aA XU)) S5
abbrev XV:=n jR jQ
abbrev HD:=c XV XV
abbrev qbY:=b pyC (a (a (b iR iR) HD) (c e6 e6))
abbrev qbZ:=A 11 (A 6 XT XT) (A 5 XT (m (k (f pHZ qbX) (f (F 3 T3 pBL) qbX)) (q qbY qbY)))
abbrev qb0:=C 23 qbZ qbZ
abbrev qb1:=a aB qA
abbrev qb2:=g (j DR (g GF GF)) pPV
abbrev qb3:=a GF eX
abbrev qb4:=a O0 xW
abbrev qb5:=L 2 p5 (n (m bY (E 2 aT pn3)) R0)
abbrev XW:=j Er (j gR qb5)
abbrev qb6:=v pW6 (r L7 L7)
abbrev XX:=a qb6 gR
abbrev qb7:=g XW (a XX (a gR gR))
abbrev qb8:=u (d (E 6 (a qb1 p4D) (k qb2 (g (g UD qb3) UE))) (a qb4 qb4)) (k qb7 qb7)
abbrev z0:=g b4 Hq
abbrev XY:=a rR gN
abbrev HF:=a XY XY
abbrev XZ:=mz 5 19 3
abbrev X0:=b XZ XZ
abbrev z1:=b XZ X0
abbrev qb9:=e pr4 (a z1 (a PA PA))
abbrev qcA:=a qb9 qb9
abbrev qcB:=e aC aB
abbrev qcC:=d uW (d jN jN)
abbrev qcD:=j (b wS (b wS (c aB (e aC (e gY qcB))))) (j Dp (z oN (m kS (g qcC qcC))))
abbrev z2:=g iS p5P
abbrev z3:=c bD bD
abbrev qcE:=E 1 fP c3
abbrev qcF:=g n8 pWB
abbrev qcG:=a rA eY
abbrev qcH:=k (D 2 (w (a z2 z3) (a (a (a (n qcE Bc) psX) Dm) (a Dm Dm))) (g qcF qcF)) (d (j (g PG NE) ptG) (b qcG qcG))
abbrev qcI:=a pxH wF
abbrev qcJ:=c gP gP
abbrev qcK:=c qcJ qcJ
abbrev z4:=c iN iN
abbrev qcL:=a f6 Va
abbrev z5:=a y0 qcL
abbrev X1:=e vJ qX
abbrev qcM:=a X1 X1
abbrev qcN:=e pL4 (b (c k2 k2) (a (e z4 z5) qcM))
abbrev HG:=c eP eP
abbrev HH:=b qD qD
abbrev qcO:=d (a Gl iV) HH
abbrev qcP:=g pC pC
abbrev qcQ:=D 2 FL qcP
abbrev X2:=r D7 D7
abbrev HI:=e gK e7
abbrev qcR:=b (c (e S6 gL) HI) (b yA yA)
abbrev qcS:=A 5 (m (b (c (b (k c7 puA) Sq) qcI) (b qcK qcK)) (w qcN qcN)) (m (b (c (t HG (T 2 (y qcO bF) (T 2 bF qcQ))) (a (a pzG X1) qcM)) (a (f (f t4 t4) zL) (f (c (a X2 X2) RN) zL))) (w qcR qcR))
abbrev qcT:=a pQ6 (d (a vQ (a eR c8)) (d GP NS))
abbrev X3:=Z 20 0 0 (U (V (U (b rE rE)))) rF
abbrev X4:=y rF rF
abbrev HJ:=a X3 X4
abbrev qcU:=d s8 s8
abbrev fA:=mz 6 6 5
abbrev X5:=b fA fA
abbrev qcV:=p (F 1 B1 B1) (W 0 fA X5)
abbrev qcW:=j (e (my 5 19 17) HJ) (j qcU (C 2 Hh qcV))
abbrev qcX:=b p42 p43
abbrev qcY:=d qcX qcX
abbrev qcZ:=n (b x8 pAX) (W 0 fA (b X5 X5))
abbrev X6:=d wE wE
abbrev HK:=f pqQ fJ
abbrev HL:=f FH FH
abbrev X7:=a rA rA
abbrev qc0:=d (b (E 2 qY (w qY qY)) X7) (b X7 X7)
abbrev qc1:=u (x (D 4 (a qcT qcT) (j qcW (j qcY (g qcZ qcZ)))) (g (g (a qb6 X6) R1) (g pGD (a (e HK (d HL HL)) X6)))) (x qc0 qc0)
abbrev qc2:=my 19 24 11
abbrev qc3:=f Go Go
abbrev qc4:=g (m (c rA rA) pMJ) (F 1 (b qc2 qc2) (f (f (f (f (e uU sT) m8) uI) OU) (f qc3 qc3)))
abbrev qc5:=f oN oN
abbrev qc6:=z (f (f (e (p De (b wL FB)) wC) (e pR (c O6 O6))) Dp) (z qc5 (m pGG (j uT (C 1 Gf Gf))))
abbrev qc7:=u (o qc4 qc4) (k qc6 qc6)
abbrev qc8:=C 12 qc7 qc7
abbrev qc9:=C 24 qc8 qc8
abbrev qdA:=C 48 qc9 qc9
abbrev qdB:=a dN a1
abbrev X8:=b (my 4 20 20) (mz 4 20 4)
abbrev qdC:=a Gl u6
abbrev qdD:=a g9 g9
abbrev qdE:=a qdD eW
abbrev qdF:=a (a qdE g0) (a bO g0)
abbrev qdG:=my 2 78 63
abbrev qdH:=e qdG (a Q0 Q0)
abbrev X9:=d (d (g (a (a (q qdB qdB) gI) X8) (a (a qdC gI) X8)) qdF) (b qdH qdH)
abbrev Ya:=x X9 X9
abbrev qdI:=B 12 (u (x p0H X9) Ya) (u Ya Ya)
abbrev Yb:=C 24 qdI qdI
abbrev HN:=a q0 (a i3 i3)
abbrev qdJ:=c (d (j (g Uh iO) Ps) HN) FM
abbrev qdK:=a pD vJ
abbrev HO:=g iS qdK
abbrev HQ:=d f7 f7
abbrev qdL:=a (d HQ HQ) Pt
abbrev qdM:=my 11 12 6
abbrev qdN:=f (f sY sY) (b qdM qdM)
abbrev qdO:=p cS rD
abbrev qdP:=a rD qdO
abbrev qdQ:=a HK f5
abbrev qdR:=g c7 qdQ
abbrev qdS:=j (F 3 (f qdN qdN) (F 1 (z MF (m kP (c (w vP vP) kH))) (c (a (p Sc QY) BP) qdP))) (m NT (q qdR qdR))
abbrev qdT:=f pB pB
abbrev qdU:=a qdT qdT
abbrev qdV:=my 21 24 12
abbrev qdW:=f (c qdU qdU) (b qdV qdV)
abbrev qdX:=a qdW qdW
abbrev qdY:=f t0 t0
abbrev qdZ:=b qdY qdY
abbrev qd0:=d UM UM
abbrev qd1:=a (a BU BU) (d qd0 qd0)
abbrev qd2:=c qd1 qd1
abbrev qd3:=a j6 j6
abbrev Yc:=my 2 24 12
abbrev qd4:=a (d Yc Yc) rP
abbrev qd5:=d qd4 qd4
abbrev qd6:=my 3 48 37
abbrev qd7:=a qL jN
abbrev Yd:=a p6K pn5
abbrev qd8:=c rP rP
abbrev qd9:=c qd8 qd8
abbrev qeA:=c Yd (b (c qd9 qd9) (f zU zU))
abbrev qeB:=c (l (b (e (my 2 48 24) (a qd3 qd3)) (b XD XD)) (l (d qd5 qd5) (e (x qd6 (o qd6 (g (g qd7 qd7) (a (e vP QP) a8)))) (a Yd Yd)))) (a qeA qeA)
abbrev Ye:=a qcO eW
abbrev qeC:=n k0 oT
abbrev Yf:=j Ye (j bF (g qeC qeC))
abbrev Yg:=a c7 pLU
abbrev qeD:=c (x z3 Yf) (b Yg Yg)
abbrev qeE:=E 1 BD j0
abbrev Yh:=d qO qO
abbrev qeF:=b HB HB
abbrev qeG:=p i9 qeF
abbrev qeH:=d iF i3
abbrev qeI:=o (l qeD qeD) (z (f (f (e (a (C 1 (my 4 5 3) qeE) Yh) (b qeG qeG)) (f qeH qeH)) (c l7 l7)) (z qc5 (m (a TY TY) p27)))
abbrev qeJ:=D 93 (C 48 Yb Yb) (C 45 Yb (C 24 (b (B 10 (B 5 (k qdJ qdJ) (m (d (d (g pJR kY) (a lB lB)) (a yH yH)) (d (g HO HO) (a qdL qdL)))) (C 5 qdS qdS)) (c (b qdX qdX) (c (a (a (p wC (f wC wC)) qdZ) (a (f (f k3 k3) (b t0 t0)) qdZ)) (a qd2 qd2)))) (F 18 (o qeB qeB) (F 9 qeI qeI))))
abbrev rxJ:=F 1503 (C 768 p94 p94) (F 753 (F 375 qbT qbT) (B 378 (D 192 (D 91 (C 46 qb0 qb0) (D 46 (D 21 (C 12 qb8 qb8) (D 14 (C 4 (c (d (o (my 3 156 140) (g (g z0 z0) Oj)) (a HF HF)) (a qcA qcA)) (j qcD qcD)) (D 7 qcH qcH))) (C 26 (A 10 qcS qcS) (A 13 qc1 qc1)))) (A 96 qdA qdA)) (A 189 qeJ qeJ)))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma rxK:M 1 28 3 0 28 0 0 1 0 48 0:=P rfl
abbrev HR:=a eN eN
abbrev qeK:=a x2 Qr
abbrev qeL:=f Ss Ss
abbrev qeM:=f fC fC
abbrev Yi:=p qJ (p eN qeM)
abbrev qeN:=b (my 7 19 11) Yi
abbrev Yj:=c qeN qeN
abbrev qeO:=d tP eN
abbrev qeP:=b Cm fC
abbrev Yk:=a qeP qeP
abbrev qeQ:=g Yj (f (c (e (E 1 (my 2 14 9) (y (y mY bI) kL)) (a qeO qeO)) Yk) (c Yk Yk))
abbrev Yl:=q qeQ qeQ
abbrev qeR:=a Wl d0
abbrev Ym:=a mG mG
abbrev qeS:=a qeR Ym
abbrev qeT:=my 3 155 114
abbrev qeU:=m qeS (D 2 (b qeT qeT) (E 2 (my 2 155 92) (g OC Gn)))
abbrev HS:=mz 7 19 4
abbrev qeV:=e dU (c kB (c kB kB))
abbrev HT:=b HS qeV
abbrev qeW:=mz 5 20 1
abbrev Yn:=my 7 77 46
abbrev qeX:=mz 4 38 2
abbrev Yo:=a xF (p eN Ma)
abbrev Yp:=p eN XJ
abbrev qeY:=a (c aJ (b qeX qeX)) (a Yo (a Yp Yp))
abbrev HU:=mz 7 9 2
abbrev qeZ:=b HU HU
abbrev Yq:=b HU qeZ
abbrev qe0:=a Yq Sl
abbrev HV:=my 5 7 2
abbrev z6:=b HV HV
abbrev qe1:=b HV z6
abbrev qe2:=f qe1 qe1
abbrev qe3:=g (c qe0 qe0) (f (c (g f9 FZ) (a Bx Bx)) (f qe2 qe2))
abbrev qe4:=mz 14 19 7
abbrev Yr:=b qe4 qe4
abbrev Ys:=f bK bK
abbrev qe5:=e dM Ys
abbrev Yt:=f qe5 qe5
abbrev qe6:=g Yr (c Ph (a Yt Yt))
abbrev qe7:=g qe6 qe6
abbrev qe8:=A 4 (m (e (g d4 xX) (d Px Px)) (e (g OC QQ) py1)) (j qe7 qe7)
abbrev qe9:=my 4 9 1
abbrev HW:=my 4 20 5
abbrev qfA:=b HW HW
abbrev qfB:=a mB CG
abbrev qfC:=g (c vH (e o8 psJ)) (c (c o5 (a (a (b qe9 qe9) zW) qfA)) (a Yo qfB))
abbrev qfD:=a vF vJ
abbrev qfE:=g uG qfD
abbrev qfF:=my 4 39 10
abbrev qfG:=q p3J (c qfE (b qfF qfF))
abbrev qfH:=my 4 9 2
abbrev qfI:=a (b qfH qfH) zW
abbrev qfJ:=c cM cM
abbrev qfK:=my 7 20 5
abbrev qfL:=a TI qfB
abbrev qfM:=k (q qfC qfC) (g (q qfG qfG) (c (g (c uH (c qfI qfI)) (c (e zI (e Pc qfJ)) (b qfK qfK))) (c qfL qfL)))
abbrev Yu:=a F6 aC
abbrev qfN:=g iN zI
abbrev HX:=a dW b4
abbrev rX:=g eF Hq
abbrev qfO:=my 2 77 22
abbrev qfP:=my 2 39 12
abbrev qfQ:=d qfP qfP
abbrev Yv:=a (d qfO qfO) (a R6 qfQ)
abbrev qfR:=a (a BM a4) wI
abbrev Yw:=a qfR qfR
abbrev qfS:=a nZ (a HA HA)
abbrev qfT:=a Yw qfS
abbrev qfU:=a (a d1 h0) x1
abbrev qfV:=a uH uJ
abbrev qfW:=e (my 2 155 130) (a Ff (a qfV qfV))
abbrev qfX:=b (c (B 5 (a mC Yu) (l (g (g p55 TD) (a qfN aC)) (j (g HX v4) (g rX rX)))) (e Yv (e Yv (a qfT (a qfU qfU))))) (c qfW qfW)
abbrev qfY:=my 2 77 56
abbrev qfZ:=a gH EP
abbrev qf0:=e qfY qfZ
abbrev qf1:=e pz8 (c P4 P4)
abbrev Yx:=mz 6 78 3
abbrev qf2:=e zI cM
abbrev qf3:=g uG qf2
abbrev qf4:=d fW fW
abbrev qf5:=d Tw Db
abbrev qf6:=k (m (a (e qfY (c qf0 qf0)) (a qf1 qf1)) (E 2 (my 2 155 118) (E 2 (a qfZ zN) (w zM zM)))) (l (a (b Yx (my 6 78 39)) (a (a (e Q8 (a W7 W7)) (b Dl prV)) (b (mz 6 40 3) (my 6 40 20)))) (c (g (g qf3 qf3) (a (g qf4 qfD) (d NU NU))) (a (Y 39 0 0 zN (U qf5)) (e pIJ qb1))))
abbrev qf7:=C 5 qf6 qf6
abbrev qf8:=a mB mB
abbrev qf9:=e aC qcB
abbrev qgA:=a (a (a iZ qdO) qf8) qf9
abbrev Yy:=c Da (e aI (c Da Da))
abbrev qgB:=a (c qgA qgA) Yy
abbrev qgC:=my 2 77 64
abbrev qgD:=d dX dX
abbrev Yz:=g (a qgD qgD) (g HQ (a pU vJ))
abbrev qgE:=a fL fL
abbrev qgF:=a gE (e pHL (T 0 bN qgE))
abbrev z7:=g dX v6
abbrev qgG:=w z7 z7
abbrev HY:=g dX u9
abbrev qgH:=d Yu Yu
abbrev qgI:=C 6 qgB (k (m (E 1 qgC (E 1 qgC Yz)) (q Yz Yz)) (l (a (c qgF qgF) pIQ) (c (g qgG (d HY aC)) qgH)))
abbrev qgJ:=k eK pt9
abbrev HZ:=d aN aN
abbrev qgK:=mz 8 19 4
abbrev qgL:=q (g c7 Ph) (g (b qgK qgK) (e v6 (a Ch Ch)))
abbrev qgM:=b (A 4 (c (k (a Yi Yi) (c qgJ HZ)) qeY) (j qgL qgL)) qgB
abbrev mL:=my 4 7 3
abbrev YA:=v pm3 kT
abbrev qgN:=mz 7 10 4
abbrev YB:=b qgN qgN
abbrev YC:=b YB YB
abbrev qgO:=mz 7 20 4
abbrev qgP:=b qgO qgO
abbrev qgQ:=mz 7 40 4
abbrev qgR:=b qgQ qgQ
abbrev qgS:=mz 7 18 4
abbrev qgT:=b qgS qgS
abbrev qgU:=mz 7 9 4
abbrev qgV:=b qgU qgU
abbrev mM:=mz 7 39 4
abbrev YD:=b mM mM
abbrev qgW:=b YD YD
abbrev qgX:=k (a (a (a (v mL YA) YC) (b qgP qgP)) (b qgR qgR)) (a (k (b qgT qgT) (k (b qgV qgV) (d RQ (a pF pF)))) qgW)
abbrev qgY:=l qgX qgX
abbrev qgZ:=g Oz qb3
abbrev qg0:=p bK f8
abbrev YE:=d gY aC
abbrev qg1:=a (a (a qg0 Nd) (a yX Nd)) YE
abbrev qg2:=my 2 78 52
abbrev YF:=y bB bB
abbrev qg3:=a Np (a YF YF)
abbrev YG:=d qg2 qg3
abbrev qg4:=d (j (g (a UD pQS) UE) (g qgZ qgZ)) (a (d qg1 qg1) (d (e qg2 YG) Gd))
abbrev qg5:=B 4 qg4 qg4
abbrev H0:=a dI a8
abbrev z8:=a Uy H0
abbrev YH:=a iT (a aC vA)
abbrev H1:=d YH YH
abbrev qg6:=c (e pO HZ) (c HZ HZ)
abbrev qg7:=g qg6 qg6
abbrev qg8:=A 4 (c (c (j (g z8 DM) pvU) H1) (a (e d4 (e d4 bQ)) (a (a MH qf8) qf9))) (j qg7 qg7)
abbrev YI:=a pO aN
abbrev YJ:=mz 7 19 3
abbrev qg9:=b YJ YJ
abbrev qhA:=b qg9 qg9
abbrev qhB:=mz 7 10 3
abbrev qhC:=b qhB qhB
abbrev qhD:=g qhA (a (n (n c3 pH5) (X 7 0 0 EL (V EL))) (b qhC qhC))
abbrev qhE:=g qhD qhD
abbrev qhF:=a gC tT
abbrev qhG:=a qhF aB
abbrev YK:=a q2 aB
abbrev qhH:=j (g bQ qhG) (g YK YK)
abbrev qhI:=c qhH (a H1 (d R8 R8))
abbrev qhJ:=B 13 (C 7 qg8 qg8) (u (A 4 (d (j (g (a tU tU) (g Nh (a (a (d c4 a4) Ni) pr0))) (C 2 (my 4 78 69) (q YI YI))) (d H1 H1)) (j qhE qhE)) (o qhI qhI))
abbrev z9:=A 54 (A 28 (C 14 (u qgI qgI) (B 7 qgM qgM)) (C 16 (u qgY qgY) (B 8 qg5 qg5))) (C 27 qhJ qhJ)
abbrev qhK:=a FO lI
abbrev YL:=w qhK qhK
abbrev YM:=B 4 (E 2 (a lI (a OD aI)) YL) (m YL YL)
abbrev qhL:=g R5 eZ
abbrev qhM:=j qhL Om
abbrev rY:=a aC aC
abbrev YN:=c rY rY
abbrev qhN:=c qhM (a (c d5 d5) YN)
abbrev qhO:=my 7 310 107
abbrev qhP:=C 12 (C 6 YM YM) (C 6 YM (c (k qhN qhN) (b qhO qhO)))
abbrev qhQ:=b (my 6 9 6) (mz 6 9 4)
abbrev qhR:=a Eg qhQ
abbrev qhS:=a fF (b (mz 4 12 3) p31)
abbrev qhT:=b qhS qhS
abbrev H2:=my 4 8 4
abbrev qhU:=b H2 H2
abbrev qhV:=f x9 (f (d qhU qhU) (r qC qC))
abbrev qhW:=c (q (a Uy o0) (E 1 (my 2 38 32) (a (E 1 Ln (T 1 dT DS)) gE))) (a (a rD rD) qdP)
abbrev qhX:=C 2 (a (c (b Pk qhR) (d qhT qhT)) (f qhV qhV)) (C 1 qhW qhW)
abbrev H3:=a CS CS
abbrev qhY:=a (b gZ gZ) (a H3 kU)
abbrev qhZ:=m (d lC qhY) (D 2 lC (D 2 q7 qgG))
abbrev H4:=t bR pAK
abbrev qh0:=t lV H4
abbrev H5:=e FU (a B6 uJ)
abbrev qh1:=b H5 H5
abbrev qh2:=mz 7 10 5
abbrev YO:=b qh2 qh2
abbrev qh3:=f YO mB
abbrev qh4:=c (a (a (b D2 D2) Mo) pL7) pv9
abbrev qh5:=a (a iR iR) (a iR (b WD (mz 8 12 6)))
abbrev qh6:=b (e rX (a (c rT rT) (c gN gN))) (b qh5 qh5)
abbrev H6:=p c4 bM
abbrev YP:=mz 7 7 4
abbrev qh7:=b YP YP
abbrev qh8:=f uS uS
abbrev Aa:=f tK Ni
abbrev qh9:=c (a (r jY Nt) (d H2 (a Qm Qm))) (b (my 6 14 9) (a Aa Aa))
abbrev qiA:=my 4 14 5
abbrev qiB:=f (c (b qiA qiA) pXF) (f cJ (e bB po0))
abbrev qiC:=b qiB qiB
abbrev qiD:=my 5 8 2
abbrev rZ:=my 2 14 7
abbrev YQ:=a fC fC
abbrev qiE:=d Un Un
abbrev qiF:=d (b (f (e m5 (b qiD qiD)) Ma) (e rZ (f iZ iZ))) (e (e rZ YQ) (y qiE qiE))
abbrev qiG:=F 1 qiF qiF
abbrev qiH:=a l2 aI
abbrev qiI:=w qiH qiH
abbrev Ab:=my 2 39 26
abbrev qiJ:=e Ab (b (my 6 39 26) (mz 6 39 4))
abbrev H7:=my 3 39 26
abbrev qiK:=b H7 x3
abbrev qiL:=e Ab (e Ab qiK)
abbrev qiM:=c (a qiJ qiJ) (e qg3 (a qiL qiL))
abbrev YR:=a a7 dT
abbrev qiN:=a iV iV
abbrev qiO:=mz 5 10 2
abbrev qiP:=l (a (c aB aB) Yg) (j (g (e YR (a c0 (e iI v2))) (a (c (a D0 aX) qiN) (c aA (b qiO qiO)))) (m S8 (D 2 (a aW aW) (g pE pE))))
abbrev qiQ:=my 2 7 6
abbrev qiR:=f (O 1 aY k1) Aa
abbrev YS:=a j8 pq0
abbrev qiS:=d (j (a (b YP (e qiQ (n aT qbK))) (f Aa Aa)) (g qiR qiR)) (a (b YJ qhA) (d (b (my 5 20 13) YS) (b YS YS)))
abbrev YT:=mz 7 9 3
abbrev YU:=b YT YT
abbrev YV:=b YU YU
abbrev YW:=my 4 10 4
abbrev qiT:=b YW YW
abbrev H8:=n bG EL
abbrev qiU:=a oQ oQ
abbrev qiV:=c YQ YQ
abbrev qiW:=f Me (e bB uB)
abbrev qiX:=a kU kU
abbrev H9:=a Ep yT
abbrev YX:=b (j (F 1 (f YV YV) (b (f (c uY qiT) (p kL H8)) (c qiU (e rZ (a t6 t6))))) (C 2 (f qiV qiV) (F 1 qiW qiW))) (c (d Fv Fv) (e (a (a (d lR lR) kU) qiX) H9))
abbrev qiY:=my 2 7 0
abbrev qiZ:=a cS (d qiY qiY)
abbrev qi0:=b (mz 4 14 3) (c qiZ qiZ)
abbrev YY:=my 11 14 7
abbrev qi1:=f (c qi0 qi0) (b YY (b YY YY))
abbrev qi2:=f qi1 qi1
abbrev qi3:=my 4 14 7
abbrev qi4:=b qi3 qi3
abbrev YZ:=a (e (g aU (e nU (b P8 P8))) (d qi4 qi4)) (p p20 (e V1 (r e8 e8)))
abbrev qi5:=d (w u4 u4) p1
abbrev qi6:=p (d sS sS) bJ
abbrev qi7:=f qi6 qi6
abbrev Y0:=p A3 (b (my 4 7 7) (mz 4 7 4))
abbrev qi8:=f (n (n dN f8) (b qi7 qi7)) (e Y0 (b zP (e (my 2 10 9) (a KC KC))))
abbrev qi9:=C 7 (f qi2 qi2) (F 4 (m YZ (q YZ YZ)) (z (z (f YC YC) (z (f Kv Kv) qi5)) (F 1 qi8 qi8)))
abbrev Ia:=my 19 28 15
abbrev qjA:=b Ia (b Ia Ia)
abbrev qjB:=mz 4 14 2
abbrev qjC:=H 3 aF tN
abbrev Y1:=my 7 28 13
abbrev qjD:=b Y1 Y1
abbrev Y2:=b Y1 (b qjD qjD)
abbrev Ac:=my 7 14 3
abbrev qjE:=my 2 10 1
abbrev Ib:=b Ac (p ppW (e (d qjE qjE) (b (mz 5 10 1) (my 5 10 2))))
abbrev qjF:=b Ac (b Ac Ac)
abbrev Ic:=mz 7 7 5
abbrev qjG:=b Ic Ic
abbrev qjH:=a (d HU (b Yq Yq)) (r (b Ic (b qjG qjG)) (b Ic (e (my 4 7 6) (n kK (r uK uK)))))
abbrev Y3:=f (f (d Ib (b Ib Ib)) (e Ib (d Ac (b qjF qjF)))) (d qjH qjH)
abbrev Ie:=b PI aV
abbrev Y4:=z Ie (w pJ pJ)
abbrev qjI:=W 0 yQ rE
abbrev Y5:=a (a oO (n eR qjI)) (a (e m3 yC) (v eR (W 0 hD sJ)))
abbrev qjJ:=my 10 14 7
abbrev qjK:=a (f (b MG MG) mB) (b qjJ qjJ)
abbrev qjL:=c qjK qjK
abbrev If:=F 7 Y3 (b (c (c (k (j Y4 Y4) (g Y4 (n pJ lL))) Y5) (c Y5 Y5)) (b qjL qjL))
abbrev Ad:=A 7 If If
abbrev Ae:=A 56 (A 21 (A 14 (A 7 qi9 (F 7 (b Ia (b qjA qjA)) (c (d (a (C 7 (c cZ (b qjB qjB)) (a (E 4 (x prG qjC) (D 2 Sv Sv)) (b uR (f Hv z6)))) (a ME ME)) Y2) (d Y2 Y2)))) Ad) (A 14 (A 7 (f Y3 Y3) If) Ad)) (A 28 (A 14 (A 7 qi9 If) Ad) (A 14 Ad Ad))
abbrev Ig:=b YO YO
abbrev qjM:=f Ig Ig
abbrev qjN:=f (f (e qdC wN) (c wN wN)) qjM
abbrev qjO:=n k0 (Z 10 0 0 (U (V (U bC))) (V (U bC)))
abbrev qjP:=a p1 p1
abbrev Y6:=a rI qjP
abbrev qjQ:=l FM (d (j yU (j eW (g qjO qjO))) Y6)
abbrev Y7:=n g9 (d u8 jF)
abbrev qjR:=mz 7 11 5
abbrev qjS:=b qjR qjR
abbrev Ih:=b qjS qjS
abbrev qjT:=f (c Y7 Y7) (f Ih Ih)
abbrev qjU:=e (mr 4 14) Y7
abbrev qjV:=j qjQ (j qjT (z qjM (q qjU qjU)))
abbrev qjW:=A 5 (k (g qjN qjN) qjQ) qjV
abbrev Y8:=mz 7 9 5
abbrev qjX:=b Y8 Y8
abbrev qjY:=b qjX qjX
abbrev Y9:=f e8 e8
abbrev mN:=a rI xV
abbrev Za:=mz 7 19 5
abbrev Zb:=b Za Za
abbrev Ii:=b Zb Zb
abbrev Zc:=my 5 7 5
abbrev Zd:=b Zc Zc
abbrev qjZ:=b Zd Zd
abbrev Ze:=q iG iG
abbrev qj0:=a wN qX
abbrev Ij:=a qj0 yT
abbrev qj1:=j (k (c Ii Ii) (F 1 (m (a qjZ qjZ) (E 2 (my 4 14 4) (a po9 p87))) (f (e pD gF) (c gF gF)))) (c (d Ze Ij) (d Ij Ij))
abbrev qj2:=g iS No
abbrev qj3:=a lH bD
abbrev jG:=a qj3 aI
abbrev Ik:=c jG jG
abbrev Zf:=b fF fF
abbrev qj4:=a (n Bb Zf) mE
abbrev Zg:=d Gd Gd
abbrev qj5:=g aJ qhF
abbrev qj6:=O 1 nL B0
abbrev qj7:=a (n qj6 g1) yB
abbrev qj8:=g xZ xZ
abbrev qj9:=b T7 T7
abbrev qkA:=a e6 e6
abbrev qkB:=a Rg FT
abbrev qkC:=my 2 77 6
abbrev qkD:=g (d (a (d qkC qkC) qZ) jG) (a Sd Se)
abbrev qkE:=j (j (a (a (a qkB qkB) RF) xY) (j pGV (C 2 (c qZ qZ) qj8))) (w qkD qkD)
abbrev Af:=D 267 (C 105 Ae Ae) (C 162 Ae (C 105 (B 18 (A 20 (A 9 qjW (A 5 (j (j qjT (z (f qjY qjY) (f (e pyV (a e8 e8)) (f Y9 Y9)))) (c (d (q xP xP) mN) (d mN mN))) qj1)) (A 10 qjW (A 5 qj1 qjV))) (B 8 (A 5 (D 4 (a (g FS (a qj2 z3)) Ik) (k (a (g (d TB TB) (a qj4 e6)) Zg) (o pEU (d (j qj5 (g kY kY)) (a bQ iC))))) (k (w (g FS (c l2 aI)) (a (g (a (d v3 v3) e6) (a qj7 e6)) Zg)) (d (g qj8 pIC) (a Zg (a (a (a jQ yB) qj9) qkA))))) (D 4 qkE qkE))) Ae))
abbrev ryF:=K 477 (K 205 (K 108 (K 40 (I 14 (I 7 (I 4 (I 2 (i (i (i (i (I 1 rxK (N (V (ml 3 28 1 27 0 1)))) (N (V (a HR HR)))) (N (V (U (a qeK qeK))))) (N (V (U (a qeL qeL))))) (N (V (U (f Yj Yj))))) (N (U (V (U Yl))))) (N (U (V (U (j Yl Yl)))))) (N (U (V (U (l (m qeU qeU) (j (c (g (a HT HT) (g HT (e (a uY a9) (b (my 5 20 4) (b qeW qeW))))) (b Yn qeY)) (g qe3 qe3)))))))) (N (U (V (U (C 14 (my 28 311 186) (B 7 qe8 qe8))))))) (N (U (V (U (A 20 (A 10 (C 5 qfM qfM) (B 5 qfX qfX)) (B 10 qf7 qf7))))))) (N (U (V (U z9))))) (N (U (V (U (C 108 (A 49 (B 24 qhP qhP) (A 26 (A 12 (A 7 (m qhX qhX) (l (C 2 qhZ qhZ) (b (b (c qh0 (e lV (c Ge Ge))) (c H5 H5)) (c qh1 qh1)))) (A 7 (m (b (k (b Yr Yr) (b (l (a pJE MX) (g (q k8 k8) (e c9 Ch))) (f qh3 qh3))) (b qh4 qh4)) (w qh6 qh6)) (F 4 (b (m (a (f (n H6 (b qh7 qh7)) (b uS uS)) (b qh8 qh8)) (g qh9 qh9)) (f qiC qiC)) (z qiG qiG)))) (B 13 (C 6 (b (B 4 (t (a OG mD) (g (g DT DT) (d SD aI))) (m qiI qiI)) (a Yy Yy)) (C 6 (a qiM qiM) (k qiP qiP))) (A 6 (k (D 2 qiS qiS) YX) (k YX YX))))) z9)))))) (N (U (V Af)))
abbrev Zh:=b pGB RY
abbrev Zi:=a Zh (a UO UO)
abbrev qkF:=g HK HK
abbrev Il:=a HL HL
abbrev qkG:=g (j GR (b qkF Il)) Zi
abbrev qkH:=mr 5 6
abbrev qkI:=k (g (a (a (r (b qkH zY) rH) (n zY pRD)) GR) Zi) qkG
abbrev Zj:=b gS (b gS gS)
abbrev qkJ:=d qkH rH
abbrev qkK:=b OZ (d gN gN)
abbrev qkL:=g (a (j (b wU Zj) (F 1 qkJ qkJ)) qkK) (a Zh qkK)
abbrev qkM:=A 11 (A 5 (k (g (a Zh GR) Zi) qkG) qkI) (A 6 qkI (k qkL qkL))
abbrev Im:=a rX xD
abbrev Ag:=a g6 rS
abbrev Zk:=a (a E6 rS) d3
abbrev Zl:=g kJ zI
abbrev qkN:=a Zl aC
abbrev Zm:=g pK (a qkN rY)
abbrev qkO:=a (a pT pT) qcI
abbrev qkP:=a pwL f7
abbrev qkQ:=g f7 o9
abbrev qkR:=g qkP qkQ
abbrev Zn:=D 4 qkO (e (m qkR qkR) (a pyQ Ij))
abbrev qkS:=r pZ pZ
abbrev qkT:=v p4J (r (b D8 D8) (d u7 qkS))
abbrev qkU:=g (b pX (b pX wK)) qkT
abbrev Zo:=g qkU (a qkT WJ)
abbrev Zp:=g qkU (a (r (r (e oD Mr) p4) zO) WJ)
abbrev qkV:=e pPM H9
abbrev Io:=q HY HY
abbrev Ah:=a z5 yT
abbrev qkW:=e prZ Y6
abbrev qkX:=j qkW qkW
abbrev qkY:=a Pl xW
abbrev qkZ:=g XX XX
abbrev Zq:=my 5 6 1
abbrev Zr:=b Zq Zq
abbrev Zs:=b Zr Zr
abbrev qk0:=d Zq Zs
abbrev qk1:=f qk0 qk0
abbrev Zt:=j Er (d (C 2 (mz 6 20 5) qkF) (a qk1 qk1))
abbrev Zu:=j UK Zt
abbrev qk2:=A 5 (j qkZ XW) Zu
abbrev Zv:=A 18 (A 9 qk2 (A 5 (j qkZ Zt) Zu)) (A 9 qk2 (A 4 Zu (j XW Zt)))
abbrev qk3:=B 36 Zv Zv
abbrev Zw:=g (a c6 c6) DK
abbrev Ai:=g dC C7
abbrev qk4:=a Ai aB
abbrev Aj:=a iE iE
abbrev qk5:=e (g Zw qk4) (a (a Wo l9) Aj)
abbrev qk6:=a Aj Aj
abbrev qk7:=A 5 (j qk5 qk5) (k (e (g Zw (a o5 aB)) (a (a Uj l9) Aj)) (e (g (g DK DK) qk4) qk6))
abbrev qk8:=B 138 (B 72 (E 39 qkM (E 33 (k (c (g (g (g HX rX) Im) (g e2 Ag)) (a Zk (a (a HX qA) d3))) (m Zm (q Zm Zm))) (A 17 (A 8 (A 4 Zn (j Zo Zp)) (A 4 Zn (j Zp Zp))) (A 9 (A 4 Zn (j Zo Zo)) (d (A 4 (j qkV (e Io Ah)) qkX) (a qkY qkY)))))) qk3) (B 72 (E 45 qkM (E 36 (E 9 (my 3 621 429) qk7) Zv)) qk3)
abbrev Zx:=n fP bC
abbrev qk9:=b cW GQ
abbrev qlA:=n Zx qk9
abbrev qlB:=e vL pF
abbrev Zy:=a qlA (a qlB qlB)
abbrev qlC:=mz 5 6 4
abbrev Zz:=H 1 q1 (b (f Md cD) (b qlC qlC))
abbrev qlD:=a Zz (e j4 bF)
abbrev ZA:=g Zy qlD
abbrev Ip:=g ZA ZA
abbrev qlE:=j (g (e F5 p4S) ZA) Ip
abbrev ZB:=mz 4 77 3
abbrev ZC:=b ZB (b ZB ZB)
abbrev ZD:=A 7 (k qlE qlE) (A 4 (j (d (g zG qfE) ZC) Ip) (j Ip Ip))
abbrev qlF:=B 26 ZD (B 13 ZD ZD)
abbrev Iq:=g lR iO
abbrev Ak:=b tV R4
abbrev ZE:=a Ak Ak
abbrev qlG:=d (g Iq Iq) ZE
abbrev qlH:=mz 5 10 4
abbrev qlI:=b qlH qlH
abbrev qlJ:=g Zz Zz
abbrev qlK:=d Iq Ak
abbrev ZF:=g qlK qlD
abbrev qlL:=j ZF ZF
abbrev qlM:=a (d Ak Ak) (a Em wE)
abbrev Ir:=mz 4 39 3
abbrev Is:=b Ir (b Ir Ir)
abbrev qlN:=d Is Is
abbrev qlO:=b E1 (b E1 E1)
abbrev qlP:=a FI (d qlO qlO)
abbrev qlQ:=a Is Is
abbrev ZG:=j Zy qlJ
abbrev qlR:=f FJ FJ
abbrev qlS:=a qlR qlR
abbrev qlT:=a (v eM X2) (d qlS qlS)
abbrev qlU:=a wD wD
abbrev qlV:=a qlU qlU
abbrev qlW:=mr 4 5
abbrev ZH:=v eX (c qX qX)
abbrev qlX:=a (f (f (n (C 1 qlW qlW) qlA) (n eM pyO)) ZH) (f ZH ZH)
abbrev qlY:=j qlX qlX
abbrev ZI:=A 16 (A 7 (c (A 4 (j qlG (j (a (p q1 qk9) (b qlI (a cW cW))) qlJ)) qlL) (a (d ZC ZC) (a qlM qlN))) (c (A 4 (j (a qlK Zy) ZF) qlL) (a (a (a qlP qlP) qlN) (d qlQ qlQ)))) (A 8 (c (A 4 (j qlG ZG) (j ZG ZG)) (a (a (d ZE ZE) qlM) (a (a qlT qlT) (d qlV qlV)))) (A 4 qlY qlY))
abbrev qlZ:=B 93 (B 39 qlF qlF) (B 62 ZI (B 31 ZI ZI))
abbrev ql0:=B 171 qlZ qlZ
abbrev ZJ:=c (c (w Mz (g iL (E 1 (my 2 16 9) pXA))) pS8) (a ppQ VM)
abbrev ql1:=t aK P9
abbrev ql2:=a (f ql1 (f DO DO)) hW
abbrev ql3:=A 6 (k (F 1 ZJ ZJ) (l (a P2 (f pDI pVZ)) (c (k Vu ql2) (c lC lC)))) (k G2 G2)
abbrev It:=a Ez (a H0 H0)
abbrev ql4:=a bQ It
abbrev Iu:=d bQ bQ
abbrev ql5:=e bQ Iu
abbrev ql6:=t ql4 (k ql5 (t It (d (g (j lP prQ) q2) It)))
abbrev ql7:=l ql6 ql6
abbrev ql8:=d lO lO
abbrev ql9:=c ql8 ql8
abbrev qmA:=f ql9 ql9
abbrev qmB:=c q5 q5
abbrev qmC:=c qmB qmB
abbrev qmD:=c p2R My
abbrev ZK:=c Ov Ov
abbrev ZL:=c ZK ZK
abbrev qmE:=f ZL ZL
abbrev qmF:=F 3 qmE qmD
abbrev qmG:=l (b (my 9 63 51) (a pmF p2G)) ppN
abbrev qmH:=f fU pyD
abbrev qmI:=e pH3 pZR
abbrev qmJ:=l (c (l kN (t h7 (a (a (a (G 3 Lf nK) j3) tF) BI))) (c pP0 jA)) CD
abbrev ZM:=my 3 19 10
abbrev Iv:=d ZM lP
abbrev ZN:=a Iv (b TA iJ)
abbrev qmK:=c ZN zQ
abbrev qmL:=e q2 zQ
abbrev ZO:=q qmL qmL
abbrev qmM:=F 4 (m (c (c ZN ZN) qmK) ZO) (m ZO ZO)
abbrev qmN:=F 6 qmM qmM
abbrev ZP:=a Wo d0
abbrev qmO:=a dY eR
abbrev ZQ:=a (a eU (a qmO qmO)) d0
abbrev ZR:=a ZP ZQ
abbrev Iw:=a (a pPT g3) iE
abbrev qmP:=a c6 dC
abbrev qmQ:=g o5 o5
abbrev qmR:=a E6 aB
abbrev qmS:=a g6 aB
abbrev qmT:=g qmR qmS
abbrev ZS:=g jG (a Gn aI)
abbrev qmU:=t (my 2 311 182) (m ZS (q ZS ZS))
abbrev qmV:=g (a (g d4 l2) jG) (g jG (a pEW aI))
abbrev qmW:=m qmV qmV
abbrev Ix:=B 4 qmW qmW
abbrev Iy:=B 8 Ix Ix
abbrev qmX:=B 16 Iy Iy
abbrev ZT:=my 3 310 177
abbrev qmY:=a kY i4
abbrev qmZ:=g bQ qmY
abbrev ZU:=d (g (g qj5 qmY) qmZ) (a ql4 xE)
abbrev ZV:=l ZU ZU
abbrev ZW:=u ZV ZV
abbrev Iz:=my 2 77 42
abbrev qm0:=my 9 15 6
abbrev ZX:=e f1 TK
abbrev ZY:=p bV Bm
abbrev qm1:=f ZY ZY
abbrev IA:=f ZX qm1
abbrev qm2:=a (f (b qm0 qm0) IA) (f IA IA)
abbrev Al:=c (B 5 jG (k (q Oi Oi) (l aI (g Ze HO)))) (c Ik Ik)
abbrev ZZ:=my 2 77 44
abbrev Z0:=e ZZ d4
abbrev qm3:=f cW cW
abbrev IB:=c bB qm3
abbrev qm4:=my 2 21 12
abbrev qm5:=e qm4 psS
abbrev qm6:=g FS (a z2 (a vI X8))
abbrev Z1:=q qm6 qm6
abbrev Z2:=m Z1 Z1
abbrev qm7:=A 15 (B 10 (B 5 (a (c (e Iz (e Iz e3)) (b (my 11 77 70) (mz 11 77 10))) (a qm2 qm2)) Al) (B 5 Al Al)) (B 8 (B 4 (m (g (e ZZ (c Z0 Z0)) (a (a (a (f p95 z6) IB) (a IB IB)) (a (c Fc (a tJ tJ)) (e qm4 (c qm5 qm5))))) Z1) Z2) (B 4 Z2 Z2))
abbrev Z3:=my 7 31 16
abbrev qm8:=my 6 22 22
abbrev qm9:=mz 6 22 6
abbrev IC:=b qm9 (b qm8 (b qm9 p5E))
abbrev Z4:=mz 7 15 3
abbrev qnA:=b Z4 Z4
abbrev qnB:=b Z4 (b qnA qnA)
abbrev ID:=my 5 7 4
abbrev qnC:=b ID (b ID nS)
abbrev qnD:=e lW ET
abbrev qnE:=l (e Z3 (e Z3 (d Z3 (a (n d8 (r Fa Fa)) (d qm8 IC))))) (k (d qnB qnB) (f (d (b (c EB qiT) YB) (f qnC qnC)) (r qnD qnD)))
abbrev qnF:=my 2 39 21
abbrev qnG:=c gJ gJ
abbrev qnH:=a (f TZ QG) (b (mz 15 21 15) (my 15 21 21))
abbrev qnI:=c Pu Pu
abbrev r0:=c lJ (b (mz 11 19 11) (my 11 19 19))
abbrev qnJ:=b HS HT
abbrev Z5:=b HS HS
abbrev qnK:=z (b r0 (b (mz 16 19 15) (b r0 r0))) (m (d qnJ qnJ) (D 2 (b Z5 Z5) (C 2 Z5 (j YU (c pE1 qiN)))))
abbrev Z6:=y qgE k4
abbrev qnL:=c Z6 Z6
abbrev qnM:=a (f zX zX) (c (b (my 8 21 18) (c qnL qnL)) (a e5 (b (mz 8 12 5) p5W)))
abbrev qnN:=a psU bF
abbrev Z7:=n m0 qdD
abbrev qnO:=c cQ cQ
abbrev Z8:=n wL qnO
abbrev mO:=f WI WI
abbrev Z9:=a Z8 mO
abbrev r1:=c (c (j qnN (j Z7 qcQ)) (b DP DP)) (a Z9 (a mO mO))
abbrev paA:=e rQ (c eU eU)
abbrev paB:=a paA Wm
abbrev IE:=b d6 d6
abbrev qnP:=a (f cQ (b cX cX)) IE
abbrev paC:=a d6 d6
abbrev IF:=b paC paC
abbrev qnQ:=b paB (a qnP IF)
abbrev qnR:=c i1 pY4
abbrev qnS:=mz 9 63 8
abbrev qnT:=w fK fK
abbrev IG:=a CF CF
abbrev qnU:=a IG IG
abbrev paD:=mz 5 15 3
abbrev qnV:=e bS pOX
abbrev paE:=b ID ID
abbrev qnW:=b paE paE
abbrev qnX:=r qnW qnW
abbrev paF:=a qnX qnX
abbrev paG:=b (my 10 16 16) (mz 10 16 10)
abbrev qnY:=m (a (a IA paG) (b (my 10 32 32) (mz 10 32 10))) (q Bk Bk)
abbrev qnZ:=B 7 (B 7 (b qnR (b qnS qnR)) (d (C 7 (my 7 63 33) (a (a (H 7 Fa (G 7 jL (O 7 jL (O 4 (G 3 nL p49) (D 2 qnT qnT))))) (b IG IG)) (b qnU qnU))) (a (a (d (b paD pq1) (b paD (b paD qnV))) paF) (a paF paF)))) (C 4 CD (C 2 qnY qnY))
abbrev paH:=a eA eA
abbrev qn0:=my 5 39 17
abbrev qn1:=C 2 mM (c (j o6 (j paH (a p4E a1))) (b qn0 qn0))
abbrev paI:=mz 7 78 4
abbrev paJ:=b paI paI
abbrev qn2:=c pII (d mD mD)
abbrev paK:=b mM qgW
abbrev qn3:=t FU pxE
abbrev paL:=b mM (b mM (e gK pJP))
abbrev paM:=b Ug XS
abbrev qn4:=c (d (b qn3 YD) paL) paM
abbrev qn5:=d (o mM qn3) paK
abbrev qn6:=k qn5 qn5
abbrev qn7:=B 15 (u (l (d (j qn1 qn1) (b paJ paJ)) (d (o paI qn2) (a paK paK))) (k qn4 qn4)) (u (l qn6 (d (b qn2 paJ) (a paL paL))) (u (a paM paM) qn6))
abbrev hA:=a aJ Sn
abbrev qn8:=a (g aJ kY) hA
abbrev IH:=a (a (a nB aA) aS) Sn
abbrev qn9:=a (a q2 eV) hA
abbrev qoA:=my 2 155 5
abbrev qoB:=my 2 37 0
abbrev qoC:=my 2 20 0
abbrev qoD:=my 2 78 0
abbrev qoE:=my 2 311 6
abbrev qoF:=a (a (d qoA qoA) (a (a (d qoB qoB) (a uL (d qoC qoC))) (d qoD qoD))) (d qoE qoE)
abbrev II:=c (j (a qn8 (a IH hA)) (g qn8 qn9)) (d qoF qoF)
abbrev IJ:=mz 6 9 1
abbrev qoG:=my 6 6 0
abbrev qoH:=p aG (b qoG qoG)
abbrev qoI:=b IJ qoH
abbrev paN:=mz 7 7 1
abbrev qoJ:=W 0 paN (b paN paN)
abbrev paO:=v p05 qoJ
abbrev paP:=a paO paO
abbrev qoK:=a (e (my 3 18 16) (a qoI qoI)) paP
abbrev paQ:=my 3 39 11
abbrev qoL:=d (my 3 18 14) pEI
abbrev qoM:=my 3 21 14
abbrev IK:=a qoL (d Qc (b qoM qoM))
abbrev paR:=a (a qoK (e (d paQ (b paQ paQ)) IK)) (a qoK (a paP paP))
abbrev qoN:=v uF qoJ
abbrev paS:=my 3 9 0
abbrev qoO:=mz 4 18 1
abbrev qoP:=a fU puP
abbrev paT:=d qoP qoP
abbrev qoQ:=b qoO paT
abbrev qoR:=my 2 11 2
abbrev qoS:=a eG (d qoR qoR)
abbrev paU:=my 3 78 13
abbrev qoT:=mz 4 78 1
abbrev qoU:=my 2 9 3
abbrev qoV:=my 2 20 5
abbrev IL:=a (a (d qoU qoU) eG) (d qoV qoV)
abbrev qoW:=my 2 39 9
abbrev qoX:=a IL (d qoW qoW)
abbrev paV:=d qoX qoX
abbrev IM:=g (a paR paR) (g paR (a (a (a (a (C 1 (my 7 9 4) (F 1 L1 (f nX EK))) paO) (a qoN qoN)) (a (e (a nM (d paS (b paS paS))) qoQ) (b (my 7 21 6) (e qoS (e qoS O7))))) (e (d paU (b paU paU)) (b qoT paV))))
abbrev qoY:=C 1 IM IM
abbrev qoZ:=D 2 IM qoY
abbrev qo0:=o II II
abbrev qo1:=D 6 qo0 qo0
abbrev qo2:=B 12 qo1 qo1
abbrev qo3:=B 48 (u (E 6 II (D 2 (C 1 II IM) qoY)) (l qoZ qoZ)) (B 24 qo2 qo2)
abbrev ry8:=C 126 (B 210 (C 123 (A 45 (B 23 (A 11 ql3 ql3) (A 11 (u ql7 ql7) (A 6 (k (z (f Vv Vv) (c (e (D 2 (my 2 32 26) (g jW jW)) U8) (a qmA qmA))) (F 3 (f qmC qmC) qmD)) (k qmF qmF)))) (A 24 (A 12 (F 6 (c qmG (a (f (f (b (my 9 15 11) (p Lm qmH)) (c qmI qmI)) ZL) qmE)) (l qmG CD)) (F 6 qmJ qmJ)) (A 12 qmN qmN))) (B 64 (B 32 (B 16 (A 6 (C 5 (my 7 310 265) (B 5 (a ZR (a Iw ZQ)) (j (d (j (g qmP Ai) qmQ) (a qmR (a vR vR))) (w qmT qmT)))) (o qmU qmU)) (C 8 Ix Ix)) (C 16 Iy Iy)) (C 32 qmX qmX))) (A 105 (C 60 (B 24 (B 12 (u (t (b ZT ZT) (t ZT ZU)) ZV) ZW) (B 12 ZW ZW)) (C 30 qm7 qm7)) (A 56 (A 28 (B 9 (A 6 (F 3 qnE qnE) (o (l pz6 (a (f p18 p2B) pWX)) (c (b (c (t qnF (k (b (my 6 19 19) (mz 6 19 6)) (m pCB Ps))) (c qnG qnG)) qnH) (c qnI qnI)))) (A 5 (z qnK qnK) (m (o qnM r1) (q qnQ qnQ)))) (F 14 qnZ qnZ)) (A 28 qn7 qn7)))) (B 63 qo3 qo3)
abbrev qo4:=C 549 (C 684 (B 270 qk8 qk8) (C 342 ql0 ql0)) ry8
abbrev qo5:=my 3 621 390
abbrev qo6:=a z8 aB
abbrev qo7:=a (a Ta aS) aB
abbrev paW:=a aB aB
abbrev paX:=j (a (g qo6 qhG) (a bQ (a pL aB))) (g (g qo6 YK) (a qo7 paW))
abbrev qo8:=u (x qo5 paX) (x paX paX)
abbrev paY:=E 9 qo5 qo8
abbrev qo9:=B 18 (B 9 qo8 paY) (B 9 paY paY)
abbrev qpA:=my 6 310 265
abbrev qpB:=a k7 aC
abbrev qpC:=a SH (a e0 e0)
abbrev paZ:=a (g d5 qpB) qpC
abbrev pa0:=a eZ lZ
abbrev qpD:=a eZ EZ
abbrev Am:=a lG xD
abbrev qpE:=a lZ lZ
abbrev pa1:=my 6 38 34
abbrev pa2:=c gY gY
abbrev qpF:=my 6 78 66
abbrev qpG:=my 6 156 133
abbrev qpH:=d (my 2 18 12) Dd
abbrev pa3:=a qpH O7
abbrev pa4:=a qT (a pa3 pa3)
abbrev qpI:=a pa4 pa4
abbrev qpJ:=a (a (a jK Eb) gM) Nq
abbrev pa5:=my 6 621 370
abbrev qpK:=my 3 77 66
abbrev pa6:=e (my 2 38 38) aJ
abbrev qpL:=g (d pa6 pa6) (a qj7 g8)
abbrev IN:=a zT (a i7 (a v2 y8))
abbrev pa7:=E 1 (g (d qpK (b qpK e2)) (C 1 (my 4 78 31) (g pa6 (a (a (a uV aX) c5) iD)))) (a qpL (d IN IN))
abbrev qpM:=my 3 156 133
abbrev qpN:=a IN IN
abbrev IP:=d b0 (b f0 f0)
abbrev An:=a jF jF
abbrev pa8:=p pZ Wy
abbrev pa9:=a (a IP pa8) (b pLS (a (e f1 h0) lK))
abbrev pbA:=a (a (a (a IP IP) An) pa9) (a pa9 IK)
abbrev qpO:=a pbA pbA
abbrev qpP:=a (G 1 aY (C 1 iB uW)) jF
abbrev Ao:=d x4 (b H7 H7)
abbrev qpQ:=a Ao Ao
abbrev pbB:=g qpO (g pbA (a (a (a qpP An) Ao) qpQ))
abbrev IQ:=a (g d5 YI) Hs
abbrev qpR:=q IQ IQ
abbrev qpS:=m IQ qpR
abbrev qpT:=j (g e2 (a l0 k2)) (g E0 E0)
abbrev qpU:=a Am d3
abbrev qpV:=a EZ EZ
abbrev qpW:=E 6 (my 2 621 390) (k qpS (c qpT (a qpU (a qpV qpV))))
abbrev qpX:=a qpB l8
abbrev qpY:=my 5 621 231
abbrev qpZ:=a p41 pM1
abbrev qp0:=a qpZ pM2
abbrev qp1:=B 12 (u qpW qpW) (B 10 (c (g IQ (g Hs qpX)) (b qpY qpY)) (A 5 (l qpR qpS) (c (l (g (g d5 xX) qpX) qpT) (a (a (a pM0 qpZ) (c rY d3)) (a qp0 qp0)))))
abbrev pbC:=C 48 qo9 (C 24 qp1 qp1)
abbrev rzG:=B 954 (B 477 (C 168 (C 84 (C 18 qo9 (B 12 (c (k (o qpA (o qpA (m paZ (q paZ paZ)))) (b (c (j (g e2 pa0) (g qpD qpD)) (a (a Am qpE) (a d3 d3))) (a (a (a (b pa1 pa1) (c gY pa2)) (b qpF qpF)) (b qpG qpG)))) (b (my 9 621 393) (c (d (my 3 621 251) (a qpI (a (a (a Yw Rl) (a pV pV)) (d (my 2 156 116) (a qpJ qpJ))))) (b pa5 (b pa5 pa5))))) (l (A 5 (j pa7 pa7) (k pa7 (e (x qpM (o qpM (g (g l0 l0) pa0))) (d qpN qpN)))) (E 2 pbB (w pbB pbB))))) pbC) (C 84 pbC pbC)) Af) (B 477 Af Af)
lemma rzH:M 3 1 3 0 1 4 0 1 0 76 0:=Q rfl
lemma rzI:M 3 1 3 0 0 4 1 1 0 77 0:=Q rfl
lemma rzJ:M 3 1 3 0 1 4 0 1 0 78 0:=Q rfl
lemma rzK:M 3 1 3 0 0 4 1 1 0 79 0:=Q rfl
lemma rzL:M 3 1 3 0 1 4 0 1 0 80 0:=Q rfl
lemma rzM:M 3 1 3 0 0 4 1 1 0 81 0:=Q rfl
lemma rzN:M 3 1 3 0 0 4 1 1 0 82 0:=Q rfl
lemma rzO:M 3 1 3 0 1 4 0 1 0 83 0:=Q rfl
lemma rzP:M 3 1 3 0 0 4 1 1 0 84 0:=Q rfl
lemma rzQ:M 3 1 3 0 1 4 0 1 0 85 0:=Q rfl
lemma rzR:M 3 1 3 0 0 4 1 1 0 86 0:=Q rfl
lemma rzS:M 3 1 3 0 0 4 1 1 0 87 0:=Q rfl
lemma rzT:M 3 1 3 0 0 4 1 1 0 88 0:=Q rfl
lemma rzU:M 3 1 3 0 1 4 0 1 0 89 0:=Q rfl
lemma rzV:M 3 1 3 0 0 4 1 1 0 90 0:=Q rfl
lemma rzW:M 3 1 3 0 1 4 0 1 0 91 0:=Q rfl
lemma rzX:M 3 1 3 0 0 4 1 1 0 92 0:=Q rfl
lemma rzY:M 3 1 3 0 0 4 1 1 0 93 0:=Q rfl
lemma rzZ:M 3 1 3 0 1 4 0 1 0 94 0:=Q rfl
lemma rz0:M 3 1 3 0 0 4 1 1 0 95 0:=Q rfl
lemma rz1:M 3 1 3 0 1 4 0 1 0 96 0:=Q rfl
lemma rz2:M 3 1 3 0 0 4 1 1 0 97 0:=Q rfl
lemma rz3:M 3 1 3 0 0 4 1 1 0 98 0:=Q rfl
lemma rz4:M 3 1 3 0 0 4 1 1 0 99 0:=Q rfl
lemma rz5:M 3 1 3 0 1 4 0 1 0 100 0:=Q rfl
lemma rz6:M 3 1 3 0 0 4 1 1 0 101 0:=Q rfl
lemma rz7:M 3 1 3 0 1 4 0 1 0 102 0:=Q rfl
lemma rz8:M 3 1 3 0 0 4 1 1 0 103 0:=Q rfl
lemma rz9:M 3 1 3 0 0 4 1 1 0 104 0:=Q rfl
lemma rAA:M 3 1 3 0 1 4 0 1 0 105 0:=Q rfl
lemma rAB:M 3 1 3 0 0 4 1 1 0 106 0:=Q rfl
lemma rAC:M 3 1 3 0 1 4 0 1 0 107 0:=Q rfl
lemma rAD:M 3 1 3 0 0 4 1 1 0 108 0:=Q rfl
lemma rAE:M 3 1 3 0 0 4 1 1 0 109 0:=Q rfl
lemma rAF:M 3 1 3 0 1 4 0 1 0 110 0:=Q rfl
lemma rAG:M 3 1 3 0 0 4 1 1 0 111 0:=Q rfl
lemma rAH:M 3 1 3 0 1 4 0 1 0 112 0:=Q rfl
lemma rAI:M 3 1 3 0 0 4 1 1 0 113 0:=Q rfl
lemma rAJ:M 3 1 3 0 1 4 0 1 0 114 0:=Q rfl
lemma rAK:M 3 1 3 0 0 4 1 1 0 115 0:=Q rfl
lemma rAL:M 3 1 3 0 0 4 1 1 0 116 0:=Q rfl
lemma rAM:M 3 1 3 0 1 4 0 1 0 117 0:=Q rfl
lemma rAN:M 3 1 3 0 0 4 1 1 0 118 0:=Q rfl
lemma rAO:M 3 1 3 0 1 4 0 1 0 119 0:=Q rfl
lemma rAP:M 3 1 3 0 0 4 1 1 0 120 0:=Q rfl
abbrev qp2:=y eR c8
abbrev qp3:=a dP aG
abbrev qp4:=my 2 45 36
abbrev Ap:=y a1 bY
abbrev pbD:=a (y Ap Ap) (a (a aZ cA) zD)
abbrev qp5:=b (mz 5 45 3) (e qp4 (d pbD pbD))
abbrev qp6:=mz 6 22 3
abbrev qp7:=c j5 j5
abbrev pbE:=f cL qp7
abbrev IR:=mz 10 23 5
abbrev qp8:=f (f (e w6 (e w6 E3)) (c E3 E3)) pbE
abbrev pbF:=mz 19 23 9
abbrev qp9:=d Sk Sk
abbrev qqA:=f cL (c qp9 qp9)
abbrev qqB:=f qqA qqA
abbrev IT:=mz 10 11 5
abbrev qqC:=b IT (b IT IT)
abbrev qqD:=f Ie Ie
abbrev pbG:=a qqD qqD
abbrev pbH:=d w6 (a BM dK)
abbrev pbI:=a (a pbH pbH) (a pbH (a tS tS))
abbrev qqE:=my 3 39 20
abbrev pbJ:=my 6 39 19
abbrev qqF:=a (c (e (g nZ (w (my 2 20 14) p4F)) pbI) (c pbI pbI)) (c (e qqE pJA) (b pbJ (b pbJ pbJ)))
abbrev pbK:=my 7 19 9
abbrev IU:=my 3 10 4
abbrev qqG:=n iQ (b Dk Bj)
abbrev qqH:=f qqG qqG
abbrev pbL:=my 5 39 18
abbrev qqI:=a bM (b iB Ql)
abbrev mP:=a cD cD
abbrev IV:=a mP mP
abbrev qqJ:=e pLI (a (e Ln (a tI qqI)) (e pA IV))
abbrev qqK:=c qqJ qqJ
abbrev qqL:=c Ok Ok
abbrev qqM:=b (my 11 77 56) (c qfT (c qqL qqL))
abbrev pbM:=my 23 77 35
abbrev Aq:=my 3 78 43
abbrev pbN:=my 6 78 35
abbrev pbO:=c (e Aq (e Aq (d Aq It))) (b pbN (b pbN pbN))
abbrev qqN:=Y 48 2 1 (g p56 z7) (U (g (a Fc YF) (y Sj gM)))
abbrev qqO:=a (a (c n2 n2) eJ) WB
abbrev rA1:=I 3 (I 3 (I 3 (i (i (i (s (s (s (s rzH (s rzI (s rzJ rzK))) (s (s rzL rzM) (s rzN (s rzO (s rzP (s rzQ rzR)))))) (s (s rzS (s rzT (s rzU rzV))) (s (s rzW rzX) (s rzY (s rzZ (s rz0 (s rz1 rz2))))))) (s (s (s rz3 (s rz4 (s rz5 rz6))) (s (s rz7 rz8) (s rz9 (s rAA (s rAB (s rAC rAD)))))) (s (s rAE (s rAF (s rAG (s rAH rAI)))) (s (s rAJ rAK) (s rAL (s rAM (s rAN (s rAO rAP)))))))) (N (V (U (d (a (y (y dY c8) qp2) (a qp2 (T 0 c8 c8))) (b (my 3 45 39) (a (a qp3 qp3) (b (mz 3 23 3) (my 3 23 23))))))))) (N (V (U (c qp5 qp5))))) (N (V (U (c (a (b (my 9 22 11) (c bE (b qp6 qp6))) (a (f tH Ga) plM)) (a (a pbE pbE) (b IR (b IR IR)))))))) (N (V (U (l (a (f qp8 qp8) (b pbF (b pbF pbF))) (k (f qqB qqB) (F 3 (f qqC qqC) (f (c (e eQ pwM) pbG) (c pbG pbG))))))))) (N (U (V (U (q (q qqF qqF) (c (a (g (c q5 (b pbK (b pbK pbK))) (c (a (E 1 IU (w IU (a sI yF))) (d h0 h0)) (a qqH qqH))) (c (b pbL (b pbL pbL)) (b (my 6 39 31) (c qA qA)))) (b (my 12 78 45) (a qqK qqK))))))))) (N (U (V (U (k (c (c qqM qqM) (b pbM (b pbM pbM))) (l (c pbO pbO) (l pbO (c (t Aq (t Aq (o (my 4 78 54) qqN))) (b (my 6 78 61) (a qqO qqO))))))))))
abbrev pbP:=g lI (a qY l8)
abbrev qqP:=q pbP pbP
abbrev qqQ:=my 6 311 123
abbrev qqR:=b qqQ qqQ
abbrev pbQ:=c (E 2 (my 2 311 188) qqP) qqR
abbrev qqS:=my 8 11 8
abbrev r2:=c gV gV
abbrev pbR:=c r2 r2
abbrev IW:=a (b qqS qqS) pbR
abbrev qqT:=c IW IW
abbrev qqU:=f (n (d j0 bX) Nb) t4
abbrev qqV:=my 10 11 8
abbrev IX:=c gV pbR
abbrev IY:=a (b qqV qqV) IX
abbrev qqW:=b IY IY
abbrev qqX:=mz 11 18 7
abbrev qqY:=b qqX qqX
abbrev qqZ:=my 9 11 7
abbrev qq0:=b qqZ qqZ
abbrev qq1:=mz 3 12 2
abbrev qq2:=b fA Ls
abbrev qq3:=d HH HH
abbrev pbS:=T 0 qq3 p1
abbrev qq4:=mz 4 22 2
abbrev qq5:=a (p fC (p cS qeM)) (c bE (b qq4 qq4))
abbrev Ar:=my 4 11 4
abbrev qq6:=e Ar (e Ar (a RD pD6))
abbrev pbT:=n lQ pQM
abbrev qq7:=v aY pZ
abbrev pbU:=E 1 qcL (f (b (e RG jL) paE) (d qq7 qq7))
abbrev qq8:=H 1 (v (e dS cO) (d pbT pbT)) pbU
abbrev qq9:=c IY IY
abbrev qrA:=a e3 aI
abbrev qrB:=g aJ DM
abbrev IZ:=a xC bD
abbrev qrC:=e b5 r2
abbrev qrD:=c qrC qrC
abbrev qrE:=c gV r2
abbrev I0:=e b5 qrE
abbrev qrF:=f IX IX
abbrev qrG:=e (my 2 78 78) (e (mz 2 78 2) hA)
abbrev qrH:=a P3 eV
abbrev pbV:=a eV eV
abbrev qrI:=b (c (k IH qrH) (a E7 pbV)) (a (c E7 E7) (a Sq Et))
abbrev qrJ:=B 11 (A 5 (k (z (e (a jF vX) (b qqT qqT)) (c (g qqU qqU) qqW)) (c (k (b qqY qqY) (H 3 (b qq0 qq0) (c (x (c iI iI) (d eQ (b qq1 qq1))) (a qq2 qq2)))) (e (a pbS Hr) (b qq5 qq5)))) (j (z (c (a (v WN pnM) (e Ar (e Ar (e Ar qq6)))) qqW) (F 1 qq8 qq8)) (f (m (b IW IW) (F 1 pbU pbU)) (b qq9 qq9)))) (u (b (B 5 (e (my 2 155 145) (d qrA qrA)) (k (q qrB qrB) (E 2 IZ (w IZ IZ)))) (a (a (a (p r2 (f gV qrD)) (p I0 (f I0 I0))) (a qrF qrF)) (c qrG (b Yx Yx)))) (l qrI qrI))
abbrev qrK:=my 2 22 22
abbrev pbW:=e qrK (e (mz 2 22 2) bE)
abbrev pbX:=a zP zP
abbrev pbY:=g iT (a qkQ aN)
abbrev pbZ:=a kG pt4
abbrev I1:=a WN eW
abbrev pb0:=a I1 bO
abbrev qrL:=a (a (f (d MR j9) LC) Gx) p25
abbrev pb1:=B 4 (C 2 (j (a (a (n a0 zP) pbW) (a pbW pbW)) (a (a (a (F 1 xL xL) WS) pbX) (a pbX pbX))) (E 2 (my 2 155 138) (w pbY pbY))) (j (w (g (a Ev Ev) z2) (g (a pbZ bO) pb0)) (g qrL qrL))
abbrev r3:=a B3 fF
abbrev qrM:=g (b Mn Mn) (d r3 wD)
abbrev qrN:=mz 5 20 3
abbrev qrO:=b qrN qrN
abbrev qrP:=b qrO qrO
abbrev I2:=a qrM qrP
abbrev qrQ:=c aA FL
abbrev qrR:=a qrQ qrQ
abbrev qrS:=m I2 (a (j (e (e f0 bZ) pbT) qi5) (b qrR qrR))
abbrev qrT:=mz 11 19 6
abbrev qrU:=b qrT qrT
abbrev pb2:=b qrU qrU
abbrev pb3:=my 5 11 6
abbrev pb4:=b pb3 pb3
abbrev qrV:=b pb4 pb4
abbrev qrW:=a qrV qrV
abbrev qrX:=a qeE fY
abbrev As:=my 3 11 6
abbrev qrY:=b As As
abbrev qrZ:=d qrY qrY
abbrev qr0:=F 3 (f pb2 pb2) (q (m qrW (E 2 (my 4 22 10) (j (b qI qI) (w qrX qrX)))) (c (d (g c5 (E 1 (my 2 12 10) zE)) (a qrZ qrZ)) qrW))
abbrev qr1:=k qr0 qr0
abbrev qr2:=my 10 11 6
abbrev qr3:=b qr2 qr2
abbrev qr4:=my 4 11 5
abbrev qr5:=mz 11 11 6
abbrev qr6:=b qr5 qr5
abbrev qr7:=mz 11 22 6
abbrev qr8:=b qr7 qr7
abbrev qr9:=a (k pb2 (f (F 3 (a UA UA) (o poJ pBT)) (b qr3 qr3))) (a (p (e qr4 (e qr4 (a t9 Xl))) (b qr6 qr6)) (b qr8 qr8))
abbrev pb5:=a yU g0
abbrev qsA:=q (D 2 (a pJ2 (c vD vD)) (g pb5 pb5)) (g (a PG (a (d Xr Ns) ptC)) (b (a qdQ vN) (a GO GO)))
abbrev I3:=A 45 (A 33 qrJ (B 17 (B 8 pb1 pb1) (B 9 pb1 (A 6 (c (b (c (k aJ qgJ) (a aJ QT)) Sr) qkO) (k qrS qrS))))) (A 24 qrJ (B 12 (A 6 qr1 qr1) (u (k qr9 qr9) (k qsA qsA))))
abbrev qsB:=a p9S (a f9 f9)
abbrev qsC:=a B2 qsB
abbrev qsD:=a OJ qsB
abbrev I4:=a qsD Ul
abbrev qsE:=g (g qsC qsD) I4
abbrev r4:=a Ye g7
abbrev pb6:=g (a pbZ g7) r4
abbrev qsF:=g r4 r4
abbrev qsG:=j pb6 qsF
abbrev qsH:=a (d GY (b GY (c Fb Fb))) bO
abbrev qsI:=a (T 0 g9 g9) eW
abbrev pb7:=a bO bO
abbrev qsJ:=A 4 (a (g qsH (a SJ g7)) (a (a qsI g7) pb7)) (j qsF (g r4 (a I1 g7)))
abbrev pb8:=E 20 (A 4 (g qsE (g (a qsC Ul) I4)) (j qsE (g I4 I4))) (A 10 (A 6 (D 4 (a (a (a pbS pbS) pRF) (a mN mN)) (D 2 QS QS)) (x qsG qsG)) (D 5 qsJ qsJ))
abbrev qsK:=e pGU Sa
abbrev qsL:=mz 6 19 1
abbrev qsM:=b qsL qsL
abbrev qsN:=mz 5 18 1
abbrev pb9:=my 2 21 18
abbrev qsO:=e RB (a (b qsN qsN) (e pb9 (e pb9 (d pb9 Z6))))
abbrev qsP:=my 2 77 9
abbrev qsQ:=a (d qsP qsP) qZ
abbrev pcA:=e qsQ (d qsQ lI)
abbrev qsR:=my 4 156 13
abbrev qsS:=g pcA (e (a SD aI) (b qsR qsR))
abbrev pcB:=b qN qN
abbrev qsT:=d qN pcB
abbrev r5:=a p37 qsT
abbrev pcC:=mz 3 155 1
abbrev qsU:=d pcC (b pcC pcC)
abbrev qsV:=t (my 3 621 211) (k (a (a (a r5 r5) (a l6 (a xO xO))) qsU) (k qsU (a (a (k pFE pMY) dD) C1)))
abbrev qsW:=B 36 (B 27 pb8 pb8) (B 9 pb8 (u (j (a (g (b qsK qsK) (a (g (b qsM qsM) (d (a r3 iF) (d HW An))) (b qsO qsO))) (b pcA pcA)) (C 1 qsS qsS)) (x qsV qsV)))
abbrev qsX:=my 6 22 10
abbrev qsY:=d nG bX
abbrev qsZ:=d LL LM
abbrev qs0:=o qsX (a (H 3 (f qsY qsY) BK) (d qsZ qsZ))
abbrev I5:=b pb3 pb4
abbrev I6:=d I5 I5
abbrev qs1:=a I6 I6
abbrev qs2:=c I5 I5
abbrev qs3:=b qs2 qs2
abbrev qs4:=a qs3 qs3
abbrev qs5:=c (d qs0 qs1) qs4
abbrev qs6:=my 12 22 10
abbrev qs7:=g (q He He) VD
abbrev At:=f I6 I6
abbrev qs8:=b At At
abbrev qs9:=p (f nX aV) p6Q
abbrev pcD:=my 3 11 5
abbrev I7:=d pcD (b pcD pcD)
abbrev qtA:=c I7 I7
abbrev qtB:=f qtA qtA
abbrev qtC:=b qtB qtB
abbrev qtD:=n (b (F 1 qs9 qs9) At) (d qtC qtC)
abbrev qtE:=L 2 qtD qtD
abbrev qtF:=c (d (o qsX qs0) qs1) qs4
abbrev pcE:=my 7 11 6
abbrev pcF:=b pcE (b pcE pcE)
abbrev qtG:=b pcF pcF
abbrev I8:=a nY hU
abbrev qtH:=c I8 pcF
abbrev qtI:=b qtH qtH
abbrev qtJ:=r (b (o (mz 11 12 5) (c pNW (f kI kI))) (r qtG qtG)) (r qtI qtI)
abbrev qtK:=F 6 qtE (L 3 qtJ qtJ)
abbrev qtL:=A 20 (A 10 (F 3 (o qs5 qs5) (d (b (o qs6 (o qs6 (H 3 psM (f (t fH qs7) p6R)))) (f At At)) (f qs8 qs8))) (F 6 qtE (o qtF qtF))) (A 10 qtK qtK)
abbrev qtM:=v LK dO
abbrev qtN:=a (a (p (d LK m7) Bv) vM) ps8
abbrev qtO:=j (j (a z1 z1) (j z1 (j vM (g qtM qtM)))) (g qtN qtN)
abbrev pcG:=g e3 (a iG gL)
abbrev qtP:=a g3 v8
abbrev qtQ:=a qtP iE
abbrev qtR:=a qtQ ZQ
abbrev qtS:=c e3 e3
abbrev I9:=a (a n2 n2) (b (mz 3 21 3) (my 3 21 21))
abbrev qtT:=b (k (c (g (a p02 f3) xC) qtS) (c (g (j b4 WY) zR) (a I9 I9))) (c ZR ZR)
abbrev qtU:=k (e (a aJ aB) (a q4 (e H7 l9))) (a (k wQ (a (f rN BV) Vz)) (a wQ SC))
abbrev pcH:=a vQ vQ
abbrev pcI:=a eU pcH
abbrev qtV:=a Wl pcI
abbrev pcJ:=a XY mG
abbrev qtW:=t pEE (d pEG (a qtV pcJ))
abbrev qtX:=mz 6 38 6
abbrev qtY:=e aJ q4
abbrev qtZ:=b (my 6 38 38) (b qtX qtY)
abbrev pcK:=b qtX qtZ
abbrev qt0:=a Ho dZ
abbrev qt1:=k pcK (a (b (a (H 3 n3 (O 3 b8 rN)) b2) (c qt0 qt0)) pNK)
abbrev pcL:=B 9 (A 6 (o qtU qtU) (x qtW qtW)) (A 6 (k (a pcK pcK) qt1) (k qt1 (a (a pNJ IC) (a IC IC))))
abbrev pcM:=mz 11 19 7
abbrev qt2:=b pcM (b pcM pcM)
abbrev qt3:=a qt2 qt2
abbrev qt4:=b qt3 qt3
abbrev pcN:=d Pv Pv
abbrev pcO:=my 9 45 22
abbrev pcP:=b pcO (b pcO pcO)
abbrev pcQ:=my 3 45 23
abbrev qt5:=a (a (H 3 aF qjC) a8) E4
abbrev qt6:=x pcQ qt5
abbrev pcR:=t pcQ (t pcQ qt6)
abbrev qt7:=l pcR pcR
abbrev qt8:=a d1 kH
abbrev pcS:=my 39 45 29
abbrev qt9:=b pcS pcS
abbrev quA:=b (B 12 (u pcP qt7) (u (l (e qt5 (b (my 3 45 27) (a qt8 XF))) pcR) qt7)) (b pcS qt9)
abbrev quB:=mz 2 45 1
abbrev Ja:=my 2 22 11
abbrev r6:=a gV Ce
abbrev pcT:=a (d Ja Ja) r6
abbrev pcU:=my 5 45 27
abbrev quC:=b pcU pcU
abbrev quD:=d (e quB (c pcT pcT)) (b quC quC)
abbrev quE:=d I7 I7
abbrev pcV:=my 6 23 10
abbrev quF:=b pcV (b pcV pcV)
abbrev pcW:=a (a (d quE quE) (r (d bL (b bL bL)) psF)) (d quF quF)
abbrev quG:=e quD pcW
abbrev pcX:=c (e quD (c pcW pcW)) (c quG quG)
abbrev pcY:=d hA hA
abbrev quH:=a l9 l9
abbrev quI:=d quH quH
abbrev pcZ:=mz 11 39 6
abbrev quJ:=b pcZ (b pcZ pcZ)
abbrev quK:=a quJ quJ
abbrev pc0:=mz 23 78 13
abbrev quL:=b pc0 (b pc0 pc0)
abbrev pc1:=my 38 45 24
abbrev pc2:=my 19 45 24
abbrev pc3:=b pc2 pc2
abbrev quM:=f (e pWY dZ) Vz
abbrev quN:=d dV sU
abbrev quO:=y quN bY
abbrev quP:=g k4 quO
abbrev pc4:=a aE b3
abbrev pc5:=my 10 45 24
abbrev pc6:=b pc5 pc5
abbrev pc7:=B 9 (b pc2 pc3) (c (A 5 (j quM quM) (C 5 (my 10 23 20) (l (q quP quP) (k (c pc4 pc4) (l iI qs7))))) (b pc5 pc6))
abbrev quQ:=A 18 (F 9 (b pc1 (b pc1 pc1)) pc7) (F 9 pc7 pc7)
abbrev pc8:=my 9 45 25
abbrev Jb:=b pc8 (b pc8 pc8)
abbrev Au:=k (a I8 I8) (o (my 3 23 20) (k xN (a h4 cF)))
abbrev Av:=my 3 45 20
abbrev quR:=t Av (t Av Au)
abbrev quS:=l (t (a (a b0 NQ) (d (my 2 24 18) (d (mz 2 24 1) Yc))) Au) quR
abbrev Aw:=d Av (b Av Av)
abbrev Jc:=c (b (my 3 45 30) (e quB pcT)) Aw
abbrev quT:=c Aw Jc
abbrev pc9:=my 21 45 25
abbrev Ax:=c (c (c Aw Aw) (c Aw quT)) (b pc9 (b pc9 pc9))
abbrev pdA:=my 39 45 25
abbrev pdB:=T 1 a1 jM
abbrev pdC:=g (a pdB k4) (g k4 Nz)
abbrev quU:=k xN eQ
abbrev pdD:=k p5I quU
abbrev quV:=my 10 22 8
abbrev Jd:=c r6 r6
abbrev quW:=c r6 (c Jd Jd)
abbrev quX:=a (b quV quV) quW
abbrev quY:=b (my 4 11 11) (mz 4 11 4)
abbrev pdE:=my 39 45 23
abbrev pdF:=my 18 45 23
abbrev pdG:=my 9 45 23
abbrev r7:=my 3 22 11
abbrev quZ:=d r7 bE
abbrev pdH:=t (my 3 45 22) (k quZ (o (my 3 23 19) quU))
abbrev qu0:=B 9 (b pdF (b pdF pdF)) (B 9 (b pdG (b pdG pdG)) (u pdH (l pdH pdH)))
abbrev Je:=A 135 (B 84 (A 39 qtL qtL) (D 42 (C 21 (A 10 (l (D 4 qtO qtO) (b (m pcG (q pcG pcG)) (c qtR qtR))) (B 5 qtT qtT)) pcL) (C 21 pcL pcL))) (C 99 (a (A 18 (F 18 (f (c qt4 qt4) (c (d qtZ pcN) (d pcN pcN))) quA) (f quA pcX)) (a (c (c (d (b (my 6 78 78) (b (mz 6 78 6) (e hA pcY))) (d quI quI)) (b quK quK)) (b quL quL)) (f pcX pcX))) (A 45 (C 27 quQ quQ) (C 36 (a (f (l (u Jb quS) (l Jb (c quR Jc))) Ax) (f (c (c Jb Jb) (c quT (c Jc Jc))) (b pdA (b pdA pdA)))) (A 18 (f (C 18 (my 39 45 30) (B 9 (c (B 5 (m pdC pdC) (l pdC pdD)) quX) (c (u (j (a (a pxW sN) quY) (j quY ps3)) (l pdD pdD)) quX))) (b pdE (b pdE pdE))) (F 9 qu0 qu0)))))
abbrev qu1:=C 297 I3 Je
abbrev qu2:=C 297 qsW Je
abbrev pdI:=my 3 45 21
abbrev qu3:=d pdI (b pdI pdI)
abbrev pdJ:=d qp4 pbD
abbrev pdK:=my 3 45 24
abbrev qu4:=n aZ d1
abbrev mQ:=mz 2 23 1
abbrev qu5:=e mQ r6
abbrev mR:=e pdK (d pdK (a (a qu4 qu4) qu5))
abbrev qu6:=e (k bE (a (k c1 kQ) a8)) (b (my 3 45 36) (a (a NR NR) (a lO Oy)))
abbrev pdL:=my 5 45 21
abbrev qu7:=b pdL (b pdL pdL)
abbrev qu8:=c qu6 qu7
abbrev qu9:=l (e qu3 (e pdJ mR)) qu8
abbrev pdM:=my 9 45 21
abbrev qvA:=v CR p00
abbrev pdN:=my 2 45 27
abbrev qvB:=a BA kL
abbrev pdO:=my 10 45 21
abbrev qvC:=b pdO (b pdO pdO)
abbrev qvD:=p cW i9
abbrev qvE:=c (c qu6 (b (my 5 45 30) (a (a qvD qvD) (e mQ (e mQ qu5))))) qvC
abbrev pdP:=l (c (c (d pdJ pdJ) (b pcU (e pdN (e pdN (e pdN (a (a qvB qvB) (a Ap QP))))))) qvC) qvE
abbrev Jf:=F 3 (l (l (c mR qu7) qu8) qvE) pdP
abbrev qvF:=A 9 (F 3 (c qu9 (c (b pdM (b pdM pdM)) (a (a qvA qvA) (b IR quW)))) pdP) Jf
abbrev Ay:=A 33 (A 15 qvF qvF) (A 18 (A 9 (F 3 (c qu9 (c (c mR mR) (c mR (e qu3 mR)))) pdP) Jf) (A 9 Jf Jf))
abbrev qvG:=my 4 310 93
abbrev qvH:=my 2 38 11
abbrev qvI:=my 2 78 22
abbrev r8:=a (a (d qvH qvH) R6) (d qvI qvI)
abbrev qvJ:=my 4 156 44
abbrev pdQ:=a HX xD
abbrev pdR:=j (a (g pdQ (a eZ aB)) Zk) (g (g pdQ Ag) (a Ag d3))
abbrev qvK:=g (a (g mC (a zJ aC)) pK) (g pK (a (a qfN bR) q6))
abbrev qvL:=B 7 (a (b qvG qvG) (a (d r8 r8) (b qvJ qvJ))) (B 4 pdR (m qvK qvK))
abbrev qvM:=a qO NQ
abbrev pdS:=e r8 (e r8 (e r8 (e r8 (a (a (a qvM qvM) qfS) YG))))
abbrev qvN:=my 8 156 44
abbrev qvO:=l pdR pdR
abbrev qvP:=C 396 (B 13 (B 7 qvL qvL) (B 12 (g (a pdS pdS) (g pdS (c (w (my 2 156 112) (a (g Np (a Sj gM)) psT)) (b qvN qvN)))) (u qvO qvO))) qu1
abbrev Jg:=a (a l5 l5) k2
abbrev qvQ:=a (a rR g3) pcI
abbrev qvR:=my 3 77 69
abbrev qvS:=a Qe b4
abbrev qvT:=d Jg Jg
abbrev qvU:=e (b qvR Jg) (c qvT qvT)
abbrev qvV:=e pwA (a ps7 z1)
abbrev qvW:=my 3 39 34
abbrev Jh:=d a9 a9
abbrev qvX:=y rT gN
abbrev qvY:=d qvX qvX
abbrev qvZ:=mz 2 22 1
abbrev qv0:=mz 9 11 3
abbrev pdT:=my 10 45 22
abbrev pdU:=my 7 45 22
abbrev qv1:=mz 5 7 1
abbrev qv2:=b qv1 qv1
abbrev qv3:=a (e Ja (a qI qI)) (a (p Bi qv2) (e eL Hx))
abbrev qv4:=l (c (b (my 9 45 32) (a (c (e Ja (d qvZ qvZ)) (a Wq Wq)) (a (b qv0 qv0) (f wU wU)))) (b pdT (b pdT pdT))) (c (c qt6 (b pdU (b pdU pdU))) (b (my 10 45 28) (c qv3 qv3)))
abbrev qv5:=F 3 qv4 qv4
abbrev pdV:=my 3 23 12
abbrev pdW:=my 5 45 22
abbrev qv6:=b IT IX
abbrev qv7:=my 2 11 3
abbrev pdX:=a (d qv7 qv7) (a bV KA)
abbrev pdY:=b (mz 4 22 3) (c pdX pdX)
abbrev pdZ:=my 20 22 11
abbrev pd0:=my 19 23 11
abbrev qv8:=e As (e As (d As lO))
abbrev qv9:=c qv8 qv8
abbrev qwA:=a jK jK
abbrev qwB:=H 3 p6 (O 3 aG rN)
abbrev qwC:=f oM oM
abbrev qwD:=b pc6 pc6
abbrev qwE:=c (c (C 9 (my 9 45 36) (B 9 (d (my 3 45 25) (a qt8 (e (my 2 24 14) (a qwA qwA)))) (A 6 (k b2 qwB) (k (p rN qwC) qwB)))) qwD) (b pc3 pc3)
abbrev qwF:=a qH qH
abbrev qwG:=d qwF qwF
abbrev qwH:=my 11 45 24
abbrev qwI:=b qwH qwH
abbrev qwJ:=my 22 45 24
abbrev qwK:=b qwJ qwJ
abbrev pd1:=e lV Ge
abbrev pd2:=e lV pd1
abbrev qwL:=l pd2 H4
abbrev qwM:=l pL3 qh0
abbrev qwN:=b (F 9 (l qwL qwL) (u qwM (l H4 H4))) qt9
abbrev qwO:=e eL Oy
abbrev qwP:=L 1 m2 qj6
abbrev qwQ:=a Lv b7
abbrev pd3:=my 5 45 24
abbrev qwR:=b pd3 pd3
abbrev qwS:=my 20 45 24
abbrev qwT:=b qwS qwS
abbrev pd4:=c (c (c (k (a XV (b qwO qwO)) (j (a qwP Zf) (w qwQ qwQ))) (b qwR qwR)) qwD) (b qwT qwT)
abbrev pd5:=my 19 45 25
abbrev qwU:=b pd5 (b pd5 pd5)
abbrev qwV:=f Ax Ax
abbrev qwW:=a xL jE
abbrev qwX:=e qwW I8
abbrev qwY:=q qwX qwX
abbrev qwZ:=mz 5 20 4
abbrev qw0:=a (C 2 (my 5 11 8) (E 2 (my 2 11 7) (q pdB pdB))) (e NP (d Rq Rq))
abbrev qw1:=m qw0 qw0
abbrev qw2:=my 5 11 5
abbrev qw3:=mz 11 11 5
abbrev qw4:=e b5 pbR
abbrev Ji:=e b5 (e b5 I0)
abbrev qw5:=f gV Ji
abbrev qw6:=my 10 11 5
abbrev qw7:=p qrE (f qH qrD)
abbrev qw8:=f qw7 qw7
abbrev qw9:=n pjL VP
abbrev pd6:=mz 2 14 1
abbrev qxA:=my 7 23 11
abbrev qxB:=c (a qw9 (e rZ (d pd6 pd6))) (b qxA qxA)
abbrev qxC:=my 12 23 11
abbrev qxD:=c (a (n qiQ (e dM (c kM kM))) (e rZ (c HR HR))) (b qxC qxC)
abbrev qxE:=f j8 qoH
abbrev qxF:=a a1 fN
abbrev qxG:=n eA (e sO d1)
abbrev qxH:=my 19 45 27
abbrev qxI:=my 2 23 7
abbrev qxJ:=n j2 (f iY iY)
abbrev qxK:=my 5 45 33
abbrev qxL:=b pd3 (e pdK mR)
abbrev qxM:=my 5 39 9
abbrev qxN:=mz 22 39 13
abbrev qxO:=b (c qwM (c (b qxM qxM) (a (a Ky eJ) WB))) (b qxN qxN)
abbrev pd7:=k qxO qxO
abbrev pd8:=l (a pd2 pd2) (t pIK (g (w Zl Zl) (g qf4 qf2)))
abbrev qxP:=mz 6 78 4
abbrev pd9:=c qrG (b qxP qxP)
abbrev qxQ:=p pC lS
abbrev qxR:=j Dp (z oN (m kS (C 1 qxQ qxQ)))
abbrev peA:=j qxR qxR
abbrev rB5:=C 51 (A 15 (a (f (c (u (u Au (l Au Au)) quS) qwU) Ax) qwV) (a (f (B 15 qwU (A 8 (F 3 (z qwY qwY) (l (b (my 5 20 16) (b qwZ qwZ)) (a pZ9 (f Dj Dj)))) (B 4 qw1 qw1))) Ax) qwV)) (A 26 (A 13 (F 6 (F 3 (b (z (f (p (c (a fK bY) (b qw2 qw2)) (b qw3 qw3)) (f qw4 qw4)) (z (p Ji qw5) (z (b qw6 qw6) (f (E 2 wB qcP) uI)))) (f qw8 qw8)) (f (c (k (b Ji Ji) (f (x E9 (x qD (o qD (k bK (G 2 bT Ms))))) (b p8 p8))) (b qxB qxB)) (b qxD qxD))) (l (b (l (a (a qxE qxE) (e mQ (e mQ (e mQ (c r6 Jd))))) (c (l (a (a qxF qxF) (a k4 zD)) (j (a (a uX cF) xN) (j pc4 O3))) (a (a qxG qxG) (e mQ Jd)))) (b qxH qxH)) (c (c (w (E 2 (a pdX (d qxI qxI)) (g (a (T 1 a1 quN) Ap) (g Ap quO))) (g (a qxJ qxJ) (E 1 pdV (w pdV (g qH (a pp9 jE)))))) (b qxK (b qxK (a (a QX QX) (a w4 WS))))) (c qxL qxL)))) (B 7 pd7 (B 4 (b pd8 pd9) peA))) (B 14 (A 6 pd7 pd7) (B 8 (C 6 (a pd9 pd9) (k pd8 pd8)) (A 4 peA peA))))
abbrev Az:=A 81 (C 57 (A 12 (A 6 (l (c (l (d Jg qvQ) (t qvR (d (j qvS (j l5 WY)) qvQ))) qvU) (l qvU (k (c qvV qvV) (c (t (b qvW qvW) (k (d l5 l5) (a Ow Jh))) qvY)))) qv5) (A 6 (F 3 (c (l pcP (c (k (e r7 SR) (t pdV (a pA2 TT))) (b pdW (b pdW pdW)))) (c pcP (a (a qv6 qv6) (p Ue (c (d oG oG) GD))))) (F 3 (f (c (c pdY pdY) (c quZ (e r7 (e r7 (e r7 (e r7 pdY)))))) (b pdZ (b pdZ pdZ))) (F 3 (b pd0 (b pd0 pd0)) (F 3 (f qv9 qv9) (f (c (t a8 (y (o m3 kQ) hU)) NA) NB))))) qv5)) (A 18 (A 30 (f qwE (c (c (a (d qwG qwG) (a qq6 (d Dq Dq))) (b qwI qwI)) (b qwK qwK))) (F 15 qwN qwN)) (A 6 (F 3 qwE pd4) (F 3 pd4 pd4)))) rB5
abbrev qxS:=C 162 Ay Az
abbrev peB:=a l0 eT
abbrev qxT:=g e2 peB
abbrev peC:=a eZ eT
abbrev Jj:=j (a qxT qpU) (g (g e2 Oj) (a peC qpE))
abbrev qxU:=my 2 155 60
abbrev qxV:=my 2 78 30
abbrev qxW:=my 2 311 121
abbrev qxX:=a (a (d qxU qxU) (a FN (d qxV qxV))) (d qxW qxW)
abbrev qxY:=d qxX qxX
abbrev peD:=c Jj (c qxY qxY)
abbrev qxZ:=a qpH Qc
abbrev peE:=a (d (my 2 8 6) oH) qH
abbrev qx0:=a (a Yw qxZ) (a (a peE x1) x4)
abbrev qx1:=a nZ pFD
abbrev qx2:=a qx1 qx1
abbrev qx3:=D 693 (C 450 (C 162 I3 Az) (C 225 qxS qxS)) (C 351 (C 180 Az (C 162 (B 12 (l peD peD) (B 9 peD (u (l (a (a qx0 qx0) (a (a (a (a peE peE) qxZ) YG) (a qx2 qx2))) Jj) (l Jj Jj)))) Az)) (C 189 Az (C 126 Ay (C 63 Ay Ay))))
abbrev peF:=e (g (g E6 g6) Ag) (a qtV HF)
abbrev peG:=A 5 (j peF peF) (k peF (e (g (g g6 g6) Ag) (a HF pcJ)))
abbrev qx4:=B 18 peG (B 9 peG peG)
abbrev qx5:=e (mr 3 32) p38
abbrev qx6:=q qx5 qx5
abbrev peH:=m (a Uw (f (e oC p3G) F0)) qx6
abbrev qx7:=z peH peH
abbrev qx8:=g c4 c4
abbrev peI:=c pN pN
abbrev qx9:=my 7 21 21
abbrev qyA:=b (mz 7 21 7) qx9
abbrev peJ:=my 10 32 21
abbrev qyB:=m (b peJ (b peJ peJ)) qx6
abbrev Jk:=z (c (a (p (e qx8 d2) Xq) (c Rv Rv)) (e WE (a (e p81 (f l1 peI)) (c (d l3 pcB) (b qx9 qyA))))) qyB
abbrev Jl:=A 4 Jk (F 3 (F 1 Uf (c paA p08)) p4A)
abbrev qyC:=f (e oG p1L) i8
abbrev Jm:=a (a (a UC (d dS f2)) (d ptY EE)) p64
abbrev qyD:=q Jm Jm
abbrev qyE:=m Jm qyD
abbrev qyF:=mz 3 17 1
abbrev qyG:=b qyF qyF
abbrev qyH:=a (a (p x0 kE) (d qyG qyG)) (d US US)
abbrev peK:=a (a h9 d1) iK
abbrev peL:=b W8 p63
abbrev peM:=a (d peK peK) (d peL peL)
abbrev peN:=e (a peK peL) peM
abbrev AA:=q qyE (c qyH peN)
abbrev qyI:=mr 3 64
abbrev Jn:=b ER Qk
abbrev qyJ:=my 9 17 17
abbrev peO:=b qyJ (b (mz 9 17 9) qyJ)
abbrev qyK:=a (a (f n1 Jn) peO) (a peO peO)
abbrev qyL:=e qyI peM
abbrev peP:=q qyL qyL
abbrev AB:=B 4 (q qyE (e qyI qyK)) (m peP peP)
abbrev AC:=F 8 AB AB
abbrev qyM:=f peI peI
abbrev qyN:=c (k (a qyM qyM) (a (f (e pz7 bZ) Jn) (f Jn Jn))) (c peM peN)
abbrev qyO:=d GK GK
abbrev peQ:=f qyO qyO
abbrev qyP:=my 9 63 47
abbrev qyQ:=b qyP qyP
abbrev peR:=b (a (a (f iP (b VY (b VX VX))) peQ) (a peQ peQ)) (b qyQ qyQ)
abbrev qyR:=mz 8 30 2
abbrev qyS:=mz 8 15 2
abbrev qyT:=mz 8 9 2
abbrev qyU:=k (b qyR qyR) (k (b qyS qyS) (a (t sO (H 3 sT Lg)) (b qyT qyT)))
abbrev qyV:=my 7 63 18
abbrev peS:=mz 7 63 2
abbrev peT:=e Tt (b qyV peS)
abbrev qyW:=t (b nQ nQ) (t nQ p9X)
abbrev AD:=a lQ lQ
abbrev qyX:=d AD AD
abbrev qyY:=d qyX qyX
abbrev qyZ:=a AD AD
abbrev qy0:=d qyZ qyZ
abbrev qy1:=b MD f8
abbrev qy2:=r qy1 qy1
abbrev qy3:=a (r qyW (r qy2 qy2)) qyY
abbrev qy4:=A 6 (a (p (x y5 (o y5 (o y5 (o y5 qyW)))) qyY) (d qy0 qy0)) (k qy3 qy3)
abbrev qy5:=B 12 peR (E 9 qyU (D 9 peT qy4))
abbrev qy6:=mz 6 16 1
abbrev qy7:=mz 6 36 1
abbrev qy8:=b (my 6 16 16) (mz 6 16 6)
abbrev peU:=mz 6 31 1
abbrev qy9:=b peU (b peU peU)
abbrev qzA:=a qW (b IJ (b IJ IJ))
abbrev peV:=D 9 (b peT peT) qy4
abbrev qzB:=e (b mK mK) (e mK (e mK (d mK XI)))
abbrev qzC:=b qyU qzB
abbrev Jo:=x qzC qzC
abbrev qzD:=u Jo Jo
abbrev qzE:=F 25 (B 12 qy5 qy5) (B 12 (B 9 (w (e (k u1 (g Ww p7A)) (a (b (my 6 27 5) (a (p jE pR5) (b qy6 qy6))) (b (my 6 36 6) (b qy7 qy7)))) (d (a (a (a (f (e dV bY) dA) (b (my 6 8 8) (mz 6 8 6))) qy8) pX8) (a (d qy9 qy9) (a (a (d qW qW) pl4) (d qzA qzA))))) peV) qzD)
abbrev qzF:=d h6 oG
abbrev qzG:=a (a qzF qzF) (a (b Hl lY) pEL)
abbrev qzH:=my 5 63 13
abbrev qzI:=b qzH qzH
abbrev qzJ:=b qzI qzI
abbrev qzK:=b (e (j wV (j qK (D 2 (my 2 16 13) (g m9 m9)))) (c qzG qzG)) (d qzJ qzJ)
abbrev qzL:=j (a (a qwP mE) KE) (j KE (a (f (C 1 jY jY) oT) jQ))
abbrev qzM:=k qzL qzL
abbrev qzN:=a (a (E 1 pk2 qE) MY) jC
abbrev qzO:=my 2 63 7
abbrev Jp:=a (d qzO qzO) pDY
abbrev qzP:=c Jp Jp
abbrev qzQ:=c Jp (c qzP qzP)
abbrev qzR:=b (B 9 qzM (E 6 (j (g pI (a (a (d m5 oH) m1) jC)) (g qzN qzN)) qzM)) (b qzQ qzQ)
abbrev qzS:=my 4 31 9
abbrev qzT:=mz 4 15 1
abbrev qzU:=b qzT qzT
abbrev qzV:=p B3 bM
abbrev qzW:=a qzV mI
abbrev qzX:=my 4 32 8
abbrev qzY:=mz 4 32 1
abbrev peW:=b qzY qzY
abbrev qzZ:=a (E 2 qzS (j (d qzU qzU) (w qzW qzW))) (e qzX (d peW peW))
abbrev qz0:=my 7 63 46
abbrev qz1:=b qz0 qz0
abbrev qz2:=my 4 7 5
abbrev qz3:=Z 12 0 0 (V (U bM)) (U (V (U bM)))
abbrev peX:=f qz3 qz3
abbrev peY:=a peX peX
abbrev peZ:=a wM wM
abbrev qz4:=a (a (a (O 1 j2 k1) wM) peZ) (a peZ peZ)
abbrev pe0:=f wO wO
abbrev pe1:=a pe0 pe0
abbrev qz5:=a (a (a (v (d pJ iQ) wO) pe0) pe1) (a pe1 pe1)
abbrev qz6:=A 5 (q (m qzZ qzZ) (e (a (C 1 qzS (a (a H6 mI) (b W1 W1))) (b qzX peW)) (b qz1 qz1))) (m (m (a (a (a (b (e RG eN) (b qz2 qz2)) peX) peY) (a peY peY)) (w qz4 qz4)) (q qz5 qz5))
abbrev pe2:=my 5 15 12
abbrev pe3:=my 6 16 5
abbrev qz7:=my 4 5 0
abbrev qz8:=p aP (b qz7 qz7)
abbrev qz9:=b (mr 8 8) (r (d V1 wM) (d qz8 qz8))
abbrev qAA:=g qz9 qz9
abbrev qAB:=u (D 7 (e p8V (b (b peS peS) (b qyV (e iM (e iM yR))))) (A 4 (t (a (b pe2 pYT) KR) (k (b (e d9 (d d9 d9)) RK) (o pe3 (o pe3 (o pe3 (a pFS e1)))))) (j qAA qAA))) Jo
abbrev qAC:=B 13 qAB qAB
abbrev qAD:=F 91 (F 49 qzE qzE) (B 52 (B 20 (B 15 (j qzK qzK) qzR) (C 10 qz6 qz6)) (A 26 qAC qAC))
abbrev qAE:=a a5 KA
abbrev qAF:=d qAE qAE
abbrev qAG:=my 8 16 2
abbrev qAH:=g (a (n eH (b (mz 8 12 1) (c qAF qAF))) (f Cr Cr)) (a (f (e pUC gG) Cr) (b (mz 8 16 1) (b qAG qAG)))
abbrev pe4:=B 9 (D 2 qzB (C 1 qAH qAH)) peV
abbrev qAI:=F 23 (B 11 pe4 pe4) (B 12 pe4 qzD)
abbrev qAJ:=u peV Jo
abbrev qAK:=B 30 (B 15 (a peR peR) qzR) (A 15 qAJ qAJ)
abbrev pe5:=B 45 qAK qAK
abbrev qAL:=e (mz 2 18 2) aR
abbrev qAM:=a k9 k9
abbrev Jq:=d qAM qAM
abbrev qAN:=j (a (a rJ cQ) (d qAL qAL)) (j Jq (j cQ (T 2 oT p98)))
abbrev qAO:=c qAN (b mJ mJ)
abbrev qAP:=p CQ pyE
abbrev qAQ:=a qAP qAP
abbrev pe6:=e yE (a (a (p CQ Z8) (c Jq Jq)) qAQ)
abbrev qAR:=c qAO pe6
abbrev qAS:=g By Vf
abbrev qAT:=d i6 i6
abbrev qAU:=e (w qAS qAS) (d qAT qAT)
abbrev pe7:=l (d yE yE) (t yE qAN)
abbrev qAV:=c pe7 pe6
abbrev qAW:=F 6 (m qAR (c qAU pe6)) (l qAR qAV)
abbrev Jr:=e dU e9
abbrev Js:=c e9 e9
abbrev r9:=c mJ mJ
abbrev AE:=c (c (c (j (g jX rO) (q G0 G0)) mJ) r9) (c r9 r9)
abbrev qAX:=F 3 (l (a (f (c Os e9) (c Op (c f3 Jr))) (f Js Js)) (c (c (l cR (j (g hO gO) pqZ)) Tq) r9)) AE
abbrev qAY:=d hP hP
abbrev qAZ:=e qAY cQ
abbrev qA0:=n mL qAZ
abbrev qA1:=p YA qA0
abbrev qA2:=f qA1 (b (mz 12 15 11) (c G3 w0))
abbrev pe8:=p qnO (f cQ (b H8 H8))
abbrev qA3:=a (p xL cW) pzR
abbrev qA4:=e gK HI
abbrev qA5:=e gK qA4
abbrev qA6:=c qA4 (c q3 qA5)
abbrev qA7:=my 2 19 14
abbrev qA8:=E 1 qA7 pV0
abbrev qA9:=D 2 F7 pJU
abbrev qBA:=c (j (d qA8 o7) qA9) (d SG SG)
abbrev AF:=e gK qA5
abbrev pe9:=l (b qA6 qA6) (c qBA (b AF AF))
abbrev qBB:=my 2 38 29
abbrev qBC:=d z8 z8
abbrev qBD:=b (my 4 38 34) qBC
abbrev qBE:=c (e (E 1 qBB (w qBB (a (T 1 a7 c9) iN))) (b pa1 (e z8 qBC))) (c qBD qBD)
abbrev qBF:=mr 2 16
abbrev qBG:=b (c (e qBF eB) (e hG jV)) (p Eg V6)
abbrev qBH:=a bM cD
abbrev qBI:=d qBH qBH
abbrev qBJ:=c qBI qBI
abbrev pfA:=a Ys Ys
abbrev qBK:=b (my 4 10 9) pv7
abbrev qBL:=c qBK qBK
abbrev qBM:=f qBL qBL
abbrev Jt:=c CR qm3
abbrev Ju:=f d6 Jt
abbrev AG:=p oR bM
abbrev pfB:=v kF (e kF qC)
abbrev qBN:=v qa7 (v AG pfB)
abbrev pfC:=z (c (a qBG (f qBJ qBJ)) (e (a pfA (d Vk Vk)) qAQ)) (z (f qBM qBM) (z (b Ju Ju) (F 1 qBN qBN)))
abbrev pfD:=b r9 r9
abbrev qBO:=c qAU pfD
abbrev qBP:=c cR (c cR (e q8 (c cR cR)))
abbrev qBQ:=F 3 AE AE
abbrev qBR:=A 45 (A 22 (A 12 qAW (C 6 qAX qAX)) (B 11 (A 6 (k (m (a qA2 qA2) (j (c pe8 pe8) (f (m Jq (C 1 qA3 qA3)) (f HD HD)))) pe9) (k pe9 pe9)) (A 6 (k (q qBE qBE) pfC) (k pfC pfC)))) (A 23 (A 11 qAW (F 5 (o AE AE) (l qBO (c pe7 (b qBP qBP))))) (A 11 (C 6 qBQ qBQ) (F 5 (l (c qAO pfD) (c pe7 pfD)) (l qBO qAV))))
abbrev sA:=mz 9 63 9
abbrev qBS:=b sA (b sA (b sA (b sA (b sA (b sA (my 9 63 63))))))
abbrev qBT:=mz 7 126 6
abbrev pfE:=b qBT qBT
abbrev qBU:=a (a (a pqX aK) aD) aL
abbrev qBV:=g Bu pVA
abbrev qBW:=a vZ bU
abbrev Jv:=mz 7 63 6
abbrev pfF:=b Jv Jv
abbrev qBX:=b Jv (b pfF pfF)
abbrev Jw:=a qBX qBX
abbrev qBY:=d (C 7 pfE (E 5 (g qBU qBU) (C 5 (my 5 126 102) (l (g qBV qBV) (g (g (g hO vZ) qBW) (g PR qBW)))))) Jw
abbrev qBZ:=B 7 (a qBS qBS) qBY
abbrev AH:=mz 19 63 16
abbrev qB0:=e gA prC
abbrev qB1:=b AH (c (c M3 M3) (c M2 qB0))
abbrev qB2:=b (b AH AH) (b AH (b AH qB1))
abbrev Jx:=a qB2 qB2
abbrev qB3:=c qBZ Jx
abbrev qB4:=B 7 Jx (c qBY (d Jw Jw))
abbrev qB5:=g (a ppI fG) G0
abbrev qB6:=q qB5 qB5
abbrev qB7:=b Jv pfF
abbrev qB8:=a qB7 qB7
abbrev qB9:=d (b (B 4 (g (g (g hO GZ) Vf) (g By pUD)) (j qB6 qB6)) qB8) Jw
abbrev qCA:=c cR mJ
abbrev qCB:=b (a qCA qCA) qB8
abbrev qCC:=c qB9 (d qCB qCB)
abbrev qCD:=b (my 7 126 108) (b pfE pfE)
abbrev qCE:=B 7 Jx (c qB9 (d qCD qCD))
abbrev qCF:=g bP gO
abbrev pfG:=j qCF RH
abbrev pfH:=b wX wX
abbrev AI:=d wX pfH
abbrev AJ:=e jB AI
abbrev Jy:=c (e pfG AI) AJ
abbrev pfI:=d wX jB
abbrev pfJ:=b (mz 6 63 5) prA
abbrev qCG:=c pfI pfJ
abbrev qCH:=b (mz 5 63 4) pq9
abbrev qCI:=c qCH qCH
abbrev qCJ:=d PW pfH
abbrev qCK:=c qCJ pfJ
abbrev qCL:=c Jy (c AJ AJ)
abbrev pfK:=c (e PW AI) pfJ
abbrev qCM:=c Jy pfK
abbrev qCN:=A 9 (F 3 (c (l (b qnS qB0) Jy) (c qCG qCI)) (l (c qCK prD) qCL)) (F 3 (l (l qCG Jy) qCL) (l (c qCK qCI) qCM))
abbrev qCO:=b (mz 9 63 7) (c pq8 prB)
abbrev qCP:=a CU aD
abbrev pfL:=a AI AI
abbrev qCQ:=l (a qCO qCO) (c (e (g (g qCF qCP) (g T9 qCP)) pfL) (a AJ AJ))
abbrev qCR:=b pEB pEC
abbrev pfM:=a qCR qCR
abbrev qCS:=e pfG qCJ
abbrev qCT:=d pfG pfH
abbrev qCU:=u qCQ (u (a pfK pfK) (c (k qCT qCT) (c pfL pfL)))
abbrev qCV:=l qB1 qCM
abbrev qCW:=my 126 311 274
abbrev qCX:=b qCW qCW
abbrev pfN:=my 3 621 589
abbrev AK:=j (a (g Am (a xK eT)) (a (a DJ eT) psO)) (g (g Am (a (a (a prS a9) iA) eT)) (a (a zR eT) Fs))
abbrev AL:=E 6 pfN (x AK AK)
abbrev qCY:=my 2 155 70
abbrev qCZ:=my 2 20 7
abbrev qC0:=a kB (d qCZ qCZ)
abbrev qC1:=my 2 311 140
abbrev qC2:=a f3 (a paH paH)
abbrev Jz:=a e3 (a qC2 qC2)
abbrev AM:=g (a (g d4 (a xP gL)) Jz) (g Jz (a IZ pIN))
abbrev pfO:=E 2 (a (a (d qCY qCY) (a p4Y (a p40 qC0))) (d qC1 qC1)) AM
abbrev qC3:=a (a (a Ry (a (b (my 4 8 5) (e dM kM)) Hp)) Fw) (a Fw Fw)
abbrev qC4:=E 9 AL (x AL (w pfO (g (a pE9 qC3) (g qC3 (a (a (g (a e4 (p iY Wy)) (d pHM (b VK VK))) Fy) pE8)))))
abbrev pfP:=B 5 (m AM AM) (l AM AK)
abbrev qC5:=B 9 pfP pfP
abbrev qC6:=B 15 (D 6 AL AL) qC4
abbrev qC7:=d (E 5 (g (g qmP o5) qmS) (k (g (a OJ DR) pwJ) qb2)) (a (a (a l7 l7) FM) (a xW xW))
abbrev qC8:=T 0 (a (y rT rR) rU) (a rU rU)
abbrev qC9:=m aC (g LX v6)
abbrev qDA:=a qq3 gF
abbrev qDB:=a rT pcH
abbrev qDC:=a qDB qDB
abbrev qDD:=a qDC qDC
abbrev JA:=a z5 xV
abbrev qDE:=a Ah JA
abbrev qDF:=g (a gC b4) eZ
abbrev qDG:=a Zj Zj
abbrev qDH:=a nP nP
abbrev qDI:=a (Z 30 0 0 (U (V (U FG))) Lu) (d qDH qDH)
abbrev qDJ:=a Il Il
abbrev qDK:=e (m qDF qDF) (a (a (d qDG qDG) qDI) (d qDJ qDJ))
abbrev qDL:=mz 6 39 5
abbrev pfQ:=b qDL qDL
abbrev qDM:=j (d (b (l e0 (j (g Uh pU) (g iO iO))) pfQ) (b pfQ pfQ)) xU
abbrev qDN:=A 5 qDK (j (j pGC (j X6 qb5)) xU)
abbrev pfR:=A 18 (A 9 (A 5 qDK qDM) qDN) (A 9 qDN (A 4 qDM (j xU xU)))
abbrev pfS:=B 36 pfR pfR
abbrev qDO:=x pfN (o pfN AK)
abbrev qDP:=my 2 621 589
abbrev qDQ:=my 2 155 45
abbrev qDR:=a Yv (d qDQ qDQ)
abbrev qDS:=a pa8 pa8
abbrev qDT:=a (a (a qoL An) IK) (a (b (mz 4 38 1) (d x7 x7)) (a An qDS))
abbrev qDU:=e u8 (d zW zW)
abbrev qDV:=a (v e8 Ts) qDU
abbrev qDW:=b yQ rE
abbrev qDX:=a qfQ IL
abbrev qDY:=a qoQ (a IP O4)
abbrev qDZ:=E 1 (E 2 qDP (D 2 qDP AM)) (g (d (d qDR qDR) (a qDT qDT)) (g (a (a (a qDV qDV) (a (e qoO (d paT paT)) (a qDU (p (W 0 yQ qDW) p4)))) (d (d qDX qDX) (a qDY qDY))) (a (d (g (d o8 x7) (a (a (b (mr 4 10) CM) lK) (b (mz 4 20 1) HW))) (d (my 3 78 52) (a Fx Fx))) (e qoT (d paV paV)))))
abbrev pfT:=my 9 621 589
abbrev pfU:=C 9 pfT (C 9 pfT pfP)
abbrev qD0:=b Ir e7
abbrev pfV:=g (a pB3 (d (a dC iJ) Tv)) (a (g n0 (a (a (v A8 qB) fS) hQ)) qD0)
abbrev qD1:=a (g n0 (a (C 1 C3 (a D0 b7)) (n fQ pB1))) qD0
abbrev qD2:=D 4 (k (g pfV pfV) (j pfV (g qD1 qD1))) (C 2 pfO pfO)
abbrev JB:=g E5 dE
abbrev pfW:=a dE gL
abbrev qD3:=g JB pfW
abbrev qD4:=a qj0 xV
abbrev qD5:=C 1 ES x8
abbrev JC:=a s8 s8
abbrev qD6:=a JC JC
abbrev pfX:=g qcY (b (a (p pl0 CL) ZX) Il)
abbrev pfY:=D 5 (d (m qD3 qD3) (a (a (a z5 z5) JA) (a qD4 qD4))) (k (a (a (a (G 2 ES (L 1 qD5 qD5)) qcU) (d JC JC)) (d qD6 qD6)) (g qcW pfX))
abbrev qD7:=d (q pfW pfW) (a JA JA)
abbrev qD8:=b p44 WQ
abbrev JD:=C 36 pfT (A 18 (A 9 pfY pfY) (A 9 pfY (D 5 (j qD7 qD7) (j (a (k (d Uz Uz) (k (d yP yP) (a (o fA (o fA (X 3 0 3 fA (V pRC)))) Ti))) (d qD8 qD8)) (g pfX pfX)))))
abbrev qD9:=a z0 eT
abbrev qEA:=a qtP d0
abbrev qEB:=a d0 d0
abbrev pfZ:=d (g (g lG xK) qD9) (a qEA qEB)
abbrev qEC:=g zR zR
abbrev JE:=a mG d0
abbrev qED:=D 45 (D 21 qDZ (D 9 (E 9 AK (A 5 (j pfZ pfZ) (k pfZ (d (g qEC qD9) (a JE qEB))))) qD2)) (D 36 pfU JD)
abbrev qEE:=d (g (g lG l0) peB) qeS
abbrev qEF:=A 5 (j qEE qEE) (k (d (g (g lG z0) peB) (a qEA Ym)) (d (g qEC peC) (a Ym JE)))
abbrev pf0:=E 18 (my 3 621 579) (B 9 qEF qEF)
abbrev qEG:=a (e (my 4 19 16) rI) qrP
abbrev qEH:=g I2 I2
abbrev pf1:=j (a (a qrM (b X0 X0)) qEG) qEH
abbrev qEI:=A 6 (k pf1 pf1) (k pf1 (g qEH (a I2 qEG)))
abbrev qEJ:=y dH aH
abbrev qEK:=a o8 (T 0 gM (a qEJ qEJ))
abbrev pf2:=my 3 621 192
abbrev qEL:=a (a pr8 eU) mG
abbrev JF:=g paB paB
abbrev qEM:=a qeR pcJ
abbrev qEN:=a (d (g bM Sc) D4) mE
abbrev qEO:=e (my 2 78 69) pCE
abbrev qEP:=a (g (b Pm Pm) (a qEN qj9)) (d qEO qEO)
abbrev qEQ:=w qEP qEP
abbrev qER:=my 2 77 7
abbrev qES:=d (a (d qER qER) RA) YH
abbrev qET:=my 2 77 70
abbrev qEU:=e qET (d qET iT)
abbrev qEV:=a dE aC
abbrev qEW:=g iT qEV
abbrev qEX:=g (q qEW qEW) (g (c iT iT) (a p5Q Hg))
abbrev qEY:=o (my 4 311 276) (d qhH (a (a bQ (a lB aB)) (a iC paW)))
abbrev qEZ:=x qEY qEY
abbrev qE0:=D 24 (A 8 (k (j (e (g (a rQ dC) g6) (c qEL qEL)) JF) (e (j (g (a dC dC) g6) (g Ai Ai)) (c qEM qEM))) (A 4 (j (e (g (a rQ c6) Ai) (c ZP ZP)) JF) (j JF JF))) (A 12 (D 8 (j qEQ qEQ) (D 6 (D 2 (a qES qES) (g (g qEU (a (d pO FR) YE)) (g qEU (a (g Sb (a (a B4 cD) gD)) YE)))) (o qEX qEX))) (D 6 qEZ qEZ))
abbrev qE1:=d Fe Fe
abbrev qE2:=d q7 q7
abbrev pf3:=g HQ pwH
abbrev qE3:=g gZ No
abbrev AN:=g qpC (a (a C4 aC) rY)
abbrev qE4:=w AN AN
abbrev qE5:=a VG (a fS o1)
abbrev qE6:=a (a qE5 qE5) lC
abbrev qE7:=g qE6 (a (g n0 (d (a qE a8) pxY)) yH)
abbrev pf4:=a (g n0 (a TX hQ)) yH
abbrev qE8:=k (g qE7 qE7) (j (g qE6 pf4) (g pf4 pf4))
abbrev pf5:=D 5 qE8 qE8
abbrev qE9:=g d5 (a HY aC)
abbrev JG:=a Ye g0
abbrev qFA:=a pCV aC
abbrev qFB:=a I1 g0
abbrev qFC:=v jR oT
abbrev pf6:=n uZ (f qFC qFC)
abbrev qFD:=a (a (n (G 1 a4 k1) (e CP kT)) pf6) (a pf6 pf6)
abbrev qFE:=g qFD qFD
abbrev qFF:=a Sz lU
abbrev qFG:=a qFF (d i4 i4)
abbrev qFH:=A 6 (E 1 (g pHR qmZ) (a (g Iu (a (a pnF lU) P6)) (d xE xE))) (k (k ql5 (a (t i4 SA) zQ)) (E 2 (a qo7 pbV) (g qFG qFG)))
abbrev pf7:=C 9 qFH qFH
abbrev qFI:=B 36 (D 18 (A 7 (E 4 (g (w qE9 qE9) (g Fe (a pf3 q7))) (k (a (g pIW pb5) qdF) (j SI (g JG JG)))) (A 4 (j (E 1 (d qFA qFA) SI) (E 2 (a q7 Pd) (g qFB qFB))) (j qFE qFE))) pf7) (D 18 pf7 pf7)
abbrev pf8:=C 136 (B 20 (E 10 (A 4 (j (j qE1 (j qE2 (w pf3 pf3))) (j qE1 (j qE2 (C 1 qE3 qE3)))) (D 2 qE4 qE4)) pf5) (B 10 pf5 pf5)) (C 68 qFI qFI)
abbrev rC7:=B 687 (C 282 (C 279 (B 54 (B 36 (E 15 AL qC4) (C 18 qC5 (C 18 (my 18 621 589) qC5))) (B 27 qC6 qC6)) (B 144 (B 72 (B 36 (A 14 (A 6 qC7 (D 6 (c qC8 qC8) (k (e (j (a (g pQU iO) gZ) qC9) (a (a qDA qDA) mN)) (e (g Io (g gZ Sf)) (a Y6 mN))))) (A 7 qC7 (D 7 (c qDD qDD) (k (e (j Io Io) (a Ah Ah)) (e (g qC9 (g z4 Sf)) qDE))))) pfR) pfS) (B 72 pfS pfS))) (B 138 (C 117 (B 18 (l (x qDO qDO) qDZ) (B 9 pfU pfU)) (B 72 (E 36 qD2 JD) (B 36 JD JD))) (B 69 qED qED))) (B 348 (D 174 (D 78 (D 45 (C 24 pf0 (E 24 (my 4 621 579) (B 12 qEI qEI))) (C 27 pf0 (C 18 (c qk7 (d (d (my 3 621 261) (a qpI (a pa4 (d (my 2 156 111) (a qEK qEK))))) (d pf2 (b pf2 pf2)))) pf0))) (D 39 qE0 qE0)) pf8) (D 174 pf8 pf8))
abbrev qFJ:=j (g tR A9) qa8
abbrev qFK:=a (a gB pKW) pKY
abbrev qFL:=e qFK kV
abbrev qFM:=a (f pvZ (c (e dU Os) Jr)) (b (mz 19 32 19) (my 19 32 32))
abbrev qFN:=e (my 2 16 11) W4
abbrev qFO:=a y4 (e (my 2 32 22) (a qFN qFN))
abbrev qFP:=A 9 (F 3 (c (c (c qFJ u0) rW) (c (c qFL qFL) (a (a (p r2 qw5) (b (mz 11 16 11) (my 11 16 16))) (b (mz 11 32 11) (my 11 32 32))))) (l qFM (c (c (t qFK CV) u0) rW))) (F 3 (c (c (l CV (l kV qFJ)) rW) (c rW rW)) (l qFM (c pq2 (c qFO qFO))))
abbrev qFQ:=my 7 155 70
abbrev AO:=my 2 155 85
abbrev qFR:=g e3 SQ
abbrev JH:=q qFR qFR
abbrev pf9:=e vG E5
abbrev qFS:=b (my 4 38 38) (mz 4 38 4)
abbrev qFT:=c (g pf9 (E 1 yS k7)) (a (e vG qFS) (e yS UH))
abbrev AP:=f d6 d6
abbrev qFU:=f (f B4 iV) cX
abbrev qFV:=c e3 qtS
abbrev pgA:=c I9 I9
abbrev qFW:=a qFV (a pgA pgA)
abbrev qFX:=c (g JB SQ) qFW
abbrev qFY:=m qFX qFX
abbrev qFZ:=B 4 qFY qFY
abbrev qF0:=g (e ZZ Z0) (a (g tW (a pGY mP)) e7)
abbrev qF1:=q qF0 qF0
abbrev qF2:=j (g tR rO) pzN
abbrev sB:=my 2 63 36
abbrev JI:=e sB y9
abbrev AQ:=c bW (c y9 y9)
abbrev pgB:=c (c qF2 JI) AQ
abbrev qF3:=e sB bW
abbrev qF4:=c qF3 qF3
abbrev pgC:=c JI JI
abbrev JJ:=c (e sB qF4) (c bW pgC)
abbrev qF5:=c (c (E 1 sB nA) JI) (e sB AQ)
abbrev qF6:=c qF2 zA
abbrev JK:=l JJ (c qF6 AQ)
abbrev pgD:=c pgB (c qF4 (c bW (c zA zA)))
abbrev qF7:=F 3 JK pgD
abbrev qF8:=A 6 (F 3 (m JJ (c (c (E 2 sB (g (g hE m6) hK)) zA) pgC)) (l JJ (c qF6 pgC))) (F 3 pgD pgD)
abbrev pgE:=my 2 155 90
abbrev qF9:=e pgE (e pgE jG)
abbrev qGA:=a pEV aN
abbrev qGB:=c qGA qGA
abbrev qGC:=c mD mD
abbrev qGD:=e qC0 (c oX oX)
abbrev qGE:=my 5 8 3
abbrev qGF:=f pO2 (b qGE qGE)
abbrev qGG:=g e9 (a qGF d6)
abbrev qGH:=m qnH (q qGG qGG)
abbrev qGI:=g WZ xK
abbrev qGJ:=c z3 z3
abbrev sC:=c bB Ef
abbrev pgF:=f sC sC
abbrev qGK:=g r0 (f (f qGF Yt) pgF)
abbrev qGL:=B 5 (j qGH qGH) (m (c (c (t (my 2 78 45) qGI) qGC) (a qGJ qGJ)) (g qGK qGK))
abbrev qGM:=A 18 (B 10 (B 5 (c (c (g (g lH iG) l2) (e pgE Ik)) (c qF9 qF9)) Al) (B 5 (k (m (c qGB qGB) (m (e (my 2 77 45) (a pf9 qiK)) (q Ey Ey))) (c (c (g Ze xZ) qGC) (a qGD qGD))) Al)) (A 9 qGL qGL)
abbrev pgG:=a r0 r0
abbrev qGN:=c pgB (c AQ AQ)
abbrev qGO:=y dN a1
abbrev qGP:=c Lo Lo
abbrev pgH:=c qGP qGP
abbrev pgI:=c Q4 Q4
abbrev qGQ:=f (c (g S3 (f (c qGO (f fY bL)) pgH)) pgI) (c pgI pgI)
abbrev qGR:=g qGQ qGQ
abbrev qGS:=a bI fN
abbrev qGT:=c qGS qGS
abbrev pgJ:=c qGT qGT
abbrev qGU:=f pCM qm1
abbrev qGV:=a iS Rn
abbrev qGW:=c qGV qGV
abbrev qGX:=f pgF pgF
abbrev qGY:=mr 2 40
abbrev qGZ:=c YR YR
abbrev pgK:=c qGZ qGZ
abbrev qG0:=a qGU paG
abbrev qG1:=c qG0 qG0
abbrev pgL:=c Y0 Y0
abbrev qG2:=a (f (f (a D0 oR) Hu) pgL) (f pgL pgL)
abbrev qG3:=c o8 (a lJ lJ)
abbrev pgM:=e yS aN
abbrev pgN:=e (my 2 155 82) (a (a pf9 pgM) Tx)
abbrev qG4:=g e3 (a (a (a qGO bN) C2) gL)
abbrev qG5:=m pgN (q qG4 qG4)
abbrev qG6:=g (e Iz (e Iz qFV)) (a (a (a (f (Z 1 1 0 qcE (V bK)) cX) d6) paC) AF)
abbrev qG7:=q qG6 qG6
abbrev qG8:=mz 9 9 3
abbrev qG9:=c E9 E9
abbrev qHA:=f qG9 qG9
abbrev qHB:=my 8 9 3
abbrev qHC:=f IB d6
abbrev JL:=a qHC AP
abbrev qHD:=a Ju Ju
abbrev JM:=a JL qHD
abbrev qHE:=a Bu a3
abbrev qHF:=c qHE qHE
abbrev qHG:=c G5 (c qHF qHF)
abbrev qHH:=a A4 A4
abbrev qHI:=a qHH qHH
abbrev pgO:=c (c (c (E 2 (my 2 63 41) (g (g cB m6) pXB)) (a (a GB (a Hu Hu)) qHI)) JM) (c JM JM)
abbrev rDU:=A 105 (C 45 (A 30 (B 15 qFP qFP) (B 15 (B 8 (B 5 (m (b qFQ qFQ) (m (e AO (e AO Jz)) JH)) (k (q qFT qFT) (g (j Js (z AP (F 1 qFU qFU))) (g Js (f (f (f (n Md (e pjX jE)) xG) (f lS lS)) AP))))) qFZ) (B 8 (B 4 (c (t AO (l Jz (j (g qFS HO) (g z2 z2)))) (e AO (e AO qFW))) (m qF1 qF1)) qFZ))) (A 22 (F 12 (u (j (c pgB JJ) (q qF5 qF5)) (k JK JK)) (F 6 qF7 qF7)) (B 11 qF8 qF8))) (C 35 (B 35 qGM qGM) (B 17 (A 9 (A 6 (F 3 (f (c (c (e vG (b (mz 5 38 5) (my 5 38 38))) (a Jr Jr)) pgG) (c pgG pgG)) JK) (F 3 qGN qGN)) (B 5 (j qGR qGR) (j (j (c (g (c (e QW (b (my 6 18 18) (mz 6 18 6))) (f wZ wZ)) (f (f (f BX gW) pgJ) qGU)) (c qGW qGW)) (m (a qGX qGX) (m (b (my 8 40 40) (mz 8 40 8)) (m (b (my 4 40 40) (mz 4 40 4)) (m Nq (w qGY qGY)))))) (j (f (f (c pgK pgK) (c pgK (c Dd qhR))) qG1) (z qG1 (q qG2 qG2)))))) (A 9 (B 4 (m (m (a (a qG3 (e yS (c pgM pgM))) (c qf5 (a HI HI))) qG5) (m (c pgN pgN) qG5)) (m qG7 qG7)) (A 4 (z (m (c (g (a (p qhQ (b qG8 qG8)) qHA) (a (f (f VQ lS) (b qHB qHB)) qHA)) JM) (q qHG qHG)) pgO) (z pgO pgO)))))
abbrev qHJ:=b pzS PS
abbrev pgP:=c qHJ qHJ
abbrev qHK:=my 15 41 41
abbrev JN:=my 3 77 26
abbrev pgQ:=mz 3 41 1
abbrev qHL:=l (a r5 dD) (t JN (t JN (a (a (a (o qQ h4) qP) xO) (d pgQ (b pgQ pgQ)))))
abbrev pgR:=my 8 77 51
abbrev qHM:=mr 3 77
abbrev pgS:=my 3 38 13
abbrev qHN:=e qHM (a (e pgS (c r5 r5)) (e i2 p5G))
abbrev qHO:=q qHN qHN
abbrev pgT:=my 15 77 51
abbrev qHP:=e pgS r5
abbrev qHQ:=a qHP Fu
abbrev qHR:=c (d qHM (b JN JN)) (a (e pgS qHP) (e pE7 dD))
abbrev qHS:=q qHR qHR
abbrev qHT:=e pA5 EU
abbrev qHU:=f Jt (c mP mP)
abbrev qHV:=c Qw Qw
abbrev fB:=my 2 15 10
abbrev qHW:=a (a GB qy8) qHI
abbrev qHX:=c (c jD (a (a (e fB jX) (e p74 (c a2 a2))) KS)) (c qHW qHW)
abbrev qHY:=j (c (c (l qHT (l EU (j (g tR p73) (g rO rO)))) (a (a (b (my 10 15 15) (mz 10 15 10)) qHU) (a AP AP))) (c qHT (c qHV qHV))) (q qHX qHX)
abbrev qHZ:=b (mz 5 12 5) (my 5 12 12)
abbrev pgU:=b qHZ qHZ
abbrev qH0:=d iA iA
abbrev qH1:=d qH0 qH0
abbrev qH2:=d aX aX
abbrev qH3:=mz 10 10 10
abbrev qH4:=p ZX (X 0 0 0 qH3 (V qH3))
abbrev qH5:=b qH4 qH4
abbrev pgV:=e pCL pv1
abbrev qH6:=d pgV pgV
abbrev qH7:=c qH6 qH6
abbrev JO:=b mP mP
abbrev qH8:=a qH7 (c JO JO)
abbrev qH9:=f Jt Jt
abbrev qIA:=f qH9 qH9
abbrev qIB:=m IF (m (d F7 F7) qA9)
abbrev qIC:=z (b qIA qIA) qIB
abbrev JP:=e IL bR
abbrev qID:=d JP JP
abbrev qIE:=a sC sC
abbrev qIF:=a (a (e (a Gl oU) (b gS (b gS (f aG (b wA wA))))) (b sC sC)) (b qIE qIE)
abbrev qIG:=n EJ qC
abbrev qIH:=c qIG qIG
abbrev qII:=a paG qHU
abbrev qIJ:=my 5 19 13
abbrev qIK:=b qIJ pCR
abbrev qIL:=d HV (b z6 z6)
abbrev qIM:=r qIL qIL
abbrev JQ:=e FU (c FV FV)
abbrev qIN:=b JQ JQ
abbrev AR:=d qIN qIN
abbrev pgW:=c (o (e (my 3 39 14) (b (my 7 39 38) (a (p CN t7) (b (mz 7 22 7) (my 7 22 22))))) qBA) AR
abbrev pgX:=l (c (d (g qeV (c (g d1 qwW) qfA)) (a (e qIJ (d qIK qIK)) (a qIM qIM))) AR) pgW
abbrev qIO:=e (my 3 19 8) Gc
abbrev qIP:=d ppE eP
abbrev qIQ:=d qIP qIP
abbrev qIR:=a qg0 gD
abbrev qIS:=d qIR qIR
abbrev qIT:=c qIS qIS
abbrev qIU:=c RE RE
abbrev qIV:=F 5 pgX (m (c (b (k (c qIO qIO) (a (l pEP (t IU (t IU (k a6 py9)))) qp7)) (c qIQ qIQ)) AR) (b VB (a (c qIT qIT) (c qIU qIU))))
abbrev pgY:=my 5 7 3
abbrev JR:=b pgY (b pgY pgY)
abbrev JS:=f JR JR
abbrev qIW:=a JS JS
abbrev pgZ:=mz 7 39 3
abbrev qIX:=b pgZ (b pgZ pgZ)
abbrev rD7:=F 35 (C 21 (F 7 (B 4 (l (a (a (f (e bP (d yJ yJ)) pgP) (f pgP pgP)) (b qHK (b (mz 15 41 15) qHK))) (c qHL (b pgR (b pgR pgR)))) (m qHO qHO)) (B 4 (l (b pgT (b pgT pgT)) (c qHL (c qHQ qHQ))) (m qHS qHS))) (B 11 (C 5 qHY qHY) (A 5 (F 3 (l (e w9 (a (f (c (d (b E2 E2) hI) pgU) (c pgU pgU)) (c qH1 qH1))) (c (t w9 (o (my 5 39 36) (e pPR l9))) (a qnP (c T8 T8)))) (z (f (f (e (a (n c3 EJ) Jh) (a (f qH2 qH2) pfB)) qH5) (c qH8 qH8)) qIC)) (F 3 (m (c (e JP (d JP w9)) (c qID qID)) (q qIF qIF)) (z (c (a (f (e (H 1 qB (C 1 Ql rG)) (b Hi (e f0 Qt))) qH7) (f qIH qIH)) (b qII qII)) (z (c IF IF) qIB)))))) (F 17 (F 9 qIV qIV) (B 9 (A 4 pgX pgX) (l (k pgW pgW) (c (x (a JQ JQ) (a (a (a (r (o (my 6 7 4) (f (G 2 sI (L 1 sI sI)) yC)) (d JR JR)) (b JS JS)) (b qIW qIW)) (b qIX qIX))) (a AR AR)))))
abbrev qIY:=c qU qU
abbrev qIZ:=b (my 9 39 37) (a (a wZ wZ) (b (mz 9 21 9) (my 9 21 21)))
abbrev qI0:=a j5 j5
abbrev qI1:=g pE2 (a (a (a (e (mr 3 9) (p Tz pE3)) j5) qI0) Fu)
abbrev qI2:=q qI1 qI1
abbrev qI3:=n bG H8
abbrev qI4:=b (my 7 39 37) (a (a qI3 qI3) qyA)
abbrev qI5:=B 4 (a (e qT qIY) (e (my 3 78 30) (a qI4 qI4))) (C 4 (my 8 155 147) (m JH JH))
abbrev qI6:=f (e f2 p0Z) e5
abbrev qI7:=a (d iK iK) (b WL IV)
abbrev qI8:=c qI7 qI7
abbrev pg0:=my 8 39 24
abbrev qI9:=p aE jE
abbrev qJA:=a (a qI9 qI9) Rm
abbrev qJB:=d qJA qJA
abbrev pg1:=c qJB qJB
abbrev pg2:=d qT qT
abbrev qJC:=m (c pg2 pg2) (m pg2 (C 2 (my 4 77 73) (q JB JB)))
abbrev qJD:=e OR q9
abbrev pg3:=c qJD qJD
abbrev qJE:=a (f (n hS p4N) pg3) (f pg3 pg3)
abbrev pg4:=e qN (d l3 (b l3 l3))
abbrev qJF:=e qN pg4
abbrev qJG:=c qsT qJF
abbrev qJH:=c Xm Xm
abbrev qJI:=c sZ sZ
abbrev qJJ:=F 3 (f (c qJE qJE) (f (c (e Rm qJF) qJG) (c qJG (c pg4 pg4)))) (c (a (f (e (g qx8 lE) (c pG pG)) (f qJH qJH)) (f qJI qJI)) (c pg1 pg1))
abbrev AS:=a e9 e9
abbrev qJK:=E 1 x6 lE
abbrev qJL:=f qJK cX
abbrev qJM:=j (c (c qG3 AS) (c AS AS)) (f (c (j (e fB (c jX jX)) (F 1 qJL qJL)) JL) (c JL JL))
abbrev qJN:=C 2 qJM qJM
abbrev qJO:=e qA7 (a f2 CR)
abbrev qJP:=d qJO qJO
abbrev qJQ:=c qJP qJP
abbrev qJR:=f (f qBG qH5) (c qJQ qJQ)
abbrev JT:=b e9 e9
abbrev qJS:=c JT JT
abbrev qJT:=b AS AS
abbrev qJU:=e x6 cX
abbrev qJV:=c rO (a qJU qJU)
abbrev qJW:=j (c qJT qJT) (j qJS (z (f IE IE) (C 1 qJV qJV)))
abbrev qJX:=mr 2 78
abbrev JU:=a e7 e7
abbrev JV:=a AF AF
abbrev qJY:=q (c (c (e qJX pLJ) JU) JV) (c (c (e qJX Tx) JU) JV)
abbrev qJZ:=mz 4 78 2
abbrev pg5:=b qJZ qJZ
abbrev qJ0:=e C6 h0
abbrev qJ1:=m (d pg5 pg5) (j (b e7 e7) (j (b tW tW) (j JO (C 1 qJ0 qJ0))))
abbrev qJ2:=B 5 (C 2 qJY qJY) (m (q qJ1 (c (d (E 1 (my 2 78 68) (a kY aB)) pg5) (b JU JU))) (m (b JV JV) qJ1))
abbrev qJ3:=k (d IH IH) (d qrH pbV)
abbrev pg6:=e cG hW
abbrev qJ4:=a (a (X 18 0 0 (mz 9 9 7) (V qmH)) pg6) (a pg6 pg6)
abbrev qJ5:=d xB xB
abbrev qJ6:=a (a dX dX) bR
abbrev pg7:=c qJ6 qJ6
abbrev qJ7:=a (e pm7 (f lL lL)) Sl
abbrev qJ8:=a XU XU
abbrev qJ9:=c (g (e ZM (c Iv Iv)) qJ7) (a (b (my 9 19 15) (a VY V6)) qJ8)
abbrev qKA:=a (d nF b0) cL
abbrev JW:=c tI tI
abbrev qKB:=c (g (e We (c qKA qKA)) qJ7) (a (b (my 9 19 14) (p JW (f b0 JW))) qJ8)
abbrev qKC:=g qKB qKB
abbrev qKD:=g pHS qn9
abbrev qKE:=w qKD qKD
abbrev qKF:=m qKE qKE
abbrev qKG:=a gH eP
abbrev qKH:=c qKG qKG
abbrev qKI:=c (c (E 1 Ox WW) (e Ox HG)) (c HG HG)
abbrev qKJ:=c aC Hg
abbrev qKK:=e Ab (e Ab qKJ)
abbrev qKL:=m (a qKK qKK) (m YN (m rY (g z7 z7)))
abbrev qKM:=b Yn Yn
abbrev pg8:=b (my 4 38 37) (a q5 q5)
abbrev pg9:=g pg8 (a qEN g8)
abbrev qKN:=q pg9 pg9
abbrev qKO:=a pgV gD
abbrev qKP:=d qKO qKO
abbrev phA:=c qKP qKP
abbrev phB:=c phA phA
abbrev phC:=e KT iQ
abbrev JX:=d phC phC
abbrev qKQ:=a Rg (a JX JX)
abbrev qKR:=c qKQ qKQ
abbrev qKS:=f JX JX
abbrev qKT:=a qKS qKS
abbrev qKU:=f q1 q1
abbrev JY:=f qKU qKU
abbrev qKV:=W 0 fZ fZ
abbrev qKW:=p bC qKV
abbrev qKX:=b (mr 4 8) qKW
abbrev qKY:=my 5 9 8
abbrev qKZ:=b qKY (b qKY ZY)
abbrev qK0:=c Sh Sh
abbrev phD:=a JO i3
abbrev qK1:=a (c (e (a qKX (b YW qqI)) (a qKZ qKZ)) (a qK0 qK0)) (c (c phD phD) (c phD (b WL qI0)))
abbrev qK2:=my 5 19 16
abbrev phE:=f t9 t9
abbrev JZ:=f phE phE
abbrev qK3:=f JZ JZ
abbrev qK4:=b r3 plL
abbrev qK5:=C 1 mL H6
abbrev qK6:=mz 7 8 4
abbrev qK7:=b qK6 qK6
abbrev phF:=my 4 12 3
abbrev qK8:=a FK FK
abbrev qK9:=a Nv Nv
abbrev qLA:=d qK9 qK9
abbrev qLB:=c q0 q0
abbrev qLC:=c qLB qLB
abbrev qLD:=W 0 fM (b fM GQ)
abbrev qLE:=g (e (my 4 31 24) (a pTY GX)) (a (a (n (C 1 (my 4 5 2) (v dN uA)) qLD) phE) (e (my 4 16 12) GX))
abbrev qLF:=q qLE qLE
abbrev phG:=f JW JW
abbrev qLG:=a (a (p LI (f b0 BQ)) phG) (a phG phG)
abbrev qLH:=g plD (a Dw a2)
abbrev qLI:=mz 4 32 3
abbrev qLJ:=b qLI qLI
abbrev qLK:=a (a (y (n fZ qkS) y0) GX) (d qLJ qLJ)
abbrev qLL:=mz 10 31 9
abbrev qLM:=b qLL (b qLL (c BW (e hY (e hY (e hY y4)))))
abbrev qLN:=f JY JY
abbrev qLO:=a bJ pI0
abbrev qLP:=f (c (n jY (b p1H Wr)) (d qLO qLO)) JY
abbrev phH:=F 4 (B 4 (a (c (g qA1 (a (v qK5 (e mL Xn)) (b qK7 qK7))) (a (f (e phF (d qK8 qK8)) (f FI FI)) (c qLA qLA))) (f qLC qLC)) (m qLF qLF)) (m (m (b qLG qLG) (e (q qLH qLH) (c qLK qLK))) (j (c qLM qLM) (z (f qLN qLN) (F 1 qLP qLP))))
abbrev phI:=mz 7 31 4
abbrev qLQ:=b phI phI
abbrev qLR:=b qLQ qLQ
abbrev qLS:=d Oe Oe
abbrev qLT:=f Yh Yh
abbrev qLU:=a qLT qLT
abbrev qLV:=a qLU qLU
abbrev qLW:=T 0 f6 f6
abbrev phJ:=a qLW qLW
abbrev qLX:=x (e pY3 (d (my 4 63 56) (a (a pTR phJ) (a phJ phJ)))) (x (c pfI pfI) (t Tk p99))
abbrev J0:=mz 6 7 2
abbrev qLY:=b (my 7 8 7) (n J0 (v J0 (d J0 (b J0 (r U3 B5)))))
abbrev phK:=W 0 uR ppX
abbrev qLZ:=r phK phK
abbrev qL0:=a qLZ qLZ
abbrev phL:=mz 4 12 1
abbrev qL1:=a (b (my 4 18 6) (a yX Sg)) (a (d b0 b0) (b phF (b phL phL)))
abbrev qL2:=c HN HN
abbrev qL3:=my 5 39 33
abbrev phM:=n KD eM
abbrev qL4:=mz 7 7 2
abbrev qL5:=b (f qO phM) (b qL4 qL4)
abbrev qL6:=d nR CQ
abbrev qL7:=a phK (e (a u7 u7) (n cD (b (e LQ c5) (p iQ qv2))))
abbrev qL8:=d qL7 qL7
abbrev qL9:=a qKV aU
abbrev qMA:=d qL9 qL9
abbrev qMB:=f (v pwN (v AD Y9)) (c qMA qMA)
abbrev qMC:=C 2 (b (my 10 32 27) qHD) (g qMB qMB)
abbrev phN:=F 5 (o (f ZJ (c Wu Wu)) (l (c HN (e qL1 qL2)) (c (t qL1 (o qL3 (o qL3 (t qnF (k iS (g (q TU TU) pD)))))) qL2))) (F 4 (f (f (p (d (v plI (e hS (e hS (d hS tG)))) YV) (v YT (b pX (b e5 e5)))) (e (a XJ rD) (n (n En qL5) (r qL6 qL6)))) (c qL8 qL8)) (m qMC qMC))
abbrev qMD:=T 1 cU KP
abbrev phO:=my 4 19 6
abbrev qME:=e sO j8
abbrev qMF:=c aA gD
abbrev qMG:=a (b qME qME) (b qMF qMF)
abbrev phP:=my 3 20 11
abbrev qMH:=my 15 20 17
abbrev qMI:=n Bb g1
abbrev qMJ:=a (d eO bB) c5
abbrev qMK:=p v9 m1
abbrev qML:=d qMK qMK
abbrev qMM:=o qnM (c (c (j (a qMI yB) (w qMJ qMJ)) (d pd1 pd1)) (a JT (a (c qML qML) IE)))
abbrev qMN:=mz 7 11 3
abbrev qMO:=mz 7 22 3
abbrev qMP:=d wU pAQ
abbrev phQ:=mz 7 21 3
abbrev qMQ:=d (a (p (c poC (b mL mL)) (b qMN qMN)) (b qMO qMO)) (a (a qMP qMP) (b (b phQ (b phQ phQ)) (b (my 7 21 9) (a qeZ (c (e oK zD) (b Cd E2))))))
abbrev qMR:=F 5 (l (a (c (b (a (C 1 Y8 (f (E 1 (my 2 7 5) qMD) (f aH fJ))) CA) (e phO (e phO (e phO q0)))) (d qMG qMG)) (b (c (e phP (e phP (d phP H0))) (p uO p8S)) (b qMH (b qMH (f p8R (c hE S3)))))) qMM) (m qMM (q qMQ qMQ))
abbrev qMS:=F 9 phN phN
abbrev rE8:=A 140 (A 63 rD7 (C 35 (B 14 (B 8 (B 4 (c (E 2 (a qT (a Rl pa3)) (C 2 (my 4 155 147) JH)) (a (c qU qIY) (a qIZ qIZ))) (m qI2 qI2)) (B 4 qI5 qI5)) (A 6 (B 4 (k (c (g (f qI6 qI6) (c (e (a pN1 fE) (a (e dS e4) (p cI (e Bd cP)))) (b (my 8 20 15) (c IV IV)))) (c qI8 qI8)) (l (c (e xM (b (my 6 39 37) pgA)) (b pg0 (b pg0 pg0))) (c (l (d xM (b xM xM)) (t (a (a mF mF) pcB) (k l4 (o (my 3 20 18) (a EB a9))))) pg1))) (m qJC qJC)) (F 3 qJJ qJJ))) (F 18 (F 8 (B 5 qJN (k (F 1 qJR qJR) (z (f (c (e (C 1 Nl qA8) (b lJ lJ)) JT) qJS) qIC))) (B 4 qJN (m qJW qJW))) (F 9 qJ2 qJ2)))) (B 75 (C 36 (B 15 (B 8 (k (c (t (a bQ hA) (t (my 3 155 83) qJ3)) (a (c Iu Iu) (c pcY pcY))) (c (a (a (a (a (G 3 aG (O 3 aG (O 3 c1 nK))) b2) pyU) zQ) (a Eu Eu)) (a (a qJ4 qJ4) (a qmK (e qqE (c qJ5 qJ5)))))) (A 4 (j (m (b (my 8 77 62) (c pg7 pg7)) (m (b (my 4 77 62) pg7) (g (C 1 (my 4 38 27) (g Fd (a OW iF))) (g (e ZM Iv) (a (C 1 (my 4 10 7) OW) j5))))) (g qJ9 qJ9)) (j qKC qKC))) (B 7 (B 4 qKF qKF) (A 4 (j (c (g (c SB SB) (C 1 (my 8 39 25) (c g6 (e IL rS)))) (b (my 8 77 60) (c qKH qKH))) (C 2 (my 16 78 58) (g qKI qKI))) (C 4 (my 16 156 120) (j qKL qKL))))) (A 18 (A 9 (B 5 (m (m (b qKM qKM) qKN) (j (a phB phB) (j (c qKR qKR) (z (c qKT qKT) (z JY (m FT (D 2 (a Zx Zx) (j bM plV)))))))) (k (q qK1 qK1) (z (f (c (e qpP (b qK2 (b qK2 (a tO w4)))) phA) phB) (z (f qK3 qK3) (m (a JZ JZ) (j (e c5 (e lK (d lK lK))) (q qK4 qK4))))))) phH) (A 9 phH phH))) (A 36 (A 18 (F 9 (u (B 5 (g (e phI (d qLR qLR)) (d (c (g (d Hl yJ) (y pH2 pPO)) (a qLS qLS)) (b qLV qLV))) qLX) (B 5 (e (e (g Bu (a cV a2)) (a (a pkM (a Bn Bn)) Q5)) (a (a (d (p fC Yp) (e pP4 (n zY pRB))) (a qLY qLY)) (a qL0 qL0))) qLX)) phN) (F 9 qMR qMR)) (A 18 qMS qMS)))
abbrev qMT:=my 3 155 130
abbrev qMU:=t (d qMT (b qMT pGJ)) (o (my 4 155 149) qJ3)
abbrev qMV:=a Zf g1
abbrev qMW:=a (a (a g1 qMV) g8) qkA
abbrev qMX:=a (g pg8 (a qj4 g8)) qMW
abbrev qMY:=q qMX qMX
abbrev qMZ:=C 1 (my 4 77 74) (g q4 qFF)
abbrev qM0:=my 3 78 66
abbrev qM1:=e qrK bE
abbrev qM2:=a e6 g8
abbrev qM3:=a pe8 (c g8 g8)
abbrev qM4:=c (e (x qM0 (o qM0 (g (g Qe pEF) l0))) (a (a (a TM TM) (d qM1 qM1)) qM2)) (a qM3 qM3)
abbrev qM5:=c g4 g4
abbrev qM6:=e (my 2 14 14) cZ
abbrev qM7:=d qM6 qM6
abbrev phR:=a qM5 (a (v k9 qAZ) (c qM7 qM7))
abbrev J1:=A 11 (B 4 (k qMU qMU) (j qMY qMY)) (A 6 (k (m (b (my 7 77 70) (a (e Gq qtY) (a pZ1 pqL))) (q qMZ qMZ)) qM4) (k qM4 (c (e (o (my 4 78 30) (k zT (k i7 (a pX3 y8)))) (a (d zT zT) (a p48 (a qMV p5A)))) (a phR phR))))
abbrev J2:=a e2 d3
abbrev qM8:=l J2 (c qhM J2)
abbrev qM9:=a J2 J2
abbrev qNA:=my 18 155 131
abbrev qNB:=my 18 38 33
abbrev qNC:=c pa2 pa2
abbrev qND:=my 18 78 65
abbrev qNE:=my 18 311 263
abbrev J3:=q AN AN
abbrev qNF:=a qpL qMW
abbrev qNG:=a (a qMI mE) e6
abbrev qNH:=E 1 (my 2 156 151) (a F1 hA)
abbrev qNI:=j (a pg9 (a pg8 qM2)) (w qNH qNH)
abbrev phS:=A 6 (A 4 (q qNF qNF) (j qKN (j phR (q qNG qNG)))) (l qNI qNI)
abbrev qNJ:=a e4 jF
abbrev phT:=g qpO (g (a (a (a qNJ qNJ) pa9) (a IK Ao)) (a (a (a (a (G 1 aY (b oD u5)) jF) qDS) Ao) qpQ))
abbrev qNK:=B 12 phS phS
abbrev qNL:=B 84 (B 39 (B 21 J1 J1) (B 18 J1 (A 9 (b (l (k qM8 qM8) (l qM9 (c (g (g qhL pa0) (g e2 (a v4 lZ))) qM9))) (a (b qNA qNA) (a (a (b qNB qNB) (c gY (c qNC qNC))) (b qND qND)))) (C 9 qNE (C 9 qNE (B 5 (m J3 J3) (l J3 (m AN J3)))))))) (B 48 (B 15 J1 (l phS (E 2 phT (w phT phT)))) (B 24 qNK qNK))
abbrev qNM:=a (a eF eF) aB
abbrev qNN:=a qNM paW
abbrev qNO:=e (j Zw qmQ) (a qtQ Aj)
abbrev qNP:=e pMH xS
abbrev phU:=A 4 (c (l Iw (j (e (E 1 (my 2 38 24) qkP) Uj) (j (a Oq (b (my 5 10 8) qlI)) (g qNP qNP)))) (e (e (my 2 77 49) SH) (c Iw Iw))) (m Um Um)
abbrev phV:=B 14 (B 7 (l (t qNN qNO) (t (b (my 3 155 108) qNN) qNO)) phU) (B 7 phU phU)
abbrev qNQ:=e pQ8 Hj
abbrev qNR:=e gP Hj
abbrev phW:=a qNR qNR
abbrev qNS:=l (l (a qNQ qNQ) DW) (c DW phW)
abbrev qNT:=e lN C5
abbrev qNU:=j (a Bw (p a6 pAH)) qNT
abbrev qNV:=D 2 nG (p BF aE)
abbrev qNW:=j qNV qNV
abbrev qNX:=d DV DV
abbrev qNY:=mz 17 19 17
abbrev qNZ:=my 19 33 33
abbrev J4:=l qyK (m qyH qyD)
abbrev qN0:=my 5 33 33
abbrev qN1:=b qN0 (b (mz 5 33 5) qN0)
abbrev qN2:=c qN1 qN1
abbrev phX:=a (f (c (c (g qNW qbU) C5) (c GN GN)) (f Lb Lb)) (c qN2 qN2)
abbrev qN3:=B 5 AA phX
abbrev qN4:=B 5 J4 phX
abbrev J5:=F 8 qN4 qN4
abbrev qN5:=F 9 (l J4 J4) qN3
abbrev qN6:=B 5 qyN phX
abbrev rFM:=C 399 qNL (C 165 (B 126 (A 54 (A 27 phV phV) (A 27 phV (B 15 (A 6 qNS qNS) (u (c (B 9 qk6 (A 4 (j (e (j rQ lN) iE) (j (a Bw (a Bv Bv)) qNT)) (j qNU qNU))) (a phW phW)) (k Wp Wp))))) (A 63 (A 31 (A 16 (F 9 (l (a (f (c (A 4 (e dJ pN) (B 4 dZ qNW)) (c qNX qNX)) (b qNY (b qNY (my 17 19 19)))) (b qNZ (b (mz 19 33 19) qNZ))) J4) qN3) J5) (A 16 qN5 J5)) (A 32 (A 16 qN5 (F 8 qN6 qN6)) (A 16 J5 J5)))) qNL)
abbrev phY:=d eF eF
abbrev qN7:=d mC mC
abbrev mS:=b SS Wd
abbrev qN8:=c mS mS
abbrev qN9:=j Ei (F 1 rJ rJ)
abbrev qOA:=Z 10 0 0 (U (V (U bC))) cQ
abbrev qOB:=c qOA qOA
abbrev phZ:=a qnN bO
abbrev qOC:=q phZ phZ
abbrev ph0:=d k9 qAY
abbrev qOD:=mz 5 11 4
abbrev ph1:=n phC ph0
abbrev qOE:=a (a ph0 (b qOD (b qOD p1G))) (a ph1 ph1)
abbrev ph2:=n bC cQ
abbrev ph3:=c ph2 ph2
abbrev qOF:=f ph3 ph3
abbrev ph4:=d nU dM
abbrev qOG:=j mI (w ph4 ph4)
abbrev qOH:=e qOG g4
abbrev qOI:=m g4 qOH
abbrev ph5:=z qOF qOI
abbrev qOJ:=q pb0 pb0
abbrev qOK:=a cQ bF
abbrev ph6:=a qOK bO
abbrev AT:=a yU bO
abbrev ph7:=g ph6 AT
abbrev qOL:=q ph7 ph7
abbrev J6:=a wK (c Z7 Z7)
abbrev AU:=c J6 J6
abbrev qOM:=my 4 16 6
abbrev ph8:=a SJ bO
abbrev J7:=q ph8 ph8
abbrev qON:=m J7 J7
abbrev J8:=m Ej J7
abbrev ph9:=m J6 (q WO WO)
abbrev qOO:=B 20 (A 9 (u (m (e (g (a phY phY) (g phY (a (n c3 j3) Jh))) (d qN7 qN7)) (q pb6 pb6)) (A 4 (j qN8 (f (m HC qN9) (f qOB qOB))) (m qOC qOC))) (u (l (e qgH (a qOE qOE)) psZ) (A 4 (j (c Eh Eh) ph5) (m qOJ qOJ)))) (A 10 (u (m qOL qOL) (A 4 (j AU (z qM5 (m g4 (e (C 2 qOM qOG) g4)))) qON)) (A 6 (m J8 J8) (F 4 (z AU ph9) (z ph5 ph5))))
abbrev qOP:=g (g mC p57) (a qkN q6)
abbrev piA:=a qsI bO
abbrev piB:=g piA phZ
abbrev sD:=a piA pb7
abbrev J9:=g AT AT
abbrev qOQ:=A 4 (a piB sD) (j J9 J9)
abbrev piC:=B 5 qOQ qOQ
abbrev piD:=B 10 piC piC
abbrev qOR:=B 20 piD piD
abbrev qOS:=e (my 2 77 54) (a (a zK zK) qKJ)
abbrev qOT:=d Q9 Q9
abbrev sE:=e eX (a Ot Ot)
abbrev piE:=d Mt Mt
abbrev qOU:=c Yf piE
abbrev qOV:=k (a (c (d qOT qOT) pbZ) (a sE sE)) qOU
abbrev qOW:=c z4 z4
abbrev qOX:=c (a (v (n UC (d PI Ie)) pfB) sE) (b qOW qOW)
abbrev qOY:=q piB piB
abbrev qOZ:=c WW (a uH pyB)
abbrev qO0:=m p0B (g qOZ qOZ)
abbrev qO1:=j Ej J7
abbrev qO2:=m (c (d qqN (d q6 q6)) sD) qO1
abbrev piF:=B 9 (B 5 (C 2 qO0 qO0) qO2) (B 4 qO2 (j J8 J8))
abbrev piG:=A 18 (B 9 (u (l (b qOS qOS) qOV) (A 4 (j AU (f (m g4 qN9) (f pY pY))) qON)) (B 4 (k (g qOX qOX) (c qOU (c piE piE))) (m qOY qOY))) piF
abbrev qO3:=mz 4 7 1
abbrev qO4:=b (my 4 16 8) A2
abbrev qO5:=a (p B3 (X 8 0 0 vE (V vE))) mI
abbrev qO6:=g (a (a (b qO3 qO3) (b H2 K1)) qO4) (a qO5 qO4)
abbrev qO7:=w qO6 qO6
abbrev qO8:=my 4 63 28
abbrev qO9:=d AG AG
abbrev qPA:=a qO9 qO9
abbrev qPB:=e qO8 (a (a (a Xn XP) (b pfA pfA)) (a qPA qPA))
abbrev qPC:=c qO7 qPB
abbrev qPD:=g (b y4 y4) (a (a (f rJ (b iV iV)) Ei) (e qOM g4))
abbrev piH:=m qPC (q qPD qPD)
abbrev qPE:=my 9 63 42
abbrev qPF:=my 2 63 28
abbrev qPG:=my 2 63 35
abbrev qPH:=e qPG b1
abbrev piI:=E 2 qO8 qO7
abbrev qPI:=C 1 j4 r3
abbrev qPJ:=a qPI Jh
abbrev Ka:=a MZ MZ
abbrev qPK:=a pC oU
abbrev qPL:=m Ka (m qiX (D 2 vO (g qPK qPK)))
abbrev qPM:=A 4 (f (c (e qPJ g0) Ka) (c Ka Ka)) (z qPL qPL)
abbrev Kb:=B 5 (B 4 (b qPE (b qPE (e (d qPF qPF) (e qPG (c qPH qPH))))) (m piI piI)) qPM
abbrev qPN:=a Yo Fz
abbrev qPO:=c gZ gZ
abbrev qPP:=c qPO qPO
abbrev qPQ:=b qPP qPP
abbrev qPR:=b wW wW
abbrev qPS:=d qBF hG
abbrev qPT:=m (b jV jV) (d (w qPS qPS) (d V3 V3))
abbrev qPU:=q JG JG
abbrev qPV:=F 6 (l (c (b qPN qPN) (a Eh (c g0 g0))) (c (c (j (a (n k0 kT) (d Nw Nw)) (j eW UR)) (b DX DX)) (b v7 v7))) (B 4 (j qPQ (z (c qPR qPR) qPT)) (m qPU qPU))
abbrev qPW:=F 9 qPV qPV
abbrev qPX:=A 18 (F 9 (B 4 piH piH) Kb) qPW
abbrev AV:=b Ee b2
abbrev piJ:=f AV AV
abbrev Kc:=b wA n4
abbrev qPY:=a (p (O 1 CP (v p8C g1)) (e psW (a Kc Kc))) (e ptF (a p3 p3))
abbrev qPZ:=f pgH pgH
abbrev qP0:=f (e (a qaA (a Xx Xx)) (a (v aX (X 6 0 0 fA (V qwC))) (f kG kG))) (f pqT (X 10 0 0 Hk (V ppP)))
abbrev qP1:=b pe2 (b pe2 EI)
abbrev qP2:=c qP1 qP1
abbrev qP3:=a H3 H3
abbrev qP4:=c qP3 qP3
abbrev qP5:=f sE sE
abbrev qP6:=w k8 k8
abbrev mT:=f sE mO
abbrev qP7:=c bO bO
abbrev qP8:=c (c (j I1 (j ph2 UR)) qhY) (a (a Z8 ph3) qP7)
abbrev qP9:=g z4 qdK
abbrev qQA:=C 1 qP9 qP9
abbrev qQB:=B 4 qO1 (B 4 sD (j qQA qQA))
abbrev piK:=g piA AT
abbrev qQC:=j ph7 J9
abbrev qQD:=g ph6 ph8
abbrev qQE:=u (k (a piK sD) qQC) (k qQC (j qQD J9))
abbrev qQF:=f (e (a qKX (d kM kM)) (p qC (f Kc Kc))) mT
abbrev qQG:=g qQF qQF
abbrev qQH:=q piK piK
abbrev Kd:=f mO mO
abbrev qQI:=e qO5 (p pNM HD)
abbrev qQJ:=F 1 qQI qQI
abbrev qQK:=z qQJ qQJ
abbrev qQL:=F 4 (c (e (a (b (mr 4 16) (p bC (b phL phF))) (d Mx Mx)) (a (n aX AV) (a AV AV))) (a mT Kd)) qQK
abbrev qQM:=f (c (e (C 1 tV Iq) (b pV3 pV4)) mS) qN8
abbrev qQN:=F 4 qQM qQK
abbrev qQO:=A 5 qQN qQN
abbrev qQP:=A 4 qQD (k AT Yf)
abbrev qQQ:=B 10 (a (a (a ph6 (a qdE bO)) (a qsH pb7)) (a sD sD)) (A 5 qQP qQP)
abbrev qQR:=B 10 qQQ qQQ
abbrev qQS:=g (a pbY lI) (g lI (a qEV aI))
abbrev piL:=m qQS qQS
abbrev piM:=B 4 piL piL
abbrev piN:=B 8 piM piM
abbrev qQT:=B 32 (B 16 (B 8 (B 4 (j (a (g e2 peC) (a Am (a k2 k2))) (g qxT (a E0 Fs))) piL) piM) piN) (B 16 piN piN)
abbrev qQU:=e nD pq3
abbrev qQV:=d qQU qQU
abbrev qQW:=my 6 63 21
abbrev sF:=o qQW rK
abbrev jH:=d sF K4
abbrev qQX:=l (d rK qQV) jH
abbrev qQY:=c (d hN (b nD hN)) CX
abbrev qQZ:=d Ri Ri
abbrev piO:=k (k (n cP (b Wv Wv)) (o (my 6 16 6) (a (O 3 m3 (d kQ ED)) (d qP qP)))) (b pP8 (a G7 G7))
abbrev qQ0:=C 6 qQW piO
abbrev sG:=e piO pR9
abbrev qQ1:=l sG jH
abbrev qQ2:=F 15 (u qQX qQX) (B 9 (u (b qQY qQY) (D 6 qQZ qQ0)) qQ1)
abbrev qQ3:=A 6 sG sG
abbrev qQ4:=B 12 (D 6 (b pRZ (e Jp (a (a pI pk3) VU))) (C 6 (mz 6 126 2) (k rK rK))) qQ3
abbrev qQ5:=l (d sF qQV) jH
abbrev qQ6:=c eD CX
abbrev qQ7:=F 18 (u (u (d rK K4) (x sF sF)) (u (b qQ6 qQ6) sG)) (B 9 (l (D 6 (d M1 M1) qQ0) jH) qQ1)
abbrev qQ8:=c (e hN CW) CX
abbrev qQ9:=c jH (b qQ8 qQ8)
abbrev qRA:=B 12 (l (d piO qQZ) jH) (u sG sG)
abbrev qRB:=a bZ vQ
abbrev qRC:=a (a qRB qRB) pcI
abbrev qRD:=e (my 3 77 59) (c qRC qRC)
abbrev piP:=d iP iP
abbrev Ke:=d wF wF
abbrev piQ:=d lD lD
abbrev qRE:=k SK (L 3 gQ pAT)
abbrev qRF:=d piQ piQ
abbrev qRG:=e S1 (T 0 rI qjP)
abbrev qRH:=g qNM Im
abbrev qRI:=w qRH qRH
abbrev qRJ:=m qRI qRI
abbrev qRK:=B 4 qRJ qRJ
abbrev qRL:=mz 3 14 3
abbrev qRM:=c (b qRL qRL) cZ
abbrev qRN:=p p4 (b qRM qRM)
abbrev qRO:=a qRN qRN
abbrev qRP:=C 1 y6 y6
abbrev qRQ:=A 4 (A 4 (d qRO qRO) (a (A 4 piP (O 4 wT (x y6 Pq))) Ke)) (j (a (j piP (n qRP PM)) Ke) (a (a (r (C 2 e1 qRP) p5) gR) Ke))
abbrev qRR:=B 8 qRQ qRQ
abbrev qRS:=a rU (a rR pcH)
abbrev qRT:=g pQV (a (f (e oD B5) Ct) GM)
abbrev Kf:=w qRT qRT
abbrev qRU:=j Kf Kf
abbrev Kg:=m Kf Kf
abbrev qRV:=A 4 Kg Kg
abbrev qRW:=B 4 Kg Kg
abbrev qRX:=A 8 qRW qRW
abbrev qRY:=A 63 (B 32 (B 16 (A 9 (u (b qRD qRD) (k (k (d El El) (k piP (n Pp PM))) (a (a pzE gR) Ke))) (k (k (f (x piQ qRE) (c qRF qRF)) (f (d (o N7 qRE) (d yN yN)) (b i8 i8))) (c (x qvY qkV) (d qRG qRG)))) (C 8 qRK qRK)) (B 16 qRR qRR)) (B 32 (B 16 (B 8 (k (D 4 (d qRS qRS) qkX) (x (d JE JE) (d (g (q xC xC) qj2) qDE))) (A 4 qRU qRU)) (A 8 qRV qRV)) (A 16 qRX qRX))
abbrev piR:=my 9 15 15
abbrev qRZ:=b piR (b (mz 9 15 9) piR)
abbrev qR0:=f pG9 h8
abbrev qR1:=F 1 qR0 qR0
abbrev qR2:=mz 7 10 6
abbrev qR3:=b qR2 qR2
abbrev qR4:=e lW zO
abbrev piS:=v (b qR1 (b qR3 qR3)) (r qR4 qR4)
abbrev qR5:=z (b piR (b qRZ qRZ)) piS
abbrev qR6:=H 1 qW (C 1 (my 7 9 3) (f p8N (f jE pR3)))
abbrev AW:=mz 7 15 2
abbrev piT:=b AW AW
abbrev qR7:=b piT piT
abbrev piU:=b AW qR7
abbrev qR8:=b eC (b eC eC)
abbrev qR9:=a qR8 qR8
abbrev qSA:=c qR9 qR9
abbrev qSB:=e FD (n Lu (v n4 (b qSA qSA)))
abbrev qSC:=z piS piS
abbrev qSD:=A 4 (f (d qR6 piU) (b (mz 11 15 10) (e (b RJ RJ) qSB))) qSC
abbrev piV:=A 5 (j qR5 qR5) qSD
abbrev piW:=b AW piT
abbrev qSE:=b piW piW
abbrev piX:=A 4 (f (d qR6 qR7) (d qSE qSE)) qSC
abbrev qSF:=A 10 piV (A 5 piX qSD)
abbrev piY:=my 5 15 3
abbrev qSG:=b UZ (b piY (b piY piY))
abbrev qSH:=my 3 4 0
abbrev AX:=e (b Dg Dg) (d Dg (d qKW (p (b qSH qSH) bJ)))
abbrev piZ:=b AW (p qL5 AX)
abbrev qSI:=a piZ piZ
abbrev qSJ:=f (d (b (t vW (k i9 (p tN i9))) piW) piZ) (b pJ0 (e RK qSB))
abbrev pi0:=A 9 (B 5 piX piX) (F 6 (c (d (e (t PT (a (a (a BG hF) b3) hO)) (a qSG qSG)) (a piU piU)) (d qSI qSI)) (F 3 qSJ qSJ))
abbrev qSK:=A 19 (B 9 piV piV) pi0
abbrev qSL:=b T2 T2
abbrev Kh:=d Ii Ii
abbrev qSM:=a (d (a (v qK5 YA) (n mL qA0)) (b qSL qSL)) Kh
abbrev qSN:=b hS hS
abbrev sH:=mz 7 8 2
abbrev Ki:=b sH AX
abbrev qSO:=b sH Ki
abbrev pi1:=d Ig Ig
abbrev pi2:=a (r (z (d qSN qSN) (G 1 B0 k1)) qSO) pi1
abbrev qSP:=b eE (b eE eE)
abbrev qSQ:=Z 0 0 0 (U (V (U eE))) (r qSP qSP)
abbrev qSR:=mz 8 10 7
abbrev qSS:=b qSR qSR
abbrev qST:=r Ki Ki
abbrev qSU:=v (v pFN qW) (d sH qSO)
abbrev qSV:=r AX AX
abbrev qSW:=b qD HH
abbrev qSX:=f pxJ bL
abbrev qSY:=G 3 sH (o (c qSW qSW) (v (n hR FK) (b qSX qSX)))
abbrev qSZ:=a Sz pm9
abbrev qS0:=mz 8 78 7
abbrev qS1:=b qS0 qS0
abbrev qS2:=A 10 (A 5 (A 4 qSM (j pi2 (j pi1 (d qR1 (f qSQ qSQ))))) (j (k Kh (a (b (f ql1 uP) (b qSS qSS)) qST)) (j Kh (g qSU qSU)))) (A 5 (k (j Kh pi2) (k (n Ki (n (b sH sH) (n AX qSV))) (a qSY qST))) (b (j (k ZK ql2) (q qSZ qSZ)) (b qS1 qS1)))
abbrev qS3:=a qPI c2
abbrev pi3:=b DZ DZ
abbrev qS4:=b (q qS3 qS3) (b pi3 pi3)
abbrev qS5:=a qSV (d Ih Ih)
abbrev pi4:=j (k qS5 (a qSY pi1)) (j qS5 qS4)
abbrev qS6:=A 10 (A 5 (A 4 qSM (j pi2 qS4)) pi4) (A 5 pi4 pi4)
abbrev qS7:=a rF rF
abbrev pi5:=a X4 X4
abbrev qS8:=a (a X3 qS7) pi5
abbrev qS9:=g (j l5 (j pMX qS)) z0
abbrev qTA:=y X3 qS7
abbrev pi6:=a qTA pi5
abbrev pi7:=k (d (l qj3 (j qvS WZ)) (a (y HJ HJ) qS8)) (e (l l8 qS9) (a pi6 pi6))
abbrev qTB:=Z 20 0 0 (U (V (U rE))) (V (U qDW))
abbrev qTC:=a qTB qTB
abbrev Kj:=v He Zr
abbrev qTD:=n eC ED
abbrev qTE:=d qTD qTD
abbrev qTF:=f qTE qTE
abbrev qTG:=r RZ RZ
abbrev qTH:=e (my 6 10 9) qTG
abbrev qTI:=r qTH qTH
abbrev qTJ:=b Zc Zd
abbrev Kk:=f qTJ qTJ
abbrev qTK:=b Kk Kk
abbrev qTL:=j qTK (d qcV (b Hh Hh))
abbrev AY:=j (e (my 6 19 16) qDI) qTL
abbrev pi8:=D 2 AY AY
abbrev qTM:=A 8 (A 4 (g (f (d (C 2 (mz 7 12 2) (F 1 Kj Kj)) (b qTF qTF)) qTI) (f (e (p H6 (f phM phM)) (r RW RW)) qTI)) pi8) (A 4 pi8 pi8)
abbrev qTN:=b Za Zb
abbrev qTO:=a Kk Kk
abbrev pi9:=j (e (my 6 19 17) (a (Z 30 0 0 (U (V (U (W 0 FG Es)))) (V (U R0))) qTG)) qTL
abbrev qTP:=A 8 (A 4 (j (a (a (d (c CH Xr) (r Zs Zs)) (n HB (r rV rV))) (b qTN qTN)) AY) (j (a (a (r (C 1 Kj Kj) rV) qTK) (b qTO qTO)) AY)) (A 4 (j pi9 pi9) (j pi9 AY))
abbrev qTQ:=e (a (g lR vF) uG) (a (a (n aU (W 0 fA nP)) p3) WM)
abbrev qTR:=z jQ (e (p Lp bM) jQ)
abbrev qTS:=j (a mS mS) (j mS (j pY qTR))
abbrev Kl:=B 4 (k (q qTQ qTQ) r1) (m qTS qTS)
abbrev Km:=d Cx Cx
abbrev qTT:=f (n qzV (e Km (n b7 (v b7 Po)))) pY
abbrev qTU:=F 1 qTT qTT
abbrev qTV:=F 4 qQM (z qTU qTU)
abbrev qTW:=m r1 (j AU (z Kd (m HC qOH)))
abbrev qTX:=k qQG r1
abbrev qTY:=g (a qOK g7) (a yU g7)
abbrev qTZ:=q qTY qTY
abbrev pjA:=q r4 r4
abbrev qT0:=m (a mS qP7) pjA
abbrev qT1:=Z 10 0 0 (V (U m0)) (U g9)
abbrev qT2:=f qT1 qT1
abbrev qT3:=a qT2 qT2
abbrev qT4:=z Kd qOI
abbrev qT5:=A 40 (A 20 (B 9 Kl Kl) (F 10 (F 5 qTV qTV) (F 5 qTW qTW))) (B 20 (A 10 (B 5 qTX qTX) (A 6 (z (z (c (b zK zK) (e uG J6)) ph9) (m (a mT mT) (j qOF (z (b pgJ pgJ) qTR)))) (l r1 r1))) (A 10 (u (m qTZ qTZ) (A 4 (j AU ph9) (m pjA pjA))) (A 6 (m qT0 qT0) (F 4 (m (e (b (my 4 32 12) zB) (a qT3 qT3)) (j Kd (z mO (Y 8 0 2 qX (U qP6))))) (z qT4 qT4)))))
abbrev qT6:=a qw9 fE
abbrev qT7:=n (Z 3 0 0 (U (V (U d7))) s9) qjI
abbrev qT8:=d qT7 qT7
abbrev qT9:=b Cq Cq
abbrev qUA:=W 0 Cq (b qT9 qT9)
abbrev qUB:=C 2 (c Nu Nu) (C 2 pi3 pwP)
abbrev qUC:=A 4 (c (b (c (a (n c3 h8) qaO) (d qT6 qT6)) (p (e p62 (r pQ9 qLD)) (f qT8 qT8))) (a (b wK wK) (r qUA qUA))) (m qUB qUB)
abbrev Kn:=B 5 qUC qUC
abbrev qUD:=A 20 (C 9 Kl Kl) (A 10 Kn Kn)
abbrev qUE:=D 2 (e (d (g psI (g o7 (a k8 k5))) (e qdG OK)) (a H9 H9)) (j (d pZ6 Ah) (w WP WP))
abbrev qUF:=B 5 qUE qUE
abbrev qUG:=B 10 qUF qUF
abbrev qUH:=F 10 Kn Kn
abbrev rF2:=C 1257 (B 297 (B 144 (A 77 (A 38 qOO qOO) (B 40 (B 20 (B 10 (b (B 4 (j (g pdQ (a rX rS)) (g Im Im)) (m qOP qOP)) (a (c pK (c pK Zk)) (a (a Vt Vt) (c d3 YN)))) piC) piD) qOR)) (A 72 (A 36 piG piG) (A 36 piG (A 18 piF piF)))) (B 157 (A 70 (A 35 qPX qPX) (A 35 (A 18 (F 9 (F 4 (m (q (g (a ph0 ph1) (w vO qPJ)) (a (n (a B4 f8) piJ) (a piJ piJ))) (q qPY qPY)) (m (j qPQ (z (b qPZ qPZ) qPT)) (g qP0 qP0))) (B 5 (m qPC (m qPB piI)) qPM)) (F 9 Kb Kb)) (A 17 qPW (F 8 Kb (B 4 piH (j (z (f qP2 qP2) (m qP4 (Y 18 0 2 Hr (U (C 2 qfJ (g r3 r3)))))) (z (f qP5 qP5) (m qP4 (Y 18 0 2 Hr (U (j H3 qP6))))))))))) (B 80 (A 39 (B 20 (A 9 (A 6 (k (a (f (f Gt Gt) mT) (f mT mT)) qP8) qQB) (A 6 (c qOV (a (a Z9 Z9) Ej)) qQB)) (B 10 qQE qQE)) (A 20 (A 10 (B 4 (k qQG qP8) (m qQH qQH)) (A 5 qQL qQL)) (A 10 qQO qQO))) (A 40 (B 20 qQR qQR) qOR)))) (B 627 (C 504 (B 63 qQT qQT) (A 252 (A 135 (F 63 (F 27 qQ2 qQ2) (B 21 (B 21 qQ4 (B 9 qQ3 (x (k sF sF) pR0))) (B 12 (u pR1 (k jH jH)) (A 6 qQ5 qQ5)))) (F 69 (F 33 qQ7 qQ7) (B 42 (u qQ4 (k qQ9 qQ9)) (A 21 qRA qRA)))) (B 126 qRY qRY))) (B 312 (C 315 (my 63 621 556) (B 165 (A 75 (A 37 (B 19 qSF qSF) qSK) (A 38 qSK (A 19 pi0 pi0))) (B 85 (A 40 (B 20 qS2 qS2) (B 20 qS6 qS6)) (E 60 (A 13 (A 6 pi7 pi7) (A 7 pi7 (k (e (l xX qS9) (a pi6 qS8)) (d (l mD qGI) (y (a HJ pi5) (a qTA (a qTC qTC))))))) (A 30 (A 15 qTM qTM) (D 15 qTP qTP)))))) (A 156 (C 78 qT5 qT5) (A 80 (B 38 qUD qUD) (A 40 (B 20 qUG qUG) (F 20 qUH qUH))))))
abbrev rF3:=C 2898 (B 1359 (C 306 (C 738 (B 126 (B 63 (B 27 qx4 qx4) (A 32 (A 15 (A 8 (A 4 qx7 (B 4 (a (f (c Dy Dy) pPL) Ux) (c (k paA (l pF0 pF1)) (a p04 zH)))) Jl) (A 8 (A 4 (l (a qyC qyC) p0V) Jk) (A 4 Jk Jk))) (A 16 (A 8 (A 4 qx7 (z peH qyB)) Jl) (A 8 Jl Jl)))) (A 63 (A 31 (A 16 (F 8 (B 4 AA AA) AB) AC) (A 16 (F 8 (l AA qyN) AB) AC)) (A 32 (A 16 (F 8 (l AA (m (c Jm peN) peP)) AB) AC) (A 16 AC AC)))) (A 369 (A 180 qAD (F 90 (F 45 qAI qAI) pe5)) (A 180 qAD (F 90 pe5 pe5)))) (C 126 (B 90 qBR qBR) (A 63 (A 28 (F 21 (B 7 qB3 qB4) (B 7 (B 7 qBZ qCC) qCE)) (F 14 (B 7 qB3 qCE) (B 7 qB4 (B 7 Jx qCC)))) (b (A 33 (B 15 qCN qCN) (F 15 (B 9 (u qCQ (u (c pfM pfM) (u pfM (k qCS qCS)))) qCU) (u qCU (k qCV qCV)))) (b qCX qCX))))) rC7) (C 1851 (B 564 (C 273 rDU rE8) rFM) rF2)
abbrev rF4:=J 11331 (J 7047 (K 6065 (I 3000 (K 1492 (I 745 q5F raI) (I 746 re6 (N (U (V (B 373 pGR pGR)))))) (J 1500 (K 774 roA (N (U (V (B 387 pPH pPH))))) (N (U (V (B 750 pSH pSH)))))) (I 3039 (I 1488 (J 657 (I 424 ruP (N (U (C 212 pW2 pW2)))) (N (U rvP))) (N (U (C 744 p6D p6D)))) (N (U (V rxJ))))) (K 3510 (K 1773 (K 906 ryF (N (U (V (B 477 (D 216 (C 108 Ae z9) (C 108 z9 z9)) Af))))) (N (U (V qo4)))) (N (U (V (B 1737 qo4 rzG)))))) (K 5544 (K 2808 (K 1503 (K 774 (K 396 (K 189 (K 99 (I 9 rA1 (N (U (V (U (C 9 (my 45 311 185) (B 5 (m pbQ pbQ) (l pbQ (c (m pbP qqP) qqR))))))))) (N (U (V (U I3))))) (N (U (V (U (C 99 qsW I3)))))) (N (U (V (U qu1))))) (N (U (V (U (C 387 qu2 qu2)))))) (N (U (V (D 846 (C 594 Ay (C 297 Je Je)) (C 423 qvP qvP)))))) (N (U (V (B 1404 qx3 qx3))))) (N (U (V rF3))))
lemma rF5:M 2 2 1 0 0 0 1 0 0 0 0:=R rfl
lemma rF6:M 2 2 1 0 0 0 1 0 0 0 1:=R rfl
abbrev qUI:=my 2 30 12
abbrev qUJ:=my 2 61 25
abbrev pjB:=a s0 s0
abbrev Ko:=a (a (T 1 kL m9) hE) pjB
abbrev qUK:=g Ko (g pjB (g hE Dw))
abbrev qUL:=my 3 121 49
abbrev qUM:=my 16 121 49
abbrev qUN:=my 32 121 49
abbrev qUO:=my 15 60 24
abbrev qUP:=my 3 14 7
abbrev qUQ:=c (b qUP qUP) qiU
abbrev qUR:=c AG AG
abbrev qUS:=g qUQ (f (c pY9 Km) qUR)
abbrev qUT:=a jP jP
abbrev qUU:=n pjO bJ
abbrev pjC:=f qUU qUU
abbrev pjD:=c Km Km
abbrev qUV:=my 8 15 5
abbrev qUW:=my 6 16 2
abbrev qUX:=e bS yL
abbrev pjE:=e bS qUX
abbrev qUY:=f (q (a xF xF) (e cV (b qUW qUW))) (f pjE pjE)
abbrev qUZ:=F 1 qUY qUY
abbrev qU0:=my 15 61 25
abbrev qU1:=mz 2 30 1
abbrev pjF:=g pjB pzQ
abbrev qU2:=my 8 61 25
abbrev qU3:=my 6 61 25
abbrev qU4:=c pjF (b qU3 qU3)
abbrev qU5:=q qU4 qU4
abbrev pjG:=F 7 (F 4 (l (b qUO qUO) (g (q qUS qUS) (f (c (a (c VC qUT) pjC) (a pjD pjD)) (f (b qUV qUV) (e fB (e fB GB)))))) (z qUZ qUZ)) (F 4 (l (b qU0 qU0) (c (m (g (e PT (d qU1 qU1)) (E 1 (my 2 31 21) (g cB Dw))) (E 2 (my 2 61 36) (q pjF pjF))) (b qU2 qU2))) (m qU5 qU5))
abbrev pjH:=b A2 A2
abbrev qU6:=a pu5 pjH
abbrev qU7:=f qJK (b wL wL)
abbrev qU8:=my 8 30 14
abbrev qU9:=c (g qUQ (f qU7 pjD)) (b qU8 qU8)
abbrev qVA:=j (c (c (a (e UW (e d9 bP)) (a pjC pjC)) (c qU6 qU6)) (p (e bS (c yL yL)) (f qUX (c gB (e bS pjE))))) (F 1 qU9 qU9)
abbrev qVB:=my 15 30 10
abbrev qVC:=e fB p6E
abbrev qVD:=e fB (e fB (e fB (e fB qVC)))
abbrev pjI:=c (c (w (my 2 30 20) (T 1 (d pd6 rZ) (y ph4 oH))) (a (e d9 oG) qnV)) (a qVD qVD)
abbrev qVE:=mz 15 31 5
abbrev qVF:=mz 15 16 5
abbrev qVG:=b qVF qVF
abbrev qVH:=g (b qVE qVE) (a (q VI (f qU7 qUR)) qVG)
abbrev qVI:=e y7 VS
abbrev qVJ:=c Hv Hv
abbrev qVK:=mz 7 16 2
abbrev qVL:=mz 7 32 2
abbrev qVM:=d a3 a3
abbrev qVN:=g Bg (a (a pkV pjH) qVM)
abbrev qVO:=m (g qVI (a (a (a (f qMD qeF) (f qVJ qVJ)) (b qVK qVK)) (b qVL qVL))) (q qVN qVN)
abbrev pjJ:=l qVO qVO
abbrev pjK:=d kV kV
abbrev qVP:=c pjK pjK
abbrev qVQ:=mz 15 32 5
abbrev qVR:=a (p (c qVC (e fB qHC)) qVG) (b qVQ qVQ)
abbrev qVS:=mz 15 31 6
abbrev qVT:=d TN TN
abbrev qVU:=mz 15 16 6
abbrev qVV:=g (b qVS qVS) (a (q VI (p (f (E 1 x6 VC) qUT) (f qVT qVT))) (b qVU qVU))
abbrev qVW:=l qVR (c (c puH pjK) qVP)
abbrev qVX:=a Kx Kx
abbrev qVY:=a Fq Fq
abbrev qVZ:=a qVY qVY
abbrev qV0:=g bW (a Bh a3)
abbrev qV1:=g Bg (a (a puF pjH) qVM)
abbrev qV2:=q qV1 qV1
lemma rGC:Aug 121 505 623 30528 0 0 0:=(V (U (combine (by decide) rF4 (K 46 (K 28 (K 14 (h (h (K 6 (K 4 (s (s (s (s (s (h rF5 rF6) (N (V (U plK)))) (N (V pq7))) (N (V gB))) (N (V (U (d qUI qUI))))) (N (V (U (d qUJ qUJ))))) (N (V (m qUK qUK)))) (N (V (u (b qUL qUL) (k (m Ko (q Ko Ko)) (c (j (a (g tX qE) hO) (j DG Ww)) (a (a DA DA) u1))))))) (N (V (b qUM qUM)))) (N (V (b qUN qUN)))) (N (V pjG))) (N (F 14 pjG pjG))) (N (B 23 (A 12 (B 5 (k qVA qVA) (j (j (F 1 (b qVB qVB) pjI) (F 1 pjI pjI)) (q qVH qVH))) (u pjJ pjJ)) (B 12 (A 6 (j (c (c (t (my 2 63 57) puI) qVP) qVR) (q qVV qVV)) pjJ) (A 6 (k qVW qVW) (B 4 (m (a qVI (e (my 2 64 60) (a qVX qVX))) (m (a zC (a qVZ qVZ)) (w qV0 qV0))) (m qV2 qV2))))))))))

end SmallFortyNine.Trees

namespace SmallFortyNine

theorem span_121_505 : CriticalTensor.Spans 121 505 623 30528 := CriticalAugmented.zero_iff_spans.mp Trees.rGC

end SmallFortyNine

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2_H2_R3.H2 := by
  exact SmallFortyNine.span_121_505
