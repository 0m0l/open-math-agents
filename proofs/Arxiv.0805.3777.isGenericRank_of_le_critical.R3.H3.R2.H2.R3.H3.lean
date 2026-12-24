import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2_H2_R3

/- Tangent spanning for the initial case at deficit 50.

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

namespace SmallFifty.Trees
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
abbrev c:=@D 0
abbrev d:=@C 0
abbrev e:=@E 0
abbrev f:=@A 1
abbrev g:=@F 0
abbrev h:=@I 0
abbrev i:=@K 0
abbrev j:=@A 3
abbrev k:=@C 3
abbrev l:=@B 3
abbrev m:=@A 2
abbrev n:=@H 0
abbrev o:=@G 0
abbrev p:=@E 3
abbrev q:=@C 2
abbrev r:=@L 0
abbrev s:=@C 1
abbrev t:=@D 1
abbrev u:=@F 3
abbrev v:=@O 0
abbrev w:=@D 3
abbrev x:=@B 5
abbrev y:=@A 5
abbrev z:=@J 0
abbrev W:=@E 2

lemma qmJ:M 3 3 1 0 0 0 4 1 0 0 0:=R rfl
lemma qmK:M 3 3 1 0 0 0 4 1 0 0 1:=R rfl
lemma qmL:M 1 3 3 0 3 0 0 1 0 0 2:=P rfl
abbrev oK:=mz 3 3 2
abbrev a2:=b oK oK
lemma qmM:M 1 3 2 0 2 0 0 1 0 0 5:=P rfl
abbrev Vj:=my 2 3 1
abbrev hI:=c Vj Vj
lemma qmN:M 3 3 1 0 1 0 4 1 0 0 7:=R rfl
lemma qmO:M 3 3 1 0 1 0 4 1 0 0 8:=R rfl
lemma qmP:M 3 3 1 0 1 0 4 1 0 0 9:=R rfl
lemma qmQ:M 3 3 1 0 1 0 4 1 0 0 10:=R rfl
lemma qmR:M 3 3 1 0 1 0 4 1 0 0 11:=R rfl
lemma qmS:M 3 3 1 0 1 0 4 1 0 0 12:=R rfl
lemma qmT:M 3 3 1 0 0 1 4 1 0 0 13:=R rfl
lemma qmU:M 1 3 6 0 6 0 0 1 0 0 14:=P rfl
abbrev oL:=mz 3 6 2
abbrev oM:=b oL oL
lemma qmV:M 1 3 3 0 3 0 0 1 0 0 20:=P rfl
lemma qmW:M 1 3 2 0 2 0 0 1 0 0 23:=P rfl
lemma qmX:M 3 3 1 0 1 0 4 1 0 0 25:=R rfl
lemma qmY:M 3 3 1 0 1 0 4 1 0 0 26:=R rfl
lemma qmZ:M 3 3 1 0 1 0 4 1 0 0 27:=R rfl
lemma qm0:M 3 3 1 0 1 0 4 1 0 0 28:=R rfl
lemma qm1:M 3 3 1 0 1 0 4 1 0 0 29:=R rfl
lemma qm2:M 3 3 1 0 0 1 4 1 0 0 30:=R rfl
lemma qm3:M 1 3 5 0 5 0 0 1 0 0 31:=P rfl
abbrev hJ:=mz 3 5 2
abbrev oN:=b hJ hJ
lemma qm4:M 1 3 3 0 3 0 0 1 0 0 36:=P rfl
lemma qm5:M 3 3 1 0 1 0 4 1 0 0 39:=R rfl
lemma qm6:M 3 3 1 0 1 0 4 1 0 0 40:=R rfl
lemma qm7:M 3 3 1 0 1 0 4 1 0 0 41:=R rfl
lemma qm8:M 3 3 1 0 1 0 4 1 0 0 42:=R rfl
lemma qm9:M 3 3 1 0 1 0 4 1 0 0 43:=R rfl
lemma qnA:M 3 3 1 0 1 0 4 1 0 0 44:=R rfl
lemma qnB:M 3 3 1 0 0 1 4 1 0 0 45:=R rfl
lemma qnC:M 1 3 7 0 7 0 0 1 0 0 46:=P rfl
abbrev EH:=mz 3 7 2
abbrev oO:=b EH EH
lemma qnD:M 1 3 3 0 3 0 0 1 0 0 53:=P rfl
lemma qnE:M 1 3 2 0 2 0 0 1 0 0 56:=P rfl
lemma qnF:M 3 3 1 0 1 0 4 1 0 0 58:=R rfl
lemma qnG:M 3 3 1 0 1 0 4 1 0 0 59:=R rfl
lemma qnH:M 3 3 1 0 1 0 4 1 0 0 60:=R rfl
lemma qnI:M 3 3 1 0 1 0 4 1 0 0 61:=R rfl
lemma qnJ:M 3 3 1 0 1 0 4 1 0 0 62:=R rfl
lemma qnK:M 3 3 1 0 0 1 4 1 0 0 63:=R rfl
lemma qnL:M 3 1 64 0 62 4 0 1 0 3 0:=Q rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma qnM:M 1 4 31 0 62 0 0 1 0 0 64:=P rfl
abbrev Vk:=mz 4 31 2
lemma qnN:M 1 4 16 0 32 0 0 1 0 0 95:=P rfl
abbrev EI:=mz 4 16 2
abbrev j3:=b EI EI
lemma qnO:M 1 4 8 0 16 0 0 1 0 0 111:=P rfl
abbrev EJ:=mz 4 8 2
abbrev hK:=b EJ EJ
lemma qnP:M 1 4 4 0 8 0 0 1 0 0 119:=P rfl
abbrev oP:=mz 4 4 2
abbrev EK:=b oP oP
lemma qnQ:M 1 4 2 0 4 0 0 1 0 0 123:=P rfl
abbrev hL:=my 2 4 2
abbrev oQ:=c hL hL
lemma qnR:M 3 4 1 0 2 0 4 1 0 0 125:=R rfl
lemma qnS:M 3 4 1 0 2 0 4 1 0 0 126:=R rfl
lemma qnT:M 3 4 1 0 2 0 4 1 0 0 127:=R rfl
lemma qnU:M 3 4 1 0 2 0 4 1 0 0 128:=R rfl
lemma qnV:M 1 2 2 0 0 0 0 1 0 0 129:=P rfl
abbrev cQ:=mz 2 2 2
abbrev eD:=mz 2 2 1
abbrev EL:=mr 2 2
abbrev cR:=my 2 4 3
abbrev qnW:=K 1 (z (i (i (i (i qmJ (i qmK (h qmL (N a2)))) (i (h qmM (N (V hI))) (i qmN (i qmO (i qmP (i qmQ (i qmR (i qmS qmT)))))))) (i (h qmU (N oM)) (i (h qmV (N a2)) (i (h qmW (N (V hI))) (i qmX (i qmY (i qmZ (i qm0 (i qm1 qm2))))))))) (i (i (h qm3 (N oN)) (i (h qm4 (N a2)) (i qm5 (i qm6 (i qm7 (i qm8 (i qm9 (i qnA qnB)))))))) (i (h qnC (N oO)) (i (h qnD (N a2)) (i (h qnE (N (V hI))) (i qnF (i qnG (i qnH (i qnI (i qnJ qnK)))))))))) qnL) (K 1 (h qnM (N (b Vk Vk))) (K 1 (h qnN (N j3)) (K 1 (h qnO (N hK)) (K 1 (h qnP (N EK)) (K 1 (h qnQ (N (V oQ))) (K 1 qnR (K 1 qnS (K 1 qnT (K 1 qnU (h (J 1 (z (h qnV (N (V cQ))) (N (U (V eD)))) (N (U EL))) (N (V cR))))))))))))
lemma qnX:M 1 3 13 0 13 0 0 1 0 0 131:=P rfl
abbrev Vl:=mz 3 13 2
lemma qnY:M 1 3 7 0 7 0 0 1 0 0 144:=P rfl
lemma qnZ:M 1 3 3 0 3 0 0 1 0 0 151:=P rfl
lemma qn0:M 1 3 2 0 2 0 0 1 0 0 154:=P rfl
lemma qn1:M 3 3 1 0 1 0 4 1 0 0 156:=R rfl
lemma qn2:M 3 3 1 0 1 0 4 1 0 0 157:=R rfl
lemma qn3:M 3 3 1 0 1 0 4 1 0 0 158:=R rfl
lemma qn4:M 3 3 1 0 1 0 4 1 0 0 159:=R rfl
lemma qn5:M 3 3 1 0 1 0 4 1 0 0 160:=R rfl
lemma qn6:M 3 3 1 0 0 1 4 1 0 0 161:=R rfl
lemma qn7:M 1 3 6 0 6 0 0 1 0 0 162:=P rfl
lemma qn8:M 1 3 3 0 3 0 0 1 0 0 168:=P rfl
lemma qn9:M 3 3 1 0 1 0 4 1 0 0 171:=R rfl
lemma qoA:M 3 3 1 0 1 0 4 1 0 0 172:=R rfl
lemma qoB:M 3 3 1 0 1 0 4 1 0 0 173:=R rfl
lemma qoC:M 3 3 1 0 1 0 4 1 0 0 174:=R rfl
lemma qoD:M 3 3 1 0 1 0 4 1 0 0 175:=R rfl
lemma qoE:M 3 3 1 0 1 0 4 1 0 0 176:=R rfl
lemma qoF:M 3 3 1 0 0 1 4 1 0 0 177:=R rfl
lemma qoG:M 1 3 7 0 7 0 0 1 0 0 178:=P rfl
lemma qoH:M 1 3 3 0 3 0 0 1 0 0 185:=P rfl
lemma qoI:M 1 3 2 0 2 0 0 1 0 0 188:=P rfl
lemma qoJ:M 3 3 1 0 1 0 4 1 0 0 190:=R rfl
lemma qoK:M 3 3 1 0 1 0 4 1 0 0 191:=R rfl
lemma qoL:M 3 3 1 0 1 0 4 1 0 0 192:=R rfl
lemma qoM:M 3 3 1 0 1 0 4 1 0 0 193:=R rfl
lemma qoN:M 3 3 1 0 1 0 4 1 0 0 194:=R rfl
lemma qoO:M 3 3 1 0 0 1 4 1 0 0 195:=R rfl
lemma qoP:M 1 3 14 0 14 0 0 1 0 0 196:=P rfl
abbrev Vm:=mz 3 14 2
lemma qoQ:M 1 3 7 0 7 0 0 1 0 0 210:=P rfl
lemma qoR:M 1 3 3 0 3 0 0 1 0 0 217:=P rfl
lemma qoS:M 1 3 2 0 2 0 0 1 0 0 220:=P rfl
lemma qoT:M 3 3 1 0 1 0 4 1 0 0 222:=R rfl
lemma qoU:M 3 3 1 0 1 0 4 1 0 0 223:=R rfl
lemma qoV:M 3 3 1 0 1 0 4 1 0 0 224:=R rfl
lemma qoW:M 3 3 1 0 1 0 4 1 0 0 225:=R rfl
lemma qoX:M 3 3 1 0 1 0 4 1 0 0 226:=R rfl
lemma qoY:M 3 3 1 0 0 1 4 1 0 0 227:=R rfl
lemma qoZ:M 1 3 6 0 6 0 0 1 0 0 228:=P rfl
lemma qo0:M 1 3 3 0 3 0 0 1 0 0 234:=P rfl
lemma qo1:M 3 3 1 0 1 0 4 1 0 0 237:=R rfl
lemma qo2:M 3 3 1 0 1 0 4 1 0 0 238:=R rfl
lemma qo3:M 3 3 1 0 1 0 4 1 0 0 239:=R rfl
lemma qo4:M 3 3 1 0 1 0 4 1 0 0 240:=R rfl
lemma qo5:M 3 3 1 0 1 0 4 1 0 0 241:=R rfl
lemma qo6:M 3 3 1 0 1 0 4 1 0 0 242:=R rfl
lemma qo7:M 3 3 1 0 0 1 4 1 0 0 243:=R rfl
lemma qo8:M 1 3 7 0 7 0 0 1 0 0 244:=P rfl
lemma qo9:M 1 3 3 0 3 0 0 1 0 0 251:=P rfl
lemma qpA:M 1 3 2 0 2 0 0 1 0 0 254:=P rfl
lemma qpB:M 3 3 1 0 1 0 4 1 0 0 256:=R rfl
lemma qpC:M 3 3 1 0 1 0 4 1 0 0 257:=R rfl
lemma qpD:M 3 3 1 0 1 0 4 1 0 0 258:=R rfl
lemma qpE:M 3 3 1 0 1 0 4 1 0 0 259:=R rfl
lemma qpF:M 3 3 1 0 1 0 4 1 0 0 260:=R rfl
lemma qpG:M 3 3 1 0 0 1 4 1 0 0 261:=R rfl
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma qpI:M 1 4 262 0 506 135 0 1 3 0 0:=P rfl
abbrev qpJ:=h (i qnW (z (i (i (i (h qnX (N (b Vl Vl))) (i (h qnY (N oO)) (i (h qnZ (N a2)) (i (h qn0 (N (V hI))) (i qn1 (i qn2 (i qn3 (i qn4 (i qn5 qn6))))))))) (i (i (h qn7 (N oM)) (i (h qn8 (N a2)) (i qn9 (i qoA (i qoB (i qoC (i qoD (i qoE qoF)))))))) (i (h qoG (N oO)) (i (h qoH (N a2)) (i (h qoI (N (V hI))) (i qoJ (i qoK (i qoL (i qoM (i qoN qoO)))))))))) (i (i (h qoP (N (b Vm Vm))) (i (h qoQ (N oO)) (i (h qoR (N a2)) (i (h qoS (N (V hI))) (i qoT (i qoU (i qoV (i qoW (i qoX qoY))))))))) (i (i (h qoZ (N oM)) (i (h qo0 (N a2)) (i qo1 (i qo2 (i qo3 (i qo4 (i qo5 (i qo6 qo7)))))))) (i (h qo8 (N oO)) (i (h qo9 (N a2)) (i (h qpA (N (V hI))) (i qpB (i qpC (i qpD (i qpE (i qpF qpG))))))))))) (N (U (my 3 131 129))))) qpI
lemma qpK:M 1 2 2 0 0 0 0 1 0 4 0:=P rfl
abbrev eE:=X 0 0 0 cQ (V cQ)
lemma qpL:M 1 2 4 0 4 0 0 1 0 6 0:=P rfl
abbrev oR:=mz 2 4 1
abbrev EM:=my 2 4 4
lemma aD:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev a3:=g aD aD
abbrev fI:=e EM a3
abbrev aU:=mz 2 3 1
abbrev aF:=v aU aD
abbrev bC:=n aU aF
abbrev oS:=e cR bC
abbrev u7:=a oS oS
abbrev hM:=a fI fI
abbrev eF:=a hM hM
abbrev cS:=a aF aF
abbrev aH:=a a3 a3
abbrev aA:=o aD aH
abbrev u8:=a cS aA
abbrev Vn:=e (my 2 16 15) u8
abbrev u9:=a Vn Vn
abbrev Vo:=my 2 8 7
abbrev aQ:=o aD a3
abbrev fJ:=n aU aQ
abbrev cT:=n aU fJ
abbrev vA:=e Vo cT
abbrev oT:=a vA vA
abbrev Vp:=a oT oT
abbrev EN:=my 2 6 6
abbrev hN:=e EN aQ
abbrev cU:=c aU aU
abbrev fK:=S 0 cU cU
abbrev oU:=mz 2 6 1
abbrev bK:=my 2 6 3
abbrev aR:=c oU bK
abbrev b4:=Y 3 0 0 fK (U aR)
abbrev EO:=a b4 hN
abbrev Vq:=a hN EO
abbrev vB:=a Vp (a eF Vq)
abbrev Vr:=my 2 66 61
abbrev aC:=a aH aH
abbrev bS:=mr 2 3
abbrev dF:=n bS aF
abbrev aX:=n aU bC
abbrev Vs:=a dF aX
abbrev Vt:=f aH Vs
abbrev fL:=f aC Vt
abbrev EP:=mz 3 5 3
abbrev oV:=my 3 5 5
abbrev b5:=b EP oV
abbrev eG:=o aD b5
abbrev hO:=a eG aH
abbrev aY:=o aD aC
abbrev Vu:=a fL (a hO aY)
abbrev Vv:=E 1 Vr Vu
abbrev Vw:=my 2 65 50
abbrev b6:=c oR oR
abbrev oW:=T 0 b6 b6
abbrev bD:=a oW oW
abbrev fM:=a bD bD
abbrev vC:=mz 2 8 1
abbrev aI:=c vC vC
abbrev aZ:=a cU fK
abbrev Vx:=a fM (a bD (T 0 aI aZ))
abbrev EQ:=c Vw Vx
abbrev Vy:=e Vw EQ
abbrev vD:=my 2 33 27
abbrev aV:=mz 2 9 1
abbrev fN:=c aV aV
abbrev Vz:=a oW fN
abbrev hP:=a bD Vz
abbrev ER:=c vD hP
abbrev j4:=e vD ER
abbrev VA:=a j4 j4
abbrev j5:=my 2 65 52
abbrev aW:=mz 2 5 1
abbrev a4:=c aW aW
abbrev vE:=S 0 eE a4
abbrev ES:=mz 2 10 1
abbrev aJ:=c ES ES
abbrev oX:=a bD (a vE aJ)
abbrev eH:=a fM oX
abbrev ET:=e j5 (c j5 eH)
abbrev oY:=b (my 4 16 8) EI
abbrev fO:=my 2 8 4
abbrev hQ:=mz 3 9 1
abbrev hR:=b hQ hQ
abbrev VB:=a oY (e (my 2 17 13) (a (e fO aI) hR))
abbrev VC:=my 2 16 4
abbrev EU:=c VC VC
abbrev VD:=my 2 3 0
abbrev b7:=a aD (c VD VD)
abbrev VE:=my 2 11 0
abbrev eI:=a EU (a b7 (c VE VE))
abbrev aB:=a bD (a aI aZ)
abbrev j6:=c eI aB
lemma qpP:M 2 1 4 0 0 2 1 1 0 8 0:=Q rfl
lemma qpQ:M 2 1 4 0 2 2 0 1 0 9 0:=Q rfl
lemma qpR:M 2 1 4 0 0 2 1 1 0 10 0:=Q rfl
lemma qpS:M 2 1 4 0 2 2 0 1 0 11 0:=Q rfl
lemma qpT:M 1 2 4 0 0 2 0 1 0 12 0:=P rfl
abbrev EV:=mz 2 4 2
lemma qpU:M 2 1 4 0 0 2 1 1 0 14 0:=Q rfl
lemma qpV:M 2 1 4 0 2 2 0 1 0 15 0:=Q rfl
lemma qpW:M 2 1 4 0 0 2 1 1 0 16 0:=Q rfl
lemma qpX:M 2 1 4 0 2 2 0 1 0 17 0:=Q rfl
abbrev b8:=S 0 eE cU
abbrev dG:=d b8 b8
abbrev vF:=a dG dG
abbrev VF:=my 8 10 3
abbrev EW:=b VF VF
abbrev VG:=my 2 8 6
abbrev VH:=e VG u7
abbrev VI:=g VH VH
abbrev VJ:=g VI VI
abbrev VK:=my 2 8 2
abbrev VL:=c VK VK
abbrev VM:=my 2 6 0
abbrev VN:=c VM VM
abbrev bT:=a aD VN
abbrev oZ:=a EU (a VL bT)
abbrev o0:=n aU aX
abbrev eJ:=b (mz 3 11 3) (my 3 11 11)
abbrev VO:=a o0 eJ
abbrev hS:=a aC VO
abbrev VP:=e oZ hS
abbrev VQ:=d VP VP
abbrev EX:=mz 2 66 1
abbrev EY:=my 2 66 33
abbrev vG:=c EX EY
abbrev VR:=a oW aZ
abbrev eK:=a bD VR
abbrev EZ:=S 0 eK eK
abbrev VS:=mz 2 32 1
abbrev eL:=c VS VS
abbrev vH:=mz 2 16 1
abbrev b9:=c vH vH
abbrev o1:=S 0 b6 a4
abbrev VT:=T 0 aI o1
abbrev j7:=a b9 VT
abbrev eM:=a eL j7
abbrev bL:=Z 2 0 0 (U (V (U eD))) eE
abbrev cA:=n EL bL
abbrev E0:=S 0 cA a4
abbrev hT:=T 1 aI E0
abbrev eN:=f b9 hT
abbrev eO:=mz 2 33 1
abbrev j8:=c eO eO
abbrev VU:=a eN j8
abbrev VV:=f eM VU
abbrev j9:=mz 6 7 3
abbrev E1:=b j9 j9
abbrev dH:=n aU cT
abbrev VW:=d dH dH
abbrev vI:=a E1 VW
abbrev kA:=mz 6 33 3
abbrev kB:=b kA kA
abbrev eP:=a (a aX aA) aY
abbrev VX:=d eP eP
abbrev kC:=b (mz 3 4 3) (my 3 4 4)
abbrev hU:=v hL kC
abbrev kD:=a hU hU
abbrev cB:=c oR hL
abbrev kE:=c cR cB
abbrev o2:=c oM cS
abbrev vJ:=n kE o2
abbrev VY:=c kD vJ
abbrev vK:=my 2 5 4
abbrev vL:=c vK b8
abbrev hV:=e vK vL
abbrev kF:=c hV hV
abbrev VZ:=g kF kF
abbrev kG:=b (my 4 5 5) (mz 4 5 4)
abbrev V0:=n hL kG
abbrev vM:=mz 5 10 3
abbrev vN:=b vM vM
abbrev bE:=n eE aD
abbrev a0:=d bE bE
abbrev aS:=v aW a0
abbrev fP:=a aS aS
abbrev E2:=a (c V0 o2) (b vN fP)
abbrev vO:=mz 5 17 4
abbrev cV:=mz 2 17 1
abbrev V1:=c fO fO
abbrev bM:=a oQ bE
abbrev hW:=a V1 bM
abbrev kH:=e cV hW
abbrev V2:=e cV (e cV kH)
abbrev E3:=b vO V2
abbrev V3:=a E2 (b vO E3)
abbrev kI:=g a0 a0
abbrev cC:=a kI kI
abbrev hX:=mr 2 5
abbrev vP:=e hX bE
abbrev aK:=e aW bE
abbrev cD:=e aW aK
abbrev aN:=v aW cD
abbrev V4:=o vP aN
abbrev aE:=g bE a0
abbrev cW:=n aW aE
abbrev cE:=n aW cW
abbrev cF:=n aW cE
abbrev E4:=f cC (a V4 cF)
abbrev o3:=mz 5 33 3
abbrev o4:=b o3 o3
abbrev hY:=mz 5 65 2
abbrev kJ:=b hY hY
abbrev V5:=my 2 32 9
abbrev vQ:=a EU (a VL bM)
abbrev vR:=a (c V5 V5) vQ
abbrev hZ:=c vC fO
abbrev V6:=T 0 hZ hZ
abbrev V7:=e (my 2 32 20) (a V6 V6)
abbrev dI:=g aF aF
abbrev h0:=my 3 9 3
abbrev eQ:=b hQ h0
abbrev V8:=a dI eQ
abbrev E5:=mz 3 18 1
abbrev E6:=my 3 18 6
abbrev V9:=b E5 E6
abbrev E7:=a V8 V9
abbrev Wa:=a V7 E7
abbrev Wb:=e vR Wa
abbrev fQ:=mz 5 5 2
abbrev vS:=o (b cQ cQ) aD
abbrev cX:=mz 3 3 1
abbrev vT:=X 6 0 0 (V cX) cX
abbrev fR:=n bL vT
abbrev aL:=b fQ (v vS fR)
abbrev h1:=X 15 0 0 (V fQ) aL
abbrev E8:=my 2 10 10
abbrev bU:=e E8 aA
abbrev kK:=e E8 bU
abbrev E9:=mz 5 7 1
abbrev Wc:=b E9 E9
abbrev fS:=b kK (o vL Wc)
abbrev Wd:=n aK aL
abbrev h2:=mz 4 5 3
abbrev We:=a (b (my 5 7 3) Wd) (n h2 fS)
abbrev Wf:=a (a h1 fS) We
abbrev vU:=my 5 15 6
abbrev h3:=mz 5 15 2
abbrev fT:=e EN hN
abbrev h4:=o aX fT
abbrev Fa:=a fT h4
abbrev fU:=b h3 Fa
lemma qp6:M 2 2 1 0 0 0 2 1 4 0 0:=R rfl
lemma qp7:M 2 2 1 0 0 0 2 1 4 0 1:=R rfl
lemma qp8:M 3 2 1 0 0 0 3 1 6 0 0:=R rfl
lemma qp9:M 3 2 1 0 0 0 3 1 6 0 1:=R rfl
abbrev Wg:=mz 5 9 5
abbrev Wh:=my 5 9 9
abbrev cY:=b Wg Wh
abbrev aO:=a hO (a dH dH)
abbrev cZ:=e aB aO
abbrev kL:=a cW cY
abbrev vV:=a (a cC kL) cZ
abbrev Wi:=a cE cE
abbrev Fb:=my 5 262 176
abbrev fV:=mz 3 3 3
abbrev vW:=X 0 0 0 (V fV) fV
abbrev fW:=b fV vW
abbrev bV:=v aF fW
abbrev Fc:=v bV aL
abbrev Wj:=a Fc Fc
abbrev o5:=my 2 16 8
abbrev vX:=a (c o5 o5) hW
abbrev o6:=e eO vX
abbrev o7:=my 3 33 11
abbrev Wk:=c o7 (b o7 o7)
abbrev Wl:=c o6 Wk
abbrev Wm:=a (a Wj Wj) Wl
abbrev kM:=Z 2 0 0 (U (V (U eD))) (V (U eD))
abbrev o8:=Z 1 0 0 (U (V kM)) aR
abbrev Wn:=a o8 o8
abbrev h5:=mr 2 10
abbrev bW:=my 2 10 5
abbrev Wo:=c h5 bW
abbrev Wp:=my 3 66 21
abbrev Wq:=my 3 33 20
abbrev Wr:=my 3 15 10
abbrev eR:=mz 2 15 1
abbrev eS:=a aD oQ
abbrev kN:=a eS V1
abbrev Ws:=e eR kN
abbrev kO:=my 3 9 5
abbrev fX:=c kO (a vT dI)
abbrev Wt:=c Wq (a (b Wr Ws) (a fX fX))
abbrev fY:=mz 4 6 1
abbrev fZ:=c b7 b7
abbrev h6:=b fY fZ
abbrev bF:=e aV bM
abbrev eT:=my 3 9 6
abbrev o9:=c bF (b eT eT)
abbrev Wu:=a h6 o9
abbrev Wv:=f (c Wb Wm) (c (e (f (a Wn Wn) (f (c vH o5) (T 1 hZ Wo))) (b Wp Wp)) (e (my 3 66 43) (a Wt (a Wu (a o9 o9)))))
abbrev Ww:=my 5 131 88
abbrev Wx:=b Ww Ww
abbrev Wy:=b Wx Wx
abbrev Fd:=Z 2 0 0 (U (V (U eD))) cU
abbrev Fe:=a Fd Fd
abbrev eU:=a Fe Fe
abbrev c0:=a eU eU
abbrev bX:=a c0 hP
abbrev Ff:=f bD hT
abbrev Wz:=f bX (a Ff aB)
abbrev vY:=a bC bC
abbrev vZ:=a vY vY
abbrev cG:=a vZ vZ
abbrev WA:=a dF b5
abbrev Fg:=f aH WA
abbrev pA:=f aC Fg
abbrev cH:=v bS aD
abbrev Fh:=a cH aX
abbrev Fi:=my 3 9 9
abbrev h7:=b (mz 3 9 3) Fi
abbrev WB:=f aC (a Fh h7)
abbrev WC:=a WB aO
abbrev Fj:=mz 3 10 3
abbrev Fk:=my 3 10 10
abbrev a5:=b Fj Fk
abbrev WD:=a o0 a5
abbrev WE:=a aC WD
abbrev Fl:=a WE aO
abbrev bG:=b (mz 3 8 3) (my 3 8 8)
abbrev WF:=f bG (n bS aH)
abbrev Fm:=f aC WF
abbrev WG:=a Fm aO
abbrev kP:=g aK aK
abbrev Fn:=n aW kP
abbrev h8:=a Fn cF
abbrev WH:=a cZ cZ
abbrev WI:=a (a (a h8 h8) cZ) WH
abbrev qqF:=I 9 (J 3 (J 1 qpJ (h (K 1 (i (i (i (i (i (z (i (h qpK (N cQ)) (N (U eE))) (h qpL (N oR))) (N fI)) (N u7)) (N eF)) (N u9)) (N vB)) (N (a Vv vB))) (N (a (a Vy VA) (a ET (a VB j6)))))) (K 1 (I 2 (i (i (i (i (i (z (z qpP (z qpQ (z qpR qpS))) (z (h qpT (N EV)) (z qpU (z qpV (z qpW qpX))))) (N (V vF))) (N (V EW))) (N VJ)) (N VQ)) (N (e vG (e vG (e vG (Y 33 0 0 EZ (U vG))))))) (N (d (t VV VV) (a (a (a vI vI) kB) (a VX VX))))) (N (d (f (a (a (a VY VY) (a VZ VZ)) V3) (a (b E4 o4) V3)) (a (b kJ Wb) (a Wf (a (b vU fU) We))))))) (J 5 (J 2 (z (K 1 (K 1 (i (i (i (i (h (i qp6 qp7) (i qp8 qp9)) (N (U aS))) (N (U cY))) (N (U cC))) (N (U cZ))) (N (U (a (f cC (a V4 cY)) cZ)))) (N (U (f vV (a (f Wi (f cE (o (v (ml 2 4 1 2 1 0) hU) aN))) cZ))))) (N (U (b Fb Fb)))) (N (U (f Wv Wv)))) (N (E 5 (a Wy Wy) (D 5 Fb (b (p (f Wz Wz) (f (f (f cG pA) WC) (f Fl WG))) (a WI WI))))))
lemma qqG:M 3 2 1 0 0 0 3 1 9 0 0:=R rfl
lemma qqH:M 3 2 1 0 0 0 3 1 9 0 1:=R rfl
lemma qqI:M 1 3 3 0 4 0 1 1 12 0 0:=P rfl
lemma qqJ:M 1 3 3 0 4 0 1 1 13 0 0:=P rfl
lemma qqK:M 1 3 3 0 4 0 1 1 14 0 0:=P rfl
lemma qqL:M 1 3 3 0 4 0 1 1 15 0 0:=P rfl
lemma qqM:M 1 3 3 0 4 0 1 1 16 0 0:=P rfl
lemma qqN:M 1 3 3 0 4 1 0 1 17 0 0:=P rfl
lemma qqO:M 1 3 3 0 4 0 1 1 18 0 0:=P rfl
abbrev Fo:=my 3 5 0
abbrev Fp:=Z 0 0 0 (U (V (U fV))) (c Fo (b Fo Fo))
abbrev dJ:=c h0 (b h0 h0)
abbrev WJ:=e hQ (d dJ dJ)
abbrev dK:=g dJ WJ
abbrev pB:=mr 4 4
abbrev WK:=my 2 4 1
abbrev cI:=r cB (c WK WK)
abbrev v0:=b pB cI
abbrev pC:=c aK aK
abbrev WL:=my 7 9 5
abbrev WM:=b WL WL
abbrev dL:=mz 4 4 1
abbrev kQ:=mz 4 4 3
abbrev pD:=b kQ kQ
abbrev h9:=c pD pD
abbrev pE:=Z 12 0 0 (U (V (U dL))) h9
abbrev pF:=mz 5 5 1
abbrev iA:=b pF pF
abbrev kR:=b pF iA
abbrev WN:=X 20 0 0 (V pF) kR
abbrev v1:=v pE WN
abbrev WO:=c dK (b dK dK)
abbrev eV:=c bF dJ
abbrev Fq:=mz 9 9 6
abbrev WP:=b Fq Fq
abbrev WQ:=my 2 3 2
abbrev Fr:=c EL eD
abbrev kS:=Z 1 0 1 (V (U eD)) (U Fr)
abbrev Fs:=E 1 WQ kS
abbrev c1:=c oU oU
abbrev dM:=e bK c1
abbrev Ft:=a Fs dM
abbrev v2:=my 7 9 4
abbrev v3:=b v2 v2
abbrev iB:=d bM bM
abbrev dN:=d bM iB
abbrev iC:=my 3 9 4
abbrev Fu:=b iC iC
abbrev v4:=c iC Fu
abbrev f0:=Y 12 0 0 fX (U v4)
abbrev iD:=b dN f0
abbrev WR:=b (g Ft v3) (r iD iD)
abbrev WS:=L 1 WR WR
abbrev Fv:=L 2 WS WS
abbrev v5:=mr 2 9
abbrev pG:=d iB iB
abbrev dO:=g bM pG
abbrev f1:=n aU aH
abbrev WT:=e kO (c kO f1)
abbrev WU:=e kO WT
abbrev Fw:=c v4 v4
abbrev WV:=G 1 iD (b (n v5 dO) (g WU Fw))
abbrev WW:=t WV WV
abbrev WX:=my 8 18 6
abbrev kT:=my 2 9 6
abbrev iE:=mz 3 9 2
abbrev Fx:=b eT iE
abbrev iF:=e kT Fx
abbrev WY:=my 2 18 12
abbrev c2:=mr 2 4
abbrev c3:=r bL bL
abbrev pH:=v c2 c3
abbrev v6:=a pH dG
abbrev WZ:=f (s E0 E0) v6
abbrev v7:=my 17 18 9
abbrev Fy:=b v7 v7
abbrev W0:=b (k (b WX WX) (k (a iF iF) (p WY WZ))) (b v7 Fy)
abbrev W1:=u Fv (b W0 (b v7 (b Fy Fy)))
abbrev qqP:=K 14 (K 8 (K 4 (i (K 1 (z (z (h (z (i (i qqG qqH) (N (U (V (U aU))))) (N (U (V fV)))) (h qqI (h qqJ (h qqK (h qqL (h qqM (h qqN qqO))))))) (N (U (V (U (o h6 (r Fp Fp))))))) (N (U (V (U dK))))) (N (V (U (g (v (o v0 pC) (b WM WM)) (g v1 v1)))))) (N (V (U (r WO (r (v eV (c eV eV)) (b Fq (b WP WP)))))))) (N (V Fv))) (N (F 4 Fv (L 2 WW WW)))) (N (A 7 W1 W1))
abbrev iG:=e aV dN
abbrev v8:=a dO dO
abbrev aP:=a aA aA
abbrev Fz:=a aY aP
abbrev W2:=mz 6 38 3
abbrev v9:=b eT Fx
abbrev W3:=g v9 Fw
abbrev W4:=o (b v2 v3) W3
abbrev W5:=b kO kO
abbrev FA:=c W5 W5
abbrev wA:=d FA FA
abbrev FB:=g wA wA
abbrev FC:=c (my 2 9 7) o1
abbrev FD:=t bS bS
abbrev FE:=W bS FD
abbrev pI:=G 3 aD FE
abbrev W6:=G 3 aD (G 3 aD pI)
abbrev W7:=j FB (G 3 wA (u (c FC FC) (e W6 v9)))
abbrev W8:=l (a (o iG v8) (d Fz (b W2 W2))) (j (a W4 W4) W7)
abbrev W9:=c eR eR
abbrev pJ:=a aZ fN
abbrev f2:=a W9 pJ
abbrev kU:=a f2 f2
abbrev Xa:=c kU kU
abbrev pK:=mr 3 3
abbrev wB:=c oK aF
abbrev FF:=T 0 wB wB
abbrev Xb:=c iE dH
abbrev FG:=mz 3 4 2
abbrev pL:=t FG dF
abbrev kV:=mz 3 33 2
abbrev dP:=Z 6 0 0 (U (V (U cX))) fW
abbrev kW:=b cX cX
abbrev iH:=r kW kW
abbrev eW:=S 0 dP iH
abbrev wC:=a iH iH
abbrev kX:=a eW wC
abbrev pM:=mz 3 17 2
abbrev Xc:=b pM pM
abbrev Xd:=c pM Xc
abbrev Xe:=a kX Xd
abbrev Xf:=a Xe Xe
abbrev FH:=my 2 66 57
abbrev iI:=v hL c3
abbrev FI:=a iI iI
abbrev Xg:=f hK v6
abbrev Xh:=f (a FI FI) Xg
abbrev Xi:=W FH (f Xh Xh)
abbrev kY:=b aE aE
abbrev eX:=my 5 6 3
abbrev FJ:=c eX kY
abbrev FK:=n kY (n aE (g FJ FJ))
abbrev Xj:=mz 6 34 6
abbrev iJ:=a aQ aQ
abbrev dQ:=o aD iJ
abbrev wD:=o aD (a dQ dQ)
abbrev a6:=a a3 wD
abbrev wE:=c a6 a6
abbrev Xk:=e a6 wE
abbrev FL:=b (my 6 34 34) (b Xj Xk)
abbrev Xl:=A 7 (w W8 W8) (B 4 (k (c Xa Xa) (l (my 6 66 60) (d (a (m (a (n pK FF) Xb) (S 0 (f pL pL) Xb)) (c kV aO)) Xf))) (e (B 2 Xi Xi) (a (a FK FK) FL)))
lemma qqT:M 2 2 1 0 0 0 2 1 19 0 0:=R rfl
lemma qqU:M 2 2 1 0 0 0 2 1 19 0 1:=R rfl
lemma qqV:M 2 2 1 0 0 0 2 1 21 0 0:=R rfl
lemma qqW:M 2 2 1 0 0 0 2 1 21 0 1:=R rfl
lemma qqX:M 2 2 1 0 0 0 2 1 23 0 0:=R rfl
lemma qqY:M 2 2 1 0 0 0 2 1 23 0 1:=R rfl
lemma qqZ:M 3 2 1 0 0 0 3 1 25 0 0:=R rfl
lemma qq0:M 3 2 1 0 0 0 3 1 25 0 1:=R rfl
lemma qq1:M 2 2 1 0 0 0 2 1 28 0 0:=R rfl
lemma qq2:M 2 2 1 0 0 0 2 1 28 0 1:=R rfl
lemma qq3:M 2 2 1 0 0 0 2 1 30 0 0:=R rfl
lemma qq4:M 2 2 1 0 0 0 2 1 30 0 1:=R rfl
lemma qq5:M 2 2 1 0 0 0 2 1 32 0 0:=R rfl
lemma qq6:M 2 2 1 0 0 0 2 1 32 0 1:=R rfl
lemma qq7:M 2 1 2 0 0 2 0 1 34 0 0:=Q rfl
lemma qq8:M 2 1 2 0 0 2 0 1 34 1 0:=Q rfl
lemma qq9:M 3 2 1 0 0 0 3 1 36 0 0:=R rfl
lemma qrA:M 3 2 1 0 0 0 3 1 36 0 1:=R rfl
abbrev Xm:=S 0 bL c1
abbrev bY:=mz 2 11 1
abbrev kZ:=c bY bY
abbrev k0:=n aW aN
abbrev pN:=n aW k0
abbrev dR:=n aW pN
abbrev Xn:=a dR (b (mz 5 12 5) (my 5 12 12))
abbrev Xo:=e aV bF
abbrev eY:=e aV Xo
abbrev wF:=e aV eY
abbrev wG:=e aV (e aV wF)
abbrev Xp:=o wG (b (mz 9 12 9) (my 9 12 12))
abbrev dS:=c c2 hL
abbrev wH:=mz 4 6 2
abbrev FM:=b wH wH
abbrev wI:=Z 1 0 0 (U (V kM)) (V kM)
abbrev Xq:=n cQ aD
abbrev pO:=Z 3 0 0 (V wI) (V (U Xq))
abbrev FN:=r pO EK
abbrev Xr:=Z 7 0 0 (X 2 0 0 (V hU) hU) (V FN)
abbrev wJ:=g bL bL
abbrev Xs:=o wJ (b (my 4 7 7) (mz 4 7 4))
abbrev k1:=d Xs Xs
abbrev Xt:=g (n (o dS FM) (g Xr Xr)) (b k1 k1)
abbrev Xu:=g k1 k1
abbrev k2:=g Xu Xu
abbrev Xv:=b k2 k2
abbrev k3:=t cR cA
abbrev wK:=c kC kC
abbrev Xw:=c eJ eJ
abbrev Xx:=my 2 14 7
abbrev Xy:=o (n WQ dM) (e Xx (b (my 6 14 14) (mz 6 14 6)))
abbrev Xz:=e (a (n k3 wK) Xw) (b Xy Xy)
abbrev pP:=b (mz 5 11 5) (my 5 11 11)
abbrev wL:=a k0 pP
abbrev FO:=d wL wL
abbrev FP:=X 5 0 0 aN (V aN)
abbrev wM:=my 2 5 3
abbrev f3:=b (my 4 8 8) (mz 4 8 4)
abbrev iK:=e fO f3
abbrev XA:=n wM iK
abbrev XB:=a (n (v k3 (r vW vW)) FP) (b XA XA)
abbrev XC:=F 2 Xv (F 2 (b FO FO) (s XB XB))
abbrev FQ:=mz 3 131 2
abbrev XD:=B 2 (my 5 131 122) (e (f (f cG fL) WC) (c FQ (b FQ FQ)))
abbrev XE:=q XD XD
abbrev wN:=mz 2 10 2
abbrev dT:=e wN aA
abbrev f4:=e E8 dT
abbrev pQ:=b f4 f4
abbrev FR:=c pQ pQ
abbrev wO:=g FR FR
abbrev XF:=mz 8 10 7
abbrev k4:=b cD cD
abbrev XG:=mz 4 5 1
abbrev f5:=b XG XG
abbrev pR:=a k4 (c f5 f5)
abbrev iL:=n aW kI
abbrev FS:=my 5 6 5
abbrev pS:=mz 4 5 2
abbrev iM:=my 3 4 2
abbrev k5:=L 3 aF FE
abbrev FT:=O 3 iM k5
abbrev XH:=L 3 (t cA cA) FT
abbrev FU:=O 5 pS XH
abbrev XI:=O 5 aE (x FS (H 5 pS FU))
abbrev XJ:=my 5 65 34
abbrev FV:=my 2 18 18
abbrev FW:=mz 2 18 2
abbrev XK:=e FW aY
abbrev cJ:=e FV XK
abbrev FX:=my 2 34 34
abbrev wP:=e FX (e (mz 2 34 2) a6)
abbrev XL:=a (a (o aK fP) cJ) wP
abbrev wQ:=c XJ (b XL XL)
abbrev XM:=n aW f4
abbrev FY:=my 2 22 22
abbrev cK:=o aD aP
abbrev FZ:=e FY (e (mz 2 22 2) cK)
abbrev k6:=a XM FZ
abbrev F0:=b k6 k6
abbrev XN:=a k6 k6
abbrev wR:=c a0 a0
abbrev F1:=O 5 a0 XH
abbrev pT:=my 5 33 17
abbrev XO:=c pT F0
abbrev XP:=d XO XO
abbrev XQ:=y (d (y (a wO wO) (y wO (F 5 (b XF (d pR pR)) (O 5 iL (O 5 kI (O 5 cW XI)))))) (d wQ wQ)) (d (E 5 (a F0 F0) (D 5 XN (a (a (y kY (G 5 wR F1)) (b cC cC)) (b wP wP)))) (a XP XP))
abbrev XR:=A 10 XQ XQ
abbrev XS:=mz 4 131 2
abbrev XT:=b XS XS
abbrev XU:=mz 4 65 2
abbrev XV:=b XU XU
abbrev XW:=mz 4 33 2
abbrev F2:=b XW XW
abbrev XX:=b iM iM
abbrev XY:=v c2 XX
abbrev XZ:=a XY dG
abbrev F3:=f hK XZ
abbrev F4:=mz 3 6 3
abbrev f6:=b F4 (my 3 6 6)
abbrev eZ:=o aD f6
abbrev F5:=a aH eZ
abbrev F6:=a aC F5
abbrev X0:=mz 6 33 5
abbrev iN:=e eO (e eO o6)
abbrev X1:=e eO iN
abbrev X2:=a (e F6 (c F6 F6)) (b X0 X1)
abbrev iO:=my 2 6 5
abbrev X3:=a bL bL
abbrev iP:=c iO X3
abbrev F7:=c iP iP
abbrev F8:=g F7 F7
abbrev X4:=a F8 F8
abbrev X5:=L 1 cH cH
abbrev X6:=H 2 cH X5
abbrev pU:=p aQ X6
abbrev X7:=j X4 (j F8 (H 3 aQ (O 3 aQ pU)))
abbrev F9:=a aH h7
abbrev f7:=a aC F9
abbrev X8:=c f7 f7
abbrev Ga:=j X2 (a X7 (e f7 X8))
abbrev bH:=a aC aC
abbrev pV:=n aU cS
abbrev wS:=a pV a5
abbrev bI:=a bH (a aC wS)
abbrev Gb:=a cH cS
abbrev wT:=f bG Gb
abbrev Gc:=f aC wT
abbrev Gd:=f bI (a Gc aO)
abbrev X9:=W (my 2 262 227) (f Gd Gd)
abbrev Ya:=mz 2 65 1
abbrev Yb:=c Ya Ya
abbrev cL:=S 0 Fr cU
abbrev iQ:=T 1 b6 cL
abbrev pW:=f aI iQ
abbrev Ge:=f b9 pW
abbrev Yc:=a Ge j8
abbrev Yd:=mz 2 131 1
abbrev Ye:=b (my 4 33 33) (mz 4 33 4)
abbrev iR:=b (my 4 16 16) (mz 4 16 4)
abbrev Yf:=s pW pW
abbrev Yg:=my 3 18 18
abbrev Gf:=b (mz 3 18 3) Yg
abbrev Yh:=a (a bC h7) Gf
abbrev Yi:=a (a (d Yh Yh) (b (my 6 33 33) (mz 6 33 6))) (b (my 6 67 67) (mz 6 67 6))
abbrev qr6:=J 35 (J 20 (K 8 (K 4 (K 2 (K 2 (i (i (z (h (h (i qqT qqU) (h (i qqV qqW) (h (i qqX qqY) (i qqZ qq0)))) (h (h (i qq1 qq2) (i qq3 qq4)) (h (i qq5 qq6) (h (z qq7 qq8) (i qq9 qrA))))) (N (U (V (a Xm kZ))))) (N (U (V (b Xn Xn))))) (N (U (V (b Xp Xp))))) (N (U (V (F 1 Xt Xt))))) (N (U (F 2 Xv (F 1 Xz Xz))))) (N (U (m XC XC)))) (N (U (C 4 XE XE)))) (N (U XR))) (N (U (B 20 (C 7 (C 6 (m (c XT XT) (m (c XV XV) (m (c F2 F2) (m (c j3 j3) (t F3 F3))))) (B 6 (my 6 262 227) (j Ga Ga))) (k (D 2 X9 X9) (b (q (a (f Yb Yc) (c Yd Yd)) (m (b (my 4 131 131) (mz 4 131 4)) (m (b (my 4 65 65) (mz 4 65 4)) (m Ye (m iR Yf))))) (a Yi Yi)))) XR)))
lemma qr7:M 3 2 1 0 0 0 3 1 39 0 0:=R rfl
lemma qr8:M 3 2 1 0 0 0 3 1 39 0 1:=R rfl
lemma qr9:M 2 2 1 0 0 0 2 1 42 0 0:=R rfl
lemma qsA:M 2 2 1 0 0 0 2 1 42 0 1:=R rfl
lemma qsB:M 2 2 1 0 0 0 2 1 44 0 0:=R rfl
lemma qsC:M 2 2 1 0 0 0 2 1 44 0 1:=R rfl
lemma qsD:M 2 1 2 0 0 2 0 1 46 0 0:=Q rfl
lemma qsE:M 2 1 2 0 0 2 0 1 46 1 0:=Q rfl
lemma qsF:M 2 2 1 0 0 0 2 1 48 0 0:=R rfl
lemma qsG:M 2 2 1 0 0 0 2 1 48 0 1:=R rfl
lemma qsH:M 2 2 1 0 0 0 2 1 50 0 0:=R rfl
lemma qsI:M 2 2 1 0 0 0 2 1 50 0 1:=R rfl
lemma qsJ:M 2 2 1 0 0 0 2 1 52 0 0:=R rfl
lemma qsK:M 2 2 1 0 0 0 2 1 52 0 1:=R rfl
lemma qsL:M 2 2 1 0 0 0 2 1 54 0 0:=R rfl
lemma qsM:M 2 2 1 0 0 0 2 1 54 0 1:=R rfl
lemma qsN:M 3 1 2 0 0 3 0 1 56 0 0:=Q rfl
lemma qsO:M 3 1 2 0 0 3 0 1 56 1 0:=Q rfl
lemma qsP:M 3 2 1 0 0 0 3 1 59 0 0:=R rfl
lemma qsQ:M 3 2 1 0 0 0 3 1 59 0 1:=R rfl
lemma qsR:M 2 2 1 0 0 0 2 1 62 0 0:=R rfl
lemma qsS:M 2 2 1 0 0 0 2 1 62 0 1:=R rfl
lemma qsT:M 2 2 1 0 0 0 2 1 64 0 0:=R rfl
lemma qsU:M 2 2 1 0 0 0 2 1 64 0 1:=R rfl
lemma qsV:M 2 1 2 0 0 2 0 1 66 0 0:=Q rfl
lemma qsW:M 2 1 2 0 0 2 0 1 66 1 0:=Q rfl
lemma qsX:M 2 2 1 0 0 0 2 1 68 0 0:=R rfl
lemma qsY:M 2 2 1 0 0 0 2 1 68 0 1:=R rfl
lemma qsZ:M 2 2 1 0 0 0 2 1 70 0 0:=R rfl
lemma qs0:M 2 2 1 0 0 0 2 1 70 0 1:=R rfl
lemma qs1:M 2 2 1 0 0 0 2 1 72 0 0:=R rfl
lemma qs2:M 2 2 1 0 0 0 2 1 72 0 1:=R rfl
lemma qs3:M 2 1 2 0 0 2 0 1 74 0 0:=Q rfl
lemma qs4:M 2 1 2 0 0 2 0 1 74 1 0:=Q rfl
lemma qs5:M 3 2 1 0 0 0 3 1 76 0 0:=R rfl
lemma qs6:M 3 2 1 0 0 0 3 1 76 0 1:=R rfl
abbrev wU:=b (mz 5 6 5) (my 5 6 6)
abbrev pX:=b eX eX
abbrev Gg:=g wU pX
abbrev k7:=mz 6 10 3
abbrev wV:=b k7 k7
abbrev Yj:=a Gg wV
abbrev bJ:=n aU a3
abbrev c4:=g bJ bJ
abbrev pY:=g c4 c4
abbrev Yk:=a pY pY
abbrev Yl:=my 2 10 8
abbrev wW:=r dS Xq
abbrev pZ:=a wW b4
abbrev e0:=o aK Fn
abbrev Ym:=mz 10 10 4
abbrev Gh:=b Ym Ym
abbrev Yn:=a (d (E 1 Yl pZ) e0) Gh
abbrev a7:=S 0 a4 a4
abbrev aM:=c ES bW
abbrev a8:=Y 5 0 0 a7 (U aM)
abbrev Yo:=d a8 a8
abbrev Gi:=t v5 v5
abbrev wX:=my 5 18 9
abbrev Yp:=b wX wX
abbrev Yq:=my 10 18 9
abbrev Yr:=mz 18 20 9
abbrev Ys:=a (g (d (a (E 4 v5 (q Gi Gi)) cY) Yp) (b Yq Yq)) (b Yr Yr)
abbrev k8:=my 5 9 5
abbrev Gj:=b k8 k8
abbrev Yt:=b k8 Gj
abbrev Yu:=g Yt Yt
abbrev Yv:=a Yu Yu
abbrev wY:=a Yv Yv
abbrev Yw:=mz 9 10 4
abbrev Yx:=b Yw Yw
abbrev wZ:=my 2 10 7
abbrev Yy:=c c2 oR
abbrev p0:=g Yy c3
abbrev Yz:=f p0 p0
abbrev k9:=c hX aW
abbrev dU:=S 0 k9 a4
abbrev YA:=E 1 wZ dU
abbrev lA:=mz 4 10 1
abbrev p1:=b lA lA
abbrev p2:=o bE cF
abbrev f8:=b (mz 5 10 5) (my 5 10 10)
abbrev YB:=my 5 18 6
abbrev iS:=e kT iF
abbrev YC:=a iS iS
abbrev f9:=e aV iB
abbrev p3:=b f9 f9
abbrev Gk:=g p3 p3
abbrev w0:=r cI cI
abbrev Gl:=n fI (a w0 w0)
abbrev w1:=my 4 8 7
abbrev Gm:=T 0 eE eE
abbrev lB:=e cR Gm
abbrev gA:=c aQ iP
abbrev Gn:=n lB gA
abbrev Go:=e (a Gl Gl) (a (c w1 (b w1 Gn)) (n cD fS))
abbrev iT:=a aK aK
abbrev p4:=e bW iT
abbrev YD:=my 2 9 3
abbrev YE:=c YD YD
abbrev lC:=a bM YE
abbrev YF:=c lC lC
abbrev Gp:=c YF YF
abbrev lD:=my 5 9 6
abbrev p5:=mz 4 9 3
abbrev YG:=b p5 Xo
abbrev w2:=e eT YG
abbrev Gq:=b lD w2
abbrev YH:=g Gq Gq
abbrev YI:=g (e (a (g wW iI) p4) (c Gp Gp)) (g YH YH)
abbrev YJ:=my 4 18 6
abbrev iU:=my 2 18 9
abbrev YK:=a iG iG
abbrev YL:=v bK c4
abbrev w3:=c bK bK
abbrev p6:=a w3 b7
abbrev iV:=e bK dI
abbrev bN:=c aR b7
abbrev Gr:=a iV bN
abbrev YM:=e lC (o YL (e p6 Gr))
abbrev w4:=b dN dN
abbrev p7:=c w4 w4
abbrev YN:=v dN p7
abbrev YO:=o (c f0 f0) YN
abbrev c5:=E 1 wM cL
abbrev lE:=E 1 wM c5
abbrev Gs:=c hN hN
abbrev lF:=e EV a3
abbrev w5:=a lF lF
abbrev gB:=c w5 w5
abbrev YP:=Z 10 0 0 (U (V (U cI))) gB
abbrev gC:=Z 2 0 0 (U (V (U eD))) b6
abbrev gD:=c gC gC
abbrev w6:=e (my 2 10 9) (a gD gD)
abbrev Gt:=b w6 w6
abbrev YQ:=c Gt Gt
abbrev YR:=b (g (e (a lE cD) (n bN (g Gs Gs))) (d YP YP)) (g YQ YQ)
abbrev YS:=L 2 (b (d (b (d WZ (b YJ YJ)) (e iU YK)) (b YM YM)) (g YO YO)) (L 1 YR YR)
abbrev w7:=mz 5 9 2
abbrev dV:=my 3 5 2
abbrev p8:=e dV bV
abbrev p9:=c fY h6
abbrev Gu:=e fY p9
abbrev YT:=n p8 Gu
abbrev YU:=a (b w7 eV) YT
abbrev YV:=c YU YU
abbrev YW:=u (d YV YV) W0
abbrev YX:=l YW YW
abbrev w8:=g c3 c3
abbrev qA:=c lF lF
abbrev YY:=n cI qA
abbrev YZ:=n w8 (g YY YY)
abbrev Gv:=mz 5 6 2
abbrev cM:=mr 2 6
abbrev Gw:=c cM bK
abbrev Gx:=my 3 6 2
abbrev Y0:=b Gx Gx
abbrev Gy:=mz 5 7 3
abbrev w9:=b Gy (b Gy Gy)
abbrev Y1:=b k8 iL
abbrev Y2:=b v3 v3
abbrev Y3:=v Y1 (b v2 Y2)
abbrev Y4:=r Y3 Y3
abbrev Y5:=n (t YZ (n (B 1 Gv (e Gw Y0)) (c w9 w9))) Y4
abbrev Y6:=L 1 Y5 Y5
abbrev Y7:=my 7 18 9
abbrev xA:=my 5 9 4
abbrev qB:=b xA xA
abbrev Y8:=b xA qB
abbrev xB:=g WU Y8
abbrev Y9:=b xB xB
abbrev Za:=b (d (e (mr 2 18) (c iU iU)) (b Y7 Y7)) (g Y9 Y9)
abbrev Zb:=g xB xB
abbrev lG:=S 0 Yy b6
abbrev xC:=T 2 eE FD
abbrev Zc:=my 6 18 9
abbrev xD:=my 10 18 10
abbrev Gz:=e aM a8
abbrev xE:=e aM Gz
abbrev Zd:=e aM xE
abbrev Ze:=my 4 10 6
abbrev Zf:=my 2 5 0
abbrev dW:=a bE (c Zf Zf)
abbrev lH:=c dW dW
abbrev GA:=a (b Ze Ze) lH
abbrev Zg:=S 0 dS aR
abbrev GB:=mz 4 10 4
abbrev gE:=b (my 4 10 10) GB
abbrev qC:=S 0 cL a4
abbrev GC:=s qC qC
abbrev Zh:=m gE GC
abbrev GD:=mz 18 20 10
abbrev Zi:=b GD GD
abbrev Zj:=mz 9 20 5
abbrev Zk:=b Zj Zj
abbrev xF:=b Zk Zk
abbrev Zl:=d xF xF
abbrev Zm:=b (b (k (d GA GA) (k GA (q (S 0 Zg aM) Zh))) Zi) Zl
abbrev Zn:=b wY wY
abbrev Zo:=b xF xF
abbrev GF:=c bW bW
abbrev gF:=a GF dW
abbrev lI:=c aM dW
abbrev GG:=a p4 lI
abbrev lJ:=e bK f6
abbrev GH:=e cM lJ
abbrev Zp:=x (d Zo Zo) (x Zl (x Zi (x GD (C 5 (e gF (e gF GG)) (C 5 (c gF gF) (m (q qC GC) (F 1 GH GH)))))))
abbrev Zq:=D 10 (x (j Zm Zm) (b Ys (d Zn Zn))) (y Zp Zp)
abbrev qtF:=K 42 (K 21 (K 10 (K 5 (K 5 (i (J 1 (z (h (h (h (i qr7 qr8) (h (i qr9 qsA) (h (i qsB qsC) (z qsD qsE)))) (h (h (i qsF qsG) (i qsH qsI)) (h (i qsJ qsK) (h (i qsL qsM) (z qsN qsO))))) (h (h (i qsP qsQ) (h (i qsR qsS) (h (i qsT qsU) (z qsV qsW)))) (h (h (i qsX qsY) (i qsZ qs0)) (h (i qs1 qs2) (h (z qs3 qs4) (i qs5 qs6)))))) (N (U (V (U (a Yj Yk)))))) (N (U (V (U (a Yn (a (d a7 Yo) Gh))))))) (N (U (V (U (mz 18 40 10)))))) (N (U (V (U (b Ys (d wY wY))))))) (N (U (V (U (m (b (b (s (m Yx (q vF (W wZ Yz))) (d (a (E 1 wZ YA) p1) (a cF p2))) (g (d (a cE f8) (b YB YB)) (d YC YC))) (d (a Gk Gk) Go)) (B 1 YI YI))))))) (N (U (V (U (y YS YS)))))) (N (U (V (F 9 (D 6 YX YX) (L 5 (L 2 Y6 Y6) (l (F 1 Za Za) (l (g Zb Zb) (g (c (c (m (c lG hZ) (D 2 aM (m b8 xC))) Gp) (c Zc (a iD iD))) (b xD (b xD (b xD (b xD (g xE Zd)))))))))))))) (N (U (F 21 Zq Zq)))
abbrev GI:=c bF bF
abbrev Zr:=e eT GI
abbrev Zs:=c Zr v1
abbrev GJ:=my 4 10 4
abbrev qD:=c hM hM
abbrev Zt:=n iI qD
abbrev Zu:=d Zt Zt
abbrev Zv:=e GJ Zu
abbrev lK:=n bS bC
abbrev lL:=n oK (Z 3 0 0 (V (U aF)) (U (V (U aF))))
abbrev qE:=b fQ fQ
abbrev xG:=b fQ qE
abbrev GK:=my 4 5 2
abbrev lM:=b GK GK
abbrev GM:=r kY kY
abbrev qF:=v aV pG
abbrev xH:=mz 9 9 5
abbrev Zw:=o (c h4 Zr) (n h4 (b qF (b xH (b xH xH))))
abbrev gG:=a bU bU
abbrev xI:=e c2 cB
abbrev Zx:=g dP dP
abbrev xJ:=n xI Zx
abbrev xK:=my 3 4 3
abbrev Zy:=b xK xK
abbrev gH:=r Zy Zy
abbrev GN:=a gH gH
abbrev xL:=b (mz 5 16 5) (my 5 16 16)
abbrev Zz:=a kL xL
abbrev GO:=b (my 5 32 29) (b Zz Zz)
abbrev ZA:=c (t (a (o wI bU) gG) (a (a xJ GN) (a GN GN))) GO
abbrev iW:=e bF (c dJ dJ)
abbrev ZB:=n (mz 8 9 3) (r iW (b iW iW))
abbrev gI:=g bC bC
abbrev ZC:=t cM cM
abbrev qG:=W cM ZC
abbrev GP:=p oU qG
abbrev ZD:=p bK GP
abbrev qH:=u gI ZD
abbrev lN:=b fY fY
abbrev ZE:=a cI lN
abbrev GQ:=c ZE ZE
abbrev ZF:=d GQ GQ
abbrev GR:=mz 10 17 9
abbrev xM:=g dR dR
abbrev GS:=c pQ Gt
abbrev xN:=c cV cV
abbrev ZG:=e cV V2
abbrev ZH:=d xN (e cV (e cV ZG))
abbrev ZI:=b GR (b ZH ZH)
abbrev a9:=b (mz 3 16 3) (my 3 16 16)
abbrev ZJ:=c a9 a9
abbrev ZK:=c bG bG
abbrev ZL:=r pO wK
abbrev bO:=mz 5 5 4
abbrev gJ:=X 5 0 0 bO (V aN)
abbrev GU:=o ZL (X 5 0 0 bO (V gJ))
abbrev ZM:=a (c oT ZJ) (a (c vA ZK) GU)
abbrev qI:=my 3 5 3
abbrev ZN:=b qI qI
abbrev GV:=c ZN ZN
abbrev qJ:=g GV GV
abbrev GW:=a qJ qJ
abbrev ZO:=my 3 17 13
abbrev lO:=O 3 a3 k5
abbrev ZP:=j ZK (H 3 a3 (H 3 a3 lO))
abbrev ZQ:=my 3 7 6
abbrev GX:=mz 5 7 2
abbrev ZR:=b GX GX
abbrev GY:=o lL (b GX ZR)
abbrev qK:=a f4 f4
abbrev ZS:=l (d ZM ZM) (e (j GW (p ZO ZP)) (a (n (e ZQ (c eG eG)) (c GY pQ)) (c (a GY GY) (b qK qK))))
abbrev ZT:=mz 9 16 4
abbrev ZU:=b ZT ZT
abbrev ZV:=b ZU ZU
abbrev ZW:=my 8 18 8
abbrev GZ:=my 4 8 3
abbrev ZX:=S 0 dS cB
abbrev ZY:=e ZX eZ
abbrev bZ:=my 3 10 5
abbrev qL:=b bZ bZ
abbrev G0:=g k0 k0
abbrev xO:=d qL G0
abbrev ZZ:=s (b ZW ZW) (o (F 1 (b GZ GZ) ZY) xO)
abbrev Z0:=c Fu Fu
abbrev G1:=d Z0 Z0
abbrev Z1:=g G1 G1
abbrev xP:=d aZ aZ
abbrev G2:=d xP xP
abbrev dX:=d Gm Gm
abbrev Z2:=s cA cA
abbrev G3:=j dX (H 2 c2 Z2)
abbrev G4:=my 5 9 3
abbrev lP:=b G4 G4
abbrev Z3:=mz 9 17 6
abbrev Z4:=b Z3 Z3
abbrev G5:=g iW iW
abbrev Z5:=e bF eV
abbrev G6:=g eV eV
abbrev G7:=a G5 (o Z5 G6)
abbrev Z6:=A 11 (y (D 2 (a (O 3 (r Zs Zs) (l Zv (W (a (c lK lL) xG) (n (g xC lM) GM)))) (c Zw Zw)) (t ZA ZA)) (D 2 (j (r ZB ZB) (v (l dK (b (u iF qH) dK)) WO)) (b (m (g ZF ZF) (B 2 (b GR GR) (F 2 xM (q gE (q aJ (W bW (t h5 h5))))))) (a (g GS GS) ZI)))) (y (w ZS ZS) (l (F 2 (g ZV ZV) (B 1 ZZ ZZ)) (d (j (b Z1 Z1) (b (G 3 G2 (g G3 lP)) (b Z4 Z4))) (b G7 G7))))
abbrev Z7:=D 21 Z6 Z6
lemma qtM:M 2 2 1 0 0 0 2 1 79 0 0:=R rfl
lemma qtN:M 2 2 1 0 0 0 2 1 79 0 1:=R rfl
lemma qtO:M 2 2 1 0 0 0 2 1 81 0 0:=R rfl
lemma qtP:M 2 2 1 0 0 0 2 1 81 0 1:=R rfl
lemma qtQ:M 2 2 1 0 0 0 2 1 83 0 0:=R rfl
lemma qtR:M 2 2 1 0 0 0 2 1 83 0 1:=R rfl
lemma qtS:M 3 2 1 0 0 0 3 1 85 0 0:=R rfl
lemma qtT:M 3 2 1 0 0 0 3 1 85 0 1:=R rfl
lemma qtU:M 2 2 1 0 0 0 2 1 88 0 0:=R rfl
lemma qtV:M 2 2 1 0 0 0 2 1 88 0 1:=R rfl
lemma qtW:M 2 2 1 0 0 0 2 1 90 0 0:=R rfl
lemma qtX:M 2 2 1 0 0 0 2 1 90 0 1:=R rfl
lemma qtY:M 2 2 1 0 0 0 2 1 92 0 0:=R rfl
lemma qtZ:M 2 2 1 0 0 0 2 1 92 0 1:=R rfl
lemma qt0:M 2 1 2 0 0 2 0 1 94 0 0:=Q rfl
lemma qt1:M 2 1 2 0 0 2 0 1 94 1 0:=Q rfl
lemma qt2:M 3 2 1 0 0 0 3 1 96 0 0:=R rfl
lemma qt3:M 3 2 1 0 0 0 3 1 96 0 1:=R rfl
lemma qt4:M 2 2 1 0 0 0 2 1 99 0 0:=R rfl
lemma qt5:M 2 2 1 0 0 0 2 1 99 0 1:=R rfl
lemma qt6:M 2 2 1 0 0 0 2 1 101 0 0:=R rfl
lemma qt7:M 2 2 1 0 0 0 2 1 101 0 1:=R rfl
lemma qt8:M 2 2 1 0 0 0 2 1 103 0 0:=R rfl
lemma qt9:M 2 2 1 0 0 0 2 1 103 0 1:=R rfl
lemma quA:M 3 2 1 0 0 0 3 1 105 0 0:=R rfl
lemma quB:M 3 2 1 0 0 0 3 1 105 0 1:=R rfl
lemma quC:M 2 2 1 0 0 0 2 1 108 0 0:=R rfl
lemma quD:M 2 2 1 0 0 0 2 1 108 0 1:=R rfl
lemma quE:M 2 2 1 0 0 0 2 1 110 0 0:=R rfl
lemma quF:M 2 2 1 0 0 0 2 1 110 0 1:=R rfl
lemma quG:M 2 2 1 0 0 0 2 1 112 0 0:=R rfl
lemma quH:M 2 2 1 0 0 0 2 1 112 0 1:=R rfl
lemma quI:M 2 1 2 0 0 2 0 1 114 0 0:=Q rfl
lemma quJ:M 2 1 2 0 0 2 0 1 114 1 0:=Q rfl
lemma quK:M 3 2 1 0 0 0 3 1 116 0 0:=R rfl
lemma quL:M 3 2 1 0 0 0 3 1 116 0 1:=R rfl
lemma quM:M 2 2 1 0 0 0 2 1 119 0 0:=R rfl
lemma quN:M 2 2 1 0 0 0 2 1 119 0 1:=R rfl
lemma quO:M 2 2 1 0 0 0 2 1 121 0 0:=R rfl
lemma quP:M 2 2 1 0 0 0 2 1 121 0 1:=R rfl
lemma quQ:M 2 2 1 0 0 0 2 1 123 0 0:=R rfl
lemma quR:M 2 2 1 0 0 0 2 1 123 0 1:=R rfl
lemma quS:M 3 2 1 0 0 0 3 1 125 0 0:=R rfl
lemma quT:M 3 2 1 0 0 0 3 1 125 0 1:=R rfl
lemma quU:M 2 2 1 0 0 0 2 1 128 0 0:=R rfl
lemma quV:M 2 2 1 0 0 0 2 1 128 0 1:=R rfl
lemma quW:M 2 2 1 0 0 0 2 1 130 0 0:=R rfl
lemma quX:M 2 2 1 0 0 0 2 1 130 0 1:=R rfl
lemma quY:M 2 2 1 0 0 0 2 1 132 0 0:=R rfl
lemma quZ:M 2 2 1 0 0 0 2 1 132 0 1:=R rfl
lemma qu0:M 2 2 1 0 0 0 2 1 134 0 0:=R rfl
lemma qu1:M 2 2 1 0 0 0 2 1 134 0 1:=R rfl
lemma qu2:M 2 2 1 0 0 0 2 1 136 0 0:=R rfl
lemma qu3:M 2 2 1 0 0 0 2 1 136 0 1:=R rfl
lemma qu4:M 2 2 1 0 0 0 2 1 138 0 0:=R rfl
lemma qu5:M 2 2 1 0 0 0 2 1 138 0 1:=R rfl
lemma qu6:M 2 2 1 0 0 0 2 1 140 0 0:=R rfl
lemma qu7:M 2 2 1 0 0 0 2 1 140 0 1:=R rfl
lemma qu8:M 2 2 1 0 0 0 2 1 142 0 0:=R rfl
lemma qu9:M 2 2 1 0 0 0 2 1 142 0 1:=R rfl
lemma qvA:M 3 2 1 0 0 0 3 1 144 0 0:=R rfl
lemma qvB:M 3 2 1 0 0 0 3 1 144 0 1:=R rfl
lemma qvC:M 2 2 1 0 0 0 2 1 147 0 0:=R rfl
lemma qvD:M 2 2 1 0 0 0 2 1 147 0 1:=R rfl
lemma qvE:M 3 2 1 0 0 0 3 1 149 0 0:=R rfl
lemma qvF:M 3 2 1 0 0 0 3 1 149 0 1:=R rfl
lemma qvG:M 2 2 1 0 0 0 2 1 152 0 0:=R rfl
lemma qvH:M 2 2 1 0 0 0 2 1 152 0 1:=R rfl
lemma qvI:M 2 2 1 0 0 0 2 1 154 0 0:=R rfl
lemma qvJ:M 2 2 1 0 0 0 2 1 154 0 1:=R rfl
lemma qvK:M 3 1 2 0 0 3 0 1 156 0 0:=Q rfl
lemma qvL:M 3 1 2 0 0 3 0 1 156 1 0:=Q rfl
abbrev a1:=a a7 aJ
abbrev G8:=mz 2 20 1
abbrev qM:=c G8 G8
abbrev Z8:=a a1 qM
abbrev Z9:=a Fe kZ
abbrev bA:=mz 2 21 1
abbrev qN:=c bA bA
abbrev paA:=e a8 (c a8 a8)
abbrev paB:=b oP pO
abbrev paC:=n lB (a paB paB)
abbrev paD:=mz 4 7 2
abbrev paE:=o c3 (b paD paD)
abbrev b0:=b (mz 3 20 3) (my 3 20 20)
abbrev paF:=my 4 20 10
abbrev xQ:=a a8 bU
abbrev G9:=c (c b0 b0) (b paF xQ)
abbrev lQ:=my 5 8 7
abbrev xR:=b lQ (b dR dR)
abbrev Ha:=g xR xR
abbrev xS:=a Ha Ha
abbrev xT:=E 1 hZ (t VG lG)
abbrev lR:=b dV dV
abbrev iX:=c dV lR
abbrev Hb:=n bJ (r iX iX)
abbrev paG:=c xT Hb
abbrev paH:=m xS (m Ha (F 1 paG paG))
abbrev xU:=c dI dI
abbrev Hc:=b (mz 7 10 7) (my 7 10 10)
abbrev Hd:=d aM Hc
abbrev paI:=mz 9 20 4
abbrev paJ:=b paI paI
abbrev paK:=a (a (v (n pL xU) Y2) (b Hd Hd)) (b paJ paJ)
abbrev paL:=B 1 paK paK
abbrev e1:=S 0 cA b6
abbrev paM:=my 3 8 3
abbrev paN:=b paM paM
abbrev paO:=d e1 paN
abbrev paP:=mz 8 10 3
abbrev paQ:=b paP paP
abbrev xV:=d cA wI
abbrev paR:=a xV hN
abbrev paS:=mz 9 10 6
abbrev He:=b paS paS
abbrev paT:=g He dO
abbrev qO:=g paT paT
abbrev qP:=e bW a5
abbrev lS:=b h2 cD
abbrev e2:=b pS pS
abbrev paU:=c e2 e2
abbrev lT:=a (c h2 lS) paU
abbrev paV:=mz 10 10 6
abbrev Hf:=e aM Yo
abbrev paW:=g (e qP (c qP lT)) (b paV (b paV Hf))
abbrev paX:=g paW paW
abbrev Hg:=my 4 18 5
abbrev paY:=e (a iV Gr) (b Zc (a f0 f0))
abbrev paZ:=e (d (a v6 (d o1 o1)) (b Hg Hg)) (c paY paY)
abbrev pa0:=m (b (b (q (a (g paO dR) paQ) (d (f pZ paR) (a Gg pY))) qO) paX) (F 1 paZ paZ)
abbrev qvR:=K 10 (J 4 (J 4 (i (z (h (h (h (h (i qtM qtN) (h (i qtO qtP) (h (i qtQ qtR) (i qtS qtT)))) (h (h (i qtU qtV) (i qtW qtX)) (h (i qtY qtZ) (h (z qt0 qt1) (i qt2 qt3))))) (h (h (i qt4 qt5) (h (i qt6 qt7) (h (i qt8 qt9) (i quA quB)))) (h (h (i quC quD) (i quE quF)) (h (i quG quH) (h (z quI quJ) (i quK quL)))))) (h (h (h (i quM quN) (h (i quO quP) (i quQ quR))) (h (i quS quT) (h (i quU quV) (h (i quW quX) (h (i quY quZ) (h (i qu0 qu1) (i qu2 qu3))))))) (h (h (i qu4 qu5) (h (i qu6 qu7) (h (i qu8 qu9) (i qvA qvB)))) (h (h (i qvC qvD) (i qvE qvF)) (h (i qvG qvH) (h (i qvI qvJ) (z qvK qvL))))))) (N (U (V (a Z8 (a Z9 qN)))))) (N (U (V (a (a (a paA paA) (c (a paC paC) (b (my 4 20 11) (a paE paE)))) (a G9 G9)))))) (N (U (V (m paH paH))))) (N (U (V (U (m paL paL)))))) (N (U (V (U (y pa0 pa0)))))
abbrev Hh:=g f9 f9
abbrev Hi:=d (a (d pZ e0) Yx) (a Hh Hh)
abbrev pa1:=B 1 Hi Hi
abbrev Hj:=e a1 xQ
abbrev pa2:=e a1 Hj
abbrev pa3:=d aA vN
abbrev pa4:=a pa3 pa3
abbrev pa5:=a dT dT
abbrev Hk:=c pa5 pa5
abbrev lU:=b FS k0
abbrev qQ:=b eX pX
abbrev Hl:=g qQ qQ
abbrev Hm:=mz 9 20 6
abbrev xW:=o bE pN
abbrev pa6:=g xW xW
abbrev e3:=mr 3 5
abbrev iY:=b e3 dV
abbrev Hn:=O 1 vS iY
abbrev pa7:=G 1 dG Hn
abbrev pa8:=b lP lP
abbrev pa9:=c G4 pa8
abbrev pbA:=g pa9 pa9
abbrev pbB:=q (b Go Go) (b (B 2 Hm (m pa6 (F 1 pa7 pa7))) (a pbA pbA))
abbrev pbC:=A 4 (B 1 (B 2 pa1 pa1) (b Hi (d (b pa2 (b pa4 pa4)) (c (e (c a1 a1) Hk) (a (r (c lU lU) (r qQ qQ)) (c Hl Hl)))))) (B 2 pbB pbB)
abbrev pbD:=X 12 0 0 (V dL) dL
abbrev xX:=mz 3 6 1
abbrev qR:=b xX Gx
abbrev pbE:=a pbD (e iO qR)
abbrev pbF:=c pbE pbE
abbrev pbG:=d pbF pbF
abbrev pbH:=g pbG pbG
abbrev Ho:=n cB lN
abbrev xY:=e fO bG
abbrev pbI:=b w1 xY
abbrev pbJ:=my 4 12 3
abbrev Hp:=my 3 4 1
abbrev b1:=b Hp Hp
abbrev bB:=c Hp b1
abbrev pbK:=r bB bB
abbrev pbL:=a pbK pbK
abbrev lV:=d a7 a7
abbrev Hq:=b h2 h2
abbrev dY:=b h2 Hq
abbrev qS:=a dY dY
abbrev pbM:=c qS qS
abbrev pbN:=r dY dY
abbrev pbO:=a pbN pbN
abbrev pbP:=F 1 (g pbH pbH) (d (a (e (mr 4 8) (e Ho (b w1 pbI))) (e pbJ (c pbL pbL))) (o (e lV pbM) (d pbO pbO)))
abbrev Hr:=my 6 20 19
abbrev lW:=c aQ aQ
abbrev c6:=my 3 6 3
abbrev e4:=c aA aA
abbrev c7:=e aA e4
abbrev pbQ:=my 10 20 18
abbrev gK:=e bZ e4
abbrev pbR:=a gK gK
abbrev xZ:=b bO bO
abbrev x0:=b xZ xZ
abbrev lX:=e wN dT
abbrev qT:=r h1 h1
abbrev x1:=b bO gJ
abbrev pbS:=b bO x1
abbrev qU:=c fS fS
abbrev qV:=my 5 10 3
abbrev pbT:=c qV fS
abbrev pbU:=F 1 (d (l Hr (l Hr (a (G 3 lW (O 3 c6 pU)) c7))) (b (b pbQ pbQ) (d pbR pbR))) (g (d (S 0 (n Hn (Y 5 0 0 (U (V bO)) (U x0))) (c lX (o bV w9))) (a qT (n h1 pbS))) (g qU (e fS pbT)))
abbrev gL:=b dL dL
abbrev qW:=Z 12 0 0 (U (V (U gL))) (V (U gH))
abbrev Hs:=a qW qW
abbrev pbV:=c Hs Hs
abbrev pbW:=g pbV pbV
abbrev x2:=v dS hU
abbrev qX:=r dP dP
abbrev pbX:=mz 5 10 1
abbrev x3:=b pbX pbX
abbrev qY:=mz 4 6 3
abbrev Ht:=b qY (d fK fK)
abbrev pbY:=c qY Ht
abbrev pbZ:=Z 12 0 0 (U (V (U gH))) (V (U gH))
abbrev pb0:=v pbY pbZ
abbrev pb1:=e (a (c x2 qX) (b x3 x3)) (b (my 6 16 13) (a pb0 pb0))
abbrev Hu:=b Fj Fj
abbrev pb2:=d Hu aA
abbrev qZ:=mz 10 10 10
abbrev pb3:=g pb2 (b qZ qZ)
abbrev pb4:=g pb3 pb3
abbrev Hv:=mz 6 9 5
abbrev pb5:=d o0 o0
abbrev x4:=o dM pb5
abbrev Hw:=X 15 0 0 (V fQ) xG
abbrev e5:=mz 5 5 5
abbrev Hx:=X 0 0 0 (V e5) e5
abbrev pb6:=b Hx Hx
abbrev c8:=b e5 pb6
abbrev Hy:=Z 15 0 0 (U (V (U Hw))) c8
abbrev pb7:=c V0 Zx
abbrev gM:=n aL c8
abbrev x5:=n aL gM
abbrev gN:=a fW fW
abbrev Hz:=a dP gN
abbrev HA:=p c6 X6
abbrev x6:=p c6 HA
abbrev lY:=mz 6 10 6
abbrev pb8:=d aA (b lY lY)
abbrev HB:=d e4 e4
abbrev pb9:=b e5 e5
abbrev pcA:=b e5 (b pb9 pb9)
abbrev pcB:=a pcA pcA
abbrev pcC:=b aN aN
abbrev q0:=b e5 Hx
abbrev HC:=b e5 q0
abbrev lZ:=b e5 HC
abbrev pcD:=v pcC lZ
abbrev pcE:=my 6 6 0
abbrev pcF:=o aQ (b pcE pcE)
abbrev pcG:=b (mz 6 9 1) (b pcF pcF)
abbrev pcH:=n pcD (g pcG pcG)
abbrev pcI:=g (v (b (k Hz (g x6 lU)) (b pb8 pb8)) (b (b qZ (e aA HB)) (d pcB pcB))) (c pcH pcH)
abbrev x7:=B 9 (B 8 (F 1 pbP pbP) (F 4 pbU pbU)) (C 6 (f (B 2 (g pbW pbW) (F 1 pb1 pb1)) (B 1 (b pb4 pb4) (F 1 (o (b Hv (b x4 x4)) (g Hy Hy)) (g (n (v vP GV) (r pb7 pb7)) (d x5 x5))))) (j pcI pcI))
abbrev pcJ:=F 19 x7 x7
abbrev x8:=g iK iK
abbrev x9:=g x8 x8
abbrev HD:=a x9 x9
abbrev yA:=b (mz 5 32 5) (my 5 32 32)
abbrev HF:=mr 2 32
abbrev HG:=my 2 32 16
abbrev pcK:=c HF HG
abbrev HH:=e HG eL
abbrev pcL:=q (b HD HD) (q (b yA yA) (c (t pcK pcK) (c HH HH)))
abbrev HI:=a dU aJ
abbrev q1:=a cH fJ
abbrev pcM:=f q1 q1
abbrev gO:=n bS a3
abbrev q2:=a gO b5
abbrev HJ:=a q2 aA
abbrev pcN:=a c8 c8
abbrev pcO:=a pcN pcN
abbrev yB:=a xS xS
abbrev pcP:=c p3 p3
abbrev HK:=r pcP pcP
abbrev HL:=mz 4 6 4
abbrev q3:=b (my 4 6 6) HL
abbrev q4:=e bK q3
abbrev HN:=mz 2 6 2
abbrev q5:=e HN aQ
abbrev l0:=e HN q5
abbrev iZ:=my 3 5 4
abbrev l1:=H 3 aU FE
abbrev yC:=H 3 aU l1
abbrev pcQ:=l iZ yC
abbrev pcR:=p dV pcQ
abbrev pcS:=j (r HK HK) (O 3 HK (w Gk (O 3 v1 (L 3 (b q4 q4) (w l0 (O 3 lR pcR))))))
abbrev pcT:=k pcS pcS
abbrev pcU:=a pH dX
abbrev pcV:=a pcU hK
abbrev pcW:=T 1 b6 k9
abbrev q6:=f aI pcW
abbrev pcX:=t q6 q6
abbrev pcY:=my 3 65 45
abbrev pcZ:=g p8 p8
abbrev yD:=a pcZ pcZ
abbrev pc0:=b kV kV
abbrev yE:=c kV pc0
abbrev i0:=mz 5 5 3
abbrev l2:=X 10 0 0 (V i0) aS
abbrev pc1:=X 5 0 0 (V bO) x1
abbrev HO:=g (r qE aL) pc1
abbrev pc2:=o (Z 10 0 0 (V (U aS)) (U (V (U l2)))) HO
abbrev pc3:=mz 5 15 4
abbrev HQ:=my 5 15 12
abbrev HR:=b (mz 5 8 5) (my 5 8 8)
abbrev pc4:=a cW HR
abbrev pc5:=a w6 w6
abbrev yF:=my 5 10 5
abbrev HS:=b yF f4
abbrev pc6:=a HS HS
abbrev pc7:=a (a pc2 (o pc1 HO)) (a (b pc3 (b HQ (b HQ pc4))) (c pc5 pc6))
abbrev pc8:=g iG iG
abbrev HT:=a (g dN dN) (o dN pc8)
abbrev pc9:=b HT HT
abbrev pdA:=B 1 pK pK
abbrev HU:=H 4 pK (L 2 pdA pdA)
abbrev pdB:=b Gj Gj
abbrev pdC:=b qB qB
abbrev HV:=c pdC pdC
abbrev yG:=my 9 10 5
abbrev pdD:=c dQ dQ
abbrev HW:=e dQ (d pdD pdD)
abbrev pdE:=b j9 (b E1 E1)
abbrev pdF:=a pdE pdE
abbrev pdG:=C 5 (b (d (c (m (a pcV j3) (m j3 pcX)) (c pcY (b pcY Fl))) (b (my 5 65 58) (a (a yD yD) (e aO yE)))) (d pc7 pc7)) (y (c HT (b pc9 pc9)) (a (c (g (c (x k8 (F 5 pC (E 5 aK HU))) (b k8 Y1)) (c pdB pdB)) (g HV HV)) (n dO (n yG (b HW (c pdF pdF))))))
abbrev HX:=my 6 10 10
abbrev HY:=b HX lY
abbrev pdH:=d aM HY
abbrev pdI:=g pdH pdH
abbrev HZ:=g pdI pdI
abbrev H0:=a lK b5
abbrev i1:=a H0 aA
abbrev dZ:=c hJ oN
abbrev l3:=a dZ dZ
abbrev pdJ:=e i1 (a (d l3 l3) (d Hz Hz))
abbrev l4:=g dG dG
abbrev pdK:=b l4 l4
abbrev pdL:=g pdK pdK
abbrev yH:=my 5 20 9
abbrev H1:=g pC pC
abbrev q7:=a aL aL
abbrev H2:=n aK q7
abbrev pdM:=b yH (a H1 H2)
abbrev H3:=mz 4 20 2
abbrev H4:=b (mz 5 20 5) (my 5 20 20)
abbrev pdN:=b H4 H4
abbrev pdO:=my 9 10 9
abbrev yI:=c aX aX
abbrev H5:=a lO yI
abbrev pdP:=e H5 pbM
abbrev yJ:=b i0 i0
abbrev d0:=b i0 yJ
abbrev yK:=n d0 FJ
abbrev pdQ:=u (B 2 (b HZ HZ) (B 2 HZ (s pdJ pdJ))) (p (c (a pdL pdL) (c pdM pdM)) (l (d (c (b H3 H3) GG) pdN) (a (l pdO pdP) (g yK yK))))
abbrev q8:=d j8 (e eO (e eO X1))
abbrev pdR:=b q8 q8
abbrev H6:=g dX dX
abbrev pdS:=a H6 H6
abbrev H7:=e hX aK
abbrev pdT:=f gL H7
abbrev yL:=f (b (my 4 8 4) EJ) pdT
abbrev cN:=b (mz 3 33 3) (my 3 33 33)
abbrev H8:=c cN cN
abbrev pdU:=q pdR (d (m (b pdS pdS) (t yL yL)) (c H8 H8))
abbrev pdV:=a iN iN
abbrev H9:=c EX EX
abbrev pdW:=mr 2 66
abbrev pdX:=my 6 66 66
abbrev pdY:=mz 6 66 6
abbrev b2:=a bH a6
abbrev gP:=b (mz 3 17 3) (my 3 17 17)
abbrev gQ:=a F5 gP
abbrev Ia:=b (my 3 33 28) gQ
abbrev pdZ:=my 3 66 33
abbrev pd0:=c b2 b2
abbrev Ib:=e pdZ pd0
abbrev pd1:=B 9 (y pdQ pdQ) (x (m pdU pdU) (l (q (d pdV pdV) (d (q H9 (t pdW pdW)) (b pdX pdY))) (d (d (p b2 (a (w (my 3 33 17) (a (a pI aA) aY)) Ia)) Ib) (d Ib Ib))))
abbrev pd2:=A 38 (B 16 (F 12 (x (F 2 pcL pcL) (d (d (e (x (mz 5 40 3) (p (f HI HI) (f pcM HJ))) (a pcO pcO)) yB) (d yB yB))) (F 6 pcT pcT)) (C 8 pdG pdG)) (C 19 pd1 pd1)
lemma qwB:M 1 4 5 0 5 0 1 1 0 0 262:=P rfl
lemma qwC:M 1 4 3 0 3 0 1 1 0 0 267:=P rfl
lemma qwD:M 4 4 1 0 1 0 10 1 0 0 270:=R rfl
lemma qwE:M 4 4 1 0 1 0 10 1 0 0 271:=R rfl
lemma qwF:M 4 4 1 0 1 0 10 1 0 0 272:=R rfl
lemma qwG:M 4 4 1 0 1 0 10 1 0 0 273:=R rfl
lemma qwH:M 4 4 1 0 1 0 10 1 0 0 274:=R rfl
lemma qwI:M 4 4 1 0 1 0 10 1 0 0 275:=R rfl
lemma qwJ:M 4 4 1 0 0 1 10 1 0 0 276:=R rfl
lemma qwK:M 4 4 1 0 1 0 10 1 0 0 277:=R rfl
lemma qwL:M 4 4 1 0 1 0 10 1 0 0 278:=R rfl
lemma qwM:M 4 4 1 0 1 0 10 1 0 0 279:=R rfl
lemma qwN:M 4 4 1 0 1 0 10 1 0 0 280:=R rfl
lemma qwO:M 4 4 1 0 1 0 10 1 0 0 281:=R rfl
lemma qwP:M 4 4 1 0 1 0 10 1 0 0 282:=R rfl
lemma qwQ:M 4 4 1 0 0 1 10 1 0 0 283:=R rfl
lemma qwR:M 1 4 3 0 3 0 1 1 0 0 284:=P rfl
lemma qwS:M 4 4 1 0 1 0 10 1 0 0 287:=R rfl
lemma qwT:M 4 4 1 0 1 0 10 1 0 0 288:=R rfl
lemma qwU:M 4 4 1 0 1 0 10 1 0 0 289:=R rfl
lemma qwV:M 4 4 1 0 1 0 10 1 0 0 290:=R rfl
lemma qwW:M 4 4 1 0 1 0 10 1 0 0 291:=R rfl
lemma qwX:M 4 4 1 0 1 0 10 1 0 0 292:=R rfl
lemma qwY:M 4 4 1 0 0 1 10 1 0 0 293:=R rfl
lemma qwZ:M 1 4 5 0 5 0 1 1 0 0 294:=P rfl
lemma qw0:M 1 4 3 0 3 0 1 1 0 0 299:=P rfl
lemma qw1:M 4 4 1 0 1 0 10 1 0 0 302:=R rfl
lemma qw2:M 4 4 1 0 1 0 10 1 0 0 303:=R rfl
lemma qw3:M 4 4 1 0 1 0 10 1 0 0 304:=R rfl
lemma qw4:M 4 4 1 0 1 0 10 1 0 0 305:=R rfl
lemma qw5:M 4 4 1 0 1 0 10 1 0 0 306:=R rfl
lemma qw6:M 4 4 1 0 1 0 10 1 0 0 307:=R rfl
lemma qw7:M 4 4 1 0 0 1 10 1 0 0 308:=R rfl
lemma qw8:M 1 4 2 0 2 0 1 1 0 0 309:=P rfl
lemma qw9:M 4 4 1 0 1 0 10 1 0 0 311:=R rfl
lemma qxA:M 4 4 1 0 1 0 10 1 0 0 312:=R rfl
lemma qxB:M 4 4 1 0 1 0 10 1 0 0 313:=R rfl
lemma qxC:M 4 4 1 0 1 0 10 1 0 0 314:=R rfl
lemma qxD:M 4 4 1 0 1 0 10 1 0 0 315:=R rfl
lemma qxE:M 4 4 1 0 0 1 10 1 0 0 316:=R rfl
lemma qxF:M 1 4 3 0 3 0 1 1 0 0 317:=P rfl
lemma qxG:M 4 4 1 0 1 0 10 1 0 0 320:=R rfl
lemma qxH:M 4 4 1 0 1 0 10 1 0 0 321:=R rfl
lemma qxI:M 4 4 1 0 1 0 10 1 0 0 322:=R rfl
lemma qxJ:M 4 4 1 0 1 0 10 1 0 0 323:=R rfl
lemma qxK:M 4 4 1 0 1 0 10 1 0 0 324:=R rfl
lemma qxL:M 4 4 1 0 1 0 10 1 0 0 325:=R rfl
lemma qxM:M 4 4 1 0 0 1 10 1 0 0 326:=R rfl
lemma qxN:M 4 4 1 0 1 0 10 1 0 0 327:=R rfl
lemma qxO:M 4 4 1 0 1 0 10 1 0 0 328:=R rfl
lemma qxP:M 4 4 1 0 1 0 10 1 0 0 329:=R rfl
lemma qxQ:M 4 4 1 0 1 0 10 1 0 0 330:=R rfl
lemma qxR:M 4 4 1 0 1 0 10 1 0 0 331:=R rfl
lemma qxS:M 4 4 1 0 0 1 10 1 0 0 332:=R rfl
lemma qxT:M 1 4 2 0 2 0 1 1 0 0 333:=P rfl
lemma qxU:M 4 4 1 0 1 0 10 1 0 0 335:=R rfl
lemma qxV:M 4 4 1 0 1 0 10 1 0 0 336:=R rfl
lemma qxW:M 4 4 1 0 1 0 10 1 0 0 337:=R rfl
lemma qxX:M 4 4 1 0 1 0 10 1 0 0 338:=R rfl
lemma qxY:M 4 4 1 0 1 0 10 1 0 0 339:=R rfl
lemma qxZ:M 4 4 1 0 1 0 10 1 0 0 340:=R rfl
lemma qx0:M 4 4 1 0 0 1 10 1 0 0 341:=R rfl
lemma qx1:M 1 4 2 0 2 0 1 1 0 0 342:=P rfl
lemma qx2:M 4 4 1 0 1 0 10 1 0 0 344:=R rfl
lemma qx3:M 4 4 1 0 1 0 10 1 0 0 345:=R rfl
lemma qx4:M 4 4 1 0 1 0 10 1 0 0 346:=R rfl
lemma qx5:M 4 4 1 0 1 0 10 1 0 0 347:=R rfl
lemma qx6:M 4 4 1 0 1 0 10 1 0 0 348:=R rfl
lemma qx7:M 4 4 1 0 0 1 10 1 0 0 349:=R rfl
lemma qx8:M 1 4 3 0 3 0 1 1 0 0 350:=P rfl
lemma qx9:M 4 4 1 0 1 0 10 1 0 0 353:=R rfl
lemma qyA:M 4 4 1 0 1 0 10 1 0 0 354:=R rfl
lemma qyB:M 4 4 1 0 1 0 10 1 0 0 355:=R rfl
lemma qyC:M 4 4 1 0 1 0 10 1 0 0 356:=R rfl
lemma qyD:M 4 4 1 0 1 0 10 1 0 0 357:=R rfl
lemma qyE:M 4 4 1 0 1 0 10 1 0 0 358:=R rfl
lemma qyF:M 4 4 1 0 0 1 10 1 0 0 359:=R rfl
lemma qyG:M 1 4 5 0 5 0 1 1 0 0 360:=P rfl
lemma qyH:M 1 4 3 0 3 0 1 1 0 0 365:=P rfl
lemma qyI:M 4 4 1 0 1 0 10 1 0 0 368:=R rfl
lemma qyJ:M 4 4 1 0 1 0 10 1 0 0 369:=R rfl
lemma qyK:M 4 4 1 0 1 0 10 1 0 0 370:=R rfl
lemma qyL:M 4 4 1 0 1 0 10 1 0 0 371:=R rfl
lemma qyM:M 4 4 1 0 1 0 10 1 0 0 372:=R rfl
lemma qyN:M 4 4 1 0 1 0 10 1 0 0 373:=R rfl
lemma qyO:M 4 4 1 0 0 1 10 1 0 0 374:=R rfl
lemma qyP:M 1 4 2 0 2 0 1 1 0 0 375:=P rfl
lemma qyQ:M 4 4 1 0 1 0 10 1 0 0 377:=R rfl
lemma qyR:M 4 4 1 0 1 0 10 1 0 0 378:=R rfl
lemma qyS:M 4 4 1 0 1 0 10 1 0 0 379:=R rfl
lemma qyT:M 4 4 1 0 1 0 10 1 0 0 380:=R rfl
lemma qyU:M 4 4 1 0 1 0 10 1 0 0 381:=R rfl
lemma qyV:M 4 4 1 0 0 1 10 1 0 0 382:=R rfl
lemma qyW:M 1 4 3 0 3 0 1 1 0 0 383:=P rfl
lemma qyX:M 4 4 1 0 1 0 10 1 0 0 386:=R rfl
lemma qyY:M 4 4 1 0 1 0 10 1 0 0 387:=R rfl
lemma qyZ:M 4 4 1 0 1 0 10 1 0 0 388:=R rfl
lemma qy0:M 4 4 1 0 1 0 10 1 0 0 389:=R rfl
lemma qy1:M 4 4 1 0 1 0 10 1 0 0 390:=R rfl
lemma qy2:M 4 4 1 0 1 0 10 1 0 0 391:=R rfl
lemma qy3:M 4 4 1 0 0 1 10 1 0 0 392:=R rfl
lemma qy4:M 1 4 5 0 5 0 1 1 0 0 393:=P rfl
lemma qy5:M 1 4 3 0 3 0 1 1 0 0 398:=P rfl
lemma qy6:M 4 4 1 0 1 0 10 1 0 0 401:=R rfl
lemma qy7:M 4 4 1 0 1 0 10 1 0 0 402:=R rfl
lemma qy8:M 4 4 1 0 1 0 10 1 0 0 403:=R rfl
lemma qy9:M 4 4 1 0 1 0 10 1 0 0 404:=R rfl
lemma qzA:M 4 4 1 0 1 0 10 1 0 0 405:=R rfl
lemma qzB:M 4 4 1 0 1 0 10 1 0 0 406:=R rfl
lemma qzC:M 4 4 1 0 0 1 10 1 0 0 407:=R rfl
lemma qzD:M 4 4 1 0 1 0 10 1 0 0 408:=R rfl
lemma qzE:M 4 4 1 0 1 0 10 1 0 0 409:=R rfl
lemma qzF:M 4 4 1 0 1 0 10 1 0 0 410:=R rfl
lemma qzG:M 4 4 1 0 1 0 10 1 0 0 411:=R rfl
lemma qzH:M 4 4 1 0 1 0 10 1 0 0 412:=R rfl
lemma qzI:M 4 4 1 0 1 0 10 1 0 0 413:=R rfl
lemma qzJ:M 4 4 1 0 0 1 10 1 0 0 414:=R rfl
lemma qzK:M 1 4 3 0 3 0 1 1 0 0 415:=P rfl
lemma qzL:M 4 4 1 0 1 0 10 1 0 0 418:=R rfl
lemma qzM:M 4 4 1 0 1 0 10 1 0 0 419:=R rfl
lemma qzN:M 4 4 1 0 1 0 10 1 0 0 420:=R rfl
lemma qzO:M 4 4 1 0 1 0 10 1 0 0 421:=R rfl
lemma qzP:M 4 4 1 0 1 0 10 1 0 0 422:=R rfl
lemma qzQ:M 4 4 1 0 1 0 10 1 0 0 423:=R rfl
lemma qzR:M 4 4 1 0 0 1 10 1 0 0 424:=R rfl
lemma qzS:M 1 4 5 0 5 0 1 1 0 0 425:=P rfl
lemma qzT:M 1 4 3 0 3 0 1 1 0 0 430:=P rfl
lemma qzU:M 4 4 1 0 1 0 10 1 0 0 433:=R rfl
lemma qzV:M 4 4 1 0 1 0 10 1 0 0 434:=R rfl
lemma qzW:M 4 4 1 0 1 0 10 1 0 0 435:=R rfl
lemma qzX:M 4 4 1 0 1 0 10 1 0 0 436:=R rfl
lemma qzY:M 4 4 1 0 1 0 10 1 0 0 437:=R rfl
lemma qzZ:M 4 4 1 0 1 0 10 1 0 0 438:=R rfl
lemma qz0:M 4 4 1 0 0 1 10 1 0 0 439:=R rfl
lemma qz1:M 1 4 2 0 2 0 1 1 0 0 440:=P rfl
lemma qz2:M 4 4 1 0 1 0 10 1 0 0 442:=R rfl
lemma qz3:M 4 4 1 0 1 0 10 1 0 0 443:=R rfl
lemma qz4:M 4 4 1 0 1 0 10 1 0 0 444:=R rfl
lemma qz5:M 4 4 1 0 1 0 10 1 0 0 445:=R rfl
lemma qz6:M 4 4 1 0 1 0 10 1 0 0 446:=R rfl
lemma qz7:M 4 4 1 0 0 1 10 1 0 0 447:=R rfl
lemma qz8:M 1 4 3 0 3 0 1 1 0 0 448:=P rfl
lemma qz9:M 4 4 1 0 1 0 10 1 0 0 451:=R rfl
lemma qAA:M 4 4 1 0 1 0 10 1 0 0 452:=R rfl
lemma qAB:M 4 4 1 0 1 0 10 1 0 0 453:=R rfl
lemma qAC:M 4 4 1 0 1 0 10 1 0 0 454:=R rfl
lemma qAD:M 4 4 1 0 1 0 10 1 0 0 455:=R rfl
lemma qAE:M 4 4 1 0 1 0 10 1 0 0 456:=R rfl
lemma qAF:M 4 4 1 0 0 1 10 1 0 0 457:=R rfl
lemma qAG:M 4 4 1 0 1 0 10 1 0 0 458:=R rfl
lemma qAH:M 4 4 1 0 1 0 10 1 0 0 459:=R rfl
lemma qAI:M 4 4 1 0 1 0 10 1 0 0 460:=R rfl
lemma qAJ:M 4 4 1 0 1 0 10 1 0 0 461:=R rfl
lemma qAK:M 4 4 1 0 1 0 10 1 0 0 462:=R rfl
lemma qAL:M 4 4 1 0 0 1 10 1 0 0 463:=R rfl
lemma qAM:M 1 4 2 0 2 0 1 1 0 0 464:=P rfl
lemma qAN:M 4 4 1 0 1 0 10 1 0 0 466:=R rfl
lemma qAO:M 4 4 1 0 1 0 10 1 0 0 467:=R rfl
lemma qAP:M 4 4 1 0 1 0 10 1 0 0 468:=R rfl
lemma qAQ:M 4 4 1 0 1 0 10 1 0 0 469:=R rfl
lemma qAR:M 4 4 1 0 1 0 10 1 0 0 470:=R rfl
lemma qAS:M 4 4 1 0 1 0 10 1 0 0 471:=R rfl
lemma qAT:M 4 4 1 0 0 1 10 1 0 0 472:=R rfl
lemma qAU:M 1 4 2 0 2 0 1 1 0 0 473:=P rfl
lemma qAV:M 4 4 1 0 1 0 10 1 0 0 475:=R rfl
lemma qAW:M 4 4 1 0 1 0 10 1 0 0 476:=R rfl
lemma qAX:M 4 4 1 0 1 0 10 1 0 0 477:=R rfl
lemma qAY:M 4 4 1 0 1 0 10 1 0 0 478:=R rfl
lemma qAZ:M 4 4 1 0 1 0 10 1 0 0 479:=R rfl
lemma qA0:M 4 4 1 0 0 1 10 1 0 0 480:=R rfl
lemma qA1:M 1 4 3 0 3 0 1 1 0 0 481:=P rfl
lemma qA2:M 4 4 1 0 1 0 10 1 0 0 484:=R rfl
lemma qA3:M 4 4 1 0 1 0 10 1 0 0 485:=R rfl
lemma qA4:M 4 4 1 0 1 0 10 1 0 0 486:=R rfl
lemma qA5:M 4 4 1 0 1 0 10 1 0 0 487:=R rfl
lemma qA6:M 4 4 1 0 1 0 10 1 0 0 488:=R rfl
lemma qA7:M 4 4 1 0 1 0 10 1 0 0 489:=R rfl
lemma qA8:M 4 4 1 0 0 1 10 1 0 0 490:=R rfl
lemma qA9:M 1 4 5 0 5 0 1 1 0 0 491:=P rfl
lemma qBA:M 1 4 3 0 3 0 1 1 0 0 496:=P rfl
lemma qBB:M 4 4 1 0 1 0 10 1 0 0 499:=R rfl
lemma qBC:M 4 4 1 0 1 0 10 1 0 0 500:=R rfl
lemma qBD:M 4 4 1 0 1 0 10 1 0 0 501:=R rfl
lemma qBE:M 4 4 1 0 1 0 10 1 0 0 502:=R rfl
lemma qBF:M 4 4 1 0 1 0 10 1 0 0 503:=R rfl
lemma qBG:M 4 4 1 0 1 0 10 1 0 0 504:=R rfl
lemma qBH:M 4 4 1 0 0 1 10 1 0 0 505:=R rfl
lemma qBI:M 1 4 2 0 2 0 1 1 0 0 506:=P rfl
lemma qBJ:M 4 4 1 0 1 0 10 1 0 0 508:=R rfl
lemma qBK:M 4 4 1 0 1 0 10 1 0 0 509:=R rfl
lemma qBL:M 4 4 1 0 1 0 10 1 0 0 510:=R rfl
lemma qBM:M 4 4 1 0 1 0 10 1 0 0 511:=R rfl
lemma qBN:M 4 4 1 0 1 0 10 1 0 0 512:=R rfl
lemma qBO:M 4 4 1 0 0 1 10 1 0 0 513:=R rfl
lemma qBP:M 1 4 3 0 3 0 1 1 0 0 514:=P rfl
lemma qBQ:M 4 4 1 0 1 0 10 1 0 0 517:=R rfl
lemma qBR:M 4 4 1 0 1 0 10 1 0 0 518:=R rfl
lemma qBS:M 4 4 1 0 1 0 10 1 0 0 519:=R rfl
lemma qBT:M 4 4 1 0 1 0 10 1 0 0 520:=R rfl
lemma qBU:M 4 4 1 0 1 0 10 1 0 0 521:=R rfl
lemma qBV:M 4 4 1 0 1 0 10 1 0 0 522:=R rfl
lemma qBW:M 4 4 1 0 0 1 10 1 0 0 523:=R rfl
abbrev pd3:=mz 4 32 3
abbrev pd4:=b pd3 pd3
abbrev Ic:=c pd4 pd4
abbrev pd5:=Z 12 0 0 (U (V (U dL))) (V (U gH))
abbrev pd6:=a pd5 pd5
abbrev yM:=a pd6 pd6
abbrev Ie:=f iK (d iQ Fx)
abbrev pd7:=B 1 GK (v cA b1)
abbrev yN:=b bO xZ
abbrev pd8:=X 5 0 0 (V bO) yN
abbrev l5:=Z 4 0 0 (U (V (U kQ))) (V h9)
abbrev yO:=g l5 l5
abbrev If:=mz 4 8 3
abbrev pd9:=b If If
abbrev yP:=c pd9 pd9
abbrev peA:=a (a (n pd7 pd8) yO) (e (my 4 17 13) (a yP (a h9 pE)))
abbrev peB:=m (f (e (my 4 32 24) Ic) (f (e (my 4 16 13) yM) (b Ie (b vO vO)))) (f peA peA)
abbrev peC:=mz 4 16 3
abbrev peD:=b peC peC
abbrev i2:=c Hq Hq
abbrev Ig:=a (c peD peD) (T 0 yP (S 0 h9 i2))
abbrev peE:=a Ic Ig
abbrev Ih:=mz 4 17 3
abbrev Ii:=b Ih Ih
abbrev Ij:=a yM (c Ii Ii)
abbrev peF:=a peE (a Ij Ij)
abbrev l6:=T 1 aI iQ
abbrev i3:=f bD l6
abbrev yQ:=f fM i3
abbrev yR:=d bD bD
abbrev q9:=v c2 wJ
abbrev peG:=f f3 (a q9 e2)
abbrev peH:=e (f (s i3 i3) (f yR peG)) (a Ig Ij)
abbrev peI:=f fM Ff
abbrev peJ:=mz 4 15 3
abbrev peK:=b peJ peJ
abbrev Ik:=n gH pbZ
abbrev Il:=b p5 p5
abbrev Im:=c Il Il
abbrev qB0:=I 10 (I 6 (i (i (i (i (i (h qwB (N dY)) (i (h qwC (N (V bB))) (i qwD (i qwE (i qwF (i qwG (i qwH (i qwI qwJ)))))))) (i (i qwK (i qwL (i qwM (i qwN (i qwO (i qwP qwQ)))))) (i (h qwR (N (V bB))) (i qwS (i qwT (i qwU (i qwV (i qwW (i qwX qwY))))))))) (i (i (h qwZ (N dY)) (i (h qw0 (N (V bB))) (i qw1 (i qw2 (i qw3 (i qw4 (i qw5 (i qw6 qw7)))))))) (i (i (h qw8 (N (V (U b1)))) (i qw9 (i qxA (i qxB (i qxC (i qxD qxE)))))) (i (h qxF (N (V bB))) (i qxG (i qxH (i qxI (i qxJ (i qxK (i qxL qxM)))))))))) (i (i (i (i qxN (i qxO (i qxP (i qxQ (i qxR qxS))))) (i (h qxT (N (V (U b1)))) (i qxU (i qxV (i qxW (i qxX (i qxY (i qxZ qx0)))))))) (i (i (h qx1 (N (V (U b1)))) (i qx2 (i qx3 (i qx4 (i qx5 (i qx6 qx7)))))) (i (h qx8 (N (V bB))) (i qx9 (i qyA (i qyB (i qyC (i qyD (i qyE qyF))))))))) (i (i (h qyG (N dY)) (i (h qyH (N (V bB))) (i qyI (i qyJ (i qyK (i qyL (i qyM (i qyN qyO)))))))) (i (i (h qyP (N (V (U b1)))) (i qyQ (i qyR (i qyS (i qyT (i qyU qyV)))))) (i (h qyW (N (V bB))) (i qyX (i qyY (i qyZ (i qy0 (i qy1 (i qy2 qy3))))))))))) (i (i (i (i (h qy4 (N dY)) (i (h qy5 (N (V bB))) (i qy6 (i qy7 (i qy8 (i qy9 (i qzA (i qzB qzC)))))))) (i (i qzD (i qzE (i qzF (i qzG (i qzH (i qzI qzJ)))))) (i (h qzK (N (V bB))) (i qzL (i qzM (i qzN (i qzO (i qzP (i qzQ qzR))))))))) (i (i (h qzS (N dY)) (i (h qzT (N (V bB))) (i qzU (i qzV (i qzW (i qzX (i qzY (i qzZ qz0)))))))) (i (i (h qz1 (N (V (U b1)))) (i qz2 (i qz3 (i qz4 (i qz5 (i qz6 qz7)))))) (i (h qz8 (N (V bB))) (i qz9 (i qAA (i qAB (i qAC (i qAD (i qAE qAF)))))))))) (i (i (i (i qAG (i qAH (i qAI (i qAJ (i qAK qAL))))) (i (h qAM (N (V (U b1)))) (i qAN (i qAO (i qAP (i qAQ (i qAR (i qAS qAT)))))))) (i (i (h qAU (N (V (U b1)))) (i qAV (i qAW (i qAX (i qAY (i qAZ qA0)))))) (i (h qA1 (N (V bB))) (i qA2 (i qA3 (i qA4 (i qA5 (i qA6 (i qA7 qA8))))))))) (i (i (h qA9 (N dY)) (i (h qBA (N (V bB))) (i qBB (i qBC (i qBD (i qBE (i qBF (i qBG qBH)))))))) (i (i (h qBI (N (V (U b1)))) (i qBJ (i qBK (i qBL (i qBM (i qBN qBO)))))) (i (h qBP (N (V bB))) (i qBQ (i qBR (i qBS (i qBT (i qBU (i qBV qBW)))))))))))) (N (U (j peB peB)))) (N (U (C 10 (a peF peF) (y (j (e (s yQ yQ) peE) peH) (j (e (s peI peI) (a Ic (a (c peK peK) (a Ik Im)))) peH)))))
abbrev peL:=a vE fN
abbrev rA:=a peL peL
abbrev i4:=a eU VT
abbrev aG:=a rA i4
abbrev l7:=d aG aG
abbrev Io:=d aB aB
abbrev peM:=f l7 (a (f iR (f f3 v6)) Io)
abbrev rB:=f eU l6
abbrev yS:=T 0 cU b8
abbrev bP:=a (a yS yS) xN
abbrev yT:=a rB bP
abbrev Ip:=f aG yT
abbrev l8:=b (mz 3 32 3) (my 3 32 32)
abbrev gR:=f vZ wT
abbrev yU:=f l8 gR
abbrev Iq:=a gR cN
abbrev Ir:=a F5 a9
abbrev cO:=a Ir cN
abbrev l9:=f a9 Fg
abbrev i5:=a vZ gP
abbrev Is:=a l9 i5
abbrev peN:=f cO Is
abbrev peO:=f (f yU Iq) peN
abbrev peP:=k (f Ip Ip) peO
abbrev It:=n aU aA
abbrev mA:=a It cK
abbrev peQ:=a bI (a mA mA)
abbrev Iu:=a (a bI b2) peQ
abbrev Iv:=f bH pA
abbrev peR:=a fL eP
abbrev peS:=n bS bJ
abbrev peT:=f (f Iv peR) (f bI (a (a (a peS aH) aY) a6))
abbrev Iw:=a cA a4
abbrev e6:=T 1 aI Iw
abbrev gS:=f b9 e6
abbrev mB:=a gS j8
abbrev Ix:=f aG mB
abbrev mC:=a rA bP
abbrev Iy:=a Ix (a mC (a bP f2))
abbrev peU:=s Iy Iy
abbrev peV:=c bI bI
abbrev Iz:=c aC aC
abbrev gT:=c bJ bJ
abbrev peW:=n k3 gT
abbrev peX:=f peV (a (f Iz (a peW (a gT gT))) (c eP eP))
abbrev peY:=f peX peX
abbrev yV:=f bI peR
abbrev e7:=a eP eP
abbrev rC:=a bI e7
abbrev peZ:=b (my 10 32 32) (mz 10 32 10)
abbrev IA:=my 10 16 16
abbrev pe0:=b IA (mz 10 16 10)
abbrev gU:=e bW aJ
abbrev d1:=g aN aN
abbrev pe1:=d gU d1
abbrev pe2:=a peZ (a pe0 (g pe1 pa6))
abbrev pe3:=g qU qU
abbrev pe4:=b kK kK
abbrev pe5:=mz 5 8 4
abbrev mD:=c bS aU
abbrev yW:=o mD aQ
abbrev pe6:=L 1 Fs cH
abbrev IB:=b iA iA
abbrev pe7:=r IB IB
abbrev IC:=Z 2 0 0 (U (V (U eD))) c1
abbrev yX:=S 0 IC aI
abbrev pe8:=my 2 8 1
abbrev pe9:=a l1 bC
abbrev yY:=mz 9 15 6
abbrev ID:=b yY yY
abbrev mE:=c aY aY
abbrev pfA:=e aY (d mE mE)
abbrev yZ:=b Wg cY
abbrev pfB:=a yZ yZ
abbrev pfC:=c pfB pfB
abbrev IE:=a (c (b (k (d yX yX) (p (a eS (c pe8 pe8)) (j pV pe9))) (b yY ID)) (b yY (b ID ID))) (b pfA (c pfC pfC))
abbrev pfD:=r dX (r b1 b1)
abbrev pfE:=g pfD pfD
abbrev IF:=g pfE pfE
abbrev pfF:=g IF IF
abbrev y0:=mz 4 10 2
abbrev pfG:=B 1 y0 paR
abbrev y1:=e bW gE
abbrev pfH:=b y1 y1
abbrev pfI:=B 1 (my 8 10 9) (e pfG pfH)
abbrev pfJ:=B 2 pfF (F 1 pfI pfI)
abbrev pfK:=mz 6 10 2
abbrev IG:=d aA (b pfK pfK)
abbrev c9:=c bZ aA
abbrev pfL:=b lA lH
abbrev pfM:=e gU (e c9 pfL)
abbrev pfN:=g gK gK
abbrev pfO:=n aA pfN
abbrev pfP:=mz 3 10 1
abbrev IH:=b pfP pfP
abbrev pfQ:=c IH IH
abbrev pfR:=c (e dW lI) (c pfQ pfQ)
abbrev mF:=a cD cD
abbrev y2:=e bW mF
abbrev II:=b qV qV
abbrev mG:=c qV (b II II)
abbrev IJ:=e bZ c7
abbrev rD:=e bZ IJ
abbrev pfS:=Z 20 0 0 (U (V (U WN))) (V (U IB))
abbrev pfT:=e lQ pfS
abbrev IK:=r pfT pfT
abbrev pfU:=b IG IG
abbrev pfV:=b pfU pfU
abbrev pfW:=mz 5 7 5
abbrev y3:=b pfW (my 5 7 7)
abbrev pfX:=b pfW y3
abbrev pfY:=a pfX pfX
abbrev pfZ:=c pfY pfY
abbrev pf0:=A 9 (y (x (b pe2 pe2) (y (a pe3 pe3) (y (g (c pe4 pe4) qU) (g (v (x (b pe5 pe5) (E 4 yW (m pe6 pe6))) pe7) (e kK (e kK pbT)))))) (m IE (a pfJ (n (b IG pfM) (b pfO (g pfR pfR)))))) (y (j (a (r (b (d pfG (b qV kK)) (c (b y2 y2) mG)) (c rD IK)) (r pfV pfV)) IE) (m IE (a pfJ (n pfM (b HW (c pfZ pfZ))))))
abbrev pf1:=my 2 262 252
abbrev gV:=f b9 l6
abbrev pf2:=mz 5 16 2
abbrev rE:=b pf2 pf2
abbrev pf3:=f iK (o cL ZR)
abbrev d2:=mz 5 33 2
abbrev e8:=b d2 d2
abbrev pf4:=f kJ (a (f rE pf3) e8)
abbrev pf5:=q (E 1 pf1 (t pf1 (a (f eM (a gV j8)) (a (a eL f2) kU)))) (f pf4 pf4)
abbrev pf6:=my 9 262 97
abbrev pf7:=b (mz 3 34 3) (my 3 34 34)
abbrev IL:=a (a (a eG eG) gP) pf7
abbrev pf8:=m bG (a (F 1 mD mD) bJ)
abbrev IM:=e bS cU
abbrev rF:=a IM aX
abbrev IN:=a (a rF bG) gP
abbrev pf9:=l (my 3 131 125) (j IL (f (m a9 pf8) IN))
abbrev i6:=g fW fW
abbrev gW:=n aF i6
abbrev y4:=a gW gW
abbrev pgA:=a y4 y4
abbrev y5:=b (my 3 16 15) WD
abbrev IP:=mz 3 17 1
abbrev IQ:=b IP IP
abbrev y6:=c IP IQ
abbrev IR:=a y5 y6
abbrev IT:=a pgA IR
abbrev IU:=a pf9 (a IT (a IR IR))
abbrev pgB:=d aZ lP
abbrev pgC:=mz 9 17 3
abbrev IV:=b pgC pgC
abbrev pgD:=mz 9 34 3
abbrev pgE:=a (a (g pgB pgB) IV) (b pgD pgD)
abbrev pgF:=b pgE pgE
abbrev pgG:=mz 9 16 3
abbrev IW:=b pgG pgG
abbrev pgH:=my 8 9 3
abbrev pgI:=b pgH pgH
abbrev pgJ:=b iS iS
abbrev pgK:=j (b IW IW) (G 3 (b pgI pgI) (g (w (my 4 9 6) (j wK lO)) pgJ))
abbrev y7:=mz 9 33 3
abbrev IX:=b y7 y7
abbrev pgL:=my 3 131 5
abbrev pgM:=d fJ fJ
abbrev dA:=mz 6 9 3
abbrev rG:=b dA dA
abbrev y8:=a pgM rG
abbrev pgN:=a y8 y8
abbrev IY:=mz 6 16 3
abbrev rH:=b IY IY
abbrev y9:=mz 6 8 3
abbrev rI:=b y9 y9
abbrev rJ:=p bK qG
abbrev pgO:=j rH (j rI (g rJ c4))
abbrev mH:=a cT bG
abbrev IZ:=a mH gP
abbrev zA:=b (my 3 33 30) IZ
abbrev rK:=a pgA zA
abbrev pgP:=b y7 IX
abbrev pgQ:=mz 9 9 3
abbrev pgR:=mz 9 19 3
abbrev pgS:=a (o iS (b pgQ pgQ)) (b pgR pgR)
abbrev pgT:=my 3 131 6
abbrev pgU:=mz 6 32 3
abbrev pgV:=b pgU pgU
abbrev pgW:=j rH (j rI qH)
abbrev zB:=G 3 aD l1
abbrev zC:=j aF zB
abbrev pgX:=j aC (j aH zC)
abbrev pgY:=a pgX mA
abbrev zD:=mz 9 15 3
abbrev pgZ:=a (b zD (b zD zD)) (o iW G6)
abbrev pg0:=a u9 u9
abbrev I0:=a eF eF
abbrev zE:=my 2 18 15
abbrev pg1:=c dU aM
abbrev pg2:=f eF (f hM pg1)
abbrev I1:=f (f pg0 (f I0 (f eF (E 1 zE (a Gb dH))))) (a (f u9 pg2) (e (my 2 66 63) e7))
abbrev pg3:=D 2 I1 I1
abbrev pg4:=C 6 pg3 (E 4 I1 pg3)
abbrev pg5:=n fI pbY
abbrev pg6:=d pg5 pg5
abbrev pg7:=g pg6 pg6
abbrev pg8:=o mD bC
abbrev mI:=Z 6 0 0 (U (V (U cX))) dP
abbrev pg9:=n cX mI
abbrev phA:=a l0 l0
abbrev phB:=c (c (a pg8 f6) (a pg9 pg9)) (b phA phA)
abbrev phC:=my 6 18 18
abbrev I2:=e aY mE
abbrev phD:=b phC (b phC I2)
abbrev phE:=e FV (e FV aY)
abbrev phF:=a Fa phE
abbrev I3:=my 6 33 28
abbrev I4:=b lX lX
abbrev phG:=c I4 I4
abbrev I5:=my 10 11 11
abbrev I6:=c vS vS
abbrev rL:=g I6 I6
abbrev phH:=o fR rL
abbrev phI:=e FY (e FY cK)
abbrev phJ:=b iZ iZ
abbrev phK:=c phJ phJ
abbrev phL:=g phK phK
abbrev rM:=a phL phL
abbrev I7:=my 6 17 13
abbrev phM:=s e6 e6
abbrev phN:=b lY c7
abbrev phO:=b lY phN
abbrev phP:=S 0 dZ dZ
abbrev zF:=e gU phP
abbrev phQ:=my 10 18 18
abbrev phR:=d (p (a (b phH phH) (b phI phI)) (j (c rM rM) (l I7 (l I7 (l I7 (q e6 phM)))))) (a (g phO (e zF phO)) (b phQ (b phQ pfA)))
abbrev phS:=A 6 (j (q (b (my 8 32 29) (a pg7 pg7)) (a (F 1 phB phB) (d phD phD))) (d (p (b phF phF) (l I3 (l I3 (l I3 (k i4 (m (a pcU f3) (s l6 l6))))))) (a (g phG phG) (b (o pb2 (b I5 I5)) (o gK pfO))))) (j phR phR)
abbrev phT:=my 2 131 121
abbrev rN:=f rA gV
abbrev phU:=a eN f2
abbrev phV:=W phT (D 2 phT (f rN phU))
abbrev I8:=mz 4 33 1
abbrev phW:=a (b (my 4 32 12) I0) (b I8 (b I8 I8))
abbrev phX:=my 2 33 4
abbrev phY:=my 2 9 0
abbrev I9:=c phY phY
abbrev phZ:=my 2 18 0
abbrev ph0:=a (a b7 I9) (c phZ phZ)
abbrev Ja:=a (c phX phX) ph0
abbrev d3:=a bP j7
abbrev Jb:=c Ja d3
abbrev ph1:=g w0 w0
abbrev ph2:=mz 4 8 1
abbrev rO:=b ph2 ph2
abbrev ph3:=o h9 l5
abbrev Jc:=a (a ph1 ph1) (a (c rO rO) ph3)
abbrev ph4:=a Jc Jc
abbrev ph5:=e aG bI
abbrev i7:=o a0 p2
abbrev rP:=a i7 cJ
abbrev zG:=a ph5 (a rP rP)
abbrev ph6:=b zG zG
abbrev zH:=f b9 q6
abbrev Jd:=a zH bP
abbrev ph7:=f rN Jd
abbrev ph8:=f bH Gc
abbrev ph9:=f fL fL
abbrev piA:=m ph8 ph9
abbrev piB:=b (p ph7 piA) zG
abbrev piC:=E 5 ph6 (D 5 zG piB)
abbrev piD:=a eU xN
abbrev piE:=a rA piD
abbrev piF:=d piE piE
abbrev Je:=d d3 d3
abbrev piG:=d ph7 (a (d piF piF) (d Je Je))
abbrev piH:=my 6 9 3
abbrev Jf:=d aZ (b piH piH)
abbrev piI:=g Jf Jf
abbrev piJ:=d iF iF
abbrev piK:=my 2 65 57
abbrev zI:=mr 2 8
abbrev piL:=S 0 (c zI vC) aI
abbrev i8:=g aX aX
abbrev zJ:=g dM i8
abbrev Jg:=a zJ rI
abbrev piM:=a Jg rH
abbrev zK:=d aO aO
abbrev rQ:=my 3 18 11
abbrev piN:=e rQ (c rQ (a vY aA))
abbrev piO:=b rQ rQ
abbrev piP:=d piN (c piO piO)
abbrev piQ:=d piP piP
abbrev piR:=d v9 Y8
abbrev piS:=g piR piR
abbrev bQ:=mz 2 7 1
abbrev rR:=d eS eS
abbrev piT:=d eS rR
abbrev piU:=v bQ piT
abbrev Jh:=n bQ piU
abbrev piV:=n bQ Jh
abbrev piW:=e bT piV
abbrev piX:=b xH piW
abbrev zL:=b dA dN
abbrev piY:=v dJ zL
abbrev piZ:=l (q (a (a piI piI) (a (g piJ piJ) IV)) (d (D 2 piK (f (a piL b9) gS)) (a piM zK))) (j (g piQ piQ) (d (j piS (o (k fX (l lD (p kT G3))) piX)) (a (o Z5 piY) (o (d GI GI) piY))))
abbrev pi0:=g yO yO
abbrev pi1:=f (g pi0 pi0) (g (d (c (n dS hM) (b GJ GJ)) (a l5 l5)) Zv)
abbrev pi2:=c eF eF
abbrev Ji:=mz 4 9 2
abbrev Jj:=b Ji Ji
abbrev pi3:=f pi2 (f qD (c pdT Jj))
abbrev Jk:=a Ho Ho
abbrev pi4:=a (b (my 4 16 5) Jk) (c kH kH)
abbrev pi5:=l (f pi1 pi1) (l (my 10 66 57) (s (W (my 4 66 27) (f pi3 pi3)) (c (f I0 pg2) (a pi4 pi4))))
abbrev pi6:=D 20 (D 9 (x (d (D 2 phV phV) (a (c phW phW) (e Jb ph4))) piC) (x (B 2 piG piG) piC)) (A 10 (x piZ piZ) (D 5 pi5 pi5))
abbrev zM:=C 38 pi6 pi6
abbrev pi7:=A 76 zM zM
abbrev pi8:=C 76 zM zM
lemma qCO:M 2 2 1 0 0 0 2 1 159 0 0:=R rfl
lemma qCP:M 2 2 1 0 0 0 2 1 159 0 1:=R rfl
lemma qCQ:M 2 2 1 0 0 0 2 1 161 0 0:=R rfl
lemma qCR:M 2 2 1 0 0 0 2 1 161 0 1:=R rfl
lemma qCS:M 3 1 2 0 0 3 0 1 163 0 0:=Q rfl
lemma qCT:M 3 1 2 0 0 3 0 1 163 1 0:=Q rfl
lemma qCU:M 3 2 1 0 0 0 3 1 166 0 0:=R rfl
lemma qCV:M 3 2 1 0 0 0 3 1 166 0 1:=R rfl
lemma qCW:M 2 2 1 0 0 0 2 1 169 0 0:=R rfl
lemma qCX:M 2 2 1 0 0 0 2 1 169 0 1:=R rfl
lemma qCY:M 2 2 1 0 0 0 2 1 171 0 0:=R rfl
lemma qCZ:M 2 2 1 0 0 0 2 1 171 0 1:=R rfl
lemma qC0:M 3 1 2 0 0 3 0 1 173 0 0:=Q rfl
lemma qC1:M 3 1 2 0 0 3 0 1 173 1 0:=Q rfl
lemma qC2:M 3 2 1 0 0 0 3 1 176 0 0:=R rfl
lemma qC3:M 3 2 1 0 0 0 3 1 176 0 1:=R rfl
lemma qC4:M 3 2 1 0 0 0 3 1 179 0 0:=R rfl
lemma qC5:M 3 2 1 0 0 0 3 1 179 0 1:=R rfl
lemma qC6:M 2 2 1 0 0 0 2 1 182 0 0:=R rfl
lemma qC7:M 2 2 1 0 0 0 2 1 182 0 1:=R rfl
lemma qC8:M 2 2 1 0 0 0 2 1 184 0 0:=R rfl
lemma qC9:M 2 2 1 0 0 0 2 1 184 0 1:=R rfl
lemma qDA:M 2 1 2 0 0 2 0 1 186 0 0:=Q rfl
lemma qDB:M 2 1 2 0 0 2 0 1 186 1 0:=Q rfl
lemma qDC:M 2 2 1 0 0 0 2 1 188 0 0:=R rfl
lemma qDD:M 2 2 1 0 0 0 2 1 188 0 1:=R rfl
lemma qDE:M 2 2 1 0 0 0 2 1 190 0 0:=R rfl
lemma qDF:M 2 2 1 0 0 0 2 1 190 0 1:=R rfl
lemma qDG:M 2 2 1 0 0 0 2 1 192 0 0:=R rfl
lemma qDH:M 2 2 1 0 0 0 2 1 192 0 1:=R rfl
lemma qDI:M 2 2 1 0 0 0 2 1 194 0 0:=R rfl
lemma qDJ:M 2 2 1 0 0 0 2 1 194 0 1:=R rfl
lemma qDK:M 3 1 2 0 0 3 0 1 196 0 0:=Q rfl
lemma qDL:M 3 1 2 0 0 3 0 1 196 1 0:=Q rfl
lemma qDM:M 3 2 1 0 0 0 3 1 199 0 0:=R rfl
lemma qDN:M 3 2 1 0 0 0 3 1 199 0 1:=R rfl
lemma qDO:M 2 2 1 0 0 0 2 1 202 0 0:=R rfl
lemma qDP:M 2 2 1 0 0 0 2 1 202 0 1:=R rfl
lemma qDQ:M 2 2 1 0 0 0 2 1 204 0 0:=R rfl
lemma qDR:M 2 2 1 0 0 0 2 1 204 0 1:=R rfl
lemma qDS:M 2 1 2 0 0 2 0 1 206 0 0:=Q rfl
lemma qDT:M 2 1 2 0 0 2 0 1 206 1 0:=Q rfl
lemma qDU:M 2 2 1 0 0 0 2 1 208 0 0:=R rfl
lemma qDV:M 2 2 1 0 0 0 2 1 208 0 1:=R rfl
lemma qDW:M 2 2 1 0 0 0 2 1 210 0 0:=R rfl
lemma qDX:M 2 2 1 0 0 0 2 1 210 0 1:=R rfl
lemma qDY:M 2 2 1 0 0 0 2 1 212 0 0:=R rfl
lemma qDZ:M 2 2 1 0 0 0 2 1 212 0 1:=R rfl
lemma qD0:M 2 1 2 0 0 2 0 1 214 0 0:=Q rfl
lemma qD1:M 2 1 2 0 0 2 0 1 214 1 0:=Q rfl
lemma qD2:M 3 2 1 0 0 0 3 1 216 0 0:=R rfl
lemma qD3:M 3 2 1 0 0 0 3 1 216 0 1:=R rfl
lemma qD4:M 2 2 1 0 0 0 2 1 219 0 0:=R rfl
lemma qD5:M 2 2 1 0 0 0 2 1 219 0 1:=R rfl
lemma qD6:M 2 2 1 0 0 0 2 1 221 0 0:=R rfl
lemma qD7:M 2 2 1 0 0 0 2 1 221 0 1:=R rfl
lemma qD8:M 2 2 1 0 0 0 2 1 223 0 0:=R rfl
lemma qD9:M 2 2 1 0 0 0 2 1 223 0 1:=R rfl
lemma qEA:M 2 2 1 0 0 0 2 1 225 0 0:=R rfl
lemma qEB:M 2 2 1 0 0 0 2 1 225 0 1:=R rfl
lemma qEC:M 2 1 2 0 0 2 0 1 227 0 0:=Q rfl
lemma qED:M 2 1 2 0 0 2 0 1 227 1 0:=Q rfl
lemma qEE:M 2 2 1 0 0 0 2 1 229 0 0:=R rfl
lemma qEF:M 2 2 1 0 0 0 2 1 229 0 1:=R rfl
lemma qEG:M 2 1 2 0 0 2 0 1 231 0 0:=Q rfl
lemma qEH:M 2 1 2 0 0 2 0 1 231 1 0:=Q rfl
lemma qEI:M 2 2 1 0 0 0 2 1 233 0 0:=R rfl
lemma qEJ:M 2 2 1 0 0 0 2 1 233 0 1:=R rfl
lemma qEK:M 2 2 1 0 0 0 2 1 235 0 0:=R rfl
lemma qEL:M 2 2 1 0 0 0 2 1 235 0 1:=R rfl
lemma qEM:M 3 1 2 0 0 3 0 1 237 0 0:=Q rfl
lemma qEN:M 3 1 2 0 0 3 0 1 237 1 0:=Q rfl
lemma qEP:M 2 2 1 0 0 0 2 1 240 0 0:=R rfl
lemma qEQ:M 2 2 1 0 0 0 2 1 240 0 1:=R rfl
lemma qER:M 2 2 1 0 0 0 2 1 242 0 0:=R rfl
lemma qES:M 2 2 1 0 0 0 2 1 242 0 1:=R rfl
lemma qET:M 3 1 2 0 0 3 0 1 244 0 0:=Q rfl
lemma qEU:M 3 1 2 0 0 3 0 1 244 1 0:=Q rfl
lemma qEV:M 3 2 1 0 0 0 3 1 247 0 0:=R rfl
lemma qEW:M 3 2 1 0 0 0 3 1 247 0 1:=R rfl
lemma qEX:M 2 2 1 0 0 0 2 1 250 0 0:=R rfl
lemma qEY:M 2 2 1 0 0 0 2 1 250 0 1:=R rfl
lemma qEZ:M 2 2 1 0 0 0 2 1 252 0 0:=R rfl
lemma qE0:M 2 2 1 0 0 0 2 1 252 0 1:=R rfl
lemma qE1:M 3 1 2 0 0 3 0 1 254 0 0:=Q rfl
lemma qE2:M 3 1 2 0 0 3 0 1 254 1 0:=Q rfl
lemma qE3:M 3 2 1 0 0 0 3 1 257 0 0:=R rfl
lemma qE4:M 3 2 1 0 0 0 3 1 257 0 1:=R rfl
lemma qE6:M 3 2 1 0 0 0 3 1 260 0 0:=R rfl
lemma qE7:M 3 2 1 0 0 0 3 1 260 0 1:=R rfl
lemma qE8:M 2 2 1 0 0 0 2 1 263 0 0:=R rfl
lemma qE9:M 2 2 1 0 0 0 2 1 263 0 1:=R rfl
lemma qFA:M 2 2 1 0 0 0 2 1 265 0 0:=R rfl
lemma qFB:M 2 2 1 0 0 0 2 1 265 0 1:=R rfl
lemma qFC:M 2 1 2 0 0 2 0 1 267 0 0:=Q rfl
lemma qFD:M 2 1 2 0 0 2 0 1 267 1 0:=Q rfl
lemma qFF:M 2 2 1 0 0 0 2 1 269 0 0:=R rfl
lemma qFG:M 2 2 1 0 0 0 2 1 269 0 1:=R rfl
lemma qFH:M 2 2 1 0 0 0 2 1 271 0 0:=R rfl
lemma qFI:M 2 2 1 0 0 0 2 1 271 0 1:=R rfl
lemma qFJ:M 2 1 2 0 0 2 0 1 273 0 0:=Q rfl
lemma qFK:M 2 1 2 0 0 2 0 1 273 1 0:=Q rfl
lemma qFL:M 2 1 2 0 0 2 0 1 275 0 0:=Q rfl
lemma qFM:M 2 1 2 0 0 2 0 1 275 1 0:=Q rfl
lemma qFN:M 3 2 1 0 0 0 3 1 277 0 0:=R rfl
lemma qFO:M 3 2 1 0 0 0 3 1 277 0 1:=R rfl
lemma qFQ:M 3 2 1 0 0 0 3 1 280 0 0:=R rfl
lemma qFR:M 3 2 1 0 0 0 3 1 280 0 1:=R rfl
lemma qFS:M 2 2 1 0 0 0 2 1 283 0 0:=R rfl
lemma qFT:M 2 2 1 0 0 0 2 1 283 0 1:=R rfl
lemma qFU:M 2 2 1 0 0 0 2 1 285 0 0:=R rfl
lemma qFV:M 2 2 1 0 0 0 2 1 285 0 1:=R rfl
lemma qFW:M 2 1 2 0 0 2 0 1 287 0 0:=Q rfl
lemma qFX:M 2 1 2 0 0 2 0 1 287 1 0:=Q rfl
lemma qFY:M 2 2 1 0 0 0 2 1 289 0 0:=R rfl
lemma qFZ:M 2 2 1 0 0 0 2 1 289 0 1:=R rfl
lemma qF0:M 2 2 1 0 0 0 2 1 291 0 0:=R rfl
lemma qF1:M 2 2 1 0 0 0 2 1 291 0 1:=R rfl
lemma qF2:M 2 2 1 0 0 0 2 1 293 0 0:=R rfl
lemma qF3:M 2 2 1 0 0 0 2 1 293 0 1:=R rfl
lemma qF4:M 2 2 1 0 0 0 2 1 295 0 0:=R rfl
lemma qF5:M 2 2 1 0 0 0 2 1 295 0 1:=R rfl
lemma qF6:M 3 1 2 0 0 3 0 1 297 0 0:=Q rfl
lemma qF7:M 3 1 2 0 0 3 0 1 297 1 0:=Q rfl
lemma qF8:M 2 2 1 0 0 0 2 1 300 0 0:=R rfl
lemma qF9:M 2 2 1 0 0 0 2 1 300 0 1:=R rfl
lemma qGA:M 2 2 1 0 0 0 2 1 302 0 0:=R rfl
lemma qGB:M 2 2 1 0 0 0 2 1 302 0 1:=R rfl
lemma qGC:M 2 2 1 0 0 0 2 1 304 0 0:=R rfl
lemma qGD:M 2 2 1 0 0 0 2 1 304 0 1:=R rfl
lemma qGE:M 2 2 1 0 0 0 2 1 306 0 0:=R rfl
lemma qGF:M 2 2 1 0 0 0 2 1 306 0 1:=R rfl
lemma qGG:M 2 1 2 0 0 2 0 1 308 0 0:=Q rfl
lemma qGH:M 2 1 2 0 0 2 0 1 308 1 0:=Q rfl
lemma qGI:M 2 2 1 0 0 0 2 1 310 0 0:=R rfl
lemma qGJ:M 2 2 1 0 0 0 2 1 310 0 1:=R rfl
lemma qGK:M 2 1 2 0 0 2 0 1 312 0 0:=Q rfl
lemma qGL:M 2 1 2 0 0 2 0 1 312 1 0:=Q rfl
lemma qGM:M 2 2 1 0 0 0 2 1 314 0 0:=R rfl
lemma qGN:M 2 2 1 0 0 0 2 1 314 0 1:=R rfl
lemma qGO:M 2 2 1 0 0 0 2 1 316 0 0:=R rfl
lemma qGP:M 2 2 1 0 0 0 2 1 316 0 1:=R rfl
lemma qGQ:M 3 1 2 0 0 3 0 1 318 0 0:=Q rfl
lemma qGR:M 3 1 2 0 0 3 0 1 318 1 0:=Q rfl
abbrev pi9:=a aF aC
abbrev zN:=a aP cK
abbrev zO:=a gG gG
abbrev pjA:=L 1 dS dS
abbrev zP:=H 2 dS pjA
abbrev Jl:=a pR pR
abbrev zQ:=e wM gC
abbrev Jm:=a zQ zQ
abbrev pjB:=mz 3 11 1
abbrev pjC:=a Jm (b pjB pjB)
abbrev Jn:=e (my 2 21 17) pjC
abbrev pjD:=a (a Jl Jl) (a Jl (c Jn Jn))
abbrev pjE:=a pjD pjD
abbrev pjF:=c zO zO
abbrev zR:=c gG gG
abbrev pjG:=b qP qP
abbrev zS:=t iM k3
abbrev pjH:=O 1 iM zS
abbrev pjI:=c bU bU
abbrev Jo:=b lJ lJ
abbrev pjJ:=my 2 40 30
abbrev Jp:=my 2 20 15
abbrev i9:=T 1 a4 (S 0 mD cU)
abbrev rS:=my 3 11 4
abbrev pjK:=a q7 q7
abbrev mJ:=n aK Wd
abbrev Jq:=a (a pjK pjK) (a pc6 (a mJ H2))
abbrev Jr:=a pN pP
abbrev pjL:=b (mz 5 22 5) (my 5 22 22)
abbrev pjM:=a Jr pjL
abbrev pjN:=y pb6 F1
abbrev pjO:=C 5 (e (f (e pjJ (b (my 4 40 20) (mz 4 40 2))) (f (e Jp (b paF H3)) (f x3 (d i9 (b rS rS))))) (c Jq Jq)) (E 5 Jq (x (my 5 81 78) (y (b pjM pjM) (y pdN (y (b f8 f8) pjN)))))
abbrev qG1:=J 12 (K 4 (i (K 3 (z (h (z (h (h (h (h (h (i qCO qCP) (i qCQ qCR)) (h (z qCS qCT) (i qCU qCV))) (h (h (i qCW qCX) (i qCY qCZ)) (h (z qC0 qC1) (i qC2 qC3)))) (h (h (i qC4 qC5) (h (i qC6 qC7) (h (i qC8 qC9) (z qDA qDB)))) (h (h (i qDC qDD) (i qDE qDF)) (h (i qDG qDH) (h (i qDI qDJ) (z qDK qDL)))))) (h (h (h (i qDM qDN) (h (i qDO qDP) (h (i qDQ qDR) (z qDS qDT)))) (h (h (i qDU qDV) (i qDW qDX)) (h (i qDY qDZ) (h (z qD0 qD1) (i qD2 qD3))))) (h (h (h (i qD4 qD5) (i qD6 qD7)) (h (i qD8 qD9) (h (i qEA qEB) (z qEC qED)))) (h (h (i qEE qEF) (z qEG qEH)) (h (i qEI qEJ) (h (i qEK qEL) (z qEM qEN))))))) (N (U (V (my 2 81 70))))) (h (h (z (h (h (h (i qEP qEQ) (i qER qES)) (h (z qET qEU) (i qEV qEW))) (h (h (i qEX qEY) (i qEZ qE0)) (h (z qE1 qE2) (i qE3 qE4)))) (N (U (V (my 2 20 17))))) (h (z (h (i qE6 qE7) (h (i qE8 qE9) (h (i qFA qFB) (z qFC qFD)))) (N (U (V (my 2 9 8))))) (z (h (h (i qFF qFG) (i qFH qFI)) (h (z qFJ qFK) (h (z qFL qFM) (i qFN qFO)))) (N (U (V (my 2 11 9))))))) (z (h (h (h (i qFQ qFR) (h (i qFS qFT) (h (i qFU qFV) (z qFW qFX)))) (h (h (i qFY qFZ) (i qF0 qF1)) (h (i qF2 qF3) (h (i qF4 qF5) (z qF6 qF7))))) (h (h (h (i qF8 qF9) (i qGA qGB)) (h (i qGC qGD) (h (i qGE qGF) (z qGG qGH)))) (h (h (i qGI qGJ) (z qGK qGL)) (h (i qGM qGN) (h (i qGO qGP) (z qGQ qGR)))))) (N (U (V (my 2 41 35))))))) (N (U (V (my 2 162 139))))) (N (U (V (U (j (e (my 2 80 79) (a (a pi9 pi9) zN)) (j zO (j gG (j bU (a zP (e iO cS))))))))))) (N (U (V pjE)))) (N (U (V (C 4 pjE (j (f pjF (f zR (f pjG (n pjH qD)))) (j pjF (j zR (j pjI (a (L 3 lF FT) Jo)))))))))) (N (U (V (A 6 pjO pjO))))
abbrev Js:=b He He
abbrev pjP:=b Hm Hm
abbrev Jt:=my 4 9 3
abbrev Ju:=b Jt Jt
abbrev Jv:=mz 4 7 1
abbrev pjQ:=b Jv Jv
abbrev pjR:=b Jv pjQ
abbrev pjS:=n rJ (c pjR pjR)
abbrev Jw:=a aX aX
abbrev Jx:=a aA Jw
abbrev pjT:=g Gu Gu
abbrev pjU:=e (c Jx Jx) (a pjT pjT)
abbrev pjV:=mz 9 41 6
abbrev pjW:=b pjV pjV
abbrev zT:=d bF bF
abbrev pjX:=e aV zT
abbrev Jy:=g bF pjX
abbrev Jz:=mz 9 10 9
abbrev pjY:=a dO (b Jz (my 9 10 10))
abbrev zU:=e hQ dJ
abbrev rT:=e hQ zU
abbrev JA:=g rT rT
abbrev pjZ:=a JA dK
abbrev pj0:=a pjZ (a dK dK)
abbrev pj1:=a pjZ (a JA (g zU WJ))
abbrev pj2:=mz 9 11 9
abbrev pj3:=b pj2 (my 9 11 11)
abbrev pj4:=a dO pj3
abbrev pj5:=c (b (A 6 (a (a pdP Js) (b pjP pjP)) (j (a (u (c Ju Ju) pjS) Js) (j Js (u (e Jt ph3) pjS)))) (a (a pjU pjU) (b pjW pjW))) (a (b (a (a Jy Jy) pjY) (b pj0 pj0)) (b pj1 (b (a pjY pj4) pj1)))
abbrev pj6:=mr 6 8
abbrev zV:=g fZ fZ
abbrev pj7:=mz 6 6 6
abbrev zW:=e hR zU
abbrev pj8:=my 6 8 1
abbrev JB:=my 3 9 8
abbrev pj9:=c JB (c h0 hR)
abbrev pkA:=g (b HL HL) aE
abbrev pkB:=a (r (O 1 gW (b pj6 zV)) (c (g aQ (b pj7 pj7)) (b zW zW))) (n (g cT (b pj8 pj8)) (b (g dJ zW) (b (mz 9 9 7) (v pj9 (b pkA pkA)))))
abbrev pkC:=b lQ (b lQ lQ)
abbrev pkD:=g pkC pkC
abbrev JC:=c rD (b pkD pkD)
abbrev pkE:=b lD (b lD lD)
abbrev d4:=c hQ hR
abbrev rU:=d d4 d4
abbrev e9:=e bT eQ
abbrev pkF:=j (f pkB pkB) (j (a JC JC) (j JC (l (g pkE rU) (O 3 (b e9 e9) (p e9 (w e9 (n yC (b E9 Wc))))))))
abbrev JD:=mr 3 4
abbrev pkG:=B 1 JD JD
abbrev pkH:=mz 9 10 3
abbrev pkI:=b pkH pkH
abbrev pkJ:=mz 9 20 3
abbrev pkK:=b pkJ pkJ
abbrev pkL:=mz 9 41 3
abbrev pkM:=b pkL pkL
abbrev JE:=c b8 b8
abbrev pkN:=o JE iA
abbrev pkO:=g pkN pkN
abbrev pkP:=a pkO pkO
abbrev pkQ:=mz 9 20 2
abbrev pkR:=mz 9 9 2
abbrev pkS:=T 0 c1 c1
abbrev pkT:=my 5 12 3
abbrev pkU:=a (a pkP pkP) (a (b pkQ pkQ) (a (b pkR pkR) (d (d pkS pkS) (b pkT pkT))))
abbrev JF:=b pkU pkU
abbrev pkV:=mz 6 22 3
abbrev JG:=d cK (b pkV pkV)
abbrev zX:=s k9 k9
abbrev pkW:=F 2 zX zX
abbrev pkX:=mz 6 14 3
abbrev pkY:=o bM (n aV (d dQ (b pkX pkX)))
abbrev zY:=o iB pkY
abbrev JH:=a (a v8 v8) (a v8 pj4)
abbrev mK:=my 2 20 10
abbrev zZ:=b (d a1 a1) (e mK b0)
abbrev pkZ:=a zZ zZ
abbrev z0:=e kT xP
abbrev JI:=mz 9 11 3
abbrev JJ:=b JI JI
abbrev pk0:=c (b (b (A 9 (a (a qF qF) JG) (a (a (E 8 h5 (F 4 pkW pkW)) dO) zY)) JH) (b JH JH)) (a (c (d pkZ pkZ) yB) (a (c (d zZ zZ) xS) (b (a (g z0 z0) JJ) (b zY (b zY zY)))))
abbrev pk1:=my 4 10 2
abbrev pk2:=b pk1 pk1
abbrev JK:=g (s pk2 (o H7 kP)) Jy
abbrev pk3:=b dN (e kT iS)
abbrev mL:=my 3 18 9
abbrev pk4:=b mL mL
abbrev pk5:=c mL pk4
abbrev pk6:=e (a pk3 pk3) (c (a zL zL) (d pk5 pk5))
abbrev pk7:=b JK pk6
abbrev pk8:=t pk7 pk7
abbrev JL:=S 0 aR aR
abbrev JM:=c WY (a aR JL)
abbrev mM:=g cD cD
abbrev JN:=my 5 18 7
abbrev pk9:=L 5 (L 2 pk8 pk8) (l (B 2 paX (B 2 qO (F 1 JK JK))) (l (b qO qO) (l qO (g (d (c (a zC f1) (c mL JM)) (b (my 5 18 13) (a mM e0))) (d (e rQ piN) (b JN (b JN JN)))))))
abbrev plA:=b dA w4
abbrev plB:=b wX Yp
abbrev plC:=d pk4 YK
abbrev plD:=b plC plC
abbrev plE:=mz 6 10 4
abbrev plF:=b plE plE
abbrev JO:=c c9 c9
abbrev plG:=b (d aA plF) (d phP JO)
abbrev plH:=c (g (g i2 i2) (g pE pE)) (g gM gM)
abbrev plI:=a bF bF
abbrev plJ:=e iU plI
abbrev plK:=b plJ plJ
abbrev plL:=v pgJ iD
abbrev plM:=w (g plH plH) (b (p plK (c (f (t iQ iQ) (a pH e2)) plK)) (g plL plL))
abbrev rV:=c i4 i4
abbrev plN:=my 2 16 0
abbrev plO:=c plN plN
abbrev plP:=my 2 8 0
abbrev plQ:=c plP plP
abbrev mN:=a plO (a plQ bM)
abbrev JP:=a l1 b5
abbrev plR:=j aC (j aH JP)
abbrev plS:=k rV (p mN plR)
abbrev plT:=my 9 33 17
abbrev z1:=a (n aV dO) JG
abbrev plU:=d WT FA
abbrev z2:=mz 9 9 4
abbrev plV:=b z2 z2
abbrev JQ:=b z2 plV
abbrev plW:=a piS (o plU JQ)
abbrev plX:=b z1 z1
abbrev plY:=k (c (b plS (b plT z1)) (b z1 plW)) (w (b plT plX) (b plS plX))
abbrev z3:=A 21 (F 9 pk9 pk9) (F 12 (L 6 (r (c (b (p lC (p lC (p lC (j (b If (my 4 8 6)) (j (X 4 0 0 (V kQ) kQ) rJ))))) (c (a plA plA) (c plB plB))) (b plD plD)) (c pk6 (r Y4 (c plG plG)))) (L 3 plM plM)) (B 6 plY plY))
abbrev plZ:=C 39 z3 z3
abbrev qG7:=K 156 (K 78 (K 37 (J 18 qG1 (N (U (V (A 9 pj5 pj5))))) (N (U (V (U (A 18 (D 9 (D 5 pkF pkF) (c (b (a (a (a (g (G 5 (Z 0 0 4 (V (U pD)) (U (V (U (L 2 pkG pkG))))) FU) pa8) (b pkI pkI)) (b pkK pkK)) (b pkM pkM)) JF) (b JF JF))) (D 9 pk0 pk0))))))) (N (U (V (A 39 z3 z3))))) (N (U (V (A 78 plZ plZ))))
abbrev JR:=g pG pG
abbrev JS:=mz 6 66 3
abbrev JT:=b JS JS
abbrev rW:=a dP dP
abbrev pl0:=a wC rW
abbrev pl1:=a pl0 pl0
abbrev mO:=a rW rW
abbrev z4:=b iE iE
abbrev fA:=c iE z4
abbrev JU:=S 0 eW fA
abbrev rX:=a mO JU
abbrev JV:=c (a pl1 rX) rK
abbrev z5:=j (e rK JV) (a W7 plW)
abbrev pl2:=l (a (j (a JR JR) (a (o (d JP iB) qF) pkY)) (d b2 JT)) z5
abbrev JW:=c eH eH
abbrev JX:=e j5 (e j5 (e j5 (e eH JW)))
abbrev mP:=a aB aB
abbrev pl3:=c (my 2 66 55) mP
abbrev JY:=c aB aB
abbrev rY:=e eI JY
abbrev pl4:=a JX (d pl3 (a rY rY))
abbrev pl5:=l pl4 z5
abbrev JZ:=w pl2 pl5
abbrev rZ:=my 2 65 60
abbrev z6:=c rZ mC
abbrev pl6:=c z6 z6
abbrev pl7:=mz 3 16 1
abbrev z7:=b pl7 pl7
abbrev pl8:=c z7 z7
abbrev pl9:=mz 3 8 1
abbrev J0:=b pl9 pl9
abbrev J1:=c J0 J0
abbrev mQ:=c dM dM
abbrev pmA:=f pl8 (f J1 (n zS mQ))
abbrev r0:=mz 3 33 1
abbrev r1:=b r0 r0
abbrev J2:=c r1 r1
abbrev pmB:=d rC rC
abbrev J3:=a qF JG
abbrev z8:=mz 6 17 3
abbrev z9:=b z8 z8
abbrev pmC:=b z8 z9
abbrev pmD:=a pmC pmC
abbrev pmE:=B 1 e3 e3
abbrev pmF:=D 2 pmE pmE
abbrev pmG:=H 8 e3 (F 4 pmF pmF)
abbrev pmH:=e cK (c cK cK)
abbrev r2:=mz 6 11 3
abbrev pmI:=b r2 (b r2 r2)
abbrev pmJ:=a pmI pmI
abbrev pmK:=D 9 (e (f pl6 (a pmA J2)) (b pmB pmB)) (A 9 (a (b J3 (b J3 J3)) (c Xk (c pmD pmD))) (a (A 9 (g p7 p7) (G 9 p7 (L 9 w4 (c pmG rT)))) (a (v f0 p7) (c pmH (c pmJ pmJ)))))
abbrev pmL:=D 20 (D 9 JZ JZ) (D 10 pmK pmK)
abbrev Aa:=f aC (a rF h7)
abbrev pmM:=f Aa Aa
abbrev pmN:=m (f cG Fm) pmM
abbrev J4:=my 5 131 39
abbrev pmO:=w (B 6 pl4 (d (w pmN pmN) (b J4 (b J4 J4)))) pl5
abbrev pmP:=C 21 (C 9 pmO pmO) (C 12 JZ (D 6 pl2 (l z5 z5)))
abbrev pmQ:=C 78 (C 38 pmL pmL) (B 39 pmP pmP)
abbrev pmR:=a q9 dG
abbrev J5:=p iC (a k5 bV)
abbrev Ab:=mz 9 17 5
abbrev J6:=b Ab Ab
abbrev J7:=b Ab J6
abbrev J8:=a J7 J7
abbrev pmS:=l (f JX (a (f IW (G 1 G2 (g pmR lP))) (b (my 9 33 22) (mz 9 33 6)))) (a (a (a (g J5 G1) J7) J8) (a J8 J8))
abbrev Ac:=c e3 lR
abbrev J9:=b Ab (b J6 J6)
abbrev Ka:=a J9 J9
abbrev pmT:=a (a (v (x xA (H 4 Ac (w (e cM aR) (H 3 a2 k5)))) HV) J9) Ka
abbrev pmU:=a Ka Ka
abbrev pmV:=my 2 32 4
abbrev pmW:=S 0 lG aI
abbrev pmX:=a pmW b9
abbrev pmY:=a cC cC
abbrev r3:=a pmY cZ
abbrev pmZ:=my 2 33 30
abbrev Kb:=c pmZ bP
abbrev pm0:=e pmZ Kb
abbrev pm1:=a pm0 pm0
abbrev Ad:=a bP bP
abbrev Ae:=a pV aA
abbrev pm2:=a (f yW yW) Ae
abbrev Kc:=mz 9 17 4
abbrev pm3:=a (g plU wA) (b Kc (b Kc Kc))
abbrev pm4:=j (b (d (D 2 (a (c pmV pmV) ph0) (f pmX gV)) r3) (a (a FB FB) (a (o (d fX fX) JQ) (a piX JQ)))) (b (k pm1 (p Ad (f pm2 fL))) (a pm3 pm3))
abbrev pm5:=D 5 pm4 pm4
abbrev pm6:=B 20 (C 10 (D 4 pmS pmS) (a (D 5 pmT pmT) (c pmU pmU))) (C 10 pm5 pm5)
abbrev pm7:=W (my 2 262 228) (f (f bI WG) Gd)
abbrev Af:=e aQ lW
abbrev pm8:=n iP Af
abbrev pm9:=a pm8 pm8
abbrev pnA:=b (mz 6 17 5) ZG
abbrev pnB:=B 6 (my 6 262 228) (j (j X2 (a X7 (a pm9 pnA))) Ga)
abbrev Kd:=f aG (a rB aB)
abbrev pnC:=s Kd Kd
abbrev pnD:=q Kd pnC
abbrev pnE:=mz 5 33 5
abbrev pnF:=my 5 33 33
abbrev mR:=b pnE pnF
abbrev pnG:=a (a kL kL) mR
abbrev pnH:=a cT cT
abbrev mS:=a pnH gP
abbrev pnI:=a mS gQ
abbrev Ke:=d mP pnI
abbrev pnJ:=a pnG Ke
abbrev pnK:=b (k pnC pnD) (b (my 10 131 114) (d pnJ pnJ))
abbrev pnL:=my 2 131 96
abbrev pnM:=e pnL (e pnL (a (a fM hP) EZ))
abbrev pnN:=b (mz 3 65 3) (my 3 65 65)
abbrev pnO:=f IN IN
abbrev Kf:=a Fh bG
abbrev pnP:=a (a Kf a9) cN
abbrev Kg:=b (mz 3 66 3) (my 3 66 66)
abbrev Ag:=a eN aB
abbrev pnQ:=f aG Ag
abbrev mT:=f a9 WF
abbrev Kh:=a mT i5
abbrev pnR:=a l9 gQ
abbrev r4:=a (a h8 xL) mR
abbrev pnS:=a dR dR
abbrev pnT:=a pnS pnS
abbrev Ki:=a pnT mR
abbrev pnU:=a mS mS
abbrev Ah:=a cO pnU
abbrev pnV:=l (my 6 131 114) (b pnD (d Ah Ah))
abbrev pnW:=C 20 (B 10 (C 6 (D 2 pm7 pm7) pnB) (y pnK pnK)) (D 12 (D 5 (w (a pnM pnM) (c (f (m pnN pnO) (a pnP Kg)) (a (a cO Kg) (b (mz 3 131 3) (my 3 131 131))))) (x (my 5 262 231) (b (k (f pnQ pnQ) (f (f yU Kh) (f cO pnR))) (a (a r4 Ke) (a Ki Ke))))) (D 6 pnB (j pnV pnV)))
abbrev pnX:=C 156 pi7 (C 80 (A 38 pm6 pm6) (B 40 pnW pnW))
abbrev qHN:=I 1232 (K 605 (I 300 (I 168 (I 71 (I 53 qqF (K 26 qqP (N (D 13 Xl Xl)))) qr6) (K 84 qtF (N (U (C 42 Z7 Z7))))) (K 150 (K 76 (K 38 (K 18 qvR (N (U (V (U (A 9 pbC pbC)))))) (N (U (V (A 19 x7 x7))))) (N (U (V (F 38 pcJ pcJ))))) (N (U (C 75 pd2 pd2))))) (I 304 (I 152 (J 75 (I 38 (J 20 qB0 (N (U (C 10 (l (C 5 (f peM peM) peP) (k (c (my 3 262 145) Iu) (p Iu (c peT Iu)))) (x (k peU (q Iy peU)) (k peY (W (a yV rC) peY))))))) (N (U (C 19 pf0 pf0)))) (N (U (C 42 (C 18 (D 9 (l pf5 pf5) (B 9 pf6 (B 9 pf6 (E 6 IU (w IU IU))))) (A 9 (D 6 (j pgF (a pgK (b IX IX))) (b (C 6 (b pgL pgL) (A 6 (a pgN kB) (j pgO pgO))) (a (b (my 9 65 26) (e rK (c rK rK))) (b (my 9 66 22) (a pgP pgP))))) (D 6 (j pgF (a pgK (b pgS pgS))) (b (C 6 (b pgT pgT) (j (j pgV pgW) (d pgY e7))) (b (my 9 131 49) (a (a (a G5 G5) pgZ) (a G7 pgZ))))))) (B 22 (C 10 pg4 pg4) (A 11 phS phS)))))) (N (U pi7))) (N (U (A 152 pi8 pi8))))) (K 616 (K 308 qG7 (N (U (V (F 154 pmQ pmQ))))) (N (U (C 308 pnX pnX))))
lemma qHO:M 3 1 3 0 0 4 1 1 0 18 0:=Q rfl
lemma qHP:M 3 1 3 0 1 4 0 1 0 19 0:=Q rfl
lemma qHQ:M 3 1 3 0 0 4 1 1 0 20 0:=Q rfl
lemma qHR:M 3 1 3 0 1 4 0 1 0 21 0:=Q rfl
lemma qHS:M 3 1 3 0 0 4 1 1 0 22 0:=Q rfl
lemma qHT:M 3 1 3 0 0 4 1 1 0 23 0:=Q rfl
lemma qHU:M 3 1 3 0 0 4 1 1 0 24 0:=Q rfl
lemma qHV:M 3 1 3 0 1 4 0 1 0 25 0:=Q rfl
lemma qHW:M 3 1 3 0 0 4 1 1 0 26 0:=Q rfl
lemma qHX:M 1 4 3 0 0 1 0 1 0 27 0:=P rfl
abbrev Kj:=r a2 a2
lemma qHY:M 1 2 3 0 0 1 0 1 0 31 0:=P rfl
lemma qHZ:M 4 1 3 0 0 4 2 1 0 33 0:=Q rfl
lemma qH0:M 4 1 3 0 0 4 2 1 0 34 0:=Q rfl
lemma qH1:M 4 1 3 0 0 4 2 1 0 35 0:=Q rfl
lemma qH2:M 4 1 3 0 0 4 2 1 0 36 0:=Q rfl
lemma qH3:M 1 2 3 0 2 0 0 1 0 37 0:=P rfl
abbrev pnY:=my 3 21 9
abbrev pnZ:=b pnY pnY
abbrev r5:=my 9 21 9
abbrev Ai:=b r5 r5
abbrev pn0:=b Ai Ai
abbrev Aj:=my 17 21 9
abbrev Kk:=b Aj Aj
abbrev Kl:=b Kk Kk
abbrev Km:=my 16 21 9
abbrev gX:=b Km Km
abbrev pn1:=S 0 gC c1
abbrev gY:=a a7 pn1
abbrev pn2:=my 6 21 6
abbrev Kn:=d gY (b pn2 pn2)
abbrev r6:=my 2 21 15
abbrev Ak:=e r6 gY
abbrev pn3:=a (e hX b5) e2
abbrev fB:=T 1 a4 (a kS cU)
abbrev Al:=m pn3 (s fB fB)
abbrev pn4:=k gY Al
abbrev pn5:=k Ak pn4
abbrev pn6:=my 17 21 12
abbrev Am:=g cE cE
abbrev pn7:=g Am Am
abbrev An:=n c2 hU
abbrev pn8:=g An lM
abbrev pn9:=g lB lB
abbrev poA:=my 8 11 4
abbrev poB:=F 1 pn7 (g (g pn8 (g pn9 pn9)) (b poA poA))
abbrev poC:=g (B 1 poB poB) Kl
abbrev poD:=a (f rE Ie) e8
abbrev poE:=f kJ poD
abbrev Ko:=B 1 poE poE
abbrev poF:=a gV f2
abbrev Kp:=f eM poF
abbrev poG:=c mC mC
abbrev Kq:=e mC poG
abbrev poH:=n bK pgM
abbrev poI:=a (a poH poH) z9
abbrev poJ:=d (W (my 2 131 124) (t Kp Kp)) (a Kq (a poI poI))
abbrev qH5:=K 8 (K 4 (K 3 (i (i (i (J 1 (h (z (z qHO (z qHP qHQ)) (z (z qHR qHS) (z qHT (z qHU (z qHV qHW))))) (N (V JB))) (J 1 (h qHX (N (V Kj))) (J 1 (h qHY (N (U a2))) (J 1 qHZ (J 1 qH0 (J 1 qH1 (J 1 qH2 (I 1 qH3 (N (U Fs)))))))))) (N (V (U (c pnZ pnZ))))) (N (V pn0))) (N (V Kl))) (N (u (b gX gX) (b (k Kn pn5) (b pn6 pn6))))) (N (m poC poC))) (N (C 4 (q Ko Ko) (B 2 poJ poJ)))
abbrev Ao:=a cG gQ
abbrev gZ:=d eH Ao
abbrev poK:=o bE fP
abbrev Ap:=o a0 poK
abbrev mU:=b (mz 5 17 5) (my 5 17 17)
abbrev mV:=a Ap mU
abbrev Kr:=a gZ (a mV mV)
abbrev poL:=my 5 262 77
abbrev poM:=b poL poL
abbrev Aq:=a u8 gP
abbrev Ar:=a cG Aq
abbrev poN:=a Ar pnU
abbrev poO:=my 3 262 77
abbrev Ks:=my 8 21 8
abbrev poP:=b Ks Ks
abbrev r7:=b Ks poP
abbrev Kt:=b (my 4 12 6) Gr
abbrev mW:=a o9 Kt
abbrev Ku:=d mW mW
abbrev poQ:=d r7 Ku
abbrev g0:=e bQ eS
abbrev fC:=a bE w3
abbrev jA:=e bY fC
abbrev poR:=c jA jA
abbrev Kv:=a (o (Z 6 0 0 (V (U kW)) (U (V (U kW)))) (c g0 g0)) poR
abbrev As:=d Kv Kv
abbrev poS:=d As As
abbrev At:=my 3 21 13
abbrev poT:=b At At
abbrev poU:=c poT poT
abbrev Kw:=l qY rJ
abbrev poV:=j yI Kw
abbrev Kx:=j e4 poV
abbrev Ky:=my 3 10 7
abbrev dB:=a kC aQ
abbrev poW:=c Ky (b Ky dB)
abbrev poX:=d poW poW
abbrev Kz:=mz 10 17 3
abbrev mX:=my 3 11 6
abbrev poY:=b mX mX
abbrev KA:=c poY poY
abbrev KB:=d KA KA
abbrev Au:=c mX It
abbrev Av:=c aH aH
abbrev poZ:=o k5 Av
abbrev po0:=p It poZ
abbrev po1:=k (a (g poX poX) (b Kz (b Kz Kz))) (j (g KB KB) (u KB (k Au po0)))
abbrev r8:=d Ku Ku
abbrev KC:=j bJ qG
abbrev KD:=my 7 21 8
abbrev KE:=u r8 (k As (e (j aA KC) (b KD (b KD KD))))
abbrev po2:=my 9 131 114
abbrev po3:=my 3 8 5
abbrev KF:=c po3 cT
abbrev po4:=a KF KF
abbrev KG:=b xK bC
abbrev po5:=a KG KG
abbrev KH:=a (a po5 po5) (c (my 3 17 9) (a aF dQ))
abbrev po6:=a (a po4 po4) KH
abbrev po7:=a KH KH
abbrev KI:=my 2 131 114
abbrev po8:=f eU q6
abbrev KJ:=a gV aB
abbrev KK:=c bX bX
abbrev po9:=e bX KK
abbrev ppA:=b (mz 3 7 3) (my 3 7 7)
abbrev ppB:=o aD ppA
abbrev r9:=a aC (a aH ppB)
abbrev sA:=d r9 r9
abbrev ppC:=a po9 (a sA sA)
abbrev KL:=d (W KI (W KI (D 2 KI (f (f c0 po8) KJ)))) ppC
abbrev Aw:=my 3 65 60
abbrev ppD:=b Aw cO
abbrev ppE:=e Aw (c Aw ppD)
abbrev ppF:=e po3 (b (my 4 8 5) u7)
abbrev KM:=mz 5 17 1
abbrev KN:=b KM KM
abbrev ppG:=a (a ppF ppF) (b KM KN)
abbrev KO:=T 0 iH iH
abbrev KP:=a KO KO
abbrev ppH:=a KP (a KO eW)
abbrev mY:=a KP (a eW fA)
abbrev ppI:=a ppH mY
abbrev ppJ:=r aF aF
abbrev mZ:=a ppJ ppJ
abbrev sB:=a mZ mZ
abbrev Ax:=b (my 3 17 16) VO
abbrev g1:=a sB Ax
abbrev ppK:=c ppI (a (b (my 3 32 27) Ir) g1)
abbrev ppL:=my 2 6 4
abbrev sC:=Z 1 0 0 (U (V kM)) cB
abbrev ppM:=c ppL sC
abbrev ppN:=e c6 (c c6 ppM)
abbrev ppO:=g ppN ppN
abbrev ppP:=a ppO ppO
abbrev ppQ:=my 3 17 14
abbrev Ay:=c lR lR
abbrev KQ:=g Ay Ay
abbrev ppR:=my 3 33 29
abbrev sD:=mz 5 17 3
abbrev Az:=b sD sD
abbrev ppS:=e ppR (a yD (b sD Az))
abbrev ppT:=C 9 (D 5 (l po2 (l po2 (k (a po6 po7) (p rC (c piA rC))))) (E 5 ph6 (D 5 (my 5 131 75) piB))) (x (B 2 KL KL) (l KL (k (a ppE (a ppG ppG)) (j ppK (a (j ppP (p ppQ (j KQ (e zC fA)))) ppS)))))
abbrev KR:=f bX Ag
abbrev KS:=a eU Vz
abbrev KT:=a c0 KS
abbrev AA:=c zQ zQ
abbrev ppU:=g AA AA
abbrev KU:=a ppU ppU
abbrev KV:=d vX vX
abbrev KW:=my 2 262 219
abbrev AB:=a (f bX (a (f bD q6) aB)) (a bX mP)
abbrev ppV:=f KK (a (f yR F3) JY)
abbrev jB:=my 2 33 24
abbrev ppW:=e jB eK
abbrev ppX:=e jB ppW
abbrev KX:=e HG l8
abbrev KY:=b KX KX
abbrev ppY:=e o5 a9
abbrev AC:=b ppY ppY
abbrev ppZ:=b xY xY
abbrev pp0:=c xI bC
abbrev pp1:=e EY Kg
abbrev pp2:=E 1 (f Vy (a (f oY yL) ppX)) (a (f KY (f AC (f ppZ (n pp0 Gs)))) (b pp1 pp1))
abbrev sE:=f eM phU
abbrev pp3:=t (my 3 262 101) (t (my 2 262 248) (a sE (a (a eL (a b9 VR)) kU)))
abbrev pp4:=my 3 262 87
abbrev pp5:=b pp4 pp4
abbrev sF:=f a9 wT
abbrev g2:=f a9 Vt
abbrev AD:=n cB gL
abbrev KZ:=a AD p1
abbrev pp6:=c KZ KZ
abbrev pp7:=f (a dX dX) pmR
abbrev pp8:=f iR pp7
abbrev m0:=c dH z4
abbrev pp9:=mz 5 66 3
abbrev pqA:=mz 6 34 3
abbrev K0:=d a6 (b pqA pqA)
abbrev pqB:=g Jf G2
abbrev pqC:=a pqB IV
abbrev pqD:=c bC bC
abbrev K1:=g pqD pqD
abbrev pqE:=a K1 K1
abbrev pqF:=my 2 33 9
abbrev pqG:=a (c pqF pqF) oZ
abbrev K2:=my 2 131 109
abbrev sG:=f bD (a e1 fN)
abbrev pqH:=D 2 K2 (f (f c0 i3) (a sG aB))
abbrev K3:=a sB sB
abbrev pqI:=c pdZ b2
abbrev pqJ:=q (a (a (a pqE pqE) (e (my 3 33 16) Ia)) (b (mz 4 66 3) (d pqG pqG))) (e pqH (a (a K3 Ia) pqI))
abbrev pqK:=f (d bX bX) (a pp8 Io)
abbrev pqL:=f pqK pqK
abbrev pqM:=f f3 XZ
abbrev pqN:=f l7 (a (f (a kD kD) pqM) Io)
abbrev pqO:=f pqN pqN
abbrev pqP:=my 3 524 241
abbrev m1:=a cG (a (a cS h7) Gf)
abbrev K4:=a g2 cN
abbrev pqQ:=f m1 K4
abbrev pqR:=B 7 (A 4 (m pqJ pqJ) (B 4 (my 9 262 209) (q pqL (W (my 2 262 169) pqL)))) (k (B 4 (my 4 524 457) (m pqO pqO)) (p pqP (p pqP (l (my 3 524 457) (f (f pqQ pqQ) (a (f m1 Iq) Ah))))))
abbrev K5:=a (a bH f7) b2
abbrev m2:=g lW lW
abbrev sH:=a m2 m2
abbrev pqS:=a sH sH
abbrev K6:=b Hv wF
abbrev AE:=a sH (a (e cT (c cT cT)) K6)
abbrev K7:=a pqS AE
abbrev pqT:=a u8 u8
abbrev pqU:=c a3 a3
abbrev pqV:=H 3 iM FT
abbrev pqW:=p (a pqT a6) (a (j Iz (j Av (j pqU pqV))) (c mA mA))
abbrev K8:=k (c (my 3 131 70) K5) (j K7 pqW)
abbrev K9:=a gR mS
abbrev La:=v iP lW
abbrev pqX:=a La c7
abbrev sI:=a sH (a m2 K6)
abbrev Lb:=j (a (a pqX pqX) sI) pqW
abbrev pqY:=a sI sI
abbrev Lc:=o mD bJ
abbrev pqZ:=a Lc aH
abbrev Ld:=a (a (a pqZ aC) a6) e7
abbrev pq0:=t Ld Ld
abbrev pq1:=W (a EQ pl3) pq0
abbrev m3:=f bD e6
abbrev pq2:=f (f fM sG) (a m3 aB)
abbrev Le:=c K5 K5
abbrev pq3:=e (D 2 (my 2 131 104) pq2) Le
abbrev Lf:=q pq3 pq3
abbrev pq4:=my 10 131 119
abbrev jC:=f aG Jd
abbrev pq5:=s jC jC
abbrev Lg:=q jC pq5
abbrev pq6:=k pq5 Lg
abbrev d5:=a kL mU
abbrev g3:=a d5 d5
abbrev m4:=a pnG g3
abbrev pq7:=b pq4 (d m4 m4)
abbrev pq8:=b (x pq4 pq6) pq7
abbrev pq9:=my 5 262 238
abbrev prA:=f l8 g2
abbrev prB:=f prA K4
abbrev Lh:=f cO K4
abbrev prC:=k (f jC jC) (f prB Lh)
abbrev prD:=b (my 5 131 119) m4
abbrev Li:=my 6 131 119
abbrev prE:=a (d aG l7) (d d3 Je)
abbrev prF:=b (l Li Lg) (b Li prE)
abbrev Lj:=r aF a2
abbrev prG:=v kE Lj
abbrev prH:=g prG prG
abbrev AF:=a prH prH
abbrev prI:=a AF AF
abbrev prJ:=my 4 17 5
abbrev prK:=my 3 17 15
abbrev prL:=b prK wS
abbrev prM:=f (c prI prI) (f (c AF AF) (b (d e6 (b prJ prJ)) (c prL prL)))
abbrev prN:=my 6 66 28
abbrev Lk:=c gW gW
abbrev Ll:=g l1 XX
abbrev prO:=l y9 (g Ll bN)
abbrev sJ:=b JB ppB
abbrev prP:=j (a Lk Lk) (a prO (c sJ sJ))
abbrev prQ:=my 5 33 30
abbrev Lm:=b prQ d5
abbrev prR:=a Lm Lm
abbrev prS:=my 5 65 52
abbrev prT:=mz 5 65 4
abbrev prU:=b prS (b prS prT)
abbrev AG:=my 5 33 28
abbrev sK:=e o5 iR
abbrev AH:=e o7 J2
abbrev prV:=f prU (a (B 1 AG (f sK Ie)) AH)
abbrev prW:=t prV prV
abbrev Ln:=a (b (my 3 32 29) (a mH a9)) g1
abbrev prX:=a gQ cN
abbrev prY:=b (my 3 66 61) prX
abbrev Lo:=n EM a0
abbrev prZ:=g Lo Lo
abbrev pr0:=a prZ prZ
abbrev pr1:=a pr0 pr0
abbrev pr2:=b pr1 pr1
abbrev pr3:=a vL hR
abbrev pr4:=mz 3 19 1
abbrev pr5:=b pr4 pr4
abbrev pr6:=c (a (a lO e4) mE) (a (c pr3 pr3) (c pr5 pr5))
abbrev pr7:=mz 3 66 1
abbrev pr8:=d b2 (b pr7 pr7)
abbrev pr9:=b pr8 pr8
abbrev psA:=E 6 (a (c Ln Ln) (c prY prY)) (a (A 6 (c pr2 pr2) (w pr6 pr6)) (c pr9 pr9))
abbrev psB:=A 21 (C 11 (y pq8 pq8) (E 6 (c (x pq9 prC) (a prD prD)) (j prF prF))) (C 12 (A 4 (j (t prM prM) (c (l prN (l prN (a prP (c zA zA)))) (c prR prR))) (D 2 prW prW)) (A 6 psA psA))
abbrev psC:=f bI Vu
abbrev psD:=a mA aO
abbrev psE:=a po6 (c (my 3 66 39) psD)
abbrev psF:=c (w (my 3 262 154) (f (f ph8 (a (a pqZ aY) aO)) psC)) (a psE psE)
abbrev psG:=p b7 zP
abbrev Lp:=b HX phN
abbrev Lq:=b lY Lp
abbrev psH:=a (n psG Lq) (a Lq Lq)
abbrev sL:=mz 3 15 2
abbrev AI:=c sL (b sL sL)
abbrev psI:=a AI AI
abbrev Lr:=n psG (b Af (d gN gN))
abbrev m5:=my 4 6 2
abbrev psJ:=b m5 m5
abbrev psK:=v sC psJ
abbrev jD:=e EN aE
abbrev psL:=b jD jD
abbrev AJ:=n psK (r psL psL)
abbrev psM:=a fA fA
abbrev psN:=b (d psM psM) I2
abbrev AK:=j (b (d psI psI) (e wD (c wD wD))) (a (a Lr AJ) psN)
abbrev psO:=a yE yE
abbrev psP:=e b2 pd0
abbrev psQ:=mz 6 70 6
abbrev psR:=a aY aY
abbrev Ls:=a a6 psR
abbrev psS:=f l8 l9
abbrev Lt:=f sF sF
abbrev Lu:=a eW eW
abbrev Lv:=a Lu Lu
abbrev psT:=a Lu Xd
abbrev Lw:=a rX rX
abbrev psU:=p (my 3 131 119) (c (m psS Lt) (a (a Lv psT) Lw))
abbrev psV:=a (a pm9 X4) AE
abbrev psW:=c gA gA
abbrev psX:=r psW psW
abbrev jE:=mz 6 6 3
abbrev AL:=c c6 aQ
abbrev psY:=b jE (c AL AL)
abbrev Lx:=p b7 Ll
abbrev sM:=e c6 lW
abbrev psZ:=k (w psU psU) (j (b psV psV) (a (j (a psX psX) (j (r psY psY) (r (l jE (X 15 0 3 jE (V Lx))) (c sM sM)))) (b AE AE)))
abbrev ps0:=A 9 psZ psZ
abbrev Ly:=B 105 (B 42 (C 16 (A 6 (j K8 K8) (k (l (my 3 262 209) (f (f (f cG l9) K9) (f Ao K9))) (a Lb (a (a pqS sI) pqY)))) (A 8 (A 4 (q pq1 pq1) Lf) (A 4 Lf Lf))) psB) (B 42 (C 36 (E 21 (j psF psF) (A 9 (j (j (j psH psH) AK) (a AK (b (d psO psO) psP))) (A 6 (a (a (a Lr psN) (b Xj FL)) (b psQ (b (my 6 70 70) (b psQ (e Ls (c Ls Ls)))))) (j AK AK)))) (A 18 ps0 ps0)) psB)
abbrev AM:=e bQ rR
abbrev ps1:=b (mz 7 17 7) (my 7 17 17)
abbrev ps2:=k pq0 Lb
abbrev ps3:=C 5 (e Ld (b (my 7 131 105) (a (d eH gZ) (a (a (o rR (o eS (g AM AM))) ps1) (a (a Jh Jh) ps1))))) ps2
abbrev Lz:=my 3 65 35
abbrev sN:=a (a hO aC) a6
abbrev LA:=c sN sN
abbrev AN:=g gT gT
abbrev AO:=a AN AN
abbrev ps4:=n aU dQ
abbrev LB:=a (e (my 3 15 8) (c ps4 ps4)) (e mL mE)
abbrev ps5:=f (e Lz LA) (a (f AO (e (a Lc aA) (b ZO F9))) LB)
abbrev ps6:=q ps2 (s ps5 ps5)
abbrev LC:=a yW bG
abbrev ps7:=f LC wT
abbrev ps8:=l (my 3 66 52) (f ps7 gR)
abbrev ps9:=a (a La (n c6 m2)) (a La (a Af Af))
abbrev ptA:=g lS lS
abbrev ptB:=a ptA ptA
abbrev ptC:=a ptB ptB
abbrev ptD:=c oN oN
abbrev LD:=g ptD ptD
abbrev sO:=a LD LD
abbrev g4:=b eX aE
abbrev ptE:=my 3 17 7
abbrev ptF:=d pW (b ptE ptE)
abbrev ptG:=f sO (B 1 sD ptF)
abbrev ptH:=f ptG ptG
abbrev LF:=a Wi mU
abbrev LG:=E 1 (my 2 17 11) l6
abbrev ptI:=my 5 131 104
abbrev ptJ:=b ptI Kr
abbrev sP:=g HB HB
abbrev LH:=mz 3 5 1
abbrev AP:=b LH LH
abbrev ptK:=a c5 AP
abbrev ptL:=j (j (f (a sP sP) (f sP (o (e ptK gK) pfN))) (d (c (a pgX eP) e7) pqY)) (e (j sN pgY) (d Le Le))
abbrev ptM:=A 26 (C 14 (A 6 ps3 ps3) (A 7 ps6 ps6)) (C 14 (C 6 (j (j (e Lz (d LA LA)) (d ps8 (a ps9 ps9))) K8) (j (d (m (f ptC (f sO (f LD (n Ac g4)))) ptH) (b (my 5 131 105) (a gZ (a mV LF)))) (d (m (f ptC (f sO (e LG (c pM kH)))) ptH) ptJ))) (C 7 ptL ptL))
abbrev ptN:=a WA aA
abbrev m6:=a dF cS
abbrev m7:=f m6 m6
abbrev LI:=mz 3 39 2
abbrev sQ:=b LI LI
abbrev LJ:=c sQ sQ
abbrev LK:=d (c (m ptN m7) sQ) LJ
abbrev ptO:=mz 8 39 7
abbrev jF:=mz 2 39 1
abbrev m8:=a bM GF
abbrev LL:=c mK mK
abbrev ptP:=e jF (e jF (e jF (e jF (e jF (e jF (a m8 LL))))))
abbrev LM:=b ptO ptP
abbrev sR:=d LM LM
abbrev ptQ:=mz 9 39 9
abbrev LN:=k sR (d LK (b ptQ (b ptQ (my 9 39 39))))
abbrev ptR:=u LN (k sR (d LK (b (mz 9 39 8) (e jF ptP))))
abbrev sS:=a g1 g1
abbrev ptS:=a ppD sS
abbrev LO:=f aG (a eN bP)
abbrev LP:=a LO (a aG d3)
abbrev ptT:=s LP LP
abbrev ptU:=q LP ptT
abbrev LQ:=k ptT ptU
abbrev ptV:=x (my 10 262 237) LQ
abbrev LR:=C 5 LQ LQ
abbrev ptW:=B 10 (my 20 262 237) LR
abbrev LS:=B 39 ptM (A 18 (A 9 (A 6 (u (d (d LK (d LJ LJ)) sR) LN) ptR) (A 6 (u (d sR sR) LN) ptR)) (C 10 (C 5 (k (a ptS ptS) (l (my 6 262 237) ptU)) ptV) ptW))
abbrev ptX:=B 182 (B 91 ptM LS) (B 91 LS LS)
abbrev qJF:=I 325 (I 175 (I 54 (K 34 (I 18 qH5 (N (B 18 (d (d (a Kr Kr) poM) (d poM (d (a poN poN) (b poO poO)))) (A 9 (A 6 (j (g poQ poQ) (u poS (k r7 (k poU (p At Kx))))) (j po1 po1)) (A 6 (j (g r8 r8) KE) (j KE KE)))))) (N (A 17 ppT ppT))) (N (E 30 (D 18 (j (k (b (my 4 262 116) (a (a ET (a (a oY (a rO iF)) j6)) (a ET VA))) (f (B 2 (my 5 131 71) (W (my 2 131 112) (t KR KR))) (f (b XJ (e piK (c KT KT))) (a (f KU (E 1 ppQ (B 1 (mz 4 17 2) yL))) (b o3 (e eO KV)))))) (l (my 9 262 130) (q (E 1 KW (t KW AB)) (W KW (f ppV ppV))))) (A 9 (D 5 (m pp2 pp2) (B 2 (q AB (s AB AB)) (s pp3 pp3))) (B 6 (k pp5 (d (f (f (f cG sF) (a g2 gQ)) (f Ao Is)) pp5)) (j (p (a (a (a pp6 pp6) Jc) ph4) (m (f (a E2 E2) (c pp8 (a (a Ht m0) (a m0 m0)))) (B 2 (b pp9 pp9) (f E4 E4)))) (b (a (a (a (g (k bM JP) pG) JR) K0) (a K0 K0)) (a JX (a pqC pqC))))))) (D 15 pqR pqR)))) (N (U Ly))) (N (U ptX))
abbrev LU:=C 350 ptX (C 175 Ly Ly)
lemma qJG:M 1 2 2 0 2 0 0 1 321 0 0:=P rfl
lemma qJH:M 1 2 2 0 2 0 0 1 322 0 0:=P rfl
lemma qJI:M 1 2 2 0 2 0 0 1 323 0 0:=P rfl
lemma qJJ:M 1 2 2 0 2 0 0 1 324 0 0:=P rfl
lemma qJK:M 1 2 2 0 2 0 0 1 325 0 0:=P rfl
lemma qJL:M 1 2 2 0 2 0 0 1 326 0 0:=P rfl
lemma qJM:M 1 2 2 0 2 0 0 1 327 0 0:=P rfl
lemma qJN:M 1 2 2 0 2 0 0 1 328 0 0:=P rfl
lemma qJO:M 1 2 2 0 2 0 0 1 329 0 0:=P rfl
lemma qJP:M 1 2 2 0 2 0 0 1 330 0 0:=P rfl
lemma qJQ:M 1 2 2 0 2 0 0 1 331 0 0:=P rfl
lemma qJR:M 1 2 2 0 2 0 0 1 332 0 0:=P rfl
lemma qJS:M 1 2 2 0 2 0 0 1 333 0 0:=P rfl
lemma qJT:M 1 2 2 0 2 0 0 1 334 0 0:=P rfl
lemma qJU:M 1 2 2 0 2 0 0 1 335 0 0:=P rfl
lemma qJV:M 1 2 2 0 2 0 0 1 336 0 0:=P rfl
lemma qJW:M 1 2 2 0 2 0 0 1 337 0 0:=P rfl
lemma qJX:M 1 2 2 0 2 0 0 1 338 0 0:=P rfl
lemma qJY:M 1 2 2 0 2 0 0 1 339 0 0:=P rfl
lemma qJZ:M 1 2 2 0 2 0 0 1 340 0 0:=P rfl
lemma qJ0:M 1 2 2 0 2 0 0 1 341 0 0:=P rfl
lemma qJ1:M 1 2 2 0 2 0 0 1 342 0 0:=P rfl
lemma qJ2:M 1 2 2 0 2 0 0 1 343 0 0:=P rfl
lemma qJ3:M 1 2 2 0 2 0 0 1 344 0 0:=P rfl
lemma qJ4:M 1 2 2 0 2 0 0 1 345 0 0:=P rfl
lemma qJ5:M 1 2 2 0 2 0 0 1 346 0 0:=P rfl
lemma qJ6:M 1 2 2 0 2 0 0 1 347 0 0:=P rfl
lemma qJ7:M 1 2 2 0 2 0 0 1 348 0 0:=P rfl
lemma qJ8:M 1 2 2 0 2 0 0 1 349 0 0:=P rfl
lemma qJ9:M 1 2 2 0 2 0 0 1 350 0 0:=P rfl
lemma qKA:M 1 2 2 0 2 0 0 1 351 0 0:=P rfl
lemma qKB:M 1 2 2 0 2 0 0 1 352 0 0:=P rfl
lemma qKC:M 1 2 2 0 2 0 0 1 353 0 0:=P rfl
lemma qKD:M 1 2 2 0 2 0 0 1 354 0 0:=P rfl
lemma qKE:M 1 2 2 0 2 0 0 1 355 0 0:=P rfl
lemma qKF:M 1 2 2 0 2 0 0 1 356 0 0:=P rfl
lemma qKG:M 1 2 2 0 2 0 0 1 357 0 0:=P rfl
lemma qKJ:M 1 2 2 0 2 0 0 1 358 0 0:=P rfl
lemma qKK:M 1 2 2 0 2 0 0 1 359 0 0:=P rfl
lemma qKL:M 1 2 2 0 2 0 0 1 360 0 0:=P rfl
lemma qKM:M 1 2 2 0 2 0 0 1 361 0 0:=P rfl
lemma qKN:M 1 2 2 0 2 0 0 1 362 0 0:=P rfl
lemma qKO:M 1 2 2 0 2 0 0 1 363 0 0:=P rfl
lemma qKP:M 1 2 2 0 2 0 0 1 364 0 0:=P rfl
lemma qKQ:M 1 2 2 0 2 0 0 1 365 0 0:=P rfl
lemma qKR:M 1 2 2 0 2 0 0 1 366 0 0:=P rfl
lemma qKS:M 1 2 2 0 2 0 0 1 367 0 0:=P rfl
lemma qKT:M 1 2 2 0 2 0 0 1 368 0 0:=P rfl
lemma qKU:M 1 2 2 0 2 0 0 1 369 0 0:=P rfl
lemma qKV:M 1 2 2 0 2 0 0 1 370 0 0:=P rfl
lemma qKW:M 1 2 2 0 2 0 0 1 371 0 0:=P rfl
lemma qKX:M 1 2 2 0 2 0 0 1 372 0 0:=P rfl
lemma qKY:M 1 2 2 0 2 0 0 1 373 0 0:=P rfl
lemma qKZ:M 1 2 2 0 2 0 0 1 374 0 0:=P rfl
lemma qK0:M 1 2 2 0 2 0 0 1 375 0 0:=P rfl
lemma qK1:M 1 2 2 0 2 0 0 1 376 0 0:=P rfl
lemma qK2:M 1 2 2 0 2 0 0 1 377 0 0:=P rfl
lemma qK3:M 1 2 2 0 2 0 0 1 378 0 0:=P rfl
lemma qK4:M 1 2 2 0 2 0 0 1 379 0 0:=P rfl
lemma qK5:M 1 2 2 0 2 0 0 1 380 0 0:=P rfl
lemma qK6:M 1 2 2 0 2 0 0 1 381 0 0:=P rfl
lemma qK7:M 1 2 2 0 2 0 0 1 382 0 0:=P rfl
lemma qK8:M 1 2 2 0 2 0 0 1 383 0 0:=P rfl
lemma qK9:M 1 2 2 0 2 0 0 1 384 0 0:=P rfl
abbrev ptY:=mz 2 9 2
lemma qLA:M 1 2 2 0 2 0 0 1 385 0 0:=P rfl
lemma qLB:M 1 2 2 0 2 0 0 1 386 0 0:=P rfl
lemma qLC:M 1 2 2 0 2 0 0 1 387 0 0:=P rfl
lemma qLD:M 1 2 2 0 2 0 0 1 388 0 0:=P rfl
lemma qLE:M 1 2 2 0 2 0 0 1 389 0 0:=P rfl
abbrev AQ:=mz 2 5 2
lemma qLF:M 1 2 2 0 2 0 0 1 390 0 0:=P rfl
lemma qLG:M 1 2 2 0 2 0 0 1 391 0 0:=P rfl
abbrev AR:=mz 2 3 2
lemma qLH:M 1 3 3 0 4 0 1 1 392 0 0:=P rfl
lemma qLI:M 1 3 3 0 4 0 1 1 393 0 0:=P rfl
lemma qLJ:M 1 3 3 0 4 0 1 1 394 0 0:=P rfl
lemma qLK:M 1 3 3 0 4 0 1 1 395 0 0:=P rfl
lemma qLL:M 1 3 3 0 4 0 1 1 396 0 0:=P rfl
lemma qLM:M 1 3 3 0 4 1 0 1 397 0 0:=P rfl
lemma qLN:M 1 3 3 0 4 0 1 1 398 0 0:=P rfl
abbrev qLO:=h (z (i (h (h (h qJG (h qJH (h qJI qJJ))) (h (h qJK qJL) (h qJM (h qJN (h qJO (h qJP (h qJQ (h qJR (h qJS (h qJT qJU)))))))))) (h (h qJV (h qJW (h qJX (h qJY (h qJZ (h qJ0 (h qJ1 qJ2))))))) (h (h qJ3 (h qJ4 (h qJ5 qJ6))) (h (h qJ7 qJ8) (h qJ9 (h qKA (h qKB (h qKC (h qKD (h qKE (h qKF qKG))))))))))) (N (U (V (U (mz 2 37 2)))))) (N (U (V (my 3 37 37))))) (h (z (i (h (h qKJ (h qKK (h qKL (h qKM (h qKN qKO))))) (h (h qKP (h qKQ qKR)) (h qKS (h qKT (h qKU (h qKV (h qKW (h qKX (h qKY (h qKZ qK0)))))))))) (N (U (V (U FW))))) (N (U (V Yg)))) (h (z (i (h qK1 (h qK2 (h qK3 (h qK4 (h qK5 (h qK6 (h qK7 (h qK8 qK9)))))))) (N (U (V (U ptY))))) (N (U (V Fi)))) (h (z (i (h qLA (h qLB (h qLC (h qLD qLE)))) (N (U (V (U AQ))))) (N (U (V oV)))) (h (z (i (h qLF qLG) (N (U (V (U cQ))))) (N (U AR))) (h qLH (h qLI (h qLJ (h qLK (h qLL (h qLM qLN))))))))))
lemma qLP:M 1 2 2 0 2 0 0 1 399 0 0:=P rfl
lemma qLQ:M 1 2 2 0 2 0 0 1 400 0 0:=P rfl
lemma qLR:M 1 2 2 0 2 0 0 1 401 0 0:=P rfl
lemma qLS:M 1 2 2 0 2 0 0 1 402 0 0:=P rfl
lemma qLT:M 1 2 2 0 2 0 0 1 403 0 0:=P rfl
lemma qLU:M 1 2 2 0 2 0 0 1 404 0 0:=P rfl
lemma qLV:M 1 2 2 0 2 0 0 1 405 0 0:=P rfl
lemma qLW:M 1 2 2 0 2 0 0 1 406 0 0:=P rfl
lemma qLX:M 1 2 2 0 2 0 0 1 407 0 0:=P rfl
lemma qLY:M 1 2 2 0 2 0 0 1 408 0 0:=P rfl
lemma qLZ:M 1 2 2 0 2 0 0 1 409 0 0:=P rfl
lemma qL0:M 1 2 2 0 2 0 0 1 410 0 0:=P rfl
lemma qL1:M 1 2 2 0 2 0 0 1 411 0 0:=P rfl
lemma qL2:M 1 2 2 0 2 0 0 1 412 0 0:=P rfl
lemma qL3:M 1 2 2 0 2 0 0 1 413 0 0:=P rfl
lemma qL4:M 1 2 2 0 2 0 0 1 414 0 0:=P rfl
lemma qL5:M 1 2 2 0 2 0 0 1 415 0 0:=P rfl
lemma qL6:M 1 2 2 0 2 0 0 1 416 0 0:=P rfl
lemma qL7:M 1 2 2 0 2 0 0 1 417 0 0:=P rfl
lemma qL8:M 1 2 2 0 2 0 0 1 418 0 0:=P rfl
lemma qL9:M 1 2 2 0 2 0 0 1 419 0 0:=P rfl
lemma qMA:M 1 2 2 0 2 0 0 1 420 0 0:=P rfl
lemma qMB:M 1 2 2 0 2 0 0 1 421 0 0:=P rfl
lemma qMC:M 1 2 2 0 2 0 0 1 422 0 0:=P rfl
lemma qMD:M 1 2 2 0 2 0 0 1 423 0 0:=P rfl
lemma qME:M 1 2 2 0 2 0 0 1 424 0 0:=P rfl
lemma qMF:M 1 2 2 0 2 0 0 1 425 0 0:=P rfl
lemma qMG:M 1 2 2 0 2 0 0 1 426 0 0:=P rfl
lemma qMH:M 1 2 2 0 2 0 0 1 427 0 0:=P rfl
lemma qMI:M 1 2 2 0 2 0 0 1 428 0 0:=P rfl
lemma qMJ:M 1 2 2 0 2 0 0 1 429 0 0:=P rfl
lemma qMK:M 1 2 2 0 2 0 0 1 430 0 0:=P rfl
lemma qML:M 1 2 2 0 2 0 0 1 431 0 0:=P rfl
lemma qMM:M 1 2 2 0 2 0 0 1 432 0 0:=P rfl
lemma qMN:M 1 2 2 0 2 0 0 1 433 0 0:=P rfl
lemma qMO:M 1 2 2 0 2 0 0 1 434 0 0:=P rfl
lemma qMP:M 1 2 2 0 2 0 0 1 435 0 0:=P rfl
lemma qMQ:M 1 2 2 0 2 0 0 1 436 0 0:=P rfl
abbrev LV:=mz 2 38 2
abbrev ptZ:=my 3 38 38
lemma qMR:M 1 2 2 0 2 0 0 1 437 0 0:=P rfl
lemma qMS:M 1 2 2 0 2 0 0 1 438 0 0:=P rfl
lemma qMT:M 1 2 2 0 2 0 0 1 439 0 0:=P rfl
lemma qMU:M 1 2 2 0 2 0 0 1 440 0 0:=P rfl
lemma qMV:M 1 2 2 0 2 0 0 1 441 0 0:=P rfl
lemma qMW:M 1 2 2 0 2 0 0 1 442 0 0:=P rfl
lemma qMX:M 1 2 2 0 2 0 0 1 443 0 0:=P rfl
lemma qMY:M 1 2 2 0 2 0 0 1 444 0 0:=P rfl
lemma qMZ:M 1 2 2 0 2 0 0 1 445 0 0:=P rfl
lemma qM0:M 1 2 2 0 2 0 0 1 446 0 0:=P rfl
lemma qM1:M 1 2 2 0 2 0 0 1 447 0 0:=P rfl
lemma qM2:M 1 2 2 0 2 0 0 1 448 0 0:=P rfl
lemma qM3:M 1 2 2 0 2 0 0 1 449 0 0:=P rfl
lemma qM4:M 1 2 2 0 2 0 0 1 450 0 0:=P rfl
lemma qM5:M 1 2 2 0 2 0 0 1 451 0 0:=P rfl
lemma qM6:M 1 2 2 0 2 0 0 1 452 0 0:=P rfl
lemma qM7:M 1 2 2 0 2 0 0 1 453 0 0:=P rfl
lemma qM8:M 1 2 2 0 2 0 0 1 454 0 0:=P rfl
lemma qM9:M 1 2 2 0 2 0 0 1 455 0 0:=P rfl
abbrev LW:=mz 2 19 2
abbrev AS:=my 3 19 19
lemma qNA:M 1 2 2 0 2 0 0 1 456 0 0:=P rfl
lemma qNB:M 1 2 2 0 2 0 0 1 457 0 0:=P rfl
lemma qNC:M 1 2 2 0 2 0 0 1 458 0 0:=P rfl
lemma qND:M 1 2 2 0 2 0 0 1 459 0 0:=P rfl
lemma qNE:M 1 2 2 0 2 0 0 1 460 0 0:=P rfl
lemma qNF:M 1 2 2 0 2 0 0 1 461 0 0:=P rfl
lemma qNG:M 1 2 2 0 2 0 0 1 462 0 0:=P rfl
lemma qNH:M 1 2 2 0 2 0 0 1 463 0 0:=P rfl
lemma qNI:M 1 2 2 0 2 0 0 1 464 0 0:=P rfl
lemma qNJ:M 1 2 2 0 2 0 0 1 465 0 0:=P rfl
lemma qNK:M 1 2 2 0 2 0 0 1 466 0 0:=P rfl
lemma qNL:M 1 2 2 0 2 0 0 1 467 0 0:=P rfl
lemma qNM:M 1 2 2 0 2 0 0 1 468 0 0:=P rfl
lemma qNN:M 1 2 2 0 2 0 0 1 469 0 0:=P rfl
lemma qNO:M 1 2 2 0 2 0 0 1 470 0 0:=P rfl
lemma qNP:M 1 2 2 0 2 0 0 1 471 0 0:=P rfl
lemma qNQ:M 1 2 2 0 2 0 0 1 472 0 0:=P rfl
lemma qNR:M 1 3 3 0 4 0 1 1 473 0 0:=P rfl
lemma qNS:M 1 3 3 0 4 0 1 1 474 0 0:=P rfl
lemma qNT:M 1 3 3 0 4 0 1 1 475 0 0:=P rfl
lemma qNU:M 1 3 3 0 4 0 1 1 476 0 0:=P rfl
lemma qNV:M 1 3 3 0 4 0 1 1 477 0 0:=P rfl
lemma qNW:M 1 3 3 0 4 1 0 1 478 0 0:=P rfl
lemma qNX:M 1 3 3 0 4 0 1 1 479 0 0:=P rfl
abbrev qNY:=h (z (i (h (h (h qLP (h qLQ (h qLR (h qLS qLT)))) (h (h qLU qLV) (h qLW (h qLX (h qLY (h qLZ (h qL0 (h qL1 (h qL2 (h qL3 qL4)))))))))) (h (h qL5 (h qL6 (h qL7 (h qL8 (h qL9 (h qMA (h qMB qMC))))))) (h (h qMD (h qME (h qMF qMG))) (h (h qMH qMI) (h qMJ (h qMK (h qML (h qMM (h qMN (h qMO (h qMP qMQ))))))))))) (N (U (V (U LV))))) (N (U (V ptZ)))) (h (z (i (h (h qMR (h qMS (h qMT (h qMU (h qMV qMW))))) (h (h qMX (h qMY qMZ)) (h (h qM0 qM1) (h qM2 (h qM3 (h qM4 (h qM5 (h qM6 (h qM7 (h qM8 qM9)))))))))) (N (U (V (U LW))))) (N (U (V AS)))) (h (z (i (h (h qNA qNB) (h qNC (h qND (h qNE (h qNF (h qNG (h qNH (h qNI qNJ)))))))) (N (U (V (U wN))))) (N (U (V Fk)))) (h (z (i (h qNK (h qNL (h qNM (h qNN qNO)))) (N (U (V (U AQ))))) (N (U (V oV)))) (h (z (i (h qNP qNQ) (N (U (V (U cQ))))) (N (U AR))) (h qNR (h qNS (h qNT (h qNU (h qNV (h qNW qNX))))))))))
lemma qNZ:M 1 2 2 0 2 0 0 1 480 0 0:=P rfl
lemma qN0:M 1 2 2 0 2 0 0 1 481 0 0:=P rfl
lemma qN1:M 1 2 2 0 2 0 0 1 482 0 0:=P rfl
lemma qN2:M 1 2 2 0 2 0 0 1 483 0 0:=P rfl
lemma qN3:M 1 2 2 0 2 0 0 1 484 0 0:=P rfl
lemma qN4:M 1 2 2 0 2 0 0 1 485 0 0:=P rfl
lemma qN5:M 1 2 2 0 2 0 0 1 486 0 0:=P rfl
lemma qN6:M 1 2 2 0 2 0 0 1 487 0 0:=P rfl
lemma qN7:M 1 2 2 0 2 0 0 1 488 0 0:=P rfl
lemma qN8:M 1 2 2 0 2 0 0 1 489 0 0:=P rfl
lemma qN9:M 1 2 2 0 2 0 0 1 490 0 0:=P rfl
lemma qOA:M 1 2 2 0 2 0 0 1 491 0 0:=P rfl
lemma qOB:M 1 2 2 0 2 0 0 1 492 0 0:=P rfl
lemma qOC:M 1 2 2 0 2 0 0 1 493 0 0:=P rfl
lemma qOD:M 1 2 2 0 2 0 0 1 494 0 0:=P rfl
lemma qOE:M 1 2 2 0 2 0 0 1 495 0 0:=P rfl
lemma qOF:M 1 2 2 0 2 0 0 1 496 0 0:=P rfl
lemma qOG:M 1 2 2 0 2 0 0 1 497 0 0:=P rfl
lemma qOH:M 1 2 2 0 2 0 0 1 498 0 0:=P rfl
lemma qOI:M 1 2 2 0 2 0 0 1 499 0 0:=P rfl
lemma qOJ:M 1 2 2 0 2 0 0 1 500 0 0:=P rfl
lemma qOK:M 1 2 2 0 2 0 0 1 501 0 0:=P rfl
lemma qOL:M 1 2 2 0 2 0 0 1 502 0 0:=P rfl
lemma qOM:M 1 2 2 0 2 0 0 1 503 0 0:=P rfl
lemma qON:M 1 2 2 0 2 0 0 1 504 0 0:=P rfl
lemma qOO:M 1 2 2 0 2 0 0 1 505 0 0:=P rfl
lemma qOP:M 1 2 2 0 2 0 0 1 506 0 0:=P rfl
lemma qOQ:M 1 2 2 0 2 0 0 1 507 0 0:=P rfl
lemma qOR:M 1 2 2 0 2 0 0 1 508 0 0:=P rfl
lemma qOS:M 1 2 2 0 2 0 0 1 509 0 0:=P rfl
lemma qOT:M 1 2 2 0 2 0 0 1 510 0 0:=P rfl
lemma qOU:M 1 2 2 0 2 0 0 1 511 0 0:=P rfl
lemma qOV:M 1 2 2 0 2 0 0 1 512 0 0:=P rfl
lemma qOW:M 1 2 2 0 2 0 0 1 513 0 0:=P rfl
lemma qOX:M 1 2 2 0 2 0 0 1 514 0 0:=P rfl
lemma qOY:M 1 2 2 0 2 0 0 1 515 0 0:=P rfl
lemma qOZ:M 1 2 2 0 2 0 0 1 516 0 0:=P rfl
lemma qO0:M 1 2 2 0 2 0 0 1 517 0 0:=P rfl
lemma qO1:M 1 2 2 0 2 0 0 1 518 0 0:=P rfl
lemma qO2:M 1 2 2 0 2 0 0 1 519 0 0:=P rfl
lemma qO3:M 1 2 2 0 2 0 0 1 520 0 0:=P rfl
lemma qO4:M 1 2 2 0 2 0 0 1 521 0 0:=P rfl
lemma qO5:M 1 2 2 0 2 0 0 1 522 0 0:=P rfl
lemma qO6:M 1 2 2 0 2 0 0 1 523 0 0:=P rfl
lemma qO7:M 1 2 2 0 2 0 0 1 524 0 0:=P rfl
lemma qO8:M 1 2 2 0 2 0 0 1 525 0 0:=P rfl
lemma qO9:M 1 2 2 0 2 0 0 1 526 0 0:=P rfl
lemma qPA:M 1 2 2 0 2 0 0 1 527 0 0:=P rfl
lemma qPB:M 1 2 2 0 2 0 0 1 528 0 0:=P rfl
lemma qPC:M 1 2 2 0 2 0 0 1 529 0 0:=P rfl
lemma qPD:M 1 2 2 0 2 0 0 1 530 0 0:=P rfl
lemma qPE:M 1 2 2 0 2 0 0 1 531 0 0:=P rfl
lemma qPF:M 1 2 2 0 2 0 0 1 532 0 0:=P rfl
lemma qPG:M 1 2 2 0 2 0 0 1 533 0 0:=P rfl
lemma qPH:M 1 2 2 0 2 0 0 1 534 0 0:=P rfl
lemma qPI:M 1 2 2 0 2 0 0 1 535 0 0:=P rfl
lemma qPJ:M 1 2 2 0 2 0 0 1 536 0 0:=P rfl
lemma qPK:M 1 2 2 0 2 0 0 1 537 0 0:=P rfl
lemma qPL:M 1 2 2 0 2 0 0 1 538 0 0:=P rfl
lemma qPM:M 1 2 2 0 2 0 0 1 539 0 0:=P rfl
lemma qPN:M 1 2 2 0 2 0 0 1 540 0 0:=P rfl
lemma qPO:M 1 2 2 0 2 0 0 1 541 0 0:=P rfl
lemma qPP:M 1 2 2 0 2 0 0 1 542 0 0:=P rfl
lemma qPQ:M 1 2 2 0 2 0 0 1 543 0 0:=P rfl
lemma qPR:M 1 2 2 0 2 0 0 1 544 0 0:=P rfl
lemma qPS:M 1 2 2 0 2 0 0 1 545 0 0:=P rfl
lemma qPT:M 1 2 2 0 2 0 0 1 546 0 0:=P rfl
lemma qPU:M 1 2 2 0 2 0 0 1 547 0 0:=P rfl
lemma qPV:M 1 2 2 0 2 0 0 1 548 0 0:=P rfl
lemma qPW:M 1 2 2 0 2 0 0 1 549 0 0:=P rfl
lemma qPX:M 1 2 2 0 2 0 0 1 550 0 0:=P rfl
lemma qPY:M 1 2 2 0 2 0 0 1 551 0 0:=P rfl
lemma qPZ:M 1 2 2 0 2 0 0 1 552 0 0:=P rfl
lemma qP0:M 1 3 3 0 4 0 1 1 553 0 0:=P rfl
lemma qP1:M 1 3 3 0 4 0 1 1 554 0 0:=P rfl
lemma qP2:M 1 3 3 0 4 0 1 1 555 0 0:=P rfl
lemma qP3:M 1 3 3 0 4 0 1 1 556 0 0:=P rfl
lemma qP4:M 1 3 3 0 4 0 1 1 557 0 0:=P rfl
lemma qP5:M 1 3 3 0 4 1 0 1 558 0 0:=P rfl
lemma qP6:M 1 3 3 0 4 0 1 1 559 0 0:=P rfl
abbrev qP7:=h (z (i (h (h (h qNZ (h qN0 (h qN1 (h qN2 qN3)))) (h (h qN4 qN5) (h qN6 (h qN7 (h qN8 (h qN9 (h qOA (h qOB (h qOC (h qOD qOE)))))))))) (h (h qOF (h qOG (h qOH (h qOI (h qOJ (h qOK (h qOL qOM))))))) (h (h qON (h qOO (h qOP qOQ))) (h (h qOR qOS) (h qOT (h qOU (h qOV (h qOW (h qOX (h qOY (h qOZ qO0))))))))))) (N (U (V (U LV))))) (N (U (V ptZ)))) (h (z (i (h (h qO1 (h qO2 (h qO3 (h qO4 (h qO5 qO6))))) (h (h qO7 (h qO8 qO9)) (h (h qPA qPB) (h qPC (h qPD (h qPE (h qPF (h qPG (h qPH (h qPI qPJ)))))))))) (N (U (V (U LW))))) (N (U (V AS)))) (h (z (i (h qPK (h qPL (h qPM (h qPN (h qPO (h qPP (h qPQ (h qPR qPS)))))))) (N (U (V (U ptY))))) (N (U (V Fi)))) (h (z (i (h qPT (h qPU (h qPV (h qPW qPX)))) (N (U (V (U AQ))))) (N (U (V oV)))) (h (z (i (h qPY qPZ) (N (U (V (U cQ))))) (N (U AR))) (h qP0 (h qP1 (h qP2 (h qP3 (h qP4 (h qP5 qP6))))))))))
lemma qP8:M 1 2 2 0 2 0 0 1 560 0 0:=P rfl
lemma qP9:M 1 2 2 0 2 0 0 1 561 0 0:=P rfl
lemma qQA:M 1 2 2 0 2 0 0 1 562 0 0:=P rfl
lemma qQB:M 1 2 2 0 2 0 0 1 563 0 0:=P rfl
lemma qQC:M 1 2 2 0 2 0 0 1 564 0 0:=P rfl
lemma qQD:M 1 2 2 0 2 0 0 1 565 0 0:=P rfl
lemma qQE:M 1 2 2 0 2 0 0 1 566 0 0:=P rfl
lemma qQF:M 1 2 2 0 2 0 0 1 567 0 0:=P rfl
lemma qQG:M 1 2 2 0 2 0 0 1 568 0 0:=P rfl
lemma qQH:M 1 2 2 0 2 0 0 1 569 0 0:=P rfl
lemma qQI:M 1 2 2 0 2 0 0 1 570 0 0:=P rfl
lemma qQJ:M 1 2 2 0 2 0 0 1 571 0 0:=P rfl
lemma qQK:M 1 2 2 0 2 0 0 1 572 0 0:=P rfl
lemma qQL:M 1 2 2 0 2 0 0 1 573 0 0:=P rfl
lemma qQM:M 1 2 2 0 2 0 0 1 574 0 0:=P rfl
lemma qQN:M 1 2 2 0 2 0 0 1 575 0 0:=P rfl
lemma qQO:M 1 2 2 0 2 0 0 1 576 0 0:=P rfl
lemma qQP:M 1 2 2 0 2 0 0 1 577 0 0:=P rfl
lemma qQQ:M 1 2 2 0 2 0 0 1 578 0 0:=P rfl
lemma qQR:M 1 2 2 0 2 0 0 1 579 0 0:=P rfl
lemma qQS:M 1 2 2 0 2 0 0 1 580 0 0:=P rfl
lemma qQT:M 1 2 2 0 2 0 0 1 581 0 0:=P rfl
lemma qQU:M 1 2 2 0 2 0 0 1 582 0 0:=P rfl
lemma qQV:M 1 2 2 0 2 0 0 1 583 0 0:=P rfl
lemma qQW:M 1 2 2 0 2 0 0 1 584 0 0:=P rfl
lemma qQX:M 1 2 2 0 2 0 0 1 585 0 0:=P rfl
lemma qQY:M 1 2 2 0 2 0 0 1 586 0 0:=P rfl
lemma qQZ:M 1 2 2 0 2 0 0 1 587 0 0:=P rfl
lemma qQ0:M 1 2 2 0 2 0 0 1 588 0 0:=P rfl
lemma qQ1:M 1 2 2 0 2 0 0 1 589 0 0:=P rfl
lemma qQ2:M 1 2 2 0 2 0 0 1 590 0 0:=P rfl
lemma qQ3:M 1 2 2 0 2 0 0 1 591 0 0:=P rfl
lemma qQ4:M 1 2 2 0 2 0 0 1 592 0 0:=P rfl
lemma qQ5:M 1 2 2 0 2 0 0 1 593 0 0:=P rfl
lemma qQ6:M 1 2 2 0 2 0 0 1 594 0 0:=P rfl
lemma qQ7:M 1 2 2 0 2 0 0 1 595 0 0:=P rfl
lemma qQ8:M 1 2 2 0 2 0 0 1 596 0 0:=P rfl
lemma qQ9:M 1 2 2 0 2 0 0 1 597 0 0:=P rfl
lemma qRA:M 1 2 2 0 2 0 0 1 598 0 0:=P rfl
abbrev qRD:=z (i (h (h (h qP8 (h qP9 (h qQA (h qQB qQC)))) (h (h qQD qQE) (h qQF (h qQG (h qQH (h qQI (h qQJ (h qQK (h qQL (h qQM qQN)))))))))) (h (h qQO (h qQP (h qQQ (h qQR (h qQS (h qQT (h qQU qQV))))))) (h (h qQW (h qQX (h qQY qQZ))) (h (h qQ0 qQ1) (h qQ2 (h qQ3 (h qQ4 (h qQ5 (h qQ6 (h qQ7 (h qQ8 (h qQ9 qRA)))))))))))) (N (U (V (U (mz 2 39 2)))))) (N (U (V (my 3 39 39))))
lemma qRE:M 1 2 2 0 2 0 0 1 599 0 0:=P rfl
lemma qRF:M 1 2 2 0 2 0 0 1 600 0 0:=P rfl
lemma qRG:M 1 2 2 0 2 0 0 1 601 0 0:=P rfl
lemma qRH:M 1 2 2 0 2 0 0 1 602 0 0:=P rfl
lemma qRI:M 1 2 2 0 2 0 0 1 603 0 0:=P rfl
lemma qRJ:M 1 2 2 0 2 0 0 1 604 0 0:=P rfl
lemma qRK:M 1 2 2 0 2 0 0 1 605 0 0:=P rfl
lemma qRL:M 1 2 2 0 2 0 0 1 606 0 0:=P rfl
lemma qRM:M 1 2 2 0 2 0 0 1 607 0 0:=P rfl
lemma qRN:M 1 2 2 0 2 0 0 1 608 0 0:=P rfl
lemma qRO:M 1 2 2 0 2 0 0 1 609 0 0:=P rfl
lemma qRP:M 1 2 2 0 2 0 0 1 610 0 0:=P rfl
lemma qRQ:M 1 2 2 0 2 0 0 1 611 0 0:=P rfl
lemma qRR:M 1 2 2 0 2 0 0 1 612 0 0:=P rfl
lemma qRS:M 1 2 2 0 2 0 0 1 613 0 0:=P rfl
lemma qRT:M 1 2 2 0 2 0 0 1 614 0 0:=P rfl
lemma qRU:M 1 2 2 0 2 0 0 1 615 0 0:=P rfl
lemma qRV:M 1 2 2 0 2 0 0 1 616 0 0:=P rfl
lemma qRW:M 1 2 2 0 2 0 0 1 617 0 0:=P rfl
lemma qRX:M 1 2 2 0 2 0 0 1 618 0 0:=P rfl
lemma qRY:M 1 2 2 0 2 0 0 1 619 0 0:=P rfl
lemma qRZ:M 1 2 2 0 2 0 0 1 620 0 0:=P rfl
lemma qR0:M 1 2 2 0 2 0 0 1 621 0 0:=P rfl
lemma qR1:M 1 2 2 0 2 0 0 1 622 0 0:=P rfl
lemma qR2:M 1 2 2 0 2 0 0 1 623 0 0:=P rfl
lemma qR3:M 1 2 2 0 2 0 0 1 624 0 0:=P rfl
lemma qR4:M 1 2 2 0 2 0 0 1 625 0 0:=P rfl
lemma qR5:M 1 2 2 0 2 0 0 1 626 0 0:=P rfl
lemma qR6:M 1 2 2 0 2 0 0 1 627 0 0:=P rfl
lemma qR7:M 1 2 2 0 2 0 0 1 628 0 0:=P rfl
lemma qR8:M 1 2 2 0 2 0 0 1 629 0 0:=P rfl
lemma qR9:M 1 2 2 0 2 0 0 1 630 0 0:=P rfl
lemma qSA:M 1 2 2 0 2 0 0 1 631 0 0:=P rfl
lemma qSB:M 1 2 2 0 2 0 0 1 632 0 0:=P rfl
lemma qSC:M 1 2 2 0 2 0 0 1 633 0 0:=P rfl
lemma qSD:M 1 2 2 0 2 0 0 1 634 0 0:=P rfl
lemma qSE:M 1 3 3 0 4 0 1 1 635 0 0:=P rfl
lemma qSF:M 1 3 3 0 4 0 1 1 636 0 0:=P rfl
lemma qSG:M 1 3 3 0 4 0 1 1 637 0 0:=P rfl
lemma qSH:M 1 3 3 0 4 0 1 1 638 0 0:=P rfl
lemma qSI:M 1 3 3 0 4 0 1 1 639 0 0:=P rfl
lemma qSJ:M 1 3 3 0 4 1 0 1 640 0 0:=P rfl
lemma qSK:M 1 3 3 0 4 0 1 1 641 0 0:=P rfl
abbrev qSL:=h qRD (h (z (i (h (h qRE (h qRF (h qRG (h qRH (h qRI qRJ))))) (h (h qRK (h qRL qRM)) (h (h qRN qRO) (h qRP (h qRQ (h qRR (h qRS (h qRT (h qRU (h qRV qRW)))))))))) (N (U (V (U LW))))) (N (U (V AS)))) (h (z (i (h (h qRX qRY) (h qRZ (h qR0 (h qR1 (h qR2 (h qR3 (h qR4 (h qR5 qR6)))))))) (N (U (V (U wN))))) (N (U (V Fk)))) (h (z (i (h qR7 (h qR8 (h qR9 (h qSA qSB)))) (N (U (V (U AQ))))) (N (U (V oV)))) (h (z (i (h qSC qSD) (N (U (V (U cQ))))) (N (U AR))) (h qSE (h qSF (h qSG (h qSH (h qSI (h qSJ qSK))))))))))
abbrev pt0:=S 0 Fr bL
abbrev LX:=a pt0 a4
abbrev LY:=S 0 LX aJ
abbrev m9:=a a7 a7
abbrev AT:=a a1 a1
abbrev AU:=a b8 b8
abbrev pt1:=T 0 aJ AU
abbrev pt2:=a pt1 pt1
abbrev pt3:=a pt2 pt2
abbrev pt4:=a AU AU
abbrev AV:=a pt4 pt4
abbrev g5:=T 1 aJ i9
abbrev pt5:=f AV (f a1 g5)
abbrev nA:=Z 6 0 0 (U (V (U cX))) gN
abbrev nB:=mz 3 21 2
abbrev pt6:=b nB nB
abbrev nC:=c nB pt6
abbrev AW:=a (a nA (a gN gN)) nC
abbrev pt7:=a AW AW
abbrev LZ:=mz 3 161 2
abbrev pt8:=b LZ LZ
abbrev L0:=a (a m6 a5) aP
abbrev L1:=mz 3 40 2
abbrev L2:=b L1 L1
abbrev L3:=c L0 L2
abbrev L4:=a vJ (a o2 o2)
abbrev L5:=a L3 (a L4 L4)
abbrev sT:=a aA a5
abbrev L6:=a bJ bJ
abbrev pt9:=a L6 L6
abbrev puA:=a pt9 pt9
abbrev jG:=a sT sT
abbrev L7:=a lK f6
abbrev puB:=f aA L7
abbrev puC:=m (f L5 L5) (D 2 pt8 (f (a (a i1 sT) puA) (f jG (f aP puB))))
abbrev L8:=mz 3 160 2
abbrev sU:=S 0 qC aJ
abbrev puD:=a sU m9
abbrev L9:=a puD AT
abbrev Ma:=a q0 q0
abbrev Mb:=a Ma Ma
abbrev sV:=a Mb Mb
abbrev puE:=a sV sV
abbrev puF:=a Jm Jm
abbrev nD:=a l3 l3
abbrev nE:=a nD nD
abbrev puG:=S 0 mI dZ
abbrev puH:=a (a puG l3) nD
abbrev puI:=a LY a1
abbrev Mc:=f a7 i9
abbrev puJ:=d AW AW
abbrev Md:=mz 3 41 2
abbrev puK:=c Md (b Md Md)
abbrev AX:=e (W (my 2 81 53) (f puI (f a1 Mc))) (a puJ (d puK puK))
abbrev puL:=j (d (D 2 L8 (W (my 2 160 106) (f L9 L9))) (a puE puE)) (m (e (a (E 1 (my 2 40 28) puD) (a puF puF)) (a (d nE nE) (d puH puH))) AX)
abbrev puM:=a aP sT
abbrev puN:=a dB dB
abbrev puO:=a puN puN
abbrev puP:=f aA (a gO f6)
abbrev puQ:=f (a (a L0 jG) (a puM puM)) (f (a puO puO) (f puA (f sT puP)))
abbrev Me:=a a3 ppA
abbrev g6:=a aA Me
abbrev AY:=c g6 pt6
abbrev puR:=a L4 AY
abbrev Mf:=a (c sQ (a (a dH a5) aP)) puR
abbrev puS:=s (D 2 puQ puQ) (f (a Mf Mf) (f Mf (a L3 puR)))
abbrev puT:=a q1 a5
abbrev puU:=a aP Jx
abbrev puV:=a (a i1 aP) jG
abbrev puW:=b L8 L8
abbrev Mg:=b Wh cY
abbrev puX:=g Mg Mg
abbrev sW:=a puX puX
abbrev Mh:=a sW sW
abbrev puY:=a Mh Mh
abbrev nF:=b kQ dX
abbrev puZ:=m L5 (f L3 (a (f m0 (a (n JD nF) o2)) AY))
abbrev pu0:=e eQ rU
abbrev pu1:=o pu0 (g rU rU)
abbrev pu2:=a pu1 pu1
abbrev pu3:=mz 9 81 9
abbrev sX:=b lQ dR
abbrev pu4:=g sX sX
abbrev AZ:=a pu4 pu4
abbrev A0:=a AZ AZ
abbrev A1:=d A0 A0
abbrev pu5:=c L2 L2
abbrev pu6:=a aP (a dB a5)
abbrev pu7:=c pu6 pu6
abbrev pu8:=d pu7 pu7
abbrev pu9:=d pu8 pu8
abbrev Mi:=b pj2 pj3
abbrev pvA:=k pu9 (d (e (f m7 i1) puJ) (a (o (e h0 rU) Mi) (a Mi Mi)))
abbrev pvB:=my 3 33 14
abbrev pvC:=a mZ gW
abbrev pvD:=j kC pI
abbrev pvE:=j bG pvD
abbrev jH:=d d5 d5
abbrev pvF:=b (my 10 33 30) jH
abbrev sY:=d jH jH
abbrev pvG:=b (my 20 33 30) sY
abbrev pvH:=j (j (k A1 (k (d pu5 pu5) (k nE (e (w (my 3 40 26) (f m7 HJ)) nE)))) pvA) (a (g (d (d (p pvB (p pvB (j pvC (l prK pvE)))) Lm) pvF) pvG) (b (mz 33 40 30) (g sY sY)))
abbrev pvI:=a A0 A0
abbrev pvJ:=mz 3 80 2
abbrev pvK:=b pvJ pvJ
abbrev pvL:=c pvK pvK
abbrev pvM:=mz 3 20 2
abbrev pvN:=D 2 pvM m7
abbrev pvO:=m pvN pvN
abbrev A2:=c nB g6
abbrev pvP:=a nE nE
abbrev pvQ:=o bE y3
abbrev Mj:=b (my 5 9 8) pvQ
abbrev A3:=g Mj Mj
abbrev A4:=a A3 A3
abbrev pvR:=a A4 A4
abbrev pvS:=q A1 (d (d (D 2 L1 (W (my 2 40 26) (f sU sU))) sV) pvR)
abbrev Mk:=d AI AI
abbrev pvT:=e hO Mk
abbrev jI:=mz 2 41 1
abbrev cP:=a GF fC
abbrev pvU:=a LL cP
abbrev pvV:=q (q AX AX) (d AX (a (e (my 3 40 27) (a (o pbI pvT) (e g6 (d nC nC)))) (b (mz 9 41 8) (e jI (e jI (e jI (e jI (e jI (e jI (e jI pvU))))))))))
abbrev pvW:=F 4 (d (d (e L0 sV) pvR) A1) (C 4 A1 (d (d pvO sV) Mh))
abbrev A5:=t hJ c5
abbrev Ml:=b (my 5 9 7) xW
abbrev Mm:=g Ml Ml
abbrev pvX:=m pvF (m (d sO sO) (g (d (f A5 A5) Ma) Mm))
abbrev pvY:=q pvX pvX
abbrev Mn:=E 1 (my 2 20 13) sU
abbrev pvZ:=b (my 5 17 16) wL
abbrev pv0:=d pvZ pvZ
abbrev Mo:=y pvW (s pvY (a (g (d (e Mn Mb) A4) (g pv0 pv0)) pvG))
abbrev Mp:=C 10 Mo Mo
abbrev pv1:=my 10 32 31
abbrev A6:=o (e bW f8) (X 0 0 0 qZ (V qZ))
abbrev A7:=my 3 15 5
abbrev A8:=mz 3 15 1
abbrev Mq:=b A8 A8
abbrev A9:=c A8 Mq
abbrev Mr:=a vT kE
abbrev pv2:=f (e (b A7 A7) A9) (a (e (mr 3 7) (c Mr Mr)) (b (my 5 10 8) d1))
abbrev Ba:=b (mz 13 21 13) (my 13 21 21)
abbrev aT:=e bA cP
abbrev sZ:=e bA aT
abbrev jJ:=e bA sZ
abbrev Ms:=e bA jJ
abbrev Mt:=e eR (e eR Ws)
abbrev Bb:=a bM I9
abbrev Bc:=my 5 33 29
abbrev pv3:=a mM mM
abbrev nG:=a pv3 mU
abbrev pv4:=b Bc nG
abbrev pv5:=d (a (b HQ Mt) (e mL (b (mz 4 18 3) (d Bb Bb)))) pv4
abbrev s0:=my 3 21 14
abbrev pv6:=e s0 nC
abbrev pv7:=d pv6 pv6
abbrev Mu:=d pv7 pv7
abbrev pv8:=e bA Ms
abbrev Mv:=e bA pv8
abbrev s1:=b (mz 8 21 7) Mv
abbrev Bd:=j b5 zB
abbrev nH:=j aA Bd
abbrev pv9:=mz 7 21 7
abbrev Mw:=k s1 (e nH (b pv9 (b pv9 (my 7 21 21))))
abbrev s2:=c fR fR
abbrev pwA:=a (f (d KU KU) (d (a (n pL s2) (c eQ eQ)) (d Ax Ax))) (d AH AH)
abbrev pwB:=d jJ (d qN Mv)
abbrev pwC:=e bA Mv
abbrev pwD:=b (my 21 33 29) (g pwB (d pwC pwC))
abbrev Mx:=d AZ AZ
abbrev pwE:=F 2 Mx (d (e m7 (d nD nD)) A4)
abbrev pwF:=b (my 5 16 13) kL
abbrev pwG:=d pwF pwF
abbrev pwH:=t pvM Mn
abbrev Be:=a gJ gJ
abbrev pwI:=b pnF mR
abbrev pwJ:=d pwI pwI
abbrev My:=y pvW (s (m pwE pwE) (a (F 1 (g pwG pwG) (d (d pwH (a Be Be)) (a Mm Mm))) (d pwJ pwJ)))
abbrev Mz:=e bQ g0
abbrev pwK:=e bQ Mz
abbrev pwL:=e bQ pwK
abbrev Bf:=e bY jA
abbrev Bg:=e bY Bf
abbrev MA:=e bY (e bY (e bY Bg))
abbrev pwM:=my 5 16 15
abbrev pwN:=b pwM (a k0 f8)
abbrev pwO:=d pwN pwN
abbrev pwP:=a dG e2
abbrev pwQ:=d pwP pwP
abbrev pwR:=g pwQ pwQ
abbrev pwS:=a gW d4
abbrev pwT:=d pwS pwS
abbrev Bh:=b r0 o7
abbrev Bi:=c r0 r1
abbrev MB:=d Bi Bi
abbrev pwU:=F 19 (C 10 My My) (C 9 My (y (u (d (a (g (e (a (H 1 bL iY) eQ) (b (my 7 16 15) (o pwL Hc))) (b (my 11 16 15) (o pP (g kZ (e bY MA))))) (g pwO pwO)) pu9) pvA) (s pvY (a (F 1 (b (my 16 20 13) (g pwR pwR)) (g (e (mr 3 17) (n pV (e A7 (d A9 A9)))) (d pwT pwT))) (d (e Bh MB) (d MB MB))))))
abbrev pwV:=B 20 (my 40 262 237) (C 10 LR LR)
abbrev pwW:=f z7 (f J0 Ft)
abbrev MC:=my 3 66 55
abbrev pwX:=e (a pwW r1) (b MC (e EY H9))
abbrev pwY:=f prU pwX
abbrev pwZ:=s pwY pwY
abbrev Bj:=my 3 8 7
abbrev Bk:=b Bj eZ
abbrev pw0:=d Bk Bk
abbrev pw1:=b (mz 8 11 7) MA
abbrev pw2:=g (d (a xJ K1) (a pw0 pw0)) (g pw1 pw1)
abbrev pw3:=c hR hR
abbrev MD:=a (a aN cY) (b (mz 5 19 5) (my 5 19 19))
abbrev ME:=d MD MD
abbrev MF:=d eI (d eI eI)
abbrev pw4:=s (d g1 (b X0 MF)) (d (e pwW g1) (d g1 g1))
abbrev pw5:=y (u (F 2 (g Mx Mx) (F 1 pw2 pw2)) (g (d (d (p (my 3 33 12) (j (c Mq Mq) (a (G 3 iH HA) pw3))) (b (my 5 33 32) MD)) (b (my 10 33 32) ME)) (b (my 21 33 32) (g Ba (d pv8 Ba))))) (k (f pw4 pw4) (a (u (d s1 s1) Mw) pwD))
abbrev Bl:=c LH AP
abbrev Bm:=a Bl Bl
abbrev Bn:=a c9 Bm
abbrev nI:=a Bm Bm
abbrev nJ:=a Bn nI
abbrev pw6:=a i6 i6
abbrev Bo:=a gW pw6
abbrev pw7:=a Bo Bo
abbrev pw8:=a (a eG eJ) (b (mz 3 22 3) (my 3 22 22))
abbrev MG:=b (mz 3 40 3) (my 3 40 40)
abbrev pw9:=j bJ zB
abbrev MH:=j a5 pw9
abbrev Bp:=j (a (a nJ nJ) (a nJ pw7)) (l (my 3 161 155) (j (a pw8 pw8) (j MG (j b0 MH))))
abbrev MI:=p (my 3 321 118) Bp
abbrev pxA:=k MI MI
abbrev pxB:=C 6 pxA pxA
abbrev pxC:=b (mz 3 39 1) (my 3 39 13)
abbrev jK:=c G8 mK
abbrev Bq:=c Jp jK
abbrev pxD:=mz 3 21 1
abbrev Br:=my 3 21 7
abbrev Bs:=b pxD Br
abbrev MJ:=a pxC (a Bq Bs)
abbrev MK:=mz 2 40 1
abbrev s3:=my 2 40 20
abbrev ML:=a fR fR
abbrev Bt:=a ML ML
abbrev MM:=C 6 Bp (k Bp Bp)
abbrev pxE:=C 18 (C 9 MI (E 9 (a (a MJ MJ) (a MJ (a (c pjJ (c MK s3)) (a Bt Bs)))) MM)) (C 9 MM MM)
abbrev MN:=j (b (mz 3 160 3) (my 3 160 160)) (j (b (mz 3 80 3) (my 3 80 80)) (j MG (j b0 (j a5 Bd))))
abbrev pxF:=my 6 160 79
abbrev pxG:=my 2 80 40
abbrev MO:=a (c pxG pxG) (a (c s3 s3) pvU)
abbrev pxH:=mz 2 160 1
abbrev pxI:=mz 2 80 1
abbrev pxJ:=f kS kS
abbrev pxK:=m a4 pxJ
abbrev pxL:=m (c pxH pxH) (m (c pxI pxI) (m (c MK MK) (m qM (m aJ pxK))))
abbrev pxM:=t hX hX
abbrev MP:=E 4 hX (q pxM pxM)
abbrev pxN:=H 5 aW MP
abbrev pxO:=C 5 (q pxL pxL) (y (b (mz 5 160 5) (my 5 160 160)) (y (b (mz 5 80 5) (my 5 80 80)) (y (b (mz 5 40 5) (my 5 40 40)) (y H4 (y f8 (y aN pxN))))))
abbrev pxP:=a (e h5 aJ) aA
abbrev d6:=a aP aP
abbrev s4:=a d6 d6
abbrev pxQ:=a (a f1 f1) cK
abbrev Bu:=a pV iJ
abbrev Bv:=m (a (a (a pxP aP) d6) s4) (m (a pxQ pxQ) (a (m aP pcM) (a Bu cK)))
abbrev MQ:=w Bv Bv
abbrev s5:=C 6 MQ MQ
abbrev Bw:=S 0 cB aR
abbrev s6:=a Bw Bw
abbrev s7:=S 0 aM aM
abbrev Bx:=a s7 s7
abbrev pxR:=T 0 jK s6
abbrev pxS:=a Bt Bt
abbrev By:=mz 2 13 1
abbrev Bz:=a w3 eS
abbrev MR:=e By Bz
abbrev MS:=a jA jA
abbrev pxT:=w (a (c (my 2 160 101) (a (a (a s6 s6) Bx) (a Bx Bx))) (a (c (my 2 80 54) (a pxR pxR)) (a pxS (a (a ppM MR) MS)))) Bv
abbrev s8:=mz 7 7 3
abbrev pxU:=d fJ (n cB f5)
abbrev MT:=mz 7 7 2
abbrev pxV:=g Mr (n EM fZ)
abbrev pxW:=a (v nA (b s8 pxU)) (v nA (b MT pxV))
abbrev MU:=a pxW pxW
abbrev pxX:=v nA (b (mz 7 7 4) piU)
abbrev pxY:=a pxX pxX
abbrev pxZ:=a MU (a pxY pxY)
abbrev MV:=my 3 81 42
abbrev MW:=my 3 81 39
abbrev BA:=b iZ aX
abbrev px0:=a BA BA
abbrev px1:=a px0 px0
abbrev px2:=a px1 px1
abbrev MX:=a px2 px2
abbrev MY:=C 21 (C 12 s5 s5) (C 9 s5 (C 9 (a (a MX MX) (a MX (c MV (a (a Ae cK) zN)))) (E 6 Bv MQ)))
abbrev px3:=g iV iV
abbrev BB:=o cB q3
abbrev MZ:=r cI fI
abbrev M0:=g MZ MZ
abbrev px4:=n iV (c BB M0)
abbrev M1:=c px4 px4
abbrev M2:=my 6 10 5
abbrev px5:=b M2 Hl
abbrev px6:=c px5 px5
abbrev M3:=a cL a4
abbrev M4:=e bU (e bU pR)
abbrev px7:=b (d M3 (o dM (b (my 6 7 7) (mz 6 7 6)))) M4
abbrev s9:=F 2 (g px6 px6) (F 1 px7 px7)
abbrev M5:=a p0 kG
abbrev BC:=my 4 10 5
abbrev M6:=b BC y0
abbrev px8:=a M6 p1
abbrev px9:=a (c (a M5 gE) (c px8 gG)) (e (my 4 20 19) (b qK pc5))
abbrev pyA:=t px9 px9
abbrev M7:=q pyA pyA
abbrev pyB:=m s9 s9
abbrev pyC:=A 8 (A 4 (m (d (a (O 3 (b px3 px3) Lr) M1) (a M1 M1)) s9) M7) (A 4 pyB pyB)
abbrev M8:=g kE kE
abbrev M9:=e HN aE
abbrev pyD:=n M8 (b M9 M9)
abbrev pyE:=v (e lG u7) (c pyD pyD)
abbrev BD:=b c6 c6
abbrev Na:=g (e cM BD) gI
abbrev Nb:=mz 6 8 4
abbrev pyF:=n EV a0
abbrev pyG:=g pyF pyF
abbrev pyH:=b pyG pyG
abbrev pyI:=a (b Na (b Nb Nb)) pyH
abbrev Nc:=b psK jD
abbrev Nd:=r Nc Nc
abbrev pyJ:=a Nd Nd
abbrev pyK:=my 4 81 78
abbrev pyL:=c Z2 pD
abbrev Nf:=b E5 E5
abbrev pyM:=d aY Nf
abbrev BE:=c aZ aZ
abbrev Ng:=e bT BE
abbrev pyN:=a jD jD
abbrev Nh:=a (b dA (b dA Ng)) (b pyN pyN)
abbrev BF:=a fK c1
abbrev nK:=a fN BF
abbrev pyO:=c (my 2 81 72) (a AT (a a1 nK))
abbrev pyP:=c pyO pyO
abbrev pyQ:=c pyP pyP
abbrev pyR:=d (c (E 9 pyK (D 9 pyK (A 7 (a (m gB (m qA (a pyL qA))) Hk) (A 7 Hk (A 7 (c dT dT) (m (D 5 h2 (E 5 hJ HU)) (L 1 v0 v0))))))) (a (a (b pyM pyM) Nh) (a Nh Nh))) (c pyQ pyQ)
abbrev BG:=a (a qC a7) a1
abbrev pyS:=mz 3 20 1
abbrev Ni:=a bJ aC
abbrev pyT:=a s7 jK
abbrev pyU:=a Bx pyT
abbrev pyV:=a pyU pyU
abbrev pyW:=d (f (D 2 s4 (D 2 (my 2 80 66) (f BG BG))) (a (c (a Mn (b pyS pyS)) d6) (a (a Gn (a lS gA)) (c Ni pjC)))) (b (my 4 160 105) (d pyV pyV))
abbrev Nj:=c s4 s4
abbrev BH:=c d6 d6
abbrev pyX:=c aP aP
abbrev pyY:=a m6 aA
abbrev pyZ:=m pyX (t pyY pyY)
abbrev tA:=a Gn (a gA gA)
abbrev b3:=T 0 aJ pn1
abbrev py0:=a b3 b3
abbrev py1:=a tA tA
abbrev Nk:=a puI AV
abbrev py2:=a HJ b0
abbrev Nl:=a (a puT b0) jG
abbrev py3:=a bV bV
abbrev Nm:=a py3 py3
abbrev tB:=my 3 80 31
abbrev py4:=f lK lK
abbrev py5:=b (my 4 40 35) (e s3 MG)
abbrev Nn:=a p8 p8
abbrev py6:=a Nn Nn
abbrev py7:=a py5 (a py6 py6)
abbrev py8:=a d1 d1
abbrev py9:=a (l Bj (a l1 kC)) pw6
abbrev g7:=e dH fA
abbrev pzA:=g g7 g7
abbrev pzB:=a pzA pzA
abbrev pzC:=my 7 9 9
abbrev pzD:=g d4 zW
abbrev No:=d d4 rT
abbrev pzE:=a e1 aI
abbrev pzF:=m aI (m b6 xC)
abbrev pzG:=a mF mF
abbrev pzH:=d pzG pzG
abbrev pzI:=d Bn Bn
abbrev pzJ:=g (k (a (o (b pzC (b (mz 7 9 7) pzC)) pzD) (o No pzD)) (d (m (e (E 1 (my 2 16 9) pzE) mO) (e (W (my 2 17 9) pzF) JU)) (d rX rX))) (g (b (my 16 20 15) (d pzH pzH)) (d (e Bq Bn) (d pzI pzI)))
abbrev pzK:=a kE qR
abbrev pzL:=c pzK pzK
abbrev pzM:=d pzL pzL
abbrev pzN:=a rW fA
abbrev pzO:=f (g pzM pzM) (d (a (a (c dF (b FG FG)) nF) m0) (d pzN pzN))
abbrev pzP:=s pzO pzO
abbrev pzQ:=F 2 pzP pzP
abbrev pzR:=a rD rD
abbrev nL:=mz 4 10 3
abbrev nM:=b nL (d dW dW)
abbrev pzS:=a nM nM
abbrev pzT:=a pzS pzS
abbrev pzU:=f py4 H0
abbrev Np:=a c9 c9
abbrev BI:=a c7 c7
abbrev BJ:=a BI BI
abbrev pzV:=d tA tA
abbrev pzW:=c LG Xc
abbrev pzX:=F 1 (d pzV pzV) (g (d pzW pnA) (d E3 E3))
abbrev pzY:=b (my 6 16 16) (mz 6 16 6)
abbrev pzZ:=b (my 6 8 8) (mz 6 8 6)
abbrev pz0:=j pzY (j pzZ qH)
abbrev pz1:=g eY eY
abbrev Nq:=d c9 c9
abbrev tC:=e bZ Nq
abbrev Nr:=b yF yF
abbrev pz2:=b yF Nr
abbrev pz3:=g pz2 pz2
abbrev pz4:=a sP (o tC pz3)
abbrev pz5:=g (l (mz 20 33 17) (d (k f2 (k f2 pz0)) (a (d Mt Mt) (g pz1 (g Ju x4))))) (d pz4 pz4)
abbrev pz6:=d b7 b7
abbrev Ns:=a nA fA
abbrev pz7:=c Ns Ns
abbrev pz8:=b eX g4
abbrev pz9:=c eX pz8
abbrev pAA:=c JO (r pz9 pz9)
abbrev BK:=mz 5 7 4
abbrev pAB:=my 7 11 11
abbrev pAC:=my 2 12 2
abbrev d7:=a bT (c pAC pAC)
abbrev pAD:=d (a (g (e Lc (c EH g0)) (b BK pwK)) (b pAB (b (mz 7 11 7) pAB))) (d (a Bm Au) (b (mz 6 21 5) (d d7 (d d7 d7))))
abbrev pAE:=o tC (g c9 tC)
abbrev Nt:=a eZ (b (mz 3 13 3) (my 3 13 13))
abbrev pAF:=e (my 3 21 8) (b (my 3 21 20) Nt)
abbrev pAG:=a bV i6
abbrev pAH:=j (g pAE pAE) (k (d pAF pAF) (d (a (j bV pcQ) pAG) (b (my 6 21 20) (d Nt Nt))))
abbrev BL:=f cH cH
abbrev Nu:=m bG (m aF BL)
abbrev Nv:=m a9 Nu
abbrev pAI:=f Nv sF
abbrev pAJ:=a jH jH
abbrev pAK:=f iR peG
abbrev Nw:=k (d (d (k Ad pAI) g3) pAJ) (d (d (p (my 2 66 39) (f (s eN eN) pAK)) g3) pAJ)
abbrev pAL:=my 2 16 5
abbrev BM:=a (c pAL pAL) hW
abbrev pAM:=j vY pvD
abbrev pAN:=j a9 pAM
abbrev pAO:=p BM pAN
abbrev pAP:=d pAO d5
abbrev BN:=g (d pAP jH) sY
abbrev Nx:=d (k bP pAN) d5
abbrev pAQ:=d Nx jH
abbrev pAR:=A 6 (j BN (g pAQ sY)) (j BN (g pAQ (g pwB (d Ms (b (my 12 21 21) (mz 12 21 12))))))
abbrev pAS:=a pjG pjI
abbrev pAT:=a pAS pAS
abbrev pAU:=d zR zR
abbrev pAV:=o qA Jo
abbrev pAW:=L 1 lF pjH
abbrev pAX:=m pAU (m (b xM xM) (F 2 gB (e (t e1 e1) gB)))
abbrev pAY:=l (my 4 161 154) (c (j (a d6 puU) (j d6 (j aP nH))) (a s4 (a d6 (a aP (a L6 eJ)))))
abbrev pAZ:=A 6 (A 4 (m (d pAT pAT) (m pAU (m Zu (q pAV (f pAW pAW))))) (m pAX pAX)) (k pAY pAY)
abbrev pA0:=my 2 160 67
abbrev pA1:=my 2 80 32
abbrev pA2:=my 2 41 17
abbrev pA3:=a (c pA0 pA0) (a (c pA1 pA1) (a (a LL gF) (c pA2 pA2)))
abbrev pA4:=a cT iJ
abbrev pA5:=e (my 2 20 19) pA4
abbrev pA6:=a pA5 pA5
abbrev pA7:=my 3 160 133
abbrev Ny:=a i1 b0
abbrev tD:=E 1 cR dF
abbrev pA8:=a tD lJ
abbrev tE:=a x1 x1
abbrev BO:=b nL lV
abbrev Nz:=c nL BO
abbrev pA9:=b FS lU
abbrev pBA:=d Nz (g pA9 pA9)
abbrev pBB:=a (g (d (c pA8 qS) tE) (d tE tE)) (g pBA pBA)
abbrev pBC:=f pBB pBB
abbrev NA:=T 1 aJ fB
abbrev pBD:=a pxP b0
abbrev NB:=a Jw Jw
abbrev NC:=a NB NB
abbrev ND:=a aN aN
abbrev NE:=a ND ND
abbrev NF:=a NE NE
abbrev pBE:=my 10 80 67
abbrev pBF:=my 2 20 5
abbrev pBG:=c pBF pBF
abbrev pBH:=my 2 10 0
abbrev tF:=a dW (c pBH pBH)
abbrev pBI:=my 2 41 6
abbrev NG:=a (a pBG tF) (c pBI pBI)
abbrev pBJ:=d NG NG
abbrev pBK:=n bS aA
abbrev pBL:=f a5 pBK
abbrev pBM:=a AV AV
abbrev pBN:=f (a Nk pBM) (f pBM pt5)
abbrev NH:=q pBN pBN
abbrev NI:=my 3 10 6
abbrev pBO:=w NI (j a3 zB)
abbrev pBP:=a (a (a (e pBO l3) c7) BI) BJ
abbrev pBQ:=n iP m2
abbrev pBR:=a pBQ pBQ
abbrev NJ:=A 6 (a pBP (a BJ (a pBR pBR))) (j pBP (j BJ (j BI (j (g lU lU) po0))))
abbrev qVI:=C 129 (C 57 (A 35 (C 17 pyC pyC) (A 18 (A 8 (F 4 (q (f (F 1 pyE pyE) (o (b (g GH wU) YZ) (b (g gU Hc) (e dT (e dT (e dT lT)))))) (e (f pyI pyI) (a pyJ pyJ))) (F 2 s9 s9)) (C 4 M7 M7)) (C 9 pyR pyR))) (A 30 (B 12 (C 9 (k pyW pyW) (C 5 (A 4 (d Nj Nj) (A 4 (d BH BH) (q pyZ pyZ))) (C 5 (a (a (a (c aY (c zE (a aZ aZ))) tA) (c zN (c (my 2 42 35) py0))) (a py1 py1)) (x (my 5 160 131) (k (f Nk Nk) (f (f py2 py2) Nl)))))) (A 6 (k (d (k (a (a Nm Nm) nJ) (p tB (p tB (l (my 3 80 75) (f (m b0 (m a5 py4)) (a (a q2 a5) b0)))))) (d py7 py7)) (k (e tB (e tB (e tB (a (b (my 5 40 32) (a py8 py8)) (e (my 3 40 15) py5))))) (a (d (a py9 Nm) (d nJ nJ)) (a pzB pzB)))) (j pzJ pzJ))) (A 15 (B 7 (A 4 pzQ pzQ) (m (k (q (a pzR pzR) (q BH (B 2 (my 4 40 33) (s BG BG)))) (k (d pzT pzT) (d (a (l (my 3 20 16) pzU) Np) BJ))) (F 1 pzX pzX))) (A 9 (l pz5 pz5) (C 6 (m (g (e (a (g (b x2 pz6) (r nF nF)) pyH) (c pz7 pz7)) (g pAA pAA)) (B 1 pAD pAD)) (l pAH pAH)))))) (B 81 (A 24 (A 12 (F 6 Nw Nw) (F 6 Nw (u BN BN))) (C 12 pAR pAR)) (C 42 (C 15 (C 12 pAZ pAZ) (C 9 (E 6 (c pA3 pA3) (j (w (a (a pA6 pA6) (a (a xQ gG) zO)) (w pA7 (l pA7 (f (f Ny Ny) Nl)))) (l (my 5 161 142) (p (my 3 161 83) (j Nj (j BH (j pyX Kx))))))) (y (m pBC pBC) (b (d (k (f L9 (f AT (f m9 NA))) (m (a pBD NC) (f Ny (f b0 puP)))) (a (a NF NF) (a NF (a (a mM pP) pjL)))) (a (b pBE pBE) (d NG (d pBJ pBJ))))))) (B 42 (my 33 321 289) (C 27 (B 15 (my 15 321 260) (C 8 (C 4 (m (a Nl (a NC NC)) (f (a pBD jG) (f jG (f b0 pBL)))) NH) (C 4 NH NH))) (C 18 NJ (C 9 NJ NJ))))))
abbrev pBS:=C 255 (B 165 (C 57 (C 30 (C 12 pxB pxB) pxE) (C 27 pxE (B 27 (my 33 321 290) (C 18 (k (k MN MN) (d MN (a (b pxF pxF) (d MO (d MO MO))))) (C 9 pxO pxO))))) (C 90 (C 45 (C 12 (C 6 s5 (k pxT pxT)) (C 12 (e (my 3 321 170) (a (a pxZ pxZ) (a (a MU MU) (e MV (Y 117 0 0 (c MV (a pxS (a Bt aT))) (U (c MW (b MW MW)))))))) s5)) MY) (C 45 MY MY))) qVI
abbrev qVJ:=J 1062 (K 157 (K 80 (K 39 (K 21 (K 10 (K 8 (K 2 (h (h qLO qNY) (h qP7 qSL)) (N (U (V (e (W (my 2 321 212) (f (a (a (a LY m9) AT) pt3) (f pt3 pt5))) (a (a pt7 pt7) (c LZ pt8))))))) (N (U (V (C 4 puC puC))))) (N (U (V (C 5 puL puL))))) (N (U (V (C 11 (C 5 puS puS) (A 6 (d (d (m (c (f (f i1 i1) (a puT aP)) (a puU jG)) (t puV puV)) (c puW puW)) (a puY puY)) (d (k puZ puZ) (a (a pu2 pu2) (b pu3 (b pu3 (my 9 81 81))))))))))) (N (U (V (A 21 (C 9 pvH pvH) (A 12 (C 4 (C 5 (d pvI pvI) (C 5 (d pvL pvL) (d (f pvO (a (t (mz 3 19 2) ptN) A2)) (d pvP pvP)))) (m pvS pvS)) (C 6 pvV pvV))))))) (N (U (V (A 40 (F 20 Mp Mp) (F 20 Mp (C 10 Mo (y (u (g (q (b pv1 (a A6 A6)) (s pv2 pv2)) (b (my 21 32 31) (g Ba (d Ms Ba)))) (u (d pv5 pv5) (u Mu Mw))) (k (s pwA pwA) (a (u (b (mz 16 21 15) (d jJ (b (mz 11 21 11) (my 11 21 21)))) Mw) pwD)))))))))) (N (U (V (F 79 (F 39 pwU pwU) (C 40 (C 19 pwV (C 9 ptW (C 4 ptV (m pwZ pwZ)))) (C 20 pwV (A 10 pw5 pw5)))))))) (N (U (F 531 pBS pBS)))
abbrev pBT:=my 2 262 207
abbrev pBU:=a gR aO
abbrev BP:=a aO aO
abbrev tG:=a eZ eZ
abbrev NK:=a tG tG
abbrev pBV:=a NK cN
abbrev pBW:=a NK i5
abbrev NL:=a IZ IZ
abbrev pBX:=w (E 1 pBT (E 1 pBT (a (f Fl pBU) (a (a Ir aO) BP)))) (p (my 3 262 233) (c peO (a (a pBV pnI) (a pBW NL))))
abbrev NM:=e (my 2 65 35) (d eM eM)
abbrev pBY:=f l4 (o iY fT)
abbrev nN:=a (a kP cY) (b (mz 5 18 5) (my 5 18 18))
abbrev pBZ:=mz 3 30 1
abbrev pB0:=b pBZ pBZ
abbrev pB1:=b A8 A7
abbrev NN:=b (mz 3 12 3) (my 3 12 12)
abbrev pB2:=a (e (my 3 30 10) (c pB0 pB0)) (e (a pB1 Bq) (a y4 (b (my 3 19 18) (a eG NN))))
abbrev BQ:=my 5 33 26
abbrev pB3:=my 3 131 50
abbrev NO:=a Kf gP
abbrev pB4:=B 4 (f (d NM NM) (d (a (f (a l4 l4) pBY) iN) (a nN nN))) (k (f pB2 (a (B 1 BQ (f sK pf3)) AH)) (p pB3 (p pB3 (l (my 3 131 124) (m pnP (f NO NO))))))
abbrev NP:=mz 2 18 1
abbrev BR:=c NP NP
abbrev pB5:=mz 2 34 1
abbrev NQ:=a (f eM Yc) (a (a (a (a gC aI) BR) (c pB5 pB5)) kU)
abbrev pB6:=s NQ NQ
abbrev pB7:=a (a (a (a (c c5 oN) Av) mE) wE) (c e7 e7)
abbrev pB8:=a (o sM c7) I2
abbrev pB9:=b (mz 5 66 5) (my 5 66 66)
abbrev pCA:=a Ki pB9
abbrev NR:=f Yb mB
abbrev pCB:=s NR NR
abbrev pCC:=x (d pCA pCA) (x (my 10 131 127) (k pCB (q NR pCB)))
abbrev NS:=a cJ cJ
abbrev pCD:=a (a (a aS cJ) NS) (a NS NS)
abbrev pCE:=a po8 bP
abbrev nO:=f aG pCE
abbrev pCF:=B 2 pCD (W (my 2 131 117) (t nO nO))
abbrev BS:=b rE rE
abbrev pCG:=my 2 16 12
abbrev pCH:=e pCG yR
abbrev BT:=mz 5 17 2
abbrev tH:=b BT BT
abbrev pCI:=a pCH tH
abbrev jL:=a H1 H1
abbrev BU:=a aL (n aK mJ)
abbrev pCJ:=a jL BU
abbrev g8:=a rL rL
abbrev nP:=O 1 cR tD
abbrev pCK:=f pCJ (B 1 d2 (f g8 (f rL (g nP aN))))
abbrev pCL:=my 3 66 53
abbrev pCM:=a (a X3 fN) BR
abbrev pCN:=c pCM pCM
abbrev pCO:=d (p pCL (c (f ps7 g2) (a Aq mS))) (e pCL (b (my 4 66 35) (a pCN pCN)))
abbrev pCP:=b wX cJ
abbrev pCQ:=a fU pCP
abbrev pCR:=a pCJ pCQ
abbrev pCS:=my 5 66 33
abbrev NT:=e (my 2 66 66) (e (mz 2 66 2) b2)
abbrev tI:=b pCS NT
abbrev pCT:=a pCR tI
abbrev NU:=a jL jL
abbrev tJ:=r aL aL
abbrev pCU:=g tJ tJ
abbrev pCV:=f (c NU NU) (f (c jL jL) (a (v (e cM iV) tJ) pCU))
abbrev pCW:=a Aq cN
abbrev pCX:=c pAI pCW
abbrev pCY:=b l0 l0
abbrev BV:=r pCY pCY
abbrev pCZ:=a BV BV
abbrev pC0:=b dA zL
abbrev pC1:=a pCZ (a BV (b dA pC0))
abbrev BW:=y (b (j (s pCK pCK) pCO) (d pCT pCT)) (j (t pCV pCV) (c (c (p (my 3 66 59) pCX) tI) (a pC1 pC1)))
abbrev pC2:=o wI fI
abbrev pC3:=a (c pC2 pC2) pAV
abbrev pC4:=e (my 2 34 17) pf7
abbrev pC5:=a (a pC3 pC3) (b pC4 pC4)
abbrev NV:=s nO nO
abbrev pC6:=a wW oS
abbrev pC7:=e FX a6
abbrev pC8:=a (a pBK cK) aO
abbrev pC9:=my 2 262 218
abbrev pDA:=a i3 aB
abbrev pDB:=a vE aZ
abbrev pDC:=C 37 (C 20 (B 10 (C 4 pBX pBX) (y pB4 pB4)) (B 10 (x (k pB6 (q NQ pB6)) (k (f pB7 pB7) (a Lb (a K7 (a pB8 pB8))))) (y pCC pCC))) (C 20 (D 10 (k (m pCF pCF) (f Ko (f (b kJ kJ) (a (f BS (b ptF Az)) (b pCI pCI))))) BW) (D 10 (E 6 (j (a (f KY (f AC (B 1 (my 4 17 16) (a peW e4)))) pC5) (l (my 4 131 117) (c (m (f bH Aa) (f pA pA)) (a bI (a r9 r9))))) (w (f NV (f l7 (a pAK (d KS KS)))) (t (f (f pg0 (a (a (a pC6 hM) eF) pC7)) (E 1 (my 2 132 126) (a pC8 b2))) (E 1 pC9 (t pC9 (a (f bX pDA) (a (a (a pDB pDB) aB) mP))))))) BW))
abbrev pDD:=C 75 pDC pDC
abbrev pDE:=C 150 pDD pDD
abbrev pDF:=a l9 cN
abbrev pDG:=f psS pDF
abbrev NW:=f cO pDF
abbrev BX:=a r4 g3
abbrev pDH:=x (my 5 262 241) (b (k (f Ix Ix) (f pDG NW)) (a BX (a Ki g3)))
abbrev pDI:=C 5 pDH pDH
abbrev pDJ:=C 10 pDI pDI
abbrev pDK:=C 20 pDJ pDJ
abbrev NX:=e rZ poG
abbrev NY:=my 4 5 3
abbrev pDL:=n (B 1 NY lE) FP
abbrev pDM:=b e8 e8
abbrev pDN:=a Lj Lj
abbrev pDO:=a pDN pDN
abbrev pDP:=a pDO (a mZ d4)
abbrev pDQ:=c pDG (a (a (a pDO y5) zA) (a pDP pDP))
abbrev pDR:=E 4 (f (b NX NX) (a (f BS (a pDL (b z0 z0))) pDM)) (D 2 pDQ pDQ)
abbrev pDS:=C 5 pDR pDR
abbrev pDT:=C 10 pDS pDS
abbrev pDU:=C 20 pDT pDT
abbrev pDV:=A 80 (C 40 pDK pDK) (A 40 pDU pDU)
abbrev BY:=b pq6 pq7
abbrev BZ:=C 5 BY BY
abbrev pDW:=C 10 BZ BZ
abbrev pDX:=l Li (b Lg prE)
abbrev pDY:=C 41 (A 20 pDW pDW) (C 21 (A 10 BZ BZ) (C 11 (y BY BY) (C 6 (x pq9 (b prC (a m4 m4))) (j pDX pDX))))
abbrev NZ:=g q3 pX
abbrev pDZ:=g (o pH f5) NZ
abbrev pD0:=f HD (f x9 (F 1 x8 pDZ))
abbrev pD1:=s pD0 pD0
abbrev N0:=a (a (g xM pe1) pe0) (b (my 10 33 33) (mz 10 33 10))
abbrev pD2:=e cM dM
abbrev pD3:=g pD2 q3
abbrev pD4:=a (n c2 EK) kG
abbrev B0:=T 1 a4 (c cM oU)
abbrev B1:=f aJ B0
abbrev pD5:=f qM B1
abbrev B2:=a gC gC
abbrev nQ:=a Z8 (a (a B2 B2) qN)
abbrev tK:=d nQ nQ
abbrev N1:=d (m (a (a pD4 gE) (b (my 4 20 20) (mz 4 20 4))) (s pD5 pD5)) tK
abbrev pD6:=my 2 81 45
abbrev pD7:=d nQ tK
abbrev N2:=e pD6 tK
abbrev pD8:=F 9 (F 5 (q pD1 pD1) (C 5 (d N0 N0) (C 5 N0 (C 5 NM (j (m pzY (f pD3 pD3)) pz0))))) (k (d (k N1 N1) (d nQ (e pD6 (d nQ (d pD7 pD7))))) (d (d N1 (d tK tK)) (d N2 (d nQ (d N2 N2)))))
abbrev pD9:=A 18 pD8 pD8
abbrev pEA:=a gV bP
abbrev N3:=f aG pEA
abbrev tL:=a N3 (a aG (a j7 j7))
abbrev pEB:=s tL tL
abbrev N4:=q tL pEB
abbrev B3:=k pEB N4
abbrev B4:=C 5 B3 B3
abbrev pEC:=C 10 B4 B4
abbrev B5:=f cO Iq
abbrev pED:=a cO NL
abbrev B6:=b h3 h3
abbrev N5:=b B6 B6
abbrev B7:=v aS c8
abbrev d8:=b aS aS
abbrev tM:=v d8 c8
abbrev tN:=a B7 tM
abbrev pEE:=r k4 k4
abbrev N6:=a pEE pEE
abbrev pEF:=a (a (a pN pN) mU) (b (mz 5 34 5) (my 5 34 34))
abbrev pEG:=b (my 5 65 63) (b pEF pEF)
abbrev pEH:=d (d (y (a (c h3 N5) (a B7 (g c8 c8))) (y tN (a (D 5 kI (o HU aL)) tM))) (c (my 5 65 28) (a (a N6 N6) Wf))) (d pEG pEG)
abbrev N7:=a pmW eU
abbrev pEI:=e bZ nM
abbrev N8:=b yG yG
abbrev B8:=b yG N8
abbrev pEJ:=a (a cW cW) cJ
abbrev pEK:=c (my 5 32 17) (b pEJ pEJ)
abbrev pEL:=mz 5 8 1
abbrev N9:=b pEL pEL
abbrev pEM:=g cW cW
abbrev pEN:=g pEM N8
abbrev pEO:=b pEN pEN
abbrev pEP:=c (d (a paO N9) h8) (b pEO pEO)
abbrev tO:=m LC Nu
abbrev nR:=b o3 o4
abbrev Oa:=c o3 (b o4 o4)
abbrev pEQ:=d (c (p vQ tO) nR) Oa
abbrev Ob:=mz 10 33 9
abbrev pER:=b Ob pdR
abbrev pES:=my 5 33 31
abbrev B9:=b pES (b nN nN)
abbrev pET:=e sG Bh
abbrev tP:=b w7 w7
abbrev Oc:=b w7 tP
abbrev pEU:=c pET (a (a (g lL lL) Oc) (a Oc Oc))
abbrev pEV:=my 8 10 5
abbrev pEW:=b pEV (mz 8 10 4)
abbrev Od:=e aM lI
abbrev Ca:=e aM Od
abbrev tQ:=e bW pEM
abbrev pEX:=my 7 10 4
abbrev Oe:=a xG xG
abbrev pEY:=c (g pEW Ca) (n tQ (n tQ (n tQ (b (g (a vT g0) (b pEX pEX)) (c Lp (c Oe Oe))))))
abbrev fD:=g aS aS
abbrev Cb:=a fD fD
abbrev pEZ:=b Cb Cb
abbrev pE0:=c pEZ pEZ
abbrev Of:=a b6 fK
abbrev pE1:=m Of (f cL cL)
abbrev pE2:=r c8 c8
abbrev pE3:=a pE2 pE2
abbrev pE4:=F 5 (r pEY pEY) (D 5 (c pE0 pE0) (b (b (E 5 gF (E 5 gF (E 4 (S 0 Wo aM) (q pE1 pE1)))) (d Cb Cb)) (d pE3 pE3)))
abbrev Cc:=y pE4 pE4
abbrev pE5:=D 10 Cc Cc
abbrev Og:=my 5 20 11
abbrev pE6:=b Og Og
abbrev Oh:=b pE6 pE6
abbrev Oi:=c Oh Oh
abbrev Oj:=d Oi Oi
abbrev pE7:=F 5 Oj (C 5 Oi (E 5 Oh (D 5 Og (y (g wR wR) (G 5 wR (H 5 a0 F1))))))
abbrev Ok:=mz 20 33 9
abbrev pE8:=b Ok Ok
abbrev Ol:=y (y (g Oj Oj) pE7) (a pE7 (b Ok (b pE8 pE8)))
abbrev pE9:=my 4 131 17
abbrev pFA:=f (e (my 2 65 55) KK) poD
abbrev Om:=a m3 eK
abbrev On:=my 5 131 52
abbrev Oo:=my 10 131 52
abbrev Op:=B 7 Ol (x (q (d (b pE9 pE9) ppC) (s pFA pFA)) (d (d (x (my 5 131 95) (p (f yQ Om) (m (f cG Aa) pmM))) (b On (b On On))) (b Oo (b Oo Oo))))
abbrev pFB:=C 37 (A 20 (B 10 (x pEH pEH) (y (q (c (b (k (a oY KZ) (W N7 (t N7 N7))) (a (g pEI B8) (g B8 B8))) (c pEK pEK)) (f pEP pEP)) (B 2 (d pEQ pER) (q (d B9 B9) (s pEU pEU))))) pE5) (D 17 (B 10 Ol Ol) Op)
abbrev pFC:=C 77 pFB pFB
abbrev pFD:=F 154 pFC pFC
abbrev nS:=b fD fD
abbrev Cd:=c nS nS
abbrev Ce:=r d8 d8
abbrev pFE:=r (B 1 iK (n c5 (g dZ dZ))) Ce
abbrev pFF:=F 2 (g Cd Cd) (F 1 pFE pFE)
abbrev pFG:=e zI xY
abbrev tR:=a Ce Ce
abbrev Oq:=a Ce tM
abbrev Os:=a tR Oq
abbrev pFH:=c Os Os
abbrev pFI:=f (F 2 pFF pFF) (d (c (f (c B6 fU) (a (b pFG sX) HO)) Os) pFH)
abbrev pFJ:=x pFI pFI
abbrev pFK:=D 10 pFJ pFJ
abbrev pFL:=a (c o8 o8) rO
abbrev pFM:=d pFL Jg
abbrev pFN:=a (d BS BS) (b pFM pFM)
abbrev nT:=my 4 6 3
abbrev pFO:=b nT wH
abbrev pFP:=p aR Ll
abbrev Ot:=e aR b4
abbrev pFQ:=v aR Ot
abbrev pFR:=n aR pFQ
abbrev Ou:=mz 5 6 3
abbrev pFS:=g (b Ou Ou) aE
abbrev Ov:=b pFS pFS
abbrev Cf:=c Ov Ov
abbrev Ow:=mz 5 10 2
abbrev tS:=b Ow Ow
abbrev pFT:=a a0 lM
abbrev Ox:=d pFT pFT
abbrev pFU:=a (d (a (g cL lM) tS) Ap) (g Ox Ox)
abbrev Oy:=my 6 10 6
abbrev pFV:=Z 5 0 0 (V (U gJ)) (U (V (U gJ)))
abbrev pFW:=c qJ qJ
abbrev pFX:=c GW GW
abbrev pFY:=mz 4 16 1
abbrev pFZ:=my 5 10 2
abbrev Oz:=b pFZ pFZ
abbrev OA:=e fO H6
abbrev OB:=g OA OA
abbrev pF0:=g hV hV
abbrev pF1:=g pF0 pF0
abbrev OC:=g pF1 pF1
abbrev pF2:=a (g (d ptK Oz) OB) OC
abbrev pF3:=D 2 pFN (B 2 (d (a pFL (b pFY pFY)) piM) (B 1 pF2 pF2))
abbrev pF4:=F 4 (q (w pFN (a (g (c (b (u pFO pFP) pFR) Ov) Cf) (g Cf Cf))) (c (B 1 pFU pFU) (a (g (c (b Oy (n aR (g b4 b4))) (g pFV pFV)) (r pFW pFW)) (c pFX pFX)))) (q pF3 pF3)
abbrev OD:=d AO AO
abbrev OE:=g AN AN
abbrev pF5:=f OD (F 1 OE (d (t NI YA) (g sM sM)))
abbrev pF6:=a BV (n l0 (b j9 (b j9 (b j9 piT))))
abbrev pF7:=e (f N6 (a (b (g iY I6) (n b8 iA)) fS)) (a pCZ pF6)
abbrev Cg:=n c2 iI
abbrev pF8:=my 4 5 1
abbrev pF9:=b pF8 pF8
abbrev nU:=my 5 15 3
abbrev tT:=mz 5 15 1
abbrev Ch:=b tT tT
abbrev pGA:=e iU BR
abbrev OF:=my 3 9 0
abbrev pGB:=c pGA (a dJ (c OF (b OF OF)))
abbrev OG:=a qT gM
abbrev tU:=n aL tJ
abbrev pGC:=a qT tU
abbrev pGD:=c (c (a (a (g Cg pF9) N9) KN) (a (b nU Ch) pGB)) (a OG pGC)
abbrev pGE:=t pGD pGD
abbrev OH:=b prQ (b d5 d5)
abbrev OI:=d OH OH
abbrev Ci:=b BT tH
abbrev OJ:=a (e (my 3 16 13) (c mH mH)) Ci
abbrev pGF:=c (f g8 (a xT eY)) OJ
abbrev pGG:=q OI (s pGF pGF)
abbrev pGH:=F 2 pGG pGG
abbrev OK:=a h8 mU
abbrev Cj:=e qI lL
abbrev OL:=j pqU Kw
abbrev pGI:=b AG (b AG (b AG OK))
abbrev pGJ:=mz 3 4 1
abbrev pGK:=o kS (b pGJ pGJ)
abbrev pGL:=Y 3 0 0 (U (V oK)) (U a2)
abbrev Ck:=Z 2 0 0 (V (Z 6 0 0 (U (V (U cX))) (V (U kW)))) (V (U pGL))
abbrev pGM:=B 1 d5 (a (a (e pGK Ck) (e h0 pw3)) (e E6 (c Nf Nf)))
abbrev pGN:=q (b (l (d OK OK) (j OD (u OE (k (a Cj Cj) (p NI OL))))) (d pGI pGI)) (B 2 OI (s pGM pGM))
abbrev pGO:=mz 8 10 8
abbrev pGP:=a (b IA IA) (g (b pGO pGO) dO)
abbrev pGQ:=E 1 (my 2 8 5) e1
abbrev OM:=b pnE mR
abbrev pGR:=d (p pc0 (f (D 2 (mz 3 16 2) (f pGQ pGQ)) (t pM LG))) OM
abbrev pGS:=mz 5 33 4
abbrev ON:=b pGS iN
abbrev pGT:=mz 5 8 2
abbrev OO:=b pGT pGT
abbrev pGU:=b pT k6
abbrev pGV:=e (b (f rE (f OO (o c5 q4))) k6) (c pGU pGU)
abbrev pGW:=B 2 (l (d pGP pGP) (d pGR (d ON ON))) (s pGV pGV)
abbrev pGX:=F 10 (F 5 pGN pGN) (F 5 pGW pGW)
abbrev pGY:=my 7 10 5
abbrev pGZ:=b pGY pGY
abbrev Cl:=g iT pGZ
abbrev pG0:=b yH yH
abbrev pG1:=c yH (b pG0 pG0)
abbrev OP:=a (T 1 cB Gw) aM
abbrev pG2:=t OP OP
abbrev Cm:=my 7 20 9
abbrev OQ:=b Cm Cm
abbrev pG3:=b Cm (b OQ OQ)
abbrev pG4:=my 17 20 10
abbrev OR:=a lI lI
abbrev pG5:=t dU dU
abbrev Cn:=a dU a7
abbrev OS:=mz 10 17 5
abbrev Cp:=b OS (b OS OS)
abbrev pG6:=b Cp Cp
abbrev OT:=my 15 20 9
abbrev pG7:=b OT OT
abbrev OU:=e lA (c lH lH)
abbrev pG8:=a (e (b (e Yl (a pbD bN)) II) mG) (c OU (r lZ lZ))
abbrev pG9:=g (b OT (b pG7 pG7)) (d pG8 pG8)
abbrev pHA:=F 80 (F 35 (C 20 pFK pFK) (F 17 (B 9 pF4 pF4) (B 8 (F 4 (B 2 (B 2 (F 1 k2 (s (a k1 k1) (a pDZ xO))) (s pF5 pF5)) (s pF7 pF7)) (q pGE pGE)) (B 4 pGH pGH)))) (F 40 (B 20 pGX pGX) (C 20 pE5 (D 10 Cc (a (F 5 (D 5 (b (g Cl Cl) (d pG1 pG1)) (b (k pG2 (W OP pG2)) (c pG3 pG3))) (b (x pG4 (x pG4 (C 5 (d OR OR) (s (m pG5 pG5) (e Cn Bq))))) (g pG6 pG6))) (b pG9 pG9)))))
abbrev OV:=f c0 (a pzE xN)
abbrev pHB:=f OV Jd
abbrev pHC:=m (f l8 mT) Lt
abbrev pHD:=b aS yJ
abbrev pHE:=r d8 pHD
abbrev pHF:=d (x (my 5 131 120) (b (k pHB pHC) BX)) (a (a (a tR tR) B9) (a OH (a (a pHE pHE) Oq)))
abbrev pHG:=x pHF pHF
abbrev pHH:=a tR tN
abbrev pHI:=w (f c5 c5) pBO
abbrev pHJ:=b (my 5 65 60) (b r4 r4)
abbrev pHK:=c (y (c pHH pHH) (y (c tN tN) (F 5 Cd (E 5 nS (D 5 fD pHI))))) (c pHJ pHJ)
abbrev Cq:=A 20 (D 10 pHG pHG) (A 10 (D 5 pHK pHK) Cc)
abbrev pHL:=a (g (d pZ pk2) OB) OC
abbrev pHM:=m (a (e zI bG) hK) phM
abbrev pHN:=my 7 33 9
abbrev tV:=my 3 20 11
abbrev pHO:=c tV pA4
abbrev pHP:=e tV (e tV (e tV (e tV pHO)))
abbrev OW:=my 17 20 9
abbrev OX:=mz 20 34 9
abbrev pHQ:=b (j (s pHL pHL) (d (d (p jB pHM) (e jB ppX)) (d ppW (b pHN pHN)))) (a (g (d pHP pHP) (b OW (b OW OW))) (b OX (b OX OX)))
abbrev pHR:=b EP EP
abbrev pHS:=c pHR pHR
abbrev pHT:=g pHS pHS
abbrev pHU:=a pHT pHT
abbrev pHV:=c pHU pHU
abbrev pHW:=c Hu Hu
abbrev pHX:=c pHW pHW
abbrev pHY:=b tP tP
abbrev pHZ:=c dM Fp
abbrev pH0:=b fT fT
abbrev pH1:=mz 6 22 6
abbrev pH2:=b pH1 pmH
abbrev pH3:=e (f (b sK sK) (a pDL pHY)) (a (n pHZ (r pH0 pH0)) (b pH1 pH2))
abbrev pH4:=d nG nG
abbrev pH5:=b Bc (b Bc pv4)
abbrev pH6:=b Bc (b nG nG)
abbrev pH7:=o cL (X 5 0 0 bO (V bO))
abbrev pH8:=a pH7 y1
abbrev pH9:=A 10 (x pHQ pHQ) (y (D 2 (b (k (c j4 j4) (p j4 (j pi2 (j qD (l p5 J5))))) (a (c pHV pHV) (g (c pHX pHX) YN))) (B 1 pH3 pH3)) (D 2 (b (l pH4 (j OD (u OE (g (G 3 BA pU) Ml)))) (d pH5 pH5)) (B 2 (d pH6 pH6) (b (m x9 (s pH8 pH8)) (b (my 10 33 29) pH4)))))
abbrev pIA:=m yU Lt
abbrev tW:=a (a pnT nG) g3
abbrev Cr:=my 5 65 33
abbrev pIB:=e (my 2 38 38) (e LV Fz)
abbrev OY:=a (a cW qK) pIB
abbrev Cs:=c Cr (b OY OY)
abbrev pIC:=d (x (my 5 131 117) (b (k (f (f c0 gV) (a gS bP)) pIA) tW)) (a Cs (c pCS (b NT NT)))
abbrev pID:=my 2 32 28
abbrev tX:=e eI aO
abbrev OZ:=a (c Fh KF) qJ
abbrev pIE:=a OZ Ci
abbrev pIF:=m (c (a (e pID (c c0 c0)) e8) pCR) (D 2 (a tX tX) (f pIE pIE))
abbrev pIG:=B 4 pIC (q pIF pIF)
abbrev O0:=a yA mV
abbrev pIH:=my 2 262 247
abbrev pII:=t sE sE
abbrev pIJ:=a aL H2
abbrev pIK:=my 2 32 2
abbrev pIL:=c pIK pIK
abbrev O1:=a pIL mN
abbrev nV:=e O1 bI
abbrev pIM:=a BB BB
abbrev pIN:=a (a (a pIM pIM) Ye) (b (my 4 66 66) (mz 4 66 4))
abbrev O2:=f c0 gS
abbrev pIO:=a (b (my 3 65 58) (a l8 Aq)) sS
abbrev pIP:=B 4 (e (my 2 262 135) (a pIN pIN)) (m (e (D 2 (my 2 131 115) (f O2 yT)) (a (b (my 3 65 57) pBW) sS)) (e (D 2 (my 2 131 116) (f (f c0 eN) pCE)) pIO))
abbrev O3:=c O1 aG
abbrev pIQ:=a cI cI
abbrev O4:=a pIQ pIQ
abbrev O5:=mz 4 17 1
abbrev O6:=b O5 O5
abbrev pIR:=a O3 (a j6 (a O4 O6))
abbrev O7:=a (a Jk Jk) j6
abbrev Ct:=a rA aB
abbrev O8:=a nO (a Ct Ad)
abbrev pIS:=t O8 O8
abbrev pIT:=my 2 65 5
abbrev pIU:=c pIT pIT
abbrev Cu:=g bN bN
abbrev pIV:=a Cu Cu
abbrev O9:=a pIV pIV
abbrev pIW:=b k7 M2
abbrev pIX:=a Cu pIW
abbrev pIY:=a O9 (a (a zV zV) pIX)
abbrev Pa:=a (n c5 aL) q7
abbrev pIZ:=f NU (f jL Pa)
abbrev pI0:=s pIZ pIZ
abbrev Cv:=a (a aL HS) pCP
abbrev pI1:=a (f jL (a (o A5 aL) mJ)) Cv
abbrev pI2:=m pI0 (s pI1 pI1)
abbrev Pb:=g aL aL
abbrev Pc:=a iT iT
abbrev Pd:=c Pc Pc
abbrev pI3:=d BU BU
abbrev pI4:=g pI3 pI3
abbrev pI5:=g mJ mJ
abbrev Pe:=F 2 pI4 (d (q Pd (D 2 Pc m7)) (a pI5 pI5))
abbrev pI6:=F 619 (F 308 pFD pFD) (C 309 (A 155 pHA pHA) (C 155 (C 80 (D 40 (A 17 Op Op) Cq) (D 40 Cq Cq)) (C 80 (D 35 (A 20 pH9 pH9) (D 17 (A 9 pIG pIG) (D 8 (D 4 (x (my 5 262 237) (b (k (f N3 N3) (f prB B5)) (a (a O0 g3) m4))) (c (E 4 pIH (m pII pII)) (a (a (a (a fU BU) (a pIJ pIJ)) tI) (a (b hY nV) tI)))) (D 4 pIP pIP)))) (D 40 Cq (B 20 (B 15 (q (k (a pIR (a O7 pm1)) (W O8 pIS)) (d pIS (a (e (a (a pIL eI) pIU) (a (e (my 2 64 57) (a bH WE)) vB)) (a pIY pIY)))) (A 7 (C 4 pI2 pI2) (A 4 (m (g (d (d pwH (a Pb Pb)) (d Pd Pd)) pI4) Pe) (m Pe Pe)))) (C 10 BW BW))))))
abbrev qW0:=J 2470 (J 1235 qVJ (N (U (C 635 (A 300 pDE pDE) (C 315 (B 160 pDV pDV) (B 153 (A 81 pDY pDY) (B 81 (A 36 pD9 pD9) (B 81 (my 81 524 476) (C 41 (A 20 pEC pEC) (C 21 (A 10 B4 B4) (C 11 (y B3 B3) (C 6 (k (f tL tL) (f (f B5 B5) (a B5 pED))) (j N4 N4))))))))))))) (N (U (F 1235 pI6 pI6)))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma qW1:M 1 84 4 0 168 0 0 1 0 39 0:=P rfl
abbrev pI7:=my 6 84 42
abbrev pI8:=b pI7 pI7
abbrev Cw:=b pI8 pI8
abbrev pI9:=T 0 aM (a sC sC)
abbrev Cx:=T 0 jK pI9
abbrev pJA:=my 2 21 7
abbrev Cy:=c pJA pJA
abbrev dC:=a cP Cy
abbrev pJB:=my 2 42 14
abbrev pJC:=a dC (c pJB pJB)
abbrev tY:=Y 63 0 0 (S 0 Cx Cx) (U pJC)
abbrev pJD:=my 4 84 42
abbrev Pf:=b pJD pJD
abbrev pJE:=c tY Pf
abbrev pJF:=c Pf Pf
abbrev Pg:=mz 6 21 3
abbrev g9:=d cP cP
abbrev d9:=d cP g9
abbrev Ph:=b d9 d9
abbrev Cz:=c Ph Ph
abbrev Pj:=e Pg Cz
abbrev pJG:=a Pj Pj
abbrev pJH:=a pJG pJG
abbrev pJI:=my 12 84 42
abbrev pJJ:=b pJI pJI
abbrev dD:=e bA g9
abbrev eA:=b dD dD
abbrev jM:=c eA eA
abbrev pJK:=d jM jM
abbrev CA:=f f5 (e cM dI)
abbrev pJL:=f M6 CA
abbrev pJM:=s pJL pJL
abbrev pJN:=q pJM pJM
abbrev Pk:=c aT aT
abbrev nW:=d Pk Pk
abbrev jN:=d nW nW
abbrev tZ:=d g9 g9
abbrev nX:=d tZ tZ
abbrev pJO:=l nX (d (d Kx poU) r7)
abbrev pJP:=w (B 4 pJK (b pJN jN)) (b pJO pJK)
abbrev pJQ:=A 7 pJP pJP
abbrev pJR:=A 14 pJQ pJQ
abbrev Pl:=my 6 8 4
abbrev pJS:=b y9 Pl
abbrev pJT:=f pEW (g pn8 pJS)
abbrev pJU:=v aR bN
abbrev pJV:=s (f pJT pJT) (f (a Ca Ca) (f Ca (g Na (n aR pJU))))
abbrev pJW:=my 16 42 21
abbrev pJX:=b pJW pJW
abbrev pJY:=my 6 21 8
abbrev pJZ:=b pJY pJY
abbrev pJ0:=d B1 pJZ
abbrev pJ1:=s pJ0 pJ0
abbrev pJ2:=m pJ1 pJ1
abbrev t0:=a aT aT
abbrev pJ3:=c t0 t0
abbrev pJ4:=d pJ3 pJ3
abbrev Pm:=d pJ4 pJ4
abbrev pJ5:=B 4 (b pJV pJX) (b pJ2 Pm)
abbrev pJ6:=d pJE Cw
abbrev pJ7:=b pJ6 pJ6
abbrev pJ8:=a cY f4
abbrev CB:=a pJ8 qK
abbrev pJ9:=d CB CB
abbrev pKA:=b pJ9 pJ9
abbrev nY:=mz 5 11 3
abbrev Pn:=b nY nY
abbrev pKB:=b nL nL
abbrev t1:=b vN vN
abbrev pKC:=a (a h7 aA) aP
abbrev pKD:=d pKC pKC
abbrev pKE:=k pKA (d (j (a yO (b Pn Pn)) (a (w pKB H5) t1)) (b pKD pKD))
abbrev pKF:=j pKE pKE
abbrev pKG:=o aK cC
abbrev CC:=mz 10 10 5
abbrev CD:=g iL iL
abbrev CE:=mz 10 21 5
abbrev pKH:=b CE CE
abbrev pKI:=mz 10 19 5
abbrev Po:=b pKI pKI
abbrev Pp:=g fD fD
abbrev pKJ:=a Po (a Pp Pp)
abbrev pKK:=e bZ pEI
abbrev t2:=e bZ (e bZ pKK)
abbrev pKL:=e bZ t2
abbrev pKM:=a (g pKL pKL) (b CE pKH)
abbrev pKN:=mz 11 78 7
abbrev pKO:=b pKN pKN
abbrev pKP:=b (my 4 19 19) (mz 4 19 4)
abbrev pKQ:=s M3 M3
abbrev pKR:=my 6 39 18
abbrev pKS:=mz 11 39 7
abbrev pKT:=b (d (p (my 2 39 21) (j pKP (f pKQ M5))) (b pKR pKR)) (b pKS pKS)
abbrev t3:=my 19 21 11
abbrev Pq:=b t3 t3
abbrev Pr:=b Pq Pq
abbrev pKU:=d e0 e0
abbrev pKV:=d iT iT
abbrev pKW:=a pKU (g p4 pKV)
abbrev Ps:=a HC HC
abbrev Pt:=b gI gI
abbrev pKX:=a l5 Pt
abbrev pKY:=my 6 11 6
abbrev pKZ:=b pKY pKY
abbrev pK0:=u Pr (u (b pKW pKW) (g (u Ps (l Oy (g x6 qQ))) (d pKX (b pKZ pKZ))))
abbrev pK1:=l pK0 pK0
abbrev fE:=my 2 21 14
abbrev t4:=e fE (b s0 nB)
abbrev Pu:=e fE t4
abbrev pK2:=a Pu Pu
abbrev pK3:=f g5 g5
abbrev pK4:=d pK3 (b (my 3 42 28) (mz 3 42 2))
abbrev pK5:=my 19 42 26
abbrev pK6:=my 10 21 10
abbrev pK7:=b pK6 pK6
abbrev pK8:=b pK7 pK7
abbrev pK9:=a (g (r lE AA) pcC) (b Bg Bg)
abbrev pLA:=q pK8 (s pK9 pK9)
abbrev pLB:=a nP lN
abbrev CF:=my 4 11 4
abbrev pLC:=a k4 (c lN lN)
abbrev Pv:=e CF pLC
abbrev nZ:=my 10 21 12
abbrev Pw:=b nZ nZ
abbrev n0:=b Pw Pw
abbrev pLD:=my 20 21 12
abbrev pLE:=b pLD pLD
abbrev Px:=b pLE pLE
abbrev pLF:=g (d (m (b xO xO) (d (t pLB pLB) Pv)) n0) Px
abbrev hA:=my 9 21 12
abbrev t5:=my 2 21 18
abbrev n1:=S 0 AU kZ
abbrev pLG:=c t5 n1
abbrev Py:=g qG dM
abbrev pLH:=G 3 c4 Py
abbrev CG:=b hA hA
abbrev t6:=b CG CG
abbrev pLI:=b (l hA (l hA (k pLG (j wV pLH)))) t6
abbrev pLJ:=b hA CG
abbrev pLK:=b hA (o iG pc8)
abbrev pLL:=b hA pLK
abbrev CH:=b hA pLL
abbrev pLM:=b pLJ CH
abbrev Pz:=c pLI pLM
abbrev PA:=g cF cF
abbrev pLN:=g pGZ PA
abbrev CI:=S 0 e1 aI
abbrev pLO:=my 4 16 3
abbrev pLP:=s h8 (e CI (b pLO pLO))
abbrev jO:=d fC fC
abbrev t7:=d jO jO
abbrev pLQ:=F 1 (b pLN pLN) (b pLP (g t7 t7))
abbrev CJ:=my 6 42 23
abbrev CK:=g g4 g4
abbrev CL:=my 3 11 5
abbrev pLR:=b CL CL
abbrev t8:=b Pg d9
abbrev pLS:=r Cj Cj
abbrev hB:=d fC jO
abbrev pLT:=a (g pLS pLS) (b r2 (b r2 hB))
abbrev PB:=my 8 42 19
abbrev pLU:=b PB (b PB PB)
abbrev CM:=a dI dI
abbrev n2:=a eQ CM
abbrev PC:=my 6 21 10
abbrev pLV:=b PC PC
abbrev pLW:=b PC pLV
abbrev jP:=e n2 pLW
abbrev pLX:=my 6 10 3
abbrev pLY:=r gM gM
abbrev jQ:=c fZ fZ
abbrev pLZ:=r jQ jQ
abbrev pL0:=O 1 gM (b pj6 pLZ)
abbrev PD:=f pLY pL0
abbrev n3:=my 2 21 12
abbrev jR:=e n3 nK
abbrev PE:=my 7 21 9
abbrev pL1:=d jR (b PE PE)
abbrev pL2:=b pL1 pL1
abbrev CN:=c (w jP (B 1 (d (m B2 pxK) (a (b pLX pLX) hB)) PD)) (b pL2 pL2)
abbrev CO:=my 3 21 16
abbrev bR:=e bA d9
abbrev CP:=my 7 21 12
abbrev PF:=b CP CP
abbrev pL3:=b bR PF
abbrev pL4:=e (w CO (l CO (j dB Bd))) pL3
abbrev pL5:=e n3 jR
abbrev CQ:=e n3 pL5
abbrev CR:=b CQ CQ
abbrev PG:=c CR CR
abbrev pL6:=w CN (c (b pL4 (d CR CR)) (c PG PG))
abbrev pL7:=v cR dX
abbrev pL8:=b pL7 pL7
abbrev pL9:=r pL8 pL8
abbrev pMA:=g pL9 (r kF kF)
abbrev pMB:=d (a pFG OO) (b IY (my 6 16 8))
abbrev CS:=X 5 0 0 xZ (V gJ)
abbrev hC:=e bY jO
abbrev CT:=b hC hC
abbrev fF:=my 5 10 7
abbrev pMC:=b fF fF
abbrev pMD:=c y2 mG
abbrev pME:=X 12 0 0 (V dL) gL
abbrev PH:=r pME pME
abbrev pMF:=n bQ (o eS (g rR rR))
abbrev PI:=b (mz 11 11 7) (e (a i2 PH) (b pMF pMF))
abbrev pMG:=F 6 (w (b (F 2 (g pMA pMA) (B 1 pMB pMB)) (d (a (r CS CS) (c nY CT)) (g (v (b pMC pMC) pMD) PI))) CN) (w CN CN)
abbrev qXB:=K 91 (I 42 (I 28 (i (h (h qW1 (N (V (U Cw)))) (N (V (U (d pJE (d pJF pJF)))))) (N (V (U (c (c pJH pJH) (b (d Cw Cw) (b pJJ (b (d tY (d tY tY)) pJJ)))))))) (N (V (U pJR)))) (N (V (U (C 28 (c (A 7 pJ5 pJ5) (c pJ7 pJ7)) pJR))))) (N (V (U (F 45 (B 23 (C 11 (B 6 pKF pKF) (C 6 (b (b (a (y (d pKG pKG) (a (F 5 fD (E 4 h5 (m zX zX))) (b CC CC))) (a (g CD CD) pKH)) (a pKJ pKJ)) (b (my 10 78 43) (a pKM pKM))) (B 6 (b pKO pKO) (j pKT pKT)))) (F 11 (F 6 pK1 pK1) (B 4 (C 4 (b (q (d (e (T 1 jK (T 1 aM (a (Z 0 0 1 (V kM) (U dS)) aR))) py0) pK2) (q pK2 pK4)) (b pK5 pK5)) (m pLA pLA)) (F 2 pLF pLF)))) (F 22 (C 12 (D 5 (j Pz Pz) (l (f pLQ pLQ) (d (c (l CJ (a (j CK (p pLR (p CL (l (my 3 11 9) Bd)))) t8)) (a pLT pLT)) (b pLU pLU)))) (A 6 pL6 pL6)) (F 11 pMG pMG))))))
abbrev dE:=my 19 21 12
abbrev PJ:=b dE dE
abbrev CU:=b PJ PJ
abbrev PK:=b CU CU
abbrev PL:=a (a yC b5) eJ
abbrev pMH:=b (d (d PL g9) (d d9 d9)) PJ
abbrev fG:=mz 2 19 1
abbrev PM:=e fG (d m8 (d m8 m8))
abbrev pMI:=L 3 (b PK PK) (b (b pMH CU) (b dE (b dE (b dE (b dE (b dE (b dE (b dE (g PM (d PM PM))))))))))
abbrev pMJ:=u pMI pMI
abbrev pMK:=my 2 22 11
abbrev CV:=c (mz 2 22 1) pMK
abbrev pML:=m (c Cn jK) (D 2 CV (f B0 fB))
abbrev n4:=a Cy d7
abbrev pMM:=c n4 n4
abbrev PN:=my 8 21 9
abbrev n5:=b PN PN
abbrev n6:=b PN n5
abbrev pMN:=a n6 n6
abbrev eB:=my 5 21 12
abbrev pMO:=b eB eB
abbrev pMP:=b pMO pMO
abbrev t9:=c pMP pMP
abbrev pMQ:=c (b (d pML pMM) pMN) (a t9 t9)
abbrev PO:=b n0 n0
abbrev pMR:=a PO PO
abbrev pMS:=my 3 22 11
abbrev PP:=e bY hB
abbrev PQ:=e bY PP
abbrev pMT:=e bY PQ
abbrev pMU:=g fC pMT
abbrev hD:=my 5 21 15
abbrev pMV:=a cF (a aE wU)
abbrev pMW:=b hD pMV
abbrev pMX:=b hD pMW
abbrev pMY:=c hD (b hD pMX)
abbrev uA:=my 5 42 23
abbrev PR:=b uA uA
abbrev pMZ:=b uA PR
abbrev PS:=my 10 42 23
abbrev PT:=b PS PS
abbrev pM0:=b PS PT
abbrev pM1:=b (d pMQ pMR) (b (o (d pa2 (d Hj Hj)) (d (d (b pMS pMS) (d MS MS)) (g pMU pMU))) (d (c (a pMY pMY) (c pMZ pMZ)) (b pM0 pM0)))
abbrev pM2:=a n0 n0
abbrev PU:=c d7 b3
abbrev CW:=a Jn PU
abbrev CX:=a a4 fK
abbrev PV:=a a7 CX
abbrev CY:=b y0 y0
abbrev PW:=g wJ wJ
abbrev CZ:=b nZ Pw
abbrev pM3:=w pMR (l pM2 (b (k CW (p (a PV b3) (f (t g5 g5) (f CY (a p0 PW))))) (a CZ CZ)))
abbrev pM4:=my 10 84 51
abbrev PX:=b pM4 pM4
abbrev PY:=b PX PX
abbrev PZ:=a dB eJ
abbrev pM5:=a PZ PZ
abbrev P0:=D 2 hJ (o FD aF)
abbrev P1:=mz 5 11 2
abbrev P2:=b P1 P1
abbrev pM6:=a (e Ky (c dB dB)) (b P1 P2)
abbrev pM7:=a pM6 pM6
abbrev pM8:=c bT bT
abbrev uB:=d pM8 pM8
abbrev pM9:=g uB uB
abbrev C0:=b CP PF
abbrev C1:=b bR bR
abbrev pNA:=b CP bR
abbrev P3:=c pNA (b C0 C0)
abbrev P4:=g pJO (b Aj Kl)
abbrev P5:=r Hw Hw
abbrev uC:=mz 5 9 3
abbrev pNB:=b uC uC
abbrev pNC:=c uC (b pNB pNB)
abbrev pND:=a (a P5 P5) (a P5 pNC)
abbrev P6:=my 5 15 14
abbrev pNE:=my 3 6 0
abbrev pNF:=b pNE pNE
abbrev C2:=d aQ pNF
abbrev P7:=a C2 C2
abbrev C3:=mz 7 7 1
abbrev pNG:=mz 11 11 3
abbrev pNH:=l (b (d (a pM9 (g uB piW)) (d sA sA)) (g (e (b C0 C1) P3) (d (c C1 C1) P3))) (b P4 (d (c pND pND) (a (e (b P6 (b P6 (b P6 (a aN f8)))) (b (my 6 15 4) (n qX (b P7 P7)))) (b (my 11 18 5) (o (v (n pO paU) (X 42 0 0 (V C3) (b C3 (b C3 C3)))) (b (e (a bL aI) (g eQ uB)) (b pNG pNG)))))))
abbrev pNI:=u pNH pNH
abbrev eC:=d dD dD
abbrev pNJ:=d eC eC
abbrev C4:=o c8 B7
abbrev pNK:=c C4 C4
abbrev pNL:=e eC (v (c pNK pNK) (c (d C4 C4) (g AJ AJ)))
abbrev P8:=a a8 a8
abbrev pNM:=e dU a8
abbrev uD:=d eA eA
abbrev C5:=d uD uD
abbrev jS:=c Br (b Br Br)
abbrev uE:=e jS t8
abbrev C6:=c uE P3
abbrev pNN:=L 3 (b pNJ (c pNL pNL)) (b (b (b (F 2 (a (d pg1 Gz) Hf) (q (e Jp P8) (f pNM pNM))) pNJ) C5) (d C6 C6))
abbrev pNO:=u pNN pNN
abbrev pNP:=C 24 (D 15 (A 6 pMJ pMJ) (D 9 (j pM1 pM1) (w (j pM3 pM3) (w (b PY PY) (l PY (l PX (d (w (a pM5 pM5) (a (a (T 2 (a pL FF) (a P0 FF)) A2) (a A2 A2))) (a pM7 pM7)))))))) (D 12 (A 6 pNI pNI) (A 6 pNO pNO))
abbrev pNQ:=o pO iV
abbrev pNR:=b pNQ pNQ
abbrev pNS:=my 6 11 4
abbrev pNT:=d CX (b pNS pNS)
abbrev P9:=a (c pNR pNR) (b pNT pNT)
abbrev pNU:=a hV hV
abbrev pNV:=a pNU Bf
abbrev Qa:=c pNV pNV
abbrev Qb:=j CY (j e2 GP)
abbrev pNW:=a zU Kt
abbrev pNX:=a cC wL
abbrev pNY:=mz 4 4 4
abbrev pNZ:=k pNX (p oZ (m (a (a q9 (X 0 0 0 pNY (V pNY))) hK) (t e6 e6)))
abbrev pN0:=g l2 l2
abbrev pN1:=j pN0 (G 3 l2 x6)
abbrev Qc:=d Qb (e t5 pLG)
abbrev pN2:=c n1 n1
abbrev C7:=my 16 21 12
abbrev pN3:=b C7 C7
abbrev C8:=my 5 21 9
abbrev C9:=b C8 C8
abbrev Qd:=b C9 C9
abbrev Da:=c Qd Qd
abbrev pN4:=d cP eC
abbrev Qe:=my 8 21 10
abbrev pN5:=b Qe Qe
abbrev Qf:=b Qe pN5
abbrev pN6:=p mX poZ
abbrev pN7:=l (d dD pN4) (k Qf (j (e qL tC) (k KA pN6)))
abbrev Qg:=B 9 (B 6 (u (d P9 (d Qa Qa)) (k P9 (k Qa (c Qb pNW)))) (l (k VQ pNZ) (u poS (k As (k (c Ak Ak) pN1))))) (F 6 (b (b (d Qc (d pN2 pN2)) (b C7 pN3)) (d Da Da)) (l pN7 pN7))
abbrev Qh:=c aT jS
abbrev pN8:=d (e aT Qh) uE
abbrev pN9:=c jS jS
abbrev pOA:=my 4 10 0
abbrev pOB:=mz 9 10 2
abbrev pOC:=my 10 17 4
abbrev pOD:=a pj9 (c CM CM)
abbrev Qi:=d pOD pOD
abbrev pOE:=d Qi Qi
abbrev pOF:=j pN0 (G 2 pd7 (W ZQ (H 1 zS (b pB fI))))
abbrev pOG:=b Qc nW
abbrev pOH:=a p3 (e pbJ (a p9 p9))
abbrev Qj:=d t9 t9
abbrev pOI:=my 6 10 0
abbrev Qk:=d aA (b pOI pOI)
abbrev pOJ:=d Ae Ae
abbrev pOK:=l (g (o (e bT h4) Qk) (d pOJ pOJ)) (d (e nH pN9) uE)
abbrev Db:=c jM jM
abbrev Ql:=d (c pOG jM) Db
abbrev Qm:=e fE Pu
abbrev pOL:=e fE (e fE Qm)
abbrev pOM:=e fE pOL
abbrev pON:=my 9 10 4
abbrev pOO:=a lO (c b5 b5)
abbrev Dc:=my 3 6 5
abbrev pOP:=p Dc (H 3 iM pqV)
abbrev Qn:=Z 0 0 0 (U (V (U q0))) (V (U q0))
abbrev pOQ:=L 9 (l Ql Ql) (B 6 Ql (C 6 C6 (D 6 (b pOM uE) (j (l pON (l pON (d pOO (g kR kR)))) (O 3 pcD (v (l eX pOP) Qn))))))
abbrev uF:=my 5 21 10
abbrev pOR:=e uF (e uF (e uF (c uF (b uF (a mJ (a g4 g4))))))
abbrev pOS:=f mF CA
abbrev Qo:=my 8 21 13
abbrev pOT:=b (s pOS pOS) (b Qo (b Qo Qo))
abbrev pOU:=my 6 21 9
abbrev Qp:=d nK (b pOU pOU)
abbrev Dd:=e (a W6 iJ) pLW
abbrev n7:=e eB (b PF (b (mz 7 21 4) bR))
abbrev Qq:=b (l (d Qp Qp) (k jP Dd)) (d n7 n7)
abbrev pOV:=j (D 4 (c pOR pOR) (D 2 pOT pOT)) Qq
abbrev pOW:=mr 2 12
abbrev uG:=my 2 12 6
abbrev Qr:=mz 2 12 1
abbrev Qs:=c Qr Qr
abbrev pOX:=e uG Qs
abbrev pOY:=my 2 11 3
abbrev Qt:=a (c pOY pOY) (a bE VN)
abbrev pOZ:=my 4 42 17
abbrev pO0:=b pOZ pOZ
abbrev pO1:=a An PW
abbrev pO2:=S 0 s6 CV
abbrev De:=my 3 42 21
abbrev hE:=b De De
abbrev pO3:=d hE (a jJ jJ)
abbrev pO4:=b pO3 pO3
abbrev pO5:=b (d (f (s g5 g5) (f lV pO1)) (c pO2 pO2)) pO4
abbrev Qu:=a Qk pMT
abbrev pO6:=e bA bR
abbrev uH:=e bA pO6
abbrev pO7:=mz 4 11 2
abbrev Qv:=a (t LX LX) (b pO7 pO7)
abbrev pO8:=a aS cC
abbrev Qw:=a aE aE
abbrev pO9:=y pO8 (a (G 5 bE (G 5 bE MP)) Qw)
abbrev pPA:=x uA pO9
abbrev Df:=my 9 42 23
abbrev Qx:=b Df Df
abbrev Qy:=b Df (b Qx Qx)
abbrev pPB:=D 60 (A 36 (F 18 Qg Qg) (F 18 Qg (B 9 (B 6 (u (b (mz 16 21 7) pN8) (k (b (mz 8 21 3) (e aT pN9)) (e (b Al sZ) (b (mz 5 21 2) Qh)))) (l (k (a (g (d aA (b pOA pOA)) (b pOB pOB)) (b pOC pOC)) pNZ) (u pOE (k Qi (k (c jR jR) pOF))))) (F 6 (b (d pOG (c pOH pOH)) Qj) (l pOK pOK))))) (A 30 (F 15 pOQ pOQ) (D 16 (D 7 pOV pOV) (B 9 (k (w (d (f (c px8 OR) (b (f a8 (e pOW pOX)) (d Qt Qt))) (c pO0 pO0)) pO5) (w pO4 pO5)) (d (c (B 9 (a Qu uH) (C 5 (B 4 (my 4 42 23) (m Qv Qv)) pPA)) Qy) (c Qy Qy)))))
abbrev pPC:=B 51 (C 132 pPB pPB) pNP
abbrev Qz:=b (my 4 9 9) (mz 4 9 4)
abbrev n8:=a Cg kG
abbrev QA:=e fG (e fG m8)
abbrev Dg:=c Bw Bw
abbrev pPD:=S 0 aZ aJ
abbrev QB:=a pPD qM
abbrev pPE:=d QB QB
abbrev pPF:=a aZ aJ
abbrev pPG:=a pPF a1
abbrev pPH:=b (mz 3 19 3) AS
abbrev pPI:=d (b (my 4 39 35) (d pPG pPG)) (e (my 3 39 17) (b (my 3 39 35) (a pPH NB)))
abbrev Dh:=mz 5 19 3
abbrev QC:=b Dh Dh
abbrev pPJ:=a mI mI
abbrev Di:=b qE qE
abbrev pPK:=o aK mM
abbrev uI:=a (a cE pPK) (a e0 e0)
abbrev pPL:=b uI uI
abbrev pPM:=mz 8 19 7
abbrev pPN:=e fG (e fG (e fG QA))
abbrev QD:=e fG pPN
abbrev Dj:=b pPM (b QD QD)
abbrev pPO:=f tP (o lE q4)
abbrev pPP:=c Dh (b QC QC)
abbrev Dk:=c I4 (b lX (e wZ vF))
abbrev Dl:=b tS tS
abbrev pPQ:=c Dl Dl
abbrev pPR:=e iO w8
abbrev pPS:=n (c nP a0) (b pPR pPR)
abbrev pPT:=D 2 (a Dk Dk) (m pPQ (t pPS pPS))
abbrev pPU:=C 6 (l (b (d (d (m (f Qz n8) Zh) (a QA (a Dg Dg))) (d pPE pPE)) (d pPI pPI)) (d (e (j (b Dh QC) (e pzU (a pPJ pPJ))) (a (a Hy (n Di tJ)) (c (a lX lX) (a zF zF)))) (c pPL pPL))) (A 4 (D 2 (c Dj Dj) (b (B 2 (mz 10 19 6) (s pPO pPO)) (c pPP pPP))) (D 2 pPT pPT))
abbrev pPV:=c fG fG
abbrev pPW:=f pPV HI
abbrev pPX:=my 3 78 39
abbrev QE:=a Fz d6
abbrev uJ:=a (a o1 aJ) a1
abbrev pPY:=S 0 dU aJ
abbrev pPZ:=m (f Qz pD4) (s pPY pPY)
abbrev pP0:=k uJ pPZ
abbrev pP1:=b (l ptO (k uJ pP0)) LM
abbrev pP2:=mz 5 39 3
abbrev QF:=mz 3 10 2
abbrev Dm:=d (b QF QF) aA
abbrev pP3:=a Dm Dm
abbrev pP4:=d (b (p uJ (j Bu (a (a yC bJ) aA))) (b pP2 pP2)) (a (a (b Hv K6) (b Dm Dm)) (b pP3 pP3))
abbrev jT:=my 4 11 5
abbrev pP5:=n bQ (v bQ pwL)
abbrev QG:=my 10 11 6
abbrev pP6:=b QG QG
abbrev Dn:=b pP6 pP6
abbrev pP7:=mz 11 20 6
abbrev pP8:=b pP7 pP7
abbrev pP9:=b pP4 (a (g (e jT (g gB (b pP5 pP5))) Dn) (b pP8 pP8))
abbrev Do:=a d0 d0
abbrev Dp:=b CB CB
abbrev pQA:=a a3 b5
abbrev pQB:=a pQA aA
abbrev pQC:=a (d pQB pQB) Yj
abbrev QH:=b pQC pQC
abbrev pQD:=l (d (c (l (my 5 39 24) (a (a (o pcR d0) Do) (a Do Do))) Dp) (c Dp Dp)) (d (c (c pPZ (a (a (c BE BE) lT) (a lT lT))) QH) (c QH QH))
abbrev QI:=B 27 (A 12 pPU pPU) (C 12 (D 6 (D 6 (b (d (f (s pPW pPW) (f pKP (a pn3 gE))) (d (a QB (a BR nK)) (a (a (c NP iU) s6) pyT))) (d (c pPX QE) (e pPX (c QE QE)))) (j pP1 pP1)) (j pP9 pP9)) (A 6 pQD pQD))
abbrev pQE:=a c3 c3
abbrev Dq:=g gD gD
abbrev pQF:=S 0 a4 c1
abbrev pQG:=c pQF pQF
abbrev pQH:=g (g xT (g M8 M8)) (d pQG pQG)
abbrev n9:=v aV wG
abbrev pQI:=o pjX n9
abbrev pQJ:=d JL (o pb5 Ot)
abbrev pQK:=G 3 Y0 Lx
abbrev QJ:=my 9 11 6
abbrev QK:=a c4 c4
abbrev pQL:=a e9 QK
abbrev pQM:=d bR bR
abbrev QL:=my 14 21 12
abbrev QM:=g (k (b bR C0) (j (r tU tU) (b (u cF pQK) (b QJ (b QJ QJ))))) (e pQL (b pQM (b QL (b QL QL))))
abbrev uK:=X 10 0 0 i0 (V l2)
abbrev pQN:=e (a (n (e e3 iX) uK) pL9) FK
abbrev pQO:=d yS yS
abbrev QN:=d pQO pQO
abbrev pQP:=my 8 10 8
abbrev pQQ:=g cL lR
abbrev QO:=my 5 11 4
abbrev pQR:=b QO QO
abbrev QP:=my 7 11 5
abbrev pQS:=d Au (b QP (b QP QP))
abbrev pQT:=b (d (a pQQ q4) pQR) (b pQS pQS)
abbrev pQU:=L 1 pQT pQT
abbrev pQV:=c n2 n2
abbrev QQ:=c aE kY
abbrev pQW:=L 13 (B 6 (l (b (q (a (d (d (c (mr 2 16) vH) (a pQE pQE)) (a Dq Dq)) OC) (f pQH pQH)) (g gX (g pQI (g pQJ pQJ)))) QM) (l QM QM)) (B 6 (E 4 (B 1 (f pQN pQN) (B 1 (my 10 32 28) (a (g (b (g lG QN) (b pQP pQP)) IF) pfF))) (m pQU pQU)) (u Qq (b (l (d n5 (a wG (b (my 8 12 9) (mz 8 12 6)))) (d Dd (d pQV pQV))) (d (e eB (e eB (a (e lD tU) (a QQ QQ)))) t9))))
abbrev pQX:=my 2 21 11
abbrev pQY:=my 7 21 10
abbrev pQZ:=b pQY pQY
abbrev pQ0:=d (W pQX (m aJ (a xC c1))) pQZ
abbrev pQ1:=C 4 pLM (B 4 (e t4 (e t4 (b d9 Qm))) (B 2 pQ0 pQ0))
abbrev QR:=c nB aT
abbrev pQ2:=e nH QR
abbrev pQ3:=c (c (l hD pQ2) pMX) n7
abbrev pQ4:=F 9 (B 4 pQ1 pQ1) (w (w pQ3 pQ3) Qq)
abbrev pQ5:=g NZ NZ
abbrev pQ6:=o (g (a q9 kG) qB) pQ5
abbrev pQ7:=d (B 1 pQ6 pQ6) pK8
abbrev pQ8:=B 2 pQ7 pQ7
abbrev hF:=my 3 21 12
abbrev QS:=a dH iJ
abbrev pQ9:=e hF (c hF QS)
abbrev pRA:=d pQ9 (b C8 C9)
abbrev pRB:=a pRA pRA
abbrev pRC:=my 3 42 16
abbrev pRD:=b pRC pRC
abbrev pRE:=m aX BL
abbrev pRF:=b p4 p4
abbrev pRG:=my 4 11 6
abbrev QT:=my 6 21 14
abbrev pRH:=e (T 1 pRF (c (f cD (n cA gL)) (b pRG pRG))) (b QT (d QR QR))
abbrev pRI:=B 1 pRH pRH
abbrev pRJ:=m aX (f IM IM)
abbrev pRK:=m dB pRJ
abbrev pRL:=a lK cS
abbrev pRM:=c (my 2 42 28) Cx
abbrev pRN:=my 7 42 14
abbrev QU:=my 9 42 21
abbrev pRO:=b QU QU
abbrev jU:=d cP uH
abbrev pRP:=a jU jU
abbrev QV:=d hC hC
abbrev pRQ:=g Yn (g QV QV)
abbrev pRR:=B 2 (b (d (q (k pK3 (f pRK (f a5 pRL))) pK4) (d pRM (b pRN pRN))) (d pRO pRP)) (m C5 (B 1 pRQ pRQ))
abbrev QW:=f aJ i9
abbrev pRS:=my 10 21 9
abbrev Dr:=b pRS pRS
abbrev pRT:=d (d (E 1 n3 QW) (d jR jR)) Dr
abbrev pRU:=B 1 pRT pRT
abbrev pRV:=B 2 pRU pRU
abbrev pRW:=a (G 1 (g d1 d1) (d (n k9 e9) pPK)) (d jJ jJ)
abbrev pRX:=B 1 pRW pRW
abbrev Ds:=a pPF m9
abbrev pRY:=my 2 19 4
abbrev pRZ:=e (a (c pRY pRY) tF) (c Ds Ds)
abbrev QX:=d aT aT
abbrev pR0:=u (d (d (c (f pPD sU) Ds) pRZ) (d pxC (e Ds pRZ))) (u (d bR (d QX QX)) (d (d (k qN PL) dD) eC))
abbrev pR1:=B 4 pR0 pR0
abbrev pR2:=d uI uI
abbrev pR3:=a e9 e9
abbrev pR4:=my 2 11 2
abbrev jV:=a dW (c pR4 pR4)
abbrev pR5:=my 2 12 9
abbrev QY:=a eQ (c pR5 (c Qr uG))
abbrev Dt:=a An e2
abbrev pR6:=a (o cH qR) (b (mz 3 12 1) (my 3 12 4))
abbrev pR7:=f V9 pR6
abbrev QZ:=q pR2 (q uI (s pR7 pR7))
abbrev pR8:=g PA N8
abbrev Du:=g BD i8
abbrev Q0:=d fC t7
abbrev pR9:=my 10 11 5
abbrev pSA:=mr 2 20
abbrev pSB:=d (f (e pSA (e mK qM)) (a (a xV lJ) (e uG NN))) (a d9 pLV)
abbrev pSC:=a (d (a Ft pOX) pQZ) eC
abbrev pSD:=s pSC pSC
abbrev pSE:=a Cl Cl
abbrev pSF:=b fQ aL
abbrev jW:=e fY jQ
abbrev pSG:=o pSF jW
abbrev pSH:=d pSG pSG
abbrev pSI:=g pMH (g (b pSE pSE) (g pSH pSH))
abbrev jX:=my 9 21 13
abbrev pSJ:=e By (e By (e By (d Bz (d Bz Bz))))
abbrev pSK:=k (b jX (b jX (o (e bT VW) pSJ))) pL4
abbrev pSL:=my 2 21 9
abbrev pSM:=c pSL pSL
abbrev hG:=a cP pSM
abbrev Dv:=c hG hG
abbrev pSN:=c Dv Dv
abbrev pSO:=a mW mW
abbrev pSP:=c Dv pSO
abbrev Q1:=my 3 6 4
abbrev pSQ:=n GZ (d gB gB)
abbrev pSR:=a (c (e (a zS (b oL (b Q1 Q1))) Pb) Cf) (r pSQ (b pu0 pSQ))
abbrev pSS:=mz 21 21 12
abbrev pST:=my 8 10 6
abbrev pSU:=a (b pST pST) t7
abbrev pSV:=d pSU pSU
abbrev pSW:=o (s pSR pSR) (b (b (g bR pQM) (b pSS pSS)) (g (a (v qW d8) (b QK QK)) (b pSV pSV)))
abbrev pSX:=a pN3 nX
abbrev Dw:=g nS nS
abbrev pSY:=my 4 10 9
abbrev uL:=b m5 AD
abbrev Q2:=e m5 (c m5 uL)
abbrev oA:=G 1 Dw (g (t pSY (n (E 1 cR k3) (c w5 FI))) (g Q2 Q2))
abbrev Dx:=a (a (n (n pB MZ) Q2) CT) eA
abbrev pSZ:=c (c jV gY) mW
abbrev pS0:=o (g xP lP) pQ5
abbrev pS1:=a GQ pLC
abbrev pS2:=my 20 42 23
abbrev pS3:=b pS2 pS2
abbrev pS4:=u (F 2 pSW pSW) (b (k (e pSO (b pSX pSX)) (s (f oA oA) (d Dx (a pSZ pSZ)))) (d (d (a (b pS0 pS0) (e (my 4 21 7) (d pS1 pS1))) (b PT PT)) (b pS3 pS3)))
abbrev pS5:=e pJ (e pJ (a jD (e BF EO)))
abbrev Q3:=e pMK (a PP PP)
abbrev pS6:=a hC hC
abbrev pS7:=my 18 21 13
abbrev Q4:=d cP nX
abbrev pS8:=g dF b1
abbrev pS9:=f cD pS8
abbrev pTA:=my 8 10 4
abbrev pTB:=b pTA pTA
abbrev pTC:=a pTB t7
abbrev Q5:=c aT (b s0 s0)
abbrev pTD:=b qY qY
abbrev pTE:=my 2 42 27
abbrev pTF:=e uG CM
abbrev pTG:=a (r FN FN) (b pTF (d p6 p6))
abbrev pTH:=d (a (e (f M6 pS9) (b pTC pTC)) (e Q5 (a (e lH OU) (v (Z 12 0 0 (U (V (U dL))) (c pTD pTD)) (b pxV (b MT MT)))))) (e (e pTE (a n2 n2)) (a (d pTG pTG) (b Q3 Q3)))
abbrev pTI:=a Pr Pr
abbrev pTJ:=g f4 plF
abbrev pTK:=o (n pB (Z 10 0 0 (U (V (U cI))) (V (U cI)))) (e (my 4 7 3) (n pD k4))
abbrev pTL:=a kF kF
abbrev pTM:=a pTL (b Bf Bf)
abbrev pTN:=c xK KG
abbrev jY:=mz 6 6 5
abbrev pTO:=my 10 21 11
abbrev pTP:=b pTO pTO
abbrev pTQ:=b pTP pTP
abbrev pTR:=my 19 84 42
abbrev Q6:=my 2 84 42
abbrev Q7:=mr 2 21
abbrev pTS:=t Q7 Q7
abbrev pTT:=my 10 84 42
abbrev Dy:=b jE (g sC Lo)
abbrev Dz:=a (d (b eT bF) v4) (g Dy (v xX (r dZ dZ)))
abbrev pTU:=d Dz Dz
abbrev pTV:=o (d Dz pTU) (g Dz (d (b s0 aT) pTU))
abbrev Q8:=c De hE
abbrev Q9:=c hE hE
abbrev pTW:=b (mz 4 42 3) (d n4 n4)
abbrev pTX:=d Q9 (e hE (e De pTW))
abbrev pTY:=b (C 7 (b pTR pTR) (d (C 4 (p Q6 (a (a PL (b (mz 3 21 3) (my 3 21 21))) (b (mz 3 42 3) (my 3 42 42)))) (C 4 (c Q6 Q6) (A 4 (b (my 4 42 42) (mz 4 42 4)) (A 4 (b (my 4 21 21) (mz 4 21 4)) (q pTS pTS))))) (b pTT pTT))) (a (g pTV pTV) (d (d (e pRM (d Q8 Q8)) pTX) (d (b QU pRO) pTX)))
abbrev qYA:=B 168 (F 101 (D 51 QI QI) (D 50 QI (A 25 pQW pQW))) (B 35 (F 66 (F 33 (F 17 pQ4 pQ4) (C 18 (B 7 (A 4 pQ8 pQ8) (C 4 (l pRB (b (k pRD (d (f (m a5 pRE) (a q2 eJ)) pRD)) pRB)) (m pRI pRI))) (B 9 pRR pRR))) (B 33 (F 16 (C 9 (A 4 pRV pRV) (C 4 (c (c (x uA pPA) (b PR PR)) (a Da Da)) (B 2 pRX pRX))) (B 8 pR1 pR1)) (B 15 (B 9 (F 4 (F 2 (k pR2 (k (a pR3 (e jV QY)) (p (a (a fN a7) m9) (m (f Jj n8) (f Dt Dt))))) QZ) (F 2 QZ QZ)) (F 4 (C 4 (f (g pR8 pR8) (d (a (g pC6 Du) (g Du Du)) (a Q0 (b pR9 pR9)))) (q pSB pSB)) (q pSD pSD))) (F 9 (u pSI pSI) (k (j pSK pSK) (d (k pSN (e (m (a pZ bU) (m bU (m b4 (W iO BL)))) pSN)) (d pSP pSP))))))) (B 21 (F 7 pS4 pS4) (B 14 (u (F 2 (q (b (a (g pS5 pS5) (d Q3 (d pS6 pS6))) (a (b pS7 pS7) Q4)) (m C5 (s oA oA))) (s pTH pTH)) (F 1 (q pTI (m C5 (F 2 (a Dw Dw) (F 2 (b pTJ pTJ) (s pTK pTK))))) (s pTI (d (s (a pTM pTM) (f G9 (f (b HX c7) (g (r (n xI pTN) (c f6 f6)) (X 6 0 0 jY (V (g AL AL))))))) (a pTQ pTQ))))) (C 7 pTY pTY))))
abbrev DA:=e r6 Ak
abbrev DB:=e r6 DA
abbrev pTZ:=a DB DB
abbrev Ra:=my 5 7 2
abbrev pT0:=f Zd (d (G 1 gD (b (mr 5 7) Ra)) (o a0 y3))
abbrev pT1:=b dE CU
abbrev pT2:=b dE PK
abbrev DC:=a nX gX
abbrev Rb:=S 0 g5 b3
abbrev oB:=my 2 42 21
abbrev pT3:=c (mz 2 42 1) oB
abbrev pT4:=l (b DC DC) (l DC (b (s (q pMM (t Rb Rb)) (d (c Rb n4) (c pT3 n4))) DC))
abbrev pT5:=C 6 (b (b (q (d (f P8 (f a8 (a pD2 b4))) pTZ) (f pT0 pT0)) (a pT1 pT1)) (a pT2 pT2)) (w pT4 pT4)
abbrev pT6:=A 9 pT5 pT5
abbrev DD:=b t3 Pq
abbrev Rc:=b DD DD
abbrev pT7:=b t3 (b Rc Rc)
abbrev pT8:=a pT7 pT7
abbrev pT9:=b t3 Rc
abbrev pUA:=a pT9 pT9
abbrev pUB:=a DD DD
abbrev jZ:=my 19 84 44
abbrev pUC:=mz 4 21 2
abbrev pUD:=b pUC pUC
abbrev pUE:=a Qv pUD
abbrev pUF:=e (my 2 42 42) (e (mz 2 42 2) zN)
abbrev DE:=my 3 11 7
abbrev pUG:=j gT Kw
abbrev pUH:=p DE pUG
abbrev pUI:=a (a bL c1) Qs
abbrev fH:=my 5 11 6
abbrev pUJ:=b fH XM
abbrev pUK:=a (o (c c5 aK) g4) pUJ
abbrev pUL:=m (d (j Oe pUH) (e (my 3 21 17) (b (my 4 21 11) (c pUI pUI)))) (s pUK pUK)
abbrev DF:=d gU G0
abbrev DG:=u gX (k n5 (j DF (u iS qH)))
abbrev pUM:=my 21 33 17
abbrev DH:=d cP tZ
abbrev uM:=o DH (g dD Q4)
abbrev Rd:=b pUM uM
abbrev Re:=b DG Rd
abbrev DI:=e aV iG
abbrev uN:=v aV DI
abbrev pUN:=b t2 pLY
abbrev pUO:=c IC IC
abbrev pUP:=v fO (g pUO pUO)
abbrev pUQ:=d (a iP IH) (a pUP pUP)
abbrev pUR:=b pUQ pUQ
abbrev Rf:=mz 6 21 4
abbrev pUS:=b QT Rf
abbrev pUT:=e fE pUS
abbrev pUU:=e Cy pUT
abbrev pUV:=mz 9 21 5
abbrev j0:=e bA tZ
abbrev pUW:=F 2 (b Re (b pUM (b uM uM))) (F 2 (b (d (e d7 (e d7 Bs)) (a uN (g zT zT))) (g (r pUN pUN) (b pUR pUR))) (c (B 1 oA oA) (c (b pUU (b pUV j0)) (b pUV (b j0 j0)))))
abbrev pUX:=x pUW pUW
abbrev qYJ:=D 20 (E 19 (a pT8 pT8) (D 19 (a pUA pUA) (B 19 (a pUB pUB) (B 19 (b jZ jZ) (B 19 jZ (B 19 jZ (B 19 jZ (B 19 jZ (B 19 jZ (C 10 (C 5 (B 4 (my 4 84 44) (m pUE pUE)) (x (my 5 84 44) (a pO9 pUF))) (y pUL pUL))))))))))) (A 10 pUX pUX)
abbrev pUY:=g bV bV
abbrev pUZ:=B 1 dR (n iY pUY)
abbrev pU0:=f (r xR xR) (v pUZ (c sX sX))
abbrev Rg:=t pU0 pU0
abbrev pU1:=F 4 (q (b pUU Pj) Rg) (q Rg Rg)
abbrev Rh:=d aT nX
abbrev DJ:=b Rh Rh
abbrev pU2:=j (c gU gU) (a (L 3 c3 k5) mQ)
abbrev pU3:=d (d (w g9 pU2) eA) uD
abbrev Ri:=u DJ pU3
abbrev pU4:=a (a aS poK) FZ
abbrev Rj:=c (my 5 39 21) (b pU4 pU4)
abbrev pU5:=my 2 19 6
abbrev pU6:=c LI sQ
abbrev pU7:=D 12 (B 6 pU1 pU1) (B 6 (l Ri Ri) (l Ri (k (c Rj Rj) (p Rj (b (p (a (c pU5 pU5) gF) (m (f Qz Dt) (f n8 n8))) (c pU6 pU6))))))
abbrev pU8:=L 24 pU7 pU7
abbrev pU9:=A 48 pU8 pU8
abbrev pVA:=g (g (g (o pt0 fT) cE) pTB) (o jO (g fC QV))
abbrev pVB:=d i7 i7
abbrev pVC:=mz 6 6 2
abbrev pVD:=mz 10 18 4
abbrev pVE:=mz 6 18 3
abbrev oC:=d cJ (b pVE pVE)
abbrev Rk:=e bW pKV
abbrev pVF:=g Rk PA
abbrev pVG:=mz 10 16 5
abbrev Rl:=b pVG pVG
abbrev pVH:=my 5 65 8
abbrev pVI:=B 2 (j (F 1 pVA pVA) (g (u pVB (k i7 (j (b pVC pVC) pQK))) (g (b pVD pVD) oC))) (q (a (a pVF Rl) (d cZ cZ)) (q (b pVH pVH) (W KT (t O2 O2))))
abbrev Rm:=Y 35 0 0 Cx (U dC)
abbrev Rn:=e dC Rm
abbrev pVJ:=a eC (e Cy pOL)
abbrev Ro:=c dC dC
abbrev pVK:=d Ro Ro
abbrev pVL:=e dC Rn
abbrev pVM:=b (my 4 11 11) (mz 4 11 4)
abbrev pVN:=a pKQ pVM
abbrev pVO:=W pQX pVN
abbrev pVP:=my 2 10 2
abbrev uO:=a (c pVP pVP) fC
abbrev pVQ:=p uO MH
abbrev pVR:=d pVQ (a e0 pP)
abbrev pVS:=F 7 (d (d Rn pVJ) (d pVK pVK)) (C 7 (e dC (e dC (e dC (e dC pVL)))) (C 7 pVL (j (q pVO pVO) pVR)))
abbrev pVT:=t Dx Dx
abbrev pVU:=q pVT pVT
abbrev DK:=a n1 n1
abbrev pVV:=my 8 42 15
abbrev Rp:=d b3 b3
abbrev pVW:=my 9 21 7
abbrev pVX:=b pVW pVW
abbrev DL:=d rP rP
abbrev pVY:=b (my 10 33 18) DL
abbrev DM:=b (my 5 33 18) rP
abbrev DN:=a nF nF
abbrev Rq:=n cH (c Q1 oM)
abbrev pVZ:=c Dx (c Ro (a Q5 Q5))
abbrev pV0:=e d7 (e d7 g6)
abbrev pV1:=e bA QX
abbrev pV2:=d aT pV1
abbrev pV3:=f (f a7 B0) (f a7 fB)
abbrev Rr:=mz 3 7 1
abbrev pV4:=b Rr Rr
abbrev pV5:=v (n aF (c Rr pV4)) (b z2 (d (n cB pjQ) iL))
abbrev pV6:=C 7 (s pVZ pVZ) (B 7 (a (d pV0 (d Bs pV0)) (d pV1 pV2)) (d (B 7 (my 8 42 28) (k (D 2 pV3 pV3) pML)) (a (o (g fX Fw) pV5) (o (v eT iW) pV5))))
abbrev Rs:=A 18 (F 9 (C 4 pVU pVU) (B 6 (q (d (d (e (f s7 (T 1 aM (S 0 Gw aR))) DK) (d DK DK)) (b pVV pVV)) (m (d (d Rp Rp) pVX) (q poP (m Hd (F 2 qB (F 2 q3 (q c1 (W bK ZC)))))))) (u (k pVY (k DM (e tO (a (a DN DN) (a DN m0))))) (k pVY (k DM (c (f (f Rq Rq) (a Rq (c eT z4))) (c (my 3 33 18) eP))))))) (F 9 pV6 pV6)
abbrev Rt:=B 35 Rs Rs
abbrev pV7:=B 140 (B 70 (B 35 (A 14 (C 7 pVI pVI) (B 7 pVS pVS)) Rs) Rt) (B 70 Rt Rt)
abbrev pV8:=my 8 11 3
abbrev pV9:=my 16 21 8
abbrev pWA:=d g9 pN4
abbrev pWB:=g (g (F 1 pn7 (g (g xT pJS) (b pV8 pV8))) (b pV9 pV9)) (g pWA pWA)
abbrev pWC:=B 1 pWB pWB
abbrev pWD:=a B1 qN
abbrev Ru:=a Gb iJ
abbrev pWE:=a xW Qw
abbrev pWF:=my 5 84 47
abbrev pWG:=b pWF pWF
abbrev Rv:=b pWG pWG
abbrev Rw:=c Rv Rv
abbrev pWH:=v b7 bN
abbrev pWI:=b pWH (c i6 i6)
abbrev Rx:=a iD (g pWI pWI)
abbrev pWJ:=d (e pVQ Rx) PG
abbrev pWK:=E 1 iO peS
abbrev pWL:=f P8 (f bU (a pWK b4))
abbrev pWM:=a jP jP
abbrev Ry:=a vW aH
abbrev Rz:=mz 4 11 1
abbrev pWN:=b Rz Rz
abbrev pWO:=a Nn (b Rz pWN)
abbrev pWP:=d (c (m (a (a tD hN) a8) (W (my 2 22 18) (m Ry pRE))) (a pWO pWO)) (c (d hG hG) (a pNW mW))
abbrev pWQ:=my 4 42 12
abbrev DO:=b pWQ pWQ
abbrev RA:=a dD dD
abbrev pWR:=my 6 21 7
abbrev RB:=a d9 (b pWR pWR)
abbrev pWS:=C 9 (l (j pWJ pWJ) (b (s (s pWL pWL) (f (a xE xE) (e (a fB kZ) (a pIW P7)))) (d pWM pWM))) (w (l pWP pWP) (c (w (c DO DO) (l (my 4 42 30) (c (f (m aA pRJ) puB) (e pTE DK)))) (c (e oB RA) (c RB (b RB RB)))))
abbrev pWT:=e e8 (e d2 (e d2 (e d2 (c d2 (b d2 Wl)))))
abbrev pWU:=b (b Nx (b Ob q8)) pWT
abbrev pWV:=b (l Ob Nx) (d J2 (e r1 (e r0 Wk)))
abbrev pWW:=B 6 (u Pz (c pLI (b pLJ (b CG pLL)))) (p pWU (w pER pWV))
abbrev RC:=my 5 42 24
abbrev pWX:=b RC RC
abbrev RD:=my 4 42 18
abbrev RE:=j aA pw9
abbrev pWY:=k (a t6 t6) (k (b pWX pWX) (p RD (c (p (my 2 42 39) (a RE Ni)) CW)))
abbrev pWZ:=l pWY pWY
abbrev DP:=my 2 42 30
abbrev pW0:=f (s Mc Mc) (f lV (f e2 (e cM f6)))
abbrev RF:=d hE (d t0 t0)
abbrev RG:=a h4 (a i8 i8)
abbrev pW1:=a RG RG
abbrev RH:=my 2 42 36
abbrev DQ:=a pQA iJ
abbrev RI:=a pSM uO
abbrev RJ:=Y 33 0 0 (a s7 pI9) (U RI)
abbrev pW2:=c RJ RJ
abbrev RK:=my 9 42 27
abbrev RL:=b RK RK
abbrev pW3:=b jX jX
abbrev pW4:=b pW3 (b jX (b jX (o DI (o bF Hh))))
abbrev pW5:=c CV Qt
abbrev pW6:=b YL M9
abbrev pW7:=c p6 p6
abbrev pW8:=a (v (Z 12 0 0 (U (V (U dL))) i2) pW6) (e (a bN bN) (c pW7 pW7))
abbrev RM:=e pxD jS
abbrev pW9:=Z 20 0 0 (U (V (U pF))) lZ
abbrev DR:=b yJ yJ
abbrev DS:=mz 6 6 1
abbrev DT:=b DS DS
abbrev pXA:=e (c Al RM) (a (r pW9 pW9) (v (r aS DR) (X 30 0 0 (V DS) (b DT DT))))
abbrev pXB:=d (f jK (T 1 aM (c pOW uG))) (a d9 pJZ)
abbrev RN:=my 6 42 21
abbrev pXC:=b RN RN
abbrev pXD:=b pXC pXC
abbrev pXE:=c pXD pXD
abbrev pXF:=D 4 (B 2 (b pJV Pm) (b (s pXB pXB) Pm)) (b (B 4 pJX pJ2) (d pXE pXE))
abbrev pXG:=e (f tS (o c5 iK)) Rx
abbrev pXH:=t pXG pXG
abbrev pXI:=D 2 pXH pXH
abbrev pXJ:=mz 6 7 1
abbrev pXK:=a (G 1 Pp (F 1 fP (o pGK (b pXJ pXJ)))) eC
abbrev pXL:=B 1 pXK pXK
abbrev pXM:=f aJ fB
abbrev pXN:=a bR bR
abbrev RO:=d hE pXN
abbrev pXO:=A 7 (A 4 pXI pXI) (w (B 2 pXL pXL) (b (b (k (a xQ (e (my 2 22 20) (a aA (a cS cS)))) (p (a b3 (a Xm Qs)) (f (t pXM pXM) (f CY (a Cg w8))))) RO) (b RO RO)))
abbrev pXP:=D 15 pXO pXO
abbrev pXQ:=m b5 BL
abbrev pXR:=m a5 pXQ
abbrev pXS:=my 5 84 48
abbrev pXT:=b pXS pXS
abbrev pXU:=b pXT pXT
abbrev RP:=my 11 21 9
abbrev pXV:=b RP RP
abbrev pXW:=b RP (b pXV pXV)
abbrev pXX:=a pXW pXW
abbrev pXY:=a pXX pXX
abbrev DU:=my 5 84 51
abbrev RQ:=e b3 g6
abbrev RR:=my 11 84 33
abbrev pXZ:=b RR RR
abbrev pX0:=d (c DU (b DU (b DU (b DU (a (a (a fP fP) FZ) (a RQ RQ)))))) (b RR (b pXZ pXZ))
abbrev hH:=my 9 21 11
abbrev DV:=b hH hH
abbrev uP:=my 9 21 10
abbrev RS:=b uP uP
abbrev RT:=b RS RS
abbrev pX1:=c uP (b RT RT)
abbrev pX2:=c tE tE
abbrev pX3:=b (g (a xV oS) zJ) (d BO BO)
abbrev pX4:=B 2 (g pX2 pX2) (F 1 pX3 pX3)
abbrev RU:=a q9 dX
abbrev pX5:=d Of Of
abbrev pX6:=g (g RU pFQ) (d pX5 pX5)
abbrev pX7:=d lV lV
abbrev pX8:=g pX7 pX7
abbrev RV:=n dV g7
abbrev pX9:=a KQ KQ
abbrev pYA:=d qS qS
abbrev pYB:=g pYA pYA
abbrev RW:=d Zg (g aE (b Gv Gv))
abbrev pYC:=g (b xX xX) aE
abbrev RX:=a (B 1 pEV RW) (v (n cX nA) (b (mz 8 8 4) (g o8 pYC)))
abbrev pYD:=my 7 9 3
abbrev pYE:=d f1 f1
abbrev pYF:=g pYE pYE
abbrev pYG:=b pYF pYF
abbrev pYH:=o (b plV (g aZ (b pYD pYD))) pYG
abbrev pYI:=b nY (b nY hC)
abbrev pYJ:=e Q7 cP
abbrev pYK:=t pYJ pYJ
abbrev RY:=D 2 pUD pYK
abbrev pYL:=f (g h1 h1) (n (c gO vL) (g qW qW))
abbrev pYM:=q (e DA (b (e n3 (a zT (g (g dI dI) pJU))) bR)) (s pYL pYL)
abbrev pYN:=B 2 pYM pYM
abbrev pYO:=F 17 (B 9 (g (E 9 (b DV DV) (D 9 DV (B 9 hH (B 9 hH (B 9 hH (B 9 hH (B 9 hH (A 9 G6 (F 9 eV (E 9 iE pmG)))))))))) (c pX1 pX1)) (E 5 (m pX4 pX4) (w (b (f pX6 pX6) (b (my 10 32 24) (a pX8 pX8))) (b (d (c (f (f rF rF) Kf) ppH) (a (a pUY RV) pX9)) (a pYB pYB))))) (L 8 (D 6 (c (D 2 RX (B 1 RX RX)) (b pYH pYH)) (D 4 (B 2 (o (X 20 0 0 (mz 10 10 8) (V (d Be Be))) (d pYI pYI)) (q eA RY)) (D 4 jM (D 2 RY RY)))) (B 4 pYN pYN))
abbrev RZ:=my 7 42 21
abbrev R0:=b RZ (b RZ RZ)
abbrev pYP:=b pVJ (e (b RN Rn) (b R0 R0))
abbrev pYQ:=a (c oB oB) dC
abbrev pYR:=m aA pXQ
abbrev pYS:=W RH (m DQ pYR)
abbrev pYT:=a n2 aT
abbrev pYU:=f pXR (a H0 eJ)
abbrev pYV:=C 7 (b (a Rm Rm) (d pYQ pYQ)) (j (E 4 (a GG (a lI pTF)) (D 2 pYS pYS)) (b (k pYT pYU) (d pT3 (a sZ sZ))))
abbrev pYW:=C 14 (a pYP pYP) (B 7 pYV pYV)
abbrev pYX:=B 14 pYW pYW
abbrev R1:=Z 1 0 0 (V (U wB)) (U (V (U wB)))
abbrev pYY:=g Dy Dy
abbrev pYZ:=o R1 Dy
abbrev pY0:=o W3 (g pYZ pYZ)
abbrev pY1:=a (b NY NY) a0
abbrev pY2:=d pY1 pY1
abbrev pY3:=a q5 q5
abbrev pY4:=c (g (d (c (o XY bN) pNU) pTL) (b pY2 pY2)) (n (b Od Od) (c (e (c BF BF) (c pY3 pY3)) (n Nc Nd)))
abbrev pY5:=t eG (n pK (c oL cS))
abbrev pY6:=g (b bO FP) (Z 15 0 0 (U (V (U fQ))) (V (U Di)))
abbrev pY7:=my 5 10 4
abbrev pY8:=a pY6 (c pY7 Dl)
abbrev pY9:=d (m (e Ow pCU) (O 2 (n hV pHD) (t pY5 pY5))) (d pY8 pY8)
abbrev pZA:=mz 4 15 1
abbrev pZB:=o oS f5
abbrev pZC:=mz 4 9 1
abbrev pZD:=a (b pZA pZA) (a pZB (b pZC pZC))
abbrev pZE:=a Wu (b (mz 4 18 1) (c Bb Bb))
abbrev pZF:=my 3 16 14
abbrev pZG:=r jW jW
abbrev DW:=r pZG pZG
abbrev pZH:=j (g DW DW) (u DW (b (g (p iC J5) Mj) JA))
abbrev R2:=L 12 (B 6 (b (b DG uM) (b uM (g (d (a fX (a R1 R1)) (g (g f0 f0) (g pYY pYY))) (d pY0 pY0)))) (l Re Re)) (D 6 (F 4 (F 1 pY4 pY4) (B 2 pY9 pY9)) (w (w pWT (l q8 (k (c pZD pZD) (w pZE (a (w pZF (l pZF (a pe9 bG))) (b O5 O6)))))) (w OI pZH)))
abbrev DX:=my 16 21 7
abbrev pZI:=a (a lE f5) pWN
abbrev pZJ:=s pZI pZI
abbrev R3:=my 5 21 14
abbrev pZK:=b R3 R3
abbrev pZL:=b pZK pZK
abbrev pZM:=c pZL pZL
abbrev pZN:=my 11 21 14
abbrev pZO:=b pZN pZN
abbrev pZP:=b pZO pZO
abbrev pZQ:=b pZP pZP
abbrev pZR:=mz 10 12 8
abbrev pZS:=g (b pZR pZR) (g hB hB)
abbrev pZT:=d Ai (a (g qP G0) (b I5 (mz 10 11 10)))
abbrev pZU:=mz 9 9 8
abbrev pZV:=X 9 0 0 pZU (V (b n9 n9))
abbrev R4:=e (c eZ eZ) gB
abbrev pZW:=b uP RS
abbrev pZX:=a (a ZY OO) tH
abbrev pZY:=b nU nU
abbrev pZZ:=S 0 i2 i2
abbrev pZ0:=S 0 lZ lZ
abbrev pZ1:=c dF c3
abbrev pZ2:=f pl8 (f J1 (a pZ1 AA))
abbrev pZ3:=d y5 y5
abbrev pZ4:=r xU xU
abbrev DY:=l nT zP
abbrev j1:=r bV bV
abbrev pZ5:=my 16 21 6
abbrev pZ6:=my 8 21 6
abbrev pZ7:=d nW uE
abbrev pZ8:=b (F 2 (b pZ5 pZ5) (q (b pZ6 pZ6) (d (W r6 (f dU B0)) (a Gg (d Me Me))))) (g (b DX (b DX DX)) pZ7)
abbrev qY5:=A 42 (L 21 R2 R2) (L 21 R2 (L 11 (L 6 (c (b (B 4 DX (q pZJ pZJ)) (d pZM pZM)) (c pZQ pZQ)) (l (b (d (p (c uO uO) (a (n (H 2 pB pyL) (e m5 (c AD AD))) Pv)) (b pZS pZS)) (b pZT pZT)) (k (a (r pZV pZV) (c (mz 9 11 4) (c PQ (r R4 (r (b s8 (g (S 0 cU b6) (b Ra Ra))) (b pxU (b s8 (b s8 s8)))))))) (c (b (k QY (p jV (m Dt (t fB fB)))) pZW) (a (v Gq (c w2 w2)) (b JI (b JJ JJ))))))) (B 4 (E 5 (D 2 pFH (b (s pZX pZX) (d Cv Cv))) (D 5 (a (d (c tT (b Ch Ch)) (c nU (b pZY pZY))) (g (b XF (d pZZ pZZ)) (d pZ0 pZ0))) (p (t pZ2 pZ2) (j (b pZ3 pZ3) (j (r pZ4 pZ4) (r (r DY xU) (r j1 j1))))))) (B 2 pZ8 pZ8))))
abbrev pZ9:=b CO CO
abbrev p0A:=o (e (n gH PH) (b iL iL)) pYG
abbrev p0B:=b (d t1 t1) Dw
abbrev p0C:=r qU DW
abbrev DZ:=a rT (a (r mI mI) pHZ)
abbrev R5:=b r5 pn0
abbrev p0D:=e (my 3 21 11) (b (my 4 21 17) (d PV PV))
abbrev p0E:=d (p r6 Al) DB
abbrev D0:=c C8 Qd
abbrev p0F:=d D0 D0
abbrev p0G:=L 6 (c (c (w Qf (b (d (j (a yI yI) poV) (c pZ9 pZ9)) Qf)) (b p0A p0A)) (v (r p0B p0B) (r p0C p0C))) (l (l (d (b hH DV) (d DZ DZ)) (k R5 (b pVR (d p0D p0D)))) (k (b (b jX pW3) pW4) (b (l nZ (l nZ p0E)) p0F)))
abbrev p0H:=my 12 21 12
abbrev p0I:=b p0H p0H
abbrev R6:=b pU3 (d (a (b Am Am) (e CF (e CF (e CF Pv)))) (b p0I p0I))
abbrev p0J:=my 4 42 27
abbrev p0K:=f pRK pBL
abbrev p0L:=p DP p0K
abbrev p0M:=my 4 42 15
abbrev p0N:=b p0M p0M
abbrev p0O:=v (v iI qA) pW6
abbrev p0P:=a (a p0O p0O) pW8
abbrev p0Q:=e CQ Rx
abbrev p0R:=a p0Q p0Q
abbrev R7:=c (mz 5 21 3) eA
abbrev p0S:=l R6 (d (c (e (j (b vM (g d0 d0)) (G 3 h1 (w psJ (w Dc (l Dc qG))))) R7) CH) (c CH CH))
abbrev p0T:=D 21 (F 9 p0G p0G) (D 12 (l (j R6 R6) (d (c (c (l p0J (l p0J p0L)) (c p0N p0N)) (c p0P p0P)) (c p0R p0R))) (A 6 p0S p0S))
abbrev p0U:=my 8 21 7
abbrev R8:=b p0U p0U
abbrev p0V:=my 17 21 7
abbrev p0W:=b p0V p0V
abbrev R9:=my 16 21 10
abbrev p0X:=b R9 R9
abbrev Sa:=F 2 (g (d R8 (e fE (e fE (d b3 Rp)))) p0W) (F 2 p0X (q pN5 (m DF (g (s iQ iQ) (e kT x4)))))
abbrev Sb:=my 16 42 17
abbrev p0Y:=b Sb (b Sb Sb)
abbrev Sc:=my 8 42 17
abbrev Sd:=b Sc (b Sc Sc)
abbrev Se:=e bZ rD
abbrev p0Z:=e mX Au
abbrev p00:=mz 9 21 6
abbrev p01:=k p0Y (k Sd (a (j Se (k p0Z pN6)) (b p00 uH)))
abbrev Sf:=l Sa p01
abbrev Sg:=x Sf Sf
abbrev Sh:=j gE (j JE GP)
abbrev p02:=F 1 (b (g tQ tQ) (o pKK pz3)) (g pL0 (c CT CT))
abbrev Si:=e bK gI
abbrev p03:=a (n vK Si) (e Xx (a Mz Mz))
abbrev p04:=b p03 p03
abbrev Sj:=my 5 10 6
abbrev p05:=e vK JE
abbrev p06:=b (mr 3 11) rS
abbrev oD:=my 5 21 11
abbrev p07:=q (c p04 p04) (c (m (b Sj (g p05 p05)) (W rS (t p06 p06))) (c oD (b oD (b oD pO8))))
abbrev p08:=mz 21 39 13
abbrev D1:=b p08 p08
abbrev p09:=b D1 D1
abbrev p1A:=a (a YE dW) pBG
abbrev p1B:=my 10 39 15
abbrev p1C:=e oB pXN
abbrev Sk:=d p1C pRP
abbrev Sl:=my 2 42 24
abbrev p1D:=p Sl (f (s QW QW) (f gE pO1))
abbrev p1E:=b CZ CZ
abbrev p1F:=my 9 42 18
abbrev p1G:=b p1F p1F
abbrev p1H:=p Sl pYU
abbrev p1I:=e hE pTW
abbrev Sm:=a (a hZ JL) CV
abbrev p1J:=b Sj nS
abbrev p1K:=my 2 6 1
abbrev p1L:=c p1K p1K
abbrev Sn:=e p1L qR
abbrev So:=my 5 42 19
abbrev p1M:=k (b (e Sm pTZ) R0) (t (f (f p1J (t (o (n cR cI) AM) (o (v e3 Ay) j1))) (f p1J (c (o Hn c4) (n (Z 6 0 0 (U (V (U cX))) iH) Fc)))) (c (a (a (o gO Sn) (a Sn Sn)) dD) (b So (b So So))))
abbrev p1N:=l p1M p1M
abbrev p1O:=L 78 (L 39 p0T p0T) (L 39 (D 20 (B 10 (x (B 2 Sa Sa) Sf) Sg) (B 10 Sg Sg)) (B 21 (F 9 (F 6 (b (b (b (d (d Sh C9) Dr) Rh) DJ) (b DJ DJ)) (D 4 (B 1 p02 p02) (B 2 p07 p07))) (l (B 6 p09 (B 6 D1 (k (d (k (a (a aZ a7) m9) (m (a Vs dB) (f q2 q2))) (e p1A (a JM QY))) (k (a pJ8 NE) (p p1A (m (f BE n8) (s Cn Cn))))))) (b (b (k (b p1B p1B) (k (d uJ uJ) (p (my 2 39 24) pP0))) D1) p09))) (C 12 (B 6 (l Sk (d (b (k (b RD RD) p1D) (b RL RL)) (a p1E p1E))) (B 6 (b Sk Sk) (b (C 6 p1G (k p1D (p Sl p1H))) (d (d Q8 p1I) (d Q9 p1I))))) (D 6 p1N p1N))))
abbrev qZB:=L 312 (D 210 (B 81 (C 48 (B 36 (x (m pWC pWC) (d (d (c (b (p (f pWD pWD) (f (f Ru Ru) (a Ru QS))) (a pUF (a pWE pWE))) Rv) Rw) (d Rw Rw))) (A 18 pWS pWS)) (A 24 (F 12 pWW pWW) (D 12 (B 6 pWZ pWZ) (B 6 (k (b (b (k (a DA DA) (p DP pW0)) RF) (b RF RF)) (b (b (k Dv (p hG (f pVN (a M5 pVM)))) (d pW1 pW1)) (e (e RH (a DQ g6)) (d pW2 pW2)))) (C 6 (b (b RK RL) (a pW4 (e t8 (c t8 t8)))) (B 6 (a (b (my 10 20 11) (d pHO (b Cm OQ))) (e pW5 (e pW5 pW8))) (j pXA pXA))))))) (C 33 (D 30 (A 9 pXF pXF) pXP) (w pXP (c (e (b (d (f (W (my 2 42 26) (m PZ pXR)) (f (b (mz 4 20 3) (my 4 20 15)) (f a8 (a x2 lJ)))) (e pJC tY)) (d pXU pXU)) (b pXY pXY)) (b pX0 pX0))))) (D 84 (D 56 (A 35 pYO pYO) (D 28 pYX pYX)) qY5)) (L 156 p1O p1O)
abbrev p1P:=c b3 b3
abbrev p1Q:=d (Y 27 1 0 (c (f mF pS9) p1P) (U (c t4 t4))) (b R8 R8)
abbrev p1R:=a OU (o pSF (c pz6 qX))
abbrev p1S:=c p1R p1R
abbrev p1T:=d p1S p1S
abbrev Sp:=a p1L bT
abbrev p1U:=v bQ (d g0 g0)
abbrev p1V:=my 3 7 4
abbrev D2:=S 0 vE aI
abbrev Sq:=c Sp D2
abbrev p1W:=b (mz 6 15 5) (e Sq (c Sq Sq))
abbrev D3:=mz 11 15 6
abbrev D4:=d kN kN
abbrev p1X:=b r5 Ai
abbrev p1Y:=b p1X p1X
abbrev p1Z:=b r5 p1Y
abbrev p10:=d (e eB (c eB (b eB (b eB (a cF Qw))))) (c D0 D0)
abbrev p11:=b p10 p10
abbrev Sr:=c (b Qc tZ) Cz
abbrev p12:=e eB n7
abbrev p13:=l (a (b (F 1 p1Q p1Q) (g p1T p1T)) (g (b (g (b (mz 9 15 5) (e Sp (o AM (o g0 p1U)))) (d (c (a (c p1V fJ) (a Kj Kj)) (c sL hO)) (b (mz 6 15 3) (e Sp (c D2 D2))))) (g (c p1W p1W) (b D3 (b D3 (b D3 (b D3 (e eR (d kN (d D4 D4))))))))) (b (d Qu Qu) (d p1Z p1Z)))) (j (g p11 p11) (u (b Qj Qj) (c Sr (c p12 p12))))
abbrev D5:=my 20 21 11
abbrev p14:=o kS kW
abbrev p15:=f y2 (o p14 N9)
abbrev p16:=b D5 D5
abbrev Ss:=b p16 p16
abbrev St:=b Ss Ss
abbrev uQ:=mz 21 33 10
abbrev D6:=b uQ uQ
abbrev D7:=b uQ (b D6 D6)
abbrev Su:=b D7 D7
abbrev p17:=a (r (b (b (x D5 (x D5 (q p0E (s p15 p15)))) Ss) St) (b St St)) (b Su Su)
abbrev p18:=B 10 (C 5 p13 p13) (C 5 p17 p17)
abbrev p19:=mz 42 66 21
abbrev p2A:=b p19 p19
abbrev p2B:=a kP p2
abbrev p2C:=my 5 33 5
abbrev p2D:=c jV jV
abbrev p2E:=d p2D p2D
abbrev p2F:=c gY gY
abbrev p2G:=my 5 6 0
abbrev p2H:=my 6 11 2
abbrev Sv:=a (a (a Bk Bk) y6) (a pvC y6)
abbrev p2I:=b JS (e d3 vB)
abbrev p2J:=d (e (a psT (a (a wC wC) JU)) (c Sv Sv)) (d p2I p2I)
abbrev D8:=my 33 42 21
abbrev Sw:=b D8 D8
abbrev p2K:=my 5 33 15
abbrev p2L:=my 11 33 15
abbrev p2M:=my 21 33 15
abbrev p2N:=b (l Sw (l D8 (g (d (d (p (my 2 33 18) (j iR (j f3 G3))) (b p2K p2K)) (b p2L p2L)) (b p2M p2M)))) (b D8 (b Sw Sw))
abbrev p2O:=my 12 16 5
abbrev Sx:=d hW hW
abbrev Sy:=d hW Sx
abbrev D9:=mz 21 33 11
abbrev Ea:=b D9 D9
abbrev p2P:=my 10 16 5
abbrev p2Q:=b p2P p2P
abbrev p2R:=a c4 e9
abbrev p2S:=k (a p2Q (d hW (d Sx Sx))) (k (a p2R (a f9 f9)) (p BM (m (a RU f3) Yf)))
abbrev Sz:=l D9 p2S
abbrev p2T:=l Ea Sz
abbrev SA:=b D9 (b Ea Ea)
abbrev p2U:=u (b (b (l D6 (l uQ (d (p BM (p BM pAO)) (a (b p2O p2O) (d Sy Sy))))) D7) Su) (b (b p2T SA) (b SA SA))
abbrev p2V:=B 12 (B 6 (l (b p2A p2A) (b (F 1 (F 2 (g (d pUT (b (my 9 21 14) p00)) p0W) (q (a pVF (d p2B p2B)) (q (b p2C p2C) (W oX (t rB rB))))) (g (F 1 (d p2E p2E) (s (d p2F p2F) (d pR6 (a (g aE (b p2G p2G)) (b p2H p2H))))) (g (d g9 jU) (d uH uH)))) (d p2J p2J))) (u p2N p2N)) (F 6 p2U p2U)
abbrev p2W:=mz 7 9 3
abbrev p2X:=g aR gI
abbrev p2Y:=e t5 (a (b p2W p2W) (e pR5 (a p2X p2X)))
abbrev p2Z:=d p2Y p2Y
abbrev p20:=s PD PD
abbrev p21:=c (my 5 8 5) (b cE cE)
abbrev p22:=a vP qR
abbrev uR:=b bO aN
abbrev p23:=f (r p21 p21) (c (e p22 (a lL i6)) (o pbS (r uR uR)))
abbrev p24:=s p23 p23
abbrev p25:=F 2 p24 p24
abbrev p26:=a uK uK
abbrev p27:=a lS lS
abbrev p28:=G 1 (d p26 p26) (g (c pA8 BO) (c p27 p27))
abbrev p29:=B 1 p28 p28
abbrev p3A:=mz 4 21 3
abbrev p3B:=b hD hD
abbrev p3C:=r x0 pd8
abbrev Eb:=mz 5 9 1
abbrev Ec:=b Eb Eb
abbrev p3D:=b Ec Ec
abbrev p3E:=c Eb p3D
abbrev SB:=o aL j1
abbrev p3F:=my 6 16 4
abbrev p3G:=b p3F p3F
abbrev p3H:=my 6 9 0
abbrev p3I:=d (c eK eK) (a p3G (a pYC (b p3H p3H)))
abbrev p3J:=a p2R pR3
abbrev SC:=e c2 oQ
abbrev Ed:=d f7 f7
abbrev SD:=e vD j4
abbrev p3K:=B 9 (l (k (b p3I p3I) (k (b p3J p3J) (b (p vQ (m (a (o SC gD) f3) (s hT hT))) Ed))) P4) (l (l (k (d SD SD) (k SD (p hP (m (a RU hK) (t hT hT))))) (k (d DM (a (b h3 (b vU vU)) pGB)) (k DM (e tO pZE)))) P4)
abbrev p3L:=c n7 n7
abbrev SE:=c Sr p3L
abbrev p3M:=g k3 bC
abbrev p3N:=f pRF (c (f f5 p3M) (b jT jT))
abbrev p3O:=t p3N p3N
abbrev p3P:=b R9 p0X
abbrev p3Q:=b (q p3O p3O) (b p3P p3P)
abbrev p3R:=G 2 gJ (L 1 Ac Ac)
abbrev p3S:=x nZ (A 4 (g (c m6 iT) CK) (q p3R p3R))
abbrev p3T:=F 5 p3Q (c (b p3S n0) (c R5 R5))
abbrev p3U:=c vR vR
abbrev p3V:=my 10 66 17
abbrev p3W:=a pv3 (a kI cY)
abbrev p3X:=a pB1 JM
abbrev uS:=b Km gX
abbrev SF:=a (a s2 s2) poR
abbrev p3Y:=k n6 (d (p hF (w hF RE)) SF)
abbrev p3Z:=u uS p3Y
abbrev p30:=u uS (k n6 (l (my 9 21 15) pn5))
abbrev p31:=B 12 (k (a (e vR (d p3U p3U)) (b p3V p3V)) (k (a gZ (a p3W p3W)) (k (a Wa (a p3X p3X)) (m (f cG gR) (f gR gR))))) (A 6 (j p3Z p30) (j p30 (g p3Y (b Aj Kk))))
abbrev p32:=D 63 (A 30 (A 15 (B 8 (B 4 (b (g (d (d Sh pL5) n5) gX) (g p2Z p2Z)) (F 2 p20 p20)) (B 4 p25 p25)) (B 9 (l (b p2S Ea) p2T) (F 5 (D 2 p29 p29) (b (C 5 (e hD (b PE (e p3A (c RM RM)))) (D 5 (b p3B p3B) (D 5 R3 (b (y fP (y aS pxN)) RQ)))) (g (g (r p3C p3C) (r p3E p3E)) (n SB (n SB PI))))))) (A 15 p3K p3K)) (B 30 (A 18 (A 9 (u (c Sr PO) SE) (F 5 p3Q (D 5 p3L (b p3S p0F)))) (A 9 p3T p3T)) (B 15 p31 p31))
abbrev p33:=D 123 p32 p32
abbrev p34:=B 492 (F 42 (F 20 p18 p18) (F 21 p2V p2V)) (C 246 p33 p33)
abbrev p35:=f (a g8 g8) (f g8 (a (g nP dG) eY))
abbrev p36:=mz 5 30 2
abbrev p37:=b p36 p36
abbrev SG:=my 5 10 9
abbrev p38:=e (B 1 p35 p35) (a (c (my 5 30 12) (b p37 p37)) (a (c vU N5) (a (b SG pfH) pY6)))
abbrev p39:=e yQ EQ
abbrev p4A:=c d4 d4
abbrev SH:=mz 11 65 6
abbrev p4B:=b SH SH
abbrev p4C:=d PU PU
abbrev SI:=d p4C p4C
abbrev p4D:=d kH kH
abbrev p4E:=b hF hF
abbrev p4F:=B 6 (a (g SI SI) (g SI (g (e cV (e cV (e cV Sy))) (d p4D p4D)))) (j p3Z (u uS (k n6 (k (c p4E p4E) (p hF (j e4 pUG))))))
abbrev p4G:=e mN rV
abbrev p4H:=d (f g8 pBY) Ed
abbrev SJ:=q (d (e FH (a f7 f7)) (a p4G p4G)) (f p4H p4H)
abbrev SK:=a Cv pCQ
abbrev p4I:=a gQ i5
abbrev p4J:=l SJ (k (d SK SK) (k SK (p p4I (c (f (m tG pf8) mT) p4I))))
abbrev p4K:=b (d (f Ge Ge) (a (a V8 plI) o6)) (a (e (my 3 33 21) X8) (e aO (c kV o6)))
abbrev p4L:=my 3 66 22
abbrev SM:=my 6 66 23
abbrev p4M:=my 3 66 7
abbrev p4N:=b i0 l2
abbrev p4O:=r p4N p4N
abbrev p4P:=n cH pGL
abbrev p4Q:=b Si Si
abbrev p4R:=f (r p4O p4O) (v (B 1 l4 (o p4P (e qI gT))) (r p4Q p4Q))
abbrev SN:=my 5 16 5
abbrev p4S:=c SN (c (my 4 16 15) (a M0 M0))
abbrev p4T:=e p1V (c fJ fJ)
abbrev p4U:=d hO hO
abbrev p4V:=mz 10 18 2
abbrev p4W:=g q7 (g j1 j1)
abbrev p4X:=mz 21 66 11
abbrev p4Y:=A 6 (j (F 1 (s p4R p4R) (F 1 (c p4S p4S) (g (v (c pH7 (b BK (b BK BK))) (c p4T p4T)) (v yK (c g7 g7))))) (l (g (g (b zD (my 9 15 5)) (d p4U p4U)) (g (b p4V p4V) oC)) (s (a (s OZ OZ) (d Ci Ci)) (a (g (g (n e3 d0) (X 30 0 0 (V DS) DT)) p4W) (o SB (v jA p4W)))))) (B 6 (b p4X p4X) (j Sz Sz))
abbrev p4Z:=B 12 p4Y p4Y
abbrev p40:=my 10 33 11
abbrev p41:=a (a (g paQ (d aA x3)) p2Q) (b p40 p40)
abbrev SO:=n ZL jW
abbrev SP:=my 7 10 3
abbrev p42:=b SP SP
abbrev p43:=n mG (v SO (b SP (b p42 p42)))
abbrev p44:=f (a O4 O4) (a (a (o tD gL) rO) O6)
abbrev SQ:=my 6 16 12
abbrev p45:=b Pl Pl
abbrev SR:=my 6 33 22
abbrev p46:=a (a (b SQ SQ) (a (g (b F4 F4) aE) p45)) (b SR SR)
abbrev p47:=g pNF aE
abbrev p48:=my 6 33 11
abbrev p49:=a (a (a p45 p47) p3G) (b p48 p48)
abbrev p5A:=r uL uL
abbrev p5B:=r p5A p5A
abbrev p5C:=a p5B p5B
abbrev p5D:=o fR fT
abbrev p5E:=a (b p5D p5D) (b d1 d1)
abbrev p5F:=c p5E p5E
abbrev SS:=b nT nT
abbrev p5G:=u w3 rJ
abbrev SU:=G 3 SS p5G
abbrev p5H:=e (my 3 19 9) (a sJ c9)
abbrev SV:=e Bj (n dV (n dV (n dV uR)))
abbrev p5I:=g SV SV
abbrev p5J:=o (e Bj (c eW eW)) p5I
abbrev p5K:=l (d p5F p5F) (d (c (l (my 6 19 9) (j p4A (l Oy SU))) (c p5H p5H)) (b p5J p5J))
abbrev p5L:=d kD kD
abbrev p5M:=a wF wF
abbrev SW:=d pGA p5M
abbrev p5N:=e E6 (a d4 d4)
abbrev p5O:=mz 9 17 9
abbrev SX:=b p5O (my 9 17 17)
abbrev p5P:=a (g No No) (b p5O SX)
abbrev p5Q:=a (b pc3 pc4) (a g7 g7)
abbrev SY:=my 5 8 1
abbrev p5R:=f t2 (F 1 (b SY (b SY SY)) (B 1 Nb Na))
abbrev p5S:=D 2 P9 (B 1 p5R p5R)
abbrev p5T:=d jP jP
abbrev p5U:=my 4 21 9
abbrev p5V:=b p5U p5U
abbrev p5W:=r lE (c lM lM)
abbrev SZ:=r pTN wK
abbrev p5X:=b (my 6 8 7) (g SZ SZ)
abbrev p5Y:=b (e (a p5W Dl) (a p5X p5X)) (d OG OG)
abbrev uT:=g fN wG
abbrev S0:=a Fn f8
abbrev p5Z:=B 1 S0 (a (g p4P gT) gK)
abbrev p50:=F 2 (g FR (b pdO (b uT uT))) (s p5Z p5Z)
abbrev p51:=a (a (r Di Di) qT) pGC
abbrev p52:=b Cu Lk
abbrev S1:=r p52 p52
abbrev p53:=c gN gN
abbrev qZZ:=D 23 (D 12 (E 5 (x (b p41 p41) (y (a p43 p43) (a (g (E 5 fF (E 5 fF (D 5 fF (x fF (x fF (x fF (y aS MP))))))) (c SO SO)) (o pMD (r mG mG))))) (l (d (t p44 p44) (b p46 p46)) (p (b p49 p49) (j (a p5C p5C) (b (d (j tG pAM) gQ) (b MF MF)))))) (A 6 (u p5K p5K) (l (k (b (my 9 33 28) (a (e (my 4 15 7) (g R4 (b p5L p5L))) (b SW SW))) (p (a (b h3 fU) (c (d pJ pJ) p5N)) (l (my 6 33 30) (p F2 (j AC (j ppZ (w Ji (w (my 3 9 7) (f X5 A5))))))))) (k (b p5P p5P) (c (c (k hP tO) (b pGS ON)) (c p5Q p5Q)))))) (A 12 (L 4 (w (D 2 p5S p5S) (l p5T (l p5T (d (Y 33 3 0 (w (my 4 21 12) (a pOO Xw)) (U (c p5V p5V))) (b n5 n5))))) (D 4 (c Db Db) (b (B 4 nX pJN) (d Cz Cz)))) (D 6 (F 4 (F 1 p5Y p5Y) (B 2 p50 p50)) (w (w (d p51 p51) pZH) (w (a (b (my 10 16 15) (g M4 M4)) ZI) (j (g S1 S1) (u S1 (O 3 (v jQ pz8) (O 3 p53 (c (O 3 c6 x6) p53)))))))))
abbrev Ee:=g Mg pkE
abbrev p54:=v w5 R4
abbrev p55:=v pZB p54
abbrev S2:=a eG aA
abbrev p56:=f AO (c Fg (c (my 3 17 11) S2))
abbrev p57:=B 2 (b (k (a pQI SX) pAP) (d (b (my 9 33 31) (a (o eY uT) (b (mz 9 18 9) (my 9 18 18)))) (a (g JO Ee) (g Ee Ee)))) (q (b (my 9 33 30) (a (o YT p55) (o p54 p55))) (B 2 (d iN iN) (s p56 p56)))
abbrev p58:=o An qE
abbrev oE:=o aK y3
abbrev p59:=d oE oE
abbrev p6A:=g (d (a p58 y1) (o DF p59)) (g SW (g uT uT))
abbrev Ef:=b (my 9 33 27) (a (g DI DI) SX)
abbrev p6B:=a hP hP
abbrev S3:=c (my 2 66 54) p6B
abbrev p6C:=w nT DY
abbrev p6D:=a (g p6C (c SS SS)) (b rI rI)
abbrev p6E:=b z9 z9
abbrev p6F:=k (b Ef Ef) (c (l (my 6 33 17) (a p6D p6E)) (c LB LB))
abbrev p6G:=b (j DG DG) (a Rd Rd)
abbrev p6H:=B 6 p6G p6G
abbrev p6I:=b cF cF
abbrev p6J:=c p6I p6I
abbrev p6K:=g p6J p6J
abbrev p6L:=e (my 2 14 14) (e (mz 2 14 2) dQ)
abbrev p6M:=n aW p6L
abbrev p6N:=y QQ (H 5 aE XI)
abbrev p6O:=C 5 (a (a p6K p6K) (e pT (e pT (e pT (a (n eX Lp) (b (my 6 22 22) pH2)))))) (a (a (E 5 p6M (E 5 p6M p6N)) wO) (b (my 10 34 34) (b (mz 10 34 10) (e a6 (d wE wE)))))
abbrev p6P:=e rS pAG
abbrev p6Q:=d p6P p6P
abbrev p6R:=b pPM QD
abbrev p6S:=l (d Dj Dj) (b (g (e (f (f dF dF) rF) (d mO mO)) (g p6Q p6Q)) (d p6R p6R))
abbrev p6T:=c BT (b tH tH)
abbrev Eg:=b rG rG
abbrev p6U:=c Eg Eg
abbrev p6V:=u mQ pOP
abbrev p6W:=c fH (b fH pUJ)
abbrev p6X:=e fH (e fH (e fH p6W))
abbrev p6Y:=c jO jO
abbrev p6Z:=d p6Y p6Y
abbrev S4:=mz 11 17 5
abbrev p60:=b S4 S4
abbrev p61:=b S4 (b p60 p60)
abbrev p62:=b p61 p61
abbrev S5:=mz 5 8 3
abbrev p63:=o k9 aE
abbrev p64:=B 1 S5 p63
abbrev Eh:=g s2 s2
abbrev p65:=r uK uK
abbrev p66:=my 3 16 3
abbrev p67:=b p66 p66
abbrev p68:=c p67 p67
abbrev oF:=my 5 11 7
abbrev S6:=b oF (b oF p2)
abbrev S7:=d S6 S6
abbrev p69:=my 10 11 7
abbrev p7A:=o p14 OA
abbrev p7B:=O 2 (b (d (t pCH (a p64 Eh)) (a p65 p65)) (e SN (e SN (b (g QN QN) (d p68 p68))))) (L 2 (b S7 S7) (B 2 S7 (B 2 (b p69 p69) (s p7A p7A))))
abbrev S8:=b DH DH
abbrev S9:=b S8 S8
abbrev Ta:=my 15 21 10
abbrev p7C:=b Ta Ta
abbrev Tb:=b oD oD
abbrev p7D:=e RG (c DZ DZ)
abbrev Tc:=d S2 S2
abbrev p7E:=k nW (d (w aT nH) Qh)
abbrev p7F:=u (d p7D p7D) (l (g (o (e bT cF) Qk) (d Tc Tc)) p7E)
abbrev p7G:=l (u (b Ta (b p7C p7C)) (d (p (b oD Tb) (b (j pY pLH) (d jS jS))) (b uP RT))) p7F
abbrev p7H:=d qL d1
abbrev p7I:=F 1 (g p7H p7H) pLP
abbrev p7J:=g aE DT
abbrev p7K:=mz 10 18 3
abbrev p7L:=d Kn Kn
abbrev p7M:=my 2 33 11
abbrev Ei:=my 2 33 22
abbrev p7N:=a (g p7L p7L) (d (e (c p7M p7M) (e Ei (b SR (mz 6 33 4)))) (b (my 12 33 22) (mz 12 33 8)))
abbrev p7O:=a (e Dc mQ) (b pY7 tS)
abbrev p7P:=mz 5 19 2
abbrev p7Q:=f (a p7O p7O) (B 1 (my 5 33 14) (a (a pQQ tP) (b p7P p7P)))
abbrev p7R:=a (e zI aI) aH
abbrev p7S:=b (my 3 65 55) m1
abbrev p7T:=F 1 RW RW
abbrev p7U:=c qL qL
abbrev Td:=d p7U p7U
abbrev p7V:=g Td Td
abbrev p7W:=a p7V p7V
abbrev uU:=mz 5 15 3
abbrev Te:=b uU uU
abbrev Tf:=b uU Te
abbrev p7X:=c i7 Tf
abbrev p7Y:=a cW p2
abbrev oG:=g iX iX
abbrev p7Z:=my 3 33 22
abbrev oH:=b kA kB
abbrev p70:=r DR d8
abbrev Tg:=a p70 p70
abbrev p71:=a Tg Tg
abbrev p72:=b y8 y8
abbrev p73:=e (e (a lG aI) oT) (c p72 p72)
abbrev p74:=E 7 (c (f (b (m p7T p7T) p7W) (f (c (a (r d0 d0) yK) p7X) (c (t p7Y (a (n e3 oG) (b nY Pn))) (b (my 5 18 17) (b Jr Jr))))) (a (c GO GO) (e (a (b (my 5 15 13) (a uR RV)) (a GU GU)) (b (e Ei (e Ei (e Ei (b p7Z kV)))) oH)))) (y (D 2 (d p71 p71) (f p73 p73)) (w (B 2 q8 (m sP (F 2 (d nM nM) (d (B 2 (my 4 10 8) GC) gK)))) pWV))
abbrev p75:=my 5 8 3
abbrev p76:=my 7 11 4
abbrev Th:=b p76 p76
abbrev p77:=b Th Th
abbrev p78:=G 1 (c Dk Dk) (c (B 1 (my 8 11 7) (F 1 (b p75 p75) (d e1 kD))) (c p77 p77))
abbrev p79:=t p78 p78
abbrev p8A:=c aS d0
abbrev p8B:=b c4 c4
abbrev p8C:=f Cd (v (n (E 1 iZ (B 1 pS nP)) p8A) (r p8B p8B))
abbrev p8D:=t p8C p8C
abbrev p8E:=o Gh Q0
abbrev p8F:=d SF SF
abbrev p8G:=a gY gY
abbrev Ti:=a j0 j0
abbrev Tj:=b Ti Ti
abbrev p8H:=e oB t0
abbrev p8I:=b p8H p8H
abbrev Tk:=e hG (e hG (Y 39 0 0 Sm (U hG)))
abbrev p8J:=e jV (a aA (a aF bG))
abbrev p8K:=k (b (p p8I (c (f (t NA NA) (f CY (a p0 w8))) p8I)) pM2) (w (b Tk Tk) (l Tk (b (d pW0 DO) (d (c (my 2 42 33) p8G) (a p8J p8J)))))
abbrev p8L:=mz 5 6 1
abbrev p8M:=n b8 (b p8L p8L)
abbrev p8N:=c (a (g p8M p8M) PQ) (c C1 pL3)
abbrev p8O:=my 8 42 24
abbrev Tl:=b CC (g (Z 1 0 0 (U (V kM)) hZ) Ox)
abbrev p8P:=my 5 12 9
abbrev p8Q:=b p8P p8P
abbrev p8R:=c oG oG
abbrev Tm:=c hB (b hB hB)
abbrev p8S:=a oG oG
abbrev p8T:=c p8S p8S
abbrev p8U:=l (d Dr (o pz1 (g (g i8 i8) pFR))) (d (e (p t5 (p t5 Qb)) (a (r p8R p8R) Tm)) (g (c p8T p8T) (g Tm Tm)))
abbrev p8V:=my 18 21 12
abbrev p8W:=a (b p8V p8V) Q4
abbrev p8X:=mz 21 21 13
abbrev p8Y:=d MR MR
abbrev p8Z:=b p8X (b p8X (d (e b3 (e d7 p1P)) (g pSJ (d p8Y p8Y))))
abbrev p80:=d (b p8W p8W) (g p8Z p8Z)
abbrev p81:=e bA DH
abbrev Tn:=my 9 42 19
abbrev p82:=d (k n1 MH) pQL
abbrev p83:=my 10 21 13
abbrev p84:=mz 10 10 7
abbrev p85:=a (b p83 p83) (o (b p84 p84) Q0)
abbrev p86:=d pN1 pMW
abbrev p87:=e At Kv
abbrev p88:=d (e pU2 Ph) uD
abbrev p89:=my 10 42 21
abbrev p9A:=b p89 p89
abbrev p9B:=f aA pRL
abbrev p9C:=k (j p88 p88) (k (b p9A p9A) (d (c (p RH (f pYR p9B)) Q9) (b RA RA)))
abbrev p9D:=B 9 p9C p9C
abbrev p9E:=b t6 t6
abbrev p9F:=b Px Px
abbrev p9G:=d (G 1 p59 (F 1 oE (g (g xI c3) Ot))) Dr
abbrev To:=my 18 42 23
abbrev q0S:=L 45 (B 24 (C 12 (D 6 (c (b (b (k DO (k p8G p0K)) Ti) Tj) (b Tj Tj)) (j SE SE)) (B 6 p8K p8K)) (B 15 (C 6 (k (a p8N p8N) (b (p RJ (l p8O (l p8O (p RI (p RI (m (a (e h5 gU) a8) (W (my 2 22 13) (f L7 L7)))))))) (a (b (my 10 20 10) (g Tl Tl)) (o (b CC Tl) (d (a jW jW) (b p8Q p8Q)))))) (j p8U p8U)) (B 15 p80 (C 9 (B 6 (d p1C (a p81 p81)) (C 6 (b Tn (b Tn Tn)) (B 6 (my 10 42 27) (j p82 p82)))) (B 9 (d p85 p85) (k (j p86 p86) (d (l RC (p DP p0L)) (a p87 p87)))))))) (B 9 (B 18 p9D p9D) (B 6 (d (k (a p9E p9E) pMQ) (a p9F p9F)) (B 6 p80 (l (q (s p1G (a (G 1 pKU (F 1 Oz (o (O 1 Fd wW) (d fK b4)))) pV2)) (f p9G p9G)) (k (b To (b To To)) (k (b Df Qx) (d (p (c DP Sm) (l (my 4 42 33) p1H)) (b CJ (b CJ CJ)))))))))
abbrev Tp:=A 90 (D 45 (D 23 (D 12 (x p6O p6O) (A 6 (u p6S p6S) (D 2 (w (e (f (b g8 g8) (b (a (e ZX paN) f9) (o aK p6L))) (a tN p6T)) (j (g p6U p6U) (o (c (l dA p6V) Eg) (v (b dA rG) (c rG pC0))))) (a (L 2 (c p6X p6X) (e (s CA CA) (c p6Z p6Z))) p62)))) (A 12 (x (u p7B p7B) (g (c (b (x CE (k pYK (j CK (u g4 (l jE Lx))))) S8) S9) (c S9 S9))) (B 6 p7G p7G))) (D 23 (B 12 (x (b (j (F 1 p7I p7I) (g (u pVB (u p7J (d KC p7J))) (g (b p7K p7K) oC))) p7N) (x p7N (k (s p7Q p7Q) (d (c (m (a p7R a9) (m tG Nu)) (T 0 Lv (T 0 mO (S 0 rW fA)))) (c p7S p7S))))) p74) (B 11 p74 (A 7 (F 2 p79 p79) (u (D 2 p8D p8D) (b (d (j (b Rk Rk) (u (e (my 4 7 6) (Z 12 0 0 (U (V (U gL))) pE)) (r HA jQ))) (b p8E p8E)) (d (b p8F p8F) p1Y))))))) q0S
abbrev p9H:=F 360 (D 180 (D 90 (D 48 (A 22 (B 12 (C 5 (D 2 p38 p38) (b (k (B 1 p39 p39) (l (my 6 65 31) (j (c K3 K3) (j (c sB sB) (a prO p4A))))) (b SH (b p4B p4B)))) (B 6 p4F p4F)) (B 13 (x (B 2 SJ SJ) p4J) (x (C 4 (D 2 p4K p4K) (p (c (d (a (f bD pW) aB) (b p4L p4L)) (b (my 5 66 35) (a (a Ap Ap) wP))) (l SM (l SM (l SM (d (f pm2 pA) (b p4M p4M))))))) p4J))) (B 24 p4Z p4Z)) (A 45 qZZ (D 24 (D 11 (y p57 p57) (B 6 (l (f p6A p6A) (k (a Ef Ef) (k (c S3 S3) (p S3 (j (c bH bH) (j Iz (j Av OL))))))) (j p6F p6F))) (B 12 p6H p6H)))) Tp) (D 180 Tp Tp)
abbrev Tq:=a (a p6N (a GM GM)) FL
abbrev p9I:=E 5 (b (my 5 131 66) pCD) (a Tq (b pdX (b pdY psP)))
abbrev Tr:=a oC oC
abbrev Ts:=a (a (o hC oC) Tr) (a Tr Tr)
abbrev Tt:=w (my 3 131 66) (a (a (a (a pI aH) aC) a6) (a a6 a6))
abbrev p9J:=a (a cW cJ) pIB
abbrev p9K:=mz 10 68 5
abbrev Tu:=x (a (d p9J p9J) (b p9K p9K)) (j pI0 pCO)
abbrev p9L:=b kB kB
abbrev p9M:=l (my 6 131 66) (a (a (a p6D (b rH rH)) p9L) (b JT JT))
abbrev Tv:=E 11 (D 5 Tu Tu) (D 6 pIC (w p9M p9M))
abbrev Tw:=a Z9 a1
abbrev p9N:=d Tw Tw
abbrev Ej:=d p9N p9N
abbrev p9O:=f pPV LY
abbrev p9P:=s p9O p9O
abbrev p9Q:=my 3 39 23
abbrev Tx:=a aY g6
abbrev p9R:=c Tx Tx
abbrev Ek:=d p9R p9R
abbrev p9S:=d Ek Ek
abbrev Ty:=d (d (d (j (c Bu Bu) (a H5 e4)) (e p9Q (c p9Q Tx))) Ek) p9S
abbrev Tz:=l (q (d Ej Ej) (q Ej (q (a QA (a mF (a gL pFO))) p9P))) Ty
abbrev p9T:=a eY eY
abbrev p9U:=c f1 f1
abbrev TA:=k p9S (k Ek (j (b (mz 9 19 7) (d m8 pPN)) (a (d (a (w qI pI) bV) c7) (g p9U (e FC p9U)))))
abbrev TB:=l (d (d (W (my 2 39 23) (q Tw p9P)) Ej) (a (b (my 18 19 19) (mz 18 19 18)) (g (d (e iU Gf) p5M) (d p9T p9T)))) TA
abbrev TC:=o (d j0 j0) (g pO6 (d aT eC))
abbrev p9V:=b TC TC
abbrev p9W:=c gD gD
abbrev p9X:=B 6 p9V (k (j (b Po Po) (p (a lT (a p9W p9W)) (b (a SU pY) Yk))) pP4)
abbrev p9Y:=my 2 19 2
abbrev p9Z:=a (c p9Y p9Y) tF
abbrev p90:=k pKA (k Dp (w (d p9Z p9Z) (m (a (Z 9 1 0 (U (V (U v0))) (c q5 q5)) Nz) (m Gl (D 2 pKB Yz)))))
abbrev TD:=my 12 21 11
abbrev TE:=my 3 12 5
abbrev p91:=c TE (b TE TE)
abbrev p92:=D 12 (l p9X (b p90 p9V)) (B 6 p9X (l p90 (l TC (u (d pNA (b TD (b TD TD))) (d (l (my 10 21 15) (d (p n3 Sh) CQ)) (o dK (d Kt (c p91 p91))))))))
abbrev p93:=A 84 (D 42 (B 21 (C 11 (D 5 p9I p9I) (B 11 (b Ts Ts) (B 11 Ts (C 6 (w (W (my 2 131 66) (a (m eL (m b9 pzF)) H9)) Tt) (w Tt Tt))))) Tv) (B 21 Tv Tv)) (A 42 (F 21 (B 11 (x Tz Tz) (B 6 Tz (l Ty Ty))) (B 11 (x TB TB) (B 6 TB (l TA TA)))) (F 21 p92 p92))
abbrev p94:=m (f bH fL) ph9
abbrev p95:=p (f (f eL eN) mB) p94
abbrev p96:=C 4 (d p95 (a ph5 XN)) (k (f nV (a (a (a (E 1 iO pWK) rL) phE) (e FX pC7))) (d p94 peQ))
abbrev p97:=g t2 t2
abbrev uV:=mz 10 33 5
abbrev uW:=b uV uV
abbrev El:=b uV uW
abbrev p98:=a (a (a p97 p97) El) (a El El)
abbrev p99:=a Hb Hb
abbrev uX:=b d2 e8
abbrev qaA:=a (a (a p99 p99) uX) (a uX uX)
abbrev qaB:=a (a (a kX kX) yE) Xf
abbrev qaC:=l (A 9 p96 p96) (k (a p98 p98) (k (a qaA qaA) (p (my 3 262 254) (c (f (m IL pnO) (f pnN (a sF cN))) (a qaB qaB)))))
abbrev qaD:=mz 21 32 9
abbrev TF:=my 11 16 5
abbrev qaE:=c nK nK
abbrev TG:=d qaE qaE
abbrev qaF:=a (a mH mH) cN
abbrev qaG:=e bI peV
abbrev qaH:=my 5 65 26
abbrev qaI:=c (b hY kJ) (b qaH nV)
abbrev qaJ:=g gA gA
abbrev TH:=a qaJ qaJ
abbrev TI:=c BD BD
abbrev qaK:=u TI pU
abbrev qaL:=j m2 qaK
abbrev qaM:=B 6 (l (j (b qaD qaD) (u gX (k Qp (k jR (j HY (G 3 i8 Py)))))) (j (g (g (g tC Se) (b TF (b TF TF))) pOE) (u (b C7 (d TG TG)) (k (b (my 8 21 12) TG) (k (a o9 (a h6 h6)) pOF))))) (k (c (b (d (m (a LC a9) Nv) qaF) qaG) qaI) (w qaI (b (j (a TH TH) (j TH qaL)) qaG)))
abbrev TJ:=b jU jU
abbrev qaN:=b TJ TJ
abbrev Em:=my 2 21 13
abbrev qaO:=E 1 Em B1
abbrev qaP:=g w2 (b uC f9)
abbrev qaQ:=b jE jE
abbrev qaR:=e mX p0Z
abbrev TK:=l p7F (u (b r8 r8) (k (b r7 r7) (j (b qaP qaP) (c (o (p nT p6C) (b qaQ qaQ)) (c qaR qaR)))))
abbrev qaS:=A 6 TK TK
abbrev qaT:=D 49 (B 21 qaC qaC) (A 24 (A 13 qaM (A 6 (F 4 (c (b (b (k DB pn4) jU) TJ) qaN) (D 4 qaN (b (B 4 jU (q (W Em (W Em (W Em (m B2 (m gC pxJ))))) (s qaO qaO))) (g (c x5 x5) PI)))) TK)) (A 12 qaM qaS))
abbrev qaU:=C 91 qaT qaT
abbrev TL:=x (my 5 131 126) (b (k (f (f eL zH) (a zH j8)) (j IL (a (j a9 pvE) (a (a aX h7) pPH)))) (a r4 pB9))
abbrev qaV:=c pwM (S 0 pfS pe7)
abbrev qaW:=c AP AP
abbrev En:=g qaW qaW
abbrev qaX:=a En En
abbrev uY:=mz 5 9 4
abbrev qaY:=b uY uY
abbrev qaZ:=mz 5 15 5
abbrev qa0:=b qaZ (b qaZ (my 5 15 15))
abbrev qa1:=c yZ yZ
abbrev TM:=mz 21 65 10
abbrev qa2:=b TM TM
abbrev TN:=b Tb Tb
abbrev TO:=c TN TN
abbrev qa3:=y (C 10 (D 5 TL TL) (E 5 TL (j (m (a qaV qaV) (m (c qaX qaX) (m (c En En) (c (W (my 2 9 5) (s Iw Iw)) (b qaY qaY))))) (a (j (c qa0 qa0) (a (H 3 (r Bl Bl) (l jY (l jY (X 3 0 3 jY (V Py))))) qa1)) (c OM OM))))) (y (b TM (b qa2 qa2)) (a (F 5 (d TO TO) (C 5 TO (E 5 TN (x (my 5 21 18) (y (b oE oE) pjN))))) D7))
abbrev qa4:=A 25 qa3 qa3
abbrev qa5:=B 50 qa4 qa4
abbrev Eo:=my 2 262 233
abbrev qa6:=a aB piD
abbrev qa7:=a aG qa6
abbrev Ep:=a (f aG KJ) qa7
abbrev qa8:=my 2 66 58
abbrev qa9:=a fL aO
abbrev TP:=f bI qa9
abbrev qbA:=f (f (f bH WB) qa9) TP
abbrev uZ:=a bH r9
abbrev qbB:=a uZ BP
abbrev TQ:=a Ip qa7
abbrev qbC:=C 6 (f (E 1 Eo (t Eo Ep)) (a (f O3 (E 1 qa8 (t qa8 yT))) pIR)) (j (d qbA (a qbB qbB)) (W TQ (t TQ TQ)))
abbrev qbD:=B 8 qbC qbC
abbrev qbE:=a (f KY (f AC (f qD (n pp0 Jo)))) pC5
abbrev TR:=a bH hS
abbrev qbF:=W Eo (f TP TP)
abbrev u0:=g TI TI
abbrev qbG:=a SV u0
abbrev qbH:=a u0 u0
abbrev TS:=mz 6 65 3
abbrev qbI:=O 3 bJ lO
abbrev qbJ:=j (b TS (b TS TS)) (a (j qbH (j u0 (u F7 qbI))) oH)
abbrev qbK:=n bS dQ
abbrev Er:=a Iv b2
abbrev TT:=a uZ b2
abbrev qbL:=d (f (m sN (a (f qbK qbK) psR)) Er) (a TT TT)
abbrev qbM:=D 15 (A 4 (W (p Eo qbA) (f qbE qbE)) (E 4 (a (e (my 2 130 115) (a TR TR)) (a (a Vp (a oT Vq)) (e (my 2 66 60) psD))) (D 2 qbF qbF))) (D 6 (j (j (j (a (a qbG qbG) oH) (a (j qbH (j u0 qaK)) oH)) qbJ) (a qbJ (e (my 3 131 128) (a (a (a (a w9 g7) pX9) nR) (a nR nR))))) (B 6 (my 6 524 275) (j qbL qbL)))
abbrev qbN:=s Ep Ep
abbrev qbO:=y (d peP (a tW tW)) (k qbN (q Ep qbN))
abbrev TU:=f (f Er Er) (a Er TT)
abbrev qbP:=w TU TU
abbrev qbQ:=f eH pDA
abbrev qbR:=a gZ (a LF LF)
abbrev qbS:=d (k (f qbQ qbQ) (f (f (f cG mT) K9) (f Ao (a g2 mS)))) (a qbR qbR)
abbrev qbT:=f pl6 (a pmA (b (my 4 33 28) (d oX oX)))
abbrev qbU:=c aG aG
abbrev TV:=e O1 qbU
abbrev qbV:=my 6 33 29
abbrev qbW:=b ppR i5
abbrev qbX:=c qbW qbW
abbrev TW:=p (t qbT qbT) (j (c TV (b TV TV)) (a (b (l qbV (q gS (s gS gS))) (b qbV (d i5 i5))) (c qbX qbX)))
abbrev qbY:=my 10 131 117
abbrev qbZ:=A 10 (y TW TW) (y TW (b (x qbY (k NV (q nO NV))) (b qbY (d tW tW))))
abbrev qb0:=D 85 (E 48 (B 16 qbD qbD) (D 24 qbM qbM)) (B 40 (B 25 (C 10 qbO qbO) (C 10 (E 12 TU (C 6 qbP qbP)) (B 10 (my 10 524 423) (y qbS qbS)))) (C 20 qbZ qbZ))
abbrev qb1:=a (e p7R kX) yD
abbrev qb2:=a (n dL PH) Im
abbrev qb3:=a Eh Eh
abbrev qb4:=f (a qb3 qb3) (f (b uU i7) (f Eh (H 1 fR p64)))
abbrev qb5:=b uY eY
abbrev qb6:=f (a p8A (b oE RV)) (t (e FW XK) (a (B 1 uC p58) qb5))
abbrev qb7:=s qb6 qb6
abbrev qb8:=my 3 33 24
abbrev qb9:=e qb8 (c hS hS)
abbrev qcA:=b Te Te
abbrev TX:=S 0 dP dZ
abbrev qcB:=S 0 TX TX
abbrev qcC:=a (c i7 qcA) (b (my 6 18 15) (b (mz 6 18 5) (d qcB qcB)))
abbrev qcD:=A 7 (q (x (d O0 O0) (j (s qb1 qb1) pGR)) (q (b (my 5 65 53) (e (my 4 65 51) (a (a qb2 qb2) Ig))) (t qb4 qb4))) (k (m qb7 qb7) (d (c (p p6B (f (m pnH (m aH (W aV Gi))) Gc)) (a qb9 qb9)) (a qcC qcC)))
abbrev qcE:=A 14 qcD qcD
abbrev TY:=my 21 524 452
abbrev qcF:=f bX KJ
abbrev u1:=a qcF (a bX qa6)
abbrev qcG:=s u1 u1
abbrev TZ:=q u1 qcG
abbrev qcH:=k qcG TZ
abbrev T0:=f m1 Kh
abbrev T1:=my 2 131 113
abbrev qcI:=a vI Tc
abbrev qcJ:=my 3 17 10
abbrev T2:=c (b MC MC) pqI
abbrev T3:=k (a (a (a rM rM) (a rM (e qcJ (e qcJ (a mZ (c iE bF)))))) T2) (j ppK (a (j ppP (p F9 ZP)) ppS))
abbrev T4:=l (d (W T1 (W T1 (D 2 T1 (f (f c0 rB) Ag)))) (a po9 (a qcI qcI))) T3
abbrev qcK:=E 11 (x T4 T4) (D 6 T4 (l T3 T3))
abbrev qcL:=A 21 qcK qcK
abbrev qcM:=B 691 (C 364 (A 168 p93 p93) (A 182 qaU qaU)) (C 326 (D 165 (B 100 qa5 qa5) qb0) (E 161 qb0 (B 84 (B 21 (A 28 qcE qcE) (B 21 TY (B 21 TY (B 21 TY (C 11 (y qcH qcH) (C 6 (k (f u1 u1) (f (f T0 T0) (a T0 Ah))) (j TZ TZ))))))) (A 42 qcL qcL))))
abbrev j2:=f aG poF
abbrev T5:=a mC d3
abbrev u2:=a j2 T5
abbrev qcN:=t u2 u2
abbrev T6:=W u2 qcN
abbrev qcO:=k qcN T6
abbrev qcP:=y qcO qcO
abbrev qcQ:=f u2 u2
abbrev T7:=a TR e7
abbrev qcR:=my 5 262 21
abbrev qcS:=f (f bH Fm) pC8
abbrev T8:=d T7 T7
abbrev qcT:=d (W (a pIU Ja) qcS) T8
abbrev qcU:=f nV (E 1 Vr Vv)
abbrev qcV:=mz 10 16 3
abbrev qcW:=mz 10 33 3
abbrev T9:=my 2 131 120
abbrev qcX:=a bH aO
abbrev qcY:=a (d qcX qcX) (e d3 (c d3 d3))
abbrev qcZ:=d (W T9 (W T9 (D 2 T9 pHB))) qcY
abbrev Ua:=C 14 (C 11 qcP (C 6 (p qcQ (f (f yV yV) (a psC T7))) (j T6 T6))) (A 7 (C 4 (k (b qcR qcR) (p (a T5 T5) (f qcS yV))) (m qcT qcT)) (C 4 (f (s qcU qcU) (f (d nV nV) (a (f (b qcV qcV) (F 1 EW (d (a xV b4) ND))) (b qcW qcW)))) (m qcZ qcZ)))
abbrev oI:=B 35 Ua Ua
abbrev oJ:=B 70 Ua oI
abbrev Ub:=B 105 oI oJ
abbrev u3:=B 175 Ub Ub
abbrev qc0:=e Ag (c FH (a i4 i4))
abbrev Uc:=f (e j5 JW) qc0
abbrev qc1:=g gI gI
abbrev qc2:=d (W K2 (W K2 pqH)) (a (a (a (a qc1 qc1) vI) zK) (d BP BP))
abbrev qc3:=my 5 131 22
abbrev qc4:=my 2 7 1
abbrev qc5:=a (c qc4 qc4) bT
abbrev qc6:=d (c qc5 qc5) Jg
abbrev qc7:=my 4 32 5
abbrev qc8:=d Bh (e aB rY)
abbrev qc9:=d (d pET tX) qc8
abbrev qdA:=my 6 8 2
abbrev qdB:=g mM (b qdA qdA)
abbrev qdC:=g qdB qdB
abbrev qdD:=my 4 6 0
abbrev qdE:=b qdD qdD
abbrev qdF:=a a0 qdE
abbrev Ud:=d qdF qdF
abbrev qdG:=d (d (c sG aB) rY) qc8
abbrev Ue:=k (m (q (a (a qc6 qc6) (d tX tX)) (q vV (e (f (a CI eU) sG) (a (b qc7 qc7) (c eI eI))))) (f qc9 qc9)) (m (s (d vV vV) (f (a qdC qdC) (f (g Ud Ud) (F 1 Ud (g (o H7 aN) (g qdE aE)))))) (f qdG qdG))
abbrev Uf:=A 14 (A 7 (k (q (s Uc Uc) qc2) (q (d Uc (b qc3 qc3)) qc2)) Ue) (A 7 Ue Ue)
abbrev qdH:=a Ni g6
abbrev qdI:=c (f (a (f gO gO) Ry) p9B) qdH
abbrev u4:=my 3 42 25
abbrev Ug:=b u4 u4
abbrev qdJ:=c pYT Ug
abbrev qdK:=d qdJ qdJ
abbrev qdL:=k (d qdK qdK) (k Sd (k (c Ug Ug) (p u4 qdI)))
abbrev qdM:=my 3 42 31
abbrev qdN:=b qdM qdM
abbrev qdO:=d (a (b p3A sZ) (a YG (b (mz 4 12 2) EO))) (c qdN qdN)
abbrev qdP:=d qdO qdO
abbrev Uh:=a (a aS e0) cJ
abbrev Ui:=m pcV pcX
abbrev Uj:=o bL pV4
abbrev Es:=c iC Uj
abbrev qdQ:=d CW CW
abbrev qdR:=mz 8 11 4
abbrev qdS:=a OB (b qdR qdR)
abbrev qdT:=my 3 21 15
abbrev qdU:=b qdT qdT
abbrev Uk:=mz 3 11 2
abbrev Ul:=c Uk (b Uk Uk)
abbrev qdV:=k (b (my 16 42 18) (d qdQ qdQ)) (k (b (my 8 42 25) (a qdS qdS)) (a (k (c qdU qdU) (e (j dB KC) (a puG Ul))) pLK))
abbrev qdW:=e Vo vA
abbrev qdX:=g qdW qdW
abbrev qdY:=g qdX qdX
abbrev Um:=a Fa (a h4 h4)
abbrev qdZ:=mz 6 8 2
abbrev qd0:=mz 6 16 2
abbrev qd1:=f z7 (E 1 (my 2 17 12) e6)
abbrev qd2:=o iI bN
abbrev qd3:=d qd2 qd2
abbrev qd4:=g qd3 qd3
abbrev qd5:=a qd4 qd4
abbrev qd6:=d Dg Dg
abbrev qd7:=g qd6 qd6
abbrev qd8:=mz 11 16 4
abbrev qd9:=d CX CX
abbrev qeA:=f (b qd8 qd8) (F 1 (d qd9 qd9) (d i9 Th))
abbrev qeB:=B 6 (my 21 131 65) (j (k (a (a qdY qdY) (d Um Um)) (k (a (a cC h8) cZ) (m (a (a (g (E 1 ppL pg8) PW) (b qdZ qdZ)) (b qd0 qd0)) (s qd1 qd1)))) (q (f qd5 (f qd7 (d (a (o Cg iA) Ec) p7Y))) (f qeA qeA)))
abbrev qeC:=d (a (e v9 eV) p5I) n6
abbrev qeD:=a qeC qeC
abbrev qeE:=a ML jA
abbrev qeF:=e hF pQ9
abbrev Un:=k (a uS uS) (k pMN (d (w (a qeE qeE) (a RE QS)) (a qeF qeF)))
abbrev Uo:=B 9 (C 6 qeB qeB) (A 6 (u (d qeD qeD) Un) (u Un Un))
abbrev Up:=B 84 oI (A 42 (A 21 (B 9 (A 6 (u (d (d (d qdI (e u4 (c u4 qdH))) Sd) p0Y) p01) (u qdL qdL)) (A 6 (u (d qdP qdP) (g (k (b (my 10 33 19) (d Uh Uh)) (k (b (my 5 33 19) Uh) (l (my 6 33 15) (p mN Ui)))) (g (b (mz 15 21 7) (d pUS pVX)) (d (e (a Es (a Ck Ck)) (b Pg Qm)) (b (mz 9 21 4) pOM))))) (u qdV qdV))) Uo) (A 21 Uo Uo))
abbrev Uq:=B 315 u3 (B 154 (B 105 (B 28 Uf Uf) oJ) Up)
abbrev qeG:=B 350 u3 u3
abbrev qeH:=my 2 32 10
abbrev qeI:=S 0 Ff aB
abbrev qeJ:=a E7 E7
abbrev qeK:=f (e (a (c qeH qeH) oZ) Ar) (e qeI qeJ)
abbrev Et:=a (T 1 Vx Om) (a (a fM eK) EZ)
abbrev qeL:=my 3 262 65
abbrev Ur:=a Ar (a hS hS)
abbrev qeM:=d (e (f (f fM m3) (S 0 m3 eK)) (a (a V7 Bh) qeJ)) (d Ur Ur)
abbrev qeN:=C 4 (s (f qeK qeK) (e Et (b qeL qeL))) (m qeM qeM)
abbrev Us:=f Ar pBU
abbrev qeO:=my 5 524 130
abbrev qeP:=my 2 262 197
abbrev qeQ:=E 1 qeP (t qeP Et)
abbrev qeR:=my 7 524 130
abbrev qeS:=C 7 (A 7 qeN qeN) (q (d (p (f Et Et) (f (f Us Us) (a Us Ur))) (b qeO qeO)) (d (f qeQ qeQ) (b qeR qeR)))
abbrev qeT:=B 105 oJ oJ
abbrev qeU:=C 1386 (D 665 qeG Uq) (E 693 (B 343 u3 (B 203 (B 70 oI oI) (B 98 oJ (B 70 Uf oI)))) (D 385 (B 154 Up Up) (B 210 Ub qeT)))
abbrev qeV:=s j2 j2
abbrev qeW:=k qeV (q j2 qeV)
abbrev qeX:=d nN nN
abbrev qeY:=d qeW (a (d aG (d l7 l7)) (a qeX qeX))
abbrev qeZ:=C 5 qeY qeY
abbrev qe0:=A 10 qeZ qeZ
abbrev qe1:=A 20 qe0 qe0
abbrev qe2:=B 40 qe1 (B 40 (my 40 524 481) qe1)
abbrev Ut:=my 5 524 481
abbrev Eu:=f (f NW NW) (a Lh pED)
abbrev qe3:=x Ut (x Ut (x Ut (k qcQ Eu)))
abbrev Uu:=C 5 qe3 qe3
abbrev qe4:=C 10 Uu Uu
abbrev qe5:=s rN rN
abbrev qe6:=a yM yM
abbrev Uv:=T 0 h9 h9
abbrev Uw:=a Uv Uv
abbrev qe7:=g p9 p9
abbrev qe8:=a qe7 qe7
abbrev Ux:=r h6 h6
abbrev Ev:=b p5 Il
abbrev qe9:=a Ev Ev
abbrev qfA:=f iR pqM
abbrev qfB:=a Uw (a yP Ik)
abbrev qfC:=f Nv NO
abbrev qfD:=n fZ Ux
abbrev qfE:=b Ih Ii
abbrev qfF:=c qfE qfE
abbrev qfG:=y (p (c qe5 (a qe6 (a Uw (a Uv Im)))) (b (q rN qe5) (a (a qe8 qe8) (a (a Ux (c Ev Ev)) (c qe9 qe9))))) (p (c (f qfA qfA) (a qfB qfB)) (b (d qfC prX) (a (a (a qfD qfD) qfF) (a (a (v fZ jW) (n lN (n fY Ux))) qfF))))
abbrev qfH:=d kX kX
abbrev Uy:=b qfH qfH
abbrev qfI:=r qX qX
abbrev qfJ:=p (c (s OV OV) (a qe6 (a Uw (T 0 yP Ik)))) (j (a Uy Uy) (j Uy (j (Z 24 0 0 (V (U qfI)) (U (V (U qfI)))) (c qH (n fY (g jQ jQ))))))
abbrev qfK:=v cL pF9
abbrev Uz:=g qfK kP
abbrev qfL:=mz 6 10 1
abbrev qfM:=c nI nI
abbrev qfN:=b jY jY
abbrev qfO:=a (n qfK (X 6 0 0 (V jY) (b qfN qfN))) qa1
abbrev qfP:=t qfO qfO
abbrev qfQ:=F 4 (d (e (a Uz (b qfL qfL)) (c qfM qfM)) (a IK IK)) (F 2 qfP qfP)
abbrev qfR:=A 20 (C 10 qfG qfG) (A 10 (C 5 qfJ qfJ) (y qfQ qfQ))
abbrev qfS:=C 40 qfR qfR
abbrev qfT:=w Eu Eu
abbrev qfU:=B 15 qcP (C 9 qfT (E 6 Eu qfT))
abbrev qfV:=t j2 j2
abbrev qfW:=W j2 qfV
abbrev qfX:=c cO cO
abbrev qfY:=f qfX (a (f ZJ pzW) H8)
abbrev qfZ:=D 6 (l (j qfW qfW) (W (a Lh (a pBV NL)) (f qfY qfY))) (B 6 (a T8 T8) (j (j JV (p pCW pCX)) (j JV (c (l (my 3 66 60) qfC) Lw))))
abbrev qf0:=E 40 (D 25 qfU qfU) (D 30 Uu (A 15 qfZ qfZ))
abbrev qf1:=d Cs Cs
abbrev UA:=C 5 qf1 (C 5 (c Cr (b Cr (b Cr OY))) Tq)
abbrev qf2:=c DQ DQ
abbrev qf3:=d qf2 qf2
abbrev UB:=d qf3 qf3
abbrev UC:=my 5 17 8
abbrev qf4:=j (g UB UB) (u UB (u (o c9 HW) (k (b UC (b UC UC)) (a (O 3 aQ qbI) c7))))
abbrev qf5:=B 11 (x UA UA) (B 6 UA (l qf4 qf4))
abbrev qf6:=f (b Sj fD) (e p22 (c CL pLR))
abbrev qf7:=f d1 (a (s b8 iY) fT)
abbrev qf8:=n d8 B7
abbrev qf9:=mz 11 11 5
abbrev qgA:=b DE DE
abbrev qgB:=c qgA qgA
abbrev qgC:=g (q jM (D 2 eA (B 1 qf7 qf7))) (e eA (e dD (g (c qf8 qf8) (b (b qf9 qf9) (g (c DE Ry) (d qgB qgB))))))
abbrev UD:=A 21 qf5 (D 12 (A 4 (u (D 2 Db (b (s qf6 qf6) (d R7 R7))) (c (b (b (d (p jV nH) pMV) eC) uD) C6)) (B 2 qgC qgC)) qaS)
abbrev qgD:=a (d (a pM9 (g uB uN)) (d Ed Ed)) (d (b y7 (my 9 33 11)) (d zK zK))
abbrev qgE:=B 6 qgD (a (g (k Dd Dd) (d jP pZW)) (b uQ D6))
abbrev UE:=a (u jN (k nW (k Pk pQ2))) (g jN pZ7)
abbrev qgF:=C 348 (B 200 (B 80 qe2 qe2) (B 160 (C 20 qe4 qe4) (A 80 qfS qfS))) (E 168 (B 90 qf0 qf0) (A 84 (A 42 UD UD) (A 42 UD (A 21 qf5 (D 12 (l qgE (l qgD UE)) (B 6 qgE (l UE UE)))))))
abbrev qgG:=C 708 qgF qgF
abbrev qgH:=l (d qfV qcY) (d (c pHC (a (a pl1 mY) Lw)) (a (e Aw qfX) (a OJ OJ)))
abbrev qgI:=D 5 qgH qgH
abbrev qgJ:=C 10 qgI qgI
abbrev qgK:=x (d BX BX) (x (my 10 131 120) qeW)
abbrev qgL:=C 5 qgK qgK
abbrev UF:=my 3 131 49
abbrev qgM:=k (f pB2 pwX) (p UF (p UF pf9))
abbrev UG:=mz 3 65 1
abbrev UH:=b UG UG
abbrev qgN:=f (c UH UH) (a (a (a (Z 3 1 0 pZ1 (V (r lB lB))) J1) (c IQ IQ)) (c Kb Kb))
abbrev UI:=a (a A9 y4) (a Ax y6)
abbrev UJ:=a UI Sv
abbrev qgO:=k UJ (p UF (j (d UI UI) (l (my 6 66 62) (q mB (s mB mB)))))
abbrev qgP:=l qgO qgO
abbrev qgQ:=B 45 (C 20 qgJ qgJ) (B 25 (C 10 qgL qgL) (C 12 (C 5 (B 4 qgM qgM) (p (t qgN qgN) (c (j (c IT IT) (a prP (c Bi Bi))) (c UJ UJ)))) (C 6 qgP qgP)))
abbrev qgR:=b Nr Nr
abbrev qgS:=c qgR qgR
abbrev qgT:=g qgS qgS
abbrev qgU:=g (g (o tD (X 8 0 0 oP (V oP))) p47) (g Dq Dq)
abbrev qgV:=j (a vJ vJ) (j DN (w z4 zC))
abbrev UK:=my 5 33 9
abbrev qgW:=c (l uW (d (p qb8 qgV) (b UK (b UK UK)))) (b uV (b uW uW))
abbrev qgX:=A 6 (j (D 2 (a qgT qgT) (b (f qgU qgU) p7W)) pWU) (j qgW qgW)
abbrev qgY:=f (c eM eM) (a (f j3 Xg) (c j7 j7))
abbrev qgZ:=c (f peN (f cO Kh)) (a pIO (a (b (my 3 65 59) qaF) sS))
abbrev qg0:=f NX qc0
abbrev UM:=a mY mY
abbrev qg1:=my 3 131 117
abbrev qg2:=e oF (e oF (c oF (b oF S6)))
abbrev qg3:=mz 11 12 6
abbrev qg4:=b qg3 qg3
abbrev qg5:=o (e jT (e jT (e jT (e jT pKX)))) (b qg4 qg4)
abbrev qg6:=c (g (L 3 GS (e SU AJ)) (c qg2 qg2)) (b qg5 qg5)
abbrev qg7:=c Uj Uj
abbrev qg8:=f pc2 (b (a (o vP kP) cY) (e (my 3 18 8) (a qg7 qg7)))
abbrev qg9:=c b4 b4
abbrev qhA:=g qg9 qg9
abbrev UN:=my 5 33 21
abbrev qhB:=b pX pX
abbrev qhC:=r qhB qhB
abbrev UO:=a qhC qhC
abbrev UP:=a UO (c (my 5 17 14) (a qT (c uY (b uY qb5))))
abbrev qhD:=X 9 0 0 pZU (V n9)
abbrev qhE:=r DR DR
abbrev UQ:=g mQ mQ
abbrev qhF:=l (k (a (e (b h3 B6) (c fU fU)) (b (g n9 n9) (g qhD qhD))) (k (a (a qhE qhE) Oq) (w Um (j N5 (a (H 3 Ay (l Ou (p oL DY))) pHY))))) (d (c (l kB (j (a UQ UQ) (j UQ p6V))) (b kA p9L)) (e (b kA rY) (e kA (c oH oH))))
abbrev qhG:=A 12 (A 6 (u qg6 qg6) (l (s (s qg8 qg8) (e (a (a (r nP pC) pQ) (b cJ cJ)) (a (b SQ (a qhA qhA)) pF6))) (d (c (c (p (my 3 33 27) (l (mz 4 33 3) pHM)) (b UN (b UN UN))) UP) (c UP UP)))) (A 6 qhF qhF)
abbrev qhH:=mz 10 32 5
abbrev qhI:=b qhH qhH
abbrev qhJ:=b BC BC
abbrev qhK:=f qd5 (f qd7 (d (a (a pH kG) Jj) pIX))
abbrev qhL:=my 2 33 25
abbrev qhM:=my 3 10 3
abbrev qhN:=a DL uW
abbrev qhO:=mz 10 65 5
abbrev UR:=mz 10 35 5
abbrev qhP:=y (a (a (g nM B8) Cp) (b UR (b UR UR))) (y El (a (F 5 Td (C 5 (S 0 iX iX) (G 3 (t gO gO) pU))) Cp))
abbrev qhQ:=g Gz Hf
abbrev US:=b uV (d vX (d KV KV))
abbrev qhR:=C 10 (y (c (x (my 10 65 34) (y (b qhI qhI) (y (b Rl Rl) (g (d (D 5 BC (j (L 1 SC SC) (l wH zP))) (c qhJ qhJ)) (b CD CD))))) (c wQ wQ)) (w (B 1 qhK qhK) (b (f (q (e qhL VB) (W qhL (t m3 m3))) (f VJ (F 1 EW (s vF (d dU (b qhM qhM)))))) (b qhN qhN)))) (D 5 (x (a (b qhO qhO) (a DL DL)) qhP) (b qhP (a (a (b (my 10 32 19) (a qhQ qhQ)) US) (a US US))))
abbrev UT:=my 9 11 5
abbrev qhS:=b UT UT
abbrev u5:=b UT (b qhS qhS)
abbrev qhT:=a (g p6W u5) (g u5 u5)
abbrev UU:=mz 11 15 5
abbrev qhU:=b UU UU
abbrev qhV:=b UU (b qhU qhU)
abbrev qhW:=b fH (b fH fH)
abbrev qhX:=d qhW qhW
abbrev qhY:=j (b qhV qhV) (r (l qhX (b (d pUH (b QO pQR)) qhX)) (c u5 u5))
abbrev qhZ:=b BQ (b BQ (b BQ mV))
abbrev UV:=my 5 131 27
abbrev qh0:=a mO (S 0 eW TX)
abbrev qh1:=k (b UV (b UV UV)) (j (e (my 3 65 52) (b prT gZ)) (e ps8 (a qh0 qh0)))
abbrev qh2:=E 11 (A 6 (y (b qhT qhT) (a (r (b (x QG (g pHI CK)) Dn) (b Dn Dn)) p62)) (j qhY qhY)) (D 6 (E 5 (a (c hY (b hY Wm)) (a qhZ qhZ)) (c (x ptI (k pq2 (m (f cG g2) (f g2 g2)))) ptJ)) (l qh1 qh1))
abbrev qh3:=my 7 15 15
abbrev qh4:=b (mz 7 15 7) qh3
abbrev qh5:=e fU (b qh3 (b qh4 qh4))
abbrev qh6:=b S5 S5
abbrev qh7:=a SZ (c FM FM)
abbrev qh8:=d qh7 qh7
abbrev qh9:=g (o (c p63 (b qh6 qh6)) pPQ) (b (my 12 16 15) (g qh8 qh8))
abbrev UW:=my 3 33 26
abbrev Ew:=c d2 pDM
abbrev qiA:=d Ew Ew
abbrev Ex:=my 2 33 26
abbrev UX:=F 2 (d (d (w e8 (p UW (w UW (l UW tO)))) Ew) qiA) (q qiA (e (B 2 e8 (W Ex (W Ex (D 2 Ex (f (S 0 (a cA b6) aI) hT))))) (c uX uX)))
abbrev qiB:=A 10 (F 5 (F 2 (u (g qh5 qh5) (g (W (a p5W (b P2 P2)) (t Pa Pa)) (g (c t1 t1) (g tM tM)))) (F 1 qh9 qh9)) UX) (F 5 UX UX)
abbrev qiC:=g pvT (d Mk Mk)
abbrev Ey:=my 3 20 7
abbrev qiD:=e Ey (d Bo Bo)
abbrev qiE:=d Oa Oa
abbrev UY:=F 2 (d pEQ qiE) (q qiE (e (B 2 o4 (W Ex (t i3 i3))) (c nR nR)))
abbrev qiF:=b IJ IJ
abbrev qiG:=b dA Eg
abbrev UZ:=r qiG qiG
abbrev qiH:=g qiF UZ
abbrev U0:=b wV wV
abbrev qiI:=j (a qiH qiH) (j (c UO UO) (u (c U0 U0) (w U0 (l M2 (l k7 (l k7 (u bN pFP)))))))
abbrev qiJ:=k qiI qiI
abbrev U1:=c (mr 2 40) s3
abbrev U2:=mz 6 40 3
abbrev U3:=b U2 U2
abbrev U4:=b U3 U3
abbrev qiK:=c U4 U4
abbrev qiL:=o p3M jD
abbrev qiM:=f qiL qiL
abbrev qiN:=g Qn Qn
abbrev qiO:=a qiN qiN
abbrev U5:=c pSA mK
abbrev qiP:=W U5 (t U5 U5)
abbrev qiQ:=mz 6 20 3
abbrev Ez:=b qiQ qiQ
abbrev u6:=b Ez Ez
abbrev qiR:=c (b qiP Ez) u6
abbrev U6:=c u6 u6
abbrev qiS:=b z8 p6E
abbrev qiT:=c qiS qiS
abbrev qiU:=g (d qiR U6) (g qiT qiT)
abbrev qiV:=o (e lH (c p1 p1)) (d Ps Ps)
abbrev qiW:=b pv1 (a qiV qiV)
abbrev qiX:=mz 5 20 2
abbrev qiY:=b qiX qiX
abbrev U7:=b qiY qiY
abbrev qiZ:=c sD (b Az Az)
abbrev qi0:=d qiZ qiZ
abbrev qi1:=v (n iY oG) (e cE gM)
abbrev qi2:=F 1 qi1 qi1
abbrev qi3:=e (my 2 15 12) (c yX yX)
abbrev qi4:=a (c (a qi3 qi3) (a Tf Tf)) (a (a CS (c vM (a d8 d8))) (a (b SG (e nL Nz)) (a CS (c i0 d8))))
abbrev qi5:=F 2 (d ME ME) (F 2 k2 (F 2 FO (F 2 x8 (F 2 pvQ (g (O 2 cR pjA) aN)))))
abbrev qi6:=a BB (b (my 4 12 12) (mz 4 12 4))
abbrev EA:=d qi6 qi6
abbrev qi7:=d EA EA
abbrev qi8:=S 0 fW fW
abbrev qi9:=d qi8 qi8
abbrev qjA:=g Ht qi9
abbrev qjB:=k (b (my 16 40 39) (a qi7 qi7)) (k (b (my 8 40 39) (a EA EA)) (k (a (b (my 3 20 19) (a eZ NN)) nI) (a (p (b Ey Ey) (p Ey py9)) (a qjA qjA))))
abbrev qjC:=A 10 (C 5 (y (d qiW qiW) (g (d (c (D 5 (d tF tF) (m OL (t q1 q1))) U7) (c U7 U7)) (g qi0 qi0))) (d (f (m qi2 qi2) (d (f p7X (a pUZ (c fP Do))) (a (c uU qcA) (a tU pNC)))) (d qi4 qi4))) (B 6 (F 2 qi5 qi5) (u qjB qjB))
abbrev qjD:=my 10 17 17
abbrev qjE:=my 10 35 35
abbrev qjF:=a (a (g dT (b Jz Jz)) (b qjD qjD)) (b qjE qjE)
abbrev qjG:=g A6 A6
abbrev qjH:=my 3 5 1
abbrev qjI:=e cL (b qjH qjH)
abbrev qjJ:=mz 5 18 1
abbrev qjK:=b qjJ qjJ
abbrev qjL:=a (a (B 1 qjI qjI) p3D) (b qjK qjK)
abbrev U8:=b tT Ch
abbrev qjM:=a bT I9
abbrev U9:=r x0 x0
abbrev qjN:=my 5 30 6
abbrev qjO:=c aN yN
abbrev qjP:=a (c (b qjN qjN) (a U8 U8)) (a (n qjO (c Oz (a kR kR))) (a (b SG (e lA (c lA pfL))) (v qjO (Z 20 0 0 (U (V (U iA))) (V (U kR))))))
abbrev qjQ:=f (b tT nU) (E 1 zE (b (mr 4 18) Hg))
abbrev Va:=mz 5 19 1
abbrev Vb:=a (a (e iZ (c iZ BA)) (b Eb Ec)) (b Va (b Va Va))
abbrev qjR:=c qjQ Vb
abbrev qjS:=s qjR qjR
abbrev Vc:=c Vb Vb
abbrev qjT:=F 1 (q qjS qjS) (d (e qjQ Vc) (d Vc Vc))
abbrev qjU:=e uZ (c uZ uZ)
abbrev qjV:=e (b (j pgN pgW) (a pgV sA)) (b qjU qjU)
abbrev qjW:=k qjV qjV
abbrev qjX:=e k7 qiF
abbrev qjY:=g qjX qjX
abbrev qjZ:=g qjY qjY
abbrev qj0:=a UZ UZ
abbrev qj1:=u qjZ (d qiR qj0)
abbrev qj2:=D 2 u6 (B 2 Ez (f Uz Uz))
abbrev q2L:=A 85 (B 45 (B 20 qiB qiB) (B 25 (A 10 (F 5 (l (F 2 (g k2 k2) (q peZ (q yA (d (t HF HF) HH)))) (k (a qiC qiC) (k (a qiD qiD) (k pw7 (p (my 3 40 14) (a (l Hr (a (g ZD wU) HY)) (d nI nI))))))) UY) (F 5 UY UY)) (A 13 (C 6 qiJ qiJ) (F 6 (C 4 (d (c (b (W U1 (t U1 U1)) U3) U4) qiK) (C 4 qiK (c (B 4 (b U2 (my 6 40 20)) (m qiM qiM)) (a qiO qiO)))) (u qiU qiU))))) (B 45 (B 20 qjC qjC) (B 25 (A 10 (C 5 (x (d qjF qjF) (y (b (my 20 32 31) (g qjG qjG)) (g (d (d (f (m P0 P0) (t QF m6)) nD) sW) (d sW sW)))) (d (f (E 4 (e pID (b (mz 4 32 1) (my 4 32 8))) (D 2 qjL qjL)) (e (mr 5 33) (e (a (b nU U8) (c (d qjM qjM) p5N)) (a (a U9 U9) (a U9 (n uR (r yN yN))))))) (d qjP qjP))) (F 5 qjT qjT)) (A 13 (C 6 qjW qjW) (C 5 (y qj1 (u (q U6 qj2) (k U6 (w u6 (b qiP (c Np Np)))))) (m qj1 (F 2 qjZ (d qj2 qj0)))))))
abbrev qj3:=my 2 32 12
abbrev qj4:=e (a (c qj3 qj3) vQ) m1
abbrev qj5:=my 4 33 12
abbrev qj6:=d (b qj5 qj5) (a (a pzZ Du) (d wS wS))
abbrev qj7:=a (d qj4 qj4) (a qj6 qj6)
abbrev qj8:=my 11 262 93
abbrev EB:=u jN p7E
abbrev qj9:=j EB EB
abbrev qkA:=my 3 262 37
abbrev qkB:=a (a pmY pNX) WH
abbrev qkC:=a O7 (a j6 j6)
abbrev qkD:=e qcF (a (c Ct Ct) (c mP mP))
abbrev qkE:=f mT mT
abbrev qkF:=c (m yU qkE) (a ppI UM)
abbrev qkG:=a ppE T2
abbrev qkH:=c (m prA qkE) (a (a Lv mY) UM)
abbrev qkI:=b fV fV
abbrev qkJ:=Z 0 0 0 (U (V (U fV))) (r qkI qkI)
abbrev qkK:=n aX (r qkJ qkJ)
abbrev qkL:=a qkK qkK
abbrev Vd:=mz 5 33 1
abbrev qkM:=a (a (a qkL qkL) (b Vd (b Vd Vd))) T2
abbrev qkN:=A 6 (k (d qkF qkG) (k qkG (p (my 3 131 115) qkF))) (k (d qkH qkM) (k qkM (p (my 3 131 116) qkH)))
abbrev qkO:=f eH Om
abbrev qkP:=my 5 262 56
abbrev qkQ:=c oZ eK
abbrev Ve:=f eH qeI
abbrev qkR:=k (a (b qaH hY) (e (my 2 66 51) (a qkQ qkQ))) (W Ve (t Ve Ve))
abbrev qkS:=B 12 (C 6 (d (p (my 2 262 206) (f (t qkO qkO) (f JW (a (f yR pp7) JY)))) (b qkP qkP)) (j qkR qkR)) qkN
abbrev Vf:=a Kp (a (a eL bP) kU)
abbrev qkT:=s Vf Vf
abbrev qkU:=a Iv e7
abbrev qkV:=k (t qkU qkU) (j K7 (a (j sH qaL) sI))
abbrev qkW:=f bX (a gS aB)
abbrev Vg:=my 2 65 39
abbrev qkX:=c (W (my 2 131 71) (f (f eL gV) VU)) (a (c Lz sN) po7)
abbrev qkY:=C 14 (B 10 (k qkT (q Vf qkT)) (y qkV qkV)) (C 9 (x (my 5 262 223) (b (k (f qkW qkW) (f (f (f NK l9) pnR) (f m1 Is))) (a (a gZ (a mV mR)) (a gZ g3)))) (A 4 (c (x (my 5 131 72) p95) (a (b (mz 5 65 3) (e Vg (e Vg (e Vg aG)))) tI)) (D 2 qkX qkX)))
abbrev Vh:=c (my 5 65 38) (b r3 r3)
abbrev qkZ:=r Pt Pt
abbrev qk0:=e iC sJ
abbrev qk1:=v o0 qi9
abbrev qk2:=a qk1 qk1
abbrev qk3:=a (a qk2 qk2) (d (a (a Ck Es) (a Es Es)) (b p7Z o6))
abbrev qk4:=d (m (b (my 4 32 28) KX) (a (f xJ xJ) (e (my 3 17 8) (a mZ sJ)))) (b (my 7 65 60) (a (a (a p1U piV) (b (mz 7 16 7) (my 7 16 16))) (b (mz 7 33 7) (my 7 33 33))))
abbrev qk5:=c pSY Hs
abbrev qk6:=c qk5 qk5
abbrev qk7:=mz 10 10 9
abbrev qk8:=a (g qk6 qk6) (b (g (d aA (b GB GB)) (b qk7 qk7)) (o Nq (v aA Se)))
abbrev qk9:=a Tg p6T
abbrev qlA:=c AY AY
abbrev qlB:=c qlA qlA
abbrev qlC:=mz 5 21 5
abbrev qlD:=b qlC (b qlC (my 5 21 21))
abbrev qlE:=u (d qlB qlB) (k (b s1 s1) (c (b (p uO (m n8 (s i9 i9))) (b Rf Rf)) (c qlD qlD)))
abbrev EC:=mz 5 65 1
abbrev ED:=my 5 65 13
abbrev qlF:=b EC ED
abbrev qlG:=a (g pS8 bN) zV
abbrev qlH:=g uL uL
abbrev qlI:=a qlH qlH
abbrev qlJ:=n b7 pWH
abbrev qlK:=b qlJ qlJ
abbrev qlL:=c UG UH
abbrev qlM:=c qlL qlL
abbrev qlN:=e a8 (b (mz 6 10 5) Nq)
abbrev qlO:=b fF zF
abbrev qlP:=my 6 33 27
abbrev qlQ:=a (g Bg (d kZ MA)) (b (mz 11 18 11) (my 11 18 18))
abbrev qlR:=b QT (c nC nC)
abbrev qlS:=c Ul Ul
abbrev qlT:=c hJ aK
abbrev qlU:=u (b Mu Mu) (k (c qlR qlR) (j (b A3 A3) (p qlS (c (u (g qlT qlT) (X 9 0 3 (mz 6 6 4) (V p5G))) qlS))))
abbrev q3G:=E 100 (B 42 (B 15 (B 18 (d (a qj7 qj7) (b qj8 qj8)) (A 9 (A 6 (j (g jN jN) EB) qj9) (A 6 (j (g jN pN8) EB) qj9))) (B 12 (q (d (e (a KR (a Ct (a aB oX))) (b qkA qkA)) (a qkB qkB)) (q (e (my 2 262 225) (a qkC qkC)) (f qkD qkD))) qkN)) (B 21 qkS qkS)) (B 42 (B 29 qkY qkY) (A 21 (A 11 (x (C 5 (d Vh Vh) (C 5 Vh (D 5 r3 (b (p (f (a CI b9) eN) (j pqT plR)) r3)))) (C 4 (e (f (b O9 O9) (f (a qkZ qkZ) (a (n x2 (b C2 C2)) (c qk0 qk0)))) (b qk3 qk3)) (B 2 qk4 qk4))) (B 6 (C 5 (a qk8 qk8) (C 5 (a qk9 qk9) (E 5 (my 5 66 28) (a (x pES (y (b xL xL) (y (b HR HR) (G 5 k4 FU)))) Ew)))) (j qlE qlE))) (A 11 (x (C 5 qf1 (C 5 Cs Tq)) (C 5 (b (mz 10 65 9) (e (b qlF qlF) (c (b EC (b EC EC)) (b ED (b ED ED))))) (e (j (b (f qlG qlG) (a qlI qlI)) (j (b (my 6 16 5) (a qlK qlK)) (l (my 6 17 6) (j pLZ (l (my 6 9 4) (g DY j1)))))) (c qlM qlM)))) (B 6 (m (k (a (b (my 10 16 13) (g qlN qlN)) (g (c qlO qlO) (b DF Ee))) (k (a tR (b (my 5 17 15) (b S0 S0))) (l qlP (l qlP (p hS qgV))))) (d (q B9 (c (W jB (W jB (W jB (f piL (f oW pcW))))) (e Wq Wt))) (b (my 11 33 31) (b qlQ qlQ)))) (j qlU qlU)))))
abbrev qlV:=A 345 (C 175 (A 85 qgQ qgQ) (E 84 (D 48 (C 21 (A 11 qgX qgX) (D 10 (B 4 (q (p (f sE sE) peT) (W pIH (f qgY qgY))) (q qgZ qgZ)) (y (l (s qg0 qg0) (d (c pIA (a (a (a KP Ns) mY) UM)) (e qg1 (c qg1 (a Ln sS))))) Tu))) (A 24 qhG qhG)) (B 44 (A 20 qhR qhR) (A 22 qh2 qh2)))) (C 175 q2L q3G)
abbrev qlW:=C 690 qlV qlV
lemma q3H:M 2 1 2 0 0 1 0 0 0 0 0:=Q rfl
lemma q3I:M 2 1 2 0 0 1 0 0 0 1 0:=Q rfl
abbrev qlX:=my 2 33 3
abbrev qlY:=my 2 131 13
abbrev qlZ:=my 2 262 25
abbrev EE:=f qbU (c pEA Ad)
abbrev ql0:=W (my 2 262 237) (f EE EE)
abbrev EF:=s EE EE
abbrev ql1:=m EF EF
abbrev ql2:=a (e pCG oY) KN
abbrev ql3:=mz 7 32 2
abbrev ql4:=mz 7 15 2
abbrev ql5:=a (b ql4 ql4) (e zE (a Ng Ng))
abbrev ql6:=m (q (f (e rZ (d z6 z6)) (e yT (a ql2 ql2))) (q (a O7 Jb) (t LO LO))) (q (a (a (b ql3 ql3) (e vD (d ER ER))) (a ql5 ql5)) (q (a O3 Jb) (t jC jC)))
abbrev ql7:=y ql6 ql6
abbrev ql8:=q EF EF
abbrev ql9:=A 4 ql8 ql8
abbrev qmA:=mz 15 16 6
abbrev qmB:=mz 15 33 6
abbrev qmC:=q (a (a (b qmA qmA) (d (a zJ zJ) pqB)) (b qmB qmB)) (q (e rZ (e rZ Kq)) (e (f pmX zH) Kq))
abbrev EG:=c mN i4
abbrev Vi:=e eR (e eR (e eR (d kN D4)))
abbrev qmD:=my 16 62 26
abbrev qmE:=my 8 62 26
abbrev qmF:=my 2 62 36
abbrev qmG:=a (d (T 1 (c bQ bQ) e1) (b Wr sL)) sK
abbrev qmH:=A 9 (q qmC qmC) (u (u (k (d (e mN EG) (a (o iB (o bM uN)) (a uN uN))) (d (d Ui EG) (d rV rV))) (k (a (g D4 (d kN Vi)) (g Vi Vi)) (d (d Ui rV) (d EG EG)))) (k (b qmD qmD) (k (b qmE qmE) (q (E 1 qmF (E 1 qmF (a (f W9 CI) (a D2 b9)))) (f qmG qmG)))))
abbrev qmI:=A 13 qmH qmH
abbrev q3K:=J 52 (J 26 (J 10 (J 8 (J 4 (i (i (i (i (i (i (i (i (z q3H q3I) (N (V (U eE)))) (N oQ)) (N (U plQ))) (N (U plO))) (N (U (c qlX qlX)))) (N (U Ja))) (N (U (c qlY qlY)))) (N (U (c qlZ qlZ)))) (N (m ql0 ql0))) (N (A 4 ql1 ql1))) (N ql7)) (N (C 16 ql7 (A 8 ql9 ql9)))) (N (A 26 qmI qmI))
lemma q3L:Aug 123 524 644 32201 0 0 0:=(V (U (combine (by decide) (J 21925 (I 5084 (J 2647 qHN (I 1350 (I 675 qJF (N (U LU))) (N (U (C 675 LU LU))))) qW0) (I 11094 (I 5519 (K 2590 (I 1509 (K 686 (K 315 (K 51 qXB (N (V (U pNP)))) (N (V (U pPC)))) (N (L 315 qYA pPC))) (N (A 696 (B 546 (F 192 (D 39 (B 18 pT6 pT6) qYJ) (D 96 pU9 pU9)) (C 273 pV7 pV7)) qZB))) (N (U (F 1442 (L 574 p34 p34) (B 721 p9H p9H))))) (N (U (B 2737 (C 1391 qcM qcM) (C 1407 (D 665 Uq Uq) (E 707 qeG (D 357 u3 (B 210 (B 105 (B 21 qeS qeS) oJ) qeT)))))))) (N (U (B 5592 (C 2751 qeU qeU) (B 2760 (C 1416 qgG qgG) (C 1380 qlW qlW))))))) q3K)))

end SmallFifty.Trees

namespace SmallFifty

theorem span_123_524 : CriticalTensor.Spans 123 524 644 32201 := CriticalAugmented.zero_iff_spans.mp Trees.q3L

end SmallFifty

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R2_H2_R3.H3 := by
  exact SmallFifty.span_123_524
