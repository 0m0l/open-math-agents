import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1_H2_R3

/- Tangent spanning for the initial case at deficit 32.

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

namespace SmallEleven.Trees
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
abbrev f:=@K 0
abbrev g:=@A 1
abbrev h:=@I 0
abbrev i:=@F 0
abbrev j:=@A 3
abbrev k:=@A 2
abbrev l:=@G 0
abbrev m:=@C 3
abbrev n:=@H 0
abbrev o:=@E 3
abbrev p:=@B 3
abbrev q:=@C 2
abbrev r:=@J 0
abbrev s:=@D 1
abbrev t:=@C 1
abbrev u:=@L 0
abbrev v:=@O 0
abbrev w:=@F 3
abbrev x:=@C 6
abbrev y:=@S 0
abbrev z:=@D 3
abbrev W:=@C 9

lemma pJX:M 3 3 1 0 0 0 4 1 0 0 0:=R rfl
lemma pJY:M 3 3 1 0 0 0 4 1 0 0 1:=R rfl
lemma pJZ:M 3 3 1 0 1 0 4 1 0 0 2:=R rfl
lemma pJ0:M 3 3 1 0 1 0 4 1 0 0 3:=R rfl
lemma pJ1:M 3 3 1 0 1 0 4 1 0 0 4:=R rfl
lemma pJ2:M 3 3 1 0 0 1 4 1 0 0 5:=R rfl
lemma pJ3:M 1 3 6 0 9 1 0 1 0 3 0:=P rfl
lemma aE:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev bC:=i aE aE
abbrev aG:=l aE bC
lemma pJ4:M 1 3 3 0 3 0 0 1 0 6 0:=P rfl
abbrev aC:=mz 2 3 1
abbrev aH:=v aC aE
abbrev d2:=mz 3 3 2
lemma pJ5:M 1 4 4 0 4 1 0 1 0 9 0:=P rfl
abbrev pW:=mz 4 4 3
abbrev pX:=b pW pW
abbrev e6:=my 3 7 4
abbrev zR:=b e6 e6
lemma pJ6:M 3 13 1 0 7 0 16 1 0 0 6:=R rfl
lemma pJ7:M 3 13 1 0 7 0 16 1 0 0 7:=R rfl
lemma pJ8:M 1 6 2 0 0 0 4 1 0 0 8:=P rfl
abbrev Mf:=my 2 6 0
abbrev pY:=c Mf Mf
abbrev e7:=my 3 7 7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pJ9:M 1 13 16 0 112 0 4 1 0 0 10:=P rfl
abbrev Mg:=mz 13 16 6
lemma pKA:M 2 2 1 0 0 0 2 1 3 0 0:=R rfl
lemma pKB:M 2 2 1 0 0 0 2 1 3 0 1:=R rfl
lemma pKC:M 2 2 1 0 0 0 2 1 5 0 0:=R rfl
lemma pKD:M 2 2 1 0 0 0 2 1 5 0 1:=R rfl
abbrev bD:=mr 2 4
abbrev cH:=mz 2 2 1
abbrev aN:=mz 2 2 2
abbrev e8:=X 0 0 0 aN (V aN)
abbrev bE:=Z 2 0 0 (U (V (U cH))) e8
abbrev jY:=i bE bE
abbrev aU:=mz 2 5 1
abbrev g7:=c aU aU
abbrev pZ:=y e8 g7
abbrev jZ:=d pZ pZ
abbrev e9:=b (my 4 6 6) (mz 4 6 4)
abbrev d3:=my 2 4 2
abbrev zS:=c d3 d3
abbrev j0:=e bD zS
abbrev p0:=T 0 e8 e8
abbrev b3:=d p0 p0
abbrev Mh:=l j0 b3
abbrev Mi:=g e9 Mh
abbrev zT:=my 2 5 3
abbrev j1:=mz 2 4 1
abbrev bF:=c j1 j1
abbrev j2:=Z 2 0 0 (U (V (U cH))) bF
abbrev Mj:=mz 3 8 1
abbrev Mk:=b Mj Mj
abbrev Ml:=a (e zT j2) Mk
abbrev Mm:=c Ml Ml
abbrev zU:=mr 2 2
abbrev zV:=c zU cH
abbrev bG:=c aC aC
abbrev d4:=y zV bG
abbrev zW:=E 1 zT d4
abbrev zX:=mz 3 5 2
abbrev p1:=b zX zX
abbrev p2:=c zW p1
abbrev aV:=n aC aG
abbrev bQ:=n aC aV
abbrev p3:=c bQ bQ
abbrev fA:=my 2 4 3
abbrev j3:=e fA p0
abbrev zY:=i j3 j3
abbrev zZ:=mz 4 7 1
abbrev fB:=b zZ zZ
abbrev z0:=a zY fB
abbrev Mn:=c (a p2 p3) (c z0 z0)
lemma pKH:M 1 5 4 0 10 0 0 1 0 13 0:=P rfl
abbrev j4:=mz 4 5 2
lemma pKI:M 1 3 4 0 6 0 0 1 0 18 0:=P rfl
abbrev d5:=my 3 4 2
lemma pKJ:M 2 1 4 0 2 2 0 1 0 21 0:=Q rfl
lemma pKK:M 2 1 4 0 2 2 0 1 0 22 0:=Q rfl
lemma pKL:M 2 1 4 0 2 2 0 1 0 23 0:=Q rfl
lemma pKM:M 1 2 2 0 0 0 0 1 0 24 0:=P rfl
abbrev z1:=my 5 13 6
abbrev Mo:=b z1 z1
abbrev Mp:=my 6 8 2
abbrev Mq:=c bD j1
abbrev fC:=y Mq bF
abbrev c9:=n e8 aE
abbrev aW:=e aU c9
abbrev dA:=e aU aW
abbrev Mr:=i dA dA
abbrev dB:=my 5 13 8
abbrev bH:=d c9 c9
abbrev d6:=v aU bH
abbrev Ms:=a d6 d6
abbrev fD:=l aW Ms
abbrev Mt:=b dB fD
abbrev Mu:=my 4 5 1
abbrev z2:=mz 5 5 5
abbrev j5:=b z2 (X 0 0 0 (V z2) z2)
abbrev aZ:=n aC bC
abbrev cI:=c j1 d3
abbrev Mv:=my 2 4 1
abbrev j6:=u cI (c Mv Mv)
abbrev Mw:=n fA j6
abbrev g8:=mr 2 7
abbrev a5:=a aE zS
abbrev fE:=d a5 a5
abbrev z3:=my 5 7 4
abbrev cJ:=mz 4 4 1
abbrev d7:=b cJ cJ
abbrev j7:=X 12 0 0 (V cJ) d7
abbrev p4:=u j7 j7
abbrev z4:=n cJ p4
abbrev a0:=mz 2 9 1
abbrev fF:=a zS c9
abbrev j8:=d fF fF
abbrev z5:=e a0 (d fF j8)
abbrev Mx:=n z4 (b z5 z5)
lemma pKO:M 3 2 1 0 0 0 3 1 7 0 0:=R rfl
lemma pKP:M 3 2 1 0 0 0 3 1 7 0 1:=R rfl
lemma pKQ:M 2 1 2 0 0 2 0 1 10 0 0:=Q rfl
lemma pKR:M 2 1 2 0 0 2 0 1 10 1 0:=Q rfl
lemma pKS:M 3 2 1 0 0 0 3 1 12 0 0:=R rfl
lemma pKT:M 3 2 1 0 0 0 3 1 12 0 1:=R rfl
abbrev z6:=e (my 2 8 7) bQ
abbrev a6:=my 2 6 3
abbrev cK:=i aH aH
abbrev fG:=e a6 cK
abbrev z7:=i fG fG
abbrev My:=my 8 12 7
abbrev dC:=my 2 14 7
abbrev aO:=mz 2 7 1
abbrev aX:=d a5 fE
abbrev cL:=v aO aX
abbrev Mz:=e dC (i cL cL)
abbrev cM:=my 2 12 6
abbrev p5:=a cK cK
abbrev MA:=e cM p5
abbrev z8:=c a6 a6
abbrev MB:=my 2 3 0
abbrev bI:=a aE (c MB MB)
abbrev fH:=a z8 bI
abbrev z9:=d fH fH
abbrev Aa:=b MA z9
abbrev j9:=mz 2 6 1
abbrev bR:=c j9 a6
abbrev bJ:=c bR bI
abbrev fI:=mr 2 8
abbrev MC:=my 3 8 4
abbrev MD:=b MC MC
abbrev ME:=g bJ (e fI MD)
abbrev MF:=my 4 14 7
abbrev MG:=g Aa (c ME (b MF MF))
abbrev bS:=a z8 a5
abbrev g9:=d bS bS
abbrev bT:=d bS g9
abbrev MH:=my 6 13 5
abbrev Ab:=b MH MH
abbrev MI:=a bT Ab
abbrev hA:=my 2 6 4
abbrev hB:=Z 2 0 0 (U (V (U cH))) (V (U cH))
abbrev Ac:=Z 1 0 0 (U (V hB)) cI
abbrev kA:=c hA Ac
abbrev MJ:=e hA kA
abbrev MK:=a MJ MJ
abbrev hC:=mz 2 6 2
abbrev aP:=i c9 bH
abbrev hD:=e hC aP
abbrev fJ:=mz 6 6 3
abbrev hE:=b fJ fJ
abbrev Ad:=i hD hE
abbrev ML:=i Ad Ad
abbrev MM:=b ML ML
abbrev MN:=my 2 6 1
abbrev MO:=c MN MN
abbrev Ae:=mz 3 6 1
abbrev Af:=my 3 6 2
abbrev kB:=b Ae Af
abbrev MP:=e MO kB
abbrev kC:=c j2 j2
abbrev MQ:=my 9 14 5
abbrev MR:=mz 7 14 3
abbrev b4:=a aG aG
abbrev aA:=l aE b4
abbrev Ag:=mz 4 14 1
abbrev p6:=mz 2 12 1
abbrev p7:=c p6 cM
abbrev dD:=c bD d3
abbrev p8:=mz 2 8 1
abbrev cN:=my 2 8 4
abbrev p9:=c p8 cN
abbrev MS:=T 1 p7 (a (Z 0 0 1 (V hB) (U dD)) p9)
abbrev kD:=d g9 g9
abbrev kE:=d bS kD
abbrev MT:=my 10 13 4
abbrev MU:=d (t MS MS) (a kE (b MT MT))
abbrev pKV:=I 7 (J 4 (I 4 (f (f (f (f (r (r (f pJX (f pJY (f pJZ (f pJ0 (f pJ1 pJ2))))) (h pJ3 (N aG))) (f (r (f (h pJ4 (N aH)) (N (U (V (U d2))))) (h pJ5 (N pX))) (N (V (U zR))))) pJ6) pJ7) (r (h pJ8 (N (V pY))) (N (V (U (b e7 e7)))))) (h pJ9 (N (b Mg Mg)))) (J 2 (r (r (K 1 (f (f (K 1 (h (f pKA pKB) (f pKC pKD)) (N (U (V (U bD))))) (N (U (V jY)))) (N (U jZ))) (N (U Mi))) (N (U (my 4 26 22)))) (N (U (a Mm Mm)))) (N (g Mn Mn)))) (K 2 (K 1 (h (f (J 1 (h pKH (N (V j4))) (J 1 (h pKI (N d5)) (J 1 pKJ (J 1 pKK (J 1 pKL (f (K 1 (h pKM (N aN)) (N (V (U zU)))) (N (V (U cH))))))))) (N (V (U (my 2 13 12))))) (N (V (U (c z1 (b Mo Mo)))))) (N (V (b (F 1 (b Mp Mp) (e fC Mr)) (e dB (e dB (c dB (b dB (b dB Mt))))))))) (N (v (F 1 (v (v d4 (b Mu Mu)) (u j5 j5)) (O 1 (i aZ Mw) (b (e g8 fE) (b z3 (b z3 z3))))) (c Mx Mx))))) (K 4 (K 3 (r (f (r (r (h (f pKO pKP) (h (r pKQ pKR) (f pKS pKT))) (N (U (V (U z6))))) (N (U (V (U z7))))) (N (V (U (b My My))))) (N (V (U (b Mz Mz))))) (N (V (U (s (s MG MG) (e (g MA ME) (b MI MI))))))) (N (V (B 4 (i (n MK MM) (b (i (a MP (i kC kC)) (b MQ MQ)) (d (b MR MR) (d aA (b Ag Ag))))) (B 2 MU MU)))))
lemma pKW:M 2 2 1 0 0 0 2 1 15 0 0:=R rfl
lemma pKX:M 2 2 1 0 0 0 2 1 15 0 1:=R rfl
lemma pKY:M 2 2 1 0 0 0 2 1 17 0 0:=R rfl
lemma pKZ:M 2 2 1 0 0 0 2 1 17 0 1:=R rfl
lemma pK0:M 3 1 2 0 0 3 0 1 19 0 0:=Q rfl
lemma pK1:M 3 1 2 0 0 3 0 1 19 1 0:=Q rfl
lemma pK2:M 2 2 1 0 0 0 2 1 22 0 0:=R rfl
lemma pK3:M 2 2 1 0 0 0 2 1 22 0 1:=R rfl
lemma pK4:M 2 1 2 0 0 2 0 1 24 0 0:=Q rfl
lemma pK5:M 2 1 2 0 0 2 0 1 24 1 0:=Q rfl
lemma pK6:M 2 2 1 0 0 0 2 1 26 0 0:=R rfl
lemma pK7:M 2 2 1 0 0 0 2 1 26 0 1:=R rfl
lemma pK8:M 2 1 2 0 0 2 0 1 28 0 0:=Q rfl
lemma pK9:M 2 1 2 0 0 2 0 1 28 1 0:=Q rfl
abbrev Ah:=mz 4 7 2
abbrev fK:=b Ah Ah
abbrev MV:=v bD jY
abbrev MW:=mz 4 4 4
abbrev MX:=X 0 0 0 MW (V MW)
abbrev Ai:=a MV MX
abbrev bU:=b (mz 3 7 3) e7
abbrev aD:=a bC bC
abbrev MY:=a bU aD
abbrev MZ:=mz 4 5 1
abbrev hF:=b MZ MZ
abbrev Aj:=c fI cN
abbrev M0:=n j1 (b j4 j4)
abbrev M1:=mz 3 4 3
abbrev Ak:=my 3 4 4
abbrev fL:=b M1 Ak
abbrev M2:=c fL fL
abbrev qA:=my 3 4 3
abbrev aQ:=n aC aH
abbrev kF:=b qA aQ
abbrev qB:=u (c qA kF) M2
abbrev M3:=n M2 qB
abbrev M4:=a (c M0 M0) M3
abbrev Al:=e a0 j8
abbrev cO:=e a0 fF
abbrev M5:=e a0 (d cO cO)
abbrev M6:=l Al (i cO M5)
abbrev M7:=mz 9 15 6
abbrev hG:=mz 3 15 1
abbrev fM:=b hG hG
abbrev cP:=c hG fM
abbrev M8:=c cP cP
abbrev qC:=mz 7 7 1
abbrev kG:=b qC qC
abbrev Am:=b qC kG
abbrev kH:=mz 13 13 5
abbrev hH:=b kH kH
abbrev kI:=b kH hH
abbrev M9:=my 5 13 1
abbrev dE:=u bE bE
abbrev fN:=a dE dE
abbrev Na:=my 7 8 4
abbrev Nb:=my 3 13 9
abbrev kJ:=my 3 5 5
abbrev kK:=b (mz 3 5 3) kJ
abbrev cQ:=a kK aD
abbrev An:=my 9 13 4
abbrev qD:=e bD bF
abbrev Ao:=l qD b3
abbrev hI:=b (my 4 8 8) (mz 4 8 4)
abbrev Ap:=mz 4 8 3
abbrev Nc:=b Ap Ap
abbrev qE:=c Nc Nc
abbrev Nd:=y z4 qE
abbrev Nf:=c (a Ao hI) Nd
abbrev cR:=my 3 5 2
abbrev aY:=mz 3 3 3
abbrev qF:=X 0 0 0 (V aY) aY
abbrev bV:=b aY qF
abbrev bW:=v aH bV
abbrev fO:=e cR bW
abbrev qG:=c pX pX
abbrev Aq:=Z 4 0 0 (U (V (U pW))) (V qG)
abbrev Ng:=u fO Aq
abbrev cS:=b (my 4 7 7) (mz 4 7 4)
abbrev Nh:=my 5 10 2
abbrev Ar:=mz 5 5 1
abbrev Ni:=b Ar (b Ar Ar)
abbrev qH:=my 3 9 8
abbrev qI:=b cR cR
abbrev qJ:=c cR qI
abbrev kL:=my 3 6 4
abbrev Nj:=b kL kL
abbrev Nk:=b hD hD
abbrev As:=n (c cK Nj) Nk
abbrev hJ:=mz 7 7 4
abbrev qK:=b hJ hJ
abbrev Nl:=b hJ qK
abbrev Nm:=v cL (c hJ (b Nl Nl))
abbrev Nn:=c (d Nf (l Ng (e (l jY cS) (b Nh (a Ni Ni))))) (c (i (c (e qH (l bW (i qJ qJ))) As) (c As As)) (n (my 7 9 4) (i Nm Nm)))
lemma pLI:M 2 2 1 0 0 0 2 1 30 0 0:=R rfl
lemma pLJ:M 2 2 1 0 0 0 2 1 30 0 1:=R rfl
lemma pLK:M 2 2 1 0 0 0 2 1 32 0 0:=R rfl
lemma pLL:M 2 2 1 0 0 0 2 1 32 0 1:=R rfl
lemma pLM:M 3 1 2 0 0 3 0 1 34 0 0:=Q rfl
lemma pLN:M 3 1 2 0 0 3 0 1 34 1 0:=Q rfl
lemma pLO:M 3 2 1 0 0 0 3 1 37 0 0:=R rfl
lemma pLP:M 3 2 1 0 0 0 3 1 37 0 1:=R rfl
lemma pLQ:M 2 2 1 0 0 0 2 1 40 0 0:=R rfl
lemma pLR:M 2 2 1 0 0 0 2 1 40 0 1:=R rfl
lemma pLS:M 3 1 2 0 0 3 0 1 42 0 0:=Q rfl
lemma pLT:M 3 1 2 0 0 3 0 1 42 1 0:=Q rfl
lemma pLU:M 2 2 1 0 0 0 2 1 45 0 0:=R rfl
lemma pLV:M 2 2 1 0 0 0 2 1 45 0 1:=R rfl
lemma pLW:M 2 1 2 0 0 2 0 1 47 0 0:=Q rfl
lemma pLX:M 2 1 2 0 0 2 0 1 47 1 0:=Q rfl
lemma pLY:M 2 2 1 0 0 0 2 1 49 0 0:=R rfl
lemma pLZ:M 2 2 1 0 0 0 2 1 49 0 1:=R rfl
lemma pL0:M 2 1 2 0 0 2 0 1 51 0 0:=Q rfl
lemma pL1:M 2 1 2 0 0 2 0 1 51 1 0:=Q rfl
lemma pL2:M 3 2 1 0 0 0 3 1 53 0 0:=R rfl
lemma pL3:M 3 2 1 0 0 0 3 1 53 0 1:=R rfl
lemma pL4:M 2 2 1 0 0 0 2 1 56 0 0:=R rfl
lemma pL5:M 2 2 1 0 0 0 2 1 56 0 1:=R rfl
lemma pL6:M 3 1 2 0 0 3 0 1 58 0 0:=Q rfl
lemma pL7:M 3 1 2 0 0 3 0 1 58 1 0:=Q rfl
abbrev a7:=c p8 p8
abbrev aM:=y pZ a7
abbrev No:=c fI p8
abbrev qL:=y No a7
abbrev Np:=g aM qL
abbrev qM:=n cI d7
abbrev Nq:=c p1 p1
abbrev Nr:=v qM (u Nq Nq)
abbrev At:=mz 3 17 2
abbrev Ns:=b At At
abbrev Nt:=c Ns Ns
abbrev dF:=mz 3 3 1
abbrev a8:=Z 6 0 0 (U (V (U dF))) bV
abbrev Au:=i a8 a8
abbrev Av:=c qM qM
abbrev Aw:=u Au Av
abbrev Nu:=mz 7 9 7
abbrev Nv:=my 7 9 9
abbrev kM:=b Nu Nv
abbrev kN:=b Nu kM
abbrev Nw:=a kN kN
abbrev kO:=mz 4 6 3
abbrev d8:=y bG bG
abbrev Nx:=d d8 d8
abbrev kP:=b kO Nx
abbrev dG:=n aC bQ
abbrev kQ:=mz 3 9 2
abbrev Ax:=b kQ kQ
abbrev kR:=c dG Ax
abbrev Ny:=a kP kR
abbrev hK:=mz 3 9 1
abbrev hL:=b hK hK
abbrev dH:=c hK hL
abbrev Nz:=d dH dH
abbrev dI:=my 3 9 3
abbrev NA:=b dI dI
abbrev qN:=c dI NA
abbrev NB:=e hK qN
abbrev NC:=i dH (e hL NB)
abbrev Ay:=l Nz NC
abbrev bK:=mr 2 3
abbrev Az:=e bK bG
abbrev b5:=n aC aQ
abbrev kS:=a Az b5
abbrev kT:=a kS aD
abbrev AA:=mz 3 16 2
abbrev AB:=b AA AA
abbrev qO:=c hL hL
abbrev ND:=d qO qO
abbrev NE:=i ND ND
abbrev NF:=g (d Ny Ay) (d (c kT AB) NE)
abbrev AC:=mz 7 15 3
abbrev NG:=b AC AC
abbrev kU:=mr 2 5
abbrev AD:=c kU aU
abbrev AE:=l AD aP
abbrev kV:=b (mz 5 8 5) (my 5 8 8)
abbrev fP:=y e8 bG
abbrev AF:=d fP fP
abbrev NH:=i AF AF
abbrev NI:=a NH NH
abbrev d9:=c aD aD
abbrev NJ:=a p2 d9
abbrev aF:=a aD aD
abbrev cT:=l aE aF
abbrev NK:=c cT cT
abbrev NL:=a NJ NK
abbrev aR:=c j9 j9
abbrev kW:=Z 2 0 0 (U (V (U cH))) aR
abbrev NM:=d kW kW
abbrev qP:=a (a NM NM) (b (my 4 17 17) (mz 4 17 4))
abbrev NN:=d qP qP
abbrev NO:=E 2 (g (b AC (b NG NG)) (c (B 1 (mz 5 16 4) (a AE kV)) (b NI NI))) (b (t NL NL) (b NN NN))
abbrev NP:=m NO NO
abbrev dJ:=i bV bV
abbrev qQ:=c e6 aV
abbrev hM:=a dJ qQ
abbrev qR:=mz 5 5 2
abbrev AG:=l (b aN aN) aE
abbrev NQ:=X 6 0 0 (V dF) dF
abbrev kX:=n bE NQ
abbrev bL:=b qR (v AG kX)
abbrev NR:=b qR qR
abbrev qS:=b qR NR
abbrev fQ:=i aZ aZ
abbrev AH:=v a6 fQ
abbrev eA:=c aG aG
abbrev kY:=e aG eA
abbrev fR:=a bV bV
abbrev hN:=d fR fR
abbrev qT:=b kY hN
abbrev NS:=v AH qT
abbrev AI:=v (c hM hM) (v (c (my 5 12 11) (a (Z 15 0 0 (U (V (U bL))) (V (U qS))) (u qS qS))) (i NS NS))
abbrev AJ:=my 2 6 6
abbrev fS:=e AJ aP
abbrev AK:=a fS fS
abbrev cU:=mr 2 6
abbrev AL:=c cU a6
abbrev AM:=s hA AL
abbrev NT:=mz 6 7 2
abbrev qU:=mz 6 14 3
abbrev kZ:=b qU qU
abbrev NU:=g (b AK AK) (b (a (i AM (i jY jY)) (b NT NT)) kZ)
abbrev AN:=mz 6 6 2
abbrev AO:=b AN AN
abbrev AP:=c g8 aO
abbrev a1:=e aO a5
abbrev b6:=e aO a1
abbrev NV:=mz 6 13 2
abbrev NW:=b NV NV
abbrev NX:=i qT qT
abbrev hO:=my 6 14 7
abbrev b7:=mz 6 7 3
abbrev hP:=b b7 b7
abbrev qV:=b hP hP
abbrev NY:=b b7 qV
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma pME:M 1 6 26 0 78 0 1 1 0 0 26:=P rfl
abbrev eB:=c bK aC
abbrev qW:=F 1 eB eB
abbrev eC:=a aH aH
abbrev a2:=n aC eC
abbrev NZ:=a (G 2 aE qW) a2
abbrev AQ:=mz 3 6 3
abbrev k0:=my 3 6 6
abbrev bM:=b AQ k0
abbrev AR:=n bK aG
abbrev k1:=g bM AR
abbrev N0:=my 3 26 7
abbrev qX:=d (g NZ k1) (b N0 N0)
abbrev k2:=mz 6 26 3
abbrev qY:=b k2 k2
abbrev k3:=b qY qY
abbrev k4:=my 6 26 13
abbrev N1:=b k2 k4
abbrev b8:=mz 6 13 3
abbrev dK:=b b8 b8
abbrev hQ:=b b8 dK
abbrev qZ:=a hQ hQ
abbrev N2:=c qZ qZ
abbrev q0:=my 3 26 21
abbrev q1:=s bK bK
abbrev fT:=n bK aZ
abbrev AS:=a fT bU
abbrev AT:=g (k bM (l q1 aZ)) AS
abbrev b9:=a b5 aD
abbrev q2:=my 3 13 13
abbrev aL:=b (mz 3 13 3) q2
abbrev q3:=a b9 aL
abbrev dL:=n aC b4
abbrev q4:=d dL dL
abbrev q5:=b q4 q4
abbrev AU:=e (my 4 26 25) (a q5 q5)
abbrev N3:=d (c (o (b q0 q0) (o q0 (c AT q3))) AU) (c AU AU)
abbrev N4:=e b8 (c hQ hQ)
abbrev N5:=a N4 N4
abbrev N6:=b qX N1
abbrev N7:=m N5 (c N6 k3)
abbrev eD:=mz 6 15 3
abbrev fU:=b eD eD
abbrev N8:=c cN cN
abbrev bX:=a a5 N8
abbrev hR:=d bX bX
abbrev q6:=d bX hR
abbrev AV:=b eD q6
abbrev AW:=b b7 aX
abbrev q7:=my 6 8 4
abbrev fV:=E 2 bK q1
abbrev eE:=H 3 aC fV
abbrev AX:=b d5 d5
abbrev AY:=i eE AX
abbrev N9:=i AY bJ
abbrev hS:=b eD fU
abbrev k5:=c hS hS
abbrev Oa:=my 7 26 23
abbrev fW:=e aO b6
abbrev q8:=d a1 a1
abbrev q9:=v aO q8
abbrev Ob:=l fW q9
abbrev rA:=b (mz 7 14 7) (my 7 14 14)
abbrev Oc:=b Oa (a Ob rA)
abbrev hT:=c b4 b4
abbrev fX:=a eE aQ
abbrev rB:=p (my 3 8 6) fX
abbrev Od:=d rB d9
abbrev k6:=c aV aV
abbrev Oe:=i k6 k6
abbrev Of:=i Od Oe
abbrev AZ:=c fB fB
abbrev rC:=a Av AZ
abbrev A0:=my 3 4 1
abbrev k7:=b A0 A0
abbrev A1:=u k7 k7
abbrev A2:=u (c aQ aQ) A1
abbrev Og:=a A2 AZ
abbrev Oh:=p (i (m (c fU (b eD AV)) (c (j AW (p q7 N9)) (b fU fU))) (e eD (d k5 k5))) (m (b Oa (b Oc Oc)) (b (j (d hT hT) Of) (a (d rC rC) (d Og Og))))
abbrev k8:=mz 13 15 12
abbrev cA:=b (mz 3 15 3) (my 3 15 15)
abbrev aS:=mz 2 15 1
abbrev dM:=c aS aS
abbrev dN:=e aS bX
abbrev hU:=e aS dN
abbrev rD:=e aS hU
abbrev k9:=e aS rD
abbrev lA:=e aS k9
abbrev A3:=e aS lA
abbrev A4:=d cA (d dM A3)
abbrev eF:=b k8 A4
abbrev Oi:=b eF eF
abbrev Oj:=my 5 15 15
abbrev Ok:=mz 5 15 5
abbrev rE:=b Ok Oj
abbrev hV:=my 3 15 5
abbrev Ol:=c hV (b hV hV)
abbrev Om:=d cP (e hG (e hG Ol))
abbrev lB:=d (b Oj rE) Om
abbrev rF:=my 4 6 3
abbrev On:=L 1 dD dD
abbrev A5:=H 2 dD On
abbrev lC:=mz 4 6 2
abbrev hW:=b lC lC
abbrev aK:=b (mz 3 8 3) (my 3 8 8)
abbrev Oo:=c aK aK
abbrev Op:=c Oo Oo
abbrev fY:=my 3 7 5
abbrev hX:=Y 3 0 0 d8 (U bR)
abbrev dO:=e AJ aG
abbrev rG:=a hX dO
abbrev Oq:=b (mz 5 12 5) (my 5 12 12)
abbrev Os:=d (a (v (p rF A5) (c hW hW)) Op) (n (c fY (b fY a2)) (e rG (b Oq Oq)))
abbrev Ot:=p Oi (p lB Os)
abbrev Ou:=p Oi (p eF Os)
abbrev rH:=Z 1 0 1 (V (U cH)) (U zV)
abbrev A6:=a rH bG
abbrev a9:=c aO aO
abbrev rI:=a A6 a9
abbrev Ov:=my 6 13 6
abbrev rJ:=b Ov Ov
abbrev Ow:=d rI rJ
abbrev rK:=F 1 Ow Ow
abbrev Ox:=c kX kX
abbrev Oy:=a Ox (c fN fN)
abbrev Oz:=d Oy Oy
abbrev OA:=mz 6 8 4
abbrev OB:=b OA OA
abbrev A7:=i fE fE
abbrev OC:=i OB A7
abbrev OD:=i OC OC
abbrev OE:=b OD OD
abbrev OF:=c (b rK (i Oz Oz)) (b OE OE)
abbrev eG:=e a6 aR
abbrev rL:=i b5 b5
abbrev rM:=i eG rL
abbrev A8:=my 2 14 9
abbrev OG:=y AL p9
abbrev OH:=s A8 OG
abbrev OI:=E 1 A8 OH
abbrev OJ:=my 8 26 11
abbrev OK:=b OJ OJ
abbrev OL:=a a1 a1
abbrev OM:=a MK (e dC OL)
abbrev ON:=c OM OM
abbrev OO:=d ON ON
abbrev A9:=my 7 26 11
abbrev Ba:=b A9 A9
abbrev OP:=b Ba Ba
abbrev OQ:=c OP OP
lemma pMQ:M 2 2 1 0 0 0 2 1 61 0 0:=R rfl
lemma pMR:M 2 2 1 0 0 0 2 1 61 0 1:=R rfl
lemma pMS:M 2 2 1 0 0 0 2 1 63 0 0:=R rfl
lemma pMT:M 2 2 1 0 0 0 2 1 63 0 1:=R rfl
lemma pMU:M 2 1 2 0 0 2 0 1 65 0 0:=Q rfl
lemma pMV:M 2 1 2 0 0 2 0 1 65 1 0:=Q rfl
lemma pMW:M 3 2 1 0 0 0 3 1 67 0 0:=R rfl
lemma pMX:M 3 2 1 0 0 0 3 1 67 0 1:=R rfl
lemma pMY:M 2 2 1 0 0 0 2 1 70 0 0:=R rfl
lemma pMZ:M 2 2 1 0 0 0 2 1 70 0 1:=R rfl
lemma pM0:M 2 2 1 0 0 0 2 1 72 0 0:=R rfl
lemma pM1:M 2 2 1 0 0 0 2 1 72 0 1:=R rfl
lemma pM2:M 2 1 2 0 0 2 0 1 74 0 0:=Q rfl
lemma pM3:M 2 1 2 0 0 2 0 1 74 1 0:=Q rfl
lemma pM4:M 2 2 1 0 0 0 2 1 76 0 0:=R rfl
lemma pM5:M 2 2 1 0 0 0 2 1 76 0 1:=R rfl
lemma pM6:M 2 1 2 0 0 2 0 1 78 0 0:=Q rfl
lemma pM7:M 2 1 2 0 0 2 0 1 78 1 0:=Q rfl
lemma pM8:M 3 2 1 0 0 0 3 1 80 0 0:=R rfl
lemma pM9:M 3 2 1 0 0 0 3 1 80 0 1:=R rfl
lemma pNA:M 3 2 1 0 0 0 3 1 83 0 0:=R rfl
lemma pNB:M 3 2 1 0 0 0 3 1 83 0 1:=R rfl
lemma pNC:M 3 1 2 0 0 3 0 1 86 0 0:=Q rfl
lemma pND:M 3 1 2 0 0 3 0 1 86 1 0:=Q rfl
lemma pNE:M 3 2 1 0 0 0 3 1 89 0 0:=R rfl
lemma pNF:M 3 2 1 0 0 0 3 1 89 0 1:=R rfl
lemma pNG:M 2 2 1 0 0 0 2 1 92 0 0:=R rfl
lemma pNH:M 2 2 1 0 0 0 2 1 92 0 1:=R rfl
lemma pNI:M 2 1 2 0 0 2 0 1 94 0 0:=Q rfl
lemma pNJ:M 2 1 2 0 0 2 0 1 94 1 0:=Q rfl
lemma pNK:M 3 2 1 0 0 0 3 1 96 0 0:=R rfl
lemma pNL:M 3 2 1 0 0 0 3 1 96 0 1:=R rfl
lemma pNM:M 3 2 1 0 0 0 3 1 99 0 0:=R rfl
lemma pNN:M 3 2 1 0 0 0 3 1 99 0 1:=R rfl
lemma pNO:M 2 2 1 0 0 0 2 1 102 0 0:=R rfl
lemma pNP:M 2 2 1 0 0 0 2 1 102 0 1:=R rfl
lemma pNQ:M 3 1 2 0 0 3 0 1 104 0 0:=Q rfl
lemma pNR:M 3 1 2 0 0 3 0 1 104 1 0:=Q rfl
lemma pNS:M 2 2 1 0 0 0 2 1 107 0 0:=R rfl
lemma pNT:M 2 2 1 0 0 0 2 1 107 0 1:=R rfl
lemma pNU:M 2 1 2 0 0 2 0 1 109 0 0:=Q rfl
lemma pNV:M 2 1 2 0 0 2 0 1 109 1 0:=Q rfl
lemma pNW:M 3 2 1 0 0 0 3 1 111 0 0:=R rfl
lemma pNX:M 3 2 1 0 0 0 3 1 111 0 1:=R rfl
lemma pNY:M 3 2 1 0 0 0 3 1 114 0 0:=R rfl
lemma pNZ:M 3 2 1 0 0 0 3 1 114 0 1:=R rfl
lemma pN0:M 2 2 1 0 0 0 2 1 117 0 0:=R rfl
lemma pN1:M 2 2 1 0 0 0 2 1 117 0 1:=R rfl
lemma pN2:M 2 2 1 0 0 0 2 1 119 0 0:=R rfl
lemma pN3:M 2 2 1 0 0 0 2 1 119 0 1:=R rfl
lemma pN4:M 2 1 2 0 0 2 0 1 121 0 0:=Q rfl
lemma pN5:M 2 1 2 0 0 2 0 1 121 1 0:=Q rfl
abbrev Bb:=Z 2 0 0 (U (V (U cH))) bG
abbrev OR:=a Bb Bb
abbrev fZ:=a OR OR
abbrev rN:=a aM fZ
abbrev OS:=c rN rN
abbrev hY:=l aE kK
abbrev aI:=a hY aD
abbrev hZ:=mz 3 15 2
abbrev lD:=b hZ hZ
abbrev f0:=c aI lD
abbrev cV:=my 3 6 3
abbrev lE:=b cV cV
abbrev OT:=e cU lE
abbrev cB:=i aQ aQ
abbrev h0:=mz 2 4 2
abbrev Bc:=n h0 bH
abbrev OU:=i Bc Bc
abbrev OV:=g (c f0 f0) (a (b (i OT cB) OB) (b OU OU))
abbrev h1:=j aH eE
abbrev OW:=a h1 aD
abbrev Bd:=a OW aF
abbrev lF:=n aC aD
abbrev a3:=l aE aD
abbrev OX:=a a3 a3
abbrev lG:=l aE OX
abbrev eH:=a lF lG
abbrev OY:=a Bd eH
abbrev h2:=a bG d8
abbrev bY:=a aR h2
abbrev Be:=mz 2 16 1
abbrev Bf:=c Be Be
abbrev lH:=a bY Bf
abbrev OZ:=c lH lH
abbrev lI:=a MY aF
abbrev O0:=d lI lI
abbrev O1:=b O0 O0
abbrev eI:=c cV aG
abbrev O2:=c eI eI
abbrev dP:=v bK aE
abbrev O3:=L 1 dP dP
abbrev h3:=H 2 dP O3
abbrev lJ:=c eG eG
abbrev O4:=v h3 lJ
abbrev O5:=G 3 O2 O4
abbrev f1:=b bT bT
abbrev rO:=c bT f1
abbrev Bg:=e b8 rO
abbrev rP:=b b8 f1
abbrev rQ:=b b8 bT
abbrev O6:=b b8 rQ
abbrev lK:=i cK cK
abbrev O7:=my 4 6 1
abbrev rR:=G 1 lK (i fT (b O7 O7))
abbrev Bh:=B 1 rR rR
abbrev rS:=my 15 26 13
abbrev O8:=b rS (b rS rS)
abbrev bN:=my 3 26 13
abbrev lL:=p q0 AT
abbrev O9:=o bN lL
abbrev lM:=mz 4 26 3
abbrev Pa:=my 2 13 3
abbrev h4:=a (a pY a5) (c Pa Pa)
abbrev Pb:=b lM (d h4 h4)
abbrev Pc:=e bN Pb
abbrev Pd:=e bN (e bN (e bN Pc))
abbrev rT:=w O8 (d (d O9 Pb) Pd)
abbrev lN:=b bN bN
abbrev Bi:=c lN lN
abbrev aB:=l aE (a b4 b4)
abbrev dQ:=c aB aB
abbrev rU:=y eB bF
abbrev lO:=T 1 aR rU
abbrev Pe:=D 2 (my 2 26 21) (g lO lO)
abbrev Bj:=F 2 O8 (q (d Bi Bi) (q dQ (D 2 lN Pe)))
abbrev Pf:=my 7 13 8
abbrev h5:=e aO fE
abbrev Pg:=i h5 h5
abbrev Bk:=l a1 Pg
abbrev Ph:=b Pf (b Pf Bk)
abbrev Pj:=my 4 26 11
abbrev rV:=b rF lC
abbrev rW:=a rV b6
abbrev Pk:=b rW rW
abbrev Pl:=e cN aK
abbrev Pm:=my 8 13 5
abbrev h6:=c fA cI
abbrev Bl:=i h6 h6
abbrev Pn:=i Bl Bl
abbrev lP:=i b6 b6
abbrev Po:=i (i (i (d No Pl) (i jZ jZ)) (b Pm Pm)) (d (a Pn Pn) (a lP lP))
abbrev Pp:=F 2 (t (a Ph Ph) (c (s Pj (B 1 Pj (g (a bJ bJ) OI))) (a Pk Pk))) (B 1 Po Po)
abbrev lQ:=my 5 26 11
abbrev Pq:=i b3 b3
abbrev Pr:=mz 5 13 1
abbrev Ps:=b Pr Pr
abbrev Pt:=a (l (i d4 qI) (e cN Pq)) Ps
abbrev Pu:=B 1 lQ Pt
abbrev Bm:=b lQ lQ
abbrev Bn:=b Bm Bm
abbrev Bo:=c Bn Bn
abbrev rX:=d Bo Bo
abbrev Pv:=a (i (d (s Pu Pu) Bo) rX) (i rX rX)
abbrev rY:=my 5 26 13
abbrev Bp:=b rY rY
abbrev Pw:=c lQ Bn
abbrev rZ:=my 16 26 15
abbrev Px:=F 4 (B 1 (m (e Pe Bi) (d O9 (b rY Bp))) (d (c Pt (b lQ Bm)) (d Pw Pw))) (b (B 4 rZ (F 2 rK rK)) rX)
abbrev lR:=my 3 13 6
abbrev Py:=c lR (b lR lR)
abbrev Pz:=c Py Py
abbrev Bq:=c Pz Pz
abbrev Br:=mz 2 14 1
abbrev r0:=c Br dC
abbrev cW:=y bG bF
abbrev r1:=v bR bJ
abbrev r2:=b qU hO
abbrev PA:=a bT rJ
abbrev Bs:=b PA PA
abbrev Bt:=c (b (o h4 (k (c (y (c cU j9) aR) p7) (D 2 r0 (k cW (T 2 bG (s bD bD)))))) (a (l rV (n bR r1)) r2)) Bs
abbrev PB:=d Bt (c Bs Bs)
abbrev Bu:=a fG bJ
abbrev Bv:=e fH Bu
abbrev eJ:=b aX aX
abbrev PC:=c aX eJ
abbrev Bw:=v b7 PC
abbrev PD:=d bT bT
abbrev r3:=i bS PD
abbrev PE:=mz 13 14 6
abbrev PF:=my 8 13 6
abbrev PG:=b PF PF
abbrev r4:=v d3 fL
abbrev PH:=v dD r4
abbrev Bx:=e aO fW
abbrev PI:=v aO Bx
abbrev f2:=n aO PI
abbrev By:=e kU c9
abbrev lS:=v aU dA
abbrev r5:=n aU aP
abbrev Bz:=n aU r5
abbrev r6:=T 0 bG fP
abbrev PJ:=c r6 r6
abbrev PK:=d PJ PJ
abbrev aT:=mz 2 13 1
abbrev dR:=e aT bT
abbrev h7:=e aT dR
abbrev PL:=F 2 (i h7 h7) rK
abbrev PM:=B 9 (A 6 (w (m (a rO Bq) Bt) PB) (w (d Bt (a (e (i hE fS) (c Bv (b Bv Bv))) (e hO (i Bw Bw)))) PB)) (B 2 (A 4 (w (i r3 (b PE PE)) (F 1 (F 2 PG (i (F 1 PH PH) f2)) (d (a (l By lS) Bz) (a PK PK)))) (F 2 PL PL)) Pv)
abbrev pN8:=K 42 (K 22 (K 11 (J 5 (J 3 (K 2 (r (h (h (h (h (f pMQ pMR) (h (f pMS pMT) (r pMU pMV))) (h (f pMW pMX) (h (f pMY pMZ) (h (f pM0 pM1) (r pM2 pM3))))) (h (h (f pM4 pM5) (h (r pM6 pM7) (f pM8 pM9))) (h (f pNA pNB) (h (r pNC pND) (f pNE pNF))))) (h (h (h (f pNG pNH) (h (r pNI pNJ) (f pNK pNL))) (h (f pNM pNN) (h (f pNO pNP) (r pNQ pNR)))) (h (h (f pNS pNT) (h (r pNU pNV) (f pNW pNX))) (h (f pNY pNZ) (h (f pN0 pN1) (h (f pN2 pN3) (r pN4 pN5))))))) (N (U (V (U (a OS OS)))))) (N (U (V (U (g OV OV)))))) (N (U (V (U (b (d OY (a OZ OZ)) (e (my 4 62 55) (a O1 O1)))))))) (N (U (V (U (k (a (i (c O5 f1) (e b8 Bg)) (v f1 (e bT (c rP rP)))) (k (n b8 (v bT (d rO rO))) (F 2 (c O6 O6) (D 2 f1 Bh))))))))) (N (U (V (U (B 6 (k rT Bj) (j Pp Pp))))))) (N (U (V (U (B 20 Pv (A 10 Px Px))))))) (N (U (V (D 21 PM PM))))
abbrev pN9:=I 85 (K 41 (I 19 (I 5 pKV (J 2 (f (f (f (J 2 (J 1 (h (h (f pKW pKX) (h (f pKY pKZ) (r pK0 pK1))) (h (h (f pK2 pK3) (r pK4 pK5)) (h (f pK6 pK7) (r pK8 pK9)))) (N (U (V (U (g fK Ai)))))) (N (U (V (U (q MY (k (l p0 hF) (s Aj Aj)))))))) (N (U (V (U (e M4 (b M6 (b M7 M7)))))))) (N (U (V (U (c (e (my 6 15 5) (c M8 M8)) (n (X 42 0 0 (V kG) (b kG kG)) (u Am (X 42 0 0 (V Am) Am))))))))) (N (U (V (u (b kI (b kH (d (b M9 M9) (i (d fN fN) (b Na Na))))) (b kI (b (i (c Nb (b Nb cQ)) (b An (b An An))) kI))))))) (N (U (F 1 Nn Nn))))) (J 9 (J 6 (K 2 (f (f (J 2 (h (h (h (f pLI pLJ) (h (f pLK pLL) (r pLM pLN))) (h (f pLO pLP) (h (f pLQ pLR) (r pLS pLT)))) (h (h (h (f pLU pLV) (r pLW pLX)) (h (f pLY pLZ) (r pL0 pL1))) (h (f pL2 pL3) (h (f pL4 pL5) (r pL6 pL7))))) (N (U (V (U (s Np Np)))))) (N (U (V (U (a (a Nr Nr) (c Nt Nt))))))) (N (U (V (a (n Aw (b kN kN)) (b Nw Nw)))))) (N (U (V (B 1 NF NF))))) (N (U (V NP)))) (N (U (V (B 6 (w (i AI AI) (t (s NU NU) (e (a (g AO (d AP b6)) NW) (a NX (c hO (a NY NY)))))) NP)))))) (I 17 (I 12 (J 6 (J 3 (h (h (I 3 pME (N qX)) (N k3)) (N (U (e N1 N2)))) (N (U N3))) (N (U (p N7 N3)))) (N (D 6 Oh Oh))) (N (U (V (L 5 (D 6 (w Ot Ot) (w Ou Ou)) (L 1 (L 2 OF OF) (b (b (d (g (i rM rM) (d OI (a jZ jZ))) OK) (d OO OO)) (d OQ OQ))))))))) pN8
lemma pOA:M 1 3 24 0 24 0 0 1 0 0 52:=P rfl
abbrev PN:=mz 3 24 2
lemma pOB:M 1 3 12 0 12 0 0 1 0 0 76:=P rfl
abbrev PO:=mz 3 12 2
lemma pOC:M 1 3 6 0 6 0 0 1 0 0 88:=P rfl
abbrev BA:=mz 3 6 2
abbrev lT:=b BA BA
lemma pOD:M 1 3 3 0 3 0 0 1 0 0 94:=P rfl
abbrev lU:=b d2 d2
lemma pOE:M 1 3 2 0 2 0 0 1 0 0 97:=P rfl
abbrev PP:=my 2 3 1
lemma pOF:M 3 3 1 0 1 0 4 1 0 0 99:=R rfl
lemma pOG:M 3 3 1 0 1 0 4 1 0 0 100:=R rfl
lemma pOH:M 3 3 1 0 1 0 4 1 0 0 101:=R rfl
lemma pOI:M 3 3 1 0 1 0 4 1 0 0 102:=R rfl
lemma pOJ:M 3 3 1 0 1 0 4 1 0 0 103:=R rfl
lemma pOK:M 3 3 1 0 0 1 4 1 0 0 104:=R rfl
abbrev lV:=mz 3 27 2
abbrev PQ:=b lV lV
abbrev r7:=a eC eC
abbrev cC:=a r7 aI
abbrev r8:=c PQ cC
abbrev h8:=i bW bW
abbrev BB:=n cR h8
abbrev PR:=a dH dH
abbrev BC:=my 3 30 10
abbrev lW:=a cP cP
abbrev cD:=n zU bE
abbrev lX:=s fA cD
abbrev r9:=u lX bC
abbrev h9:=b kZ kZ
abbrev PS:=a (l (L 1 r9 r9) qV) h9
abbrev PT:=mz 6 28 3
abbrev PU:=b PT PT
abbrev PV:=b PU PU
abbrev PW:=a (D 2 PS PS) (c PV PV)
abbrev sA:=mz 2 26 1
abbrev dS:=my 2 26 13
abbrev iA:=c sA dS
abbrev f3:=e aT bS
abbrev cX:=e aT f3
abbrev sB:=e aT cX
abbrev sC:=T 1 bG Mq
abbrev lY:=g aR sC
abbrev BD:=my 2 13 8
abbrev PX:=my 7 53 40
abbrev BE:=b (mz 7 8 7) (my 7 8 8)
abbrev PY:=l h5 BE
abbrev BF:=a PY PY
abbrev f4:=a fP a7
abbrev iB:=y a9 a9
abbrev cY:=a f4 iB
abbrev PZ:=e cY cC
abbrev pOO:=I 5 (I 4 (r (h (f (h pOA (N (b PN PN))) (f (h pOB (N (b PO PO))) (f (h pOC (N lT)) (f (h pOD (N lU)) (f (h pOE (N (V (c PP PP)))) (f pOF (f pOG (f pOH (f pOI (f pOJ pOK)))))))))) (N (U (a (a (n h6 kR) f0) r8)))) (N (U (a (l BB (e (my 3 18 6) (d PR PR))) (e BC (d lW lW)))))) (N (U PW))) (N (U (C 4 (b (g (d iA (a sB sB)) (a (d lY (e BD rW)) (d r0 (a fW fW)))) (b PX (b PX (a BF (e cY PZ))))) PW)))
abbrev lZ:=mz 5 5 4
abbrev P0:=b lZ lS
abbrev P1:=n cR P0
abbrev P2:=n cR P1
abbrev sD:=e (my 3 7 6) P2
abbrev BG:=c lE lE
abbrev cE:=i BG BG
abbrev f5:=a sD cE
abbrev sE:=c f5 f5
abbrev P3:=mz 6 6 4
abbrev P4:=i kF kF
abbrev P5:=a aE pY
abbrev P6:=e P5 (c h2 h2)
abbrev f6:=mz 6 9 3
abbrev l0:=b f6 f6
abbrev P7:=b l0 l0
abbrev BH:=mz 7 7 7
abbrev P8:=b BH (X 0 0 0 (V BH) BH)
abbrev P9:=X 0 0 0 (V P8) P8
abbrev Qa:=j r1 (i AY rV)
abbrev Qb:=l cI e9
abbrev Qc:=n aN aE
abbrev Qd:=Z 3 0 0 (V (Z 1 0 0 (U (V hB)) (V hB))) (V (U Qc))
abbrev BI:=mz 4 4 2
abbrev Qe:=u Qd (b BI BI)
abbrev l1:=a d8 aR
abbrev Qf:=a fS (e l1 rG)
abbrev Qg:=mz 6 18 3
abbrev Qh:=b Qg Qg
abbrev Qi:=a (c Qb (i Qe Qe)) (b Qf Qh)
abbrev BJ:=mz 3 13 1
abbrev l2:=b BJ BJ
abbrev l3:=y rU a9
abbrev Qj:=g l2 (E 1 A8 l3)
abbrev Qk:=my 2 4 4
abbrev BK:=n Qk bH
abbrev f7:=b fJ (i Ac BK)
abbrev Ql:=c cE cE
abbrev sF:=a cE cE
abbrev Qm:=e (t Qj Qj) (a (n f7 Ql) (c sF sF))
abbrev Qn:=k (c Qi Qi) Qm
abbrev BL:=l b6 kM
abbrev sG:=n aU lS
abbrev BM:=n aU sG
abbrev eK:=mr 4 4
abbrev sH:=e hC aG
abbrev l4:=c sH sH
abbrev sI:=n eK l4
abbrev Qo:=b f6 P6
abbrev Qp:=n (c BK BK) (b f6 Qo)
abbrev BN:=c Qp Qp
abbrev Qq:=a (i (B 2 BL (G 2 (b BM BM) (F 1 sI sI))) BN) (i BN BN)
abbrev l5:=mz 3 7 2
abbrev BO:=b l5 l5
abbrev eL:=c l5 BO
abbrev BP:=b dF dF
abbrev eM:=u BP BP
abbrev sJ:=y a8 eM
abbrev f8:=T 0 eL sJ
abbrev BQ:=mz 6 15 5
abbrev BR:=d aM (d aM aM)
abbrev BS:=d f8 (b BQ BR)
abbrev Qr:=l BS (i BS BS)
abbrev iC:=my 3 27 10
abbrev Qs:=a bW dH
abbrev Qt:=a (j dJ (n fV bW)) Qs
abbrev Qu:=o iC Qt
abbrev BT:=X 3 0 0 d2 (V d2)
abbrev Qv:=mz 3 16 1
abbrev Qw:=Z 2 0 0 (U (V (U cH))) g7
abbrev Qx:=a Qw Qw
abbrev Qy:=a Qx dM
abbrev Qz:=d Qy Qy
abbrev BU:=d Qz Qz
abbrev QA:=b (my 8 27 26) BU
abbrev sK:=u lU lU
abbrev l6:=a qQ (a sK sK)
abbrev eN:=a MO P5
abbrev QB:=d eN (d eN eN)
abbrev QC:=b BQ QB
abbrev QD:=d l6 QC
abbrev BV:=a h1 a2
abbrev QE:=j cQ BV
abbrev l7:=y bV bV
abbrev l8:=a l7 eL
abbrev QF:=a eL eL
abbrev sL:=a l8 QF
abbrev iD:=c lT eC
abbrev BW:=a iD iD
abbrev QG:=a BW Ny
abbrev QH:=F 6 (q Qq Qq) (p (w Qr (d (d Qu (e iC (c iC (a (a BT Mk) (b Qv Qv))))) QA)) (w (l (d l6 QD) (i QC QD)) (d (e QE (d sL sL)) (d QG QG))))
abbrev QI:=my 7 26 21
abbrev QJ:=my 7 13 13
abbrev QK:=b (mz 7 13 7) QJ
abbrev l9:=a Bk QK
abbrev QL:=b QI l9
abbrev eO:=n bK aH
abbrev QM:=a eO aD
abbrev sM:=my 2 6 5
abbrev BX:=a bE bE
abbrev eP:=c sM BX
abbrev dT:=v eP eA
abbrev BY:=a dT dT
abbrev dU:=c aA aA
abbrev eQ:=d dU dU
abbrev BZ:=a (e QM BY) eQ
abbrev B0:=t QL BZ
abbrev bO:=e aA dU
abbrev QN:=mz 9 13 9
abbrev QO:=my 9 13 13
abbrev B1:=b QN QO
abbrev QP:=t BZ BZ
abbrev sN:=c eH eH
abbrev B2:=e (g fM (E 1 (my 2 16 10) (y fC a7))) sN
abbrev f9:=my 3 14 7
abbrev B3:=e f9 eQ
abbrev QQ:=e lG (c lG lG)
abbrev QR:=e lG (d QQ QQ)
abbrev QS:=l B3 QR
abbrev cZ:=a aA aA
abbrev aJ:=l aE cZ
abbrev B4:=b (mz 3 9 3) (my 3 9 9)
abbrev iE:=a eC B4
abbrev iF:=a iE aF
abbrev QT:=a aJ iF
abbrev bZ:=a aF aF
abbrev c0:=a aJ bZ
abbrev QU:=a QT c0
abbrev B5:=a (a aA aI) bZ
abbrev sO:=c B5 B5
abbrev sP:=L 3 aH fV
abbrev iG:=O 3 bC sP
abbrev sQ:=H 3 AX iG
abbrev gA:=c aF aF
abbrev B6:=a (a sQ d9) gA
abbrev mA:=a b9 cT
abbrev QV:=a B6 (c mA mA)
abbrev QW:=j sO QV
abbrev gB:=n aC b5
abbrev sR:=a gB aD
abbrev sS:=a sR aF
abbrev B7:=c p6 p6
abbrev QX:=c sS (a fM (a BT (e cM B7)))
abbrev QY:=my 2 8 5
abbrev QZ:=y dD cI
abbrev Q0:=s QY QZ
abbrev sT:=e Q0 d9
abbrev Q1:=d d9 d9
abbrev sU:=d gA gA
abbrev B8:=T 1 aM qL
abbrev sV:=T 0 bF bF
abbrev Q2:=a a9 sV
abbrev sW:=a sV sV
abbrev sX:=a Q2 sW
abbrev gC:=n aC aA
abbrev B9:=my 2 15 12
abbrev mB:=y kW a7
abbrev mC:=c B9 mB
abbrev Q3:=c aG eP
abbrev Ca:=n j3 Q3
abbrev Q4:=a (c gC mC) (a Ca Ca)
abbrev Cb:=c lF lF
abbrev Q5:=a (l sT (d Cb Cb)) sU
abbrev Q6:=C 12 (A 5 (k (F 1 B0 B0) (F 2 (d (a BY bO) (b (my 9 26 21) (a (l cO (i Al Al)) B1))) QP)) (k (F 2 B0 QP) (d (t B2 B2) QS))) (x (m (o QU QW) (o QU (o (my 3 123 67) QW))) (j (j (d (e sS (c sS sS)) (d QX QX)) (k (F 1 (b (my 7 14 11) (l aX BE)) (l sT Q1)) (d (g sT sT) sU))) (q (e (s (my 2 62 49) (a B8 sX)) (a Q4 Q4)) (g Q5 Q5))))
abbrev dV:=mz 2 31 1
abbrev eR:=c dV dV
abbrev sY:=a (a (a bY dM) eR) (a lH lH)
abbrev Q7:=b (my 4 30 30) (mz 4 30 4)
abbrev Q8:=a (v bD dE) b3
abbrev Q9:=g (b (my 4 15 15) (mz 4 15 4)) (a Q8 hI)
abbrev Ra:=y cD bF
abbrev Cc:=y Ra a7
abbrev Rb:=g dM Cc
abbrev Cd:=a Rb eR
abbrev Rc:=mz 13 123 12
abbrev Rd:=b (m (e (my 2 123 66) (d sY sY)) (m sY (m sY (k (g Q7 Q9) (t Cd Cd))))) (b Rc Rc)
abbrev gD:=mz 4 15 3
abbrev Ce:=b gD gD
abbrev Re:=mz 4 31 3
abbrev Rf:=b Re Re
abbrev sZ:=c Rf Rf
abbrev Rg:=a (a Nd (c Ce Ce)) sZ
abbrev Rh:=b lZ lZ
abbrev Cf:=b lZ Rh
abbrev Ri:=a (n (v cD k7) (X 5 0 0 (V lZ) Cf)) (i Aq Aq)
abbrev Cg:=my 5 15 12
abbrev mD:=mz 5 15 4
abbrev Rj:=mz 4 16 3
abbrev Ch:=b Rj Rj
abbrev s0:=a (e fI a7) aD
abbrev gE:=a aQ B4
abbrev Ci:=a gE (b (mz 3 18 3) (my 3 18 18))
abbrev Rk:=a (a rU a7) Bf
abbrev Rl:=mz 13 62 12
abbrev Rm:=e fI aK
abbrev s1:=u aH lU
abbrev Rn:=v h6 s1
abbrev Ro:=mz 4 10 3
abbrev Rp:=y g7 g7
abbrev Rq:=a Rn (b Ro (d Rp Rp))
abbrev Cj:=mz 3 4 2
abbrev Ck:=b Cj Cj
abbrev Cl:=c eO Ck
abbrev gF:=b pW b3
abbrev Rr:=a Cl gF
abbrev Rs:=a gF gF
abbrev Cm:=Z 12 0 0 (U (V (U cJ))) qG
abbrev s2:=Z 12 0 0 (U (V (U d7))) Cm
abbrev Cn:=a s2 qE
abbrev Rt:=e (g (a (B 1 gD (g fK Rm)) Rq) (g Rq (a Rr Rs))) (a (a Cn Cn) sZ)
abbrev Ru:=c Ch Ch
abbrev s3:=c aM aM
abbrev Rv:=v bD AX
abbrev Rw:=a Rv b3
abbrev s4:=g s3 (a Rw hI)
abbrev iH:=mz 4 6 1
abbrev gG:=b iH iH
abbrev Cp:=n cI gG
abbrev Rx:=my 4 8 7
abbrev Ry:=c Cp Cp
abbrev Cq:=i Ry Ry
abbrev Rz:=a Cq Cq
abbrev Cr:=l j0 kC
abbrev mE:=c bI bI
abbrev mF:=b iH mE
abbrev Cs:=c iH mF
abbrev s5:=mz 4 5 3
abbrev Ct:=b s5 s5
abbrev RA:=b s5 Ct
abbrev RB:=a RA RA
abbrev Cu:=e fY BB
abbrev bA:=i eA eA
abbrev mG:=a Cu bA
abbrev b0:=a bA bA
abbrev RC:=a mG b0
abbrev RD:=a (a mG mG) RC
abbrev iI:=a Cu cE
abbrev mH:=a iI sF
abbrev Cv:=a f5 f5
abbrev mI:=c eP eP
abbrev Cw:=i (o cV (H 3 aH sP)) mI
abbrev Cx:=a Cw cE
abbrev RE:=j hS Cx
abbrev mJ:=o aG h3
abbrev Cy:=w eI mJ
abbrev RF:=a Cy cE
abbrev Cz:=j hS RF
abbrev CA:=a Cz mH
abbrev RG:=a (d aI aI) fU
abbrev mK:=d mA mA
abbrev gH:=a aI aF
abbrev mL:=d gH gH
abbrev RH:=a mL mL
abbrev CB:=a (a RG mK) RH
abbrev RI:=b CB CB
abbrev CC:=x (j (b RD RD) (a (j sE (a (u (p fJ (X 15 0 3 fJ (V (o bI AY)))) (X 18 0 0 hE (V hE))) Ql)) (c mH mH))) (c (j (j Cv RE) CA) RI)
abbrev dW:=a aI aI
abbrev RJ:=b (mz 3 10 3) (my 3 10 10)
abbrev mM:=a b5 RJ
abbrev CD:=a mM aF
abbrev RK:=a iF CD
abbrev iJ:=g aI s0
abbrev RL:=g dW iJ
abbrev c1:=c hZ lD
abbrev s6:=a c1 c1
abbrev RM:=a a8 a8
abbrev CE:=a RM RM
abbrev RN:=a c1 CE
abbrev RO:=a s6 RN
abbrev eS:=c kQ Ax
abbrev mN:=a a8 eS
abbrev RP:=a mN (a eS eS)
abbrev mO:=a RN RP
abbrev s7:=l q8 kM
abbrev RQ:=l q8 (l a5 PI)
abbrev mP:=b (mz 7 16 7) (my 7 16 16)
abbrev RR:=mz 4 14 2
abbrev RS:=n aO (d aA (b RR RR))
abbrev RT:=mz 7 31 7
abbrev RU:=b RT (my 7 31 31)
abbrev s8:=b (mz 3 30 3) (my 3 30 30)
abbrev iK:=g cA kT
abbrev RV:=g s8 iK
abbrev eT:=l eB aZ
abbrev cF:=b (mz 3 16 3) (my 3 16 16)
abbrev RW:=a (a eT aK) cF
abbrev mQ:=k RV (g RW RW)
abbrev RX:=my 2 123 90
abbrev mR:=y aM aM
abbrev mS:=a bY sW
abbrev CF:=a cW sV
abbrev RY:=a CF sW
abbrev s9:=a dP b5
abbrev RZ:=a s9 aD
abbrev tA:=g aI RZ
abbrev tB:=a aV aK
abbrev gI:=a tB aF
abbrev R0:=mz 4 61 2
abbrev R1:=mz 4 15 2
abbrev CG:=b R1 R1
abbrev mT:=l dD kC
abbrev CH:=mz 4 8 2
abbrev CI:=b CH CH
abbrev R2:=mz 4 16 2
abbrev CJ:=j (b R0 R0) (g (k CG (g Cr Cr)) (a (a mT CI) (b R2 R2)))
abbrev CK:=a r5 kV
abbrev iL:=my 2 30 15
abbrev R3:=my 5 15 14
abbrev dX:=e aI c1
abbrev R4:=c cF cF
abbrev CL:=a (b R3 dX) (c (a z6 z6) R4)
abbrev R5:=a (a (b (a CK rE) (e iL Q7)) CL) (a CL CL)
abbrev CM:=e CJ R5
abbrev R6:=m (o (e RX (e RX (a (a mR mS) (y RY RY)))) (p (my 4 123 105) (c (k (g dW tA) (g tA tA)) (a (a dW lI) (a gI gI))))) CM
abbrev tC:=a aQ aK
abbrev R7:=b (mz 3 17 3) (my 3 17 17)
abbrev R8:=a tC R7
abbrev R9:=b (my 6 32 32) (mz 6 32 6)
abbrev Sa:=a (d R8 R8) R9
abbrev Sb:=c cA cA
abbrev gJ:=b (mz 3 31 3) (my 3 31 31)
abbrev Sc:=c gJ gJ
abbrev pPP:=J 84 (J 45 (I 20 (I 10 pOO (N (U (C 4 (j N7 (w (d sE (l (u (b P3 (d d8 hX)) (c P4 P4)) (c P6 (b f6 P7)))) (w (a P9 P9) (c (p hO (p qU Qa)) h9)))) (q Qn Qn))))) (N (U (V (F 10 QH QH))))) (N (U (V (B 24 Q6 (C 12 (W Rd (A 5 (C 4 Rg (C 4 Rg (k (g Ri Ri) (k (b Cg (b mD (b mD mD))) (D 2 Ch (s s0 s0)))))) (b (q (d (a (j cA (a fX aK)) Ci) (a Ci Ci)) (d (E 2 (my 2 62 33) (g Rk Rk)) (a qP qP))) (b Rl Rl)))) (W Rd (A 5 (q Rt Rt) (q (g (e (t B8 B8) (a Cn Ru)) (e s4 sZ)) (g (a (l (e (mr 4 8) (e Cp (b Rx (b Rx Pl)))) Cq) Rz) (a (e (g cS Cr) (l (e iH Cs) (c RB RB))) Rz))))))))))) (N (U (V (B 45 (C 21 (W CC CC) (C 12 CC (W (b (o (a (a dW CD) RK) (e (k RL (g iJ iJ)) (a RO mO))) (b (my 7 123 108) (a (a (a s7 s7) (a RQ mP)) (a (a RS mP) RU)))) (c (E 6 mQ (z mQ mQ)) RI)))) (B 24 Q6 (C 12 (x R6 (x R5 (o CJ (j (b Sa Sa) (a (j (c Sb Sb) (a (i (z lC (p lC A5)) (b cB cB)) Op)) (c Sc Sc)))))) (x R6 (m CM CM))))))))
lemma pPQ:M 1 2 2 0 2 0 0 1 123 0 0:=P rfl
lemma pPR:M 1 2 2 0 2 0 0 1 124 0 0:=P rfl
lemma pPS:M 1 2 2 0 2 0 0 1 125 0 0:=P rfl
lemma pPT:M 1 2 2 0 2 0 0 1 126 0 0:=P rfl
lemma pPU:M 1 2 2 0 2 0 0 1 127 0 0:=P rfl
lemma pPV:M 1 2 2 0 2 0 0 1 128 0 0:=P rfl
abbrev c2:=mz 2 3 2
lemma pPW:M 1 3 3 0 4 0 1 1 129 0 0:=P rfl
lemma pPX:M 1 3 3 0 4 0 1 1 130 0 0:=P rfl
lemma pPY:M 1 3 3 0 4 0 1 1 131 0 0:=P rfl
lemma pPZ:M 1 3 3 0 4 0 1 1 132 0 0:=P rfl
lemma pP0:M 1 3 3 0 4 0 1 1 133 0 0:=P rfl
lemma pP1:M 1 3 3 0 4 1 0 1 134 0 0:=P rfl
lemma pP2:M 1 3 3 0 4 0 1 1 135 0 0:=P rfl
lemma pP3:M 1 2 2 0 2 0 0 1 136 0 0:=P rfl
lemma pP4:M 1 2 2 0 2 0 0 1 137 0 0:=P rfl
lemma pP5:M 1 2 2 0 2 0 0 1 138 0 0:=P rfl
lemma pP6:M 1 2 2 0 2 0 0 1 139 0 0:=P rfl
lemma pP7:M 1 2 2 0 2 0 0 1 140 0 0:=P rfl
lemma pP8:M 1 2 2 0 2 0 0 1 141 0 0:=P rfl
lemma pP9:M 3 2 1 0 0 0 3 1 142 0 0:=R rfl
lemma pQA:M 3 2 1 0 0 0 3 1 142 0 1:=R rfl
lemma pQB:M 1 3 3 0 4 0 1 1 145 0 0:=P rfl
lemma pQC:M 1 3 3 0 4 0 1 1 146 0 0:=P rfl
lemma pQD:M 1 3 3 0 4 0 1 1 147 0 0:=P rfl
lemma pQE:M 1 3 3 0 4 0 1 1 148 0 0:=P rfl
lemma pQF:M 1 3 3 0 4 0 1 1 149 0 0:=P rfl
lemma pQG:M 1 3 3 0 4 1 0 1 150 0 0:=P rfl
lemma pQH:M 1 3 3 0 4 0 1 1 151 0 0:=P rfl
lemma pQI:M 1 2 2 0 2 0 0 1 152 0 0:=P rfl
lemma pQJ:M 1 2 2 0 2 0 0 1 153 0 0:=P rfl
lemma pQK:M 1 2 2 0 2 0 0 1 154 0 0:=P rfl
lemma pQL:M 1 2 2 0 2 0 0 1 155 0 0:=P rfl
lemma pQM:M 1 2 2 0 2 0 0 1 156 0 0:=P rfl
abbrev tD:=mz 2 5 2
lemma pQN:M 3 2 1 0 0 0 3 1 157 0 0:=R rfl
lemma pQO:M 3 2 1 0 0 0 3 1 157 0 1:=R rfl
lemma pQP:M 1 3 3 0 4 0 1 1 160 0 0:=P rfl
lemma pQQ:M 1 3 3 0 4 0 1 1 161 0 0:=P rfl
lemma pQR:M 1 3 3 0 4 0 1 1 162 0 0:=P rfl
lemma pQS:M 1 3 3 0 4 0 1 1 163 0 0:=P rfl
lemma pQT:M 1 3 3 0 4 0 1 1 164 0 0:=P rfl
lemma pQU:M 1 3 3 0 4 1 0 1 165 0 0:=P rfl
lemma pQV:M 1 3 3 0 4 0 1 1 166 0 0:=P rfl
lemma pQW:M 1 3 3 0 4 0 1 1 167 0 0:=P rfl
lemma pQX:M 1 3 3 0 4 0 1 1 168 0 0:=P rfl
lemma pQY:M 1 3 3 0 4 0 1 1 169 0 0:=P rfl
lemma pQZ:M 1 3 3 0 4 0 1 1 170 0 0:=P rfl
lemma pQ0:M 1 3 3 0 4 0 1 1 171 0 0:=P rfl
lemma pQ1:M 1 3 3 0 4 1 0 1 172 0 0:=P rfl
lemma pQ2:M 1 3 3 0 4 0 1 1 173 0 0:=P rfl
lemma pQ3:M 3 2 1 0 0 0 3 1 174 0 0:=R rfl
lemma pQ4:M 3 2 1 0 0 0 3 1 174 0 1:=R rfl
lemma pQ5:M 1 3 3 0 4 0 1 1 177 0 0:=P rfl
lemma pQ6:M 1 3 3 0 4 0 1 1 178 0 0:=P rfl
lemma pQ7:M 1 3 3 0 4 0 1 1 179 0 0:=P rfl
lemma pQ8:M 1 3 3 0 4 0 1 1 180 0 0:=P rfl
lemma pQ9:M 1 3 3 0 4 0 1 1 181 0 0:=P rfl
lemma pRA:M 1 3 3 0 4 1 0 1 182 0 0:=P rfl
lemma pRB:M 1 3 3 0 4 0 1 1 183 0 0:=P rfl
lemma pRC:M 1 2 2 0 2 0 0 1 184 0 0:=P rfl
lemma pRD:M 1 2 2 0 2 0 0 1 185 0 0:=P rfl
lemma pRE:M 1 2 2 0 2 0 0 1 186 0 0:=P rfl
lemma pRF:M 1 2 2 0 2 0 0 1 187 0 0:=P rfl
lemma pRG:M 1 2 2 0 2 0 0 1 188 0 0:=P rfl
lemma pRH:M 1 2 2 0 2 0 0 1 189 0 0:=P rfl
lemma pRI:M 1 2 2 0 2 0 0 1 190 0 0:=P rfl
lemma pRJ:M 1 3 3 0 4 0 1 1 191 0 0:=P rfl
lemma pRK:M 1 3 3 0 4 0 1 1 192 0 0:=P rfl
lemma pRL:M 1 3 3 0 4 0 1 1 193 0 0:=P rfl
lemma pRM:M 1 3 3 0 4 0 1 1 194 0 0:=P rfl
lemma pRN:M 1 3 3 0 4 0 1 1 195 0 0:=P rfl
lemma pRO:M 1 3 3 0 4 1 0 1 196 0 0:=P rfl
lemma pRP:M 1 3 3 0 4 0 1 1 197 0 0:=P rfl
lemma pRQ:M 1 3 3 0 4 0 1 1 198 0 0:=P rfl
lemma pRR:M 1 3 3 0 4 0 1 1 199 0 0:=P rfl
lemma pRS:M 1 3 3 0 4 0 1 1 200 0 0:=P rfl
lemma pRT:M 1 3 3 0 4 0 1 1 201 0 0:=P rfl
lemma pRU:M 1 3 3 0 4 0 1 1 202 0 0:=P rfl
lemma pRV:M 1 3 3 0 4 1 0 1 203 0 0:=P rfl
lemma pRW:M 1 3 3 0 4 0 1 1 204 0 0:=P rfl
lemma pRX:M 3 2 1 0 0 0 3 1 205 0 0:=R rfl
lemma pRY:M 3 2 1 0 0 0 3 1 205 0 1:=R rfl
lemma pRZ:M 1 3 3 0 4 0 1 1 208 0 0:=P rfl
lemma pR0:M 1 3 3 0 4 0 1 1 209 0 0:=P rfl
lemma pR1:M 1 3 3 0 4 0 1 1 210 0 0:=P rfl
lemma pR2:M 1 3 3 0 4 0 1 1 211 0 0:=P rfl
lemma pR3:M 1 3 3 0 4 0 1 1 212 0 0:=P rfl
lemma pR4:M 1 3 3 0 4 1 0 1 213 0 0:=P rfl
lemma pR5:M 1 3 3 0 4 0 1 1 214 0 0:=P rfl
lemma pR6:M 1 2 2 0 2 0 0 1 215 0 0:=P rfl
lemma pR7:M 1 2 2 0 2 0 0 1 216 0 0:=P rfl
lemma pR8:M 1 2 2 0 2 0 0 1 217 0 0:=P rfl
lemma pR9:M 1 2 2 0 2 0 0 1 218 0 0:=P rfl
lemma pSA:M 1 2 2 0 2 0 0 1 219 0 0:=P rfl
lemma pSB:M 1 2 2 0 2 0 0 1 220 0 0:=P rfl
lemma pSC:M 1 2 2 0 2 0 0 1 221 0 0:=P rfl
lemma pSD:M 1 3 3 0 4 0 1 1 222 0 0:=P rfl
lemma pSE:M 1 3 3 0 4 0 1 1 223 0 0:=P rfl
lemma pSF:M 1 3 3 0 4 0 1 1 224 0 0:=P rfl
lemma pSG:M 1 3 3 0 4 0 1 1 225 0 0:=P rfl
lemma pSH:M 1 3 3 0 4 0 1 1 226 0 0:=P rfl
lemma pSI:M 1 3 3 0 4 1 0 1 227 0 0:=P rfl
lemma pSJ:M 1 3 3 0 4 0 1 1 228 0 0:=P rfl
lemma pSK:M 1 3 3 0 4 0 1 1 229 0 0:=P rfl
lemma pSL:M 1 3 3 0 4 0 1 1 230 0 0:=P rfl
lemma pSM:M 1 3 3 0 4 0 1 1 231 0 0:=P rfl
lemma pSN:M 1 3 3 0 4 0 1 1 232 0 0:=P rfl
lemma pSO:M 1 3 3 0 4 0 1 1 233 0 0:=P rfl
lemma pSP:M 1 3 3 0 4 1 0 1 234 0 0:=P rfl
lemma pSQ:M 1 3 3 0 4 0 1 1 235 0 0:=P rfl
lemma pSR:M 3 2 1 0 0 0 3 1 236 0 0:=R rfl
lemma pSS:M 3 2 1 0 0 0 3 1 236 0 1:=R rfl
lemma pST:M 1 3 3 0 4 0 1 1 239 0 0:=P rfl
lemma pSU:M 1 3 3 0 4 0 1 1 240 0 0:=P rfl
lemma pSV:M 1 3 3 0 4 0 1 1 241 0 0:=P rfl
lemma pSW:M 1 3 3 0 4 0 1 1 242 0 0:=P rfl
lemma pSX:M 1 3 3 0 4 0 1 1 243 0 0:=P rfl
lemma pSY:M 1 3 3 0 4 1 0 1 244 0 0:=P rfl
lemma pSZ:M 1 3 3 0 4 0 1 1 245 0 0:=P rfl
abbrev CN:=c dI hL
abbrev Sd:=d CN CN
abbrev Se:=mz 9 15 9
abbrev Sf:=my 9 15 15
abbrev CO:=b Se Sf
abbrev CP:=b Se CO
abbrev Sg:=mz 9 31 9
abbrev mU:=b Sg (b Sg (my 9 31 31))
abbrev Sh:=a Ay NE
abbrev CQ:=T 0 eM eM
abbrev gK:=a CQ sJ
abbrev tE:=c hZ aI
abbrev CR:=mz 3 30 2
abbrev CS:=b CR CR
abbrev tF:=c CS CS
abbrev iM:=c lD lD
abbrev Si:=d iM iM
abbrev tG:=l aE bM
abbrev Sj:=e (a fX tG) gK
abbrev mV:=d dX CP
abbrev tH:=b (mz 5 14 5) (my 5 14 14)
abbrev Sk:=k mV (B 2 (mz 14 16 13) (F 2 (i f2 f2) (d (a (g Az Az) aK) tH)))
abbrev Sl:=k Sk Sk
abbrev tI:=y bV eM
abbrev eU:=a eM eM
abbrev mW:=a tI eU
abbrev tJ:=d mW mW
abbrev mX:=mz 3 31 2
abbrev Sm:=b mX mX
abbrev eV:=c mX Sm
abbrev Sn:=d eV eV
abbrev So:=a (a tJ tJ) Sn
abbrev CT:=d mO mO
abbrev Sp:=a So CT
abbrev Sq:=mr 2 14
abbrev Sr:=b (mz 9 14 9) (my 9 14 14)
abbrev Ss:=k (d s7 s7) (i (d (s Sq Sq) (b (my 4 14 14) (mz 4 14 4))) Sr)
abbrev mY:=Z 6 0 0 (U (V (U dF))) fR
abbrev mZ:=a mY eS
abbrev St:=m mZ (e (a fX bQ) mZ)
abbrev Su:=j mV (m (d mZ mZ) St)
abbrev CU:=mr 3 14
abbrev Sv:=my 6 14 14
abbrev Sw:=mz 6 14 6
abbrev m0:=my 3 14 5
abbrev CV:=H 3 aC eE
abbrev Sx:=p (my 3 5 4) CV
abbrev Sy:=A 4 mV (w (e CU (b (my 7 14 13) (e dC (b Sv Sw)))) (m Qs (o m0 (o m0 (a Sx dH)))))
abbrev pTB:=K 13 (K 7 (f (h (h (h (h (r (f (h pPQ (h pPR (h pPS pPT))) (N (U (V (U h0))))) (N (U (V Ak)))) (h (r (f (h pPU pPV) (N (U (V (U aN))))) (N (U c2))) (h pPW (h pPX (h pPY (h pPZ (h pP0 (h pP1 pP2)))))))) (h (r (f (h pP3 (h pP4 (h pP5 (h pP6 (h pP7 pP8))))) (N (U (V (U hC))))) (N (U (V k0)))) (h (r (f (f pP9 pQA) (N (U (V (U aC))))) (N (U (V aY)))) (h pQB (h pQC (h pQD (h pQE (h pQF (h pQG pQH))))))))) (h (h (r (f (h pQI (h pQJ (h pQK (h pQL pQM)))) (N (U (V (U tD))))) (N (U (V kJ)))) (h (r (f (f pQN pQO) (N (U (V (U aC))))) (N (U (V aY)))) (h pQP (h pQQ (h pQR (h pQS (h pQT (h pQU pQV)))))))) (h (h pQW (h pQX (h pQY (h pQZ (h pQ0 (h pQ1 pQ2)))))) (h (r (f (f pQ3 pQ4) (N (U (V (U aC))))) (N (U (V aY)))) (h pQ5 (h pQ6 (h pQ7 (h pQ8 (h pQ9 (h pRA pRB)))))))))) (h (h (h (r (f (h pRC (h pRD (h pRE (h pRF pRG)))) (N (U (V (U tD))))) (N (U (V kJ)))) (h (r (f (h pRH pRI) (N (U (V (U aN))))) (N (U c2))) (h pRJ (h pRK (h pRL (h pRM (h pRN (h pRO pRP)))))))) (h (h pRQ (h pRR (h pRS (h pRT (h pRU (h pRV pRW)))))) (h (r (f (f pRX pRY) (N (U (V (U aC))))) (N (U (V aY)))) (h pRZ (h pR0 (h pR1 (h pR2 (h pR3 (h pR4 pR5))))))))) (h (h (r (f (h pR6 (h pR7 (h pR8 (h pR9 pSA)))) (N (U (V (U tD))))) (N (U (V kJ)))) (h (r (f (h pSB pSC) (N (U (V (U aN))))) (N (U c2))) (h pSD (h pSE (h pSF (h pSG (h pSH (h pSI pSJ)))))))) (h (h pSK (h pSL (h pSM (h pSN (h pSO (h pSP pSQ)))))) (h (r (f (f pSR pSS) (N (U (V (U aC))))) (N (U (V aY)))) (h pST (h pSU (h pSV (h pSW (h pSX (h pSY pSZ))))))))))) (N (U (V (a (a (a (l Sd NC) CP) mU) (a Sh Sh)))))) (N (U (V (A 4 (m (a s6 (a c1 gK)) (j (d (a tE tE) (d tF tF)) (j (d tE Si) (d Sj (d gK gK))))) Sl))))) (N (U (V (C 13 (d Sp Sp) (A 8 (j (B 2 (mz 14 30 13) Ss) Su) (A 4 Sy Sy))))))
abbrev Sz:=a mW mW
abbrev CW:=l eB aG
abbrev SA:=a CW aK
abbrev SB:=g dW (g aI SA)
abbrev SC:=j (q So (q (a Sz eV) (s SB SB))) (m mO (o RK (e (g (k aI (g s9 s9)) iJ) CT)))
abbrev CX:=my 2 15 9
abbrev SD:=n aO f2
abbrev SE:=i (e dC tH) (i SD SD)
abbrev SF:=i (d tJ tJ) (b (mz 15 15 13) (e CX SE))
abbrev SG:=e aS A3
abbrev SH:=d dM SG
abbrev CY:=b (my 15 27 26) (l SH (b (mz 15 16 15) (my 15 16 16)))
abbrev SI:=a aH aK
abbrev CZ:=a SI cF
abbrev SJ:=b (my 6 27 26) (d CZ CZ)
abbrev SK:=d Qt SJ
abbrev SM:=w CY (m (e iC SJ) SK)
abbrev tK:=w CY (d (m (b (my 3 27 26) CZ) (o iC Qu)) QA)
abbrev C0:=mz 3 13 2
abbrev tL:=b C0 C0
abbrev C1:=c C0 tL
abbrev m1:=a l8 C1
abbrev SN:=d m1 m1
abbrev m2:=i eI eI
abbrev C2:=O 3 aZ iG
abbrev C3:=e aT sB
abbrev C4:=b (mz 6 13 5) C3
abbrev SO:=a h8 h8
abbrev tM:=mz 5 5 3
abbrev SP:=b tM tM
abbrev iN:=b tM SP
abbrev tN:=e dG eS
abbrev SQ:=e (my 3 26 19) (a SO (a iN tN))
abbrev C5:=d cP cP
abbrev C6:=d C5 Om
abbrev iO:=i (d C5 C5) C6
abbrev SR:=mz 15 27 15
abbrev C7:=my 15 27 27
abbrev C8:=b SR C7
abbrev SS:=b SR C8
abbrev m3:=b (my 3 15 14) mM
abbrev C9:=mz 3 5 1
abbrev m4:=b C9 C9
abbrev SU:=c C9 m4
abbrev gL:=n BT SU
abbrev m5:=G 3 aE eE
abbrev eW:=b (my 4 13 13) (mz 4 13 4)
abbrev bB:=c aT aT
abbrev SV:=e aT C3
abbrev Da:=e aT SV
abbrev tO:=e aT Da
abbrev SW:=b (my 13 15 14) (i eW (d bB tO))
abbrev SX:=mz 7 14 6
abbrev SY:=a mY mY
abbrev SZ:=e BV SY
abbrev S0:=e cU eG
abbrev tP:=c a0 a0
abbrev S1:=e a0 cO
abbrev Db:=e a0 S1
abbrev Dc:=e a0 Db
abbrev S2:=e a0 (e a0 Dc)
abbrev Dd:=i tP S2
abbrev S3:=l B4 Dd
abbrev S4:=d (g (e hV cP) (a (B 1 (my 4 6 5) S0) (a fO fO))) (b (my 9 31 30) (a S3 (b (mz 9 18 9) (my 9 18 18))))
abbrev S5:=t S4 S4
abbrev tQ:=T 0 fR tI
abbrev tR:=a tQ mN
abbrev De:=mr 3 4
abbrev tS:=g kP (n De iD)
abbrev Df:=a gF kR
abbrev S6:=a tS Df
abbrev S7:=mz 5 27 5
abbrev S8:=b S7 (my 5 27 27)
abbrev S9:=a (t tR S6) (e cC (b S7 S8))
abbrev b1:=a fT a2
abbrev tT:=a b1 cQ
abbrev m6:=c lV PQ
abbrev tU:=a tR m6
abbrev Ta:=e (k tT (k cQ (k a2 (k aH qW)))) tU
abbrev Tb:=d tU tU
abbrev Tc:=A 5 (F 2 S5 S5) (m (t S9 S9) (d Ta (d Tb Tb)))
abbrev Td:=my 13 15 15
abbrev Dg:=mz 13 15 13
abbrev Te:=b Dg Td
abbrev Tf:=b Td Te
abbrev tV:=a mN mN
abbrev m7:=a tV tV
abbrev Dh:=g b1 b1
abbrev Tg:=a k1 cQ
abbrev Th:=x (a m7 tU) (j (e (g Dh Tg) m7) Ta)
abbrev Ti:=a l9 BF
abbrev Tj:=a (n lX eA) gA
abbrev Tk:=c cZ cZ
abbrev m8:=d Tk Tk
abbrev tW:=a (t Tj Tj) m8
abbrev Di:=q (b (my 7 52 43) Ti) tW
abbrev Dj:=n eP bA
abbrev Tl:=e (a (E 1 BD lY) l2) (a Dj b0)
abbrev Tm:=t Tl Tl
abbrev b2:=e aB dQ
abbrev Dk:=d dQ dQ
abbrev tX:=b (mz 5 13 5) (my 5 13 13)
abbrev Dl:=a fD tX
abbrev Tn:=a d6 kV
abbrev To:=a Tn Tn
abbrev Tp:=a zW m4
abbrev gM:=c a3 a3
abbrev Tq:=d gM gM
abbrev Tr:=i Tq Tq
abbrev c3:=c aJ aJ
abbrev Ts:=d c3 c3
abbrev tY:=e aJ Ts
abbrev Tt:=q tW tW
abbrev Tu:=C 4 (t (b (my 5 52 43) (a Dl To)) (a (l (e Tp gM) Tr) tY)) Tt
abbrev Tv:=n cV bA
abbrev tZ:=a dT Tv
abbrev Dm:=a tZ tZ
abbrev t0:=l dT (i (b BA Nj) dT)
abbrev Dn:=a mI mI
abbrev Do:=my 2 7 4
abbrev m9:=a rH bF
abbrev Tw:=mz 3 7 1
abbrev t1:=b Tw Tw
abbrev Tx:=a (E 1 Do m9) t1
abbrev t2:=a Q3 Ca
abbrev iP:=my 3 9 6
abbrev Dp:=b iP kQ
abbrev Ty:=a t1 Dp
abbrev gN:=e a3 gM
abbrev Tz:=i gN gN
abbrev Dq:=l (c Tp a3) Tz
abbrev TA:=g (d t0 tZ) (E 1 Ty Dq)
abbrev nA:=n f9 (e aA (d bO bO))
abbrev TB:=a (i (e OH dU) eQ) (n aA nA)
abbrev gO:=my 3 13 7
abbrev TC:=c gO dL
abbrev c4:=my 3 10 5
abbrev nB:=i (e gO (e gO TC)) (n c4 Tz)
abbrev iQ:=e f9 bO
abbrev TD:=e f9 iQ
abbrev TE:=i dU (e aA (e f9 TD))
abbrev TF:=i nB TE
abbrev TG:=l C2 bA
abbrev t3:=c dL dL
abbrev Dr:=d t3 t3
abbrev t4:=a aV OX
abbrev TH:=c t4 t4
abbrev t5:=d TH TH
abbrev t6:=u aH aH
abbrev t7:=a t6 t6
abbrev TI:=a rB t7
abbrev TJ:=o aF TI
abbrev Ds:=i eQ eQ
abbrev TK:=w (d (b (my 7 27 22) (a Bk rA)) t5) (i (d TJ sU) Ds)
abbrev t8:=mr 4 52
abbrev TL:=a j7 (c qH CN)
abbrev TM:=c TL TL
abbrev Dt:=c h4 h4
abbrev t9:=mz 4 26 1
abbrev TN:=b t9 t9
abbrev TO:=c TN TN
abbrev Du:=a (X 12 0 0 (V cJ) cJ) (e sM kB)
abbrev Dv:=mz 4 16 1
abbrev TP:=my 4 16 4
abbrev TQ:=a Du (b Dv TP)
abbrev TR:=a TQ TQ
abbrev TS:=c De h6
abbrev uA:=b zZ fB
abbrev uB:=a uA uA
abbrev TT:=c uB uB
abbrev TU:=a uB uB
abbrev Dw:=E 2 TR (a (a (n (F 1 TS TS) (c uA uA)) TT) (c TU TU))
abbrev Dx:=q (e t8 (a (a TM TM) (e Dt TO))) Dw
abbrev TV:=b qA qA
abbrev Dy:=u TV TV
abbrev Dz:=Z 12 0 0 (U (V (U Dy))) (V (U Dy))
abbrev nC:=mz 6 6 5
abbrev DA:=i Dz Dz
abbrev TW:=a (i Dz (b nC (d l7 l7))) (a DA DA)
abbrev TX:=Z 12 0 0 (V (U d7)) (U (V (U d7)))
abbrev DB:=i TX TX
abbrev TY:=a (c Du Du) (a DB DB)
abbrev TZ:=q Dw Dw
abbrev T0:=C 4 Dx TZ
abbrev T1:=b Dg (b Dg Te)
abbrev T2:=b gD Ce
abbrev iR:=e bD cI
abbrev iS:=l iR b3
abbrev T3:=t fC fC
abbrev T4:=p gD (k iS T3)
abbrev DC:=mz 7 15 7
abbrev T5:=my 7 15 15
abbrev T6:=b DC T5
abbrev nD:=b DC (b DC T6)
abbrev T7:=b C7 (b C7 C8)
abbrev DD:=b t9 Dt
abbrev T8:=my 2 5 0
abbrev uC:=a c9 (c T8 T8)
abbrev T9:=n s1 (b (mz 4 10 1) (c uC uC))
abbrev Ua:=my 2 7 0
abbrev Ub:=c Ua Ua
abbrev nE:=a a5 Ub
abbrev Uc:=c nE nE
abbrev DE:=b Ag Uc
abbrev Ud:=c t9 DD
abbrev Ue:=g (a Cs Cs) (a (c (mr 4 7) (v s1 j7)) DB)
abbrev DF:=k (d Ud Ud) (t Ue Ue)
abbrev Uf:=t cD cD
abbrev DG:=d nD nD
abbrev DH:=mz 4 13 1
abbrev DI:=b DH DH
abbrev Ug:=b DH DI
abbrev Uh:=a Ug Ug
abbrev Ui:=e Dt (c Uh Uh)
abbrev Uj:=Z 12 0 0 (U (V (U cJ))) (V (U Dy))
abbrev Uk:=a Uj Uj
abbrev Ul:=i (n (mr 4 5) (n Mw (b lS Rh))) (d Uk Uk)
abbrev Um:=e Uc TT
abbrev Un:=q (a (i (d (D 5 gD (A 4 (n De kP) (B 4 Ap (k Uf Uf)))) nD) DG) (i DG DG)) (k (d Ui Ui) (i (F 1 Ul Ul) (i Um Um)))
abbrev Uo:=B 54 (C 17 (A 10 (F 5 (q Di Di) (m Di (g Tm (d (e (s (my 2 26 17) (T 1 p7 OG)) b2) Dk)))) (F 5 Tu Tu)) (W (A 4 (j (t (d Dm Dm) (t (a t0 t0) (e (g aA RZ) Dm))) (F 2 (d (g (e b4 Dn) (e Tx t2)) (a (i (e (c (my 2 9 7) (y bF g7)) Cb) Tv) B3)) Tm)) (q (g TA TA) (g TB TB))) (A 6 (j (i TF TF) (i (i (i (o gO TG) Dr) nA) (d t5 t5))) (j TK TK)))) (C 27 (A 14 (F 7 (m Dx Dx) (C 4 (q (e t8 (a TW TW)) (q (a TY TY) (D 2 TR (B 1 t8 t8)))) TZ)) (F 7 T0 T0)) (A 14 (F 7 (i (x (a T1 T1) (d (D 6 (a T2 T2) (j T4 T4)) (a nD nD))) (i T7 T7)) (C 4 (q (e (mr 4 53) (a (c DD DD) (a (c T9 T9) (c DE DE)))) DF) (q DF DF))) (F 7 Un Un)))
abbrev DJ:=y tI mY
abbrev uD:=a tQ DJ
abbrev iT:=a m7 (a tV uD)
abbrev uE:=d iT iT
abbrev DK:=d iT (d uE uE)
abbrev uF:=Z 6 0 0 (U (V (U dF))) a8
abbrev Up:=d eU eU
abbrev Uq:=l (i uF uF) Up
abbrev DL:=mr 3 9
abbrev Ur:=B 1 DL DL
abbrev DM:=Z 6 0 0 (U (V (U dF))) (V (U BP))
abbrev Us:=my 3 6 5
abbrev Ut:=b Us eG
abbrev Uu:=l DM Ut
abbrev Uv:=y a8 (c zX p1)
abbrev uG:=mz 6 9 5
abbrev DN:=d gB gB
abbrev Uw:=b uG (l eG DN)
abbrev Ux:=l (v eO (c Ck Ck)) Uw
abbrev Uy:=my 5 9 9
abbrev Uz:=b (mz 5 9 5) Uy
abbrev UA:=b Uy Uz
abbrev UB:=d dH (e hK NB)
abbrev DO:=i UA UB
abbrev UC:=a DO DO
abbrev DP:=e eC (c lT lT)
abbrev DQ:=mz 6 7 5
abbrev uH:=mr 3 6
abbrev UD:=n uH (i (n d2 bW) Ut)
abbrev nF:=b QN B1
abbrev UE:=mz 9 27 9
abbrev UF:=b UE (b UE (my 9 27 27))
abbrev DR:=g BW (g iD Rr)
abbrev uI:=a Df Df
abbrev UG:=l s1 gF
abbrev UH:=C 18 (d DK DK) (m (A 8 (k (C 5 (a Uq Uq) (g (l (D 2 Ur Ur) (e dG kN)) (l (e DL Uu) (d Uv Uw)))) (d (g Ux Ux) UC)) (d (j (g (A 4 DP (B 4 DQ (F 4 eG (F 2 qW qW)))) (e b1 (c tL tL))) (k (g DP (n uH (b nC DN))) (g UD UD))) (a (a (i (e NA dH) UB) nF) UF))) (d (m iT (k (a DR uI) (g S6 (a (c b1 tL) (a UG UG))))) (d iT uE)))
abbrev DS:=my 3 15 13
abbrev iU:=e Qk bC
abbrev DT:=b eK iU
abbrev UI:=s d5 lX
abbrev UJ:=b Sf CO
abbrev UK:=e (p (mz 6 15 2) (o DS (o DS (k (H 1 dE DT) (H 2 dE (H 1 UI DT)))))) (b UJ UJ)
abbrev UM:=i UK (b lB lB)
abbrev iV:=b (my 4 26 26) (mz 4 26 4)
abbrev bP:=c sA sA
abbrev DU:=y m9 a9
abbrev UN:=g bB DU
abbrev nG:=g bP UN
abbrev UO:=b kO kO
abbrev uJ:=c UO UO
abbrev uK:=mz 4 7 3
abbrev DV:=b uK uK
abbrev DW:=c DV DV
abbrev DX:=mz 4 13 3
abbrev UP:=b DX DX
abbrev UQ:=a uJ s2
abbrev UR:=a p4 DW
abbrev nH:=mz 4 14 3
abbrev DY:=b nH nH
abbrev US:=c (k (a (a Mi eW) iV) (t nG nG)) (a (a (y (y uJ DW) (c UP UP)) (a UQ UQ)) (a (a UR UR) (a (y p4 DW) (c DY DY))))
abbrev UT:=z US US
abbrev DZ:=mr 3 5
abbrev UU:=a (v DZ fO) (i fO fO)
abbrev UV:=g UU UU
abbrev nI:=a a2 a2
abbrev iW:=a aG bU
abbrev uL:=a iW iW
abbrev D0:=a (a (a aG bM) nI) uL
abbrev nJ:=a cQ cQ
abbrev UW:=W DK (d (W iT (A 5 (k UV UV) (j (e Dh (a C1 C1)) (e QE sL)))) (e (a D0 (a nJ cC)) uE))
abbrev pUB:=I 333 (K 168 pN9 pPP) (J 165 (J 90 (J 39 (K 19 pTB (N (U (V (W (C 5 SC SC) (A 6 (j (i SF SF) SM) (j tK tK))))))) (N (U (V (F 21 (W (A 6 (d (m (a SN SN) (m (a m1 m1) (a (a (j m2 (O 3 lE C2)) C4) SQ))) (a iO iO)) (x (a iO SS) (j (i (m (d m3 m3) (o (my 3 15 6) (j (d gL gL) (v m5 hN)))) SW) (w SW (w (b (my 7 14 12) (b SX SX)) (m SY SZ)))))) Tc) (W (C 12 (a (a iO (i Tf Tf)) (a (i lB lB) SS)) (x Th Th)) Tc)))))) (N (U (V Uo)))) (N (U (V (B 90 (F 39 (B 18 UH UH) (C 18 (C 12 (A 6 (a UM (b iO iO)) (j UM (i UK (b C6 C6)))) (x UT UT)) (B 9 UW UW))) Uo)))))
lemma pUC:M 3 3 1 0 1 0 4 1 0 0 105:=R rfl
lemma pUD:M 3 3 1 0 1 0 4 1 0 0 106:=R rfl
lemma pUE:M 3 3 1 0 0 1 4 1 0 0 107:=R rfl
lemma pUF:M 3 3 1 0 1 0 4 1 0 0 108:=R rfl
lemma pUG:M 3 3 1 0 0 1 4 1 0 0 109:=R rfl
lemma pUH:M 3 3 1 0 1 0 4 1 0 0 110:=R rfl
lemma pUI:M 3 3 1 0 1 0 4 1 0 0 111:=R rfl
lemma pUJ:M 3 3 1 0 0 1 4 1 0 0 112:=R rfl
lemma pUK:M 3 3 1 0 1 0 4 1 0 0 113:=R rfl
lemma pUL:M 3 3 1 0 1 0 4 1 0 0 114:=R rfl
lemma pUM:M 3 3 1 0 0 1 4 1 0 0 115:=R rfl
lemma pUN:M 3 3 1 0 1 0 4 1 0 0 116:=R rfl
lemma pUO:M 3 3 1 0 0 1 4 1 0 0 117:=R rfl
lemma pUP:M 3 3 1 0 1 0 4 1 0 0 118:=R rfl
lemma pUQ:M 3 3 1 0 1 0 4 1 0 0 119:=R rfl
lemma pUR:M 3 3 1 0 0 1 4 1 0 0 120:=R rfl
lemma pUS:M 3 3 1 0 1 0 4 1 0 0 121:=R rfl
lemma pUT:M 3 3 1 0 0 1 4 1 0 0 122:=R rfl
lemma pUU:M 3 3 1 0 1 0 4 1 0 0 123:=R rfl
lemma pUV:M 3 3 1 0 1 0 4 1 0 0 124:=R rfl
lemma pUW:M 3 3 1 0 0 1 4 1 0 0 125:=R rfl
lemma pUX:M 3 3 1 0 1 0 4 1 0 0 126:=R rfl
lemma pUY:M 3 3 1 0 1 0 4 1 0 0 127:=R rfl
lemma pUZ:M 3 3 1 0 1 0 4 1 0 0 128:=R rfl
lemma pU0:M 3 3 1 0 1 0 4 1 0 0 129:=R rfl
lemma pU1:M 3 3 1 0 0 1 4 1 0 0 130:=R rfl
lemma pU2:M 3 3 1 0 1 0 4 1 0 0 131:=R rfl
lemma pU3:M 3 3 1 0 1 0 4 1 0 0 132:=R rfl
lemma pU4:M 3 3 1 0 0 1 4 1 0 0 133:=R rfl
lemma pU5:M 3 3 1 0 1 0 4 1 0 0 134:=R rfl
lemma pU6:M 3 3 1 0 0 1 4 1 0 0 135:=R rfl
lemma pU7:M 3 3 1 0 1 0 4 1 0 0 136:=R rfl
lemma pU8:M 3 3 1 0 1 0 4 1 0 0 137:=R rfl
lemma pU9:M 3 3 1 0 0 1 4 1 0 0 138:=R rfl
lemma pVA:M 3 3 1 0 1 0 4 1 0 0 139:=R rfl
lemma pVB:M 3 3 1 0 1 0 4 1 0 0 140:=R rfl
lemma pVC:M 3 3 1 0 1 0 4 1 0 0 141:=R rfl
lemma pVD:M 3 3 1 0 1 0 4 1 0 0 142:=R rfl
lemma pVE:M 3 3 1 0 0 1 4 1 0 0 143:=R rfl
lemma pVF:M 3 3 1 0 1 0 4 1 0 0 144:=R rfl
lemma pVG:M 3 3 1 0 0 1 4 1 0 0 145:=R rfl
lemma pVH:M 3 3 1 0 1 0 4 1 0 0 146:=R rfl
lemma pVI:M 3 3 1 0 1 0 4 1 0 0 147:=R rfl
lemma pVJ:M 3 3 1 0 1 0 4 1 0 0 148:=R rfl
lemma pVK:M 3 3 1 0 0 1 4 1 0 0 149:=R rfl
lemma pVL:M 3 3 1 0 1 0 4 1 0 0 150:=R rfl
lemma pVM:M 3 3 1 0 1 0 4 1 0 0 151:=R rfl
lemma pVN:M 3 3 1 0 0 1 4 1 0 0 152:=R rfl
lemma pVO:M 3 3 1 0 1 0 4 1 0 0 153:=R rfl
lemma pVP:M 3 3 1 0 1 0 4 1 0 0 154:=R rfl
lemma pVQ:M 3 3 1 0 0 1 4 1 0 0 155:=R rfl
lemma pVR:M 3 3 1 0 1 0 4 1 0 0 156:=R rfl
lemma pVS:M 3 3 1 0 0 1 4 1 0 0 157:=R rfl
lemma pVT:M 3 3 1 0 1 0 4 1 0 0 158:=R rfl
lemma pVU:M 3 3 1 0 1 0 4 1 0 0 159:=R rfl
lemma pVV:M 3 3 1 0 0 1 4 1 0 0 160:=R rfl
lemma pVW:M 3 3 1 0 1 0 4 1 0 0 161:=R rfl
lemma pVX:M 3 3 1 0 0 1 4 1 0 0 162:=R rfl
lemma pVY:M 3 3 1 0 1 0 4 1 0 0 163:=R rfl
lemma pVZ:M 3 3 1 0 1 0 4 1 0 0 164:=R rfl
lemma pV0:M 3 3 1 0 0 1 4 1 0 0 165:=R rfl
lemma pV1:M 3 3 1 0 1 0 4 1 0 0 166:=R rfl
lemma pV2:M 3 3 1 0 1 0 4 1 0 0 167:=R rfl
lemma pV3:M 3 3 1 0 0 1 4 1 0 0 168:=R rfl
lemma pV4:M 3 3 1 0 1 0 4 1 0 0 169:=R rfl
lemma pV5:M 3 3 1 0 0 1 4 1 0 0 170:=R rfl
lemma pV6:M 3 3 1 0 1 0 4 1 0 0 171:=R rfl
lemma pV7:M 3 3 1 0 1 0 4 1 0 0 172:=R rfl
lemma pV8:M 3 3 1 0 0 1 4 1 0 0 173:=R rfl
lemma pV9:M 3 3 1 0 1 0 4 1 0 0 174:=R rfl
lemma pWA:M 3 3 1 0 0 1 4 1 0 0 175:=R rfl
lemma pWB:M 3 3 1 0 1 0 4 1 0 0 176:=R rfl
lemma pWC:M 3 3 1 0 1 0 4 1 0 0 177:=R rfl
lemma pWD:M 3 3 1 0 0 1 4 1 0 0 178:=R rfl
lemma pWE:M 3 3 1 0 1 0 4 1 0 0 179:=R rfl
lemma pWF:M 3 3 1 0 1 0 4 1 0 0 180:=R rfl
lemma pWG:M 3 3 1 0 1 0 4 1 0 0 181:=R rfl
lemma pWH:M 3 3 1 0 1 0 4 1 0 0 182:=R rfl
lemma pWI:M 3 3 1 0 0 1 4 1 0 0 183:=R rfl
lemma pWJ:M 3 3 1 0 1 0 4 1 0 0 184:=R rfl
lemma pWK:M 3 3 1 0 1 0 4 1 0 0 185:=R rfl
lemma pWL:M 3 3 1 0 0 1 4 1 0 0 186:=R rfl
lemma pWM:M 3 3 1 0 1 0 4 1 0 0 187:=R rfl
lemma pWN:M 3 3 1 0 0 1 4 1 0 0 188:=R rfl
lemma pWO:M 3 3 1 0 1 0 4 1 0 0 189:=R rfl
lemma pWP:M 3 3 1 0 1 0 4 1 0 0 190:=R rfl
lemma pWQ:M 3 3 1 0 0 1 4 1 0 0 191:=R rfl
lemma pWR:M 3 3 1 0 1 0 4 1 0 0 192:=R rfl
lemma pWS:M 3 3 1 0 1 0 4 1 0 0 193:=R rfl
lemma pWT:M 3 3 1 0 1 0 4 1 0 0 194:=R rfl
lemma pWU:M 3 3 1 0 1 0 4 1 0 0 195:=R rfl
lemma pWV:M 3 3 1 0 0 1 4 1 0 0 196:=R rfl
lemma pWW:M 3 3 1 0 1 0 4 1 0 0 197:=R rfl
lemma pWX:M 3 3 1 0 0 1 4 1 0 0 198:=R rfl
lemma pWY:M 3 3 1 0 1 0 4 1 0 0 199:=R rfl
lemma pWZ:M 3 3 1 0 1 0 4 1 0 0 200:=R rfl
lemma pW0:M 3 3 1 0 1 0 4 1 0 0 201:=R rfl
lemma pW1:M 3 3 1 0 0 1 4 1 0 0 202:=R rfl
lemma pW2:M 3 3 1 0 1 0 4 1 0 0 203:=R rfl
lemma pW3:M 3 3 1 0 1 0 4 1 0 0 204:=R rfl
lemma pW4:M 3 3 1 0 0 1 4 1 0 0 205:=R rfl
lemma pW5:M 3 3 1 0 1 0 4 1 0 0 206:=R rfl
lemma pW6:M 3 3 1 0 1 0 4 1 0 0 207:=R rfl
lemma pW7:M 3 3 1 0 0 1 4 1 0 0 208:=R rfl
lemma pW8:M 3 3 1 0 1 0 4 1 0 0 209:=R rfl
lemma pW9:M 3 3 1 0 0 1 4 1 0 0 210:=R rfl
abbrev gP:=b (mz 3 27 3) (my 3 27 27)
abbrev gQ:=a uL gP
abbrev uM:=b (my 3 53 47) gQ
abbrev D1:=a gQ gQ
abbrev UX:=my 3 106 94
abbrev uN:=a k1 aL
abbrev UY:=g aL (a AR bU)
abbrev a4:=b (mz 3 26 3) (my 3 26 26)
abbrev D2:=a fT bQ
abbrev uO:=g aL D2
abbrev nK:=g a4 uO
abbrev UZ:=g (g uN UY) nK
abbrev D3:=my 6 53 6
abbrev U0:=b D3 (b D3 D3)
abbrev iX:=y fR eL
abbrev uP:=a (a iX l8) uD
abbrev D4:=my 2 10 10
abbrev U1:=e D4 (e D4 a3)
abbrev uQ:=a j2 a7
abbrev uR:=c uQ uQ
abbrev U2:=d uR uR
abbrev U3:=d (n Ox (b U1 U1)) (b U2 U2)
abbrev D5:=my 2 27 24
abbrev uS:=y aR a9
abbrev nL:=c Br Br
abbrev gR:=a uS nL
abbrev nM:=c D5 gR
abbrev U4:=c nM nM
abbrev U5:=a sQ k6
abbrev U6:=d gR gR
abbrev uT:=j (a U3 U3) (m (c U4 U4) (c (j t3 U5) (b U6 U6)))
abbrev U7:=m uT uT
abbrev U8:=p uT uT
abbrev U9:=x U8 U8
abbrev Va:=A 12 U9 U9
abbrev pXF:=I 24 (I 12 (J 3 (J 3 (r (f (f (f (f (f pUC (f pUD (f pUE (f pUF pUG)))) (f (f pUH (f pUI pUJ)) (f pUK (f pUL (f pUM (f pUN pUO)))))) (f (f pUP (f pUQ (f pUR (f pUS pUT)))) (f (f pUU (f pUV pUW)) (f pUX (f pUY (f pUZ (f pU0 pU1))))))) (f (f (f pU2 (f pU3 (f pU4 (f pU5 pU6)))) (f (f pU7 (f pU8 pU9)) (f pVA (f pVB (f pVC (f pVD pVE)))))) (f (f (f pVF pVG) (f pVH (f pVI (f pVJ pVK)))) (f (f pVL (f pVM pVN)) (f pVO (f pVP (f pVQ (f pVR pVS)))))))) (f (f (f (f pVT (f pVU (f pVV (f pVW pVX)))) (f (f pVY (f pVZ pV0)) (f pV1 (f pV2 (f pV3 (f pV4 pV5)))))) (f (f pV6 (f pV7 (f pV8 (f pV9 pWA)))) (f (f pWB (f pWC pWD)) (f pWE (f pWF (f pWG (f pWH pWI))))))) (f (f (f pWJ (f pWK (f pWL (f pWM pWN)))) (f (f pWO (f pWP pWQ)) (f pWR (f pWS (f pWT (f pWU pWV)))))) (f (f (f pWW pWX) (f pWY (f pWZ (f pW0 pW1)))) (f (f pW2 (f pW3 pW4)) (f pW5 (f pW6 (f pW7 (f pW8 pW9))))))))) (N (U (a uM uM)))) (N (o D1 (o UX (c UZ D1))))) (N (m (a U0 U0) (o D1 (c UZ (a uP uP)))))) (N (A 6 U7 U7))) (N Va)
abbrev uU:=i eF eF
abbrev Vb:=e cN hI
abbrev D6:=my 2 10 5
abbrev Vc:=e D6 RJ
abbrev Vd:=i (a (E 1 zT (n bD r4)) Vb) (i Vc (b (mz 9 10 9) (my 9 10 10)))
abbrev Ve:=F 1 Vd Vd
abbrev Vf:=O 1 d5 UI
abbrev nN:=e h0 bC
abbrev D7:=c nN nN
abbrev D8:=my 4 7 3
abbrev uV:=a nN nN
abbrev nO:=c uV uV
abbrev Vg:=n D8 (e (c tG tG) nO)
abbrev Vh:=b dA dA
abbrev Vi:=i l4 l4
abbrev Vj:=my 7 8 7
abbrev nP:=u j6 iU
abbrev Vk:=a (n eK nP) nO
abbrev Vl:=p (B 2 uU (B 2 (my 15 26 24) Ve)) (p uU (q (a (l (v Vf D7) Vg) (l (n pX Vh) Vg)) (k (i Vi (b Vj (b Vj f2))) (t Vk Vk))))
abbrev uW:=T 1 aR m9
abbrev Vm:=my 4 13 4
abbrev Vn:=d uW (b Vm Vm)
abbrev Vo:=g Vn Vn
abbrev Vp:=b rJ rJ
abbrev Vq:=my 6 26 12
abbrev Vr:=my 3 26 6
abbrev eX:=my 5 13 7
abbrev D9:=b eX eX
abbrev uX:=b eX D9
abbrev Vs:=c uX uX
abbrev Vt:=a Vs Vs
abbrev Vu:=a lS (b (mz 5 10 5) (my 5 10 10))
abbrev Ea:=v bW bL
abbrev Eb:=e fN Ea
abbrev Vv:=b Eb Eb
abbrev Vw:=e (e (e eN aI) (b R3 (b Vu Vu))) (n Eb (u Vv Vv))
abbrev Vx:=i Vw Vw
abbrev Vy:=c eN aM
abbrev Vz:=d Vy M6
abbrev iY:=my 7 13 6
abbrev uY:=b iY iY
abbrev Ec:=b uY uY
abbrev iZ:=b iY Ec
abbrev VA:=O 3 d5 sP
abbrev VB:=L 3 (s cD cD) VA
abbrev VC:=O 5 bH VB
abbrev Ed:=my 2 14 14
abbrev Ee:=mz 2 14 2
abbrev Ef:=e Ee aA
abbrev nQ:=e Ed Ef
abbrev uZ:=b D9 D9
abbrev VD:=A 10 (D 5 Vl Vl) (L 5 (b (m (c Vo (a Vp Vp)) (c (p Vq (p Vq (d (g NZ b1) (b Vr Vr)))) Vt)) Vx) (b (B 5 (i Vz Vz) (C 5 (a iZ iZ) (c (a (G 5 (c bH bH) (H 5 bH VC)) (b nQ nQ)) (a uZ uZ)))) Vx))
abbrev VE:=A 20 VD VD
abbrev eY:=y uS uS
abbrev c5:=y BX a9
abbrev VF:=g c5 DU
abbrev VG:=g eY VF
abbrev u0:=g aB (a b1 aA)
abbrev Eg:=a (a kK aG) aA
abbrev VH:=a Eg cZ
abbrev nR:=a u0 VH
abbrev VI:=a bW dJ
abbrev u1:=a dJ dJ
abbrev VJ:=a (e (my 3 23 8) (a VI u1)) (e BC lW)
abbrev VK:=d VJ VJ
abbrev VL:=mz 3 26 1
abbrev Eh:=b VL VL
abbrev nS:=c Eh Eh
abbrev nT:=c l2 l2
abbrev Ei:=my 2 7 5
abbrev VM:=e Ei cW
abbrev c6:=T 0 aR pZ
abbrev VN:=d c6 c6
abbrev Ej:=mz 3 27 1
abbrev Ek:=b Ej Ej
abbrev VO:=c f4 f4
abbrev VP:=a VO VO
abbrev VQ:=mz 4 13 2
abbrev gS:=b VQ VQ
abbrev VR:=l iR MX
abbrev gT:=a d8 a9
abbrev nU:=a gT gT
abbrev nV:=a B7 bY
abbrev El:=a nU nV
abbrev Em:=c El El
abbrev VS:=a (g VP (g gS (a VR fK))) Em
abbrev VT:=D 2 (a (g nS (g nT (a (c eT a1) (c VM VM)))) (a (b (my 4 26 21) (a VN VN)) (c Ek Ek))) (s VS VS)
abbrev VU:=l AO aX
abbrev VV:=d VU VU
abbrev u2:=my 3 7 3
abbrev u3:=e u2 gL
abbrev VW:=c u3 u3
abbrev VX:=c hY hY
abbrev VY:=G 1 (b VV VV) (t (a VW VW) (a (E 1 VX sI) (b qK qK)))
abbrev nW:=mz 6 27 3
abbrev VZ:=my 2 13 1
abbrev V0:=c VZ VZ
abbrev En:=a V0 nE
abbrev V1:=c cY cY
abbrev Eo:=b nW (e En V1)
abbrev V2:=b nW Eo
abbrev i0:=a dJ gL
abbrev V3:=my 3 14 12
abbrev V4:=a h1 bU
abbrev Ep:=j i0 (p V3 V4)
abbrev V5:=b (my 5 27 25) (a (a sG sG) rE)
abbrev nX:=b uK b6
abbrev V6:=a (c uR uR) (a (c uK nX) (c fK fK))
abbrev V7:=j (B 1 VY VY) (z (c V2 V2) (b (d Ep V5) (d V6 V6)))
abbrev u4:=b k4 k4
abbrev i1:=b u4 u4
abbrev V8:=e k4 (a Bg Bg)
abbrev V9:=c N6 i1
abbrev Er:=T 0 f8 (a sJ sJ)
abbrev Es:=b DS iE
abbrev Et:=my 4 6 2
abbrev Wa:=b Et qM
abbrev Wb:=b Dv Dv
abbrev Wc:=b TP Wb
abbrev nY:=my 4 13 6
abbrev Eu:=b b6 b6
abbrev Wd:=a (u gF gF) Eu
abbrev We:=e nY (e nY (e nY Wd))
abbrev Wf:=mz 13 17 7
abbrev Wg:=b Wf Wf
abbrev Wh:=b (m (d Er Er) (e (j Es TI) (a (a Wa (c cO cO)) Wc))) (a (i We We) (b Wg Wg))
abbrev u5:=a f8 (a CQ CQ)
abbrev Wi:=my 3 8 7
abbrev Ev:=a eE fL
abbrev Ew:=c a1 a1
abbrev Wj:=my 4 8 2
abbrev Wk:=mz 4 8 1
abbrev Wl:=my 9 13 7
abbrev Wm:=b Wl Wl
abbrev Wn:=mz 13 18 7
abbrev Wo:=b Wn Wn
abbrev Wp:=b (m (c u5 u5) (e (j Es (a (p Wi Ev) t7)) (a (a Ew (b Wj (b Wk Wk))) Wc))) (a (i Wd (b Wm Wm)) (b Wo Wo))
abbrev gU:=my 15 26 15
abbrev Wq:=b gU gU
abbrev Ex:=b gU Wq
abbrev nZ:=a r7 sR
abbrev n0:=y eB bG
abbrev Wr:=E 1 hA n0
abbrev Ws:=E 1 hA Wr
abbrev Wt:=a Ws fB
abbrev Wu:=my 5 8 4
abbrev Wv:=c cW cW
abbrev Ww:=i (e fI (b Wu Wu)) (i Wv Wv)
abbrev i2:=u a8 a8
abbrev u6:=v a8 j7
abbrev Wx:=a i2 u6
abbrev Wy:=c Wx Wx
abbrev Wz:=c Wy Wy
abbrev n1:=a c5 c5
abbrev WA:=my 5 26 9
abbrev n2:=my 6 26 15
abbrev WB:=my 3 26 9
abbrev Ey:=p n2 (d AT (b WB WB))
abbrev Ez:=b n2 n2
abbrev WC:=z (a Wz Wz) (z (d n1 (b WA WA)) (c Ey (b Ez Ez)))
abbrev WD:=F 6 (b (B 4 Ex (B 4 gU (q (q nZ (g Wt Wt)) (g Ww Ww)))) (b gU (b Ex Ex))) (z WC WC)
abbrev WE:=A 10 WD WD
abbrev EA:=my 5 6 1
abbrev WF:=b EA EA
abbrev EB:=v A6 WF
abbrev i3:=c mE mE
abbrev u7:=u i2 i3
abbrev u8:=my 6 7 2
abbrev WG:=u u7 u7
abbrev WH:=n u8 WG
abbrev EC:=mz 6 16 5
abbrev WI:=d QZ Qb
abbrev WJ:=b EC EC
abbrev WK:=n u7 WH
abbrev WL:=b uG uG
abbrev WM:=b uG (b WL WL)
abbrev WN:=d (k (l (c EB u7) WH) (c (B 2 EC (g WI WI)) (b WJ WJ))) (a WK (c (b (mz 6 18 5) (my 6 18 15)) (a WM WM)))
abbrev WO:=mz 4 31 1
abbrev ED:=mz 7 15 2
abbrev WP:=b ED ED
abbrev WQ:=my 5 16 9
abbrev WR:=b WQ (l bH (l c9 Ms))
abbrev EE:=mz 7 31 2
abbrev WS:=b EE EE
abbrev WT:=c (d OY (a (b WO WO) (a (e B9 mC) Wb))) (a (a (b ED (b WP WP)) (e WQ (c WR WR))) (b EE (b WS WS)))
abbrev WU:=B 6 (j WN WN) (m WT WT)
abbrev WV:=C 44 (D 20 (B 12 (A 4 (w (d (c (B 2 k2 (g rR rR)) i1) V8) (d V9 V8)) (B 2 Bj Bj)) (A 6 (m Wh Wh) (m Wp Wp))) WE) (D 24 WE (D 12 WU WU))
abbrev gV:=g aI kT
abbrev EF:=g gV gV
abbrev i4:=k RL EF
abbrev WW:=my 2 8 1
abbrev WX:=my 2 15 0
abbrev EG:=c WX WX
abbrev WY:=my 2 31 6
abbrev EH:=a (a (a a5 (c WW WW)) EG) (c WY WY)
abbrev WZ:=my 2 62 12
abbrev n3:=a aM aM
abbrev W0:=a n3 mS
abbrev W1:=mz 6 61 3
abbrev EI:=b W1 W1
abbrev W2:=b mK mK
abbrev EJ:=a (a aV cT) (a cT cT)
abbrev W3:=j (c EJ EJ) (a B6 sN)
abbrev W4:=mz 4 9 3
abbrev W5:=b W4 W4
abbrev W6:=a p4 (c W5 W5)
abbrev W7:=a (y s2 qE) Ru
abbrev W8:=my 2 123 120
abbrev EK:=b b7 AW
abbrev W9:=c bJ bJ
abbrev Xa:=u W9 W9
abbrev Xb:=n aH dJ
abbrev Xc:=a cP (a Xb Xb)
abbrev Xd:=e (my 3 31 11) Xc
abbrev Xe:=c Xd Xd
abbrev EL:=a tB tB
abbrev Xf:=a (e g8 a9) aD
abbrev EM:=g kS kS
abbrev EN:=y f8 f8
abbrev Xg:=a f8 gK
abbrev EO:=mz 7 61 5
abbrev EP:=e cV eA
abbrev gW:=l EP gN
abbrev EQ:=e gH (c gH gH)
abbrev Xh:=d aG (b AQ AQ)
abbrev Xi:=a A1 A1
abbrev Xj:=a Xi Xi
abbrev Xk:=a (a (b Xh Xh) (n gG (n iH (u mF mF)))) (c Xj Xj)
abbrev i5:=a (a b9 aF) bZ
abbrev Xl:=mz 6 62 3
abbrev Xm:=b (my 6 123 63) (a (d i5 i5) (b Xl Xl))
abbrev Xn:=mz 2 60 1
abbrev ER:=mz 2 30 1
abbrev Xo:=e (my 2 123 63) (a (c Xn Xn) (a (c ER ER) (a dM (a h2 tP))))
abbrev Xp:=k (g EL iK) (g iK iK)
abbrev i6:=my 3 62 31
abbrev n4:=c i6 c0
abbrev Xq:=my 7 26 12
abbrev Xr:=b Xq Xq
abbrev Xs:=i qD dE
abbrev ES:=b Et Et
abbrev Xt:=t Xr (a (i (i Xs ES) lP) (d cX cX))
abbrev ET:=n aU Bz
abbrev Xu:=l dA ET
abbrev Xv:=my 2 7 1
abbrev Xw:=a bI (c Xv Xv)
abbrev Xx:=c Xw Xw
abbrev Xy:=d f3 f3
abbrev Xz:=d bS SV
abbrev EU:=mz 13 15 6
abbrev EV:=b EU EU
abbrev XA:=b EV EV
abbrev EW:=my 2 5 4
abbrev XB:=a cB cB
abbrev XC:=n EW (e cM XB)
abbrev XD:=e (a (u (s Cj eO) t6) Ew) (b XC XC)
abbrev XE:=k XA (F 1 XD XD)
abbrev EX:=a aQ aQ
abbrev XF:=my 2 8 6
abbrev XG:=e XF lP
abbrev XH:=g EV (d (e qL (a EX EX)) (a XG XG))
abbrev EY:=e aT h7
abbrev EZ:=d bS EY
abbrev XI:=e fA aQ
abbrev XJ:=a gG (l XI hF)
abbrev XK:=v a0 (e a0 z5)
abbrev XL:=l j8 (l fF XK)
abbrev XM:=n aO cL
abbrev XN:=i (i Ws ES) XM
abbrev XO:=k (t XH XH) (q (a (i dR dR) (i Xy EZ)) (k (d XJ XL) (F 1 XN XN)))
abbrev XP:=B 21 (W (p (m (m i4 i4) (o (a EH (c WZ WZ)) (o (a W0 (a sX sX)) i4))) (m (a (b EI EI) (a W2 W2)) (c W3 (a (a (a W6 W6) sZ) (a W7 W7))))) (E 6 (c (o W8 (o W8 CJ)) (a (a (b (my 6 30 10) (c lW lW)) (a (a EK (u i3 i3)) (a Xa Xa))) (a Xe Xe))) (j (b (o (a EL (a tB cF)) (c (k (a Xf cA) (k iE EM)) (a EN Xg))) (b EO (b EO EO))) (c (a (j gW (a Cw bA)) EQ) (a Xk Xk))))) (B 15 (m (m Xm (o Xo (e Xp (a (a EN u5) (y Er u5))))) (m Xm (o (a (c (my 3 61 32) i5) n4) (c Xp Xo)))) (A 8 (A 4 (F 1 (B 1 Xt Xt) (b (i (i (e lO Xu) (d Xx Xx)) (i Xy Xz)) Wq)) (q XE XE)) (B 4 XO XO)))
abbrev XQ:=d Pc (e lN Pd)
abbrev E0:=mz 26 31 13
abbrev E1:=a (i XQ XQ) (b E0 (b E0 E0))
abbrev XR:=b Af Af
abbrev XS:=l (i Wr XR) q8
abbrev E2:=my 3 26 11
abbrev n5:=b E2 E2
abbrev XT:=a (j bM h1) gE
abbrev E3:=m n5 (d XT n5)
abbrev i7:=n aT r3
abbrev u9:=i i7 i7
abbrev XU:=b u9 u9
abbrev XV:=e (mr 2 13) bS
abbrev gX:=e aT g9
abbrev XW:=e (s XV XV) (b gX gX)
abbrev XX:=A 4 (b i7 i7) (F 2 XW XW)
abbrev n6:=mz 13 15 7
abbrev n7:=b n6 (b n6 n6)
abbrev XY:=my 3 16 13
abbrev E4:=mz 5 7 3
abbrev XZ:=e XY (a (b E4 (b E4 E4)) tN)
abbrev E5:=a bQ aK
abbrev E6:=mz 13 31 7
abbrev X0:=a (j n7 (m XZ (o E5 Sj))) (b E6 (b E6 E6))
abbrev X1:=p X0 X0
abbrev X2:=c hZ dN
abbrev E7:=y q1 bF
abbrev E8:=mz 3 8 2
abbrev n8:=E 1 QY Ra
abbrev E9:=g (D 2 l5 (E 2 Do E7)) (s E8 n8)
abbrev X3:=b gD hU
abbrev vA:=my 3 15 10
abbrev vB:=b vA hZ
abbrev vC:=mz 7 15 4
abbrev n9:=e aS q6
abbrev X4:=b vC n9
abbrev X5:=my 8 13 8
abbrev X6:=a (b X5 X5) kD
abbrev X7:=d lY Ab
abbrev X8:=F 1 X7 X7
abbrev X9:=b Bp Bp
abbrev Ya:=c X9 X9
abbrev Yb:=F 4 (b (i (m (d X2 X2) (d E9 X3)) (d (e vB X3) X4)) (d (b QI QL) (b X6 X6))) (b (F 2 X8 X8) (d Ya Ya))
abbrev Yc:=d cW cW
abbrev Yd:=i (l (l d4 (e EW (c fP fP))) (i Yc Yc)) PG
abbrev Ye:=my 2 12 7
abbrev Yf:=a n0 aR
abbrev vD:=e dC nL
abbrev Yg:=my 4 26 12
abbrev Yh:=my 8 26 12
abbrev dY:=e aJ c3
abbrev Fa:=b vC vC
abbrev Yi:=b vC Fa
abbrev Yj:=a Yi Yi
abbrev Yk:=a n7 n7
abbrev Yl:=d (e (b (d s6 s6) dY) (b Yj Yj)) (b Yk Yk)
abbrev Fb:=b gW gW
abbrev vE:=a fV fL
abbrev Ym:=u i2 i2
abbrev Yn:=b (my 4 5 5) (mz 4 5 4)
abbrev Fc:=n d3 Yn
abbrev Fd:=c Fc iD
abbrev Yo:=O 1 (u Ym Ym) (c (i S0 e9) (u Fd Fd))
abbrev Yp:=k (o Fb (b (G 3 aX (i vE aX)) (b Fa Fa))) (F 1 Yo Yo)
abbrev Yq:=c A0 k7
abbrev vF:=mz 5 15 2
abbrev vG:=e AJ dO
abbrev i8:=b vF (a vG (l b5 vG))
abbrev Yr:=t (l i3 (n (u Yq Yq) (i i3 i3))) (e (a VR hI) (b vF i8))
abbrev Ys:=B 1 Yr Yr
abbrev Yt:=mz 13 16 8
abbrev Fe:=i kD kD
abbrev Yu:=i (b Yt Yt) Fe
abbrev Ff:=b Yu Yu
abbrev Fg:=B 4 (C 5 Yp Yp) (i (F 2 Ys Ys) (b Ff Ff))
abbrev Yv:=D 45 XP (A 28 (A 14 (b (F 1 (F 1 Yd Yd) (d (d (a (E 1 Ye Yf) vD) (b Yg Yg)) (b Yh Yh))) (b Yl Yl)) Fg) (A 14 Fg Fg))
abbrev vH:=mr 2 26
abbrev Yw:=a dR dR
abbrev Yx:=my 4 26 13
abbrev oA:=b Yx Yx
abbrev Yy:=b cX cX
abbrev Yz:=e g8 a1
abbrev Fh:=g gG Yz
abbrev YA:=B 2 (i (d (e vH u4) (a h7 h7)) u9) (F 2 XU (q (b Yw Yw) (q (c oA oA) (k Yy (s Fh Fh)))))
abbrev Fi:=c O5 rP
abbrev YB:=mz 6 8 1
abbrev YC:=i aX aX
abbrev vI:=l bH (l c9 ET)
abbrev Fj:=mz 5 15 3
abbrev vJ:=b Fj Fj
abbrev gY:=b Fj vJ
abbrev Fk:=mz 8 8 1
abbrev Fl:=b Fk Fk
abbrev Fm:=b Fl Fl
abbrev Fn:=b n7 n7
abbrev YD:=b n6 Fn
abbrev YE:=c YD YD
abbrev YF:=c bN lN
abbrev oB:=mz 7 7 3
abbrev Fo:=my 5 7 2
abbrev Fp:=b oB (i cW (b Fo Fo))
abbrev YG:=l AW Fp
abbrev YH:=v (b iY (b iY YG)) (c iZ iZ)
abbrev Fq:=c q5 q5
abbrev YI:=d sC (i k7 b3)
abbrev YJ:=mz 7 7 2
abbrev Fr:=mz 7 13 3
abbrev YK:=b Fr (b Fr Fr)
abbrev YL:=s Fq (c (l YI (b YJ YJ)) (b YK YK))
abbrev YM:=L 1 YL YL
abbrev YN:=F 4 (b (m (D 4 (d YF YF) (k Bh Bh)) V9) (i YH YH)) (L 2 YM YM)
abbrev YO:=s cU cU
abbrev oC:=E 2 cU YO
abbrev Fs:=a oC bU
abbrev YP:=my 8 26 13
abbrev YQ:=b YP YP
abbrev Ft:=w u9 (d (d (o sA (a Fs aL)) oA) YQ)
abbrev YR:=p (mz 26 31 15) Ft
abbrev YS:=p YR YR
abbrev Fu:=mz 26 62 15
abbrev YT:=mz 3 14 1
abbrev YU:=b YT YT
abbrev Fv:=d aA YU
abbrev vK:=O 1 Bb (u dD Qc)
abbrev YV:=n fA dA
abbrev Fw:=i lE rL
abbrev YW:=l XI Pq
abbrev vL:=b hK dI
abbrev YX:=mz 14 15 6
abbrev Fx:=mz 6 8 3
abbrev YY:=b Fx Fx
abbrev YZ:=a rM YY
abbrev Y0:=y bR p9
abbrev Y1:=d Y0 Y0
abbrev Y2:=F 1 (d YZ YZ) (i (d (T 1 bR Aj) (a aX (b u8 u8))) (d Y1 Y1))
abbrev Y3:=B 10 (A 6 YS YS) (B 10 (b Fu (b Fu Fu)) (B 6 (k (t (g (d kZ Fv) (i (i (i vK YV) Fw) (d YW YW))) (a (d (d (a AM vL) (c CF CF)) RQ) (b YX YX))) (F 1 Y2 Y2)) (j Ft Ft)))
abbrev pX0:=I 336 (I 170 (I 85 (I 40 pXF (N VE)) (N (U (D 45 VE (B 21 Va (C 10 (D 6 (b (q (s (D 2 (my 2 106 83) (g VG VG)) nR) (s nR nR)) (a VK VK)) (z VT VT)) (A 5 V7 V7))))))) (N (U (F 85 WV WV)))) (N (U (V (C 168 (C 87 (D 39 XP (A 26 (B 13 (b E1 E1) (B 13 E1 (A 8 (i (B 5 gU (B 5 gU (m (g XS XS) E3))) XU) (C 4 XX XX)))) (B 14 (x X1 X1) (A 7 Yb Yb)))) Yv) (C 87 (A 44 (A 22 (D 9 (p YA YA) (i (b (x (c (p k4 qX) i1) (j Fi Fi)) (i (n h7 (b (d (l MP (b YB YB)) (n aO YC)) (b kI kI))) (c (e vI (c gY gY)) (n (X 56 0 0 (V Fl) Fm) (u Fm (X 56 0 0 (V Fk) Fm)))))) (u YE YE))) (D 11 YN YN)) (D 22 Y3 Y3)) Yv)))))
lemma pX1:M 3 3 1 0 1 0 4 1 0 0 211:=R rfl
lemma pX2:M 3 3 1 0 0 1 4 1 0 0 212:=R rfl
lemma pX3:M 3 3 1 0 1 0 4 1 0 0 213:=R rfl
lemma pX4:M 3 3 1 0 0 1 4 1 0 0 214:=R rfl
lemma pX5:M 3 3 1 0 1 0 4 1 0 0 215:=R rfl
lemma pX6:M 3 3 1 0 0 1 4 1 0 0 216:=R rfl
lemma pX7:M 3 3 1 0 1 0 4 1 0 0 217:=R rfl
lemma pX8:M 3 3 1 0 0 1 4 1 0 0 218:=R rfl
lemma pX9:M 3 3 1 0 0 1 4 1 0 0 219:=R rfl
lemma pYA:M 3 3 1 0 1 0 4 1 0 0 220:=R rfl
lemma pYB:M 3 3 1 0 0 1 4 1 0 0 221:=R rfl
lemma pYC:M 3 3 1 0 1 0 4 1 0 0 222:=R rfl
lemma pYD:M 3 3 1 0 0 1 4 1 0 0 223:=R rfl
lemma pYE:M 3 3 1 0 0 1 4 1 0 0 224:=R rfl
lemma pYF:M 3 3 1 0 1 0 4 1 0 0 225:=R rfl
lemma pYG:M 3 3 1 0 0 1 4 1 0 0 226:=R rfl
lemma pYH:M 3 3 1 0 1 0 4 1 0 0 227:=R rfl
lemma pYI:M 3 3 1 0 0 1 4 1 0 0 228:=R rfl
lemma pYJ:M 3 3 1 0 0 1 4 1 0 0 229:=R rfl
lemma pYK:M 3 3 1 0 1 0 4 1 0 0 230:=R rfl
lemma pYL:M 3 3 1 0 0 1 4 1 0 0 231:=R rfl
lemma pYM:M 3 3 1 0 0 1 4 1 0 0 232:=R rfl
lemma pYN:M 3 3 1 0 1 0 4 1 0 0 233:=R rfl
lemma pYO:M 3 3 1 0 0 1 4 1 0 0 234:=R rfl
lemma pYP:M 3 3 1 0 1 0 4 1 0 0 235:=R rfl
lemma pYQ:M 3 3 1 0 0 1 4 1 0 0 236:=R rfl
lemma pYR:M 3 3 1 0 0 1 4 1 0 0 237:=R rfl
lemma pYS:M 3 3 1 0 1 0 4 1 0 0 238:=R rfl
lemma pYT:M 3 3 1 0 0 1 4 1 0 0 239:=R rfl
lemma pYU:M 3 3 1 0 1 0 4 1 0 0 240:=R rfl
lemma pYV:M 3 3 1 0 0 1 4 1 0 0 241:=R rfl
lemma pYW:M 3 3 1 0 0 1 4 1 0 0 242:=R rfl
lemma pYX:M 3 3 1 0 1 0 4 1 0 0 243:=R rfl
lemma pYY:M 3 3 1 0 0 1 4 1 0 0 244:=R rfl
lemma pYZ:M 3 3 1 0 0 1 4 1 0 0 245:=R rfl
lemma pY0:M 3 3 1 0 1 0 4 1 0 0 246:=R rfl
lemma pY1:M 3 3 1 0 0 1 4 1 0 0 247:=R rfl
lemma pY2:M 3 3 1 0 1 0 4 1 0 0 248:=R rfl
lemma pY3:M 3 3 1 0 0 1 4 1 0 0 249:=R rfl
lemma pY4:M 3 3 1 0 0 1 4 1 0 0 250:=R rfl
lemma pY5:M 3 3 1 0 1 0 4 1 0 0 251:=R rfl
lemma pY6:M 3 3 1 0 0 1 4 1 0 0 252:=R rfl
lemma pY7:M 3 3 1 0 1 0 4 1 0 0 253:=R rfl
lemma pY8:M 3 3 1 0 0 1 4 1 0 0 254:=R rfl
lemma pY9:M 3 3 1 0 0 1 4 1 0 0 255:=R rfl
lemma pZA:M 3 3 1 0 1 0 4 1 0 0 256:=R rfl
lemma pZB:M 3 3 1 0 0 1 4 1 0 0 257:=R rfl
lemma pZC:M 3 3 1 0 0 1 4 1 0 0 258:=R rfl
lemma pZD:M 3 3 1 0 1 0 4 1 0 0 259:=R rfl
lemma pZE:M 3 3 1 0 0 1 4 1 0 0 260:=R rfl
lemma pZF:M 3 3 1 0 1 0 4 1 0 0 261:=R rfl
lemma pZG:M 3 3 1 0 0 1 4 1 0 0 262:=R rfl
lemma pZH:M 3 3 1 0 0 1 4 1 0 0 263:=R rfl
lemma pZI:M 3 3 1 0 1 0 4 1 0 0 264:=R rfl
lemma pZJ:M 3 3 1 0 0 1 4 1 0 0 265:=R rfl
lemma pZK:M 3 3 1 0 1 0 4 1 0 0 266:=R rfl
lemma pZL:M 3 3 1 0 0 1 4 1 0 0 267:=R rfl
lemma pZM:M 3 3 1 0 0 1 4 1 0 0 268:=R rfl
lemma pZN:M 3 3 1 0 1 0 4 1 0 0 269:=R rfl
lemma pZO:M 3 3 1 0 0 1 4 1 0 0 270:=R rfl
lemma pZP:M 3 3 1 0 0 1 4 1 0 0 271:=R rfl
lemma pZQ:M 3 3 1 0 1 0 4 1 0 0 272:=R rfl
lemma pZR:M 3 3 1 0 0 1 4 1 0 0 273:=R rfl
lemma pZS:M 3 3 1 0 1 0 4 1 0 0 274:=R rfl
lemma pZT:M 3 3 1 0 0 1 4 1 0 0 275:=R rfl
lemma pZU:M 3 3 1 0 0 1 4 1 0 0 276:=R rfl
lemma pZV:M 3 3 1 0 1 0 4 1 0 0 277:=R rfl
lemma pZW:M 3 3 1 0 0 1 4 1 0 0 278:=R rfl
lemma pZX:M 3 3 1 0 1 0 4 1 0 0 279:=R rfl
lemma pZY:M 3 3 1 0 0 1 4 1 0 0 280:=R rfl
lemma pZZ:M 3 3 1 0 0 1 4 1 0 0 281:=R rfl
lemma pZ0:M 3 3 1 0 1 0 4 1 0 0 282:=R rfl
lemma pZ1:M 3 3 1 0 0 1 4 1 0 0 283:=R rfl
lemma pZ2:M 3 3 1 0 0 1 4 1 0 0 284:=R rfl
lemma pZ3:M 3 3 1 0 1 0 4 1 0 0 285:=R rfl
lemma pZ4:M 3 3 1 0 0 1 4 1 0 0 286:=R rfl
lemma pZ5:M 3 3 1 0 1 0 4 1 0 0 287:=R rfl
lemma pZ6:M 3 3 1 0 0 1 4 1 0 0 288:=R rfl
lemma pZ7:M 3 3 1 0 0 1 4 1 0 0 289:=R rfl
lemma pZ8:M 3 3 1 0 1 0 4 1 0 0 290:=R rfl
lemma pZ9:M 3 3 1 0 0 1 4 1 0 0 291:=R rfl
lemma p0A:M 3 3 1 0 1 0 4 1 0 0 292:=R rfl
lemma p0B:M 3 3 1 0 0 1 4 1 0 0 293:=R rfl
lemma p0C:M 3 3 1 0 0 1 4 1 0 0 294:=R rfl
lemma p0D:M 3 3 1 0 1 0 4 1 0 0 295:=R rfl
lemma p0E:M 3 3 1 0 0 1 4 1 0 0 296:=R rfl
lemma p0F:M 3 3 1 0 0 1 4 1 0 0 297:=R rfl
lemma p0G:M 3 3 1 0 1 0 4 1 0 0 298:=R rfl
lemma p0H:M 3 3 1 0 0 1 4 1 0 0 299:=R rfl
lemma p0I:M 3 3 1 0 1 0 4 1 0 0 300:=R rfl
lemma p0J:M 3 3 1 0 0 1 4 1 0 0 301:=R rfl
lemma p0K:M 3 3 1 0 1 0 4 1 0 0 302:=R rfl
lemma p0L:M 3 3 1 0 0 1 4 1 0 0 303:=R rfl
lemma p0M:M 3 3 1 0 0 1 4 1 0 0 304:=R rfl
lemma p0N:M 3 3 1 0 1 0 4 1 0 0 305:=R rfl
lemma p0O:M 3 3 1 0 0 1 4 1 0 0 306:=R rfl
lemma p0P:M 3 3 1 0 1 0 4 1 0 0 307:=R rfl
lemma p0Q:M 3 3 1 0 0 1 4 1 0 0 308:=R rfl
lemma p0R:M 3 3 1 0 1 0 4 1 0 0 309:=R rfl
lemma p0S:M 3 3 1 0 0 1 4 1 0 0 310:=R rfl
lemma p0T:M 3 3 1 0 0 1 4 1 0 0 311:=R rfl
lemma p0U:M 3 3 1 0 1 0 4 1 0 0 312:=R rfl
lemma p0V:M 3 3 1 0 0 1 4 1 0 0 313:=R rfl
lemma p0W:M 3 3 1 0 1 0 4 1 0 0 314:=R rfl
lemma p0X:M 3 3 1 0 0 1 4 1 0 0 315:=R rfl
lemma p0Y:M 3 3 1 0 0 1 4 1 0 0 316:=R rfl
lemma p0Z:M 3 3 1 0 1 0 4 1 0 0 317:=R rfl
lemma p00:M 3 3 1 0 0 1 4 1 0 0 318:=R rfl
lemma p01:M 3 3 1 0 1 0 4 1 0 0 319:=R rfl
lemma p02:M 3 3 1 0 0 1 4 1 0 0 320:=R rfl
lemma p03:M 3 3 1 0 0 1 4 1 0 0 321:=R rfl
lemma p04:M 3 3 1 0 1 0 4 1 0 0 322:=R rfl
lemma p05:M 3 3 1 0 0 1 4 1 0 0 323:=R rfl
lemma p06:M 3 3 1 0 0 1 4 1 0 0 324:=R rfl
lemma p07:M 3 3 1 0 1 0 4 1 0 0 325:=R rfl
lemma p08:M 3 3 1 0 0 1 4 1 0 0 326:=R rfl
lemma p09:M 3 3 1 0 1 0 4 1 0 0 327:=R rfl
lemma p1A:M 3 3 1 0 0 1 4 1 0 0 328:=R rfl
lemma p1B:M 3 3 1 0 0 1 4 1 0 0 329:=R rfl
lemma p1C:M 3 3 1 0 1 0 4 1 0 0 330:=R rfl
lemma p1D:M 3 3 1 0 0 1 4 1 0 0 331:=R rfl
lemma p1E:M 3 3 1 0 1 0 4 1 0 0 332:=R rfl
lemma p1F:M 3 3 1 0 0 1 4 1 0 0 333:=R rfl
lemma p1G:M 3 3 1 0 0 1 4 1 0 0 334:=R rfl
lemma p1H:M 3 3 1 0 1 0 4 1 0 0 335:=R rfl
lemma p1I:M 3 3 1 0 0 1 4 1 0 0 336:=R rfl
lemma p1J:M 3 3 1 0 0 1 4 1 0 0 337:=R rfl
lemma p1K:M 3 3 1 0 1 0 4 1 0 0 338:=R rfl
lemma p1L:M 3 3 1 0 0 1 4 1 0 0 339:=R rfl
lemma p1M:M 3 3 1 0 1 0 4 1 0 0 340:=R rfl
lemma p1N:M 3 3 1 0 0 1 4 1 0 0 341:=R rfl
lemma p1O:M 3 3 1 0 0 1 4 1 0 0 342:=R rfl
lemma p1P:M 3 3 1 0 1 0 4 1 0 0 343:=R rfl
lemma p1Q:M 3 3 1 0 0 1 4 1 0 0 344:=R rfl
lemma p1R:M 3 3 1 0 1 0 4 1 0 0 345:=R rfl
lemma p1S:M 3 3 1 0 0 1 4 1 0 0 346:=R rfl
lemma p1T:M 3 3 1 0 0 1 4 1 0 0 347:=R rfl
lemma p1U:M 3 3 1 0 1 0 4 1 0 0 348:=R rfl
lemma p1V:M 3 3 1 0 0 1 4 1 0 0 349:=R rfl
lemma p1W:M 3 3 1 0 0 1 4 1 0 0 350:=R rfl
lemma p1X:M 3 3 1 0 1 0 4 1 0 0 351:=R rfl
lemma p1Y:M 3 3 1 0 0 1 4 1 0 0 352:=R rfl
lemma p1Z:M 3 3 1 0 1 0 4 1 0 0 353:=R rfl
lemma p10:M 3 3 1 0 0 1 4 1 0 0 354:=R rfl
lemma p11:M 3 3 1 0 1 0 4 1 0 0 355:=R rfl
lemma p12:M 3 3 1 0 0 1 4 1 0 0 356:=R rfl
lemma p13:M 3 3 1 0 0 1 4 1 0 0 357:=R rfl
lemma p14:M 3 3 1 0 1 0 4 1 0 0 358:=R rfl
lemma p15:M 3 3 1 0 0 1 4 1 0 0 359:=R rfl
lemma p16:M 3 3 1 0 1 0 4 1 0 0 360:=R rfl
lemma p17:M 3 3 1 0 0 1 4 1 0 0 361:=R rfl
lemma p18:M 3 3 1 0 1 0 4 1 0 0 362:=R rfl
lemma p19:M 3 3 1 0 0 1 4 1 0 0 363:=R rfl
lemma p2A:M 3 3 1 0 0 1 4 1 0 0 364:=R rfl
lemma p2B:M 3 3 1 0 1 0 4 1 0 0 365:=R rfl
lemma p2C:M 3 3 1 0 0 1 4 1 0 0 366:=R rfl
lemma p2D:M 3 3 1 0 1 0 4 1 0 0 367:=R rfl
lemma p2E:M 3 3 1 0 0 1 4 1 0 0 368:=R rfl
lemma p2F:M 3 3 1 0 0 1 4 1 0 0 369:=R rfl
lemma p2G:M 3 3 1 0 1 0 4 1 0 0 370:=R rfl
lemma p2H:M 3 3 1 0 0 1 4 1 0 0 371:=R rfl
lemma p2I:M 3 3 1 0 1 0 4 1 0 0 372:=R rfl
lemma p2J:M 3 3 1 0 0 1 4 1 0 0 373:=R rfl
lemma p2K:M 3 3 1 0 0 1 4 1 0 0 374:=R rfl
lemma p2L:M 3 3 1 0 1 0 4 1 0 0 375:=R rfl
lemma p2M:M 3 3 1 0 0 1 4 1 0 0 376:=R rfl
lemma p2N:M 3 3 1 0 0 1 4 1 0 0 377:=R rfl
lemma p2O:M 3 3 1 0 1 0 4 1 0 0 378:=R rfl
lemma p2P:M 3 3 1 0 0 1 4 1 0 0 379:=R rfl
lemma p2Q:M 3 3 1 0 1 0 4 1 0 0 380:=R rfl
lemma p2R:M 3 3 1 0 0 1 4 1 0 0 381:=R rfl
lemma p2S:M 3 3 1 0 0 1 4 1 0 0 382:=R rfl
lemma p2T:M 3 3 1 0 1 0 4 1 0 0 383:=R rfl
lemma p2U:M 3 3 1 0 0 1 4 1 0 0 384:=R rfl
lemma p2V:M 3 3 1 0 1 0 4 1 0 0 385:=R rfl
lemma p2W:M 3 3 1 0 0 1 4 1 0 0 386:=R rfl
lemma p2X:M 3 3 1 0 0 1 4 1 0 0 387:=R rfl
lemma p2Y:M 3 3 1 0 1 0 4 1 0 0 388:=R rfl
lemma p2Z:M 3 3 1 0 0 1 4 1 0 0 389:=R rfl
lemma p20:M 3 3 1 0 0 1 4 1 0 0 390:=R rfl
lemma p21:M 3 3 1 0 1 0 4 1 0 0 391:=R rfl
lemma p22:M 3 3 1 0 0 1 4 1 0 0 392:=R rfl
lemma p23:M 3 3 1 0 1 0 4 1 0 0 393:=R rfl
lemma p24:M 3 3 1 0 0 1 4 1 0 0 394:=R rfl
lemma p25:M 3 3 1 0 0 1 4 1 0 0 395:=R rfl
lemma p26:M 3 3 1 0 1 0 4 1 0 0 396:=R rfl
lemma p27:M 3 3 1 0 0 1 4 1 0 0 397:=R rfl
lemma p28:M 3 3 1 0 1 0 4 1 0 0 398:=R rfl
lemma p29:M 3 3 1 0 0 1 4 1 0 0 399:=R rfl
lemma p3A:M 3 3 1 0 0 1 4 1 0 0 400:=R rfl
lemma p3B:M 3 3 1 0 1 0 4 1 0 0 401:=R rfl
lemma p3C:M 3 3 1 0 0 1 4 1 0 0 402:=R rfl
lemma p3D:M 3 3 1 0 0 1 4 1 0 0 403:=R rfl
lemma p3E:M 3 3 1 0 1 0 4 1 0 0 404:=R rfl
lemma p3F:M 3 3 1 0 0 1 4 1 0 0 405:=R rfl
lemma p3G:M 3 3 1 0 1 0 4 1 0 0 406:=R rfl
lemma p3H:M 3 3 1 0 0 1 4 1 0 0 407:=R rfl
lemma p3I:M 3 3 1 0 1 0 4 1 0 0 408:=R rfl
lemma p3J:M 3 3 1 0 0 1 4 1 0 0 409:=R rfl
lemma p3K:M 3 3 1 0 0 1 4 1 0 0 410:=R rfl
lemma p3L:M 3 3 1 0 1 0 4 1 0 0 411:=R rfl
lemma p3M:M 3 3 1 0 0 1 4 1 0 0 412:=R rfl
lemma p3N:M 3 3 1 0 1 0 4 1 0 0 413:=R rfl
lemma p3O:M 3 3 1 0 0 1 4 1 0 0 414:=R rfl
lemma p3P:M 3 3 1 0 1 0 4 1 0 0 415:=R rfl
lemma p3Q:M 3 3 1 0 0 1 4 1 0 0 416:=R rfl
lemma p3R:M 3 3 1 0 0 1 4 1 0 0 417:=R rfl
lemma p3S:M 3 3 1 0 1 0 4 1 0 0 418:=R rfl
lemma p3T:M 3 3 1 0 0 1 4 1 0 0 419:=R rfl
lemma p3U:M 3 3 1 0 1 0 4 1 0 0 420:=R rfl
lemma p3V:M 3 3 1 0 0 1 4 1 0 0 421:=R rfl
abbrev Fy:=a (y uS bB) nU
abbrev vM:=a uQ uQ
abbrev vN:=a vM gR
abbrev oD:=a Fy vN
abbrev dZ:=a f4 f4
abbrev Y4:=g bB l3
abbrev Fz:=g dZ Y4
abbrev FA:=a Fz vN
abbrev FB:=s (my 2 211 192) (g oD FA)
abbrev FC:=my 3 105 84
abbrev Y5:=my 2 52 8
abbrev Y6:=my 2 26 5
abbrev FD:=mz 3 105 1
abbrev Y7:=my 3 105 35
abbrev Y8:=b FD Y7
abbrev Y9:=n aH SU
abbrev FE:=v Y9 (X 42 0 0 (V qC) kG)
abbrev FF:=my 3 5 0
abbrev Za:=Z 0 0 0 (U (V (U aY))) (c FF (b FF FF))
abbrev Zb:=a FE (l (v Za mF) FE)
abbrev Zc:=my 3 5 3
abbrev Zd:=B 1 Zc By
abbrev Ze:=a Zd (c dI vL)
abbrev Zf:=b fY fY
abbrev Zg:=c Zf Zf
abbrev FG:=my 3 27 9
abbrev FH:=b Ej FG
abbrev FI:=my 3 27 6
abbrev Zh:=a aZ aK
abbrev oE:=a Zh Zh
abbrev FJ:=my 3 14 14
abbrev gZ:=b (mz 3 14 3) FJ
abbrev Zi:=a D0 (a oE (a cQ gZ))
abbrev FK:=b FC Zi
abbrev Zj:=a Rn Rs
abbrev Zk:=b lM (d eY eY)
abbrev vO:=g hW (e g8 bU)
abbrev oF:=d iB iB
abbrev Zl:=b nH oF
abbrev FL:=a iX iX
abbrev Zm:=mz 4 26 2
abbrev vP:=b Zm Zm
abbrev Zn:=q (a FL uD) (B 2 (my 4 53 28) (k vP (k gS (g mT mT))))
abbrev Zo:=mz 13 26 6
abbrev FM:=b Zo Zo
abbrev Zp:=b FM FM
abbrev Zq:=d Zp Zp
abbrev vQ:=mz 13 13 6
abbrev vR:=b vQ vQ
abbrev FN:=b vR vR
abbrev Zr:=i FN FN
abbrev Zs:=p n2 Ey
abbrev FO:=c AG AG
abbrev Zt:=i kX FO
abbrev vS:=c kW kW
abbrev Zu:=i vS vS
abbrev FP:=a (l (b Zt Zt) (b Zu Zu)) (b dR dR)
abbrev Zv:=my 3 26 12
abbrev FQ:=i iR fL
abbrev FR:=d (m (b Zv Zv) (g (t rI rI) (a FQ cS))) Xr
abbrev FS:=A 6 Zq (F 6 Zr (p FR FR))
abbrev Zw:=mz 26 26 12
abbrev Zx:=b Zw Zw
abbrev Zy:=my 13 26 12
abbrev Zz:=b Zy Zy
abbrev FT:=E 1 Ei sC
abbrev FU:=n aO XM
abbrev ZA:=d (d (a FT t1) sR) (l h5 FU)
abbrev ZB:=j (k Zx (F 2 Zz (F 1 ZA ZA))) (j Zx (w Zz FR))
abbrev p33:=I 19 (J 9 (J 1 (J 1 (f (f (f (f (f (f (f pX1 pX2) (f pX3 (f pX4 (f pX5 pX6)))) (f (f pX7 pX8) (f pX9 (f pYA (f pYB (f pYC pYD)))))) (f (f pYE (f pYF (f pYG (f pYH pYI)))) (f (f pYJ (f pYK pYL)) (f pYM (f pYN (f pYO (f pYP pYQ))))))) (f (f (f pYR (f pYS (f pYT (f pYU pYV)))) (f (f pYW (f pYX pYY)) (f pYZ (f pY0 (f pY1 (f pY2 pY3)))))) (f (f pY4 (f pY5 (f pY6 (f pY7 pY8)))) (f (f pY9 (f pZA pZB)) (f pZC (f pZD (f pZE (f pZF pZG)))))))) (f (f (f (f pZH (f pZI (f pZJ (f pZK pZL)))) (f (f pZM (f pZN pZO)) (f pZP (f pZQ (f pZR (f pZS pZT)))))) (f (f pZU (f pZV (f pZW (f pZX pZY)))) (f (f pZZ (f pZ0 pZ1)) (f pZ2 (f pZ3 (f pZ4 (f pZ5 pZ6))))))) (f (f (f pZ7 (f pZ8 (f pZ9 (f p0A p0B)))) (f (f p0C (f p0D p0E)) (f p0F (f p0G (f p0H (f p0I p0J)))))) (f (f (f p0K p0L) (f p0M (f p0N (f p0O (f p0P p0Q))))) (f (f p0R p0S) (f p0T (f p0U (f p0V (f p0W p0X))))))))) (f (f (f (f (f p0Y (f p0Z (f p00 (f p01 p02)))) (f (f p03 (f p04 p05)) (f p06 (f p07 (f p08 (f p09 p1A)))))) (f (f p1B (f p1C (f p1D (f p1E p1F)))) (f (f p1G (f p1H p1I)) (f p1J (f p1K (f p1L (f p1M p1N))))))) (f (f (f p1O (f p1P (f p1Q (f p1R p1S)))) (f (f p1T (f p1U p1V)) (f p1W (f p1X (f p1Y (f p1Z p10)))))) (f (f (f p11 p12) (f p13 (f p14 (f p15 (f p16 p17))))) (f (f p18 p19) (f p2A (f p2B (f p2C (f p2D p2E)))))))) (f (f (f (f p2F (f p2G (f p2H (f p2I p2J)))) (f (f p2K (f p2L p2M)) (f p2N (f p2O (f p2P (f p2Q p2R)))))) (f (f p2S (f p2T (f p2U (f p2V p2W)))) (f (f p2X (f p2Y p2Z)) (f p20 (f p21 (f p22 (f p23 p24))))))) (f (f (f p25 (f p26 (f p27 (f p28 p29)))) (f (f p3A (f p3B p3C)) (f p3D (f p3E (f p3F (f p3G p3H)))))) (f (f (f p3I p3J) (f p3K (f p3L (f p3M (f p3N p3O))))) (f (f p3P p3Q) (f p3R (f p3S (f p3T (f p3U p3V)))))))))) (N (U (s (my 3 211 89) FB)))) (N (g (e FC (e FC (b (my 5 105 28) (e (a (c Y5 Y5) (a (c Y6 Y6) En)) Y8)))) (a (g Zb (g (n Y9 FE) (e Ze (a Zg Zg)))) (a Zb (e (my 3 27 21) (c (c FG FH) (c FI (b FI FI))))))))) (N (C 7 (B 2 (my 6 211 89) (t FB FB)) (A 4 (o FK (k (a (a tS Zj) Zk) (g (a (B 1 DX vO) Zj) (a tS Zl)))) (k Zn Zn))))) (N (A 10 (A 6 (j Zq (w Zr (d Zs FP))) FS) (B 5 ZB ZB)))
abbrev FV:=a b9 b9
abbrev oG:=a aB FV
abbrev ZC:=a h1 aV
abbrev ZD:=j b9 ZC
abbrev ZE:=j aB ZD
abbrev cG:=a aB aB
abbrev ZF:=a aB (a dL gZ)
abbrev ZG:=a cG ZF
abbrev ZH:=my 2 52 4
abbrev ZI:=my 2 26 2
abbrev ZJ:=c ZI ZI
abbrev FW:=a bI pY
abbrev ZK:=a (c ZH ZH) (a ZJ (a FW EG))
abbrev oH:=a dZ dZ
abbrev ZL:=a bB iB
abbrev ZM:=a bP ZL
abbrev g0:=a oH ZM
abbrev ZN:=d (d (j oG ZE) ZG) (e ZK (e g0 ZG))
abbrev oI:=d aB Eh
abbrev ZO:=mz 7 26 3
abbrev vT:=d oI (b ZO ZO)
abbrev ZP:=k vT (d (e (g lY l3) V1) (e En PZ))
abbrev ZQ:=my 15 26 11
abbrev i9:=d a2 a2
abbrev ZR:=o D5 (j dK (d ZC nI))
abbrev ZS:=my 12 13 5
abbrev ZT:=my 2 9 6
abbrev ZU:=d h2 h2
abbrev ZV:=A 7 (m ZN ZN) (j (q ZP ZP) (j (i (d (a (a kA kA) OL) OK) (b ZQ ZQ)) (d (m (a dK (a i9 i9)) ZR) (l (b ZS ZS) (i Ab (i (e ZT (e ZT Dp)) (d ZU ZU)))))))
abbrev ZW:=B 13 ZV ZV
abbrev vU:=a FV FV
abbrev eZ:=a aB cC
abbrev d0:=a vU eZ
abbrev oJ:=b (mz 3 52 3) (my 3 52 52)
abbrev ZX:=a aL aA
abbrev ZY:=a a4 ZX
abbrev FX:=a oJ ZY
abbrev ZZ:=my 2 14 2
abbrev Z0:=a FW (c ZZ ZZ)
abbrev Z1:=my 2 26 3
abbrev Z2:=a Z0 (c Z1 Z1)
abbrev Z3:=my 2 53 4
abbrev Z4:=c Z3 Z3
abbrev Z5:=b (mz 5 105 2) (e (a Z2 Z4) d0)
abbrev Z6:=my 6 105 21
abbrev Z7:=my 2 26 0
abbrev Z8:=my 2 53 0
abbrev Z9:=a (a Z0 (c Z7 Z7)) (c Z8 Z8)
abbrev paA:=mz 2 52 1
abbrev paB:=c paA paA
abbrev e0:=a paB ZM
abbrev paC:=c Z9 e0
abbrev paD:=mz 3 26 2
abbrev paE:=mz 3 14 2
abbrev vV:=c lM Zk
abbrev vW:=c kO kP
abbrev oK:=n j6 D7
abbrev paF:=n eK oK
abbrev paG:=g vW paF
abbrev paH:=c iS DV
abbrev paI:=g l4 paH
abbrev FY:=k paI (D 2 DY (g iS iS))
abbrev FZ:=c d2 aH
abbrev F0:=c kQ dG
abbrev F1:=b vQ vR
abbrev vX:=mz 13 53 6
abbrev vY:=b vX vX
abbrev vZ:=mz 6 6 6
abbrev paJ:=w h3 h3
abbrev v0:=b vQ FN
abbrev paK:=my 3 105 95
abbrev oL:=a gE gE
abbrev F2:=l eB b5
abbrev paL:=g F2 F2
abbrev F3:=k gE paL
abbrev jA:=a oL oL
abbrev paM:=b paK (a jA gQ)
abbrev paN:=a oI oI
abbrev jB:=n bK bC
abbrev g1:=c EW fP
abbrev paO:=c jB g1
abbrev paP:=b OT Bc
abbrev paQ:=b (mz 7 26 7) (my 7 26 26)
abbrev F4:=a l9 paQ
abbrev paR:=my 7 53 53
abbrev paS:=b (mz 7 53 7) paR
abbrev paT:=a SI cA
abbrev paU:=a paT paT
abbrev paV:=a h1 hY
abbrev paW:=j aL paV
abbrev paX:=g bP Y4
abbrev paY:=g (a (a lO bB) bP) paX
abbrev paZ:=a AM a1
abbrev pa0:=t paZ paZ
abbrev e1:=a b5 a3
abbrev F5:=d e1 e1
abbrev pa1:=my 2 9 0
abbrev pa2:=my 2 105 98
abbrev v1:=a bP gR
abbrev oM:=a oH v1
abbrev F6:=e pa2 (c oM oM)
abbrev F7:=d (c pa2 oM) (d F6 F6)
abbrev pa3:=mz 6 53 3
abbrev v2:=b pa3 pa3
abbrev pa4:=b v2 v2
abbrev v3:=my 2 53 35
abbrev pa5:=a lO c5
abbrev pa6:=q (c (j (a rQ rQ) (j rQ (p hO Qa))) pa4) (D 2 pa4 (B 2 v2 (E 2 v3 (E 2 v3 (E 2 v3 (E 2 v3 (g pa5 VF)))))))
abbrev pa7:=my 15 53 47
abbrev pa8:=b (mz 5 26 5) (my 5 26 26)
abbrev pa9:=b (my 6 7 7) (mz 6 7 6)
abbrev jC:=o a6 oC
abbrev pbA:=j pa9 (i jC cB)
abbrev pbB:=j (d (e dS pa8) (a tO tO)) (i (m (b Cg mD) (m bY pbA)) SE)
abbrev pbC:=d rD (d hU hU)
abbrev pbD:=a (i pbC pbC) C8
abbrev pbE:=b pbB pbD
abbrev pbF:=p (p pa7 pbB) pbE
abbrev pbG:=Y 3 0 0 (U (V d2)) (U lU)
abbrev pbH:=c kL lT
abbrev pbI:=d (g (k pbG O3) (n dP pbH)) (c e1 e1)
abbrev F8:=my 3 14 11
abbrev pbJ:=b F8 (a aG aK)
abbrev pbK:=a l9 (a (l b6 FU) rA)
abbrev pbL:=a c6 iB
abbrev v4:=a nU pbL
abbrev jD:=a b0 b0
abbrev pbM:=b pa7 pbD
abbrev v5:=H 3 bC iG
abbrev pbN:=b Nv kM
abbrev pbO:=p (d (j SQ (j C4 (o nI (a v5 VX)))) (a (a nF nF) (a nF (i pbN (e dI (d qN qN)))))) pbE
abbrev pbP:=A 43 (D 21 (D 7 (B 14 (d (e (my 3 105 98) (b (mz 5 105 3) (e oD d0))) (e FX Z5)) (C 14 (b Z6 (b Z6 (e Z9 paC))) (D 7 (A 4 (g (D 2 (b paD paD) Dh) DR) (j DR (k tS (D 2 (b paE paE) (g eT eT))))) (A 5 (k vV (g paG paG)) (j (D 2 (b lM lM) (g vO vO)) FY))))) (B 6 (a (a (a (d (l (e uH (u FZ DM)) (c Uv F0)) YG) F1) (a F1 F1)) (b vX vY)) (a (a (a (i (B 6 (l (b vZ vZ) aX) (a paJ sD)) iZ) v0) (a v0 v0)) (b vX (b vY vY))))) (D 7 (D 7 (D 4 (c (p paK (k (a (a b1 aL) a4) (k oL F3))) paM) (A 4 (b paN paN) (A 4 (b oI oI) (a (G 2 (L 1 paO paO) (L 1 paP paP)) (b Fv Fv))))) (B 7 (a (b (my 7 52 47) F4) (b paR paS)) (b (C 4 (j paU (j a4 paW)) (q paY paY)) (a F4 paS)))) (b (b (A 7 (a vT vT) (A 7 vT (G 3 (q pa0 pa0) (m F5 (o (a bI (c pa1 pa1)) (j aP (l CV aP))))))) F7) (b F7 F7)))) (D 21 (B 12 (A 5 pa6 pa6) (A 6 pbF pbF)) (B 12 (b (j (j (i (m mG pbI) nB) (m (a (d hM hM) (d pbJ pbJ)) (a (m (a dJ (c l5 a1)) (l h3 gN)) B3))) (m (b (my 7 53 44) pbK) (o (c (my 2 53 44) v4) (a (l mJ b0) jD)))) (a pbM pbM)) (A 6 pbO pbO)))
abbrev pbQ:=my 6 26 3
abbrev F9:=a uW bB
abbrev pbR:=d gX gX
abbrev pbS:=i f3 pbR
abbrev pbT:=d (t (b pbQ pbQ) (e F9 (a fD fD))) (a pbS pbS)
abbrev Ga:=d cQ cQ
abbrev pbU:=my 2 10 1
abbrev pbV:=my 13 26 10
abbrev v6:=i bR rL
abbrev pbW:=my 3 14 4
abbrev pbX:=a (n bD hW) cS
abbrev pbY:=g hH (t (a v6 v6) (t (b pbW pbW) pbX))
abbrev pbZ:=t pbY pbY
abbrev pb0:=my 6 6 0
abbrev pb1:=a (b pb0 pb0) aX
abbrev pb2:=my 6 14 2
abbrev oN:=a sC a9
abbrev Gb:=a d6 ET
abbrev pb3:=i g9 EZ
abbrev pb4:=mz 13 26 5
abbrev pb5:=b pb4 pb4
abbrev pb6:=d hY hY
abbrev pb7:=g pb5 (g hH (t (a pb6 pb6) (G 1 v6 (d (s XF fC) (b (my 4 8 4) CH)))))
abbrev pb8:=A 5 (j (g pbT pbT) (k (i (i (t Ga (l AR (e (c pbU pbU) (b (mz 5 10 1) Nh)))) (i cX EY)) (b pbV pbV)) pbZ)) (k (k (d (G 1 (d pb1 pb1) (t (b pb2 pb2) (e oN Gb))) (l (e aT kE) pb3)) pbZ) (t pb7 pb7))
abbrev pb9:=B 10 pb8 pb8
abbrev pcA:=B 20 pb9 pb9
abbrev e2:=my 13 26 13
abbrev Gc:=b e2 e2
abbrev pcB:=z lL lL
abbrev Gd:=s vH vH
abbrev pcC:=E 2 dS Gd
abbrev pcD:=c bY bY
abbrev oO:=l fE (l a5 FU)
abbrev v7:=l bL Ea
abbrev pcE:=L 9 (D 13 (b Gc Gc) (B 13 Gc (B 13 e2 (B 13 e2 (B 13 e2 (B 13 e2 (B 13 e2 (B 13 e2 (C 7 pcB (E 4 lL (D 2 pcC pcC))))))))))) (p (d (c pcB i1) (c i1 i1)) (p (i (d XJ (d pcD pcD)) (d oO oO)) (d (p n2 Zs) (a (e v7 (c v7 v7)) (v (n bL (u bL bL)) (c (e dI qO) (n P0 (u Cf Cf))))))))
abbrev pcF:=g cB (n cD hF)
abbrev pcG:=b nY nY
abbrev pcH:=b gO gO
abbrev pcI:=c pcH pcH
abbrev v8:=d pcI pcI
abbrev Ge:=b v8 v8
abbrev pcJ:=e (c pcF (c pcG pcG)) Ge
abbrev Gf:=b iY uY
abbrev pcK:=i Gf Gf
abbrev pcL:=b pcK pcK
abbrev pcM:=e bR hX
abbrev pcN:=i v8 v8
abbrev pcO:=b pcN pcN
abbrev Gg:=t m9 m9
abbrev Gh:=b (my 6 8 8) (mz 6 8 6)
abbrev Gi:=k FM (k vR (F 2 uY (l (E 2 Do Gg) (e cN Gh))))
abbrev oP:=n aU (a aP aP)
abbrev pcP:=b eX oP
abbrev jE:=my 5 6 3
abbrev Gj:=b jE aP
abbrev Gk:=mr 3 3
abbrev pcQ:=B 1 Gk Gk
abbrev pcR:=H 4 Gk (L 2 pcQ pcQ)
abbrev pcS:=c aW aW
abbrev Gl:=my 7 13 5
abbrev Gm:=b Gl Gl
abbrev pcT:=k pb5 (k hH (F 2 Gm (E 2 BD (k DN (i (E 2 a6 YO) e9)))))
abbrev Gn:=b dB dB
abbrev pcU:=b Gn Gn
abbrev Go:=mz 13 15 5
abbrev pcV:=b Go Go
abbrev Gp:=b A9 Ba
abbrev v9:=my 13 26 11
abbrev Gq:=b v9 v9
abbrev pcW:=b v9 Gq
abbrev pcX:=i (d Ey Gp) pcW
abbrev jF:=my 3 26 15
abbrev pcY:=a (g aW (b (mr 3 8) (my 3 8 3))) f3
abbrev pcZ:=B 1 jF pcY
abbrev pc0:=a fV aZ
abbrev pc1:=j aZ pc0
abbrev pc2:=b jF jF
abbrev pc3:=j eA sQ
abbrev wA:=a pc3 t3
abbrev pc4:=my 2 26 19
abbrev Gr:=T 1 aR AP
abbrev pc5:=my 4 12 6
abbrev Gs:=b pc5 pc5
abbrev pc6:=my 4 14 8
abbrev Gt:=g (c Bu Gs) (b (a vK (e cN fN)) (b pc6 pc6))
abbrev pc7:=s Gt Gt
abbrev Gu:=v Ac ES
abbrev oQ:=b Gu fS
abbrev wB:=v bI bJ
abbrev pc8:=F 2 (E 2 Gt pc7) (q (a (i oQ oQ) (l (b wB AO) (u oK oK))) pc7)
abbrev wC:=a lK hP
abbrev pc9:=b wC wC
abbrev oR:=u qV qV
abbrev pdA:=i (z cE (p q7 (p Fx N9))) oR
abbrev pdB:=my 2 4 0
abbrev pdC:=c pdB pdB
abbrev pdD:=c FT (c u2 (b u2 u2))
abbrev pdE:=c zR zR
abbrev pdF:=i pdE pdE
abbrev pdG:=d aV (n cI hF)
abbrev pdH:=b pdG (b oB (b oB oB))
abbrev pdI:=z (j (c pc9 pc9) pdA) (a (D 2 (G 1 i9 (O 1 (a aE pdC) (b (mr 5 7) Fo))) (n (s pdD pdD) (b pdF pdF))) (c (a Fp Fp) (a pdH pdH)))
abbrev pdJ:=A 12 (B 5 pc8 pc8) (x pdI pdI)
abbrev pdK:=c e0 e0
abbrev pdL:=mz 12 26 5
abbrev wD:=mz 12 13 5
abbrev oS:=b wD wD
abbrev Gv:=my 7 12 5
abbrev Gw:=b Gv Gv
abbrev pdM:=mz 12 53 5
abbrev wE:=a aB (a iW aA)
abbrev c7:=a cG wE
abbrev wF:=y AP a9
abbrev Gx:=g bB wF
abbrev jG:=g bP Gx
abbrev pdN:=mz 2 53 1
abbrev jH:=c pdN pdN
abbrev Gy:=a vM vM
abbrev Gz:=a Gy v1
abbrev GA:=b nW nW
abbrev pdO:=a (a q4 q4) GA
abbrev pdP:=q (g (d paC (d pdK pdK)) (a (g (b pdL pdL) (g oS (i (d Yf (l dA kV)) Gw))) (b pdM pdM))) (t (g (d c7 c7) (a (g qY (g dK (e wF oF))) v2)) (e (g e0 (a jG jH)) (a (e Gz (c Gz Gz)) (a pdO pdO))))
abbrev pdQ:=p pdP pdP
abbrev pdR:=l bS i7
abbrev GB:=mz 3 30 1
abbrev pdS:=mz 7 30 4
abbrev pdT:=b pdS pdS
abbrev pdU:=a cZ aJ
abbrev pdV:=mz 3 58 1
abbrev pdW:=mz 7 58 4
abbrev pdX:=a (a pdR (d (d aJ (b GB GB)) pdT)) (d (d pdU (b pdV pdV)) (b pdW pdW))
abbrev pdY:=my 6 7 5
abbrev pdZ:=w cK jC
abbrev pd0:=l dR (i kE kE)
abbrev pd1:=a (l g9 pdR) (a Fe Fe)
abbrev pd2:=mz 13 105 6
abbrev pd3:=k (b pd2 pd2) (k vY Gi)
abbrev pd4:=C 4 (A 5 (b pdX pdX) (a (a (l (w (c (g FQ FQ) (a qB qB)) (i (p pdY (p pdY pdZ)) eJ)) (b r3 r3)) (b pd0 pd0)) (b pd1 pd1))) (B 2 pd3 pd3)
abbrev pd5:=D 30 (A 75 (A 20 (A 22 pcE pcE) (B 18 (a (i (g pcJ pcJ) (i pcL pcL)) (i (e (b (my 6 26 14) (a (i pcM pcM) r2)) (a Ge Ge)) (i pcO pcO))) (W (B 5 (B 2 Gi Gi) (A 5 (l (e pcP (c uZ uZ)) (b EU XA)) (A 5 v0 (i (D 5 pcP (B 5 eX (A 5 Gj (i pcR pcS)))) iZ)))) (B 5 (B 2 pcT pcT) (A 5 (l (e Mt (c pcU pcU)) (b Go (b pcV pcV))) (A 5 (b kH (b hH hH)) (i (D 5 (b dB Gn) (a VC (b r5 r5))) (b Gl (b Gm Gm))))))))) (B 44 (B 12 (A 8 (A 8 pcX (w (m (s pcZ pcZ) (d (z jF (a pc1 dL)) (c pc2 pc2))) (d (o (c E2 n5) wA) Gp))) (A 5 pcX (F 5 pcW (d (m (D 2 jF (E 2 pc4 (g Gr Gr))) wA) Gp)))) (A 6 FS FS)) (A 22 pdJ pdJ))) (B 18 (B 6 pdQ pdQ) (B 9 pd4 pd4))
abbrev GC:=my 6 26 11
abbrev pd6:=my 3 26 5
abbrev pd7:=b GC GC
abbrev GD:=my 8 26 15
abbrev GF:=b GD (b GD GD)
abbrev pd8:=my 6 15 6
abbrev pd9:=o CX pbA
abbrev peA:=my 13 15 9
abbrev peB:=g cB (l eO d7)
abbrev GG:=mz 4 12 2
abbrev peC:=b GG rG
abbrev peD:=a eT bU
abbrev peE:=c peD vD
abbrev peF:=g peC peE
abbrev peG:=B 6 (d (c (p GC (d (g (a (g dP dP) a2) b1) (b pd6 pd6))) (b pd7 pd7)) (b GF GF)) (p (i (p (mz 13 15 8) (m (b pd8 pd8) pd9)) (b peA pb3)) (m (a Ec Ec) (t (k Yy (s peB peB)) (s (my 4 26 14) peF))))
abbrev peH:=n (b hN hN) PC
abbrev peI:=c b7 (b b7 EK)
abbrev GH:=a fT aD
abbrev peJ:=c (my 2 14 11) (a cW cW)
abbrev peK:=b DQ Bx
abbrev peL:=b DQ peK
abbrev peM:=G 1 (c peH peH) (E 1 (a peI peI) (c (e GH (c peJ peJ)) (a peL peL)))
abbrev e3:=my 9 26 15
abbrev peN:=b e3 (b e3 (a (n a0 (i fF (d j8 j8))) XL))
abbrev peO:=b Gq Gq
abbrev oT:=b aP aP
abbrev peP:=c jE oT
abbrev peQ:=a (d Fs bT) EY
abbrev peR:=c m3 m3
abbrev peS:=mz 7 7 5
abbrev GI:=e lR hM
abbrev peT:=i (e lR GI) (d uX uX)
abbrev GJ:=G 3 t6 iG
abbrev wG:=mz 5 13 2
abbrev GK:=b wG v7
abbrev peU:=y (Z 12 0 0 (U (V (U cJ))) uJ) qE
abbrev peV:=L 5 (p (m (a (n peP (b (my 6 8 7) DA)) rP) (b E3 (b e3 (b e3 e3)))) (b (m u4 peQ) (i (e (c peR peR) (n Aw (n Aw (b (b peS peS) (c k6 z4))))) (b peT peT)))) (p (d (c Vo Vt) (e (a (a r1 r1) r2) (a Bq Bq))) (b (i (w Gf (w (e bQ p3) (o bQ (o (my 3 8 5) GJ)))) (b (my 13 15 8) i7)) (i (i GK (d GK GK)) (d (b (my 5 15 9) gY) (d peU peU)))))
abbrev g2:=a r7 aA
abbrev GM:=c g2 g2
abbrev peW:=d GM GM
abbrev peX:=d (o g2 (o jF wA)) peW
abbrev GN:=a cL BE
abbrev peY:=d gW (b (my 7 15 12) GN)
abbrev peZ:=a peX (i peY peY)
abbrev wH:=e bN b2
abbrev pe0:=my 7 52 45
abbrev oU:=a dO dO
abbrev pe1:=a (c gG gG) Eu
abbrev pe2:=d (g (c (a rV gG) oU) (a (c (n dD iU) Bl) (i nP nP))) (a pe1 pe1)
abbrev pe3:=a oQ oQ
abbrev g3:=b b7 hP
abbrev wI:=a g3 g3
abbrev pe4:=a pe3 (b hO wI)
abbrev oV:=a (n bK aQ) aD
abbrev pe5:=my 3 12 12
abbrev pe6:=b (mz 3 12 3) pe5
abbrev pe7:=Y 7 0 0 iB (U r0)
abbrev GO:=e Ed aA
abbrev pe8:=a pe7 GO
abbrev pe9:=mz 4 28 2
abbrev pfA:=m (a pe4 pe4) (c (c (g (g oV oV) (g b4 D2)) (a g2 g2)) (a (a (b (d l1 l1) (e cM pe6)) (c (e (my 2 12 10) r7) (a kC fK))) (c pe8 (b pe9 pe9))))
abbrev pfB:=p pfA pfA
abbrev pfC:=C 12 (B 5 (b peZ (a (d dQ (e aB (e bN (e bN wH)))) (i nB nB))) (B 2 peZ (q (b pe0 (b pe0 (a (a Ob (a q9 q9)) paQ))) (g pe2 pe2)))) (D 6 pfB pfB)
abbrev pfD:=c BO BO
abbrev pfE:=c pfD pfD
abbrev pfF:=a (e Nx uJ) pfE
abbrev pfG:=c pfF pfF
abbrev jI:=mz 7 15 6
abbrev oW:=T 1 a9 fC
abbrev GP:=i aW aW
abbrev pfH:=B 1 jI (d oW (a GP Uz))
abbrev pfI:=b jI (b jI jI)
abbrev pfJ:=my 5 13 5
abbrev pfK:=d gT (b pfJ pfJ)
abbrev pfL:=b pfK pfK
abbrev pfM:=my 9 13 5
abbrev pfN:=i rW (b pfM pfM)
abbrev pfO:=b pfN pfN
abbrev pfP:=a (u Fi (c pfL pfL)) (b pfO pfO)
abbrev pfQ:=F 6 (B 2 (d (k WK (n (B 2 u8 (B 1 EB EB)) WG)) (a pfG pfG)) (F 2 (b k8 (b k8 (b k8 (b k8 eF)))) (e (B 1 pfH pfH) (c jI (b pfI pfI))))) (z pfP pfP)
abbrev pfR:=a gC cF
abbrev GQ:=a pfR gJ
abbrev pfS:=b (my 3 62 55) GQ
abbrev jJ:=a f8 CE
abbrev pfT:=a Xg jJ
abbrev GR:=m (c pfS pfS) (o GQ (c (g (k mM EM) (g cA SA)) pfT))
abbrev pfU:=i gX (d bS pbR)
abbrev GS:=v aT PD
abbrev pfV:=a GS (i dR EZ)
abbrev pfW:=D 4 (p GR GR) (B 1 GR (a (a (v Fh (d f1 f1)) (b pfU pfU)) (b pfV pfV)))
abbrev pfX:=B 20 (A 10 pfQ pfQ) (C 10 pfW pfW)
abbrev GU:=a aI cA
abbrev pfY:=a GU gJ
abbrev wJ:=a aI cF
abbrev oX:=a pfY (a wJ gJ)
abbrev GV:=y mY eU
abbrev GW:=a eU eU
abbrev pfZ:=m (o oX (c mQ oX)) (o oX (c mQ (a (a Sz jJ) (a jJ (a GV GW)))))
abbrev pf0:=my 2 31 4
abbrev pf1:=my 2 62 7
abbrev pf2:=a (a (a eN EG) (c pf0 pf0)) (c pf1 pf1)
abbrev pf3:=mz 4 30 3
abbrev pf4:=d mR mR
abbrev oY:=u j6 j6
abbrev wK:=n eK (n iU oY)
abbrev oZ:=a oY oY
abbrev pf5:=a oZ oZ
abbrev pf6:=a (a paF oZ) pf5
abbrev pf7:=a Xf aF
abbrev pf8:=g pf7 pf7
abbrev wL:=a bY bY
abbrev pf9:=c wL wL
abbrev GX:=g CG (a Ai CI)
abbrev pgA:=c f0 M4
abbrev GY:=mz 7 14 4
abbrev pgB:=b (b GY GY) (a cL cL)
abbrev pgC:=c kR M3
abbrev pgD:=a (l (c u6 u6) (b cL qK)) (a pgC pgC)
abbrev GZ:=mz 26 61 15
abbrev G0:=my 3 26 23
abbrev pgE:=i (d (d (p G0 XT) (c n5 n5)) GF) (b rZ (b rZ rZ))
abbrev wM:=d CS aJ
abbrev pgF:=mz 13 30 7
abbrev pgG:=d (d wM pdT) (b pgF pgF)
abbrev G1:=o j9 oC
abbrev pgH:=i G1 cB
abbrev pgI:=mz 6 15 4
abbrev pgJ:=b oO oO
abbrev pgK:=mr 4 6
abbrev pgL:=c pgK Wa
abbrev G2:=i (F 2 (d (b (j hP pgH) (b pgI pgI)) pgJ) (d (k pfE (F 1 pgL pgL)) pgJ)) Ff
abbrev pgM:=A 10 (A 5 (b pgG pgG) G2) (A 5 G2 G2)
abbrev pgN:=B 15 (A 6 (b GZ (b GZ GZ)) (j pgE pgE)) pgM
abbrev o0:=my 5 10 5
abbrev G3:=e (mz 2 10 2) a3
abbrev G4:=e D4 G3
abbrev pgO:=b o0 G4
abbrev pgP:=d iI (e iE (a bL pgO))
abbrev pgQ:=a pgP pgP
abbrev G5:=c Vc (a Vh (c hF hF))
abbrev G6:=my 6 10 5
abbrev G7:=b jE jE
abbrev pgR:=b jE G7
abbrev pgS:=e c4 gM
abbrev pgT:=c pgS pgS
abbrev pgU:=mz 3 10 1
abbrev pgV:=e (my 5 14 7) (b (mz 6 14 4) (l (b fJ f7) (e Wj (u Cm Cm))))
abbrev o1:=my 7 10 5
abbrev pgW:=c o1 (n aX (u eJ eJ))
abbrev pgX:=my 10 13 6
abbrev pgY:=a kE (b pgX pgX)
abbrev pgZ:=b pgY pgY
abbrev pg0:=b pgZ pgZ
abbrev pg1:=e aT kD
abbrev pg2:=F 2 (d (e dS (a gX gX)) (a pg1 pg1)) (q YQ (q oA (q bP Gd)))
abbrev pg3:=b fJ O2
abbrev G8:=u pg3 pg3
abbrev wN:=a r4 r4
abbrev pg4:=mz 7 8 5
abbrev pg5:=b pg4 pg4
abbrev pg6:=O 1 G8 (b (d Q0 wN) (b pg5 pg5))
abbrev pg7:=n cV kY
abbrev wO:=my 9 13 9
abbrev G9:=my 15 26 17
abbrev Ha:=d dN dN
abbrev Hb:=e aS hR
abbrev pg8:=b (my 3 12 8) p5
abbrev Hc:=b DZ cR
abbrev pg9:=l bL (v (Z 6 0 0 (U (V (U dF))) eM) (b tM d6))
abbrev phA:=E 1 Ei FT
abbrev phB:=my 4 13 7
abbrev phC:=g (T 1 (b fG fG) (c phA fE)) (c pcF (b phB phB))
abbrev phD:=B 10 (w (i Fn Fn) (F 1 (F 1 pg6 pg6) (i (v (b (n uH DP) pg7) Bw) (b wO (b wO (b wO (b wO (l S1 XK)))))))) (F 5 (b (B 5 G9 (m (d Gd oA) peQ)) (b G9 (b G9 (i (d Ha Ha) (d Hb (e aS (e aS n9))))))) (d (B 4 (d (T 1 pg8 (B 1 (my 3 14 8) (a (H 1 bE Hc) a1))) (a pg9 pg9)) (q phC phC)) (c FP FP)))
abbrev phE:=my 3 123 102
abbrev phF:=p (mz 4 123 3) (k (g pf4 s4) (g s4 s4))
abbrev phG:=o (a (c (my 3 61 31) EJ) n4) phF
abbrev phH:=mz 6 32 3
abbrev phI:=mz 6 64 3
abbrev Hd:=m (m (o (b phE phE) phF) phG) (m (b (my 6 123 62) (a (a (d t4 t4) (b phH phH)) (b phI phI))) phG)
abbrev phJ:=B 15 Hd pgM
abbrev He:=C 87 (D 39 (B 21 (W (B 6 pfZ pfZ) (E 6 (z (a EI (a mK mK)) (z (d pf2 pf2) (k (g (c pf3 (b pf3 pf4)) (a (a wK nO) pf5)) (g pf6 pf6)))) (b (m (k (g aJ iJ) pf8) (k (g pf9 GX) (g GX GX))) (a (a (a pgA pgA) (a pgB (n u6 pgB))) (a pgD pgD))))) pgN) (A 26 (A 13 (b (d pgQ pgQ) (i (i (v (i G5 (b G6 (i pgR pgR))) (u (u pgT pgT) (v (d a3 (b pgU pgU)) (c G5 G5)))) (u (c pgV pgV) (u pgW pgW))) (c pg0 pg0))) (B 7 (p rT rT) (B 4 rT (B 2 pg2 pg2)))) (A 13 phD phD))) (D 45 (B 24 (B 9 Hd Hd) phJ) (B 21 phJ pgN))
lemma p5A:M 1 3 4 0 0 2 0 1 0 26 0:=P rfl
lemma p5B:M 1 2 4 0 0 2 0 1 0 29 0:=P rfl
lemma p5C:M 2 1 4 0 0 2 1 1 0 31 0:=Q rfl
lemma p5D:M 2 1 4 0 0 2 1 1 0 32 0:=Q rfl
lemma p5E:M 2 1 4 0 0 2 1 1 0 33 0:=Q rfl
lemma p5F:M 2 1 4 0 0 2 1 1 0 34 0:=Q rfl
lemma p5G:M 2 1 4 0 0 2 1 1 0 35 0:=Q rfl
lemma p5H:M 2 1 4 0 2 2 0 1 0 36 0:=Q rfl
lemma p5I:M 2 1 4 0 0 2 1 1 0 37 0:=Q rfl
lemma p5J:M 2 1 4 0 0 2 1 1 0 38 0:=Q rfl
lemma p5K:M 2 1 4 0 0 2 1 1 0 39 0:=Q rfl
lemma p5L:M 2 1 4 0 0 2 1 1 0 40 0:=Q rfl
lemma p5M:M 2 1 4 0 0 2 1 1 0 41 0:=Q rfl
lemma p5N:M 2 1 4 0 2 2 0 1 0 42 0:=Q rfl
lemma p5O:M 1 2 4 0 0 2 0 1 0 43 0:=P rfl
lemma p5P:M 2 1 4 0 0 2 1 1 0 45 0:=Q rfl
lemma p5Q:M 2 1 4 0 0 2 1 1 0 46 0:=Q rfl
lemma p5R:M 2 1 4 0 0 2 1 1 0 47 0:=Q rfl
lemma p5S:M 2 1 4 0 0 2 1 1 0 48 0:=Q rfl
lemma p5T:M 2 1 4 0 0 2 1 1 0 49 0:=Q rfl
lemma p5U:M 2 1 4 0 2 2 0 1 0 50 0:=Q rfl
abbrev phK:=my 6 25 11
abbrev phL:=my 14 25 11
abbrev phM:=my 13 25 11
abbrev phN:=E 1 (my 2 25 14) (g B7 lY)
abbrev phO:=my 7 25 11
abbrev phP:=c fH fH
abbrev phQ:=d phP phP
abbrev phR:=mz 12 13 6
abbrev phS:=i i9 i9
abbrev jK:=g aB (a k1 aA)
abbrev phT:=my 3 106 7
abbrev phU:=d wE wE
abbrev o2:=d aB vP
abbrev phV:=l h5 (l a1 q9)
abbrev phW:=a o2 (a (l a5 Pg) phV)
abbrev phX:=d (t jK jK) phW
abbrev p5W:=K 5 (K 3 (K 2 (f (f (f (r (r (h p5A (N M1)) (r (h p5B (N h0)) (r p5C (r p5D (r p5E (r p5F (r p5G p5H))))))) (r (r p5I (r p5J (r p5K (r p5L (r p5M p5N))))) (r (h p5O (N h0)) (r p5P (r p5Q (r p5R (r p5S (r p5T p5U)))))))) (N (V (a l1 bB)))) (N (V (b phK phK)))) (N (V (b phL phL)))) (N (F 2 (b phM phM) (d (t phN phN) (b phO phO))))) (N (j (d (l (i (i fQ fQ) (l d8 (i mE mE))) (i phQ phQ)) (a GS GS)) (m (a (b phR phR) (i phS phS)) (m (d nM nM) ZR))))) (N (C 4 (d (d (a jK wE) (b phT phT)) (a phU phU)) (k phX phX)))
abbrev phY:=mz 6 52 2
abbrev phZ:=mz 6 26 2
abbrev ph0:=my 3 105 91
abbrev Hf:=a oE oE
abbrev wP:=a Hf gQ
abbrev ph1:=b ph0 wP
abbrev ph2:=a (n bK b4) aL
abbrev Hg:=g aL (a eT a2)
abbrev ph3:=e dS bP
abbrev Hh:=n a6 lK
abbrev ph4:=l (i l7 lJ) (b hJ (e (my 2 7 6) Hh))
abbrev ph5:=b kL cK
abbrev ph6:=mz 6 12 2
abbrev ph7:=my 6 27 9
abbrev Hi:=mz 6 27 2
abbrev ph8:=a (g (b (my 6 12 4) (b ph6 ph6)) (e peD DE)) (b ph7 (b Hi Hi))
abbrev ph9:=t ph8 ph8
abbrev wQ:=c qI qI
abbrev wR:=mz 5 13 3
abbrev Hj:=b wR wR
abbrev wS:=b wR Hj
abbrev piA:=a (l wQ tN) wS
abbrev piB:=e G0 piA
abbrev wT:=G 3 aE fV
abbrev Hk:=G 3 aE wT
abbrev Hl:=e (z e6 Hk) eL
abbrev piC:=a Hl g3
abbrev Hm:=my 3 27 24
abbrev o3:=b Hm (a iW gZ)
abbrev Hn:=mz 7 13 4
abbrev piD:=b Hn (b Hn Hn)
abbrev piE:=g (a piD piD) (a (l (v zW j5) (i u3 u3)) (e F8 (d DJ DJ)))
abbrev piF:=a Ga dK
abbrev piG:=a wC wC
abbrev piH:=a (a piF piG) (d eZ eZ)
abbrev o4:=my 2 105 96
abbrev piI:=a dZ gR
abbrev piJ:=a oH piI
abbrev o5:=g dZ UN
abbrev piK:=d cC cC
abbrev Ho:=a piF piK
abbrev piL:=my 5 53 7
abbrev piM:=q (d Ho Ho) (q Ho (e (g (a Gr bB) Gx) (b piL piL)))
abbrev jL:=a hM i0
abbrev piN:=my 3 13 12
abbrev piO:=b piN gE
abbrev piP:=a wS wS
abbrev piQ:=j (c (a (a tQ tQ) tR) (a jL (a piO piO))) (o (my 3 53 49) (j piP (j wS SZ)))
abbrev piR:=a wB wB
abbrev piS:=c FG Ek
abbrev Hp:=my 3 27 25
abbrev piT:=a bL bL
abbrev piU:=a (n aW piT) i8
abbrev piV:=e Hp piU
abbrev jM:=g a4 Hg
abbrev Hq:=g jA jM
abbrev piW:=a (n aW (l pcS bL)) i8
abbrev Hr:=my 2 26 26
abbrev piX:=e Hr aB
abbrev piY:=e Hr piX
abbrev piZ:=i FO FO
abbrev pi0:=B 1 (mz 5 53 2) (g piY (a (g vG (i Hc AF)) (a rL piZ)))
abbrev Hs:=c cV kA
abbrev pi1:=a Hs ph5
abbrev pi2:=c pi1 pi1
abbrev pi3:=l aE bU
abbrev Ht:=b qH pi3
abbrev pi4:=j aL BV
abbrev pi5:=m (a (g (i pi2 pi2) (i (a (B 1 (my 5 6 4) (e cU fG)) (c eG Za)) (i Qo (c Ht Ht)))) (d Eo (c o3 o3))) (m (c uM uM) (o gQ (c (j oL pi4) uP)))
abbrev p58:=K 23 (I 18 p5W (N (A 9 (x (d (p (my 6 105 37) (j (b phY phY) (j (b phZ phZ) (j NW (E 2 l3 (k fB (G 2 aQ (B 1 eK eK)))))))) (c ph1 ph1)) (m (c (p ph0 (k (a ph2 a4) (g uN Hg))) (a (a FL FL) uP)) (k (a (E 1 G0 (B 1 (mz 6 26 4) (a (a (v cU G7) i9) Ga))) (e ph3 (e ph3 (y iX iX)))) (k (a ph4 ph4) (a (E 2 (my 3 13 11) (k (b P3 lK) (F 2 ph5 (Z 1 0 2 (V a8) (V (U (L 1 (E 1 (my 2 3 2) rH) dP))))))) (b GY (e (my 2 14 12) (a Hh Hh)))))))) (C 5 (k ph9 ph9) (q (a (j piB (j (a m2 g3) piC)) (a piB (c uD o3))) (g piE piE)))))) (N (B 16 (A 4 (m (d piH piH) (m (e o4 (e o4 (e o4 (c o4 piJ)))) (o o4 (o piJ (k (a (a (g e9 mT) gS) vP) (s o5 o5)))))) (k piM piM)) (A 8 (C 5 (d piQ (a (a (b (mz 6 24 2) (a piR piR)) (c o3 piS)) (a piV piV))) (q piQ (E 1 Hq (g (a piW piW) pi0)))) (A 4 pi5 pi5))))
abbrev Hu:=e iA (e iA (e iA (Y 13 0 0 eY (U iA))))
abbrev pi6:=mz 10 13 3
abbrev pi7:=my 5 10 3
abbrev Hv:=mz 10 51 5
abbrev pi8:=y qJ qJ
abbrev Hw:=d pi8 pi8
abbrev Hx:=a (z Zc wT) bW
abbrev wU:=mz 10 27 5
abbrev Hy:=b wU wU
abbrev o6:=b wU Hy
abbrev pi9:=mz 5 7 1
abbrev pjA:=my 2 27 18
abbrev pjB:=g c6 DU
abbrev pjC:=g eY pjB
abbrev Hz:=mz 10 12 6
abbrev pjD:=my 4 5 2
abbrev HA:=b pjD pjD
abbrev pjE:=i (i d4 HA) GP
abbrev wV:=b o1 o1
abbrev HB:=b o1 wV
abbrev pjF:=B 2 (q (a (a Ps (a (e a6 cB) (b pi9 pi9))) (e pjA (e pjA (b (my 3 27 18) lV)))) (E 2 (my 2 53 41) (s pjC pjC))) (a (a (B 2 Hz (F 1 pjE pjE)) (i HB HB)) o6)
abbrev pjG:=d oP oP
abbrev pjH:=a pjG pjG
abbrev pjI:=mz 10 53 5
abbrev pjJ:=b Ro (d uC uC)
abbrev HC:=b c4 c4
abbrev pjK:=c HC HC
abbrev pjL:=d pjK pjK
abbrev pjM:=i pjJ pjL
abbrev HD:=mz 10 13 5
abbrev pjN:=b HD HD
abbrev wW:=b HD (b pjN pjN)
abbrev pjO:=b o1 (b wV wV)
abbrev HF:=mz 6 10 4
abbrev pjP:=D 5 (A 8 (B 9 (g (a Hu Hu) (g Hu (g (b pi6 pi6) (i (e (c (mr 2 10) D6) (b pi7 pi7)) (i fW fW))))) (A 9 (b Hv (b Hv Hv)) (a (A 9 (i Hw Hw) (F 9 Hw (x Hx (m Hx Hx)))) o6))) (A 4 pjF pjF)) (A 5 (b (a (a pjH pjH) (b pjI pjI)) (a (a (a pjM pjM) o6) (a o6 o6))) (a (A 5 (a wW wW) (A 5 wW (i (D 5 pgO (B 5 o0 (l (E 5 aW pcR) bL))) pjO))) (a (a (i (b HF (v (Z 12 0 0 (U (V (U cJ))) (c Ct Ct)) (b AH hD))) pjO) wW) (b wU (b Hy Hy)))))
abbrev pjQ:=d q6 q6
abbrev HG:=d bX pjQ
abbrev pjR:=v aS HG
abbrev HH:=i HG HG
abbrev HI:=a HH HH
abbrev pjS:=a (a (a pjR HH) HI) (a HI HI)
abbrev HJ:=my 7 15 7
abbrev pjT:=b HJ (b HJ HJ)
abbrev HK:=my 13 15 7
abbrev g4:=b HK (b HK HK)
abbrev HL:=i g4 g4
abbrev HN:=mz 15 53 7
abbrev pjU:=a i2 (c cO (b iP iP))
abbrev HO:=my 9 15 7
abbrev HQ:=d pjU (b HO (b HO HO))
abbrev HR:=w bM jC
abbrev pjV:=my 7 15 6
abbrev pjW:=b pjV pjV
abbrev HS:=my 3 15 7
abbrev HT:=c HS (b HS HS)
abbrev wX:=c HT HT
abbrev pjX:=my 5 15 6
abbrev pjY:=j (F 6 HQ (B 6 peA (d (j HR pgH) pjW))) (G 3 (d wX wX) (w wX (p (my 9 15 9) (d (j cS (a (O 3 d3 eE) b3)) (b pjX pjX)))))
abbrev c8:=a aB cZ
abbrev pjZ:=a c8 c8
abbrev pj0:=mz 2 106 1
abbrev pj1:=E 2 (my 2 211 106) (a (k paB (k bP (a (k aR E7) nL))) (c pj0 pj0))
abbrev HU:=D 2 pj1 pj1
abbrev g5:=a (a Eg aB) c8
abbrev o7:=a c6 c6
abbrev HV:=a o7 o7
abbrev HW:=a eY ZL
abbrev wY:=a b2 b2
abbrev HX:=a dT bA
abbrev pj2:=a (a (a aZ aZ) aA) cZ
abbrev HY:=a (a (a eO aV) aA) cZ
abbrev HZ:=l EP bA
abbrev pj3:=O 3 aG C2
abbrev H0:=a aP (b (mz 5 7 5) (my 5 7 7))
abbrev pj4:=a H0 tX
abbrev pj5:=b (mz 5 53 5) (my 5 53 53)
abbrev pj6:=a hX hX
abbrev pj7:=a (a oU pe7) (a pj6 GO)
abbrev H1:=my 5 25 23
abbrev pj8:=n cR tN
abbrev pj9:=a pj8 dX
abbrev pkA:=my 3 28 28
abbrev H2:=b (mz 3 28 3) pkA
abbrev pkB:=c (b (m (g (a F9 bP) nG) (j paU (j a4 pi4))) (a (a pj4 pj4) pj5)) (a (c pj7 (c oJ oJ)) (a (b H1 pj9) (c pe8 (c H2 H2))))
abbrev pkC:=a vM cY
abbrev pkD:=mz 5 26 1
abbrev H3:=my 2 27 21
abbrev pkE:=a (b pkD pkD) (e H3 (e H3 (c H3 pbL)))
abbrev H4:=T 1 bB wF
abbrev o8:=g dZ H4
abbrev pkF:=e o8 (a (a (d b9 b9) dK) piK)
abbrev pkG:=a q3 gP
abbrev wZ:=b (mz 3 53 3) (my 3 53 53)
abbrev H5:=a pkG wZ
abbrev pkH:=my 3 106 101
abbrev pkI:=k aL paL
abbrev pkJ:=a AS aL
abbrev H6:=a pkJ gP
abbrev pkK:=g (k a4 pkI) H6
abbrev pkL:=B 6 (q (e (a (g nU Gx) pkC) (a pkE pkE)) (g pkF pkF)) (m (o H5 (o pkH (c pkK H5))) (o (b pkH H5) (c pkK (a (a m1 (a iX QF)) (a (a l8 l8) m6)))))
abbrev w0:=a oE gP
abbrev w1:=a wP (a w0 w0)
abbrev pkM:=g aL GH
abbrev H7:=g a4 pkM
abbrev H8:=d jL jL
abbrev H9:=a F9 dZ
abbrev pkN:=d k9 k9
abbrev pkO:=b (my 15 26 23) (i pkN (d hU (b (my 10 15 15) (mz 10 15 10))))
abbrev pkP:=b jI lA
abbrev Ia:=d (d E9 iM) pkP
abbrev Ib:=j pkO (w eF Ia)
abbrev Ic:=a k1 nI
abbrev Ie:=g a4 Ic
abbrev pkQ:=k (g jA Ie) (g nK nK)
abbrev If:=g (g Fy Fz) (a o8 piI)
abbrev Ig:=l fW lP
abbrev Ih:=b (mz 7 27 7) (my 7 27 27)
abbrev pkR:=a (a Ig Ig) Ih
abbrev pkS:=a o8 pkC
abbrev pkT:=g oD pkS
abbrev Ii:=s pkT pkT
abbrev pkU:=D 2 Ii Ii
abbrev pkV:=A 15 (B 12 (m (d w1 w1) (m w1 (d (k (g jA H7) (g H7 H7)) w1))) (A 6 (j (m (a H8 H8) (m (a jL jL) (p (my 6 52 47) (q H9 (t H9 H9))))) Ib) (j Ib Ib))) (B 15 (my 15 211 189) (C 8 (b (C 4 pkQ (q If If)) (a (a F4 pkR) (a pkR (a l9 Ih)))) (C 4 pkU pkU)))
abbrev pkW:=mz 4 30 2
abbrev pkX:=d aJ (b pkW pkW)
abbrev pkY:=mz 4 58 2
abbrev pkZ:=d pdU (b pkY pkY)
abbrev Ij:=a A7 A7
abbrev jN:=a cG c8
abbrev pk0:=mz 4 106 2
abbrev pk1:=d jN (b pk0 pk0)
abbrev o9:=mz 2 105 1
abbrev pk2:=c o9 o9
abbrev w2:=g bP H4
abbrev pk3:=g pk2 (a w2 jH)
abbrev pk4:=s pk3 pk3
abbrev jO:=D 2 pk4 pk4
abbrev pk5:=l bX pjR
abbrev pk6:=mz 8 30 4
abbrev pk7:=mz 8 58 4
abbrev pk8:=e aS pjQ
abbrev pA:=d hR hR
abbrev pk9:=d bX pA
abbrev plA:=i pA pA
abbrev plB:=j (a (a pk5 (d pkX (b pk6 pk6))) (d pkZ (b pk7 pk7))) (a (a (w pk8 (d (m bX (a vE aK)) pA)) (l n9 (i pk9 pk9))) (a (l hR pk5) (a plA plA)))
abbrev plC:=d E9 (c dN dN)
abbrev plD:=mz 8 26 4
abbrev Ik:=d o2 (b plD plD)
abbrev plE:=b rS Ik
abbrev Il:=j plE (w (d AV (e dN (c dN Ol))) (d plC X4))
abbrev plF:=A 15 (B 15 (my 15 211 109) (C 8 (b (A 7 (a (a (l a5 RS) pkX) pkZ) (A 7 (a (l h5 Ij) (a Ij Ij)) (A 7 o2 (A 7 YC (G 7 aX (G 7 a5 (E 6 g8 (m vE vE)))))))) (a (a (a o2 o2) phW) pk1)) (D 4 jO jO))) (B 12 plB (A 6 (j (a (i (m AV plC) (b n6 pk8)) plE) Il) (j Il Il)))
abbrev plG:=d (j g5 (j cG (j aB (a (j aG pc0) aA)))) (a (a cG eZ) jN)
abbrev plH:=mz 3 54 1
abbrev plI:=mz 3 28 1
abbrev plJ:=mz 3 55 1
abbrev plK:=s (my 3 106 36) (a (a (a (l rH t1) YU) (b plI plI)) (b plJ plJ))
abbrev plL:=b (mz 4 52 2) pj7
abbrev jP:=b BI Qd
abbrev Im:=a jP (c qH F0)
abbrev plM:=a jP jP
abbrev plN:=l kF jP
abbrev w3:=c lV cC
abbrev plO:=a peF (c Hm w3)
abbrev plP:=a (b s5 dA) plM
abbrev w4:=g g0 (a o5 vN)
abbrev plQ:=a jM w0
abbrev plR:=g (g Hq plQ) (g FX (a nK w0))
abbrev plS:=m (g w4 w4) plR
abbrev plT:=B 5 plS plS
abbrev Io:=C 20 (B 7 (E 6 (my 2 422 413) (j plG plG)) (E 5 (g (g (a (a (a Uu (c hV fM)) piS) (c (my 3 54 18) (b plH plH))) plK) (g (c Y7 (b FD FD)) plK)) (k (k (g plL (g (a Im Im) (a (a (v j0 kF) plM) (a plN plN)))) (g plO plO)) (g (g plL (g (a plP plP) (g Im peE))) (s UX (a (a (s (mz 3 25 2) (g b4 AS)) w3) (a w3 w3))))))) (D 10 plT plT)
abbrev plU:=D 93 (B 30 pkV pkV) (D 63 plF (B 30 Io plF))
abbrev p63:=I 153 (I 112 p58 (N (E 66 (A 23 pjP pjP) (A 33 (B 15 (B 18 pjS (A 18 (a (a (i (d (a (i l7 kP) (i lJ lJ)) pjT) g4) HL) (b HN (b HN HN))) (A 9 pjY pjY))) (B 15 pjS (C 8 (E 4 (z (my 3 211 106) (a (a (a (a (G 3 aE Hk) aA) aB) c8) pjZ)) HU) (C 4 HU HU)))) (A 18 (D 10 (B 5 (d (c g5 (c (my 2 105 85) (a HV HW))) (a wY (a b2 (a C4 HX)))) (B 5 (my 10 105 99) (m (g (c (s (my 2 52 42) (a (a uW c5) o7)) pj2) (c HY (c (my 2 53 43) HW))) (j wY (j b2 (j HZ (a pj3 peK))))))) (D 5 pkB pkB)) (B 9 pkL pkL)))))) (N plU)
abbrev plV:=c gT gT
abbrev plW:=g c5 l3
abbrev w5:=a nU cY
abbrev plX:=a Fy w5
abbrev plY:=a To S8
abbrev plZ:=mz 5 26 2
abbrev Ip:=b plZ plZ
abbrev w6:=b wG wG
abbrev pl0:=e AL gB
abbrev pl1:=g Ip (g w6 (a pl0 Vb))
abbrev pl2:=B 1 pl1 pl1
abbrev w7:=u oT oT
abbrev pl3:=a w7 w7
abbrev pl4:=a (n (i (T 2 e8 q1) HA) w7) pl3
abbrev pl5:=H 3 d5 VA
abbrev pl6:=o Us (H 3 d5 pl5)
abbrev pl7:=n pl6 w7
abbrev w8:=b Sv (b Sw bO)
abbrev pl8:=c jN jN
abbrev pl9:=b (my 6 106 106) (b (mz 6 106 6) (e jN pl8))
abbrev pmA:=E 2 (my 2 211 189) Ii
abbrev pmB:=my 5 6 5
abbrev pmC:=my 6 26 26
abbrev pmD:=mz 6 26 6
abbrev Iq:=c c8 c8
abbrev pmE:=e c8 Iq
abbrev pmF:=C 23 (A 5 (D 4 (g F6 (E 1 (my 2 106 91) (a (g (a plV plV) (c plW cY)) (c w5 w5)))) (z (g wP plQ) (j paM (a (p (my 3 53 46) (k uN F3)) (a jL o3))))) (B 5 (my 5 211 189) (b (m If pkQ) (a (d plX wP) (a plY plY))))) (A 9 (E 7 (A 4 (z (d oD oD) (k (a (a (c b1 f3) nT) nS) (B 2 (my 4 53 47) (t o8 o8)))) (k pl2 pl2)) (a (j (k pl4 pl4) (a (a pl7 w8) (a w8 w8))) pl9)) (E 5 (B 2 pmA pmA) (a (a (a (a (H 5 oT (O 5 aP (B 5 pmB (H 5 j4 (O 5 j4 VB))))) w8) (b pmC (b pmD b2))) (b (my 6 54 54) (b (mz 6 54 6) pmE))) pl9)))
abbrev pmG:=d n9 n9
abbrev pmH:=mz 8 106 4
abbrev pmI:=i HQ HQ
abbrev pmJ:=j (a (i (m wX (o HT (a iG gM))) g4) pmI) (j HL (w g4 (p (my 14 15 9) (d pd9 pjW))))
abbrev pmK:=my 3 15 8
abbrev pmL:=d (z pmK (a wT a3)) pjU
abbrev Ir:=A 6 pmI (F 6 g4 (m pmL pmL))
abbrev pmM:=D 102 (B 33 pmF pmF) (D 69 Io (B 33 (A 18 (B 18 (a (a (a Ik Ik) (a (l (e aS pA) (i hR (d bX (d Hb Hb)))) (i pmG pmG))) (d pk1 (b pmH pmH))) (A 12 pmJ (A 6 Ir Ir))) (B 15 plB (A 9 pmJ (j Ir (j HL (w g4 (d (a (o aV (o e6 v5)) Oe) pjT))))))) Io))
abbrev pmN:=D 168 pmM pmM
abbrev w9:=a b1 nI
abbrev pmO:=g nJ w9
abbrev Is:=g nZ w9
abbrev pmP:=a nZ cC
abbrev pmQ:=a b1 sR
abbrev It:=mz 2 27 1
abbrev xA:=c It It
abbrev xB:=a paX (a dZ xA)
abbrev e4:=g e0 xB
abbrev pmR:=t e4 e4
abbrev pmS:=j (d (k (g oJ jM) (g H6 H6)) (a FX (a (a (a pi3 gZ) H2) (b (mz 3 55 3) (my 3 55 55))))) (q e4 pmR)
abbrev Iu:=e a6 bM
abbrev xC:=c dO dO
abbrev pmT:=e dC gZ
abbrev Iv:=b pmT pmT
abbrev Iw:=a (a (b Iu Iu) xC) Iv
abbrev pmU:=a Iw Iw
abbrev pmV:=e dS a4
abbrev Ix:=a iU iU
abbrev Iy:=g (b pmV pmV) (a (a (L 1 nN Vf) (c Ix Ix)) Iv)
abbrev pmW:=g Iy Iy
abbrev pmX:=j (k (g pmU Iy) pmW) (k (g pmU (g Iw (a (B 1 (my 4 13 12) NJ) Iv))) pmW)
abbrev Iz:=a vW l4
abbrev pmY:=c Ef Ef
abbrev pmZ:=a Iz pmY
abbrev IA:=e (mz 2 26 2) aB
abbrev pm0:=k (a (n eK oY) nO) (g wK wK)
abbrev pm1:=a rC rC
abbrev pm2:=s xB xB
abbrev pm3:=q (a (e (my 2 52 49) oG) (a (a oU oU) (a oU (a dO rG)))) pm2
abbrev pm4:=A 4 (c (j (a pmZ pmZ) (j (c IA IA) pm0)) (a (a pm1 pm1) (a TO (a (c DI DI) (a Eu AZ))))) (B 2 pm3 pm3)
abbrev IB:=a dL dL
abbrev IC:=a IB IB
abbrev ID:=g aB Ic
abbrev xD:=g aB pmQ
abbrev IE:=g xD xD
abbrev pm5:=a qF aD
abbrev xE:=a pm5 aF
abbrev pm6:=a xE xE
abbrev pm7:=a d0 (a oG pm6)
abbrev pm8:=g g0 (a o5 El)
abbrev pm9:=D 2 (c (k (g IC ID) IE) pm7) (B 2 (my 4 211 194) (t pm8 pm8))
abbrev pnA:=D 5 pm9 pm9
abbrev pnB:=D 10 pnA pnA
abbrev pnC:=my 2 211 195
abbrev jQ:=g g0 FA
abbrev pB:=s jQ jQ
abbrev pnD:=E 2 pnC pB
abbrev pnE:=B 2 pnD pnD
abbrev pnF:=D 4 pnE pnE
abbrev jR:=mz 5 9 2
abbrev pnG:=l (v fA b3) (b jR jR)
abbrev pnH:=b pnG pnG
abbrev pnI:=c pnH pnH
abbrev pnJ:=i pnI pnI
abbrev pnK:=mz 5 16 3
abbrev pnL:=b pnK pnK
abbrev pnM:=l j2 NR
abbrev pnN:=b pnM pnM
abbrev pnO:=u pnN pnN
abbrev xF:=my 2 16 8
abbrev pnP:=c (mr 2 16) xF
abbrev pC:=mz 5 7 2
abbrev xG:=b pC pC
abbrev IF:=b xG xG
abbrev pnQ:=u IF IF
abbrev pnR:=g (b Ip Ip) (g (b w6 w6) (c (g hX (e fI (e cN a7))) (a nX nX)))
abbrev pnS:=s pnR pnR
abbrev pnT:=E 1 (my 2 106 98) (a (g VP (g gS (a Ao fK))) (a vP (a gS oF)))
abbrev pnU:=B 1 pnT pnT
abbrev pnV:=D 2 pnU pnU
abbrev IG:=c (c iA h4) piX
abbrev pnW:=e D5 nM
abbrev pnX:=a dZ cY
abbrev pnY:=c pnX pnX
abbrev pnZ:=g ID ID
abbrev pn0:=q (a pnY pnY) (E 2 (my 2 106 93) pnZ)
abbrev pn1:=A 4 (c (j (a vV vV) (j vV FY)) (a (a IG IG) (a IG (c pnW pnW)))) (B 2 pn0 pn0)
abbrev pn2:=g g0 (a nG (a bP (a c6 nL)))
abbrev pn3:=s pn2 pn2
abbrev IH:=D 2 pn3 pn3
abbrev xH:=d f4 f4
abbrev pn4:=b xH xH
abbrev pn5:=g iV (g eW (a mT cS))
abbrev pn6:=d gT gT
abbrev pn7:=b (my 4 27 27) (mz 4 27 4)
abbrev II:=a (a pn6 pn6) pn7
abbrev pn8:=a (g iV (g eW pbX)) II
abbrev pn9:=A 4 IH (k (k (a (a pn4 pn4) (a (a qB (c vS vS)) (c gS gS))) (B 1 pn5 pn5)) (B 1 pn8 pn8))
abbrev IJ:=D 8 pn9 pn9
abbrev p7S:=C 328 pmN (D 175 plU (D 94 (D 40 (D 26 (E 12 (o (my 2 422 353) (g (g (g vU pmO) (a Is pmP)) (g (a (a nJ nJ) ZF) (a (g nZ pmQ) pmP)))) (B 6 pmS pmS)) (D 14 (D 6 pmX pmX) (A 7 pm4 pm4))) (A 20 pnB pnB)) (B 62 (A 16 (C 8 pnF pnF) (A 8 (A 4 (k (F 2 pnJ (d (c (g AE AE) (b pnL pnL)) (a pnO pnO))) (F 2 pnJ (d (B 2 (ml 6 16 0 17 0 5) (D 2 R4 (B 2 (my 4 16 8) (s pnP pnP)))) (a pnQ pnQ)))) (q pnS pnS)) (C 4 pnV pnV))) (C 32 (D 16 (A 7 pn1 pn1) IJ) (D 16 IJ IJ)))))
abbrev xI:=a Dr Dr
abbrev poA:=B 2 (p (i A4 A4) (d (o IB (o (my 3 26 14) (j hT (j eA GJ)))) xI)) (b Ve uU)
abbrev poB:=c aP oT
abbrev IK:=n jE (a poB poB)
abbrev poC:=c IK IK
abbrev poD:=o a6 G1
abbrev IL:=b pC xG
abbrev poE:=a pl0 xG
abbrev IM:=b oP oP
abbrev poF:=c eX IM
abbrev poG:=e eX (e eX IK)
abbrev IN:=c c4 a3
abbrev pD:=a iN iN
abbrev poH:=c (c pD pD) (b (my 6 10 10) (b (mz 6 10 6) gN))
abbrev xJ:=b Ok rE
abbrev poI:=e vB xJ
abbrev poJ:=c (l (b (mz 7 7 6) (e e6 pg7)) (e (my 4 8 3) Vi)) (b poI poI)
abbrev poK:=a poJ poJ
abbrev poL:=F 5 (F 5 poA poA) (d (k (L 3 poC (b (i (p (my 6 10 7) (i poD fQ)) (i IL IL)) poC)) (u (b (t poE poE) (c poF poF)) (c poG poG))) (c (a (b (i IN HB) (d pD pD)) (a poH poH)) poK))
abbrev poM:=c ER iL
abbrev poN:=Y 15 0 0 mR (U poM)
abbrev xK:=e (mz 2 30 2) aJ
abbrev IP:=c wM (c (e iL s8) (c poN xK))
abbrev IQ:=c (b (a BR (b (my 6 15 15) (mz 6 15 6))) (e iL (b (mz 5 30 5) (my 5 30 30)))) IP
abbrev IR:=mz 10 15 5
abbrev IT:=s jB jB
abbrev poO:=a aW aW
abbrev IU:=my 9 10 5
abbrev poP:=b IU IU
abbrev poQ:=i (d poO poO) poP
abbrev xL:=a poQ poQ
abbrev poR:=b (A 5 (b IR (b IR IR)) (i (E 5 c4 (E 5 c4 (G 3 IT mJ))) pjL)) (b xL xL)
abbrev poS:=D 5 IQ poR
abbrev xM:=my 3 30 15
abbrev IV:=c xM aJ
abbrev poT:=c GU IV
abbrev poU:=a poT poT
abbrev poV:=a bH HA
abbrev poW:=e (l Rv bJ) (c poV poV)
abbrev IW:=mz 5 6 3
abbrev poX:=i (b IW IW) aP
abbrev poY:=mz 5 30 3
abbrev poZ:=d (b poY poY) (e (my 2 30 30) xK)
abbrev po0:=a Ig rA
abbrev po1:=b (my 7 27 24) (b po0 po0)
abbrev po2:=mz 5 12 2
abbrev po3:=b po2 po2
abbrev IX:=a po3 (e B9 (c mB mB))
abbrev po4:=n kU aP
abbrev po5:=a G4 G4
abbrev po6:=F 2 (m po1 (o IX (a pl7 pl3))) (q po1 (D 2 (b IX IX) (a (B 1 po4 po4) (b po5 po5))))
abbrev po7:=A 5 po6 po6
abbrev po8:=b o0 (b o0 o0)
abbrev xN:=l (e c4 pjJ) (i po8 po8)
abbrev po9:=b xN xN
abbrev xO:=a po9 po9
abbrev ppA:=D 5 xO poR
abbrev ppB:=a xN xN
abbrev ppC:=n aU nQ
abbrev IY:=d ppC ppC
abbrev IZ:=b Gb Gb
abbrev ppD:=c IM IM
abbrev ppE:=p F8 paV
abbrev ppF:=i (d ppE dU) TD
abbrev ppG:=C 5 (a (e IZ (e (my 5 14 9) (c IZ IZ))) (i ppD ppD)) (p Ss (a ppF nA))
abbrev I0:=B 5 ppG ppG
abbrev ppH:=c (a (u iN iN) (n iN peP)) (c vI gY)
abbrev I1:=i wQ wQ
abbrev ppI:=b (d (g cS Q8) (l Db Dd)) nB
abbrev ppJ:=F 10 (d (k (z ppH (b (d (a (i Sx wQ) I1) i8) ppH)) (B 1 ppI ppI)) (c xO poK)) I0
abbrev ppK:=A 65 (F 35 (F 15 poL poL) (C 20 (C 5 (A 5 poS poS) (D 5 (a IQ IQ) (B 5 (d poU poU) (a (j (F 1 poW poW) (G 3 (b poX poX) (b (i (d (a CV kK) HC) (b G6 G6)) (b Hz Hz)))) (b poZ poZ))))) (B 10 po7 po7))) (F 30 (C 20 (C 5 (A 5 ppA ppA) (D 5 (a xO xO) (B 5 (a ppB ppB) (b (a (a (F 5 wV (i (m (g cD cD) fX) (n aU BM))) IY) (a IY IY)) (a xL xL))))) (A 10 I0 I0)) (F 15 ppJ ppJ))
abbrev ppL:=t w4 w4
abbrev I2:=C 4 plR (k ppL ppL)
abbrev ppM:=g cG (g aB pkM)
abbrev ppN:=d (k ppM IE) pm7
abbrev ppO:=j ppN ppN
abbrev ppP:=E 12 (my 4 422 389) (B 6 ppO ppO)
abbrev ppQ:=C 24 (B 14 (B 7 (my 7 422 389) I2) (B 7 I2 I2)) (D 12 ppP ppP)
abbrev ppR:=g (g oH Fz) FA
abbrev ppS:=a BL BL
abbrev I3:=a BF Ih
abbrev ppT:=d (C 4 (k Hq (g jM jM)) (q ppR ppR)) (a (a (a ppS ppS) I3) (a I3 I3))
abbrev ppU:=A 7 ppT ppT
abbrev ppV:=g ppM (a xD eZ)
abbrev I4:=g ppV (g d0 (a jK VH))
abbrev I5:=z I4 I4
abbrev ppW:=a sH sH
abbrev xP:=c nH Zl
abbrev ppX:=a vW vW
abbrev ppY:=c ZK g0
abbrev ppZ:=q (a Em Em) (E 2 (my 2 106 97) IE)
abbrev pp0:=A 4 (c (j (a (a (c ppW ppW) xP) (a ppX pmY)) (j (a ppX (a oY (c G3 G3))) pm0)) (c ppY ppY)) (B 2 ppZ ppZ)
abbrev pp1:=D 7 pp0 pp0
abbrev pp2:=C 14 pp1 pp1
abbrev pp3:=Z 1 0 0 (V (U FZ)) (U (V (U FZ)))
abbrev pp4:=c (my 3 9 5) (a NQ cK)
abbrev I6:=a pp3 pp4
abbrev I7:=my 3 9 4
abbrev xQ:=l f7 (Y 12 0 0 pp4 (U (c I7 (b I7 I7))))
abbrev I8:=d I6 xQ
abbrev pp5:=d (a (O 1 a8 DT) (i jP jP)) I8
abbrev I9:=F 1 pp5 pp5
abbrev pp6:=d xQ xQ
abbrev Ja:=mz 7 9 4
abbrev pp7:=i (l (B 1 (my 4 7 5) Yz) (b Ja (b Ja Ja))) (l Ea (b (mz 8 8 3) (e (a bE g7) (n bI wB))))
abbrev pp8:=a (F 1 pp7 pp7) (l (d I6 I8) (i I6 pp6))
abbrev pp9:=k pp8 pp8
abbrev xR:=g oJ Ie
abbrev pqA:=b (mz 5 25 2) (e (a FW V0) Eg)
abbrev pqB:=s xR xR
abbrev pqC:=b (mz 3 105 3) (my 3 105 105)
abbrev pE:=l eB aQ
abbrev pqD:=a (a (a pE bU) aL) gP
abbrev pqE:=g pqD pqD
abbrev pqF:=b (mz 3 106 3) (my 3 106 106)
abbrev Jb:=a (a oK oK) xP
abbrev pqG:=g Jb (a paI xP)
abbrev pqH:=A 4 (g (a Jb Jb) pqG) (j pqG (j (a Iz xP) FY))
abbrev Jc:=g aB w9
abbrev pqI:=k (g vU jK) (g Jc Jc)
abbrev pqJ:=p (my 4 211 191) (c pqI (a d0 (a eZ eZ)))
abbrev pqK:=z pqJ pqJ
abbrev pqL:=my 4 422 396
abbrev pqM:=b d6 SP
abbrev pqN:=b vI vJ
abbrev xS:=a (a pqM Fd) pqN
abbrev pqO:=j eW (g Gg Ao)
abbrev pqP:=mz 5 26 3
abbrev pqQ:=a (v kU bH) Bz
abbrev pqR:=c (a Fc Fc) BW
abbrev pqS:=e Hr IA
abbrev Jd:=n kU d6
abbrev xT:=n aU GP
abbrev Je:=mz 5 53 3
abbrev pqT:=b Je Je
abbrev pqU:=g (a (B 2 (b pqP pqP) (g pqQ pqQ)) (a pqR pqN)) (b (g pqS (a (a Jd xT) (a xT xT))) pqT)
abbrev pqV:=mz 5 25 3
abbrev pqW:=c (g eW (a Mh cS)) r8
abbrev pqX:=D 4 IH IH
abbrev pqY:=g vU xD
abbrev pqZ:=a aB ZX
abbrev pq0:=d (k pqY pnZ) (a d0 (a pqZ pqZ))
abbrev pq1:=j pq0 pq0
abbrev pq2:=my 3 422 47
abbrev pq3:=x pq1 (x (b pq2 pq2) pq1)
abbrev pq4:=D 51 (B 25 (A 10 (A 4 (k (k I9 I9) (a I9 (l I8 (i xQ pp6)))) pp9) (A 4 (C 4 (E 1 xR (g (a pqA piU) pi0)) (q pqB pqB)) pp9)) (C 12 (D 10 (o (my 3 422 145) (p (my 3 422 417) (g (k pqC pqE) (a (a (a pkJ a4) wZ) pqF)))) (A 5 pqH pqH)) (A 6 pqK pqK))) (B 24 (C 16 (E 11 pqL (E 11 pqL (A 5 (j (j (a xS xS) (j xS (c pqO r8))) pqU) (j (g (g (b (a (l aW Mr) nQ) (b pqV pqV)) pqW) (g xS pqW)) pqU)))) (A 8 pqX pqX)) (B 12 pq3 pq3))
abbrev pq5:=my 2 105 54
abbrev pq6:=mz 2 51 1
abbrev xU:=a (c pq6 pq6) (a nV xA)
abbrev pq7:=e pq5 xU
abbrev Jf:=a cX cX
abbrev pq8:=g (a Jf Jf) (g Jf (g cX (a phA b6)))
abbrev pq9:=b (my 8 26 26) (mz 8 26 8)
abbrev prA:=b (my 8 13 13) (mz 8 13 8)
abbrev prB:=a iS cS
abbrev prC:=k (b (my 8 52 52) (mz 8 52 8)) (k pq9 (k prA (t prB prB)))
abbrev Jg:=b pmC pmD
abbrev Jh:=b (my 6 13 13) (mz 6 13 6)
abbrev prD:=j Jh (q oN (t oN oN))
abbrev prE:=m xU (j (b (my 6 52 52) (mz 6 52 6)) (j Jg prD))
abbrev prF:=d xU xU
abbrev prG:=X 0 0 0 vZ (V vZ)
abbrev Ji:=a m7 (a tR sL)
abbrev prH:=e (k (a Tg nJ) (g tT Ic)) (d Ji Ji)
abbrev Jj:=m prH prH
abbrev Jk:=k (a (a vO eW) iV) (t jG jG)
abbrev prI:=a Gy vN
abbrev xV:=d Jk (d prI prI)
abbrev prJ:=m Jk Jk
abbrev prK:=a (i Db M5) Sr
abbrev prL:=a (a prK prK) (b (mz 9 53 9) (my 9 53 53))
abbrev prM:=l (y zV bE) vG
abbrev prN:=B 2 (mz 5 16 2) (g prM prM)
abbrev prO:=mz 5 32 2
abbrev prP:=b prO prO
abbrev prQ:=b prP prP
abbrev prR:=b vJ vJ
abbrev prS:=c prR prR
abbrev prT:=i prS prS
abbrev jS:=my 3 13 10
abbrev prU:=c bM bM
abbrev prV:=b fD fD
abbrev prW:=c prV prV
abbrev prX:=i tX (d aL tO)
abbrev prY:=B 1 Jd Jd
abbrev prZ:=l Bx (b (mz 7 11 7) (my 7 11 11))
abbrev pr0:=d nV nV
abbrev Jl:=d pr0 pr0
abbrev Jm:=d Jl Jl
abbrev pr1:=j (b (my 7 32 29) (a (a cL kM) mP)) (j (b T5 T6) (a (w eL Hl) pbN))
abbrev pr2:=C 12 (A 7 (d (e (k prN prN) (c prQ prQ)) (a prT prT)) (F 4 (i (i (c (p wR (o jS (j prU v5))) (b Hj Hj)) (b (mz 8 13 7) (b Da Da))) (i prW prW)) (F 4 (b (my 13 17 16) (b prX prX)) (d (a (L 2 prY prY) (b (l bR pa9) (e dI UA))) (b (my 7 17 16) (b prZ prZ)))))) (B 9 (j (i Jm Jm) (w Jm (m Jl (m (e (my 2 27 15) nV) prD)))) (x (j (b (my 13 32 29) (a (i C3 Xz) (b (mz 13 17 13) (my 13 17 17)))) (d (j (c fM fM) (a (G 3 eM (o cV h3)) qO)) (b (my 9 33 32) (a (l (b (my 4 9 9) (mz 4 9 4)) Dd) (b (mz 9 19 9) (my 9 19 19)))))) (m pr1 pr1)))
abbrev Jn:=j (b (my 4 51 51) (mz 4 51 4)) (a (o It (a Fs gZ)) pn7)
abbrev pr3:=b (my 4 105 105) (mz 4 105 4)
abbrev pr4:=my 2 52 26
abbrev xW:=a bS (c dC dC)
abbrev Jo:=a (c pr4 pr4) (a (c dS dS) xW)
abbrev pr5:=mr 2 105
abbrev pr6:=a (t AD AD) hI
abbrev xX:=C 4 pr3 (a (A 4 iV (k pr6 pr6)) (b (my 4 53 53) (mz 4 53 4)))
abbrev pr7:=e o9 (e o9 Jo)
abbrev pr8:=a DO nF
abbrev pr9:=g (b (mz 3 32 3) (my 3 32 32)) (g cF (g aK (n bK aD)))
abbrev psA:=a f2 f2
abbrev psB:=mz 7 33 7
abbrev Jp:=b psB (my 7 33 33)
abbrev psC:=d (t pr9 pr9) (a (a psA psA) Jp)
abbrev xY:=a rM Gh
abbrev psD:=d xY xY
abbrev psE:=a E5 cF
abbrev xZ:=a BX tP
abbrev Jq:=d xZ xZ
abbrev psF:=d (j cF (j aK (j fL wT))) (a Jq (b (my 4 18 18) (mz 4 18 4)))
abbrev Jr:=mz 3 17 1
abbrev psG:=b Jr Jr
abbrev psH:=b (my 4 32 32) (mz 4 32 4)
abbrev psI:=T 1 bF d4
abbrev psJ:=g a7 psI
abbrev psK:=b (my 6 16 16) (mz 6 16 6)
abbrev d1:=mz 2 65 1
abbrev Js:=my 2 32 16
abbrev psL:=c xF xF
abbrev psM:=a N8 fF
abbrev psN:=a psL psM
abbrev Jt:=e d1 (e d1 (a (c Js Js) psN))
abbrev psO:=e d1 (e d1 (e d1 (e d1 Jt)))
abbrev psP:=d (b (mz 3 65 3) (my 3 65 65)) (d (c d1 d1) psO)
abbrev psQ:=d c5 c5
abbrev psR:=d psQ psQ
abbrev psS:=i psR psR
abbrev psT:=mr 2 32
abbrev g6:=mz 2 33 1
abbrev psU:=e g6 (e g6 psN)
abbrev psV:=e g6 (e g6 (e g6 (e g6 psU)))
abbrev psW:=B 10 (W (q psC psC) (A 6 (m (a psD psD) (m (a xY xY) (m psE (d (g EM (a kS aK)) psE)))) (x (a (i cX (b (my 10 13 13) (mz 10 13 10))) (b (mz 13 19 13) (my 13 19 19))) (m psF psF)))) (C 5 (d (C 5 (a Xc (a (b (my 3 17 16) (a gB (b (mz 3 11 3) (my 3 11 11)))) (c Jr psG))) (B 5 (my 10 65 63) (m (k psH (k (b (my 4 16 16) (mz 4 16 4)) (t psJ psJ))) (j R9 (j psK (j Gh (w cB poD))))))) (b (my 13 65 60) psP)) (B 5 (my 27 65 60) (j (q (a psS psS) (d (d (s psT psT) psH) (b (my 8 32 32) (mz 8 32 8)))) (m (d psU (e g6 psV)) (d (d (a (a Ev aK) R7) (b (my 4 33 33) (mz 4 33 4))) Jp)))))
abbrev x0:=my 2 12 9
abbrev psX:=a (e x0 pj6) (e Ed GO)
abbrev x1:=b wG w6
abbrev psY:=a x1 x1
abbrev psZ:=mz 5 10 2
abbrev ps0:=g (b (b H1 H1) pj9) (a (n (O 1 kX Zd) (c (b psZ psZ) piT)) (c (b vF vF) i8))
abbrev ps1:=g e0 (a (a (a (a n0 a9) bB) xA) jH)
abbrev ps2:=n aW bL
abbrev ps3:=a ps2 ps2
abbrev Ju:=k (k (D 4 (g (a psX psX) (g piY (g sB (a (E 1 sM (E 1 sM fT)) piZ)))) (j (a (a (a (B 1 IW (i Hc b5)) IL) x1) psY) (j psY (j x1 (o V3 (a sQ (c bU bU))))))) (g ps0 ps0)) (c (E 2 (my 2 211 206) (s ps1 ps1)) (a Z5 (a (a (b rY pqS) (a (a Gj Gj) i8)) (a pqA (a ps3 ps3)))))
abbrev Jv:=W Ju Ju
abbrev Jw:=C 18 Ju Jv
abbrev ps4:=B 117 (A 91 (A 46 (B 24 (C 12 (C 4 (q (d (j (b (my 4 52 52) (mz 4 52 4)) (j iV pqO)) (e pq5 pq7)) (t pq8 pq8)) (q prC prC)) (x (m prE prE) (x (d prF prF) (x pq7 (j (a (a (j prG HR) Jh) Jg) (j Jg (j Jh (a HR (n a6 prG))))))))) (C 12 (x Jj Jj) (B 12 (mz 33 105 31) (x (m xV xV) (d prJ prL))))) (F 23 pr2 pr2)) (A 46 (B 18 (C 15 (C 7 (q (d Jn pr3) (q (d Jo Jo) (q pk2 (s pr5 pr5)))) (m xX (d Jn pr7))) (C 7 (C 4 xX xX) (m xX (d Jn (e o9 pr7))))) (W (d (B 9 (mz 16 105 15) (x xV prJ)) (d (d Ji (a (a uI uI) (a uI r8))) (a (a pr8 pr8) (a UC UF)))) (m Jj (p (mz 17 105 16) (d xV prL))))) (F 23 psW psW))) (C 63 (C 27 Jw Jw) (C 36 Jw (C 18 Jv Jv)))
abbrev ps5:=k (a uN a4) (k oL pkI)
abbrev Jx:=d oM oM
abbrev Jy:=d Jx Jx
abbrev ps6:=d (k (a (a (g e9 iS) eW) (a xH xH)) (t w2 w2)) Jx
abbrev x2:=mz 2 17 1
abbrev x3:=e x2 psM
abbrev Jz:=e x2 (d x3 x3)
abbrev ps7:=d II II
abbrev x4:=a (a iW aL) gP
abbrev x5:=d jG (d x4 x4)
abbrev JA:=t x5 x5
abbrev ps8:=q (d ps7 ps7) JA
abbrev ps9:=a x4 x4
abbrev JB:=g a4 UY
abbrev ptA:=a j3 hL
abbrev pF:=c ptA ptA
abbrev x6:=d pF pF
abbrev x7:=i x6 x6
abbrev JC:=g kT kT
abbrev JD:=mz 3 32 2
abbrev ptB:=b JD JD
abbrev JE:=c ptB ptB
abbrev ptC:=l bE m4
abbrev ptD:=c ptC ptC
abbrev ptE:=i ptD ptD
abbrev ptF:=a ptE ptE
abbrev x8:=mz 3 33 2
abbrev pG:=b x8 x8
abbrev ptG:=c x8 pG
abbrev ptH:=my 3 33 22
abbrev ptI:=mz 9 33 9
abbrev ptJ:=a (d (e JC (a GW GW)) (d JE JE)) (d (c pG (a aI (a dG dG))) (b ptI (b ptI (my 9 33 33))))
abbrev JF:=mz 3 65 2
abbrev JG:=b JF JF
abbrev ptK:=c JF JG
abbrev ptL:=d (j (D 2 JD JC) (z x8 (j (a bQ bQ) (j aD (a eE kK))))) (c JG JG)
abbrev ptM:=C 5 (d ptK ptK) ptL
abbrev ptN:=d ptM (b (mz 13 65 12) psP)
abbrev ptO:=mz 7 65 7
abbrev ptP:=C 5 ptN (C 5 (b (mz 13 65 11) (d Jt (e d1 psO))) (d ptL (b ptO (b ptO (my 7 65 65)))))
abbrev ptQ:=g g0 (a jG v1)
abbrev JH:=s ptQ ptQ
abbrev ptR:=E 2 (my 2 211 197) JH
abbrev ptS:=B 2 ptR ptR
abbrev ptT:=D 4 ptS ptS
abbrev ptU:=C 8 ptT ptT
abbrev JI:=D 2 JH JH
abbrev JJ:=C 4 JI JI
abbrev ptV:=a pa8 (a tX nQ)
abbrev qaY:=B 299 (A 65 (B 39 (A 13 (x (d (d (x (g oH jG) (m ps5 ps5)) Jy) (d Jy Jy)) (d (m ps6 ps6) (a (a (i (d (e x2 (e x2 x3)) Jz) (d Jz Jz)) (b (mz 17 26 17) (my 17 26 26))) (b (mz 17 53 17) (my 17 53 53))))) (W (k ps8 ps8) (C 5 (k JA JA) (m (g x5 x5) (m ps9 (d (g (k a4 F3) JB) ps9)))))) (A 20 (F 10 (C 4 (j (q (a x7 x7) (d (e JC JE) (a ptF ptF))) (d (d (d (g (D 2 AA (g n8 n8)) (s At (E 1 (my 2 17 11) (T 1 a7 psI)))) ptG) (b psB Jp)) (d (e ptH (c pG pG)) (b (mz 8 33 7) psV)))) (q ptJ ptJ)) ptP) (F 10 (C 5 ptN (d ptM (b (mz 14 65 13) (d Jt (b (my 10 65 65) (mz 10 65 10)))))) ptP))) (C 33 (C 16 ptU ptU) (B 33 (my 33 211 197) (C 17 (C 8 JJ JJ) (W JJ (C 5 JI (b (m (g (g Gy o5) (a w2 v1)) (k xR (g JB JB))) (a (a (b (mz 5 52 5) (my 5 52 52)) ptV) (a ptV pj5))))))))) ps4
abbrev qaZ:=J 2691 (K 1339 (K 673 pUB pX0) (I 669 (I 338 (I 165 (I 85 (I 52 p33 (N (B 26 ZW ZW))) (N pbP)) (N (U (D 80 pbP (B 40 pcA pcA))))) (N (U (C 169 pd5 pd5)))) (N (U (F 336 (C 168 (A 80 (F 40 (F 22 (L 5 (L 9 peG peG) (p (t peM peM) (i (z (b e3 (b e3 peN)) (b (p e3 E3) peN)) (b v9 (b peO peO))))) (L 11 peV peV)) (B 20 pfC pfC)) (C 40 pfX pfX)) He) (C 168 He He)))))) (I 1375 (I 664 (I 336 p63 (N (U pmN))) (N (U p7S))) (N (U (C 728 (B 387 (A 130 ppK ppK) (C 192 (B 105 (C 45 ppQ ppQ) (C 56 (B 21 (B 14 ppU ppU) (B 21 (my 14 422 389) (C 12 (E 6 I4 I5) (x I5 I5)))) (A 28 pp2 pp2))) (C 96 pq4 pq4))) (B 429 ps4 qaY)))))
lemma qa0:M 1 2 2 0 2 0 0 1 246 0 0:=P rfl
lemma qa1:M 1 2 2 0 2 0 0 1 247 0 0:=P rfl
lemma qa2:M 1 2 2 0 2 0 0 1 248 0 0:=P rfl
lemma qa3:M 1 2 2 0 2 0 0 1 249 0 0:=P rfl
lemma qa4:M 1 2 2 0 2 0 0 1 250 0 0:=P rfl
lemma qa5:M 1 2 2 0 2 0 0 1 251 0 0:=P rfl
lemma qa6:M 1 2 2 0 2 0 0 1 252 0 0:=P rfl
lemma qa7:M 1 2 2 0 2 0 0 1 253 0 0:=P rfl
lemma qa8:M 1 2 2 0 2 0 0 1 254 0 0:=P rfl
lemma qa9:M 1 2 2 0 2 0 0 1 255 0 0:=P rfl
lemma qbA:M 1 2 2 0 2 0 0 1 256 0 0:=P rfl
lemma qbB:M 1 2 2 0 2 0 0 1 257 0 0:=P rfl
lemma qbC:M 1 2 2 0 2 0 0 1 258 0 0:=P rfl
lemma qbD:M 1 2 2 0 2 0 0 1 259 0 0:=P rfl
lemma qbE:M 1 2 2 0 2 0 0 1 260 0 0:=P rfl
lemma qbF:M 1 2 2 0 2 0 0 1 261 0 0:=P rfl
lemma qbG:M 1 2 2 0 2 0 0 1 262 0 0:=P rfl
lemma qbH:M 1 2 2 0 2 0 0 1 263 0 0:=P rfl
lemma qbI:M 1 2 2 0 2 0 0 1 264 0 0:=P rfl
lemma qbJ:M 1 2 2 0 2 0 0 1 265 0 0:=P rfl
lemma qbK:M 1 2 2 0 2 0 0 1 266 0 0:=P rfl
lemma qbL:M 1 2 2 0 2 0 0 1 267 0 0:=P rfl
lemma qbM:M 1 2 2 0 2 0 0 1 268 0 0:=P rfl
lemma qbN:M 1 2 2 0 2 0 0 1 269 0 0:=P rfl
lemma qbO:M 1 2 2 0 2 0 0 1 270 0 0:=P rfl
lemma qbP:M 1 2 2 0 2 0 0 1 271 0 0:=P rfl
lemma qbQ:M 1 2 2 0 2 0 0 1 272 0 0:=P rfl
lemma qbR:M 1 2 2 0 2 0 0 1 273 0 0:=P rfl
lemma qbT:M 1 2 2 0 2 0 0 1 274 0 0:=P rfl
lemma qbU:M 1 2 2 0 2 0 0 1 275 0 0:=P rfl
lemma qbV:M 1 2 2 0 2 0 0 1 276 0 0:=P rfl
lemma qbW:M 1 2 2 0 2 0 0 1 277 0 0:=P rfl
lemma qbX:M 1 2 2 0 2 0 0 1 278 0 0:=P rfl
lemma qbY:M 1 2 2 0 2 0 0 1 279 0 0:=P rfl
lemma qbZ:M 1 2 2 0 2 0 0 1 280 0 0:=P rfl
lemma qb0:M 1 2 2 0 2 0 0 1 281 0 0:=P rfl
lemma qb1:M 1 2 2 0 2 0 0 1 282 0 0:=P rfl
lemma qb2:M 1 2 2 0 2 0 0 1 283 0 0:=P rfl
lemma qb3:M 1 2 2 0 2 0 0 1 284 0 0:=P rfl
lemma qb4:M 1 2 2 0 2 0 0 1 285 0 0:=P rfl
lemma qb5:M 1 2 2 0 2 0 0 1 286 0 0:=P rfl
lemma qb6:M 1 2 2 0 2 0 0 1 287 0 0:=P rfl
lemma qb7:M 1 2 2 0 2 0 0 1 288 0 0:=P rfl
lemma qb8:M 1 2 2 0 2 0 0 1 289 0 0:=P rfl
lemma qb9:M 1 2 2 0 2 0 0 1 290 0 0:=P rfl
lemma qcA:M 1 2 2 0 2 0 0 1 291 0 0:=P rfl
lemma qcB:M 1 2 2 0 2 0 0 1 292 0 0:=P rfl
lemma qcC:M 1 2 2 0 2 0 0 1 293 0 0:=P rfl
lemma qcD:M 1 2 2 0 2 0 0 1 294 0 0:=P rfl
abbrev x9:=mz 2 7 2
lemma qcE:M 3 2 1 0 0 0 3 1 295 0 0:=R rfl
lemma qcF:M 3 2 1 0 0 0 3 1 295 0 1:=R rfl
lemma qcG:M 1 2 2 0 2 0 0 1 298 0 0:=P rfl
lemma qcH:M 1 2 2 0 2 0 0 1 299 0 0:=P rfl
lemma qcI:M 1 3 3 0 4 0 1 1 300 0 0:=P rfl
lemma qcJ:M 1 3 3 0 4 0 1 1 301 0 0:=P rfl
lemma qcK:M 1 3 3 0 4 0 1 1 302 0 0:=P rfl
lemma qcL:M 1 3 3 0 4 0 1 1 303 0 0:=P rfl
lemma qcM:M 1 3 3 0 4 1 0 1 304 0 0:=P rfl
lemma qcN:M 1 3 3 0 4 0 1 1 305 0 0:=P rfl
abbrev qcO:=h (r (f (h (h (h qa0 qa1) (h qa2 (h qa3 (h qa4 (h qa5 (h qa6 (h qa7 (h qa8 (h qa9 qbA))))))))) (h (h qbB (h qbC (h qbD (h qbE qbF)))) (h (h qbG (h qbH qbI)) (h qbJ (h qbK (h qbL (h qbM (h qbN (h qbO (h qbP (h qbQ qbR))))))))))) (N (U (V (U (mz 2 28 2)))))) (N (U (V pkA)))) (h (r (f (h (h qbT (h qbU (h qbV qbW))) (h (h qbX qbY) (h qbZ (h qb0 (h qb1 (h qb2 (h qb3 (h qb4 (h qb5 qb6))))))))) (N (U (V (U Ee))))) (N (U (V FJ)))) (h (r (f (h qb7 (h qb8 (h qb9 (h qcA (h qcB (h qcC qcD)))))) (N (U (V (U x9))))) (N (U (V e7)))) (h (r (f (f qcE qcF) (N (U (V (U aC))))) (N (U (V aY)))) (h (r (f (h qcG qcH) (N (U (V (U aN))))) (N (U c2))) (h qcI (h qcJ (h qcK (h qcL (h qcM qcN)))))))))
lemma qcP:M 1 2 2 0 2 0 0 1 306 0 0:=P rfl
lemma qcQ:M 1 2 2 0 2 0 0 1 307 0 0:=P rfl
lemma qcR:M 1 2 2 0 2 0 0 1 308 0 0:=P rfl
lemma qcS:M 1 2 2 0 2 0 0 1 309 0 0:=P rfl
lemma qcT:M 1 2 2 0 2 0 0 1 310 0 0:=P rfl
lemma qcU:M 1 2 2 0 2 0 0 1 311 0 0:=P rfl
lemma qcV:M 1 2 2 0 2 0 0 1 312 0 0:=P rfl
lemma qcW:M 1 2 2 0 2 0 0 1 313 0 0:=P rfl
lemma qcX:M 1 2 2 0 2 0 0 1 314 0 0:=P rfl
lemma qcY:M 1 2 2 0 2 0 0 1 315 0 0:=P rfl
lemma qcZ:M 1 2 2 0 2 0 0 1 316 0 0:=P rfl
lemma qc0:M 1 2 2 0 2 0 0 1 317 0 0:=P rfl
lemma qc1:M 1 2 2 0 2 0 0 1 318 0 0:=P rfl
abbrev JK:=mz 2 13 2
lemma qc2:M 1 2 2 0 2 0 0 1 319 0 0:=P rfl
lemma qc3:M 1 2 2 0 2 0 0 1 320 0 0:=P rfl
lemma qc4:M 1 2 2 0 2 0 0 1 321 0 0:=P rfl
lemma qc5:M 1 2 2 0 2 0 0 1 322 0 0:=P rfl
lemma qc6:M 1 2 2 0 2 0 0 1 323 0 0:=P rfl
lemma qc7:M 1 2 2 0 2 0 0 1 324 0 0:=P rfl
lemma qc8:M 3 2 1 0 0 0 3 1 325 0 0:=R rfl
lemma qc9:M 3 2 1 0 0 0 3 1 325 0 1:=R rfl
lemma qdA:M 1 2 2 0 2 0 0 1 328 0 0:=P rfl
lemma qdB:M 1 2 2 0 2 0 0 1 329 0 0:=P rfl
lemma qdC:M 1 3 3 0 4 0 1 1 330 0 0:=P rfl
lemma qdD:M 1 3 3 0 4 0 1 1 331 0 0:=P rfl
lemma qdE:M 1 3 3 0 4 0 1 1 332 0 0:=P rfl
lemma qdF:M 1 3 3 0 4 0 1 1 333 0 0:=P rfl
lemma qdG:M 1 3 3 0 4 1 0 1 334 0 0:=P rfl
lemma qdH:M 1 3 3 0 4 0 1 1 335 0 0:=P rfl
lemma qdI:M 1 2 2 0 2 0 0 1 336 0 0:=P rfl
lemma qdJ:M 1 2 2 0 2 0 0 1 337 0 0:=P rfl
lemma qdK:M 1 2 2 0 2 0 0 1 338 0 0:=P rfl
lemma qdL:M 1 2 2 0 2 0 0 1 339 0 0:=P rfl
lemma qdM:M 1 2 2 0 2 0 0 1 340 0 0:=P rfl
lemma qdN:M 1 2 2 0 2 0 0 1 341 0 0:=P rfl
lemma qdO:M 1 2 2 0 2 0 0 1 342 0 0:=P rfl
lemma qdP:M 1 2 2 0 2 0 0 1 343 0 0:=P rfl
lemma qdQ:M 1 2 2 0 2 0 0 1 344 0 0:=P rfl
lemma qdR:M 1 2 2 0 2 0 0 1 345 0 0:=P rfl
lemma qdS:M 1 2 2 0 2 0 0 1 346 0 0:=P rfl
lemma qdT:M 1 2 2 0 2 0 0 1 347 0 0:=P rfl
lemma qdU:M 1 2 2 0 2 0 0 1 348 0 0:=P rfl
lemma qdV:M 1 2 2 0 2 0 0 1 349 0 0:=P rfl
lemma qdW:M 1 2 2 0 2 0 0 1 350 0 0:=P rfl
lemma qdX:M 1 2 2 0 2 0 0 1 351 0 0:=P rfl
lemma qdY:M 1 2 2 0 2 0 0 1 352 0 0:=P rfl
lemma qdZ:M 1 2 2 0 2 0 0 1 353 0 0:=P rfl
lemma qd0:M 1 2 2 0 2 0 0 1 354 0 0:=P rfl
lemma qd1:M 1 2 2 0 2 0 0 1 355 0 0:=P rfl
lemma qd2:M 1 2 2 0 2 0 0 1 356 0 0:=P rfl
lemma qd3:M 1 2 2 0 2 0 0 1 357 0 0:=P rfl
lemma qd4:M 1 2 2 0 2 0 0 1 358 0 0:=P rfl
lemma qd5:M 1 2 2 0 2 0 0 1 359 0 0:=P rfl
lemma qd6:M 1 2 2 0 2 0 0 1 360 0 0:=P rfl
lemma qd7:M 1 2 2 0 2 0 0 1 361 0 0:=P rfl
lemma qd8:M 1 2 2 0 2 0 0 1 362 0 0:=P rfl
lemma qd9:M 1 3 3 0 4 0 1 1 363 0 0:=P rfl
lemma qeA:M 1 3 3 0 4 0 1 1 364 0 0:=P rfl
lemma qeB:M 1 3 3 0 4 0 1 1 365 0 0:=P rfl
lemma qeC:M 1 3 3 0 4 0 1 1 366 0 0:=P rfl
lemma qeD:M 1 3 3 0 4 1 0 1 367 0 0:=P rfl
lemma qeE:M 1 3 3 0 4 0 1 1 368 0 0:=P rfl
abbrev qeF:=h qcO (h (h (r (f (h (h qcP (h qcQ qcR)) (h (h qcS qcT) (h qcU (h qcV (h qcW (h qcX (h qcY (h qcZ (h qc0 qc1))))))))) (N (U (V (U JK))))) (N (U (V q2)))) (h (r (f (h qc2 (h qc3 (h qc4 (h qc5 (h qc6 qc7))))) (N (U (V (U hC))))) (N (U (V k0)))) (h (r (f (f qc8 qc9) (N (U (V (U aC))))) (N (U (V aY)))) (h (r (f (h qdA qdB) (N (U (V (U aN))))) (N (U c2))) (h qdC (h qdD (h qdE (h qdF (h qdG qdH))))))))) (h (r (f (h (h qdI (h qdJ (h qdK qdL))) (h (h qdM qdN) (h qdO (h qdP (h qdQ (h qdR (h qdS (h qdT (h qdU qdV))))))))) (N (U (V (U Ee))))) (N (U (V FJ)))) (h (r (f (h qdW (h qdX (h qdY (h qdZ (h qd0 (h qd1 qd2)))))) (N (U (V (U x9))))) (N (U (V e7)))) (h (r (f (h qd3 (h qd4 (h qd5 qd6))) (N (U (V (U h0))))) (N (U (V Ak)))) (h (r (f (h qd7 qd8) (N (U (V (U aN))))) (N (U c2))) (h qd9 (h qeA (h qeB (h qeC (h qeD qeE))))))))))
abbrev pH:=a mW c1
abbrev yA:=a eV eV
abbrev JL:=a (a pH eV) yA
abbrev JM:=e i4 JL
abbrev ptW:=o i4 JM
abbrev pI:=a (a (d pH pH) Sn) (d yA yA)
abbrev ptX:=a iF iF
abbrev ptY:=a (a dW iF) ptX
abbrev ptZ:=o ptY JM
abbrev JN:=m pI ptZ
lemma qeG:M 1 2 2 0 2 0 0 1 369 0 0:=P rfl
lemma qeH:M 1 2 2 0 2 0 0 1 370 0 0:=P rfl
lemma qeI:M 1 2 2 0 2 0 0 1 371 0 0:=P rfl
lemma qeJ:M 1 2 2 0 2 0 0 1 372 0 0:=P rfl
lemma qeK:M 1 2 2 0 2 0 0 1 373 0 0:=P rfl
lemma qeL:M 1 2 2 0 2 0 0 1 374 0 0:=P rfl
lemma qeM:M 1 2 2 0 2 0 0 1 375 0 0:=P rfl
lemma qeN:M 1 2 2 0 2 0 0 1 376 0 0:=P rfl
lemma qeO:M 1 2 2 0 2 0 0 1 377 0 0:=P rfl
lemma qeP:M 1 2 2 0 2 0 0 1 378 0 0:=P rfl
lemma qeQ:M 1 2 2 0 2 0 0 1 379 0 0:=P rfl
lemma qeR:M 1 2 2 0 2 0 0 1 380 0 0:=P rfl
lemma qeT:M 1 2 2 0 2 0 0 1 381 0 0:=P rfl
lemma qeU:M 1 2 2 0 2 0 0 1 382 0 0:=P rfl
lemma qeV:M 1 2 2 0 2 0 0 1 383 0 0:=P rfl
lemma qeW:M 1 2 2 0 2 0 0 1 384 0 0:=P rfl
lemma qeX:M 1 2 2 0 2 0 0 1 385 0 0:=P rfl
lemma qeY:M 1 2 2 0 2 0 0 1 386 0 0:=P rfl
lemma qeZ:M 3 2 1 0 0 0 3 1 387 0 0:=R rfl
lemma qe0:M 3 2 1 0 0 0 3 1 387 0 1:=R rfl
lemma qe1:M 1 2 2 0 2 0 0 1 390 0 0:=P rfl
lemma qe2:M 1 2 2 0 2 0 0 1 391 0 0:=P rfl
lemma qe3:M 1 3 3 0 4 0 1 1 392 0 0:=P rfl
lemma qe4:M 1 3 3 0 4 0 1 1 393 0 0:=P rfl
lemma qe5:M 1 3 3 0 4 0 1 1 394 0 0:=P rfl
lemma qe6:M 1 3 3 0 4 0 1 1 395 0 0:=P rfl
lemma qe7:M 1 3 3 0 4 1 0 1 396 0 0:=P rfl
lemma qe8:M 1 3 3 0 4 0 1 1 397 0 0:=P rfl
lemma qe9:M 1 2 2 0 2 0 0 1 398 0 0:=P rfl
lemma qfA:M 1 2 2 0 2 0 0 1 399 0 0:=P rfl
lemma qfB:M 1 2 2 0 2 0 0 1 400 0 0:=P rfl
lemma qfC:M 1 2 2 0 2 0 0 1 401 0 0:=P rfl
lemma qfD:M 1 2 2 0 2 0 0 1 402 0 0:=P rfl
lemma qfE:M 1 2 2 0 2 0 0 1 403 0 0:=P rfl
lemma qfF:M 1 2 2 0 2 0 0 1 404 0 0:=P rfl
lemma qfG:M 1 2 2 0 2 0 0 1 405 0 0:=P rfl
lemma qfH:M 1 2 2 0 2 0 0 1 406 0 0:=P rfl
lemma qfI:M 1 2 2 0 2 0 0 1 407 0 0:=P rfl
lemma qfJ:M 1 2 2 0 2 0 0 1 408 0 0:=P rfl
lemma qfK:M 1 2 2 0 2 0 0 1 409 0 0:=P rfl
lemma qfL:M 1 2 2 0 2 0 0 1 410 0 0:=P rfl
lemma qfM:M 1 2 2 0 2 0 0 1 411 0 0:=P rfl
lemma qfN:M 1 2 2 0 2 0 0 1 412 0 0:=P rfl
lemma qfO:M 1 2 2 0 2 0 0 1 413 0 0:=P rfl
lemma qfP:M 1 2 2 0 2 0 0 1 414 0 0:=P rfl
lemma qfQ:M 1 2 2 0 2 0 0 1 415 0 0:=P rfl
lemma qfR:M 1 2 2 0 2 0 0 1 416 0 0:=P rfl
lemma qfS:M 1 2 2 0 2 0 0 1 417 0 0:=P rfl
lemma qfT:M 3 2 1 0 0 0 3 1 418 0 0:=R rfl
lemma qfU:M 3 2 1 0 0 0 3 1 418 0 1:=R rfl
lemma qfV:M 1 2 2 0 2 0 0 1 421 0 0:=P rfl
lemma qfW:M 1 2 2 0 2 0 0 1 422 0 0:=P rfl
lemma qfX:M 1 3 3 0 4 0 1 1 423 0 0:=P rfl
lemma qfY:M 1 3 3 0 4 0 1 1 424 0 0:=P rfl
lemma qfZ:M 1 3 3 0 4 0 1 1 425 0 0:=P rfl
lemma qf0:M 1 3 3 0 4 0 1 1 426 0 0:=P rfl
lemma qf1:M 1 3 3 0 4 1 0 1 427 0 0:=P rfl
lemma qf2:M 1 3 3 0 4 0 1 1 428 0 0:=P rfl
lemma qf3:M 1 2 2 0 2 0 0 1 429 0 0:=P rfl
lemma qf4:M 1 2 2 0 2 0 0 1 430 0 0:=P rfl
lemma qf5:M 1 2 2 0 2 0 0 1 431 0 0:=P rfl
lemma qf6:M 1 2 2 0 2 0 0 1 432 0 0:=P rfl
lemma qf7:M 1 2 2 0 2 0 0 1 433 0 0:=P rfl
lemma qf8:M 1 2 2 0 2 0 0 1 434 0 0:=P rfl
lemma qf9:M 1 2 2 0 2 0 0 1 435 0 0:=P rfl
lemma qgA:M 1 2 2 0 2 0 0 1 436 0 0:=P rfl
lemma qgB:M 1 2 2 0 2 0 0 1 437 0 0:=P rfl
lemma qgC:M 1 2 2 0 2 0 0 1 438 0 0:=P rfl
lemma qgD:M 1 2 2 0 2 0 0 1 439 0 0:=P rfl
lemma qgE:M 1 2 2 0 2 0 0 1 440 0 0:=P rfl
lemma qgF:M 1 2 2 0 2 0 0 1 441 0 0:=P rfl
lemma qgG:M 1 2 2 0 2 0 0 1 442 0 0:=P rfl
lemma qgH:M 1 2 2 0 2 0 0 1 443 0 0:=P rfl
lemma qgI:M 1 2 2 0 2 0 0 1 444 0 0:=P rfl
lemma qgJ:M 1 2 2 0 2 0 0 1 445 0 0:=P rfl
lemma qgK:M 1 2 2 0 2 0 0 1 446 0 0:=P rfl
lemma qgL:M 1 2 2 0 2 0 0 1 447 0 0:=P rfl
lemma qgM:M 3 2 1 0 0 0 3 1 448 0 0:=R rfl
lemma qgN:M 3 2 1 0 0 0 3 1 448 0 1:=R rfl
lemma qgO:M 1 2 2 0 2 0 0 1 451 0 0:=P rfl
lemma qgP:M 1 2 2 0 2 0 0 1 452 0 0:=P rfl
lemma qgQ:M 1 3 3 0 4 0 1 1 453 0 0:=P rfl
lemma qgR:M 1 3 3 0 4 0 1 1 454 0 0:=P rfl
lemma qgS:M 1 3 3 0 4 0 1 1 455 0 0:=P rfl
lemma qgT:M 1 3 3 0 4 0 1 1 456 0 0:=P rfl
lemma qgU:M 1 3 3 0 4 1 0 1 457 0 0:=P rfl
lemma qgV:M 1 3 3 0 4 0 1 1 458 0 0:=P rfl
lemma qgW:M 1 2 2 0 2 0 0 1 459 0 0:=P rfl
lemma qgX:M 1 2 2 0 2 0 0 1 460 0 0:=P rfl
lemma qgY:M 1 2 2 0 2 0 0 1 461 0 0:=P rfl
lemma qgZ:M 1 2 2 0 2 0 0 1 462 0 0:=P rfl
lemma qg0:M 1 2 2 0 2 0 0 1 463 0 0:=P rfl
lemma qg1:M 3 2 1 0 0 0 3 1 464 0 0:=R rfl
lemma qg2:M 3 2 1 0 0 0 3 1 464 0 1:=R rfl
lemma qg3:M 1 3 3 0 4 0 1 1 467 0 0:=P rfl
lemma qg4:M 1 3 3 0 4 0 1 1 468 0 0:=P rfl
lemma qg5:M 1 3 3 0 4 0 1 1 469 0 0:=P rfl
lemma qg6:M 1 3 3 0 4 0 1 1 470 0 0:=P rfl
lemma qg7:M 1 3 3 0 4 0 1 1 471 0 0:=P rfl
lemma qg8:M 1 3 3 0 4 1 0 1 472 0 0:=P rfl
lemma qg9:M 1 3 3 0 4 0 1 1 473 0 0:=P rfl
lemma qhA:M 1 2 2 0 2 0 0 1 474 0 0:=P rfl
lemma qhB:M 1 2 2 0 2 0 0 1 475 0 0:=P rfl
lemma qhC:M 1 2 2 0 2 0 0 1 476 0 0:=P rfl
lemma qhD:M 1 2 2 0 2 0 0 1 477 0 0:=P rfl
lemma qhE:M 1 2 2 0 2 0 0 1 478 0 0:=P rfl
lemma qhF:M 1 2 2 0 2 0 0 1 479 0 0:=P rfl
lemma qhG:M 1 2 2 0 2 0 0 1 480 0 0:=P rfl
lemma qhH:M 3 2 1 0 0 0 3 1 481 0 0:=R rfl
lemma qhI:M 3 2 1 0 0 0 3 1 481 0 1:=R rfl
lemma qhJ:M 1 2 2 0 2 0 0 1 484 0 0:=P rfl
lemma qhK:M 1 2 2 0 2 0 0 1 485 0 0:=P rfl
lemma qhL:M 1 3 3 0 4 0 1 1 486 0 0:=P rfl
lemma qhM:M 1 3 3 0 4 0 1 1 487 0 0:=P rfl
lemma qhN:M 1 3 3 0 4 0 1 1 488 0 0:=P rfl
lemma qhO:M 1 3 3 0 4 0 1 1 489 0 0:=P rfl
lemma qhP:M 1 3 3 0 4 1 0 1 490 0 0:=P rfl
lemma qhQ:M 1 3 3 0 4 0 1 1 491 0 0:=P rfl
abbrev qhR:=h (h (h (r (f (h (h qeG (h qeH qeI)) (h qeJ (h qeK (h qeL (h qeM (h qeN (h qeO (h qeP (h qeQ qeR))))))))) (N (U (V (U (mz 2 12 2)))))) (N (U (V pe5)))) (h (r (f (h qeT (h qeU (h qeV (h qeW (h qeX qeY))))) (N (U (V (U hC))))) (N (U (V k0)))) (h (r (f (f qeZ qe0) (N (U (V (U aC))))) (N (U (V aY)))) (h (r (f (h qe1 qe2) (N (U (V (U aN))))) (N (U c2))) (h qe3 (h qe4 (h qe5 (h qe6 (h qe7 qe8))))))))) (h (r (f (h (h qe9 (h qfA qfB)) (h (h qfC qfD) (h qfE (h qfF (h qfG (h qfH (h qfI (h qfJ (h qfK qfL))))))))) (N (U (V (U JK))))) (N (U (V q2)))) (h (r (f (h qfM (h qfN (h qfO (h qfP (h qfQ (h qfR qfS)))))) (N (U (V (U x9))))) (N (U (V e7)))) (h (r (f (f qfT qfU) (N (U (V (U aC))))) (N (U (V aY)))) (h (r (f (h qfV qfW) (N (U (V (U aN))))) (N (U c2))) (h qfX (h qfY (h qfZ (h qf0 (h qf1 qf2)))))))))) (h (h (r (f (h (h qf3 (h qf4 qf5)) (h (h qf6 qf7) (h qf8 (h qf9 (h qgA (h qgB (h qgC (h qgD (h qgE qgF))))))))) (N (U (V (U JK))))) (N (U (V q2)))) (h (r (f (h qgG (h qgH (h qgI (h qgJ (h qgK qgL))))) (N (U (V (U hC))))) (N (U (V k0)))) (h (r (f (f qgM qgN) (N (U (V (U aC))))) (N (U (V aY)))) (h (r (f (h qgO qgP) (N (U (V (U aN))))) (N (U c2))) (h qgQ (h qgR (h qgS (h qgT (h qgU qgV))))))))) (h (h (r (f (h qgW (h qgX (h qgY (h qgZ qg0)))) (N (U (V (U tD))))) (N (U (V kJ)))) (h (r (f (f qg1 qg2) (N (U (V (U aC))))) (N (U (V aY)))) (h qg3 (h qg4 (h qg5 (h qg6 (h qg7 (h qg8 qg9)))))))) (h (r (f (h qhA (h qhB (h qhC (h qhD (h qhE (h qhF qhG)))))) (N (U (V (U x9))))) (N (U (V e7)))) (h (r (f (f qhH qhI) (N (U (V (U aC))))) (N (U (V aY)))) (h (r (f (h qhJ qhK) (N (U (V (U aN))))) (N (U c2))) (h qhL (h qhM (h qhN (h qhO (h qhP qhQ))))))))))
abbrev JO:=mz 3 61 2
abbrev yB:=c JO (b JO JO)
abbrev pt0:=e vA iM
abbrev jT:=d pt0 Si
abbrev pt1:=a jT jT
abbrev pt2:=b (mz 8 15 7) A3
abbrev JP:=d pt0 pt2
abbrev pt3:=a JP JP
abbrev pt4:=d (j pt1 (j jT (m (a h8 pj8) St))) (a pt3 (d RP (a (i (d IN IN) (b IU poP)) Tr)))
abbrev pt5:=i (d dX pt2) eF
abbrev pt6:=s pc4 (c vH dS)
abbrev pt7:=e pt6 H8
abbrev pt8:=F 2 pt5 (t pt7 pt7)
abbrev pt9:=k pt8 pt8
abbrev puA:=g eO eO
abbrev puB:=g puA kS
abbrev puC:=d wN wN
abbrev puD:=d GI GI
abbrev puE:=b (my 9 27 26) (a (l tP (v a0 S2)) (b (mz 9 16 9) (my 9 16 16)))
abbrev puF:=d (j (d i0 i0) (l (e m5 fR) Nz)) puE
abbrev puG:=i puF (b (my 16 27 26) (d BU BU))
abbrev puH:=g dW gV
abbrev puI:=k puH EF
abbrev JQ:=mz 3 123 2
abbrev yC:=b JQ JQ
abbrev JR:=c JQ yC
abbrev JS:=a (a dW gI) ptX
abbrev puJ:=d (e puI JR) (e JS (d JR JR))
abbrev pJ:=mz 2 123 1
abbrev puK:=a bX psL
abbrev puL:=a (c iL iL) puK
abbrev puM:=my 2 62 31
abbrev puN:=a F2 aD
abbrev puO:=mz 3 62 2
abbrev JT:=b puO puO
abbrev JU:=c JT JT
abbrev puP:=k (C 4 yB (g (z CR (g (k a2 puA) puN)) (s mX gV))) (e EF JU)
abbrev JV:=c yC yC
abbrev puQ:=a mB fZ
abbrev puR:=e (my 2 123 81) (a (a n3 rN) (a puQ puQ))
abbrev JW:=x pI ptW
abbrev puS:=x (d pI (d JL (c puR puR))) JW
abbrev puT:=a mU mU
abbrev puU:=m JW (d JM (a (a (a Ay CP) mU) puT))
abbrev puV:=i (e (a j0 vL) pF) (b (my 9 13 12) S3)
abbrev puW:=F 2 uU (F 1 puV puV)
abbrev JX:=b (mz 5 16 5) (my 5 16 16)
abbrev JY:=l SH (i rD (b (mz 11 15 11) (my 11 15 15)))
abbrev yD:=b (my 15 27 25) JY
abbrev jU:=my 3 27 11
abbrev puX:=b (my 9 27 25) (a (i Dc Dc) CO)
abbrev puY:=a i0 i0
abbrev puZ:=a gB gB
abbrev JZ:=mz 3 53 1
abbrev J0:=b JZ JZ
abbrev pu0:=a pq9 (a prA (d oF oF))
abbrev J1:=c Be xF
abbrev pu1:=a (Z 1 0 0 (U (V hB)) p9) J1
abbrev pu2:=d (a nG jH) (a (a pu1 pu1) (a (a (y bR bR) r0) (c (mz 2 28 1) (my 2 28 14))))
abbrev pu3:=t pu2 pu2
abbrev pu4:=c g1 g1
abbrev pu5:=e n8 (i pu4 pu4)
abbrev pu6:=k (d nS nS) (k (d nT nT) (F 1 pu5 pu5))
abbrev pu7:=C 4 (a (i jT jT) yD) (q pu6 pu6)
abbrev pu8:=my 3 31 20
abbrev J2:=e dV puK
abbrev J3:=e dV J2
abbrev pu9:=e dV J3
abbrev pvA:=e dV pu9
abbrev pvB:=b RT RU
abbrev J4:=e dV (e dV pvA)
abbrev pvC:=b (mz 13 31 12) (d gJ (d eR J4))
abbrev pvD:=D 2 mX (E 2 (my 2 31 20) (g oW Cc))
abbrev pvE:=b (mz 14 31 13) (d J3 (b (my 10 31 31) (mz 10 31 10)))
abbrev qiJ:=K 59 (K 31 (I 14 (K 6 (K 3 (K 6 (f qeF (N (U (V JL)))) (N (U (V ptW)))) (N (U (V JN)))) (N (U (V (m JN JN))))) (K 7 (K 7 (f (f qhR (N (U (V (a yB mO))))) (N (U (V (a (d yB yB) CT))))) (N (U (V (A 4 (j (a mV mV) Su) Sl))))) (N (U (V (A 4 pt4 pt9)))))) (N (U (V (A 15 (W (A 4 (d (j pt1 (j jT (d (e puB CE) (b (mz 8 16 7) (a puC puC))))) (a pt3 (a JP (i puD puD)))) pt9) (A 6 (j (i CY Qr) puG) (j SM tK))) (W (m puJ puJ) (x (d (e puI (c yC JS)) (b (mz 7 123 6) (e pJ (e pJ (e pJ (e pJ (e pJ (a puL (c puM puM))))))))) (d puP (d JV JV))))))))) (N (U (V (A 29 (C 15 (W puS puU) (W puS (m JW (d ptZ (e (my 3 123 83) pI))))) (F 15 (C 7 (k (w puW (i puF (d (e iC (b (my 5 27 26) (a (l aW kV) JX))) puE))) (i puW (i yD (d (e jU V5) puX)))) (C 4 (d (d (a (j puY (p Hm paW)) (a puY (b Hp (a puZ cA)))) (a (c J0 J0) (a nS (a nT (c vD vD))))) (b (my 8 106 99) (a pu0 pu0))) (B 4 (my 16 106 90) (q pu3 pu3)))) (F 7 (F 4 pu7 pu7) (C 4 (d (d (a (e (z pu8 (j aI (a fX aD))) eV) (b (mz 6 31 5) pvA)) (a pvB pvB)) (a pvC pvC)) (d (d (E 4 JT (k pvD pvD)) (d JU JU)) (a pvE pvE)))))))))
abbrev J5:=g puH (a iJ iF)
abbrev J6:=mz 9 9 9
abbrev pvF:=l Sd (b J6 (X 0 0 0 (V J6) J6))
abbrev pvG:=d (D 2 J5 J5) (a (a (a pvF pvF) mU) puT)
abbrev pvH:=C 4 pvG pvG
abbrev J7:=n h6 iD
abbrev pvI:=a f0 (a J7 J7)
abbrev pvJ:=g (a (a f0 f0) pvI) (a (c gV Sm) pvI)
abbrev pvK:=q (e J5 (a RO yA)) (t pvJ pvJ)
abbrev pvL:=a c5 nL
abbrev J8:=d pvL pvL
abbrev pvM:=b (my 8 27 25) (d J8 J8)
abbrev pvN:=d (d (o jU Ep) (b (my 4 27 25) J8)) pvM
abbrev pvO:=c jU (a (a eP eP) fM)
abbrev pvP:=e dV J4
abbrev pvQ:=C 14 (C 8 pvH pvH) (x (C 4 pvK pvK) (j (j (b (mz 27 30 25) (i JY JY)) (w yD pvN)) (a (w (d (d pvO pvO) puX) pvN) (b (mz 27 31 25) (d (d eR pvP) (d pu9 (b (mz 11 31 11) (my 11 31 31))))))))
abbrev pvR:=mz 3 60 2
abbrev pvS:=m pI (m (a (c (my 3 60 40) (b pvR pvR)) (a (y (y pbH (c iP Ax)) (c vA lD)) (c ptH pG))) (c i4 ptY))
abbrev pvT:=W (m pvS pvS) puU
abbrev pvU:=a (a mN c1) ptG
abbrev pvV:=d pvU pvU
abbrev J9:=a xJ xJ
abbrev pvW:=k (e dW J9) (k (e aI xJ) (q mZ (k J7 (g Cl Cl))))
abbrev pvX:=C 4 pt4 (C 4 (e (my 3 61 41) (d pvV pvV)) (q pvW pvW))
abbrev pvY:=w (i (d (d (g pg8 Ze) (a pF pF)) (a x6 x6)) (i x7 x7)) tK
abbrev pvZ:=my 3 12 4
abbrev pv0:=a (e pvZ u1) (b nH (d nE nE))
abbrev pv1:=d pv0 pv0
abbrev pv2:=b (mz 3 12 1) pvZ
abbrev Ka:=a cK vL
abbrev e5:=c c0 c0
abbrev yE:=e c0 e5
abbrev pv3:=a aZ aF
abbrev yF:=a bC aJ
abbrev pv4:=l sP d9
abbrev yG:=a bZ bZ
abbrev pv5:=o (my 3 123 62) (a (a (a pv4 gA) (c bZ bZ)) (c yG yG))
abbrev yH:=m (a (a (a TG b0) jD) yE) (o (a (a pv3 yF) (a yF yF)) pv5)
abbrev pv6:=x yH yH
abbrev pv7:=l eI bA
abbrev pv8:=my 2 15 5
abbrev pv9:=my 2 31 10
abbrev pwA:=my 2 62 24
abbrev pwB:=a Q2 fZ
abbrev pwC:=a (a n3 (a dM fZ)) (a pwB pwB)
abbrev pwD:=g cA s0
abbrev yI:=a phV mP
abbrev pwE:=a (a GN GN) yI
abbrev Kb:=C 12 pv6 (x yH (x (b (my 7 123 102) (a pwE (a yI yI))) (o (a (a (a (a fV aD) aF) bZ) yG) pv5)))
abbrev Kc:=a GH aF
abbrev Kd:=a (c (my 3 15 9) e1) l6
abbrev pwF:=n eP kY
abbrev pwG:=a bO (a pwF pwF)
abbrev Ke:=d Kd pwG
abbrev pwH:=d (s Kc Kc) Ke
abbrev Kf:=q pwH pwH
abbrev pwI:=a dT gN
abbrev pwJ:=a (a kY m2) HX
abbrev pwK:=a (a p2 k6) dU
abbrev yJ:=a aQ aD
abbrev pwL:=w (d (a (b jS iW) TC) (d pwJ pwJ)) (t (t pwK pwK) (g (d (c yJ yJ) (c yJ (e x0 (T 0 aR aR)))) (e Tx HX)))
abbrev pwM:=my 3 62 51
abbrev pwN:=a (a e1 cF) wJ
abbrev pwO:=a Cy bA
abbrev pwP:=j dY (a pwO b0)
abbrev pwQ:=C 4 (q (b pwM pwN) (k tY (g Dq Dq))) (t pwP (e (a Kc bZ) (b (my 5 62 51) (a (a vI JX) (a (a d6 (l aW xT)) JX)))))
abbrev pwR:=a (a Hl bA) b0
abbrev yK:=e cT NK
abbrev Kg:=j (a (a HZ b0) jD) (a pwR (a HZ yK))
abbrev pwS:=c (my 2 30 25) n3
abbrev pwT:=b vA vB
abbrev pK:=a puN aF
abbrev yL:=a (k c3 (s pK pK)) e5
abbrev pwU:=q Kg (q (a (c (my 3 60 31) (a pwS (a mC mC))) (a (a pwT pwT) (c (my 3 33 16) (a (e (my 2 16 11) (a r6 r6)) psG)))) yL)
abbrev Kh:=Z 3 0 0 (V (U aH)) (U (V (U aH)))
abbrev yM:=a gL (a Kh Kh)
abbrev pwV:=b XY E5
abbrev pwW:=a t7 t7
abbrev pwX:=a (a eT aD) aF
abbrev pwY:=k c3 (s pwX pwX)
abbrev pwZ:=c (my 3 31 16) eH
abbrev pw0:=d pwZ pwZ
abbrev pw1:=C 4 Kg (q yL yL)
abbrev pw2:=my 3 123 73
abbrev Ki:=a (a kB fN) x3
abbrev pw3:=a Ki Ki
abbrev Kj:=q Kg (q (b pw2 (a (a (c (my 2 30 20) (y (y cI (c (mz 2 10 1) D6)) J1)) J2) pw3)) yL)
abbrev pw4:=C 12 (C 5 Kj Kj) (C 7 Kj pw1)
abbrev pw5:=e aA eQ
abbrev Kk:=mz 7 9 3
abbrev Kl:=c b9 b9
abbrev pw6:=j dQ (j Kl U5)
abbrev pw7:=j (c IC IC) pw6
abbrev pw8:=c oG oG
abbrev pw9:=j (d pw8 pw8) (j Dk (j (d Kl Kl) Of))
abbrev Km:=p pwM (g (k iE (k bQ (g qD qD))) iK)
abbrev pxA:=d (o c0 Km) (d e5 e5)
abbrev Kn:=m pxA pxA
abbrev pxB:=e i6 yE
abbrev yN:=a (a xE bZ) yG
abbrev pL:=a (j c3 B6) e5
abbrev pxC:=o yN pL
abbrev pxD:=my 3 123 63
abbrev pxE:=o yN (o pxD pL)
abbrev yO:=m pxC pxE
abbrev Ko:=d pxC (b (my 7 123 101) (a pwE (a (a oO mP) yI)))
abbrev pxF:=a (a dY RC) yE
abbrev pxG:=j (A 6 dY (a (a (H 6 cV paJ) bA) b0)) pwP
abbrev pxH:=c yN yN
abbrev pxI:=a kB cO
abbrev pxJ:=a pwY e5
abbrev pxK:=q (a (j dY pwR) yE) (q (b (my 3 123 74) (a (a (a pxI pxI) J2) pw3)) pxJ)
abbrev pxL:=my 6 123 101
abbrev Kp:=a cD bF
abbrev pxM:=y Kp a7
abbrev Kq:=g W0 (a (g aM pxM) mS)
abbrev pxN:=a (Z 2 0 0 (V DM) (V (U pbG))) (b iP Dp)
abbrev pxO:=a pxN pxN
abbrev Kr:=e cT (d yK yK)
abbrev pxP:=a (a EL wJ) pwN
abbrev pxQ:=c (my 2 123 101) (a (a n3 sX) (a mS mS))
abbrev Ks:=my 3 61 29
abbrev pxR:=A 21 (C 12 (C 5 pxK pxK) (C 7 (q (p pxL (q Kq (t Kq Kq))) (q (a (a pxO pxO) (b (my 3 63 45) (e (my 2 63 39) (a (a bY fZ) (a fZ fZ))))) pxJ)) (A 7 (a (l iQ Kr) (a Kr Kr)) (a (l (E 7 aA (E 7 aA (A 4 mJ (F 2 IT IT)))) QR) QS)))) (C 12 (m yO (m (b pxL (d pxP pxP)) pxE)) (x (m (o pxQ pL) (o (a (c Ks (b Ks Ks)) (c i6 (b i6 i6))) pL)) (x pxF (m pL (c (a (j aJ Bd) c0) pxQ)))))
abbrev qjE:=F 179 (F 89 (F 48 (C 24 (W pv6 (m yH (m (a (a (a pv7 b0) jD) (a jD jD)) (p (my 7 123 90) (o (a (a (a bX (c pv8 pv8)) (c pv9 pv9)) (c pwA pwA)) (m pwC (k (g s8 (g aI (a s9 aK))) (g pwD pwD)))))))) Kb) (C 24 Kb Kb)) (F 44 (C 22 (A 12 (F 6 (F 1 Kf (t (d Kd (d (b (my 3 30 21) (a vB (e CX bY))) pwG)) (a (d (n lX hT) (n (a g1 g1) (i Dj Dj))) (e Ty (d pwI pwI))))) (w pwL pwL)) (x pwQ pwQ)) (C 12 (C 5 pwU pwU) (C 7 (j (q (a (d IV IV) (a (d yM yM) (d pwV pwV))) (q (a (a yM yM) (a Es pwW)) pwY)) (m (a pw0 pw0) (o (my 3 62 32) (o (a eH eH) (j c3 (a (a GJ d9) gA)))))) pw1))) (C 22 pw4 pw4))) (C 86 (A 45 (F 24 (C 12 (A 7 (F 1 Kf (F 1 (l (e f9 pw5) TE) (d (e pcY (e g2 GM)) peW))) (w Kf (m (d Kd Ke) (d (j bO pwO) Ke)))) (x (x (a (a wH wH) (a wH (a (l (e e6 qQ) (b Kk (b Kk Kk))) iQ))) (m pw7 pw7)) (m pw9 pw9))) (F 12 (x Kn Kn) (x Kn (m (d (d Km n4) pxB) (d (d Km e5) pxB))))) (C 24 (W (x yO yO) (m yO Ko)) (C 12 (W Ko (W pxF (E 9 pxD pxG))) (W Ko (d pxG (d pxH pxH)))))) (C 43 pxR pxR))
abbrev Kt:=a HV (a eY cY)
abbrev Ku:=c (my 2 105 84) Kt
abbrev pM:=c cG cG
abbrev pxS:=a (j pM (j dQ (a pc3 dU))) pl8
abbrev pxT:=c (my 2 53 45) (a o7 gR)
abbrev pxU:=a QM aA
abbrev yP:=a pv3 bZ
abbrev pxV:=a (a (g pxU pxU) yP) jN
abbrev yQ:=g plX pkS
abbrev pxW:=g yQ yQ
abbrev pxX:=C 11 (A 4 (o (g Ku (s (my 2 106 90) (a (g n1 plW) w5))) pxS) (E 4 (a Ku (a pxT pxT)) (D 2 pxV pxV))) (W (B 2 (my 3 422 301) (E 2 (my 2 422 261) pxW)) (j (j (j wY (j b2 (a (j m2 (O 3 aG mJ)) bO))) (j wY (j b2 (a (j kY Cy) bO)))) (o (a (a (a (a dG aA) aB) c8) pjZ) pxS)))
abbrev pxY:=C 19 pxX pxX
abbrev pxZ:=e bN dQ
abbrev Kv:=j (d dQ (e aB (d pxZ pxZ))) (d (j (e gO (l qQ (e c4 gN))) (d (o f9 ppE) dU)) t5)
abbrev px0:=o (c (my 2 105 87) (a (a n1 n1) HW)) (a (a (a (o (n aC a3) pv4) bO) b2) pmE)
abbrev px1:=m px0 px0
abbrev px2:=i (d rD (e aS Ha)) (d lA lA)
abbrev Kw:=a (i (d TJ b0) Ds) (d m8 m8)
abbrev px3:=m Kw Kw
abbrev px4:=C 12 (x (a (j (b (my 15 26 21) px2) (w (b (mz 13 15 11) (d hU SG)) Ia)) (b (my 15 53 43) (a px2 (l pkN (i k9 (d bX lA)))))) (j Kv Kv)) (A 6 px3 px3)
abbrev px5:=b pmB sG
abbrev px6:=l bV Kh
abbrev px7:=a (e b4 (a px5 px5)) (d (a px6 px6) t2)
abbrev px8:=a (a jB aF) bZ
abbrev Kx:=e px8 (b (my 5 53 44) (a Dl (a Xu tH)))
abbrev px9:=a c6 c5
abbrev pyA:=d px9 px9
abbrev pyB:=d (a (a (n lX (c bC bC)) gA) c3) (b (my 4 52 43) (a pyA pyA))
abbrev pyC:=a kB a1
abbrev pyD:=e (g (a pyC pyC) (g f3 (b CU m0))) (a (a pv7 bO) (a bO bO))
abbrev pyE:=k (t pyB pyB) (t pyD pyD)
abbrev pyF:=C 84 (C 38 pxY pxY) (A 42 (A 21 (C 12 (x (m (b (my 7 105 87) (a Ti pbK)) (a (a (a (i rB bA) eQ) m8) (d Iq Iq))) (j (d (d (o (my 3 52 26) (a lL (c bN aB))) pM) (d pM pM)) Kv)) (x px1 px1)) px4) (A 21 (C 11 (C 4 (C 5 (g (a px7 px7) Kx) (j tW (a (a (l rB Q1) eQ) m8))) pyE) (C 4 (j Tt Kw) pyE)) px4))
abbrev pyG:=B 160 pyF pyF
abbrev qjS:=J 640 (J 361 (K 119 qiJ (N (U (V (C 59 (A 30 pvQ pvQ) (A 29 (C 15 pvT pvT) (F 15 (F 7 pvX pvX) (F 7 (F 4 pvY pvY) (w (w (d (d (e gV eV) (b (mz 8 31 7) J4)) (b (mz 13 31 11) (d J3 pvP))) puG) (m (a pt5 yD) (j (d pv1 pv1) (d (m (c jU (b jU jU)) (o (a pv2 Ka) Ep)) pvM)))))))))))) (N (U qjE))) (N (U (C 320 pyG pyG)))
abbrev pyH:=d (a (l (e eT Ew) (X 21 0 0 (V hJ) cL)) (b QJ QK)) xI
abbrev pyI:=a BY tZ
abbrev pyJ:=q (a (a (e (my 3 11 7) (l EP m2)) iQ) (a iQ iQ)) (e (D 2 (my 2 53 42) (g (a uW c6) pjB)) (a b2 pyI))
abbrev yR:=d Kt Zi
abbrev pyK:=j pM pw6
abbrev Ky:=j cG ZE
abbrev Kz:=e c7 (c c7 c7)
abbrev KA:=e Ky Kz
abbrev pyL:=m KA KA
abbrev pyM:=x (x (e c7 (b (my 5 105 84) yR)) (m pyK pyK)) pyL
abbrev KB:=C 12 (A 4 (q (d (o (my 3 52 28) (a (o g2 wA) b2)) (a xI xI)) (g pyH pyH)) (q pyJ pyJ)) pyM
abbrev pyN:=F 21 KB (W pyM (x (m (b (my 7 105 84) (d Kt yR)) KA) pyL))
abbrev pyO:=a aJ gI
abbrev pN:=a pyO c0
abbrev KC:=j (c i5 i5) QV
abbrev pyP:=o pN KC
abbrev KD:=o pN (o (my 3 123 66) KC)
abbrev pyQ:=p KD KD
abbrev KE:=g (a (a xZ xZ) eR) Cd
abbrev pyR:=d pN pN
abbrev pyS:=e xM c3
abbrev pyT:=d sN sN
abbrev pyU:=m (a (a pyS (e pu8 (c gI gI))) (e i6 e5)) (j (d sO sO) (a (a (l Od (d p3 p3)) sU) pyT))
abbrev KF:=a ppF Ds
abbrev pyV:=W pyU (A 6 (j (e aJ (d dY dY)) KF) (j KF KF))
abbrev pyW:=a aM sW
abbrev pyX:=m (o (c (my 2 123 98) (a (a mR rN) (a pyW pyW))) KC) KD
abbrev KG:=d gW (e mC gW)
abbrev pyY:=a r9 hT
abbrev pyZ:=a p2 gM
abbrev py0:=d t2 t2
abbrev py1:=C 12 (m pyX pyU) (x pyX (j (j (a KG KG) (j KG (q (G 1 dT (i (O 1 j3 r9) dT)) (t pyY pyY)))) (g (a (q t0 (t pyZ pyZ)) (i py0 py0)) (d B2 pyT))))
abbrev py2:=F 87 (B 42 pyN pyN) (C 42 (C 24 (W (x (p pyP pyP) pyQ) (x (c (E 2 KE (s KE KE)) (b pyR pyR)) pyQ)) (B 12 pyV pyV)) (B 21 py1 py1))
abbrev KH:=mz 5 9 3
abbrev py3:=b KH (b KH KH)
abbrev py4:=e piN (l fO py3)
abbrev KI:=a (j qZ (j hQ piC)) (a (a py4 py4) (b nW GA))
abbrev yS:=a piG GA
abbrev py5:=a yS yS
abbrev py6:=b py5 py5
abbrev py7:=E 1 (my 4 26 24) (g pqR (g pqM (c (a MV Yn) kR)))
abbrev py8:=c l6 tE
abbrev py9:=a (e tC peC) py8
abbrev pzA:=k (s py7 py7) (D 2 py9 (b (a (t oV oV) kZ) py9))
abbrev pzB:=u Hs Hs
abbrev pzC:=a (g (a pzB pzB) (e (c CU (b m0 m0)) (a tI eL))) Eo
abbrev pzD:=b dK dK
abbrev pzE:=c pzD pzD
abbrev KJ:=e b8 pzE
abbrev pzF:=m (s pzC pzC) (j (a KJ KJ) (j KJ (i (c (w lJ pl6) P7) (b (mz 7 9 6) (e jR (e jR (c jR (b jR (c cO qN)))))))))
abbrev pO:=d aV aV
abbrev pzG:=c (b (j qY (j dK (a pdZ pO))) (a Ez (d xW (d xW xW)))) (b yS yS)
abbrev pzH:=j (a Fq Fq) (j pzE pdA)
abbrev pzI:=j pzH pzH
abbrev pzJ:=C 12 (x (c (p (my 6 106 57) (E 2 xB pm2)) py6) (j pzG pzG)) (x pzI pzI)
abbrev pzK:=A 42 (B 21 KB KB) (C 21 (C 10 (C 8 (c KI py6) (A 4 pzA pzA)) (A 5 pzF pzF)) pzJ)
abbrev pzL:=v kA BG
abbrev pzM:=a (a pzL pzL) wI
abbrev pzN:=my 6 211 113
abbrev pzO:=p pzN (p pzN (E 2 e4 (s e4 e4)))
abbrev KK:=g cG jK
abbrev KL:=c (k KK (g u0 u0)) (a c7 (a pj2 pm6))
abbrev pzP:=z KL KL
abbrev yT:=D 6 pzP pzP
abbrev pzQ:=C 12 yT yT
abbrev pzR:=my 3 105 30
abbrev pzS:=b pzR pzR
abbrev KM:=e (m Ky Ky) (b Kz Kz)
abbrev pzT:=A 21 (C 12 (x (z (c FK FK) (c (c (k (a (a oV aL) uL) (g ph2 uO)) (a D0 (a q3 (a b9 gZ)))) (c pzS pzS))) KM) (x KM KM)) pzJ
abbrev pzU:=a (a pm5 aA) cZ
abbrev pzV:=a u0 pzU
abbrev yU:=g KK pzV
abbrev pzW:=g c7 pzV
abbrev yV:=g yU pzW
abbrev pzX:=E 6 yV (z yV yV)
abbrev pzY:=a aB (a gE aA)
abbrev pzZ:=a Jc pzY
abbrev pz0:=C 4 jO jO
abbrev pz1:=B 27 (C 12 pzX (W (z (my 3 422 225) yV) pzX)) (C 16 (E 8 (z (my 3 422 309) (z (my 3 422 253) (g (g pqY pzZ) (g d0 pzZ)))) (A 4 jO jO)) (A 8 pz0 pz0))
abbrev pz2:=g n1 (g c6 wF)
abbrev pz3:=a pc1 aA
abbrev pz4:=j g5 (a (j aB pz3) yP)
abbrev pz5:=c g5 g5
abbrev pz6:=c yP yP
abbrev KN:=g c7 (a (a (a (a dP aV) aA) cZ) c8)
abbrev pz7:=g q3 uO
abbrev pz8:=s KN KN
abbrev pz9:=a tT nZ
abbrev KO:=mz 3 53 2
abbrev pAA:=c KO (b KO KO)
abbrev pAB:=a tV m6
abbrev pAC:=a (g SO (a (n DZ h8) BB)) (e cC m6)
abbrev KP:=A 4 (j (e (g pz9 Is) (a (a (a (a a8 fR) c1) m6) pAA)) (e (g (g tT w9) Is) (a pAB pAB))) (k (e (g pz9 pmO) (a m7 pAA)) (g pAC pAC))
abbrev pAD:=d pqI (a d0 (a eZ pzY))
abbrev KQ:=E 6 (my 2 422 381) (j pAD pAD)
abbrev pAE:=B 6 KQ KQ
abbrev pAF:=D 12 pAE pAE
abbrev pAG:=a fD tH
abbrev KR:=a Dl pAG
abbrev pAH:=D 2 yU yU
abbrev KS:=k g5 (k pzU (a (a (g jB jB) aF) xE))
abbrev pAI:=D 2 KS KS
abbrev yW:=g e0 (a (a (a rI bB) xA) jH)
abbrev pAJ:=g yW yW
abbrev pAK:=E 2 (my 2 422 219) pAJ
abbrev pAL:=t yW yW
abbrev pAM:=W (q pAK pAK) (C 5 (k pAL pAL) (m pAJ (g (k (a (a (a tC tC) gP) (b (mz 3 54 3) (my 3 54 54))) pqE) (g pqC (a jM wZ)))))
abbrev pAN:=g e0 (a (g bP (g bB oN)) jH)
abbrev pAO:=s pAN pAN
abbrev pAP:=B 6 (C 4 (g (k g5 (g HY HY)) (g c7 (g cG (g aB (a D2 aA))))) (k pAO pAO)) KQ
abbrev pAQ:=D 13 pAP pAP
abbrev pAR:=C 52 (B 26 (A 10 (C 8 (e yU (b (my 5 211 169) (a yR (a (a (a H0 H0) pAG) KR)))) (C 4 pAH pAH)) (C 8 (e KS (b (my 5 211 170) (a yR (a KR KR)))) (C 4 pAI pAI))) (B 13 pAM pAM)) (C 26 pAQ pAQ)
abbrev KT:=C 196 (C 95 (C 48 pz1 pz1) (C 48 (B 27 (A 10 (m (E 7 (my 3 211 110) (E 6 (g Ku (s (my 2 106 87) (a pz2 v4))) (z pz4 pz4))) (j (d pz5 pz5) (a (j Dk (e pz3 pyI)) (d pz6 pz6)))) (C 4 (E 5 KN (B 5 (my 5 211 171) (m (g (g HV pz2) (a (g eY H4) (a o7 cY))) (k (g Hf (g uL uO)) (g pz7 pz7))))) (q pz8 pz8))) (B 27 (my 15 422 389) (C 18 KP (W KP KP)))) (C 24 pAF pAF))) (C 98 pAR pAR)
abbrev qkH:=J 1455 qjS (N (U (B 774 (C 339 (A 171 py2 py2) (C 171 (A 84 pzK pzK) (C 84 (C 48 (C 24 (D 6 (j (j (j (a pzM pzM) (j qZ (j hQ (a pj3 g3)))) KI) (j (e (my 3 105 102) (a (a piA piP) (b Je pqT))) KI)) (j pzO pzO)) (A 12 yT yT)) (A 24 pzQ pzQ)) (A 42 pzT pzT)))) (C 387 KT KT))))
abbrev pAS:=m dY (d (a (p (my 3 15 11) (j a2 fX)) l6) c3)
abbrev pAT:=c aJ pwS
abbrev pAU:=d pAS (d pAT (e xM Ts))
abbrev KU:=e xM dY
abbrev pAV:=d (d pyS KU) (d KU KU)
abbrev pAW:=d pAS (d pAT tY)
abbrev pAX:=w pAV pAW
abbrev pAY:=c x0 p7
abbrev pAZ:=n bE pv2
abbrev KV:=g Y8 (a (a pt6 FH) (a (a pAY pAZ) FH))
abbrev pA0:=a VI cP
abbrev pA1:=c BJ l2
abbrev pA2:=l Iu (b (my 6 9 9) (mz 6 9 6))
abbrev pA3:=b (my 6 26 25) (a pA2 pA2)
abbrev pA4:=c JZ J0
abbrev pA5:=b QO B1
abbrev pA6:=j (a pA5 pA5) SK
abbrev pA7:=A 6 (d (j (a pA0 pA0) (j (a pA1 pA1) (p Hp (j aL V4)))) (a (a pA3 pA3) (d pA4 pA4))) (j pA6 pA6)
abbrev pA8:=a (a jA wZ) pqF
abbrev pA9:=B 21 (A 9 (j (i pAU pAV) pAX) (j (w pAU pAW) pAX)) (W (W (E 2 KV (s KV KV)) pA7) (W (b (my 6 211 207) (d pA8 pA8)) pA7))
abbrev pBA:=p (my 3 422 371) (g (g (g jA (g oE Hg)) (a Ie gQ)) (g (a Hf ZY) (a nK pkG)))
abbrev pBB:=D 2 (my 2 422 371) pxW
abbrev pBC:=my 2 53 6
abbrev pBD:=my 2 106 13
abbrev pBE:=E 2 (a (a Z2 (c pBC pBC)) (c pBD pBD)) (s yQ yQ)
abbrev yX:=D 4 (D 2 KL (B 2 (my 4 211 203) pmR)) (B 2 pBE pBE)
abbrev pBF:=W yX yX
abbrev KW:=C 36 (C 18 (D 9 (z pBA pBA) (B 4 (E 5 (my 2 422 406) (o (g e4 e4) (g (g KK nR) pzW))) (q pBB pBB))) (A 9 yX yX)) (A 18 pBF pBF)
abbrev pBG:=B 387 (C 138 (C 69 (A 36 pA9 pA9) KW) (C 69 KW KW)) KT
abbrev pBH:=C 666 pBG pBG
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
lemma qkR:M 1 24 4 0 48 0 0 1 0 51 0:=P rfl
abbrev yY:=mr 2 24
abbrev yZ:=my 2 24 12
abbrev pBI:=c yY yZ
abbrev pBJ:=e yZ (a p5 p5)
abbrev pBK:=my 4 24 12
abbrev y0:=b pBK pBK
abbrev pBL:=c y0 y0
abbrev y1:=d gC gC
abbrev y2:=d y1 y1
abbrev KX:=i y2 y2
abbrev KY:=b y2 y2
abbrev pP:=i z7 z7
abbrev pQ:=c Gs Gs
abbrev pBM:=c vK hW
abbrev pBN:=k KY (F 2 (b pP pP) (q pQ (g pBM pBM)))
abbrev pBO:=my 5 24 12
abbrev KZ:=b pBO pBO
abbrev pBP:=d lF lF
abbrev pBQ:=i pBP pBP
abbrev K0:=i pO pO
abbrev pBR:=e cM K0
abbrev pBS:=i pBR pBR
abbrev pBT:=g (F 2 KX (q (a pP pP) (d (q (c (mz 2 24 1) yZ) (s yY yY)) y0))) (i (d (e yY KZ) (a pBQ pBQ)) (i pBS pBS))
abbrev y3:=a Rb (a aM Bf)
abbrev K1:=g (a wL lH) y3
abbrev pBU:=E 2 K1 (s K1 K1)
abbrev pBV:=a gH gH
abbrev K2:=a pyO pBV
abbrev pBW:=d K2 K2
abbrev pBX:=b pBU pBW
abbrev pBY:=m pBX pBX
abbrev pBZ:=k (g aJ tA) (g pK pK)
abbrev K3:=d pBZ K2
abbrev pB0:=b K3 CB
abbrev pB1:=m pB0 pB0
abbrev pB2:=x pB1 pB1
abbrev K4:=mz 12 30 7
abbrev pB3:=mz 6 30 3
abbrev pB4:=d (b K4 K4) (d wM (b pB3 pB3))
abbrev pB5:=b pB4 pB4
abbrev pB6:=my 3 24 19
abbrev pB7:=g pE pE
abbrev pB8:=z pB6 (p pB6 (g pB7 (a fT bM)))
abbrev K5:=a Aa Aa
abbrev y4:=a (c cM cM) fH
abbrev K6:=c y4 y4
abbrev K7:=c K6 K6
abbrev pB9:=d y4 y4
abbrev pCA:=d pB9 pB9
abbrev pCB:=d pCA pCA
abbrev pCC:=b pCB pCB
abbrev pCD:=mz 3 10 2
abbrev pCE:=my 10 12 6
abbrev pCF:=a (i (b HF HF) (d (b pCD pCD) a3)) (b pCE pCE)
abbrev pCG:=d K5 (b pCF pCF)
abbrev pCH:=mz 12 34 7
abbrev pCI:=mz 3 34 2
abbrev pCJ:=mz 6 34 3
abbrev pCK:=d (b pCH pCH) (d (d (b pCI pCI) yF) (b pCJ pCJ))
abbrev pCL:=a (i pCG pCG) (b pCK pCK)
abbrev pCM:=a oC bM
abbrev pCN:=d (o yZ (a pCM pe6)) y0
abbrev pCO:=my 15 24 15
abbrev pCP:=a (j pB5 (i (b (m (a K0 K0) pCN) (b pCO pCO)) pCC)) pCL
abbrev pCQ:=j pBU K3
abbrev pCR:=x pCQ pCQ
abbrev K8:=mz 24 61 13
abbrev K9:=my 6 24 13
abbrev La:=e (p iP (j aH m5)) eS
abbrev Lb:=my 16 24 13
abbrev pCS:=i (W (b K9 (b K9 K9)) (j (w La La) (i La (d eS eS)))) (b Lb (b Lb Lb))
abbrev Lc:=mz 24 60 13
abbrev Ld:=mz 24 30 13
abbrev pCT:=my 8 24 12
abbrev pCU:=my 8 12 6
abbrev pCV:=o p6 pCM
abbrev pCW:=w (b pCU pCU) (m XB (o cM pCV))
abbrev pCX:=B 51 (j (a (j pB5 (i (d (e pB8 K5) (d K5 K7)) pCC)) pCL) pCP) (B 27 (C 12 pCR pCR) (A 9 (A 18 (b K8 (b K8 K8)) (A 9 pCS pCS)) (A 9 (b Lc (b Lc Lc)) (A 9 (b Ld (b Ld Ld)) (B 9 (mz 24 33 15) (F 6 (d pCN (b pCT pCT)) (w pCW pCW)))))))
abbrev jV:=c Fb Fb
abbrev Le:=c (mr 2 12) cM
abbrev pCY:=s Le Le
abbrev pCZ:=E 2 Le pCY
abbrev y5:=X 0 0 0 hN (V hN)
abbrev y6:=u G8 G8
abbrev y7:=my 6 12 6
abbrev pC0:=mz 6 12 3
abbrev Lf:=b y7 y7
abbrev y8:=b Lf Lf
abbrev pC1:=j jV (i (c (p y7 (p pC0 pCZ)) y8) y6)
abbrev pR:=A 6 (j (c IP IP) (j jV (i (e pCZ (u y5 y5)) y6))) (j pC1 pC1)
abbrev pC2:=W pR pR
abbrev Lg:=mz 5 31 3
abbrev pC3:=b Lg (b Lg Lg)
abbrev Lh:=e (my 3 61 56) (a (e GU EN) pC3)
abbrev pC4:=j Lh CA
abbrev pC5:=a h8 py3
abbrev pC6:=e (my 3 61 57) (a (a pC5 pC5) pC3)
abbrev Li:=d hS hS
abbrev pC7:=b rF rF
abbrev pC8:=i (i (p (my 6 8 5) (i jC pC7)) Up) (i cE cE)
abbrev Lj:=d mH mH
abbrev y9:=d K3 pBW
abbrev pC9:=j y9 y9
abbrev pS:=B 12 (j (m pC4 pC4) (j (d pC6 pC6) (a (j Li pC8) Lj))) (B 6 pC9 pC9)
abbrev zA:=B 42 (A 18 pC2 pC2) (C 21 pS pS)
abbrev pDA:=a aJ lI
abbrev Lk:=a e1 e1
abbrev pDB:=a Lk (a (a aV aV) cT)
abbrev Ll:=a pDA pDB
abbrev pDC:=B 6 (e Ll (c Ll Ll)) puP
abbrev pDD:=e (my 3 123 109) (c (a (a s8 pfR) GQ) (a (a (a GV GV) jJ) pfT))
abbrev jW:=mz 2 61 1
abbrev pDE:=c jW jW
abbrev pDF:=g pDE (a (g dM qL) eR)
abbrev pDG:=b (my 4 31 31) (mz 4 31 4)
abbrev pDH:=c xK xK
abbrev pDI:=a paH nO
abbrev pDJ:=a nP nP
abbrev pDK:=a uV uV
abbrev Lm:=c pDK pDK
abbrev pDL:=a (a sI oZ) Lm
abbrev pDM:=k (g pDH (a pDI (a pDJ pDJ))) (g pDL pDL)
abbrev pDN:=a pDI Lm
abbrev pDO:=mz 2 62 1
abbrev Ln:=a (g pDE (a (g dM pxM) eR)) (a (a wL eR) (c pDO pDO))
abbrev pDP:=E 2 Ln (s Ln Ln)
abbrev Lo:=b y1 y1
abbrev zB:=mz 6 31 3
abbrev Lp:=b zB zB
abbrev pDQ:=a (j fU (a (i G1 pC7) YY)) (d eH eH)
abbrev pDR:=mz 6 17 3
abbrev pDS:=a (a pO pO) (b pDR pDR)
abbrev Lq:=a pDS pDS
abbrev pDT:=j (a (a Lo Lo) (b Lp Lp)) (b pDQ Lq)
abbrev pDU:=j pDT pDT
abbrev pDV:=B 18 (W (A 6 pDC pDC) (D 9 (a pDD pDD) (D 6 (g (t pDF pDF) (g (a (a Jq Jq) pDG) (a Q9 pDG))) (j pDM (k (g pDH (a (a wK oZ) Lm)) (g pDN pDN)))))) (W (D 6 pDP pDU) (D 6 (p (my 6 246 129) pDP) pDU))
abbrev pDW:=a aJ CD
abbrev Lr:=o (a pDW c0) (j sO (c (g (k gC (g CW CW)) pK) pDB))
abbrev pDX:=a (a RG mL) RH
abbrev pT:=c (j (j Cv Cz) CA) (b pDX pDX)
abbrev pDY:=b mL mL
abbrev zC:=x (j (c Lh Lh) (c (E 2 y3 (s y3 y3)) (a pDY pDY))) pT
abbrev pDZ:=C 18 (D 12 (z (p Lr Lr) (b Lr (e JS JV))) (D 6 pT pT)) (B 9 zC zC)
abbrev pD0:=A 78 (C 39 pDV pDV) (A 39 pDZ pDZ)
abbrev pD1:=a iK gJ
abbrev Ls:=d (g (g RV pD1) (g pfY pD1)) (a oX oX)
abbrev pD2:=C 18 (C 12 (B 6 Ls (p Ls Ls)) (A 6 pT pT)) (A 9 zC zC)
abbrev pD3:=a dN (c (my 2 16 12) J1)
abbrev pD4:=i mI mI
abbrev pD5:=a mG (a pD4 pD4)
abbrev pD6:=a QT (a Lk (a aF (a aD tG)))
abbrev pD7:=m (c pw2 pD6) (c (k (g aJ gV) pf8) pD6)
abbrev pD8:=c gL gL
abbrev pD9:=a pD8 pD8
abbrev zD:=n AH NX
abbrev pEA:=v pD9 (d zD zD)
abbrev pEB:=j oQ (D 2 Ai (c (l On d7) Ix))
abbrev zE:=j pEA (w zD (e pEB zD))
abbrev jX:=a pDA pBV
abbrev pEC:=c jX jX
abbrev Lt:=c pBZ jX
abbrev pED:=x (m (e jX pEC) (m (c (my 3 123 70) jX) Lt)) (m (o jX Lt) (d Lt pEC))
abbrev pEE:=B 18 (C 12 (x (b (o pN (z (a (a (a Ka Ka) Ki) (a pD3 pD3)) (j i5 (a Bd mA)))) (a (b (mz 6 61 5) (e jW (e jW (e jW (e jW puL))))) (a pD5 pD5))) (p pD7 pD7)) (A 6 (j (e (b (d (a OW gC) Lk) wM) (b (d J9 J9) tY)) zE) (j zE zE))) (B 9 pED pED)
abbrev pEF:=C 78 (B 39 pD2 pD2) (A 39 pEE pEE)
abbrev pEG:=j (b peX pkO) (w AI (b Ia (d (e pmK gW) (e gC (b Cg CK)))))
abbrev pEH:=a f7 (c Ht F0)
abbrev pEI:=n c4 pw5
abbrev pEJ:=m pEG (a (d (c (p k2 qX) k3) (c k3 k3)) (i (e pEH (b pEI pEI)) (b nA nA)))
abbrev pEK:=Z 1 0 0 (U (V hB)) bR
abbrev pEL:=b f6 l0
abbrev pEM:=e f6 (c pEL pEL)
abbrev pEN:=a (e (k AK (k fS (E 2 pEK T3))) N5) (a (e (l pp3 f7) (n f7 y5)) (e Qf (a pEM pEM)))
abbrev pEO:=C 4 pEG (q (B 1 Kx Kx) pEN)
abbrev Lu:=B 10 pEO pEO
abbrev pEP:=F 20 (B 9 pEJ pEJ) Lu
abbrev pEQ:=e px8 (b (my 4 53 44) (d v4 v4))
abbrev pER:=q (B 1 pEQ pEQ) pEN
abbrev pES:=k (e (e pa5 (a (a YV fB) z0)) N2) Qm
abbrev pET:=z pES pES
abbrev pEU:=C 12 (B 4 pER pER) (D 6 pET pET)
abbrev pEV:=A 80 (B 38 pEP pEP) (F 40 (B 20 Lu Lu) (B 20 pEU pEU))
abbrev pU:=mz 12 15 7
abbrev zF:=b pU (b pU pU)
abbrev Lv:=a zF zF
abbrev pV:=my 3 24 12
abbrev pEW:=y n0 aR
abbrev pEX:=b pV pV
abbrev pEY:=c pEX pEX
abbrev pEZ:=d (o pV (o pV (p (my 5 24 18) (o (my 2 24 15) (g (t pEW pEW) (a (i iR dE) e9)))))) (d pEY pEY)
abbrev Lw:=my 15 24 13
abbrev pE0:=b Lw (b Lw Lw)
abbrev Lx:=my 6 24 11
abbrev pE1:=b Lx Lx
abbrev Ly:=my 8 24 13
abbrev pE2:=b Ly (b Ly Ly)
abbrev Lz:=w (b pE0 pE0) (d (c (p Lx (a (p (my 6 12 7) (a (w z8 jC) hE)) (c u1 u1))) (b pE1 pE1)) (b pE2 pE2))
abbrev LA:=A 6 (j (B 6 (d Lv Lv) (w pEZ pEZ)) Lz) (j Lz Lz)
abbrev pE3:=c pC IF
abbrev zG:=b (my 7 15 14) (l (c pC Ng) (i pE3 pE3))
abbrev LB:=a zG zG
abbrev LC:=e eD k5
abbrev pE4:=j LC (a (u (p b7 O4) EK) oR)
abbrev pE5:=j LB pE4
abbrev pE6:=z pE5 pE5
abbrev LD:=d rU (n pdC bH)
abbrev pE7:=c g3 g3
abbrev pE8:=c (F 1 LD LD) (u pE7 pE7)
abbrev pE9:=A 4 (c zG zG) (F 2 pE8 pE8)
abbrev pFA:=i Li Li
abbrev pFB:=o pV (a (y (p kL m5) dJ) (a eI eI))
abbrev pFC:=d bI bI
abbrev zH:=b kO pFC
abbrev pFD:=a zH zH
abbrev LF:=n cR P2
abbrev pFE:=e Wi LF
abbrev pFF:=i pFE pFE
abbrev pFG:=a pFF pFF
abbrev pFH:=d F5 F5
abbrev pFI:=k (b pFH pFH) (F 2 (d pQ pQ) (q pQ (D 2 (b GG GG) pCY)))
abbrev pFJ:=e poM poN
abbrev pFK:=d py8 (b eD (e eN s3))
abbrev pFL:=i zY zY
abbrev pFM:=a pFL pFL
abbrev pFN:=a I1 I1
abbrev pFO:=j (a (b K4 (d pFJ pFJ)) (a pFK (b (mz 12 16 7) (d pFM pFM)))) (d (a (j iI RF) (e (my 3 31 26) (a dX pFN))) (c n4 n4))
abbrev pFP:=p y9 y9
abbrev LG:=B 6 pFO pFP
abbrev pFQ:=b BQ k9
abbrev pFR:=c (my 2 32 24) (c (mz 2 32 1) Js)
abbrev pFS:=a (a (a pAZ (b hG hV)) pFR) (a (b GB BC) pFR)
abbrev pFT:=b E8 E8
abbrev pFU:=c pFT pFT
abbrev pFV:=c AB AB
abbrev pFW:=c pFV pFV
abbrev pFX:=my 2 61 0
abbrev pFY:=my 2 16 2
abbrev pFZ:=my 2 31 0
abbrev pF0:=a (c pFX pFX) (a (a eN (c pFY pFY)) (c pFZ pFZ))
abbrev LH:=B 9 pFO (m (j (j (c tF tF) (j (c iM iM) (g (e (t Kp Kp) (T 0 qG qG)) (i (c pgK (u sK sK)) Av)))) (g (a (a (e Gg s2) (c pFU pFU)) pFW) (a Nf pFW))) (z (d pF0 pF0) pDM))
abbrev pF1:=C 21 (D 9 pR (B 6 (d (j (e (my 3 61 45) (a (a dX dX) (a dX (a P1 pD)))) (a (j pFQ (a Cw (i zH zH))) (a pFQ XZ))) (b (my 6 123 47) (d pFS pFS))) pFP)) (D 9 LH LG)
abbrev pF2:=C 78 (D 33 (B 27 LA (A 15 (x pE6 pE6) (A 7 (C 4 pE9 pE9) (B 4 (w pFA (d (d pFB (a pFD pFD)) pFG)) (q pFI pFI))))) (B 18 LA (W LG LG))) (B 39 pF1 pF1)
abbrev pF3:=A 153 pF2 pF2
abbrev pF4:=A 306 pF3 pF3
abbrev qlG:=K 1224 (K 624 (K 312 (K 156 (K 114 (I 24 (I 12 (I 6 (I 4 (h (h (h (I 2 qkR (N (V (s pBI pBI)))) (N (V (U (b pBJ pBJ))))) (N (V (U (d pBL pBL))))) (N (V (U (b KX KX))))) (N (U (V (U (q pBN pBN)))))) (N (U (V (U (p pBT pBT)))))) (N (U (V (U (x pBY pBY)))))) (N (U (V (U (A 12 pB2 pB2)))))) (N (U (V (U (A 57 pCX pCX)))))) (N (U (V (U (A 78 zA zA)))))) (N (U (V (B 156 pD0 pD0))))) (N (U (V (A 312 (B 156 pEF pEF) (A 156 pEV pEV)))))) (N (U (V (C 612 pF4 pF4))))
abbrev pF5:=B 24 LA (C 12 LH LH)
abbrev pF6:=D 39 pF5 pF5
abbrev pF7:=a lK l0
abbrev pF8:=d pF7 pF7
abbrev pF9:=mz 3 18 2
abbrev pGA:=d (b pF9 pF9) cT
abbrev pGB:=b (a (d dG dG) l0) pGA
abbrev LI:=b (a pF8 pF8) (a MM (d pGB pGB))
abbrev LJ:=a (b pbI pkP) LC
abbrev pGC:=c sE sE
abbrev pGD:=b mD CK
abbrev pGE:=a hD hD
abbrev pGF:=c pEH Lo
abbrev pGG:=m (D 6 LI (z LJ LJ)) (z (a pGC pGC) (c (z (e (my 3 30 27) (a pGD gY)) (j (b pGE pGE) (j Nk (c pCV Iz)))) (a pGF pGF)))
abbrev pGH:=d f5 f5
abbrev pGI:=a Ad Lf
abbrev pGJ:=b pGI pGI
abbrev pGK:=my 3 24 18
abbrev pGL:=p (i pGH pGH) (m pGJ (e (z pGK (p pGK (g pB7 (a pE eC)))) pGJ))
abbrev pGM:=d LJ LB
abbrev pGN:=p pGM pGM
abbrev LK:=my 7 12 7
abbrev zI:=b LK (b LK LK)
abbrev pGO:=b zI zI
abbrev pGP:=s d4 d4
abbrev pGQ:=b wD oS
abbrev pGR:=b wD (b pGQ pGQ)
abbrev pGS:=n (i g1 g1) (b hE f7)
abbrev pGT:=my 2 6 2
abbrev pGU:=y (c pGT pGT) bI
abbrev pGV:=c pGU pGU
abbrev pGW:=d pGV pGV
abbrev LL:=b pGW pGW
abbrev pGX:=u (i pGS pGS) (c LL LL)
abbrev pGY:=i (a (b (d n0 XR) G7) (b fQ fQ)) LL
abbrev pGZ:=B 1 pGY pGY
abbrev pG0:=v d3 dE
abbrev pG1:=a (c (e cU bM) (v pG0 D7)) (c nX nX)
abbrev pG2:=k (b oS oS) (t pG1 pG1)
abbrev pG3:=my 6 12 5
abbrev zJ:=u y5 qT
abbrev pG4:=b Gu Gu
abbrev pG5:=u bW bW
abbrev pG6:=u pG5 pG5
abbrev pG7:=s (B 2 pG2 pG2) (b (a (F 1 (b pG3 pG3) (i YI v6)) oS) (a (u zJ zJ) (v (e Bu pQ) (u (n fS (u pG4 pG4)) (u pG6 pG6)))))
abbrev LM:=my 3 12 7
abbrev LN:=c LM yJ
abbrev zK:=b Gv Gw
abbrev pG8:=e Ye Qx
abbrev pG9:=mz 12 14 5
abbrev LO:=my 5 12 6
abbrev pHA:=u bV bV
abbrev pHB:=b LO LO
abbrev LP:=b Ae Ae
abbrev pHC:=mz 8 8 4
abbrev LQ:=v (n pG0 xC) (b (i pEK (i LP aP)) (b pHC pHC))
abbrev pHD:=e r2 (c wI wI)
abbrev pHE:=z (p (a (i (d LN LN) zK) (i zK zK)) (b (d (d ZD cC) (b ph7 Hi)) (a (i (d pG8 pG8) Gw) (b pG9 pG9)))) (a (u (c (p LO (c (a m5 eC) (a pHA pHA))) (b pHB pHB)) (c LQ LQ)) (c pHD pHD))
abbrev pHF:=Z 0 0 0 (U (V (U j5))) (V (U j5))
abbrev pHG:=a pHF pHF
abbrev pHH:=a pHG pHG
abbrev pHI:=l fQ hP
abbrev pHJ:=n LQ (b (d pHI pHI) (i zJ zJ))
abbrev pHK:=mz 12 14 6
abbrev pHL:=c h9 h9
abbrev pHM:=u (b (b (w (l bJ (i bJ bJ)) (i (d Ev MD) (b q7 q7))) (b pHK pHK)) (d h9 h9)) (c pHL pHL)
abbrev pHN:=b LM LM
abbrev zL:=c pHN pHN
abbrev LR:=my 8 24 11
abbrev pHO:=b LR (b LR LR)
abbrev pHP:=j (c aZ aZ) v5
abbrev pHQ:=e (my 2 12 8) puZ
abbrev LS:=w (d (a (i sD sD) (d LN zL)) pHO) (d (d (a pHP hT) (b (my 4 24 17) (a pHQ pHQ))) pHO)
abbrev pHR:=p LS LS
abbrev pHS:=mz 12 18 7
abbrev pHT:=i (b pHS pHS) (d pGA Qh)
abbrev LU:=i (d (z K6 pB8) (d K7 K7)) (b pHT pHT)
abbrev pHU:=my 2 12 0
abbrev pHV:=y A6 aR
abbrev LV:=my 6 24 12
abbrev pHW:=b LV LV
abbrev LW:=p LS LU
abbrev LX:=B 6 (w (i jV jV) (d (c (b (o (a fH (c pHU pHU)) (g (s pHV pHV) (a Xs hW))) (b (mz 6 24 3) LV)) (b pHW pHW)) (a y6 y6))) LW
abbrev pHX:=D 12 LX (B 6 LW LW)
abbrev pHY:=C 159 (C 78 pF6 pF6) (A 81 (F 42 (F 18 (B 9 pGG pGG) (D 12 (B 6 (d LI LI) (w pGL pGL)) (D 6 pGN pGN))) (F 21 (L 10 (B 4 (i (E 7 (a pGO pGO) (D 7 (a zI zI) (a (i (E 7 Ah (O 4 pl5 (D 2 pGP pGP))) eJ) (i eJ eJ)))) (i pGR pGR)) (F 4 (i pGX pGX) (F 2 pGZ pGZ))) (D 5 pG7 pG7)) (L 9 (D 6 pHE pHE) (L 6 (b (d (c (a (o x0 (g (F 1 iR iR) (i j0 dE))) po3) (b KZ KZ)) (d pHH pHH)) (i pHJ pHJ)) (L 3 pHM pHM))))) (C 42 (D 18 (B 9 (A 6 pHR pHR) (B 6 (a (w pFA (d (d pFB (a Dn Dn)) pFG)) (d Lj Lj)) (j LU LU))) (A 9 LX LX)) (A 21 pHX pHX)))
abbrev pHZ:=c pH pH
abbrev pH0:=c c1 c1
abbrev pH1:=c LP LP
abbrev pH2:=c eU eU
abbrev zM:=b zB Lp
abbrev LY:=a Cv zM
abbrev pH3:=v dO A2
abbrev LZ:=i xC xC
abbrev pH4:=p (a (a BR psK) (b (my 6 31 31) (mz 6 31 6))) (j (a (a pH3 pH3) (b (mz 6 18 6) yK)) (a (a (i (b jC pFC) A2) LZ) (a LZ LZ)))
abbrev pH5:=e (my 3 61 54) (a (a gY gY) (a dX (a LF LF)))
abbrev zN:=e (my 3 31 28) (a pGD pFN)
abbrev L0:=g CG (a Rm CI)
abbrev pH6:=a pDW (a lI gI)
abbrev pH7:=b (o pwC (k (g pf9 L0) (g L0 L0))) (d pH6 pH6)
abbrev pH8:=n fG pe3
abbrev pH9:=j (a (i (z pD9 pEB) (c pH8 pH8)) pEA) zE
abbrev pIA:=c m4 m4
abbrev pIB:=v (E 1 hA pE) (u pIA pIA)
abbrev L1:=my 3 12 5
abbrev L2:=b L1 L1
abbrev pIC:=c L1 L2
abbrev L3:=b pP (b (d z9 z9) (e pAY (d pIC pIC)))
abbrev pID:=a (i (D 2 (i (n By qS) (b oB pdG)) (F 1 pIB pIB)) L3) (i L3 L3)
abbrev pIE:=z pID pID
abbrev pIF:=d pHP zL
abbrev pIG:=d zL zL
abbrev pIH:=mz 6 16 3
abbrev pII:=b pIH pIH
abbrev pIJ:=b pII pII
abbrev L4:=j (b (a (w zK pIF) pFK) (a KY KY)) (b (j (i (i (e fY (c a2 a2)) (e fY Cu)) pIG) (i pIF pIG)) (a (b pU (b pU (d Vy (d s3 s3)))) (d pIJ pIJ)))
abbrev pIK:=a m3 pwW
abbrev pIL:=c pIK pIK
abbrev pIM:=a f5 sF
abbrev pIN:=d pIM pIM
abbrev L5:=a pE4 (e zB (c zM zM))
abbrev pIO:=m L5 (c (p (my 6 62 33) pDQ) (b Lq Lq))
abbrev pIP:=c L2 L2
abbrev L6:=mz 12 31 7
abbrev pIQ:=j LY (a RE zM)
abbrev L7:=x (j (j Lv (j zF (d Cx (c gK gK)))) (a (j zF (i (i (o EX (G 3 (u qF qF) iG)) (i Au Au)) (d pIP pIP))) (b L6 (b L6 L6)))) (m pIQ pIQ)
abbrev pIR:=o (a B5 c0) (o (my 3 123 64) W3)
abbrev pIS:=d n8 wN
abbrev pIT:=l aQ d7
abbrev pIU:=c pIT pIT
abbrev pIV:=i pIU pIU
abbrev pIW:=a fU (a Fw Fw)
abbrev pIX:=a pIW pIW
abbrev L8:=j (k LB (k LC (b (g pIS pIS) (a pIV pIV)))) (c (a Cz zN) (b pIX pIX))
abbrev pIY:=C 10 (D 5 (p pIR pIR) L8) (D 5 L8 L8)
abbrev qlS:=C 165 (D 78 zA zA) (A 81 (B 42 (C 24 (D 9 (A 6 (c (j (c pHZ pHZ) (j (c pH0 pH0) (a (Z 21 3 0 (U (V (U (p AN (e oC mF))))) (V (U (c pH1 pH1)))) (c pH2 pH2)))) (c LY LY)) (z pH4 pH4)) (B 6 (j (d pH5 pH5) (a (j (d iI iI) pC8) (d zN zN))) (m pH7 pH7))) (A 12 (B 6 pH9 pH9) (A 6 pIE pIE))) (A 21 (C 12 (D 6 (j (a jV jV) (j (c k5 k5) (i (c (p y7 (p pC0 (o l1 (a A5 dO)))) y8) (c y8 y8)))) L4) (D 6 L4 L4)) (C 12 (D 6 (b (d (a (j iI Cx) zN) (a pIL pIL)) (a pIN pIN)) (z L5 L5)) (B 6 pIO pIO)))) (D 42 (B 15 (B 12 L7 L7) (p L7 pCP)) (B 21 pIY pIY)))
abbrev pIZ:=e (g (a oW aM) (g aM Cc)) (c EH EH)
abbrev pI0:=mz 3 61 1
abbrev pI1:=b pI0 pI0
abbrev pI2:=c pI1 pI1
abbrev pI3:=c pI2 pI2
abbrev zO:=my 6 30 25
abbrev pI4:=my 6 16 13
abbrev pI5:=a QB (b pI4 pI4)
abbrev pI6:=my 7 61 61
abbrev pI7:=b pI6 (b (mz 7 61 7) pI6)
abbrev L9:=mz 6 9 1
abbrev pI8:=b L9 L9
abbrev pI9:=u uF uF
abbrev pJA:=my 3 10 0
abbrev zP:=d a3 (b pJA pJA)
abbrev pJB:=b nC nC
abbrev pJC:=b EA WF
abbrev pJD:=v (n (c vK prU) (b L9 (b pI8 pI8))) (v (i pI9 pI9) (v zP (e zP (u (X 6 0 0 (V nC) (b pJB pJB)) (u pJC pJC)))))
abbrev pJE:=F 1 pJD pJD
abbrev Ma:=mz 6 13 1
abbrev pJF:=b Ma Ma
abbrev pJG:=mz 6 6 1
abbrev pJH:=my 6 26 7
abbrev pJI:=n i2 (b zP zP)
abbrev zQ:=a pJI pJI
abbrev pJJ:=c zQ zQ
abbrev Mb:=a fC a7
abbrev pJK:=a (a (u LD (b b7 eJ)) oR) (a oR oR)
abbrev pJL:=q (a (b (p (my 6 31 28) (j (d mM mM) (q Mb (t Mb Mb)))) (d jJ jJ)) (b EQ EQ)) (g pJK pJK)
abbrev pJM:=B 5 pJL pJL
abbrev pJN:=A 20 (B 9 (x (e (B 4 (mz 6 61 2) (B 2 pIZ pIZ)) (c pI3 pI3)) (d (B 6 (a (b zO zO) pI5) (j (p zO (p zO (m (a mB bY) (g (t oW oW) (g cS Rw))))) (b (d (j iE puB) wJ) pI5))) (b pI7 pI7))) (A 5 (F 2 pJE pJE) (w (d (c (k pJF (k (b pJG pJG) (d E7 (b D8 D8)))) (b pJH zQ)) pJJ) (d (c (p pJH (a (o jS (o jS (z jS (p jS (j bM Hk))))) (b Ma pJF))) zQ) pJJ)))) (C 10 pJM pJM)
abbrev pJO:=C 81 (A 39 pJN pJN) (C 42 (D 21 (A 9 pR pR) pS) (D 21 pS pS))
abbrev pJP:=C 639 (A 315 pHY pHY) (C 318 qlS (B 159 pJO pJO))
lemma qlW:M 2 1 2 0 0 1 0 0 0 0 0:=Q rfl
lemma qlX:M 2 1 2 0 0 1 0 0 0 1 0:=Q rfl
abbrev pJQ:=my 2 13 0
abbrev pJR:=my 2 106 8
abbrev pJS:=my 2 211 16
abbrev pJT:=g jQ jQ
abbrev pJU:=o pJT (g ppV (g d0 nR))
abbrev Mc:=s pnC jQ
abbrev Md:=q Mc (t Mc Mc)
abbrev Me:=m pB (E 2 jQ pB)
abbrev pJV:=C 5 Md Me
abbrev pJW:=C 8 pJV pJV
abbrev qlY:=J 32 (J 19 (J 6 (J 5 (J 2 (f (f (f (f (f (f (f (f (r qlW qlX) (N (U (V (U aN))))) (N aE)) (N (U Ub))) (N (U (c pJQ pJQ)))) (N (U ZJ))) (N (U Z4))) (N (U (c pJR pJR)))) (N (U (c pJS pJS)))) (N (U pJT))) (N pJU)) (N (j Md Md))) (N (C 10 (C 5 (k pB pB) pJU) (A 5 Me Me)))) (N (A 16 pJW pJW))
lemma qlZ:Aug 75 422 494 15809 0 0 0:=(V (U (combine (by decide) (J 5016 (I 5358 qaZ (J 2664 qkH (N (U (B 1332 pBH pBH))))) (K 2538 qlG (N (U (V (A 1269 pJP pJP)))))) qlY)))

end SmallEleven.Trees

namespace SmallEleven

theorem span_75_422 : CriticalTensor.Spans 75 422 494 15809 := CriticalAugmented.zero_iff_spans.mp Trees.qlZ

end SmallEleven

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1_H2_R3.H2 := by
  exact SmallEleven.span_75_422
