import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R2

/- Tangent spanning for the selected deficit-20 formats.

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

namespace Deficit20A.Trees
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
abbrev a:=@B 0
abbrev b:=@A 0
abbrev c:=@D 0
abbrev d:=@C 0
abbrev e:=@I 0
abbrev f:=@A 1
abbrev g:=@E 0
abbrev h:=@F 0
abbrev i:=@K 0
abbrev j:=@A 3
abbrev k:=@A 2
abbrev l:=@C 3
abbrev m:=@B 3
abbrev n:=@E 3
abbrev o:=@G 0
abbrev p:=@H 0
abbrev q:=@C 2
abbrev r:=@C 1
abbrev s:=@D 3
abbrev t:=@D 1
abbrev u:=@L 0
abbrev v:=@F 3
abbrev w:=@B 9
abbrev x:=@C 4
abbrev y:=@J 0
abbrev z:=@E 2
abbrev W:=@O 0

lemma qW0:M 2 3 1 0 0 0 2 1 0 0 0:=R rfl
lemma qW1:M 2 1 2 0 0 0 1 1 0 0 1:=Q rfl
lemma qW2:M 1 2 2 0 1 0 0 1 0 1 1:=P rfl
lemma qW3:M 1 2 2 0 1 0 1 1 1 1 1:=P rfl
lemma qW4:M 1 6 3 0 6 0 0 1 0 3 0:=P rfl
lemma kV:Aug 1 3 6 0 6 4 0:=matrix_leaf (by decide)
lemma qW5:M 1 12 2 0 0 0 0 1 0 9 0:=P rfl
lemma qW6:Aug 1 2 12 0 0 12 0:=matrix_leaf (by decide)
lemma cZ:Aug 1 2 12 0 12 6 0:=matrix_leaf (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma qW7:M 1 21 10 0 110 0 8 1 0 0 3:=P rfl
lemma kW:Aug 1 10 21 0 110 10 0:=matrix_leaf (by decide)
lemma qW8:M 1 4 2 0 0 0 0 1 0 21 0:=P rfl
lemma Hv:Aug 1 2 4 0 0 4 0:=matrix_leaf (by decide)
lemma e7:Aug 1 2 4 0 4 2 0:=matrix_leaf (by decide)
lemma qW9:M 1 6 3 0 6 0 0 1 0 25 0:=P rfl
lemma Hw:Aug 1 6 10 0 36 4 0:=matrix_leaf (by decide)
abbrev pdY:=a Hw Hw
lemma qXA:M 1 2 4 0 4 0 0 1 0 31 0:=P rfl
lemma gI:Aug 1 2 4 0 4 0 1:=matrix_leaf (by decide)
lemma qXB:M 1 3 3 0 3 0 0 1 0 33 0:=P rfl
lemma d9:Aug 1 3 3 0 3 0 2:=matrix_leaf (by decide)
lemma Hx:Aug 1 2 3 0 2 2 0:=matrix_leaf (by decide)
lemma aO:Aug 1 2 2 0 0 0 2:=matrix_leaf (by decide)
lemma aD:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev pR:=o (a aO aO) aD
lemma qXC:M 1 2 2 0 0 0 0 1 0 36 0:=P rfl
abbrev e8:=X 0 0 0 aO (V aO)
lemma qXD:M 1 2 2 0 0 0 0 1 0 38 0:=P rfl
lemma qXE:M 1 2 4 0 4 0 0 1 0 40 0:=P rfl
abbrev bA:=p e8 aD
lemma pdZ:Aug 1 3 11 0 21 4 0:=matrix_leaf (by decide)
abbrev x8:=a pdZ pdZ
lemma pd0:Aug 1 4 21 0 52 8 0:=matrix_leaf (by decide)
lemma qXF:M 1 2 2 0 2 0 0 1 2 0 0:=P rfl
lemma qXG:M 1 2 2 0 2 0 0 1 3 0 0:=P rfl
lemma qXH:M 1 2 2 0 2 0 0 1 4 0 0:=P rfl
lemma qXI:M 1 2 2 0 2 0 0 1 5 0 0:=P rfl
lemma b8:Aug 1 2 4 0 0 0 2:=matrix_leaf (by decide)
lemma qXJ:Aug 1 3 4 0 0 0 3:=matrix_leaf (by decide)
lemma c0:Aug 1 3 4 0 0 4 0:=matrix_leaf (by decide)
abbrev eA:=a qXJ c0
lemma eB:Aug 1 3 3 0 6 0 1:=matrix_leaf (by decide)
abbrev x9:=a eB eB
abbrev h6:=u x9 x9
abbrev pd1:=c x8 x8
lemma pd2:Aug 1 3 21 0 21 14 0:=matrix_leaf (by decide)
lemma yA:Aug 1 3 21 0 42 7 0:=matrix_leaf (by decide)
abbrev pd3:=a yA yA
abbrev pS:=c yA pd3
lemma yB:Aug 1 10 42 0 210 21 0:=matrix_leaf (by decide)
abbrev Hy:=a yB yB
abbrev pT:=a Hy Hy
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma qXK:M 1 42 13 0 271 0 21 1 6 0 0:=P rfl
lemma qXL:M 1 2 2 0 2 0 0 1 7 0 0:=P rfl
lemma qXM:M 1 2 2 0 2 0 0 1 8 0 0:=P rfl
lemma qXN:M 1 2 2 0 2 0 0 1 9 0 0:=P rfl
lemma qXO:M 1 2 2 0 2 0 0 1 10 0 0:=P rfl
lemma qXP:M 1 2 2 0 2 0 0 1 11 0 0:=P rfl
lemma qXQ:M 1 2 2 0 2 0 0 1 12 0 0:=P rfl
lemma qXR:M 1 2 2 0 2 0 0 1 13 0 0:=P rfl
lemma qXS:M 1 2 2 0 2 0 0 1 14 0 0:=P rfl
lemma qXT:M 1 2 2 0 2 0 0 1 15 0 0:=P rfl
lemma qXU:M 1 2 2 0 2 0 0 1 16 0 0:=P rfl
lemma qXV:M 1 2 2 0 2 0 0 1 17 0 0:=P rfl
lemma qXW:M 1 2 2 0 2 0 0 1 18 0 0:=P rfl
lemma qXX:M 1 2 2 0 2 0 0 1 19 0 0:=P rfl
lemma qXY:Aug 1 2 13 0 0 0 2:=matrix_leaf (by decide)
lemma qXZ:Aug 1 3 13 0 0 0 3:=matrix_leaf (by decide)
lemma qX0:Aug 1 3 13 0 0 13 0:=matrix_leaf (by decide)
abbrev bB:=a qXZ qX0
lemma h7:Aug 1 6 13 0 39 0 3:=matrix_leaf (by decide)
abbrev kX:=a h7 h7
lemma Hz:Aug 1 11 13 0 78 0 5:=matrix_leaf (by decide)
abbrev HA:=a Hz (a Hz Hz)
lemma HB:Aug 1 13 21 0 143 10 0:=matrix_leaf (by decide)
abbrev qX1:=y (y (y (y (i (e (e qXL (e qXM qXN)) (e (e qXO qXP) (e qXQ (e qXR (e qXS (e qXT (e qXU (e qXV (e qXW qXX))))))))) (N (U (V (U qXY))))) (N (U (V bB)))) (N (U (V (U (a h7 kX)))))) (N (U (V (U HA))))) (N (V (U (a HB (a HB HB)))))
lemma HC:Aug 1 13 42 0 273 21 0:=matrix_leaf (by decide)
abbrev pd4:=a HC HC
abbrev HD:=a pd4 pd4
abbrev kY:=a HC HD
abbrev HF:=a kY kY
lemma qX2:M 1 2 2 0 2 0 0 1 20 0 0:=P rfl
lemma qX3:M 1 2 2 0 2 0 0 1 21 0 0:=P rfl
lemma qX4:M 1 2 2 0 2 0 0 1 22 0 0:=P rfl
lemma qX5:M 1 2 2 0 2 0 0 1 23 0 0:=P rfl
lemma qX6:M 1 2 2 0 2 0 0 1 24 0 0:=P rfl
lemma qX7:M 1 2 2 0 2 0 0 1 25 0 0:=P rfl
lemma qX8:M 1 2 2 0 2 0 0 1 26 0 0:=P rfl
lemma qX9:M 1 2 2 0 2 0 0 1 27 0 0:=P rfl
lemma qYA:M 1 2 2 0 2 0 0 1 28 0 0:=P rfl
lemma qYB:M 1 2 2 0 2 0 0 1 29 0 0:=P rfl
lemma qYC:M 1 2 2 0 2 0 0 1 30 0 0:=P rfl
lemma qYD:M 1 2 2 0 2 0 0 1 31 0 0:=P rfl
lemma qYE:M 1 2 2 0 2 0 0 1 32 0 0:=P rfl
lemma qYF:M 1 2 2 0 2 0 0 1 33 0 0:=P rfl
lemma HG:Aug 1 2 14 0 0 0 2:=matrix_leaf (by decide)
lemma qYG:Aug 1 3 14 0 0 0 3:=matrix_leaf (by decide)
lemma qYH:Aug 1 3 14 0 0 14 0:=matrix_leaf (by decide)
abbrev aR:=a qYG qYH
lemma e9:Aug 1 6 7 0 21 0 3:=matrix_leaf (by decide)
abbrev c1:=a e9 e9
abbrev kZ:=a e9 c1
abbrev pU:=b kZ kZ
lemma yC:Aug 1 7 11 0 42 5 0:=matrix_leaf (by decide)
abbrev yD:=a yC (a yC yC)
lemma HH:Aug 1 14 21 0 154 10 0:=matrix_leaf (by decide)
abbrev HI:=a HH HH
abbrev pd5:=a HH HI
abbrev qYI:=y (y (y (y (i (e (e qX2 (e qX3 (e qX4 qX5))) (e (e qX6 qX7) (e qX8 (e qX9 (e qYA (e qYB (e qYC (e qYD (e qYE qYF))))))))) (N (U (V (U HG))))) (N (U (V aR)))) (N (U (V (U pU))))) (N (U (V (U (h yD yD)))))) (N (V (U pd5)))
lemma c2:Aug 1 2 10 0 10 5 0:=matrix_leaf (by decide)
abbrev pd6:=c c2 c2
lemma bK:Aug 1 2 6 0 6 3 0:=matrix_leaf (by decide)
abbrev yE:=c bK bK
abbrev c3:=b bA yE
abbrev bL:=b pd6 c3
abbrev fA:=d bL bL
abbrev h8:=d fA fA
abbrev bM:=d bL h8
abbrev cL:=d bL fA
abbrev HJ:=a cL cL
abbrev k0:=g cL (c HJ HJ)
abbrev pd7:=c k0 k0
abbrev yF:=g bM pd7
abbrev qYJ:=e (e (e (e (y (i (y (y (i qW0 (y qW1 (e qW2 qW3))) (e qW4 (N (V kV)))) (i (e qW5 (N (V qW6))) (N (V (U cZ))))) (e qW7 (N (V kW)))) (i (y (i (y (i (e qW8 (N (V Hv))) (N (V (U e7)))) (e qW9 (N (V kV)))) (N (V pdY))) (i (y (i (y (e qXA (N gI)) (i (e qXB (N d9)) (N (V (U Hx))))) (N (V (U pR)))) (i (y (i (e qXC (N aO)) (N (U e8))) (y (i (e qXD (N aO)) (N (U e8))) (e qXE (N gI)))) (N (V (U (p aO bA)))))) (N (V x8)))) (N (V (a pd0 pd0))))) (i (y (y (y (y (i (e qXF (e qXG (e qXH qXI))) (N (U (V (U b8))))) (N (U (V eA)))) (N (V (U (u h6 h6))))) (N (V (U pd1)))) (N (V (U (c pd2 pS))))) (N (V pT)))) qXK) (i qX1 (N (V (U HF))))) (i qYI (N (V (U (b yF yF)))))
lemma qYK:M 1 2 2 0 2 0 0 1 34 0 0:=P rfl
lemma qYL:M 1 2 2 0 2 0 0 1 35 0 0:=P rfl
lemma qYM:M 1 2 2 0 2 0 0 1 36 0 0:=P rfl
lemma qYN:M 1 2 2 0 2 0 0 1 37 0 0:=P rfl
lemma qYO:M 1 2 2 0 2 0 0 1 38 0 0:=P rfl
lemma qYP:M 1 2 2 0 2 0 0 1 39 0 0:=P rfl
lemma qYQ:M 1 2 2 0 2 0 0 1 40 0 0:=P rfl
lemma qYR:M 1 2 2 0 2 0 0 1 41 0 0:=P rfl
lemma qYS:M 1 2 2 0 2 0 0 1 42 0 0:=P rfl
lemma qYT:M 1 2 2 0 2 0 0 1 43 0 0:=P rfl
lemma qYU:M 1 2 2 0 2 0 0 1 44 0 0:=P rfl
lemma qYV:M 1 2 2 0 2 0 0 1 45 0 0:=P rfl
lemma qYW:M 1 2 2 0 2 0 0 1 46 0 0:=P rfl
lemma qYX:M 1 2 2 0 2 0 0 1 47 0 0:=P rfl
lemma qYY:M 1 2 2 0 2 0 0 1 48 0 0:=P rfl
lemma qYZ:M 1 2 2 0 2 0 0 1 49 0 0:=P rfl
lemma qY0:M 1 2 2 0 2 0 0 1 50 0 0:=P rfl
lemma qY1:M 1 2 2 0 2 0 0 1 51 0 0:=P rfl
lemma qY2:M 1 2 2 0 2 0 0 1 52 0 0:=P rfl
lemma qY3:M 1 2 2 0 2 0 0 1 53 0 0:=P rfl
lemma qY4:M 1 2 2 0 2 0 0 1 54 0 0:=P rfl
lemma qY5:M 1 2 2 0 2 0 0 1 55 0 0:=P rfl
lemma qY6:M 1 2 2 0 2 0 0 1 56 0 0:=P rfl
lemma qY7:M 1 2 2 0 2 0 0 1 57 0 0:=P rfl
lemma qY8:M 1 2 2 0 2 0 0 1 58 0 0:=P rfl
lemma qY9:M 1 2 2 0 2 0 0 1 59 0 0:=P rfl
lemma qZA:M 1 2 2 0 2 0 0 1 60 0 0:=P rfl
lemma qZB:M 1 2 2 0 2 0 0 1 61 0 0:=P rfl
lemma qZC:M 1 2 2 0 2 0 0 1 62 0 0:=P rfl
lemma qZD:M 1 2 2 0 2 0 0 1 63 0 0:=P rfl
lemma qZE:M 1 2 2 0 2 0 0 1 64 0 0:=P rfl
lemma qZF:M 1 2 2 0 2 0 0 1 65 0 0:=P rfl
lemma qZG:M 1 2 2 0 2 0 0 1 66 0 0:=P rfl
lemma qZH:M 1 2 2 0 2 0 0 1 67 0 0:=P rfl
lemma qZI:M 1 2 2 0 2 0 0 1 68 0 0:=P rfl
lemma qZJ:M 1 2 2 0 2 0 0 1 69 0 0:=P rfl
lemma qZK:M 1 2 2 0 2 0 0 1 70 0 0:=P rfl
lemma qZL:M 1 2 2 0 2 0 0 1 71 0 0:=P rfl
lemma qZM:M 1 2 2 0 2 0 0 1 72 0 0:=P rfl
lemma qZN:M 1 2 2 0 2 0 0 1 73 0 0:=P rfl
lemma qZO:Aug 1 2 40 0 0 0 2:=matrix_leaf (by decide)
lemma qZP:Aug 1 3 40 0 0 0 3:=matrix_leaf (by decide)
lemma qZQ:Aug 1 3 40 0 0 40 0:=matrix_leaf (by decide)
abbrev HK:=a qZP qZQ
abbrev qZR:=y (i (e (e (e qYK (e qYL (e qYM (e qYN qYO)))) (e (e qYP (e qYQ qYR)) (e qYS (e qYT (e qYU (e qYV (e qYW (e qYX (e qYY (e qYZ qY0)))))))))) (e (e qY1 (e qY2 (e qY3 (e qY4 (e qY5 (e qY6 (e qY7 qY8))))))) (e (e qY9 (e qZA (e qZB qZC))) (e (e qZD qZE) (e qZF (e qZG (e qZH (e qZI (e qZJ (e qZK (e qZL (e qZM qZN)))))))))))) (N (U (V (U qZO))))) (N (U (V HK)))
lemma c4:Aug 1 5 6 0 15 3 0:=matrix_leaf (by decide)
abbrev k1:=a c4 c4
abbrev pV:=a c4 k1
abbrev k2:=h pV pV
abbrev pd8:=b k2 k2
lemma k3:Aug 1 5 11 0 30 5 0:=matrix_leaf (by decide)
abbrev HL:=a k3 k3
abbrev HN:=a k3 HL
abbrev k4:=d HN HN
abbrev pd9:=h k4 k4
lemma HO:Aug 1 21 40 0 440 0 10:=matrix_leaf (by decide)
abbrev HQ:=a HO HO
abbrev pW:=a HO HQ
abbrev pX:=a bM bM
abbrev pY:=a pX pX
abbrev pZ:=c bM pY
abbrev peA:=b pZ pZ
abbrev peB:=d peA peA
lemma qZS:M 1 2 2 0 2 0 0 1 74 0 0:=P rfl
lemma qZT:M 1 2 2 0 2 0 0 1 75 0 0:=P rfl
lemma qZU:M 1 2 2 0 2 0 0 1 76 0 0:=P rfl
lemma qZV:M 1 2 2 0 2 0 0 1 77 0 0:=P rfl
lemma qZW:M 1 2 2 0 2 0 0 1 78 0 0:=P rfl
lemma qZX:M 1 2 2 0 2 0 0 1 79 0 0:=P rfl
lemma qZY:M 1 2 2 0 2 0 0 1 80 0 0:=P rfl
lemma qZZ:M 1 2 2 0 2 0 0 1 81 0 0:=P rfl
lemma qZ0:M 1 2 2 0 2 0 0 1 82 0 0:=P rfl
lemma qZ1:M 1 2 2 0 2 0 0 1 83 0 0:=P rfl
lemma qZ2:M 1 2 2 0 2 0 0 1 84 0 0:=P rfl
lemma qZ3:M 1 2 2 0 2 0 0 1 85 0 0:=P rfl
lemma qZ4:M 1 2 2 0 2 0 0 1 86 0 0:=P rfl
lemma qZ5:M 1 2 2 0 2 0 0 1 87 0 0:=P rfl
lemma qZ6:M 1 2 2 0 2 0 0 1 88 0 0:=P rfl
lemma qZ7:M 1 2 2 0 2 0 0 1 89 0 0:=P rfl
lemma qZ8:M 1 2 2 0 2 0 0 1 90 0 0:=P rfl
lemma qZ9:M 1 2 2 0 2 0 0 1 91 0 0:=P rfl
lemma q0A:M 1 2 2 0 2 0 0 1 92 0 0:=P rfl
lemma q0B:M 1 2 2 0 2 0 0 1 93 0 0:=P rfl
lemma q0C:M 1 2 2 0 2 0 0 1 94 0 0:=P rfl
lemma q0D:M 1 2 2 0 2 0 0 1 95 0 0:=P rfl
lemma q0E:M 1 2 2 0 2 0 0 1 96 0 0:=P rfl
lemma q0F:M 1 2 2 0 2 0 0 1 97 0 0:=P rfl
lemma q0G:M 1 2 2 0 2 0 0 1 98 0 0:=P rfl
lemma q0H:M 1 2 2 0 2 0 0 1 99 0 0:=P rfl
lemma q0I:M 1 2 2 0 2 0 0 1 100 0 0:=P rfl
lemma q0J:M 1 2 2 0 2 0 0 1 101 0 0:=P rfl
lemma q0K:M 1 2 2 0 2 0 0 1 102 0 0:=P rfl
lemma q0L:M 1 2 2 0 2 0 0 1 103 0 0:=P rfl
lemma q0M:M 1 2 2 0 2 0 0 1 104 0 0:=P rfl
lemma q0N:M 1 2 2 0 2 0 0 1 105 0 0:=P rfl
lemma q0O:M 1 2 2 0 2 0 0 1 106 0 0:=P rfl
lemma q0P:M 1 2 2 0 2 0 0 1 107 0 0:=P rfl
lemma q0Q:M 1 2 2 0 2 0 0 1 108 0 0:=P rfl
lemma q0R:M 1 2 2 0 2 0 0 1 109 0 0:=P rfl
lemma q0S:M 1 2 2 0 2 0 0 1 110 0 0:=P rfl
lemma q0T:M 1 2 2 0 2 0 0 1 111 0 0:=P rfl
lemma q0U:M 1 2 2 0 2 0 0 1 112 0 0:=P rfl
lemma q0V:M 1 2 2 0 2 0 0 1 113 0 0:=P rfl
lemma q0W:M 1 2 2 0 2 0 0 1 114 0 0:=P rfl
lemma q0X:M 1 2 2 0 2 0 0 1 115 0 0:=P rfl
lemma q0Y:M 1 2 2 0 2 0 0 1 116 0 0:=P rfl
lemma q0Z:M 1 2 2 0 2 0 0 1 117 0 0:=P rfl
lemma q00:M 1 2 2 0 2 0 0 1 118 0 0:=P rfl
lemma q01:M 1 2 2 0 2 0 0 1 119 0 0:=P rfl
lemma q02:M 1 2 2 0 2 0 0 1 120 0 0:=P rfl
lemma q03:M 1 2 2 0 2 0 0 1 121 0 0:=P rfl
lemma q04:M 1 2 2 0 2 0 0 1 122 0 0:=P rfl
lemma q05:M 1 2 2 0 2 0 0 1 123 0 0:=P rfl
lemma q06:M 1 2 2 0 2 0 0 1 124 0 0:=P rfl
lemma q07:M 1 2 2 0 2 0 0 1 125 0 0:=P rfl
lemma q08:M 1 2 2 0 2 0 0 1 126 0 0:=P rfl
lemma q09:M 1 2 2 0 2 0 0 1 127 0 0:=P rfl
lemma q1A:M 1 2 2 0 2 0 0 1 128 0 0:=P rfl
lemma q1B:M 1 2 2 0 2 0 0 1 129 0 0:=P rfl
lemma q1C:M 1 2 2 0 2 0 0 1 130 0 0:=P rfl
lemma q1D:M 1 2 2 0 2 0 0 1 131 0 0:=P rfl
lemma q1E:M 1 2 2 0 2 0 0 1 132 0 0:=P rfl
lemma q1F:M 1 2 2 0 2 0 0 1 133 0 0:=P rfl
lemma q1G:M 1 2 2 0 2 0 0 1 134 0 0:=P rfl
lemma q1H:M 1 2 2 0 2 0 0 1 135 0 0:=P rfl
lemma q1I:M 1 2 2 0 2 0 0 1 136 0 0:=P rfl
lemma q1J:M 1 2 2 0 2 0 0 1 137 0 0:=P rfl
lemma q1K:M 1 2 2 0 2 0 0 1 138 0 0:=P rfl
lemma q1L:M 1 2 2 0 2 0 0 1 139 0 0:=P rfl
lemma q1M:M 1 2 2 0 2 0 0 1 140 0 0:=P rfl
lemma q1N:M 1 2 2 0 2 0 0 1 141 0 0:=P rfl
lemma q1O:M 1 2 2 0 2 0 0 1 142 0 0:=P rfl
lemma q1P:M 1 2 2 0 2 0 0 1 143 0 0:=P rfl
lemma q1Q:M 1 2 2 0 2 0 0 1 144 0 0:=P rfl
lemma q1R:M 1 2 2 0 2 0 0 1 145 0 0:=P rfl
lemma q1S:M 1 2 2 0 2 0 0 1 146 0 0:=P rfl
lemma q1T:M 1 2 2 0 2 0 0 1 147 0 0:=P rfl
lemma q1U:M 1 2 2 0 2 0 0 1 148 0 0:=P rfl
lemma q1V:M 1 2 2 0 2 0 0 1 149 0 0:=P rfl
lemma q1W:M 1 2 2 0 2 0 0 1 150 0 0:=P rfl
lemma q1X:M 1 2 2 0 2 0 0 1 151 0 0:=P rfl
lemma q1Y:M 1 2 2 0 2 0 0 1 152 0 0:=P rfl
lemma q1Z:M 1 2 2 0 2 0 0 1 153 0 0:=P rfl
lemma q10:M 1 2 2 0 2 0 0 1 154 0 0:=P rfl
lemma q11:Aug 1 2 81 0 0 0 2:=matrix_leaf (by decide)
abbrev q12:=i (e (e (e (e qZS (e qZT (e qZU qZV))) (e (e qZW qZX) (e qZY (e qZZ (e qZ0 (e qZ1 (e qZ2 (e qZ3 (e qZ4 (e qZ5 qZ6)))))))))) (e (e qZ7 (e qZ8 (e qZ9 (e q0A (e q0B (e q0C (e q0D q0E))))))) (e (e q0F (e q0G (e q0H q0I))) (e (e q0J q0K) (e q0L (e q0M (e q0N (e q0O (e q0P (e q0Q (e q0R q0S))))))))))) (e (e (e q0T (e q0U (e q0V (e q0W (e q0X q0Y))))) (e (e q0Z (e q00 q01)) (e (e q02 q03) (e q04 (e q05 (e q06 (e q07 (e q08 (e q09 (e q1A q1B)))))))))) (e (e q1C (e q1D (e q1E (e q1F (e q1G (e q1H (e q1I (e q1J q1K)))))))) (e (e q1L (e q1M (e q1N (e q1O q1P)))) (e (e q1Q q1R) (e q1S (e q1T (e q1U (e q1V (e q1W (e q1X (e q1Y (e q1Z q10))))))))))))) (N (U (V (U q11))))
lemma HR:Aug 1 3 81 0 162 0 1:=matrix_leaf (by decide)
abbrev HS:=c HR (a HR HR)
lemma HT:Aug 1 5 81 0 162 0 3:=matrix_leaf (by decide)
abbrev HU:=a HT (a HT HT)
lemma HV:Aug 1 11 81 0 486 0 5:=matrix_leaf (by decide)
abbrev HW:=a HV (a HV HV)
lemma HX:Aug 1 21 81 0 891 0 10:=matrix_leaf (by decide)
lemma HY:Aug 1 42 81 0 1701 0 21:=matrix_leaf (by decide)
abbrev peC:=a HY HY
abbrev yG:=a HY (a peC peC)
lemma q13:M 1 2 2 0 2 0 0 1 155 0 0:=P rfl
lemma q14:M 1 2 2 0 2 0 0 1 156 0 0:=P rfl
lemma q15:M 1 2 2 0 2 0 0 1 157 0 0:=P rfl
lemma q16:M 1 2 2 0 2 0 0 1 158 0 0:=P rfl
lemma q17:M 1 2 2 0 2 0 0 1 159 0 0:=P rfl
lemma q18:M 1 2 2 0 2 0 0 1 160 0 0:=P rfl
lemma q19:M 1 2 2 0 2 0 0 1 161 0 0:=P rfl
lemma q2A:M 1 2 2 0 2 0 0 1 162 0 0:=P rfl
lemma q2B:M 1 2 2 0 2 0 0 1 163 0 0:=P rfl
lemma q2C:M 1 2 2 0 2 0 0 1 164 0 0:=P rfl
lemma q2D:M 1 2 2 0 2 0 0 1 165 0 0:=P rfl
lemma q2E:M 1 2 2 0 2 0 0 1 166 0 0:=P rfl
lemma q2F:M 1 2 2 0 2 0 0 1 167 0 0:=P rfl
lemma q2G:M 1 2 2 0 2 0 0 1 168 0 0:=P rfl
lemma q2H:M 1 2 2 0 2 0 0 1 169 0 0:=P rfl
lemma q2I:M 1 2 2 0 2 0 0 1 170 0 0:=P rfl
lemma q2J:M 1 2 2 0 2 0 0 1 171 0 0:=P rfl
lemma q2K:M 1 2 2 0 2 0 0 1 172 0 0:=P rfl
lemma q2L:M 1 2 2 0 2 0 0 1 173 0 0:=P rfl
lemma q2M:M 1 2 2 0 2 0 0 1 174 0 0:=P rfl
lemma q2N:M 1 2 2 0 2 0 0 1 175 0 0:=P rfl
lemma q2O:M 1 2 2 0 2 0 0 1 176 0 0:=P rfl
lemma q2P:M 1 2 2 0 2 0 0 1 177 0 0:=P rfl
lemma q2Q:M 1 2 2 0 2 0 0 1 178 0 0:=P rfl
lemma q2R:M 1 2 2 0 2 0 0 1 179 0 0:=P rfl
lemma q2S:M 1 2 2 0 2 0 0 1 180 0 0:=P rfl
lemma q2T:M 1 2 2 0 2 0 0 1 181 0 0:=P rfl
lemma q2U:M 1 2 2 0 2 0 0 1 182 0 0:=P rfl
lemma q2V:M 1 2 2 0 2 0 0 1 183 0 0:=P rfl
lemma q2W:M 1 2 2 0 2 0 0 1 184 0 0:=P rfl
lemma q2X:M 1 2 2 0 2 0 0 1 185 0 0:=P rfl
lemma q2Y:M 1 2 2 0 2 0 0 1 186 0 0:=P rfl
lemma q2Z:M 1 2 2 0 2 0 0 1 187 0 0:=P rfl
lemma q20:M 1 2 2 0 2 0 0 1 188 0 0:=P rfl
lemma q21:M 1 2 2 0 2 0 0 1 189 0 0:=P rfl
lemma q22:M 1 2 2 0 2 0 0 1 190 0 0:=P rfl
lemma q23:M 1 2 2 0 2 0 0 1 191 0 0:=P rfl
lemma q24:M 1 2 2 0 2 0 0 1 192 0 0:=P rfl
lemma q25:M 1 2 2 0 2 0 0 1 193 0 0:=P rfl
lemma q26:M 1 2 2 0 2 0 0 1 194 0 0:=P rfl
lemma q27:M 1 2 2 0 2 0 0 1 195 0 0:=P rfl
lemma q28:M 1 2 2 0 2 0 0 1 196 0 0:=P rfl
lemma q29:M 1 2 2 0 2 0 0 1 197 0 0:=P rfl
lemma q3A:M 1 2 2 0 2 0 0 1 198 0 0:=P rfl
lemma q3B:M 1 2 2 0 2 0 0 1 199 0 0:=P rfl
lemma q3C:M 1 2 2 0 2 0 0 1 200 0 0:=P rfl
lemma q3D:M 1 2 2 0 2 0 0 1 201 0 0:=P rfl
lemma q3E:M 1 2 2 0 2 0 0 1 202 0 0:=P rfl
lemma q3F:M 1 2 2 0 2 0 0 1 203 0 0:=P rfl
lemma q3G:M 1 2 2 0 2 0 0 1 204 0 0:=P rfl
lemma q3H:M 1 2 2 0 2 0 0 1 205 0 0:=P rfl
lemma q3I:M 1 2 2 0 2 0 0 1 206 0 0:=P rfl
lemma q3J:M 1 2 2 0 2 0 0 1 207 0 0:=P rfl
lemma q3K:M 1 2 2 0 2 0 0 1 208 0 0:=P rfl
lemma q3L:M 1 2 2 0 2 0 0 1 209 0 0:=P rfl
lemma q3M:M 1 2 2 0 2 0 0 1 210 0 0:=P rfl
lemma q3N:M 1 2 2 0 2 0 0 1 211 0 0:=P rfl
lemma q3O:M 1 2 2 0 2 0 0 1 212 0 0:=P rfl
lemma q3P:M 1 2 2 0 2 0 0 1 213 0 0:=P rfl
lemma q3Q:M 1 2 2 0 2 0 0 1 214 0 0:=P rfl
lemma q3R:M 1 2 2 0 2 0 0 1 215 0 0:=P rfl
lemma q3S:M 1 2 2 0 2 0 0 1 216 0 0:=P rfl
lemma q3T:M 1 2 2 0 2 0 0 1 217 0 0:=P rfl
lemma q3U:M 1 2 2 0 2 0 0 1 218 0 0:=P rfl
lemma q3V:M 1 2 2 0 2 0 0 1 219 0 0:=P rfl
lemma q3W:M 1 2 2 0 2 0 0 1 220 0 0:=P rfl
lemma q3X:M 1 2 2 0 2 0 0 1 221 0 0:=P rfl
lemma q3Y:M 1 2 2 0 2 0 0 1 222 0 0:=P rfl
lemma q3Z:M 1 2 2 0 2 0 0 1 223 0 0:=P rfl
lemma q30:M 1 2 2 0 2 0 0 1 224 0 0:=P rfl
lemma q31:M 1 2 2 0 2 0 0 1 225 0 0:=P rfl
lemma q32:M 1 2 2 0 2 0 0 1 226 0 0:=P rfl
lemma q33:M 1 2 2 0 2 0 0 1 227 0 0:=P rfl
lemma q34:M 1 2 2 0 2 0 0 1 228 0 0:=P rfl
lemma q35:M 1 2 2 0 2 0 0 1 229 0 0:=P rfl
lemma q36:M 1 2 2 0 2 0 0 1 230 0 0:=P rfl
lemma q37:M 1 2 2 0 2 0 0 1 231 0 0:=P rfl
lemma q38:M 1 2 2 0 2 0 0 1 232 0 0:=P rfl
lemma q39:M 1 2 2 0 2 0 0 1 233 0 0:=P rfl
lemma q4A:M 1 2 2 0 2 0 0 1 234 0 0:=P rfl
lemma q4B:M 1 2 2 0 2 0 0 1 235 0 0:=P rfl
lemma q4C:M 1 2 2 0 2 0 0 1 236 0 0:=P rfl
lemma q4D:M 1 2 2 0 2 0 0 1 237 0 0:=P rfl
lemma q4E:M 1 2 2 0 2 0 0 1 238 0 0:=P rfl
lemma q4F:M 1 2 2 0 2 0 0 1 239 0 0:=P rfl
lemma q4G:M 1 2 2 0 2 0 0 1 240 0 0:=P rfl
lemma q4H:M 1 2 2 0 2 0 0 1 241 0 0:=P rfl
lemma q4I:M 1 2 2 0 2 0 0 1 242 0 0:=P rfl
lemma q4J:M 1 2 2 0 2 0 0 1 243 0 0:=P rfl
lemma q4K:M 1 2 2 0 2 0 0 1 244 0 0:=P rfl
lemma q4L:M 1 2 2 0 2 0 0 1 245 0 0:=P rfl
lemma q4M:M 1 2 2 0 2 0 0 1 246 0 0:=P rfl
lemma q4N:M 1 2 2 0 2 0 0 1 247 0 0:=P rfl
lemma q4O:M 1 2 2 0 2 0 0 1 248 0 0:=P rfl
lemma q4P:M 1 2 2 0 2 0 0 1 249 0 0:=P rfl
lemma q4Q:M 1 2 2 0 2 0 0 1 250 0 0:=P rfl
lemma q4R:M 1 2 2 0 2 0 0 1 251 0 0:=P rfl
lemma q4S:M 1 2 2 0 2 0 0 1 252 0 0:=P rfl
lemma q4T:M 1 2 2 0 2 0 0 1 253 0 0:=P rfl
lemma q4U:M 1 2 2 0 2 0 0 1 254 0 0:=P rfl
lemma q4V:M 1 2 2 0 2 0 0 1 255 0 0:=P rfl
lemma q4W:M 1 2 2 0 2 0 0 1 256 0 0:=P rfl
lemma q4X:M 1 2 2 0 2 0 0 1 257 0 0:=P rfl
lemma q4Y:M 1 2 2 0 2 0 0 1 258 0 0:=P rfl
lemma q4Z:M 1 2 2 0 2 0 0 1 259 0 0:=P rfl
lemma q40:M 1 2 2 0 2 0 0 1 260 0 0:=P rfl
lemma q41:M 1 2 2 0 2 0 0 1 261 0 0:=P rfl
lemma q42:M 1 2 2 0 2 0 0 1 262 0 0:=P rfl
lemma q43:M 1 2 2 0 2 0 0 1 263 0 0:=P rfl
lemma q44:M 1 2 2 0 2 0 0 1 264 0 0:=P rfl
lemma q45:M 1 2 2 0 2 0 0 1 265 0 0:=P rfl
lemma q46:M 1 2 2 0 2 0 0 1 266 0 0:=P rfl
lemma q47:M 1 2 2 0 2 0 0 1 267 0 0:=P rfl
lemma q48:M 1 2 2 0 2 0 0 1 268 0 0:=P rfl
lemma q49:M 1 2 2 0 2 0 0 1 269 0 0:=P rfl
lemma q5A:M 1 2 2 0 2 0 0 1 270 0 0:=P rfl
lemma q5B:M 1 2 2 0 2 0 0 1 271 0 0:=P rfl
lemma q5C:M 1 2 2 0 2 0 0 1 272 0 0:=P rfl
lemma q5D:M 1 2 2 0 2 0 0 1 273 0 0:=P rfl
lemma q5E:M 1 2 2 0 2 0 0 1 274 0 0:=P rfl
lemma q5F:M 1 2 2 0 2 0 0 1 275 0 0:=P rfl
lemma q5G:M 1 2 2 0 2 0 0 1 276 0 0:=P rfl
lemma q5H:M 1 2 2 0 2 0 0 1 277 0 0:=P rfl
lemma q5I:M 1 2 2 0 2 0 0 1 278 0 0:=P rfl
lemma q5J:M 1 2 2 0 2 0 0 1 279 0 0:=P rfl
lemma q5K:M 1 2 2 0 2 0 0 1 280 0 0:=P rfl
lemma q5L:M 1 2 2 0 2 0 0 1 281 0 0:=P rfl
lemma q5M:M 1 2 2 0 2 0 0 1 282 0 0:=P rfl
lemma q5N:M 1 2 2 0 2 0 0 1 283 0 0:=P rfl
lemma q5O:M 1 2 2 0 2 0 0 1 284 0 0:=P rfl
lemma q5P:M 1 2 2 0 2 0 0 1 285 0 0:=P rfl
lemma q5Q:M 1 2 2 0 2 0 0 1 286 0 0:=P rfl
lemma q5R:M 1 2 2 0 2 0 0 1 287 0 0:=P rfl
lemma q5S:M 1 2 2 0 2 0 0 1 288 0 0:=P rfl
lemma q5T:M 1 2 2 0 2 0 0 1 289 0 0:=P rfl
lemma q5U:M 1 2 2 0 2 0 0 1 290 0 0:=P rfl
lemma q5V:M 1 2 2 0 2 0 0 1 291 0 0:=P rfl
lemma q5W:M 1 2 2 0 2 0 0 1 292 0 0:=P rfl
lemma q5X:M 1 2 2 0 2 0 0 1 293 0 0:=P rfl
lemma q5Y:M 1 2 2 0 2 0 0 1 294 0 0:=P rfl
lemma q5Z:M 1 2 2 0 2 0 0 1 295 0 0:=P rfl
lemma q50:M 1 2 2 0 2 0 0 1 296 0 0:=P rfl
lemma q51:M 1 2 2 0 2 0 0 1 297 0 0:=P rfl
lemma q52:M 1 2 2 0 2 0 0 1 298 0 0:=P rfl
lemma q53:M 1 2 2 0 2 0 0 1 299 0 0:=P rfl
lemma q54:M 1 2 2 0 2 0 0 1 300 0 0:=P rfl
lemma q55:M 1 2 2 0 2 0 0 1 301 0 0:=P rfl
lemma q56:M 1 2 2 0 2 0 0 1 302 0 0:=P rfl
lemma q57:M 1 2 2 0 2 0 0 1 303 0 0:=P rfl
lemma q58:M 1 2 2 0 2 0 0 1 304 0 0:=P rfl
lemma q59:M 1 2 2 0 2 0 0 1 305 0 0:=P rfl
lemma q6A:M 1 2 2 0 2 0 0 1 306 0 0:=P rfl
lemma q6B:M 1 2 2 0 2 0 0 1 307 0 0:=P rfl
lemma q6C:M 1 2 2 0 2 0 0 1 308 0 0:=P rfl
lemma q6D:M 1 2 2 0 2 0 0 1 309 0 0:=P rfl
lemma q6E:M 1 2 2 0 2 0 0 1 310 0 0:=P rfl
lemma q6F:M 1 2 2 0 2 0 0 1 311 0 0:=P rfl
lemma q6G:M 1 2 2 0 2 0 0 1 312 0 0:=P rfl
lemma q6H:M 1 2 2 0 2 0 0 1 313 0 0:=P rfl
lemma q6I:M 1 2 2 0 2 0 0 1 314 0 0:=P rfl
lemma q6J:M 1 2 2 0 2 0 0 1 315 0 0:=P rfl
lemma q6K:M 1 2 2 0 2 0 0 1 316 0 0:=P rfl
abbrev q6L:=e (e (e (e (e q13 (e q14 (e q15 q16))) (e (e q17 q18) (e q19 (e q2A (e q2B (e q2C (e q2D (e q2E (e q2F (e q2G q2H)))))))))) (e (e q2I (e q2J (e q2K (e q2L (e q2M (e q2N q2O)))))) (e (e q2P (e q2Q (e q2R q2S))) (e (e q2T q2U) (e q2V (e q2W (e q2X (e q2Y (e q2Z (e q20 (e q21 q22))))))))))) (e (e (e q23 (e q24 (e q25 (e q26 (e q27 q28))))) (e (e q29 (e q3A q3B)) (e q3C (e q3D (e q3E (e q3F (e q3G (e q3H (e q3I (e q3J q3K)))))))))) (e (e q3L (e q3M (e q3N (e q3O (e q3P (e q3Q (e q3R (e q3S q3T)))))))) (e (e q3U (e q3V (e q3W q3X))) (e (e q3Y q3Z) (e q30 (e q31 (e q32 (e q33 (e q34 (e q35 (e q36 (e q37 q38))))))))))))) (e (e (e (e q39 (e q4A (e q4B (e q4C q4D)))) (e (e q4E q4F) (e q4G (e q4H (e q4I (e q4J (e q4K (e q4L (e q4M (e q4N q4O)))))))))) (e (e q4P (e q4Q (e q4R (e q4S (e q4T (e q4U (e q4V q4W))))))) (e (e q4X (e q4Y (e q4Z q40))) (e (e q41 q42) (e q43 (e q44 (e q45 (e q46 (e q47 (e q48 (e q49 (e q5A q5B)))))))))))) (e (e (e q5C (e q5D (e q5E (e q5F (e q5G q5H))))) (e (e q5I (e q5J q5K)) (e (e q5L q5M) (e q5N (e q5O (e q5P (e q5Q (e q5R (e q5S (e q5T q5U)))))))))) (e (e (e q5V q5W) (e q5X (e q5Y (e q5Z (e q50 (e q51 (e q52 (e q53 q54)))))))) (e (e q55 (e q56 (e q57 (e q58 q59)))) (e (e q6A q6B) (e q6C (e q6D (e q6E (e q6F (e q6G (e q6H (e q6I (e q6J q6K)))))))))))))
lemma q6M:Aug 1 2 162 0 0 0 2:=matrix_leaf (by decide)
lemma HZ:Aug 1 21 162 0 1782 0 10:=matrix_leaf (by decide)
abbrev peD:=b yG yG
lemma q6N:M 2 4 1 1 0 0 1 1 0 0 13:=R rfl
lemma q6O:M 2 4 1 0 2 0 2 1 0 0 14:=R rfl
lemma p0:Aug 1 2 6 0 6 0 1:=matrix_leaf (by decide)
abbrev aF:=c p0 bK
lemma yH:Aug 1 2 10 0 6 7 0:=matrix_leaf (by decide)
lemma bN:Aug 1 2 11 0 11 0 1:=matrix_leaf (by decide)
abbrev cM:=g bN c3
lemma gJ:Aug 1 2 21 0 21 0 1:=matrix_leaf (by decide)
abbrev H0:=g gJ bL
lemma H1:Aug 1 5 42 0 115 19 0:=matrix_leaf (by decide)
abbrev p1:=a H1 H1
lemma peE:Aug 1 10 42 0 230 19 0:=matrix_leaf (by decide)
abbrev H2:=a peE peE
lemma peF:Aug 1 21 42 0 483 19 0:=matrix_leaf (by decide)
abbrev H3:=a peF peF
lemma gK:Aug 1 2 4 0 2 3 0:=matrix_leaf (by decide)
lemma b9:Aug 1 2 3 1 2 0 0:=matrix_leaf (by decide)
lemma aS:Aug 1 2 3 0 3 0 1:=matrix_leaf (by decide)
abbrev aG:=W aS aD
abbrev cA:=p b9 aG
abbrev peG:=E 1 gK cA
abbrev H4:=O 1 gK peG
lemma H5:Aug 1 2 6 0 0 6 0:=matrix_leaf (by decide)
abbrev a3:=h aD aD
abbrev aH:=o aD a3
abbrev dS:=g H5 aH
abbrev c5:=g H5 dS
lemma a4:Aug 1 2 5 0 5 0 1:=matrix_leaf (by decide)
abbrev bY:=d bA bA
abbrev bO:=W a4 bY
abbrev p2:=b bO bO
abbrev peH:=d (o H4 c5) p2
abbrev gL:=d c3 c3
abbrev yI:=g bN gL
abbrev H6:=d yI yI
abbrev peI:=o peH H6
abbrev p3:=r peI peI
abbrev peJ:=F 2 p3 p3
abbrev peK:=F 4 peJ peJ
lemma peL:Aug 1 18 42 0 414 19 0:=matrix_leaf (by decide)
lemma peM:Aug 1 9 42 0 207 19 0:=matrix_leaf (by decide)
lemma q6P:Aug 1 3 10 0 0 0 3:=matrix_leaf (by decide)
lemma q6Q:Aug 1 3 10 0 0 10 0:=matrix_leaf (by decide)
abbrev cN:=a q6P q6Q
lemma q6R:Aug 1 3 5 0 0 0 3:=matrix_leaf (by decide)
lemma q6S:Aug 1 3 5 0 0 5 0:=matrix_leaf (by decide)
abbrev bZ:=a q6R q6S
abbrev k5:=t b9 b9
abbrev k6:=z b9 k5
abbrev eC:=H 3 aS k6
abbrev gM:=G 3 aD eC
abbrev p4:=j bZ gM
lemma H7:Aug 1 3 6 0 0 0 3:=matrix_leaf (by decide)
lemma q6T:Aug 1 3 6 0 0 6 0:=matrix_leaf (by decide)
abbrev aP:=a H7 q6T
abbrev h9:=o aD aP
abbrev peN:=b (j cN p4) (b h9 bB)
lemma peO:Aug 1 3 42 0 69 19 0:=matrix_leaf (by decide)
lemma peP:Aug 1 6 42 0 138 19 0:=matrix_leaf (by decide)
lemma peQ:Aug 1 2 2 1 1 0 0:=matrix_leaf (by decide)
lemma gN:Aug 1 2 2 0 2 0 1:=matrix_leaf (by decide)
abbrev H8:=c peQ gN
abbrev bP:=Z 2 0 0 (U (V (U gN))) e8
abbrev H9:=S 0 H8 bP
abbrev a5:=c a4 a4
abbrev peR:=b H9 a5
abbrev dT:=c bN bN
abbrev peS:=b peR dT
lemma peT:Aug 1 20 42 0 460 19 0:=matrix_leaf (by decide)
abbrev peU:=a peT peT
abbrev peV:=F 5 (l (a peL peL) (l (a peM peM) (d (d peN (a peO peO)) (a peP peP)))) (d (d (d (l (f peS peS) peN) p1) H2) peU)
abbrev yJ:=d h8 h8
abbrev yK:=d bL yJ
abbrev Ia:=g gJ h8
abbrev yL:=g gJ fA
abbrev peW:=d fA (d bL (d yL yL))
abbrev peX:=o yJ (h h8 peW)
lemma k7:Aug 1 2 21 1 20 0 0:=matrix_leaf (by decide)
abbrev peY:=t k7 k7
abbrev p5:=H 3 aS eC
abbrev peZ:=b p5 bZ
lemma q6U:Aug 1 3 11 0 0 0 3:=matrix_leaf (by decide)
lemma q6V:Aug 1 3 11 0 0 11 0:=matrix_leaf (by decide)
abbrev aQ:=a q6U q6V
abbrev p6:=b peZ aQ
abbrev pe0:=l p6 p6
abbrev gO:=d bM bM
lemma pe1:Aug 1 2 79 0 148 5 0:=matrix_leaf (by decide)
lemma pe2:Aug 1 2 5 0 10 0 0:=matrix_leaf (by decide)
abbrev gP:=b bA (c pe2 pe2)
lemma pe3:Aug 1 2 10 0 20 0 0:=matrix_leaf (by decide)
lemma pe4:Aug 1 2 20 0 40 0 0:=matrix_leaf (by decide)
abbrev pe5:=b (b gP (c pe3 pe3)) (c pe4 pe4)
lemma pe6:Aug 1 2 40 0 80 0 0:=matrix_leaf (by decide)
abbrev pe7:=b (c pe1 pe1) (b pe5 (c pe6 pe6))
abbrev yM:=b cA bZ
abbrev aC:=b a3 a3
abbrev aB:=o aD aC
abbrev pe8:=b yM aB
abbrev cO:=b aB aB
abbrev Ib:=b cO cO
abbrev bQ:=b aG aG
abbrev yN:=b cA bQ
abbrev pe9:=f yN yN
lemma Ic:Aug 1 2 18 0 0 18 0:=matrix_leaf (by decide)
lemma pfA:Aug 1 2 18 0 0 0 2:=matrix_leaf (by decide)
abbrev aL:=b aC aC
abbrev bR:=o aD aL
abbrev k8:=g Ic (g pfA bR)
lemma yO:Aug 1 2 10 0 10 0 1:=matrix_leaf (by decide)
abbrev bC:=c yO yO
abbrev a6:=c gI gI
abbrev fB:=Z 2 0 0 (U (V (U gN))) a6
abbrev aI:=c p0 p0
abbrev fC:=S 0 fB aI
lemma q6W:Aug 1 3 7 0 0 0 3:=matrix_leaf (by decide)
lemma k9:Aug 1 3 7 0 0 7 0:=matrix_leaf (by decide)
abbrev aY:=a q6W k9
abbrev lA:=b a3 aY
abbrev Ie:=b aB lA
abbrev pfB:=g (T 0 bC fC) Ie
lemma If:Aug 1 2 10 0 0 10 0:=matrix_leaf (by decide)
lemma pfC:Aug 1 2 10 0 0 0 2:=matrix_leaf (by decide)
abbrev lB:=g pfC aB
abbrev gQ:=g If lB
abbrev yP:=b gQ gQ
abbrev aJ:=h bA bY
abbrev c6:=p a4 aJ
abbrev Ig:=p a4 c6
abbrev iA:=b aJ aJ
abbrev pfD:=b Ig iA
abbrev pfE:=b pfD pfD
abbrev pfF:=b (b (b k8 pfB) (b yP yP)) (b pfE pfE)
lemma pfG:Aug 1 4 39 0 78 0 2:=matrix_leaf (by decide)
lemma b0:Aug 1 2 4 1 3 0 0:=matrix_leaf (by decide)
abbrev b1:=u bP bP
abbrev p7:=W e7 b1
lemma q6X:Aug 1 4 5 0 0 5 0:=matrix_leaf (by decide)
lemma q6Y:Aug 1 4 5 0 0 0 4:=matrix_leaf (by decide)
abbrev yQ:=a q6X q6Y
abbrev pfH:=b (p b0 p7) yQ
lemma Ih:Aug 1 4 10 0 20 0 2:=matrix_leaf (by decide)
abbrev p8:=a Ih Ih
lemma Ii:Aug 1 4 20 0 40 0 2:=matrix_leaf (by decide)
abbrev pfI:=a Ii Ii
abbrev p9:=W e7 eA
abbrev pfJ:=p b0 p9
lemma qA:Aug 1 4 5 0 10 0 2:=matrix_leaf (by decide)
abbrev iB:=a qA qA
abbrev pfK:=b pfJ iB
abbrev pfL:=b (b pfK p8) pfI
abbrev Ij:=C 6 (A 9 (b (h yK yK) (o yK (h Ia peW))) (A 9 peX (h (d (C 7 peY (E 6 k7 (E 6 gJ pe0))) bM) gO))) (l (d (n pe7 (k (b (b pe8 cO) Ib) (k Ib (k cO pe9)))) pfF) (l pfF (n pe7 (k (f (a pfG pfG) (b (b pfH p8) pfI)) (f pfL pfL)))))
lemma q6Z:M 2 4 1 1 0 0 1 1 0 0 15:=R rfl
lemma q60:M 2 4 1 0 2 0 2 1 0 0 16:=R rfl
lemma q61:M 3 3 1 0 1 0 4 1 0 0 17:=R rfl
lemma q62:M 3 3 1 0 0 1 4 1 0 0 18:=R rfl
abbrev b2:=h aG aG
lemma pfM:Aug 1 5 20 0 55 9 0:=matrix_leaf (by decide)
lemma pfN:Aug 1 11 20 0 121 9 0:=matrix_leaf (by decide)
abbrev bD:=p peQ bP
abbrev lC:=Z 2 0 0 (U (V (U gN))) (V (U gN))
abbrev qB:=Z 1 0 0 (U (V lC)) (V lC)
abbrev pfO:=d bD qB
abbrev pfP:=b pfO dS
abbrev aT:=p aS aG
abbrev aU:=p aS aT
abbrev iC:=h aU aU
abbrev pfQ:=d pfP (h iC k1)
lemma pfR:Aug 1 10 20 0 110 9 0:=matrix_leaf (by decide)
lemma gR:Aug 1 2 5 1 4 0 0:=matrix_leaf (by decide)
abbrev qC:=b (g gR bZ) iB
abbrev cB:=S 0 a5 a5
abbrev iD:=b cB bC
abbrev b3:=c yO c2
abbrev lD:=Y 5 0 0 cB (U b3)
abbrev gS:=g If aB
abbrev pfS:=b lD gS
lemma pfT:Aug 1 5 10 0 30 0 2:=matrix_leaf (by decide)
abbrev qD:=a pfT pfT
abbrev pfU:=d gQ qD
abbrev pfV:=b (d (b qC p8) (g iD pfS)) (b pfU pfU)
lemma pfW:Aug 1 19 20 0 209 9 0:=matrix_leaf (by decide)
abbrev iE:=h bO bO
abbrev Ik:=h iE iE
lemma Il:Aug 1 10 10 0 60 0 4:=matrix_leaf (by decide)
abbrev Im:=a Il Il
lemma qE:Aug 1 2 5 0 4 3 0:=matrix_leaf (by decide)
abbrev Io:=E 1 qE pfJ
lemma gT:Aug 1 5 5 0 15 0 2:=matrix_leaf (by decide)
abbrev gU:=a gT gT
abbrev Ip:=b Io gU
abbrev pfX:=q (b Ik Ik) (k Im (r Ip Ip))
lemma pfY:Aug 1 20 20 0 220 0 9:=matrix_leaf (by decide)
lemma Iq:Aug 1 2 18 0 18 0 1:=matrix_leaf (by decide)
lemma bE:Aug 1 2 9 0 9 0 1:=matrix_leaf (by decide)
abbrev c7:=c bE bE
abbrev cP:=c aS aS
abbrev dU:=S 0 cP cP
abbrev pfZ:=b dU aI
abbrev pf0:=b c7 pfZ
abbrev Ir:=b (c Iq Iq) pf0
abbrev qF:=c gR a4
abbrev iF:=S 0 qF a5
abbrev Is:=S 0 iF bC
lemma It:Aug 1 2 20 0 20 0 1:=matrix_leaf (by decide)
abbrev yR:=c It It
abbrev yS:=b (f Ir (b Is yR)) (b Ir (b iD yR))
abbrev pf1:=t yS yS
lemma q63:Aug 1 2 38 0 4 36 0:=matrix_leaf (by decide)
abbrev aZ:=p aS a3
abbrev Iu:=b aZ aZ
abbrev pf2:=b Iu Iu
abbrev yT:=b gS gS
abbrev pf3:=E 1 yS (f (b (g q63 (b bR pf2)) (b pfS yT)) (b (b (b pfP lD) yT) (b yT yT)))
abbrev q64:=K 32 (K 32 (K 32 (e (e (e qYJ (i (y (y (y qZR (N (U (V (U (b pd8 pd8)))))) (N (U (V (U (b pd9 pd9)))))) (N (U (V (U pW))))) (N (V (U (d peB peB)))))) (i (y (y (y (y q12 (N (U (V HS)))) (N (U (V (U HU))))) (N (U (V (U HW))))) (N (U (V (U (a HX (a HX HX))))))) (N (U (V (U (a yG yG))))))) (i (y (y (y (y (i q6L (N (U (V (U q6M))))) (N (U (V (b HS HS))))) (N (U (V (U (b HU HU)))))) (N (U (V (U (b HW HW)))))) (N (U (V (U (a HZ (a HZ HZ))))))) (N (U (V (U (a peD peD))))))) (I 15 (I 8 (I 8 (e (e (e (y (y (e (y (i q6N q6O) (N (V aF))) (N (V yH))) (N (V (U cM)))) (N (V (U H0)))) (N (V (U p1)))) (N (V (U H2)))) (N (V (U H3)))) (N (V (U peK)))) (N (U (V (U peV))))) (N (U (V (U Ij)))))) (I 15 (I 8 (I 8 (e (e (e (y (y (e (y (i q6Z q60) (N (V aF))) (N (V yH))) (N (V (U cM)))) (N (V (U H0)))) (N (V (U p1)))) (N (V (U H2)))) (N (V (U H3)))) (N (V (U peK)))) (N (U (V (U peV))))) (N (U (V (U Ij)))))) (I 15 (J 9 (I 4 (I 2 (I 2 (e (e (y (y (i q61 q62) (N (V (U b2)))) (N (V (U cM)))) (N (V (U (a pfM pfM))))) (N (V (U (a pfN pfN))))) (N (U (V (U (h (F 1 pfQ pfQ) (a pfR pfR))))))) (N (U (V (U (r pfV pfV)))))) (N (U (V (U (k (G 2 (a pfW pfW) pfX) (k (a pfY pfY) pfX))))))) (N (U (V (U (x (l pf1 (z yS pf1)) (q pf3 pf3))))))) (N (U (V (U Ij)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma q65:M 1 42 5 0 95 0 21 1 0 0 19:=P rfl
lemma iG:Aug 1 5 42 0 95 23 0:=matrix_leaf (by decide)
abbrev yU:=a iG iG
lemma pf4:Aug 1 6 42 0 114 23 0:=matrix_leaf (by decide)
abbrev gV:=a c4 aJ
abbrev iH:=h gV gV
lemma qG:Aug 1 3 11 0 18 5 0:=matrix_leaf (by decide)
abbrev pf5:=a qG qG
lemma q66:Aug 1 3 11 0 6 9 0:=matrix_leaf (by decide)
abbrev Iv:=m q66 p4
abbrev pf6:=n pf5 (n qG Iv)
lemma qH:Aug 1 6 21 0 63 0 3:=matrix_leaf (by decide)
abbrev pf7:=c H1 (a p1 p1)
abbrev pf8:=c pf7 pf7
lemma yV:Aug 1 2 10 1 9 0 0:=matrix_leaf (by decide)
abbrev pf9:=c yV c2
lemma Iw:Aug 1 3 10 0 21 3 0:=matrix_leaf (by decide)
abbrev Ix:=a Iw Iw
abbrev Iy:=b (b (g pf9 Ix) yI) yL
abbrev pgA:=B 2 iG (B 1 Iy Iy)
abbrev pgB:=D 2 pgA pgA
lemma cQ:Aug 1 2 6 1 5 0 0:=matrix_leaf (by decide)
abbrev pgC:=c cQ p0
abbrev qI:=T 1 a5 pgC
abbrev Iz:=f bC qI
abbrev fD:=W b9 aD
abbrev yW:=f fD fD
abbrev IA:=k aU yW
abbrev pgD:=k cN IA
abbrev fE:=p b9 a3
abbrev pgE:=b (b fE bZ) aQ
lemma pgF:Aug 1 5 42 0 130 16 0:=matrix_leaf (by decide)
lemma pgG:Aug 1 10 42 0 260 16 0:=matrix_leaf (by decide)
lemma yX:Aug 1 20 42 0 420 21 0:=matrix_leaf (by decide)
abbrev pgH:=a (d (d (l (f Iz Iz) (f pgD pgE)) (a pgF pgF)) (a pgG pgG)) (a yX (a yX yX))
abbrev yY:=C 5 pgH pgH
abbrev IB:=h bL gO
abbrev pgI:=o (d (d p6 fA) bM) IB
lemma bF:Aug 1 3 10 0 15 5 0:=matrix_leaf (by decide)
abbrev gW:=c aB aB
abbrev lE:=g aB gW
abbrev yZ:=g bF lE
abbrev pgJ:=g bF yZ
abbrev pgK:=g bF pgJ
lemma qJ:Aug 1 5 10 0 25 5 0:=matrix_leaf (by decide)
abbrev pgL:=a qJ qJ
abbrev y0:=a qJ pgL
abbrev IC:=h y0 y0
abbrev aM:=g a4 bA
abbrev qK:=X 6 0 0 (V eB) eB
abbrev y1:=p bP qK
abbrev aV:=a gT (W pR y1)
abbrev y2:=p aM aV
abbrev y3:=b aV aV
abbrev ID:=p aM y3
abbrev IE:=b y3 y3
lemma IF:Aug 1 6 19 0 57 0 3:=matrix_leaf (by decide)
lemma cC:Aug 1 3 6 0 9 3 0:=matrix_leaf (by decide)
abbrev y4:=L 1 fD fD
abbrev qL:=H 2 fD y4
abbrev IG:=n cC (n cC qL)
lemma pgM:Aug 1 5 6 0 5 5 0:=matrix_leaf (by decide)
abbrev eD:=g a4 aM
abbrev c8:=W a4 eD
abbrev qM:=p a4 c8
abbrev qN:=a pgM qM
abbrev pgN:=l (b (b y2 ID) IE) (j (a IF (a IF IF)) (b (h IG qN) k2))
abbrev IH:=o bA p2
abbrev pgO:=b bO IH
lemma pgP:Aug 1 2 22 0 0 22 0:=matrix_leaf (by decide)
lemma q67:Aug 1 2 22 0 0 0 2:=matrix_leaf (by decide)
abbrev a7:=o aD cO
abbrev II:=g q67 a7
abbrev y5:=g pgP II
abbrev y6:=b pgO y5
abbrev pgQ:=g Ic bR
lemma y7:Aug 1 6 18 0 54 0 3:=matrix_leaf (by decide)
abbrev qO:=a y7 y7
abbrev y8:=p a4 Ig
lemma y9:Aug 1 3 6 0 12 2 0:=matrix_leaf (by decide)
abbrev qP:=a y9 y9
lemma pgR:Aug 1 2 3 0 6 0 0:=matrix_leaf (by decide)
abbrev dV:=b aD (c pgR pgR)
lemma gX:Aug 1 3 4 0 6 2 0:=matrix_leaf (by decide)
abbrev zA:=a gX gX
abbrev iI:=h eC zA
abbrev zB:=n dV iI
abbrev pgS:=v y8 (G 3 qP zB)
lemma qQ:Aug 1 6 6 0 24 0 2:=matrix_leaf (by decide)
abbrev pgT:=a qQ qQ
abbrev pgU:=h aJ pgT
lemma gY:Aug 1 3 9 0 9 0 2:=matrix_leaf (by decide)
lemma iJ:Aug 1 3 9 0 9 6 0:=matrix_leaf (by decide)
abbrev zC:=a iJ gY
abbrev qR:=a gT gU
abbrev iK:=b qR qR
abbrev pgV:=b (b (g gY (c zC zC)) iK) (b iK iK)
abbrev pgW:=a Iy (a iG yU)
abbrev pgX:=t pgW pgW
abbrev IJ:=q pgX pgX
abbrev iL:=h bY bY
abbrev IK:=b iL iL
abbrev IL:=t gR gR
abbrev pgY:=q IL IL
abbrev IM:=E 4 gR pgY
abbrev pgZ:=G 5 bA IM
lemma q68:M 1 2 2 0 2 0 0 1 317 0 0:=P rfl
lemma q69:M 1 2 2 0 2 0 0 1 318 0 0:=P rfl
lemma q7A:M 1 2 2 0 2 0 0 1 319 0 0:=P rfl
lemma q7B:M 1 2 2 0 2 0 0 1 320 0 0:=P rfl
lemma q7C:M 1 2 2 0 2 0 0 1 321 0 0:=P rfl
lemma q7D:M 1 2 2 0 2 0 0 1 322 0 0:=P rfl
lemma q7E:M 1 2 2 0 2 0 0 1 323 0 0:=P rfl
lemma q7F:M 1 2 2 0 2 0 0 1 324 0 0:=P rfl
lemma q7G:M 1 2 2 0 2 0 0 1 325 0 0:=P rfl
lemma q7H:M 1 2 2 0 2 0 0 1 326 0 0:=P rfl
lemma q7I:M 1 2 2 0 2 0 0 1 327 0 0:=P rfl
lemma q7J:M 1 2 2 0 2 0 0 1 328 0 0:=P rfl
lemma q7K:M 1 2 2 0 2 0 0 1 329 0 0:=P rfl
lemma q7L:M 1 2 2 0 2 0 0 1 330 0 0:=P rfl
lemma q7M:M 1 2 2 0 2 0 0 1 331 0 0:=P rfl
lemma q7N:M 1 2 2 0 2 0 0 1 332 0 0:=P rfl
lemma q7O:M 1 2 2 0 2 0 0 1 333 0 0:=P rfl
lemma pg0:Aug 1 2 17 0 0 0 2:=matrix_leaf (by decide)
lemma IN:Aug 1 3 17 0 0 17 0:=matrix_leaf (by decide)
lemma q7P:M 1 2 2 0 2 0 0 1 334 0 0:=P rfl
lemma q7Q:M 1 2 2 0 2 0 0 1 335 0 0:=P rfl
lemma q7R:M 1 2 2 0 2 0 0 1 336 0 0:=P rfl
lemma q7S:M 1 2 2 0 2 0 0 1 337 0 0:=P rfl
lemma q7T:M 1 2 2 0 2 0 0 1 338 0 0:=P rfl
lemma q7U:M 1 2 2 0 2 0 0 1 339 0 0:=P rfl
lemma q7V:M 1 2 2 0 2 0 0 1 340 0 0:=P rfl
lemma q7W:M 1 2 2 0 2 0 0 1 341 0 0:=P rfl
lemma IP:Aug 1 2 8 0 0 0 2:=matrix_leaf (by decide)
lemma zD:Aug 1 3 8 0 0 8 0:=matrix_leaf (by decide)
lemma q7X:M 1 2 2 0 2 0 0 1 342 0 0:=P rfl
lemma q7Y:M 1 2 2 0 2 0 0 1 343 0 0:=P rfl
lemma q7Z:M 1 2 2 0 2 0 0 1 344 0 0:=P rfl
lemma q70:M 1 2 2 0 2 0 0 1 345 0 0:=P rfl
lemma q71:M 1 2 2 0 2 0 0 1 346 0 0:=P rfl
lemma q72:M 1 2 2 0 2 0 0 1 347 0 0:=P rfl
lemma cR:Aug 1 2 3 0 0 0 2:=matrix_leaf (by decide)
lemma q73:M 1 3 3 0 4 0 1 1 348 0 0:=P rfl
lemma q74:M 1 3 3 0 4 0 1 1 349 0 0:=P rfl
lemma q75:M 1 3 3 0 4 0 1 1 350 0 0:=P rfl
lemma q76:M 1 3 3 0 4 0 1 1 351 0 0:=P rfl
lemma q77:M 1 3 3 0 4 0 1 1 352 0 0:=P rfl
lemma q78:M 1 3 3 0 4 1 0 1 353 0 0:=P rfl
lemma q79:M 1 3 3 0 4 0 1 1 354 0 0:=P rfl
lemma q8A:M 1 2 2 0 2 0 0 1 355 0 0:=P rfl
lemma q8B:M 1 2 2 0 2 0 0 1 356 0 0:=P rfl
lemma q8C:M 1 2 2 0 2 0 0 1 357 0 0:=P rfl
lemma q8D:M 1 2 2 0 2 0 0 1 358 0 0:=P rfl
lemma q8E:M 1 2 2 0 2 0 0 1 359 0 0:=P rfl
lemma q8F:M 1 2 2 0 2 0 0 1 360 0 0:=P rfl
lemma q8G:M 1 2 2 0 2 0 0 1 361 0 0:=P rfl
lemma q8H:M 1 2 2 0 2 0 0 1 362 0 0:=P rfl
lemma q8I:M 1 2 2 0 2 0 0 1 363 0 0:=P rfl
lemma q8J:M 1 2 2 0 2 0 0 1 364 0 0:=P rfl
lemma q8K:M 1 2 2 0 2 0 0 1 365 0 0:=P rfl
lemma q8L:M 1 2 2 0 2 0 0 1 366 0 0:=P rfl
lemma q8M:M 1 2 2 0 2 0 0 1 367 0 0:=P rfl
lemma q8N:M 1 2 2 0 2 0 0 1 368 0 0:=P rfl
lemma q8O:M 1 2 2 0 2 0 0 1 369 0 0:=P rfl
lemma q8P:M 1 2 2 0 2 0 0 1 370 0 0:=P rfl
lemma q8Q:M 1 2 2 0 2 0 0 1 371 0 0:=P rfl
lemma q8R:M 1 2 2 0 2 0 0 1 372 0 0:=P rfl
lemma pg1:Aug 1 3 18 0 0 18 0:=matrix_leaf (by decide)
lemma q8S:M 1 2 2 0 2 0 0 1 373 0 0:=P rfl
lemma q8T:M 1 2 2 0 2 0 0 1 374 0 0:=P rfl
lemma q8U:M 1 2 2 0 2 0 0 1 375 0 0:=P rfl
lemma q8V:M 1 2 2 0 2 0 0 1 376 0 0:=P rfl
lemma q8W:M 1 2 2 0 2 0 0 1 377 0 0:=P rfl
lemma q8X:M 1 2 2 0 2 0 0 1 378 0 0:=P rfl
lemma q8Y:M 1 2 2 0 2 0 0 1 379 0 0:=P rfl
lemma q8Z:M 1 2 2 0 2 0 0 1 380 0 0:=P rfl
lemma q80:M 1 2 2 0 2 0 0 1 381 0 0:=P rfl
lemma qS:Aug 1 2 9 0 0 0 2:=matrix_leaf (by decide)
lemma lF:Aug 1 3 9 0 0 9 0:=matrix_leaf (by decide)
lemma q81:M 1 2 2 0 2 0 0 1 382 0 0:=P rfl
lemma q82:M 1 2 2 0 2 0 0 1 383 0 0:=P rfl
lemma q83:M 1 2 2 0 2 0 0 1 384 0 0:=P rfl
lemma q84:M 1 2 2 0 2 0 0 1 385 0 0:=P rfl
lemma q85:M 1 2 2 0 2 0 0 1 386 0 0:=P rfl
lemma q86:M 1 2 2 0 2 0 0 1 387 0 0:=P rfl
lemma q87:M 1 3 3 0 4 0 1 1 388 0 0:=P rfl
lemma q88:M 1 3 3 0 4 0 1 1 389 0 0:=P rfl
lemma q89:M 1 3 3 0 4 0 1 1 390 0 0:=P rfl
lemma q9A:M 1 3 3 0 4 0 1 1 391 0 0:=P rfl
lemma q9B:M 1 3 3 0 4 0 1 1 392 0 0:=P rfl
lemma q9C:M 1 3 3 0 4 1 0 1 393 0 0:=P rfl
lemma q9D:M 1 3 3 0 4 0 1 1 394 0 0:=P rfl
abbrev q9E:=e (e (y (i (e (e q68 (e q69 (e q7A (e q7B q7C)))) (e (e q7D (e q7E q7F)) (e q7G (e q7H (e q7I (e q7J (e q7K (e q7L (e q7M (e q7N q7O)))))))))) (N (U (V (U pg0))))) (N (U (V IN)))) (e (y (i (e q7P (e q7Q (e q7R (e q7S (e q7T (e q7U (e q7V q7W))))))) (N (U (V (U IP))))) (N (U (V zD)))) (e (y (i (e q7X (e q7Y (e q7Z q70))) (N (U (V (U b8))))) (N (U (V c0)))) (e (y (i (e q71 q72) (N (U (V (U aO))))) (N (U cR))) (e q73 (e q74 (e q75 (e q76 (e q77 (e q78 q79)))))))))) (e (y (i (e (e q8A (e q8B (e q8C (e q8D (e q8E q8F))))) (e (e q8G (e q8H q8I)) (e q8J (e q8K (e q8L (e q8M (e q8N (e q8O (e q8P (e q8Q q8R)))))))))) (N (U (V (U pfA))))) (N (U (V pg1)))) (e (y (i (e q8S (e q8T (e q8U (e q8V (e q8W (e q8X (e q8Y (e q8Z q80)))))))) (N (U (V (U qS))))) (N (U (V lF)))) (e (y (i (e q81 (e q82 (e q83 q84))) (N (U (V (U b8))))) (N (U (V c0)))) (e (y (i (e q85 q86) (N (U (V (U aO))))) (N (U cR))) (e q87 (e q88 (e q89 (e q9A (e q9B (e q9C q9D))))))))))
lemma q9F:M 1 2 2 0 2 0 0 1 395 0 0:=P rfl
lemma q9G:M 1 2 2 0 2 0 0 1 396 0 0:=P rfl
lemma q9H:M 1 2 2 0 2 0 0 1 397 0 0:=P rfl
lemma q9I:M 1 2 2 0 2 0 0 1 398 0 0:=P rfl
lemma q9J:M 1 2 2 0 2 0 0 1 399 0 0:=P rfl
lemma q9K:M 1 2 2 0 2 0 0 1 400 0 0:=P rfl
lemma q9L:M 1 2 2 0 2 0 0 1 401 0 0:=P rfl
lemma q9M:M 1 2 2 0 2 0 0 1 402 0 0:=P rfl
lemma q9N:M 1 2 2 0 2 0 0 1 403 0 0:=P rfl
lemma q9O:M 1 2 2 0 2 0 0 1 404 0 0:=P rfl
lemma q9P:M 1 2 2 0 2 0 0 1 405 0 0:=P rfl
lemma q9Q:M 1 2 2 0 2 0 0 1 406 0 0:=P rfl
lemma q9R:M 1 2 2 0 2 0 0 1 407 0 0:=P rfl
lemma q9S:M 1 2 2 0 2 0 0 1 408 0 0:=P rfl
lemma q9T:M 1 2 2 0 2 0 0 1 409 0 0:=P rfl
lemma q9U:M 1 2 2 0 2 0 0 1 410 0 0:=P rfl
lemma q9V:M 1 2 2 0 2 0 0 1 411 0 0:=P rfl
lemma q9W:M 1 2 2 0 2 0 0 1 412 0 0:=P rfl
lemma q9X:M 1 2 2 0 2 0 0 1 413 0 0:=P rfl
lemma q9Y:M 1 2 2 0 2 0 0 1 414 0 0:=P rfl
lemma q9Z:M 1 2 2 0 2 0 0 1 415 0 0:=P rfl
lemma q90:M 1 2 2 0 2 0 0 1 416 0 0:=P rfl
lemma q91:M 1 2 2 0 2 0 0 1 417 0 0:=P rfl
lemma q92:M 1 2 2 0 2 0 0 1 418 0 0:=P rfl
lemma q93:M 1 2 2 0 2 0 0 1 419 0 0:=P rfl
lemma q94:M 1 2 2 0 2 0 0 1 420 0 0:=P rfl
lemma q95:M 1 2 2 0 2 0 0 1 421 0 0:=P rfl
lemma q96:M 1 2 2 0 2 0 0 1 422 0 0:=P rfl
lemma q97:M 1 2 2 0 2 0 0 1 423 0 0:=P rfl
lemma q98:M 1 2 2 0 2 0 0 1 424 0 0:=P rfl
lemma q99:M 1 2 2 0 2 0 0 1 425 0 0:=P rfl
lemma raA:M 1 2 2 0 2 0 0 1 426 0 0:=P rfl
lemma raB:M 1 3 3 0 4 0 1 1 427 0 0:=P rfl
lemma raC:M 1 3 3 0 4 0 1 1 428 0 0:=P rfl
lemma raD:M 1 3 3 0 4 0 1 1 429 0 0:=P rfl
lemma raE:M 1 3 3 0 4 0 1 1 430 0 0:=P rfl
lemma raF:M 1 3 3 0 4 0 1 1 431 0 0:=P rfl
lemma raG:M 1 3 3 0 4 1 0 1 432 0 0:=P rfl
lemma raH:M 1 3 3 0 4 0 1 1 433 0 0:=P rfl
lemma raI:M 1 2 2 0 2 0 0 1 434 0 0:=P rfl
lemma raJ:M 1 2 2 0 2 0 0 1 435 0 0:=P rfl
lemma raK:M 1 2 2 0 2 0 0 1 436 0 0:=P rfl
lemma raL:M 1 2 2 0 2 0 0 1 437 0 0:=P rfl
lemma raM:M 1 2 2 0 2 0 0 1 438 0 0:=P rfl
lemma raN:M 1 2 2 0 2 0 0 1 439 0 0:=P rfl
lemma raO:M 1 2 2 0 2 0 0 1 440 0 0:=P rfl
lemma qT:Aug 1 2 7 0 0 0 2:=matrix_leaf (by decide)
lemma raP:M 1 2 2 0 2 0 0 1 441 0 0:=P rfl
lemma raQ:M 1 2 2 0 2 0 0 1 442 0 0:=P rfl
lemma raR:M 1 2 2 0 2 0 0 1 443 0 0:=P rfl
lemma raS:M 1 2 2 0 2 0 0 1 444 0 0:=P rfl
lemma raT:M 1 2 2 0 2 0 0 1 445 0 0:=P rfl
lemma raU:M 1 2 2 0 2 0 0 1 446 0 0:=P rfl
lemma raV:M 1 3 3 0 4 0 1 1 447 0 0:=P rfl
lemma raW:M 1 3 3 0 4 0 1 1 448 0 0:=P rfl
lemma raX:M 1 3 3 0 4 0 1 1 449 0 0:=P rfl
lemma raY:M 1 3 3 0 4 0 1 1 450 0 0:=P rfl
lemma raZ:M 1 3 3 0 4 1 0 1 451 0 0:=P rfl
lemma ra0:M 1 3 3 0 4 0 1 1 452 0 0:=P rfl
lemma ra1:M 1 2 2 0 2 0 0 1 453 0 0:=P rfl
lemma ra2:M 1 2 2 0 2 0 0 1 454 0 0:=P rfl
lemma ra3:M 1 2 2 0 2 0 0 1 455 0 0:=P rfl
lemma ra4:M 1 2 2 0 2 0 0 1 456 0 0:=P rfl
lemma ra5:M 1 2 2 0 2 0 0 1 457 0 0:=P rfl
lemma ra6:M 1 2 2 0 2 0 0 1 458 0 0:=P rfl
lemma ra7:M 1 2 2 0 2 0 0 1 459 0 0:=P rfl
lemma ra8:M 1 2 2 0 2 0 0 1 460 0 0:=P rfl
lemma ra9:M 1 2 2 0 2 0 0 1 461 0 0:=P rfl
lemma rbA:M 1 2 2 0 2 0 0 1 462 0 0:=P rfl
lemma rbB:M 1 2 2 0 2 0 0 1 463 0 0:=P rfl
lemma rbC:M 1 2 2 0 2 0 0 1 464 0 0:=P rfl
lemma rbD:M 1 2 2 0 2 0 0 1 465 0 0:=P rfl
lemma rbE:M 1 2 2 0 2 0 0 1 466 0 0:=P rfl
lemma rbF:M 1 2 2 0 2 0 0 1 467 0 0:=P rfl
lemma rbG:M 1 3 3 0 4 0 1 1 468 0 0:=P rfl
lemma rbH:M 1 3 3 0 4 0 1 1 469 0 0:=P rfl
lemma rbI:M 1 3 3 0 4 0 1 1 470 0 0:=P rfl
lemma rbJ:M 1 3 3 0 4 0 1 1 471 0 0:=P rfl
lemma rbK:M 1 3 3 0 4 0 1 1 472 0 0:=P rfl
lemma rbL:M 1 3 3 0 4 1 0 1 473 0 0:=P rfl
lemma rbM:M 1 3 3 0 4 0 1 1 474 0 0:=P rfl
abbrev rbN:=e (e (y (i (e (e q9F (e q9G (e q9H (e q9I q9J)))) (e (e q9K (e q9L q9M)) (e q9N (e q9O (e q9P (e q9Q (e q9R (e q9S (e q9T (e q9U q9V)))))))))) (N (U (V (U pg0))))) (N (U (V IN)))) (e (y (i (e q9W (e q9X (e q9Y (e q9Z (e q90 (e q91 (e q92 (e q93 q94)))))))) (N (U (V (U qS))))) (N (U (V lF)))) (e (y (i (e q95 (e q96 (e q97 q98))) (N (U (V (U b8))))) (N (U (V c0)))) (e (y (i (e q99 raA) (N (U (V (U aO))))) (N (U cR))) (e raB (e raC (e raD (e raE (e raF (e raG raH)))))))))) (e (e (y (i (e raI (e raJ (e raK (e raL (e raM (e raN raO)))))) (N (U (V (U qT))))) (N (U (V k9)))) (e (y (i (e raP (e raQ (e raR raS))) (N (U (V (U b8))))) (N (U (V c0)))) (e (y (i (e raT raU) (N (U (V (U aO))))) (N (U cR))) (e raV (e raW (e raX (e raY (e raZ ra0)))))))) (e (y (i (e ra1 (e ra2 (e ra3 (e ra4 (e ra5 (e ra6 (e ra7 (e ra8 ra9)))))))) (N (U (V (U qS))))) (N (U (V lF)))) (e (y (i (e rbA (e rbB (e rbC rbD))) (N (U (V (U b8))))) (N (U (V c0)))) (e (y (i (e rbE rbF) (N (U (V (U aO))))) (N (U cR))) (e rbG (e rbH (e rbI (e rbJ (e rbK (e rbL rbM))))))))))
lemma rbO:Aug 1 3 79 0 0 0 3:=matrix_leaf (by decide)
lemma rbP:Aug 1 3 79 0 0 79 0:=matrix_leaf (by decide)
abbrev dW:=o aD bZ
lemma rbQ:Aug 1 3 12 0 0 0 3:=matrix_leaf (by decide)
lemma rbR:Aug 1 3 12 0 0 12 0:=matrix_leaf (by decide)
abbrev eE:=a rbQ rbR
abbrev IQ:=g gR a5
lemma zE:Aug 1 5 79 0 158 0 3:=matrix_leaf (by decide)
abbrev IR:=a zE zE
lemma c9:Aug 1 3 5 0 9 2 0:=matrix_leaf (by decide)
lemma fF:Aug 1 5 5 0 5 0 4:=matrix_leaf (by decide)
abbrev qU:=a fF c8
abbrev IT:=p c9 qU
abbrev IU:=p c9 IT
abbrev lG:=a c9 c9
abbrev zF:=c c9 lG
abbrev qV:=h zF zF
abbrev IV:=b qV qV
lemma lH:Aug 1 5 5 0 10 0 3:=matrix_leaf (by decide)
abbrev IW:=a lH lH
abbrev lI:=a lH IW
abbrev lJ:=b lI lI
lemma gZ:Aug 1 3 5 1 8 0 0:=matrix_leaf (by decide)
abbrev lK:=c lG lG
abbrev pg2:=W gZ lK
abbrev pg3:=b lJ lJ
abbrev zG:=u aV aV
abbrev pg4:=p aV zG
lemma lL:Aug 1 5 5 0 0 0 5:=matrix_leaf (by decide)
abbrev IX:=X 0 0 0 (V lL) lL
abbrev iM:=a lL (a IX IX)
abbrev zH:=b iM iM
abbrev zI:=b zH zH
abbrev pg5:=b (b pg4 zH) zI
abbrev pg6:=p (a gU gU) zG
abbrev pg7:=b zI (b pg6 pg6)
abbrev IY:=a IR IR
abbrev pg8:=c zE IY
lemma rbS:M 1 2 2 0 2 0 0 1 475 0 0:=P rfl
lemma rbT:M 1 2 2 0 2 0 0 1 476 0 0:=P rfl
lemma rbU:M 1 2 2 0 2 0 0 1 477 0 0:=P rfl
lemma rbV:M 1 2 2 0 2 0 0 1 478 0 0:=P rfl
lemma rbW:M 1 2 2 0 2 0 0 1 479 0 0:=P rfl
lemma rbX:M 1 2 2 0 2 0 0 1 480 0 0:=P rfl
lemma rbY:M 1 2 2 0 2 0 0 1 481 0 0:=P rfl
lemma rbZ:M 3 2 1 0 0 0 3 1 482 0 0:=R rfl
lemma rb0:M 3 2 1 0 0 0 3 1 482 0 1:=R rfl
lemma lM:Aug 1 3 3 0 0 0 3:=matrix_leaf (by decide)
lemma rb1:M 1 2 2 0 2 0 0 1 485 0 0:=P rfl
lemma rb2:M 1 2 2 0 2 0 0 1 486 0 0:=P rfl
lemma rb3:M 1 3 3 0 4 0 1 1 487 0 0:=P rfl
lemma rb4:M 1 3 3 0 4 0 1 1 488 0 0:=P rfl
lemma rb5:M 1 3 3 0 4 0 1 1 489 0 0:=P rfl
lemma rb6:M 1 3 3 0 4 0 1 1 490 0 0:=P rfl
lemma rb7:M 1 3 3 0 4 1 0 1 491 0 0:=P rfl
lemma rb8:M 1 3 3 0 4 0 1 1 492 0 0:=P rfl
lemma rb9:M 1 2 2 0 2 0 0 1 493 0 0:=P rfl
lemma rcA:M 1 2 2 0 2 0 0 1 494 0 0:=P rfl
lemma rcB:M 1 2 2 0 2 0 0 1 495 0 0:=P rfl
lemma rcC:M 1 2 2 0 2 0 0 1 496 0 0:=P rfl
lemma rcD:M 1 2 2 0 2 0 0 1 497 0 0:=P rfl
lemma rcE:M 1 2 2 0 2 0 0 1 498 0 0:=P rfl
lemma rcF:M 1 2 2 0 2 0 0 1 499 0 0:=P rfl
lemma rcG:M 1 2 2 0 2 0 0 1 500 0 0:=P rfl
lemma rcH:M 1 2 2 0 2 0 0 1 501 0 0:=P rfl
lemma rcI:M 1 2 2 0 2 0 0 1 502 0 0:=P rfl
lemma rcJ:M 1 2 2 0 2 0 0 1 503 0 0:=P rfl
lemma rcK:M 1 2 2 0 2 0 0 1 504 0 0:=P rfl
lemma rcL:M 1 2 2 0 2 0 0 1 505 0 0:=P rfl
lemma rcM:M 1 2 2 0 2 0 0 1 506 0 0:=P rfl
lemma rcN:M 1 3 3 0 4 0 1 1 507 0 0:=P rfl
lemma rcO:M 1 3 3 0 4 0 1 1 508 0 0:=P rfl
lemma rcP:M 1 3 3 0 4 0 1 1 509 0 0:=P rfl
lemma rcQ:M 1 3 3 0 4 0 1 1 510 0 0:=P rfl
lemma rcR:M 1 3 3 0 4 1 0 1 511 0 0:=P rfl
lemma rcS:M 1 3 3 0 4 0 1 1 512 0 0:=P rfl
lemma rcT:M 1 2 2 0 2 0 0 1 513 0 0:=P rfl
lemma rcU:M 1 2 2 0 2 0 0 1 514 0 0:=P rfl
lemma rcV:M 1 2 2 0 2 0 0 1 515 0 0:=P rfl
lemma rcW:M 1 2 2 0 2 0 0 1 516 0 0:=P rfl
lemma rcX:M 1 2 2 0 2 0 0 1 517 0 0:=P rfl
lemma rcY:M 1 2 2 0 2 0 0 1 518 0 0:=P rfl
lemma rcZ:M 1 2 2 0 2 0 0 1 519 0 0:=P rfl
lemma rc0:M 1 2 2 0 2 0 0 1 520 0 0:=P rfl
lemma rc1:M 1 2 2 0 2 0 0 1 521 0 0:=P rfl
lemma rc2:M 1 2 2 0 2 0 0 1 522 0 0:=P rfl
lemma rc3:M 1 2 2 0 2 0 0 1 523 0 0:=P rfl
lemma rc4:M 1 2 2 0 2 0 0 1 524 0 0:=P rfl
lemma rc5:M 1 2 2 0 2 0 0 1 525 0 0:=P rfl
lemma rc6:M 1 3 3 0 4 0 1 1 526 0 0:=P rfl
lemma rc7:M 1 3 3 0 4 0 1 1 527 0 0:=P rfl
lemma rc8:M 1 3 3 0 4 0 1 1 528 0 0:=P rfl
lemma rc9:M 1 3 3 0 4 0 1 1 529 0 0:=P rfl
lemma rdA:M 1 3 3 0 4 1 0 1 530 0 0:=P rfl
lemma rdB:M 1 3 3 0 4 0 1 1 531 0 0:=P rfl
lemma rdC:M 1 2 2 0 2 0 0 1 532 0 0:=P rfl
lemma rdD:M 1 2 2 0 2 0 0 1 533 0 0:=P rfl
lemma rdE:M 1 2 2 0 2 0 0 1 534 0 0:=P rfl
lemma rdF:M 1 2 2 0 2 0 0 1 535 0 0:=P rfl
lemma rdG:M 1 2 2 0 2 0 0 1 536 0 0:=P rfl
lemma rdH:M 1 2 2 0 2 0 0 1 537 0 0:=P rfl
lemma rdI:M 1 2 2 0 2 0 0 1 538 0 0:=P rfl
lemma rdJ:M 1 2 2 0 2 0 0 1 539 0 0:=P rfl
lemma rdK:M 1 2 2 0 2 0 0 1 540 0 0:=P rfl
lemma rdL:M 1 2 2 0 2 0 0 1 541 0 0:=P rfl
lemma rdM:M 1 2 2 0 2 0 0 1 542 0 0:=P rfl
lemma rdN:M 1 2 2 0 2 0 0 1 543 0 0:=P rfl
lemma rdO:M 1 2 2 0 2 0 0 1 544 0 0:=P rfl
lemma rdP:M 1 2 2 0 2 0 0 1 545 0 0:=P rfl
lemma rdQ:M 1 2 2 0 2 0 0 1 546 0 0:=P rfl
lemma rdR:M 1 3 3 0 4 0 1 1 547 0 0:=P rfl
lemma rdS:M 1 3 3 0 4 0 1 1 548 0 0:=P rfl
lemma rdT:M 1 3 3 0 4 0 1 1 549 0 0:=P rfl
lemma rdU:M 1 3 3 0 4 0 1 1 550 0 0:=P rfl
lemma rdV:M 1 3 3 0 4 0 1 1 551 0 0:=P rfl
lemma rdW:M 1 3 3 0 4 1 0 1 552 0 0:=P rfl
lemma rdX:M 1 3 3 0 4 0 1 1 553 0 0:=P rfl
lemma rdY:M 1 2 2 0 2 0 0 1 554 0 0:=P rfl
lemma rdZ:M 1 2 2 0 2 0 0 1 555 0 0:=P rfl
lemma rd0:M 1 2 2 0 2 0 0 1 556 0 0:=P rfl
lemma rd1:M 1 2 2 0 2 0 0 1 557 0 0:=P rfl
lemma rd2:M 1 2 2 0 2 0 0 1 558 0 0:=P rfl
lemma rd3:M 1 2 2 0 2 0 0 1 559 0 0:=P rfl
lemma rd4:M 1 2 2 0 2 0 0 1 560 0 0:=P rfl
lemma rd5:M 3 2 1 0 0 0 3 1 561 0 0:=R rfl
lemma rd6:M 3 2 1 0 0 0 3 1 561 0 1:=R rfl
lemma rd7:M 1 2 2 0 2 0 0 1 564 0 0:=P rfl
lemma rd8:M 1 2 2 0 2 0 0 1 565 0 0:=P rfl
lemma rd9:M 1 3 3 0 4 0 1 1 566 0 0:=P rfl
lemma reA:M 1 3 3 0 4 0 1 1 567 0 0:=P rfl
lemma reB:M 1 3 3 0 4 0 1 1 568 0 0:=P rfl
lemma reC:M 1 3 3 0 4 0 1 1 569 0 0:=P rfl
lemma reD:M 1 3 3 0 4 1 0 1 570 0 0:=P rfl
lemma reE:M 1 3 3 0 4 0 1 1 571 0 0:=P rfl
lemma reF:M 1 2 2 0 2 0 0 1 572 0 0:=P rfl
lemma reG:M 1 2 2 0 2 0 0 1 573 0 0:=P rfl
lemma reH:M 1 2 2 0 2 0 0 1 574 0 0:=P rfl
lemma reI:M 1 2 2 0 2 0 0 1 575 0 0:=P rfl
lemma reJ:M 1 2 2 0 2 0 0 1 576 0 0:=P rfl
lemma reK:M 1 2 2 0 2 0 0 1 577 0 0:=P rfl
lemma reL:M 1 2 2 0 2 0 0 1 578 0 0:=P rfl
lemma reM:M 1 2 2 0 2 0 0 1 579 0 0:=P rfl
lemma reN:M 1 2 2 0 2 0 0 1 580 0 0:=P rfl
lemma reO:M 1 2 2 0 2 0 0 1 581 0 0:=P rfl
lemma reP:M 1 2 2 0 2 0 0 1 582 0 0:=P rfl
lemma reQ:M 1 2 2 0 2 0 0 1 583 0 0:=P rfl
lemma reR:M 1 2 2 0 2 0 0 1 584 0 0:=P rfl
lemma reS:M 1 2 2 0 2 0 0 1 585 0 0:=P rfl
lemma reT:M 1 3 3 0 4 0 1 1 586 0 0:=P rfl
lemma reU:M 1 3 3 0 4 0 1 1 587 0 0:=P rfl
lemma reV:M 1 3 3 0 4 0 1 1 588 0 0:=P rfl
lemma reW:M 1 3 3 0 4 0 1 1 589 0 0:=P rfl
lemma reX:M 1 3 3 0 4 1 0 1 590 0 0:=P rfl
lemma reY:M 1 3 3 0 4 0 1 1 591 0 0:=P rfl
lemma reZ:M 1 2 2 0 2 0 0 1 592 0 0:=P rfl
lemma re0:M 1 2 2 0 2 0 0 1 593 0 0:=P rfl
lemma re1:M 1 2 2 0 2 0 0 1 594 0 0:=P rfl
lemma re2:M 1 2 2 0 2 0 0 1 595 0 0:=P rfl
lemma re3:M 1 2 2 0 2 0 0 1 596 0 0:=P rfl
lemma re4:M 1 2 2 0 2 0 0 1 597 0 0:=P rfl
lemma re5:M 1 2 2 0 2 0 0 1 598 0 0:=P rfl
lemma re6:M 1 2 2 0 2 0 0 1 599 0 0:=P rfl
lemma re7:M 1 2 2 0 2 0 0 1 600 0 0:=P rfl
lemma re8:M 1 2 2 0 2 0 0 1 601 0 0:=P rfl
lemma re9:M 1 2 2 0 2 0 0 1 602 0 0:=P rfl
lemma rfA:M 1 2 2 0 2 0 0 1 603 0 0:=P rfl
lemma rfB:M 1 2 2 0 2 0 0 1 604 0 0:=P rfl
lemma rfC:M 1 3 3 0 4 0 1 1 605 0 0:=P rfl
lemma rfD:M 1 3 3 0 4 0 1 1 606 0 0:=P rfl
lemma rfE:M 1 3 3 0 4 0 1 1 607 0 0:=P rfl
lemma rfF:M 1 3 3 0 4 0 1 1 608 0 0:=P rfl
lemma rfG:M 1 3 3 0 4 1 0 1 609 0 0:=P rfl
lemma rfH:M 1 3 3 0 4 0 1 1 610 0 0:=P rfl
lemma rfI:M 1 2 2 0 2 0 0 1 611 0 0:=P rfl
lemma rfJ:M 1 2 2 0 2 0 0 1 612 0 0:=P rfl
lemma rfK:M 1 2 2 0 2 0 0 1 613 0 0:=P rfl
lemma rfL:M 1 2 2 0 2 0 0 1 614 0 0:=P rfl
lemma rfM:M 1 2 2 0 2 0 0 1 615 0 0:=P rfl
lemma rfN:M 1 2 2 0 2 0 0 1 616 0 0:=P rfl
lemma rfO:M 1 2 2 0 2 0 0 1 617 0 0:=P rfl
lemma rfP:M 1 2 2 0 2 0 0 1 618 0 0:=P rfl
lemma rfQ:M 1 2 2 0 2 0 0 1 619 0 0:=P rfl
lemma rfR:M 1 2 2 0 2 0 0 1 620 0 0:=P rfl
lemma rfS:M 1 2 2 0 2 0 0 1 621 0 0:=P rfl
lemma rfT:M 1 2 2 0 2 0 0 1 622 0 0:=P rfl
lemma rfU:M 1 2 2 0 2 0 0 1 623 0 0:=P rfl
lemma rfV:M 1 2 2 0 2 0 0 1 624 0 0:=P rfl
lemma rfW:M 1 2 2 0 2 0 0 1 625 0 0:=P rfl
lemma rfX:M 1 3 3 0 4 0 1 1 626 0 0:=P rfl
lemma rfY:M 1 3 3 0 4 0 1 1 627 0 0:=P rfl
lemma rfZ:M 1 3 3 0 4 0 1 1 628 0 0:=P rfl
lemma rf0:M 1 3 3 0 4 0 1 1 629 0 0:=P rfl
lemma rf1:M 1 3 3 0 4 0 1 1 630 0 0:=P rfl
lemma rf2:M 1 3 3 0 4 1 0 1 631 0 0:=P rfl
lemma rf3:M 1 3 3 0 4 0 1 1 632 0 0:=P rfl
abbrev rf4:=e (e (e (e (y (i (e rbS (e rbT (e rbU (e rbV (e rbW (e rbX rbY)))))) (N (U (V (U qT))))) (N (U (V k9)))) (e (y (i (i rbZ rb0) (N (U (V (U aS))))) (N (U (V lM)))) (e (y (i (e rb1 rb2) (N (U (V (U aO))))) (N (U cR))) (e rb3 (e rb4 (e rb5 (e rb6 (e rb7 rb8)))))))) (e (y (i (e rb9 (e rcA (e rcB (e rcC (e rcD (e rcE (e rcF rcG))))))) (N (U (V (U IP))))) (N (U (V zD)))) (e (y (i (e rcH (e rcI (e rcJ rcK))) (N (U (V (U b8))))) (N (U (V c0)))) (e (y (i (e rcL rcM) (N (U (V (U aO))))) (N (U cR))) (e rcN (e rcO (e rcP (e rcQ (e rcR rcS))))))))) (e (e (y (i (e rcT (e rcU (e rcV (e rcW (e rcX (e rcY rcZ)))))) (N (U (V (U qT))))) (N (U (V k9)))) (e (y (i (e rc0 (e rc1 (e rc2 rc3))) (N (U (V (U b8))))) (N (U (V c0)))) (e (y (i (e rc4 rc5) (N (U (V (U aO))))) (N (U cR))) (e rc6 (e rc7 (e rc8 (e rc9 (e rdA rdB)))))))) (e (y (i (e rdC (e rdD (e rdE (e rdF (e rdG (e rdH (e rdI (e rdJ rdK)))))))) (N (U (V (U qS))))) (N (U (V lF)))) (e (y (i (e rdL (e rdM (e rdN rdO))) (N (U (V (U b8))))) (N (U (V c0)))) (e (y (i (e rdP rdQ) (N (U (V (U aO))))) (N (U cR))) (e rdR (e rdS (e rdT (e rdU (e rdV (e rdW rdX))))))))))) (e (e (e (y (i (e rdY (e rdZ (e rd0 (e rd1 (e rd2 (e rd3 rd4)))))) (N (U (V (U qT))))) (N (U (V k9)))) (e (y (i (i rd5 rd6) (N (U (V (U aS))))) (N (U (V lM)))) (e (y (i (e rd7 rd8) (N (U (V (U aO))))) (N (U cR))) (e rd9 (e reA (e reB (e reC (e reD reE)))))))) (e (y (i (e reF (e reG (e reH (e reI (e reJ (e reK (e reL reM))))))) (N (U (V (U IP))))) (N (U (V zD)))) (e (y (i (e reN (e reO (e reP reQ))) (N (U (V (U b8))))) (N (U (V c0)))) (e (y (i (e reR reS) (N (U (V (U aO))))) (N (U cR))) (e reT (e reU (e reV (e reW (e reX reY))))))))) (e (e (y (i (e reZ (e re0 (e re1 (e re2 (e re3 (e re4 re5)))))) (N (U (V (U qT))))) (N (U (V k9)))) (e (y (i (e re6 (e re7 (e re8 re9))) (N (U (V (U b8))))) (N (U (V c0)))) (e (y (i (e rfA rfB) (N (U (V (U aO))))) (N (U cR))) (e rfC (e rfD (e rfE (e rfF (e rfG rfH)))))))) (e (y (i (e rfI (e rfJ (e rfK (e rfL (e rfM (e rfN (e rfO (e rfP rfQ)))))))) (N (U (V (U qS))))) (N (U (V lF)))) (e (y (i (e rfR (e rfS (e rfT rfU))) (N (U (V (U b8))))) (N (U (V c0)))) (e (y (i (e rfV rfW) (N (U (V (U aO))))) (N (U cR))) (e rfX (e rfY (e rfZ (e rf0 (e rf1 (e rf2 rf3)))))))))))
lemma rf5:Aug 1 3 20 0 0 0 3:=matrix_leaf (by decide)
lemma rf6:Aug 1 3 20 0 0 20 0:=matrix_leaf (by decide)
abbrev pg9:=b (b (b yM cN) (a rf5 rf6)) HK
lemma IZ:Aug 1 5 19 0 38 0 3:=matrix_leaf (by decide)
abbrev phA:=a IZ IZ
abbrev lN:=X 15 0 0 (V gT) aV
abbrev phB:=u gT lN
abbrev phC:=b (b (c IZ (a phA phA)) (b zH (b phB phB))) (b zI zI)
lemma phD:Aug 1 5 39 0 78 0 3:=matrix_leaf (by decide)
abbrev phE:=a phD phD
abbrev phF:=a phE phE
lemma phG:Aug 1 5 20 0 40 0 3:=matrix_leaf (by decide)
abbrev phH:=a phG phG
abbrev phI:=a phH phH
lemma phJ:Aug 1 8 20 0 20 0 7:=matrix_leaf (by decide)
abbrev dA:=t gK bD
abbrev iN:=c aC aC
lemma phK:Aug 1 2 5 0 2 4 0:=matrix_leaf (by decide)
abbrev eF:=S 0 e8 cP
abbrev lO:=c phK eF
abbrev qW:=c lO lO
abbrev phL:=d (p dA iN) (b qW qW)
lemma phM:Aug 1 11 79 0 474 0 5:=matrix_leaf (by decide)
abbrev I0:=a phM phM
abbrev phN:=a I0 I0
lemma phO:Aug 1 11 39 0 234 0 5:=matrix_leaf (by decide)
abbrev I1:=a phO phO
abbrev phP:=a I1 I1
lemma phQ:Aug 1 11 20 0 120 0 5:=matrix_leaf (by decide)
abbrev I2:=a phQ phQ
abbrev phR:=a I2 I2
lemma phS:Aug 1 10 11 0 60 5 0:=matrix_leaf (by decide)
abbrev I3:=a phS phS
abbrev bS:=h aT aT
abbrev I4:=g bK bS
abbrev phT:=h Ip (h I4 I4)
abbrev phU:=F 2 (a I3 I3) (B 1 phT phT)
abbrev phV:=A 4 (a phN phN) (A 4 (a phP phP) (A 4 (a phR phR) (B 2 phU phU)))
lemma rf7:Aug 1 2 78 0 0 78 0:=matrix_leaf (by decide)
lemma rf8:Aug 1 2 78 0 0 0 2:=matrix_leaf (by decide)
abbrev zJ:=b bR cO
lemma phW:Aug 1 5 78 0 234 0 2:=matrix_leaf (by decide)
lemma phX:Aug 1 11 78 0 468 0 5:=matrix_leaf (by decide)
abbrev g0:=d gL gL
abbrev cD:=d c3 g0
abbrev zK:=o Im cD
abbrev I5:=d zK zK
abbrev phY:=k (d (d (g rf7 (g rf8 (b zJ Ib))) (a phW phW)) (a phX phX)) (k (h I5 I5) (F 2 I5 p3))
abbrev phZ:=B 2 phY phY
abbrev ph0:=B 4 phZ phZ
abbrev ph1:=X 0 0 0 (V lM) lM
abbrev cS:=a lM ph1
abbrev dB:=b cS cS
abbrev fG:=Z 6 0 0 (U (V (U eB))) dB
lemma I6:Aug 1 7 7 0 28 0 3:=matrix_leaf (by decide)
abbrev b4:=p aS aH
abbrev fH:=c gI e7
lemma I7:Aug 1 4 5 0 15 0 1:=matrix_leaf (by decide)
abbrev iO:=a I7 I7
abbrev ph2:=d b4 (p fH iO)
abbrev ph3:=a I6 ph2
abbrev ph4:=W fG ph3
lemma I8:Aug 1 10 10 0 50 0 5:=matrix_leaf (by decide)
lemma zL:Aug 1 2 8 0 8 0 1:=matrix_leaf (by decide)
lemma g1:Aug 1 2 8 0 8 4 0:=matrix_leaf (by decide)
abbrev fI:=c zL g1
lemma I9:Aug 1 4 5 0 12 2 0:=matrix_leaf (by decide)
abbrev ph5:=b bY (a I9 I9)
lemma iP:Aug 1 4 4 0 12 0 1:=matrix_leaf (by decide)
abbrev g2:=a iP iP
abbrev g3:=X 12 0 0 (V iP) g2
abbrev dX:=Z 6 0 0 (U (V (U eB))) cS
abbrev eG:=u dX dX
abbrev ph6:=h (o g3 eG) ph4
lemma Ja:Aug 1 11 19 0 114 0 5:=matrix_leaf (by decide)
abbrev Jb:=a Ja (a Ja Ja)
lemma lP:Aug 1 3 11 0 15 6 0:=matrix_leaf (by decide)
abbrev zM:=L 3 aG k6
abbrev Jc:=o zM iN
abbrev ph7:=n lP Jc
abbrev zN:=l (b (o ph4 (a I8 (h (Z 1 0 0 (U (V lC)) fI) (d ph5 ph5)))) (b ph6 ph6)) (j Jb (h (d ph7 HN) k4))
abbrev ph8:=j zN zN
lemma rf9:Aug 1 2 78 0 18 69 0:=matrix_leaf (by decide)
abbrev lQ:=S 0 a6 a5
abbrev ph9:=b (b lQ bC) iD
abbrev piA:=b ph9 ph9
lemma piB:Aug 1 2 39 0 39 0 1:=matrix_leaf (by decide)
abbrev piC:=b Ir (c piB piB)
abbrev Jd:=c a3 a3
lemma iQ:Aug 1 4 6 0 6 0 3:=matrix_leaf (by decide)
abbrev Je:=t cQ cQ
abbrev cT:=z cQ Je
abbrev eH:=n bK cT
abbrev qX:=m iQ eH
abbrev Jf:=b c5 c5
lemma piD:Aug 1 2 6 0 12 0 0:=matrix_leaf (by decide)
abbrev qY:=c piD piD
abbrev eI:=b aD qY
lemma piE:Aug 1 2 12 0 20 2 0:=matrix_leaf (by decide)
abbrev piF:=b (b (h y1 y1) Jf) (g (b eI (c piE piE)) Ie)
lemma piG:Aug 1 5 18 0 54 0 2:=matrix_leaf (by decide)
abbrev piH:=a piG piG
lemma zO:Aug 1 5 9 0 27 0 2:=matrix_leaf (by decide)
abbrev Jg:=a zO zO
lemma Jh:Aug 1 5 6 0 12 0 3:=matrix_leaf (by decide)
lemma qZ:Aug 1 3 6 0 6 0 2:=matrix_leaf (by decide)
lemma g4:Aug 1 4 6 0 12 3 0:=matrix_leaf (by decide)
abbrev eJ:=c b0 e7
abbrev Ji:=H 2 eJ (L 1 eJ eJ)
abbrev Jj:=m g4 Ji
abbrev zP:=n qZ Jj
abbrev piI:=m Jh zP
lemma Jk:Aug 1 5 6 0 18 0 2:=matrix_leaf (by decide)
abbrev Jl:=a Jk Jk
abbrev piJ:=a Jl Jl
lemma piK:Aug 1 5 39 0 117 0 2:=matrix_leaf (by decide)
abbrev Jm:=a piK piK
lemma piL:Aug 1 6 11 0 30 6 0:=matrix_leaf (by decide)
abbrev g5:=c cC aH
abbrev lR:=c g5 g5
abbrev piM:=o zP lR
abbrev dC:=p aS aB
abbrev Jn:=c lP dC
abbrev Jo:=g lP (g lP Jn)
abbrev Jp:=j (a Jb Jb) (h (c (m piL (m piL piM)) (c Jo Jo)) (a k4 k4))
lemma Jq:Aug 1 10 21 0 100 11 0:=matrix_leaf (by decide)
abbrev zQ:=a Jq Jq
abbrev q0:=b zQ bM
lemma piN:Aug 1 2 21 0 28 7 0:=matrix_leaf (by decide)
abbrev zR:=b bL (c piN piN)
abbrev dD:=b aM aM
abbrev Jr:=g c2 dD
abbrev piO:=a Jr Jr
lemma piP:Aug 1 4 11 0 20 6 0:=matrix_leaf (by decide)
abbrev piQ:=T 1 piO (c (f eD (p bD g2)) (a piP piP))
abbrev piR:=t piQ piQ
abbrev piS:=B 4 q0 (E 4 (d zR zR) (k piR piR))
abbrev piT:=x piS piS
abbrev piU:=C 8 piT piT
lemma Js:Aug 1 2 39 0 12 33 0:=matrix_leaf (by decide)
abbrev piV:=b (b (S 0 bP aI) cB) iD
abbrev piW:=g Js (c Js piV)
lemma piX:Aug 1 4 9 0 18 0 2:=matrix_leaf (by decide)
abbrev q1:=a piX piX
abbrev cE:=S 0 H8 cP
abbrev lS:=S 0 cE a5
abbrev zS:=S 0 lS bC
abbrev piY:=n piV (k (f q1 qC) (t zS zS))
abbrev Jt:=l (g Js piW) piY
abbrev piZ:=l (l piW piY) Jt
lemma Ju:Aug 1 2 78 0 24 66 0:=matrix_leaf (by decide)
abbrev cU:=b cP dU
abbrev pi0:=b c7 cB
lemma Jv:Aug 1 4 4 0 8 0 2:=matrix_leaf (by decide)
abbrev pi1:=a Jv Jv
abbrev Jw:=p b0 pi1
abbrev eK:=g bK b2
abbrev Jx:=a eK eK
abbrev pi2:=f piO (b (Z 1 0 1 (V (U p9)) (U (V (U (u dA a3))))) Jx)
abbrev pi3:=r pi2 pi2
abbrev q2:=a kW kW
abbrev pi4:=b bM q2
lemma zT:Aug 1 20 21 0 220 10 0:=matrix_leaf (by decide)
abbrev Jy:=a zT zT
abbrev zU:=b gO Jy
abbrev Jz:=a zU zU
lemma pi5:Aug 1 20 42 0 380 23 0:=matrix_leaf (by decide)
abbrev g6:=c b9 aS
abbrev dY:=S 0 g6 cP
abbrev lT:=T 1 a5 dY
abbrev zV:=f bC lT
abbrev q3:=k bZ yW
abbrev pi6:=k cN q3
abbrev lU:=p b9 aT
abbrev pi7:=b lU bZ
abbrev pi8:=f pi6 (b pi7 aQ)
lemma pi9:Aug 1 5 42 0 120 18 0:=matrix_leaf (by decide)
lemma pjA:Aug 1 10 42 0 240 18 0:=matrix_leaf (by decide)
lemma rgA:Aug 1 2 20 0 20 10 0:=matrix_leaf (by decide)
abbrev q4:=c It rgA
abbrev lV:=c cQ bK
abbrev zW:=S 0 lV aF
abbrev pjB:=T 1 b3 zW
abbrev JA:=T 1 q4 pjB
abbrev pjC:=Y 34 1 0 JA (U zR)
lemma pjD:Aug 1 6 21 0 84 7 0:=matrix_leaf (by decide)
abbrev pjE:=b cL (a pjD pjD)
abbrev pjF:=d (r pjC pjC) (d pjE pjE)
lemma JB:Aug 1 20 21 0 240 9 0:=matrix_leaf (by decide)
abbrev JC:=a JB JB
abbrev pjG:=b gO JC
abbrev pjH:=d pjG pjG
abbrev zX:=Z 0 0 1 (V lC) (U eJ)
abbrev q5:=b zX aF
abbrev JD:=f (S 0 b3 b3) (T 1 b3 q5)
abbrev pjI:=t JD JD
lemma pjJ:Aug 1 10 21 0 130 8 0:=matrix_leaf (by decide)
abbrev zY:=a pjJ pjJ
lemma pjK:Aug 1 10 10 0 80 0 2:=matrix_leaf (by decide)
abbrev pjL:=o (a pjK pjK) cD
abbrev pjM:=a (d (l pjI (z JD pjI)) (b zY pjL)) Jz
abbrev JE:=a q0 q0
abbrev JF:=S 0 eJ aF
lemma zZ:Aug 1 2 12 0 12 0 1:=matrix_leaf (by decide)
abbrev eL:=c zZ cZ
abbrev pjN:=b JF eL
abbrev JG:=f q4 pjN
abbrev pjO:=t JG JG
abbrev pjP:=d pZ pZ
lemma fJ:Aug 1 5 21 0 55 10 0:=matrix_leaf (by decide)
abbrev z0:=a fJ fJ
abbrev z1:=a z0 z0
abbrev z2:=c fJ z1
abbrev pjQ:=c z2 z2
abbrev pjR:=d pjQ pjQ
lemma q6:Aug 1 2 12 1 11 0 0:=matrix_leaf (by decide)
abbrev q7:=c q6 cZ
abbrev pjS:=T 1 b3 q7
abbrev JH:=f q4 pjS
abbrev pjT:=r JH JH
lemma pjU:Aug 1 20 21 0 260 8 0:=matrix_leaf (by decide)
abbrev z3:=d (d (l pjT (q JH pjT)) (b bM zY)) (b gO (a pjU pjU))
lemma z4:Aug 1 40 42 0 840 21 0:=matrix_leaf (by decide)
abbrev pjV:=a z4 (a z4 z4)
lemma q8:Aug 1 5 42 0 105 21 0:=matrix_leaf (by decide)
abbrev z5:=a q8 q8
abbrev JI:=c q8 (a z5 z5)
abbrev z6:=d JI JI
abbrev JJ:=d z6 z6
abbrev z7:=d JJ JJ
abbrev pjW:=h z7 z7
abbrev pjX:=F 5 z3 z3
lemma z8:Aug 1 42 80 0 1680 0 21:=matrix_leaf (by decide)
abbrev z9:=a z8 (a z8 z8)
abbrev pjY:=A 10 (F 5 (d (E 5 (a JE JE) (D 5 JE (B 5 q0 (a (l pjO (z JG pjO)) q0)))) (b pjP (a pjR pjR))) (a (a z3 pjV) z7)) (B 10 pjW (a pjX z9))
abbrev rgB:=K 40 (K 103 (J 16 (J 8 (I 4 (i (J 2 (J 2 (e q9E rbN) (N (U (V (k (a rbO rbP) (b (k (b dW eE) (k cN (f IQ IQ))) HK)))))) (N (U (V (U (k (a zE IR) (b (k (b IU IV) (k lJ (f pg2 pg2))) (b pg3 pg3)))))))) (N (U (V (U (b (b (c pg5 pg5) (c pg7 pg7)) (c pg8 pg8))))))) (J 2 (i (J 2 rf4 (N (U (V (f pg9 pg9))))) (N (U (V (b phC phC))))) (N (U (V (k (c IY IY) (k (c phF phF) (k (c phI phI) (B 2 (a phJ phJ) (f phL phL)))))))))) (N (U (V (U (A 4 phV phV)))))) (N (U (V (U (A 8 ph0 ph0)))))) (N (U (V (U (A 47 (A 32 (C 12 (B 6 ph8 ph8) (C 6 (s (s (g rf9 (c piA piA)) (s (d piC piC) (j (c zJ zJ) (b (b (j Jd qX) gW) (c cO cO))))) (s (b piF piF) (b (j (a piH piH) (j (a Jg Jg) (b piI piJ))) (a Jm Jm)))) (j Jp Jp))) (F 16 piU piU)) (A 14 (w (C 12 (A 6 piZ piZ) (C 6 (l (n Ju (f (D 2 (b (b cU bC) (b cB cB)) (f (T 1 c7 iF) zS)) (f (c pi0 pi0) (b (b Jw yQ) p8)))) (n Ju (n Ju (f (k (b (b a3 bZ) aB) pe9) (b pe8 pf2))))) (j Jt Jt))) (F 5 (d (d (k pi3 pi3) (a pi4 pi4)) Jz) (d (B 5 pi5 (B 5 pi5 (d (d (l (f zV zV) pi8) (a pi9 pi9)) (a pjA pjA)))) Jz))) (F 10 (a (q pjF pjF) (a pjH pjH)) (C 5 pjM pjM))))))))) (N (U (V (U (A 20 pjY pjY)))))
abbrev rgC:=I 175 (K 80 q64 (I 39 (I 20 (I 10 (I 8 (e (I 3 (e q65 (N (V yU))) (N (V (U (m pf4 (m pf4 (b (j iH pf6) (a qH cL)))))))) (N (V (U pf8)))) (N (V (U (x pgB pgB))))) (N (V (U yY)))) (N (U (V (U (F 8 (F 6 (m pgI (l (b (o pgK IC) (b IC IC)) pgN)) (m (l (d y6 y6) (j (d (g Ic pgQ) qO) (o pgS (h pgU pgU)))) (l (d pgV pgV) pgN))) (x IJ IJ))))))) (N (U (V (U (A 20 (F 10 (x (d (E 5 (a yU yU) (D 5 iG (B 5 iG (B 5 iG (A 5 (b bO IK) (b (G 5 bA pgZ) iA)))))) pf8) IJ) yY) (F 10 yY yY)))))))) rgB
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma rgD:M 1 10 28 0 112 0 4 1 0 0 24:=P rfl
lemma q9:Aug 1 3 5 0 6 3 0:=matrix_leaf (by decide)
abbrev rA:=G 3 aD k6
abbrev dE:=W aG cS
abbrev JK:=b (s q9 rA) dE
abbrev pjZ:=d JK gW
lemma Aa:Aug 1 7 10 0 35 5 0:=matrix_leaf (by decide)
abbrev lW:=a Aa Aa
abbrev Ab:=a Aa lW
abbrev JL:=h Ab Ab
lemma rB:Aug 1 5 7 0 14 0 3:=matrix_leaf (by decide)
abbrev JM:=a rB rB
abbrev JN:=a JM JM
abbrev Ac:=c rB JN
abbrev Ad:=b Ac Ac
abbrev pj0:=b Ad Ad
abbrev JO:=c pj0 pj0
abbrev pj1:=a qJ gQ
lemma rC:Aug 1 3 3 1 4 0 0:=matrix_leaf (by decide)
abbrev pj2:=B 1 rC rC
abbrev pj3:=L 2 pj2 pj2
abbrev lX:=h c6 c6
abbrev pj4:=h lX lX
lemma Ae:Aug 1 4 10 0 10 0 3:=matrix_leaf (by decide)
abbrev pj5:=a Ae (d gP gP)
lemma JP:Aug 1 9 10 0 45 5 0:=matrix_leaf (by decide)
abbrev pj6:=a JP (a JP JP)
lemma fK:Aug 1 4 4 1 9 0 0:=matrix_leaf (by decide)
lemma JQ:Aug 1 2 6 0 0 0 2:=matrix_leaf (by decide)
abbrev rD:=g JQ aH
abbrev iR:=c rD rD
abbrev pj7:=a I6 I6
abbrev pj8:=a ph2 pj7
abbrev pj9:=W (p fK iR) pj8
lemma JR:Aug 1 11 11 0 55 0 6:=matrix_leaf (by decide)
abbrev Af:=a JR (a JR JR)
lemma rgE:Aug 1 2 11 0 2 10 0:=matrix_leaf (by decide)
abbrev JS:=b eD eD
abbrev pkA:=g rgE (h JS lW)
abbrev pkB:=o (t pj9 pj9) (a Af (a pkA pkA))
abbrev pkC:=D 2 pkB pkB
abbrev pkD:=T 1 fH lV
lemma JT:Aug 1 4 10 0 24 4 0:=matrix_leaf (by decide)
lemma Ag:Aug 1 5 6 1 20 0 0:=matrix_leaf (by decide)
abbrev JU:=d lT x8
abbrev pkE:=r JU JU
abbrev JV:=a HL HL
abbrev pkF:=c k3 JV
abbrev pkG:=G 2 (L 2 (a lX lX) (t (d pkD (a JT JT)) (u (c Ag (a c5 c5)) (u aV qR)))) (a pkE (d pkF pkF))
lemma rgF:Aug 1 7 10 0 7 9 0:=matrix_leaf (by decide)
lemma a8:Aug 1 2 7 0 7 0 1:=matrix_leaf (by decide)
abbrev aK:=c a8 a8
abbrev JW:=c e7 e7
abbrev dF:=b aD JW
abbrev b5:=g a8 dF
abbrev cF:=g a8 b5
abbrev rE:=g a8 cF
abbrev rF:=g a8 rE
abbrev rG:=W a8 rF
abbrev rH:=p a8 rG
abbrev pkH:=o aK rH
abbrev pkI:=a rgF (a pkH pkH)
abbrev pkJ:=c pkI pkI
lemma Ah:Aug 1 7 7 0 21 0 4:=matrix_leaf (by decide)
lemma rgG:Aug 1 2 7 0 2 6 0:=matrix_leaf (by decide)
abbrev iS:=h b2 b2
abbrev pkK:=p bK iS
lemma iT:Aug 1 6 11 0 33 0 3:=matrix_leaf (by decide)
abbrev a0:=d c3 gL
abbrev JX:=a a0 a0
abbrev Ai:=c a0 JX
lemma Aj:Aug 1 7 11 0 33 0 4:=matrix_leaf (by decide)
lemma JY:Aug 1 10 11 0 55 0 5:=matrix_leaf (by decide)
abbrev Ak:=g a0 (c JX JX)
abbrev pkL:=a JY Ak
lemma rI:Aug 1 3 9 0 18 0 1:=matrix_leaf (by decide)
lemma g7:Aug 1 3 9 0 18 3 0:=matrix_leaf (by decide)
abbrev fL:=c g7 (a g7 g7)
abbrev Al:=g rI fL
lemma rJ:Aug 1 4 12 0 24 6 0:=matrix_leaf (by decide)
abbrev dG:=c aF dV
abbrev rK:=b eK dG
lemma pkM:Aug 1 3 21 0 24 13 0:=matrix_leaf (by decide)
abbrev pkN:=j aB (j aZ cT)
abbrev JZ:=c qV qV
abbrev pkO:=c (s (b Al (a rJ rK)) (n pkM (s pkM pkN))) (b (u JZ JZ) Ai)
lemma J0:Aug 1 4 10 0 30 0 1:=matrix_leaf (by decide)
abbrev J1:=c gP gP
lemma iU:Aug 1 5 5 0 20 0 1:=matrix_leaf (by decide)
abbrev J2:=a iU iU
abbrev J3:=a iU J2
abbrev Am:=d dV dV
abbrev rL:=c Am eG
abbrev J4:=b (g J0 (c J1 J1)) (o (X 20 0 0 (V iU) J3) rL)
abbrev pkP:=c J4 J4
abbrev pkQ:=c pkO (c pkP pkP)
lemma rM:Aug 1 3 21 0 30 11 0:=matrix_leaf (by decide)
abbrev J5:=a fJ z0
lemma iV:Aug 1 3 4 0 3 3 0:=matrix_leaf (by decide)
abbrev pkR:=a iV iV
abbrev lY:=u pkR pkR
lemma An:Aug 1 6 9 0 36 3 0:=matrix_leaf (by decide)
abbrev lZ:=a rI rI
abbrev eM:=c rI lZ
abbrev pkS:=c eM eM
lemma J6:Aug 1 9 11 0 36 7 0:=matrix_leaf (by decide)
abbrev pkT:=b p5 aP
abbrev pkU:=d pkT a0
lemma Ao:Aug 1 2 21 0 18 12 0:=matrix_leaf (by decide)
lemma pkV:Aug 1 7 21 0 84 9 0:=matrix_leaf (by decide)
abbrev pkW:=a pkV pkV
abbrev pkX:=r (m (d (g rM (c rM (b aZ aL))) J5) (j (W (p lY (Z 12 0 0 (U (V (U lY))) (V (U lY)))) (a An pkS)) (m J6 (m J6 pkU)))) (a (d (E 1 Ao zV) pkW) (d z2 z2))
abbrev pkY:=B 4 pkX pkX
abbrev pkZ:=c lJ lJ
abbrev J7:=H 5 a4 IM
abbrev pk0:=A 5 bO J7
lemma pk1:Aug 1 5 21 0 35 14 0:=matrix_leaf (by decide)
abbrev pk2:=a pk1 pk1
lemma J8:Aug 1 5 21 0 60 9 0:=matrix_leaf (by decide)
abbrev J9:=a J8 J8
abbrev pk3:=a J9 J9
abbrev pk4:=D 5 (o (c pkZ pkZ) Ak) (c (c (a (A 5 p2 pk0) pfB) (a pk2 pk2)) (c pk3 pk3))
lemma Ap:Aug 1 4 10 0 20 5 0:=matrix_leaf (by decide)
abbrev Aq:=a Ap Ih
lemma Ka:Aug 1 3 4 0 9 1 0:=matrix_leaf (by decide)
abbrev cG:=a Ka Ka
abbrev pk5:=h cA cG
abbrev rN:=a rI g7
lemma l0:Aug 1 2 6 0 4 4 0:=matrix_leaf (by decide)
abbrev Kb:=t l0 lV
abbrev pk6:=b Kb b2
abbrev pk7:=f rN pk6
abbrev Kc:=h c8 c8
abbrev fM:=a gZ c9
abbrev Kd:=r eF fM
abbrev pk8:=f Kc (b Kd c5)
lemma pk9:Aug 1 10 10 0 40 0 6:=matrix_leaf (by decide)
abbrev plA:=o (a pk9 pk9) cD
abbrev plB:=d plA plA
abbrev Ke:=a plB plB
abbrev fN:=Z 1 0 1 (V (U gN)) (U H8)
lemma plC:Aug 1 3 4 0 8 0 1:=matrix_leaf (by decide)
abbrev plD:=a plC plC
abbrev Kf:=o fN plD
lemma plE:Aug 1 6 7 0 35 0 1:=matrix_leaf (by decide)
abbrev plF:=a plE plE
abbrev Ar:=G 1 Ik (F 1 p2 (o Kf plF))
abbrev As:=r Ar Ar
abbrev rO:=a (B 4 yX (k As As)) (d pT pT)
abbrev plG:=x rO rO
abbrev Kg:=B 8 plG plG
lemma Kh:Aug 1 9 42 0 225 17 0:=matrix_leaf (by decide)
abbrev plH:=a Kh Kh
lemma plI:Aug 1 2 21 0 14 14 0:=matrix_leaf (by decide)
lemma plJ:Aug 1 3 21 0 21 0 2:=matrix_leaf (by decide)
lemma plK:Aug 1 2 21 0 20 11 0:=matrix_leaf (by decide)
abbrev l1:=g bN cM
abbrev plL:=k (g plI (g plI (a pd2 plJ))) (z plK (b (r JF JF) l1))
abbrev l2:=b fN cP
abbrev eN:=T 1 a5 l2
abbrev At:=f bC eN
abbrev Ki:=f pi6 pgE
lemma Kj:Aug 1 5 42 0 125 17 0:=matrix_leaf (by decide)
abbrev plM:=a Kj Kj
abbrev plN:=d (l (f At At) Ki) plM
lemma plO:Aug 1 10 42 0 250 17 0:=matrix_leaf (by decide)
abbrev plP:=C 5 (x plH (q plL plL)) (d plN (a plO plO))
lemma Au:Aug 1 2 42 0 18 33 0:=matrix_leaf (by decide)
abbrev Kk:=g b9 cP
abbrev plQ:=k aU (f Kk Kk)
abbrev rP:=b lU aP
abbrev plR:=f (k aB plQ) (f aB rP)
abbrev Kl:=n Au (n Au plR)
abbrev Km:=d (d (g (a Kl z5) JI) z6) JJ
abbrev Av:=B 6 (w plP plP) (m Km Km)
abbrev iW:=g bN a0
abbrev Kn:=g bN iW
abbrev plS:=b (h (o H9 c5) Ig) Kn
lemma plT:Aug 1 11 42 0 253 19 0:=matrix_leaf (by decide)
abbrev rQ:=a HQ HQ
abbrev plU:=a rQ rQ
abbrev plV:=F 2 Av (a (a (d (d (f plS plS) (a plT plT)) H3) (h rQ rQ)) (h plU plU))
abbrev Ko:=B 26 plV plV
abbrev rgH:=I 52 (I 32 (J 31 (I 15 (J 8 (I 5 (e (I 3 rgD (N (b (h pjZ Ab) JL))) (N JO)) (N (U (c (b (h (D 5 pj1 (B 5 qJ (o (E 5 aM (H 4 rC pj3)) aV))) (a Aa (a lW lW))) (a pj4 (h (g bF pj5) pj6))) JO)))) (N (U (F 4 pkC pkC)))) (N (L 6 (B 1 (x pkG pkG) (F 1 (b pkJ pkJ) (o (c (h (p dA (c bZ bZ)) (a Ah (g rgG pkK))) (g iT Ai)) (W Aj pkL)))) (s pkQ pkQ)))) (N (U (V (L 15 (L 8 pkY pkY) (L 5 (D 5 pk4 pk4) (a (a (q (q (f Aq (f eD pk5)) (r pk7 pk7)) (r pk8 pk8)) Ke) (a Ke Ke)))))))) (N (V (U (B 16 Kg Kg))))) (N (U (V (U Ko))))
abbrev plW:=F 16 Av Kg
lemma Aw:Aug 1 2 12 0 6 9 0:=matrix_leaf (by decide)
abbrev l3:=c Aw eL
abbrev plX:=b rN l3
lemma plY:Aug 1 2 11 0 18 2 0:=matrix_leaf (by decide)
abbrev Kp:=b gP (c plY plY)
abbrev plZ:=k pfK (t eN eN)
lemma dH:Aug 1 9 21 0 99 10 0:=matrix_leaf (by decide)
abbrev Ax:=a dH dH
abbrev rR:=a dH Ax
abbrev pl0:=a Ax Ax
abbrev pl1:=g (a (l plX (n Kp plZ)) rR) (c dH (a pl0 pl0))
abbrev pl2:=a bO bO
abbrev pl3:=W pl2 iM
abbrev Ay:=p a4 iL
lemma Kq:Aug 1 4 6 0 16 2 0:=matrix_leaf (by decide)
lemma pl4:Aug 1 4 6 1 15 0 0:=matrix_leaf (by decide)
abbrev pl5:=B 2 Kq (B 1 pl4 pl4)
abbrev g8:=a qZ qZ
abbrev pl6:=c g8 g8
abbrev pl7:=c pl6 pl6
lemma Az:Aug 1 9 9 0 36 0 5:=matrix_leaf (by decide)
abbrev Kr:=a Az Az
abbrev pl8:=a Az Kr
lemma eO:Aug 1 6 9 0 27 0 3:=matrix_leaf (by decide)
abbrev g9:=b JW bA
abbrev AA:=d g9 g9
abbrev iX:=d g9 AA
abbrev pl9:=a iX iX
abbrev rS:=g eI (c cU cU)
abbrev rT:=a eO eO
abbrev l4:=a eO rT
abbrev AB:=g eO (c l4 l4)
abbrev pmA:=W rS AB
abbrev pmB:=a (f Ar Ar) z6
lemma rU:Aug 1 20 21 0 200 11 0:=matrix_leaf (by decide)
abbrev pmC:=d (T 1 bC lT) pd3
abbrev pmD:=r pmC pmC
abbrev pmE:=B 4 rU (q pmD pmD)
abbrev Ks:=a rU rU
abbrev Kt:=a pmE (a Ks Ks)
lemma rgI:Aug 1 10 21 0 70 14 0:=matrix_leaf (by decide)
abbrev AC:=T 2 e8 k5
abbrev pmF:=b AC aI
abbrev pmG:=k bC pmF
abbrev Ku:=G 3 aD rA
abbrev Kv:=G 3 aD Ku
abbrev aN:=b aH aH
abbrev pmH:=b Kv aN
abbrev AD:=s rM pmH
abbrev rV:=b eA aH
abbrev pmI:=k rV plQ
lemma l5:Aug 1 3 5 0 5 0 2:=matrix_leaf (by decide)
abbrev iY:=a l5 l5
abbrev hA:=c l5 iY
abbrev pmJ:=S 0 hA hA
abbrev AE:=Z 6 0 0 (U (V (U eB))) dX
lemma AF:Aug 1 7 21 0 70 11 0:=matrix_leaf (by decide)
abbrev Kw:=a AF AF
abbrev AG:=a AF (a Kw Kw)
abbrev rW:=c AG AG
abbrev AH:=d rW rW
abbrev Kx:=h (d (B 7 (g yA (d pS (d pS pS))) (B 7 rgI (q (s (z plK pmG) AD) (g pmI (b pmJ (b AE dB)))))) rW) AH
abbrev pmK:=B 7 (F 4 Kt Kt) Kx
lemma pmL:Aug 1 40 42 0 920 19 0:=matrix_leaf (by decide)
lemma pmM:Aug 1 21 80 0 880 0 10:=matrix_leaf (by decide)
abbrev pmN:=a pmM pmM
abbrev AI:=a pmN pmN
abbrev pmO:=a AI AI
abbrev pmP:=A 51 (A 40 plW plW) (A 4 (F 30 (C 8 (D 4 (k pl1 (c (k (u pl3 pl3) (B 2 J6 (F 2 (a Ay Ay) (p pl5 pl7)))) (p (c pl8 (W eO (c pl9 pl9))) (u pmA pmA)))) (D 2 pmB pmB)) (B 4 rO rO)) (F 15 pmK pmK)) (a (a (F 4 (a pmL pmL) (x peU (k p3 p3))) (d AI AI)) (d pmO pmO)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
lemma rgJ:M 1 21 48 0 480 0 9 1 0 0 52:=P rfl
lemma AJ:Aug 1 21 48 0 480 0 11:=matrix_leaf (by decide)
abbrev bG:=Y 3 0 0 dU (U aF)
abbrev Ky:=p aF (h bG bG)
abbrev b6:=T 0 aI aI
abbrev dI:=b gM bQ
abbrev Kz:=d dU bG
abbrev pmQ:=b Kz Kz
lemma pmR:Aug 1 10 12 0 84 0 3:=matrix_leaf (by decide)
abbrev KA:=h a0 a0
abbrev pmS:=h (v (h Ky Ky) (d (l b6 dI) pmQ)) (h (a pmR pmR) KA)
abbrev pmT:=j pmS pmS
abbrev rX:=a aJ aJ
lemma rgK:Aug 1 6 7 0 0 7 0:=matrix_leaf (by decide)
lemma rgL:Aug 1 6 7 0 0 0 6:=matrix_leaf (by decide)
abbrev pmU:=a rgK rgL
abbrev eP:=p aS b4
abbrev dZ:=p aS eP
abbrev rY:=a gY gY
abbrev KB:=c rY rY
abbrev pmV:=u (p c4 (u rX rX)) (a (o aF pmU) (g dZ KB))
lemma AK:Aug 1 4 12 0 24 0 2:=matrix_leaf (by decide)
abbrev l6:=a rJ AK
abbrev rZ:=g Aw b6
abbrev KC:=a yD yD
abbrev pmW:=v (u pmV pmV) (a (l (g Aw l6) (d dI rZ)) (u KC KC))
abbrev pmX:=v pmW pmW
abbrev r0:=c b0 gI
lemma pmY:Aug 1 2 4 0 6 1 0:=matrix_leaf (by decide)
abbrev d0:=u fH (c pmY pmY)
abbrev pmZ:=h d0 d0
abbrev pm0:=p r0 pmZ
abbrev fO:=E 1 qE cE
abbrev KD:=t l5 fO
abbrev KE:=F 1 KD KD
abbrev pm1:=k aV KE
abbrev pm2:=A 4 (h (B 1 JT pm0) iH) (q pm1 pm1)
abbrev KF:=a Jq zQ
abbrev pm3:=a pm2 KF
lemma KG:Aug 1 5 21 0 50 11 0:=matrix_leaf (by decide)
abbrev pm4:=a KG (a KG KG)
abbrev pm5:=c pm4 pm4
abbrev pm6:=d pm5 pm5
abbrev pm7:=h (c pm3 (a KF KF)) (a pm6 pm6)
abbrev pm8:=F 5 pm7 pm7
abbrev pm9:=d pY pY
abbrev KH:=a (B 2 gO As) pm9
abbrev pnA:=L 2 KH KH
abbrev pnB:=F 4 pnA pnA
abbrev KI:=F 8 pnB pnB
abbrev pnC:=h dA aT
abbrev KJ:=f iO pnC
abbrev pnD:=f Aq KJ
lemma pnE:Aug 1 4 21 0 44 10 0:=matrix_leaf (by decide)
abbrev pnF:=a pnE pnE
abbrev pnG:=a zQ zQ
lemma r1:Aug 1 21 21 0 210 0 11:=matrix_leaf (by decide)
abbrev AL:=a r1 r1
abbrev pnH:=a AL AL
lemma pnI:Aug 1 21 42 0 420 0 11:=matrix_leaf (by decide)
abbrev pnJ:=a pnI pnI
abbrev KK:=a Jh Jh
abbrev pnK:=a KK KK
abbrev pnL:=h pnK pnK
lemma AM:Aug 1 5 11 0 33 0 2:=matrix_leaf (by decide)
abbrev AN:=a AM (a AM AM)
abbrev pnM:=c AN AN
abbrev KL:=h Ai Ai
abbrev KM:=p a0 KL
lemma rgM:Aug 1 6 22 0 0 22 0:=matrix_leaf (by decide)
lemma rgN:Aug 1 6 22 0 0 0 6:=matrix_leaf (by decide)
abbrev pnN:=b AN AN
lemma KN:Aug 1 11 11 0 66 0 5:=matrix_leaf (by decide)
abbrev pnO:=a KN KN
abbrev pnP:=a KN pnO
abbrev pnQ:=b pnP pnP
abbrev pnR:=a zO Jg
abbrev pnS:=b pnR pnR
abbrev pnT:=c pnS pnS
lemma pnU:Aug 1 6 18 0 0 18 0:=matrix_leaf (by decide)
lemma KO:Aug 1 6 18 0 0 0 6:=matrix_leaf (by decide)
abbrev KP:=c bR bR
abbrev r2:=g bR KP
abbrev pnV:=a KO r2
abbrev pnW:=a pnU pnV
abbrev l7:=b l4 l4
abbrev pnX:=u zF zF
abbrev pnY:=b pnX pnX
abbrev pnZ:=c pnY pnY
abbrev pn0:=l (B 1 (b pgI peX) (b (o (d (g pnD (c pnF pnF)) pnG) pnH) (a pnJ pnJ))) (j (o (h (p (a Ky pnL) (c pnM pnM)) (p a0 (p iT KM))) (d (c (a rgM (a rgN (g a7 (c a7 a7)))) (c pnN pnN)) (a pnQ pnQ))) (G 3 (h (c pnT pnT) (c pnW (c l7 l7))) (h pkO (h (c pnZ pnZ) KL))))
abbrev AO:=B 7 pn0 pn0
abbrev pn1:=B 14 AO AO
abbrev KQ:=A 14 AO AO
abbrev pn2:=B 28 KQ KQ
lemma KR:Aug 1 10 21 0 120 9 0:=matrix_leaf (by decide)
abbrev KS:=a KR KR
abbrev KT:=g c2 JS
abbrev pn3:=f KT JU
lemma rgO:Aug 1 5 9 0 0 0 5:=matrix_leaf (by decide)
lemma rgP:Aug 1 5 9 0 0 9 0:=matrix_leaf (by decide)
abbrev KU:=a rgO rgP
abbrev pn4:=b (b KU gQ) yP
lemma pn5:Aug 1 5 18 0 36 0 3:=matrix_leaf (by decide)
abbrev pn6:=a pn5 pn5
abbrev pn7:=a pn6 pn6
lemma l8:Aug 1 5 9 0 18 0 3:=matrix_leaf (by decide)
abbrev pn8:=a l8 l8
abbrev KV:=a pn8 pn8
lemma pn9:Aug 1 6 10 0 18 7 0:=matrix_leaf (by decide)
abbrev AP:=a bF bF
abbrev poA:=d peZ AP
abbrev r3:=o fN x9
abbrev AQ:=b bS bS
abbrev poB:=b (o r3 I4) (g cZ AQ)
lemma KW:Aug 1 21 40 0 400 0 11:=matrix_leaf (by decide)
abbrev poC:=a KW KW
abbrev poD:=a poC poC
lemma KX:Aug 1 6 21 0 66 10 0:=matrix_leaf (by decide)
abbrev poE:=a KX KX
abbrev poF:=d (b (b cE a5) dT) poE
lemma poG:Aug 1 10 42 0 220 20 0:=matrix_leaf (by decide)
lemma poH:Aug 1 21 42 0 462 20 0:=matrix_leaf (by decide)
lemma poI:Aug 1 41 42 0 902 20 0:=matrix_leaf (by decide)
abbrev poJ:=d zU zU
abbrev poK:=h poJ poJ
abbrev poL:=k (C 8 (k (m zN zN) (a (F 2 JC (q KS (r pn3 pn3))) rQ)) (k (l (m (d pn4 pn4) (j (d pn7 pn7) (G 3 (h KV KV) (h (m pn9 (m pn9 poA)) pnL)))) Jp) (a (F 2 Jy (q q2 (r poB poB))) poD))) (a (h (d (d (f poF poF) (a poG poG)) (a poH poH)) (a poI poI)) (a poK poK))
abbrev poM:=A 36 KQ (B 18 poL poL)
abbrev poN:=B 64 poM poM
lemma rgQ:M 1 4 24 0 24 0 1 1 0 0 100:=P rfl
abbrev bT:=c Ka cG
abbrev fP:=h bT bT
abbrev l9:=b fP fP
lemma rgR:M 1 4 12 0 12 0 1 1 0 0 124:=P rfl
lemma rgS:M 1 4 6 0 6 0 1 1 0 0 136:=P rfl
lemma rgT:M 1 4 3 0 3 0 1 1 0 0 142:=P rfl
lemma rgU:M 4 4 1 0 1 0 10 1 0 0 145:=R rfl
lemma rgV:M 4 4 1 0 1 0 10 1 0 0 146:=R rfl
lemma rgW:M 4 4 1 0 1 0 10 1 0 0 147:=R rfl
lemma rgX:M 4 4 1 0 1 0 10 1 0 0 148:=R rfl
lemma rgY:M 4 4 1 0 1 0 10 1 0 0 149:=R rfl
lemma rgZ:M 4 4 1 0 1 0 10 1 0 0 150:=R rfl
lemma rg0:M 4 4 1 0 0 1 10 1 0 0 151:=R rfl
lemma rg1:M 1 4 25 0 25 0 1 1 0 0 152:=P rfl
lemma KY:Aug 1 4 25 0 25 0 3:=matrix_leaf (by decide)
lemma rg2:M 1 4 13 0 13 0 1 1 0 0 177:=P rfl
lemma KZ:Aug 1 4 13 0 13 0 3:=matrix_leaf (by decide)
lemma rg3:M 1 4 6 0 6 0 1 1 0 0 190:=P rfl
lemma rg4:M 1 4 3 0 3 0 1 1 0 0 196:=P rfl
lemma rg5:M 1 4 2 0 2 0 1 1 0 0 199:=P rfl
lemma rg6:M 4 4 1 0 1 0 10 1 0 0 201:=R rfl
lemma rg7:M 4 4 1 0 1 0 10 1 0 0 202:=R rfl
lemma rg8:M 4 4 1 0 1 0 10 1 0 0 203:=R rfl
lemma rg9:M 4 4 1 0 1 0 10 1 0 0 204:=R rfl
lemma rhA:M 4 4 1 0 1 0 10 1 0 0 205:=R rfl
lemma rhB:M 4 4 1 0 0 1 10 1 0 0 206:=R rfl
abbrev AR:=b aZ bR
lemma K0:Aug 1 6 28 0 84 0 3:=matrix_leaf (by decide)
lemma poO:Aug 1 6 56 0 168 0 3:=matrix_leaf (by decide)
abbrev poP:=b (b (d AR AR) (a K0 K0)) (a poO poO)
abbrev dJ:=o c3 KA
abbrev K1:=p bN dJ
abbrev poQ:=o c3 K1
lemma rhC:Aug 1 2 30 0 0 30 0:=matrix_leaf (by decide)
lemma rhD:Aug 1 2 30 0 0 0 2:=matrix_leaf (by decide)
abbrev aA:=o aD aN
abbrev a1:=b aA aA
abbrev d1:=o aD a1
abbrev K2:=g rhD d1
abbrev AS:=g rhC K2
lemma poR:Aug 1 6 30 0 90 0 3:=matrix_leaf (by decide)
abbrev AT:=d AS (a poR poR)
abbrev poS:=b (b poQ AT) (b AT AT)
abbrev K3:=c bF aB
abbrev K4:=j K3 Iv
lemma K5:Aug 1 14 21 0 140 11 0:=matrix_leaf (by decide)
lemma K6:Aug 1 21 29 0 290 0 11:=matrix_leaf (by decide)
lemma AU:Aug 1 3 21 0 33 10 0:=matrix_leaf (by decide)
lemma K7:Aug 1 9 21 0 90 11 0:=matrix_leaf (by decide)
lemma K8:Aug 1 6 21 0 60 11 0:=matrix_leaf (by decide)
abbrev bH:=g bE g9
lemma rhE:Aug 1 3 12 0 24 0 1:=matrix_leaf (by decide)
lemma r4:Aug 1 3 12 0 24 4 0:=matrix_leaf (by decide)
abbrev K9:=a rhE r4
lemma AV:Aug 1 21 27 0 270 0 11:=matrix_leaf (by decide)
abbrev La:=a AV AV
lemma poT:Aug 1 3 9 0 6 7 0:=matrix_leaf (by decide)
lemma AW:Aug 1 3 9 0 15 4 0:=matrix_leaf (by decide)
lemma Lb:Aug 1 3 7 0 14 0 1:=matrix_leaf (by decide)
abbrev r5:=a Lb Lb
abbrev Lc:=c AW (o bP r5)
abbrev r6:=b b2 b2
abbrev Ld:=c r6 r6
lemma poU:Aug 1 10 14 0 56 0 6:=matrix_leaf (by decide)
abbrev poV:=h (a poU poU) dJ
abbrev Le:=g (b (c poT Lc) Ld) (a poV poV)
lemma poW:Aug 1 5 30 0 60 0 3:=matrix_leaf (by decide)
abbrev Lf:=d (a poW poW) AS
lemma poX:Aug 1 11 30 0 150 0 6:=matrix_leaf (by decide)
abbrev poY:=a poX poX
abbrev AX:=d Lf poY
abbrev Lg:=a AX AX
abbrev poZ:=b AX AX
abbrev Lh:=a poZ poZ
abbrev rhF:=I 9 (y (y (i (i (e rgQ (N (b l9 l9))) (i (e rgR (N l9)) (i (e rgS (N fP)) (i (e rgT (N (V bT))) (i rgU (i rgV (i rgW (i rgX (i rgY (i rgZ rg0)))))))))) (i (e rg1 (N (a KY (a KY KY)))) (i (e rg2 (N (a KZ (a KZ KZ)))) (i (e rg3 (N fP)) (i (e rg4 (N (V bT))) (i (e rg5 (N (V (U cG)))) (i rg6 (i rg7 (i rg8 (i rg9 (i rhA rhB))))))))))) (N (a poP poP))) (N (a poS poS))) (N (a (A 6 (b (h (d K4 (a AF Kw)) (a K5 (a K5 K5))) (a K6 (a K6 K6))) (b (v (d (n AU K4) (a K7 (a K7 K7))) (l (a K8 (a K8 K8)) (l (c AU (a AU AU)) (n (b bH K9) K4)))) (a AV La))) (b (o Le Lg) Lh)))
abbrev AY:=d cL cL
abbrev mA:=d bL AY
abbrev Li:=g gJ mA
abbrev po0:=d bL Li
abbrev Lj:=o bL (h mA mA)
lemma AZ:Aug 1 7 21 0 77 10 0:=matrix_leaf (by decide)
abbrev Lk:=a AZ AZ
abbrev Ll:=a AZ Lk
lemma Lm:Aug 1 21 29 0 319 0 10:=matrix_leaf (by decide)
abbrev mB:=c bH fL
lemma r7:Aug 1 3 12 0 21 5 0:=matrix_leaf (by decide)
abbrev Ln:=c r7 (a r7 r7)
lemma Lo:Aug 1 21 27 0 297 0 10:=matrix_leaf (by decide)
abbrev A0:=o gO (o bM (h yL yK))
abbrev po1:=a A0 (a A0 A0)
lemma rhG:Aug 1 14 54 0 0 54 0:=matrix_leaf (by decide)
lemma rhH:Aug 1 14 54 0 0 0 14:=matrix_leaf (by decide)
abbrev Lp:=b aN aN
abbrev aE:=o aD Lp
abbrev fQ:=b aE a1
abbrev Lq:=c fQ fQ
abbrev Lr:=g fQ Lq
lemma po2:Aug 1 7 27 0 0 27 0:=matrix_leaf (by decide)
lemma rhI:Aug 1 7 27 0 0 0 7:=matrix_leaf (by decide)
abbrev po3:=a rhI po2
abbrev po4:=a po2 (a po3 po3)
abbrev po5:=b po4 po4
lemma r8:Aug 1 11 27 0 135 0 6:=matrix_leaf (by decide)
abbrev Ls:=a r8 r8
abbrev r9:=a r8 Ls
abbrev po6:=a r9 r9
abbrev po7:=a r8 po6
abbrev po8:=b po7 po7
abbrev po9:=d kY kY
lemma Lt:Aug 1 14 42 0 238 25 0:=matrix_leaf (by decide)
abbrev hB:=b lU bQ
abbrev Lu:=f pgD (f cN hB)
abbrev mC:=T 1 bC eN
abbrev ppA:=r mC mC
lemma ppB:Aug 1 7 42 0 189 15 0:=matrix_leaf (by decide)
abbrev ppC:=F 7 po9 (C 7 kY (B 7 Lt (B 7 Lt (B 7 Lt (d (x Lu (k ppA ppA)) (a ppB ppB))))))
abbrev iZ:=b k0 k0
lemma ppD:Aug 1 4 42 0 108 15 0:=matrix_leaf (by decide)
lemma ppE:Aug 1 2 42 0 54 15 0:=matrix_leaf (by decide)
lemma rhJ:Aug 1 2 42 0 30 27 0:=matrix_leaf (by decide)
abbrev Lv:=b cB fC
abbrev ppF:=j aB p4
abbrev ppG:=c (a (d (n Lv ppF) (g Kp plX)) pX) pY
abbrev ppH:=C 6 (s iZ (a (m yB (l (a ppD ppD) (n (c ppE ppE) (n rhJ Lu)))) pT)) (j ppG ppG)
abbrev ppI:=F 9 ppH ppH
abbrev ppJ:=A 18 (B 7 ppC ppC) ppI
abbrev Lw:=B 32 ppJ ppJ
abbrev fR:=b yE dV
lemma ppK:Aug 1 2 13 0 20 3 0:=matrix_leaf (by decide)
abbrev ppL:=c ppK ppK
abbrev sA:=b fR ppL
abbrev ppM:=c gK fH
abbrev Lx:=g sA (b K9 (b ppM bH))
abbrev dK:=S 0 pgC aI
abbrev i0:=b fN a6
abbrev cV:=T 1 aI i0
abbrev sB:=b aH aP
abbrev Ly:=j aP Ku
abbrev Lz:=l (f dK cV) (j sB Ly)
abbrev ppN:=g sA (g sA (g sA Lx))
lemma LA:Aug 1 25 42 0 525 21 0:=matrix_leaf (by decide)
abbrev LB:=a LA LA
abbrev A1:=a LA (a LB LB)
abbrev LC:=a A1 A1
abbrev LD:=a LC LC
abbrev ppO:=c (a (a (a (F 10 (d (C 5 Lx Lz) ppN) (d (C 5 Lz Lz) ppN)) LB) A1) LC) LD
abbrev LF:=a Kh plH
lemma ppP:Aug 1 10 42 0 150 27 0:=matrix_leaf (by decide)
abbrev ppQ:=r qF qF
abbrev LG:=E 4 yV (k ppQ ppQ)
abbrev LH:=p a4 gQ
abbrev LI:=d LH LH
abbrev ppR:=b (F 5 iE LG) LI
abbrev ppS:=C 15 (a LF LF) (B 5 (B 10 ppP (A 5 ppR ppR)) (B 5 ppP plN))
abbrev ppT:=d plZ (c Kp Lv)
lemma fS:Aug 1 15 42 0 315 21 0:=matrix_leaf (by decide)
abbrev sC:=a fS fS
abbrev LJ:=a sC sC
abbrev LK:=a fS LJ
abbrev ppU:=f cB qI
abbrev ppV:=p b9 aB
abbrev ppW:=f cN ppV
lemma ppX:Aug 1 5 42 0 155 11 0:=matrix_leaf (by decide)
abbrev ppY:=D 5 iZ (a (B 5 yB (d (l (f ppU ppU) (f (k rV q3) ppW)) (a ppX ppX))) pT)
abbrev LL:=D 5 ppY ppY
abbrev sD:=a q8 z5
abbrev ppZ:=t mC mC
abbrev mD:=b fE aP
lemma pp0:Aug 1 3 42 0 105 7 0:=matrix_leaf (by decide)
abbrev pp1:=B 7 (d sD sD) (a (l (k ppZ ppZ) (d (f (k aB q3) (f aB mD)) (a pp0 pp0))) Hy)
lemma LM:Aug 1 7 42 0 147 21 0:=matrix_leaf (by decide)
abbrev pp2:=a LM LM
abbrev mE:=a LM (a pp2 pp2)
abbrev pp3:=c pp1 (c mE mE)
abbrev LN:=D 7 pp3 pp3
abbrev LO:=D 24 (D 9 (B 15 ppS ppS) (c (a (a (C 6 (n Au (n Au Kl)) (j ppT ppT)) sC) LK) (a LK LK))) (D 14 LL LN)
abbrev sE:=a rU Ks
abbrev A2:=B 4 sE pmE
abbrev pp4:=B 7 (F 4 A2 A2) Kx
abbrev A3:=f q4 pjB
lemma pp5:Aug 1 2 21 0 24 9 0:=matrix_leaf (by decide)
lemma rhK:Aug 1 5 10 0 20 0 3:=matrix_leaf (by decide)
abbrev sF:=a Kq Kq
lemma mF:Aug 1 3 6 0 3 5 0:=matrix_leaf (by decide)
abbrev pp6:=Z 12 0 0 (U (V (U g2))) (V (U lY))
abbrev pp7:=f (h lN lN) (p (c fE lO) (h pp6 pp6))
abbrev pp8:=q (l J4 (j (a rhK (h lI lI)) (G 3 lN (s sF (s mF (m mF cT)))))) (r pp7 pp7)
abbrev sG:=d k0 k0
abbrev pp9:=a JB JC
abbrev LP:=O 1 pR fM
abbrev pqA:=b Kd iC
lemma pqB:Aug 1 10 10 0 70 0 3:=matrix_leaf (by decide)
abbrev pqC:=a pqB pqB
abbrev pqD:=a (B 5 KW (F 2 (d (G 2 (d (Z 2 1 0 LP (V c8)) (b c8 c8)) (r pqA pqA)) (o pqC cD)) As)) poD
lemma sH:Aug 1 2 21 0 12 15 0:=matrix_leaf (by decide)
abbrev pqE:=k qC (r eN eN)
abbrev pqF:=g sH (g sH Lv)
lemma pqG:Aug 1 5 8 0 32 0 1:=matrix_leaf (by decide)
abbrev A4:=f KT (o r3 (a pqG pqG))
abbrev pqH:=r A4 A4
abbrev pqI:=a Lk Lk
abbrev mG:=a AZ pqI
abbrev A5:=c mG mG
abbrev pqJ:=c (a pm2 pnG) A5
abbrev pqK:=L 10 (a (a (B 5 rU (q (d (n sH pqE) (g sH pqF)) pqH)) sE) (d A5 A5)) (D 5 pqJ pqJ)
abbrev pqL:=L 15 pqK pqK
abbrev LQ:=L 30 pqL pqL
abbrev LR:=B 64 Lw Lw
abbrev pqM:=a fS sC
abbrev LS:=a pqM pqM
abbrev LU:=a fS (a LS LS)
lemma pqN:Aug 1 7 42 0 203 13 0:=matrix_leaf (by decide)
abbrev pqO:=o IQ c8
lemma pqP:Aug 1 5 8 0 25 3 0:=matrix_leaf (by decide)
abbrev pqQ:=a pqP pqP
lemma i1:Aug 1 2 8 0 6 5 0:=matrix_leaf (by decide)
abbrev mH:=g gK aT
abbrev pqR:=g i1 (h mH mH)
abbrev fT:=g bK aI
abbrev A6:=g cQ fT
abbrev pqS:=F 1 A6 A6
abbrev pqT:=k (h pqO pqQ) (F 2 pqR pqS)
lemma LV:Aug 1 3 21 0 9 18 0:=matrix_leaf (by decide)
abbrev pqU:=b AD (a LV (b rV aQ))
lemma rhL:Aug 1 2 42 0 42 21 0:=matrix_leaf (by decide)
lemma pqV:Aug 1 2 42 1 41 0 0:=matrix_leaf (by decide)
abbrev LW:=z rhL (t pqV pqV)
abbrev A7:=D 2 LW LW
abbrev LX:=m q8 Kl
abbrev pqW:=d mE mE
abbrev pqX:=p aO aD
abbrev sI:=Z 3 0 0 (V qB) (V (U pqX))
abbrev pqY:=h sI sI
abbrev pqZ:=a Ap Ap
abbrev pq0:=c pqZ pqZ
lemma pq1:Aug 1 4 7 0 21 0 1:=matrix_leaf (by decide)
abbrev i2:=a pq1 pq1
abbrev i3:=d dF dF
abbrev pq2:=h i3 i3
abbrev pq3:=o dF pq2
abbrev sJ:=p a8 pq3
abbrev pq4:=u sI pi1
abbrev LY:=c q1 q1
lemma LZ:Aug 1 4 9 0 27 0 1:=matrix_leaf (by decide)
abbrev A8:=a LZ LZ
lemma L0:Aug 1 13 13 0 91 0 6:=matrix_leaf (by decide)
abbrev L1:=a L0 L0
abbrev pq5:=h (h (W (B 1 Ap (p r0 pqY)) (d pq0 pq0)) (a (d (b d0 i2) sJ) pnO)) (h (o (u pq4 pq4) (c LY LY)) (a (d (b d0 A8) (p bE (h iX iX))) L1))
lemma pq6:Aug 1 6 21 0 72 9 0:=matrix_leaf (by decide)
abbrev pq7:=a pq6 pq6
abbrev pq8:=d A3 (b cL pq7)
lemma pq9:Aug 1 16 21 0 192 9 0:=matrix_leaf (by decide)
lemma rhM:Aug 1 5 10 0 20 6 0:=matrix_leaf (by decide)
lemma rhN:Aug 1 3 11 1 20 0 0:=matrix_leaf (by decide)
abbrev prA:=d mG mG
abbrev L2:=B 1 (d pq8 (b yJ (a pq9 pq9))) (d (g (b (f (a rhM iE) (g rhN pd1)) (c H0 pS)) (b mG mG)) (b prA prA))
abbrev prB:=d AA AA
abbrev A9:=W bE prB
lemma eQ:Aug 1 6 6 0 18 0 3:=matrix_leaf (by decide)
abbrev sK:=Z 1 0 0 (U (V lC)) fH
abbrev prC:=p Hv bY
abbrev L3:=a eQ (h sK prC)
abbrev L4:=d dB dB
abbrev prD:=X 0 0 0 L4 (V L4)
abbrev prE:=g (h L3 L3) (u prD prD)
lemma L5:Aug 1 19 21 0 190 11 0:=matrix_leaf (by decide)
abbrev L6:=a L5 L5
abbrev prF:=a L5 L6
abbrev prG:=a prF prF
lemma prH:Aug 1 12 21 0 132 10 0:=matrix_leaf (by decide)
abbrev prI:=O 2 (W (u (a Az (a Kr Kr)) (a pl8 (a A9 A9))) (u prE prE)) (B 2 prG (a (d (d pmG z0) (a prH prH)) (a L6 L6)))
abbrev prJ:=D 2 prI prI
abbrev prK:=Z 3 0 0 (V (U aG)) (U (V (U aG)))
abbrev mI:=p d9 prK
abbrev sL:=g q9 mI
abbrev prL:=a q9 q9
abbrev prM:=c prL prL
abbrev prN:=h prM prM
abbrev L7:=c qG pf5
abbrev L8:=d L7 L7
abbrev Ba:=c pR pR
abbrev prO:=h y1 Ba
abbrev L9:=c (b (h prO prO) iW) (a Ll Ll)
abbrev prP:=W (a (v (d (o sL prN) ID) (h pf6 L8)) (g pqI L9)) (a (a HI HI) (c L9 L9))
lemma rhO:Aug 1 15 42 0 300 22 0:=matrix_leaf (by decide)
lemma prQ:Aug 1 4 42 0 96 18 0:=matrix_leaf (by decide)
lemma prR:Aug 1 8 42 0 192 18 0:=matrix_leaf (by decide)
lemma mJ:Aug 1 15 21 0 150 11 0:=matrix_leaf (by decide)
abbrev Ma:=a mJ mJ
abbrev prS:=a mJ Ma
abbrev Bb:=a mJ (a prS prS)
abbrev prT:=a Bb Bb
abbrev prU:=s (v prP prP) (c (a (m rhO (d (d pi8 (a prQ prQ)) (a prR prR))) (b Bb Bb)) (b prT prT))
abbrev prV:=B 34 (A 27 (F 21 (c LU LU) (D 21 LU (a (B 15 (C 6 (a pqN pqN) (j pqT pqT)) (B 15 fS (B 15 fS (C 8 (E 4 pqU A7) (x A7 A7))))) (a fS LS)))) (B 18 (v (d (d (s LX LX) mE) pqW) (d (d (c LX sD) mE) pqW)) ppI)) (A 18 (F 8 (D 4 (B 2 (F 1 pq5 pq5) L2) (B 2 L2 L2)) (L 4 prJ prJ)) (F 9 prU prU))
abbrev prW:=F 256 (D 82 prV prV) (D 128 LR LR)
abbrev rhP:=I 420 (I 363 (I 189 (I 64 (J 9 (e rhF (N (b (o (a Le Le) (a Lg Lg)) (a Lh Lh)))) (N (a (w (b (o po0 Lj) (b Lj Lj)) (A 6 (b (h (d AD Ll) pd5) (a Lm (a Lm Lm))) (b (h (C 6 (a KX poE) (n pmH (n rM (n rM AD)))) (d (b mB (g l3 Ln)) rR)) (a Lo (a Lo Lo))))) (b (a A0 (a po1 po1)) (c (a (a rhG (a rhH (g fQ (d Lr Lr)))) (d po5 po5)) (c po8 po8)))))) (N Lw)) (N (A 126 (L 48 ppO (B 24 Av Av)) (L 63 LO LO)))) (N (U (D 128 (A 120 (L 60 (B 25 (F 15 pp4 pp4) (B 10 (d (B 10 (d (l (r A3 A3) (n (b bL (c pp5 pp5)) (r (k pf0 peY) A3))) (b bM KS)) (A 5 pp8 pp8)) (b sG (a pp9 pp9))) (F 5 pqD pqD))) LQ) (L 60 LQ LQ)) LR)))) (N (U (V prW)))
abbrev Mb:=c LD LD
lemma prX:Aug 1 2 79 0 140 9 0:=matrix_leaf (by decide)
lemma prY:Aug 1 2 40 0 70 5 0:=matrix_leaf (by decide)
abbrev prZ:=b (b pi7 aB) cO
abbrev Bc:=k (f (b (b dZ cN) cO) (b (b yN aB) cO)) (f prZ prZ)
abbrev pr0:=n (b (c prX prX) (b (c prY prY) pe5)) Bc
lemma rhQ:Aug 1 5 15 0 60 0 1:=matrix_leaf (by decide)
lemma rhR:Aug 1 5 15 0 60 3 0:=matrix_leaf (by decide)
abbrev Mc:=a rhQ rhR
lemma rhS:Aug 1 2 24 0 6 21 0:=matrix_leaf (by decide)
lemma rhT:Aug 1 4 24 0 72 0 1:=matrix_leaf (by decide)
lemma rhU:Aug 1 4 24 0 72 6 0:=matrix_leaf (by decide)
abbrev pr1:=a rhT rhU
lemma rhV:Aug 1 5 40 0 160 0 1:=matrix_leaf (by decide)
lemma rhW:Aug 1 5 40 0 160 8 0:=matrix_leaf (by decide)
lemma rhX:Aug 1 5 80 0 320 0 1:=matrix_leaf (by decide)
lemma rhY:Aug 1 5 80 0 320 16 0:=matrix_leaf (by decide)
abbrev pr2:=l Bc Bc
abbrev Md:=n (f (f (b (S 0 cU bC) yR) (b (b iF bC) iD)) (b (b zS yR) (b iD iD))) Bc
abbrev pr3:=m (C 21 (C 6 (l pr0 pr0) (C 6 (b (b (b Mc (g rhS pr1)) (a rhV rhW)) (a rhX rhY)) pr2)) (C 11 (C 5 Md Md) (C 6 Md pr2))) (b (h Km z7) pjW)
abbrev pr4:=B 36 pr3 pr3
abbrev Me:=B 28 (C 10 LL LL) (C 14 LN LN)
abbrev pr5:=A 96 (F 48 LO Me) (F 48 Me Me)
lemma rhZ:M 1 3 10 0 10 0 0 1 0 0 207:=P rfl
lemma pr6:Aug 1 3 10 0 10 0 2:=matrix_leaf (by decide)
abbrev sM:=a pr6 pr6
lemma rh0:M 1 3 5 0 5 0 0 1 0 0 217:=P rfl
lemma rh1:M 1 3 2 0 2 0 0 1 0 0 222:=P rfl
lemma pr7:Aug 1 2 3 0 4 1 0:=matrix_leaf (by decide)
abbrev Mf:=c pr7 pr7
lemma rh2:M 3 3 1 0 1 0 4 1 0 0 224:=R rfl
lemma rh3:M 3 3 1 0 1 0 4 1 0 0 225:=R rfl
lemma rh4:M 3 3 1 0 1 0 4 1 0 0 226:=R rfl
lemma rh5:M 3 3 1 0 1 0 4 1 0 0 227:=R rfl
lemma rh6:M 3 3 1 0 1 0 4 1 0 0 228:=R rfl
lemma rh7:M 3 3 1 0 1 0 4 1 0 0 229:=R rfl
lemma rh8:M 3 3 1 0 0 1 4 1 0 0 230:=R rfl
lemma rh9:M 1 3 11 0 11 0 0 1 0 0 231:=P rfl
lemma pr8:Aug 1 3 11 0 11 0 2:=matrix_leaf (by decide)
abbrev pr9:=a pr8 pr8
lemma riA:M 1 3 6 0 6 0 0 1 0 0 242:=P rfl
lemma riB:M 1 3 3 0 3 0 0 1 0 0 248:=P rfl
abbrev d2:=a d9 d9
lemma riC:M 3 3 1 0 1 0 4 1 0 0 251:=R rfl
lemma riD:M 3 3 1 0 1 0 4 1 0 0 252:=R rfl
lemma riE:M 3 3 1 0 1 0 4 1 0 0 253:=R rfl
lemma riF:M 3 3 1 0 1 0 4 1 0 0 254:=R rfl
lemma riG:M 3 3 1 0 1 0 4 1 0 0 255:=R rfl
lemma riH:M 3 3 1 0 1 0 4 1 0 0 256:=R rfl
lemma riI:M 3 3 1 0 0 1 4 1 0 0 257:=R rfl
lemma riJ:M 1 3 10 0 10 0 0 1 0 0 258:=P rfl
lemma riK:M 1 3 5 0 5 0 0 1 0 0 268:=P rfl
lemma riL:M 1 3 3 0 3 0 0 1 0 0 273:=P rfl
lemma riM:M 3 3 1 0 1 0 4 1 0 0 276:=R rfl
lemma riN:M 3 3 1 0 1 0 4 1 0 0 277:=R rfl
lemma riO:M 3 3 1 0 1 0 4 1 0 0 278:=R rfl
lemma riP:M 3 3 1 0 1 0 4 1 0 0 279:=R rfl
lemma riQ:M 3 3 1 0 1 0 4 1 0 0 280:=R rfl
lemma riR:M 3 3 1 0 1 0 4 1 0 0 281:=R rfl
lemma riS:M 3 3 1 0 0 1 4 1 0 0 282:=R rfl
lemma riT:M 1 3 4 0 4 0 0 1 0 0 283:=P rfl
lemma Mg:Aug 1 3 4 0 4 0 2:=matrix_leaf (by decide)
lemma riU:M 1 3 2 0 2 0 0 1 0 0 287:=P rfl
lemma riV:M 3 3 1 0 1 0 4 1 0 0 289:=R rfl
lemma riW:M 3 3 1 0 1 0 4 1 0 0 290:=R rfl
lemma riX:M 3 3 1 0 1 0 4 1 0 0 291:=R rfl
lemma riY:M 3 3 1 0 1 0 4 1 0 0 292:=R rfl
lemma riZ:M 3 3 1 0 1 0 4 1 0 0 293:=R rfl
lemma ri0:M 3 3 1 0 1 0 4 1 0 0 294:=R rfl
lemma ri1:M 3 3 1 0 0 1 4 1 0 0 295:=R rfl
lemma ri2:M 1 3 5 0 5 0 0 1 0 0 296:=P rfl
lemma ri3:M 1 3 3 0 3 0 0 1 0 0 301:=P rfl
lemma ri4:M 3 3 1 0 1 0 4 1 0 0 304:=R rfl
lemma ri5:M 3 3 1 0 1 0 4 1 0 0 305:=R rfl
lemma ri6:M 3 3 1 0 1 0 4 1 0 0 306:=R rfl
lemma ri7:M 3 3 1 0 1 0 4 1 0 0 307:=R rfl
lemma ri8:M 3 3 1 0 1 0 4 1 0 0 308:=R rfl
lemma ri9:M 3 3 1 0 1 0 4 1 0 0 309:=R rfl
lemma rjA:M 3 3 1 0 0 1 4 1 0 0 310:=R rfl
lemma rjB:M 1 3 10 0 10 0 0 1 0 0 311:=P rfl
lemma rjC:M 1 3 5 0 5 0 0 1 0 0 321:=P rfl
lemma rjD:M 1 3 2 0 2 0 0 1 0 0 326:=P rfl
lemma rjE:M 3 3 1 0 1 0 4 1 0 0 328:=R rfl
lemma rjF:M 3 3 1 0 1 0 4 1 0 0 329:=R rfl
lemma rjG:M 3 3 1 0 1 0 4 1 0 0 330:=R rfl
lemma rjH:M 3 3 1 0 1 0 4 1 0 0 331:=R rfl
lemma rjI:M 3 3 1 0 1 0 4 1 0 0 332:=R rfl
lemma rjJ:M 3 3 1 0 1 0 4 1 0 0 333:=R rfl
lemma rjK:M 3 3 1 0 0 1 4 1 0 0 334:=R rfl
lemma rjL:M 1 3 11 0 11 0 0 1 0 0 335:=P rfl
lemma rjM:M 1 3 6 0 6 0 0 1 0 0 346:=P rfl
lemma rjN:M 1 3 3 0 3 0 0 1 0 0 352:=P rfl
lemma rjO:M 3 3 1 0 1 0 4 1 0 0 355:=R rfl
lemma rjP:M 3 3 1 0 1 0 4 1 0 0 356:=R rfl
lemma rjQ:M 3 3 1 0 1 0 4 1 0 0 357:=R rfl
lemma rjR:M 3 3 1 0 1 0 4 1 0 0 358:=R rfl
lemma rjS:M 3 3 1 0 1 0 4 1 0 0 359:=R rfl
lemma rjT:M 3 3 1 0 1 0 4 1 0 0 360:=R rfl
lemma rjU:M 3 3 1 0 0 1 4 1 0 0 361:=R rfl
lemma rjV:M 1 3 10 0 10 0 0 1 0 0 362:=P rfl
lemma rjW:M 1 3 5 0 5 0 0 1 0 0 372:=P rfl
lemma rjX:M 1 3 3 0 3 0 0 1 0 0 377:=P rfl
lemma rjY:M 3 3 1 0 1 0 4 1 0 0 380:=R rfl
lemma rjZ:M 3 3 1 0 1 0 4 1 0 0 381:=R rfl
lemma rj0:M 3 3 1 0 1 0 4 1 0 0 382:=R rfl
lemma rj1:M 3 3 1 0 1 0 4 1 0 0 383:=R rfl
lemma rj2:M 3 3 1 0 1 0 4 1 0 0 384:=R rfl
lemma rj3:M 3 3 1 0 1 0 4 1 0 0 385:=R rfl
lemma rj4:M 3 3 1 0 0 1 4 1 0 0 386:=R rfl
lemma rj5:M 1 3 12 0 12 0 0 1 0 0 387:=P rfl
lemma Mh:Aug 1 3 12 0 12 0 2:=matrix_leaf (by decide)
abbrev Mi:=a Mh Mh
lemma rj6:M 1 3 6 0 6 0 0 1 0 0 399:=P rfl
lemma rj7:M 1 3 3 0 3 0 0 1 0 0 405:=P rfl
lemma rj8:M 3 3 1 0 1 0 4 1 0 0 408:=R rfl
lemma rj9:M 3 3 1 0 1 0 4 1 0 0 409:=R rfl
lemma rkA:M 3 3 1 0 1 0 4 1 0 0 410:=R rfl
lemma rkB:M 3 3 1 0 1 0 4 1 0 0 411:=R rfl
lemma rkC:M 3 3 1 0 1 0 4 1 0 0 412:=R rfl
lemma rkD:M 3 3 1 0 1 0 4 1 0 0 413:=R rfl
lemma rkE:M 3 3 1 0 0 1 4 1 0 0 414:=R rfl
lemma psA:Aug 1 3 208 0 9 205 0:=matrix_leaf (by decide)
abbrev eR:=c gY rY
abbrev Bd:=g dZ eR
lemma Be:Aug 1 5 13 0 26 0 3:=matrix_leaf (by decide)
abbrev Mj:=a Be Be
abbrev Mk:=a Be Mj
abbrev Ml:=b Mk Mk
abbrev Mm:=b Ml Ml
abbrev Mn:=g psA (b (b (b (b (o lK Bd) Mk) Ml) Mm) (b Mm Mm))
abbrev psB:=d Mn Mn
abbrev rkF:=y (y (i (i (i (i (e rhZ (N sM)) (i (e rh0 (N iY)) (i (e rh1 (N (V Mf))) (i rh2 (i rh3 (i rh4 (i rh5 (i rh6 (i rh7 rh8))))))))) (i (e rh9 (N pr9)) (i (e riA (N g8)) (i (e riB (N d2)) (i riC (i riD (i riE (i riF (i riG (i riH riI)))))))))) (i (i (e riJ (N sM)) (i (e riK (N iY)) (i (e riL (N d2)) (i riM (i riN (i riO (i riP (i riQ (i riR riS))))))))) (i (i (e riT (N (a Mg Mg))) (i (e riU (N (V Mf))) (i riV (i riW (i riX (i riY (i riZ (i ri0 ri1)))))))) (i (e ri2 (N iY)) (i (e ri3 (N d2)) (i ri4 (i ri5 (i ri6 (i ri7 (i ri8 (i ri9 rjA))))))))))) (i (i (i (e rjB (N sM)) (i (e rjC (N iY)) (i (e rjD (N (V Mf))) (i rjE (i rjF (i rjG (i rjH (i rjI (i rjJ rjK))))))))) (i (e rjL (N pr9)) (i (e rjM (N g8)) (i (e rjN (N d2)) (i rjO (i rjP (i rjQ (i rjR (i rjS (i rjT rjU)))))))))) (i (i (e rjV (N sM)) (i (e rjW (N iY)) (i (e rjX (N d2)) (i rjY (i rjZ (i rj0 (i rj1 (i rj2 (i rj3 rj4))))))))) (i (e rj5 (N Mi)) (i (e rj6 (N g8)) (i (e rj7 (N d2)) (i rj8 (i rj9 (i rkA (i rkB (i rkC (i rkD rkE)))))))))))) (N Mn)) (N psB)
abbrev psC:=b IB (h Li Li)
abbrev sN:=g gJ AY
abbrev Bf:=o bL (h AY AY)
lemma rkG:Aug 1 2 21 0 21 11 0:=matrix_leaf (by decide)
abbrev sO:=l bL p6
lemma sP:Aug 1 3 8 0 15 3 0:=matrix_leaf (by decide)
abbrev Mo:=a sP sP
lemma Mp:Aug 1 8 13 0 39 0 5:=matrix_leaf (by decide)
abbrev Mq:=a Mp (a Mp Mp)
abbrev Mr:=b Mq Mq
abbrev Ms:=b Mr Mr
abbrev mK:=g eI rN
abbrev mL:=g bN Kn
abbrev psD:=b (h mK mK) mL
abbrev Bg:=a dH (a rR rR)
abbrev Bh:=c Bg Bg
abbrev psE:=a La La
abbrev Mt:=a AV (a psE psE)
abbrev psF:=B 1 gZ gZ
abbrev psG:=D 2 psF psF
abbrev Bi:=H 8 gZ (F 4 psG psG)
abbrev i4:=c fL fL
abbrev psH:=g bH i4
abbrev psI:=D 9 dH (w dH (w dH (w dH (w dH (w dH (b (F 9 mB Bi) (W fL psH)))))))
abbrev Mu:=a Ma Ma
abbrev psJ:=a mJ (a Mu Mu)
lemma psK:Aug 1 7 10 0 42 4 0:=matrix_leaf (by decide)
lemma mM:Aug 1 6 10 0 0 10 0:=matrix_leaf (by decide)
lemma Mv:Aug 1 6 10 0 0 0 6:=matrix_leaf (by decide)
abbrev psL:=a Mv lE
abbrev Bj:=a mM psL
abbrev Mw:=a (h (b qK b5) (a psK psK)) (c Bj (c iK iK))
abbrev psM:=b Mw Mw
lemma rkH:Aug 1 8 8 0 40 0 3:=matrix_leaf (by decide)
abbrev sQ:=W dV dG
abbrev psN:=a rkH (g (b bP a5) (p dV sQ))
abbrev Mx:=W (p eB fG) psN
abbrev Bk:=W bN cD
abbrev psO:=b Af Af
abbrev psP:=j KA (v a0 pkU)
abbrev psQ:=l (b psM (b Mw (p (g c2 lX) psM))) (j (p Mx (a (b Bk Bk) (a psO psO))) (a psP po6))
abbrev psR:=j psQ psQ
lemma My:Aug 1 3 5 0 10 0 1:=matrix_leaf (by decide)
abbrev Bl:=a My My
abbrev psS:=b fO Bl
abbrev psT:=c AP AP
abbrev psU:=d psT psT
abbrev psV:=h (c psS AP) psU
abbrev Bm:=c aJ rX
abbrev Mz:=u Bm JZ
abbrev psW:=h Mz Mz
abbrev psX:=c lZ lZ
abbrev psY:=g g7 psX
lemma MA:Aug 1 9 9 0 0 0 9:=matrix_leaf (by decide)
lemma fU:Aug 1 3 7 0 9 4 0:=matrix_leaf (by decide)
abbrev mN:=c fU b4
abbrev psZ:=g fU (g fU mN)
lemma MB:Aug 1 7 9 0 36 0 3:=matrix_leaf (by decide)
abbrev MC:=a MB MB
abbrev i5:=a MB MC
lemma ps0:Aug 1 6 14 0 0 14 0:=matrix_leaf (by decide)
lemma ps1:Aug 1 6 14 0 0 0 6:=matrix_leaf (by decide)
abbrev mO:=c aA aA
abbrev dL:=g aA mO
abbrev ps2:=b (a psV psW) (c (o psY (a MA (X 0 0 0 (V MA) MA))) (c (o psZ i5) (c ps0 (a ps1 (a ps0 (a ps1 dL))))))
lemma rkI:Aug 1 11 52 0 312 0 5:=matrix_leaf (by decide)
lemma ps3:Aug 1 5 26 0 104 0 1:=matrix_leaf (by decide)
lemma ps4:Aug 1 5 13 0 52 0 1:=matrix_leaf (by decide)
abbrev ps5:=a ps4 ps4
lemma rkJ:Aug 1 2 13 0 10 8 0:=matrix_leaf (by decide)
lemma Bn:Aug 1 4 6 0 12 0 2:=matrix_leaf (by decide)
abbrev Bo:=a g4 Bn
abbrev sR:=b lU aC
abbrev d3:=p b9 aZ
abbrev ps6:=b d3 eP
abbrev d4:=b bZ aC
abbrev Bp:=b d4 d4
abbrev ps7:=b aE Bp
abbrev ps8:=b HA HA
abbrev ps9:=b ps8 ps8
abbrev ptA:=l (f ps2 ps2) (a (m rkI (l (b (a ps3 ps3) (b ps5 (g rkJ (b Bo cF)))) (d (f (f sR sR) (f aN ps6)) ps7))) (a ps9 ps9))
abbrev ptB:=A 5 ptA ptA
lemma ptC:Aug 1 6 42 0 126 21 0:=matrix_leaf (by decide)
abbrev ptD:=a ptC ptC
abbrev ptE:=a ptD ptD
lemma ptF:Aug 1 3 42 0 63 21 0:=matrix_leaf (by decide)
abbrev ptG:=a ptF ptF
abbrev ptH:=c ptG ptG
abbrev ptI:=d aB qD
abbrev i6:=S 0 eJ fH
abbrev MD:=r i6 i6
abbrev ptJ:=h iI bG
abbrev ptK:=d i6 (o plD bY)
lemma ptL:Aug 1 8 42 0 168 21 0:=matrix_leaf (by decide)
abbrev ME:=d (D 7 (c ptE ptE) (B 7 (d ptH ptH) (a (A 7 (b ptI ptI) (k (v MD ptJ) (F 1 ptK ptK))) (a ptL ptL)))) (a HD HD)
lemma ptM:Aug 1 26 42 0 546 21 0:=matrix_leaf (by decide)
abbrev ptN:=a ptM ptM
abbrev ptO:=a ptN ptN
abbrev MF:=h ME (a ptO ptO)
abbrev ptP:=A 14 (A 7 (F 7 ME ME) MF) (A 7 MF MF)
abbrev rkK:=I 70 (J 32 (I 21 (I 11 rkF (N (a (A 4 (A 7 psC (b (F 7 sN (C 7 cL (E 6 k7 pe0))) Bf)) (A 4 psC (b (F 4 sN (x cL (l (c k7 rkG) sO))) Bf))) (d (g psA (b (b (b (b (o (c Mo Mo) (g dZ (d eR eR))) Mq) Mr) Ms) (b Ms Ms))) psB)))) (N (A 21 (b (b (h (c psD Bg) Bh) Mt) (b Mt Mt)) (A 21 (b (h (c (a dH psD) Bg) Bh) (h Bh Bh)) (A 12 (h (E 9 Ax psI) psJ) (v (E 9 rR psI) pl1)))))) (N (B 20 (A 6 psR psR) (A 10 ptB ptB)))) (N (B 35 ptP ptP))
abbrev MG:=g cQ b2
abbrev Bq:=f iO MG
abbrev ptQ:=f Aq Bq
abbrev ptR:=f b1 fM
abbrev ptS:=b ptR K9
abbrev hC:=h Ba Ba
abbrev ptT:=f Kc (o fM hC)
abbrev Br:=d pX pX
abbrev ptU:=a (q (q ptQ (r ptS ptS)) (r ptT ptT)) Br
abbrev ptV:=L 5 KH (a ptU pm9)
abbrev Bs:=F 7 ptV ptV
lemma mP:Aug 1 13 21 0 130 11 0:=matrix_leaf (by decide)
abbrev MH:=a mP mP
abbrev Bt:=a mP MH
abbrev MI:=a Bt Bt
lemma mQ:Aug 1 13 42 0 260 22 0:=matrix_leaf (by decide)
abbrev ptW:=j (c K3 K3) piM
lemma rkL:Aug 1 3 42 0 60 22 0:=matrix_leaf (by decide)
abbrev MJ:=b rA b4
lemma rkM:Aug 1 4 42 0 80 22 0:=matrix_leaf (by decide)
abbrev i7:=a Bn Bn
abbrev Bu:=a AK AK
abbrev ptX:=b (o (F 1 fN fN) i7) Bu
abbrev ptY:=B 13 (b Bt Bt) (B 13 mQ (B 13 mQ (B 13 mQ (B 13 mQ (B 13 mQ (B 13 mQ (C 7 (j ptW ptW) (E 4 (s rkL (j cO (j aB MJ))) (B 4 rkM (k ptX ptX))))))))))
abbrev mR:=a mP (a MH MH)
abbrev sS:=a mR mR
abbrev ptZ:=a mP sS
abbrev pt0:=u ptZ ptZ
abbrev pt1:=h pt0 pt0
abbrev MK:=d iZ iZ
abbrev pt2:=B 4 MK rO
abbrev ML:=B 8 (d (D 13 (b MI MI) ptY) pt1) (x pt2 pt2)
abbrev MM:=L 21 ML ML
abbrev pt3:=A 42 MM MM
abbrev MN:=A 84 (A 42 (L 21 (D 14 Bs Bs) ML) MM) pt3
lemma pt4:Aug 1 10 10 0 30 0 7:=matrix_leaf (by decide)
abbrev pt5:=o (a pt4 pt4) cD
abbrev pt6:=d cB cB
abbrev pt7:=h J7 k1
abbrev pt8:=a JY JY
abbrev pt9:=B 5 pt5 (a (b (C 5 pt6 pt7) pt8) pt5)
lemma Bv:Aug 1 10 42 0 170 25 0:=matrix_leaf (by decide)
lemma puA:Aug 1 5 42 0 135 15 0:=matrix_leaf (by decide)
abbrev puB:=c J5 J5
abbrev puC:=d puB puB
abbrev puD:=a puC puC
abbrev MO:=a zT Jy
abbrev puE:=a MO MO
abbrev puF:=a puE puE
abbrev MP:=h iW iW
lemma rkN:Aug 1 2 21 0 16 13 0:=matrix_leaf (by decide)
abbrev puG:=E 1 rkN Iz
abbrev MQ:=g cQ eK
abbrev puH:=f J2 MQ
abbrev puI:=f KT puH
lemma puJ:Aug 1 8 42 0 160 22 0:=matrix_leaf (by decide)
abbrev puK:=o (h Ay Ay) pt8
abbrev puL:=b cE aI
lemma puM:Aug 1 6 11 0 36 5 0:=matrix_leaf (by decide)
lemma puN:Aug 1 11 12 0 72 0 5:=matrix_leaf (by decide)
abbrev MR:=h cD cD
abbrev MS:=q (a pq8 (a puJ puJ)) (f (d (g ptQ (c fA fA)) (a mA mA)) (F 1 (a puK puK) (a (o (d puL (a puM puM)) (a puN puN)) MR)))
abbrev puO:=m MS MS
abbrev puP:=w puO (B 6 MS puO)
abbrev puQ:=L 30 (B 10 (d (c (D 5 (A 5 pt9 pt9) (a (B 5 Bv (d (l (f mC mC) Lu) (a puA puA))) (a Bv (a Bv Bv)))) (b puD puD)) (b puF puF)) (F 5 (F 1 (B 4 (a sE sE) A2) (a (h (b peH Im) (o a0 MP)) pjP)) (a (a (F 2 (d (q (f JS Bq) (r puG puG)) zY) (q zY (r puI puI))) (h Br Br)) (h sG sG)))) (D 15 puP puP)
abbrev MT:=g k7 bL
abbrev MU:=l (t MT MT) (j iH (v gV (m eQ zB)))
lemma MV:Aug 1 10 21 0 105 0 5:=matrix_leaf (by decide)
abbrev puR:=g MV pd7
abbrev Bw:=h (g MU pZ) puR
abbrev puS:=j aZ gM
abbrev Bx:=j cN puS
abbrev cH:=h aZ aZ
abbrev sT:=b cH cH
abbrev By:=b mK sT
abbrev puT:=c yF yF
abbrev puU:=j (B 5 Bw Bw) (u (a (a (d (d (l (S 0 (b eF eF) dT) Bx) By) pjL) Br) sG) puT)
abbrev puV:=D 13 puU puU
lemma fV:Aug 1 2 7 1 6 0 0:=matrix_leaf (by decide)
abbrev puW:=c fV a8
abbrev mS:=T 1 aI puW
abbrev MW:=F 1 g6 g6
abbrev puX:=G 2 aD MW
abbrev bU:=p aS bQ
abbrev puY:=b puX bU
abbrev puZ:=p b9 aH
abbrev i8:=f aP puZ
abbrev pu0:=f puY i8
lemma pu1:Aug 1 5 26 0 95 7 0:=matrix_leaf (by decide)
abbrev pu2:=d (l (f mS mS) pu0) (a pu1 pu1)
lemma i9:Aug 1 10 13 0 65 0 5:=matrix_leaf (by decide)
abbrev sU:=a i9 i9
abbrev pu3:=a i9 sU
abbrev MX:=b pu3 pu3
abbrev pu4:=a i9 (a sU sU)
abbrev MY:=b pu4 pu4
lemma Bz:Aug 1 10 26 0 130 0 5:=matrix_leaf (by decide)
lemma BA:Aug 1 10 26 0 130 13 0:=matrix_leaf (by decide)
abbrev MZ:=a MX MX
lemma sV:Aug 1 10 25 0 125 0 5:=matrix_leaf (by decide)
abbrev BB:=b dV qY
lemma pu5:Aug 1 2 13 0 24 1 0:=matrix_leaf (by decide)
abbrev pu6:=c pu5 pu5
abbrev BC:=b BB pu6
abbrev dM:=c zZ zZ
abbrev eS:=S 0 e8 a5
abbrev jA:=T 0 aI eS
abbrev jB:=b dM jA
abbrev pu7:=c jB jB
abbrev pu8:=a sV (a sV sV)
lemma pu9:Aug 1 2 13 0 26 0 0:=matrix_leaf (by decide)
lemma pvA:Aug 1 2 7 0 14 0 0:=matrix_leaf (by decide)
abbrev cI:=b dF (c pvA pvA)
abbrev eT:=p aS aN
abbrev jC:=j aG eC
abbrev sW:=b jC b4
abbrev BD:=j eT sW
lemma rkO:Aug 1 5 7 0 0 0 5:=matrix_leaf (by decide)
lemma rkP:Aug 1 5 7 0 0 7 0:=matrix_leaf (by decide)
abbrev jD:=a rkO rkP
abbrev M0:=b aJ jD
lemma M1:Aug 1 2 14 0 0 14 0:=matrix_leaf (by decide)
abbrev mT:=g HG aA
abbrev d5:=g M1 mT
abbrev pvB:=b M0 d5
abbrev M2:=b c6 yP
abbrev pvC:=b (p c4 Bm) (b Bj Bj)
abbrev pvD:=b c6 k8
lemma M3:Aug 1 10 27 0 135 0 5:=matrix_leaf (by decide)
abbrev pvE:=b (d pvD pvD) (a M3 M3)
abbrev pvF:=a pvE pvE
abbrev BE:=T 0 e8 e8
abbrev mU:=g gK BE
abbrev M4:=b (h mU mU) i2
abbrev fW:=S 0 g6 a6
abbrev jE:=T 1 aI fW
abbrev mV:=b bP bP
abbrev hD:=S 0 mV aK
abbrev BF:=b jE hD
abbrev M5:=b hD hD
abbrev pvG:=b bG bG
abbrev pvH:=c dY aF
abbrev jF:=g Hv a3
abbrev hE:=b jF jF
lemma rkQ:Aug 1 2 26 0 8 22 0:=matrix_leaf (by decide)
abbrev eU:=b bQ bQ
abbrev fX:=p aS aU
abbrev jG:=b fX aC
abbrev pvI:=b eU jG
lemma jH:Aug 1 5 7 0 21 0 2:=matrix_leaf (by decide)
abbrev sX:=a jH jH
abbrev M6:=a jH sX
abbrev pvJ:=o mI M6
lemma rkR:Aug 1 2 10 0 2 9 0:=matrix_leaf (by decide)
abbrev BG:=c fB fB
abbrev M7:=a gQ gQ
abbrev pvK:=b (h Bj (c pvJ pvJ)) (h (c (g rkR (b BG BG)) M7) (c M7 M7))
lemma sY:Aug 1 6 10 0 30 5 0:=matrix_leaf (by decide)
lemma sZ:Aug 1 6 10 0 30 0 3:=matrix_leaf (by decide)
abbrev pvL:=n aF iI
abbrev pvM:=v dG pvL
abbrev pvN:=a kX kX
abbrev BH:=a h7 pvN
abbrev pvO:=g aB (d gW gW)
abbrev pvP:=p bF pvO
lemma mW:Aug 1 6 15 0 45 0 3:=matrix_leaf (by decide)
abbrev mX:=a mW mW
abbrev BI:=a mX mX
abbrev M8:=a mW BI
abbrev pvQ:=c M8 M8
abbrev pvR:=s (b pvK pvK) (b (b (v (c k2 k2) (s k2 (m sY (m sZ pvM)))) (c BH BH)) (b (a pvP pvP) pvQ))
abbrev pvS:=s pvR pvR
abbrev pvT:=g gJ cL
abbrev pvU:=b (b (h (d p6 h8) mA) (h pvT gO)) (b Bf Bf)
lemma BJ:Aug 1 21 26 0 234 0 12:=matrix_leaf (by decide)
abbrev mY:=d b4 b4
abbrev BK:=h mY mY
abbrev pvV:=F 6 (l By (d Bx By)) (d (l Bx Bx) (b (g eI mK) BK))
abbrev pvW:=a BJ (a BJ BJ)
abbrev pvX:=c cL HJ
abbrev pvY:=d pvX pvX
abbrev M9:=p cL (h pvY pvY)
abbrev pvZ:=w (m pvU pvU) (b (b (a (w BJ pvV) pvW) M9) (b M9 M9))
abbrev pv0:=D 52 (A 26 puV puV) (D 30 (D 12 (A 5 (b (d (c (a pu2 MX) MY) (c MY MY)) (g (a (a Bz BA) MZ) (c MZ MZ))) (q (j (c (a sV (g BC (d pu7 pu7))) (a sV (a pu8 pu8))) (c (a (d (n (b (c pu9 pu9) cI) BD) pvB) (d M2 M2)) (c pvC pvC))) (D 2 pvF (a (q (b (b (b (p gK eD) i2) M4) (b M4 M4)) (E 1 (b BF M5) (b (f pvG (b pvH hE)) (g rkQ pvI)))) pvF)))) (A 6 pvS pvS)) (B 15 pvZ pvZ))
abbrev pv1:=D 175 MN MN
abbrev Na:=C 350 pv1 pv1
abbrev rkS:=K 2811 (K 2047 (K 516 (K 512 rgC (I 262 (I 104 rgH (N (U (V (U (A 52 Ko Ko)))))) (N (U (V (U (B 131 pmP pmP))))))) (I 256 (I 112 (I 56 (I 32 (I 16 (I 20 (J 12 (I 6 (I 6 rgJ (N (B 6 AJ pmT))) (N (a pmT (a AJ (a AJ AJ))))) (N (A 6 pmX pmX))) (N (F 10 pm8 pm8))) (N KI)) (N (B 16 KI KI))) (N (U (V (D 28 pn1 pn1))))) (N (U (V (D 56 pn2 pn2))))) (N (U (V (D 128 poN poN)))))) (I 993 rhP (N (U (V (A 573 prW (C 414 (D 144 (b (h ppO Mb) (h Mb Mb)) (B 72 pr4 pr4)) (D 207 pr5 pr5)))))))) (I 1400 (I 700 (I 402 (I 175 rkK (N MN)) (N (U (A 208 (D 110 pt3 (A 55 puQ puQ)) (D 104 pv0 pv0))))) (N (U Na))) (N (U (V (F 700 Na Na)))))
lemma rkT:M 1 4 10 0 10 0 1 1 0 0 415:=P rfl
lemma mZ:Aug 1 4 5 0 5 0 3:=matrix_leaf (by decide)
abbrev bI:=a mZ (a mZ mZ)
abbrev hF:=b bI bI
lemma rkU:M 1 4 5 0 5 0 1 1 0 0 425:=P rfl
lemma rkV:M 1 4 2 0 2 0 1 1 0 0 430:=P rfl
lemma rkW:M 4 4 1 0 1 0 10 1 0 0 432:=R rfl
lemma rkX:M 4 4 1 0 1 0 10 1 0 0 433:=R rfl
lemma rkY:M 4 4 1 0 1 0 10 1 0 0 434:=R rfl
lemma rkZ:M 4 4 1 0 1 0 10 1 0 0 435:=R rfl
lemma rk0:M 4 4 1 0 1 0 10 1 0 0 436:=R rfl
lemma rk1:M 4 4 1 0 1 0 10 1 0 0 437:=R rfl
lemma rk2:M 4 4 1 0 0 1 10 1 0 0 438:=R rfl
lemma rk3:M 1 4 11 0 11 0 1 1 0 0 439:=P rfl
lemma Nb:Aug 1 4 11 0 11 0 3:=matrix_leaf (by decide)
abbrev BL:=a Nb (a Nb Nb)
lemma rk4:M 1 4 5 0 5 0 1 1 0 0 450:=P rfl
lemma rk5:M 1 4 3 0 3 0 1 1 0 0 455:=P rfl
lemma rk6:M 4 4 1 0 1 0 10 1 0 0 458:=R rfl
lemma rk7:M 4 4 1 0 1 0 10 1 0 0 459:=R rfl
lemma rk8:M 4 4 1 0 1 0 10 1 0 0 460:=R rfl
lemma rk9:M 4 4 1 0 1 0 10 1 0 0 461:=R rfl
lemma rlA:M 4 4 1 0 1 0 10 1 0 0 462:=R rfl
lemma rlB:M 4 4 1 0 1 0 10 1 0 0 463:=R rfl
lemma rlC:M 4 4 1 0 0 1 10 1 0 0 464:=R rfl
lemma rlD:M 1 4 10 0 10 0 1 1 0 0 465:=P rfl
lemma rlE:M 1 4 5 0 5 0 1 1 0 0 475:=P rfl
lemma rlF:M 1 4 3 0 3 0 1 1 0 0 480:=P rfl
lemma rlG:M 4 4 1 0 1 0 10 1 0 0 483:=R rfl
lemma rlH:M 4 4 1 0 1 0 10 1 0 0 484:=R rfl
lemma rlI:M 4 4 1 0 1 0 10 1 0 0 485:=R rfl
lemma rlJ:M 4 4 1 0 1 0 10 1 0 0 486:=R rfl
lemma rlK:M 4 4 1 0 1 0 10 1 0 0 487:=R rfl
lemma rlL:M 4 4 1 0 1 0 10 1 0 0 488:=R rfl
lemma rlM:M 4 4 1 0 0 1 10 1 0 0 489:=R rfl
lemma rlN:M 1 4 4 0 4 0 1 1 0 0 490:=P rfl
abbrev m0:=u cG cG
lemma rlO:M 1 4 2 0 2 0 1 1 0 0 494:=P rfl
lemma rlP:M 4 4 1 0 1 0 10 1 0 0 496:=R rfl
lemma rlQ:M 4 4 1 0 1 0 10 1 0 0 497:=R rfl
lemma rlR:M 4 4 1 0 1 0 10 1 0 0 498:=R rfl
lemma rlS:M 4 4 1 0 1 0 10 1 0 0 499:=R rfl
lemma rlT:M 4 4 1 0 1 0 10 1 0 0 500:=R rfl
lemma rlU:M 4 4 1 0 1 0 10 1 0 0 501:=R rfl
lemma rlV:M 4 4 1 0 0 1 10 1 0 0 502:=R rfl
lemma rlW:M 1 4 5 0 5 0 1 1 0 0 503:=P rfl
lemma rlX:M 1 4 3 0 3 0 1 1 0 0 508:=P rfl
lemma rlY:M 4 4 1 0 1 0 10 1 0 0 511:=R rfl
lemma rlZ:M 4 4 1 0 1 0 10 1 0 0 512:=R rfl
lemma rl0:M 4 4 1 0 1 0 10 1 0 0 513:=R rfl
lemma rl1:M 4 4 1 0 1 0 10 1 0 0 514:=R rfl
lemma rl2:M 4 4 1 0 1 0 10 1 0 0 515:=R rfl
lemma rl3:M 4 4 1 0 1 0 10 1 0 0 516:=R rfl
lemma rl4:M 4 4 1 0 0 1 10 1 0 0 517:=R rfl
lemma rl5:M 1 4 10 0 10 0 1 1 0 0 518:=P rfl
lemma rl6:M 1 4 5 0 5 0 1 1 0 0 528:=P rfl
lemma rl7:M 1 4 2 0 2 0 1 1 0 0 533:=P rfl
lemma rl8:M 4 4 1 0 1 0 10 1 0 0 535:=R rfl
lemma rl9:M 4 4 1 0 1 0 10 1 0 0 536:=R rfl
lemma rmA:M 4 4 1 0 1 0 10 1 0 0 537:=R rfl
lemma rmB:M 4 4 1 0 1 0 10 1 0 0 538:=R rfl
lemma rmC:M 4 4 1 0 1 0 10 1 0 0 539:=R rfl
lemma rmD:M 4 4 1 0 1 0 10 1 0 0 540:=R rfl
lemma rmE:M 4 4 1 0 0 1 10 1 0 0 541:=R rfl
lemma rmF:M 1 4 11 0 11 0 1 1 0 0 542:=P rfl
lemma rmG:M 1 4 6 0 6 0 1 1 0 0 553:=P rfl
lemma rmH:M 1 4 3 0 3 0 1 1 0 0 559:=P rfl
lemma rmI:M 4 4 1 0 1 0 10 1 0 0 562:=R rfl
lemma rmJ:M 4 4 1 0 1 0 10 1 0 0 563:=R rfl
lemma rmK:M 4 4 1 0 1 0 10 1 0 0 564:=R rfl
lemma rmL:M 4 4 1 0 1 0 10 1 0 0 565:=R rfl
lemma rmM:M 4 4 1 0 1 0 10 1 0 0 566:=R rfl
lemma rmN:M 4 4 1 0 1 0 10 1 0 0 567:=R rfl
lemma rmO:M 4 4 1 0 0 1 10 1 0 0 568:=R rfl
lemma rmP:M 1 4 10 0 10 0 1 1 0 0 569:=P rfl
lemma rmQ:M 1 4 5 0 5 0 1 1 0 0 579:=P rfl
lemma rmR:M 1 4 3 0 3 0 1 1 0 0 584:=P rfl
lemma rmS:M 4 4 1 0 1 0 10 1 0 0 587:=R rfl
lemma rmT:M 4 4 1 0 1 0 10 1 0 0 588:=R rfl
lemma rmU:M 4 4 1 0 1 0 10 1 0 0 589:=R rfl
lemma rmV:M 4 4 1 0 1 0 10 1 0 0 590:=R rfl
lemma rmW:M 4 4 1 0 1 0 10 1 0 0 591:=R rfl
lemma rmX:M 4 4 1 0 1 0 10 1 0 0 592:=R rfl
lemma rmY:M 4 4 1 0 0 1 10 1 0 0 593:=R rfl
lemma rmZ:M 1 4 4 0 4 0 1 1 0 0 594:=P rfl
lemma rm0:M 1 4 2 0 2 0 1 1 0 0 598:=P rfl
lemma rm1:M 4 4 1 0 1 0 10 1 0 0 600:=R rfl
lemma rm2:M 4 4 1 0 1 0 10 1 0 0 601:=R rfl
lemma rm3:M 4 4 1 0 1 0 10 1 0 0 602:=R rfl
lemma rm4:M 4 4 1 0 1 0 10 1 0 0 603:=R rfl
lemma rm5:M 4 4 1 0 1 0 10 1 0 0 604:=R rfl
lemma rm6:M 4 4 1 0 1 0 10 1 0 0 605:=R rfl
lemma rm7:M 4 4 1 0 0 1 10 1 0 0 606:=R rfl
lemma rm8:M 1 4 5 0 5 0 1 1 0 0 607:=P rfl
lemma rm9:M 1 4 3 0 3 0 1 1 0 0 612:=P rfl
lemma rnA:M 4 4 1 0 1 0 10 1 0 0 615:=R rfl
lemma rnB:M 4 4 1 0 1 0 10 1 0 0 616:=R rfl
lemma rnC:M 4 4 1 0 1 0 10 1 0 0 617:=R rfl
lemma rnD:M 4 4 1 0 1 0 10 1 0 0 618:=R rfl
lemma rnE:M 4 4 1 0 1 0 10 1 0 0 619:=R rfl
lemma rnF:M 4 4 1 0 1 0 10 1 0 0 620:=R rfl
lemma rnG:M 4 4 1 0 0 1 10 1 0 0 621:=R rfl
lemma rnH:M 1 4 10 0 10 0 1 1 0 0 622:=P rfl
lemma rnI:M 1 4 5 0 5 0 1 1 0 0 632:=P rfl
lemma rnJ:M 1 4 2 0 2 0 1 1 0 0 637:=P rfl
lemma rnK:M 4 4 1 0 1 0 10 1 0 0 639:=R rfl
lemma rnL:M 4 4 1 0 1 0 10 1 0 0 640:=R rfl
lemma rnM:M 4 4 1 0 1 0 10 1 0 0 641:=R rfl
lemma rnN:M 4 4 1 0 1 0 10 1 0 0 642:=R rfl
lemma rnO:M 4 4 1 0 1 0 10 1 0 0 643:=R rfl
lemma rnP:M 4 4 1 0 1 0 10 1 0 0 644:=R rfl
lemma rnQ:M 4 4 1 0 0 1 10 1 0 0 645:=R rfl
lemma rnR:M 1 4 11 0 11 0 1 1 0 0 646:=P rfl
lemma rnS:M 1 4 6 0 6 0 1 1 0 0 657:=P rfl
lemma rnT:M 1 4 3 0 3 0 1 1 0 0 663:=P rfl
lemma rnU:M 4 4 1 0 1 0 10 1 0 0 666:=R rfl
lemma rnV:M 4 4 1 0 1 0 10 1 0 0 667:=R rfl
lemma rnW:M 4 4 1 0 1 0 10 1 0 0 668:=R rfl
lemma rnX:M 4 4 1 0 1 0 10 1 0 0 669:=R rfl
lemma rnY:M 4 4 1 0 1 0 10 1 0 0 670:=R rfl
lemma rnZ:M 4 4 1 0 1 0 10 1 0 0 671:=R rfl
lemma rn0:M 4 4 1 0 0 1 10 1 0 0 672:=R rfl
lemma rn1:M 1 4 10 0 10 0 1 1 0 0 673:=P rfl
lemma rn2:M 1 4 5 0 5 0 1 1 0 0 683:=P rfl
lemma rn3:M 1 4 3 0 3 0 1 1 0 0 688:=P rfl
lemma rn4:M 4 4 1 0 1 0 10 1 0 0 691:=R rfl
lemma rn5:M 4 4 1 0 1 0 10 1 0 0 692:=R rfl
lemma rn6:M 4 4 1 0 1 0 10 1 0 0 693:=R rfl
lemma rn7:M 4 4 1 0 1 0 10 1 0 0 694:=R rfl
lemma rn8:M 4 4 1 0 1 0 10 1 0 0 695:=R rfl
lemma rn9:M 4 4 1 0 1 0 10 1 0 0 696:=R rfl
lemma roA:M 4 4 1 0 0 1 10 1 0 0 697:=R rfl
lemma roB:M 1 4 4 0 4 0 1 1 0 0 698:=P rfl
lemma roC:M 1 4 2 0 2 0 1 1 0 0 702:=P rfl
lemma roD:M 4 4 1 0 1 0 10 1 0 0 704:=R rfl
lemma roE:M 4 4 1 0 1 0 10 1 0 0 705:=R rfl
lemma roF:M 4 4 1 0 1 0 10 1 0 0 706:=R rfl
lemma roG:M 4 4 1 0 1 0 10 1 0 0 707:=R rfl
lemma roH:M 4 4 1 0 1 0 10 1 0 0 708:=R rfl
lemma roI:M 4 4 1 0 1 0 10 1 0 0 709:=R rfl
lemma roJ:M 4 4 1 0 0 1 10 1 0 0 710:=R rfl
lemma roK:M 1 4 5 0 5 0 1 1 0 0 711:=P rfl
lemma roL:M 1 4 3 0 3 0 1 1 0 0 716:=P rfl
lemma roM:M 4 4 1 0 1 0 10 1 0 0 719:=R rfl
lemma roN:M 4 4 1 0 1 0 10 1 0 0 720:=R rfl
lemma roO:M 4 4 1 0 1 0 10 1 0 0 721:=R rfl
lemma roP:M 4 4 1 0 1 0 10 1 0 0 722:=R rfl
lemma roQ:M 4 4 1 0 1 0 10 1 0 0 723:=R rfl
lemma roR:M 4 4 1 0 1 0 10 1 0 0 724:=R rfl
lemma roS:M 4 4 1 0 0 1 10 1 0 0 725:=R rfl
lemma roT:M 1 4 10 0 10 0 1 1 0 0 726:=P rfl
lemma roU:M 1 4 5 0 5 0 1 1 0 0 736:=P rfl
lemma roV:M 1 4 2 0 2 0 1 1 0 0 741:=P rfl
lemma roW:M 4 4 1 0 1 0 10 1 0 0 743:=R rfl
lemma roX:M 4 4 1 0 1 0 10 1 0 0 744:=R rfl
lemma roY:M 4 4 1 0 1 0 10 1 0 0 745:=R rfl
lemma roZ:M 4 4 1 0 1 0 10 1 0 0 746:=R rfl
lemma ro0:M 4 4 1 0 1 0 10 1 0 0 747:=R rfl
lemma ro1:M 4 4 1 0 1 0 10 1 0 0 748:=R rfl
lemma ro2:M 4 4 1 0 0 1 10 1 0 0 749:=R rfl
lemma ro3:M 1 4 11 0 11 0 1 1 0 0 750:=P rfl
lemma ro4:M 1 4 6 0 6 0 1 1 0 0 761:=P rfl
lemma ro5:M 1 4 3 0 3 0 1 1 0 0 767:=P rfl
lemma ro6:M 4 4 1 0 1 0 10 1 0 0 770:=R rfl
lemma ro7:M 4 4 1 0 1 0 10 1 0 0 771:=R rfl
lemma ro8:M 4 4 1 0 1 0 10 1 0 0 772:=R rfl
lemma ro9:M 4 4 1 0 1 0 10 1 0 0 773:=R rfl
lemma rpA:M 4 4 1 0 1 0 10 1 0 0 774:=R rfl
lemma rpB:M 4 4 1 0 1 0 10 1 0 0 775:=R rfl
lemma rpC:M 4 4 1 0 0 1 10 1 0 0 776:=R rfl
lemma rpD:M 1 4 10 0 10 0 1 1 0 0 777:=P rfl
lemma rpE:M 1 4 5 0 5 0 1 1 0 0 787:=P rfl
lemma rpF:M 1 4 3 0 3 0 1 1 0 0 792:=P rfl
lemma rpG:M 4 4 1 0 1 0 10 1 0 0 795:=R rfl
lemma rpH:M 4 4 1 0 1 0 10 1 0 0 796:=R rfl
lemma rpI:M 4 4 1 0 1 0 10 1 0 0 797:=R rfl
lemma rpJ:M 4 4 1 0 1 0 10 1 0 0 798:=R rfl
lemma rpK:M 4 4 1 0 1 0 10 1 0 0 799:=R rfl
lemma rpL:M 4 4 1 0 1 0 10 1 0 0 800:=R rfl
lemma rpM:M 4 4 1 0 0 1 10 1 0 0 801:=R rfl
lemma rpN:M 1 4 4 0 4 0 1 1 0 0 802:=P rfl
lemma rpO:M 1 4 2 0 2 0 1 1 0 0 806:=P rfl
lemma rpP:M 4 4 1 0 1 0 10 1 0 0 808:=R rfl
lemma rpQ:M 4 4 1 0 1 0 10 1 0 0 809:=R rfl
lemma rpR:M 4 4 1 0 1 0 10 1 0 0 810:=R rfl
lemma rpS:M 4 4 1 0 1 0 10 1 0 0 811:=R rfl
lemma rpT:M 4 4 1 0 1 0 10 1 0 0 812:=R rfl
lemma rpU:M 4 4 1 0 1 0 10 1 0 0 813:=R rfl
lemma rpV:M 4 4 1 0 0 1 10 1 0 0 814:=R rfl
lemma rpW:M 1 4 5 0 5 0 1 1 0 0 815:=P rfl
lemma rpX:M 1 4 3 0 3 0 1 1 0 0 820:=P rfl
lemma rpY:M 4 4 1 0 1 0 10 1 0 0 823:=R rfl
lemma rpZ:M 4 4 1 0 1 0 10 1 0 0 824:=R rfl
lemma rp0:M 4 4 1 0 1 0 10 1 0 0 825:=R rfl
lemma rp1:M 4 4 1 0 1 0 10 1 0 0 826:=R rfl
lemma rp2:M 4 4 1 0 1 0 10 1 0 0 827:=R rfl
lemma rp3:M 4 4 1 0 1 0 10 1 0 0 828:=R rfl
lemma rp4:M 4 4 1 0 0 1 10 1 0 0 829:=R rfl
lemma cW:Aug 1 2 13 0 13 0 1:=matrix_leaf (by decide)
abbrev fY:=c cW cW
abbrev pv2:=b b6 fY
lemma Nc:Aug 1 2 26 0 26 0 1:=matrix_leaf (by decide)
abbrev BM:=c Nc Nc
abbrev pv3:=b pv2 BM
lemma pv4:Aug 1 2 52 0 52 0 1:=matrix_leaf (by decide)
abbrev Nd:=c pv4 pv4
lemma pv5:Aug 1 2 104 0 104 0 1:=matrix_leaf (by decide)
abbrev pv6:=c pv5 pv5
abbrev a2:=c zL zL
abbrev BN:=b fB a2
abbrev Nf:=b BN BN
abbrev Ng:=b Nf Nf
abbrev Nh:=b (b (b pv3 Nd) pv6) (b pv6 (b Nd Ng))
abbrev pv7:=g Nh (c Nh Nh)
abbrev rp5:=y (i (i (i (i (i (e rkT (N hF)) (i (e rkU (N bI)) (i (e rkV (N (V (U cG)))) (i rkW (i rkX (i rkY (i rkZ (i rk0 (i rk1 rk2))))))))) (i (e rk3 (N BL)) (i (e rk4 (N bI)) (i (e rk5 (N (V bT))) (i rk6 (i rk7 (i rk8 (i rk9 (i rlA (i rlB rlC)))))))))) (i (i (e rlD (N hF)) (i (e rlE (N bI)) (i (e rlF (N (V bT))) (i rlG (i rlH (i rlI (i rlJ (i rlK (i rlL rlM))))))))) (i (i (e rlN (N m0)) (i (e rlO (N (V (U cG)))) (i rlP (i rlQ (i rlR (i rlS (i rlT (i rlU rlV)))))))) (i (e rlW (N bI)) (i (e rlX (N (V bT))) (i rlY (i rlZ (i rl0 (i rl1 (i rl2 (i rl3 rl4))))))))))) (i (i (i (e rl5 (N hF)) (i (e rl6 (N bI)) (i (e rl7 (N (V (U cG)))) (i rl8 (i rl9 (i rmA (i rmB (i rmC (i rmD rmE))))))))) (i (e rmF (N BL)) (i (e rmG (N fP)) (i (e rmH (N (V bT))) (i rmI (i rmJ (i rmK (i rmL (i rmM (i rmN rmO)))))))))) (i (i (e rmP (N hF)) (i (e rmQ (N bI)) (i (e rmR (N (V bT))) (i rmS (i rmT (i rmU (i rmV (i rmW (i rmX rmY))))))))) (i (i (e rmZ (N m0)) (i (e rm0 (N (V (U cG)))) (i rm1 (i rm2 (i rm3 (i rm4 (i rm5 (i rm6 rm7)))))))) (i (e rm8 (N bI)) (i (e rm9 (N (V bT))) (i rnA (i rnB (i rnC (i rnD (i rnE (i rnF rnG)))))))))))) (i (i (i (i (e rnH (N hF)) (i (e rnI (N bI)) (i (e rnJ (N (V (U cG)))) (i rnK (i rnL (i rnM (i rnN (i rnO (i rnP rnQ))))))))) (i (e rnR (N BL)) (i (e rnS (N fP)) (i (e rnT (N (V bT))) (i rnU (i rnV (i rnW (i rnX (i rnY (i rnZ rn0)))))))))) (i (i (e rn1 (N hF)) (i (e rn2 (N bI)) (i (e rn3 (N (V bT))) (i rn4 (i rn5 (i rn6 (i rn7 (i rn8 (i rn9 roA))))))))) (i (i (e roB (N m0)) (i (e roC (N (V (U cG)))) (i roD (i roE (i roF (i roG (i roH (i roI roJ)))))))) (i (e roK (N bI)) (i (e roL (N (V bT))) (i roM (i roN (i roO (i roP (i roQ (i roR roS))))))))))) (i (i (i (e roT (N hF)) (i (e roU (N bI)) (i (e roV (N (V (U cG)))) (i roW (i roX (i roY (i roZ (i ro0 (i ro1 ro2))))))))) (i (e ro3 (N BL)) (i (e ro4 (N fP)) (i (e ro5 (N (V bT))) (i ro6 (i ro7 (i ro8 (i ro9 (i rpA (i rpB rpC)))))))))) (i (i (e rpD (N hF)) (i (e rpE (N bI)) (i (e rpF (N (V bT))) (i rpG (i rpH (i rpI (i rpJ (i rpK (i rpL rpM))))))))) (i (i (e rpN (N m0)) (i (e rpO (N (V (U cG)))) (i rpP (i rpQ (i rpR (i rpS (i rpT (i rpU rpV)))))))) (i (e rpW (N bI)) (i (e rpX (N (V bT))) (i rpY (i rpZ (i rp0 (i rp1 (i rp2 (i rp3 rp4))))))))))))) (N (a pv7 pv7))
lemma s0:Aug 1 5 25 0 50 0 3:=matrix_leaf (by decide)
abbrev Ni:=a s0 s0
abbrev m1:=c s0 (a Ni Ni)
abbrev Nj:=b m1 m1
abbrev pv8:=p aV iM
abbrev jI:=b iM pv8
lemma jJ:Aug 1 5 15 0 30 0 3:=matrix_leaf (by decide)
abbrev Nk:=a jJ jJ
abbrev pv9:=a Nk Nk
abbrev Nl:=b jI (c jJ pv9)
abbrev pwA:=b m1 Nl
abbrev pwB:=b Nj pwA
lemma pwC:Aug 1 5 6 0 6 0 4:=matrix_leaf (by decide)
abbrev pwD:=E 1 Hx fN
abbrev pwE:=H 5 gT (B 5 (a pwC pwC) (n yW (H 2 pwD y4)))
abbrev BO:=b jI jI
abbrev pwF:=b (A 5 jI (A 5 zG pwE)) BO
abbrev Nm:=D 5 pwF pwF
lemma rp6:Aug 1 5 10 0 30 4 0:=matrix_leaf (by decide)
lemma rp7:Aug 1 4 10 0 8 8 0:=matrix_leaf (by decide)
abbrev pwG:=m Bn Ji
abbrev pwH:=s g4 pwG
abbrev pwI:=D 5 rp7 (G 3 (L 2 jF (B 1 fK fK)) pwH)
abbrev Nn:=c Ad Ad
abbrev pwJ:=b (b (O 5 rp6 (g pwI (u iM iM))) Nn) JO
abbrev BP:=u qR qR
abbrev No:=a Mj Mj
abbrev s1:=c Be No
abbrev jK:=b s1 s1
abbrev pwK:=b jK jK
abbrev Np:=b m1 BO
abbrev Nq:=b Np pwA
abbrev pwL:=b (b (b (b (T 5 BP pwE) s1) jK) pwK) Nq
abbrev Nr:=A 10 (A 15 (c pwB pwB) (A 5 Nm pwJ)) (D 5 pwL pwL)
lemma Ns:Aug 1 5 103 0 206 0 3:=matrix_leaf (by decide)
abbrev pwM:=a Ns Ns
abbrev pwN:=b (c Ns (a pwM pwM)) (b pwK (b BO BO))
abbrev pwO:=A 20 (c pwN pwN) (A 20 (c Nq Nq) (A 10 Nm Nm))
lemma pwP:Aug 1 4 6 0 4 5 0:=matrix_leaf (by decide)
abbrev Nt:=u g3 g3
abbrev Nu:=W bD cG
abbrev BQ:=B 1 I9 Nu
lemma pwQ:Aug 1 5 26 0 52 0 3:=matrix_leaf (by decide)
abbrev pwR:=a pwQ pwQ
abbrev pwS:=a pwR pwR
lemma pwT:Aug 1 5 52 0 104 0 3:=matrix_leaf (by decide)
abbrev pwU:=a pwT pwT
lemma pwV:Aug 1 5 104 0 208 0 3:=matrix_leaf (by decide)
abbrev pwW:=a pwV pwV
abbrev jL:=S 0 aI aK
abbrev s2:=b dU aK
abbrev BR:=b s2 s2
abbrev s3:=b (S 0 jL fY) BR
abbrev hG:=b aH aY
abbrev eV:=b aU aC
abbrev pwX:=b eV eV
abbrev BS:=b pwX pwX
abbrev Nv:=b hG hG
abbrev pwY:=g (b (b pv3 s3) (b s3 s3)) (b (b (b (b aN hG) aE) BS) (b BS (b aE Nv)))
abbrev Nw:=b (b jE fY) BR
abbrev hH:=b bZ aH
abbrev BT:=b hH aA
abbrev m2:=b bU bU
abbrev pwZ:=b BT (b sB m2)
abbrev pw0:=b (b i8 d4) aE
lemma pw1:Aug 1 5 8 0 16 0 3:=matrix_leaf (by decide)
abbrev pw2:=a pw1 pw1
abbrev BU:=a pw2 pw2
lemma rp8:Aug 1 5 13 0 25 8 0:=matrix_leaf (by decide)
abbrev pw3:=g rp8 jI
abbrev pw4:=g (b (p BQ BU) pv9) (b pw3 pw3)
abbrev pw5:=f pw4 pw4
abbrev pw6:=k pw5 pw5
abbrev pw7:=A 8 (E 5 (b (b (b (b (k (g pwP Nt) (L 1 BQ BQ)) No) pwS) (a pwU pwU)) (a pwW pwW)) (D 5 pwY (a (n (f (f (b pv2 BR) Nw) (b Nw s3)) (k (f pwZ (b (b sR eV) aE)) (f pw0 pw0))) pwY))) (A 4 pw6 pw6)
abbrev pw8:=A 5 (c Np Np) pwJ
abbrev pw9:=D 5 pw8 pw8
abbrev pxA:=b BP BP
abbrev pxB:=b pxA pxA
abbrev pxC:=d pxB pxB
abbrev pxD:=d Nl Nl
abbrev pxE:=b (d pxC pxC) (d pxD pxD)
lemma Nx:Aug 1 5 6 0 0 0 5:=matrix_leaf (by decide)
abbrev pxF:=h aJ (a Nx Nx)
abbrev pxG:=z bK Je
abbrev pxH:=H 3 aG zM
abbrev pxI:=D 5 c4 (B 5 c4 (s pxG pxH))
abbrev BV:=h Ac Ac
abbrev pxJ:=c s1 s1
abbrev pxK:=b (u (L 10 (a pxF pxF) (D 10 sY (L 5 pxI pxI))) (c BV BV)) (c pxJ pxJ)
lemma pxL:Aug 1 10 20 0 120 0 4:=matrix_leaf (by decide)
abbrev m3:=c l8 KV
abbrev BW:=h m3 m3
abbrev pxM:=b BW BW
abbrev Ny:=c (a (b (C 5 J1 pt7) pqC) (a pxL pxL)) (c pxM pxM)
abbrev pxN:=c jI jI
abbrev BX:=c pxN pxN
abbrev BY:=h Ny (h BX BX)
abbrev pxO:=A 25 (C 10 pw9 pw9) (A 25 (a pxE pxE) (A 5 (C 10 pxK pxK) BY))
abbrev pxP:=c m1 m1
lemma Nz:Aug 1 4 7 0 14 0 2:=matrix_leaf (by decide)
abbrev dN:=a Nz Nz
abbrev jM:=c dV dV
abbrev s4:=h jM jM
abbrev pxQ:=c jK jK
abbrev pxR:=W pwI (u m3 m3)
abbrev pxS:=A 10 (b (c pxP pxP) (b BX (u (a (d (o b1 dN) (p aF s4)) (d iK iK)) (c BW BW)))) (A 10 (c pxQ pxQ) (b (D 5 pxR pxR) BX))
abbrev pxT:=C 10 pxS pxS
abbrev pxU:=b BV BV
abbrev NA:=b pxU pxU
abbrev NB:=d NA NA
abbrev pxV:=h (d (g (b IE IE) NA) NB) (d NB NB)
lemma rp9:Aug 1 2 207 0 198 108 0:=matrix_leaf (by decide)
lemma NC:Aug 1 2 14 0 14 0 1:=matrix_leaf (by decide)
abbrev aW:=c NC NC
lemma pxW:Aug 1 2 54 0 54 0 1:=matrix_leaf (by decide)
abbrev BZ:=b Ng Ng
abbrev B0:=b (b (b (b (b bP aI) aW) BM) (c pxW pxW)) BZ
abbrev pxX:=d B0 B0
abbrev pxY:=d pxX pxX
lemma rqA:Aug 1 2 52 0 48 28 0:=matrix_leaf (by decide)
abbrev B1:=d BN BN
abbrev pxZ:=d B1 B1
abbrev px0:=b pxZ pxZ
abbrev px1:=g rqA (b px0 px0)
abbrev px2:=b px1 px1
abbrev px3:=b B0 (b BZ BZ)
lemma rqB:Aug 1 3 103 0 0 0 3:=matrix_leaf (by decide)
lemma rqC:Aug 1 3 103 0 0 103 0:=matrix_leaf (by decide)
abbrev ND:=b (p b9 aN) bB
lemma rqD:Aug 1 3 26 0 0 0 3:=matrix_leaf (by decide)
lemma rqE:Aug 1 3 26 0 0 26 0:=matrix_leaf (by decide)
abbrev NE:=a rqD rqE
lemma rqF:Aug 1 3 52 0 0 0 3:=matrix_leaf (by decide)
lemma rqG:Aug 1 3 52 0 0 52 0:=matrix_leaf (by decide)
abbrev px4:=f (a rqB rqC) (b (b ND NE) (a rqF rqG))
abbrev B2:=b BE aK
abbrev B3:=b aI cU
abbrev NF:=b dM B3
lemma rqH:Aug 1 4 6 0 0 6 0:=matrix_leaf (by decide)
lemma rqI:Aug 1 4 6 0 0 0 4:=matrix_leaf (by decide)
abbrev m4:=a rqH rqI
abbrev jN:=g b0 fH
abbrev a9:=d BE BE
abbrev m5:=o jN a9
abbrev NG:=f m4 m5
lemma rqJ:Aug 1 4 13 0 0 13 0:=matrix_leaf (by decide)
lemma rqK:Aug 1 4 13 0 0 0 4:=matrix_leaf (by decide)
abbrev px5:=a rqJ rqK
lemma rqL:Aug 1 4 26 0 0 26 0:=matrix_leaf (by decide)
lemma rqM:Aug 1 4 26 0 0 0 4:=matrix_leaf (by decide)
abbrev NH:=b (b NG px5) (a rqL rqM)
abbrev px6:=b B1 B1
abbrev NI:=g c2 cN
lemma rqN:Aug 1 9 10 0 0 0 9:=matrix_leaf (by decide)
lemma rqO:Aug 1 9 10 0 0 10 0:=matrix_leaf (by decide)
abbrev px7:=h NI (a rqN rqO)
abbrev px8:=b px7 px7
abbrev px9:=b px8 px8
abbrev pyA:=b px9 px9
abbrev pyB:=b (d B0 pxY) (b pyA pyA)
abbrev NJ:=d pyB pyB
lemma rqP:Aug 1 9 103 0 103 0 8:=matrix_leaf (by decide)
lemma jO:Aug 1 2 103 0 103 0 1:=matrix_leaf (by decide)
abbrev NK:=c cZ cZ
abbrev dO:=b yE dF
abbrev jP:=b NK dO
lemma m6:Aug 1 2 26 0 26 13 0:=matrix_leaf (by decide)
abbrev pyC:=c m6 m6
lemma pyD:Aug 1 2 52 0 52 26 0:=matrix_leaf (by decide)
abbrev pyE:=b d3 aY
abbrev pyF:=f aN pyE
abbrev jQ:=b d3 bU
abbrev s5:=f jQ jQ
abbrev pyG:=k pyF s5
lemma NL:Aug 1 3 51 0 51 0 2:=matrix_leaf (by decide)
abbrev pyH:=a NL NL
lemma B4:Aug 1 3 26 0 26 0 2:=matrix_leaf (by decide)
abbrev NM:=D 2 (a B4 B4) s5
lemma NN:Aug 1 3 103 0 103 0 2:=matrix_leaf (by decide)
abbrev pyI:=a NN NN
abbrev NO:=c NN pyI
lemma pyJ:Aug 1 5 103 0 0 0 5:=matrix_leaf (by decide)
lemma rqQ:Aug 1 5 103 0 0 103 0:=matrix_leaf (by decide)
abbrev pyK:=a pyJ (a pyJ rqQ)
lemma NP:Aug 1 3 25 0 25 0 2:=matrix_leaf (by decide)
lemma pyL:Aug 1 3 27 0 27 0 2:=matrix_leaf (by decide)
abbrev cJ:=b dW aC
abbrev B5:=b eU cJ
abbrev pyM:=b (t NP pyF) (c pyL B5)
abbrev pyN:=f (s NL pyG) pyM
abbrev pyO:=E 4 pyI pyN
abbrev pyP:=D 2 B4 s5
abbrev s6:=k pyP pyP
lemma NQ:Aug 1 3 52 0 52 0 2:=matrix_leaf (by decide)
abbrev B6:=a NQ NQ
abbrev pyQ:=c B6 B6
abbrev pyR:=d s6 pyQ
lemma NR:Aug 1 3 13 0 13 0 2:=matrix_leaf (by decide)
abbrev m7:=c NR (a NR NR)
abbrev NS:=b m7 m7
abbrev B7:=b NS NS
abbrev NT:=b B7 B7
abbrev B8:=d NT NT
abbrev pyS:=b (b jQ d4) pvI
lemma pyT:Aug 1 5 13 0 0 0 5:=matrix_leaf (by decide)
lemma pyU:Aug 1 5 13 0 0 13 0:=matrix_leaf (by decide)
abbrev B9:=a pyT pyU
abbrev pyV:=a pyT B9
abbrev pyW:=b pyV pyV
abbrev NU:=b pyW pyW
lemma rqR:Aug 1 10 13 0 13 0 9:=matrix_leaf (by decide)
abbrev jR:=g cW dO
abbrev m8:=g cW jR
abbrev NV:=g cW m8
abbrev pyX:=a rqR (d fY (g cW (g cW (g cW NV))))
abbrev pyY:=b pyX pyX
abbrev pyZ:=d (d (E 4 pyS s6) NU) (b pyY pyY)
abbrev py0:=b Bp Bp
lemma py1:Aug 1 3 208 0 208 0 2:=matrix_leaf (by decide)
abbrev NW:=a py1 py1
lemma py2:Aug 1 3 104 0 104 0 2:=matrix_leaf (by decide)
abbrev NX:=a py2 py2
lemma rqS:Aug 1 2 52 0 36 34 0:=matrix_leaf (by decide)
abbrev py3:=D 2 NQ (z rqS (f BF BF))
abbrev py4:=E 4 NX (k py3 py3)
abbrev py5:=A 4 py4 py4
abbrev py6:=b NU NU
abbrev py7:=E 4 B6 s6
abbrev py8:=C 8 (c NX NX) (A 4 py7 py7)
lemma py9:Aug 1 11 13 0 0 0 11:=matrix_leaf (by decide)
lemma rqT:Aug 1 11 13 0 0 13 0:=matrix_leaf (by decide)
abbrev pzA:=a py9 (a py9 rqT)
abbrev pzB:=b pzA pzA
abbrev pzC:=b pzB pzB
abbrev pzD:=b pzC pzC
abbrev pzE:=d (A 8 py8 py8) (b pzD pzD)
abbrev rqU:=A 33 (A 18 (C 8 (C 7 (a rqP (g jO (g jO (g jO (g jO (g jO (g jO (g jO (b (b jP pyC) (c pyD pyD)))))))))) (d (A 4 (c pyG pyH) (k NM NM)) (d NO NO))) (C 8 (d pyK pyK) (x pyO pyO))) (C 10 (d (A 4 pyR pyR) (d B8 B8)) (A 5 pyZ pyZ))) (C 16 (C 8 (C 8 (c (b (b pyS BS) (b py0 py0)) NW) py5) (C 8 (b py6 py6) py5)) pzE)
lemma NY:Aug 1 3 207 0 207 0 2:=matrix_leaf (by decide)
abbrev pzF:=a NY NY
abbrev pzG:=c NY pzF
abbrev NZ:=d pzG pzG
abbrev N0:=c gY dZ
abbrev pzH:=b (t Mg cA) N0
abbrev m9:=c d9 aG
abbrev N1:=k (E 5 B4 (f (A 4 (c qZ bQ) (A 4 m9 pj3)) pzH)) NM
lemma pzI:Aug 1 7 103 0 0 0 7:=matrix_leaf (by decide)
lemma rqV:Aug 1 7 103 0 0 103 0:=matrix_leaf (by decide)
abbrev pzJ:=d N1 pyQ
abbrev pzK:=c NW NW
abbrev pzL:=d (A 4 (E 7 B6 N1) (x B7 s6)) B8
abbrev pzM:=B 140 (d (d (C 5 (b (g rp9 pxY) (b px2 px2)) (C 5 px3 (C 5 px3 (j (r px4 px4) (l (b BZ (b (b (b B2 aW) NF) Nd)) (f (f NH NH) (b NH (b px6 px6)))))))) NJ) (d NJ NJ)) (C 74 rqU (A 38 (C 27 (d (E 9 pzF (A 5 (x NO pyN) (d (f s6 pyM) NT))) (d NZ NZ)) (C 27 NZ (A 14 (d (A 7 (E 6 pyH (k (E 4 (a NP NP) (f (s Mh dI) pzH)) (g s5 NS))) (C 7 B7 N1)) (a pzI (a pzI rqV))) (C 14 B8 (A 7 pzJ pzJ))))) (C 22 pzE (C 22 (d pzK pzK) (A 11 pzL pzL)))))
abbrev pzN:=a Jf Jf
abbrev pzO:=c pzN pzN
abbrev Ca:=g c9 dE
lemma rqW:Aug 1 8 8 0 8 0 7:=matrix_leaf (by decide)
abbrev Cb:=b p9 p9
abbrev pzP:=d Cb Cb
lemma N2:Aug 1 2 26 0 0 26 0:=matrix_leaf (by decide)
abbrev Cc:=g N2 aE
abbrev Cd:=g N2 Cc
abbrev s7:=a Cd Cd
abbrev pzQ:=c s7 s7
lemma rqX:Aug 1 4 24 0 4 23 0:=matrix_leaf (by decide)
abbrev s8:=g b8 a3
abbrev s9:=c s8 s8
abbrev pzR:=W p7 s9
abbrev pzS:=b pzR pzR
abbrev nA:=g M1 aA
abbrev tA:=g M1 nA
abbrev pzT:=b tA tA
abbrev pzU:=b (c rqX (b pzS pzS)) (a pzT pzT)
lemma rqY:Aug 1 8 104 0 24 101 0:=matrix_leaf (by decide)
abbrev jS:=g bK aP
abbrev N3:=a jS jS
abbrev tB:=c dS dS
abbrev pzV:=b (b N3 tB) (c nA nA)
abbrev pzW:=d pzV pzV
abbrev pzX:=b pzW pzW
lemma pzY:Aug 1 4 207 0 24 201 0:=matrix_leaf (by decide)
abbrev pzZ:=b BT aE
abbrev nB:=b aE aE
abbrev pz0:=b pzZ nB
abbrev hI:=c aH aH
abbrev nC:=O 3 a3 zM
abbrev Ce:=H 3 zA nC
abbrev pz1:=j hI Ce
abbrev pz2:=c eT eT
abbrev pz3:=b pz1 pz2
abbrev tC:=c aE aE
abbrev pz4:=b (b Iu aA) a1
lemma rqZ:Aug 1 5 10 0 35 3 0:=matrix_leaf (by decide)
abbrev pz5:=a mM (a mM lE)
abbrev pz6:=g rqZ pz5
lemma bV:Aug 1 2 15 0 15 0 1:=matrix_leaf (by decide)
abbrev N4:=c g1 g1
abbrev hJ:=b dF N4
abbrev dP:=g bV hJ
abbrev pz7:=g bV dP
abbrev Cf:=g bV pz7
abbrev pz8:=g bV Cf
abbrev pz9:=g bV pz8
lemma nD:Aug 1 3 15 0 30 0 1:=matrix_leaf (by decide)
abbrev nE:=a nD nD
lemma fZ:Aug 1 3 15 0 30 5 0:=matrix_leaf (by decide)
abbrev tD:=c fZ (a fZ fZ)
abbrev tE:=g nD tD
abbrev pAA:=p IU pz6
abbrev N5:=b pAA pAA
abbrev Cg:=b N5 N5
lemma rq0:Aug 1 10 207 0 100 197 0:=matrix_leaf (by decide)
lemma pAB:Aug 1 2 26 0 40 6 0:=matrix_leaf (by decide)
abbrev pAC:=b BC (c pAB pAB)
abbrev N6:=b jB (b jL jL)
lemma pAD:Aug 1 2 14 0 24 2 0:=matrix_leaf (by decide)
lemma pAE:Aug 1 2 26 0 46 3 0:=matrix_leaf (by decide)
abbrev pAF:=b dS dS
abbrev pAG:=c pAF pAF
abbrev tF:=t gX dA
abbrev N7:=c Cc Cc
abbrev pAH:=o qB hE
abbrev pAI:=b hE hE
abbrev pAJ:=c pAI pAI
abbrev pAK:=b (c pAH pAH) pAJ
abbrev pAL:=b (b (f pAG (f N3 (W (O 1 gX tF) s9))) N7) (b pAK pAK)
lemma pAM:Aug 1 2 52 0 16 44 0:=matrix_leaf (by decide)
abbrev pAN:=p a4 qM
abbrev pAO:=p a4 pAN
abbrev pAP:=b s8 s8
abbrev tG:=c pAP pAP
abbrev pAQ:=h (a pAO pAO) (d tG tG)
abbrev pAR:=g (E 1 pAM (t pAM (b (S 0 cV fY) M5))) (b (d N7 N7) (b pAQ pAQ))
abbrev pAS:=B 4 rq0 (k (z (b (c pAC N6) (c (b (b BB (c pAD pAD)) (c pAE pAE)) s3)) (r pAL pAL)) (f pAR pAR))
abbrev jT:=a Mv psL
abbrev pAT:=h jT jT
abbrev tH:=g pfC lB
abbrev N8:=a tH tH
abbrev Ch:=h aM aM
abbrev tI:=p a4 Ch
abbrev pAU:=o aM tI
abbrev tJ:=g c2 bC
abbrev tK:=h (c tH (g tJ pmJ)) (c N8 N8)
lemma pAV:Aug 1 10 14 0 0 14 0:=matrix_leaf (by decide)
abbrev pAW:=d mO mO
abbrev N9:=g aA pAW
abbrev pAX:=a pAV N9
lemma pAY:Aug 1 10 52 0 20 50 0:=matrix_leaf (by decide)
abbrev pAZ:=h lE lE
abbrev Ci:=t fE fE
abbrev hK:=n aH qL
abbrev pA0:=E 5 bF (G 3 Ci hK)
abbrev pA1:=p bF pAZ
lemma tL:Aug 1 4 4 0 4 0 3:=matrix_leaf (by decide)
abbrev Oa:=a tL tL
abbrev Ob:=c Oa Oa
abbrev Oc:=Z 4 0 0 (U (V (U tL))) (V Ob)
abbrev pA2:=u Ca Oc
abbrev pA3:=c jH pA2
abbrev Od:=p sX (p jH (W jH (g jH pA3)))
abbrev Oe:=b (b pAT (h jT Od)) (b tK tK)
lemma rq1:Aug 1 10 52 0 10 51 0:=matrix_leaf (by decide)
abbrev pA4:=c mZ (a mZ eD)
abbrev pA5:=b pA4 (c iB iB)
lemma Of:Aug 1 10 18 0 0 18 0:=matrix_leaf (by decide)
abbrev pA6:=g bR (d KP KP)
abbrev pA7:=o (g lB (g lB pA5)) (a Of pA6)
abbrev Og:=a rq1 (b pA7 pA7)
lemma pA8:Aug 1 2 12 0 24 0 0:=matrix_leaf (by decide)
abbrev pA9:=b BB (c pA8 pA8)
lemma Oh:Aug 1 4 28 0 0 28 0:=matrix_leaf (by decide)
abbrev pBA:=c aN aN
abbrev nF:=u aG aG
abbrev Oi:=G 3 nF nC
abbrev pBB:=j hI Oi
abbrev pBC:=j pBA pBB
abbrev pBD:=s (b (d pA9 pA9) (a Oh Oh)) (b pBC tC)
lemma pBE:Aug 1 4 5 0 4 4 0:=matrix_leaf (by decide)
abbrev pBF:=b (t (a pBE pBE) (c fO iY)) (a hC hC)
lemma Cj:Aug 1 6 26 0 0 26 0:=matrix_leaf (by decide)
abbrev hL:=g aE tC
abbrev tM:=a Cj (a Cj hL)
abbrev tN:=X 10 0 0 (V lH) bO
abbrev pBG:=g JQ rD
abbrev pBH:=a pBG pBG
abbrev pBI:=u pBH pBH
abbrev pBJ:=o (Z 10 0 0 (U (V (U tN))) (V (U tN))) pBI
lemma rq2:Aug 1 10 104 0 30 101 0:=matrix_leaf (by decide)
lemma Oj:Aug 1 5 12 0 15 9 0:=matrix_leaf (by decide)
lemma rq3:Aug 1 5 6 0 0 6 0:=matrix_leaf (by decide)
abbrev pBK:=a Nx rq3
lemma rq4:Aug 1 5 12 0 0 0 5:=matrix_leaf (by decide)
lemma rq5:Aug 1 5 12 0 0 12 0:=matrix_leaf (by decide)
abbrev pBL:=a rq4 rq5
lemma Ok:Aug 1 10 26 0 0 26 0:=matrix_leaf (by decide)
abbrev Ol:=d tC tC
abbrev Ck:=g aE Ol
abbrev pBM:=a Ok Ck
abbrev pBN:=b (b (d (a Oj (a Oj (b aJ pBK))) (a pBL pBL)) pAX) pBM
abbrev pBO:=d (g (k pBD (k s7 (f pBF pBF))) (b (b tM tM) (b tM (b pBJ pBJ)))) (a rq2 (b pBN pBN))
abbrev Om:=g If gS
lemma Cl:Aug 1 5 7 0 28 0 1:=matrix_leaf (by decide)
abbrev nG:=a Cl Cl
abbrev On:=a Om (o lO nG)
abbrev pBP:=p (p c9 IU) (c (a Om Om) On)
abbrev pBQ:=b pBP pBP
abbrev Cm:=a Ok pBM
lemma pBR:Aug 1 10 10 0 0 0 10:=matrix_leaf (by decide)
abbrev pBS:=b tH tH
abbrev tO:=a rB JM
abbrev pBT:=g (o dE tO) jT
abbrev pBU:=b (g (b (o (g gZ dE) IT) lJ) (o pz5 (p On (a pBR (a pBR pvO))))) (g (a pBS pBS) (b pBT pBT))
abbrev pBV:=r pBU pBU
abbrev pBW:=F 4 (d (l (b pBQ pBQ) (g pBD Cg)) (b (d Cm Cm) (h (h tK tK) (d (b jT jT) (b Od Od))))) (F 2 pBV pBV)
lemma pBX:Aug 1 14 26 0 0 26 0:=matrix_leaf (by decide)
abbrev Oo:=a fF fF
abbrev pBY:=a fF Oo
abbrev pBZ:=u pBY pBY
lemma pB0:Aug 1 18 26 0 0 26 0:=matrix_leaf (by decide)
abbrev pB1:=h (a pBX (a pBX (g aE (d hL hL)))) (d (g Cd (b (b pBZ pA3) (b (u qU qU) (c Cl (a nG nG))))) (a pB0 (a pB0 (g aE (d Ol Ol)))))
abbrev pB2:=h pB1 pB1
lemma pB3:Aug 1 5 6 0 24 0 1:=matrix_leaf (by decide)
abbrev pB4:=a pB3 pB3
lemma Cn:Aug 1 2 7 0 6 4 0:=matrix_leaf (by decide)
abbrev Cp:=S 0 k5 a6
abbrev pB5:=z Cn Cp
abbrev pB6:=k ps5 (k pB4 (z Cn (z Cn pB5)))
abbrev Op:=d tM tM
lemma pB7:Aug 1 22 26 0 0 26 0:=matrix_leaf (by decide)
abbrev pB8:=B 1 Ag Ag
abbrev pB9:=B 2 c5 pB8
lemma Cq:Aug 1 6 6 0 0 0 6:=matrix_leaf (by decide)
abbrev nH:=g aH hI
abbrev pCA:=p cE pB4
abbrev Oq:=b Cm Cm
abbrev pCB:=g pB6 pzQ
abbrev pCC:=A 27 (C 15 (C 8 (l (b (b (b (f pzO (h (a pqO (h Ca Ca)) (a rqW (a pzP pzP)))) pzQ) (c pzU pzU)) (a rqY (b pzX pzX))) (g (s pzY (m pzY (j (c pz0 pz0) (b (b pz3 tC) (c pz4 pz4))))) (b (b (b (b pz6 (a pz9 (g nE (g nD tE)))) N5) Cg) (b Cg Cg)))) (x pAS pAS)) (A 10 (d (d (A 5 (b (b pAT (W N8 (g pAU jT))) (b tK (a pAV pAX))) (B 5 (a pAY pAY) (b (A 5 pAZ (F 5 lE (E 5 aB pA0))) (b pA1 pA1)))) (b Oe Og)) (b (d Oe Oe) (d Og Og))) (C 5 pBO pBO))) (A 13 (F 7 pBW pBW) (C 13 (b pB2 pB2) (A 4 (F 7 (h (d (c pB6 s7) Op) (a pB7 (a pB7 (g aE (d Ck Ck))))) (h (E 7 s7 (G 3 (W (k pB9 pB9) pzO) (n (a tA tA) (F 1 (p pB8 (a Cq (a Cq nH))) (W pCA pBI))))) (d Op Op))) (x (d Oq Oq) (x Oq (k pCB pCB))))))
abbrev Cr:=b Lp aE
abbrev pCD:=b Cr nB
lemma pCE:Aug 1 3 102 0 204 0 1:=matrix_leaf (by decide)
abbrev pCF:=d pCD (a pCE pCE)
abbrev pCG:=a pCF pCF
abbrev jU:=g H5 aJ
abbrev tP:=b jU jU
abbrev pCH:=b tP tP
abbrev pCI:=a pCH pCH
abbrev pCJ:=a tP tP
abbrev pCK:=a jU jU
abbrev pCL:=u pCK pCK
lemma Os:Aug 1 3 8 0 3 7 0:=matrix_leaf (by decide)
lemma Cs:Aug 1 3 5 0 3 4 0:=matrix_leaf (by decide)
abbrev Ot:=m Cs p5
abbrev pCM:=n c9 Ot
lemma pCN:Aug 1 3 54 0 108 0 1:=matrix_leaf (by decide)
abbrev pCO:=d fQ (a pCN pCN)
abbrev pCP:=a pCO pCO
abbrev Ou:=j (c pCG pCG) (b (j (c pCI pCI) (j (c pCJ pCJ) (G 3 pCL (W (n Os (h pCM lK)) pCL)))) (c pCP pCP))
lemma rq6:Aug 1 3 207 0 87 178 0:=matrix_leaf (by decide)
lemma rq7:Aug 1 5 25 0 75 0 2:=matrix_leaf (by decide)
lemma nI:Aug 1 5 26 0 65 13 0:=matrix_leaf (by decide)
lemma rq8:Aug 1 2 26 0 0 0 2:=matrix_leaf (by decide)
abbrev Ct:=g N2 (g rq8 aE)
abbrev Cu:=a nI Ct
abbrev pCQ:=b gV gV
lemma Cv:Aug 1 5 15 0 45 0 2:=matrix_leaf (by decide)
abbrev pCR:=o aU c5
abbrev Ov:=b c5 pCR
abbrev pCS:=a Cv Ov
abbrev pCT:=b Cu Cu
lemma pCU:Aug 1 2 207 0 36 189 0:=matrix_leaf (by decide)
abbrev pCV:=b jB Nf
lemma pCW:Aug 1 4 4 0 0 0 4:=matrix_leaf (by decide)
abbrev pCX:=X 0 0 0 pCW (V pCW)
abbrev pCY:=o jN pCX
lemma pCZ:Aug 1 4 13 0 26 0 2:=matrix_leaf (by decide)
abbrev Ow:=a pCZ pCZ
abbrev nJ:=b eF a2
abbrev pC0:=c nJ nJ
abbrev Ox:=b nJ nJ
abbrev pC1:=b Nw (b Ox Ox)
lemma pC2:Aug 1 3 6 0 18 0 0:=matrix_leaf (by decide)
abbrev Oy:=d aH (a pC2 pC2)
abbrev Oz:=b Oy Oy
abbrev pC3:=a Oz Oz
abbrev Cw:=d dO dO
abbrev d6:=d dO Cw
abbrev OA:=a h7 d6
abbrev pC4:=a h7 OA
abbrev Cx:=u eG eG
abbrev hM:=d dF i3
abbrev pC5:=a e9 hM
abbrev pC6:=a e9 pC5
abbrev pC7:=b Cx pC6
abbrev OB:=b pC7 pC7
abbrev OC:=b OB OB
lemma rq9:Aug 1 3 51 0 12 47 0:=matrix_leaf (by decide)
abbrev dQ:=h cS cS
abbrev hN:=b dQ mN
abbrev OD:=X 3 0 0 d9 (V d9)
abbrev tQ:=p OD (c My Bl)
abbrev OE:=b dQ tQ
abbrev OF:=b hN OE
abbrev pC8:=b (a rq9 (b (b eU bB) NE)) (b OF OF)
abbrev pC9:=c pC8 pC8
abbrev OG:=d fX fX
abbrev OH:=v aP eH
abbrev OI:=j OG OH
abbrev Cy:=b lY lY
abbrev pDA:=b sL Cy
lemma rrA:Aug 1 3 13 0 3 12 0:=matrix_leaf (by decide)
lemma rrB:Aug 1 3 9 0 0 0 3:=matrix_leaf (by decide)
abbrev d7:=a rrB lF
abbrev nK:=b aT d7
abbrev Cz:=a rrA nK
abbrev pDB:=d Cz Cz
abbrev OJ:=a pDB pDB
abbrev OK:=b OJ OJ
abbrev pDC:=b hN hN
abbrev OL:=b OF (b Cz Cz)
abbrev pDD:=b (b (b pDC pDC) OL) (b OL OL)
abbrev OM:=b nH nH
abbrev pDE:=v g5 hK
lemma rrC:Aug 1 6 26 0 6 25 0:=matrix_leaf (by decide)
lemma ON:Aug 1 6 9 0 0 9 0:=matrix_leaf (by decide)
lemma rrD:Aug 1 6 9 0 0 0 6:=matrix_leaf (by decide)
abbrev CA:=a ON rrD
abbrev pDF:=o jS CA
lemma rrE:Aug 1 6 26 0 0 0 6:=matrix_leaf (by decide)
abbrev tR:=a Cj (a Cj (a rrE hL))
abbrev hO:=a nH L4
abbrev pDG:=h hO hO
lemma tS:Aug 1 6 8 0 24 4 0:=matrix_leaf (by decide)
abbrev pDH:=a k1 k1
abbrev CB:=u pDH pDH
abbrev pDI:=c tS CB
abbrev OO:=W bK cH
abbrev pDJ:=W OO hO
abbrev pDK:=b eM eM
abbrev OP:=b pDJ (a r2 (d pDK pDK))
abbrev pDL:=b OP OP
lemma OQ:Aug 1 6 26 0 78 0 3:=matrix_leaf (by decide)
lemma rrF:Aug 1 6 26 0 78 13 0:=matrix_leaf (by decide)
lemma OR:Aug 1 6 12 0 36 0 3:=matrix_leaf (by decide)
lemma tT:Aug 1 6 12 0 36 6 0:=matrix_leaf (by decide)
abbrev CC:=a OR tT
lemma pDM:Aug 1 3 14 0 42 0 0:=matrix_leaf (by decide)
lemma OS:Aug 1 6 14 0 42 0 3:=matrix_leaf (by decide)
lemma CD:Aug 1 6 14 0 42 7 0:=matrix_leaf (by decide)
abbrev CE:=a OS CD
abbrev pDN:=b (b sQ sQ) CE
abbrev pDO:=b (b (a OQ rrF) (b CC (d aA (a pDM pDM)))) (b pDN pDN)
abbrev OT:=b eT eT
abbrev CF:=b hL hL
abbrev CG:=b dE dQ
abbrev tU:=c nD nE
abbrev pDP:=b CG tU
abbrev pDQ:=b pDP pDP
abbrev pDR:=b pDQ pDQ
abbrev pDS:=n (a pDO pDO) (a (b (b (n OT pBC) hL) CF) (d pDR pDR))
abbrev tV:=f m4 (o eJ BG)
abbrev pDT:=a tL a9
abbrev pDU:=a cF cF
abbrev pDV:=c tV (b (u pDT pDT) pDU)
lemma OU:Aug 1 3 13 0 26 0 1:=matrix_leaf (by decide)
abbrev nL:=a OU OU
abbrev OV:=c nL nL
abbrev pDW:=b mU lZ
abbrev pDX:=c pDW pDW
abbrev pDY:=c pDX pDX
abbrev OW:=h bP bP
abbrev CH:=h OW OW
lemma pDZ:Aug 1 6 13 0 52 0 2:=matrix_leaf (by decide)
abbrev tW:=a (W sK sF) jU
abbrev tX:=p eK tW
lemma OX:Aug 1 6 9 0 36 0 2:=matrix_leaf (by decide)
abbrev OY:=b rS (a OX OX)
lemma pD0:Aug 1 3 18 0 36 0 1:=matrix_leaf (by decide)
abbrev OZ:=a pD0 pD0
abbrev pD1:=c (b (f pgT (h Kb CH)) (a pDZ pDZ)) (b tX (a OY (d bR OZ)))
abbrev pD2:=p tW hO
abbrev pD3:=h pD2 pD2
abbrev pD4:=h cH cH
abbrev pD5:=b pD3 (p pD4 pD3)
lemma pD6:Aug 1 3 26 0 52 0 1:=matrix_leaf (by decide)
abbrev O0:=a pD6 pD6
abbrev tY:=d aE O0
abbrev O1:=c Nc m6
abbrev CI:=b (b qY dF) ppL
abbrev pD7:=g tY (g tY (c tY (c (g m6 NE) (c (c O1 CI) Cc))))
abbrev pD8:=b tY tY
abbrev pD9:=a pD8 pD8
abbrev nM:=g dY dG
abbrev O2:=f CC (b nM s4)
lemma rrG:Aug 1 3 13 0 18 7 0:=matrix_leaf (by decide)
abbrev pEA:=c rrG eT
abbrev pEB:=c pEA pEA
abbrev pEC:=a pyU B9
abbrev pED:=c pEC pEC
lemma rrH:Aug 1 10 18 0 0 0 10:=matrix_leaf (by decide)
abbrev pEE:=a Of (a rrH pA6)
abbrev pEF:=d (b (g pDV (c pEB pEB)) (c pED pED)) (o (g (d sM aB) (u (c qN qN) (u pV pV))) (a Of pEE))
abbrev pEG:=f pEF pEF
abbrev tZ:=p aS aA
abbrev pEH:=b a1 a1
abbrev pEI:=b k6 aZ
abbrev pEJ:=j aZ pEI
abbrev O3:=b nB nB
lemma pEK:Aug 1 3 207 0 414 0 1:=matrix_leaf (by decide)
abbrev pEL:=a pEK pEK
lemma pEM:Aug 1 3 104 0 208 0 1:=matrix_leaf (by decide)
abbrev pEN:=a pEM pEM
lemma pEO:Aug 1 3 52 0 104 0 1:=matrix_leaf (by decide)
abbrev pEP:=a pEO pEO
lemma rrI:Aug 1 4 13 0 12 10 0:=matrix_leaf (by decide)
abbrev O4:=r cV cV
abbrev pEQ:=D 2 (c (j (b (b (b tZ a1) fQ) (b fQ pEH)) (b (b (b (b pEJ eT) aE) nB) O3)) (b (b pCD (b pzZ fQ)) (b O3 O3))) (k (c pEL pEL) (k (c pEN pEN) (k (c pEP pEP) (k (c O0 O0) (k OV (B 2 rrI O4))))))
lemma O5:Aug 1 3 103 0 206 0 1:=matrix_leaf (by decide)
abbrev pER:=c O5 (a O5 O5)
abbrev pES:=d pER pER
lemma t0:Aug 1 3 7 0 3 6 0:=matrix_leaf (by decide)
abbrev O6:=a t0 dW
abbrev pET:=d O6 O6
abbrev nN:=c OU nL
abbrev pEU:=d nN nN
abbrev CJ:=b nN nN
abbrev pEV:=d CJ CJ
abbrev pEW:=b CJ CJ
abbrev pEX:=d pEW pEW
abbrev jV:=h g5 g5
abbrev t1:=p cC nH
abbrev pEY:=b (b (b (b OM (b jV t1)) hL) CF) (b CF CF)
abbrev pEZ:=b hO hO
abbrev t2:=c fT fT
abbrev O7:=W qL t2
abbrev pE0:=c kZ kZ
lemma rrJ:Aug 1 7 12 0 7 11 0:=matrix_leaf (by decide)
abbrev pE1:=a sX sX
abbrev CK:=b tR tR
abbrev pE2:=b CK CK
abbrev pE3:=C 6 (D 5 pEQ pEQ) (j (a (j (d pES pES) (b (b (b (h (g dI (c Mi Mi)) (h pET pET)) (d pEU pEU)) (d pEV pEV)) (d pEX pEX))) (d pEY pEY)) (b (b (b (b (v pEZ (h (c O7 kZ) pE0)) (h pEZ (a rrJ (p pA2 (u pE1 pE1))))) (d tR tR)) (d CK CK)) (d pE2 pE2)))
abbrev pE4:=C 32 (A 18 (C 9 (l Ou (n (g rq6 (b (b (b (a rq7 (g BC BT)) Cu) (b (b y3 (b aV pj1)) (b pCQ pCS))) (b pCT pCT))) Ou)) (l (n (n pCU (n pCU (k (f (c pCV pCV) (b (b (f i7 pCY) Ow) (b pC0 pC0))) (t pC1 pC1)))) Ou) (n (b (b (b (b pC3 pC4) OB) OC) (b OC OC)) (j (c pC9 pC9) (b (b (b (a OI (c pDA pDA)) OJ) OK) (b OK OK)))))) (C 9 (C 6 (n (c pDD pDD) (b (b (b (a (j OM (j nH pDE)) (a rrC (b pDF pDF))) tR) (b (b pDG (o hO pDI)) OP)) (b pDL pDL))) (j pDS pDS)) (A 4 (k (d (z (b (b pDV (c OV OV)) (b pDY pDY)) (f pD1 pD1)) (b pD5 pD5)) (q (b pD7 pD7) (z pD9 (c (f O2 O2) pD9)))) (k pEG pEG)))) (C 16 pE3 pE3)
abbrev pE5:=c bY bY
abbrev pE6:=h pE5 pE5
abbrev O8:=a c6 c6
abbrev O9:=a Ct Ct
abbrev nO:=p a4 iA
abbrev pE7:=a nO nO
abbrev pE8:=b pE7 pE7
abbrev pE9:=b (b (b (p (B 1 qA H4) pE6) (b O8 O8)) O9) (b pE8 pE8)
lemma pFA:Aug 1 4 12 0 12 9 0:=matrix_leaf (by decide)
lemma pFB:Aug 1 4 12 0 12 0 3:=matrix_leaf (by decide)
abbrev pFC:=a pFB pFB
abbrev CL:=c pFC pFC
lemma pFD:Aug 1 5 14 0 28 0 3:=matrix_leaf (by decide)
abbrev pFE:=a pFD pFD
abbrev pFF:=a pFE pFE
lemma CM:Aug 1 5 27 0 54 0 3:=matrix_leaf (by decide)
abbrev Pa:=a CM CM
abbrev pFG:=a Pa Pa
lemma pFH:Aug 1 6 25 0 75 0 3:=matrix_leaf (by decide)
abbrev Pb:=b iS c1
abbrev CN:=d eT eT
abbrev pFI:=b CN CN
abbrev pFJ:=b (b (a pFH pFH) (b Pb Pb)) (b pFI pFI)
lemma pFK:Aug 1 12 21 0 156 8 0:=matrix_leaf (by decide)
lemma rrK:Aug 1 4 10 0 0 10 0:=matrix_leaf (by decide)
lemma rrL:Aug 1 4 10 0 0 0 4:=matrix_leaf (by decide)
abbrev pFL:=a rrK rrL
abbrev pFM:=b cB dT
abbrev pFN:=d pFM pFM
lemma Pc:Aug 1 21 25 0 200 0 13:=matrix_leaf (by decide)
abbrev t3:=h mR mR
abbrev pFO:=c A4 z1
abbrev pFP:=h (r pFO pFO) (d AG AG)
lemma pFQ:Aug 1 2 10 0 16 2 0:=matrix_leaf (by decide)
lemma CO:Aug 1 11 21 0 99 12 0:=matrix_leaf (by decide)
abbrev pFR:=a CO (a CO CO)
abbrev pFS:=h (a (l By (n (b (c pFQ pFQ) c3) (k pfH (r lT lT)))) (a CO (a pFR pFR))) psJ
abbrev pFT:=j pFS pFS
lemma rrM:Aug 1 10 50 0 0 50 0:=matrix_leaf (by decide)
lemma rrN:Aug 1 10 50 0 0 0 10:=matrix_leaf (by decide)
abbrev pFU:=c Cr Cr
lemma Pd:Aug 1 11 25 0 125 0 6:=matrix_leaf (by decide)
abbrev pFV:=a Pd Pd
abbrev pFW:=a Pd (a pFV pFV)
abbrev pFX:=b pFW pFW
lemma rrO:Aug 1 10 26 0 0 0 10:=matrix_leaf (by decide)
lemma CP:Aug 1 11 13 0 65 0 6:=matrix_leaf (by decide)
abbrev Pe:=a CP CP
abbrev pFY:=a CP (a Pe Pe)
abbrev pFZ:=b pFY pFY
abbrev Pf:=g (a (d jK jK) (a Ok (a rrO Ck))) (a pFZ pFZ)
lemma Pg:Aug 1 6 10 0 12 8 0:=matrix_leaf (by decide)
abbrev Ph:=b (a Pg Pg) a0
abbrev Pj:=S 0 cS cS
abbrev pF0:=g fT Pj
abbrev pF1:=c pF0 pF0
abbrev pF2:=c fX fX
abbrev pF3:=g mF pF2
abbrev Pk:=O 3 cC hK
abbrev pF4:=X 3 3 0 (V Pk) jV
abbrev nP:=c b3 gP
abbrev pF5:=a qD qD
abbrev pF6:=b Pf Pf
abbrev pF7:=b (j (g (a (d Nj Nj) (a (a rrM rrN) (g Cr (d pFU pFU)))) (a pFX pFX)) (j Pf (h (c (s (a Ph Ph) (j (u pF1 pF1) (L 3 (u pF3 pF3) pF4))) (o (a (X 60 0 0 Il (V (W b3 (d nP nP)))) (d pF5 pF5)) pkL)) (W (c Nn Nn) (p cD (u Ak Ak)))))) (b pF6 pF6)
lemma Pl:Aug 1 21 51 0 510 0 11:=matrix_leaf (by decide)
abbrev pF8:=h pj5 pj6
lemma rrP:Aug 1 3 8 0 0 0 3:=matrix_leaf (by decide)
abbrev bJ:=a rrP zD
abbrev hP:=b aZ bJ
abbrev pF9:=c hP hP
lemma rrQ:Aug 1 6 7 0 6 6 0:=matrix_leaf (by decide)
lemma Pm:Aug 1 21 26 0 260 0 11:=matrix_leaf (by decide)
lemma rrR:Aug 1 5 25 0 5 24 0:=matrix_leaf (by decide)
lemma rrS:Aug 1 5 15 0 0 0 5:=matrix_leaf (by decide)
lemma pGA:Aug 1 5 15 0 0 15 0:=matrix_leaf (by decide)
abbrev Pn:=a rrS pGA
abbrev pGB:=b (o aM jD) Pn
abbrev CQ:=h eD eD
abbrev pGC:=a s0 Ni
abbrev t4:=c aM aM
abbrev Po:=o t4 aV
abbrev Pp:=p aM Po
lemma t5:Aug 1 7 11 0 35 6 0:=matrix_leaf (by decide)
abbrev Pq:=a t5 t5
abbrev Pr:=a Pq Pq
abbrev Ps:=a t5 Pr
lemma t6:Aug 1 11 15 0 75 0 6:=matrix_leaf (by decide)
abbrev Pt:=a t6 t6
abbrev Pu:=a Pt Pt
abbrev Pv:=c y0 y0
abbrev pGD:=c c4 rX
abbrev pGE:=p lI pGD
lemma Pw:Aug 1 2 25 0 10 20 0:=matrix_leaf (by decide)
abbrev nQ:=b b6 hD
abbrev pGF:=c (g Pw (c nQ nQ)) pGC
abbrev pGG:=h KK aJ
lemma rrT:Aug 1 10 15 0 60 0 6:=matrix_leaf (by decide)
abbrev pGH:=o bA y8
abbrev Px:=o bY pGH
abbrev pGI:=d Px Px
abbrev pGJ:=c aT aT
abbrev Py:=c aY aY
abbrev pGK:=c bB bB
abbrev CR:=b bG dS
abbrev pGL:=a AK CR
lemma rrU:Aug 1 7 14 0 42 0 4:=matrix_leaf (by decide)
abbrev nR:=W a8 hM
abbrev pGM:=B 1 (b Bk (o gL (h c3 mL))) (d (b (b (p dA pGJ) Py) pGK) (b (g (b Pj dB) pGL) (a rrU (b nR nR))))
abbrev pGN:=A 6 (m (j (b IB (h (g gJ bM) (d Ia Ia))) (b (v sN (d sO h8)) (h sN sN))) (j (a Pl (a Pl Pl)) (b (l (b pF8 pF8) (b (l pF9 (o (m rrQ OH) (a Ah (a Ah Ah)))) (a CP Pe))) (a Pm (a Pm Pm))))) (j (j (d (c (a rrR (a pGB pGB)) (c (b (o aM CQ) d5) pGC)) (o (g Pp Ps) (a t6 Pu))) (l (b (h Pv Pv) (h Pv (u pg4 pGE))) (a psP r9))) (q (f (c pGF pGF) (b (B 1 (h pGG pGG) psV) (a rrT (a pGI pGI)))) (f pGM pGM)))
lemma Pz:Aug 1 2 6 0 2 5 0:=matrix_leaf (by decide)
abbrev PA:=E 1 Pz d3
abbrev pGO:=E 1 Pz PA
abbrev pGP:=a OO (g JQ aJ)
abbrev pGQ:=h iE lW
abbrev pGR:=a pGQ pGQ
abbrev pGS:=a Mx Mx
abbrev CS:=E 1 yH iF
abbrev pGT:=a cD cD
abbrev PB:=v (h (a pGR pGR) (u pGS pGS)) (F 2 (B 1 pj4 (p (d CS Ix) psW)) (W (B 2 g0 (r Bq Bq)) (a pGT pGT)))
lemma pGU:Aug 1 7 21 0 63 12 0:=matrix_leaf (by decide)
abbrev pGV:=a pGU pGU
abbrev pGW:=c IV IV
abbrev pGX:=a jJ Nk
abbrev pGY:=b pGX pGX
lemma rrV:Aug 1 6 30 0 0 30 0:=matrix_leaf (by decide)
lemma rrW:Aug 1 6 30 0 0 0 6:=matrix_leaf (by decide)
abbrev pGZ:=g d1 (c d1 d1)
abbrev pG0:=c (c pGY pGY) (a rrV (a rrW pGZ))
abbrev CT:=a t6 Pt
abbrev pG1:=b CT CT
abbrev pG2:=a CM Pa
abbrev pG3:=b pG2 pG2
lemma rrX:Aug 1 6 54 0 0 54 0:=matrix_leaf (by decide)
lemma rrY:Aug 1 6 54 0 0 0 6:=matrix_leaf (by decide)
abbrev pG4:=b r9 r9
abbrev pG5:=b (o (d (a pvT (a pGV pGV)) (h (c pGW pGW) KL)) (d pG0 (a pG1 pG1))) (d (c (c pG3 pG3) (a rrX (a rrY Lr))) (a pG4 pG4))
abbrev pG6:=b Po pCQ
abbrev pG7:=h (g pG6 (c z1 z1)) (a mJ Mu)
abbrev pG8:=a pG7 pG7
abbrev pG9:=g fJ (g fJ (c fJ (a fJ pG6)))
abbrev pHA:=c dD dD
lemma CU:Aug 1 4 6 0 18 0 1:=matrix_leaf (by decide)
abbrev t7:=a CU jM
abbrev PC:=g cT t7
abbrev pHB:=b m3 m3
abbrev pHC:=c pHB pHB
abbrev PD:=a rT rT
abbrev CV:=a eO PD
abbrev pHD:=b CV CV
abbrev pHE:=W (B 5 zK (B 5 zK (l (k pHA (k t4 pl5)) (j iH (v gV PC))))) (W (c pHC pHC) (c pEE (c pHD pHD)))
abbrev pHF:=c CM pFG
abbrev pHG:=b pHF pHF
lemma rrZ:Aug 1 10 54 0 0 54 0:=matrix_leaf (by decide)
lemma rr0:Aug 1 10 54 0 0 0 10:=matrix_leaf (by decide)
abbrev pHH:=a r8 (a Ls Ls)
abbrev pHI:=b pHH pHH
abbrev pHJ:=A 12 (a (A 6 (j (O 1 (f (c (h pGO Ch) Mz) (u (c (o cE Jl) pE6) (u pGP pGP))) (a (d MT yJ) prG)) PB) (j PB PB)) (a pG5 pG5)) (B 10 (k (b pG8 pG8) (k (a t3 t3) (F 2 sS (c (a pqH (a q2 q2)) (c pG9 pG9))))) (b (A 5 pHE pHE) (g (a (d pHG pHG) (a rrZ (a rr0 (g fQ (d Lq Lq))))) (a pHI pHI))))
lemma jW:Aug 1 13 21 0 117 12 0:=matrix_leaf (by decide)
lemma PE:Aug 1 6 21 0 90 6 0:=matrix_leaf (by decide)
abbrev jX:=b aG bJ
abbrev pHK:=g gM dB
abbrev PF:=a jW jW
abbrev t8:=a jW (a PF PF)
abbrev pHL:=c (a (w jW (C 9 (a PE (a PE PE)) (E 9 (b aB jX) (A 6 (G 3 Ca pHK) (A 6 qU (v Ot Ot)))))) t8) (a t8 t8)
abbrev pHM:=L 9 pHL pHL
abbrev pHN:=A 18 pHM pHM
abbrev pHO:=A 36 pHN pHN
abbrev pHP:=B 1 fJ A4
abbrev pHQ:=t pHP pHP
abbrev pHR:=c (D 2 pHQ pHQ) rW
abbrev pHS:=h aV aV
lemma rr1:Aug 1 3 10 0 12 6 0:=matrix_leaf (by decide)
abbrev pHT:=j a3 gM
abbrev pHU:=A 5 (h pHS pHS) (h (s (f fO fO) (s rr1 pHT)) iH)
abbrev PG:=h t8 t8
abbrev CW:=b PG PG
abbrev pHV:=a (A 5 (F 4 pHR pHR) (h (c (a pHU (a kW q2)) rW) sS)) (a CW CW)
abbrev pHW:=A 13 pHV pHV
abbrev pHX:=m sO sO
abbrev CX:=c eF eF
abbrev t9:=n p0 cT
abbrev pHY:=a jW PF
abbrev pHZ:=a (m jW (d (n Ao (n Ao (j pFL (j CX t9)))) pkW)) (a jW (a pHY pHY))
abbrev pH0:=B 6 (F 15 puR (c (E 9 pHX (D 6 sO pHX)) pY)) (v pHZ pHZ)
abbrev pH1:=A 21 pH0 pH0
abbrev pH2:=A 42 pH1 pH1
abbrev pH3:=h (d dD dD) lW
abbrev pH4:=b pH3 pH3
abbrev pH5:=b (b pH4 pH4) (b (b (d M0 M0) sU) (a Bz Bz))
abbrev pH6:=b nO nO
abbrev pH7:=b pH6 pH6
abbrev PH:=o eD y8
abbrev pH8:=o aM p2
abbrev pH9:=b pH8 pH8
abbrev pIA:=b (b jQ eV) aE
abbrev pIB:=b OT OT
lemma PI:Aug 1 21 208 0 1872 0 12:=matrix_leaf (by decide)
abbrev pIC:=b CW CW
abbrev pID:=a (a pvV pvW) PG
abbrev pIE:=A 9 pID pID
abbrev pIF:=A 18 pIE pIE
abbrev pIG:=A 439 (C 48 (D 27 (m (A 12 (B 5 (q (r pE9 pE9) (d (k (b (b (g pFA CL) No) pwS) (b (b (o (t Nu Nu) JN) pFF) pFG)) (a pFJ pFJ))) (A 4 (b (a (F 1 (a pFK pFK) (d (f (g c2 pFL) (f gU (g cQ jS))) (d pFN pFN))) (a Pc (a Pc Pc))) t3) (k pFP pFP))) (A 6 pFT pFT)) pF7) (m (B 12 pGN pGN) pF7)) (D 24 pHJ pHJ)) (C 243 (D 52 (A 72 pHO pHO) (A 26 pHW pHW)) (D 75 (A 84 pH2 pH2) (B 72 (a (a (l (b pH5 pH5) (l (b (b pH7 pH7) (b (b Ct (b PH PH)) (b pH9 pH9))) (d (f (f pIA pIA) (b (b ND aE) nB)) (b (b pIB pIB) (b ps7 BS))))) (a PI (a PI PI))) (b pIC pIC)) (A 36 pIF pIF))))
abbrev CY:=c Pw nQ
abbrev CZ:=g b0 a6
abbrev pIH:=h CZ b1
abbrev jY:=S 0 l2 aI
lemma pII:Aug 1 4 21 0 48 9 0:=matrix_leaf (by decide)
abbrev pIJ:=d zV (a pII pII)
abbrev pIK:=a mM Mv
abbrev pIL:=h cT fT
abbrev pIM:=G 3 iC pIL
lemma pIN:Aug 1 2 10 0 8 6 0:=matrix_leaf (by decide)
abbrev pIO:=d fB fB
lemma pIP:Aug 1 10 13 0 78 0 4:=matrix_leaf (by decide)
abbrev C0:=d eV eV
abbrev pIQ:=d (b Kd hC) C0
abbrev pIR:=q (b (F 1 pdY (d (E 1 pIN peR) (b pIO pIO))) (a pIP pIP)) (f pIQ pIQ)
abbrev pIS:=v pIR pIR
abbrev pIT:=F 6 (F 5 (q (l (g Pw CY) (n nQ (k (b pIH i7) (t cV cV)))) (d (g (f jY jE) CY) (d CY CY))) (v (r pIJ pIJ) (l pq7 (n Ao (j pIK pIM))))) pIS
lemma C1:Aug 1 26 42 0 520 22 0:=matrix_leaf (by decide)
lemma pIU:Aug 1 2 42 0 24 30 0:=matrix_leaf (by decide)
abbrev pIV:=n pIU (f pmI ppW)
abbrev pIW:=d pqE pqF
abbrev pIX:=E 1 sH (f cB eN)
lemma pIY:Aug 1 7 21 0 105 6 0:=matrix_leaf (by decide)
abbrev pIZ:=d (r pIX pIX) (a pIY pIY)
abbrev PJ:=B 13 C1 (B 13 C1 (x (C 6 (n pIU pIV) (j pIW pIW)) (k pIZ pIZ)))
lemma PK:Aug 1 7 42 0 91 29 0:=matrix_leaf (by decide)
abbrev pI0:=f cB lT
abbrev pI1:=t pI0 pI0
abbrev C2:=d (C 7 (c sD sD) (B 7 PK (B 7 PK (B 7 PK (x plR (k pI1 pI1)))))) kY
abbrev pI2:=F 7 A1 C2
abbrev pI3:=F 7 C2 C2
abbrev PL:=A 14 pI2 pI3
abbrev pI4:=B 42 (B 21 (A 26 (B 16 pIT pIT) (F 13 PJ PJ)) PL) (B 21 PL PL)
abbrev pI5:=a (d pkN Ie) Ph
lemma PM:Aug 1 7 42 0 175 17 0:=matrix_leaf (by decide)
abbrev PN:=a PM PM
lemma pI6:Aug 1 6 42 0 150 17 0:=matrix_leaf (by decide)
abbrev pI7:=a pI6 pI6
lemma pI8:Aug 1 3 42 0 75 17 0:=matrix_leaf (by decide)
abbrev pI9:=a pI8 pI8
abbrev pJA:=n (d (j pI5 pI5) (a PN PN)) (a (a (l pI7 (l pI9 (d Ki pI9))) sC) (a fS (a LJ LJ)))
abbrev pJB:=D 9 pJA pJA
abbrev pJC:=F 18 pJB pJB
abbrev pJD:=A 36 pJC pJC
lemma rr2:Aug 1 40 42 0 880 20 0:=matrix_leaf (by decide)
abbrev uA:=g g1 bJ
abbrev uB:=W eJ p9
lemma pJE:Aug 1 10 21 0 140 7 0:=matrix_leaf (by decide)
abbrev PO:=b bM (a pJE pJE)
abbrev pJF:=a (B 5 rr2 (d (d (l (r JA JA) (n zR (k (b (b pfO bG) NI) (k (o qB uA) (f uB uB))))) PO) (d PO PO))) (h pW pW)
abbrev pJG:=a pW pW
abbrev PP:=c sS sS
abbrev C3:=h PP PP
abbrev pJH:=h C3 C3
abbrev pJI:=c C3 C3
abbrev pJJ:=u pJI pJI
abbrev pJK:=h AH AH
abbrev PQ:=a (a pJF (h pJK pJK)) pJH
abbrev pJL:=u PQ pJJ
lemma rr3:Aug 1 42 52 0 1040 0 22:=matrix_leaf (by decide)
abbrev pJM:=r At At
lemma pJN:Aug 1 13 42 0 325 17 0:=matrix_leaf (by decide)
abbrev pJO:=a mP MI
abbrev pJP:=h pJO pJO
abbrev pJQ:=b pJP pJP
abbrev pJR:=A 13 (F 10 (C 7 (c iZ iZ) (D 7 iZ pp1)) (F 5 Bw Bw)) (a (B 13 rr3 (F 6 (d (C 7 pI7 (x Ki (k pJM pJM))) (a pJN pJN)) pIS)) (d pJQ pJQ))
abbrev pJS:=F 14 Bs Bs
abbrev pJT:=A 56 (B 30 pJR pJR) (A 28 pJS pJS)
abbrev pJU:=B 116 pJT pJT
abbrev pJV:=d (D 13 (b mR mR) ptY) pt1
abbrev pJW:=B 13 pJV pJV
abbrev pJX:=L 26 pJW pJW
lemma rr4:Aug 1 42 104 0 2080 0 22:=matrix_leaf (by decide)
abbrev eW:=b ph1 aC
abbrev pJY:=f (b (f fE fE) eW) (f aB hB)
abbrev pJZ:=s pJY pJY
lemma rr5:Aug 1 4 42 0 60 27 0:=matrix_leaf (by decide)
abbrev PR:=d (m rr5 pIV) LF
lemma PS:Aug 1 26 42 0 650 17 0:=matrix_leaf (by decide)
abbrev pJ0:=d (j (j (G 3 hI Pk) (o hK jV)) (j (h qN qN) (n dC Jc))) (a PM PN)
abbrev pJ1:=B 13 C1 (B 13 C1 PJ)
abbrev pJ2:=F 13 pJ1 pJ1
abbrev pJ3:=b t3 t3
abbrev pJ4:=b pJ3 pJ3
abbrev C4:=a pJ4 pJ4
abbrev pJ5:=a C4 C4
abbrev pJ6:=D 91 (A 52 pJX pJX) (a (a (B 52 (B 39 rr4 (A 18 (F 6 (l (C 12 (a Kj plM) (C 6 pJZ pJZ)) PR) (l PR PR)) (F 18 (a PS (a PS PS)) (C 9 pJ0 pJ0)))) (A 26 pJ2 pJ2)) (d C4 C4)) (d pJ5 pJ5))
abbrev pJ7:=F 195 pJ6 pJ6
lemma hQ:Aug 1 39 42 0 819 21 0:=matrix_leaf (by decide)
abbrev uC:=a hQ hQ
abbrev PT:=a uC uC
abbrev PU:=a hQ PT
lemma rr6:Aug 1 19 42 0 399 21 0:=matrix_leaf (by decide)
abbrev PV:=s LW pqU
abbrev pJ8:=B 5 MV MU
abbrev pJ9:=C 5 pJ8 pJ8
abbrev PW:=B 39 hQ (B 39 hQ (C 20 (B 19 rr6 (C 10 (C 5 A7 PV) (C 5 PV PV))) (A 10 pJ9 pJ9)))
abbrev pKA:=B 39 uC PW
abbrev PX:=a hQ uC
abbrev uD:=a PX PX
abbrev pKB:=a uD uD
abbrev pKC:=B 39 pKB (B 39 uD (B 39 uC (B 39 hQ PW)))
abbrev pKD:=a PT PT
abbrev pKE:=B 39 pKB (B 39 uD pKA)
abbrev pKF:=L 39 pKE pKE
abbrev pKG:=h C2 po9
abbrev pKH:=A 21 (A 7 pI2 pKG) (A 7 pI3 pKG)
abbrev pKI:=B 35 pKH pKH
abbrev pKJ:=B 70 pKI pKI
abbrev PY:=B 140 pKJ pKJ
abbrev PZ:=D 280 (A 156 (A 39 (L 39 (B 39 (a hQ (a PU PU)) (B 39 PU pKA)) pKC) (L 39 (a uD (a PX (a pKD pKD))) pKC)) (A 78 pKF pKF)) PY
lemma uE:Aug 1 42 79 0 1659 0 21:=matrix_leaf (by decide)
abbrev pKK:=a uE (a uE uE)
abbrev P0:=a pKK pKK
abbrev pKL:=a MU (a MV bM)
abbrev pKM:=C 5 pKL pKL
abbrev pKN:=F 10 pKM pKM
abbrev P1:=a uE (a P0 P0)
abbrev P2:=c (a (B 79 P0 (B 79 uE (F 40 PW (F 20 pKN pKN)))) P1) (a P1 P1)
abbrev pKO:=A 79 P2 P2
abbrev pKP:=C 158 pKO pKO
abbrev pKQ:=u (a ptU sG) puT
abbrev pKR:=L 5 pKQ pKQ
abbrev pKS:=L 10 pKR pKR
abbrev pKT:=L 20 pKS pKS
abbrev pKU:=A 80 P2 (L 40 pKT pKT)
abbrev pKV:=C 159 pKU pKU
lemma rr7:M 1 2 2 0 0 0 0 0 0 0 0:=P rfl
lemma rr8:M 3 2 1 0 0 0 3 0 1 0 0:=R rfl
lemma rr9:M 3 2 1 0 0 0 3 0 1 0 1:=R rfl
lemma rsA:M 2 2 1 0 0 0 2 0 4 0 0:=R rfl
lemma rsB:M 2 2 1 0 0 0 2 0 4 0 1:=R rfl
lemma rsC:M 2 2 1 0 0 0 2 0 6 0 0:=R rfl
lemma rsD:M 2 2 1 0 0 0 2 0 6 0 1:=R rfl
lemma rsE:M 2 2 1 0 0 0 2 0 8 0 0:=R rfl
lemma rsF:M 2 2 1 0 0 0 2 0 8 0 1:=R rfl
lemma rsG:M 2 2 1 0 0 0 2 0 10 0 0:=R rfl
lemma rsH:M 2 2 1 0 0 0 2 0 10 0 1:=R rfl
lemma rsI:M 2 2 1 0 0 0 2 0 12 0 0:=R rfl
lemma rsJ:M 2 2 1 0 0 0 2 0 12 0 1:=R rfl
lemma rsK:M 2 2 1 0 0 0 2 0 14 0 0:=R rfl
lemma rsL:M 2 2 1 0 0 0 2 0 14 0 1:=R rfl
lemma rsM:M 2 2 1 0 0 0 2 0 16 0 0:=R rfl
lemma rsN:M 2 2 1 0 0 0 2 0 16 0 1:=R rfl
lemma rsO:M 3 2 1 0 0 0 3 0 18 0 0:=R rfl
lemma rsP:M 3 2 1 0 0 0 3 0 18 0 1:=R rfl
lemma rsQ:M 2 2 1 0 0 0 2 0 21 0 0:=R rfl
lemma rsR:M 2 2 1 0 0 0 2 0 21 0 1:=R rfl
lemma rsS:M 2 2 1 0 0 0 2 0 23 0 0:=R rfl
lemma rsT:M 2 2 1 0 0 0 2 0 23 0 1:=R rfl
lemma rsU:M 2 2 1 0 0 0 2 0 25 0 0:=R rfl
lemma rsV:M 2 2 1 0 0 0 2 0 25 0 1:=R rfl
lemma rsW:M 2 2 1 0 0 0 2 0 27 0 0:=R rfl
lemma rsX:M 2 2 1 0 0 0 2 0 27 0 1:=R rfl
lemma rsY:M 2 2 1 0 0 0 2 0 29 0 0:=R rfl
lemma rsZ:M 2 2 1 0 0 0 2 0 29 0 1:=R rfl
lemma rs0:M 2 2 1 0 0 0 2 0 31 0 0:=R rfl
lemma rs1:M 2 2 1 0 0 0 2 0 31 0 1:=R rfl
lemma rs2:M 2 2 1 0 0 0 2 0 33 0 0:=R rfl
lemma rs3:M 2 2 1 0 0 0 2 0 33 0 1:=R rfl
lemma rs4:M 2 2 1 0 0 0 2 0 35 0 0:=R rfl
lemma rs5:M 2 2 1 0 0 0 2 0 35 0 1:=R rfl
lemma rs6:M 3 2 1 0 0 0 3 0 37 0 0:=R rfl
lemma rs7:M 3 2 1 0 0 0 3 0 37 0 1:=R rfl
lemma rs8:M 3 2 1 0 0 0 3 0 40 0 0:=R rfl
lemma rs9:M 3 2 1 0 0 0 3 0 40 0 1:=R rfl
lemma rtA:M 2 2 1 0 0 0 2 0 43 0 0:=R rfl
lemma rtB:M 2 2 1 0 0 0 2 0 43 0 1:=R rfl
lemma rtC:M 2 2 1 0 0 0 2 0 45 0 0:=R rfl
lemma rtD:M 2 2 1 0 0 0 2 0 45 0 1:=R rfl
lemma rtE:M 2 2 1 0 0 0 2 0 47 0 0:=R rfl
lemma rtF:M 2 2 1 0 0 0 2 0 47 0 1:=R rfl
lemma rtG:M 3 2 1 0 0 0 3 0 49 0 0:=R rfl
lemma rtH:M 3 2 1 0 0 0 3 0 49 0 1:=R rfl
lemma rtI:M 2 2 1 0 0 0 2 0 52 0 0:=R rfl
lemma rtJ:M 2 2 1 0 0 0 2 0 52 0 1:=R rfl
lemma rtK:M 2 2 1 0 0 0 2 0 54 0 0:=R rfl
lemma rtL:M 2 2 1 0 0 0 2 0 54 0 1:=R rfl
lemma rtM:M 2 2 1 0 0 0 2 0 56 0 0:=R rfl
lemma rtN:M 2 2 1 0 0 0 2 0 56 0 1:=R rfl
lemma rtO:M 3 2 1 0 0 0 3 0 58 0 0:=R rfl
lemma rtP:M 3 2 1 0 0 0 3 0 58 0 1:=R rfl
lemma rtQ:M 2 2 1 0 0 0 2 0 61 0 0:=R rfl
lemma rtR:M 2 2 1 0 0 0 2 0 61 0 1:=R rfl
lemma rtS:M 2 2 1 0 0 0 2 0 63 0 0:=R rfl
lemma rtT:M 2 2 1 0 0 0 2 0 63 0 1:=R rfl
lemma rtU:M 2 2 1 0 0 0 2 0 65 0 0:=R rfl
lemma rtV:M 2 2 1 0 0 0 2 0 65 0 1:=R rfl
lemma rtW:M 2 2 1 0 0 0 2 0 67 0 0:=R rfl
lemma rtX:M 2 2 1 0 0 0 2 0 67 0 1:=R rfl
lemma rtY:M 2 2 1 0 0 0 2 0 69 0 0:=R rfl
lemma rtZ:M 2 2 1 0 0 0 2 0 69 0 1:=R rfl
lemma rt0:M 2 2 1 0 0 0 2 0 71 0 0:=R rfl
lemma rt1:M 2 2 1 0 0 0 2 0 71 0 1:=R rfl
lemma rt2:M 3 2 1 0 0 0 3 0 73 0 0:=R rfl
lemma rt3:M 3 2 1 0 0 0 3 0 73 0 1:=R rfl
lemma rt4:M 2 2 1 0 0 0 2 0 76 0 0:=R rfl
lemma rt5:M 2 2 1 0 0 0 2 0 76 0 1:=R rfl
lemma rt6:M 3 2 1 0 0 0 3 0 78 0 0:=R rfl
lemma rt7:M 3 2 1 0 0 0 3 0 78 0 1:=R rfl
lemma rt8:M 2 2 1 0 0 0 2 0 81 0 0:=R rfl
lemma rt9:M 2 2 1 0 0 0 2 0 81 0 1:=R rfl
lemma ruA:M 2 2 1 0 0 0 2 0 83 0 0:=R rfl
lemma ruB:M 2 2 1 0 0 0 2 0 83 0 1:=R rfl
lemma ruC:M 2 2 1 0 0 0 2 0 85 0 0:=R rfl
lemma ruD:M 2 2 1 0 0 0 2 0 85 0 1:=R rfl
lemma ruE:M 2 2 1 0 0 0 2 0 87 0 0:=R rfl
lemma ruF:M 2 2 1 0 0 0 2 0 87 0 1:=R rfl
lemma ruG:M 3 2 1 0 0 0 3 0 89 0 0:=R rfl
lemma ruH:M 3 2 1 0 0 0 3 0 89 0 1:=R rfl
lemma ruI:M 2 2 1 0 0 0 2 0 92 0 0:=R rfl
lemma ruJ:M 2 2 1 0 0 0 2 0 92 0 1:=R rfl
lemma ruK:M 2 2 1 0 0 0 2 0 94 0 0:=R rfl
lemma ruL:M 2 2 1 0 0 0 2 0 94 0 1:=R rfl
lemma ruM:M 2 2 1 0 0 0 2 0 96 0 0:=R rfl
lemma ruN:M 2 2 1 0 0 0 2 0 96 0 1:=R rfl
lemma ruO:M 2 2 1 0 0 0 2 0 98 0 0:=R rfl
lemma ruP:M 2 2 1 0 0 0 2 0 98 0 1:=R rfl
lemma ruQ:M 2 2 1 0 0 0 2 0 100 0 0:=R rfl
lemma ruR:M 2 2 1 0 0 0 2 0 100 0 1:=R rfl
lemma ruS:M 2 2 1 0 0 0 2 0 102 0 0:=R rfl
lemma ruT:M 2 2 1 0 0 0 2 0 102 0 1:=R rfl
lemma ruU:M 2 2 1 0 0 0 2 0 104 0 0:=R rfl
lemma ruV:M 2 2 1 0 0 0 2 0 104 0 1:=R rfl
lemma ruW:M 2 2 1 0 0 0 2 0 106 0 0:=R rfl
lemma ruX:M 2 2 1 0 0 0 2 0 106 0 1:=R rfl
lemma ruY:M 2 2 1 0 0 0 2 0 108 0 0:=R rfl
lemma ruZ:M 2 2 1 0 0 0 2 0 108 0 1:=R rfl
lemma ru0:M 2 2 1 0 0 0 2 0 110 0 0:=R rfl
lemma ru1:M 2 2 1 0 0 0 2 0 110 0 1:=R rfl
lemma ru2:M 2 2 1 0 0 0 2 0 112 0 0:=R rfl
lemma ru3:M 2 2 1 0 0 0 2 0 112 0 1:=R rfl
lemma ru4:M 2 2 1 0 0 0 2 0 114 0 0:=R rfl
lemma ru5:M 2 2 1 0 0 0 2 0 114 0 1:=R rfl
lemma ru6:M 2 2 1 0 0 0 2 0 116 0 0:=R rfl
lemma ru7:M 2 2 1 0 0 0 2 0 116 0 1:=R rfl
lemma ru8:M 2 2 1 0 0 0 2 0 118 0 0:=R rfl
lemma ru9:M 2 2 1 0 0 0 2 0 118 0 1:=R rfl
lemma rvA:M 3 2 1 0 0 0 3 0 120 0 0:=R rfl
lemma rvB:M 3 2 1 0 0 0 3 0 120 0 1:=R rfl
lemma rvC:M 2 2 1 0 0 0 2 0 123 0 0:=R rfl
lemma rvD:M 2 2 1 0 0 0 2 0 123 0 1:=R rfl
lemma rvE:M 2 2 1 0 0 0 2 0 125 0 0:=R rfl
lemma rvF:M 2 2 1 0 0 0 2 0 125 0 1:=R rfl
lemma rvG:M 2 2 1 0 0 0 2 0 127 0 0:=R rfl
lemma rvH:M 2 2 1 0 0 0 2 0 127 0 1:=R rfl
lemma rvI:M 2 2 1 0 0 0 2 0 129 0 0:=R rfl
lemma rvJ:M 2 2 1 0 0 0 2 0 129 0 1:=R rfl
lemma rvK:M 2 2 1 0 0 0 2 0 131 0 0:=R rfl
lemma rvL:M 2 2 1 0 0 0 2 0 131 0 1:=R rfl
lemma rvM:M 2 2 1 0 0 0 2 0 133 0 0:=R rfl
lemma rvN:M 2 2 1 0 0 0 2 0 133 0 1:=R rfl
lemma rvO:M 2 2 1 0 0 0 2 0 135 0 0:=R rfl
lemma rvP:M 2 2 1 0 0 0 2 0 135 0 1:=R rfl
lemma rvQ:M 2 2 1 0 0 0 2 0 137 0 0:=R rfl
lemma rvR:M 2 2 1 0 0 0 2 0 137 0 1:=R rfl
lemma rvS:M 3 2 1 0 0 0 3 0 139 0 0:=R rfl
lemma rvT:M 3 2 1 0 0 0 3 0 139 0 1:=R rfl
lemma rvU:M 2 2 1 0 0 0 2 0 142 0 0:=R rfl
lemma rvV:M 2 2 1 0 0 0 2 0 142 0 1:=R rfl
lemma rvW:M 3 2 1 0 0 0 3 0 144 0 0:=R rfl
lemma rvX:M 3 2 1 0 0 0 3 0 144 0 1:=R rfl
lemma rvY:M 2 2 1 0 0 0 2 0 147 0 0:=R rfl
lemma rvZ:M 2 2 1 0 0 0 2 0 147 0 1:=R rfl
lemma rv0:M 2 2 1 0 0 0 2 0 149 0 0:=R rfl
lemma rv1:M 2 2 1 0 0 0 2 0 149 0 1:=R rfl
lemma rv2:M 2 2 1 0 0 0 2 0 151 0 0:=R rfl
lemma rv3:M 2 2 1 0 0 0 2 0 151 0 1:=R rfl
lemma rv4:M 2 2 1 0 0 0 2 0 153 0 0:=R rfl
lemma rv5:M 2 2 1 0 0 0 2 0 153 0 1:=R rfl
lemma rv6:M 3 2 1 0 0 0 3 0 155 0 0:=R rfl
lemma rv7:M 3 2 1 0 0 0 3 0 155 0 1:=R rfl
lemma pKW:Aug 1 3 158 0 158 0 2:=matrix_leaf (by decide)
lemma pKX:Aug 1 5 158 0 316 0 3:=matrix_leaf (by decide)
lemma pKY:Aug 1 11 158 0 948 0 5:=matrix_leaf (by decide)
lemma pKZ:Aug 1 10 39 0 195 0 5:=matrix_leaf (by decide)
lemma pK0:Aug 1 10 20 0 100 0 5:=matrix_leaf (by decide)
abbrev pK1:=k (a pKZ pKZ) (k (a pK0 pK0) (k (a I8 I8) (F 2 iE (d (t yV yV) dD))))
abbrev pK2:=h c3 H6
abbrev pK3:=b (h g0 g0) (o g0 (o gL pK2))
abbrev pK4:=d (k pK1 pK1) (b (b (b poQ (o iW MP)) (b MR MR)) (b pK3 pK3))
abbrev rv8:=K 8 (y (y (y (e (e (e (e (e rr7 (i rr8 rr9)) (e (i rsA rsB) (e (i rsC rsD) (e (i rsE rsF) (e (i rsG rsH) (i rsI rsJ)))))) (e (e (i rsK rsL) (e (i rsM rsN) (i rsO rsP))) (e (e (i rsQ rsR) (i rsS rsT)) (e (i rsU rsV) (e (i rsW rsX) (e (i rsY rsZ) (e (i rs0 rs1) (i rs2 rs3)))))))) (e (e (e (i rs4 rs5) (i rs6 rs7)) (e (i rs8 rs9) (e (i rtA rtB) (e (i rtC rtD) (e (i rtE rtF) (i rtG rtH)))))) (e (e (i rtI rtJ) (e (i rtK rtL) (e (i rtM rtN) (i rtO rtP)))) (e (e (i rtQ rtR) (i rtS rtT)) (e (i rtU rtV) (e (i rtW rtX) (e (i rtY rtZ) (e (i rt0 rt1) (i rt2 rt3))))))))) (e (e (e (e (i rt4 rt5) (i rt6 rt7)) (e (i rt8 rt9) (e (i ruA ruB) (e (i ruC ruD) (e (i ruE ruF) (i ruG ruH)))))) (e (e (i ruI ruJ) (e (i ruK ruL) (e (i ruM ruN) (i ruO ruP)))) (e (e (i ruQ ruR) (i ruS ruT)) (e (i ruU ruV) (e (i ruW ruX) (e (i ruY ruZ) (e (i ru0 ru1) (i ru2 ru3)))))))) (e (e (e (i ru4 ru5) (e (i ru6 ru7) (i ru8 ru9))) (e (i rvA rvB) (e (i rvC rvD) (e (i rvE rvF) (e (i rvG rvH) (e (i rvI rvJ) (i rvK rvL))))))) (e (e (i rvM rvN) (e (i rvO rvP) (e (i rvQ rvR) (i rvS rvT)))) (e (e (i rvU rvV) (i rvW rvX)) (e (i rvY rvZ) (e (i rv0 rv1) (e (i rv2 rv3) (e (i rv4 rv5) (i rv6 rv7)))))))))) (N (U (V (U (a pKW pKW)))))) (N (U (V (U (a pKX pKX)))))) (N (U (V (U (a pKY pKY)))))) (N (U (V (U (B 4 pK4 pK4)))))
lemma pK5:Aug 1 8 10 0 48 4 0:=matrix_leaf (by decide)
abbrev pK6:=b (a pK5 pK5) g0
abbrev pK7:=d pK6 pK6
abbrev pK8:=d (b (b fM aM) cM) pK7
lemma jZ:Aug 1 19 21 0 209 10 0:=matrix_leaf (by decide)
abbrev P3:=a jZ jZ
abbrev nS:=a P3 P3
abbrev pK9:=a jZ nS
abbrev P4:=a pK9 pK9
lemma P5:Aug 1 21 41 0 410 0 11:=matrix_leaf (by decide)
abbrev P6:=a P5 P5
abbrev pLA:=a P6 P6
abbrev pLB:=a pLA pLA
lemma P7:Aug 1 21 81 0 810 0 11:=matrix_leaf (by decide)
abbrev P8:=a P7 P7
abbrev pLC:=a P8 P8
abbrev pLD:=a pLC pLC
abbrev pLE:=o aM IK
lemma rv9:Aug 1 2 42 0 0 42 0:=matrix_leaf (by decide)
lemma rwA:Aug 1 2 42 0 0 0 2:=matrix_leaf (by decide)
abbrev uF:=b cO a7
lemma pLF:Aug 1 5 79 0 237 0 2:=matrix_leaf (by decide)
lemma pLG:Aug 1 5 20 0 60 0 2:=matrix_leaf (by decide)
lemma rwB:Aug 1 4 8 0 0 8 0:=matrix_leaf (by decide)
lemma rwC:Aug 1 4 8 0 0 0 4:=matrix_leaf (by decide)
abbrev C5:=a rwB rwC
abbrev pLH:=o fO (g g1 C5)
abbrev pLI:=q (q (b (b y6 y6) (b (b pLE pLE) (g rv9 (g rwA uF)))) (k (a pLF pLF) (k Jm (k (a pLG pLG) (k qD (f Io Io)))))) (k I0 (k I1 (k I2 (F 2 I3 (r pLH pLH)))))
abbrev pLJ:=a r1 AL
abbrev C6:=a r1 (a pLJ pLJ)
abbrev P9:=c pnH (a AL (a r1 (a C6 C6)))
lemma uG:Aug 1 21 79 0 869 0 10:=matrix_leaf (by decide)
abbrev C7:=a uG uG
abbrev pLK:=a uG C7
abbrev pLL:=a uG (a pLK pLK)
abbrev Qa:=b pkD eL
lemma pLM:Aug 1 5 42 0 110 20 0:=matrix_leaf (by decide)
lemma pLN:Aug 1 12 42 0 264 20 0:=matrix_leaf (by decide)
abbrev pLO:=d (d (f q4 Qa) (a pLM pLM)) (a pLN pLN)
abbrev pLP:=a jZ P3
abbrev C8:=a pLP pLP
lemma uH:Aug 1 21 21 0 231 0 10:=matrix_leaf (by decide)
abbrev Qb:=a uH uH
abbrev pLQ:=a uH Qb
abbrev pLR:=a uH (a Qb Qb)
abbrev pLS:=z pLO (E 1 pLO (h (u (a pK8 C8) (a jZ (a C8 C8))) (a (a uH (a pLQ pLQ)) (a pLR (a (h (b (g i1 pqY) (g cW Cw)) pK7) pLR)))))
abbrev pLT:=c HF HF
abbrev Qc:=d pLT pLT
lemma C9:Aug 1 21 39 0 429 0 10:=matrix_leaf (by decide)
abbrev pLU:=a C9 (a C9 C9)
abbrev pLV:=a pLU pLU
lemma rwD:Aug 1 3 21 0 27 12 0:=matrix_leaf (by decide)
abbrev Qd:=c aZ aZ
abbrev pLW:=j Qd qX
abbrev pLX:=a (d (d (n rwD (j gW pLW)) (a J8 J9)) (a KR KS)) sE
abbrev Qe:=A 6 pLV (v pLX pLX)
abbrev Qf:=A 7 (a C9 pLV) Kx
abbrev Da:=B 7 Qe Qf
abbrev uI:=D 13 Da Da
abbrev pLY:=D 26 uI uI
abbrev pLZ:=D 14 Da (B 7 Qf Qf)
abbrev pL0:=D 27 pLZ pLZ
abbrev uJ:=C 26 uI uI
abbrev pL1:=B 52 uJ uJ
abbrev pL2:=a jZ (a nS nS)
lemma nT:Aug 1 19 42 0 418 20 0:=matrix_leaf (by decide)
lemma pL3:Aug 1 9 42 0 198 20 0:=matrix_leaf (by decide)
abbrev uK:=u b1 b1
abbrev hR:=a fK jF
abbrev pL4:=k (c tJ tJ) (k uK (H 1 tF hR))
abbrev pL5:=o k5 aG
abbrev pL6:=B 5 kW (B 5 kW pHU)
abbrev rwE:=B 19 nT (B 19 nT (B 19 nT (B 19 nT (C 10 (w pL3 (w pL3 (C 5 (k pL4 pL4) (k (n LV (s LV (s plJ ppF))) (b (k tN (z Cs (D 2 Cs (D 2 l5 pL5)))) Pp))))) (A 5 pL6 pL6)))))
abbrev pL7:=a jZ C8
abbrev pL8:=a pL7 pL7
abbrev pL9:=u pL8 pL8
abbrev pMA:=B 4 A2 Kt
abbrev pMB:=c pm3 A5
abbrev pMC:=D 5 pMB pMB
abbrev pMD:=D 20 (A 8 pMA pMA) (A 10 pMC pMC)
abbrev pME:=F 36 pMD pMD
lemma pMF:Aug 1 3 10 0 20 0 1:=matrix_leaf (by decide)
abbrev Qg:=a pMF pMF
abbrev pMG:=g g1 a2
abbrev pMH:=f Qg (b pwD pMG)
lemma pMI:Aug 1 5 10 0 40 0 1:=matrix_leaf (by decide)
abbrev Qh:=g g1 (h a9 a9)
abbrev pMJ:=f (a pMI pMI) (o r3 Qh)
abbrev pMK:=u (a (a (B 5 zT (q (q pnD (r pMH pMH)) (r pMJ pMJ))) MO) AH) PP
abbrev pML:=F 5 pMK pMK
abbrev pMM:=L 92 (B 72 (h (D 19 (b pL2 pL2) (B 19 (b nS nS) (B 19 (a nT nT) rwE))) (h pL9 pL9)) pME) (B 72 (F 10 pML pML) pME)
abbrev Qi:=F 52 uJ uJ
abbrev Qj:=A 104 Qi Qi
abbrev pMN:=B 208 Qj Qj
abbrev pMO:=A 208 (A 104 (F 52 (C 26 (D 13 (B 6 Qe Qe) Da) uI) uJ) Qi) Qj
abbrev pMP:=B 415 pMO pMO
lemma rJL:Aug 42 791 830 16601 0 0 0:=(U (combine (by decide) (K 7046 rkS (I 3487 (I 1655 (J 1076 (J 238 (I 290 (I 155 (I 70 (I 50 (I 25 rp5 (N Nr)) (N (U (D 25 Nr Nr)))) (N (U (C 30 (D 20 pwO pwO) (B 15 pw7 pw7))))) (N (U (A 65 (C 45 pxO pxO) (A 25 (C 20 pxT pxT) (A 25 (a pxV pxV) (F 10 (F 5 (F 5 Ny Ny) BY) (F 5 BY BY)))))))) (N (U (B 145 pzM pzM)))) (N (U (B 130 (C 54 pCC pCC) (C 65 pE4 pE4))))) (N (U (C 538 pIG pIG)))) (N (U (A 780 (C 464 (D 25 (A 144 (B 121 pI4 pI4) (B 72 pJD pJD)) (A 10 (A 10 (u (a (a pJF (h pJG pJG)) pJH) pJJ) (L 5 PQ PQ)) (A 5 pJL pJL))) (D 232 pJU pJU)) (F 390 pJ7 pJ7))))) (N (U (F 1268 (F 1113 (C 553 PZ PZ) (C 560 PZ (D 280 PY PY))) (F 636 (F 316 pKP pKP) (F 318 pKV pKV))))))) (K 1660 (K 832 (K 574 (K 212 (K 21 (J 8 (K 1 rv8 (N (U (V (U (b (b (W (a (a pK8 nS) P4) (c P4 P4)) (a (a P5 P6) (a pLB pLB))) (a (a P7 P8) (a pLD pLD)))))))) (N (U (V (g (B 4 pLI pLI) (b (b (W (a C6 (a (h fA po0) C6)) P9) (h P9 P9)) (c (a C7 C7) (a C7 (a uG (a pLL pLL)))))))))) (N (U (V (U (A 10 (F 5 (s pLS pLS) (a (a (a (B 5 z4 z3) pjV) (d MK MK)) Qc)) (a (B 10 (a z9 z9) (B 10 z9 (B 10 z8 pjX))) (h Qc Qc)))))))) (N (U (V (D 108 (A 52 pLY pLY) (A 54 pL0 pL0)))))) (N (U (V (C 366 (A 104 pL1 pL1) (A 183 pMM pMM)))))) (N (U (C 416 pMN pMN)))) (N (U (C 830 pMP pMP))))))
lemma pMQ:Aug 1 6 22 0 66 11 0:=matrix_leaf (by decide)
abbrev pMR:=a pMQ pMQ
lemma pMS:Aug 1 6 11 0 48 3 0:=matrix_leaf (by decide)
abbrev Db:=b pMR (b a0 (a pMS pMS))
lemma Qk:Aug 1 2 22 0 22 0 1:=matrix_leaf (by decide)
lemma Dc:Aug 1 2 22 0 22 11 0:=matrix_leaf (by decide)
abbrev nU:=c Qk Dc
abbrev Dd:=b pjS nU
abbrev De:=r Dd Dd
abbrev pMT:=q Dd De
lemma pMU:Aug 1 22 26 0 312 0 10:=matrix_leaf (by decide)
lemma pMV:Aug 1 11 26 0 156 0 5:=matrix_leaf (by decide)
abbrev pMW:=a OQ OQ
abbrev pMX:=h (a pMU pMU) (d (a pMV pMV) (d Cd pMW))
lemma Df:Aug 1 14 22 0 154 11 0:=matrix_leaf (by decide)
abbrev Dg:=a Df Df
lemma pMY:Aug 1 11 14 0 112 0 3:=matrix_leaf (by decide)
abbrev pMZ:=d (d pMT Db) (b Dg (h dJ (a pMY pMY)))
abbrev Ql:=A 6 (h (C 7 (d Db Db) (x pMT (q De De))) pMX) (v pMZ pMZ)
abbrev Qm:=B 13 Ql Ql
lemma pM0:Aug 1 11 14 0 42 0 8:=matrix_leaf (by decide)
abbrev pM1:=b (h (a pM0 pM0) dJ) Dg
abbrev Dh:=f mD mD
abbrev Qn:=b cA b4
abbrev pM2:=b Qn aQ
abbrev pM3:=h r0 b1
abbrev pM4:=b pM3 CH
abbrev Qo:=f pM4 pM4
lemma pM5:Aug 1 7 44 0 210 14 0:=matrix_leaf (by decide)
abbrev pM6:=d (x (f Dh pM2) (k Qo Qo)) (a pM5 pM5)
abbrev pM7:=B 7 pM1 (a pM6 pM1)
lemma Qp:Aug 1 7 11 0 21 8 0:=matrix_leaf (by decide)
abbrev pM8:=a Qp (a Qp Qp)
abbrev pM9:=h pM8 pM8
lemma Di:Aug 1 7 22 0 77 11 0:=matrix_leaf (by decide)
abbrev Qq:=a Di Di
abbrev Dj:=a Di Qq
abbrev pNA:=d Dj Dj
abbrev pNB:=a pNA pNA
lemma pNC:Aug 1 11 14 0 70 0 6:=matrix_leaf (by decide)
abbrev Dk:=b (h (a pNC pNC) dJ) Dg
abbrev Qr:=b hB hH
abbrev pND:=g cQ aP
abbrev Qs:=f iB pND
abbrev pNE:=f Qs Qs
lemma pNF:Aug 1 7 44 0 224 12 0:=matrix_leaf (by decide)
abbrev pNG:=a (d (x (f Dh Qr) (k pNE pNE)) (a pNF pNF)) Dk
abbrev pNH:=B 7 Dk pNG
abbrev Qt:=a pNG (a Dk Dk)
abbrev pNI:=D 14 (a pM7 (b (h (a pM9 pM9) KM) pNB)) (D 7 pNH Qt)
abbrev pNJ:=F 21 pNI pNI
abbrev pNK:=A 84 (B 52 (B 26 Ql Qm) (B 26 Qm Qm)) (A 42 pNJ pNJ)
abbrev pNL:=B 175 pNK pNK
lemma rwF:Aug 1 3 44 0 54 26 0:=matrix_leaf (by decide)
abbrev Qu:=b fE bU
lemma Qv:Aug 1 3 22 0 27 13 0:=matrix_leaf (by decide)
abbrev Qw:=a Qv Qv
abbrev pNM:=c Qw Qw
abbrev Dl:=a t5 Pq
abbrev pNN:=b Dl Dl
lemma Qx:Aug 1 8 44 0 184 21 0:=matrix_leaf (by decide)
abbrev pNO:=a Qx (a Qx Qx)
abbrev pNP:=l pM7 (d (a (d (s rwF (f (f Qn Qn) (f aB Qu))) (b pNM pNM)) (b pNN pNN)) (a pNO pNO))
abbrev pNQ:=B 10 pNP pNP
abbrev pNR:=h Dl Dl
abbrev pNS:=h (a pNR pNR) KM
lemma pNT:Aug 1 10 22 0 110 11 0:=matrix_leaf (by decide)
lemma pNU:Aug 1 10 11 0 80 3 0:=matrix_leaf (by decide)
abbrev pNV:=d De (b (a pNT pNT) (b cD (a pNU pNU)))
abbrev pNW:=B 2 pNV pNV
abbrev pNX:=D 8 (b pNS pNB) (B 4 pNW pNW)
lemma Qy:Aug 1 14 44 0 294 23 0:=matrix_leaf (by decide)
abbrev pNY:=a Qy Qy
abbrev Qz:=a Qy pNY
abbrev QA:=b Qa nU
abbrev QB:=t QA QA
lemma Dm:Aug 1 7 44 0 161 21 0:=matrix_leaf (by decide)
abbrev pNZ:=a Dm (a Dm Dm)
abbrev pN0:=c Dm (a pNZ pNZ)
lemma pN1:Aug 1 4 22 0 44 11 0:=matrix_leaf (by decide)
lemma pN2:Aug 1 4 11 0 32 3 0:=matrix_leaf (by decide)
abbrev pN3:=b (a pN1 pN1) (b gL (a pN2 pN2))
lemma pN4:Aug 1 9 44 0 189 23 0:=matrix_leaf (by decide)
lemma pN5:Aug 1 3 44 0 84 16 0:=matrix_leaf (by decide)
abbrev pN6:=a pN5 pN5
abbrev pN7:=f rP rP
abbrev pN8:=f pN7 pM2
abbrev pN9:=n (c pN3 pN3) (m pN4 (m pN4 (l pN6 (d pN8 pN6))))
lemma uL:Aug 1 21 44 0 441 23 0:=matrix_leaf (by decide)
lemma pOA:Aug 1 9 44 0 216 20 0:=matrix_leaf (by decide)
abbrev nV:=o aD aY
abbrev pOB:=b (b p4 aQ) (b nV bB)
lemma pOC:Aug 1 3 44 0 72 20 0:=matrix_leaf (by decide)
lemma pOD:Aug 1 6 44 0 144 20 0:=matrix_leaf (by decide)
abbrev pOE:=m uL (l (a pOA pOA) (d (d pOB (a pOC pOC)) (a pOD pOD)))
abbrev pOF:=a uL (a uL uL)
abbrev pOG:=E 6 (m pN9 pN9) (a (m pOE pOE) (a uL (a pOF pOF)))
abbrev Dn:=B 12 pOG pOG
abbrev Do:=L 24 Dn Dn
abbrev pOH:=A 48 Do Do
abbrev pOI:=C 413 (D 350 pNL pNL) (A 192 (F 96 (D 48 (B 37 (F 20 pNQ pNQ) (F 21 (C 8 pNX pNX) (C 14 (a (B 7 Qz (a (x (z QA QB) (q QB QB)) pNY)) (d pN0 pN0)) (D 7 Qt Qt)))) (F 24 Dn Dn)) (L 48 Do Do)) (D 96 pOH pOH))
lemma rwG:Aug 1 5 7 0 10 5 0:=matrix_leaf (by decide)
lemma QC:Aug 1 6 7 0 18 4 0:=matrix_leaf (by decide)
lemma Dp:Aug 1 2 7 0 4 5 0:=matrix_leaf (by decide)
abbrev uM:=T 1 cP r0
abbrev uN:=E 1 Dp uM
abbrev pOJ:=F 2 (a rwG tI) (B 2 QC (r uN uN))
lemma QD:Aug 1 3 22 0 18 16 0:=matrix_leaf (by decide)
abbrev Dq:=b hH hH
lemma Dr:Aug 1 14 22 0 126 13 0:=matrix_leaf (by decide)
abbrev pOK:=a (l (k pOJ pOJ) (n (a QD QD) (n QD (c (f q3 hB) Dq)))) (a Dr (a Dr Dr))
abbrev pOL:=A 7 pOK pOK
lemma QE:Aug 1 3 44 0 57 25 0:=matrix_leaf (by decide)
lemma rwH:Aug 1 2 22 0 14 15 0:=matrix_leaf (by decide)
abbrev pOM:=B 1 QE (b (t rwH Qa) (b cM cM))
abbrev QF:=b dC dC
lemma QG:Aug 1 5 44 0 125 19 0:=matrix_leaf (by decide)
abbrev pON:=l (t pOM pOM) (d (n QE (s QE (b (b puS dC) QF))) (a QG (a QG QG)))
abbrev pOO:=F 24 (C 7 pOL pNH) (C 10 pOL (B 5 pON pON))
lemma pOP:Aug 1 3 22 0 45 7 0:=matrix_leaf (by decide)
abbrev pOQ:=a pOP pOP
abbrev pOR:=q pOQ Qo
lemma QH:Aug 1 7 22 0 91 9 0:=matrix_leaf (by decide)
lemma pOS:Aug 1 11 14 0 56 0 7:=matrix_leaf (by decide)
abbrev QI:=h (a pOS pOS) dJ
abbrev pOT:=h QI QI
abbrev pOU:=a (v (B 4 Dr (q pOR pOR)) (d (n Qw (n Qv (b pLW (c dC dC)))) (a QH (a QH QH)))) (a pOT pOT)
abbrev QJ:=b Dj Dj
lemma rwI:Aug 1 7 44 0 154 22 0:=matrix_leaf (by decide)
abbrev Ds:=b hB aQ
abbrev pOV:=G 1 tN (a Ag c5)
abbrev pOW:=f pOV pOV
abbrev pOX:=c yC KC
abbrev Dt:=S 0 pOX pOX
lemma pOY:Aug 1 3 44 0 81 17 0:=matrix_leaf (by decide)
abbrev pOZ:=a pOY pOY
abbrev pO0:=f pN7 Ds
lemma uO:Aug 1 9 11 0 45 6 0:=matrix_leaf (by decide)
abbrev pO1:=a uO uO
abbrev Du:=a uO (a pO1 pO1)
abbrev pO2:=b Du Du
abbrev pO3:=F 10 (F 7 pOU pOU) (l (d (D 7 QJ (B 7 rwI (E 4 (f Dh Ds) (k pOW pOW)))) (b Dt Dt)) (n (a QJ QJ) (a (l pOZ (d pO0 pOZ)) (b pO2 pO2))))
abbrev pO4:=B 48 (A 45 pOO pOO) (A 24 pO3 pO3)
abbrev aX:=S 0 aK aK
abbrev cX:=b aX aW
abbrev QK:=b i0 aK
abbrev f0:=c bV bV
abbrev QL:=f cX (b QK f0)
lemma QM:Aug 1 4 14 0 28 0 2:=matrix_leaf (by decide)
abbrev nW:=a QM QM
abbrev pO5:=d aA nW
abbrev f1:=g a8 i3
abbrev QN:=h f1 f1
abbrev Dv:=o b5 QN
abbrev uP:=d b5 b5
abbrev nX:=W a8 uP
abbrev uQ:=p a8 nR
abbrev eX:=p a8 uQ
abbrev pO6:=b nX eX
abbrev pO7:=d (t QL QL) (b (b pO5 pO5) (b Dv pO6))
abbrev f2:=S 0 (Z 2 0 0 (U (V (U gN))) aI) a2
abbrev nY:=b eC aT
abbrev j0:=j bU nY
abbrev j1:=b b4 bJ
abbrev pO8:=j dJ (d (l f2 j0) (d j1 j1))
abbrev QO:=b iW iW
lemma QP:Aug 1 2 11 1 10 0 0:=matrix_leaf (by decide)
abbrev pO9:=t QP QP
lemma rwJ:Aug 1 5 11 0 0 0 5:=matrix_leaf (by decide)
lemma rwK:Aug 1 5 11 0 0 11 0:=matrix_leaf (by decide)
abbrev QQ:=a rwJ rwK
abbrev pPA:=X 20 0 0 (V iU) iU
lemma rwL:Aug 1 2 8 0 2 7 0:=matrix_leaf (by decide)
lemma QR:Aug 1 4 8 0 24 0 1:=matrix_leaf (by decide)
lemma pPB:Aug 1 4 8 0 24 2 0:=matrix_leaf (by decide)
abbrev pPC:=a QR pPB
abbrev pPD:=b (b pPA (g rwL pPC)) Mc
lemma rwM:Aug 1 5 30 0 120 0 1:=matrix_leaf (by decide)
lemma rwN:Aug 1 5 30 0 120 6 0:=matrix_leaf (by decide)
abbrev f3:=S 0 i0 aK
abbrev Dw:=S 0 bD a6
abbrev QS:=T 1 aK Dw
abbrev uR:=f aW QS
abbrev b7:=S 0 eS a2
abbrev nZ:=b aW b7
abbrev n0:=b cX nZ
abbrev QT:=T 1 aK (b bD a6)
abbrev Dx:=f aW QT
abbrev Dy:=b aW f2
abbrev QU:=b Dx Dy
abbrev pPE:=j (g (f (b f3 aW) uR) (c n0 n0)) (z QU (t QU QU))
lemma pPF:Aug 1 2 14 0 28 0 0:=matrix_leaf (by decide)
abbrev pPG:=b cI (c pPF pPF)
lemma pPH:Aug 1 2 29 0 56 1 0:=matrix_leaf (by decide)
abbrev uS:=b pPG (c pPH pPH)
lemma pPI:Aug 1 2 58 0 100 8 0:=matrix_leaf (by decide)
abbrev QV:=b uS (c pPI pPI)
abbrev uT:=b bQ d7
abbrev pPJ:=b aA uT
abbrev pPK:=b a1 pPJ
abbrev n1:=b aA (b aY aC)
abbrev QW:=C 10 (A 11 (q pO7 pO7) (A 5 (l pO8 pO8) (h (C 5 QO (C 5 (c Dc Dc) (b (E 4 QP (q pO9 pO9)) QQ))) (h K1 K1)))) (C 5 (C 5 (b (b pPD pPD) (b (b (b pPA mK) Mc) (a rwM rwN))) pPE) (C 5 (g QV (b pPK (b n1 n1))) pPE))
abbrev QX:=d Dt Dt
lemma eY:Aug 1 3 22 0 33 11 0:=matrix_leaf (by decide)
abbrev Dz:=a eY eY
lemma QY:Aug 1 4 22 0 22 0 3:=matrix_leaf (by decide)
lemma pPL:Aug 1 2 11 0 16 3 0:=matrix_leaf (by decide)
abbrev n2:=b (c pPL pPL) (b bA qY)
abbrev pPM:=a QY (d n2 n2)
abbrev pPN:=g eY (g eY (g eY (g eY pPM)))
abbrev DA:=a QO QO
abbrev pPO:=b k6 aC
abbrev n3:=b mI dQ
lemma pPP:Aug 1 2 22 1 21 0 0:=matrix_leaf (by decide)
abbrev pPQ:=d (t pPP pPP) Dz
abbrev uU:=a Di (a Qq Qq)
lemma pPR:Aug 1 3 22 0 51 5 0:=matrix_leaf (by decide)
abbrev QZ:=h b1 b1
abbrev pPS:=b pM3 QZ
abbrev pPT:=c (q (a pPR pPR) (f pPS pPS)) uU
lemma DB:Aug 1 15 22 0 165 11 0:=matrix_leaf (by decide)
abbrev pPU:=a DB (a DB DB)
abbrev pPV:=h (q pPT pPT) (a DB (a pPU pPU))
abbrev pPW:=A 8 (A 7 (h QX QX) (F 7 (a (d (c Dz Dz) (g Dz pPN)) (d DA DA)) (g (D 4 (n eY (n eY (b (s lP pPO) n3))) (B 2 pPQ pPQ)) (c uU uU)))) (A 4 pPV pPV)
abbrev pPX:=B 80 QW (B 55 QW (B 30 QW (C 15 pPW pPW)))
abbrev pPY:=A 210 (B 138 pO4 pO4) (B 105 pPX pPX)
lemma rwO:Aug 1 2 28 0 10 23 0:=matrix_leaf (by decide)
abbrev Q0:=d eS eS
abbrev pPZ:=b Q0 dN
lemma Q1:Aug 1 5 29 0 87 0 2:=matrix_leaf (by decide)
abbrev uV:=a Q1 Q1
abbrev uW:=b fW aK
abbrev DC:=f cX (b uW f0)
abbrev pP0:=t DC DC
abbrev pP1:=z DC pP0
lemma rwP:Aug 1 2 57 0 10 52 0:=matrix_leaf (by decide)
abbrev pP2:=d aX aX
abbrev Q2:=d aX pP2
abbrev uX:=a OS OS
abbrev Q3:=b Q2 uX
abbrev pP3:=b eV aL
abbrev pP4:=q (l (b (g rwO (b pPZ pPZ)) uV) pP1) (d (z rwP pP0) (b Q3 (d pP3 pP3)))
lemma rwQ:Aug 1 4 11 0 0 11 0:=matrix_leaf (by decide)
lemma rwR:Aug 1 4 11 0 0 0 4:=matrix_leaf (by decide)
abbrev Q4:=a rwQ rwR
abbrev pP5:=b H9 aI
abbrev pP6:=k Q4 (r pP5 pP5)
lemma pP7:Aug 1 7 44 0 168 20 0:=matrix_leaf (by decide)
lemma pP8:Aug 1 14 44 0 336 20 0:=matrix_leaf (by decide)
lemma rwS:Aug 1 2 22 0 18 13 0:=matrix_leaf (by decide)
abbrev Q5:=b H4 bS
lemma pP9:Aug 1 8 44 0 192 20 0:=matrix_leaf (by decide)
lemma pQA:Aug 1 16 44 0 384 20 0:=matrix_leaf (by decide)
lemma pQB:Aug 1 22 114 0 1140 0 12:=matrix_leaf (by decide)
lemma pQC:Aug 1 11 114 0 570 0 6:=matrix_leaf (by decide)
lemma rwT:Aug 1 2 114 0 0 114 0:=matrix_leaf (by decide)
lemma rwU:Aug 1 2 114 0 0 0 2:=matrix_leaf (by decide)
abbrev DD:=b a1 d1
abbrev uY:=b pEH DD
lemma pQD:Aug 1 6 114 0 342 0 3:=matrix_leaf (by decide)
abbrev Q6:=d (a pQB pQB) (d (a pQC pQC) (d (g rwT (g rwU uY)) (a pQD pQD)))
abbrev Q7:=a Q6 Q6
abbrev pQE:=a Q7 Q7
abbrev pQF:=a (a (A 9 (C 5 pP4 pP4) (F 2 (d (d (x pOB (k pP6 pP6)) (a pP7 pP7)) (a pP8 pP8)) (d (d (k (g Dc (b l1 l1)) (z rwS (f Q5 Q5))) (a pP9 pP9)) (a pQA pQA)))) Q6) pQE
lemma f4:Aug 1 11 57 0 285 0 6:=matrix_leaf (by decide)
abbrev DE:=a f4 f4
abbrev j2:=a f4 DE
abbrev pQG:=b j2 j2
abbrev Q8:=a pQG pQG
lemma rwV:Aug 1 6 114 0 0 114 0:=matrix_leaf (by decide)
lemma rwW:Aug 1 6 114 0 0 0 6:=matrix_leaf (by decide)
abbrev pQH:=c uY uY
lemma Q9:Aug 1 6 57 0 171 0 3:=matrix_leaf (by decide)
abbrev pQI:=a Q9 (a Q9 Q9)
abbrev pQJ:=b pQI pQI
abbrev pQK:=d (d Q8 Q8) (d Q8 (c (a rwV (a rwW (g uY pQH))) (c pQJ pQJ)))
abbrev DF:=b ppV aQ
abbrev pQL:=b qI fC
abbrev pQM:=r pQL pQL
lemma pQN:Aug 1 7 44 0 217 13 0:=matrix_leaf (by decide)
abbrev pQO:=a (d (x (f Dh DF) (k pQM pQM)) (a pQN pQN)) (b QI Dg)
abbrev Ra:=C 7 pQO pQO
lemma pQP:Aug 1 2 15 0 20 5 0:=matrix_leaf (by decide)
lemma pQQ:Aug 1 2 6 0 10 1 0:=matrix_leaf (by decide)
abbrev Rb:=c pQQ pQQ
abbrev uZ:=b Rb eI
abbrev pQR:=b (c pQP pQP) uZ
lemma n4:Aug 1 2 8 1 7 0 0:=matrix_leaf (by decide)
abbrev pQS:=c n4 zL
abbrev n5:=T 1 aK pQS
abbrev Rc:=S 0 b7 b7
abbrev hS:=W b0 OW
abbrev pQT:=b hS pCX
lemma Rd:Aug 1 2 30 0 30 0 1:=matrix_leaf (by decide)
lemma rwX:Aug 1 2 30 0 30 15 0:=matrix_leaf (by decide)
abbrev pQU:=c Rd rwX
abbrev DG:=h t9 bS
abbrev u0:=b (g fV aK) aC
lemma pQV:Aug 1 4 22 0 68 5 0:=matrix_leaf (by decide)
abbrev DH:=E 1 i1 Dw
abbrev pQW:=F 1 pqQ (d DH h9)
abbrev DI:=c f2 f2
lemma pQX:Aug 1 7 15 0 84 3 0:=matrix_leaf (by decide)
lemma pQY:Aug 1 7 11 0 56 3 0:=matrix_leaf (by decide)
abbrev j3:=o g6 aT
abbrev u1:=E 1 l0 j3
lemma pQZ:Aug 1 22 30 0 300 0 12:=matrix_leaf (by decide)
abbrev pQ0:=h Ps Ps
abbrev pQ1:=h pQ0 pQ0
lemma rwY:Aug 1 2 44 0 15 37 0:=matrix_leaf (by decide)
lemma rwZ:Aug 1 2 22 0 8 18 0:=matrix_leaf (by decide)
lemma rw0:Aug 1 2 12 0 2 11 0:=matrix_leaf (by decide)
abbrev Re:=b cA aC
abbrev pQ2:=b JV JV
lemma u2:Aug 1 5 44 0 120 20 0:=matrix_leaf (by decide)
lemma rw1:Aug 1 3 22 1 42 0 0:=matrix_leaf (by decide)
abbrev Rf:=b qK ppM
abbrev Rg:=a nD fZ
abbrev pQ3:=c rw1 (b Rf Rg)
lemma Rh:Aug 1 11 29 0 145 0 6:=matrix_leaf (by decide)
abbrev pQ4:=a Rh Rh
abbrev DJ:=a Rh (a pQ4 pQ4)
abbrev pQ5:=d DJ DJ
abbrev pQ6:=b DJ DJ
abbrev pQ7:=d pQ6 pQ6
lemma rw2:Aug 1 3 44 0 21 37 0:=matrix_leaf (by decide)
abbrev pQ8:=m rw2 pN8
lemma u3:Aug 1 3 44 0 69 21 0:=matrix_leaf (by decide)
abbrev pQ9:=a u3 u3
lemma Ri:Aug 1 7 44 0 147 23 0:=matrix_leaf (by decide)
lemma u4:Aug 1 29 44 0 609 23 0:=matrix_leaf (by decide)
abbrev Rj:=a u4 u4
abbrev Rk:=a u4 Rj
lemma rw3:Aug 1 2 44 0 28 30 0:=matrix_leaf (by decide)
abbrev pRA:=t u3 (t rw3 Dd)
abbrev pRB:=C 5 Qz (l (r pRA pRA) (b (d (b Iv n3) (b L8 L8)) (g eY pPN)))
abbrev pRC:=A 10 (h (d (d (d pQ8 (c pQ9 pQ9)) (a Ri (a Ri Ri))) Qz) Rk) (F 5 pRB pRB)
lemma DK:Aug 1 11 14 0 77 7 0:=matrix_leaf (by decide)
abbrev pRD:=a DK dJ
lemma dR:Aug 1 2 14 0 14 7 0:=matrix_leaf (by decide)
abbrev bW:=c NC dR
abbrev u5:=c bW cI
abbrev pRE:=g cI (d u5 u5)
abbrev pRF:=b gM aP
abbrev Rl:=r l2 l2
abbrev Rm:=x pRF (k Rl Rl)
lemma pRG:Aug 1 7 12 0 49 5 0:=matrix_leaf (by decide)
abbrev Rn:=c (B 7 (h pRD pRD) (B 7 Df (B 7 Df (F 7 pRE (h Rm (a pRG pRG)))))) QX
lemma pRH:Aug 1 3 7 0 15 2 0:=matrix_leaf (by decide)
abbrev Ro:=h aF iC
lemma pRI:Aug 1 7 11 0 49 4 0:=matrix_leaf (by decide)
abbrev pRJ:=h (h (d uM (a pRH pRH)) Ro) (a pRI pRI)
abbrev pRK:=a (F 1 pRJ pRJ) (d uU uU)
abbrev pRL:=F 4 Rn (D 2 pRK pRK)
lemma f5:Aug 1 29 44 0 551 25 0:=matrix_leaf (by decide)
abbrev pRM:=a f5 f5
lemma rw4:Aug 1 7 44 0 133 25 0:=matrix_leaf (by decide)
abbrev DL:=b k6 eA
abbrev pRN:=l DL DL
abbrev pRO:=E 6 fV pRN
lemma pRP:Aug 1 4 22 0 44 0 2:=matrix_leaf (by decide)
abbrev Rp:=B 7 rw4 (b (A 7 sJ (G 7 i3 pRO)) (d a7 (a pRP pRP)))
lemma rw5:Aug 1 8 44 0 152 25 0:=matrix_leaf (by decide)
abbrev j4:=W b0 b1
lemma pRQ:Aug 1 7 8 0 28 4 0:=matrix_leaf (by decide)
abbrev pRR:=h (F 1 j4 j4) (a pRQ pRQ)
abbrev pRS:=k pRR pRR
lemma rw6:Aug 1 15 22 0 150 12 0:=matrix_leaf (by decide)
lemma pRT:Aug 1 5 15 0 50 5 0:=matrix_leaf (by decide)
abbrev u6:=d bU bU
abbrev Rq:=h eH m4
abbrev Rr:=j u6 Rq
lemma DM:Aug 1 3 15 0 15 10 0:=matrix_leaf (by decide)
lemma n6:Aug 1 3 15 0 15 0 2:=matrix_leaf (by decide)
abbrev Rs:=a DM n6
lemma pRU:Aug 1 6 15 0 60 5 0:=matrix_leaf (by decide)
abbrev pRV:=a t6 (a CT CT)
abbrev pRW:=a (a (B 5 rw6 (F 2 (l (a pRT pRT) Rr) (d (d (k eS (S 1 bD bD)) Rs) (a pRU pRU)))) (h Pu Pu)) (h pRV pRV)
abbrev pRX:=C 10 (A 7 Rn Rn) (A 5 pRW pRW)
abbrev rw7:=B 99 (B 26 (b (h (C 8 (b pQ1 pQ1) (C 5 (c (n rwY (f (z rwZ (k eW IA)) (f lD (E 1 rw0 Re)))) (b pQ2 pQ2)) (E 5 u2 (E 5 u2 (E 5 u2 (D 5 u2 (B 5 u2 (D 2 pO0 (f pQ3 pQ3))))))))) (h pQ5 pQ5)) (d pQ7 pQ7)) (B 13 pRC pRC)) (A 48 (F 29 (F 11 pRL pRL) (B 29 (a f5 (a pRM pRM)) (B 29 f5 (B 29 f5 (B 29 f5 (B 29 f5 (B 29 f5 (B 29 f5 (C 15 (C 7 Rp Rp) (C 8 Rp (B 8 rw5 (A 4 pRS pRS)))))))))))) (F 24 pRX pRX))
lemma n7:Aug 1 27 44 0 621 21 0:=matrix_leaf (by decide)
abbrev Rt:=a n7 n7
abbrev pRY:=a n7 Rt
abbrev Ru:=a pRY pRY
lemma Rv:Aug 1 13 44 0 299 21 0:=matrix_leaf (by decide)
abbrev Rw:=n u3 (n u3 pQ8)
lemma rw8:Aug 1 4 44 0 92 21 0:=matrix_leaf (by decide)
abbrev pRZ:=k (a l1 l1) (t KJ KJ)
abbrev Rx:=r bD bD
abbrev Ry:=t zW zW
lemma rw9:Aug 1 10 14 0 70 0 5:=matrix_leaf (by decide)
lemma Rz:Aug 1 10 14 0 70 7 0:=matrix_leaf (by decide)
lemma pR0:Aug 1 4 14 0 28 7 0:=matrix_leaf (by decide)
abbrev RA:=a pR0 QM
lemma pR1:Aug 1 11 14 0 84 0 5:=matrix_leaf (by decide)
abbrev pR2:=h dJ (a pR1 pR1)
abbrev pR3:=a (a (F 7 pRE (F 4 (n fR (f (F 2 qB Rx) u1)) (q Ry Ry))) (h (a rw9 Rz) (d RA (g bW (g bW u5))))) (a pR2 pR2)
abbrev pR4:=B 27 (a n7 Ru) (C 14 (B 13 Rv (B 13 Rv (B 13 Rv (C 7 (s Rw Rw) (D 4 Rw (E 4 rw8 (k pRZ pRZ))))))) (A 7 pR3 pR3))
abbrev pR5:=a u4 (a Rj Rj)
abbrev pR6:=a pR5 pR5
abbrev pR7:=d (b eN fC) pOQ
lemma pR8:Aug 1 8 44 0 240 14 0:=matrix_leaf (by decide)
abbrev pR9:=a (C 7 (d (f pR7 pR7) (a pR8 pR8)) pM6) (a n7 (a Rt Rt))
abbrev pSA:=D 27 (w pR9 pR9) pR4
abbrev rxA:=A 250 (D 57 (B 19 pQF pQF) (B 57 (a pQK pQK) (a (a (A 29 (F 14 Ra Ra) (F 15 Ra (a (F 5 (C 5 (l (D 2 pQR (f n5 QT)) (l Rc (f (r n5 n5) (f dN pQT)))) (C 5 (g pQU (c pQU pQR)) (k (j pkK DG) (r u0 u0)))) (F 2 (q (d Qr (a pQV pQV)) (f pQW pQW)) (F 2 (d DI (a pQX pQX)) (F 2 (a pQY pQY) (F 2 pqR (F 1 u1 u1)))))) (h (a pQZ pQZ) (d poY AT))))) Q7) pQE))) (D 117 rw7 (A 90 (h (D 27 (a n7 (a Ru Ru)) pR4) (a (a u4 (a Rk Rk)) (a pR6 pR6))) (F 45 pSA pSA)))
lemma pSB:Aug 1 2 29 0 48 5 0:=matrix_leaf (by decide)
abbrev DN:=b puZ aY
abbrev pSC:=b DN aA
abbrev pSD:=o g6 aH
abbrev n8:=f aY pSD
abbrev DO:=f aA n8
abbrev pSE:=f CZ CZ
abbrev pSF:=k b4 pSE
abbrev pSG:=k aA pSF
abbrev pSH:=k pSC pSG
abbrev pSI:=c (B 8 j2 (B 8 f4 (C 6 (z (b pPG (c pSB pSB)) (f pSC DO)) (l pSH pSH)))) (a f4 (a j2 j2))
abbrev pSJ:=C 8 pSI pSI
lemma RB:Aug 1 2 57 0 57 0 1:=matrix_leaf (by decide)
lemma u7:Aug 1 2 28 0 28 14 0:=matrix_leaf (by decide)
abbrev RC:=c dR dR
abbrev RD:=b RC hJ
abbrev RE:=b (c u7 u7) RD
abbrev pSK:=d RE RE
lemma RF:Aug 1 2 28 0 14 21 0:=matrix_leaf (by decide)
lemma rxB:Aug 1 4 28 0 56 14 0:=matrix_leaf (by decide)
lemma RG:Aug 1 4 28 0 56 0 2:=matrix_leaf (by decide)
lemma pSL:Aug 1 5 14 0 56 0 1:=matrix_leaf (by decide)
abbrev u8:=b b1 b1
abbrev RH:=g g1 u8
abbrev u9:=b uM aK
abbrev DP:=b u9 aX
abbrev pSM:=t DP DP
abbrev pSN:=z DP pSM
abbrev pSO:=j b4 nY
abbrev pSP:=D 7 (a f4 (a f4 (a f4 (a f4 (g RB (d RE (d pSK pSK))))))) (B 7 j2 (a (C 6 (f (g RF (a rxB RG)) (f (a pSL pSL) (f nG (g n4 RH)))) (j pSN (d (j jG pSO) pPJ))) DE))
abbrev DQ:=o CZ a9
abbrev pSQ:=k (b (b DQ dN) nW) (t Dx Dx)
lemma rxC:Aug 1 2 57 0 12 51 0:=matrix_leaf (by decide)
abbrev pSR:=j c1 DG
abbrev pSS:=a DE DE
abbrev pST:=c (a (C 6 pSQ (E 6 rxC (j (d (b sW aA) (b aA m2)) (j uX pSR)))) j2) (a pSS pSS)
abbrev pSU:=C 32 (A 16 pSJ pSJ) (C 18 (A 7 pSP pSP) (A 9 pST pST))
abbrev pSV:=B 64 pSU pSU
abbrev pSW:=a iQ iQ
abbrev pSX:=W (Z 12 0 0 (U (V (U iP))) (c pSW pSW)) pj8
abbrev pSY:=p qU pBZ
abbrev pSZ:=W pSY (c Bd Bd)
abbrev pS0:=s (h pSX pSX) (O 3 pSZ (a (m uO (m uO pgS)) Du))
abbrev pS1:=L 3 pS0 pS0
abbrev pS2:=F 6 pS1 pS1
abbrev vA:=b mY mY
lemma rxD:Aug 1 14 18 0 0 18 0:=matrix_leaf (by decide)
lemma rxE:Aug 1 14 18 0 0 0 14:=matrix_leaf (by decide)
abbrev pS3:=b AB AB
lemma DR:Aug 1 9 11 0 54 5 0:=matrix_leaf (by decide)
abbrev pS4:=a DR (a DR DR)
abbrev pS5:=a DR (a pS4 pS4)
abbrev pS6:=h pS5 pS5
abbrev RI:=S 0 cS h6
abbrev pS7:=b h6 h6
abbrev RJ:=b RI pS7
abbrev pS8:=c RJ RJ
abbrev pS9:=d pCS pS8
abbrev DS:=c eA eA
lemma DT:Aug 1 5 7 0 20 3 0:=matrix_leaf (by decide)
abbrev pTA:=a DT DT
abbrev pTB:=a (O 1 fB LP) pTA
abbrev pTC:=p (H 1 (u sI DS) pTB) (a Bk Af)
abbrev pTD:=B 1 pTC pTC
abbrev pTE:=B 4 (h (h Jo k4) pS9) (F 2 pTD pTD)
abbrev pTF:=Z 6 0 0 (U (V (U eB))) h6
lemma n9:Aug 1 3 12 0 18 6 0:=matrix_leaf (by decide)
abbrev pTG:=f nP (g q6 (a n9 n9))
lemma RK:Aug 1 5 22 0 55 11 0:=matrix_leaf (by decide)
abbrev RL:=a RK RK
abbrev pTH:=a RL RL
abbrev RM:=B 2 (h (W (c (o LP cH) (p pTF (W dE aV))) pSZ) (h (c k3 (a k3 Pp)) Du)) (D 2 (c DA DA) (a (r pTG pTG) (c pTH pTH)))
abbrev DU:=a RK RL
lemma RN:Aug 1 3 22 0 21 15 0:=matrix_leaf (by decide)
abbrev pTI:=l (c DU DU) (n DU (c (n RN (s RN (m RN (f IA hB)))) DU))
abbrev pTJ:=a jJ Px
lemma rxF:Aug 1 3 15 0 3 14 0:=matrix_leaf (by decide)
abbrev pTK:=b aU cN
abbrev pTL:=a rxF pTK
abbrev pTM:=A 9 (v RM RM) (F 6 RM (m pTI (m (h pS9 (d pTJ (c pTL pTL))) pTI)))
abbrev RO:=b (b mS fY) BM
abbrev pTN:=t RO RO
lemma pTO:Aug 1 3 26 0 78 0 0:=matrix_leaf (by decide)
lemma pTP:Aug 1 8 11 0 48 5 0:=matrix_leaf (by decide)
abbrev RP:=b g0 (a pTP pTP)
abbrev pTQ:=d pjN RP
abbrev pTR:=d RP RP
abbrev DV:=h (B 1 pTQ pTQ) (a pTR pTR)
abbrev pTS:=B 2 DV DV
lemma oA:Aug 1 2 15 0 6 12 0:=matrix_leaf (by decide)
abbrev pTT:=a jJ (g oA DI)
lemma pTU:Aug 1 7 15 0 0 0 7:=matrix_leaf (by decide)
lemma rxG:Aug 1 7 15 0 0 15 0:=matrix_leaf (by decide)
abbrev pTV:=a pTU rxG
abbrev pTW:=d (c pTT pTT) (a pTU (a pTV pTV))
lemma rxH:Aug 1 3 13 0 15 8 0:=matrix_leaf (by decide)
lemma rxI:Aug 1 13 15 0 15 0 12:=matrix_leaf (by decide)
lemma rxJ:Aug 1 3 15 0 0 0 3:=matrix_leaf (by decide)
lemma rxK:Aug 1 3 15 0 0 15 0:=matrix_leaf (by decide)
abbrev bX:=a rxJ rxK
abbrev RQ:=g bV pz9
abbrev DW:=Z 1 0 0 (V (U m9)) (U (V (U m9)))
abbrev pTX:=b aT bJ
abbrev RR:=p bF N9
lemma DX:Aug 1 11 15 0 90 0 5:=matrix_leaf (by decide)
abbrev pTY:=a DX (a DX DX)
abbrev pTZ:=p e7 yQ
abbrev pT0:=c g8 bQ
abbrev pT1:=c dZ rY
abbrev pT2:=f (c (b pTZ pTZ) (b pT0 pT0)) (f (a bO IW) (c (b hS yQ) pT1))
abbrev pT3:=b dX eR
abbrev pT4:=d pT3 pT3
lemma pT5:Aug 1 3 13 0 36 1 0:=matrix_leaf (by decide)
abbrev pT6:=a pT5 pT5
abbrev pT7:=c pT6 pT6
abbrev DY:=d pT7 pT7
abbrev pT8:=a (g (f puY jQ) (b pT4 pT4)) (b DY DY)
abbrev pT9:=A 5 (m (h pTW pTW) (h (a (v (d m7 m7) (l m7 (g (s rxH pEJ) m7))) (a rxI (d bX (d f0 RQ)))) (g (o DW (g pTX pGL)) (a RR RR)))) (D 5 (b (W (a t5 sJ) (c Pr Pr)) (a DX (a pTY pTY))) (s (t pT2 pT2) pT8))
abbrev pUA:=D 16 (B 8 (B 4 (l (d pTN (b (b Oz CE) (d aE (a pTO pTO)))) (d (z RO pTN) (b (b (d hG hG) kX) pMW))) (k DV DV)) (A 4 pTS pTS)) (D 8 pT9 pT9)
abbrev pUB:=A 66 (C 30 (A 9 (D 12 pS2 pS2) (L 8 (W (a (h (d (b pGO hC) vA) MP) pNS) (u (a (a rxD (a rxE (g bR (d r2 r2)))) (d pS3 pS3)) (c pS6 pS6))) (L 4 pTE pTE))) (D 15 pTM pTM)) (F 33 pUA pUA)
abbrev pUC:=A 258 (C 128 pSV pSV) (C 129 pUB pUB)
abbrev pUD:=A 2345 (F 1113 pOI pOI) (C 1028 (C 345 (D 486 pPY pPY) rxA) (B 514 pUC pUC))
lemma rJM:Aug 44 416 457 9142 0 0 0:=C 4571 pUD pUD
lemma eZ:Aug 1 27 46 0 513 27 0:=matrix_leaf (by decide)
lemma rxL:Aug 1 6 46 0 114 27 0:=matrix_leaf (by decide)
abbrev vB:=a iT iT
abbrev vC:=v yE eH
abbrev pUE:=j vB (b vC iS)
lemma j5:Aug 1 7 46 0 133 27 0:=matrix_leaf (by decide)
abbrev DZ:=b cT bQ
abbrev RS:=F 1 jN jN
lemma pUF:Aug 1 4 18 0 36 0 2:=matrix_leaf (by decide)
abbrev RT:=d bR (a pUF pUF)
abbrev D0:=B 7 j5 (b (A 7 sJ (x DZ (k RS RS))) (o f1 RT))
abbrev pUG:=C 14 (C 7 (B 6 rxL (j pUE pUE)) D0) (C 7 D0 D0)
abbrev pUH:=B 27 eZ (B 27 eZ (B 27 eZ pUG))
abbrev pUI:=B 27 eZ pUH
abbrev RU:=B 27 eZ pUI
abbrev D1:=B 27 eZ RU
abbrev pUJ:=E 7 j5 (D 7 j5 (B 7 j5 (B 7 j5 (B 7 j5 (B 7 j5 D0)))))
abbrev RV:=D 7 pUJ pUJ
abbrev pUK:=C 14 RV RV
abbrev vD:=F 28 D1 pUK
lemma rxM:Aug 1 2 46 0 42 25 0:=matrix_leaf (by decide)
abbrev pUL:=b Q5 AQ
lemma pUM:Aug 1 8 46 0 200 21 0:=matrix_leaf (by decide)
abbrev pUN:=b (j aQ pRF) (b nV aR)
abbrev pUO:=h jN eA
abbrev pUP:=k Q4 (f pUO pUO)
lemma pUQ:Aug 1 7 46 0 175 21 0:=matrix_leaf (by decide)
lemma pUR:Aug 1 14 46 0 350 21 0:=matrix_leaf (by decide)
abbrev pUS:=b bY sF
abbrev D2:=d sW m2
abbrev pUT:=v (h (d jX jX) (d pUS pUS)) (d D2 (b u6 u6))
abbrev pUU:=F 6 (C 7 (d (z rxM (f pUL pUL)) (a pUM pUM)) (d (x pUN (k pUP pUP)) (a pUQ pUQ))) (C 6 (a pUR pUR) (j pUT pUT))
lemma D3:Aug 1 46 55 0 1045 0 27:=matrix_leaf (by decide)
abbrev RW:=a D3 D3
abbrev pUV:=B 85 (B 55 vD vD) (B 30 vD (a (B 15 pUU pUU) (a D3 (a RW RW))))
abbrev RX:=a eZ eZ
abbrev D4:=a eZ RX
abbrev pUW:=a eZ (a D4 D4)
abbrev RY:=c eI eI
abbrev pUX:=h RY eX
abbrev D5:=j aG gM
abbrev hT:=p aS aC
abbrev RZ:=b D5 hT
abbrev pUY:=b dZ dZ
abbrev pUZ:=d RZ pUY
abbrev pU0:=d dZ dZ
abbrev pU1:=v (h pUX pUX) (d pUZ (b pU0 pU0))
lemma pU2:Aug 1 3 46 0 81 19 0:=matrix_leaf (by decide)
abbrev pU3:=a pU2 pU2
abbrev j6:=f j3 j3
abbrev pU4:=k aQ j6
abbrev pU5:=b mD eE
lemma pU6:Aug 1 9 46 0 243 19 0:=matrix_leaf (by decide)
lemma rxN:Aug 1 2 36 0 36 18 0:=matrix_leaf (by decide)
lemma rxO:Aug 1 3 36 0 0 0 3:=matrix_leaf (by decide)
lemma rxP:Aug 1 3 36 0 0 36 0:=matrix_leaf (by decide)
abbrev D6:=d eF eF
abbrev D7:=b j4 D6
lemma rxQ:Aug 1 4 9 0 0 9 0:=matrix_leaf (by decide)
lemma rxR:Aug 1 4 9 0 0 0 4:=matrix_leaf (by decide)
abbrev R0:=a rxQ rxR
lemma pU7:Aug 1 2 18 0 18 9 0:=matrix_leaf (by decide)
lemma rxS:Aug 1 3 18 0 0 0 3:=matrix_leaf (by decide)
abbrev vE:=a rxS pg1
abbrev pU8:=g pU7 vE
abbrev pU9:=c (b D7 R0) (a pU8 pU8)
abbrev pVA:=f pU9 pU9
abbrev R1:=n fR (f Rl pIH)
abbrev pVB:=d hT hT
abbrev pVC:=h pVB pVB
abbrev pVD:=a (v (d rK rK) (l rK R1)) (h pVC pVC)
abbrev pVE:=j pVD pVD
abbrev pVF:=C 6 (q (t (g rxN (a rxO rxP)) (b (b (p tF t2) psX) (c OZ OZ))) pVA) pVE
abbrev R2:=F 9 pVF pVF
lemma rxT:Aug 1 14 46 0 266 27 0:=matrix_leaf (by decide)
abbrev D8:=k lA j6
abbrev pVG:=b j3 bQ
abbrev pVH:=f aQ pVG
abbrev D9:=T 1 dT jY
abbrev pVI:=r D9 D9
lemma pVJ:Aug 1 7 46 0 210 16 0:=matrix_leaf (by decide)
lemma rxU:Aug 1 7 23 0 42 17 0:=matrix_leaf (by decide)
abbrev j7:=o dF eX
lemma Ea:Aug 1 7 23 0 91 10 0:=matrix_leaf (by decide)
abbrev R3:=a Ea Ea
abbrev pVK:=d (B 7 rxU (A 7 j7 Rm)) (a Ea R3)
abbrev j8:=g dR aW
lemma oB:Aug 1 3 7 0 7 0 2:=matrix_leaf (by decide)
abbrev hU:=c oB (a oB oB)
abbrev pVL:=S 0 hU hU
lemma R4:Aug 1 4 14 0 14 0 3:=matrix_leaf (by decide)
abbrev pVM:=a R4 pP2
lemma hV:Aug 1 3 14 0 21 7 0:=matrix_leaf (by decide)
abbrev vF:=c hV aA
abbrev R5:=c vF vF
abbrev pVN:=d R5 R5
abbrev pVO:=a pVK (h (g j8 (g j8 (d pVL pVM))) pVN)
lemma Eb:Aug 1 19 46 0 513 19 0:=matrix_leaf (by decide)
abbrev pVP:=a Eb (a Eb Eb)
abbrev pVQ:=a Eb (a pVP pVP)
abbrev pVR:=F 35 (B 36 (B 18 (l (j pU1 pU1) (d (l pU3 (d (f pU4 pU5) pU3)) (a pU6 pU6))) R2) (B 18 R2 R2)) (d (D 14 (B 14 (B 7 rxT (d (x (f D8 pVH) (k pVI pVI)) (a pVJ pVJ))) (A 7 pVO pVO)) RV) (a pVQ pVQ))
abbrev R6:=b cU c7
abbrev R7:=b j4 iB
abbrev pVS:=l (b (o yI pK2) (o a0 (h cM H6))) (d (n (b R6 R6) (f (f R7 R7) (b R7 q1))) (b OY OY))
lemma pVT:Aug 1 3 46 0 75 21 0:=matrix_leaf (by decide)
abbrev Ec:=a pVT pVT
lemma Ed:Aug 1 9 46 0 225 21 0:=matrix_leaf (by decide)
abbrev Ee:=a Ed Ed
abbrev pVU:=d (l Ec (d pUN Ec)) Ee
lemma vG:Aug 1 18 46 0 450 21 0:=matrix_leaf (by decide)
lemma pVV:Aug 1 8 12 0 56 5 0:=matrix_leaf (by decide)
abbrev pVW:=b g0 (a pVV pVV)
lemma pVX:Aug 1 4 12 0 28 5 0:=matrix_leaf (by decide)
abbrev pVY:=b gL (a pVX pVX)
lemma pVZ:Aug 1 6 23 0 42 16 0:=matrix_leaf (by decide)
abbrev oC:=f fC dK
abbrev pV0:=l (a pVW pVW) (n (c pVY pVY) (m pVZ (m pVZ (z oC (t oC oC)))))
abbrev pV1:=c Ec Ec
lemma pV2:Aug 1 3 46 0 42 32 0:=matrix_leaf (by decide)
abbrev R8:=b hB eU
abbrev pV3:=f (k eW j6) R8
abbrev pV4:=l (j pV0 pV0) (d (n pV1 (c (s pV2 (m pV2 pV3)) pV1)) (a Ee Ee))
abbrev R9:=F 9 pV4 pV4
abbrev j9:=b c3 NK
abbrev Sa:=d j9 j9
abbrev Sb:=d Sa Sa
abbrev Ef:=d j9 (d Sb Sb)
lemma pV5:Aug 1 9 23 0 135 8 0:=matrix_leaf (by decide)
lemma Sc:Aug 1 3 23 0 45 8 0:=matrix_leaf (by decide)
abbrev pV6:=C 6 (a pV5 pV5) (C 6 (a Sc Sc) (j pIM (d DZ (b fX fX))))
abbrev Sd:=a Ef Ef
lemma Se:Aug 1 9 14 0 27 11 0:=matrix_leaf (by decide)
abbrev pV7:=d bH bH
abbrev oD:=g bE bH
abbrev Sf:=g bE oD
abbrev vH:=g bE Sf
abbrev hW:=g bE vH
abbrev Eg:=g bE hW
abbrev pV8:=a Se (h pV7 Eg)
lemma oE:Aug 1 3 14 0 15 9 0:=matrix_leaf (by decide)
abbrev Eh:=c b4 b4
abbrev Sg:=b Ce Eh
abbrev pV9:=n oE Sg
abbrev pWA:=a BK BK
lemma pWB:Aug 1 12 14 0 72 8 0:=matrix_leaf (by decide)
abbrev pWC:=s fU Ku
abbrev pWD:=g pWC hU
abbrev pWE:=j lA DZ
lemma pWF:Aug 1 6 6 0 30 0 1:=matrix_leaf (by decide)
lemma pWG:Aug 1 6 12 0 48 4 0:=matrix_leaf (by decide)
abbrev pWH:=a pWG pWG
lemma oF:Aug 1 9 23 0 108 11 0:=matrix_leaf (by decide)
abbrev Sh:=a oF oF
abbrev Si:=a oF Sh
abbrev pWI:=a Sh Sh
abbrev pWJ:=F 9 (a (B 12 Ef (B 6 pV6 pV6)) (a Sd Sd)) (s (v (s (a Se (a Se pV8)) (a (l (c jG jG) pV9) pV8)) (m (h pWA pWA) (m (a pWB pWB) (d (b pWD kZ) R5)))) (g (a (d pWE (b (h aJ (a pWF pWF)) pWH)) Si) (c oF (a pWI pWI))))
lemma Ei:Aug 1 37 46 0 925 21 0:=matrix_leaf (by decide)
abbrev pWK:=a Ei (a Ei Ei)
abbrev pWL:=a Ei (a pWK pWK)
abbrev pWM:=A 42 (B 36 (B 18 (v (v pVS pVS) (d pVU (a vG vG))) R9) (B 18 R9 R9)) (h (F 21 pWJ pWJ) (a pWL pWL))
abbrev pWN:=B 105 pWM pWM
lemma pWO:Aug 1 9 11 0 66 0 3:=matrix_leaf (by decide)
abbrev pWP:=n bK t9
abbrev vI:=v bS pWP
lemma pWQ:Aug 1 6 9 0 18 6 0:=matrix_leaf (by decide)
lemma rxV:Aug 1 6 9 0 18 0 4:=matrix_leaf (by decide)
abbrev Sj:=a pWQ rxV
abbrev pWR:=j (a pWO pWO) (h vI Sj)
lemma pWS:Aug 1 3 46 0 108 10 0:=matrix_leaf (by decide)
abbrev pWT:=a pWS pWS
abbrev pWU:=a zO mB
lemma Sk:Aug 1 2 8 0 4 6 0:=matrix_leaf (by decide)
lemma pWV:Aug 1 6 9 0 42 2 0:=matrix_leaf (by decide)
abbrev pWW:=a pWV pWV
abbrev hX:=a g4 g4
abbrev pWX:=q aI pxG
abbrev pWY:=F 1 (F 2 pWW (F 2 hX pWX)) (r l6 (g dK l3))
lemma pWZ:Aug 1 12 18 0 126 0 5:=matrix_leaf (by decide)
abbrev Ej:=h (d k8 qO) (a pWZ pWZ)
abbrev pW0:=a (F 6 (l (b pWU pWU) (c (s (b (c Sk fI) dD) (j aC pHT)) (b Al Al))) (m pWY pWY)) (a Ej Ej)
abbrev pW1:=j eW DZ
lemma Sl:Aug 1 5 23 0 80 7 0:=matrix_leaf (by decide)
abbrev pW2:=a Sl (a Sl Sl)
lemma rxW:Aug 1 3 23 0 21 16 0:=matrix_leaf (by decide)
lemma pW3:Aug 1 3 23 0 27 14 0:=matrix_leaf (by decide)
lemma rxX:Aug 1 3 18 0 27 9 0:=matrix_leaf (by decide)
abbrev Sm:=g rxX r2
lemma pW4:Aug 1 2 9 0 18 0 0:=matrix_leaf (by decide)
abbrev Sn:=c (c Iq pU7) (b g9 (c pW4 pW4))
lemma So:Aug 1 8 9 0 45 0 3:=matrix_leaf (by decide)
abbrev pW5:=a So So
abbrev pW6:=a So (a pW5 pW5)
abbrev pW7:=a Sm Sm
abbrev pW8:=a (w Ej (w Ej (l (d (s pW1 pW1) pW2) (d (s rxW (s pW3 (j dC dI))) pW2)))) (h (g Sm (a (d Sn Sn) (b pW6 pW6))) (c pW7 pW7))
abbrev pW9:=a Ed Ee
abbrev Sp:=a pW9 pW9
abbrev Ek:=a Ed Sp
abbrev pXA:=c Ek Ek
abbrev El:=d pXA pXA
abbrev pXB:=h El El
abbrev pXC:=b (h (D 18 (B 18 (w vG (w vG (w vG (l (j pWR pWR) (l pWT (d pV3 pWT)))))) (A 9 pW0 pW0)) (A 9 pW8 pW8)) (a El El)) (a pXB pXB)
abbrev Em:=S 0 q7 eL
lemma pXD:Aug 1 5 46 0 130 20 0:=matrix_leaf (by decide)
lemma rxY:Aug 1 2 46 0 25 34 0:=matrix_leaf (by decide)
abbrev kA:=S 0 a5 aI
abbrev En:=f kA dK
abbrev pXE:=f (T 1 kA dK) En
lemma Sq:Aug 1 5 46 0 135 19 0:=matrix_leaf (by decide)
abbrev pXF:=f (b iO bS) (b pk5 bS)
lemma pXG:Aug 1 5 23 0 65 10 0:=matrix_leaf (by decide)
abbrev pXH:=a pXG pXG
abbrev pXI:=a pXH pXH
abbrev pXJ:=a (r pXF pXF) (c pXI pXI)
abbrev Sr:=f aQ Qu
abbrev hY:=f fC jY
abbrev pXK:=r hY hY
lemma pXL:Aug 1 7 46 0 217 15 0:=matrix_leaf (by decide)
lemma Ss:Aug 1 7 23 0 70 13 0:=matrix_leaf (by decide)
abbrev pXM:=a Ss Ss
abbrev pXN:=a Ss (a pXM pXM)
abbrev pXO:=d pXN pXN
lemma pXP:Aug 1 12 23 0 144 11 0:=matrix_leaf (by decide)
abbrev oG:=b b5 b5
abbrev St:=g dR (d oG oG)
abbrev vJ:=b cF cF
abbrev pXQ:=h St (d vJ vJ)
lemma Su:Aug 1 13 23 0 143 12 0:=matrix_leaf (by decide)
lemma rxZ:Aug 1 3 23 0 12 19 0:=matrix_leaf (by decide)
abbrev pXR:=j aQ dI
lemma pXS:Aug 1 3 23 0 36 11 0:=matrix_leaf (by decide)
abbrev pXT:=a pXS pXS
abbrev pXU:=d (m rxZ pXR) (c pXT pXT)
lemma pXV:Aug 1 12 23 0 156 10 0:=matrix_leaf (by decide)
lemma f6:Aug 1 2 9 0 6 6 0:=matrix_leaf (by decide)
abbrev Sv:=o fT OG
lemma pXW:Aug 1 8 9 0 48 3 0:=matrix_leaf (by decide)
abbrev pXX:=a pXW pXW
lemma Sw:Aug 1 13 23 0 156 11 0:=matrix_leaf (by decide)
lemma vK:Aug 1 3 23 0 33 12 0:=matrix_leaf (by decide)
abbrev Sx:=s vK (b Kv aA)
abbrev pXY:=a vK vK
abbrev pXZ:=d Sx (c pXY pXY)
abbrev pX0:=F 6 (B 6 (h (a pXP pXP) (h (g oA (d DI DI)) pXQ)) (F 6 (a Su (a Su Su)) (l pXU pXU))) (B 6 (h (a pXV pXV) (h (h (g f6 Sv) pXX) pXQ)) (F 6 (a Sw (a Sw Sw)) (l pXZ pXZ)))
lemma Eo:Aug 1 28 46 0 532 27 0:=matrix_leaf (by decide)
lemma pX1:Aug 1 7 10 0 70 0 0:=matrix_leaf (by decide)
abbrev pX2:=b RC cI
abbrev oH:=S 0 fW aK
abbrev Ep:=f oH u9
lemma pX3:Aug 1 2 14 0 10 9 0:=matrix_leaf (by decide)
abbrev oI:=o g6 aZ
abbrev oJ:=b oI aY
abbrev Sy:=l (E 4 pX2 (q Ep Ep)) (n pX2 (f (k bG (F 1 hS hS)) (E 1 pX3 oJ)))
abbrev pX4:=a Eo Eo
lemma Er:Aug 1 7 23 0 77 12 0:=matrix_leaf (by decide)
abbrev Sz:=a Er Er
lemma pX5:Aug 1 5 23 0 70 9 0:=matrix_leaf (by decide)
abbrev pX6:=d (k B2 (k dU Je)) (a pX5 pX5)
lemma rx0:Aug 1 10 11 0 88 0 2:=matrix_leaf (by decide)
abbrev SA:=a lL IX
abbrev pX7:=Z 20 0 0 (U (V (U iU))) (a lL (a lL SA))
lemma SB:Aug 1 3 5 0 15 0 0:=matrix_leaf (by decide)
abbrev Es:=Z 0 0 0 (U (V (U lM))) (c SB (a SB SB))
abbrev pX8:=u Es Es
abbrev pX9:=o t7 pX8
lemma SC:Aug 1 7 7 0 42 0 1:=matrix_leaf (by decide)
abbrev pYA:=a SC SC
abbrev pYB:=W (u lI pl2) (X 42 0 0 (V pYA) (a SC pYA))
abbrev pYC:=g (D 4 (a Er Sz) (B 2 pX6 pX6)) (b (a rx0 (u (h pX7 pX7) (c pX9 pX9))) (c pYB pYB))
abbrev pYD:=B 4 pYC pYC
abbrev pYE:=L 8 pYD pYD
abbrev pYF:=A 16 pYE pYE
abbrev pYG:=c cM cM
lemma rx1:Aug 1 3 6 1 10 0 0:=matrix_leaf (by decide)
abbrev pYH:=Z 6 0 0 (U (V (U eB))) (V (U x9))
abbrev SD:=c b2 b2
abbrev pYI:=f pYG (b (g rx1 (u m9 pYH)) SD)
abbrev Et:=a iT a0
abbrev SE:=a R3 R3
abbrev pYJ:=a Ea SE
abbrev pYK:=c pYJ pYJ
lemma SF:Aug 1 10 23 0 100 13 0:=matrix_leaf (by decide)
lemma pYL:Aug 1 6 10 0 48 2 0:=matrix_leaf (by decide)
abbrev pYM:=h (g lS (b CX CX)) (a pYL pYL)
abbrev pYN:=h fM aU
abbrev pYO:=k (o c8 c5) (f pYN pYN)
abbrev SG:=B 5 (a SF SF) (B 4 (f (d cM (g bN (d cM cM))) pYM) (B 4 SF (q pYO pYO)))
abbrev pYP:=D 5 SG SG
abbrev d8:=S 0 puW aK
abbrev pYQ:=f NF (b d8 aW)
lemma rx2:Aug 1 2 55 0 10 50 0:=matrix_leaf (by decide)
abbrev oK:=b eW aL
abbrev pYR:=d oK oK
abbrev pYS:=b pYR Q3
abbrev hZ:=g b0 JW
abbrev vL:=b (o hZ a9) dN
lemma rx3:Aug 1 23 55 0 550 0 13:=matrix_leaf (by decide)
lemma vM:Aug 1 2 55 0 20 45 0:=matrix_leaf (by decide)
abbrev kB:=b jA aX
abbrev SH:=b eS eS
abbrev Eu:=b kB (b SH SH)
abbrev vN:=f aI uM
abbrev h0:=b nJ aX
abbrev pYT:=c h0 h0
abbrev pYU:=j (g (f vN oH) pYT) pSN
abbrev Ev:=f hD oH
abbrev pYV:=t vM (f h0 DP)
abbrev pYW:=q (n Eu (k (c Ev h0) pSM)) (r pYV pYV)
abbrev pYX:=C 5 (C 5 (g vM (g vM (c vM Eu))) pYU) pYW
abbrev pYY:=B 10 (l (d (t pYQ pYQ) (g rx2 pYS)) (d (n (b NF cX) (k (f Ow (b m5 dN)) (f vL vL))) pYS)) (B 10 rx3 pYX)
abbrev pYZ:=C 30 (A 15 (F 10 (c (s (t pYI pYI) (T 3 (c Et Et) (u pF4 (a jV jV)))) pYK) pYP) (F 5 pYP (c SG pYK))) (B 15 pYY pYY)
lemma SI:Aug 1 11 20 0 100 0 6:=matrix_leaf (by decide)
lemma pY0:Aug 1 2 20 0 10 15 0:=matrix_leaf (by decide)
abbrev pY1:=a SI SI
lemma rx4:Aug 1 10 11 0 50 6 0:=matrix_leaf (by decide)
lemma pY2:Aug 1 5 11 0 25 6 0:=matrix_leaf (by decide)
abbrev pY3:=a pY2 (a pY2 LH)
abbrev pY4:=a (B 2 rx4 pkE) (d pY3 pY3)
lemma pY5:Aug 1 4 7 0 16 3 0:=matrix_leaf (by decide)
abbrev pY6:=d i0 (a pY5 pY5)
abbrev pY7:=a t1 t1
abbrev pY8:=u pY7 pY7
abbrev pY9:=c (B 2 BK (F 1 pY6 pY6)) pY8
abbrev pZA:=u cS cS
abbrev pZB:=b pZA pZA
abbrev pZC:=c dI pZB
lemma Ew:Aug 1 5 12 0 30 6 0:=matrix_leaf (by decide)
abbrev pZD:=a Ew Ew
abbrev SJ:=g fU Eh
abbrev pZE:=c SJ SJ
abbrev pZF:=c (c pZC (a pZD pZD)) (h pZE pZE)
abbrev pZG:=L 10 (D 4 (a (B 5 SI (C 5 (g pY0 (b nP nP)) (k (d (b p5 aZ) (b aU aU)) (F 1 MQ MQ)))) (a pY1 pY1)) (F 2 pY4 pY4)) (L 6 (L 2 pY9 pY9) (L 3 pZF pZF))
abbrev pZH:=L 19 pZG pZG
abbrev pZI:=F 38 pZH pZH
abbrev pZJ:=D 423 (B 45 pXC pXC) (B 272 (A 64 (F 49 (B 24 (C 7 (E 4 (B 2 (d (T 1 nU Em) (a pXD pXD)) (g (z rxY pXE) (a Sq (a Sq Sq)))) (k pXJ pXJ)) (a (d (x (f D8 Sr) (k pXK pXK)) (a pXL pXL)) (b pXO pXO))) (B 12 pX0 pX0)) (B 28 (a (B 21 Eo (B 21 Eo (F 14 (C 7 (b (a Rz Rz) (h pq3 (a pX1 pX1))) Sy) (C 7 Sy Sy)))) (a pX4 pX4)) pUK)) (C 32 pYF pYF)) (A 152 (B 60 pYZ pYZ) (F 76 pZI pZI)))
lemma rx5:Aug 1 18 46 0 414 23 0:=matrix_leaf (by decide)
abbrev vO:=d cU cU
lemma pZK:Aug 1 7 9 0 42 3 0:=matrix_leaf (by decide)
abbrev SK:=a pZK pZK
abbrev SM:=g f6 (g f6 zC)
abbrev SN:=g f6 SM
abbrev pZL:=j (h vO SK) (h vI SN)
lemma pZM:Aug 1 3 46 0 102 12 0:=matrix_leaf (by decide)
abbrev pZN:=a pZM pZM
abbrev Ex:=b mD eU
lemma pZO:Aug 1 2 46 0 46 23 0:=matrix_leaf (by decide)
lemma SO:Aug 1 2 46 1 45 0 0:=matrix_leaf (by decide)
abbrev SP:=z pZO (t SO SO)
abbrev SQ:=C 5 (D 2 SP SP) (s SP (b Sx (b n3 (b g5 g5))))
lemma SR:Aug 1 9 46 0 207 23 0:=matrix_leaf (by decide)
abbrev pZP:=a SR SR
abbrev pZQ:=a pZP pZP
abbrev pZR:=a SQ pZQ
abbrev SS:=C 9 pZR pZR
abbrev f7:=d j9 Sa
abbrev vP:=d j9 (d f7 f7)
abbrev pZS:=a vP vP
abbrev pZT:=a pZS pZS
abbrev pZU:=g vP (c pZT pZT)
abbrev pZV:=c (B 18 (B 27 rx5 (B 18 (l (j pZL pZL) (l pZN (d (f (k hH j6) Ex) pZN))) (C 9 SQ SQ))) SS) (b pZU pZU)
abbrev pZW:=D 45 pZV pZV
lemma SU:Aug 1 2 12 0 10 7 0:=matrix_leaf (by decide)
abbrev SV:=E 1 SU (b j3 aP)
abbrev pZX:=k (f lD SV) (f SV SV)
lemma pZY:Aug 1 10 23 0 140 9 0:=matrix_leaf (by decide)
abbrev pZZ:=a pZY pZY
lemma pZ0:Aug 1 10 12 0 90 3 0:=matrix_leaf (by decide)
lemma pZ1:Aug 1 6 23 0 84 9 0:=matrix_leaf (by decide)
abbrev pZ2:=a pZ1 pZ1
lemma pZ3:Aug 1 6 12 0 54 3 0:=matrix_leaf (by decide)
abbrev pZ4:=b pZ2 (b a0 (a pZ3 pZ3))
abbrev SW:=T 1 (S 0 b3 eL) Em
abbrev pZ5:=a SR pZQ
abbrev pZ6:=d pZ5 pZ5
abbrev pZ7:=w (C 18 SS SS) (a (l (d (l pZX pZX) (b pZZ (b cD (a pZ0 pZ0)))) (l pZ4 (d (q SW (r SW SW)) pZ4))) (d pZ6 pZ6))
abbrev pZ8:=F 45 pZ7 pZ7
lemma pZ9:Aug 1 12 46 0 276 23 0:=matrix_leaf (by decide)
lemma p0A:Aug 1 6 46 0 138 23 0:=matrix_leaf (by decide)
abbrev SX:=a p0A p0A
lemma p0B:Aug 1 3 46 0 69 23 0:=matrix_leaf (by decide)
abbrev p0C:=a p0B p0B
lemma rx6:Aug 1 3 23 0 0 0 3:=matrix_leaf (by decide)
lemma rx7:Aug 1 3 23 0 0 23 0:=matrix_leaf (by decide)
abbrev SY:=a rx6 rx7
lemma rx8:Aug 1 7 11 0 0 0 7:=matrix_leaf (by decide)
lemma rx9:Aug 1 7 11 0 0 11 0:=matrix_leaf (by decide)
abbrev SZ:=a rx8 rx9
abbrev p0D:=d cT aP
lemma ryA:Aug 1 7 23 0 0 0 7:=matrix_leaf (by decide)
lemma ryB:Aug 1 7 23 0 0 23 0:=matrix_leaf (by decide)
lemma p0E:Aug 1 7 46 0 161 23 0:=matrix_leaf (by decide)
lemma p0F:Aug 1 14 46 0 322 23 0:=matrix_leaf (by decide)
abbrev p0G:=F 7 (l (a pZ9 pZ9) (l SX (l p0C (d (b (b pkT eE) SY) p0C)))) (d (d (b (A 7 SZ (E 6 q6 (j p0D p0D))) (a ryA ryB)) (a p0E p0E)) (a p0F p0F))
abbrev p0H:=B 10 p0G p0G
lemma e0:Aug 1 2 27 0 18 18 0:=matrix_leaf (by decide)
abbrev p0I:=f DQ DQ
abbrev vQ:=k tV p0I
abbrev S0:=n e0 vQ
lemma S1:Aug 1 3 27 0 27 18 0:=matrix_leaf (by decide)
abbrev p0J:=a S1 pyL
abbrev S2:=g e0 p0J
abbrev S3:=g e0 S2
abbrev Ey:=g e0 S3
abbrev p0K:=d S0 Ey
lemma p0L:Aug 1 4 14 0 44 3 0:=matrix_leaf (by decide)
lemma p0M:Aug 1 4 6 0 20 1 0:=matrix_leaf (by decide)
abbrev p0N:=h d3 (a p0M p0M)
abbrev S4:=h p0N u6
abbrev p0O:=F 2 (r (b tI tI) (g f3 (a p0L p0L))) (F 1 S4 S4)
abbrev p0P:=v p0O p0O
abbrev p0Q:=a D3 RW
abbrev p0R:=B 50 vD (B 30 p0H (a (F 12 (F 12 (l p0K (d (n e0 S0) Ey)) (C 9 p0K (C 6 vQ (l vQ vQ)))) (F 6 p0P p0P)) p0Q))
abbrev p0S:=B 20 p0H (a (C 10 pYX (C 5 (C 5 (g vM (c Eu Eu)) pYU) pYW)) p0Q)
lemma p0T:Aug 1 12 14 0 56 0 8:=matrix_leaf (by decide)
lemma ryC:Aug 1 4 14 0 0 14 0:=matrix_leaf (by decide)
lemma ryD:Aug 1 4 14 0 0 0 4:=matrix_leaf (by decide)
abbrev h1:=a ryC ryD
abbrev kC:=g dR h1
lemma S5:Aug 1 5 7 0 7 0 4:=matrix_leaf (by decide)
abbrev p0U:=a S5 S5
abbrev p0V:=c S5 (a p0U p0U)
abbrev p0W:=g kC (S 0 p0V p0V)
abbrev p0X:=g hV mO
abbrev p0Y:=c p0X p0X
abbrev S6:=d p0Y p0Y
abbrev p0Z:=a (B 7 (h dJ (a p0T p0T)) pVK) (h (g kC (g kC p0W)) S6)
abbrev p00:=F 7 p0Z p0Z
abbrev Ez:=a oF (a Si Si)
abbrev EA:=d Ez Ez
abbrev p01:=a CU CU
abbrev S7:=h p01 aJ
abbrev p02:=B 4 oF (b (h (o pgY c8) S7) (h S7 S7))
lemma p03:Aug 1 18 23 0 216 11 0:=matrix_leaf (by decide)
abbrev S8:=a p03 p03
abbrev p04:=a S8 S8
lemma EB:Aug 1 2 9 0 8 5 0:=matrix_leaf (by decide)
abbrev p05:=B 2 l8 (z EB (z EB (z EB (k a6 AC))))
lemma ryE:Aug 1 6 18 0 60 8 0:=matrix_leaf (by decide)
abbrev EC:=h dG dG
lemma ryF:Aug 1 12 18 0 120 8 0:=matrix_leaf (by decide)
abbrev p06:=h eH cH
abbrev p07:=h p06 pWW
abbrev S9:=u dE dE
abbrev ED:=o aV S9
abbrev oL:=p aG dQ
abbrev p08:=o ED (h ED (W oL psN))
abbrev vR:=b cT aP
abbrev p09:=l NK vR
lemma Ta:Aug 1 11 12 0 55 7 0:=matrix_leaf (by decide)
abbrev p1A:=v p08 (h (n r7 (n r7 (m Oj p09))) (a Ta (a Ta Ta)))
lemma p1B:Aug 1 3 23 0 39 10 0:=matrix_leaf (by decide)
abbrev p1C:=a p1B p1B
abbrev p1D:=c p1C p1C
lemma vS:Aug 1 9 23 0 117 10 0:=matrix_leaf (by decide)
abbrev Tb:=a vS vS
lemma p1E:Aug 1 2 18 0 6 15 0:=matrix_leaf (by decide)
abbrev p1F:=o mH iO
abbrev Tc:=g eI pCR
abbrev p1G:=h (h mL mL) (d (g p1E (b p1F p1F)) (b Tc Tc))
abbrev p1H:=m (m p1A (d (n p1D (c (b (b nC (c aP aP)) (c eE eE)) p1D)) (a Tb Tb))) (a p1A (a p1G p1G))
abbrev p1I:=L 18 (L 13 (B 8 EA (a (x p02 p02) p04)) (a (a (F 6 (l (k p05 p05) (m ryE (j EC pvM))) (B 6 ryF (v p07 p07))) p04) EA)) (L 9 p1H p1H)
abbrev Td:=b mV mV
abbrev p1J:=b A6 bG
abbrev p1K:=k (f lD (g q5 Td)) (f p1J p1J)
lemma p1L:Aug 1 10 23 0 150 8 0:=matrix_leaf (by decide)
lemma p1M:Aug 1 7 10 0 50 0 2:=matrix_leaf (by decide)
abbrev p1N:=a p1M p1M
lemma p1O:Aug 1 10 12 0 80 4 0:=matrix_leaf (by decide)
abbrev p1P:=a p1O p1O
lemma p1Q:Aug 1 12 46 0 252 25 0:=matrix_leaf (by decide)
abbrev Te:=g fR rK
abbrev Tf:=h R1 Te
lemma Tg:Aug 1 5 46 0 125 21 0:=matrix_leaf (by decide)
abbrev p1R:=a Tg (a Tg Tg)
abbrev p1S:=c p1R p1R
abbrev p1T:=w (d (l p1K p1K) (b (a p1L p1L) (b (h gS p1N) p1P))) (c (a (w p1Q (w p1Q (A 6 (G 3 (h pD4 (o dU s4)) Tf) (j Tf Tf)))) (d p1S p1S)) (c Sp Sp))
abbrev Th:=f aQ Re
abbrev oM:=r oC oC
lemma p1U:Aug 1 7 46 0 224 14 0:=matrix_leaf (by decide)
abbrev p1V:=d (x (f D8 Th) (k oM oM)) (a p1U p1U)
lemma Ti:Aug 1 14 46 0 294 25 0:=matrix_leaf (by decide)
abbrev p1W:=a Ti (a Ti Ti)
lemma p1X:Aug 1 12 14 0 70 0 7:=matrix_leaf (by decide)
lemma ryG:Aug 1 7 23 0 49 16 0:=matrix_leaf (by decide)
abbrev p1Y:=k a5 (f fN fN)
abbrev EE:=o dF QN
lemma Tj:Aug 1 7 23 0 98 9 0:=matrix_leaf (by decide)
abbrev Tk:=a Tj Tj
abbrev p1Z:=a (B 7 (h dJ (a p1X p1X)) (d (B 7 ryG (b (x p4 (q p1Y p1Y)) EE)) (a Tj Tk))) (h (g (a kC kC) (c kC (c (g HG mT) (g j8 pVL)))) S6)
abbrev p10:=d Ek Ek
abbrev p11:=L 51 (L 39 p1I p1I) (B 21 (C 15 p1T p1T) (d (D 14 (a p1V (a p1W p1W)) (A 7 p1Z p1Z)) (a p10 p10)))
lemma p12:Aug 1 15 46 0 375 21 0:=matrix_leaf (by decide)
lemma Tl:Aug 1 33 46 0 759 23 0:=matrix_leaf (by decide)
abbrev p13:=a Tl Tl
abbrev Tm:=b sK sK
abbrev Tn:=f (T 0 b3 Tm) Em
abbrev p14:=r Tn Tn
abbrev p15:=q Tn p14
abbrev To:=l p14 p15
abbrev p16:=d To (b (b cD p1P) pZZ)
lemma Tp:Aug 1 5 23 0 60 11 0:=matrix_leaf (by decide)
abbrev Tq:=a Tp Tp
abbrev p17:=c Tp (a Tq Tq)
abbrev p18:=d p17 p17
abbrev p19:=d p18 p18
abbrev p2A:=h p19 p19
abbrev p2B:=F 10 (a (l (a p12 p12) pVU) (a Tl (a p13 p13))) (a (C 5 p16 p16) (h p2A p2A))
abbrev p2C:=B 13 p2B p2B
abbrev p2D:=d (b puL dM) Tq
abbrev p2E:=B 1 p2D p2D
lemma p2F:Aug 1 5 23 0 55 12 0:=matrix_leaf (by decide)
lemma ryH:Aug 1 2 23 0 22 12 0:=matrix_leaf (by decide)
lemma EF:Aug 1 7 23 0 84 11 0:=matrix_leaf (by decide)
abbrev Tr:=a EF EF
abbrev p2G:=B 5 (q p2E p2E) (d (D 5 (a p2F (b bO k8)) (B 5 p2F (s (z ryH (b pmF dM)) Sx))) (a EF (a Tr Tr)))
abbrev p2H:=b hW hW
lemma p2I:Aug 1 3 9 0 3 8 0:=matrix_leaf (by decide)
abbrev Ts:=a p2I nV
lemma ryI:Aug 1 3 18 0 30 8 0:=matrix_leaf (by decide)
lemma Tt:Aug 1 3 9 0 12 5 0:=matrix_leaf (by decide)
abbrev p2J:=s Tt Kv
lemma ryJ:Aug 1 7 9 0 7 8 0:=matrix_leaf (by decide)
abbrev Tu:=p a8 rH
abbrev p2K:=a ryJ Tu
abbrev Tv:=s g4 Jj
abbrev p2L:=n g4 Tv
abbrev Tw:=W aF (g aF bG)
abbrev p2M:=a sZ sY
abbrev p2N:=b Tw p2M
abbrev p2O:=a eO SN
lemma p2P:Aug 1 9 12 0 54 6 0:=matrix_leaf (by decide)
abbrev p2Q:=b dG dG
abbrev p2R:=m (h p2O p2O) (m p2P (m p2P (l p2Q (n Aw (f RS (h hZ b1))))))
lemma vT:Aug 1 6 8 0 24 0 3:=matrix_leaf (by decide)
abbrev p2S:=a vT tS
lemma p2T:Aug 1 6 18 0 66 7 0:=matrix_leaf (by decide)
lemma p2U:Aug 1 12 18 0 108 0 6:=matrix_leaf (by decide)
abbrev p2V:=A 18 (D 9 p2G p2G) (L 9 (B 6 (m (d p2H p2H) (d (l (b Ts Ts) (n ryI (b p2J eM))) (b p2K p2K))) (l (j pDI (s (o b2 c1) (H 3 Jx (O 3 eK (c iI eK))))) (c (b (v (c hX hX) p2L) PD) (a p2N p2N)))) (s (v p2R p2R) (m (d l7 l7) (a (d (j p2S poA) (a p2T p2T)) (a p2U p2U)))))
lemma Tx:Aug 1 5 9 0 30 3 0:=matrix_leaf (by decide)
abbrev p2W:=a Tx Tx
abbrev p2X:=n cZ (n zZ vR)
lemma p2Y:Aug 1 9 23 0 126 9 0:=matrix_leaf (by decide)
abbrev Ty:=a p2Y p2Y
abbrev p2Z:=d (j (h p2W Sv) (l AQ p2X)) Ty
lemma p20:Aug 1 3 46 0 84 18 0:=matrix_leaf (by decide)
abbrev p21:=a p20 p20
abbrev p22:=k jX j6
abbrev p23:=f p22 pU5
lemma p24:Aug 1 9 46 0 252 18 0:=matrix_leaf (by decide)
abbrev p25:=C 6 (q (b (b (a pCA hC) (b lN lN)) (b (a DT y2) (p mZ On))) pVA) pVE
abbrev Tz:=F 9 p25 p25
lemma ryK:Aug 1 4 12 0 36 0 1:=matrix_leaf (by decide)
lemma TA:Aug 1 4 12 0 36 3 0:=matrix_leaf (by decide)
abbrev p26:=b (b pm0 (a ryK TA)) pr1
lemma p27:Aug 1 8 46 0 264 13 0:=matrix_leaf (by decide)
abbrev p28:=a p27 p27
abbrev p29:=E 5 yO LG
abbrev p3A:=g c2 iE
abbrev p3B:=a sY sY
abbrev p3C:=A 5 (b (F 5 pgL p29) (h p3A p3A)) (A 5 LI (h p29 p3B))
abbrev p3D:=b (b a0 pWH) pZ2
abbrev p3E:=l p3D (d p15 p3D)
abbrev p3F:=m p3E p3E
lemma ryL:Aug 1 9 46 0 235 20 0:=matrix_leaf (by decide)
lemma ryM:Aug 1 2 46 0 30 31 0:=matrix_leaf (by decide)
abbrev p3G:=f hY hY
lemma p3H:Aug 1 6 46 0 186 15 0:=matrix_leaf (by decide)
abbrev p3I:=d (z ryM p3G) (a p3H p3H)
lemma kD:Aug 1 9 46 0 135 31 0:=matrix_leaf (by decide)
abbrev p3J:=t hY hY
abbrev p3K:=k p3J p3J
abbrev p3L:=k dC j6
abbrev p3M:=f p3L R8
lemma p3N:Aug 1 5 23 0 40 15 0:=matrix_leaf (by decide)
abbrev p3O:=B 5 p3N (b pk0 IH)
abbrev p3P:=c p3O (a p3N (b (o bY jD) iA))
abbrev p3Q:=a kV kV
lemma ryN:Aug 1 5 11 0 20 7 0:=matrix_leaf (by decide)
abbrev p3R:=a ryN pGH
abbrev EG:=u mI mI
abbrev TB:=c l5 aM
abbrev p3S:=b TB TB
abbrev p3T:=c kV g8
abbrev p3U:=c j3 p3T
abbrev p3V:=A 10 (D 5 p3P p3P) (A 5 (a (F 4 (t dD (b tF (a qZ p3Q))) (F 2 KE KE)) (d p3R p3R)) (L 2 (Z 9 3 0 (U (V (U (u zP EG)))) (V (U (u EG EG)))) (B 2 (d p3S p3S) (F 1 p3U p3U))))
abbrev EH:=j eW dI
lemma TC:Aug 1 5 23 0 75 8 0:=matrix_leaf (by decide)
abbrev TD:=a TC (a TC TC)
lemma p3W:Aug 1 3 23 0 24 15 0:=matrix_leaf (by decide)
abbrev p3X:=s p3W EH
lemma ryO:Aug 1 18 23 0 207 0 9:=matrix_leaf (by decide)
abbrev p3Y:=a f7 f7
abbrev TE:=c p3Y p3Y
abbrev p3Z:=a (a (l (d (s EH EH) TD) (d (n p3W p3X) TD)) Sd) (a ryO (g f7 (d TE TE)))
lemma ryP:Aug 1 3 23 0 23 0 2:=matrix_leaf (by decide)
lemma EI:Aug 1 2 23 0 23 0 1:=matrix_leaf (by decide)
abbrev p30:=g EI j9
lemma ryQ:Aug 1 4 46 0 92 23 0:=matrix_leaf (by decide)
lemma ryR:Aug 1 2 23 0 12 17 0:=matrix_leaf (by decide)
lemma p31:Aug 1 3 11 0 22 0 1:=matrix_leaf (by decide)
abbrev p32:=E 1 ryR (f (a p31 p31) (g q6 eL))
abbrev p33:=q (b p3X (c ryP p30)) (B 2 ryQ (f p32 p32))
lemma ryS:Aug 1 6 23 0 69 0 3:=matrix_leaf (by decide)
abbrev p34:=c (j Et (m tT (z q7 (t q7 q7)))) (a ryS f7)
abbrev p35:=a SX SX
lemma TF:Aug 1 10 23 0 115 0 5:=matrix_leaf (by decide)
abbrev p36:=d j9 Sb
abbrev p37:=a (d p3O TD) (a TF p36)
lemma p38:Aug 1 10 46 0 230 23 0:=matrix_leaf (by decide)
abbrev p39:=a p38 p38
abbrev p4A:=a p39 p39
abbrev ryT:=F 141 (B 63 (C 36 p2V p2V) (B 36 (B 18 (l (j p2Z p2Z) (d (l p21 (d p23 p21)) (a p24 p24))) Tz) (B 18 Tz Tz))) (B 44 (C 58 (B 12 (C 25 (a (r p26 p26) (a p28 p28)) (B 15 p3C (B 5 p3C To))) (B 6 p3F p3F)) (D 45 (E 9 (B 4 ryL (B 2 p3I p3I)) (w kD (w kD (w kD (w kD (w kD (w kD (w kD (C 5 p3K (n p3G p3M)))))))))) (D 25 p3V (B 20 To p3V)))) (C 26 (A 9 p3Z p3Z) (D 10 (B 6 (C 5 p33 p33) (d (j p34 p34) (c p35 p35))) (c (A 5 p37 p37) (a p4A p4A)))))
abbrev EJ:=S 0 dY aI
abbrev p4B:=k Q4 (r EJ EJ)
lemma p4C:Aug 1 7 46 0 182 20 0:=matrix_leaf (by decide)
lemma p4D:Aug 1 14 46 0 364 20 0:=matrix_leaf (by decide)
lemma p4E:Aug 1 14 23 0 126 14 0:=matrix_leaf (by decide)
abbrev oN:=b (a p4E p4E) vP
lemma p4F:Aug 1 7 46 0 105 31 0:=matrix_leaf (by decide)
abbrev vU:=B 7 oN (d (B 7 p4F (B 7 p4F (x p3M p3K))) (b SE SE))
abbrev TG:=C 7 vU vU
abbrev p4G:=B 7 oN (B 7 oN vU)
abbrev TH:=C 7 p4G p4G
abbrev p4H:=D 14 (a oN oN) (B 14 oN (B 7 vU vU))
abbrev TI:=D 14 p4H p4H
abbrev p4I:=D 28 (B 14 (B 14 (d (d (x (f pU4 (b rP eE)) (k p4B p4B)) (a p4C p4C)) (a p4D p4D)) TG) TH) TI
abbrev p4J:=F 63 p4I p4I
abbrev TJ:=F 28 TI TI
lemma ryU:Aug 1 28 46 0 420 31 0:=matrix_leaf (by decide)
abbrev p4K:=f eN jY
abbrev p4L:=x pWE (q p4K p4K)
lemma ryV:Aug 1 7 12 0 0 0 7:=matrix_leaf (by decide)
lemma ryW:Aug 1 7 12 0 0 12 0:=matrix_leaf (by decide)
abbrev TK:=a ryV ryW
abbrev TL:=f nU Em
abbrev TM:=t TL TL
lemma TN:Aug 1 23 28 0 364 0 10:=matrix_leaf (by decide)
abbrev p4M:=a TN (a TN TN)
abbrev p4N:=A 245 (D 126 p4J p4J) (L 133 (B 56 TJ TJ) (B 77 TJ (B 28 (B 28 (h (B 21 ryU (C 7 (A 7 (d p4L (b j7 TK)) (x (q oC oM) (q oM oM))) (x (z TL TM) (q TM TM)))) (h p4M p4M)) (F 14 TG TG)) (F 14 TH TH))))
abbrev p4O:=h lO lO
abbrev p4P:=b puH (b p4O p4O)
lemma p4Q:Aug 1 8 46 0 256 14 0:=matrix_leaf (by decide)
lemma p4R:Aug 1 3 23 0 48 7 0:=matrix_leaf (by decide)
abbrev p4S:=q (a p4R p4R) oM
abbrev p4T:=q p4S p4S
abbrev p4U:=F 4 p4T p4T
lemma p4V:Aug 1 46 55 0 1210 0 24:=matrix_leaf (by decide)
lemma EK:Aug 1 23 55 0 605 0 12:=matrix_leaf (by decide)
abbrev p4W:=a EK EK
abbrev TO:=a p4W p4W
abbrev p4X:=a EK TO
abbrev EL:=a EK (a TO TO)
abbrev p4Y:=a EL EL
lemma p4Z:Aug 1 23 27 0 297 0 12:=matrix_leaf (by decide)
abbrev p40:=a p4Z p4Z
abbrev EM:=a p40 p40
abbrev EN:=a EM EM
abbrev p41:=a EN EN
lemma oO:Aug 1 27 46 0 594 24 0:=matrix_leaf (by decide)
abbrev TP:=c n3 n3
lemma TQ:Aug 1 6 12 0 30 7 0:=matrix_leaf (by decide)
abbrev vV:=a eQ eQ
abbrev p42:=j TP (m TQ (b vC vV))
lemma ryX:Aug 1 3 46 0 66 24 0:=matrix_leaf (by decide)
lemma ryY:Aug 1 4 46 0 88 24 0:=matrix_leaf (by decide)
abbrev p43:=b (f Jw Jw) Ow
abbrev p44:=a rB f1
lemma TR:Aug 1 6 14 0 30 9 0:=matrix_leaf (by decide)
abbrev TS:=v b2 eH
lemma ryZ:Aug 1 12 14 0 96 6 0:=matrix_leaf (by decide)
lemma p45:Aug 1 4 7 0 20 2 0:=matrix_leaf (by decide)
abbrev p46:=d uM (a p45 p45)
abbrev p47:=F 1 p46 p46
abbrev TT:=F 4 (l (b p44 p44) (m TR (b TS mY))) (B 4 ryZ (F 2 p47 p47))
abbrev ry0:=B 27 (h EN EN) (B 27 (h EM EM) (B 27 oO (B 27 oO (B 27 oO (B 27 oO (B 27 oO (B 27 oO (C 14 (C 7 (j p42 p42) (E 4 (s ryX (j a7 (b MJ aN))) (B 4 ryY (k p43 p43)))) (A 7 TT TT)))))))))
lemma p48:Aug 1 14 23 0 154 12 0:=matrix_leaf (by decide)
abbrev p49:=a p48 p48
abbrev p5A:=a Er (a Sz Sz)
abbrev TU:=d p5A p5A
abbrev p5B:=F 7 (a EA EA) (D 7 (c Ez Ez) (a (B 7 p49 TT) TU))
abbrev p5C:=D 7 p5B p5B
abbrev oP:=a iT vB
lemma p5D:Aug 1 3 23 0 42 9 0:=matrix_leaf (by decide)
abbrev p5E:=a p5D p5D
abbrev p5F:=c p5E p5E
abbrev TV:=m (v p08 (h (n n9 (n n9 (n n9 (n n9 (S 0 (m kV gM) dQ))))) (h oP oP))) (d (n p5F (c (j (c aQ aQ) (b qX pF2)) p5F)) (a Ty Ty))
lemma ry1:Aug 1 9 11 0 27 8 0:=matrix_leaf (by decide)
abbrev p5G:=d oD oD
abbrev EO:=a iJ zC
abbrev p5H:=c EO EO
lemma TW:Aug 1 4 9 0 9 0 3:=matrix_leaf (by decide)
lemma ry2:Aug 1 4 12 0 20 7 0:=matrix_leaf (by decide)
lemma EP:Aug 1 3 6 0 12 0 1:=matrix_leaf (by decide)
abbrev EQ:=a EP y9
abbrev TX:=g Rb EQ
abbrev p5I:=o bO TX
abbrev p5J:=c (z pW3 (k pYG (B 2 ry2 Ry))) (b (a p5I p5I) (a sT sT))
abbrev p5K:=A 13 (F 6 TV TV) (F 7 TV (x (m (b (a ry1 (h bH p5G)) (h p5H p5H)) (j (a mL mL) (h (s vO (s TW (m TW (j a9 (H 2 b0 Rx))))) (a rS rS)))) (D 2 p5J p5J)))
abbrev p5L:=B 25 p5K p5K
abbrev p5M:=D 50 p5L p5L
abbrev p5N:=C 100 p5M p5M
abbrev p5O:=F 400 (L 55 (a (a (a (a (F 16 (C 7 (d (f p4P p4P) (a p4Q p4Q)) p1V) (F 8 p4U p4U)) (a p4V p4V)) (d p4X p4X)) (d EL EL)) (d p4Y p4Y)) (L 28 (D 27 (h p41 p41) ry0) (L 14 p5C p5C))) (B 200 p5N p5N)
lemma p5P:Aug 1 3 46 0 87 17 0:=matrix_leaf (by decide)
abbrev p5Q:=a p5P p5P
abbrev p5R:=d (f p22 pVH) p5Q
abbrev TY:=g gR bA
abbrev p5S:=b eG eG
abbrev TZ:=b (b (g (b TY EQ) L7) (g r4 p5S)) (b ED (b S9 S9))
abbrev T0:=z TZ (t TZ TZ)
abbrev p5T:=m (l p5Q p5R) T0
abbrev p5U:=C 6 p5T p5T
abbrev p5V:=B 12 p5U p5U
abbrev vW:=b Ef S8
lemma p5W:Aug 1 2 23 0 34 6 0:=matrix_leaf (by decide)
lemma p5X:Aug 1 2 11 0 20 1 0:=matrix_leaf (by decide)
abbrev p5Y:=b (c p5W p5W) (b (c p5X p5X) fR)
abbrev T1:=D 2 p5Y pXE
abbrev T2:=b qI kA
lemma ry3:Aug 1 2 24 0 24 0 1:=matrix_leaf (by decide)
lemma ry4:Aug 1 2 24 0 24 12 0:=matrix_leaf (by decide)
abbrev p5Z:=f dK dK
abbrev p50:=a (C 5 (q T1 T1) (l T1 (n p5Y (k (c T2 nU) (D 2 (c ry3 ry4) p5Z))))) vW
abbrev T3:=w vW (w vW p50)
abbrev p51:=w vW T3
abbrev T4:=D 18 (w vW p51) (w T3 T3)
abbrev p52:=d (c iJ rY) (a TW oD)
lemma p53:Aug 1 7 9 0 18 0 5:=matrix_leaf (by decide)
abbrev T5:=g bE pV7
abbrev vX:=d dU dU
abbrev p54:=W vX (u sL sL)
abbrev p55:=O 3 gX zM
abbrev p56:=H 3 gX p55
abbrev p57:=H 3 gX p56
abbrev vY:=a c4 gV
abbrev vZ:=a e9 (a c1 c1)
abbrev T6:=s (b p54 p54) (b (u (n mF p57) vY) vZ)
abbrev T7:=a vS Tb
abbrev p58:=h i4 i4
abbrev p59:=D 9 (F 6 (s (a (v Sj (l cU vI)) (h p52 (a p53 T5))) T6) (s T6 T6)) (D 9 (a T7 T7) (w T7 (w vS (w vS (b (h Bi i4) p58)))))
lemma p6A:Aug 1 6 23 0 72 11 0:=matrix_leaf (by decide)
abbrev p6B:=b f7 (a p6A p6A)
abbrev p6C:=a p6B p6B
lemma p6D:Aug 1 6 46 0 108 28 0:=matrix_leaf (by decide)
abbrev p6E:=l T0 T0
abbrev ER:=w p50 p51
abbrev p6F:=C 18 ER ER
lemma p6G:Aug 1 28 46 0 476 29 0:=matrix_leaf (by decide)
lemma ry5:Aug 1 7 8 0 0 0 7:=matrix_leaf (by decide)
lemma ry6:Aug 1 7 8 0 0 8 0:=matrix_leaf (by decide)
abbrev T8:=a ry5 ry6
abbrev p6H:=h Rm (o cF T8)
abbrev T9:=g dR oG
abbrev Ua:=f nU (b q5 eL)
abbrev Ub:=t Ua Ua
lemma e1:Aug 1 7 46 0 119 29 0:=matrix_leaf (by decide)
abbrev ES:=T 1 dT dK
abbrev p6I:=t ES ES
abbrev p6J:=B 7 e1 (B 7 e1 (x (f (k eW (f d3 d3)) (b mD aN)) (k p6I p6I)))
abbrev Uc:=B 7 e1 p6J
abbrev Ud:=C 7 Uc Uc
abbrev p6K:=B 7 e1 (B 7 e1 Uc)
abbrev p6L:=E 7 e1 (D 7 e1 p6K)
abbrev Ue:=D 7 p6L p6L
lemma p6M:Aug 1 14 46 0 238 29 0:=matrix_leaf (by decide)
abbrev Uf:=f dT dK
abbrev p6N:=r Uf Uf
lemma p6O:Aug 1 7 46 0 196 18 0:=matrix_leaf (by decide)
lemma ry7:Aug 1 7 23 0 35 18 0:=matrix_leaf (by decide)
abbrev p6P:=d (B 7 ry7 p4L) (a EF Tr)
lemma p6Q:Aug 1 7 9 0 0 9 0:=matrix_leaf (by decide)
lemma p6R:Aug 1 7 9 0 0 0 7:=matrix_leaf (by decide)
abbrev ET:=a p6R p6Q
abbrev p6S:=a p6P (h (g j8 (h (a p6Q ET) (g g7 (d fL fL)))) pVN)
lemma p6T:Aug 1 12 14 0 42 0 9:=matrix_leaf (by decide)
abbrev kE:=c R4 pVM
abbrev p6U:=a (B 7 (h dJ (a p6T p6T)) p6P) (h (g (g R4 kE) p0W) S6)
abbrev p6V:=D 14 (B 14 (B 7 p6M (d (x p23 (k p6N p6N)) (a p6O p6O))) (A 7 p6S p6S)) (A 7 p6U p6U)
lemma oQ:Aug 1 5 14 0 35 7 0:=matrix_leaf (by decide)
abbrev Ug:=a oQ (a oQ oQ)
abbrev p6W:=E 7 hV (A 4 hK (F 2 Ci Ci))
abbrev p6X:=c hV (a hV hV)
abbrev p6Y:=d p6W (d p6X p6X)
abbrev p6Z:=a DK DK
abbrev p60:=a e1 (a e1 e1)
abbrev p61:=a p60 p60
abbrev p62:=g p6K (c p61 p61)
abbrev p63:=C 14 (D 14 (B 14 (B 21 p6M (A 7 (F 7 (C 7 Ug p6W) p6Y) (F 7 (a DK p6Z) p6Y))) Ud) Ue) (B 7 p62 p62)
abbrev EU:=b p49 vP
abbrev p64:=a Tk Tk
abbrev p65:=g f7 TE
abbrev p66:=b (a TU TU) (g p36 (c p65 p65))
lemma ry8:Aug 1 14 42 0 0 42 0:=matrix_leaf (by decide)
lemma ry9:Aug 1 14 42 0 0 0 14:=matrix_leaf (by decide)
abbrev p67:=g uF (c uF uF)
abbrev p68:=a qH (a qH qH)
abbrev p69:=g qH (c p68 p68)
abbrev EV:=b p69 p69
abbrev p7A:=c EV EV
lemma EW:Aug 1 21 23 0 252 11 0:=matrix_leaf (by decide)
abbrev p7B:=a EW (a EW EW)
abbrev p7C:=a EW (a p7B p7B)
abbrev p7D:=h p7C p7C
abbrev p7E:=h (g (B 7 EU (B 7 EU (B 7 EU (B 7 EU (d p6J (b p64 p64)))))) (c p66 p66)) (h (c (a (a (a ry8 ry9) (g uF (d p67 p67))) (d EV EV)) (c p7A p7A)) (a p7D p7D))
abbrev p7F:=A 287 (D 165 (F 54 (D 27 (D 24 p5V p5V) T4) (D 27 T4 T4)) (F 72 (D 36 (D 15 (A 21 p59 p59) (B 12 (l p6C (d (m p6D (m p6D p5R)) p6C)) (B 6 p6E p6E))) (D 18 ER ER)) (B 36 p6F p6F))) (D 14 (F 126 (D 70 (B 28 (B 28 (B 21 p6G (B 21 p6G (C 7 (A 7 (F 7 (h j7 j7) p6H) (F 7 (d T9 (h nR nR)) p6H)) (x (z Ua Ub) (q Ub Ub))))) (C 14 Ud Ud)) (C 14 Ue Ue)) (D 35 p6V p6V)) (B 63 p63 p63)) (B 7 p7E p7E))
lemma rJN:Aug 46 291 334 6683 0 0 0:=F 4462 (A 1026 (C 420 (A 385 (L 195 pUV pUV) (D 196 (F 108 (D 27 (B 27 D1 D1) (B 27 pUW (B 27 D4 RU))) (D 27 (B 27 (B 27 pUG pUH) D1) (B 27 pUW (B 27 (a RX RX) RU)))) (B 98 pVR pVR))) (D 210 pWN pWN)) (F 513 pZJ pZJ)) (F 2122 (F 994 (C 586 (A 400 (D 180 (F 90 pZW pZW) (B 90 pZ8 pZ8)) (L 190 (B 105 p0R p0R) (B 110 (B 40 p0S p0S) (B 55 vD (F 28 (B 27 D4 pUI) (F 14 p00 p00)))))) (A 328 (L 129 p11 p11) (D 276 (B 26 p2C p2C) ryT))) (C 497 p4N p4N)) (F 1162 (F 480 p5O p5O) (C 581 p7F p7F)))
lemma Uh:Aug 1 25 256 0 475 237 0:=matrix_leaf (by decide)
abbrev kF:=S 0 Dw a2
lemma Ui:Aug 1 2 16 0 16 0 1:=matrix_leaf (by decide)
abbrev v0:=c Ui Ui
abbrev p7G:=b eS c7
abbrev Uj:=b (b kF v0) (b p7G p7G)
abbrev EX:=h jS jS
abbrev p7H:=b EX EX
abbrev p7I:=d (q Uj (r Uj Uj)) (b (b p7H p7H) (b (o (g bK m4) CA) (a pnU KO)))
abbrev p7J:=j p7I p7I
abbrev v1:=b fD aU
abbrev p7K:=b v1 bJ
lemma rzA:Aug 1 3 16 0 0 0 3:=matrix_leaf (by decide)
lemma rzB:Aug 1 3 16 0 0 16 0:=matrix_leaf (by decide)
abbrev cK:=a rzA rzB
abbrev Uk:=b p7K cK
abbrev Ul:=b Kk aU
abbrev EY:=b Ul aC
abbrev p7L:=b EY cK
lemma rzC:Aug 1 3 32 0 0 0 3:=matrix_leaf (by decide)
lemma rzD:Aug 1 3 32 0 0 32 0:=matrix_leaf (by decide)
abbrev Um:=a rzC rzD
abbrev p7M:=b h9 h9
abbrev Un:=b p7M p7M
abbrev p7N:=b Un Un
lemma rzE:Aug 1 3 17 0 0 0 3:=matrix_leaf (by decide)
abbrev e2:=a rzE IN
abbrev p7O:=b nK e2
lemma rzF:Aug 1 3 34 0 0 0 3:=matrix_leaf (by decide)
lemma rzG:Aug 1 3 34 0 0 34 0:=matrix_leaf (by decide)
abbrev Uo:=a rzF rzG
abbrev p7P:=d (f (f Uk Uk) (b p7L Um)) (b p7N (b p7O Uo))
abbrev p7Q:=b (b (g n4 a2) aC) cK
abbrev p7R:=b p7Q Um
lemma rzH:Aug 1 4 16 0 0 16 0:=matrix_leaf (by decide)
lemma rzI:Aug 1 4 16 0 0 0 4:=matrix_leaf (by decide)
abbrev Up:=Z 2 0 0 (U (V (U gN))) cP
abbrev Uq:=b Up Up
abbrev v2:=b Uq Uq
abbrev p7S:=b v2 v2
abbrev p7T:=b (b (b pQT C5) (a rzH rzI)) (d p7S p7S)
abbrev p7U:=f p7T p7T
lemma rzJ:Aug 1 25 256 0 526 235 0:=matrix_leaf (by decide)
abbrev p7V:=W vX (c fP fP)
abbrev p7W:=h p7V p7V
abbrev EZ:=h p7W p7W
abbrev Ur:=a iQ vX
abbrev kG:=c iQ Ur
abbrev E0:=h kG kG
abbrev p7X:=h E0 E0
abbrev Us:=c u1 QZ
abbrev p7Y:=k EZ (F 2 (d CL CL) (Y 10 0 2 CL (U (f Us Us))))
abbrev p7Z:=b E0 E0
abbrev E1:=a LZ A8
abbrev p70:=b E1 E1
lemma rzK:Aug 1 7 64 0 49 57 0:=matrix_leaf (by decide)
lemma rzL:Aug 1 3 64 0 117 25 0:=matrix_leaf (by decide)
lemma rzM:Aug 1 6 64 0 24 60 0:=matrix_leaf (by decide)
lemma p71:Aug 1 2 32 0 32 0 1:=matrix_leaf (by decide)
abbrev Ut:=b (b (S 0 pQS a2) v0) (c p71 p71)
abbrev p72:=l (b (b p7Z p7Z) (b (o (g iQ kG) (c E1 E1)) (c p70 p70))) (m rzK (n rzL (m rzM (q Ut (r Ut Ut)))))
abbrev p73:=C 6 (A 4 (k (b EZ EZ) (k EZ (F 2 p7X (g (r dK dK) (c l9 l9))))) (k p7Y p7Y)) (j p72 p72)
abbrev h2:=T 0 a6 a6
abbrev kH:=b h2 h2
abbrev p74:=T 0 cP eF
abbrev Uu:=b p74 p74
abbrev Uv:=b Uu Uu
abbrev p75:=b Uv Uv
abbrev E2:=b (b (b (b Dw a2) kH) (b kH kH)) p75
abbrev p76:=b p7K aL
abbrev E3:=b pSD bJ
abbrev Uw:=b aT aT
abbrev E4:=b Uw Uw
abbrev kI:=b E4 E4
abbrev oR:=b b4 b4
abbrev Ux:=b oR bR
abbrev p77:=b kI kI
abbrev Uy:=b hA hA
abbrev p78:=c Uy Uy
abbrev E5:=c fG fG
abbrev p79:=p y9 E5
abbrev p8A:=c p79 p79
abbrev p8B:=b (b (L 3 qQ (m qQ (m qQ PC))) (c p78 p78)) (b p8A p8A)
abbrev p8C:=j p8B p8B
abbrev p8D:=b fG eR
abbrev E6:=c p8D p8D
abbrev Uz:=c E6 E6
abbrev p8E:=c dQ dQ
abbrev p8F:=c eR eR
abbrev p8G:=b eR eR
abbrev p8H:=c p8G p8G
abbrev p8I:=h hA hA
abbrev p8J:=u PC (c p8I p8I)
abbrev p8K:=b (j p8J p8J) Uz
abbrev UA:=E 24 (j (z E2 (t E2 E2)) (d (f (f p76 p76) (b (b E3 aL) kI)) (b (b Ux kI) p77))) (A 12 (A 6 p8C p8C) (A 12 (b (b Uz Uz) (b (p (a sQ p8E) (c p8F p8F)) (c p8H p8H))) (A 6 p8K p8K)))
abbrev UB:=d oL oL
lemma p8L:Aug 1 3 16 0 30 6 0:=matrix_leaf (by decide)
lemma rzN:Aug 1 6 16 0 6 15 0:=matrix_leaf (by decide)
lemma UC:Aug 1 6 8 0 0 8 0:=matrix_leaf (by decide)
lemma rzO:Aug 1 6 8 0 0 0 6:=matrix_leaf (by decide)
abbrev E7:=a UC rzO
abbrev p8M:=a (l (b UB UB) (n p8L (m rzN (b Rq E7)))) (h DY DY)
abbrev p8N:=v p8M p8M
abbrev UD:=F 6 p8N p8N
abbrev UE:=A 12 UD UD
lemma rzP:Aug 1 6 26 0 96 10 0:=matrix_leaf (by decide)
abbrev p8O:=o Jj pkS
abbrev p8P:=c OE OE
abbrev p8Q:=b dQ dQ
abbrev p8R:=g r4 p8Q
abbrev p8S:=p iV p8R
abbrev E8:=c p8S p8S
abbrev p8T:=u Cx Cx
abbrev E9:=c Pz mV
abbrev Fa:=c E9 E9
abbrev Fb:=h (n cC pxH) Fa
abbrev UF:=a iQ Am
abbrev v3:=c dG dG
abbrev p8U:=h v3 v3
abbrev p8V:=l (b p8T p8T) (c (b Fb (h UF UF)) (b p8U p8U))
abbrev p8W:=b bQ aB
abbrev e3:=h hI hI
abbrev oS:=b e3 e3
abbrev p8X:=b oL oL
abbrev p8Y:=b p8X p8X
lemma rzQ:Aug 1 6 32 0 6 31 0:=matrix_leaf (by decide)
abbrev p8Z:=b (W bK pBK) pIK
abbrev p80:=a rzQ (b p8Z p8Z)
abbrev Fc:=a (b (b (b Fb e3) oS) (b oS oS)) (b p80 p80)
abbrev p81:=j (j (a (b (n p8W (b Oi iN)) oS) (d p8Y p8Y)) (j (p OO pDG) (G 3 hO (p (O 3 hX Tv) pDJ)))) Fc
abbrev UG:=A 6 p81 (j Fc Fc)
lemma Fd:Aug 1 6 6 0 12 0 4:=matrix_leaf (by decide)
abbrev p82:=u SD SD
abbrev p83:=b nF nF
abbrev Fe:=b p83 oL
abbrev p84:=c Fe Fe
abbrev UH:=c p84 p84
abbrev UI:=b (b (b (u (m Fd (X 9 0 3 Fd (V vC))) pl7) (u p82 p82)) UH) (b UH UH)
abbrev p85:=j UI UI
lemma rzR:Aug 1 6 256 0 852 114 0:=matrix_leaf (by decide)
abbrev p86:=l Fc UI
lemma rzS:Aug 1 3 32 0 15 27 0:=matrix_leaf (by decide)
abbrev UJ:=b aC h9
abbrev UK:=u aG d2
abbrev p87:=b UK UK
abbrev p88:=b p87 p87
abbrev p89:=b Fe Fe
lemma rzT:Aug 1 3 128 0 213 57 0:=matrix_leaf (by decide)
lemma rzU:Aug 1 3 128 0 45 113 0:=matrix_leaf (by decide)
abbrev p9A:=b E3 cK
abbrev p9B:=l (b (b (a rzS (b UJ cK)) (b p88 p88)) (b p89 p89)) (n rzT (m rzU (f (f p9A p9A) (b p7Q Un))))
abbrev p9C:=C 15 (A 6 p86 p86) (C 6 p81 (m p9B p9B))
abbrev p9D:=C 54 (C 27 (C 15 UG UG) (C 15 (A 6 p85 p85) (E 15 rzR UG))) (A 27 p9C p9C)
abbrev p9E:=X 15 0 3 eQ (V zB)
abbrev p9F:=X 15 0 3 eQ (V p9E)
abbrev UM:=a vV vV
abbrev Ff:=a cC cC
abbrev UN:=c Ff Ff
abbrev f8:=h UN UN
abbrev UO:=c f8 f8
abbrev v4:=b f8 f8
abbrev Fg:=c v4 v4
abbrev p9G:=b (b (Z 15 3 0 (U (V (U p9F))) (V (U UM))) UO) Fg
abbrev p9H:=b v4 v4
abbrev p9I:=j (j p9G p9G) (b (b (b (u (m eQ p9E) (X 18 0 0 vV (V vV))) UO) Fg) (c p9H p9H))
abbrev p9J:=b aL aL
abbrev e4:=b a3 d1
abbrev p9K:=b Ux Ux
abbrev v5:=d (b (b (b (b nY aC) aL) p9J) (b (b tZ tZ) e4)) (b p9K p9K)
abbrev p9L:=a UC UC
abbrev UP:=h (a EP EP) aJ
lemma UQ:Aug 1 6 16 0 48 8 0:=matrix_leaf (by decide)
lemma p9M:Aug 1 6 32 0 96 16 0:=matrix_leaf (by decide)
lemma p9N:Aug 1 6 64 0 192 32 0:=matrix_leaf (by decide)
lemma p9O:Aug 1 6 32 0 48 24 0:=matrix_leaf (by decide)
lemma p9P:Aug 1 6 16 0 24 12 0:=matrix_leaf (by decide)
abbrev p9Q:=a H7 H7
lemma p9R:Aug 1 6 64 0 72 52 0:=matrix_leaf (by decide)
abbrev UR:=b (b v1 aC) cK
abbrev US:=b aU d7
abbrev UT:=b eP bJ
abbrev p9S:=b UT UT
abbrev Fh:=b (b kF kH) Uv
abbrev UU:=b (b (u p9F UM) UO) Fg
abbrev p9T:=p cC e3
abbrev p9U:=b pE0 (a p9T p9T)
abbrev p9V:=b UU (b p9U p9U)
abbrev p9W:=A 15 (C 6 p9I (s v5 (a v5 (b (b (b (b p9L UP) (a UQ UQ)) (a p9M p9M)) (a p9N p9N))))) (C 6 (w (b (b (a p9O p9O) (b (a p9P p9P) (o (d aH p9Q) (a mM mM)))) (a p9R p9R)) (B 6 (d (f (f UR UR) (b p7L kI)) (b p77 (b kI (b US vE)))) (j (d (f (f E3 E3) UR) (b p9S p9S)) (q Fh (r Fh Fh))))) (j p9V p9V))
lemma p9X:Aug 1 2 32 0 48 8 0:=matrix_leaf (by decide)
lemma p9Y:Aug 1 2 16 0 24 4 0:=matrix_leaf (by decide)
abbrev UV:=c p9Y p9Y
lemma p9Z:Aug 1 2 7 0 12 1 0:=matrix_leaf (by decide)
lemma p90:Aug 1 2 64 0 104 12 0:=matrix_leaf (by decide)
lemma p91:Aug 1 2 128 0 208 24 0:=matrix_leaf (by decide)
abbrev p92:=f E2 (b Fh p75)
abbrev oT:=a vT vT
lemma UW:Aug 1 6 16 0 48 0 3:=matrix_leaf (by decide)
abbrev p93:=b mY rT
abbrev UX:=b p93 p93
abbrev p94:=a UX UX
abbrev p95:=b p2J Ts
abbrev Fi:=a qO qO
abbrev p96:=c Fi Fi
abbrev p97:=d (c (B 6 y7 (s p95 p95)) Fi) p96
abbrev p98:=b MW aZ
abbrev UY:=b cA aU
lemma p99:Aug 1 3 18 0 39 5 0:=matrix_leaf (by decide)
abbrev UZ:=d (c (a (d (f p98 UY) (a p99 p99)) qO) Fi) p96
abbrev qaA:=o (c rS PD) (u CV CV)
abbrev qaB:=F 6 (h qaA qaA) p97
abbrev qaC:=m v5 v5
abbrev qaD:=D 6 qaC qaC
abbrev qaE:=C 76 (C 30 p9W p9W) (C 54 (E 18 (E 4 (b (b (b (c p9X p9X) (b UV (b (c p9Z p9Z) eI))) (c p90 p90)) (c p91 p91)) (D 2 p92 p92)) (A 9 (j (j UU UU) (c (b (b (b (h eH hX) oT) (a UW UW)) UX) (b p94 p94))) p9I)) (A 27 (A 12 (A 6 (v p97 UZ) (v UZ UZ)) (A 6 qaB qaB)) (C 15 qaD (E 12 v5 qaD))))
abbrev qaF:=B 136 qaE qaE
abbrev qaG:=B 544 (B 222 (B 186 (C 24 (B 25 Uh (B 25 Uh (B 25 Uh (C 13 (A 6 p7J p7J) (C 7 (j p7P p7P) (x (f (f p7R p7R) (b (b Uk Um) p7N)) (k p7U p7U))))))) (B 24 rzJ (A 12 p73 p73))) (C 96 (C 60 UA (C 30 UA UA)) (A 48 (A 24 UE UE) (A 24 UE (A 12 UD (F 6 (l pT8 (c (m rzP (b p8O p8P)) (b E8 E8))) (v p8V p8V))))))) (B 111 p9D p9D)) (B 272 qaF qaF)
abbrev U0:=C 1001 qaG qaG
lemma rJO:Aug 47 256 300 6006 0 0 0:=F 4004 U0 (C 2002 U0 U0)
lemma rzV:Aug 1 8 57 0 32 53 0:=matrix_leaf (by decide)
lemma U1:Aug 1 2 28 0 28 0 1:=matrix_leaf (by decide)
abbrev v6:=c U1 U1
abbrev qaH:=f aW n5
abbrev qaI:=f v6 qaH
abbrev U2:=r qaI qaI
lemma rzW:Aug 1 9 27 0 27 0 8:=matrix_leaf (by decide)
lemma qaJ:Aug 1 9 27 0 27 24 0:=matrix_leaf (by decide)
abbrev qaK:=u d2 d2
abbrev U3:=a pGA Pn
lemma qaL:Aug 1 6 15 0 15 0 5:=matrix_leaf (by decide)
abbrev qaM:=d (B 4 rzV (q U2 U2)) (b (a rzW (a qaJ qaJ)) (d (b (b mN (b qaK qaK)) tU) (b (g fZ U3) (a qaL (d uZ (d uZ uZ))))))
abbrev qaN:=B 4 qaM qaM
abbrev qaO:=B 8 qaN qaN
abbrev qaP:=C 16 qaO qaO
abbrev qaQ:=F 32 qaP qaP
abbrev qaR:=F 64 qaQ qaQ
abbrev U4:=b aX aX
abbrev kJ:=S 0 r0 a6
abbrev oU:=T 1 aK kJ
abbrev qaS:=f aX oU
abbrev U5:=b (f U4 qaS) (b U4 (b aX f2))
abbrev qaT:=z U5 (t U5 U5)
abbrev Fj:=b aA aR
abbrev v7:=o g6 aU
abbrev v8:=b v7 bJ
abbrev qaU:=f Fj (f aA v8)
abbrev v9:=b v7 aC
abbrev kK:=f aR v9
abbrev wA:=b aA cJ
abbrev U6:=b Fj wA
lemma qaV:Aug 1 3 228 0 525 53 0:=matrix_leaf (by decide)
lemma qaW:Aug 1 6 14 0 28 0 4:=matrix_leaf (by decide)
abbrev U7:=Y 7 0 0 aX (U bW)
lemma rzX:Aug 1 3 29 0 12 25 0:=matrix_leaf (by decide)
abbrev qaX:=b tO tO
abbrev qaY:=j (b (a qaW (d aX U7)) pU) (n rzX (j qaX (g j0 RJ)))
abbrev qaZ:=l qaY qaY
lemma U8:Aug 1 12 27 0 135 0 7:=matrix_leaf (by decide)
lemma rzY:Aug 1 12 15 0 45 0 9:=matrix_leaf (by decide)
abbrev U9:=a rJ rJ
lemma Fk:Aug 1 12 15 0 75 0 7:=matrix_leaf (by decide)
abbrev Va:=a Fk Fk
lemma Vb:Aug 1 12 57 0 285 0 7:=matrix_leaf (by decide)
abbrev qa0:=f cX uR
abbrev qa1:=c cX cX
abbrev Vc:=b j4 a9
abbrev qa2:=f dN Vc
abbrev Fl:=b Q3 (d wA wA)
abbrev qa3:=f aW oU
abbrev qa4:=f v6 qa3
lemma rzZ:Aug 1 4 28 0 0 0 4:=matrix_leaf (by decide)
abbrev Vd:=a Oh rzZ
lemma rz0:Aug 1 4 7 0 0 7 0:=matrix_leaf (by decide)
lemma rz1:Aug 1 4 7 0 0 0 4:=matrix_leaf (by decide)
abbrev kL:=a rz0 rz1
abbrev Ve:=c mT mT
abbrev qa5:=b kE Ve
abbrev wB:=u d0 d0
abbrev Vf:=c lB lB
abbrev qa6:=b wB Vf
abbrev Vg:=m iV eC
abbrev Vh:=s iV Vg
abbrev qa7:=j iR (p Vh iR)
abbrev qa8:=b mT mT
abbrev qa9:=k m5 (r kJ kJ)
lemma Vi:Aug 1 4 15 0 15 0 3:=matrix_leaf (by decide)
abbrev qbA:=c qa9 (a Vi Vi)
lemma qbB:Aug 1 3 114 0 114 0 2:=matrix_leaf (by decide)
abbrev qbC:=b oR oR
abbrev Vj:=j aA pSO
abbrev Vk:=A 18 (w (A 6 qaZ qaZ) (b (A 9 (a U8 (a U8 U8)) (b (w rzY (F 6 (d vR U9) (v DG DG))) (a Fk Va))) (a Vb (a Vb Vb)))) (B 15 (d (n (b n0 n0) (f (t qa0 qa0) (f qa1 (f nW qa2)))) (b Fl Fl)) (C 6 (D 6 (f (r qa4 qa4) (f Vd (f h1 (f kL (b (W b0 zA) a9))))) (j (j qa5 (j qa6 qa7)) (j (c qa8 qa8) (j Ve qbA)))) (B 6 (d (a qbB qbB) uY) (j (d (j qbC Vj) pPK) pP1))))
abbrev Vl:=D 39 Vk Vk
abbrev qbD:=o pnC jU
abbrev qbE:=c (B 1 sZ qbD) (h vY vY)
abbrev qbF:=L 1 qbE qbE
lemma qbG:Aug 1 4 7 0 7 0 3:=matrix_leaf (by decide)
abbrev Vm:=b (c qbG (a qbG cF)) (c dN dN)
abbrev kM:=h lR lR
abbrev qbH:=j (L 2 qbF qbF) (m (g Vm (c Vm Vm)) (h (s kM (m (a tT tT) (n pfZ (b Ji dS)))) pY8))
abbrev qbI:=g bF gW
abbrev Vn:=g psS qbI
abbrev qbJ:=b (F 1 Vn Vn) RR
abbrev qbK:=B 2 qbJ qbJ
abbrev qbL:=A 8 qbH (D 4 qbK qbK)
abbrev Fm:=o cE (X 5 0 0 fF (V fF))
lemma rz2:Aug 1 4 28 0 28 21 0:=matrix_leaf (by decide)
lemma qbM:Aug 1 4 28 0 28 0 3:=matrix_leaf (by decide)
abbrev qbN:=a qbM qbM
abbrev qbO:=c (k kC (f Fm Fm)) (g rz2 (c qbN qbN))
abbrev qbP:=b CE (b Oy p2S)
abbrev Fn:=c tQ tQ
abbrev qbQ:=c Fn Fn
abbrev qbR:=d rZ l6
abbrev Fo:=d dP dP
lemma Fp:Aug 1 7 12 0 35 7 0:=matrix_leaf (by decide)
abbrev Vo:=a Fp EE
lemma rz3:Aug 1 6 8 0 6 7 0:=matrix_leaf (by decide)
abbrev qbS:=a Fp Fp
abbrev oV:=a Fp (a qbS qbS)
abbrev Vp:=h oV oV
lemma wC:Aug 1 5 12 0 35 5 0:=matrix_leaf (by decide)
abbrev Vq:=c gZ lG
abbrev qbT:=B 5 wC (k (n mF pwG) (L 1 Vq Vq))
lemma Vr:Aug 1 10 12 0 70 5 0:=matrix_leaf (by decide)
lemma qbU:Aug 1 5 6 0 30 0 0:=matrix_leaf (by decide)
abbrev qbV:=h aJ (a qbU qbU)
abbrev qbW:=a Vr Vr
abbrev qbX:=a wC wC
abbrev Vs:=a wC qbX
abbrev qbY:=b (h (D 5 Vs qbT) oV) (a Fk (a Va Va))
abbrev qbZ:=d dY qP
abbrev qb0:=B 1 c4 qbZ
abbrev qb1:=Z 0 0 0 (U (V (U SA))) (V (U SA))
abbrev qb2:=b (b (L 1 qb0 qb0) CB) (o (c c4 vY) (h qb1 qb1))
abbrev qb3:=D 2 qb2 qb2
abbrev qb4:=A 8 qbH (D 4 qb3 qb3)
abbrev qb5:=D 15 qb4 qb4
abbrev qb6:=b aA pTK
abbrev qb7:=a (d (j qbC (j aA j0)) (b a1 qb6)) Fl
abbrev Vt:=l qb7 qb7
abbrev qb8:=d (n n0 pSQ) Fl
abbrev rz4:=C 219 (C 120 (E 78 (l (j qaT qaT) (d (f (f qaU qaU) (b (f Fj kK) U6)) (a qaV qaV))) Vl) (A 60 (A 30 (D 15 qbL qbL) (D 15 (A 8 (s (D 2 qbO qbO) (n (a qbP qbP) (b (b (c (n t0 (n t0 (H 3 gX p57))) Fn) (c e9 (a e9 pC6))) (b qbQ qbQ)))) (B 5 (m (b (h qbR qbR) (d Cf (g bV Fo))) (j (h Vo Vo) (v Vo (h (m rz3 Rq) (h Ur Ur))))) (A 5 Vp (F 5 oV (c qbT (a wC ID)))))) (A 10 (b (u (a (B 5 Vr (h (G 3 (r zX zX) pvL) qbV)) (a qbW qbW)) (c oV oV)) (a Vp Vp)) (B 5 qbY qbY)))) (A 30 qb5 qb5))) (C 141 Vl (E 102 Vk (E 78 (A 12 (A 6 Vt Vt) (A 6 Vt (m qb8 qb8))) Vl)))
abbrev qb9:=B 426 (A 128 qaR qaR) rz4
abbrev Vu:=h Eh Eh
abbrev Fq:=h (v (h Vu Vu) (l (b mN mN) (n oR pBB))) (p aA (p hV (g aA (d dL dL))))
abbrev qcA:=v Fq Fq
abbrev qcB:=A 6 qcA qcA
abbrev h3:=b bU aB
abbrev qcC:=d h3 h3
lemma wD:Aug 1 6 17 0 51 0 3:=matrix_leaf (by decide)
abbrev Vv:=a wD wD
abbrev kN:=a wD Vv
abbrev qcD:=c kN kN
abbrev qcE:=a cH cH
abbrev f9:=b aG aA
abbrev Fr:=d f9 f9
lemma qcF:Aug 1 6 18 0 54 9 0:=matrix_leaf (by decide)
abbrev qcG:=l (b (c (j oT p06) (a qcC qcC)) qcD) (c (b (j (a oT oT) (h Tv qcE)) (a Fr Fr)) (b (b (a tS f8) (p bG (X 12 0 0 (V Fd) (a Fd Kz)))) (a qcF l7)))
abbrev qcH:=p fU Vu
abbrev qcI:=a qcH qcH
abbrev qcJ:=d (b (u (m e9 O7) vZ) AB) (b qcI qcI)
abbrev Vw:=b kN kN
abbrev qcK:=O 3 aZ nC
abbrev Vx:=j (b (b (j f8 (v UN hK)) kN) Vw) (j Vw (j kN (b (v Fa qcK) l4)))
abbrev qcL:=b f9 f9
abbrev Fs:=b eP d7
abbrev oW:=d (j (b qcL qcL) (j e4 (j f9 RZ))) (b (b e4 e4) (b e4 (b Fs bR)))
lemma Vy:Aug 1 6 17 0 36 11 0:=matrix_leaf (by decide)
abbrev qcM:=a Vy Vy
abbrev wE:=b N4 g9
lemma qcN:Aug 1 6 34 0 102 17 0:=matrix_leaf (by decide)
lemma qcO:Aug 1 6 69 0 192 37 0:=matrix_leaf (by decide)
abbrev qcP:=a oW (b (b (b qcM (d wE (d wE wE))) (a qcN qcN)) (a qcO qcO))
abbrev qcQ:=s Vx qcP
abbrev Vz:=c l0 sK
abbrev VA:=Z 0 0 0 (U (V (U cS))) (V (U cS))
abbrev qcR:=p Vz (h VA VA)
abbrev qcS:=b (b qcR qcR) l7
abbrev qcT:=b bU cN
abbrev VB:=b qcT qcT
lemma rz5:Aug 1 3 35 0 0 0 3:=matrix_leaf (by decide)
lemma rz6:Aug 1 3 35 0 0 35 0:=matrix_leaf (by decide)
abbrev Ft:=j Jd p56
abbrev qcU:=c BI BI
abbrev VC:=b DL bJ
abbrev VD:=l hJ VC
abbrev qcV:=g wD qcD
lemma oX:Aug 1 2 15 0 10 10 0:=matrix_leaf (by decide)
abbrev qcW:=g oX (g oX (g oX Rs))
abbrev qcX:=n oA (n oA (j dN (b (n gI eC) a9)))
abbrev qcY:=a qcX mX
abbrev qcZ:=g (m iJ D5) eR
abbrev qc0:=g cQ Ff
abbrev qc1:=h qc0 cH
abbrev qc2:=k (b Fr Fr) (k Vv (f qc1 qc1))
abbrev VE:=B 2 qc2 qc2
abbrev qc3:=A 15 (A 6 (b (F 9 qcU (D 9 BI (D 6 VD (m VD VD)))) (g wD (d qcV qcV))) (A 6 (h (c qcW M8) pvQ) (h (s qcY qcY) (g mW qcU)))) (C 8 (D 4 (j Vw (j kN (b qcZ l4))) VE) (D 4 VE VE))
abbrev qc4:=C 45 (A 24 (B 12 qcB qcB) (A 12 (C 6 qcG qcG) (F 6 (m Fq Fq) (v qcJ qcJ)))) (C 30 (C 6 qcQ (s (j (b qcS qcS) (n (b VB (a rz5 rz6)) (j (c Uo Uo) (j (c e2 e2) (b Ft (c nV nV)))))) qcP)) qc3)
lemma qc5:Aug 1 3 8 0 9 5 0:=matrix_leaf (by decide)
abbrev qc6:=c qc5 eP
abbrev VF:=c qc6 qc6
abbrev qc7:=X 3 0 0 d9 (V aG)
abbrev VG:=b qc7 qc7
lemma rz7:Aug 1 3 17 0 24 9 0:=matrix_leaf (by decide)
abbrev qc8:=c rz7 f9
abbrev qc9:=c qc8 qc8
lemma rz8:Aug 1 3 34 0 51 17 0:=matrix_leaf (by decide)
abbrev qdA:=c rz8 e4
abbrev qdB:=c qdA qdA
lemma rz9:Aug 1 12 69 0 384 37 0:=matrix_leaf (by decide)
lemma qdC:Aug 1 8 12 0 48 6 0:=matrix_leaf (by decide)
abbrev qdD:=v (a qdC qdC) (l U9 p09)
lemma qdE:Aug 1 12 35 0 210 0 6:=matrix_leaf (by decide)
abbrev qdF:=l oW oW
abbrev VH:=B 12 (A 6 (b (b (v (h VF VF) (l Ld (g dI (b VG VG)))) (d qc9 qc9)) (d qdB qdB)) (B 6 rz9 (b (j qdD qdD) (a qdE qdE)))) (B 6 qdF qdF)
abbrev VI:=b h3 h3
lemma qdG:Aug 1 6 34 0 102 0 3:=matrix_leaf (by decide)
abbrev qdH:=D 12 oW (B 6 (j (d (b (b (j aC D5) f9) e4) (b e4 VI)) (j (a qdG qdG) (j Vv pUZ))) Vx)
abbrev qdI:=C 30 (C 9 (D 9 oW (B 6 oW Vx)) qcQ) qc3
abbrev qdJ:=C 195 (B 93 qc4 qc4) (C 102 (C 51 (D 21 VH VH) (D 30 VH (D 15 qdH qdH))) (B 51 qdI qdI))
lemma qdK:Aug 1 34 228 0 952 200 0:=matrix_leaf (by decide)
lemma qdL:Aug 1 2 15 1 14 0 0:=matrix_leaf (by decide)
abbrev Fu:=f a1 (f aA (g qdL f0))
abbrev VJ:=f aA u0
abbrev Fv:=f a1 VJ
abbrev VK:=f (f Fu Fu) (b Fv U6)
abbrev qdM:=s VK VK
abbrev Fw:=C 6 qdM qdM
abbrev qdN:=E 12 VK Fw
abbrev qdO:=B 51 qdK (B 51 qdK (C 27 (C 12 Fw Fw) (C 15 Fw qdN)))
abbrev VL:=E 1 qE fO
abbrev qdP:=h (c (F 1 VL VL) BU) (c BU BU)
abbrev VM:=a uV uV
abbrev qdQ:=b (k qdP qdP) (c VM VM)
lemma rAA:Aug 1 9 15 0 0 0 9:=matrix_leaf (by decide)
lemma rAB:Aug 1 9 15 0 0 15 0:=matrix_leaf (by decide)
abbrev wF:=a rAA rAB
lemma rAC:Aug 1 9 31 0 0 0 9:=matrix_leaf (by decide)
lemma rAD:Aug 1 9 31 0 0 31 0:=matrix_leaf (by decide)
abbrev qdR:=b (b (o c7 (W bE Eg)) wF) (a rAC rAD)
lemma rAE:Aug 1 9 114 0 18 112 0:=matrix_leaf (by decide)
lemma rAF:Aug 1 4 29 0 0 29 0:=matrix_leaf (by decide)
lemma rAG:Aug 1 4 29 0 0 0 4:=matrix_leaf (by decide)
abbrev qdS:=b (k h1 (r QK QK)) (a rAF rAG)
abbrev qdT:=c RB RB
abbrev qdU:=f bD bD
abbrev VN:=k v6 (k aW (k aK qdU))
lemma rAH:Aug 1 3 28 0 0 0 3:=matrix_leaf (by decide)
lemma rAI:Aug 1 3 28 0 0 28 0:=matrix_leaf (by decide)
abbrev wG:=a rAH rAI
abbrev qdV:=j aR (j aY nY)
abbrev qdW:=j wG qdV
lemma rAJ:Aug 1 3 57 0 0 0 3:=matrix_leaf (by decide)
lemma rAK:Aug 1 3 57 0 0 57 0:=matrix_leaf (by decide)
abbrev VO:=a rAJ rAK
abbrev qdX:=w (b qdR qdR) (w rAE (C 5 (k qdS qdS) (l (k qdT VN) (b qdW VO))))
lemma VP:Aug 1 5 57 0 171 0 2:=matrix_leaf (by decide)
abbrev wH:=a VP VP
lemma rAL:Aug 1 4 5 0 8 3 0:=matrix_leaf (by decide)
abbrev qdY:=B 1 rAL VL
lemma qdZ:Aug 1 5 8 0 24 0 2:=matrix_leaf (by decide)
abbrev VQ:=a qdZ qdZ
abbrev qd0:=b (L 1 qdY qdY) (a VQ VQ)
lemma qd1:Aug 1 5 14 0 42 0 2:=matrix_leaf (by decide)
abbrev qd2:=a qd1 qd1
abbrev qd3:=o cE gU
lemma rAM:Aug 1 2 114 0 27 101 0:=matrix_leaf (by decide)
lemma qd4:Aug 1 2 14 0 6 11 0:=matrix_leaf (by decide)
abbrev wI:=b oI bU
abbrev qd5:=E 1 qd4 wI
abbrev qd6:=b U7 nA
abbrev VR:=u eJ pqX
abbrev qd7:=b mH mH
lemma qd8:Aug 1 2 114 0 30 99 0:=matrix_leaf (by decide)
abbrev qd9:=a VP wH
lemma wJ:Aug 1 3 14 0 9 11 0:=matrix_leaf (by decide)
abbrev wK:=b aH bJ
abbrev VS:=c wK wK
abbrev qeA:=b (g wJ VS) (b M6 M6)
abbrev qeB:=a Q1 uV
lemma rAN:Aug 1 9 30 0 0 0 9:=matrix_leaf (by decide)
lemma rAO:Aug 1 9 30 0 0 30 0:=matrix_leaf (by decide)
lemma rAP:Aug 1 9 57 0 18 55 0:=matrix_leaf (by decide)
lemma rAQ:Aug 1 5 28 0 0 0 5:=matrix_leaf (by decide)
lemma rAR:Aug 1 5 28 0 0 28 0:=matrix_leaf (by decide)
lemma rAS:Aug 1 5 14 0 0 0 5:=matrix_leaf (by decide)
lemma rAT:Aug 1 5 14 0 0 14 0:=matrix_leaf (by decide)
abbrev Fx:=a rAS rAT
abbrev VT:=a p6R (a ET ET)
abbrev VU:=h VT VT
abbrev qeC:=o p5 aJ
abbrev qeD:=j kL (b (O 3 e7 eC) a9)
abbrev qeE:=j Vd (j h1 qeD)
abbrev Fy:=b dE eM
lemma rAU:Aug 1 3 29 0 6 27 0:=matrix_leaf (by decide)
abbrev qeF:=j (b Fy Fy) (m rAU qdV)
lemma rAV:Aug 1 5 27 0 10 25 0:=matrix_leaf (by decide)
lemma VV:Aug 1 5 27 0 81 0 2:=matrix_leaf (by decide)
abbrev qeG:=a VV VV
abbrev VW:=j piJ (H 3 lK piI)
abbrev VX:=a Cv Cv
abbrev qeH:=j (a qeG qeG) (b VW (a VX VX))
lemma rAW:Aug 1 9 28 0 27 25 0:=matrix_leaf (by decide)
abbrev qeI:=b (h Sf p5G) wF
lemma qeJ:Aug 1 9 29 0 0 29 0:=matrix_leaf (by decide)
lemma rAX:Aug 1 9 29 0 0 0 9:=matrix_leaf (by decide)
abbrev qeK:=a rAX qeJ
lemma qeL:Aug 1 9 57 0 0 57 0:=matrix_leaf (by decide)
lemma rAY:Aug 1 9 57 0 0 0 9:=matrix_leaf (by decide)
abbrev qeM:=a rAY qeL
abbrev qeN:=o hM T8
lemma rAZ:Aug 1 7 14 0 0 0 7:=matrix_leaf (by decide)
lemma rA0:Aug 1 7 14 0 0 14 0:=matrix_leaf (by decide)
lemma rA1:Aug 1 7 29 0 0 0 7:=matrix_leaf (by decide)
lemma rA2:Aug 1 7 29 0 0 29 0:=matrix_leaf (by decide)
abbrev qeO:=a rA1 rA2
lemma rA3:Aug 1 7 57 0 0 0 7:=matrix_leaf (by decide)
lemma rA4:Aug 1 7 57 0 0 57 0:=matrix_leaf (by decide)
lemma rA5:Aug 1 7 114 0 21 111 0:=matrix_leaf (by decide)
lemma rA6:Aug 1 3 31 0 0 0 3:=matrix_leaf (by decide)
lemma rA7:Aug 1 3 31 0 0 31 0:=matrix_leaf (by decide)
abbrev qeP:=b fW a2
abbrev qeQ:=k Vd (k h1 (r qeP qeP))
lemma VY:Aug 1 5 28 0 84 0 2:=matrix_leaf (by decide)
abbrev qeR:=z i1 (f hS hS)
abbrev qeS:=k wH (k (a VY VY) (k qd2 (k sX qeR)))
abbrev qeT:=B 2 qeS qeS
abbrev qeU:=b (o mI prN) (a Cv VX)
lemma VZ:Aug 1 5 31 0 93 0 2:=matrix_leaf (by decide)
abbrev qeV:=a VZ (a VZ VZ)
abbrev qeW:=b (c qeU qeU) (c qeV qeV)
lemma rA8:Aug 1 9 28 0 0 0 9:=matrix_leaf (by decide)
lemma rA9:Aug 1 9 28 0 0 28 0:=matrix_leaf (by decide)
abbrev qeX:=a rA8 rA9
lemma rBA:Aug 1 9 14 0 0 0 9:=matrix_leaf (by decide)
lemma rBB:Aug 1 9 14 0 0 14 0:=matrix_leaf (by decide)
abbrev wL:=b eC bZ
abbrev qeY:=h (d wL R0) Eg
abbrev qeZ:=j qeX (j (a rBA rBB) qeY)
lemma Fz:Aug 1 3 57 0 114 0 1:=matrix_leaf (by decide)
abbrev qe0:=a Fz Fz
abbrev qe1:=c Fz qe0
abbrev qe2:=d Fy Fy
abbrev qe3:=j (b qe2 qe2) (b (o pHK (d eM eM)) (d tU tU))
lemma qe4:Aug 1 10 228 0 280 200 0:=matrix_leaf (by decide)
abbrev qe5:=B 15 qe4 (B 15 qe4 qdN)
lemma kO:Aug 1 3 27 0 54 9 0:=matrix_leaf (by decide)
lemma wM:Aug 1 3 27 0 54 0 1:=matrix_leaf (by decide)
lemma qe6:Aug 1 3 57 0 114 19 0:=matrix_leaf (by decide)
lemma qe7:Aug 1 4 15 0 30 0 2:=matrix_leaf (by decide)
abbrev qe8:=a qe7 qe7
abbrev qe9:=f qa1 (b vL qe8)
abbrev qfA:=t qe9 qe9
abbrev qfB:=D 4 (b (f (g kO (c wM (a wM wM))) (b (b (B 1 pwP A6) (g g7 eM)) (g fZ tU))) (g qe6 qe1)) (k qfA qfA)
abbrev V0:=f a1 DO
abbrev V1:=f (k a1 pSG) V0
lemma rBC:Aug 1 3 114 0 147 65 0:=matrix_leaf (by decide)
abbrev qfC:=b a1 n1
lemma rBD:Aug 1 9 114 0 135 99 0:=matrix_leaf (by decide)
lemma rBE:Aug 1 4 57 0 40 47 0:=matrix_leaf (by decide)
abbrev qfD:=b cX (b aX b7)
abbrev oY:=f aK kJ
abbrev qfE:=g RF U4
abbrev qfF:=c r5 r5
lemma rBF:Aug 1 3 114 0 171 57 0:=matrix_leaf (by decide)
abbrev qfG:=C 12 (D 5 qfB qfB) (m (l (s V1 V1) (n rBC (c V1 (b qfC (b a1 (b aA j1)))))) (m rBD (d (f (B 2 rBE (q qfD (f (b uW aX) (f aX oY)))) (f (c qfE qfE) (b (b (c oI b5) qfF) (c nE nE)))) (g rBF pQH))))
abbrev qfH:=C 22 qfG qfG
lemma rBG:Aug 1 34 228 0 408 216 0:=matrix_leaf (by decide)
abbrev V2:=f aA v9
abbrev V3:=f (f Fv Fv) (b (f a1 V2) (b (b aN cJ) d1))
abbrev qfI:=s V3 V3
abbrev qfJ:=C 6 qfI qfI
abbrev qfK:=C 12 qfJ qfJ
abbrev qfL:=C 27 qfK (E 24 V3 qfK)
lemma rBH:Aug 1 17 228 0 204 216 0:=matrix_leaf (by decide)
abbrev FA:=f v6 uR
abbrev gA:=S 0 cP a6
lemma V4:Aug 1 2 29 0 29 0 1:=matrix_leaf (by decide)
abbrev qfM:=c V4 V4
abbrev wN:=b (b aW (b gA gA)) qfM
abbrev wO:=b FA wN
abbrev oZ:=r wO wO
abbrev V5:=q oZ oZ
abbrev V6:=f aR n8
abbrev qfN:=f wG V6
abbrev wP:=f wG kK
abbrev qfO:=C 9 (A 4 V5 V5) (C 5 (k oZ oZ) (l (f wO wO) (f (f qfN qfN) (b wP VO))))
lemma qfP:Aug 1 3 28 0 56 0 1:=matrix_leaf (by decide)
lemma qfQ:Aug 1 3 14 0 28 0 1:=matrix_leaf (by decide)
abbrev wQ:=a qfQ qfQ
lemma kP:Aug 1 2 15 0 12 9 0:=matrix_leaf (by decide)
abbrev V7:=c U1 u7
abbrev wR:=c RF V7
abbrev qfR:=H 1 bP fM
abbrev qfS:=b qfR b5
abbrev qfT:=b qfS Rg
abbrev V8:=b (f wR qfT) (a Fz qe6)
abbrev qfU:=g lZ Al
lemma rBI:Aug 1 3 57 0 105 22 0:=matrix_leaf (by decide)
lemma rBJ:Aug 1 3 57 0 9 54 0:=matrix_leaf (by decide)
abbrev qfV:=b wK aR
lemma rBK:Aug 1 3 29 0 0 0 3:=matrix_leaf (by decide)
lemma rBL:Aug 1 3 29 0 0 29 0:=matrix_leaf (by decide)
abbrev gB:=a rBK rBL
abbrev qfW:=b qfV gB
lemma V9:Aug 1 5 57 0 110 35 0:=matrix_leaf (by decide)
abbrev qfX:=d (n (b (f (a qfP qfP) (f wQ (E 1 kP oY))) qe0) (z V8 (t V8 V8))) (b (b (g wR (g wR (b (o aV (W pTF (a lH bO))) (g fZ tE)))) (b (h (o dE qV) (h fL qfU)) (d tD (g nE tE)))) (d (g rBI (a rBJ qfW)) (a V9 (a V9 V9))))
abbrev qfY:=o rF SZ
abbrev qfZ:=t i1 i6
abbrev qf0:=b (d qfZ Cb) hW
abbrev qf1:=t Sk kJ
lemma rBM:Aug 1 7 10 0 0 0 7:=matrix_leaf (by decide)
lemma rBN:Aug 1 7 10 0 0 10 0:=matrix_leaf (by decide)
abbrev Wa:=b nX (a rBM rBN)
lemma rBO:Aug 1 2 17 0 14 10 0:=matrix_leaf (by decide)
abbrev FB:=T 1 a6 cE
abbrev qf2:=f a2 FB
abbrev Wb:=b a2 cU
abbrev qf3:=d Wb Wb
abbrev Wc:=d qf3 qf3
abbrev qf4:=h (d (z rBO (r qf2 qf2)) Wc) (d Wc Wc)
abbrev Wd:=h rH rH
abbrev qf5:=d wN wN
lemma rBP:Aug 1 2 28 0 22 17 0:=matrix_leaf (by decide)
abbrev qf6:=S 0 aF fI
abbrev qf7:=g V4 RD
lemma qf8:Aug 1 2 28 0 34 11 0:=matrix_leaf (by decide)
abbrev qf9:=A 7 (F 4 (F 1 (F 2 (d qfY qfY) (r qf0 qf0)) (h (d (b (d qf1 pmZ) T5) Wa) (d Wa Wa))) (F 2 qf4 qf4)) (l (l (f (b Wd Wd) (f Wd (G 1 rH (d (p bD p01) (b p7 p7))))) (j qeX (j (h hW hW) qeY))) (l (d qf5 qf5) (l (b (g rBP (b qf6 qf6)) qf7) (n (b (c qf8 qf8) RD) (k (b (b m5 kL) h1) (k h1 (r oY oY)))))))
abbrev qgA:=B 14 qf9 qf9
lemma rBQ:Aug 1 35 228 0 420 216 0:=matrix_leaf (by decide)
abbrev qgB:=C 5 V5 (l oZ (q wO oZ))
abbrev qgC:=a RG RG
abbrev qgD:=f qgC (f nW (f dN (b (g b0 eA) a9)))
abbrev FC:=t qgD qgD
abbrev qgE:=q FC FC
abbrev qgF:=k aR pSF
lemma rBR:Aug 1 5 8 0 0 0 5:=matrix_leaf (by decide)
lemma rBS:Aug 1 5 8 0 0 8 0:=matrix_leaf (by decide)
abbrev qgG:=a rBR rBS
lemma rBT:Aug 1 5 29 0 0 0 5:=matrix_leaf (by decide)
lemma rBU:Aug 1 5 29 0 0 29 0:=matrix_leaf (by decide)
abbrev qgH:=a rBT rBU
abbrev qgI:=b (b (b aJ qgG) Fx) qgH
lemma rBV:Aug 1 9 18 0 0 0 9:=matrix_leaf (by decide)
lemma rBW:Aug 1 9 18 0 0 18 0:=matrix_leaf (by decide)
abbrev qgJ:=a rBV rBW
abbrev qgK:=o R0 (h c7 Eg)
abbrev qgL:=h qgK qgK
abbrev We:=s poT (f y4 KD)
abbrev qgM:=b (h (g We LY) (a hW hW)) (a wF wF)
abbrev qgN:=A 6 (h (d (c (n p1E RZ) (c vE vE)) (a qgJ qgJ)) (a qgL qgL)) (l qgM qgM)
abbrev qgO:=C 18 (C 9 (A 4 qgE qgE) (C 5 (k FC FC) (a (l (f FA FA) (f (k wG qgF) (b (b oJ aR) gB))) (b qgI qgI)))) (A 9 qgN qgN)
abbrev rBX:=B 376 (C 111 (C 67 qdO (A 33 (C 17 (C 9 (A 4 qdQ qdQ) qdX) (C 9 (D 4 (A 4 (a wH wH) (b (k qd0 qd0) VM)) (B 2 (k wH (b (k qd2 (f qd3 qd3)) uV)) (z rAM (f (b (b qd5 nA) qd6) (f qd6 (f nA (b (b VR mH) qd7))))))) qdX)) (C 15 (C 15 (g (n qd8 (n qd8 (f (f (b wI aA) DO) Fu))) (b (c qd9 qd9) (b (c qeA qeA) (c qeB qeB)))) (A 6 (w (b (b (h vH vH) wF) (a rAN rAO)) (w rAP (C 5 (q VN VN) (A 5 (a rAQ rAR) (A 5 Fx (A 5 jD (l qdU nY))))))) (A 6 (b VU VU) (A 6 VU (F 6 VT (D 6 (a l8 (a l8 (g bE AA))) (m qeC qeC))))))) (d (A 6 (m (l qeE qeE) (d qeF (b (a rAV (b (b qM qM) Pn)) (b U3 U3)))) (s qeH qeH)) (b (b (a rAW (a qeI qeI)) (a qeJ (a qeK qeK))) (a qeL (a qeM qeM))))))) (C 60 qdO (C 30 (A 15 (C 8 (B 7 (b (b (b qeN (a rAZ rA0)) qeO) (a rA3 rA4)) (B 7 rA5 (x (b qdW (b (b jX bX) (a rA6 rA7))) (k qeQ qeQ)))) (D 4 qeT qeT)) (C 15 (b qeW qeW) (w (j qeZ qeZ) (C 6 (b qeF qe1) (j qe3 qe3))))) (C 15 qe5 qe5)))) (C 186 (C 102 (A 44 qfH qfH) (B 102 rBG (B 51 qfL qfL))) (C 105 (B 56 (C 8 (B 17 rBH qfO) (A 4 qfX qfX)) (A 28 qgA qgA)) (B 70 (B 35 rBQ (C 18 qfO (A 9 qgB qgB))) (A 35 qgO qgO))))
abbrev qgP:=F 1367 (C 682 qb9 qb9) (B 605 (F 381 qdJ qdJ) rBX)
lemma rJP:Aug 48 228 273 5462 0 0 0:=B 2731 qgP qgP
lemma rBY:Aug 1 2 229 0 198 130 0:=matrix_leaf (by decide)
abbrev Wf:=b DC wN
abbrev FD:=b cX (b nJ v0)
lemma rBZ:Aug 1 3 27 0 18 21 0:=matrix_leaf (by decide)
abbrev qgQ:=a iJ iJ
abbrev qgR:=c bH qgQ
abbrev qgS:=b t7 qgR
abbrev Wg:=b (c rBZ (c kO (a wM kO))) (b qgS qgS)
lemma rB0:Aug 1 4 58 0 164 17 0:=matrix_leaf (by decide)
lemma Wh:Aug 1 4 28 0 84 0 1:=matrix_leaf (by decide)
lemma qgT:Aug 1 4 28 0 84 7 0:=matrix_leaf (by decide)
lemma qgU:Aug 1 3 8 1 14 0 0:=matrix_leaf (by decide)
abbrev qgV:=a qgU sP
abbrev qgW:=E 1 (z rBY (f Wf (f FD (b qaH qfM)))) (f (b Wg Wg) (f Wg (B 1 rB0 (f (a Wh qgT) (f u5 (b (E 1 Sk qgV) pPC))))))
lemma rB1:Aug 1 12 229 0 1188 130 0:=matrix_leaf (by decide)
abbrev Wi:=k (b V0 qfC) (f Fv (b V2 wA))
abbrev qgX:=l Wi Wi
lemma rB2:Aug 1 4 15 0 0 15 0:=matrix_leaf (by decide)
lemma rB3:Aug 1 4 15 0 0 0 4:=matrix_leaf (by decide)
abbrev qgY:=a rB2 rB3
abbrev qgZ:=r Wf Wf
abbrev qg0:=f aR u0
abbrev qg1:=b oJ bX
abbrev qg2:=f QL (b qa3 (b SH f0))
abbrev qg3:=b rG rG
lemma rB4:Aug 1 7 16 0 0 0 7:=matrix_leaf (by decide)
lemma rB5:Aug 1 7 16 0 0 16 0:=matrix_leaf (by decide)
abbrev qg4:=b (o f1 T8) (a rB4 rB5)
abbrev qg5:=A 7 (x (l (b FD wN) (f U2 (f (d cX cX) (b (b pCY kL) qgY)))) (q qgZ qgZ)) (d (x (k (f wG qg0) (f qg1 qg1)) (q qg2 qg2)) (b (b (b qg3 qg3) qeO) (b qg4 qg4)))
lemma qg6:Aug 1 6 7 0 7 0 5:=matrix_leaf (by decide)
abbrev FE:=a qg6 rF
abbrev qg7:=n eP Oi
abbrev Wj:=j dL (j FE qg7)
abbrev qg8:=b (W E9 hI) e3
abbrev Wk:=a qaL pz8
abbrev qg9:=b t1 t1
lemma Wl:Aug 1 3 7 0 6 5 0:=matrix_leaf (by decide)
abbrev Wm:=h dE dE
abbrev qhA:=g Wl (p c9 Wm)
abbrev qhB:=b dL (b qhA e3)
abbrev qhC:=A 6 (b (j (b dL (b FE FE)) Wj) (b (b qg8 qg8) (b dL Wk))) (j (j (b qg9 qg9) Wj) (b Wj qhB))
abbrev qhD:=E 18 Wi (C 9 qhC qhC)
lemma qhE:Aug 1 2 57 0 104 5 0:=matrix_leaf (by decide)
abbrev FF:=b (c qhE qhE) uS
abbrev qhF:=d FF (d FF FF)
lemma qhG:Aug 1 14 115 0 98 108 0:=matrix_leaf (by decide)
abbrev qhH:=B 35 (B 21 qg5 qhD) (B 21 qg5 (B 21 (b (d FF (d qhF qhF)) (a qhG qhG)) qhD))
abbrev qhI:=B 140 (C 12 (l qgW qgW) (B 12 rB1 (C 6 qgX qgX))) (D 70 qhH qhH)
abbrev qhJ:=D 158 qhI qhI
lemma FG:Aug 1 3 229 0 258 143 0:=matrix_leaf (by decide)
abbrev qhK:=n FG (n FG (n FG (s FG (k (b V0 U6) (f Fu (b DO n1))))))
abbrev qhL:=o cH rT
abbrev qhM:=k (b qhL qhL) (k uX (k c1 (F 1 MG MG)))
abbrev Wn:=b vZ vZ
abbrev FH:=h Fa Fa
abbrev qhN:=D 2 (B 2 qhM qhM) (k (b Wn Wn) (k Wn (k vZ (a pqS FH))))
lemma qhO:Aug 1 6 29 0 87 0 3:=matrix_leaf (by decide)
abbrev qhP:=b vA mX
abbrev qhQ:=b (b (b vA vA) (a qhO qhO)) (b qhP qhP)
lemma rB6:Aug 1 5 11 0 5 10 0:=matrix_leaf (by decide)
lemma Wo:Aug 1 6 31 0 93 0 3:=matrix_leaf (by decide)
abbrev qhR:=a Wo Wo
abbrev Wp:=A 15 (A 6 qhN qhN) (D 15 (a qhQ qhQ) (b (w (A 6 (b CN mX) (l Vj Vj)) (A 9 (b pU pU) (A 9 pU (E 6 j0 (s j0 j0))))) (b (b (c rB6 (b (a fF (a fF (X 5 0 0 fF (V c8)))) BP)) (b CB CB)) (a Wo (a qhR qhR)))))
abbrev Wq:=C 27 Wp Wp
abbrev qhS:=C 108 (C 54 (C 27 (s qhK qhK) Wp) Wq) (C 54 Wq Wq)
abbrev wS:=c Lb r5
abbrev Wr:=b wS wS
lemma rB7:Aug 1 3 29 0 9 26 0:=matrix_leaf (by decide)
abbrev wT:=b wK bX
abbrev qhT:=b (b vF Wr) (a rB7 wT)
lemma rB8:Aug 1 3 115 0 36 103 0:=matrix_leaf (by decide)
abbrev qhU:=k wP (f V6 V6)
abbrev wU:=j (b qhT qhT) (m rB8 qhU)
abbrev qhV:=s wU wU
lemma rB9:Aug 1 3 114 0 33 103 0:=matrix_leaf (by decide)
abbrev qhW:=m rB9 (f (k (b US US) qgF) wP)
abbrev qhX:=s qhW qhW
abbrev qhY:=b (d Kf bQ) jU
lemma qhZ:Aug 1 12 15 0 105 0 5:=matrix_leaf (by decide)
abbrev qh0:=b (r qhY qhY) (a qhZ qhZ)
lemma qh1:Aug 1 12 29 0 203 0 5:=matrix_leaf (by decide)
abbrev qh2:=a qh1 qh1
lemma qh3:Aug 1 12 58 0 406 0 5:=matrix_leaf (by decide)
abbrev qh4:=a qh3 qh3
abbrev qh5:=B 4 (C 6 qhX qhX) (b (b (B 2 qh0 qh0) (a qh2 qh2)) (a qh4 qh4))
lemma rCA:Aug 1 2 115 0 24 103 0:=matrix_leaf (by decide)
abbrev qh6:=t rCA (f n0 (b Dx nZ))
abbrev qh7:=r qh6 qh6
abbrev qh8:=S 0 aF aF
lemma qh9:Aug 1 6 10 0 40 0 2:=matrix_leaf (by decide)
abbrev qiA:=c Ln Ln
abbrev Ws:=p sT (a (h qh8 (h (d aB Qg) (a qh9 qh9))) (h qiA qiA))
abbrev FI:=c fR fR
abbrev Wt:=A 4 Ws (O 1 (s Ew (m Ew pZC)) (a (g zW (d FI FI)) (d Vs Vs)))
abbrev qiB:=B 12 (q qh7 qh7) (A 8 (A 4 (b Ws Ws) Wt) (A 4 Wt Wt))
abbrev qiC:=A 32 (D 16 qh5 qh5) (D 16 qiB qiB)
lemma rCB:Aug 1 6 229 0 768 101 0:=matrix_leaf (by decide)
lemma rCC:Aug 1 6 229 0 39 223 0:=matrix_leaf (by decide)
abbrev Wu:=b FA qdT
abbrev Wv:=f cA cA
abbrev qiD:=k aY Wv
abbrev qiE:=b v7 aY
lemma rCD:Aug 1 3 58 0 0 0 3:=matrix_leaf (by decide)
lemma rCE:Aug 1 3 58 0 0 58 0:=matrix_leaf (by decide)
abbrev Ww:=b dL dL
abbrev qiF:=j dL (b pWD e3)
abbrev Wx:=j Ww qiF
abbrev qiG:=b qiF (b (o (g cC hI) e3) oS)
lemma rCF:Aug 1 7 229 0 140 209 0:=matrix_leaf (by decide)
abbrev qiH:=b dW dW
abbrev qiI:=b qiH qiH
abbrev qiJ:=f (b (f cX (f aW oY)) FD) (f FD (b uR nZ))
abbrev qiK:=B 7 rCF (x (k (b wP (b qiI gB)) (f wP (b kK gB))) (q qiJ qiJ))
abbrev qiL:=h yZ yZ
abbrev qiM:=j (b qiL qiL) (j N9 (h pjZ pgJ))
lemma o0:Aug 1 6 7 0 28 0 2:=matrix_leaf (by decide)
abbrev qiN:=h dX dX
abbrev qiO:=p fH g2
abbrev qiP:=p (a o0 o0) (p o0 (W o0 (c o0 (a o0 (u qiN (c qiO qiO))))))
lemma qiQ:Aug 1 5 6 0 25 1 0:=matrix_leaf (by decide)
abbrev qiR:=a qiQ qiQ
abbrev wV:=c jM jM
abbrev Wy:=u eG wV
abbrev qiS:=p (W l2 qiR) (u Wy Wy)
lemma qiT:Aug 1 6 14 0 70 0 1:=matrix_leaf (by decide)
abbrev qiU:=b (b (u uB wV) (u wV wV)) (p eG pC3)
abbrev qiV:=D 5 (m qiM qiM) (j (k (h qiP qiP) (F 1 qiS qiS)) (z (f (a qiT qiT) (f plF (h PA QZ))) (t qiU qiU)))
abbrev qiW:=c a1 a1
abbrev qiX:=b Ce iN
abbrev qiY:=j qiW (j mO qiX)
abbrev qiZ:=b qiY (c DD DD)
lemma rCG:Aug 1 4 14 0 8 12 0:=matrix_leaf (by decide)
abbrev Wz:=r u9 u9
lemma qi0:Aug 1 3 29 0 58 0 1:=matrix_leaf (by decide)
abbrev qi1:=a qi0 qi0
lemma qi2:Aug 1 3 58 0 116 0 1:=matrix_leaf (by decide)
abbrev qi3:=a qi2 qi2
abbrev qi4:=d qhU (b (b (b jG aR) gB) (b wT wT))
lemma qi5:Aug 1 2 58 0 102 7 0:=matrix_leaf (by decide)
abbrev WA:=b uS (c qi5 qi5)
abbrev qi6:=E 6 (D 2 qiZ (b (b (k (c wQ wQ) (B 2 rCG Wz)) (c qi1 qi1)) (c qi3 qi3))) (m qi4 (a qi4 (d WA (d WA WA))))
abbrev WB:=l wU wU
abbrev qi7:=C 12 (C 6 wU WB) (C 6 WB WB)
abbrev qi8:=B 21 qi7 qi7
abbrev rCH:=C 687 (C 316 qhJ qhJ) (B 297 (B 195 qhS qhS) (C 148 (C 73 (E 64 (C 6 qhV qhV) qiC) (D 44 (D 14 (E 15 rCB (B 15 rCC (w (j (q Wu (r Wu Wu)) (d (j VO (f (k aR qiD) (b qiE bX))) (b qfW (a rCD rCE)))) (A 6 (b Wx (b Ww qhB)) (j Wx qiG))))) (B 7 qiK qiK)) (A 22 (A 11 qiV qiV) (D 11 qi6 qi6)))) (C 84 qiC (B 42 qi8 qi8))))
lemma rCI:Aug 1 2 114 0 76 76 0:=matrix_leaf (by decide)
abbrev qi9:=S 0 bW bW
lemma o1:Aug 1 2 16 0 16 8 0:=matrix_leaf (by decide)
abbrev WC:=c Ui o1
abbrev qjA:=f (c rCI (b (b qi9 V7) (b qi9 (S 0 (S 0 fH b3) WC)))) (f (b wR (b (b EQ u8) dP)) (b qfT qf7))
abbrev FJ:=b aT aC
abbrev qjB:=b FJ aL
abbrev qjC:=b AR e4
abbrev qjD:=A 6 (n (b (b qjB qjB) DD) (b qiY (c qjC qjC))) (j Wx (j Ww (j dL (b pDE e3))))
abbrev qjE:=E 18 qjA (C 9 qjD qjD)
abbrev qjF:=B 19 qjE qjE
abbrev qjG:=B 38 qjF qjF
abbrev wW:=p d0 s9
abbrev FK:=b wB wB
abbrev qjH:=b wW FK
abbrev qjI:=p fK wW
abbrev qjJ:=k qjI (T 2 s9 (c Rx Oa))
abbrev WD:=c aH E9
abbrev qjK:=b WD (p mU WD)
abbrev WE:=b sR aL
abbrev FL:=g kP B3
abbrev qjL:=f (b qjK qjK) (c WE (b wQ FL))
abbrev qjM:=u d0 jF
abbrev qjN:=p fK qjM
abbrev WF:=b qjN Vf
abbrev qjO:=f kE WF
abbrev FM:=b qjI FK
abbrev qjP:=A 5 (k (s (d uS uS) (j qa5 (j qjH qjJ))) (t qjL qjL)) (D 5 (d QV QV) (A 4 (f (b kE kE) qjO) (j (f kE FM) (j qjH qbA))))
abbrev qjQ:=C 10 qjP qjP
abbrev qjR:=C 20 qjQ qjQ
abbrev qjS:=g hV pAW
lemma WG:Aug 1 2 9 0 4 7 0:=matrix_leaf (by decide)
abbrev WH:=c hT hT
abbrev qjT:=d WH WH
abbrev qjU:=O 3 aH qcK
abbrev qjV:=v mN qjU
abbrev qjW:=j (b qjS qjS) (j (h (g (c WG lQ) WH) qjT) (h qjV qjT))
lemma rCJ:Aug 1 3 115 0 66 93 0:=matrix_leaf (by decide)
abbrev wX:=A 6 (j qjW qjW) (l (m rCJ (k (f Fj qg0) (f kK kK))) (j (b (b (o g5 e3) oS) pGZ) qiG))
abbrev qjX:=B 12 wX wX
abbrev qjY:=D 24 qjX qjX
abbrev WI:=C 48 qjY qjY
abbrev qjZ:=B 96 (B 40 qjR qjR) WI
lemma rCK:Aug 1 3 57 0 51 40 0:=matrix_leaf (by decide)
lemma rCL:Aug 1 2 57 0 42 36 0:=matrix_leaf (by decide)
abbrev FN:=b aX (b fB bC)
abbrev qj0:=q (a rCK (g rCL (b cX FN))) (k qiW (t WE WE))
lemma rCM:Aug 1 2 115 0 42 94 0:=matrix_leaf (by decide)
abbrev qj1:=b aX (b aK h2)
lemma rCN:Aug 1 3 115 0 168 59 0:=matrix_leaf (by decide)
abbrev qj2:=C 21 (C 12 wX wX) (C 9 wX (E 8 qjA (A 4 (k qj0 qj0) (n (t rCM (f qfD (b qaS qj1))) (n rCN qiZ)))))
abbrev qj3:=B 45 qj2 qj2
abbrev qj4:=B 90 qj3 qj3
abbrev qj5:=D 192 qjZ (B 96 WI WI)
abbrev qj6:=B 1424 rCH (C 736 (C 360 (D 176 (D 76 qjG qjG) qjZ) (B 180 qj4 qj4)) (C 368 qj5 qj5))
lemma rJQ:Aug 48 229 274 5486 0 0 0:=F 2743 qj6 qj6
lemma WJ:Aug 1 15 24 0 165 13 0:=matrix_leaf (by decide)
abbrev qj7:=a WJ (a WJ WJ)
lemma qj8:Aug 1 6 24 0 78 11 0:=matrix_leaf (by decide)
abbrev wY:=W aF dG
abbrev qj9:=p aF wY
abbrev qkA:=o Bo qj9
abbrev qkB:=a qkA qkA
lemma WK:Aug 1 8 24 0 88 13 0:=matrix_leaf (by decide)
abbrev qkC:=a WK (a WK WK)
abbrev qkD:=h Fb VF
abbrev WL:=g cZ r6
abbrev qkE:=a Te Te
abbrev qkF:=j (B 6 (d E6 E6) (v qkD qkD)) (h (a (d (n cZ vR) U9) (d (b Jx v3) (a WL (d fR fR)))) (c qkE qkE))
abbrev WM:=b qhA f8
abbrev WN:=c cC Vz
abbrev WO:=g cC WN
abbrev qkG:=h WO WO
abbrev WP:=h eK eK
abbrev WQ:=b WP WP
abbrev qkH:=b (b (b c1 (h bS bS)) WQ) (b WQ WQ)
abbrev qkI:=c (j (j WM (b Fb f8)) (b (b qg7 f8) (b qkG qkG))) (a qkH qkH)
abbrev qkJ:=D 6 qkI qkI
abbrev qkK:=B 24 (A 18 (v (a qj7 qj7) (d (c (m qj8 (m qj8 (f (f nM nM) (b nM wY)))) (b qkB qkB)) (a qkC qkC))) (C 9 qkF qkF)) (C 12 qkJ qkJ)
lemma rCO:Aug 1 6 13 0 48 5 0:=matrix_leaf (by decide)
abbrev qkL:=h (n rCO (c p8O p8P)) (c E8 E8)
lemma WR:Aug 1 3 15 0 33 4 0:=matrix_leaf (by decide)
abbrev qkM:=c WR (a WR WR)
lemma rCP:Aug 1 3 8 0 8 0 2:=matrix_leaf (by decide)
abbrev FO:=f (D 2 oB pB5) (t rCP DH)
abbrev qkN:=l (c qkM qkM) (g FO (c FL FL))
lemma WS:Aug 1 13 15 0 105 0 6:=matrix_leaf (by decide)
abbrev WT:=a WS WS
abbrev WU:=j kM (G 3 lR (O 3 fT (O 3 lG pCM)))
lemma rCQ:Aug 1 5 25 0 50 15 0:=matrix_leaf (by decide)
abbrev qkO:=b (h E5 E5) (h (W Es t7) ph3)
abbrev qkP:=c (E 6 (b (a TQ TQ) d6) (s WU WU)) (c (g sA (a s0 rCQ)) (a qkO qkO))
abbrev qkQ:=F 12 (L 6 (m qkL qkL) (s (a qkN (a WS WT)) (a qkN (a WT WT)))) (D 6 qkP qkP)
abbrev WV:=E 1 l0 dY
abbrev qkR:=E 1 l0 WV
lemma rCR:Aug 1 2 12 0 8 8 0:=matrix_leaf (by decide)
abbrev qkS:=b (t rCR q5) jR
lemma qkT:Aug 1 8 12 0 64 4 0:=matrix_leaf (by decide)
abbrev FP:=d Cw Cw
abbrev qkU:=b (a qkT qkT) FP
abbrev qkV:=d (D 2 (f l6 (b qkR cF)) (t qkS qkS)) (a qkU qkU)
abbrev qkW:=m qkV qkV
lemma WW:Aug 1 3 25 0 30 15 0:=matrix_leaf (by decide)
abbrev qkX:=a WW WW
abbrev WX:=c qkX qkX
lemma WY:Aug 1 8 25 0 72 16 0:=matrix_leaf (by decide)
lemma WZ:Aug 1 8 25 0 96 13 0:=matrix_leaf (by decide)
abbrev qkY:=a WZ (a WZ WZ)
abbrev W0:=d jR jR
abbrev qkZ:=b S4 (g cW W0)
abbrev qk0:=B 1 qkZ qkZ
abbrev qk1:=D 2 qk0 qk0
abbrev qk2:=L 11 (D 6 qkW qkW) (B 8 (d (a (d (j pBA (j (h nF nF) Ce)) WX) (a WY (a WY WY))) (a qkY qkY)) (x qk1 qk1))
lemma rCS:Aug 1 13 24 0 156 12 0:=matrix_leaf (by decide)
abbrev qk3:=G 1 iS p0N
abbrev qk4:=r qk3 qk3
abbrev qk5:=d BH BH
lemma W1:Aug 1 4 25 0 40 15 0:=matrix_leaf (by decide)
abbrev qk6:=p dA DS
abbrev qk7:=b qX Py
lemma qk8:Aug 1 7 25 0 105 10 0:=matrix_leaf (by decide)
abbrev W2:=a qk8 qk8
abbrev W3:=d jP jP
abbrev qk9:=d jP (d W3 W3)
lemma o2:Aug 1 2 25 0 20 15 0:=matrix_leaf (by decide)
abbrev qlA:=g o2 jB
abbrev qlB:=A 5 (a (B 4 rCS (F 2 qk4 qk4)) (h qk5 qk5)) (a (d (E 5 (a W1 W1) (D 5 W1 (j (f qk6 qk6) qk7))) (a W2 W2)) (g (b p5S (o g3 qgR)) (a qk9 (d qlA W2))))
abbrev qlC:=D 9 qlB qlB
abbrev qlD:=C 18 qlC qlC
abbrev qlE:=F 36 qlD qlD
abbrev qlF:=A 144 (D 94 (D 45 qkK qkK) (A 46 (D 24 qkQ qkQ) (L 23 qk2 qk2))) (B 72 qlE qlE)
abbrev qlG:=D 328 qlF qlF
lemma h4:Aug 1 15 49 0 255 32 0:=matrix_leaf (by decide)
abbrev qlH:=f rF (h qkR sF)
abbrev W4:=r qlH qlH
lemma rCT:Aug 1 2 15 0 9 12 0:=matrix_leaf (by decide)
abbrev FQ:=k aP (o k5 aZ)
abbrev W5:=b dY aK
abbrev qlI:=f b6 W5
abbrev W6:=f (S 0 jY dM) qlI
abbrev W7:=D 2 W6 W6
abbrev qlJ:=B 15 h4 (C 8 (x (k (b (b d3 aP) aN) (k aN FQ)) W7) (x W7 W7))
abbrev qlK:=B 15 h4 qlJ
abbrev qlL:=B 15 h4 (B 15 h4 (B 15 h4 qlK))
abbrev W8:=B 15 qlK (B 15 h4 (B 15 h4 qlL))
abbrev qlM:=p dA Jd
abbrev W9:=c qlM qiN
abbrev qlN:=g cZ sT
abbrev qlO:=h wY wY
abbrev Xa:=d jP W3
abbrev qlP:=f (b (h W9 Cx) (a qlN qlN)) (a (f qlO (o (h WV qP) uP)) Xa)
lemma qlQ:Aug 1 2 49 0 34 32 0:=matrix_leaf (by decide)
abbrev qlR:=p b8 bY
abbrev FR:=c qlR WO
abbrev qlS:=b FR FR
abbrev qlT:=E 1 (z qlQ (z qlQ W6)) (f (b qlS qlS) (f (b rL rL) (f (g CU wV) pTB)))
abbrev qlU:=C 6 (q qlP qlP) (l qlT qlT)
abbrev qlV:=B 10 qlU qlU
abbrev qlW:=B 20 qlV qlV
abbrev Xb:=F 40 qlW qlW
abbrev qlX:=c nN nN
lemma qlY:Aug 1 7 12 0 63 3 0:=matrix_leaf (by decide)
abbrev qlZ:=h pmQ (a qlY qlY)
abbrev ql0:=b qlZ qlZ
abbrev ql1:=b (p eK tX) (b tX tX)
abbrev ql2:=h tW tW
lemma Xc:Aug 1 3 12 0 15 7 0:=matrix_leaf (by decide)
abbrev ql3:=n Xc (s Xc MJ)
abbrev ql4:=c FI FI
abbrev ql5:=v ql2 (c ql3 ql4)
abbrev ql6:=B 6 (d ql1 ql1) (j ql5 ql5)
lemma ql7:Aug 1 6 13 0 66 2 0:=matrix_leaf (by decide)
abbrev ql8:=a ql7 ql7
abbrev ql9:=d (b (c pND wW) (a qg6 FE)) (a ql8 ql8)
abbrev qmA:=B 1 ql9 ql9
lemma qmB:Aug 1 2 16 1 15 0 0:=matrix_leaf (by decide)
abbrev Xd:=c qmB o1
abbrev qmC:=t Xd Xd
abbrev Xe:=p eG (h rL rL)
abbrev qmD:=g lV qP
lemma rCU:Aug 1 6 8 1 35 0 0:=matrix_leaf (by decide)
lemma rCV:Aug 1 6 13 0 54 4 0:=matrix_leaf (by decide)
abbrev qmE:=B 2 (l Fg (s v4 (m UQ (m UW (z Xd qmC))))) (F 2 (c Xe Xe) (c (G 1 (B 1 Jk qmD) (a rCU s4)) (a rCV Xe)))
abbrev qmF:=F 5 qmE qmE
abbrev qmG:=A 20 (F 10 (D 6 (a (b (v kM (n pZB (c dI eU))) (d qlX qlX)) (a ql0 ql0)) ql6) (D 6 (k qmA qmA) ql6)) (F 10 qmF qmF)
abbrev qmH:=B 39 qmG qmG
abbrev Xf:=d FO (c n6 dP)
abbrev Xg:=m Xf Xf
lemma qmI:Aug 1 2 8 0 14 1 0:=matrix_leaf (by decide)
abbrev qmJ:=b dF (c qmI qmI)
abbrev qmK:=g o2 (g o2 (g o2 qlA))
abbrev qmL:=n (f dK mS) (j eU Ly)
lemma Xh:Aug 1 5 25 0 35 18 0:=matrix_leaf (by decide)
abbrev qmM:=k (d l3 l6) (h (h puX sF) nX)
abbrev qmN:=B 2 qmM qmM
abbrev qmO:=C 8 (D 10 (g o2 qmK) (D 5 qmL (B 5 Xh (B 5 Xh (B 5 Xh qmL))))) (D 4 qmN qmN)
lemma wZ:Aug 1 3 13 0 21 6 0:=matrix_leaf (by decide)
lemma rCW:Aug 1 6 13 0 12 11 0:=matrix_leaf (by decide)
abbrev qmP:=a wZ wZ
abbrev qmQ:=c qmP qmP
abbrev qmR:=h (n wZ (m rCW OI)) (d qmQ qmQ)
lemma qmS:Aug 1 13 25 0 169 12 0:=matrix_leaf (by decide)
abbrev qmT:=a qmS qmS
abbrev qmU:=a qmT qmT
abbrev qmV:=d C0 C0
abbrev qmW:=c eV eV
abbrev qmX:=F 1 (a qmV qmV) (d (c (b (W cA (u mU mU)) qfF) qmW) (a Dv Dv))
abbrev qmY:=F 2 (a qmU qmU) (B 1 qmX qmX)
abbrev Xi:=B 2 qmY qmY
abbrev qmZ:=L 4 (L 27 (B 18 (F 12 (D 6 Xg Xg) (E 6 Xg (s Xf (n (d qmJ qmJ) qjJ)))) qmO) (B 18 (F 6 (c (c (n j1 (m Vi qa9)) pS8) (c WM WM)) (m qmR qmR)) qmO)) Xi
abbrev qm0:=L 4 Xi Xi
lemma qm1:Aug 1 24 26 0 338 0 11:=matrix_leaf (by decide)
abbrev qm2:=d Xa Xa
abbrev FS:=h (a qm1 qm1) (h jP (d qm2 qm2))
abbrev qm3:=b kM kM
abbrev Xj:=j qm3 (j kM (G 3 lR (W cT (c fT Es))))
abbrev qm4:=c b5 b5
abbrev qm5:=b BQ qm4
abbrev FT:=c jR jR
abbrev qm6:=f (b qm5 Ld) (b qm5 FT)
abbrev qm7:=q qm6 qm6
abbrev qm8:=B 13 FS (C 7 (l Xj Xj) (x Xj qm7))
abbrev qm9:=B 13 qm8 (B 13 FS (B 13 FS (B 13 FS qm8)))
abbrev qnA:=D 26 qm9 qm9
abbrev qnB:=g cQ aF
abbrev Xk:=Y 3 0 0 (U (V d9)) (U d2)
abbrev qnC:=b (c qnB (Z 2 0 0 (V pYH) (V (U Xk)))) EG
lemma rCX:Aug 1 3 25 0 27 16 0:=matrix_leaf (by decide)
lemma rCY:Aug 1 4 25 0 32 17 0:=matrix_leaf (by decide)
abbrev kQ:=f b6 vN
abbrev qnD:=x (k (f qnC qnC) (z rCX (B 2 rCY (t kQ kQ)))) qm7
lemma qnE:Aug 1 10 24 0 110 13 0:=matrix_leaf (by decide)
abbrev w0:=b (a qnE qnE) qk9
lemma rCZ:Aug 1 2 25 0 25 0 1:=matrix_leaf (by decide)
abbrev qnF:=b (b pk6 r6) (g rCZ jP)
abbrev qnG:=D 5 (B 8 qnD qnD) (E 5 w0 (D 5 w0 (B 5 w0 (B 5 w0 (B 5 w0 (l (t qnF qnF) (j qm3 WU)))))))
abbrev qnH:=D 21 qnG qnG
abbrev qnI:=D 42 qnH qnH
abbrev qnJ:=D 168 (F 52 qnA qnA) (F 84 qnI qnI)
abbrev rC0:=F 544 (F 318 (L 160 (B 80 (F 60 (D 30 (B 15 (B 15 (w h4 (A 5 (F 2 W4 W4) (v W4 (l (d f2 (g rCT j1)) (d j0 (d f2 f2)))))) qlJ) qlL) W8) (D 30 W8 W8)) Xb) (B 80 Xb Xb)) (B 162 (C 78 qmH qmH) (F 16 (F 73 qmZ qmZ) (F 8 qm0 qm0)))) (F 272 qnJ qnJ)
abbrev qnK:=F 1231 (C 656 qlG qlG) rC0
lemma rJR:Aug 49 208 254 5086 0 0 0:=F 2543 qnK qnK
lemma rC1:Aug 1 5 119 0 235 72 0:=matrix_leaf (by decide)
abbrev o3:=b QT f0
abbrev Xl:=b n5 f0
abbrev o4:=b B3 B3
abbrev qnL:=b Xl o4
abbrev FU:=b aU aB
abbrev qnM:=b oI aC
abbrev qnN:=b qnM cJ
abbrev qnO:=b bO pAU
abbrev Xm:=b qnO qnO
abbrev Xn:=a (n (f (f Dy o3) qnL) (k (b V2 (b FU FU)) (f qnN qnN))) (b (b (b PH IK) AS) (b Xm Xm))
abbrev qnP:=D 5 rC1 Xn
abbrev Xo:=f (b Dy o4) qnL
abbrev qnQ:=t Xo Xo
abbrev Xp:=B 10 (l qnQ (z Xo qnQ)) (C 5 Xn Xn)
abbrev Xq:=D 15 Xp Xp
abbrev qnR:=C 60 (C 30 (D 15 (D 5 qnP qnP) Xp) Xq) (C 30 Xq Xq)
lemma rC2:Aug 1 3 47 0 36 35 0:=matrix_leaf (by decide)
lemma rC3:Aug 1 4 47 0 80 27 0:=matrix_leaf (by decide)
abbrev qnS:=f (f dT EJ) (b jY dM)
abbrev FV:=b (o aM d5) AS
abbrev Xr:=a FV FV
abbrev qnT:=c (E 4 rC2 (B 4 rC3 (D 2 qnS qnS))) Xr
lemma Xs:Aug 1 5 23 0 69 0 2:=matrix_leaf (by decide)
abbrev qnU:=p d2 prK
abbrev qnV:=b qnU qnU
abbrev qnW:=L 3 (t bD bD) p55
abbrev qnX:=O 5 aJ (B 5 pgM (H 5 qA (O 5 qA qnW)))
abbrev qnY:=a iA iA
abbrev qnZ:=C 5 (c (f (a Xs (a Xs Xs)) (c (b Re eE) (b qnV qnV))) Xr) (b (b (O 5 iL (O 5 c6 qnX)) (c qnY qnY)) (c O9 O9))
abbrev qn0:=C 6 (x qnT qnT) qnZ
abbrev qn1:=B 14 qn0 qn0
abbrev qn2:=h y2 y2
lemma rC4:Aug 1 3 5 0 4 4 0:=matrix_leaf (by decide)
abbrev qn3:=g qE fB
abbrev qn4:=c Iw Ix
abbrev qn5:=c qn4 qn4
lemma FW:Aug 1 6 10 0 24 6 0:=matrix_leaf (by decide)
lemma rC5:Aug 1 3 24 0 18 18 0:=matrix_leaf (by decide)
abbrev qn6:=f j6 pVG
abbrev qn7:=b sB sB
lemma rC6:Aug 1 3 12 0 9 9 0:=matrix_leaf (by decide)
abbrev qn8:=g rC6 (a rJ CR)
lemma rC7:Aug 1 5 12 0 25 7 0:=matrix_leaf (by decide)
abbrev qn9:=a rC7 IH
abbrev qoA:=d qn9 qn9
abbrev qoB:=d FV FV
lemma Xt:Aug 1 2 47 0 30 32 0:=matrix_leaf (by decide)
abbrev FX:=z Xt (z Xt (z Xt (f hY (b EJ b6))))
abbrev qoC:=q FX FX
lemma rC8:Aug 1 4 20 0 40 10 0:=matrix_leaf (by decide)
abbrev qoD:=g iF Aq
abbrev qoE:=o pvH (X 18 0 0 (V eQ) eQ)
lemma qoF:Aug 1 20 23 0 230 0 10:=matrix_leaf (by decide)
abbrev qoG:=a TF TF
abbrev qoH:=a qoG qoG
lemma qoI:Aug 1 5 24 0 85 7 0:=matrix_leaf (by decide)
abbrev Xu:=b LI sU
abbrev qoJ:=a (a (d (l p5Z qn6) (a qoI qoI)) Xu) (a Xu Xu)
abbrev qoK:=B 15 (B 8 (j (v (h (W dD (g dD qn2)) (h (o tN (g rC4 (c qn3 qn3))) qn5)) (h (h (m FW (G 3 hX vC)) qn5) (h iH iH))) (d (d (n rC5 (c qn6 qn7)) (b qn8 qn8)) (b qoA qoA))) (B 8 (d qoB qoB) (x qoC qoC))) (A 10 (a (a (v (q (g pY0 (a rC8 Ii)) (f qoD qoD)) (F 1 (F 1 qoE qoE) pYM)) (a qoF qoF)) (d qoH qoH)) (C 5 qoJ qoJ))
lemma rC9:Aug 1 5 47 0 115 24 0:=matrix_leaf (by decide)
abbrev Xv:=b Bm Bm
lemma rDA:Aug 1 11 15 0 30 0 9:=matrix_leaf (by decide)
abbrev qoL:=m (h (g kP (g kP (g kP (b Ro E7)))) (h (g dR Fx) (h Tu Tu))) (v (a rDA (d dP RQ)) (d (d FO (c n6 (a n6 n6))) Wk))
lemma FY:Aug 1 5 8 0 15 5 0:=matrix_leaf (by decide)
abbrev o5:=b (W qbZ pGD) (g FY pv8)
abbrev qoM:=r o5 o5
abbrev qoN:=F 2 qoM qoM
abbrev qoO:=F 14 (C 6 (x (E 5 rC9 (b (b (H 5 rX qnX) Xv) (b Xv Xv))) (D 4 Xr (B 2 FX FX))) qnZ) (F 8 (v qoL qoL) (F 4 qoN qoN))
abbrev qoP:=B 29 qoO qoO
abbrev qoQ:=b hP cK
abbrev qoR:=T 0 hU (S 0 dX h6)
abbrev qoS:=S 0 fG pS7
abbrev qoT:=c (k qoQ (k uT (k dW pSE))) (b (b (b hU hU) qoR) (b qoS qoS))
abbrev qoU:=D 2 qoT qoT
abbrev qoV:=x qoU qoU
abbrev Xw:=h lK lK
abbrev qoW:=b (p gZ IT) Xw
abbrev qoX:=k (b (b Wm tO) (b Xw Xw)) (f qoW qoW)
abbrev qoY:=D 2 qoX qoX
lemma rDB:Aug 1 4 7 0 4 6 0:=matrix_leaf (by decide)
abbrev Xx:=Z 12 0 0 (U (V (U iP))) Ob
abbrev qoZ:=Z 12 0 0 (U (V (U g2))) Xx
lemma qo0:Aug 1 4 8 0 8 0 3:=matrix_leaf (by decide)
abbrev qo1:=D 2 (a qo0 qo0) (t v1 v1)
abbrev qo2:=k JN qo1
abbrev Xy:=a KO pnV
lemma FZ:Aug 1 10 59 0 295 0 5:=matrix_leaf (by decide)
abbrev qo3:=B 6 FZ (r (n (f uR o3) (j wA (b (b jC aC) FU))) (b (f tA (b (g fV cF) hC)) (b Ov Ov)))
lemma F0:Aug 1 3 59 0 36 47 0:=matrix_leaf (by decide)
abbrev o6:=b j1 j1
abbrev qo4:=b (b oR bX) o6
abbrev qo5:=s (B 6 qo3 qo3) (a (d (n F0 (c (k kK (f n8 n8)) qo4)) (g F0 (c F0 (a F0 qo4)))) (a FZ (a FZ FZ)))
abbrev qo6:=h Vn psU
abbrev qo7:=b (g (b fO tJ) qoR) pTJ
abbrev Xz:=D 2 (t qo7 qo7) (f o5 o5)
abbrev qo8:=c oA f2
abbrev qo9:=o cE (g phK CX)
abbrev qpA:=b qo9 VQ
abbrev XA:=a (k (l (g oA qo8) pSR) (r qpA qpA)) (a Lf Lf)
abbrev qpB:=A 15 (C 8 (D 4 (k (B 1 qo6 qo6) (t o5 o5)) Xz) (D 4 Xz Xz)) (C 5 (D 5 XA XA) (c XA pG0))
abbrev qpC:=A 62 (B 30 (C 15 (B 8 qoV qoV) (B 7 (x qoY qoY) (d (D 6 (f (b d5 (b Ch KU)) (b (b (o qF bO) CQ) (b jD iL))) (A 4 (k pFF (k (g rDB qoZ) qo1)) (k qo2 qo2))) (b (o (u c8 (a Oo Oo)) Xy) (b Xy Xy))))) (C 15 qo5 qo5)) (B 31 qpB qpB)
abbrev qpD:=C 123 qpC qpC
abbrev qpE:=b u0 bX
abbrev F1:=b n8 bX
abbrev F2:=b gB (b cJ bX)
lemma rDC:Aug 1 3 30 0 0 0 3:=matrix_leaf (by decide)
lemma rDD:Aug 1 3 30 0 0 30 0:=matrix_leaf (by decide)
abbrev XB:=a rDC rDD
abbrev qpF:=c (k (f gB qpE) (f F1 F1)) (b F2 (b XB o6))
abbrev qpG:=s qpF qpF
abbrev qpH:=d (d (j qoQ (f qiD v8)) F2) (d F2 F2)
abbrev XC:=b hS a9
abbrev qpI:=c o4 o4
abbrev qpJ:=p gI iB
abbrev XD:=a iV aT
abbrev XE:=c iV XD
abbrev XF:=b mV c7
abbrev qpK:=d XF XF
abbrev qpL:=g (f (t o3 o3) (b (f dN XC) qe8)) (b (c qpI qpI) (b (b (c qpJ qpJ) (p DS (u XE DS))) (a qpK qpK)))
abbrev F3:=A 12 (C 6 qpG qpG) (A 6 (m qpH qpH) (l qpL qpL))
abbrev gC:=b b7 b7
abbrev qpM:=d b7 b7
abbrev XG:=b (f kL Vc) qpM
abbrev XH:=l (b (b nZ gC) (b gC gC)) (k (f (d FN FN) XG) (f XG XG))
abbrev qpN:=b m2 bX
abbrev qpO:=b v9 bX
abbrev qpP:=k (f qpN qpE) (f qpO qpO)
abbrev qpQ:=d qpP (b (b gB o6) (b o6 o6))
abbrev w1:=j XH qpQ
abbrev XI:=C 6 w1 w1
lemma rDE:Aug 1 3 59 0 0 0 3:=matrix_leaf (by decide)
lemma rDF:Aug 1 3 59 0 0 59 0:=matrix_leaf (by decide)
abbrev XJ:=a rDE rDF
abbrev qpR:=f v8 v8
lemma rDG:Aug 1 3 60 0 0 0 3:=matrix_leaf (by decide)
lemma rDH:Aug 1 3 60 0 0 60 0:=matrix_leaf (by decide)
abbrev F4:=d (j XJ (f qpR (b v8 bX))) (b (b wT XB) (a rDG rDH))
abbrev XK:=j F4 F4
abbrev w2:=f (k XJ (k p7O qpR)) (f XJ (b F1 XB))
lemma qpS:Aug 1 3 238 0 375 113 0:=matrix_leaf (by decide)
abbrev F5:=C 45 (C 24 F3 F3) (C 21 F3 (w XI (l XK (d w2 (a qpS qpS)))))
abbrev qpT:=f WF WF
abbrev qpU:=k qpT qpT
abbrev w3:=A 4 (b (f Ve FM) (c K2 K2)) qpU
abbrev qpV:=b oI bJ
abbrev XL:=b wT o6
abbrev qpW:=d (d (k kK (f qpV qpV)) XL) (d XL XL)
abbrev XM:=b Xl gC
abbrev qpX:=d b7 qpM
abbrev qpY:=b (d uT uT) qpX
abbrev qpZ:=a (q XM (r XM XM)) (b qpY qpY)
abbrev qp0:=C 12 (C 10 w3 (C 5 w3 w3)) (A 6 (m qpW qpW) (l qpZ qpZ))
abbrev XN:=b (b oY b7) gC
abbrev XO:=b aW (b gA h2)
abbrev XP:=b XO gC
abbrev F6:=f XP XN
abbrev qp1:=f (f (b FN gC) XN) F6
abbrev qp2:=A 5 w3 w3
lemma rDI:Aug 1 2 238 0 132 172 0:=matrix_leaf (by decide)
abbrev qp3:=b aA bX
abbrev qp4:=b qnM bX
abbrev F7:=b cJ cJ
abbrev qp5:=b F1 F7
abbrev qp6:=B 279 (B 105 F5 (C 51 (A 27 qp0 qp0) (C 24 (C 13 (E 10 (D 2 qp1 qp1) qp2) (E 10 (n rDI (f (f (f qp3 qp4) qp5) (f (b qpN F7) qp5))) qp2)) (B 12 XI XI)))) (B 186 F5 (B 93 F5 F5))
lemma qp7:Aug 1 6 119 0 426 48 0:=matrix_leaf (by decide)
lemma qp8:Aug 1 3 119 0 213 48 0:=matrix_leaf (by decide)
abbrev XQ:=f nZ o3
abbrev qp9:=f kL XC
abbrev qqA:=o hZ BG
abbrev XR:=f kL qqA
lemma rDJ:Aug 1 15 119 0 714 0 9:=matrix_leaf (by decide)
lemma qqB:Aug 1 4 30 0 60 0 2:=matrix_leaf (by decide)
abbrev qqC:=f nZ (b QS f0)
abbrev qqD:=t qqC qqC
abbrev o7:=d hJ hJ
abbrev F8:=d hJ o7
abbrev qqE:=g bV F8
abbrev qqF:=g bV qqE
abbrev o8:=g bV o7
abbrev qqG:=h (g qdL o8) (g bV (d o7 o7))
lemma rDK:Aug 1 6 59 0 42 52 0:=matrix_leaf (by decide)
abbrev XS:=f Dy Xl
abbrev qqH:=q XS (r XS XS)
abbrev qqI:=b gB (b tZ bX)
abbrev XT:=d qqI qqI
abbrev qqJ:=a qqH XT
lemma XU:Aug 1 7 15 0 56 7 0:=matrix_leaf (by decide)
abbrev qqK:=a XU (a XU XU)
lemma rDL:Aug 1 8 15 0 30 0 6:=matrix_leaf (by decide)
abbrev qqL:=v (a qqK qqK) (a (m rDL (d qeD (g kP FL))) (d tE tE))
abbrev qqM:=j qqL qqL
abbrev qqN:=B 21 (w (C 6 (a qp7 qp7) (C 6 (a qp8 qp8) (j (q XQ (r XQ XQ)) (l (b o4 o4) (f (f qp9 qp9) (b XR qgY)))))) (w rDJ (A 5 (x (b (b (o cF eX) pO6) (d d1 (a qqB qqB))) (q qqD qqD)) (k (b (h (d VC o7) qqF) (h o7 (d hJ (g bV qqF)))) (f qqG qqG))))) (A 12 (C 6 (c (m rDK qqH) (a XT XT)) (s qqJ qqJ)) (A 6 qqM qqM))
lemma qqO:Aug 1 2 14 0 8 10 0:=matrix_leaf (by decide)
lemma XV:Aug 1 4 14 0 40 4 0:=matrix_leaf (by decide)
abbrev qqP:=F 1 Tw (h (E 1 i1 qfZ) Cb)
abbrev F9:=a wJ wK
abbrev qqQ:=h (g wJ (c F9 F9)) (d VS VS)
abbrev qqR:=m mW qcX
lemma qqS:Aug 1 6 30 0 90 15 0:=matrix_leaf (by decide)
abbrev qqT:=a qqS qqS
abbrev qqU:=g mW (c F8 (a F8 F8))
abbrev qqV:=a jJ o8
lemma rDM:Aug 1 2 30 0 25 18 0:=matrix_leaf (by decide)
abbrev qqW:=T 1 bW (S 0 i6 fI)
lemma rDN:Aug 1 4 15 0 13 12 0:=matrix_leaf (by decide)
abbrev qqX:=D 2 (a o8 o8) (D 2 rDN (B 1 XR XR))
abbrev qqY:=o E5 (g bH (a Tx p2W))
abbrev qqZ:=b qqY qqY
abbrev qq0:=h cT hX
lemma qq1:Aug 1 6 30 0 84 16 0:=matrix_leaf (by decide)
lemma qq2:Aug 1 3 15 0 21 8 0:=matrix_leaf (by decide)
abbrev qq3:=g qq2 (c qq2 tZ)
abbrev qq4:=c qq3 qq3
lemma o9:Aug 1 7 15 0 42 9 0:=matrix_leaf (by decide)
lemma qq5:Aug 1 8 11 0 33 0 5:=matrix_leaf (by decide)
abbrev qq6:=h (g Qs (a AM ED)) (a qq5 (a qq5 Kn))
abbrev qq7:=g bE iX
lemma XW:Aug 1 9 15 0 63 8 0:=matrix_leaf (by decide)
abbrev qq8:=a XW XW
abbrev qq9:=W qY aJ
abbrev Ga:=b a5 dU
abbrev qrA:=c Ga Ga
abbrev qrB:=h (h (h fM D6) qq9) (d qrA qrA)
abbrev qrC:=B 1 qrB qrB
abbrev qrD:=A 4 (L 2 (c (m o9 (m o9 (d FO (c dP dP)))) (a o9 (a o9 (a o9 (a o9 (o i3 j7)))))) (B 1 qq6 qq6)) (L 4 (g (o u6 Tc) (a (h (a An OX) (W bE (g bE qq7))) (a XW (a qq8 qq8)))) (B 2 qrC qrC))
abbrev XX:=C 9 qrD qrD
lemma qrE:Aug 1 3 238 0 198 172 0:=matrix_leaf (by decide)
abbrev qrF:=b qp4 F7
abbrev qrG:=f (f (f qb6 (b n8 cJ)) qrF) (f (b qp3 F7) qrF)
abbrev XY:=s (s w2 w2) (s qrE (m qrE qrG))
abbrev qrH:=w w1 XY
lemma qrI:Aug 1 6 119 0 198 86 0:=matrix_leaf (by decide)
abbrev w4:=f (b qj1 Rc) (b (b n5 b7) Rc)
abbrev qrJ:=l (m F4 F4) (m qrI (m qrI (z w4 (t w4 w4))))
abbrev qrK:=A 9 qrJ qrJ
abbrev qrL:=B 6 w1 w1
abbrev XZ:=D 12 qrL qrL
abbrev qrM:=C 24 XZ XZ
lemma rDO:Aug 1 2 238 0 226 125 0:=matrix_leaf (by decide)
lemma qrN:Aug 1 2 59 0 59 0 1:=matrix_leaf (by decide)
abbrev Gb:=f (c qrN qrN) (b o3 (c Rd Rd))
abbrev qrO:=r Gb Gb
abbrev qrP:=b qa6 (b FK FK)
abbrev qrQ:=f FM FM
abbrev qrR:=k qrQ qrQ
abbrev X0:=A 5 (A 4 (b (f kE (b (p fK (p jF wB)) tG)) qrP) qrR) (A 4 (b qjO qrP) qrR)
abbrev qrS:=c XP XP
abbrev qrT:=b qa2 (c b7 b7)
abbrev qrU:=f qrS (b qrT (c gC gC))
abbrev qrV:=t qrU qrU
abbrev qrW:=b rD rD
abbrev qrX:=c qrW qrW
abbrev X1:=b kG iR
abbrev qrY:=A 4 (b (j (p d0 qrX) qa7) (b qrX (b iR X1))) qpU
abbrev qrZ:=D 14 (D 2 qrV qrV) (D 7 qrY qrY)
abbrev Gc:=D 36 (B 20 (E 7 rDO (x w2 (k qrO qrO))) (C 10 X0 X0)) (A 18 qrZ qrZ)
abbrev qr0:=B 21 F3 (C 9 (B 6 XK XK) XY)
abbrev qr1:=C 45 qr0 qr0
abbrev X2:=D 180 (E 126 Gc (D 63 Gc Gc)) (B 90 qr1 qr1)
abbrev qr2:=b c6 qgG
abbrev X3:=b qr2 qr2
abbrev w5:=A 5 (l (r F6 F6) XH) (d (l (f (f (b aX XF) (b oU b7)) XN) qpP) (b (b qgH X3) (b X3 X3)))
abbrev qr3:=l (f Gb Gb) w2
lemma qr4:Aug 1 5 238 0 330 172 0:=matrix_leaf (by decide)
abbrev X4:=B 25 w5 (B 15 w5 (C 5 (B 5 qr3 qr3) (B 5 qr4 (B 5 qr4 (n (f w4 w4) qrG)))))
abbrev qr5:=o b5 nX
abbrev qr6:=o f1 qr5
abbrev qr7:=b qr6 qr6
abbrev qr8:=q qr7 (g (f oU oU) Xm)
abbrev qr9:=k qr8 qr8
abbrev qsA:=f (c XO XO) qrT
abbrev X5:=A 7 (A 4 (d (d (k VJ (f v9 v9)) qrS) (b (b Dv (b uQ uQ)) qr7)) qr9) (A 4 (q (f (d n1 n1) (b (b (h lV cH) WP) (d cJ cJ))) (r qsA qsA)) qr9)
abbrev qsB:=d cI (d cI cI)
lemma qsC:Aug 1 6 15 0 0 15 0:=matrix_leaf (by decide)
lemma qsD:Aug 1 6 30 0 30 25 0:=matrix_leaf (by decide)
lemma qsE:Aug 1 6 60 0 60 50 0:=matrix_leaf (by decide)
lemma qsF:Aug 1 6 119 0 108 101 0:=matrix_leaf (by decide)
lemma rDP:Aug 1 2 238 0 14 231 0:=matrix_leaf (by decide)
abbrev X6:=b d3 aC
abbrev qsG:=b X6 aL
lemma rDQ:Aug 1 2 29 0 8 25 0:=matrix_leaf (by decide)
abbrev qsH:=g Dp gA
abbrev X7:=c uZ b7
abbrev qsI:=b X7 X7
abbrev kR:=E 1 Dp uN
abbrev qsJ:=a QR QR
lemma qsK:Aug 1 2 119 0 36 101 0:=matrix_leaf (by decide)
abbrev qsL:=D 5 X0 (D 2 (n rDP (f (k (b oK p9J) (f qsG qsG)) (b (b VJ d1) (b d1 d1)))) (f (f (b (g rDQ (b (b qsH qsH) nE)) qsI) (b (b (b kR qsJ) X7) qsI)) (E 1 qsK (t qsK F6))))
abbrev qsM:=D 15 qsL qsL
lemma X8:Aug 1 7 15 0 49 8 0:=matrix_leaf (by decide)
abbrev Gd:=a X8 (a X8 X8)
abbrev qsN:=d Gd Gd
abbrev qsO:=a qsN qsN
abbrev qsP:=a Gd Gd
lemma qsQ:Aug 1 7 12 0 48 0 3:=matrix_leaf (by decide)
lemma X9:Aug 1 3 7 0 12 3 0:=matrix_leaf (by decide)
abbrev Ya:=g X9 tQ
abbrev qsR:=c Ya Ya
abbrev qsS:=h iI dG
abbrev qsT:=m vT qsS
abbrev qsU:=u (m tS qsT) (a tS (h t2 t2))
lemma Yb:Aug 1 3 15 0 27 6 0:=matrix_leaf (by decide)
lemma Yc:Aug 1 3 15 0 24 7 0:=matrix_leaf (by decide)
abbrev qsV:=a Yc Yc
abbrev qsW:=c qsV qsV
abbrev qsX:=d qsW qsW
abbrev Ge:=h (a (n (c Yb (a Yb Yb)) qiX) (g fZ (d tD tD))) (a qsX qsX)
abbrev qsY:=m Ge Ge
lemma Yd:Aug 1 5 9 0 15 6 0:=matrix_leaf (by decide)
lemma rDR:Aug 1 3 8 0 6 6 0:=matrix_leaf (by decide)
abbrev Gf:=b b2 rN
lemma Ye:Aug 1 15 15 0 105 0 8:=matrix_leaf (by decide)
abbrev Yf:=a Ye (a Ye Ye)
abbrev qsZ:=b (v (o Fn (g lZ (a Yd (a Yd Yd)))) (d (n Yc (j tQ (m rDR nY))) (c Gf Gf))) Yf
abbrev qs0:=A 6 (j Ge Ge) (m qsZ qsZ)
abbrev qs1:=A 24 (A 12 (G 9 (a qsO qsO) (L 9 (c qsP qsP) (L 6 (c (a (d dI (a TA TA)) (a qsQ qsQ)) (h qsR qsR)) (L 3 qsU qsU)))) (A 6 qsY qsY)) (B 12 qs0 qs0)
lemma qs2:Aug 1 7 15 0 63 6 0:=matrix_leaf (by decide)
lemma qs3:Aug 1 14 15 0 84 9 0:=matrix_leaf (by decide)
abbrev qs4:=a qs3 qs3
abbrev Yg:=a Yf Yf
abbrev qs5:=o (a (d (n kP (j pmU (h eH bS))) (a qs2 qs2)) (a qs4 qs4)) Yg
lemma rDS:Aug 1 15 30 0 135 21 0:=matrix_leaf (by decide)
lemma Yh:Aug 1 7 30 0 105 15 0:=matrix_leaf (by decide)
abbrev qs6:=a Yh Yh
abbrev qs7:=c (b rA aB) qo8
abbrev Yi:=h (B 15 rDS (C 15 (a Yh (a qs6 qs6)) (A 6 (B 6 (d (n bV VC) pz7) (l qs7 qs7)) (s VW VW)))) (h Yg Yg)
abbrev qs8:=A 30 (G 15 (v qs5 qs5) Yi) (A 15 Yi Yi)
abbrev qs9:=A 102 (C 45 qs1 qs1) (B 51 qs8 qs8)
abbrev qtA:=D 384 (B 204 (C 70 (D 35 (B 20 w5 (B 10 w5 w5)) X4) (D 35 X4 X4)) (E 99 (D 91 X5 (B 77 X5 (B 63 X5 Gc))) (B 60 (C 15 XZ (D 6 XY (j (a qpQ (b (b (b qsB (a qsC qsC)) (a qsD qsD)) (a qsE qsE))) (m qsF (m qsF XH))))) (D 30 qsM qsM)))) (B 192 qs9 qs9)
abbrev rDT:=C 1446 (C 738 (D 369 (B 162 (A 72 (C 36 qqN qqN) (A 36 (G 18 (C 9 (B 6 (a (k (d (d (E 1 qqO d8) (a XV XV)) qeN) (F 1 qqP qqP)) (b qqQ qqQ)) (d (c (j qqR qqR) (a qqT qqT)) (b qqU qqU))) (m (x (D 2 (b qqV qqV) (B 2 (b o8 o8) (z rDM (r qqW qqW)))) (k qqX qqX)) (l (a qqZ qqZ) (c (a (b (b qq0 oT) mX) (a qq1 qq1)) (b qq4 qq4))))) XX) (A 18 XX XX))) (C 96 (D 36 (C 15 qrH qrH) (B 18 qrK qrK)) (B 48 qrM qrM))) X2) (D 369 X2 X2)) (C 723 qtA qtA)
lemma rJS:Aug 50 191 238 4765 0 0 0:=B 2859 (C 954 (C 492 (A 230 (B 115 qnR qnR) (A 116 (F 58 (B 28 qn1 qn1) (D 29 qoK qoK)) (B 58 qoP qoP))) (A 246 qpD qpD)) (C 477 qp6 qp6)) rDT
lemma qtB:Aug 1 25 44 0 660 0 10:=matrix_leaf (by decide)
lemma Yj:Aug 1 22 25 0 330 10 0:=matrix_leaf (by decide)
abbrev Yk:=a Yj Yj
lemma Yl:Aug 1 11 25 0 165 10 0:=matrix_leaf (by decide)
abbrev Ym:=a Yl Yl
abbrev qtC:=h qnB aP
abbrev qtD:=j (f qtC qtC) OI
lemma qtE:Aug 1 4 25 0 60 10 0:=matrix_leaf (by decide)
abbrev qtF:=C 5 (a qtE qtE) (E 5 o2 qtD)
abbrev qtG:=d qtF Ym
lemma Yn:Aug 1 12 25 0 180 10 0:=matrix_leaf (by decide)
abbrev qtH:=a Yn Yn
abbrev Gg:=A 15 (A 5 (a qtB qtB) (F 5 Yk (C 5 Ym (C 5 qmK qtD)))) (A 10 (h qtG Yk) (F 5 qtG (d qtF qtH)))
lemma rDU:Aug 1 11 25 0 110 15 0:=matrix_leaf (by decide)
abbrev qtI:=d b6 b6
abbrev qtJ:=j iS (d DL aY)
abbrev qtK:=B 5 rDU (C 5 Lx (j (g (f dY dY) qtI) qtJ))
abbrev qtL:=C 5 (a Yl Ym) qtK
abbrev qtM:=F 5 (a Yj Yk) qtL
lemma Yo:Aug 1 5 25 0 75 10 0:=matrix_leaf (by decide)
abbrev Yp:=H 3 a3 nC
abbrev qtN:=k p3T (k Xk y4)
lemma Yq:Aug 1 23 25 0 345 10 0:=matrix_leaf (by decide)
abbrev qtO:=A 10 (A 15 qtM (F 5 (l (C 7 (a Yo (a Yo Yo)) (A 4 (n rZ (j Qd Yp)) (q qtN qtN))) (d (s WW (j aN (j bQ jC))) (d WX WX))) (d qtK (a Yn qtH)))) (A 5 qtM (h qtL (a Yq (a Yq Yq))))
lemma qtP:Aug 1 12 178 0 1056 90 0:=matrix_leaf (by decide)
abbrev Gh:=b Ga Ga
abbrev qtQ:=b Gh (b kA dT)
abbrev Yr:=f qtQ (f Gh ES)
abbrev qtR:=z Yr (t Yr Yr)
abbrev qtS:=b eW eW
abbrev qtT:=f a7 Ex
lemma qtU:Aug 1 3 178 0 462 24 0:=matrix_leaf (by decide)
abbrev qtV:=b QF QF
abbrev qtW:=j qtV (j a7 EH)
abbrev qtX:=b a7 a7
abbrev qtY:=b dC eE
abbrev w6:=d qtW (b qtX (b a7 qtY))
lemma qtZ:Aug 1 6 11 0 24 7 0:=matrix_leaf (by decide)
lemma qt0:Aug 1 6 45 0 108 27 0:=matrix_leaf (by decide)
abbrev qt1:=a w6 (b (b (b (a qtZ qtZ) a0) pMR) (a qt0 qt0))
lemma qt2:Aug 1 7 178 0 847 57 0:=matrix_leaf (by decide)
abbrev qt3:=a qt2 qt2
abbrev qt4:=B 50 Gg (B 30 Gg qtO)
lemma qt5:Aug 1 6 178 0 462 101 0:=matrix_leaf (by decide)
abbrev qt6:=j w6 w6
abbrev qt7:=m w6 w6
abbrev qt8:=D 6 qt7 qt7
abbrev qt9:=A 12 qt8 qt8
abbrev quA:=b oP oP
abbrev quB:=j quA (j oP (b (O 3 cC IG) jV))
lemma rDV:Aug 1 3 44 0 9 41 0:=matrix_leaf (by decide)
lemma Ys:Aug 1 5 11 0 22 0 3:=matrix_leaf (by decide)
abbrev Yt:=a Ys (a Ys Ys)
abbrev quC:=C 39 (E 24 (B 6 qt5 qt6) qt9) (C 24 (D 15 qt5 (w qt6 (j (j (b (b (G 3 (g cC UF) Pk) oP) quA) quB) (j (g rDV (b (b (p c9 (p c9 Bd)) Yt) (b Yt Yt))) quB)))) qt9)
lemma rDW:Aug 1 25 178 0 501 158 0:=matrix_leaf (by decide)
abbrev quD:=B 69 quC (B 69 rDW quC)
abbrev quE:=E 276 (D 140 (B 65 Gg (B 35 qtO (B 15 Gg (C 6 (w qtP (w qtP (l (j qtR qtR) (d (f (f (b DF a7) (f a7 Th)) (f (b qtS qtS) qtT)) (a qtU qtU))))) (d (j qt1 qt1) (a qt3 qt3)))))) (B 70 qt4 qt4)) (D 138 quD quD)
abbrev quF:=B 501 quE quE
lemma Yu:Aug 1 6 89 0 288 41 0:=matrix_leaf (by decide)
lemma quG:Aug 1 6 45 0 144 21 0:=matrix_leaf (by decide)
abbrev Yv:=a iT Et
abbrev Yw:=c jN aT
abbrev quH:=f pPM (b (o Yw Ya) p8R)
abbrev quI:=k (b (b (p (a uB Am) Wy) Yv) (b Yv Yv)) (t quH quH)
abbrev quJ:=b TP TP
abbrev quK:=c eY a7
lemma rDX:Aug 1 3 12 0 3 11 0:=matrix_leaf (by decide)
abbrev quL:=a rDX pTX
abbrev quM:=b (o zP p8E) (c quL quL)
abbrev quN:=m Yu (j (b quJ quJ) (j (c quK quK) quM))
abbrev Yx:=j quI quN
abbrev Yy:=b B2 B2
abbrev quO:=b Yy Yy
abbrev Yz:=c Qk Qk
abbrev quP:=f Yz D9
abbrev quQ:=f Yz ES
abbrev quR:=f (f quO quP) (f quO quQ)
lemma rDY:Aug 1 2 12 0 4 10 0:=matrix_leaf (by decide)
abbrev Gi:=g pgP a7
abbrev quS:=b Gi Gi
abbrev Gj:=p eJ jF
lemma quT:Aug 1 2 22 0 38 3 0:=matrix_leaf (by decide)
lemma quU:Aug 1 2 10 0 18 1 0:=matrix_leaf (by decide)
abbrev YA:=c (b (c quT quT) (b (c quU quU) BB)) qtQ
lemma rDZ:Aug 1 2 45 0 16 37 0:=matrix_leaf (by decide)
lemma quV:Aug 1 3 22 0 44 0 1:=matrix_leaf (by decide)
lemma rD0:Aug 1 2 23 0 16 15 0:=matrix_leaf (by decide)
abbrev quW:=f Gh hY
lemma quX:Aug 1 2 11 0 22 0 0:=matrix_leaf (by decide)
abbrev quY:=c quX quX
lemma quZ:Aug 1 2 23 0 38 4 0:=matrix_leaf (by decide)
abbrev YB:=D 5 (q quR quR) (D 2 (k (b (b (f gS (E 1 rDY Qu)) Gi) quS) (k quS (k Gi (k CR (f Gj Gj))))) (f (f YA (E 1 rDZ (f (a quV quV) (E 1 rD0 D9)))) (f YA (c quW (b (b (b bA Rb) quY) (c quZ quZ))))))
abbrev qu0:=D 9 YB YB
abbrev YC:=C 18 qu0 qu0
abbrev qu1:=C 72 (C 36 (C 12 (D 6 (b (a Yu Yu) (b Db (a quG quG))) Yx) (D 6 Yx Yx)) YC) (C 36 YC YC)
abbrev qu2:=d (a (g q5 (a r4 r4)) qbX) (a tT kM)
abbrev qu3:=F 1 qu2 qu2
lemma qu4:Aug 1 4 5 0 16 1 0:=matrix_leaf (by decide)
lemma qu5:Aug 1 5 6 0 20 2 0:=matrix_leaf (by decide)
abbrev qu6:=d (b (a (W cE (a qu4 qu4)) (a qu5 qu5)) qcE) ql2
abbrev qu7:=a vB vB
lemma qu8:Aug 1 6 12 0 24 0 4:=matrix_leaf (by decide)
abbrev qu9:=g Sc (b CG p8Q)
abbrev Gk:=A 5 (k qu3 qu3) (j (F 1 qu6 qu6) (d (j qu7 (a R1 (a qu8 qu8))) (c qu9 qu9)))
abbrev YD:=w Gk Gk
abbrev qvA:=b qbD tP
abbrev qvB:=g qG n3
abbrev qvC:=c qvB qvB
abbrev qvD:=b qvC qvC
abbrev qvE:=c (B 1 (f qvA qvA) (g (b (b eN dT) Gh) YA)) (b qvD qvD)
abbrev qvF:=o p2L UM
abbrev qvG:=b (p aF Tw) CC
abbrev qvH:=a OR OR
abbrev qvI:=g vK (c vK AR)
lemma rD1:Aug 1 6 45 0 162 18 0:=matrix_leaf (by decide)
abbrev qvJ:=c CG CG
lemma rD2:Aug 1 3 45 0 81 18 0:=matrix_leaf (by decide)
lemma rD3:Aug 1 3 45 0 9 42 0:=matrix_leaf (by decide)
abbrev pA:=b hH aQ
abbrev qvK:=g rD2 (a rD3 (b pA SY))
abbrev qvL:=C 33 (D 18 YD YD) (D 15 YD (A 9 (s qvE qvE) (s (j (c (b qvF qu7) (a qvG qvG)) (c (b qvF (a qvH qvH)) (c qvI qvI))) (c (m rD1 (j (b qvJ qvJ) quM)) (c qvK qvK)))))
abbrev qvM:=A 69 qvL qvL
lemma rD4:Aug 1 3 89 0 45 74 0:=matrix_leaf (by decide)
abbrev qvN:=b hB eW
lemma rD5:Aug 1 3 22 0 0 0 3:=matrix_leaf (by decide)
lemma rD6:Aug 1 3 22 0 0 22 0:=matrix_leaf (by decide)
abbrev qvO:=a rD5 rD6
abbrev qvP:=b qvN qvO
abbrev Gl:=b lA lA
abbrev qvQ:=b Gl qtY
lemma rD7:Aug 1 2 3 0 3 2 0:=matrix_leaf (by decide)
abbrev qvR:=b TB dQ
abbrev qvS:=b qvR qvR
lemma rD8:Aug 1 3 45 0 24 37 0:=matrix_leaf (by decide)
lemma qvT:Aug 1 5 178 0 390 100 0:=matrix_leaf (by decide)
abbrev qvU:=b bP a2
abbrev qvV:=b qvU qvU
abbrev qvW:=f (b qvV qvV) quP
abbrev qvX:=b qI dT
abbrev qvY:=a (n (f (b qvX Yz) quQ) qtW) (b (b y5 y5) (b y5 (b QQ iA)))
abbrev Gm:=D 5 qvY qvY
abbrev Gn:=C 10 Gm Gm
abbrev qvZ:=C 20 Gn Gn
abbrev qv0:=b fC fC
abbrev YE:=b qv0 qv0
abbrev qv1:=f YE quW
abbrev qv2:=r qv1 qv1
abbrev qv3:=x (f (f qvP (f Gl Sr)) (f (b Gl Gl) (f qvO R8))) (k qv2 qv2)
abbrev qv4:=b (p fK wB) iR
abbrev qv5:=f qv4 qv4
abbrev qv6:=c II II
abbrev qv7:=b (p fK s9) kG
abbrev qv8:=k kG (L 1 hR hR)
abbrev qv9:=j (k (b Vf X1) qv5) (j qv6 (k qv7 qv8))
abbrev Go:=C 5 qv9 qv9
abbrev YF:=C 10 Go Go
lemma rD9:Aug 1 4 44 0 44 33 0:=matrix_leaf (by decide)
abbrev h5:=S 0 kA kA
abbrev YG:=a QY (d h5 h5)
abbrev qwA:=x (a rD9 (b YG YG)) (k (k (Z 10 0 0 (U (V (U d0))) tG) qv8) qv5)
abbrev YH:=j qv6 (b (p Vh tG) X1)
lemma qwB:Aug 1 2 45 0 36 27 0:=matrix_leaf (by decide)
abbrev qwC:=g qwB (g qwB (b Yy (b kA dM)))
abbrev qwD:=C 17 YF (A 9 (x qwA qwA) (l (l YH YH) (Y 60 3 0 YH (U (a qwC qwC)))))
abbrev qwE:=C 74 (C 40 (C 20 (B 7 qv3 qv3) (A 10 Go Go)) (A 20 YF YF)) (A 37 qwD qwD)
abbrev qwF:=f h5 En
abbrev qwG:=f (b T2 h5) qwF
abbrev qwH:=b h5 h5
abbrev qwI:=o b5 (h cF cF)
abbrev qwJ:=a (x (k (b DF Dq) (f DF Th)) (q qwG qwG)) (b (d (b Dq (b dC aQ)) (d qwH qwH)) (b (b qwI qwI) (b sJ TK)))
lemma qwK:Aug 1 4 45 0 45 0 3:=matrix_leaf (by decide)
abbrev qwL:=j (k (c QY YG) (f (b qjN kG) qv7)) (c (k (g T2 h5) (r En En)) (a qwK qwK))
abbrev Gp:=C 5 qwL qwL
abbrev Gq:=C 10 Gp Gp
abbrev qwM:=C 20 Gq Gq
lemma YI:Aug 1 2 63 0 63 0 1:=matrix_leaf (by decide)
abbrev qwN:=c o1 o1
lemma qwO:Aug 1 2 32 0 32 16 0:=matrix_leaf (by decide)
abbrev qwP:=g YI (b (b hJ qwN) (c qwO qwO))
abbrev qwQ:=g YI (g YI qwP)
lemma rEA:Aug 1 4 63 0 126 0 2:=matrix_leaf (by decide)
lemma qwR:Aug 1 4 31 0 62 0 2:=matrix_leaf (by decide)
abbrev qwS:=b OD (g cZ dM)
abbrev qwT:=b uK uK
abbrev qwU:=c qmC (c cK cK)
abbrev qwV:=C 7 (a qwQ qwQ) (E 7 rEA (A 4 (s (a qwR qwR) (j (c qwS qwS) (b (H 3 b1 (s mF qL)) qwT))) (k qwU qwU)))
abbrev qwW:=C 7 qwV qwV
abbrev YJ:=g o1 cK
abbrev qwX:=h CH CH
abbrev qwY:=d (g qmB YJ) (b qwX qwX)
abbrev qwZ:=F 1 qwY qwY
abbrev qw0:=A 4 (v (h (d Cf Cf) (d bX (g bV RQ))) (l (b qr5 TK) (l pA (d (f q3 rP) pA)))) (F 2 qwZ qwZ)
lemma qw1:Aug 1 5 63 0 0 0 5:=matrix_leaf (by decide)
lemma rEB:Aug 1 5 63 0 0 63 0:=matrix_leaf (by decide)
lemma rEC:Aug 1 3 31 0 31 0 2:=matrix_leaf (by decide)
lemma rED:Aug 1 2 31 0 22 20 0:=matrix_leaf (by decide)
lemma rEE:Aug 1 3 32 0 32 0 2:=matrix_leaf (by decide)
lemma qw2:Aug 1 3 8 0 16 0 1:=matrix_leaf (by decide)
abbrev YK:=a qw2 qw2
abbrev qw3:=g o1 v0
abbrev qw4:=f (D 2 rEC (z rED (f oU kF))) (t rEE (b (b DH YK) qw3))
abbrev qw5:=C 6 (a qw1 (a qw1 rEB)) (l qw4 qw4)
abbrev qw6:=b (b cJ aL) kI
lemma Gr:Aug 1 3 63 0 63 0 2:=matrix_leaf (by decide)
abbrev qw7:=a Gr Gr
abbrev qw8:=c Gr qw7
abbrev YL:=k (f cJ EY) (f EY EY)
lemma rEF:Aug 1 3 63 0 63 42 0:=matrix_leaf (by decide)
lemma qw9:Aug 1 3 45 0 18 39 0:=matrix_leaf (by decide)
abbrev qxA:=S 0 AE dB
lemma rEG:Aug 1 2 45 0 12 39 0:=matrix_leaf (by decide)
abbrev qxB:=b lA aN
abbrev qxC:=d (D 2 rEG (f qvX Uf)) (b (b (d hH hH) vB) (d qxB qxB))
abbrev YM:=B 2 qxC qxC
abbrev YN:=B 4 YM YM
abbrev YO:=D 8 YN YN
abbrev qxD:=F 63 (B 35 (C 14 qwW qwW) (B 21 (C 7 qw0 qw0) (C 9 (C 6 qw5 qw5) (l (C 6 (g qw6 qw8) (E 6 qw7 (s YL YL))) (l (g qw6 (c Gr qwP)) (g (m rEF YL) qw8)))))) (F 32 (C 16 (D 8 (B 4 (l (c qw9 (a qw9 (b Dq SY))) (c (j (b jX jX) pXR) (b (S 0 (S 0 hA dB) qxA) (b qxA (T 0 dB dB))))) YM) YN) YO) (C 16 YO YO))
abbrev rEH:=B 853 (C 276 (B 126 qu1 qu1) (C 138 qvM qvM)) (C 406 (B 296 (C 80 (C 40 (C 20 (D 5 (j (n rD4 (c (k qvP (f Ds Sr)) (b (b pA pA) qvQ))) (s (b (b pA (b aQ (b (p rD7 a3) aP))) qvQ) (j (b qvS qvS) (m rD8 (k Ds D8))))) (B 5 qvT (B 5 qvT (n (f qvW qvW) (f (k qtV (k a7 p3L)) (f qtX qtT)))))) (A 10 Gm Gm)) (A 20 Gn Gn)) (A 40 qvZ qvZ)) (B 148 qwE qwE)) (B 252 (C 80 (C 40 (C 20 (A 7 qwJ qwJ) (A 10 Gp Gp)) (A 20 Gq Gq)) (A 40 qwM qwM)) (A 126 qxD qxD)))
lemma rEI:Aug 1 4 22 0 8 20 0:=matrix_leaf (by decide)
abbrev qxE:=b aB eU
abbrev qxF:=a rEI (c qxE qxE)
abbrev YP:=g cZ eE
lemma rEJ:Aug 1 4 11 0 4 10 0:=matrix_leaf (by decide)
abbrev qxG:=j (b qxF qxF) (j (b (c gS gS) (a YP YP)) (k (B 1 rEJ (o tF iN)) (k N3 (t Gj Gj))))
abbrev qxH:=s qxG qxG
abbrev pB:=C 21 (A 9 Gk Gk) (C 12 YB (A 6 qxH qxH))
abbrev qxI:=b rV eU
abbrev qxJ:=b Qr qxI
lemma qxK:Aug 1 2 44 0 72 8 0:=matrix_leaf (by decide)
lemma qxL:Aug 1 2 23 0 36 5 0:=matrix_leaf (by decide)
abbrev qxM:=b (c qxK qxK) (b n2 (c qxL qxL))
abbrev qxN:=d (f qxJ (f qxI Ex)) (c qxM qxM)
lemma qxO:Aug 1 6 22 0 108 4 0:=matrix_leaf (by decide)
lemma qxP:Aug 1 6 45 0 216 9 0:=matrix_leaf (by decide)
abbrev qxQ:=b YE (b h5 (b fC b6))
abbrev qxR:=l (b (b (g n2 (c n2 n2)) (a qxO qxO)) (a qxP qxP)) (d (k qxJ (f qvN Ex)) (c qxQ qxQ))
lemma qxS:Aug 1 3 89 0 210 19 0:=matrix_leaf (by decide)
abbrev YQ:=f YE qwF
abbrev qxT:=t YQ YQ
abbrev qxU:=q (a qxS qxS) qxT
lemma qxV:Aug 1 6 89 0 420 19 0:=matrix_leaf (by decide)
lemma rEK:Aug 1 2 89 0 38 70 0:=matrix_leaf (by decide)
abbrev qxW:=l (a qxV qxV) (n rEK (z YQ qxT))
abbrev qxX:=B 65 pB (B 26 pB (A 13 (C 6 (x quI (B 2 qxN qxN)) (m qxR qxR)) (C 6 (x quN (B 2 qxU qxU)) (m qxW qxW))))
lemma qxY:Aug 1 26 89 0 1248 41 0:=matrix_leaf (by decide)
lemma qxZ:Aug 1 26 45 0 624 21 0:=matrix_leaf (by decide)
abbrev qx0:=B 39 (b (a qxY qxY) (b pMX (a qxZ qxZ))) pB
abbrev YR:=B 39 pB pB
abbrev qx1:=B 78 qx0 YR
abbrev qx2:=B 78 YR YR
abbrev qx3:=D 156 qx2 qx2
lemma rJT:Aug 51 178 226 4529 0 0 0:=F 2525 (D 1002 quF quF) (B 1144 rEH (C 624 (C 273 (D 143 qxX (B 104 qx0 qxX)) (D 156 qx1 (B 117 pB qx1))) (C 312 qx3 qx3)))
abbrev qx4:=b mS jL
lemma qx5:Aug 1 5 52 0 190 14 0:=matrix_leaf (by decide)
abbrev qx6:=d (l (f qx4 qx4) (f (f i8 i8) ND)) (a qx5 qx5)
lemma qx7:Aug 1 10 13 0 60 7 0:=matrix_leaf (by decide)
abbrev YS:=a qx7 qx7
abbrev w7:=d dO FP
abbrev qx8:=b (b YS w7) (a BA BA)
abbrev Gs:=a qx6 qx8
abbrev YT:=B 5 qx6 Gs
abbrev qx9:=B 5 qx8 Gs
lemma qyA:Aug 1 14 52 0 266 33 0:=matrix_leaf (by decide)
lemma YU:Aug 1 2 14 1 13 0 0:=matrix_leaf (by decide)
abbrev Gt:=c YU dR
abbrev qyB:=Z 1 0 0 (U (V lC)) b3
abbrev YV:=S 0 qyB bW
abbrev YW:=b (T 1 eL Gt) YV
abbrev YX:=r YW YW
lemma qyC:Aug 1 13 14 0 42 0 10:=matrix_leaf (by decide)
abbrev qyD:=h (a qyC qyC) (h dO (d d6 d6))
abbrev qyE:=j iS OH
lemma qyF:Aug 1 13 14 0 91 7 0:=matrix_leaf (by decide)
abbrev qyG:=B 7 qyD (a (h (F 4 qyE (q O4 O4)) (a qyF qyF)) qyD)
abbrev qyH:=B 14 (B 7 qyA (B 7 qyA (x (q YW YX) (q YX YX)))) (A 7 qyG qyG)
abbrev qyI:=C 21 (D 5 YT qx9) qyH
lemma rEL:Aug 1 2 52 0 46 29 0:=matrix_leaf (by decide)
abbrev qyJ:=b (f bS kR) m8
lemma qyK:Aug 1 8 52 0 232 23 0:=matrix_leaf (by decide)
abbrev Gu:=b j3 aY
abbrev qyL:=k px5 (r vN vN)
lemma qyM:Aug 1 7 52 0 203 23 0:=matrix_leaf (by decide)
lemma YY:Aug 1 6 26 0 90 11 0:=matrix_leaf (by decide)
lemma YZ:Aug 1 3 26 0 45 11 0:=matrix_leaf (by decide)
abbrev qyN:=a YZ YZ
abbrev qyO:=n (c YZ qyN) pz3
lemma w8:Aug 1 3 26 0 33 15 0:=matrix_leaf (by decide)
abbrev qyP:=b eU aA
abbrev qyQ:=v (l (a YY (a YY YY)) qyO) (d qyO (g w8 (g w8 (g w8 (g w8 (c w8 qyP))))))
lemma qyR:Aug 1 12 26 0 132 15 0:=matrix_leaf (by decide)
abbrev qyS:=a qyR qyR
lemma Gv:Aug 1 6 26 0 66 15 0:=matrix_leaf (by decide)
abbrev qyT:=a Gv Gv
lemma qyU:Aug 1 9 26 0 81 17 0:=matrix_leaf (by decide)
abbrev Y0:=b cT aY
abbrev qyV:=g cW d6
abbrev Y1:=g cW (g cW qyV)
abbrev qyW:=v (a qyS qyS) (l (a qyT qyT) (m qyU (m qyU (b (d Y0 d6) Y1))))
abbrev qyX:=m qyQ qyW
lemma pC:Aug 1 2 27 0 12 21 0:=matrix_leaf (by decide)
abbrev Y2:=c kB kB
abbrev w9:=f i7 DQ
abbrev Y3:=k w9 (t d8 d8)
abbrev qyY:=n kB Y3
lemma qyZ:Aug 1 5 27 0 105 6 0:=matrix_leaf (by decide)
lemma qy0:Aug 1 13 26 0 169 13 0:=matrix_leaf (by decide)
abbrev qy1:=b nX nX
abbrev qy2:=d D2 qy1
abbrev qy3:=w (B 6 (d (l (g pC Y2) (n kB qyY)) (d (a qyZ qyZ) (d Y2 Y2))) qyQ) (m (F 6 (a qy0 qy0) (v qy2 qy2)) qyW)
lemma rEM:Aug 1 2 13 1 12 0 0:=matrix_leaf (by decide)
abbrev qy4:=g rEM dO
abbrev Y4:=G 3 lR O7
abbrev Y5:=a d6 d6
abbrev qy5:=g d6 (c Y5 Y5)
abbrev Y6:=u (a (l (t qy4 qy4) Y4) (a i9 (a i9 w7))) (a i9 qy5)
abbrev qy6:=F 5 Y6 Y6
lemma xA:Aug 1 5 13 0 30 7 0:=matrix_leaf (by decide)
abbrev qy7:=g xA (g xA (c xA (a xA (a xA nO))))
abbrev qy8:=F 36 (C 20 (D 10 YT YT) (A 10 qy6 (F 5 Y6 (u (a (h (E 5 dD (j (t cA cA) qX)) qn2) (a YS YS)) (c qy7 qy7))))) (C 21 (D 10 qx9 (B 5 Gs Gs)) qyH)
lemma qy9:Aug 1 10 26 0 150 11 0:=matrix_leaf (by decide)
lemma qzA:Aug 1 10 13 0 90 4 0:=matrix_leaf (by decide)
lemma rEN:Aug 1 2 52 0 43 32 0:=matrix_leaf (by decide)
lemma qzB:Aug 1 2 26 0 30 11 0:=matrix_leaf (by decide)
lemma qzC:Aug 1 2 13 0 18 4 0:=matrix_leaf (by decide)
abbrev qzD:=c qzC qzC
abbrev qzE:=b (c qzB qzB) (b dO qzD)
abbrev qzF:=b zX fI
abbrev qzG:=S 0 Tm bW
abbrev Y7:=b (T 1 eL qzF) qzG
lemma gD:Aug 1 21 52 0 567 25 0:=matrix_leaf (by decide)
abbrev xB:=a gD gD
abbrev qzH:=a xB xB
abbrev qzI:=b (L 1 aM Vq) (h t4 t4)
abbrev Y8:=k (s (g m6 BM) (b (j dQ pWC) (b VG wS))) (f qzI qzI)
lemma rEO:Aug 1 3 26 0 12 22 0:=matrix_leaf (by decide)
lemma pD:Aug 1 3 26 0 39 13 0:=matrix_leaf (by decide)
abbrev qzJ:=b (m rEO (f FQ Gu)) (c pD aE)
abbrev Y9:=B 21 gD (B 21 gD (B 21 gD (C 11 (C 5 Y8 Y8) (C 6 Y8 (s qzJ qzJ)))))
abbrev qzK:=B 21 gD Y9
abbrev qzL:=B 21 gD qzK
abbrev Za:=D 21 (B 21 Y9 Y9) (B 21 qzH (B 21 xB (B 21 gD qzL)))
lemma Zb:Aug 1 7 13 0 49 6 0:=matrix_leaf (by decide)
abbrev qzM:=a Zb Zb
abbrev qzN:=h (o (d WV fX) rF) qzM
lemma qzO:Aug 1 6 26 0 84 12 0:=matrix_leaf (by decide)
abbrev qzP:=b l2 aK
abbrev qzQ:=r qzP qzP
abbrev qzR:=F 4 (F 1 qzN qzN) (x (a qzO qzO) (x (b (b qK u8) dP) (k qzQ qzQ)))
abbrev qzS:=f FQ pyE
lemma qzT:Aug 1 3 26 0 51 9 0:=matrix_leaf (by decide)
lemma qzU:Aug 1 4 26 0 56 12 0:=matrix_leaf (by decide)
abbrev qzV:=d (b (E 1 SU (b dY aI)) j8) (a qzU qzU)
abbrev Zc:=o f1 eX
abbrev qzW:=d (d (b uN r5) jG) Zc
abbrev qzX:=B 1 qzW qzW
abbrev xC:=f hD f3
lemma qzY:Aug 1 2 27 0 10 22 0:=matrix_leaf (by decide)
abbrev qzZ:=d (z xC (t xC xC)) (g qzY (b C0 Q2))
abbrev qz0:=j eV sW
abbrev qz1:=d qz0 B5
abbrev Gw:=b pu6 cI
abbrev qz2:=g h0 B5
abbrev qz3:=A 6 (l qzZ qzZ) (l (d qz1 (g Gw qz2)) (d qz1 (g h0 qz2)))
lemma qz4:Aug 1 6 107 0 414 38 0:=matrix_leaf (by decide)
abbrev qz5:=a qz4 qz4
abbrev Gx:=f BR xC
abbrev Gy:=f v7 v7
abbrev xD:=b d4 aR
abbrev Gz:=T 1 fY d8
abbrev qz6:=f Gx (b Gz h0)
abbrev qz7:=q qz6 qz6
abbrev Zd:=a pD pD
lemma rEP:Aug 1 4 26 0 20 21 0:=matrix_leaf (by decide)
abbrev qz8:=r jE jE
lemma GA:Aug 1 7 26 0 91 13 0:=matrix_leaf (by decide)
abbrev Ze:=a GA GA
abbrev qz9:=a GA Ze
abbrev qAA:=d (E 4 Zd (B 4 rEP (k qz8 qz8))) qz9
abbrev GB:=b Yp (c dW dW)
lemma Zf:Aug 1 7 13 0 39 0 4:=matrix_leaf (by decide)
abbrev Zg:=b jC bU
abbrev qAB:=n m2 (g Zg (b fG fG))
abbrev Zh:=a Wl bU
abbrev qAC:=c Zh Zh
abbrev GC:=j (a L0 L1) (l (b qAC qAC) qAB)
abbrev qAD:=l (l (n xD (j pGK GB)) (j (a Zf (a Zf Zf)) qAB)) GC
lemma rEQ:Aug 1 6 26 0 54 17 0:=matrix_leaf (by decide)
abbrev qAE:=m rEQ (d (b (j aP jC) nK) qyN)
lemma rER:Aug 1 3 26 0 15 21 0:=matrix_leaf (by decide)
abbrev qAF:=m rER qzS
abbrev qAG:=d qAF (c Zd Zd)
abbrev qAH:=B 49 (A 24 (A 9 (B 6 qzR qzR) (F 4 (q (m Gv (m Gv (d qzS (a qzT qzT)))) (B 1 qzV qzV)) (F 2 qzX qzX))) (B 12 qz3 qz3)) (B 35 (C 8 (C 6 qz5 (j (q Gx (r Gx Gx)) (d (f (k hP Gy) (f bB wI)) (b xD xD)))) (C 8 qz5 (x qz7 qz7))) (A 18 (A 9 (F 4 qAA qAA) qAD) (A 9 qAD (F 6 (d qAE qz9) (l qAG qAG)))))
lemma rES:Aug 1 6 53 0 36 47 0:=matrix_leaf (by decide)
abbrev Zi:=f Ox Gz
abbrev Zj:=b (b (S 0 dB hU) (b Pj hU)) (b (T 0 dB RI) (S 0 RI fG))
lemma rET:Aug 1 3 27 0 0 0 3:=matrix_leaf (by decide)
lemma rEU:Aug 1 3 27 0 0 27 0:=matrix_leaf (by decide)
abbrev GD:=a rET rEU
abbrev qAI:=b nK nK
abbrev xE:=j bB Zg
abbrev qAJ:=n (b Nv GD) (c (j qAI xE) Zj)
abbrev qAK:=E 6 (a (m rES (q Zi (r Zi Zi))) (d Zj Zj)) (m qAJ qAJ)
abbrev qAL:=C 9 qAK qAK
lemma qAM:Aug 1 6 52 0 168 24 0:=matrix_leaf (by decide)
abbrev qAN:=j wY (h iI Bo)
lemma GF:Aug 1 7 13 0 42 7 0:=matrix_leaf (by decide)
abbrev Zk:=a GF GF
abbrev GG:=a GF Zk
abbrev qAO:=a GG GG
abbrev qAP:=b qAO qAO
abbrev qAQ:=h GG GG
abbrev qAR:=a qAQ qAQ
abbrev qAS:=h qAR qAR
abbrev qAT:=d (d (D 9 qAM (w qAM (A 4 (j (f W9 W9) (j tW (m vT qsT))) (j (p (c (E 1 l0 Kb) prC) tX) (a qAN uX))))) (b qAP qAP)) (b qAS qAS)
abbrev qAU:=A 18 (C 18 qAL qAL) (F 9 qAT qAT)
abbrev qAV:=B 108 (C 94 qAH qAH) (B 54 qAU qAU)
lemma rEV:Aug 1 20 52 0 620 21 0:=matrix_leaf (by decide)
lemma qAW:Aug 1 10 26 0 180 8 0:=matrix_leaf (by decide)
lemma qAX:Aug 1 2 13 0 8 9 0:=matrix_leaf (by decide)
lemma qAY:Aug 1 5 13 0 45 4 0:=matrix_leaf (by decide)
abbrev qAZ:=d (E 1 qAX tV) (a qAY qAY)
abbrev qA0:=q (a qAW qAW) (f qAZ qAZ)
abbrev qA1:=B 4 rEV (k qA0 qA0)
lemma Zl:Aug 1 7 52 0 147 31 0:=matrix_leaf (by decide)
abbrev qA2:=a Zl Zl
abbrev qA3:=a Zl (a qA2 qA2)
abbrev qA4:=c qA3 qA3
abbrev Zm:=d qA4 qA4
abbrev qA5:=c (a (B 4 qA1 qA1) Zm) (a Zm Zm)
lemma qA6:Aug 1 2 26 1 25 0 0:=matrix_leaf (by decide)
abbrev qA7:=s (z m6 (t qA6 qA6)) qAF
lemma rEW:Aug 1 6 26 0 52 0 4:=matrix_leaf (by decide)
abbrev qA8:=o (a eQ L3) (g pPB (u Xx Xx))
abbrev Zn:=d (E 5 nI (D 5 nI (B 5 nI qA7))) (g nI (a rEW (b (g p2Q ql4) qA8)))
lemma rEX:Aug 1 4 26 0 26 0 3:=matrix_leaf (by decide)
abbrev qA9:=d CI CI
abbrev qBA:=d qAE (g pD (g pD (g pD (a rEX qA9))))
abbrev qBB:=h (c Y4 pC4) (g h7 (c d6 Y5))
abbrev qBC:=L 21 (D 11 (B 5 Zn Zn) (B 6 Zn (m qBA qBA))) (D 11 qy6 (B 6 (d (c qA7 (a nI Cu)) (a GA (a Ze Ze))) (v qBB qBB)))
lemma qBD:Aug 1 3 27 0 36 15 0:=matrix_leaf (by decide)
abbrev Zo:=c qBD oK
abbrev qBE:=g oK Zo
lemma rEY:Aug 1 5 27 0 30 21 0:=matrix_leaf (by decide)
abbrev qBF:=a rEY (b nO Fx)
abbrev qBG:=n oK (b pz1 mO)
lemma rEZ:Aug 1 7 21 0 28 17 0:=matrix_leaf (by decide)
lemma cY:Aug 1 2 27 0 27 0 1:=matrix_leaf (by decide)
abbrev e5:=b dO RC
abbrev xF:=g cY e5
abbrev Zp:=g cY xF
abbrev Zq:=g cY Zp
abbrev qBH:=c cY cY
abbrev pE:=b Y0 aR
abbrev qBI:=l qBH pE
abbrev qBJ:=l (d Zq Zq) (d qBI (g cY Zq))
abbrev qBK:=d gA gA
abbrev Zr:=h qBK qBK
abbrev qBL:=o qo9 Zr
abbrev Zs:=m (k L1 (F 1 qBL qBL)) GC
abbrev qBM:=D 21 (B 12 (C 6 (c (a (j kX (b TS c1)) (c Zo Zo)) (c qBE qBE)) (E 6 (c qBF qBF) (m qBG qBG))) (B 6 (v (d (b (H 3 aH qjU) OM) (a rEZ (b QN SZ))) (v (h qbI pgK) (h (n dC ph7) (g lP (d Jn Jn))))) (m qBJ qBJ))) (D 11 (B 5 Zs Zs) (B 6 Zs (m GC GC)))
abbrev Zt:=C 84 (A 42 qBC qBC) (A 42 qBM qBM)
abbrev qBN:=L 336 (B 168 (F 8 qA5 qA5) Zt) (B 168 Zt Zt)
abbrev qBO:=A 1040 (D 592 (B 234 (A 152 (F 63 (B 36 qyI qyI) (B 36 (B 18 (C 7 (d (z rEL (f qyJ qyJ)) (a qyK qyK)) (d (x (f (f Gu Gu) (b Gu bB)) (k qyL qyL)) (a qyM qyM))) (F 9 qyX qyX)) (F 18 qy3 qy3))) (B 76 qy8 qy8)) (A 126 (F 63 (D 21 (B 21 (a (l (b (a qy9 qy9) (b w7 (a qzA qzA))) (l (g rEN (c qzE qzE)) (q Y7 (r Y7 Y7)))) qzH) qzK) (B 21 (a gD xB) (B 21 xB qzL))) Za) (F 63 Za Za))) (B 296 qAV qAV)) (F 520 qBN qBN)
lemma rJU:Aug 52 166 215 4306 0 0 0:=C 2153 qBO qBO
abbrev pF:=b pyC e5
abbrev Zu:=d pF pF
abbrev xG:=d pF Zu
abbrev Zv:=d xG xG
lemma rE0:Aug 1 2 53 1 52 0 0:=matrix_leaf (by decide)
abbrev qBP:=b (b Y0 bB) GD
abbrev qBQ:=l qBP qBP
abbrev qBR:=C 13 Zv (E 12 rE0 (C 6 qBQ qBQ))
abbrev qBS:=d pF (d Zv Zv)
abbrev qBT:=f (T 1 dM cV) BF
abbrev qBU:=x (g pAC (c N6 N6)) (x pwZ (D 2 qBT qBT))
abbrev pG:=d e5 e5
abbrev pH:=g cY pG
abbrev qBV:=d e5 (d pH pH)
abbrev qBW:=l (l pE pE) (d pE Zp)
abbrev xH:=d pG pG
abbrev xI:=d e5 pG
abbrev qBX:=g cY (g cY (g cY xI))
abbrev qBY:=F 9 (x qBU qBU) (h (C 9 qBV qBW) (d (g cY (d e5 xH)) (d pG (d e5 qBX))))
lemma qBZ:Aug 1 51 53 0 1020 33 0:=matrix_leaf (by decide)
abbrev qB0:=b BT Bp
lemma qB1:Aug 1 2 26 0 42 5 0:=matrix_leaf (by decide)
abbrev qB2:=b jB (b jA jA)
abbrev qB3:=f i7 m5
abbrev Zw:=g cY xH
abbrev xJ:=b nQ M5
abbrev Zx:=n xJ (k (f Bu tV) (f w9 w9))
lemma Zy:Aug 1 2 51 0 18 42 0:=matrix_leaf (by decide)
abbrev qB4:=n Zy Zx
abbrev qB5:=c Zy xJ
abbrev Zz:=b b6 s2
lemma qB6:Aug 1 5 8 0 20 4 0:=matrix_leaf (by decide)
abbrev ZA:=c gA gA
abbrev qB7:=B 18 (F 9 (l (l (d qB0 qB0) (n (b BC (c qB1 qB1)) (n qB2 (k (f aN jQ) s5)))) (d (n qB2 (k (f Bu (f i7 (g fV aY))) (f qB3 qB3))) (b (b j7 Zc) (b (h uP uP) Zc)))) (F 9 (d Zw (d pG qBV)) (d qBW (g cY (d xI xI))))) (B 18 qBZ (F 9 (l (l Zx qB4) (l (g Zy (c xJ xJ)) (n xJ Zx))) (C 6 (l (d qB5 qB5) qB4) (j (d (d (j aN Ly) (c Zz Zz)) (b j7 qy1)) (l (b (d d4 d4) (b OG c1)) (f (r w9 w9) (h (g n4 (a qB6 qB6)) (h ZA ZA))))))))
abbrev qB8:=B 66 (B 34 (d (B 13 qBR qBR) (a qBS qBS)) (B 17 qBY (B 17 qBZ qBY))) (B 33 qB7 qB7)
abbrev ZB:=d pF (d Zu Zu)
lemma rE1:Aug 1 5 27 0 0 0 5:=matrix_leaf (by decide)
lemma rE2:Aug 1 5 27 0 0 27 0:=matrix_leaf (by decide)
abbrev qB9:=C 5 pF (b (b (b J7 jD) B9) (a rE1 rE2))
abbrev qCA:=c Y4 pvN
lemma rE3:Aug 1 6 27 0 81 0 3:=matrix_leaf (by decide)
lemma qCB:Aug 1 4 27 0 12 24 0:=matrix_leaf (by decide)
abbrev ZC:=p Vh qjM
abbrev ZD:=j (b NV NV) (l e5 pE)
abbrev qCC:=m ZD ZD
abbrev qCD:=E 9 qCC (D 6 ZD qCC)
abbrev qCE:=a xG xG
abbrev qCF:=g xG (c qCE qCE)
abbrev qCG:=c qCF qCF
abbrev qCH:=d (C 40 (D 25 (a ZB ZB) (D 15 (B 5 qB9 qB9) (A 9 (j qCA qCA) (D 9 (a rE3 Ey) (E 9 qCB (D 9 qCB (A 6 (j iR ZC) (j ZC ZC)))))))) (E 30 (A 5 (B 5 BA (B 5 Bz pu2)) (B 5 M3 (l (k FT (B 2 pR0 (f kR kR))) (j OA (m CD qAN))))) (D 15 qCD qCD))) (g ZB (d qCG qCG))
abbrev qCI:=B 65 qCH qCH
lemma rE4:Aug 1 51 53 0 969 34 0:=matrix_leaf (by decide)
lemma qCJ:Aug 1 5 51 0 170 17 0:=matrix_leaf (by decide)
abbrev qCK:=b cV hD
abbrev ZE:=f qlI qCK
abbrev qCL:=q ZE ZE
abbrev qCM:=C 8 (a qCJ qCJ) (x qCL qCL)
lemma rE5:Aug 1 2 51 0 34 34 0:=matrix_leaf (by decide)
abbrev qCN:=z rE5 ZE
abbrev qCO:=q qCN qCN
lemma qCP:Aug 1 5 25 0 85 8 0:=matrix_leaf (by decide)
abbrev qCQ:=r kQ kQ
lemma qCR:Aug 1 6 15 0 30 10 0:=matrix_leaf (by decide)
lemma rE6:Aug 1 6 15 0 30 0 4:=matrix_leaf (by decide)
abbrev qCS:=g oX (a qCR rE6)
abbrev qCT:=E 1 oX QS
abbrev qCU:=d (r qCT qCT) qCS
lemma rE7:Aug 1 3 12 0 12 8 0:=matrix_leaf (by decide)
lemma qCV:Aug 1 3 14 0 18 8 0:=matrix_leaf (by decide)
abbrev ZF:=c qBD (b l3 dP)
abbrev qCW:=b (T 1 (a rE7 r6) (B 1 qCV qfS)) ZF
abbrev ZG:=t qCW qCW
lemma rE8:Aug 1 2 53 0 44 31 0:=matrix_leaf (by decide)
lemma qCX:Aug 1 2 7 0 6 1 1:=matrix_leaf (by decide)
abbrev qCY:=S 0 lV fI
lemma rE9:Aug 1 6 53 0 114 34 0:=matrix_leaf (by decide)
lemma rFA:Aug 1 2 53 0 34 36 0:=matrix_leaf (by decide)
abbrev ZH:=f jA f3
abbrev qCZ:=z rFA (f qCK ZH)
abbrev ZI:=q qCZ qCZ
lemma rFB:Aug 1 27 53 0 513 34 0:=matrix_leaf (by decide)
lemma e6:Aug 1 13 53 0 286 31 0:=matrix_leaf (by decide)
lemma rFC:Aug 1 6 53 0 132 31 0:=matrix_leaf (by decide)
abbrev qC0:=j qyP BD
lemma gE:Aug 1 7 53 0 154 31 0:=matrix_leaf (by decide)
abbrev ZJ:=p a8 (h hM hM)
abbrev qC1:=B 7 gE (A 7 (b ZJ ZJ) (A 7 ZJ (A 7 nR pRO)))
abbrev ZK:=B 13 e6 (B 13 e6 (B 13 e6 (C 7 (B 6 rFC (l qC0 qC0)) qC1)))
abbrev qC2:=d O1 (b m8 m8)
abbrev qC3:=h cT bS
lemma qC4:Aug 1 3 27 0 21 20 0:=matrix_leaf (by decide)
abbrev qC5:=n (a qC4 qC4) (j (c hG hG) GB)
abbrev qC6:=A 6 (B 6 qC2 (B 6 qC2 (j qyE (j iS qC3)))) (s qC5 qC5)
abbrev qC7:=B 7 gE qC1
abbrev qC8:=B 7 gE (B 7 gE qC7)
abbrev qC9:=C 7 qC6 qC8
abbrev qDA:=C 38 (C 13 ZK ZK) (C 19 qC9 qC9)
lemma pI:Aug 1 9 53 0 279 22 0:=matrix_leaf (by decide)
abbrev ZL:=a pI pI
abbrev ZM:=a eO iX
abbrev ZN:=a e6 e6
abbrev qDB:=a ZN ZN
abbrev qDC:=d (D 9 (a pI (a ZL ZL)) (w (a pI ZL) (w pI (w pI (b (A 9 (h mB psH) (F 9 i4 (E 9 bH Bi))) (b p58 (o i4 (W fL ZM)))))))) (a e6 (a qDB qDB))
abbrev qDD:=C 9 qDC qDC
abbrev ZO:=B 13 e6 (B 13 e6 (B 13 e6 ZK))
abbrev qDE:=d pu0 Nv
lemma qDF:Aug 1 6 27 0 42 20 0:=matrix_leaf (by decide)
abbrev ZP:=T 1 jL d8
abbrev qDG:=r ZP ZP
abbrev ZQ:=q ZP qDG
lemma ZR:Aug 1 3 53 0 93 22 0:=matrix_leaf (by decide)
lemma rFD:Aug 1 3 53 0 15 48 0:=matrix_leaf (by decide)
abbrev GH:=b jC dW
abbrev ZS:=n (a ZR ZR) (n ZR (m rFD (j qAI (j bB GH))))
abbrev qDH:=D 7 (D 9 (j (a qDE (d CI qA9)) (m qDF (m qDF ZQ))) (m (j qDE ZQ) ZS)) (E 7 gE (D 7 gE (B 7 gE qC8)))
abbrev qDI:=C 44 (C 13 ZO ZO) (C 22 qDH qDH)
abbrev qDJ:=B 13 (a e6 ZN) ZO
abbrev qDK:=a gE gE
abbrev qDL:=a qDK qDK
abbrev qDM:=D 7 (D 12 (m ZS ZS) qC6) (g qC7 (c qDL qDL))
abbrev qDN:=C 50 (C 13 qDJ qDJ) (C 25 qDM qDM)
abbrev qDO:=A 519 (B 260 (F 126 qB8 qB8) (F 130 qCI qCI)) (B 292 (B 36 (B 128 (G 29 (B 34 rE4 (F 18 (C 8 qCM qCM) (C 10 (x qCO qCO) (A 5 (x (d kQ (a qCP qCP)) (q qCQ qCQ)) (F 2 (d Rr qCS) qCU))))) (F 18 (C 7 (q ZG ZG) (C 5 ZG (E 4 (E 1 rE8 (f YV (f (T 0 aF (c qCX Cn)) qCY))) (B 4 rE9 ZI)))) (B 18 rFB (C 10 (x ZI ZI) (A 5 (F 2 (l qcW (n oX Rr)) qCU) (l (d (z e0 (f jE f3)) S2) (d vQ S2))))))) (F 64 qDA qDA)) (F 18 qDD qDD)) (B 152 (F 70 qDI qDI) (F 76 qDN qDN)))
abbrev qDP:=D 1031 qDO qDO
lemma rJV:Aug 53 156 206 4124 0 0 0:=C 2062 qDP qDP
lemma GI:Aug 1 6 27 0 66 16 0:=matrix_leaf (by decide)
abbrev qDQ:=a GI GI
abbrev qDR:=c (m GI (m GI (j kX D2))) (a qDQ qDQ)
abbrev ZT:=s qDR qDR
lemma GJ:Aug 1 2 27 0 20 17 0:=matrix_leaf (by decide)
lemma qDS:Aug 1 6 13 0 30 8 0:=matrix_leaf (by decide)
lemma qDT:Aug 1 5 27 0 45 18 0:=matrix_leaf (by decide)
lemma qDU:Aug 1 2 14 0 20 4 0:=matrix_leaf (by decide)
abbrev xK:=b dO (c qDU qDU)
lemma xL:Aug 1 12 27 0 132 16 0:=matrix_leaf (by decide)
lemma qDV:Aug 1 6 13 0 42 6 0:=matrix_leaf (by decide)
abbrev qDW:=c cI cI
abbrev GK:=d (d (j hP GH) xD) (b (a qDV qDV) (g cI qDW))
abbrev qDX:=m xL (m xL GK)
lemma rFE:Aug 1 6 27 0 72 15 0:=matrix_leaf (by decide)
abbrev qDY:=j Bu (j i7 (G 3 zA iI))
lemma GM:Aug 1 3 27 0 24 19 0:=matrix_leaf (by decide)
abbrev qDZ:=C 9 qDX (C 9 (a rFE (d ZF ZF)) (E 6 qDY (s qDY (s GM (m GM (j d4 Zg))))))
abbrev qD0:=B 12 qDZ qDZ
abbrev qD1:=f b6 cV
lemma ZU:Aug 1 2 49 0 28 35 0:=matrix_leaf (by decide)
abbrev GN:=b b6 b6
abbrev qD2:=g ZU (g ZU (b GN Zz))
lemma rFF:Aug 1 7 49 0 147 28 0:=matrix_leaf (by decide)
lemma rFG:Aug 1 7 49 0 147 0 4:=matrix_leaf (by decide)
abbrev qD3:=d (f GN kQ) (g ZU qD2)
abbrev ZV:=b (d hP hP) Q2
abbrev qD4:=d ZV ZV
abbrev ZW:=f jA d8
lemma qD5:Aug 1 4 27 0 76 8 0:=matrix_leaf (by decide)
lemma rFH:Aug 1 2 27 0 16 19 0:=matrix_leaf (by decide)
abbrev ZX:=b hD aX
abbrev ZY:=f cV d8
lemma qD6:Aug 1 5 27 0 95 8 0:=matrix_leaf (by decide)
lemma ZZ:Aug 1 2 99 0 54 72 0:=matrix_leaf (by decide)
abbrev Z0:=f qtI tV
abbrev qD7:=k (f (d GN GN) Z0) (f Z0 Z0)
abbrev Z1:=S 0 qD1 nQ
abbrev qD8:=j (d (k (b (g q6 dM) aN) (k sB FQ)) (b qn7 (b FJ bB))) (q Z1 (r Z1 Z1))
lemma qD9:Aug 1 4 99 0 288 27 0:=matrix_leaf (by decide)
abbrev qEA:=f aN i8
abbrev Z2:=k (f Lp (f eE sR)) (f qEA qEA)
abbrev qEB:=f (f (b Td Td) (f dM cV)) (b kQ jB)
abbrev Z3:=x Z2 (D 2 qEB qEB)
lemma rFI:Aug 1 12 27 0 72 21 0:=matrix_leaf (by decide)
abbrev qEC:=w rFI (C 6 (n xK (k NG Wz)) (l xE xE))
lemma xM:Aug 1 3 27 0 42 13 0:=matrix_leaf (by decide)
lemma Z4:Aug 1 9 27 0 108 15 0:=matrix_leaf (by decide)
lemma GO:Aug 1 12 27 0 156 14 0:=matrix_leaf (by decide)
abbrev Z5:=a GO GO
abbrev GP:=a GO Z5
lemma rFJ:Aug 1 13 27 0 117 18 0:=matrix_leaf (by decide)
lemma qED:Aug 1 6 27 0 90 12 0:=matrix_leaf (by decide)
lemma rFK:Aug 1 2 27 0 24 15 0:=matrix_leaf (by decide)
lemma rFL:Aug 1 6 13 0 0 13 0:=matrix_leaf (by decide)
lemma rFM:Aug 1 6 13 0 0 0 6:=matrix_leaf (by decide)
abbrev qEE:=q u9 Wz
lemma xN:Aug 1 6 27 0 78 14 0:=matrix_leaf (by decide)
abbrev qEF:=l (a xN (a xN xN)) (l (c xM (b (b Bl pMG) wQ)) (n xM (j hN (m wJ GH))))
abbrev qEG:=B 81 (A 48 (F 21 (C 6 ZT ZT) (C 15 ZT (B 6 (a (C 6 S0 (E 6 e0 (E 6 e0 (j qtJ (q f3 (r f3 f3)))))) (d Zp qBX)) (l (a (n GJ (n GJ (k NG p0I))) (b (a qDS qDS) qsB)) (n (g pC (c pC kB)) (m qDT (m qDT (n xK xE)))))))) (F 24 qD0 qD0)) (B 54 (B 18 (A 5 (q (d (d (f (b jY b6) qD1) qD2) (a rFF rFG)) (r qD3 qD3)) (F 2 (l qD4 (q (d ZW (a qD5 qD5)) (z rFH (q ZX (r ZW ZW))))) (q qD4 (q ZV (d ZY (a qD6 qD6)))))) (C 9 (C 6 (n ZZ qD7) (E 6 ZZ (E 6 ZZ qD8))) (l qD8 (d qD7 (a qD9 qD9))))) (B 27 (C 14 (C 7 (l Z2 Z2) Z3) (C 7 Z3 Z3)) (A 15 (v (d qEC (d (c xM (a xM xM)) (a Z4 Zw))) (l GP (m rFJ (l (a qED qED) (n rFK (j (a rFL rFM) qEE)))))) (v (l qEC qEF) (l GP qEF)))))
lemma Z6:Aug 1 24 27 0 264 16 0:=matrix_leaf (by decide)
abbrev qEH:=a (l GK GK) (a Z6 (a Z6 Z6))
abbrev qEI:=b (E 1 qAX cV) j8
abbrev qEJ:=r qEI qEI
lemma qEK:Aug 1 7 27 0 112 11 0:=matrix_leaf (by decide)
lemma Z7:Aug 1 13 27 0 156 15 0:=matrix_leaf (by decide)
abbrev qEL:=q (a GK (a xL (a xL xL))) (a (d qEJ (a qEK qEK)) (a Z7 (a Z7 Z7)))
lemma qEM:Aug 1 6 27 0 96 11 0:=matrix_leaf (by decide)
abbrev qEN:=X 0 0 0 Cq (V Cq)
lemma rFN:Aug 1 6 27 0 54 18 0:=matrix_leaf (by decide)
abbrev Z8:=a S1 xF
lemma kS:Aug 1 3 27 0 45 12 0:=matrix_leaf (by decide)
abbrev xO:=c kS (a kS kS)
abbrev qEO:=d Z8 xO
abbrev qEP:=a (C 6 (a qEM qEM) (j (j qEN qC3) qEE)) (d (a rFN (d xF xF)) qEO)
lemma rFO:Aug 1 2 27 0 22 16 0:=matrix_leaf (by decide)
abbrev qEQ:=f fY f3
lemma rFP:Aug 1 2 27 0 6 24 0:=matrix_leaf (by decide)
lemma rFQ:Aug 1 3 27 0 9 24 0:=matrix_leaf (by decide)
lemma rFR:Aug 1 3 14 0 6 12 0:=matrix_leaf (by decide)
abbrev qER:=b jC aY
abbrev qES:=n kS (j hN (m rFR qER))
lemma GQ:Aug 1 3 13 0 12 9 0:=matrix_leaf (by decide)
lemma rFS:Aug 1 3 7 1 12 0 0:=matrix_leaf (by decide)
abbrev qET:=f (g GQ (c GQ (a GQ d4))) (b (g rFS (c Rf Rf)) (a Cl nG))
abbrev qEU:=F 12 (C 7 qEP (m (q qEJ (z rFO (q (b jA aW) (r qEQ qEQ)))) (l (d (c kS (c rFP (b jL aW))) Z8) (l (a rFQ (b hG aR)) qES)))) (C 6 qEP (x (t qET qET) (m (b (d cV (b J2 Qh)) (d bW (b rE rE))) (l xO qES))))
abbrev Z9:=F 50 (C 10 (A 6 qEH qEH) (A 5 qEL qEL)) (F 25 qEU qEU)
abbrev paA:=B 72 Z9 Z9
lemma rFT:Aug 1 2 14 0 12 8 0:=matrix_leaf (by decide)
abbrev paB:=f (f (b bS i2) (b (g fV b5) i2)) (E 1 pC (f nL (E 1 rFT uW)))
abbrev paC:=b nM EC
abbrev qEV:=g d8 u5
abbrev qEW:=d e5 (d xH xH)
lemma qEX:Aug 1 18 27 0 270 12 0:=matrix_leaf (by decide)
abbrev GR:=b qEW (a qEX qEX)
abbrev xP:=a (C 5 (q paB paB) (l paB (k (f CC paC) (f qEV qEV)))) GR
abbrev qEY:=w xP xP
abbrev xQ:=B 18 xP qEY
abbrev GS:=b qzD cI
lemma qEZ:Aug 1 2 27 0 42 6 0:=matrix_leaf (by decide)
abbrev paD:=b GS (c qEZ qEZ)
lemma rFU:Aug 1 2 7 1 4 2 0:=matrix_leaf (by decide)
lemma rFV:Aug 1 3 3 1 2 0 1:=matrix_leaf (by decide)
lemma paE:Aug 1 9 27 0 144 11 0:=matrix_leaf (by decide)
abbrev GU:=a paE (a paE paE)
lemma qE0:Aug 1 9 54 0 225 29 0:=matrix_leaf (by decide)
lemma rFW:Aug 1 4 54 0 100 29 0:=matrix_leaf (by decide)
abbrev qE1:=b (t W5 W5) nW
lemma rFX:Aug 1 5 54 0 125 29 0:=matrix_leaf (by decide)
abbrev paF:=w GR xP
abbrev qE2:=w paF paF
abbrev qE3:=c Ev Gw
lemma qE4:Aug 1 4 27 0 64 11 0:=matrix_leaf (by decide)
abbrev qE5:=a qE4 qE4
abbrev qE6:=g qE3 (c qE5 qE5)
abbrev qE7:=r qE6 qE6
lemma qE8:Aug 1 25 27 0 275 16 0:=matrix_leaf (by decide)
abbrev qE9:=a qE8 qE8
lemma rFY:Aug 1 4 13 0 36 4 0:=matrix_leaf (by decide)
abbrev qFA:=E 1 gK dA
abbrev qFB:=c oG oG
abbrev paG:=b (B 1 rFY (b qFA A8)) qFB
abbrev qFC:=t paG paG
lemma qFD:Aug 1 13 27 0 143 16 0:=matrix_leaf (by decide)
abbrev qFE:=a qFD qFD
lemma qFF:Aug 1 7 27 0 77 16 0:=matrix_leaf (by decide)
abbrev qFG:=a qFF qFF
lemma qFH:Aug 1 15 27 0 165 16 0:=matrix_leaf (by decide)
abbrev qFI:=a qFH qFH
abbrev qFJ:=A 5 (h (q qE7 qE7) (a qE9 qE9)) (F 1 (d (q qFC qFC) (a qFE qFE)) (d (g paG (a qFG qFG)) (a qFI qFI)))
abbrev rFZ:=B 234 (F 99 (C 48 (D 27 xQ xQ) (D 21 xQ (w (C 9 (a (l (c paD paD) (n paD (f (f (f bQ (g rFU eS)) (b (b (X 2 1 0 (V rFV) d9) aT) bU)) (b i8 m2)))) (b GU GU)) (w qE0 (w qE0 (C 5 (B 4 rFW (k qE1 qE1)) (B 5 rFX (A 5 M2 (b (b IM iL) d5))))))) (w GR paF)))) (C 54 (D 18 xQ qE2) (D 27 xQ (B 18 xP (B 18 GR qEY))))) (B 144 (B 72 (C 9 qFJ qFJ) Z9) paA)
abbrev qFK:=b u1 uA
abbrev qFL:=f qFK qFK
abbrev xR:=k (f YP (f bG (E 1 i1 Ul))) qFL
lemma qFM:Aug 1 2 27 0 30 12 0:=matrix_leaf (by decide)
abbrev gF:=b (c qFM qFM) xK
abbrev xS:=c gF gF
abbrev paH:=g gF (d xS xS)
abbrev qFN:=d (d xR xS) paH
abbrev xT:=n f6 vI
abbrev qFO:=h xT (g f6 Sj)
abbrev qFP:=j (h Sv SK) qFO
lemma qFQ:Aug 1 3 27 0 57 8 0:=matrix_leaf (by decide)
abbrev qFR:=a qFQ qFQ
abbrev qFS:=c qFR qFR
abbrev qFT:=l (m qFP qFP) (n qFS (c (j pF9 GB) qFS))
abbrev qFU:=F 9 qFT qFT
abbrev paI:=o dO (h FP FP)
lemma qFV:Aug 1 14 18 0 162 0 5:=matrix_leaf (by decide)
lemma qFW:Aug 1 18 27 0 288 11 0:=matrix_leaf (by decide)
abbrev qFX:=b (h paI (a qFV qFV)) (a qFW qFW)
abbrev paJ:=f (E 1 qzY (f nL (E 1 pX3 oH))) qE3
abbrev qFY:=k O2 (f paC paC)
lemma qFZ:Aug 1 2 27 0 38 8 0:=matrix_leaf (by decide)
abbrev qF0:=f xC Ev
abbrev qF1:=E 4 (b xK (c qFZ qFZ)) (q qF0 qF0)
abbrev xU:=g gF xS
abbrev qF2:=a xU xU
abbrev qF3:=s (B 4 qF1 qF1) (c qFY qF2)
abbrev qF4:=F 31 (B 36 (l (d (l xR xR) paH) qFN) (F 18 qFU qFU)) (C 22 (w qFX (a (C 5 (q paJ paJ) (l paJ qFY)) qFX)) (C 11 qF3 qF3))
abbrev qF5:=B 76 qF4 qF4
abbrev GV:=d gF (d gF gF)
abbrev qF6:=a GV GV
abbrev xV:=c xU qF2
abbrev qF7:=g (a (A 6 pYR (A 6 CN (b pRN c1))) qF6) (c xV xV)
abbrev qF8:=d xR xU
abbrev paK:=C 6 qFN (l qF8 qF8)
abbrev qF9:=F 27 (C 6 qF7 qF7) (B 18 paK (w paK paK))
abbrev qGA:=n pC qyY
abbrev qGB:=j qGA qGA
lemma rF0:Aug 1 4 54 0 48 42 0:=matrix_leaf (by decide)
lemma rF1:Aug 1 4 27 0 24 21 0:=matrix_leaf (by decide)
abbrev qGC:=c d4 d4
abbrev qGD:=m rF1 (j qGC GB)
abbrev qGE:=d gF (d GV GV)
abbrev qGF:=c qF6 xV
abbrev paL:=c (a (C 9 (B 6 qGB qGB) (D 6 (m rF0 xR) (j qGD qGD))) (a qGE qGE)) (g paH (c qGF qGF))
abbrev paM:=f qzG (S 0 qzF bW)
abbrev paN:=t paM paM
abbrev qGG:=x (z paM paN) (q paN paN)
abbrev qGH:=a (B 7 qGG qGG) (g xU (d xV xV))
abbrev qGI:=B 169 (B 152 qF5 qF5) (B 91 (B 39 qF9 qF9) (F 49 (C 21 paL paL) (C 28 paL (D 14 qGH qGH))))
abbrev qGJ:=A 946 (D 435 (B 288 (C 162 qEG qEG) (B 144 paA paA)) rFZ) (L 473 qGI qGI)
lemma rJW:Aug 54 148 199 3986 0 0 0:=C 1993 qGJ qGJ
abbrev qGK:=g N0 (c p2I N0)
abbrev paO:=c aR aR
abbrev paP:=n pC Y3
abbrev qGL:=D 9 (a (j (h (g f6 vO) pXX) qFO) (b (g eT (a Zb qzM)) (h qGK qGK))) (D 6 (c (b qk7 paO) (g kS xO)) (D 6 pH (m paP paP)))
abbrev qGM:=D 12 qGL qGL
abbrev paQ:=p fD Xk
abbrev GW:=c aU aU
abbrev qGN:=W paQ GW
abbrev qGO:=b DW DW
lemma paR:Aug 1 5 27 0 55 16 0:=matrix_leaf (by decide)
abbrev qGP:=a paR (a paR paR)
abbrev qGQ:=b WN WN
abbrev qGR:=b qGQ (c fZ Rg)
abbrev qGS:=c qGR qGR
lemma qGT:Aug 1 10 14 0 100 4 0:=matrix_leaf (by decide)
abbrev xW:=b w7 (a qGT qGT)
lemma qGU:Aug 1 4 14 1 39 0 0:=matrix_leaf (by decide)
lemma paS:Aug 1 6 14 0 48 6 0:=matrix_leaf (by decide)
abbrev qGV:=m paS (j sQ qsS)
abbrev qGW:=D 5 (a (d (k (g wZ (g wZ hN)) (f qGN qGN)) (b (d qGO qGO) (a qCR Fo))) (g (c qGP qGP) (c qGS qGS))) (D 5 (a xW xW) (B 5 xW (B 5 xW (l (k FT (B 2 XV (B 1 qGU qGU))) (j (b pX8 pC5) qGV)))))
abbrev qGX:=C 14 (A 24 qGM qGM) (A 7 qGW qGW)
abbrev paT:=S 0 Gt bW
abbrev paU:=T 1 (S 0 eL bW) paT
abbrev qGY:=q paU (r paU paU)
abbrev qGZ:=m qGY qGY
lemma GX:Aug 1 5 7 0 25 2 0:=matrix_leaf (by decide)
abbrev qG0:=a GX GX
abbrev qG1:=a GX qG0
abbrev qG2:=h qG1 qG1
abbrev qG3:=a qG2 qG2
lemma paV:Aug 1 10 27 0 170 10 0:=matrix_leaf (by decide)
abbrev qG4:=a paV (a paV paV)
abbrev qG5:=d (D 6 qGZ qGZ) (b (b qy5 (h qG3 qG3)) (a qG4 qG4))
abbrev qG6:=B 12 qG5 qG5
lemma GY:Aug 1 38 54 0 1026 27 0:=matrix_leaf (by decide)
lemma rF2:Aug 1 2 38 0 30 23 0:=matrix_leaf (by decide)
abbrev qG7:=f oD (E 1 yH CS)
lemma qG8:Aug 1 8 38 0 184 15 0:=matrix_leaf (by decide)
abbrev qG9:=f (k d7 (f lU lU)) (b UY cN)
abbrev qHA:=f c7 iF
abbrev qHB:=r qHA qHA
lemma qHC:Aug 1 7 38 0 161 15 0:=matrix_leaf (by decide)
lemma rF3:Aug 1 6 38 0 102 21 0:=matrix_leaf (by decide)
abbrev qHD:=b (v hX (n bK eH)) (a sZ sZ)
lemma rF4:Aug 1 3 38 0 51 21 0:=matrix_leaf (by decide)
lemma rF5:Aug 1 4 38 0 68 21 0:=matrix_leaf (by decide)
abbrev xX:=S 0 bD a5
abbrev qHE:=b (t xX xX) p8
abbrev paW:=E 4 (s rF4 (b (b D5 aB) (b aG aL))) (B 4 rF5 (k qHE qHE))
lemma qHF:Aug 1 27 38 0 567 17 0:=matrix_leaf (by decide)
lemma rF6:Aug 1 3 19 0 9 16 0:=matrix_leaf (by decide)
abbrev GZ:=c gY bH
abbrev qHG:=b (j (h t7 gV) (m Hw (v jM zB))) (g rF6 (b (g qgQ GZ) (b J3 J3)))
lemma rF7:Aug 1 7 8 0 7 7 0:=matrix_leaf (by decide)
abbrev qHH:=B 7 rF7 (E 6 n4 (v t9 t9))
abbrev paX:=c dP tD
abbrev qHI:=d paX paX
abbrev qHJ:=a GY (a GY GY)
lemma qHK:Aug 1 14 18 0 144 0 6:=matrix_leaf (by decide)
lemma qHL:Aug 1 4 14 0 32 6 0:=matrix_leaf (by decide)
abbrev qHM:=o cA g2
abbrev paY:=k FT (B 2 qHL (f qHM qHM))
lemma rF8:Aug 1 5 18 0 45 9 0:=matrix_leaf (by decide)
lemma rF9:Aug 1 8 18 0 90 0 3:=matrix_leaf (by decide)
abbrev qHN:=c Sn pgQ
lemma rGA:Aug 1 7 18 0 63 9 0:=matrix_leaf (by decide)
abbrev qHO:=a rGA (a RT RT)
abbrev qHP:=a (w (h paI (a qHK qHK)) (C 5 (q paY paY) (l paY (j OA qGV)))) (h (g (c rF8 (a k8 k8)) (a rF9 (c qHN qHN))) (d qHO qHO))
lemma kT:Aug 1 9 54 0 261 25 0:=matrix_leaf (by decide)
abbrev qHQ:=a kT kT
abbrev qHR:=k (a m8 m8) (D 2 qHL (k t2 (f hR hR)))
lemma rGB:Aug 1 5 54 0 145 25 0:=matrix_leaf (by decide)
lemma rGC:Aug 1 3 27 0 51 10 0:=matrix_leaf (by decide)
lemma qHS:Aug 1 3 16 0 32 0 1:=matrix_leaf (by decide)
abbrev qHT:=p fO aV
abbrev qHU:=E 9 (a kT qHQ) (D 9 qHQ (w kT (w kT (w kT (w kT (E 5 (k qHR qHR) (B 5 rGB (k (c xE (c rGC (b (b OD YK) (a qHS qHS)))) (k (o t4 Po) (f qHT qHT))))))))))
lemma paZ:Aug 1 5 27 0 80 11 0:=matrix_leaf (by decide)
abbrev G0:=a paZ (a paZ paZ)
lemma xY:Aug 1 3 27 0 33 16 0:=matrix_leaf (by decide)
lemma rGD:Aug 1 19 27 0 229 15 0:=matrix_leaf (by decide)
abbrev qHV:=a J0 J0
abbrev qHW:=b (d (o fD EQ) (d lQ lQ)) (d aB qHV)
lemma pa0:Aug 1 9 27 0 153 10 0:=matrix_leaf (by decide)
abbrev qHX:=a pa0 pa0
abbrev pa1:=E 1 GJ Gz
abbrev qHY:=l qHX (q (E 1 GJ pa1) (r pa1 pa1))
abbrev qHZ:=m qHY qHY
abbrev qH0:=B 6 qHZ qHZ
lemma pa2:Aug 1 6 27 0 60 17 0:=matrix_leaf (by decide)
abbrev qH1:=m pa2 (m pa2 (j Pb D2))
lemma pa3:Aug 1 5 27 0 85 10 0:=matrix_leaf (by decide)
abbrev pa4:=a pa3 (a pa3 pa3)
abbrev qH2:=m pa2 qH1
abbrev qH3:=C 6 (c qH1 (c pa4 pa4)) (s qH2 qH2)
abbrev qH4:=w qH3 qH3
abbrev qH5:=D 65 (D 18 (A 9 qHP qHP) (D 9 qHU qHU)) (D 36 (B 24 (k (l GU (l G0 (n xY (c BD (b nL j8))))) (B 2 rGD (F 2 (h qyV (d W0 W0)) (r qHW qHW)))) (A 12 qH0 qH0)) (A 18 qH4 qH4))
lemma rGE:Aug 1 3 3 0 5 0 2:=matrix_leaf (by decide)
lemma G1:Aug 1 9 54 0 207 31 0:=matrix_leaf (by decide)
abbrev pa5:=h g9 prB
abbrev qH6:=k mV (T 2 cP (t b0 b0))
abbrev qH7:=t fV fV
abbrev qH8:=d aA uX
abbrev qH9:=w G1 (A 9 (o qq7 (b pa5 pa5)) (b (C 5 (q qH6 qH6) (A 5 Ch (E 4 fV (q qH7 qH7)))) qH8))
lemma pa6:Aug 1 11 27 0 110 17 0:=matrix_leaf (by decide)
abbrev qIA:=a pa6 pa6
abbrev qIB:=a qIA qIA
abbrev qIC:=a pa6 (a qIB qIB)
lemma qID:Aug 1 5 54 0 185 17 0:=matrix_leaf (by decide)
lemma pJ:Aug 1 10 27 0 120 15 0:=matrix_leaf (by decide)
abbrev pa7:=a pJ (a pJ pJ)
abbrev pa8:=a pa7 pa7
lemma rGF:Aug 1 5 7 0 15 4 0:=matrix_leaf (by decide)
abbrev G2:=a rGF c6
abbrev qIE:=c (z dR (t YU YU)) F9
abbrev qIF:=A 4 (h (g yN pHA) (h G2 G2)) (q qIE qIE)
abbrev qIG:=c (B 5 pJ (B 5 pJ qIF)) pa8
abbrev qIH:=a Jv sI
abbrev qII:=G 2 XD (L 1 hZ hZ)
lemma qIJ:Aug 1 2 13 0 14 6 0:=matrix_leaf (by decide)
abbrev qIK:=z (b (c qIJ qIJ) cI) (f jE oH)
abbrev qIL:=c kO (a kO kO)
abbrev pa9:=c xF qIL
lemma G3:Aug 1 5 27 0 60 15 0:=matrix_leaf (by decide)
abbrev qIM:=D 5 (a G3 (a G3 G3)) (b (b (O 5 bY qnW) O8) (a d5 d5))
abbrev qIN:=D 15 (D 9 (c qEO (c (g Gw pYT) (a xI xI))) (c (E 4 (A 4 (b (W hZ XD) (b qIH qIH)) (k qII qII)) (D 2 qIK qIK)) (g VV (c pa9 pa9)))) (D 10 (a qIF pa7) (D 5 qIM qIM))
lemma qIO:Aug 1 9 12 0 81 3 0:=matrix_leaf (by decide)
lemma rGG:Aug 1 10 12 0 60 0 5:=matrix_leaf (by decide)
lemma rGH:Aug 1 10 12 0 60 6 0:=matrix_leaf (by decide)
lemma rGI:Aug 1 3 10 0 9 7 0:=matrix_leaf (by decide)
abbrev pbA:=a rGI rV
abbrev qIP:=C 6 (a pa0 qHX) (j (v (c pbA pbA) (n pbA (b nC GW))) (d pV9 (g oE (g oE (c oE jG)))))
abbrev qIQ:=a GM GM
lemma rGJ:Aug 1 5 27 0 50 17 0:=matrix_leaf (by decide)
abbrev qIR:=w (B 6 (h (h (a qIO qIO) (a rGG rGH)) (h qqE (d Fo Fo))) qIP) (m qIP (l (d (c qIQ qIQ) (a rGJ pvB)) (m pJ (d (n h0 qz0) (g Gw B5)))))
abbrev qIS:=l GU (d (n xY (j pz2 Sg)) G0)
abbrev qIT:=m qIS qIS
abbrev qIU:=n xY (n xY (s xY BD))
abbrev qIV:=s qIU qIU
abbrev pbB:=a pH pH
abbrev qIW:=c (c paP pbB) (c G0 G0)
abbrev qIX:=B 33 (F 15 qIR qIR) (F 21 (B 6 qIT qIT) (D 6 (B 12 qDX (C 6 qIV qIV)) (s qIW qIW)))
abbrev qIY:=k (f pvG (b uB uA)) qFL
lemma qIZ:Aug 1 10 27 0 160 11 0:=matrix_leaf (by decide)
lemma qI0:Aug 1 6 27 0 108 9 0:=matrix_leaf (by decide)
abbrev qI1:=b (b d6 (a paS paS)) (a qI0 qI0)
abbrev pK:=f YV paT
abbrev qI2:=d (q pK (r pK pK)) qI1
lemma pbC:Aug 1 27 36 0 468 0 14:=matrix_leaf (by decide)
abbrev qI3:=a pbC (a pbC pbC)
lemma qI4:Aug 1 19 54 0 589 23 0:=matrix_leaf (by decide)
lemma qI5:Aug 1 10 54 0 310 23 0:=matrix_leaf (by decide)
abbrev qI6:=d CS (b D6 D6)
abbrev qI7:=k (h (h qmD qM) (h rE rE)) (F 1 qI6 qI6)
lemma pbD:Aug 1 39 54 0 1053 27 0:=matrix_leaf (by decide)
lemma qI8:Aug 1 6 18 0 72 6 0:=matrix_leaf (by decide)
lemma qI9:Aug 1 3 18 0 36 6 0:=matrix_leaf (by decide)
abbrev qJA:=f (r xX xX) D7
abbrev qJB:=l (a qI9 qI9) qJA
lemma qJC:Aug 1 7 18 0 84 6 0:=matrix_leaf (by decide)
abbrev qJD:=a qJC qJC
abbrev qJE:=h eX eX
abbrev qJF:=b (h y8 (d RY RY)) qJE
abbrev qJG:=a (F 6 (l (a qI8 qI8) qJB) (d (l (f p98 yM) qJA) qJD)) (d qJF qJF)
lemma qJH:Aug 1 4 54 0 156 15 0:=matrix_leaf (by decide)
lemma pbE:Aug 1 2 54 0 30 39 0:=matrix_leaf (by decide)
abbrev qJI:=f (f i8 DN) (f bB X6)
abbrev qJJ:=n pbE qJI
abbrev qJK:=n pbE qJJ
abbrev pbF:=l (a qJH qJH) qJK
lemma rGK:Aug 1 5 54 0 130 28 0:=matrix_leaf (by decide)
lemma rGL:Aug 1 2 54 0 52 28 0:=matrix_leaf (by decide)
abbrev qJL:=f i0 i0
abbrev qJM:=k qBH (k fY qJL)
lemma rGM:Aug 1 3 54 0 78 28 0:=matrix_leaf (by decide)
abbrev qJN:=b (j aH pEI) aA
abbrev qJO:=B 5 rGK (s (z rGL qJM) (s rGM (j aE qJN)))
abbrev qJP:=C 16 (A 9 qJG qJG) (C 10 (m pbF pbF) (C 5 qJO qJO))
abbrev qJQ:=b DW (c Tt (b qK b2))
lemma rGN:Aug 1 5 27 0 65 14 0:=matrix_leaf (by decide)
lemma rGO:Aug 1 5 7 1 24 0 0:=matrix_leaf (by decide)
abbrev qJR:=a rGO GX
abbrev qJS:=b f1 f1
abbrev pbG:=g wM qIL
abbrev qJT:=b (B 1 rGN (b (f cH qJR) qJS)) (g kO pbG)
abbrev qJU:=t qJT qJT
abbrev G4:=b p3B qbV
abbrev pbH:=o hS bG
abbrev qJV:=C 5 G4 (k (F 1 qeR (g i6 h9)) (r pbH pbH))
abbrev qJW:=b pd6 gP
abbrev qJX:=k (b a6 dU) (f cE cE)
lemma pbI:Aug 1 20 27 0 260 14 0:=matrix_leaf (by decide)
abbrev qJY:=a pbI (a pbI pbI)
abbrev qJZ:=C 15 (E 4 (D 2 qJK (f (g (f jR (t qqO Gt)) (b (a Xc (g SU Tm)) qJQ)) (c (b (f aM qgV) oG) (b qGQ qJQ)))) (q qJU qJU)) (a (A 10 (F 5 (d G4 G4) qJV) (F 5 qJV (C 5 G4 (E 5 qJW (E 4 (S 0 pf9 b3) (q qJX qJX)))))) (b qJY qJY))
lemma rGP:Aug 1 38 54 0 988 28 0:=matrix_leaf (by decide)
lemma qJ0:Aug 1 2 54 0 78 15 0:=matrix_leaf (by decide)
abbrev qJ1:=Y 14 1 0 (f jL d8) (U GS)
abbrev qJ2:=z pbE (f qJ1 qJ1)
abbrev pbJ:=k jQ Gy
abbrev qJ3:=d (l kB pbJ) (g GS (b l3 Gf))
abbrev qJ4:=a y7 qcF
lemma qJ5:Aug 1 7 9 0 45 0 2:=matrix_leaf (by decide)
abbrev qJ6:=a qJ5 qJ5
abbrev qJ7:=f qJ6 (h kR Ro)
abbrev qJ8:=q (b (p Dp Zr) p1N) (k MC (F 1 Fm Fm))
lemma rGQ:Aug 1 27 38 0 494 0 14:=matrix_leaf (by decide)
abbrev qJ9:=b (f iC (h fM Ba)) (b iC hC)
abbrev qKA:=q (d (D 2 ZY ZY) (b (b TX TX) (b cH mK))) (r qJ9 qJ9)
abbrev qKB:=B 12 (x (q (f qJ4 (b (p dY s4) p2M)) (f qJ7 qJ7)) (k qJ8 qJ8)) (B 12 rGQ (F 6 qKA qKA))
abbrev qKC:=d vO vO
lemma qKD:Aug 1 9 14 0 84 0 3:=matrix_leaf (by decide)
abbrev pbK:=g bH mB
abbrev G5:=o aV mB
abbrev qKE:=b (o (h cE lG) Qh) (g dR vJ)
lemma qKF:Aug 1 3 27 0 39 14 0:=matrix_leaf (by decide)
lemma pbL:Aug 1 5 27 0 70 13 0:=matrix_leaf (by decide)
abbrev pbM:=a pbL (a pbL pbL)
abbrev pbN:=d (n qKF (b Jc (c aL aL))) pbM
abbrev qKG:=m (r qKE qKE) pbN
abbrev qKH:=D 10 (c (w (b (h SM qKC) (a qKD qKD)) (b (h (E 9 gY Bi) pbK) (h pbK pbK))) (b (W pSY (c psY pGE)) (g G5 (c G5 G5)))) (B 5 qKG qKG)
abbrev qKI:=F 19 qKH qKH
abbrev rGR:=B 264 (F 126 (D 63 (D 18 (c (D 9 (w (l xS (n gF (f (k nK (k dW (z qCX Cp))) (f bB (b (b (a rC rGE) aT) aY))))) qH9) (w G1 (w G1 (w G1 qH9)))) (b qIC qIC)) qE2) (D 48 (E 10 (a (d (l (f ZH ZH) (f (k hP (k bU (k aG MW))) (f bB ps6))) (a qID qID)) (b pa8 pa8)) (A 5 qIG qIG)) (A 24 qIN qIN))) (F 63 qIX qIX)) (B 249 (F 6 (a (l (d (l qIY qIY) (b (a qIZ qIZ) xW)) (l qI1 qI2)) (h qI3 qI3)) (a (C 6 (a qI4 qI4) (C 6 (a qI5 qI5) (j qI7 qI7))) (a pbD (a pbD pbD)))) (F 133 (B 48 (B 34 qJP qJP) (B 24 qJZ qJZ)) (B 76 (B 38 (B 19 rGP (C 9 (x (l qJI (n (c qJ0 qJ0) qJJ)) (q qJ2 qJ2)) (C 6 pbF (j qJ3 qJ3)))) (F 19 qKB qKB)) (F 38 qKI qKI))))
abbrev rGS:=A 492 (B 202 (B 105 (F 62 qGX qGX) (F 57 (C 24 qG6 qG6) (a (B 57 GY (F 21 (B 27 (C 7 (d (z rF2 (f qG7 qG7)) (a qG8 qG8)) (d (x qG9 (k qHB qHB)) (a qHC qHC))) (C 14 (C 7 (B 6 rF3 (j qHD qHD)) paW) (C 7 paW paW))) (B 21 (a qHF qHF) (C 15 (l qHG qHG) (b (h (E 15 n6 (H 14 qgU (F 7 qHH qHH))) qHI) (h (g (a DM DM) (g dP paX)) qHI)))))) (a qHJ qHJ)))) (F 101 qH5 qH5)) rGR
lemma qKJ:Aug 1 3 38 0 38 0 2:=matrix_leaf (by decide)
lemma qKK:Aug 1 7 38 0 114 0 4:=matrix_leaf (by decide)
lemma qKL:Aug 1 14 38 0 190 0 9:=matrix_leaf (by decide)
lemma qKM:Aug 1 27 38 0 418 0 16:=matrix_leaf (by decide)
lemma rGT:Aug 1 3 38 0 15 33 0:=matrix_leaf (by decide)
lemma rGU:Aug 1 3 19 0 0 0 3:=matrix_leaf (by decide)
lemma rGV:Aug 1 3 19 0 0 19 0:=matrix_leaf (by decide)
abbrev qKN:=b (b d7 aB) (a rGU rGV)
abbrev qKO:=a rGT qKN
abbrev qKP:=S 0 dX hA
abbrev qKQ:=b (T 0 qKP (b AE AE)) (S 0 qKP Uy)
abbrev qKR:=n qKN (c qG9 qKQ)
lemma rGW:Aug 1 4 38 0 108 11 0:=matrix_leaf (by decide)
lemma qKS:Aug 1 4 19 0 57 0 1:=matrix_leaf (by decide)
lemma rGX:Aug 1 9 27 0 100 16 0:=matrix_leaf (by decide)
lemma pbO:Aug 1 9 27 0 126 13 0:=matrix_leaf (by decide)
lemma rGY:Aug 1 7 7 0 7 0 6:=matrix_leaf (by decide)
abbrev qKT:=a Aj Aj
abbrev qKU:=u gT (X 15 0 0 gU (V gU))
abbrev xZ:=a Cs aU
abbrev qKV:=H 1 qKU (Z 3 1 0 (U (V (U (W fE xZ)))) (V (U qKU)))
abbrev qKW:=r qKV qKV
abbrev qKX:=E 1 qd4 qd5
lemma pbP:Aug 1 5 14 0 25 9 0:=matrix_leaf (by decide)
abbrev qKY:=a pbP (a pbP pbP)
abbrev qKZ:=d qKY qKY
abbrev qK0:=C 7 (A 4 (d (k (a pWQ (c KB KB)) (p (F 1 r3 r3) (u FR FR))) (b (p DT (a rGY (a rG rG))) (a Aj (a qKT qKT)))) (F 2 qKW qKW)) (A 5 (F 2 (g oQ (g oQ (g oQ (a qaW qA8)))) (g (B 1 qKX qKX) (c Ug Ug))) (a (C 5 (g qJW (b Jr nP)) (q (f (z pIN (k bZ pL5)) pbH) (r Is Is))) (h qKZ qKZ)))
abbrev qK1:=F 26 (B 15 (h (d (d (d (a qKJ qKJ) zJ) (a qKK qKK)) (a qKL qKL)) (a qKM qKM)) (F 7 (C 5 (l (c qKO qKO) qKR) (q qKR (z qKQ (B 2 rGW (k (a qKS qKS) (b (z WG (D 2 WG (T 2 a6 AC))) qHV)))))) (v (l (B 1 rGX (b (h (h PA qiR) eX) qJE)) pbN) (l (a pbO (a pbO pbO)) pbN)))) (F 13 qK0 qK0)
lemma qK2:Aug 1 12 13 0 78 0 6:=matrix_leaf (by decide)
abbrev qK3:=c ql3 (a WL WL)
abbrev qK4:=w GO (A 6 (a (v qlO (d dI l6)) (a qK2 qK2)) (v qK3 qK3))
abbrev pbQ:=w (a Z5 Z5) qK4
lemma rGZ:Aug 1 6 14 0 36 8 0:=matrix_leaf (by decide)
abbrev qK5:=b qq0 c1
abbrev qK6:=m xN (j (c hN hN) (m rGZ qK5))
abbrev x0:=m xN qK6
abbrev qK7:=l x0 x0
abbrev G6:=c pbM pbM
abbrev qK8:=c x0 G6
abbrev qK9:=D 6 pbQ (s qK8 qK8)
abbrev pbR:=s x0 x0
abbrev qLA:=C 6 (c qK6 G6) pbR
abbrev qLB:=F 21 (w qLA qLA) (D 9 (D 6 pbR pbR) (a qK4 (d G6 G6)))
abbrev qLC:=F 78 (C 30 (D 15 (A 9 pbQ pbQ) (m (A 6 qK7 qK7) (a qI2 (b GP GP)))) (A 15 qK9 qK9)) (F 39 qLB qLB)
abbrev pbS:=A 141 qLC qLC
abbrev qLD:=v (h Y1 Y1) (d (b xT MC) (b eX eX))
lemma qLE:Aug 1 3 54 0 84 26 0:=matrix_leaf (by decide)
abbrev qLF:=a qLE qLE
abbrev qLG:=b (j bB qER) GD
lemma qLH:Aug 1 9 54 0 252 26 0:=matrix_leaf (by decide)
lemma qLI:Aug 1 14 18 0 72 0 10:=matrix_leaf (by decide)
lemma qLJ:Aug 1 18 27 0 198 16 0:=matrix_leaf (by decide)
abbrev x1:=b (h paI (a qLI qLI)) (a qLJ qLJ)
lemma qLK:Aug 1 20 27 0 180 18 0:=matrix_leaf (by decide)
abbrev qLL:=d s2 s2
lemma qLM:Aug 1 10 13 0 80 5 0:=matrix_leaf (by decide)
abbrev qLN:=d cB lD
abbrev qLO:=F 2 qLN (r qC qC)
abbrev qLP:=c NI pA5
abbrev qLQ:=c Ae (a Ae pt6)
lemma qLR:Aug 1 6 10 0 20 0 4:=matrix_leaf (by decide)
abbrev qLS:=p VR (b (c p7 s8) (Y 4 0 0 (U (V tL)) (U m0)))
abbrev qLT:=F 2 (a qLR (a qLR qLN)) (t qLS qLS)
lemma qLU:Aug 1 5 54 0 140 26 0:=matrix_leaf (by decide)
lemma qLV:Aug 1 10 54 0 280 26 0:=matrix_leaf (by decide)
lemma qLW:Aug 1 10 14 0 40 10 0:=matrix_leaf (by decide)
lemma qLX:Aug 1 10 27 0 110 16 0:=matrix_leaf (by decide)
abbrev qLY:=b (b w7 (a qLW qLW)) (a qLX qLX)
abbrev qLZ:=F 15 (a (l (j qLD qLD) (d (l qLF (d qLG qLF)) (a qLH qLH))) (d x1 x1)) (C 5 (A 5 (B 5 qLK (B 5 qLK (F 4 (h (d vN (d qLL qLL)) (a qLM qLM)) (F 2 qLO qLO)))) (F 4 (r (b qLP qLP) (c (b (B 1 Ae (b peG jS)) gW) (b qLQ qLQ))) (F 2 qLT qLT))) (a (d (d (l qJM qLG) (a qLU qLU)) (a qLV qLV)) (d qLY qLY)))
abbrev pbT:=t pK pK
lemma qL0:Aug 1 2 27 0 36 9 0:=matrix_leaf (by decide)
lemma qL1:Aug 1 4 27 0 84 6 0:=matrix_leaf (by decide)
abbrev qL2:=a (d Y3 (a qL1 qL1)) (g (a S1 p0J) pa9)
abbrev pbU:=a X9 X9
abbrev qL3:=c pbU pbU
abbrev qL4:=g Vz VA
abbrev qL5:=l (s qL2 qL2) (m (d Z8 (g kS (d xO xO))) (f (g (b (L 1 paQ paQ) (g t0 (c t0 O6))) (a GF (a Zk Zk))) (g (c (b (O 1 Up VR) RH) (b qL3 qL3)) (o (u qL4 qL4) (u Wm zG)))))
abbrev pbV:=A 9 qL5 qL5
abbrev qL6:=B 393 (B 282 (A 41 qK1 qK1) pbS) (B 282 (A 63 (B 24 qLZ qLZ) (F 36 (C 18 (w x1 (w x1 (a (C 5 (q pbT pbT) (l pbT (n (b xK (c qL0 qL0)) (Y 36 2 1 (f Ev Gz) (U pK))))) x1))) pbV) (C 18 pbV pbV))) pbS)
lemma qL7:Aug 1 18 27 0 306 10 0:=matrix_leaf (by decide)
lemma rG0:Aug 1 2 54 0 47 31 0:=matrix_leaf (by decide)
lemma qL8:Aug 1 8 27 0 136 10 0:=matrix_leaf (by decide)
abbrev pbW:=T 1 O1 paT
abbrev qL9:=r pbW pbW
lemma pL:Aug 1 37 54 0 999 27 0:=matrix_leaf (by decide)
abbrev qMA:=v (a An An) xT
abbrev qMB:=a (v (v qMA qMA) (d qJB qJD)) (d (g e0 (g e0 Ey)) (d S3 S3))
lemma rG1:Aug 1 19 54 0 513 27 0:=matrix_leaf (by decide)
lemma qMC:Aug 1 2 54 0 54 27 0:=matrix_leaf (by decide)
lemma qMD:Aug 1 2 54 1 53 0 0:=matrix_leaf (by decide)
abbrev pbX:=z qMC (t qMD qMD)
lemma rG2:Aug 1 3 27 0 12 23 0:=matrix_leaf (by decide)
abbrev pbY:=s pbX (b (s qKF (b pPO aL)) (a rG2 xD))
abbrev qME:=B 37 pL (B 37 pL (C 19 (A 9 qMB qMB) (B 19 rG1 (C 10 (C 5 (D 2 pbX pbX) pbY) (C 5 pbY pbY)))))
abbrev qMF:=B 37 pL qME
abbrev G7:=a pL pL
abbrev qMG:=a pL G7
abbrev qMH:=B 37 (B 37 (C 5 (b qEW (a qL7 qL7)) (C 5 (g rG0 (b xH (a qL8 qL8))) (l qL9 (q pbW qL9)))) qMF) (B 37 qMG qMF)
abbrev qMI:=a G7 G7
lemma rG3:Aug 1 20 54 0 280 40 0:=matrix_leaf (by decide)
lemma rG4:Aug 1 10 13 0 40 9 0:=matrix_leaf (by decide)
abbrev qMJ:=p rC (T 0 m9 m9)
abbrev qMK:=X 10 0 0 (V lH) IW
abbrev qML:=g CS (h qMK qMK)
abbrev qMM:=F 2 SJ (F 2 xZ Ci)
lemma rG5:Aug 1 3 27 0 30 17 0:=matrix_leaf (by decide)
abbrev pbZ:=n rG5 (j qmW Sg)
lemma pb0:Aug 1 10 27 0 70 20 0:=matrix_leaf (by decide)
abbrev qMN:=B 5 pb0 (B 5 pb0 (B 5 pb0 (l qDG ZQ)))
abbrev qMO:=C 5 qMN qMN
lemma pb1:Aug 1 5 27 0 35 20 0:=matrix_leaf (by decide)
abbrev qMP:=a pb1 pb1
abbrev qMQ:=D 5 (a qMP qMP) (B 5 pb1 (a (l (f mS d8) pbJ) (b B9 d5)))
abbrev qMR:=D 5 qMQ qMQ
abbrev qMS:=C 10 qMR qMR
abbrev qMT:=j (a eO (a eO ZM)) (m (a FW FW) (h IG pV))
abbrev pb2:=T 1 cU lS
abbrev qMU:=r pb2 pb2
lemma pb3:Aug 1 5 19 0 70 5 0:=matrix_leaf (by decide)
abbrev qMV:=a pb3 pb3
abbrev qMW:=c pb3 (a qMV qMV)
abbrev qMX:=h uQ uQ
abbrev qMY:=b ptR dD
abbrev qMZ:=t qMY qMY
abbrev qM0:=B 7 (h qMX p6Z) (x (j ZM (m FW (v Bo vC))) (q qMZ qMZ))
abbrev qM1:=F 14 (D 5 (s qMT qMT) (a (l qMU (q pb2 qMU)) (d qMW qMW))) (B 7 qM0 qM0)
abbrev qM2:=D 25 qM1 qM1
abbrev qM3:=F 222 (D 79 qMH qMH) (D 185 (B 37 (a qMI qMI) (B 37 qMG (B 37 G7 qME))) (D 100 (B 40 (B 20 (B 25 rG3 (A 12 (F 5 (F 5 (h (m Pg (q lS (r lS lS))) yZ) (B 5 rG4 (h (E 5 c2 LG) lX))) (F 2 (d (z DN (f qMJ qMJ)) (b G2 G2)) (F 1 qML qML))) (C 6 (A 4 (q (g GQ qGC) (k (h xZ xZ) (h (B 2 q9 (z qE AC)) qW))) (F 2 qMM qMM)) (l pbZ pbZ)))) (A 10 qMO qMO)) (A 20 qMS qMS)) (A 50 qM2 qM2)))
lemma pb4:Aug 1 11 27 0 99 18 0:=matrix_leaf (by decide)
lemma rG6:Aug 1 9 27 0 45 22 0:=matrix_leaf (by decide)
abbrev qM4:=c Tt hT
abbrev qM5:=n (c AW (a AW AW)) (H 3 a3 Yp)
abbrev qM6:=n hT (G 3 xZ hK)
lemma rG7:Aug 1 4 27 0 32 19 0:=matrix_leaf (by decide)
abbrev qM7:=b (f (c b2 p3Q) (O 1 dX hR)) (b eG (h g3 g3))
abbrev qM8:=A 9 (w (d (d pbG pbG) (a pb4 (a pb4 pb4))) (d (w rG6 (A 6 (v (d qM4 qM4) qM5) (v qM6 qM6))) (d pbB pbB))) (m (l (l (a rG7 (c ZX ZX)) (m G3 (n GS pbJ))) (d pbZ pa4)) (l (a Zw (a Z4 Z4)) (q (b (f v3 (c kR i3)) (a T9 T9)) (t qM7 qM7))))
lemma rG8:Aug 1 39 54 0 819 33 0:=matrix_leaf (by decide)
lemma qM9:Aug 1 5 54 0 135 27 0:=matrix_leaf (by decide)
lemma qNA:Aug 1 10 54 0 270 27 0:=matrix_leaf (by decide)
abbrev qNB:=a qNA qNA
abbrev qNC:=d qBI pH
abbrev pb5:=C 6 (d (d (n qMC (b pE GD)) (a qM9 qM9)) qNB) (C 6 qNB (j qNC qNC))
abbrev qND:=F 27 (C 18 qM8 qM8) (B 18 (w rG8 pb5) (w pb5 pb5))
abbrev qNE:=B 282 (A 63 qND qND) pbS
lemma rJX:Aug 54 149 200 4013 0 0 0:=H 3090 rGS (C 1576 (D 757 qL6 qL6) (D 816 (A 380 qM3 qM3) (B 408 qNE qNE)))
lemma rG9:Aug 1 4 23 0 0 23 0:=matrix_leaf (by decide)
lemma rHA:Aug 1 4 23 0 0 0 4:=matrix_leaf (by decide)
lemma qNF:Aug 1 2 23 1 22 0 0:=matrix_leaf (by decide)
abbrev qNG:=t qNF qNF
lemma qNH:Aug 1 2 46 0 46 0 1:=matrix_leaf (by decide)
abbrev qNI:=g EI (g EI f7)
abbrev qNJ:=g EI p30
lemma rHB:Aug 1 9 12 0 0 0 9:=matrix_leaf (by decide)
lemma rHC:Aug 1 9 12 0 0 12 0:=matrix_leaf (by decide)
abbrev qNK:=l (d qNJ qNJ) (b (h (l c7 wL) CA) (a rHB rHC))
abbrev qNL:=C 6 (d (r (A 4 (a rG9 rHA) (q qNG qNG)) (g SO (g pZO (c qNH qNH)))) (b qNI qNI)) (j qNK qNK)
abbrev qNM:=o QQ (h aQ (g bN (g bN (g bN (g bN (g bN l1))))))
lemma rHD:Aug 1 8 12 0 0 12 0:=matrix_leaf (by decide)
lemma rHE:Aug 1 8 12 0 0 0 8:=matrix_leaf (by decide)
abbrev qNN:=v (a rHD rHE) (l AQ (l dM vR))
abbrev qNO:=C 6 (b qNM qNM) (j qNN qNN)
abbrev qNP:=o bA jD
lemma rHF:Aug 1 10 17 0 0 17 0:=matrix_leaf (by decide)
lemma rHG:Aug 1 10 17 0 0 0 10:=matrix_leaf (by decide)
abbrev pM:=T 1 a2 FB
lemma G8:Aug 1 2 17 0 17 0 1:=matrix_leaf (by decide)
abbrev G9:=c G8 G8
abbrev pb6:=b pM G9
abbrev pb7:=q pb6 (r pb6 pb6)
lemma pb8:Aug 1 6 17 0 0 17 0:=matrix_leaf (by decide)
lemma rHH:Aug 1 6 17 0 0 0 6:=matrix_leaf (by decide)
abbrev qNQ:=a pb8 rHH
abbrev qNR:=d pb7 (b (b (h Ff iC) CA) qNQ)
abbrev pb9:=A 23 (F 12 qNL (F 6 qNO qNO)) (F 12 qNL (F 6 (C 6 (b (h (d tJ Kc) (h qNP qNP)) (a rHF rHG)) (l pb7 pb7)) (l qNR qNR)))
abbrev qNS:=a YJ YJ
abbrev qNT:=a uA uA
abbrev qNU:=f qNT (p Yw tB)
abbrev qNV:=f (b (c kJ fI) hE) (f hE (c iF b3))
lemma rHI:Aug 1 2 33 0 8 29 0:=matrix_leaf (by decide)
lemma rHJ:Aug 1 2 16 0 8 12 0:=matrix_leaf (by decide)
lemma pcA:Aug 1 3 17 0 34 0 1:=matrix_leaf (by decide)
abbrev qNW:=a pcA pcA
abbrev qNX:=g rHI (b (g rHJ kH) qNW)
lemma rHK:Aug 1 2 34 0 34 0 1:=matrix_leaf (by decide)
lemma rHL:Aug 1 2 34 0 34 17 0:=matrix_leaf (by decide)
lemma qNY:Aug 1 2 8 0 16 0 0:=matrix_leaf (by decide)
abbrev qNZ:=b (c qNY qNY) g9
lemma qN0:Aug 1 2 17 0 26 4 0:=matrix_leaf (by decide)
abbrev Ha:=b qNZ (c qN0 qN0)
lemma rHM:Aug 1 2 34 0 0 34 0:=matrix_leaf (by decide)
abbrev qN1:=c (A 4 (f qNS qNU) (D 2 qNV qNV)) (b (c qNX qNX) (c (c (c rHK rHL) Ha) (g rHM e4)))
lemma rHN:Aug 1 2 134 0 66 101 0:=matrix_leaf (by decide)
abbrev pcB:=b Ul d7
abbrev qN2:=f aL pcB
abbrev kU:=f bJ (p b9 aC)
abbrev pN:=b cJ pUY
abbrev gG:=f aC UY
lemma qN3:Aug 1 4 134 0 404 33 0:=matrix_leaf (by decide)
abbrev qN4:=f (c hE hE) (c (f g2 (g gR aM)) q1)
lemma rHO:Aug 1 4 67 0 16 63 0:=matrix_leaf (by decide)
abbrev qN5:=b FU bR
abbrev qN6:=j iN Ft
abbrev qN7:=j (k (f pAJ qNU) (f qN4 qN4)) (m rHO (j (c qN5 qN5) (b qN6 (c f9 f9))))
abbrev x2:=f bJ (b fD bQ)
abbrev pcC:=f x2 x2
abbrev qN8:=b Fs Fs
abbrev qN9:=b (b (b eP eP) e2) qN8
abbrev gH:=b UV (b dV quY)
abbrev qOA:=d gH (d gH gH)
lemma qOB:Aug 1 6 34 0 42 27 0:=matrix_leaf (by decide)
lemma Hb:Aug 1 6 33 0 36 27 0:=matrix_leaf (by decide)
abbrev x3:=b kH Wb
abbrev qOC:=r pM pM
abbrev qOD:=k bJ (k aG yW)
lemma qOE:Aug 1 6 17 0 18 14 0:=matrix_leaf (by decide)
lemma pcD:Aug 1 8 33 0 165 0 3:=matrix_leaf (by decide)
abbrev qOF:=b fX aQ
abbrev pcE:=b (j (c bJ bJ) Ft) (c qOF qOF)
abbrev Hc:=a I7 iO
abbrev qOG:=b (c Wl Zh) (b Hc Hc)
abbrev qOH:=j (a pcD (a pcD pcD)) (d pcE (b qOG qOG))
abbrev Hd:=D 6 (D 6 (a (d (k (f cK gG) pcC) qN9) (b qOA (a qOB qOB))) (j (m Hb (m Hb (l x3 (k (b qqA C5) qOC)))) (a (d (f qOD x2) qN8) (b (b (h g8 aJ) (a ON ON)) (a qOE qOE))))) (m qOH qOH)
abbrev qOI:=C 15 Hd Hd
lemma qOJ:Aug 1 4 22 0 0 0 4:=matrix_leaf (by decide)
lemma qOK:Aug 1 9 22 0 44 0 7:=matrix_leaf (by decide)
lemma qOL:Aug 1 17 22 0 66 0 14:=matrix_leaf (by decide)
lemma qOM:Aug 1 22 34 0 132 28 0:=matrix_leaf (by decide)
lemma qON:Aug 1 22 67 0 286 54 0:=matrix_leaf (by decide)
lemma rHP:Aug 1 4 67 0 24 61 0:=matrix_leaf (by decide)
abbrev pcF:=b cJ bR
abbrev qOO:=m rHP (j (c pcF pcF) (b qN6 (c h3 h3)))
abbrev qOP:=f E4 kU
abbrev qOQ:=k qOP pcC
lemma qOR:Aug 1 6 67 0 84 53 0:=matrix_leaf (by decide)
abbrev He:=T 1 a6 qF
abbrev Hf:=f h2 He
abbrev pcG:=f x3 (b Hf (b h2 lQ))
abbrev qOS:=h vX vX
abbrev qOT:=b qOS qOS
abbrev pcH:=Z 8 0 0 (V (U uK)) (U (V (U uK)))
abbrev qOU:=b XE XE
abbrev qOV:=f (b qOU qOU) (f Cy (o Yw sL))
abbrev pcI:=b pcH pcH
abbrev qOW:=d pcI pcI
abbrev qOX:=W Us (u Hc Hc)
abbrev pcJ:=F 2 qOW (F 1 qOX qOX)
abbrev qOY:=A 4 (q (b (a qOT qOT) (b (c Cy Cy) (h pcH vY))) (t qOV qOV)) (k pcJ pcJ)
abbrev qOZ:=b oI aB
abbrev Hg:=f (k pcF (f qOZ qOZ)) (b (f aL gG) VI)
lemma rHQ:Aug 1 6 134 0 198 101 0:=matrix_leaf (by decide)
abbrev qO0:=b (b aC nV) e2
abbrev qO1:=d (k qOP (f kU kU)) (b pN qO0)
lemma pcK:Aug 1 12 67 0 132 56 0:=matrix_leaf (by decide)
abbrev qO2:=a pcK (a pcK pcK)
abbrev qO3:=a (C 6 (E 6 Hg (s Hg Hg)) (B 6 rHQ (j qO1 qO1))) (b qO2 qO2)
abbrev pcL:=f a2 He
abbrev pcM:=b h2 c7
abbrev Hh:=b pcL pcM
abbrev pcN:=b v1 d7
abbrev qO4:=f pcN pcN
lemma rHR:Aug 1 2 18 0 12 12 0:=matrix_leaf (by decide)
lemma rHS:Aug 1 2 16 0 12 10 0:=matrix_leaf (by decide)
abbrev qO5:=b (b Gf (c rHR (b aF qh8))) (b (g rHS (T 0 fI fI)) (b bH bH))
abbrev qO6:=d (l (f (f v2 pcL) Hh) (k (f cK kU) qO4)) (d qO5 qO5)
abbrev qO7:=B 5 qO6 qO6
lemma rHT:Aug 1 12 16 0 0 16 0:=matrix_leaf (by decide)
lemma rHU:Aug 1 12 16 0 0 0 12:=matrix_leaf (by decide)
lemma rHV:Aug 1 4 12 0 0 12 0:=matrix_leaf (by decide)
lemma rHW:Aug 1 4 12 0 0 0 4:=matrix_leaf (by decide)
abbrev qO8:=j (a rHT rHU) (v (h EX EX) (l (a rHV rHW) p2X))
abbrev Hi:=h tB tB
abbrev qO9:=b Hi Hi
abbrev pcO:=u pGJ m0
abbrev qPA:=b pcO pcO
abbrev qPB:=o aF qEN
abbrev qPC:=b qPB qPB
abbrev qPD:=a UP UP
abbrev qPE:=n sP (m Os (b eC eA))
abbrev qPF:=h GW GW
abbrev qPG:=j (c (b (h (a eH Am) tB) Hi) (a qPC qPC)) (j (u qPD qPD) (a (h (n sP qPE) (a FY (a FY FY))) (h qPF qPF)))
abbrev qPH:=C 21 (B 10 qO7 qO7) (A 12 (m (m qO8 qO8) (j (d qO9 qO9) (v (d qPA qPA) (l pAG (b (n g4 pwH) (u bI bI)))))) (D 6 qPG qPG))
abbrev qPI:=T 1 a2 (b bD a5)
abbrev qPJ:=b qPI G9
abbrev qPK:=k (f cK x2) qO4
lemma rHX:Aug 1 5 17 0 0 0 5:=matrix_leaf (by decide)
lemma rHY:Aug 1 5 17 0 0 17 0:=matrix_leaf (by decide)
lemma rHZ:Aug 1 5 10 0 0 0 5:=matrix_leaf (by decide)
lemma rH0:Aug 1 5 10 0 0 10 0:=matrix_leaf (by decide)
abbrev qPL:=b tI (a rHZ rH0)
lemma rH1:Aug 1 4 67 0 104 41 0:=matrix_leaf (by decide)
abbrev qPM:=b Uu G9
abbrev pO:=f qPM (b pM pcM)
abbrev qPN:=t pO pO
abbrev qPO:=B 2 rH1 qPN
abbrev qPP:=c qPK (b (b E4 e2) VB)
abbrev qPQ:=s qPP qPP
lemma rH2:Aug 1 2 67 0 52 41 0:=matrix_leaf (by decide)
abbrev qPR:=r pO pO
lemma qPS:Aug 1 3 33 0 33 22 0:=matrix_leaf (by decide)
lemma pcP:Aug 1 3 33 0 33 0 2:=matrix_leaf (by decide)
lemma rH3:Aug 1 2 18 0 14 11 0:=matrix_leaf (by decide)
abbrev qPT:=f (a qPS pcP) (f qw3 (E 1 rH3 (b He c7)))
abbrev qPU:=q pO qPR
abbrev qPV:=C 6 (q (z rH2 qPR) (r qPT qPT)) (l qPU qPU)
abbrev qPW:=C 20 (C 12 (x (a (l (f (f v0 qPI) qPJ) qPK) (b (b (b CQ CQ) (a rHX rHY)) (b qPL qPL))) (D 2 qPO qPO)) (C 6 qPQ qPQ)) (B 10 qPV qPV)
lemma qPX:Aug 1 2 8 0 12 2 0:=matrix_leaf (by decide)
abbrev qPY:=b UV (b (c qPX qPX) eI)
abbrev qPZ:=n qPY (n qPY (j UJ (j aC wL)))
lemma pP:Aug 1 7 33 0 132 0 3:=matrix_leaf (by decide)
abbrev qP0:=a pP pP
abbrev pcQ:=a pP qP0
abbrev qP1:=a qPZ pcQ
lemma rH4:Aug 1 2 33 0 33 0 1:=matrix_leaf (by decide)
abbrev Hj:=g rH4 (b qwN wE)
lemma pcR:Aug 1 3 33 0 66 11 0:=matrix_leaf (by decide)
abbrev qP2:=c pcR (a pcR pcR)
abbrev qP3:=a pP (g Hj (c Hj qP2))
lemma x4:Aug 1 5 17 0 35 10 0:=matrix_leaf (by decide)
abbrev qP4:=b E7 (h bS k1)
abbrev qP5:=s (g x4 (g x4 (c x4 (a x4 (a x4 pgO))))) (c (b (n Mo qPE) qfU) (a qP4 qP4))
abbrev qP6:=a Os h9
abbrev qP7:=b p83 eM
abbrev qP8:=k (b uT vE) (f pcB pcB)
abbrev qP9:=E 4 (b (b (b qP6 qP6) (c pcA qNW)) (b qP7 qP7)) (D 2 qP8 qP8)
abbrev qQA:=B 4 qP9 qP9
abbrev qQB:=C 16 (A 6 (s qP1 (a qPZ qP3)) (j qP5 qP5)) (D 8 qQA qQA)
abbrev qQC:=C 28 qQB qQB
abbrev qQD:=B 56 qQC qQC
abbrev qQE:=F 112 qQD qQD
abbrev pcS:=b Lc Lc
lemma rH5:Aug 1 3 16 0 27 7 0:=matrix_leaf (by decide)
abbrev qQF:=t rH5 (b qf1 YK)
abbrev qQG:=f (b (a DM Rs) pcS) (b qQF (b EO EO))
abbrev qQH:=t qQG qQG
lemma rH6:Aug 1 3 134 0 112 97 0:=matrix_leaf (by decide)
lemma rH7:Aug 1 6 134 0 360 74 0:=matrix_leaf (by decide)
lemma rH8:Aug 1 2 134 0 38 115 0:=matrix_leaf (by decide)
abbrev qQI:=f x3 qPJ
abbrev Hk:=b dW aB
abbrev qQJ:=b gG Hk
lemma rH9:Aug 1 4 34 0 60 19 0:=matrix_leaf (by decide)
abbrev qQK:=b eS bC
abbrev qQL:=c qQK qQK
abbrev qQM:=b u8 u8
lemma rIA:Aug 1 4 8 1 21 0 0:=matrix_leaf (by decide)
lemma rIB:Aug 1 4 17 0 44 6 0:=matrix_leaf (by decide)
abbrev pcT:=g G8 wE
abbrev qQN:=f (f (c qQM qQM) (b (a rIA (o d0 (X 12 0 0 (V iP) iP))) (c bH bH))) (b (B 1 rIB (b (o j4 g2) A8)) (c pcT pcT))
abbrev qQO:=x (f (d (c qPS (a pcP pcP)) (c Hj Hj)) (g (b qQF pcS) (a rH9 (b qQL qQL)))) (q qQN qQN)
lemma rIC:Aug 1 6 67 0 228 29 0:=matrix_leaf (by decide)
lemma qQP:Aug 1 3 67 0 21 60 0:=matrix_leaf (by decide)
abbrev qQQ:=b UT e2
abbrev qQR:=m rIC (n qQP (n qQP (j (c qQQ qQQ) pcE)))
abbrev qQS:=g gH pN
abbrev qQT:=b (b EC EC) qJ4
lemma qQU:Aug 1 6 34 0 162 7 0:=matrix_leaf (by decide)
abbrev Hl:=f aC yM
abbrev qQV:=f Hl Hl
abbrev qQW:=k (f aL x2) qQV
lemma rID:Aug 1 4 17 0 16 13 0:=matrix_leaf (by decide)
abbrev qQX:=f qNT (a D7 oD)
lemma rIE:Aug 1 4 67 0 120 37 0:=matrix_leaf (by decide)
lemma rIF:Aug 1 3 33 0 0 0 3:=matrix_leaf (by decide)
lemma rIG:Aug 1 3 33 0 0 33 0:=matrix_leaf (by decide)
abbrev qQY:=a rIF rIG
abbrev qQZ:=j (k (f qNS (B 1 rID (f iN (p dA Py)))) (f qQX qQX)) (s rIE (j (c qQY qQY) pcE))
abbrev qQ0:=D 6 qQZ qQZ
abbrev qQ1:=C 24 (A 6 (l qQR qQR) (B 6 (b (d qQS (g gH qQS)) (d qQT qQT)) (C 6 (b (g gH (c gH gH)) (a qQU qQU)) (l qQW qQW)))) (C 12 qQ0 qQ0)
lemma rIH:Aug 1 2 134 0 22 123 0:=matrix_leaf (by decide)
abbrev qQ2:=f qPM (b pcL G9)
lemma rII:Aug 1 2 67 0 22 56 0:=matrix_leaf (by decide)
abbrev x5:=T 0 a2 lQ
abbrev qQ3:=t rII (f x3 (b pM x5))
abbrev qQ4:=r qQ3 qQ3
lemma qQ5:Aug 1 4 8 0 16 0 2:=matrix_leaf (by decide)
abbrev qQ6:=a qQ5 qQ5
abbrev Hm:=T 1 a2 xX
lemma qQ7:Aug 1 2 33 0 12 27 0:=matrix_leaf (by decide)
abbrev qQ8:=b f0 R6
abbrev qQ9:=c qQ8 qQ8
lemma rIJ:Aug 1 2 16 0 6 13 0:=matrix_leaf (by decide)
abbrev qRA:=b (g rIJ UJ) (b dS CR)
abbrev qRB:=q qRA (t Hh Hh)
abbrev qRC:=A 4 (a (d (k (b XC qQ6) (t Hm Hm)) (g qQ7 (c qQ7 (b kH pcM)))) (d qQ9 qQ9)) (B 2 qRB qRB)
lemma qRD:Aug 1 4 17 0 51 0 1:=matrix_leaf (by decide)
lemma rIK:Aug 1 2 67 0 16 59 0:=matrix_leaf (by decide)
lemma pcU:Aug 1 3 33 0 66 0 1:=matrix_leaf (by decide)
abbrev qRE:=a pcU pcU
lemma rIL:Aug 1 2 34 0 16 26 0:=matrix_leaf (by decide)
abbrev qRF:=f (f (c gH x3) (b (f qsJ (E 1 f6 (E 1 f6 FB))) (a qRD qRD))) (E 1 rIK (f qRE (t rIL (b Hf (b h2 cU)))))
abbrev qRG:=x (j (d (k (f aL Hl) (f gG gG)) (b pN VI)) (z pO qPN)) (q qRF qRF)
abbrev pcV:=C 20 (C 14 (B 4 (E 5 rIH (n (f qQ2 qQ2) Hg)) (k qQ4 qQ4)) (A 7 qRC qRC)) (B 10 qRG qRG)
abbrev pcW:=B 86 pcV (B 43 pcV pcV)
abbrev qRH:=B 129 pcW pcW
lemma x6:Aug 1 3 67 0 60 47 0:=matrix_leaf (by decide)
abbrev qRI:=n x6 (n x6 (n x6 (s x6 (m x6 (k qN2 qQV)))))
lemma pcX:Aug 1 6 34 0 18 31 0:=matrix_leaf (by decide)
abbrev qRJ:=p dS (W dS pcO)
lemma pcY:Aug 1 6 6 0 6 0 5:=matrix_leaf (by decide)
lemma pcZ:Aug 1 3 67 0 45 52 0:=matrix_leaf (by decide)
abbrev qRK:=n (a pcZ pcZ) (n pcZ (c qOQ (b pN VB)))
lemma qRL:Aug 1 6 34 0 30 29 0:=matrix_leaf (by decide)
lemma rIM:Aug 1 3 34 0 36 22 0:=matrix_leaf (by decide)
lemma pc0:Aug 1 3 17 0 17 0 2:=matrix_leaf (by decide)
abbrev Hn:=c pc0 (a pc0 pc0)
abbrev qRM:=g (s rIM (f (b Wv dZ) gG)) (b Hn Hn)
abbrev qRN:=c rZ rZ
abbrev qRO:=d qRN qRN
lemma rIN:Aug 1 3 17 0 9 14 0:=matrix_leaf (by decide)
abbrev qRP:=a rIN Fs
abbrev pc1:=d qRP qRP
abbrev qRQ:=c FJ FJ
lemma pc2:Aug 1 4 8 0 12 5 0:=matrix_leaf (by decide)
abbrev qRR:=c eP eP
lemma rIO:Aug 1 9 12 0 27 9 0:=matrix_leaf (by decide)
abbrev qRS:=j (j (h qRO qRO) (d (o qL dL) pc1)) (b (v (d qRQ qRQ) (h qcZ (d GZ GZ))) (h (h (a pc2 qd7) (d qRR qRR)) (a rIO (h Sf T5))))
abbrev qRT:=c bG bG
abbrev qRU:=h qRT qRT
abbrev qRV:=b qRU qRU
abbrev qRW:=W bG (X 6 0 0 pcY (V jV))
lemma rIP:Aug 1 12 17 0 36 14 0:=matrix_leaf (by decide)
abbrev qRX:=m rIP (d (m Vy (j oT vI)) (d Hn Hn))
abbrev qRY:=g (o j4 iO) (o (a a9 a9) Oc)
abbrev qRZ:=F 2 p7X (F 1 qRY qRY)
abbrev qR0:=g qRE (g pcU qP2)
lemma rIQ:Aug 1 6 34 0 6 33 0:=matrix_leaf (by decide)
lemma pc3:Aug 1 3 17 0 33 6 0:=matrix_leaf (by decide)
abbrev qR1:=c pc3 (a pc3 pc3)
abbrev qR2:=d qR1 qR1
abbrev pc4:=c (k (f cK Hl) pcC) qN9
abbrev qR3:=s pc4 pc4
lemma pc5:Aug 1 3 67 0 36 55 0:=matrix_leaf (by decide)
abbrev qR4:=n (a pc5 pc5) (n pc5 pc4)
abbrev qR5:=m qR4 qR4
abbrev qR6:=D 12 (B 12 (j (d qR0 qR0) (d (m rIQ (b (j E7 (v m4 pWP)) qNQ)) (b qR2 qR2))) (C 6 qR3 qR3)) (D 6 qR5 qR5)
abbrev qR7:=A 54 (C 27 (D 18 (s (m qRI qRI) (s (b (b (b (h p9Q aJ) p9L) (a pb8 pb8)) (a pcX pcX)) (j (b (a qpX Wk) pnW) (m pcX (j (b qRJ qRJ) (j Hi (G 3 v3 (m pcY (X 3 0 3 pcY (V pIL)))))))))) (D 12 (m qRK qRK) (D 12 (b qOA (a qRL qRL)) (B 6 (j (l (b v2 x5) (k (b Vc C5) qOC)) (d (f qOD pcN) qO0)) (j (j (b FH FH) (j FH (H 3 aH (O 3 aH hK)))) qRM))))) (D 12 (w qRS (A 6 (j (d qRV qRV) (v (h qRW qRW) (h (c We (c d7 d7)) (a vH vH)))) (j qRX qRX))) (B 6 qRS (A 4 (k (h (d (c pFA l9) pcI) qOW) pcJ) (k qRZ qRZ))))) (C 27 qR6 qR6)
abbrev qR8:=F 952 (B 448 (C 218 (B 115 (B 92 pb9 (B 46 pb9 pb9)) (C 60 (C 30 (D 15 (A 5 qN1 qN1) (B 12 (d (n rHN (f (f qN2 (b kU (b aC d7))) (f pN (b gG e2)))) (a qN3 qN3)) (D 6 qN7 qN7))) (A 15 Hd Hd)) (A 30 qOI qOI))) (B 164 (C 30 (B 24 (b (b (h (d (d a7 (a qOJ qOJ)) (a qOK qOK)) (a qOL qOL)) (a qOM qOM)) (a qON qON)) (C 12 (C 6 (j qOO qOO) (j (a (d qOQ (b (b p8W e2) (b h3 e2))) (b (a Hb Hb) (d Ha (d Ha Ha)))) (m qOR (m qOR (q pcG (r pcG pcG)))))) (A 6 qOY qOY))) (C 15 qO3 qO3)) (A 82 (C 41 qPH qPH) (B 41 qPW qPW)))) (F 224 qQE qQE)) (C 474 (D 258 (B 129 (B 72 (C 10 (C 5 (k qQH qQH) (E 5 rH6 (B 5 rH7 (E 5 rH8 (n (f qQI qQI) (f (f (f aL kU) qQJ) (f pN (b gG h3)))))))) (A 5 qQO qQO)) (B 36 qQ1 qQ1)) pcW) qRH) (D 258 (B 108 qR7 qR7) qRH))
lemma rJY:Aug 56 134 187 3742 0 0 0:=B 1871 qR8 qR8
lemma qR9:Aug 1 3 33 0 84 5 0:=matrix_leaf (by decide)
abbrev qSA:=f v2 pM
abbrev qSB:=q (a qR9 qR9) (t qSA qSA)
abbrev qSC:=B 4 qP0 (B 2 qSB qSB)
abbrev qSD:=C 8 (c qP1 (a pP (a pP qP3))) (D 4 qSC qSC)
abbrev qSE:=B 11 qSD qSD
abbrev qSF:=D 22 qSE qSE
abbrev qSG:=h EE EE
abbrev qSH:=a TR TR
abbrev qSI:=p nF g3
abbrev qSJ:=k (a qSG qSG) (q (a qSH qSH) (k (c qSI qSI) (W (t d3 d3) Nt)))
abbrev qSK:=B 2 qSJ qSJ
abbrev qSL:=D 4 qSK qSK
lemma pc6:Aug 1 7 17 0 68 0 3:=matrix_leaf (by decide)
abbrev qSM:=a pc6 (a pc6 pc6)
abbrev pc7:=d qSM qSM
abbrev qSN:=h pc7 pc7
lemma qSO:Aug 1 17 56 0 544 24 0:=matrix_leaf (by decide)
abbrev qSP:=g (p dA Qd) qoZ
abbrev qSQ:=k (a St St) (F 1 qSP qSP)
abbrev qSR:=D 2 qSQ qSQ
lemma rIR:Aug 1 3 56 0 18 50 0:=matrix_leaf (by decide)
abbrev qSS:=f (k aR Gy) (b DN aR)
lemma qST:Aug 1 3 56 0 96 24 0:=matrix_leaf (by decide)
abbrev qSU:=a qST qST
lemma rIS:Aug 1 6 7 0 12 5 0:=matrix_leaf (by decide)
lemma qSV:Aug 1 6 7 0 24 3 0:=matrix_leaf (by decide)
abbrev qSW:=a qSV qSV
abbrev qSX:=a qSW qSW
abbrev qSY:=b qSX qSX
abbrev qSZ:=c (b (b (m rIS TS) (c wS wS)) (c Wr Wr)) (b qSY qSY)
abbrev qS0:=a pcQ pcQ
abbrev qS1:=c qS0 qS0
abbrev qS2:=c qS1 qS1
abbrev qS3:=d qS2 qS2
lemma rIT:Aug 1 2 56 0 46 33 0:=matrix_leaf (by decide)
abbrev qS4:=n rIT qSS
abbrev qS5:=m qS4 qS4
abbrev pc8:=D 6 qS5 qS5
lemma rIU:Aug 1 10 56 0 230 33 0:=matrix_leaf (by decide)
abbrev qS6:=F 2 aD k5
abbrev pc9:=C 27 (C 12 pc8 pc8) (C 15 pc8 (B 15 rIU (A 10 (A 5 JL (F 5 Ab (E 5 bF pA0))) (b (v (x JK (o (D 2 qS6 qS6) WD)) (n bF (n bF (n bF (n bF JK))))) JL))))
lemma qS7:Aug 1 6 28 0 72 16 0:=matrix_leaf (by decide)
abbrev qS8:=a QC QC
abbrev qS9:=a qS8 qS8
abbrev qTA:=b qS9 qS9
abbrev qTB:=c (m qS7 (m qS7 (b qK5 vA))) (b qTA qTA)
lemma pdA:Aug 1 7 9 0 35 4 0:=matrix_leaf (by decide)
abbrev qTC:=a pdA (a pdA pdA)
lemma pdB:Aug 1 9 14 0 45 9 0:=matrix_leaf (by decide)
abbrev pdC:=a (h qjV qTC) (a pdB (a pdB pdB))
abbrev Ho:=b (g DH (h qW qW)) i5
abbrev qTD:=r Ho Ho
abbrev qTE:=F 2 qTD qTD
abbrev qTF:=F 8 (C 6 qTB (j pdC pdC)) (B 4 qTE qTE)
abbrev Hp:=F 17 qTF qTF
lemma rIV:Aug 1 8 56 0 184 33 0:=matrix_leaf (by decide)
abbrev qTG:=r vL vL
abbrev qTH:=k qTG qTG
lemma rIW:Aug 1 9 56 0 207 33 0:=matrix_leaf (by decide)
abbrev qTI:=r fW fW
abbrev qTJ:=C 9 (B 8 rIV (A 4 qTH qTH)) (w rIW (A 9 (b pa5 (b A9 A9)) (b (C 5 (k qTI qTI) (l (f fW fW) GH)) qH8)))
abbrev qTK:=C 17 qTJ qTJ
lemma rIX:Aug 1 34 56 0 782 33 0:=matrix_leaf (by decide)
lemma rIY:Aug 1 3 34 0 60 14 0:=matrix_leaf (by decide)
abbrev qTL:=f (b a9 a9) D7
abbrev qTM:=B 1 qTL qTL
lemma rIZ:Aug 1 2 17 0 12 11 0:=matrix_leaf (by decide)
abbrev qTN:=g G8 pcT
abbrev qTO:=c (D 2 Hk (z rIZ (k Uq (T 2 a6 IL)))) (a qTN qTN)
abbrev qTP:=f (h Q0 Q0) (h qfR qq9)
lemma qTQ:Aug 1 7 8 0 32 0 3:=matrix_leaf (by decide)
abbrev qTR:=k (r qTP qTP) (q (b Zr qJ6) (k (a qTQ qTQ) (z EB (F 2 m4 pWX))))
abbrev qTS:=C 8 (x (D 4 (E 1 rIY (b (t p8L (b Kf Qg)) pcS)) (k qTM qTM)) (k qTO qTO)) (B 4 qTR qTR)
lemma qTT:Aug 1 5 33 0 110 11 0:=matrix_leaf (by decide)
abbrev qTU:=d (f kF Hm) (a qTT qTT)
abbrev qTV:=q qTU qTU
lemma qTW:Aug 1 14 33 0 308 11 0:=matrix_leaf (by decide)
abbrev pdD:=r kF kF
lemma pdE:Aug 1 2 9 1 8 0 0:=matrix_leaf (by decide)
abbrev qTX:=F 14 (x qTV qTV) (C 14 (a qTW qTW) (A 7 (x (q kF pdD) (q pdD pdD)) (F 7 qMX (h (E 6 pdE (l wL wL)) ET))))
lemma rI0:Aug 1 4 56 0 108 29 0:=matrix_leaf (by decide)
abbrev qTY:=b (F 1 hZ hZ) qQ6
abbrev pdF:=B 4 rI0 (A 4 qgC (k qTY qTY))
abbrev pdG:=x pdF pdF
lemma rI1:Aug 1 2 28 0 26 15 0:=matrix_leaf (by decide)
lemma rI2:Aug 1 3 56 0 81 29 0:=matrix_leaf (by decide)
abbrev qTZ:=C 17 (C 8 pdG pdG) (C 9 pdG (C 5 pdF (s (k (g u7 v6) (z rI1 (k aW qJL))) (s rI2 (b qJN a1)))))
lemma Hq:Aug 1 33 56 0 891 29 0:=matrix_leaf (by decide)
abbrev qT0:=B 22 Hq qTX
abbrev qT1:=B 22 qT0 qT0
lemma pdH:Aug 1 5 17 0 20 13 0:=matrix_leaf (by decide)
abbrev qT2:=D 5 (a pdH (a pdH pdH)) (a (l (f kJ FB) (j Uw (j eA rA))) (b iL KU))
abbrev qT3:=C 5 qT2 qT2
lemma qT4:Aug 1 6 8 0 12 6 0:=matrix_leaf (by decide)
abbrev pdI:=b qcM (b (a qT4 qT4) iX)
abbrev pdJ:=T 1 WC (b i6 b3)
abbrev qT5:=a (q pdJ (r pdJ pdJ)) pdI
abbrev qT6:=w (A 10 qT3 qT3) (E 6 (m pdI qT5) (s (a (d (f (b Wv hT) gG) (b Hk Hk)) pdI) qT5))
lemma qT7:Aug 1 3 28 0 33 17 0:=matrix_leaf (by decide)
abbrev qT8:=g u7 (b vJ vJ)
abbrev qT9:=b Cp aK
abbrev qUA:=f Gy qiE
abbrev qUB:=m (x (b qyB WC) (A 4 h1 (q qT9 qT9))) (d qUA qfV)
abbrev qUC:=F 1 ZA qJR
lemma qUD:Aug 1 4 8 0 32 0 0:=matrix_leaf (by decide)
lemma rI3:Aug 1 2 5 0 5 3 0:=matrix_leaf (by decide)
lemma pdK:Aug 1 7 7 0 35 0 2:=matrix_leaf (by decide)
abbrev qUE:=p bU (a pdK (a pdK pdK))
lemma rI4:Aug 1 4 14 0 42 0 1:=matrix_leaf (by decide)
abbrev qUF:=a rI4 qDW
abbrev qUG:=h (g cQ aI) bS
abbrev qUH:=D 2 (c qUF qUF) (a (f qUG qUG) (d vF vF))
abbrev qUI:=g bW (g bW U7)
lemma rI5:Aug 1 8 14 0 42 0 5:=matrix_leaf (by decide)
lemma rI6:Aug 1 6 28 0 84 14 0:=matrix_leaf (by decide)
lemma rI7:Aug 1 3 4 1 6 0 0:=matrix_leaf (by decide)
lemma rI8:Aug 1 8 28 0 96 16 0:=matrix_leaf (by decide)
abbrev qUJ:=b oH aW
abbrev qUK:=t qUJ qUJ
lemma rI9:Aug 1 9 28 0 135 13 0:=matrix_leaf (by decide)
lemma qUL:Aug 1 9 9 0 54 0 3:=matrix_leaf (by decide)
abbrev qUM:=l (B 4 rI8 (q qUK qUK)) (m rI9 (b (h xT SK) (o SM (a qUL qUL))))
lemma pdL:Aug 1 17 56 0 442 30 0:=matrix_leaf (by decide)
abbrev qUN:=p Hx fT
abbrev qUO:=b (B 1 Nz kR) (c qUN qUN)
abbrev qUP:=r qUO qUO
abbrev qUQ:=k qUP qUP
lemma rJA:Aug 1 4 56 0 104 30 0:=matrix_leaf (by decide)
abbrev qUR:=b (t uW uW) nW
lemma rJB:Aug 1 5 56 0 130 30 0:=matrix_leaf (by decide)
abbrev qUS:=W dX g3
abbrev qUT:=g dR qJS
abbrev qUU:=b (b (u qlM Nt) (c qUS qUS)) (a qUT qUT)
abbrev qUV:=t qUU qUU
lemma rJC:Aug 1 9 56 0 261 27 0:=matrix_leaf (by decide)
lemma qUW:Aug 1 3 56 0 114 18 0:=matrix_leaf (by decide)
abbrev qUX:=a qUW qUW
abbrev qUY:=m rJC (l qUX (d (f (f oJ oJ) (b X6 aR)) qUX))
abbrev qUZ:=C 10 (B 17 pdL (B 17 pdL (B 17 pdL (C 9 (A 4 qUQ qUQ) (C 5 (B 4 rJA (k qUR qUR)) (B 5 rJB (b (b (A 5 c6 pgZ) d5) (b d5 d5)))))))) (C 6 (k qUV qUV) (m qUY qUY))
abbrev qU0:=a fU fU
abbrev Hr:=c qU0 qU0
abbrev pQ:=h Hr Hr
abbrev qU1:=b pQ pQ
abbrev qU2:=k (a qU1 qU1) (B 1 Ho Ho)
abbrev qU3:=D 2 qU2 qU2
abbrev qU4:=x qU3 qU3
abbrev qU5:=B 8 qU4 qU4
abbrev qU6:=a pQ pQ
abbrev qU7:=v (h qU6 qU6) pdC
abbrev qU8:=a i5 i5
abbrev qU9:=h qU8 qU8
abbrev qVA:=v (v qU7 qU7) (d qTB (b qU9 qU9))
abbrev qVB:=w qVA qVA
abbrev qVC:=A 36 (D 16 qU5 qU5) (B 18 qVB qVB)
abbrev rJD:=B 136 (F 169 (B 88 (B 33 (B 33 qTX qTZ) (B 33 (a Hq Hq) (B 33 Hq qTZ))) (B 44 qT1 qT1)) (B 54 (F 57 (C 29 qT6 qT6) (F 28 (D 8 (D 14 (c (s (D 2 Ep Ep) (n qT7 (s qT7 (b sW oR)))) (a qT8 qT8)) (D 7 qUB qUB)) (D 4 (a (k (F 1 qUC qUC) (q (b jM (a qUD qUD)) (k c6 (H 2 rI3 (F 1 TY TY))))) (b (h qUE qUE) (d qFB G5))) (k qUH qUH))) (B 14 (C 7 (B 7 (b qUI qUI) (b (B 7 rI5 (G 4 ptJ (F 2 MD MD))) (d paO paO))) (B 7 (d wR (a K0 rI6)) (C 7 (a qgT (a Wh Wh)) (b (b (E 7 oB (H 6 rI7 (v Vg Vg))) tO) qaX)))) (B 7 qUM qUM)))) (B 27 qUZ qUZ))) (C 68 qVC qVC)
lemma qVD:Aug 1 2 34 0 58 5 0:=matrix_leaf (by decide)
lemma qVE:Aug 1 2 17 0 34 0 0:=matrix_leaf (by decide)
abbrev qVF:=b Hh (b x5 x5)
lemma rJE:Aug 1 2 34 0 10 29 0:=matrix_leaf (by decide)
abbrev qVG:=b (E 1 rJE qQJ) qRA
lemma qVH:Aug 1 7 9 0 28 5 0:=matrix_leaf (by decide)
abbrev x7:=p a8 pq2
abbrev pdM:=a qVH x7
abbrev qVI:=h (t fU uN) psZ
abbrev qVJ:=h i5 i5
lemma rJF:Aug 1 3 7 1 10 1 0:=matrix_leaf (by decide)
abbrev qVK:=b (h (O 1 UK hR) qm4) pdM
abbrev qVL:=B 1 qVK qVK
abbrev qVM:=q qVL qVL
abbrev qVN:=b (u (a m5 cF) pDU) (a qVH pdM)
abbrev pdN:=c UB (h wW wW)
abbrev qVO:=h gA qG0
lemma rJG:Aug 1 14 34 0 238 0 7:=matrix_leaf (by decide)
abbrev qVP:=r Hf Hf
lemma qVQ:Aug 1 7 34 0 175 9 0:=matrix_leaf (by decide)
lemma pdO:Aug 1 14 17 0 119 0 7:=matrix_leaf (by decide)
abbrev pdP:=a pdO (a pdO pdO)
lemma qVR:Aug 1 2 4 0 8 0 0:=matrix_leaf (by decide)
abbrev qVS:=h (W (d fW (p (c qVR qVR) bY)) (c hM (a hM hM))) pdN
lemma qVT:Aug 1 7 11 0 44 0 3:=matrix_leaf (by decide)
abbrev qVU:=W (W jN dX) pA4
abbrev qVV:=c pT1 (o Ob Oc)
abbrev qVW:=A 7 (a (B 7 rJG (d (x (f (k aC (z bE (t pdE pdE))) kU) (k qVP qVP)) (a qVQ qVQ))) (b pdP pdP)) (A 5 (F 1 qVS qVS) (m (q (b x7 x7) (b (h Cp pTA) (a qVT qVT))) (h (z (b (a qc0 qlR) (a RH (a pc2 pc2))) (f qVU qVU)) (h qVV qVV))))
lemma rJH:Aug 1 6 68 0 72 56 0:=matrix_leaf (by decide)
abbrev Hs:=b Hm x5
abbrev qVX:=T 0 a2 cU
abbrev pdQ:=b Hs (b qVX qVX)
lemma pdR:Aug 1 6 34 0 36 28 0:=matrix_leaf (by decide)
abbrev qVY:=m pdR qRM
abbrev qVZ:=s (b pc1 pc1) (m pdR (m pdR (q Hs (r Hs Hs))))
abbrev qV0:=c wJ F9
abbrev pdS:=a (v (d qV0 qV0) (h (l GZ Ft) (g iJ i4))) pdP
abbrev qV1:=a oE oE
abbrev qV2:=c qV1 qV1
abbrev qV3:=d qV2 qV2
lemma pdT:Aug 1 7 9 0 27 0 4:=matrix_leaf (by decide)
abbrev qV4:=a pdT (a pdT pdT)
abbrev qV5:=B 12 (C 6 (D 6 (m rJH (q pdQ (r pdQ pdQ))) (j qVY qVY)) (j qVZ qVZ)) (A 6 (j pdS pdS) (j pdS (v (a qV3 qV3) (a (h qM5 qTC) (h qV4 qV4)))))
abbrev qV6:=C 54 (D 28 (B 14 (B 6 (q (z (b (c qVD qVD) (b qNZ (c qVE qVE))) (t qVF qVF)) (r qVG qVG)) (j (b (v (h pQ pQ) (h (m p53 xT) pdM)) pc7) (f (h (F 1 qVI qVI) qVJ) (h (d (E 1 qCV (b (c rJF (o bP Bl)) (c oB b5))) (b Hr Hr)) qVJ)))) (A 7 (j qVM (B 2 (h (d Gt (a CD CD)) (h x7 x7)) (r qVN qVN))) (j qVM (d (j pdN (a (n (c g7 rN) We) i5)) (b (a pj7 (a qVO qVO)) (p uP pdN)))))) (B 14 qVW qVW)) (D 27 qV5 qV5)
abbrev qV7:=B 106 qV6 qV6
abbrev Ht:=b (S 0 qCY bW) V7
lemma qV8:Aug 1 5 56 0 150 26 0:=matrix_leaf (by decide)
abbrev qV9:=d He (o bA pAN)
abbrev qWA:=B 2 p52 (B 1 qV9 qV9)
abbrev pdU:=L 2 qWA qWA
abbrev pdV:=f (c EP qP) (B 1 qc5 (g n4 N4))
abbrev qWB:=h SN qKC
lemma rJI:Aug 1 6 56 0 156 30 0:=matrix_leaf (by decide)
lemma qWC:Aug 1 6 28 0 78 15 0:=matrix_leaf (by decide)
abbrev qWD:=a qWC qWC
abbrev qWE:=a qWD qWD
abbrev qWF:=c (m rJI (z Ht (t Ht Ht))) (b qWE qWE)
lemma qWG:Aug 1 10 56 0 300 26 0:=matrix_leaf (by decide)
abbrev pdW:=b nM qj9
lemma Hu:Aug 1 10 28 0 150 13 0:=matrix_leaf (by decide)
lemma rJJ:Aug 1 3 28 0 12 24 0:=matrix_leaf (by decide)
abbrev qWH:=b (d i0 pbU) nG
abbrev qWI:=B 5 (a Hu (a Hu Hu)) (B 5 Hu (q (n rJJ (c qUA qiI)) (B 2 VY (f qWH qWH))))
lemma pdX:Aug 1 5 28 0 75 13 0:=matrix_leaf (by decide)
abbrev qWJ:=a pdX (a pdX pdX)
abbrev qWK:=c qWJ qWJ
abbrev qWL:=d qWK qWK
abbrev qWM:=a qWL qWL
lemma qWN:Aug 1 3 28 0 39 15 0:=matrix_leaf (by decide)
abbrev qWO:=a qWN qWN
abbrev qWP:=b (H 1 b1 hR) qwT
abbrev qWQ:=D 2 (c qWO qWO) (f qWP qWP)
abbrev qWR:=D 2 qWQ qWQ
lemma rJK:Aug 1 9 56 0 243 29 0:=matrix_leaf (by decide)
abbrev qWS:=f (f wI wI) (b oJ aA)
lemma qWT:Aug 1 3 56 0 135 11 0:=matrix_leaf (by decide)
abbrev qWU:=B 6 rJK (l qWS (d qWS (a qWT qWT)))
abbrev qWV:=C 12 (A 4 qWR qWR) (B 6 qWU qWU)
abbrev qWW:=B 20 qWV qWV
abbrev qWX:=C 80 (B 15 (C 6 (E 15 (d Ht (a qV8 qV8)) (A 7 (A 4 pdU pdU) (j pdU (a (q pdV (r pdV pdV)) (a qWB qWB))))) (s qWF qWF)) (d (D 10 (B 5 qWG (B 5 qWG (l (f (b (b (h dA a9) i2) RA) (b (b (G 1 aT qFA) i2) RA)) (f (f pdW pdW) (b pdW CE))))) (A 5 qWI qWI)) (b qWM qWM))) (D 40 qWW qWW)
abbrev qWY:=B 117 qWX qWX
abbrev qWZ:=F 892 (L 481 (L 391 (D 33 (F 44 qSF qSF) (a (C 17 (A 8 qSL qSL) (B 17 (b qSN qSN) (B 17 qSO (B 17 qSO (C 9 (A 4 qSR qSR) (D 6 (d (m rIR qSS) (c qSU qSU)) (j qSZ qSZ))))))) (h qS3 qS3))) (D 187 (B 119 (B 34 pc9 Hp) (B 85 Hp (B 51 qTK pc9))) (B 68 (B 68 (B 51 rIX pc9) (B 34 qTK (F 17 qTS qTS))) (B 34 Hp Hp)))) rJD) (L 468 (D 212 qV7 qV7) (L 234 qWY qWY))
lemma rJZ:Aug 56 135 188 3770 0 0 0:=F 1885 qWZ qWZ

end Deficit20A.Trees

namespace Deficit20A

theorem span_42_791 : CriticalTensor.Spans 42 791 830 16601 := CriticalAugmented.zero_iff_spans.mp Trees.rJL
theorem span_44_416 : CriticalTensor.Spans 44 416 457 9142 := CriticalAugmented.zero_iff_spans.mp Trees.rJM
theorem span_46_291 : CriticalTensor.Spans 46 291 334 6683 := CriticalAugmented.zero_iff_spans.mp Trees.rJN
theorem span_47_256 : CriticalTensor.Spans 47 256 300 6006 := CriticalAugmented.zero_iff_spans.mp Trees.rJO
theorem span_48_228 : CriticalTensor.Spans 48 228 273 5462 := CriticalAugmented.zero_iff_spans.mp Trees.rJP
theorem span_48_229 : CriticalTensor.Spans 48 229 274 5486 := CriticalAugmented.zero_iff_spans.mp Trees.rJQ
theorem span_49_208 : CriticalTensor.Spans 49 208 254 5086 := CriticalAugmented.zero_iff_spans.mp Trees.rJR
theorem span_50_191 : CriticalTensor.Spans 50 191 238 4765 := CriticalAugmented.zero_iff_spans.mp Trees.rJS
theorem span_51_178 : CriticalTensor.Spans 51 178 226 4529 := CriticalAugmented.zero_iff_spans.mp Trees.rJT
theorem span_52_166 : CriticalTensor.Spans 52 166 215 4306 := CriticalAugmented.zero_iff_spans.mp Trees.rJU
theorem span_53_156 : CriticalTensor.Spans 53 156 206 4124 := CriticalAugmented.zero_iff_spans.mp Trees.rJV
theorem span_54_148 : CriticalTensor.Spans 54 148 199 3986 := CriticalAugmented.zero_iff_spans.mp Trees.rJW
theorem span_54_149 : CriticalTensor.Spans 54 149 200 4013 := CriticalAugmented.zero_iff_spans.mp Trees.rJX
theorem span_56_134 : CriticalTensor.Spans 56 134 187 3742 := CriticalAugmented.zero_iff_spans.mp Trees.rJY
theorem span_56_135 : CriticalTensor.Spans 56 135 188 3770 := CriticalAugmented.zero_iff_spans.mp Trees.rJZ

def cases : List (ℕ × ℕ × ℕ × ℕ) := [
  (42,791,830,16601),
  (44,416,457,9142),
  (46,291,334,6683),
  (47,256,300,6006),
  (48,228,273,5462),
  (48,229,274,5486),
  (49,208,254,5086),
  (50,191,238,4765),
  (51,178,226,4529),
  (52,166,215,4306),
  (53,156,206,4124),
  (54,148,199,3986),
  (54,149,200,4013),
  (56,134,187,3742),
  (56,135,188,3770)]

theorem count : cases.length = 15 ∧ cases.Nodup := by decide +kernel

theorem spans (a b c r : ℕ) (mem : (a,b,c,r) ∈ cases) : CriticalTensor.Spans a b c r := by
  have all : ∀ p ∈ cases, CriticalTensor.Spans p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [cases,List.forall_mem_cons]
    exact ⟨span_42_791,
      span_44_416,
      span_46_291,
      span_47_256,
      span_48_228,
      span_48_229,
      span_49_208,
      span_50_191,
      span_51_178,
      span_52_166,
      span_53_156,
      span_54_148,
      span_54_149,
      span_56_134,
      span_56_135,by simp⟩
  exact all _ mem

end Deficit20A

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R2.H2 := by
  exact Deficit20A.spans
