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

namespace Deficit20B.Trees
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
    (f : Aug c a b r (k+s) m n) (g : Aug d a b s (k+r) u v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V (U g))

private theorem L (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) g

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
    (f : Aug a b c r (k+s) m n) (g : Aug d c b s (k+r) v u) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := X k r s f (V g)

private theorem a (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r (k+s) n m) (g : Aug d b c s (k+r) u v) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := X k r s (V f) g

private theorem b (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c b a r (k+s) n m) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (U (V (U f))) g
abbrev c:=@A 0
abbrev d:=@B 0
abbrev e:=@C 0
abbrev f:=@D 0
abbrev g:=@A 1
abbrev h:=@E 0
abbrev i:=@F 0
abbrev j:=@C 3
abbrev k:=@A 3
abbrev l:=@A 2
abbrev m:=@E 3
abbrev n:=@B 3
abbrev o:=@C 2
abbrev p:=@G 0
abbrev q:=@D 3
abbrev r:=@C 1
abbrev s:=@F 3
abbrev t:=@D 1
abbrev u:=@L 0
abbrev v:=@C 6
abbrev w:=@C 5
abbrev x:=@B 5
abbrev y:=@E 2
abbrev z:=@C 4

lemma oN:Aug 1 3 6 0 6 4 0:=matrix_leaf (by decide)
lemma kT:Aug 1 2 12 0 12 6 0:=matrix_leaf (by decide)
lemma Ka:Aug 1 2 4 0 0 4 0:=matrix_leaf (by decide)
lemma iJ:Aug 1 2 4 0 4 2 0:=matrix_leaf (by decide)
lemma oO:Aug 1 2 4 0 4 0 1:=matrix_leaf (by decide)
lemma c3:Aug 1 3 3 0 3 0 2:=matrix_leaf (by decide)
lemma Bm:Aug 1 2 3 0 2 2 0:=matrix_leaf (by decide)
lemma uM:Aug 1 2 2 0 0 0 2:=matrix_leaf (by decide)
lemma aC:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev Bn:=p (d uM uM) aC
abbrev kU:=W 0 uM uM
abbrev a9:=u kU aC
lemma pkJ:Aug 1 3 11 0 21 4 0:=matrix_leaf (by decide)
abbrev Kb:=d pkJ pkJ
lemma rbB:Aug 1 2 4 0 0 0 2:=matrix_leaf (by decide)
lemma rbC:Aug 1 3 4 0 0 0 3:=matrix_leaf (by decide)
lemma rbD:Aug 1 3 4 0 0 4 0:=matrix_leaf (by decide)
abbrev fC:=d rbC rbD
lemma gQ:Aug 1 3 3 0 6 0 1:=matrix_leaf (by decide)
abbrev Bo:=d gQ gQ
abbrev oP:=H 0 Bo Bo
lemma Bp:Aug 1 3 21 0 21 14 0:=matrix_leaf (by decide)
lemma oQ:Aug 1 3 21 0 42 7 0:=matrix_leaf (by decide)
abbrev Kc:=f oQ (d oQ oQ)
lemma rbE:Aug 1 3 13 0 0 0 3:=matrix_leaf (by decide)
lemma rbF:Aug 1 3 13 0 0 13 0:=matrix_leaf (by decide)
abbrev dR:=d rbE rbF
lemma pkK:Aug 1 6 13 0 39 0 3:=matrix_leaf (by decide)
lemma rbG:Aug 1 2 14 0 0 0 2:=matrix_leaf (by decide)
lemma rbH:Aug 1 3 14 0 0 0 3:=matrix_leaf (by decide)
lemma rbI:Aug 1 3 14 0 0 14 0:=matrix_leaf (by decide)
abbrev aV:=d rbH rbI
lemma oR:Aug 1 6 7 0 21 0 3:=matrix_leaf (by decide)
abbrev Bq:=d oR oR
lemma pkL:Aug 1 7 11 0 42 5 0:=matrix_leaf (by decide)
lemma dS:Aug 1 2 10 0 10 5 0:=matrix_leaf (by decide)
abbrev Br:=f dS dS
lemma bO:Aug 1 2 6 0 6 3 0:=matrix_leaf (by decide)
abbrev uN:=f bO bO
abbrev c4:=c a9 uN
abbrev Bs:=c Br c4
abbrev Bt:=e Bs Bs
abbrev pkM:=e Bs Bt
lemma uO:Aug 1 5 6 0 15 3 0:=matrix_leaf (by decide)
abbrev uP:=d uO uO
abbrev uQ:=d uO uP
abbrev Kd:=i uQ uQ
lemma Ke:Aug 1 5 11 0 30 5 0:=matrix_leaf (by decide)
lemma oS:Aug 1 2 6 0 6 0 1:=matrix_leaf (by decide)
abbrev aG:=f oS bO
lemma Bu:Aug 1 2 10 0 6 7 0:=matrix_leaf (by decide)
lemma b9:Aug 1 2 11 0 11 0 1:=matrix_leaf (by decide)
abbrev eL:=h b9 c4
lemma cK:Aug 1 2 21 0 21 0 1:=matrix_leaf (by decide)
abbrev kV:=h cK Bs
lemma dT:Aug 1 2 4 0 2 3 0:=matrix_leaf (by decide)
lemma bY:Aug 1 2 3 1 2 0 0:=matrix_leaf (by decide)
lemma bA:Aug 1 2 3 0 3 0 1:=matrix_leaf (by decide)
abbrev aD:=O 0 bA aC
abbrev cL:=u bY aD
abbrev iK:=E 1 dT cL
abbrev kW:=O 1 dT iK
lemma Kf:Aug 1 2 6 0 0 6 0:=matrix_leaf (by decide)
abbrev bB:=i aC aC
abbrev aI:=p aC bB
abbrev eM:=h Kf aI
abbrev kX:=h Kf eM
lemma aR:Aug 1 2 5 0 5 0 1:=matrix_leaf (by decide)
abbrev bP:=e a9 a9
abbrev cM:=O 0 aR bP
abbrev pkN:=c cM cM
abbrev uR:=e c4 c4
abbrev oT:=h b9 uR
lemma Kg:Aug 1 3 10 0 0 0 3:=matrix_leaf (by decide)
lemma rbJ:Aug 1 3 10 0 0 10 0:=matrix_leaf (by decide)
abbrev aW:=d Kg rbJ
lemma rbK:Aug 1 3 5 0 0 0 3:=matrix_leaf (by decide)
lemma rbL:Aug 1 3 5 0 0 5 0:=matrix_leaf (by decide)
abbrev bC:=d rbK rbL
abbrev oU:=t bY bY
abbrev kY:=y bY oU
abbrev dU:=L 3 bA kY
abbrev gR:=G 3 aC dU
abbrev Bv:=k bC gR
lemma Kh:Aug 1 3 6 0 0 0 3:=matrix_leaf (by decide)
lemma rbM:Aug 1 3 6 0 0 6 0:=matrix_leaf (by decide)
abbrev aX:=d Kh rbM
abbrev kZ:=p aC aX
lemma pkO:Aug 1 2 2 1 1 0 0:=matrix_leaf (by decide)
lemma gS:Aug 1 2 2 0 2 0 1:=matrix_leaf (by decide)
abbrev Ki:=f pkO gS
abbrev bZ:=b 0 gS kU
abbrev Bw:=S 0 Ki bZ
abbrev aY:=f aR aR
abbrev pkP:=c Bw aY
abbrev cA:=f b9 b9
abbrev Bx:=L 3 bA dU
lemma rbN:Aug 1 3 11 0 0 0 3:=matrix_leaf (by decide)
lemma rbO:Aug 1 3 11 0 0 11 0:=matrix_leaf (by decide)
abbrev aL:=d rbN rbO
lemma pkQ:Aug 1 2 5 0 10 0 0:=matrix_leaf (by decide)
abbrev cB:=c a9 (f pkQ pkQ)
lemma pkR:Aug 1 2 10 0 20 0 0:=matrix_leaf (by decide)
abbrev By:=c cB (f pkR pkR)
abbrev uS:=c cL bC
abbrev aB:=c bB bB
abbrev aA:=p aC aB
abbrev gT:=c uS aA
abbrev bD:=c aA aA
abbrev b0:=c aD aD
abbrev fD:=c cL b0
abbrev Bz:=g fD fD
lemma pkS:Aug 1 2 18 0 0 18 0:=matrix_leaf (by decide)
lemma rbP:Aug 1 2 18 0 0 0 2:=matrix_leaf (by decide)
abbrev cN:=c aB aB
abbrev b1:=p aC cN
abbrev BA:=h pkS (h rbP b1)
lemma BB:Aug 1 2 10 0 10 0 1:=matrix_leaf (by decide)
abbrev aH:=f BB BB
abbrev bE:=f oO oO
abbrev dV:=b 0 gS bE
abbrev aJ:=f oS oS
abbrev dW:=S 0 dV aJ
abbrev cO:=T 0 aH dW
lemma rbQ:Aug 1 3 7 0 0 0 3:=matrix_leaf (by decide)
lemma rbR:Aug 1 3 7 0 0 7 0:=matrix_leaf (by decide)
abbrev bF:=d rbQ rbR
abbrev fE:=c bB bF
abbrev dX:=c aA fE
lemma Kj:Aug 1 2 10 0 0 10 0:=matrix_leaf (by decide)
lemma rbS:Aug 1 2 10 0 0 0 2:=matrix_leaf (by decide)
abbrev Kk:=h rbS aA
abbrev k0:=h Kj Kk
abbrev BC:=c k0 k0
abbrev aK:=i a9 bP
abbrev gU:=u aR aK
abbrev k1:=u aR gU
abbrev dY:=c aK aK
lemma b2:Aug 1 2 4 1 3 0 0:=matrix_leaf (by decide)
abbrev cC:=H 0 bZ bZ
abbrev oV:=O 0 iJ cC
lemma rbT:Aug 1 4 5 0 0 5 0:=matrix_leaf (by decide)
lemma rbU:Aug 1 4 5 0 0 0 4:=matrix_leaf (by decide)
abbrev uT:=d rbT rbU
abbrev gV:=c (u b2 oV) uT
lemma Kl:Aug 1 4 10 0 20 0 2:=matrix_leaf (by decide)
abbrev BD:=d Kl Kl
lemma Km:Aug 1 4 20 0 40 0 2:=matrix_leaf (by decide)
abbrev pkT:=d Km Km
abbrev fF:=O 0 iJ fC
abbrev iL:=u b2 fF
lemma uU:Aug 1 4 5 0 10 0 2:=matrix_leaf (by decide)
abbrev gW:=d uU uU
abbrev pkU:=c iL gW
abbrev b3:=i aD aD
abbrev aZ:=u pkO bZ
abbrev k2:=Z 2 0 0 (U (V (U gS))) (V (U gS))
abbrev pkV:=Z 1 0 0 (U (V k2)) (V k2)
abbrev pkW:=e aZ pkV
abbrev a0:=u bA aD
abbrev aQ:=u bA a0
abbrev cP:=i aQ aQ
lemma fG:Aug 1 2 5 1 4 0 0:=matrix_leaf (by decide)
abbrev BE:=c (h fG bC) gW
abbrev aS:=S 0 aY aY
abbrev cD:=c aS aH
abbrev aF:=f BB dS
abbrev c5:=Y 5 0 0 aS (U aF)
abbrev uV:=h Kj aA
abbrev pkX:=c c5 uV
lemma pkY:Aug 1 5 10 0 30 0 2:=matrix_leaf (by decide)
abbrev uW:=d pkY pkY
abbrev uX:=i cM cM
lemma uY:Aug 1 10 10 0 60 0 4:=matrix_leaf (by decide)
abbrev pkZ:=d uY uY
lemma oW:Aug 1 2 5 0 4 3 0:=matrix_leaf (by decide)
lemma iM:Aug 1 5 5 0 15 0 2:=matrix_leaf (by decide)
abbrev oX:=d iM iM
lemma BF:Aug 1 2 18 0 18 0 1:=matrix_leaf (by decide)
abbrev BG:=f BF BF
lemma a1:Aug 1 2 9 0 9 0 1:=matrix_leaf (by decide)
abbrev bG:=f a1 a1
abbrev c6:=f bA bA
abbrev eN:=S 0 c6 c6
abbrev c7:=c eN aJ
abbrev uZ:=c bG c7
abbrev Kn:=c BG uZ
abbrev oY:=f fG aR
abbrev bQ:=S 0 oY aY
abbrev oZ:=S 0 bQ aH
lemma Ko:Aug 1 2 20 0 20 0 1:=matrix_leaf (by decide)
abbrev o0:=f Ko Ko
abbrev a2:=u bA bB
abbrev u0:=c a2 a2
abbrev k3:=d uO aK
abbrev iN:=i k3 k3
lemma Kp:Aug 1 3 11 0 18 5 0:=matrix_leaf (by decide)
abbrev pk0:=d Kp Kp
lemma rbV:Aug 1 3 11 0 6 9 0:=matrix_leaf (by decide)
lemma rbW:Aug 1 6 21 0 63 0 3:=matrix_leaf (by decide)
lemma iO:Aug 1 2 10 1 9 0 0:=matrix_leaf (by decide)
abbrev pk1:=f iO dS
lemma Kq:Aug 1 3 10 0 21 3 0:=matrix_leaf (by decide)
abbrev pk2:=d Kq Kq
lemma c8:Aug 1 2 6 1 5 0 0:=matrix_leaf (by decide)
abbrev pk3:=f c8 oS
abbrev fH:=T 1 aY pk3
abbrev k4:=g aH fH
abbrev c9:=O 0 bY aC
abbrev Kr:=g c9 c9
abbrev pk4:=l aQ Kr
abbrev u1:=u bY bB
abbrev u2:=c u1 bC
abbrev pk5:=c u2 aL
lemma cQ:Aug 1 3 10 0 15 5 0:=matrix_leaf (by decide)
abbrev u3:=f aA aA
abbrev gX:=h aA u3
lemma BH:Aug 1 5 10 0 25 5 0:=matrix_leaf (by decide)
abbrev pk6:=d BH (d BH BH)
abbrev BI:=i pk6 pk6
abbrev pk7:=c BI BI
abbrev a3:=h aR a9
abbrev BJ:=a 0 gQ gQ
abbrev gY:=u bZ BJ
abbrev Ks:=O 0 Bn gY
abbrev aM:=d iM Ks
lemma rbX:Aug 1 6 19 0 57 0 3:=matrix_leaf (by decide)
lemma cE:Aug 1 3 6 0 9 3 0:=matrix_leaf (by decide)
abbrev u4:=H 1 c9 c9
abbrev o1:=L 2 c9 u4
abbrev u5:=m cE o1
abbrev BK:=m cE u5
lemma iP:Aug 1 5 6 0 5 5 0:=matrix_leaf (by decide)
abbrev b4:=h aR a3
abbrev bR:=O 0 aR b4
abbrev cR:=u aR bR
abbrev BL:=d iP cR
abbrev Kt:=p a9 pkN
lemma rbY:Aug 1 2 22 0 0 22 0:=matrix_leaf (by decide)
lemma rbZ:Aug 1 2 22 0 0 0 2:=matrix_leaf (by decide)
abbrev a4:=p aC bD
abbrev Ku:=h rbY (h rbZ a4)
lemma rb0:Aug 1 6 18 0 54 0 3:=matrix_leaf (by decide)
abbrev dZ:=u aR k1
lemma Kv:Aug 1 3 6 0 12 2 0:=matrix_leaf (by decide)
abbrev BM:=d Kv Kv
lemma pk8:Aug 1 2 3 0 6 0 0:=matrix_leaf (by decide)
abbrev eO:=c aC (f pk8 pk8)
lemma iQ:Aug 1 3 4 0 6 2 0:=matrix_leaf (by decide)
abbrev BN:=d iQ iQ
abbrev fI:=i dU BN
abbrev pk9:=m eO fI
abbrev plA:=s dZ (G 3 BM pk9)
lemma plB:Aug 1 6 6 0 24 0 2:=matrix_leaf (by decide)
lemma o2:Aug 1 3 9 0 9 0 2:=matrix_leaf (by decide)
lemma gZ:Aug 1 3 9 0 9 6 0:=matrix_leaf (by decide)
abbrev k5:=d gZ o2
abbrev k6:=d iM oX
abbrev u6:=i bP bP
abbrev u7:=c u6 u6
abbrev Kw:=t fG fG
abbrev plC:=o Kw Kw
abbrev o3:=E 4 fG plC
abbrev Kx:=G 5 a9 o3
abbrev Ky:=G 5 a9 Kx
abbrev plD:=c Ky dY
lemma rb1:Aug 1 3 17 0 0 17 0:=matrix_leaf (by decide)
lemma rb2:Aug 1 3 8 0 0 8 0:=matrix_leaf (by decide)
lemma rb3:Aug 1 3 18 0 0 18 0:=matrix_leaf (by decide)
lemma rb4:Aug 1 3 9 0 0 9 0:=matrix_leaf (by decide)
abbrev fJ:=p aC bC
lemma rb5:Aug 1 3 12 0 0 0 3:=matrix_leaf (by decide)
lemma rb6:Aug 1 3 12 0 0 12 0:=matrix_leaf (by decide)
abbrev cS:=d rb5 rb6
abbrev Kz:=c fJ cS
abbrev plE:=h fG aY
abbrev plF:=g plE plE
lemma cF:Aug 1 3 5 0 9 2 0:=matrix_leaf (by decide)
lemma dA:Aug 1 5 5 0 5 0 4:=matrix_leaf (by decide)
abbrev k7:=d dA bR
abbrev BO:=u cF k7
abbrev u8:=u cF BO
abbrev o4:=d cF cF
abbrev g0:=f cF o4
abbrev k8:=i g0 g0
abbrev plG:=c k8 k8
lemma o5:Aug 1 5 5 0 10 0 3:=matrix_leaf (by decide)
abbrev plH:=d o5 o5
abbrev o6:=d o5 plH
abbrev KA:=c o6 o6
lemma o7:Aug 1 3 5 1 8 0 0:=matrix_leaf (by decide)
abbrev plI:=f o4 o4
abbrev plJ:=H 0 aM aM
lemma o8:Aug 1 5 5 0 0 0 5:=matrix_leaf (by decide)
abbrev KB:=a 0 o8 o8
lemma iR:Aug 1 3 3 0 0 0 3:=matrix_leaf (by decide)
lemma rb7:Aug 1 3 20 0 0 0 3:=matrix_leaf (by decide)
lemma rb8:Aug 1 3 20 0 0 20 0:=matrix_leaf (by decide)
abbrev k9:=d rb7 rb8
lemma KC:Aug 1 5 19 0 38 0 3:=matrix_leaf (by decide)
abbrev KD:=d KC KC
abbrev plK:=d KD KD
abbrev u9:=a 0 iM aM
abbrev plL:=H 0 iM u9
abbrev plM:=c plL plL
lemma plN:Aug 1 5 39 0 78 0 3:=matrix_leaf (by decide)
abbrev iS:=t dT aZ
abbrev o9:=f aB aB
lemma vA:Aug 1 2 5 0 2 4 0:=matrix_leaf (by decide)
abbrev fK:=S 0 kU c6
abbrev pA:=f vA fK
abbrev lA:=f pA pA
abbrev aT:=i a0 a0
abbrev iT:=h bO aT
abbrev plO:=i iT iT
abbrev plP:=c b1 bD
abbrev KE:=c plP (c bD bD)
abbrev plQ:=e uR uR
abbrev plR:=e c4 plQ
abbrev BP:=a 0 iR iR
abbrev dB:=d iR BP
abbrev cG:=c dB dB
abbrev BQ:=b 0 gQ cG
lemma vB:Aug 1 7 7 0 28 0 3:=matrix_leaf (by decide)
abbrev bS:=u bA aI
abbrev dC:=f oO iJ
lemma plS:Aug 1 4 5 0 15 0 1:=matrix_leaf (by decide)
abbrev dD:=d plS plS
lemma pB:Aug 1 10 10 0 50 0 5:=matrix_leaf (by decide)
lemma BR:Aug 1 2 8 0 8 0 1:=matrix_leaf (by decide)
lemma g1:Aug 1 2 8 0 8 4 0:=matrix_leaf (by decide)
abbrev cT:=f BR g1
lemma KF:Aug 1 4 5 0 12 2 0:=matrix_leaf (by decide)
abbrev KG:=d KF KF
lemma vC:Aug 1 4 4 0 12 0 1:=matrix_leaf (by decide)
abbrev d0:=d vC vC
abbrev g2:=a 0 vC d0
abbrev g3:=b 0 gQ dB
abbrev vD:=H 0 g3 g3
lemma vE:Aug 1 3 11 0 15 6 0:=matrix_leaf (by decide)
abbrev iU:=H 3 aD kY
abbrev plT:=p iU o9
abbrev g4:=S 0 bE aY
abbrev lB:=c g4 aH
lemma pC:Aug 1 2 39 0 39 0 1:=matrix_leaf (by decide)
abbrev plU:=f pC pC
abbrev plV:=f bB bB
lemma iV:Aug 1 4 6 0 6 0 3:=matrix_leaf (by decide)
abbrev KH:=t c8 c8
abbrev b5:=y c8 KH
abbrev eP:=m bO b5
abbrev vF:=n iV eP
abbrev BS:=k plV vF
lemma plW:Aug 1 2 6 0 12 0 0:=matrix_leaf (by decide)
abbrev BT:=f plW plW
abbrev iW:=c aC BT
lemma plX:Aug 1 2 12 0 20 2 0:=matrix_leaf (by decide)
abbrev KI:=c iW (f plX plX)
lemma pD:Aug 1 5 9 0 27 0 2:=matrix_leaf (by decide)
lemma plY:Aug 1 5 6 0 12 0 3:=matrix_leaf (by decide)
lemma vG:Aug 1 3 6 0 6 0 2:=matrix_leaf (by decide)
lemma vH:Aug 1 4 6 0 12 3 0:=matrix_leaf (by decide)
abbrev eQ:=f b2 iJ
abbrev BU:=H 1 eQ eQ
abbrev plZ:=L 2 eQ BU
abbrev pl0:=n vH plZ
abbrev KJ:=m vG pl0
lemma pl1:Aug 1 5 6 0 18 0 2:=matrix_leaf (by decide)
abbrev vI:=f cE aI
abbrev fL:=u bA aA
abbrev pl2:=f vE fL
lemma pl3:Aug 1 2 21 0 28 7 0:=matrix_leaf (by decide)
abbrev cU:=c a3 a3
abbrev KK:=h dS cU
abbrev pE:=u aZ d0
lemma pl4:Aug 1 2 39 0 12 33 0:=matrix_leaf (by decide)
abbrev vJ:=S 0 bZ aJ
abbrev fM:=c vJ aS
abbrev BV:=c fM cD
lemma BW:Aug 1 4 9 0 18 0 2:=matrix_leaf (by decide)
abbrev vK:=d BW BW
abbrev d1:=S 0 Ki c6
abbrev cV:=S 0 d1 aY
abbrev lC:=S 0 cV aH
abbrev a5:=c c6 eN
abbrev pl5:=c a5 aH
abbrev aU:=c aS aS
abbrev eR:=c pl5 aU
abbrev lD:=T 1 bG bQ
abbrev KL:=g lD lC
abbrev lE:=c bG aS
lemma vL:Aug 1 4 4 0 8 0 2:=matrix_leaf (by decide)
abbrev pl6:=d vL vL
abbrev vM:=c (u b2 pl6) uT
abbrev pF:=c bB bC
abbrev KM:=c pF aA
abbrev vN:=H 0 iS bB
abbrev KN:=h bO b3
lemma KO:Aug 1 20 21 0 220 10 0:=matrix_leaf (by decide)
abbrev iX:=f bY bA
abbrev d2:=S 0 iX c6
abbrev d3:=T 1 aY d2
abbrev pl7:=g aH d3
abbrev BX:=l bC Kr
abbrev pl8:=l aW BX
abbrev lF:=u bY a0
abbrev KP:=c lF bC
lemma pG:Aug 1 2 20 0 20 10 0:=matrix_leaf (by decide)
abbrev vO:=f Ko pG
abbrev pH:=f c8 bO
abbrev KQ:=S 0 pH aG
abbrev KR:=T 1 aF KQ
abbrev vP:=S 0 aF aF
abbrev BY:=Z 0 0 1 (V k2) (U eQ)
abbrev BZ:=c BY aG
abbrev KS:=S 0 eQ aG
lemma KT:Aug 1 2 12 0 12 0 1:=matrix_leaf (by decide)
abbrev g5:=f KT kT
lemma KU:Aug 1 2 12 1 11 0 0:=matrix_leaf (by decide)
lemma vQ:Aug 1 3 5 0 6 3 0:=matrix_leaf (by decide)
abbrev lG:=G 3 aC kY
abbrev b6:=O 0 aD dB
abbrev B0:=c (q vQ lG) b6
abbrev pl9:=e B0 u3
lemma B1:Aug 1 7 10 0 35 5 0:=matrix_leaf (by decide)
abbrev KV:=d B1 B1
lemma B2:Aug 1 5 7 0 14 0 3:=matrix_leaf (by decide)
abbrev KW:=d B2 B2
abbrev KX:=f B2 (d KW KW)
abbrev pI:=d BH k0
lemma KY:Aug 1 3 3 1 4 0 0:=matrix_leaf (by decide)
abbrev pmA:=B 1 KY KY
abbrev pmB:=L 4 KY (H 2 pmA pmA)
abbrev B3:=i gU gU
lemma iY:Aug 1 4 10 0 10 0 3:=matrix_leaf (by decide)
abbrev pmC:=d iY (e cB cB)
abbrev B4:=h cQ pmC
lemma g6:Aug 1 9 10 0 45 5 0:=matrix_leaf (by decide)
abbrev KZ:=d g6 g6
lemma d4:Aug 1 4 4 1 9 0 0:=matrix_leaf (by decide)
lemma pmD:Aug 1 2 6 0 0 0 2:=matrix_leaf (by decide)
abbrev vR:=h pmD aI
abbrev iZ:=f vR vR
abbrev pmE:=d vB vB
abbrev eS:=c b4 b4
lemma K0:Aug 1 4 10 0 24 4 0:=matrix_leaf (by decide)
lemma pmF:Aug 1 5 6 1 20 0 0:=matrix_leaf (by decide)
lemma bH:Aug 1 2 7 0 7 0 1:=matrix_leaf (by decide)
abbrev a6:=f bH bH
abbrev K1:=f iJ iJ
abbrev cW:=c aC K1
abbrev bI:=h bH cW
abbrev dE:=h bH bI
abbrev d5:=h bH dE
abbrev K2:=h bH d5
abbrev vS:=O 0 bH K2
abbrev pmG:=u bH vS
abbrev K3:=f bC bC
lemma pmH:Aug 1 7 7 0 21 0 4:=matrix_leaf (by decide)
lemma rb9:Aug 1 2 7 0 2 6 0:=matrix_leaf (by decide)
abbrev vT:=i b3 b3
abbrev K4:=u bO vT
abbrev pmI:=h rb9 K4
lemma lH:Aug 1 6 11 0 33 0 3:=matrix_leaf (by decide)
abbrev B5:=e c4 uR
lemma pmJ:Aug 1 7 11 0 33 0 4:=matrix_leaf (by decide)
lemma B6:Aug 1 10 11 0 55 0 5:=matrix_leaf (by decide)
lemma i0:Aug 1 3 9 0 18 0 1:=matrix_leaf (by decide)
lemma lI:Aug 1 3 9 0 18 3 0:=matrix_leaf (by decide)
abbrev pmK:=d lI lI
abbrev dF:=f lI pmK
abbrev d6:=h i0 dF
lemma B7:Aug 1 4 12 0 24 6 0:=matrix_leaf (by decide)
abbrev bT:=f aG eO
abbrev lJ:=c KN bT
lemma pmL:Aug 1 3 21 0 24 13 0:=matrix_leaf (by decide)
abbrev B8:=k a2 b5
lemma pmM:Aug 1 4 10 0 30 0 1:=matrix_leaf (by decide)
lemma vU:Aug 1 5 5 0 20 0 1:=matrix_leaf (by decide)
abbrev lK:=d vU vU
abbrev pJ:=d vU lK
abbrev pmN:=a 0 vU pJ
abbrev K5:=e eO eO
lemma pK:Aug 1 3 4 0 3 3 0:=matrix_leaf (by decide)
abbrev pmO:=d pK pK
abbrev pL:=H 0 pmO pmO
abbrev B9:=Z 12 0 0 (U (V (U pL))) (V (U pL))
lemma pmP:Aug 1 6 9 0 36 3 0:=matrix_leaf (by decide)
abbrev vV:=d i0 i0
abbrev fN:=f i0 vV
lemma pmQ:Aug 1 9 11 0 36 7 0:=matrix_leaf (by decide)
abbrev K6:=c Bx aX
lemma Ca:Aug 1 2 21 0 18 12 0:=matrix_leaf (by decide)
lemma rcA:Aug 1 4 10 0 20 5 0:=matrix_leaf (by decide)
abbrev pM:=d rcA Kl
lemma K7:Aug 1 3 4 0 9 1 0:=matrix_leaf (by decide)
abbrev pN:=d K7 K7
abbrev K8:=i cL pN
abbrev cX:=d i0 lI
lemma lL:Aug 1 2 6 0 4 4 0:=matrix_leaf (by decide)
abbrev pmR:=t lL pH
abbrev pO:=i bR bR
abbrev g7:=d o7 cF
lemma rcB:Aug 1 10 10 0 40 0 6:=matrix_leaf (by decide)
abbrev g8:=Z 1 0 1 (V (U gS)) (U Ki)
lemma pmS:Aug 1 3 4 0 8 0 1:=matrix_leaf (by decide)
abbrev K9:=d pmS pmS
lemma i1:Aug 1 2 21 0 14 14 0:=matrix_leaf (by decide)
lemma pP:Aug 1 3 21 0 21 0 2:=matrix_leaf (by decide)
abbrev La:=d Bp pP
abbrev Lb:=h i1 La
abbrev pmT:=h i1 Lb
lemma rcC:Aug 1 2 21 0 20 11 0:=matrix_leaf (by decide)
abbrev dG:=h b9 eL
abbrev g9:=c g8 c6
abbrev dH:=T 1 aY g9
abbrev Lc:=g aH dH
abbrev vW:=h bY c6
abbrev pmU:=g vW vW
abbrev pmV:=l aQ pmU
abbrev Cb:=c lF aX
abbrev Ld:=g aA Cb
abbrev Le:=h b9 B5
lemma Cc:Aug 1 2 12 0 6 9 0:=matrix_leaf (by decide)
abbrev pmW:=f Cc g5
abbrev Cd:=c cX pmW
lemma pmX:Aug 1 2 11 0 18 2 0:=matrix_leaf (by decide)
abbrev pmY:=c cB (f pmX pmX)
abbrev pmZ:=l pkU (t dH dH)
abbrev pQ:=u aR u6
lemma pR:Aug 1 4 6 0 16 2 0:=matrix_leaf (by decide)
lemma pm0:Aug 1 4 6 1 15 0 0:=matrix_leaf (by decide)
abbrev pm1:=B 2 pR (B 1 pm0 pm0)
abbrev vX:=d vG vG
abbrev Lf:=f vX vX
lemma Ce:Aug 1 9 9 0 36 0 5:=matrix_leaf (by decide)
lemma lM:Aug 1 6 9 0 27 0 3:=matrix_leaf (by decide)
abbrev cY:=c K1 a9
abbrev hA:=e cY cY
abbrev cZ:=e cY hA
abbrev Cf:=d cZ cZ
abbrev pS:=f a5 a5
abbrev Lg:=d lM lM
abbrev Lh:=T 1 aH d3
abbrev lN:=T 2 kU oU
abbrev Li:=c lN aJ
abbrev pT:=G 3 aC lG
abbrev Lj:=G 3 aC pT
abbrev bU:=c aI aI
abbrev eT:=c fC aI
lemma lO:Aug 1 3 5 0 5 0 2:=matrix_leaf (by decide)
abbrev vY:=d lO lO
abbrev hB:=f lO vY
abbrev dI:=S 0 hB hB
abbrev fO:=b 0 gQ g3
abbrev Cg:=c fO cG
abbrev pU:=c dI Cg
abbrev bJ:=Y 3 0 0 eN (U aG)
abbrev pm2:=i bJ bJ
abbrev bV:=T 0 aJ aJ
abbrev i2:=c gR b0
abbrev Ch:=e eN bJ
abbrev vZ:=d aK aK
lemma rcD:Aug 1 6 7 0 0 7 0:=matrix_leaf (by decide)
lemma rcE:Aug 1 6 7 0 0 0 6:=matrix_leaf (by decide)
abbrev lP:=d rcD rcE
abbrev fP:=u bA bS
abbrev bK:=u bA fP
abbrev v0:=d o2 o2
abbrev Lk:=f v0 v0
lemma Ci:Aug 1 4 12 0 24 0 2:=matrix_leaf (by decide)
abbrev pm3:=d B7 Ci
abbrev Ll:=f b2 oO
lemma pm4:Aug 1 2 4 0 6 1 0:=matrix_leaf (by decide)
abbrev dJ:=H 0 dC (f pm4 pm4)
abbrev pm5:=i dJ dJ
abbrev i3:=E 1 oW d1
abbrev pV:=t lO i3
abbrev pm6:=F 1 pV pV
abbrev pm7:=l aM pm6
abbrev Cj:=i iS a0
abbrev pm8:=d plY plY
abbrev pm9:=d pm8 pm8
lemma v1:Aug 1 5 11 0 33 0 2:=matrix_leaf (by decide)
abbrev Ck:=d v1 v1
abbrev pnA:=d v1 Ck
lemma pnB:Aug 1 6 22 0 0 22 0:=matrix_leaf (by decide)
lemma pnC:Aug 1 6 22 0 0 0 6:=matrix_leaf (by decide)
abbrev pnD:=f a4 a4
abbrev Lm:=h a4 pnD
abbrev pnE:=H 0 g0 g0
lemma rcF:Aug 1 5 9 0 0 0 5:=matrix_leaf (by decide)
lemma pnF:Aug 1 5 9 0 0 9 0:=matrix_leaf (by decide)
abbrev lQ:=d rcF pnF
abbrev lR:=c lQ k0
lemma rcG:Aug 1 5 18 0 36 0 3:=matrix_leaf (by decide)
lemma lS:Aug 1 5 9 0 18 0 3:=matrix_leaf (by decide)
lemma pnG:Aug 1 6 10 0 18 7 0:=matrix_leaf (by decide)
abbrev pnH:=d cQ cQ
abbrev pnI:=p g8 Bo
abbrev pnJ:=c aT aT
abbrev pnK:=c d1 aY
abbrev v2:=f K7 pN
abbrev Cl:=i v2 v2
lemma pnL:Aug 1 4 13 0 13 0 3:=matrix_leaf (by decide)
lemma pnM:Aug 1 2 30 0 0 30 0:=matrix_leaf (by decide)
abbrev aE:=p aC bU
abbrev pnN:=c aE aE
abbrev hC:=p aC pnN
abbrev hD:=f cQ aA
abbrev bL:=h a1 cY
lemma Ln:Aug 1 3 12 0 24 0 1:=matrix_leaf (by decide)
lemma pnO:Aug 1 3 12 0 24 4 0:=matrix_leaf (by decide)
abbrev lT:=d Ln pnO
lemma i4:Aug 1 3 9 0 6 7 0:=matrix_leaf (by decide)
lemma fQ:Aug 1 3 9 0 15 4 0:=matrix_leaf (by decide)
lemma Lo:Aug 1 3 7 0 14 0 1:=matrix_leaf (by decide)
abbrev Cm:=d Lo Lo
abbrev i5:=c b3 b3
abbrev pnP:=f i5 i5
abbrev hE:=f bL dF
lemma Cn:Aug 1 3 12 0 21 5 0:=matrix_leaf (by decide)
abbrev Lp:=c bU bU
abbrev i6:=p aC Lp
abbrev fR:=c lF b0
abbrev Cp:=g aW fR
abbrev Cq:=T 1 aH dH
abbrev Cr:=c aS dW
abbrev Cs:=k aA Bv
abbrev pW:=c uN eO
lemma pnQ:Aug 1 2 13 0 20 3 0:=matrix_leaf (by decide)
abbrev hF:=f dT dC
abbrev i7:=S 0 pk3 aJ
abbrev d7:=c g8 bE
abbrev Ct:=T 1 aJ d7
abbrev pX:=c aI aX
abbrev v3:=r oY oY
abbrev v4:=u aR k0
abbrev pnR:=g aS fH
abbrev pnS:=u bY aA
abbrev Lq:=g aW pnS
abbrev pY:=c u1 aX
abbrev pnT:=g aA pY
lemma pnU:Aug 1 5 10 0 20 0 3:=matrix_leaf (by decide)
abbrev pnV:=d pR pR
lemma hG:Aug 1 3 6 0 3 5 0:=matrix_leaf (by decide)
abbrev pnW:=q hG (n hG b5)
abbrev Lr:=Z 12 0 0 (U (V (U d0))) (V (U pL))
abbrev Cu:=O 1 Bn g7
abbrev pnX:=c bR bR
lemma pnY:Aug 1 10 10 0 70 0 3:=matrix_leaf (by decide)
abbrev pnZ:=d pnY pnY
lemma Cv:Aug 1 2 21 0 12 15 0:=matrix_leaf (by decide)
abbrev v5:=l BE (r dH dH)
abbrev Cw:=h Cv (h Cv (h Cv Cr))
lemma Ls:Aug 1 5 8 0 25 3 0:=matrix_leaf (by decide)
lemma i8:Aug 1 2 8 0 6 5 0:=matrix_leaf (by decide)
abbrev lU:=h dT a0
abbrev d8:=h bO aJ
abbrev v6:=h c8 d8
lemma pn0:Aug 1 3 21 0 9 18 0:=matrix_leaf (by decide)
abbrev pn1:=u uM aC
abbrev pZ:=Z 3 0 0 (V pkV) (V (U pn1))
abbrev pn2:=i pZ pZ
lemma Lt:Aug 1 4 7 0 21 0 1:=matrix_leaf (by decide)
abbrev hH:=d Lt Lt
abbrev lV:=e cW cW
abbrev Cx:=i lV lV
abbrev lW:=p cW Cx
abbrev pn3:=H 0 pZ pl6
abbrev pn4:=f vK vK
lemma pn5:Aug 1 4 9 0 27 0 1:=matrix_leaf (by decide)
abbrev pn6:=d pn5 pn5
abbrev v7:=i cZ cZ
abbrev Cy:=u a1 v7
lemma pn7:Aug 1 5 10 0 20 6 0:=matrix_leaf (by decide)
abbrev Cz:=f kV Kc
abbrev v8:=e hA hA
abbrev Lu:=O 0 a1 v8
lemma v9:Aug 1 6 6 0 18 0 3:=matrix_leaf (by decide)
abbrev CA:=Z 1 0 0 (U (V k2)) dC
abbrev pn8:=u Ka bP
abbrev pn9:=e cG cG
abbrev lX:=Z 3 0 0 (V (U aD)) (U (V (U aD)))
abbrev wA:=u c3 lX
abbrev Lv:=h vQ wA
abbrev i9:=c bK aW
abbrev Lw:=c i9 bD
abbrev p0:=c KP aA
abbrev CB:=S 0 a5 aH
abbrev Lx:=c bQ aH
abbrev CC:=c Lx cD
lemma CD:Aug 1 3 10 0 10 0 2:=matrix_leaf (by decide)
abbrev Ly:=d CD CD
lemma wB:Aug 1 3 11 0 11 0 2:=matrix_leaf (by decide)
abbrev poA:=d wB wB
abbrev CE:=d c3 c3
lemma CF:Aug 1 3 4 0 4 0 2:=matrix_leaf (by decide)
lemma CG:Aug 1 3 12 0 12 0 2:=matrix_leaf (by decide)
abbrev poB:=d CG CG
abbrev lY:=f o2 v0
abbrev poC:=h bK lY
lemma p1:Aug 1 5 13 0 26 0 3:=matrix_leaf (by decide)
abbrev poD:=d p1 (d p1 p1)
lemma CH:Aug 1 3 8 0 15 3 0:=matrix_leaf (by decide)
abbrev p2:=d CH CH
abbrev Lz:=f p2 p2
lemma LA:Aug 1 8 13 0 39 0 5:=matrix_leaf (by decide)
abbrev jA:=h iW cX
abbrev poE:=h b9 (h b9 Le)
abbrev CI:=B 1 o7 o7
abbrev poF:=D 2 CI CI
abbrev CJ:=f dF dF
abbrev poG:=h bL CJ
abbrev poH:=O 0 dF poG
lemma LB:Aug 1 6 10 0 0 10 0:=matrix_leaf (by decide)
lemma rcH:Aug 1 6 10 0 0 0 6:=matrix_leaf (by decide)
lemma LC:Aug 1 8 8 0 40 0 3:=matrix_leaf (by decide)
abbrev poI:=u eO (O 0 eO bT)
lemma LD:Aug 1 3 5 0 10 0 1:=matrix_leaf (by decide)
abbrev wC:=d LD LD
abbrev poJ:=f (c i3 wC) pnH
lemma lZ:Aug 1 3 7 0 9 4 0:=matrix_leaf (by decide)
abbrev LF:=f lZ bS
lemma LG:Aug 1 7 9 0 36 0 3:=matrix_leaf (by decide)
abbrev LH:=d LG LG
lemma LI:Aug 1 6 14 0 0 14 0:=matrix_leaf (by decide)
lemma CK:Aug 1 6 14 0 0 0 6:=matrix_leaf (by decide)
abbrev p3:=f aE aE
abbrev LJ:=h aE p3
abbrev poK:=d CK LJ
lemma LK:Aug 1 2 13 0 10 8 0:=matrix_leaf (by decide)
lemma l0:Aug 1 4 6 0 12 0 2:=matrix_leaf (by decide)
abbrev l1:=d vH l0
abbrev l2:=u bY a2
abbrev wD:=c l2 fP
abbrev wE:=c bC aB
abbrev fS:=S 0 eQ dC
abbrev poL:=i fI bJ
abbrev poM:=p K9 bP
abbrev poN:=e fS poM
abbrev poO:=h c8 b3
abbrev poP:=c lG bS
abbrev eU:=d l0 l0
abbrev poQ:=d Ci Ci
lemma poR:Aug 1 10 10 0 30 0 7:=matrix_leaf (by decide)
abbrev poS:=d poR poR
abbrev fT:=e aS aS
abbrev poT:=i (L 5 aR o3) uP
abbrev poU:=w fT poT
lemma rcI:Aug 1 2 21 0 16 13 0:=matrix_leaf (by decide)
abbrev poV:=i pQ pQ
abbrev poW:=p poV (d B6 B6)
abbrev LL:=i plR plR
lemma poX:Aug 1 10 21 0 105 0 5:=matrix_leaf (by decide)
abbrev CL:=c fK fK
abbrev l3:=S 0 CL cA
abbrev LM:=k a2 gR
abbrev wF:=i a2 a2
abbrev CM:=c wF wF
lemma jB:Aug 1 2 7 1 6 0 0:=matrix_leaf (by decide)
abbrev poY:=f jB bH
abbrev CN:=T 1 aJ poY
abbrev LN:=F 1 iX iX
abbrev poZ:=G 2 aC LN
abbrev bM:=u bA b0
abbrev po0:=u bY aI
abbrev l4:=g aX po0
lemma po1:Aug 1 2 13 0 24 1 0:=matrix_leaf (by decide)
abbrev jC:=f KT KT
abbrev fU:=S 0 kU aY
abbrev wG:=T 0 aJ fU
lemma po2:Aug 1 2 7 0 14 0 0:=matrix_leaf (by decide)
abbrev po3:=f po2 po2
abbrev d9:=c cW po3
abbrev LO:=u bA bU
abbrev p4:=k aD dU
abbrev po4:=c p4 bS
lemma rcJ:Aug 1 5 7 0 0 0 5:=matrix_leaf (by decide)
lemma CO:Aug 1 5 7 0 0 7 0:=matrix_leaf (by decide)
abbrev jD:=d rcJ CO
abbrev LP:=c aK jD
lemma po5:Aug 1 2 14 0 0 14 0:=matrix_leaf (by decide)
abbrev jE:=h po5 (h rbG aE)
abbrev CP:=T 0 kU kU
abbrev p5:=h dT CP
abbrev wH:=S 0 iX bE
abbrev l5:=c bZ bZ
abbrev jF:=S 0 l5 a6
abbrev wI:=c bJ bJ
abbrev LQ:=f d2 aG
abbrev jG:=h Ka bB
abbrev fV:=c jG jG
abbrev hI:=c b0 b0
abbrev l6:=u bA aQ
abbrev p6:=c l6 aB
lemma LR:Aug 1 5 7 0 21 0 2:=matrix_leaf (by decide)
abbrev po6:=d LR LR
abbrev LS:=d LR po6
abbrev hJ:=f dV dV
abbrev po7:=c hJ hJ
lemma wJ:Aug 1 6 10 0 30 5 0:=matrix_leaf (by decide)
lemma CQ:Aug 1 6 10 0 30 0 3:=matrix_leaf (by decide)
abbrev po8:=m aG fI
abbrev LU:=s bT po8
lemma p7:Aug 1 6 15 0 45 0 3:=matrix_leaf (by decide)
abbrev po9:=e bS bS
lemma l7:Aug 1 4 5 0 5 0 3:=matrix_leaf (by decide)
abbrev LV:=d l7 l7
abbrev ppA:=d l7 LV
abbrev LW:=c ppA ppA
lemma p8:Aug 1 4 11 0 11 0 3:=matrix_leaf (by decide)
abbrev CR:=d p8 p8
abbrev ppB:=d p8 CR
abbrev ppC:=H 0 pN pN
lemma eA:Aug 1 2 13 0 13 0 1:=matrix_leaf (by decide)
abbrev p9:=f eA eA
lemma ppD:Aug 1 2 26 0 26 0 1:=matrix_leaf (by decide)
abbrev CS:=f ppD ppD
abbrev aN:=f BR BR
abbrev ppE:=c dV aN
lemma CT:Aug 1 5 15 0 30 0 3:=matrix_leaf (by decide)
lemma LX:Aug 1 5 6 0 6 0 4:=matrix_leaf (by decide)
abbrev LY:=E 1 Bm g8
lemma LZ:Aug 1 5 10 0 30 4 0:=matrix_leaf (by decide)
lemma ppF:Aug 1 4 10 0 8 8 0:=matrix_leaf (by decide)
abbrev ppG:=H 2 jG (B 1 d4 d4)
abbrev wK:=n l0 plZ
abbrev L0:=q vH wK
lemma CU:Aug 1 4 6 0 4 5 0:=matrix_leaf (by decide)
abbrev l8:=H 0 g2 g2
abbrev qA:=O 0 aZ pN
lemma ppH:Aug 1 5 26 0 52 0 3:=matrix_leaf (by decide)
abbrev ppI:=d ppH ppH
abbrev qB:=S 0 aJ a6
abbrev qC:=c eN a6
abbrev wL:=c aI bF
abbrev l9:=c bC aI
abbrev L1:=c bM bM
abbrev L2:=c pX L1
lemma rcK:Aug 1 5 8 0 16 0 3:=matrix_leaf (by decide)
lemma L3:Aug 1 5 6 0 0 0 5:=matrix_leaf (by decide)
abbrev hK:=i aK (d L3 L3)
abbrev ppJ:=w (f cB cB) poT
lemma L4:Aug 1 4 7 0 14 0 2:=matrix_leaf (by decide)
abbrev jH:=d L4 L4
abbrev mA:=f eO eO
abbrev ppK:=i mA mA
lemma L5:Aug 1 2 14 0 14 0 1:=matrix_leaf (by decide)
abbrev eV:=f L5 L5
lemma rcL:Aug 1 3 26 0 0 0 3:=matrix_leaf (by decide)
lemma rcM:Aug 1 3 26 0 0 26 0:=matrix_leaf (by decide)
abbrev qD:=d rcL rcM
abbrev wM:=c CP a6
abbrev mB:=c aJ a5
lemma rcN:Aug 1 4 6 0 0 6 0:=matrix_leaf (by decide)
lemma rcO:Aug 1 4 6 0 0 0 4:=matrix_leaf (by decide)
abbrev eB:=d rcN rcO
abbrev fW:=h b2 dC
abbrev aO:=e CP CP
abbrev qE:=p fW aO
lemma rcP:Aug 1 4 26 0 0 26 0:=matrix_leaf (by decide)
lemma rcQ:Aug 1 4 26 0 0 0 4:=matrix_leaf (by decide)
abbrev mC:=h dS aW
lemma rcR:Aug 1 9 10 0 0 0 9:=matrix_leaf (by decide)
lemma rcS:Aug 1 9 10 0 0 10 0:=matrix_leaf (by decide)
abbrev L6:=f kT kT
abbrev mD:=c uN cW
lemma CV:Aug 1 2 26 0 26 13 0:=matrix_leaf (by decide)
abbrev CW:=c l2 bM
lemma rcT:Aug 1 3 27 0 27 0 2:=matrix_leaf (by decide)
abbrev b7:=c fJ aB
lemma rcU:Aug 1 5 13 0 0 0 5:=matrix_leaf (by decide)
lemma rcV:Aug 1 5 13 0 0 13 0:=matrix_leaf (by decide)
abbrev CX:=d rcU rcV
abbrev fX:=h eA mD
abbrev qF:=h eA fX
abbrev qG:=h eA qF
abbrev wN:=h eA qG
abbrev ppL:=h eA wN
abbrev L7:=h eA ppL
abbrev CY:=t CF cL
abbrev mE:=f o2 bK
abbrev L8:=f vG b0
abbrev hL:=f c3 aD
abbrev jI:=h cF b6
abbrev qH:=h rbB bB
abbrev qI:=f qH qH
abbrev wO:=h po5 aE
abbrev eC:=h bO aX
abbrev L9:=d eC eC
abbrev wP:=f eM eM
abbrev mF:=f aI aI
abbrev jJ:=O 3 bB iU
abbrev wQ:=L 3 BN jJ
lemma wR:Aug 1 5 10 0 35 3 0:=matrix_leaf (by decide)
lemma cH:Aug 1 2 15 0 15 0 1:=matrix_leaf (by decide)
abbrev Ma:=f g1 g1
abbrev eD:=c cW Ma
abbrev cI:=h cH eD
abbrev fY:=h cH cI
abbrev qJ:=h cH fY
abbrev CZ:=h cH qJ
abbrev ppM:=h cH CZ
lemma qK:Aug 1 3 15 0 30 0 1:=matrix_leaf (by decide)
lemma mG:Aug 1 3 15 0 30 5 0:=matrix_leaf (by decide)
abbrev ppN:=d mG mG
abbrev fZ:=f mG ppN
abbrev C0:=h qK fZ
abbrev ppO:=h qK C0
lemma ppP:Aug 1 2 14 0 24 2 0:=matrix_leaf (by decide)
abbrev ppQ:=c eM eM
abbrev mH:=t iQ iS
abbrev Mb:=O 1 iQ mH
abbrev Mc:=O 0 Mb qI
abbrev ppR:=c fV fV
abbrev mI:=u aR cR
abbrev Md:=u aR mI
abbrev qL:=c qH qH
abbrev hM:=i a3 a3
abbrev dK:=u aR hM
abbrev jK:=p a3 dK
abbrev f0:=h dS aH
abbrev C1:=h f0 dI
abbrev hN:=m aI o1
lemma mJ:Aug 1 4 4 0 4 0 3:=matrix_leaf (by decide)
abbrev wS:=d mJ mJ
abbrev mK:=f wS wS
abbrev qM:=Z 4 0 0 (U (V (U mJ))) (V mK)
abbrev ppS:=H 0 jI qM
abbrev wT:=d l7 b4
abbrev C2:=f l7 wT
abbrev qN:=c C2 (f gW gW)
lemma ppT:Aug 1 2 12 0 24 0 0:=matrix_leaf (by decide)
lemma rcW:Aug 1 4 28 0 0 28 0:=matrix_leaf (by decide)
abbrev jL:=H 0 aD aD
abbrev Me:=G 3 jL jJ
lemma rcX:Aug 1 4 5 0 4 4 0:=matrix_leaf (by decide)
abbrev Mf:=f i3 vY
abbrev mL:=a 0 o5 cM
lemma rcY:Aug 1 5 12 0 15 9 0:=matrix_leaf (by decide)
lemma rcZ:Aug 1 5 6 0 0 6 0:=matrix_leaf (by decide)
abbrev mM:=d L3 rcZ
abbrev qO:=c aK mM
abbrev C3:=d rcY qO
lemma rc0:Aug 1 5 12 0 0 0 5:=matrix_leaf (by decide)
lemma rc1:Aug 1 5 12 0 0 12 0:=matrix_leaf (by decide)
abbrev ppU:=d rc0 rc1
abbrev C4:=h Kj uV
lemma ppV:Aug 1 5 7 0 28 0 1:=matrix_leaf (by decide)
abbrev ppW:=p pA (d ppV ppV)
abbrev ppX:=p (h o7 b6) BO
abbrev C5:=d dA dA
abbrev Mg:=d dA C5
lemma C6:Aug 1 2 7 0 6 4 0:=matrix_leaf (by decide)
abbrev Mh:=S 0 oU bE
abbrev Mi:=y C6 Mh
lemma wU:Aug 1 6 6 0 0 0 6:=matrix_leaf (by decide)
abbrev C7:=h aI mF
abbrev ppY:=d wU C7
lemma rc2:Aug 1 3 8 0 3 7 0:=matrix_leaf (by decide)
lemma jM:Aug 1 3 5 0 3 4 0:=matrix_leaf (by decide)
abbrev C8:=n jM Bx
abbrev Mj:=m cF C8
lemma rc3:Aug 1 2 26 0 0 0 2:=matrix_leaf (by decide)
abbrev ppZ:=c aM pI
lemma rc4:Aug 1 5 15 0 45 0 2:=matrix_leaf (by decide)
abbrev Mk:=p aQ kX
abbrev pp0:=c kX Mk
lemma pp1:Aug 1 4 4 0 0 0 4:=matrix_leaf (by decide)
abbrev Ml:=W 0 pp1 pp1
abbrev pp2:=p fW Ml
abbrev pp3:=g eU pp2
lemma pp4:Aug 1 4 13 0 26 0 2:=matrix_leaf (by decide)
abbrev Mm:=d pp4 pp4
abbrev C9:=e mD mD
abbrev dL:=e cW lV
abbrev pp5:=d oR dL
abbrev mN:=i dB dB
abbrev pp6:=c mN LF
abbrev Mn:=W 0 c3 c3
abbrev qP:=f LD wC
abbrev qQ:=u Mn qP
abbrev qR:=e l6 l6
abbrev wV:=s aX eP
abbrev Da:=c pL pL
lemma rc5:Aug 1 3 9 0 0 0 3:=matrix_leaf (by decide)
abbrev a7:=d rc5 rb4
abbrev Mo:=c a0 a7
abbrev pp7:=c C7 C7
abbrev pp8:=s vI hN
lemma rc6:Aug 1 6 9 0 0 9 0:=matrix_leaf (by decide)
lemma rc7:Aug 1 6 9 0 0 0 6:=matrix_leaf (by decide)
abbrev pp9:=d rc6 rc7
abbrev pqA:=p eC pp9
lemma Db:Aug 1 6 8 0 24 4 0:=matrix_leaf (by decide)
abbrev pqB:=O 0 bO wF
lemma pqC:Aug 1 6 26 0 78 0 3:=matrix_leaf (by decide)
lemma Mp:Aug 1 6 14 0 42 0 3:=matrix_leaf (by decide)
abbrev Mq:=p eQ hJ
abbrev qS:=d mJ aO
abbrev Dc:=H 0 qS qS
abbrev Mr:=d dE dE
lemma pqD:Aug 1 3 13 0 26 0 1:=matrix_leaf (by decide)
abbrev pqE:=d pqD pqD
abbrev wW:=i bZ bZ
abbrev mO:=i wW wW
lemma rc8:Aug 1 3 18 0 36 0 1:=matrix_leaf (by decide)
abbrev Ms:=c (c BT cW) (f pnQ pnQ)
abbrev pqF:=u bA aE
abbrev Mt:=c kY a2
lemma pqG:Aug 1 3 7 0 3 6 0:=matrix_leaf (by decide)
abbrev hO:=i vI vI
abbrev hP:=f d8 d8
abbrev pqH:=f bP bP
lemma Dd:Aug 1 4 12 0 12 9 0:=matrix_leaf (by decide)
lemma De:Aug 1 4 12 0 12 0 3:=matrix_leaf (by decide)
abbrev Df:=d De De
lemma rc9:Aug 1 5 14 0 28 0 3:=matrix_leaf (by decide)
lemma rdA:Aug 1 4 10 0 0 10 0:=matrix_leaf (by decide)
lemma Mu:Aug 1 4 10 0 0 0 4:=matrix_leaf (by decide)
abbrev qT:=d rdA Mu
abbrev Dg:=h dS qT
abbrev Mv:=h c8 eC
lemma pqI:Aug 1 2 10 0 16 2 0:=matrix_leaf (by decide)
abbrev Mw:=r d3 d3
abbrev pqJ:=l gV Mw
lemma Dh:Aug 1 6 10 0 12 8 0:=matrix_leaf (by decide)
abbrev qU:=S 0 dB dB
abbrev jN:=h d8 qU
abbrev pqK:=f jN jN
abbrev qV:=f l6 l6
abbrev pqL:=h hG qV
abbrev pqM:=H 0 pqL pqL
abbrev Di:=O 3 cE hN
abbrev dM:=f aF cB
lemma rdB:Aug 1 3 8 0 0 0 3:=matrix_leaf (by decide)
abbrev aP:=d rdB rb2
abbrev Mx:=c a2 aP
lemma pqN:Aug 1 6 7 0 6 6 0:=matrix_leaf (by decide)
abbrev pqO:=p a3 jD
lemma rdC:Aug 1 5 15 0 0 0 5:=matrix_leaf (by decide)
lemma rdD:Aug 1 5 15 0 0 15 0:=matrix_leaf (by decide)
abbrev Dj:=i b4 b4
abbrev My:=p a3 Dj
abbrev Mz:=f a3 a3
abbrev pqP:=p Mz aM
abbrev pqQ:=u a3 pqP
abbrev pqR:=f uO vZ
abbrev mP:=p a9 dZ
abbrev Dk:=f a0 a0
abbrev Dl:=f bF bF
abbrev MA:=f dR dR
abbrev mQ:=c qU cG
abbrev wX:=c bJ eM
abbrev pqS:=d Ci wX
abbrev qW:=O 0 bH dL
lemma MB:Aug 1 2 6 0 2 5 0:=matrix_leaf (by decide)
abbrev Dm:=E 1 MB l2
abbrev pqT:=E 1 MB Dm
abbrev pqU:=E 1 Bu bQ
lemma mR:Aug 1 4 6 0 18 0 1:=matrix_leaf (by decide)
abbrev jO:=d mR mA
abbrev jP:=c aD aP
abbrev mS:=i aM aM
abbrev Dn:=i mS mS
abbrev Do:=g i3 i3
lemma pqV:Aug 1 3 10 0 12 6 0:=matrix_leaf (by decide)
abbrev MC:=k bB gR
abbrev Dp:=q pqV MC
abbrev MD:=q Do Dp
abbrev Dq:=f fK fK
abbrev mT:=m oS b5
abbrev pqW:=k qT (k Dq mT)
abbrev pqX:=e cU cU
abbrev Dr:=h b2 bE
abbrev Ds:=i Dr cC
abbrev wY:=S 0 g9 aJ
abbrev Dt:=d LB rcH
abbrev Du:=i b5 d8
abbrev pqY:=k Dt (G 3 cP Du)
abbrev Dv:=g aS dH
abbrev ME:=g aS d3
abbrev qX:=O 0 eQ fF
lemma pqZ:Aug 1 10 21 0 140 7 0:=matrix_leaf (by decide)
abbrev f1:=c BP aB
lemma MF:Aug 1 10 20 0 100 0 5:=matrix_leaf (by decide)
abbrev pq0:=d MF MF
abbrev MG:=p a3 u7
abbrev wZ:=c bD a4
lemma pq1:Aug 1 5 20 0 60 0 2:=matrix_leaf (by decide)
lemma rdE:Aug 1 4 8 0 0 8 0:=matrix_leaf (by decide)
lemma rdF:Aug 1 4 8 0 0 0 4:=matrix_leaf (by decide)
abbrev qY:=d rdE rdF
abbrev MH:=h g1 qY
abbrev pq2:=h eA C9
lemma MI:Aug 1 3 21 0 27 12 0:=matrix_leaf (by decide)
abbrev hQ:=f a2 a2
abbrev pq3:=k hQ vF
abbrev MJ:=f f0 f0
abbrev qZ:=H 0 cC cC
abbrev q0:=d d4 jG
abbrev pq4:=L 1 mH q0
abbrev MK:=p oU aD
abbrev pq5:=l mL (y jM (D 2 jM (D 2 lO MK)))
lemma pq6:Aug 1 3 10 0 20 0 1:=matrix_leaf (by decide)
abbrev ML:=d pq6 pq6
abbrev q1:=h g1 aN
abbrev pq7:=g ML (c LY q1)
lemma MM:Aug 1 5 10 0 40 0 1:=matrix_leaf (by decide)
abbrev jQ:=i aO aO
abbrev pq8:=g (d MM MM) (p pnI (h g1 jQ))
lemma pq9:Aug 1 6 11 0 48 3 0:=matrix_leaf (by decide)
lemma MN:Aug 1 2 22 0 22 0 1:=matrix_leaf (by decide)
lemma q2:Aug 1 2 22 0 22 11 0:=matrix_leaf (by decide)
abbrev hR:=f MN q2
abbrev prA:=d pqC pqC
abbrev prB:=g pY pY
abbrev prC:=c cL bS
abbrev jR:=i Ll cC
abbrev MO:=c jR mO
abbrev f2:=g gW (h c8 aX)
abbrev Dw:=c u1 bM
lemma rdG:Aug 1 4 22 0 44 11 0:=matrix_leaf (by decide)
abbrev hS:=p aC bF
abbrev prD:=c hS dR
lemma MP:Aug 1 5 7 0 10 5 0:=matrix_leaf (by decide)
lemma prE:Aug 1 6 7 0 18 4 0:=matrix_leaf (by decide)
lemma w0:Aug 1 2 7 0 4 5 0:=matrix_leaf (by decide)
abbrev q3:=T 1 c6 Ll
abbrev mU:=E 1 w0 q3
abbrev prF:=g BX fR
abbrev MQ:=c l9 l9
lemma rdH:Aug 1 2 22 0 14 15 0:=matrix_leaf (by decide)
abbrev Dx:=c eL eL
abbrev MR:=f fL fL
abbrev prG:=c fR aL
abbrev prH:=d pmF kX
lemma MS:Aug 1 9 11 0 45 6 0:=matrix_leaf (by decide)
abbrev a8:=S 0 a6 a6
abbrev prI:=c a8 eV
abbrev mV:=f cH cH
lemma MT:Aug 1 4 14 0 28 0 2:=matrix_leaf (by decide)
abbrev MU:=e aE (d MT MT)
abbrev mW:=h bH lV
abbrev Dy:=i mW mW
abbrev prJ:=p bI Dy
abbrev Dz:=e bI bI
abbrev q4:=O 0 bH Dz
abbrev q5:=u bH qW
abbrev MV:=u bH q5
abbrev w1:=b 0 gS aJ
abbrev eW:=S 0 w1 aN
abbrev DA:=c dU a0
abbrev f3:=k bM DA
abbrev MW:=c bS aP
abbrev prK:=e MW MW
abbrev prL:=c Le Le
lemma prM:Aug 1 2 11 1 10 0 0:=matrix_leaf (by decide)
lemma MX:Aug 1 5 11 0 0 0 5:=matrix_leaf (by decide)
lemma rdI:Aug 1 5 11 0 0 11 0:=matrix_leaf (by decide)
abbrev DB:=d MX rdI
lemma MY:Aug 1 2 8 0 2 7 0:=matrix_leaf (by decide)
lemma MZ:Aug 1 4 8 0 24 0 1:=matrix_leaf (by decide)
lemma M0:Aug 1 4 8 0 24 2 0:=matrix_leaf (by decide)
abbrev prN:=d MZ M0
abbrev f4:=S 0 d7 a6
abbrev M1:=S 0 aZ bE
abbrev DC:=T 1 a6 M1
abbrev eE:=S 0 fU aN
abbrev prO:=c aZ bE
abbrev q6:=T 1 a6 prO
abbrev w2:=g eV q6
abbrev prP:=c b0 a7
lemma DD:Aug 1 3 22 0 33 11 0:=matrix_leaf (by decide)
lemma w3:Aug 1 4 22 0 22 0 3:=matrix_leaf (by decide)
lemma prQ:Aug 1 2 11 0 16 3 0:=matrix_leaf (by decide)
abbrev prR:=f prQ prQ
abbrev eX:=c prR (c a9 BT)
abbrev prS:=c kY aB
abbrev DE:=c wA mN
lemma M2:Aug 1 2 22 1 21 0 0:=matrix_leaf (by decide)
abbrev DF:=i cC cC
abbrev DG:=c jR DF
abbrev prT:=e fU fU
abbrev prU:=e a8 a8
abbrev prV:=d Mp Mp
lemma rdJ:Aug 1 4 11 0 0 11 0:=matrix_leaf (by decide)
lemma rdK:Aug 1 4 11 0 0 0 4:=matrix_leaf (by decide)
abbrev DH:=d rdJ rdK
abbrev DI:=c Bw aJ
abbrev M3:=c dG dG
lemma prW:Aug 1 2 22 0 18 13 0:=matrix_leaf (by decide)
abbrev M4:=c kW aT
abbrev mX:=c pnS aL
abbrev w4:=c fH dW
lemma prX:Aug 1 2 15 0 20 5 0:=matrix_leaf (by decide)
abbrev DJ:=f prX prX
lemma prY:Aug 1 2 6 0 10 1 0:=matrix_leaf (by decide)
abbrev prZ:=f prY prY
abbrev jS:=c prZ iW
abbrev M5:=c DJ jS
lemma eY:Aug 1 2 8 1 7 0 0:=matrix_leaf (by decide)
abbrev pr0:=f eY BR
abbrev DK:=T 1 a6 pr0
abbrev q7:=O 0 b2 wW
lemma DL:Aug 1 2 30 0 30 0 1:=matrix_leaf (by decide)
lemma w5:Aug 1 2 30 0 30 15 0:=matrix_leaf (by decide)
abbrev w6:=f DL w5
abbrev M6:=f w6 M5
abbrev M7:=c (h jB a6) aB
abbrev M8:=E 1 i8 M1
abbrev jT:=p iX a0
abbrev DM:=E 1 lL jT
abbrev pr1:=c cL aB
lemma hT:Aug 1 2 14 0 14 7 0:=matrix_leaf (by decide)
abbrev bW:=f L5 hT
abbrev q8:=f bW d9
abbrev pr2:=c gR aX
abbrev DN:=r g9 g9
lemma pr3:Aug 1 3 7 0 15 2 0:=matrix_leaf (by decide)
abbrev w7:=i aG cP
abbrev DO:=c kY fC
abbrev pr4:=E 6 jB (j DO DO)
lemma M9:Aug 1 4 22 0 44 0 2:=matrix_leaf (by decide)
abbrev DP:=O 0 b2 cC
abbrev DQ:=e bM bM
abbrev pr5:=i eP eB
abbrev Na:=l fU (S 1 aZ aZ)
lemma jU:Aug 1 3 15 0 15 10 0:=matrix_leaf (by decide)
lemma mY:Aug 1 3 15 0 15 0 2:=matrix_leaf (by decide)
abbrev Nb:=d jU mY
lemma pr6:Aug 1 6 15 0 60 5 0:=matrix_leaf (by decide)
abbrev Nc:=d pr6 pr6
abbrev pr7:=d dG dG
abbrev Nd:=r aZ aZ
lemma DR:Aug 1 4 14 0 28 7 0:=matrix_leaf (by decide)
abbrev Nf:=d DR MT
abbrev q9:=c dH dW
abbrev jV:=c po0 bF
abbrev mZ:=p iX aI
abbrev rA:=g bF mZ
abbrev w8:=l bS (g Dr Dr)
lemma rB:Aug 1 2 28 0 28 14 0:=matrix_leaf (by decide)
abbrev DS:=f hT hT
abbrev rC:=c DS eD
lemma pr8:Aug 1 2 28 0 14 21 0:=matrix_leaf (by decide)
lemma Ng:Aug 1 4 28 0 56 14 0:=matrix_leaf (by decide)
abbrev eZ:=c cC cC
abbrev Nh:=h g1 eZ
abbrev rD:=c q3 a6
abbrev DT:=p Dr aO
abbrev DU:=t w2 w2
abbrev pr9:=k Bq (i mT aT)
abbrev Ni:=d iV iV
abbrev w9:=f Ni Ni
abbrev Nj:=b 0 vC w9
lemma DV:Aug 1 9 11 0 54 5 0:=matrix_leaf (by decide)
abbrev psA:=d DV DV
abbrev DW:=S 0 dB oP
abbrev psB:=f fC fC
lemma Nk:Aug 1 5 7 0 20 3 0:=matrix_leaf (by decide)
abbrev psC:=d Nk Nk
lemma rdL:Aug 1 3 12 0 18 6 0:=matrix_leaf (by decide)
lemma psD:Aug 1 3 22 0 21 15 0:=matrix_leaf (by decide)
abbrev psE:=g pk4 fR
lemma m0:Aug 1 2 15 0 6 12 0:=matrix_leaf (by decide)
lemma rdM:Aug 1 3 15 0 0 0 3:=matrix_leaf (by decide)
lemma rdN:Aug 1 3 15 0 0 15 0:=matrix_leaf (by decide)
abbrev jW:=d rdM rdN
abbrev psF:=h cH ppM
abbrev psG:=Z 1 0 0 (V (U hL)) (U (V (U hL)))
abbrev psH:=c a0 aP
abbrev Nl:=u iJ uT
abbrev psI:=c Nl Nl
abbrev m1:=f vX b0
abbrev hU:=f bK v0
abbrev psJ:=d lH lH
abbrev rE:=s uN eP
abbrev psK:=c b5 b0
lemma Nm:Aug 1 4 18 0 36 0 2:=matrix_leaf (by decide)
abbrev Nn:=i fW fC
abbrev psL:=f iW iW
abbrev m2:=k aD gR
abbrev f5:=u bA aB
abbrev No:=c m2 f5
abbrev e0:=c bK bK
abbrev psM:=e bK bK
abbrev f6:=g jT jT
abbrev f7:=e fK fK
abbrev DX:=c DP f7
lemma rdO:Aug 1 4 9 0 0 9 0:=matrix_leaf (by decide)
lemma rdP:Aug 1 4 9 0 0 0 4:=matrix_leaf (by decide)
abbrev DY:=d rdO rdP
lemma jX:Aug 1 2 18 0 18 9 0:=matrix_leaf (by decide)
lemma Np:Aug 1 3 18 0 0 0 3:=matrix_leaf (by decide)
abbrev f8:=d Np rb3
abbrev psN:=h jX f8
abbrev DZ:=g DN Ds
abbrev psO:=l fE f6
abbrev hV:=T 1 cA wY
abbrev Nq:=p cW MV
abbrev Nr:=h hT eV
lemma xA:Aug 1 3 7 0 7 0 2:=matrix_leaf (by decide)
abbrev D0:=d xA xA
abbrev D1:=f xA D0
lemma xB:Aug 1 4 14 0 14 0 3:=matrix_leaf (by decide)
lemma xC:Aug 1 3 14 0 21 7 0:=matrix_leaf (by decide)
abbrev Ns:=f xC aE
abbrev psP:=c a5 bG
abbrev Nt:=g dW i7
abbrev psQ:=l f1 f6
abbrev psR:=c fR hI
abbrev Nu:=c c4 L6
lemma rdQ:Aug 1 9 14 0 27 11 0:=matrix_leaf (by decide)
abbrev m3:=e bL bL
abbrev dN:=h a1 bL
abbrev hW:=h a1 dN
abbrev psS:=h a1 hW
abbrev Nv:=h a1 psS
abbrev Nw:=h a1 Nv
abbrev psT:=i m3 Nw
lemma psU:Aug 1 3 14 0 15 9 0:=matrix_leaf (by decide)
abbrev xD:=f bS bS
abbrev Nx:=c wQ xD
abbrev psV:=q lZ pT
lemma Ny:Aug 1 6 6 0 30 0 1:=matrix_leaf (by decide)
lemma psW:Aug 1 9 11 0 66 0 3:=matrix_leaf (by decide)
abbrev psX:=d psW psW
abbrev m4:=m bO mT
abbrev hX:=s aT m4
lemma xE:Aug 1 6 9 0 18 6 0:=matrix_leaf (by decide)
lemma rdR:Aug 1 6 9 0 18 0 4:=matrix_leaf (by decide)
abbrev Nz:=d xE rdR
abbrev m5:=d pD hE
lemma psY:Aug 1 2 8 0 4 6 0:=matrix_leaf (by decide)
abbrev NA:=f psY cT
abbrev psZ:=c d6 d6
lemma ps0:Aug 1 6 9 0 42 2 0:=matrix_leaf (by decide)
abbrev xF:=d vH vH
abbrev NB:=o aJ (y bO KH)
lemma NC:Aug 1 3 23 0 27 14 0:=matrix_leaf (by decide)
lemma rF:Aug 1 3 18 0 27 9 0:=matrix_leaf (by decide)
abbrev jY:=f BF jX
lemma ps1:Aug 1 2 9 0 18 0 0:=matrix_leaf (by decide)
abbrev ps2:=f ps1 ps1
abbrev hY:=c cY ps2
abbrev ps3:=f jY hY
lemma ND:Aug 1 8 9 0 45 0 3:=matrix_leaf (by decide)
abbrev f9:=S 0 aY aJ
abbrev NE:=g f9 i7
abbrev NF:=c K8 aT
lemma NG:Aug 1 5 23 0 65 10 0:=matrix_leaf (by decide)
abbrev D2:=g aL Dw
abbrev rG:=c bI bI
abbrev rH:=c dE dE
lemma ps4:Aug 1 3 23 0 12 19 0:=matrix_leaf (by decide)
lemma c0:Aug 1 2 9 0 6 6 0:=matrix_leaf (by decide)
abbrev ps5:=p d8 qR
abbrev ps6:=h c0 ps5
lemma ps7:Aug 1 8 9 0 48 3 0:=matrix_leaf (by decide)
abbrev ps8:=d ps7 ps7
lemma NH:Aug 1 3 23 0 33 12 0:=matrix_leaf (by decide)
abbrev xG:=c DS d9
abbrev xH:=S 0 wH a6
lemma rI:Aug 1 2 14 0 10 9 0:=matrix_leaf (by decide)
abbrev eF:=p iX a2
abbrev rJ:=c eF bF
abbrev NI:=d o8 KB
abbrev rK:=d o8 (d o8 NI)
lemma NJ:Aug 1 3 5 0 15 0 0:=matrix_leaf (by decide)
abbrev NK:=b 0 iR (f NJ (d NJ NJ))
abbrev ps9:=H 0 NK NK
lemma NL:Aug 1 7 7 0 42 0 1:=matrix_leaf (by decide)
abbrev ptA:=d NL (d NL NL)
lemma NM:Aug 1 3 6 1 10 0 0:=matrix_leaf (by decide)
abbrev NN:=Z 6 0 0 (U (V (U gQ))) (V (U Bo))
abbrev D3:=H 0 hL NN
abbrev ptB:=h NM D3
abbrev xI:=f b3 b3
abbrev xJ:=h b9 (e eL eL)
lemma ptC:Aug 1 6 10 0 48 2 0:=matrix_leaf (by decide)
abbrev D4:=i g7 aQ
abbrev gA:=S 0 poY a6
abbrev ptD:=c f1 cN
abbrev hZ:=h b2 K1
abbrev rL:=g aJ q3
abbrev D5:=c (c fK aN) a8
lemma xK:Aug 1 2 20 0 10 15 0:=matrix_leaf (by decide)
abbrev ptE:=c dM dM
abbrev jZ:=c Bx a2
abbrev xL:=c aQ aQ
abbrev NO:=e jZ xL
lemma m6:Aug 1 5 11 0 25 6 0:=matrix_leaf (by decide)
lemma rM:Aug 1 4 7 0 16 3 0:=matrix_leaf (by decide)
abbrev m7:=e a5 a5
lemma ptF:Aug 1 7 9 0 42 3 0:=matrix_leaf (by decide)
abbrev ptG:=d ptF ptF
abbrev NP:=i m7 ptG
abbrev eG:=h c0 k5
abbrev xM:=h c0 eG
abbrev NQ:=h c0 xM
abbrev NR:=c pY hI
lemma NS:Aug 1 2 12 0 10 7 0:=matrix_leaf (by decide)
abbrev NT:=c jT aX
lemma rdS:Aug 1 3 23 0 0 0 3:=matrix_leaf (by decide)
lemma rdT:Aug 1 3 23 0 0 23 0:=matrix_leaf (by decide)
abbrev NU:=d rdS rdT
lemma ptH:Aug 1 7 11 0 0 0 7:=matrix_leaf (by decide)
lemma rdU:Aug 1 7 11 0 0 11 0:=matrix_leaf (by decide)
abbrev D6:=d ptH rdU
lemma rdV:Aug 1 3 27 0 27 18 0:=matrix_leaf (by decide)
lemma ptI:Aug 1 4 6 0 20 1 0:=matrix_leaf (by decide)
abbrev ptJ:=d ptI ptI
lemma rdW:Aug 1 4 14 0 0 14 0:=matrix_leaf (by decide)
lemma rdX:Aug 1 4 14 0 0 0 4:=matrix_leaf (by decide)
abbrev NV:=d rdW rdX
abbrev ptK:=h hT NV
lemma rN:Aug 1 5 7 0 7 0 4:=matrix_leaf (by decide)
abbrev dO:=d mR mR
abbrev ptL:=i dO aK
abbrev ptM:=l bE lN
lemma rdY:Aug 1 6 18 0 60 8 0:=matrix_leaf (by decide)
abbrev NW:=i bT bT
abbrev xN:=i eP wF
abbrev ptN:=H 0 b6 b6
abbrev ptO:=u aD mN
abbrev NX:=c b5 aX
lemma rdZ:Aug 1 11 12 0 55 7 0:=matrix_leaf (by decide)
abbrev D7:=f aX aX
abbrev NY:=f cS cS
lemma D8:Aug 1 9 23 0 117 10 0:=matrix_leaf (by decide)
lemma D9:Aug 1 2 18 0 6 15 0:=matrix_leaf (by decide)
abbrev Ea:=p lU dD
abbrev ptP:=c l5 l5
lemma ptQ:Aug 1 7 10 0 50 0 2:=matrix_leaf (by decide)
abbrev ptR:=d ptQ ptQ
abbrev ptS:=g aL pr1
abbrev ptT:=g g8 g8
abbrev ptU:=p cW Dy
abbrev ptV:=c CA CA
lemma rd0:Aug 1 3 9 0 3 8 0:=matrix_leaf (by decide)
abbrev gB:=d rd0 hS
abbrev ptW:=c gB gB
lemma e1:Aug 1 3 9 0 12 5 0:=matrix_leaf (by decide)
abbrev ptX:=q e1 Lj
abbrev NZ:=h aG bJ
abbrev N0:=O 0 aG NZ
abbrev Eb:=d CQ wJ
abbrev Ec:=c bT bT
abbrev ptY:=i hZ cC
abbrev ptZ:=g (F 1 fW fW) ptY
lemma Ed:Aug 1 6 8 0 24 0 3:=matrix_leaf (by decide)
abbrev rO:=d Ed Db
lemma N1:Aug 1 5 9 0 30 3 0:=matrix_leaf (by decide)
abbrev m8:=d N1 N1
abbrev pt0:=l jP f6
lemma N2:Aug 1 4 12 0 36 0 1:=matrix_leaf (by decide)
lemma pt1:Aug 1 4 12 0 36 3 0:=matrix_leaf (by decide)
abbrev pt2:=d N2 pt1
abbrev pt3:=d oN oN
lemma xO:Aug 1 5 11 0 20 7 0:=matrix_leaf (by decide)
abbrev rP:=H 0 wA wA
abbrev pt4:=H 0 KJ rP
abbrev rQ:=f lO a3
abbrev N3:=c rQ rQ
abbrev xP:=f oN vX
lemma N4:Aug 1 2 23 0 23 0 1:=matrix_leaf (by decide)
lemma rd1:Aug 1 2 23 0 12 17 0:=matrix_leaf (by decide)
lemma pt5:Aug 1 3 11 0 22 0 1:=matrix_leaf (by decide)
abbrev N5:=d pt5 pt5
abbrev Ee:=S 0 d2 aJ
abbrev pt6:=r Ee Ee
lemma rd2:Aug 1 7 12 0 0 0 7:=matrix_leaf (by decide)
lemma rd3:Aug 1 7 12 0 0 12 0:=matrix_leaf (by decide)
lemma N6:Aug 1 6 14 0 30 9 0:=matrix_leaf (by decide)
abbrev pt7:=s b3 eP
lemma pt8:Aug 1 4 7 0 20 2 0:=matrix_leaf (by decide)
abbrev pt9:=d pt8 pt8
abbrev N7:=d lH psJ
abbrev N8:=e dN dN
abbrev puA:=i bL N8
abbrev gC:=d gZ k5
lemma N9:Aug 1 4 9 0 9 0 3:=matrix_leaf (by decide)
abbrev puB:=L 2 b2 Nd
abbrev puC:=k aO puB
abbrev puD:=n N9 puC
lemma Ef:Aug 1 3 6 0 12 0 1:=matrix_leaf (by decide)
abbrev puE:=d Ef Kv
abbrev puF:=h fG a9
abbrev puG:=c fH f9
lemma rd4:Aug 1 2 24 0 24 0 1:=matrix_leaf (by decide)
lemma rd5:Aug 1 2 24 0 24 12 0:=matrix_leaf (by decide)
abbrev h0:=d N9 dN
lemma rd6:Aug 1 7 9 0 18 0 5:=matrix_leaf (by decide)
abbrev j0:=h a1 m3
abbrev Oa:=e eN eN
abbrev Eg:=O 3 iQ iU
abbrev Ob:=L 3 iQ Eg
abbrev Oc:=L 3 iQ Ob
abbrev Eh:=i CJ CJ
lemma rd7:Aug 1 7 8 0 0 0 7:=matrix_leaf (by decide)
lemma rd8:Aug 1 7 8 0 0 8 0:=matrix_leaf (by decide)
abbrev puH:=d rd7 rd8
abbrev Ei:=h hT rG
abbrev Ej:=T 1 cA i7
abbrev Od:=g cA i7
lemma rd9:Aug 1 7 9 0 0 9 0:=matrix_leaf (by decide)
lemma reA:Aug 1 7 9 0 0 0 7:=matrix_leaf (by decide)
abbrev Ek:=e dF dF
lemma puI:Aug 1 5 14 0 35 7 0:=matrix_leaf (by decide)
abbrev puJ:=S 0 M1 aN
lemma Oe:Aug 1 2 16 0 16 0 1:=matrix_leaf (by decide)
abbrev Of:=f Oe Oe
abbrev xQ:=i eC eC
abbrev m9:=h bO eB
abbrev rR:=c c9 aQ
abbrev puK:=c rR aP
lemma reB:Aug 1 3 16 0 0 0 3:=matrix_leaf (by decide)
lemma reC:Aug 1 3 16 0 0 16 0:=matrix_leaf (by decide)
abbrev nA:=d reB reC
abbrev j1:=c vW aQ
abbrev puL:=c kZ kZ
lemma reD:Aug 1 3 17 0 0 0 3:=matrix_leaf (by decide)
abbrev e2:=d reD rb1
abbrev El:=c (h eY aN) aB
abbrev xR:=b 0 gS c6
abbrev puM:=c xR xR
abbrev Og:=c puM puM
abbrev puN:=f Cl Cl
abbrev gD:=d iV Oa
abbrev b8:=f iV gD
abbrev puO:=r i7 i7
abbrev Oh:=S 0 pr0 aN
lemma reE:Aug 1 2 32 0 32 0 1:=matrix_leaf (by decide)
abbrev rS:=T 0 bE bE
abbrev j2:=c rS rS
abbrev puP:=T 0 c6 fK
abbrev xS:=c mZ aP
abbrev nB:=c a0 a0
abbrev xT:=c nB nB
abbrev puQ:=c bS bS
abbrev rT:=c hB hB
abbrev puR:=c lY lY
lemma reF:Aug 1 3 16 0 30 6 0:=matrix_leaf (by decide)
lemma reG:Aug 1 6 8 0 0 8 0:=matrix_leaf (by decide)
lemma reH:Aug 1 6 8 0 0 0 6:=matrix_leaf (by decide)
abbrev puS:=d reG reH
abbrev puT:=h pnO (c mN mN)
abbrev rU:=f MB l5
abbrev Em:=d iV K5
abbrev Oi:=f bT bT
abbrev j3:=i mF mF
abbrev Oj:=O 0 bO mM
lemma xU:Aug 1 6 6 0 12 0 4:=matrix_leaf (by decide)
abbrev puU:=W 3 xU rE
abbrev Ok:=H 0 xI xI
abbrev xV:=c jL jL
lemma reI:Aug 1 3 32 0 15 27 0:=matrix_leaf (by decide)
abbrev Ol:=c aB kZ
abbrev rV:=H 0 aD CE
abbrev Om:=d cE cE
abbrev On:=f Om Om
abbrev En:=d Ef Ef
abbrev Oo:=i En aK
lemma Eo:Aug 1 6 16 0 48 8 0:=matrix_leaf (by decide)
abbrev puV:=d Eo Eo
lemma Op:Aug 1 6 16 0 24 12 0:=matrix_leaf (by decide)
abbrev puW:=e aI (d Kh Kh)
abbrev puX:=c aQ a7
abbrev Oq:=u cE j3
lemma puY:Aug 1 2 32 0 48 8 0:=matrix_leaf (by decide)
lemma puZ:Aug 1 2 16 0 24 4 0:=matrix_leaf (by decide)
abbrev pu0:=f puZ puZ
abbrev xW:=d Ed Ed
lemma Os:Aug 1 6 16 0 48 0 3:=matrix_leaf (by decide)
abbrev pu1:=d Os Os
abbrev pu2:=c ptX gB
abbrev Ot:=c LN a2
abbrev j4:=c cL aQ
abbrev Ou:=g Ot j4
lemma pu3:Aug 1 3 18 0 39 5 0:=matrix_leaf (by decide)
lemma Ov:Aug 1 2 28 0 28 0 1:=matrix_leaf (by decide)
abbrev xX:=f Ov Ov
abbrev rW:=H 0 CE CE
abbrev pu4:=c rW rW
lemma Ow:Aug 1 6 15 0 15 0 5:=matrix_leaf (by decide)
abbrev e3:=S 0 Ll bE
abbrev xY:=T 1 a6 e3
abbrev nC:=g a8 xY
abbrev Ox:=c aE aV
abbrev xZ:=p iX aQ
abbrev Oy:=c xZ aP
abbrev x0:=c xZ aB
abbrev x1:=Y 7 0 0 a8 (U bW)
abbrev Oz:=c DP aO
lemma reJ:Aug 1 4 28 0 0 0 4:=matrix_leaf (by decide)
lemma reK:Aug 1 4 7 0 0 7 0:=matrix_leaf (by decide)
lemma reL:Aug 1 4 7 0 0 0 4:=matrix_leaf (by decide)
abbrev rX:=d reK reL
abbrev pu5:=O 0 b2 BN
abbrev OA:=g rX (c pu5 aO)
abbrev h1:=H 0 dJ dJ
abbrev rY:=f Kk Kk
abbrev x2:=n pK dU
abbrev pu6:=q pK x2
abbrev OB:=r e3 e3
abbrev x3:=l qE OB
lemma OC:Aug 1 4 15 0 15 0 3:=matrix_leaf (by decide)
abbrev pu7:=c puQ puQ
abbrev pu8:=p Cj (h Kf aK)
lemma x4:Aug 1 4 7 0 7 0 3:=matrix_leaf (by decide)
abbrev pu9:=d x4 dE
abbrev OD:=f jH jH
abbrev Ep:=h cQ u3
abbrev pvA:=p d1 (W 0 dA dA)
abbrev pvB:=d oR (d oR pp5)
lemma reM:Aug 1 6 8 0 6 7 0:=matrix_leaf (by decide)
abbrev OE:=f o7 o4
lemma pvC:Aug 1 5 6 0 30 0 0:=matrix_leaf (by decide)
abbrev pvD:=k aE f3
abbrev pvE:=k xW xN
abbrev OF:=c bM aA
lemma rZ:Aug 1 6 17 0 51 0 3:=matrix_leaf (by decide)
abbrev pvF:=d rZ rZ
abbrev pvG:=c aD aE
lemma OG:Aug 1 6 18 0 54 9 0:=matrix_leaf (by decide)
abbrev OH:=O 3 a2 jJ
abbrev pvH:=s (f rU rU) OH
lemma reN:Aug 1 6 17 0 36 11 0:=matrix_leaf (by decide)
abbrev h2:=c Ma cY
abbrev Er:=e h2 h2
abbrev gE:=e h2 Er
abbrev Es:=f lL CA
abbrev pvI:=Z 0 0 0 (U (V (U dB))) (V (U dB))
abbrev pvJ:=i pvI pvI
abbrev Et:=c bM aW
abbrev x5:=k plV Ob
abbrev pvK:=c DO aP
lemma nD:Aug 1 2 15 0 10 10 0:=matrix_leaf (by decide)
abbrev pvL:=h nD Nb
abbrev OI:=h nD pvL
abbrev pvM:=n gZ m2
abbrev pvN:=h pvM lY
lemma j5:Aug 1 3 8 0 9 5 0:=matrix_leaf (by decide)
abbrev OJ:=f j5 fP
abbrev Eu:=f OJ OJ
abbrev pvO:=W 0 c3 aD
abbrev OK:=c pvO pvO
lemma x6:Aug 1 3 17 0 24 9 0:=matrix_leaf (by decide)
abbrev pvP:=f x6 pvG
lemma nE:Aug 1 3 34 0 51 17 0:=matrix_leaf (by decide)
lemma pvQ:Aug 1 8 12 0 48 6 0:=matrix_leaf (by decide)
lemma reO:Aug 1 12 35 0 210 0 6:=matrix_leaf (by decide)
abbrev pvR:=k aB m2
lemma OL:Aug 1 2 15 1 14 0 0:=matrix_leaf (by decide)
abbrev nF:=E 1 oW i3
lemma reP:Aug 1 3 28 0 0 0 3:=matrix_leaf (by decide)
lemma reQ:Aug 1 3 28 0 0 28 0:=matrix_leaf (by decide)
abbrev pvS:=d reP reQ
lemma reR:Aug 1 4 5 0 8 3 0:=matrix_leaf (by decide)
abbrev pvT:=B 1 reR nF
lemma pvU:Aug 1 5 14 0 42 0 2:=matrix_leaf (by decide)
abbrev OM:=d pvU pvU
lemma Ev:Aug 1 2 14 0 6 11 0:=matrix_leaf (by decide)
abbrev r0:=c eF bM
abbrev pvV:=E 1 Ev r0
abbrev Ew:=H 0 eQ pn1
abbrev Ex:=c Ew lU
abbrev r1:=c lU lU
abbrev pvW:=c Ex r1
lemma x7:Aug 1 3 14 0 9 11 0:=matrix_leaf (by decide)
abbrev Ey:=c aI aP
abbrev ON:=f Ey Ey
lemma reS:Aug 1 5 28 0 0 0 5:=matrix_leaf (by decide)
lemma reT:Aug 1 5 28 0 0 28 0:=matrix_leaf (by decide)
lemma OO:Aug 1 5 14 0 0 0 5:=matrix_leaf (by decide)
lemma reU:Aug 1 5 14 0 0 14 0:=matrix_leaf (by decide)
abbrev OP:=d OO reU
abbrev h3:=h a1 hA
abbrev OQ:=d lS h3
abbrev pvX:=d lS OQ
abbrev pvY:=O 3 iJ dU
abbrev OR:=c cR cR
abbrev pvZ:=g q7 q7
abbrev h4:=c dU bC
lemma reV:Aug 1 3 27 0 54 9 0:=matrix_leaf (by decide)
lemma reW:Aug 1 3 27 0 54 0 1:=matrix_leaf (by decide)
lemma OS:Aug 1 3 57 0 114 19 0:=matrix_leaf (by decide)
lemma pv0:Aug 1 4 15 0 30 0 2:=matrix_leaf (by decide)
abbrev OT:=d pv0 pv0
abbrev OU:=c (c wH a6) a8
abbrev Ez:=g a6 e3
abbrev r2:=S 0 c6 bE
lemma pv1:Aug 1 2 29 0 29 0 1:=matrix_leaf (by decide)
lemma pv2:Aug 1 3 14 0 28 0 1:=matrix_leaf (by decide)
abbrev pv3:=d pv2 pv2
lemma EA:Aug 1 2 15 0 12 9 0:=matrix_leaf (by decide)
abbrev x8:=f Ov rB
abbrev pv4:=f pr8 x8
abbrev pv5:=c (L 1 bZ g7) bI
abbrev OV:=c pv5 (d qK mG)
abbrev EB:=g pv4 OV
abbrev pv6:=p b6 k8
abbrev j6:=h vV d6
abbrev pv7:=t psY e3
lemma reX:Aug 1 7 10 0 0 0 7:=matrix_leaf (by decide)
lemma reY:Aug 1 7 10 0 0 10 0:=matrix_leaf (by decide)
abbrev OW:=d reX reY
abbrev e4:=T 1 bE d1
abbrev x9:=g aN e4
abbrev pv8:=h pv1 rC
abbrev pv9:=l aV w8
lemma reZ:Aug 1 5 8 0 0 0 5:=matrix_leaf (by decide)
lemma re0:Aug 1 5 8 0 0 8 0:=matrix_leaf (by decide)
abbrev r3:=d reZ re0
abbrev OX:=c aK r3
abbrev EC:=d reW reV
abbrev pwA:=d gZ gZ
abbrev OY:=f bL pwA
abbrev pwB:=c jO OY
lemma pwC:Aug 1 3 8 1 14 0 0:=matrix_leaf (by decide)
abbrev pwD:=d pwC CH
lemma re1:Aug 1 4 15 0 0 15 0:=matrix_leaf (by decide)
lemma re2:Aug 1 4 15 0 0 0 4:=matrix_leaf (by decide)
abbrev yA:=d re1 re2
lemma re3:Aug 1 7 16 0 0 0 7:=matrix_leaf (by decide)
lemma re4:Aug 1 7 16 0 0 16 0:=matrix_leaf (by decide)
lemma re5:Aug 1 6 7 0 7 0 5:=matrix_leaf (by decide)
abbrev ED:=d Ow CZ
lemma r4:Aug 1 3 7 0 6 5 0:=matrix_leaf (by decide)
abbrev EE:=i b6 b6
abbrev pwE:=u cF EE
abbrev yB:=W 0 dA bR
abbrev OZ:=d dA yB
abbrev r5:=d dA OZ
abbrev pwF:=f Lo Cm
abbrev O0:=c pwF pwF
lemma re6:Aug 1 3 29 0 9 26 0:=matrix_leaf (by decide)
abbrev nG:=S 0 aG aG
lemma pwG:Aug 1 6 10 0 40 0 2:=matrix_leaf (by decide)
abbrev EF:=f pW pW
abbrev r6:=g cL cL
abbrev O1:=l bF r6
abbrev pwH:=c (h psV D1) j3
abbrev EG:=h cE mF
abbrev pwI:=c fJ fJ
lemma pwJ:Aug 1 6 7 0 28 0 2:=matrix_leaf (by decide)
abbrev O2:=i g3 g3
abbrev r7:=u dC d0
abbrev yC:=f r7 r7
abbrev O3:=H 0 O2 yC
lemma O4:Aug 1 5 6 0 25 1 0:=matrix_leaf (by decide)
abbrev pwK:=d O4 O4
abbrev pwL:=O 0 g9 pwK
abbrev yD:=f mA mA
abbrev pwM:=r rD rD
abbrev O5:=S 0 bW bW
abbrev O6:=S 0 dC aF
lemma nH:Aug 1 2 16 0 16 8 0:=matrix_leaf (by decide)
abbrev h5:=f Oe nH
abbrev yE:=u dJ qI
abbrev pwN:=u d4 yE
abbrev O7:=f Nd wS
abbrev yF:=h EA mB
abbrev O8:=H 0 dJ jG
abbrev O9:=u d4 O8
lemma re7:Aug 1 2 9 0 4 7 0:=matrix_leaf (by decide)
abbrev Pa:=f re7 g4
abbrev Pb:=O 3 aI OH
abbrev EH:=O 0 aG bT
abbrev yG:=u aG EH
abbrev Pc:=i aT aT
lemma pwO:Aug 1 6 13 0 48 5 0:=matrix_leaf (by decide)
lemma Pd:Aug 1 3 15 0 33 4 0:=matrix_leaf (by decide)
abbrev pwP:=f Pd (d Pd Pd)
abbrev Pe:=D 2 xA Mi
lemma Pf:Aug 1 3 8 0 8 0 2:=matrix_leaf (by decide)
abbrev EI:=g Pe (t Pf M8)
abbrev pwQ:=f yF yF
abbrev yH:=O 3 o4 Mj
abbrev pwR:=E 1 lL d2
abbrev pwS:=E 1 lL pwR
abbrev pwT:=h eA (e fX fX)
abbrev pwU:=e eW eW
abbrev pwV:=c l2 aX
abbrev Pg:=l aX (p oU a2)
abbrev Ph:=f i2 hI
lemma re8:Aug 1 3 12 0 15 7 0:=matrix_leaf (by decide)
abbrev pwW:=f EF EF
lemma re9:Aug 1 2 16 1 15 0 0:=matrix_leaf (by decide)
abbrev EJ:=f re9 nH
abbrev pwX:=y EJ (t EJ EJ)
lemma pwY:Aug 1 2 8 0 14 1 0:=matrix_leaf (by decide)
abbrev pwZ:=f pwY pwY
abbrev j7:=c cW pwZ
abbrev EK:=H 0 p5 p5
abbrev yI:=f bI bI
abbrev yJ:=Y 3 0 0 (U (V c3)) (U CE)
abbrev pw0:=Z 2 0 0 (V NN) (V (U yJ))
abbrev Pj:=c aQ aA
abbrev pw1:=c (c eF aB) b7
abbrev Pk:=c pr1 cS
abbrev pw2:=H 3 (t aZ aZ) Eg
abbrev pw3:=L 5 uU (O 5 uU pw2)
abbrev pw4:=d dY dY
abbrev EL:=h oW dV
abbrev nI:=f EL EL
abbrev pw5:=f Kq pk2
lemma EM:Aug 1 6 10 0 24 6 0:=matrix_leaf (by decide)
abbrev Pl:=c pX pX
lemma yK:Aug 1 3 12 0 9 9 0:=matrix_leaf (by decide)
lemma pw6:Aug 1 4 20 0 40 10 0:=matrix_leaf (by decide)
abbrev pw7:=d pw6 Km
abbrev EN:=d mY mY
abbrev EO:=f mY EN
lemma gF:Aug 1 5 8 0 15 5 0:=matrix_leaf (by decide)
abbrev EP:=T 0 D1 (S 0 g3 oP)
abbrev pw8:=S 0 BQ (c oP oP)
abbrev pw9:=c hM lQ
abbrev h6:=b 0 vC mK
abbrev pxA:=b 0 d0 h6
lemma Pm:Aug 1 4 8 0 8 0 3:=matrix_leaf (by decide)
abbrev Pn:=d Pm Pm
abbrev pxB:=H 0 bR (d C5 C5)
abbrev yL:=f m0 eW
abbrev pxC:=h m0 yL
abbrev pxD:=h vA Dq
lemma rfA:Aug 1 3 30 0 0 0 3:=matrix_leaf (by decide)
lemma rfB:Aug 1 3 30 0 0 30 0:=matrix_leaf (by decide)
abbrev EQ:=d rfA rfB
abbrev Po:=c q7 aO
abbrev pxE:=g jH Po
abbrev pxF:=c pxE OT
abbrev Pp:=u oO gW
abbrev h7:=d pK a0
abbrev Pq:=f pK h7
abbrev yM:=H 0 Pq psB
abbrev pxG:=c eE eE
abbrev pxH:=e eE eE
abbrev yN:=c eF aP
abbrev Pr:=e eE pxH
abbrev pxI:=c Ez eE
lemma pxJ:Aug 1 4 30 0 60 0 2:=matrix_leaf (by decide)
abbrev yO:=e eD eD
abbrev h8:=e eD yO
abbrev pxK:=h cH (h cH h8)
abbrev nJ:=h cH yO
abbrev Ps:=e yO yO
abbrev pxL:=h cH Ps
lemma pxM:Aug 1 2 14 0 8 10 0:=matrix_leaf (by decide)
abbrev Pt:=e ON ON
abbrev ER:=d h8 h8
abbrev nK:=c nJ nJ
lemma yP:Aug 1 3 15 0 21 8 0:=matrix_leaf (by decide)
lemma ES:Aug 1 7 15 0 42 9 0:=matrix_leaf (by decide)
abbrev Pu:=f cI cI
abbrev ET:=p lV Nq
abbrev pxN:=d ES ET
lemma rfC:Aug 1 8 11 0 33 0 5:=matrix_leaf (by decide)
abbrev r8:=h a1 cZ
abbrev Pv:=h a1 r8
abbrev EU:=O 0 a1 Pv
abbrev r9:=c aY eN
abbrev pxO:=c vR vR
abbrev pxP:=f pxO pxO
abbrev EV:=c gU r3
abbrev Pw:=c EV EV
abbrev nL:=p bI q4
abbrev pxQ:=p mW nL
abbrev pxR:=e b7 b7
abbrev pxS:=e d9 d9
lemma rfD:Aug 1 6 15 0 0 15 0:=matrix_leaf (by decide)
abbrev pxT:=h w0 r2
abbrev pxU:=f jS eE
abbrev EW:=E 1 w0 mU
abbrev sA:=d MZ MZ
lemma Px:Aug 1 3 7 0 12 3 0:=matrix_leaf (by decide)
abbrev pxV:=i fI bT
abbrev gG:=i hP hP
lemma Py:Aug 1 3 15 0 27 6 0:=matrix_leaf (by decide)
abbrev EX:=e fZ fZ
abbrev pxW:=h mG EX
lemma nM:Aug 1 3 15 0 24 7 0:=matrix_leaf (by decide)
abbrev Pz:=d nM nM
lemma nN:Aug 1 5 9 0 15 6 0:=matrix_leaf (by decide)
abbrev PA:=d nN nN
abbrev EY:=d nN PA
lemma rfE:Aug 1 3 8 0 6 6 0:=matrix_leaf (by decide)
abbrev EZ:=n rfE DA
abbrev gH:=c b3 cX
abbrev pxX:=f gH gH
abbrev PB:=i eP aT
lemma sB:Aug 1 7 15 0 63 6 0:=matrix_leaf (by decide)
abbrev PC:=d sB sB
lemma E0:Aug 1 7 30 0 105 15 0:=matrix_leaf (by decide)
abbrev sC:=c lG aA
abbrev PD:=e bV bV
abbrev sD:=L 3 bB jJ
abbrev pxY:=k hQ sD
abbrev pxZ:=m (h Cc bV) pxY
abbrev PE:=c r9 r9
abbrev px0:=g a4 NR
abbrev yQ:=c fL cS
abbrev PF:=h cE Em
abbrev px1:=O 3 cE BK
abbrev E1:=u cF poC
lemma sE:Aug 1 5 11 0 22 0 3:=matrix_leaf (by decide)
abbrev E2:=d sE (d sE sE)
abbrev sF:=f fW a0
abbrev yR:=f DD a4
lemma rfF:Aug 1 3 12 0 3 11 0:=matrix_leaf (by decide)
abbrev px2:=d rfF psH
abbrev yS:=c wM wM
abbrev yT:=f MN MN
abbrev PG:=g yT hV
abbrev PH:=u eQ jG
lemma px3:Aug 1 2 10 0 18 1 0:=matrix_leaf (by decide)
lemma px4:Aug 1 2 23 0 16 15 0:=matrix_leaf (by decide)
abbrev px5:=E 1 px4 hV
lemma px6:Aug 1 2 11 0 22 0 0:=matrix_leaf (by decide)
lemma px7:Aug 1 2 23 0 38 4 0:=matrix_leaf (by decide)
abbrev E3:=c (c (c a9 prZ) (f px6 px6)) (f px7 px7)
lemma px8:Aug 1 4 5 0 16 1 0:=matrix_leaf (by decide)
abbrev sG:=O 0 d1 (d px8 px8)
lemma E4:Aug 1 5 6 0 20 2 0:=matrix_leaf (by decide)
abbrev PI:=c dH cA
abbrev px9:=u aG N0
lemma rfG:Aug 1 3 45 0 9 42 0:=matrix_leaf (by decide)
abbrev sH:=c l9 aL
abbrev PJ:=d rfG (c sH NU)
abbrev yU:=c fR f1
lemma rfH:Aug 1 3 22 0 0 0 3:=matrix_leaf (by decide)
lemma rfI:Aug 1 3 22 0 0 22 0:=matrix_leaf (by decide)
abbrev nO:=d rfH rfI
abbrev pyA:=c sH sH
lemma E5:Aug 1 2 3 0 3 2 0:=matrix_leaf (by decide)
abbrev E6:=c bZ aN
abbrev PK:=c fH cA
abbrev pyB:=u d4 h1
abbrev yV:=u d4 qI
abbrev bX:=S 0 f9 f9
abbrev E7:=e bX bX
lemma PL:Aug 1 2 45 0 36 27 0:=matrix_leaf (by decide)
abbrev PM:=c f9 jC
abbrev E8:=c yS PM
abbrev PN:=h PL E8
abbrev E9:=c fL aL
abbrev PO:=i dE dE
abbrev PP:=p bI PO
abbrev pyC:=f nH nH
abbrev PQ:=c eD pyC
lemma pyD:Aug 1 2 32 0 32 16 0:=matrix_leaf (by decide)
abbrev sI:=h kT jC
abbrev pyE:=c Mn sI
abbrev pyF:=c qZ qZ
abbrev PR:=g BX Cb
abbrev PS:=i mO mO
lemma pyG:Aug 1 3 8 0 16 0 1:=matrix_leaf (by decide)
abbrev PT:=d pyG pyG
abbrev Fa:=c jP jP
abbrev PU:=S 0 hB cG
abbrev Fb:=c aA hI
abbrev PV:=h kT cS
lemma pyH:Aug 1 4 11 0 4 10 0:=matrix_leaf (by decide)
abbrev PW:=p mH o9
abbrev PX:=B 1 pyH PW
abbrev PY:=c eT hI
lemma pyI:Aug 1 2 23 0 36 5 0:=matrix_leaf (by decide)
abbrev yW:=c eX (f pyI pyI)
abbrev Fc:=f eX eX
abbrev yX:=c CN qB
abbrev pyJ:=g l4 l4
lemma sJ:Aug 1 2 14 1 13 0 0:=matrix_leaf (by decide)
abbrev PZ:=f sJ hT
abbrev pyK:=Z 1 0 0 (U (V k2)) aF
lemma P0:Aug 1 2 27 0 12 21 0:=matrix_leaf (by decide)
lemma rfJ:Aug 1 2 13 1 12 0 0:=matrix_leaf (by decide)
abbrev pyL:=S 0 ptV bW
abbrev pyM:=H 1 a3 OE
lemma yY:Aug 1 3 26 0 39 13 0:=matrix_leaf (by decide)
abbrev pyN:=f yY i6
abbrev pyO:=c g9 a6
abbrev P1:=c d2 aJ
lemma rfK:Aug 1 2 27 0 10 22 0:=matrix_leaf (by decide)
abbrev yZ:=g xZ xZ
abbrev P2:=g dR r0
abbrev pyP:=c p4 bM
abbrev pyQ:=c BQ BQ
abbrev pyR:=S 0 cG D1
abbrev pyS:=S 0 DW BQ
lemma rfL:Aug 1 3 27 0 0 0 3:=matrix_leaf (by decide)
lemma rfM:Aug 1 3 27 0 0 27 0:=matrix_leaf (by decide)
abbrev pyT:=d rfL rfM
abbrev pyU:=i fI l1
lemma rfN:Aug 1 2 13 0 8 9 0:=matrix_leaf (by decide)
lemma rfO:Aug 1 4 26 0 26 0 3:=matrix_leaf (by decide)
abbrev P3:=L 3 aI Pb
lemma pyV:Aug 1 2 27 0 27 0 1:=matrix_leaf (by decide)
abbrev pyW:=h pyV (h pyV (c mD DS))
abbrev Fd:=e r2 r2
abbrev sK:=i Fd Fd
abbrev pyX:=h jB bF
abbrev P4:=g eU pyX
lemma rfP:Aug 1 5 8 0 20 4 0:=matrix_leaf (by decide)
abbrev j8:=f r2 r2
abbrev pyY:=B 2 DR (g EW EW)
lemma pyZ:Aug 1 6 15 0 30 10 0:=matrix_leaf (by decide)
lemma rfQ:Aug 1 6 15 0 30 0 4:=matrix_leaf (by decide)
abbrev py0:=d pyZ rfQ
lemma P5:Aug 1 3 12 0 12 8 0:=matrix_leaf (by decide)
abbrev py1:=S 0 pH cT
abbrev P6:=i dL dL
abbrev py2:=A 7 qW pr4
abbrev e5:=d lM cZ
abbrev P7:=c p4 fJ
abbrev py3:=h P0 (f P0 (c wG a8))
abbrev py4:=h d9 (f d9 d9)
abbrev py5:=c wY bV
abbrev y0:=c bV bV
abbrev py6:=g wG gA
abbrev P8:=c (h KU jC) bU
lemma rfR:Aug 1 6 13 0 0 13 0:=matrix_leaf (by decide)
lemma rfS:Aug 1 6 13 0 0 0 6:=matrix_leaf (by decide)
abbrev P9:=n x7 P7
abbrev py7:=W 0 wU wU
abbrev Qa:=g p9 f4
lemma py8:Aug 1 2 27 0 6 24 0:=matrix_leaf (by decide)
abbrev Qb:=c qB eV
abbrev py9:=c p4 bF
lemma Qc:Aug 1 3 13 0 12 9 0:=matrix_leaf (by decide)
abbrev pzA:=f Qc (d Qc wE)
abbrev Qd:=c d5 d5
abbrev Qe:=e bW Qd
lemma rfT:Aug 1 2 7 1 4 2 0:=matrix_leaf (by decide)
lemma pzB:Aug 1 3 3 1 2 0 1:=matrix_leaf (by decide)
abbrev Qf:=a 0 pzB c3
abbrev pzC:=c l4 L1
lemma rfU:Aug 1 4 13 0 36 4 0:=matrix_leaf (by decide)
abbrev pzD:=E 1 dT iS
abbrev nP:=f rG rG
abbrev pzE:=E 1 i8 j1
lemma pzF:Aug 1 2 27 0 30 12 0:=matrix_leaf (by decide)
abbrev Qg:=m c0 hX
abbrev Qh:=h c0 Nz
abbrev sL:=h c0 m7
abbrev y1:=f aV aV
abbrev Qi:=u c9 yJ
abbrev sM:=f aQ aQ
lemma Qj:Aug 1 5 7 0 25 2 0:=matrix_leaf (by decide)
abbrev Fe:=d Qj Qj
abbrev pzG:=E 1 Bu pqU
abbrev pzH:=g dN pzG
abbrev h9:=g lF lF
abbrev Qk:=c j4 aW
abbrev pzI:=g bG bQ
lemma rfV:Aug 1 6 38 0 102 21 0:=matrix_leaf (by decide)
abbrev pzJ:=d CQ CQ
abbrev pzK:=c (s xF (m bO eP)) pzJ
abbrev y2:=c m2 aA
abbrev Ff:=c aD cN
abbrev j9:=S 0 aZ aY
abbrev Ql:=i jO k3
abbrev nQ:=f o2 bL
abbrev Fg:=h pwA nQ
abbrev pzL:=f cI fZ
abbrev sN:=h cI pzL
lemma pzM:Aug 1 4 14 0 32 6 0:=matrix_leaf (by decide)
abbrev Fh:=p cL d0
lemma pzN:Aug 1 5 18 0 45 9 0:=matrix_leaf (by decide)
lemma rfW:Aug 1 3 27 0 51 10 0:=matrix_leaf (by decide)
lemma pzO:Aug 1 3 16 0 32 0 1:=matrix_leaf (by decide)
lemma pzP:Aug 1 5 27 0 80 11 0:=matrix_leaf (by decide)
abbrev Qm:=e g4 g4
abbrev pzQ:=d pmM pmM
abbrev e6:=i cY v8
abbrev Qn:=T 2 c6 (t b2 b2)
abbrev pzR:=l l5 Qn
abbrev pzS:=o pzR pzR
abbrev pzT:=t jB jB
abbrev pzU:=E 4 jB (o pzT pzT)
abbrev Fi:=e aE prV
abbrev pzV:=g dR wD
lemma nR:Aug 1 5 7 0 15 4 0:=matrix_leaf (by decide)
abbrev pzW:=t sJ sJ
abbrev Qo:=O 0 hZ h7
abbrev Fj:=d vL pZ
abbrev Qp:=H 1 hZ hZ
abbrev sO:=O 5 bP pw2
lemma nS:Aug 1 3 10 0 9 7 0:=matrix_leaf (by decide)
abbrev Qq:=d nS eT
abbrev Qr:=c jJ sM
lemma pzX:Aug 1 6 27 0 108 9 0:=matrix_leaf (by decide)
abbrev pzY:=i d5 d5
abbrev pzZ:=c f7 f7
lemma y3:Aug 1 3 18 0 36 6 0:=matrix_leaf (by decide)
abbrev pz0:=d y3 y3
abbrev sP:=g Ot uS
abbrev pz1:=k aI Mt
abbrev y4:=f e1 (c BJ b3)
lemma rfX:Aug 1 5 7 1 24 0 0:=matrix_leaf (by decide)
abbrev Fk:=d rfX Qj
abbrev pz2:=c (d wJ wJ) (i aK (d pvC pvC))
abbrev Qs:=h fS kZ
abbrev pz3:=p q7 bJ
abbrev Fl:=c Br cB
abbrev Fm:=S 0 pk1 aF
abbrev Fn:=g d1 d1
abbrev pz4:=d rb0 OG
abbrev Fo:=c wF jA
abbrev Qt:=e m7 m7
abbrev pz5:=h bL hE
abbrev Qu:=h hT rH
lemma rfY:Aug 1 3 27 0 39 14 0:=matrix_leaf (by decide)
abbrev iA:=c a7 aA
lemma rfZ:Aug 1 3 19 0 0 0 3:=matrix_leaf (by decide)
lemma rf0:Aug 1 3 19 0 0 19 0:=matrix_leaf (by decide)
abbrev gI:=d rfZ rf0
abbrev e7:=S 0 g3 hB
abbrev sQ:=c fO fO
abbrev Qv:=T 0 e7 sQ
lemma rf1:Aug 1 7 7 0 7 0 6:=matrix_leaf (by decide)
abbrev pz6:=d pmJ pmJ
abbrev nT:=d jM aQ
abbrev Qw:=E 1 Ev pvV
abbrev Qx:=c KK dM
abbrev pz7:=l bC MK
lemma nU:Aug 1 5 14 0 25 9 0:=matrix_leaf (by decide)
lemma pz8:Aug 1 14 18 0 72 0 10:=matrix_leaf (by decide)
abbrev y5:=e aS c5
abbrev Qy:=c iK eC
abbrev cJ:=d iY fT
abbrev kA:=f iY cJ
abbrev pz9:=c kA kA
lemma pAA:Aug 1 6 10 0 20 0 4:=matrix_leaf (by decide)
abbrev pAB:=f oV qH
abbrev pAC:=Y 4 0 0 (U (V mJ)) (U ppC)
abbrev y6:=d Px Px
abbrev pAD:=f y6 y6
abbrev nV:=d pmP pmP
abbrev pAE:=c prS cN
lemma rf2:Aug 1 3 27 0 12 23 0:=matrix_leaf (by decide)
abbrev Qz:=r cV cV
abbrev pAF:=o cV Qz
abbrev QA:=T 0 hL hL
abbrev pAG:=a 0 o5 plH
abbrev sR:=i nT nT
abbrev iB:=T 1 a5 cV
abbrev QB:=r iB iB
abbrev QC:=c (g cC g7) cU
abbrev QD:=f e1 f5
abbrev y7:=f fQ (d fQ fQ)
abbrev QE:=L 3 bB sD
abbrev QF:=d Ei Ei
abbrev pAH:=i g2 g2
lemma rf3:Aug 1 9 12 0 0 0 9:=matrix_leaf (by decide)
lemma rf4:Aug 1 9 12 0 0 12 0:=matrix_leaf (by decide)
abbrev nW:=h b9 dG
abbrev QG:=h b9 nW
abbrev sS:=h b9 QG
abbrev pAI:=h b9 sS
abbrev Fp:=p a9 jD
abbrev QH:=i Fp Fp
abbrev c1:=T 1 aN e4
lemma sT:Aug 1 2 17 0 17 0 1:=matrix_leaf (by decide)
abbrev y8:=f sT sT
abbrev pAJ:=f bQ aF
lemma pAK:Aug 1 3 17 0 34 0 1:=matrix_leaf (by decide)
lemma rf5:Aug 1 2 34 0 34 0 1:=matrix_leaf (by decide)
lemma rf6:Aug 1 2 34 0 34 17 0:=matrix_leaf (by decide)
lemma pAL:Aug 1 2 8 0 16 0 0:=matrix_leaf (by decide)
abbrev pAM:=c (f pAL pAL) cY
lemma pAN:Aug 1 2 17 0 26 4 0:=matrix_leaf (by decide)
abbrev pAO:=f pAN pAN
abbrev sU:=c pAM pAO
abbrev QI:=c j1 a7
abbrev pAP:=u bY aB
abbrev c2:=g aP pAP
abbrev Fq:=c aB a7
abbrev y9:=g aB j4
abbrev pAQ:=f fV fV
abbrev sV:=h fG a3
abbrev pAR:=g d0 sV
abbrev Fr:=c c9 b0
abbrev zA:=g aP Fr
abbrev pAS:=g zA zA
abbrev Fs:=l aP (l aD Kr)
abbrev sW:=f aP aP
abbrev pAT:=f r4 (d r4 bM)
lemma rf7:Aug 1 4 22 0 0 0 4:=matrix_leaf (by decide)
abbrev nX:=T 1 bE oY
abbrev zB:=g rS nX
abbrev Ft:=c rS g4
abbrev QJ:=i Oa Oa
abbrev QK:=Z 8 0 0 (V (U qZ)) (U (V (U qZ)))
abbrev pAU:=g c2 c2
abbrev sX:=c aB hS
abbrev zC:=g aN nX
abbrev QL:=c rS bG
abbrev sY:=c rR a7
lemma zD:Aug 1 2 18 0 12 12 0:=matrix_leaf (by decide)
abbrev gJ:=c aG nG
abbrev Fu:=f zD gJ
abbrev pAV:=c gH Fu
abbrev Fv:=T 0 cT cT
abbrev gK:=c bL bL
abbrev QM:=i wP wP
abbrev kB:=H 0 Dk ppC
abbrev QN:=c kB kB
abbrev pAW:=d eP K5
abbrev QO:=p aG py7
abbrev pAX:=c dU fC
abbrev QP:=d gF gF
abbrev pAY:=d gF QP
abbrev zE:=c aZ aY
abbrev e8:=T 1 aN zE
lemma rf8:Aug 1 5 17 0 0 0 5:=matrix_leaf (by decide)
lemma rf9:Aug 1 5 17 0 0 17 0:=matrix_leaf (by decide)
lemma QQ:Aug 1 5 10 0 0 0 5:=matrix_leaf (by decide)
lemma rgA:Aug 1 5 10 0 0 10 0:=matrix_leaf (by decide)
abbrev iC:=d QQ rgA
abbrev QR:=c c1 QL
lemma rgB:Aug 1 3 33 0 33 22 0:=matrix_leaf (by decide)
lemma rgC:Aug 1 3 33 0 33 0 2:=matrix_leaf (by decide)
lemma rgD:Aug 1 2 18 0 14 11 0:=matrix_leaf (by decide)
abbrev QS:=c nX bG
lemma pAZ:Aug 1 2 8 0 12 2 0:=matrix_leaf (by decide)
abbrev pA0:=c (f pAZ pAZ) iW
abbrev pA1:=c pu0 pA0
abbrev Fw:=k aB h4
abbrev QT:=k Ol Fw
lemma sZ:Aug 1 2 33 0 33 0 1:=matrix_leaf (by decide)
abbrev Fx:=c pyC h2
abbrev Fy:=h sZ Fx
lemma rgE:Aug 1 3 33 0 66 11 0:=matrix_leaf (by decide)
lemma QU:Aug 1 5 17 0 35 10 0:=matrix_leaf (by decide)
abbrev Fz:=c fJ aA
lemma rgF:Aug 1 4 8 1 21 0 0:=matrix_leaf (by decide)
abbrev FA:=f bL bL
abbrev QV:=h sT h2
lemma pA2:Aug 1 6 34 0 162 7 0:=matrix_leaf (by decide)
abbrev kC:=g aB uS
lemma rgG:Aug 1 3 33 0 0 0 3:=matrix_leaf (by decide)
lemma rgH:Aug 1 3 33 0 0 33 0:=matrix_leaf (by decide)
abbrev pA3:=c zC y8
abbrev nY:=T 0 aN g4
abbrev zF:=c c1 nY
lemma FB:Aug 1 4 8 0 16 0 2:=matrix_leaf (by decide)
abbrev s0:=d FB FB
abbrev gL:=T 1 aN j9
abbrev FC:=l (c Po s0) (t gL gL)
lemma QW:Aug 1 2 33 0 12 27 0:=matrix_leaf (by decide)
abbrev pA4:=c j2 QL
abbrev pA5:=g sA (E 1 c0 (E 1 c0 e4))
lemma pA6:Aug 1 4 17 0 51 0 1:=matrix_leaf (by decide)
lemma rgI:Aug 1 3 33 0 66 0 1:=matrix_leaf (by decide)
abbrev FD:=c rS a5
abbrev pA7:=c zB FD
abbrev QX:=O 0 eM kB
abbrev QY:=u eM QX
lemma nZ:Aug 1 6 6 0 6 0 5:=matrix_leaf (by decide)
abbrev pA8:=c Og nY
abbrev pA9:=j pA8 (l (c Oz qY) (r c1 c1))
abbrev QZ:=L 3 aI (O 3 aI hN)
abbrev pBA:=c r6 bK
abbrev pBB:=g pBA y9
lemma Q0:Aug 1 3 17 0 17 0 2:=matrix_leaf (by decide)
abbrev pBC:=d Q0 Q0
lemma pBD:Aug 1 3 17 0 9 14 0:=matrix_leaf (by decide)
abbrev zG:=e nQ nQ
lemma FE:Aug 1 4 8 0 12 5 0:=matrix_leaf (by decide)
abbrev pBE:=d FE r1
lemma rgJ:Aug 1 9 12 0 27 9 0:=matrix_leaf (by decide)
abbrev FF:=i hW j0
abbrev Q1:=d rgJ FF
abbrev pBF:=f bJ bJ
abbrev zH:=f a7 a7
abbrev pBG:=k xW hX
abbrev pBH:=d aO aO
abbrev pBI:=p pBH qM
abbrev pBJ:=s eB m4
lemma FG:Aug 1 3 17 0 33 6 0:=matrix_leaf (by decide)
abbrev Q2:=g Og c1
abbrev pBK:=t Q2 Q2
abbrev pBL:=u jL g2
lemma Q3:Aug 1 7 17 0 68 0 3:=matrix_leaf (by decide)
abbrev pBM:=c jV aV
abbrev pBN:=m cQ B0
abbrev pBO:=m cQ (m cQ pBN)
abbrev pBP:=m cQ pBO
abbrev pBQ:=d prE prE
lemma s1:Aug 1 7 9 0 35 4 0:=matrix_leaf (by decide)
lemma Q4:Aug 1 9 14 0 45 9 0:=matrix_leaf (by decide)
abbrev pBR:=d Q4 Q4
lemma pBS:Aug 1 2 17 0 12 11 0:=matrix_leaf (by decide)
abbrev pBT:=T 2 bE Kw
abbrev pBU:=g puJ gL
lemma zI:Aug 1 2 9 1 8 0 0:=matrix_leaf (by decide)
abbrev pBV:=F 1 hZ hZ
abbrev pBW:=c pBV s0
abbrev zJ:=k fC lG
abbrev pBX:=c u6 lQ
lemma pBY:Aug 1 6 8 0 12 6 0:=matrix_leaf (by decide)
abbrev pBZ:=c fS aF
abbrev pB0:=T 1 h5 pBZ
lemma rgK:Aug 1 2 5 0 5 3 0:=matrix_leaf (by decide)
lemma zK:Aug 1 7 7 0 35 0 2:=matrix_leaf (by decide)
abbrev Q5:=d zK zK
abbrev pB1:=i (h c8 aJ) aT
lemma FH:Aug 1 3 4 1 6 0 0:=matrix_leaf (by decide)
abbrev pB2:=u Bm d8
abbrev Q6:=f pB2 pB2
abbrev Q7:=d lZ lZ
abbrev pB3:=f Q7 Q7
lemma FI:Aug 1 7 9 0 28 5 0:=matrix_leaf (by decide)
abbrev pB4:=f xA bI
abbrev pB5:=i yE yE
abbrev zL:=f lI cX
abbrev Q8:=t zI zI
abbrev Q9:=l aB (y a1 Q8)
lemma pB6:Aug 1 2 4 0 8 0 0:=matrix_leaf (by decide)
abbrev pB7:=f pB6 pB6
abbrev Ra:=u pB7 bP
abbrev FJ:=e wH Ra
abbrev Rb:=d dL dL
abbrev Rc:=O 0 fW g3
abbrev pB8:=p mK qM
abbrev zM:=c gL nY
abbrev Rd:=T 0 aN a5
abbrev Re:=r zM zM
abbrev s2:=p a9 mI
abbrev pB9:=f Ef BM
abbrev pCA:=h eY Ma
lemma rgL:Aug 1 3 28 0 39 15 0:=matrix_leaf (by decide)
abbrev pCB:=L 1 cC q0
abbrev pCC:=c rJ aE
lemma pCD:Aug 1 3 57 0 129 14 0:=matrix_leaf (by decide)
abbrev pCE:=g eF eF
abbrev FK:=g a8 q6
abbrev pCF:=y FK (t FK FK)
lemma pCG:Aug 1 3 29 0 39 16 0:=matrix_leaf (by decide)
abbrev Rf:=g (d Ng (c Ei q8)) (E 1 pCG (t pCG (g rG (c (h c8 uN) cX))))
lemma pCH:Aug 1 2 28 0 42 7 0:=matrix_leaf (by decide)
abbrev pCI:=c (h sJ eV) aE
abbrev pCJ:=g jV rA
abbrev pCK:=l pCI pCJ
abbrev pCL:=m (c (f pCH pCH) (c d9 DJ)) pCK
lemma Rg:Aug 1 5 57 0 160 25 0:=matrix_leaf (by decide)
abbrev pCM:=d Rg Rg
abbrev pCN:=f (n pCL pCL) (f Rg (d pCM pCM))
abbrev pCO:=E 12 (n (v (d pCD pCD) (k (e (g pCE jV) Ox) pCF)) (y Rf (t Rf Rf))) (D 6 pCN pCN)
abbrev pCP:=e h4 dN
abbrev Rh:=i pCP r8
abbrev pCQ:=i j0 j0
abbrev pCR:=i pCP j0
abbrev zN:=c h4 a7
abbrev pCS:=m jX zN
abbrev pCT:=c r8 r8
abbrev pCU:=s j0 (e (m a1 h4) dN)
abbrev Ri:=A 9 (F 6 (i Rh pCQ) (s pCR pCR)) (F 6 (e (j gK pCS) pCT) (s pCU pCU))
abbrev Rj:=t EB EB
lemma rgM:Aug 1 6 14 0 24 10 0:=matrix_leaf (by decide)
abbrev gM:=i aG aT
abbrev pCV:=i gM gM
abbrev pCW:=d rgM (u aG pCV)
lemma Rk:Aug 1 3 29 0 51 12 0:=matrix_leaf (by decide)
abbrev pCX:=B 9 Ri (w (o Rj Rj) (j Rj (k (c pCW pCW) (m (d Rk Rk) (m Rk (n re6 (k aV (k bF Mt))))))))
lemma pCY:Aug 1 8 18 0 36 0 6:=matrix_leaf (by decide)
lemma pCZ:Aug 1 18 29 0 144 21 0:=matrix_leaf (by decide)
abbrev pC0:=C 90 (D 21 pCO pCO) (B 45 (B 27 Ri pCX) (B 27 Ri (B 27 (c (i (e (e (d Np Np) b1) (d pCY pCY)) (d pz8 pz8)) (d pCZ pCZ)) pCX)))
lemma pC1:Aug 1 6 28 0 126 7 0:=matrix_leaf (by decide)
abbrev pC2:=d pC1 pC1
abbrev pC3:=c py4 Nc
abbrev Rl:=e pCK (c pC2 pC3)
abbrev pC4:=v (j (r EB EB) Rl) (j Rl Rl)
lemma FL:Aug 1 5 57 0 115 34 0:=matrix_leaf (by decide)
abbrev pC5:=d FL FL
abbrev Rm:=d pC5 pC5
lemma Rn:Aug 1 17 57 0 578 23 0:=matrix_leaf (by decide)
abbrev pC6:=d Rn Rn
abbrev pC7:=x (B 11 pC4 pC4) (e (e (f (x FL (x FL (m (g (c f4 eV) w2) (k pu7 pvD)))) Rm) (f Rm Rm)) (d Rn (d pC6 pC6)))
lemma pC8:Aug 1 14 18 0 90 0 9:=matrix_leaf (by decide)
lemma zO:Aug 1 4 18 0 18 0 3:=matrix_leaf (by decide)
lemma pC9:Aug 1 7 18 0 54 0 4:=matrix_leaf (by decide)
lemma pDA:Aug 1 18 29 0 180 19 0:=matrix_leaf (by decide)
abbrev s3:=c (i (d pC8 pC8) (e (e b1 (d zO zO)) (d pC9 pC9))) (d pDA pDA)
abbrev pDB:=g pv4 (c pv5 cI)
abbrev Ro:=t pDB pDB
abbrev pDC:=i qU hP
abbrev Rp:=c pDC pDC
abbrev pDD:=h xC (d xB pxS)
abbrev Rq:=h xC pDD
abbrev FM:=m yP (m yP (q yP sC))
abbrev FN:=w (o Ro Ro) (j Ro (k (c Rp Rp) (k Rq (m yP FM))))
abbrev Rr:=B 9 s3 FN
abbrev Rs:=B 9 s3 Rr
abbrev pDE:=B 9 Rr Rr
abbrev pDF:=B 18 s3 (B 9 FN FN)
abbrev pDG:=B 18 pDF pDF
abbrev Rt:=c (c d7 a6) a8
abbrev pDH:=t Rt Rt
abbrev pDI:=r d7 d7
lemma Ru:Aug 1 4 18 0 36 9 0:=matrix_leaf (by decide)
abbrev pDJ:=d Ru Ru
lemma pDK:Aug 1 8 18 0 72 9 0:=matrix_leaf (by decide)
abbrev Rv:=B 27 s3 (B 9 (A 9 (w (o pDH pDH) (c (i (s pDI wV) B3) (i B3 B3))) (s (s Rh Rh) (e (e zN pDJ) (d pDK pDK)))) FN)
abbrev pDL:=d (n Q4 (i (s LF Pb) (d s1 (d s1 s1)))) (d pBR pBR)
lemma pDM:Aug 1 8 9 0 18 0 6:=matrix_leaf (by decide)
lemma pDN:Aug 1 7 9 0 9 0 6:=matrix_leaf (by decide)
abbrev pDO:=d pDN (d pDN Nv)
lemma rgN:Aug 1 2 7 1 5 1 0:=matrix_leaf (by decide)
abbrev pDP:=i (O 0 (B 1 L4 (h rgN y6)) Rb) (f hU (u psB yM))
abbrev pDQ:=F 5 (s pDL pDL) (F 2 (H 0 (n (e h0 h0) (n pDM (e QE (h e1 gC)))) (f pDO pDO)) (B 1 pDP pDP))
abbrev pDR:=B 11 pDQ pDQ
lemma pDS:Aug 1 4 8 0 20 3 0:=matrix_leaf (by decide)
abbrev zP:=d pDS pDS
abbrev pDT:=f O6 O6
abbrev pDU:=e pDT pDT
abbrev FO:=f bY E5
abbrev pDV:=i FO aC
abbrev Rw:=u Ka mA
abbrev Rx:=i Rw Rw
abbrev FP:=e j1 zP
abbrev pDW:=g (c Rx Rx) (c FP j0)
lemma rgO:Aug 1 2 16 0 4 14 0:=matrix_leaf (by decide)
abbrev pDX:=h pwZ prN
abbrev pDY:=h sT gE
abbrev Ry:=c (h rgO (c pDX pDX)) pDY
abbrev pDZ:=l xS Fs
abbrev pD0:=l (c (p hZ hJ) qY) (r gL gL)
lemma rgP:Aug 1 8 14 0 56 7 0:=matrix_leaf (by decide)
lemma Rz:Aug 1 8 14 0 56 0 4:=matrix_leaf (by decide)
abbrev pD1:=d rgP Rz
lemma pD2:Aug 1 8 28 0 144 10 0:=matrix_leaf (by decide)
abbrev pD3:=e (g Rx (F 1 j8 Fk)) (p Dz Nq)
lemma rgQ:Aug 1 14 33 0 231 0 7:=matrix_leaf (by decide)
abbrev pD4:=c (c q7 Ml) s0
abbrev pD5:=t e8 e8
abbrev pD6:=l pD4 pD5
lemma rgR:Aug 1 7 33 0 99 0 4:=matrix_leaf (by decide)
abbrev RA:=c j2 FD
lemma FQ:Aug 1 3 33 0 15 28 0:=matrix_leaf (by decide)
abbrev RB:=d pzN BA
abbrev pD7:=j (B 6 rgQ (v (h pA1 (c Fo (c jA jA))) (j QT pD6))) (e (n rgR (m pA1 (m RA QT))) (h (d FQ FQ) (c ppZ RB)))
abbrev pD8:=d DR DR
abbrev pD9:=c pD8 (c lV pt9)
abbrev FR:=e pD9 pD9
abbrev pEA:=e FR FR
lemma pEB:Aug 1 9 28 0 99 17 0:=matrix_leaf (by decide)
abbrev pEC:=i pN aO
abbrev pED:=c pEC pEC
lemma pEE:Aug 1 7 33 0 189 6 0:=matrix_leaf (by decide)
abbrev pEF:=h OL eD
abbrev RC:=t pEF pEF
abbrev pEG:=f pv8 pv8
lemma rgS:Aug 1 2 15 0 8 11 0:=matrix_leaf (by decide)
abbrev pEH:=c pDV fC
abbrev s4:=e rC rC
abbrev pEI:=h pv1 s4
abbrev RD:=d b4 b4
abbrev s5:=u wS RD
abbrev pEJ:=O 0 (B 1 rM Fh) (h rM (h rM s5))
abbrev pEK:=F 1 pEJ pEJ
abbrev FS:=c Fr bK
abbrev pEL:=e FS (c Ea Ea)
abbrev RE:=m zD sP
abbrev RF:=c eG eG
lemma pEM:Aug 1 8 18 0 54 0 5:=matrix_leaf (by decide)
abbrev pEN:=B 9 (r (h (l nP RC) (f pEG pEG)) (e (f (g wO (E 1 rgS (g bM pEH))) s4) (d pEI pEI))) (F 5 (F 2 pEK pEK) (j (B 1 pEL pEL) (d (e RE RF) (d pEM pEM))))
abbrev RG:=B 12 pEN pEN
abbrev pEO:=f (u iS mF) (i pn3 pn3)
lemma FT:Aug 1 5 17 0 40 9 0:=matrix_leaf (by decide)
abbrev FU:=d FT (d FT FT)
lemma rgT:Aug 1 2 17 0 16 9 0:=matrix_leaf (by decide)
abbrev RH:=c pT aA
abbrev pEP:=q x6 RH
abbrev pEQ:=q (y rgT (l aN ptM)) pEP
lemma RI:Aug 1 7 17 0 63 8 0:=matrix_leaf (by decide)
abbrev pER:=d RI RI
lemma RJ:Aug 1 9 14 0 63 7 0:=matrix_leaf (by decide)
abbrev pES:=d RJ RJ
abbrev RK:=d RJ (d pES pES)
abbrev RL:=Z 12 0 0 (V (U d0)) (U (V (U d0)))
abbrev FV:=d Nh Nh
abbrev pET:=c (O 0 vN RL) FV
abbrev pEU:=d mW mW
abbrev pEV:=Z 10 0 0 (U (V (U dJ))) (V (U dJ))
abbrev RM:=u d4 pEV
abbrev pEW:=F 2 (r pET pET) (F 2 (i pEU pEU) (F 2 (d QP QP) (F 1 RM RM)))
abbrev FW:=e mB mB
lemma zQ:Aug 1 5 15 0 45 6 0:=matrix_leaf (by decide)
abbrev FX:=d zQ zQ
abbrev pEX:=F 2 (e FW FX) (i (e (y c0 pBT) eG) Qt)
lemma rgU:Aug 1 5 18 0 15 15 0:=matrix_leaf (by decide)
lemma rgV:Aug 1 6 18 0 18 15 0:=matrix_leaf (by decide)
lemma pEY:Aug 1 6 18 0 18 0 5:=matrix_leaf (by decide)
abbrev pEZ:=d pEY pEY
abbrev RN:=c k1 iC
abbrev pE0:=d (c Qs Dg) RN
lemma pE1:Aug 1 3 57 0 87 28 0:=matrix_leaf (by decide)
lemma rgW:Aug 1 6 28 0 0 28 0:=matrix_leaf (by decide)
lemma rgX:Aug 1 6 28 0 0 0 6:=matrix_leaf (by decide)
abbrev pE2:=d LI CK
abbrev zR:=v (d pE1 pE1) (A 6 (d rgW rgX) (A 6 pE2 (A 6 lP (s b5 m4))))
abbrev pE3:=v zR zR
abbrev pE4:=B 12 pE3 pE3
lemma pE5:Aug 1 19 57 0 551 28 0:=matrix_leaf (by decide)
abbrev pE6:=d pE5 pE5
abbrev pE7:=d pE6 pE6
abbrev pE8:=e (B 24 pE4 pE4) (d pE7 pE7)
abbrev FY:=B 48 pE8 pE8
abbrev pE9:=B 96 FY FY
abbrev pFA:=H 192 pE9 pE9
abbrev pFB:=H 384 pFA pFA
lemma RO:Aug 1 5 14 0 55 3 0:=matrix_leaf (by decide)
abbrev pFC:=d RO RO
lemma RP:Aug 1 7 7 0 14 0 5:=matrix_leaf (by decide)
abbrev pFD:=d RP RP
abbrev pFE:=d RP (d pFD pFD)
abbrev pFF:=h (h f4 pFC) (d (i q4 q4) (i pFE pFE))
lemma rgY:Aug 1 7 14 0 42 8 0:=matrix_leaf (by decide)
abbrev pFG:=d iR iR
abbrev RQ:=H 0 pFG pFG
abbrev pFH:=d pt1 (d N2 N2)
lemma RR:Aug 1 6 15 0 36 9 0:=matrix_leaf (by decide)
abbrev RS:=c (e d9 pxS) (d RR RR)
lemma pFI:Aug 1 5 57 0 140 29 0:=matrix_leaf (by decide)
lemma rgZ:Aug 1 2 29 0 28 15 0:=matrix_leaf (by decide)
abbrev RT:=l (h rB xX) (y rgZ (l eV (c Mh aN)))
lemma rg0:Aug 1 3 57 0 84 29 0:=matrix_leaf (by decide)
abbrev RU:=c pAE hC
abbrev pFJ:=q RT (q rg0 RU)
abbrev RV:=x pFI pFJ
abbrev pFK:=D 5 pFI RV
abbrev pFL:=E 20 (k (g pFF pFF) (q (c (d rgY (i pmI pmI)) (u qQ (h (c v2 (c RQ RQ)) pFH))) (q RS (n RS (k Rq (m nM (m nM (m nM (k qQ EZ))))))))) (B 10 (w RV RV) (D 5 pFK pFK))
lemma RW:Aug 1 9 57 0 261 28 0:=matrix_leaf (by decide)
abbrev pFM:=d RW RW
lemma rg1:Aug 1 5 57 0 90 39 0:=matrix_leaf (by decide)
lemma pFN:Aug 1 2 29 0 34 12 0:=matrix_leaf (by decide)
abbrev RX:=n rg1 (m (c xG (f pFN pFN)) (l pBM pv9))
abbrev pFO:=v (d RW pFM) (j RX RX)
lemma FZ:Aug 1 11 57 0 363 24 0:=matrix_leaf (by decide)
lemma pFP:Aug 1 3 57 0 57 38 0:=matrix_leaf (by decide)
abbrev RY:=l bM r6
abbrev pFQ:=f pFP (f OS (d OS OS))
abbrev pFR:=d FZ FZ
abbrev RZ:=d FZ (d pFR pFR)
abbrev pFS:=C 15 (D 25 pFL pFL) (B 9 pFO (n pFO (f (d (n FZ (h (n pFP (l pCC (l p6 RY))) (e pFQ pFQ))) RZ) (d RZ RZ))))
abbrev pFT:=v pFM zR
abbrev pFU:=B 6 pFT pFT
abbrev pFV:=B 12 pFU pFU
abbrev R0:=B 9 zR (E 6 RU (m RU RX))
lemma zS:Aug 1 17 57 0 476 29 0:=matrix_leaf (by decide)
abbrev pFW:=d zS zS
abbrev pFX:=d pFW pFW
abbrev F0:=g (c rD a8) nC
lemma pFY:Aug 1 6 15 0 84 1 0:=matrix_leaf (by decide)
abbrev pFZ:=h F0 (c pC2 (c py4 (d pFY pFY)))
abbrev R1:=D 2 F0 F0
abbrev pF0:=l p6 w8
lemma R2:Aug 1 33 57 0 924 29 0:=matrix_leaf (by decide)
abbrev pF1:=d R2 R2
lemma rg2:Aug 1 2 15 0 14 8 0:=matrix_leaf (by decide)
abbrev pF2:=l (h rB (c rH rH)) (l Qu (y rg2 (c (y C6 Mi) jQ)))
abbrev pF3:=B 2 pF2 pF2
abbrev pF4:=D 4 pF3 pF3
abbrev R3:=D 2 RT RT
abbrev pF5:=C 17 (C 8 pF4 pF4) (B 17 zS (B 17 zS (C 9 (z R3 R3) (w R3 pFJ))))
lemma pF6:Aug 1 2 57 0 76 19 0:=matrix_leaf (by decide)
abbrev pF7:=o OU (r OU OU)
abbrev pF8:=E 6 (f pF6 pF6) (k pF7 (e (k pwI f3) (c aV b7)))
lemma pF9:Aug 1 17 57 0 646 19 0:=matrix_leaf (by decide)
abbrev pGA:=D 99 (D 51 (B 24 pFV pFV) (f (E 30 (B 15 zR R0) (D 15 R0 R0)) (d zS (d pFX pFX)))) (B 45 (B 33 (d (C 17 (o pFZ pFZ) (C 9 (z R1 R1) (w R1 (m F0 (l pCC pF0))))) pF1) pF5) (B 12 pF5 (d (e (v pF8 pF8) (d pF9 pF9)) (d R2 pF1))))
abbrev pGB:=D 396 (B 130 (F 96 FY FY) (F 65 pFS pFS)) (F 198 pGA pGA)
lemma rwC:Aug 57 130 184 3695 0 0 0:=L 2972 (A 360 (H 99 (B 132 pC0 pC0) (D 45 (B 27 pC7 pC7) (E 27 (B 9 Rs Rs) (D 18 Rs (B 18 s3 pDE))))) (B 189 (F 99 (D 36 pDG pDG) (D 45 (B 27 Rv (B 27 s3 Rv)) (B 18 Rv pDE))) (C 99 (A 46 (H 22 pDR pDR) (B 24 (B 12 (B 6 (o (g (i (F 1 yG (i pzE zP)) pDU) (F 1 pDU (i (e (c pDV aQ) (p aO dD)) (i Fd Fe)))) (r pDW pDW)) (v (e Ry Ry) (v Ry (j pDZ pD0)))) (B 9 (F 2 (e (c (i (e rR r1) PO) pD1) (d pD2 pD2)) (F 1 pD3 pD3)) pD7)) (B 21 (s (d pEA pEA) (j (d FR FR) (n pEB (n pEB (j (c pED pED) (m (c ptV h5) (g yZ r0))))))) (B 9 (C 9 (e (m QW (m pA4 FC)) (d pEE pEE)) (v (m QW (m QW FC)) (j FC FC))) pD7)))) (A 51 (H 24 RG RG) (H 27 RG (H 14 (H 6 (x (i (F 1 pEO pEO) (i (f (h lI fN) pB8) (f hU (u pL B9)))) (e (D 5 FU (x FT pEQ)) (d RI (d pER pER)))) (O 0 (d (F 6 ptG (E 6 c0 (G 3 b5 rE))) RK) (f RK RK))) (D 6 (B 4 pEW pEW) (B 2 (B 2 pEX pEX) (o (h rgU (d rgV (d pEZ pEZ))) (t pE0 pE0)))))))))) (C 1436 (A 768 pFB pFB) (A 718 pGB pGB))
abbrev R4:=g O5 (T 1 bW (S 0 (f eY g1) cT))
abbrev pGC:=r R4 R4
abbrev s6:=o R4 pGC
abbrev F1:=j pGC s6
abbrev pGD:=u dL (H 0 Rb Rb)
abbrev pGE:=d CO (d CO CO)
abbrev pGF:=i pGE pGE
lemma R5:Aug 1 5 15 0 35 8 0:=matrix_leaf (by decide)
abbrev pGG:=d R5 (d R5 R5)
abbrev pGH:=e pGG pGG
lemma R6:Aug 1 10 29 0 100 19 0:=matrix_leaf (by decide)
abbrev pGI:=d R6 (d R6 R6)
abbrev pGJ:=c (c (i pGD (d pGF pGF)) (d pGH pGH)) (d pGI pGI)
abbrev pGK:=x F1 F1
abbrev pGL:=B 10 pGK pGK
abbrev pGM:=f Px y6
abbrev pGN:=f pGM pGM
abbrev pGO:=H 0 (d wU wU) (f aK vZ)
abbrev pGP:=c (f pGN pGN) pGO
abbrev F2:=f fZ fZ
abbrev s7:=f F2 F2
lemma R7:Aug 1 12 29 0 228 10 0:=matrix_leaf (by decide)
abbrev pGQ:=d R7 (d R7 R7)
abbrev pGR:=n s6 s6
abbrev pGS:=D 6 pGR pGR
abbrev pGT:=C 24 (h s6 (c (c (f pGP pGP) (f s7 s7)) (d pGQ pGQ))) (C 12 pGS pGS)
abbrev R8:=j s6 s6
abbrev s8:=v F1 R8
lemma pGU:Aug 1 22 29 0 220 19 0:=matrix_leaf (by decide)
abbrev R9:=d w3 w3
lemma pGV:Aug 1 7 22 0 66 0 4:=matrix_leaf (by decide)
lemma pGW:Aug 1 15 22 0 110 0 10:=matrix_leaf (by decide)
abbrev Sa:=d s8 (c (d pGU pGU) (i (e (e a4 R9) (d pGV pGV)) (d pGW pGW)))
abbrev Sb:=B 11 s8 Sa
abbrev pGX:=B 22 (B 22 s8 Sb) (B 11 Sa Sa)
abbrev Sc:=F 110 (B 54 (C 40 (h F1 (f pGJ pGJ)) (D 20 pGL pGL)) (B 27 pGT pGT)) (D 55 pGX pGX)
lemma pGY:Aug 1 3 58 0 105 23 0:=matrix_leaf (by decide)
lemma rg3:Aug 1 3 58 0 14 54 0:=matrix_leaf (by decide)
lemma Sd:Aug 1 6 58 0 138 35 0:=matrix_leaf (by decide)
lemma iD:Aug 1 11 58 0 198 40 0:=matrix_leaf (by decide)
abbrev Se:=y nC (t nC nC)
abbrev pGZ:=B 11 iD (B 11 iD (v (m (g nC nC) (g pF0 (g aE yN))) (k Se Se)))
abbrev pG0:=B 11 iD (B 11 iD (B 11 iD pGZ))
abbrev pG1:=B 11 iD pG0
lemma pG2:Aug 1 5 29 0 45 20 0:=matrix_leaf (by decide)
abbrev pG3:=d pG2 pG2
lemma pG4:Aug 1 6 29 0 54 20 0:=matrix_leaf (by decide)
abbrev pG5:=n pG4 (n pG4 Se)
abbrev pG6:=D 6 (f (d (m (g f4 q6) (k p6 f3)) (c jE pw9)) (d pG3 pG3)) (q pG5 pG5)
abbrev pG7:=D 11 pG6 pG6
abbrev pG8:=d (c (v (j (g d7 d7) py9) (k wV wV)) (u b9 (p c4 (i B5 B5)))) (c (i dG poE) (i xJ poE))
abbrev pG9:=B 11 pG8 pG8
lemma Sf:Aug 1 11 29 0 99 20 0:=matrix_leaf (by decide)
abbrev pHA:=d Sf Sf
abbrev pHB:=d Sf (d pHA pHA)
abbrev pHC:=h m0 (e yL yL)
abbrev s9:=d (m j7 (m j7 f3)) (d pHC pHC)
abbrev pHD:=a 0 vB pmE
abbrev pHE:=d pHD pHD
abbrev pHF:=f pAT pAT
abbrev zT:=c dE (c dJ dJ)
lemma pHG:Aug 1 4 15 0 12 12 0:=matrix_leaf (by decide)
abbrev F3:=m mY EI
lemma F4:Aug 1 4 15 0 36 6 0:=matrix_leaf (by decide)
lemma tA:Aug 1 5 15 0 15 0 4:=matrix_leaf (by decide)
lemma zU:Aug 1 5 15 0 15 12 0:=matrix_leaf (by decide)
abbrev Sg:=d zU zU
abbrev Sh:=d tA (d zU Sg)
abbrev pHH:=j s9 (f (m zT (n pHG F3)) (h F4 Sh))
abbrev pHI:=F 12 (q (q s9 s9) (s (H 0 pHE pHE) (f (d (i (e DO bF) dL) (i DQ DQ)) (i pHF pHF)))) (B 6 pHH pHH)
abbrev F5:=e qU qU
abbrev F6:=i qU (d xU Ch)
abbrev pHJ:=p F5 F6
lemma pHK:Aug 1 6 30 0 42 23 0:=matrix_leaf (by decide)
abbrev Si:=S 0 q6 eE
abbrev pHL:=k Dl Me
abbrev pHM:=j s9 (d (e pHL (f pyE pyE)) (e pwQ pwQ))
abbrev pHN:=C 12 (j (k s9 s9) (q (c pHJ pHJ) (n pHK (n pHK (o Si (r Si Si)))))) (A 6 pHM pHM)
abbrev pHO:=f yI yI
lemma rg4:Aug 1 4 12 0 8 10 0:=matrix_leaf (by decide)
abbrev pHP:=p iK (W 0 vL vL)
abbrev Sj:=g hH pHP
abbrev pHQ:=B 1 F4 Sj
abbrev pHR:=t pHQ pHQ
abbrev pHS:=A 4 (F 2 (i pHO pHO) (h (B 2 rg4 pt6) (c l8 l8))) (o pHR pHR)
abbrev Sk:=B 1 l0 Dm
abbrev n0:=i h7 h7
abbrev pHT:=h (c Sk n0) (f wI wI)
abbrev pHU:=c (u iS hQ) sW
abbrev Sl:=p d5 q4
abbrev Sm:=e PD PD
abbrev pHV:=l (i Sl Sl) (i (e (D 2 Cc (g d2 d2)) PD) Sm)
abbrev pHW:=D 11 (B 6 pHS pHS) (B 4 (A 5 (F 1 pHT pHT) (o (f pHL (h mG fZ)) (t pHU pHU))) (B 2 pHV pHV))
abbrev pHX:=F 23 pHW pHW
abbrev rg5:=H 520 (B 209 Sc Sc) (B 311 Sc (B 176 (F 66 (C 44 (D 11 (B 11 (e (m pGY (m pGY (n rg3 (g (l aV O1) (g aV (g bF pEH)))))) (d Sd (d Sd Sd))) pGZ) pG1) (A 22 pG7 pG7)) (C 11 (D 44 pG0 (A 22 pG9 pG9)) (D 11 (c pHB pHB) (B 11 (d iD iD) (B 11 iD pG1))))) (F 92 (F 42 (F 21 pHI pHI) (B 21 pHN pHN)) (F 46 pHX pHX))))
abbrev Sn:=C 12 s8 (v R8 R8)
abbrev So:=F 23 (C 11 s8 s8) Sn
lemma pHY:Aug 1 29 90 0 900 0 19:=matrix_leaf (by decide)
abbrev pHZ:=c a4 Lp
lemma pH0:Aug 1 4 90 0 90 0 3:=matrix_leaf (by decide)
lemma pH1:Aug 1 7 90 0 270 0 4:=matrix_leaf (by decide)
lemma pH2:Aug 1 15 90 0 450 0 10:=matrix_leaf (by decide)
abbrev F7:=d So (e (d pHY pHY) (e (e (e (c (c a4 a4) pHZ) (d pH0 pH0)) (d pH1 pH1)) (d pH2 pH2)))
lemma pH3:Aug 1 29 46 0 460 0 19:=matrix_leaf (by decide)
lemma pH4:Aug 1 4 46 0 46 0 3:=matrix_leaf (by decide)
lemma pH5:Aug 1 7 46 0 138 0 4:=matrix_leaf (by decide)
lemma pH6:Aug 1 15 46 0 230 0 10:=matrix_leaf (by decide)
abbrev Sp:=F 46 (C 22 Sb Sb) (B 23 Sn (d Sn (i (d pH3 pH3) (e (e (e pHZ (d pH4 pH4)) (d pH5 pH5)) (d pH6 pH6)))))
abbrev pH7:=B 45 F7 F7
abbrev pH8:=B 135 Sp (B 90 F7 Sp)
abbrev pH9:=A 855 rg5 (D 450 (B 180 (B 180 F7 (B 90 (B 45 So So) Sp)) (B 90 pH7 pH7)) (B 225 pH8 pH8))
lemma rwD:Aug 58 124 179 3586 0 0 0:=C 1793 pH9 pH9
lemma F8:Aug 1 3 30 0 30 0 2:=matrix_leaf (by decide)
abbrev Sq:=g RY x0
abbrev Sr:=u jL pFH
lemma Ss:Aug 1 3 15 0 6 13 0:=matrix_leaf (by decide)
abbrev tB:=h (d Ss Ss) ppZ
abbrev pIA:=c tB tB
lemma rg6:Aug 1 8 30 0 120 0 4:=matrix_leaf (by decide)
lemma rg7:Aug 1 2 30 0 12 24 0:=matrix_leaf (by decide)
abbrev pIB:=c wQ sW
abbrev pIC:=s (e tB tB) (j tB (e pIB Sr))
lemma rg8:Aug 1 7 58 0 161 35 0:=matrix_leaf (by decide)
lemma rg9:Aug 1 8 58 0 184 35 0:=matrix_leaf (by decide)
abbrev pID:=o DU DU
abbrev St:=B 8 rg9 (A 4 pID pID)
abbrev pIE:=F 31 (F 6 (j (e (h (q F8 Sq) (c Sr Sr)) pIA) (j pIA (n rg6 (e (m rg7 Sq) (c pxC pxC))))) (s pIC pIC)) (C 16 (C 8 (B 7 rg8 (z (g (l aE RY) (g aE M7)) (l DU DU))) St) (C 8 St St))
abbrev pIF:=e rC s4
abbrev pIG:=e rC (e pIF pIF)
lemma pIH:Aug 1 29 30 0 450 0 14:=matrix_leaf (by decide)
abbrev pII:=i (i rC (e pIG pIG)) (d pIH pIH)
lemma pIJ:Aug 1 2 15 0 22 4 0:=matrix_leaf (by decide)
abbrev pIK:=c d9 (f pIJ pIJ)
lemma pIL:Aug 1 2 29 0 44 7 0:=matrix_leaf (by decide)
abbrev pIM:=c pIK (f pIL pIL)
abbrev pIN:=c gA a8
abbrev Su:=g (g a8 DK) FK
abbrev pIO:=D 2 pIM Su
abbrev Sv:=o pIO pIO
lemma rhA:Aug 1 2 58 0 23 47 0:=matrix_leaf (by decide)
lemma pIP:Aug 1 3 29 0 42 15 0:=matrix_leaf (by decide)
abbrev pIQ:=d pIP pIP
abbrev pIR:=f pIQ pIQ
lemma pIS:Aug 1 2 29 0 42 8 0:=matrix_leaf (by decide)
abbrev pIT:=E 4 (c (f pIS pIS) pIK) (o Su Su)
lemma pIU:Aug 1 4 29 0 60 14 0:=matrix_leaf (by decide)
abbrev F9:=f cL (d CF CF)
abbrev Sw:=g QF (c (H 0 F9 (d fF fF)) FV)
abbrev pIV:=y (c s4 (d pIU pIU)) (g Sw Sw)
abbrev Sx:=D 2 pIV pIV
abbrev pIW:=g Sw (g QF (c (f Fh (d rM rM)) FV))
lemma rhB:Aug 1 2 58 0 32 42 0:=matrix_leaf (by decide)
lemma pIX:Aug 1 4 58 0 168 16 0:=matrix_leaf (by decide)
lemma pIY:Aug 1 8 29 0 136 12 0:=matrix_leaf (by decide)
abbrev pIZ:=i pBH pAC
abbrev pI0:=i (d poN xW) (f pIZ pIZ)
abbrev Sy:=d fY fY
lemma zV:Aug 1 8 15 0 75 0 3:=matrix_leaf (by decide)
abbrev Sz:=h cI F2
abbrev pI1:=d zV Sz
lemma rhC:Aug 1 2 29 0 24 17 0:=matrix_leaf (by decide)
lemma pI2:Aug 1 10 29 0 170 12 0:=matrix_leaf (by decide)
abbrev pI3:=e (y rhC (l Qu (e Na ppN))) (d pI2 pI2)
abbrev pI4:=B 4 (s (F 1 pI0 pI0) (i (f (d x3 fY) Sy) pI1)) (B 2 pI3 pI3)
abbrev pI5:=B 18 (j (D 2 pIW pIW) (d (e (m rhB (g pCJ (g aE (h OL mV)))) (d pIX pIX)) (c (e s4 s4) (d pIY pIY)))) (A 9 pI4 pI4)
lemma rhD:Aug 1 4 7 0 12 4 0:=matrix_leaf (by decide)
abbrev SA:=f eZ eZ
abbrev pI6:=g nP (c (B 1 rhD (G 1 a0 pzD)) SA)
abbrev pI7:=t pI6 pI6
abbrev pI8:=D 2 pI7 pI7
abbrev pI9:=z pI8 pI8
abbrev pJA:=F 8 pI9 pI9
abbrev SB:=g O5 (g bW (S 0 fS cT))
abbrev SC:=o SB (r SB SB)
lemma pJB:Aug 1 6 29 0 60 19 0:=matrix_leaf (by decide)
abbrev pJC:=D 6 SC (n SC (d SC (c RS (d pJB pJB))))
abbrev pJD:=C 9 pJC pJC
abbrev SD:=A 118 (B 37 (B 43 pIE pIE) (F 22 (B 15 pII (d (C 8 (z (m pIM (l (f pIN x8) (D 2 w6 (g DK q6)))) Sv) (z Sv Sv)) pII)) (C 8 (z (D 8 (h (D 2 rhA (g nC (g a8 Ez))) (c pIR pIR)) (B 4 pIT pIT)) Sx) (z Sx Sx)))) (F 68 (C 25 pI5 pI5) (B 36 (F 16 pJA pJA) (C 18 pJD pJD)))
abbrev SE:=B 241 SD SD
abbrev SF:=B 482 SE SE
lemma rwE:Aug 58 125 180 3615 0 0 0:=F 1928 (D 964 (B 482 SD SE) SF) (D 964 SF SF)
abbrev pJE:=d nR (d nR nR)
abbrev pJF:=e qQ qQ
abbrev pJG:=p qQ (i pAD pAD)
lemma rhE:Aug 1 2 14 0 4 12 0:=matrix_leaf (by decide)
abbrev pJH:=e (f (E 1 rhE wD) nP) (f nP nP)
lemma SG:Aug 1 5 7 0 5 6 0:=matrix_leaf (by decide)
abbrev SH:=B 1 SG (i Qi hQ)
abbrev pJI:=i SH (d pBQ pBQ)
abbrev pJJ:=t pJI pJI
abbrev pJK:=H 2 pJJ pJJ
abbrev pJL:=d Ss prP
abbrev pJM:=F 1 yV yV
lemma SI:Aug 1 3 15 0 9 12 0:=matrix_leaf (by decide)
abbrev pJN:=f SI (f yP pqF)
abbrev pJO:=f pJN pJN
abbrev SJ:=n (e (d tA Sg) (e pJL pJL)) (e (l (d pvA d5) pJM) pJO)
abbrev pJP:=q SJ SJ
lemma rhF:Aug 1 3 30 0 15 25 0:=matrix_leaf (by decide)
abbrev zW:=h w5 (f DL DL)
abbrev pJQ:=h (d rhF zW) (f zW zW)
abbrev pJR:=c (p (m lZ psV) (d LG LH)) (d Q3 (d Q3 Q3))
abbrev pJS:=D 6 (d (h (c DC mV) (c pp0 pp0)) pJQ) (n pJR pJR)
lemma Ga:Aug 1 3 30 0 45 15 0:=matrix_leaf (by decide)
abbrev Gb:=c eE mV
lemma rhG:Aug 1 4 30 0 0 30 0:=matrix_leaf (by decide)
lemma rhH:Aug 1 4 30 0 0 0 4:=matrix_leaf (by decide)
abbrev pJT:=d rhG rhH
lemma SK:Aug 1 3 30 0 75 5 0:=matrix_leaf (by decide)
abbrev pJU:=f SK (d SK SK)
lemma SM:Aug 1 7 14 0 63 5 0:=matrix_leaf (by decide)
abbrev pJV:=d SM (d SM SM)
abbrev pJW:=s (d pJV pJV) (f (n N6 (n N6 (c pt7 po9))) (d N6 Rp))
lemma zX:Aug 1 3 15 0 18 9 0:=matrix_leaf (by decide)
abbrev pJX:=h zX (f Pj Pj)
abbrev pJY:=j pJX (m (c hF eL) (c wQ o9))
lemma zY:Aug 1 5 15 0 30 9 0:=matrix_leaf (by decide)
abbrev pJZ:=d zY zY
abbrev pJ0:=d CT pJZ
abbrev Gc:=f zX Pj
abbrev pJ1:=e Gc Gc
lemma rhI:Aug 1 2 22 0 16 14 0:=matrix_leaf (by decide)
abbrev pJ2:=y rhI (g d3 d3)
abbrev SN:=d MX DB
abbrev SO:=d p8 dG
abbrev pJ3:=c SO SO
abbrev pJ4:=F 2 (i pJY (e pJ0 pJ1)) (e (h pJ2 (c SN SN)) (e pJ3 pJ3))
abbrev tC:=c (S 0 aG cT) h5
abbrev pJ5:=c (i pwR mO) PS
abbrev zZ:=e fJ fJ
abbrev z0:=e dW dW
abbrev Gd:=e z0 z0
abbrev SP:=e (e (y rdH (g dH dH)) (c z0 z0)) (c Gd Gd)
abbrev pJ6:=i (i (O 1 dV Cu) zZ) Gd
abbrev pJ7:=g w8 rA
lemma pJ8:Aug 1 2 30 0 18 21 0:=matrix_leaf (by decide)
abbrev SQ:=i QG (e c4 sS)
abbrev pJ9:=e (j Pw (e pJ7 (h pJ8 (c eW eW)))) (c SQ SQ)
abbrev pKA:=i pJY (e pJX pJ1)
abbrev pKB:=d PP PP
lemma pKC:Aug 1 5 22 0 0 0 5:=matrix_leaf (by decide)
abbrev pKD:=n pKA (j (c pKB pKB) (d (g (i (y i8 pvZ) xQ) (i Qs xQ)) (e a4 (d pKC pKC))))
abbrev pKE:=F 6 pKD pKD
lemma rhJ:Aug 1 11 15 0 33 12 0:=matrix_leaf (by decide)
abbrev pKF:=i (i (m fL (m vE plT)) (e MR MR)) (d rhJ SQ)
abbrev pKG:=s pKF pKF
lemma rhK:Aug 1 5 60 0 60 48 0:=matrix_leaf (by decide)
abbrev SR:=m (c yL yL) (k p3 (c Me o9))
lemma rhL:Aug 1 11 30 0 89 22 0:=matrix_leaf (by decide)
abbrev SS:=g w8 yN
abbrev pKH:=c (u E5 b0) aP
lemma rhM:Aug 1 11 30 0 88 22 0:=matrix_leaf (by decide)
abbrev pKI:=f fG rgK
abbrev pKJ:=e (g jD (i (e pKI a9) b4)) py0
abbrev Ge:=c qJ qJ
abbrev SU:=c pvK jW
abbrev pKK:=h w5 (c fY fY)
lemma Gf:Aug 1 2 30 1 29 0 0:=matrix_leaf (by decide)
abbrev pKL:=e (t Gf Gf) pJT
abbrev pKM:=o (j Ge (e SU EQ)) (o pKK pKL)
abbrev Gg:=c cI cI
abbrev pKN:=e f9 f9
abbrev e9:=u a1 e6
lemma rhN:Aug 1 9 11 0 0 0 9:=matrix_leaf (by decide)
lemma rhO:Aug 1 9 11 0 0 11 0:=matrix_leaf (by decide)
abbrev pKO:=c e9 (d rhN rhO)
abbrev pKP:=e (e puG (c pKN pKN)) pKO
abbrev pKQ:=w (A 5 pKM pKM) (l (r (o nK pKL) (e (e (f Gf DL) Gg) (e Gg Gg))) (F 1 pKP pKP))
abbrev pKR:=p eC zZ
abbrev SV:=c pKR pKR
abbrev pKS:=j SV (j sH (e PR sH))
abbrev pKT:=e FW FW
lemma SW:Aug 1 2 11 0 8 7 0:=matrix_leaf (by decide)
abbrev SX:=G 2 iT (e KH eB)
abbrev pKU:=e r9 r9
abbrev pKV:=e pKU pKU
abbrev pKW:=l (e (d Py Py) pKT) (i (y SW SX) pKV)
abbrev pKX:=o pKW pKW
abbrev pKY:=F 8 (j (k pKS pKS) (j (c SV SV) (j pyA (e (g (g Cb Cb) (c prC aL)) pyA)))) (F 4 pKX pKX)
abbrev pKZ:=B 17 pKY pKY
lemma SY:Aug 1 14 15 0 126 6 0:=matrix_leaf (by decide)
lemma pK0:Aug 1 5 15 0 55 4 0:=matrix_leaf (by decide)
abbrev pK1:=e DK (d pK0 pK0)
abbrev pK2:=B 1 pK1 pK1
lemma tD:Aug 1 7 15 0 60 0 3:=matrix_leaf (by decide)
abbrev pK3:=n (B 4 SY (o pK2 pK2)) (e (q (h (d qK qK) C0) (m F4 (m F4 (k wP (u Eg wP))))) (d tD (d tD (d tD sN))))
lemma n1:Aug 1 7 11 0 22 0 5:=matrix_leaf (by decide)
abbrev SZ:=d n1 (d n1 xJ)
abbrev pK4:=u vA iT
abbrev pK5:=d pK4 pK4
abbrev pK6:=f CH p2
lemma Gh:Aug 1 6 8 0 18 5 0:=matrix_leaf (by decide)
abbrev pK7:=c bP (d CU CU)
abbrev pK8:=e pK7 pK7
abbrev pK9:=i (u (t eF eF) (h M0 (f Da Da))) (d pK8 pK8)
abbrev pLA:=D 4 (s (f n1 (d n1 (d n1 SZ))) (H 3 (H 0 pK5 pK5) (q (e pK6 pK6) (n Gh (i u5 On))))) (B 2 pK9 pK9)
lemma S0:Aug 1 15 29 0 240 13 0:=matrix_leaf (by decide)
abbrev pLB:=d S0 S0
abbrev S1:=h EI pwB
abbrev S2:=d Lt hH
lemma S3:Aug 1 3 8 0 12 4 0:=matrix_leaf (by decide)
abbrev Gi:=i Dk Dk
abbrev pLC:=s (i S2 S2) (i (m S3 EZ) Gi)
abbrev pLD:=G 3 (j S1 S1) (s (p (O 0 NK jO) (h bL (d N1 m8))) pLC)
abbrev pLE:=B 9 pLB pLD
abbrev S4:=d S0 pLB
abbrev pLF:=H 27 (H 14 (H 7 pK3 pK3) (H 7 pLA pLA)) (D 9 (B 9 pLE (d pLD S4)) (d pLE (d S4 S4)))
lemma rhP:Aug 1 5 10 0 40 2 0:=matrix_leaf (by decide)
abbrev pLG:=e (p (i g7 (f Bn Bn)) (h (f px3 px3) (d MM rhP))) pxQ
abbrev pLH:=h jS (c cM jK)
lemma pLI:Aug 1 2 30 0 10 25 0:=matrix_leaf (by decide)
abbrev pLJ:=j (g pLG pLG) (j (c pLH pLH) (e (m pLI (g (l bS r6) x0)) (f pxG pxG)))
abbrev S5:=f (g O1 yN) (c b7 jW)
abbrev pLK:=e (m pJU S5) pJQ
abbrev pLL:=f Ga hC
lemma S6:Aug 1 2 60 0 60 30 0:=matrix_leaf (by decide)
lemma S7:Aug 1 2 60 0 60 0 1:=matrix_leaf (by decide)
abbrev S8:=h S6 (f S7 S7)
abbrev S9:=c (B 1 psU (h sJ DS)) (c psG y4)
abbrev pLM:=t S9 S9
abbrev pLN:=E 4 S9 (o pLM pLM)
abbrev pLO:=F 5 pLN pLN
lemma rhQ:Aug 1 15 29 0 225 14 0:=matrix_leaf (by decide)
abbrev pLP:=f j7 j7
abbrev pLQ:=p po9 (h iW jA)
lemma rhR:Aug 1 7 29 0 77 18 0:=matrix_leaf (by decide)
lemma rhS:Aug 1 8 29 0 128 13 0:=matrix_leaf (by decide)
abbrev pLR:=g Nf Sj
abbrev pLS:=x pLO (F 2 (n rhQ (G 3 (e (h j7 pwU) (e pLP pLP)) (s pLQ (e x3 zT)))) (o (d rhR (c prJ (c q5 q5))) (B 2 rhS (r pLR pLR))))
abbrev pLT:=A 15 pLS pLS
lemma pLU:Aug 1 14 15 0 154 4 0:=matrix_leaf (by decide)
abbrev pLV:=d pLU pLU
abbrev pLW:=e aF pO
abbrev pLX:=F 1 pLV (e (g po6 (h eY (h g1 aP))) (i pLW (e eS eS)))
abbrev pLY:=B 10 (F 1 pLX pLX) pLO
abbrev Gj:=f wB poA
abbrev Gk:=f Gj Gj
abbrev pLZ:=s (f Gk Gk) (m Gk (f (s (i rQ rQ) puU) Gk))
abbrev pL0:=c d0 l1
abbrev tE:=O 0 hF rV
abbrev Gl:=c tE tE
abbrev Ta:=u FH tE
abbrev pL1:=g Gl (c Ta m1)
abbrev Tb:=c vD OY
abbrev pL2:=h sC Tb
lemma rhT:Aug 1 11 15 0 45 0 8:=matrix_leaf (by decide)
abbrev pL3:=d (j (d zU EV) pL2) (d rhT (e cI (e fY fY)))
abbrev pL4:=d ptH D6
abbrev pL5:=c pL4 pL4
abbrev pL6:=e Cg Cg
abbrev pL7:=i (p CY lA) (i xD xD)
abbrev Tc:=F 5 (s pL3 pL3) (w (d pL5 pL5) (B 2 (h prF (c pL6 pL6)) (g pL7 pL7)))
abbrev pL8:=g x1 (c Ex fV)
abbrev Gm:=E 1 MY mZ
abbrev Gn:=g (g pL8 pL8) (c (g x1 (c Gm fV)) (h pLI (c b7 b7)))
abbrev Td:=q Gn Gn
abbrev pL9:=E 6 Gn Td
abbrev Go:=C 18 (E 12 Gn (v Td Td)) (C 9 pL9 pL9)
abbrev pMA:=B 66 (A 22 (A 11 (F 5 (s pLZ pLZ) (B 2 pKA (o (e (c (S 0 fO cG) Gj) (c (d K0 pL0) pnP)) (r pL1 pL1)))) Tc) (A 11 Tc Tc)) (B 33 Go Go)
abbrev Te:=c qS qS
abbrev pMB:=l (f Sq (d F8 F8)) (l (f b7 EN) (c (L 1 FH Ta) Te))
lemma rhU:Aug 1 11 60 0 120 0 9:=matrix_leaf (by decide)
abbrev pMC:=g DC DC
abbrev pMD:=e (j pMC SS) (c Pr Pr)
abbrev pME:=A 10 (w pMB (w (c (c EP EO) (c EO EO)) pMB)) (B 10 rhU (A 5 pMD pMD))
abbrev pMF:=h oN Lf
abbrev Gp:=B 1 vQ puF
abbrev pMG:=g pMF (p Gp pMF)
abbrev pMH:=g pMG pMG
abbrev z1:=f gY gY
abbrev pMI:=S 0 L8 mE
abbrev pMJ:=A 4 (l pMH pMH) (l (l (d zU (d tA tA)) (c (h Mi D1) (i z1 z1))) (h (g rA rA) (T 0 pMI pMI)))
abbrev pMK:=s (h Cn (e px2 px2)) (i (m nB (G 3 (H 0 BP BP) jJ)) (i O2 O2))
abbrev Tf:=k pMK pMK
abbrev pML:=c p5 PT
abbrev pMM:=f pML pML
abbrev Tg:=c eD DJ
abbrev pMN:=f Tg Tg
abbrev Th:=f cI (d jU jU)
abbrev pMO:=i iZ iZ
abbrev pMP:=k (d LI LJ) (c (i (n iV u5) yM) pMO)
lemma pMQ:Aug 1 5 11 0 11 0 4:=matrix_leaf (by decide)
abbrev pMR:=d pMQ nW
lemma pMS:Aug 1 8 11 0 11 0 7:=matrix_leaf (by decide)
abbrev pMT:=d pMS pAI
abbrev pMU:=i (h f2 (d pMQ pMR)) (d pMS pMT)
abbrev pMV:=g pMU pMU
abbrev pMW:=f pxU Th
lemma pMX:Aug 1 11 30 0 66 24 0:=matrix_leaf (by decide)
lemma rhV:Aug 1 5 30 0 30 24 0:=matrix_leaf (by decide)
lemma rhW:Aug 1 5 30 0 30 0 4:=matrix_leaf (by decide)
abbrev pMY:=j (d rhV rhW) (e (g O1 Oy) (c yF yF))
lemma rhX:Aug 1 6 30 0 6 29 0:=matrix_leaf (by decide)
abbrev pMZ:=j (n pMX (n pMX pMY)) (j (c Sh Sh) (n rhX (k LJ (c pp8 j3))))
abbrev pM0:=F 12 (F 5 (o (j (f pMN (c Th Th)) pMP) pMV) (o (j (c pMW pMW) pMP) pMV)) (F 6 pMZ pMZ)
abbrev pM1:=A 22 pM0 pM0
abbrev rhY:=C 451 (A 219 (B 121 (F 49 (F 25 (F 12 (D 8 (B 2 (i (j (c pJE pJE) (c (n pqN wV) pJF)) (i pJG pJG)) (F 1 pJH pJH)) (F 4 pJK pJK)) (H 6 pJP pJP)) (D 11 (D 7 pJS pJS) (B 6 (e (D 5 (h Ga (f hC hC)) (D 5 (f Gb Gb) (l pIB (c (F 1 mH mH) zH)))) (f (h w5 pJT) (f (h pnM (h pnM hC)) (f zW pJU)))) (k pJW pJW)))) (B 24 (B 15 (F 5 pJ4 pJ4) (B 6 (F 4 (j (o (e tC tC) (o tC (l yA (r Ez Ez)))) (g (r pJ5 pJ5) (i (i FJ zZ) (i PS PS)))) (F 2 SP (F 1 pJ6 pJ6))) (s pJ9 pJ9))) (F 12 pKE pKE))) (B 68 (B 30 (C 11 (A 6 pKG pKG) (w (v (d rhK (c Pw Pw)) (k SR SR)) (l (n rhL (j (c (h jS b7) qJ) (e SS (c pKH pKH)))) (B 2 rhM (g pKJ pKJ))))) (B 15 pKQ pKQ)) (B 34 pKZ pKZ))) (D 109 (A 55 pLF pLF) (B 54 (B 30 (B 15 (A 5 pLJ pLJ) (C 9 (k pLK pLK) (v (m (c pLL pLL) (f (g (g yN yN) (c x0 jW)) S8)) (e (k S5 S5) (f S8 S8))))) pLT) (B 30 (A 12 pLY pLY) pLT)))) (B 231 (C 110 pMA pMA) (B 110 (B 44 (C 37 (C 20 pME pME) (C 21 (C 8 pMJ pMJ) (A 9 (A 6 Tf Tf) (k Tf (c (i (m Cn (i (h (n oN gR) cG) pn9)) (e pMM pMM)) (e (e pw8 pw8) (h SI (d tA EV)))))))) pM1) (B 66 pM1 (C 33 Go Go))))
lemma pM2:Aug 1 15 120 0 765 69 0:=matrix_leaf (by decide)
abbrev pM3:=c (u bY aE) b7
abbrev z2:=g (g pM3 pM3) (c pw1 hC)
abbrev pM4:=c xY mV
abbrev pM5:=D 2 (c Gb Gb) (g pM4 pM4)
abbrev pM6:=r pxF pxF
abbrev pM7:=l pM6 pM6
abbrev pM8:=C 8 (z z2 (l pM5 pM5)) (A 4 pM7 pM7)
abbrev pM9:=B 15 pM8 pM8
abbrev pNA:=B 60 pM2 (B 30 pM9 pM9)
lemma pNB:Aug 1 4 15 0 20 10 0:=matrix_leaf (by decide)
lemma pNC:Aug 1 8 15 0 80 5 0:=matrix_leaf (by decide)
abbrev Ti:=d pNC pNC
lemma pND:Aug 1 10 15 0 100 5 0:=matrix_leaf (by decide)
abbrev pNE:=i OI (d pND pND)
abbrev pNF:=c (i (E 5 (d pNB pNB) (x nJ (A 5 aK Ky))) (d Ti Ti)) (d pNE pNE)
abbrev pNG:=A 5 pNF pNF
abbrev Tj:=A 10 pNG pNG
abbrev pNH:=B 20 Tj Tj
lemma pNI:Aug 1 15 15 0 150 0 5:=matrix_leaf (by decide)
abbrev pNJ:=d pNI pNI
abbrev pNK:=l (c (j (h m0 (h m0 (d zQ rc4))) (m eW pr9)) pNJ) (l pNJ (i (e (y nD Na) pvL) Ti))
abbrev tF:=Z 1 0 0 (U (V k2)) aG
abbrev pNL:=e tF poM
abbrev pNM:=c O3 (d pNL pNL)
abbrev pNN:=c (c (g O3 (H 0 (f Dm eU) (f Pp Pp))) (f C0 C0)) (c pNM pNM)
lemma pNO:Aug 1 3 120 0 153 69 0:=matrix_leaf (by decide)
lemma Tk:Aug 1 6 60 0 240 20 0:=matrix_leaf (by decide)
lemma Tl:Aug 1 6 30 0 120 10 0:=matrix_leaf (by decide)
lemma pNP:Aug 1 6 8 0 42 1 0:=matrix_leaf (by decide)
abbrev pNQ:=c dL (d pNP pNP)
abbrev pNR:=c (d Tk Tk) (c (d Tl Tl) (c Nc pNQ))
abbrev pNS:=x (A 5 pNK pNK) (j (g pNN pNN) (h (m pNO (q pNO z2)) (d pNR pNR)))
abbrev pNT:=u iR (H 0 dB dB)
abbrev pNU:=f pNT pNT
lemma pNV:Aug 1 6 7 0 30 2 0:=matrix_leaf (by decide)
abbrev pNW:=d O4 pwK
abbrev pNX:=k (H 2 pNU (B 1 pwL pwL)) (O 3 (d pNV pNV) (Z 3 3 0 (U (V (U Du))) (V (U (H 0 pNW pNW)))))
abbrev pNY:=d Fe Fe
abbrev pNZ:=d Q5 Q5
abbrev pN0:=A 5 (D 5 pNX pNX) (h (c (h pzU (b 0 lK rK)) (H 0 pNY pNY)) (u (d (W 0 zK zK) pNZ) (H 0 pNZ (a 0 zK (d (i (c BJ hF) Rw) Q5)))))
abbrev pN1:=A 15 pN0 pN0
lemma Tm:Aug 1 3 60 0 165 5 0:=matrix_leaf (by decide)
abbrev pN2:=f Tm (d Tm Tm)
abbrev pN3:=c pN2 pN2
abbrev Tn:=e pN3 pN3
lemma rhZ:Aug 1 6 120 0 60 110 0:=matrix_leaf (by decide)
abbrev pN4:=i pAW kB
abbrev pN5:=c pN4 QM
abbrev pN6:=k (c (h v6 l8) QM) pN5
abbrev pN7:=D 15 Tn (B 15 rhZ (A 7 (A 4 pN6 pN6) (k (k (p (f pE eM) (u bT QM)) pN5) (k poK (c pN4 QY)))))
abbrev pN8:=B 90 pM2 (D 30 (A 30 pN1 pN1) (D 15 pN7 pN7))
abbrev pN9:=d sN sN
abbrev pOA:=O 3 s7 (q EX (d (n pyZ pr9) EX))
abbrev pOB:=A 6 (H 9 (f pN9 pN9) (d (v (m j7 x3) (j f3 f3)) (e s7 s7))) (n pOA pOA)
abbrev pOC:=A 15 pOB pOB
lemma To:Aug 1 9 15 0 45 10 0:=matrix_leaf (by decide)
abbrev Tp:=d To (d To To)
abbrev z3:=c Tp Tp
abbrev pOD:=c z3 z3
abbrev pOE:=h mG Tp
lemma n2:Aug 1 5 8 0 5 7 0:=matrix_leaf (by decide)
abbrev pOF:=d n2 (d n2 n2)
abbrev pOG:=i pOF pOF
abbrev pOH:=c (O 0 rU mF) Oq
abbrev pOI:=k (k (c pwH (p EG gX)) (c pwH (c (h r4 pwE) j3))) (c (c (c Pb j3) ED) (c pOH pOH))
lemma Tq:Aug 1 10 120 0 100 110 0:=matrix_leaf (by decide)
abbrev pOJ:=q z2 z2
abbrev pOK:=c s7 (c pGO (H 0 puN puN))
abbrev Gq:=c fZ fZ
abbrev pOL:=f Gq Gq
abbrev pOM:=f pOL pOL
abbrev pON:=c Gq Gq
abbrev pOO:=f pON pON
abbrev pOP:=f pOO pOO
lemma pOQ:Aug 1 2 15 0 18 6 0:=matrix_leaf (by decide)
lemma rh0:Aug 1 2 30 0 24 18 0:=matrix_leaf (by decide)
abbrev z4:=c tF tF
abbrev Tr:=c DT qY
abbrev pOR:=g (g Tr Tr) (c OA yA)
abbrev Gr:=j (c (c mB mB) (c mB mV)) pOR
abbrev pOS:=v (j (c (Y 27 0 0 tC (U (c eD (f pOQ pOQ)))) (h rh0 (c gH cI))) (j (c (T 0 bW z4) tC) pOR)) (j Gr Gr)
abbrev pOT:=e wM wM
abbrev pOU:=i (i (i g7 f7) zZ) (e pOT pOT)
abbrev Ts:=g pOU pOU
lemma pOV:Aug 1 5 120 0 345 51 0:=matrix_leaf (by decide)
abbrev pOW:=C 15 (A 9 pOS pOS) (v (A 4 (l pMY Ts) (l Ts Ts)) (v (d pOV pOV) (k Gr Gr)))
abbrev Tt:=d d4 dJ
abbrev pOX:=b 0 Tt h1
abbrev pOY:=c Bq xQ
abbrev pOZ:=e (m pHG (T 2 pOX (T 2 h1 O7))) (d pOY pOY)
abbrev pO0:=c sS sS
abbrev pO1:=F 5 (s pOZ pOZ) (w (d pO0 pO0) (c (h (k Qp wK) (d iC iC)) (h wX (f NY NY))))
abbrev pO2:=e (l w1 (g aZ aZ)) FW
abbrev pO3:=F 4 (i (h dS iC) QH) (o pO2 pO2)
lemma pO4:Aug 1 2 44 0 44 22 0:=matrix_leaf (by decide)
abbrev pO5:=c K6 aL
abbrev Gs:=j (A 4 pO3 pO3) (j (c prL prL) (e (m pO4 (c pO5 nO)) (c M3 M3)))
abbrev pO6:=F 11 Gs Gs
abbrev Tu:=c SZ SZ
abbrev Gt:=c Bv jP
abbrev pO7:=j Tu (h (d (m prW Gt) E7) (f R9 R9))
abbrev pO8:=e f1 f1
abbrev pO9:=B 1 rfC (h DI pO8)
abbrev z5:=f p8 SO
abbrev Tv:=c z5 z5
lemma pPA:Aug 1 8 11 0 22 0 6:=matrix_leaf (by decide)
abbrev pPB:=D 2 (e z5 z5) (B 2 (d pPA pPA) (r f2 f2))
abbrev pPC:=F 5 (n pO7 pO7) (E 4 (d (c pO9 pMT) (e Tv Tv)) (l pPB pPB))
abbrev pPD:=F 11 pPC pPC
abbrev pPE:=d MX SN
abbrev pPF:=F 2 (j Tu (e (q w3 (f prF MQ)) Tv)) (o Tu (h (B 2 w3 (g f2 f2)) (c pPE pPE)))
abbrev pPG:=h pJ8 (c gH gH)
lemma rh1:Aug 1 6 30 0 18 27 0:=matrix_leaf (by decide)
abbrev pPH:=j (f pPG pPG) (n rh1 SR)
lemma pPI:Aug 1 12 30 0 72 24 0:=matrix_leaf (by decide)
lemma pPJ:Aug 1 2 16 0 14 9 0:=matrix_leaf (by decide)
abbrev pPK:=c (g hH (Z 1 1 0 pzD (V aO))) pxU
abbrev pPL:=F 12 (F 5 pPF pPF) (F 6 (j pPH (n pPI (n pPI (e (j (c eW mB) (g (r xY xY) OA)) (c (e a8 x1) (h pPJ (c cR iC))))))) (j pPH (r (y (c ppQ (c eM wX)) (t pPK pPK)) (c (h Sj (c s5 (i h1 h1))) pJO))))
abbrev pPM:=j Ge (e SU zW)
abbrev Tw:=c tC w6
abbrev pPN:=c d7 aN
abbrev Gu:=c K2 K2
abbrev Tx:=e bW rH
abbrev pPO:=c eN l5
abbrev pPP:=e pPO pPO
abbrev Ty:=e pPP pPP
abbrev n3:=i eN Ch
abbrev Gv:=u bO py7
abbrev pPQ:=c Gv Gv
abbrev Tz:=j (j (e Tw Tw) (j Tw (g (l yA (r pPN pPN)) (c Tr yA)))) (g (l (e Gu Tx) (F 2 Ty (F 2 n3 (F 2 mO (y lL poZ))))) (c (e (e py1 (d pzM pzM)) pPQ) (i Ty Ty)))
abbrev pPR:=B 12 (B 6 (j (k pPM pPM) (e (j (f S7 S6) (c SU EQ)) (h S6 (c nK nK)))) Tz) (B 6 Tz Tz)
abbrev z6:=h hT aV
abbrev Gw:=p bI pmG
abbrev pPS:=i Gw Gw
abbrev TA:=c f9 dW
abbrev pPT:=e TA TA
abbrev pPU:=s (i pPS (e Qu Gu)) (e (j TA (o w4 (r w4 w4))) (e pPT pPT))
abbrev pPV:=h OL fY
abbrev pPW:=e (B 1 pPV pPV) (d CZ CZ)
abbrev pPX:=F 2 pPW pPW
abbrev pPY:=o Gg (c (c pmU aP) nA)
abbrev pPZ:=o pKK pPY
abbrev pP0:=B 2 pPZ pPZ
lemma rh2:Aug 1 4 30 0 60 15 0:=matrix_leaf (by decide)
abbrev pP1:=F 15 (B 6 (s (F 2 SP SP) (s (i (e z6 (i vS vS)) pPS) (F 1 (F 2 pKV (F 2 (h i8 (i lU lU)) (F 1 v6 v6))) (i (F 1 Md (i pE DF)) Gd)))) (s pPU pPU)) (F 7 (F 4 pPX pPX) (j pP0 (j (d Ge Ge) (f (n rh2 (l (c LQ fV) (g Ex Ex))) (f EQ EQ)))))
abbrev pP2:=B 875 rhY (C 385 (D 295 (D 75 (D 60 pNA pNA) (D 35 pNH (B 15 Tj pNS))) (D 115 (D 90 pN8 pN8) (D 55 (A 30 pOC pOC) (B 40 pNS pNH)))) (B 198 (B 154 (C 15 (C 18 (c (h Tk (d pOD pOD)) (c (h Tl (d z3 z3)) (c (d pOE pOE) (i pGD (d pOG pOG))))) (B 18 (e Tn Tn) (C 9 pOI pOI))) (e (B 15 Tq (B 15 Tq (B 15 Tq (E 12 z2 (v pOJ pOJ))))) (c (c (e pOK pOK) (e pOM pOM)) (e pOP pOP)))) (B 88 (B 33 pOW pOW) (A 44 (F 22 (F 11 pO1 pO1) (B 11 Gs Gs)) (B 22 pO6 pO6)))) (B 110 (A 44 (F 22 pPD pPD) (B 22 pPL pPL)) (A 56 (C 27 pPR pPR) (B 28 pP1 pP1)))))
lemma rwF:Aug 59 120 176 3530 0 0 0:=F 1765 pP2 pP2
abbrev pP3:=t pxI pxI
lemma pP4:Aug 1 7 60 0 357 9 0:=matrix_leaf (by decide)
lemma pP5:Aug 1 14 30 0 252 12 0:=matrix_leaf (by decide)
abbrev Gx:=e eD (e h8 h8)
abbrev pP6:=c (d pP5 pP5) (c Gx pLV)
abbrev Gy:=d (e (z (g (g x0 x0) pw1) (l pP3 pP3)) (d pP4 pP4)) pP6
abbrev pP7:=B 7 Gy Gy
abbrev pP8:=B 14 Gy pP7
abbrev pP9:=d sB (d PC PC)
abbrev pQA:=e pP9 pP9
abbrev pQB:=d pQA pQA
abbrev TB:=e eD Ps
abbrev pQC:=h h8 (f ER ER)
lemma TC:Aug 1 7 15 0 77 4 0:=matrix_leaf (by decide)
abbrev pQD:=d TC TC
abbrev pQE:=d TC (d pQD pQD)
abbrev pQF:=e pQE pQE
abbrev pQG:=c (c pQB pQB) (c (h TB (f pQC pQC)) (d pQF pQF))
abbrev pQH:=f pQG pQG
lemma TD:Aug 1 7 30 0 147 9 0:=matrix_leaf (by decide)
abbrev pQI:=d TD (d TD TD)
lemma rh3:Aug 1 3 7 0 7 5 0:=matrix_leaf (by decide)
abbrev pQJ:=f jU EN
lemma TE:Aug 1 4 60 0 168 18 0:=matrix_leaf (by decide)
lemma rh4:Aug 1 7 20 0 60 0 4:=matrix_leaf (by decide)
abbrev pQK:=F 1 pt9 (i (h c8 aG) aT)
abbrev TF:=g h9 KP
abbrev z7:=c xL xL
abbrev TG:=f TF z7
abbrev pQL:=d jM jM
abbrev pQM:=c (O 0 Qi (f pQL pQL)) (i sM sM)
abbrev pQN:=r pQM pQM
abbrev pQO:=d rN d5
abbrev Gz:=d zQ FX
abbrev TH:=e (k pQO (L 3 pA hN)) Gz
abbrev pQP:=k TH TH
lemma rh5:Aug 1 11 15 0 66 9 0:=matrix_leaf (by decide)
abbrev pQQ:=k (i TH (e Gz Gz)) (s (e pJ0 Gz) (n rh5 (j Fo (j eW x3))))
abbrev pQR:=A 12 (F 12 (F 4 (j (B 2 rh4 (g pQK pQK)) (e TG (f z7 z7))) (F 2 pQN pQN)) (v pQP pQP)) (v pQQ pQQ)
lemma rh6:Aug 1 15 81 0 525 46 0:=matrix_leaf (by decide)
lemma rh7:Aug 1 7 81 0 245 46 0:=matrix_leaf (by decide)
abbrev n4:=c lG bC
abbrev pQS:=r d1 d1
lemma rh8:Aug 1 8 81 0 280 46 0:=matrix_leaf (by decide)
abbrev pQT:=g (c oZ o0) (g o0 Cq)
abbrev pQU:=D 2 pQT pQT
abbrev pQV:=B 15 rh6 (C 8 (B 7 rh7 (c (A 7 (p dL (c qW qW)) (c (z n4 (l pQS pQS)) lW)) (c (p dL prJ) (e a4 (d M9 M9))))) (B 8 rh8 (z pQU pQU)))
abbrev pQW:=C 15 pQV pQV
lemma rh9:Aug 1 30 81 0 1050 46 0:=matrix_leaf (by decide)
abbrev z8:=f LV LV
abbrev pQX:=f Nk (d psC psC)
lemma z9:Aug 1 8 10 0 30 0 5:=matrix_leaf (by decide)
abbrev pQY:=d z9 z9
abbrev Aa:=g h9 fD
abbrev TI:=c g3 cG
abbrev TJ:=h Aa (c TI TI)
abbrev pQZ:=i (p dC eB) n3
abbrev pQ0:=d pQZ pQZ
abbrev pQ1:=f qN qN
abbrev TK:=i cP cP
abbrev pQ2:=e bQ TK
abbrev pQ3:=l pQ1 (B 1 pQ2 pQ2)
abbrev pQ4:=D 7 (F 5 (f (G 3 (h rN pvB) (f (q (d Pf Pf) (c iU lX)) (H 0 z8 z8))) (p (f nR (d nR (d nR gU))) (H 0 pQX pQX))) (x (i lW pQY) (F 5 (d B1 (d lW lW)) (x z9 (x z9 (x z9 (s (r fS fS) poL))))))) (D 4 (d (m (c Qq Qq) TJ) (c pQ0 pQ0)) (D 2 pQ3 pQ3))
abbrev pQ5:=H 15 pQ4 pQ4
abbrev TL:=d r4 r4
abbrev pQ6:=f TL TL
abbrev pQ7:=m EA (k rX (c pvY aO))
abbrev pQ8:=n pQ7 pQ7
abbrev pQ9:=C 12 (n sB (n sB (c (m TL (m r4 wQ)) (i pQ6 pQ6)))) (D 6 pQ8 pQ8)
abbrev pRA:=B 15 pQ9 pQ9
abbrev pRB:=f nM Pz
abbrev pRC:=f pRB pRB
lemma riA:Aug 1 4 15 0 32 7 0:=matrix_leaf (by decide)
lemma TM:Aug 1 4 9 0 20 4 0:=matrix_leaf (by decide)
lemma pRD:Aug 1 13 15 0 91 8 0:=matrix_leaf (by decide)
abbrev pRE:=d pRD pRD
abbrev Ab:=O 0 dT aO
abbrev pRF:=d mC mC
abbrev Ac:=S 0 z8 z8
abbrev Ad:=c Ac (S 0 h6 w9)
abbrev pRG:=j (h pqW (c (u (d Ab Ab) (d iM aM)) (f psI puT))) (f (k pRF (n pyH plT)) Ad)
abbrev pRH:=A 18 (H 30 pRA pRA) (D 12 (d (F 6 (e Tb pRC) (j FM pL2)) (i (h riA (p (d K4 K4) (h TM (h TM (h TM pBI))))) (d pRE pRE))) (B 6 pRG pRG))
lemma pRI:Aug 1 4 30 0 84 9 0:=matrix_leaf (by decide)
abbrev pRJ:=e pJ7 (d pRI pRI)
abbrev pRK:=d pRJ (d E0 (d E0 E0))
abbrev pRL:=q pRK pRK
abbrev pRM:=v pRL pRL
abbrev pRN:=d pRJ (d E0 (e hC (d pxJ pxJ)))
abbrev pRO:=q pRN pRN
lemma riB:Aug 1 3 30 0 60 10 0:=matrix_leaf (by decide)
lemma pRP:Aug 1 2 30 0 40 10 0:=matrix_leaf (by decide)
lemma riC:Aug 1 3 30 0 30 20 0:=matrix_leaf (by decide)
abbrev GA:=h aF (h aF (h aF c5))
abbrev pRQ:=e fT fT
lemma riD:Aug 1 3 15 0 12 11 0:=matrix_leaf (by decide)
abbrev pRR:=d Ga Ga
lemma riE:Aug 1 4 30 0 30 0 3:=matrix_leaf (by decide)
abbrev pRS:=A 24 (F 12 pRM pRM) (F 12 (v pRO pRO) (C 7 (x (h riB z3) (d (o (m (f pRP pRP) SS) (e pMC (d riC F8))) (c (i c5 GA) (i pRQ pRQ)))) (B 4 (e (m hC (c (n riD f3) (c LF pu4))) (h pRR (d riE (e M5 M5)))) pP0)))
lemma pRT:Aug 1 2 40 0 30 25 0:=matrix_leaf (by decide)
abbrev TN:=h pRT (c cD cD)
abbrev GB:=g h9 u2
abbrev tG:=c dI rT
abbrev pRU:=h Bz (c rT rT)
abbrev pRV:=g Qo Qo
abbrev kD:=c wT wT
abbrev n5:=g u2 u2
abbrev pRW:=g n5 p0
abbrev GC:=g bQ bQ
abbrev GD:=Y 8 0 2 aU (U GC)
abbrev pRX:=c C2 C2
abbrev pRY:=l pRX (B 1 vM vM)
abbrev pRZ:=D 2 pRY pRY
abbrev pR0:=B 15 (w (E 5 TN (l (h GB tG) pRU)) (e (l (g pRV (c Qo wT)) (l kD pRV)) (f TN TN))) (C 8 (d (z pRW (l GD GD)) (c (c nL nL) (c lW OW))) (A 4 pRZ pRZ))
abbrev pR1:=l (k lP PB) (r Oy Oy)
abbrev pR2:=w (w (Y 25 0 0 (S 0 O6 h5) (U Tg)) pR1) (w pMN pR1)
abbrev pR3:=c O8 O8
abbrev pR4:=f pR3 pR3
abbrev pR5:=h M6 (f M6 M6)
abbrev pR6:=d (B 10 pR2 pR2) (e (c (h q8 (p (d v9 (d v9 (i CA pn8))) (h M0 (H 0 h6 h6)))) (i pR4 pR4)) (e pR5 pR5))
abbrev pR7:=e dI dI
abbrev Ae:=d g6 e6
lemma TO:Aug 1 5 15 0 40 7 0:=matrix_leaf (by decide)
abbrev pR8:=d TO (d TO TO)
lemma TP:Aug 1 21 30 0 273 17 0:=matrix_leaf (by decide)
lemma pR9:Aug 1 10 30 0 150 15 0:=matrix_leaf (by decide)
abbrev pSA:=F 2 (e (e (h Gf pRR) (h w5 nK)) (e nK nK)) (o (d pR9 pR9) (o nK pPY))
abbrev Af:=d n2 Md
abbrev pSB:=h n2 (f Af Af)
abbrev pSC:=H 0 pSB pSB
abbrev pSD:=d n2 Af
abbrev pSE:=i pSD pSD
lemma TQ:Aug 1 8 10 0 10 0 7:=matrix_leaf (by decide)
abbrev pSF:=B 1 TQ (e (u iS o9) (c lA lA))
abbrev TR:=O 0 qV yE
abbrev pSG:=c (i s5 TR) (d pz6 pz6)
abbrev pSH:=e l3 l3
abbrev pSI:=e pSH pSH
lemma pSJ:Aug 1 4 10 0 40 0 0:=matrix_leaf (by decide)
abbrev pSK:=e aA (d pSJ pSJ)
lemma pSL:Aug 1 4 6 0 24 0 0:=matrix_leaf (by decide)
abbrev TS:=d pSL pSL
abbrev pSM:=c dV dV
abbrev pSN:=c pSM pSM
abbrev TT:=c pSN cO
abbrev pSO:=f TT TT
abbrev pSP:=e (g (c pSK pSK) (g (i dK dK) (i Fk (i aI TS)))) (e pSO pSO)
abbrev pSQ:=B 1 pSP pSP
abbrev pSR:=B 105 (B 48 pRS pRS) (A 15 (B 40 (C 25 pR0 pR0) (F 20 pR6 pR6)) (B 9 (B 6 (i (i (i (e ppO ppO) (e fZ (h qK EX))) (i (i pR7 Ae) (e pR8 pR8))) (d TP (d TP TP))) (n pSA pSA)) (z (k (D 2 (c pSC pSC) (B 2 (c pSE pSE) (g pSF pSF))) (q (f pSG pSG) (d (h pqJ (c (u jO (u mR (H 0 jO jO))) (f ppB ppB))) (d pSI pSI)))) (B 2 pSQ pSQ))))
lemma pSS:Aug 1 5 8 0 8 0 4:=matrix_leaf (by decide)
abbrev pST:=H 1 LY c9
abbrev pSU:=x (d pSS pSS) (E 4 mZ (l pST pST))
lemma riF:Aug 1 2 4 0 3 3 0:=matrix_leaf (by decide)
abbrev TU:=H 0 aM u9
lemma riG:Aug 1 4 58 0 136 24 0:=matrix_leaf (by decide)
abbrev pSV:=c (f kW gW) pAQ
abbrev pSW:=u oV wP
abbrev pSX:=E 4 riG (k (c pSV (c pSW pSW)) (k (f wO wO) (l Mc (t Gm Gm))))
lemma pSY:Aug 1 6 29 0 48 21 0:=matrix_leaf (by decide)
abbrev pSZ:=n pSY pCF
lemma riH:Aug 1 3 29 0 24 21 0:=matrix_leaf (by decide)
abbrev TV:=c lX lX
abbrev pS0:=c qQ TV
abbrev pS1:=f riH (c (c pB4 pB4) pS0)
abbrev pS2:=n pSY pSZ
abbrev pS3:=v (f pSZ (f pS1 pS1)) (q pS2 pS2)
abbrev pS4:=e pvD (c aE MW)
abbrev pS5:=k pS4 pS4
lemma pS6:Aug 1 3 58 0 147 9 0:=matrix_leaf (by decide)
lemma TW:Aug 1 9 15 0 72 7 0:=matrix_leaf (by decide)
abbrev pS7:=e FM (d TW (d TW TW))
lemma TX:Aug 1 15 15 0 120 0 7:=matrix_leaf (by decide)
abbrev pS8:=d TX (d TX TX)
lemma TY:Aug 1 7 29 0 147 8 0:=matrix_leaf (by decide)
abbrev pS9:=k (s (e S1 pxN) (j pxN pLC)) (j (d TY (d TY TY)) (k Pt (e F3 (h jU EO))))
abbrev pTA:=d Gv Gv
abbrev pTB:=f pxT pxT
abbrev pTC:=j Gc (k pTB (i (q CF iU) EK))
abbrev pTD:=k pTC pTC
abbrev pTE:=i sN (e Pu Pu)
abbrev pTF:=d pS8 pTE
abbrev pTG:=e (C 12 (c (c (a 0 ptA ptA) (H 0 pTA pTA)) (h p7 (f h8 ER))) (B 6 pTD pTD)) (i pTF pTF)
abbrev pTH:=h zX Gc
abbrev Ag:=d sB PC
abbrev pTI:=e (f (n RR (k Bq (i mT xF))) (f pTH pTH)) (d Ag Ag)
abbrev Ah:=f aW aW
abbrev pTJ:=f (c Ob Ah) (f Pz Pz)
abbrev pTK:=p m9 Dt
abbrev pTL:=d Ls (d Ls Ls)
abbrev pTM:=h fP pTL
abbrev TZ:=d pTM pTM
abbrev pTN:=n Gh (i eP xF)
abbrev pTO:=G 3 TZ (H 0 (n Gh pTN) (H 0 yM yM))
abbrev pTP:=G 9 (n pTI pTI) (D 6 (n (e ED ED) (e pTJ (d pTK pTK))) (q pTO pTO))
abbrev GF:=e sN sN
abbrev T0:=h w0 Fd
lemma pTQ:Aug 1 7 8 0 40 0 2:=matrix_leaf (by decide)
lemma pTR:Aug 1 8 29 0 152 10 0:=matrix_leaf (by decide)
abbrev pTS:=c Cm q1
abbrev GG:=i qV qV
abbrev pTT:=u (f oR pvB) (d s1 (d s1 (d s1 (u bI (d vB (i r2 Fe))))))
abbrev pTU:=O 0 bM pNU
abbrev pTV:=G 3 (e (q (c (O 0 hG F5) GG) pTJ) pTT) (s pTT (s (d pTU pTU) (f (n reM pp8) (i b8 b8))))
abbrev T1:=F 6 pTV pTV
abbrev pTW:=d (p mU sK) PP
abbrev pTX:=F 2 (H 0 (d vB (O 0 dE ppS)) (f re5 (f pwJ (d pwJ O3)))) (t pTW pTW)
abbrev pTY:=d jU cI
abbrev pTZ:=G 3 (e (f pTY pTY) Sz) (s (h jU F2) (e F3 (h jU (f mY cI))))
abbrev pT0:=n pTZ pTZ
abbrev pT1:=D 12 (G 6 (D 2 pTX pTX) (q SJ (f (n (d zV zV) (h f3 (f pwP pwP))) (d zV (d zV pI1))))) (B 6 pT0 pT0)
abbrev pT2:=F 89 (B 54 (C 45 (B 18 (C 8 (D 12 (j (g w2 w2) (g pv9 (g aV rA))) (A 7 (A 5 (c (Z 15 0 0 (V (U k6)) (U (V (U u9)))) KX) (T 5 KX pSU)) (A 5 (T 2 KX (Z 13 2 0 (U (V (U (W 2 iM (y vA (L 2 riF BU)))))) (V (U u9)))) (A 5 TU pSU)))) (D 4 pSX pSX)) (A 9 pS3 pS3)) (B 18 (B 15 (v pS5 (v (d pS6 pS6) pS5)) (A 9 (s pS7 pS7) (c (F 9 pRC (E 6 sC (m sC FM))) pS8))) (B 9 pS9 pS9))) (F 30 (B 12 pTG pTG) (F 15 pTP pTP))) (F 44 (B 24 (B 12 (F 4 (d (j (r OV OV) (e (l jV w8) pC3)) (p GF pTE)) (n (e (g Qe (p (e q3 T0) (d pTQ pTQ))) (d pTR pTR)) (G 3 (e Ag Ag) (s Ag (e (m zX (q zX (c p4 aB))) (f pTS pTS)))))) T1) (B 12 T1 T1)) (H 22 pT1 pT1))
abbrev pT3:=B 231 pT2 pT2
abbrev pT4:=A 924 (B 402 (B 342 (F 32 (e (D 21 pP7 pP8) pQH) (C 32 pQH (D 21 (B 7 (z (c pQI pQI) (e (k (S 0 (g (f rh3 D0) (b 0 c9 xP)) pQJ) (S 0 EI pQJ)) (d TE (d TE TE)))) (B 7 pP6 Gy)) pP8))) (C 216 (B 63 (B 30 pQR pQW) (B 30 (B 33 rh9 pQR) pQW)) (A 156 (F 30 pQ5 pQ5) (C 78 pRH pRH)))) (C 201 pSR pSR)) (H 462 pT3 pT3)
lemma rwG:Aug 60 116 173 3470 0 0 0:=D 1735 pT4 pT4
lemma riI:Aug 1 2 112 0 98 63 0:=matrix_leaf (by decide)
abbrev T2:=c (S 0 gA eV) xX
abbrev T3:=r T2 T2
lemma pT5:Aug 1 3 112 0 213 41 0:=matrix_leaf (by decide)
lemma riJ:Aug 1 3 28 0 6 26 0:=matrix_leaf (by decide)
abbrev pT6:=c O0 O0
lemma pT7:Aug 1 5 56 0 155 25 0:=matrix_leaf (by decide)
lemma riK:Aug 1 3 56 0 9 53 0:=matrix_leaf (by decide)
abbrev pT8:=c sD Dl
abbrev pT9:=h (f ppP ppP) p6
abbrev pUA:=c pT9 pT9
lemma T4:Aug 1 3 28 0 63 7 0:=matrix_leaf (by decide)
abbrev pUB:=f T4 (d T4 T4)
abbrev pUC:=v (n (E 4 riI (l T3 T3)) (m pT5 (m pT5 (c (c (n riJ (c py9 aV)) pT6) (c (c Ns O0) pT6))))) (k (q (d pT7 pT7) (m riK (c (c pT8 y1) (f pvS pvS)))) (q (c pUA pUA) (f (g (g jV jV) pCI) (c pUB pUB))))
abbrev pUD:=C 13 pUC pUC
lemma riL:Aug 1 2 28 0 18 19 0:=matrix_leaf (by decide)
abbrev Ai:=u aZ dD
abbrev pUE:=c Ai dE
abbrev T5:=d puI jE
abbrev pUF:=c T5 T5
abbrev pUG:=l (f (y riL (g pUE pUE)) (c (h x7 ON) (c LS LS))) (f (g Qw Qw) pUF)
abbrev pUH:=z pUG pUG
abbrev pUI:=C 8 pUH pUH
abbrev pUJ:=C 16 pUI pUI
abbrev pUK:=B 32 pUJ pUJ
lemma T6:Aug 1 45 112 0 855 93 0:=matrix_leaf (by decide)
abbrev n6:=j c7 DZ
abbrev pUL:=k (e Gt Fa) (k (e jP jP) n6)
abbrev T7:=e E8 E8
abbrev pUM:=e pUL (e T7 T7)
abbrev pUN:=j PN (l (c MO DH) (r Od Od))
abbrev T8:=j pUM (e pUN (h PL (e PN PN)))
abbrev T9:=i (j (c mI mI) (e P7 pwI)) (i sS sS)
abbrev pUO:=e jV (i sK sK)
abbrev pUP:=A 5 (s T9 T9) (F 2 T9 (F 1 pUO pUO))
abbrev pUQ:=c (c xH a8) prI
abbrev GH:=c r0 aV
abbrev pUR:=c wD aV
abbrev pUS:=e (g (g rJ rJ) pUR) (c Ox (c puX puX))
abbrev pUT:=e pF7 (c pPQ (e a8 prU))
abbrev pUU:=k pUT pUT
abbrev Ua:=C 23 (A 11 pUP pUP) (C 12 (v (j (g pUQ pUQ) (g (g GH GH) (c pBM Ox))) (k pUS pUS)) (A 6 pUU pUU))
abbrev pUV:=B 45 T6 (B 45 T6 Ua)
abbrev pUW:=C 216 (B 128 (C 26 pUD pUD) (A 64 pUK pUK)) (B 135 (B 45 (B 36 T6 (A 18 (F 9 T8 T8) (F 9 T8 (j pUM (e pUN (h PL (e E8 T7))))))) pUV) (B 45 (B 45 Ua Ua) pUV))
abbrev pUX:=l NV pwM
abbrev Ub:=c rD eV
abbrev pUY:=A 5 (j T3 (j (c prI xX) (g pUX (c (c (p hZ aO) rX) NV)))) (e (j (g Ub Ub) (g (l aV yZ) (c (c xZ bF) aV))) (c (c OX OP) (d reS reT)))
abbrev Uc:=c (c (S 0 PZ bW) x8) (c O5 x8)
abbrev pUZ:=r Uc Uc
lemma pU0:Aug 1 2 56 0 62 25 0:=matrix_leaf (by decide)
abbrev pU1:=g T2 (c (c gA eV) xX)
abbrev pU2:=E 4 (c (f pU0 pU0) (c (f rB rB) xG)) (o pU1 pU1)
abbrev pU3:=f Qw T5
abbrev pU4:=r pU3 pU3
abbrev pU5:=f puI (d jE jE)
lemma pU6:Aug 1 2 28 1 27 0 0:=matrix_leaf (by decide)
abbrev Ud:=w (l pU4 pU4) (w (c pU5 pU5) (f (q (y rB (t pU6 pU6)) (c P9 Ns)) pUF))
lemma GI:Aug 1 5 28 0 65 15 0:=matrix_leaf (by decide)
abbrev pU7:=h PZ Ey
abbrev pU8:=c pU7 OM
abbrev pU9:=D 2 GI (B 1 pU8 pU8)
abbrev pVA:=L 5 bP sO
abbrev pVB:=A 18 (A 9 Ud Ud) (A 9 Ud (w (o pU9 pU9) (w (f GI (d GI (d GI (c Kt u7)))) (c (D 5 (c gU gU) (A 5 vZ pVA)) (d LI poK)))))
lemma riM:Aug 1 8 9 0 9 0 7:=matrix_leaf (by decide)
lemma riN:Aug 1 8 12 0 36 0 5:=matrix_leaf (by decide)
abbrev Ue:=f c7 c7
abbrev Uf:=e Ue Ue
abbrev pVC:=L 2 d4 O7
abbrev Ug:=f hJ hJ
abbrev pVD:=n (c (d riM Nw) (d riN Uf)) (f (T 3 kA (S 0 pVC b8)) (c (c Ug Ug) z5))
abbrev Uh:=k pVD pVD
abbrev pVE:=c pU pU
lemma riO:Aug 1 4 42 0 24 36 0:=matrix_leaf (by decide)
abbrev Ui:=f FH hF
abbrev pVF:=c pz9 (c kA (c b8 iZ))
abbrev pVG:=c iL mO
lemma riP:Aug 1 2 20 0 16 12 0:=matrix_leaf (by decide)
abbrev Uj:=c aD bF
abbrev Aj:=c Uj Uj
lemma Uk:Aug 1 5 21 0 0 0 5:=matrix_leaf (by decide)
lemma riQ:Aug 1 5 21 0 0 21 0:=matrix_leaf (by decide)
abbrev Ul:=d Uk riQ
abbrev pVH:=d Uk Ul
lemma GJ:Aug 1 7 21 0 42 0 5:=matrix_leaf (by decide)
abbrev Um:=h cK (e kV kV)
abbrev GK:=d GJ Um
abbrev pVI:=d SG mI
abbrev GM:=d SG pVI
abbrev pVJ:=i GM GM
abbrev pVK:=i SH TR
abbrev pVL:=w (j (h (g (r pnR pnR) (g fT DG)) pVF) (h (f (g (t Dv Dv) (g BD pVG)) (c (h riP Aj) (Y 11 0 0 bX (U hR)))) pVF)) (l (e (h v5 (d Uk pVH)) (d GJ GK)) (F 2 (i (h fT (c OZ OZ)) pVJ) (F 1 pVK pVK)))
abbrev pVM:=F 22 (C 11 (D 6 Uh Uh) (D 5 Uh (n (h (g pk5 pk5) (f pVE pVE)) (h (n riO (g (l cJ (D 2 poA pk4)) (c (p Ui m1) (c m1 m1)))) (c Ad Ad))))) (B 11 pVL pVL)
abbrev tH:=H 0 v2 v2
abbrev pVN:=g pmC (c Rc tH)
abbrev fA:=c bQ aS
abbrev GN:=c cO (c vJ jC)
abbrev Un:=c h0 pqS
abbrev pVO:=g BD DG
abbrev Uo:=t pVO pVO
abbrev Up:=i D4 cR
lemma riR:Aug 1 6 21 0 42 14 0:=matrix_leaf (by decide)
lemma riS:Aug 1 6 21 0 42 0 4:=matrix_leaf (by decide)
abbrev pVP:=d riR riS
abbrev pVQ:=j (c (c Up QG) pVP) (j GN (j GN (g (r Lc Lc) (g qT f2))))
abbrev pVR:=y Un Uo
abbrev pVS:=o pVR pVR
abbrev pVT:=F 4 pVS pVS
abbrev pVU:=F 16 (C 8 (z (m (g pVN pVN) (f (l (f fA vO) (D 2 hR (g fH dH))) (f GN GN))) (E 4 (c Un Un) (l Uo Uo))) (B 4 pVQ pVQ)) (F 8 pVT pVT)
abbrev pVV:=A 33 pVU pVU
abbrev pVW:=B 66 pVV pVV
abbrev GO:=f pP kV
lemma Uq:Aug 1 3 11 0 9 8 0:=matrix_leaf (by decide)
abbrev Ak:=d Uq l9
lemma riT:Aug 1 2 43 0 26 30 0:=matrix_leaf (by decide)
abbrev pVX:=g cO puG
abbrev pVY:=y riT (o (c l3 bX) (r pVX pVX))
abbrev GP:=u cF (i jI jI)
abbrev pVZ:=S 0 PU PU
abbrev pV0:=h i1 pVP
abbrev pV1:=l pV0 (e (c plF cS) (h q2 Dx))
lemma riU:Aug 1 5 7 0 15 0 3:=matrix_leaf (by decide)
abbrev pV2:=d Um Um
abbrev Ur:=d xJ xJ
abbrev Us:=r q3 q3
abbrev pV3:=D 2 Ur (B 2 (d n1 n1) (i (y w0 Us) w7))
abbrev pV4:=A 4 (f (d (k pLW (s (d riU nR) pt7)) (d GJ GJ)) pV2) (l pV3 pV3)
lemma pV5:Aug 1 3 14 0 27 5 0:=matrix_leaf (by decide)
abbrev pV6:=s (g FJ FJ) (j (d pV5 pV5) (k (a 0 v9 v9) poL))
lemma Ut:Aug 1 14 15 0 105 0 7:=matrix_leaf (by decide)
abbrev GQ:=d Ut Gx
abbrev pV7:=d Gx Gx
abbrev pV8:=d Ut pV7
abbrev GR:=c cG cG
abbrev pV9:=c EE EE
abbrev Uu:=d Qd Qd
abbrev GS:=o Uu (D 2 y1 pyY)
abbrev pWA:=B 2 GS GS
abbrev Uv:=A 15 (H 7 (d (d pV6 GQ) pV8) (B 7 pV8 (d (z (k pp5 (n Db pxV)) (o RC RC)) GQ))) (D 8 (B 4 (e (m PY (h psE (c TI GR))) (h psD (h psD (c E1 pV9)))) (F 2 GS GS)) (F 4 pWA pWA))
abbrev Uw:=D 27 Uv Uv
abbrev pWB:=d pnU pnU
abbrev Ux:=e aA pWB
abbrev pWC:=f gF (d gF (d gF (d gF k1)))
abbrev pWD:=d r3 r3
abbrev pWE:=O 1 fO pyM
lemma Uy:Aug 1 4 8 0 16 4 0:=matrix_leaf (by decide)
abbrev Uz:=h eY (d Uy Uy)
abbrev pWF:=H 0 (D 2 pWE (B 1 Uz Uz)) TZ
abbrev UA:=F 6 (O 0 (d (F 1 (F 1 nF nF) (E 1 cT pv7)) (d Ux Ux)) (H 0 (O 0 gF (h gF pWC)) (f pWD pWD))) (H 3 pWF pWF)
abbrev pWG:=p wW rX
abbrev pWH:=i (i qX Oj) (e pWG pWG)
abbrev pWI:=d MP (d MP dK)
abbrev pWJ:=d mM mM
abbrev pWK:=F 1 pWI (O 0 Dm pWJ)
abbrev pWL:=F 2 (B 1 pWH pWH) (F 1 pWK pWK)
abbrev pWM:=A 17 (F 9 UA UA) (F 8 UA (B 4 pWL pWL))
abbrev pWN:=B 35 pWM pWM
lemma pWO:Aug 1 4 56 0 112 28 0:=matrix_leaf (by decide)
lemma pWP:Aug 1 4 7 0 24 1 0:=matrix_leaf (by decide)
lemma riV:Aug 1 6 16 0 0 16 0:=matrix_leaf (by decide)
lemma riW:Aug 1 6 16 0 0 0 6:=matrix_leaf (by decide)
abbrev pWQ:=d riV riW
lemma riX:Aug 1 2 56 0 56 0 1:=matrix_leaf (by decide)
lemma riY:Aug 1 2 56 0 56 28 0:=matrix_leaf (by decide)
abbrev UB:=c (c (S 0 (c BY cT) bW) x8) (f riX riY)
abbrev pWR:=o UB (r UB UB)
abbrev pWS:=v (v (c (d pWO pWO) (c (d Ng Ng) (c pD8 (c lV (d pWP pWP))))) (k (o (c Ub xX) (l (d rcW reJ) pUX)) (c (c (c wV lP) pE2) (c (p eC puS) pWQ)))) (j pWR pWR)
abbrev pWT:=B 12 pWS pWS
abbrev pWU:=B 24 pWT pWT
abbrev pWV:=B 911 (B 396 pUW pUW) (C 452 (B 264 (B 90 (B 72 (C 18 (w pUY (j pUZ (o Uc pUZ))) (C 8 pUY (z pU2 pU2))) (C 36 pVB pVB)) (A 45 pVM pVM)) (B 132 pVW pVW)) (B 236 (A 108 (F 54 (D 27 (D 14 (v (B 4 (m (c GO (c Ak Ak)) (f (l Ld (g fR fR)) (c dX MQ))) (B 2 pVY pVY)) (D 4 (y (c (c (c bC (u E5 bB)) aL) sH) (l (c GP plG) (h (l fE pmV) pVZ))) (B 2 pV1 pV1))) (D 7 pV4 pV4)) Uv) Uw) (F 54 Uw Uw)) (C 96 (A 70 pWN pWN) (B 48 pWU pWU))))
lemma rwH:Aug 61 112 170 3406 0 0 0:=F 1703 pWV pWV
lemma pWW:Aug 1 6 31 0 96 15 0:=matrix_leaf (by decide)
lemma pWX:Aug 1 3 62 0 72 38 0:=matrix_leaf (by decide)
abbrev pWY:=l b7 (g mZ mZ)
lemma pWZ:Aug 1 3 62 0 117 23 0:=matrix_leaf (by decide)
abbrev UC:=d pWZ pWZ
lemma pW0:Aug 1 2 31 0 46 8 0:=matrix_leaf (by decide)
lemma pW1:Aug 1 2 16 0 22 5 0:=matrix_leaf (by decide)
abbrev pW2:=f pW1 pW1
abbrev GU:=c (f pW0 pW0) (c jS pW2)
abbrev pW3:=e GU GU
lemma riZ:Aug 1 4 31 0 48 19 0:=matrix_leaf (by decide)
abbrev UD:=g r6 j1
abbrev pW4:=q riZ (k (f jW jW) (f UD xT))
abbrev pW5:=D 6 pW3 (k pW4 pW4)
abbrev pW6:=C 12 (q (c (e PQ (e PQ PQ)) (d pWW pWW)) (f (m pWX (q pWX (g pWY (c M7 cN)))) (f UC UC))) (D 6 pW5 pW5)
abbrev UE:=B 15 pW6 pW6
abbrev UF:=g j1 j1
abbrev pW7:=l prP UF
abbrev pW8:=g pW7 (g jW El)
lemma pW9:Aug 1 6 62 0 234 23 0:=matrix_leaf (by decide)
lemma pXA:Aug 1 6 31 0 72 19 0:=matrix_leaf (by decide)
lemma pXB:Aug 1 6 8 0 36 2 0:=matrix_leaf (by decide)
abbrev UG:=d pXB pXB
lemma pXC:Aug 1 6 16 0 60 6 0:=matrix_leaf (by decide)
abbrev UH:=c (c dL UG) (d pXC pXC)
abbrev pXD:=e (n pXA (n pXA (k (c vT Lg) (e (c DA aB) Ol)))) (d UH UH)
abbrev pXE:=e pxX pxX
abbrev Al:=d aT aT
abbrev pXF:=H 0 Al Al
abbrev pXG:=f (d pwX puV) (c pXF pXF)
abbrev pXH:=A 6 (f (f (d (m m0 (m m0 (k jH (c (m oO dU) aO)))) h8) (d p7 (d p7 h8))) (d pXE pXE)) (q pXG pXG)
abbrev pXI:=C 57 (C 30 UE UE) (C 27 UE (D 18 (B 6 (e (e pW8 UC) (d pW9 pW9)) (k pXD pXD)) (A 9 pXH pXH)))
abbrev pXJ:=g rR rR
abbrev pXK:=l rA pXJ
abbrev UI:=g DK Oh
abbrev UJ:=e (z pXK (o UI UI)) (c (u bH MU) (d re3 re4))
lemma UK:Aug 1 7 62 0 105 47 0:=matrix_leaf (by decide)
abbrev UM:=S 0 prO aN
abbrev GV:=T 1 eE UM
abbrev pXL:=r GV GV
abbrev pXM:=B 7 UK (B 7 UK (B 7 UK (z (g (g M7 xS) (g b7 puK)) (l pXL pXL))))
lemma ri0:Aug 1 14 62 0 253 44 0:=matrix_leaf (by decide)
abbrev GW:=S 0 EJ h5
abbrev UN:=g w6 GW
abbrev UO:=y UN (t UN UN)
lemma ri1:Aug 1 4 62 0 68 45 0:=matrix_leaf (by decide)
abbrev pXN:=t GV GV
abbrev pXO:=l pXN pXN
lemma pXP:Aug 1 3 62 0 90 32 0:=matrix_leaf (by decide)
abbrev pXQ:=c Mt aB
abbrev pXR:=q (B 4 ri1 pXO) (m pXP (q pXP (k hC (c pXQ cN))))
lemma pXS:Aug 1 3 62 0 141 15 0:=matrix_leaf (by decide)
lemma UP:Aug 1 3 62 0 69 39 0:=matrix_leaf (by decide)
lemma pXT:Aug 1 5 62 0 135 35 0:=matrix_leaf (by decide)
abbrev pXU:=d pXT pXT
abbrev pXV:=q (z (d pXS pXS) pXO) (f (m UP (m UP (q UP (g pWY (g b7 (c rR aB)))))) (d pXU pXU))
abbrev pXW:=C 7 pXV pXV
abbrev pXX:=C 28 (C 23 (B 14 (A 7 UJ UJ) (C 7 pXM pXM)) (B 23 ri0 (C 14 (D 6 UO (n UO UO)) (D 7 pXR pXR)))) (C 14 pXW pXW)
lemma UQ:Aug 1 7 31 0 77 20 0:=matrix_leaf (by decide)
abbrev pXY:=g sF sF
abbrev pXZ:=d UQ UQ
lemma pX0:Aug 1 2 31 0 16 23 0:=matrix_leaf (by decide)
lemma ri2:Aug 1 4 16 0 24 10 0:=matrix_leaf (by decide)
abbrev pX1:=d FE pBE
abbrev pX2:=h (y pX0 (D 2 pX0 UI)) (c (d qJ Sg) (f ri2 (c pX1 pX1)))
abbrev pX3:=D 4 (f (x UQ (E 5 (c pS0 (c TV TV)) (k (l pu9 pXY) (g pXY (c sF EK))))) (d pXZ pXZ)) (D 2 pX2 pX2)
abbrev pX4:=C 9 pX3 pX3
abbrev pX5:=e GU pW3
abbrev UR:=e puP puP
abbrev pX6:=o Ei (o eV pzW)
lemma pX7:Aug 1 14 62 0 322 39 0:=matrix_leaf (by decide)
abbrev pX8:=g mV Oh
abbrev pX9:=r pX8 pX8
lemma pYA:Aug 1 7 62 0 266 24 0:=matrix_leaf (by decide)
abbrev pYB:=C 7 (B 14 (e GU (e pX5 pX5)) (A 7 UJ (A 4 (s (i qW qW) (i PB (e UR UR))) (F 2 pX6 pX6)))) (B 7 pX7 (B 7 pX7 (e (z (g pW7 (g jW xS)) (l pX9 pX9)) (d pYA pYA))))
abbrev pYC:=B 157 pXI (B 78 pXX (C 42 (A 18 pX4 pX4) (B 21 pYB pYB)))
abbrev pYD:=d xB xB
lemma pYE:Aug 1 8 14 0 28 0 6:=matrix_leaf (by decide)
abbrev pYF:=d pYE pYE
lemma pYG:Aug 1 14 16 0 70 11 0:=matrix_leaf (by decide)
abbrev pYH:=d (A 7 (e ET ET) (F 7 (i q5 q5) (i (E 6 eY (s mT mT)) puH))) (c (i (e aE pYD) pYF) (d pYG pYG))
abbrev pYI:=h zT (d CT (d zY pJZ))
abbrev pYJ:=h MY fP
abbrev US:=d rH rH
abbrev UT:=g qE qE
abbrev pYK:=y US (D 2 pYD UT)
abbrev pYL:=F 2 pYK pYK
lemma pYM:Aug 1 12 62 0 276 39 0:=matrix_leaf (by decide)
abbrev UU:=T 1 eE puJ
abbrev UV:=g w6 (c (c fS cT) h5)
abbrev pYN:=c (p DP d0) jQ
abbrev pYO:=c pHP jQ
abbrev pYP:=l (l Sy (t pYN pYN)) (l Sy (B 1 pYO pYO))
abbrev pYQ:=z pYP pYP
abbrev pYR:=C 25 (A 14 (C 7 pYH pYH) (F 8 (s (e (m zT (f (k eU (G 3 BN fI)) Tb)) pYI) (e (m zT (c (n rN (O 0 (b 3 c3 x2) (f vY vY))) (f pYJ sW))) pYI)) (F 4 pYL pYL))) (C 16 (B 9 pYM (B 9 pYM (j (k (e pXK (c pqF nA)) (o UU (r UU UU))) (y UV (t UV UV))))) (C 8 pYQ pYQ))
abbrev pYS:=g eE (c e3 aN)
abbrev pYT:=r pYS pYS
lemma pYU:Aug 1 7 62 0 273 23 0:=matrix_leaf (by decide)
lemma pYV:Aug 1 14 62 0 546 23 0:=matrix_leaf (by decide)
abbrev pYW:=h d9 q8
abbrev pYX:=j (h pr8 (c pYW pYW)) (e (g UT (c pp2 jH)) (c q8 q8))
abbrev pYY:=e (f gA bW) Nf
abbrev pYZ:=F 1 pYY pYY
lemma pY0:Aug 1 8 8 0 32 0 4:=matrix_leaf (by decide)
abbrev pY1:=r (c (i LQ l1) rO) (p (e (f e3 cT) (d Uy FB)) (W 0 pY0 pY0))
abbrev pY2:=A 7 (F 4 pYX (F 2 pYZ pYZ)) (F 4 pYX (F 2 pY1 pY1))
abbrev UW:=B 14 pY2 pY2
abbrev GX:=f w1 w1
abbrev UX:=i GX GX
abbrev GY:=i (p FJ (i Ra Ra)) (i UX UX)
abbrev pY3:=d d5 d5
abbrev pY4:=H 0 pY3 pY3
abbrev pY5:=f (e M8 zP) pY4
abbrev pY6:=H 1 pY5 pY5
lemma UY:Aug 1 3 16 0 21 9 0:=matrix_leaf (by decide)
lemma UZ:Aug 1 9 16 0 81 7 0:=matrix_leaf (by decide)
lemma GZ:Aug 1 14 16 0 112 8 0:=matrix_leaf (by decide)
abbrev pY7:=f Nr Nr
abbrev pY8:=e pY7 pY7
abbrev pY9:=e (c (O 3 Q7 (m lZ sD)) (i pB3 pB3)) tB
abbrev pZA:=e nP nP
lemma pZB:Aug 1 14 31 0 224 15 0:=matrix_leaf (by decide)
abbrev pZC:=d pZB pZB
abbrev pZD:=d (A 4 pY9 (F 4 pZA (e (l Pe Pe) (p aM hE)))) (d pZC pZC)
abbrev pZE:=A 14 (A 7 (D 2 (d (x Ut pV6) pV7) (B 2 GQ (B 1 GY GY))) (q (F 2 pY6 pY6) (d (e (m UY (m UY (q UY pXQ))) (d UZ (d UZ UZ))) (d GZ (i pY8 pY8))))) (D 7 pZD pZD)
abbrev pZF:=d RO pFC
lemma pZG:Aug 1 2 16 0 18 7 0:=matrix_leaf (by decide)
abbrev pZH:=y (c j7 (f pZG pZG)) (g xY (S 0 e3 aN))
abbrev pZI:=z UH (o pZH pZH)
abbrev pZJ:=B 8 (c (i (h x7 (f x7 (d x7 Ey))) (e pZF pZF)) (i Pt Pt)) (B 4 pZI pZI)
abbrev pZK:=D 8 pZJ pZJ
lemma pZL:Aug 1 7 15 0 35 10 0:=matrix_leaf (by decide)
abbrev pZM:=B 2 (d pZL pZL) (c (o (d pr3 pr3) Us) sK)
abbrev pZN:=B 4 (e pxW pxW) (o pZM pZM)
abbrev U0:=d ES (d ES ES)
abbrev pZO:=h pxE (d zY (d zY (p bP mP)))
abbrev pZP:=r pZO pZO
abbrev pZQ:=c (B 1 CU (O 1 p5 vN)) (f FB (c Pq Pq))
abbrev pZR:=F 2 (c (a 0 gM gM) pMO) (r pZQ pZQ)
abbrev pZS:=B 2 pZR pZR
abbrev pZT:=H 4 pZS pZS
abbrev pZU:=B 31 (C 16 pZK pZK) (F 16 (B 7 (F 4 pZN pZN) (B 4 (i (e (m Py (k pJF (O 0 gR pn9))) U0) (e U0 U0)) (F 2 pZP pZP))) (F 8 pZT pZT))
abbrev U1:=H 575 (B 274 pYC pYC) (B 273 (B 185 pXI (B 106 pXX (B 53 pYR pYR))) (C 126 (D 56 (B 56 (B 28 (e (e (z pW8 (l pYT pYT)) (d pYU pYU)) (d pYV pYV)) UW) (B 28 UW UW)) (D 28 pZE pZE)) (A 63 pZU pZU)))
lemma rwI:Aug 62 109 168 3369 0 0 0:=L 2246 U1 (H 1123 U1 U1)
lemma U2:Aug 1 5 31 0 50 21 0:=matrix_leaf (by decide)
abbrev U3:=d U2 (d U2 U2)
lemma pZV:Aug 1 14 31 0 210 16 0:=matrix_leaf (by decide)
lemma ri3:Aug 1 14 16 0 96 0 8:=matrix_leaf (by decide)
abbrev pZW:=F 1 FP FP
lemma pZX:Aug 1 7 15 0 70 5 0:=matrix_leaf (by decide)
lemma pZY:Aug 1 14 15 0 140 5 0:=matrix_leaf (by decide)
abbrev pZZ:=k Mm (g Us Mq)
abbrev pZ0:=f Qb Qb
lemma U4:Aug 1 13 15 0 120 0 5:=matrix_leaf (by decide)
abbrev pZ1:=c h7 h7
abbrev pZ2:=c pZ1 pZ1
lemma ri4:Aug 1 3 16 0 12 12 0:=matrix_leaf (by decide)
lemma ri5:Aug 1 4 16 0 16 12 0:=matrix_leaf (by decide)
lemma pZ3:Aug 1 4 16 0 16 0 3:=matrix_leaf (by decide)
abbrev pZ4:=d ri5 (d pZ3 pZ3)
lemma U5:Aug 1 14 15 0 135 0 5:=matrix_leaf (by decide)
abbrev pZ5:=c (f eF bI) pTB
abbrev pZ6:=B 9 (C 7 (w (f U3 U3) (D 5 U3 (d (m (g DC UM) (k b7 (c DA fP))) (c pw9 u7)))) (B 7 pZV (B 7 pZV (A 4 pY9 (B 4 ri3 (F 2 pZW pZW)))))) (B 6 (s (i (e Pr (d pZX pZX)) (d pZY pZY)) (e (e pZZ (h py8 (f py8 Qb))) (e pZ0 pZ0))) (j (k (d U4 (d U4 U4)) (j (f pZ2 pZ2) (h (n ri4 UD) pZ4))) (k (d U5 (d U5 U5)) (F 1 (r pZ5 pZ5) (i (h j1 (i Mz Mz)) (i yI yI))))))
abbrev pZ7:=p (O 1 (c aC pB7) Fk) UX
abbrev pZ8:=d tD (d tD tD)
abbrev pZ9:=d FP (i Q6 Q6)
lemma ri6:Aug 1 4 7 1 18 0 0:=matrix_leaf (by decide)
abbrev G0:=d cP cP
abbrev U6:=T 1 pAB (f qX Ni)
abbrev p0A:=A 6 (B 2 (d (j pNQ (e f3 Fo)) GF) (d (r pZ7 pZ7) (e pZ8 pZ8))) (H 3 (H 1 (H 1 pZ9 pZ9) (H 0 (H 0 (f ri6 (O 0 rV g2)) (f j8 j8)) TZ)) (d (F 2 (i (O 0 jR C2) G0) (r U6 U6)) (e Uu Uu)))
abbrev U7:=h eY (d S3 S3)
abbrev p0B:=g bT U7
abbrev p0C:=d (i eF q4) nL
abbrev G1:=c CY QA
abbrev p0D:=p fF bJ
abbrev U8:=d p0D p0D
abbrev p0E:=d bR bR
abbrev p0F:=H 0 (O 0 sV p0E) pWI
abbrev p0G:=d f7 f7
abbrev p0H:=A 6 (B 2 (d (e (m j7 (j eW f3)) pLQ) GQ) (F 2 (h nU (f nU (d nU (d nU (d nU (c cM dZ)))))) (d (r p0B p0B) pZA))) (H 3 (H 1 (t p0C p0C) (d (h G1 (d pn7 pWB)) (f U8 U8))) (t (F 1 p0F p0F) (i (f (i pvT lA) (H 0 p0G p0G)) pY4)))
abbrev p0I:=F 44 (B 21 pZ6 pZ6) (D 22 (D 11 p0A p0A) (D 11 p0H p0H))
abbrev p0J:=e DW DW
abbrev p0K:=h yZ (c p0J p0J)
abbrev p0L:=l p0K p0K
lemma p0M:Aug 1 2 28 0 40 8 0:=matrix_leaf (by decide)
lemma p0N:Aug 1 2 55 0 90 10 0:=matrix_leaf (by decide)
abbrev U9:=c (c (c (f po1 po1) d9) (f p0M p0M)) (f p0N p0N)
abbrev p0O:=f U9 U9
abbrev p0P:=f p0O p0O
abbrev p0Q:=c f4 a8
abbrev Va:=D 2 U9 (g (g D5 pIN) (g D5 p0Q))
lemma ri7:Aug 1 4 13 0 8 11 0:=matrix_leaf (by decide)
abbrev p0R:=c Mf (f fP fP)
abbrev p0S:=c (E 1 rI rJ) z6
abbrev p0T:=l (c (B 1 ri7 p0R) (f x1 x1)) (B 1 p0S p0S)
abbrev p0U:=D 6 (D 2 Va Va) (k p0T p0T)
abbrev Vb:=D 10 p0U p0U
lemma ri8:Aug 1 7 14 0 28 10 0:=matrix_leaf (by decide)
abbrev p0V:=t mU mU
abbrev p0W:=F 2 p0V p0V
lemma p0X:Aug 1 8 12 0 60 0 3:=matrix_leaf (by decide)
lemma Vc:Aug 1 6 8 0 30 3 0:=matrix_leaf (by decide)
abbrev p0Y:=d Vc Vc
abbrev p0Z:=s p2 pyU
lemma p00:Aug 1 15 28 0 252 0 6:=matrix_leaf (by decide)
abbrev p01:=x (A 15 (i (e pzL Sz) GF) (F 15 GF (F 8 (B 7 ri8 py2) (F 4 p0W p0W)))) (d (l (j (c Nq (c Cx Cx)) (k (d p0X p0X) (G 3 p0Y p0Z))) (F 1 GY GY)) (c (i (e (h EA (h EA yF)) pKT) (d SY SY)) (d p00 p00)))
abbrev p02:=A 20 p01 p01
lemma ri9:Aug 1 6 55 0 42 48 0:=matrix_leaf (by decide)
abbrev p03:=d cR cR
abbrev Vd:=B 1 pqN (h mU xD)
abbrev p04:=c Vd TR
abbrev p05:=A 4 (B 4 ri9 (m (g (d rdV rcT) (c (E 1 pxM gA) pv3)) (k (f ptD ptD) (c Nx p3)))) (l (l (p p03 pB5) (g Vd Vd)) (g p04 p04))
lemma rjA:Aug 1 2 110 0 18 101 0:=matrix_leaf (by decide)
lemma rjB:Aug 1 4 27 0 8 25 0:=matrix_leaf (by decide)
abbrev p06:=c (g bJ Gm) wO
abbrev p07:=l (B 1 rjB (c p0R p3)) (t p06 p06)
abbrev p08:=E 9 Va (E 6 (m rjA (g (l (c bS bD) (g wD wD)) (c (c CW aE) pu7))) (k p07 p07))
abbrev p09:=f Pp (f l6 d8)
lemma rjC:Aug 1 5 15 0 10 13 0:=matrix_leaf (by decide)
abbrev p1A:=h pZZ (c (c p09 p09) (d rjC (c k7 E1)))
abbrev p1B:=g (f pvV (c GX GX)) (d (c qE rX) z6)
abbrev p1C:=A 7 (q p1A p1A) (B 4 (c (i (e EZ Gi) (i Dl Dl)) (e y1 y1)) (D 2 p1B p1B))
abbrev p1D:=D 13 p1C p1C
abbrev Ve:=C 90 (B 40 p02 p02) (D 52 (E 22 (D 8 p05 p05) (B 11 p08 p08)) (A 26 p1D p1D))
abbrev p1E:=c GO GO
abbrev p1F:=E 1 SW d3
abbrev p1G:=d pP pP
abbrev p1H:=f Bp p1G
lemma p1I:Aug 1 3 42 0 42 0 2:=matrix_leaf (by decide)
abbrev p1J:=d p1I p1I
abbrev p1K:=j (e p1E p1E) (e (c (g (g pV pV) (t wB p1F)) p1H) (f p1J p1J))
lemma rjD:Aug 1 7 21 0 21 0 6:=matrix_leaf (by decide)
abbrev tI:=h cK kV
abbrev Vf:=h cK tI
abbrev p1L:=h cK (h cK Vf)
abbrev p1M:=d rjD p1L
abbrev p1N:=h Cs pVH
abbrev p1O:=k p1N p1N
abbrev p1P:=f pP p1G
abbrev p1Q:=e (j p1P (f Cs dX)) GK
abbrev p1R:=s p1Q p1Q
abbrev Vg:=v (c GK GK) p1O
abbrev Vh:=A 21 (F 12 (v p1K (v (c p1M p1M) p1O)) (F 6 p1R p1R)) (F 12 (v p1K Vg) (v Vg Vg))
abbrev p1S:=B 42 Vh Vh
abbrev iE:=i mM uP
abbrev p1T:=e fE fE
abbrev p1U:=c iE p1T
lemma rjE:Aug 1 3 21 0 14 17 0:=matrix_leaf (by decide)
abbrev p1V:=c sM sM
abbrev p1W:=f Cr Cr
abbrev G2:=f kZ kZ
abbrev p1X:=h G2 (f qL qL)
abbrev Vi:=e (h (k p1V (k sM vF)) (f p1W p1W)) (c (i s5 s5) (p s5 (u rM p1X)))
abbrev p1Y:=s Vi Vi
abbrev p1Z:=A 6 (s (j (d p1U p1U) (m (h rjE pU) (k kA (c pVC iZ)))) Vi) p1Y
lemma p10:Aug 1 4 27 0 60 12 0:=matrix_leaf (by decide)
abbrev p11:=O 0 sF qI
abbrev p12:=g p11 p11
abbrev Vj:=e fX L7
abbrev p13:=A 6 (j (e (m p10 (l pSV p12)) (h p10 (c (c (f dO dO) Mr) US))) (k (d Vj Vj) (j (c GM GM) (u fI (i ppY ppY))))) p1Y
abbrev p14:=A 24 (C 12 p1Z p1Z) (C 12 p13 p13)
lemma rjF:Aug 1 2 55 0 39 36 0:=matrix_leaf (by decide)
lemma p15:Aug 1 4 27 0 72 9 0:=matrix_leaf (by decide)
abbrev Vk:=f pyT pyT
abbrev p16:=l y1 (t rJ rJ)
lemma p17:Aug 1 5 55 0 80 39 0:=matrix_leaf (by decide)
abbrev p18:=d p17 p17
abbrev Vl:=p bI puH
abbrev p19:=e (e pzW aV) Gu
abbrev p2A:=A 4 (c (i (i pqT vT) Vl) (i Vl Vl)) (l p19 p19)
abbrev p2B:=x p2A p2A
abbrev p2C:=E 1 LK (g eB qE)
abbrev p2D:=e (g bJ (h eY q1)) (c w7 lP)
abbrev p2E:=e jF jF
abbrev p2F:=c G2 G2
abbrev G3:=d gZ bL
abbrev p2G:=y (f MI (S 0 G3 (d P5 i5))) (c (u BU (f eU eU)) (f Mm Mm))
abbrev p2H:=o p2G p2G
abbrev p2I:=g Mc Mc
abbrev p2J:=A 4 (c (u Mb pAQ) (f ppR ppR)) (l p2I p2I)
abbrev p2K:=c (f pzF pzF) xG
abbrev p2L:=f p2K p2K
abbrev p2M:=E 5 p2L p2J
abbrev p2N:=c rG rG
abbrev Vm:=c (f rf2 (f rfW (c (c Mn PT) (d pzO pzO)))) (f p2N p2N)
abbrev Vn:=f p2L Vm
abbrev Vo:=w Vn p2M
abbrev p2O:=A 30 (C 20 (D 5 (B 4 (e (y rjF (g P2 GH)) (c (d p15 p15) (f xG xG))) (A 4 (e Vk Vk) (o p16 p16))) (f (d (m (g py6 p0Q) (l pzC (g r0 r0))) (c (h D5 (c hI b7)) (c jE OP))) (d p18 p18))) (B 10 p2B p2B)) (B 15 (A 8 (j (l (B 2 (e LP LP) (r p2C p2C)) (B 1 p2D p2D)) (j (c (d p2E p2E) (c (f x4 pu9) OD)) (h (l (g eU qE) (t xH xH)) (c (u (f jM nT) (f qL G2)) (f (c qL qL) p2F))))) (F 4 p2H p2H)) (w (w p2J p2M) Vo))
abbrev Vp:=f nJ (f zQ (d FX FX))
abbrev p2P:=i pxL pxL
lemma rjG:Aug 1 4 28 0 52 15 0:=matrix_leaf (by decide)
abbrev Vq:=B 4 rjG (l pBW pBW)
abbrev kE:=g D5 Rt
lemma p2Q:Aug 1 5 55 0 230 9 0:=matrix_leaf (by decide)
abbrev p2R:=t kE kE
abbrev p2S:=z (h kE (d p2Q p2Q)) (o p2R p2R)
lemma rjH:Aug 1 15 55 0 420 27 0:=matrix_leaf (by decide)
abbrev Am:=x rjH p2S
abbrev G4:=x p2S Am
abbrev p2T:=B 10 (A 15 (i (e (d p7 ER) Vp) (e Vp Vp)) (B 15 (p TB p2P) (C 8 (E 4 (q rgL (c pz1 aE)) Vq) (z Vq Vq)))) G4
lemma rjI:Aug 1 7 110 0 392 54 0:=matrix_leaf (by decide)
lemma rjJ:Aug 1 3 110 0 168 54 0:=matrix_leaf (by decide)
lemma rjK:Aug 1 3 110 0 54 92 0:=matrix_leaf (by decide)
abbrev p2U:=g (g P2 pUR) (g (c wE aV) GH)
abbrev Vr:=l (d pyW pyW) (l US (l Mr (t Fh Fh)))
lemma rjL:Aug 1 4 55 0 112 27 0:=matrix_leaf (by decide)
abbrev p2V:=y rjL Vr
abbrev p2W:=D 2 p2V p2V
abbrev p2X:=A 5 Am Am
abbrev p2Y:=D 20 (B 10 G4 G4) (B 10 G4 (x Am Am))
abbrev p2Z:=g rL rD
abbrev Vs:=d x4 x4
abbrev Vt:=f Vs Vs
abbrev p20:=S 0 l8 Vt
abbrev p21:=h (o p2Z p2Z) (c p20 (S 0 Vt Vt))
abbrev p22:=c (c oX MH) OM
lemma p23:Aug 1 4 10 0 28 3 0:=matrix_leaf (by decide)
abbrev p24:=u eQ fV
abbrev p25:=E 4 (c (d p23 p23) uR) (l (y K0 (t p24 p24)) (G 1 O9 SH))
abbrev p26:=z p25 p25
abbrev p27:=A 16 (z (E 4 (c (T 1 b8 pOX) (f xB (d xB prU))) p21) (z (d p22 p22) p21)) (F 8 p26 p26)
lemma p28:Aug 1 10 55 0 90 46 0:=matrix_leaf (by decide)
abbrev p29:=r kE kE
abbrev p3A:=x p28 (x p28 (j p29 (o kE p29)))
lemma p3B:Aug 1 5 110 0 90 92 0:=matrix_leaf (by decide)
lemma p3C:Aug 1 6 110 0 270 65 0:=matrix_leaf (by decide)
abbrev p3D:=d p3C p3C
lemma p3E:Aug 1 2 15 0 30 0 0:=matrix_leaf (by decide)
lemma p3F:Aug 1 2 28 0 54 1 0:=matrix_leaf (by decide)
abbrev p3G:=O 0 c8 uP
abbrev p3H:=C 10 (f (d (E 5 (c (c (c eO BT) (f p3E p3E)) (f p3F p3F)) (k (c (g p3G p3G) prV) (c (c (i b5 xF) Bq) (d p7 p7)))) (e Vm Vm)) (f Vn Vn)) (x Vo Vo)
abbrev p3I:=B 30 (B 15 (A 25 p27 p27) (w (A 5 p3A p3A) (e (x p3B (x p3B (j (g kE kE) p2U))) (d p3D p3D)))) (A 15 p3H p3H)
lemma p3J:Aug 1 7 15 0 15 0 6:=matrix_leaf (by decide)
abbrev Vu:=f D0 D0
lemma rjM:Aug 1 4 14 0 36 5 0:=matrix_leaf (by decide)
abbrev p3K:=u wS qM
abbrev p3L:=O 0 Ai (f pBL pBL)
abbrev Vv:=B 4 (i (g gD (c F9 qS)) (i (d xO (d xO xO)) (i mE (e Lk Lk)))) (F 2 (h (B 2 rjM (g Ai Ai)) (c p3K p3K)) (F 1 p3L p3L))
lemma p3M:Aug 1 4 27 0 54 0 2:=matrix_leaf (by decide)
abbrev p3N:=d p3M p3M
lemma G5:Aug 1 4 13 0 28 6 0:=matrix_leaf (by decide)
abbrev p3O:=p a0 d0
abbrev p3P:=f p3O p3O
abbrev p3Q:=l (d z6 z6) p12
abbrev p3R:=A 5 (j (h (l (f fX fX) pyY) (f p3N p3N)) (m Vk (k (h G5 (c Dc Mr)) (d (m (Z 1 0 0 (U (V k2)) g5) pyP) (d nU nU))))) (z (c (h (c pCB pyF) (c p3P p3P)) (d Qe Qe)) (o p3Q p3Q))
abbrev Vw:=B 10 p3R p3R
abbrev p3S:=E 40 (B 20 (A 10 (F 5 (E 5 (f (d Ow (e jS (e jS jS))) (d Ow ED)) (x (d p3J ppM) (x p3J (G 5 (W 0 rf1 vS) (i (G 3 u4 Eg) Vu))))) Vv) (F 5 Vv Vv)) Vw) (D 20 Vw Vw)
abbrev p3T:=F 855 (C 428 (D 245 (A 86 p0I p0I) (B 170 (C 40 (D 20 (d (A 7 (A 4 (k (h (c l2 bF) (e pyR pyR)) (h P7 (e pyS pyS))) p0L) (A 4 (k (d LA (d LA LA)) (j pyQ (h pyP pyQ))) p0L)) (e p0P p0P)) Vb) (D 20 Vb Vb)) Ve)) (B 218 (B 126 p1S (B 84 Vh p1S)) (B 122 (B 48 p14 p14) (C 61 p2O p2O)))) (C 500 (B 190 (C 80 (D 35 (A 25 p2T p2T) (B 20 (C 8 (B 7 rjI (D 4 (m rjJ (n rjK p2U)) (l Vr Vr))) (A 4 p2W p2W)) (B 10 p2X p2X))) (A 40 p2Y p2Y)) (C 95 p3I p3I)) (D 340 (A 80 p3S p3S) (B 170 Ve Ve)))
lemma rwJ:Aug 62 110 169 3400 0 0 0:=B 1700 p3T p3T
lemma rjN:Aug 1 3 106 0 52 89 0:=matrix_leaf (by decide)
abbrev p3U:=k (f pyN pyN) (k (f pp6 pp6) (n Mp (k EH pyU)))
abbrev p3V:=u vW D3
abbrev p3W:=p (t eZ p3V) (i SA SA)
lemma rjO:Aug 1 8 27 0 108 0 4:=matrix_leaf (by decide)
lemma rjP:Aug 1 2 27 0 14 20 0:=matrix_leaf (by decide)
abbrev p3X:=E 1 rjP (g pqE (h sJ bW))
abbrev p3Y:=l (g p3W p3W) (B 2 rjO (r p3X p3X))
lemma An:Aug 1 3 106 0 45 91 0:=matrix_leaf (by decide)
abbrev p3Z:=c l4 dR
abbrev G6:=g (g p3Z P2) (g qD pzC)
abbrev p30:=q G6 G6
abbrev p31:=C 12 (m An (m An (m An (q An (n An G6))))) (v p30 p30)
abbrev tJ:=g (c jF jF) (g wG f4)
abbrev p32:=t tJ tJ
lemma Vx:Aug 1 4 53 0 96 29 0:=matrix_leaf (by decide)
abbrev p33:=g (c (c (u dT b4) hH) (c (i p5 p5) hH)) (E 1 rfK (g pqE (E 1 rI xH)))
abbrev p34:=t p33 p33
abbrev p35:=g dO (h jB bI)
abbrev p36:=r p35 p35
lemma rjQ:Aug 1 8 13 0 49 7 0:=matrix_leaf (by decide)
abbrev p37:=c (c (E 1 oW iL) MH) ptK
abbrev p38:=B 1 p37 p37
abbrev p39:=A 4 (l (d p36 (e MA MA)) (B 2 rjQ (p (B 1 U7 U7) (f pn4 pn4)))) (D 2 p38 p38)
abbrev p4A:=B 16 (z (q (D 2 p32 p32) (q Vx (k (f qD qD) (k MA pT8)))) (D 2 p34 p34)) (C 8 p39 p39)
lemma rjR:Aug 1 15 106 0 705 59 0:=matrix_leaf (by decide)
lemma rjS:Aug 1 7 106 0 329 59 0:=matrix_leaf (by decide)
abbrev p4B:=g CS (g p9 gA)
abbrev G7:=t p4B p4B
lemma rjT:Aug 1 8 106 0 376 59 0:=matrix_leaf (by decide)
abbrev p4C:=o G7 G7
lemma rjU:Aug 1 7 53 0 161 30 0:=matrix_leaf (by decide)
lemma Vy:Aug 1 4 26 0 52 0 2:=matrix_leaf (by decide)
abbrev Vz:=e i6 (d Vy Vy)
lemma rjV:Aug 1 2 53 0 46 30 0:=matrix_leaf (by decide)
abbrev p4D:=g CS (T 1 p9 gA)
abbrev p4E:=y rjV (r p4D p4D)
abbrev p4F:=B 2 p4E p4E
abbrev p4G:=c (p Ps (i yO (e eD (e nJ nJ)))) (p (h cH TB) p2P)
lemma p4H:Aug 1 7 53 0 168 29 0:=matrix_leaf (by decide)
abbrev p4I:=B 7 p4H (A 7 Vz (A 7 P6 (G 7 dL (G 7 cW pr4))))
abbrev p4J:=l (c ppE ppE) (l p9 (l fU Mh))
abbrev p4K:=B 4 Vx (D 2 p4J p4J)
abbrev tK:=B 15 p4G (C 8 p4I (z p4K p4K))
abbrev p4L:=l Mo yZ
abbrev p4M:=g (l qD p4L) (g qD (g dR jV))
lemma p4N:Aug 1 3 106 0 177 47 0:=matrix_leaf (by decide)
abbrev p4O:=j p4M (e p4M (d p4N p4N))
lemma p4P:Aug 1 3 106 0 99 73 0:=matrix_leaf (by decide)
abbrev p4Q:=d p4P p4P
lemma rjW:Aug 1 6 106 0 120 86 0:=matrix_leaf (by decide)
abbrev p4R:=c hF cX
abbrev p4S:=c (c p4R p4R) EC
lemma VA:Aug 1 4 8 0 8 6 0:=matrix_leaf (by decide)
abbrev p4T:=c (g (f lT lT) (c ptB (d VA jQ))) (f EC EC)
abbrev p4U:=B 9 p4O (n p4O (m (f p4Q p4Q) (n rjW (y (c (c (g lT (t pxM PZ)) EC) p4S) (g p4T p4T)))))
abbrev p4V:=c fX fX
abbrev p4W:=h CV p4V
abbrev p4X:=d p4W p4W
abbrev VB:=g aT Ai
lemma p4Y:Aug 1 4 13 0 24 7 0:=matrix_leaf (by decide)
abbrev p4Z:=c (f VB (d p4Y p4Y)) QF
lemma rjX:Aug 1 2 13 0 12 7 0:=matrix_leaf (by decide)
abbrev p40:=l (h CV (d rcP rcQ)) (c (y rjX (r pyO pyO)) ptK)
abbrev p41:=B 2 p40 p40
abbrev p42:=D 8 (l (f p4X p4X) (t p4Z p4Z)) (D 4 p41 p41)
abbrev p43:=D 10 p42 p42
abbrev G8:=g (c qC qC) (g jF xH)
abbrev p44:=r G8 G8
abbrev VC:=w (l p44 p44) (j (g G8 G8) G6)
lemma p45:Aug 1 9 106 0 135 91 0:=matrix_leaf (by decide)
abbrev p46:=B 9 (B 9 VC VC) (B 9 p45 (B 9 p45 VC))
abbrev p47:=D 54 (A 20 p43 p43) (D 27 p46 p46)
lemma p48:Aug 1 7 26 0 130 0 2:=matrix_leaf (by decide)
abbrev VD:=f qC qC
abbrev p49:=g (c VD VD) (g VD (c pyX jH))
abbrev p5A:=g p4V (g lT (g bI pwD))
abbrev p5B:=d pwO pwO
lemma p5C:Aug 1 4 26 0 80 6 0:=matrix_leaf (by decide)
abbrev p5D:=F 1 p0Y (e M8 (c fF fF))
lemma rjY:Aug 1 2 14 0 2 13 0:=matrix_leaf (by decide)
lemma p5E:Aug 1 3 10 0 30 0 0:=matrix_leaf (by decide)
abbrev p5F:=e aA (d p5E p5E)
abbrev p5G:=c r7 dE
abbrev p5H:=k (o (e (c l4 wE) (d p5C p5C)) (g p5D p5D)) (j (c pwT (h rjY (p l1 p5F))) (e (l P4 UT) (c p5G Nf)))
abbrev p5I:=h nD pxH
abbrev p5J:=C 55 (D 27 (B 15 (x (o (g (d p48 p48) (e py6 (c (h Cc pm3) OI))) (r p49 p49)) (j (r p5A p5A) (e (l p3Z p4L) (c (c (e mD C9) p5B) (d pzX pzX))))) tK) (B 15 (B 6 p5H p5H) tK)) (D 30 (B 15 (B 10 p4G (A 5 (F 2 (e (m DJ (k j8 (k Ml pvY))) (h nD (h nD OI))) (o Nc (e Na p5I))) (j (e (D 2 P0 (g Ct f4)) py3) (e (l (g eU DT) (t gA gA)) py3)))) tK) (B 15 tK tK))
abbrev p5K:=c nQ nQ
abbrev tL:=c m2 bK
abbrev p5L:=f tL e0
abbrev p5M:=i (h k5 h0) (d rd6 j0)
lemma rjZ:Aug 1 4 27 0 20 22 0:=matrix_leaf (by decide)
abbrev p5N:=c qC a8
abbrev p5O:=j (d rjZ (e p5N p5N)) (h pAE (f rfY (c (h LK qC) pv3)))
abbrev VE:=c wN wN
abbrev p5P:=i m8 Qt
abbrev tM:=k (e (h CV CS) VE) (k p5P (i hX Qt))
abbrev p5Q:=j tM tM
abbrev VF:=B 6 p5Q p5Q
abbrev p5R:=B 24 (B 12 (A 6 (i (j (e p5K p5K) (j puR p5L)) (i p5M p5M)) (j p5O p5O)) VF) (B 12 VF VF)
lemma rj0:Aug 1 3 53 0 72 29 0:=matrix_leaf (by decide)
abbrev p5S:=m rj0 (k (f i6 i6) (k (f LO LO) Nx))
abbrev p5T:=D 6 (k prA (k (d pkK pkK) (e po4 L1))) (q p5S p5S)
lemma rj1:Aug 1 9 106 0 432 58 0:=matrix_leaf (by decide)
abbrev p5U:=u a1 Fi
abbrev VG:=p hA (p cY p5U)
abbrev p5V:=i v8 v8
abbrev p5W:=e i6 prA
abbrev p5X:=A 9 (d p5W p5W) (A 9 (d Cy Cy) (F 9 Cf (E 9 hA (F 5 (H 2 Qp Qp) pw3))))
abbrev G9:=g CS Qa
abbrev p5Y:=B 2 Vx (t G9 G9)
abbrev p5Z:=D 2 p5Y p5Y
abbrev p50:=C 8 (d p4I (d p4H (c (c Dy ET) (c MU MU)))) (D 4 p5Z p5Z)
abbrev p51:=B 15 p50 p50
lemma p52:Aug 1 9 106 0 171 87 0:=matrix_leaf (by decide)
abbrev p53:=r tJ tJ
abbrev p54:=c CW dR
abbrev p55:=w (l p53 p53) (j (g tJ tJ) (g (g p54 pzV) (g (c Mx Mx) pzV)))
abbrev p56:=B 9 p52 (B 9 p52 p55)
abbrev p57:=k tM tM
lemma p58:Aug 1 3 53 0 48 37 0:=matrix_leaf (by decide)
abbrev p59:=d p58 p58
abbrev p6A:=f p59 p59
lemma rj2:Aug 1 6 106 0 114 87 0:=matrix_leaf (by decide)
lemma rj3:Aug 1 3 53 1 104 0 0:=matrix_leaf (by decide)
lemma rj4:Aug 1 3 53 0 105 18 0:=matrix_leaf (by decide)
abbrev VH:=c (d rj3 rj4) p4S
lemma p6B:Aug 1 19 106 0 361 87 0:=matrix_leaf (by decide)
abbrev p6C:=e (j (g (c Ct jF) (g jF f4)) (l p54 (l Mx (l bM (l aD LN))))) (c (c (p a3 pkN) CX) (c (p b4 dZ) OP))
abbrev p6D:=B 19 p6B (B 19 p6B (C 10 p55 (A 5 p6C p6C)))
abbrev Ha:=C 38 (C 15 (B 9 p56 p56) (B 9 p57 (n p57 (m (c p6A p6A) (n rj2 (y VH (t VH VH))))))) (B 19 p6D p6D)
abbrev p6E:=B 71 Ha Ha
abbrev p6F:=S 0 KS aF
abbrev Ao:=g (c gJ gJ) (T 1 gJ p6F)
abbrev dP:=c a5 a5
abbrev p6G:=g dP (c j9 aH)
abbrev Hb:=c p6G (c BG fM)
abbrev Hc:=r Hb Hb
abbrev VI:=r Ao Ao
abbrev p6H:=j (o Ao Hc) (o Hb VI)
abbrev eH:=T 1 bG pkP
abbrev VJ:=g BG eH
abbrev p6I:=g p6G VJ
abbrev p6J:=o Hb Hc
abbrev Hd:=c c9 bS
abbrev kF:=g a7 Hd
abbrev p6K:=g f8 kF
abbrev p6L:=p FO aD
abbrev n7:=c dN dN
abbrev p6M:=c dN pL0
abbrev p6N:=w p6J (l (l (c (F 1 zP Qs) Nw) (l (h c0 ps6) (o eS (o aH (t iO iO))))) (o (c n7 p6M) (r VJ VJ)))
abbrev p6O:=C 8 (z p6J (o (g p6K (g f8 (g a7 (c p6L a2)))) VI)) p6N
abbrev p6P:=c hS hS
abbrev He:=l hS h9
abbrev dQ:=c j4 eT
abbrev Ap:=c (c nB eT) gI
lemma rj5:Aug 1 2 74 0 54 47 0:=matrix_leaf (by decide)
abbrev VK:=c dP lB
abbrev Hf:=g dP pzI
abbrev p6Q:=r Hf Hf
lemma p6R:Aug 1 2 18 0 24 6 0:=matrix_leaf (by decide)
abbrev VL:=f p6R p6R
abbrev p6S:=h VL RN
abbrev p6T:=O 0 dT lU
abbrev p6U:=j (e Ap Ap) (k p6S (k Nv (e jZ (c p6T p6T))))
abbrev p6V:=e qF qF
abbrev p6W:=e dP dP
abbrev p6X:=e sP p6W
abbrev Hg:=p cW vS
lemma rj6:Aug 1 10 13 0 0 13 0:=matrix_leaf (by decide)
lemma rj7:Aug 1 10 13 0 0 0 10:=matrix_leaf (by decide)
abbrev p6Y:=F 4 (s (i p6V (e p9 L7)) (e p6X p6S)) (o (c (i (F 2 pnV (F 2 a9 v3)) Hg) (i Hg Hg)) (l (d rj6 rj7) (F 2 OW (e plF eS))))
abbrev p6Z:=C 14 (v (z (e (g (l p6P He) (g f8 dQ)) (c Ap Ap)) (z (h rj5 (c VK VK)) (l p6Q p6Q))) (k p6U p6U)) (A 7 p6Y p6Y)
lemma rj8:Aug 1 4 26 0 52 13 0:=matrix_leaf (by decide)
abbrev p60:=g (d rj8 Vy) (g p5G (c EW dE))
abbrev p61:=c (p a3 r3) (d rdC rdD)
abbrev p62:=w (l (e (d yY yY) VE) (e (r Qa Qa) (d pzP pzP))) (j (r G9 G9) (k (c pqA pqA) (k (d rfR rfS) (o rD pwM))))
abbrev Hh:=C 14 (v (w (t p60 p60) (A 5 (d p61 p61) (A 5 (d CX CX) (c (L 5 uU sO) (d jD jD))))) (n tM tM)) (B 7 p62 p62)
abbrev p63:=F 27 Hh Hh
abbrev p64:=B 27 Hh Hh
abbrev p65:=F 54 p64 p64
abbrev p66:=F 108 p65 p65
abbrev p67:=B 795 (B 284 (C 195 (A 105 p5J p5J) (C 105 (A 45 p5R p5R) (D 60 (E 27 (A 9 p5T p5T) (B 27 rj1 (B 18 (c (c (A 9 Cy (w pzS (A 5 hM pzU))) (p r8 (c e6 e6))) (c VG (c p5V p5V))) (A 9 p5X p5X)))) (A 30 p51 p51)))) (C 142 p6E p6E)) (B 358 (B 216 (B 108 (B 54 (F 29 (C 15 (C 9 p6H (z (z Ao (o p6I p6I)) (o Hc Hc))) p6O) (C 15 (C 8 p6H p6N) p6O)) (F 27 p6Z p6Z)) (F 54 p63 p63)) p66) (B 216 (C 71 Ha Ha) p66))
lemma rwK:Aug 63 106 166 3329 0 0 0:=L 2968 (C 188 (B 75 (C 54 (B 30 (C 8 (E 6 rjN (k p3U p3U)) (A 4 p3Y p3Y)) (B 15 p31 p31)) (A 27 p4A p4A)) (C 30 (B 30 (B 15 rjR (C 8 (B 7 rjS (z (g (l i6 (l LO pCE)) (g i6 (c l4 aE))) (l G7 G7))) (B 8 rjT (A 4 p4C p4C)))) (A 15 (C 8 (B 7 rjU (d (A 7 Vz (A 7 (u bH P6) py2)) (c Vz (c ptU pxQ)))) (D 4 p4F p4F)) tK)) (D 15 p4U p4U))) (D 94 p47 p47)) (F 1484 p67 p67)
abbrev VM:=g aU k4
abbrev p68:=c (c kZ cS) dX
abbrev p69:=d (o VM (r VM VM)) (e p68 p68)
abbrev VN:=q p69 p69
abbrev p7A:=c N3 DE
abbrev tN:=c fD aW
abbrev Hi:=c dI dI
abbrev Aq:=e aU aU
abbrev p7B:=g Aq (g BD f2)
abbrev p7C:=t p7B p7B
abbrev VO:=D 7 VN (B 4 (m (c (c hD hD) p7A) (h (l tN (l eT pmV)) (c Hi pU))) (D 2 p7C p7C))
abbrev p7D:=F 26 (C 13 (D 6 VN VN) VO) (C 13 VO VO)
abbrev p7E:=B 51 p7D p7D
abbrev p7F:=B 102 p7E p7E
lemma rj9:Aug 1 8 51 0 72 42 0:=matrix_leaf (by decide)
abbrev p7G:=k iZ (u pu6 pEV)
abbrev p7H:=u dU tH
lemma p7I:Aug 1 5 51 0 75 36 0:=matrix_leaf (by decide)
abbrev p7J:=d p7I p7I
abbrev p7K:=d p7J p7J
lemma p7L:Aug 1 2 26 0 32 10 0:=matrix_leaf (by decide)
lemma rkA:Aug 1 3 25 0 0 0 3:=matrix_leaf (by decide)
lemma rkB:Aug 1 3 25 0 0 25 0:=matrix_leaf (by decide)
abbrev p7M:=m (c (c L6 mD) (f p7L p7L)) (k (d rkA rkB) (g Pg (c jT bF)))
abbrev p7N:=n p7M p7M
abbrev p7O:=D 6 p7N p7N
abbrev VP:=f mR jO
abbrev Ar:=h mR VP
abbrev Hj:=H 0 jI jI
abbrev p7P:=d (e d7 y6) mW
abbrev p7Q:=g Ar p7P
abbrev p7R:=l (g (c Ar Ar) (g Hj p7P)) (g p7Q p7Q)
abbrev p7S:=q p7R p7R
abbrev p7T:=v p7S p7S
lemma rkC:Aug 1 16 51 0 384 27 0:=matrix_leaf (by decide)
lemma rkD:Aug 1 3 25 0 9 22 0:=matrix_leaf (by decide)
lemma rkE:Aug 1 3 25 0 26 0 2:=matrix_leaf (by decide)
lemma rkF:Aug 1 8 26 0 80 0 5:=matrix_leaf (by decide)
abbrev p7U:=i fW cC
abbrev p7V:=F 2 (i p7U l1) (o p2 pvZ)
abbrev p7W:=f sI sI
abbrev p7X:=l p7W (l hP pq4)
lemma rkG:Aug 1 8 13 0 52 0 4:=matrix_leaf (by decide)
lemma p7Y:Aug 1 2 25 0 38 6 0:=matrix_leaf (by decide)
abbrev p7Z:=f p7Y p7Y
abbrev p70:=D 2 (c p7Z Ms) (g (g bV Ct) yX)
abbrev p71:=o p70 p70
abbrev p72:=z p71 p71
lemma rkH:Aug 1 4 51 0 76 32 0:=matrix_leaf (by decide)
abbrev p73:=g (g jC CN) (S 0 Ct p9)
abbrev Hk:=c (p g2 (f b3 pt3)) pwB
lemma rkI:Aug 1 4 26 0 60 11 0:=matrix_leaf (by decide)
abbrev p74:=r (B 4 rkH (D 2 p73 p73)) (g Hk (B 1 rkI (g Ec (E 1 rI (t rI py1)))))
abbrev p75:=w p74 p74
abbrev p76:=C 10 p75 p75
lemma VQ:Aug 1 51 64 0 1632 32 0:=matrix_leaf (by decide)
lemma rkJ:Aug 1 3 51 0 0 0 3:=matrix_leaf (by decide)
lemma rkK:Aug 1 3 51 0 0 51 0:=matrix_leaf (by decide)
abbrev p77:=d rkJ rkK
abbrev p78:=f p77 p77
abbrev p79:=e p78 p78
abbrev p8A:=e p79 p79
abbrev p8B:=e p8A p8A
lemma rkL:Aug 1 25 64 0 800 32 0:=matrix_leaf (by decide)
lemma rkM:Aug 1 12 32 0 192 0 6:=matrix_leaf (by decide)
lemma rkN:Aug 1 2 32 1 31 0 0:=matrix_leaf (by decide)
abbrev VR:=f rkN pyD
abbrev p8C:=t VR VR
abbrev VS:=y VR p8C
abbrev p8D:=B 6 rkM (j VS VS)
lemma rkO:Aug 1 6 32 0 96 0 3:=matrix_leaf (by decide)
abbrev p8E:=n rkO VS
lemma rkP:Aug 1 3 32 0 18 26 0:=matrix_leaf (by decide)
abbrev kG:=c xV xV
abbrev p8F:=c kG kG
lemma rkQ:Aug 1 4 32 0 64 0 2:=matrix_leaf (by decide)
abbrev VT:=B 2 rkQ p8C
abbrev p8G:=e rL p5B
abbrev p8H:=F 1 p8G p8G
abbrev p8I:=F 2 p8H p8H
lemma p8J:Aug 1 6 8 0 48 0 0:=matrix_leaf (by decide)
abbrev p8K:=d p8J p8J
abbrev p8L:=c puV (c (i vX aK) p8K)
abbrev p8M:=r GW GW
abbrev p8N:=x (F 4 p8I p8I) (w (e p8L p8L) (o (o GW p8M) (o (c (h nH (c eZ eZ)) (c (u xR bT) pm5)) p8M)))
abbrev Hl:=c u0 aL
abbrev VU:=e Hl Hl
abbrev Hm:=f (d (j cO (l vM Mw)) VU) (d VU VU)
abbrev p8O:=q Hm Hm
abbrev p8P:=e Ah Ah
abbrev p8Q:=m cN (c EZ xV)
abbrev p8R:=h Lh (c iE pO8)
abbrev p8S:=B 1 p8R p8R
abbrev VV:=B 7 (j Hm Hm) (B 4 (s (i p8P p8P) (e p8Q (e kG kG))) (o p8S p8S))
abbrev p8T:=A 26 (H 13 (D 6 p8O p8O) VV) (H 13 VV VV)
abbrev p8U:=D 51 p8T p8T
abbrev rkR:=B 204 (B 51 (F 75 (C 24 (B 24 (e (B 21 rj9 (A 12 (h (k (D 6 De (A 6 gD (s x2 x2))) p7G) (c (T 0 w9 w9) p20)) (A 7 (h (T 5 iZ (L 5 jG (D 5 l7 (E 5 lO pmB)))) (c l8 pxA)) (F 1 (q p7H p7H) (h rgF (O 0 b8 B9)))))) (f p7K p7K)) (C 12 p7O p7O)) (B 12 p7T p7T)) (B 40 (C 16 (B 19 rkC (C 8 (A 6 (o (k NY (k D7 sD)) (D 2 rkD (D 2 rkE (l bU Pg)))) (B 6 rkF (k p7V p7V))) (A 4 (o p7X p7X) (l (B 2 rkG p36) (p (B 2 rfP (F 1 kW kW)) (d LC (h (c bZ aY) poI))))))) (B 8 p72 p72)) (B 20 p76 p76))) (B 51 (d VQ VQ) (B 51 (i p8B p8B) (B 51 VQ (C 26 (B 25 rkL (C 13 (A 6 p8D p8D) (C 7 (k p8E p8E) (E 4 (c (n rkP (g UF xS)) p8F) (l VT VT))))) (A 13 p8N p8N)))))) (F 102 p8U p8U)
abbrev Hn:=i DM pnV
abbrev p8V:=d Hn gG
abbrev p8W:=H 1 p8V p8V
abbrev p8X:=d m9 m9
abbrev p8Y:=H 0 p8X p8X
abbrev p8Z:=c p8Y p8Y
abbrev p80:=f (n pu1 (n Eo pwX)) p8Z
abbrev VW:=i hJ hJ
abbrev As:=e c5 c5
lemma p81:Aug 1 2 10 0 4 8 0:=matrix_leaf (by decide)
abbrev At:=i bL j0
abbrev p82:=i (h p81 plO) At
abbrev p83:=d (i (i (j cT pAX) VW) As) (d p82 p82)
abbrev p84:=F 6 (s (F 2 p8W p8W) p80) (s p83 p83)
abbrev p85:=i (f (O 1 xR Ew) D7) G0
abbrev p86:=t p85 p85
abbrev p87:=i K3 K3
lemma rkS:Aug 1 10 16 0 50 11 0:=matrix_leaf (by decide)
abbrev VX:=e aS y5
abbrev p88:=h bQ iE
abbrev VY:=i p88 As
abbrev Ho:=B 2 VY (B 1 VY VY)
abbrev p89:=D 6 (k (F 2 p86 p86) (d (e p8Q (c p87 p87)) (d rkS (i VX VX)))) (k Ho Ho)
lemma p9A:Aug 1 7 64 0 231 31 0:=matrix_leaf (by decide)
abbrev p9B:=c (c q0 qZ) pyF
abbrev p9C:=B 7 p9A (B 7 p9A (E 4 (c (n reI (g UF puK)) p8F) (l VT (g p9B p9B))))
abbrev p9D:=C 7 p9C p9C
lemma p9E:Aug 1 14 64 0 462 31 0:=matrix_leaf (by decide)
abbrev p9F:=i LQ bT
abbrev p9G:=c p9F rO
abbrev p9H:=d Os Eo
lemma rkT:Aug 1 4 16 0 32 8 0:=matrix_leaf (by decide)
lemma rkU:Aug 1 4 16 0 32 0 2:=matrix_leaf (by decide)
abbrev p9I:=g (f (c Oh j2) (f puY puY)) (c (c (i iK aO) sA) (d rkT rkU))
abbrev p9J:=g Oz Oz
lemma p9K:Aug 1 7 32 0 168 8 0:=matrix_leaf (by decide)
lemma rkV:Aug 1 14 16 0 112 0 7:=matrix_leaf (by decide)
abbrev p9L:=B 7 (c (d GZ GZ) (i (d Rz Rz) (e aE OM))) (d (e (z (g pXJ El) (l p9J p9J)) (d p9K p9K)) (c (d rkV GZ) (i pD1 (h bW (h bW q8)))))
abbrev p9M:=D 49 (A 26 (B 13 p84 p84) (D 13 p89 p89)) (D 21 (B 14 p9D p9D) (B 14 (B 7 p9E (B 7 p9E (z (g (g p9G p9G) (c (c (i K8 bT) rO) p9H)) (o p9I p9I)))) (A 7 p9L p9L)))
abbrev p9N:=u Bm sI
abbrev p9O:=f p9N p9N
abbrev VZ:=e p9O p9O
abbrev p9P:=d (r VB VB) VZ
abbrev V0:=d iP BL
abbrev p9Q:=i V0 V0
lemma p9R:Aug 1 8 10 0 20 0 6:=matrix_leaf (by decide)
abbrev p9S:=d p9R p9R
abbrev p9T:=H 3 (f p9Q p9Q) (n (e kD kD) (d (s (i oV pZ) pr5) p9S))
abbrev p9U:=h rfJ qF
abbrev p9V:=e (B 1 p9U p9U) (d wN wN)
abbrev p9W:=H 3 (B 2 p9V p9V) (d (j (c Hj (O 0 tE Lr)) (p (q l0 wK) (f zH zH))) (h (d G5 G5) (h G5 (i (d xQ xQ) p1X))))
abbrev p9X:=D 14 (D 6 (q (l p9P p9P) (d (k (i Oo Oo) (e (m Ev po4) (c j8 j8))) (c VZ VZ))) (k p9T p9T)) (F 7 p9W p9W)
abbrev V1:=F 27 p9X p9X
abbrev p9Y:=h pwC Lz
abbrev p9Z:=c (F 1 p9Y p9Y) (p ptO (i Lz Lz))
abbrev Hp:=c gD gD
abbrev Hq:=h Ca uZ
abbrev V2:=f Hq Hq
abbrev p90:=d v5 tI
abbrev Hr:=h vA pA
abbrev p91:=c (c Hr Hr) dG
abbrev p92:=q (B 2 p9Z p9Z) (n (e (c hU Hp) V2) (e p90 (f p91 p91)))
abbrev p93:=i pAY pAY
abbrev p94:=d x4 Vs
abbrev p95:=p yD (f p94 p94)
abbrev p96:=k (d p93 p93) (f (p (m l0 L0) (f D7 D7)) p95)
abbrev p97:=e Lh (h i1 (e cO cO))
abbrev p98:=B 1 p97 p97
lemma p99:Aug 1 5 13 0 15 10 0:=matrix_leaf (by decide)
abbrev qaA:=d p99 (d p99 LP)
lemma rkW:Aug 1 5 13 0 10 11 0:=matrix_leaf (by decide)
lemma qaB:Aug 1 3 13 0 9 10 0:=matrix_leaf (by decide)
abbrev qaC:=f qaB (d qaB wL)
abbrev qaD:=s (e qaA qaA) (e (n rkW (c hN pQO)) (f qaC qaC))
abbrev qaE:=e Lh pmT
abbrev qaF:=B 1 qaE qaE
abbrev qaG:=D 4 p96 (D 2 qaF qaF)
abbrev V3:=c gM lP
abbrev qaH:=i (e (y LK (T 2 aJ Qn)) V3) (e V3 V3)
abbrev Hs:=c cM r3
abbrev qaI:=e Hs Hs
lemma qaJ:Aug 1 6 9 0 9 0 5:=matrix_leaf (by decide)
abbrev eI:=d qaJ psS
abbrev Ht:=c bK bU
abbrev V4:=k rY (c (L 2 d4 ppG) b8)
abbrev qaK:=j (c (d qaJ eI) (h Ue pxP)) (m (h MI (f MI Ht)) V4)
abbrev qaL:=F 216 (D 101 p9M p9M) (F 108 (D 54 V1 V1) (D 54 V1 (B 27 (C 13 (A 7 p92 p92) (A 6 (D 4 p96 (D 2 p98 p98)) (n qaD qaD))) (F 13 (F 7 qaG qaG) (B 6 (s (B 2 qaH qaH) (s (d qaI qaI) (j (d Hs Hs) (k (f n0 n0) (f (L 3 iQ Oc) Q6))))) (s qaK qaK))))))
abbrev qaM:=H 836 (H 399 (H 204 p7F p7F) rkR) (B 418 qaL qaL)
lemma rwL:Aug 64 103 164 3286 0 0 0:=F 1643 qaM qaM
lemma qaN:Aug 1 5 165 0 255 114 0:=matrix_leaf (by decide)
abbrev eJ:=c aA aW
abbrev V5:=m (g (c (g aU Cq) (c (c CL CL) cO)) (g (c aU l3) (c Dv cO))) (l (c (g eJ pnT) (c bD (c eT aL))) (g (g bD Cp) (c Lq dX)))
abbrev qaO:=x V5 V5
abbrev qaP:=D 10 V5 qaO
abbrev qaQ:=E 15 (d qaN qaN) qaP
abbrev qaR:=c h6 h6
abbrev V6:=c Lr Lr
abbrev qaS:=l pkT (t pl7 pl7)
abbrev qaT:=c qI b8
abbrev qaU:=k (c qaT qaT) V4
abbrev V7:=A 6 (D 4 (c (c qaR qaR) (c V6 (f CR CR))) (D 2 qaS qaS)) (q qaU qaU)
abbrev qaV:=A 4 (g (c kA rY) (g rY (c yV b8))) (k (g rY (f f2 CR)) V4)
abbrev V8:=D 5 qaV qaV
abbrev qaW:=E 40 qaQ (A 20 (D 10 V7 V7) (D 10 V8 V8))
abbrev qaX:=D 55 qaW qaW
abbrev qaY:=c aU (c aS r9)
abbrev qaZ:=g (c (g aU ME) qaY) (g qaY (S 0 Dv cO))
abbrev qa0:=D 2 qaZ qaZ
abbrev Hu:=z qa0 qa0
abbrev qa1:=C 8 Hu Hu
abbrev tO:=f cK cK
abbrev qa2:=c cD tO
abbrev qa3:=g (c (g o0 k4) qa2) (g qa2 (c Cq tO))
abbrev qa4:=D 2 qa3 qa3
lemma rkX:Aug 1 2 165 0 125 103 0:=matrix_leaf (by decide)
abbrev V9:=g k9 Lq
lemma rkY:Aug 1 3 21 0 0 0 3:=matrix_leaf (by decide)
lemma rkZ:Aug 1 3 21 0 0 21 0:=matrix_leaf (by decide)
abbrev n8:=d rkY rkZ
lemma qa5:Aug 1 2 20 0 24 8 0:=matrix_leaf (by decide)
lemma qa6:Aug 1 2 41 0 52 15 0:=matrix_leaf (by decide)
lemma qa7:Aug 1 2 83 0 102 32 0:=matrix_leaf (by decide)
abbrev qa8:=c (c (c (f qa5 qa5) (c (f pqI pqI) c4)) (f qa6 qa6)) (f qa7 qa7)
abbrev qa9:=D 15 (A 10 V7 V8) qaQ
abbrev qbA:=D 35 qa9 qa9
lemma rk0:Aug 1 3 165 0 168 109 0:=matrix_leaf (by decide)
abbrev tP:=g aW prC
abbrev qbB:=g bD tP
abbrev qbC:=l (c qbB (c bD Hl)) (g qbB (c Ld dX))
abbrev Wa:=q qbC qbC
abbrev qbD:=C 12 (E 6 rk0 Wa) (v Wa Wa)
lemma rk1:Aug 1 3 165 0 114 127 0:=matrix_leaf (by decide)
abbrev Hv:=c (f fD Ly) cJ
abbrev Wb:=u FH qS
abbrev Wc:=g cJ (c Wb m1)
lemma Wd:Aug 1 4 21 0 21 0 3:=matrix_leaf (by decide)
lemma rk2:Aug 1 3 4 0 7 2 0:=matrix_leaf (by decide)
abbrev qbE:=C 17 qaP (D 10 (E 7 rk1 (A 4 (g (g Hv Wc) (g (c Gl Gl) (B 1 Wd (g fT f2)))) (l (g Hv (g cJ (c (L 1 rk2 F9) m1))) (g Wc Wc)))) qaO)
abbrev qbF:=B 64 (C 18 qbD qbD) (C 32 qbE qbE)
abbrev qbG:=B 100 qbF qbF
abbrev qbH:=g cD Cq
abbrev Hw:=c qbH (c pSN l3)
abbrev Hx:=r Hw Hw
abbrev Au:=o Hw Hx
abbrev qbI:=l V9 (g Cp Cp)
abbrev qbJ:=c z7 n8
abbrev We:=k Au (e qbI (c qbJ (c dX n8)))
abbrev qbK:=B 6 We We
abbrev tQ:=S 0 pkP aH
abbrev qbL:=r tQ tQ
abbrev Hy:=e (d Kg Kg) aA
abbrev qbM:=c Hy Hy
abbrev qbN:=d Hy Hy
abbrev Wf:=f (k (o tQ qbL) (e (k eT Bv) Hl)) (c (d qbM qbM) (c qbN p95))
abbrev Wg:=H 0 fO fO
abbrev Wh:=H 0 Wg Wg
abbrev qbO:=k (Z 24 0 0 (V (U Wh)) (U (V (U Wh)))) (L 3 Wh (Z 21 3 0 (U (V (U (h b5 jO)))) (V (U (f mN mN)))))
abbrev qbP:=C 30 (D 12 qbK qbK) (D 24 We (A 12 (A 6 Wf Wf) (A 6 Wf (k qbO qbO))))
abbrev qbQ:=B 54 qbP qbP
lemma Wi:Aug 1 3 165 0 312 61 0:=matrix_leaf (by decide)
abbrev Hz:=c b6 b6
lemma Av:Aug 1 3 21 0 42 0 1:=matrix_leaf (by decide)
abbrev qbR:=c (c Hz Hz) (f Av (d Av Av))
lemma rk3:Aug 1 3 83 0 12 79 0:=matrix_leaf (by decide)
lemma rk4:Aug 1 3 41 0 0 0 3:=matrix_leaf (by decide)
lemma rk5:Aug 1 3 41 0 0 41 0:=matrix_leaf (by decide)
lemma Wj:Aug 1 10 165 0 610 104 0:=matrix_leaf (by decide)
abbrev qbS:=c Lc cO
abbrev HA:=g Hw (g TT qbS)
abbrev qbT:=D 2 HA HA
abbrev qbU:=z qbT qbT
abbrev qbV:=g Lx k4
abbrev Wk:=c Ac Ac
abbrev Wl:=h (o qbV qbV) (c Wk Ad)
abbrev qbW:=h (r k4 k4) Ad
abbrev Wm:=E 16 (o HA HA) (A 8 (A 4 Wl Wl) (A 4 Wl (l qbW qbW)))
abbrev qbX:=B 36 (e (m Wi (m Wi (m Wi (k (c qbR qbR) (n rk3 (k (d rk4 rk5) (g pl8 (c KP aL)))))))) (d Wj (d Wj Wj))) (C 20 (B 8 qbU qbU) Wm)
abbrev qbY:=B 39 qbX qbX
lemma rk6:Aug 1 7 21 0 0 0 7:=matrix_leaf (by decide)
lemma rk7:Aug 1 7 21 0 0 21 0:=matrix_leaf (by decide)
abbrev qbZ:=e (e (k Aj (k aW B8)) qbJ) (c (c pzY pzY) (d rk6 rk7))
abbrev Wn:=e (r tP tP) (c Dy D6)
abbrev qb0:=A 13 (C 7 (j Au Au) (z Au (o Hx Hx))) (A 7 (j qbZ qbZ) (s (F 2 Wn Wn) (i (e (j l3 pqJ) (c MV (d rd2 rd3))) (i (e mD ppL) (e dR (h eA L7))))))
abbrev qb1:=B 26 qb0 qb0
abbrev qb2:=B 52 qb1 qb1
abbrev qb3:=c pnX pnX
abbrev qb4:=h cB dM
lemma HB:Aug 1 3 10 0 6 8 0:=matrix_leaf (by decide)
abbrev qb5:=i NI NI
abbrev Wo:=a 0 dA Mg
abbrev qb6:=H 0 C5 Wo
abbrev qb7:=H 0 qb6 qb6
abbrev HC:=c qP qP
abbrev qb8:=f HC HC
abbrev qb9:=d nZ nZ
abbrev qcA:=p (D 2 E4 (B 1 sG sG)) (a 0 nZ (d qb9 qb9))
abbrev Wp:=A 4 (H 0 (d (u d2 ppK) qb8) qb7) (D 2 qcA qcA)
abbrev Wq:=A 5 (l (H 0 (n qb4 (m HB (m HB (q HB (n HB n4))))) (f qb5 qb5)) (H 2 qb7 (d (F 1 sG sG) qb8))) Wp
abbrev qcB:=B 40 (A 5 (j Hx Au) (e (j (g qbH qbS) qbI) (c (c qb3 Ul) (c (h cO dX) Ul)))) (A 20 (A 10 Wq Wq) (A 10 Wq (A 5 Wp Wp)))
abbrev qcC:=D 20 Wm Wm
abbrev qcD:=C 40 qcC qcC
abbrev qcE:=D 840 (D 400 (B 199 (C 110 qaX qaX) (B 140 (C 27 (B 16 qa1 qa1) (C 11 (B 8 Hu Hu) (n (z qa4 qa4) (e (m rkX (l (c V9 (c eJ n8)) (g V9 (c Lq n8)))) (f qa8 qa8))))) (C 70 qbA qbA))) (D 200 qbG qbG)) (D 468 (B 156 (C 108 qbQ qbQ) (C 78 qbY qbY)) (D 260 (B 104 qb2 qb2) (E 160 (D 50 qcB qcB) (B 80 qcD qcD))))
lemma rwM:Aug 64 104 165 3318 0 0 0:=D 1659 qcE qcE
abbrev qcF:=F 1 (r NF NF) (i p9F Pc)
lemma Wr:Aug 1 8 24 0 120 9 0:=matrix_leaf (by decide)
abbrev Ws:=c c7 c7
abbrev qcG:=s (s qcF qcF) (j (d Wr Wr) (j (c lJ lJ) (j Ws (g f6 NT))))
lemma rk8:Aug 1 12 33 0 168 19 0:=matrix_leaf (by decide)
abbrev qcH:=k pu1 pBG
abbrev qcI:=B 6 rk8 (j qcH qcH)
abbrev qcJ:=v qcI qcI
abbrev qcK:=g xS zA
lemma qcL:Aug 1 3 66 0 132 22 0:=matrix_leaf (by decide)
abbrev qcM:=d qcL qcL
lemma qcN:Aug 1 6 66 0 264 22 0:=matrix_leaf (by decide)
abbrev qcO:=g j2 x9
lemma qcP:Aug 1 8 66 0 352 22 0:=matrix_leaf (by decide)
abbrev qcQ:=d pR r7
abbrev qcR:=i qcQ qcQ
lemma rk9:Aug 1 13 16 0 112 0 6:=matrix_leaf (by decide)
abbrev qcS:=g dO (i iS aO)
abbrev qcT:=r qcS qcS
lemma rlA:Aug 1 5 12 0 24 0 3:=matrix_leaf (by decide)
abbrev qcU:=F 5 (F 4 (e (f (t reF (c (p g8 K9) ML)) kG) (c qcR qcR)) (B 4 rk9 (F 2 qcT qcT))) (w (e Hk Hk) (w Hk (k (B 2 rlA (g D4 D4)) (m Qc (k (i jL jL) wQ)))))
abbrev qcV:=C 25 (B 24 (A 9 qcG qcG) (A 12 qcJ qcJ)) (B 20 (o (e (e (g qcK (g nA kC)) qcM) (d qcN qcN)) (e (e (g qcO qcO) qcM) (d qcP qcP))) (A 10 qcU qcU))
abbrev qcW:=B 67 qcV qcV
abbrev tR:=c h3 h3
abbrev HD:=e (k nA (k nB zJ)) (c Fo tR)
abbrev kH:=d rc8 y3
lemma Wt:Aug 1 6 33 0 78 20 0:=matrix_leaf (by decide)
abbrev qcX:=h (c gH kH) (d Wt (d Wt Wt))
abbrev qcY:=c FV (u fF Oi)
abbrev qcZ:=h sT pDY
abbrev qc0:=d HD (c (e qcY qcY) (d qcZ qcZ))
abbrev qc1:=v (f (B 6 HD (n HD HD)) (d qcX qcX)) (q qc0 qc0)
lemma Wu:Aug 1 6 12 0 12 0 5:=matrix_leaf (by decide)
abbrev qc2:=d Wu Wu
abbrev Wv:=i qR qR
abbrev HF:=d Wv Wv
abbrev Ww:=f gG gG
abbrev HG:=i (f (d n6 qc2) HF) (i Ww Ww)
abbrev qc3:=s (f HF HF) (q HF (n Wv pxZ))
lemma qc4:Aug 1 6 33 0 99 0 3:=matrix_leaf (by decide)
abbrev tS:=e Fx (e Fx Fx)
abbrev Wx:=d qc4 tS
abbrev Aw:=c gG gG
abbrev qc5:=s hP (m hG Oc)
abbrev qc6:=k gG qc5
abbrev Wy:=k Aw qc6
abbrev qc7:=B 6 (e Wx Wx) (j Wy Wy)
abbrev qc8:=A 12 (A 6 (n HG HG) (q qc3 qc3)) (D 6 qc7 qc7)
lemma qc9:Aug 1 6 33 0 96 17 0:=matrix_leaf (by decide)
abbrev qdA:=f kG kG
abbrev Wz:=s xI KJ
abbrev qdB:=k (i xI xI) Wz
abbrev qdC:=n qc9 (k qdA qdB)
abbrev WA:=n qc9 qdC
lemma n9:Aug 1 5 33 0 60 21 0:=matrix_leaf (by decide)
lemma qdD:Aug 1 2 33 0 14 26 0:=matrix_leaf (by decide)
abbrev qdE:=A 6 (q WA WA) (D 6 (f n9 (d n9 (d n9 (d n9 (c u7 pBX))))) (n (m qdD (m qdD (l (c (c (h b2 fC) aO) s0) pD5))) (k Aw (k gG (s hP yH)))))
abbrev qdF:=k (c fP fP) Fw
lemma WB:Aug 1 5 33 0 55 22 0:=matrix_leaf (by decide)
abbrev qdG:=d WB WB
lemma WC:Aug 1 2 33 0 22 22 0:=matrix_leaf (by decide)
abbrev qdH:=e (f (m pBU qdF) (d qdG qdG)) (h WB (d (h WC (h WC (h WC (d rgB rgC)))) Wx))
lemma rlB:Aug 1 4 13 0 32 5 0:=matrix_leaf (by decide)
abbrev qdI:=c pwS hH
abbrev qdJ:=D 2 (d qG qG) (y rlB (t qdI qdI))
abbrev qdK:=f Mo Mo
abbrev qdL:=h rfU (c kB (f hH hH))
lemma oA:Aug 1 5 17 0 30 11 0:=matrix_leaf (by decide)
abbrev WD:=c hM mP
abbrev qdM:=d oA (d oA WD)
abbrev qdN:=f oA (d oA qdM)
lemma WE:Aug 1 10 17 0 60 11 0:=matrix_leaf (by decide)
abbrev WF:=d WE WE
abbrev qdO:=d n9 (d n9 n9)
abbrev qdP:=f qdO qdO
abbrev qdQ:=e qdP qdP
abbrev qdR:=d qdQ qdQ
lemma rlC:Aug 1 10 66 0 240 42 0:=matrix_leaf (by decide)
abbrev WG:=j pBK (y Q2 pBK)
abbrev Ax:=k p2F (k sW x5)
abbrev qdS:=k Ax Ax
lemma WH:Aug 1 10 33 0 120 21 0:=matrix_leaf (by decide)
abbrev qdT:=d WH WH
abbrev qdU:=d (x WH WG) (d qdT qdT)
abbrev qdV:=B 157 (B 134 qcW qcW) (C 79 (B 48 (A 15 qc1 qc1) (D 24 qc8 qc8)) (B 35 (C 20 (D 12 qdE qdE) (A 10 (x qdH qdH) (A 5 (B 1 (F 2 qdJ qdJ) (i (d (F 1 Oo (i (c Qf a0) T0)) (e qdK qdK)) (f qdL qdL))) (D 5 (f qdN qdN) (d (x WE (i (s OB PB) poV)) (d WF WF)))))) (C 35 (c qdR qdR) (D 10 (B 25 rlC (B 15 (A 5 WG WG) (E 12 (g (l puL Fs) (g nA c2)) (v qdS qdS)))) (A 5 qdU qdU)))))
lemma rlD:Aug 1 7 49 0 245 14 0:=matrix_leaf (by decide)
abbrev qdW:=c (c pW (f ppT ppT)) p7Z
lemma WI:Aug 1 3 24 0 48 0 1:=matrix_leaf (by decide)
lemma rlE:Aug 1 3 24 0 48 8 0:=matrix_leaf (by decide)
abbrev HH:=c hF puE
abbrev qdX:=h qdW (h qdW (c (d WI rlE) (c HH gH)))
abbrev qdY:=d rlD (d qdX qdX)
abbrev qdZ:=f qdY qdY
lemma qd0:Aug 1 9 49 0 252 21 0:=matrix_leaf (by decide)
abbrev Ay:=i hE pz5
abbrev WJ:=i e5 pz5
abbrev qd1:=d qd0 (d qd0 (c (c Ay Ay) (c Ay WJ)))
abbrev qd2:=f qd1 qd1
lemma rlF:Aug 1 4 49 0 56 35 0:=matrix_leaf (by decide)
abbrev Az:=c b8 b8
abbrev qd3:=H 1 Tt Tt
abbrev qd4:=E 7 rlF (A 5 (l Az (l b8 (H 1 q0 q0))) (k (l iZ qd3) p7G))
lemma qd5:Aug 1 4 24 0 24 0 3:=matrix_leaf (by decide)
abbrev qd6:=c i7 bV
abbrev WK:=H 0 pnW (H 0 rW rW)
abbrev WL:=h DN l8
abbrev qd7:=l WL WL
abbrev WM:=f Pn Pn
abbrev qd8:=B 21 (C 7 qd4 qd4) (E 14 (A 5 (D 2 (d qd5 qd5) (r qd6 qd6)) (k (D 2 Df puO) (f (k DF (p dU fF)) (d pnL pnL)))) (A 7 (A 4 (c WK (f Nl l8)) qd7) (A 4 (c WK (f Lf Lf)) (h pzS (c h6 WM)))))
lemma rlG:Aug 1 9 49 0 225 24 0:=matrix_leaf (by decide)
abbrev qd9:=d WI WI
lemma rlH:Aug 1 2 25 0 16 17 0:=matrix_leaf (by decide)
abbrev WN:=g qd9 (E 1 rlH (g bV rL))
abbrev qeA:=o WN (r WN WN)
abbrev qeB:=B 6 rlG (n qeA qeA)
abbrev qeC:=D 6 qeB qeB
abbrev qeD:=D 94 (d (e qdZ qdZ) (e qd2 qd2)) (B 24 (C 35 qd8 qd8) (C 12 qeC qeC))
lemma qeE:Aug 1 8 20 0 60 0 5:=matrix_leaf (by decide)
abbrev WO:=f cD cD
abbrev qeF:=g (d qeE (e WO WO)) (g (i Af Af) pO9)
abbrev WP:=c eT eT
abbrev qeG:=c WP n8
abbrev qeH:=f qeG qeG
abbrev WQ:=f nS Qq
lemma WR:Aug 1 4 21 0 63 0 1:=matrix_leaf (by decide)
abbrev qeI:=j (r qeF qeF) (j (e qeH qeH) (j (c (c WQ WQ) (d WR (d WR WR))) (f (k Aj (k aW LM)) (S 0 (c dI sQ) pU))))
lemma WS:Aug 1 5 16 0 25 11 0:=matrix_leaf (by decide)
abbrev qeJ:=d WS (d WS WS)
abbrev HI:=e qeJ qeJ
abbrev qeK:=i HI HI
abbrev WT:=d gE gE
abbrev WU:=h gE (f WT WT)
lemma qeL:Aug 1 6 16 0 66 5 0:=matrix_leaf (by decide)
abbrev qeM:=d Vc NW
abbrev WV:=k puS hX
abbrev qeN:=k aP m2
abbrev qeO:=k (c Da Da) (q pBD (n pBD qeN))
abbrev qeP:=B 12 (x qeI qeI) (F 12 (i (d qeK qeK) (i WU WU)) (C 12 (c (d HI HI) WU) (E 9 (n (c (d qeL qeL) gE) (k (c qeM qeM) (k gG (s hP (m hG pnW))))) (B 6 (k (c QO QO) WV) (q qeO qeO)))))
lemma rlI:Aug 1 2 41 0 38 22 0:=matrix_leaf (by decide)
abbrev qeQ:=D 2 (c Aj dX) (y rlI (l o0 (l aH (l dV ptT))))
abbrev qeR:=D 2 qeQ qeQ
abbrev AA:=i m9 m9
abbrev qeS:=f (c ptY jH) pzA
abbrev qeT:=C 10 (z qeR qeR) (A 5 (F 2 (s (d AA AA) (m (c nI nI) (f (m Bu jZ) po7))) (r qeS qeS)) (B 2 (j (e Hq Hq) (m Ca pqY)) Wn))
abbrev qeU:=B 18 qeT qeT
abbrev qeV:=d rZ gE
abbrev WW:=e (n reN pBG) qeV
abbrev WX:=d iT iT
abbrev qeW:=H 0 WX WX
abbrev WY:=h x6 (h x6 pvP)
abbrev qeX:=f WY WY
lemma WZ:Aug 1 3 13 0 27 4 0:=matrix_leaf (by decide)
abbrev qeY:=f WZ (d WZ WZ)
lemma rlJ:Aug 1 9 13 0 54 7 0:=matrix_leaf (by decide)
abbrev qeZ:=s (d (p (y i8 (F 1 iK iK)) (d LC LC)) (h wE (f qeY qeY))) (d (s nV Qg) (d rlJ Cy))
abbrev qe0:=F 10 (n (n (s (d pvQ pvQ) (j (d B7 B7) (j L6 NX))) WW) (e (k qeW (O 3 WX (q (h pmD vR) yH))) qeX)) (x qeZ qeZ)
abbrev W0:=f c5 c5
abbrev qe1:=h c5 W0
abbrev qe2:=f Uq Ak
abbrev qe3:=j (h Ca (e uZ uZ)) (j uZ pqY)
abbrev qe4:=F 6 (s (i qe1 qe1) (i (u wK (f sW sW)) (f qe2 qe2))) (n qe3 qe3)
lemma W1:Aug 1 5 25 0 20 21 0:=matrix_leaf (by decide)
abbrev W2:=c hM hM
abbrev qe5:=c W2 CX
abbrev W3:=D 5 (d W1 (d W1 qe5)) (x W1 (d (j (g Ee rL) (k cS (k b0 p4))) qe5))
abbrev qe6:=k Ay (s e5 (m dF x5))
abbrev qe7:=F 193 (D 94 qeD qeD) (H 149 (B 22 qeP qeP) (D 77 (B 36 qeU qeU) (F 39 (D 19 qe0 qe0) (B 21 (B 9 qe4 qe4) (C 11 (D 5 W3 W3) (D 6 W3 (n qe6 qe6)))))))
abbrev qe8:=A 762 (H 425 qdV qdV) (D 381 qe7 qe7)
lemma rwN:Aug 66 98 161 3224 0 0 0:=D 1612 qe8 qe8
abbrev qe9:=n qc4 Wy
abbrev qfA:=q qe9 qe9
abbrev qfB:=v qfA qfA
lemma rlK:Aug 1 3 33 0 48 17 0:=matrix_leaf (by decide)
abbrev W4:=c (q rlK (c sC b1)) (d FQ (c Ol e2))
abbrev HJ:=q W4 W4
lemma qfC:Aug 1 6 66 0 198 33 0:=matrix_leaf (by decide)
abbrev HK:=d qfC qfC
abbrev qfD:=d tS tS
abbrev qfE:=h tS (f qfD qfD)
lemma rlL:Aug 1 4 33 0 0 33 0:=matrix_leaf (by decide)
lemma rlM:Aug 1 4 33 0 0 0 4:=matrix_leaf (by decide)
lemma HL:Aug 1 2 33 1 32 0 0:=matrix_leaf (by decide)
abbrev qfF:=t HL HL
abbrev qfG:=z (d rlL rlM) (o qfF qfF)
lemma qfH:Aug 1 2 66 0 66 33 0:=matrix_leaf (by decide)
abbrev HN:=c (c pAX aP) e2
abbrev qfI:=c HN (d rgG rgH)
abbrev qfJ:=m qfH qfI
lemma qfK:Aug 1 5 66 0 165 33 0:=matrix_leaf (by decide)
abbrev qfL:=k yA (m BF zN)
abbrev qfM:=h sZ Fy
abbrev qfN:=e qfL qfM
lemma qfO:Aug 1 9 66 0 297 33 0:=matrix_leaf (by decide)
abbrev qfP:=h sZ (h sZ tS)
lemma rlN:Aug 1 9 33 0 54 27 0:=matrix_leaf (by decide)
abbrev qfQ:=k cN Fw
lemma rlO:Aug 1 3 33 0 39 20 0:=matrix_leaf (by decide)
abbrev qfR:=j (e (f HL sZ) tS) (e qfL (h sZ qfM))
abbrev qfS:=F 8 (C 9 (d qfP qfP) (B 9 rlN (j (q qfQ qfQ) (m rlO (k (f cN cN) (k (d VA Pn) x5)))))) (B 4 qfR qfR)
abbrev qfT:=F 51 (v (A 12 qfB qfB) (e (f HJ (d HK HK)) (c qfE qfE))) (B 34 (v (j (A 4 qfG qfG) (e qfJ (d qfK qfK))) (e (k qfN qfN) (d qfO qfO))) (F 17 qfS qfS))
abbrev qfU:=B 81 qfT qfT
lemma rlP:Aug 1 4 13 0 20 8 0:=matrix_leaf (by decide)
abbrev qfV:=o pzA (B 2 rlP (t rL rL))
abbrev qfW:=g (c tH tH) (c Rc Gi)
lemma rlQ:Aug 1 9 25 0 117 12 0:=matrix_leaf (by decide)
lemma qfX:Aug 1 9 12 0 72 0 3:=matrix_leaf (by decide)
abbrev qfY:=j (r qfW qfW) (n rlQ (k (d qfX qfX) (s NQ Qg)))
abbrev qfZ:=l pnP (l g2 (L 2 jL pm1))
lemma rlR:Aug 1 7 8 0 21 5 0:=matrix_leaf (by decide)
abbrev W5:=A 10 (F 5 (F 4 (e (c (O 1 (i hL hL) Sk) (f zL zL)) (c Eu Eu)) (F 2 qfV qfV)) qfY) (F 5 (r (o qfZ qfZ) (g (i Eu Eu) (i (O 1 (u c3 b6) prH) (d rlR q5)))) qfY)
abbrev qf0:=B 20 W5 W5
abbrev qf1:=p iK dD
abbrev qf2:=g (c jQ jQ) (g jQ qf1)
lemma qf3:Aug 1 7 66 0 273 27 0:=matrix_leaf (by decide)
abbrev qf4:=d qf3 qf3
lemma qf5:Aug 1 4 66 0 156 27 0:=matrix_leaf (by decide)
abbrev HO:=j (e (g qf2 qf2) qf4) (e (e (g (l nA Fs) (g nA zA)) (d qf5 qf5)) qf4)
abbrev W6:=B 20 HO W5
lemma qf6:Aug 1 3 66 0 123 25 0:=matrix_leaf (by decide)
lemma qf7:Aug 1 2 33 0 18 24 0:=matrix_leaf (by decide)
lemma rlS:Aug 1 2 33 0 33 17 0:=matrix_leaf (by decide)
lemma rlT:Aug 1 4 66 0 36 57 0:=matrix_leaf (by decide)
lemma W7:Aug 1 9 66 0 225 41 0:=matrix_leaf (by decide)
abbrev qf8:=e (j (t qf6 (c (t qf7 (f HL rlS)) (d rgI rgE))) (m qf6 (n rlT qfJ))) (d W7 (d W7 W7))
lemma rlU:Aug 1 4 17 0 24 11 0:=matrix_leaf (by decide)
abbrev qf9:=o (f pBC pBC) (B 2 rlU (t c1 c1))
abbrev qgA:=o qf9 qf9
abbrev qgB:=g CY CY
abbrev W8:=c qgB mE
lemma rlV:Aug 1 5 34 0 60 22 0:=matrix_leaf (by decide)
abbrev qgC:=g c1 c1
abbrev qgD:=h QV (h QV (c (O 0 b6 aM) hE))
abbrev qgE:=C 9 (A 4 qgA qgA) (e (w (l W8 W8) (x rlV (m qgC pBB))) (c qgD qgD))
lemma rlW:Aug 1 4 33 0 40 23 0:=matrix_leaf (by decide)
abbrev tT:=g j2 c1
abbrev W9:=t tT tT
abbrev qgF:=B 2 rlW W9
abbrev Xa:=D 2 qgF qgF
lemma AB:Aug 1 5 33 0 50 23 0:=matrix_leaf (by decide)
abbrev qgG:=m (g UM e8) QT
abbrev qgH:=c u7 (c dK iC)
abbrev qgI:=f (x AB qgG) (d AB qgH)
abbrev qgJ:=C 9 (D 4 Xa Xa) (D 5 Xa qgI)
abbrev qgK:=F 17 qgJ qgJ
abbrev qgL:=g (h nH Of) (c pv7 vV)
lemma qgM:Aug 1 7 33 0 161 10 0:=matrix_leaf (by decide)
abbrev Xb:=e (r qgL qgL) (d qgM qgM)
abbrev Xc:=B 2 Xb Xb
abbrev Xd:=d AB (d AB AB)
abbrev qgN:=f Xd Xd
abbrev qgO:=D 9 (B 4 Xc Xc) (x Xc (w qgN (D 5 Xd (d qgG qgH))))
abbrev qgP:=F 17 qgO qgO
lemma qgQ:Aug 1 2 66 1 65 0 0:=matrix_leaf (by decide)
abbrev qgR:=y qfH (t qgQ qgQ)
abbrev AC:=C 13 (v HJ HJ) (C 7 HJ (E 4 W4 (D 2 qgR qgR)))
lemma tU:Aug 1 25 66 0 825 33 0:=matrix_leaf (by decide)
abbrev qgS:=B 25 tU AC
abbrev qgT:=B 25 AC qgS
abbrev qgU:=C 50 qgT qgT
lemma qgV:Aug 1 12 33 0 228 14 0:=matrix_leaf (by decide)
lemma qgW:Aug 1 5 33 0 95 14 0:=matrix_leaf (by decide)
lemma qgX:Aug 1 25 33 0 475 14 0:=matrix_leaf (by decide)
abbrev qgY:=i (C 7 (d qgV qgV) (r (k (c pr5 QO) WV) (e (g Of c1) (d qgW qgW)))) (d qgX qgX)
lemma qgZ:Aug 1 12 33 0 252 12 0:=matrix_leaf (by decide)
abbrev qg0:=d qgZ qgZ
lemma qg1:Aug 1 6 33 0 126 12 0:=matrix_leaf (by decide)
lemma AD:Aug 1 2 33 0 24 21 0:=matrix_leaf (by decide)
abbrev qg2:=m AD pA9
abbrev qg3:=h AD pA8
lemma qg4:Aug 1 12 33 0 276 10 0:=matrix_leaf (by decide)
lemma rlX:Aug 1 12 16 0 96 8 0:=matrix_leaf (by decide)
lemma rlY:Aug 1 12 16 0 96 0 6:=matrix_leaf (by decide)
abbrev qg5:=d rlX rlY
abbrev qg6:=i yG yG
abbrev qg7:=B 11 (B 7 qgY qgY) (x (s (j qg0 (j (d qg1 qg1) qg2)) (j qg0 (j (h AD (h AD (h AD qg3))) qg2))) (F 2 (j (d qg4 qg4) (e (o tT (r tT tT)) (c (c sK sK) (c (W 0 pmH pmH) ptR)))) (o (c qg5 (i qg6 FF)) Xb)))
abbrev qg8:=F 25 qg7 qg7
lemma Xe:Aug 1 6 16 0 72 4 0:=matrix_leaf (by decide)
abbrev qg9:=e (e (l El Q9) (c xT Fq)) (c (d Xe Xe) (c p8K cZ))
abbrev Xf:=i hF hF
abbrev Xg:=i Xf Xf
abbrev qhA:=u fG cM
abbrev qhB:=F 1 ptJ qhA
abbrev qhC:=g (c Xg Xg) (g Xg qhB)
abbrev qhD:=g (g El c2) (g xT c2)
abbrev qhE:=g j2 zB
abbrev qhF:=r qhE qhE
abbrev HQ:=C 9 (k qg9 qg9) (C 7 (g qhC qhC) (z qhD (l qhF qhF)))
lemma Xh:Aug 1 2 33 0 16 25 0:=matrix_leaf (by decide)
lemma qhG:Aug 1 6 33 0 150 8 0:=matrix_leaf (by decide)
abbrev qhH:=d qhG qhG
abbrev Xi:=g j2 e8
lemma qhI:Aug 1 4 33 0 96 9 0:=matrix_leaf (by decide)
abbrev qhJ:=e Xi (d qhI qhI)
lemma qhK:Aug 1 6 33 0 144 9 0:=matrix_leaf (by decide)
abbrev qhL:=h eY aP
abbrev qhM:=C 10 HQ (A 5 (o (e (m Xh (m Xh (l pD4 (r zB zB)))) qhH) (o qhH (y Xh (y (c j2 Ft) (t Xi Xi))))) (j (r qhJ qhJ) (j (d qhK qhK) (m qf7 (j RA (l (c qhL s0) (r e8 e8)))))))
abbrev qhN:=B 25 tU (B 25 tU (B 25 tU (B 25 tU qgS)))
abbrev qhO:=B 25 tU qhN
abbrev qhP:=B 75 qhN (B 50 AC (B 25 AC AC))
lemma rlZ:Aug 1 50 66 0 1650 33 0:=matrix_leaf (by decide)
lemma rl0:Aug 1 3 66 0 51 49 0:=matrix_leaf (by decide)
abbrev qhQ:=n rl0 qhD
abbrev qhR:=q qhQ qhQ
lemma rl1:Aug 1 4 66 0 132 33 0:=matrix_leaf (by decide)
lemma rl2:Aug 1 2 66 0 18 57 0:=matrix_leaf (by decide)
lemma Xj:Aug 1 9 66 0 441 17 0:=matrix_leaf (by decide)
abbrev qhS:=j (v qhR qhR) (e (n rl1 (m rl2 (g (l cN Q9) (g cN c2)))) (d Xj (d Xj Xj)))
lemma qhT:Aug 1 5 33 0 90 15 0:=matrix_leaf (by decide)
abbrev qhU:=c (t j5 (B 1 j5 pCA)) d6
lemma qhV:Aug 1 6 33 0 54 24 0:=matrix_leaf (by decide)
lemma HR:Aug 1 3 17 0 30 7 0:=matrix_leaf (by decide)
lemma rl3:Aug 1 3 17 0 6 15 0:=matrix_leaf (by decide)
abbrev qhW:=n rl3 (k aP zJ)
abbrev qhX:=m HR qhW
abbrev qhY:=k (d Op (c QJ QJ)) (m (d HR HR) qhX)
lemma rl4:Aug 1 3 33 0 21 26 0:=matrix_leaf (by decide)
lemma rl5:Aug 1 3 33 0 30 23 0:=matrix_leaf (by decide)
abbrev qhZ:=e (n rl4 pDZ) (d rl5 qg3)
abbrev qh0:=p m9 zZ
abbrev qh1:=c qh0 qh0
abbrev Xk:=d qh1 qh1
abbrev qh2:=c pX cS
abbrev qh3:=f qh2 qh2
abbrev qh4:=m fQ (m fQ (c iU b6))
abbrev qh5:=m fQ qh4
abbrev HS:=e y7 y7
abbrev HT:=i HS HS
abbrev qh6:=j (e qh3 qh3) (c (i qh5 (e gB gB)) HT)
abbrev qh7:=c g9 aJ
lemma qh8:Aug 1 6 24 0 24 0 5:=matrix_leaf (by decide)
abbrev qh9:=c qR qR
abbrev qiA:=c qh9 qh9
abbrev qiB:=i pl0 ptN
abbrev AE:=f y7 y7
abbrev qiC:=i (f qiB AE) (d F6 F6)
abbrev qiD:=F 9 (s HG HG) (v (f (d (j (c nG g5) (g (r qh7 qh7) (c Ds eB))) (d qh8 qh8)) (d qiA qiA)) (k qiC qiC))
abbrev Xl:=c GG GG
abbrev qiE:=c Xl (h x6 WY)
abbrev qiF:=k (f Aw Aw) (k Ww (f Wz HS))
abbrev qiG:=c gH (c NA cU)
abbrev qiH:=q (e qiG qiG) qdC
abbrev qiI:=j qiH qiH
abbrev Xm:=v qiI qiI
lemma kI:Aug 1 3 33 0 54 15 0:=matrix_leaf (by decide)
abbrev qiJ:=m kI (k kG qhW)
lemma AF:Aug 1 3 18 0 18 12 0:=matrix_leaf (by decide)
abbrev Xn:=d AF gK
abbrev qiK:=c (f nM gH) Xn
abbrev Xo:=e qiK qiK
abbrev qiL:=p bZ En
abbrev Xp:=f qiL qiL
abbrev qiM:=k (c Xp Xp) (k Xp (G 3 oP u5))
abbrev qiN:=m kI (m kI qiM)
abbrev Xq:=j qiN qiN
lemma rl6:Aug 1 2 33 0 9 29 0:=matrix_leaf (by decide)
abbrev qiO:=t rl6 (g Og zC)
abbrev qiP:=e (t kI qiO) (f kI (d kI kI))
lemma Xr:Aug 1 6 33 0 90 18 0:=matrix_leaf (by decide)
lemma Xs:Aug 1 8 33 0 120 18 0:=matrix_leaf (by decide)
abbrev qiQ:=A 15 (F 6 (v (e (m kI qiJ) Xo) Xq) (z (r qiP qiP) (z (d Xr (d Xr Xr)) (m qiO qiM)))) (s (v Xq Xq) (e (e qiJ (d Xs (d Xs Xs))) (e Xo Xo)))
abbrev Xt:=c hI hI
lemma rl7:Aug 1 6 11 0 0 11 0:=matrix_leaf (by decide)
lemma rl8:Aug 1 6 11 0 0 0 6:=matrix_leaf (by decide)
abbrev Xu:=d rl7 rl8
abbrev qiR:=c gM gM
abbrev qiS:=c qiR qiR
abbrev qiT:=d (e (l ptS (g pwV pwV)) (c (c hS aV) Xt)) (c (c Xu (p iT DQ)) qiS)
lemma rl9:Aug 1 3 23 0 15 18 0:=matrix_leaf (by decide)
abbrev qiU:=e (t rl9 (g (c (Z 5 0 0 (V (U (O 0 E5 aC))) (U hL)) QA) (c (S 0 (f pzB aD) hL) QA))) (f yQ yQ)
abbrev qiV:=g puO (c Nn eU)
abbrev Xv:=c pBF L9
abbrev AG:=c bV c7
lemma rmA:Aug 1 4 24 0 24 18 0:=matrix_leaf (by decide)
abbrev qiW:=h (f AG AG) (d rmA (c Hp Hp))
abbrev qiX:=f (h qiV (c (c QK QK) (c QK yM))) qiW
abbrev qiY:=k qiX qiX
abbrev qiZ:=c Pl Pl
abbrev Xw:=e (l (g yQ Pk) (g Pk Pk)) (c (c (c xL dR) Pl) qiZ)
abbrev Xx:=n Xw Xw
abbrev Xy:=c hO hO
abbrev qi0:=c Di hO
lemma rmB:Aug 1 6 24 0 36 18 0:=matrix_leaf (by decide)
abbrev qi1:=c puW puW
abbrev qi2:=d rmB (c qi1 qi1)
lemma rmC:Aug 1 6 66 0 171 38 0:=matrix_leaf (by decide)
abbrev HU:=T 1 cT KS
abbrev Xz:=T 1 h5 HU
abbrev XA:=g (c z4 z4) Xz
abbrev XB:=y XA (t XA XA)
abbrev qi3:=n XB XB
lemma rmD:Aug 1 2 4 0 3 1 1:=matrix_leaf (by decide)
lemma rmE:Aug 1 4 66 0 128 34 0:=matrix_leaf (by decide)
abbrev qi4:=c (c pBV vK) (d Nm Nm)
abbrev qi5:=E 4 (g qcK (g xT (g aP (c (E 1 rmD aZ) aQ)))) (B 4 rmE (l qi4 qi4))
abbrev qi6:=D 6 XB qi3
abbrev XC:=C 9 qi6 qi6
abbrev XD:=g (c Fv Fv) pB0
abbrev XE:=y XD (t XD XD)
abbrev XF:=j (k (e (k puL qeN) (c xT e2)) pA9) XE
abbrev XG:=g (f reE pyD) Xz
abbrev qi7:=o XG (r XG XG)
abbrev qi8:=j qi7 qi7
abbrev qi9:=v qi8 qi8
abbrev qjA:=C 12 qi9 qi9
abbrev qjB:=u i3 (i hB hB)
lemma rmF:Aug 1 2 17 0 8 13 0:=matrix_leaf (by decide)
lemma XH:Aug 1 6 16 0 30 11 0:=matrix_leaf (by decide)
abbrev qjC:=k GG qh5
abbrev qjD:=k (d XH (c n3 n3)) qjC
lemma rmG:Aug 1 12 33 0 144 21 0:=matrix_leaf (by decide)
abbrev qjE:=p (e rU rU) m3
abbrev XI:=e gK gK
abbrev qjF:=c pw0 (f fQ (p bZ Cm))
abbrev qjG:=f rF (f D9 dP)
abbrev qjH:=e qjD (c (e qjF qjF) (e qjG qjG))
lemma rmH:Aug 1 12 17 0 60 12 0:=matrix_leaf (by decide)
lemma qjI:Aug 1 6 9 0 30 4 0:=matrix_leaf (by decide)
abbrev XJ:=d qjI qjI
abbrev qjJ:=k (e Xl Xl) (n rmH (s Sm (i pBJ XJ)))
abbrev qjK:=j qjJ qjJ
abbrev HV:=A 12 (F 6 (e (j (l (g qjB qjB) (h (D 2 rmF (g e3 e4)) pvP)) qjD) (d rmG (c (e qjE qjE) (e XI XI)))) (j qjH qjH)) (F 6 qjK qjK)
abbrev qjL:=B 25 HV HV
abbrev qjM:=C 50 qjL qjL
abbrev qjN:=C 25 HV HV
lemma qjO:Aug 1 4 33 0 80 13 0:=matrix_leaf (by decide)
abbrev qjP:=f tF tF
abbrev qjQ:=c qjP sA
abbrev qjR:=u dC dO
lemma rmI:Aug 1 4 16 0 40 6 0:=matrix_leaf (by decide)
abbrev qjS:=h eY eZ
lemma rmJ:Aug 1 4 17 0 40 7 0:=matrix_leaf (by decide)
lemma qjT:Aug 1 12 33 0 156 20 0:=matrix_leaf (by decide)
abbrev qjU:=d qjT qjT
lemma rmK:Aug 1 24 33 0 264 22 0:=matrix_leaf (by decide)
lemma rmL:Aug 1 16 24 0 144 0 10:=matrix_leaf (by decide)
abbrev qjV:=i Uf Uf
abbrev qjW:=c mQ mQ
lemma rmM:Aug 1 5 24 0 48 0 3:=matrix_leaf (by decide)
abbrev iF:=h i0 d6
abbrev AH:=h i0 Ek
abbrev qjX:=i iF AH
abbrev qjY:=s (e (z (h qjO (c (f qjQ qjQ) (c (f qjR qjR) pBI))) (E 4 qjO (l (y rmI (l (f sA sA) (B 1 qjS qjS))) (y rmJ (t pA5 pA5))))) (d qjU qjU)) (n rmK (s (d rmL (i qjV qjV)) (e (m qjW (n rmM (c (j bV i2) dY))) (c qjX qjX))))
abbrev qjZ:=e (j Fy HN) (e Fy Fy)
abbrev qj0:=j qjZ qjZ
lemma rmN:Aug 1 6 33 0 0 33 0:=matrix_leaf (by decide)
lemma rmO:Aug 1 6 33 0 0 0 6:=matrix_leaf (by decide)
lemma qj1:Aug 1 3 66 0 99 33 0:=matrix_leaf (by decide)
lemma qj2:Aug 1 48 66 0 912 47 0:=matrix_leaf (by decide)
abbrev XK:=f f9 f9
abbrev qj3:=e XK XK
abbrev qj4:=c bP TS
abbrev qj5:=p sV bR
abbrev qj6:=j (g (i qj3 qj3) (F 1 (e qj4 qj4) (i qj5 (i TS aK)))) (e (j pA4 pD0) (e pAV pAV))
abbrev qj7:=b 0 c3 rW
abbrev qj8:=u qj7 (a 0 vU lK)
abbrev qj9:=c VW VW
abbrev qkA:=g qj9 (c Uz jA)
abbrev qkB:=B 1 qkA qkA
abbrev qkC:=n (c (d XH XH) gE) (k Aw qjC)
abbrev qkD:=B 11 (B 4 qj6 qj6) (v (E 4 (g (c qj8 qj8) (c pWE iF)) (D 2 qkB qkB)) (j qkC qkC))
abbrev qkE:=q Ax Ax
abbrev qkF:=m FQ Ax
abbrev qkG:=q qkF qkF
abbrev qkH:=B 12 (v qkE qkE) (v qkG qkG)
abbrev qkI:=C 24 qkH qkH
abbrev qkJ:=d (e qdF (c cN Et)) (c (d Op Op) (c (d pBY pBY) cZ))
abbrev qkK:=j qkJ qkJ
abbrev qkL:=v qkK qkK
abbrev HW:=m RA pD6
abbrev qkM:=j HW HW
lemma XL:Aug 1 2 66 0 30 51 0:=matrix_leaf (by decide)
lemma qkN:Aug 1 24 66 0 552 43 0:=matrix_leaf (by decide)
abbrev HX:=c P1 bV
abbrev XM:=t HX HX
lemma rmP:Aug 1 3 24 0 24 16 0:=matrix_leaf (by decide)
lemma rmQ:Aug 1 3 24 0 24 0 2:=matrix_leaf (by decide)
abbrev qkO:=d rmP rmQ
abbrev qkP:=f XM (f qkO qkO)
abbrev HY:=D 2 qkP qkP
abbrev qkQ:=z HY HY
abbrev qkR:=g HX HX
abbrev qkS:=g (g Dw Dw) (c NT bU)
abbrev XN:=i zG zG
abbrev qkT:=c XN XN
abbrev qkU:=C 17 (A 8 qkQ qkQ) (C 9 (A 4 HY HY) (d (w (l XM XM) (m qkR qkS)) (c qkT qkT)))
abbrev XO:=B 345 (B 85 qjN (B 35 qjN (F 21 (F 7 qjY qjY) (d (C 9 (A 6 qj0 qj0) (j (v HK (A 6 (d rmN rmO) (j HN HN))) (e (e qfI (d qj1 qj1)) HK))) (d qj2 qj2))))) (B 245 qjM (F 111 (C 96 (A 19 qkD qkD) (A 48 qkI qkI)) (B 66 (C 21 (A 12 qkL qkL) (d (C 9 (A 6 qkM qkM) (j (k HW HW) (m XL (m XL (m XL (g (g (c j1 aB) c2) (g cN QI))))))) (d qkN qkN))) (F 33 qkU qkU))))
abbrev rmR:=B 480 (B 255 (C 110 (B 45 (A 30 (F 9 (C 12 (B 6 (j (d qhT qhT) (k pWQ WV)) (j (t (D 2 (c pu0 (c po3 cB)) pBU) (g (c pAH pAH) qhU)) (n qhV (n qhV (m (c pW2 h2) (l (c Po qY) (r x9 x9))))))) (B 6 (j qhY qhY) (j qhZ qhZ))) (F 6 (e (f (g (h (g qX qX) (f Df Df)) (c (h qX w9) QX)) Xk) (f Xk Xk)) (n qh6 qh6))) (F 15 qiD qiD)) (A 24 (F 12 (v (h WA (d qiE qiE)) (j qiF qiF)) Xm) (F 12 Xm Xm))) (B 50 (B 30 qiQ qiQ) (C 27 (A 12 (w (q qiT qiT) (k (B 1 qiU qiU) (f (h qiV (c (f Dd (c Cl Cl)) (S 0 pAC (f qL (c oV oV))))) (h (c wI wX) (c Xv Xv))))) (v qiY qiY)) (C 15 (D 6 Xx Xx) (D 9 Xx (B 6 Xw (k (k (c (p uQ hO) Xy) (c (c px1 hO) Xy)) (c (c qi0 Xy) qi2)))))))) (B 100 (F 81 (C 36 (C 18 (E 14 (B 6 rmC qi3) (D 7 qi5 qi5)) XC) (C 18 XC XC)) (B 48 (C 15 (C 9 XF XF) (v XF (j XE XE))) (B 24 qjA qjA))) qjM)) XO
lemma rwO:Aug 66 99 162 3257 0 0 0:=F 1910 (H 675 (B 348 (B 162 qfU qfU) (F 178 (D 95 (B 35 qf0 (B 30 HO (B 25 HO W6))) (B 50 (B 40 HO qf0) (B 25 W6 W6))) (B 68 (B 68 (B 34 (z qf8 qf8) (F 17 qgE qgE)) (F 34 qgK qgK)) (F 34 qgP qgP)))) (H 350 (B 175 (B 50 qgU qg8) (B 50 (B 100 qhM qgU) (C 25 qhO qhO))) (B 150 (C 100 qhP qhP) (B 100 qg8 (B 75 (B 25 rlZ qhM) (C 30 (B 30 HQ (B 15 HQ HQ)) (B 15 qhS qhS))))))) (H 960 rmR (B 480 XO XO))
lemma qkV:Aug 1 5 12 0 45 3 0:=matrix_leaf (by decide)
abbrev qkW:=i Sm (e pm3 (d qkV qkV))
abbrev qkX:=d yK yK
abbrev qkY:=b 0 gS aY
abbrev qkZ:=h NS (c qkY qkY)
abbrev qk0:=f qkZ qkZ
abbrev qk1:=e qk0 qk0
abbrev XP:=n i4 zJ
abbrev qk2:=q i4 XP
abbrev XQ:=m i4 qk2
abbrev qk3:=f QD QD
abbrev qk4:=B 6 (c qg5 qkW) (k (i (e (c vF qV) (f qkX qkX)) qk1) (s qk1 (i (m i4 XQ) qk3)))
abbrev qk5:=i (h e3 (c aO aO)) UG
abbrev qk6:=i tH tH
abbrev qk7:=H 0 VP VP
abbrev XR:=d rZ WT
abbrev qk8:=c (d Xe (c qk7 qk7)) XR
abbrev qk9:=F 11 (v qk4 qk4) (e (A 6 (n (F 1 qk5 qk5) (e (h UD pZ4) (c qk6 qk6))) (B 6 qkW (s (i pTN gG) (j (d B7 wX) (m yK (c wK n0)))))) (e qk8 qk8))
abbrev qlA:=B 23 qk9 qk9
abbrev qlB:=B 46 qlA qlA
abbrev qlC:=D 92 qlB qlB
abbrev qlD:=d De Dd
abbrev qlE:=j qlD n6
abbrev XS:=c cP cP
abbrev AI:=e XS XS
abbrev qlF:=u eM (i Oi Oi)
abbrev qlG:=d (d qlE AI) (i qlF qlF)
abbrev qlH:=d gM gM
abbrev qlI:=f kD kD
abbrev qlJ:=f (d (i (e d2 BM) cR) y5) qlI
abbrev qlK:=c K9 d8
abbrev qlL:=f qlK qlK
abbrev XT:=m e1 QE
lemma iG:Aug 1 5 9 0 10 7 0:=matrix_leaf (by decide)
abbrev kJ:=d iG s2
lemma XU:Aug 1 7 17 0 42 11 0:=matrix_leaf (by decide)
abbrev XV:=d XU (d XU XU)
abbrev qlM:=d (s (e qlL qlL) (i XT kJ)) (e (c ptO fN) XV)
abbrev qlN:=q qlM qlM
abbrev qlO:=F 12 (F 5 (H 3 qlG qlG) (D 2 (m (c (O 0 eC (f eC kB)) (d Db gG)) (c (q yG (H 0 pAW Al)) (H 0 qlH qlH))) (F 1 qlJ qlJ))) (F 6 qlN qlN)
abbrev qlP:=B 23 qlO qlO
abbrev qlQ:=p Bw cP
abbrev XW:=f dM dM
abbrev XX:=O 0 dM (e XW XW)
abbrev HZ:=d (h cV plO) (h mC (h mC Ac))
lemma rmS:Aug 1 2 20 0 12 14 0:=matrix_leaf (by decide)
abbrev tV:=c c5 c5
abbrev H0:=e vP vP
abbrev qlR:=l qT Qz
abbrev qlS:=c AA AA
abbrev XY:=i Ar Ar
abbrev qlT:=q (f (d Dd (c n0 n0)) (d pnJ pnJ)) (d (e ptZ Ec) (f Xv (f poQ lJ)))
lemma rmT:Aug 1 3 20 0 27 11 0:=matrix_leaf (by decide)
abbrev qlU:=j (d qeE (e H0 H0)) (h (q rmT (c MC aA)) (e tG tG))
abbrev qlV:=n qlU qlU
lemma H1:Aug 1 5 9 0 5 8 0:=matrix_leaf (by decide)
abbrev XZ:=H 0 pqR pqR
abbrev qlW:=c (H 0 m9 pxB) XZ
abbrev qlX:=f (k qeW (f (h m2 lY) (d H1 (d H1 H1)))) qlW
lemma rmU:Aug 1 9 12 0 63 5 0:=matrix_leaf (by decide)
lemma rmV:Aug 1 2 9 1 5 3 0:=matrix_leaf (by decide)
abbrev tW:=h gZ h0
abbrev H2:=d nN tW
abbrev qlY:=d PA PA
abbrev qlZ:=p eC qR
abbrev ql0:=u bT (i kB kB)
abbrev ql1:=H 2 (d (d (j c7 (j c7 n6)) (i qlZ qlZ)) (i ql0 ql0)) (H 1 HZ HZ)
abbrev ql2:=q Ho Ho
lemma ql3:Aug 1 6 17 0 54 8 0:=matrix_leaf (by decide)
abbrev X0:=f gB gB
abbrev X1:=n ql3 (n ql3 (c (n Ed pxV) X0))
lemma ql4:Aug 1 3 17 0 27 8 0:=matrix_leaf (by decide)
abbrev X2:=c xV gB
abbrev ql5:=h ql4 (h ql4 X2)
abbrev ql6:=f X1 (f ql5 ql5)
abbrev ql7:=q ql6 ql6
abbrev ql8:=H 6 ql7 ql7
abbrev ql9:=i tE tE
lemma qmA:Aug 1 3 9 1 16 0 0:=matrix_leaf (by decide)
abbrev qmB:=h qmA (p NN (d hG d8))
abbrev qmC:=l (c ql9 ql9) (l (i nI nI) (E 1 qmA qmB))
abbrev qmD:=D 2 qmC qmC
lemma H3:Aug 1 10 33 0 100 23 0:=matrix_leaf (by decide)
abbrev qmE:=d (x H3 (j W9 (y tT W9))) (d H3 (d H3 H3))
abbrev qmF:=D 10 (x (z qmD qmD) (e qgI qgN)) (D 5 qmE qmE)
abbrev qmG:=D 23 qmF qmF
abbrev qmH:=H 46 qmG qmG
abbrev rmW:=F 368 (F 184 qlC qlC) (D 184 (A 92 (H 46 qlP qlP) (H 46 (H 24 (H 12 (x (F 2 p80 (D 2 p8Z (d (g Hn Hn) qdA))) (F 2 (d (F 1 (F 1 qlQ qlQ) (i (h fS p2) Md)) (i (d pAA (d pAA y5)) XX)) (F 1 HZ HZ))) (D 6 (q (d (e (m rmS GB) (c pzZ pzZ)) (e (f tV tV) (f tV H0))) (f (d (o (c cV aH) qlR) qlS) (c XY XY))) (s qlT qlT))) (H 12 (B 6 qlV qlV) (H 6 (q qlX qlX) (H 3 (d (d (e (j jC NX) XS) (i Dg (i mI mI))) (i (h iY kA) pVJ)) (f (n (i eG ps8) (n rmU (i (e (y rmV pBT) pmK) nV))) (O 0 H2 (f qlY qlY))))))) (H 24 (H 12 (H 5 ql1 ql1) (H 6 ql2 ql2)) (H 12 ql8 ql8)))) (A 92 qmH qmH))
lemma X3:Aug 1 10 34 0 120 22 0:=matrix_leaf (by decide)
abbrev qmI:=t zF zF
abbrev qmJ:=j qmI (y zF qmI)
abbrev X4:=d oA oA
abbrev qmK:=d oA X4
abbrev H4:=e qmK qmK
lemma rmX:Aug 1 2 34 0 24 22 0:=matrix_leaf (by decide)
lemma qmL:Aug 1 3 34 0 66 12 0:=matrix_leaf (by decide)
abbrev X5:=g h5 pBZ
abbrev X6:=y X5 (t X5 X5)
abbrev qmM:=O 3 cE (m cE (m cE (L 3 aD iU)))
abbrev qmN:=n (g (e eZ eZ) qhB) (c qmM N7)
abbrev qmO:=D 4 qmN qmN
lemma qmP:Aug 1 10 18 0 90 9 0:=matrix_leaf (by decide)
abbrev qmQ:=d g6 (d e6 e6)
abbrev X7:=e (A 8 qmO qmO) (c (d (i pQY Ux) (i (h mC (f mC qN)) pQ1)) (d qmP (i qmQ qmQ)))
lemma qmR:Aug 1 6 17 0 48 9 0:=matrix_leaf (by decide)
abbrev qmS:=n qmR (n qmR qdB)
lemma X8:Aug 1 5 17 0 45 8 0:=matrix_leaf (by decide)
abbrev qmT:=d X8 (d X8 X8)
abbrev qmU:=e dI cJ
abbrev X9:=e dI qmU
abbrev qmV:=F 5 (f qmS (f qmT qmT)) (d (s (r poJ poJ) (e B0 gX)) (p cJ (i dI X9)))
lemma AJ:Aug 1 6 17 0 42 10 0:=matrix_leaf (by decide)
abbrev qmW:=x (e (n AJ (k (d xW xW) (d xN psM))) (d rZ (d rZ qeV))) (e (f pEQ FU) (f FU FU))
abbrev qmX:=c WF (i p9S e6)
abbrev qmY:=x qmX (d (e (m (g zC zC) (g (c r6 f5) y9)) (c WD WD)) qmX)
abbrev H5:=d (p Nn Ch) iE
abbrev qmZ:=t H5 H5
lemma H6:Aug 1 10 12 0 30 9 0:=matrix_leaf (by decide)
abbrev qm0:=H 5 (H 2 qmZ qmZ) (n (F 1 H5 H5) (n H6 (n H6 (e (h i2 GR) (c rP rP)))))
abbrev Ya:=d QU (d QU QU)
lemma Yb:Aug 1 6 17 0 66 6 0:=matrix_leaf (by decide)
lemma rmY:Aug 1 3 17 1 32 0 0:=matrix_leaf (by decide)
abbrev qm1:=d rmY FG
abbrev qm2:=D 2 (d (e (m HR qhX) Ya) (i (h cQ (h cQ gX)) (d g6 KZ))) (h (B 2 Yb (r qm1 qm1)) (d XV XV))
lemma Yc:Aug 1 5 17 0 50 7 0:=matrix_leaf (by decide)
abbrev qm3:=d Yc (d Yc Yc)
abbrev qm4:=d (i (F 5 (e cJ cJ) (w cJ (c (x dA o3) o6))) (e Ya Ya)) (i (p Ep (u aA (i Ep Ep))) (e qm3 qm3))
abbrev qm5:=c pxD pxD
abbrev Yd:=e p0 (c qm5 qm5)
abbrev Ye:=B 2 Yd (B 1 Yd Yd)
abbrev qm6:=H 0 (O 0 nF Ug) (H 0 k7 k7)
abbrev H7:=H 1 qm6 qm6
abbrev qm7:=f qmS qeX
abbrev qm8:=F 6 (z Ye (l H7 H7)) (s qm7 qm7)
abbrev qm9:=i Cj Oj
abbrev H8:=e aF eS
abbrev Yf:=H 2 H7 H7
abbrev qnA:=H 4 (B 1 (B 2 AI (F 1 qm9 qm9)) (d (e (c Nn eB) (u aG H8)) AI)) Yf
abbrev qnB:=i r7 r7
abbrev qnC:=g (h nH qj9) (g qnB (i PH pqB))
abbrev qnD:=h j5 pBE
abbrev qnE:=c (h j5 qnD) e5
abbrev Yg:=d Gh pm2
abbrev H9:=c Yg F6
lemma qnF:Aug 1 3 34 0 75 9 0:=matrix_leaf (by decide)
abbrev qnG:=e pAU (d qnF qnF)
abbrev qnH:=c Yg j6
lemma rmZ:Aug 1 6 34 0 54 25 0:=matrix_leaf (by decide)
abbrev qnI:=e Fw Fq
abbrev qnJ:=C 10 (h (B 1 qnC qnC) (c (f qnE qnE) (d H9 H9))) (E 6 (B 2 qnG qnG) (B 6 (c qnH qnH) (B 6 rmZ (k qnI qnI))))
abbrev qnK:=H 98 (H 60 (D 32 (B 16 (C 10 (d (x X3 qmJ) (c H4 H4)) (E 6 (n (e (E 1 rmX zF) (d qmL qmL)) X6) (q X6 (d X6 (c (c N0 rO) pz4))))) X7) (B 16 X7 X7)) (D 28 (F 16 (B 8 qmV qmV) (H 8 qmW qmW)) (D 18 (D 5 qmY qmY) (A 9 qm0 qm0)))) (H 52 (D 26 (F 10 (H 5 qm2 qm2) (x qm4 qm4)) (B 13 qm8 qm8)) (D 24 (F 14 (H 7 qnA qnA) (D 8 (q Ye Ye) (F 4 Yf Yf))) (B 12 qnJ qnJ)))
abbrev Yh:=i w7 w7
abbrev qnL:=l (c Yh Yh) (l Yh (F 2 w7 (r mU mU)))
abbrev Yi:=B 2 qnL qnL
lemma Yj:Aug 1 5 48 0 115 25 0:=matrix_leaf (by decide)
abbrev AK:=c dY dY
abbrev qnM:=C 9 (D 4 Yi Yi) (D 5 Yi (D 5 (d Yj (d Yj Yj)) (c (c (G 5 pqH pVA) pw4) (d AK AK))))
abbrev qnN:=C 17 qnM qnM
lemma Ia:Aug 1 6 34 0 120 14 0:=matrix_leaf (by decide)
lemma qnO:Aug 1 3 34 0 84 6 0:=matrix_leaf (by decide)
lemma rm0:Aug 1 4 34 0 34 0 3:=matrix_leaf (by decide)
abbrev qnP:=h nE (d rm0 (e sU sU))
abbrev qnQ:=c (O 0 jT (a 0 xU (d xU xU))) (e gC gC)
abbrev qnR:=D 2 (q Ia (n Ia (n Ia (n Ia (e pBB (d qnO qnO)))))) (B 2 (h nE qnP) (g qnQ qnQ))
abbrev qnS:=n WW WW
abbrev qnT:=A 6 qnS qnS
abbrev qnU:=D 24 (D 5 qnR qnR) (D 12 qnT qnT)
abbrev qnV:=F 34 qnU qnU
abbrev qnW:=A 68 qnV qnV
lemma rm1:Aug 1 2 96 0 92 50 0:=matrix_leaf (by decide)
lemma rm2:Aug 1 3 24 0 0 0 3:=matrix_leaf (by decide)
lemma rm3:Aug 1 3 24 0 0 24 0:=matrix_leaf (by decide)
abbrev qnX:=m rm1 (c (c (c pr2 cS) (d rm2 rm3)) (c prD qD))
abbrev Yk:=n qnX qnX
abbrev Yl:=D 6 Yk Yk
lemma rm4:Aug 1 6 96 0 276 50 0:=matrix_leaf (by decide)
abbrev Ym:=c pvJ pvJ
abbrev Yn:=c Ym Ym
abbrev qnY:=h zF (c (c sA eG) (c qjP pn6))
abbrev qnZ:=f pyK pyK
abbrev qn0:=e qnZ qnZ
lemma rm5:Aug 1 24 34 0 432 16 0:=matrix_leaf (by decide)
abbrev qn1:=h pW (h pW lJ)
abbrev qn2:=k (i qn1 qn1) (s (e EF EF) (j lJ (m pW DZ)))
abbrev qn3:=c pwW pwW
lemma rm6:Aug 1 4 24 0 36 15 0:=matrix_leaf (by decide)
abbrev Yo:=e nG nG
abbrev qn4:=f wI Yo
lemma Yp:Aug 1 5 24 0 45 15 0:=matrix_leaf (by decide)
abbrev qn5:=c q1 vV
abbrev qn6:=e qn5 qn5
abbrev qn7:=e pF pF
abbrev qn8:=g PT (c LY d8)
lemma rm7:Aug 1 8 24 0 96 12 0:=matrix_leaf (by decide)
abbrev qn9:=F 8 (B 6 (r (r qnY qnY) (g (i qn0 qn0) (i (i Hn yG) (i C4 ptR)))) (B 6 rm5 (j qn2 qn2))) (F 5 (j (d Wr (f qn3 qn3)) (m (h rm6 (c qn4 qn4)) (q Yp (n Yp (c (c yH k8) plG))))) (n (F 2 (e qn6 qn6) (o (c (i Om cP) qn7) (r qn8 qn8))) (j (d rm7 (c (e nG (i vT EH)) qg6)) (c (i pvN zG) XN))))
abbrev rm8:=C 425 (A 221 qnK qnK) (D 221 (B 136 (A 34 qnN qnN) qnW) (B 136 (B 34 (C 27 (C 12 Yl Yl) (C 15 Yl (E 9 Yk (B 9 rm4 (c (c (c (E 9 yK (k (s C8 C8) yH)) Ym) Yn) (c Yn Yn)))))) (A 17 qn9 qn9)) qnW))
abbrev qoA:=B 867 rmW rm8
lemma rwP:Aug 67 96 160 3206 0 0 0:=F 1603 qoA qoA
lemma rm9:Aug 1 2 68 0 63 37 0:=matrix_leaf (by decide)
abbrev Yq:=c Xz (f rf5 rf6)
abbrev qoB:=r Yq Yq
abbrev qoC:=o Yq qoB
abbrev Ib:=j qoB qoC
abbrev Yr:=w Ib Ib
abbrev Ys:=e (m nE (c pEP X2)) qnP
lemma rnA:Aug 1 4 34 0 24 28 0:=matrix_leaf (by decide)
abbrev qoD:=B 2 rnA Re
abbrev qoE:=f nE (d nE nE)
abbrev qoF:=e qoE qoE
abbrev qoG:=y nE qoD
abbrev qoH:=o qoG qoG
abbrev qoI:=F 8 (o Ys (e qoD qoF)) (z qoH qoH)
lemma rnB:Aug 1 10 68 0 120 56 0:=matrix_leaf (by decide)
abbrev qoJ:=j Re (o zM Re)
lemma rnC:Aug 1 5 68 0 60 56 0:=matrix_leaf (by decide)
lemma Yt:Aug 1 5 34 0 85 17 0:=matrix_leaf (by decide)
abbrev qoK:=d Yt (d Yt Yt)
lemma rnD:Aug 1 20 68 0 460 45 0:=matrix_leaf (by decide)
abbrev Yu:=S 0 fS aF
abbrev Yv:=c (T 1 h5 Yu) (c z4 gJ)
abbrev qoL:=r Yv Yv
abbrev qoM:=j qoL (o Yv qoL)
abbrev qoN:=f (n pvF qc6) XR
abbrev Ic:=k qoN qoN
lemma rnE:Aug 1 5 34 0 30 28 0:=matrix_leaf (by decide)
abbrev qoO:=j qgC (g Fs sY)
lemma rnF:Aug 1 5 17 0 15 14 0:=matrix_leaf (by decide)
abbrev qoP:=d rnF (c k1 lQ)
lemma qoQ:Aug 1 6 8 0 32 0 2:=matrix_leaf (by decide)
abbrev qoR:=e e4 eG
abbrev qoS:=g (d qoQ qoQ) qoR
abbrev Ie:=v (D 2 (f (x rnE qoO) (c qoP qoP)) (d (g qoS qoS) qoF)) Ic
abbrev qoT:=A 26 (F 13 (v (n Ys Ys) Ic) Ie) (F 13 Ie Ie)
abbrev Yw:=C 51 qoT qoT
abbrev Yx:=B 102 Yw Yw
lemma tX:Aug 1 5 17 0 25 12 0:=matrix_leaf (by decide)
abbrev AL:=c dK jK
abbrev qoU:=d tX (d tX (d tX AL))
lemma Yy:Aug 1 10 17 0 50 12 0:=matrix_leaf (by decide)
abbrev qoV:=G 5 b4 o3
abbrev qoW:=d tX (d tX tX)
abbrev qoX:=e qoW qoW
abbrev qoY:=D 5 (e qoU qoU) (d (x Yy (F 5 (h dS B3) (i qoV Fp))) qoX)
abbrev If:=H 5 qoY qoY
abbrev qoZ:=F 10 If If
abbrev qo0:=F 20 qoZ qoZ
abbrev qo1:=A 10 If If
abbrev Yz:=c dZ DB
lemma rnG:Aug 1 2 20 0 19 11 0:=matrix_leaf (by decide)
abbrev qo2:=r pnK pnK
abbrev qo3:=d iY iY
abbrev qo4:=f qo3 qo3
abbrev qo5:=d pw6 pkX
abbrev qo6:=d nN H2
abbrev qo7:=i qo6 qo6
abbrev Ig:=t bQ bQ
lemma qo8:Aug 1 9 20 0 60 0 6:=matrix_leaf (by decide)
abbrev qo9:=d qo8 qo8
abbrev qpA:=i (f pz3 p1V) (i G0 G0)
abbrev AM:=i hE e5
abbrev qpB:=H 3 (B 1 qpA qpA) (f (d (e B8 (i aK (d Ny Ny))) AM) (d DV (d DV AM)))
abbrev qpC:=A 10 (D 5 (q (D 2 (d Yz Yz) (B 2 Yz (y rnG (l qT qo2)))) (f (g (p (t pE pE) QX) (h Qy qo4)) (f (f k9 k9) qo5))) (D 5 (c qo7 qo7) (d (r (l Ig Ig) (c (h iO mC) uW)) (d qo9 qo9)))) (H 5 qpB qpB)
lemma qpD:Aug 1 3 68 0 111 31 0:=matrix_leaf (by decide)
lemma rnH:Aug 1 3 68 0 27 59 0:=matrix_leaf (by decide)
abbrev qpE:=c c2 e2
abbrev qpF:=m qpD (m qpD (n rnH (g (g sY sY) qpE)))
abbrev YA:=q qpF qpF
lemma YB:Aug 1 6 68 0 222 31 0:=matrix_leaf (by decide)
lemma qpG:Aug 1 2 34 0 56 6 0:=matrix_leaf (by decide)
lemma qpH:Aug 1 2 18 0 8 14 0:=matrix_leaf (by decide)
abbrev Ih:=c j4 bK
lemma rnI:Aug 1 6 34 0 60 24 0:=matrix_leaf (by decide)
abbrev YC:=c e8 FD
abbrev qpI:=t YC YC
abbrev qpJ:=y YC qpI
lemma YD:Aug 1 3 17 0 36 5 0:=matrix_leaf (by decide)
abbrev qpK:=f YD (d YD YD)
abbrev qpL:=e qpK qpK
abbrev qpM:=d (n rnI qpJ) (c qpL qpL)
lemma qpN:Aug 1 6 17 0 60 7 0:=matrix_leaf (by decide)
abbrev qpO:=c gE (d qpN qpN)
abbrev qpP:=j (m (d (m (c pAO pA0) (l pvW (y qpH (l bK Ot)))) (c (c rO poI) pz4)) qpM) (m (d qpO qpO) qpM)
abbrev qpQ:=C 18 (C 9 (D 6 YA YA) (q YA (n YB (n YB (n YB (m (c sU (f qpG qpG)) (g (g pvW (E 1 qpH Ih)) (g (c r1 r1) (E 1 D9 FS))))))))) (A 9 qpP qpP)
abbrev qpR:=B 39 qpQ qpQ
lemma qpS:Aug 1 6 17 0 30 12 0:=matrix_leaf (by decide)
lemma qpT:Aug 1 2 17 0 24 5 0:=matrix_leaf (by decide)
abbrev qpU:=f qpT qpT
abbrev qpV:=y (c qpU pAM) (r pA7 pA7)
abbrev qpW:=D 6 (E 4 (d (e (c pvR OF) (c (c b0 aA) e0)) (c (d qpS qpS) gE)) (D 4 (c p9H (p NZ pCV)) (B 2 qpV qpV))) (D 6 (c XR qlW) (k X1 X1))
abbrev qpX:=D 13 qpW qpW
lemma qpY:Aug 1 3 68 0 144 20 0:=matrix_leaf (by decide)
abbrev qpZ:=e (g pAS (c c2 Fq)) (d qpY qpY)
abbrev qp0:=c pvE pvF
abbrev YE:=k (H 0 Ok Ok) (f Wz qk3)
lemma qp1:Aug 1 10 34 0 100 24 0:=matrix_leaf (by decide)
abbrev qp2:=x qp1 (x qp1 (j qpI qpJ))
abbrev qp3:=C 15 (E 12 (n qpZ qpZ) (A 6 (q qp0 (d qp0 (c (d AJ AJ) gE))) (k YE YE))) (B 10 Ib (A 5 qp2 qp2))
abbrev qp4:=C 66 (A 26 qpX qpX) (B 33 qp3 qp3)
abbrev qp5:=B 118 qp4 qp4
abbrev qp6:=A 788 (B 408 (B 204 (B 102 (B 51 (F 20 (C 10 (w (j (y rm9 (l (c Of psP) (l y8 (l aN (T 2 bE lN))))) qoC) Ib) Yr) (C 10 Yr Yr)) (F 25 (F 13 qoI qoI) (C 10 (w (B 10 rnB (A 5 qoJ qoJ)) (e (x rnC (j (g zM zM) (g pAS (c kC e2)))) (c qoK qoK))) (B 10 rnD (w qoM qoM))))) Yw) Yx) (B 204 Yx Yx)) (B 472 (B 156 (C 80 (A 40 qo0 qo0) (C 40 (A 20 qo1 qo1) (A 20 qpC qpC))) (F 78 qpR qpR)) (F 236 qp5 qp5))
lemma rwQ:Aug 68 94 159 3186 0 0 0:=D 1593 qp6 qp6
lemma rnJ:Aug 1 40 68 0 805 48 0:=matrix_leaf (by decide)
abbrev qp7:=d qmJ (d X3 X3)
lemma rnK:Aug 1 8 20 0 80 10 0:=matrix_leaf (by decide)
lemma rnL:Aug 1 8 20 0 80 0 4:=matrix_leaf (by decide)
abbrev qp8:=j eJ (e Aa eJ)
abbrev qp9:=F 2 (j (d rnK rnL) qp8) (o (e tV tV) (o Aq (o aU (D 2 xK GC))))
lemma rnM:Aug 1 10 68 0 160 52 0:=matrix_leaf (by decide)
abbrev qqA:=g pAU (c kC sX)
abbrev qqB:=f Es Es
abbrev qqC:=i qqB qqB
abbrev YF:=k qqC P3
abbrev qqD:=B 15 rnM (C 9 (q qqA qqA) (k (k YF (k qqC pvN)) (c YF (c (h rc2 (u cF u8)) eI))))
abbrev qqE:=r QR QR
abbrev qqF:=j qqE (o QR qqE)
abbrev qqG:=e qoO (c AL (d rf8 rf9))
abbrev YG:=c pB0 (c Fv gJ)
abbrev qqH:=t YG YG
abbrev qqI:=w (A 5 qqF qqG) (j qqH (y YG qqH))
abbrev qqJ:=c e6 (d rcR rcS)
abbrev qqK:=F 2 (j (e Aq Aq) qp8) (e (o tV GD) qqJ)
lemma qqL:Aug 1 8 10 0 0 0 8:=matrix_leaf (by decide)
abbrev qqM:=d Yy Yy
abbrev qqN:=d (e (m (g e8 e8) (g Q9 kC)) (c AL pBX)) (c (i (d qqL qqL) e6) qqM)
abbrev qqO:=S 0 pV xP
abbrev Ii:=g (f gZ v0) qqO
lemma Ij:Aug 1 3 20 0 15 15 0:=matrix_leaf (by decide)
lemma qqP:Aug 1 4 20 0 20 15 0:=matrix_leaf (by decide)
lemma qqQ:Aug 1 4 20 0 20 0 3:=matrix_leaf (by decide)
abbrev qqR:=h Ij (d qqP (d qqQ qqQ))
abbrev qqS:=f GB eJ
abbrev qqT:=j (h Ii qqR) (e qqS qqR)
abbrev qqU:=c eS eS
abbrev qqV:=d qqU qqU
abbrev qqW:=l pRX (t BE BE)
abbrev qqX:=o tG (t Ii Ii)
abbrev qqY:=F 7 (B 4 qqT qqT) (z (B 2 (e (h fA aU) pw7) (D 2 qqV qqW)) (B 2 qqX qqX))
lemma qqZ:Aug 1 10 68 0 270 41 0:=matrix_leaf (by decide)
abbrev qq0:=d qqZ qqZ
lemma qq1:Aug 1 10 17 0 30 14 0:=matrix_leaf (by decide)
lemma qq2:Aug 1 10 10 0 10 0 9:=matrix_leaf (by decide)
lemma qq3:Aug 1 10 34 0 50 29 0:=matrix_leaf (by decide)
lemma qq4:Aug 1 5 68 0 190 30 0:=matrix_leaf (by decide)
abbrev qq5:=e (j (g pA3 pA3) (g (g QI QI) (c sY e2))) (d qq4 qq4)
abbrev qq6:=c qqM (i (d TQ TQ) e6)
lemma YH:Aug 1 10 34 0 110 23 0:=matrix_leaf (by decide)
abbrev qq7:=d YH YH
abbrev qq8:=x qq5 (d qq5 (c qq6 qq7))
abbrev qq9:=C 20 (B 10 qqI (C 10 (d qq0 qq0) (A 5 (d qqG (c (d qq1 qq1) (i (e aA (d Mu Mu)) (d qq2 qq2)))) (x qq3 (x qq3 qqF))))) (C 10 qq8 qq8)
abbrev qrA:=B 90 (B 65 (B 50 rnJ (C 30 (A 10 (w qp7 qp7) (x qp9 qp9)) (C 15 qqD qqD))) (C 30 (B 20 qqI (A 10 (x qqK qqK) (w qqN qqN))) (A 15 qqY qqY))) (B 45 qq9 qq9)
abbrev qrB:=F 12 Ie (v Ic Ic)
abbrev qrC:=B 25 qrB qrB
lemma rnN:Aug 1 2 34 0 14 27 0:=matrix_leaf (by decide)
abbrev qrD:=c (F 1 sV sV) dZ
lemma qrE:Aug 1 12 17 0 120 7 0:=matrix_leaf (by decide)
lemma qrF:Aug 1 8 12 0 72 3 0:=matrix_leaf (by decide)
abbrev qrG:=f pm5 zP
abbrev YI:=g (c qrG qrG) (g (d Nh (d FE FE)) (L 1 pAB (f (E 1 lL pmR) pn8)))
lemma qrH:Aug 1 3 10 0 18 4 0:=matrix_leaf (by decide)
abbrev YJ:=k b6 C8
abbrev AN:=d lS (d lS lS)
abbrev qrI:=d (i (j Hz (m qrH (m qrH YJ))) (i AN AN)) qoX
abbrev qrJ:=q qrI qrI
abbrev qrK:=C 12 (B 9 (e (E 4 rnN (l qrD qrD)) (d pA2 pA2)) (n (k (n qrE (n qrE (s (d qrF qrF) (i hX nV)))) (s (f QN QN) (m QN (q PV (c u5 (f En En)))))) (y YI (t YI YI)))) (A 6 qrJ qrJ)
abbrev qrL:=B 25 qrK qrK
abbrev qrM:=F 100 (B 50 qrC qrC) (H 50 qrL qrL)
abbrev YK:=F 200 qrM qrM
abbrev qrN:=H 800 (B 400 (F 205 qrA qrA) YK) (B 400 YK YK)
lemma rwR:Aug 68 95 160 3220 0 0 0:=F 1610 qrN qrN
abbrev kK:=g a7 fD
abbrev YL:=l kK n5
abbrev YM:=c i9 eJ
abbrev qrO:=f YL YM
lemma qrP:Aug 1 3 39 0 24 31 0:=matrix_leaf (by decide)
lemma rnO:Aug 1 3 39 0 54 21 0:=matrix_leaf (by decide)
abbrev YN:=S 0 Qv tG
abbrev qrQ:=j (e qrO (f YM YM)) (j (f qrP (f rnO (c OF a4))) (h YL YN))
abbrev qrR:=c hU cJ
abbrev qrS:=c cJ cJ
abbrev qrT:=c qrR qrS
abbrev qrU:=f e7 mE
lemma YO:Aug 1 6 10 0 10 0 5:=matrix_leaf (by decide)
abbrev Ik:=i Mv cP
lemma rnP:Aug 1 6 20 0 20 0 5:=matrix_leaf (by decide)
abbrev qrV:=i fN j6
abbrev qrW:=u Bm q1
abbrev YP:=f qrW qrW
lemma rnQ:Aug 1 5 10 0 10 8 0:=matrix_leaf (by decide)
abbrev qrX:=c (O 0 Qi k7) (d rnQ pO)
abbrev YQ:=r qrX qrX
abbrev YR:=F 12 (v qrQ (j (e qrO qrT) (j YN (l (g qrU (B 1 YO Ik)) (B 2 rnP (g Ik Ik)))))) (v qrQ (A 4 (F 2 (i qrV (e YP GP)) YQ) (F 2 YQ YQ)))
abbrev Il:=G 1 h7 Sk
abbrev YS:=g (c Fj Fj) Il
abbrev YT:=k (g YS YS) (l YS (g Il Il))
abbrev qrY:=E 10 YT (D 5 YT YT)
abbrev qrZ:=g pBA kC
abbrev qr0:=e (m (g gL gL) qrZ) (c AL AL)
lemma qr1:Aug 1 10 35 0 110 24 0:=matrix_leaf (by decide)
abbrev kL:=S 0 zE bG
abbrev iH:=g Rd kL
abbrev bN:=S 0 a5 a5
abbrev qr2:=c nY bN
abbrev qr3:=c q7 f7
abbrev YU:=g s0 qr3
abbrev YV:=c pu5 f7
abbrev YW:=m qr2 (l YU (g YV YV))
abbrev qr4:=j (t iH iH) YW
abbrev Im:=A 5 (d qr0 qq6) (x qr1 (x qr1 qr4))
abbrev qr5:=C 10 Im Im
abbrev qr6:=B 24 YR YR
abbrev qr7:=B 96 (B 90 YR (C 40 (C 20 (B 15 qrY qrY) (B 10 Im Im)) (B 20 qr5 qr5))) (B 48 qr6 qr6)
lemma rnR:Aug 1 2 69 0 53 43 0:=matrix_leaf (by decide)
abbrev qr8:=g uS uS
abbrev qr9:=l Et qr8
abbrev qsA:=c gY pmW
abbrev Io:=g (c qsA qsA) (c (c pCA cX) kH)
abbrev Ip:=c pAP a7
abbrev YX:=l (c c2 sX) (g c2 Ip)
abbrev YY:=j YX YX
abbrev qsB:=r Io Io
abbrev qsC:=o qsB qsB
abbrev tY:=S 0 e4 a5
abbrev qsD:=h sU (f sU sU)
lemma qsE:Aug 1 12 35 0 312 9 0:=matrix_leaf (by decide)
abbrev qsF:=e (v (m (g (c zB Ft) (T 1 Ft tY)) YX) YY) (c (e qsD qsD) (d qsE qsE))
lemma YZ:Aug 1 3 35 0 57 16 0:=matrix_leaf (by decide)
lemma rnS:Aug 1 3 35 0 15 30 0:=matrix_leaf (by decide)
abbrev qsG:=c zJ hS
abbrev qsH:=k Et qsG
abbrev qsI:=n rnS qsH
abbrev qsJ:=k (c H9 H9) (m (d YZ YZ) (m YZ qsI))
abbrev qsK:=k (e qrZ (c sX sX)) YW
abbrev qsL:=B 6 qsK qsK
lemma Y0:Aug 1 6 34 0 138 11 0:=matrix_leaf (by decide)
abbrev qsM:=d Y0 (d Y0 Y0)
abbrev Iq:=h hY (f hY hY)
abbrev Ir:=c (d Yb Yb) Iq
abbrev qsN:=c (f qsM qsM) (f Ir (d Ir Ir))
abbrev qsO:=e (E 24 qsJ (D 12 qsL qsL)) (f qsN qsN)
abbrev Is:=A 5 qr0 qr4
abbrev qsP:=c eZ cX
abbrev qsQ:=c (t i8 fS) cX
abbrev qsR:=g (c qsP qsP) (c qsQ Fu)
abbrev qsS:=d YH qq7
abbrev qsT:=d Iq Iq
abbrev qsU:=c (d qsS qsS) (c (d H4 H4) (h Iq (f qsT qsT)))
abbrev It:=e (D 35 Is (B 25 Is (B 15 Is (x Is (j (t qsR qsR) qsJ))))) (f qsU qsU)
abbrev qsV:=B 45 It It
abbrev qsW:=H 371 (D 210 qr7 qr7) (B 180 (B 90 (B 54 (C 22 (C 8 (C 12 (D 2 (m rnR (l qpE qr9)) (t Io Io)) (B 6 YY YY)) (B 4 qsC qsC)) (B 11 qsF qsF)) (C 27 qsO qsO)) (C 45 It It)) (C 90 qsV qsV))
abbrev qsX:=H 791 qsW qsW
lemma rwS:Aug 69 92 158 3164 0 0 0:=F 1582 qsX qsX
lemma qsY:Aug 1 45 70 0 1575 35 0:=matrix_leaf (by decide)
lemma qsZ:Aug 1 17 22 0 221 9 0:=matrix_leaf (by decide)
lemma qs0:Aug 1 9 22 0 117 9 0:=matrix_leaf (by decide)
abbrev qs1:=d qs0 qs0
lemma qs2:Aug 1 10 18 0 120 6 0:=matrix_leaf (by decide)
abbrev qs3:=d qs2 qs2
abbrev qs4:=g QV (t zD Yu)
abbrev qs5:=r qs4 qs4
abbrev qs6:=B 4 (F 7 (d qsZ qsZ) (e (w (g M4 M4) (j (g DI DI) Gt)) qs1)) (z (c (e h2 (e Er Er)) qs3) (o qs5 qs5))
lemma rnT:Aug 1 23 70 0 805 35 0:=matrix_leaf (by decide)
lemma rnU:Aug 1 2 70 0 70 35 0:=matrix_leaf (by decide)
lemma qs7:Aug 1 2 70 1 69 0 0:=matrix_leaf (by decide)
lemma rnV:Aug 1 3 35 0 51 18 0:=matrix_leaf (by decide)
abbrev Y1:=f rF b1
abbrev Y2:=c (q rnV (c sC bD)) (c X2 Y1)
abbrev Y3:=q Y2 Y2
abbrev Y4:=C 23 (A 11 qs6 qs6) (B 23 rnT (C 12 (v (q (y rnU (t qs7 qs7)) Y2) Y3) (v Y3 Y3)))
abbrev Y5:=B 45 qsY Y4
abbrev Y6:=B 90 Y5 (B 45 Y4 Y4)
lemma qs8:Aug 1 2 35 0 22 24 0:=matrix_leaf (by decide)
abbrev Iu:=r iH iH
lemma qs9:Aug 1 6 35 0 144 11 0:=matrix_leaf (by decide)
abbrev qtA:=d qs9 qs9
abbrev Y7:=e (y qs8 Iu) qtA
abbrev qtB:=o iH Iu
lemma qtC:Aug 1 2 17 0 22 6 0:=matrix_leaf (by decide)
abbrev Y8:=c (c gY i5) kH
abbrev Iv:=h (c (f qtC qtC) hY) Y8
lemma rnW:Aug 1 2 35 0 21 25 0:=matrix_leaf (by decide)
abbrev Y9:=o Iv (o Y8 (y rnW (g e8 kL)))
lemma rnX:Aug 1 2 5 1 4 1 0:=matrix_leaf (by decide)
lemma qtD:Aug 1 6 17 0 72 5 0:=matrix_leaf (by decide)
abbrev qtE:=T 0 dC dC
lemma qtF:Aug 1 2 9 0 5 7 0:=matrix_leaf (by decide)
abbrev qtG:=E 1 qtF nX
abbrev qtH:=E 1 (c qtE aF) (c (E 1 qtF qtG) eG)
lemma qtI:Aug 1 13 35 0 130 25 0:=matrix_leaf (by decide)
abbrev qtJ:=f Fz Fz
abbrev qtK:=k qtJ p5L
abbrev oB:=c dF dF
abbrev qtL:=B 9 (d qtI qtI) (j (m (k Fz tL) qtK) (m (c (f FG (d FG FG)) oB) qtK))
lemma Za:Aug 1 26 35 0 260 25 0:=matrix_leaf (by decide)
abbrev qtM:=e CN (e wL wL)
lemma Zb:Aug 1 2 26 0 14 19 0:=matrix_leaf (by decide)
abbrev qtN:=e zN n7
abbrev qtO:=j XI qtN
lemma Iw:Aug 1 3 18 0 18 0 2:=matrix_leaf (by decide)
abbrev qtP:=f AF (d Iw Iw)
abbrev qtQ:=S 0 (t Q0 (E 1 pBS c1)) qtP
lemma Zc:Aug 1 3 35 0 42 21 0:=matrix_leaf (by decide)
abbrev Zd:=c Fq e0
abbrev qtR:=j (r qtQ qtQ) (h (q Zc (k OF No)) (f Zd Zd))
abbrev qtS:=B 21 (C 9 qtL qtL) (B 10 (B 11 Za (F 6 (j (g qtM qtM) (o (E 1 Zb (E 1 Zb yX)) (y Zb (g P4 P4)))) (s qtO qtO))) (w qtR qtR))
lemma rnY:Aug 1 2 52 0 30 37 0:=matrix_leaf (by decide)
abbrev qtT:=c (g eB Mq) (e qB qB)
abbrev qtU:=y rnY (g qtT qtT)
abbrev qtV:=B 2 qtU qtU
abbrev qtW:=p dN EU
abbrev Ze:=c FF pCQ
lemma rnZ:Aug 1 9 52 0 135 37 0:=matrix_leaf (by decide)
abbrev qtX:=g pp3 pp3
abbrev qtY:=c CN wG
abbrev Zf:=B 9 (c (c qtW qtW) Ze) (B 9 rnZ (w (l qtX qtX) (m (g qtY qtY) (g pyJ (c CW wE)))))
lemma qtZ:Aug 1 2 35 0 24 23 0:=matrix_leaf (by decide)
abbrev fB:=S 0 j9 bG
abbrev qt0:=y qtZ (g c1 fB)
abbrev qt1:=g nY fB
abbrev qt2:=y qtZ (o (c (c fU aH) bN) (r qt1 qt1))
abbrev qt3:=o (o qt0 qt0) qt2
abbrev Zg:=c wG jF
abbrev qt4:=f qc5 (d lM Lg)
lemma Zh:Aug 1 3 35 0 54 17 0:=matrix_leaf (by decide)
abbrev Zi:=m (f Zh (d Zh Zh)) (c (c jJ u3) (f bD bD))
abbrev Ix:=n Zi Zi
lemma Zj:Aug 1 6 35 0 108 17 0:=matrix_leaf (by decide)
abbrev qt5:=j (d Zj (d Zj Zj)) Zi
lemma qt6:Aug 1 6 35 0 24 31 0:=matrix_leaf (by decide)
abbrev qt7:=c (c w1 aH) dP
abbrev Zk:=c DP uT
abbrev qt8:=n qt6 (n qt6 (j qt7 (l (g qY qr3) (g Zk Zk))))
lemma qt9:Aug 1 7 70 0 175 45 0:=matrix_leaf (by decide)
abbrev quA:=d qt9 qt9
lemma quB:Aug 1 6 70 0 150 45 0:=matrix_leaf (by decide)
abbrev quC:=d quB quB
lemma quD:Aug 1 4 70 0 180 25 0:=matrix_leaf (by decide)
lemma quE:Aug 1 5 70 0 40 62 0:=matrix_leaf (by decide)
abbrev quF:=g y8 kL
abbrev Iy:=c Fr a7
lemma quG:Aug 1 2 9 0 12 3 0:=matrix_leaf (by decide)
abbrev quH:=f quG quG
abbrev tZ:=c cY quH
abbrev quI:=c qpU tZ
abbrev quJ:=f quI quI
abbrev quK:=h (g (d pA6 pA6) (c (p iK b4) pn6)) (f quJ quJ)
lemma quL:Aug 1 14 18 0 84 12 0:=matrix_leaf (by decide)
abbrev quM:=c (i pYF Fi) (d quL quL)
abbrev quN:=e (r quK quK) (d quM quM)
abbrev quO:=z (w (e (k qt8 qt8) (d quA quA)) (w (d quC quC) (E 5 (d quD quD) (x quE (x quE (j (g quF quF) (g qr9 (g e2 Iy)))))))) (l quN quN)
abbrev quP:=k Et sP
abbrev quQ:=S 0 e4 bG
abbrev quR:=w (e quP (c sX f8)) (w (c QL dP) (j (g c1 quQ) quP))
abbrev quS:=i (F 1 UG (h e3 Dj)) (i hW N8)
abbrev quT:=i qoR Qh
abbrev Zl:=c NQ NQ
abbrev quU:=F 5 (C 8 quR quR) (s (F 1 quS quS) (F 1 (F 1 quT quT) (r Zl (e (E 1 zD fB) RF))))
lemma quV:Aug 1 3 35 0 45 20 0:=matrix_leaf (by decide)
abbrev quW:=h quV (f quV (c Fz b1))
abbrev t0:=g j4 j4
abbrev Zm:=l kC t0
lemma Zn:Aug 1 2 35 0 28 21 0:=matrix_leaf (by decide)
abbrev quX:=y Zn (g x9 QS)
abbrev quY:=D 2 Zm quX
abbrev quZ:=D 5 quW quY
abbrev qu0:=E 5 quW (A 4 (c (u d4 (u jG h1)) rY) (k (u q0 b8) (u pu6 iZ)))
lemma qu1:Aug 1 4 18 0 24 12 0:=matrix_leaf (by decide)
abbrev qu2:=g (g Gi (p sF Lv)) (B 1 qu1 (g r1 pz3))
abbrev Zo:=D 2 qu2 qu2
abbrev qu3:=C 9 (w quZ qu0) (w Zo qu0)
abbrev qu4:=B 110 (F 78 (F 39 qtS qtS) (B 43 (C 18 (C 9 (D 4 qtV qtV) Zf) (C 9 Zf Zf)) (F 21 (B 10 (B 12 Za (v qt3 qt3)) (B 10 Za (F 5 (j (o (f pyL pyL) (g (h BZ ptP) (g bJ pzE))) (j (e Zg Zg) (j Zg (g (g jT (h rfT fU)) (g aX (p FO a2)))))) (F 2 (i (s m3 (e h4 DY)) (i (i ptJ hM) Hg)) (F 2 p5P (e (y rfN (T 2 l5 Qn)) (c pqB lP))))))) (v (v (A 6 YE (k qt4 qt4)) Ix) (n qt5 qt5))))) (B 95 quO (B 15 (F 38 (B 21 quU quU) (F 19 qu3 qu3)) quO))
abbrev rn0:=H 532 (D 243 (B 135 Y6 Y6) (B 108 Y6 (B 63 (B 45 qsY Y5) (B 45 (F 9 (F 5 (o Y7 Y7) (j Y7 (e qtB qtA))) (F 5 (o Y9 Y9) (j Y9 (l (e (g Pc (e (T 1 bE (f rnX aR)) m7)) (d qtD qtD)) (r qtH qtH))))) Y5)))) (B 266 qu4 qu4)
lemma rn1:Aug 1 2 70 0 62 39 0:=matrix_leaf (by decide)
abbrev qu5:=g y8 QS
lemma qu6:Aug 1 6 70 0 234 31 0:=matrix_leaf (by decide)
abbrev qu7:=d qu6 qu6
lemma qu8:Aug 1 12 70 0 468 31 0:=matrix_leaf (by decide)
abbrev qu9:=d qu8 qu8
lemma qvA:Aug 1 3 70 0 117 31 0:=matrix_leaf (by decide)
lemma t1:Aug 1 9 22 0 45 17 0:=matrix_leaf (by decide)
lemma t2:Aug 1 9 23 0 45 18 0:=matrix_leaf (by decide)
lemma Zp:Aug 1 4 45 0 120 15 0:=matrix_leaf (by decide)
lemma t3:Aug 1 2 45 0 45 0 1:=matrix_leaf (by decide)
abbrev oC:=c (f q2 q2) Nu
abbrev qvB:=h t3 oC
abbrev qvC:=h t3 qvB
abbrev qvD:=h t3 (h t3 qvC)
abbrev qvE:=h t3 qvD
lemma AO:Aug 1 3 45 0 90 15 0:=matrix_leaf (by decide)
abbrev oD:=f AO (d AO AO)
lemma Iz:Aug 1 3 45 0 90 0 1:=matrix_leaf (by decide)
abbrev qvF:=e oD (h (d Iz Iz) (h Iz oD))
abbrev qvG:=d (e oC qvE) qvF
abbrev qvH:=d (h Zp (h Zp (h Zp (d (e E3 (e E3 E3)) qvD)))) qvG
abbrev qvI:=f (c (d t1 (d t1 (d t1 (d t1 (d t1 (d t1 pKO)))))) (d t2 (d t2 (d t2 (d t2 (d t2 (d t2 (c e9 (d rf3 rf4))))))))) qvH
lemma rn2:Aug 1 9 45 0 90 0 7:=matrix_leaf (by decide)
lemma AP:Aug 1 9 11 0 22 0 7:=matrix_leaf (by decide)
abbrev qvJ:=B 11 AP (B 11 AP (F 6 (x iG qoV) (j XP XP)))
abbrev qvK:=B 11 AP (B 11 AP (B 11 AP qvJ))
lemma Zq:Aug 1 9 23 0 46 0 7:=matrix_leaf (by decide)
abbrev qvL:=q XQ XQ
abbrev qvM:=D 45 rn2 (A 23 (A 11 qvK qvK) (B 23 Zq (B 23 Zq (B 23 Zq (A 12 qvJ (F 6 qvL qvL))))))
lemma rn3:Aug 1 9 45 0 90 35 0:=matrix_leaf (by decide)
abbrev Zr:=g iH iH
abbrev qvN:=m Zr (g (g kC Ih) (c kC e0))
lemma qvO:Aug 1 4 70 0 224 14 0:=matrix_leaf (by decide)
abbrev IA:=g gL fB
lemma qvP:Aug 1 3 35 0 84 7 0:=matrix_leaf (by decide)
abbrev Zs:=d qvP qvP
lemma qvQ:Aug 1 2 35 0 14 28 0:=matrix_leaf (by decide)
lemma qvR:Aug 1 5 35 0 105 14 0:=matrix_leaf (by decide)
lemma rn4:Aug 1 5 35 0 105 0 2:=matrix_leaf (by decide)
abbrev IB:=e (h IA Zs) (h qvQ (d qvR rn4))
lemma rn5:Aug 1 22 70 0 858 31 0:=matrix_leaf (by decide)
abbrev qvS:=h IA (f qvQ qr2)
abbrev Zt:=k qtJ (n zO (k (d Pm VA) (k (a 0 mJ mJ) eP)))
abbrev qvT:=z (j (B 2 qvS qvS) (f Zt (f Zs Zs))) (B 2 IB IB)
abbrev qvU:=u iL ppS
abbrev Zu:=f d6 d6
abbrev qvV:=c qnB (h dS uX)
abbrev qvW:=c (c (H 0 yC yC) Zu) (d qvV qvV)
abbrev qvX:=e (l (c (H 0 pyB qM) m5) (g qvU qvU)) qvW
lemma IC:Aug 1 2 35 0 35 0 1:=matrix_leaf (by decide)
abbrev AQ:=f jX jX
abbrev ID:=c h2 AQ
abbrev t4:=h IC ID
lemma rn6:Aug 1 3 35 0 35 0 2:=matrix_leaf (by decide)
lemma Zv:Aug 1 8 8 0 56 0 1:=matrix_leaf (by decide)
lemma Zw:Aug 1 5 9 0 35 2 0:=matrix_leaf (by decide)
abbrev t5:=d Zw (d Zw Zw)
abbrev AR:=d rF rF
abbrev qvY:=f rF AR
abbrev qvZ:=e qvY qvY
abbrev Zx:=c (c (O 0 (b 0 gQ oP) aM) (h lI d6)) (h y3 psZ)
abbrev qv0:=w (n qvX qvX) (x (h t4 (h rn6 (c (p (a 0 Zv (d Zv Zv)) (h zL t5)) (h Fu qvZ)))) (h (d (m (g gL kL) (l y9 t0)) Zx) (f Zx Zx)))
lemma rn7:Aug 1 8 15 0 45 0 5:=matrix_leaf (by decide)
abbrev Zy:=e F3 (d tA qJ)
abbrev qv1:=j Pu (m EN EI)
abbrev qv2:=f Nb Nb
lemma rn8:Aug 1 9 15 0 45 0 6:=matrix_leaf (by decide)
abbrev qv3:=A 6 (A 6 (s (d rn7 pxK) Zy) (s Zy qv1)) (k (s (e qv2 qv2) Zy) (i qv1 (d rn8 (h cH pxK))))
abbrev Zz:=c Ft bN
abbrev qv4:=g e8 tY
abbrev qv5:=m qv4 Zm
abbrev qv6:=f Zz Zz
lemma IE:Aug 1 3 35 0 66 13 0:=matrix_leaf (by decide)
abbrev qv7:=t IE (c qsQ kH)
lemma rn9:Aug 1 3 35 0 6 33 0:=matrix_leaf (by decide)
abbrev qv8:=n rn9 (k e2 (c zJ a7))
lemma IF:Aug 1 5 35 0 65 22 0:=matrix_leaf (by decide)
abbrev ZA:=c PO nL
abbrev qv9:=g (r nX nX) YV
abbrev ZB:=e bN bN
lemma t6:Aug 1 3 35 0 63 14 0:=matrix_leaf (by decide)
abbrev ZC:=d t6 t6
lemma roA:Aug 1 3 35 0 9 32 0:=matrix_leaf (by decide)
lemma ZD:Aug 1 5 35 0 70 21 0:=matrix_leaf (by decide)
abbrev qwA:=g iH (g Rd fB)
lemma qwB:Aug 1 6 35 0 138 12 0:=matrix_leaf (by decide)
lemma roB:Aug 1 5 70 0 70 56 0:=matrix_leaf (by decide)
abbrev qwC:=x roB (j Zr (g (g c2 Iy) (g e2 FS)))
abbrev qwD:=D 5 qwC qwC
lemma qwE:Aug 1 2 35 0 30 20 0:=matrix_leaf (by decide)
abbrev ZE:=h qwE (h qwE (c nY BG))
lemma roC:Aug 1 4 35 0 20 30 0:=matrix_leaf (by decide)
abbrev qwF:=c x5 (f f5 f5)
abbrev ZF:=e ID ID
abbrev qwG:=x (e ZE ZE) (e (x roC (k (t y9 y9) qwF)) (f ZF ZF))
abbrev qwH:=A 5 qwG qwG
abbrev qwI:=C 95 (B 22 (B 22 (z (o qvN (h Zr (d qvO qvO))) (l IB IB)) (B 22 rn5 (A 11 qvT qvT))) (A 11 qv0 qv0)) (D 45 (B 35 qv3 (B 20 qv3 (A 10 (x (e (E 5 Zz qv5) (e qv6 qv6)) (j (r qv7 qv7) (e (m IE qv8) (d IF (d IF IF))))) (x (w (c (c q4 nL) ZA) (k (r YU YU) (e qv9 ZB))) (j (h (l (d pAK pAK) (D 2 D9 (g j9 j9))) (f ZC ZC)) (e (m t6 (n roA (k e2 qsG))) (d ZD (d ZD ZD)))))))) (D 20 (B 20 (e (E 4 (g (c Fv jY) (S 0 HU jY)) (o qwA qwA)) (c (d qwB qwB) Ir)) (C 10 qwD qwD)) (D 10 qwH qwH)))
abbrev qwJ:=B 150 (B 90 (j (e (e (y rn1 (g qu5 qu5)) qu7) qu9) (e (e (e (g (l e2 qr8) (c sY f8)) (d qvA qvA)) qu7) qu9)) (F 45 (C 45 qvI (E 45 qvH qvM)) (C 45 qvI (Y 45 45 0 qvM (U (d (d rn3 qvF) qvG)))))) qwI
lemma eK:Aug 1 2 19 0 19 0 1:=matrix_leaf (by decide)
abbrev oE:=c cY Br
abbrev gN:=h eK oE
abbrev IG:=c (c (u vW psG) G3) Xn
lemma roD:Aug 1 6 35 0 66 24 0:=matrix_leaf (by decide)
abbrev qwK:=n roD YW
abbrev qwL:=j (t (c (h pPJ z4) gN) IG) qwK
abbrev qwM:=B 4 qwL qwL
abbrev qwN:=D 8 qwM qwM
lemma ZG:Aug 1 11 70 0 429 31 0:=matrix_leaf (by decide)
lemma AS:Aug 1 5 70 0 195 31 0:=matrix_leaf (by decide)
lemma qwO:Aug 1 4 70 0 56 56 0:=matrix_leaf (by decide)
abbrev qwP:=p vN wT
abbrev qwQ:=c sX b1
lemma AT:Aug 1 2 35 0 20 25 0:=matrix_leaf (by decide)
abbrev qwR:=y AT qv4
lemma ZH:Aug 1 6 70 0 186 39 0:=matrix_leaf (by decide)
abbrev qwS:=e (c qsI (c (c xV fN) ptW)) (d ZH (d ZH ZH))
abbrev qwT:=c e5 e5
abbrev qwU:=c (c (B 1 Db poN) (h gZ hE)) (h AF (c hE hE))
abbrev qwV:=o (e (t (E 1 qs8 iH) IG) (c (c Yg e5) qwT)) (r qwU qwU)
abbrev qwW:=B 4 qwV qwV
abbrev qwX:=B 8 qwW qwW
abbrev roE:=C 32 (D 11 (A 16 qwN qwN) (D 11 (d ZG (d ZG ZG)) (D 6 (E 5 AS (E 5 AS (E 5 AS (E 5 AS (D 5 AS (D 5 (d qwO qwO) (l (l (c (p vN EK) h0) (g qwP qwP)) (D 2 qwQ qwR)))))))) (n qwS qwS)))) (A 16 qwX qwX)
lemma roF:Aug 1 5 35 0 35 28 0:=matrix_leaf (by decide)
abbrev qwY:=h ZC (h t6 (h t6 (h t6 (d roF (h IC (h IC t4))))))
lemma roG:Aug 1 5 35 0 25 30 0:=matrix_leaf (by decide)
lemma ZI:Aug 1 5 35 0 80 19 0:=matrix_leaf (by decide)
abbrev qwZ:=l zA t0
abbrev qw0:=v (e (g FD kL) Y8) (j qwZ qwZ)
abbrev qw1:=G 1 pvT (E 1 jM Wb)
abbrev qw2:=l sY t0
abbrev qw3:=G 2 rV (F 1 Ui Ui)
lemma roH:Aug 1 5 35 0 50 25 0:=matrix_leaf (by decide)
abbrev qw4:=B 14 (B 14 qw0 (C 7 (A 4 (D 2 (c (E 1 C6 d7) f0) (S 0 qgB mE)) (l qw1 qw1)) (E 4 qw2 (l (l Te qw3) (B 2 zO (g DX DX)))))) (B 7 qw0 (o (x roH qv5) (o (f Zc qwQ) (D 2 Zc qwR))))
abbrev qw5:=d X4 X4
abbrev qw6:=h qdM (f qw5 qw5)
abbrev IH:=c iF iF
abbrev qw7:=f (f IH IH) (d (h hY ps3) (f oB oB))
lemma roI:Aug 1 3 45 0 30 35 0:=matrix_leaf (by decide)
lemma ZJ:Aug 1 4 22 0 66 0 1:=matrix_leaf (by decide)
abbrev qw8:=O 0 mA (h mR yD)
abbrev ZK:=h (f roI (f AO (d Iz AO))) (c (h Fc (h ZJ (f Fc Fc))) (c (O 0 Nj (d (e bS (u dC dD)) pmE)) (i qw8 qw8)))
lemma qw9:Aug 1 2 45 0 40 25 0:=matrix_leaf (by decide)
abbrev ZL:=h qw9 (c yT PM)
abbrev ZM:=S 0 fO hB
abbrev qxA:=e ZM ZM
abbrev qxB:=i (p (O 0 u1 nT) k6) qxA
abbrev ZN:=i hN uQ
lemma ZO:Aug 1 4 11 0 22 0 2:=matrix_leaf (by decide)
abbrev t7:=d ZO ZO
abbrev qxC:=l (c MO t7) (t hV hV)
abbrev qxD:=h pR yC
abbrev qxE:=G 3 qxD WK
lemma roJ:Aug 1 5 22 0 44 0 3:=matrix_leaf (by decide)
abbrev ZP:=c Cu cP
lemma roK:Aug 1 3 23 0 18 17 0:=matrix_leaf (by decide)
lemma qxF:Aug 1 2 23 0 28 9 0:=matrix_leaf (by decide)
abbrev qxG:=c E9 NU
lemma roL:Aug 1 5 45 0 70 31 0:=matrix_leaf (by decide)
abbrev qxH:=l yU psQ
lemma qxI:Aug 1 9 45 0 270 0 3:=matrix_leaf (by decide)
abbrev qxJ:=h oD (f oD oD)
lemma qxK:Aug 1 2 23 0 32 7 0:=matrix_leaf (by decide)
abbrev ZQ:=c eX (f qxK qxK)
lemma qxL:Aug 1 2 24 0 12 18 0:=matrix_leaf (by decide)
abbrev qxM:=f qxL (f rd4 rd5)
abbrev qxN:=F 40 (F 35 (C 35 (D 5 (d (e t4 (h IC (e t4 t4))) qwY) (x qwY (e (x roG (j (g zC QS) qsH)) (d ZI (d ZI ZI))))) qw4) (e qw4 (c (d qw6 qw6) (f qw7 qw7)))) (C 35 (D 5 (d ZK ZK) (x ZK (x (e ZL (h qw9 (e ZL ZL))) (k (g qxB qxB) (k (e (u rV (i Fj Fj)) (e Ak Ak)) (i ZN qxA)))))) (f (B 15 (E 14 (q qxC qxC) (A 7 (k (G 2 (y pR (O 0 Nd mK)) WL) qxE) (A 4 qxE qd7))) (w (D 5 (m (g PK Ej) (k Fb (k f1 i2))) (k (B 2 roJ (g ZP ZP)) (m roK (k (f fE fE) Ph)))) (x (h (c (c c4 prR) (f qxF qxF)) qxG) (x roL (m (g q9 Nt) qxH))))) (f (d (d qxI qxI) qxJ) (d (h ZQ (h ZQ (h ZQ (c (c bL lT) qxM)))) qxJ))))
abbrev qxO:=u cL qZ
abbrev ZR:=k (c (F 1 qxO qxO) (Y 9 0 0 nQ (U gC))) (f (n AF tL) (c gC gC))
lemma roM:Aug 1 5 17 0 34 0 3:=matrix_leaf (by decide)
abbrev qxP:=c p3V G3
abbrev qxQ:=k (o (d roM (h sT Er)) (t qxP qxP)) (e (f tL oB) qwT)
abbrev qxR:=f dW dW
lemma qxS:Aug 1 9 11 0 81 2 0:=matrix_leaf (by decide)
lemma qxT:Aug 1 8 11 0 64 3 0:=matrix_leaf (by decide)
lemma kM:Aug 1 5 9 0 25 4 0:=matrix_leaf (by decide)
abbrev qxU:=d kM kM
abbrev qxV:=i v6 cP
abbrev qxW:=F 1 m8 qxV
abbrev qxX:=F 1 (F 1 qxW qxW) (e (e fB pz0) Zl)
abbrev qxY:=h AT (h AT (h AT (c Rd bN)))
abbrev qxZ:=k (r c2 c2) (o kL (r kL kL))
abbrev qx0:=F 10 (s (F 2 (i (e qxR qxR) (d qxS qxS)) (F 2 (d qxT qxT) (F 2 qxU (F 2 eB NB)))) qxX) (w (w qxY qxZ) (w (h AT qxY) qxZ))
lemma II:Aug 1 3 45 0 33 34 0:=matrix_leaf (by decide)
lemma roN:Aug 1 3 22 0 22 0 2:=matrix_leaf (by decide)
abbrev qx1:=f P5 poB
abbrev qx2:=q II (g (D 2 roN pJ2) (c qqO qx1))
lemma roO:Aug 1 3 21 0 39 8 0:=matrix_leaf (by decide)
abbrev qx3:=c pB9 pB9
lemma ZS:Aug 1 6 45 0 204 11 0:=matrix_leaf (by decide)
abbrev qx4:=h (c (f roO Cd) (c qx3 qx3)) (d ZS (d ZS ZS))
abbrev IJ:=d rdG M9
abbrev qx5:=g IJ (g (c dD aT) NF)
lemma qx6:Aug 1 9 45 0 288 13 0:=matrix_leaf (by decide)
abbrev qx7:=d qx6 qx6
lemma qx8:Aug 1 2 45 0 26 32 0:=matrix_leaf (by decide)
abbrev AU:=g bX (g dW wY)
abbrev ZT:=E 1 qx8 AU
abbrev qx9:=j (e (r qx5 qx5) qx7) (e (o ZT (r ZT ZT)) qx7)
abbrev roP:=F 560 (D 225 qwJ (B 150 roE qwI)) (D 315 qwJ (B 200 qxN (B 115 (F 25 (B 30 (F 15 (w (w (E 5 t4 (k W8 (q Iw tL))) ZR) qxQ) (C 10 qxQ (w ZR ZR))) (B 15 qx0 qx0)) (B 10 (C 9 (e (j qx2 (q II (n II (l mX (l l9 f6))))) qx4) (e (v qx2 (E 6 II (k (g (c (f MK vY) gD) (B 1 p8 f2)) (k (p rV Te) (f i2 poB))))) qx4)) (x qx9 qx9))) qxN)))
abbrev qyA:=c sL sL
abbrev qyB:=t IG IG
abbrev qyC:=z (j (d IF (c (c T0 uW) qyA)) qwK) (o qyB qyB)
abbrev qyD:=B 7 qyC qyC
abbrev qyE:=B 14 qyD qyD
lemma roQ:Aug 1 14 70 0 196 56 0:=matrix_leaf (by decide)
abbrev qyF:=j Zt Zt
lemma roR:Aug 1 14 35 0 98 28 0:=matrix_leaf (by decide)
abbrev qyG:=z qw2 (o IA IA)
lemma roS:Aug 1 7 18 0 0 0 7:=matrix_leaf (by decide)
lemma roT:Aug 1 7 18 0 0 18 0:=matrix_leaf (by decide)
abbrev qyH:=c (p mW ptU) (d roS roT)
abbrev qyI:=d qyG qyH
abbrev qyJ:=B 14 (B 7 roR (z qtB (o Iu Iu))) (C 7 qyI qyI)
lemma qyK:Aug 1 7 35 0 49 28 0:=matrix_leaf (by decide)
abbrev qyL:=d (B 7 qyK qyG) (d qyK qyH)
abbrev qyM:=C 7 qyL qyL
abbrev qyN:=B 14 qyM qyM
abbrev qyO:=i (O 0 d2 gM) (i j8 j8)
abbrev ZU:=d IE IE
lemma roU:Aug 1 4 35 0 8 33 0:=matrix_leaf (by decide)
abbrev qyP:=l y8 (g zE zE)
lemma ZV:Aug 1 7 35 0 91 22 0:=matrix_leaf (by decide)
abbrev qyQ:=e (E 4 ZU (B 4 roU (o qyP qyP))) (d ZV (d ZV ZV))
lemma ZW:Aug 1 3 35 0 24 27 0:=matrix_leaf (by decide)
lemma roV:Aug 1 3 35 0 48 19 0:=matrix_leaf (by decide)
abbrev qyR:=m ZW (m ZW (q ZW (q roV (c pvR b1))))
lemma roW:Aug 1 7 35 0 77 24 0:=matrix_leaf (by decide)
abbrev qyS:=e (q qyR qyR) (d roW (h Iv (f qvR (d Iv Iv))))
lemma ZX:Aug 1 3 35 0 75 10 0:=matrix_leaf (by decide)
abbrev qyT:=f ZX (d ZX ZX)
abbrev ZY:=e (m quX (f Zm Zd)) (f qyT qyT)
lemma roX:Aug 1 6 35 0 105 0 3:=matrix_leaf (by decide)
abbrev qyU:=d roX (e ID ZF)
abbrev qyV:=D 10 (d ZY (e qyU qyU)) (x ZY (x reO ZY))
abbrev qyW:=B 30 (B 12 (B 8 (s (e (g qyO qyO) Ze) (e (j L2 (e (g (c poZ bM) CW) L2)) Ze)) (z qyQ qyQ)) (v qyS qyS)) (C 15 qyV qyV)
lemma qyX:Aug 1 10 70 0 390 31 0:=matrix_leaf (by decide)
lemma qyY:Aug 1 5 70 0 280 14 0:=matrix_leaf (by decide)
abbrev qyZ:=e quZ qvW
abbrev ZZ:=A 5 qyZ qyZ
abbrev qy0:=l (e pr7 pr7) (F 2 (i Dc Dc) (h OB WM))
abbrev qy1:=B 2 qy0 qy0
lemma roY:Aug 1 9 46 0 234 20 0:=matrix_leaf (by decide)
abbrev Z0:=g g9 g9
abbrev Z1:=y NS Z0
abbrev qy2:=d D8 (c AM Ay)
lemma t8:Aug 1 11 18 0 77 11 0:=matrix_leaf (by decide)
abbrev qy3:=r e4 e4
abbrev qy4:=F 2 aT NB
abbrev qy5:=p uP DQ
lemma roZ:Aug 1 9 12 0 36 8 0:=matrix_leaf (by decide)
lemma ro0:Aug 1 9 12 0 36 0 6:=matrix_leaf (by decide)
abbrev Z2:=d roZ ro0
lemma Z3:Aug 1 9 11 0 55 0 4:=matrix_leaf (by decide)
abbrev qy6:=d Z3 Z3
abbrev qy7:=i DM cR
abbrev qy8:=o (c psX Z2) (l qy6 (F 1 qy7 qy7))
abbrev qy9:=A 4 (s (B 2 (d t8 t8) (F 2 psA (i qy3 ps6))) (d (F 1 (F 2 nV qy4) (i qxV nV)) (i (c NZ (d plB plB)) (e qy5 qy5)))) (B 2 qy8 qy8)
abbrev qzA:=C 18 (E 9 (A 4 qy1 qy1) (d (B 9 roY (A 9 (c AM Eh) (A 9 poH (w (D 2 Z1 Z1) (q Z1 (q re8 poP)))))) (c qy2 qy2))) (B 9 qy9 qy9)
abbrev qzB:=F 35 qzA qzA
lemma IK:Aug 1 3 23 0 30 13 0:=matrix_leaf (by decide)
abbrev qzC:=d IK IK
lemma ro1:Aug 1 4 12 0 16 8 0:=matrix_leaf (by decide)
abbrev qzD:=e (m IK (q IK (c LM bU))) (d NG (d NG NG))
lemma IL:Aug 1 9 9 0 72 0 1:=matrix_leaf (by decide)
abbrev qzE:=f tZ tZ
abbrev qzF:=O 0 h6 pmN
abbrev IM:=d xE xE
abbrev qzG:=k (n AJ (n AJ pvE)) (d (c xN Lg) (c IM cZ))
abbrev qzH:=B 14 (F 6 (e (o (f qzC qzC) (l (f eL eL) (B 2 ro1 (r BZ BZ)))) (d D8 (d D8 D8))) (j qzD qzD)) (C 12 (h (y (c h2 VL) (g x9 (c e4 bG))) (c (i (O 0 pn2 (H 0 OD OD)) (a 0 IL (d IL (d IL IL)))) (h (f qzE qzE) (c qzF qzF)))) (v qzG qzG))
abbrev qzI:=C 12 (D 6 (n qt2 (e qv8 (f ZU ZU))) Ix) (D 6 Ix Ix)
abbrev qzJ:=D 265 (D 110 (D 119 (A 28 qyE qyE) (D 56 (B 42 (B 21 roQ (C 12 (k (k YF (c pvH eI)) (k (c (i Em Em) eI) (c (s On hN) eI))) (A 6 qyF qyF))) (A 21 qyJ qyJ)) (A 28 qyN qyN))) (A 55 qyW qyW)) (B 160 (B 70 (C 20 (C 10 (x qyX (x qyX (e qvN (d qyY qyY)))) ZZ) (C 10 ZZ ZZ)) qzB) (B 70 (F 46 (F 22 qzH qzH) (F 23 qzI qzI)) qzB))
lemma rwT:Aug 70 91 158 3175 0 0 0:=L 2130 rn0 (D 1100 roP (F 550 qzJ qzJ))
abbrev qzK:=c tF bW
abbrev qzL:=c qzK qzK
abbrev Z4:=g qzL (g hR (S 0 (f KU kT) g5))
abbrev AV:=t Z4 Z4
lemma ro2:Aug 1 2 90 0 53 64 0:=matrix_leaf (by decide)
lemma ro3:Aug 1 2 5 1 5 0 0:=matrix_leaf (by decide)
lemma ro4:Aug 1 2 5 0 6 2 0:=matrix_leaf (by decide)
abbrev qzM:=c (c cU lT) (c (c BJ eZ) lT)
lemma qzN:Aug 1 2 23 0 30 8 0:=matrix_leaf (by decide)
abbrev IN:=c eX (f qzN qzN)
lemma qzO:Aug 1 4 45 0 128 13 0:=matrix_leaf (by decide)
lemma qzP:Aug 1 2 45 0 64 13 0:=matrix_leaf (by decide)
abbrev qzQ:=p FO bB
abbrev qzR:=c (c Qf aD) aX
abbrev qzS:=g l9 qzR
abbrev qzT:=f yW yW
abbrev Z5:=l (c fR l9) psQ
abbrev Z6:=g w4 NE
abbrev qzU:=D 2 Z6 Z6
lemma qzV:Aug 1 11 35 0 231 14 0:=matrix_leaf (by decide)
abbrev qzW:=h Zn qt7
abbrev qzX:=h Zn qzW
lemma qzY:Aug 1 23 35 0 483 14 0:=matrix_leaf (by decide)
lemma ro5:Aug 1 8 22 0 88 11 0:=matrix_leaf (by decide)
abbrev qzZ:=H 0 h7 h7
abbrev qz0:=d j5 j5
abbrev qz1:=f qz0 qz0
abbrev qz2:=F 2 m8 qy4
abbrev qz3:=l NP qz2
abbrev Z7:=B 2 qz3 qz3
abbrev qz4:=c qhU psZ
lemma Z8:Aug 1 2 45 0 24 33 0:=matrix_leaf (by decide)
lemma Z9:Aug 1 2 45 1 44 0 0:=matrix_leaf (by decide)
lemma ro6:Aug 1 2 45 0 45 23 0:=matrix_leaf (by decide)
lemma qz5:Aug 1 2 45 0 66 12 0:=matrix_leaf (by decide)
abbrev qz6:=g hR (S 0 KQ g5)
abbrev qz7:=j (c (t Z8 (f Z9 ro6)) qzM) (m (c IN (f qz5 qz5)) (Y 48 2 1 (g (g bX Nt) AU) (U (g qzL qz6))))
abbrev qz8:=z qz7 qz7
abbrev qz9:=f E6 E6
lemma qAA:Aug 1 2 45 0 28 31 0:=matrix_leaf (by decide)
abbrev qAB:=c cA bV
abbrev qAC:=f (k (c qz9 qz9) (k t7 (c fI DF))) (h qAA (h qAA (c bX qAB)))
abbrev qAD:=q qAC qAC
abbrev IP:=g bX Ej
abbrev IQ:=g IP (g bX Od)
abbrev qAE:=D 2 IQ IQ
lemma qAF:Aug 1 2 45 0 70 10 0:=matrix_leaf (by decide)
abbrev paA:=c (f qAF qAF) E3
lemma ro7:Aug 1 2 90 0 24 78 0:=matrix_leaf (by decide)
abbrev qAG:=g IJ (E 1 rd1 (g N5 (h KU g5)))
abbrev qAH:=c dM pt2
abbrev qAI:=m IQ (E 1 IQ (g (c qAH qAH) (g (f hR eX) (c (p Ew prN) pt2))))
abbrev qAJ:=w qAI (E 5 paA qAI)
lemma ro8:Aug 1 4 45 0 92 22 0:=matrix_leaf (by decide)
abbrev qAK:=g MJ (c pCB hP)
abbrev qAL:=B 1 ZO (g dD poO)
abbrev qAM:=g qAK (c qAL p7W)
abbrev qAN:=E 4 ro8 (D 2 qAM qAM)
abbrev qAO:=z qAN qAN
abbrev qAP:=e (g fH i7) (c v4 ppU)
lemma qAQ:Aug 1 14 45 0 154 34 0:=matrix_leaf (by decide)
abbrev qAR:=f Hr Hr
abbrev qAS:=c qAR Al
abbrev IR:=c (H 1 qH Mb) L9
abbrev qAT:=r IR IR
abbrev qAU:=e OA (h nD py0)
abbrev qAV:=F 17 (C 8 qAO qAO) (C 10 (d (A 4 (j (e bX E7) (e (g (r fH fH) DG) E7)) (o qAP qAP)) (d qAQ qAQ)) (A 5 (z (h qAK (c qAS qAS)) (l qAT qAT)) (s (B 1 qAU qAU) (i (m ppQ (G 2 yV pJM)) (i QY QY)))))
lemma AW:Aug 1 2 45 0 20 35 0:=matrix_leaf (by decide)
abbrev AX:=c r9 bV
abbrev qAW:=h AW (f AW (c bX AX))
lemma qAX:Aug 1 5 45 0 95 26 0:=matrix_leaf (by decide)
lemma paB:Aug 1 4 11 0 33 0 1:=matrix_leaf (by decide)
abbrev t9:=d paB paB
abbrev paC:=d paB t9
lemma ro9:Aug 1 4 45 0 20 40 0:=matrix_leaf (by decide)
abbrev qAY:=k MR Ph
abbrev paD:=C 7 (h qAW (d (c (c (h i8 pn2) pq2) (c CM CM)) (d qAX qAX))) (E 5 (g (c (c Rc qzZ) paC) (g paC (c (O 0 fW Dk) Em))) (x ro9 (k (g PW PW) qAY)))
abbrev IT:=d dK dK
abbrev qAZ:=r PX PX
lemma rpA:Aug 1 2 8 1 4 3 0:=matrix_leaf (by decide)
abbrev qA0:=e q6 pwU
lemma qA1:Aug 1 3 45 0 78 19 0:=matrix_leaf (by decide)
abbrev qA2:=r PG PG
abbrev IU:=o (d qA1 qA1) qA2
abbrev qA3:=o IU IU
abbrev qA4:=z qA3 qA3
abbrev qA5:=B 2 IU IU
abbrev qA6:=f OT OT
abbrev qA7:=e mV (h cH psF)
lemma rpB:Aug 1 6 15 0 0 0 6:=matrix_leaf (by decide)
abbrev qA8:=s (e cI psF) (e (e pvK jW) (d rfD rpB))
abbrev paE:=h q2 yT
abbrev paF:=e (g paE (c (p Qf q1) sI)) qvC
lemma qA9:Aug 1 28 45 0 252 36 0:=matrix_leaf (by decide)
abbrev IV:=c gY gY
abbrev qBA:=l cA Z0
abbrev qBB:=l (c E6 E6) qBA
abbrev qBC:=z (c (c IV i5) (h N4 Nu)) (o qBB qBB)
lemma rpC:Aug 1 14 45 0 126 36 0:=matrix_leaf (by decide)
abbrev paG:=r IP IP
abbrev qBD:=B 7 (z qBC qBC) (B 7 rpC (z (o IP paG) (o paG paG)))
lemma qBE:Aug 1 6 22 0 36 16 0:=matrix_leaf (by decide)
abbrev qBF:=c kW dD
abbrev qBG:=i (f PH Xf) Dc
lemma qBH:Aug 1 12 14 0 28 0 10:=matrix_leaf (by decide)
abbrev qBI:=e (E 1 NS P1) psI
lemma IW:Aug 1 2 45 0 42 24 0:=matrix_leaf (by decide)
lemma rpD:Aug 1 4 22 0 0 22 0:=matrix_leaf (by decide)
abbrev qBJ:=d pnB pnC
lemma paH:Aug 1 3 45 0 15 40 0:=matrix_leaf (by decide)
abbrev paI:=d paH qxG
lemma paJ:Aug 1 3 45 0 75 20 0:=matrix_leaf (by decide)
lemma rpE:Aug 1 3 23 0 9 20 0:=matrix_leaf (by decide)
abbrev qBK:=k aL psK
abbrev qBL:=n rpE qBK
lemma paK:Aug 1 2 45 0 10 40 0:=matrix_leaf (by decide)
lemma qBM:Aug 1 3 45 0 21 38 0:=matrix_leaf (by decide)
abbrev paL:=l prG pt0
lemma rpF:Aug 1 3 45 0 84 17 0:=matrix_leaf (by decide)
abbrev qBN:=e (t AW AU) (h AW (h AW qAW))
abbrev qBO:=B 2 (j (q qBM (n qBM paL)) (f paL (f rpF (c (c Pa (d Ln Ln)) qd9)))) (B 1 qBN qBN)
abbrev paM:=h vV iF
abbrev IX:=i paM AH
abbrev qBP:=d (j (f p6 p6) (m psU Nx)) IX
abbrev qBQ:=q (d rdQ (d psT psT)) qBP
abbrev qBR:=y rI (g DT DT)
abbrev qBS:=d IX IX
abbrev qBT:=l yT qBA
abbrev qBU:=g (S 0 d3 cA) hV
abbrev qBV:=c Ab dO
abbrev qBW:=g (c dG qBV) (E 1 px4 px5)
abbrev qBX:=t qBW qBW
lemma paN:Aug 1 7 45 0 105 30 0:=matrix_leaf (by decide)
abbrev qBY:=d paN paN
lemma qBZ:Aug 1 5 21 0 70 7 0:=matrix_leaf (by decide)
lemma rpG:Aug 1 6 21 0 21 0 5:=matrix_leaf (by decide)
abbrev qB0:=e KI (e KI KI)
abbrev qB1:=d lK lK
abbrev qB2:=h n2 (Z 20 0 0 (U (V (U pmN))) (V (U qB1)))
abbrev qB3:=i qB2 qB2
abbrev qB4:=C 15 (A 6 (F 2 qBQ (f (d (o (c prT prT) qBR) IX) qBS)) (s qBQ (f qBP qBS))) (d (z (B 7 (z (c (c (h i8 qtE) fX) (c i5 i5)) (o qBT qBT)) (z (l prG psO) (o qBU qBU))) (o qBX qBX)) (e (d paN (d qBY qBY)) (c (h qBZ (h qBZ (d rpG (d qB0 qB0)))) (c qB3 qB3))))
abbrev paO:=d MP IT
abbrev qB5:=O 0 (f EW yI) paO
abbrev qB6:=F 1 qB5 qB5
abbrev paP:=d FI FI
abbrev qB7:=d FI paP
abbrev qB8:=i (f qiB (d XJ XJ)) (d qB7 qB7)
abbrev paQ:=d FI (d paP paP)
abbrev qB9:=d (e (p c9 puE) Qm) (d Qh Qh)
abbrev qCA:=F 1 qB9 qB9
abbrev qCB:=d NC NC
abbrev qCC:=h zI hA
abbrev qCD:=i h3 h3
abbrev paR:=p cY qCD
abbrev qCE:=B 2 (j (f qCB qCB) (m NC qAY)) (c (i (B 1 qCC qCC) (f FA FA)) (d paR paR))
abbrev qCF:=D 5 qCE qCE
lemma rpH:Aug 1 3 45 0 36 33 0:=matrix_leaf (by decide)
lemma rpI:Aug 1 3 24 0 42 10 0:=matrix_leaf (by decide)
abbrev paS:=f rpH (c (f oQ (d Av oQ)) (f rpI qxM))
abbrev qCG:=g cA wY
abbrev paT:=e eX (e eX eX)
abbrev qCH:=e paT paT
lemma qCI:Aug 1 14 23 0 56 19 0:=matrix_leaf (by decide)
lemma rpJ:Aug 1 11 14 0 33 11 0:=matrix_leaf (by decide)
abbrev qCJ:=h (D 2 Ev (g wH wH)) p3
abbrev qCK:=B 14 (o (q paS (q paH (n paH (k Fa qBK)))) (h (y paK (D 2 paK (g PI qCG))) (f paS paS))) (B 14 (c (e eX qCH) (d qCI qCI)) (A 7 (s (B 4 rpJ (o qBR (g pB1 pB1))) (j pDD (e P9 Ns))) (F 4 (e (m xC (m xC P9)) Rq) (o qCJ qCJ))))
abbrev qCL:=B 38 (F 20 (C 9 (D 6 (l qB6 qB6) (k qB8 qB8)) (D 4 (c (i (E 5 kM (O 0 sO plJ)) paQ) (i paQ paQ)) (l qCA qCA))) (F 10 qCF qCF)) (C 19 qCK qCK)
abbrev qCM:=h prM c4
abbrev qCN:=O 0 PH V0
lemma rpK:Aug 1 4 23 0 52 10 0:=matrix_leaf (by decide)
abbrev qCO:=h DM yE
abbrev qCP:=y rpK (l (u qV pB5) (F 1 qCO qCO))
abbrev qCQ:=A 4 (F 2 (F 2 Ur (h (t qCM qCM) (f t7 t7))) (o (d OX OX) (g qCN qCN))) (o qCP qCP)
abbrev qCR:=g bX hV
abbrev qCS:=r qCR qCR
lemma rpL:Aug 1 3 90 0 147 41 0:=matrix_leaf (by decide)
lemma rpM:Aug 1 5 45 0 35 38 0:=matrix_leaf (by decide)
lemma rpN:Aug 1 5 23 0 0 0 5:=matrix_leaf (by decide)
lemma rpO:Aug 1 5 23 0 0 23 0:=matrix_leaf (by decide)
abbrev qCT:=x rpM (d (j (g (S 0 dH cA) Ej) paL) (c (c jK W2) (d rpN rpO)))
abbrev paU:=H 0 pAG pAG
lemma rpP:Aug 1 5 23 0 50 13 0:=matrix_leaf (by decide)
abbrev qCU:=A 5 (c (f sE (d sE (d sE oT))) (p (d o8 (d KB KB)) paU)) (D 5 rpP (c (A 5 (d cM cM) sO) pw4))
abbrev qCV:=B 27 (A 8 qCQ qCQ) (E 20 (q (l qCS qCS) (m rpL (c (k yR qBL) paI))) (A 10 (w qCT qCT) (w qCU qCU)))
abbrev qCW:=d CT (d CT nJ)
abbrev paV:=d OC fY
abbrev qCX:=f (n OC x3) paV
abbrev qCY:=B 1 OC (g jH qhL)
abbrev qCZ:=o qCW (t qCY qCY)
abbrev paW:=g yS hV
lemma qC0:Aug 1 5 45 0 140 17 0:=matrix_leaf (by decide)
abbrev qC1:=r paW paW
abbrev qC2:=h EP (f EP (f mY b7))
lemma rpQ:Aug 1 15 24 0 120 16 0:=matrix_leaf (by decide)
abbrev qC3:=e pxR pxR
lemma paX:Aug 1 7 45 0 91 32 0:=matrix_leaf (by decide)
abbrev qC4:=d paX paX
lemma qC5:Aug 1 5 45 0 160 13 0:=matrix_leaf (by decide)
abbrev qC6:=e (r AU AU) (d qC5 qC5)
abbrev qC7:=B 2 qC6 qC6
abbrev qC8:=A 15 (x (A 5 (F 2 (j qCW qCX) qCZ) (s qCZ (e qCX (f paV paV)))) (d (z (e paW (d qC0 qC0)) (o qC1 qC1)) (c (i qC2 (h EP qC2)) (d rpQ (i qC3 qC3))))) (D 8 (D 7 (d qC4 qC4) (B 7 paX (d (z Z5 qzU) (c (c nL (i Dz Dz)) (c D6 P6))))) (B 4 qC7 qC7))
abbrev paY:=C 146 (A 77 qCL qCL) (D 60 (D 43 qCV qCV) (D 30 qC8 qC8))
abbrev rpR:=D 600 (B 300 (B 117 (F 66 (B 33 qAV qAV) (B 33 (F 19 (C 7 paD paD) (C 12 paD (A 6 (z (l Ur (F 2 IT (O 0 pm1 yC))) (l qAZ qAZ)) (s (o (d (g dK (h rpA UR)) p5I) (B 1 qA0 qA0)) (e (m (f eW eW) (l pwN (T 2 qI O7))) (d prK prK)))))) (F 17 (B 8 qA4 qA4) (C 9 (z qA5 qA5) (A 6 (i (h (q SI (g (l yJ u4) (u c9 xP))) (e qA6 qA6)) (d qA7 qA7)) (n qA8 qA8)))))) (C 52 (A 32 (B 30 (d (r (r paF paF) (e paF qvE)) (d qA9 qA9)) (C 15 qBD qBD)) (C 16 (B 9 (A 4 (j (d qBE (d qBE (c n3 Tx))) (l (h qBF (h uV (c RD (f dD dD)))) (F 1 qBG qBG))) (F 2 (o (c IT IT) (h (r f4 f4) (c Nj Nj))) (B 2 (d qBH qBH) (F 1 qBI qBI)))) (n (j (m IW (m IW (m IW (k (d rpD rf7) (k DH DZ))))) (m IW (k qBJ (k Xu n6)))) (e (j paI (m paJ (k (c DE DE) qBL))) (e (f paJ (f paK (c yS qAB))) (h paJ paI))))) (D 8 qBO qBO))) (A 26 qB4 qB4))) paY) (B 300 paY paY)
lemma qC9:Aug 1 11 45 0 99 36 0:=matrix_leaf (by decide)
abbrev IY:=c (S 0 yJ yJ) xP
lemma rpS:Aug 1 6 22 0 22 0 5:=matrix_leaf (by decide)
abbrev paZ:=n Wu n6
lemma qDA:Aug 1 11 45 0 132 33 0:=matrix_leaf (by decide)
lemma rpT:Aug 1 3 45 0 27 36 0:=matrix_leaf (by decide)
abbrev qDB:=i D3 D3
abbrev pa0:=p (B 2 iP NB) qDB
lemma AY:Aug 1 6 90 0 246 49 0:=matrix_leaf (by decide)
lemma qDC:Aug 1 2 90 0 126 27 0:=matrix_leaf (by decide)
lemma rpU:Aug 1 2 90 0 54 63 0:=matrix_leaf (by decide)
abbrev qDD:=n AY (n AY (n AY (m (f qDC qDC) (m rpU (g (g mX D2) (g E9 D2))))))
abbrev qDE:=o PG qA2
abbrev qDF:=g paE px5
abbrev pa1:=r qDF qDF
abbrev qDG:=z (o qDE pa1) (o pa1 pa1)
lemma rpV:Aug 1 24 90 0 456 71 0:=matrix_leaf (by decide)
abbrev pa2:=e (l mX psO) (c (c fE fE) yQ)
abbrev qDH:=j pa2 pa2
abbrev qDI:=v qDH qDH
abbrev qDJ:=B 24 (A 9 qDG qDG) (B 24 rpV (A 12 qDI qDI))
abbrev qDK:=c (H 0 nF nI) (H 0 nI nI)
abbrev qDL:=d P5 CG
abbrev qDM:=g Ck (e wY qDL)
lemma rpW:Aug 1 4 45 0 32 37 0:=matrix_leaf (by decide)
abbrev qDN:=c bX PM
abbrev qDO:=A 6 (q (A 4 Ku (c (c (E 4 aR plC) aK) Kt)) (l (c qDK (d Ck Ck)) (B 1 qDM qDM))) (d pUL (h (c pvG pnN) (d rpW (e qDN qDN))))
abbrev qDP:=C 13 qDO qDO
abbrev qDQ:=F 94 (C 42 (v (A 9 (B 9 (d qC9 qC9) (C 9 (f (c MQ (c aL bU)) (T 0 p1H (c IY IY))) (A 5 (B 4 rpS (l SX SX)) (k (u (B 1 NM NM) (h bK Lk)) paZ)))) (B 9 (d qDA qDA) (C 9 (h rpT (c (d w3 E7) (c (u hF hU) Hp))) (A 5 (l pa0 pa0) (k pa0 paZ))))) (j qDD qDD)) qDJ) (C 52 qDJ (C 26 qDP qDP))
lemma rpX:Aug 1 3 90 0 105 55 0:=matrix_leaf (by decide)
abbrev pa3:=g (l Fb (l f1 (g l2 l2))) px0
abbrev qDR:=q pa3 pa3
lemma rpY:Aug 1 11 90 0 165 75 0:=matrix_leaf (by decide)
abbrev qDS:=g yS Ej
abbrev qDT:=j (g qDS qDS) (g (l Fa pt0) (g nO ptS))
lemma rpZ:Aug 1 2 90 0 70 55 0:=matrix_leaf (by decide)
abbrev qDU:=B 10 (C 12 (q rpX pa3) (v qDR qDR)) (B 10 rpY (w qDT (E 5 rpZ qDT)))
abbrev qDV:=c qP OK
abbrev qDW:=e qDV qDV
abbrev qDX:=k (c (f (p KJ (f vI vI)) (f pl2 pl2)) (d qDW qDW)) (k (f lH (d lH (d lH (d lH B5)))) (Z 9 3 0 (U (V (d puU (e OK OK)))) (V (d hO hO))))
abbrev qDY:=v qDX qDX
abbrev pa4:=B 12 qDY qDY
abbrev qDZ:=A 24 pa4 pa4
lemma qD0:Aug 1 2 45 0 48 21 0:=matrix_leaf (by decide)
abbrev pa5:=c c7 jC
lemma rp0:Aug 1 2 44 0 44 0 1:=matrix_leaf (by decide)
abbrev qD1:=r (l (c tO pa5) (t Z9 Z9)) (g (f rp0 pO4) qz6)
abbrev qD2:=m (c oC (f qD0 qD0)) qD1
abbrev qD3:=k (f aL aL) Ph
abbrev qD4:=k (f nO nO) qD3
lemma qD5:Aug 1 3 90 0 90 60 0:=matrix_leaf (by decide)
lemma qD6:Aug 1 6 90 0 180 60 0:=matrix_leaf (by decide)
abbrev IZ:=g PE Nt
abbrev qD7:=y IZ (t IZ IZ)
lemma qD8:Aug 1 6 45 0 126 24 0:=matrix_leaf (by decide)
abbrev qD9:=e oC oC
lemma qEA:Aug 1 4 21 0 42 0 2:=matrix_leaf (by decide)
abbrev qEB:=d qEA qEA
abbrev qEC:=h Z8 (c bX (c dW bV))
abbrev qED:=f (k qEB (c (c fI eU) poQ)) (h Z8 qEC)
abbrev qEE:=D 9 (c (d qD8 qD8) (e oC qD9)) (D 6 qD1 (k qED qED))
lemma rp1:Aug 1 6 45 0 114 26 0:=matrix_leaf (by decide)
abbrev qEF:=e fL fL
abbrev qEG:=n rp1 (k (c qEF qEF) (k psJ (j bV ptZ)))
abbrev qEH:=q qEG qEG
abbrev qEI:=k (f yR yR) (m (d ps4 ps4) qD3)
abbrev I0:=f wB eL
abbrev qEJ:=c I0 I0
lemma rp2:Aug 1 6 12 0 24 8 0:=matrix_leaf (by decide)
abbrev qEK:=e oD oD
abbrev qEL:=C 21 pa4 (B 9 (v qEH qEH) (j (q qEI qEI) (d (k (e qEJ qEJ) (k (e I0 I0) (n rp2 (c rE vT)))) qEK)))
abbrev qEM:=A 45 qEL qEL
lemma rp3:Aug 1 4 90 0 196 41 0:=matrix_leaf (by decide)
abbrev qEN:=g IJ (g t9 (c pE aT))
abbrev qEO:=t qEN qEN
abbrev qEP:=d AY AY
abbrev qEQ:=g yS qCG
lemma qER:Aug 1 6 90 0 318 37 0:=matrix_leaf (by decide)
lemma pa6:Aug 1 11 90 0 363 57 0:=matrix_leaf (by decide)
abbrev qES:=x (e (E 4 rp3 (l qEO qEO)) (d qEP qEP)) (d (e (j (g qEQ qEQ) (g (l Fa (l aL f6)) (g nO D2))) (d qER qER)) (d pa6 (d pa6 pa6)))
lemma qET:Aug 1 6 23 0 114 4 0:=matrix_leaf (by decide)
abbrev qEU:=e qxH (c (h eX Fc) (d qET qET))
abbrev qEV:=c bX (c wM bV)
abbrev qEW:=f qEV qEV
lemma pa7:Aug 1 5 11 0 44 0 1:=matrix_leaf (by decide)
abbrev I1:=d pa7 pa7
abbrev qEX:=g I1 (e P1 (d Cn Cn))
abbrev qEY:=j (n qEU qEU) (m (f qEW qEW) (l (c (d ZP oT) (d I1 I1)) (B 1 qEX qEX)))
abbrev qEZ:=h PJ (f PJ PJ)
lemma rp4:Aug 1 2 45 0 44 23 0:=matrix_leaf (by decide)
abbrev pa8:=y rp4 (l yT (c Li jC))
lemma rp5:Aug 1 3 45 0 66 23 0:=matrix_leaf (by decide)
abbrev qE0:=w (D 2 pa8 pa8) (q pa8 (q rp5 (c (c Lj bU) Lp)))
abbrev qE1:=A 18 (e qEZ qEZ) (C 9 qE0 qE0)
abbrev qE2:=g (g yU NR) (g PY NR)
lemma qE3:Aug 1 3 90 0 213 19 0:=matrix_leaf (by decide)
abbrev qE4:=d qE3 qE3
abbrev qE5:=e qE2 qE4
lemma qE6:Aug 1 6 45 0 24 41 0:=matrix_leaf (by decide)
lemma rp6:Aug 1 6 45 0 90 30 0:=matrix_leaf (by decide)
lemma qE7:Aug 1 6 23 0 24 19 0:=matrix_leaf (by decide)
abbrev pa9:=c paT (d qE7 qE7)
abbrev I2:=h Uq (u cF E1)
abbrev qE8:=k I2 qi0
abbrev qE9:=B 6 pa9 (k (c (G 3 PF Di) I2) qE8)
abbrev qFA:=q (d pa2 pa9) (n pa9 (k (c I2 I2) qE8))
abbrev qFB:=D 12 (B 12 (e (n qE6 (n qE6 qDE)) (d rp6 qEK)) (v qE9 qE9)) (D 6 qFA qFA)
abbrev I3:=D 27 qFB qFB
abbrev qFC:=F 54 I3 I3
abbrev qFD:=f AX AX
abbrev qFE:=e psR (e qFD qFD)
abbrev qFF:=j y0 (g f6 Dw)
abbrev AZ:=i nW xJ
abbrev pbA:=e (e qFF qiS) (c AZ AZ)
abbrev qFG:=A 6 (k (r qFE qFE) pbA) (k pbA pbA)
abbrev pbB:=c (c AX y0) (c y0 y0)
abbrev qFH:=c jP bU
abbrev qFI:=l (g qFH P8) (g P8 P8)
abbrev qFJ:=m pbB qFI
abbrev qFK:=l Az (T 2 b8 qd3)
abbrev qFL:=e qFI (c (c yQ Xt) qiZ)
abbrev qFM:=j qFL qFL
lemma rp7:Aug 1 11 45 0 77 38 0:=matrix_leaf (by decide)
abbrev qFN:=c QE p3
lemma rp8:Aug 1 4 23 0 60 8 0:=matrix_leaf (by decide)
abbrev qFO:=g (f Dx Dx) (B 1 rp8 (g t9 (c Cj dO)))
abbrev pbC:=t qFO qFO
lemma qFP:Aug 1 6 45 0 48 37 0:=matrix_leaf (by decide)
abbrev pbD:=n qFP (n qFP (j (c PE AX) (l (c MO z0) (r hV hV))))
abbrev pbE:=j pbD pbD
abbrev qFQ:=v pbE pbE
abbrev qFR:=C 45 (C 23 (B 11 qFG qFG) (C 12 (w (n qFJ qFJ) (E 5 (e pbB pbB) (A 4 (c (c (c RM b8) Az) (c Az Az)) (l qFK qFK)))) (B 6 qFM qFM))) (A 23 (F 12 (z (B 6 rp7 (j (k (h DD pnD) (m NH qFN)) (k (e yR yR) (m (d NH NH) qFN)))) (o pbC pbC)) qFQ) (F 11 qFQ (w pbE (o pbD pbC))))
lemma pbF:Aug 1 5 90 0 215 47 0:=matrix_leaf (by decide)
abbrev qFS:=A 5 (c (p a3 jE) (c jE jE)) (c plD AK)
abbrev qFT:=d pbF pbF
abbrev qFU:=d qFT qFT
abbrev qFV:=H 0 (i lN KG) vZ
abbrev qFW:=A 9 (d (A 6 qBJ (A 6 Xu (A 6 Oj (j b5 b5)))) (c Lm (c (p EG hO) pp7))) (A 9 (d pnB (d pnC Lm)) (A 4 (L 5 vZ (O 5 aK (x iP pw3))) (l qFV qFV)))
lemma rp9:Aug 1 2 90 0 59 61 0:=matrix_leaf (by decide)
lemma qFX:Aug 1 2 45 0 60 15 0:=matrix_leaf (by decide)
abbrev qFY:=y rp9 (g (Y 29 1 0 IZ (U (f qFX qFX))) (g IJ (g dG (c pwS l1))))
abbrev qFZ:=D 4 qFS (B 2 qFY qFY)
abbrev qF0:=C 9 qFZ qFZ
abbrev qF1:=l (c pVG DH) (l DH pt6)
abbrev qF2:=k nO (k aL i2)
lemma rqA:Aug 1 2 11 0 12 0 1:=matrix_leaf (by decide)
lemma rqB:Aug 1 2 11 0 12 5 0:=matrix_leaf (by decide)
abbrev qF3:=c poO dO
lemma qF4:Aug 1 2 22 0 28 8 0:=matrix_leaf (by decide)
lemma rqC:Aug 1 12 22 0 66 0 9:=matrix_leaf (by decide)
abbrev qF5:=d pnF lQ
abbrev qF6:=e mQ mQ
abbrev qF7:=k (d rqC qCH) (s (h pX (i qF5 paM)) (e paZ qF6))
abbrev qF8:=h t3 qD9
abbrev pbG:=c pO5 NU
abbrev qF9:=m qEC (f (k Fb (k fL i2)) (c a4 qFH))
abbrev pbH:=d rdZ (i c4 (e oT oT))
abbrev qGA:=A 18 (B 6 (z (v (j (c PE (f N4 N4)) qF1) (j qF2 qF2)) (j (g (e hR M3) (E 1 (T 0 (f rqA rqB) g5) (g dG qF3))) (m (c (f qF4 qF4) Nu) qF1))) (j qF7 qF7)) (B 9 (C 9 (e oC (e qF8 qF8)) (v (j qvB pbG) (j pbG pbG))) (j (j qF9 qF9) (k (i pbH pbH) (s pbH (e (c qmM hO) qF6)))))
abbrev pbI:=B 160 qFR qDQ
lemma rwU:Aug 71 90 158 3185 0 0 0:=L 1915 (B 1149 (C 61 (B 45 (C 9 (j (r AV (E 1 ro2 (c (t qx8 (g hR (c (S 0 (f ro3 ro4) aG) g5))) qzM))) (j (c (f IN IN) (d qzO qzO)) (m (c IN (f qzP qzP)) (g (g (c (g bC qzQ) fE) qzS) (g E9 qzS))))) (w (o AV AV) (j AV (y Z4 AV)))) (A 30 (d (C 9 (v (e qzT qzT) (j Z5 (m yW (l (c DG XK) (t NE NE))))) (C 9 (h yW (h yW (c (h pmY Cd) (h qxL (c Ec Ec))))) (w qzU (m Z6 Z5)))) (i (e (d qzV qzV) (e qzW (e qzX qzX))) (d qzY qzY))) (F 15 (F 8 (z (n ro5 (c (s pTL (i vF qzZ)) (p OJ (i qz1 qz1)))) Z7) (z Z7 Z7)) (C 8 (o (D 5 ZE quY) (t qz4 qz4)) (z Zo Zo))))) (B 45 (C 8 qz8 qz8) (C 20 (C 13 (A 6 qAD qAD) (E 5 (D 4 qAE qAE) (D 5 (e paA paA) (D 2 (m ro7 (g (l Fb (l fL f6)) px0)) (g qAG qAG))))) (B 10 qAJ qAJ)))) rpR) (B 985 (B 405 (B 365 qDQ (F 180 (C 87 (E 48 (D 25 qDU qDU) qDZ) (C 39 qDZ (B 18 (B 15 (j qD2 qD2) (v (q (k qD4 qD4) (f (g (g yU psR) (g a4 D2)) (d qD5 qD5))) (B 6 (d qD6 qD6) (k qD7 qD7)))) (C 9 qEE qEE)))) (C 90 qEM qEM))) (F 216 (C 108 (D 63 (D 9 qES qES) (B 45 (A 9 qEY qEY) (B 27 qE1 (B 18 (j (j qE2 qE5) (j qE4 qE5)) qE1)))) (A 54 I3 I3)) (F 108 qFC qFC))) (B 500 (B 250 (B 145 qFR (F 74 (C 36 (C 30 (h (x pbF qFS) (f qFU qFU)) (C 15 qFW qFW)) (C 18 qF0 qF0)) (C 37 qGA qGA))) pbI) (B 250 pbI pbI)))
abbrev pbJ:=k VG (c (i (j cY h4) m3) e9)
lemma rqD:Aug 1 7 9 0 21 6 0:=matrix_leaf (by decide)
abbrev qGB:=e h4 hA
abbrev qGC:=c p5U (c Fi Fi)
abbrev qGD:=m c0 puC
abbrev qGE:=n nN qGD
abbrev pbK:=i qGE AE
abbrev qGF:=t q9 q9
lemma pbL:Aug 1 2 18 1 17 0 0:=matrix_leaf (by decide)
abbrev pbM:=t pbL pbL
lemma qGG:Aug 1 12 18 0 108 9 0:=matrix_leaf (by decide)
lemma I4:Aug 1 5 18 0 35 11 0:=matrix_leaf (by decide)
lemma I5:Aug 1 3 18 0 21 11 0:=matrix_leaf (by decide)
abbrev qGH:=q I5 No
abbrev qGI:=B 11 t8 (B 11 t8 (B 11 t8 (B 11 t8 (v (x I4 (A 5 pQ Ky)) (q qGH qGH)))))
abbrev qGJ:=F 11 qGI qGI
lemma qGK:Aug 1 4 22 0 52 9 0:=matrix_leaf (by decide)
abbrev qGL:=c jR eB
abbrev uA:=e dI (f hD hD)
abbrev I6:=d kM qxU
abbrev qGM:=i lX lX
abbrev qGN:=s qGM (n LX m4)
abbrev qGO:=i (O 2 dT BU) bR
abbrev kN:=h e1 (h e1 QD)
abbrev pbN:=f kN kN
abbrev qGP:=O 0 (d qGO kN) pbN
abbrev qGQ:=l qGP qGP
abbrev qGR:=A 8 (B 6 (l (h (f pl3 pl3) pV0) (o (d qGK qGK) (y prW (g qGL qGL)))) (k (k uA (s I6 qGN)) (c (s I6 P3) (d Z3 qy6)))) (A 4 qGQ qGQ)
abbrev I7:=D 16 qGR qGR
abbrev qGS:=C 32 I7 I7
abbrev uB:=c lR qb3
lemma qGT:Aug 1 2 20 0 30 5 0:=matrix_leaf (by decide)
abbrev qGU:=c (c quH cB) (f qGT qGT)
abbrev kO:=c a5 aS
abbrev kP:=c kO aU
abbrev oF:=g pS gV
abbrev pbO:=l oF (r fA fA)
abbrev I8:=j kP pbO
abbrev pbP:=l dQ n5
abbrev qGV:=j kP pbP
abbrev uC:=c f5 aW
abbrev uD:=c uC eJ
abbrev qGW:=e qGV (e uD uD)
abbrev pbQ:=j qGW qGW
abbrev qGX:=A 12 (F 6 (j (e uB uB) (j (h qGU (c Fu Cd)) I8)) pbQ) (F 6 pbQ pbQ)
abbrev pbR:=g (T 1 cO w4) (c q9 bX)
abbrev qGY:=w (o pbR pbR) (j pbR (l (g dX (c pY aL)) (g mX mX)))
lemma rqE:Aug 1 9 87 0 180 67 0:=matrix_leaf (by decide)
lemma qGZ:Aug 1 5 87 0 165 54 0:=matrix_leaf (by decide)
abbrev qG0:=O 3 cF Mj
abbrev qG1:=c (c qG0 k8) E2
abbrev qG2:=D 9 qGZ (B 9 qGZ (A 6 (c (c (c qG0 o6) E2) (c E2 E2)) (k qG1 qG1)))
abbrev pbS:=C 9 qG2 qG2
abbrev qG3:=B 93 qGX (B 72 qGX (C 36 (C 18 (B 9 qGY (B 9 rqE qGY)) pbS) (C 18 pbS pbS)))
lemma kQ:Aug 1 9 87 0 495 32 0:=matrix_leaf (by decide)
lemma I9:Aug 1 9 21 0 126 0 3:=matrix_leaf (by decide)
abbrev qG4:=d I9 I9
abbrev pbT:=c (A 9 (d I9 qG4) (A 9 poH (i (L 8 o7 (F 4 poF poF)) CJ))) (c (p poG Eh) (c Eh Eh))
abbrev qG5:=B 9 kQ (B 9 kQ (B 9 kQ (B 9 kQ pbT)))
abbrev qG6:=d kQ (d kQ kQ)
abbrev qG7:=d qG6 qG6
abbrev qG8:=B 9 pbT pbT
abbrev qG9:=E 36 (B 9 kQ qG5) (D 18 qG8 qG8)
lemma pbU:Aug 1 19 87 0 608 55 0:=matrix_leaf (by decide)
abbrev qHA:=d pbU pbU
abbrev qHB:=d qHA qHA
abbrev qHC:=C 45 (C 45 (h qG5 (f qG7 qG7)) qG9) (C 45 (d pbU (d qHB qHB)) qG9)
abbrev pbV:=d g6 Ae
lemma qHD:Aug 1 3 22 0 42 8 0:=matrix_leaf (by decide)
abbrev qHE:=d qHD qHD
abbrev qHF:=j qHE (e PR qHE)
abbrev qHG:=d qHF (c NP NP)
abbrev qHH:=c v7 v7
lemma rqF:Aug 1 9 21 0 84 0 5:=matrix_leaf (by decide)
lemma rqG:Aug 1 9 22 0 99 11 0:=matrix_leaf (by decide)
abbrev qHI:=s m8 hX
lemma pbW:Aug 1 5 11 0 15 8 0:=matrix_leaf (by decide)
abbrev qHJ:=f (B 2 My (y SW Mw)) (d pbW (d pbW (d pbW My)))
abbrev qHK:=A 4 (d (j Cd (m pmY pmZ)) (c Ae AM)) (l qHJ qHJ)
abbrev pbX:=D 7 qHK qHK
abbrev qHL:=C 28 (C 14 (D 6 (k (k pbV (s m5 (f puD h0))) qHG) (n (c (p qGB v7) qHH) (k (d rqF (h cK (e Bt Bt))) (n rqG (c qHI (i k5 ps8)))))) pbX) (C 14 pbX pbX)
abbrev qHM:=B 54 qHL qHL
abbrev qHN:=B 108 qHM qHM
abbrev qHO:=u u9 r5
lemma oG:Aug 1 5 9 0 20 5 0:=matrix_leaf (by decide)
abbrev pbY:=d oG pQ
abbrev qHP:=f (G 1 f7 Cu) pbY
abbrev qHQ:=l (h s2 (h iG (h iG qHO))) (F 1 qHP qHP)
abbrev qHR:=e aS As
abbrev qHS:=i p88 qHR
lemma pbZ:Aug 1 3 18 0 24 10 0:=matrix_leaf (by decide)
abbrev qHT:=m pbZ (k o9 BS)
abbrev qHU:=f Pa Pa
lemma qHV:Aug 1 2 19 0 26 6 0:=matrix_leaf (by decide)
abbrev qHW:=f qHV qHV
abbrev kR:=c qHW Fl
abbrev qHX:=h eK gN
abbrev pb0:=h eK qHX
abbrev qHY:=h eK pb0
lemma rqH:Aug 1 2 20 0 14 13 0:=matrix_leaf (by decide)
abbrev qHZ:=h rqH (T 0 aH CL)
abbrev qH0:=t CD fD
abbrev qH1:=g qH0 G1
abbrev qH2:=l (g qrU (p (B 1 CU v6) qDB)) (Y 8 0 2 Hi (U qH1))
abbrev qH3:=q (m (e kR kR) (l (c pwN pxP) (l rY (g O9 O9)))) (n (c qHY (e qHZ qHZ)) qH2)
abbrev qH4:=B 12 (A 5 (o qHQ qHQ) (n (F 1 qHS qHS) (i (e qHT (h pbZ (c qHU qHU))) (i uA uA)))) (v qH3 qH3)
abbrev qH5:=p Pv puA
abbrev qH6:=d e1 e1
abbrev pb1:=f qH6 qH6
abbrev qH7:=i pb1 kJ
abbrev qH8:=p AH (i Ek Ek)
abbrev qH9:=d (k (d Ce (d Ce Ce)) (i qh4 (d H1 Fp))) qH8
abbrev qIA:=B 6 (n (e qH5 qH5) (s (i qH7 qH7) (e qHT (c kN kN)))) (j qH9 qH9)
abbrev qIB:=s m7 hX
lemma pb2:Aug 1 4 9 0 24 3 0:=matrix_leaf (by decide)
abbrev qIC:=i (d pb2 pb2) ps5
abbrev qID:=i d6 AH
abbrev qIE:=c (i d6 EY) qID
abbrev qIF:=c (i (G 3 nT hN) kJ) uA
abbrev qIG:=q (d (c qIB qIC) qIE) (d qIF qIE)
abbrev qIH:=D 6 qIG qIG
lemma Ja:Aug 1 6 18 0 36 0 4:=matrix_leaf (by decide)
abbrev pb3:=m oS mT
abbrev pb4:=F 6 psA (v pk0 (G 3 pb3 Du))
abbrev A0:=h jX gK
abbrev pb5:=e hY hY
abbrev pb6:=d zO pb5
abbrev qII:=H 15 (B 6 (B 6 (e BA (d Ja Ja)) pb4) (d pb4 (e RB (d Ja (e bN (Y 9 0 0 bN (U jY))))))) (B 6 (B 9 (e A0 pCT) (s (B 6 pmQ (v Kb (G 3 m4 (s b3 b5)))) (n MS plA))) (d pb4 (e (f AR AR) (h AR (h rF pb6)))))
abbrev Jb:=e Li (d pkL pkL)
abbrev qIJ:=D 5 (B 2 Jb Jb) (E 5 m6 (E 5 m6 (E 5 m6 (E 5 m6 (D 5 m6 (x m6 (A 5 aM (F 5 rQ pmB))))))))
abbrev qIK:=F 9 qIJ qIJ
lemma pb7:Aug 1 5 18 0 25 13 0:=matrix_leaf (by decide)
abbrev pb8:=d pb7 (c Dj jK)
abbrev qIL:=d pb7 (d pb7 pb8)
lemma rqI:Aug 1 5 36 0 50 26 0:=matrix_leaf (by decide)
abbrev qIM:=g t0 Ih
abbrev A1:=i e9 e9
abbrev qIN:=e qAL (p hQ LS)
abbrev qIO:=F 1 qIN qIN
lemma qIP:Aug 1 10 18 0 60 12 0:=matrix_leaf (by decide)
lemma pb9:Aug 1 5 9 0 36 0 1:=matrix_leaf (by decide)
abbrev pcA:=d pb9 (d pb9 pb9)
abbrev pcB:=f I5 (c nB aA)
abbrev pcC:=f oG (d oG pbY)
abbrev qIQ:=h oG pcC
abbrev pcD:=d MS e9
abbrev qIR:=f (d plA pcD) (d MS (d e9 e9))
abbrev qIS:=n (c qIC Z2) (m (c PU Cg) (c (G 3 uQ Di) N7))
abbrev pcE:=i dF AH
abbrev qIT:=H 0 (d (s eG hX) pcE) (d At (d At At))
abbrev qIU:=D 12 (F 6 (q (n qIP (n qIP (e (h Ou (c e7 lY)) (c (h fQ (h fQ gB)) pcA)))) (f (d (c xN (e f5 f5)) (f pcB pcB)) (c qIQ qIQ))) (H 3 qIR qIR)) (D 6 (q qIS qIS) (k qIT qIT))
abbrev pcF:=t KR KR
abbrev qIV:=O 0 xR pZ
lemma qIW:Aug 1 5 18 0 60 6 0:=matrix_leaf (by decide)
abbrev pcG:=d qIW qIW
abbrev qIX:=d AF Iw
abbrev pcH:=j pcG (e sP qIX)
abbrev qIY:=i pcD pcD
abbrev pcI:=d pcH qIY
abbrev qIZ:=n (d (F 2 Jb Jb) qIY) pcI
abbrev qI0:=D 14 (B 6 (d (j (o pcF pcF) (j (c dM (c qIV qIV)) (y KR pcF))) (i A1 A1)) (s pcI pcI)) (F 7 qIZ qIZ)
lemma rqJ:Aug 1 2 36 0 18 27 0:=matrix_leaf (by decide)
lemma pcJ:Aug 1 3 36 0 63 15 0:=matrix_leaf (by decide)
abbrev qI1:=f pcJ (d pcJ pcJ)
lemma rqK:Aug 1 6 36 0 90 21 0:=matrix_leaf (by decide)
abbrev qI2:=h gJ RF
lemma rqL:Aug 1 4 36 0 72 18 0:=matrix_leaf (by decide)
abbrev qI3:=d rqL (Y 27 0 0 (S 0 gJ gJ) (U (c tZ VL)))
lemma qI4:Aug 1 13 18 0 117 9 0:=matrix_leaf (by decide)
abbrev qI5:=f eG eG
abbrev qI6:=d (i (i Lu Lu) (d qI4 qI4)) (i (d qmP (i Ae Ae)) (h (d A0 A0) (h A0 (h A0 (S 0 qI5 qI5)))))
lemma qI7:Aug 1 3 18 0 12 14 0:=matrix_leaf (by decide)
abbrev qI8:=h qI7 (c YP YP)
abbrev qI9:=h (n qI7 sP) (c e7 e7)
abbrev qJA:=j qI8 qI9
lemma qJB:Aug 1 9 22 0 126 8 0:=matrix_leaf (by decide)
abbrev qJC:=g BX pY
lemma pcK:Aug 1 5 22 0 85 5 0:=matrix_leaf (by decide)
abbrev qJD:=e (f qJC E9) (d pcK (d pcK pcK))
abbrev qJE:=j (c Mk Mk) (e No e0)
lemma qJF:Aug 1 3 22 0 39 9 0:=matrix_leaf (by decide)
abbrev qJG:=d qJF qJF
abbrev qJH:=p (D 2 cF CI) EE
lemma pcL:Aug 1 11 36 0 297 9 0:=matrix_leaf (by decide)
abbrev qJI:=d I4 (c gU mP)
abbrev qJJ:=j (d I4 (d I4 qJI)) (d (e Ou (d pu3 pu3)) qvZ)
abbrev pcM:=e cA pAI
abbrev qJK:=c wW Cm
abbrev qJL:=n (d pcM pcM) (n pcM (j (f qJK qJK) (p o1 j3)))
abbrev qJM:=B 1 (h pbL pDJ) (c (L 1 qj7 (B 1 E4 sG)) iF)
lemma pcN:Aug 1 6 18 0 48 10 0:=matrix_leaf (by decide)
abbrev qJN:=q (o qJM qJM) (f (n pcN (n pcN (n pcN (e sP pz0)))) (c pbN pbN))
lemma qJO:Aug 1 10 44 0 140 30 0:=matrix_leaf (by decide)
abbrev pcO:=c PK bX
abbrev qJP:=t pcO pcO
abbrev qJQ:=h (f M4 (f Kb Kb)) (h Ke (f Ke (d Ke pqQ)))
abbrev qJR:=g qJQ qJQ
abbrev qJS:=B 4 (i (f iY W0) qlI) (d (s (i Cu cM) (i pb3 cP)) (O 0 f0 (h f0 qmU)))
abbrev qJT:=A 4 qJS qJS
abbrev qJU:=D 25 (A 14 (F 6 (n qJJ qJJ) (H 3 qJL qJL)) (F 7 qJN qJN)) (D 16 (B 4 (x qJO (x qJO (j qJP (y pcO qJP)))) (l qJR qJR)) (A 8 qJT qJT))
abbrev qJV:=B 864 (B 198 (C 228 (C 128 (D 64 (A 55 (D 12 (D 6 (n pbJ pbJ) (n pbJ (c (p (n rqD qGB) HT) (c HT HT)))) (D 6 (B 6 qGC (k (c (j pS (p lG kX)) (i ptL ptL)) (j (c (c b4 dO) qBV) (y q9 (g fR (c p6L b0)))))) (B 6 qGC (A 6 (c (i gC AE) (i AE AE)) (k pbK pbK))))) (B 44 (l (w (o qGF qGF) (c (F 5 uX (E 5 BB (E 4 iO (l v3 v3)))) (i eS KV))) (i (e (o AQ pbM) (d OG OG)) (d qGG qGG))) (A 22 qGJ qGJ))) (D 32 I7 I7)) (B 64 qGS qGS)) (B 114 qG3 qG3)) (B 99 qHC qHC)) (F 432 (F 216 qHN qHN) (F 201 (H 147 (B 42 (C 21 qH4 qH4) (F 24 (F 9 qIA qIA) (F 12 qIH qIH))) (H 48 (D 45 (F 27 qII qII) (D 9 (A 18 qIK qIK) (B 4 (E 5 (c qIL qIL) (f (x rqI (m (g tY tY) qIM)) (c pb8 pb8))) (B 4 (c A1 A1) (l qIO qIO))))) (H 24 qIU qIU))) (D 102 (F 45 (H 27 qI0 qI0) (B 45 (d (e (e (f (h rqJ (c bN bN)) qI1) (d rqK (c qI2 qI2))) (e qI3 (h qI1 qI3))) (i qI6 qI6)) (B 27 (F 9 (B 6 (i (j tR (j AQ pCS)) A1) (s qJA qJA)) (B 6 (e qHF (d qJB qJB)) (j qJD qJD))) (B 18 (s (s qJE qJE) (e (j qJG (e Gt qJG)) qs1)) (e (C 9 (A 4 (l (G 3 g0 (h gR cG)) (p (t g7 g7) k7)) (l qJH qJH)) (E 6 (g t0 Ip) (k (c puD hU) (g qw3 (B 1 N9 DX))))) (d pcL (d pcL pcL))))))) (D 51 qJU qJU))))
lemma rwV:Aug 72 87 156 3122 0 0 0:=F 1561 qJV qJV
abbrev uE:=c cV aS
abbrev pcP:=c (g kO uE) kP
abbrev Jc:=t pcP pcP
abbrev Jd:=c hS aA
abbrev uF:=c (h iO aH) aA
abbrev qJW:=g uF uF
abbrev qJX:=l (g Jd p0) qJW
abbrev qJY:=c eJ z7
abbrev qJZ:=c Lw qJY
abbrev qJ0:=e qJX qJZ
abbrev Je:=A 9 (w (o Jc Jc) (j Jc (y pcP Jc))) (j (j qJX qJ0) (j qJZ qJ0))
abbrev oH:=c Hd aW
abbrev pcQ:=g iA oH
abbrev qJ1:=c tN eJ
abbrev pcR:=l (c (g uC oH) uD) (g pcQ qJ1)
abbrev qJ2:=q pcR pcR
abbrev qJ3:=v qJ2 qJ2
abbrev pcS:=C 15 qJ3 (E 12 pcR qJ3)
abbrev qJ4:=B 81 Je (B 63 Je (B 45 Je (B 27 Je pcS)))
abbrev pcT:=C 99 qJ4 qJ4
lemma qJ5:Aug 1 2 39 0 54 12 0:=matrix_leaf (by decide)
lemma qJ6:Aug 1 2 79 0 100 29 0:=matrix_leaf (by decide)
lemma qJ7:Aug 1 2 5 0 4 1 1:=matrix_leaf (by decide)
abbrev qJ8:=c (f qJ7 qJ7) dV
abbrev uG:=g lE lC
abbrev pcU:=g (c uG eR) (g eR (c lC cD))
abbrev pcV:=g gI p0
abbrev pcW:=c Jd k9
abbrev qJ9:=c p0 k9
abbrev qKA:=j pcU (l (c pcV pcW) (g pcV qJ9))
abbrev qKB:=w (y (c (c kR (f qJ5 qJ5)) (f qJ6 qJ6)) (g (c (g CB (c cV qJ8)) eR) (g eR (c (c bQ qJ8) cD)))) qKA
abbrev qKC:=o pcU pcU
lemma rqM:Aug 1 2 157 0 109 103 0:=matrix_leaf (by decide)
lemma qKD:Aug 1 4 78 0 208 26 0:=matrix_leaf (by decide)
lemma qKE:Aug 1 4 40 0 100 15 0:=matrix_leaf (by decide)
abbrev pcX:=C 27 pcS pcS
abbrev A2:=c lE aU
abbrev A3:=l gT Bz
abbrev qKF:=c KM eJ
abbrev qKG:=e (m A2 A3) (e qKF qKF)
abbrev pcY:=h b9 plQ
abbrev qKH:=c oT oT
abbrev qKI:=o qKH (e (t M2 M2) Dx)
abbrev qKJ:=o (c pcY pcY) qKI
abbrev qKK:=c fT po7
abbrev qKL:=c Ik pzJ
abbrev pcZ:=F 2 (h lC (e qKK qKK)) (r qKL qKL)
abbrev pc0:=A 11 (A 5 (j qKG qKG) (s qKJ (r qKI (e (h M2 (d DD DD)) (h q2 qKH))))) (A 6 (s qKJ pcZ) (s pcZ pcZ))
lemma rqN:Aug 1 2 78 0 52 52 0:=matrix_leaf (by decide)
abbrev qKM:=c gJ vO
abbrev qKN:=c vP vP
abbrev pc1:=c gN (c HH HH)
lemma rqO:Aug 1 3 20 1 38 0 0:=matrix_leaf (by decide)
lemma rqP:Aug 1 3 20 0 39 7 0:=matrix_leaf (by decide)
abbrev A4:=c cU cU
abbrev pc2:=g (f rqN (c qKM qKN)) (g pc1 (c (d rqO rqP) A4))
abbrev qKO:=t pc2 pc2
abbrev pc3:=y pc2 qKO
abbrev qKP:=B 55 pc0 (B 33 pc0 (B 11 pc0 (v (j qKO pc3) (j pc3 pc3))))
lemma rqQ:Aug 1 10 157 0 380 119 0:=matrix_leaf (by decide)
lemma rqR:Aug 1 2 157 0 114 100 0:=matrix_leaf (by decide)
abbrev qKQ:=g (c (g lB Lx) eR) (g eR CC)
abbrev qKR:=E 4 rqR (o qKQ qKQ)
abbrev qKS:=h KE (f KE KE)
abbrev qKT:=c gX gX
abbrev qKU:=A 6 (c (c P3 gX) qKT) (c (k QZ QZ) Lm)
abbrev qKV:=d pBJ (e e7 e7)
abbrev qKW:=d iP (d iP iP)
abbrev qKX:=i fO fO
lemma pc4:Aug 1 5 11 0 10 9 0:=matrix_leaf (by decide)
abbrev qKY:=d pc4 (d pc4 pc4)
abbrev qKZ:=d (i (h n4 sQ) (i qKX qKX)) (e qKY qKY)
abbrev pc5:=L 3 Wg (n ppK (u b5 ps9))
abbrev pc6:=u vD (H 0 yD yD)
abbrev pc7:=f pc5 (d pq9 pc6)
abbrev qK0:=A 6 (s (O 0 qKV (Z 30 0 0 (U (V (U (a 0 Ny ps9)))) (V (U (H 0 qKW qKW))))) qKZ) (s qKZ pc7)
abbrev pc8:=s pc7 pc7
abbrev qK1:=A 24 (A 12 qK0 qK0) (A 12 (A 6 (F 6 (h pq9 (f pc6 pc6)) (q pc5 pc5)) pc8) (A 6 pc8 pc8))
abbrev qK2:=B 96 (C 18 (B 8 rqQ (z qKR qKR)) (A 18 (e qKS qKS) (C 9 qKU qKU))) (C 48 qK1 qK1)
abbrev qK3:=C 244 (B 77 qKP qKP) (B 122 qK2 qK2)
abbrev qK4:=D 796 (D 387 (B 198 pcT pcT) (B 189 pcT (B 108 (B 54 (C 13 (C 7 qKB qKB) (z (w qKC qKA) (e qKC (h rqM (c (d qKD qKD) (c (f kR kR) (d qKE qKE))))))) pcX) (B 54 pcX pcX)))) (B 398 qK3 qK3)
lemma rwW:Aug 72 88 157 3158 0 0 0:=D 1579 qK4 qK4
lemma Jf:Aug 1 9 21 0 105 0 4:=matrix_leaf (by decide)
lemma pc9:Aug 1 3 11 0 12 7 0:=matrix_leaf (by decide)
abbrev qK5:=d pc9 pc9
abbrev qK6:=j (f qK5 qK5) (m pc9 pq3)
lemma rqS:Aug 1 9 11 0 44 0 5:=matrix_leaf (by decide)
abbrev qK7:=k (d Jf (h i1 (h i1 (h i1 (h i1 pmT))))) (c qK6 (d rqS pcY))
abbrev qK8:=j qK7 qK7
abbrev pdA:=v qK8 qK8
abbrev qK9:=e RN pcG
lemma qLA:Aug 1 11 18 0 132 6 0:=matrix_leaf (by decide)
abbrev qLB:=i qK9 (d qLA qLA)
abbrev qLC:=m jY qv9
abbrev qLD:=j ps3 qLC
lemma qLE:Aug 1 2 36 0 54 9 0:=matrix_leaf (by decide)
lemma qLF:Aug 1 6 36 0 162 9 0:=matrix_leaf (by decide)
abbrev pdB:=d Ru Nm
lemma qLG:Aug 1 3 8 0 18 2 0:=matrix_leaf (by decide)
abbrev qLH:=n (s (j pdB qLC) (F 2 (i (e pwD (d qLG qLG)) Pc) (F 2 Eb (y cB Ig)))) qxX
lemma rqT:Aug 1 10 36 0 210 15 0:=matrix_leaf (by decide)
lemma rqU:Aug 1 4 36 0 108 0 1:=matrix_leaf (by decide)
lemma rqV:Aug 1 4 36 0 108 9 0:=matrix_leaf (by decide)
lemma rqW:Aug 1 2 18 0 4 16 0:=matrix_leaf (by decide)
abbrev qLI:=j (c t5 t5) qI9
abbrev pdC:=S 0 gC gC
abbrev qLJ:=h I5 (h I5 pdC)
lemma pdD:Aug 1 11 18 0 121 7 0:=matrix_leaf (by decide)
abbrev qLK:=i (e qLJ qLJ) (d pdD (d pdD pdD))
abbrev pdE:=p cY EU
abbrev qLL:=d (i (h Lj gC) (e y4 y4)) (d pmQ pdE)
abbrev qLM:=s On OH
abbrev qLN:=c (s t5 qLM) (i pbY Ql)
abbrev qLO:=v (k qLL qLL) (n qLN qLN)
abbrev qLP:=d Jf (d Jf Jf)
abbrev pdF:=i gD k3
abbrev qLQ:=e (m pbZ (n qu1 RE)) (c pdF pdF)
abbrev pdG:=c y4 y4
lemma rqX:Aug 1 5 21 0 63 0 2:=matrix_leaf (by decide)
abbrev qLR:=k (h p90 (d rqX Cz)) qHG
abbrev qLS:=B 12 (k (e qLP qLP) (i qLQ (e (c I6 I6) (e pdG pdG)))) (v qLR qLR)
abbrev qLT:=B 63 (B 39 (B 12 pdA pdA) (B 27 pdA (F 18 (B 9 (i qLB qLB) (j (k qLD qLD) (e (m (f qLE qLE) qIM) (d qLF qLF)))) (F 9 qLH qLH)))) (B 30 (F 24 (d (v (n rqT (j (d rqU rqV) (m (c dP psP) (g (l fV (D 2 aF (l fK lN))) (E 1 rqW (c mZ u0)))))) (k qLI qLI)) (i qLK qLK)) (F 12 qLO qLO)) (C 15 qLS qLS))
abbrev qLU:=e d6 d6
abbrev qLV:=i iF qLU
abbrev qLW:=d (s sL (j a5 hX)) qLV
lemma pdH:Aug 1 9 13 0 39 0 6:=matrix_leaf (by decide)
abbrev qLX:=d pdH (d pdH pdH)
abbrev qLY:=s (s qLW qLW) (d (j Zl p6X) (i qLX qLX))
abbrev qLZ:=c gK gK
lemma pdI:Aug 1 3 18 0 33 7 0:=matrix_leaf (by decide)
abbrev qL0:=f pdI (d pdI pdI)
lemma rqY:Aug 1 7 18 0 21 15 0:=matrix_leaf (by decide)
abbrev qL1:=j (e qL0 qL0) (n rqY qtN)
abbrev qL2:=h i0 EY
abbrev Jg:=i qL2 paM
abbrev qL3:=c zE bG
lemma rqZ:Aug 1 3 36 0 72 12 0:=matrix_leaf (by decide)
lemma pdJ:Aug 1 7 36 0 105 21 0:=matrix_leaf (by decide)
abbrev qL4:=d pdJ pdJ
abbrev qL5:=B 9 (F 9 qLY qLY) (j (n (j (e qLZ qLZ) (e (c zN f8) (c n7 n7))) (c qL1 (i Jg Jg))) (e (d (m (c AQ tZ) (g (r qL3 qL3) (c Zk DY))) (h rqZ (c IH IH))) (d pdJ (d qL4 qL4))))
abbrev qL6:=c OQ OQ
abbrev qL7:=j (f qL6 qL6) (f (n rcG (m zD RE)) (c pvX pvX))
lemma rq0:Aug 1 13 18 0 65 13 0:=matrix_leaf (by decide)
abbrev qL8:=d rq0 (i p6V (e fX pwT))
abbrev qL9:=B 9 (s qL7 qL7) (n (s qL1 (i (s HS (s DW (L 3 cE px1))) qLV)) (i (j (e pdC pdC) (j pcB qwF)) qL8))
abbrev qMA:=F 15 qL9 qL9
lemma pdK:Aug 1 5 22 0 75 7 0:=matrix_leaf (by decide)
abbrev pdL:=e (f psE PY) (d pdK (d pdK pdK))
abbrev qMB:=c qM Al
lemma qMC:Aug 1 2 22 0 30 7 0:=matrix_leaf (by decide)
abbrev qMD:=D 6 (n pdL pdL) (n pdL (m (c qMB qMB) (d (m (f qMC qMC) qJC) (c jK dY))))
abbrev qME:=D 12 qMD qMD
abbrev qMF:=F 24 qME qME
lemma rq1:Aug 1 4 22 0 60 7 0:=matrix_leaf (by decide)
abbrev qMG:=e (B 2 rq1 (l t9 (c (y oW (y oW lN)) dO))) (h paE pVZ)
abbrev qMH:=B 2 qMG qMG
lemma pdM:Aug 1 5 18 0 65 5 0:=matrix_leaf (by decide)
abbrev qMI:=c xM xM
abbrev qMJ:=j (d qMI qMI) (q (h y3 oB) (f Ou (h rgD (c vJ vJ))))
lemma rq2:Aug 1 6 18 0 36 12 0:=matrix_leaf (by decide)
abbrev qMK:=n (w (d Ja (d rq2 (c qL2 (e G3 y7)))) (f (q (y jX pbM) pu2) (d pzN RB))) (d (j (h AR pb6) (e pu2 pb6)) qL8)
abbrev qML:=H 16 (B 9 (z qMH qMH) (B 6 (i (j (d pdM (d pdM pdM)) (c qLM eI)) (e qJI (d rdY (c NW Eb)))) (s qMJ qMJ))) (H 8 qMK qMK)
abbrev Jh:=f Fg Fg
abbrev qMM:=H 3 (f tW tW) (d (n xE xN) Ek)
lemma rq3:Aug 1 18 22 0 180 12 0:=matrix_leaf (by decide)
abbrev qMN:=e pb1 pb1
lemma rq4:Aug 1 4 43 0 80 23 0:=matrix_leaf (by decide)
abbrev qMO:=B 2 rq4 (l qEB (l t7 (t d3 d3)))
lemma qMP:Aug 1 5 43 0 100 23 0:=matrix_leaf (by decide)
abbrev pdN:=c dK dY
abbrev qMQ:=D 5 (D 2 qMO qMO) (f (x qMP (c plD Ku)) (d qMP (c pdN AK)))
abbrev qMR:=A 18 (A 9 (F 6 (f (d (y fB (t fB fB)) (e oB oB)) (c Jh Jh)) (s qMM qMM)) (n (B 6 rq3 (s pcH pcH)) (i qLQ (e pdG (c qMN qMN))))) (C 9 qMQ qMQ)
abbrev uH:=g cO PI
abbrev qMS:=k (y uH (t uH uH)) (e (k Ht (c LM f1)) (c (c aA aL) a4))
abbrev pdO:=g p5F (E 1 g5 qF3)
abbrev pdP:=g (c (c cT nG) hR) (c (T 1 aF BZ) hR)
abbrev Ji:=t pdP pdP
abbrev qMT:=w (o Ji Ji) (j Ji (y pdP Ji))
abbrev qMU:=B 9 qMT qMT
abbrev qMV:=F 2 v3 v3
abbrev pdQ:=g La (c p1F N5)
abbrev qMW:=o pdQ (r pdQ pdQ)
abbrev pdR:=g (g pnT yU) (g dX yU)
lemma qMX:Aug 1 3 86 0 213 15 0:=matrix_leaf (by decide)
abbrev qMY:=j pdR (e pdR (d qMX qMX))
lemma pdS:Aug 1 6 21 0 30 16 0:=matrix_leaf (by decide)
abbrev qMZ:=n pdS (n pdS (j Cr v5))
lemma rq5:Aug 1 4 11 0 28 4 0:=matrix_leaf (by decide)
abbrev qM0:=e (B 1 rq5 (c kW dO)) (d m6 v4)
abbrev qM1:=B 1 qM0 qM0
abbrev qM2:=A 4 (q (f V2 V2) (n pdS qMZ)) (l qM1 qM1)
abbrev qM3:=D 7 qM2 qM2
abbrev qM4:=W 0 bR bR
abbrev qM5:=O 0 (u nF qM4) (f u8 u8)
lemma rq6:Aug 1 2 5 0 3 4 0:=matrix_leaf (by decide)
abbrev Jj:=O 0 (i d1 KG) (H 0 yB yB)
abbrev qM6:=d iG (d iG iG)
abbrev qM7:=d (i (y c0 qy3) nV) (i qHO (f qM6 qM6))
abbrev qM8:=H 2 qM7 qM7
lemma qM9:Aug 1 5 43 0 60 31 0:=matrix_leaf (by decide)
abbrev qNA:=d qM9 qM9
lemma rq7:Aug 1 7 43 0 63 34 0:=matrix_leaf (by decide)
abbrev qNB:=g ME q9
abbrev qNC:=c lW D6
abbrev qND:=D 7 (h (c (c qBF t9) (d ZJ ZJ)) (d qNA qNA)) (B 7 rq7 (d (z (l tP prB) (o qNB qNB)) (c qNC (c Gw Gw))))
lemma rq8:Aug 1 6 86 0 174 57 0:=matrix_leaf (by decide)
lemma qNE:Aug 1 3 86 0 129 43 0:=matrix_leaf (by decide)
abbrev pdT:=d qNE qNE
lemma rq9:Aug 1 2 86 0 86 43 0:=matrix_leaf (by decide)
lemma qNF:Aug 1 2 86 1 85 0 0:=matrix_leaf (by decide)
abbrev qNG:=y rq9 (t qNF qNF)
abbrev qNH:=B 4 rq8 (D 4 (f pdT pdT) (D 2 qNG qNG))
lemma qNI:Aug 1 12 86 0 348 57 0:=matrix_leaf (by decide)
lemma rrA:Aug 1 6 86 0 132 64 0:=matrix_leaf (by decide)
lemma rrB:Aug 1 3 43 0 0 0 3:=matrix_leaf (by decide)
lemma rrC:Aug 1 3 43 0 0 43 0:=matrix_leaf (by decide)
lemma pdU:Aug 1 6 43 0 108 25 0:=matrix_leaf (by decide)
abbrev qNJ:=d pdU (d pdU pdU)
abbrev pdV:=r uH uH
lemma qNK:Aug 1 14 43 0 84 37 0:=matrix_leaf (by decide)
abbrev qNL:=g k4 PK
abbrev qNM:=z (k (c pF cS) PR) (o qNL qNL)
lemma rrD:Aug 1 7 22 0 0 0 7:=matrix_leaf (by decide)
lemma rrE:Aug 1 7 22 0 0 22 0:=matrix_leaf (by decide)
abbrev qNN:=d rrD rrE
lemma qNO:Aug 1 12 14 0 14 0 11:=matrix_leaf (by decide)
lemma qNP:Aug 1 14 22 0 42 19 0:=matrix_leaf (by decide)
lemma qNQ:Aug 1 7 43 0 42 37 0:=matrix_leaf (by decide)
abbrev qNR:=d (B 7 qNQ qNM) (d qNQ (c (c MV Sl) qNN))
lemma pdW:Aug 1 3 10 0 3 9 0:=matrix_leaf (by decide)
abbrev qNS:=H 0 lA lA
lemma rrF:Aug 1 6 7 0 14 0 4:=matrix_leaf (by decide)
abbrev qNT:=i Vu Vu
abbrev qNU:=u (B 2 rrF (r eF eF)) (d qNT qNT)
lemma rrG:Aug 1 3 11 0 3 10 0:=matrix_leaf (by decide)
abbrev qNV:=d rrG jP
abbrev qNW:=e qNV qNV
lemma qNX:Aug 1 6 11 0 44 0 2:=matrix_leaf (by decide)
abbrev qNY:=c (F 1 (d E4 E4) (e d2 mO)) (d qNX qNX)
abbrev qNZ:=B 1 qNY qNY
abbrev qN0:=e e4 k5
abbrev qN1:=i qN0 nV
abbrev qN2:=k (s qs3 (j pcG (j dP (g (r j9 j9) DX)))) (F 1 (F 1 qN1 qN1) (i (i Fr (e psL psL)) pdE))
lemma rrH:Aug 1 2 11 0 6 8 0:=matrix_leaf (by decide)
abbrev pdX:=g La (c (E 1 rrH fH) N5)
abbrev Jk:=o pdX (r pdX pdX)
lemma qN3:Aug 1 9 43 0 234 17 0:=matrix_leaf (by decide)
abbrev qN4:=j (n Jk Jk) (n qN3 (n qN3 (k qG4 (c qHI psX))))
abbrev qN5:=A 9 qN4 qN4
lemma rrI:Aug 1 18 86 0 810 41 0:=matrix_leaf (by decide)
lemma qN6:Aug 1 3 86 0 198 20 0:=matrix_leaf (by decide)
abbrev qN7:=d qN6 qN6
lemma pdY:Aug 1 19 86 0 798 44 0:=matrix_leaf (by decide)
lemma rrJ:Aug 1 4 86 0 168 44 0:=matrix_leaf (by decide)
lemma qN8:Aug 1 4 23 0 46 0 2:=matrix_leaf (by decide)
abbrev pdZ:=c (c (p (F 1 g8 g8) eU) t7) (d qN8 qN8)
lemma rrK:Aug 1 2 86 0 84 44 0:=matrix_leaf (by decide)
lemma qN9:Aug 1 2 43 0 43 0 1:=matrix_leaf (by decide)
lemma rrL:Aug 1 3 86 0 126 44 0:=matrix_leaf (by decide)
lemma qOA:Aug 1 3 43 0 24 35 0:=matrix_leaf (by decide)
lemma rrM:Aug 1 4 43 0 84 22 0:=matrix_leaf (by decide)
abbrev qOB:=o (m qOA (f (l Cp prB) (c dX prD))) (y qOA (B 2 rrM pdZ))
abbrev qOC:=C 10 (w (B 4 rrJ (l pdZ pdZ)) (q (y rrK (l (f qN9 qN9) (l tO (l cA (l aY ptT))))) (q rrL (k wZ (c (k aA poP) a4))))) (A 5 qOB qOB)
lemma rrN:Aug 1 4 43 0 20 38 0:=matrix_leaf (by decide)
abbrev qOD:=k (n rrN (k (f Ht Ht) (c pq3 (f f1 f1)))) (l (g pRF PX) (g IR IR))
abbrev qOE:=g (g tO PI) (g tO (c d3 cA))
lemma rrO:Aug 1 2 86 0 30 71 0:=matrix_leaf (by decide)
lemma rrP:Aug 1 2 43 0 10 38 0:=matrix_leaf (by decide)
abbrev pd0:=g cO (c DI cA)
abbrev qOF:=m rrP (y pd0 (t pd0 pd0))
lemma rrQ:Aug 1 7 22 0 67 0 4:=matrix_leaf (by decide)
abbrev qOG:=C 69 (B 27 (B 18 (A 6 qN2 qN2) qN5) (B 18 (B 9 rrI (j (k Jk Jk) (j qN7 (e (g (g Ld mX) (g dX mX)) qN7)))) qN5)) (B 50 (B 19 pdY (B 19 pdY (B 19 pdY qOC))) (B 31 qOC (C 19 (D 6 qOD qOD) (E 12 (q (D 2 qOE qOE) (m rrO pdR)) (A 6 (n qOF qOF) (k (k (d LH LH) (f pxY (d PV PV))) (n rrQ (h (c (q vE prS) DE) (c kD pqS)))))))))
abbrev rrR:=D 252 (D 113 (D 81 (B 33 qMR (B 18 (C 9 qMS (j qMS (l (g (h By pkX) pdO) (g pdO pdO)))) qMU)) (B 45 qMR (B 18 (C 12 (B 6 (c (c (c (E 8 iO (F 4 qMV qMV)) e9) (c e9 e9)) (c (p cZ (p bL qCD)) qHH)) (k qMW qMW)) (B 6 qMY qMY)) qMU))) (B 53 (C 32 (A 14 qM3 qM3) (A 16 (A 8 (x (e (h (k MJ (c (H 3 cC iU) hP)) (d tI tI)) pV2) (s (F 1 qM5 qM5) (y (d (c (i (E 1 rq6 Bw) f7) d5) (c u8 u8)) (g Jj Jj)))) (F 4 qM8 qM8)) (D 8 qND qND))) (C 42 (n (z qNH qNH) (n qNI (n qNI (e (n rrA (e (c (c (c (c Bx bC) aL) nO) (d rrB rrC)) pdT)) (c qNJ qNJ))))) (B 28 (A 7 (d (z (o uH pdV) (o pdV pdV)) (d qNK qNK)) (d (e qNM (c qNC qNN)) (c (i (e aE (d CK CK)) (d qNO qNO)) (d qNP qNP)))) (A 14 (C 7 qNR qNR) (A 7 (F 4 (F 1 (H 1 Jj Jj) (f (E 1 pdW (L 1 gY (B 1 rcK (p oY aK)))) (i qNS qNS))) (F 2 qNU qNU)) (z (c (f (s k3 (n v9 pk9)) N7) (d qNW qNW)) (D 2 qNZ qNZ)))))))) (B 126 qOG qOG)
abbrev pd1:=D 515 (F 276 (H 126 qLT qLT) (D 162 (B 60 (F 27 qL5 qL5) (F 30 qMA qMA)) (F 66 (D 48 qMF qMF) (H 33 qML qML)))) rrR
lemma rwX:Aug 73 86 156 3129 0 0 0:=L 2086 pd1 (H 1043 pd1 pd1)
abbrev pd2:=d KC KD
abbrev qOH:=c (c qKV (f AN AN)) (f pd2 pd2)
lemma pd3:Aug 1 5 37 0 70 23 0:=matrix_leaf (by decide)
abbrev qOI:=d pd3 pd3
lemma pd4:Aug 1 5 37 0 80 21 0:=matrix_leaf (by decide)
abbrev qOJ:=A 5 cM o3
abbrev qOK:=A 5 pQ qOJ
abbrev qOL:=D 5 qOI (D 5 pd4 (x pd4 (x pd4 (A 5 BA qOK))))
lemma pd5:Aug 1 3 37 0 48 21 0:=matrix_leaf (by decide)
abbrev qOM:=k f5 jZ
abbrev qON:=f (m pd5 (m pd5 (q pd5 (k b1 qOM)))) (d pd3 qOI)
lemma rrS:Aug 1 10 37 0 140 23 0:=matrix_leaf (by decide)
abbrev oI:=g bG cV
abbrev pd6:=g dP oI
abbrev qOO:=t pd6 pd6
abbrev qOP:=h (B 2 K0 (g qA qA)) (i pm9 pm9)
abbrev qOQ:=C 15 (D 10 (q qOH qOH) (D 5 qOL qOL)) (D 9 (q qON qON) (B 4 (x rrS (j qOO (y pd6 qOO))) (c (F 2 qOP qOP) (e plK plK))))
lemma A5:Aug 1 13 37 0 143 26 0:=matrix_leaf (by decide)
abbrev qOR:=h eA (e C9 C9)
abbrev pd7:=k a7 jZ
abbrev qOS:=l vJ Fn
abbrev qOT:=i (i pE hM) (u bH pmG)
abbrev qOU:=c qhA jD
abbrev qOV:=d A5 A5
abbrev qOW:=B 4 (B 13 A5 (B 13 A5 (B 13 A5 (A 13 (i qOR qOR) (C 7 (j pd7 pd7) (z pd7 (o qOS qOS))))))) (d (l (F 1 qOT qOT) (F 2 (i jA (e pS pS)) (r qOU qOU))) (d qOV qOV))
abbrev qOX:=C 17 qOW qOW
abbrev qOY:=B 68 (F 31 qOQ qOQ) (F 34 qOX qOX)
abbrev qOZ:=c B4 (d pa7 I1)
abbrev qO0:=f qMZ (f qOZ qOZ)
abbrev qO1:=h f0 (h f0 (d wR ppW))
lemma qO2:Aug 1 9 10 0 70 0 2:=matrix_leaf (by decide)
abbrev qO3:=f g4 g4
abbrev qO4:=g (d qO2 qO2) (i (c fW wC) (e qO3 qO3))
abbrev qO5:=B 1 qO4 qO4
abbrev qO6:=B 7 (j qO0 qO0) (B 4 (s (i qO1 qO1) (j qI8 (c (h pvM nQ) X0))) (o qO5 qO5))
abbrev qO7:=H 13 qO6 qO6
abbrev qO8:=A 26 qO7 qO7
abbrev qO9:=c D4 d5
lemma qPA:Aug 1 21 26 0 130 0 16:=matrix_leaf (by decide)
lemma rrT:Aug 1 13 21 0 65 16 0:=matrix_leaf (by decide)
abbrev pd8:=i oY b4
abbrev qPB:=c pd8 dK
abbrev pd9:=e dG dG
abbrev qPC:=i (r qPB qPB) (i nW pd9)
abbrev qPD:=B 4 rrT (B 2 qPC qPC)
abbrev qPE:=B 8 (d (j (l (e qG qG) (r qO9 qO9)) (c (s p1T (s (i a2 (u dT dJ)) (i b5 aT))) Vj)) (d qPA qPA)) (F 4 qPD qPD)
abbrev qPF:=F 13 qPE qPE
abbrev peA:=S 0 qB qB
abbrev peB:=c yX peA
abbrev qPG:=r peB peB
abbrev Jl:=h cQ B4
abbrev qPH:=B 2 ppF Qz
abbrev qPI:=h cQ Jl
abbrev qPJ:=i (y aA qPH) qPI
abbrev qPK:=S 0 g0 g0
abbrev peC:=e qPK qPK
lemma rrU:Aug 1 5 52 0 65 39 0:=matrix_leaf (by decide)
abbrev qPL:=d (j (g yX yX) (g pyJ (c (u bY bU) dR))) (d rrU (e (c peA peA) (c L2 (c wL wL))))
abbrev qPM:=e (h CV (c qF qF)) VE
lemma rrV:Aug 1 5 52 0 35 45 0:=matrix_leaf (by decide)
lemma rrW:Aug 1 5 26 0 0 0 5:=matrix_leaf (by decide)
lemma rrX:Aug 1 5 26 0 0 26 0:=matrix_leaf (by decide)
lemma rrY:Aug 1 6 26 0 43 19 0:=matrix_leaf (by decide)
lemma qPN:Aug 1 7 26 0 26 0 6:=matrix_leaf (by decide)
abbrev qPO:=i yH F5
lemma rrZ:Aug 1 7 11 0 7 10 0:=matrix_leaf (by decide)
lemma peD:Aug 1 7 11 0 28 7 0:=matrix_leaf (by decide)
abbrev qPP:=B 13 (e (h rc3 i6) (d qPN qPN)) (k (F 7 qPO (B 7 rrZ (E 6 prM (j K6 K6)))) (i qPO (d peD (d peD peD))))
abbrev qPQ:=C 27 (B 10 (B 10 (j qPG (o peB qPG)) (A 5 (l (s Jl pl9) qPJ) (l (s peC pl9) qPJ))) (w qPL qPL)) (B 26 (B 1 (c qPM qPM) (r (d rrV (c (c qO (c dK dK)) (d rrW rrX))) (c (B 1 rrY (c (p p7U n3) Tx)) (h yY (h yY (d rfO (e Ms Ms))))))) (A 13 qPP qPP))
lemma peE:Aug 1 10 37 0 220 15 0:=matrix_leaf (by decide)
abbrev qPR:=d peE (d peE peE)
abbrev qPS:=i t5 t5
lemma peF:Aug 1 5 19 0 55 8 0:=matrix_leaf (by decide)
abbrev qPT:=d peF (d peF peF)
abbrev qPU:=e qPT qPT
abbrev qPV:=c (d qPR qPR) (c (i (O 0 cZ (f Cf Cf)) (d qPS qPS)) (d qPU qPU))
abbrev uI:=g dP lD
abbrev peG:=r uI uI
lemma qPW:Aug 1 14 37 0 84 31 0:=matrix_leaf (by decide)
abbrev qPX:=d qPW qPW
abbrev qPY:=k p6P (k a7 MC)
abbrev qPZ:=g quQ lD
lemma rr0:Aug 1 7 19 0 0 0 7:=matrix_leaf (by decide)
lemma rr1:Aug 1 7 19 0 0 19 0:=matrix_leaf (by decide)
lemma qP0:Aug 1 10 14 0 14 0 9:=matrix_leaf (by decide)
lemma qP1:Aug 1 14 19 0 42 16 0:=matrix_leaf (by decide)
abbrev qP2:=c (i (e aE (d OO OO)) (d qP0 qP0)) (d qP1 qP1)
abbrev qP3:=h D9 e0
lemma rr2:Aug 1 2 38 0 12 32 0:=matrix_leaf (by decide)
abbrev peH:=l f5 h9
abbrev qP4:=y rr2 (l KM peH)
abbrev qP5:=l (c (g fV pAJ) qP3) qP4
abbrev qP6:=u sF L9
abbrev qP7:=B 1 rcX Mf
abbrev Jm:=k (d psN psN) (l qP6 (g qP7 qP7))
abbrev qP8:=j Jm Jm
abbrev qP9:=h pD (f pD m5)
abbrev qQA:=j (c qP9 qP9) (f (c (m e1 (m e1 ptX)) pcA) (c m5 m5))
abbrev qQB:=s qQA qQA
abbrev qQC:=c (c aQ aB) dR
abbrev qQD:=g Pg l4
abbrev peI:=f p1 (d p1 (d p1 pq2))
lemma A6:Aug 1 5 13 0 13 0 4:=matrix_leaf (by decide)
abbrev qQE:=d A6 A6
abbrev qQF:=D 2 peI (B 2 qQE (c pm6 pVI))
lemma qQG:Aug 1 3 26 0 54 8 0:=matrix_leaf (by decide)
abbrev qQH:=d qQG qQG
lemma rr3:Aug 1 3 3 0 4 1 1:=matrix_leaf (by decide)
lemma qQI:Aug 1 5 26 0 26 0 4:=matrix_leaf (by decide)
abbrev qQJ:=c (O 0 puF hQ) (h lZ xD)
abbrev qQK:=y uI (t uI uI)
abbrev qQL:=k qQK (e (k e0 y2) (c b1 uC))
abbrev peJ:=n qQL (o Ao VI)
abbrev qQM:=D 9 qQL peJ
lemma rr4:Aug 1 6 37 0 78 24 0:=matrix_leaf (by decide)
abbrev qQN:=n rr4 qQK
abbrev qQO:=f zG zG
lemma rr5:Aug 1 2 26 0 17 18 0:=matrix_leaf (by decide)
abbrev qQP:=l (d pl1 pl1) (y C6 pDI)
lemma Jn:Aug 1 5 9 0 9 0 4:=matrix_leaf (by decide)
abbrev qQQ:=s (d lM (d lM e5)) (f XT (d Jn (d Jn hW)))
abbrev qQR:=k qQQ qQQ
abbrev qQS:=F 1 Gp Gp
lemma peK:Aug 1 3 37 0 30 27 0:=matrix_leaf (by decide)
abbrev peL:=l pF h9
abbrev peM:=l Ih peL
abbrev qQT:=f peM (c e0 uC)
abbrev qQU:=m peK qQT
lemma rr6:Aug 1 7 37 0 70 27 0:=matrix_leaf (by decide)
abbrev peN:=g tY iB
abbrev qQV:=c (d reA rd9) lW
abbrev qQW:=C 7 (q qQU qQU) (B 7 rr6 (d (z peM (D 2 peN peN)) (c ZA qQV)))
lemma qQX:Aug 1 2 37 0 62 6 0:=matrix_leaf (by decide)
lemma qQY:Aug 1 2 19 0 30 4 0:=matrix_leaf (by decide)
abbrev qQZ:=f qQY qQY
abbrev qQ0:=m (c (f qQX qQX) (c (c iW ps2) qQZ)) qP5
lemma qQ1:Aug 1 6 37 0 132 15 0:=matrix_leaf (by decide)
lemma qQ2:Aug 1 6 19 0 66 8 0:=matrix_leaf (by decide)
abbrev qQ3:=c (d qQ1 qQ1) (c (c cZ (d ps0 ps0)) (d qQ2 qQ2))
abbrev Jo:=d qQ0 qQ3
abbrev qQ4:=q qQ0 Jo
abbrev qQ5:=B 21 (A 26 (F 13 (v (E 4 (d (m rr5 (l (c DM bJ) (y rI yZ))) ppI) (f (l qQP qQP) (c poD poD))) qQR) (C 7 qQR (e (D 7 ppI (k (l qQS qQS) (n rc9 (m (c fU fU) pz1)))) (c peI peI)))) (C 13 qQW qQW)) (C 9 (v qQ4 qQ4) (v (q qQ3 Jo) (q Jo Jo)))
lemma rr7:Aug 1 2 74 0 74 37 0:=matrix_leaf (by decide)
lemma qQ6:Aug 1 2 74 1 73 0 0:=matrix_leaf (by decide)
lemma rr8:Aug 1 3 74 0 39 61 0:=matrix_leaf (by decide)
abbrev peO:=n rr8 (g (g Iy kK) (g f8 gT))
abbrev peP:=q (y rr7 (t qQ6 qQ6)) peO
abbrev Jp:=v peP (q peO peO)
abbrev peQ:=C 11 (w peP peP) Jp
lemma qQ7:Aug 1 21 74 0 777 37 0:=matrix_leaf (by decide)
abbrev qQ8:=d qQ7 qQ7
abbrev qQ9:=C 11 Jp Jp
lemma qRA:Aug 1 11 74 0 407 37 0:=matrix_leaf (by decide)
abbrev qRB:=d qRA qRA
abbrev qRC:=d Jp (d qRB qRB)
abbrev qRD:=C 66 (B 21 (B 21 peQ peQ) (d peQ (d qQ8 qQ8))) (B 22 (B 22 qQ9 qQ9) (C 11 qRC qRC))
abbrev peR:=H 525 (H 260 (D 130 qOY qOY) (B 156 (C 52 qO8 qO8) (B 104 (F 26 qPF qPF) (C 52 qPQ qPQ)))) (D 258 (D 146 (B 86 (C 35 (f qPV qPV) (B 21 (A 7 (d (z (o uI peG) (o peG peG)) qPX) (d (e (z qPY (o qPZ qPZ)) (c ZA (d rr0 rr1))) qP2)) (B 21 (c qP2 qPX) (C 12 (E 6 qP5 (k Jm Jm)) (A 6 qP8 qP8))))) (B 60 (A 13 (F 7 qQB (z (d (j qQC (e qQD qQC)) (c Jg Jg)) (l qQF qQF))) (F 7 qQB (z (d (j qQH (e qQD qQH)) (c WJ WJ)) (D 2 (l (f A6 (d A6 (d A6 qG))) (B 2 qQE (l sR (i (L 2 rr3 u4) lA)))) (B 2 (d qQI qQI) (g qQJ qQJ)))))) (C 30 (C 15 qQM qQM) (C 18 (A 6 (q qQN qQN) (k (c (Z 9 0 3 (V (U Ok)) (U (V (U pt4)))) qQO) (k qQO (H 0 pt4 (H 0 rP rP))))) (D 9 peJ peJ))))) (B 73 qQ5 qQ5)) (B 129 qRD qRD))
lemma rwY:Aug 74 85 156 3135 0 0 0:=L 2090 peR (H 1045 peR peR)
abbrev peS:=i hW hW
abbrev qRE:=c (p N8 puA) (c peS peS)
lemma rr9:Aug 1 2 19 0 15 12 0:=matrix_leaf (by decide)
abbrev Jq:=i cR cR
abbrev qRF:=e f0 Jq
lemma peT:Aug 1 2 39 0 36 21 0:=matrix_leaf (by decide)
lemma rsA:Aug 1 4 19 0 0 19 0:=matrix_leaf (by decide)
lemma rsB:Aug 1 4 19 0 0 0 4:=matrix_leaf (by decide)
abbrev qRG:=d rsA rsB
abbrev peU:=c jR uT
abbrev qRH:=m peT (k qRG (g qo2 peU))
abbrev qRI:=b 0 qB1 rK
abbrev qRJ:=c rK rK
abbrev qRK:=c qRI qRJ
abbrev peV:=S 0 rK rK
abbrev qRL:=B 6 (B 4 qRE (k (r (e lB lB) (E 1 rr9 pzH)) (c qIB qRF))) (h (n qRH qRH) (c qRK (c peV qRJ)))
lemma rsC:Aug 1 2 39 0 18 30 0:=matrix_leaf (by decide)
abbrev uJ:=T 1 a5 bQ
abbrev qRM:=g uJ uE
abbrev peW:=e (D 2 rsC qRM) (c (c psM iE) (c iE iE))
lemma rsD:Aug 1 4 39 0 68 22 0:=matrix_leaf (by decide)
lemma qRN:Aug 1 4 19 0 38 0 2:=matrix_leaf (by decide)
abbrev qRO:=d qRN qRN
lemma rsE:Aug 1 4 19 0 32 11 0:=matrix_leaf (by decide)
abbrev qRP:=c pwE (p b6 GP)
abbrev peX:=D 2 Ly Do
abbrev Jr:=c yB yB
abbrev qRQ:=B 6 qRE (A 4 (e (B 2 rsE (t oI oI)) qRP) (e (l peX peX) (c Jr Jr)))
abbrev qRR:=C 21 (D 10 qRL qRL) (E 12 (D 5 (B 2 peW peW) (n peW (j (d rsD (c qRO WO)) (m uD (l (T 1 mE qH0) (T 1 G1 G1)))))) (D 6 qRQ qRQ))
lemma rsF:Aug 1 9 39 0 99 28 0:=matrix_leaf (by decide)
lemma oJ:Aug 1 4 19 0 19 0 3:=matrix_leaf (by decide)
abbrev peY:=c F9 gD
abbrev qRS:=g peY peY
abbrev qRT:=m qrP (l (B 1 oJ oF) qRS)
abbrev qRU:=j qrT qRT
abbrev peZ:=g DY pkU
abbrev qRV:=g gV gV
abbrev qRW:=l peZ qRV
abbrev qRX:=p qLU qID
abbrev pe0:=W 0 o5 mL
abbrev qRY:=p yV pe0
abbrev qRZ:=l (i H2 H2) (F 1 qRY qRY)
lemma rsG:Aug 1 2 40 0 34 23 0:=matrix_leaf (by decide)
abbrev qR0:=c gV qT
abbrev qR1:=y rsG (g qR0 qR0)
lemma rsH:Aug 1 5 20 0 20 16 0:=matrix_leaf (by decide)
lemma qR2:Aug 1 5 20 0 20 0 4:=matrix_leaf (by decide)
abbrev qR3:=d qR2 qR2
lemma rsI:Aug 1 2 20 0 17 12 0:=matrix_leaf (by decide)
abbrev qR4:=c Mg Mg
abbrev qR5:=A 10 (D 6 (n rsF qRU) (d (j (l Qk n5) (m kR qRW)) (c qRX (c pcE pcE)))) (D 6 (l qRZ qRZ) (y (B 2 qR1 qR1) (T 2 (f rsH (d qR3 qR3)) (f (y rsI qlR) (c qR4 qR4)))))
abbrev uK:=c g4 aS
abbrev oK:=T 1 uK fA
abbrev qR6:=c fA aU
abbrev pe1:=g oK qR6
abbrev qR7:=o pe1 pe1
abbrev oL:=l pcQ qJW
abbrev qR8:=j pe1 oL
abbrev pe2:=h eR Lw
lemma rsJ:Aug 1 9 20 0 0 0 9:=matrix_leaf (by decide)
lemma rsK:Aug 1 9 20 0 0 20 0:=matrix_leaf (by decide)
lemma rsL:Aug 1 5 20 0 0 0 5:=matrix_leaf (by decide)
lemma rsM:Aug 1 5 20 0 0 20 0:=matrix_leaf (by decide)
abbrev A7:=d rsL rsM
abbrev qR9:=d qR8 (c pe2 (c (c dZ mP) A7))
lemma gO:Aug 1 5 19 0 50 9 0:=matrix_leaf (by decide)
abbrev qSA:=c (u a3 aM) (c k3 k3)
abbrev pe3:=i kW bR
abbrev pe4:=c pe3 C4
abbrev qSB:=D 2 gO (B 1 pe4 pe4)
abbrev qSC:=o qSB qSB
lemma rsN:Aug 1 2 5 1 3 1 0:=matrix_leaf (by decide)
abbrev pe5:=c Ab Ab
abbrev qSD:=o dI (h pz7 cJ)
abbrev qSE:=c X9 X9
abbrev qSF:=e (l qSD qSD) qSE
abbrev qSG:=A 84 (A 41 qRR qRR) (C 46 (D 19 qR5 qR5) (B 27 (C 10 (d (w qR7 qR8) (c (h eR (h eR pe2)) (c (c EU pdE) (d rsJ rsK)))) (w qR9 qR9)) (A 14 (A 8 (F 5 (h gO (h gO (h gO (h gO (f gO (d gO qSA)))))) (F 5 (i pcC pcC) (i (D 5 LZ (D 5 ppF (G 3 ppG L0))) (i r5 r5)))) (F 4 qSC qSC)) (B 8 (j (g (l QH (F 1 pe3 pe3)) (c (r c5 (p (h rsN (e dV dV)) oX)) QH)) (j (c (c pe5 pe5) H0) (o CC (r CC CC)))) (A 4 qSF qSF)))))
lemma A8:Aug 1 39 74 0 897 51 0:=matrix_leaf (by decide)
lemma rsO:Aug 1 19 74 0 437 51 0:=matrix_leaf (by decide)
abbrev Js:=g bN lD
abbrev qSH:=t Js Js
abbrev pe6:=g (g FS dQ) (g b1 Qk)
abbrev qSI:=c Dj DB
abbrev Jt:=e (m (g fB eH) (k e0 (k bK jZ))) (c BA qSI)
lemma rsP:Aug 1 20 74 0 460 51 0:=matrix_leaf (by decide)
abbrev qSJ:=w Jt Jt
abbrev qSK:=B 39 A8 (B 39 A8 (C 20 (B 19 rsO (C 10 (w (l qSH qSH) (m (g Js Js) pe6)) (A 5 Jt Jt))) (B 20 rsP (A 10 qSJ qSJ))))
abbrev qSL:=l (g Qm gV) qRV
lemma qSM:Aug 1 2 39 0 26 26 0:=matrix_leaf (by decide)
lemma qSN:Aug 1 3 39 0 39 26 0:=matrix_leaf (by decide)
lemma pe7:Aug 1 3 39 0 39 0 2:=matrix_leaf (by decide)
abbrev pe8:=h qSM (h qSM (d qSN pe7))
abbrev qSO:=e qSL pe8
abbrev qSP:=j qSO qSO
lemma qSQ:Aug 1 2 39 0 52 13 0:=matrix_leaf (by decide)
abbrev A9:=T 1 bG cV
abbrev qSR:=g A9 tQ
abbrev qSS:=o eR qSR
abbrev pe9:=j eR qSL
abbrev qST:=j qSS pe9
abbrev qSU:=F 13 (C 7 qSP (w (e (y (f qSQ qSQ) qSR) pe8) qST)) (C 7 qSP (w (e qSS pe8) qST))
abbrev qSV:=B 91 (B 39 (d A8 (d A8 A8)) qSK) (B 39 (B 26 qSU qSU) qSK)
lemma rsQ:Aug 1 9 74 0 99 63 0:=matrix_leaf (by decide)
lemma rsR:Aug 1 3 74 0 93 43 0:=matrix_leaf (by decide)
abbrev pfA:=c pvH gX
abbrev Ju:=c dZ dZ
abbrev pfB:=e hY (e pb5 pb5)
lemma qSW:Aug 1 10 19 0 40 15 0:=matrix_leaf (by decide)
abbrev Jv:=d (e (j (g tY uJ) (l Ip peL)) (c Ju qSI)) (c pfB (d qSW qSW))
abbrev qSX:=w Jv Jv
abbrev qSY:=C 20 (C 10 (B 12 rsQ (C 9 (q rsR (g (l b1 peH) (g b1 gT))) (k (k (c QZ eI) pfA) (k (c Oq Oq) (k eI (G 3 mF Di)))))) (A 5 Jv Jv)) (A 10 qSX qSX)
lemma qSZ:Aug 1 2 19 0 12 13 0:=matrix_leaf (by decide)
abbrev qS0:=E 1 qSZ (E 1 qSZ eH)
abbrev qS1:=l (d n7 n7) (t qS0 qS0)
lemma qS2:Aug 1 5 74 0 175 39 0:=matrix_leaf (by decide)
abbrev qS3:=x qS2 (A 5 (c (u aR dY) AK) (c (c Kx k0) BC))
lemma qS4:Aug 1 3 74 0 177 15 0:=matrix_leaf (by decide)
lemma rsS:Aug 1 4 74 0 140 39 0:=matrix_leaf (by decide)
abbrev qS5:=c j9 bG
abbrev qS6:=c (t qS5 qS5) qRO
abbrev pfC:=B 9 (j pe6 (e pe6 (d qS4 qS4))) (w (B 4 rsS (l qS6 qS6)) qS3)
abbrev pfD:=D 15 pfC pfC
abbrev qS7:=c sV dD
abbrev qS8:=g eG qS7
abbrev qS9:=g pdB qS8
abbrev qTA:=d peK peK
abbrev qTB:=n (r qS9 qS9) (e qQT (f qTA qTA))
abbrev pfE:=D 5 qTB qTB
lemma pfF:Aug 1 4 37 0 72 19 0:=matrix_leaf (by decide)
abbrev qTC:=q (d pfF pfF) (c (c Oc Ah) (f n8 n8))
abbrev qTD:=q qTC qTC
abbrev qTE:=f kM (d kM pqP)
abbrev qTF:=f (p (O 0 cL lX) (h vQ hQ)) qTE
abbrev qTG:=h MY pYJ
abbrev qTH:=k (g qTF qTF) (n (c Pv (i qTG qTG)) (k (d ND (d ND ND)) (i (m j5 Me) qnD)))
abbrev qTI:=D 5 qTH qTH
abbrev qTJ:=s bJ rE
lemma pfG:Aug 1 9 10 0 30 0 6:=matrix_leaf (by decide)
abbrev qTK:=i (d pfG pfG) e6
abbrev qTL:=d lQ lQ
abbrev qTM:=O 0 (B 1 gF (i iL KG)) pWC
abbrev qTN:=e oE oE
abbrev qTO:=h eK qTN
abbrev qTP:=e (c (m BW (q BW (q i4 (g u4 pV)))) (d Dg Dg)) (d qTO qTO)
abbrev qTQ:=n qTP qTP
abbrev qTR:=o (d tR tR) (f (g pAR pAR) (f f8 f8))
abbrev qTS:=c pe0 pe0
abbrev pfH:=g jR jR
abbrev qTT:=o qTS (f pfH LW)
lemma qTU:Aug 1 10 19 0 30 16 0:=matrix_leaf (by decide)
abbrev qTV:=d qTU qTU
abbrev pfI:=e pBN Ep
abbrev qTW:=o Jr (h Do rT)
lemma pfJ:Aug 1 10 37 0 110 26 0:=matrix_leaf (by decide)
abbrev pfK:=g bN A9
abbrev qTX:=t pfK pfK
abbrev qTY:=d iG (d iG kJ)
abbrev qTZ:=d (B 2 (i s2 s2) (e h9 TK)) (i qTY qTY)
lemma qT0:Aug 1 5 19 0 25 14 0:=matrix_leaf (by decide)
abbrev qT1:=d qT0 (d qT0 lR)
lemma Ba:Aug 1 10 19 0 50 14 0:=matrix_leaf (by decide)
abbrev qT2:=A 5 (H 2 qTZ qTZ) (x (e qT1 qT1) (x Ba (x Ba (x Ba (j QB (o iB QB))))))
abbrev qT3:=c Ju (c k1 DB)
abbrev qT4:=d (e (m peN peM) qT3) (c pfB (d Ba Ba))
abbrev qT5:=w qT4 qT4
lemma rsT:Aug 1 5 19 0 0 0 5:=matrix_leaf (by decide)
lemma qT6:Aug 1 5 19 0 0 19 0:=matrix_leaf (by decide)
abbrev pfL:=d rsT qT6
abbrev pfM:=c Ju pfL
abbrev qT7:=e (j (g fB A9) (l Iy He)) pfM
lemma rsU:Aug 1 2 9 0 9 5 0:=matrix_leaf (by decide)
abbrev qT8:=f zI rsU
abbrev qT9:=g (c hW hW) pe4
lemma pfN:Aug 1 20 37 0 260 24 0:=matrix_leaf (by decide)
lemma qUA:Aug 1 3 37 0 72 13 0:=matrix_leaf (by decide)
abbrev qUB:=m qUA (m qUA (k (c fN fN) (k fN YJ)))
abbrev qUC:=j qUB qUB
abbrev qUD:=A 299 (F 198 qSV (B 114 (B 42 qSY qSY) (C 60 (C 30 (D 15 (E 5 (l qS1 qS1) (x qS2 qS3)) pfC) pfD) (C 30 pfD pfD)))) (F 169 qSV (B 85 (F 42 (F 22 (C 10 pfE pfE) (C 12 pfE (D 6 qTD qTD))) (F 22 (C 10 qTI qTI) (F 12 (F 5 (d (d (j (t HU HU) (k rO qTJ)) qK9) (d qTK qTK)) (F 2 (H 0 (d p0Z (e FA FA)) (f qTL qTL)) (H 1 qTM qTM))) (F 6 qTQ qTQ)))) (F 42 (F 18 (B 15 (F 6 (F 2 qTR qTR) (z (y (d qqP qrS) (f (g Qy Qy) (c LW LW))) (l qTT qTT))) (w (B 10 (c pfB qTV) (A 5 (F 2 pfI (e qPH B4)) (G 2 pfI qTW))) (x pfJ (x pfJ (x pfJ (j qTX (y pfK qTX))))))) (C 9 qT2 qT2)) (B 22 (F 10 qT5 qT5) (B 12 (F 5 (e qT7 (e pfM pfM)) (o (l (e (h Yu qIX) qyA) (G 1 (i (h qT8 k5) sL) (e gV (u aG pm2)))) (r qT9 qT9))) (F 12 (d pfN (d pfN pfN)) (v qUC qUC)))))))
abbrev qUE:=B 1254 (C 166 qSG qSG) (B 627 qUD qUD)
lemma rwZ:Aug 74 86 157 3172 0 0 0:=D 1586 qUE qUE
abbrev pfO:=p iL oX
abbrev qUF:=f lS (d h3 h3)
abbrev qUG:=e oE qTN
abbrev pfP:=h eK (h eK qUG)
lemma Bb:Aug 1 3 19 0 24 11 0:=matrix_leaf (by decide)
lemma qUH:Aug 1 3 19 0 27 10 0:=matrix_leaf (by decide)
lemma rsV:Aug 1 2 3 0 1 3 0:=matrix_leaf (by decide)
lemma qUI:Aug 1 5 19 0 40 11 0:=matrix_leaf (by decide)
abbrev qUJ:=d qUI qUI
abbrev qUK:=d qUJ qUJ
lemma rsW:Aug 1 5 38 0 80 22 0:=matrix_leaf (by decide)
lemma iI:Aug 1 9 75 0 243 48 0:=matrix_leaf (by decide)
abbrev Bc:=c A9 lE
abbrev pfQ:=g Hf Bc
abbrev qUL:=g gT gT
abbrev pfR:=w (D 2 pfQ pfQ) (m pfQ (l (g b1 dQ) qUL))
abbrev qUM:=B 9 iI (B 9 iI (B 9 iI pfR))
abbrev qUN:=B 9 iI qUM
lemma pfS:Aug 1 11 75 0 528 27 0:=matrix_leaf (by decide)
abbrev qUO:=d pfS pfS
abbrev qUP:=d qUO qUO
abbrev pfT:=g bN uJ
abbrev qUQ:=r pfT pfT
abbrev qUR:=g peL dQ
abbrev pfU:=c pQ iC
abbrev qUS:=c lR pfU
abbrev qUT:=e (j (g iB iB) qUR) qUS
abbrev qUU:=A 5 (j qUQ (o pfT qUQ)) qUT
lemma qUV:Aug 1 10 37 0 90 28 0:=matrix_leaf (by decide)
lemma qUW:Aug 1 2 19 0 28 5 0:=matrix_leaf (by decide)
lemma qUX:Aug 1 2 9 0 14 2 0:=matrix_leaf (by decide)
abbrev Jw:=c (f qUW qUW) (c (f qUX qUX) cB)
abbrev qUY:=e Jw Jw
abbrev qUZ:=c (g kH (g cX (h iO Br))) (c kH (c IV IV))
lemma pfV:Aug 1 3 37 0 66 15 0:=matrix_leaf (by decide)
abbrev pfW:=c fN Hz
abbrev qU0:=i jN jN
abbrev qU1:=c j6 qU0
abbrev qU2:=x qUU (j (t qUZ qUZ) (k (h pfV (h pfV (h pfV (c ptW pfW)))) (c (k j6 pBO) qU1)))
abbrev qU3:=B 15 (c (d qUV qUV) (e Jw (e qUY qUY))) qU2
abbrev Jx:=E 30 (B 15 qUU qU3) (D 15 qU2 qU3)
abbrev qU4:=C 55 Jx Jx
abbrev qU5:=B 55 Jx Jx
abbrev qU6:=C 110 qU5 qU5
lemma rsX:Aug 1 10 37 0 180 19 0:=matrix_leaf (by decide)
lemma qU7:Aug 1 3 37 0 21 30 0:=matrix_leaf (by decide)
lemma rsY:Aug 1 3 18 0 9 15 0:=matrix_leaf (by decide)
abbrev qU8:=c KS aF
abbrev pfX:=g jY qU8
abbrev qU9:=t pfX pfX
abbrev qVA:=y pfX qU9
lemma rsZ:Aug 1 8 10 0 40 5 0:=matrix_leaf (by decide)
lemma rs0:Aug 1 8 10 0 40 0 4:=matrix_leaf (by decide)
lemma pfY:Aug 1 10 20 0 100 10 0:=matrix_leaf (by decide)
abbrev qVB:=d MF pfY
lemma rs1:Aug 1 4 75 0 81 55 0:=matrix_leaf (by decide)
abbrev Jy:=c AQ oE
lemma qVC:Aug 1 2 38 0 40 18 0:=matrix_leaf (by decide)
lemma qVD:Aug 1 2 37 0 37 0 1:=matrix_leaf (by decide)
abbrev qVE:=f eK eK
abbrev qVF:=y (c Jy (f qVC qVC)) (l (f qVD qVD) (l qVE (l bG Fn)))
lemma rs2:Aug 1 6 37 0 108 19 0:=matrix_leaf (by decide)
lemma pfZ:Aug 1 6 20 0 60 0 3:=matrix_leaf (by decide)
lemma Bd:Aug 1 6 20 0 60 10 0:=matrix_leaf (by decide)
abbrev qVG:=d pfZ Bd
abbrev qVH:=C 10 (A 5 (x rsX (o (m qU7 (k (h rsY (S 0 e7 e7)) (k zH BS))) (y qU7 (B 2 pfF (c (c (t d7 d7) BD) pkT))))) (d (j qU9 qVA) (c (i (d rsZ rs0) GA) qVB))) (v (D 4 rs1 (B 2 qVF qVF)) (k (n rs2 (k (f Y1 Y1) (k X0 (n EM (G 3 xF rE))))) (d qVA (c (c N0 Eb) qVG))))
abbrev qVI:=e Jy Jy
abbrev qVJ:=e Jy (e qVI qVI)
lemma qVK:Aug 1 10 38 0 220 16 0:=matrix_leaf (by decide)
abbrev qVL:=f gK gK
abbrev qVM:=c (B 1 pb2 (u aZ hH)) (f cU cU)
abbrev qVN:=f gN gN
lemma rs3:Aug 1 6 38 0 120 18 0:=matrix_leaf (by decide)
abbrev qVO:=l bK h9
lemma qVP:Aug 1 3 38 0 87 9 0:=matrix_leaf (by decide)
lemma rs4:Aug 1 2 75 0 81 35 0:=matrix_leaf (by decide)
lemma qVQ:Aug 1 10 38 0 160 22 0:=matrix_leaf (by decide)
abbrev qVR:=c rW rQ
lemma rs5:Aug 1 3 19 0 15 14 0:=matrix_leaf (by decide)
lemma rs6:Aug 1 3 38 0 48 22 0:=matrix_leaf (by decide)
abbrev Jz:=c bM bU
lemma rs7:Aug 1 4 19 0 52 6 0:=matrix_leaf (by decide)
abbrev qVS:=B 1 rs7 (c qf1 pzQ)
abbrev qVT:=C 10 (x (c qVJ (d qVK qVK)) (j (g (g qVL qVM) (c qVM qVN)) (k (c (c Ql Ql) (d rbX qUG)) (n rs3 (e (g qVO dQ) (d qVP qVP)))))) (B 10 (h rs4 (c qVJ (d qVQ qVQ))) (w (k (D 2 (c (h pBS nY) (h pG o0)) (g Ip kF)) (g (l h0 (D 2 f0 pz7)) (c Il kD))) (y (k (c (c qVR qVR) (d rs5 iA)) (q rs6 (c y2 Jz))) (g (g qVL qVS) (c qVS qVN)))))
abbrev qVU:=H 400 (B 220 (B 110 (C 27 (C 9 (D 9 (A 5 (k (h (B 2 tR (g pfO pfO)) (c qUF qUF)) (n (h eK pfP) (j (f Bb (f qUH (c (u rsV NA) cU))) (m Bb (c x5 u3))))) (E 5 (c qUK qUK) (D 5 rsW (d (c qOK MG) (c pdN pdN))))) qUM) (D 9 (d iI iI) (B 9 iI (B 9 iI (B 9 iI qUN))))) (e (D 9 (B 9 pfR pfR) qUN) (d pfS (d qUP qUP)))) qU4) qU6) (B 220 (B 110 (B 30 (C 20 qVH qVH) (C 15 qVT qVT)) qU4) qU6)
abbrev qVV:=H 785 qVU qVU
lemma rw0:Aug 75 84 156 3140 0 0 0:=F 1570 qVV qVV
abbrev qVW:=m pqV BS
abbrev pf0:=e hD hD
abbrev qVX:=h pnH (h cQ pf0)
abbrev qVY:=l (G 3 qVX (i (m aA B0) B4)) (G 2 qVX qTW)
abbrev qVZ:=w (c (k (a 0 Ce Lu) (j (c Lv Lv) qVW)) (c (O 0 dF e5) (i tW tW))) qVY
lemma JA:Aug 1 5 38 0 75 23 0:=matrix_leaf (by decide)
abbrev pf1:=e (g (l hU (B 2 iY pfH)) (g hU peY)) (d JA (c Ju (c k1 dY)))
abbrev qV0:=c dQ iA
abbrev qV1:=t qV0 (T 1 qtP Ii)
lemma Be:Aug 1 4 39 0 39 0 3:=matrix_leaf (by decide)
abbrev JB:=c oE (f pG pG)
abbrev JC:=h pC JB
abbrev pf2:=h pC JC
abbrev pf3:=d Be pf2
abbrev Bf:=q A3 A3
abbrev pf4:=E 6 pe7 Bf
lemma rs8:Aug 1 5 39 0 39 0 4:=matrix_leaf (by decide)
abbrev qV2:=f pe7 JC
abbrev pf5:=h A3 qV2
abbrev qV3:=j pf3 pf5
abbrev qV4:=v qV3 (v (h Lw qV2) pf4)
abbrev Bg:=F 39 (F 15 (C 8 qVZ qVZ) (C 7 (w pf1 qVY) (z pf1 (o qV1 qV1)))) (F 18 (C 9 (v (v pf3 pf4) (v (d rs8 (h pC pf2)) pf4)) (v qV3 (j pf5 pf5))) (C 9 qV4 qV4))
lemma rs9:Aug 1 4 19 0 12 16 0:=matrix_leaf (by decide)
abbrev qV5:=T 0 (c mK h6) V6
abbrev qV6:=h rs9 qV5
lemma rtA:Aug 1 5 38 0 70 24 0:=matrix_leaf (by decide)
abbrev pf6:=c j4 aA
abbrev pf7:=c gU W2
lemma pf8:Aug 1 5 10 0 15 7 0:=matrix_leaf (by decide)
abbrev qV7:=d pf8 jK
abbrev qV8:=p (Z 9 3 0 (V (n Jn (n Jn XT))) (V (U (f nN (d dZ dZ))))) (W 0 poS (i qV7 qV7))
abbrev qV9:=h peT Kn
lemma rtB:Aug 1 10 39 0 78 0 8:=matrix_leaf (by decide)
abbrev pf9:=j A2 (l (g Qm vM) qbL)
abbrev JD:=j (e A2 A2) pf9
abbrev qWA:=n rtB JD
abbrev qWB:=j (j (f qV9 qV9) qRT) qWA
abbrev qWC:=A 12 (v (D 5 (c qV6 qV6) (D 5 rtA (d (m (g lD lD) (g peH pf6)) (c pf7 pf7)))) (k qV8 qV8)) (B 6 (j (j (e kP kP) (m qGU pbP)) (e qGV uB)) qWB)
lemma rtC:Aug 1 9 18 0 54 12 0:=matrix_leaf (by decide)
lemma rtD:Aug 1 9 18 0 54 0 6:=matrix_leaf (by decide)
lemma rtE:Aug 1 5 38 0 45 29 0:=matrix_leaf (by decide)
abbrev qWD:=l pb0 (c qGO pO)
abbrev qWE:=B 4 rtE (B 2 qWD qWD)
abbrev pgA:=C 8 (n (c (d rtC rtD) (p Nz (e Nr Gu))) (c (G 3 (i dF j6) (e YJ (i k8 k8))) (p (h mE (f e7 e7)) (i pv6 pv6)))) (z qWE qWE)
lemma rtF:Aug 1 3 38 0 9 35 0:=matrix_leaf (by decide)
abbrev qWF:=q (c (c jA h3) (c (i Ks Ks) uX)) (m rtF (c (k zH Qr) (f gI gI)))
abbrev qWG:=j qWF qWF
abbrev JE:=C 45 (C 23 qWC qWC) (A 23 (F 11 pgA pgA) (F 12 pgA (v qWG qWG)))
abbrev qWH:=f pmF (f K5 vD)
lemma pgB:Aug 1 6 19 0 19 0 5:=matrix_leaf (by decide)
abbrev qWI:=r Bc Bc
abbrev qWJ:=o Bc qWI
abbrev qWK:=e Qv Qv
abbrev qWL:=v (d pf1 (c qRX qH8)) (q (g (l (u kX (O 0 kX pxB)) (F 1 qWH qWH)) (d (e A9 (e CB CB)) (d pgB (d pgB pgB)))) (d qWJ (c qWK qWK)))
abbrev qWM:=C 9 qWL qWL
lemma JF:Aug 1 6 38 0 138 15 0:=matrix_leaf (by decide)
abbrev qWN:=d JF JF
abbrev qWO:=n JF (n JF (c (k (f fN fN) (n CQ LU)) (f pfW pfW)))
abbrev qWP:=q (d qWN qWN) qWO
lemma qWQ:Aug 1 10 38 0 60 32 0:=matrix_leaf (by decide)
lemma qWR:Aug 1 10 11 0 10 10 0:=matrix_leaf (by decide)
abbrev pgC:=g qP4 (g qP3 (c pAJ uV))
abbrev qWS:=q pgC pgC
abbrev qWT:=d JA (d JA JA)
lemma pgD:Aug 1 10 38 0 150 23 0:=matrix_leaf (by decide)
abbrev qWU:=d pgD (d pgD pgD)
abbrev qWV:=e (f qWO (f qWT qWT)) (d qWU qWU)
abbrev qWW:=c pzH (c dN pM)
abbrev qWX:=g jY p6F
abbrev qWY:=o (c (c KN lJ) (h pG A4)) (r qWX qWX)
lemma rtG:Aug 1 10 76 0 140 62 0:=matrix_leaf (by decide)
abbrev pgE:=c gT Jd
abbrev pgF:=g qUL pgE
abbrev qWZ:=q pgF pgF
abbrev pgG:=B 15 rtG (E 12 pgF (v qWZ qWZ))
abbrev qW0:=c k1 My
lemma qW1:Aug 1 10 19 0 60 13 0:=matrix_leaf (by decide)
abbrev qW2:=d (e (m (g eH eH) (g qVO gT)) (c qW0 lR)) (c (i (e aA (d YO YO)) poS) (d qW1 qW1))
abbrev qW3:=h bQ VX
abbrev qW4:=F 2 (j qqJ (e (j aU Aa) (h xK Aq))) (o (e (h xK aU) (c y5 y5)) (g qW3 qW3))
abbrev qW5:=A 10 (w qW2 qW2) (x qW4 qW4)
abbrev JG:=F 50 (C 20 (C 15 (A 4 (B 2 (c pfP pfP) (r qWW qWW)) (B 2 qWY qWY)) pgG) qW5) (C 30 qW5 (C 15 pgG pgG))
lemma pgH:Aug 1 9 9 0 27 0 6:=matrix_leaf (by decide)
lemma qW6:Aug 1 9 10 0 60 0 3:=matrix_leaf (by decide)
abbrev qW7:=c (W 0 pgH pgH) (d qW6 qW6)
lemma rtH:Aug 1 9 20 0 90 10 0:=matrix_leaf (by decide)
lemma pgI:Aug 1 9 9 0 45 0 4:=matrix_leaf (by decide)
abbrev qW8:=c (c WM (c mK pxA)) Wk
abbrev qW9:=p r8 (i m3 m3)
abbrev qXA:=c dJ dO
abbrev qXB:=d pf8 pf8
lemma rtI:Aug 1 4 10 1 27 0 0:=matrix_leaf (by decide)
abbrev qXC:=h rtI (u fF (i RL RL))
abbrev qXD:=c (u Mf qxD) (i Wo Wo)
abbrev qXE:=r qXD qXD
abbrev qXF:=v (z (k (d qW7 qW7) (n rtH (k (d pgI (d pgI pgI)) pbK))) (z qW8 (h (o KL KL) qW8))) (A 4 (o (d qW9 qW9) (G 2 (e (f qXA qXA) (d qXB qXB)) (F 1 qXC qXC))) (F 2 qXE qXE))
abbrev qXG:=c pl5 cD
lemma qXH:Aug 1 2 19 0 22 8 0:=matrix_leaf (by decide)
abbrev JH:=c nB aL
abbrev qXI:=k JH (c n4 Uj)
lemma qXJ:Aug 1 9 39 0 78 0 7:=matrix_leaf (by decide)
abbrev pgJ:=e kO kO
abbrev qXK:=t (g pgJ (c peU fT)) (g (c (p rV gD) cJ) Hv)
abbrev qXL:=c (c (S 0 mK z8) V6) Wk
abbrev pgK:=g DY vM
abbrev JI:=l pgK (r oZ oZ)
lemma rtJ:Aug 1 3 39 0 72 15 0:=matrix_leaf (by decide)
lemma rtK:Aug 1 3 19 0 6 17 0:=matrix_leaf (by decide)
abbrev qXM:=d oJ (d oJ oJ)
abbrev qXN:=c jZ u0
abbrev qXO:=i KK pqX
lemma rtL:Aug 1 5 39 0 75 24 0:=matrix_leaf (by decide)
abbrev qXP:=g qrR Hv
lemma rtM:Aug 1 5 19 0 10 17 0:=matrix_leaf (by decide)
abbrev qXQ:=f wC wC
lemma qXR:Aug 1 5 10 0 5 9 0:=matrix_leaf (by decide)
abbrev qXS:=m (l qRP pRU) (k (h rtM (c qRI peV)) (c (L 3 (H 0 qXQ qXQ) (n nZ (n nZ (W 3 nZ Du)))) (h qXR peV)))
lemma pgL:Aug 1 2 39 0 24 27 0:=matrix_leaf (by decide)
lemma rtN:Aug 1 9 19 0 38 0 7:=matrix_leaf (by decide)
abbrev pgM:=k (d rtN (e oE (h eK qHY))) qIF
lemma rtO:Aug 1 4 21 0 12 18 0:=matrix_leaf (by decide)
lemma pgN:Aug 1 2 21 0 6 18 0:=matrix_leaf (by decide)
abbrev qXT:=h pgN (h pgN (f pgN l3))
abbrev qXU:=e Cw Cw
lemma rtP:Aug 1 5 21 0 45 12 0:=matrix_leaf (by decide)
lemma rtQ:Aug 1 2 21 0 9 18 0:=matrix_leaf (by decide)
abbrev qXV:=i mL mL
lemma pgO:Aug 1 5 21 0 30 15 0:=matrix_leaf (by decide)
abbrev qXW:=d pgO (d pgO (c dZ qO))
abbrev qXX:=e (q Cw (k qXV (G 2 (B 1 KF qA) (y pqG pq4)))) (d pgO qXW)
abbrev qXY:=n qXU (c (i qVW (i k6 k6)) (e pnA pnA))
abbrev qXZ:=q qXY qXY
abbrev qX0:=c (c jI jI) paC
lemma rtR:Aug 1 10 21 0 30 18 0:=matrix_leaf (by decide)
abbrev pgP:=h Cs p1P
lemma rtS:Aug 1 5 21 0 21 0 4:=matrix_leaf (by decide)
lemma rtT:Aug 1 5 21 0 20 17 0:=matrix_leaf (by decide)
abbrev qX1:=B 1 rtT (c (p (f u1 pA) sR) pMR)
abbrev qX2:=c cX (c Es Es)
lemma qX3:Aug 1 3 21 0 36 9 0:=matrix_leaf (by decide)
abbrev qX4:=m qX3 (m qX3 (k hD (p (n c3 kY) pu4)))
lemma rtU:Aug 1 5 21 0 10 19 0:=matrix_leaf (by decide)
abbrev qX5:=d dA qM4
abbrev qX6:=e (q (c jA CM) (m pn0 (q pn0 (q pP Cs)))) (c (H 0 qX5 qX5) (f v1 (d v1 (p aM ptN))))
abbrev pgQ:=F 6 (B 6 (e (e tI tI) (e kV (h cK p1L))) (j (j (f qX2 qX2) qX4) (e qX4 (d rtU (c s2 ppU))))) (j qX6 qX6)
abbrev qX7:=f pbO (d Be (d Be Be))
abbrev pgR:=e JB JB
abbrev JJ:=h pC pgR
abbrev qX8:=Z 20 0 0 (U (V (U lK))) (V (U pJ))
abbrev qX9:=c qX8 qX8
abbrev qYA:=k bK n4
lemma JK:Aug 1 2 19 0 16 11 0:=matrix_leaf (by decide)
abbrev qYB:=r oI oI
lemma qYC:Aug 1 5 19 0 19 0 4:=matrix_leaf (by decide)
abbrev qYD:=d qYC qYC
abbrev qYE:=f sG (H 0 qP qP)
abbrev qYF:=F 1 qYE qYE
abbrev qYG:=B 12 (v (e qX7 (d plN (d plN JJ))) (j qX7 (f (n Be pbO) pf3))) (v (Y 21 0 6 (c qRK (c qX9 qX9)) (U (B 6 (h peT (e Kn Kn)) (k (h qYA (c lY sQ)) TJ)))) (E 6 (c (c (u (d oX oX) r5) (c r5 r5)) (c plM plM)) (A 4 (f (y JK qYB) (d qYD qYD)) (l qYF qYF))))
lemma rtV:Aug 1 6 39 0 39 0 5:=matrix_leaf (by decide)
abbrev qYH:=n (e (j plU (c (c h4 aW) k9)) JJ) (j (f uD uD) (n rtV (j BV qRW)))
abbrev qYI:=e nW nW
lemma rtW:Aug 1 3 39 0 45 24 0:=matrix_leaf (by decide)
lemma rtX:Aug 1 2 39 0 22 28 0:=matrix_leaf (by decide)
abbrev qYJ:=h rtX (c fM aU)
abbrev qYK:=B 6 (c (p pd9 (i eL pd9)) (i qYI qYI)) (j (m rtW (f (k Jz qXN) qYJ)) (m qYJ (k (f Jz Jz) (c Qr (c hQ hQ)))))
abbrev qYL:=C 12 (A 6 qYH qYH) (A 6 qYK qYK)
abbrev pgS:=B 48 (A 21 qYG qYG) (B 24 qYL qYL)
abbrev qYM:=A 776 (B 385 (B 252 (B 70 Bg Bg) (B 161 JE (B 91 Bg JE))) (B 203 (B 91 JE JE) (B 133 Bg (B 63 Bg (F 27 (F 18 qWM qWM) (v (C 15 (k qWP qWP) (B 15 (c (d qWQ qWQ) (c qTV (p (e aA (d QQ QQ)) (d qWR qWR)))) (C 9 qWS (E 6 pgC qWS)))) (k qWV qWV))))))) (B 360 (B 234 (B 91 JG JG) (B 143 JG (B 52 JG (C 26 (A 13 qXF qXF) (C 13 (A 6 (z (d (j (e qXG qXG) (m (c (f qXH qXH) Fl) qXI)) (d qXJ qXJ)) (o qXK qXK)) (j (j qXL (f JI (h rtJ (c (d rtK JH) (c HC HC))))) (m (c (c (f pS pS) qN) (c qN qN)) (h JI qXL)))) (A 6 (w (h (l (c hU Gl) qRS) (c (f qXM qXM) (c qbN XY))) (d (e (m KL (k KM qXN)) pe2) (c (p KZ (i pO pO)) (c qXO qXO)))) (j (j (c qV5 (c Ac qo4)) (n rtL (c (c (p Mj o6) KA) (c KA KA)))) (y (S 0 (c (T 1 h1 pyB) kA) pz9) (t qXP qXP))))))))) (C 180 (D 90 (A 45 (B 24 (C 11 (D 5 qXS qXS) (D 6 (n (e (y pgL (g eH uE)) (c (e iA iA) (c iE Dt))) pgM) (n pgM pgM))) (F 12 (E 6 (n (e (q rtO (f v5 (d Wd Wd))) (d qXT qXT)) (n qXU (e (n rtP (m rtQ pmZ)) Cz))) (n qXX qXX)) (v qXZ qXZ))) (B 24 (B 12 (F 5 (j (h (g (p g2 vD) (E 1 vE (t vE (c g7 b3)))) (f qX0 qX0)) (e (d (m Ca pqW) Vf) qXW)) (o (n rtR (e pgP (d rtS Vf))) (r qX1 qX1))) pgQ) (B 12 pgQ pgQ))) pgS) (D 90 pgS pgS)))
lemma rw1:Aug 76 82 155 3106 0 0 0:=D 1553 qYM qYM
abbrev pgT:=g (g dQ dQ) pgE
abbrev qYN:=q pgT pgT
lemma pgU:Aug 1 10 76 0 530 23 0:=matrix_leaf (by decide)
abbrev qYO:=f fD cU
abbrev JL:=h Ij qo5
abbrev qYP:=j (e (c qYO MJ) JL) (e (m Ij qqS) JL)
abbrev qYQ:=g (d pD (d pD pD)) (h fD N3)
abbrev qYR:=r qYQ qYQ
abbrev pgV:=d gO (d gO gO)
abbrev qYS:=F 7 (B 4 qYP qYP) (n (F 2 qYR qYR) (i (e (m qUH (c sD (f bU bU))) pgV) (e pgV pgV)))
abbrev qYT:=c uJ fM
abbrev qYU:=g kF kF
abbrev qYV:=c pf6 gI
lemma qYW:Aug 1 5 76 0 265 23 0:=matrix_leaf (by decide)
abbrev pgW:=e (j (g qYT qYT) (g qYU qYV)) (d qYW qYW)
abbrev pgX:=d (j (t QC QC) (k e5 (n EM (s l1 rE)))) (p qPI (i peC peC))
abbrev Bh:=F 2 mS (h Do N3)
lemma rtY:Aug 1 5 19 0 45 10 0:=matrix_leaf (by decide)
abbrev qYX:=d rtY MG
abbrev qYY:=D 25 pgW (B 20 pgW (A 10 (A 5 pgX pgX) (A 5 pgX (d (G 2 (e (q CD Dp) mS) Bh) (e qYX qYX)))))
abbrev pgY:=D 30 qYY qYY
abbrev qYZ:=f m5 m5
abbrev qY0:=k (H 0 qYZ qYZ) (H 0 (n pDM (m OY (q Ea qk2))) (f Zu Zu))
abbrev qY1:=g pnZ (e (G 1 hJ Fk) (p bP jD))
abbrev qY2:=B 1 qY1 qY1
abbrev qY3:=g (d uW uW) qDK
abbrev qY4:=t qY3 qY3
abbrev qY5:=F 7 (z qY0 (B 2 qY2 qY2)) (z qY0 (D 2 qY4 qY4))
abbrev pgZ:=A 14 qY5 qY5
lemma rtZ:Aug 1 5 38 0 85 21 0:=matrix_leaf (by decide)
abbrev qY6:=G 5 bP Kx
abbrev qY7:=A 5 u6 qY6
abbrev pg0:=x rtZ (A 5 MG qY7)
lemma pg1:Aug 1 19 21 0 266 7 0:=matrix_leaf (by decide)
lemma rt0:Aug 1 9 21 0 63 14 0:=matrix_leaf (by decide)
lemma qY8:Aug 1 9 21 0 63 0 6:=matrix_leaf (by decide)
abbrev qY9:=f (d i4 i4) zL
abbrev qZA:=f (y rcC (l aH Li)) p7A
lemma qZB:Aug 1 11 21 0 154 7 0:=matrix_leaf (by decide)
lemma qZC:Aug 1 9 21 0 126 7 0:=matrix_leaf (by decide)
abbrev qZD:=F 7 (B 7 (e (d rt0 qY8) (d pqZ pqZ)) (z (k (i qY9 qY9) qK6) (o qZA qZA))) (B 7 (e (e Lb Lb) (d qZB qZB)) (C 7 (d I9 (d qZC qZC)) (A 5 Bh (i MD iN))))
abbrev qZE:=B 14 qZD qZD
abbrev qZF:=c qS8 p6M
lemma qZG:Aug 1 7 76 0 371 23 0:=matrix_leaf (by decide)
abbrev qZH:=D 168 (E 120 (B 60 (B 30 (e (E 12 pgT (v qYN qYN)) (d pgU (d pgU pgU))) (A 15 qYS qYS)) pgY) (D 60 pgY pgY)) (D 91 (B 49 pgZ (B 28 (c (C 11 (w pg0 pg0) (v pg0 (B 6 rfV (k pzK pzK)))) (i (e (h Kc (d rbW pkM)) (e Cz Cz)) (d pg1 (d pg1 pg1)))) pgZ)) (B 35 (A 28 qZE qZE) (B 28 (o pgW (e (g qZF qZF) (d qZG qZG))) pgZ)))
lemma rt1:Aug 1 2 38 0 38 0 1:=matrix_leaf (by decide)
lemma rt2:Aug 1 2 38 0 38 19 0:=matrix_leaf (by decide)
abbrev qZI:=f rt1 rt2
abbrev pg2:=c (T 1 jY (c (T 1 dC pH) aF)) qZI
abbrev Bi:=r pg2 pg2
abbrev pg3:=j Bi (o pg2 Bi)
abbrev qZJ:=w pg3 pg3
abbrev qZK:=v Bi (k (e (c (k a7 n4) Kz) (c Kz Kz)) (o (c oI qVE) (l qRG qYB)))
abbrev qZL:=h pgL A2
abbrev qZM:=j (h pgL qZL) pf9
abbrev JM:=v (j qRU qWA) qWB
abbrev qZN:=A 12 JM JM
abbrev pg4:=B 48 (F 26 (C 10 (w (o Bi Bi) pg3) qZJ) (C 16 qZJ (C 8 qZK qZK))) (C 24 qZN qZN)
lemma pg5:Aug 1 3 76 0 123 35 0:=matrix_leaf (by decide)
lemma rt3:Aug 1 3 76 0 105 42 0:=matrix_leaf (by decide)
abbrev JN:=c (c y2 Ff) (c Ff Ff)
abbrev pg6:=q JN JN
lemma pg7:Aug 1 3 76 0 105 41 0:=matrix_leaf (by decide)
lemma pg8:Aug 1 10 76 0 410 35 0:=matrix_leaf (by decide)
abbrev qZO:=B 24 (C 15 (C 9 (E 9 (f pg5 (d pg5 pg5)) (k (k (p o1 (c j3 j3)) pfA) (c pfA (c (u cE C7) pp7)))) (j (E 6 rt3 pg6) (m pg7 (m pg7 (q pg7 JN))))) (e (E 12 JN (v pg6 pg6)) (d pg8 (d pg8 pg8)))) (F 12 JM JM)
abbrev qZP:=B 207 (B 93 pg4 pg4) (B 114 pg4 (F 57 qZO qZO))
abbrev qZQ:=H 786 (H 393 qZH qZH) (B 393 qZP qZP)
lemma rw2:Aug 76 83 156 3144 0 0 0:=F 1572 qZQ qZQ
lemma rt4:Aug 1 77 78 0 1575 0 57:=matrix_leaf (by decide)
lemma qZR:Aug 1 2 78 0 48 54 0:=matrix_leaf (by decide)
abbrev pg9:=c u2 aA
abbrev phA:=g fM tQ
abbrev qZS:=v (j (m qZR (g (g kF oH) (g gI pg9))) (m qZR (g (r phA phA) (g pgJ (c gV fT))))) (k JD JD)
abbrev phB:=j qZL pf9
abbrev qZT:=k phB phB
abbrev qZU:=j (f kP kP) (m kP (l (g vK peU) GD))
lemma rt5:Aug 1 9 10 0 30 7 0:=matrix_leaf (by decide)
abbrev phC:=i (p qA iT) pqO
abbrev qZV:=l (F 1 (d rt5 pfG) phC) (F 1 phC phC)
abbrev qZW:=v (j phB qZM) (j qZM JD)
abbrev qZX:=A 12 qZW qZW
lemma qZY:Aug 1 3 77 0 147 28 0:=matrix_leaf (by decide)
lemma qZZ:Aug 1 2 77 0 98 28 0:=matrix_leaf (by decide)
abbrev qZ0:=c lD lE
abbrev qZ1:=g qZ0 uG
abbrev qZ2:=o qZ1 qZ1
abbrev phD:=E 8 (f qZZ qZZ) (z qZ2 qZ2)
lemma rt6:Aug 1 6 10 0 19 7 0:=matrix_leaf (by decide)
lemma rt7:Aug 1 3 38 0 67 16 0:=matrix_leaf (by decide)
lemma rt8:Aug 1 4 19 0 20 14 0:=matrix_leaf (by decide)
lemma rt9:Aug 1 2 19 1 18 0 0:=matrix_leaf (by decide)
abbrev qZ3:=c cX IV
abbrev qZ4:=E 1 rt7 (c (B 1 rt8 (h rt9 gN)) (f qZ3 qZ3))
abbrev phE:=h Dp rT
abbrev qZ5:=d oG (d oG oG)
abbrev qZ6:=c C1 C1
abbrev phF:=i iF iF
abbrev phG:=j (f pcW pcW) qH2
abbrev qZ7:=B 18 (C 16 (C 8 (v (d qZY qZY) (k (e (g He Qk) (c iA gI)) (o uG (r uG uG)))) phD) (C 8 phD phD)) (F 9 (F 5 (o (r (g Xn (g zL (c OE (d oN b3)))) (c (g j6 (B 1 rt6 (u d2 n3))) (c j6 Jl))) (r qZ4 qZ4)) (F 2 (e (c (j rT phE) (i qZ5 qZ5)) qSE) (e (h qH1 (e Hi Hi)) (e qZ6 qZ6)))) (v (j (c (c qrV phF) (c phF phF)) phG) (j phG phG)))
lemma Bj:Aug 1 37 77 0 740 57 0:=matrix_leaf (by decide)
abbrev phH:=g (c iB uK) oK
abbrev phI:=g dQ oH
abbrev phJ:=l qV0 phI
abbrev phK:=m phH phJ
abbrev phL:=w (D 2 phH phH) phK
abbrev oM:=C 10 phL (w phK phK)
lemma kS:Aug 1 19 77 0 380 57 0:=matrix_leaf (by decide)
abbrev phM:=B 19 kS (B 19 kS oM)
abbrev qZ8:=C 38 (B 37 Bj (B 37 Bj (C 19 (C 9 phL phL) oM))) (C 19 phM phM)
lemma ruA:Aug 1 2 75 0 40 55 0:=matrix_leaf (by decide)
abbrev qZ9:=S 0 uK uK
abbrev phN:=c (c bN fM) qZ9
abbrev q0A:=g e0 kK
abbrev phO:=c iB kO
abbrev q0B:=k (r q0A q0A) (o phO (r phO phO))
abbrev phP:=w (e phN phN) q0B
abbrev phQ:=w (w (h ruA phN) q0B) phP
abbrev q0C:=F 20 (C 10 phQ phQ) (C 10 phQ (w phP phP))
lemma phR:Aug 1 75 77 0 1500 57 0:=matrix_leaf (by decide)
lemma q0D:Aug 1 3 75 0 150 25 0:=matrix_leaf (by decide)
abbrev q0E:=g bN pzI
abbrev phS:=k (o (c bN lB) (r q0E q0E)) (e (g He kK) (c i9 i9))
lemma q0F:Aug 1 2 75 0 100 25 0:=matrix_leaf (by decide)
abbrev JO:=c eH CB
abbrev q0G:=j (y (f q0F q0F) (g (g bN oI) JO)) (j (c (c dP lE) (c fM fM)) (l (g ZB pgK) (g peZ peZ)))
lemma ruB:Aug 1 3 75 0 75 50 0:=matrix_leaf (by decide)
lemma ruC:Aug 1 3 75 0 75 0 2:=matrix_leaf (by decide)
abbrev q0H:=r JO JO
abbrev q0I:=j q0H (o JO q0H)
abbrev q0J:=C 10 (w (d ruB ruC) phS) (A 5 qT7 q0I)
lemma q0K:Aug 1 4 75 0 200 25 0:=matrix_leaf (by decide)
abbrev q0L:=B 50 q0C (B 50 phR (F 25 (C 15 (w (w (d q0D q0D) phS) q0G) q0J) (C 10 q0J (w (w (d q0K q0K) phS) q0G))))
abbrev q0M:=B 90 qZ8 q0L
lemma q0N:Aug 1 2 38 0 48 14 0:=matrix_leaf (by decide)
abbrev JP:=c (c tZ qHW) (f q0N q0N)
abbrev Bk:=j (g Hf qZ0) (l p6K (g kK kK))
abbrev q0O:=E 5 JP (E 5 JP Bk)
abbrev phT:=w Bk Bk
abbrev q0P:=c NA eL
abbrev q0Q:=w (h JP (c (c kH gN) (c q0P q0P))) Bk
abbrev phU:=B 55 q0C (B 55 phR (F 25 (C 15 (C 10 q0O phT) (C 10 (w (h JP (c VK (c lE lE))) Bk) phT)) (C 15 (w q0O q0Q) (C 10 q0Q phT))))
abbrev phV:=c (c bN kO) qZ9
lemma q0R:Aug 1 2 37 0 54 10 0:=matrix_leaf (by decide)
abbrev q0S:=l (g e0 kF) qYU
abbrev q0T:=j phV q0S
abbrev JQ:=j q0T q0T
abbrev q0U:=v (e (l (g ZB oF) (g oF oF)) (c qT3 qUS)) JQ
abbrev JR:=l (g p6W pgK) qWI
lemma q0V:Aug 1 5 75 0 240 27 0:=matrix_leaf (by decide)
abbrev q0W:=d q0V q0V
abbrev q0X:=k (e qPY Ap) qWJ
abbrev q0Y:=v JR q0X
lemma phW:Aug 1 2 75 0 54 48 0:=matrix_leaf (by decide)
abbrev q0Z:=E 6 phW q0X
abbrev q00:=C 9 (E 6 phW q0Z) (v JR q0Z)
abbrev phX:=B 54 (F 21 (C 9 (v (j (e phV phV) (m (c (f q0R q0R) Jw) q0S)) JQ) q0U) (C 12 q0U (v JQ JQ))) (B 54 phR (F 27 (C 15 (C 9 (e JR q0W) q0Y) q00) (C 12 q00 (C 9 (e (m phW JR) q0W) q0Y))))
abbrev JS:=r oK oK
abbrev phY:=j JS (o oK JS)
abbrev phZ:=A 5 qUT phY
abbrev q01:=k eI ZN
abbrev q02:=c phE (i PF PF)
abbrev q03:=k q01 q02
abbrev q04:=B 25 (B 10 phZ phZ) (B 15 phZ (C 9 (q phJ phJ) (A 6 (c q01 (c eI (h pdW (p b6 (d B2 KW))))) q03)))
abbrev q05:=B 19 oM oM
abbrev q06:=d Bj Bj
abbrev q07:=d Bj (d q06 q06)
abbrev q08:=B 19 (d kS kS) (B 19 kS (B 19 kS (B 19 kS (B 19 kS phM))))
abbrev q09:=C 19 oM oM
lemma ruD:Aug 1 38 77 0 760 57 0:=matrix_leaf (by decide)
abbrev q1A:=B 38 q09 (B 38 ruD q09)
abbrev ph0:=i kN kN
lemma ruE:Aug 1 6 10 0 6 9 0:=matrix_leaf (by decide)
abbrev ph1:=i m4 mM
abbrev q1B:=n ruE ph1
abbrev q1C:=d qXR pqO
abbrev q1D:=F 2 (s ph0 (s (c plI plI) q1B)) (i (e peX Jr) (i q1C q1C))
lemma ruF:Aug 1 3 10 1 18 0 0:=matrix_leaf (by decide)
abbrev q1E:=i (h (f ruF HH) pR7) (e C1 C1)
lemma ruG:Aug 1 10 38 0 130 25 0:=matrix_leaf (by decide)
abbrev q1F:=h eK (e gN gN)
abbrev q1G:=h (g uF tP) (c tG pU)
abbrev q1H:=z (k (c uA (h eT (h nS (h nS E1)))) (k uA (e (c (n l7 puB) m1) (d xO mP)))) (o q1G q1G)
abbrev q1I:=c sQ sQ
abbrev q1J:=e TG (e q1I q1I)
lemma ruH:Aug 1 10 20 0 80 12 0:=matrix_leaf (by decide)
lemma q1K:Aug 1 10 20 0 80 0 6:=matrix_leaf (by decide)
abbrev ph2:=s (j (c ph0 ph0) q1J) (e q1J (d ruH (d q1K q1K)))
lemma ruI:Aug 1 5 39 0 45 30 0:=matrix_leaf (by decide)
lemma ruJ:Aug 1 2 39 0 30 24 0:=matrix_leaf (by decide)
abbrev q1L:=n ruI (m ruJ JI)
lemma ruK:Aug 1 5 39 0 30 33 0:=matrix_leaf (by decide)
lemma ruL:Aug 1 3 39 0 60 19 0:=matrix_leaf (by decide)
lemma ruM:Aug 1 3 20 0 12 16 0:=matrix_leaf (by decide)
abbrev ph3:=C 27 (A 14 (s (F 5 q1D q1D) (r (g q1E q1E) (B 1 ruG (c (F 1 At (e (p (i d1 o4) lK) jK)) (e gN q1F))))) (C 7 q1H q1H)) (A 15 (F 6 ph2 ph2) (F 9 ph2 (v (e q1L (d ruK (c qW0 A7))) (j q1L (m (f pl4 BV) (m ruL (k (c gB hD) (n ruM TF))))))))
abbrev q1M:=d qT6 pfL
lemma ruN:Aug 1 5 39 0 10 37 0:=matrix_leaf (by decide)
abbrev q1N:=c n4 aW
lemma ph4:Aug 1 5 77 0 135 50 0:=matrix_leaf (by decide)
lemma ruO:Aug 1 10 77 0 220 55 0:=matrix_leaf (by decide)
lemma q1O:Aug 1 5 77 0 110 55 0:=matrix_leaf (by decide)
abbrev ph5:=l (c dQ Jd) (g dQ uF)
abbrev JT:=m (g (c uJ kO) (g kO fA)) ph5
abbrev q1P:=x q1O (x q1O JT)
abbrev ph6:=B 10 ruO (w q1P q1P)
lemma JU:Aug 1 5 77 0 200 37 0:=matrix_leaf (by decide)
lemma q1Q:Aug 1 2 38 0 60 8 0:=matrix_leaf (by decide)
abbrev q1R:=m (c (f q1Q q1Q) (c qQZ By)) (l pgE (g gT p0))
abbrev q1S:=D 6 JU (n q1R q1R)
abbrev q1T:=v q1S q1S
lemma ph7:Aug 1 21 77 0 462 55 0:=matrix_leaf (by decide)
abbrev q1U:=F 45 (C 20 (C 10 (x (A 5 q0I (e (j (g eH tQ) YL) (c pf7 A7))) (e (A 5 (c q1M q1M) (x ruN (A 5 pfL (j (l aH Fn) q1N)))) (d ph4 (d ph4 ph4)))) ph6) (C 10 ph6 ph6)) (C 21 (C 12 q1T q1T) (B 21 ph7 (B 21 ph7 (B 21 ph7 (C 11 (w JT JT) (v JT (j ph5 ph5)))))))
abbrev q1V:=B 180 (B 108 ph3 (B 54 ph3 ph3)) (B 90 q1U q1U)
lemma JV:Aug 1 3 77 0 120 37 0:=matrix_leaf (by decide)
lemma ruP:Aug 1 3 77 0 36 65 0:=matrix_leaf (by decide)
abbrev q1W:=l (c dQ gI) (g kK tN)
abbrev q1X:=m JV (n ruP q1W)
lemma ruQ:Aug 1 10 77 0 120 65 0:=matrix_leaf (by decide)
abbrev ph8:=g Bc uG
abbrev ph9:=j ph8 q1W
abbrev q1Y:=B 10 ruQ (w ph9 ph9)
lemma ruR:Aug 1 5 77 0 60 65 0:=matrix_leaf (by decide)
lemma piA:Aug 1 5 77 0 185 40 0:=matrix_leaf (by decide)
abbrev q1Z:=d piA (d piA piA)
abbrev q10:=e (x ruR ph9) q1Z
abbrev q11:=C 10 (C 10 (j q1X (m JV q1X)) q1Y) (w q10 q10)
abbrev q12:=G 3 (e h0 tW) pfI
abbrev q13:=W 0 pgH EU
lemma ruS:Aug 1 18 39 0 180 29 0:=matrix_leaf (by decide)
abbrev q14:=i kJ kJ
abbrev q15:=e pgP (h (d Bp Bp) GO)
abbrev q16:=j (k q14 (s kJ qGN)) q15
lemma ruT:Aug 1 5 21 0 42 0 3:=matrix_leaf (by decide)
abbrev q17:=e pgP (d ruT (h cK Bt))
abbrev q18:=A 12 (s q16 (j (d qY8 (h cK (h cK (h cK pkM)))) q15)) (F 6 q16 (j q17 q17))
abbrev piB:=B 26 (C 21 (A 9 (k (j q12 q12) (s (c q13 q13) (e (h tL puR) (c Fg Fg)))) (B 9 ruS (A 5 (o (r oF oF) (e QB (c qn7 iE))) (F 2 (i (i (j bG h4) h3) peS) (o tR (e pbM gK)))))) q18) q11
abbrev piC:=B 65 q11 piB
lemma ruU:Aug 1 4 77 0 48 65 0:=matrix_leaf (by decide)
abbrev q19:=z q1Y (z q1Z (E 4 (d JV JV) (B 4 ruU (o ph8 ph8))))
abbrev q2A:=B 35 q19 (B 14 q18 q19)
abbrev q2B:=C 49 q2A q2A
lemma JW:Aug 1 9 21 0 117 8 0:=matrix_leaf (by decide)
abbrev piD:=d JW JW
lemma piE:Aug 1 10 21 0 90 12 0:=matrix_leaf (by decide)
abbrev q2C:=w (d JW (d piD piD)) (x piE (x piE (A 4 (i qYO iN) (o pm7 pm7))))
lemma gP:Aug 1 5 21 0 40 13 0:=matrix_leaf (by decide)
abbrev piF:=x gP (c qOJ v4)
abbrev q2D:=x gP piF
abbrev piG:=L 3 (B 1 pkW pkW) (f fI KN)
abbrev piH:=D 5 pn7 (G 5 pqH sO)
abbrev q2E:=d gP (d gP gP)
abbrev q2F:=f q2E q2E
abbrev q2G:=F 5 (e (h gP (f gP (d gP (d gP (d gP (c s2 dY)))))) (e q2F q2F)) (d (o (o (g pM (g dD Cj)) (r pq7 pq7)) (r pq8 pq8)) (d KO (d KO KO)))
abbrev piI:=g (c eH fM) phA
lemma q2H:Aug 1 2 38 0 54 11 0:=matrix_leaf (by decide)
abbrev q2I:=c (f q2H q2H) kR
abbrev piJ:=f q2I q2I
abbrev q2J:=g kK oH
abbrev piK:=k qXV (G 3 mL BK)
lemma piL:Aug 1 5 39 0 170 5 0:=matrix_leaf (by decide)
lemma ruV:Aug 1 3 39 0 15 34 0:=matrix_leaf (by decide)
abbrev q2K:=k (f JH JH) (c Qr Ah)
lemma piM:Aug 1 3 77 0 111 40 0:=matrix_leaf (by decide)
lemma piN:Aug 1 11 77 0 440 37 0:=matrix_leaf (by decide)
abbrev q2L:=e (e (m piM (m piM (q piM (k plP (c y2 bD))))) (d JU (d JU JU))) (d piN (d piN piN))
abbrev q2M:=D 39 (A 10 (F 60 (x q2C q2C) (E 35 (B 15 (w q2D q2D) (B 10 (c poU (e v4 v4)) (w piF piF))) (A 15 (Z 20 10 10 (U (V (U (W 10 rcB (F 5 piG (E 5 KK piG)))))) (V (U (D 5 piH piH)))) (Z 25 15 0 (U (V (U (B 10 (i (A 5 bR o3) (d LZ LZ)) (w MD MD))))) (V (U (H 0 XZ XZ))))))) (x q2G q2G)) (B 6 (B 24 (C 7 (e piI (e piJ piJ)) (C 7 piJ (z (l qYV q2J) (o piI piI)))) (A 9 (s (v (j (m pmL (q pmL (k aA B8))) piK) (j piK piK)) (j (d JW piD) (n piE (e (m Cv v5) Cw)))) (v (e (f qXI YN) (d piL (d piL piL))) (j (m ruV q2K) (m (c gI eJ) q2K))))) (n q2L q2L))
lemma rw3:Aug 77 82 156 3147 0 0 0:=E 2955 (A 96 (B 96 rt4 (C 48 (C 24 (B 12 qZS qZS) (C 12 (B 6 qZT qZT) (B 6 (k qZU qZU) (k qZV qZV)))) (B 24 qZX qZX))) (F 48 qZ7 qZ7)) (L 1521 (H 729 (B 350 (B 190 q0M (B 95 phU phU)) (B 185 q0M (B 90 phU q0L))) (B 375 (B 186 (B 93 qZ8 phX) (B 93 phX phX)) (C 190 (d (C 95 (D 45 q04 q04) (B 76 oM (B 38 q05 q05))) (d q07 q07)) (B 152 (C 19 q08 q08) (B 76 q1A q1A))))) (D 837 (B 342 q1V q1V) (F 434 (B 221 (B 91 piC piC) (B 130 piC (B 65 piB piB))) (B 238 (B 98 q2B q2B) (C 119 q2M q2M)))))
abbrev JX:=c (c ptM aH) o0
abbrev JY:=g qZI (c qU8 vO)
abbrev q2N:=r (c JX plU) JY
lemma Bl:Aug 1 10 39 0 200 19 0:=matrix_leaf (by decide)
abbrev q2O:=d Bl Bl
lemma ruW:Aug 1 4 39 0 0 39 0:=matrix_leaf (by decide)
lemma ruX:Aug 1 4 39 0 0 0 4:=matrix_leaf (by decide)
abbrev JZ:=r JY JY
abbrev q2P:=o JY JZ
abbrev q2Q:=j (A 4 (d ruW ruX) (o JX JX)) q2P
abbrev piO:=j JZ q2P
abbrev q2R:=e (w pf2 (c (c (E 4 zI (o Q8 Q8)) iC) A7)) (e JJ JJ)
abbrev q2S:=c iA uC
abbrev q2T:=c qj5 jK
abbrev q2U:=F 9 (w q2R q2R) (F 5 (r (j q2S (e qUR q2S)) (e (c kF iA) (c qQV (c (u bH Cx) OW)))) (F 2 (i (j pgJ (e qYA uC)) (e pfU pfU)) (F 2 (e lR lR) (r q2T q2T))))
abbrev q2V:=g iA uF
lemma q2W:Aug 1 19 78 0 380 58 0:=matrix_leaf (by decide)
abbrev q2X:=d (C 10 (w (l JS JS) (j (g oK oK) (g phI q2V))) (A 5 phY phY)) (d q2W q2W)
abbrev q2Y:=C 19 q2X q2X
abbrev q2Z:=f oJ (d oJ qHX)
abbrev q20:=l q2Z qqW
abbrev q21:=c k0 iC
abbrev J0:=c lR q21
abbrev q22:=d (j (g iB fA) pbP) J0
abbrev piP:=f q22 (d J0 J0)
abbrev piQ:=D 5 piP piP
lemma q23:Aug 1 5 39 0 50 29 0:=matrix_leaf (by decide)
abbrev q24:=d q23 q23
abbrev q25:=f q22 (d q24 q24)
abbrev q26:=D 5 q25 q25
abbrev q27:=C 10 q26 q26
lemma ruY:Aug 1 2 19 0 9 15 0:=matrix_leaf (by decide)
lemma ruZ:Aug 1 2 19 0 10 14 0:=matrix_leaf (by decide)
abbrev q28:=Y 10 1 0 U6 (U U8)
abbrev piR:=f (d (j qRM (l kF n5)) uB) (d uB uB)
abbrev piS:=D 5 piR piR
abbrev piT:=g hW (E 1 p81 (c Ew bJ))
abbrev q29:=d uX uX
abbrev q3A:=i pO (h dS eS)
abbrev q3B:=A 5 (d (o (k (d sL sL) (q pe5 (c jJ K3))) (B 1 piT piT)) (i (i pB8 (d IM IM)) (i q29 q29))) (d (d (j (t Fm Fm) (j cD (g (g iL iL) gV))) (i q3A q3A)) (i XX XX))
abbrev q3C:=C 10 q3B q3B
abbrev piU:=G 158 (B 76 (B 38 (C 19 (C 14 (e (j q2N q2N) (c (e JB (e pgR pgR)) q2O)) (C 7 q2Q q2Q)) (C 10 (w (o JZ JZ) piO) (w piO piO))) (F 19 q2U q2U)) (C 38 q2Y q2Y)) (C 79 (A 40 (C 20 (C 10 (D 5 (o q20 q20) piP) piQ) (C 10 piQ piQ)) (F 20 q27 q27)) (A 40 (C 20 (C 10 (D 5 (l (Y 17 0 2 q2Z (U (B 2 oJ (D 2 (f ruY uK) (D 2 ruZ (g nX bQ)))))) (g q28 q28)) piR) piS) (C 10 piS piS)) (F 20 q3C q3C)))
abbrev q3D:=B 311 piU piU
abbrev q3E:=B 933 q3D (B 622 piU q3D)
lemma rw4:Aug 78 80 155 3110 0 0 0:=D 1555 q3E q3E
lemma piV:Aug 1 9 12 0 18 10 0:=matrix_leaf (by decide)
abbrev q3F:=k prH (q (d hG hG) o1)
abbrev piW:=E 8 (u b4 (d C4 ppW)) (D 4 q3F q3F)
abbrev piX:=Z 20 0 0 (U (V (U pJ))) (V (U pJ))
lemma ru0:Aug 1 6 14 0 12 12 0:=matrix_leaf (by decide)
abbrev piY:=i piX piX
abbrev q3G:=c (p piX (d ru0 (p B9 (i B9 (d nZ F5))))) (c piY piY)
lemma ru1:Aug 1 6 9 0 6 8 0:=matrix_leaf (by decide)
abbrev q3H:=n ru1 (i L0 pWJ)
lemma q3I:Aug 1 9 12 0 12 0 8:=matrix_leaf (by decide)
abbrev q3J:=c (O 1 (F 2 aC oU) vN) (f aI rU)
abbrev q3K:=c EG EG
abbrev q3L:=i (d LX LX) aK
abbrev q3M:=H 3 (d q3L q3L) (f (n wJ LU) iN)
abbrev q3N:=W 5 pB ppJ
lemma piZ:Aug 1 9 10 0 81 1 0:=matrix_leaf (by decide)
abbrev pi0:=i hD (d B1 KV)
abbrev q3O:=c (i (d piZ (d piZ piZ)) pi0) (i pi0 pi0)
abbrev q3P:=d q3O q3O
abbrev q3Q:=f q3P q3P
abbrev q3R:=h kR (e BV BV)
lemma ru2:Aug 1 6 20 0 36 14 0:=matrix_leaf (by decide)
abbrev q3S:=n ru2 (c qTJ H8)
abbrev q3T:=k (c pdF qU0) q3S
lemma ru3:Aug 1 5 19 0 35 12 0:=matrix_leaf (by decide)
abbrev q3U:=B 1 ru3 piT
abbrev q3V:=t q3U q3U
abbrev q3W:=c mS mS
lemma ru4:Aug 1 3 39 0 51 22 0:=matrix_leaf (by decide)
lemma pi1:Aug 1 7 39 0 154 17 0:=matrix_leaf (by decide)
abbrev q3X:=e (q ru4 (k Ff (c jZ aA))) (d pi1 (d pi1 pi1))
abbrev pi2:=D 6 (c (p (E 6 LU (n pBP pBP)) (d BI BI)) (d pk7 pk7)) (n q3X q3X)
abbrev q3Y:=d lM Cf
abbrev q3Z:=d nS nS
abbrev q30:=k q3Y (n Dh (f (u x2 S2) (f q3Z q3Z)))
lemma q31:Aug 1 5 12 0 12 0 4:=matrix_leaf (by decide)
abbrev q32:=m rdL q3J
abbrev q33:=c IM hK
abbrev q34:=f (n q33 (k (h i4 GP) ZN)) (c q3Y piY)
abbrev q35:=f iV pBF
abbrev q36:=i q35 q35
abbrev q37:=e pw5 pw5
abbrev pi3:=i q37 q37
abbrev q38:=n (i q36 q36) (d (j Yo (j nG DZ)) pi3)
lemma ru5:Aug 1 5 6 0 10 4 0:=matrix_leaf (by decide)
abbrev pi4:=d pqX Jl
abbrev q39:=p qX Ch
abbrev pi5:=F 1 q39 q39
abbrev pi6:=H 0 nT nT
abbrev q4A:=g pcA (p Wb pi6)
abbrev q4B:=t q4A q4A
abbrev pi7:=o q4B q4B
lemma ru6:Aug 1 12 19 0 75 13 0:=matrix_leaf (by decide)
lemma q4C:Aug 1 6 19 0 24 15 0:=matrix_leaf (by decide)
abbrev q4D:=c cZ (d EM EM)
abbrev q4E:=c (h kT i5) lJ
abbrev pi8:=F 1 (i (B 1 xE (e qtG pF)) (i qGM sR)) (e (c (u hZ EK) n0) (e IY IY))
abbrev q4F:=F 2 (i Jq Jq) (F 1 Up Up)
abbrev q4G:=e qFF (c qO qO)
abbrev q4H:=u eO QJ
abbrev J1:=i q4H q4H
lemma ru7:Aug 1 10 12 0 24 0 8:=matrix_leaf (by decide)
abbrev q4I:=n ru7 qlE
lemma ru8:Aug 1 12 20 0 61 15 0:=matrix_leaf (by decide)
lemma ru9:Aug 1 2 6 1 4 1 0:=matrix_leaf (by decide)
lemma rvA:Aug 1 2 6 0 5 1 1:=matrix_leaf (by decide)
abbrev pi9:=i (i pqT hM) AA
abbrev q4J:=c (c (O 0 pnI z1) jN) (c jN jN)
abbrev q4K:=r q4J q4J
abbrev q4L:=B 9 (k (F 2 q4F q4F) (e q4G (c J1 J1))) (A 4 (F 2 (i q4I (d H6 (i hK hK))) (B 2 ru8 (F 1 (e (e (c (f ru9 rvA) eN) qDL) OR) pi9))) (o q4K q4K))
abbrev q4M:=H 0 mL mL
abbrev pjA:=H 2 (i q4M q4M) (H 2 (Z 15 0 0 (U (V (U aM))) (V (U k6))) (B 2 cR (O 0 CI jI)))
abbrev pjB:=h nS WQ
abbrev q4N:=f (h pH l6) jN
abbrev q4O:=A 4 (H 2 pjA pjA) (H 2 pjA (D 2 (f pjB pI) (F 1 q4N q4N)))
abbrev pjC:=c py5 y0
abbrev q4P:=t pjC pjC
abbrev q4Q:=c GR GR
abbrev q4R:=c pi6 pi6
abbrev q4S:=c q4R q4R
abbrev q4T:=i EL EL
abbrev q4U:=c q4T q4T
abbrev q4V:=c q4U q4U
lemma rvB:Aug 1 3 48 0 48 32 0:=matrix_leaf (by decide)
lemma rvC:Aug 1 3 48 0 48 0 2:=matrix_leaf (by decide)
abbrev q4W:=h yK (d Dd Df)
abbrev q4X:=c Ta gD
lemma rvD:Aug 1 6 24 0 48 16 0:=matrix_leaf (by decide)
lemma q4Y:Aug 1 6 24 0 48 0 4:=matrix_leaf (by decide)
lemma q4Z:Aug 1 6 9 0 12 7 0:=matrix_leaf (by decide)
lemma J2:Aug 1 6 20 0 30 15 0:=matrix_leaf (by decide)
abbrev pjD:=d J2 J2
abbrev q40:=c (c (d q4Z q4Z) hK) pjD
lemma q41:Aug 1 5 39 0 90 21 0:=matrix_leaf (by decide)
abbrev q42:=q (B 6 q40 q03) (f (n q41 (m pl4 (l (g vK BE) (t lC lC)))) (d q41 (c (c cM Kt) Ku)))
abbrev q43:=D 9 q42 q42
lemma pjE:Aug 1 12 78 0 228 59 0:=matrix_leaf (by decide)
abbrev q44:=e (c BK rP) C3
abbrev pjF:=e (c hN sR) C3
abbrev q45:=A 6 (A 6 (s Q1 q44) (s pjF pjF)) (k (s Q1 pjF) (i q44 (e C3 C3)))
lemma pjG:Aug 1 3 78 0 57 59 0:=matrix_leaf (by decide)
abbrev q46:=q pjG (n pjG (g phI pcQ))
abbrev q47:=m pjG q46
abbrev q48:=q q47 q47
abbrev q49:=D 27 (A 18 q43 q43) (B 12 (B 15 pjE (B 15 pjE q45)) (v q48 q48))
abbrev J3:=d I8 q40
abbrev q5A:=j J3 J3
lemma uL:Aug 1 3 39 0 57 20 0:=matrix_leaf (by decide)
abbrev q5B:=d uL uL
abbrev q5C:=f q5B q5B
abbrev pjH:=j (k J3 J3) (f q46 (c q5C q5C))
abbrev q5D:=C 9 (A 6 q5A q5A) pjH
abbrev q5E:=j I8 I8
abbrev q5F:=c e5 (h pdW (d wR C4))
abbrev q5G:=k (f q5F q5F) (c (d NO (d hK hK)) (H 0 pqK pqK))
abbrev q5H:=j q5G q5G
lemma q5I:Aug 1 6 39 0 126 18 0:=matrix_leaf (by decide)
lemma q5J:Aug 1 6 39 0 72 27 0:=matrix_leaf (by decide)
abbrev pjI:=g fM uE
abbrev q5K:=n q5J (n q5J (y pjI (t pjI pjI)))
abbrev q5L:=f (A 4 (c (u OE aM) pqQ) (l pq5 pq5)) (c qSA (c pI pI))
abbrev q5M:=A 4 (p (h (c mH (d vG pt3)) iN) Dn) (l Bh Bh)
abbrev pjJ:=d q5M (d Bl q2O)
abbrev q5N:=D 5 (D 5 q5L q5L) pjJ
abbrev q5O:=D 15 q5N q5N
abbrev q5P:=D 30 q5O q5O
lemma q5Q:Aug 1 10 14 0 84 0 4:=matrix_leaf (by decide)
lemma q5R:Aug 1 6 14 0 56 0 2:=matrix_leaf (by decide)
abbrev q5S:=f Fl Fl
abbrev q5T:=e uV (d pwG pwG)
abbrev pjK:=i (w q5S (l pAF (F 1 Mv Mv))) (i pkZ q5T)
abbrev q5U:=x Bl q5M
abbrev q5V:=w q5U q5U
abbrev q5W:=w pjJ pjJ
abbrev q5X:=f lF wA
abbrev q5Y:=l (c (h pqG (f fJ fJ)) (c pnE pnE)) (l (c k6 k6) (g q5X q5X))
abbrev q5Z:=o q5Y q5Y
lemma J4:Aug 1 20 39 0 400 19 0:=matrix_leaf (by decide)
abbrev q50:=t Bu pk1
abbrev pjL:=c (g cX q50) (f xK vO)
abbrev q51:=E 1 (c uK aU) pjL
lemma q52:Aug 1 5 19 0 57 0 2:=matrix_leaf (by decide)
lemma rvE:Aug 1 2 20 0 8 16 0:=matrix_leaf (by decide)
abbrev q53:=c jR gW
abbrev q54:=k (d q52 q52) (m rvE (g Ig q53))
abbrev q55:=B 6 Bl (j q54 q54)
abbrev q56:=B 12 (x (z q5Z q5Z) (x J4 (o (o (g (c Ea pM) (c pzG pM)) (r pjL pjL)) (r q51 q51)))) (B 12 (d J4 (d J4 J4)) (v q55 q55))
lemma rvF:Aug 1 3 39 0 21 32 0:=matrix_leaf (by decide)
abbrev q57:=m rvF (k (f i9 i9) TG)
abbrev q58:=q q57 q57
lemma q59:Aug 1 12 39 0 84 32 0:=matrix_leaf (by decide)
abbrev q6A:=e q32 q3K
abbrev q6B:=B 9 (v q58 q58) (B 9 (d q59 q59) (A 6 (s (i eI eI) (n H6 (j Yo n6))) (s q6A q6A)))
lemma q6C:Aug 1 3 78 0 156 26 0:=matrix_leaf (by decide)
lemma q6D:Aug 1 6 39 0 78 26 0:=matrix_leaf (by decide)
abbrev q6E:=c (c q33 pjD) (d q6D q6D)
abbrev pjM:=g qKM (c Fm vO)
abbrev pjN:=y pjM (t pjM pjM)
abbrev q6F:=D 6 pjN (n pjN pjN)
abbrev q6G:=e i9 i9
abbrev q6H:=e c7 c7
abbrev q6I:=i (e Ee (e q6H q6H)) (i c5 As)
abbrev q6J:=k qU1 q3S
abbrev q6K:=j q6J q6J
lemma rvG:Aug 1 3 9 1 14 1 0:=matrix_leaf (by decide)
abbrev q6L:=c (c (i pKI bP) mM) OR
lemma q6M:Aug 1 4 20 0 48 8 0:=matrix_leaf (by decide)
lemma rvH:Aug 1 9 24 0 99 13 0:=matrix_leaf (by decide)
lemma rvI:Aug 1 10 24 0 48 0 8:=matrix_leaf (by decide)
abbrev q6N:=j AG (g (g Ds Ds) (c (u b2 gW) eB))
lemma rvJ:Aug 1 20 24 0 120 0 15:=matrix_leaf (by decide)
abbrev q6O:=j (c qlD wI) q6N
abbrev q6P:=A 15 (B 12 (F 2 (i (F 1 FF (i (h cV (c Dq Dq)) (d ptC ptC))) (e q6G q6G)) (F 1 q6I q6I)) (v q6K q6K)) (B 9 (s (o (c (i (e (d rvG fQ) k5) Nz) Z2) (r q6L q6L)) (F 1 (F 1 pi9 pi9) (e (e Fm (d q6M q6M)) qlS))) (F 6 (j (d rvH (p v8 (p hA paR))) (n rvI (j (e AG AG) q6N))) (B 6 rvJ (j q6O q6O))))
abbrev q6Q:=h kM qTE
abbrev q6R:=d iP p03
abbrev q6S:=c q6R q6R
abbrev q6T:=b 0 iR RQ
abbrev q6U:=i q6T q6T
abbrev q6V:=c q6U q6U
abbrev q6W:=f (f (e KQ psH) q6V) q6S
lemma q6X:Aug 1 6 19 0 30 14 0:=matrix_leaf (by decide)
lemma rvK:Aug 1 3 19 0 21 12 0:=matrix_leaf (by decide)
lemma pjO:Aug 1 3 19 0 19 0 2:=matrix_leaf (by decide)
abbrev q6Y:=B 6 (c (d q6X q6X) (c hK (d LB LB))) (k (h (q rvK qOM) (f pjO (d pjO pjO))) (c (i BK BL) (i BL BL)))
abbrev q6Z:=c RH a4
abbrev q60:=m pc1 (q pc1 q6Z)
lemma rvL:Aug 1 6 39 0 42 32 0:=matrix_leaf (by decide)
abbrev q61:=c gI (c aA xL)
abbrev q62:=j (j q60 q60) (e (m uL (m uL (m uL (q uL q6Z)))) (d rvL (e q61 q61)))
abbrev q63:=B 18 (C 12 (l (F 1 (i q6Q q6Q) (f (B 1 OR (h (c qzQ aX) mQ)) q6S)) (F 1 q6W q6W)) (v q6Y q6Y)) (B 9 q62 q62)
lemma rvM:Aug 1 11 12 0 33 9 0:=matrix_leaf (by decide)
abbrev q64:=Z 15 0 0 (V (U aM)) (U (V (U aM)))
abbrev q65:=H 5 (n (d AZ AZ) (d (j CM (e NX sI)) (d rvM AZ))) (q (o (c q64 q64) (f (g pd8 pd8) q6V)) (d (i q1B (i BO BO)) (i pf0 pf0)))
abbrev q66:=F 8 q65 q65
abbrev q67:=i H8 H8
abbrev q68:=S 0 ptP c7
abbrev q69:=f q68 q68
abbrev q7A:=h py5 (e q69 q69)
lemma rvN:Aug 1 3 48 0 54 30 0:=matrix_leaf (by decide)
abbrev q7B:=c bU pX
lemma rvO:Aug 1 2 48 0 36 30 0:=matrix_leaf (by decide)
abbrev pjP:=c L8 L8
abbrev q7C:=e (c (h psK mQ) pV9) (d Yp (c dY qO))
lemma rvP:Aug 1 3 20 0 6 18 0:=matrix_leaf (by decide)
abbrev q7D:=c g0 g0
abbrev q7E:=d Ij eJ
abbrev q7F:=c (i (h pH BM) cR) Jq
abbrev q7G:=o (d (e (n rvP q1N) (c q7D q7D)) (e q7E q7E)) (B 2 (c hK (d pnG pnG)) (B 1 q7F q7F))
abbrev q7H:=c sR sR
abbrev rvQ:=H 486 (B 237 (F 123 (B 60 (i (C 30 (d (A 16 (F 8 (B 9 piV (B 9 piV (B 9 piV (w (l DN DN) (j Z0 pr2))))) piW) (F 8 piW piW)) (e q3G q3G)) (A 15 (O 6 (q (s q3H q3H) (n q3I (n q3I (e q3J q3K)))) (H 3 q3M q3M)) (D 5 (B 10 poW (A 5 (x pB q3N) (i piG (d wJ iN)))) (x (e vP (e Qx Qx)) (d (w (h xK ptE) (m GC Aa)) (c qHR pkZ)))))) (e q3Q q3Q)) (F 30 (C 15 (B 9 (B 6 (e q3R q3R) (j q3T q3T)) (A 5 (o q3V q3V) (e (E 5 pq1 (D 5 pq1 (D 5 (e By By) (l BS (t Hd Hd))))) (f q3W q3W)))) pi2) (C 15 pi2 pi2))) (D 63 (D 30 (A 15 (F 6 (n (j q30 q30) (s (i Jh Jh) (f (n (d q31 q31) q32) (c paU paU)))) (q q34 q34)) (E 9 (k q38 q38) (D 4 (c (i (i (D 5 ru5 sO) plJ) pi4) (i pi4 pi4)) (d (l pi5 pi5) (c pi3 pi3))))) (B 15 (A 7 (F 4 pi7 pi7) (s pi7 (n ru6 (e (n q4C (n q4C (o eH (r eH eH)))) (d q4D q4D))))) (B 9 (j (j (c q4E q4E) (j (c pa5 pa5) (g (l cS f6) (c NT cS)))) (g (l AI pi5) (c (i (e pqU pk2) TK) AI))) (A 4 (F 2 (s Q1 (i (n Dh pAF) gX)) pi8) (F 2 pi8 pi8))))) (D 31 (B 16 q4L q4L) (Y 99 16 15 (A 8 q4O q4O) (U (B 7 (n (j q4P (y pjC q4P)) (e (h qkS (c q4Q q4Q)) (c q4S q4S))) (x (o (c q4V q4V) (e qkR (d rvB rvC))) (l (e (h (g f6 (c jT b0)) qjW) (c q4W q4W)) (e (g q4X q4X) (d rvD (d q4Y q4Y))))))))))) (C 111 (D 63 q49 q49) (B 69 (B 21 q5D q5D) (C 30 (B 12 (B 12 q45 (B 12 pjE (A 6 q5E q5E))) (A 6 q5H q5H)) (B 21 pjH (B 9 (A 6 (B 6 (c (e pb0 q1F) (i J1 J1)) (v (d q5I q5I) (k (k pp9 ph1) (c ph1 (p d8 lP))))) (j q5K q5K)) pjH)))))) (B 261 (C 105 (A 60 q5P q5P) (D 50 (B 20 (B 20 (A 10 (G 5 (e Qx (i (d q5Q q5Q) (e wO (d q5R q5R)))) pjK) (A 5 pjK pjK)) (A 10 q5V q5V)) (A 10 q5W q5W)) (A 25 q56 q56))) (B 132 (C 60 (C 27 (A 21 q6B q6B) (B 18 (d (j (k pe9 pe9) (e (g q2J pcV) (d q6C q6C))) (e q6E q6E)) (C 9 q6F q6F))) (B 30 q6P q6P)) (F 66 (F 33 q63 q63) (C 34 (A 16 q66 q66) (B 19 (B 10 (l (e q4G (c q67 q67)) (r q7A q7A)) (v (j (f (c (c qzR hI) Xt) (f rvN (c q7B q7B))) (m (h rvO (c Ws Ws)) (c (S 0 (q CG i2) pjP) (c pjP pjP)))) (k q7C q7C))) (A 9 (F 5 q7G q7G) (j (k (d q4I (e q7H q7H)) (f (n qc2 pxZ) (c pqM pqM))) (q qiW (f (h (c (c o1 xP) qx1) (c (T 0 cG cG) mQ)) qi2)))))))))
lemma q7I:Aug 1 18 20 0 180 10 0:=matrix_leaf (by decide)
lemma q7J:Aug 1 6 18 0 72 0 2:=matrix_leaf (by decide)
lemma q7K:Aug 1 10 18 0 126 0 3:=matrix_leaf (by decide)
lemma q7L:Aug 1 18 41 0 432 17 0:=matrix_leaf (by decide)
abbrev q7M:=c (c (d q7I q7I) (i (e (h pkS b1) (d q7J q7J)) (d q7K q7K))) (d q7L q7L)
abbrev q7N:=d Bd Bd
lemma q7O:Aug 1 6 41 0 150 16 0:=matrix_leaf (by decide)
abbrev q7P:=g (h pRT qKN) (c (c q50 cU) kV)
abbrev q7Q:=r q7P q7P
abbrev q7R:=z (e (l (c tN k9) (l Aj pl8)) (c (c q7N pz2) (d q7O q7O))) (o q7Q q7Q)
lemma q7S:Aug 1 9 20 0 45 15 0:=matrix_leaf (by decide)
abbrev q7T:=n q7S (c (i qGE kJ) q14)
abbrev q7U:=o qTS (f pfH kD)
abbrev J5:=W 0 dA p0E
abbrev q7V:=c J5 J5
abbrev pjQ:=E 9 (n q7T (n q7S q7T)) (x (l q7U q7U) (c (i piH (H 0 J5 J5)) (f q7V q7V)))
abbrev q7W:=l (i xM xM) qz2
abbrev q7X:=g uW (p i3 MH)
abbrev q7Y:=B 1 q7X q7X
abbrev q7Z:=d (c (G 2 bR (h lN gY)) nW) (h oQ (h Av Kc))
abbrev q70:=i q5T pnZ
lemma q71:Aug 1 10 41 0 240 17 0:=matrix_leaf (by decide)
abbrev q72:=c (c (d pfY pfY) q70) (d q71 q71)
abbrev q73:=d uY (d uY (W 0 uY (O 0 aF (e dM dM))))
abbrev pjR:=O 0 aF (h aF (h aF dM))
abbrev q74:=d wR wR
abbrev q75:=f wR (d q74 q74)
lemma pjS:Aug 1 5 11 0 35 4 0:=matrix_leaf (by decide)
abbrev q76:=B 15 q72 (B 15 q72 (A 10 (c (d (p ppJ (O 0 cB (h cB qb4))) (c Dn Dn)) (c q73 q73)) (A 5 (x (c pjR pjR) (A 5 Dn q3N)) (A 5 (H 0 q75 q75) (x B6 (x B6 (e (x xO qY6) (d pjS (d pjS pjS)))))))))
lemma pjT:Aug 1 9 81 0 513 24 0:=matrix_leaf (by decide)
lemma q77:Aug 1 3 40 0 40 0 2:=matrix_leaf (by decide)
lemma rvR:Aug 1 3 20 0 20 0 2:=matrix_leaf (by decide)
abbrev q78:=D 2 rvR Bz
lemma pjU:Aug 1 5 81 0 285 24 0:=matrix_leaf (by decide)
lemma q79:Aug 1 9 10 0 50 0 4:=matrix_leaf (by decide)
abbrev q8A:=p lF kX
abbrev q8B:=e q53 (u aG NW)
abbrev q8C:=F 2 (B 2 (d q79 q79) (F 1 q8A q8A)) (B 1 q8B q8B)
abbrev q8D:=F 4 q8C q8C
lemma q8E:Aug 1 3 20 0 40 0 1:=matrix_leaf (by decide)
abbrev pjV:=g (d q8E q8E) (E 1 rcI k4)
abbrev q8F:=c nF dD
abbrev q8G:=g (c pM pzQ) (c q8F t9)
abbrev q8H:=c qmB puT
abbrev q8I:=B 25 (C 9 (d pjT (d pjT pjT)) (e (A 5 (E 4 (d q77 q77) (l q78 q78)) (k (g ppX ppX) (h (k eT B8) (c ZM Gj)))) (d pjU (d pjU pjU)))) (A 9 (A 8 q8D q8D) (w (n (c (p (e qT8 cZ) v7) VG) (o pjV (r pjV pjV))) (m (t q8G q8G) (l (c (u ptB (H 0 vD yD)) (i Hj Hj)) (t q8H q8H)))))
abbrev q8J:=c poU (d pB pB)
abbrev q8K:=A 5 (c q8J pq0) (c q8J (d poX poX))
abbrev q8L:=g (c A4 A4) (g A4 (g cX (c pmR b3)))
lemma rvS:Aug 1 6 20 0 54 11 0:=matrix_leaf (by decide)
abbrev q8M:=d rvS (c px9 px9)
abbrev pjW:=c iN iN
abbrev q8N:=B 15 q8K (x q8K (j (t q8L q8L) (k (c q8M q8M) (k pjW (k iN (m pk0 (m Kp (n rbV Bv))))))))
abbrev q8O:=C 25 q8N q8N
abbrev q8P:=B 168 (B 90 (C 14 (d q7M q7M) (B 7 q7R q7R)) (C 30 (A 30 (A 15 pjQ pjQ) (A 15 pjQ (B 7 (z (B 2 q7W q7W) (o q7Y q7Y)) (z (k (d qRF (i qF5 EY)) (d (s m7 Qg) (i EY j6))) (D 2 q7Z q7Z))))) (C 15 q76 q76))) (C 100 (B 34 q8I q8I) (B 50 q8O q8O))
lemma pjX:Aug 1 3 39 0 78 13 0:=matrix_leaf (by decide)
abbrev J6:=f pjX (d pjX pjX)
abbrev J7:=f J6 J6
abbrev q8Q:=e (v Bf (E 6 JC Bf)) (h qSN (h J6 J7))
abbrev q8R:=h JC J7
abbrev pjY:=A 15 (F 12 q8Q q8Q) (F 15 (e q8R (e J7 J7)) (e (E 12 A3 (v Bf Bf)) (h J6 q8R)))
abbrev q8S:=l qJ9 (g tN tP)
lemma q8T:Aug 1 6 20 0 90 5 0:=matrix_leaf (by decide)
lemma q8U:Aug 1 6 41 0 156 15 0:=matrix_leaf (by decide)
abbrev q8V:=j (g (c uE cD) (g cD ME)) q8S
lemma q8W:Aug 1 10 20 0 130 7 0:=matrix_leaf (by decide)
lemma q8X:Aug 1 10 41 0 270 14 0:=matrix_leaf (by decide)
abbrev q8Y:=c (c (d q8W q8W) q70) (d q8X q8X)
abbrev q8Z:=e (C 10 (e q8S (c (c pz2 (d q8T q8T)) (d q8U q8U))) (w q8V q8V)) (e q8Y q8Y)
abbrev pjZ:=B 52 q8Z (B 39 q8Z pjY)
abbrev q80:=B 130 (B 65 (B 39 pjY pjY) pjZ) (B 65 pjZ pjZ)
abbrev q81:=D 546 (D 272 q8P q8P) (D 273 q80 q80)
lemma rw5:Aug 78 81 156 3149 0 0 0:=L 2180 rvQ (H 1090 q81 q81)
lemma q82:Aug 1 2 40 0 60 10 0:=matrix_leaf (by decide)
abbrev pj0:=g (f qR6 (f q82 q82)) (c (c q8F pM) pw7)
lemma q83:Aug 1 2 40 0 20 30 0:=matrix_leaf (by decide)
lemma pj1:Aug 1 2 40 0 40 0 1:=matrix_leaf (by decide)
lemma rvT:Aug 1 2 40 0 40 20 0:=matrix_leaf (by decide)
abbrev q84:=g fA fA
abbrev q85:=l qqV (l (d eS eS) (l RD (t qA qA)))
lemma q86:Aug 1 5 40 0 150 10 0:=matrix_leaf (by decide)
abbrev q87:=a 0 pB pB
abbrev q88:=w (D 2 q85 q85) (d (e (m q84 pRW) (d q86 q86)) (c qVB (c q87 pjR)))
abbrev q89:=h dM XW
abbrev q9A:=q (c q89 q89) (n J2 (n J2 q02))
abbrev q9B:=d (e (g n5 uF) qJY) (c pjD (c hK (d Dh Dh)))
lemma rvU:Aug 1 6 40 0 57 31 0:=matrix_leaf (by decide)
lemma q9C:Aug 1 5 20 0 65 7 0:=matrix_leaf (by decide)
abbrev pj2:=x (i (h aF As) GA) (d (e (j (g cV cV) TF) (d q9C q9C)) (p KZ (e mP mP)))
lemma rvV:Aug 1 10 20 0 90 11 0:=matrix_leaf (by decide)
abbrev q9D:=i cU KV
abbrev J8:=d (l (i (q Ly Dp) mS) Bh) (d rvV (c q9D q9D))
abbrev q9E:=g kH QC
lemma rvW:Aug 1 5 37 0 65 24 0:=matrix_leaf (by decide)
abbrev q9F:=l (h jX n7) (y JK (y JK (y JK (l (c bZ aJ) Fn))))
abbrev q9G:=B 4 rvW (B 2 q9F q9F)
abbrev q9H:=B 8 (o (g pdB (g dN qS7)) (r q9E q9E)) (D 4 q9G q9G)
abbrev q9I:=C 11 q9H q9H
abbrev q9J:=F 22 q9I q9I
abbrev q9K:=H 3 (d g6 (d g6 pbV)) (d (n g6 (i qGD m8)) pbV)
abbrev q9L:=H 3 q9K q9K
abbrev q9M:=c kN (c pJ pJ)
abbrev q9N:=f (f (m Bb (m Bb (q Bb y2))) pd2) (f q9M q9M)
lemma pj3:Aug 1 9 10 0 63 3 0:=matrix_leaf (by decide)
abbrev q9O:=d pj3 (d pj3 pj3)
lemma rvX:Aug 1 4 19 0 16 15 0:=matrix_leaf (by decide)
abbrev q9P:=t rvX (c qP6 W0)
abbrev q9Q:=r q9P q9P
abbrev q9R:=F 13 (H 6 q9L q9L) (B 7 (s q9N q9N) (B 4 (j (c q9O q9O) (e TJ (c pjB pjB))) (F 2 q9Q q9Q)))
abbrev q9S:=F 25 q9R q9R
lemma q9T:Aug 1 3 80 0 57 61 0:=matrix_leaf (by decide)
lemma rvY:Aug 1 3 80 0 105 45 0:=matrix_leaf (by decide)
abbrev q9U:=m q9T (q q9T (q rvY (g (l bD Bz) (c (c fD aA) bD))))
lemma rvZ:Aug 1 11 80 0 385 45 0:=matrix_leaf (by decide)
abbrev q9V:=j GC GB
abbrev q9W:=C 11 (j q9U q9U) (B 11 rvZ (c (c (v q9V (k NO NO)) LL) (c LL LL)))
abbrev q9X:=B 17 q9W q9W
abbrev q9Y:=c lC aU
abbrev q9Z:=g oH oH
lemma q90:Aug 1 5 80 0 280 24 0:=matrix_leaf (by decide)
abbrev J9:=e (j (g q9Y q9Y) (g q9Z qJ1)) (d q90 q90)
lemma q91:Aug 1 5 20 0 70 6 0:=matrix_leaf (by decide)
abbrev q92:=f pU7 (c k7 AN)
lemma rv0:Aug 1 10 14 0 29 0 8:=matrix_leaf (by decide)
abbrev q93:=S 0 b8 (c h1 h1)
lemma rv1:Aug 1 2 20 1 19 0 0:=matrix_leaf (by decide)
abbrev pj4:=f rv1 pG
abbrev q94:=t pj4 pj4
abbrev q95:=y pj4 q94
abbrev q96:=f pvA (d rN (d rN rN))
abbrev q97:=c o6 poC
abbrev q98:=e (S 1 q96 q96) (f q97 q97)
abbrev q99:=B 2 q98 q98
abbrev raA:=H 0 TU TU
lemma rv2:Aug 1 3 20 0 18 14 0:=matrix_leaf (by decide)
abbrev raB:=e (c mH pw0) (c z1 z1)
abbrev raC:=D 5 (c raA raA) (B 2 (m WP (m rv2 (f Aa WP))) (g raB raB))
abbrev raD:=c (c pyM aM) (c aM aM)
lemma raE:Aug 1 11 40 0 220 20 0:=matrix_leaf (by decide)
abbrev raF:=d raE raE
abbrev raG:=D 71 (B 34 q9X q9X) (D 31 (E 30 (x J9 J9) (D 25 J9 (B 20 J9 (A 10 (A 5 J8 J8) (A 5 J8 (x (p GA q87) (d (e q9V (d q91 q91)) poW))))))) (A 15 (A 8 (x (F 1 (t q92 q92) (B 1 rv0 (h (c Mq rX) (e q93 q93)))) (o (q pjW (d q95 (d pfZ pfZ))) (f (B 2 Bd (g pu8 pu8)) (d Bd pjW)))) (H 4 q99 q99)) (D 5 (A 5 raC raC) (d (j (g raD raD) (c (c phE Kd) (c Kd Kd))) (d raF raF)))))
abbrev raH:=g lB oZ
abbrev pj5:=l (c pf6 (c u0 u0)) (g pg9 pg9)
abbrev raI:=q pj5 pj5
lemma pj6:Aug 1 5 79 0 245 30 0:=matrix_leaf (by decide)
abbrev raJ:=d pj6 pj6
abbrev raK:=f pj6 (d raJ raJ)
abbrev pj7:=f raK raK
lemma raL:Aug 1 5 79 0 190 41 0:=matrix_leaf (by decide)
abbrev pj8:=x raL (c (c qY7 BC) (c BC BC))
abbrev raM:=w pj8 pj8
abbrev raN:=x raL pj8
abbrev raO:=w raN raN
lemma raP:Aug 1 10 79 0 600 19 0:=matrix_leaf (by decide)
abbrev pj9:=c uE aU
abbrev raQ:=t pj9 pj9
abbrev raR:=A 5 (e (m (g uJ fA) (l gT n5)) J0) (j raQ (y pj9 raQ))
abbrev pkA:=l q2V q9Z
abbrev raS:=q pkA pkA
lemma pkB:Aug 1 5 79 0 300 19 0:=matrix_leaf (by decide)
abbrev raT:=d pkB pkB
abbrev raU:=f pkB (d raT raT)
abbrev pkC:=C 35 (B 20 (C 10 raM raM) (C 10 raO raO)) (B 25 (C 10 (d raP raP) raR) (e (B 15 raR (E 12 pkA (v raS raS))) (f raU raU)))
lemma pkD:Aug 1 6 79 0 240 39 0:=matrix_leaf (by decide)
abbrev raV:=d pkD pkD
lemma rv3:Aug 1 6 39 0 0 39 0:=matrix_leaf (by decide)
lemma rv4:Aug 1 6 39 0 0 0 6:=matrix_leaf (by decide)
lemma rv5:Aug 1 6 20 0 0 20 0:=matrix_leaf (by decide)
lemma rv6:Aug 1 6 20 0 0 0 6:=matrix_leaf (by decide)
abbrev raW:=B 9 (v raV (A 6 (d rv3 rv4) (c (c (s m4 pb3) Dt) (d rv5 rv6)))) (e (c (c (c (E 6 pT (q pT pT)) gX) qKT) (h wZ (f wZ wZ))) (d pkD raV))
lemma rv7:Aug 1 2 79 0 78 40 0:=matrix_leaf (by decide)
lemma rv8:Aug 1 3 79 0 117 40 0:=matrix_leaf (by decide)
abbrev pkE:=q (y rv7 (c JX (f pj1 pj1))) (q rv8 (c (c RH bD) wZ))
lemma rv9:Aug 1 5 79 0 195 40 0:=matrix_leaf (by decide)
abbrev raX:=x rv9 pkE
abbrev raY:=B 10 (w pkE pkE) (w raX raX)
abbrev raZ:=C 40 (B 15 raW raW) (D 20 raY raY)
abbrev ra0:=q oL oL
lemma pkF:Aug 1 10 79 0 590 20 0:=matrix_leaf (by decide)
abbrev ra1:=e (E 12 oL (v ra0 ra0)) (d pkF (d pkF pkF))
lemma rwA:Aug 1 3 5 0 10 3 0:=matrix_leaf (by decide)
lemma rwB:Aug 1 3 5 0 10 2 0:=matrix_leaf (by decide)
abbrev ra2:=i qN0 m8
abbrev ra3:=O 0 (t vQ Gp) qAR
abbrev ra4:=e pI pI
abbrev ra5:=x (i ra4 ra4) (d (j q94 q95) pq0)
abbrev pkG:=w ra5 ra5
abbrev pkH:=C 7 (j oL oL) (z oL qR7)
abbrev ra6:=B 13 pkH pkH
lemma pkI:Aug 1 13 79 0 260 59 0:=matrix_leaf (by decide)
abbrev ra7:=d pkI pkI
abbrev ra8:=d pkI (d ra7 ra7)
abbrev ra9:=D 275 (B 150 (B 75 (e (e (B 15 (A 5 (j (r raH raH) (j (c lB cD) JI)) (e (j (g oZ oZ) (g (l aW h9) tN)) (c q21 A7))) (E 12 pj5 (v raI raI))) pj7) (e pj7 pj7)) pkC) (B 75 pkC pkC)) (D 135 (B 70 raZ raZ) (D 65 (B 40 (B 15 ra1 ra1) (A 20 (G 10 (w (l (B 2 (i (B 1 lS pfO) (d kM (p (d rwA rwB) aK))) (B 1 ra2 ra2)) (f (F 1 ra3 ra3) (i paO paO))) (x (e JL JL) (E 5 (f ptE q5S) (d (c (G 3 (r BY BY) po8) (e aA ML)) q7N)))) pkG) (A 10 pkG pkG))) (f (B 52 pkH (B 26 ra6 ra6)) (d ra8 ra8))))
abbrev rbA:=B 1050 (C 278 (B 100 (B 88 (C 32 (B 18 (w (o pj0 pj0) (j pj0 (g (o (f q83 (f pj1 rvT)) (D 2 q83 q84)) (c (c (p K8 EH) Eb) qVG)))) (A 9 q88 q88)) (C 20 (A 6 (k q9A q9A) (q q9B (n rvU q9B))) (A 10 (A 5 pj2 pj2) (A 5 pj2 J8)))) (A 44 q9J q9J)) (A 50 q9S q9S)) (D 139 raG raG)) (H 525 ra9 ra9)
lemma rw6:Aug 79 80 156 3150 0 0 0:=H 1575 rbA rbA

end Deficit20B.Trees

namespace Deficit20B

theorem span_57_130 : CriticalTensor.Spans 57 130 184 3695 := CriticalAugmented.zero_iff_spans.mp Trees.rwC
theorem span_58_124 : CriticalTensor.Spans 58 124 179 3586 := CriticalAugmented.zero_iff_spans.mp Trees.rwD
theorem span_58_125 : CriticalTensor.Spans 58 125 180 3615 := CriticalAugmented.zero_iff_spans.mp Trees.rwE
theorem span_59_120 : CriticalTensor.Spans 59 120 176 3530 := CriticalAugmented.zero_iff_spans.mp Trees.rwF
theorem span_60_116 : CriticalTensor.Spans 60 116 173 3470 := CriticalAugmented.zero_iff_spans.mp Trees.rwG
theorem span_61_112 : CriticalTensor.Spans 61 112 170 3406 := CriticalAugmented.zero_iff_spans.mp Trees.rwH
theorem span_62_109 : CriticalTensor.Spans 62 109 168 3369 := CriticalAugmented.zero_iff_spans.mp Trees.rwI
theorem span_62_110 : CriticalTensor.Spans 62 110 169 3400 := CriticalAugmented.zero_iff_spans.mp Trees.rwJ
theorem span_63_106 : CriticalTensor.Spans 63 106 166 3329 := CriticalAugmented.zero_iff_spans.mp Trees.rwK
theorem span_64_103 : CriticalTensor.Spans 64 103 164 3286 := CriticalAugmented.zero_iff_spans.mp Trees.rwL
theorem span_64_104 : CriticalTensor.Spans 64 104 165 3318 := CriticalAugmented.zero_iff_spans.mp Trees.rwM
theorem span_66_98 : CriticalTensor.Spans 66 98 161 3224 := CriticalAugmented.zero_iff_spans.mp Trees.rwN
theorem span_66_99 : CriticalTensor.Spans 66 99 162 3257 := CriticalAugmented.zero_iff_spans.mp Trees.rwO
theorem span_67_96 : CriticalTensor.Spans 67 96 160 3206 := CriticalAugmented.zero_iff_spans.mp Trees.rwP
theorem span_68_94 : CriticalTensor.Spans 68 94 159 3186 := CriticalAugmented.zero_iff_spans.mp Trees.rwQ
theorem span_68_95 : CriticalTensor.Spans 68 95 160 3220 := CriticalAugmented.zero_iff_spans.mp Trees.rwR
theorem span_69_92 : CriticalTensor.Spans 69 92 158 3164 := CriticalAugmented.zero_iff_spans.mp Trees.rwS
theorem span_70_91 : CriticalTensor.Spans 70 91 158 3175 := CriticalAugmented.zero_iff_spans.mp Trees.rwT
theorem span_71_90 : CriticalTensor.Spans 71 90 158 3185 := CriticalAugmented.zero_iff_spans.mp Trees.rwU
theorem span_72_87 : CriticalTensor.Spans 72 87 156 3122 := CriticalAugmented.zero_iff_spans.mp Trees.rwV
theorem span_72_88 : CriticalTensor.Spans 72 88 157 3158 := CriticalAugmented.zero_iff_spans.mp Trees.rwW
theorem span_73_86 : CriticalTensor.Spans 73 86 156 3129 := CriticalAugmented.zero_iff_spans.mp Trees.rwX
theorem span_74_85 : CriticalTensor.Spans 74 85 156 3135 := CriticalAugmented.zero_iff_spans.mp Trees.rwY
theorem span_74_86 : CriticalTensor.Spans 74 86 157 3172 := CriticalAugmented.zero_iff_spans.mp Trees.rwZ
theorem span_75_84 : CriticalTensor.Spans 75 84 156 3140 := CriticalAugmented.zero_iff_spans.mp Trees.rw0
theorem span_76_82 : CriticalTensor.Spans 76 82 155 3106 := CriticalAugmented.zero_iff_spans.mp Trees.rw1
theorem span_76_83 : CriticalTensor.Spans 76 83 156 3144 := CriticalAugmented.zero_iff_spans.mp Trees.rw2
theorem span_77_82 : CriticalTensor.Spans 77 82 156 3147 := CriticalAugmented.zero_iff_spans.mp Trees.rw3
theorem span_78_80 : CriticalTensor.Spans 78 80 155 3110 := CriticalAugmented.zero_iff_spans.mp Trees.rw4
theorem span_78_81 : CriticalTensor.Spans 78 81 156 3149 := CriticalAugmented.zero_iff_spans.mp Trees.rw5
theorem span_79_80 : CriticalTensor.Spans 79 80 156 3150 := CriticalAugmented.zero_iff_spans.mp Trees.rw6

def cases : List (ℕ × ℕ × ℕ × ℕ) := [
  (57,130,184,3695),
  (58,124,179,3586),
  (58,125,180,3615),
  (59,120,176,3530),
  (60,116,173,3470),
  (61,112,170,3406),
  (62,109,168,3369),
  (62,110,169,3400),
  (63,106,166,3329),
  (64,103,164,3286),
  (64,104,165,3318),
  (66,98,161,3224),
  (66,99,162,3257),
  (67,96,160,3206),
  (68,94,159,3186),
  (68,95,160,3220),
  (69,92,158,3164),
  (70,91,158,3175),
  (71,90,158,3185),
  (72,87,156,3122),
  (72,88,157,3158),
  (73,86,156,3129),
  (74,85,156,3135),
  (74,86,157,3172),
  (75,84,156,3140),
  (76,82,155,3106),
  (76,83,156,3144),
  (77,82,156,3147),
  (78,80,155,3110),
  (78,81,156,3149),
  (79,80,156,3150)]

theorem count : cases.length = 31 ∧ cases.Nodup := by decide +kernel

theorem spans (a b c r : ℕ) (mem : (a,b,c,r) ∈ cases) : CriticalTensor.Spans a b c r := by
  have all : ∀ p ∈ cases, CriticalTensor.Spans p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [cases,List.forall_mem_cons]
    exact ⟨span_57_130,
      span_58_124,
      span_58_125,
      span_59_120,
      span_60_116,
      span_61_112,
      span_62_109,
      span_62_110,
      span_63_106,
      span_64_103,
      span_64_104,
      span_66_98,
      span_66_99,
      span_67_96,
      span_68_94,
      span_68_95,
      span_69_92,
      span_70_91,
      span_71_90,
      span_72_87,
      span_72_88,
      span_73_86,
      span_74_85,
      span_74_86,
      span_75_84,
      span_76_82,
      span_76_83,
      span_77_82,
      span_78_80,
      span_78_81,
      span_79_80,by simp⟩
  exact all _ mem

end Deficit20B

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R2.H3 := by
  exact Deficit20B.spans
