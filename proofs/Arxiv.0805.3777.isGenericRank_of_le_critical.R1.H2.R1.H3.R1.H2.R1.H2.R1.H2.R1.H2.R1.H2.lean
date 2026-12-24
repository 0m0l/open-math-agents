import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/- Tangent spanning for the ten deficit-17 formats.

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

namespace Deficit17.Trees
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
    (f : Aug b a c r (k+s) m n) (g : Aug d a c s (k+r) u v) :
    Aug a (b+d) c (r+s) (m+u) k (n+v) := Y k r s (U f) (U g)

private theorem C {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a d b s u (k+r) v) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V (U f)) (V g)

private theorem D {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a d b s u (k+r) v) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V f) (V g)

private theorem E {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V (U f)) g

private theorem F {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Aug (a+d) b c (r+s) k (m+u) (n+v) := X k r s f g

private theorem G {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Aug a (b+d) c (r+s) (m+u) k (n+v) := Y k r s f g

private theorem H {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug a d c s u (k+r) v) :
    Aug a (b+d) c (r+s) (m+u) k (n+v) := Y k r s (U f) g

private theorem L {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s f g

private theorem O {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a b d s u v (k+r)) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V f) g

private theorem S {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug c b a r (k+s) n m) (g : Aug d a b s (k+r) u v) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (U (V (U f))) (V (U g))

private theorem T {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug d b a s (k+r) v u) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V (U f)) (U (V (U g)))

private theorem W {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug d a b s (k+r) u v) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V f) (V (U g))

private theorem a {a d b c m n u v : ℕ} (s : ℕ) {k r : ℕ}
    (f : Aug c b a r (k+s) n m) (g : Aug a b d s u v (k+r)) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (U (V (U f))) g

/- Reused subtrees share a name. Each local proof is ordered by dependency. -/
lemma pa:Aug 1 2 2 0 0 0 2:=matrix_leaf (by decide)
abbrev pc:=X 0 0 0 pa (V pa)
abbrev pai:=L 0 pc pc
lemma pA:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev pw:=D 0 pA pA
abbrev pfO:=C 0 pai pw
lemma pb:Aug 1 2 2 0 2 0 1:=matrix_leaf (by decide)
abbrev pp:=S 0 pb pb
abbrev pL:=L 0 pp pc
abbrev pG:=G 0 pL pL
lemma pE4:Aug 1 2 2 1 1 0 0:=matrix_leaf (by decide)
abbrev pfP:=B 0 pE4 pb
abbrev pfQ:=Z 1 0 1 (V (U pb)) (U pfP)
abbrev pg:=A 0 pa pc
abbrev pd6:=W 0 pfQ pg
abbrev pay:=A 0 pd6 pw
abbrev pbw:=A 1 pG pay
abbrev ppb:=C 1 pfO pbw
abbrev pf:=E 0 pb pc
abbrev pb5:=D 0 pf pf
lemma pc0:Aug 1 2 3 0 0 3 0:=matrix_leaf (by decide)
abbrev po:=B 0 pc0 pf
abbrev ph:=A 0 po po
abbrev pc1:=A 0 pb5 ph
abbrev pe:=E 0 pb pp
abbrev pM:=A 0 pe pe
lemma pbx:Aug 1 2 3 0 2 2 0:=matrix_leaf (by decide)
abbrev paT:=H 0 pbx pe
abbrev paU:=A 0 paT paT
abbrev pb6:=C 0 pM paU
abbrev ppc:=A 0 pc1 pb6
lemma pE5:Aug 1 2 3 0 0 0 2:=matrix_leaf (by decide)
abbrev pH:=B 0 pE5 pf
abbrev pb7:=A 0 pH pH
abbrev phX:=A 0 pb5 pb7
abbrev pvo:=A 0 phX phX
abbrev pt:=D 0 pA pf
lemma pE6:Aug 1 2 3 0 3 0 1:=matrix_leaf (by decide)
abbrev pi:=C 0 pE6 pA
abbrev pu:=A 0 paT pi
abbrev p7:=A 0 pt pu
abbrev pvp:=A 0 p7 p7
abbrev pR:=D 0 pp pp
abbrev pd7:=B 0 pR pR
abbrev phY:=Z 1 0 0 (U (V pp)) (V pp)
abbrev pkX:=E 0 pa pA
abbrev paz:=W 0 phY pkX
abbrev pq:=A 0 pd7 paz
abbrev paV:=L 0 pq pq
abbrev phZ:=G 0 pL phY
abbrev ph0:=L 0 pp pp
abbrev pr:=G 0 ph0 ph0
abbrev px:=F 0 phZ pr
abbrev pby:=L 0 px px
abbrev ppd:=G 0 paV pby
abbrev pc2:=Z 1 1 0 (U pfP) pc
abbrev pW:=G 0 pc2 pL
abbrev pd8:=S 0 pW pq
abbrev paj:=D 0 pg pg
abbrev paW:=B 0 paj pM
abbrev pI:=B 0 pt pt
abbrev pbz:=A 0 paW pI
abbrev pkY:=D 0 pd8 pbz
abbrev ph1:=B 1 pkY pkY
abbrev pX:=A 0 phZ paW
abbrev ph2:=A 0 p7 pX
abbrev pfR:=G 0 pai pai
abbrev pc3:=B 0 paj paj
abbrev pc4:=A 0 pfR pc3
abbrev pd9:=C 0 phX pc4
abbrev ppe:=A 0 ph2 pd9
abbrev pb8:=E 1 pb pfP
abbrev ppf:=H 1 pE6 pb8
lemma ppg:Aug 1 3 3 0 3 0 2:=matrix_leaf (by decide)
abbrev pd:=B 0 ppg pi
abbrev pvq:=A 0 ppf pd
abbrev paA:=D 0 pfQ pe
lemma pE7:Aug 1 3 3 0 6 0 1:=matrix_leaf (by decide)
abbrev paX:=X 6 0 0 (V pE7) pE7
abbrev pY:=A 0 paX po
abbrev pfS:=C 0 paA pY
lemma pWj:Aug 1 5 5 0 15 0 2:=matrix_leaf (by decide)
abbrev pl:=F 0 pa pa
abbrev ph3:=O 0 pl pA
abbrev pbA:=E 0 pe paX
abbrev ph4:=C 0 ph3 pbA
abbrev pc5:=F 0 pWj ph4
abbrev pph:=L 0 pl pl
abbrev ppi:=D 0 pph pw
abbrev pS:=D 0 pe pe
abbrev pZ:=A 0 paX paX
abbrev paY:=C 0 pS pZ
abbrev pc6:=A 0 ppi paY
abbrev pea:=A 0 pc5 pc6
abbrev p0:=Y 2 0 0 ph0 (U pR)
abbrev pfT:=B 0 paA pt
abbrev p1:=A 1 p0 pfT
abbrev pc7:=C 1 pc1 p1
abbrev pkZ:=A 0 pc7 pd9
lemma pazT:Aug 1 2 4 0 2 3 0:=matrix_leaf (by decide)
abbrev pN:=B 0 pazT pR
abbrev pfU:=C 0 pR pN
abbrev ph5:=L 0 pc pe
abbrev pb9:=O 0 pA pi
abbrev ppj:=H 0 ph5 pb9
abbrev ppk:=L 0 pc pf
abbrev pfV:=O 0 pg pH
abbrev pWk:=H 0 ppk pfV
abbrev paB:=F 0 ppj pWk
abbrev pfW:=E 0 pfU paB
abbrev pvr:=A 0 pfW pfW
abbrev p8:=A 0 pi pH
abbrev pc8:=A 0 pY p8
abbrev p9:=B 0 pL pL
abbrev py:=B 0 p0 p9
abbrev pfX:=S 0 pW py
abbrev ppl:=C 1 pc8 pfX
abbrev pm:=A 0 pi pi
abbrev peb:=W 0 pZ pm
abbrev p2:=A 0 paW paW
abbrev ppm:=A 0 peb p2
abbrev ppn:=A 0 ppl ppm
abbrev pc9:=A 0 p8 p8
abbrev pk0:=W 0 pl pc
abbrev pak:=A 0 pR pk0
abbrev pec:=S 0 pak pak
abbrev ph6:=C 0 pW pec
abbrev pfY:=C 1 pc9 ph6
abbrev pk1:=A 0 pm pm
abbrev pal:=A 0 pI pI
abbrev ppo:=C 0 pk1 pal
abbrev ppp:=A 0 pfY ppo
abbrev pWl:=A 1 ppn ppp
abbrev p3:=A 0 pW pq
abbrev ph7:=C 1 pk1 p3
abbrev ppq:=A 0 pb7 pb7
abbrev ped:=A 0 pc3 pc3
abbrev ppr:=C 0 ppq ped
abbrev pWm:=A 0 ph7 ppr
lemma pWn:Aug 1 3 3 0 0 0 3:=matrix_leaf (by decide)
abbrev pca:=H 0 pE6 pf
abbrev pv:=F 0 pWn pca
abbrev pE8:=let i:=S 0 pv pv;D 0 i pc8
abbrev ps:=A 0 pE7 paX
abbrev pam:=E 0 po ps
abbrev paZ:=C 0 pH pd
abbrev pk2:=A 0 pam paZ
abbrev p4:=C 0 pt pY
abbrev pa0:=C 0 pN p8
abbrev ph8:=A 0 p4 pa0
abbrev pfZ:=A 0 pk2 ph8
abbrev pvs:=A 0 pE8 pfZ
abbrev pvt:=A 0 pWm pvs
abbrev pWo:=A 1 pfY pfY
abbrev pk3:=A 0 ph pb7
abbrev pk4:=C 1 pk3 p3
abbrev pvu:=C 0 pc8 p2
abbrev pf0:=A 0 pk4 pvu
abbrev pWp:=let i:=A 1 pWo pf0;A 3 pvt i
abbrev pazU:=let i:=A 0 ppb ppc;let j:=A 0 pvo pvp;let k:=A 0 i j;let l:=A 2 ppd ph1;let m:=C 2 k l;let n:=D 1 pvq pfS;let o:=C 0 n pea;let p:=A 2 ppe o;let q:=A 0 pkZ pvr;let r:=A 1 p q;let s:=A 3 m r;let t:=A 2 pWl pWl;let u:=A 4 t pWp;A 8 s u
abbrev pee:=C 0 pe pi
abbrev ph9:=D 0 ph0 pt
lemma pWq:Aug 1 5 6 1 20 0 0:=matrix_leaf (by decide)
abbrev pk5:=D 0 pl pl
abbrev pf1:=C 0 pk5 pw
abbrev pWr:=let i:=C 0 ph3 pf1;F 0 pWq i
abbrev pf2:=G 0 pph pph
abbrev paC:=B 0 pw pw
abbrev pda:=A 0 pf2 paC
abbrev pvv:=A 0 ppi pda
abbrev pWs:=A 0 pWr pvv
abbrev pvw:=let i:=D 0 pee ph9;C 1 i pWs
abbrev pk6:=L 0 pfP pc
abbrev pps:=G 0 pk6 pai
abbrev pia:=B 0 pai pai
abbrev pan:=A 0 paz pia
abbrev pk7:=A 0 pps pan
abbrev ppt:=C 1 pk3 pk7
abbrev pa1:=X 2 0 0 (V pG) pG
abbrev pao:=A 0 pG pa1
abbrev pf3:=A 0 pc8 pao
abbrev ppu:=A 0 ppt pf3
abbrev pef:=A 1 pvw ppu
abbrev pvx:=C 1 pk0 pd6
abbrev ppv:=A 0 pg pg
abbrev pib:=C 0 pai ppv
abbrev pcb:=B 0 pvx pib
abbrev pk8:=D 0 pcb pc4
abbrev pJ:=A 0 pr pI
lemma pWt:Aug 1 4 4 0 1 0 4:=matrix_leaf (by decide)
lemma pazV:Aug 1 2 4 0 0 0 2:=matrix_leaf (by decide)
abbrev pcc:=H 0 pazV pw
abbrev pE:=B 0 p9 pcc
abbrev pj:=F 0 pG pG
abbrev pap:=A 0 pG pj
abbrev pk9:=D 0 p3 pap
abbrev pdb:=A 0 pc3 paC
abbrev pa2:=Y 0 0 0 pph (U pai)
abbrev pB:=B 0 pa2 pr
abbrev pbB:=A 0 pG pB
abbrev pvy:=D 0 pdb pbB
lemma pWu:Aug 1 5 5 0 10 0 3:=matrix_leaf (by decide)
abbrev pdc:=F 0 pWu ppj
abbrev pWv:=E 0 pbA pdc
abbrev pic:=O 0 pf pca
abbrev pbC:=C 0 pH pv
abbrev pvz:=B 0 pic pbC
abbrev ppw:=E 0 pg po
abbrev pE9:=H 0 ppk ppw
abbrev paD:=F 0 ph4 pE9
abbrev ppx:=A 0 pvz paD
abbrev pla:=C 0 pWv ppx
lemma pazW:Aug 1 3 3 1 4 0 0:=matrix_leaf (by decide)
abbrev pf4:=E 0 pazW pd
abbrev pWw:=A 0 pf4 pm
abbrev pf5:=A 0 pps pE
abbrev pvA:=A 0 paC paC
abbrev pf6:=C 0 pk3 pvA
abbrev pid:=let i:=A 1 pWw pf5;let j:=A 0 i pf6;A 2 pla j
abbrev pf7:=D 0 pbw pJ
abbrev plb:=B 1 pf7 pf7
abbrev plc:=D 0 pbB pbB
abbrev ppy:=D 0 pbz pbz
abbrev pvB:=B 0 plc ppy
abbrev pFa:=A 0 plb pvB
abbrev pld:=C 2 pid pFa
abbrev pvC:=C 1 phX pcb
abbrev pvD:=A 0 pvC pfW
abbrev pvE:=A 1 peb p3
abbrev pFb:=A 0 pvE pf6
abbrev ppz:=A 1 pvD pFb
abbrev pbD:=C 0 pg pe
abbrev pie:=D 0 ph0 pbD
abbrev pcd:=A 0 pfR paC
abbrev pf8:=C 0 pfO pcd
abbrev peg:=D 0 pb8 pf
abbrev pf9:=O 0 pA pw
abbrev pWx:=L 0 po paT
abbrev pO:=B 0 pf9 pWx
abbrev pWy:=let i:=D 1 peg peg;B 0 i pO
abbrev pWz:=A 2 pf8 pWy
abbrev pWA:=let i:=D 0 pib pie;H 2 i pWz
abbrev pFc:=D 0 pvA pap
abbrev pWB:=B 0 pFc pFc
abbrev pFd:=A 0 pWA pWB
abbrev pWC:=C 2 ppz pFd
abbrev ple:=A 1 pc1 pbw
abbrev pvF:=E 0 pie paD
abbrev ppA:=A 0 peg p8
abbrev pvG:=E 0 ppA paB
abbrev pce:=D 0 pb8 pA
abbrev pga:=B 0 pce pM
abbrev pC:=A 1 p0 pga
abbrev pP:=A 0 pr paW
abbrev pvH:=A 0 pC pP
abbrev pvI:=B 1 pvG pvH
abbrev ppB:=D 0 pap pap
abbrev ppC:=S 0 paW paW
abbrev pWD:=D 0 ppC ppC
abbrev pWE:=B 0 ppB pWD
abbrev pFe:=S 0 pvI pWE
abbrev pWF:=let i:=A 0 ple pvF;let j:=A 0 i pvs;C 2 j pFe
abbrev pWG:=A 3 pWC pWF
abbrev ppD:=A 1 pvD pWm
lemma pazX:Aug 1 2 2 0 4 0 0:=matrix_leaf (by decide)
abbrev pF:=E 0 pazX pl
abbrev peh:=C 0 pf pF
abbrev pa3:=A 0 peh pu
abbrev pa4:=A 0 pN pN
abbrev pT:=A 0 pr pa4
abbrev ppE:=C 0 pa3 pT
abbrev ppF:=D 0 pF pF
abbrev pvJ:=A 0 ppF pb7
abbrev pif:=A 0 pf2 pc3
abbrev pWH:=C 0 pvJ pif
abbrev pWI:=A 0 ppE pWH
abbrev pig:=G 0 pc2 phY
abbrev paq:=C 0 pig px
abbrev ppG:=C 1 pc8 paq
abbrev pdd:=C 0 pc9 pdb
abbrev pde:=A 0 ppG pdd
abbrev pdf:=A 0 pS pm
abbrev pih:=C 0 pdf pJ
lemma pvK:Aug 1 2 3 1 2 0 0:=matrix_leaf (by decide)
abbrev pbE:=C 0 pvK pA
abbrev pii:=O 1 pA pbE
abbrev pFf:=H 1 ph5 pii
abbrev pbF:=O 0 pe paT
abbrev pFg:=G 0 ph5 pbF
abbrev plf:=X 3 0 0 ppg (V pi)
abbrev pij:=E 0 paT plf
abbrev pbG:=H 0 pfV pij
abbrev pa5:=F 0 pFg pbG
abbrev pvL:=a 0 pFf pa5
abbrev pvM:=C 1 pih pvL
abbrev par:=C 0 p9 pj
abbrev pWJ:=C 0 pk1 par
abbrev pFh:=O 0 pe pS
lemma pFi:Aug 1 3 6 0 3 5 0:=matrix_leaf (by decide)
abbrev paE:=F 0 pFi pFh
abbrev pWK:=B 0 pFh paE
lemma pazY:Aug 1 3 4 0 6 2 0:=matrix_leaf (by decide)
abbrev pbH:=B 1 pazY pd6
abbrev pik:=C 1 pw pbH
abbrev paF:=C 0 pa pl
abbrev pil:=D 0 paF paF
abbrev pvN:=A 0 pil ph
abbrev pFj:=A 0 pik pvN
abbrev pWL:=A 1 pWK pFj
abbrev pWM:=let i:=A 1 pWJ pWL;A 1 pvM i
abbrev plg:=C 0 pdf pcd
abbrev ppH:=L 0 pp pe
abbrev pdg:=E 0 pg paT
abbrev ppI:=H 0 ppH pdg
abbrev paa:=F 0 pWu ppI
abbrev pcf:=B 0 ppI paa
abbrev pgb:=E 0 pFf pcf
abbrev pFk:=C 1 plg pgb
lemma pazZ:Aug 1 2 4 0 0 4 0:=matrix_leaf (by decide)
abbrev pa6:=H 0 pazZ pw
abbrev pU:=A 0 pak pa6
abbrev plh:=A 0 pps pU
abbrev pim:=C 1 pc9 plh
abbrev pab:=E 0 po pv
abbrev pvO:=A 0 pab pbC
abbrev pei:=A 0 ph9 pJ
abbrev pvP:=A 0 pvO pei
abbrev pin:=A 0 pim pvP
abbrev pWN:=A 1 pFk pin
abbrev pFl:=A 1 ppe pde
abbrev pbI:=S 0 p0 p0
abbrev pbJ:=E 0 p0 pbI
abbrev pli:=C 0 peb pbJ
abbrev pn:=B 0 ppg paT
abbrev p5:=C 0 paT pn
abbrev pvQ:=A 0 p5 p5
abbrev pac:=C 0 paj paU
abbrev pio:=A 0 pik pac
abbrev pdh:=A 1 pvQ pio
abbrev pWO:=A 1 pli pdh
abbrev pvR:=A 1 pvM pWO
abbrev pip:=A 1 pc8 pf5
abbrev pvS:=A 0 pab pab
abbrev pa7:=C 0 pbD pu
abbrev pgc:=A 0 pa7 pa7
abbrev pej:=A 0 pvS pgc
abbrev plj:=A 0 pip pej
abbrev pWP:=A 1 pFk plj
abbrev piq:=C 1 pdf pbw
abbrev pdi:=C 0 pR pbD
abbrev pek:=F 0 ppI ppj
abbrev plk:=E 0 pdi pek
abbrev pir:=A 0 piq plk
abbrev pel:=C 0 pig pbI
abbrev pll:=A 1 peb pel
abbrev pis:=C 0 pk3 pap
abbrev pem:=A 0 pll pis
abbrev pit:=A 1 pir pem
abbrev pWQ:=D 0 pdb pdb
abbrev pgd:=D 0 pao pao
abbrev pFm:=B 0 pWQ pgd
abbrev plm:=A 0 pWA pFm
abbrev paG:=A 0 pca pv
abbrev pWR:=C 1 paG ppA
abbrev pFn:=D 0 paG paG
lemma paz0:Aug 1 6 6 0 18 0 3:=matrix_leaf (by decide)
abbrev pvT:=L 0 pe pf
abbrev pWS:=let i:=E 0 pkX paz;H 0 pvT i
abbrev pFo:=F 0 paz0 pWS
abbrev pWT:=G 0 pf9 pf9
abbrev pdj:=F 0 pWS pWT
abbrev pvU:=let i:=A 0 pFo pdj;C 0 pE8 i
abbrev ppJ:=D 0 pX pX
abbrev pFp:=A 0 paD paD
abbrev pWU:=A 0 pao pao
abbrev pas:=C 0 pw pm
abbrev pln:=A 0 pas pas
abbrev pen:=A 0 pio pln
abbrev pvV:=A 1 pWU pen
abbrev plo:=C 1 paj pf4
abbrev peo:=A 0 plo pas
abbrev plp:=A 1 pvO peo
abbrev pWV:=A 1 pE8 plp
abbrev piu:=A 1 pla pWV
abbrev pep:=D 0 p1 pX
abbrev pFq:=D 0 pda pda
abbrev pFr:=B 0 pep pFq
abbrev plq:=D 0 plh pbB
abbrev pvW:=B 1 plq pkY
abbrev pFs:=let i:=A 2 pFr pvW;C 3 piu i
abbrev pWW:=O 0 pl pg
abbrev pFt:=H 0 pWW pdg
abbrev pdk:=F 0 pWj pFt
abbrev pWX:=A 0 pdk pc6
abbrev pWY:=C 0 pih pWX
abbrev ppK:=C 0 pc9 pbB
abbrev pvX:=C 0 pee pdf
abbrev ppL:=A 1 pvX peo
abbrev plr:=A 1 ppK ppL
abbrev pWZ:=A 1 pWY plr
abbrev piv:=A 0 peg pY
abbrev pW0:=A 1 piv piv
abbrev pFu:=D 0 pc8 pk3
abbrev pW1:=A 0 pdj pdj
abbrev pW2:=let i:=D 0 piv pc1;let j:=A 0 pc1 pc1;let k:=A 2 j pW0;let l:=C 2 i k;let m:=C 0 pFu pW1;let n:=A 0 l m;A 3 pWZ n
abbrev paz1:=let i:=A 1 pWI pde;let j:=A 1 ppD i;let k:=A 2 pWM pWN;let l:=A 4 j k;let m:=A 1 ppz pFl;let n:=A 2 pvR pWP;let o:=A 4 m n;let p:=A 7 l o;let q:=A 2 pit plm;let r:=A 1 ppA ppA;let s:=A 2 pFn r;let t:=C 2 pWR s;let u:=A 0 t pvU;let v:=C 0 ppJ pFp;let w:=A 1 v pvV;let x:=A 1 u w;let y:=A 4 q x;let z:=A 4 pFs pW2;let q18:=A 8 y z;A 16 p q18
abbrev piw:=H 0 pc2 ph0
abbrev pbK:=C 0 piw pq
abbrev pls:=C 1 pk1 pbK
lemma pFv:Aug 1 4 4 0 12 0 1:=matrix_leaf (by decide)
abbrev pix:=X 12 0 0 (V pFv) pFv
abbrev pcg:=A 0 pix pix
abbrev pch:=C 0 pG pcg
abbrev ppM:=C 0 ppq pch
abbrev pvY:=A 0 pls ppM
abbrev pFw:=A 1 pir pvY
lemma paz2:Aug 1 3 4 1 6 0 0:=matrix_leaf (by decide)
abbrev pa8:=B 0 paz2 pN
abbrev plt:=A 1 pt pa8
abbrev pvZ:=T 1 pG pay
abbrev pW3:=let i:=C 1 plt pvZ;A 2 pd9 i
lemma paz3:Aug 1 4 4 0 8 0 2:=matrix_leaf (by decide)
abbrev pat:=F 0 paz3 paz
abbrev pW4:=C 0 peg pat
abbrev pFx:=let i:=C 1 pW4 p3;let j:=A 2 pdd i;A 2 pW3 j
abbrev paH:=C 0 plt pP
abbrev pv0:=C 0 pb6 pX
abbrev pdl:=A 0 paH pv0
abbrev pW5:=D 0 paU paU
abbrev pge:=B 0 pc2 pR
abbrev paI:=a 0 pge py
abbrev pW6:=C 1 pW5 paI
abbrev pW7:=A 1 pW6 pfY
abbrev pW8:=A 2 pdl pW7
abbrev piy:=C 1 pbD pay
abbrev pbL:=D 0 ph paU
abbrev ppN:=B 0 piy pbL
abbrev pW9:=O 0 pp pR
abbrev pXa:=D 0 paA pM
abbrev pFy:=H 1 pW9 pXa
abbrev piz:=D 0 pn pd
abbrev pXb:=B 0 piz piz
abbrev pbM:=L 0 pd pd
abbrev pv1:=D 0 ps ps
abbrev pFz:=B 0 pbM pv1
abbrev pFA:=A 0 pXb pFz
abbrev ppO:=C 0 pFy pFA
abbrev pXc:=let i:=A 1 ppN ppN;A 1 i ppO
abbrev ppP:=D 0 pfX p2
abbrev pv2:=D 0 pel ppC
abbrev pXd:=B 1 pk9 pv2
abbrev pXe:=let i:=C 1 pWw pfX;A 2 pis i
abbrev pv3:=A 0 pu pu
abbrev pFB:=C 1 pv3 paq
abbrev plu:=B 0 pk5 pai
abbrev pa9:=A 0 pix plu
abbrev ppQ:=A 0 pps pa9
abbrev pv4:=C 1 ppq ppQ
abbrev pv5:=A 1 pFB pv4
abbrev pv6:=A 1 pv5 pem
abbrev pXf:=let i:=C 1 pe pbE;D 0 i pfO
abbrev ppR:=C 0 pf po
abbrev pXg:=D 0 ppR pie
abbrev pv7:=F 0 pXf pXg
abbrev pgf:=C 0 pc1 pX
abbrev ppS:=A 0 pv7 pgf
abbrev pgg:=A 0 pY pY
abbrev pdm:=C 0 pig pq
abbrev ppT:=A 1 pgg pdm
abbrev plv:=A 0 pc8 pdb
abbrev pFC:=A 0 ppT plv
abbrev peq:=W 0 pC pX
abbrev pXh:=A 1 pk4 pk4
abbrev pXi:=A 2 pkZ pXh
abbrev piA:=C 0 pk1 pap
abbrev pv8:=let i:=A 0 piA piA;A 0 pf0 i
abbrev ppU:=D 0 pap pal
abbrev pv9:=B 0 ppU ppU
abbrev pXj:=D 1 pd8 pd8
abbrev pFD:=B 2 pXj pXj
abbrev pXk:=A 4 pv9 pFD
abbrev pXl:=A 2 pvW pvW
abbrev pXm:=C 4 pvt pXl
abbrev paz4:=let i:=A 4 pFw pFx;let j:=A 2 pW8 pit;let k:=A 5 i j;let l:=B 1 ppP ppP;let m:=A 2 l pXd;let n:=C 4 pXc m;let o:=A 1 pXe pde;let p:=A 3 o pv6;let q:=A 6 n p;let r:=A 13 k q;let s:=A 1 ppS pFC;let t:=B 0 peq ppJ;let u:=B 1 pv2 pv2;let v:=A 2 t u;let w:=C 3 s v;let x:=C 2 pXi plm;let y:=A 5 w x;let z:=C 4 pv8 pXk;let q18:=A 5 z pXm;let q19:=A 10 y q18;A 20 r q19
abbrev per:=B 0 pb5 pb5
abbrev pFE:=L 0 pI per
lemma paz5:Aug 1 4 4 0 0 0 4:=matrix_leaf (by decide)
abbrev paJ:=F 0 paz5 paC
abbrev pFF:=L 0 paJ paJ
abbrev ppV:=O 0 pm paC
abbrev pes:=E 0 pat pan
abbrev pwa:=B 0 ppV pes
abbrev pXn:=L 0 pi pw
abbrev pbN:=A 0 pf pf
abbrev ppW:=let i:=O 0 pbN p9;G 0 pXn i
abbrev pFG:=L 0 po ppv
abbrev pXo:=O 0 peh pa2
abbrev pFH:=let i:=G 0 pFG pXo;let j:=F 0 ppW i;A 0 pwa j
abbrev pet:=A 1 ppS pde
abbrev peu:=O 1 pf ppf
abbrev piB:=B 0 peu paZ
abbrev pXp:=D 0 pai pb5
abbrev pdn:=C 0 ppv pb7
abbrev piC:=B 0 pXp pdn
abbrev piD:=B 0 pWk pdc
abbrev ppX:=D 0 pb5 pS
abbrev pdo:=D 0 p8 p8
abbrev pwb:=B 0 ppX pdo
abbrev pFI:=A 0 pc5 pvz
abbrev plw:=C 0 paj ph
abbrev ppY:=A 0 plw pdn
abbrev pFJ:=S 0 pd ps
abbrev ppZ:=let i:=D 0 pbE pi;B 0 i pFJ
abbrev pgh:=let i:=D 0 ppw pfV;B 1 i ppZ
abbrev pFK:=C 1 ppY pgh
abbrev pFL:=F 0 pWT pFo
abbrev pFM:=A 0 pdj pFL
abbrev paz6:=let i:=H 0 pFE pFF;let j:=A 0 i pFH;let k:=A 2 j pet;let l:=O 1 phX piB;let m:=D 0 pk3 pk2;let n:=D 0 l m;let o:=C 0 piC piD;let p:=C 0 pwb pFI;let q:=D 0 o p;let r:=C 0 pFK pFM;let s:=B 1 q r;let t:=E 1 n s;A 2 k t
abbrev pFN:=A 0 pla pFH
abbrev piE:=A 0 pim piA
abbrev pwc:=A 1 piE piE
abbrev pXq:=T 0 pd pd
abbrev piF:=L 0 pv pv
abbrev pFO:=D 0 pv pv
abbrev pXr:=B 0 piF pFO
abbrev pwd:=A 0 pXr pdj
abbrev pwe:=let i:=D 1 pXq pW4;C 0 i pwd
abbrev pXs:=A 0 pv pv
abbrev pFP:=D 0 pXs pgg
lemma paz7:Aug 1 6 6 0 24 0 2:=matrix_leaf (by decide)
abbrev pXt:=let i:=L 0 pA paF;let j:=E 0 pL pix;C 0 i j
abbrev pXu:=F 0 paz7 pXt
abbrev pp0:=L 0 po po
abbrev pXv:=G 0 pp0 pp0
abbrev pFQ:=F 0 pXt pXv
abbrev pXw:=let i:=A 0 pXu pFQ;let j:=C 0 pFP i;A 0 pwe j
abbrev pXx:=D 0 p5 p7
abbrev pFR:=C 0 pXx pea
abbrev pFS:=A 1 pFR pvY
abbrev pev:=L 0 pq pj
abbrev pwf:=let i:=L 0 pU paJ;G 0 i pev
abbrev plx:=S 0 pay pj
abbrev pci:=A 0 pI px
abbrev pFT:=D 0 plx pci
abbrev ply:=A 0 pc3 paJ
abbrev pFU:=D 0 ply ply
abbrev pXy:=B 0 pFT pFU
abbrev pXz:=let i:=A 1 pwf pXy;C 1 pFS i
abbrev pFV:=C 0 pv0 pea
abbrev pba:=A 0 pa4 pa4
abbrev plz:=C 0 pc9 pba
abbrev pwg:=A 0 paZ paZ
abbrev pXA:=D 0 pil paj
abbrev pwh:=B 1 pXA piy
abbrev pFW:=A 1 pwg pwh
abbrev pbb:=O 0 pf pi
abbrev pp1:=G 0 ppH pbb
abbrev paK:=E 0 paX ps
abbrev pdp:=H 0 pbb paK
abbrev pdq:=F 0 pp1 pdp
abbrev pXB:=E 0 piB pdq
abbrev pwi:=C 1 pFq pXB
abbrev pcj:=let i:=D 0 paj pw;B 0 i pc8
abbrev pXC:=A 0 pcj pcj
abbrev pXD:=A 0 pgd pXC
abbrev pXE:=A 0 pf3 pf3
abbrev pFX:=A 0 ppK ppK
abbrev pXF:=A 0 pXE pFX
abbrev piG:=L 0 pj pan
abbrev pwj:=G 1 pc2 pc2
abbrev piH:=X 2 0 2 pr (V pwj)
abbrev pXG:=L 2 pa1 piH
abbrev pXH:=G 2 piG pXG
abbrev pp2:=B 0 pev pev
abbrev pk:=B 0 phZ pa2
abbrev pew:=L 0 pE pk
abbrev pgi:=L 0 pj pj
abbrev piI:=B 0 pew pgi
abbrev pFY:=let i:=B 0 pp2 piI;A 0 pXH i
abbrev piJ:=B 0 pO pO
abbrev pwk:=A 0 pFz piJ
abbrev pwl:=let i:=D 0 pFJ pc8;C 0 i pwk
abbrev pXI:=A 0 pwl pwl
abbrev pbc:=S 0 pG pB
abbrev pFZ:=D 0 pf5 pbc
abbrev pex:=A 0 pfS pa7
abbrev piK:=A 0 pex ph8
abbrev pXJ:=A 1 pFZ piK
abbrev pey:=D 0 pbc pbc
abbrev pwm:=A 0 peo pei
abbrev pF0:=A 1 pey pwm
abbrev paz8:=let i:=A 2 pFN pwc;let j:=A 1 pXw pXw;let k:=A 2 i j;let l:=A 4 paz6 k;let m:=A 1 plz pFW;let n:=A 1 pFV m;let o:=A 0 pwi pXD;let p:=A 1 n o;let q:=A 2 pXz p;let r:=C 2 pXF pFY;let s:=A 1 pXJ pF0;let t:=A 3 pXI s;let u:=A 3 r t;let v:=A 5 q u;A 9 l v
abbrev piL:=A 0 peb pbc
abbrev pF1:=A 0 pip piL
abbrev pwn:=A 1 pvr pF1
abbrev piM:=A 1 paY pC
abbrev plA:=A 0 piM plg
abbrev pF2:=A 1 ph7 ph7
abbrev pwo:=A 2 plA pF2
abbrev pXK:=A 3 pwn pwo
lemma paz9:Aug 1 4 5 0 12 2 0:=matrix_leaf (by decide)
abbrev pp3:=F 1 paz9 pvx
abbrev pD:=A 0 pa2 pI
abbrev pez:=C 0 pp3 pD
abbrev piN:=A 0 pez ppE
abbrev pgj:=C 1 peb paI
abbrev pF3:=A 0 pgj piA
abbrev pXL:=let i:=A 1 piN pF3;A 2 ppz i
abbrev plB:=A 1 pkZ piE
abbrev plC:=C 0 phX pD
abbrev pwp:=A 0 plC plC
abbrev pF4:=A 1 pwp pf0
abbrev pXM:=A 1 plB pF4
abbrev peA:=A 0 pd6 pbN
abbrev pdr:=A 1 p9 peA
abbrev pck:=C 1 pdf pdr
lemma pXN:Aug 1 3 4 0 1 4 0:=matrix_leaf (by decide)
abbrev plD:=D 0 pvZ pP
abbrev pF5:=B 1 plD plD
abbrev pXO:=A 0 pF5 pv9
abbrev pbd:=C 0 pi pd
abbrev pp4:=D 0 pbd paY
abbrev pXP:=E 0 pb8 paX
abbrev pwq:=let i:=L 0 pl pF;G 0 i pfV
abbrev pbO:=H 0 pbF pam
abbrev pp5:=B 0 pwq pbO
abbrev pp6:=let i:=C 1 ph3 pXP;E 0 i pp5
abbrev pwr:=C 1 pp4 pp6
abbrev pws:=B 1 pvG pvG
abbrev pXQ:=B 0 pvy pvy
abbrev pF6:=A 0 pws pXQ
abbrev pcl:=W 0 pY pu
abbrev pgk:=A 1 pcl paI
abbrev pXR:=A 0 pgk pvu
abbrev pF7:=D 0 pao pbz
abbrev pF8:=B 0 pF7 pF7
abbrev pp7:=A 0 pvI pF8
abbrev pgl:=D 0 pai pS
abbrev peB:=B 0 pgl pas
abbrev pgm:=A 0 pdc peB
abbrev pp8:=let i:=C 1 p5 pp3;C 0 i pgm
abbrev peC:=C 0 pW pa9
abbrev pp9:=C 1 ppq peC
abbrev pF9:=A 0 pp9 plz
abbrev pgn:=A 1 pp8 pF9
abbrev pGa:=C 2 pgn plm
abbrev paAa:=let i:=A 4 pXK pXK;let j:=A 3 pXL pXM;let k:=A 7 i j;let l:=C 0 pXN pat;let m:=C 0 l pD;let n:=A 0 pck m;let o:=A 1 n pF3;let p:=C 2 o pXO;let q:=A 1 pwr ppp;let r:=C 2 q pF6;let s:=A 4 p r;let t:=A 1 pdl pXR;let u:=A 2 t pp7;let v:=A 4 u pGa;let w:=A 8 s v;A 16 k w
abbrev piO:=let i:=C 0 paG p7;B 0 pXf i
abbrev pwt:=C 1 pgf piO
abbrev pqa:=let i:=A 1 pv4 ppL;A 2 pwt i
abbrev pds:=C 1 pb6 p1
abbrev pgo:=A 0 pds plC
abbrev pXS:=A 1 pls pls
abbrev pXT:=A 2 pgo pXS
abbrev pXU:=D 1 paG plo
abbrev peD:=H 0 pE5 pF
abbrev pXV:=D 0 pH peD
abbrev pGb:=B 0 pXV paE
abbrev pXW:=A 0 pGb pvv
abbrev pXX:=C 0 pXU pXW
abbrev pqb:=A 0 ppf ps
abbrev pGc:=C 0 pqb pij
abbrev peE:=D 1 pai peg
abbrev pbe:=A 0 pia pat
abbrev plE:=A 0 peE pbe
abbrev pwu:=A 1 pGc plE
abbrev pwv:=A 2 pdd pwu
abbrev pXY:=A 2 pXX pwv
abbrev pGd:=let i:=A 2 pXT pgn;let j:=A 3 pXY pXY;A 6 i j
abbrev pww:=C 0 pv3 p2
abbrev pXZ:=A 0 pww ppr
abbrev pX0:=A 0 ppe pXZ
abbrev pGe:=D 0 pbw pcd
abbrev pGf:=B 1 pGe pGe
abbrev pX1:=A 0 pGf pFm
abbrev pX2:=C 2 pX0 pX1
abbrev pX3:=C 0 plk ppx
abbrev pX4:=A 0 pf5 pao
abbrev plF:=A 1 pk2 pgh
abbrev pX5:=A 1 pX4 plF
abbrev pX6:=A 2 pwi pX5
abbrev pX7:=let i:=A 0 pX3 pwl;let j:=A 3 i pX6;A 3 pX2 j
abbrev pdt:=B 0 pt peh
abbrev piP:=B 0 pb5 ppF
abbrev pGg:=L 0 pdt piP
abbrev pwx:=D 0 pU pU
abbrev pGh:=L 0 po pbD
abbrev pGi:=let i:=O 0 pM p9;G 0 pGh i
abbrev pqc:=F 0 pGi ppW
abbrev pwy:=let i:=H 0 pGg pwx;let j:=A 0 pqc pwa;A 0 i j
abbrev pX8:=A 4 pwy pFx
abbrev piQ:=A 0 pa7 pJ
abbrev pwz:=A 0 pFB ppK
abbrev pX9:=let i:=A 0 piQ plg;A 1 i pwz
abbrev pYa:=A 1 pit pX9
abbrev pqd:=A 0 piE pXE
abbrev pGj:=A 3 pqd pv6
abbrev pYb:=T 0 pWt pan
abbrev pwA:=A 1 pgj pim
abbrev piR:=D 0 pcd pJ
abbrev pwB:=B 0 plD piR
abbrev pwC:=B 1 pFZ ppP
abbrev pwD:=B 0 pk8 ppJ
abbrev pwE:=B 1 pk9 pk9
abbrev pYc:=let i:=A 2 pwD pwE;C 3 pgn i
abbrev pYd:=A 1 pf0 pf0
abbrev pqe:=A 1 pde pde
abbrev pYe:=let i:=A 2 pwE pwE;C 4 pqe i
abbrev paAb:=let i:=A 3 pX8 pYa;let j:=A 4 pGj pGj;let k:=A 8 i j;let l:=C 0 pa3 pYb;let m:=A 0 paH l;let n:=A 2 m pwA;let o:=A 2 pwB pwC;let p:=C 3 n o;let q:=A 5 p pYc;let r:=A 2 ph1 ph1;let s:=C 4 pYd r;let t:=A 6 s pYe;let u:=A 12 q t;A 23 k u
abbrev pYf:=let i:=A 0 ppG pli;A 1 pgo i
abbrev pYg:=let i:=A 0 pgf pgf;A 1 i pf0
abbrev piS:=A 0 pp3 phX
abbrev pwF:=A 0 pc5 pc5
abbrev peF:=L 0 ps ps
abbrev pgp:=D 0 pd pd
abbrev pgq:=B 0 peF pgp
abbrev pgr:=G 0 piF pbM
abbrev pgs:=C 0 pf9 pO
abbrev pqf:=F 0 pgr pgs
abbrev pGk:=C 0 pk8 pFp
abbrev pYh:=let i:=A 1 peo peo;A 2 pWQ i
abbrev plG:=B 0 pgp pbM
abbrev plH:=D 0 ph5 pgl
abbrev pqg:=A 1 pM pbH
abbrev peG:=A 0 pca pca
abbrev pgt:=C 0 pbN peG
abbrev pwG:=A 0 pqg pgt
abbrev pgu:=B 1 plH pwG
abbrev pYi:=A 1 plG pgu
abbrev pgv:=D 0 pL pG
abbrev pcm:=E 0 pak pB
abbrev pgw:=B 0 pgv pcm
abbrev plI:=B 0 pdo pdo
abbrev pYj:=let i:=A 0 pgw plI;A 0 pYi i
abbrev pwH:=D 0 px pU
abbrev pYk:=B 0 pwH pwH
abbrev pqh:=D 0 pj pj
abbrev pwI:=D 0 pU pq
abbrev pGl:=let i:=B 0 pqh pwI;A 0 pYk i
abbrev pdu:=A 1 ppm plp
abbrev pYl:=A 0 pbC pbC
abbrev pGm:=D 0 pil pw
abbrev pwJ:=C 0 pf4 pZ
abbrev pYm:=B 1 pGm pwJ
abbrev plJ:=A 1 pYl pYm
abbrev plK:=A 1 ppo plJ
abbrev pwK:=A 1 pdu plK
abbrev plL:=L 0 pE pE
abbrev pGn:=G 0 plL pgi
abbrev pqi:=C 0 p8 pat
abbrev pYn:=C 0 peE paB
abbrev pYo:=C 1 pqi pYn
abbrev plM:=A 0 pat pat
abbrev plN:=A 0 pO plM
abbrev pYp:=let i:=O 0 pbD pd7;C 0 i plN
abbrev pYq:=B 0 pYo pYp
abbrev pGo:=let i:=A 1 pGn pYq;C 1 pid i
abbrev pwL:=D 0 pP pP
abbrev pGp:=C 1 pwL pXB
abbrev pqj:=A 1 paj pbH
abbrev pbf:=C 0 pbN pm
abbrev pcn:=A 0 pqj pbf
abbrev pdv:=D 0 pR pS
abbrev pau:=B 0 pS pS
abbrev pK:=A 0 pd7 pau
abbrev pgx:=A 0 pdv pK
abbrev pgy:=A 0 pcn pgx
abbrev pGq:=A 1 pWU pgy
abbrev pYr:=F 1 pW pW
abbrev pYs:=L 2 pj pYr
abbrev pGr:=G 2 pgi pYs
abbrev pGs:=D 0 pk pB
abbrev pwM:=B 0 pwH pGs
abbrev pqk:=B 0 pwI pwI
abbrev pYt:=let i:=A 0 pwM pqk;A 0 pGr i
abbrev pV:=C 0 pi pn
abbrev pGt:=A 0 pV pV
abbrev pql:=A 0 pac pac
abbrev pGu:=A 0 pGt pql
abbrev pYu:=let i:=A 0 ppr pGu;A 0 pin i
abbrev pYv:=B 0 pil pil
abbrev piT:=A 0 pYv paC
abbrev plO:=B 0 pii pdg
abbrev pwN:=A 0 plO p4
abbrev pGv:=A 0 paY paY
abbrev pqm:=A 0 pwN pGv
abbrev pYw:=let i:=D 0 piT piT;A 1 i pqm
abbrev plP:=A 0 plE pql
abbrev pwO:=A 1 pgd plP
abbrev paAc:=let i:=A 1 pYf pYg;let j:=C 0 piS pwF;let k:=C 0 pgq pqf;let l:=A 0 j k;let m:=A 2 pGk pYh;let n:=A 3 l m;let o:=A 4 i n;let p:=A 0 pXH pGl;let q:=C 2 pYj p;let r:=A 2 pwK pwK;let s:=A 4 q r;let t:=A 7 o s;let u:=A 1 pwt pdu;let v:=A 1 pGp pGq;let w:=A 2 u v;let x:=A 4 pGo w;let y:=C 2 pwc pYt;let z:=A 1 pYw pwO;let q18:=A 2 pYu z;let q19:=A 3 y q18;let q20:=A 7 x q19;A 14 t q20
abbrev pYx:=let i:=T 0 pWt pE;let j:=D 0 pJ i;let k:=B 0 pk8 j;let l:=B 0 pk9 pvy;let m:=A 1 k l;let n:=C 2 pef m;let o:=A 4 n pld;let p:=A 7 o pWG;let q:=A 15 pazU p;let r:=A 30 q paz1;let s:=A 17 paz4 paz8;let t:=A 61 r s;let u:=A 3 pwo pwo;let v:=A 3 pqa pqa;let w:=A 6 u v;let x:=A 11 w pGd;let y:=A 5 pX7 pX7;let z:=A 10 x y;let q18:=A 33 paAa z;let q19:=A 28 paAb paAc;let q20:=A 66 q18 q19;A 130 t q20
abbrev piU:=B 0 pce paj
abbrev pco:=A 1 pG piU
abbrev pbP:=C 1 pa3 pco
abbrev piV:=A 0 pbP pih
abbrev pYy:=A 2 piV pwA
abbrev pYz:=let i:=A 2 pYy ppz;let j:=A 2 plB plB;A 4 i j
abbrev pwP:=C 0 pL p9
abbrev pcp:=A 0 paF pf
abbrev pYA:=G 0 pf9 pp0
abbrev piW:=let i:=D 0 pN pcp;let j:=H 0 pvT i;F 0 j pYA
abbrev pGw:=let i:=D 0 pwP pwP;let j:=A 0 piW piW;H 0 i j
abbrev pYB:=A 0 pws pGw
abbrev pGx:=C 2 pFS pYB
abbrev piX:=C 0 piw pU
abbrev pGy:=C 1 pc9 piX
lemma paAd:Aug 1 4 6 0 18 0 1:=matrix_leaf (by decide)
abbrev pGz:=A 0 paF paF
abbrev pwQ:=D 0 pw pGz
abbrev pgz:=F 0 paAd pwQ
abbrev pYC:=let i:=C 0 pgz piT;A 0 pGy i
abbrev pqn:=A 1 ppS pYC
abbrev piY:=H 1 pbx pfQ
abbrev plQ:=E 1 pg piY
abbrev pYD:=H 1 ppH plQ
abbrev peH:=E 0 pYD pcf
abbrev plR:=C 1 ph2 peH
abbrev pGA:=W 0 p5 paG
abbrev pGB:=A 1 pGA pex
abbrev pwR:=A 1 ppM pGB
abbrev pwS:=A 1 plR pwR
abbrev pgA:=D 0 p5 p5
abbrev plS:=C 1 pN pa8
abbrev pbg:=A 0 plS pa7
abbrev pcq:=A 1 pgA pbg
abbrev pdw:=A 1 pis pcq
abbrev pGC:=A 1 plR pdw
abbrev pYE:=let i:=L 0 pH pH;G 0 i pf9
abbrev plT:=let i:=D 0 pM pbN;let j:=H 0 pvT i;F 0 j pYE
abbrev pGD:=let i:=C 0 pL pak;E 0 i plT
abbrev plU:=B 0 pGD pGD
abbrev pwT:=A 0 pGf plU
abbrev pwU:=C 2 plB pwT
abbrev pcr:=E 0 piY pn
abbrev peI:=B 1 pbF pcr
abbrev pgB:=B 0 pbF p5
abbrev plV:=A 0 ppI pgB
abbrev peJ:=C 0 peI plV
abbrev pwV:=let i:=D 0 pc4 pc4;C 1 i peJ
abbrev pbh:=A 0 paA peh
abbrev pbi:=A 1 pa6 pbh
abbrev pcs:=A 1 pgl pbi
abbrev pgC:=A 0 pcs pgc
abbrev pYF:=let i:=A 1 pX4 pgC;let j:=A 2 pwV i;A 3 pvR j
abbrev pYG:=A 0 pws plU
abbrev pYH:=C 2 pef pYG
abbrev piZ:=C 1 pbN pbH
abbrev pad:=let i:=C 1 pbd piZ;B 1 pXg i
abbrev peK:=C 1 pgf pad
abbrev pwW:=A 0 pqj paY
abbrev plW:=A 1 pGt pwW
abbrev pqo:=B 0 ppX pO
abbrev pGE:=E 0 pdi pqo
abbrev pct:=C 0 peI pa5
abbrev pwX:=C 1 pGE pct
abbrev pi0:=A 0 plO pa0
abbrev pi1:=A 0 paY pbf
abbrev pi2:=A 0 pi0 pi1
abbrev pGF:=A 1 pgd pi2
abbrev paAe:=let i:=A 2 pqn pqn;let j:=A 2 pwS pwS;let k:=A 4 i j;let l:=A 2 pet pet;let m:=A 2 pGC pGC;let n:=A 4 l m;let o:=A 8 k n;let p:=A 5 pwU pYF;let q:=A 1 ppo plW;let r:=A 1 peK q;let s:=A 1 pwX pGF;let t:=A 2 r s;let u:=A 4 pYH t;let v:=A 8 p u;A 17 o v
abbrev pYI:=D 0 pfO pfO
abbrev pYJ:=C 1 pR pce
abbrev pYK:=let i:=D 0 pYJ pib;F 0 i pYI
abbrev pYL:=B 1 pYI pYK
abbrev pGG:=A 0 plT plT
abbrev pYM:=let i:=A 0 pYL pGG;let j:=D 0 p7 p7;let k:=H 0 j pFp;let l:=B 0 pvy pF7;let m:=A 0 k l;C 0 i m
abbrev pdx:=L 0 ps pv
abbrev plX:=D 0 pd pv
abbrev pqp:=B 0 pdx plX
abbrev pwY:=A 0 ppZ pvO
abbrev pwZ:=D 0 pb7 pb7
abbrev pYN:=B 0 pwZ pwZ
abbrev pGH:=let i:=A 1 pqp pwY;let j:=A 0 pgw pYN;let k:=A 0 i j;let l:=A 0 plU pGw;C 0 k l
abbrev pYO:=D 0 pph paj
abbrev pw0:=B 0 pYO pac
abbrev pgD:=F 0 pFt ph4
abbrev pw1:=A 0 pw0 pgD
abbrev pYP:=let i:=D 0 p7 pas;H 0 i pw1
abbrev peL:=A 0 pW pk
abbrev pYQ:=D 1 peL peL
abbrev plY:=D 1 paq paq
abbrev pGI:=B 2 pYQ plY
abbrev pYR:=L 0 paC pI
abbrev paAf:=let i:=A 0 pa8 pu;let j:=C 1 i p3;let k:=A 1 j pv4;let l:=A 3 pWI k;let m:=L 0 pf2 pf2;let n:=L 0 pa2 pa2;let o:=G 0 m n;let p:=G 0 pYR pYR;let q:=F 0 o p;let r:=D 1 ppQ ppQ;let s:=B 2 r pYQ;let t:=A 4 q s;C 4 l t
abbrev plZ:=D 0 pdm pbz
abbrev pbj:=A 0 pI pa4
abbrev pl0:=D 0 pbc pbj
abbrev pGJ:=B 0 plZ pl0
abbrev pqq:=E 1 pE4 pfP
abbrev pGK:=let i:=D 2 pA pqq;B 2 pbD i
abbrev pw2:=D 1 p3 p3
abbrev pYS:=A 1 pem pvY
abbrev pYT:=let i:=D 1 pf5 peL;let j:=D 1 pfX paq;B 2 i j
abbrev pYU:=A 4 pvB pYT
abbrev paAg:=let i:=A 1 pYM pYM;let j:=A 2 pXF pqe;let k:=A 1 j pGH;let l:=A 3 i k;let m:=A 4 pYP pGI;let n:=C 4 pXT m;let o:=A 7 n paAf;let p:=A 2 paW pGK;let q:=D 1 p paq;let r:=B 2 q pw2;let s:=A 5 pGJ r;let t:=C 6 pv6 s;let u:=C 4 pYS pYU;let v:=A 6 t u;let w:=A 15 o v;A 29 l w
abbrev pGL:=let i:=A 0 pez pWH;A 1 i piE
abbrev pGM:=C 0 pgt pJ
abbrev pw3:=C 1 pdi pvZ
abbrev pw4:=A 1 pvQ pw3
abbrev pYV:=A 1 plz pw4
abbrev pYW:=C 0 pbP pWX
abbrev pgE:=A 1 pdd pdh
abbrev pYX:=A 1 pYW pgE
abbrev pqr:=A 0 pde pXZ
abbrev pYY:=A 1 pF2 ppp
abbrev pYZ:=A 3 pqr pYY
abbrev pGN:=A 0 pbd pbd
abbrev pl1:=A 1 pGN pwN
abbrev pw5:=A 1 pww pl1
abbrev pY0:=A 1 pw5 pw5
abbrev pY1:=C 1 pbA pvq
abbrev pqs:=A 0 pE9 pc5
abbrev pi3:=C 0 pY1 pqs
abbrev pGO:=A 0 pam pam
abbrev pY2:=D 0 ppw ppw
lemma paAh:Aug 1 5 6 0 20 2 0:=matrix_leaf (by decide)
abbrev pGP:=C 0 paF po
abbrev pY3:=D 0 pf1 pf1
abbrev pY4:=C 0 pk5 ppv
abbrev pY5:=A 0 pf5 pdb
abbrev pgF:=E 0 pw paC
abbrev pGQ:=let i:=B 0 pgF pwZ;let j:=A 0 plT i;C 0 pY5 j
abbrev pbk:=A 0 pa2 pa4
abbrev pi4:=A 0 pgl pbk
abbrev pGR:=A 0 pFj pi4
abbrev pY6:=let i:=A 1 plc pGR;A 1 pwV i
abbrev pY7:=A 2 pYX pY6
abbrev paAi:=let i:=D 0 plQ pGP;let j:=F 1 paAh i;let k:=B 1 pY2 j;let l:=A 1 pGO k;let m:=C 1 pi3 l;let n:=A 0 pda pda;let o:=D 0 pvx pY4;let p:=F 0 o pY3;let q:=B 1 pY3 p;let r:=C 1 n q;let s:=A 1 r pGQ;let t:=C 2 m s;A 4 t pY7
abbrev pw6:=D 0 pk7 pap
abbrev pGS:=B 0 pw6 pgd
abbrev pGT:=let i:=A 1 pGS pGS;C 2 pqd i
abbrev pGU:=D 0 pcd pcd
abbrev pY8:=A 0 peB peB
abbrev pw7:=C 0 pY pat
abbrev pY9:=D 0 pw7 pw7
abbrev pcu:=D 0 pY pY
abbrev pl2:=let i:=B 0 pk6 pL;C 0 i pan
abbrev pw8:=A 1 pcu pl2
abbrev pgG:=D 0 ph ph
abbrev pZa:=A 0 per per
abbrev pqt:=A 0 pgG pZa
abbrev pw9:=A 0 pw8 pqt
abbrev paAj:=let i:=A 1 pwp pF9;let j:=A 1 pGL i;let k:=A 1 pGM pp6;let l:=A 1 k pYV;let m:=A 2 l pYX;let n:=A 4 j m;let o:=A 2 pY0 pY0;let p:=A 4 pYZ o;let q:=A 8 n p;let r:=A 1 ppZ peo;let s:=A 2 pk4 r;let t:=A 2 s pwv;let u:=C 0 pGU pY8;let v:=A 1 pY9 pw9;let w:=A 1 u v;let x:=A 1 t w;let y:=A 6 pGT x;let z:=A 9 paAi y;A 17 q z
abbrev pGV:=B 0 pgF pgF
abbrev pGW:=let i:=A 0 pf8 pf8;let j:=A 0 pGV pGV;let k:=A 0 i j;C 2 k plm
abbrev pGX:=A 0 pf6 pf6
abbrev pZb:=let i:=A 0 pd9 pd9;A 0 i pGX
abbrev pGY:=A 2 pZb pef
abbrev pZc:=let i:=A 1 pip pip;A 2 pvw i
abbrev pxa:=E 0 pa3 paB
abbrev pGZ:=D 1 pfX pfX
abbrev pZd:=let i:=B 0 pxa pxa;let j:=D 1 pf5 pf5;let k:=B 2 j pGZ;A 4 i k
abbrev pi5:=A 0 pay pB
abbrev pl3:=F 0 pfR pfR
abbrev pi6:=A 0 pc3 pl3
abbrev pxb:=D 0 pi5 pi6
abbrev pG0:=A 0 paC pl3
abbrev pbQ:=F 0 pr pr
abbrev pbl:=C 0 pI pbQ
abbrev pG1:=D 0 pG0 pbl
abbrev pZe:=B 0 pxb pG1
abbrev pG2:=A 2 pX0 pid
abbrev pqu:=C 0 paH pea
abbrev pl4:=D 0 pij pij
abbrev pcv:=A 1 pl4 pcs
abbrev pcw:=A 1 pf3 pcv
abbrev pxc:=A 1 pqu pcw
abbrev pZf:=A 2 pxc pxc
abbrev pl5:=A 0 paY pda
abbrev pZg:=A 0 pl5 pl5
abbrev pZh:=A 1 piv pco
abbrev pqv:=B 0 pic pab
abbrev pdy:=A 0 pqv paB
abbrev pZi:=C 0 pZh pdy
abbrev pl6:=A 0 paK pbd
abbrev pi7:=let i:=D 0 pw ppv;B 0 i pc9
abbrev pcx:=A 0 pl6 pi7
abbrev pG3:=A 0 plv pcx
abbrev pqw:=B 0 ph9 pa7
abbrev pxd:=A 0 pgB pqw
abbrev peM:=A 0 pcl pal
abbrev pae:=A 1 pl6 pi0
abbrev pG4:=A 1 peM pae
abbrev pG5:=C 0 pV pa3
abbrev pgH:=B 0 pbb pV
abbrev pqx:=A 0 pgH pqw
abbrev pZj:=C 0 plk pqx
abbrev pG6:=let i:=A 0 pek pek;C 0 pGe i
abbrev pqy:=A 0 pi0 pi7
abbrev pZk:=let i:=A 0 pbc pbc;A 1 i pqy
abbrev pZl:=A 1 pG6 pZk
abbrev pG7:=A 1 pFR pem
abbrev pZm:=let i:=D 0 p2 p2;B 0 pey i
abbrev pZn:=A 0 pF5 pZm
abbrev pZo:=C 2 pG7 pZn
abbrev pG8:=A 0 pwN pcj
abbrev pl7:=A 1 ppB pG8
abbrev paAk:=let i:=A 4 pG2 pZf;let j:=A 1 plA ppn;let k:=A 1 pZg ppu;let l:=A 1 j k;let m:=A 0 pZi pG3;let n:=C 0 pfW pxd;let o:=A 1 n pG4;let p:=A 1 m o;let q:=A 3 l p;let r:=A 6 i q;let s:=C 0 pG5 pgm;let t:=A 1 s pem;let u:=A 2 t pp7;let v:=A 1 pZj pdw;let w:=A 2 v pZl;let x:=A 3 u w;let y:=A 1 pZj pwR;let z:=A 1 pG6 pl7;let q18:=A 2 y z;let q19:=A 3 pZo q18;let q20:=A 6 x q19;A 12 r q20
abbrev pZp:=let i:=A 1 pFP plJ;A 1 pla i
abbrev pZq:=A 1 pZp pZp
abbrev pgI:=D 0 pF pH
abbrev pxe:=B 0 pgI pV
abbrev pZr:=A 0 pxe pgD
abbrev pZs:=L 0 pbE pi
abbrev pZt:=L 0 pi pi
abbrev pZu:=G 0 pZs pZt
abbrev pG9:=G 0 pdx pdx
abbrev pHa:=F 0 pgs pG9
abbrev pHb:=C 0 pZu pHa
abbrev pZv:=A 0 plI plI
abbrev pHc:=A 0 plg plg
abbrev pqz:=A 1 pHc ppu
abbrev pxf:=G 0 piG piG
abbrev pl8:=A 0 pay pj
abbrev pbm:=A 0 paW px
abbrev pqA:=A 0 paB piC
abbrev pZw:=A 0 peo ppY
abbrev pHd:=O 1 p8 piU
abbrev pZx:=let i:=O 0 pb7 pc3;let j:=D 0 pHd i;let k:=D 0 paJ paJ;let l:=H 0 pGg k;F 0 j l
abbrev pHe:=let i:=B 1 pc2 pc2;let j:=B 2 pcc i;let k:=L 2 pE j;G 2 plL k
abbrev pZy:=C 0 pa1 pcg
abbrev pHf:=D 0 pc9 ppq
abbrev pHg:=A 0 pdb pdb
abbrev pHh:=let i:=D 0 pt pt;let j:=D 0 i pwP;let k:=B 0 pgG pgG;let l:=A 0 pFQ k;H 0 j l
abbrev paAl:=let i:=A 1 pla pZx;let j:=A 0 pE pa9;let k:=A 0 pZy j;let l:=B 0 pwx pwx;let m:=A 0 k l;let n:=A 0 pHe m;let o:=C 2 i n;let p:=D 0 pHf pHf;let q:=A 0 ped ped;let r:=D 0 q pHg;let s:=F 0 p r;let t:=A 0 pHh pHh;let u:=C 0 s t;A 0 o u
abbrev paAm:=let i:=C 0 pp4 pZr;let j:=A 1 i pwz;let k:=A 0 j pwy;let l:=A 1 pZq k;let m:=A 1 pqr pqr;let n:=A 0 pHb pZv;let o:=A 0 pGw pXQ;let p:=C 0 n o;let q:=A 1 m p;let r:=A 3 l q;let s:=D 0 pl8 pG0;let t:=C 0 pi6 pbm;let u:=B 0 s t;let v:=A 1 pxf u;let w:=C 1 pqz v;let x:=D 0 pqA pqA;let y:=O 0 pqA x;let z:=B 1 pFu pZw;let q18:=O 1 pGX z;let q19:=B 1 y q18;let q20:=A 1 w q19;let q21:=A 3 q20 paAl;A 6 r q21
abbrev pl9:=a 0 pYD pa5
abbrev pHi:=C 1 pv0 pl9
abbrev paL:=F 0 pFv pix
abbrev pqB:=E 0 pS paL
abbrev pHj:=A 0 piv p7
abbrev pHk:=A 1 ppt pcv
abbrev pHl:=A 1 pHk plK
abbrev pZz:=A 3 pHl pHl
abbrev paAn:=let i:=A 1 pim pim;let j:=A 2 pvw i;let k:=A 2 j pGL;let l:=C 1 pqB peC;let m:=A 1 pvX pHj;let n:=A 1 l m;let o:=A 2 pHi n;let p:=A 3 o pqa;let q:=A 6 k p;let r:=A 2 pwA pwA;let s:=A 4 pYd r;let t:=A 6 s pZz;A 12 q t
abbrev pHm:=A 0 pv4 ppK
abbrev pZA:=A 1 pHc pHm
abbrev pHn:=C 2 pZA pF6
abbrev pgJ:=A 1 pGt plE
abbrev pma:=A 1 pis pgJ
abbrev pZB:=let i:=C 1 pd9 peH;A 1 i pma
abbrev pi8:=D 0 pcb pD
abbrev pZC:=let i:=C 0 pi8 pw1;let j:=A 1 i pGF;A 2 pZB j
abbrev pHo:=A 2 pwC pwC
abbrev pZD:=C 4 pqd pHo
abbrev pHp:=A 0 pn pn
abbrev pZE:=let i:=C 0 pHp pk1;C 0 i pwd
abbrev pqC:=Z 2 0 0 (U (V (U pn))) (V ps)
abbrev pHq:=let i:=D 0 pqC peb;let j:=B 0 pFO pFO;let k:=A 0 j pFQ;let l:=C 0 i k;A 0 pZE l
abbrev pHr:=A 0 plw plw
abbrev pHs:=let i:=A 0 pYm pHr;A 1 plc i
abbrev paAo:=let i:=A 2 pGW pGW;let j:=A 2 pGY pGY;let k:=A 4 i j;let l:=C 2 pZc pwT;let m:=A 5 pGo l;let n:=C 4 pid pZd;let o:=A 1 pwf pZe;let p:=C 1 pZb o;let q:=A 1 n p;let r:=A 7 m q;let s:=A 15 k r;let t:=A 24 s paAk;let u:=A 4 pHn pZC;let v:=A 1 pX5 pHs;let w:=A 3 pHq v;let x:=A 3 pZD w;let y:=A 8 u x;let z:=A 15 paAn y;let q18:=A 38 paAm z;A 50 t q18
abbrev pqD:=A 1 pvr piE
abbrev pZF:=A 1 pef pqD
abbrev peN:=F 0 pFg pp1
abbrev pqE:=E 0 pdi peN
abbrev pZG:=C 1 pqE pp6
abbrev pxg:=A 1 pS pf4
abbrev pqF:=A 0 pxg pb6
abbrev pqG:=A 1 pl6 pqF
abbrev pHt:=A 1 piA pqG
abbrev pZH:=A 1 pZG pHt
abbrev pqH:=A 1 pf6 pae
abbrev pHu:=let i:=C 0 piq ppx;A 1 i pqH
abbrev pZI:=A 2 pZH pHu
abbrev pxh:=A 4 pZF pZI
abbrev pHv:=C 2 pF4 pwT
abbrev paf:=E 0 pbE pn
abbrev pmb:=B 1 pgI paf
abbrev pZJ:=a 0 pmb piD
abbrev pHw:=C 1 pxa pZJ
abbrev pZK:=A 1 pHw pwO
abbrev pZL:=A 2 pWN pZK
abbrev pZM:=A 4 pHv pZL
abbrev pZN:=let i:=A 7 pxh pxh;let j:=A 7 pZM pZM;A 14 i j
abbrev pHx:=A 1 pX3 pma
abbrev pZO:=let i:=E 0 pee pc5;C 0 i pdy
abbrev pxi:=A 0 pvQ pln
abbrev pZP:=let i:=A 0 pis pxi;A 0 pdu i
abbrev pHy:=A 0 pqH pZE
abbrev pZQ:=A 2 pwD pwC
abbrev pmc:=O 1 pA ppf
abbrev pxj:=H 1 ph3 pmc
abbrev pgK:=E 0 pxj pcf
abbrev pqI:=C 1 plk pgK
abbrev pHz:=A 1 pqI pw5
abbrev pHA:=A 1 pw6 plP
abbrev pZR:=A 2 pG6 pHA
abbrev pZS:=A 3 pHz pZR
abbrev pbR:=A 1 pk2 pex
abbrev pZT:=A 1 pk4 pbR
abbrev pZU:=A 1 pZT pgE
abbrev pZV:=A 1 plq pwm
abbrev pZW:=let i:=C 3 ppz pZQ;let j:=A 5 i pZS;let k:=A 1 pZV pvV;let l:=A 3 pZU k;let m:=A 6 pZD l;A 11 j m
abbrev pZX:=let i:=A 1 pHx pHx;let j:=A 2 pG2 i;let k:=A 0 pZO pFH;let l:=A 1 pF1 piE;let m:=A 2 k l;let n:=A 1 pZP pHy;let o:=A 2 m n;let p:=A 4 j o;A 21 p pZW
abbrev pxk:=A 1 paY pcb
abbrev pqJ:=E 0 ph9 pgD
abbrev pxl:=A 0 pxk pqJ
abbrev pdz:=A 0 piM piQ
abbrev pZY:=A 0 pW6 ppo
abbrev pZZ:=L 1 pc pfQ
abbrev pHB:=H 1 pZZ plQ
abbrev pxm:=B 0 ppj paa
abbrev pZ0:=E 0 pHB pxm
abbrev pHC:=H 2 pvK pqq
abbrev pZ1:=F 3 ppg pHC
abbrev pZ2:=C 3 pH pZ1
abbrev pZ3:=B 0 pXp plw
abbrev pHD:=A 0 pvz pZ3
abbrev pqK:=A 0 pvO ppY
abbrev pZ4:=A 0 pf6 pqK
abbrev pZ5:=let i:=C 0 pd9 pHD;A 0 i pZ4
abbrev pZ6:=D 1 paG piv
abbrev paAp:=let i:=A 1 pxl pem;let j:=A 1 pdz pZY;let k:=A 2 i j;let l:=C 2 pd9 pZ0;let m:=A 0 pZ2 pV;let n:=A 0 m pcj;let o:=A 3 pdd n;let p:=A 3 l o;let q:=A 0 p pZ5;let r:=A 5 k q;let s:=A 0 paG paG;let t:=A 2 s pW0;let u:=C 2 pZ6 t;let v:=A 0 u pvU;let w:=A 3 pWZ v;let x:=A 4 pXL w;A 8 r x
abbrev pqL:=D 0 pd8 pao
abbrev pZ7:=B 1 pqL pqL
abbrev pZ8:=A 2 pwB pZ7
abbrev pZ9:=A 1 piV pwz
abbrev p0a:=C 2 pZ9 pFa
abbrev peO:=C 0 pk0 pN
abbrev pdA:=F 0 pp1 pwq
abbrev pgL:=E 0 peO pdA
abbrev p0b:=let i:=H 1 pWW plQ;E 0 i pp5
abbrev p0c:=let i:=A 1 pgL p0b;A 1 i pw5
abbrev pHE:=B 1 pYO pik
abbrev p0d:=let i:=C 3 pet pZ8;let j:=A 5 i pYF;let k:=C 1 pif pHE;let l:=E 0 pda pc6;let m:=B 0 k l;let n:=A 2 m pHA;let o:=A 3 p0c n;let p:=A 5 p0a o;let q:=A 9 j p;A 19 paAp q
abbrev pHF:=A 1 pqp pgu
abbrev pHG:=A 0 pHF pZv
abbrev pdB:=Z 9 0 0 (U pk) pE
abbrev pxn:=B 0 pdB pev
abbrev pxo:=B 0 pew pew
abbrev pHH:=A 1 ph7 pl1
abbrev peP:=A 1 pcl pdm
abbrev pxp:=B 0 pep pwL
abbrev pqM:=D 0 paq p2
abbrev p0e:=B 1 pqM pqM
abbrev peQ:=Z 2 0 0 (U (V (U pG))) (V pcg)
abbrev pqN:=D 0 pal pal
abbrev p0f:=let i:=D 0 peQ peQ;B 0 i pqN
abbrev pHI:=D 1 pd8 pdm
abbrev p0g:=let i:=D 1 plh ph6;let j:=B 2 i pHI;A 4 p0f j
abbrev pqO:=A 1 pfY plW
abbrev pHJ:=D 0 ppQ pch
abbrev pHK:=A 1 pHJ pqm
abbrev pHL:=A 1 ppB piK
abbrev paAq:=let i:=A 1 peP ppt;let j:=A 2 pir i;let k:=A 2 pxp p0e;let l:=C 3 j k;let m:=C 1 pf7 pZJ;let n:=A 2 m pXJ;let o:=A 4 pqa n;let p:=A 7 l o;let q:=A 2 pv5 pv5;let r:=C 4 q p0g;let s:=A 1 pqO pwR;let t:=A 1 pHK pHL;let u:=A 3 s t;let v:=A 6 r u;A 14 p v
abbrev p0h:=let i:=A 1 piu piu;let j:=C 0 pqJ pdy;let k:=A 1 j pma;let l:=A 1 pvR k;let m:=A 3 i l;let n:=B 0 pxn pxo;let o:=A 0 pGr n;let p:=C 2 pHG o;let q:=A 1 pHH plr;let r:=A 0 q pHq;let s:=A 3 p r;let t:=A 6 m s;A 27 t paAq
abbrev paAr:=let i:=A 9 pYz pYz;let j:=A 3 pGx pGx;let k:=A 6 pWG j;let l:=A 13 i k;let m:=A 33 l paAe;let n:=A 32 paAg paAj;let o:=A 66 m n;let p:=A 97 o paAo;let q:=A 28 pZN pZN;let r:=A 29 pZX pZX;let s:=A 58 q r;let t:=A 36 p0d p0d;let u:=A 38 p0h p0h;let v:=A 76 t u;let w:=A 148 s v;A 262 p w
abbrev p0i:=A 1 pkZ pF1
abbrev p0j:=A 2 p0i pYf
abbrev pi9:=A 1 plA ppp
abbrev pqP:=C 0 paY pK
abbrev p0k:=A 0 pqP pfW
abbrev pHM:=E 0 pM pau
abbrev pHN:=C 1 pHM pbK
abbrev p0l:=C 0 pqB pch
abbrev pdC:=C 1 p7 pC
abbrev pqQ:=A 0 pdC pfW
abbrev pxq:=A 0 pvE peM
abbrev p0m:=A 0 pvI pZm
abbrev p0n:=A 0 ph7 pww
abbrev pja:=A 1 pqQ p0n
abbrev pHO:=C 2 pja p0m
abbrev p0o:=D 0 ped ped
abbrev paAs:=let i:=A 1 pet pG7;let j:=A 3 p0j i;let k:=A 2 pi9 pi9;let l:=A 0 pHN p0l;let m:=A 1 p0k l;let n:=A 1 pid m;let o:=A 3 k n;let p:=A 7 j o;let q:=A 1 pqQ pxq;let r:=A 2 q p0m;let s:=A 4 r pWC;let t:=B 0 p0o pey;let u:=A 0 pws t;let v:=C 2 ppD u;let w:=A 4 pHO v;let x:=A 8 s w;A 16 p x
abbrev pjb:=A 0 pb8 pe
abbrev pxr:=C 0 pjb pu
abbrev pjc:=A 0 pxr p7
abbrev peR:=A 1 pl4 pjc
abbrev p0p:=A 1 ph7 peR
abbrev pqR:=E 0 pbD pat
abbrev pHP:=C 1 pqR paq
abbrev p0q:=let i:=A 1 pHP pFW;A 2 pvM i
abbrev p0r:=A 2 p0q pZB
abbrev pmd:=A 0 p4 pD
abbrev pxs:=A 0 pc1 pc4
abbrev pqS:=B 0 ppj pdc
abbrev peS:=D 0 paZ paZ
abbrev p0s:=O 0 paZ peS
abbrev p0t:=B 2 pbx pqq
abbrev pqT:=E 0 p0t pd
abbrev pqU:=H 2 pfV pqT
abbrev p0u:=let i:=D 2 pdn pqU;B 2 p0s i
abbrev pHQ:=C 0 paB piD
abbrev p0v:=D 0 pHQ pHQ
abbrev pxt:=L 0 pU pU
abbrev p0w:=G 0 pxt pew
abbrev pHR:=let i:=A 1 p0w pXy;C 1 pZA i
abbrev p0x:=B 0 peu pam
abbrev peT:=C 0 p0x pa5
abbrev p0y:=let i:=A 1 pqu plr;let j:=C 1 pGU peT;let k:=A 1 j pHs;A 2 i k
abbrev paAt:=let i:=A 4 piu pFx;let j:=A 2 pHi p0p;let k:=A 2 j pWP;let l:=A 5 i k;let m:=A 2 ppD ppD;let n:=A 5 m p0r;let o:=A 9 l n;let p:=A 0 pmd pxs;let q:=A 1 p pde;let r:=A 2 q pFe;let s:=C 0 paB pqS;let t:=C 2 s p0u;let u:=A 1 pFK pFK;let v:=A 2 p0v u;let w:=C 2 t v;let x:=A 4 r w;let y:=A 4 pHR p0y;let z:=A 6 x y;A 13 o z
abbrev p0z:=A 2 ppS pXe
abbrev pxu:=A 3 p0z pW8
abbrev pgM:=C 1 pdg plO
abbrev pcy:=D 0 pij pab
abbrev peU:=B 0 pgM pcy
abbrev pqV:=A 1 plG peU
abbrev pcz:=D 0 pm pm
abbrev pHS:=B 0 pcz pcz
abbrev p0A:=let i:=A 0 pHS pgw;A 0 pqV i
abbrev pxv:=D 1 pk7 p3
abbrev pHT:=let i:=C 1 pd8 pel;B 2 pxv i
abbrev p0B:=C 2 pqn pYB
abbrev pxw:=B 1 pk8 peq
abbrev p0C:=let i:=A 0 peM pf6;A 0 pde i
abbrev p0D:=let i:=B 2 pGZ pGZ;let j:=A 4 pF8 i;C 4 p0C j
abbrev pqW:=A 0 pis pis
abbrev pxx:=B 0 pqL pGD
abbrev p0E:=A 1 pxx pxx
abbrev paAu:=let i:=A 3 pxu pZF;let j:=A 4 pv9 pHT;let k:=C 4 p0A j;let l:=A 4 k pWp;let m:=A 9 i l;let n:=A 0 pxw pv9;let o:=C 2 pFl n;let p:=A 3 p0B o;let q:=A 0 pqW pqW;let r:=C 2 q p0E;let s:=A 2 p0D r;let t:=A 7 p s;A 14 m t
abbrev p0F:=let i:=A 2 pwr pF2;A 2 i pef
abbrev pqX:=D 0 pcr pab
abbrev pcA:=D 0 pbd pbd
abbrev pqY:=B 0 pqX pcA
abbrev pxy:=A 1 plG pqY
abbrev pdD:=A 0 pau pat
abbrev pqZ:=B 0 pgv pdD
abbrev pHU:=A 0 plk plk
abbrev p0G:=A 1 pHU ppp
abbrev pHV:=C 2 p0G plm
abbrev pme:=L 0 pa1 pa1
abbrev p0H:=let i:=X 1 1 1 (V pW) pW;let j:=L 2 pa1 i;G 2 pme j
abbrev pxz:=D 0 py pj
abbrev pxA:=B 0 pxz pwH
abbrev pHW:=B 0 pqh pqh
abbrev p0I:=let i:=A 1 pHA pl7;A 3 pXI i
abbrev p0J:=let i:=A 2 pHx pZK;let j:=A 3 pHV i;let k:=A 0 pxA pHW;let l:=A 0 p0H k;let m:=C 2 pqd l;let n:=A 3 m p0I;A 6 j n
abbrev pHX:=A 1 pp8 pf0
abbrev pmf:=A 0 pac pK
abbrev pcB:=A 0 piq pmf
abbrev paM:=C 0 p0 py
abbrev p0K:=let i:=C 0 pv3 paM;let j:=A 0 pls i;let k:=A 1 pcB j;A 2 pHX k
abbrev pgN:=A 0 pck pqE
abbrev pxB:=A 0 p4 p4
abbrev pq0:=A 0 pwg pxB
abbrev p0L:=A 0 pFP pq0
abbrev p0M:=let i:=C 1 pS pbh;let j:=C 1 i plh;let k:=A 0 j ppr;let l:=A 2 pla k;let m:=A 0 pvD p0L;A 1 l m
lemma paAv:Aug 1 3 4 0 6 1 1:=matrix_leaf (by decide)
abbrev p0N:=B 0 pf7 pxa
abbrev pHY:=A 2 p0N pvW
abbrev pxC:=D 1 pcb pcb
abbrev pHZ:=B 2 pwL pxC
abbrev p0O:=A 0 pHZ p0f
abbrev pgO:=A 0 pc7 ph2
abbrev paAw:=let i:=A 4 pX8 p0K;let j:=A 1 pgN pZY;let k:=A 2 pit j;let l:=A 3 k p0M;let m:=A 7 i l;let n:=B 0 paAv pw;let o:=A 0 n p8;let p:=C 0 o pbj;let q:=A 0 pfY p;let r:=A 1 pir q;let s:=C 3 r pHY;let t:=C 2 pef p0O;let u:=A 4 s t;let v:=A 1 pgO pF3;let w:=A 2 v pFe;let x:=A 4 w pwU;let y:=A 8 u x;A 17 m y
abbrev pH0:=A 1 pwt plK
abbrev p0P:=let i:=A 2 pgn pgn;let j:=A 2 pH0 pH0;A 4 i j
abbrev p0Q:=A 8 p0P p0P
abbrev pH1:=A 0 pX pX
abbrev p0R:=B 0 pvG pH1
abbrev pxD:=C 0 pd8 ppC
abbrev pH2:=B 1 pw6 pxD
abbrev pH3:=A 0 paB paB
abbrev p0S:=let i:=A 0 pbw pc4;C 0 i pH3
abbrev p0T:=A 2 p0S pYh
abbrev p0U:=A 3 pwS p0T
abbrev pH4:=D 0 pqb paG
abbrev p0V:=let i:=C 0 pH4 pFI;A 0 i pGG
abbrev p0W:=C 2 p0V pF6
abbrev pxE:=B 0 pO pdo
abbrev pH5:=let i:=A 0 pxE pxE;let j:=A 0 pHF i;let k:=A 1 pGS pxx;C 2 j k
abbrev pag:=F 0 phZ phZ
abbrev pbn:=E 0 pga pag
abbrev pcC:=A 0 paW pag
abbrev pxF:=W 0 pbn pcC
abbrev pQ:=A 0 paz pau
abbrev pxG:=A 0 pa0 pQ
abbrev pxH:=C 0 pqi pxG
abbrev p0X:=A 0 pGr pGl
abbrev p0Y:=C 2 pqr p0X
abbrev paAx:=let i:=A 0 pih pih;let j:=A 1 i p0n;let k:=A 1 pqz j;let l:=A 2 p0W k;let m:=A 3 pH5 pH5;let n:=A 6 l m;let o:=B 0 pxF pxH;let p:=A 1 ppd o;let q:=C 1 pwn p;let r:=A 2 pHv q;let s:=A 3 p0Y p0Y;let t:=A 6 r s;A 11 n t
abbrev pq1:=A 1 paH paH
abbrev p0Z:=C 1 piq pgK
abbrev pq2:=A 1 ppG pdh
abbrev p00:=A 2 pq2 pq2
abbrev pmg:=A 1 pll pgJ
abbrev paAy:=let i:=A 2 pq1 pXS;let j:=A 4 pi9 i;let k:=A 1 ppZ pHj;let l:=A 2 ppM k;let m:=A 2 p0Z l;let n:=A 2 pqu pHH;let o:=A 3 m n;let p:=A 7 j o;let q:=T 4 pF8 pHT;let r:=C 4 pXc q;let s:=A 2 pmg pmg;let t:=A 4 p00 s;let u:=A 8 r t;A 15 p u
abbrev p01:=B 0 piR piR
abbrev p02:=C 1 pk7 pd8
abbrev p03:=B 2 p02 p02
abbrev p04:=A 4 p01 p03
abbrev p05:=A 0 p3 p2
abbrev pH6:=A 1 p05 pen
abbrev p06:=C 2 pqe pFY
abbrev peV:=D 0 p3 pal
abbrev pxI:=A 1 peV pGR
abbrev p07:=let i:=A 1 pxI pGF;A 3 pZU i
abbrev paAz:=let i:=A 2 p0R pH2;let j:=C 3 pit i;let k:=A 5 j p0U;let l:=B 1 pk8 pk8;let m:=A 0 l pHh;let n:=C 2 pGL m;let o:=A 2 pwV pZV;let p:=A 3 pWM o;let q:=A 5 n p;let r:=A 9 k q;let s:=A 19 p0Q r;let t:=A 35 paAw s;let u:=C 4 pqz p04;let v:=A 2 pwX pH6;let w:=A 3 pGC v;let x:=A 5 u w;let y:=A 6 p06 p07;let z:=A 10 x y;let q18:=A 20 paAy z;let q19:=A 48 paAx q18;A 70 t q19
abbrev pq3:=E 0 pa6 paJ
abbrev p08:=L 0 p9 pia
abbrev p09:=L 0 pcc pcc
abbrev paAA:=let i:=D 0 pdD pq3;let j:=A 0 pxE plT;let k:=A 0 i j;let l:=L 0 pps pfR;let m:=L 0 pfR pfR;let n:=G 0 l m;let o:=G 0 p08 p08;let p:=L 0 pia pia;let q:=G 0 p09 p;let r:=F 0 o q;let s:=L 0 pl3 pl3;let t:=B 0 s pFF;let u:=B 0 r t;let v:=A 0 n u;C 1 k v
abbrev p1a:=C 4 pi9 p04
abbrev p1b:=D 1 pL pW
lemma pH7:Aug 1 6 6 0 30 0 1:=matrix_leaf (by decide)
abbrev p1c:=X 30 0 0 (V pH7) pH7
abbrev p1d:=F 0 pH7 p1c
abbrev pgP:=B 0 pc0 paF
abbrev p1e:=L 0 pgP pgP
abbrev p1f:=G 0 p1e pp0
abbrev p1g:=D 0 plo pc1
abbrev pH8:=let i:=A 0 pgD pgD;H 0 p1g i
abbrev pq4:=D 0 peL pbc
abbrev pxJ:=B 1 pq4 pq4
abbrev p1h:=A 2 pH8 pxJ
abbrev p1i:=let i:=L 0 ppf pca;let j:=D 1 i p1b;let k:=F 0 p1c p1f;let l:=A 0 p1d k;let m:=C 0 j l;let n:=A 2 pp8 m;C 3 n p1h
abbrev paAB:=let i:=A 0 pvw pZg;let j:=A 0 ppe ppe;let k:=A 0 i j;let l:=A 1 k paAA;let m:=A 1 ppu pHm;let n:=A 2 pFN m;let o:=A 0 pFm plU;let p:=C 0 pHG o;let q:=A 1 n p;let r:=A 3 l q;let s:=A 6 p1a p1a;let t:=A 6 p1i p1i;let u:=A 12 s t;A 24 r u
abbrev pmh:=A 0 pGN pcj
abbrev p1j:=let i:=A 0 pli pmh;A 0 pFV i
abbrev pH9:=D 0 pbA pf1
lemma p1k:Aug 1 3 7 0 3 6 0:=matrix_leaf (by decide)
lemma paAC:Aug 1 4 4 1 9 0 0:=matrix_leaf (by decide)
abbrev peW:=F 0 paAC pa6
abbrev p1l:=E 1 pbH peW
abbrev p1m:=let i:=H 2 p1k p1l;B 2 pH9 i
abbrev p1n:=C 2 pet pZn
abbrev p1o:=A 4 p1n pZL
abbrev paAD:=let i:=C 2 pl5 p1m;let j:=A 1 pfY plJ;let k:=A 2 i j;let l:=A 4 p1j k;let m:=A 4 p0j l;let n:=A 1 pgL peH;let o:=A 1 pww peR;let p:=A 1 n o;let q:=A 2 p pxc;let r:=A 4 p0M q;let s:=A 7 m r;let t:=A 8 p1o p1o;A 16 s t
abbrev p1p:=A 1 pFw piu
abbrev pxK:=L 0 pan pan
abbrev pIa:=let i:=G 1 pk6 pk6;let j:=F 2 pG i;let k:=L 2 pan j;G 2 pxK k
abbrev pxL:=L 0 pB pU
abbrev pxM:=Z 7 0 0 pa1 (V pan)
abbrev p1q:=C 2 pX9 pp7
abbrev p1r:=let i:=A 0 pvs p0L;C 2 i pYt
abbrev paAE:=let i:=A 3 p1p p1p;let j:=B 0 pxL pxM;let k:=B 0 plL plL;let l:=B 0 j k;let m:=A 0 pIa l;let n:=C 2 pHG m;let o:=A 3 pGj n;let p:=A 7 i o;let q:=A 3 p1q pHn;let r:=C 4 pqr pXl;let s:=A 2 r p1r;let t:=A 7 q s;A 13 p t
abbrev pjd:=L 0 py pa1
abbrev p1s:=A 2 pFk pwv
abbrev p1t:=C 4 pqe pYU
abbrev p1u:=A 1 pw6 pi2
abbrev paAF:=let i:=B 0 pev pjd;let j:=B 0 pgi pgi;let k:=B 0 i j;let l:=A 0 p0H k;let m:=C 2 p0A l;let n:=A 1 ppr pl1;let o:=A 1 pqH n;let p:=A 2 pwK o;let q:=A 4 m p;let r:=A 7 pxh q;let s:=A 1 pkY pwm;let t:=A 2 pGp s;let u:=A 3 p1s t;let v:=A 6 pYc u;let w:=A 2 pHK p1u;let x:=A 4 pwK w;let y:=A 6 p1t x;let z:=A 12 v y;A 23 r z
abbrev p1v:=B 0 pFZ ppB
abbrev pIb:=S 0 pGf pWB
abbrev p1w:=A 2 pG7 pIb
abbrev paAG:=let i:=A 2 pef pef;let j:=A 1 pja pwn;let k:=A 3 i j;let l:=A 3 p0W pYa;let m:=A 6 k l;let n:=D 0 pco pYb;let o:=B 0 n piR;let p:=A 1 o p1v;let q:=C 2 pF4 p;let r:=A 3 p0B q;let s:=A 3 p1w p1w;let t:=A 6 r s;A 13 m t
abbrev pIc:=A 1 pi9 pqz
lemma p1x:Aug 1 3 3 0 4 0 2:=matrix_leaf (by decide)
abbrev pxN:=E 0 p1x pn
abbrev p1y:=let i:=A 1 pGn pZe;C 1 piu i
abbrev p1z:=A 5 p1y pZS
abbrev p1A:=let i:=A 1 pxx p1v;C 2 pYj i
abbrev p1B:=A 2 pFr pxJ
abbrev p1C:=C 4 pv6 pHo
abbrev p1D:=A 1 piB piB
abbrev pxO:=A 0 pi4 pi4
abbrev pId:=A 0 ppu pqW
abbrev pxP:=A 1 ppl plp
abbrev paAH:=let i:=A 1 pqD pqD;let j:=C 2 pvo p1D;let k:=B 0 peS peS;let l:=A 0 pYN k;let m:=A 0 j l;let n:=A 0 p0o pxO;let o:=A 0 pGk n;let p:=A 1 m o;let q:=A 3 i p;let r:=A 1 pId pId;let s:=A 1 pxP pma;let t:=A 0 pdd pmh;let u:=A 0 pG3 t;let v:=A 0 s u;let w:=A 3 r v;A 5 q w
abbrev pxQ:=B 0 pl0 pl0
abbrev pIe:=A 0 pHZ pxQ
abbrev pdE:=A 0 pgH pek
abbrev p1E:=C 0 plg pdE
abbrev pIf:=A 1 pin pin
abbrev paAI:=let i:=A 2 pIc pG2;let j:=A 3 p1A p1A;let k:=A 6 i j;let l:=C 3 pYy pZQ;let m:=C 3 pef p1B;let n:=A 5 l m;let o:=A 4 p1C p06;let p:=A 11 n o;let q:=A 22 k p;let r:=C 2 piu pIe;let s:=A 1 p1E plK;let t:=A 2 s pY6;let u:=A 3 r t;let v:=C 2 pYS pFY;let w:=A 0 pey pxO;let x:=A 0 pl7 w;let y:=A 1 pIf x;let z:=A 3 v y;let q18:=A 7 u z;let q19:=A 13 paAH q18;A 23 q q19
abbrev paAJ:=let i:=A 31 paAB paAD;let j:=A 37 paAE paAF;let k:=A 63 i j;let l:=A 0 pxN pm;let m:=C 0 l pao;let n:=A 1 m pbR;let o:=A 1 pqu n;let p:=A 2 o pHu;let q:=A 4 pIc p;let r:=A 7 q pxh;let s:=A 7 p1z p1z;let t:=A 14 r s;let u:=A 28 paAG t;let v:=A 56 u paAI;A 110 k v
abbrev paAK:=let i:=A 32 paAs paAt;let j:=A 5 p0F p0r;let k:=A 0 pqZ pqZ;let l:=A 0 pxy k;let m:=A 2 pXd ph1;let n:=C 4 l m;let o:=A 6 n pZz;let p:=A 11 j o;let q:=A 12 p p0J;let r:=A 33 paAu q;let s:=A 65 i r;let t:=A 137 s paAz;A 233 t paAJ
abbrev peX:=D 0 pco pT
abbrev pq5:=C 0 pX pQ
abbrev pmi:=B 0 peX pq5
abbrev p1F:=B 1 plZ plZ
abbrev pmj:=A 2 pmi p1F
abbrev pIg:=D 0 pc4 pD
abbrev p1G:=B 0 peX pIg
abbrev pmk:=D 0 ph6 pbB
abbrev p1H:=B 1 pmk pmk
abbrev pIh:=A 2 p1G p1H
abbrev pIi:=C 0 pel pbJ
abbrev pIj:=let i:=B 1 pkY pIi;A 2 pxp i
abbrev p1I:=A 2 p0R pZ7
abbrev p6:=A 0 paz pat
abbrev pxR:=D 0 pX p6
abbrev pgQ:=B 0 pi8 pxR
abbrev peY:=D 0 pbK pal
abbrev pml:=B 1 peY peY
abbrev pmm:=A 2 pgQ pml
abbrev p1J:=L 1 pc pb8
abbrev pxS:=let i:=C 0 p1J peO;B 0 i pwg
abbrev pIk:=C 1 pwg pxS
abbrev p1K:=A 1 plq pIk
abbrev p1L:=let i:=C 3 pgn pmm;let j:=A 1 pp9 pFW;let k:=A 2 pYW j;let l:=A 2 pwi p1K;let m:=A 3 k l;A 6 i m
abbrev paAL:=let i:=A 2 pXi pgn;let j:=A 4 i p0K;let k:=A 2 pja pja;let l:=A 4 p0F k;let m:=A 9 j l;let n:=C 3 pja pmj;let o:=C 3 ppD pIh;let p:=A 5 n o;let q:=C 3 pHX pIj;let r:=A 4 q p1n;let s:=A 9 p r;let t:=A 19 m s;let u:=C 3 pwo p1I;let v:=A 2 plR pqO;let w:=A 3 v pZR;let x:=A 6 u w;let y:=A 11 x p1L;let z:=A 23 p0Q y;A 39 t z
abbrev pgR:=B 0 piy pcz
abbrev p1M:=A 1 pgR pgR
abbrev pmn:=B 1 pq4 pqM
abbrev p1N:=let i:=A 1 p1M ppO;let j:=A 2 ph1 pmn;C 4 i j
abbrev pz:=A 1 p9 pfT
abbrev pbS:=D 0 pz pP
abbrev pje:=D 0 pJ pJ
abbrev pjf:=B 0 pbS pje
abbrev pmo:=A 2 pjf p1F
abbrev p1O:=T 4 pWE pHT
abbrev p1P:=let i:=A 1 pem pem;C 4 i p1O
abbrev pIl:=D 0 paG p4
abbrev pgS:=A 0 peD pv
abbrev p1Q:=A 0 pV pgS
abbrev pxT:=A 0 ph ph
abbrev pq6:=D 0 pf4 ph
abbrev p1R:=B 0 pq6 pcu
abbrev p1S:=A 2 pH2 pH2
abbrev pIm:=A 0 pap pap
abbrev paAM:=let i:=A 1 ppi pcb;let j:=A 1 p1Q i;let k:=C 1 pIl j;let l:=A 1 k plK;let m:=A 0 paD pZ3;let n:=C 0 piR m;let o:=D 0 pgg pxT;let p:=A 1 p1R p1R;let q:=C 2 o p;let r:=A 2 n q;let s:=A 2 l r;let t:=A 4 p0a s;let u:=C 4 p0C p1S;let v:=A 1 pIm pgC;let w:=A 1 pF0 v;let x:=A 2 pZP w;let y:=A 3 u x;A 8 t y
abbrev paAN:=let i:=A 6 pxu pxu;let j:=A 7 p1N p1N;let k:=A 14 i j;let l:=B 0 pFq pwL;let m:=B 2 pxv pxv;let n:=A 4 l m;let o:=C 4 pFw n;let p:=C 3 pet pmo;let q:=A 5 o p;let r:=A 6 p1P p1P;let s:=A 12 q r;let t:=A 23 k s;let u:=A 4 pIc pZf;let v:=A 1 plr plr;let w:=A 2 v pIf;let x:=A 4 pYZ w;let y:=A 8 u x;let z:=A 16 y paAM;A 31 t z
abbrev p1T:=let i:=C 2 pqz pXO;A 3 pYH i
abbrev p1U:=A 7 p1T p1T
abbrev pmp:=C 1 piQ pgb
abbrev p1V:=A 1 pmp pHt
abbrev pIn:=let i:=A 2 pet pIb;let j:=A 2 p1V pZl;A 4 i j
abbrev p1W:=let i:=C 0 pk7 pao;let j:=A 1 i pen;A 2 pHw j
abbrev p1X:=A 3 pZH p1W
abbrev pgT:=E 0 pxj pa5
abbrev pIo:=C 1 pfW pgT
abbrev pmq:=A 1 pvu pbR
abbrev pdF:=C 0 pY1 pa5
abbrev p1Y:=let i:=C 0 pc4 pX;C 1 i pdF
abbrev p1Z:=A 1 p1Y pF0
abbrev p10:=let i:=A 1 pIo pmq;let j:=A 2 i p1Z;A 4 pHV j
abbrev pIp:=E 0 per pan
abbrev pxU:=let i:=O 0 pcp pak;G 0 pXn i
abbrev p11:=let i:=O 0 pbN pia;G 0 pFG i
abbrev pIq:=F 0 pxU p11
abbrev paAO:=let i:=D 0 pIp pIp;let j:=A 0 pIq pIq;let k:=A 0 i j;let l:=S 1 pay pay;let m:=A 2 pI pGK;let n:=D 2 l m;let o:=B 4 pxv n;let p:=T 6 pwB o;let q:=C 7 k p;let r:=A 0 pxs pxs;let s:=A 0 r pGX;let t:=B 0 pGE pGE;let u:=B 0 pgd pgd;let v:=A 0 t u;let w:=C 0 s v;A 0 q w
abbrev p12:=D 0 pvA pvA
abbrev pgU:=F 0 pf2 pfR
abbrev p13:=D 0 pk pgU
abbrev p14:=B 0 pxM p13
abbrev pxV:=D 0 pE pE
abbrev p15:=let i:=B 0 pxV pxV;A 0 p14 i
abbrev p16:=A 1 pHU ppn
abbrev p17:=C 0 pao p2
abbrev paAP:=let i:=C 4 pId pHo;let j:=D 0 pFu pHf;let k:=D 0 pHg p12;let l:=F 0 j k;let m:=A 0 pIa p15;let n:=C 2 l m;let o:=A 2 i n;let p:=A 7 paAO o;let q:=C 2 pi9 pIb;let r:=B 0 p17 p17;let s:=S 0 pvI r;let t:=C 2 p16 s;let u:=A 3 q t;let v:=A 2 pmn pmn;let w:=C 4 pv8 v;let x:=A 2 w p1r;let y:=A 7 u x;A 14 p y
abbrev p18:=A 1 p1E pdu
abbrev p19:=A 0 pma pwl
abbrev p2a:=A 1 pey pIk
abbrev p2b:=A 1 pIm plF
abbrev paAQ:=let i:=A 14 p1U p1U;let j:=A 5 pHR p1X;let k:=A 7 pIn j;let l:=A 7 p10 p10;let m:=A 14 k l;let n:=A 29 i m;let o:=A 0 pHc pqW;let p:=C 2 o plm;let q:=A 1 pwV pvV;let r:=A 2 p18 q;let s:=A 3 p r;let t:=A 1 p2a p2b;let u:=A 2 p19 t;let v:=A 3 pGT u;let w:=A 6 s v;let x:=A 21 w pZW;let y:=A 32 paAP x;A 60 n y
abbrev p2c:=A 2 pwp pWo
abbrev pIr:=A 0 pdd pdd
abbrev pq7:=let i:=C 0 pZ6 ppx;A 0 i pIr
abbrev pIs:=A 1 pZO pWV
abbrev p2d:=A 4 pX2 pwU
abbrev pIt:=E 0 pwP piW
abbrev p2e:=let i:=C 1 pGU pYL;A 1 i pGQ
abbrev pjg:=A 1 p7 pco
abbrev pq8:=A 0 paa peB
abbrev p2f:=C 0 pjg pq8
abbrev p2g:=A 1 p2f pgE
abbrev p2h:=let i:=D 0 pYK pIt;let j:=C 2 i p2e;let k:=A 1 p2g p18;A 3 j k
abbrev pq9:=A 0 paa pek
abbrev pxW:=H 1 pee pcr
abbrev pjh:=C 0 pxW plV
abbrev pxX:=C 1 piR pjh
abbrev p2i:=A 0 pio pvp
abbrev p2j:=let i:=C 0 pgf pq9;let j:=A 1 i pgE;let k:=A 1 pey p2i;let l:=A 1 pxX k;let m:=A 2 j l;A 3 pHv m
abbrev paAR:=let i:=A 1 p2c pq7;let j:=A 2 i pZq;let k:=C 0 pWR pdy;let l:=A 0 plv plv;let m:=A 0 k l;let n:=A 1 pHX m;let o:=A 1 pIs pIs;let p:=A 2 n o;let q:=A 5 j p;let r:=A 6 p2d p2d;let s:=A 12 q r;let t:=A 6 p2h p2h;let u:=A 6 p2j p2j;let v:=A 12 t u;A 24 s v
abbrev peZ:=E 0 pa6 pU
abbrev pIu:=D 0 peZ peZ
abbrev pmr:=A 0 pat per
abbrev p2k:=D 0 pmr pmr
abbrev pIv:=E 0 p7 paD
abbrev pxY:=A 0 peB paB
abbrev pIw:=A 0 peQ peQ
abbrev pji:=D 0 pR pM
abbrev p2l:=F 0 pXv pXu
abbrev pjj:=C 0 pay pcg
abbrev pxZ:=D 0 pjj ply
abbrev pgV:=C 0 pa4 pk
abbrev pIx:=D 0 pi6 pgV
abbrev paAS:=let i:=D 0 pwZ pdo;let j:=B 0 i p2k;let k:=C 0 pIu j;let l:=C 0 pIv pxY;let m:=C 0 ppH pji;let n:=E 0 m p2l;let o:=A 0 pIw n;let p:=A 0 l o;let q:=C 0 k p;let r:=B 0 pxZ pIx;let s:=A 1 pwf r;let t:=C 1 pq7 s;A 2 q t
abbrev px0:=D 0 pj pE
abbrev p2m:=D 0 pan pan
abbrev px1:=let i:=B 0 px0 px0;let j:=B 0 p2m pxV;let k:=A 0 i j;let l:=A 0 pIa k;C 2 pvt l
abbrev pIy:=L 0 pi pca
abbrev pdG:=E 0 pN pa4
abbrev pe0:=H 0 pIy pdG
abbrev pIz:=D 0 pee pic
abbrev pgW:=C 0 pvx pD
abbrev pra:=let i:=B 1 pIz pgW;A 1 pe0 i
abbrev p2n:=A 2 ppG pwu
abbrev p2o:=A 0 paf pgS
abbrev p2p:=A 1 p2o pwh
abbrev paAT:=let i:=C 1 pqg pbw;let j:=C 0 i pea;let k:=A 2 j pZT;let l:=A 3 k pqa;let m:=A 7 pxu l;let n:=A 1 p1M pra;let o:=A 4 pxQ pYT;let p:=C 4 n o;let q:=A 2 p0l p2p;let r:=A 2 p2n q;let s:=A 2 r pIf;let t:=A 7 p s;A 14 m t
abbrev paAU:=let i:=A 0 pwy pwy;let j:=A 1 pq7 pq7;let k:=A 2 i j;let l:=A 1 pGH pGH;let m:=A 2 k l;let n:=A 0 plU plU;let o:=C 0 pFN n;let p:=A 0 px1 o;let q:=A 3 paAS p;let r:=A 5 m q;let s:=A 3 p1j p0T;let t:=A 3 pGo s;let u:=A 3 px1 p0I;let v:=A 6 t u;let w:=A 12 paAT v;A 39 r w
abbrev p2q:=A 3 pld pHn
abbrev p2r:=A 4 pFs pFs
abbrev p2s:=A 4 pld pZC
abbrev pgX:=C 0 peI pqs
abbrev pIA:=A 1 pee pqb
abbrev p2t:=let i:=E 0 pIA piD;C 1 piR i
abbrev paAV:=let i:=A 7 p2q p2q;let j:=C 3 plB pHY;let k:=A 2 j pHR;let l:=A 7 p2r k;let m:=A 15 i l;let n:=A 8 p2s p2s;let o:=C 1 pIv pgX;let p:=A 1 o pwO;let q:=A 2 pvR p;let r:=A 4 pGa q;let s:=C 2 pqD p0O;let t:=A 1 p2t p2a;let u:=A 2 p0c t;let v:=A 4 s u;let w:=A 7 r v;let x:=A 15 n w;A 31 m x
abbrev p2u:=C 2 pqD pYG
abbrev p2v:=A 1 pgE pgE
abbrev pIB:=A 0 pi7 pi7
abbrev paAW:=let i:=A 4 pHO p0y;let j:=C 4 pqd pXk;let k:=A 0 ppo pq0;let l:=A 0 pcw k;let m:=A 1 pHL pHL;let n:=A 2 l m;let o:=A 3 j n;let p:=A 8 i o;let q:=A 4 pZo pW2;let r:=A 0 pbB pbB;let s:=A 0 r pIB;let t:=A 0 pHs s;let u:=A 1 p2v t;let v:=A 3 p0D u;let w:=A 8 q v;A 15 p w
abbrev paAX:=let i:=A 48 paAR paAU;let j:=A 0 pHm pqW;let k:=A 0 pHe p15;let l:=C 2 j k;let m:=A 3 pYe l;let n:=A 9 p2r m;let o:=A 3 p2u p2u;let p:=A 3 px1 px1;let q:=A 6 o p;let r:=A 12 n q;let s:=A 31 r paAW;let t:=A 60 paAV s;A 120 i t
abbrev p2w:=let i:=A 2 p0z pit;A 2 i pGY
abbrev p2x:=A 1 pcs pcs
abbrev p2y:=A 2 pwn pFd
abbrev pms:=C 1 pqP pgT
abbrev pav:=A 0 pau pau
abbrev pmt:=A 0 pbL pav
abbrev pIC:=A 1 pmt pbR
abbrev pcD:=C 0 p5 pam
abbrev pjk:=T 1 pak pbh
abbrev pdH:=C 1 pdv pjk
abbrev pbo:=A 1 pcD pdH
abbrev pe1:=A 1 plv pbo
abbrev px2:=A 0 pdn pdn
abbrev pID:=A 0 pcs px2
abbrev paAY:=let i:=A 1 pms pYV;let j:=A 2 i p2g;let k:=A 4 pXM j;let l:=A 1 p0i pYg;let m:=A 1 pms pIC;let n:=A 1 p2f pe1;let o:=A 2 m n;let p:=A 4 l o;let q:=A 7 k p;let r:=A 1 pIw pID;let s:=A 1 pwi r;let t:=A 2 pxc s;let u:=A 4 pWF t;let v:=A 7 pIn u;A 15 q v
abbrev p2z:=let i:=A 1 pp9 pp9;A 2 pkZ i
abbrev p2A:=A 4 pvB pFD
abbrev p2B:=let i:=D 0 ppQ ped;B 0 i ppU
abbrev paAZ:=let i:=A 3 pq7 p2z;let j:=A 0 pHP plz;let k:=A 1 pdl j;let l:=A 2 pet k;let m:=A 4 i l;let n:=A 0 pgw pgw;let o:=A 0 pxy n;let p:=C 4 o p2A;let q:=A 2 pwc pwc;let r:=A 4 p q;let s:=A 9 m r;let t:=C 3 pZc pHY;let u:=C 3 pja p1I;let v:=A 5 t u;let w:=B 2 pw2 pw2;let x:=A 4 pxQ w;let y:=C 4 pYY x;let z:=A 1 pde pYC;let q18:=A 1 p2B p2B;let q19:=C 2 z q18;let q20:=A 4 y q19;let q21:=A 11 v q20;A 22 s q21
lemma paA0:Aug 1 2 6 0 2 5 0:=matrix_leaf (by decide)
abbrev px3:=L 0 paX paX
abbrev prb:=H 0 paA0 px3
abbrev p2C:=let i:=D 0 pqB pgz;let j:=E 0 pk6 pix;let k:=D 0 j pwQ;let l:=D 0 prb prb;let m:=F 0 k l;let n:=B 1 i m;A 1 pvr n
abbrev p2D:=let i:=C 0 pp4 pXW;A 1 i plK
abbrev pIE:=A 1 px2 pxS
abbrev p2E:=let i:=B 0 p13 px0;let j:=B 0 pxV pwx;A 0 i j
abbrev p2F:=let i:=A 0 pIr pIr;let j:=A 0 pHe p2E;C 2 i j
abbrev paA1:=let i:=A 1 p2C p2C;let j:=A 1 p2D p2D;let k:=A 2 i j;let l:=A 1 pv8 pv8;let m:=A 1 pwv pin;let n:=A 0 m pHq;let o:=A 3 l n;let p:=A 5 k o;let q:=A 0 plz plz;let r:=A 0 pHU q;let s:=C 2 r pwT;let t:=C 1 pHQ pIE;let u:=A 1 pIE pIE;let v:=A 2 p0v u;let w:=C 2 t v;let x:=A 3 s w;let y:=A 2 pXD p1K;let z:=A 2 pYu y;let q18:=A 3 p2F z;let q19:=A 5 x q18;A 10 p q19
abbrev pIF:=let i:=A 7 p2w p2w;let j:=A 2 pHg p2x;let k:=A 2 p0S j;let l:=C 3 p0V k;let m:=A 3 l pHV;let n:=A 3 p2y p2y;let o:=A 6 m n;let p:=A 13 i o;let q:=A 29 p paAY;let r:=A 19 paAZ paA1;A 58 q r
abbrev prc:=C 0 peO pbk
abbrev p2G:=B 0 plH prc
abbrev pIG:=let i:=E 0 pmb piD;C 1 ppJ i
abbrev p2H:=D 0 pch pch
abbrev px4:=A 0 pwh pxB
abbrev px5:=D 0 pbB pba
abbrev pIH:=let i:=B 0 px5 px5;A 0 pHZ i
abbrev paA2:=let i:=A 2 pid pZ9;let j:=A 4 i pZI;let k:=A 1 pqn pFS;let l:=A 1 pIA piB;let m:=C 2 pwb l;let n:=A 0 plI p2G;let o:=A 0 m n;let p:=A 1 p2H px4;let q:=A 1 pIG p;let r:=A 2 o q;let s:=A 4 k r;let t:=A 7 j s;let u:=C 2 pit pp7;let v:=A 3 pH0 pX6;let w:=A 5 u v;let x:=C 2 pqn pIH;let y:=A 1 pXX pin;let z:=A 1 pHw pYw;let q18:=A 2 y z;let q19:=A 4 x q18;let q20:=A 8 w q19;A 17 t q20
abbrev pjl:=D 0 pam pam
abbrev paA3:=let i:=A 0 pvJ pvJ;let j:=A 0 pxe pxe;let k:=C 0 i j;let l:=A 0 pgw p2G;let m:=A 0 k l;let n:=O 0 pc4 piC;let o:=E 2 piB p1D;let p:=H 3 n o;let q:=L 0 pc3 pdn;let r:=G 0 q p0s;let s:=L 0 ph pam;let t:=D 0 pgG pjl;let u:=G 0 s t;let v:=F 0 r u;let w:=A 0 p v;C 3 m w
abbrev pII:=C 0 pl8 pcC
abbrev p2I:=let i:=D 0 pi6 pi6;let j:=B 0 pII i;let k:=A 1 pxf j;C 1 pFl k
abbrev pe2:=B 0 pdv pac
abbrev pjm:=A 0 pgH pe2
abbrev px6:=A 0 pln pln
abbrev p2J:=A 1 pv7 pv7
abbrev pe3:=A 1 pa7 p1
abbrev px7:=C 1 pe3 pgK
abbrev pdI:=O 0 pL phZ
abbrev px8:=B 1 pdI pbK
abbrev pIJ:=A 1 px8 ppN
abbrev pgY:=L 0 pn pn
abbrev pmu:=G 0 pbM pgY
abbrev prd:=Z 5 0 0 pd (U pd)
abbrev pmv:=G 0 peF prd
abbrev p2K:=X 6 0 0 (V pmu) pmv
abbrev p2L:=C 0 pFy p2K
abbrev p2M:=let i:=A 1 paf paf;A 0 i pln
abbrev p2N:=A 2 peP p2M
abbrev pIK:=A 1 pdu pdu
abbrev paA4:=let i:=A 2 p2J pXh;let j:=A 4 pi9 i;let k:=A 1 pls pGB;let l:=A 2 px7 k;let m:=A 2 pwt pHk;let n:=A 3 l m;let o:=A 7 j n;let p:=A 1 pIJ p2L;let q:=A 4 p p1O;let r:=A 2 p2N pqO;let s:=A 2 r pIK;let t:=A 7 q s;A 14 o t
abbrev p2O:=A 0 ph8 ph8
abbrev pmw:=A 0 pdc paB
abbrev p2P:=A 1 p2t p2b
abbrev p2Q:=A 0 pIm px6
abbrev paA5:=let i:=C 0 ple pmw;let j:=A 0 i pG3;let k:=A 1 p1V j;let l:=A 3 pGW k;let m:=A 0 pvU pvU;let n:=A 0 pHl m;let o:=A 3 pH5 n;let p:=A 6 l o;let q:=A 1 pFV pmq;let r:=A 2 q p2P;let s:=A 3 p2I r;let t:=A 1 pcw plr;let u:=A 0 pl7 p2Q;let v:=A 1 t u;let w:=A 3 pGT v;let x:=A 6 s w;A 11 p x
abbrev pIL:=let i:=A 11 pGd pGd;let j:=A 3 pXz paA3;let k:=C 0 pd9 pjm;let l:=A 1 k pin;let m:=A 0 p12 px6;let n:=A 0 pGk m;let o:=A 1 l n;let p:=A 2 p2I o;let q:=A 4 j p;let r:=A 9 i q;let s:=A 31 paA2 r;let t:=A 0 pFb pvs;let u:=C 4 t p1S;let v:=A 0 pgd p2O;let w:=A 0 pvV v;let x:=A 1 pIK w;let y:=A 3 u x;let z:=A 8 pIn y;let q18:=A 16 paA4 z;let q19:=A 22 q18 paA5;A 65 s q19
abbrev p2R:=A 4 pld pld
abbrev p2S:=A 8 p2R p2R
abbrev p2T:=A 0 pxw pvB
abbrev p2U:=A 0 plb pxQ
abbrev px9:=E 0 pmb pdq
abbrev p2V:=C 1 pje px9
abbrev paA6:=let i:=C 2 pgn p2T;let j:=A 2 pwX pxI;let k:=A 3 pwS j;let l:=A 5 i k;let m:=C 2 plB p2U;let n:=A 1 pWD piK;let o:=A 1 p2V n;let p:=A 2 pHz o;let q:=A 4 m p;let r:=A 8 l q;let s:=A 5 pGa p0U;let t:=A 2 pHz p2P;let u:=A 4 pwU t;let v:=A 8 s u;A 17 r v
abbrev pmx:=B 1 pmk plZ
abbrev p2W:=X 2 0 2 pa2 (V pwj)
abbrev pIM:=B 0 pGs pGs
abbrev p2X:=D 0 pB pB
abbrev p2Y:=B 0 pwI p2X
abbrev paA7:=let i:=A 3 pld p1q;let j:=A 0 pli pdd;let k:=A 0 pvY j;let l:=A 2 pmx pmx;let m:=C 4 k l;let n:=A 0 pFX pFX;let o:=L 2 pE p2W;let p:=G 2 pew o;let q:=A 0 pIM p2Y;let r:=A 0 p q;let s:=C 2 n r;let t:=A 2 m s;A 7 i t
abbrev p2Z:=let i:=A 1 pHP pp9;A 2 pgO i
abbrev pIN:=A 1 pim pqG
abbrev paA8:=let i:=T 4 p01 p03;let j:=C 4 p2Z i;let k:=A 2 pqI pIN;let l:=E 0 pIA pdq;let m:=C 1 peX l;let n:=A 2 m pH6;let o:=A 4 k n;let p:=A 7 j o;let q:=A 1 pf0 pF9;let r:=C 4 q p0g;let s:=A 2 pqO pqO;let t:=A 1 pex pex;let u:=A 2 plq t;let v:=A 2 u pxI;let w:=A 5 s v;let x:=A 9 r w;A 15 p x
abbrev pre:=C 1 plD pjh
abbrev pIO:=A 0 pwW pql
abbrev p20:=let i:=a 0 pmb pdq;let j:=C 1 pi8 i;let k:=A 1 ppP piK;A 2 j k
abbrev p21:=A 1 pxf pYq
abbrev pIP:=A 0 pqv piC
abbrev paA9:=let i:=A 2 pir pv5;let j:=C 4 i pZd;let k:=A 2 pIo pmg;let l:=A 1 peV pIO;let m:=A 2 pre l;let n:=A 4 k m;let o:=A 7 j n;let p:=C 3 p2Z pZ8;let q:=A 4 p1s p20;let r:=A 7 p q;let s:=A 13 o r;let t:=A 1 p16 p21;let u:=C 0 pxs pIP;let v:=A 0 u pZ4;let w:=A 2 pIG p1u;let x:=A 3 v w;let y:=A 3 t x;let z:=C 1 p0G p21;let q18:=A 2 pIG pHK;let q19:=A 3 pZ5 q18;let q20:=A 3 z q19;let q21:=A 5 y q20;A 10 s q21
abbrev p22:=A 5 pHO p1X
abbrev p23:=let i:=A 2 pja pFd;let j:=A 3 pHu p1W;A 5 i j
abbrev pya:=W 0 paf paG
abbrev paBa:=let i:=A 2 pH8 p1H;let j:=C 3 p2z i;let k:=A 4 p0q p20;let l:=A 7 j k;let m:=A 1 pya pio;let n:=A 2 ph7 m;let o:=A 1 pFB ppL;let p:=A 2 n o;let q:=A 2 pxI pH6;let r:=A 4 p q;let s:=A 9 p1t r;let t:=A 15 l s;let u:=A 1 pWY pcw;let v:=A 2 u p1Z;let w:=A 3 p1y v;let x:=C 2 pvt p0X;let y:=A 0 pWK pi4;let z:=A 0 ppM y;let q18:=A 0 pdu z;let q19:=A 1 pl7 pl7;let q20:=A 2 q18 q19;let q21:=A 3 x q20;let q22:=A 6 w q21;A 11 t q22
abbrev p24:=A 0 pei ppY
abbrev paBb:=let i:=A 9 p22 p22;let j:=A 9 p23 p23;let k:=A 18 i j;let l:=A 36 paA9 k;let m:=A 4 pGx pY7;let n:=C 2 pqe p0E;let o:=A 0 ppB p24;let p:=A 0 pwO o;let q:=A 1 p2v p;let r:=A 3 n q;let s:=A 7 m r;let t:=A 6 p1C p07;let u:=A 13 p1L t;let v:=A 24 s u;let w:=A 38 paBa v;A 77 l w
abbrev paBc:=let i:=A 16 p2S p2S;let j:=A 34 i paA6;let k:=C 2 pid pX1;let l:=C 2 pIs pp7;let m:=A 3 k l;let n:=A 2 pXm p2F;let o:=A 7 m n;let p:=A 14 o paA7;let q:=A 12 paA8 p0J;let r:=A 41 p q;let s:=A 69 j r;let t:=A 135 pIF s;let u:=A 150 pIL paBb;A 278 t u
lemma paBd:Aug 45 133 175 2984 0 0 0:=let i:=A 250 pYx pYx;let j:=L 489 i paAr;let k:=A 80 paAL paAN;let l:=A 117 k paAQ;let m:=A 214 l paAX;let n:=D 487 paAK m;let o:=A 114 pIF pIF;let p:=A 128 pIL pIL;let q:=A 256 o p;let r:=D 527 q paBc;let s:=D 1011 n r;D 1995 j s
lemma paBe:M 2 1 2 0 0 1 0 1 0 0 0:=Q (by decide)
lemma paBf:M 2 1 2 0 0 1 0 1 0 1 0:=Q (by decide)
abbrev p25:=J 0 paBe paBf
lemma paBg:M 2 2 1 0 0 1 0 1 0 0 2:=R (by decide)
lemma paBh:M 2 2 1 0 0 1 0 1 0 2 0:=R (by decide)
lemma paBi:M 1 2 2 0 2 0 0 1 0 2 1:=P (by decide)
lemma paBj:M 1 4 2 0 4 0 0 1 0 0 3:=P (by decide)
lemma paBk:Aug 1 2 4 0 4 0 1:=matrix_leaf (by decide)
lemma paBl:M 2 1 5 1 0 2 0 1 0 4 0:=Q (by decide)
lemma paBm:M 2 1 2 0 0 2 0 1 2 0 0:=Q (by decide)
lemma paBn:M 2 1 2 0 0 2 0 1 2 1 0:=Q (by decide)
lemma paBo:M 3 2 1 0 0 0 3 1 4 0 0:=R (by decide)
lemma paBp:M 3 2 1 0 0 0 3 1 4 0 1:=R (by decide)
abbrev paBq:=let i:=K 0 p25 paBg;let j:=I 0 paBi (N 1 1 2 1 (V pb));let k:=K 0 paBh j;let l:=J 0 i k;let m:=I 0 paBj (N 1 1 0 3 (V paBk));let n:=K 0 l m;let o:=J 1 n paBl;let p:=J 0 paBm paBn;let q:=K 0 p (N 1 2 0 2 pA);let r:=K 0 paBo paBp;let s:=K 0 r (N 1 4 0 2 (U pca));let t:=I 0 q s;let u:=J 0 t (N 1 2 2 0 (U pbO));I 0 o u
lemma paBr:M 3 3 1 0 1 0 4 1 0 0 5:=R (by decide)
lemma paBs:M 3 3 1 0 0 1 4 1 0 0 6:=R (by decide)
lemma paBt:M 3 3 1 0 0 1 4 1 0 0 7:=R (by decide)
lemma paBu:M 3 3 1 0 1 0 4 1 0 0 8:=R (by decide)
lemma paBv:M 3 3 1 0 0 1 4 1 0 0 9:=R (by decide)
lemma paBw:M 1 3 2 0 0 0 0 1 0 5 0:=P (by decide)
lemma paBx:M 1 3 2 0 0 0 0 1 0 8 0:=P (by decide)
abbrev pmy:=A 1 pa6 peW
abbrev pjn:=C 1 pie pmy
abbrev paBy:=let i:=K 0 paBr paBs;let j:=K 0 paBu paBv;let k:=K 0 paBt j;let l:=K 0 i k;let m:=J 0 l (N 1 0 3 5 (U pgI));let n:=I 0 m (N 1 3 0 5 pe2);let o:=K 0 paBq n;let p:=I 0 paBw (N 1 1 5 0 (V pf));let q:=K 0 p (N 1 0 5 2 (U (V pd)));let r:=I 0 paBx (N 1 1 8 0 (V paF));let s:=K 0 r (N 1 0 8 2 pv);let t:=J 0 q s;let u:=I 1 t (N 1 3 5 0 (V pjn));let v:=K 1 u (N 1 0 5 5 (U (V (U pae))));J 2 o v
lemma paBz:M 1 2 2 0 0 0 0 1 0 0 10:=P (by decide)
lemma paBA:M 1 5 3 0 9 0 0 1 0 0 12:=P (by decide)
lemma p26:Aug 1 3 5 1 8 0 0:=matrix_leaf (by decide)
lemma paBB:M 1 2 2 0 0 0 0 1 0 0 15:=P (by decide)
lemma paBC:M 1 2 3 0 0 0 0 1 0 0 17:=P (by decide)
abbrev pjo:=F 0 pWn peD
abbrev pmz:=C 0 peD pjo
abbrev pjp:=E 1 pw pay
abbrev p27:=let i:=B 0 pjp pdo;A 1 pgq i
abbrev pyb:=C 1 piL p27
abbrev paBD:=let i:=I 0 paBz (N 1 1 0 10 (V pa));let j:=J 0 i (N 1 0 2 10 (V (U pe)));let k:=I 1 paBA (N 1 1 0 12 (V p26));let l:=K 1 j k;let m:=I 0 l (N 1 2 0 10 (U (V pcf)));let n:=I 0 paBB (N 1 1 0 15 pl);let o:=I 0 paBC (N 1 1 0 17 pF);let p:=K 0 n o;let q:=J 0 p (N 1 0 2 15 (U pmz));let r:=I 0 q (N 1 3 0 15 paD);let s:=K 0 m r;let t:=J 1 s (N 1 0 5 10 (U pyb));K 2 paBy t
lemma paBE:M 1 3 2 0 0 0 0 1 0 11 0:=P (by decide)
lemma paBF:M 1 3 2 0 0 0 0 1 0 14 0:=P (by decide)
lemma paBG:M 1 3 2 0 0 0 0 1 0 17 0:=P (by decide)
lemma paBH:M 1 3 2 0 0 0 0 1 0 20 0:=P (by decide)
abbrev pdJ:=A 0 pa0 pa0
abbrev pgZ:=A 0 pgA pdJ
abbrev paBI:=let i:=I 0 paBE (N 1 1 11 0 (V pf));let j:=K 0 i (N 1 0 11 2 (U (V pv)));let k:=I 0 paBF (N 1 1 14 0 (V paF));let l:=K 0 k (N 1 0 14 2 ps);let m:=J 0 j l;let n:=I 1 m (N 1 3 11 0 (V pdH));let o:=K 1 n (N 1 0 11 5 (U (V (U pbo))));let p:=I 0 paBG (N 1 1 17 0 (V pf));let q:=K 0 p (N 1 0 17 2 (U (V pd)));let r:=I 0 paBH (N 1 1 20 0 (V pf));let s:=K 0 r (N 1 0 20 2 (U (V pd)));let t:=J 0 q s;let u:=I 1 t (N 1 3 17 0 (V pcs));let v:=K 0 u (N 1 0 17 5 (U (V (U pgZ))));J 1 o v
abbrev pmA:=D 0 pcr pij
abbrev paN:=A 0 plu paL
abbrev pIQ:=A 0 peE paN
abbrev pIR:=A 1 pmA pIQ
abbrev p28:=A 2 pcx pIR
abbrev prf:=A 1 pgq pgR
abbrev pbT:=C 1 pf3 prf
abbrev prg:=A 1 p28 pbT
lemma paBJ:M 1 2 2 0 0 0 0 1 0 0 20:=P (by decide)
lemma paBK:M 1 2 2 0 0 0 0 1 0 0 22:=P (by decide)
lemma paBL:M 1 2 3 0 0 0 0 1 0 0 24:=P (by decide)
lemma paBM:M 1 2 3 0 0 0 0 1 0 0 27:=P (by decide)
abbrev p29:=C 1 pip p27
abbrev paBN:=let i:=I 0 paBJ (N 1 1 0 20 pl);let j:=I 0 paBK (N 1 1 0 22 pl);let k:=K 0 i j;let l:=J 0 k (N 1 0 2 20 (U ph));let m:=I 1 l (N 1 3 0 20 (V pz));let n:=I 0 paBL (N 1 1 0 24 pF);let o:=J 0 n (N 1 0 2 24 (U (V pv)));let p:=I 0 paBM (N 1 1 0 27 pF);let q:=J 0 p (N 1 0 2 27 (U (V pv)));let r:=K 0 o q;let s:=I 0 r (N 1 3 0 24 pvo);let t:=K 0 m s;J 2 t (N 1 0 5 20 (U p29))
lemma paBO:M 3 3 1 0 1 0 4 1 0 0 30:=R (by decide)
lemma paBP:M 3 3 1 0 0 1 4 1 0 0 31:=R (by decide)
lemma paBQ:M 3 3 1 0 0 1 4 1 0 0 32:=R (by decide)
lemma paBR:M 3 3 1 0 1 0 4 1 0 0 33:=R (by decide)
lemma paBS:M 3 3 1 0 0 1 4 1 0 0 34:=R (by decide)
abbrev pyc:=D 0 pk0 peh
abbrev paO:=B 0 pyc pa7
lemma paBT:M 3 3 1 0 1 0 4 1 0 0 35:=R (by decide)
lemma paBU:M 3 3 1 0 0 1 4 1 0 0 36:=R (by decide)
lemma paBV:M 3 3 1 0 0 1 4 1 0 0 37:=R (by decide)
lemma paBW:M 3 3 1 0 1 0 4 1 0 0 38:=R (by decide)
lemma paBX:M 3 3 1 0 0 1 4 1 0 0 39:=R (by decide)
abbrev paBY:=let i:=K 0 paBO paBP;let j:=K 0 paBR paBS;let k:=K 0 paBQ j;let l:=K 0 i k;let m:=J 0 l (N 1 0 3 30 (U pbb));let n:=I 0 m (N 1 3 0 30 paO);let o:=K 0 paBT paBU;let p:=K 0 paBW paBX;let q:=K 0 paBV p;let r:=K 0 o q;let s:=J 0 r (N 1 0 3 35 (U pbb));let t:=I 0 s (N 1 3 0 35 paO);K 0 n t
abbrev pyd:=A 1 pbo pbo
abbrev pmB:=C 0 pV paK
abbrev pcE:=A 1 pmB pcn
abbrev pdK:=A 1 pcE plp
abbrev prh:=A 0 pdh pmh
abbrev p3a:=A 1 pdK prh
lemma paBZ:M 1 3 2 0 0 0 0 1 0 23 0:=P (by decide)
lemma paB0:M 1 3 2 0 0 0 0 1 0 26 0:=P (by decide)
lemma paB1:M 1 3 2 0 0 0 0 1 0 29 0:=P (by decide)
lemma paB2:M 1 3 2 0 0 0 0 1 0 32 0:=P (by decide)
abbrev paB3:=let i:=I 0 paBZ (N 1 1 23 0 (V pf));let j:=K 0 i (N 1 0 23 2 (U (V pv)));let k:=I 0 paB0 (N 1 1 26 0 (V paF));let l:=K 0 k (N 1 0 26 2 ps);let m:=J 0 j l;let n:=I 1 m (N 1 3 23 0 (V pdH));let o:=K 1 n (N 1 0 23 5 (U (V (U pbo))));let p:=I 0 paB1 (N 1 1 29 0 (V pf));let q:=K 0 p (N 1 0 29 2 (U (V pd)));let r:=I 0 paB2 (N 1 1 32 0 (V pf));let s:=K 0 r (N 1 0 32 2 (U (V pd)));let t:=J 0 q s;let u:=I 1 t (N 1 3 29 0 (V pcs));let v:=K 0 u (N 1 0 29 5 (U (V (U pgZ))));J 1 o v
lemma paB4:M 1 3 2 0 0 0 0 1 0 35 0:=P (by decide)
lemma paB5:M 1 3 2 0 0 0 0 1 0 38 0:=P (by decide)
lemma paB6:M 1 3 2 0 0 0 0 1 0 41 0:=P (by decide)
lemma paB7:M 1 3 2 0 0 0 0 1 0 44 0:=P (by decide)
abbrev paB8:=let i:=I 0 paB4 (N 1 1 35 0 (V pf));let j:=K 0 i (N 1 0 35 2 (U (V pv)));let k:=I 0 paB5 (N 1 1 38 0 (V paF));let l:=K 0 k (N 1 0 38 2 ps);let m:=J 0 j l;let n:=I 1 m (N 1 3 35 0 (V pdH));let o:=K 1 n (N 1 0 35 5 (U (V (U pbo))));let p:=I 0 paB6 (N 1 1 41 0 (V pf));let q:=K 0 p (N 1 0 41 2 (U (V pd)));let r:=I 0 paB7 (N 1 1 44 0 (V pf));let s:=K 0 r (N 1 0 44 2 (U (V pd)));let t:=J 0 q s;let u:=I 1 t (N 1 3 41 0 (V pcs));let v:=K 0 u (N 1 0 41 5 (U (V (U pgZ))));J 1 o v
abbrev pbU:=A 0 pbo pcx
abbrev pcF:=A 1 pdK pbU
abbrev p3b:=D 3 pcF pcF
abbrev pdL:=A 1 pcv pcv
abbrev pcG:=A 1 pGO pbg
abbrev pjq:=A 0 paK paK
abbrev pg0:=A 0 pbf pbf
abbrev pye:=A 0 pjq pg0
abbrev pyf:=A 0 pcG pye
abbrev pjr:=A 1 pdL pyf
abbrev pmC:=A 0 pGO pdJ
abbrev pyg:=A 0 pmC pmC
abbrev pyh:=A 1 pgJ pgJ
abbrev pe4:=A 2 pyg pyh
abbrev pIS:=D 2 pjr pe4
abbrev paB9:=let i:=K 3 paBI (N 1 0 11 10 (V prg));let j:=J 6 paBD i;let k:=J 2 paBY (N 1 0 5 30 (U pyd));let l:=K 2 paBN k;let m:=D 3 p3a p3a;let n:=J 6 l (N 1 0 11 20 m);let o:=K 11 j n;let p:=K 3 paB3 (N 1 0 23 10 (V prg));let q:=K 3 paB8 (N 1 0 35 10 (V prg));let r:=J 6 p q;let s:=D 5 p3b pIS;let t:=K 11 r (N 1 0 23 20 (V s));J 23 o t
lemma paCa:M 3 3 1 0 1 0 4 1 0 0 40:=R (by decide)
lemma paCb:M 3 3 1 0 0 1 4 1 0 0 41:=R (by decide)
lemma paCc:M 3 3 1 0 0 1 4 1 0 0 42:=R (by decide)
lemma paCd:M 3 3 1 0 1 0 4 1 0 0 43:=R (by decide)
lemma paCe:M 3 3 1 0 0 1 4 1 0 0 44:=R (by decide)
abbrev pmD:=B 0 ppi pbf
lemma paCf:M 1 5 5 0 15 0 0 1 0 0 45:=P (by decide)
lemma paCg:M 3 3 1 0 1 0 4 1 0 0 50:=R (by decide)
lemma paCh:M 3 3 1 0 0 1 4 1 0 0 51:=R (by decide)
lemma paCi:M 3 3 1 0 0 1 4 1 0 0 52:=R (by decide)
lemma paCj:M 3 3 1 0 1 0 4 1 0 0 53:=R (by decide)
lemma paCk:M 3 3 1 0 0 1 4 1 0 0 54:=R (by decide)
lemma paCl:M 1 2 2 0 0 0 0 1 0 0 55:=P (by decide)
lemma paCm:M 1 2 3 0 0 0 0 1 0 0 57:=P (by decide)
abbrev paCn:=let i:=K 0 paCg paCh;let j:=K 0 paCj paCk;let k:=K 0 paCi j;let l:=K 0 i k;let m:=J 0 l (N 1 0 3 50 (U pgI));let n:=I 0 m (N 1 3 0 50 pmD);let o:=I 0 paCl (N 1 1 0 55 pl);let p:=I 0 paCm (N 1 1 0 57 pF);let q:=K 0 o p;let r:=J 0 q (N 1 0 2 55 (U pmz));let s:=I 0 r (N 1 3 0 55 pc6);let t:=K 0 n s;J 2 t (N 1 0 5 50 (U pdK))
lemma paCo:M 3 3 1 0 1 0 4 1 0 0 60:=R (by decide)
lemma paCp:M 3 3 1 0 0 1 4 1 0 0 61:=R (by decide)
lemma paCq:M 3 3 1 0 0 1 4 1 0 0 62:=R (by decide)
lemma paCr:M 3 3 1 0 1 0 4 1 0 0 63:=R (by decide)
lemma paCs:M 3 3 1 0 0 1 4 1 0 0 64:=R (by decide)
lemma paCt:Aug 1 4 5 0 4 4 0:=matrix_leaf (by decide)
abbrev paw:=H 0 paCt paN
lemma paCu:M 1 2 2 0 0 0 0 1 0 0 65:=P (by decide)
lemma paCv:M 1 2 3 0 0 0 0 1 0 0 67:=P (by decide)
abbrev pjs:=C 0 pk4 pwk
abbrev paCw:=let i:=K 0 paCo paCp;let j:=K 0 paCr paCs;let k:=K 0 paCq j;let l:=K 0 i k;let m:=J 0 l (N 1 0 3 60 (U pbb));let n:=I 0 m (N 1 3 0 60 paw);let o:=I 0 paCu (N 1 1 0 65 pl);let p:=I 0 paCv (N 1 1 0 67 pF);let q:=K 0 o p;let r:=J 0 q (N 1 0 2 65 (U pbC));let s:=I 0 r (N 1 3 0 65 piC);let t:=K 0 n s;J 1 t (N 1 0 5 60 (U pjs))
lemma paCx:M 1 2 2 0 0 0 0 1 0 0 70:=P (by decide)
lemma paCy:M 1 5 3 0 9 0 0 1 0 0 72:=P (by decide)
lemma paCz:M 1 2 2 0 0 0 0 1 0 0 75:=P (by decide)
lemma paCA:M 1 2 3 0 0 0 0 1 0 0 77:=P (by decide)
abbrev pbV:=A 1 pmB pIQ
abbrev pmE:=A 1 pbV pbV
abbrev paCB:=let i:=I 0 paCx (N 1 1 0 70 (V pa));let j:=J 0 i (N 1 0 2 70 (V (U pe)));let k:=I 1 paCy (N 1 1 0 72 (V p26));let l:=K 1 j k;let m:=I 0 l (N 1 2 0 70 (U (V pcf)));let n:=I 0 paCz (N 1 1 0 75 pl);let o:=I 0 paCA (N 1 1 0 77 pF);let p:=K 0 n o;let q:=J 0 p (N 1 0 2 75 (U pmz));let r:=I 0 q (N 1 3 0 75 paD);let s:=K 0 m r;let t:=J 2 s (N 1 0 5 70 (U pmE));K 3 paCw t
abbrev pri:=C 1 ppt prf
abbrev pjt:=B 0 pgp pgp
abbrev pyi:=B 0 pq6 pO
abbrev p3c:=A 1 pjt pyi
abbrev pyj:=C 1 piA p3c
abbrev paCC:=let i:=K 0 paCa paCb;let j:=K 0 paCd paCe;let k:=K 0 paCc j;let l:=K 0 i k;let m:=J 0 l (N 1 0 3 40 (U pgI));let n:=I 0 m (N 1 3 0 40 pmD);let o:=I 0 paCf (N 1 1 0 45 ph4);let p:=I 0 o (N 1 3 0 45 paD);let q:=K 0 n p;let r:=J 2 q (N 1 0 5 40 (U pdK));let s:=K 2 r paCn;let t:=J 5 s (N 1 0 11 40 pIS);let u:=A 1 pri pjs;let v:=A 1 pyb pyj;let w:=D 2 u v;let x:=J 5 paCB (N 1 0 11 60 w);K 9 t x
abbrev prj:=let i:=E 0 pgP pjo;C 0 pab i
abbrev pmF:=A 1 prj pjn
abbrev pIT:=A 1 pmF pmF
abbrev pIU:=A 1 pbE pbE
abbrev p3d:=C 2 pw pIU
abbrev pyk:=let i:=A 2 pas p3d;A 2 pk2 i
abbrev p3e:=A 1 pyk pae
abbrev prk:=A 0 p3e pyg
abbrev pIV:=A 0 pgP pgP
abbrev p3f:=W 0 pIV ph
abbrev pIW:=let i:=L 0 pjo pjo;Y 0 0 0 i (U piF)
abbrev p3g:=D 0 pS pS
abbrev pg1:=A 0 paL paL
abbrev p3h:=let i:=H 0 p3g pg1;A 0 pIW i
abbrev pIX:=let i:=A 1 p3f peC;C 0 i p3h
abbrev pmG:=A 1 pIX pjs
abbrev pyl:=E 0 pkX pa6
abbrev pIY:=C 0 pv pjo
abbrev p3i:=let i:=D 0 p1e pyl;let j:=C 0 pIY pgz;F 0 i j
abbrev pmH:=A 0 pmB pgx
abbrev pIZ:=A 0 pmH pqK
abbrev prl:=A 2 pIZ pri
abbrev pym:=A 0 pyj pyg
abbrev p3j:=let i:=A 2 pIT pdL;let j:=D 3 i prk;let k:=D 6 j p3b;let l:=A 0 p3i p3i;let m:=A 0 pyj l;let n:=D 1 pmG m;let o:=D 1 prl pym;let p:=D 3 n o;D 6 k p
lemma paCD:M 1 2 2 0 0 0 0 1 0 0 80:=P (by decide)
lemma paCE:M 5 5 1 0 3 0 8 1 0 0 82:=R (by decide)
lemma paCF:M 1 2 2 0 0 0 0 1 0 0 83:=P (by decide)
lemma paCG:M 3 3 1 0 1 0 4 1 0 0 85:=R (by decide)
lemma paCH:M 3 3 1 0 0 1 4 1 0 0 86:=R (by decide)
lemma paCI:M 3 3 1 0 0 1 4 1 0 0 87:=R (by decide)
lemma paCJ:M 3 3 1 0 1 0 4 1 0 0 88:=R (by decide)
lemma paCK:M 3 3 1 0 0 1 4 1 0 0 89:=R (by decide)
abbrev paCL:=let i:=I 0 paCD (N 1 1 0 80 pa);let j:=J 0 i (N 1 0 2 80 (V (U pg)));let k:=I 0 j (N 1 2 0 80 (V (U pbF)));let l:=I 0 paCF (N 1 1 0 83 pa);let m:=J 0 l (N 1 0 2 83 (V (U pg)));let n:=I 0 m (N 1 2 0 83 (V (U pbF)));let o:=K 0 paCE n;let p:=K 0 k o;let q:=I 1 p (N 1 5 0 80 pFf);let r:=K 0 paCG paCH;let s:=K 0 paCJ paCK;let t:=K 0 paCI s;let u:=K 0 r t;let v:=J 0 u (N 1 0 3 85 (U pgI));let w:=I 0 v (N 1 3 0 85 pek);K 0 q w
lemma paCM:M 3 3 1 0 1 0 4 1 0 0 90:=R (by decide)
lemma paCN:M 3 3 1 0 0 1 4 1 0 0 91:=R (by decide)
lemma paCO:M 3 3 1 0 0 1 4 1 0 0 92:=R (by decide)
lemma paCP:M 3 3 1 0 1 0 4 1 0 0 93:=R (by decide)
lemma paCQ:M 3 3 1 0 0 1 4 1 0 0 94:=R (by decide)
lemma paCR:M 1 5 5 0 15 0 0 1 0 0 95:=P (by decide)
abbrev paCS:=let i:=J 1 paCL (N 1 0 5 80 (U prh));let j:=K 0 paCM paCN;let k:=K 0 paCP paCQ;let l:=K 0 paCO k;let m:=K 0 j l;let n:=J 0 m (N 1 0 3 90 (U pgI));let o:=I 0 n (N 1 3 0 90 pmD);let p:=I 0 paCR (N 1 1 0 95 ph4);let q:=I 0 p (N 1 3 0 95 paD);let r:=K 0 o q;let s:=J 2 r (N 1 0 5 90 (U pdK));let t:=K 2 i s;J 5 t (N 1 0 11 80 pIS)
lemma paCT:M 3 1 5 0 0 5 1 1 0 0 100:=Q (by decide)
lemma paCU:M 1 2 2 0 2 0 0 1 0 1 100:=P (by decide)
lemma paCV:M 2 2 1 0 1 0 1 1 0 1 102:=R (by decide)
lemma paCW:M 2 2 1 0 1 0 1 1 0 1 103:=R (by decide)
lemma paCX:M 2 2 1 0 0 1 1 1 0 1 104:=R (by decide)
lemma paCY:M 1 2 2 0 0 0 0 1 0 0 105:=P (by decide)
lemma paCZ:M 1 2 3 0 0 0 0 1 0 0 107:=P (by decide)
abbrev paC0:=let i:=I 0 paCU (N 1 1 1 100 (V (U pc)));let j:=J 0 i (N 1 0 3 100 (U (V (U pe))));let k:=K 0 paCW paCX;let l:=K 0 paCV k;let m:=I 0 l (N 1 2 1 102 pbx);let n:=J 0 m (N 1 0 3 102 (U (V pH)));let o:=K 0 j n;let p:=J 0 paCT o;let q:=I 0 p (N 1 3 0 100 pe2);let r:=I 0 paCY (N 1 1 0 105 pl);let s:=I 0 paCZ (N 1 1 0 107 pF);let t:=K 0 r s;let u:=J 0 t (N 1 0 2 105 (U pmz));let v:=I 0 u (N 1 3 0 105 pc6);K 0 q v
lemma paC1:M 1 2 2 0 0 0 0 1 0 0 110:=P (by decide)
lemma paC2:M 1 2 3 0 0 0 0 1 0 0 112:=P (by decide)
lemma paC3:M 1 2 2 0 0 0 0 1 0 0 115:=P (by decide)
lemma paC4:M 1 2 3 0 0 0 0 1 0 0 117:=P (by decide)
abbrev paC5:=let i:=I 0 paC1 (N 1 1 0 110 pl);let j:=I 0 paC2 (N 1 1 0 112 pF);let k:=K 0 i j;let l:=J 0 k (N 1 0 2 110 (U pmz));let m:=I 0 l (N 1 3 0 110 pc6);let n:=I 0 paC3 (N 1 1 0 115 pl);let o:=I 0 paC4 (N 1 1 0 117 pF);let p:=K 0 n o;let q:=J 0 p (N 1 0 2 115 (U pmz));let r:=I 0 q (N 1 3 0 115 pc6);let s:=K 0 m r;let t:=A 1 plJ plJ;J 2 s (N 1 0 5 110 (U t))
abbrev p3k:=A 2 pyg pmE
lemma paC6:M 1 3 2 0 0 0 1 1 0 0 120:=P (by decide)
lemma paC7:M 3 3 1 0 0 1 4 1 0 0 122:=R (by decide)
lemma paC8:M 3 3 1 0 1 0 4 1 0 0 123:=R (by decide)
lemma paC9:M 3 3 1 0 0 1 4 1 0 0 124:=R (by decide)
lemma paDa:M 1 2 2 0 0 0 0 1 0 0 125:=P (by decide)
lemma paDb:M 1 2 3 0 0 0 0 1 0 0 127:=P (by decide)
abbrev pI0:=C 0 pfP pp
abbrev pdM:=A 0 pca peD
abbrev pyn:=C 0 pcp pdM
abbrev pju:=A 0 pa7 pyn
abbrev p3l:=A 0 prj pju
abbrev paDc:=let i:=I 0 paC6 (N 1 1 0 120 (V pf));let j:=K 0 paC8 paC9;let k:=K 0 paC7 j;let l:=K 0 i k;let m:=J 0 l (N 1 0 3 120 (U pbF));let n:=I 0 m (N 1 3 0 120 paO);let o:=I 0 paDa (N 1 1 0 125 pl);let p:=I 0 paDb (N 1 1 0 127 pF);let q:=K 0 o p;let r:=J 0 q (N 1 0 2 125 (U pbC));let s:=I 0 r (N 1 3 0 125 peB);let t:=K 0 n s;let u:=D 1 pI0 paA;let v:=C 1 u pbi;let w:=A 3 prj v;let x:=A 0 w p3l;J 3 t (N 1 0 5 120 (U x))
lemma paDd:M 3 3 1 0 1 0 4 1 0 0 130:=R (by decide)
lemma paDe:M 3 3 1 0 0 1 4 1 0 0 131:=R (by decide)
lemma paDf:M 3 3 1 0 0 1 4 1 0 0 132:=R (by decide)
lemma paDg:M 3 3 1 0 1 0 4 1 0 0 133:=R (by decide)
lemma paDh:M 3 3 1 0 0 1 4 1 0 0 134:=R (by decide)
lemma paDi:M 3 3 1 0 1 0 4 1 0 0 135:=R (by decide)
lemma paDj:M 3 3 1 0 0 1 4 1 0 0 136:=R (by decide)
lemma paDk:M 3 3 1 0 0 1 4 1 0 0 137:=R (by decide)
lemma paDl:M 3 3 1 0 1 0 4 1 0 0 138:=R (by decide)
lemma paDm:M 3 3 1 0 0 1 4 1 0 0 139:=R (by decide)
abbrev paDn:=let i:=K 0 paDd paDe;let j:=K 0 paDg paDh;let k:=K 0 paDf j;let l:=K 0 i k;let m:=J 0 l (N 1 0 3 130 (U pbb));let n:=I 0 m (N 1 3 0 130 paw);let o:=K 0 paDi paDj;let p:=K 0 paDl paDm;let q:=K 0 paDk p;let r:=K 0 o q;let s:=J 0 r (N 1 0 3 135 (U pbb));let t:=I 0 s (N 1 3 0 135 paw);K 0 n t
abbrev prm:=A 1 pbR pbR
abbrev pe5:=A 0 pae pmH
abbrev paP:=A 1 prm pe5
abbrev pg2:=A 0 pcE pfZ
abbrev prn:=A 1 pg2 pg2
lemma paDo:M 1 2 2 0 0 0 0 1 0 0 140:=P (by decide)
lemma paDp:M 1 2 3 0 0 0 0 1 0 0 142:=P (by decide)
lemma paDq:M 1 2 2 0 0 0 0 1 0 0 145:=P (by decide)
lemma paDr:M 2 2 1 0 0 0 2 1 0 0 147:=R (by decide)
lemma paDs:M 1 2 2 0 0 0 0 1 0 0 148:=P (by decide)
abbrev pmI:=G 1 ppH pmc
abbrev paDt:=let i:=I 0 paDo (N 1 1 0 140 pl);let j:=I 0 paDp (N 1 1 0 142 pF);let k:=K 0 i j;let l:=J 0 k (N 1 0 2 140 (U pbC));let m:=I 0 l (N 1 3 0 140 paB);let n:=I 0 paDq (N 1 1 0 145 pa);let o:=J 0 n (N 1 0 2 145 (V pA));let p:=I 0 o (N 1 2 0 145 (V (U pbA)));let q:=I 0 paDs (N 1 1 0 148 pa);let r:=K 0 paDr q;let s:=J 0 r (N 1 0 2 147 pH);let t:=I 0 s (N 1 2 0 147 (V pV));let u:=K 0 p t;let v:=I 1 u (N 1 5 0 145 pmI);K 1 m v
lemma paDu:M 1 2 2 0 0 0 0 1 0 0 150:=P (by decide)
lemma paDv:M 1 2 3 0 0 0 0 1 0 0 152:=P (by decide)
lemma paDw:M 1 2 3 0 0 0 0 1 0 0 155:=P (by decide)
lemma paDx:M 1 2 3 0 0 0 0 1 0 0 158:=P (by decide)
abbrev p3m:=let i:=A 1 paA pa8;A 2 pa3 i
abbrev pI1:=B 0 peF pbM
abbrev pyo:=D 0 pa8 p8
abbrev p3n:=B 1 pyo pyo
abbrev paDy:=let i:=I 0 paDu (N 1 1 0 150 pl);let j:=I 0 paDv (N 1 1 0 152 pF);let k:=K 0 i j;let l:=J 0 k (N 1 0 2 150 (U pbC));let m:=I 0 l (N 1 3 0 150 paB);let n:=I 0 paDw (N 1 1 0 155 pf);let o:=J 0 n (N 1 0 2 155 pd);let p:=I 0 paDx (N 1 1 0 158 pF);let q:=J 0 p (N 1 0 2 158 (U (V pv)));let r:=K 0 o q;let s:=I 2 r (N 1 3 0 155 p3m);let t:=K 2 m s;let u:=A 2 pI1 p3n;let v:=C 2 pbV u;J 3 t (N 1 0 5 150 (U v))
abbrev p3o:=B 0 pbM pbM
abbrev pro:=A 0 p3o plI
abbrev p3p:=C 0 pcG pro
abbrev p3q:=C 0 pbR pwk
abbrev p3r:=A 2 pdK pdK
abbrev prp:=A 1 pcq pgJ
abbrev pjv:=A 0 piZ pb6
abbrev pbW:=A 1 pjq pjv
abbrev pyp:=A 0 pbW pej
abbrev prq:=A 1 prp pyp
abbrev p3s:=A 1 pmE pyj
abbrev p3t:=A 2 pmE pyh
abbrev pI2:=A 0 pd ps
abbrev pmJ:=D 0 paE pI2
abbrev pI3:=D 0 peg pM
abbrev pbp:=E 0 pak pec
abbrev p3u:=H 0 pI3 pbp
abbrev p3v:=let i:=A 1 pmJ p3u;C 1 pbV i
abbrev pyq:=Z 6 0 0 (U ps) ps
abbrev pg3:=H 0 paE pyq
abbrev pdN:=E 0 pge py
abbrev pjw:=B 1 pdI pdN
abbrev pI4:=A 1 pg3 pjw
abbrev p3w:=let i:=C 1 pgJ pI4;A 2 p3v i
abbrev prr:=D 0 pn pn
abbrev pmK:=B 0 pgY prr
abbrev pmL:=D 0 pf4 paU
abbrev pg4:=D 0 pu pu
abbrev prs:=B 0 pmL pg4
abbrev p3x:=A 1 pmK prs
abbrev p3y:=C 1 pmh p3x
abbrev p3z:=B 0 pgY pgY
abbrev pbq:=A 0 pdt pau
abbrev pyr:=B 0 pdI pbq
abbrev paDz:=let i:=D 3 p3r paP;let j:=D 3 prq p3s;let k:=D 6 i j;let l:=D 4 p3t p3w;let m:=A 0 pYl pHr;let n:=A 0 pGu m;let o:=A 0 pIZ n;let p:=A 0 p3z pyr;let q:=C 0 pfZ p;let r:=A 0 p3y q;let s:=D 1 o r;let t:=D 1 l s;D 9 k t
abbrev paDA:=let i:=A 1 plW plJ;let j:=J 2 paC0 (N 1 0 5 100 (U i));let k:=K 2 j paC5;let l:=A 1 pri pIX;let m:=D 2 l p3k;let n:=J 5 k (N 1 0 11 100 m);let o:=K 9 paCS n;let p:=J 19 o (N 1 0 23 80 p3j);let q:=J 2 paDn (N 1 0 5 130 (U pIT));let r:=K 2 paDc q;let s:=D 2 paP prn;let t:=J 5 r (N 1 0 11 120 s);let u:=J 2 paDt (N 1 0 5 140 (U pmE));let v:=K 5 u paDy;let w:=A 1 p3p p3q;let x:=D 2 pym w;let y:=J 3 v (N 1 0 11 140 x);let z:=K 11 t y;let q18:=J 22 z (N 1 0 23 120 paDz);K 43 p q18
lemma paDB:M 1 2 2 0 0 0 0 0 0 0 0:=P (by decide)
lemma paDC:M 2 2 1 0 0 0 2 0 1 0 0:=R (by decide)
lemma paDD:M 2 2 1 0 0 0 2 0 1 0 1:=R (by decide)
abbrev p3A:=K 0 paDC paDD
lemma paDE:M 3 2 1 0 0 0 3 0 3 0 0:=R (by decide)
lemma paDF:M 3 2 1 0 0 0 3 0 3 0 1:=R (by decide)
abbrev pjx:=A 0 pgH pgH
abbrev prt:=B 0 pc2 pk0
abbrev pbX:=E 0 prt pk
abbrev pmM:=W 0 ps pn
abbrev p3B:=let i:=B 0 prr pmM;A 0 i pXb
abbrev pI5:=let i:=B 1 pdI pbX;C 0 i p3B
lemma paDG:M 2 2 1 0 0 0 2 0 6 0 0:=R (by decide)
lemma paDH:M 2 2 1 0 0 0 2 0 6 0 1:=R (by decide)
lemma paDI:M 2 2 1 0 0 0 2 0 8 0 0:=R (by decide)
lemma paDJ:M 2 2 1 0 0 0 2 0 8 0 1:=R (by decide)
lemma paDK:M 1 4 2 0 2 0 2 0 10 0 0:=P (by decide)
lemma paDL:M 2 1 2 0 0 2 0 0 11 0 0:=Q (by decide)
lemma paDM:M 2 1 2 0 0 2 0 0 11 1 0:=Q (by decide)
abbrev paDN:=let i:=K 0 paDG paDH;let j:=K 0 i (N 0 6 0 2 pe);let k:=J 1 j (N 0 6 2 0 plQ);let l:=K 0 paDI paDJ;let m:=J 0 l (N 0 8 2 0 (V pg));let n:=J 0 paDL paDM;let o:=J 0 n (N 0 11 2 0 (V (U pc)));let p:=I 0 paDK o;let q:=J 0 p (N 0 10 4 0 (U (V pbx)));let r:=I 0 m q;let s:=K 0 r (N 0 8 0 2 (U (V (U paa))));let t:=I 0 k s;K 0 t (N 0 6 0 5 (U (V pHD)))
abbrev p3C:=B 0 pya pFn
abbrev pI6:=E 1 pf8 p3C
abbrev paDO:=let i:=I 0 paDB p3A;let j:=K 0 i (N 0 0 0 2 (U paT));let k:=J 1 j (N 0 0 2 0 (U paf));let l:=K 0 paDE paDF;let m:=K 0 l (N 0 3 0 2 (U pi));let n:=J 0 m (N 0 3 2 0 (U pV));let o:=I 0 k n;let p:=K 0 o (N 0 0 0 5 (U (V pjx)));let q:=J 1 p (N 0 0 5 0 (U pI5));let r:=J 2 paDN (N 0 6 5 0 (U p29));let s:=I 3 q r;let t:=A 1 pwY pwY;let u:=A 2 pI6 t;let v:=D 0 pl9 pea;let w:=A 2 v prm;let x:=A 3 u w;K 6 s (N 0 0 0 10 (U (V (U x))))
lemma paDP:Aug 1 3 6 1 10 0 0:=matrix_leaf (by decide)
abbrev pru:=H 0 paDP paE
abbrev pI7:=B 1 pru piy
abbrev pys:=X 2 0 0 (V pgs) pgr
abbrev prv:=E 0 pI7 pys
abbrev prw:=B 1 pgv piX
abbrev pmN:=G 0 pvT ppX
abbrev p3D:=let i:=D 0 pM pM;let j:=H 0 i peZ;F 0 pmN j
abbrev pdO:=E 0 prw p3D
abbrev pg5:=A 1 pae pae
abbrev prx:=A 2 pg5 pg5
abbrev p3E:=O 0 pkX pcc
abbrev pry:=let i:=H 0 p3E pdD;F 0 pmN i
abbrev pI8:=E 0 pI7 pry
abbrev pjy:=G 0 pbM pbM
abbrev pI9:=F 0 pjy pjy
abbrev pdP:=E 0 prw pI9
abbrev p3F:=A 1 pI8 pdP
lemma paDQ:M 2 2 1 0 0 0 2 0 13 0 0:=R (by decide)
lemma paDR:M 2 2 1 0 0 0 2 0 13 0 1:=R (by decide)
lemma paDS:M 2 2 1 0 0 0 2 0 15 0 0:=R (by decide)
lemma paDT:M 2 2 1 0 0 0 2 0 15 0 1:=R (by decide)
lemma paDU:M 1 4 2 0 2 0 2 0 17 0 0:=P (by decide)
lemma paDV:M 2 1 2 0 0 2 0 0 18 0 0:=Q (by decide)
lemma paDW:M 2 1 2 0 0 2 0 0 18 1 0:=Q (by decide)
abbrev paDX:=let i:=K 0 paDQ paDR;let j:=K 0 i (N 0 13 0 2 (U pe));let k:=J 1 j (N 0 13 2 0 pii);let l:=K 0 paDS paDT;let m:=J 0 l (N 0 15 2 0 (V pg));let n:=J 0 paDV paDW;let o:=J 0 n (N 0 18 2 0 (V (U pc)));let p:=I 0 paDU o;let q:=J 0 p (N 0 17 4 0 (U (V pbx)));let r:=I 0 m q;let s:=K 0 r (N 0 15 0 2 (U (V (U paa))));let t:=I 0 k s;K 0 t (N 0 13 0 5 (U (V pdE)))
lemma paDY:M 2 2 1 0 0 0 2 0 20 0 0:=R (by decide)
lemma paDZ:M 2 2 1 0 0 0 2 0 20 0 1:=R (by decide)
lemma paD0:M 2 2 1 0 0 0 2 0 22 0 0:=R (by decide)
lemma paD1:M 2 2 1 0 0 0 2 0 22 0 1:=R (by decide)
lemma paD2:M 1 4 2 0 2 0 2 0 24 0 0:=P (by decide)
lemma paD3:M 2 1 2 0 0 2 0 0 25 0 0:=Q (by decide)
lemma paD4:M 2 1 2 0 0 2 0 0 25 1 0:=Q (by decide)
abbrev paD5:=let i:=K 0 paDY paDZ;let j:=K 0 i (N 0 20 0 2 (U pe));let k:=J 1 j (N 0 20 2 0 pii);let l:=K 0 paD0 paD1;let m:=J 0 l (N 0 22 2 0 (V pg));let n:=J 0 paD3 paD4;let o:=J 0 n (N 0 25 2 0 (V (U pc)));let p:=I 0 paD2 o;let q:=J 0 p (N 0 24 4 0 (U (V pbx)));let r:=I 0 m q;let s:=K 0 r (N 0 22 0 2 (U (V (U paa))));let t:=I 0 k s;K 0 t (N 0 20 0 5 (U (V pdE)))
abbrev pyt:=let i:=E 0 pc pA;D 0 i pfO
abbrev pJa:=B 0 pyt pf8
abbrev p3G:=D 0 pbC pbC
abbrev p3H:=D 0 pab pab
abbrev paD6:=let i:=O 1 pcd ppb;let j:=E 0 pk7 pdj;let k:=D 1 i j;let l:=O 0 pfO pyt;let m:=L 0 pE9 ppI;let n:=F 0 l m;let o:=E 0 pf8 pJa;let p:=C 0 n o;let q:=D 0 plE ppY;let r:=B 0 p3G p3H;let s:=A 0 pFL r;let t:=H 0 q s;let u:=A 1 p t;A 1 k u
abbrev pjz:=A 1 pbT pbT
abbrev pJb:=D 0 peg pb5
abbrev pJc:=let i:=B 0 pJb peZ;A 1 pgq i
abbrev pJd:=C 1 plv pJc
abbrev pJe:=A 1 pJd pJd
abbrev pJf:=A 2 pjz pJe
abbrev p3I:=D 0 pbA pbb
abbrev pJg:=A 0 pcr p5
abbrev p3J:=B 1 p3I pJg
abbrev prz:=A 0 pgB pgH
abbrev pmO:=O 0 phY phZ
abbrev pmP:=B 1 pmO paq
abbrev pJh:=L 0 plf plf
abbrev pyu:=G 0 pgY pJh
abbrev paQ:=Z 5 1 0 (U (V (U pmI))) (V pdq)
abbrev pJi:=D 0 paQ pq8
abbrev pJj:=A 2 pJi pdL
abbrev p3K:=D 0 ppR pbF
abbrev p3L:=B 1 p3K ppb
abbrev prA:=C 0 pf9 pbL
abbrev pJk:=X 4 0 0 (V prA) pjy
abbrev pbr:=E 0 ppN pJk
abbrev p3M:=O 1 pe piY
abbrev pJl:=G 1 ph5 p3M
abbrev pdQ:=C 0 pJl pdq
abbrev p3N:=D 0 pdQ pgm
abbrev p3O:=A 0 pl1 pGu
abbrev pyv:=B 0 pmL pcl
abbrev pe6:=G 0 pgY pgY
abbrev pyw:=Z 3 0 0 plf (V pn)
abbrev pe7:=Y 5 0 0 pdx (U pyw)
abbrev p3P:=F 0 pe6 pe7
abbrev prB:=E 0 pyv p3P
abbrev p3Q:=A 1 prB prB
abbrev p3R:=A 1 pcG pcG
abbrev pyx:=A 1 p3R pe5
abbrev pjA:=A 3 p3Q pyx
abbrev p3S:=let i:=D 0 p3J prz;let j:=F 0 pyu pyu;let k:=a 0 pmP j;let l:=A 1 i k;let m:=A 3 l pJj;let n:=C 1 ppc p3L;let o:=A 1 n pbr;let p:=A 1 p3N p3O;let q:=A 2 o p;let r:=A 4 m q;let s:=A 5 pjA pjA;A 10 r s
abbrev pJm:=D 1 pad piO
abbrev pe8:=A 0 pdp paO
abbrev p3T:=D 0 pe8 pdy
abbrev pJn:=let i:=A 2 pJm prp;let j:=A 1 p3T pbT;A 1 i j
abbrev pjB:=A 0 pgg peQ
abbrev pyy:=B 0 peF peF
abbrev p3U:=H 0 p1b pg1
abbrev pJo:=let i:=A 1 pyy p3U;C 1 pjB i
abbrev p3V:=let i:=A 1 pJo pbT;A 2 prq i
abbrev paD7:=let i:=A 1 prv pdO;let j:=A 4 i prx;let k:=A 3 p3F pcF;let l:=A 6 j k;let m:=J 13 paDO (N 0 0 11 0 (U l));let n:=J 1 paDX (N 0 13 5 0 (U pbU));let o:=J 1 paD5 (N 0 20 5 0 (U pbU));let p:=I 2 n o;let q:=K 3 p (N 0 13 0 10 (U (V (U paD6))));let r:=A 4 pJf pJf;let s:=J 8 q (N 0 13 11 0 (U r));let t:=I 15 m s;let u:=A 5 pJn pJn;let v:=A 5 p3V p3V;let w:=A 10 u v;let x:=A 20 p3S w;K 39 t (N 0 0 0 20 (U (V (U x))))
abbrev p3W:=A 1 pdO pdO
abbrev pcH:=A 0 pix paL
abbrev pyz:=A 0 pgl pcH
abbrev pyA:=A 0 pcD pyz
abbrev pmQ:=A 0 pbV pyA
abbrev pg6:=A 0 pgJ pxi
abbrev pg7:=A 1 pmQ pg6
abbrev pJp:=A 2 p3W pg7
abbrev pmR:=B 0 pg3 pgq
abbrev pbY:=E 0 ppN pmR
abbrev pJq:=A 1 pbY pbY
abbrev pmS:=A 1 pvS pcs
abbrev pyB:=A 0 pmS pmC
abbrev prC:=A 0 plp pfZ
abbrev pmT:=A 1 pyB prC
abbrev pmU:=B 0 pcy pcy
abbrev pmV:=D 0 paK paK
abbrev pmW:=B 0 pcA pmV
abbrev pyC:=A 0 pmU pmW
abbrev pyD:=B 0 pru pbL
abbrev pmX:=B 0 piz paE
abbrev prD:=A 0 pmX pjt
abbrev pdR:=E 0 pyD prD
abbrev p3X:=A 1 pdR pbY
abbrev pyE:=A 1 pgC pgC
abbrev p3Y:=A 0 pbc p2
abbrev prE:=C 1 p3Y ppO
abbrev pJr:=A 1 pyE prE
abbrev pJs:=A 3 p3X pJr
abbrev pyF:=A 1 pbU prh
abbrev pJt:=A 2 pyF pmT
abbrev p3Z:=A 4 pJs pJt
abbrev prF:=C 0 paf paK
abbrev pmY:=B 0 prF pgA
abbrev pjC:=D 0 paf p5
abbrev pmZ:=B 0 pjC pcD
abbrev pyG:=A 1 pmY pmZ
abbrev pyH:=a 0 pyv p3P
abbrev p30:=A 1 pyG pyH
abbrev prG:=C 1 pji pbi
abbrev pm0:=A 1 pmV prG
abbrev prH:=A 0 pm0 pmC
abbrev pJu:=A 0 pd pd
abbrev pJv:=let i:=O 0 pbE paX;H 0 i pJu
abbrev pJw:=A 1 pJv pjc
abbrev pm1:=D 0 peg pS
abbrev pg8:=E 0 prw pqf
abbrev prI:=F 0 prA pjy
abbrev pg9:=E 0 pI7 prI
abbrev pcI:=E 0 pyD pI9
abbrev p31:=A 1 pg9 pcI
abbrev pyI:=A 2 pdL pdL
abbrev pJx:=B 1 pwJ pmL
abbrev pJy:=Y 3 0 0 pyq (U piz)
abbrev pJz:=B 0 pJy p3o
abbrev prJ:=E 0 pJx pJz
abbrev pha:=E 0 px8 p2K
abbrev p32:=A 1 prJ pha
lemma paD8:Aug 1 4 4 0 9 0 2:=matrix_leaf (by decide)
abbrev paD9:=let i:=A 1 pJw pgJ;let j:=A 3 prH i;let k:=A 4 p30 j;let l:=B 1 pm1 piX;let m:=E 0 l pys;let n:=A 1 m pg8;let o:=A 3 n paP;let p:=A 6 k o;let q:=A 4 p31 pyI;let r:=E 0 paD8 pE;let s:=A 0 peE r;let t:=A 1 pk2 s;let u:=A 1 t pbW;let v:=A 1 u pe5;let w:=A 3 p32 v;let x:=A 6 q w;A 13 p x
abbrev p33:=A 1 pg5 pmQ
abbrev pJA:=A 3 prq p33
abbrev pJB:=A 1 pmS pmS
abbrev pyJ:=A 1 pJB pJd
abbrev p34:=A 0 pl6 pi1
abbrev pjD:=A 0 pbR p34
abbrev pe9:=A 1 pdL pjD
abbrev pJC:=A 3 pyJ pe9
abbrev prK:=C 0 pge pan
abbrev pyK:=B 1 pgv prK
abbrev pm2:=E 0 pyK pJk
abbrev p35:=A 1 pdP pm2
abbrev pyL:=A 1 pqy pqy
abbrev p36:=A 0 pdb pao
abbrev p37:=C 0 pZu prI
abbrev pJD:=C 1 p36 p37
abbrev paEa:=let i:=A 4 pJp pJp;let j:=A 2 pJq pmT;let k:=A 0 pbY pyC;let l:=A 2 k pe4;let m:=A 3 j l;let n:=A 7 i m;let o:=A 9 p3Z p3Z;let p:=A 18 n o;let q:=A 6 pJA pJC;let r:=A 3 pjr pjr;let s:=A 1 pyL pJD;let t:=A 3 p35 s;let u:=A 5 r t;let v:=A 11 q u;let w:=A 23 paD9 v;A 49 p w
lemma paEb:M 3 2 1 0 0 0 3 0 27 0 0:=R (by decide)
lemma paEc:M 3 2 1 0 0 0 3 0 27 0 1:=R (by decide)
lemma paEd:M 4 1 5 0 4 1 0 0 30 0 0:=Q (by decide)
lemma p38:M 1 2 2 0 1 0 1 0 30 1 0:=P (by decide)
lemma paEe:M 1 2 2 0 1 0 1 0 31 1 0:=P (by decide)
lemma paEf:M 1 2 2 0 1 0 1 0 32 1 0:=P (by decide)
lemma paEg:M 1 2 2 0 1 0 1 0 33 1 0:=P (by decide)
abbrev paEh:=let i:=K 1 paEc (N 0 27 0 2 (U (V (U pvK))));let j:=K 1 paEb i;let k:=J 0 j (N 0 27 2 0 (U pd));let l:=K 0 k (N 0 27 0 3 (V (U pbA)));let m:=I 0 p38 paEe;let n:=J 0 m (N 0 30 3 0 pl);let o:=I 0 paEf paEg;let p:=J 0 o (N 0 32 3 0 pl);let q:=I 0 n p;let r:=K 0 q (N 0 30 1 2 (U (V (U paL))));let s:=J 0 paEd r;let t:=I 0 l s;K 0 t (N 0 27 0 5 (U (V pdy)))
lemma paEi:M 2 2 1 0 0 0 2 0 34 0 0:=R (by decide)
lemma paEj:M 2 2 1 0 0 0 2 0 34 0 1:=R (by decide)
lemma paEk:M 2 2 1 0 0 0 2 0 36 0 0:=R (by decide)
lemma paEl:M 2 2 1 0 0 0 2 0 36 0 1:=R (by decide)
lemma paEm:M 1 4 2 0 2 0 2 0 38 0 0:=P (by decide)
lemma paEn:M 2 1 2 0 0 2 0 0 39 0 0:=Q (by decide)
lemma paEo:M 2 1 2 0 0 2 0 0 39 1 0:=Q (by decide)
abbrev paEp:=let i:=K 0 paEi paEj;let j:=K 0 i (N 0 34 0 2 (U pe));let k:=J 1 j (N 0 34 2 0 pii);let l:=K 0 paEk paEl;let m:=J 0 l (N 0 36 2 0 (V pg));let n:=J 0 paEn paEo;let o:=J 0 n (N 0 39 2 0 (V (U pc)));let p:=I 0 paEm o;let q:=J 0 p (N 0 38 4 0 (U (V pbx)));let r:=I 0 m q;let s:=K 0 r (N 0 36 0 2 (U (V (U paa))));let t:=I 0 k s;K 0 t (N 0 34 0 5 (U (V pdE)))
abbrev pyM:=C 1 pgS pqg
abbrev prL:=A 0 pdp pdA
abbrev p39:=let i:=B 1 pH9 pyM;D 0 i prL
abbrev pJE:=D 0 pXP pf1
abbrev pJF:=C 0 pgS pa3
abbrev p4a:=B 0 pJE pJF
abbrev pyN:=let i:=O 0 paF peD;B 0 i pab
abbrev p4b:=A 0 pyN paO
abbrev pJG:=let i:=D 0 p4a p4b;A 1 i pbT
abbrev prM:=A 2 pcF pg7
abbrev pm3:=A 1 pg5 pg6
lemma paEq:M 2 2 1 0 0 0 2 0 41 0 0:=R (by decide)
lemma paEr:M 2 2 1 0 0 0 2 0 41 0 1:=R (by decide)
lemma paEs:M 2 2 1 0 0 0 2 0 43 0 0:=R (by decide)
lemma paEt:M 2 2 1 0 0 0 2 0 43 0 1:=R (by decide)
lemma paEu:M 1 4 2 0 2 0 2 0 45 0 0:=P (by decide)
lemma paEv:M 2 1 2 0 0 2 0 0 46 0 0:=Q (by decide)
lemma paEw:M 2 1 2 0 0 2 0 0 46 1 0:=Q (by decide)
abbrev paEx:=let i:=K 0 paEq paEr;let j:=K 0 i (N 0 41 0 2 pe);let k:=J 1 j (N 0 41 2 0 plQ);let l:=K 0 paEs paEt;let m:=J 0 l (N 0 43 2 0 (V pg));let n:=J 0 paEv paEw;let o:=J 0 n (N 0 46 2 0 (V (U pc)));let p:=I 0 paEu o;let q:=J 0 p (N 0 45 4 0 (U (V pbx)));let r:=I 0 m q;let s:=K 0 r (N 0 43 0 2 (U (V (U paa))));let t:=I 0 k s;K 0 t (N 0 41 0 5 (U (V pjm)))
abbrev p4c:=A 1 prF pbg
abbrev pJH:=A 2 pej p4c
lemma paEy:M 2 2 1 0 0 0 2 0 48 0 0:=R (by decide)
lemma paEz:M 2 2 1 0 0 0 2 0 48 0 1:=R (by decide)
lemma paEA:M 2 2 1 0 0 0 2 0 50 0 0:=R (by decide)
lemma paEB:M 2 2 1 0 0 0 2 0 50 0 1:=R (by decide)
lemma paEC:M 1 4 2 0 2 0 2 0 52 0 0:=P (by decide)
lemma paED:M 2 1 2 0 0 2 0 0 53 0 0:=Q (by decide)
lemma paEE:M 2 1 2 0 0 2 0 0 53 1 0:=Q (by decide)
abbrev paEF:=let i:=K 0 paEy paEz;let j:=K 0 i (N 0 48 0 2 (U pe));let k:=J 1 j (N 0 48 2 0 pii);let l:=K 0 paEA paEB;let m:=J 0 l (N 0 50 2 0 (V pg));let n:=J 0 paED paEE;let o:=J 0 n (N 0 53 2 0 (V (U pc)));let p:=I 0 paEC o;let q:=J 0 p (N 0 52 4 0 (U (V pbx)));let r:=I 0 m q;let s:=K 0 r (N 0 50 0 2 (U (V (U paa))));let t:=I 0 k s;K 0 t (N 0 48 0 5 (U (V pdE)))
abbrev pJI:=A 1 pcI pbr
abbrev pm4:=A 1 pen pgy
abbrev pm5:=B 0 prr prr
abbrev phb:=H 0 pFh pqR
abbrev pyO:=A 0 pm5 phb
abbrev pyP:=C 0 pFy pyO
abbrev pJJ:=let i:=C 0 pap ppC;let j:=C 1 i pyP;A 1 pm4 j
abbrev pJK:=A 3 pJI pJJ
abbrev paEG:=let i:=J 2 paEh (N 0 27 5 0 (U pJB));let j:=J 1 paEp (N 0 34 5 0 (U pbU));let k:=I 2 i j;let l:=A 2 p39 pdK;let m:=A 2 l pJG;let n:=K 5 k (N 0 27 0 10 (U (V (U m))));let o:=A 2 pm3 pJe;let p:=A 5 prM o;let q:=J 10 n (N 0 27 11 0 (U p));let r:=J 2 paEx (N 0 41 5 0 (U pJH));let s:=J 1 paEF (N 0 48 5 0 (U pbU));let t:=I 2 r s;let u:=K 5 t (N 0 41 0 10 (U (V (U pJn))));let v:=A 5 pJK pJK;let w:=J 10 u (N 0 41 11 0 (U v));I 20 q w
abbrev prN:=A 1 peh pa8
abbrev p4d:=C 1 pbd prN
abbrev pjE:=let i:=D 0 ppR pib;B 1 i p4d
abbrev p4e:=let i:=D 1 pjE pjE;let j:=A 2 i prm;let k:=D 0 pgm pgm;let l:=A 1 k pyB;A 1 j l
abbrev pJL:=A 2 paP pmT
abbrev p4f:=A 5 pJL pJL
abbrev p4g:=D 1 piO piO
abbrev p4h:=A 0 pfZ pfZ
abbrev p4i:=let i:=A 3 p4g p3e;let j:=D 0 pq8 pq8;let k:=A 0 j p4h;A 0 i k
abbrev prO:=A 0 pcv pgZ
abbrev pcJ:=C 0 pmI pdq
abbrev pJM:=D 0 pcJ pmw
abbrev p4j:=A 2 pJM pg5
abbrev p4k:=A 5 prM prM
abbrev prP:=Z 2 1 0 (U (V (U pW))) (V pa9)
abbrev pm6:=B 1 pdI prP
abbrev pfa:=E 0 pm6 prD
abbrev pbZ:=E 0 px8 pmR
abbrev p4l:=A 1 pfa pbZ
abbrev pfb:=A 0 pbg pdJ
abbrev p4m:=A 1 pqy pfb
abbrev pjF:=D 0 paZ paG
abbrev p4n:=B 0 pjC pjF
abbrev pJN:=A 1 pe0 p4n
abbrev prQ:=C 1 p36 pJN
abbrev pJO:=A 1 p4m prQ
abbrev p4o:=let i:=A 3 p4l pJO;let j:=A 2 pe4 pe4;A 4 i j
abbrev pJP:=A 2 pe9 pe4
abbrev p4p:=X 2 0 0 (V pgs) pgs
abbrev pJQ:=E 0 pyK p4p
abbrev p4q:=A 1 pg8 pJQ
abbrev prR:=A 0 pgC px6
abbrev p4r:=let i:=A 0 plP p2O;let j:=A 1 i prR;let k:=A 2 p4q j;let l:=A 4 pJP k;A 9 p4o l
abbrev pyQ:=A 1 pJg pi0
abbrev pyR:=A 1 pyQ plp
abbrev pJR:=A 3 pJo pyR
abbrev pyS:=A 1 pcE pcE
abbrev pJS:=A 0 pl4 pgc
abbrev p4s:=A 0 pdh pJS
abbrev pyT:=A 1 pyS p4s
abbrev p4t:=A 3 pJR pyT
abbrev pyU:=A 2 p3R prm
abbrev p4u:=B 1 pI3 prP
abbrev pyV:=E 0 p4u pJz
abbrev p4v:=A 1 pyV pbZ
abbrev p4w:=A 3 p4v pJr
abbrev p4x:=A 0 p3 pbc
abbrev pyW:=let i:=C 1 p4x p37;A 1 i prR
abbrev prS:=A 3 pJI pyW
abbrev paEH:=let i:=A 5 p4e p4e;let j:=A 10 i p4f;let k:=D 0 pqx pqx;let l:=A 1 k prO;let m:=A 3 l p4j;let n:=A 4 p4i m;let o:=A 10 n p4k;let p:=A 19 j o;let q:=K 39 paEG (N 0 27 0 20 (U (V (U p))));let r:=A 18 p4r p4r;let s:=A 3 p3t paP;let t:=A 7 p4t s;let u:=A 3 pyU pcF;let v:=A 6 u p4w;let w:=A 13 t v;let x:=A 5 prS prS;let y:=A 9 x p4o;let z:=A 19 w y;let q18:=A 46 r z;J 82 q (N 0 27 23 0 (U q18))
abbrev p4y:=let i:=C 0 ph5 peO;let j:=A 0 pvq paG;B 1 i j
abbrev pyX:=A 0 pdc pqv
abbrev pJT:=D 0 p4y pyX
abbrev pJU:=let i:=O 0 phY paz;let j:=H 0 i pmr;F 0 pmN j
abbrev phc:=E 0 pyK pJU
abbrev p4z:=A 1 pJT phc
abbrev p4A:=D 0 pdg pdg
abbrev pm7:=B 1 p4A pGc
abbrev pm8:=A 0 paa paa
abbrev p4B:=D 0 pm7 pm8
abbrev pJV:=let i:=Z 2 0 0 (U pe) pe;let j:=D 0 pS pM;G 0 i j
abbrev pm9:=let i:=B 0 p3g pbp;B 0 pJV i
abbrev pna:=E 0 pm6 pm9
abbrev pJW:=A 1 p4B pna
abbrev p4C:=let i:=A 2 p4z p4z;let j:=A 2 pJW pJW;A 4 i j
abbrev p4D:=D 1 pbY pbY
abbrev p4E:=D 1 pdR pdR
abbrev p4F:=B 2 p4D p4E
abbrev pJX:=let i:=D 0 pbA pbA;let j:=C 1 pbF pp3;B 1 i j
abbrev pnb:=A 0 pdc pdc
abbrev p4G:=D 0 pJX pnb
abbrev p4H:=A 1 p4G pcI
abbrev p4I:=A 0 paf pV
abbrev pnc:=B 1 p3K p4I
abbrev p4J:=A 0 pgH paa
abbrev p4K:=D 0 pnc p4J
abbrev p4L:=B 0 p3z pJy
abbrev prT:=E 0 pyv p4L
abbrev p4M:=A 1 prT prT
abbrev pyY:=A 3 p4M prq
abbrev pyZ:=A 1 pbr pbr
abbrev pJY:=A 2 pyZ pjz
abbrev p4N:=let i:=D 0 ppR ppR;B 1 i p2o
abbrev pnd:=E 0 pyi pqf
abbrev pJZ:=let i:=A 0 pqv pqv;let j:=D 0 p4N i;A 1 j pnd
abbrev phd:=E 0 px8 p4L
abbrev p4O:=A 2 pyt pWy
abbrev pJ0:=A 0 pJv pvS
abbrev pJ1:=A 1 pJ0 pJ0
abbrev pJ2:=D 0 pm8 pm8
abbrev p4P:=B 0 pjp pO
abbrev pne:=E 0 p4P p4p
abbrev p4Q:=C 0 pqZ pJk
abbrev phe:=A 0 pmW pmW
abbrev pJ3:=E 0 piW pHa
abbrev phf:=C 0 pcr pam
abbrev pcK:=D 0 pV pV
abbrev phg:=B 0 phf pcK
abbrev prU:=A 1 phg peU
abbrev py0:=D 1 pI8 pbZ
abbrev paEI:=let i:=D 0 pjx pjx;let j:=A 1 i phd;let k:=A 1 pJZ j;let l:=C 2 pqo p4O;let m:=A 2 l pJ1;let n:=A 1 pJ2 pbr;let o:=A 1 m n;let p:=A 5 k o;let q:=D 0 pne p4Q;let r:=D 0 phe pJ3;let s:=B 0 q r;let t:=D 2 prU prv;let u:=B 3 t py0;let v:=A 7 s u;A 8 p v
abbrev py1:=A 0 pdp pdp
abbrev p4R:=let i:=D 0 pmw pmw;A 2 i pJB
abbrev p4S:=A 1 pm2 pm2
abbrev p4T:=A 0 pyN pbO
abbrev p4U:=C 0 pY2 p4T
abbrev p4V:=A 2 p4U p2p
abbrev p4W:=let i:=B 0 pJb pmr;let j:=A 0 pFo pXr;C 0 i j
abbrev paEJ:=let i:=D 0 p4N py1;let j:=A 1 i pfa;let k:=A 1 p39 pbU;let l:=A 2 j k;let m:=A 2 pJZ p4R;let n:=A 4 l m;let o:=A 1 p4V prH;let p:=A 3 p4S o;let q:=A 1 p4W p4W;let r:=A 1 pjs pjs;let s:=A 2 q r;let t:=A 4 p s;A 9 n t
abbrev pcL:=C 0 pb9 pas
abbrev prV:=B 0 pcL pcL
abbrev pnf:=A 0 prV prV
abbrev p4X:=D 0 pnf pnf
abbrev p4Y:=B 0 p4X p4X
abbrev pJ4:=A 1 peU peU
abbrev p4Z:=D 1 pJ4 pbr
abbrev p40:=let i:=D 1 pyV pcI;let j:=B 3 p4Z i;A 6 p4Y j
abbrev p41:=A 1 pcI pcI
abbrev p42:=A 1 pyf pjD
abbrev pjG:=C 0 pcc pE
abbrev p43:=B 0 pJb pjG
abbrev p44:=B 0 pYE plT
abbrev p45:=E 0 p43 p44
abbrev p46:=A 1 p45 p45
abbrev p47:=A 2 p46 prl
abbrev p48:=A 1 pha pha
abbrev pJ5:=A 2 p48 pg7
abbrev prW:=B 0 peS pjl
abbrev prX:=A 0 pae pqK
abbrev p49:=let i:=A 0 prV prW;let j:=A 0 pJQ i;let k:=A 1 prX prX;A 2 j k
abbrev pJ6:=B 2 p4Z p4E
abbrev p5a:=A 5 pJ6 pJ6
abbrev p5b:=A 3 p30 pyx
abbrev p5c:=let i:=A 1 pJ1 pne;let j:=A 3 i pm3;A 6 p5b j
abbrev paEK:=let i:=A 4 p4F p4F;let j:=A 8 p4C i;let k:=A 3 p4H pJj;let l:=A 1 p4K prB;let m:=A 2 l pJG;let n:=A 4 k m;let o:=A 4 pyY pJY;let p:=A 9 n o;let q:=A 18 j p;let r:=A 17 paEI paEJ;let s:=A 33 q r;let t:=A 6 p40 p40;let u:=A 2 p41 p42;let v:=A 4 u p47;let w:=A 3 pJ5 p49;let x:=A 7 v w;let y:=A 15 t x;let z:=A 10 p5a p5a;let q18:=A 12 p5c p5c;let q19:=A 24 z q18;let q20:=A 44 y q19;A 71 s q20
abbrev prY:=D 0 pad pq9
abbrev pJ7:=A 1 pdh pdh
abbrev prZ:=B 1 pbb paf
abbrev pr0:=C 0 prZ pqs
abbrev p5d:=D 0 pr0 pH3
abbrev p5e:=A 2 pIB p2x
abbrev p5f:=let i:=A 2 prY pJ7;let j:=A 2 p5d p5e;A 3 i j
abbrev p5g:=A 1 pi2 pi2
abbrev pjH:=Y 4 0 0 prd (U pgY)
abbrev pr1:=D 0 pvq pbd
abbrev p5h:=B 0 pr1 pgA
abbrev py2:=A 1 pjH p5h
abbrev p5i:=C 1 p3Y py2
abbrev p5j:=A 0 pej pej
abbrev p5k:=A 0 pg6 p5j
abbrev p5l:=A 1 pJD pJD
abbrev p5m:=let i:=A 1 p5g p5i;let j:=A 3 prk i;let k:=A 2 p5k p5l;A 3 j k
abbrev p5n:=let i:=A 6 p5f p5f;A 9 i p5m
abbrev py3:=H 0 pb9 p5
abbrev png:=A 0 py3 peN
abbrev pJ8:=D 0 pgb png
abbrev py4:=A 0 paO paO
abbrev p5o:=D 0 pr0 py4
abbrev p5p:=D 0 pgb pdE
abbrev py5:=A 1 pen pen
abbrev py6:=A 1 py5 prQ
abbrev pJ9:=A 0 pi1 pi7
abbrev pKa:=A 0 pen pJ9
abbrev p5q:=let i:=A 1 pKa pKa;A 2 p5k i
abbrev pdS:=B 0 pji pbf
abbrev pr2:=A 0 pdS paO
abbrev pnh:=H 0 pfV pab
abbrev paEL:=let i:=L 0 pqS pqS;let j:=D 1 pgh pgh;let k:=C 2 i j;let l:=G 0 ppk pic;let m:=F 0 l pnh;let n:=D 0 piD m;let o:=O 0 pgl plH;let p:=O 0 pa0 pjl;let q:=F 0 o p;let r:=D 0 n q;let s:=E 1 plE pgu;let t:=S 0 pnh pnh;let u:=D 0 pgh t;let v:=B 1 s u;let w:=A 3 r v;A 3 k w
abbrev pr3:=A 1 plF pgC
abbrev p5r:=C 1 pIt pra
abbrev pKb:=A 1 pr3 p5r
abbrev pKc:=A 0 pd8 pap
abbrev p5s:=A 0 pgc px2
abbrev pKd:=A 0 pqy p5s
abbrev py7:=let i:=C 1 pKc pHF;A 1 i pKd
abbrev paEM:=let i:=A 2 pJ8 pyS;let j:=A 2 p5o pyE;let k:=A 3 i j;let l:=A 2 p5p pdK;let m:=A 1 plF plF;let n:=A 2 p5d m;let o:=A 3 l n;let p:=A 6 k o;let q:=A 3 pe9 py6;let r:=A 3 q p5q;let s:=A 9 p r;let t:=D 0 pgX pr2;let u:=A 2 t pm4;let v:=A 3 pJG u;let w:=A 5 v paEL;let x:=A 3 pg7 pKb;let y:=A 3 pmT py7;let z:=A 5 x y;let q18:=A 10 w z;A 20 s q18
abbrev p5t:=let i:=A 2 pyL pyL;A 4 pe9 i
abbrev pKe:=let i:=A 7 p5t p5t;A 9 i p5m
abbrev pKf:=A 23 pKe pKe
abbrev py8:=C 1 pKc ppO
abbrev p5u:=A 1 py8 pKa
abbrev pKg:=let i:=A 1 pg9 pbr;A 3 i p5u
abbrev p5v:=A 6 pKg pKg
abbrev p5w:=A 5 p4w pJL
abbrev pKh:=let i:=C 0 pL paz;let j:=E 0 i pdj;C 1 j ppO
abbrev p5x:=A 1 pr3 pKh
abbrev p5y:=let i:=E 0 p4A pFL;let j:=A 0 pen i;A 1 j pKd
abbrev p5z:=A 1 prR prR
abbrev p5A:=A 2 py6 p5z
abbrev p5B:=A 1 pKh p5r
abbrev p5C:=A 2 pyW p5B
abbrev paEN:=let i:=J 82 paD7 (N 0 0 23 0 (U paEa));let j:=I 161 i paEH;let k:=A 21 p5n p5n;let l:=A 41 k paEM;let m:=A 11 p5v p5w;let n:=A 2 p5x p5y;let o:=A 5 n p5A;let p:=A 5 p5C p5C;let q:=A 10 o p;let r:=A 20 m q;let s:=A 43 pKf r;let t:=A 89 l s;let u:=A 172 paEK t;K 310 j (N 0 0 0 40 (U (V (U u))))
lemma paEO:M 2 2 1 0 0 0 2 0 55 0 0:=R (by decide)
lemma paEP:M 2 2 1 0 0 0 2 0 55 0 1:=R (by decide)
lemma paEQ:M 2 2 1 0 0 0 2 0 57 0 0:=R (by decide)
lemma paER:M 2 2 1 0 0 0 2 0 57 0 1:=R (by decide)
lemma paES:M 2 2 1 0 0 0 2 0 59 0 0:=R (by decide)
lemma paET:M 2 2 1 0 0 0 2 0 59 0 1:=R (by decide)
abbrev p5D:=let i:=B 0 pgG pgF;let j:=H 0 pf9 pgF;let k:=G 0 piF piF;let l:=F 0 j k;E 0 i l
lemma paEU:M 2 2 1 0 0 0 2 0 61 0 0:=R (by decide)
lemma paEV:M 2 2 1 0 0 0 2 0 61 0 1:=R (by decide)
lemma paEW:M 2 2 1 0 0 0 2 0 63 0 0:=R (by decide)
lemma paEX:M 2 2 1 0 0 0 2 0 63 0 1:=R (by decide)
lemma paEY:M 2 2 1 0 0 0 2 0 65 0 0:=R (by decide)
lemma paEZ:M 2 2 1 0 0 0 2 0 65 0 1:=R (by decide)
abbrev paE0:=let i:=K 0 paEO paEP;let j:=K 0 i (N 0 55 0 2 (U pc));let k:=J 0 j (N 0 55 2 0 pw);let l:=K 0 paEQ paER;let m:=K 0 l (N 0 57 0 2 (U pc));let n:=K 0 paES paET;let o:=K 0 n (N 0 59 0 2 (U pc));let p:=I 0 m o;let q:=J 0 p (N 0 57 2 0 (U paC));let r:=I 0 k q;let s:=K 0 r (N 0 55 0 4 (U pJa));let t:=J 0 s (N 0 55 5 0 (U p5D));let u:=K 0 paEU paEV;let v:=K 0 u (N 0 61 0 2 (U pc));let w:=J 0 v (N 0 61 2 0 pw);let x:=K 0 paEW paEX;let y:=K 0 x (N 0 63 0 2 (U pc));let z:=K 0 paEY paEZ;let q18:=K 0 z (N 0 65 0 2 (U pc));let q19:=I 0 y q18;let q20:=J 0 q19 (N 0 63 2 0 (U paC));let q21:=I 0 w q20;let q22:=K 0 q21 (N 0 61 0 4 (U pJa));let q23:=J 0 q22 (N 0 61 5 0 (U p5D));I 0 t q23
abbrev pr4:=A 0 paa pdc
abbrev pjI:=B 0 pcu pO
abbrev py9:=D 0 plX paE
abbrev p5E:=F 0 pjy py9
abbrev pKi:=E 0 pjI p5E
abbrev p5F:=let i:=D 0 pr4 pr4;A 0 i pKi
abbrev p5G:=D 0 pJ3 pJ3
abbrev p5H:=B 0 p5G p5G
lemma paE1:M 1 2 4 0 2 2 0 0 67 0 0:=P (by decide)
lemma paE2:M 2 2 1 0 0 0 2 0 68 0 0:=R (by decide)
lemma paE3:M 2 2 1 0 0 0 2 0 68 0 1:=R (by decide)
lemma paE4:M 1 2 4 0 2 2 0 0 70 0 0:=P (by decide)
lemma paE5:M 2 2 1 0 0 0 2 0 71 0 0:=R (by decide)
lemma paE6:M 2 2 1 0 0 0 2 0 71 0 1:=R (by decide)
abbrev paE7:=let i:=K 0 paE2 paE3;let j:=K 0 i (N 0 68 0 2 (U pc));let k:=I 0 paE1 j;let l:=K 0 k (N 0 67 0 4 (U (V (U pbx))));let m:=K 0 paE5 paE6;let n:=K 0 m (N 0 71 0 2 (U pc));let o:=I 0 paE4 n;let p:=K 0 o (N 0 70 0 4 (U (V (U pbx))));let q:=I 0 l p;let r:=J 1 q (N 0 67 2 0 (U (V prF)));let s:=K 1 r (N 0 67 0 5 (U (V pm7)));let t:=A 1 pmY pmY;J 2 s (N 0 67 5 0 (U t))
lemma paE8:M 2 2 1 0 0 0 2 0 73 0 0:=R (by decide)
lemma paE9:M 2 2 1 0 0 0 2 0 73 0 1:=R (by decide)
lemma paFa:M 2 2 1 0 0 0 2 0 75 0 0:=R (by decide)
lemma paFb:M 2 2 1 0 0 0 2 0 75 0 1:=R (by decide)
lemma paFc:M 3 2 1 0 0 0 3 0 77 0 0:=R (by decide)
lemma paFd:M 3 2 1 0 0 0 3 0 77 0 1:=R (by decide)
abbrev paFe:=let i:=K 0 paE8 paE9;let j:=K 0 i (N 0 73 0 2 pf);let k:=J 1 j (N 0 73 2 0 pmc);let l:=K 0 paFa paFb;let m:=K 0 l (N 0 75 0 2 pe);let n:=K 0 paFc paFd;let o:=K 0 n (N 0 77 0 2 (U pi));let p:=I 0 m o;let q:=J 0 p (N 0 75 2 0 (U pdp));let r:=I 0 k q;let s:=K 1 r (N 0 73 0 5 (U (V pcJ)));let t:=A 1 pyQ pcE;J 3 s (N 0 73 5 0 (U t))
abbrev pKj:=G 1 pZZ p3M
abbrev pza:=A 0 ph4 pdk
abbrev pKk:=C 0 pKj pza
abbrev pKl:=C 1 pdg pxg
abbrev p5I:=let i:=A 1 pcr pcr;B 1 i pKl
abbrev p5J:=C 0 pa8 pY
abbrev pzb:=E 1 pbD pfT
abbrev p5K:=let i:=L 0 paT paT;G 0 pIy i
abbrev p5L:=O 0 phY p0
abbrev pb0:=E 0 p0 pag
abbrev pzc:=let i:=H 0 p5L pb0;F 0 p5K i
abbrev phh:=D 0 pbH pm
abbrev p5M:=let i:=B 1 pmL phh;C 0 i pFA
abbrev paFf:=let i:=B 0 pjF pcD;let j:=A 0 p5I i;let k:=B 1 p5J pzb;let l:=C 0 k pzc;let m:=A 2 j l;let n:=A 1 pwu pdh;let o:=A 2 n pdL;let p:=A 5 m o;let q:=A 2 p5M p5M;let r:=A 2 pmh pwu;let s:=A 2 pyR r;let t:=A 5 q s;A 9 p t
abbrev paFg:=let i:=A 0 p5F p5F;let j:=K 0 paE0 (N 0 55 0 10 (U (V (U i))));let k:=A 0 p5H p5H;let l:=J 0 j (N 0 55 11 0 (U k));let m:=I 5 paE7 paFe;let n:=A 1 prZ prZ;let o:=D 2 pm8 n;let p:=A 2 o pJ4;let q:=D 2 pmw pKk;let r:=A 3 q pyR;let s:=A 5 p r;let t:=K 9 m (N 0 67 0 10 (U (V (U s))));let u:=J 19 t (N 0 67 11 0 (U paFf));I 37 l u
abbrev pKm:=D 0 pdO pyC
abbrev pr5:=A 1 pmZ phg
abbrev p5N:=D 2 pr5 pg9
abbrev pjJ:=B 0 pjH pe0
abbrev pKn:=E 0 pJx pjJ
abbrev pzd:=B 0 pqX pmV
abbrev p5O:=D 1 prU pbY
abbrev pKo:=let i:=D 1 pfa pfa;B 2 p5O i
abbrev p5P:=D 1 prJ pdR
abbrev p5Q:=B 3 p5O p5P
abbrev pr6:=E 0 p4u prI
abbrev p5R:=A 1 pr6 pdR
abbrev pKp:=A 2 pyd pJ7
abbrev pni:=A 1 phg phg
abbrev p5S:=A 1 pni phd
abbrev pKq:=A 4 p5S pyU
abbrev p5T:=let i:=B 3 py0 py0;A 6 p4Y i
abbrev p5U:=A 0 pdO pKi
abbrev pnj:=A 1 pe5 pe5
abbrev p5V:=A 1 phc phc
abbrev paFh:=let i:=A 5 pKo pKo;let j:=A 6 p5Q p5Q;let k:=A 12 i j;let l:=A 2 pr6 pr6;let m:=A 4 l pyI;let n:=A 4 p5R pKp;let o:=A 7 m n;let p:=A 7 pKq pKq;let q:=A 14 o p;let r:=A 29 k q;let s:=A 6 p5T p5T;let t:=A 2 p5U pnj;let u:=A 3 pJp t;let v:=A 1 pg6 pg6;let w:=A 2 p5V v;let x:=A 0 phc pnf;let y:=A 1 pe5 p3O;let z:=A 2 x y;let q18:=A 3 w z;let q19:=A 7 u q18;let q20:=A 14 s q19;A 26 r q20
lemma paFi:M 1 2 4 0 2 2 0 0 80 0 0:=P (by decide)
lemma paFj:M 2 2 1 0 0 0 2 0 81 0 0:=R (by decide)
lemma paFk:M 2 2 1 0 0 0 2 0 81 0 1:=R (by decide)
lemma paFl:M 2 2 1 0 0 0 2 0 83 0 0:=R (by decide)
lemma paFm:M 2 2 1 0 0 0 2 0 83 0 1:=R (by decide)
lemma paFn:M 2 2 1 0 0 0 2 0 85 0 0:=R (by decide)
lemma paFo:M 2 2 1 0 0 0 2 0 85 0 1:=R (by decide)
abbrev paFp:=let i:=K 0 paFj paFk;let j:=K 0 i (N 0 81 0 2 (U pc));let k:=I 0 paFi j;let l:=J 0 k (N 0 80 2 0 (U pm));let m:=K 0 paFl paFm;let n:=K 0 m (N 0 83 0 2 (U pc));let o:=K 0 paFn paFo;let p:=K 0 o (N 0 85 0 2 (U pc));let q:=I 0 n p;let r:=J 0 q (N 0 83 2 0 (U paC));let s:=I 0 l r;let t:=A 0 pvX pf8;K 0 s (N 0 80 0 4 (U (V t)))
abbrev pnk:=A 0 pxT pbc
abbrev pze:=B 0 piF piF
abbrev p5W:=A 0 pze pgw
abbrev p5X:=C 0 pnk p5W
lemma paFq:M 2 2 1 0 0 0 2 0 87 0 0:=R (by decide)
lemma paFr:M 2 2 1 0 0 0 2 0 87 0 1:=R (by decide)
lemma paFs:M 2 2 1 0 0 0 2 0 89 0 0:=R (by decide)
lemma paFt:M 2 2 1 0 0 0 2 0 89 0 1:=R (by decide)
lemma paFu:M 2 2 1 0 0 0 2 0 91 0 0:=R (by decide)
lemma paFv:M 2 2 1 0 0 0 2 0 91 0 1:=R (by decide)
lemma paFw:M 2 2 1 0 0 0 2 0 93 0 0:=R (by decide)
lemma paFx:M 2 2 1 0 0 0 2 0 93 0 1:=R (by decide)
abbrev paFy:=let i:=K 0 paFq paFr;let j:=K 0 i (N 0 87 0 2 (U pe));let k:=J 0 j (N 0 87 2 0 pb9);let l:=K 0 paFs paFt;let m:=K 0 l (N 0 89 0 2 (U pf));let n:=J 0 m (N 0 89 2 0 pfV);let o:=I 0 k n;let p:=K 0 paFu paFv;let q:=K 0 paFw paFx;let r:=I 0 p q;let s:=K 0 r (N 0 91 0 2 (U (V pb5)));let t:=J 0 s (N 0 91 2 0 (U pdn));I 0 o t
abbrev p5Y:=A 0 plh pap
abbrev p5Z:=C 0 p5Y pGG
abbrev p50:=let i:=A 1 p5Z p5Z;A 2 pjz i
lemma paFz:M 2 2 1 0 0 0 2 0 95 0 0:=R (by decide)
lemma paFA:M 2 2 1 0 0 0 2 0 95 0 1:=R (by decide)
lemma paFB:M 2 2 1 0 0 0 2 0 97 0 0:=R (by decide)
lemma paFC:M 2 2 1 0 0 0 2 0 97 0 1:=R (by decide)
lemma paFD:M 3 2 1 0 0 0 3 0 99 0 0:=R (by decide)
lemma paFE:M 3 2 1 0 0 0 3 0 99 0 1:=R (by decide)
lemma paFF:M 3 2 1 0 0 0 3 0 102 0 0:=R (by decide)
lemma paFG:M 3 2 1 0 0 0 3 0 102 0 1:=R (by decide)
lemma paFH:M 2 1 2 0 0 2 0 0 105 0 0:=Q (by decide)
lemma paFI:M 2 1 2 0 0 2 0 0 105 1 0:=Q (by decide)
lemma paFJ:M 3 2 1 0 0 0 3 0 107 0 0:=R (by decide)
lemma paFK:M 3 2 1 0 0 0 3 0 107 0 1:=R (by decide)
abbrev pcM:=C 0 prZ pa5
abbrev p51:=A 1 piK piK
abbrev paFL:=let i:=K 0 paFz paFA;let j:=K 0 i (N 0 95 0 2 pf);let k:=J 1 j (N 0 95 2 0 pmc);let l:=K 0 paFB paFC;let m:=J 0 l (N 0 97 2 0 (V pg));let n:=K 0 paFD paFE;let o:=J 0 n (N 0 99 2 0 (U (V (U po))));let p:=I 0 m o;let q:=K 0 p (N 0 97 0 2 (V (U pdk)));let r:=I 0 k q;let s:=K 0 r (N 0 95 0 5 (U (V pdy)));let t:=J 2 s (N 0 95 5 0 (U pyh));let u:=K 0 paFF paFG;let v:=K 0 u (N 0 102 0 2 (U pi));let w:=J 1 v (N 0 102 2 0 (U paf));let x:=J 0 paFH paFI;let y:=K 0 x (N 0 105 0 2 pA);let z:=K 0 paFJ paFK;let q18:=K 0 z (N 0 107 0 2 (U pca));let q19:=I 0 y q18;let q20:=J 0 q19 (N 0 105 2 0 (U pbO));let q21:=I 0 w q20;let q22:=K 1 q21 (N 0 102 0 5 (U (V pcM)));let q23:=J 2 q22 (N 0 102 5 0 (U p51));I 4 t q23
abbrev phi:=A 0 pFt pdk
abbrev pdT:=C 0 pmI phi
abbrev pzf:=let i:=D 0 pdT pdy;A 2 i pyh
abbrev pKr:=W 0 pfX pao
abbrev p52:=let i:=A 1 pjw pgR;let j:=C 2 pKr i;let k:=A 2 j pyE;A 5 prx k
abbrev paFM:=let i:=J 0 paFp (N 0 80 5 0 (U p5X));let j:=K 0 paFy (N 0 87 0 5 (U (V pqA)));let k:=J 1 j (N 0 87 5 0 (U pGQ));let l:=I 1 i k;let m:=D 0 pjm pHD;let n:=A 1 m pIX;let o:=A 1 p5o prE;let p:=A 2 n o;let q:=K 3 l (N 0 80 0 10 (U (V (U p))));let r:=A 4 p50 p50;let s:=J 8 q (N 0 80 11 0 (U r));let t:=D 1 pcM pcM;let u:=A 2 t p51;let v:=A 4 pzf u;let w:=K 7 paFL (N 0 95 0 10 (U (V (U v))));let x:=A 9 p52 p52;let y:=J 18 w (N 0 95 11 0 (U x));I 32 s y
abbrev pzg:=A 0 paO paw
abbrev p53:=let i:=A 1 pm0 pmS;A 2 i pdK
abbrev pzh:=C 1 pKc py2
abbrev paFN:=let i:=A 0 pe2 pek;let j:=D 0 pct i;let k:=A 2 j pm4;let l:=A 3 p4R k;let m:=A 1 prY prO;let n:=D 0 pi3 pzg;let o:=A 1 n prQ;let p:=A 2 m o;let q:=A 4 l p;let r:=A 2 pzh pzh;let s:=A 4 p53 r;let t:=A 3 pe4 py6;let u:=A 5 s t;A 13 q u
abbrev phj:=A 1 pcK pjv
abbrev p54:=A 1 phj pdh
abbrev p55:=let i:=A 0 pl9 pxd;let j:=A 2 i p54;let k:=D 0 pi3 pqA;let l:=A 1 pID pID;let m:=A 2 k l;A 3 j m
abbrev p56:=A 6 p55 p55
abbrev phk:=A 1 pcy pjn
abbrev pnl:=A 1 phk pae
abbrev pzi:=A 0 pcq pxi
abbrev p57:=A 1 pnl pzi
abbrev pjK:=A 0 pgg pal
abbrev p58:=C 0 pjK pro
abbrev p59:=A 0 pbT p58
abbrev pKs:=let i:=A 0 pgx pgx;A 0 pgC i
abbrev p6a:=let i:=C 1 pKr pyP;A 1 i pKs
abbrev pKt:=A 3 p6a pKb
abbrev pKu:=A 2 py5 p4m
abbrev paFO:=let i:=A 10 p5w p4k;let j:=A 2 pm4 pm4;let k:=A 3 j pKb;let l:=A 7 p5A k;let m:=A 4 pKu pKu;let n:=A 8 pKt m;let o:=A 14 l n;let p:=A 26 i o;let q:=A 2 py8 py8;let r:=A 4 prx q;let s:=A 3 pyF py7;let t:=A 5 r s;let u:=A 1 prQ prQ;let v:=A 2 pnj u;let w:=A 2 pe4 p5z;let x:=A 4 v w;let y:=A 8 t x;let z:=A 23 y pKe;A 44 p z
abbrev paFP:=let i:=B 1 pKm pKm;let j:=A 1 pzd pzd;let k:=D 2 pKn j;let l:=B 4 p5N k;let m:=A 8 i l;let n:=A 10 p4C m;let o:=A 19 n p3S;let p:=K 37 paFg (N 0 55 0 20 (U (V (U o))));let q:=J 77 p (N 0 55 23 0 (U paFh));let r:=A 0 peQ pal;let s:=C 1 r pra;let t:=A 1 pyE s;let u:=A 3 p57 t;let v:=A 1 prE prE;let w:=A 2 p59 v;let x:=A 3 u w;let y:=A 9 p56 x;let z:=A 21 paFN y;let q18:=K 43 paFM (N 0 80 0 20 (U (V (U z))));let q19:=J 91 q18 (N 0 80 23 0 (U paFO));I 178 q q19
abbrev pzj:=X 8 0 0 pe6 (V pe6)
abbrev pzk:=E 0 prs pzj
abbrev p6b:=let i:=A 1 p4K pzk;A 2 pJZ i
abbrev pKv:=A 0 prW prW
abbrev p6c:=E 0 pjI pHa
abbrev p6d:=D 2 pg9 pg9
abbrev p6e:=let i:=D 0 piO pq9;A 1 i pbT
abbrev p6f:=let i:=A 1 pI6 pnd;A 2 i p6e
abbrev pKw:=A 1 pg8 pg8
abbrev pKx:=A 2 pKw pe4
abbrev paFQ:=let i:=L 0 paD pqw;let j:=O 1 pao pgR;let k:=D 1 i j;let l:=A 2 k p2e;let m:=A 3 p6b l;let n:=D 0 phc pKv;let o:=D 0 pdO p6c;let p:=B 1 n o;let q:=B 4 p6d p6d;let r:=A 8 p q;let s:=A 10 m r;let t:=A 4 p6f p6f;let u:=A 4 pKx pKx;let v:=A 8 t u;A 16 s v
abbrev pKy:=D 0 pcp pcp
abbrev pzl:=B 0 pwQ pKy
abbrev pKz:=B 0 pm1 pzl
abbrev p6g:=A 0 pdM pdM
abbrev pjL:=let i:=D 0 pb9 pb9;B 1 i pya
abbrev p6h:=D 0 pjL pjx
abbrev p6i:=H 0 pmO pbq
abbrev p6j:=F 0 pJV p6i
abbrev p6k:=a 0 pyv p6j
abbrev pfc:=B 0 pil pb5
abbrev phl:=A 0 pI pfc
abbrev pKA:=B 0 pgv phl
abbrev pr7:=E 0 pKA p5E
abbrev paFR:=let i:=A 0 pgz p6g;let j:=X 3 0 0 (V pmN) i;let k:=E 0 pKz j;let l:=A 1 pJT k;let m:=C 1 p6h p6k;let n:=A 2 l m;let o:=A 2 pI6 pJ1;let p:=A 0 pJ2 phe;let q:=A 0 o p;let r:=A 3 n q;let s:=D 0 pbr pnf;let t:=D 0 pr7 pr7;let u:=B 0 s t;let v:=D 2 pyV pyV;let w:=B 3 v p5P;let x:=A 7 u w;A 8 r x
abbrev p6l:=let i:=A 1 pJM pmQ;A 2 pJW i
abbrev p6m:=A 3 pJq paP
abbrev pKB:=A 1 pbZ pbZ
abbrev pKC:=A 2 pKB prn
abbrev p6n:=D 1 pm2 pm2
abbrev p6o:=let i:=D 0 pcI pKi;B 1 p6n i
abbrev p6p:=let i:=D 1 pbY pnd;let j:=D 0 pg8 phe;let k:=B 1 i j;A 3 p6o k
abbrev p6q:=A 1 pdP pdP
abbrev pKD:=A 3 p6q pyT
abbrev pzm:=let i:=C 1 pim p3c;let j:=A 1 i pyB;A 3 p5V j
abbrev pzn:=D 1 pbZ pg8
abbrev p6r:=B 1 pzn pKm
abbrev p6s:=B 2 pzn pzn
abbrev pKE:=A 1 pfa pfa
abbrev p6t:=A 3 pKE pjr
abbrev pzo:=B 0 pGm pgg
abbrev pr8:=A 1 piY pbE
abbrev p6u:=let i:=W 2 pY pr8;B 2 pGm i
abbrev p6v:=let i:=A 0 pGb pzo;let j:=A 2 p1Q p6u;let k:=A 2 i j;A 1 k pJo
abbrev paFS:=let i:=A 6 p6p p6p;let j:=A 3 pbT pyR;let k:=A 4 p46 j;let l:=A 5 k pjA;let m:=A 5 pKD pzm;let n:=A 10 l m;let o:=A 21 i n;let p:=A 3 p6r p6o;let q:=D 1 pdP pdP;let r:=B 2 p6n q;let s:=A 4 p6s r;let t:=A 8 p s;let u:=A 4 p6t pKx;let v:=A 3 pKB pe9;let w:=A 0 pne pKv;let x:=A 3 w p6v;let y:=A 4 v x;let z:=A 9 u y;let q18:=A 18 t z;A 32 o q18
abbrev p6w:=let i:=D 0 pgT pxd;A 2 i pnl
abbrev pKF:=A 0 paw paw
abbrev p6x:=A 1 pJM pg6
abbrev p6y:=D 0 peT pY8
abbrev pKG:=let i:=A 3 pcF p6a;let j:=A 3 paP py7;A 6 i j
abbrev p6z:=let i:=C 0 p0x pqs;let j:=D 0 i pKF;let k:=A 2 j pr3;let l:=A 3 p6w k;let m:=A 2 p6y pr3;let n:=A 3 p6x m;let o:=A 5 l n;A 12 o pKG
abbrev p6A:=A 23 p6z p6z
abbrev p6B:=A 12 pKG pKG
abbrev p6C:=A 24 p6B p6B
abbrev p6D:=let i:=A 0 pmW prV;D 0 pbY i
abbrev p6E:=D 0 pdR pr7
abbrev pKH:=D 2 prJ prJ
abbrev p6F:=C 0 pf pH
abbrev pKI:=let i:=D 0 p6F p6F;B 1 i pya
abbrev pKJ:=C 0 pjw pmR
abbrev pcN:=A 0 pdp paw
abbrev pKK:=D 0 pjE pcN
abbrev p6G:=E 1 pqo p3L
abbrev p6H:=A 1 p6G phc
abbrev paFT:=let i:=D 0 pKI pjx;let j:=A 1 i pKJ;let k:=A 2 pKK p4V;let l:=A 3 j k;let m:=C 0 pgT pZr;let n:=A 1 m p4s;let o:=A 2 p6H n;let p:=A 4 l o;let q:=D 1 pna pna;let r:=A 1 pIT pyf;let s:=A 3 q r;let t:=A 2 pKE p3k;let u:=A 4 s t;A 9 p u
abbrev pjM:=B 1 pyt ppZ
abbrev pKL:=let i:=D 0 pjM pr4;A 1 i pbZ
abbrev p6I:=D 0 pnb pnb
abbrev p6J:=A 1 p6I pne
abbrev p6K:=let i:=D 1 prv pbY;B 2 i pzn
abbrev pKM:=B 0 pmK pg3
abbrev p6L:=let i:=C 0 pjw pKM;let j:=A 1 p4B i;A 2 j p6x
abbrev pr9:=E 0 prt pE
abbrev p6M:=B 1 pgv pr9
abbrev p6N:=A 1 pdR pdR
abbrev p6O:=A 3 p6N pyx
abbrev pKN:=let i:=A 1 pnd pnd;A 2 i pmT
abbrev paFU:=let i:=A 2 pKL pKL;let j:=A 1 p6H p6J;let k:=A 3 i j;let l:=A 5 p6K p6K;let m:=A 10 k l;let n:=C 0 p6M pry;let o:=A 1 p6G n;let p:=L 0 pgH pvz;let q:=O 0 pcd pf8;let r:=B 0 p q;let s:=A 0 pyk pqK;let t:=A 2 r s;let u:=A 2 o t;let v:=A 4 p6L u;let w:=A 4 p6O pKN;let x:=A 9 v w;A 17 m x
abbrev pKO:=B 0 pbL pcz
abbrev pnm:=let i:=G 0 pZt pWx;B 0 i pqZ
abbrev p6P:=D 0 pyC p6c
abbrev pzp:=D 1 pg9 pha
abbrev pKP:=B 3 pzp pzp
abbrev paFV:=let i:=C 0 pKO pnm;let j:=D 0 i pKv;let k:=B 0 j p6P;let l:=A 6 k pKP;let m:=C 0 pqZ pnm;let n:=D 0 pJQ m;let o:=B 0 n p6P;let p:=D 2 pni pI8;let q:=B 3 p pzp;let r:=A 7 o q;let s:=A 8 l r;let t:=A 1 prH pg2;let u:=A 2 pKE t;let v:=A 4 u pKN;let w:=A 1 pne pne;let x:=A 1 prC prC;let y:=A 2 w x;let z:=A 4 pKC y;let q18:=A 8 v z;A 16 s q18
abbrev pzq:=let i:=D 1 phd pdP;B 2 pzp i
abbrev pKQ:=A 1 pr5 prT
abbrev p6Q:=let i:=A 1 pqY pqY;let j:=A 1 i pbr;A 3 j p3s
abbrev pjN:=Z 4 0 0 (U pn) pn
abbrev phm:=G 0 pdx pjN
abbrev pKR:=F 0 pmu phm
abbrev psa:=E 0 pJx pKR
abbrev pKS:=A 1 prU pha
abbrev p6R:=A 3 pKS pyJ
abbrev p6S:=let i:=A 1 psa pna;let j:=A 1 pyd prO;let k:=A 3 i j;A 6 k p6R
abbrev paFW:=let i:=A 1 pJT pdO;let j:=D 0 prz prz;let k:=A 1 j prB;let l:=A 1 i k;let m:=A 3 p6b l;let n:=B 1 p6D p6E;let o:=B 4 pKH pKH;let p:=A 8 n o;let q:=A 10 m p;let r:=A 18 q paFT;let s:=A 34 r paFU;let t:=A 5 pzq pzq;let u:=A 6 pKP pKP;let v:=A 12 t u;let w:=A 4 pKQ pyI;let x:=A 6 w p6Q;let y:=A 12 x p6S;let z:=A 25 v y;let q18:=A 47 paFV z;A 77 s q18
abbrev p6T:=D 0 pjE pIP
abbrev pKT:=A 1 p3N pe5
abbrev pKU:=let i:=D 0 pf2 pa2;let j:=E 0 pbD pO;B 0 i j
abbrev pjO:=A 0 ppA pa3
abbrev pKV:=C 0 pf1 pda
abbrev p6U:=A 0 pjO pKV
abbrev p6V:=A 3 pyJ py6
abbrev p6W:=let i:=D 0 peH pjm;A 1 i pg2
abbrev p6X:=let i:=D 0 pgK pqx;A 1 i pyp
abbrev p6Y:=A 0 pe2 pe2
abbrev p6Z:=A 0 paq pbz
abbrev pKW:=C 1 p6Z pyP
abbrev p60:=let i:=A 1 plP pi2;A 1 i prE
abbrev paFX:=let i:=A 0 pek peB;let j:=D 0 pdF i;let k:=A 2 j py5;let l:=A 3 p6W k;let m:=D 0 peJ p6Y;let n:=A 1 m p5i;let o:=A 2 p6X n;let p:=A 4 l o;let q:=A 2 pKW pKW;let r:=A 4 pyI q;let s:=A 3 pyF p60;let t:=A 5 r s;A 13 p t
abbrev p61:=let i:=A 2 pyk pyk;let j:=A 4 p6T i;let k:=D 0 pxY pxY;let l:=C 1 pIt pHb;let m:=A 1 k l;let n:=A 1 j m;let o:=C 1 pKU p6U;let p:=A 2 o pyL;let q:=A 3 pKT p;let r:=A 5 n q;let s:=A 6 p6V p6V;let t:=A 12 r s;A 22 t paFX
abbrev pKX:=A 3 p35 p5u
abbrev p62:=A 5 pKX pKX
abbrev p63:=let i:=A 3 p32 pJO;let j:=A 2 pyJ prn;let k:=A 5 i j;let l:=A 10 k p62;let m:=A 3 p60 py7;let n:=A 3 pJJ pyW;let o:=A 6 m n;let p:=A 6 pKt pKt;let q:=A 12 o p;A 24 l q
abbrev p64:=let i:=B 1 p3I pH4;let j:=D 0 i prz;let k:=A 2 j pni;A 3 k pzf
abbrev p65:=let i:=A 1 p6I pnd;let j:=A 1 p6y pKh;A 2 i j
abbrev pjP:=D 1 pai paA
abbrev pzr:=C 0 pjP pcH
abbrev pKY:=A 1 pjq pzr
abbrev p66:=A 0 pvS px2
abbrev p67:=let i:=A 0 pKY p66;A 1 i prX
abbrev p68:=A 1 p67 p59
abbrev pKZ:=B 1 pqX pqX
abbrev p69:=D 0 pee pee
abbrev p7a:=C 0 p69 pwF
abbrev pK0:=A 1 pgq p6M
abbrev p7b:=C 1 pqK pK0
abbrev pzs:=X 6 0 0 phm (V pmu)
abbrev p7c:=B 0 phf pjq
abbrev p7d:=F 0 pmv pmv
abbrev psb:=let i:=A 1 pJv pcs;C 0 i pro
abbrev paFY:=let i:=A 2 p4H pKT;let j:=D 2 pm8 p4O;let k:=E 0 pKZ pqf;let l:=B 2 j k;let m:=D 0 pdy p7a;let n:=B 1 m p7b;let o:=A 1 l n;let p:=C 5 i o;let q:=A 2 p3W p67;let r:=E 0 phg pzs;let s:=E 0 p7c p7d;let t:=A 1 r s;let u:=D 1 pI2 pwJ;let v:=B 0 u ppM;let w:=E 1 pjB v;let x:=A 1 psb w;let y:=A 3 t x;let z:=A 5 q y;A 9 p z
abbrev pfd:=A 0 pqg pdf
abbrev psc:=A 1 pgA pfd
abbrev pzt:=A 0 pI0 pkX
abbrev pcO:=E 0 pzt pk
abbrev pK1:=H 1 pmO pcO
abbrev pK2:=let i:=A 1 pe7 pK1;C 1 pae i
abbrev p7e:=let i:=D 1 pq9 psc;B 2 i pK2
abbrev phn:=A 0 pbO paO
abbrev pnn:=C 0 pbA paY
abbrev pzu:=A 1 pnn pjO
abbrev p7f:=A 1 pg3 pgR
abbrev pK3:=C 1 pcE p7f
abbrev pjQ:=G 0 prd prd
abbrev p7g:=B 0 phh pdG
abbrev pzv:=A 1 pjQ p7g
abbrev pK4:=C 1 pcx pzv
abbrev pK5:=A 1 pK4 p3y
abbrev paFZ:=let i:=A 1 pJi pjD;let j:=A 2 p4g pmE;let k:=A 4 i j;let l:=D 1 phn pzu;let m:=B 2 l pK3;let n:=A 3 p7e m;let o:=C 6 k n;let p:=A 1 pzi pzi;let q:=A 2 p pnj;let r:=A 2 pK5 pK5;let s:=A 4 q r;let t:=A 8 o s;A 20 paFY t
abbrev pzw:=A 3 pKw pe9
abbrev p7h:=A 5 pzw pzw
abbrev p7i:=A 1 pdO phc
abbrev p7j:=A 3 p7i p5x
abbrev pK6:=A 5 pJs p7j
abbrev p7k:=A 3 p48 pcF
abbrev p7l:=E 0 phg pnm
abbrev p7m:=let i:=D 1 pXq p5J;B 0 i pdd
abbrev pzx:=E 1 pip p7m
abbrev p7n:=let i:=A 1 p7l p7l;let j:=A 2 pzx pzx;let k:=A 4 i j;A 6 p7k k
abbrev p7o:=let i:=C 0 pcv pwd;A 1 psb i
abbrev p7p:=C 1 pcx pJc
abbrev pho:=B 0 pgv par
abbrev paF0:=let i:=A 11 p7n p7n;let j:=A 4 pnj pJR;let k:=A 3 p7o p7o;let l:=A 6 j k;let m:=A 1 pym pym;let n:=A 1 p7p p7p;let o:=C 1 pgZ prf;let p:=A 0 pFz pho;let q:=C 0 pJS p;let r:=A 0 o q;let s:=A 1 n r;let t:=A 3 m s;let u:=A 5 l t;A 17 i u
abbrev paF1:=let i:=A 6 p64 p64;let j:=A 4 p3F pyU;let k:=A 3 pKQ prk;let l:=A 6 j k;let m:=A 13 i l;let n:=A 3 p65 p65;let o:=A 3 p68 p68;let p:=A 6 n o;let q:=A 12 m p;let r:=A 38 q paFZ;let s:=A 10 p7h p7h;let t:=A 10 pK6 pK6;let u:=A 20 s t;let v:=A 39 u paF0;A 79 r v
abbrev p7q:=C 0 pbD pxN
abbrev p7r:=A 1 p5p pbU
abbrev psd:=A 1 pr6 pbY
abbrev pzy:=let i:=L 1 pp pfQ;G 1 i pmc
abbrev p7s:=C 0 pzy pza
abbrev pK7:=let i:=D 2 pdy p7s;A 2 i pri
abbrev p7t:=D 0 pcN pIP
abbrev pK8:=let i:=A 1 pqT paf;let j:=A 0 i pi7;let k:=A 0 j pcx;A 3 p7t k
abbrev paF2:=let i:=B 0 pdv p7q;let j:=A 0 peI i;let k:=D 0 j pdE;let l:=A 2 k pdL;let m:=A 2 l p7r;let n:=A 5 m p4i;let o:=A 3 psd pyW;let p:=A 5 o prM;let q:=A 11 n p;let r:=C 0 pvu pwk;let s:=A 0 p3T r;let t:=A 4 s pK7;let u:=A 3 pK8 p6w;let v:=A 6 t u;let w:=A 10 v p62;A 20 q w
abbrev php:=A 0 pbG peN
abbrev pzz:=D 0 pad php
abbrev pK9:=A 1 pnn pcn
abbrev p7u:=A 0 pGA ph8
abbrev pLa:=A 0 pbG pbO
abbrev p7v:=C 0 pek pxm
abbrev p7w:=A 1 pex pgh
abbrev pse:=E 0 plG pnm
abbrev paF3:=let i:=A 1 pKK pg2;let j:=A 0 pK9 p7u;let k:=A 1 pzz j;let l:=A 2 i k;let m:=O 0 pxm pm8;let n:=O 1 pLa pwY;let o:=H 1 m n;let p:=C 1 pw3 pKI;let q:=D 2 p7v p;let r:=C 0 p7w pse;let s:=B 2 q r;let t:=A 4 o s;C 5 l t
abbrev p7x:=A 1 pJ7 prO
abbrev pLb:=A 1 p6T prC
abbrev psf:=A 0 pdk pdk
abbrev psg:=A 0 pbG pbG
abbrev phq:=B 1 pdv pik
abbrev pLc:=A 0 ph4 pc5
abbrev p7y:=C 0 pfd psf
abbrev p7z:=C 0 pgq pmR
abbrev p7A:=C 1 pmH pK0
abbrev paF4:=let i:=D 2 pm pIU;let j:=B 1 i pyo;let k:=A 3 pze j;let l:=C 3 pnk k;let m:=A 0 pcx pcx;let n:=A 0 l m;let o:=A 3 pcF n;let p:=B 0 pdx pdx;let q:=A 2 p p3n;let r:=C 2 pmS q;let s:=A 2 r pzx;let t:=A 1 p7A p7A;let u:=A 2 s t;A 7 o u
abbrev paF5:=let i:=A 3 p7x pcF;let j:=A 2 pK3 pK3;let k:=B 1 phh phh;let l:=A 2 pe0 k;let m:=C 2 pej l;let n:=C 1 pxi pI4;let o:=A 1 m n;let p:=A 3 j o;let q:=A 7 i p;let r:=A 13 paF3 q;let s:=A 2 pLb pLb;let t:=L 0 phi psf;let u:=O 1 psg pgu;let v:=H 1 t u;let w:=C 0 phq pLc;let x:=D 1 w p7y;let y:=A 1 pcs pjL;let z:=C 0 y p7z;let q18:=B 2 x z;let q19:=A 4 v q18;let q20:=C 5 s q19;let q21:=A 13 q20 paF4;A 22 r q21
abbrev pLd:=A 3 prx pe9
abbrev pLe:=A 4 psd pKu
abbrev pLf:=C 1 pcq pI4
abbrev pzA:=C 1 pfZ p7f
abbrev p7B:=A 1 pzA pzA
abbrev p7C:=A 1 pjQ pK1
abbrev p7D:=A 1 pmK pmP
abbrev pzB:=let i:=C 1 pej p7C;let j:=C 1 pvP p7D;A 1 i j
abbrev p7E:=E 1 piL p7m
abbrev paF6:=let i:=A 2 pLf pLf;let j:=A 2 psb psb;let k:=A 4 i j;let l:=A 8 pLe k;let m:=A 2 prn prn;let n:=A 2 p7B p7B;let o:=A 4 m n;let p:=A 8 l o;let q:=C 0 pbV p5W;let r:=A 1 pzx q;let s:=A 2 r pzB;let t:=A 5 p7j s;let u:=C 1 pbo pJc;let v:=A 1 u pzA;let w:=A 1 p7E p7E;let x:=A 2 v w;let y:=A 5 prS x;let z:=A 10 t y;A 20 p z
abbrev paF7:=let i:=A 45 p61 p61;let j:=A 45 p63 p63;let k:=A 90 i j;let l:=A 180 paFW k;let m:=A 44 paF2 paF5;let n:=A 7 pLd pLd;let o:=A 6 p4t pKg;let p:=A 13 n o;let q:=A 2 pg7 pg7;let r:=A 4 prS q;let s:=A 9 pK6 r;let t:=A 19 p s;let u:=A 43 t paF6;let v:=A 89 m u;let w:=A 174 paF1 v;A 328 l w
abbrev p7F:=A 1 p4G pbr
abbrev p7G:=let i:=D 1 pha pdO;B 2 py0 i
abbrev p7H:=A 0 pc5 paD
abbrev pLg:=let i:=A 1 phd phd;A 3 i prk
abbrev p7I:=let i:=A 2 p7F p7F;let j:=A 1 pJ2 pcI;let k:=A 1 pKL j;let l:=A 3 i k;let m:=A 5 p7G p7G;let n:=A 10 l m;let o:=E 0 pmP pzc;let p:=A 1 p6h o;let q:=A 3 p p4j;let r:=D 0 pgT p7H;let s:=A 2 r pg5;let t:=A 3 p6J s;let u:=A 4 q t;let v:=A 5 pLg pLg;let w:=A 10 u v;A 19 n w
abbrev p7J:=D 1 pbr pbr
abbrev p7K:=let i:=B 1 p7J p6E;let j:=A 3 i p6r;let k:=D 1 pcI pcI;let l:=B 2 p7J k;let m:=A 4 l p6s;let n:=A 8 j m;let o:=A 3 p5S p7x;let p:=A 1 pgu pgu;let q:=A 1 p phc;let r:=A 3 q p6v;let s:=A 6 o r;let t:=A 12 p6S s;A 24 n t
abbrev p7L:=let i:=D 1 pi3 pi3;let j:=A 2 i p5e;A 4 p7r j
abbrev p7M:=A 0 pfb p5s
abbrev p7N:=A 1 py8 p7M
abbrev p7O:=let i:=A 6 p7L p7L;let j:=A 3 prk p7N;let k:=A 0 prX p5X;let l:=A 2 k p5l;let m:=A 3 j l;let n:=A 9 i m;let o:=A 3 pyT p7N;let p:=A 3 o p5q;let q:=A 9 p56 p;A 21 n q
abbrev pno:=A 0 pbO pbO
abbrev p7P:=D 0 pnb pno
abbrev p7Q:=let i:=A 1 p7P pbZ;A 3 i pK8
abbrev p7R:=D 0 pqb paZ
abbrev p7S:=B 1 p7R phf
abbrev p7T:=C 0 p7S pmR
abbrev p7U:=D 0 pbF pbF
abbrev pLh:=C 0 p7U psf
abbrev p7V:=E 0 peU pnm
abbrev p7W:=B 0 pgM prj
abbrev pLi:=let i:=B 0 ppX pg1;B 0 pJV i
abbrev pLj:=let i:=C 1 pcv prf;A 1 i pK4
abbrev p7X:=let i:=A 0 pGc pqo;let j:=D 1 pjm i;B 1 j pK4
abbrev pzC:=A 0 pIQ pgx
abbrev paF8:=let i:=O 1 pjM p3C;let j:=B 2 i p7T;let k:=D 0 pmw pLh;let l:=B 1 k p3q;let m:=A 1 j l;let n:=C 5 p6L m;let o:=E 0 p7W pLi;let p:=A 1 p7V o;let q:=A 3 p pLj;let r:=A 5 pLg q;let s:=A 10 n r;let t:=A 1 p7t pjs;let u:=A 1 p6e t;let v:=A 2 p7X p7X;let w:=C 4 u v;let x:=A 1 pzC pzC;let y:=A 2 pr3 x;let z:=A 4 p4v y;let q18:=C 1 pae pK0;let q19:=A 1 q18 p3p;let q20:=A 3 p3w q19;let q21:=A 7 z q20;let q22:=A 14 w q21;A 21 s q22
abbrev psh:=B 0 pcK pjq
abbrev p7Y:=let i:=A 0 psh pmU;let j:=A 0 pha i;let k:=A 2 j pnj;A 3 k p49
abbrev p7Z:=A 4 pJt pJt
abbrev pLk:=B 1 pmA pmA
abbrev pLl:=W 2 paK pqT
abbrev pLm:=B 2 pcD pLl
abbrev pLn:=F 0 phm phm
abbrev pjR:=a 0 pge px
abbrev p70:=H 1 pXa pjR
abbrev pzD:=A 1 pmJ p7g
abbrev p71:=C 1 pcG pzD
abbrev pLo:=B 1 phf phf
abbrev psi:=B 0 pyw pyw
abbrev paF9:=let i:=A 2 pg9 pg9;let j:=A 4 i pyU;let k:=E 0 pLk pzj;let l:=E 0 pLm pLn;let m:=C 2 k l;let n:=A 2 pe0 p70;let o:=C 2 pae n;let p:=A 2 o p71;let q:=A 5 m p;let r:=A 9 j q;let s:=A 2 prv prv;let t:=A 1 plW plW;let u:=A 2 pyS t;let v:=A 4 s u;let w:=E 0 pLo prD;let x:=A 2 p7T w;let y:=A 1 psi pmP;let z:=C 1 pl1 y;let q18:=A 2 pK2 z;let q19:=A 4 x q18;let q20:=A 8 v q19;A 16 r q20
abbrev p72:=let i:=A 1 pmJ p3U;let j:=C 1 pmC i;A 1 pzA j
abbrev paGa:=let i:=B 1 pjp pjp;let j:=A 2 pqp i;let k:=C 2 pae j;let l:=A 2 k psb;let m:=A 2 l pK5;let n:=A 7 pLe m;let o:=A 0 pdR pyC;let p:=A 0 pdJ pdJ;let q:=A 0 pzC p;let r:=A 1 prR q;let s:=A 2 o r;let t:=A 2 p72 p72;let u:=A 4 s t;A 7 n u
abbrev paGb:=let i:=A 4 p7Q p7Q;let j:=A 4 pJY pJY;let k:=A 8 i j;let l:=A 3 pzf pzf;let m:=A 2 pJj pKT;let n:=A 5 l m;let o:=A 12 n p5v;let p:=A 23 k o;let q:=A 40 p paF8;let r:=A 6 p7Y p7Y;let s:=A 8 p7Z p7Z;let t:=A 16 r s;let u:=A 21 paF9 paGa;let v:=A 54 t u;A 82 q v
lemma paGc:Aug 1 2 3 0 3 2 0:=matrix_leaf (by decide)
abbrev pLp:=C 0 paGc pA
abbrev pLq:=A 1 pxT p3
abbrev pzE:=C 0 pLq pro
abbrev paGd:=let i:=A 2 pK8 p6X;let j:=O 0 pA pLp;let k:=H 0 ppk j;let l:=E 0 k pqS;let m:=D 0 pgb l;let n:=A 1 m pzE;let o:=A 2 n pLb;let p:=A 4 i o;let q:=C 1 pFc pyP;let r:=A 1 py5 q;let s:=A 3 p4q r;let t:=A 2 pjz pjz;let u:=A 4 s t;A 9 p u
abbrev p73:=let i:=D 0 pxd p7H;let j:=A 1 i pbU;A 1 pK7 j
abbrev p74:=A 1 pjD pjD
abbrev pLr:=A 0 pco pX
abbrev p75:=B 0 pyo pcz
abbrev pLs:=A 1 pl4 piS
abbrev p76:=let i:=D 1 pq8 pLs;B 2 i p3v
abbrev paGe:=let i:=D 0 pyX pyX;let j:=A 0 pYA piW;let k:=E 0 piW j;let l:=A 0 i k;let m:=C 2 pLr pWz;let n:=B 0 pm1 pcm;let o:=A 1 p75 n;let p:=C 2 pY5 o;let q:=A 3 m p;let r:=A 6 l q;let s:=A 3 p76 p76;let t:=C 6 r s;let u:=S 0 paL paL;let v:=H 0 pm1 u;let w:=A 1 pyy v;let x:=C 1 p66 w;let y:=A 1 p7b x;let z:=A 2 pzB y;let q18:=A 4 pJf z;A 8 t q18
abbrev paGf:=let i:=A 5 p73 p73;let j:=A 10 i p4f;let k:=A 20 paGd j;let l:=A 4 p6W pK7;let m:=D 1 pqx pw4;let n:=C 1 pbo pzv;let o:=B 2 m n;let p:=A 3 o p7e;let q:=C 6 l p;let r:=A 2 p74 pjz;let s:=A 2 pzB pzB;let t:=A 4 r s;let u:=A 8 q t;let v:=A 20 u paGe;A 40 k v
abbrev p77:=A 2 pJI p5B
abbrev p78:=let i:=A 2 p7i p5y;let j:=A 4 prM i;let k:=A 4 p77 p77;A 8 j k
abbrev p79:=let i:=A 3 pLj pLj;A 6 pJC i
abbrev p8a:=A 12 p79 p79
abbrev paGg:=let i:=A 36 p7I p7I;let j:=A 38 p7K p7K;let k:=A 76 i j;let l:=A 42 p7O p7O;let m:=A 46 pKf pKf;let n:=A 92 l m;let o:=A 176 k n;let p:=A 17 p78 p78;let q:=A 24 p8a p8a;let r:=A 48 p q;let s:=A 82 paGf r;let t:=A 160 paGb s;A 321 o t
abbrev paGh:=let i:=A 4 p6l p6l;let j:=A 4 p6m pKC;let k:=A 9 i j;let l:=A 17 paFR k;let m:=A 32 paFQ l;let n:=A 65 m paFS;let o:=A 46 p6A p6A;let p:=A 48 p6C p6C;let q:=A 96 o p;let r:=A 188 n q;let s:=K 318 paFP (N 0 55 0 40 (U (V (U r))));let t:=I 647 paEN s;let u:=D 645 paF7 paGg;K 1299 t (N 0 0 0 80 (U (V u)))
lemma paGi:Aug 47 117 161 2741 0 0 0:=let i:=J 19 paCC (N 1 0 23 40 p3j);let j:=K 37 paB9 i;let k:=K 80 j paDA;(U (combine (by decide) k paGh))
abbrev p8b:=let i:=D 1 paf paf;B 1 i phf
abbrev psj:=A 3 pho p8b
abbrev pnp:=E 0 pmX pLn
abbrev p8c:=A 1 pe1 pe1
abbrev p8d:=D 0 pce pt
abbrev p8e:=B 1 p8d paq
abbrev pnq:=A 1 p8e pmY
abbrev pzF:=B 0 pyw pqC
abbrev p8f:=F 0 p5K p6i
abbrev p8g:=E 0 pzF p8f
abbrev pjS:=A 1 piL pbW
abbrev p8h:=let i:=A 0 psj pnp;let j:=A 2 i p8c;let k:=A 5 j p6t;let l:=D 0 pnq p8g;let m:=A 0 peM pmH;let n:=A 0 pjS m;let o:=A 1 l n;let p:=A 5 o pzm;A 9 k p
abbrev p8i:=let i:=D 0 pqT pab;B 2 pcL i
abbrev pLt:=A 2 p43 p8i
abbrev pzG:=B 0 plX plX
abbrev pLu:=let i:=D 0 pdM pdM;let j:=B 0 pdG i;F 0 pmN j
abbrev p8j:=A 0 pnk pyA
abbrev pzH:=A 0 pdu p8j
abbrev p8k:=let i:=E 0 pzG pLu;let j:=A 0 pLt i;A 1 j pzH
abbrev p8l:=A 1 pbU pbU
abbrev p8m:=A 0 pdj prW
abbrev p8n:=E 0 pjt p44
abbrev phr:=B 0 pbL pbL
abbrev psk:=B 1 pLl pjC
abbrev pzI:=A 3 phr psk
abbrev p8o:=B 0 pmM pmM
abbrev pzJ:=E 0 p8o pm9
abbrev pnr:=A 1 ppl pcE
abbrev pns:=C 0 p9 pE
abbrev pjT:=A 0 pcu pns
abbrev pjU:=A 1 pjT pbV
abbrev phs:=let i:=D 1 pcr pcr;let j:=B 1 i prF;A 3 phr j
abbrev p8p:=E 0 pmK pzj
abbrev pnt:=A 1 pjK pcG
abbrev p8q:=A 1 pmq pnt
abbrev paGj:=let i:=A 2 p6N p8l;let j:=A 4 p8k i;let k:=A 0 p8m p8n;let l:=A 1 pHk pdu;let m:=A 3 k l;let n:=A 4 m pJ5;let o:=A 7 j n;let p:=A 0 pzI pzJ;let q:=A 1 pnr pjU;let r:=A 3 p q;let s:=A 6 r p6R;let t:=A 0 phs p8p;let u:=A 2 t p8q;let v:=A 6 u p6Q;let w:=A 11 s v;A 23 o w
abbrev psl:=A 3 pho psk
abbrev psm:=E 0 phb pyO
abbrev pzK:=E 0 pmX prD
abbrev psn:=A 1 pLq pcG
abbrev pso:=A 0 pO pns
abbrev pcP:=A 1 pso pbW
abbrev pzL:=O 0 pd pm
lemma paGk:Aug 1 3 4 0 7 2 0:=matrix_leaf (by decide)
abbrev p8r:=B 0 paGk pN
abbrev p8s:=D 0 pbM pcz
abbrev psp:=D 0 pm peG
abbrev p8t:=D 1 pdP pe5
abbrev pzM:=A 0 pc pc
abbrev pLv:=D 1 pzM pjb
abbrev p8u:=C 0 pLv pbe
abbrev pjV:=A 1 pjl p8u
abbrev p8v:=A 0 pjV pye
abbrev pLw:=D 0 p5 pas
abbrev pLx:=C 0 pik paN
abbrev p8w:=B 1 pLw pLx
abbrev p8x:=D 0 pab pa7
abbrev pLy:=C 1 pbf pbi
abbrev psq:=B 1 p8x pLy
abbrev p8y:=A 1 p8w psq
abbrev pLz:=let i:=C 2 p8v p8y;B 3 p8t i
abbrev paGl:=let i:=A 0 psl psm;let j:=A 1 i pzH;let k:=A 2 pKB pe4;let l:=A 4 j k;let m:=D 2 pzK psn;let n:=E 0 p8r pau;let o:=H 0 pzL n;let p:=C 1 psp pr9;let q:=B 1 p8s p;let r:=A 1 o q;let s:=C 1 pcP r;let t:=B 2 m s;let u:=A 5 t pLz;A 9 l u
abbrev pLA:=B 1 pmL pmL
abbrev psr:=A 1 pLA pmZ
abbrev p8z:=B 0 pcl pcl
abbrev pss:=B 0 pcD pcD
abbrev pzN:=A 0 p8z pss
abbrev pLB:=A 0 psr pzN
abbrev pst:=A 1 peP pcv
abbrev p8A:=A 2 pst pst
abbrev p8B:=A 1 pmA pcn
abbrev pLC:=O 0 pn pm
abbrev pLD:=let i:=O 1 paU peW;H 1 pLC i
abbrev p8C:=let i:=D 1 prr piy;let j:=C 1 pdG pbX;let k:=B 1 i j;A 2 pLD k
abbrev pzO:=D 0 peu pic
abbrev pzP:=A 0 pzO pyX
abbrev psu:=A 0 pcy pju
abbrev pzQ:=A 0 pzP psu
abbrev pzR:=let i:=C 0 p5 pa0;B 1 i pds
abbrev p8D:=D 0 paK pbf
abbrev pzS:=B 1 p8D pck
abbrev p8E:=let i:=A 1 pzR pzS;C 2 pzQ i
abbrev paGm:=let i:=A 4 pLB p8A;let j:=A 2 pni pni;let k:=A 4 j prx;let l:=A 8 i k;let m:=D 2 phs pst;let n:=A 2 pgk p8B;let o:=C 3 n p8C;let p:=B 6 m o;let q:=D 1 pbZ pg2;let r:=B 3 q p8E;let s:=A 5 p r;let t:=A 16 l s;A 31 paGl t
abbrev p8F:=B 1 pI3 pbK
abbrev pzT:=A 1 p8F peU
abbrev pLE:=C 0 pg3 pKM
abbrev pzU:=let i:=A 0 piA pvP;A 0 pe1 i
abbrev pLF:=A 0 pjT pjT
abbrev pzV:=C 0 pu pI
abbrev pjW:=D 0 pl8 pbl
abbrev p8G:=let i:=D 0 pzV pzV;B 1 i pjW
abbrev pLG:=O 1 ph pga
abbrev pnu:=C 0 piU pcg
abbrev psv:=L 0 ps pZ
abbrev pLH:=O 0 peG pI
abbrev p8H:=H 0 psv pLH
abbrev p8I:=O 0 pM pr
abbrev pLI:=let i:=L 0 pH paj;G 0 i pXo
abbrev p8J:=let i:=L 0 pi pt;let j:=G 0 i p8I;let k:=F 0 j pLI;B 0 p8H k
abbrev paGn:=let i:=A 0 pho pho;let j:=D 1 i ppn;let k:=C 1 pLF p8G;let l:=B 1 j k;let m:=A 1 pg3 prs;let n:=C 1 pbR m;let o:=D 2 p7V n;let p:=C 1 psu pzv;let q:=B 1 pLG pnu;let r:=E 0 q p8J;let s:=C 2 p r;let t:=B 3 o s;A 6 l t
abbrev pnv:=E 0 pjt pI9
abbrev psw:=B 0 pgp pv1
abbrev psx:=A 1 pip pbW
abbrev pzW:=A 1 psx pG4
abbrev p8K:=D 0 pgF pO
abbrev p8L:=D 0 pjG pjG
abbrev p8M:=B 0 p8K p8L
abbrev pnw:=D 0 paU paW
abbrev p8N:=let i:=D 0 pnw pqi;B 1 i pYo
abbrev pfe:=C 0 pdi pbe
abbrev pzX:=A 0 pmV pfe
abbrev p8O:=let i:=D 0 pjb pbN;H 0 i pmr
abbrev pzY:=T 1 pgr p8O
abbrev pcQ:=C 0 pfT py
abbrev pnx:=O 0 pn pu
abbrev p8P:=G 0 pnx ppV
abbrev p8Q:=O 0 pu pat
abbrev pht:=E 0 pat pj
abbrev p8R:=H 0 p8Q pht
abbrev pzZ:=F 0 p8P p8R
abbrev paGo:=let i:=A 0 piJ piJ;let j:=D 1 i pFb;let k:=C 1 p8M p8N;let l:=B 1 j k;let m:=E 0 pmU pFA;let n:=D 2 pu pr8;let o:=B 1 n phh;let p:=A 3 pze o;let q:=C 3 pcx p;let r:=D 3 m q;let s:=C 1 pzX pzY;let t:=B 1 pLG pcQ;let u:=E 0 t pzZ;let v:=C 2 s u;let w:=B 3 r v;A 6 l w
abbrev paGp:=let i:=A 0 pzT pLE;let j:=A 1 i pzU;let k:=A 2 pyZ p74;let l:=A 4 j k;let m:=A 8 l paGn;let n:=F 0 py9 py9;let o:=E 0 psw n;let p:=A 0 pnv o;let q:=A 3 p pzW;let r:=A 4 q pKN;let s:=A 8 r paGo;let t:=A 15 m s;A 31 paGm t
abbrev pLJ:=A 2 pnr pnr
abbrev p8S:=A 2 pyi pKZ
abbrev pz0:=let i:=X 4 0 0 prA (V prA);E 0 plG i
abbrev pny:=A 1 pnk pbV
abbrev p8T:=A 1 pma pny
abbrev p8U:=let i:=B 1 p1x pbE;let j:=O 0 i pn;let k:=B 0 j paE;let l:=E 0 k pry;let m:=A 0 l pnv;let n:=A 4 m pLJ;let o:=A 5 n pzw;let p:=A 0 p8S pz0;let q:=A 2 p p8T;let r:=A 5 q pjA;A 10 o r
abbrev pbs:=D 0 pZ pZ
abbrev pcR:=C 0 p9 py
abbrev pjX:=A 0 pbs pcR
abbrev p8V:=A 0 pjX pcx
abbrev p8W:=let i:=A 0 pmq p8V;A 1 pLJ i
abbrev pz1:=A 1 pvE pae
abbrev pLK:=let i:=A 2 pz1 pz1;A 1 i pzH
abbrev pz2:=E 0 pm6 pLn
abbrev p8X:=A 1 pha pz2
abbrev p8Y:=let i:=A 3 pm3 pm3;let j:=A 6 p8W i;let k:=C 1 p4x pJN;let l:=A 1 k pKs;let m:=A 3 p8X l;let n:=A 5 pLK m;let o:=A 10 j n;A 21 p8U o
abbrev psy:=E 0 phb pzs
abbrev p8Z:=A 0 psj psy
abbrev psz:=A 1 pcw pcw
abbrev p80:=A 2 p8Z psz
abbrev pz3:=A 3 p31 pyT
abbrev pz4:=A 1 plj plj
abbrev pLL:=A 1 ppT pbo
abbrev p81:=A 2 pq2 pLL
abbrev pLM:=A 0 piL pej
abbrev p82:=let i:=A 0 pe1 pLM;A 1 p81 i
abbrev p83:=let i:=A 3 pcF pcF;A 6 p82 i
abbrev pjY:=T 3 phr psk
abbrev p84:=A 0 pjY pzN
abbrev p85:=A 2 ppT pIR
abbrev pcS:=A 1 pcy pgW
abbrev p86:=A 1 pgj pcS
abbrev p87:=L 1 pi pce
abbrev p88:=O 1 pN prt
abbrev pLN:=G 1 p87 p88
lemma p89:Aug 1 7 7 0 21 0 4:=matrix_leaf (by decide)
abbrev pz5:=F 0 p89 pGi
abbrev pLO:=B 0 pz5 pqc
abbrev p9a:=G 0 pyq pyq
abbrev pz6:=C 0 pdv paN
abbrev pLP:=A 0 pmV pz6
lemma paGq:Aug 1 6 7 0 12 5 0:=matrix_leaf (by decide)
abbrev p9b:=let i:=A 0 pjp pg1;F 1 paGq i
abbrev pff:=A 0 pa3 pa3
abbrev pLQ:=A 0 pcK pff
abbrev p9c:=D 0 pic ph9
abbrev pLR:=G 0 psv p8Q
abbrev paGr:=let i:=D 3 pnp p85;let j:=E 0 pLN pLO;let k:=C 2 p86 j;let l:=B 4 i k;let m:=A 0 p3f pbs;let n:=B 0 p9a pIW;let o:=E 0 m n;let p:=A 0 pKY pLP;let q:=D 1 o p;let r:=A 0 p9b pLQ;let s:=A 0 pdk pgD;let t:=B 0 p9c s;let u:=F 0 pLI pLR;let v:=A 0 t u;let w:=C 0 r v;let x:=B 1 q w;A 2 l x
abbrev p9d:=A 1 pmg pnt
abbrev p9e:=A 3 pe9 prg
abbrev p9f:=let i:=A 1 pq2 pjS;let j:=A 3 i p9d;A 6 j p9e
abbrev p9g:=L 1 po paA
abbrev pLS:=let i:=D 1 pN pge;G 1 p9g i
abbrev p9h:=E 0 pLS pLO
abbrev p9i:=O 1 pM pW
abbrev p9j:=G 1 p9g p9i
abbrev p9k:=L 0 pv ph
abbrev pjZ:=O 0 pu paW
abbrev pz7:=G 0 p9k pjZ
lemma paGs:Aug 1 7 7 0 7 0 6:=matrix_leaf (by decide)
abbrev p9l:=let i:=F 0 paGs p8P;let j:=F 0 pz7 i;let k:=Z 14 2 0 (U (V (U p9j))) (V j);A 2 pjU k
abbrev pLT:=A 1 psq psq
abbrev pLU:=A 1 pzS pzS
abbrev p9m:=let i:=A 2 psn p9h;let j:=A 3 i p9l;let k:=A 2 pg5 pLT;let l:=A 2 prO pLU;let m:=A 3 k l;let n:=A 7 j m;A 14 p9f n
abbrev p9n:=let i:=A 0 pnt p8V;let j:=A 1 p84 i;let k:=A 3 pKw prg;let l:=A 5 j k;let m:=A 9 l paGr;A 26 m p9m
abbrev p9o:=A 44 p9n p9n
abbrev paGt:=let i:=A 19 p8h p8h;let j:=A 38 i paGj;let k:=A 79 j paGp;let l:=A 6 p80 pz3;let m:=A 2 p8Z pz4;let n:=A 1 pyH pyH;let o:=A 3 n pjr;let p:=A 5 m o;let q:=A 10 l p;let r:=A 11 p83 p83;let s:=A 22 q r;let t:=A 43 p8Y s;let u:=A 88 t p9o;A 172 k u
abbrev pz8:=let i:=D 0 pd6 pN;H 1 pW9 i
abbrev psA:=E 0 pz8 prI
abbrev pz9:=A 1 pm5 pmZ
abbrev pAa:=A 0 phr pho
abbrev pAb:=G 0 pZs px3
abbrev pLV:=A 1 phb phg
abbrev p9p:=D 2 prU prU
abbrev paGu:=let i:=D 1 psA pz9;let j:=D 2 pIJ pIJ;let k:=B 4 i j;let l:=D 0 pbZ phe;let m:=B 1 p4D l;let n:=A 3 k m;let o:=D 0 pAa pAa;let p:=E 0 pAb pry;let q:=D 1 p pLV;let r:=B 2 o q;let s:=D 1 psa pfa;let t:=B 3 p9p s;let u:=A 7 r t;A 9 n u
abbrev p9q:=A 1 pe1 pgE
abbrev p9r:=A 2 p9q p8T
abbrev pfg:=C 0 pig pU
abbrev pAc:=A 1 pbs pfg
abbrev p9s:=let i:=A 0 pAc pnk;A 1 i pem
abbrev pLW:=A 1 pJH pg2
abbrev p9t:=A 2 pLW pmG
abbrev paGv:=let i:=A 1 pLJ pzH;let j:=A 4 i p9r;let k:=A 1 pFC pFC;let l:=A 2 k p9s;let m:=A 5 l p9t;let n:=A 9 j m;let o:=A 18 paGu n;let p:=D 0 phe phe;let q:=B 0 p6D p;let r:=D 1 pr6 phd;let s:=B 3 p5N r;let t:=A 7 q s;let u:=A 5 pzq pJ6;let v:=A 10 t u;let w:=A 5 pJA prS;let x:=A 5 pJP pJP;let y:=A 10 w x;let z:=A 21 v y;A 39 o z
abbrev p9u:=A 0 psl pLE
abbrev p9v:=A 2 psx pIN
abbrev pLX:=E 0 pjt prD
abbrev psB:=A 0 pbL pcR
abbrev pj0:=A 1 pcA prG
abbrev phu:=A 1 psB pj0
abbrev p9w:=let i:=O 0 po pcp;G 1 i p9i
abbrev p9x:=A 1 pgM pjn
abbrev pLY:=O 0 paU pau
abbrev pAd:=let i:=H 0 pLY pes;F 0 pz7 i
abbrev p9y:=let i:=O 1 ps pa8;let j:=O 1 pbH peA;let k:=H 2 i j;a 0 k pAd
abbrev paGw:=let i:=A 4 p9u p9v;let j:=A 2 prp prp;let k:=A 4 pKS j;let l:=A 7 i k;let m:=D 1 pLX pG4;let n:=E 0 p9w pzZ;let o:=C 1 phu n;let p:=B 2 m o;let q:=S 0 psk psh;let r:=A 1 pIR pbo;let s:=D 3 q r;let t:=A 1 p9x pcE;let u:=C 3 t p9y;let v:=B 6 s u;let w:=A 12 p v;A 15 l w
abbrev pAe:=A 0 piJ prW
abbrev p9z:=A 0 pmU pmU
abbrev p9A:=let i:=C 0 pIY pqB;C 0 i p3h
abbrev pnz:=A 1 pcL pwG
abbrev p9B:=A 1 plN pnz
abbrev p9C:=A 0 pgg piT
abbrev p9D:=D 0 pd6 pcp
abbrev pLZ:=let i:=Z 0 0 0 pgP (V po);D 1 i p9D
abbrev psC:=F 0 pz7 p8R
abbrev pL0:=E 0 pLD psC
abbrev paGx:=let i:=A 0 pIY paE;let j:=B 0 pIW pmv;let k:=E 0 i j;let l:=D 0 k p9A;let m:=F 0 pGi pz5;let n:=A 0 pqc m;let o:=C 0 p9B n;let p:=B 1 l o;let q:=a 0 pm6 pm9;let r:=B 0 pLZ p9C;let s:=C 1 p9C r;let t:=D 1 q s;let u:=C 1 pzQ pL0;let v:=B 2 t u;A 4 p v
abbrev pnA:=G 0 pjN pjN
abbrev p9E:=A 1 pdw pjU
abbrev p9F:=let i:=F 0 pnA pnA;let j:=E 0 pzF i;let k:=C 0 pnq j;A 2 k p9E
abbrev pL1:=A 5 p9F pzm
abbrev pfh:=E 0 pge pa1
abbrev pnB:=A 1 pbs pfh
abbrev phv:=A 1 pnB pbW
abbrev p9G:=let i:=E 1 pu pbh;H 1 pnx i
abbrev p9H:=C 1 psp paI
abbrev pj1:=A 0 pdf pgt
abbrev pAf:=A 0 pcy pj1
abbrev p9I:=O 1 peG peA
abbrev p9J:=let i:=O 0 pd p8;H 1 i p9I
abbrev pL2:=B 0 pz5 pwa
abbrev p9K:=let i:=A 0 pAf pAf;let j:=E 0 p9J pL2;C 1 i j
abbrev p9L:=let i:=D 0 pr7 p58;B 1 i p9K
abbrev p9M:=let i:=D 2 phs psx;let j:=D 1 pdx pzb;let k:=B 1 j p9H;let l:=A 2 p9G k;let m:=C 3 phv l;let n:=B 5 i m;A 1 n p9L
abbrev pnC:=A 0 phr psh
abbrev pL3:=let i:=C 0 pJu pc9;C 0 i pro
lemma paGy:Aug 1 2 3 0 1 3 0:=matrix_leaf (by decide)
abbrev pL4:=B 0 paGy pe
abbrev p9N:=A 2 ppl pyQ
abbrev p9O:=D 3 psy p9N
abbrev p9P:=D 1 phe pyb
abbrev paGz:=let i:=A 0 psl pnC;let j:=A 0 pny pL3;let k:=A 1 i j;let l:=E 0 pL4 pd;let m:=A 0 paK l;let n:=A 0 m pdJ;let o:=A 0 pbV n;let p:=A 1 p28 o;let q:=A 3 p8X p;let r:=A 5 k q;let s:=C 3 pcP p8C;let t:=B 4 p9O s;let u:=B 1 p9P p9K;let v:=A 2 t u;A 9 r v
abbrev pAg:=A 2 prw pKZ
abbrev pAh:=A 0 pf6 pmH
abbrev pL5:=A 0 plj pAh
abbrev pL6:=let i:=A 0 pAg pse;let j:=A 1 i pL5;A 5 j pjA
abbrev p9Q:=let i:=A 1 p9v pL5;A 5 i pJK
abbrev pfi:=A 1 pjX pbo
abbrev p9R:=L 1 po pd6
abbrev pAi:=L 0 ps pY
abbrev pAj:=O 0 p8 pa4
abbrev pL7:=G 0 pAi pAj
abbrev p9S:=O 0 pdM pfc
abbrev pfj:=E 0 pdt pbQ
abbrev p9T:=H 0 p9S pfj
abbrev p9U:=F 0 pL7 p9T
abbrev p9V:=D 1 pdR pbU
abbrev p9W:=Z 5 0 0 (V (U pLp)) (U pd)
abbrev p9X:=A 1 pz1 pcw
abbrev pL8:=O 1 pbN piw
abbrev p9Y:=H 0 pnx pAj
abbrev p9Z:=H 0 pjZ pfj
abbrev pAk:=B 0 p9Y p9Z
abbrev pL9:=let i:=G 1 p9R pL8;E 0 i pAk
abbrev p90:=A 2 pjS pL9
abbrev p91:=A 3 p90 p90
abbrev p92:=A 0 pwJ piT
abbrev p93:=D 0 px3 prb
abbrev pMa:=G 1 ppk peu
abbrev pdU:=A 0 pMa piD
abbrev pMb:=D 0 paZ p4
abbrev pMc:=C 0 piZ p6
abbrev psD:=B 1 pMb pMc
abbrev pfk:=C 0 plt pbe
abbrev pMd:=B 1 pLw pfk
abbrev pMe:=A 1 pMd pMd
abbrev paGA:=let i:=A 3 p9X p9X;let j:=A 3 pLW pLW;let k:=A 6 i j;let l:=B 1 p93 p92;let m:=C 1 p92 l;let n:=D 0 pb9 peO;let o:=C 1 n pdU;let p:=A 1 o psD;let q:=A 2 m p;let r:=A 2 pe5 pMe;let s:=A 3 q r;let t:=A 7 p91 s;A 13 k t
abbrev paGB:=let i:=O 1 pcp prt;let j:=G 1 p9R i;let k:=E 0 j p9U;let l:=C 2 pfi k;let m:=B 3 p9O l;let n:=D 0 pam p9W;let o:=A 0 n pfe;let p:=A 0 phk o;let q:=C 1 p pL0;let r:=B 2 p9V q;let s:=A 4 m r;let t:=A 10 pL1 s;A 25 t paGA
abbrev pnD:=A 0 pho pmW
abbrev p94:=O 0 pN pak
abbrev pMf:=let i:=G 0 pGh p94;F 0 i pxU
abbrev p95:=E 0 pdM pdt
abbrev pMg:=H 0 pzL p95
abbrev p96:=F 0 p11 pMg
abbrev pMh:=D 1 paK plS
abbrev psE:=C 0 pbf pK
abbrev pMi:=B 0 pMh psE
abbrev paGC:=let i:=A 0 pFM pFM;let j:=A 2 pxP pxP;let k:=A 4 i j;let l:=A 5 k pyY;let m:=D 1 pnD plj;let n:=A 0 pMf p96;let o:=C 0 pcP n;let p:=B 1 m o;let q:=D 2 pni pg5;let r:=A 1 pm0 pm0;let s:=A 1 pMi pMi;let t:=C 2 r s;let u:=B 4 q t;let v:=A 8 p u;A 10 l v
abbrev pMj:=A 1 ppm pcE
abbrev pAl:=L 0 paX pN
abbrev p97:=G 1 pAl p88
abbrev p98:=L 0 pv pY
abbrev pMk:=O 0 pm pI
abbrev p99:=let i:=G 0 p98 pMk;F 0 i p9T
abbrev paaa:=E 0 p97 p99
abbrev pMl:=L 1 pd pf4
abbrev paab:=B 1 p1k pMl
abbrev pAm:=H 1 pzL paab
abbrev paac:=E 0 pAm pL2
abbrev paad:=A 1 pzE paac
abbrev paae:=let i:=A 2 prh p8y;A 2 i paad
abbrev paaf:=let i:=E 0 pLN pAk;let j:=A 2 pMj i;let k:=A 1 pcw paaa;let l:=A 2 j k;let m:=A 5 l paae;let n:=A 10 p9Q m;let o:=A 20 paGC n;A 39 paGB o
abbrev paGD:=let i:=A 0 pAe pAe;let j:=A 1 pqH pqH;let k:=A 2 i j;let l:=A 0 pbZ p9z;let m:=A 2 l pg7;let n:=A 3 k m;let o:=A 5 n paGx;let p:=A 10 paGw o;let q:=A 11 pL1 p9M;let r:=A 18 q paGz;let s:=A 39 p r;let t:=A 78 paGv s;let u:=A 9 pL1 pL6;let v:=A 6 pLK pJA;let w:=A 10 v p9Q;let x:=A 21 u w;let y:=A 40 p8Y x;let z:=A 84 y paaf;A 165 t z
abbrev paag:=let i:=L 2 po p0t;H 0 i paE
abbrev paah:=B 2 pcy paag
abbrev psF:=A 2 pyD paah
abbrev paai:=let i:=A 1 pjB pmF;A 1 pcw i
abbrev paaj:=let i:=C 2 pii p3d;let j:=B 0 i pcL;let k:=A 3 pGV j;let l:=F 0 pgs pgs;let m:=C 0 pqp l;let n:=A 0 k m;let o:=A 1 pwe pwe;let p:=A 2 n o;let q:=A 5 p pyY;let r:=A 0 psF pnp;let s:=A 2 r paai;let t:=A 4 p5U pJR;let u:=A 5 s t;A 10 q u
abbrev pMm:=A 1 peR pl1
abbrev paak:=let i:=A 1 p00 pzU;let j:=A 1 pMm pzi;let k:=A 3 j paP;let l:=A 6 i k;let m:=A 3 p57 pyx;let n:=A 6 p82 m;let o:=A 11 l n;A 22 paaj o
abbrev paal:=A 2 psx psx
abbrev pfl:=A 0 pbs pba
abbrev paam:=let i:=A 0 pfl pmC;A 0 pcw i
abbrev paan:=A 0 peL pbB
abbrev pMn:=let i:=A 1 paal paam;let j:=C 1 paan pHb;let k:=A 1 j pKd;let l:=A 3 p3X k;A 5 i l
abbrev paao:=let i:=A 2 psz pz4;A 5 i pJs
abbrev pAn:=A 3 piJ p8b
abbrev pAo:=E 0 phb pnm
abbrev paap:=A 0 pAn pAo
abbrev pAp:=A 1 psn pgE
abbrev paaq:=let i:=A 0 pL3 pL3;let j:=A 0 p9d i;let k:=A 0 pdO pnf;let l:=A 0 plF px6;let m:=A 0 pzC pIB;let n:=A 1 l m;let o:=A 2 k n;A 3 j o
abbrev pMo:=A 2 pm6 pLm
abbrev paar:=A 1 pAc pbV
abbrev phw:=C 1 pdi pz
abbrev pfm:=A 1 pcD phw
abbrev pdV:=A 1 pgk pfm
abbrev pAq:=A 1 pgk pbR
abbrev pMp:=E 0 pLS pAk
abbrev psG:=D 0 pzM pM
abbrev pnE:=A 0 pMa pqs
abbrev paas:=let i:=D 0 pb9 psG;let j:=A 1 i pnE;A 1 psq j
abbrev paat:=A 2 pjs paas
abbrev paGE:=let i:=A 0 psF psy;let j:=A 2 i p8q;let k:=A 5 j pzw;let l:=D 2 pMo paar;let m:=D 1 pdx phh;let n:=C 1 pqR pfh;let o:=B 1 m n;let p:=A 2 pAm o;let q:=C 3 pdV p;let r:=B 5 l q;let s:=A 1 r p9L;let t:=A 11 k s;let u:=A 2 pAq pMp;let v:=A 0 ppm pfZ;let w:=A 1 v paaa;let x:=A 1 u w;let y:=A 3 paat paat;let z:=A 6 x y;let q18:=A 11 pMn z;A 21 t q18
abbrev paau:=B 0 pgv pzl
abbrev pMq:=B 0 pKy pgz
abbrev paav:=B 0 plH pMq
abbrev paaw:=A 0 paau paav
abbrev pMr:=A 1 pgg ph6
abbrev paax:=let i:=A 1 phf pzr;A 2 pMr i
abbrev psH:=A 1 pO pl2
abbrev pnF:=A 1 psH phk
abbrev paay:=let i:=E 0 pLN pAd;C 2 pnF i
abbrev paaz:=let i:=D 3 paaw paax;B 4 i paay
abbrev pMs:=B 0 pjl pjl
abbrev pnG:=C 0 psG p6
abbrev psI:=A 0 pcL pnG
abbrev paaA:=E 0 pLD pL2
abbrev paaB:=A 2 pm3 pjz
abbrev pMt:=let i:=H 0 pzL pLH;B 0 i pqc
abbrev paaC:=D 0 pV pac
abbrev pj2:=C 1 p7 pmy
abbrev pAr:=B 1 paaC pj2
abbrev psJ:=A 1 pAr pAr
abbrev paGF:=let i:=A 0 pik p7q;let j:=A 1 pl6 i;let k:=A 1 pf3 j;let l:=A 0 k pLM;let m:=A 1 pnr pdw;let n:=A 3 l m;let o:=A 5 n paaB;let p:=G 1 pGh pL8;let q:=E 0 p pMt;let r:=A 1 p8j q;let s:=A 2 pe1 p9h;let t:=A 3 r s;let u:=A 2 pyf psJ;let v:=E 0 pAm psC;let w:=A 1 pmQ v;let x:=A 2 u w;let y:=A 5 t x;A 9 o y
abbrev paGG:=let i:=A 9 pL6 pL6;let j:=A 9 pMn paao;let k:=A 19 i j;let l:=A 3 paap pAp;let m:=A 7 l pKq;let n:=A 1 pxP pny;let o:=A 3 paap n;let p:=A 6 o p5b;let q:=A 12 m p;let r:=A 6 paaq paaq;let s:=A 12 q r;let t:=A 37 k s;let u:=A 1 p9u pL5;let v:=A 2 p4S prl;let w:=A 4 u v;let x:=A 0 pMs pMs;let y:=D 1 x pmQ;let z:=A 0 psI psI;let q18:=C 1 z paaA;let q19:=B 1 y q18;let q20:=A 2 paaz q19;let q21:=A 9 w q20;let q22:=A 18 q21 paGF;let q23:=A 35 paGE q22;A 77 t q23
abbrev pj3:=B 0 pdI pbj
abbrev psK:=A 0 pj3 pss
abbrev paaD:=A 0 phs psK
abbrev pMu:=A 1 pLA phg
abbrev paaE:=A 0 pMu p8p
abbrev paaF:=let i:=A 0 pxT ped;A 0 i pLP
abbrev paGH:=let i:=A 2 paaD p9E;let j:=A 5 i pjA;let k:=A 1 pdw pdw;let l:=A 2 paaE k;let m:=A 1 pzk pzk;let n:=A 3 m paP;let o:=A 5 l n;let p:=A 10 j o;let q:=A 6 pLK pJC;let r:=A 0 plj paaF;let s:=A 1 paal r;let t:=F 0 pgr pG9;let u:=E 0 pKz t;let v:=A 1 pg8 u;let w:=A 3 v pJO;let x:=A 5 s w;let y:=A 10 q x;A 21 p y
abbrev paaG:=let i:=C 0 pxN pZ;let j:=A 0 i pbz;let k:=A 1 j pae;let l:=A 1 pmg k;let m:=A 2 l psz;let n:=A 5 m paaB;let o:=A 10 n pMn;let p:=A 20 p8U o;let q:=A 40 paGH p;A 84 q paaf
abbrev pMv:=D 0 pjY pnp
abbrev paaH:=A 1 pjU pjU
abbrev paaI:=let i:=A 1 pna pna;let j:=D 1 pk6 paA;let k:=C 0 j paN;let l:=A 2 pcy k;let m:=A 1 l pbV;let n:=A 0 psu pcx;let o:=A 0 m n;A 3 i o
abbrev paaJ:=let i:=A 1 p4I pex;A 2 pvP i
abbrev pMw:=A 0 plW pq0
abbrev paGI:=let i:=A 2 pMv paaH;let j:=A 5 i paaI;let k:=A 3 pyr p5I;let l:=F 0 pe7 pe7;let m:=A 0 pe7 l;let n:=A 0 k m;let o:=A 1 pdw pwR;let p:=A 2 n o;let q:=A 1 pI5 pI5;let r:=A 1 paaJ pMw;let s:=A 3 q r;let t:=A 5 p s;A 10 j t
abbrev paaK:=B 1 paag pgM
abbrev pAs:=A 3 piJ paaK
abbrev paaL:=A 2 pz1 pHH
abbrev paaM:=E 0 pmK pzc
abbrev paGJ:=let i:=A 0 pAs p7z;let j:=A 4 i paaL;let k:=A 2 pr5 pr5;let l:=A 2 pnl pMm;let m:=A 4 k l;let n:=A 8 j m;let o:=A 0 pjY paaM;let p:=A 4 o p81;let q:=A 1 peU pqY;let r:=A 1 q pbY;let s:=A 4 r p3r;let t:=A 7 p s;A 14 n t
abbrev paaN:=let i:=A 0 pbr phe;A 2 i pmT
abbrev paaO:=let i:=A 0 pnD pnD;let j:=A 2 i pz4;A 3 j paaN
abbrev paaP:=let i:=A 1 prJ pz2;A 3 i pjr
abbrev psL:=A 0 pg4 pb0
abbrev pMx:=A 0 pcL prc
abbrev pMy:=F 0 ppW pz5
abbrev pAt:=B 0 pbs pbL
abbrev paaQ:=A 1 pr1 pbg
abbrev pMz:=let i:=D 1 pam pxr;B 1 i pck
abbrev paGK:=let i:=D 0 pnv pLM;let j:=A 0 psL pMx;let k:=A 0 pqc pMy;let l:=C 0 j k;let m:=B 0 i l;let n:=A 1 piY piY;let o:=E 2 piY n;let p:=G 0 o pbM;let q:=F 0 p pyy;let r:=E 3 pAt q;let s:=A 1 p4c pbW;let t:=D 3 r s;let u:=A 1 paaQ phj;let v:=A 2 pMz pMz;let w:=C 4 u v;let x:=B 7 t w;A 13 m x
abbrev paaR:=let i:=A 2 prw paah;let j:=A 0 i pzK;let k:=A 3 j pzW;let l:=A 6 k paaP;A 13 l paGK
abbrev paaS:=A 0 pLt pAe
abbrev paaT:=E 1 pM peW
abbrev pMA:=B 0 p9D pyl
abbrev paaU:=C 1 pyl pMA
abbrev pAu:=A 1 pgr paaU
abbrev pMB:=let i:=C 1 pv1 paaT;C 1 i pAu
abbrev paGL:=let i:=C 0 pXs pc9;let j:=A 0 pze plI;let k:=C 0 i j;let l:=A 0 pwe k;let m:=A 1 paaS l;let n:=A 1 pz2 pz2;let o:=A 1 pyp pyp;let p:=A 2 n o;let q:=A 4 m p;let r:=D 3 pz0 p2n;let s:=C 2 pMB pL9;let t:=B 4 r s;let u:=D 1 pnf pbT;let v:=B 0 pqR pqR;let w:=A 0 pmu v;let x:=C 0 plN w;let y:=C 1 x paac;let z:=B 1 u y;let q18:=A 2 t z;A 9 q q18
abbrev paaV:=A 0 pjI pjI
abbrev pMC:=A 0 peP pf3
abbrev pAv:=A 0 pgF pZa
abbrev paaW:=A 0 pAv peM
abbrev paaX:=C 0 pm pau
abbrev paaY:=T 1 pgs p8O
abbrev pcT:=C 0 pga py
abbrev paaZ:=let i:=D 1 pY pfT;let j:=B 1 i pcT;E 0 j pzZ
abbrev paGM:=let i:=A 0 pAs pse;let j:=A 1 i pzU;let k:=A 4 j pKC;let l:=D 1 paaV pMC;let m:=D 0 pjZ paaX;let n:=B 1 m pxb;let o:=C 1 paaW n;let p:=B 1 l o;let q:=E 0 pzd pLu;let r:=D 2 q pK2;let s:=C 1 pgZ paaY;let t:=C 2 s paaZ;let u:=B 3 r t;let v:=A 6 p u;A 8 k v
abbrev paa0:=A 2 pgR p7S
abbrev pMD:=B 0 pcu pcu
abbrev paa1:=A 2 pyD pLo
abbrev pnH:=B 0 paE paE
abbrev pAw:=let i:=S 0 pnH pnH;E 0 pnH i
abbrev paa2:=let i:=B 0 pru pbs;let j:=B 0 pmJ pyy;a 0 i j
abbrev paGN:=let i:=C 0 pe0 pjJ;let j:=A 0 paa0 i;let k:=A 1 j p19;let l:=A 1 pKJ pKJ;let m:=A 1 pg2 pMw;let n:=A 2 l m;let o:=A 4 k n;let p:=A 0 paa1 pAw;let q:=A 0 pny p9A;let r:=A 1 p q;let s:=A 1 paa2 paa2;let t:=A 1 prH prH;let u:=A 2 s t;let v:=A 4 r u;A 8 o v
abbrev paa3:=let i:=C 1 paan pra;A 1 i p7M
abbrev paa4:=let i:=A 1 pfl pmS;A 1 pdu i
abbrev pME:=A 1 psn pe1
abbrev paGO:=let i:=A 0 p8S pnv;let j:=A 2 i paa4;let k:=A 5 j p6O;let l:=A 3 pdj paaK;let m:=A 0 l pz0;let n:=A 2 m pIK;let o:=A 5 n p6m;let p:=A 10 k o;let q:=A 0 pAh pAh;let r:=A 0 pAp q;let s:=A 2 prl prl;let t:=A 4 r s;let u:=A 0 pAh paaF;let v:=A 0 pME u;let w:=A 2 pmG pmG;let x:=A 4 v w;let y:=A 7 t x;A 14 p y
abbrev pMF:=A 0 phr pmU
abbrev pMG:=E 0 psw pLu
abbrev pnI:=A 1 pAv phk
abbrev paa5:=O 1 pM piw
abbrev paa6:=G 1 pAl paa5
abbrev paa7:=E 0 paa6 pMt
abbrev psM:=E 0 pzt pE
abbrev paGP:=let i:=A 0 pMF pnp;let j:=A 3 i pzW;let k:=A 4 j p47;let l:=D 2 pMG psn;let m:=C 1 pnI paa7;let n:=B 2 l m;let o:=H 1 p3E psM;let p:=A 1 pgr o;let q:=C 1 pjT p;let r:=E 0 p9G psC;let s:=C 1 q r;let t:=B 2 p9P s;let u:=A 3 n t;A 7 k u
abbrev paa8:=L 1 pfP pfP
abbrev paa9:=D 1 pZ peA
abbrev paba:=C 0 ph per
abbrev paGQ:=let i:=A 2 pfi pMp;let j:=L 0 pgP pcp;let k:=G 1 j pL8;let l:=a 0 k p99;let m:=A 1 pnt l;let n:=A 2 i m;let o:=B 2 pR paa8;let p:=D 2 pcp o;let q:=G 2 pAl p;let r:=D 0 paa9 paba;let s:=B 0 r pFU;let t:=E 1 q s;let u:=A 3 prX t;let v:=A 4 paad u;A 6 n v
abbrev pabb:=C 0 pqp pJU
abbrev pMH:=A 0 pu pdM
abbrev pabc:=C 0 piz pMH
abbrev pabd:=F 0 p89 ppW
abbrev pabe:=E 0 p9J psC
abbrev pabf:=let i:=O 0 peG per;let j:=H 0 p9k i;let k:=F 0 pabd j;let l:=E 0 pabc k;C 1 l pabe
abbrev pabg:=A 1 pe1 paa7
abbrev pMI:=let i:=D 0 pam pa0;B 1 i pMc
abbrev pah:=E 0 pdt pq
abbrev pabh:=B 0 pMk pah
abbrev pabi:=B 0 p9Y pabh
abbrev paGR:=let i:=A 0 pLt pabb;let j:=A 1 i pHy;let k:=A 4 j pJ5;let l:=D 1 pr7 pyB;let m:=B 1 l pabf;let n:=A 2 paaz m;let o:=A 9 k n;let p:=A 2 pabg pabg;let q:=A 1 pMI pMI;let r:=A 2 pyb q;let s:=E 0 pAm pabi;let t:=A 1 pjD s;let u:=A 2 r t;let v:=A 5 p u;let w:=A 9 paao v;A 18 o w
abbrev pabj:=let i:=A 5 p9r pKX;let j:=A 1 pny pny;let k:=A 2 p8c j;let l:=G 0 peF peF;let m:=F 0 py9 l;let n:=E 0 pKz m;let o:=A 1 pdP n;let p:=A 3 o paa3;let q:=A 5 k p;let r:=A 9 i q;let s:=A 18 paGN r;let t:=A 34 s paGO;let u:=A 1 paaL pHy;let v:=A 3 paP paP;let w:=A 6 u v;let x:=A 11 w paGQ;let y:=A 22 paGP x;let z:=A 35 y paGR;A 71 t z
abbrev pMJ:=A 3 pKS pe9
abbrev pabk:=let i:=A 2 paaE psz;let j:=A 6 i pMJ;let k:=A 2 paaD paai;let l:=A 6 k paaP;A 11 j l
abbrev paGS:=let i:=A 5 pKo pzq;let j:=X 6 0 0 (V pmu) pmu;let k:=E 0 pKO j;let l:=D 0 pm2 k;let m:=D 0 pdP p9z;let n:=B 1 l m;let o:=B 4 p9p pKH;let p:=A 8 n o;let q:=A 10 i p;let r:=A 1 psa phd;let s:=A 1 pfb pfb;let t:=A 2 pm4 s;let u:=A 4 r t;let v:=A 7 u pLe;let w:=A 3 psd pJJ;let x:=A 6 pLd w;let y:=A 13 v x;A 27 q y
abbrev pabl:=let i:=C 0 pg3 pzs;let j:=A 0 psj i;let k:=A 2 j p9q;let l:=A 1 pJ4 pbZ;let m:=A 3 l paP;let n:=A 6 k m;A 11 n p9M
abbrev pabm:=let i:=D 2 phd pdL;let j:=A 1 pcq pcq;let k:=C 2 j pLT;B 4 i k
abbrev psN:=E 0 pmX pm9
abbrev pAx:=A 1 pmt pfm
abbrev pabn:=H 1 p5L pdN
abbrev paGT:=let i:=A 5 pKD pKD;let j:=D 1 psN pnt;let k:=E 0 paa6 pzZ;let l:=C 1 pAx k;let m:=B 2 j l;let n:=E 0 pLm pm9;let o:=D 2 n p71;let p:=T 1 pe6 pabn;let q:=C 1 pfm p;let r:=C 2 q paaZ;let s:=B 4 o r;let t:=A 8 m s;A 11 i t
abbrev pnJ:=E 0 pjt pqf
abbrev pMK:=A 0 pnJ pnJ
abbrev pabo:=C 0 pfc pB
abbrev pabp:=B 0 ppV pabo
lemma paGU:Aug 1 7 7 0 28 0 3:=matrix_leaf (by decide)
abbrev pML:=F 0 paGU pxU
abbrev pabq:=F 0 pxU pML
abbrev pabr:=B 0 pe0 pI1
abbrev paGV:=let i:=A 2 pMK pz4;let j:=C 0 pyl phl;let k:=F 0 pmN j;let l:=E 0 pjI k;let m:=A 0 pg8 l;let n:=A 2 m pg7;let o:=A 3 i n;let p:=A 0 pabp pabq;let q:=A 0 pZi p;let r:=A 2 pMK q;let s:=E 0 pKA pabr;let t:=A 0 pcI s;let u:=A 0 pmQ p5j;let v:=A 1 t u;let w:=A 2 r v;A 4 o w
abbrev pabs:=L 0 pbE pca
abbrev pabt:=let i:=Z 1 0 0 paX (V pi);G 0 pabs i
abbrev pabu:=X 8 0 0 (V pe6) pe7
abbrev pMM:=let i:=A 2 p85 pIN;let j:=A 2 i psz;let k:=C 0 pabt pabu;let l:=C 1 pqL k;let m:=A 2 l pzh;let n:=A 4 psd m;A 7 j n
abbrev pabv:=A 1 pKn prT
abbrev pMN:=let i:=A 1 pri pzE;A 3 paP i
abbrev paGW:=let i:=A 2 p6q pmG;let j:=A 4 paaI i;let k:=A 2 p4M p42;let l:=A 4 pzm k;let m:=A 9 j l;let n:=A 3 pabv paa3;let o:=A 5 n p9t;let p:=A 0 pgy pJ9;let q:=A 1 pzh p;let r:=A 3 p4l q;let s:=A 5 pMN r;let t:=A 11 o s;A 22 m t
abbrev psO:=E 0 pm5 pyO
abbrev pabw:=A 2 pll pJw
abbrev pabx:=B 0 pdI paM
abbrev pMO:=let i:=L 3 pd pZ1;let j:=G 0 i pJh;X 7 3 0 (V j) pjH
abbrev paby:=let i:=A 1 pjC pdH;A 1 i pae
abbrev pj4:=A 1 ppT pzP
abbrev pMP:=B 0 pjZ pbl
abbrev pMQ:=B 0 pcl pg4
abbrev pabz:=A 1 phf pjv
abbrev paGX:=let i:=D 2 pAo pq2;let j:=B 0 p8D pqE;let k:=A 0 pMP j;let l:=C 0 pj4 k;let m:=B 2 i l;let n:=Z 12 0 3 (V (U pMQ)) (U pMO);let o:=A 2 pabz p2M;let p:=D 4 n o;let q:=A 2 p9x pyQ;let r:=B 1 paa9 pbn;let s:=D 1 pjN phh;let t:=C 1 pzb paI;let u:=B 2 s t;let v:=A 3 r u;let w:=C 5 q v;let x:=B 9 p w;A 16 m x
abbrev pabA:=A 0 pzE pIZ
abbrev pMR:=A 0 pjK pye
abbrev pAy:=D 0 pZ pa4
abbrev pcU:=C 0 pI pk
abbrev pabB:=B 0 pAy pcU
abbrev pabC:=O 0 pcp plu
lemma paGY:Aug 1 7 7 0 35 0 2:=matrix_leaf (by decide)
abbrev pabD:=let i:=G 0 pFG pabC;let j:=D 0 pGz pa6;let k:=D 0 pAl j;let l:=F 0 paGY k;F 0 i l
abbrev pabE:=let i:=C 0 ppt pwd;let j:=A 0 pabD pabD;A 0 i j
abbrev paGZ:=let i:=A 0 pZk p2Q;let j:=A 1 pMK i;let k:=A 1 pabA pabA;let l:=A 2 j k;let m:=B 0 prb prb;let n:=A 0 pbs m;let o:=A 0 n p3l;let p:=E 0 p97 p8J;let q:=A 1 o p;let r:=D 0 pbb pdv;let s:=B 0 r pcN;let t:=A 0 pabB s;let u:=A 0 pMR t;let v:=A 0 q u;let w:=A 1 pabE pabE;let x:=A 2 v w;A 3 l x
abbrev pabF:=A 2 pnj pmG
abbrev paG0:=let i:=A 3 pyZ pm3;let j:=A 2 pJq pyF;let k:=A 4 i j;let l:=A 5 pLz pLz;let m:=A 10 k l;let n:=A 4 pabF pabF;let o:=A 0 pJy pyr;let p:=C 0 pf3 o;let q:=A 1 p pL0;let r:=A 1 psq pMI;let s:=A 2 pbT r;let t:=A 3 q s;let u:=A 4 paae t;let v:=A 9 n u;A 17 m v
abbrev pabG:=let i:=A 2 p2N pnr;let j:=A 2 i paa4;let k:=A 4 pKp p53;let l:=A 8 j k;let m:=A 14 l pMM;let n:=A 29 paGV m;let o:=A 40 n paGW;let p:=A 0 pzI psO;let q:=A 3 pabw pabw;let r:=A 6 p q;let s:=E 3 pabx pMO;let t:=A 2 s pyG;let u:=A 2 paby prp;let v:=A 5 t u;let w:=A 10 r v;let x:=A 20 w paGX;let y:=A 6 x paGZ;let z:=A 36 y paG0;A 81 o z
abbrev paG1:=let i:=A 20 paGI paaj;let j:=A 5 paaO paaO;let k:=A 10 paGJ j;let l:=A 39 i k;let m:=A 25 paaR paaR;let n:=A 16 paGL paGM;let o:=A 33 m n;let p:=A 83 l o;let q:=A 139 p pabj;let r:=A 22 pabk pabk;let s:=A 47 r paGS;let t:=A 22 pabl pabl;let u:=A 6 pz3 pz3;let v:=A 7 pabm pabm;let w:=A 14 u v;let x:=A 21 w paGT;let y:=A 47 t x;let z:=A 91 s y;let q18:=A 159 z pabG;A 341 q q18
abbrev pabH:=A 5 p80 pyY
abbrev pabI:=let i:=A 0 pdw pMR;let j:=A 1 p8A i;A 6 j pMN
abbrev pnK:=A 0 pho prV
abbrev pMS:=L 0 plf pu
abbrev pabJ:=H 2 pMl p1l
abbrev pabK:=H 0 pnx pLY
abbrev pMT:=let i:=B 0 pAy pah;A 0 pabK i
abbrev paG2:=let i:=C 0 pW5 pbJ;let j:=A 1 i ppL;let k:=H 0 pMS pMk;let l:=B 0 k p9Z;let m:=E 0 p9w l;let n:=A 1 j m;let o:=A 2 p9l n;let p:=E 0 pabJ pLO;let q:=A 3 p4h p;let r:=H 1 psv paab;let s:=C 0 r pMT;let t:=A 1 pjD s;let u:=A 2 q t;A 5 o u
abbrev paG3:=let i:=A 3 p41 p33;let j:=A 5 p8k i;let k:=D 3 pnK p9N;let l:=B 4 k paay;let m:=D 1 p4Q prC;let n:=B 1 m pabf;let o:=A 2 l n;let p:=A 9 j o;let q:=A 1 prB pzk;let r:=A 3 q pJr;let s:=A 5 p8W r;let t:=A 10 s paG2;A 20 p t
abbrev pj5:=A 0 pj3 psh
abbrev pabL:=A 3 p5R prq
abbrev pabM:=A 1 pLA peU
abbrev pabN:=E 0 pLS pAd
abbrev paG4:=let i:=A 0 pzI pj5;let j:=A 3 i pzW;let k:=A 6 j pabL;let l:=D 1 pabM pdw;let m:=C 2 pdV pabN;let n:=B 4 l m;let o:=C 0 pjw pzs;let p:=D 2 o prm;let q:=B 3 p p8E;let r:=A 6 n q;let s:=A 14 k r;let t:=A 26 s p9m;A 52 paG3 t
abbrev paG5:=let i:=A 1 paaS pzU;let j:=A 5 i p7k;let k:=A 1 pLB paam;let l:=A 2 pyZ pJe;let m:=A 4 k l;let n:=A 8 j m;let o:=A 14 pMM pMM;let p:=A 28 n o;let q:=A 10 pabH pabH;let r:=A 11 pabI pabI;let s:=A 22 q r;let t:=A 42 p s;A 90 t paG4
abbrev pabO:=A 1 p8e pmZ
abbrev pabP:=B 0 pmO pbJ
abbrev paG6:=let i:=C 0 pabO pzN;let j:=A 1 pAq pfi;let k:=A 3 i j;let l:=A 6 k pz3;let m:=B 0 pgA pgA;let n:=A 0 pabP m;let o:=A 0 pnq n;let p:=A 1 pHt pjS;let q:=A 2 o p;let r:=H 1 p8d pjR;let s:=C 0 r pabu;let t:=E 0 pmP pzj;let u:=A 1 s t;let v:=A 3 u paP;let w:=A 6 q v;A 11 l w
lemma paG7:Aug 1 6 7 0 30 2 0:=matrix_leaf (by decide)
abbrev pabQ:=F 1 paG7 pLZ
abbrev pabR:=A 0 pbK pbj
abbrev pMU:=C 1 pabR pJN
abbrev pabS:=let i:=A 2 pKW pMU;let j:=A 4 pabv i;A 6 j pMN
abbrev paG8:=let i:=A 3 pAp pAp;let j:=A 6 i p9e;let k:=A 3 pME pME;let l:=B 0 pwQ pgz;let m:=A 0 pjq l;let n:=F 1 pLZ pabQ;let o:=A 2 m n;let p:=A 1 o pbT;let q:=A 3 pjr p;let r:=A 6 k q;let s:=A 12 j r;let t:=A 24 paG6 s;let u:=A 6 pMJ pMJ;let v:=A 5 pabL pjA;let w:=A 11 u v;let x:=A 13 pabS pabS;let y:=A 26 w x;A 49 t y
abbrev pabT:=A 1 pfm pbR
abbrev pabU:=A 0 pqt pye
abbrev pabV:=A 1 p8B pbR
abbrev pabW:=D 2 pb8 pqq
abbrev pabX:=let i:=B 0 pabW pt;O 3 peG i
abbrev paG9:=let i:=C 0 pg3 pmR;let j:=A 0 pAn i;let k:=A 1 pmg pmq;let l:=A 3 j k;let m:=A 2 pabT pabT;let n:=A 4 pKQ m;let o:=A 7 l n;let p:=D 1 psm pcw;let q:=C 2 pabU pL9;let r:=B 2 p q;let s:=E 3 pKO pMO;let t:=D 3 s pabV;let u:=O 0 pjo pdM;let v:=H 3 u pabX;let w:=a 0 v p9U;let x:=C 3 paby w;let y:=B 6 t x;let z:=A 12 r y;A 15 o z
abbrev pabY:=A 2 pg6 pLT
abbrev pabZ:=A 0 pfm pAf
abbrev pnL:=C 0 pie pQ
abbrev pab0:=A 0 pcD pnL
abbrev pab1:=A 0 pnz pab0
abbrev pab2:=let i:=O 1 ps pbH;let j:=D 1 pb8 pb8;let k:=B 2 pS j;let l:=O 2 pu k;let m:=H 2 i l;let n:=E 0 m pAk;let o:=A 3 pMm n;let p:=A 1 pMi p8w;let q:=A 2 paaJ p;A 4 o q
abbrev paHa:=let i:=A 2 p3Q p8l;let j:=A 3 i paaN;let k:=C 1 pabZ paaA;let l:=B 2 p9V k;let m:=C 1 pab1 pabe;let n:=B 2 p8t m;let o:=A 4 l n;let p:=A 8 j o;let q:=A 2 pabV pnl;let r:=A 4 q pKp;let s:=H 1 pmO pjR;let t:=B 0 phh pg4;let u:=A 1 s t;let v:=C 2 pKr u;let w:=A 2 v p5g;let x:=A 5 psd w;let y:=A 8 r x;let z:=A 9 pab2 pab2;let q18:=A 18 y z;A 35 p q18
lemma paHb:Aug 49 107 153 2613 0 0 0:=let i:=A 318 paGt paGD;let j:=A 42 paak paak;let k:=A 88 j p9o;let l:=A 151 k paGG;let m:=A 165 paaG paaG;let n:=A 330 l m;let o:=D 653 i n;let p:=A 177 pabj paG5;let q:=A 3 pabY pabY;let r:=A 6 p91 q;let s:=A 12 p9f r;let t:=A 24 paG9 s;let u:=A 50 t paHa;let v:=A 102 paG8 u;let w:=A 159 v pabG;let x:=A 357 p w;let y:=D 673 paG1 x;D 1315 o y
abbrev pab3:=E 0 pz8 pKR
abbrev pab4:=C 1 pIO pab3
abbrev pAz:=A 1 pvN pz
abbrev pcV:=A 0 pAz pmd
abbrev pMV:=A 0 pnB piL
abbrev pMW:=A 1 pcV pMV
abbrev pMX:=C 1 pql pm7
lemma paHc:Aug 1 2 3 0 2 1 1:=matrix_leaf (by decide)
abbrev pab5:=let i:=H 1 paHc pfQ;X 2 0 1 ppg (V i)
abbrev pMY:=A 1 pcu pMA
abbrev pAA:=let i:=A 1 pMY pmF;A 2 peK i
abbrev pj6:=A 1 pm5 pmY
abbrev pab6:=A 1 pqm pj6
abbrev pfn:=A 0 pas pbk
abbrev pdW:=A 0 ple pfn
abbrev pMZ:=C 1 pio pjL
abbrev pAB:=C 0 pMZ psm
abbrev pM0:=A 0 plo pbk
abbrev pnM:=C 0 pM0 prL
abbrev psP:=A 1 pnM pjS
abbrev psQ:=A 2 pAB psP
abbrev pj7:=A 0 pfS pJ
abbrev pj8:=A 0 pac pT
abbrev pfo:=A 0 pj7 pj8
abbrev pM1:=A 0 pw8 pjK
abbrev pAC:=A 1 pfo pM1
abbrev pab7:=let i:=C 1 piK pLV;A 2 i pAC
abbrev pAD:=A 3 pAB pAA
abbrev pM2:=A 1 pzF pmY
abbrev pj9:=A 1 pbL pfh
abbrev pAE:=A 0 pj9 ppm
abbrev pab8:=C 0 pMZ paaM
abbrev pbt:=C 1 pj8 pdQ
abbrev pnN:=A 1 psB pcv
abbrev pab9:=A 1 pbt pnN
abbrev pM3:=A 2 pab8 pab9
abbrev paHd:=let i:=A 2 pab4 pMW;let j:=D 0 pab5 pd;let k:=B 0 j pmM;let l:=E 0 k pKR;let m:=C 1 pMX l;let n:=A 3 m pAA;let o:=A 5 i n;let p:=A 1 pdW pxq;let q:=A 2 pab6 p;let r:=A 4 q psQ;let s:=A 8 o r;let t:=A 5 pab7 pAD;let u:=C 1 pIO pM2;let v:=A 1 pdz pAE;let w:=A 2 u v;let x:=A 4 w pM3;let y:=A 8 t x;A 17 s y
abbrev pM4:=C 1 plE pm7
abbrev pAF:=C 0 pM4 psm
abbrev paR:=A 0 pmI plV
abbrev pfp:=C 1 piQ paR
abbrev psR:=A 2 pfp pj4
abbrev pM5:=A 3 pAF psR
abbrev paca:=C 1 pi0 p3J
abbrev pacb:=C 0 paca pse
abbrev pb1:=A 0 pia per
abbrev phx:=A 0 plw pb1
abbrev pnO:=C 1 phx pdT
abbrev phy:=A 1 peM phk
abbrev psS:=A 1 pnO phy
abbrev psT:=A 2 pacb psS
abbrev pacc:=A 4 pM5 psT
abbrev pM6:=C 1 peo pjM
abbrev pM7:=C 0 pM6 pnC
abbrev pka:=C 1 pmd pjE
abbrev pacd:=A 1 pMr pm0
abbrev pace:=A 2 pka pacd
abbrev pnP:=A 0 pa2 pfc
abbrev pM8:=A 0 plw pnP
abbrev pacf:=let i:=B 0 pyc pyn;A 0 pnh i
abbrev pM9:=A 0 plS pyn
abbrev pkb:=A 1 pcL pM9
abbrev pNa:=A 1 pAc pkb
abbrev pAG:=C 1 pex pnc
abbrev pNb:=A 2 pka pnr
abbrev pNc:=C 0 pM6 pLX
abbrev pkc:=A 0 pas p6
abbrev pax:=A 0 pJl plV
abbrev pacg:=C 1 pkc pax
abbrev pach:=let i:=A 0 pgF pq3;A 1 i pcq
abbrev paci:=A 1 pacg pach
abbrev pAH:=A 2 pNc paci
abbrev pacj:=let i:=A 3 pM7 pace;let j:=C 0 p0u pabb;let k:=C 0 pM8 pacf;let l:=A 2 k pNa;let m:=A 2 j l;let n:=A 4 i m;let o:=S 0 psi psi;let p:=E 0 psi o;let q:=C 0 pAG p;let r:=A 3 q pNb;let s:=A 4 r pAH;A 9 n s
abbrev pNd:=A 1 pnH p7c
abbrev pack:=let i:=C 1 px4 pNd;A 2 i pAC
abbrev pacl:=G 1 p1J peu
abbrev pNe:=A 0 pacl pqS
abbrev pNf:=C 2 pj8 pNe
abbrev pAI:=A 1 pw8 pjV
abbrev pacm:=A 2 pNf pAI
abbrev pnQ:=a 0 pAb pjJ
abbrev pacn:=A 1 pM1 pXR
abbrev paco:=D 0 psl pMF
abbrev pnR:=A 0 pcl pb0
abbrev pNg:=A 1 pnR pcq
abbrev psU:=A 1 pjT pkb
abbrev pNh:=A 1 pNg psU
abbrev pAJ:=A 2 paco pNh
abbrev pacp:=let i:=C 1 pxB pxS;let j:=C 0 i pMG;let k:=A 4 j pacm;let l:=A 5 pack k;let m:=A 1 pnQ pnQ;let n:=A 2 m pacn;let o:=A 5 n pAJ;A 9 l o
abbrev pacq:=C 0 pZw pW1
abbrev pacr:=C 1 pFj p4y
abbrev pacs:=A 0 pacr pzJ
abbrev pb2:=C 1 pfn pcJ
abbrev pkd:=A 1 pll pcq
abbrev pNi:=A 2 pb2 pkd
abbrev pNj:=A 3 pacs pNi
abbrev psV:=E 0 pz8 pJz
abbrev psW:=A 0 pnB pso
abbrev pNk:=A 0 pgj psL
abbrev pact:=D 0 psr pMF
abbrev pnS:=A 1 plN pcE
abbrev pacu:=let i:=A 1 pnS pnS;A 2 pact i
abbrev pAK:=C 1 pwW pm7
abbrev pAL:=C 0 pAK psN
abbrev pnT:=A 1 pvE phk
abbrev pNl:=A 2 pbt pnT
abbrev pNm:=A 3 pAL pNl
abbrev pacv:=C 0 pAG pnC
abbrev pAM:=A 1 pfl pm0
abbrev pacw:=let i:=A 1 peK pAM;A 2 pacv i
abbrev pacx:=A 1 psU psU
abbrev pNn:=A 1 pmf pax
abbrev pNo:=A 2 pNn p86
abbrev pacy:=A 3 pAL pNo
abbrev psX:=A 1 pv0 pad
abbrev pacz:=A 1 psX phu
abbrev pacA:=A 2 pacv pacz
abbrev pacB:=D 0 pAs p8n
abbrev pacC:=A 1 pnI pnI
abbrev pNp:=A 1 phy phy
abbrev pacD:=A 2 pMv pNp
abbrev paHe:=let i:=A 4 pNm pacw;let j:=F 0 pgr pgr;let k:=E 0 pzG j;let l:=D 0 pAg k;let m:=A 2 l pacx;let n:=E 0 pnH p7d;let o:=C 0 pMo n;let p:=A 2 o paaH;let q:=A 5 m p;let r:=A 10 i q;let s:=A 4 pacy pacA;let t:=A 2 pacB pacC;let u:=A 5 t pacD;let v:=A 10 s u;A 19 r v
abbrev paHf:=let i:=A 9 pacc pacc;let j:=A 18 i pacj;let k:=A 36 paHd j;let l:=A 0 phx phx;let m:=A 1 psH psH;let n:=A 2 l m;let o:=A 2 pacq n;let p:=A 5 o pNj;let q:=D 1 psV pj6;let r:=A 1 psW pNk;let s:=A 2 q r;let t:=A 5 s pacu;let u:=A 9 p t;let v:=A 17 pacp u;let w:=A 38 v paHe;A 73 k w
abbrev pacE:=B 0 ppX pcu
abbrev pacF:=A 0 pacE pi4
abbrev pfq:=A 1 pcc peA
abbrev pke:=A 1 pas pfq
abbrev psY:=A 0 paY pP
abbrev phz:=A 0 pke psY
abbrev pnU:=A 0 peP psB
abbrev pnV:=A 1 phz pnU
abbrev pacG:=C 1 pwh pxS
abbrev pacH:=let i:=E 0 psw pLi;C 0 pacG i
abbrev psZ:=C 1 pfn pdU
abbrev pacI:=A 1 psZ pAx
abbrev pacJ:=A 2 pacH pacI
abbrev pNq:=let i:=C 1 pacF pNd;let j:=A 2 i pnV;A 4 j pacJ
abbrev pacK:=D 0 pbA pdi
abbrev pAN:=A 0 pcA pfe
abbrev pkf:=A 0 psH peM
abbrev pacL:=let i:=C 0 pacK pAN;A 1 i pkf
abbrev ps0:=A 0 pe3 pmf
abbrev pacM:=let i:=A 1 pjp pl2;A 2 psB i
abbrev ps1:=A 0 pdn pb1
abbrev pacN:=C 1 ps1 paR
abbrev pacO:=A 1 psL pcS
abbrev pacP:=A 1 pacN pacO
abbrev pacQ:=let i:=A 2 ps0 pacM;let j:=A 3 pacL i;let k:=A 2 pacP psS;A 4 j k
abbrev ps2:=A 0 py3 pbG
abbrev pNr:=C 0 ph8 ps2
abbrev pacR:=B 1 pr1 prF
abbrev pacS:=A 2 pjw pacR
abbrev pNs:=C 3 pNr pacS
abbrev pacT:=A 3 pNs pAA
abbrev pAO:=let i:=C 1 pwN pJX;C 0 i psN
abbrev pfr:=A 0 pbG pdS
abbrev pfs:=C 0 pke pfr
abbrev pAP:=A 2 pfs pdV
abbrev ps3:=A 3 pAO pAP
abbrev pacU:=A 5 pacT ps3
abbrev pnW:=C 1 ph2 pax
abbrev pAQ:=A 1 pj9 pcE
abbrev pNt:=A 2 pnW pAQ
abbrev ps4:=C 1 pvF pcJ
abbrev pacV:=let i:=A 2 ps4 paar;let j:=A 3 pNt i;let k:=A 1 pj9 pnz;let l:=A 2 pacg k;let m:=A 2 pb2 pNa;let n:=A 3 l m;A 6 j n
abbrev pAR:=A 1 pas pbi
abbrev pacW:=let i:=C 1 pIk psA;let j:=A 0 pAR pqP;let k:=A 0 psH pAv;let l:=A 1 j k;A 2 i l
abbrev pacX:=D 1 pM2 pM2
abbrev pNu:=D 0 pzT psy
abbrev pNv:=A 0 pcz pav
abbrev pNw:=A 0 pfc pa4
abbrev ps5:=A 0 pcu pNw
abbrev pb3:=A 1 pak pbh
abbrev ps6:=A 1 p4 pb3
abbrev pNx:=let i:=E 0 pjb pat;let j:=C 1 pgp i;C 1 j pzY
abbrev pacY:=C 0 pmd pcN
abbrev pacZ:=let i:=D 1 plX pq6;let j:=C 0 p6g pzl;let k:=B 0 i j;E 1 p93 k
abbrev pac0:=let i:=C 1 ps6 pax;let j:=A 2 i pNx;let k:=A 1 pacY pacZ;A 1 j k
abbrev pnX:=D 0 pdm pcR
abbrev ps7:=B 1 pnX pnX
abbrev pkg:=D 0 pfg pbj
abbrev pAS:=D 0 pfh paM
abbrev pnY:=B 1 pkg pAS
abbrev pNy:=A 2 ps7 pnY
abbrev pAT:=A 1 pnT pnN
abbrev paHg:=let i:=A 1 pnB pnB;let j:=A 2 phz i;let k:=A 1 pbs peC;let l:=A 0 k ps5;let m:=A 1 pdW l;let n:=A 2 j m;let o:=A 5 n pac0;let p:=A 0 pj3 pj3;let q:=D 0 pab3 p;let r:=A 4 q pNy;let s:=A 3 pAT pAT;let t:=A 6 r s;A 11 o t
abbrev pAU:=A 1 pO psM
abbrev pnZ:=A 1 pAU pcq
abbrev pac1:=A 2 psZ pnZ
abbrev pac2:=let i:=C 0 pcj pno;let j:=C 3 i pAg;A 3 j pac1
abbrev pac3:=A 6 pacw pac2
abbrev ps8:=A 1 pjX pzP
abbrev pAV:=A 1 pnN pnN
abbrev pac4:=let i:=D 0 pabM pnD;let j:=A 1 pdV ps8;let k:=A 3 i j;let l:=C 0 pnq psK;let m:=A 2 l pAV;let n:=A 5 k m;A 11 pac3 n
lemma paHh:Aug 1 3 3 0 4 1 1:=matrix_leaf (by decide)
abbrev pAW:=E 0 paHh pn
abbrev pft:=A 0 p4 pQ
abbrev phA:=C 1 pft pad
abbrev ps9:=A 1 peP pj0
abbrev pta:=A 2 phA ps9
abbrev pn0:=A 1 pnW psU
abbrev ptb:=A 0 pj3 phr
abbrev pac5:=D 0 psV ptb
abbrev ptc:=D 0 pbj pns
abbrev pAX:=D 0 paM plM
abbrev pNz:=B 0 ptc pAX
abbrev pNA:=D 1 pbK pbK
abbrev pNB:=D 1 pdN pdN
abbrev pac6:=A 0 pdm pal
abbrev pac7:=let i:=O 0 pp phY;G 1 i pm1
abbrev pac8:=A 0 pac7 p3B
abbrev pNC:=C 1 pac6 pac8
abbrev pac9:=let i:=A 0 pj1 pju;A 0 pgy i
abbrev pada:=let i:=D 1 psa pyH;let j:=A 1 pNC pac9;A 3 i j
abbrev paHi:=let i:=C 0 pAW pY;let j:=A 1 i pbK;let k:=A 1 j pbW;let l:=A 2 pb2 k;let m:=A 3 l pta;let n:=A 2 psR pn0;let o:=A 5 m n;let p:=B 2 pNA pNB;let q:=A 4 pNz p;let r:=A 4 pac5 q;let s:=A 6 r pada;let t:=A 11 o s;A 22 pac4 t
abbrev paHj:=let i:=A 7 pNq pNq;let j:=A 8 pacQ pacQ;let k:=A 16 i j;let l:=A 11 pacU pacU;let m:=A 12 pacV pacV;let n:=A 24 l m;let o:=A 46 k n;let p:=A 5 pacW ps3;let q:=A 1 pgj pgj;let r:=A 1 q pnU;let s:=A 3 pacX r;let t:=A 1 pNv peR;let u:=A 1 t pnI;let v:=A 2 pNu u;let w:=A 5 s v;let x:=A 10 p w;let y:=A 21 x paHg;let z:=A 43 y paHi;A 83 o z
abbrev padb:=C 1 plP pqV
abbrev pbu:=A 0 pxk phx
abbrev ptd:=A 0 pAc pjT
abbrev padc:=A 1 pbu ptd
abbrev padd:=A 2 padb padc
abbrev pade:=let i:=A 2 pNn pNx;let j:=A 3 pacH i;let k:=A 5 padd j;let l:=C 1 pwm pz9;let m:=A 2 l pnV;let n:=A 4 m psT;A 8 k n
abbrev padf:=A 1 pfp pcP
abbrev pAY:=A 2 pM7 padf
abbrev pAZ:=A 4 ps3 pAY
abbrev pND:=A 0 pAK p8g
abbrev pNE:=A 2 pmp pLL
abbrev pNF:=let i:=A 3 pND pNE;A 4 i psT
abbrev pn1:=A 1 pqt pcG
abbrev pte:=A 1 pb2 pn1
abbrev pNG:=A 2 pNc pte
abbrev padg:=A 4 pNG pNG
abbrev ptf:=E 0 pz8 pjJ
abbrev ptg:=A 0 pdC pqP
abbrev padh:=let i:=A 1 px4 ptf;let j:=A 1 ptg pkf;A 2 i j
abbrev pA0:=A 1 psw pzd
abbrev padi:=let i:=D 0 pN pN;D 0 px3 i
abbrev padj:=D 0 psl pnv
abbrev padk:=A 1 pn1 pn1
abbrev padl:=let i:=A 5 padh ps3;let j:=D 1 pA0 ptf;let k:=C 1 padi pAu;let l:=A 1 k pAE;let m:=A 2 j l;let n:=A 2 padj padk;let o:=A 5 m n;A 9 i o
abbrev padm:=C 0 pabt pyO
abbrev pA1:=A 0 pll pnR
abbrev pNH:=A 1 pbu pA1
abbrev pA2:=E 0 pAb prI
abbrev padn:=D 1 pA2 pA2
abbrev pNI:=A 0 pgk pmt
abbrev pado:=A 1 pw9 pNI
abbrev pNJ:=A 2 pAF pn0
abbrev padp:=A 1 pqt pjV
abbrev padq:=A 1 pAx padp
abbrev padr:=D 0 pjY psK
abbrev pads:=A 1 pIC pn1
abbrev pNK:=A 2 padr pads
abbrev pNL:=D 0 phs pj5
abbrev padt:=let i:=A 0 pso pej;A 0 pfi i
abbrev padu:=let i:=D 0 pAg pnv;let j:=A 2 i padq;let k:=A 1 pNL padt;let l:=A 4 j k;A 9 pAZ l
abbrev paHk:=let i:=C 1 pi2 padm;let j:=A 2 i pNH;let k:=A 4 j pacA;let l:=A 2 padn pado;let m:=A 5 l pAJ;let n:=A 9 k m;let o:=A 17 padl n;let p:=A 3 pM7 pta;let q:=A 4 p pNJ;let r:=D 0 pAs pnK;let s:=A 2 r padq;let t:=A 5 s pNK;let u:=A 10 q t;let v:=A 18 u padu;A 37 o v
abbrev padv:=A 0 piM ps1
abbrev pth:=A 0 pj9 plN
abbrev padw:=A 1 padv pth
abbrev pti:=C 0 peE paD
abbrev pA3:=A 0 pAU pnR
abbrev padx:=let i:=A 1 pq6 pMA;let j:=A 2 pfl i;let k:=A 2 pfo j;let l:=A 3 pacL k;let m:=A 2 psS psS;A 4 l m
abbrev pfu:=C 1 psY paQ
abbrev pNM:=A 1 pfu pfi
abbrev pady:=F 0 pLI p8H
abbrev pNN:=E 0 pH9 pady
abbrev pNO:=A 2 pg pqq
abbrev padz:=C 1 pNO pa8
abbrev pA4:=A 0 pzO pFI
abbrev pNP:=let i:=A 0 pAR php;let j:=A 1 pmt pA4;A 1 i j
abbrev pA5:=A 2 psX pnF
abbrev pNQ:=A 2 pA5 psP
abbrev paHl:=let i:=A 2 pNl pNM;let j:=A 0 padz pyn;let k:=A 3 pmV j;let l:=A 3 ps5 k;let m:=A 3 pNN l;let n:=A 2 m pNP;let o:=A 5 i n;let p:=A 0 pL4 pL4;let q:=C 0 paj p;let r:=A 0 q p6;let s:=C 1 r paQ;let t:=A 2 s ps9;let u:=A 2 t pn0;let v:=A 5 pNQ u;A 10 o v
abbrev paHm:=let i:=A 2 padb padw;let j:=A 4 i pM3;let k:=C 1 pXC pqV;let l:=A 0 pti phx;let m:=A 1 l pA3;let n:=A 2 k m;let o:=A 4 n pAY;let p:=A 7 j o;let q:=A 8 padx padx;let r:=A 16 p q;let s:=A 9 pac3 pAZ;let t:=A 20 s paHl;A 39 r t
abbrev padA:=C 1 pxO psA
abbrev ptj:=A 1 pac pz
abbrev phB:=A 0 ptj pft
abbrev ptk:=A 1 pabc pzP
abbrev ptl:=A 1 phB ptk
abbrev padB:=C 1 pei pgh
abbrev padC:=E 0 pjt p3D
abbrev padD:=C 0 padB padC
abbrev pA6:=A 1 pfs ps8
abbrev pNR:=A 1 pj9 pj9
abbrev pNS:=A 0 pNg pabU
abbrev padE:=A 0 piQ piQ
abbrev pNT:=E 0 pacK pMy
abbrev padF:=let i:=D 0 psA paaV;let j:=B 2 pjd pYs;let k:=F 0 pxf pGn;let l:=C 0 j k;A 2 i l
abbrev ptm:=A 1 pcP pcP
abbrev paHn:=let i:=A 2 padA ptl;let j:=A 2 padD pA6;let k:=A 3 i j;let l:=D 0 ptb ptb;let m:=A 1 pNR pNI;let n:=A 3 l m;let o:=B 1 pjC pjC;let p:=A 2 pjw o;let q:=D 0 p pAo;let r:=A 1 q pNS;let s:=A 4 n r;let t:=A 7 k s;let u:=A 1 padE pnU;let v:=A 1 pNH u;let w:=A 1 pNT phu;let x:=A 1 pacI w;let y:=A 3 v x;let z:=A 2 ptm ptm;let q18:=A 4 padF z;let q19:=A 7 y q18;A 13 t q19
abbrev padG:=A 0 pgB pgB
abbrev pNU:=A 1 pbL pcO
abbrev padH:=A 1 pNU phj
abbrev padI:=A 2 pacN padH
abbrev pNV:=A 1 pNU pdh
abbrev pNW:=A 2 pNV pj4
abbrev pA7:=A 1 ps9 pnS
abbrev padJ:=A 3 pta pace
abbrev pNX:=A 1 pMj pAM
abbrev padK:=let i:=A 2 peP pabz;let j:=A 2 i pAQ;A 2 j pNX
abbrev paHo:=let i:=C 0 pgc padG;let j:=C 3 i psr;let k:=A 3 j pNb;let l:=A 3 pNc padI;let m:=A 5 k l;let n:=A 4 pNL pNW;let o:=D 0 pzI pnC;let p:=A 3 o pA7;let q:=A 6 n p;let r:=A 13 m q;let s:=A 6 padJ padJ;let t:=A 7 padK padK;let u:=A 14 s t;A 26 r u
abbrev padL:=B 1 plH pM9
abbrev padM:=A 1 psw padL
abbrev ptn:=A 0 pyN pdA
abbrev pNY:=C 0 pM8 ptn
abbrev pA8:=A 3 pNY paax
abbrev padN:=A 1 phb pmZ
abbrev padO:=A 1 pkf pkf
abbrev padP:=let i:=D 1 pA2 padN;A 2 i padO
abbrev padQ:=A 5 padP pNK
abbrev paHp:=let i:=C 1 pGR padM;let j:=A 2 i ptl;let k:=A 3 pacb pA8;let l:=A 5 j k;let m:=A 9 l padQ;let n:=A 4 pacW pAY;let o:=D 1 pj6 pj6;let p:=A 1 pAE pAE;let q:=A 2 o p;let r:=D 0 paa0 pz0;let s:=A 1 phu phu;let t:=A 2 r s;let u:=A 5 q t;let v:=A 9 n u;A 17 m v
abbrev pNZ:=A 1 phA pnS
abbrev pN0:=A 2 pAO pNZ
abbrev padR:=let i:=A 0 ps5 pLP;A 0 pjS i
abbrev pN1:=let i:=C 0 paca pLE;A 2 i pNZ
abbrev padS:=let i:=B 1 piy piy;let j:=A 1 i pgu;let k:=D 0 j p8m;A 2 k pacC
abbrev padT:=A 0 phr pmW
abbrev padU:=D 0 pMu padT
abbrev paHq:=let i:=A 4 pAD pN0;let j:=A 2 pacB pacx;let k:=D 0 phs pzK;let l:=A 1 k padR;let m:=A 4 j l;let n:=A 9 i m;let o:=A 3 pAB pA5;let p:=A 4 o pN1;let q:=A 1 padU pNS;let r:=A 4 padS q;let s:=A 9 p r;let t:=A 18 n s;A 36 paHp t
abbrev padV:=C 1 pG8 pLV
abbrev padW:=A 0 ps6 pkc
abbrev pA9:=A 1 pdo psM
abbrev padX:=A 0 pA9 psL
abbrev padY:=A 1 pli phj
abbrev pN2:=A 1 pfs padY
abbrev paHr:=let i:=A 1 padW padX;let j:=A 2 padV i;let k:=A 2 pAB pN2;let l:=A 4 j k;let m:=A 0 piJ pdj;let n:=A 1 pyK p4P;let o:=D 2 m n;let p:=B 0 p8K p2k;let q:=A 1 pjp psM;let r:=A 2 pmt q;let s:=A 2 p r;let t:=A 2 o s;let u:=A 5 t pacu;A 9 l u
abbrev phC:=A 1 p4 pdr
abbrev pn2:=A 0 phC pfn
abbrev padZ:=A 1 pn2 pkf
abbrev pBa:=E 0 pAb pys
abbrev pN3:=let i:=A 1 pfi pfi;A 2 pMv i
abbrev pad0:=C 1 pHj pjM
abbrev pad1:=A 2 peK pst
abbrev pad2:=D 0 paa1 pnp
abbrev pad3:=C 0 pcc paJ
abbrev pBb:=A 0 pgG pad3
abbrev pad4:=A 1 pBb pmF
abbrev pto:=A 1 pnN pad4
abbrev pN4:=A 2 pad2 pto
abbrev pad5:=D 0 psF pzK
abbrev pad6:=A 0 pjX psu
abbrev pad7:=A 0 pn1 pad6
abbrev pN5:=C 0 p7 pQ
abbrev pBc:=A 2 pNu pNh
abbrev pad8:=let i:=A 1 p8F pqY;D 0 i pAo
abbrev pad9:=let i:=A 0 peM psI;A 0 pcP i
abbrev paea:=let i:=A 1 pad8 pad9;A 4 pBc i
abbrev paHs:=let i:=A 0 pad0 pj5;let j:=A 3 i pad1;let k:=A 4 j pNJ;let l:=A 1 pad5 pad7;let m:=A 4 pN4 l;let n:=A 9 k m;let o:=A 1 pjc pjL;let p:=B 0 pnn pmB;let q:=A 0 pabP p;let r:=C 0 o q;let s:=A 3 r pad1;let t:=A 1 pN5 pdQ;let u:=A 1 t p9B;let v:=A 2 pAF u;let w:=A 4 s v;let x:=A 9 w paea;A 18 n x
abbrev paeb:=A 0 paH pxG
abbrev paec:=A 2 paeb pNR
abbrev paed:=A 0 pKA pjI
abbrev pBd:=D 0 pba pjG
abbrev pN6:=A 2 pdV pAI
abbrev paHt:=let i:=A 2 paec pNH;let j:=A 2 pNo pNM;let k:=A 5 i j;let l:=D 0 psV paed;let m:=D 0 pcR pmr;let n:=B 0 pBd m;let o:=D 1 pfg pfg;let p:=D 1 pfh pfh;let q:=B 2 o p;let r:=A 4 n q;let s:=A 4 l r;let t:=A 1 pN6 pad7;let u:=A 5 s t;A 10 k u
abbrev pN7:=A 1 pka pjU
abbrev pN8:=A 2 pAP pN7
abbrev pBe:=A 0 pNU pli
abbrev pn3:=D 0 pbK par
abbrev pBf:=B 1 pn3 pn3
abbrev paee:=A 0 pcL pMq
abbrev paef:=let i:=A 0 pBb paee;A 0 phy i
abbrev paHu:=let i:=A 1 ps0 pA3;let j:=A 2 pAC i;let k:=A 2 pta padf;let l:=A 5 j k;let m:=A 2 pnY pBf;let n:=A 4 pac5 m;let o:=A 1 pN6 pad9;let p:=A 5 n o;let q:=A 10 l p;let r:=A 19 pacp q;let s:=A 4 psT psT;let t:=A 9 s paea;let u:=A 2 pA8 pacP;let v:=A 2 pNZ pN7;let w:=A 4 u v;let x:=A 2 pj4 pj4;let y:=A 1 x paef;let z:=A 2 pto pto;let q18:=A 4 y z;let q19:=A 9 w q18;let q20:=A 18 t q19;A 35 r q20
abbrev paHv:=let i:=A 2 padV padZ;let j:=A 4 i psQ;let k:=D 1 pBa pBa;let l:=A 1 ptk ptk;let m:=A 2 k l;let n:=A 5 m pN3;let o:=A 9 j n;let p:=A 17 paHr o;let q:=A 36 p paHs;let r:=A 70 paHq q;let s:=A 20 padl paHt;let t:=A 2 pA6 pA6;let u:=A 4 pN8 t;let v:=A 1 ptk pBe;let w:=A 2 padO v;let x:=A 6 w pada;let y:=A 10 u x;let z:=A 19 padu y;let q18:=A 37 s z;let q19:=A 72 q18 paHu;A 147 r q19
abbrev paeg:=C 0 pGv pno
abbrev paeh:=A 2 pfp pNV
abbrev paei:=let i:=A 3 paeg phs;A 3 i paeh
abbrev paej:=A 1 pNR pw9
abbrev paek:=let i:=T 3 pj3 psk;D 0 i psN
abbrev pael:=C 1 pen pYi
abbrev paem:=let i:=A 1 pq6 pl2;let j:=A 2 pjX i;let k:=A 2 pn2 j;let l:=A 3 pael k;A 5 l ps3
abbrev pN9:=A 1 pg4 paI
abbrev paHw:=let i:=C 1 pqm pnQ;let j:=A 3 i paec;let k:=A 6 j paei;let l:=A 1 pzG pJ0;let m:=D 1 l psA;let n:=A 3 m paej;let o:=A 1 pst pAM;let p:=A 3 paek o;let q:=A 6 n p;let r:=A 11 k q;let s:=A 1 pgk pgk;let t:=A 1 s pNk;let u:=A 3 pacX t;let v:=A 2 prs pacR;let w:=D 0 v psm;let x:=A 1 pN9 peR;let y:=A 1 x phu;let z:=A 3 w y;let q18:=A 6 u z;let q19:=A 11 paem q18;A 21 r q19
abbrev pBg:=C 1 pj7 pdQ
abbrev pBh:=A 1 pw8 pcG
abbrev paen:=A 0 pbO pdp
abbrev pOa:=C 0 pi4 paen
abbrev paeo:=A 2 pnZ pnZ
abbrev paep:=C 0 ppc ps2
abbrev pOb:=let i:=C 3 pNr pzT;A 3 i psR
abbrev paHx:=let i:=A 2 pBg pBh;let j:=A 4 pNs i;let k:=C 3 pOa pjY;let l:=A 3 k pAP;let m:=A 6 j l;let n:=A 4 padU paeo;let o:=A 2 pkd pkd;let p:=A 4 pLB o;let q:=A 7 n p;let r:=A 14 m q;let s:=A 3 paep pnq;let t:=A 3 s pNE;let u:=A 6 t pOb;let v:=D 0 psj padT;let w:=A 4 v pN6;let x:=A 2 pAq pBh;let y:=A 4 p84 x;let z:=A 7 w y;let q18:=A 14 u z;A 26 r q18
abbrev pn4:=H 1 pfV pcr
abbrev paeq:=A 1 pn4 pn4
abbrev paer:=let i:=C 2 pcj paeq;C 0 i pnJ
abbrev pBi:=D 0 pbH peG
abbrev paes:=let i:=C 0 ps1 png;let j:=C 1 pgp pBi;let k:=C 1 j paaY;A 2 i k
abbrev paet:=let i:=A 2 prs pLk;D 0 i psO
abbrev pOc:=C 0 phx pe8
abbrev paeu:=let i:=A 2 pOc pMB;A 2 paer i
abbrev paev:=A 0 pjT pyA
abbrev paew:=A 0 pMj paev
abbrev paHy:=let i:=A 2 paer paes;let j:=A 4 pab7 i;let k:=D 1 pxy pxy;let l:=A 1 pth pth;let m:=A 2 k l;let n:=A 0 pIC pad6;let o:=A 1 paet n;let p:=A 4 m o;let q:=A 8 j p;let r:=A 4 pack paeu;let s:=A 1 psW psW;let t:=A 2 padn s;let u:=C 0 pjY pzJ;let v:=A 1 u paew;let w:=A 4 t v;let x:=A 8 r w;A 16 q x
abbrev paex:=C 0 pM4 pnD
abbrev paey:=let i:=A 1 pbt pad4;A 2 paex i
abbrev paez:=let i:=F 0 pe6 pe6;E 0 pm5 i
abbrev paeA:=D 0 psr paez
abbrev paeB:=D 0 pMu psO
abbrev paeC:=let i:=A 0 psB pgZ;A 0 phy i
abbrev pOd:=A 1 pNL paeC
abbrev paeD:=C 0 pAK pzN
abbrev paeE:=A 3 paeD pNt
abbrev paeF:=A 1 peP peP
abbrev paeG:=A 1 pka pdw
abbrev pOe:=B 0 pdI pch
abbrev pBj:=D 0 ph6 pba
abbrev pBk:=B 1 pBj pnX
abbrev ptp:=B 1 pkg pkg
abbrev pOf:=A 2 pBk ptp
abbrev paeH:=A 2 phv phv
abbrev paHz:=let i:=A 1 phB pBe;let j:=A 2 pab4 i;let k:=A 5 j paeE;let l:=A 9 k padQ;let m:=A 2 pbu paeF;let n:=A 2 m pnV;let o:=A 2 pNE paeG;let p:=A 5 n o;let q:=A 0 pOe pOe;let r:=D 0 pNd q;let s:=A 4 r pOf;let t:=A 1 paeH padR;let u:=A 5 s t;let v:=A 10 p u;A 20 l v
abbrev paeI:=C 1 ph8 pnc
abbrev paeJ:=A 5 pAJ pAJ
abbrev pOg:=A 1 pj4 pcP
abbrev paeK:=let i:=D 0 pv1 pcu;let j:=C 0 pMH pjG;B 0 i j
abbrev paeL:=let i:=E 0 padi paeK;A 0 pnN i
abbrev paeM:=let i:=A 2 ps9 ps9;A 1 i paeL
abbrev paHA:=let i:=C 0 paeI psO;let j:=A 2 i psP;let k:=A 3 pac2 j;let l:=A 10 k paeJ;let m:=A 2 paci pte;let n:=A 3 pA5 pAA;let o:=A 6 m n;let p:=A 1 pnF phu;let q:=A 3 p pOg;let r:=A 5 q paeM;let s:=A 11 o r;let t:=A 21 l s;A 40 paHz t
abbrev ptq:=A 0 pc7 pkc
abbrev paeN:=A 1 ptq psW
abbrev pOh:=A 3 pab8 pNi
abbrev paeO:=A 2 pact pNp
abbrev ptr:=D 0 pba pba
abbrev pOi:=D 0 pcR pcR
abbrev pOj:=B 0 ptr pOi
abbrev pOk:=D 1 peL pfg
abbrev paeP:=let i:=D 1 paq pfh;B 2 pOk i
abbrev pBl:=A 4 pOj paeP
abbrev paHB:=let i:=C 1 plP padm;let j:=A 2 i paeN;let k:=A 5 j pOh;let l:=A 1 phb peU;let m:=D 1 pBa l;let n:=A 2 m pado;let o:=A 5 n paeO;let p:=A 9 k o;let q:=A 2 pMW pMW;let r:=A 5 q pac0;let s:=A 0 pAt pAt;let t:=D 0 pnQ s;let u:=A 4 t pBl;let v:=A 2 pkd pNa;let w:=A 1 v padt;let x:=A 5 u w;let y:=A 10 r x;A 19 p y
abbrev pOl:=A 2 paco pto
lemma paeQ:Aug 1 2 3 0 1 0 2:=matrix_leaf (by decide)
abbrev pts:=C 0 paeQ pi
abbrev paeR:=let i:=D 0 pkX pts;let j:=C 1 i pbi;A 1 pcL j
abbrev paHC:=let i:=A 5 pOl pOl;let j:=A 10 pNF i;let k:=A 5 pNQ pNQ;let l:=D 0 pAW ph;let m:=A 0 l par;let n:=A 1 m pbW;let o:=A 1 pAQ n;let p:=A 1 pjK paeR;let q:=A 1 pnT p;let r:=A 3 o q;let s:=A 5 r paeM;let t:=A 11 k s;A 21 j t
abbrev paHD:=let i:=A 53 paHw paHx;let j:=A 4 paey paey;let k:=A 2 paeA pads;let l:=A 1 paeB paeC;let m:=A 4 k l;let n:=A 9 j m;let o:=A 4 pOd pOd;let p:=A 8 padg o;let q:=A 16 n p;let r:=A 33 paHy q;let s:=A 65 i r;let t:=A 40 paHB paHC;let u:=A 77 paHA t;A 155 s u
abbrev paHE:=let i:=A 159 paHf paHj;let j:=A 17 pade pade;let k:=A 9 pAZ pAZ;let l:=A 8 pNF padg;let m:=A 17 k l;let n:=A 35 j m;let o:=A 72 n paHk;let p:=A 50 paHn paHo;let q:=A 76 paHm p;let r:=A 146 o q;let s:=A 287 i r;let t:=A 316 paHv paHD;A 604 s t
abbrev paeS:=let i:=A 2 pacs pab9;A 4 padd i
abbrev paeT:=C 0 pM4 pnJ
abbrev paeU:=A 2 paeT pA6
abbrev paHF:=let i:=A 8 paeS paeS;let j:=A 4 padh pAY;let k:=A 7 j pNq;let l:=A 15 i k;let m:=A 4 pNj paeU;let n:=A 4 pN0 pN0;let o:=A 8 m n;let p:=A 2 pAO pN7;let q:=A 4 p paeu;let r:=A 2 pND paeG;let s:=A 4 r pNJ;let t:=A 8 q s;let u:=A 16 o t;A 33 l u
abbrev paeV:=let i:=E 0 psi pzc;A 0 pAK i
abbrev paeW:=A 0 pMY pBb
abbrev paeX:=let i:=A 1 ptq pNk;let j:=A 2 pab6 i;let k:=A 1 pfu pWO;let l:=A 2 paeV k;let m:=A 4 j l;let n:=D 1 pA0 pA0;let o:=A 1 paeW pnU;let p:=A 2 n o;let q:=A 0 pAM paev;let r:=A 1 pad5 q;let s:=A 4 p r;A 8 m s
abbrev pOm:=let i:=D 0 pnq pj5;A 1 i paew
abbrev paeY:=let i:=A 2 pAL pNM;let j:=A 4 i paeU;let k:=D 0 pzT pnK;let l:=A 2 k ptm;let m:=A 4 l pOm;A 9 j m
abbrev paeZ:=A 2 padI pte
abbrev paHG:=let i:=A 2 pael ptl;let j:=A 4 i pAH;let k:=C 1 pJ9 p2L;let l:=A 2 k paeN;let m:=A 4 l pN1;let n:=A 7 j m;let o:=A 2 pnV pnV;let p:=A 5 o paeZ;let q:=A 2 ptl ptl;let r:=A 2 pn0 pn0;let s:=A 4 q r;let t:=A 8 p s;A 17 n t
abbrev pae0:=C 0 pql psg
abbrev pae1:=C 3 pae0 psr
abbrev pBm:=C 1 phC pcJ
abbrev pae2:=let i:=A 2 pBm pnT;let j:=A 4 pae1 i;A 6 j pacT
abbrev pOn:=A 1 paH pad
lemma pOo:Aug 1 5 5 0 20 0 1:=matrix_leaf (by decide)
abbrev ptt:=X 20 0 0 (V pOo) pOo
abbrev pcW:=F 0 pOo ptt
abbrev pae3:=let i:=D 0 pF peD;let j:=B 0 i pbC;A 0 pcW j
abbrev pae4:=A 0 pzO pae3
abbrev pBn:=A 1 pqP paR
abbrev pae5:=A 2 pfu pBh
abbrev paHH:=let i:=A 2 pOn pdV;let j:=A 3 i pNb;let k:=A 1 pLx pjE;let l:=A 1 pdG paI;let m:=A 1 l pae4;let n:=A 2 k m;let o:=A 3 n pA8;let p:=A 7 j o;let q:=A 2 pNf pdV;let r:=A 3 q pta;let s:=A 2 pBn pnZ;let t:=A 3 s pae5;let u:=A 6 r t;A 13 p u
abbrev pae6:=A 2 pmP pLk
abbrev pkh:=C 1 pa7 pb3
abbrev pOp:=C 0 pac paN
abbrev pOq:=A 0 pkh pOp
abbrev pBo:=A 0 peh pdM
abbrev pae7:=C 0 pbC pBo
abbrev pae8:=C 0 pae7 ptn
abbrev pOr:=let i:=A 1 pru peC;let j:=A 2 pjB i;A 2 pae8 j
abbrev ptu:=D 0 pal par
abbrev pOs:=D 0 pb0 pdD
abbrev pBp:=B 0 ptu pOs
abbrev pBq:=D 1 pdm pdm
abbrev ptv:=D 1 paI paI
abbrev pae9:=B 2 pBq ptv
abbrev paHI:=let i:=A 1 peW peW;let j:=A 2 pdo i;let k:=A 2 pNv j;let l:=A 2 pOq k;let m:=A 2 l pOr;let n:=A 5 m paeZ;let o:=D 0 pj6 ptb;let p:=A 4 pBp pae9;let q:=A 4 o p;let r:=A 1 pnZ pAx;let s:=A 3 r pA7;let t:=A 6 q s;A 11 n t
abbrev pafa:=let i:=A 2 pdV pdV;A 4 paet i
abbrev ptw:=C 1 pac pjk
abbrev pOt:=A 1 pgk pA4
abbrev pafb:=A 2 pnM pLL
abbrev paHJ:=let i:=A 6 pOb pOb;let j:=A 7 pafa pafa;let k:=A 14 i j;let l:=A 1 ptw pad;let m:=A 2 l pOt;let n:=A 3 m pA8;let o:=A 3 pAP pafb;let p:=A 6 n o;let q:=A 4 pNW pNW;let r:=A 2 ppG paaQ;let s:=A 2 r phv;let t:=A 2 s pAV;let u:=A 7 q t;let v:=A 15 p u;A 28 k v
abbrev paHK:=let i:=A 13 pae2 pae2;let j:=A 27 i paHH;let k:=A 53 paHG j;let l:=D 1 pqV pqV;let m:=A 1 pacM pA3;let n:=A 3 l m;let o:=D 0 pae6 paez;let p:=A 2 o pAV;let q:=A 5 n p;let r:=A 10 paem q;let s:=A 21 r paHI;let t:=A 54 s paHJ;A 95 k t
abbrev pBr:=C 1 pmf pgK
abbrev pafc:=A 1 pBr phy
abbrev pafd:=let i:=A 1 pNn pnI;A 2 paex i
abbrev pafe:=B 0 pWq pzo
abbrev pOu:=C 0 pXV pgz
abbrev pOv:=let i:=C 0 pV pbf;C 1 i pjV
abbrev paff:=C 1 pfU pfq
abbrev ptx:=A 1 pcA paff
abbrev pafg:=let i:=A 1 pNv ptx;A 1 pOv i
abbrev paHL:=let i:=A 4 pAH pAH;let j:=A 2 padD pNP;let k:=A 3 pM3 j;let l:=A 7 i k;let m:=A 2 paeD pafc;let n:=A 4 m pafd;let o:=C 1 pvv pafe;let p:=T 0 pOu pOu;let q:=E 0 pOu p;let r:=C 0 o q;let s:=A 2 r pafg;let t:=A 3 pacJ s;let u:=A 7 n t;A 15 l u
abbrev pBs:=C 1 pc7 pax
abbrev pafh:=C 0 pHr p4T
abbrev pafi:=A 3 pi pHC
abbrev pafj:=C 3 pw pafi
abbrev paHM:=let i:=A 3 paeg pMo;let j:=A 2 pBs phv;let k:=A 4 i j;let l:=C 3 pb9 pafj;let m:=B 0 l prj;let n:=A 3 pMD m;let o:=C 3 pafh n;let p:=A 1 pA9 pcS;let q:=A 2 pOv p;let r:=A 3 o q;let s:=A 6 k r;let t:=C 0 pvp pjx;let u:=A 3 t phs;let v:=A 1 pgj pqG;let w:=A 2 pBs v;let x:=A 4 u w;let y:=A 3 pNs pA5;let z:=A 6 x y;A 13 s z
abbrev pafk:=C 1 pti pdT
abbrev pafl:=let i:=C 0 pei pLa;let j:=C 3 i pjY;let k:=A 2 pafk pkd;let l:=A 4 j k;let m:=A 3 pae1 pae5;A 6 l m
abbrev pafm:=D 0 pbs pjq
abbrev pafn:=D 1 ph5 pjP
abbrev pOw:=let i:=A 0 piT piT;let j:=F 0 p1f p1d;let k:=E 0 pafn j;let l:=A 1 i k;C 1 pafm l
abbrev pafo:=C 1 pce pf4
abbrev pafp:=B 1 paA paA
abbrev pafq:=A 2 paz pafp
abbrev pdX:=A 0 pd7 pdt
abbrev pty:=C 0 pa7 pdX
abbrev pOx:=C 1 pty pvL
abbrev paHN:=let i:=A 3 pAO pafb;let j:=A 2 pafo pafq;let k:=C 4 pi6 j;let l:=A 0 pwa pMy;let m:=C 0 k l;let n:=A 4 pOw m;let o:=A 5 i n;let p:=A 5 pBc p9F;let q:=A 10 o p;let r:=A 2 pOx pdV;let s:=A 3 pND r;let t:=A 1 pty paQ;let u:=A 2 t pOt;let v:=A 3 pAF u;let w:=A 5 s v;let x:=A 5 padS paeO;let y:=A 10 w x;A 20 q y
abbrev pafr:=A 1 pnZ padp
abbrev paHO:=let i:=A 13 pafl pafl;let j:=A 26 paHM i;let k:=A 52 paHL j;let l:=A 0 pi1 ps2;let m:=C 3 l pacS;let n:=A 3 m pNi;let o:=A 5 n pacy;let p:=D 0 pAn pnJ;let q:=A 3 p pafr;let r:=A 5 q pacD;let s:=A 11 o r;let t:=A 21 s pac4;let u:=A 43 paHN t;A 83 k u
abbrev pBt:=A 1 pka pka
abbrev pafs:=let i:=C 1 phC pdU;let j:=A 1 i psX;A 2 j pBt
abbrev pBu:=A 1 pbt pbt
abbrev pOy:=B 0 ptu ptu
abbrev paft:=B 2 pBq pBq
abbrev pfv:=A 0 pdH pnL
abbrev pOz:=A 1 pfv pfv
abbrev paHP:=let i:=A 2 pBu pBu;let j:=A 4 pafs i;let k:=A 0 p8z pj3;let l:=D 0 ptf k;let m:=A 4 pOy paft;let n:=A 4 l m;let o:=D 1 pKn p6k;let p:=A 0 pbj paM;let q:=C 1 p py2;let r:=A 1 pOz q;let s:=A 3 o r;let t:=A 6 n s;A 11 j t
abbrev pBv:=D 0 pz pbe
abbrev pBw:=D 0 pJ pb1
abbrev pOA:=B 0 pBv pBw
abbrev pOB:=D 0 pmy pQ
abbrev pn5:=let i:=H 0 ph3 pbb;A 0 i pgB
abbrev pBx:=A 0 pKj pn5
abbrev pki:=A 0 pbO pdS
abbrev pafu:=let i:=D 1 pBx pax;let j:=D 2 pki pNe;B 2 i j
abbrev pafv:=D 0 pdE png
abbrev paHQ:=let i:=C 1 pqL pBa;let j:=D 0 pbk pbk;let k:=B 0 pOB j;let l:=A 1 pOA k;let m:=A 2 i l;let n:=O 0 p4 peS;let o:=O 0 pbk prc;let p:=B 0 n o;let q:=B 0 p pafv;let r:=A 0 pafu q;let s:=C 5 m r;let t:=A 3 pA7 pA7;let u:=A 1 paeo pNS;let v:=A 5 t u;A 11 s v
abbrev pBy:=A 2 pfs pAI
abbrev pafw:=let i:=C 0 p7w pAe;A 3 i pBy
abbrev pOC:=A 0 pcK pg0
abbrev pafx:=A 1 paeH paeL
abbrev pafy:=let i:=A 4 pafw psQ;let j:=A 1 psL pqG;let k:=A 1 j pcP;let l:=A 2 paeA k;let m:=A 0 pnR pOC;let n:=A 0 pnS m;let o:=A 1 paeB n;let p:=A 4 l o;let q:=A 9 i p;let r:=A 5 pN8 pN8;let s:=A 5 pafx pafx;let t:=A 10 r s;A 20 q t
abbrev paHR:=let i:=A 16 paeX paeX;let j:=A 17 paeY paeY;let k:=A 34 i j;let l:=A 66 paHF k;let m:=A 180 l paHK;let n:=A 5 pAD pAD;let o:=A 9 n pNF;let p:=A 20 o paHP;let q:=A 20 pacj paHQ;let r:=A 38 p q;let s:=A 38 pafy pafy;let t:=A 76 r s;let u:=A 153 paHO t;A 318 m u
abbrev paHS:=let i:=C 1 pxO pz9;let j:=A 2 i pOr;let k:=C 0 pafh paaw;let l:=A 3 k pBy;let m:=A 3 j l;let n:=B 0 pbs pbs;let o:=A 0 n paau;let p:=A 0 pOe pAt;let q:=W 0 o p;let r:=A 1 paeF ptd;let s:=A 3 q r;let t:=D 0 psF pMG;let u:=A 1 t paef;let v:=A 4 s u;A 7 m v
abbrev pafz:=C 0 plG pJU
abbrev pOD:=A 0 pAv psI
abbrev paHT:=let i:=A 0 ps1 ps1;let j:=A 1 pA9 pA9;let k:=A 2 i j;let l:=A 2 pacq k;let m:=C 0 pMX pj5;let n:=A 2 m pacz;let o:=A 3 l n;let p:=A 0 pMQ pabx;let q:=D 0 pAa p;let r:=A 1 pN9 pN9;let s:=A 1 r pth;let t:=A 3 q s;let u:=B 1 pgM pgM;let v:=A 2 pgR u;let w:=D 0 v pafz;let x:=A 0 pacO pOD;let y:=A 1 w x;let z:=A 4 t y;A 7 o z
abbrev pafA:=C 0 pxB py1
abbrev pafB:=let i:=A 2 pm6 pLo;D 0 i psN
abbrev pBz:=A 1 phv phy
abbrev pafC:=let i:=A 5 pM5 pM5;let j:=A 5 pBc pBc;A 10 i j
abbrev pafD:=let i:=A 0 pGv pcj;C 1 i padM
abbrev pafE:=let i:=A 2 pafD padw;let j:=A 5 i pafw;let k:=B 1 pm1 prK;let l:=A 1 k pgu;let m:=D 0 l pafz;let n:=A 0 pso pzX;let o:=A 0 ps8 n;let p:=A 1 m o;let q:=A 4 padP p;A 8 j q
abbrev pafF:=let i:=A 4 psQ psQ;let j:=A 4 pNK pOd;A 9 i j
abbrev paHU:=let i:=A 13 paHS paHT;let j:=D 1 pc2 pW;let k:=B 0 j pch;let l:=A 1 k p7W;let m:=C 3 pafA l;let n:=A 3 m psR;let o:=A 6 pNG n;let p:=A 3 pafB pBz;let q:=A 5 p pOl;let r:=A 11 o q;let s:=A 20 r pafC;let t:=A 41 i s;let u:=A 16 pafE pafE;let v:=A 17 pafF pafF;let w:=A 34 u v;A 66 t w
abbrev phD:=A 0 plu piP
abbrev pafG:=A 0 pdn phD
abbrev pafH:=A 1 pAU pll
abbrev pfw:=E 0 pak pU
abbrev paHV:=let i:=A 0 ps0 p8M;let j:=A 1 padA i;let k:=A 0 pafG pki;let l:=C 1 peF pBi;let m:=A 1 l pAu;let n:=A 2 k m;let o:=A 2 pOw n;let p:=A 3 j o;let q:=B 0 pmO pbz;let r:=A 0 q pMQ;let s:=D 0 ptb r;let t:=A 1 pafH pBe;let u:=A 3 s t;let v:=D 0 psy pnK;let w:=A 0 pO pfw;let x:=A 1 w phj;let y:=A 1 pOt x;let z:=A 3 v y;let q18:=A 3 u z;A 6 p q18
abbrev pafI:=D 0 pbA pdv
abbrev pafJ:=C 0 pfn phn
abbrev pafK:=D 0 pl2 par
abbrev pBA:=D 0 pGP pfU
lemma paHW:Aug 1 7 7 0 14 0 5:=matrix_leaf (by decide)
abbrev pfx:=E 0 paL pa9
abbrev pOE:=let i:=B 0 ppV pfx;F 0 paHW i
abbrev pOF:=E 0 pBA pOE
abbrev pafL:=D 0 pY pI
abbrev pBB:=B 0 pafL pgV
abbrev pOG:=C 0 pa0 pcH
abbrev paHX:=let i:=A 1 pzG padL;let j:=D 0 i paed;let k:=B 0 pafK pBd;let l:=D 0 piX pjG;let m:=D 0 pns pns;let n:=B 0 l m;let o:=A 1 k n;let p:=A 2 j o;let q:=B 0 pLw pOG;let r:=A 0 pBB q;let s:=C 0 pOF r;let t:=A 0 pOg s;A 3 p t
abbrev pBC:=C 1 ptj pad
abbrev pafM:=let i:=A 2 pBC pj4;A 4 psS i
abbrev paHY:=let i:=A 5 paei paeE;let j:=A 2 pyi p8i;let k:=D 0 j pnJ;let l:=A 1 pMB psU;let m:=A 3 k l;let n:=A 1 pacd pjU;let o:=A 3 pafB n;let p:=A 6 m o;let q:=A 12 i p;let r:=A 6 pafM pafM;let s:=A 1 pjC phw;let t:=A 2 pgj s;let u:=A 2 t pnF;let v:=A 2 u pNp;let w:=A 1 pAQ pNg;let x:=A 3 w pAT;let y:=A 6 v x;let z:=A 13 r y;A 25 q z
abbrev pafN:=A 2 pOw paes
abbrev pafO:=let i:=F 0 pjQ pjQ;E 0 p8o i
abbrev ptz:=A 1 pkd pn1
abbrev pafP:=D 0 pdg pfU
abbrev ptA:=A 1 peS p8u
abbrev pafQ:=C 1 pafP ptA
abbrev pafR:=C 0 piQ png
abbrev paHZ:=let i:=A 1 pafQ pNI;let j:=A 0 pmf pmf;let k:=A 1 j pth;let l:=A 1 i k;let m:=A 1 pafR pnS;let n:=A 1 pN2 m;let o:=A 3 l n;let p:=A 1 pNx pnI;let q:=A 0 pIq pabq;let r:=C 0 pNT q;let s:=A 0 p r;let t:=A 3 padF s;A 6 o t
abbrev ptB:=H 0 pmc pam
abbrev pafS:=let i:=A 1 pn4 ptB;let j:=C 2 pi4 i;let k:=C 0 j pLX;A 3 k pac1
abbrev pafT:=C 0 peA paJ
lemma pOH:Aug 1 7 7 0 42 0 1:=matrix_leaf (by decide)
abbrev paH0:=let i:=B 0 pabW peh;let j:=A 3 pa6 i;let k:=C 3 pbf j;let l:=D 3 pafT k;let m:=D 0 pIV pYv;let n:=C 0 pfc pgU;let o:=B 0 m n;let p:=L 0 pgP pGz;let q:=G 0 p pabC;let r:=X 42 0 0 (V pOH) pOH;let s:=F 0 pOH r;let t:=F 0 q s;let u:=A 0 o t;C 0 l u
abbrev pafU:=let i:=A 1 pNV pcP;A 3 i ptz
abbrev paH1:=let i:=A 5 pNj pafS;let j:=D 0 pAn pnD;let k:=A 3 j pOg;let l:=A 2 padr pNX;let m:=A 5 k l;let n:=A 11 i m;let o:=A 4 pafg paH0;let p:=A 2 pnO phv;let q:=A 2 p pte;let r:=A 5 o q;let s:=A 6 pafU pafU;let t:=A 12 r s;A 23 n t
abbrev paH2:=let i:=C 0 pafI pzX;let j:=A 1 i padX;let k:=A 1 pOr j;let l:=A 1 pafJ phy;let m:=A 1 pn0 l;let n:=A 3 k m;let o:=A 6 n paHX;let p:=A 12 paHV o;let q:=A 48 p paHY;let r:=A 2 pafD padc;let s:=A 3 r pafN;let t:=A 0 pjI piW;let u:=D 0 t pAa;let v:=A 3 u paej;let w:=D 0 pafO pafO;let x:=A 3 w ptz;let y:=A 3 v x;let z:=A 6 s y;let q18:=A 12 z paHZ;let q19:=A 44 q18 paH1;A 68 q q19
abbrev pafV:=A 0 pvN pT
abbrev pafW:=C 1 pzo pafe
abbrev pafX:=let i:=A 1 pjS pacZ;A 2 pad2 i
abbrev paH3:=let i:=C 1 pafV p4a;let j:=A 0 pLl pyz;let k:=A 2 pjB j;let l:=A 2 i k;let m:=A 3 pAL l;let n:=E 0 pnH pLi;let o:=C 0 pafW n;let p:=A 3 o pBy;let q:=A 4 m p;let r:=A 5 pafX pafX;let s:=A 10 q r;let t:=A 2 paeT pNP;let u:=A 4 pOh t;let v:=A 1 padY ps8;let w:=A 2 pNu v;let x:=A 0 plN pab0;let y:=A 0 phu x;let z:=A 1 pad8 y;let q18:=A 4 w z;let q19:=A 9 u q18;A 18 s q19
abbrev pBD:=A 0 pbG pyN
abbrev pafY:=let i:=C 0 p6u pBD;let j:=C 0 i pAw;A 3 j psR
abbrev pafZ:=A 2 padj ptm
abbrev paf0:=let i:=A 0 pad0 pzJ;let j:=A 3 i paeh;let k:=A 4 j pafd;let l:=A 5 pafZ pafZ;A 10 k l
abbrev paH4:=let i:=A 5 pafY pafY;let j:=A 5 pN4 pN4;let k:=A 10 i j;let l:=A 20 k pafC;let m:=A 40 paH3 l;let n:=A 5 pNm pNm;let o:=A 5 pN3 pN3;let p:=A 10 n o;let q:=A 2 pbt p0p;let r:=A 3 paeV q;let s:=A 4 r pN1;let t:=A 10 s paeJ;let u:=A 19 p t;let v:=A 19 paf0 paf0;let w:=A 38 u v;A 77 m w
abbrev pOI:=A 2 pN2 psP
abbrev paf1:=A 2 pNh pto
abbrev pBE:=let i:=D 0 pzM pbN;let j:=B 0 i pgt;A 0 pnh j
abbrev paH5:=let i:=A 0 pMD pMs;let j:=C 0 pacG i;let k:=A 3 j pBy;let l:=A 0 pMD paav;let m:=C 0 pafW l;let n:=C 0 phx pBE;let o:=A 1 n pach;let p:=A 1 m o;let q:=A 2 k p;let r:=D 0 pnK pnK;let s:=A 3 r pafr;let t:=A 3 pOm s;A 7 q t
abbrev pn6:=B 0 psG pb6
abbrev ptC:=A 0 py3 pn6
abbrev paf2:=let i:=A 0 pfc pfc;A 0 pgG i
abbrev pOJ:=let i:=D 0 pp0 pKy;F 1 i pabQ
abbrev paf3:=let i:=A 1 paf2 pOJ;let j:=A 1 pfi i;let k:=A 2 pOD padH;A 2 j k
abbrev paH6:=let i:=C 0 pacr pAw;let j:=A 2 i psP;let k:=A 3 j pafN;let l:=D 0 psK psK;let m:=A 3 l ptz;let n:=A 3 pOm m;let o:=A 7 k n;let p:=A 4 pOI pOI;let q:=A 4 paf1 paf1;let r:=A 8 p q;let s:=A 16 o r;let t:=C 0 pkc ptC;let u:=A 0 t pOD;let v:=A 4 u pacm;let w:=A 4 pOI v;let x:=A 4 paf3 paf3;let y:=A 8 w x;let z:=A 16 paH5 y;A 30 s z
abbrev paf4:=let i:=A 0 pvN pac;C 0 i pBD
abbrev pBF:=A 2 pBr phv
abbrev paf5:=let i:=D 0 pabO pnC;A 3 i ptz
abbrev paf6:=let i:=A 2 pAU pJw;A 2 i pAI
abbrev paH7:=let i:=A 3 paf4 psF;let j:=A 3 i pBF;let k:=A 5 j pafS;let l:=A 6 paf5 paf5;let m:=A 12 k l;let n:=A 3 pNo pNl;let o:=A 2 pNt pafc;let p:=A 5 n o;let q:=A 2 paf6 ptm;let r:=A 3 pBz pBz;let s:=A 6 q r;let t:=A 13 p s;A 24 m t
abbrev paf7:=A 3 pBF pBF
abbrev paH8:=let i:=C 3 pae0 pae6;let j:=A 3 i pBF;let k:=A 5 j pOh;let l:=D 0 psj padC;let m:=A 2 pnF pnF;let n:=A 4 l m;let o:=A 3 paek ptz;let p:=A 6 n o;let q:=A 13 k p;let r:=A 6 paf7 paf7;let s:=A 2 paf6 padk;let t:=A 1 pBh pfi;let u:=A 3 pBz t;let v:=A 6 s u;let w:=A 13 r v;A 25 q w
lemma paH9:Aug 53 91 141 2403 0 0 0:=let i:=A 139 paHU paH2;let j:=A 49 paH7 paH8;let k:=A 96 paH6 j;let l:=A 156 paH4 k;let m:=A 310 i l;let n:=A 582 paHR m;D 1210 paHE n
abbrev pBG:=A 0 pdf pdf
abbrev paf8:=A 0 pl4 pBG
abbrev pOK:=B 1 paaC pez
abbrev pn7:=A 1 pOK pOK
abbrev paf9:=let i:=A 0 pw4 paf8;let j:=C 2 i psJ;let k:=A 1 pFn pw3;let l:=A 0 k p7a;let m:=C 2 l pn7;A 3 j m
abbrev paga:=A 0 pA4 pAf
abbrev pBH:=B 1 pIl pds
abbrev pOL:=B 1 pp4 pck
abbrev pkj:=A 1 pBH pOL
abbrev pagb:=A 0 pxe pdk
abbrev pBI:=A 0 pIz pagb
abbrev pagc:=A 0 pae4 pBI
abbrev pagd:=A 0 pyM pl5
abbrev ptD:=F 0 pJE pBA
abbrev pOM:=A 1 pJF ptD
abbrev pON:=G 1 p87 paa5
abbrev page:=E 0 pu pdt
abbrev pn8:=A 0 piU pj
abbrev pagf:=D 1 ph0 pce
abbrev pagg:=let i:=D 1 pee pagf;H 0 i pea
abbrev pOO:=let i:=C 0 pb7 piP;let j:=D 0 page i;let k:=A 0 pn8 ply;let l:=B 1 j k;let m:=E 1 pON l;let n:=A 1 pagg pagg;D 2 m n
abbrev pOP:=A 0 pabK pMP
abbrev pagh:=let i:=E 1 pn pa8;let j:=O 1 pa8 piU;let k:=H 2 i j;C 0 k pOP
abbrev pOQ:=D 2 pagh pMe
abbrev pOR:=B 0 pcA pcA
abbrev phE:=A 0 pgW pj1
abbrev pagi:=A 0 pcA psf
abbrev pagj:=L 0 pW p9
abbrev pOS:=let i:=L 0 pr pr;G 0 pagj i
abbrev pagk:=G 0 pdB pdB
abbrev ptE:=L 0 pB pB
abbrev pb4:=L 0 pk pk
abbrev pagl:=G 0 ptE pb4
abbrev pagm:=F 0 pagk pagl
abbrev pagn:=C 0 pOS pagm
abbrev pago:=let i:=C 2 paga pkj;let j:=A 1 pagd pOM;let k:=C 2 pagc j;let l:=A 3 i k;let m:=A 6 paf9 l;let n:=B 5 pOO pOQ;let o:=B 0 pIz pj1;let p:=A 0 o pOR;let q:=C 1 ppU psV;let r:=D 1 p q;let s:=A 0 phE pagi;let t:=C 1 s pagn;let u:=B 2 r t;let v:=A 3 n u;C 13 m v
abbrev pBJ:=A 0 psc pLQ
abbrev pBK:=A 1 pBH pBH
abbrev pBL:=C 2 pBJ pBK
abbrev pagp:=A 3 pBL pBL
abbrev pOT:=B 1 pXx paH
abbrev pagq:=A 1 pOT pOT
abbrev pbv:=E 0 pau pq
abbrev pOU:=C 0 pb6 p6
abbrev pOV:=A 0 pOU pgL
abbrev pagr:=A 0 pgN pOV
abbrev paIa:=let i:=D 2 pagh pagq;let j:=O 1 pIU pay;let k:=G 3 pnx j;let l:=B 0 pAj pbv;let m:=B 0 pLR l;let n:=A 0 k m;let o:=D 2 n pkj;let p:=B 5 i o;let q:=B 0 pg4 pdG;let r:=F 0 pe7 pjQ;let s:=C 0 q r;let t:=A 0 pei pei;let u:=A 0 pqm t;let v:=D 1 s u;let w:=A 0 piN p0k;let x:=A 1 w pagr;let y:=B 2 v x;A 3 p y
abbrev pkk:=C 0 pdi pP
abbrev pBM:=let i:=E 0 pdg paa;B 1 i pdC
abbrev pOW:=let i:=A 0 pmB pkk;let j:=A 0 pcS i;let k:=A 1 pBM pOT;C 2 j k
abbrev pOX:=A 1 pOL pOL
abbrev pOY:=let i:=A 0 pcS pMx;C 2 i pOX
abbrev pBN:=O 1 pm peA
abbrev pags:=H 1 pnx pBN
abbrev pagt:=let i:=L 0 plf paU;G 1 i pHd
abbrev pagu:=B 0 pLR pabh
abbrev pagv:=let i:=C 0 pags pMT;let j:=D 1 pagq i;let k:=A 0 pagt pagu;let l:=D 1 pkj k;B 3 j l
abbrev pOZ:=a 0 pabJ pAd
abbrev pagw:=let i:=D 0 pgS pgS;A 0 i pff
abbrev pn9:=A 1 pjF phw
abbrev pO0:=A 1 pAr pMd
abbrev pagx:=O 1 pbH pay
abbrev pO1:=let i:=E 1 pn pbH;let j:=H 2 i pagx;let k:=C 0 j pOP;D 2 k pO0
abbrev pagy:=B 5 pO1 pO1
abbrev paIb:=let i:=A 1 pkb pkb;let j:=C 3 i pOZ;let k:=A 1 pKl piS;let l:=A 2 pagw k;let m:=E 1 pON pZx;let n:=C 3 l m;let o:=A 5 j n;let p:=C 3 p54 p9y;let q:=A 1 pn9 pGB;let r:=C 2 q pO0;let s:=A 4 p r;let t:=A 9 o s;let u:=A 10 pagy pagy;C 20 t u
abbrev pagz:=A 0 pcW pcW
abbrev pO2:=C 0 pafn pagz
abbrev pO3:=A 1 pO2 pLs
abbrev pagA:=A 2 pN pNO
abbrev pagB:=let i:=E 0 pm paL;H 0 pLC i
abbrev pO4:=A 0 pagB pBB
abbrev pO5:=A 1 pcS pqG
abbrev pagC:=A 1 pzS pAr
abbrev pagD:=C 2 pO5 pagC
abbrev pagE:=A 1 ptx ptx
abbrev pO6:=C 0 p8 paL
abbrev pagF:=C 1 pw7 pti
abbrev pO7:=let i:=S 0 pcW pcW;C 0 plH i
abbrev poa:=C 0 prN pbk
abbrev pO8:=B 1 pMb poa
abbrev paIc:=let i:=O 2 pa8 pagA;let j:=G 3 pAi i;let k:=A 0 j pO4;let l:=C 3 pO3 k;let m:=A 4 l pagD;let n:=D 0 pLY pO6;let o:=B 1 n pagF;let p:=E 1 pON o;let q:=C 3 pagE p;let r:=A 2 pjF p3m;let s:=A 2 pO7 r;let t:=A 1 pO8 pO8;let u:=C 2 s t;let v:=A 4 q u;A 9 m v
abbrev pO9:=O 1 pm pay
abbrev pagG:=let i:=L 2 pn pr8;let j:=G 1 i pO9;let k:=A 0 j pO4;D 2 k pn7
abbrev pagH:=let i:=C 1 plt pz;B 2 pIl i
abbrev pagI:=B 1 pXU pck
abbrev pagJ:=A 2 pagH pagI
abbrev pagK:=G 1 pAi pBN
abbrev pagL:=A 0 pagK pagu
abbrev pPa:=D 1 pagJ pagL
abbrev pPb:=A 0 pn9 pBI
abbrev pagM:=C 2 pPb pn7
abbrev pPc:=let i:=C 0 pcz pg1;let j:=A 0 paL piP;let k:=H 0 pdI j;let l:=A 0 p9a k;let m:=A 0 i l;let n:=C 3 pbN pafi;let o:=C 3 pgS n;let p:=D 0 o pae7;let q:=C 0 ply pBb;let r:=B 0 p q;C 3 m r
lemma paId:Aug 1 4 8 0 8 6 0:=matrix_leaf (by decide)
abbrev pagN:=A 0 ppE ppE
abbrev paIe:=let i:=A 0 pxg pc1;let j:=A 1 pGN i;let k:=A 0 j p4U;let l:=A 0 pq0 pq0;let m:=D 0 k l;let n:=A 0 pgL pgL;let o:=A 0 pwr n;let p:=H 0 pFi pgz;let q:=E 0 peu p;let r:=A 0 pa9 pU;let s:=B 0 paId r;let t:=B 0 q s;let u:=A 0 t pagN;let v:=A 1 o u;B 2 m v
abbrev pagO:=C 2 pabZ psJ
abbrev pPd:=A 0 pds pN5
abbrev pagP:=let i:=C 0 pgt pb1;let j:=C 0 pBo pnP;let k:=A 0 i j;A 0 pPd k
abbrev paIf:=let i:=A 3 pagM pagM;let j:=A 3 pPc pPc;let k:=A 6 i j;let l:=B 5 pOO pOO;let m:=A 3 l paIe;let n:=C 13 k m;let o:=A 3 pagO pagO;let p:=C 2 pzQ paas;let q:=A 3 p pPc;let r:=A 6 o q;let s:=B 5 pOQ pOQ;let t:=A 0 pJS pmh;let u:=D 0 pg6 t;let v:=A 1 pagr pagP;let w:=B 2 u v;let x:=A 3 s w;let y:=C 13 r x;A 25 n y
abbrev paIg:=let i:=A 25 pago pago;let j:=A 6 pagp pagp;let k:=C 13 j paIa;let l:=A 3 pOW pOW;let m:=A 3 pOY pOY;let n:=A 6 l m;let o:=A 6 pagv pagv;let p:=C 12 n o;let q:=A 24 k p;let r:=A 49 i q;let s:=B 5 pagG pagG;let t:=B 5 pPa pPa;let u:=A 10 s t;let v:=C 20 paIc u;let w:=A 38 paIb v;let x:=A 50 w paIf;A 127 r x
abbrev pagQ:=D 1 pV plO
abbrev pBO:=B 0 pagQ pgL
abbrev pBP:=A 1 pOK pBO
lemma paIh:Aug 1 4 5 1 12 0 0:=matrix_leaf (by decide)
abbrev pBQ:=E 0 paIh pdA
abbrev pkl:=A 1 pcK pBQ
abbrev pagR:=A 0 pkl paf8
abbrev ptF:=A 0 pb6 pb6
abbrev pPe:=A 0 pgA ptF
abbrev pPf:=A 0 ptx pPe
abbrev pagS:=D 0 pij pa7
abbrev pPg:=B 1 pagS pbP
abbrev pob:=A 1 pPg pBH
abbrev pPh:=C 2 pPf pob
lemma paIi:Aug 1 5 7 0 10 5 0:=matrix_leaf (by decide)
abbrev pBR:=let i:=D 1 p5 pqj;B 1 i pbP
abbrev pagT:=B 0 pjQ pmJ
abbrev ptG:=C 0 pib pD
abbrev pBS:=A 0 phw ptG
abbrev pagU:=A 0 pff pff
abbrev pPi:=A 0 pBS pagU
abbrev pfy:=L 0 pbQ pq
abbrev poc:=G 0 pdB pfy
abbrev pod:=G 0 pb4 pb4
abbrev pagV:=F 0 poc pod
abbrev pBT:=C 0 pOS pagV
abbrev paIj:=let i:=B 1 pBA ptD;let j:=A 1 pGA ppb;let k:=A 1 i j;let l:=C 2 k pBP;let m:=C 2 pagR pkj;let n:=A 3 l m;let o:=A 0 pO2 pLh;let p:=H 1 paIi pWs;let q:=A 1 p pagd;let r:=C 2 o q;let s:=A 3 pPh r;let t:=A 6 n s;let u:=A 2 pBR pagH;let v:=D 4 pkj u;let w:=B 5 v pPa;let x:=C 0 p3u pagT;let y:=A 0 px4 pacF;let z:=D 1 x y;let q18:=C 1 pPi pBT;let q19:=B 2 z q18;let q20:=A 4 w q19;C 15 t q20
abbrev pagW:=A 0 phk pmH
abbrev pfz:=A 1 pbf pC
abbrev pBU:=A 0 pjc pBG
abbrev pfA:=C 1 pa3 pfq
abbrev poe:=A 0 pfA pGM
abbrev pagX:=A 1 ptg poe
abbrev pPj:=A 0 pjv pff
abbrev pagY:=A 0 pwG prc
abbrev pagZ:=D 1 pab pik
abbrev pPk:=F 0 ptt ptt
abbrev pag0:=A 0 pcW pPk
abbrev pag1:=C 0 pagZ pag0
abbrev pBV:=A 1 pdl pag1
abbrev pPl:=let i:=A 1 pPj pagY;A 2 i pBV
abbrev pPm:=B 1 p8x pfA
abbrev pag2:=let i:=A 1 pPm psD;D 2 i pob
abbrev pag3:=A 1 pds pds
abbrev ptH:=A 0 pez psE
abbrev pBW:=A 0 pfk pOU
abbrev pPn:=H 0 pFi pdG
abbrev pfB:=C 0 pC pK
abbrev pBX:=B 0 pfB pq5
abbrev phF:=D 0 pdX pdX
abbrev pPo:=B 0 pbS phF
abbrev paIk:=let i:=A 1 pag3 ptH;let j:=A 1 pBW pBW;let k:=A 2 i j;let l:=A 5 pag2 k;let m:=B 1 pWv pe3;let n:=A 1 m pBM;let o:=D 2 pagC n;let p:=B 0 pJg pPn;let q:=A 1 pyu p;let r:=A 1 pv2 q;let s:=A 1 pBX pPo;let t:=C 2 r s;let u:=A 4 o t;A 8 l u
abbrev pag4:=A 1 psD psD
abbrev pag5:=C 2 pBJ pag4
abbrev pPp:=A 0 phj pAN
abbrev pag6:=A 1 pPm pPm
abbrev pag7:=C 2 pPp pag6
abbrev pag8:=let i:=G 2 pMl pagx;let j:=A 0 i pO4;D 2 j pBP
abbrev pkm:=A 0 phw pnL
abbrev ptI:=let i:=L 0 p0 p0;G 0 pagj i
abbrev pkn:=D 0 px pq
abbrev pko:=B 0 pkn pkn
abbrev pBY:=D 0 py py
abbrev ptJ:=D 0 pq pq
abbrev pag9:=B 0 pBY ptJ
abbrev paha:=A 0 pko pag9
abbrev paIl:=let i:=A 1 pj0 pj0;let j:=C 2 i psJ;let k:=A 3 j pag5;let l:=A 3 pag7 pag7;let m:=A 6 k l;let n:=D 3 pOZ pOZ;let o:=B 5 n pag8;let p:=A 0 ppL p7u;let q:=D 1 p prh;let r:=A 0 prc pnG;let s:=A 0 pkm r;let t:=C 0 ptI paha;let u:=C 1 s t;let v:=B 2 q u;let w:=A 4 o v;C 15 m w
abbrev pPq:=B 1 p9c pp6
abbrev pahb:=A 1 pBO pPq
abbrev pahc:=C 2 pO3 pahb
lemma paIm:Aug 1 5 5 1 16 0 0:=matrix_leaf (by decide)
abbrev pPr:=B 0 pwq pdp
abbrev pahd:=E 0 paIm pPr
abbrev pPs:=A 1 pcA pahd
abbrev pahe:=A 0 peD peD
abbrev pPt:=A 1 pPq pPq
abbrev pahf:=D 0 paf pas
abbrev pahg:=let i:=O 0 pl paF;H 0 i ppw
abbrev ptK:=F 0 ptt pahg
abbrev pahh:=A 0 pcW ptK
abbrev pahi:=C 0 pahf pahh
abbrev pahj:=A 1 pahi pahi
abbrev ptL:=A 0 pagB pabB
abbrev pBZ:=A 0 pbX pbq
abbrev pPu:=G 0 pabs pIy
abbrev pPv:=let i:=A 0 pPu pm9;A 1 pBZ i
abbrev ptM:=Z 9 0 0 (U pk) pk
abbrev pfC:=G 0 ptM ptM
abbrev pPw:=A 2 pfC pmx
abbrev paIn:=let i:=A 1 pBS pPs;let j:=A 1 piN piN;let k:=A 2 i j;let l:=A 4 pahc k;let m:=D 0 pahe pahe;let n:=A 0 m pq3;let o:=A 1 n pzD;let p:=A 1 pOM pOM;let q:=C 2 o p;let r:=A 4 q pPl;let s:=A 7 l r;let t:=D 2 pPt pPt;let u:=A 2 pahj pahj;let v:=A 4 t u;let w:=A 0 pagt ptL;let x:=D 1 pn7 w;let y:=C 2 pPv pPw;let z:=A 4 x y;let q18:=A 7 v z;A 15 s q18
abbrev pahk:=let i:=B 1 pagS pfz;let j:=A 1 i pzR;let k:=A 2 pagW j;let l:=A 1 pBU pBU;let m:=A 2 l pagX;let n:=A 4 k m;let o:=A 0 phk psI;let p:=C 2 o pLU;let q:=A 4 p pPl;let r:=A 7 n q;let s:=A 17 r paIk;let t:=A 31 paIj s;let u:=A 30 paIl paIn;A 58 t u
abbrev pahl:=let i:=A 0 pLs pLh;C 2 i pOX
abbrev pahm:=let i:=H 3 psv pabX;let j:=C 0 i pOP;D 2 j pob
abbrev pahn:=B 5 pahm pahm
abbrev pcX:=E 0 pau pj
abbrev paho:=H 0 pLH pcX
abbrev pB0:=F 0 pz7 paho
abbrev pahp:=let i:=H 1 pAi p9I;C 0 i pB0
abbrev pPx:=D 1 pahp pagL
abbrev pahq:=C 0 pags pB0
abbrev pahr:=B 0 pp4 pqE
abbrev paIo:=let i:=C 0 pXN paL;let j:=A 0 i pvJ;let k:=A 0 pcy j;let l:=A 0 pkl k;let m:=C 2 l pahb;let n:=A 3 pag5 m;let o:=A 0 peR pPe;let p:=C 2 o pLU;let q:=A 3 p pahl;let r:=A 6 n q;let s:=A 0 pahr pahr;let t:=D 0 pahq s;let u:=B 1 pPx t;let v:=A 3 pahn u;C 13 r v
abbrev pahs:=A 1 pPg pPg
abbrev paht:=let i:=A 0 pH4 pwb;let j:=A 0 pnn pKV;A 0 i j
abbrev pPy:=let i:=C 2 pPp pahs;let j:=C 2 paht pPt;A 3 i j
abbrev pahu:=O 0 pa8 pa4
abbrev pPz:=H 1 pLC pahu
abbrev pahv:=C 0 pPz pB0
abbrev pahw:=A 1 pBO pBO
abbrev pahx:=O 1 pu pfT
abbrev paIp:=let i:=A 6 pPy pPy;let j:=D 1 pkj pahv;let k:=A 0 pagK ptL;let l:=D 1 pahw k;let m:=B 3 j l;let n:=D 1 pBK pahq;let o:=G 1 p98 pahx;let p:=A 0 o ptL;let q:=D 1 pBP p;let r:=B 3 n q;let s:=A 6 m r;let t:=C 12 i s;A 24 paIo t
abbrev pahy:=let i:=H 1 pMS pahx;C 0 i pB0
abbrev pfD:=a 0 pbh pB
abbrev pahz:=H 1 pLG pfD
abbrev pPA:=let i:=H 0 pMS page;A 0 i pMP
abbrev pPB:=C 0 pahz pPA
abbrev pahA:=let i:=A 1 pBI p7D;C 2 i pPB
abbrev pahB:=let i:=B 0 pHd pht;C 0 i psC
abbrev pcY:=E 0 pbh pB
abbrev pahC:=H 1 pjZ pcY
abbrev pahD:=let i:=A 0 pahC pabi;D 1 pahB i
abbrev pB1:=A 1 pe6 pabn
abbrev pPC:=E 0 peW paJ
lemma paIq:Aug 1 4 7 0 16 3 0:=matrix_leaf (by decide)
abbrev pahE:=let i:=C 0 psp peZ;C 0 paIq i
abbrev paIr:=let i:=A 1 pMx pB1;let j:=B 1 pO9 pcY;let k:=C 0 j pPA;let l:=C 2 i k;let m:=A 1 pO7 pzD;let n:=O 1 paU pga;let o:=H 1 n pPC;let p:=L 0 pjo pIV;let q:=G 0 p p9S;let r:=F 0 q pahE;let s:=C 0 o r;let t:=C 2 m s;A 3 l t
abbrev pahF:=D 1 pbd pfS
abbrev pof:=E 0 pbh pU
abbrev pahG:=B 1 pBN pbn
abbrev pahH:=C 0 pahG pPA
abbrev paIs:=let i:=B 1 pahF pez;let j:=A 0 ps ps;let k:=D 0 j pbs;let l:=B 1 k pHN;let m:=A 1 i l;let n:=H 1 pBN pof;let o:=A 0 pMg pBB;let p:=A 0 n o;let q:=D 2 m p;let r:=B 1 pahF pj2;let s:=D 0 pbM pg4;let t:=B 1 s pHN;let u:=A 1 r t;let v:=D 2 u pahH;B 5 q v
abbrev paIt:=let i:=C 1 pPf pahy;let j:=A 4 i pahc;let k:=A 3 pahA pahA;let l:=A 6 j k;let m:=B 2 pahD pahD;let n:=A 4 pahn m;let o:=C 14 l n;let p:=A 6 paf9 paIr;let q:=B 2 pPx pPx;let r:=A 10 q paIs;let s:=C 14 p r;let t:=A 26 o s;A 52 paIp t
abbrev pahI:=B 1 pahf pfA
abbrev pahJ:=let i:=B 1 pagZ poa;let j:=A 2 pahI i;D 1 j pahv
abbrev pahK:=A 0 paff pfe
abbrev pPD:=A 0 pgt pgt
abbrev pahL:=L 0 piw p9
abbrev pB2:=let i:=L 0 pr p9;G 0 pahL i
abbrev pahM:=let i:=A 1 pzu pzu;let j:=C 2 i pn7;let k:=A 3 j pBL;let l:=A 6 k pPy;let m:=B 5 pahJ pahJ;let n:=C 0 pxE pys;let o:=A 0 pG8 p24;let p:=D 1 n o;let q:=A 0 pBo pBo;let r:=A 0 q pPD;let s:=A 0 pahK r;let t:=F 0 pwf p0w;let u:=C 0 pB2 t;let v:=C 1 s u;let w:=B 2 p v;let x:=A 3 m w;C 13 l x
abbrev pPE:=A 1 phj phj
abbrev pahN:=A 1 pkl pkl
abbrev pahO:=C 1 pMH piX
abbrev pahP:=let i:=B 1 pagQ pfk;let j:=B 1 p8s pahO;A 1 i j
abbrev pahQ:=let i:=A 1 pcS pB1;C 2 i pPB
abbrev pB3:=A 0 piU pB
abbrev pB4:=A 0 pB3 pci
abbrev pPF:=let i:=D 0 pqi pqi;let j:=B 1 i pB4;let k:=E 1 p9j j;let l:=D 2 k pOX;B 4 l pag2
abbrev pahR:=D 1 pV pxg
abbrev pahS:=let i:=B 1 pahR paH;let j:=D 0 pJh pg4;let k:=B 1 j pfY;let l:=A 1 i k;D 3 pahP l
abbrev pahT:=A 0 pMg pMf
abbrev pahU:=let i:=D 1 pu pay;let j:=B 1 i pfD;C 0 j pahT
abbrev pahV:=C 0 pahz pahT
abbrev pahW:=C 1 pHM pl2
abbrev pahX:=let i:=D 0 pqC pcl;let j:=B 1 i pls;let k:=A 1 pBR j;let l:=D 0 piz pO;let m:=B 1 l pahW;let n:=A 1 pahI m;D 3 k n
abbrev paIu:=let i:=A 1 pkl pw4;let j:=C 2 i pob;let k:=A 3 j pOW;let l:=A 1 pkl pzv;let m:=C 2 l pahU;let n:=A 1 pBI p7C;let o:=C 2 n pahV;let p:=A 3 m o;let q:=A 7 k p;let r:=D 1 pagJ pahp;let s:=D 2 pag4 pBK;let t:=B 4 r s;let u:=B 6 pahX pahX;let v:=A 12 t u;C 21 q v
abbrev paIv:=let i:=A 26 pahM pahM;let j:=C 2 pPE pMe;let k:=C 2 pahN pahw;let l:=A 4 j k;let m:=A 1 pkl p3x;let n:=C 3 m pahP;let o:=A 4 n pahQ;let p:=A 9 l o;let q:=B 6 pahS pahS;let r:=A 12 pPF q;let s:=C 21 p r;let t:=A 35 s paIu;A 73 i t
abbrev paIw:=let i:=A 0 pcq pOC;let j:=A 1 pzR pzR;let k:=C 2 i j;let l:=A 3 k pBL;let m:=C 1 pso pzY;let n:=C 2 m pO0;let o:=G 1 psv pahu;let p:=H 0 pAj pfx;let q:=F 0 pL7 p;let r:=C 0 o q;let s:=C 1 pagc r;let t:=A 2 n s;A 5 l t
abbrev pahY:=D 1 pob pahy
abbrev pahZ:=B 3 pahY pahY
abbrev phG:=A 0 pdt pdt
abbrev pah0:=B 0 pKl pl4
abbrev pah1:=let i:=A 0 pML pMf;C 0 pPz i
abbrev pah2:=A 0 pac7 pjJ
abbrev paIx:=let i:=A 0 pPn pi1;let j:=A 0 pn9 i;let k:=C 0 pPz pMT;let l:=C 1 j k;let m:=C 0 pb0 phG;let n:=A 1 pnA pah0;let o:=A 1 m n;let p:=A 2 o pagX;let q:=A 3 l p;let r:=C 1 pPb pah1;let s:=A 0 pdD pcm;let t:=A 1 s pah2;let u:=A 1 poe poe;let v:=A 2 t u;let w:=A 3 r v;A 5 q w
abbrev pB5:=A 0 pfk pgL
abbrev pah3:=A 1 pcB pB5
abbrev pah4:=D 1 pn7 pah1
abbrev pah5:=B 0 piG pxL
abbrev pPG:=D 0 piX pba
abbrev pB6:=D 0 prK pcR
abbrev pah6:=B 1 pPG pB6
abbrev pah7:=let i:=C 0 psp pbJ;let j:=B 0 pdG pdG;let k:=A 0 pmv j;let l:=A 0 i k;let m:=D 1 pic peE;let n:=B 0 m ppx;let o:=A 1 psD n;C 2 l o
abbrev pPH:=B 0 pzb psp
abbrev pkp:=C 0 peA pj
abbrev pah8:=A 0 pjF pnL
abbrev pah9:=A 1 pG9 paaU
abbrev paia:=let i:=F 0 pL7 paho;let j:=C 0 pahG i;D 1 j pahB
abbrev pB7:=D 0 ph paW
abbrev paIy:=let i:=A 2 pah7 pah7;let j:=A 1 pe6 pPH;let k:=A 1 pPe j;let l:=B 1 pO9 pkp;let m:=E 0 l pMt;let n:=C 2 k m;let o:=A 1 pah8 pah9;let p:=C 0 pahC ptL;let q:=C 1 o p;let r:=A 2 n q;let s:=A 5 i r;let t:=H 1 pnw pof;let u:=C 0 t ptL;let v:=B 1 pB7 pcY;let w:=A 0 pML pabp;let x:=C 0 v w;let y:=D 1 u x;let z:=B 2 paia y;let q18:=A 5 pPF z;C 14 s q18
abbrev paib:=C 0 pr1 psf
abbrev paic:=D 1 paZ plo
abbrev pB8:=A 0 paic pea
abbrev pkq:=A 0 pbP pty
abbrev paid:=A 1 pkq pB8
abbrev pPI:=A 1 pMb piO
abbrev paIz:=let i:=A 4 pOY pPl;let j:=A 0 p3G pPD;let k:=C 1 j pB1;let l:=C 2 k pPB;let m:=A 1 paib pra;let n:=C 0 pHM par;let o:=A 0 pahO n;let p:=A 1 pB8 o;let q:=A 2 m p;let r:=A 4 l q;let s:=A 7 i r;let t:=A 1 paid pagP;let u:=A 3 pah4 t;let v:=A 0 pGy pWJ;let w:=A 1 pgo v;let x:=C 0 paaT pjG;let y:=D 0 peG peG;let z:=C 0 y par;let q18:=A 0 x z;let q19:=A 1 pPI q18;let q20:=A 2 w q19;let q21:=A 4 paia q20;let q22:=A 7 u q21;A 13 s q22
abbrev paIA:=let i:=A 6 pahZ pahZ;let j:=C 12 paIw i;let k:=A 1 pBM pBM;let l:=D 2 psJ k;let m:=A 2 pah3 pah3;let n:=A 4 l m;let o:=A 2 pah5 pah6;let p:=C 2 pPv o;let q:=A 4 pah4 p;let r:=A 7 n q;let s:=A 15 paIx r;let t:=A 25 j s;let u:=A 27 paIy paIz;A 50 t u
abbrev paie:=let i:=A 1 pgM pgW;A 2 pah8 i
abbrev pPJ:=C 2 paie pkj
abbrev paif:=A 1 pA4 pfm
abbrev paig:=let i:=A 2 pBR pBR;D 4 pBK i
abbrev paIB:=let i:=A 4 pPJ pPJ;let j:=C 2 paif pob;let k:=A 1 pPn pqF;let l:=A 0 k pO7;let m:=C 2 l pBP;let n:=A 3 j m;let o:=A 7 i n;let p:=B 6 paig paig;let q:=A 0 pvX pei;let r:=A 0 pWL q;let s:=D 1 pMw r;let t:=A 0 pgo pagN;let u:=A 1 pBV t;let v:=B 3 s u;let w:=A 5 p v;C 17 o w
abbrev paih:=A 1 pnA p5h
lemma pPK:Aug 1 4 4 0 5 0 3:=matrix_leaf (by decide)
abbrev paii:=A 1 pkm pkm
abbrev pB9:=D 0 pbX phG
abbrev paij:=let i:=A 1 pjH p4n;A 1 pB9 i
abbrev pdY:=L 0 px py
abbrev pog:=L 2 pk p2W
abbrev pCa:=B 0 pkg ptu
abbrev pkr:=let i:=B 2 pdY pog;A 1 i pCa
abbrev paik:=let i:=C 1 pqg pdr;let j:=A 2 pgL i;let k:=A 1 j pdl;A 2 k paid
abbrev paIC:=let i:=A 1 pBZ paih;let j:=C 0 pPK px;let k:=C 0 pgt j;let l:=A 0 poa k;let m:=A 1 l pkq;let n:=A 2 i m;let o:=A 4 pPJ n;let p:=A 1 pkq pkq;let q:=A 2 paii p;let r:=A 4 pahl q;let s:=A 7 o r;let t:=C 3 paij pkr;let u:=A 5 pO1 t;let v:=D 2 pag6 pahs;let w:=A 5 v paik;let x:=A 9 u w;A 19 s x
abbrev pail:=D 0 piz pcl
abbrev pPL:=let i:=B 1 pail pGy;A 1 pagI i
abbrev paim:=let i:=B 1 pail p9H;A 1 pMz i
abbrev pPM:=C 0 pgM pae3
abbrev pain:=let i:=E 1 pbF pWr;B 0 i pKU
abbrev paio:=A 1 pfz pbP
abbrev paID:=let i:=A 1 paib pPM;let j:=A 1 pain pain;let k:=A 2 i j;let l:=A 4 pagD k;let m:=A 0 pPu pagT;let n:=A 1 pPs m;let o:=A 2 n p2c;let p:=A 4 pahQ o;let q:=A 8 l p;let r:=A 1 paio pgN;let s:=A 1 ptH ptH;let t:=A 2 r s;let u:=A 5 pag8 t;let v:=D 2 pPL pahV;let w:=A 2 pag1 pW7;let x:=C 0 pqB pNw;let y:=A 0 pahW x;let z:=A 1 pgN y;let q18:=A 2 w z;let q19:=A 5 v q18;let q20:=A 10 u q19;A 20 q q20
abbrev paIE:=let i:=A 3 pPh pPh;let j:=C 1 ptA pB1;let k:=C 2 j pahH;let l:=A 1 pagw prf;let m:=C 2 l pahU;let n:=A 3 k m;let o:=A 7 i n;let p:=D 3 pPL pPL;let q:=D 3 paim paim;let r:=B 6 p q;let s:=A 12 pPF r;let t:=C 21 o s;A 36 t paID
abbrev paip:=D 1 pad pad
abbrev pPN:=D 0 pdT pBE
abbrev paiq:=B 1 paip pPN
abbrev pair:=A 0 pzy pn5
abbrev pais:=D 1 pcJ pdU
abbrev pPO:=let i:=D 1 pair paR;B 2 i pais
abbrev pPP:=D 0 phn phn
abbrev pPQ:=B 0 pPP pPP
abbrev pPR:=A 0 pn6 peN
abbrev phH:=H 1 pb9 paf
abbrev pdZ:=S 0 phH phi
abbrev ptN:=D 0 pdZ pr2
abbrev pait:=let i:=D 0 pgx pg0;let j:=S 0 pss pss;H 0 i j
abbrev pks:=B 1 ph9 plS
abbrev pPS:=A 1 pks pks
abbrev pd0:=A 0 phH pcf
abbrev paiu:=D 1 pPS pd0
abbrev ptO:=S 0 phH pcf
abbrev pCb:=D 1 pct ptO
abbrev paiv:=B 2 paiu pCb
abbrev paiw:=let i:=A 3 paiq paiq;let j:=A 0 pPO pPQ;let k:=D 5 i j;let l:=D 1 pjL pjL;let m:=D 1 pjM pgh;let n:=B 2 l m;let o:=D 0 pct pPR;let p:=B 1 o ptN;let q:=A 2 n p;let r:=A 5 pait paiv;let s:=D 5 q r;B 11 k s
abbrev paix:=A 22 paiw paiw
abbrev paiy:=D 44 paix paix
abbrev pCc:=B 1 pais pzz
abbrev pPT:=A 3 pCc pCc
abbrev paiz:=F 0 ppW pabd
abbrev paiA:=E 0 pG5 paiz
abbrev paiB:=let i:=W 1 pair pdU;let j:=D 1 pdU pdU;let k:=B 2 i j;let l:=B 0 paiA paiA;let m:=A 0 k l;D 5 pPT m
abbrev ptP:=C 1 pj8 ptA
abbrev pd1:=A 0 pn4 pcf
abbrev pCd:=D 1 pd1 pd1
abbrev paiC:=B 0 p09 pFE
abbrev paiD:=B 0 paiC paiC
abbrev ptQ:=B 1 psG piZ
abbrev pCe:=let i:=T 1 pqU ptQ;D 0 i pfr
abbrev pCf:=A 0 pB pj
abbrev paiE:=let i:=A 0 pnG pnG;A 0 pfv i
abbrev paiF:=A 1 pax pax
abbrev pCg:=A 0 peN pdS
abbrev pPU:=D 0 pd1 pCg
abbrev pPV:=D 0 pe8 pBE
abbrev paIF:=let i:=B 1 ptP ptP;let j:=D 0 pLv peO;let k:=E 0 j paiD;let l:=B 1 pCd k;let m:=A 3 i l;let n:=B 3 ptP pCe;let o:=A 0 plM pfw;let p:=D 0 pCf o;let q:=B 1 p paiE;let r:=A 1 n q;let s:=D 5 m r;let t:=D 1 pnE pnE;let u:=B 2 t paiF;let v:=D 0 pfU pfU;let w:=E 0 v paiD;let x:=B 0 pPU w;let y:=A 1 u x;let z:=B 0 pzz pPV;let q18:=B 2 pCd pCd;let q19:=A 4 z q18;let q20:=D 5 y q19;B 10 s q20
abbrev paiG:=D 0 pdT pe8
abbrev phI:=A 0 pK pK
abbrev pkt:=C 1 pC pbi
abbrev paiH:=D 2 phI pkt
abbrev ptR:=D 0 pdN pdD
abbrev ptS:=F 0 pp1 pbO
abbrev pPW:=C 0 pKj ptS
abbrev paIG:=let i:=D 1 pjM pjM;let j:=D 1 pKI pjL;let k:=B 2 i j;let l:=D 1 pkn ptR;let m:=B 1 l pKs;let n:=A 2 k m;let o:=D 1 pPW paQ;let p:=D 1 peH pax;let q:=B 2 o p;let r:=D 0 pcN pcN;let s:=D 0 pjm pjm;let t:=B 0 r s;let u:=A 0 q t;D 5 n u
abbrev paIH:=let i:=B 1 pJm paiG;let j:=D 1 pdT pdT;let k:=B 1 j pJi;let l:=A 3 i k;let m:=D 0 pr4 pLa;let n:=D 0 py1 py1;let o:=B 0 m n;let p:=A 1 pbg pbg;let q:=A 1 p pfv;let r:=B 3 paiH q;let s:=A 5 o r;let t:=D 5 l s;B 11 t paIG
abbrev paiI:=D 1 pcJ pcJ
abbrev pd2:=D 0 paI pav
abbrev paiJ:=let i:=D 0 prL prL;let j:=D 0 pdE pdE;B 0 i j
abbrev paiK:=D 1 pgX pdZ
abbrev paiL:=let i:=B 1 paiI prY;let j:=D 1 pkn pd2;let k:=A 0 pnL pyz;let l:=A 0 pfb k;let m:=B 1 j l;let n:=A 2 i m;let o:=D 1 pPS pcM;let p:=B 2 o paiK;let q:=A 5 paiJ p;D 5 n q
abbrev paiM:=let i:=B 11 paiB paiB;let j:=A 20 i paIF;let k:=B 10 paiL paiL;let l:=A 20 paIH k;D 42 j l
abbrev pPX:=let i:=Z 5 2 0 (U (V (U pzy))) (V ptS);D 1 i pad
abbrev paiN:=D 0 pe8 pe8
abbrev paiO:=B 0 paiN paiN
abbrev pPY:=let i:=D 1 pdT pnE;let j:=B 2 pPX i;A 0 j paiO
abbrev paiP:=let i:=H 0 pdI pbp;let j:=O 0 pbc i;H 1 j pfa
abbrev pfE:=A 0 phH phi
abbrev paiQ:=D 1 pfE pfE
abbrev paiR:=let i:=B 1 paiQ ptN;let j:=A 3 paiP i;D 4 pPY j
abbrev pPZ:=D 0 pki pki
abbrev pP0:=D 1 paQ paQ
abbrev pP1:=B 2 pPZ pP0
abbrev ptT:=D 0 pdQ pki
abbrev paiS:=B 1 ptT ptT
abbrev pP2:=A 2 pP1 paiS
abbrev paiT:=D 0 pbg pgx
abbrev poh:=C 1 p1 pb3
abbrev paiU:=D 2 phI poh
abbrev paiV:=let i:=A 0 pPu pjJ;C 1 pabR i
abbrev pP3:=D 1 pdZ pdZ
abbrev paiW:=let i:=D 1 pi0 pbg;H 2 i pyG
abbrev pP4:=C 0 px pbQ
abbrev poi:=C 0 paI phG
abbrev paiX:=D 1 pP4 poi
abbrev paII:=let i:=H 2 paiT psa;let j:=B 2 paiU paiV;let k:=A 4 i j;let l:=B 3 pCe pCe;let m:=D 0 pkc psE;let n:=B 1 m p8v;let o:=A 1 l n;let p:=D 7 k o;let q:=O 1 pbc p75;let r:=H 2 q pyG;let s:=B 2 pCb pP3;let t:=A 4 r s;let u:=A 0 pg0 pg0;let v:=A 0 pfv u;let w:=B 1 paiX v;let x:=A 2 paiW w;let y:=D 6 t x;B 13 p y
abbrev paiY:=let i:=D 4 pP2 pP2;let j:=B 8 paiR i;A 27 j paII
abbrev paiZ:=let i:=D 1 pax pax;B 2 pCe i
abbrev poj:=B 0 pPZ pPZ
abbrev pai0:=A 0 paiZ poj
abbrev pai1:=A 5 pai0 pai0
abbrev pai2:=A 1 pfm pfm
abbrev pai3:=let i:=W 0 pl9 pfr;A 2 i pai2
abbrev pai4:=W 0 paR pBE
abbrev pai5:=C 1 pxG pkb
abbrev pai6:=A 0 pgK pcN
abbrev pP5:=A 1 pcS pcS
abbrev pCh:=A 2 pai6 pP5
abbrev pai7:=let i:=A 0 paQ pacf;let j:=A 1 i paht;A 2 pCh j
abbrev pai8:=let i:=A 0 peH prL;let j:=A 1 pn9 pn9;let k:=A 2 i j;let l:=A 3 pai3 k;let m:=A 1 psc psc;let n:=A 2 pai4 m;let o:=A 0 pjF ptG;let p:=A 0 pzu o;let q:=A 1 pai5 p;let r:=A 2 n q;let s:=A 5 l r;let t:=A 11 pai1 s;let u:=A 5 pPY pPY;let v:=A 5 pai7 pai7;let w:=A 10 u v;A 20 t w
abbrev pai9:=D 2 pno paeq
abbrev paja:=let i:=D 0 pm7 psg;B 1 pai9 i
abbrev pP6:=D 1 pcM pd0
abbrev pajb:=D 1 pNe pdQ
abbrev pajc:=let i:=H 1 pvK pb8;let j:=O 2 pA i;H 2 ph3 j
abbrev pok:=F 0 pp1 pbG
abbrev pajd:=E 0 pajc pok
abbrev paje:=let i:=W 1 pajd pad;B 3 pajb i
abbrev pP7:=let i:=B 0 pJ8 pPP;A 1 paje i
abbrev pajf:=A 0 py pq
abbrev pCi:=D 1 pajf poi
abbrev pajg:=B 2 paiX paiV
abbrev pajh:=A 3 pP1 pajg
abbrev paji:=D 5 pajh pajh
abbrev ptU:=A 0 pQ pQ
abbrev pajj:=let i:=D 2 ptU poh;let j:=B 2 i pNC;A 4 paja j
abbrev pajk:=let i:=B 0 ptT pafv;A 1 paje i
abbrev pP8:=D 0 pcJ phn
abbrev pajl:=A 1 pPH pK1
abbrev pajm:=let i:=W 0 pgK png;B 1 pPN i
abbrev pcZ:=A 0 ptB pcf
abbrev pP9:=A 0 pdS pdS
abbrev pol:=D 0 pcZ pP9
abbrev paIJ:=let i:=D 1 paR pgb;let j:=B 1 i pP8;let k:=A 0 pag px;let l:=A 1 pga pfT;let m:=D 1 l pdN;let n:=D 3 k m;let o:=A 1 peL paq;let p:=C 2 o pajl;let q:=B 4 n p;let r:=A 7 j q;let s:=B 1 pCb pol;let t:=A 3 pajm s;D 5 r t
abbrev pQa:=let i:=B 1 pP6 ptN;A 3 pP1 i
abbrev paIK:=let i:=B 2 pP6 paiQ;let j:=A 4 paja i;let k:=D 6 j pPT;let l:=D 1 pio pcn;let m:=H 2 l pr5;let n:=B 1 pCi pac9;let o:=A 2 m n;let p:=D 6 pP7 o;let q:=B 13 k p;let r:=B 10 paji paji;let s:=A 20 q r;let t:=D 7 pajj pajj;let u:=D 7 pajk pajk;let v:=B 14 t u;let w:=D 5 pQa pQa;let x:=B 10 paIJ w;let y:=A 25 v x;A 53 s y
abbrev pajn:=A 1 pks phq
abbrev pCj:=D 0 pax ptC
abbrev pajo:=A 2 pCj pO5
abbrev pQb:=A 0 paQ pki
abbrev pajp:=C 0 pnE ptC
abbrev paIL:=let i:=D 1 pajn pd1;let j:=B 2 i pP6;let k:=A 5 pait j;let l:=A 4 k pP2;let m:=A 1 pQb pagR;let n:=A 2 pajo m;let o:=A 2 pajp pP5;let p:=A 0 pcN pcN;let q:=A 1 pcz pcO;let r:=A 1 q pah9;let s:=A 2 p r;let t:=A 2 o s;let u:=A 5 n t;A 10 l u
abbrev pCk:=D 0 pdU phn
abbrev ptV:=A 0 pdN pbq
abbrev pajq:=let i:=W 0 pgT php;let j:=B 1 pCk i;let k:=A 0 pa1 pj;let l:=D 1 k ptV;let m:=A 0 pdN paM;let n:=A 1 pyu pah0;let o:=C 1 m n;let p:=B 2 l o;A 3 j p
abbrev pajr:=A 0 pad pfr
abbrev pajs:=let i:=A 1 pajr pPf;let j:=D 0 ptO pPR;let k:=A 2 j paii;A 3 i k
abbrev pQc:=A 0 pafu poj
abbrev pajt:=A 1 pajp pBJ
abbrev paIM:=let i:=D 0 pi7 pdJ;let j:=H 1 i prT;let k:=B 1 pP3 pol;let l:=A 3 j k;let m:=A 4 pQc l;let n:=A 0 pdQ phn;let o:=D 1 peu peu;let p:=A 0 o pwF;let q:=A 2 pAN p;let r:=A 2 n q;let s:=A 1 pQb paga;let t:=A 2 r s;let u:=A 2 pajt pajt;let v:=A 4 t u;A 9 m v
abbrev paju:=D 1 paR paR
abbrev pQd:=B 1 paju pCk
abbrev pCl:=A 0 pjn pju
abbrev pajv:=A 0 pfe pz6
abbrev pajw:=let i:=A 0 pCl pajv;B 1 pCi i
abbrev pajx:=A 2 pQd pajw
abbrev pku:=A 0 pn4 phi
abbrev pajy:=let i:=A 0 pku pr2;let j:=A 1 phE phE;A 2 i j
abbrev pajz:=let i:=A 0 paR php;let j:=A 0 ptA pOC;let k:=A 1 i j;A 3 k pajy
abbrev paIN:=let i:=A 44 paiY paiY;let j:=A 41 pai8 pai8;let k:=A 82 i j;let l:=A 5 pajq pajq;let m:=A 5 pajs pajs;let n:=A 10 l m;let o:=A 20 paIL n;let p:=A 5 pajx pajx;let q:=A 5 pajz pajz;let r:=A 10 p q;let s:=A 20 paIM r;let t:=A 38 o s;let u:=A 77 paIK t;A 176 k u
abbrev pajA:=let i:=D 1 pKk pdU;B 2 i paip
abbrev pajB:=let i:=E 0 pJF pOE;let j:=D 0 pq9 php;B 0 i j
abbrev pajC:=A 0 pajA pajB
abbrev pCm:=let i:=B 0 p7R pcK;E 1 pcj i
abbrev pajD:=D 1 pcZ pcZ
abbrev pajE:=A 1 phq phq
abbrev ptW:=D 1 pdF pd1
abbrev pCn:=let i:=B 2 pajb paju;A 0 i pPQ
abbrev ptX:=A 0 pPO pajB
abbrev pCo:=E 0 pyM pady
abbrev pajF:=let i:=D 5 pajC pajC;let j:=D 1 pBx peH;let k:=D 1 pdQ pdQ;let l:=B 2 j k;let m:=A 0 l paiJ;let n:=D 0 psg psg;let o:=B 0 pCm n;let p:=B 1 pajD pPU;let q:=A 3 o p;let r:=D 4 m q;let s:=B 9 i r;let t:=D 0 pdJ pju;let u:=A 0 pss psh;let v:=B 0 t u;let w:=D 1 pajE pcZ;let x:=B 2 w ptW;let y:=A 5 v x;let z:=D 5 y pCn;let q18:=B 1 pCo pJ8;let q19:=A 2 paiS q18;let q20:=D 4 ptX q19;let q21:=B 9 z q20;A 19 s q21
abbrev pQe:=A 0 pajA paiO
abbrev pCp:=E 0 pgl pPk
abbrev pajG:=let i:=A 1 peR peR;A 2 pCk i
abbrev pajH:=let i:=C 1 pCp pO2;let j:=A 2 i pdL;A 3 j pajG
abbrev pajI:=let i:=D 5 pQe pQe;let j:=A 6 pajH pajH;A 12 i j
abbrev pajJ:=let i:=A 0 pfg pba;let j:=B 1 p69 piS;let k:=A 1 pjy j;let l:=C 1 i k;let m:=B 2 pCi l;A 3 paiP m
abbrev ptY:=D 0 paQ pfr
abbrev pajK:=let i:=A 1 pj0 pcv;let j:=A 2 ptY i;let k:=A 1 ptT pagW;A 2 j k
abbrev paIO:=let i:=D 4 pQe pajJ;let j:=A 5 pajK pajK;let k:=A 10 i j;let l:=A 2 pKK pJH;let m:=A 0 pfm p34;let n:=A 1 ptY m;let o:=A 2 l n;let p:=A 0 pkb pyA;let q:=A 1 pP8 p;let r:=A 1 pCj pab1;let s:=A 2 q r;let t:=A 4 o s;let u:=A 9 paiR t;A 18 k u
abbrev pajL:=D 0 pku pzg
abbrev pajM:=let i:=D 1 pnc pnc;let j:=B 2 i pai9;let k:=D 0 pdF pCg;let l:=B 1 k pajL;let m:=A 2 j l;D 5 m pCn
abbrev pajN:=let i:=D 1 p7s pnE;let j:=E 0 pajc pxm;let k:=W 1 j pax;B 3 i k
abbrev pQf:=D 1 peT pcZ
abbrev pom:=B 1 pji pqj
abbrev pajO:=A 1 pom pks
abbrev pajP:=let i:=D 1 pajO ptO;let j:=B 2 i pajD;A 5 poj j
abbrev pQg:=let i:=B 2 paiu pP3;A 5 pPQ i
lemma paIP:Aug 1 4 8 0 12 5 0:=matrix_leaf (by decide)
abbrev pQh:=let i:=D 0 pcc pcc;let j:=D 0 p9 p9;let k:=F 0 paIP j;B 0 i k
abbrev pajQ:=B 1 ptY ptY
abbrev paIQ:=let i:=B 1 pCm pCm;let j:=C 0 pQh pagi;let k:=B 0 pol j;let l:=A 1 i k;let m:=D 3 pajJ l;let n:=A 2 pajQ pajQ;let o:=D 0 pnc ps2;let p:=B 1 o pCm;let q:=D 0 pCg pCg;let r:=B 0 pol q;let s:=A 1 p r;let t:=D 3 n s;B 7 m t
abbrev pQi:=D 0 pfr pfr
abbrev pQj:=A 0 p6 p6
abbrev pCq:=C 1 pz pjk
abbrev pajR:=A 0 prK par
abbrev pajS:=let i:=D 1 pajf ptV;let j:=B 1 i paiE;let k:=A 2 pQd j;D 5 k pajP
abbrev paIR:=let i:=B 11 pajM pajM;let j:=B 2 pQf pQf;let k:=A 4 pajN j;let l:=D 5 k pajP;let m:=D 5 pQg pQg;let n:=B 10 l m;let o:=A 25 i n;let p:=B 0 pPN pQi;let q:=D 2 pQj pCq;let r:=C 1 pajR pac8;let s:=B 2 q r;let t:=A 4 p s;let u:=A 2 pCc pajw;let v:=D 5 t u;let w:=B 10 v pajS;let x:=A 20 paIQ w;D 34 o x
abbrev pajT:=C 1 pke pcS
abbrev pajU:=A 1 pbW pbW
abbrev pajV:=A 2 pP0 pajU
abbrev pajW:=A 1 pkb pbV
abbrev ptZ:=A 0 pbg ptF
abbrev paIS:=let i:=B 3 pPX pPX;let j:=C 1 pac6 py2;let k:=B 2 paiH j;let l:=A 4 i k;let m:=B 2 pCi pNC;let n:=A 3 pajm m;let o:=D 5 l n;let p:=W 1 peJ pd0;let q:=C 2 pajR pajl;let r:=A 3 p q;let s:=A 5 pajV r;let t:=A 2 pJm pajW;let u:=A 1 ptZ ptZ;let v:=A 2 pCb u;let w:=A 4 t v;let x:=A 8 s w;A 17 o x
abbrev pajX:=C 0 pke pAN
abbrev pQk:=D 0 peH ptC
abbrev pajY:=let i:=A 1 pK9 pK9;let j:=A 2 pajX i;A 3 pajV j
abbrev pQl:=A 0 pjv pg0
abbrev pQm:=let i:=D 2 ptU pCq;let j:=A 1 phw pdH;let k:=A 1 j pQl;let l:=B 3 i k;A 5 poj l
abbrev pajZ:=let i:=A 1 pjV pcG;let j:=A 2 ptT i;let k:=A 1 pQl pQl;let l:=A 2 pPU k;A 3 j l
abbrev paIT:=let i:=B 1 paiF pajX;let j:=B 1 pajT pCj;let k:=A 3 i j;let l:=W 1 pgK pax;let m:=B 1 l ptY;let n:=B 1 pP0 pQk;let o:=A 3 m n;let p:=D 6 k o;let q:=A 7 pajY pajY;let r:=A 14 p q;let s:=D 2 phF pkt;let t:=B 2 s pMU;let u:=A 4 pajN t;let v:=D 5 u pQm;let w:=A 2 pP8 pnl;let x:=A 2 ptW pOz;let y:=A 4 w x;let z:=A 6 y pajZ;let q18:=A 13 v z;A 28 r q18
abbrev paIU:=let i:=D 38 pajF pajF;let j:=A 22 pajI pajI;let k:=A 37 j paIO;let l:=A 81 i k;let m:=D 7 pP7 pP7;let n:=E 1 pyM pO8;let o:=A 2 n pnl;let p:=A 2 pajT pO5;let q:=A 4 o p;let r:=A 2 paiI pyd;let s:=A 3 r pajG;let t:=A 7 q s;let u:=A 15 m t;let v:=A 32 u paIS;let w:=A 54 v paIT;let x:=A 115 paIR w;A 196 l x
abbrev paj0:=let i:=D 0 p4J ps2;let j:=D 0 pno pno;let k:=B 0 i j;A 5 k paiv
abbrev paj1:=let i:=D 5 pCn pCn;let j:=D 5 paj0 paj0;B 10 i j
abbrev paj2:=A 2 pQb paie
abbrev pQn:=L 0 pa6 pa6
abbrev pQo:=B 0 pQn pGg
abbrev paIV:=let i:=A 5 pQc pQc;let j:=A 3 paj2 paj2;let k:=A 0 pgT pe8;let l:=A 1 k pPp;let m:=A 2 pCh l;let n:=A 5 j m;let o:=A 11 i n;let p:=A 1 pai6 pBJ;let q:=A 2 pai3 p;let r:=A 2 pajr paif;let s:=D 0 pbG pnh;let t:=E 0 pji pQo;let u:=B 0 s t;let v:=A 2 u pO3;let w:=A 2 r v;let x:=A 5 q w;let y:=A 10 pai1 x;A 20 o y
abbrev paj3:=let i:=B 0 pQi pQi;A 0 paiZ i
abbrev paj4:=let i:=C 1 pft pnz;let j:=A 2 i pPE;let k:=A 0 pbo psu;let l:=A 1 pCo k;A 2 j l
abbrev pt0:=B 0 pjP pa0
abbrev paj5:=A 0 pacl pLc
abbrev paIW:=let i:=D 0 pBD pBD;let j:=B 0 p7P i;let k:=A 1 pt0 pt0;let l:=D 1 k pfE;let m:=B 2 l paiK;let n:=A 5 j m;let o:=D 2 paj5 paj5;let p:=B 1 o ptP;let q:=B 0 pPV pPV;let r:=A 0 p q;let s:=D 5 n r;let t:=A 2 pCo pyS;let u:=A 0 pmF paee;let v:=A 1 prY u;let w:=A 2 t v;let x:=A 1 pcG paeR;let y:=A 2 pCo x;let z:=D 0 paR png;let q18:=A 1 z pzQ;let q19:=A 2 y q18;let q20:=A 5 w q19;A 10 s q20
abbrev pQp:=let i:=A 1 prN prN;A 2 pcA i
abbrev paIX:=let i:=A 1 pqX prG;let j:=A 1 i pjV;let k:=A 3 pCk j;let l:=A 1 pnz pnz;let m:=A 2 pai4 l;let n:=A 3 k m;let o:=D 1 pdQ pn9;let p:=A 1 pe7 pPH;let q:=C 1 pcv p;let r:=B 2 o q;let s:=D 2 pcN pQp;let t:=B 2 s pLf;let u:=A 4 r t;C 8 n u
abbrev pQq:=A 0 pk pk
abbrev pQr:=let i:=C 0 pAR pzX;A 1 i pPb
abbrev paj6:=let i:=A 2 paiG pajW;let j:=A 0 pj0 pgZ;let k:=A 1 pzz j;A 2 i k
lemma paIY:Aug 1 3 3 0 1 0 3:=matrix_leaf (by decide)
abbrev paIZ:=let i:=T 0 paIY pd;let j:=C 0 pbN i;let k:=A 0 plt j;let l:=A 1 pcK k;let m:=D 1 pad l;let n:=B 1 pBi pBi;let o:=A 2 pjy n;let p:=C 2 pbW o;let q:=B 3 m p;let r:=A 0 pnn pkk;let s:=D 0 pfr r;let t:=E 0 pfl paeK;let u:=B 0 s t;A 0 q u
abbrev paI0:=let i:=W 1 paR pdU;let j:=A 1 ptx peR;let k:=A 2 i j;let l:=A 0 pcJ pe8;let m:=A 2 pLQ pQp;let n:=A 2 l m;let o:=A 3 k n;let p:=D 7 pPT o;let q:=B 15 p paIX;let r:=H 1 paiT pfa;let s:=A 0 pav pbp;let t:=D 0 pQq s;let u:=A 0 pfb pajv;let v:=B 1 t u;let w:=A 1 r v;let x:=A 2 pQr pQr;let y:=D 4 w x;let z:=C 5 paj6 paIZ;let q18:=B 10 y z;A 17 q q18
abbrev paj7:=A 0 pPO poj
abbrev paj8:=D 5 paj7 paj7
abbrev pQs:=A 1 pom pom
abbrev paj9:=A 0 pfd ptF
abbrev paI1:=let i:=B 1 pol pol;let j:=A 2 pQd i;let k:=W 1 pQs pd0;let l:=B 2 k pCd;let m:=A 5 poj l;let n:=A 5 j m;let o:=C 0 pN p8r;let p:=B 0 pji o;let q:=A 0 phH p;let r:=A 0 q php;let s:=A 2 r pP5;let t:=A 3 s pajy;let u:=A 0 pct pzg;let v:=A 1 paj9 phE;let w:=A 2 u v;let x:=A 3 pajo w;let y:=A 6 t x;A 12 n y
abbrev paI2:=let i:=B 10 paj8 paj8;let j:=B 1 ptN ptN;let k:=A 2 pCc j;let l:=D 5 k pQg;let m:=D 5 pQm pQa;let n:=B 10 l m;let o:=A 20 i n;let p:=A 5 ptX ptX;let q:=A 3 pCh pCh;let r:=A 2 pai5 pahN;let s:=A 2 r pQr;let t:=A 5 q s;let u:=A 11 p t;let v:=A 22 u paI1;D 43 o v
abbrev paka:=A 0 peN peN
abbrev pakb:=D 0 pcM paka
abbrev pCr:=A 0 prG pfe
abbrev paI3:=let i:=D 5 ptX ptX;let j:=A 1 pOJ pOJ;let k:=A 2 prY j;let l:=A 2 ptP pai2;let m:=A 3 k l;let n:=A 5 m paj6;let o:=A 11 i n;let p:=A 2 pQk pajU;let q:=A 2 pakb pOz;let r:=A 3 p q;let s:=C 1 pnB pzY;let t:=A 2 pCj s;let u:=D 0 pd0 paka;let v:=A 1 pCr pCr;let w:=A 2 u v;let x:=A 3 t w;let y:=A 6 r x;let z:=A 12 pajS y;A 22 o z
abbrev pakc:=D 0 pfE py4
abbrev pakd:=let i:=A 0 pgb p4b;A 2 i pagE
abbrev pake:=let i:=C 1 pfl pAu;A 1 pQk i
abbrev pakf:=let i:=D 1 php psc;let j:=A 0 p3H pPD;let k:=C 1 j pzD;B 1 i k
abbrev pon:=Z 8 1 0 (U (V (U peI))) (V plV)
abbrev paI4:=let i:=A 1 pon pfE;let j:=A 1 pkm pahK;let k:=A 2 i j;let l:=A 4 pakd k;let m:=D 7 pQm l;let n:=D 1 paQ pcS;let o:=A 2 pjH p70;let p:=C 2 pj0 o;let q:=B 3 n p;let r:=A 0 peS pwF;let s:=D 0 pKF r;let t:=A 0 ptF pdJ;let u:=C 1 t paih;let v:=B 1 s u;let w:=A 1 q v;let x:=C 6 pajZ w;B 12 m x
abbrev paI5:=let i:=B 1 pakb pakc;let j:=A 2 paiW i;let k:=A 1 paR paR;let l:=A 2 k pPE;let m:=A 3 l pakd;let n:=D 7 j m;let o:=A 2 pake pake;let p:=A 2 pakf pakf;let q:=C 4 o p;let r:=B 8 n q;let s:=A 24 r paI4;let t:=C 45 paI3 s;B 88 paI2 t
abbrev paI6:=let i:=B 88 paiy paiy;let j:=B 84 paiM paiM;let k:=A 168 i j;let l:=D 346 k paIN;let m:=A 20 paj1 paj1;let n:=D 41 m paIV;let o:=D 5 paj3 paj3;let p:=A 5 paj4 paj4;let q:=A 10 o p;let r:=A 20 q paIW;let s:=C 45 r paI0;let t:=B 85 n s;let u:=A 171 t paI5;let v:=C 337 paIU u;B 690 l v
lemma paI7:Aug 57 81 135 2300 0 0 0:=let i:=A 117 pahk pahk;let j:=A 234 paIg i;let k:=A 125 paIt paIv;let l:=A 34 paIB paIC;let m:=A 70 l paIE;let n:=A 136 paIA m;let o:=A 234 k n;let p:=A 460 j o;E 1380 p paI6
abbrev pt1:=C 0 pfc pk
abbrev pt2:=D 0 pjj pt1
abbrev pakg:=A 1 pjg pjg
abbrev pkv:=D 0 pn8 pcU
abbrev pQt:=A 1 pkv pcB
abbrev poo:=C 0 pa4 pB
abbrev pCs:=D 0 pB3 poo
abbrev pakh:=A 1 pCs pdW
abbrev pCt:=A 1 pAz pAz
abbrev pQu:=A 1 pCt pdW
abbrev pfF:=A 1 pfo pfo
abbrev pop:=D 0 pdr pJ
abbrev pt3:=D 0 pT pT
abbrev phJ:=B 0 pop pt3
abbrev paki:=E 0 prN pdA
abbrev pkw:=D 0 pP pbe
abbrev pkx:=B 0 paki pkw
abbrev pQv:=A 1 phJ pkx
abbrev pakj:=let i:=C 1 pmk ptf;A 2 i pQv
abbrev poq:=D 0 pi5 pgV
abbrev pCu:=A 1 pj7 pj7
abbrev pCv:=L 0 py py
abbrev por:=B 0 paV pCv
abbrev pt4:=D 1 p1 p1
abbrev pakk:=B 1 pt4 pbS
abbrev pt5:=A 3 por pakk
abbrev pakl:=A 1 pIx pdz
abbrev pCw:=B 0 paV paV
abbrev paS:=D 0 pC pQ
abbrev pt6:=B 1 pi8 paS
abbrev pfG:=A 2 pCw pt6
abbrev pt7:=A 2 pakl pfG
abbrev pt8:=L 0 pag pag
abbrev pky:=F 1 pig piw
abbrev phK:=L 2 py pky
abbrev pQw:=B 2 pt8 phK
abbrev pos:=D 0 paM paM
abbrev pakm:=let i:=B 0 pnX pos;A 1 pQw i
abbrev pQx:=A 3 pfF pakm
abbrev pt9:=A 1 pbu pcB
abbrev phL:=L 0 pbI pag
abbrev pQy:=F 2 pr pwj
abbrev pot:=Z 6 0 2 pq (U pQy)
abbrev pakn:=H 2 phL pot
abbrev pua:=D 0 pbz pcR
abbrev phM:=B 0 peY pua
abbrev pd3:=A 1 pakn phM
abbrev pako:=A 3 pt9 pd3
abbrev pakp:=A 5 pQx pako
abbrev paI8:=let i:=A 2 pt2 pakg;let j:=A 2 i pQt;let k:=A 1 pFT ptq;let l:=A 2 pakh k;let m:=A 4 j l;let n:=A 2 pQu pfF;let o:=A 4 n pakj;let p:=A 9 m o;let q:=A 2 poq pCu;let r:=A 3 q pt5;let s:=A 3 r pt7;let t:=A 10 s pakp;A 19 p t
abbrev pub:=C 0 pfT pj
abbrev phN:=D 0 pub pci
abbrev puc:=A 1 phN pcV
abbrev pQz:=A 0 pjg psY
abbrev pakq:=let i:=C 0 pO6 pOG;A 1 i pQz
abbrev pakr:=let i:=C 1 paK piZ;let j:=D 1 paba i;B 1 j ps8
abbrev pQA:=A 2 pt9 pt9
abbrev pCx:=A 1 pBr pnO
abbrev paks:=let i:=A 2 pCx pCx;A 4 pQA i
abbrev pkz:=D 0 pkp pbl
abbrev pQB:=let i:=E 0 pjP ptK;A 0 i pCp
abbrev pQC:=A 1 pkz pQB
abbrev pud:=A 3 pp2 pakk
abbrev pue:=A 3 pQC pud
abbrev paI9:=let i:=D 0 pap pln;let j:=A 1 phH pn4;let k:=C 2 peo j;let l:=B 3 i k;let m:=L 0 pj p6;let n:=O 0 pc4 paw;let o:=H 0 m n;let p:=O 0 pbe peN;let q:=E 0 pgD pza;let r:=B 0 p q;let s:=B 0 o r;let t:=A 0 l s;C 3 pue t
abbrev pakt:=A 0 ph2 pkc
abbrev pCy:=G 0 paV paV
abbrev pQD:=let i:=G 0 pev pdY;let j:=F 0 i pCy;C 0 ptI j
abbrev paku:=let i:=A 0 phB pakt;A 1 i pQD
abbrev pCz:=C 1 pLr pd1
abbrev pCA:=A 0 pT pK
abbrev pCB:=C 1 pCA pct
abbrev pakv:=D 0 pt1 pt1
abbrev pQE:=let i:=A 1 ptD ptD;A 2 pakv i
abbrev pQF:=let i:=A 0 pfk pOG;let j:=A 1 pB4 i;A 2 pQE j
abbrev phO:=A 1 phz phz
abbrev pQG:=A 2 phO phO
abbrev pCC:=B 0 pfy pdY
abbrev puf:=B 1 pbS pbS
abbrev pkA:=A 2 pCC puf
abbrev pou:=A 2 puc pkA
abbrev pakw:=A 4 pou pou
abbrev pug:=let i:=A 1 pfS p1;A 2 pgf i
abbrev pQH:=A 1 pug pcV
abbrev pQI:=D 1 pC pC
abbrev pQJ:=let i:=B 0 pt3 pt3;let j:=B 2 pxC pQI;A 4 i j
abbrev pakx:=A 4 pQH pQJ
abbrev paky:=A 0 pj8 pj8
abbrev pCD:=A 0 pbu paky
abbrev pQK:=G 0 pev pev
abbrev pakz:=G 0 pew paV
abbrev pCE:=F 0 pQK pakz
abbrev pQL:=C 0 ptI pCE
abbrev pakA:=A 1 pCD pQL
abbrev pakB:=A 2 pakx pakA
abbrev pkB:=D 0 pcQ pbm
abbrev pov:=A 1 pkB pfo
abbrev pQM:=A 2 pov pov
abbrev pQN:=D 0 pci pty
abbrev pakC:=C 0 pj8 pki
lemma paJa:Aug 1 2 2 0 1 1 1:=matrix_leaf (by decide)
abbrev pQO:=C 0 paJa pp
abbrev pakD:=W 0 pe pQO
abbrev pakE:=C 1 pq4 pj6
abbrev pfH:=A 1 pgQ phJ
abbrev pQP:=let i:=A 2 pakE pfH;let j:=A 1 pBs pnO;let k:=A 2 j pBu;A 5 i k
abbrev pCF:=D 0 pci pci
abbrev pQQ:=A 1 pCF pbu
abbrev pCG:=A 2 pxn pt6
abbrev pQR:=A 2 pQQ pCG
abbrev pQS:=A 0 pdo pfw
abbrev pakF:=let i:=C 0 p95 pQS;B 1 i pfu
abbrev pQT:=A 0 pj pj
abbrev pakG:=A 0 pfq p6
abbrev pakH:=let i:=D 2 pQT poh;let j:=C 2 pakG pajn;B 3 i j
abbrev pQU:=A 5 pakF pakH
abbrev pCH:=C 6 pQR pQU
abbrev pCI:=C 0 peE ptK
abbrev pakI:=A 1 pCI pCI
abbrev pCJ:=A 1 pakI pgo
abbrev puh:=L 0 pbI pbI
abbrev pui:=L 2 px pky
abbrev pakJ:=G 2 puh pui
abbrev phP:=D 0 paq paM
abbrev pQV:=B 0 phP pqN
abbrev pkC:=A 1 pakJ pQV
abbrev pQW:=A 3 pCJ pkC
abbrev pakK:=let i:=C 0 psY pfr;A 0 pbt i
abbrev pCK:=C 0 pP pK
abbrev pakL:=Z 8 1 0 (U (V (U prZ))) (V plV)
abbrev pakM:=A 0 pbk p6
abbrev pakN:=C 1 pakM pdZ
abbrev pakO:=let i:=C 1 pCK pakL;A 1 i pakN
abbrev paJb:=let i:=A 4 pQF pQF;let j:=A 4 pQG pQG;let k:=A 8 i j;let l:=A 9 pakw pakB;let m:=A 17 k l;let n:=B 0 pQN pakC;let o:=B 0 pce pakD;let p:=C 0 o pq;let q:=D 1 p ps6;let r:=B 2 q pBC;let s:=A 4 n r;let t:=C 4 pQM s;let u:=A 9 t pQP;let v:=A 2 pakK pakO;let w:=A 3 pQW v;let x:=A 9 pCH w;let y:=A 18 u x;A 35 m y
abbrev puj:=A 1 pxZ pdz
abbrev pCL:=L 0 pcg pcg
abbrev pCM:=Y 4 0 0 pCL (U pew)
abbrev pCN:=D 1 pco pfq
abbrev pakP:=B 1 pCN pi8
abbrev pakQ:=let i:=A 3 pCM pakP;A 3 puj i
abbrev puk:=A 0 pmd pmd
abbrev pQX:=A 0 poq puk
abbrev pQY:=B 0 pdB pdB
abbrev pakR:=A 1 pQY pkx
abbrev pfI:=A 1 pgQ pgQ
abbrev pQZ:=A 2 pfF pfI
abbrev pQ0:=A 1 pdW pdW
abbrev pkD:=A 1 pjf pjf
abbrev pakS:=B 1 pCN paS
abbrev pakT:=A 3 piI pakS
abbrev pakU:=A 3 puj pakT
abbrev pd4:=D 0 p1 p6
abbrev pQ1:=B 0 pd4 pkw
abbrev pakV:=let i:=B 0 pjd pjd;let j:=A 1 i pQ1;let k:=A 1 pQX j;A 2 pakU k
abbrev pCO:=A 1 pn2 ptg
abbrev pQ2:=B 1 phP phP
abbrev pakW:=A 2 por pQ2
abbrev pow:=B 0 pdY pdY
abbrev pCP:=D 0 paI pbJ
abbrev pCQ:=B 1 plZ pCP
abbrev pQ3:=A 2 pow pCQ
abbrev pakX:=A 2 pt9 pQ3
abbrev pakY:=let i:=A 2 pCO pakW;let j:=A 4 i pakX;A 8 pakV j
abbrev pakZ:=A 1 pYp ps0
abbrev pul:=B 1 pop pop
abbrev pum:=A 2 pxn pul
abbrev pQ4:=A 2 pakZ pum
abbrev pQ5:=D 1 pn8 pkh
abbrev pak0:=B 2 pQ5 px7
abbrev pkE:=D 0 px px
abbrev pQ6:=D 1 pkE paS
abbrev pkF:=C 1 pakM pgX
abbrev pak1:=B 1 pQ6 pkF
abbrev pCR:=A 2 pak0 pak1
abbrev pak2:=A 2 por ps7
abbrev pQ7:=A 2 phO pak2
abbrev pQ8:=A 1 pBg pfu
abbrev pQ9:=C 1 peq pon
abbrev pak3:=A 0 pdr pD
abbrev pRa:=C 1 pak3 pfE
abbrev pCS:=let i:=A 2 pQ9 pRa;let j:=A 4 pQ8 i;A 7 pQ7 j
abbrev pak4:=let i:=C 6 pQ4 pCR;A 11 i pCS
abbrev pRb:=L 0 pcg pa9
abbrev pak5:=Y 5 0 0 pRb (U pdB)
abbrev pak6:=D 1 pz pz
abbrev pak7:=let i:=D 0 pif pif;B 2 i pak6
abbrev pak8:=A 2 pak5 pak7
abbrev pRc:=A 2 pakZ pak8
abbrev pun:=A 0 ptB pp5
abbrev pRd:=C 1 pKU pun
abbrev pak9:=let i:=D 1 pjj pLx;let j:=C 1 piM pgb;let k:=B 2 i j;let l:=D 1 pme paS;let m:=B 1 l pRd;let n:=A 2 k m;C 6 pRc n
abbrev pox:=L 0 pec pec
abbrev poy:=Y 6 0 0 pox (U pb4)
abbrev pala:=B 1 pBj pBj
abbrev pRe:=A 2 poy pala
abbrev pCT:=A 2 phO pRe
abbrev pCU:=A 0 pahg pcW
abbrev palb:=C 0 phH pCU
abbrev palc:=let i:=E 0 plO ptK;C 1 i palb
abbrev pRf:=let i:=A 1 pQX pakR;let j:=A 2 pakQ i;let k:=A 2 pQ0 pkD;let l:=A 4 pQZ k;let m:=A 8 j l;let n:=A 15 m pakY;let o:=C 1 pLr pdF;let p:=A 2 o palc;let q:=A 4 pQ8 p;let r:=A 7 pCT q;let s:=A 11 pak9 r;let t:=A 20 pak4 s;A 40 n t
abbrev paJc:=let i:=A 1 puc pakq;let j:=A 2 pakr pakr;let k:=C 4 i j;let l:=A 8 k paks;let m:=A 1 px7 pb2;let n:=A 1 pCz pCB;let o:=A 3 m n;let p:=A 6 paku o;let q:=A 8 paI9 p;let r:=A 16 l q;let s:=A 31 paI8 r;let t:=A 68 s paJb;let u:=A 70 pRf pRf;A 140 t u
abbrev pRg:=C 0 peA pE
abbrev puo:=D 0 pRg pcU
abbrev pkG:=D 0 pcT pcC
abbrev pRh:=A 1 pkG pdz
abbrev pCV:=A 1 pkv pbu
abbrev pRi:=A 1 pII padv
abbrev pald:=A 1 pmi pjf
abbrev pale:=let i:=C 1 pqM pj6;A 2 i pald
abbrev pkH:=D 0 pbn pcX
abbrev pRj:=A 1 pkH pdW
abbrev pRk:=A 2 pCy pxw
abbrev poz:=A 1 pxF pn2
abbrev palf:=A 2 poz pfG
abbrev palg:=let i:=A 2 pRj pRk;A 4 i palf
abbrev pCW:=A 0 pqJ phx
abbrev pRl:=A 0 pdz pCW
abbrev palh:=A 1 pRl pBT
abbrev pali:=D 1 pci pj2
abbrev palj:=B 1 pali peK
abbrev palk:=A 2 piI pah6
abbrev pRm:=C 1 pxk pdT
abbrev pRn:=A 2 pNY pRm
abbrev pall:=A 1 pxH ptg
abbrev palm:=A 2 pall pkA
abbrev paln:=D 0 pbl pkc
abbrev pCX:=A 0 pz pK
abbrev pup:=B 1 pie pxr
abbrev palo:=A 1 pup pom
abbrev palp:=let i:=B 1 paln pfp;let j:=A 0 pan pan;let k:=D 2 j pCq;let l:=C 2 pCX palo;let m:=B 3 k l;let n:=A 5 i m;C 6 palm n
abbrev poA:=Z 6 0 0 pag (V py)
abbrev phQ:=L 2 pq pQy
abbrev pRo:=B 0 pkg pOs
abbrev pRp:=A 1 phA phA
abbrev pCY:=A 0 pz pT
abbrev pRq:=C 1 pCY pcZ
abbrev pRr:=A 0 pP pP
abbrev poB:=C 1 pRr pd0
abbrev pRs:=A 1 pRq poB
abbrev palq:=let i:=B 2 poA phQ;let j:=A 1 i pRo;let k:=A 3 phO j;let l:=A 3 pRp pRs;let m:=A 5 k l;A 10 palp m
abbrev paJd:=let i:=A 1 puo pxl;let j:=A 2 i pRh;let k:=A 2 pCV pRi;let l:=A 4 j k;let m:=A 4 pale pale;let n:=A 8 l m;let o:=A 2 pakx palh;let p:=A 9 palg o;let q:=A 17 n p;let r:=A 2 poz poz;let s:=A 2 palj palj;let t:=C 4 r s;let u:=C 1 pmk pA0;let v:=A 2 u palk;let w:=C 1 pke paQ;let x:=A 1 w phA;let y:=A 2 x pRn;let z:=A 5 v y;let q18:=A 9 t z;let q19:=A 19 q18 palq;A 36 q q19
abbrev pCZ:=A 2 pp2 ps7
abbrev puq:=A 1 piM piM
abbrev poC:=D 1 pbw pdr
abbrev pRt:=B 1 poC peX
abbrev poD:=A 3 pfC pRt
abbrev palr:=let i:=A 2 pkv puq;let j:=A 3 i poD;let k:=A 3 j pQR;A 9 k pakB
abbrev pals:=D 1 pi6 pLy
abbrev pur:=B 1 pals pbt
abbrev palt:=C 0 pCI ptn
abbrev palu:=let i:=C 0 pj7 pgm;let j:=A 1 i palt;let k:=A 2 pCx j;A 4 pakj k
abbrev pC0:=A 1 puq pbu
abbrev palv:=A 0 pb2 pakC
abbrev pus:=A 1 phI pon
abbrev palw:=A 0 pb1 pb1
abbrev paJe:=let i:=B 0 pakD paj;let j:=A 0 pW i;let k:=A 1 p7 j;let l:=A 0 k pft;let m:=A 1 pxZ l;let n:=A 2 pRi m;let o:=A 4 pQM n;let p:=C 1 pk9 padN;let q:=A 2 p pCZ;let r:=A 4 pQA q;let s:=A 8 o r;let t:=A 18 s palr;let u:=A 2 puc puc;let v:=A 2 pur pur;let w:=C 4 u v;let x:=A 8 w palu;let y:=A 3 pC0 pakm;let z:=C 1 palw pcZ;let q18:=A 1 pus z;let q19:=A 2 palv q18;let q20:=A 3 y q19;let q21:=A 9 palp q20;let q22:=A 18 x q21;A 34 t q22
abbrev pC1:=B 0 pb4 paV
abbrev pkI:=A 1 pC1 phJ
abbrev poE:=Y 6 0 2 pb4 (U pot)
abbrev poF:=D 0 pbj pbj
abbrev palx:=B 0 pBj poF
abbrev pRu:=A 1 poE palx
abbrev poG:=A 3 pC0 pRu
abbrev paly:=D 0 pB7 pw7
abbrev palz:=let i:=A 1 pQQ pkI;let j:=A 2 pue i;let k:=B 0 pB7 poo;let l:=A 0 pBB k;let m:=C 0 paly l;let n:=A 1 m pQL;let o:=A 1 poG n;A 7 j o
abbrev pC2:=A 1 pjW phz
abbrev put:=A 2 pC2 pCG
abbrev palA:=let i:=C 1 p8 peW;C 0 i pQS
abbrev pC3:=B 1 palA pnW
abbrev pRv:=A 0 pq pq
abbrev pRw:=A 0 pJ pJ
abbrev poH:=C 1 pRw pcZ
abbrev palB:=A 0 pfn pfn
abbrev palC:=A 0 ptq palB
abbrev palD:=A 1 palC pQL
abbrev palE:=A 1 pBC pfp
abbrev pRx:=A 0 p1 pJ
abbrev puu:=C 1 pRx pcM
abbrev palF:=A 0 pD pD
abbrev puv:=A 0 ptB phi
abbrev poI:=C 1 palF puv
abbrev palG:=A 1 puu poI
abbrev poJ:=B 1 peX pfB
abbrev puw:=A 2 pCC poJ
abbrev pC4:=A 0 p6 pcH
abbrev palH:=let i:=A 0 pB pB;D 0 i pC4
abbrev palI:=A 0 pD pQ
abbrev pux:=C 1 palI pdF
abbrev palJ:=B 1 palH pux
abbrev palK:=A 0 pCp pCp
abbrev palL:=A 1 pkx pkx
abbrev palM:=A 0 pnP pb1
abbrev pRy:=C 1 palM pun
abbrev pRz:=A 1 pCB pRy
abbrev paJf:=let i:=D 0 pRv phI;let j:=B 1 i poH;let k:=A 1 pC3 j;let l:=C 3 put k;let m:=A 3 palE palG;let n:=A 6 palD m;let o:=A 8 l n;let p:=A 2 pQE puw;let q:=A 1 pur palJ;let r:=C 3 p q;let s:=A 0 pdW palK;let t:=A 2 s palL;let u:=A 2 pRn pRz;let v:=A 4 t u;let w:=A 7 r v;A 14 o w
abbrev pRA:=A 1 pxk pti
abbrev palN:=A 2 pkB pRA
abbrev pRB:=B 0 pb4 pb4
abbrev palO:=B 2 poC poC
abbrev pfJ:=A 2 pCw puf
abbrev pC5:=A 2 pakh pfJ
abbrev pRC:=A 1 pe3 piq
abbrev pRD:=A 1 pRC pfo
abbrev pC6:=G 2 paV pui
abbrev pC7:=let i:=B 0 peV ppy;A 1 pC6 i
abbrev palP:=let i:=A 4 pRB palO;let j:=A 4 palN i;let k:=A 4 j pC5;let l:=A 3 pRD pC7;let m:=A 6 pQW l;A 12 k m
abbrev pRE:=A 1 pfp pfp
abbrev palQ:=A 0 pcb pP
abbrev palR:=C 1 palQ pdZ
abbrev puy:=A 1 palR pux
abbrev palS:=A 3 pRE puy
abbrev pRF:=let i:=A 5 pako palS;A 10 pCH i
abbrev palT:=C 0 plx pbm
abbrev pRG:=A 1 palT paeb
abbrev pRH:=C 1 plZ ptf
abbrev pC8:=A 1 pjf pgQ
abbrev palU:=A 2 pRH pC8
abbrev palV:=D 1 pcU pYn
abbrev palW:=B 1 palV pfp
abbrev palX:=A 2 pow pQ2
abbrev palY:=A 1 pmp pnM
abbrev pRI:=A 1 pt2 plA
abbrev puz:=L 0 pbQ pbQ
abbrev pd5:=G 0 pb4 puz
abbrev palZ:=D 1 pco pco
abbrev pal0:=B 1 palZ peq
abbrev pRJ:=A 3 pd5 pal0
abbrev pal1:=let i:=D 1 p3 pbg;B 1 i pMX
abbrev pal2:=O 0 pb6 pdk
abbrev pal3:=let i:=L 0 pdt pa3;G 0 i pal2
abbrev pal4:=C 0 pjH p6j
abbrev pal5:=let i:=D 0 pdG pjF;let j:=B 0 i pal4;A 0 pal3 j
abbrev pal6:=A 3 pQu pRu
abbrev pC9:=A 1 poH poH
abbrev paJg:=let i:=A 2 palW palW;let j:=C 4 pQM i;let k:=A 2 pRH palX;let l:=A 1 pOx pfs;let m:=A 2 l palY;let n:=A 4 k m;let o:=A 8 j n;let p:=A 3 pRI pRJ;let q:=A 0 pal1 pal5;let r:=C 3 p q;let s:=A 0 ps4 pNY;let t:=A 2 s pC9;let u:=A 3 pal6 t;let v:=A 9 r u;A 17 o v
abbrev poK:=A 0 pM0 pl5
abbrev pal7:=let i:=A 0 pft pft;let j:=A 1 pe3 pe3;A 2 i j
abbrev pal8:=let i:=A 1 poK poK;let j:=A 2 i pal7;let k:=C 1 pk9 pA2;let l:=A 2 k palk;A 4 j l
abbrev pRK:=A 1 pRA pfo
abbrev pRL:=D 0 pbm pbm
abbrev pal9:=A 1 pRL paeW
abbrev pama:=let i:=L 0 p0 paz;G 0 pahL i
abbrev pamb:=let i:=B 0 pxM px0;let j:=A 0 pHW i;let k:=C 0 pama j;A 1 pal9 k
abbrev pamc:=let i:=A 1 ptj ptj;A 2 palB i
abbrev pRM:=A 2 piI pBf
abbrev puA:=A 1 phJ phJ
abbrev pRN:=A 2 phO puA
abbrev pRO:=A 1 pBm pbt
abbrev pkJ:=C 1 pjg paQ
abbrev pRP:=A 2 pNN pkJ
abbrev poL:=G 0 pfy pfy
abbrev pDa:=D 0 peL pbj
abbrev pDb:=B 0 pDa pqN
abbrev pRQ:=A 1 pC6 pDb
abbrev pDc:=C 1 pqJ pdT
abbrev pDd:=C 1 pH1 peJ
abbrev pamd:=A 1 pDd poI
abbrev pame:=let i:=A 1 pakg poK;let j:=A 3 i pRQ;let k:=C 0 pvF phn;let l:=A 0 pDc k;let m:=A 2 l pamd;A 3 j m
abbrev paJh:=let i:=A 2 pQ0 pQ0;let j:=A 2 pRO pRP;let k:=A 5 i j;let l:=A 1 peY pz9;let m:=A 2 poL ph1;let n:=A 2 l m;let o:=A 1 pnW pnW;let p:=A 1 ps4 ps4;let q:=A 2 o p;let r:=A 4 n q;let s:=A 8 k r;let t:=A 9 pame pame;A 18 s t
abbrev paJi:=let i:=A 2 pQE pRG;let j:=A 1 pC2 pQQ;let k:=A 3 i j;let l:=A 4 palU palU;let m:=A 8 k l;let n:=A 4 pQZ pQZ;let o:=A 8 pakw n;let p:=A 16 m o;let q:=A 33 p paJg;let r:=A 8 pal8 pal8;let s:=A 2 pul pul;let t:=A 4 pRK s;let u:=A 2 t pamb;let v:=A 2 pamc pRM;let w:=A 4 v pRN;let x:=A 8 u w;let y:=A 17 r x;let z:=A 35 y paJh;A 68 q z
abbrev pDe:=A 3 pRG poD
abbrev pRR:=B 0 pfy pfy
abbrev pDf:=A 1 pRR pjf
abbrev pamf:=let i:=A 1 pall pDf;A 2 pDe i
abbrev pDg:=A 1 pbu pbu
abbrev pamg:=A 2 pDg pRM
abbrev puB:=A 1 pcV pcV
abbrev poM:=A 2 pp2 pnY
abbrev puC:=A 2 puB poM
abbrev pamh:=A 4 pamg puC
abbrev pami:=A 8 pamf pamh
abbrev pamj:=let i:=A 1 pRL phz;A 2 i pfJ
abbrev pamk:=C 6 pamj pCR
abbrev pRS:=L 2 pj pQy
abbrev paml:=B 2 pCv pRS
abbrev pamm:=B 0 pn3 pOi
abbrev pamn:=let i:=A 1 paml pamm;A 3 puB i
abbrev pamo:=A 3 pBt pRs
abbrev pamp:=let i:=A 5 pamn pamo;A 10 pamk i
abbrev pamq:=A 2 pCu pCu
abbrev pamr:=A 2 puf puf
abbrev pams:=A 4 pamq pamr
abbrev pamt:=A 2 pRl pak2
abbrev pamu:=let i:=A 3 pams pamt;A 10 i pakp
abbrev pamv:=A 1 pjg pke
abbrev pRT:=A 1 pamv pdz
abbrev pamw:=A 2 pRA pRC
abbrev pamx:=A 2 poJ poJ
abbrev pamy:=A 2 pug pug
abbrev pRU:=C 1 pbw p1
abbrev pRV:=B 2 pRU pRU
abbrev pRW:=A 1 pms pb2
abbrev pamz:=C 1 ppJ pon
abbrev pamA:=A 0 pT pT
abbrev pfK:=C 1 pamA pfE
abbrev pamB:=let i:=A 1 pamz pfK;A 2 pRW i
abbrev pamC:=let i:=O 0 pbd pbO;let j:=B 0 i pw1;A 4 j palO
abbrev pDh:=A 1 pb2 pb2
abbrev pRX:=A 1 pfK pfK
abbrev pamD:=let i:=A 1 pqj pcb;let j:=A 1 i pj7;let k:=A 3 pcV j;let l:=A 4 k pamC;let m:=A 2 pDh pRX;A 4 l m
abbrev paJj:=let i:=A 4 pRT pamr;let j:=A 1 pOn pfs;let k:=A 3 j puy;let l:=A 6 i k;let m:=A 4 pamw pamx;let n:=A 2 pCx pakO;let o:=A 4 m n;let p:=A 12 l o;let q:=B 0 pIg pq5;let r:=A 4 q pRV;let s:=A 4 pamy r;let t:=A 4 s pamB;let u:=A 12 t pamD;A 24 p u
abbrev pDi:=D 0 pbl pbl
abbrev pamE:=A 2 pDi pakI
abbrev pamF:=let i:=D 0 pdg pji;let j:=C 1 i pjV;A 1 pB4 j
abbrev pamG:=A 2 phO pal7
abbrev puD:=A 2 pod plb
abbrev puE:=A 2 pxo pul
abbrev pamH:=A 2 pRi puE
abbrev pamI:=let i:=A 1 pZh pti;A 0 i puk
abbrev puF:=B 1 paki pd4
abbrev pamJ:=A 0 pqk p14
abbrev pamK:=C 0 pB2 pamJ
abbrev pamL:=A 1 pal9 pamK
abbrev pRY:=C 1 pbm pfA
abbrev pamM:=B 1 pRY pbt
abbrev pRZ:=D 0 pcU pcU
abbrev pamN:=A 1 pRZ pdW
abbrev pR0:=D 1 pcQ pfz
abbrev pamO:=B 2 pR0 pBg
abbrev pfL:=D 0 pb3 pdX
abbrev puG:=C 1 pRr pcM
abbrev pR1:=let i:=D 1 pQq pfL;B 1 i puG
abbrev pR2:=A 2 pamO pR1
abbrev puH:=G 2 pfy pot
abbrev poN:=B 0 peY px5
abbrev pDj:=A 1 puH poN
abbrev pamP:=A 3 pQH pDj
abbrev pamQ:=C 0 pJ pdX
abbrev pDk:=C 1 pamQ pjh
abbrev pDl:=C 1 pQh pku
abbrev poO:=A 1 pDk pDl
abbrev pamR:=let i:=C 0 pqJ pe8;let j:=A 0 pka i;A 2 j poO
abbrev pamS:=let i:=A 2 pamN puw;let j:=C 6 i pR2;let k:=A 3 pamP pamR;A 9 j k
abbrev paJk:=let i:=A 2 pamE pamF;let j:=A 1 poz pakl;let k:=A 3 i j;let l:=A 4 pamG pamG;let m:=A 8 k l;let n:=A 2 pRh puD;let o:=A 4 n pamH;let p:=A 2 puF puF;let q:=A 4 pamI p;let r:=A 2 q pamL;let s:=A 9 o r;let t:=A 17 m s;let u:=D 1 pcC pfk;let v:=B 1 u pfu;let w:=A 2 pamM v;let x:=C 4 pQF w;let y:=A 9 x pQP;let z:=A 18 y pamS;A 35 t z
abbrev pamT:=A 1 phB phB
abbrev pR3:=A 2 puB pamT
abbrev pamU:=A 2 pfF pCO
abbrev pamV:=let i:=A 2 pt6 pt6;let j:=A 4 pC0 i;A 2 j palD
abbrev pDm:=A 2 pfF pfF
abbrev pamW:=C 1 pRx pd0
abbrev puI:=C 1 pQj peJ
abbrev pamX:=A 1 pamW puI
abbrev paJl:=let i:=A 4 pR3 pR3;let j:=A 4 pamU pamU;let k:=A 8 i j;let l:=A 9 pamV pamV;let m:=A 18 k l;let n:=A 2 pQ8 palY;let o:=A 5 pDm n;let p:=A 8 o palu;let q:=A 3 pBu pamX;let r:=A 5 pQx q;let s:=A 3 pRT pd3;let t:=A 0 phA pafR;let u:=A 2 t poO;let v:=A 3 s u;let w:=A 9 r v;let x:=A 19 p w;A 36 m x
abbrev pDn:=A 2 pQC pfG
abbrev pR4:=A 2 pCV puE
abbrev pamY:=A 4 pDn pR4
abbrev pR5:=L 0 pZ paK
abbrev pamZ:=D 0 peb pl6
abbrev pam0:=C 0 pacE paen
abbrev pam1:=let i:=H 0 pR5 pamZ;let j:=D 0 par pg0;let k:=B 0 j pam0;B 0 i k
abbrev poP:=D 0 pel pb0
abbrev pam2:=let i:=B 0 poP ppy;A 1 pakJ i
abbrev pR6:=A 1 pux pux
abbrev pam3:=let i:=C 0 pft php;let j:=A 0 pOx i;A 2 j pR6
abbrev pam4:=let i:=A 0 pHC pH;A 3 peh i
abbrev pam5:=D 1 pcU pkh
abbrev pam6:=B 1 pam5 pnM
abbrev pR7:=D 0 pec pec
abbrev poQ:=C 0 pQ pcH
abbrev pDo:=let i:=A 0 pda pP;C 1 i pku
abbrev pam7:=A 1 phC ple
abbrev pam8:=A 1 pam7 pQz
abbrev pam9:=let i:=A 0 pmp pacY;A 2 i pR6
abbrev paJm:=let i:=D 1 p3 pi0;let j:=B 1 i padB;let k:=A 0 j pam1;let l:=C 3 pue k;let m:=A 3 pRD pam2;let n:=A 3 m pam3;let o:=A 9 l n;let p:=E 0 pam4 pdA;let q:=B 0 p pt3;let r:=A 3 pCM q;let s:=A 3 pCV r;let t:=D 0 pR7 poQ;let u:=B 1 t pDo;let v:=A 1 pam6 u;let w:=C 3 s v;let x:=A 3 pam8 pC7;let y:=A 3 x pam9;let z:=A 9 w y;A 17 o z
abbrev pR8:=A 1 pcV pgO
abbrev pana:=A 3 pR8 pkC
abbrev panb:=A 4 pQu pamC
abbrev panc:=A 0 pCI pM8
abbrev pand:=A 0 pgf pft
abbrev pR9:=A 0 panc pand
abbrev pSa:=C 0 pB2 pGl
abbrev pDp:=A 1 pC pC
abbrev puJ:=let i:=B 0 pje pje;let j:=B 2 palZ pDp;A 4 i j
abbrev pane:=let i:=A 2 puq puq;A 4 i puJ
abbrev pSb:=A 0 pfo pand
abbrev panf:=Y 5 0 2 ptM (U pog)
abbrev pang:=D 0 peQ phl
abbrev panh:=B 0 pkg pang
abbrev pani:=A 1 panf panh
abbrev panj:=A 3 phO pani
abbrev pank:=A 1 pdC pdC
abbrev panl:=let i:=A 1 pank phz;A 3 i pkC
abbrev panm:=A 1 puI puI
abbrev pSc:=A 3 pRK pkr
abbrev pann:=A 0 peS pagz
abbrev pano:=let i:=C 0 paZ pcW;C 0 i pann
abbrev panp:=A 2 palv pRz
abbrev panq:=A 3 poG panp
abbrev panr:=let i:=C 1 ptj piO;let j:=A 1 i pnM;A 3 j puy
abbrev paJn:=let i:=A 0 pBr pafJ;let j:=A 2 i panm;let k:=A 3 panl j;let l:=E 0 pafI p96;let m:=A 0 pOv l;let n:=A 0 pz pif;let o:=C 1 n pun;let p:=A 2 pano o;let q:=A 2 m p;let r:=A 3 pSc q;let s:=A 9 k r;let t:=A 6 pakA panr;let u:=A 8 panq t;A 17 s u
abbrev paJo:=let i:=A 4 puC pCT;let j:=A 8 pamY i;let k:=A 4 palf pamH;let l:=A 2 pamT poM;let m:=A 4 l pQ7;let n:=A 8 k m;let o:=A 16 j n;let p:=A 34 o paJm;let q:=A 5 pana pana;let r:=A 1 pR9 pSa;let s:=A 2 panb r;let t:=A 9 q s;let u:=A 2 pSb pQ3;let v:=A 3 pane u;let w:=A 5 pamn panj;let x:=A 10 v w;let y:=A 21 t x;let z:=A 35 y paJn;A 75 p z
abbrev paJp:=let i:=A 68 paJd paJe;let j:=A 14 palz palz;let k:=A 29 j paJf;let l:=A 23 palP palP;let m:=A 19 pRF pRF;let n:=A 38 l m;let o:=A 84 k n;let p:=A 141 i o;let q:=A 278 paJc p;let r:=A 15 pami pami;let s:=A 19 pamp pamp;let t:=A 38 r s;let u:=A 21 pamu pamu;let v:=A 49 u paJj;let w:=A 91 t v;let x:=A 159 paJi w;let y:=A 70 paJk paJl;let z:=A 141 y paJo;let q18:=A 278 x z;A 569 q q18
abbrev pans:=A 2 pQC poz
abbrev pant:=A 4 pCJ pamx
abbrev panu:=let i:=A 4 put put;let j:=A 2 pant paku;A 9 i j
abbrev panv:=let i:=D 1 pcC pe3;B 1 i pfs
abbrev pSd:=let i:=D 1 pci ps6;B 1 i phA
abbrev pDq:=C 1 pG5 ptA
abbrev pDr:=Z 3 1 0 (U (V (U phH))) (V pCU)
abbrev puK:=let i:=A 0 pbk pbk;C 1 i pDr
abbrev panw:=A 1 puG puK
abbrev panx:=let i:=A 4 pans pans;let j:=A 4 pDm pDm;let k:=A 8 i j;let l:=A 17 k panu;let m:=A 1 pjW pkq;let n:=A 2 pRI m;let o:=A 2 panv pSd;let p:=C 4 n o;let q:=A 1 psX pDq;let r:=A 2 pRO q;let s:=A 5 pQA r;let t:=A 9 p s;let u:=A 2 pakK panw;let v:=A 3 pamP u;let w:=A 9 pak9 v;let x:=A 18 t w;A 35 l x
abbrev pDs:=B 0 pby pby
abbrev pkK:=A 2 pDs poJ
abbrev puL:=A 2 pov pkK
abbrev pany:=A 4 puL puL
abbrev poR:=E 0 pga pbI
abbrev panz:=let i:=W 0 poR pbm;let j:=A 1 i phB;A 2 j pkA
abbrev pSe:=C 1 piM paR
abbrev poS:=W 0 pjk pK
abbrev panA:=D 1 pCf poS
abbrev panB:=B 1 panA pamz
abbrev pSf:=C 1 pvH peJ
abbrev panC:=let i:=A 0 pfq pbk;C 1 i puv
abbrev panD:=A 2 pSf panC
abbrev pDt:=let i:=D 1 pkE pd4;B 1 i pDo
abbrev panE:=A 2 pamO pDt
abbrev panF:=C 1 pAz pjE
abbrev panG:=let i:=A 1 panF pDc;A 4 i panD
abbrev panH:=let i:=A 4 puC puC;let j:=A 8 pany i;let k:=A 16 panu j;let l:=D 1 pcT pe3;let m:=B 2 l pSe;let n:=A 2 m panB;let o:=C 6 panz n;let p:=A 4 palE panD;let q:=A 7 pQ7 p;let r:=A 11 o q;let s:=C 6 pou panE;let t:=A 7 pCT panG;let u:=A 11 s t;let v:=A 21 r u;A 42 k v
abbrev panI:=A 1 pG1 pPd
abbrev panJ:=A 1 pov panI
abbrev panK:=D 1 pbl ptw
abbrev panL:=B 1 pxC pep
abbrev panM:=let i:=D 0 pCv pxR;B 1 i pDo
abbrev panN:=E 0 pfS pgD
abbrev pDu:=C 1 panN pku
abbrev pSg:=A 1 pDu pkF
abbrev paJq:=let i:=A 3 pd5 panL;let j:=A 3 pQt i;let k:=B 1 pam5 pmp;let l:=A 1 k panM;let m:=C 3 j l;let n:=G 0 pxL pdB;let o:=G 0 ptE ptE;let p:=F 0 n o;let q:=C 0 pOS p;let r:=A 1 pR9 q;let s:=C 1 ple pcJ;let t:=A 1 s palt;let u:=A 3 t pSg;let v:=A 6 r u;A 8 m v
abbrev panO:=D 1 pG0 ptw
abbrev pDv:=A 2 piI pnY
abbrev panP:=let i:=C 1 pq4 psV;A 2 i pDv
abbrev panQ:=A 1 pDq pDq
abbrev panR:=B 1 poC pfB
abbrev pSh:=A 3 por panR
abbrev panS:=let i:=D 0 pjN pe7;B 0 i pal4
abbrev panT:=let i:=L 0 pau pb6;let j:=G 0 i pal2;A 0 j panS
abbrev panU:=let i:=A 3 puc pSh;let j:=A 0 pal1 panT;C 3 i j
abbrev panV:=let i:=E 0 plo pPk;let j:=C 0 ptB pCU;C 1 i j
abbrev panW:=A 0 pif pT
abbrev pSi:=C 1 panW palb
abbrev paJr:=let i:=B 1 panO pBn;let j:=C 1 pbm pdC;let k:=B 1 j pDq;let l:=A 2 i k;let m:=C 4 panJ l;let n:=A 2 panQ panQ;let o:=A 4 panP n;let p:=A 8 m o;let q:=A 0 pqt pjK;let r:=A 0 pxZ q;let s:=C 0 pB2 p2E;let t:=A 1 r s;let u:=A 1 pe3 pax;let v:=A 1 u psZ;let w:=A 1 panV pSi;let x:=A 3 v w;let y:=A 6 t x;let z:=A 8 panU y;A 16 p z
abbrev pSj:=A 1 pc7 pc7
abbrev panX:=A 2 pCs pSj
abbrev panY:=B 2 palV pBC
abbrev puM:=Z 7 0 0 (U px) px
abbrev panZ:=G 0 pfy puM
abbrev pDw:=D 0 pbI pbI
abbrev pan0:=D 2 pDw pt4
abbrev pSk:=C 2 pRx pPS
abbrev pan1:=B 3 pan0 pSk
abbrev pan2:=C 1 palQ pgX
abbrev paJs:=let i:=A 3 panX panX;let j:=A 3 panY panY;let k:=C 6 i j;let l:=A 1 puq pcB;let m:=A 3 pamy l;let n:=A 2 pkJ pkJ;let o:=C 1 pfz pvL;let p:=A 1 o phA;let q:=A 3 n p;let r:=A 7 m q;let s:=A 14 k r;let t:=A 2 poq pq1;let u:=A 4 panZ pRV;let v:=A 4 t u;let w:=D 0 pbm pOU;let x:=B 1 w peK;let y:=A 5 x pan1;let z:=C 6 v y;let q18:=A 2 pOn pNf;let q19:=A 2 pan2 panV;let q20:=A 4 q18 q19;let q21:=A 8 poG q20;let q22:=A 14 z q21;A 27 s q22
abbrev pan3:=A 2 puj puj
abbrev pSl:=B 1 panK pb2
abbrev pSm:=A 0 pag pag
abbrev pan4:=D 0 pbI px
abbrev puN:=D 0 pbJ pav
abbrev pan5:=B 0 peY puN
abbrev pan6:=let i:=B 2 pan4 pui;let j:=A 1 i pan5;A 3 pRT j
abbrev pSn:=A 1 poB poB
abbrev pan7:=let i:=A 0 psX pNT;let j:=A 2 i pSn;A 3 pan6 j
abbrev paJt:=let i:=A 2 pSl pSl;let j:=C 4 pan3 i;let k:=A 8 j paks;let l:=D 0 pcC pN5;let m:=B 1 l pnO;let n:=D 2 pSm pDp;let o:=A 1 ptQ ptQ;let p:=C 2 pCY o;let q:=B 3 n p;let r:=A 5 m q;let s:=C 6 pQ4 r;let t:=A 9 s pan7;A 18 k t
abbrev pan8:=B 0 pme pme
abbrev pSo:=B 1 pop pfL
abbrev pSp:=A 2 pan8 pSo
abbrev pan9:=A 2 pQX pSp
abbrev pSq:=A 3 pQH pd3
abbrev paoa:=A 0 pnW pOc
abbrev paob:=A 2 paoa pC9
abbrev pSr:=A 3 pSq paob
abbrev paoc:=D 2 pSm pQI
abbrev paod:=S 0 pqU pPr
abbrev paoe:=D 0 pbl psE
abbrev paof:=D 2 pRv pkt
abbrev paog:=B 1 pyc plS
abbrev pSs:=let i:=A 1 ptQ paog;let j:=C 2 panN i;B 3 paof j
abbrev paoh:=let i:=B 1 paoe pnM;A 5 i pSs
abbrev paoi:=A 3 pCJ pRQ
abbrev paJu:=let i:=B 1 pQN pb2;let j:=C 2 pak3 paod;let k:=B 3 paoc j;let l:=A 5 i k;let m:=C 6 pt7 l;let n:=A 3 panl pam3;let o:=A 9 m n;let p:=A 0 puo pae8;let q:=A 2 p pfG;let r:=C 6 q paoh;let s:=A 3 paoi pam9;let t:=A 9 r s;A 18 o t
abbrev paoj:=let i:=D 1 pfX pcn;B 1 i paeI
abbrev paok:=let i:=L 0 pI pbf;let j:=O 0 pac paa;G 0 i j
abbrev paol:=let i:=D 0 pcl pcD;let j:=E 0 pm5 p8f;B 0 i j
abbrev paom:=let i:=B 0 paok paol;let j:=A 0 paoj i;let k:=C 3 puL j;let l:=A 2 pR9 pRM;let m:=A 1 pfs pfs;let n:=A 1 poI poI;let o:=A 2 m n;let p:=A 4 l o;A 7 k p
abbrev pSt:=C 2 plD palo
abbrev paon:=B 3 paof pSt
abbrev pSu:=let i:=D 0 pgV pOp;let j:=B 1 i plR;let k:=A 5 j paon;C 6 puL k
abbrev paoo:=A 12 pSu pamD
abbrev paJv:=let i:=B 1 panK pms;let j:=A 2 i pamM;let k:=C 4 panJ j;let l:=A 1 pBn psZ;let m:=A 2 pOF pBg;let n:=A 2 l m;let o:=A 4 pDm n;let p:=A 8 k o;let q:=A 16 p paJq;let r:=A 31 q paJr;let s:=A 34 paJs paJt;let t:=A 87 r s;let u:=C 6 pan9 pR2;let v:=A 9 u pSr;let w:=A 18 pRF v;let x:=A 36 w paJu;let y:=A 14 paom paom;let z:=A 22 paoo paoo;let q18:=A 44 y z;let q19:=A 72 x q18;A 145 t q19
abbrev paop:=A 1 pxH pn2
abbrev puO:=D 0 pdN pb0
abbrev pDx:=B 1 peY puO
abbrev pSv:=A 2 por pDx
abbrev paoq:=A 2 pakE pSv
abbrev paor:=A 1 pt2 poK
abbrev paJw:=let i:=A 1 pxb phB;let j:=A 1 i paop;let k:=A 3 pan3 j;let l:=A 4 paoq paoq;let m:=A 8 k l;let n:=A 4 pR4 pR4;let o:=A 4 pRN pRN;let p:=A 8 n o;let q:=A 16 m p;let r:=A 2 paor pC2;let s:=A 2 pur pam6;let t:=C 4 r s;let u:=A 2 pR8 pR8;let v:=A 1 pDc pDc;let w:=A 2 pRE v;let x:=A 4 u w;let y:=A 8 t x;let z:=A 9 panU pSr;let q18:=A 17 y z;A 33 q q18
abbrev pDy:=D 0 prP peQ
abbrev pSw:=G 0 pdY pdY
abbrev pSx:=F 0 pSw ppd
abbrev paos:=C 0 ptI pSx
abbrev paJx:=let i:=A 1 pDy pnQ;let j:=A 2 i pfH;let k:=A 2 pDg pamc;let l:=A 4 j k;let m:=A 1 peY pnQ;let n:=A 2 m pald;let o:=A 4 n pQG;let p:=A 8 l o;let q:=A 0 phz padE;let r:=A 1 q paos;let s:=A 2 pant r;let t:=A 8 s pamh;A 17 p t
abbrev paot:=A 3 poG pamR
abbrev pDz:=D 0 ply pt1
abbrev paou:=A 1 pDz pgO
abbrev paov:=A 2 paou pkK
abbrev paow:=let i:=A 1 prt pzt;Z 7 0 2 pE (U i)
abbrev paox:=B 2 paV paow
abbrev paoy:=B 0 pn3 ptr
abbrev pSy:=A 1 paox paoy
abbrev pSz:=D 0 pgV pgV
abbrev paoz:=A 2 pCD palL
abbrev paoA:=let i:=A 0 pvF pfn;A 0 pcV i
abbrev paJy:=let i:=A 3 paov pamj;let j:=A 3 pamI pSy;let k:=A 0 pCW pCW;let l:=A 1 k pamK;let m:=A 1 j l;let n:=A 7 i m;let o:=A 1 pSz poK;let p:=A 2 o pfJ;let q:=A 3 p pRc;let r:=A 2 paoA puA;let s:=A 3 paoz r;let t:=A 6 q s;A 12 n t
abbrev paoB:=A 0 pc3 pgU
abbrev paoC:=D 0 paoB paoB
abbrev paoD:=D 1 pdr pdr
abbrev phR:=D 0 pbi pK
abbrev pSA:=A 0 pU pU
abbrev paoE:=let i:=D 0 pSA pC4;B 1 i pCB
abbrev paoF:=let i:=D 1 pbm pfz;let j:=B 1 i pnO;A 1 j paoE
abbrev pSB:=A 2 palC poM
abbrev poT:=A 2 pxo puF
abbrev paoG:=let i:=O 0 ps paE;let j:=E 0 pI2 pmX;let k:=H 0 i j;let l:=D 0 pcm pff;let m:=C 0 ptG pagb;let n:=B 0 l m;A 0 k n
abbrev paJz:=let i:=A 0 paoC paky;let j:=B 0 pxK p2m;let k:=B 1 paoD phR;let l:=A 3 j k;let m:=A 3 i l;let n:=C 3 m paoF;let o:=A 2 pRp pC9;let p:=A 4 pSB o;let q:=A 7 n p;let r:=A 1 pDz pcV;let s:=A 2 r poT;let t:=D 1 plh pdH;let u:=C 1 pcj pJX;let v:=B 1 t u;let w:=A 0 v paoG;let x:=C 3 s w;let y:=A 2 pBt pC9;let z:=A 4 paoz y;let q18:=A 7 x z;A 13 q q18
abbrev pDA:=D 1 pvZ pz
abbrev pSC:=let i:=B 2 pDA pDA;A 4 pYP i
abbrev paoH:=let i:=A 4 pamw pSC;A 3 i pamt
abbrev paoI:=A 11 paoH paoH
abbrev paoJ:=C 1 pdC pgT
abbrev paoK:=E 0 peE pzo
abbrev paoL:=C 1 paoK pDr
abbrev paoM:=A 2 puu paoL
abbrev paJA:=let i:=A 26 paJy paJz;let j:=A 22 paoI paoI;let k:=A 1 paoJ pbt;let l:=A 2 puu puu;let m:=A 4 k l;let n:=A 7 pakX m;let o:=A 4 pRO paoM;let p:=A 7 pamg o;let q:=A 11 n p;let r:=A 5 pQx palS;let s:=A 10 pCS r;let t:=A 21 q s;let u:=A 43 j t;A 87 i u
abbrev pDB:=A 1 pkz pQz
abbrev puP:=B 1 pDa pDa
abbrev paoN:=A 2 pRp pBt
abbrev pDC:=A 0 px px
abbrev paoO:=D 1 pDC paS
abbrev pSD:=B 1 paoO pux
abbrev pSE:=B 2 pby pot
abbrev pkL:=B 0 pnX poF
abbrev pkM:=A 1 pSE pkL
abbrev paoP:=let i:=A 2 pDB pDB;let j:=A 2 pC3 pC3;let k:=C 4 i j;let l:=A 2 pfC puP;let m:=A 2 pRH l;let n:=A 4 m paoN;let o:=A 8 k n;let p:=D 1 plx pj2;let q:=B 2 p pBs;let r:=A 2 q pSD;let s:=C 6 palm r;let t:=A 3 pC0 pkM;let u:=A 3 t paob;let v:=A 9 s u;A 18 o v
abbrev paoQ:=let i:=A 4 pR3 paoN;let j:=A 8 pQP i;let k:=A 5 panj pamo;let l:=A 9 k panq;A 19 j l
abbrev pSF:=A 1 pb3 pb3
abbrev paoR:=A 2 pCt pSj
abbrev paoS:=A 4 paoR puJ
abbrev paoT:=A 1 pkF pkF
abbrev paoU:=let i:=A 0 pdo pg1;let j:=C 0 pO6 i;let k:=B 1 j peK;let l:=D 2 pSA pSF;let m:=B 3 l pSk;let n:=A 5 k m;let o:=C 6 pDn n;let p:=A 2 pRE paoT;let q:=A 4 paoS p;A 12 o q
abbrev paoV:=D 0 pRv ptU
abbrev paoW:=B 1 paoV poB
abbrev pDD:=C 1 pCA ptO
abbrev pSG:=A 2 pakq pkA
abbrev pkN:=D 0 pfq pT
abbrev pkO:=let i:=D 0 pD pD;B 0 pkN i
abbrev pSH:=A 1 pkO pkO
abbrev paJB:=let i:=A 1 pSd paoW;let j:=C 3 pQ4 i;let k:=A 1 pDD pDD;let l:=A 2 pDh k;let m:=A 4 pSB l;let n:=A 7 j m;let o:=C 3 pSG paoF;let p:=A 2 pDg pSH;let q:=A 1 paln pcP;let r:=C 0 palF pKF;let s:=A 0 puK r;let t:=A 1 q s;let u:=A 2 p t;let v:=A 6 o u;A 12 n v
abbrev paoX:=A 2 pt9 pkD
abbrev pSI:=A 0 pdr pQ
abbrev pSJ:=C 1 pSI pct
abbrev paoY:=A 1 pSJ pDl
abbrev pSK:=let i:=C 1 pCX pjh;A 1 i pakN
abbrev paoZ:=let i:=A 3 pfF pkM;let j:=A 3 pRP pSK;let k:=A 5 i j;A 9 k pSr
abbrev paJC:=let i:=A 22 paoU paoU;let j:=A 25 i paJB;let k:=A 11 pCS pCS;let l:=A 1 pkJ peK;let m:=A 2 pre pDu;let n:=A 4 l m;let o:=A 7 paoX n;let p:=A 3 puB pSy;let q:=A 3 pRn paoY;let r:=A 5 p q;let s:=A 10 o r;let t:=A 21 k s;let u:=A 19 paoZ paoZ;let v:=A 38 t u;A 81 j v
abbrev paJD:=let i:=A 5 panP pafs;let j:=A 2 pCO pCO;let k:=A 2 pRW pRW;let l:=A 4 j k;let m:=A 8 i l;let n:=A 9 paot paot;let o:=A 18 m n;let p:=A 35 paJx o;let q:=A 68 paJw p;let r:=A 138 q paJA;let s:=A 34 paoP paoP;let t:=A 36 paoQ paoQ;let u:=A 72 s t;let v:=A 150 u paJC;A 290 r v
lemma paJE:Aug 59 77 133 2263 0 0 0:=let i:=A 68 panx panx;let j:=A 75 panH panH;let k:=A 150 i j;let l:=A 294 k paJv;let m:=A 560 l paJD;D 1140 paJp m
abbrev pao0:=B 1 pkN pkN
abbrev pSL:=A 2 pxo pao0
abbrev pDE:=A 0 pv7 pft
abbrev pao1:=A 1 poq pDE
abbrev pDF:=A 2 pao1 puw
abbrev phS:=L 0 pec pB
abbrev pao2:=let i:=B 0 phS phS;let j:=A 3 i pakP;A 3 pC2 j
abbrev pao3:=let i:=B 0 ptE pew;A 1 i pkO
abbrev pSM:=let i:=A 1 pFU ptq;let j:=A 1 i pao3;let k:=A 2 pao2 j;A 7 pany k
abbrev pao4:=C 6 pSG pQU
abbrev pao5:=C 6 paov pCR
abbrev pao6:=let i:=D 1 pdb pdH;B 2 i pM6
abbrev pSN:=let i:=A 0 pao6 paoG;let j:=C 3 pakQ i;A 8 pao5 j
abbrev pao7:=L 0 pW pr
abbrev pDG:=B 0 pkE pkE
abbrev pSO:=B 0 poA pkn
abbrev pDH:=let i:=A 4 pRD puJ;let j:=O 0 p0 pd7;let k:=G 0 pao7 j;let l:=A 0 pDG pSO;let m:=C 0 k l;let n:=A 1 pSb m;let o:=A 2 i n;A 9 pamY o
abbrev pao8:=G 0 phS ptM
abbrev pDI:=A 2 pao8 plb
abbrev pSP:=A 2 pQt pDI
abbrev pao9:=A 4 pSP pou
abbrev pSQ:=A 2 poy puP
abbrev pSR:=B 0 pRb pxM
abbrev pDJ:=A 2 pSR pao0
abbrev pSS:=let i:=A 2 paop pDJ;let j:=C 6 i paoh;let k:=C 0 ph2 ptC;let l:=A 0 pfp k;let m:=A 2 l pamd;let n:=A 3 pQW m;A 9 j n
abbrev pkP:=D 0 pbQ pbQ
abbrev papa:=let i:=D 0 pkP phI;let j:=B 1 i pfK;A 1 pSl j
abbrev papb:=let i:=A 0 peK pNN;A 2 i pSn
abbrev papc:=let i:=C 3 pue papa;let j:=A 3 pSq papb;A 9 i j
abbrev paJF:=let i:=A 2 puj pak8;let j:=A 2 pamE pSL;let k:=A 4 i j;let l:=A 8 k palg;let m:=A 15 l pSM;let n:=A 9 pao4 pao4;let o:=A 17 n pSN;let p:=A 35 m o;let q:=A 2 pfF pSQ;let r:=A 4 pCT q;let s:=A 8 pao9 r;let t:=A 16 pDH s;let u:=A 17 pSS papc;let v:=A 35 t u;A 68 p v
abbrev papd:=B 1 peX peX
abbrev pST:=A 2 pod papd
abbrev puQ:=A 3 pfC panL
abbrev pDK:=Y 8 0 0 puz (U pby)
abbrev pape:=F 0 ppd ppd
abbrev paJG:=let i:=A 2 pov pST;let j:=A 4 i pC5;let k:=A 3 pov puQ;let l:=A 1 pDK pjf;let m:=A 1 pamN l;let n:=A 2 k m;let o:=A 7 j n;let p:=L 0 pape pape;let q:=F 0 poc poc;let r:=F 2 poE poE;let s:=Z 30 0 4 q (U r);let t:=B 4 p s;let u:=D 3 puJ pd3;let v:=D 3 pkC pkC;let w:=B 6 u v;let x:=A 13 t w;A 17 o x
abbrev papf:=let i:=A 1 pC3 paoE;C 3 pakU i
abbrev papg:=A 0 py py
abbrev paph:=D 1 papg pCX
abbrev papi:=E 0 peE pcj
abbrev papj:=let i:=C 1 papi pdZ;B 2 paph i
abbrev papk:=A 2 pfJ pfJ
abbrev papl:=A 0 pE pE
abbrev pSU:=A 0 pbi p6
abbrev pSV:=let i:=D 1 papl pSU;B 1 i puI
abbrev papm:=A 2 pSV pSV
abbrev pDL:=A 3 pao1 poD
abbrev pkQ:=let i:=B 1 pRU plD;A 3 poL i
abbrev papn:=A 1 puH pDb
abbrev pSW:=D 2 papn pfH
abbrev pSX:=A 1 pakn pQV
abbrev paJH:=let i:=A 5 pDL pue;let j:=A 2 pSb pkD;let k:=A 3 paoS j;let l:=A 11 i k;let m:=G 0 puz puz;let n:=A 4 m pRV;let o:=D 3 n pt5;let p:=D 3 pkQ pud;let q:=B 6 o p;let r:=D 2 pSX pSv;let s:=B 5 pSW r;let t:=A 10 q s;A 23 l t
abbrev papo:=let i:=D 0 pDw pCK;let j:=B 1 i pDl;let k:=A 1 pSd j;C 3 pDF k
abbrev pSY:=let i:=A 2 pCD poM;let j:=A 2 pOc pSe;let k:=A 2 j pRz;let l:=A 4 i k;A 7 papo l
abbrev papp:=A 1 pkA pDf
abbrev papq:=A 2 poO poO
abbrev paJI:=let i:=A 8 papf papf;let j:=A 1 pRR pgQ;let k:=A 1 pfJ j;let l:=A 3 papj papj;let m:=C 6 k l;let n:=C 4 papk papm;let o:=A 8 m n;let p:=A 17 i o;let q:=A 33 paJG p;let r:=C 4 papp papm;let s:=A 2 pCZ pCZ;let t:=A 4 s papq;let u:=A 8 r t;let v:=A 15 pSY u;let w:=A 29 paJH v;A 73 q w
abbrev papr:=C 6 put panE
abbrev paps:=B 0 pxK pxK
abbrev papt:=D 0 p6 p6
abbrev papu:=D 1 pub pj2
abbrev papv:=W 0 pcg pB
abbrev pSZ:=D 0 pjk paN
abbrev paJJ:=let i:=A 10 papr papr;let j:=A 1 paoC pbu;let k:=D 1 pfq pfq;let l:=B 2 papt k;let m:=A 2 paps l;let n:=A 2 j m;let o:=B 2 papu panF;let p:=D 1 papv pSZ;let q:=B 1 p p1Y;let r:=A 2 o q;let s:=C 6 n r;let t:=A 9 pSu s;A 19 i t
abbrev papw:=let i:=A 2 pkG pamv;let j:=A 3 i puQ;A 3 j pt7
abbrev puR:=D 0 pf pQO
abbrev papx:=let i:=C 0 puR pZ;A 1 i p1
abbrev pS0:=C 0 pbm pbv
abbrev pS1:=Y 9 0 0 puM (U phL)
abbrev papy:=B 1 peq peq
abbrev pS2:=A 2 pS1 papy
abbrev papz:=A 1 pup pup
abbrev papA:=D 0 pfg pns
abbrev pS3:=D 0 par par
abbrev paJK:=let i:=A 1 pS0 pdz;let j:=A 2 i pS2;let k:=B 1 pQN pms;let l:=C 2 peq papz;let m:=B 3 paoc l;let n:=A 5 k m;let o:=C 6 j n;let p:=B 0 papA pS3;let q:=A 1 paml p;let r:=A 3 pDg q;let s:=A 1 pRa poH;let t:=A 3 pDh s;let u:=A 5 r t;A 10 o u
abbrev pDM:=D 0 pci pIp
abbrev pDN:=D 0 phl phl
abbrev papB:=let i:=B 0 papA pDN;A 1 paox i
abbrev paJL:=let i:=A 0 papx psY;let j:=A 0 i puk;let k:=A 2 j pSv;let l:=A 3 pSq k;let m:=A 9 papw l;let n:=A 17 m pDH;let o:=A 1 pDM pxl;let p:=A 2 o pS2;let q:=B 1 paoe pmp;let r:=A 5 q paon;let s:=C 6 p r;let t:=A 2 palK pCt;let u:=A 3 t papB;let v:=A 1 palc pRd;let w:=A 3 pDh v;let x:=A 5 u w;let y:=A 10 s x;let z:=A 19 paJK y;A 38 n z
abbrev papC:=let i:=A 1 pkB panc;A 2 i poT
abbrev pDO:=C 0 p1 pdX
abbrev papD:=B 1 pf7 pDO
abbrev papE:=A 2 pS1 papD
abbrev papF:=let i:=A 2 pRI papE;A 4 i puL
abbrev pS4:=B 0 pCC pCw
abbrev papG:=B 0 pC1 pQY
abbrev papH:=F 2 poE panf
abbrev pDP:=D 3 pd3 pd3
abbrev pS5:=D 1 pkp ptw
abbrev poU:=D 0 pk pk
abbrev pS6:=C 1 pRw peT
abbrev pS7:=let i:=D 1 poU pfL;B 1 i pS6
abbrev pS8:=let i:=B 2 pS5 pkJ;let j:=A 2 i pS7;C 6 pQR j
lemma paJM:Aug 1 2 2 0 1 0 2:=matrix_leaf (by decide)
abbrev papI:=let i:=C 0 paJM pp;let j:=D 0 i pg;B 0 pt j
abbrev poV:=D 0 pbQ pk
lemma paJN:Aug 1 4 4 0 9 1 1:=matrix_leaf (by decide)
abbrev papJ:=E 0 paJN pk
abbrev papK:=B 0 pjd pxz
abbrev pDQ:=A 2 papK pSo
abbrev papL:=let i:=E 0 pHB pok;let j:=C 2 pdC i;B 3 pR0 j
abbrev papM:=L 0 pm pbd
abbrev pS9:=D 0 pdx phm
abbrev papN:=let i:=E 0 pFJ phb;let j:=H 0 papM i;let k:=B 0 pS9 pse;A 0 j k
abbrev papO:=A 2 pa2 pagA
abbrev papP:=let i:=D 2 pbk papO;B 2 pBw i
abbrev papQ:=O 0 pk pD
abbrev papR:=let i:=E 0 pP pc6;H 0 papQ i
abbrev papS:=D 0 pQ peN
abbrev papT:=let i:=C 0 paw pp5;let j:=B 0 papS i;A 0 papR j
abbrev paJO:=let i:=A 2 pakT pDQ;let j:=C 0 papL papN;let k:=C 5 i j;let l:=B 0 pxt pxt;let m:=A 2 l papP;let n:=B 1 pBv pBv;let o:=A 2 paps n;let p:=A 2 m o;let q:=C 0 pzy ptS;let r:=C 2 pj7 q;let s:=B 3 pS5 r;let t:=C 0 s papT;let u:=C 5 p t;A 9 k u
abbrev paJP:=let i:=A 0 papI pq;let j:=D 1 i pkh;let k:=B 1 j pfu;let l:=D 0 pb8 pQO;let m:=B 0 l pts;let n:=A 1 pd7 m;let o:=C 0 n papJ;let p:=D 1 poV o;let q:=B 1 p pkF;let r:=A 2 k q;let s:=C 4 pC5 r;let t:=A 8 pS8 s;A 19 t paJO
abbrev papU:=A 2 papd plb
abbrev pTa:=A 0 pDE puk
abbrev papV:=D 2 pRJ pfG
abbrev papW:=let i:=A 1 pC6 pGJ;D 3 i pkM
abbrev paJQ:=let i:=D 0 p2 pgc;let j:=A 1 peI peI;let k:=C 2 pio j;let l:=B 3 i k;let m:=O 0 pbQ pP;let n:=E 0 pP pmD;let o:=H 0 m n;let p:=O 0 pX pn6;let q:=A 0 paO ptS;let r:=B 0 p q;let s:=A 0 o r;let t:=A 0 l s;C 3 panz t
abbrev papX:=let i:=E 0 pJE pOE;let j:=A 1 pkJ i;A 3 j pRs
abbrev papY:=D 1 pQq poS
abbrev pDR:=B 1 papY pDd
abbrev paJR:=let i:=A 6 pamb papX;let j:=A 8 paJQ i;let k:=A 2 pDR pDR;let l:=C 4 papp k;let m:=A 2 pSH pSH;let n:=C 0 pIv pr2;let o:=A 0 n pano;let p:=A 0 ptt pcW;let q:=Z 1 2 0 (U (V (U pqU))) (V p);let r:=C 2 palM q;let s:=A 2 pSJ r;let t:=A 4 o s;let u:=A 4 m t;let v:=A 8 l u;A 15 j v
abbrev paJS:=let i:=A 2 paor pCG;let j:=A 4 i papC;let k:=A 8 j papF;let l:=L 0 pS4 pS4;let m:=L 4 papG papH;let n:=B 4 l m;let o:=D 3 pSC pkM;let p:=B 6 o pDP;let q:=A 13 n p;let r:=A 17 k q;let s:=A 36 r paJP;let t:=A 5 pDL pDL;let u:=A 4 paoR papU;let v:=A 2 pTa pfI;let w:=A 3 u v;let x:=A 11 t w;let y:=B 5 papV papV;let z:=B 6 papW papW;let q18:=A 12 y z;let q19:=A 22 x q18;let q20:=A 30 q19 paJR;A 73 s q20
abbrev papZ:=A 2 phN pug
abbrev puS:=A 3 poL pal0
abbrev pTb:=A 2 poc plb
abbrev pap0:=A 1 pTa paos
abbrev paJT:=let i:=A 3 papZ puS;let j:=A 1 pCF pcB;let k:=A 2 j pTb;let l:=A 3 i k;let m:=A 2 p4 papO;let n:=A 2 pl5 m;let o:=A 1 n pxl;let p:=A 4 o pQJ;let q:=A 1 paoA pBT;let r:=A 2 p q;let s:=A 9 l r;let t:=A 4 pCJ pSC;let u:=A 2 t pap0;let v:=A 9 papF u;A 17 s v
abbrev pap1:=A 3 pRK pani
abbrev pap2:=A 0 pas pcH
abbrev pap3:=A 1 ps5 pKY
abbrev pTc:=C 1 palI pd1
abbrev pap4:=A 1 pTc pTc
abbrev pap5:=let i:=D 0 pt1 pap2;let j:=A 1 i pap3;A 2 j pap4
abbrev pap6:=A 2 pfF pakW
abbrev paJU:=let i:=C 6 pt7 pR2;let j:=A 3 pap1 pap5;let k:=A 9 i j;let l:=A 18 palq k;let m:=A 37 paJT l;let n:=A 1 pCD pagn;let o:=A 2 panb n;let p:=A 9 pao9 o;let q:=A 4 pou put;let r:=A 4 pap6 paoX;let s:=A 8 q r;let t:=A 16 p s;let u:=A 18 pSS pSS;let v:=A 36 t u;A 69 m v
abbrev pTd:=A 3 pp2 pakS
abbrev pTe:=C 0 pcC pcX
abbrev pap7:=A 1 pDE pDE
abbrev pap8:=D 3 puS pTd
abbrev pap9:=D 2 pfI pfI
abbrev pDS:=B 1 paS paS
abbrev pTf:=O 0 pJ peB
abbrev paqa:=C 0 pe2 pcf
abbrev paqb:=let i:=C 2 paH pajd;let j:=B 3 pS5 i;let k:=H 0 papQ pTf;let l:=B 0 papS paqa;let m:=A 0 k l;C 0 j m
abbrev pTg:=C 1 pCY peT
abbrev paqc:=A 1 pTg puK
abbrev paJV:=let i:=A 2 pCs pCt;let j:=A 3 i pTd;let k:=A 3 j pRc;let l:=A 1 pdz pdz;let m:=A 3 l pkC;let n:=A 3 pap7 pam2;let o:=A 5 m n;let p:=A 10 k o;let q:=B 6 pap8 pap8;let r:=B 4 pap9 pap9;let s:=A 8 q r;let t:=A 20 p s;let u:=A 7 puC panG;let v:=A 11 pSu u;let w:=A 2 papK pDS;let x:=A 2 pTd w;let y:=C 5 x paqb;let z:=A 3 pkr pkr;let q18:=A 3 pSK paqc;let q19:=A 6 z q18;let q20:=A 12 y q19;let q21:=A 22 v q20;A 43 t q21
abbrev paqd:=A 1 pDK pmi
abbrev paqe:=let i:=A 2 puk pCu;A 2 i pRe
abbrev pTh:=A 3 pow panR
abbrev paqf:=B 1 pep pep
abbrev paqg:=A 2 pDs paqf
abbrev paJW:=let i:=A 3 pDB puS;let j:=A 1 paou paqd;let k:=A 2 i j;let l:=A 4 paqe paqe;let m:=A 8 k l;let n:=D 3 puQ puQ;let o:=D 2 pTh paqg;let p:=B 5 n o;let q:=D 1 pPw pBT;let r:=D 1 pkD pQD;let s:=B 3 q r;let t:=A 6 p s;A 17 m t
abbrev paqh:=D 0 pjN phm
abbrev pTi:=let i:=C 0 pjH pjJ;let j:=B 0 paqh i;A 0 pal3 j
abbrev paJX:=let i:=A 0 paoj panT;let j:=C 3 pDe i;let k:=A 1 pafk pb2;let l:=A 1 pCz pRy;let m:=A 3 k l;let n:=A 6 pamL m;let o:=A 8 j n;let p:=B 1 pkN phR;let q:=A 2 pan8 p;let r:=A 2 pSL q;let s:=C 2 pc7 pBx;let t:=B 3 pQ5 s;let u:=C 0 t pTi;let v:=C 5 r u;let w:=A 2 puA puA;let x:=A 1 panC pfK;let y:=A 2 x pap4;let z:=A 5 w y;let q18:=A 9 v z;A 18 o q18
abbrev pTj:=let i:=B 1 pDA pf7;A 3 pd5 i
abbrev paqi:=A 3 pRh pTj
abbrev paqj:=let i:=A 5 paqi paqi;let j:=A 6 poG poG;A 12 i j
abbrev paqk:=A 0 pt pAW
abbrev pTk:=A 1 pSf pfK
abbrev paJY:=let i:=A 22 paqj paqj;let j:=A 14 pSY pSY;let k:=A 28 i j;let l:=A 17 pDH pDH;let m:=C 1 papx paQ;let n:=A 0 paqk pP;let o:=C 1 n pad;let p:=A 1 m o;let q:=A 3 p pTk;let r:=A 6 pap6 q;let s:=A 10 pCH r;let t:=A 3 pSc panp;let u:=A 9 pamk t;let v:=A 18 s u;let w:=A 37 l v;A 71 k w
abbrev paql:=let i:=A 4 pam8 puJ;A 2 i pap0
abbrev paqm:=D 1 pfG pDf
lemma paJZ:Aug 1 2 2 1 1 0 1:=matrix_leaf (by decide)
abbrev paJ0:=let i:=A 1 paqk pC;let j:=A 0 i ph2;let k:=A 1 j pbu;let l:=X 1 1 0 (V paJZ) pb;let m:=L 0 l pp;let n:=G 0 m pL;let o:=F 0 n pr;let p:=Z 7 1 0 (U o) pq;let q:=B 0 p pby;let r:=A 1 q phM;let s:=A 2 k r;let t:=B 0 puR puR;let u:=A 0 p0 t;let v:=A 0 pac u;let w:=D 0 pL puR;let x:=B 0 w pa0;let y:=A 0 peI x;let z:=C 1 v y;let q18:=A 1 z pbt;let q19:=A 3 q18 pTk;A 5 s q19
abbrev paqn:=let i:=D 2 pQT pCq;let j:=C 2 pSI pajO;B 3 i j
abbrev paqo:=let i:=C 1 paT pab5;let j:=H 1 pb9 i;let k:=C 0 j pdq;C 1 pRw k
abbrev paJ1:=let i:=A 2 pST pkK;let j:=B 0 pbb p9W;let k:=A 0 j pn5;let l:=C 0 pRr k;let m:=B 0 palH l;let n:=A 0 paqn m;let o:=C 5 i n;let p:=A 2 pkM pfI;let q:=C 0 pPK pbI;let r:=A 0 p1 q;let s:=C 1 r pct;let t:=A 1 s pfK;let u:=A 1 paqo paqo;let v:=A 2 t u;let w:=A 5 p v;A 10 o w
abbrev paJ2:=let i:=A 4 pDn pDn;let j:=A 9 i paql;let k:=B 3 paqm paqm;let l:=B 6 pDP pDP;let m:=A 12 k l;let n:=A 18 j m;let o:=A 0 papI pk;let p:=D 0 pgV o;let q:=A 1 p pdW;let r:=A 2 q pkA;let s:=D 0 pcU pxG;let t:=B 1 s pbt;let u:=A 5 t pakH;let v:=C 6 r u;let w:=A 9 v paJ0;let x:=A 19 w paJ1;A 37 n x
abbrev pTl:=D 2 pfH pfH
abbrev paJ3:=let i:=C 3 pgS pam4;let j:=C 0 i ptn;let k:=A 3 pakv j;let l:=A 3 k pt5;let m:=A 0 pcC pcC;let n:=A 1 m pafQ;let o:=Y 4 0 0 pCL (U ptE);let p:=A 2 o pak7;let q:=A 2 n p;let r:=A 3 l q;let s:=A 9 r paql;let t:=D 3 poD poD;let u:=D 3 pTh pTh;let v:=B 6 t u;let w:=B 4 pTl pTl;let x:=A 8 v w;A 20 s x
abbrev paJ4:=let i:=D 0 pkP phF;let j:=B 1 i poI;let k:=A 1 pur j;let l:=C 3 pao2 k;let m:=A 6 palh panr;let n:=A 8 l m;let o:=A 2 pDs papD;let p:=A 2 puD o;let q:=B 1 paph pTc;let r:=A 2 q pSV;let s:=C 4 p r;let t:=A 2 pDv pDv;let u:=A 2 pSg pSn;let v:=A 5 t u;let w:=A 9 s v;A 17 n w
abbrev paJ5:=let i:=A 138 paJF paJI;let j:=A 15 pSM pSM;let k:=A 39 j paJJ;let l:=A 73 k paJL;let m:=A 142 l paJS;let n:=A 284 i m;let o:=A 34 paJW paJX;let p:=A 66 paJV o;let q:=A 148 paJU p;let r:=A 33 paJ3 paJ4;let s:=A 71 paJ2 r;let t:=A 143 paJY s;let u:=A 286 q t;A 575 n u
abbrev paqp:=let i:=A 4 pDF pDF;A 8 papw i
abbrev paqq:=B 0 phL phL
abbrev pTm:=B 1 pQI pep
abbrev paqr:=D 0 pbJ ptF
abbrev paJ6:=let i:=T 3 paqq pTm;let j:=C 3 pRj i;let k:=C 1 p2 pjc;let l:=B 2 k pMZ;let m:=L 0 pu p5;let n:=D 0 pv3 pvQ;let o:=H 0 m n;let p:=S 0 pgB pgB;let q:=C 0 pkk p;let r:=B 0 paqr q;let s:=A 0 o r;let t:=A 0 l s;C 3 j t
abbrev puT:=G 2 paV phQ
abbrev pDT:=G 2 pev phK
abbrev paqs:=A 1 pmi pmi
abbrev pfM:=D 0 pK pK
abbrev paqt:=A 0 prG pz6
abbrev paqu:=A 1 pQY phJ
abbrev paqv:=B 0 pkw pkw
abbrev paqw:=let i:=D 2 pum pum;let j:=D 1 puE pkI;B 3 i j
abbrev paqx:=let i:=D 1 pap pbg;let j:=B 2 i pAG;let k:=A 0 j pal5;C 3 pou k
abbrev puU:=A 0 pb3 pQ
abbrev paqy:=D 1 pCf puU
abbrev pTn:=B 1 paqy poH
abbrev paJ7:=let i:=A 3 pt7 pan9;let j:=A 6 pakV i;let k:=A 7 paqw paqw;let l:=A 14 j k;let m:=A 7 paqx paqx;let n:=A 2 puD puD;let o:=A 2 pTn pTn;let p:=C 4 n o;let q:=A 1 pCG pkI;let r:=A 2 pDt pDt;let s:=C 4 q r;let t:=A 7 p s;let u:=A 15 m t;A 29 l u
abbrev paqz:=let i:=B 1 pDA pDO;T 3 paqq i
abbrev paqA:=A 3 poy pRt
abbrev paqB:=let i:=D 3 pDj pDj;B 6 i pDP
abbrev paqC:=A 0 paJ paJ
abbrev paqD:=D 1 pDC pDO
abbrev pTo:=B 2 paqD pSJ
abbrev paqE:=let i:=A 2 puS pS2;let j:=C 1 pDw pep;let k:=B 2 j pRq;let l:=A 3 k pTo;C 6 i l
abbrev paJ8:=let i:=A 3 papZ paqz;let j:=A 2 panI pkK;let k:=A 3 i j;let l:=A 3 pams pSB;let m:=A 11 k l;let n:=D 2 paqA pST;let o:=D 2 pSh pkK;let p:=B 5 n o;let q:=A 12 p paqB;let r:=A 22 m q;let s:=D 2 paqC pSF;let t:=C 2 pvH pQs;let u:=B 3 s t;let v:=A 5 pakF u;let w:=C 6 pC5 v;let x:=A 4 pane pamB;let y:=A 12 w x;let z:=A 3 pkM pkM;let q18:=A 3 pamX pSg;let q19:=A 6 z q18;let q20:=A 12 paqE q19;let q21:=A 23 y q20;A 45 r q21
abbrev paqF:=A 17 pSN pSN
abbrev paqG:=let i:=A 3 paoi papb;A 9 pao5 i
abbrev paqH:=A 18 paqG paqG
abbrev paqI:=A 3 pow pTm
abbrev pTp:=B 2 pQ6 pre
abbrev paqJ:=B 1 pce pce
abbrev pTq:=A 2 pa2 paqJ
abbrev paqK:=let i:=D 2 pD pTq;B 1 i pd4
abbrev paqL:=A 3 piI paqK
abbrev pTr:=B 2 pQ6 pDu
abbrev paqM:=let i:=A 3 palN pSh;let j:=C 6 i pCR;let k:=A 2 pak0 pDR;let l:=C 6 pDe k;let m:=A 11 j l;let n:=A 3 paqI paqI;let o:=A 3 pTp pTp;let p:=C 6 n o;let q:=A 3 paqL paqL;let r:=A 3 pTr pTr;let s:=C 6 q r;let t:=A 12 p s;A 24 m t
abbrev paqN:=A 1 panv paoW
abbrev pDU:=D 0 prP phl
abbrev paqO:=let i:=B 1 pDU pDU;A 2 pCM i
abbrev paqP:=let i:=A 3 poz pud;let j:=C 3 i paqN;let k:=A 9 j pan7;let l:=D 1 pRg pkh;let m:=C 2 pc7 pZ0;let n:=B 3 l m;let o:=C 0 n papN;let p:=C 5 papk o;let q:=A 2 paqO paqO;let r:=A 1 paoL poI;let s:=A 1 puK puK;let t:=A 2 r s;let u:=A 5 q t;let v:=A 9 p u;A 18 k v
abbrev paJ9:=let i:=A 17 paqp paqp;let j:=A 9 pS8 pS8;let k:=A 1 pG1 phB;let l:=A 2 k poT;let m:=C 6 l pQU;let n:=A 8 m paJ6;let o:=A 17 j n;let p:=A 35 i o;let q:=A 70 p pRf;let r:=A 87 paJ7 paJ8;let s:=A 143 q r;let t:=A 34 paqF paqF;let u:=A 36 paqH paqH;let v:=A 72 t u;let w:=A 47 paqM paqM;let x:=A 35 paqP paqP;let y:=A 70 w x;let z:=A 164 v y;A 304 s z
abbrev paqQ:=A 2 poc pxw
abbrev paqR:=A 2 pDB paqQ
abbrev paqS:=B 0 poU pR7
abbrev paKa:=let i:=A 4 paqR paqR;let j:=C 1 pqb plt;let k:=C 0 j pgm;let l:=A 0 ptD pafV;let m:=A 1 k l;let n:=A 4 m papU;let o:=L 0 pG pr;let p:=G 0 pao7 o;let q:=S 0 paqS paqS;let r:=C 0 p q;let s:=A 1 pTa r;let t:=A 2 n s;A 9 i t
abbrev paqT:=let i:=A 2 poL pmn;A 2 pap7 i
abbrev pDV:=A 1 pamQ pd1
abbrev paKb:=let i:=B 1 pak6 pop;let j:=A 3 piI i;let k:=A 3 pCV j;let l:=B 1 panO psZ;let m:=A 0 paJ pl3;let n:=D 1 m pSU;let o:=C 0 palw pP9;let p:=B 0 n o;let q:=A 1 l p;let r:=C 3 k q;let s:=A 1 pDV pDV;let t:=A 2 paoa s;let u:=A 3 pan6 t;A 9 r u
abbrev paqU:=let i:=Y 4 0 2 pox (U paow);let j:=B 0 pDU ptr;let k:=A 1 i j;A 3 puB k
abbrev pTs:=O 0 pJu pe0
abbrev paqV:=let i:=D 0 pba pju;B 0 i pam0
abbrev paqW:=A 2 pRP poO
abbrev paqX:=let i:=H 0 pR5 pTs;let j:=B 0 i paqV;let k:=A 0 pao6 j;let l:=C 3 papC k;let m:=A 2 pRl puA;let n:=A 4 m paqW;A 7 l n
abbrev paKc:=let i:=A 4 pSP pSP;let j:=A 4 paqT paqT;let k:=A 8 i j;let l:=A 16 paKa k;let m:=A 2 pac pTq;let n:=A 1 m phC;let o:=A 0 n pCW;let p:=A 3 o papB;let q:=A 3 p pap5;let r:=A 9 pCH q;let s:=A 17 r paKb;let t:=A 35 l s;let u:=A 2 pkz pam7;let v:=A 3 u pTj;let w:=A 3 v pSG;let x:=A 5 paqU paqU;let y:=A 10 w x;let z:=A 18 y palr;let q18:=A 14 paqX paqX;let q19:=A 28 z q18;A 65 t q19
abbrev pDW:=A 1 pSE pCa
abbrev pTt:=D 2 pDW pfI
abbrev paqY:=D 1 pDC pfB
abbrev pDX:=B 1 paqY pRy
abbrev pTu:=A 2 pDX pDX
abbrev paKd:=let i:=A 0 pRL pLF;let j:=A 1 i pSa;let k:=A 1 pSc j;let l:=A 7 pamf k;let m:=A 1 pC1 pgQ;let n:=D 1 pum m;let o:=D 1 pkI pkI;let p:=B 2 n o;let q:=B 5 pTt pTt;let r:=A 10 p q;let s:=A 15 l r;let t:=A 1 pxH pkf;let u:=A 1 t pSa;let v:=A 6 u papX;let w:=A 8 papo v;let x:=A 2 poT poT;let y:=C 4 x pTu;let z:=A 2 pkD pkD;let q18:=A 4 z papq;let q19:=A 8 y q18;let q20:=A 16 w q19;A 31 s q20
abbrev paqZ:=D 2 pfG pfG
abbrev paq0:=D 2 pC8 poM
abbrev paKe:=let i:=B 4 paqZ paqZ;let j:=B 4 paq0 paq0;let k:=A 8 i j;let l:=A 16 pakY k;let m:=D 1 pbn pds;let n:=B 2 m pBm;let o:=A 2 n pak1;let p:=C 6 pDF o;let q:=A 4 pamq pQJ;let r:=A 4 q paqW;let s:=A 12 p r;let t:=A 3 pDW pDW;let u:=A 3 paoM pSK;let v:=A 7 t u;let w:=A 13 paqE v;let x:=A 24 s w;A 46 l x
abbrev paq1:=let i:=A 0 pfu pOF;A 2 i pRX
abbrev paKf:=let i:=C 3 pDe paqN;let j:=A 1 pc7 ps6;let k:=A 1 j pn2;let l:=A 3 k pkr;let m:=E 0 pafP paiz;let n:=A 0 pBn m;let o:=A 2 n pRX;let p:=A 3 l o;let q:=A 9 i p;let r:=C 3 pDL papa;let s:=A 3 pap1 paq1;let t:=A 9 r s;A 17 q t
abbrev paq2:=let i:=A 3 pRj pkQ;let j:=D 1 p2 pcn;let k:=B 2 j pAG;let l:=O 0 ps pHp;let m:=E 0 pqC pzF;let n:=H 0 l m;let o:=A 0 n panS;let p:=C 0 k o;let q:=C 3 i p;let r:=A 3 pal6 paq1;let s:=A 9 q r;let t:=A 17 pamS s;A 34 t paKf
abbrev paq3:=let i:=A 0 pgU paJ;let j:=A 0 pmy paN;let k:=D 1 i j;B 2 k pCz
abbrev paq4:=B 0 pby pt8
abbrev paKg:=let i:=B 0 pRb pxL;let j:=D 0 p4 p4;let k:=B 3 pgI pZ2;let l:=E 0 k pPr;let m:=B 3 j l;let n:=A 3 i m;let o:=A 2 n pDJ;let p:=C 2 p4d pQp;let q:=B 3 pQ5 p;let r:=H 0 pR5 pafm;let s:=D 0 pch pz6;let t:=B 0 s paf4;let u:=B 0 r t;let v:=A 0 q u;C 5 o v
abbrev paq5:=A 1 pxp pxp
abbrev paq6:=A 1 pre pkF
abbrev paq7:=let i:=A 1 pSL pao3;let j:=A 3 paq3 paq3;let k:=C 6 i j;let l:=A 2 paq4 pCQ;let m:=A 2 pSX l;let n:=A 1 pTg puG;let o:=A 1 pDk pDk;let p:=A 2 n o;let q:=A 5 m p;let r:=A 10 k q;let s:=A 19 papc r;let t:=A 2 pC7 paq5;let u:=A 3 paq6 paq6;let v:=A 6 t u;let w:=A 11 paKg v;let x:=A 21 pak4 w;A 41 s x
lemma paKh:Aug 61 75 133 2279 0 0 0:=let i:=A 77 paKd paKe;let j:=A 137 paKc i;let k:=A 69 paq2 paq2;let l:=A 77 paq7 paq7;let m:=A 154 k l;let n:=A 292 j m;let o:=A 562 paJ9 n;D 1148 paJ5 o
lemma paKi:M 1 2 2 0 0 0 0 1 0 0 2:=P (by decide)
lemma paKj:M 3 2 1 0 0 0 3 1 2 0 0:=R (by decide)
lemma paKk:M 3 2 1 0 0 0 3 1 2 0 1:=R (by decide)
lemma paKl:M 5 1 4 0 0 6 3 1 0 2 0:=Q (by decide)
lemma paKm:M 2 1 4 0 0 2 1 1 0 3 0:=Q (by decide)
lemma paKn:M 2 1 4 0 2 2 0 1 0 4 0:=Q (by decide)
lemma paKo:M 1 2 2 0 0 0 0 1 0 5 0:=P (by decide)
lemma paKp:M 2 1 2 0 0 2 0 1 0 0 4:=Q (by decide)
lemma paKq:M 2 1 2 0 0 2 0 1 0 1 4:=Q (by decide)
lemma paKr:M 2 1 2 0 0 2 0 1 0 0 6:=Q (by decide)
lemma paKs:M 2 1 2 0 0 2 0 1 0 1 6:=Q (by decide)
abbrev paKt:=let i:=I 0 paKi (N 1 1 0 2 (V pa));let j:=K 0 p25 i;let k:=K 0 paKj paKk;let l:=K 0 k (N 1 2 0 2 (U (V pA)));let m:=I 0 j l;let n:=J 0 m paKl;let o:=J 0 paKm paKn;let p:=I 0 paKo (N 1 1 5 0 (V pa));let q:=K 0 p (N 1 0 5 2 (U (V pl)));let r:=J 0 o q;let s:=I 1 r (N 1 2 3 0 pga);let t:=J 1 n s;let u:=J 0 paKq (N 1 0 2 4 (U (V pb)));let v:=J 0 paKp u;let w:=J 0 paKs (N 1 0 2 6 (U (V pb)));let x:=J 0 paKr w;let y:=K 0 v x;let z:=I 0 y (N 1 2 0 4 pm);let q18:=J 1 z (N 1 0 3 4 (U (V (U pbw))));K 1 t q18
lemma paKu:M 2 2 1 0 0 0 2 1 5 0 0:=R (by decide)
lemma paKv:M 2 2 1 0 0 0 2 1 5 0 1:=R (by decide)
lemma paKw:M 1 2 4 0 2 2 0 1 7 0 0:=P (by decide)
lemma paKx:M 2 2 1 0 0 0 2 1 8 0 0:=R (by decide)
lemma paKy:M 2 2 1 0 0 0 2 1 8 0 1:=R (by decide)
lemma paKz:M 2 1 4 0 0 2 1 1 0 7 0:=Q (by decide)
lemma paKA:M 2 1 4 0 2 2 0 1 0 8 0:=Q (by decide)
lemma paKB:M 1 2 2 0 0 0 0 1 0 9 0:=P (by decide)
lemma paKC:M 1 2 2 0 0 0 0 1 0 11 0:=P (by decide)
lemma paKD:M 1 2 2 0 0 0 0 1 0 13 0:=P (by decide)
abbrev paKE:=let i:=J 0 paKz paKA;let j:=I 0 paKB (N 1 1 9 0 (V pa));let k:=K 0 j (N 1 0 9 2 (U (V pl)));let l:=J 0 i k;let m:=I 0 l (N 1 2 7 0 p0);let n:=K 0 m (N 1 0 7 4 (V (U px)));let o:=I 0 paKC (N 1 1 11 0 pa);let p:=I 0 paKD (N 1 1 13 0 pa);let q:=J 0 o p;let r:=I 0 q (N 1 2 11 0 (V pai));let s:=K 0 r (N 1 0 11 2 (V (U paz)));let t:=K 2 s (N 1 0 11 4 pYr);J 2 n t
abbrev paq8:=B 0 pqM ppU
lemma paKF:M 1 3 4 0 4 0 0 1 0 0 8:=P (by decide)
lemma paKG:M 2 1 2 0 0 2 0 1 0 0 12:=Q (by decide)
lemma paKH:M 1 2 2 0 0 0 1 1 0 1 12:=P (by decide)
lemma paKI:M 2 1 2 0 0 2 0 1 0 0 14:=Q (by decide)
lemma paKJ:M 1 2 2 0 0 0 1 1 0 1 14:=P (by decide)
abbrev paKK:=let i:=I 0 paKF (N 1 1 0 8 (U (V pau)));let j:=J 1 i (N 1 0 3 8 (U (V (U p1))));let k:=I 0 paKH (N 1 1 1 12 (V pa));let l:=J 0 paKG k;let m:=I 0 paKJ (N 1 1 1 14 (V pa));let n:=J 0 paKI m;let o:=K 0 l n;let p:=I 0 o (N 1 2 0 12 pb7);let q:=J 0 p (N 1 0 3 12 (U (V (U pD))));let r:=K 0 j q;let s:=C 1 pBA p9b;let t:=I 1 r (N 1 5 0 8 s);J 2 t (N 1 0 7 8 (U (V paq5)))
lemma paKL:M 2 1 2 0 0 2 0 1 10 0 0:=Q (by decide)
lemma paKM:M 2 1 2 0 0 2 0 1 10 1 0:=Q (by decide)
lemma paKN:M 3 2 1 0 0 0 3 1 12 0 0:=R (by decide)
lemma paKO:M 3 2 1 0 0 0 3 1 12 0 1:=R (by decide)
lemma paKP:M 3 2 1 0 0 0 3 1 15 0 0:=R (by decide)
lemma paKQ:M 3 2 1 0 0 0 3 1 15 0 1:=R (by decide)
lemma paKR:M 3 2 1 0 0 0 3 1 18 0 0:=R (by decide)
lemma paKS:M 3 2 1 0 0 0 3 1 18 0 1:=R (by decide)
abbrev paKT:=let i:=J 0 paKM (N 1 10 2 0 (U (V pb)));let j:=J 0 paKL i;let k:=K 0 j (N 1 10 0 2 (V pF));let l:=K 0 paKN paKO;let m:=J 0 l (N 1 12 2 0 (U (V pc0)));let n:=K 0 m (N 1 12 0 2 (V (U paX)));let o:=I 0 k n;let p:=J 1 o (N 1 10 3 0 (U (V (U pC))));let q:=K 0 p (N 1 10 0 4 (V (U pfW)));let r:=K 0 paKP paKQ;let s:=J 0 r (N 1 15 2 0 (U (V pc0)));let t:=K 0 s (N 1 15 0 2 (V (U po)));let u:=K 0 paKR paKS;let v:=J 0 u (N 1 18 2 0 (U (V pc0)));let w:=K 0 v (N 1 18 0 2 (V (U po)));let x:=I 0 t w;let y:=J 1 x (N 1 15 3 0 (U (V peC)));let z:=K 0 y (N 1 15 0 4 (V (U ps5)));I 1 q z
abbrev paq9:=let i:=B 1 pPG pPG;A 2 pkO i
abbrev para:=A 3 padZ paq9
abbrev paKU:=let i:=K 0 paKu paKv;let j:=K 0 i (N 1 5 0 2 (U pc));let k:=K 0 paKx paKy;let l:=K 0 k (N 1 8 0 2 (U pc));let m:=I 0 paKw l;let n:=I 0 j m;let o:=J 0 n (N 1 5 2 0 (U (V (U pc6))));let p:=K 1 o (N 1 5 0 4 (V (U ple)));let q:=I 1 paKt p;let r:=I 1 paKE (N 1 4 7 0 paq8);let s:=J 3 q r;let t:=K 4 s paKK;let u:=J 3 paKT (N 1 10 7 0 (U (V pIh)));let v:=K 5 u (N 1 10 0 8 (V (U para)));I 10 t v
lemma paKV:M 1 2 2 0 0 0 0 1 0 15 0:=P (by decide)
lemma paKW:M 1 2 2 0 0 0 0 1 0 17 0:=P (by decide)
lemma paKX:M 1 2 2 0 0 0 0 1 0 19 0:=P (by decide)
lemma paKY:M 1 2 2 0 0 0 0 1 0 21 0:=P (by decide)
abbrev paKZ:=let i:=I 0 paKV (N 1 1 15 0 pa);let j:=K 0 i (N 1 0 15 2 pp);let k:=I 0 paKW (N 1 1 17 0 pa);let l:=K 0 k (N 1 0 17 2 pp);let m:=J 0 j l;let n:=I 0 m (N 1 2 15 0 pG);let o:=K 0 n (N 1 0 15 4 pj);let p:=I 0 paKX (N 1 1 19 0 pa);let q:=K 0 p (N 1 0 19 2 (U pc));let r:=I 0 q (N 1 2 19 0 pR);let s:=I 0 paKY (N 1 1 21 0 pa);let t:=K 0 s (N 1 0 21 2 pp);let u:=I 0 t (N 1 2 21 0 pL);let v:=J 0 r u;let w:=K 2 v (N 1 0 19 4 piH);J 2 o w
abbrev pDY:=B 0 peV plc
lemma paK0:M 2 1 4 0 0 2 1 1 0 23 0:=Q (by decide)
lemma paK1:M 2 1 4 0 2 2 0 1 0 24 0:=Q (by decide)
lemma paK2:M 2 1 4 0 0 2 1 1 0 25 0:=Q (by decide)
lemma paK3:M 2 1 4 0 2 2 0 1 0 26 0:=Q (by decide)
lemma paK4:M 1 4 4 0 4 1 0 1 0 27 0:=P (by decide)
lemma pTv:Aug 1 4 4 0 4 0 3:=matrix_leaf (by decide)
abbrev paK5:=let i:=I 1 paKZ (N 1 4 15 0 pDY);let j:=K 2 i (N 1 0 15 8 (U (V pfH)));let k:=J 0 paK0 paK1;let l:=J 0 paK2 paK3;let m:=J 0 k l;let n:=I 0 m (N 1 2 23 0 pr);let o:=K 0 n (N 1 0 23 4 (U pag));let p:=I 0 paK4 (N 1 1 27 0 pTv);let q:=I 0 p (N 1 2 27 0 pr);let r:=K 2 q (N 1 0 27 4 pky);let s:=J 2 o r;let t:=I 1 s (N 1 4 23 0 phM);let u:=K 2 t (N 1 0 23 8 (U (V paqs)));J 5 j u
abbrev parb:=A 2 phJ pml
lemma paK6:M 2 1 2 0 0 0 1 1 0 0 16:=Q (by decide)
lemma paK7:M 1 2 2 0 0 0 1 1 0 1 16:=P (by decide)
lemma paK8:M 2 1 2 0 0 0 1 1 0 0 18:=Q (by decide)
lemma paK9:M 1 2 2 0 0 0 1 1 0 1 18:=P (by decide)
lemma paLa:M 3 3 1 0 1 0 4 1 0 0 20:=R (by decide)
lemma paLb:M 3 3 1 0 0 1 4 1 0 0 21:=R (by decide)
lemma paLc:M 1 3 2 0 2 0 0 1 0 0 22:=P (by decide)
abbrev paLd:=let i:=I 0 paK7 (N 1 1 1 16 pa);let j:=J 0 paK6 i;let k:=I 0 paK9 (N 1 1 1 18 pa);let l:=J 0 paK8 k;let m:=K 0 j l;let n:=I 0 m (N 1 2 0 16 ph);let o:=J 1 n (N 1 0 3 16 (U (V pz)));let p:=K 0 paLa paLb;let q:=I 0 paLc (N 1 1 0 22 (V pg));let r:=K 0 p q;let s:=I 0 r (N 1 3 0 20 pt);let t:=J 0 s (N 1 0 3 20 (U (V pD)));K 0 o t
abbrev pTw:=F 1 pig pig
abbrev pDZ:=Z 4 0 2 pag (U pTw)
abbrev parc:=D 0 pb0 pb0
abbrev pard:=let i:=B 2 pDw pDZ;let j:=B 0 phP parc;A 1 i j
lemma paLe:M 2 1 2 0 0 0 1 1 0 0 24:=Q (by decide)
lemma paLf:M 1 2 2 0 0 0 1 1 0 1 24:=P (by decide)
lemma paLg:M 2 1 2 0 0 0 1 1 0 0 26:=Q (by decide)
lemma paLh:M 1 2 2 0 0 0 1 1 0 1 26:=P (by decide)
lemma paLi:M 3 3 1 0 1 0 4 1 0 0 28:=R (by decide)
lemma paLj:M 3 3 1 0 0 1 4 1 0 0 29:=R (by decide)
lemma paLk:M 1 3 2 0 2 0 0 1 0 0 30:=P (by decide)
abbrev paLl:=let i:=I 0 paLf (N 1 1 1 24 pa);let j:=J 0 paLe i;let k:=I 0 paLh (N 1 1 1 26 pa);let l:=J 0 paLg k;let m:=K 0 j l;let n:=I 0 m (N 1 2 0 24 ph);let o:=J 1 n (N 1 0 3 24 (U (V pz)));let p:=K 0 paLi paLj;let q:=I 0 paLk (N 1 1 0 30 (V pg));let r:=K 0 p q;let s:=I 0 r (N 1 3 0 28 pt);let t:=J 0 s (N 1 0 3 28 (U (V pD)));K 0 o t
abbrev pare:=A 2 phJ pBk
abbrev parf:=A 3 pnV pare
abbrev puV:=B 1 pDa phP
abbrev pD0:=A 2 pgQ puV
abbrev parg:=D 3 pD0 pD0
abbrev paLm:=let i:=I 1 paLd (N 1 5 0 16 pgO);let j:=J 3 i (N 1 0 7 16 (U (V pard)));let k:=I 1 paLl (N 1 5 0 24 pgO);let l:=J 3 k (N 1 0 7 24 (U (V pard)));let m:=K 5 j l;let n:=A 5 parf parf;let o:=I 10 m (N 1 10 0 16 n);let p:=B 5 pSW pSW;let q:=A 2 pkx pBk;let r:=D 2 q pIe;let s:=B 5 parg r;let t:=A 11 p s;J 21 o (N 1 0 15 16 (U (V t)))
lemma paLn:M 2 1 4 0 0 2 1 1 0 31 0:=Q (by decide)
lemma paLo:M 2 1 4 0 2 2 0 1 0 32 0:=Q (by decide)
lemma paLp:M 2 1 4 0 0 2 1 1 0 33 0:=Q (by decide)
lemma paLq:M 2 1 4 0 2 2 0 1 0 34 0:=Q (by decide)
lemma paLr:M 1 4 4 0 4 1 0 1 0 35 0:=P (by decide)
lemma paLs:M 2 1 4 0 0 2 1 1 0 39 0:=Q (by decide)
lemma paLt:M 2 1 4 0 2 2 0 1 0 40 0:=Q (by decide)
lemma paLu:M 2 1 4 0 0 2 1 1 0 41 0:=Q (by decide)
lemma paLv:M 2 1 4 0 2 2 0 1 0 42 0:=Q (by decide)
lemma paLw:M 1 4 4 0 4 1 0 1 0 43 0:=P (by decide)
abbrev paLx:=let i:=J 0 paLn paLo;let j:=J 0 paLp paLq;let k:=J 0 i j;let l:=I 0 k (N 1 2 31 0 pr);let m:=K 0 l (N 1 0 31 4 (U pag));let n:=I 0 paLr (N 1 1 35 0 pTv);let o:=I 0 n (N 1 2 35 0 pr);let p:=K 2 o (N 1 0 35 4 pky);let q:=J 2 m p;let r:=I 1 q (N 1 4 31 0 pkL);let s:=K 3 r (N 1 0 31 8 (U (V pd3)));let t:=J 0 paLs paLt;let u:=J 0 paLu paLv;let v:=J 0 t u;let w:=I 0 v (N 1 2 39 0 pr);let x:=K 0 w (N 1 0 39 4 (U pag));let y:=I 0 paLw (N 1 1 43 0 pTv);let z:=I 0 y (N 1 2 43 0 pr);let q18:=K 2 z (N 1 0 43 4 pky);let q19:=J 2 x q18;let q20:=I 1 q19 (N 1 4 39 0 pkL);let q21:=K 3 q20 (N 1 0 39 8 (U (V pd3)));J 6 s q21
abbrev parh:=A 2 pkO ptp
abbrev puW:=D 0 pQ pQ
abbrev pari:=B 0 pkN puW
abbrev pD1:=B 1 pAS pAS
abbrev parj:=A 2 pari pD1
abbrev park:=B 0 pua pua
abbrev puX:=B 1 peV peV
abbrev paLy:=let i:=D 2 parh pIH;let j:=A 0 paqf park;let k:=D 2 parj j;let l:=B 5 i k;let m:=I 10 paLx (N 1 10 31 0 l);let n:=A 2 pd5 puX;let o:=D 2 papn n;let p:=D 2 pSX paqs;let q:=B 5 o p;let r:=D 3 pmj pmj;let s:=D 2 pmm p2T;let t:=B 5 r s;let u:=A 11 q t;K 21 m (N 1 0 31 16 (U (V u)))
lemma paLz:M 1 2 2 0 0 0 0 1 0 47 0:=P (by decide)
lemma paLA:M 1 2 2 0 0 0 0 1 0 49 0:=P (by decide)
lemma paLB:M 1 2 2 0 0 0 0 1 0 51 0:=P (by decide)
lemma paLC:M 1 2 2 0 0 0 0 1 0 53 0:=P (by decide)
abbrev paLD:=let i:=I 0 paLz (N 1 1 47 0 pa);let j:=K 0 i (N 1 0 47 2 pp);let k:=I 0 paLA (N 1 1 49 0 pa);let l:=K 0 k (N 1 0 49 2 pp);let m:=J 0 j l;let n:=I 0 m (N 1 2 47 0 pG);let o:=K 0 n (N 1 0 47 4 pj);let p:=I 0 paLB (N 1 1 51 0 pa);let q:=K 0 p (N 1 0 51 2 (U pc));let r:=I 0 q (N 1 2 51 0 pR);let s:=I 0 paLC (N 1 1 53 0 pa);let t:=K 0 s (N 1 0 53 2 pp);let u:=I 0 t (N 1 2 53 0 pL);let v:=J 0 r u;let w:=K 2 v (N 1 0 51 4 piH);J 2 o w
abbrev parl:=B 0 pmk pl0
abbrev parm:=A 2 pd5 pmx
lemma paLE:M 1 2 2 0 0 0 0 1 0 55 0:=P (by decide)
lemma paLF:M 1 2 2 0 0 0 0 1 0 57 0:=P (by decide)
lemma paLG:M 1 2 2 0 0 0 0 1 0 59 0:=P (by decide)
lemma paLH:M 1 2 2 0 0 0 0 1 0 61 0:=P (by decide)
abbrev paLI:=let i:=I 0 paLE (N 1 1 55 0 pa);let j:=K 0 i (N 1 0 55 2 pp);let k:=I 0 paLF (N 1 1 57 0 pa);let l:=K 0 k (N 1 0 57 2 pp);let m:=J 0 j l;let n:=I 0 m (N 1 2 55 0 pG);let o:=K 0 n (N 1 0 55 4 pj);let p:=I 0 paLG (N 1 1 59 0 pa);let q:=K 0 p (N 1 0 59 2 (U pc));let r:=I 0 q (N 1 2 59 0 pR);let s:=I 0 paLH (N 1 1 61 0 pa);let t:=K 0 s (N 1 0 61 2 pp);let u:=I 0 t (N 1 2 61 0 pL);let v:=J 0 r u;let w:=K 2 v (N 1 0 59 4 piH);J 2 o w
abbrev parn:=A 1 poE panh
abbrev paro:=A 0 pt6 pOy
abbrev paLJ:=let i:=I 1 paLD (N 1 4 47 0 parl);let j:=K 2 i (N 1 0 47 8 (U (V parm)));let k:=I 1 paLI (N 1 4 55 0 parl);let l:=K 2 k (N 1 0 55 8 (U (V parm)));let m:=J 5 j l;let n:=A 2 p0N pwE;let o:=D 3 n parb;let p:=A 2 p1G pxJ;let q:=D 2 p pIH;let r:=B 5 o q;let s:=I 11 m (N 1 10 47 0 r);let t:=D 2 parn pSQ;let u:=B 5 t pTt;let v:=B 1 pDU pn3;let w:=A 2 pkO v;let x:=D 3 p1h w;let y:=D 2 pD0 paro;let z:=B 5 x y;let q18:=A 11 u z;K 21 s (N 1 0 47 16 (U (V q18)))
lemma paLK:M 2 1 2 0 0 2 0 1 0 0 32:=Q (by decide)
lemma paLL:M 2 1 2 0 0 2 0 1 0 1 32:=Q (by decide)
lemma paLM:M 2 1 2 0 0 2 0 1 0 0 34:=Q (by decide)
lemma paLN:M 2 1 2 0 0 2 0 1 0 1 34:=Q (by decide)
lemma paLO:M 2 1 2 0 0 2 0 1 0 0 36:=Q (by decide)
lemma paLP:M 2 1 2 0 0 2 0 1 0 1 36:=Q (by decide)
lemma paLQ:M 2 1 2 0 0 2 0 1 0 0 38:=Q (by decide)
lemma paLR:M 2 1 2 0 0 2 0 1 0 1 38:=Q (by decide)
abbrev paLS:=let i:=J 0 paLL (N 1 0 2 32 (U (V pb)));let j:=J 0 paLK i;let k:=J 0 paLN (N 1 0 2 34 (U (V pb)));let l:=J 0 paLM k;let m:=K 0 j l;let n:=I 0 m (N 1 2 0 32 pZ);let o:=J 1 n (N 1 0 3 32 (U (V pC)));let p:=J 0 paLP (N 1 0 2 36 (U (V pb)));let q:=J 0 paLO p;let r:=J 0 paLR (N 1 0 2 38 (U (V pb)));let s:=J 0 paLQ r;let t:=K 0 q s;let u:=I 0 t (N 1 2 0 36 pZ);let v:=J 1 u (N 1 0 3 36 (U (V pC)));K 1 o v
abbrev parp:=let i:=B 2 poC poh;A 4 paqv i
lemma paLT:M 2 1 2 0 0 0 1 1 0 0 40:=Q (by decide)
lemma paLU:M 1 2 2 0 2 0 0 1 0 1 40:=P (by decide)
lemma paLV:M 2 1 2 0 0 0 1 1 0 0 42:=Q (by decide)
lemma paLW:M 1 2 2 0 2 0 0 1 0 1 42:=P (by decide)
lemma paLX:M 3 3 1 0 1 0 4 1 0 0 44:=R (by decide)
lemma paLY:M 3 3 1 0 0 1 4 1 0 0 45:=R (by decide)
lemma paLZ:M 1 3 2 0 2 0 0 1 0 0 46:=P (by decide)
abbrev paL0:=let i:=I 0 paLU (N 1 1 1 40 pb);let j:=J 0 paLT i;let k:=I 0 paLW (N 1 1 1 42 pb);let l:=J 0 paLV k;let m:=K 0 j l;let n:=I 0 m (N 1 2 0 40 paU);let o:=J 1 n (N 1 0 3 40 (U (V pz)));let p:=K 0 paLX paLY;let q:=I 0 paLZ (N 1 1 0 46 (V pg));let r:=K 0 p q;let s:=I 0 r (N 1 3 0 44 pt);let t:=J 0 s (N 1 0 3 44 (U (V pQ)));K 0 o t
abbrev pTx:=let i:=B 1 pnX pd2;let j:=A 2 pQ1 i;A 3 pAC j
abbrev parq:=B 1 pB6 pB6
abbrev paL1:=let i:=I 1 paLS (N 1 5 0 32 pbu);let j:=J 4 i (N 1 0 7 32 (U (V parp)));let k:=I 0 paL0 (N 1 5 0 40 pakt);let l:=J 1 k (N 1 0 7 40 (U (V pQD)));let m:=K 2 j l;let n:=A 5 pTx pTx;let o:=I 10 m (N 1 10 0 32 n);let p:=A 1 pkx pkO;let q:=D 2 pSQ p;let r:=D 2 pfI pDv;let s:=B 4 q r;let t:=D 3 pIh paq9;let u:=A 2 pari parq;let v:=D 3 pmj u;let w:=B 6 t v;let x:=A 12 s w;J 20 o (N 1 0 15 32 (U (V x)))
lemma paL2:M 2 1 2 0 0 0 1 1 0 0 48:=Q (by decide)
lemma paL3:M 1 2 2 0 0 0 1 1 0 1 48:=P (by decide)
lemma paL4:M 2 1 2 0 0 0 1 1 0 0 50:=Q (by decide)
lemma paL5:M 1 2 2 0 0 0 1 1 0 1 50:=P (by decide)
lemma paL6:M 3 3 1 0 1 0 4 1 0 0 52:=R (by decide)
lemma paL7:M 3 3 1 0 0 1 4 1 0 0 53:=R (by decide)
lemma paL8:M 1 3 2 0 2 0 0 1 0 0 54:=P (by decide)
abbrev paL9:=let i:=I 0 paL3 (N 1 1 1 48 pa);let j:=J 0 paL2 i;let k:=I 0 paL5 (N 1 1 1 50 pa);let l:=J 0 paL4 k;let m:=K 0 j l;let n:=I 0 m (N 1 2 0 48 ph);let o:=J 1 n (N 1 0 3 48 (U (V pz)));let p:=K 0 paL6 paL7;let q:=I 0 paL8 (N 1 1 0 54 (V pg));let r:=K 0 p q;let s:=I 0 r (N 1 3 0 52 pt);let t:=J 0 s (N 1 0 3 52 (U (V pD)));K 0 o t
lemma paMa:M 2 1 2 0 0 0 1 1 0 0 56:=Q (by decide)
lemma paMb:M 1 2 2 0 2 0 0 1 0 1 56:=P (by decide)
lemma paMc:M 2 1 2 0 0 0 1 1 0 0 58:=Q (by decide)
lemma paMd:M 1 2 2 0 2 0 0 1 0 1 58:=P (by decide)
lemma paMe:M 2 1 2 0 0 0 1 1 0 0 60:=Q (by decide)
lemma paMf:M 1 2 2 0 0 0 1 1 0 1 60:=P (by decide)
lemma paMg:M 2 1 3 0 0 0 1 1 0 0 62:=Q (by decide)
lemma paMh:M 2 2 1 0 0 0 3 1 0 1 62:=R (by decide)
lemma paMi:M 1 2 2 0 0 0 1 1 0 1 63:=P (by decide)
abbrev paMj:=let i:=I 0 paMb (N 1 1 1 56 pb);let j:=J 0 paMa i;let k:=I 0 paMd (N 1 1 1 58 pb);let l:=J 0 paMc k;let m:=K 0 j l;let n:=I 0 m (N 1 2 0 56 (U ph));let o:=J 0 n (N 1 0 3 56 (U (V pnP)));let p:=I 0 paMf (N 1 1 1 60 pa);let q:=J 0 paMe p;let r:=I 0 paMi (N 1 1 1 63 pa);let s:=K 0 paMh r;let t:=J 0 paMg s;let u:=K 0 q t;let v:=I 0 u (N 1 2 0 60 pab);let w:=J 0 v (N 1 0 3 60 (U pdA));K 0 o w
abbrev paMk:=let i:=I 1 paL9 (N 1 5 0 48 pcV);let j:=J 3 i (N 1 0 7 48 (U (V pSy)));let k:=I 2 paMj (N 1 5 0 56 pRm);let l:=J 3 k (N 1 0 7 56 (U (V paoY)));let m:=K 5 j l;let n:=A 1 pcB pA1;let o:=A 3 n pIj;let p:=A 1 ps4 pmq;let q:=A 0 pqF pi1;let r:=A 1 peV q;let s:=A 2 pCB r;let t:=A 3 p s;let u:=A 5 o t;I 10 m (N 1 10 0 48 u)
abbrev parr:=A 2 pRu pfI
abbrev pTy:=C 1 pamA pr0
abbrev pD2:=B 1 peV poP
abbrev pTz:=A 1 p05 pgy
abbrev pars:=A 2 pkF pTz
abbrev part:=B 0 ptJ ptJ
abbrev paru:=A 0 part pxA
abbrev poW:=B 0 ptc ptc
abbrev pD3:=B 0 poq pDi
abbrev parv:=let i:=A 0 puF poW;let j:=A 1 pd5 pD3;D 1 i j
abbrev paMl:=let i:=C 0 ptI paru;let j:=D 1 pC8 i;let k:=B 3 pTl j;let l:=C 0 pPK pq;let m:=D 0 pT l;let n:=B 0 pkw m;let o:=B 1 pBq phP;let p:=A 3 n o;let q:=D 3 p pmo;let r:=B 6 q parg;let s:=A 12 k r;let t:=B 3 parv parv;let u:=A 6 paqB t;A 18 s u
abbrev pTA:=let i:=C 0 pbw pX;let j:=C 1 i pct;A 1 j pDo
abbrev parw:=A 3 pmm pmm
abbrev parx:=A 0 pfg pcR
abbrev pTB:=let i:=A 1 parx pfv;A 2 poH i
abbrev pary:=A 0 peC pba
abbrev pTC:=A 0 pdH pyz
abbrev parz:=let i:=A 2 pDj pkD;let j:=A 3 pTA pTA;let k:=A 6 i j;let l:=D 0 pie pgl;let m:=B 1 pXA pru;let n:=A 0 m pvv;let o:=H 1 l n;let p:=B 1 pDy pDy;let q:=A 2 o p;let r:=A 3 q pmm;let s:=A 1 pary pTC;let t:=A 2 pRd s;let u:=A 3 pTB t;let v:=A 6 r u;A 12 k v
abbrev paMm:=let i:=E 0 piv paD;let j:=C 1 i puv;let k:=A 1 j pTy;let l:=A 2 k pR6;let m:=A 5 parr l;let n:=A 2 pmi pD2;let o:=A 2 n pIe;let p:=A 3 pars pars;let q:=A 6 o p;let r:=A 11 m q;let s:=J 21 paMk (N 1 0 15 48 (U (V r)));let t:=K 41 paL1 s;let u:=A 2 pd3 pQ3;let v:=A 1 pep pon;let w:=A 1 v poB;let x:=A 3 w pTA;let y:=A 6 u x;let z:=A 3 pTB pTB;let q18:=A 6 parw z;let q19:=A 12 y q18;let q20:=A 23 q19 parz;let q21:=A 46 paMl q20;J 83 t (N 1 0 31 32 q21)
lemma paMn:M 2 1 2 0 0 2 0 1 0 0 65:=Q (by decide)
lemma paMo:M 2 1 2 0 0 2 0 1 0 1 65:=Q (by decide)
lemma paMp:M 2 1 2 0 0 2 0 1 0 0 67:=Q (by decide)
lemma paMq:M 2 1 2 0 0 2 0 1 0 1 67:=Q (by decide)
lemma paMr:M 2 1 2 0 0 0 1 1 0 0 69:=Q (by decide)
lemma paMs:M 1 2 2 0 2 0 0 1 0 1 69:=P (by decide)
lemma paMt:M 2 1 2 0 0 0 1 1 0 0 71:=Q (by decide)
lemma paMu:M 1 2 2 0 2 0 0 1 0 1 71:=P (by decide)
abbrev paMv:=let i:=J 0 paMo (N 1 0 2 65 (U (V pb)));let j:=J 0 paMn i;let k:=J 0 paMq (N 1 0 2 67 (U (V pb)));let l:=J 0 paMp k;let m:=K 0 j l;let n:=I 0 m (N 1 2 0 65 pZ);let o:=J 1 n (N 1 0 3 65 (U (V pcb)));let p:=I 0 paMs (N 1 1 1 69 pb);let q:=J 0 paMr p;let r:=I 0 paMu (N 1 1 1 71 pb);let s:=J 0 paMt r;let t:=K 0 q s;let u:=I 0 t (N 1 2 0 69 (U ph));let v:=J 0 u (N 1 0 3 69 (U (V pb1)));K 0 o v
lemma paMw:M 3 3 1 0 1 0 4 1 0 0 73:=R (by decide)
lemma paMx:M 3 3 1 0 0 1 4 1 0 0 74:=R (by decide)
lemma paMy:M 1 3 2 0 2 0 0 1 0 0 75:=P (by decide)
lemma paMz:M 2 1 2 0 0 0 1 1 0 0 77:=Q (by decide)
lemma paMA:M 1 2 2 0 0 0 1 1 0 1 77:=P (by decide)
lemma paMB:M 2 1 2 0 0 0 1 1 0 0 79:=Q (by decide)
lemma paMC:M 1 2 2 0 0 0 1 1 0 1 79:=P (by decide)
abbrev paMD:=let i:=K 0 paMw paMx;let j:=I 0 paMy (N 1 1 0 75 (V pg));let k:=K 0 i j;let l:=I 0 k (N 1 3 0 73 pt);let m:=J 0 l (N 1 0 3 73 (U (V pD)));let n:=I 0 paMA (N 1 1 1 77 pa);let o:=J 0 paMz n;let p:=I 0 paMC (N 1 1 1 79 pa);let q:=J 0 paMB p;let r:=K 0 o q;let s:=I 0 r (N 1 2 0 77 ph);let t:=J 1 s (N 1 0 3 77 (U (V pz)));K 1 m t
abbrev pTD:=A 0 pLq pjK
abbrev pD4:=A 1 poE poN
abbrev pD5:=A 1 pSE phM
abbrev parA:=D 2 pare p2U
abbrev paME:=let i:=I 1 paMv (N 1 5 0 65 pcB);let j:=J 3 i (N 1 0 7 65 (U (V pd3)));let k:=I 1 paMD (N 1 5 0 73 pgO);let l:=J 3 k (N 1 0 7 73 (U (V pkC)));let m:=K 5 j l;let n:=A 1 pp8 pTD;let o:=A 3 n pIj;let p:=A 5 o pTx;let q:=I 10 m (N 1 10 0 65 p);let r:=G 2 pew phQ;let s:=A 1 r pDY;let t:=D 3 s pD4;let u:=D 3 pC7 pD5;let v:=B 6 t u;let w:=B 5 parA parA;let x:=A 10 v w;J 22 q (N 1 0 15 65 (U (V x)))
lemma paMF:M 2 1 2 0 0 0 1 1 0 0 81:=Q (by decide)
lemma paMG:M 1 2 2 0 2 0 0 1 0 1 81:=P (by decide)
lemma paMH:M 2 1 2 0 0 0 1 1 0 0 83:=Q (by decide)
lemma paMI:M 1 2 2 0 2 0 0 1 0 1 83:=P (by decide)
lemma paMJ:M 2 1 2 0 0 2 0 1 0 0 85:=Q (by decide)
lemma paMK:M 2 1 2 0 0 2 0 1 0 1 85:=Q (by decide)
lemma paML:M 2 1 2 0 0 2 0 1 0 0 87:=Q (by decide)
lemma paMM:M 2 1 2 0 0 2 0 1 0 1 87:=Q (by decide)
abbrev paMN:=let i:=I 0 paMG (N 1 1 1 81 pb);let j:=J 0 paMF i;let k:=I 0 paMI (N 1 1 1 83 pb);let l:=J 0 paMH k;let m:=K 0 j l;let n:=I 0 m (N 1 2 0 81 (U ph));let o:=J 0 n (N 1 0 3 81 (U (V phD)));let p:=J 0 paMK (N 1 0 2 85 (U (V pb)));let q:=J 0 paMJ p;let r:=J 0 paMM (N 1 0 2 87 (U (V pb)));let s:=J 0 paML r;let t:=K 0 q s;let u:=I 0 t (N 1 2 0 85 pm);let v:=J 0 u (N 1 0 3 85 (U (V pcd)));K 0 o v
abbrev parB:=A 1 phC phC
lemma paMO:M 2 1 2 0 0 0 1 1 0 0 89:=Q (by decide)
lemma paMP:M 1 2 2 0 2 0 0 1 0 1 89:=P (by decide)
lemma paMQ:M 2 1 2 0 0 0 1 1 0 0 91:=Q (by decide)
lemma paMR:M 1 2 2 0 2 0 0 1 0 1 91:=P (by decide)
lemma paMS:M 2 1 2 0 0 0 1 1 0 0 93:=Q (by decide)
lemma paMT:M 1 2 2 0 0 0 1 1 0 1 93:=P (by decide)
lemma paMU:M 2 1 3 0 0 0 1 1 0 0 95:=Q (by decide)
lemma paMV:M 2 2 1 0 0 0 3 1 0 1 95:=R (by decide)
lemma paMW:M 1 2 2 0 0 0 1 1 0 1 96:=P (by decide)
abbrev paMX:=let i:=I 0 paMP (N 1 1 1 89 pb);let j:=J 0 paMO i;let k:=I 0 paMR (N 1 1 1 91 pb);let l:=J 0 paMQ k;let m:=K 0 j l;let n:=I 0 m (N 1 2 0 89 (U ph));let o:=J 0 n (N 1 0 3 89 (U (V pnP)));let p:=I 0 paMT (N 1 1 1 93 pa);let q:=J 0 paMS p;let r:=I 0 paMW (N 1 1 1 96 pa);let s:=K 0 paMV r;let t:=J 0 paMU s;let u:=K 0 q t;let v:=I 0 u (N 1 2 0 93 pab);let w:=J 0 v (N 1 0 3 93 (U pdA));K 0 o w
abbrev pTE:=A 1 puU pon
abbrev parC:=let i:=A 0 pbe pbe;C 1 i pd0
abbrev pTF:=A 1 pTE parC
abbrev pTG:=A 1 pj9 ppl
abbrev parD:=B 1 pCP pCP
abbrev parE:=A 2 pPo parD
abbrev pTH:=A 0 paq pbJ
abbrev parF:=A 0 pjc pgc
abbrev pTI:=A 1 pTH parF
abbrev paMY:=let i:=I 2 paMN (N 1 5 0 81 parB);let j:=J 3 i (N 1 0 7 81 (U (V pkr)));let k:=I 2 paMX (N 1 5 0 89 pRm);let l:=J 3 k (N 1 0 7 89 (U (V pTF)));let m:=K 5 j l;let n:=A 2 pfo pTG;let o:=A 3 n parE;let p:=A 2 pfu pAq;let q:=A 2 pDk pTI;let r:=A 3 p q;let s:=A 6 o r;let t:=I 12 m (N 1 10 0 81 s);J 23 t (N 1 0 15 81 (U (V parz)))
abbrev parG:=D 2 pRQ pfI
abbrev pD6:=B 0 poF pos
abbrev parH:=let i:=B 5 parG parG;let j:=A 2 pkx ptp;let k:=D 3 p1B j;let l:=A 0 puf pD6;let m:=D 2 pmo l;let n:=B 5 k m;A 11 i n
abbrev parI:=A 2 parn pfH
abbrev parJ:=A 0 peL pbz
abbrev parK:=A 1 parJ pgC
abbrev parL:=A 2 pS6 parK
abbrev pTJ:=A 1 parJ pfv
abbrev parM:=A 2 pDd pTJ
abbrev paMZ:=let i:=A 1 pan2 pSi;let j:=A 3 pTk i;let k:=A 6 parI j;let l:=A 3 parL parL;let m:=A 6 parw l;let n:=A 12 k m;let o:=A 2 paqc poO;let p:=A 5 parr o;let q:=A 3 pmj pmj;let r:=A 3 parM parM;let s:=A 6 q r;let t:=A 12 p s;A 22 n t
lemma paM0:M 1 2 2 0 0 0 0 1 0 0 98:=P (by decide)
lemma paM1:M 1 2 2 0 0 0 0 1 0 0 100:=P (by decide)
lemma paM2:M 2 1 2 0 0 0 1 1 0 0 102:=Q (by decide)
lemma paM3:M 1 2 2 0 0 0 1 1 0 1 102:=P (by decide)
lemma paM4:M 2 1 2 0 0 0 1 1 0 0 104:=Q (by decide)
lemma paM5:M 1 2 2 0 0 0 1 1 0 1 104:=P (by decide)
abbrev paM6:=let i:=I 0 paM0 (N 1 1 0 98 pa);let j:=I 0 paM1 (N 1 1 0 100 pa);let k:=K 0 i j;let l:=J 0 k (N 1 0 2 98 (U pai));let m:=I 0 l (N 1 2 0 98 pI);let n:=J 0 m (N 1 0 4 98 (U (V p4)));let o:=I 0 paM3 (N 1 1 1 102 pa);let p:=J 0 paM2 o;let q:=I 0 paM5 (N 1 1 1 104 pa);let r:=J 0 paM4 q;let s:=K 0 p r;let t:=I 0 s (N 1 2 0 102 ph);let u:=J 1 t (N 1 0 3 102 (U (V pz)));K 1 n u
lemma paM7:M 2 1 2 0 0 0 1 1 0 0 106:=Q (by decide)
lemma paM8:M 1 2 2 0 2 0 0 1 0 1 106:=P (by decide)
lemma paM9:M 2 1 2 0 0 0 1 1 0 0 108:=Q (by decide)
lemma paNa:M 1 2 2 0 2 0 0 1 0 1 108:=P (by decide)
lemma paNb:M 2 1 2 0 0 2 0 1 0 0 110:=Q (by decide)
lemma paNc:M 2 1 2 0 0 2 0 1 0 1 110:=Q (by decide)
lemma paNd:M 2 1 2 0 0 2 0 1 0 0 112:=Q (by decide)
lemma paNe:M 2 1 2 0 0 2 0 1 0 1 112:=Q (by decide)
abbrev paNf:=let i:=I 0 paM8 (N 1 1 1 106 pb);let j:=J 0 paM7 i;let k:=I 0 paNa (N 1 1 1 108 pb);let l:=J 0 paM9 k;let m:=K 0 j l;let n:=I 0 m (N 1 2 0 106 (U ph));let o:=J 0 n (N 1 0 3 106 (U (V phD)));let p:=J 0 paNc (N 1 0 2 110 (U (V pb)));let q:=J 0 paNb p;let r:=J 0 paNe (N 1 0 2 112 (U (V pb)));let s:=J 0 paNd r;let t:=K 0 q s;let u:=I 0 t (N 1 2 0 110 pm);let v:=J 0 u (N 1 0 3 110 (U (V pcd)));K 0 o v
abbrev parN:=A 0 pMr pfl
abbrev parO:=let i:=G 0 piG pjd;let j:=G 0 pgi pgi;let k:=F 0 i j;let l:=C 0 pama k;D 1 pCZ l
abbrev paNg:=let i:=I 1 paM6 (N 1 5 0 98 pcV);let j:=J 2 i (N 1 0 7 98 (U (V poM)));let k:=I 2 paNf (N 1 5 0 106 parB);let l:=J 2 k (N 1 0 7 106 (U (V pRe)));let m:=K 4 j l;let n:=A 1 poK parN;let o:=A 2 n paro;let p:=A 4 para o;let q:=I 9 m (N 1 10 0 98 p);let r:=B 3 parO parO;let s:=A 4 paqv pae9;let t:=A 2 pQ1 pD1;let u:=D 3 s t;let v:=A 2 pOA parq;let w:=D 3 pmo v;let x:=B 6 u w;let y:=A 13 r x;J 19 q (N 1 0 15 98 (U (V y)))
lemma paNh:M 2 1 2 0 0 2 0 1 0 0 114:=Q (by decide)
lemma paNi:M 2 1 2 0 0 2 0 1 0 1 114:=Q (by decide)
lemma paNj:M 2 1 2 0 0 2 0 1 0 0 116:=Q (by decide)
lemma paNk:M 2 1 2 0 0 2 0 1 0 1 116:=Q (by decide)
lemma paNl:M 2 1 2 0 0 2 0 1 0 0 118:=Q (by decide)
lemma paNm:M 2 1 2 0 0 2 0 1 0 1 118:=Q (by decide)
lemma paNn:M 2 1 2 0 0 2 0 1 0 0 120:=Q (by decide)
lemma paNo:M 2 1 2 0 0 2 0 1 0 1 120:=Q (by decide)
abbrev paNp:=let i:=J 0 paNi (N 1 0 2 114 (U (V pb)));let j:=J 0 paNh i;let k:=J 0 paNk (N 1 0 2 116 (U (V pb)));let l:=J 0 paNj k;let m:=K 0 j l;let n:=I 0 m (N 1 2 0 114 pZ);let o:=J 1 n (N 1 0 3 114 (U (V pC)));let p:=J 0 paNm (N 1 0 2 118 (U (V pb)));let q:=J 0 paNl p;let r:=J 0 paNo (N 1 0 2 120 (U (V pb)));let s:=J 0 paNn r;let t:=K 0 q s;let u:=I 0 t (N 1 2 0 118 pZ);let v:=J 1 u (N 1 0 3 118 (U (V pC)));K 1 o v
lemma paNq:M 2 1 2 0 0 0 1 1 0 0 122:=Q (by decide)
lemma paNr:M 1 2 2 0 2 0 0 1 0 1 122:=P (by decide)
lemma paNs:M 2 1 2 0 0 0 1 1 0 0 124:=Q (by decide)
lemma paNt:M 1 2 2 0 2 0 0 1 0 1 124:=P (by decide)
lemma paNu:M 1 2 2 0 0 0 0 1 0 0 126:=P (by decide)
lemma paNv:M 5 5 1 0 1 0 18 1 0 0 128:=R (by decide)
lemma paNw:M 5 5 1 0 1 0 18 1 0 0 129:=R (by decide)
lemma paNx:M 5 5 1 0 0 1 18 1 0 0 130:=R (by decide)
abbrev paNy:=let i:=I 0 paNr (N 1 1 1 122 pb);let j:=J 0 paNq i;let k:=I 0 paNt (N 1 1 1 124 pb);let l:=J 0 paNs k;let m:=K 0 j l;let n:=I 0 m (N 1 2 0 122 (U ph));let o:=J 0 n (N 1 0 3 122 (U (V pnP)));let p:=I 0 paNu (N 1 1 0 126 pa);let q:=J 0 p (N 1 0 2 126 (V pg));let r:=I 0 q (N 1 2 0 126 (V (U pGP)));let s:=K 0 paNw paNx;let t:=K 0 paNv s;let u:=K 0 r t;let v:=J 1 u (N 1 0 5 126 (U pMa));K 1 o v
abbrev parP:=A 0 prP pbj
abbrev parQ:=A 0 pM9 pnG
abbrev parR:=A 1 parP parQ
abbrev paNz:=let i:=I 1 paNp (N 1 5 0 114 pcB);let j:=G 2 phL pRS;let k:=A 1 j paq8;let l:=J 3 i (N 1 0 7 114 (U (V k)));let m:=E 0 pbd pGb;let n:=C 0 pbe ptK;let o:=B 0 m n;let p:=I 0 paNy (N 1 5 0 122 o);let q:=A 1 puG puG;let r:=J 2 p (N 1 0 7 122 (U (V q)));let s:=K 3 l r;let t:=C 0 peu pcW;let u:=C 0 t ptn;let v:=A 1 u pTD;let w:=A 3 v pmm;let x:=A 2 pfK parR;let y:=A 3 pte x;let z:=A 5 w y;I 10 s (N 1 10 0 114 z)
abbrev pTK:=A 0 ph6 pal
abbrev parS:=A 1 pTK pfb
abbrev parT:=D 3 pD5 pD5
abbrev pTL:=B 0 pDN pS3
abbrev pTM:=let i:=A 0 puF pTL;let j:=A 1 pfC pD3;D 1 i j
abbrev parU:=A 1 pQw pan5
abbrev pTN:=D 0 pdD pdD
abbrev phT:=D 0 poR pbv
abbrev pTO:=B 0 phT pDi
abbrev paNA:=let i:=D 3 pD4 pD4;let j:=B 6 i parT;let k:=B 3 pTM pTM;let l:=A 6 j k;let m:=D 3 parU parU;let n:=B 6 parT m;let o:=B 1 pd4 pd4;let p:=B 0 pS3 pTN;let q:=A 0 o p;let r:=A 1 pow pTO;let s:=D 1 q r;let t:=B 3 pTM s;let u:=A 6 n t;A 18 l u
abbrev parV:=A 0 pul poW
abbrev pTP:=A 1 pxD ptZ
abbrev pTQ:=A 2 pfK pTP
abbrev parW:=A 1 p5Y pfb
abbrev paNB:=let i:=A 2 pD5 palX;let j:=A 2 puy panm;let k:=A 5 i j;let l:=A 2 parj parV;let m:=A 3 pTQ pTQ;let n:=A 6 l m;let o:=A 11 k n;let p:=A 2 pD4 pC8;let q:=A 2 puy paoT;let r:=A 5 p q;let s:=A 2 parh parV;let t:=A 2 pSi parW;let u:=A 3 pTQ t;let v:=A 6 s u;let w:=A 11 r v;A 21 o w
abbrev paNC:=let i:=A 2 palG panw;let j:=A 5 parI i;let k:=A 0 poJ pD6;let l:=A 2 pD0 k;let m:=A 2 pxX parS;let n:=A 1 pS6 pGq;let o:=A 2 m n;let p:=A 5 l o;let q:=A 10 j p;let r:=J 20 paNz (N 1 0 15 114 (U (V q)));let s:=K 39 paNg r;let t:=A 42 paNA paNB;J 78 s (N 1 0 31 98 t)
abbrev paND:=let i:=D 3 pmo pmo;let j:=D 2 parb pFa;let k:=B 5 i j;let l:=I 11 paK5 (N 1 10 15 0 k);let m:=J 21 paKU l;let n:=K 41 m paLm;let o:=J 42 paLy paLJ;let p:=J 85 n o;let q:=K 163 p paMm;let r:=K 45 paME paMY;let s:=A 21 parH parH;let t:=A 45 s paMZ;let u:=J 87 r (N 1 0 31 65 t);let v:=K 153 u paNC;K 327 q v
lemma paNE:M 1 3 4 0 2 2 0 0 0 0 0:=P (by decide)
lemma paNF:M 1 3 2 0 2 0 1 0 3 0 0:=P (by decide)
lemma paNG:M 2 1 2 0 1 0 0 0 4 0 0:=Q (by decide)
lemma paNH:M 1 2 2 0 1 0 1 0 4 1 0:=P (by decide)
lemma paNI:M 1 2 2 0 1 0 1 0 5 1 0:=P (by decide)
lemma paNJ:M 3 1 4 0 1 6 0 0 6 0 0:=Q (by decide)
lemma paNK:M 1 2 2 0 1 0 1 0 6 1 0:=P (by decide)
lemma paNL:M 2 1 2 0 0 2 0 0 7 1 0:=Q (by decide)
lemma paNM:M 3 2 1 0 0 0 3 0 9 0 0:=R (by decide)
lemma paNN:M 3 2 1 0 0 0 3 0 9 0 1:=R (by decide)
abbrev paNO:=let i:=J 0 p3A (N 0 1 2 0 (U pa));let j:=K 0 i (N 0 1 0 2 (V pg));let k:=I 0 paNE j;let l:=I 0 paNH paNI;let m:=J 0 paNG l;let n:=I 0 paNF m;let o:=K 0 n (N 0 3 0 2 (V (U pH)));let p:=I 0 k o;let q:=J 1 p (N 0 0 3 0 (U (V ph6)));let r:=K 0 q (N 0 0 0 4 (V (U peM)));let s:=J 1 paNL (N 0 7 2 0 (U pE4));let t:=I 1 paNK s;let u:=K 0 t (N 0 6 1 2 (U (V (U pg))));let v:=J 1 paNJ u;let w:=K 0 paNM paNN;let x:=J 0 w (N 0 9 2 0 (U (V pc0)));let y:=K 0 x (N 0 9 0 2 (U (V (U po))));let z:=I 0 v y;let q18:=J 0 z (N 0 6 3 0 (U (V peQ)));let q19:=K 0 q18 (N 0 6 0 4 (V (U pjX)));I 1 r q19
abbrev pD7:=A 1 poN poN
abbrev pD8:=B 0 poF poF
abbrev parX:=A 4 pD8 pGI
lemma paNP:M 1 3 2 0 2 0 1 0 12 0 0:=P (by decide)
lemma paNQ:M 2 1 2 0 1 0 0 0 13 0 0:=Q (by decide)
lemma paNR:M 1 2 2 0 1 0 1 0 13 1 0:=P (by decide)
lemma paNS:M 1 2 2 0 1 0 1 0 14 1 0:=P (by decide)
lemma paNT:M 1 3 2 0 2 0 1 0 15 0 0:=P (by decide)
lemma paNU:M 2 1 2 0 1 0 0 0 16 0 0:=Q (by decide)
lemma paNV:M 1 2 2 0 1 0 1 0 16 1 0:=P (by decide)
lemma paNW:M 1 2 2 0 1 0 1 0 17 1 0:=P (by decide)
lemma paNX:M 1 3 2 0 2 0 1 0 18 0 0:=P (by decide)
lemma paNY:M 2 1 2 0 1 0 0 0 19 0 0:=Q (by decide)
lemma paNZ:M 1 2 2 0 1 0 1 0 19 1 0:=P (by decide)
lemma paN0:M 1 2 2 0 1 0 1 0 20 1 0:=P (by decide)
lemma paN1:M 2 2 1 0 0 0 2 0 21 0 0:=R (by decide)
lemma paN2:M 2 2 1 0 0 0 2 0 21 0 1:=R (by decide)
lemma paN3:M 2 1 2 0 0 2 0 0 23 0 0:=Q (by decide)
lemma paN4:M 2 1 2 0 0 2 0 0 23 1 0:=Q (by decide)
abbrev paN5:=let i:=I 0 paNZ paN0;let j:=J 0 paNY i;let k:=I 0 paNX j;let l:=K 0 k (N 0 18 0 2 (V (U pH)));let m:=K 0 paN1 paN2;let n:=J 0 m (N 0 21 2 0 (U pa));let o:=K 0 n (N 0 21 0 2 (V pg));let p:=J 0 paN4 (N 0 23 2 0 (U pb));let q:=J 0 paN3 p;let r:=K 0 q (N 0 23 0 2 (V (U pe)));let s:=I 0 o r;let t:=I 0 l s;K 0 t (N 0 18 0 4 (U (V pnw)))
abbrev pkR:=C 0 pbn pah
abbrev paN6:=let i:=I 0 paNR paNS;let j:=J 0 paNQ i;let k:=I 0 paNP j;let l:=K 0 k (N 0 12 0 2 (V (U pi)));let m:=I 0 paNV paNW;let n:=J 0 paNU m;let o:=I 0 paNT n;let p:=K 0 o (N 0 15 0 2 (V (U pi)));let q:=I 0 l p;let r:=J 1 q (N 0 12 3 0 (U (V pdm)));let s:=K 0 r (N 0 12 0 4 (V (U pmt)));let t:=J 1 paN5 (N 0 18 3 0 (U pkR));I 1 s t
abbrev parY:=D 0 pt pr
abbrev pD9:=A 0 ppT pjX
abbrev pTR:=let i:=D 0 pnw pnw;B 1 i pkv
abbrev parZ:=B 0 phN pDz
abbrev par0:=A 1 pmx parZ
abbrev paN7:=let i:=J 2 paNO (N 0 0 7 0 (U (V pD7)));let j:=A 0 pMY pjB;let k:=A 1 j pMC;let l:=A 4 k parX;let m:=K 6 i (N 0 0 0 8 (V (U l)));let n:=B 1 pHJ pHJ;let o:=D 0 parY parY;let p:=D 0 pil pcc;let q:=B 1 p pnu;let r:=A 0 q paf2;let s:=B 1 o r;let t:=A 1 n s;let u:=J 3 paN6 (N 0 12 7 0 (U (V t)));let v:=A 1 pD9 pTR;let w:=A 3 v par0;let x:=K 5 u (N 0 12 0 8 (V (U w)));I 10 m x
abbrev par1:=A 1 phM phM
abbrev pTS:=D 2 par1 par1
abbrev pTT:=D 0 p2 paM
abbrev pTU:=B 0 pl0 pTT
abbrev par2:=C 1 plx pcQ
abbrev pTV:=D 0 pbm pes
abbrev pTW:=let i:=B 0 pkz pTV;A 1 pDx i
abbrev par3:=let i:=B 2 par2 par2;let j:=A 4 pTU i;D 3 j pTW
abbrev pTX:=D 1 pel pdN
abbrev pTY:=let i:=A 0 pnR pnR;let j:=A 0 pnU i;let k:=B 2 pTX pTX;let l:=A 4 pBp k;A 4 j l
abbrev par4:=B 0 pkH pRZ
abbrev pTZ:=D 0 pPC pcX
abbrev paN8:=let i:=B 1 paly pkB;let j:=C 1 pM1 i;let k:=A 1 pDx par4;let l:=A 3 j k;let m:=B 1 pY9 palT;let n:=C 1 pw9 m;let o:=D 0 psM pdD;let p:=B 1 pafK o;let q:=H 0 pFE plL;let r:=B 0 pTZ q;let s:=A 1 p r;let t:=A 3 n s;A 5 l t
abbrev pEa:=H 2 pby pog
abbrev pT0:=B 0 poU poU
abbrev par5:=A 4 poW paeP
abbrev pT1:=B 1 pDy peY
abbrev par6:=B 0 pCs pRZ
abbrev pEb:=D 0 pcQ pes
abbrev par7:=let i:=D 0 pnu pabo;B 1 i pEb
abbrev par8:=B 1 pkz pkz
abbrev par9:=A 2 poW par8
abbrev paN9:=let i:=A 0 pT0 pwM;let j:=C 0 pEa i;let k:=A 2 ptp ptp;let l:=D 4 j k;let m:=A 1 pkL pCa;let n:=D 4 m par5;let o:=B 6 l n;let p:=A 1 pT1 par6;let q:=B 0 pBd pBd;let r:=A 2 q par7;let s:=D 2 p r;let t:=D 2 par9 par9;let u:=B 4 s t;A 9 o u
lemma paOa:M 3 2 1 0 0 0 3 0 25 0 0:=R (by decide)
lemma paOb:M 3 2 1 0 0 0 3 0 25 0 1:=R (by decide)
lemma paOc:M 1 3 2 0 2 0 1 0 28 0 0:=P (by decide)
lemma paOd:M 2 1 2 0 1 0 0 0 29 0 0:=Q (by decide)
lemma paOe:M 1 2 2 0 1 0 1 0 29 1 0:=P (by decide)
lemma paOf:M 3 2 1 0 0 0 3 0 31 0 0:=R (by decide)
lemma paOg:M 3 2 1 0 0 0 3 0 31 0 1:=R (by decide)
lemma paOh:M 3 2 1 0 0 0 3 0 34 0 0:=R (by decide)
lemma paOi:M 3 2 1 0 0 0 3 0 34 0 1:=R (by decide)
abbrev paOj:=let i:=K 0 paOa paOb;let j:=J 0 i (N 0 25 2 0 (U (V pc0)));let k:=K 0 j (N 0 25 0 2 (U (V (U po))));let l:=I 0 paOe p38;let m:=J 0 paOd l;let n:=I 0 paOc m;let o:=K 0 n (N 0 28 0 2 (V (U pH)));let p:=I 0 k o;let q:=J 1 p (N 0 25 3 0 (U (V pfg)));let r:=K 0 q (N 0 25 0 4 (V (U piL)));let s:=K 0 paOf paOg;let t:=J 0 s (N 0 31 2 0 (U (V pc0)));let u:=K 0 t (N 0 31 0 2 (U (V (U po))));let v:=K 0 paOh paOi;let w:=J 0 v (N 0 34 2 0 (U (V pc0)));let x:=K 0 w (N 0 34 0 2 (U (V (U po))));let y:=I 0 u x;let z:=J 0 y (N 0 31 3 0 (U (V pad3)));let q18:=K 0 z (N 0 31 0 4 (V (U pjB)));I 0 r q18
abbrev pT2:=B 0 pang ptu
abbrev pasa:=D 1 p3 pbK
abbrev pasb:=B 2 pasa pasa
lemma paOk:M 3 2 1 0 0 0 3 0 37 0 0:=R (by decide)
lemma paOl:M 3 2 1 0 0 0 3 0 37 0 1:=R (by decide)
lemma paOm:M 1 3 2 0 2 0 1 0 40 0 0:=P (by decide)
lemma paOn:M 2 1 2 0 1 0 0 0 41 0 0:=Q (by decide)
lemma paOo:M 1 2 2 0 1 0 1 0 41 1 0:=P (by decide)
lemma paOp:M 1 2 2 0 1 0 1 0 42 1 0:=P (by decide)
lemma paOq:M 1 3 2 0 2 0 1 0 43 0 0:=P (by decide)
lemma paOr:M 2 1 2 0 1 0 0 0 44 0 0:=Q (by decide)
lemma paOs:M 1 2 2 0 1 0 1 0 44 1 0:=P (by decide)
lemma paOt:M 1 2 2 0 1 0 1 0 45 1 0:=P (by decide)
lemma paOu:M 2 1 2 0 1 0 0 0 46 0 0:=Q (by decide)
lemma paOv:M 1 2 2 0 1 0 1 0 46 1 0:=P (by decide)
lemma paOw:M 1 2 2 0 1 0 1 0 47 1 0:=P (by decide)
lemma paOx:M 2 1 2 0 1 0 0 0 48 0 0:=Q (by decide)
lemma paOy:M 1 2 2 0 1 0 1 0 48 1 0:=P (by decide)
lemma paOz:M 1 2 2 0 1 0 1 0 49 1 0:=P (by decide)
abbrev paOA:=let i:=I 0 paOs paOt;let j:=J 0 paOr i;let k:=I 0 paOq j;let l:=K 0 k (N 0 43 0 2 (V (U pi)));let m:=I 0 paOv paOw;let n:=J 0 paOu m;let o:=K 0 n (N 0 46 0 2 (V pe));let p:=I 0 paOy paOz;let q:=J 0 paOx p;let r:=K 0 q (N 0 48 0 2 (V pe));let s:=I 0 o r;let t:=I 0 l s;K 0 t (N 0 43 0 4 (U (V paaX)))
abbrev pasc:=B 0 pkG pIx
abbrev paOB:=let i:=K 0 paOk paOl;let j:=J 0 i (N 0 37 2 0 (U (V pc0)));let k:=K 0 j (N 0 37 0 2 (U (V (U po))));let l:=I 0 paOo paOp;let m:=J 0 paOn l;let n:=I 0 paOm m;let o:=K 0 n (N 0 40 0 2 (V (U pH)));let p:=I 0 k o;let q:=J 1 p (N 0 37 3 0 (U (V peC)));let r:=K 0 q (N 0 37 0 4 (V (U pnk)));let s:=J 1 paOA (N 0 43 3 0 (U pxb));let t:=I 1 r s;let u:=A 1 ph1 pasc;J 3 t (N 0 37 7 0 (U (V u)))
abbrev puY:=D 0 pcT pht
abbrev pasd:=B 0 puY pSz
abbrev puZ:=A 1 ps7 pasd
abbrev pEc:=A 1 phM pkL
abbrev pase:=D 2 pEc pEc
abbrev pT3:=D 1 pl8 pkp
abbrev pasf:=B 2 pT3 pT3
abbrev pT4:=A 4 pT2 pasf
abbrev pasg:=A 1 pmx pD3
abbrev pash:=let i:=C 1 pcT pcY;B 2 pT3 i
abbrev paOC:=let i:=J 4 paOj (N 0 25 7 0 (U (V par5)));let j:=A 0 pfl pfl;let k:=A 0 pxq j;let l:=A 4 pT2 pasb;let m:=A 4 k l;let n:=K 5 i (N 0 25 0 8 (V (U m)));let o:=C 1 ptd pTR;let p:=A 3 o puZ;let q:=K 5 paOB (N 0 37 0 8 (V (U p)));let r:=I 10 n q;let s:=B 4 pase pase;let t:=D 3 pT4 pasg;let u:=A 4 pBp pash;let v:=A 1 pCQ pTO;let w:=D 3 u v;let x:=B 7 t w;let y:=A 14 s x;J 22 r (N 0 25 15 0 (U (V y)))
abbrev pasi:=D 0 pZ pau
abbrev pasj:=let i:=D 0 pasi pasi;let j:=B 1 i pFT;let k:=C 1 psW j;let l:=D 0 poo poo;let m:=B 0 pEb l;let n:=A 1 pBf m;A 3 k n
abbrev pT5:=B 0 ptJ poU
abbrev pT6:=let i:=B 0 poV poV;A 0 i pT5
abbrev pT7:=let i:=C 0 pEa pT6;let j:=B 2 pNA pNA;let k:=A 4 poW j;D 4 i k
abbrev pask:=A 2 pOj par8
abbrev pasl:=let i:=A 1 puP par6;let j:=A 2 pTL par7;let k:=D 2 i j;let l:=D 2 pask pask;B 4 k l
abbrev paOD:=let i:=B 4 pTS pTS;let j:=B 7 par3 par3;let k:=A 14 i j;let l:=J 22 paN7 (N 0 0 15 0 (U (V k)));let m:=A 0 pBe paaW;let n:=A 2 pD1 pD1;let o:=A 4 m n;let p:=A 5 o pTY;let q:=A 10 p paN8;let r:=A 21 q paN9;let s:=K 41 l (N 0 0 0 16 (V (U r)));let t:=A 5 pTY pTY;let u:=A 5 pasj pasj;let v:=A 10 t u;let w:=B 6 pT7 pT7;let x:=A 9 w pasl;let y:=A 21 v x;let z:=K 41 paOC (N 0 25 0 16 (V (U y)));I 83 s z
abbrev pasm:=C 0 pEa pagV
abbrev pasn:=let i:=A 1 pCa paoy;D 2 pasm i
abbrev paso:=let i:=D 0 ppV pzV;let j:=B 1 i pQB;A 1 pT1 j
abbrev pasp:=let i:=B 4 pasn pasn;let j:=D 3 paso paso;let k:=D 3 pTW pTW;let l:=B 6 j k;A 12 i l
abbrev poX:=G 2 puM pot
abbrev pasq:=F 0 poL pd5
abbrev pasr:=C 0 poX pasq
abbrev pT8:=A 1 pkL pkL
abbrev pass:=D 2 pasr pT8
abbrev past:=let i:=B 0 pkv pCF;let j:=A 1 pmn i;let k:=B 0 puo pDM;let l:=A 1 pnY k;D 3 j l
abbrev pasu:=B 2 pdY phQ
abbrev pasv:=let i:=B 1 pt2 puY;A 2 poW i
abbrev pasw:=B 1 phN phN
abbrev paOE:=let i:=C 0 pasu pCE;let j:=D 4 i pBl;let k:=A 1 pRo pamm;let l:=D 4 k pNy;let m:=B 6 j l;let n:=D 2 pasv pasv;let o:=A 2 pOy pasw;let p:=B 0 pgi pme;let q:=B 0 piG piG;let r:=B 0 p q;let s:=C 0 pOA r;let t:=D 1 o s;let u:=B 3 n t;A 7 m u
abbrev pasx:=C 0 pasu paru
abbrev pasy:=D 2 pEc pasx
abbrev pu0:=A 4 pD8 pasf
abbrev pasz:=let i:=B 0 pos pos;A 4 i pash
abbrev pasA:=let i:=B 4 pasy pasy;let j:=D 4 pu0 pu0;let k:=D 4 pasz pasz;let l:=B 8 j k;A 16 i l
abbrev pasB:=C 0 poX pT6
abbrev pT9:=D 2 pasB pasB
abbrev pasC:=let i:=D 2 pD7 pD7;B 4 i pT9
abbrev pUa:=B 0 px5 pua
abbrev pEd:=D 1 plx pub
abbrev pasD:=B 2 pEd pEd
abbrev pUb:=A 4 pUa pasD
abbrev pasE:=D 4 pUb pUb
abbrev pasF:=A 4 pOj paft
abbrev paOF:=let i:=D 24 pasA pasA;let j:=B 8 pasE pasE;let k:=A 16 pasC j;let l:=D 4 pasx pasF;let m:=B 6 pT7 l;let n:=D 3 puZ puZ;let o:=A 1 puP parZ;let p:=B 1 puo puo;let q:=A 2 pTL p;let r:=D 2 o q;let s:=B 5 n r;let t:=A 11 m s;let u:=D 23 k t;B 47 i u
abbrev pasG:=A 1 parN ppn
abbrev pUc:=B 0 pqN pqN
abbrev pUd:=D 1 pel pel
abbrev pasH:=B 2 pw2 pUd
abbrev pasI:=A 4 pUc pasH
abbrev pasJ:=D 0 pt p0
abbrev pasK:=B 1 pjZ pjj
abbrev paOG:=let i:=O 0 pb5 pG;let j:=D 0 pasJ i;let k:=B 1 j pQB;let l:=C 1 pwz k;let m:=B 1 plq plq;let n:=D 1 pbD piw;let o:=D 0 n pasJ;let p:=D 0 pgG pcu;let q:=B 0 p p8L;let r:=B 0 o q;let s:=A 1 m r;let t:=A 3 l s;let u:=A 1 pasK pasK;let v:=C 2 pD9 u;let w:=A 4 v pT4;A 7 t w
abbrev pasL:=A 4 pTU pasH
abbrev pasM:=B 1 plY peV
abbrev pasN:=let i:=A 3 pasM pasM;D 6 pasL i
abbrev poY:=D 1 pcT pcT
abbrev pasO:=let i:=B 1 pEd pkG;A 3 pD2 i
abbrev paOH:=let i:=A 4 pasG pasI;let j:=A 4 p9s p2A;let k:=A 6 i j;let l:=A 12 k paOG;let m:=B 10 pasN pasN;let n:=B 1 pjW pjW;let o:=A 2 pFD n;let p:=B 1 poY poq;let q:=A 3 puV p;let r:=D 5 o q;let s:=D 5 pasO pasO;let t:=B 10 r s;let u:=A 21 m t;A 41 l u
abbrev pasP:=A 1 pMV pMV
abbrev pasQ:=A 2 pTP parR
abbrev pasR:=B 1 pnw pbn
abbrev pUe:=A 2 pTJ pRG
abbrev pasS:=A 1 pDb poN
abbrev pasT:=A 2 puV pml
abbrev pasU:=A 0 pdm pb0
abbrev pasV:=A 1 pcn pcn
abbrev pasW:=let i:=A 0 piX par;A 1 i pCl
abbrev pasX:=A 0 phl phl
abbrev pasY:=let i:=A 4 pasS pasT;let j:=A 2 pasU pasV;let k:=A 2 j pasW;let l:=A 0 pbz pbz;let m:=A 1 l pgy;let n:=A 1 pasX paqt;let o:=A 1 m n;let p:=A 2 k o;let q:=A 7 i p;let r:=B 1 poP poP;let s:=A 1 r pTO;let t:=A 3 pUb s;let u:=A 4 pUe pUe;let v:=A 8 t u;A 15 q v
abbrev paOI:=let i:=A 4 pasP parX;let j:=A 4 pNX pasQ;let k:=A 6 i j;let l:=H 1 pzV poR;let m:=A 1 l pasR;let n:=C 2 pkf m;let o:=A 4 n pu0;let p:=A 2 pnt pabN;let q:=A 4 p pUe;let r:=A 7 o q;let s:=A 14 k r;let t:=A 28 s pasY;A 54 paOH t
abbrev pasZ:=A 2 puX puX
abbrev pas0:=A 4 pasG pasZ
abbrev pas1:=B 1 pB7 pkp
abbrev pUf:=D 1 pn8 pn8
abbrev pas2:=let i:=A 1 pbn pbn;B 2 pUf i
abbrev pUg:=let i:=B 0 ppy ppy;A 4 i pas2
abbrev pas3:=let i:=A 1 pas1 pas1;let j:=A 2 pTD i;A 4 j pUg
abbrev pas4:=A 1 pDY pDY
abbrev pas5:=A 0 pDT pT6
abbrev pas6:=B 2 pUf pUf
abbrev pas7:=let i:=B 0 plc plc;A 4 i pas6
abbrev pEe:=let i:=A 0 pal pal;A 1 i pfv
abbrev pUh:=B 1 pAy pcQ
abbrev pUi:=D 1 pcQ pcQ
abbrev pas8:=let i:=D 1 pnu pnu;B 2 i pUi
abbrev pas9:=let i:=D 1 pAy pMh;let j:=A 1 pa0 pb3;let k:=D 1 poo j;B 1 i k
abbrev pata:=A 0 pcQ pcU
abbrev pUj:=let i:=A 0 pj2 psE;A 1 pata i
abbrev patb:=A 2 pasW pUj
abbrev paOJ:=let i:=A 2 puV puV;let j:=A 4 pasP i;let k:=A 2 pnT pnT;let l:=A 1 pEe pEe;let m:=A 2 k l;let n:=A 6 j m;let o:=A 1 pUh pUh;let p:=C 2 ptd o;let q:=B 0 pDN pDN;let r:=A 4 q pas8;let s:=A 4 p r;let t:=A 2 pap3 pas9;let u:=A 4 t patb;let v:=A 7 s u;A 14 n v
abbrev patc:=let i:=A 1 pfd pbg;A 2 pTH i
abbrev patd:=A 0 pba pba
abbrev pate:=A 0 par par
abbrev patf:=A 0 pbn pci
abbrev patg:=A 1 patf pBW
abbrev paOK:=let i:=A 2 pDx ps7;let j:=A 4 pEc i;let k:=A 1 parx pCr;let l:=A 2 patc k;let m:=A 0 p2 p2;let n:=A 1 m ptZ;let o:=A 1 patd parQ;let p:=A 1 n o;let q:=A 2 l p;let r:=A 7 j q;let s:=A 1 pQ2 par4;let t:=A 3 pT4 s;let u:=A 1 pate pCr;let v:=A 2 u patg;let w:=A 3 patb v;let x:=A 7 t w;A 14 r x
abbrev paOL:=let i:=A 6 pas0 pas0;let j:=A 7 pas3 pas3;let k:=A 14 i j;let l:=D 2 pas4 pas4;let m:=D 2 pas5 pas5;let n:=B 4 l m;let o:=D 4 pas7 pas7;let p:=D 4 pUg pUg;let q:=B 8 o p;let r:=A 16 n q;let s:=A 24 k r;let t:=A 27 paOJ paOK;A 53 s t
abbrev path:=B 0 pkY pey
abbrev pEf:=L 2 py piH
abbrev pEg:=A 4 pTU pas2
abbrev pati:=D 1 pl8 pl8
abbrev pEh:=A 1 puX pD3
abbrev patj:=let i:=A 1 path path;let j:=D 4 i pasZ;let k:=G 2 pCv pEf;let l:=A 0 k pS4;let m:=D 4 l pasI;let n:=B 6 j m;let o:=D 4 pEg pEg;let p:=B 0 pey pey;let q:=B 2 pati pati;let r:=A 4 p q;let s:=D 3 r pEh;let t:=B 7 o s;A 15 n t
abbrev pUk:=let i:=A 1 pary paqt;A 2 pTz i
abbrev pu1:=D 1 pbn pbn
abbrev patk:=let i:=D 1 pB3 pB3;B 2 i pu1
abbrev pUl:=D 0 pcC pht
abbrev pEi:=A 1 pxD pi2
abbrev patl:=let i:=A 0 pi5 pbm;let j:=A 0 pds pap2;let k:=A 1 i j;A 2 pEi k
abbrev paOM:=let i:=A 27 patj patj;let j:=A 2 pml pml;let k:=A 4 pD7 j;let l:=A 4 pasQ pUk;let m:=A 8 k l;let n:=A 4 pD8 patk;let o:=B 0 phN pUl;let p:=A 1 pCQ o;let q:=A 3 n p;let r:=A 4 patl patl;let s:=A 8 q r;let t:=A 15 m s;let u:=A 28 t pasY;A 57 i u
abbrev pUm:=G 2 pdB pot
abbrev pUn:=let i:=C 0 pk pec;let j:=B 0 poV i;A 0 j pT0
abbrev patm:=let i:=A 0 pUm pUn;let j:=A 2 puP pT1;D 4 i j
abbrev patn:=let i:=D 0 pch pNw;B 0 i ptc
abbrev pEj:=D 1 pn8 pRg
abbrev pUo:=let i:=B 2 pEj pEj;A 4 patn i
abbrev pato:=D 3 pu0 pEh
abbrev pUp:=D 1 poR poR
abbrev paON:=let i:=D 1 pi5 pi5;let j:=B 1 i pjW;let k:=A 3 pxJ j;let l:=D 1 pjj pjj;let m:=B 2 l poY;let n:=A 4 pT2 m;let o:=D 4 k n;let p:=B 1 pUp pjW;let q:=A 3 p0e p;let r:=B 2 poY poY;let s:=A 4 pBp r;let t:=D 4 q s;B 9 o t
abbrev patp:=let i:=B 0 pfC poy;A 0 pUm i
abbrev pUq:=A 4 pUa patk
abbrev patq:=A 0 pcT pbl
abbrev pUr:=A 0 pzr pg0
abbrev paOO:=let i:=A 3 pUq pasg;let j:=A 0 pbK paM;let k:=A 1 j pgy;let l:=A 0 pfz pty;let m:=A 1 patq l;let n:=A 2 k m;let o:=A 0 p3 ped;let p:=A 1 o pUr;let q:=A 0 pjj pbl;let r:=A 0 pfz pafG;let s:=A 1 q r;let t:=A 2 p s;let u:=A 4 n t;A 8 i u
abbrev patr:=A 0 pbj pbj
abbrev pUs:=A 1 patr pfb
abbrev pats:=let i:=A 0 pnu pcU;let j:=A 0 pMh pcN;A 1 i j
abbrev paOP:=let i:=A 1 poN palx;let j:=A 2 pml pBk;let k:=A 4 i j;let l:=A 1 pjv pzr;let m:=A 2 pTK l;let n:=A 2 m pTJ;let o:=A 1 pUs pUs;let p:=A 2 n o;let q:=A 7 k p;let r:=A 4 pUc pasD;let s:=C 0 p94 pQS;let t:=B 0 pkB s;let u:=A 1 puX t;let v:=A 3 r u;let w:=A 2 pTI pUj;let x:=A 2 parK pats;let y:=A 4 w x;let z:=A 8 v y;A 15 q z
abbrev paOQ:=let i:=B 6 patm patm;let j:=D 0 ped pch;let k:=B 0 j pl0;let l:=A 4 k pas6;let m:=D 4 l pUo;let n:=B 7 m pato;let o:=A 15 i n;let p:=B 4 pT9 pT9;let q:=A 18 p paON;let r:=A 26 o q;let s:=A 4 pD8 pasb;let t:=A 4 patp s;let u:=A 4 pUk pUk;let v:=A 8 t u;let w:=A 15 v paOO;let x:=A 28 w paOP;A 57 r x
abbrev patt:=B 2 plY plY
abbrev patu:=let i:=A 4 pD6 patt;A 4 pacn i
abbrev patv:=let i:=B 1 pjZ pcT;A 1 pasR i
abbrev pEk:=A 1 pnY pasd
abbrev patw:=let i:=B 0 pkP pkP;let j:=B 0 pkn poV;A 0 i j
abbrev patx:=let i:=C 0 poX patw;D 4 i pasT
abbrev pEl:=C 1 pbn pof
abbrev paOR:=let i:=A 6 patu patu;let j:=B 1 pafL pub;let k:=A 1 pUh j;let l:=A 2 pMC k;let m:=A 4 l pEg;let n:=C 2 ptk patv;let o:=A 3 n pEk;let p:=A 6 m o;let q:=A 13 i p;let r:=B 6 patx patx;let s:=B 2 pEj pEl;let t:=A 4 pNz s;let u:=D 4 pEg t;let v:=B 7 u pato;let w:=A 15 r v;A 27 q w
abbrev paty:=A 1 pasU ptZ
abbrev pEm:=A 1 pTK pCl
abbrev patz:=A 1 patf ps0
abbrev paOS:=let i:=A 2 pTG pTG;let j:=A 2 pD2 pD2;let k:=A 4 i j;let l:=A 2 paty paty;let m:=A 4 pAV l;let n:=A 6 k m;let o:=C 2 pafH patv;let p:=A 4 o pu0;let q:=C 2 pkd pMp;let r:=A 2 pEm patz;let s:=A 4 q r;let t:=A 8 p s;A 16 n t
abbrev patA:=let i:=B 2 pHI pHI;A 4 pUc i
abbrev patB:=A 1 ppP parF
abbrev paOT:=let i:=A 4 patA patA;let j:=A 2 patB pEm;let k:=A 1 parP pUr;let l:=A 2 pEi k;let m:=A 4 j l;let n:=A 8 i m;let o:=A 4 patn pas8;let p:=B 2 pUi pUi;let q:=A 4 pNz p;let r:=A 4 o q;let s:=A 1 pkh pkh;let t:=A 2 pB4 s;let u:=A 3 pEi t;let v:=A 1 pagF pOq;let w:=A 2 parW v;let x:=A 4 u w;let y:=A 9 r x;A 17 n y
abbrev patC:=B 0 pB6 ptc
abbrev patD:=E 0 per pl3
abbrev patE:=let i:=D 0 pafT pgV;let j:=D 0 pbl patD;let k:=B 0 i j;A 1 pBf k
abbrev paOU:=let i:=A 1 pD9 pD9;let j:=A 4 i pasF;let k:=A 0 pnU pLF;let l:=A 1 patC patC;let m:=A 2 k l;let n:=A 3 j m;let o:=C 1 pA1 pTR;let p:=A 3 o pEh;let q:=C 1 pA3 p8N;let r:=A 3 q patE;let s:=A 5 p r;let t:=A 10 n s;let u:=D 4 pasm pOf;let v:=D 4 pT8 pBl;let w:=B 6 u v;let x:=A 9 w pasl;A 21 t x
abbrev pUt:=let i:=A 1 patd pUr;A 1 pTz i
abbrev pUu:=A 0 pcR pcR
abbrev pEn:=C 0 pcT pfj
abbrev poZ:=A 1 pEn pkq
abbrev paOV:=let i:=A 1 ptd pA1;let j:=A 2 i pT8;let k:=A 3 pAT pUt;let l:=A 6 j k;let m:=A 1 pxq p8G;let n:=A 1 pmn pasc;let o:=A 3 m n;let p:=C 2 pMR pas9;let q:=A 0 pwG pnG;let r:=A 1 pUu q;let s:=A 2 r poZ;let t:=A 3 p s;let u:=A 5 o t;A 10 l u
abbrev patF:=A 1 pGJ pDb
abbrev patG:=A 1 pasX pTC
abbrev patH:=B 0 p2H poF
abbrev patI:=A 1 pate pfv
abbrev patJ:=A 2 patI pUj
abbrev patK:=A 2 patG pats
abbrev paOW:=let i:=A 2 patF patF;let j:=A 2 pxD pasV;let k:=A 2 j pEm;let l:=A 1 pGq patG;let m:=A 2 k l;let n:=A 7 i m;let o:=B 1 pkv pkv;let p:=A 2 patH o;let q:=A 2 par0 p;let r:=A 3 patJ patK;let s:=A 6 q r;let t:=A 11 n s;A 22 paOV t
abbrev pUv:=D 4 pUq pUq
abbrev patL:=let i:=B 2 phL pui;C 0 i paha
abbrev patM:=let i:=B 0 pua puN;let j:=B 2 pu1 pu1;A 4 i j
abbrev pUw:=G 0 puM puM
abbrev paOX:=let i:=G 2 phL phK;let j:=B 0 pUw pDK;let k:=A 0 i j;let l:=B 0 pTT pTT;let m:=B 2 pUd pUd;let n:=A 4 l m;let o:=A 4 k n;let p:=A 1 pIi p2i;let q:=A 1 pUu pgy;let r:=A 1 p q;let s:=A 1 patB pEe;let t:=A 3 r s;A 6 o t
abbrev patN:=let i:=A 1 pata padW;A 2 parS i
abbrev pEo:=B 0 pRR pC1
abbrev patO:=A 1 pEi pUs
abbrev patP:=B 0 pt2 pSz
abbrev paOY:=let i:=A 0 pDT pEo;let j:=A 4 i pasL;let k:=A 3 patO patO;let l:=A 6 j k;let m:=D 0 peC pch;let n:=B 1 m pkg;let o:=A 1 n patP;let p:=A 3 o pEk;let q:=A 1 pIw pTC;let r:=A 2 q pamF;let s:=A 3 patN r;let t:=A 7 p s;A 13 l t
abbrev paOZ:=let i:=B 8 pUv pUv;let j:=A 16 pasC i;let k:=D 2 patL patL;let l:=B 4 pTS k;let m:=D 4 patM patM;let n:=B 8 pUv m;let o:=A 16 l n;let p:=A 24 j o;let q:=A 3 pEk pEk;let r:=A 2 pEe patz;let s:=A 3 patN r;let t:=A 7 q s;let u:=A 13 paOX t;let v:=A 25 u paOY;A 50 p v
abbrev patQ:=D 3 pEh patE
abbrev patR:=A 1 pala patP
abbrev paO0:=let i:=B 0 ptr ptr;let j:=B 2 pOk pOk;let k:=A 4 i j;let l:=D 4 patp k;let m:=D 4 pasS pOf;let n:=B 6 l m;let o:=B 2 pDz pEj;let p:=A 2 patH o;let q:=D 2 patR p;let r:=B 5 patQ q;let s:=A 11 n r;let t:=D 4 pasr pBl;let u:=A 1 pQV phM;let v:=D 4 u pNy;let w:=B 6 t v;let x:=A 2 pD6 pasw;let y:=D 2 puZ x;let z:=B 5 patQ y;let q18:=A 11 w z;A 23 s q18
abbrev patS:=let i:=A 0 pkp poo;let j:=A 1 i pOq;A 2 pEm j
abbrev paO1:=let i:=G 2 puh phQ;let j:=C 0 i patw;let k:=A 4 park patt;let l:=A 4 j k;let m:=A 1 pTI patI;let n:=A 1 patr pCl;let o:=A 1 pTP n;let p:=A 3 m o;let q:=A 6 l p;let r:=A 3 pUo puZ;let s:=A 3 patS patJ;let t:=A 7 r s;A 14 q t
abbrev patT:=let i:=A 33 paOS paOT;let j:=A 63 paOR i;let k:=A 42 paOU paOW;let l:=A 82 j k;let m:=A 0 puT pUn;let n:=A 4 pUa pGI;let o:=A 4 m n;let p:=A 3 pUt pUt;let q:=A 6 o p;let r:=A 3 pUo patR;let s:=A 3 patS patK;let t:=A 7 r s;let u:=A 14 q t;let v:=A 26 paO1 u;let w:=A 52 paO0 v;let x:=A 98 paOZ w;A 196 l x
abbrev paO2:=let i:=D 20 pasp pasp;let j:=B 4 pass pass;let k:=B 6 past past;let l:=A 12 j k;let m:=D 19 l paOE;let n:=B 39 i m;let o:=A 95 n paOF;let p:=J 174 paOD (N 0 0 31 0 (U (V o)));let q:=A 103 paOI paOL;let r:=A 110 paOM paOQ;let s:=A 221 q r;let t:=K 443 p (N 0 0 0 32 (V (U s)));let u:=A 393 patT patT;K 786 t (N 0 0 0 65 u)
lemma paO3:Aug 63 71 131 2228 0 0 0:=(U (combine (by decide) paND paO2))
abbrev pUx:=D 0 pah pah
abbrev pUy:=B 0 pUx pUx
abbrev pEp:=let i:=A 1 pcY pcY;B 2 poY i
abbrev po0:=T 4 pUy pEp
abbrev pUz:=D 1 pjR pcO
abbrev pUA:=B 1 pUz pB9
abbrev pu2:=a 0 pUA pasq
abbrev patU:=A 3 po0 pu2
abbrev pEq:=D 0 pcY pfj
abbrev po1:=A 1 pEq piV
abbrev pUB:=A 2 po1 po1
abbrev patV:=let i:=A 2 poZ poZ;let j:=A 4 pUB i;A 8 patU j
abbrev pu3:=E 0 piP pa9
abbrev pUC:=C 0 pah pu3
abbrev pUD:=B 0 pDM pUC
abbrev pUE:=B 2 pEl pEl
abbrev patW:=A 4 pUD pUE
abbrev pEr:=B 1 pTX pBZ
abbrev pEs:=E 0 pEr pSx
abbrev pEt:=D 0 pof pah
abbrev patX:=A 1 pEt pir
abbrev patY:=A 0 pcY pcX
abbrev pkS:=A 1 patY pgN
abbrev pEu:=A 2 patX pkS
abbrev pfN:=E 0 paL pcg
abbrev pUF:=C 0 pbv pfx
abbrev pEv:=B 0 pTV pUF
abbrev patZ:=A 4 pEv pEp
abbrev pUG:=A 0 pcO pbp
abbrev pUH:=B 1 ptv pUG
abbrev pu4:=E 0 pUH pEo
abbrev pUI:=A 0 pah pah
abbrev pEw:=A 1 pUI pB5
abbrev pat0:=A 1 pez pez
abbrev pEx:=A 2 pkH pat0
abbrev po2:=A 3 pEw pEx
abbrev po3:=A 1 phT pgo
abbrev pat1:=let i:=A 0 pcX pcX;A 1 i ptH
abbrev pat2:=A 1 po3 pat1
abbrev pat3:=A 3 po2 pat2
abbrev pUJ:=let i:=A 3 patZ pu4;A 7 i pat3
abbrev pat4:=let i:=D 3 patW pEs;let j:=C 0 pE5 pLp;let k:=A 0 pjb j;let l:=E 0 k pk;let m:=C 0 l pfN;let n:=A 1 m pqQ;let o:=A 2 n po1;let p:=A 4 pEu o;let q:=A 8 i p;A 14 q pUJ
abbrev phU:=D 0 pjR pbq
abbrev pUK:=B 1 ptv phU
abbrev pat5:=B 0 pDs pCC
abbrev pUL:=a 0 pUK pat5
abbrev pat6:=W 3 po0 pUL
abbrev pUM:=E 0 peW pU
abbrev pUN:=A 0 pUM pes
abbrev pUO:=A 1 pUN pPd
abbrev pUP:=A 0 pof pfN
abbrev pu5:=A 1 pUP pqQ
abbrev pUQ:=T 4 pEv pEp
abbrev pUR:=G 0 pby pby
abbrev pat7:=let i:=F 0 pUR panZ;a 0 pUK i
abbrev pu6:=W 0 pfD pah
abbrev pEy:=A 1 pu6 pgO
abbrev pUS:=A 2 pEy pUO
abbrev pat8:=let i:=B 0 pts pt;let j:=E 0 i py;C 0 j pu3
abbrev paO4:=let i:=A 0 pS pxN;let j:=C 1 i pz;let k:=A 0 j pih;let l:=A 1 phT k;let m:=A 2 pUO l;let n:=A 2 pu5 pu5;let o:=A 4 m n;let p:=A 8 pat6 o;let q:=D 3 pUQ pat7;let r:=A 1 pat8 piV;let s:=A 1 pu5 r;let t:=A 3 pUS s;let u:=A 7 q t;A 14 p u
abbrev pu7:=D 0 pbv pbv
abbrev pEz:=B 0 pu7 pu7
abbrev pEA:=A 4 pEz pEp
abbrev pat9:=B 0 pCw pxn
abbrev pEB:=E 0 pUA pat9
abbrev pUT:=A 0 pfN pfN
abbrev pUU:=A 1 piq piq
abbrev paua:=A 2 pUT pUU
abbrev pEC:=A 0 pfD pbv
abbrev po4:=A 1 pEC pdl
abbrev pkT:=A 2 po4 po4
abbrev pED:=a 0 pUA pEo
abbrev paub:=A 3 pUQ pED
abbrev pauc:=A 0 pfx pfx
abbrev pUV:=A 1 pbP pbP
abbrev pUW:=A 2 pauc pUV
abbrev paud:=C 0 pci pah
abbrev pUX:=A 1 paud poe
abbrev paue:=A 1 pUO pUX
abbrev pu8:=B 1 pkR pkR
abbrev pu9:=B 1 pkB pEC
abbrev pauf:=a 0 pEr pat5
abbrev paug:=A 4 pkT pkT
abbrev pUY:=B 1 phN pu6
abbrev pauh:=B 0 pow por
abbrev paui:=A 2 pkS pkS
abbrev pauj:=let i:=D 3 pEA pEB;let j:=A 2 paua paua;let k:=A 4 j pkT;let l:=A 8 i k;let m:=A 2 pUW pUW;let n:=A 3 m paue;let o:=A 7 paub n;let p:=A 14 l o;let q:=A 2 pu8 pu9;let r:=D 3 q pauf;let s:=A 8 r paug;let t:=A 2 pUY pUY;let u:=E 0 pEr pauh;let v:=A 3 t u;let w:=A 3 paui paue;let x:=A 7 v w;let y:=A 14 s x;A 29 p y
abbrev pauk:=D 0 pfD pu3
abbrev paul:=A 0 pUM pfx
abbrev paum:=A 1 paul pgo
abbrev pUZ:=A 1 pkG pgN
abbrev paun:=let i:=A 1 pauk pkZ;let j:=A 2 i paum;let k:=A 0 pcU pah;let l:=A 1 k pBW;let m:=A 1 pUZ l;let n:=A 3 j m;A 7 paub n
abbrev po5:=A 1 pkR pB5
abbrev pva:=A 2 po5 po5
abbrev pU0:=A 1 pUC pir
abbrev pauo:=D 1 pfj paH
abbrev paup:=B 1 pauo pms
abbrev pauq:=let i:=D 4 pUL pva;let j:=A 1 po1 pU0;let k:=A 2 paup paup;let l:=A 4 j k;B 7 i l
abbrev po6:=A 1 pu6 piN
abbrev pU1:=A 1 pUF piV
abbrev paur:=A 1 po6 pU1
abbrev paus:=A 3 pva paur
abbrev paut:=let i:=A 3 pu2 pu2;A 7 i paus
abbrev pauu:=B 1 plY poi
abbrev pauv:=A 0 pcQ pah
abbrev po7:=A 1 pauv ptH
abbrev pEE:=A 1 pEn pB8
abbrev pauw:=A 1 pUT pp8
abbrev paux:=C 1 pah pez
abbrev pauy:=let i:=A 1 plC pl9;B 1 paux i
abbrev pauz:=D 1 pah pck
abbrev pauA:=B 1 pauz pZG
abbrev pU2:=A 2 pauy pauA
abbrev pauB:=let i:=B 0 pt8 pt8;let j:=B 0 pdY poA;let k:=B 0 i j;let l:=E 0 pauu k;let m:=A 2 po7 po7;let n:=D 4 l m;let o:=A 1 pEE pauw;let p:=C 4 o pU2;B 7 n p
abbrev pauC:=D 1 pbX pbX
abbrev pkU:=C 0 pbX pbp
abbrev pauD:=B 1 pauC pkU
abbrev pauE:=B 0 phS pdB
abbrev pauF:=let i:=B 0 pRB pauE;a 0 pauD i
abbrev pU3:=A 1 pauc plA
abbrev pU4:=D 3 pu4 pu4
abbrev pU5:=C 0 pfD pfx
abbrev pvb:=let i:=A 0 pht pfN;A 1 i pdl
abbrev pU6:=A 1 pkS pvb
abbrev pvc:=D 0 pbq pbq
abbrev pEF:=B 0 pd2 pvc
abbrev pEG:=let i:=A 2 phT pq1;A 2 i po7
abbrev pauG:=C 1 pbP pvL
abbrev pU7:=B 2 paux pauG
abbrev pauH:=let i:=F 2 pC6 puH;let j:=E 4 pEF i;let k:=D 5 j pEG;let l:=A 2 pTZ pW3;let m:=A 1 pMc poa;let n:=A 2 pUN m;let o:=A 3 l n;let p:=A 3 pU7 pU7;let q:=A 6 o p;B 12 k q
abbrev pEH:=A 0 pbp pbp
abbrev pauI:=B 0 pd2 pEH
abbrev pU8:=Y 7 0 0 ptM (U pfy)
abbrev pauJ:=B 0 pU8 pRB
abbrev pauK:=A 0 pes pfx
abbrev pauL:=A 1 pTV piV
abbrev pauM:=let i:=D 0 pbv pqE;B 1 i plR
abbrev paO5:=let i:=A 3 pauF pauF;let j:=A 1 pu5 pU3;let k:=A 3 pkT j;let l:=A 7 i k;let m:=A 0 pU5 pwp;let n:=A 1 pUW m;let o:=A 3 n pU6;let p:=A 6 pU4 o;let q:=A 12 l p;let r:=E 0 pauI pauJ;let s:=A 0 pauK pOV;let t:=A 0 pU1 s;let u:=D 1 r t;let v:=A 0 pDM pFR;let w:=A 0 pauL v;let x:=A 1 pauM pauM;let y:=C 2 w x;let z:=B 3 u y;let q18:=S 5 pauH z;A 27 q q18
abbrev pauN:=F 2 poX pEa
abbrev pEI:=A 2 pEC pRC
abbrev pU9:=A 3 pEI pEI
abbrev pauO:=A 1 pvC pvC
abbrev pauP:=let i:=D 0 pkp patD;let j:=A 2 i pauO;A 2 j pEE
abbrev pauQ:=let i:=G 2 phK phK;F 4 pU8 i
abbrev pvd:=A 1 pxF poe
abbrev pauR:=let i:=A 2 pu6 pug;A 2 i pvd
abbrev pauS:=G 2 phK pDZ
abbrev pVa:=A 1 pck pck
abbrev pauT:=A 0 pub pbv
abbrev pauU:=A 2 pauv pag3
abbrev pauV:=D 1 poR pfA
abbrev pauW:=a 0 pHB pok
abbrev pauX:=A 2 plC pauW
abbrev pauY:=B 2 pauV pauX
abbrev pauZ:=C 1 pck pp6
abbrev paO6:=let i:=X 14 0 4 pUw (V pauS);let j:=E 4 pauu i;let k:=A 2 pu1 pVa;let l:=A 1 pfk pfk;let m:=A 2 pauT l;let n:=A 3 k m;let o:=D 7 j n;let p:=A 2 poY pq1;let q:=A 3 p pauU;let r:=D 1 pcT pfk;let s:=B 2 r pauZ;let t:=A 4 pauY s;let u:=C 8 q t;B 15 o u
abbrev pVb:=a 0 pEr pSx
abbrev pEJ:=A 1 pUl piN
abbrev pau0:=let i:=C 0 pi1 prz;B 0 paqr i
abbrev paO7:=let i:=E 4 pEF pauN;let j:=D 4 i patZ;let k:=A 5 pU9 pauP;let l:=A 11 j k;let m:=E 4 pEF pauQ;let n:=D 4 m pEA;let o:=A 2 pauk p2J;let p:=A 2 o pu5;let q:=A 5 p pauR;let r:=A 10 n q;let s:=A 19 l r;let t:=D 3 pVb pat2;let u:=D 0 pUM pbv;let v:=A 1 u ppS;let w:=A 1 v pEJ;let x:=D 1 puh pep;let y:=B 2 x pQ9;let z:=A 3 pau0 y;let q18:=C 3 w z;let q19:=B 6 t q18;let q20:=S 12 paO6 q19;C 41 s q20
abbrev paO8:=let i:=A 3 pED pED;let j:=A 1 pEy pUX;let k:=A 3 pEu j;let l:=A 7 i k;let m:=A 13 paun l;let n:=A 14 pauq pauq;let o:=A 28 m n;let p:=A 13 paut paut;let q:=A 14 pauB pauB;let r:=A 28 p q;let s:=A 54 o r;let t:=A 80 paO5 paO7;A 132 s t
abbrev pau1:=let i:=A 2 po6 po6;let j:=A 3 i pU6;A 7 patU j
abbrev pau2:=A 2 pvd pvd
abbrev pVc:=D 0 pfj pfj
abbrev pve:=A 1 pVc pgo
abbrev pau3:=F 0 pCy poc
abbrev pvf:=E 0 pUH pau3
abbrev pau4:=let i:=A 0 pcO pav;A 1 i pah2
abbrev paO9:=let i:=D 1 paI pr9;let j:=C 0 pcO pg1;let k:=B 1 i j;let l:=F 0 pod pao8;let m:=a 0 k l;let n:=C 3 pvf m;let o:=C 2 paij pfH;let p:=C 2 pPi pPw;let q:=A 3 o p;let r:=A 7 n q;let s:=B 1 pNB pkU;let t:=E 0 s pCE;let u:=E 0 pauD pagm;let v:=A 3 t u;let w:=C 2 pau4 pfH;let x:=C 2 pPi pQv;let y:=A 3 w x;let z:=A 7 v y;A 13 r z
abbrev pau5:=A 0 pbv pbv
abbrev pau6:=A 1 pau5 pkq
abbrev pVd:=A 1 pau5 pB8
abbrev pau7:=A 2 paul pq1
abbrev pVe:=A 1 pauK pgN
abbrev pau8:=A 1 po1 pVe
abbrev pau9:=A 0 pck pOp
abbrev paPa:=let i:=A 1 po7 pau6;let j:=A 3 paur i;let k:=A 6 pat3 j;let l:=A 3 pVd pau7;let m:=A 0 pht pht;let n:=A 1 m pPI;let o:=A 1 po5 n;let p:=A 3 l o;let q:=A 0 pes pes;let r:=A 1 q pau9;let s:=A 1 poZ r;let t:=A 3 pau8 s;let u:=A 6 p t;A 13 k u
abbrev paPb:=let i:=A 14 pau1 pau1;let j:=A 3 patW pEB;let k:=A 1 po5 pve;let l:=A 3 pau2 k;let m:=A 7 j l;let n:=A 3 pEB pEB;let o:=A 1 pS0 pgN;let p:=A 1 pvd o;let q:=A 3 pkT p;let r:=A 7 n q;let s:=A 13 m r;let t:=A 27 i s;let u:=A 26 paO9 paPa;A 52 t u
abbrev pava:=A 1 po4 pEJ
abbrev pvg:=A 1 patX pvb
abbrev pavb:=let i:=A 3 pUB pava;let j:=A 7 pU4 i;let k:=D 3 pvf pvf;let l:=A 3 pvg pvg;let m:=A 6 k l;A 12 j m
abbrev pavc:=let i:=A 1 pTZ pvD;let j:=A 2 i po6;A 3 j pvg
abbrev pavd:=A 7 pavc pavc
abbrev pVf:=A 1 pkH pqQ
abbrev pave:=A 2 pVf po7
abbrev pavf:=A 3 pave pvg
abbrev pavg:=A 7 pavf pavf
abbrev po8:=B 1 phT phT
abbrev pavh:=let i:=A 0 paic pgm;A 1 patq i
abbrev pavi:=let i:=A 2 po8 po8;let j:=A 3 i pVb;let k:=A 2 pUZ pavh;let l:=A 4 po2 k;A 8 j l
abbrev pEK:=B 1 pkH pUP
abbrev pVg:=D 1 pcX pds
abbrev pVh:=let i:=C 1 ppE p0b;B 1 pVg i
abbrev pavj:=D 1 pfx pbP
abbrev pavk:=let i:=B 1 pavj pqI;let j:=A 2 pVh i;C 4 pave j
abbrev pavl:=let i:=A 2 pEK pEK;let j:=D 4 i pEu;B 8 j pavk
abbrev pVi:=A 2 po3 po3
abbrev pavm:=let i:=A 0 pof pht;A 1 i poe
abbrev pavn:=A 2 po1 pavm
abbrev pavo:=let i:=B 1 pVg plR;let j:=D 1 pes pfz;let k:=B 1 j pqI;let l:=A 2 i k;A 4 pavn l
abbrev pVj:=B 1 pRY pHi
abbrev pavp:=let i:=A 2 pVj pVj;A 4 pUB i
abbrev paPc:=let i:=A 15 pavi pavi;let j:=A 16 pavl pavl;let k:=A 32 i j;let l:=A 3 po0 pEs;let m:=C 3 pau4 pkr;let n:=C 2 pPv pQv;let o:=A 4 m n;let p:=A 9 l o;let q:=A 4 pVi pVi;let r:=A 7 q paus;let s:=A 15 p r;let t:=A 8 pavo pavo;let u:=A 8 pavp pavp;let v:=A 16 t u;let w:=A 32 s v;A 63 k w
abbrev pavq:=A 2 pu9 po8
abbrev pavr:=let i:=A 1 pj2 pez;A 2 pxF i
abbrev pavs:=A 2 po8 pUY
abbrev pVk:=A 2 pEx pEE
abbrev pVl:=B 0 pDi pVc
abbrev pavt:=C 1 pcQ pfD
abbrev pavu:=C 0 pcY pfN
abbrev pavv:=A 0 pPC pu3
abbrev pavw:=let i:=O 1 pmy pup;let j:=D 1 pI0 pjb;let k:=B 1 j piZ;let l:=C 0 k pCU;B 3 i l
abbrev pVm:=L 0 pd prd
abbrev pVn:=let i:=O 0 plX pmv;let j:=G 0 pVm i;let k:=D 0 pbB pdJ;let l:=B 0 k pOa;F 0 j l
abbrev pavx:=C 0 pNO p8
abbrev pavy:=let i:=E 0 pavx pMq;let j:=B 2 pjP pavx;let k:=C 0 j pa5;let l:=B 3 i k;a 0 l pVn
abbrev paPd:=let i:=B 2 pEd pavt;let j:=A 4 pVl i;let k:=A 1 paH ptw;let l:=A 2 pUN k;let m:=A 2 l pvd;let n:=D 5 j m;let o:=A 2 pavu pUV;let p:=A 1 pavv pB5;let q:=A 2 o p;let r:=E 0 pavw pVn;let s:=A 5 q r;let t:=B 10 n s;let u:=A 4 pEz pUE;let v:=D 5 u pEG;let w:=A 2 patY paio;let x:=A 2 w po4;let y:=C 5 x pavy;let z:=B 10 v y;A 19 t z
abbrev pavz:=A 2 puY pUV
abbrev pVo:=A 3 pve pavz
abbrev pavA:=T 4 pUy pUE
abbrev pavB:=A 1 pII pau9
abbrev pavC:=let i:=A 5 paui pavy;let j:=A 2 pavB pavB;let k:=L 0 pa9 paN;let l:=O 0 pcd peB;let m:=H 0 k l;let n:=O 0 pb1 pdS;let o:=E 0 pc6 pza;let p:=B 0 n o;let q:=B 0 m p;let r:=E 0 pavw q;let s:=C 5 j r;A 9 i s
abbrev paPe:=let i:=D 4 pavq pavq;let j:=A 2 pavr pUZ;let k:=A 5 pauP j;let l:=A 10 i k;let m:=A 4 pavs pavs;let n:=A 2 pavr pavh;let o:=A 5 pVk n;let p:=A 10 m o;let q:=A 18 l p;let r:=C 38 q paPd;let s:=A 4 pauR pVo;let t:=A 4 po2 po2;let u:=A 8 s t;let v:=A 3 pavA pVb;let w:=A 2 pBV pBV;let x:=A 4 paik w;let y:=A 9 v x;let z:=A 16 u y;let q18:=A 18 pavC pavC;let q19:=A 36 z q18;A 69 r q19
abbrev paPf:=let i:=A 15 patV patV;let j:=A 29 i pat4;let k:=A 29 paO4 pat4;let l:=A 58 j k;let m:=A 58 pauj pauj;let n:=A 116 l m;let o:=A 241 n paO8;let p:=A 25 pavb pavb;let q:=A 14 pavd pavd;let r:=A 14 pavg pavg;let s:=A 28 q r;let t:=A 56 p s;let u:=A 106 paPb t;let v:=A 143 paPc paPe;let w:=A 268 u v;A 481 o w
abbrev po9:=B 1 pfB pfB
abbrev pVp:=A 2 pDG po9
abbrev pEL:=B 1 pfL pfL
abbrev pVq:=A 2 pwM pEL
abbrev pavD:=B 2 papY puu
abbrev pavE:=A 3 pavD pTr
abbrev pavF:=let i:=C 2 pVp pVq;A 6 i pavE
abbrev pVr:=let i:=A 0 pbi pcH;B 1 paS i
abbrev pavG:=A 2 pwM pVr
abbrev pEM:=B 2 paoO palR
abbrev pvh:=T 2 pDG po9
abbrev phV:=B 0 pfL pfM
abbrev pavH:=A 1 pT5 phV
abbrev pavI:=let i:=C 1 pvh pavH;A 6 i pavE
abbrev pavJ:=let i:=C 2 pM0 p1m;let j:=B 3 papu i;C 0 j pVn
abbrev pavK:=A 2 pDQ pVq
abbrev pavL:=C 1 plx pfz
abbrev pavM:=L 0 pn pjN
abbrev pavN:=let i:=O 0 pHp pnA;H 0 pavM i
abbrev pavO:=let i:=A 2 pdC pBx;let j:=B 3 pavL i;let k:=D 0 p2 pnL;let l:=B 0 k paep;let m:=B 0 pavN l;A 0 j m
abbrev paPg:=let i:=B 0 pme pqh;let j:=D 1 pC pmy;let k:=B 1 j pd4;let l:=A 3 i k;let m:=D 2 l pDQ;let n:=A 5 m pavJ;let o:=A 1 pavG pavH;let p:=A 3 pEM pEM;let q:=A 6 o p;let r:=A 9 n q;let s:=A 3 paq4 pTm;let t:=D 2 s pDQ;let u:=C 2 phC pKk;let v:=B 3 pR0 u;let w:=C 0 v pTi;let x:=A 5 t w;let y:=A 5 pavK pavO;let z:=A 9 x y;A 19 r z
abbrev pvi:=let i:=D 2 pq pky;B 2 pkP i
abbrev pavP:=C 0 pb3 pcH
abbrev pavQ:=B 1 pd4 pavP
abbrev pavR:=A 2 pqk pavQ
abbrev pavS:=A 1 pvi pEF
abbrev phW:=B 0 paS poQ
abbrev pVs:=A 1 puU pfE
abbrev pEN:=A 1 phF puv
abbrev pavT:=A 1 pVs pEN
abbrev paPh:=let i:=D 0 pdX papJ;let j:=B 0 paS i;let k:=A 1 pvi j;let l:=D 2 k pavR;let m:=D 1 pi5 pLy;let n:=C 2 pjg pPW;let o:=B 3 m n;let p:=C 0 o papT;let q:=A 5 l p;let r:=A 1 phW phW;let s:=A 2 pavS r;let t:=A 3 pavT pavT;let u:=A 6 s t;A 11 q u
abbrev pavU:=let i:=B 1 phR phR;A 2 pqk i
abbrev pVt:=B 2 paqy pQ9
abbrev pavV:=let i:=A 2 pavU pavU;let j:=A 3 pVt pVt;A 6 i j
abbrev pVu:=D 0 phG phG
abbrev pavW:=A 1 phW phV
abbrev pavX:=A 1 pOB pr0
abbrev pavY:=A 1 paS pct
abbrev pVv:=let i:=A 1 pavX pEN;let j:=A 1 pavY pDV;A 3 i j
abbrev pavZ:=B 1 poh pfB
abbrev pVw:=let i:=L 2 pag pTw;let j:=B 2 pP4 i;let k:=B 0 phP pVu;A 1 j k
abbrev pav0:=B 0 pkE pkP
abbrev pav1:=B 1 pCP pBZ
abbrev pav2:=A 2 pav0 pav1
abbrev pav3:=A 1 pDO pdZ
abbrev pvj:=A 1 pC4 pjh
abbrev pVx:=A 1 pav3 pvj
abbrev pav4:=A 3 pVx pVx
abbrev pav5:=let i:=A 3 pko pavZ;let j:=D 2 i pavR;let k:=A 5 j paqb;let l:=A 2 pVw pav2;let m:=A 6 l pav4;A 11 k m
abbrev paPi:=let i:=A 10 pavF pavF;let j:=A 2 pSO po9;let k:=C 2 j pavG;let l:=A 3 pEM pavD;let m:=A 6 k l;let n:=A 9 m pavI;let o:=A 19 i n;let p:=A 38 o paPg;let q:=B 0 phU pVu;let r:=S 1 pvi q;let s:=D 2 r pavW;let t:=A 6 s pVv;let u:=A 11 pavV t;let v:=A 21 paPh u;let w:=A 21 pav5 pav5;let x:=A 42 v w;A 84 p x
abbrev pav6:=B 1 pt4 poS
abbrev pav7:=T 3 pko pav6
abbrev pav8:=B 0 pBY pBY
abbrev pVy:=A 1 pT5 phW
abbrev paPj:=let i:=A 2 pqk pEL;let j:=D 2 pav7 i;let k:=L 0 paU p5;let l:=D 0 pO pcy;let m:=G 0 k l;let n:=C 0 pao pgc;let o:=B 0 n pNr;let p:=F 0 m o;let q:=C 0 papL p;let r:=A 5 j q;let s:=A 2 pav8 pDS;let t:=A 1 s pVy;let u:=A 3 pTo pVt;let v:=A 6 t u;A 9 r v
abbrev pav9:=B 2 pkt pkt
abbrev pawa:=T 4 part pav9
abbrev pawb:=D 1 pjk pjk
abbrev pvk:=C 0 pK paN
abbrev pawc:=let i:=D 0 pR7 pvk;B 1 i pwX
abbrev pawd:=L 0 pbQ pK
abbrev pawe:=B 3 pdv pafj
abbrev pVz:=D 1 pzM paA
abbrev paPk:=let i:=D 2 pSA pawb;let j:=C 2 pCY pajE;let k:=B 3 i j;let l:=C 5 pawa k;let m:=O 1 pJ phq;let n:=H 1 pawd m;let o:=O 3 pbw pawe;let p:=C 2 pjb pr8;let q:=B 3 pVz p;let r:=S 0 q pn5;let s:=H 4 o r;let t:=F 8 n s;let u:=C 9 pawc t;B 10 l u
abbrev pEO:=B 0 puW puW
abbrev pawf:=let i:=D 0 pqh pfM;B 1 i pTy
abbrev pawg:=L 0 pm pV
abbrev paPl:=let i:=A 0 pHW pEO;let j:=D 0 pQT ptU;let k:=B 1 j puI;let l:=D 1 i k;let m:=E 0 pqC pmX;let n:=H 0 pawg m;let o:=D 0 pav pj1;let p:=A 0 pdk pc5;let q:=C 0 pkk p;let r:=B 0 o q;let s:=A 0 n r;let t:=C 0 pawf s;B 1 l t
abbrev pawh:=let i:=D 1 poU phR;B 1 i pTy
abbrev pVA:=B 2 pt4 pSF
abbrev pawi:=A 2 pr pGK
lemma paPm:Aug 1 3 5 0 3 4 0:=matrix_leaf (by decide)
abbrev pEP:=B 1 ph9 pfS
abbrev pawj:=let i:=D 1 pfQ pfQ;let j:=B 1 i pce;let k:=T 3 p0 j;let l:=L 3 pag k;let m:=B 2 paPm pqT;let n:=B 2 pLv m;let o:=O 3 pawi n;let p:=G 5 l o;let q:=O 0 pJ pdS;let r:=E 0 pEP ptS;let s:=B 1 q r;X 13 8 1 (V p) s
abbrev pvl:=B 0 pkw pvk
abbrev pVB:=let i:=O 0 pgp phm;G 0 pavM i
abbrev pawk:=D 0 peb pmB
abbrev pawl:=H 0 pawk pnC
abbrev paPn:=let i:=A 4 pxA pVA;let j:=D 2 pSm pt4;let k:=B 2 j pRa;let l:=D 4 i k;let m:=C 9 pawf pawj;let n:=B 10 l m;let o:=A 0 pxA pvl;let p:=A 0 pn6 pn6;let q:=C 0 pH1 p;let r:=B 0 paoV q;let s:=D 0 o r;let t:=F 0 pVB pawl;let u:=C 0 panM t;let v:=B 1 s u;S 1 n v
abbrev pawm:=D 2 px pky
abbrev pawn:=B 0 poA poA
abbrev pawo:=let i:=D 1 pafq pC;let j:=D 3 pDC i;B 3 j pSk
abbrev pkV:=D 0 pav pav
abbrev pawp:=B 0 pn3 pkV
abbrev pVC:=A 1 peq pcZ
abbrev pvm:=A 1 poQ pct
abbrev paPo:=let i:=B 2 pawm pawm;let j:=S 2 i pDS;let k:=D 1 pawi pz;let l:=B 2 k poh;let m:=T 5 pawn l;let n:=D 5 j m;let o:=A 6 pawo pawo;let p:=A 12 n o;let q:=B 2 pBY pXG;let r:=A 1 q pawp;let s:=D 3 parp r;let t:=A 1 pkN peT;let u:=A 2 t pVC;let v:=D 0 pdr pb1;let w:=A 1 v pi3;let x:=A 1 w pvm;let y:=A 3 u x;let z:=A 7 s y;A 14 p z
abbrev pawq:=G 2 pDZ pDZ
abbrev pawr:=T 2 paz pafp
abbrev pVD:=B 1 pVz pxr
abbrev paPp:=let i:=S 2 pawq poJ;let j:=A 0 pa1 pa1;let k:=W 1 pawr pC;let l:=D 3 j k;let m:=C 2 pDp papz;let n:=B 4 l m;let o:=O 7 i n;let p:=T 2 pr paqJ;let q:=E 2 px p;let r:=O 2 pz pVD;let s:=H 3 q r;let t:=O 1 p1 pom;let u:=B 2 pdv pafo;let v:=a 0 u pa5;let w:=H 2 t v;let x:=F 4 s w;let y:=C 9 pan1 x;B 14 o y
abbrev paws:=A 1 pfB pjh
abbrev pawt:=A 1 paws pDD
abbrev pawu:=A 1 pbS peJ
abbrev pawv:=let i:=O 1 pT pt0;let j:=C 0 pks pn5;B 1 i j
abbrev paww:=D 0 pa9 pec
abbrev pawx:=B 0 p2X paww
abbrev pVE:=A 0 pcH pcH
abbrev pawy:=let i:=B 0 phR pVE;A 1 pawx i
abbrev pawz:=let i:=H 0 pTs pj5;F 0 pVB i
abbrev pawA:=L 0 pak plu
abbrev pawB:=let i:=L 0 pzt pa6;let j:=G 0 i pawA;let k:=L 0 pgU pgU;let l:=B 0 k pFF;let m:=B 0 pSR l;E 0 j m
abbrev pEQ:=A 1 phI pfE
abbrev pawC:=A 1 pEQ pEQ
abbrev pER:=A 1 ptU pcZ
abbrev pawD:=A 0 phI pP9
abbrev pawE:=G 0 phS phS
abbrev pawF:=A 3 pCM pRt
abbrev pVF:=let i:=D 1 pox pi8;B 1 i pxX
abbrev pawG:=C 0 pam pdc
abbrev pawH:=A 0 pfw pfw
abbrev pawI:=let i:=D 0 pfw pfw;A 1 i p6U
abbrev pVG:=O 1 pib pJl
abbrev pVH:=let i:=O 0 pmM pe0;let j:=H 0 pVm i;B 0 j paqV
abbrev paPq:=let i:=B 0 pkH pUx;let j:=A 1 pko i;let k:=A 0 pjl pnb;let l:=C 0 pawG k;let m:=A 1 pawH phE;let n:=A 1 l m;let o:=D 1 j n;let p:=A 0 paw pdA;let q:=A 0 pvk p;let r:=A 1 q pawI;let s:=O 0 plu pY4;let t:=G 1 s pVG;let u:=E 0 t pVH;let v:=C 1 r u;B 2 o v
abbrev paPr:=let i:=A 1 pawy pawy;let j:=B 2 pali pkJ;let k:=C 0 j pawz;let l:=A 3 i k;let m:=A 1 pawB pawB;let n:=A 0 pER pawD;let o:=A 1 pawC n;let p:=A 3 m o;let q:=A 5 l p;let r:=F 0 pawE pawE;let s:=O 3 r pawF;let t:=A 1 pagk pFr;let u:=E 2 t pVF;let v:=H 3 s u;let w:=A 4 v paPq;A 10 q w
abbrev paPs:=let i:=O 2 py pTw;let j:=B 2 pkE i;let k:=B 0 puO puN;let l:=A 1 j k;let m:=D 3 l pawt;let n:=A 1 pfM px9;let o:=A 1 pawu n;let p:=A 2 pawv pawv;let q:=C 4 o p;let r:=B 7 m q;let s:=S 13 paPp r;let t:=C 40 paPo s;A 20 t paPr
abbrev pawJ:=A 1 pYk phV
abbrev pawK:=D 1 paV pbS
abbrev pVI:=B 1 pd2 pd2
abbrev pVJ:=B 2 panA pSf
abbrev pawL:=A 3 pVJ pVJ
abbrev pES:=let i:=C 0 pbq pbp;B 0 puO i
abbrev pawM:=A 1 pvi pES
abbrev pVK:=B 0 pd4 pvk
abbrev pawN:=A 1 pavP pdF
abbrev pkW:=D 0 pdX phD
abbrev pET:=A 1 pkW pgX
abbrev pVL:=A 1 phF peJ
abbrev paPt:=let i:=D 1 pvh pawJ;let j:=B 2 pawK pTg;let k:=A 3 pTp j;let l:=A 6 i k;let m:=B 2 pkn pEf;let n:=A 1 m pawp;let o:=B 0 pxz pxz;let p:=A 2 o pVI;let q:=A 2 n p;let r:=A 3 pTF pTF;let s:=A 6 q r;let t:=A 11 l s;let u:=A 1 pVq pawJ;let v:=A 6 u pawL;let w:=A 1 phV pVK;let x:=D 2 pawM w;let y:=A 1 pawN pET;let z:=A 1 pTE pVL;let q18:=A 3 y z;let q19:=A 6 x q18;let q20:=A 11 v q19;A 20 t q20
abbrev pVM:=D 0 phG pcm
abbrev pVN:=O 0 pD paw
abbrev paPu:=let i:=B 0 pSZ pkW;let j:=A 1 pawx i;let k:=A 0 pa9 pa9;let l:=A 0 papv k;let m:=B 2 pk0 paa8;let n:=A 1 m pbh;let o:=C 0 n paN;let p:=B 0 o pVE;let q:=A 3 l p;let r:=A 3 j q;let s:=C 2 pbP pauW;let t:=B 3 pauV s;let u:=L 0 pq pQ;let v:=H 0 u pTf;let w:=B 0 pVN paqa;let x:=B 0 v w;let y:=E 0 t x;A 5 r y
abbrev pawO:=D 0 pfh plM
abbrev pvn:=B 0 phR puW
abbrev paPv:=let i:=D 2 py piH;let j:=B 2 poV i;let k:=B 0 pAS pVM;let l:=A 1 j k;let m:=A 1 phV phV;let n:=A 2 l m;let o:=A 6 n pav4;let p:=A 11 pavI o;let q:=D 2 pj piH;let r:=B 2 ptJ q;let s:=B 0 pawO pTN;let t:=A 1 r s;let u:=A 1 pvn pvn;let v:=A 2 t u;let w:=C 1 pSI ptO;let x:=A 1 w pDV;let y:=A 2 x pawC;let z:=A 5 v y;let q18:=A 10 paPu z;A 19 p q18
abbrev pawP:=A 39 paPt paPv
abbrev pawQ:=let i:=D 1 papl puU;let j:=B 1 i poB;let k:=B 1 paqD pDl;A 2 j k
abbrev pVO:=S 1 phW phW
abbrev pVP:=A 1 pvk pdF
abbrev pawR:=let i:=D 0 pal pgx;B 0 i pOa
abbrev pawS:=S 1 pvi pES
abbrev pawT:=let i:=A 1 pfL pcM;A 1 i pER
abbrev pawU:=A 1 pSZ pgX
abbrev pawV:=A 1 pC4 pku
abbrev pawW:=let i:=O 1 pcg pco;let j:=E 1 pco pup;H 2 i j
abbrev pawX:=B 0 pcK pcK
abbrev pawY:=A 0 pHS pawX
abbrev pawZ:=let i:=D 0 peF pjQ;B 0 i pawY
abbrev paw0:=A 0 pawW pawZ
abbrev paPw:=let i:=A 4 pavK pawQ;let j:=D 2 pVO pVO;let k:=A 1 pVP pVP;let l:=A 1 pus pus;let m:=A 2 k l;let n:=A 4 j m;let o:=A 8 i n;let p:=D 1 pVy palJ;let q:=F 0 pVB pawR;let r:=C 0 pR1 q;let s:=B 2 p r;let t:=D 3 pawS pawT;let u:=A 1 pawU pawV;let v:=A 3 u paw0;let w:=B 6 t v;let x:=A 12 s w;A 16 o x
abbrev pVQ:=B 1 pbS poS
abbrev paw1:=A 2 pav8 pVQ
abbrev ppa:=A 1 pCK pdZ
abbrev paw2:=A 1 papt pr0
abbrev pVR:=A 0 phF py4
abbrev paw3:=D 0 pK pdS
abbrev pVS:=let i:=C 0 phq pok;B 1 paw3 i
abbrev paPx:=let i:=L 0 pge paz;let j:=L 0 pd7 pak;let k:=G 0 i j;let l:=E 0 k pCE;let m:=A 1 ppa ppa;let n:=D 2 l m;let o:=A 0 paw2 pVR;let p:=D 0 pdX paO;let q:=C 0 pks pok;let r:=B 1 p q;let s:=A 1 r pVS;let t:=C 2 o s;B 3 n t
abbrev paPy:=let i:=D 2 paqz paw1;let j:=A 3 pVJ pEM;let k:=A 6 i j;let l:=A 3 pVw pVw;let m:=C 1 pakG pd1;let n:=A 2 paws m;let o:=A 3 n pawT;let p:=A 7 l o;let q:=A 13 k p;let r:=D 5 pawa pSs;let s:=C 9 pawc pawj;let t:=B 10 r s;let u:=S 6 t paPx;C 25 q u
abbrev paw4:=A 49 paPw paPy
abbrev paPz:=let i:=S 2 paPk paPl;let j:=C 21 paPj i;let k:=D 2 pSp pSp;let l:=A 2 pawh pawh;let m:=A 4 k l;let n:=A 10 m pavV;let o:=C 19 n paPn;let p:=A 37 j o;let q:=A 97 p paPs;let r:=A 174 paPi q;let s:=A 79 pawP pawP;let t:=A 81 paw4 paw4;let u:=A 162 s t;D 320 r u
abbrev paw5:=B 2 paqY pCz
abbrev paw6:=let i:=F 2 puT pUm;let j:=A 4 pauJ i;let k:=A 3 pag9 pavZ;let l:=B 1 pawb pfL;let m:=T 3 p2Y l;let n:=C 3 k m;let o:=D 6 j n;let p:=A 3 pkQ pkQ;let q:=A 3 paw5 paw5;let r:=C 6 p q;B 12 o r
abbrev paw7:=let i:=A 2 pVp pVp;let j:=D 1 pi5 pAR;let k:=C 2 pke pPW;let l:=B 3 j k;let m:=O 0 p6 pn6;let n:=C 0 pdA pp5;let o:=B 0 m n;let p:=A 0 papR o;let q:=A 0 l p;let r:=A 5 i q;let s:=A 2 pvh pvh;let t:=A 4 s pTu;A 8 r t
abbrev paPA:=let i:=G 0 puh puh;let j:=A 2 i papy;let k:=A 2 pkQ j;let l:=C 5 k pavO;let m:=G 0 pox pox;let n:=H 1 p1g px9;let o:=A 2 m n;let p:=A 2 pt5 o;let q:=A 1 pqU ptQ;let r:=C 3 pfn q;let s:=B 3 pavL r;let t:=A 0 s pam1;let u:=C 5 p t;A 10 l u
abbrev paPB:=let i:=F 2 pDT pDT;let j:=A 4 pEo i;let k:=T 4 pvl pVA;let l:=A 3 k pavS;let m:=D 7 j l;let n:=A 1 pQw pRo;let o:=A 3 pDW n;let p:=B 0 pmA pnn;let q:=A 1 pnA p;let r:=C 1 p6Z q;let s:=B 2 paiU r;let t:=B 2 ptW ptW;let u:=A 4 s t;let v:=C 8 o u;B 14 m v
abbrev paw8:=let i:=A 2 pR1 pDt;D 4 i pawQ
abbrev paPC:=let i:=A 2 pkQ pRk;let j:=C 6 i pawL;let k:=B 0 pxt plL;let l:=B 1 paoD pkN;let m:=A 3 k l;let n:=A 2 pSR papP;let o:=A 2 m n;let p:=C 5 o pavJ;let q:=A 10 j p;let r:=A 20 q paPA;let s:=B 8 paw8 paw8;let t:=A 16 paPB s;C 41 r t
abbrev paw9:=G 2 phQ phQ
abbrev paxa:=A 2 pT0 pVr
abbrev pVT:=B 0 pjP p4
abbrev pVU:=let i:=O 0 pmM phm;let j:=G 0 pVm i;F 0 j pawR
abbrev paPD:=let i:=F 0 pfC pfC;let j:=F 4 pfC paw9;let k:=W 4 i j;let l:=A 1 paxa pVy;let m:=D 3 k l;let n:=B 0 pf7 pCK;let o:=A 1 pUw n;let p:=A 1 pTb o;let q:=A 2 pSD pDR;let r:=C 4 p q;let s:=B 7 m r;let t:=A 0 pav0 pko;let u:=L 3 t pav7;let v:=O 2 puD pTn;let w:=H 4 u v;let x:=O 3 pkK pTo;let y:=D 2 pCL pxC;let z:=A 1 pVT pVT;let q18:=C 2 peq z;let q19:=B 3 y q18;let q20:=E 0 q19 pVU;let q21:=H 5 x q20;let q22:=F 10 w q21;C 17 s q22
abbrev paxb:=let i:=A 2 pSO pVQ;let j:=C 2 i paxa;let k:=A 2 panB pSD;A 4 j k
abbrev paxc:=O 0 pbQ pT
abbrev paxd:=F 0 pwq pbG
abbrev paxe:=let i:=D 2 pvh pDX;let j:=D 2 pkP pkt;let k:=B 2 j pDu;let l:=E 0 pT pw0;let m:=H 0 paxc l;let n:=C 0 paw paxd;let o:=B 0 paw3 n;let p:=A 0 m o;let q:=C 0 k p;B 4 i q
abbrev paxf:=let i:=A 2 pDI pDI;C 4 i pTu
abbrev paxg:=A 1 pEP pHE
abbrev paxh:=let i:=O 2 pDI pDX;let j:=D 2 pb4 pCN;let k:=C 2 peX paxg;let l:=B 3 j k;let m:=a 0 l pVU;B 5 i m
abbrev paxi:=let i:=L 0 pa4 pa0;let j:=O 0 p4 pdp;G 0 i j
abbrev paxj:=let i:=B 2 pals pBm;let j:=D 0 pbB pju;let k:=B 0 j pafA;let l:=F 0 paxi k;A 0 i l
abbrev paPE:=let i:=O 0 paE pmJ;let j:=H 0 i pAw;let k:=F 0 paxi j;let l:=C 0 pSs k;let m:=A 1 pbi pbi;let n:=D 2 paqC m;let o:=B 2 n pRq;let p:=L 0 piP pa3;let q:=O 0 pdf pc5;let r:=G 0 p q;let s:=C 0 pI1 pabr;let t:=B 0 pS9 s;let u:=A 0 r t;let v:=A 0 o u;D 4 l v
abbrev paPF:=let i:=A 2 pS7 pS7;let j:=B 2 palA pSe;let k:=A 0 j pVU;let l:=D 3 i k;let m:=D 3 paxj paxj;let n:=B 6 l m;let o:=C 1 pawr pb3;let p:=D 3 pCf o;let q:=B 3 p pSt;let r:=C 0 q pawz;let s:=A 0 paqn pTi;let t:=D 5 r s;let u:=B 11 paPE t;A 20 n u
abbrev paPG:=let i:=A 22 paw6 paw6;let j:=A 17 paw7 paw7;let k:=D 34 i j;let l:=B 82 k paPC;let m:=A 8 paxb paxb;let n:=A 8 paxe paxe;let o:=C 16 m n;let p:=D 32 paPD o;let q:=A 8 paxf paxf;let r:=A 9 paxh paxh;let s:=A 18 q r;let t:=C 33 s paPF;let u:=B 67 p t;A 130 l u
abbrev paxk:=A 1 pfB pku
abbrev pVV:=A 1 paxk pvm
abbrev paxl:=let i:=C 2 pawM pVO;let j:=A 1 pvj pvj;let k:=A 2 pVV j;A 5 i k
abbrev paxm:=A 10 paxl paxl
abbrev pEU:=A 1 pfM pDr
abbrev pVW:=A 2 pko pav1
abbrev paxn:=A 1 poS peJ
abbrev paxo:=A 1 pQj pd0
abbrev paxp:=A 1 paxn paxo
abbrev paxq:=let i:=A 0 pbe paN;let j:=A 1 i pdZ;A 1 pET j
abbrev paPH:=let i:=A 3 pVV pVV;let j:=A 1 pEU pEU;let k:=A 2 pVx j;let l:=A 5 i k;let m:=C 2 pav2 pavW;let n:=B 1 pQf pajL;let o:=D 1 pZy pkU;let p:=B 2 o pMU;let q:=A 3 n p;let r:=A 6 m q;let s:=A 10 l r;let t:=A 2 pawS pVW;let u:=B 1 ptW pakc;let v:=A 3 pajg u;let w:=A 6 t v;let x:=A 1 pVC pus;let y:=A 1 pvm pvm;let z:=A 2 x y;let q18:=A 2 paxp paxq;let q19:=A 5 z q18;let q20:=A 10 w q19;A 21 s q20
abbrev paxr:=let i:=A 20 paxm paxm;A 42 i paPH
abbrev paxs:=let i:=B 1 phU phU;A 2 pko i
abbrev paxt:=A 1 pCX pd1
abbrev paxu:=A 1 paxt ppa
abbrev paxv:=A 1 pib pp3
abbrev paxw:=A 1 poS puv
abbrev paxx:=E 1 pX pVT
abbrev paxy:=D 1 pbX pgW
abbrev paxz:=B 0 pt3 pfM
abbrev paxA:=B 0 ppF ppF
abbrev paPI:=let i:=C 0 paww panW;let j:=A 0 pEH pann;let k:=A 0 i j;let l:=F 0 pf2 pf2;let m:=O 0 l pda;let n:=A 0 paxA paxA;let o:=D 0 n pKV;let p:=D 0 m o;let q:=C 0 pt0 pLc;let r:=A 0 paw pdq;let s:=D 0 q r;let t:=B 1 p s;A 1 k t
abbrev paPJ:=let i:=A 4 pvl pVA;let j:=A 2 pVs pVs;let k:=D 4 i j;let l:=A 1 paxv paxv;let m:=A 2 pOB l;let n:=A 2 m paxw;let o:=E 0 piU pzl;let p:=H 1 o paxx;let q:=B 1 paxy p7y;let r:=A 3 p q;let s:=C 5 n r;let t:=B 10 k s;let u:=A 0 paxz paxz;let v:=C 0 papg pCA;let w:=A 0 peS pnb;let x:=A 0 pUu w;let y:=A 0 v x;let z:=D 0 u y;let q18:=B 1 z paPI;S 1 t q18
abbrev paxB:=B 0 puR pS
abbrev paxC:=let i:=D 1 pdX paog;let j:=C 0 pt0 pok;B 1 i j
abbrev paxD:=A 1 pd4 pdF
abbrev paxE:=let i:=D 0 pcz pcA;let j:=A 0 pHS pOR;B 0 i j
abbrev paxF:=A 3 paxp paw0
abbrev paPK:=let i:=A 6 pVv pVv;let j:=A 1 phR peT;let k:=A 1 j pEQ;let l:=A 3 k pawt;let m:=A 1 paxw pEU;let n:=A 3 m paxu;let o:=A 6 l n;let p:=A 12 i o;let q:=S 0 pge paxB;let r:=D 0 q pQ;let s:=A 1 r pcM;let t:=A 1 s ppa;let u:=A 2 paxC paxC;let v:=C 4 t u;let w:=A 1 paxD ppa;let x:=A 0 pawW paxE;let y:=C 3 w x;let z:=A 6 v y;let q18:=A 6 paxF paxF;let q19:=A 12 z q18;A 25 p q19
abbrev paxG:=let i:=A 2 paxs paxs;let j:=A 1 pEN pEN;let k:=A 2 paxu j;let l:=A 5 i k;let m:=A 2 pVW pVW;let n:=A 1 pVL parC;let o:=A 2 paxq n;let p:=A 4 m o;let q:=A 8 l p;let r:=A 19 q paPJ;A 49 r paPK
lemma paPL:Aug 65 69 131 2234 0 0 0:=let i:=A 82 paxr paxr;let j:=A 85 paxG paxG;let k:=A 170 i j;let l:=D 334 paPG k;let m:=B 624 paPz l;E 1279 paPf m
abbrev paxH:=B 0 pEC pTe
abbrev pVX:=Y 5 0 2 phS (U pog)
abbrev pVY:=let i:=G 2 phQ pui;F 4 pU8 i
abbrev pVZ:=E 4 pEz pVY
abbrev paxI:=let i:=Z 5 0 0 (U (V pbI)) (V pbI);G 2 i phK
abbrev paxJ:=let i:=B 0 pEq pat8;let j:=G 2 pb4 pog;let k:=F 2 j pVX;let l:=Z 32 1 4 (V (U i)) (U k);let m:=W 4 l pVZ;let n:=B 0 pCF pUI;let o:=F 2 paxI paxI;let p:=Z 20 0 4 (V (U n)) (U o);let q:=G 2 pRS phK;let r:=F 4 pd5 q;let s:=E 4 pUD r;let t:=D 4 p s;B 8 m t
abbrev pV0:=F 2 puH puH
abbrev pV1:=E 4 pEz pV0
abbrev pEV:=D 0 pcX pcX
abbrev paxK:=B 0 pEV pUT
abbrev paxL:=B 0 pwj pa2
abbrev paxM:=let i:=L 2 pB paxL;let j:=G 2 i pog;let k:=F 4 pak5 j;let l:=Z 36 0 4 (V (U paxK)) (U k);let m:=C 4 pV1 l;let n:=A 1 pkz piV;let o:=C 2 n pkK;let p:=A 2 pCy pF5;let q:=C 2 po3 p;let r:=A 4 o q;let s:=A 8 m r;A 16 pUJ s
abbrev pV2:=X 16 0 4 pS1 (V pawq)
abbrev paxN:=E 4 pVl pV2
abbrev pEW:=E 4 pEv pVY
abbrev paxO:=let i:=D 3 pavA pED;let j:=A 1 pVf pau6;let k:=A 3 pVo j;let l:=A 7 i k;let m:=C 4 paxN pEW;let n:=C 2 pkS pum;let o:=C 3 pVd paqA;let p:=A 4 n o;let q:=A 8 m p;A 16 l q
abbrev paxP:=B 0 phT pVc
abbrev paxQ:=D 0 phG pff
abbrev paxR:=let i:=A 1 paxP paxP;let j:=A 1 pEw pEw;let k:=D 2 i j;let l:=A 1 pU3 pU3;let m:=C 0 pBG padG;let n:=B 0 paxQ m;let o:=D 1 pby pbS;let p:=C 1 pbS px9;let q:=B 2 o p;let r:=T 3 n q;let s:=C 3 l r;B 5 k s
abbrev paxS:=B 0 pu6 pUl
abbrev paxT:=F 2 poX poX
abbrev paxU:=D 1 pTq pcb
abbrev paxV:=A 2 pkR pVa
abbrev pV3:=C 3 paxV puS
abbrev pEX:=let i:=D 1 pcY paH;B 2 i pauG
abbrev pV4:=let i:=E 4 paxS paxT;let j:=A 2 pavv pVa;let k:=C 3 j pawF;let l:=C 6 i k;let m:=D 1 paV pop;let n:=B 1 m pGp;let o:=A 2 pEX n;let p:=C 6 pV3 o;let q:=B 12 l p;let r:=T 23 paxR q;C 32 paxO r
abbrev pEY:=B 1 pB9 pB9
abbrev paxW:=Z 25 1 4 (V (U paxS)) (U paxT)
abbrev paxX:=let i:=C 1 pfD pbP;let j:=C 1 paH pl9;B 2 i j
abbrev paxY:=let i:=A 3 pah5 paqK;let j:=C 3 pEx i;let k:=D 6 paxW j;let l:=C 3 pEx puQ;let m:=B 1 pawK p2V;let n:=A 2 paxX m;let o:=C 6 l n;let p:=B 12 k o;let q:=T 23 paxR p;A 32 paxM q
abbrev paPM:=let i:=D 3 pat7 pvf;let j:=A 1 paxH paxH;let k:=D 2 pu4 j;let l:=B 5 i k;let m:=T 17 l paxJ;let n:=C 30 m paxM;let o:=B 62 n pV4;let p:=D 3 pEs pEs;let q:=F 0 pd5 pd5;let r:=a 0 pEY q;let s:=C 2 pu2 r;let t:=B 5 p s;let u:=T 17 t paxJ;let v:=D 30 u paxO;let w:=B 62 v paxY;A 120 o w
abbrev paxZ:=C 2 po3 pfJ
abbrev pax0:=B 2 pVg pauZ
abbrev pax1:=let i:=D 1 phG pfd;let j:=B 1 p7U pr1;let k:=C 1 pfd j;B 2 i k
abbrev paPN:=let i:=B 0 pan4 pP4;let j:=A 0 i pDG;let k:=E 0 pu8 j;let l:=C 1 pVe paqu;let m:=D 2 k l;let n:=A 1 pakz pwD;let o:=C 1 pvb n;let p:=D 0 pbL pcD;let q:=B 0 p pj5;let r:=B 0 paok q;let s:=E 0 pax1 r;let t:=C 3 o s;B 5 m t
abbrev paPO:=let i:=D 3 pEA pauf;let j:=B 0 paA pts;let k:=E 0 j pk;let l:=A 0 k pah;let m:=A 1 l pdl;let n:=A 2 m po3;let o:=A 3 n pvg;let p:=A 7 i o;let q:=A 4 pEW pEW;let r:=A 4 paxZ paxZ;let s:=A 8 q r;let t:=A 16 p s;let u:=Z 26 1 4 (V (U pES)) (U pauQ);let v:=D 5 u pVk;let w:=A 3 pax0 pax0;let x:=C 6 pU9 w;let y:=B 12 v x;let z:=S 9 y paPN;C 31 t z
abbrev pax2:=A 61 paxY paPO
abbrev pax3:=B 0 pTe pTe
abbrev pax4:=Z 20 0 4 (V (U pax3)) (U pV2)
abbrev pax5:=let i:=B 0 paxU pje;let j:=A 3 poy i;C 3 po6 j
abbrev pV5:=D 0 pcO pbq
abbrev pax6:=D 1 pfj poa
abbrev paPP:=let i:=B 0 pV5 pVM;let j:=E 4 i papH;let k:=A 1 pdC pvC;let l:=A 2 pEq k;let m:=A 2 l pkS;let n:=D 5 j m;let o:=A 2 pkH pSj;let p:=A 3 o pauU;let q:=C 1 pc7 peH;let r:=B 2 pavj q;let s:=B 2 pax6 p0Z;let t:=A 3 r s;let u:=C 6 p t;B 12 n u
abbrev pax7:=C 1 pU0 paqu
abbrev pax8:=let i:=B 0 pEV pEV;let j:=F 2 puT puT;let k:=E 4 i j;let l:=D 4 pax4 k;let m:=C 0 paj pAW;let n:=D 0 paY m;let o:=H 0 n pw1;let p:=A 0 puT o;let q:=C 2 pVe p;let r:=A 5 q pax5;let s:=A 8 l r;let t:=A 16 paun s;let u:=a 0 pEK pUn;let v:=D 2 u pax7;let w:=A 1 pQK pwB;let x:=C 1 pEJ w;let y:=D 0 puz pje;let z:=B 1 y pDd;let q18:=A 1 pVj z;let q19:=C 3 x q18;let q20:=B 5 v q19;let q21:=S 9 paPP q20;C 31 t q21
abbrev pax9:=let i:=D 0 pu3 pih;B 1 i pIo
abbrev paya:=F 2 pVX pVX
abbrev payb:=C 3 po4 pRJ
abbrev payc:=let i:=E 0 pauI papG;let j:=A 1 pvb pvb;let k:=D 2 i j;let l:=A 0 pS0 pOV;let m:=A 0 pauL l;let n:=C 0 p8I pahE;let o:=B 1 n pqu;let p:=A 1 pax9 o;let q:=C 2 m p;let r:=B 3 k q;let s:=B 0 pU5 pEV;let t:=E 4 s paya;let u:=D 5 t payb;let v:=A 2 pEX pVF;let w:=C 6 payb v;let x:=B 11 u w;T 21 r x
abbrev payd:=C 3 pVf pt5
abbrev paye:=let i:=C 0 pcC pGM;B 1 i pvM
abbrev payf:=C 2 pby pCN
abbrev payg:=E 0 pUH pat9
abbrev payh:=let i:=D 2 pb4 poC;let j:=A 2 pi8 paxg;B 3 i j
abbrev paPQ:=let i:=D 3 payg pU6;let j:=C 0 pahR pea;let k:=A 1 pEb j;let l:=A 1 k pve;let m:=D 0 pcz pcK;let n:=B 0 m pawY;let o:=D 1 pox peX;let p:=B 2 o pre;let q:=A 3 n p;let r:=C 3 l q;let s:=B 6 i r;let t:=F 4 pDK pauS;let u:=E 4 po8 t;let v:=C 3 pEI pud;let w:=D 6 u v;let x:=B 3 pbS paxU;let y:=A 4 pauE x;let z:=C 4 pau7 y;let q18:=A 5 pax9 payh;let q19:=A 6 z q18;let q20:=B 13 w q19;A 25 s q20
abbrev paPR:=let i:=A 27 payc payc;let j:=B 2 pUp pUp;let k:=A 4 pax3 j;let l:=D 4 k pau2;let m:=C 4 pUS pU2;let n:=B 8 l m;let o:=D 5 paxW payd;let p:=B 3 payf pSt;let q:=T 5 paye p;let r:=C 6 pV3 q;let s:=B 12 o r;let t:=T 22 n s;let u:=C 37 t paPQ;B 75 i u
abbrev paPS:=let i:=E 4 pES pauN;let j:=A 1 pfA pfA;let k:=A 2 pEn j;let l:=A 3 pavz k;let m:=C 6 i l;let n:=C 0 pav ptG;let o:=A 1 pxW peI;let p:=C 2 pqF o;let q:=B 3 n p;let r:=C 1 pf7 pakL;let s:=B 2 payf r;let t:=A 4 q s;let u:=C 7 pU9 t;B 13 m u
abbrev payi:=let i:=D 0 pCL pIg;B 1 i pxX
abbrev payj:=A 1 pauA payi
abbrev payk:=A 2 pu9 pu9
abbrev payl:=let i:=B 2 pauz pauX;A 3 pU7 i
abbrev paPT:=let i:=A 1 pauT pPI;let j:=C 2 i pfJ;let k:=D 4 paxN j;let l:=C 3 po5 pTj;let m:=C 3 l payj;let n:=B 8 k m;let o:=A 16 paPS n;let p:=D 5 payk pEG;let q:=C 6 pEG payl;let r:=B 11 p q;let s:=D 5 pEW payd;let t:=C 2 po4 pRk;let u:=A 1 pEP pEP;let v:=C 2 pbS u;let w:=B 3 pan0 v;let x:=T 5 paye w;let y:=C 6 t x;let z:=B 10 s y;let q18:=A 19 r z;D 39 o q18
abbrev paym:=F 0 pSw pSw
abbrev payn:=let i:=C 1 pauw pkI;C 3 i payj
abbrev payo:=C 1 pbp pBQ
abbrev payp:=let i:=D 0 ph3 ppi;B 1 i pmA
abbrev paPU:=let i:=D 4 payg pva;let j:=C 0 pfA pahh;let k:=B 1 pax6 j;let l:=D 1 pbv pfA;let m:=C 0 poa pag0;let n:=B 1 l m;let o:=A 2 k n;let p:=C 4 pavn o;let q:=B 8 i p;let r:=F 0 pod pod;let s:=E 0 pEK r;let t:=C 2 pU0 poT;let u:=D 3 s t;let v:=C 1 pjO payp;let w:=B 2 payo v;let x:=a 0 w pVH;let y:=C 3 pax7 x;let z:=B 5 u y;S 10 q z
abbrev paPV:=let i:=A 61 pax8 pax8;let j:=A 122 pax2 i;let k:=D 4 pu4 pkT;let l:=B 8 k pavk;let m:=E 0 po8 paym;let n:=C 2 pat1 pfJ;let o:=D 3 m n;let p:=B 5 o payn;let q:=A 10 l p;let r:=C 25 q paPU;let s:=B 50 paPT r;let t:=A 129 paPR s;A 258 j t
abbrev payq:=E 0 pUK pauh
abbrev paPW:=let i:=D 3 payq payq;let j:=B 6 i pU4;let k:=B 0 puY pu7;let l:=G 2 pEf pEf;let m:=F 4 poL l;let n:=E 4 k m;let o:=Z 20 0 4 (V (U pVl)) (U pV2);let p:=D 4 n o;let q:=B 0 pavu pu7;let r:=Z 33 1 4 (V (U q)) (U paya);let s:=W 4 r pVZ;let t:=B 9 p s;A 18 j t
abbrev payr:=let i:=A 2 pu8 pu8;D 3 i pUL
abbrev pays:=let i:=A 1 pkR pcB;C 2 i papE
abbrev payt:=let i:=Z 8 0 2 pB (U paxL);G 2 phS i
abbrev paPX:=let i:=A 3 pEA pvf;let j:=A 4 pva pva;let k:=A 8 i j;let l:=E 4 pUD pV0;let m:=F 2 payt payt;let n:=Z 36 0 4 (V (U paxK)) (U m);let o:=C 4 l n;let p:=C 3 pEI pkQ;let q:=A 1 pu7 plA;let r:=C 2 q puw;let s:=A 3 p r;let t:=A 9 o s;A 17 k t
abbrev paPY:=let i:=D 3 pu2 pau8;let j:=A 2 pVh pVh;let k:=C 4 pava j;let l:=B 7 i k;let m:=C 3 pEy pud;let n:=D 5 pVZ m;let o:=D 0 pfN plC;let p:=B 1 o pqI;let q:=A 5 p payh;let r:=A 6 pax5 q;let s:=B 11 n r;let t:=T 20 l s;A 33 paPX t
abbrev pV6:=Z 28 0 4 (V (U pEv)) (U pVY)
abbrev payu:=let i:=L 0 pI pas;let j:=O 0 pac pbG;G 0 i j
abbrev payv:=let i:=D 1 pb3 pks;let j:=C 1 pd6 pbH;let k:=B 2 pagf j;let l:=C 0 k pa5;let m:=B 3 i l;let n:=H 0 pamZ psO;let o:=F 0 payu n;a 0 m o
abbrev paPZ:=let i:=C 4 pUQ pEu;let j:=A 2 pEn pank;let k:=A 0 pts pu;let l:=C 0 k pJ;let m:=A 0 pds l;let n:=A 1 pkG m;let o:=A 2 j n;let p:=C 5 o payv;let q:=B 10 i p;let r:=C 2 po7 puw;let s:=D 4 pax4 r;let t:=A 1 puY pwr;let u:=C 2 t puE;let v:=A 2 paxX pVF;let w:=A 6 u v;let x:=B 10 s w;A 18 q x
abbrev payw:=G 0 pdY phL
abbrev paP0:=let i:=E 0 paxB pa1;let j:=C 0 i pfN;let k:=A 1 j pdl;let l:=A 1 po5 k;let m:=A 3 po2 l;let n:=A 7 pat6 m;let o:=B 1 pavt pkG;let p:=F 0 payw payw;let q:=E 0 o p;let r:=W 3 pV6 q;let s:=C 3 pavm poD;let t:=C 1 pEw pkI;let u:=A 2 s t;let v:=A 7 r u;A 14 n v
abbrev paP1:=let i:=D 4 po0 pkT;let j:=A 4 po2 pU2;let k:=B 8 i j;let l:=C 1 paeQ pbE;let m:=A 0 l pM;let n:=E 0 m pk;let o:=A 1 pfD n;let p:=B 1 o phT;let q:=E 0 p pau3;let r:=C 2 pEJ pfG;let s:=D 3 q r;let t:=C 2 pkS pTb;let u:=A 1 pauy payi;let v:=C 3 t u;let w:=B 7 s v;A 13 k w
abbrev paP2:=let i:=A 1 pkB pdl;let j:=A 2 i patg;let k:=A 4 pVo j;let l:=A 8 payr k;let m:=A 4 pV1 pV1;let n:=A 4 pays pays;let o:=A 8 m n;let p:=A 16 l o;let q:=D 31 paPW p;let r:=B 65 q paPY;let s:=A 4 po0 po0;let t:=A 8 s paug;let u:=D 4 pV6 pV6;let v:=C 2 pve paqQ;let w:=A 3 pV3 v;let x:=A 9 u w;let y:=A 17 t x;let z:=A 36 y paPZ;let q18:=A 29 paP0 paP1;let q19:=A 57 z q18;L 126 r q19
abbrev payx:=let i:=Z 28 0 4 (V (U pUy)) (U pV0);let j:=B 1 pu1 pkR;let k:=B 0 pt8 pkE;let l:=A 0 k pawn;let m:=E 0 j l;W 3 i m
abbrev pV7:=D 0 pbp pbp
abbrev payy:=let i:=B 0 ptR pV7;let j:=F 4 poy paw9;E 4 i j
abbrev payz:=let i:=A 2 pU5 pUU;A 2 i paum
abbrev payA:=let i:=D 1 pbX pfd;let j:=C 1 pkk payp;B 1 i j
abbrev payB:=let i:=C 5 payy payz;let j:=A 2 pEb pUU;let k:=A 3 j paxV;let l:=B 2 pauo px7;let m:=B 2 pRY paoJ;let n:=A 3 l m;let o:=C 6 k n;let p:=B 12 i o;let q:=F 0 pUR pUR;let r:=E 0 pu8 q;let s:=C 1 pVd pakR;let t:=D 2 r s;let u:=A 1 pQK pwD;let v:=C 1 pve u;let w:=F 0 payu pawl;let x:=E 0 payA w;let y:=C 3 v x;let z:=B 5 t y;S 9 p z
abbrev payC:=let i:=L 0 pa9 pcH;let j:=G 0 i pTf;let k:=E 0 pw0 phi;let l:=B 0 pVN k;B 0 j l
abbrev paP3:=let i:=B 1 pEt pEt;let j:=E 0 i pamJ;let k:=C 1 pUX paqd;let l:=D 2 j k;let m:=C 0 pcX pfN;let n:=A 1 m piN;let o:=A 1 pagl pH8;let p:=C 1 n o;let q:=S 1 pmb pmb;let r:=C 2 ptG q;let s:=B 2 payo r;let t:=E 0 s payC;let u:=C 3 p t;B 5 l u
abbrev payD:=let i:=D 5 payy pVk;let j:=E 0 piP pgU;let k:=D 0 pcY j;let l:=A 2 k pauO;let m:=A 2 pUP pat0;let n:=A 3 l m;let o:=A 6 n payl;let p:=B 12 i o;S 9 p paP3
abbrev paP4:=let i:=A 1 pUI pcB;let j:=A 1 poZ i;let k:=A 3 pVi j;let l:=A 7 payr k;let m:=C 2 pEy pkA;let n:=C 2 poZ paqg;let o:=A 4 m n;let p:=A 8 payx o;let q:=A 15 l p;let r:=C 31 q payB;let s:=C 2 pEE puE;let t:=C 2 po6 pDJ;let u:=A 4 s t;let v:=A 8 payx u;let w:=A 15 pUJ v;let x:=A 31 w payD;A 60 r x
abbrev payE:=G 0 pjd poA
abbrev paP5:=let i:=D 4 payk pUS;let j:=A 5 payz payv;let k:=B 10 i j;let l:=B 1 pEl phN;let m:=F 0 payE payE;let n:=E 0 l m;let o:=A 1 paud ptg;let p:=C 2 o paw1;let q:=D 3 n p;let r:=C 2 pU1 pDJ;let s:=C 1 pff pahd;let t:=B 1 paxy s;let u:=E 0 t payC;let v:=A 3 r u;let w:=B 6 q v;S 12 k w
abbrev paP6:=let i:=C 31 payB payD;let j:=E 0 pu9 paym;let k:=C 0 pbl pfj;let l:=C 1 paZ piB;let m:=B 0 l pQh;let n:=A 1 k m;let o:=C 1 n pDf;let p:=D 2 j o;let q:=B 5 p payn;let r:=S 9 pauH q;let s:=D 30 r paP5;let t:=B 61 i s;D 123 paP4 t
abbrev payF:=B 0 pfM pfM
abbrev payG:=B 2 pUz pUz
abbrev pEZ:=A 2 phW pEY
abbrev payH:=B 1 poP poi
abbrev pV8:=T 2 pBX payH
abbrev payI:=B 1 pV5 pV5
abbrev payJ:=let i:=T 4 payF payG;let j:=C 3 i pEZ;let k:=A 2 pVK payI;let l:=C 3 pV8 k;B 6 j l
abbrev pV9:=let i:=A 1 pbX pbX;B 2 ptv i
abbrev payK:=A 2 pBX payH
abbrev pWa:=A 1 poi paj9
abbrev payL:=A 2 paxt pWa
abbrev payM:=A 0 pr9 pcm
abbrev payN:=A 1 payM phE
abbrev pWb:=A 2 pET payN
abbrev payO:=let i:=T 4 pvl pV9;let j:=W 3 i payK;let k:=A 3 payL pWb;A 7 j k
abbrev payP:=B 0 pje phF
abbrev pWc:=let i:=D 1 pjR pjR;let j:=B 2 plY i;T 4 payP j
abbrev payQ:=A 0 pfh pav
abbrev payR:=A 1 payQ pkm
abbrev pWd:=A 2 pavY payR
abbrev payS:=let i:=D 4 pWc pWc;let j:=A 4 pWd pWd;A 8 i j
abbrev payT:=A 1 pfd pfd
abbrev payU:=let i:=O 0 pk pT;H 1 i paxx
abbrev pWe:=D 0 pbq pfw
abbrev payV:=let i:=B 0 pWe pWe;A 0 pEL i
abbrev payW:=A 0 pBQ pff
abbrev payX:=A 1 pEH payW
abbrev payY:=A 1 pkw pdF
abbrev paP7:=let i:=C 0 pzO p2l;let j:=C 1 pawG i;let k:=A 1 j payX;let l:=D 2 payV k;let m:=A 0 pwW pqo;let n:=A 1 pkV m;let o:=A 1 payY n;let p:=D 0 pbi pdS;let q:=B 1 pjP plO;let r:=E 0 q pcf;let s:=B 2 p r;let t:=D 0 pO pcL;let u:=C 0 pgq pry;let v:=B 0 t u;let w:=A 0 s v;let x:=C 3 o w;B 5 l x
abbrev paP8:=let i:=A 16 payS payS;let j:=A 4 pav9 payG;let k:=A 2 pDp paod;let l:=A 2 ptv payT;let m:=A 4 k l;let n:=D 8 j m;let o:=A 1 pgW pgW;let p:=A 2 pUG o;let q:=A 3 pawU p;let r:=A 4 payU pEX;let s:=A 5 q r;let t:=B 10 n s;let u:=A 9 t paP7;C 35 i u
abbrev payZ:=B 1 pd2 pkU
abbrev pay0:=A 2 pVK payZ
abbrev pay1:=C 0 pbJ pbq
abbrev pay2:=let i:=B 0 pay1 pay1;S 0 po9 i
abbrev pay3:=D 2 pay0 pay2
abbrev pay4:=B 5 pay3 pay3
abbrev pay5:=let i:=B 0 pos pvc;A 0 pVQ i
abbrev pay6:=B 0 pBv pkW
abbrev pay7:=D 0 pr9 pav
abbrev pay8:=B 1 pay7 pay7
abbrev pay9:=D 0 pav peZ
abbrev pWf:=A 0 pcn pkk
abbrev paza:=let i:=A 1 ptV pWf;A 2 pus i
abbrev paP9:=let i:=D 2 parE pay5;let j:=A 2 ppa pWa;let k:=A 1 ptR pPM;let l:=A 2 pEU k;let m:=A 3 j l;let n:=A 6 i m;let o:=A 2 pay6 pay8;let p:=B 0 pay9 pay9;let q:=A 0 pavQ p;let r:=A 2 o q;let s:=A 1 parc pBU;let t:=A 1 pDD s;let u:=A 2 paza t;let v:=A 5 r u;A 10 n v
abbrev pazb:=D 0 pcO pfw
abbrev pazc:=A 1 phU pBU
abbrev pazd:=A 0 piS pBG
abbrev paze:=B 0 pkV pV7
abbrev pazf:=A 1 phU pBS
abbrev pE0:=let i:=A 1 puW peT;A 2 i pazf
abbrev paQa:=let i:=B 1 phP phU;let j:=A 2 pPo i;let k:=B 1 pawO pazb;let l:=A 2 pay6 k;let m:=D 3 j l;let n:=A 2 pVL pazc;let o:=A 1 pazb pazd;let p:=A 2 pET o;let q:=A 3 n p;let r:=A 6 m q;let s:=A 0 pVr paze;let t:=A 2 pay0 s;let u:=A 1 pq5 pjh;let v:=A 1 pTH pkm;let w:=A 2 u v;let x:=A 3 w pE0;let y:=A 6 t x;A 11 r y
abbrev pE1:=A 0 pjO pkk
abbrev pazg:=D 1 pR paA
abbrev paQb:=let i:=T 2 phW pEY;let j:=A 1 pd2 pE1;let k:=A 2 pvj j;let l:=D 3 i k;let m:=A 1 pBw pgX;let n:=A 2 m pWa;let o:=C 1 pK phq;let p:=B 1 pazg pfS;let q:=a 0 p pa5;let r:=H 2 o q;let s:=S 0 r pau0;let t:=C 3 n s;B 6 l t
abbrev pWg:=A 2 pER pazf
abbrev pazh:=A 2 payY payR
abbrev paQc:=let i:=A 10 pay4 pay4;let j:=D 21 i paP9;let k:=C 3 pV8 pWg;let l:=D 1 pK pom;let m:=C 0 pVD pdq;let n:=B 2 l m;let o:=A 0 pyr pawX;let p:=B 0 paqh o;let q:=A 0 n p;let r:=C 3 pazh q;let s:=B 6 k r;let t:=A 12 paQb s;let u:=C 24 paQa t;B 47 j u
abbrev pazi:=B 0 puN puN
abbrev pWh:=S 0 po9 pazi
abbrev pazj:=let i:=A 0 poQ pzg;let j:=A 0 peZ peZ;let k:=A 1 j pagY;A 1 i k
abbrev paQd:=let i:=A 0 pEL paze;let j:=C 2 pWh i;let k:=A 0 pav pav;let l:=A 1 k pPj;let m:=A 1 pvj l;let n:=A 1 pVE peT;let o:=A 1 n payX;let p:=A 2 m o;let q:=A 4 j p;let r:=B 0 pAX pAX;let s:=A 0 pSo r;let t:=A 2 s payV;let u:=A 0 prK pdD;let v:=D 0 peO psG;let w:=B 1 v papi;let x:=A 1 u w;let y:=A 2 pER x;let z:=A 3 pazj y;let q18:=A 4 t z;A 8 q q18
abbrev pazk:=T 4 payF pV9
abbrev pazl:=let i:=A 2 pawN payN;C 4 pazk i
abbrev pazm:=A 1 pkU pE1
lemma paQe:Aug 1 8 8 0 40 0 3:=matrix_leaf (by decide)
abbrev paQf:=let i:=G 0 pQn pQn;let j:=L 0 paz pa6;let k:=G 0 j pawA;let l:=F 0 paQe k;let m:=F 0 i l;let n:=B 0 pIu pIu;let o:=A 0 m n;let p:=A 0 pqw pqw;let q:=A 0 phF p;let r:=A 0 paM paM;let s:=A 0 pfe pfe;let t:=A 0 r s;let u:=A 0 q t;D 0 o u
abbrev pazn:=A 0 pVu pagU
abbrev paQg:=let i:=A 1 paS pun;let j:=A 2 i pazm;let k:=E 1 pP pHE;let l:=H 1 paxc k;let m:=T 4 l pEX;let n:=C 5 j m;let o:=B 9 pazl n;let p:=D 0 pbe pbe;let q:=A 0 p pH3;let r:=A 0 q pazn;let s:=D 0 paN paw;let t:=B 0 s p7v;let u:=A 0 pgw pOR;let v:=B 0 pS9 u;let w:=A 0 t v;let x:=C 0 r w;let y:=B 0 paQf x;A 0 o y
abbrev pazo:=A 2 pvn pay8
abbrev pazp:=A 1 ptV pPj
abbrev pE2:=let i:=A 1 pfM pcM;A 2 i pazp
abbrev pazq:=D 0 pbX pcm
abbrev paQh:=let i:=A 2 phV payZ;let j:=A 2 pTE pazc;let k:=D 4 i j;let l:=A 3 pVS payA;let m:=C 4 pazh l;let n:=B 7 k m;let o:=A 2 pBX parD;let p:=D 4 o payL;let q:=A 0 pqF pwb;let r:=A 1 pazq q;let s:=A 2 pEQ r;let t:=C 0 pK paw;let u:=C 0 phq pn5;let v:=B 1 t u;let w:=A 3 v pax1;let x:=A 4 s w;let y:=B 7 p x;A 14 n y
abbrev paQi:=let i:=A 17 paQd paQg;let j:=A 4 pEO pV9;let k:=D 3 j pV8;let l:=A 2 pVP pazm;let m:=A 3 pWd l;let n:=A 7 k m;let o:=A 3 pazo pazo;let p:=A 1 pIi pWf;let q:=A 2 pamW p;let r:=A 3 q pE2;let s:=A 7 o r;let t:=A 13 n s;let u:=A 28 t paQh;A 55 i u
abbrev pazr:=A 0 po9 pazi
abbrev pWi:=B 0 pkW pkW
abbrev pazs:=let i:=A 1 pBQ pjv;let j:=A 2 payM i;A 3 pavX j
abbrev pazt:=let i:=B 1 pYJ piZ;let j:=O 2 p1 i;let k:=B 3 pyc padz;let l:=A 0 k phi;B 3 j l
abbrev paQj:=let i:=D 1 pcO pcO;let j:=A 1 pbh pbh;let k:=W 2 pg1 j;let l:=B 2 i k;let m:=T 4 pWi l;let n:=D 5 m pazs;let o:=A 1 ppb pex;let p:=A 2 pd2 o;let q:=A 3 pVC p;let r:=D 0 peZ pj1;let s:=C 0 pvo pjx;let t:=B 0 r s;let u:=A 0 pazt t;let v:=C 6 q u;B 11 n v
abbrev pazu:=L 0 pak pfU
abbrev pazv:=O 1 pf1 pxj
abbrev pazw:=let i:=B 0 pAX pWe;let j:=A 0 pEO i;let k:=A 0 pq5 pr2;let l:=A 0 plM plM;let m:=A 0 pjn pj1;let n:=A 1 l m;let o:=A 1 k n;let p:=D 1 j o;let q:=A 0 pQo pxY;let r:=A 0 pcm pcm;let s:=A 1 r pBS;let t:=A 1 q s;let u:=G 1 pazu pazv;let v:=E 0 u pVH;let w:=C 1 t v;B 2 p w
abbrev paQk:=let i:=W 2 pEZ pazr;let j:=A 3 pE2 pE2;let k:=A 6 i j;let l:=A 2 phV pEY;let m:=W 2 l pWh;let n:=A 0 pbq pbq;let o:=A 1 n phE;let p:=A 1 paw2 o;let q:=A 2 paza p;let r:=A 5 m q;let s:=A 10 k r;let t:=S 3 paQj pazw;C 23 s t
abbrev pazx:=let i:=B 1 ptR pazq;let j:=A 2 pvn i;D 2 j pazr
abbrev pE3:=let i:=A 1 phw phw;let j:=A 2 ptV i;A 3 paxD j
abbrev pazy:=S 0 pazt paxE
abbrev pazz:=C 6 pE3 pazy
abbrev pazA:=let i:=A 0 pmD pmD;C 0 phI i
abbrev paQl:=let i:=B 0 pkV pkV;let j:=A 0 pEO i;let k:=A 0 pb0 pb0;let l:=A 1 k pkm;let m:=A 1 pazA l;let n:=D 1 j m;let o:=A 1 pTN pazd;let p:=A 1 pVR o;let q:=L 0 pd7 pdi;let r:=O 1 pdi pxj;let s:=G 1 q r;let t:=B 0 pavN paol;let u:=E 0 s t;let v:=C 1 p u;B 2 n v
abbrev paQm:=let i:=A 2 pvn payI;let j:=D 2 i pWh;let k:=A 3 pWb pWb;let l:=A 6 j k;let m:=A 1 poi phE;let n:=A 2 pvm m;let o:=A 1 poQ pun;let p:=A 1 o pawI;let q:=A 2 n p;let r:=A 5 pazx q;let s:=A 10 l r;let t:=B 0 pBw pkW;let u:=B 2 pNB pauC;let v:=A 4 t u;let w:=A 1 pvH pd0;let x:=A 1 pjO pcn;let y:=A 2 poP x;let z:=A 3 w y;let q18:=D 5 v z;let q19:=B 11 q18 pazz;let q20:=S 3 q19 paQl;A 23 s q20
abbrev pazB:=let i:=A 0 phD phD;let j:=A 0 i py4;let k:=D 0 peO peO;let l:=B 1 k paoK;let m:=A 1 pawH l;A 1 j m
abbrev pazC:=let i:=B 0 pEq pUF;let j:=A 1 pIM i;let k:=B 0 pOs pVM;let l:=A 0 pvl k;let m:=A 0 j l;let n:=A 1 pazB pazB;A 2 m n
abbrev pazD:=D 0 pb1 pb1
abbrev pazE:=D 0 pq3 pq3
abbrev pazF:=let i:=D 0 pk5 ppF;B 0 i pdn
abbrev paQn:=let i:=A 0 paO pazF;let j:=A 0 pkW i;let k:=A 1 pV7 pPM;let l:=A 1 j k;let m:=B 0 pk5 pk5;let n:=L 0 m pf1;let o:=G 1 n pazv;let p:=L 0 pgU paN;let q:=G 0 p pVN;let r:=O 0 pif pazF;let s:=E 0 pw0 paxd;let t:=H 0 r s;let u:=F 0 q t;let v:=E 0 o u;C 1 l v
abbrev pazG:=let i:=D 0 phD phD;let j:=B 0 pazD i;let k:=B 0 pazE pazE;let l:=A 0 j k;let m:=C 0 pCA pPR;let n:=A 0 pbJ pbJ;let o:=A 1 n pWf;let p:=A 1 m o;let q:=D 1 l p;B 2 q paQn
abbrev pazH:=let i:=B 1 pkt paS;let j:=A 2 i pVI;let k:=D 4 j pWc;let l:=A 5 pE3 pE3;A 10 k l
abbrev pazI:=C 1 pel paI
abbrev pazJ:=let i:=B 2 pazI pazI;let j:=A 4 payP i;let k:=A 2 phU payT;let l:=A 3 pav3 k;let m:=C 5 j l;let n:=A 3 pawu patc;let o:=D 2 pC pVD;let p:=A 2 pt pr8;let q:=B 2 pVz p;let r:=C 0 q pa5;let s:=B 3 o r;let t:=S 0 pn pn;let u:=D 0 t prA;let v:=C 0 pmK pKM;let w:=B 0 u v;let x:=S 0 s w;let y:=C 6 n x;B 11 m y
abbrev pazK:=A 1 piS pjc
abbrev paQo:=let i:=A 3 pE0 pE0;let j:=A 6 pazx i;let k:=A 2 pEZ pay5;let l:=A 3 pWg pWg;let m:=A 6 k l;let n:=A 11 j m;let o:=A 1 pSU pcZ;let p:=A 2 pkU pazK;let q:=A 3 o p;let r:=D 5 pazk q;let s:=B 1 pazg plS;let t:=D 2 pb3 s;let u:=C 0 pawe pa5;let v:=B 3 t u;let w:=S 0 v pawZ;let x:=C 6 pazs w;let y:=B 11 r x;let z:=S 3 y pazw;C 23 n z
abbrev pazL:=A 1 pkU payW
abbrev paQp:=let i:=B 0 paS pxR;let j:=B 1 puO puO;let k:=A 2 i j;let l:=B 0 pOi pkV;let m:=A 0 pDS l;let n:=D 2 k m;let o:=A 1 pQo pi3;let p:=A 2 o pazL;let q:=A 3 pE2 p;let r:=A 6 n q;let s:=C 2 payK pay2;let t:=A 2 paxo pazp;let u:=A 2 pawV pazL;let v:=A 3 t u;let w:=A 6 s v;A 11 r w
abbrev pazM:=let i:=S 1 pbh pbh;D 2 pbp i
abbrev paQq:=let i:=A 0 piC piC;let j:=A 0 pazD i;let k:=A 1 pEH pE1;let l:=A 1 j k;let m:=L 0 pd7 pfU;let n:=G 1 m pVG;let o:=O 0 pX pe2;let p:=H 0 pawd o;let q:=O 0 pT paO;let r:=F 0 pFg py3;let s:=E 0 pe2 r;let t:=B 0 q s;let u:=B 0 p t;let v:=E 0 n u;C 1 l v
abbrev paQr:=let i:=B 2 pazM pazM;let j:=T 4 pWi i;let k:=A 1 pjO pjO;let l:=A 2 ptR k;let m:=A 3 paxk l;let n:=D 5 j m;let o:=B 11 n pazz;let p:=B 0 pxR poQ;let q:=B 0 pvc pvc;let r:=A 0 p q;let s:=D 1 r pazj;let t:=B 2 s paQq;S 3 o t
abbrev pazN:=D 0 pcm pcm
abbrev pazO:=let i:=D 0 paM pfe;let j:=C 0 pei pr4;B 0 i j
abbrev paQs:=let i:=B 0 pazN pazN;let j:=A 0 pWi i;let k:=A 0 pVR pazn;let l:=D 0 j k;let m:=A 0 pfM p6Y;let n:=A 0 ppc ppc;let o:=A 0 pkV n;let p:=A 0 m o;let q:=O 1 pfO pmI;let r:=G 1 pazu q;let s:=H 0 pawg pawk;let t:=B 0 s pazO;let u:=E 0 r t;let v:=C 1 p u;B 1 l v
abbrev pazP:=let i:=A 4 payU pauY;let j:=C 5 pE3 i;let k:=B 10 pazl j;S 1 k paQs
abbrev pazQ:=D 19 pazP pazP
abbrev pazR:=let i:=A 1 pfL pDr;let j:=A 1 pUG pPs;let k:=A 2 i j;let l:=C 4 pEZ k;let m:=A 1 pxW pxW;let n:=C 2 piS m;let o:=B 3 paxQ n;let p:=A 3 pVS o;let q:=C 4 pE0 p;B 7 l q
abbrev paQt:=let i:=B 0 pEt pUC;let j:=A 1 pIM i;let k:=A 1 pvc pE1;let l:=A 1 pawD k;let m:=D 1 j l;let n:=A 0 pw3 pvp;let o:=A 1 pos n;let p:=A 1 pazA o;let q:=C 1 pR pd6;let r:=L 1 pak q;let s:=G 1 r pVG;let t:=H 0 papM pTs;let u:=B 0 t pazO;let v:=E 0 s u;let w:=C 2 p v;B 3 m w
abbrev pazS:=let i:=A 14 pazR pazR;let j:=A 2 pav6 pVI;let k:=A 1 pgW pjn;let l:=A 2 payQ k;let m:=A 3 paxn l;let n:=D 5 j m;let o:=A 2 puU pQs;let p:=A 2 pd2 pazK;let q:=A 3 o p;let r:=C 6 q pazy;let s:=B 12 n r;let t:=S 5 s paQt;D 27 i t
abbrev paQu:=let i:=A 3 pazC pazC;let j:=A 3 pazG pazG;let k:=A 6 i j;let l:=A 19 pazH pazH;let m:=A 20 pazJ pazJ;let n:=C 40 l m;let o:=A 78 k n;let p:=C 23 paQp paQr;let q:=A 45 paQo p;let r:=A 90 o q;let s:=B 38 pazQ pazQ;let t:=B 55 pazS pazS;let u:=T 110 s t;A 186 r u
lemma paQv:Aug 67 67 131 2236 0 0 0:=let i:=A 62 pV4 pV4;let j:=A 123 i pax2;let k:=C 247 paPM j;let l:=B 503 k paPV;let m:=G 243 paP2 paP6;let n:=A 13 payJ payJ;let o:=A 14 payO payO;let p:=D 28 n o;let q:=B 67 p paP8;let r:=S 88 q paQc;let s:=A 44 paQk paQm;let t:=A 88 paQi s;let u:=C 176 r t;let v:=B 366 u paQu;let w:=A 751 m v;E 1246 l w
end Deficit17.Trees

namespace Deficit17

theorem span_45_133 : CriticalTensor.Spans 45 133 175 2984 :=
  CriticalAugmented.zero_iff_spans.mp Trees.paBd

theorem span_47_117 : CriticalTensor.Spans 47 117 161 2741 :=
  CriticalAugmented.zero_iff_spans.mp Trees.paGi

theorem span_49_107 : CriticalTensor.Spans 49 107 153 2613 :=
  CriticalAugmented.zero_iff_spans.mp Trees.paHb

theorem span_53_91 : CriticalTensor.Spans 53 91 141 2403 :=
  CriticalAugmented.zero_iff_spans.mp Trees.paH9

theorem span_57_81 : CriticalTensor.Spans 57 81 135 2300 :=
  CriticalAugmented.zero_iff_spans.mp Trees.paI7

theorem span_59_77 : CriticalTensor.Spans 59 77 133 2263 :=
  CriticalAugmented.zero_iff_spans.mp Trees.paJE

theorem span_61_75 : CriticalTensor.Spans 61 75 133 2279 :=
  CriticalAugmented.zero_iff_spans.mp Trees.paKh

theorem span_63_71 : CriticalTensor.Spans 63 71 131 2228 :=
  CriticalAugmented.zero_iff_spans.mp Trees.paO3

theorem span_65_69 : CriticalTensor.Spans 65 69 131 2234 :=
  CriticalAugmented.zero_iff_spans.mp Trees.paPL

theorem span_67_67 : CriticalTensor.Spans 67 67 131 2236 :=
  CriticalAugmented.zero_iff_spans.mp Trees.paQv

def cases : List (ℕ × ℕ × ℕ × ℕ) := [
  (45,133,175,2984),
  (47,117,161,2741),
  (49,107,153,2613),
  (53,91,141,2403),
  (57,81,135,2300),
  (59,77,133,2263),
  (61,75,133,2279),
  (63,71,131,2228),
  (65,69,131,2234),
  (67,67,131,2236)]

theorem count : cases.length = 10 ∧ cases.Nodup := by decide +kernel

theorem spans (a b c r : ℕ) (mem : (a,b,c,r) ∈ cases) :
    CriticalTensor.Spans a b c r := by
  have all : ∀ p ∈ cases, CriticalTensor.Spans p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [cases,List.forall_mem_cons]
    exact ⟨span_45_133,
      span_47_117,
      span_49_107,
      span_53_91,
      span_57_81,
      span_59_77,
      span_61_75,
      span_63_71,
      span_65_69,
      span_67_67,by simp⟩
  exact all _ mem

end Deficit17

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact Deficit17.spans
