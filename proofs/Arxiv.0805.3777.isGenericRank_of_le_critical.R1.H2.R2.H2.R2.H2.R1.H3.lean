import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R1

/- At each starting width the exact arithmetic count is checked
together with an ordinary or a coupled augmented tangent tree.
The split construction follows Abo, Ottaviani and Peterson,
arXiv math/0607191, and the coupled extension in the earlier
Friedland record-minimum proofs. -/

/- Uniform tangent spanning from finite base, border and cross configurations. -/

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

/- Seven square seed configurations.
Proofs use the three-factor augmented induction of Abo, Ottaviani and
Peterson, Theorem 3.5, https://arxiv.org/abs/math/0607191, as well as the
explicit 2 × 2 × 3 partial configuration. Each split is checked directly. -/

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

/- Initial square spans for first dimensions eight, nine and ten.
A pair of fixed points transfers two scalar conditions between summands.
The masked induction below keeps track of the resulting zero entries. -/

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

/- # Finite seed rule for rectangular pairs of even gap

Write a = 2k and gap = 2g. The predicted rank is a linear function of
the middle side plus the ceiling of k((k−1)²−g²)/(b+g+k−1). This
correction vanishes identically at the largest allowed gap.
-/

namespace CriticalTensor.RectTail

def rank (a b gap : ℕ) : ℕ := a*b*(b+gap) ⌈/⌉ (a+b+(b+gap)-2)

def correction (a gap : ℕ) : ℕ := (a/2)*((a/2-1)^2-(gap/2)^2)

def threshold (a gap : ℕ) : ℕ := correction a gap - (gap/2+(a/2-1))

def Starts (a gap b : ℕ) : Prop := b<a+2 ∨ rank a b gap ≠ rank a (b-2) gap + a

instance (a gap b : ℕ) : Decidable (Starts a gap b) := by unfold Starts; infer_instance

end CriticalTensor.RectTail

/- # The rank increments at gap a−3

Set H=2a−5 and D=2b+H. Four times the volume equals
D·a(2b−1)+aH. The integer part of (aH−1)/D therefore controls all
deviations from linear growth. It decreases by at most one when
the middle width increases by two.
-/

namespace CriticalTensor.RectTail

def gapQ (a b : ℕ) : ℕ := (a*(2*a-5)-1)/(2*b+(2*a-5))

private theorem gapQ_spec {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) :
    gapQ a b * (2*b+(2*a-5)) < a*(2*a-5) ∧
      a*(2*a-5) ≤ (gapQ a b+1)*(2*b+(2*a-5)) := by
  have pos := Nat.mul_pos (show 0<a by omega) (show 0<2*a-5 by omega)
  have den : 0 < 2*b+(2*a-5) := by omega
  have id := Nat.div_add_mod' (a*(2*a-5)-1) (2*b+(2*a-5))
  have rem := Nat.mod_lt (a*(2*a-5)-1) den
  unfold gapQ
  rw [Nat.add_mul,one_mul]
  omega

/-- Exact integer formula, including every width below the stable range. -/
theorem gap_rank {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) :
    rank a b (a-3) = (a*(2*b-1)+gapQ a b)/4+1 := by
  let D := 2*b+(2*a-5)
  let K := a*(2*b-1)
  let N := a*b*(b+(a-3))
  let u := K+gapQ a b
  have dp : 0<D := by dsimp [D];omega
  have id : 4*N=D*K+a*(2*a-5) := by
    have h₁ := congrArg (fun z : ℕ => 4*a*b*z) (Nat.sub_add_cancel (by omega : 3≤a))
    have h₂ := congrArg (fun z : ℕ => 2*a*b*z) (Nat.sub_add_cancel (by omega : 5≤2*a))
    have h₃ := congrArg (fun z : ℕ => D*a*z) (Nat.sub_add_cancel (by omega : 1≤2*b))
    dsimp only [N,D,K] at h₃ ⊢
    nlinarith only [h₁,h₂,h₃]
  obtain ⟨lo,hi⟩ := gapQ_spec ha hb
  change gapQ a b*D < a*(2*a-5) at lo
  change a*(2*a-5) ≤ (gapQ a b+1)*D at hi
  have left : D*u<4*N := by dsimp only [u];nlinarith only [id,lo]
  have right : 4*N≤D*(u+1) := by dsimp only [u];nlinarith only [id,hi]
  unfold rank
  rw [show a+b+(b+(a-3))-2=D by dsimp [D];omega]
  change N ⌈/⌉ D = u/4+1
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul dp).mpr
    nlinarith only [right,Nat.mul_le_mul_left D (show u+1≤4*(u/4+1) by omega)]
  · by_contra! bad
    have no := (ceilDiv_le_iff_le_mul dp).mp (show N ⌈/⌉ D ≤ u/4 by omega)
    nlinarith only [no,left,Nat.mul_le_mul_left D (show 4*(u/4)≤u by omega)]

theorem gapQ_initial {a : ℕ} (ha : 4 ≤ a) : gapQ a a = (a-2)/2 := by
  let t := (a-2)/2
  let h := 2*a-5
  have hEq : h+5=2*a := by dsimp [h];omega
  have den : 0<2*a+h := by omega
  have lo := Nat.mul_le_mul_right (2*a+h) (show 2*t+2≤a by dsimp [t];omega)
  have hi := Nat.mul_le_mul_right (2*a+h) (show a≤2*t+3 by dsimp [t];omega)
  have eq := congrArg (a*·) hEq
  have l : t*(2*a+h)<a*h := by nlinarith only [lo,eq,hEq,ha]
  have u : a*h≤(t+1)*(2*a+h) := by nlinarith only [hi,eq,hEq,ha]
  change (a*h-1)/(2*a+h)=t
  apply Nat.le_antisymm
  · have := (Nat.div_lt_iff_lt_mul den).mpr (show a*h-1<(t+1)*(2*a+h) by omega)
    omega
  · exact (Nat.le_div_iff_mul_le den).mpr (by omega)

theorem gapQ_bound {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) :
    gapQ a b ≤ (a-2)/2 := by
  rw [← gapQ_initial ha]
  exact Nat.div_le_div_left (by omega : 2*a+(2*a-5) ≤ 2*b+(2*a-5)) (by omega)

theorem gapQ_step {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) :
    gapQ a (b+2) ≤ gapQ a b ∧ gapQ a b ≤ gapQ a (b+2)+1 := by
  refine ⟨Nat.div_le_div_left (by omega : 2*b+(2*a-5) ≤ 2*(b+2)+(2*a-5)) (by omega),?_⟩
  by_contra! bad
  let D := 2*b+(2*a-5)
  have lo := (gapQ_spec ha hb).1
  have hi := (gapQ_spec ha (show a≤b+2 by omega)).2
  have bound := gapQ_bound ha (show a≤b+2 by omega)
  have big := Nat.mul_le_mul_right D bad
  change gapQ a b*D < a*(2*a-5) at lo
  rw [show 2*(b+2)+(2*a-5)=D+4 by dsimp [D];omega,Nat.mul_add] at hi
  change (gapQ a (b+2)+1+1)*D ≤ gapQ a b*D at big
  rw [Nat.succ_mul] at big
  have lower : 2*a≤D := by dsimp [D];omega
  omega

/-- The increment is a−1 precisely when the quotient decreases at
a multiple of four. In every other step it equals a. -/
theorem gap_increment {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) :
    rank a (b+2) (a-3) = rank a b (a-3)+a -
      (if gapQ a (b+2)<gapQ a b ∧ (a*(2*b-1)+gapQ a b)%4=0 then 1 else 0) := by
  rw [gap_rank ha (by omega : a≤b+2),gap_rank ha hb,
    show 2*(b+2)-1=2*b-1+4 by omega,Nat.mul_add]
  obtain ⟨lo,hi⟩ := gapQ_step ha hb
  split <;> omega

/-- The least width where the quotient falls below t. -/
def gapCut (a t : ℕ) : ℕ := ((a-t)*(2*a-5)) ⌈/⌉ (2*t)

theorem gapCut_le_iff {a b t : ℕ} (ha : 4 ≤ a) (ht : 0<t) :
    gapCut a t ≤ b ↔ gapQ a b < t := by
  have pos := Nat.mul_pos (show 0<a by omega) (show 0<2*a-5 by omega)
  rw [gapCut,ceilDiv_le_iff_le_mul (by omega : 0<2*t),gapQ,
    Nat.div_lt_iff_lt_mul (by omega : 0<2*b+(2*a-5)),Nat.sub_mul,Nat.mul_add t,
    show t*(2*b)=2*t*b by ring]
  omega

private theorem gap_crossing {a b t : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) (ht : 0<t) :
    (b+2=gapCut a t ∨ b+2=gapCut a t+1) ↔
    t=gapQ a b ∧ gapQ a (b+2)<gapQ a b := by
  have prev := gapCut_le_iff (b:=b) ha ht
  have curr := gapCut_le_iff (b:=b+2) ha ht
  have step := gapQ_step ha hb
  omega

/-- All starts arise from two initial widths and the level crossings.
At each positive level test just the first crossing width and its successor. -/
theorem gap_starts_iff {a d : ℕ} (ha : 4 ≤ a) (hd : a ≤ d) :
    Starts a (a-3) d ↔ d<a+2 ∨
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ (a-2)/2 ∧
        (d=gapCut a t ∨ d=gapCut a t+1) ∧ (a*(2*d-1)+t)%4=0 := by
  by_cases low : d<a+2
  · exact iff_of_true (Or.inl low) (Or.inl low)
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, d=b+2 := ⟨d-2,by omega⟩
  have hb : a≤b := by omega
  have step := gap_increment ha hb
  have div : ∀ t, (a*(2*(b+2)-1)+t)%4=(a*(2*b-1)+t)%4 := by
    intro t
    rw [show 2*(b+2)-1=2*b-1+4 by omega,Nat.mul_add]
    omega
  rw [Starts,or_iff_right low,or_iff_right low,Nat.add_sub_cancel]
  constructor
  · intro bad
    split at step
    · rename_i hit
      exact ⟨gapQ a b,by omega,gapQ_bound ha hb,
        (gap_crossing ha hb (by omega)).mpr ⟨rfl,hit.1⟩,by rw [div];exact hit.2⟩
    · exact (bad step).elim
  · rintro ⟨t,pos,_,cross,mod⟩
    obtain ⟨rfl,drop⟩ := (gap_crossing ha hb pos).mp cross
    rw [div] at mod
    rw [if_pos ⟨drop,mod⟩] at step
    omega

/-- The smallest positive residue level that can trigger a start. -/
def gapLevel (a : ℕ) : ℕ := if a%2=1 then 1 else if a%4=2 then 2 else 4

def gapThreshold (a : ℕ) : ℕ := gapCut a (gapLevel a)

theorem gapLevel_pos (a : ℕ) : 0<gapLevel a := by
  unfold gapLevel
  split_ifs <;> omega

private theorem even_residue {a d t : ℕ} (ea : a%2=0) (hd : 1 ≤ d) :
    (a*(2*d-1)+t)%4=0 ↔ t%4=a%4 := by
  have step := congrArg (a*·) (Nat.sub_add_cancel (by omega : 1 ≤ 2*d))
  have even := congrArg (·*d) (show a=2*(a/2) by omega)
  have eq : a*(2*d-1)+a=4*(a/2*d) := by nlinarith only [step,even]
  omega

theorem gapLevel_le {a d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    (hit : (a*(2*d-1)+t)%4=0) : gapLevel a ≤ t := by
  unfold gapLevel
  split
  · exact ht
  · have := (even_residue (by omega : a%2=0) hd).mp hit
    split <;> omega

/-- The threshold uses level 1 for odd a, level 2 when a is twice
an odd number, and level 4 when a is divisible by four. -/
theorem gap_start_bound {a d : ℕ} (ha : 4 ≤ a) (hd : a ≤ d) (first : Starts a (a-3) d) :
    d ≤ max a (gapThreshold a)+1 := by
  rcases (gap_starts_iff ha hd).mp first with early|⟨t,ht,_,cross,hit⟩
  · omega
  have least := gapLevel_le (by omega : 1 ≤ d) ht hit
  have lim : gapQ a (gapThreshold a) < gapLevel a :=
    (gapCut_le_iff ha (gapLevel_pos a)).mp le_rfl
  have cut : gapCut a t ≤ gapThreshold a := (gapCut_le_iff ha ht).mpr (lim.trans_le least)
  omega

theorem gap_rank_add_two {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) (high : gapThreshold a ≤ b) :
    rank a (b+2) (a-3)=rank a b (a-3)+a := by
  by_contra bad
  have start : Starts a (a-3) (b+2) := Or.inr (by simpa using bad)
  have := gap_start_bound ha (by omega : a≤b+2) start
  omega

/-- Only the starts are needed to propagate any given width. -/
theorem gap_origin {a : ℕ} (ha : 4 ≤ a) (b : ℕ) (hb : a ≤ b) :
    ∃ d t : ℕ, a ≤ d ∧ d ≤ max a (gapThreshold a)+1 ∧ Starts a (a-3) d ∧
      b=d+2*t ∧ rank a b (a-3)=rank a d (a-3)+a*t := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases start : Starts a (a-3) b
    · exact ⟨b,0,hb,gap_start_bound ha hb start,start,by simp,by simp⟩
    unfold Starts at start
    push Not at start
    obtain ⟨d,t,hd,bound,first,eq,rk⟩ := ih (b-2) (by omega) (by omega)
    refine ⟨d,t+1,hd,bound,first,by omega,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,← rk]
    exact start.2

end CriticalTensor.RectTail

/- # Exact starts at gap a−3

As the middle width increases by two, the predicted rank increases
by a or by a−1. The smaller increment picks out the start of a new
run. A separate quotient formula locates all such changes directly.
-/

namespace CriticalTensor.RectTail

/-- The first dimension, middle width and predicted rank at each start. -/
def gapCases : List (ℕ × ℕ × ℕ) := [
  (4,4,8), (4,5,10), (5,5,12), (5,6,15), (5,10,24),
  (6,6,18), (6,7,20), (6,8,23), (7,7,24), (7,8,27),
  (7,27,93), (8,8,31), (8,9,35), (9,9,40), (9,10,44),
  (9,13,57), (9,52,232), (10,10,49), (10,11,54), (10,30,148),
  (10,31,153), (11,11,59), (11,12,65), (11,24,130), (11,85,465),
  (12,12,71), (12,13,77), (12,19,112), (12,20,118), (13,13,83),
  (13,14,90), (13,18,115), (13,35,225), (13,126,816), (14,14,97),
  (14,15,104), (14,16,110), (14,17,117), (14,69,480), (14,70,487),
  (15,15,111), (15,16,118), (15,25,185), (15,50,372), (15,175,1309),
  (16,16,126), (16,17,134), (16,41,325), (16,42,333)
]

theorem gap_distinct_count : gapCases.Nodup ∧ gapCases.length = 49 := by decide +kernel

def gapCases12 : List (ℕ × ℕ × ℕ) := [
  (4,4,8), (4,5,10), (5,5,12), (5,6,15), (5,10,24),
  (6,6,18), (6,7,20), (6,8,23), (7,7,24), (7,8,27),
  (7,27,93), (8,8,31), (8,9,35), (9,9,40), (9,10,44),
  (9,13,57), (9,52,232), (10,10,49), (10,11,54), (10,30,148),
  (10,31,153), (11,11,59), (11,12,65), (11,24,130), (11,85,465),
  (12,12,71), (12,13,77), (12,19,112), (12,20,118)
]

def gapCasesHigh : List (ℕ × ℕ × ℕ) := [
  (13,13,83), (13,14,90), (13,18,115), (13,35,225), (13,126,816),
  (14,14,97), (14,15,104), (14,16,110), (14,17,117), (14,69,480),
  (14,70,487), (15,15,111), (15,16,118), (15,25,185), (15,50,372),
  (15,175,1309), (16,16,126), (16,17,134), (16,41,325), (16,42,333)
]

theorem gap_partition : gapCases=gapCases12 ++ gapCasesHigh := by rfl

def gapRow (a : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range (max a (gapThreshold a)+2)).filter fun b =>
    decide (a ≤ b ∧ Starts a (a-3) b)).map fun b => (a,b,rank a b (a-3))

def gapCensus (lo hi : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range (hi+1)).filter fun a => decide (lo ≤ a)).flatMap gapRow

theorem gapCensus_mem {lo hi : ℕ} (base : 4 ≤ lo) (a b r : ℕ) :
    (a,b,r) ∈ gapCensus lo hi ↔
      lo ≤ a ∧ a ≤ hi ∧ a ≤ b ∧ Starts a (a-3) b ∧ r=rank a b (a-3) := by
  simp only [gapCensus,gapRow,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
    decide_eq_true_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨u,⟨high,low⟩,d,⟨_,hd,first⟩,rfl,rfl,rfl⟩
    exact ⟨low,by omega,hd,first,rfl⟩
  rintro ⟨low,high,hb,first,rfl⟩
  have bound := gap_start_bound (base.trans low) hb first
  exact ⟨a,⟨by omega,low⟩,b,⟨by omega,hb,first⟩,rfl,rfl,rfl⟩

theorem gap_enumeration : gapCensus 4 16 = gapCases := by decide +kernel
theorem gap_enumeration12 : gapCensus 4 12 = gapCases12 := by decide +kernel
theorem gap_enumerationHigh : gapCensus 13 16 = gapCasesHigh := by decide +kernel

/-- Exactly 49 starts in the full range, with 29 in the initial range. -/
theorem gap_mem_iff (a b r : ℕ) :
    (a,b,r) ∈ gapCases ↔
      4 ≤ a ∧ a ≤ 16 ∧ a ≤ b ∧ Starts a (a-3) b ∧ r=rank a b (a-3) := by
  rw [← gap_enumeration,gapCensus_mem le_rfl]

theorem gap_mem12_iff (a b r : ℕ) :
    (a,b,r) ∈ gapCases12 ↔
      4 ≤ a ∧ a ≤ 12 ∧ a ≤ b ∧ Starts a (a-3) b ∧ r=rank a b (a-3) := by
  rw [← gap_enumeration12,gapCensus_mem le_rfl]

theorem gap_memHigh_iff (a b r : ℕ) :
    (a,b,r) ∈ gapCasesHigh ↔
      13 ≤ a ∧ a ≤ 16 ∧ a ≤ b ∧ Starts a (a-3) b ∧ r=rank a b (a-3) := by
  rw [← gap_enumerationHigh,gapCensus_mem (by decide : 4 ≤ 13)]

end CriticalTensor.RectTail

/- Additional exceptional-gap starts above first dimension sixteen. -/

namespace GapMore.Trees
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

private theorem I {a d b c m n u v e x y z : ℕ} (k r s : ℕ)
    (f : M a b c r (k+s) m n e x y z) (g : M d b c s (k+r) u v e (x+a) y z) :
    M (a+d) b c (r+s) k (m+u) (n+v) e x y z := by
  refine Masked.split_first (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem J {a d b c m n u v e x y z : ℕ} (k r s : ℕ)
    (f : M a b c r m (k+s) n e x y z) (g : M a d c s u (k+r) v e x (y+b) z) :
    M a (b+d) c (r+s) (m+u) k (n+v) e x y z := by
  refine Masked.split_second (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem K {a d b c m n u v e x y z : ℕ} (k r s : ℕ)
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

private theorem A {a d b c m n u v : ℕ} (k s : ℕ) {r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V (U f)) g

private theorem B {a d b c m n u v : ℕ} (k s : ℕ) {r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug d a b s (k+r) u v) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V (U f)) (V (U g))

private theorem C {a d b c m n u v : ℕ} (k s : ℕ) {r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a d b s u (k+r) v) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V (U f)) (V g)

private theorem D {a d b c m n u v : ℕ} (k s : ℕ) {r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a d b s u (k+r) v) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V f) (V g)

private theorem E {a d b c m n u v : ℕ} (k s : ℕ) {r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug d a c s (k+r) u v) :
    Aug a (b+d) c (r+s) (m+u) k (n+v) := Y k r s (U f) (U g)

private theorem F {a d b c m n u v : ℕ} (k s : ℕ) {r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug a d c s u (k+r) v) :
    Aug a (b+d) c (r+s) (m+u) k (n+v) := Y k r s (U f) g

private theorem G {a d b c m n u v : ℕ} (k s : ℕ) {r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a b d s u v (k+r)) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V f) g

private theorem H {a d b c m n u v : ℕ} (k s : ℕ) {r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug b a d s v u (k+r)) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V (U f)) (U g)

private theorem L {a d b c m n u v : ℕ} (k s : ℕ) {r : ℕ}
    (f : Aug c b a r (k+s) n m) (g : Aug d a b s (k+r) u v) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (U (V (U f))) (V (U g))

private theorem O {a d b c m n u v : ℕ} (k s : ℕ) {r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug d b a s (k+r) v u) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V (U f)) (U (V (U g)))

private theorem S {a d b c m n u v : ℕ} (k s : ℕ) {r : ℕ}
    (f : Aug c b a r (k+s) n m) (g : Aug a b d s u v (k+r)) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (U (V (U f))) g

private theorem T {a d b c m n u v : ℕ} (k s : ℕ) {r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug d a b s (k+r) u v) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := Z k r s (V f) (V (U g))

private theorem W {a d b c m n u v : ℕ} (k s : ℕ) {r : ℕ}
    (f : Aug a c b r (k+s) n m) (g : Aug d b c s (k+r) u v) :
    Aug (a+d) b c (r+s) k (m+u) (n+v) := X k r s (V f) g

/- Each local chain gives its children in dependency order. -/

lemma pa: Aug 1 2 2 0 2 0 1:=matrix_leaf (by decide)
lemma pb: Aug 2 2 2 0 1 1 2:=L 2 0 pa pa
lemma pc: Aug 2 2 3 0 1 2 2:=A 2 0 pa pb
lemma pd: Aug 2 3 4 0 2 4 2:=D 2 0 pc pc
lemma pe: Aug 3 4 4 0 8 2 4:=E 2 0 pd pd
lemma pf: Aug 2 2 4 0 2 2 2:=Z 2 0 0 pb pb
lemma pg: Aug 2 4 4 0 4 2 4:=Y 2 0 0 pf pf
lemma ph: Aug 1 2 2 1 1 0 0:=matrix_leaf (by decide)
lemma pi: Aug 2 2 2 1 0 1 1:=E 1 0 ph pa
lemma pj: Aug 1 2 2 0 0 0 2:=matrix_leaf (by decide)
lemma pk: Aug 2 2 2 0 0 2 2:=X 0 0 0 pj (V pj)
lemma pl: Aug 2 2 4 1 1 2 1:=Z 1 1 0 (U pi) pk
lemma pm: Aug 2 4 4 2 2 1 2:=Y 1 1 1 pl pl
lemma pn: Aug 4 4 4 2 2 3 6:=X 2 0 2 pg pm
lemma po: Aug 4 4 7 2 4 7 6:=A 6 2 pe pn
lemma pp: Aug 2 2 3 1 1 1 1:=H 1 1 pa pi
lemma pq: Aug 2 3 4 1 2 3 1:=D 1 0 pp pc
lemma pr: Aug 2 2 3 0 0 3 2:=A 2 0 pa pk
lemma ps: Aug 1 2 2 0 4 0 0:=matrix_leaf (by decide)
lemma pt: Aug 2 2 2 0 0 0 4:=X 0 0 0 pj pj
lemma pu: Aug 2 2 3 0 0 0 4:=A 4 0 ps pt
lemma pv: Aug 2 3 4 0 3 6 0:=C 0 0 pr pu
lemma pw: Aug 3 4 4 1 9 1 2:=B 2 0 pq pv
lemma px: Aug 2 2 4 0 1 3 2:=Z 2 0 0 pb pk
lemma py: Aug 2 4 4 1 2 2 3:=Y 2 1 0 pl px
lemma pz: Aug 1 2 2 0 0 1 2:=matrix_leaf (by decide)
lemma pA: Aug 2 2 3 1 0 2 1:=A 1 1 pa pi
lemma pB: Aug 2 2 3 0 3 3 0:=two_two_three
lemma pC: Aug 2 3 4 1 3 1 2:=D 2 0 pA pB
lemma pD: Aug 2 3 4 0 4 4 1:=B 1 0 pc pc
lemma pE: Aug 3 4 4 1 5 3 3:=E 3 0 pC pD
lemma pF: Aug 2 2 4 0 2 4 1:=D 1 0 pb pb
lemma pG: Aug 2 4 4 0 6 2 3:=Y 2 0 0 pf (U pF)
lemma pH: Aug 4 4 4 0 5 5 6:=L 6 0 pG pG
lemma pI: Aug 2 2 4 0 3 3 1:=Z 1 0 0 (U (V pb)) (V pb)
lemma pJ: Aug 2 4 4 0 4 3 3:=Y 3 0 0 px pI
lemma pK: Aug 2 2 4 0 0 0 4:=Z 4 0 0 pt pt
lemma pL: Aug 2 2 4 0 0 4 2:=Z 2 0 0 pk pk
lemma pM: Aug 2 4 4 0 4 0 6:=Y 0 0 0 pK (U pL)
lemma pN: Aug 4 4 4 0 3 4 9:=E 4 0 pJ pM
lemma pO: Aug 2 4 4 0 8 2 2:=E 2 0 pF pF
lemma pP: Aug 2 2 4 0 3 5 0:=A 0 0 pj pB
lemma pQ: Aug 2 4 4 0 8 1 3:=T 3 0 pI pP
lemma pR: Aug 4 4 4 0 3 5 8:=B 8 0 pO pQ
lemma pS: Aug 4 4 8 2 5 8 6:=Z 6 0 2 pR pn
lemma pT: Aug 4 8 8 2 15 5 15:=let a:=Z 9 0 0 (U pN) pN;Y 5 0 2 a (U pS)
lemma pU: Aug 4 4 4 0 4 5 7:=X 4 0 0 pJ pg
lemma pV: Aug 2 4 4 1 4 2 2:=Y 2 1 0 pl pI
lemma pW: Aug 2 4 4 1 4 1 3:=F 1 0 pl pf
lemma pX: Aug 4 4 4 2 3 3 5:=X 3 1 1 pV pW
lemma pY: Aug 4 4 8 2 7 8 5:=Z 5 0 2 pU pX
lemma pZ: Aug 8 8 15 15 17 17 17:=let a:=X 0 0 0 pz pj;let b:=Z 4 0 0 a pt;let c:=F 1 0 px b;let d:=X 2 1 0 py c;let e:=S 8 1 pw d;let f:=C 2 2 po e;let g:=A 5 0 pE pH;let h:=D 6 1 po g;let i:=E 8 3 f h;let j:=Z 4 2 2 pn pn;let k:=Y 4 2 4 pY j;let l:=X 9 2 6 pT k;A 17 8 i l
lemma paa: Aug 4 4 7 2 5 6 6:=H 6 2 pe pn
lemma pab: Aug 1 2 3 0 1 0 2:=matrix_leaf (by decide)
lemma pac: Aug 1 2 3 0 3 0 1:=matrix_leaf (by decide)
lemma pad: Aug 2 3 3 0 3 1 3:=C 3 0 pac pB
lemma pae: Aug 2 3 4 0 3 5 1:=C 1 0 pab pad
lemma paf: Aug 1 2 4 0 2 0 2:=matrix_leaf (by decide)
lemma pag: Aug 4 4 4 1 3 3 8:=let a:=F 1 1 paf pC;X 3 1 0 a pg
lemma pah: Aug 2 3 4 1 4 3 0:=B 0 0 pA pc
lemma pai: Aug 1 2 3 0 2 2 0:=matrix_leaf (by decide)
lemma paj: Aug 2 3 3 0 3 2 2:=F 2 0 pai pc
lemma pak: Aug 3 3 4 0 3 5 3:=B 3 0 paj pad
lemma pal: Aug 3 4 5 1 6 3 4:=C 4 0 pah pak
lemma pam: Aug 4 4 5 1 5 6 5:=B 5 1 pG pE
lemma pan: Aug 4 5 7 2 8 9 5:=C 5 1 pal pam
lemma pao: Aug 1 4 5 0 12 2 0:=matrix_leaf (by decide)
lemma pap: Aug 2 2 4 0 2 6 0:=T 0 0 pt pk
lemma paq: Aug 2 2 3 0 2 4 0:=B 0 0 pj pk
lemma par: Aug 2 3 4 1 5 1 1:=T 1 0 pp paq
lemma pas: Aug 2 4 5 1 11 1 1:=C 1 1 pap par
lemma pat: Aug 3 4 5 1 11 3 1:=X 11 0 1 pao pas
lemma pau: Aug 2 4 5 1 5 4 1:=D 1 1 pf pC
lemma pav: Aug 2 3 4 0 6 0 3:=D 3 0 pB pB
lemma paw: Aug 2 4 5 0 6 7 0:=D 0 0 pK pav
lemma pax: Aug 4 4 5 1 5 11 1:=X 5 1 0 pau paw
lemma pay: Aug 4 5 7 2 8 2 10:=C 10 1 pat pax
lemma paz: Aug 5 7 8 4 11 15 6:=B 6 2 pan pay
lemma paA: Aug 7 8 9 8 28 9 7:=let a:=E 2 0 pq pae;let b:=A 7 1 a pag;let c:=C 3 2 paa b;B 7 4 c paz
lemma paB: Aug 1 2 2 1 1 0 1:=matrix_leaf (by decide)
lemma paC: Aug 2 2 2 1 1 1 1:=W 1 0 paB pa
lemma paD: Aug 4 4 4 1 3 4 7:=let a:=Z 1 1 0 paC pb;let b:=Y 2 1 0 a px;X 3 1 0 b pg
lemma paE: Aug 4 4 8 2 7 7 6:=Z 6 1 1 (U paD) paD
lemma paF: Aug 4 4 8 2 6 7 6:=Z 6 0 2 pR (U pn)
lemma paG: Aug 1 2 2 0 1 1 1:=matrix_leaf (by decide)
lemma paH: Aug 2 2 3 0 2 3 1:=C 1 0 paG pb
lemma paI: Aug 2 3 4 1 2 2 2:=D 2 0 pA paH
lemma paJ: Aug 2 3 4 0 3 2 3:=D 3 0 pB pr
lemma paK: Aug 4 4 5 2 3 8 3:=let a:=E 2 0 paI paJ;B 3 1 pW a
lemma paL: Aug 4 4 5 1 5 9 3:=let a:=D 3 0 paH paH;let b:=E 3 0 pC a;B 3 1 pg b
lemma paM: Aug 4 5 8 3 8 6 7:=D 7 1 paK paL
lemma paN: Aug 2 4 4 0 2 3 4:=Y 3 0 0 px px
lemma paO: Aug 3 4 4 1 1 4 5:=B 5 0 par pav
lemma paP: Aug 4 4 5 1 7 9 1:=B 1 1 paN paO
lemma paQ: Aug 2 4 4 0 6 1 4:=E 1 0 px px
lemma paR: Aug 2 3 4 0 6 4 0:=B 0 0 pr pr
lemma paS: Aug 3 4 4 1 5 1 5:=B 5 0 par paR
lemma paT: Aug 4 4 5 1 2 9 5:=B 5 1 paQ paS
lemma paU: Aug 4 5 8 2 9 6 8:=D 8 1 paP paT
lemma paV: Aug 8 8 9 9 11 27 8:=let a:=Y 5 2 2 paE paF;let b:=E 6 2 paM paU;B 8 5 a b
lemma paW: Aug 4 8 8 4 12 5 12:=Y 5 2 2 paF paF
lemma paX: Aug 5 8 8 4 12 7 16:=E 7 2 paU paU
lemma paY: Aug 3 4 4 0 7 3 4:=E 3 0 pae paJ
lemma paZ: Aug 1 3 4 0 3 3 0:=matrix_leaf (by decide)
lemma pba: Aug 3 3 4 1 2 6 1:=X 2 0 1 paZ pq
lemma pbb: Aug 3 4 5 1 8 4 2:=B 2 1 paJ pba
lemma pbc: Aug 3 4 4 1 5 2 4:=E 2 0 pq paJ
lemma pbd: Aug 4 4 5 1 3 8 5:=B 5 1 paQ pbc
lemma pbe: Aug 4 5 7 2 7 7 7:=C 7 1 pbb pbd
lemma pbf: Aug 1 3 4 0 6 2 0:=matrix_leaf (by decide)
lemma pbg: Aug 3 3 4 1 3 5 1:=E 5 1 pbf par
lemma pbh: Aug 3 4 5 1 9 2 3:=B 3 1 pD pbg
lemma pbi: Aug 3 4 4 2 2 2 4:=E 2 1 pC pC
lemma pbj: Aug 4 4 5 2 4 8 2:=B 2 2 pg pbi
lemma pbk: Aug 1 2 3 0 0 0 2:=matrix_leaf (by decide)
lemma pbl: Aug 2 3 3 0 3 0 4:=E 0 0 pbk pr
lemma pbm: Aug 2 3 5 0 3 8 0:=D 0 0 pu pbl
lemma pbn: Aug 2 2 3 2 0 1 0:=A 0 1 ph pi
lemma pbo: Aug 2 3 3 2 3 0 0:=E 0 2 pai pbn
lemma pbp: Aug 1 3 3 0 3 0 2:=matrix_leaf (by decide)
lemma pbq: Aug 3 3 3 0 1 3 5:=E 3 0 pbp pad
lemma pbr: Aug 3 3 5 2 1 3 3:=A 3 0 pbo pbq
lemma pbs: Aug 3 5 5 2 11 1 3:=E 1 2 pbm pbr
lemma pbt: Aug 2 3 4 0 4 0 4:=D 4 0 paq paq
lemma pbu: Aug 2 4 5 0 4 8 0:=D 0 0 pK pbt
lemma pbv: Aug 3 4 5 1 3 4 5:=C 5 1 pav pbg
lemma pbw: Aug 4 5 5 1 12 3 5:=E 3 1 pbu pbv
lemma pbx: Aug 5 5 7 3 6 6 10:=L 10 1 pbs pbw
lemma pby: Aug 7 9 9 10 29 7 8:=let a:=A 5 2 paY pX;let b:=D 5 2 a pbe;let c:=C 7 2 pbh pbj;let d:=C 3 3 c pbx;E 7 6 b d
lemma pbz: Aug 2 3 4 0 4 3 2:=T 2 0 pc paH
lemma pbA: Aug 3 4 4 0 3 4 6:=E 4 0 pbz pbt
lemma pbB: Aug 4 4 5 1 6 9 2:=B 2 0 py pbA
lemma pbC: Aug 3 4 5 1 5 5 3:=B 3 1 pbt pbg
lemma pbD: Aug 4 5 5 2 9 4 4:=E 4 1 pau pbC
lemma pbE: Aug 5 5 8 4 8 8 7:=B 7 2 pbD pbD
lemma pbF: Aug 8 9 9 11 28 9 9:=let a:=C 4 2 paF paU;let b:=D 7 1 paK pbB;let c:=C 5 4 b pbE;E 9 7 a c
lemma pbG: Aug 4 4 4 0 4 6 6:=X 4 0 0 pJ pJ
lemma pbH: Aug 4 4 4 2 3 4 4:=X 3 1 1 pV pV
lemma pbI: Aug 4 4 8 2 8 9 4:=Z 4 0 2 pbG (U pbH)
lemma pbJ: Aug 4 4 4 2 1 4 6:=X 1 1 1 py py
lemma pbK: Aug 8 8 8 8 9 10 23:=let a:=Z 4 2 2 pn pbJ;let b:=Y 5 2 4 pbI a;X 9 2 6 pT b
lemma pbL: Aug 4 8 8 4 14 4 12:=E 4 2 paF paF
lemma pbM: Aug 8 9 16 19 20 16 17:=let a:=E 5 3 paM paM;let b:=B 8 6 pbL a;D 17 9 b paV
lemma pbN: Aug 4 4 4 2 2 2 7:=X 2 0 2 pM (V pm)
lemma pbO: Aug 4 4 8 2 5 6 7:=Z 7 0 2 pN pbN
lemma pbP: Aug 1 2 2 0 1 0 2:=matrix_leaf (by decide)
lemma pbQ: Aug 2 2 3 0 1 4 1:=C 1 0 pbP pb
lemma pbR: Aug 2 3 4 0 3 1 4:=D 4 0 pbQ paq
lemma pbS: Aug 4 4 5 1 4 10 3:=let a:=E 2 0 paI pbR;B 3 1 pg a
lemma pbT: Aug 4 4 5 2 6 6 2:=O 2 2 pg pbi
lemma pbU: Aug 4 4 5 1 4 7 5:=B 5 1 pG pbc
lemma pbV: Aug 2 3 3 1 0 2 2:=F 2 1 pac pA
lemma pbW: Aug 2 3 5 1 3 2 2:=G 2 1 pB pbV
lemma pbX: Aug 1 2 3 1 2 0 0:=matrix_leaf (by decide)
lemma pbY: Aug 2 3 3 2 0 1 1:=F 1 1 pbX pA
lemma pbZ: Aug 1 3 3 0 6 0 1:=matrix_leaf (by decide)
lemma pca: Aug 2 3 3 0 6 1 1:=W 6 0 pbZ pbZ
lemma pcb: Aug 3 3 3 0 1 2 6:=B 6 0 pbZ pca
lemma pcc: Aug 3 3 5 2 2 7 0:=C 0 0 pbY pcb
lemma pcd: Aug 3 5 5 3 9 1 2:=E 1 2 pbW pcc
lemma pce: Aug 2 2 5 0 2 3 2:=Z 2 0 0 pb pc
lemma pcf: Aug 2 3 5 0 3 3 3:=G 3 0 pr pad
lemma pcg: Aug 2 5 5 0 5 3 5:=Y 3 0 0 pce pcf
lemma pch: Aug 2 3 5 0 5 0 4:=G 4 0 paq pbl
lemma pci: Aug 3 3 3 0 3 3 3:=X 3 0 0 pbp (V pad)
lemma pcj: Aug 3 3 5 0 5 5 3:=A 3 0 paj pci
lemma pck: Aug 3 5 5 0 5 5 7:=F 5 0 pch pcj
lemma pcl: Aug 5 5 5 0 5 8 12:=X 5 0 0 pcg pck
lemma pcm: Aug 5 5 8 3 6 10 9:=A 9 0 pcd pcl
lemma pcn: Aug 5 8 9 6 13 14 7:=let a:=D 5 1 pbT pbU;C 7 3 a pcm
lemma pco: Aug 8 9 9 10 30 9 10:=let a:=E 3 0 paJ pbR;let b:=B 2 0 py a;let c:=D 9 1 pbS b;let d:=C 3 2 pbO c;E 9 6 d pcn
lemma pcp: Aug 9 9 16 20 19 19 20:=L 20 10 pco pco
lemma pcq: Aug 17 17 31 143 0 0 0:=let a:=C 19 9 paA paV;let b:=D 0 17 pZ a;let c:=B 8 4 paW paX;let d:=C 20 8 paA c;let e:=B 18 11 pby pbF;let f:=B 0 21 d e;let g:=E 0 37 b f;let h:=Z 15 8 8 (U pbK) pbK;let i:=D 0 19 h pbM;let j:=C 0 20 pbM pcp;let k:=E 0 39 i j;B 0 74 g k
lemma pcr: Aug 3 4 4 0 8 3 3:=E 3 0 paJ pv
lemma pcs: Aug 4 5 7 2 8 5 8:=C 8 1 pbh pbB
lemma pct: Aug 4 4 5 2 2 10 2:=B 2 2 pM pbi
lemma pcu: Aug 4 5 8 3 7 3 9:=D 9 1 pct pax
lemma pcv: Aug 4 5 8 2 8 10 6:=D 6 1 pbU pbU
lemma pcw: Aug 5 8 8 5 13 5 15:=E 5 2 pcu pcv
lemma pcx: Aug 8 8 9 9 9 27 9:=B 9 5 pbL pcw
lemma pcy: Aug 1 2 2 0 2 1 1:=matrix_leaf (by decide)
lemma pcz: Aug 2 3 4 1 0 3 2:=D 2 0 pA pr
lemma pcA: Aug 3 3 4 0 1 7 3:=B 3 0 pad pbl
lemma pcB: Aug 3 4 5 1 10 5 0:=B 0 0 pcz pcA
lemma pcC: Aug 1 2 4 0 0 0 2:=matrix_leaf (by decide)
lemma pcD: Aug 2 4 4 0 6 0 5:=F 0 0 pcC pav
lemma pcE: Aug 4 4 5 1 1 10 5:=B 5 1 pcD paS
lemma pcF: Aug 4 5 7 2 6 5 9:=C 9 1 pcB pcE
lemma pcG: Aug 4 5 7 2 9 4 8:=C 8 1 pbh paP
lemma pcH: Aug 2 3 5 0 4 4 2:=G 2 0 pc paj
lemma pcI: Aug 1 2 3 0 2 1 1:=matrix_leaf (by decide)
lemma pcJ: Aug 2 3 3 1 2 1 2:=F 1 1 pcI pp
lemma pcK: Aug 3 3 3 1 2 2 3:=X 2 0 1 pbp (V pcJ)
lemma pcL: Aug 3 3 5 1 3 6 2:=C 2 1 pad pcK
lemma pcM: Aug 9 15 17 35 36 41 0:=let a:=A 2 0 pcy pb;let b:=D 2 0 a pc;let c:=E 3 0 b pae;let d:=A 8 1 c pag;let e:=C 4 1 paa d;let f:=B 8 4 e paz;let g:=C 20 9 f pcx;let h:=C 3 2 paa pcF;let i:=E 3 1 pcH pcL;let j:=B 8 2 i pbD;let k:=C 6 3 pcG j;let l:=E 7 5 h k;let m:=B 21 10 l pco;B 0 19 g m
lemma pcN: Aug 3 4 4 0 4 4 5:=E 4 0 pbt pD
lemma pcO: Aug 4 4 5 0 6 9 4:=B 4 0 pg pcN
lemma pcP: Aug 4 5 8 1 9 9 8:=D 8 0 pbd pcO
lemma pcQ: Aug 4 4 4 0 2 4 10:=E 4 0 pM pg
lemma pcR: Aug 1 2 4 0 0 4 0:=matrix_leaf (by decide)
lemma pcS: Aug 2 4 4 0 10 0 3:=F 0 0 pcR pav
lemma pcT: Aug 2 2 4 2 0 2 0:=Z 0 1 1 pi pi
lemma pcU: Aug 2 4 4 2 8 0 0:=E 0 2 pap pcT
lemma pcV: Aug 4 4 5 1 1 5 9:=B 9 1 pcS pw
lemma pcW: Aug 3 4 4 1 1 3 6:=E 3 0 pC pbt
lemma pcX: Aug 4 4 5 1 6 10 1:=B 1 1 paN pcW
lemma pcY: Aug 4 5 8 2 15 6 5:=C 5 1 pcX pam
lemma pcZ: Aug 2 3 5 0 8 3 1:=A 1 0 pc pca
lemma pda: Aug 2 3 3 3 0 0 0:=F 0 2 pbX pbn
lemma pdb: Aug 3 3 5 3 1 5 0:=C 0 0 pda pbq
lemma pdc: Aug 3 5 5 3 4 1 5:=C 5 3 pcZ pdb
lemma pdd: Aug 1 2 3 0 0 3 0:=matrix_leaf (by decide)
lemma pde: Aug 2 3 3 0 6 0 2:=E 0 0 pdd pr
lemma pdf: Aug 3 3 5 0 1 4 6:=A 6 0 pde pcb
lemma pdg: Aug 3 5 5 0 5 4 8:=F 4 0 pcH pdf
lemma pdh: Aug 5 5 5 0 5 7 13:=X 5 0 0 pcg pdg
lemma pdi: Aug 4 4 4 2 2 4 5:=X 2 0 2 pg (V pm)
lemma pdj: Aug 2 4 4 0 8 0 4:=E 0 0 pL pL
lemma pdk: Aug 3 4 4 2 6 1 2:=E 1 1 pq pq
lemma pdl: Aug 4 4 5 2 1 6 6:=B 6 2 pdj pdk
lemma pdm: Aug 4 8 9 8 11 7 4:=let a:=Z 3 2 2 pdi pdi;let b:=D 4 2 pbT pdl;D 4 4 a b
lemma pdn: Aug 3 4 5 1 12 1 2:=B 2 1 pv pba
lemma pdo: Aug 2 5 5 0 5 0 8:=let a:=Z 4 0 0 pt pu;Y 0 0 0 a pch
lemma pdp: Aug 4 5 5 0 5 3 13:=X 5 0 0 pcg pdo
lemma pdq: Aug 2 4 5 1 2 3 3:=D 3 1 pL pq
lemma pdr: Aug 3 3 4 0 1 3 6:=B 6 0 pca pde
lemma pds: Aug 3 4 5 0 3 9 3:=C 3 0 paJ pdr
lemma pdt: Aug 4 5 5 1 12 2 6:=E 2 0 pdq pds
lemma pdu: Aug 5 5 8 2 5 11 11:=B 11 1 pbw pdt
lemma pdv: Aug 4 4 5 0 4 6 8:=B 8 0 pO pe
lemma pdw: Aug 1 2 4 0 2 3 0:=matrix_leaf (by decide)
lemma pdx: Aug 2 3 4 0 7 2 1:=E 2 0 pdw pF
lemma pdy: Aug 3 4 4 0 4 2 7:=B 7 0 pdx pdx
lemma pdz: Aug 4 4 5 0 2 13 4:=B 4 0 pM pdy
lemma pdA: Aug 4 5 9 0 7 7 13:=G 13 0 pdz pdp
lemma pdB: Aug 2 4 5 0 4 3 4:=D 4 0 pF pd
lemma pdC: Aug 3 3 4 3 1 3 0:=B 0 3 pad pda
lemma pdD: Aug 3 4 5 3 1 3 3:=C 3 3 pav pdC
lemma pdE: Aug 4 5 5 3 6 1 7:=E 1 3 pdB pdD
lemma pdF: Aug 2 3 5 0 7 2 2:=A 2 0 paq paj
lemma pdG: Aug 2 5 5 0 10 2 4:=F 2 0 pce pdF
lemma pdH: Aug 2 2 5 0 1 4 2:=Z 2 0 0 pk pc
lemma pdI: Aug 2 3 5 0 6 1 3:=G 3 0 pB pad
lemma pdJ: Aug 2 5 5 0 10 1 5:=F 1 0 pdH pdI
lemma pdK: Aug 4 5 5 0 10 3 9:=X 10 0 0 pdG pdJ
lemma pdL: Aug 2 2 5 1 2 2 1:=Z 1 0 1 pb pp
lemma pdM: Aug 2 3 5 2 3 1 1:=G 1 2 pB pbY
lemma pdN: Aug 2 5 5 3 5 0 2:=Y 0 1 2 pdL pdM
lemma pdO: Aug 2 3 3 1 3 1 1:=F 1 1 pai pp
lemma pdP: Aug 3 3 3 0 2 3 4:=E 3 0 pbp paj
lemma pdQ: Aug 3 3 5 1 3 4 3:=A 3 0 pdO pdP
lemma pdR: Aug 3 5 5 2 6 2 5:=E 2 1 pbW pdQ
lemma pdS: Aug 5 5 5 5 3 4 5:=W 3 2 pdN pdR
lemma pdT: Aug 5 5 9 5 7 12 5:=H 5 5 pdK pdS
lemma pdU: Aug 9 17 17 37 43 0 41:=let a:=E 6 3 pcP pcu;let b:=B 8 4 paW a;let c:=B 8 2 pcS pcU;let d:=B 0 2 pcQ c;let e:=B 0 1 pcV pcV;let f:=D 16 2 d e;let g:=Z 4 3 0 (U (V (U pdc))) (V pdh);let h:=C 12 3 pcY g;let i:=E 12 5 f h;let j:=G 20 9 b i;let k:=A 12 0 pdn pdp;let l:=B 4 2 k pdu;let m:=E 8 3 pdm l;let n:=Z 8 0 0 pR pdv;let o:=F 7 0 n pdA;let p:=G 6 3 paP pdE;let q:=F 8 5 p pdT;let r:=X 9 0 9 o q;let s:=A 21 9 m r;E 0 20 j s
lemma pdV: Aug 4 5 8 2 10 2 10:=D 10 1 pax pax
lemma pdW: Aug 2 4 4 0 10 1 2:=B 2 0 pF pap
lemma pdX: Aug 4 4 5 1 3 3 9:=O 9 1 pdW pw
lemma pdY: Aug 2 4 5 1 4 2 3:=D 3 1 pF pq
lemma pdZ: Aug 2 3 4 0 5 2 2:=C 2 0 paq pc
lemma pea: Aug 2 3 3 1 3 0 2:=C 2 0 pbX pB
lemma peb: Aug 3 3 4 2 1 3 2:=B 2 1 pdO pea
lemma pec: Aug 3 4 5 2 3 4 3:=C 3 2 pdZ peb
lemma ped: Aug 4 5 5 3 6 2 6:=E 2 2 pdY pec
lemma pee: Aug 8 9 17 20 23 18 14:=let a:=Y 6 2 2 pS pY;let b:=D 5 1 pam pam;let c:=E 8 2 pdV b;let d:=B 8 4 a c;let e:=X 4 0 0 pg pg;let f:=T 2 2 e pn;let g:=C 2 1 pbd pdX;let h:=D 12 2 f g;let i:=B 2 1 pbd pbd;let j:=B 3 3 ped ped;let k:=C 10 6 i j;let l:=E 10 8 h k;G 14 12 d l
lemma pef: Aug 4 4 4 0 3 6 7:=E 6 0 pG paQ
lemma peg: Aug 2 4 4 1 6 1 2:=E 1 0 pl pF
lemma peh: Aug 2 3 4 0 2 3 3:=D 3 0 pr paH
lemma pei: Aug 3 4 4 0 4 3 6:=E 3 0 paJ paJ
lemma pej: Aug 4 4 5 0 3 12 4:=B 4 0 pM pei
lemma pek: Aug 4 5 5 2 4 2 10:=B 10 1 pas pat
lemma pel: Aug 2 2 2 0 1 2 2:=X 1 0 0 paG paG
lemma pem: Aug 3 3 4 0 4 4 3:=B 3 0 paj paj
lemma pen: Aug 3 4 5 0 4 7 4:=C 4 0 pbt pem
lemma peo: Aug 4 5 5 0 10 4 8:=E 4 0 pdB pen
lemma pep: Aug 2 2 5 1 1 3 1:=Z 1 0 1 pk pp
lemma peq: Aug 2 3 5 1 4 3 1:=G 1 1 pc pdO
lemma per: Aug 2 5 5 2 5 2 2:=Y 2 1 1 pep peq
lemma pes: Aug 3 3 3 3 0 0 2:=X 0 0 3 pbp pda
lemma pet: Aug 3 5 5 3 4 3 3:=let a:=Z 0 0 3 (V (U pad)) (U (V pes));F 3 3 pdI a
lemma peu: Aug 5 5 9 5 9 10 5:=let a:=X 2 2 3 per pet;H 5 5 peo a
lemma pev: Aug 9 17 17 43 37 0 30:=let a:=E 2 0 peh pd;let b:=L 6 0 peg a;let c:=Z 6 0 1 pef b;let d:=G 10 2 pej pek;let e:=F 5 2 c d;let f:=Z 2 0 0 pel pk;let g:=D 3 1 f pq;let h:=E 2 1 g pbv;let i:=G 6 2 pbj h;let j:=F 6 5 i peu;let k:=X 10 3 9 e j;let l:=A 16 12 pbF k;F 0 23 pee l
lemma pew: Aug 17 18 32 151 0 0 0:=let a:=A 7 1 pcr paD;let b:=D 5 1 paa a;let c:=B 6 2 pcs pcs;let d:=B 7 4 b c;let e:=C 20 9 d pcx;let f:=D 9 1 pbS pbS;let g:=C 4 2 paF f;let h:=E 9 6 g pcn;let i:=B 19 10 pby h;let j:=B 0 20 e i;let k:=B 0 35 j pcM;let l:=B 0 43 pdU pev;C 0 80 k l
lemma pex: M 2 2 1 0 0 0 1 1 0 0 0:=R (by decide)
lemma pey: M 2 2 1 0 0 0 1 1 0 0 1:=R (by decide)
lemma pez: M 1 2 2 0 0 0 0 1 0 2 0:=P (by decide)
lemma peA: M 2 1 2 0 0 2 0 1 2 0 0:=Q (by decide)
lemma peB: M 2 1 2 0 0 2 0 1 2 1 0:=Q (by decide)
lemma peC: M 2 4 1 1 0 0 1 1 0 0 2:=R (by decide)
lemma peD: M 2 4 1 0 2 0 2 1 0 0 3:=R (by decide)
lemma peE: M 2 2 1 0 0 0 2 1 4 0 0:=R (by decide)
lemma peF: M 2 2 1 0 0 0 2 1 4 0 1:=R (by decide)
lemma peG: M 6 4 4 2 1 4 7 1 0 0 0:=let a:=K 1 0 0 pex pey;let b:=I 0 0 0 pez (N 1 1 2 0 pj);let c:=J 0 0 0 a b;let d:=J 2 0 0 peA peB;let e:=J 2 0 0 d (N 1 2 2 0 pk);let f:=I 0 0 0 c e;let g:=K 1 1 0 peC peD;let h:=I 2 1 0 g (N 1 2 0 2 (V pI));let i:=K 4 0 1 f h;let j:=K 2 0 0 peE peF;let k:=K 1 0 1 j (N 1 4 0 2 pi);let l:=J 1 1 0 k (N 1 4 2 0 pf);I 1 1 1 i l
lemma peH: M 1 4 2 0 4 0 0 1 0 0 4:=P (by decide)
lemma peI: Aug 2 2 4 1 2 3 0:=C 0 0 pi pb
lemma peJ: M 1 2 2 0 0 0 0 1 0 0 6:=P (by decide)
lemma peK: M 3 1 4 0 0 2 2 1 0 4 0:=Q (by decide)
lemma peL: M 1 3 4 0 6 0 0 1 0 5 0:=P (by decide)
lemma peM: Aug 4 4 6 1 6 9 4:=C 4 0 pV pU
lemma peN: M 3 2 1 0 0 0 3 1 6 0 0:=R (by decide)
lemma peO: M 3 2 1 0 0 0 3 1 6 0 1:=R (by decide)
lemma peP: Aug 2 3 4 0 0 4 3:=D 3 0 pr pr
lemma peQ: M 2 1 2 0 0 2 0 1 9 0 0:=Q (by decide)
lemma peR: M 2 1 2 0 0 2 0 1 9 1 0:=Q (by decide)
lemma peS: M 2 2 2 0 0 2 0 1 9 0 0:=J 2 0 0 peQ peR
lemma peT: M 2 2 1 0 0 0 2 1 11 0 0:=R (by decide)
lemma peU: M 2 2 1 0 0 0 2 1 11 0 1:=R (by decide)
lemma peV: M 2 2 2 0 0 0 2 1 11 0 0:=K 2 0 0 peT peU
lemma peW: M 2 4 4 0 6 0 4 1 11 0 0:=let a:=K 2 0 0 peV (N 1 11 0 2 (U pk));J 0 0 0 a (N 1 11 2 0 (U pL))
lemma peX: Aug 2 2 3 0 0 6 0:=C 0 0 pj pt
lemma peY: Aug 2 3 4 0 0 0 6:=D 6 0 peX peX
lemma peZ: Aug 3 4 4 0 4 0 9:=E 0 0 peY peP
lemma pfa: M 7 8 8 5 15 4 24 1 6 0 0:=let a:=K 3 0 0 peN peO;let b:=K 3 0 0 a (N 1 6 0 2 (U (V pr)));let c:=J 0 0 0 b (N 1 6 2 0 (U peP));let d:=X 0 1 1 ph ph;let e:=J 0 0 2 peS (N 1 9 2 0 d);let f:=K 0 2 0 e (N 1 9 0 2 (V (U pF)));let g:=I 4 2 0 f peW;let h:=I 4 0 2 c g;let i:=C 5 0 pbc pef;let j:=K 9 2 1 h (N 1 6 0 4 (U (V i)));let k:=C 4 0 pdy pcQ;let l:=B 2 2 peZ pn;let m:=D 15 2 k l;J 4 3 2 j (N 1 6 4 0 (U m))
lemma pfb: M 1 4 2 0 2 0 1 1 0 0 8:=P (by decide)
lemma pfc: M 1 4 2 0 2 0 1 1 0 0 10:=P (by decide)
lemma pfd: Aug 4 4 6 1 5 10 4:=C 4 0 pV pR
lemma pfe: M 1 4 2 0 2 0 1 1 0 0 12:=P (by decide)
lemma pff: M 1 4 3 0 3 0 1 1 0 0 14:=P (by decide)
lemma pfg: Aug 3 4 5 1 4 2 6:=C 6 1 pdx pba
lemma pfh: Aug 3 4 5 1 7 1 5:=C 5 1 paR pbg
lemma pfi: Aug 3 4 5 0 8 4 4:=C 4 0 pD pem
lemma pfj: Aug 4 5 6 1 5 9 7:=B 7 0 pfh pfi
lemma pfk: Aug 4 4 7 2 5 13 2:=B 2 2 pdy pn
lemma pfl: Aug 4 4 7 1 6 10 5:=C 5 0 pE pef
lemma pfm: Aug 3 4 5 0 3 4 7:=C 7 0 pdx pcA
lemma pfn: Aug 4 4 5 1 2 4 9:=B 9 1 pdW pw
lemma pfo: M 13 8 9 12 10 16 36 1 0 0 8:=let a:=I 2 0 0 pfb (N 1 1 0 8 (V pF));let b:=I 2 0 0 pfc (N 1 1 0 10 (V pF));let c:=K 5 0 0 a b;let d:=I 2 0 2 c (N 1 3 0 8 pbi);let e:=J 3 2 1 d (N 1 0 4 8 (U (V pfd)));let f:=I 2 0 0 pfe (N 1 1 0 12 (V pF));let g:=I 2 0 1 pff (N 1 1 0 14 (V pq));let h:=K 4 0 1 f g;let i:=I 3 1 1 h (N 1 3 0 12 pfg);let j:=J 3 2 1 i (N 1 0 4 12 (U (V pfj)));let k:=K 16 3 3 e j;let l:=B 4 1 pfk pfl;let m:=B 2 1 pfm pfn;let n:=B 6 1 pbe m;let o:=B 20 3 l n;I 10 6 6 k (N 1 6 0 8 o)
lemma pfp: M 13 8 17 24 18 24 24 1 0 0 0:=let a:=I 3 0 1 peH (N 1 1 0 4 (V (U peI)));let b:=I 0 0 0 peJ (N 1 1 0 6 pk);let c:=J 2 0 0 b (N 1 0 2 6 (U (V (U pc))));let d:=K 2 1 0 a c;let e:=I 4 1 1 d (N 1 3 0 4 paS);let f:=K 5 2 2 peG e;let g:=I 5 0 1 peL (N 1 1 5 0 par);let h:=J 1 0 1 peK g;let i:=I 4 1 1 h (N 1 3 4 0 paS);let j:=K 7 2 1 i (N 1 0 4 4 (U (V peM)));let k:=J 4 4 3 f j;let l:=I 8 7 5 k pfa;K 24 12 12 l pfo
lemma pfq: M 1 2 2 0 0 0 0 1 0 8 0:=P (by decide)
lemma pfr: M 2 1 4 0 0 2 1 1 0 10 0:=Q (by decide)
lemma pfs: M 2 1 4 0 2 2 0 1 0 11 0:=Q (by decide)
lemma pft: Aug 4 4 4 0 3 3 10:=L 10 0 pdW pdW
lemma pfu: Aug 4 4 4 0 1 5 10:=B 10 0 pdW pcS
lemma pfv: Aug 4 4 6 1 3 12 4:=C 4 0 pV pfu
lemma pfw: M 1 2 2 0 0 0 0 1 0 12 0:=P (by decide)
lemma pfx: M 1 3 2 0 1 0 0 1 0 14 0:=P (by decide)
lemma pfy: Aug 3 4 5 1 4 7 2:=C 2 0 pq pdr
lemma pfz: Aug 3 4 5 1 6 8 0:=B 0 0 pcz pdr
lemma pfA: Aug 3 4 5 0 7 6 3:=B 3 0 paJ pak
lemma pfB: Aug 4 5 6 1 14 3 6:=B 6 0 pfz pfA
lemma pfC: M 6 9 8 5 15 4 23 1 0 8 0:=let a:=I 0 0 0 pfq (N 1 1 8 0 pj);let b:=K 1 0 1 a (N 1 0 8 2 pi);let c:=J 2 0 0 pfr pfs;let d:=J 1 1 0 b c;let e:=I 2 1 0 d (N 1 2 8 0 pft);let f:=K 11 1 1 e (N 1 0 8 4 (U (V pfv)));let g:=I 0 0 0 pfw (N 1 1 12 0 pt);let h:=K 4 0 0 g (N 1 0 12 2 (U (V paq)));let i:=I 0 0 1 pfx (N 1 1 14 0 (V pA));let j:=K 2 1 0 i (N 1 0 14 2 (U (V (U pbl))));let k:=J 1 0 1 h j;let l:=I 3 1 1 k (N 1 3 12 0 (V pfy));let m:=K 12 2 1 l (N 1 0 12 4 (U (V (U pfB))));J 4 2 3 f m
lemma pfD: Aug 2 4 5 1 0 4 3:=D 3 1 pL pcz
lemma pfE: Aug 2 2 5 0 3 7 0:=G 0 0 pt pB
lemma pfF: Aug 2 5 5 0 15 1 3:=C 3 0 pfE pcZ
lemma pfG: Aug 2 2 5 0 0 5 2:=Z 2 0 0 pk pr
lemma pfH: Aug 2 3 5 0 10 0 2:=A 2 0 paq pde
lemma pfI: Aug 2 5 5 0 15 0 4:=F 0 0 pfG pfH
lemma pfJ: Aug 4 5 5 0 15 1 7:=X 15 0 0 pfF pfI
lemma pfK: Aug 4 5 7 1 19 10 0:=C 0 0 pfD pfJ
lemma pfL: Aug 2 4 5 0 6 2 4:=D 4 0 pF pD
lemma pfM: Aug 4 5 6 1 3 13 5:=C 5 1 pfL pcV
lemma pfN: Aug 1 3 3 1 4 0 0:=matrix_leaf (by decide)
lemma pfO: Aug 3 3 4 1 1 3 4:=A 4 0 pfN pbq
lemma pfP: Aug 3 4 5 1 7 6 1:=B 1 1 pd pfO
lemma pfQ: Aug 3 3 4 0 0 4 6:=B 6 0 pde pde
lemma pfR: Aug 3 4 5 0 8 9 0:=B 0 0 peP pfQ
lemma pfS: Aug 4 5 6 1 15 1 7:=B 7 0 pfP pfR
lemma pfT: Aug 2 5 6 0 6 6 3:=D 3 0 pcf pcf
lemma pfU: Aug 3 5 6 1 5 9 3:=C 3 0 pdQ pdf
lemma pfV: Aug 5 5 6 1 5 15 6:=X 5 0 1 pfT pfU
lemma pfW: Aug 4 4 5 2 2 5 6:=B 6 2 pQ pdk
lemma pfX: Aug 3 5 5 2 6 3 4:=F 3 1 peq pdQ
lemma pfY: Aug 4 5 5 1 7 3 9:=E 3 1 pdB pbv
lemma pfZ: Aug 5 5 7 3 6 13 5:=B 5 1 pfX pfY
lemma pga: Aug 5 7 9 6 11 8 10:=let a:=B 3 2 pbC pbj;C 10 3 a pfZ
lemma pgb: M 13 9 17 24 21 24 35 1 0 8 0:=let a:=D 9 1 pfl pfl;let b:=B 5 1 pfz pcX;let c:=B 17 1 b pfK;let d:=B 9 3 a c;let e:=I 10 5 5 pfC (N 1 6 8 0 (V d));let f:=B 4 0 pdy pdy;let g:=D 13 1 f pfM;let h:=C 14 1 pfS pfV;let i:=E 5 2 g h;let j:=B 2 2 pei pdi;let k:=C 4 2 pal pfW;let l:=D 8 3 j k;let m:=E 6 6 l pga;let n:=B 11 11 i m;K 35 10 14 e (N 1 0 8 8 (U (V n)))
lemma pgc: M 1 2 2 0 0 0 0 1 0 0 17:=P (by decide)
lemma pgd: M 1 2 2 0 0 0 0 1 0 0 19:=P (by decide)
lemma pge: Aug 2 3 4 2 3 0 1:=D 1 2 pB pbn
lemma pgf: Aug 3 4 4 2 2 3 3:=E 3 2 pdZ pge
lemma pgg: Aug 4 4 6 2 7 8 2:=B 2 2 pcN pgf
lemma pgh: M 1 4 2 0 2 0 1 1 0 0 21:=P (by decide)
lemma pgi: M 1 4 3 0 3 0 1 1 0 0 23:=P (by decide)
lemma pgj: Aug 4 5 6 2 9 8 3:=B 3 1 pfy pfg
lemma pgk: Aug 4 4 5 2 3 4 6:=O 6 2 pQ pdk
lemma pgl: Aug 4 5 7 3 6 12 2:=B 2 2 pfg pgk
lemma pgm: M 13 8 9 18 0 18 30 1 0 0 17:=let a:=I 0 0 0 pgc (N 1 1 0 17 pk);let b:=I 0 0 0 pgd (N 1 1 0 19 pk);let c:=K 2 0 0 a b;let d:=J 4 0 0 c (N 1 0 2 17 (U pD));let e:=I 2 0 2 d (N 1 3 0 17 pgf);let f:=J 5 2 2 e (N 1 0 4 17 (U (V pgg)));let g:=I 2 0 0 pgh (N 1 1 0 21 (V pF));let h:=I 2 0 1 pgi (N 1 1 0 23 (V pq));let i:=K 4 0 1 g h;let j:=I 3 1 1 i (N 1 3 0 21 pfy);let k:=J 7 2 2 j (N 1 0 4 21 (U (V pgj)));let l:=K 10 4 4 f k;let m:=B 3 2 pfk pfk;let n:=B 3 3 pgl pgl;let o:=B 20 6 m n;I 0 8 10 l (N 1 6 0 17 o)
lemma pgn: Aug 4 4 6 2 5 10 2:=B 2 2 pei pbi
lemma pgo: Aug 4 5 6 2 8 10 2:=B 2 1 pbv pbv
lemma pgp: Aug 3 4 5 2 2 6 2:=C 2 1 pC pfO
lemma pgq: Aug 4 5 6 2 13 6 2:=B 2 2 pen pgp
lemma pgr: Aug 2 5 5 1 5 2 4:=Y 2 0 1 pce pbW
lemma pgs: Aug 3 4 5 2 4 2 4:=C 4 1 par pbg
lemma pgt: Aug 4 5 5 2 4 4 8:=E 4 2 pfL pgs
lemma pgu: Aug 4 4 4 0 2 6 8:=X 2 0 0 paN paN
lemma pgv: Aug 2 3 5 1 6 0 2:=G 2 1 pB pea
lemma pgw: Aug 3 4 5 1 2 6 4:=E 6 0 pgv pdF
lemma pgx: Aug 4 5 7 2 15 9 1:=B 1 1 pgw paT
lemma pgy: Aug 5 5 7 3 5 14 5:=B 5 1 pdR pfY
lemma pgz: M 2 4 1 1 0 0 1 1 0 0 26:=R (by decide)
lemma pgA: M 2 4 1 0 2 0 2 1 0 0 27:=R (by decide)
lemma pgB: M 1 2 2 0 0 0 0 1 0 0 28:=P (by decide)
lemma pgC: Aug 4 4 4 0 1 7 8:=B 8 0 pQ pdj
lemma pgD: Aug 2 2 4 1 0 3 1:=Z 1 1 0 pi pk
lemma pgE: Aug 2 4 4 1 6 0 3:=E 0 0 pgD px
lemma pgF: Aug 4 4 6 1 1 11 6:=C 6 0 pgE pgC
lemma pgG: M 1 4 2 0 2 0 1 1 0 0 30:=P (by decide)
lemma pgH: M 1 4 3 0 3 0 1 1 0 0 32:=P (by decide)
lemma pgI: Aug 1 4 4 0 8 0 2:=matrix_leaf (by decide)
lemma pgJ: Aug 3 4 4 0 8 1 5:=X 8 0 0 pgI pQ
lemma pgK: Aug 4 4 7 1 4 12 5:=C 5 0 pbc pgu
lemma pgL: Aug 3 3 4 0 2 6 3:=B 3 0 pad pad
lemma pgM: Aug 3 4 5 0 6 3 6:=C 6 0 paR pgL
lemma pgN: M 13 8 9 11 16 12 34 1 0 0 26:=let a:=K 1 1 0 pgz pgA;let b:=I 0 0 0 pgB (N 1 1 0 28 pj);let c:=J 0 0 0 b (N 1 0 2 28 (U (V pt)));let d:=K 1 1 0 a c;let e:=I 6 1 0 d (N 1 2 0 26 (U pgC));let f:=J 0 1 1 e (N 1 0 4 26 (U (V pgF)));let g:=I 2 0 0 pgG (N 1 1 0 30 (V pF));let h:=I 2 0 1 pgH (N 1 1 0 32 (V pq));let i:=K 4 0 1 g h;let j:=I 3 1 1 i (N 1 3 0 30 pfg);let k:=J 3 2 1 j (N 1 0 4 30 (U (V pfj)));let l:=K 17 2 3 f k;let m:=A 6 2 pgJ pn;let n:=B 2 1 m pgK;let o:=B 5 1 pgM pam;let p:=B 7 1 pan o;let q:=B 17 3 n p;I 16 5 6 l (N 1 6 0 26 q)
lemma pgO: Aug 4 5 6 2 5 10 4:=B 4 2 pgM pgs
lemma pgP: Aug 4 5 6 2 12 2 6:=B 6 1 pfP pfP
lemma pgQ: Aug 2 2 4 0 4 4 0:=B 0 0 pk pk
lemma pgR: Aug 2 4 5 1 6 1 3:=D 3 1 pgQ pq
lemma pgS: Aug 4 5 5 2 4 5 7:=E 5 1 pgR pal
lemma pgT: Aug 5 5 6 3 7 11 3:=B 3 2 pgr pgS
lemma pgU: Aug 2 2 4 0 0 8 0:=D 0 0 pt pt
lemma pgV: Aug 2 4 4 0 12 0 2:=E 0 0 pgU pL
lemma pgW: Aug 1 4 4 0 12 0 1:=matrix_leaf (by decide)
lemma pgX: Aug 2 4 4 0 12 1 1:=W 12 0 pgW pgW
lemma pgY: Aug 3 4 4 0 12 1 2:=X 12 0 0 pgW pgX
lemma pgZ: Aug 4 4 5 0 1 4 12:=B 12 0 pgV pgY
lemma pha: Aug 4 5 7 2 16 4 4:=B 4 1 pbC pax
lemma phb: Aug 1 5 5 0 10 0 3:=matrix_leaf (by decide)
lemma phc: Aug 3 5 5 0 10 1 8:=X 10 0 0 phb pdJ
lemma phd: Aug 2 4 5 0 2 4 4:=D 4 0 pL pd
lemma phe: Aug 3 4 5 0 2 6 6:=C 6 0 pav pgL
lemma phf: Aug 4 5 5 0 10 2 10:=E 2 0 phd phe
lemma phg: Aug 5 5 7 0 3 18 10:=B 10 0 phc phf
lemma phh: Aug 5 7 9 2 7 14 16:=C 16 0 pha phg
lemma phi: M 13 17 18 59 28 0 48 1 0 0 17:=let a:=D 8 2 pgn pgo;let b:=B 3 2 pgr pgt;let c:=C 10 3 pgq b;let d:=E 8 5 a c;let e:=B 1 0 pcW pgu;let f:=D 11 3 e pgl;let g:=C 12 3 pgx pgy;let h:=E 10 5 f g;let i:=B 0 9 d h;let j:=J 0 18 18 pgm (N 1 0 8 17 (U (V i)));let k:=D 8 2 pgn pgO;let l:=C 9 3 pgP pgT;let m:=E 5 5 k l;let n:=C 4 0 peZ pN;let o:=C 3 0 pbv pgZ;let p:=D 17 1 n o;let q:=E 6 2 p phh;let r:=B 12 3 m q;let s:=J 0 11 12 pgN (N 1 0 8 26 (U (V r)));K 48 36 23 j s
lemma phj: M 1 4 4 0 4 0 2 0 0 0 0:=P (by decide)
lemma phk: M 3 2 1 0 0 0 3 0 1 0 0:=R (by decide)
lemma phl: M 3 2 1 0 0 0 3 0 1 0 1:=R (by decide)
lemma phm: M 2 2 1 0 0 0 2 0 4 0 0:=R (by decide)
lemma phn: M 2 1 2 0 1 0 0 0 4 1 1:=Q (by decide)
lemma pho: M 2 1 3 0 1 2 0 0 6 0 0:=Q (by decide)
lemma php: M 2 2 1 0 0 0 2 0 6 1 1:=R (by decide)
lemma phq: Aug 1 4 4 0 4 0 3:=matrix_leaf (by decide)
lemma phr: Aug 4 4 4 0 1 6 9:=E 6 0 paQ pcD
lemma phs: M 8 8 8 5 12 7 29 0 0 0 0:=let a:=K 3 0 0 phk phl;let b:=J 0 0 0 a (N 0 1 2 0 (U (V pr)));let c:=K 5 0 1 b (N 0 1 0 2 (V (U par)));let d:=I 3 0 1 phj c;let e:=K 7 1 0 d (N 0 0 0 4 pR);let f:=J 4 1 2 e (N 0 0 4 0 (U pS));let g:=J 0 0 0 (N 0 4 0 1 (U pj)) phn;let h:=K 2 0 0 phm g;let i:=J 0 0 0 h (N 0 4 2 0 (U pbk));let j:=K 2 0 0 php (N 0 6 1 2 (V (U pa)));let k:=K 2 0 0 (N 0 6 1 0 (V (U pa))) j;let l:=J 2 0 0 pho k;let m:=I 1 0 0 i l;let n:=K 6 0 0 m (N 0 4 0 3 (U (V (U pbf))));let o:=J 4 0 0 n (N 0 4 3 0 (U phq));let p:=K 9 0 0 o (N 0 4 0 4 (U phr));let q:=Z 7 0 2 phr pbN;let r:=J 3 0 2 p (N 0 4 4 0 (U q));I 12 3 2 f r
lemma pht: Aug 4 4 8 2 6 15 2:=T 2 2 pN pn
lemma phu: Aug 8 8 9 9 8 10 25:=let a:=E 4 2 pht pht;let b:=C 2 1 pgk pfn;let c:=C 4 1 pam pcV;let d:=E 4 2 b c;B 25 5 a d
lemma phv: Aug 4 4 8 2 5 10 5:=Z 5 0 2 pef pdi
lemma phw: Aug 4 4 5 1 8 8 1:=O 1 1 paN paO
lemma phx: Aug 4 4 5 0 5 10 4:=B 4 0 pg pei
lemma phy: Aug 4 5 8 1 12 5 9:=D 9 0 paP phx
lemma phz: Aug 4 5 8 2 6 10 7:=D 7 1 pbd pbd
lemma phA: Aug 4 4 5 2 3 9 2:=B 2 2 pM pgf
lemma phB: Aug 4 5 5 1 7 2 10:=E 2 0 pdq pfm
lemma phC: Aug 5 5 8 2 5 19 6:=B 6 1 pfY phB
lemma phD: Aug 4 4 5 4 3 6 0:=B 0 2 pm pbi
lemma phE: Aug 3 3 5 1 2 5 3:=A 3 0 pea pdP
lemma phF: Aug 3 5 5 1 3 5 6:=F 5 1 pdI phE
lemma phG: Aug 2 2 5 0 2 8 0:=G 0 0 pt paq
lemma phH: Aug 2 5 5 0 15 2 2:=F 2 0 phG pdF
lemma phI: Aug 1 5 5 0 15 0 2:=matrix_leaf (by decide)
lemma phJ: Aug 3 5 5 0 15 2 4:=X 15 0 0 phI phH
lemma phK: Aug 5 5 5 0 4 6 15:=B 15 0 phH phJ
lemma phL: Aug 8 9 17 19 23 48 0:=let a:=Z 4 0 2 pbG pbH;let b:=D 8 2 a pcv;let c:=B 2 4 pcX phD;let d:=L 3 0 phF phK;let e:=C 15 1 c d;let f:=E 9 6 b e;D 0 10 phu f
lemma phM: M 8 17 35 67 107 0 0 0 0 0 0:=let a:=K 20 5 9 phs (N 0 0 0 8 (U phu));let b:=Y 8 2 2 phv phv;let c:=D 7 1 phw pbd;let d:=E 10 1 c phy;let e:=B 7 3 b d;let f:=D 8 2 phv phz;let g:=B 3 2 phx phA;let h:=C 17 2 g phC;let i:=E 7 4 f h;let j:=G 18 8 e i;let k:=J 0 14 15 a (N 0 0 8 0 j);let l:=D 29 19 phL phL;K 0 29 38 k (N 0 0 0 17 l)
lemma phN: Aug 17 21 35 176 0 0 0:=let a:=J 0 24 24 pfp pgb;let b:=K 0 48 59 a phi;(U (combine (by decide) b phM))
lemma phO: Aug 2 2 5 2 1 2 0:=let a:=A 0 1 ph pp;A 0 2 pa a
lemma phP: Aug 2 2 7 2 2 3 0:=let a:=H 0 2 pa phO;A 0 2 pa a
lemma phQ: Aug 2 2 11 2 4 5 0:=let a:=H 0 2 pa phP;let b:=A 0 2 pa a;let c:=H 0 2 pa b;A 0 2 pa c
lemma phR: Aug 2 2 23 2 10 11 0:=let a:=H 0 2 pa phQ;let b:=A 0 2 pa a;let c:=H 0 2 pa b;let d:=A 0 2 pa c;let e:=H 0 2 pa d;let f:=A 0 2 pa e;let g:=H 0 2 pa f;let h:=A 0 2 pa g;let i:=H 0 2 pa h;let j:=A 0 2 pa i;let k:=H 0 2 pa j;A 0 2 pa k
lemma phS: Aug 2 2 31 2 14 15 0:=let a:=H 0 2 pa phR;let b:=A 0 2 pa a;let c:=H 0 2 pa b;let d:=A 0 2 pa c;let e:=H 0 2 pa d;let f:=A 0 2 pa e;let g:=H 0 2 pa f;A 0 2 pa g
lemma phT: Aug 2 2 33 2 15 16 0:=let a:=H 0 2 pa phS;A 0 2 pa a
lemma phU: Aug 2 2 46 2 15 29 0:=let a:=A 0 2 pa phT;let b:=A 0 2 pa a;let c:=A 0 2 pa b;let d:=A 0 2 pa c;let e:=A 0 2 pa d;let f:=A 0 2 pa e;let g:=A 0 2 pa f;let h:=A 0 2 pa g;let i:=A 0 2 pa h;let j:=A 0 2 pa i;let k:=A 0 2 pa j;let l:=A 0 2 pa k;A 0 2 pa l
lemma phV: Aug 1 2 3 0 3 2 0:=matrix_leaf (by decide)
lemma phW: Aug 2 3 6 0 9 0 3:=G 3 0 pB pav
lemma phX: Aug 2 3 8 0 12 0 3:=G 3 0 pB phW
lemma phY: Aug 2 3 10 0 15 0 3:=G 3 0 pB phX
lemma phZ: Aug 2 3 22 0 33 0 3:=let a:=G 3 0 pB phY;let b:=G 3 0 pB a;let c:=G 3 0 pB b;let d:=G 3 0 pB c;let e:=G 3 0 pB d;G 3 0 pB e
lemma pia: Aug 2 3 30 0 45 0 3:=let a:=G 3 0 pB phZ;let b:=G 3 0 pB a;let c:=G 3 0 pB b;G 3 0 pB c
lemma pib: Aug 2 3 44 3 48 9 0:=let a:=G 3 0 pB pia;let b:=A 2 0 pbX a;let c:=A 2 1 pac b;let d:=A 1 1 pbX c;let e:=A 1 2 pac d;let f:=A 0 2 pbX e;let g:=A 0 3 pac f;let h:=A 0 3 pac g;let i:=A 0 3 pac h;let j:=A 0 3 pac i;let k:=A 0 3 pac j;let l:=A 0 3 pac k;A 0 3 pac l
lemma pic: Aug 1 2 50 0 40 30 0:=matrix_leaf (by decide)
lemma pid: Aug 2 2 36 2 10 24 0:=let a:=A 0 2 pa phR;let b:=A 0 2 pa a;let c:=A 0 2 pa b;let d:=A 0 2 pa c;let e:=A 0 2 pa d;let f:=A 0 2 pa e;let g:=A 0 2 pa f;let h:=A 0 2 pa g;let i:=A 0 2 pa h;let j:=A 0 2 pa i;let k:=A 0 2 pa j;let l:=A 0 2 pa k;A 0 2 pa l
lemma pie: Aug 2 2 48 2 10 36 0:=let a:=A 0 2 pa pid;let b:=A 0 2 pa a;let c:=A 0 2 pa b;let d:=A 0 2 pa c;let e:=A 0 2 pa d;let f:=A 0 2 pa e;let g:=A 0 2 pa f;let h:=A 0 2 pa g;let i:=A 0 2 pa h;let j:=A 0 2 pa i;let k:=A 0 2 pa j;A 0 2 pa k
lemma pif: Aug 2 2 50 2 10 38 0:=let a:=A 0 2 pa pie;A 0 2 pa a
lemma pig: Aug 2 3 23 3 15 10 0:=let a:=A 2 0 pbX phY;let b:=A 2 1 pac a;let c:=A 1 1 pbX b;let d:=A 1 2 pac c;let e:=A 0 2 pbX d;let f:=A 0 3 pac e;let g:=A 0 3 pac f;let h:=A 0 3 pac g;let i:=A 0 3 pac h;let j:=A 0 3 pac i;let k:=A 0 3 pac j;let l:=A 0 3 pac k;A 0 3 pac l
lemma pih: Aug 2 3 36 3 15 23 0:=let a:=A 0 3 pac pig;let b:=A 0 3 pac a;let c:=A 0 3 pac b;let d:=A 0 3 pac c;let e:=A 0 3 pac d;let f:=A 0 3 pac e;let g:=A 0 3 pac f;let h:=A 0 3 pac g;let i:=A 0 3 pac h;let j:=A 0 3 pac i;let k:=A 0 3 pac j;let l:=A 0 3 pac k;A 0 3 pac l
lemma pii: Aug 2 3 48 3 15 35 0:=let a:=A 0 3 pac pih;let b:=A 0 3 pac a;let c:=A 0 3 pac b;let d:=A 0 3 pac c;let e:=A 0 3 pac d;let f:=A 0 3 pac e;let g:=A 0 3 pac f;let h:=A 0 3 pac g;let i:=A 0 3 pac h;let j:=A 0 3 pac i;let k:=A 0 3 pac j;A 0 3 pac k
lemma pij: Aug 1 3 50 0 48 34 0:=matrix_leaf (by decide)
lemma pik: Aug 2 3 43 3 45 10 0:=let a:=A 2 0 pbX pia;let b:=A 2 1 pac a;let c:=A 1 1 pbX b;let d:=A 1 2 pac c;let e:=A 0 2 pbX d;let f:=A 0 3 pac e;let g:=A 0 3 pac f;let h:=A 0 3 pac g;let i:=A 0 3 pac h;let j:=A 0 3 pac i;let k:=A 0 3 pac j;let l:=A 0 3 pac k;A 0 3 pac l
lemma pil: Aug 1 3 7 1 12 0 0:=matrix_leaf (by decide)
lemma pim: Aug 3 3 4 0 2 2 6:=S 6 0 pbZ pcb
lemma pin: Aug 3 3 5 0 2 3 6:=A 6 0 pbZ pim
lemma pio: Aug 3 3 6 0 2 4 6:=A 6 0 pbZ pin
lemma pip: Aug 3 3 10 0 2 8 6:=let a:=A 6 0 pbZ pio;let b:=A 6 0 pbZ a;let c:=A 6 0 pbZ b;A 6 0 pbZ c
lemma piq: Aug 3 3 23 0 2 21 6:=let a:=A 6 0 pbZ pip;let b:=A 6 0 pbZ a;let c:=A 6 0 pbZ b;let d:=A 6 0 pbZ c;let e:=A 6 0 pbZ d;let f:=A 6 0 pbZ e;let g:=A 6 0 pbZ f;let h:=A 6 0 pbZ g;let i:=A 6 0 pbZ h;let j:=A 6 0 pbZ i;let k:=A 6 0 pbZ j;let l:=A 6 0 pbZ k;A 6 0 pbZ l
lemma pir: Aug 3 3 36 0 2 34 6:=let a:=A 6 0 pbZ piq;let b:=A 6 0 pbZ a;let c:=A 6 0 pbZ b;let d:=A 6 0 pbZ c;let e:=A 6 0 pbZ d;let f:=A 6 0 pbZ e;let g:=A 6 0 pbZ f;let h:=A 6 0 pbZ g;let i:=A 6 0 pbZ h;let j:=A 6 0 pbZ i;let k:=A 6 0 pbZ j;let l:=A 6 0 pbZ k;A 6 0 pbZ l
lemma pis: Aug 1 3 4 1 6 0 0:=matrix_leaf (by decide)
lemma pit: Aug 1 2 4 0 4 0 1:=matrix_leaf (by decide)
lemma piu: Aug 1 2 4 0 4 2 0:=matrix_leaf (by decide)
lemma piv: Aug 1 3 33 0 33 0 2:=matrix_leaf (by decide)
lemma piw: Aug 3 4 33 0 11 33 7:=let a:=A 3 0 pac phZ;let b:=A 3 0 pac a;let c:=A 3 0 pac b;let d:=A 3 0 pac c;let e:=A 3 0 pac d;let f:=A 3 0 pac e;let g:=A 3 0 pac f;let h:=A 3 0 pac g;let i:=A 3 0 pac h;let j:=A 3 0 pac i;let k:=A 3 0 pac j;let l:=E 33 0 piv k;F 33 0 piv l
lemma pix: Aug 3 7 44 7 17 35 6:=let a:=A 6 0 pbZ pir;let b:=A 6 0 pbZ a;let c:=A 6 0 pbZ b;let d:=A 6 0 pbZ c;let e:=A 6 0 pbZ d;let f:=A 6 0 pbZ e;let g:=A 6 0 pbZ f;let h:=A 6 0 pbZ g;let i:=A 7 0 pdx piw;let j:=A 7 0 pdx i;let k:=A 6 0 pis j;let l:=A 5 1 pis k;let m:=A 4 2 pis l;let n:=A 3 3 pis m;let o:=A 2 4 pis n;let p:=A 1 5 pis o;let q:=A 0 6 pis p;Y 35 0 7 h q
lemma piy: Aug 3 9 50 16 34 32 0:=let a:=A 0 3 pac pik;let b:=A 0 3 pac a;let c:=A 0 3 pac b;let d:=A 0 3 pac c;let e:=A 0 3 pac d;let f:=A 0 3 pac e;let g:=A 0 3 pac f;let h:=A 5 7 pil pix;let i:=A 4 8 pil h;let j:=A 3 9 pil i;let k:=A 2 10 pil j;let l:=A 1 11 pil k;let m:=A 0 12 pil l;F 32 13 g m
lemma piz: Aug 5 12 50 30 71 58 0:=let a:=A 0 2 pa phU;let b:=A 0 2 pa a;let c:=A 0 2 pa b;let d:=A 0 2 pa c;let e:=A 0 3 pac pib;let f:=A 0 3 pac e;let g:=A 0 3 pac f;let h:=A 0 3 pac g;let i:=A 0 3 pac h;let j:=A 0 3 phV i;let k:=F 12 3 d j;let l:=A 0 3 pac pii;let m:=A 0 3 pac l;let n:=Y 35 2 3 pif m;let o:=Y 33 2 5 pif n;let p:=Y 31 2 7 pif o;let q:=F 31 9 pic p;let r:=F 32 16 pij piy;let s:=X 59 9 16 q r;F 58 25 k s
lemma piA: Aug 1 2 12 0 6 9 0:=matrix_leaf (by decide)
lemma piB: Aug 2 2 6 1 2 3 1:=A 1 1 pa pdL
lemma piC: Aug 2 2 7 1 3 3 1:=H 1 1 pa piB
lemma piD: Aug 2 2 8 1 3 4 1:=A 1 1 pa piC
lemma piE: Aug 2 2 9 1 4 4 1:=H 1 1 pa piD
lemma piF: Aug 2 2 10 1 4 5 1:=A 1 1 pa piE
lemma piG: Aug 2 2 11 1 5 5 1:=H 1 1 pa piF
lemma piH: Aug 2 2 12 1 5 6 1:=A 1 1 pa piG
lemma piI: Aug 2 2 12 2 4 6 0:=A 0 2 pa phQ
lemma piJ: Aug 2 3 8 1 9 1 2:=let a:=A 2 0 pbX phW;A 2 1 pac a
lemma piK: Aug 2 3 10 2 9 2 1:=let a:=A 1 1 pbX piJ;A 1 2 pac a
lemma piL: Aug 2 2 44 2 14 28 0:=let a:=A 0 2 pa phS;let b:=A 0 2 pa a;let c:=A 0 2 pa b;let d:=A 0 2 pa c;let e:=A 0 2 pa d;let f:=A 0 2 pa e;let g:=A 0 2 pa f;let h:=A 0 2 pa g;let i:=A 0 2 pa h;let j:=A 0 2 pa i;let k:=A 0 2 pa j;let l:=A 0 2 pa k;A 0 2 pa l
lemma piM: Aug 2 2 48 2 14 32 0:=let a:=A 0 2 pa piL;let b:=A 0 2 pa a;let c:=A 0 2 pa b;A 0 2 pa c
lemma piN: Aug 2 2 13 1 6 6 1:=H 1 1 pa piH
lemma piO: Aug 2 2 14 1 6 7 1:=A 1 1 pa piN
lemma piP: Aug 2 2 16 1 7 8 1:=let a:=H 1 1 pa piO;A 1 1 pa a
lemma piQ: Aug 2 2 17 1 8 8 1:=H 1 1 pa piP
lemma piR: Aug 2 2 30 1 14 15 1:=let a:=A 1 1 pa piQ;let b:=H 1 1 pa a;let c:=A 1 1 pa b;let d:=H 1 1 pa c;let e:=A 1 1 pa d;let f:=H 1 1 pa e;let g:=A 1 1 pa f;let h:=H 1 1 pa g;let i:=A 1 1 pa h;let j:=H 1 1 pa i;let k:=A 1 1 pa j;let l:=H 1 1 pa k;A 1 1 pa l
lemma piS: Aug 2 2 43 1 14 28 1:=let a:=A 1 1 pa piR;let b:=A 1 1 pa a;let c:=A 1 1 pa b;let d:=A 1 1 pa c;let e:=A 1 1 pa d;let f:=A 1 1 pa e;let g:=A 1 1 pa f;let h:=A 1 1 pa g;let i:=A 1 1 pa h;let j:=A 1 1 pa i;let k:=A 1 1 pa j;let l:=A 1 1 pa k;A 1 1 pa l
lemma piT: Aug 2 12 48 11 84 23 1:=let a:=A 1 1 pa piS;let b:=A 1 1 pa a;let c:=A 1 1 pa b;let d:=A 1 1 pa c;let e:=A 1 1 pa d;let f:=Y 31 1 2 e piM;let g:=Y 29 2 3 piM f;let h:=Y 27 2 5 piM g;let i:=Y 25 2 7 piM h;Y 23 2 9 piM i
lemma piU: Aug 1 2 48 0 38 29 0:=matrix_leaf (by decide)
lemma piV: Aug 12 12 50 71 30 144 0:=let a:=A 1 2 pac piK;let b:=A 1 2 pac a;let c:=F 2 2 piI b;let d:=F 1 4 piH c;let e:=F 1 5 piA d;let f:=F 1 5 piA e;let g:=F 1 5 piA f;let h:=F 1 5 piA g;let i:=F 1 5 piA h;let j:=Y 33 2 3 pie pii;let k:=Y 31 2 5 pie j;let l:=Y 29 2 7 pie k;let m:=Y 27 2 9 pie l;let n:=F 27 11 piU m;let o:=X 73 11 11 piT n;let p:=X 62 11 22 piT o;let q:=X 51 11 33 piT p;let r:=X 40 11 44 piT q;let s:=X 29 11 55 piT r;A 0 66 i s
lemma piW: Aug 1 5 50 0 90 32 0:=matrix_leaf (by decide)
lemma piX: Aug 1 2 50 0 46 27 0:=matrix_leaf (by decide)
lemma piY: Aug 2 2 25 2 4 19 0:=let a:=A 0 2 pa piI;let b:=A 0 2 pa a;let c:=A 0 2 pa b;let d:=A 0 2 pa c;let e:=A 0 2 pa d;let f:=A 0 2 pa e;let g:=A 0 2 pa f;let h:=A 0 2 pa g;let i:=A 0 2 pa h;let j:=A 0 2 pa i;let k:=A 0 2 pa j;let l:=A 0 2 pa k;A 0 2 pa l
lemma piZ: Aug 2 2 38 2 4 32 0:=let a:=A 0 2 pa piY;let b:=A 0 2 pa a;let c:=A 0 2 pa b;let d:=A 0 2 pa c;let e:=A 0 2 pa d;let f:=A 0 2 pa e;let g:=A 0 2 pa f;let h:=A 0 2 pa g;let i:=A 0 2 pa h;let j:=A 0 2 pa i;let k:=A 0 2 pa j;let l:=A 0 2 pa k;A 0 2 pa l
lemma pja: Aug 2 2 50 2 4 44 0:=let a:=A 0 2 pa piZ;let b:=A 0 2 pa a;let c:=A 0 2 pa b;let d:=A 0 2 pa c;let e:=A 0 2 pa d;let f:=A 0 2 pa e;let g:=A 0 2 pa f;let h:=A 0 2 pa g;let i:=A 0 2 pa h;let j:=A 0 2 pa i;let k:=A 0 2 pa j;A 0 2 pa k
lemma pjb: Aug 2 3 6 1 6 1 2:=A 2 1 pac pgv
lemma pjc: Aug 2 3 8 2 6 2 1:=let a:=A 1 1 pbX pjb;A 1 2 pac a
lemma pjd: Aug 2 3 21 3 6 14 0:=let a:=A 0 2 pbX pjc;let b:=A 0 3 pac a;let c:=A 0 3 pac b;let d:=A 0 3 pac c;let e:=A 0 3 pac d;let f:=A 0 3 pac e;let g:=A 0 3 pac f;let h:=A 0 3 pac g;let i:=A 0 3 pac h;let j:=A 0 3 pac i;let k:=A 0 3 pac j;let l:=A 0 3 pac k;A 0 3 pac l
lemma pje: Aug 2 3 34 3 6 27 0:=let a:=A 0 3 pac pjd;let b:=A 0 3 pac a;let c:=A 0 3 pac b;let d:=A 0 3 pac c;let e:=A 0 3 pac d;let f:=A 0 3 pac e;let g:=A 0 3 pac f;let h:=A 0 3 pac g;let i:=A 0 3 pac h;let j:=A 0 3 pac i;let k:=A 0 3 pac j;let l:=A 0 3 pac k;A 0 3 pac l
lemma pjf: Aug 2 3 47 3 6 40 0:=let a:=A 0 3 pac pje;let b:=A 0 3 pac a;let c:=A 0 3 pac b;let d:=A 0 3 pac c;let e:=A 0 3 pac d;let f:=A 0 3 pac e;let g:=A 0 3 pac f;let h:=A 0 3 pac g;let i:=A 0 3 pac h;let j:=A 0 3 pac i;let k:=A 0 3 pac j;let l:=A 0 3 pac k;A 0 3 pac l
lemma pjg: Aug 2 21 50 19 92 27 0:=let a:=A 0 3 pac pjf;let b:=A 0 3 pac a;let c:=A 0 3 pac b;let d:=Y 41 2 3 pja c;let e:=Y 39 2 5 pja d;let f:=Y 37 2 7 pja e;let g:=Y 35 2 9 pja f;let h:=Y 33 2 11 pja g;let i:=Y 31 2 13 pja h;let j:=Y 29 2 15 pja i;let k:=Y 27 2 17 pja j;let l:=F 27 19 piX k;F 27 19 piX l
lemma pjh: Aug 1 3 50 0 44 36 0:=matrix_leaf (by decide)
lemma pji: Aug 3 3 6 0 4 4 5:=Z 5 0 0 pbq (U pbq)
lemma pjj: Aug 3 3 15 0 9 11 5:=let a:=Z 5 0 0 pbq pji;let b:=Z 5 0 0 pbq (U a);Z 5 0 0 pbq b
lemma pjk: Aug 3 3 48 3 21 39 2:=let a:=Z 5 0 0 pbq (U pjj);let b:=Z 5 0 0 pbq a;let c:=Z 5 0 0 pbq b;let d:=Z 5 0 0 pbq c;let e:=Z 5 0 0 pbq d;let f:=Z 5 0 0 pbq e;let g:=Z 5 0 0 pbq f;let h:=Z 5 0 0 pbq g;let i:=Z 5 0 0 pbq h;let j:=Z 5 0 0 pbq i;let k:=A 4 0 pfN j;let l:=A 3 1 pfN k;A 2 2 pfN l
lemma pjl: Aug 1 3 18 1 34 0 0:=matrix_leaf (by decide)
lemma pjm: Aug 3 3 6 0 3 3 6:=S 6 0 pbZ pin
lemma pjn: Aug 3 3 7 0 3 4 6:=A 6 0 pbZ pjm
lemma pjo: Aug 3 3 8 0 4 4 6:=S 6 0 pbZ pjn
lemma pjp: Aug 3 3 11 0 5 6 6:=let a:=A 6 0 pbZ pjo;let b:=S 6 0 pbZ a;A 6 0 pbZ b
lemma pjq: Aug 3 3 13 0 6 7 6:=let a:=S 6 0 pbZ pjp;A 6 0 pbZ a
lemma pjr: Aug 3 3 20 0 6 14 6:=let a:=A 6 0 pbZ pjq;let b:=A 6 0 pbZ a;let c:=A 6 0 pbZ b;let d:=A 6 0 pbZ c;let e:=A 6 0 pbZ d;let f:=A 6 0 pbZ e;A 6 0 pbZ f
lemma pjs: Aug 3 3 26 0 6 20 6:=let a:=A 6 0 pbZ pjr;let b:=A 6 0 pbZ a;let c:=A 6 0 pbZ b;let d:=A 6 0 pbZ c;let e:=A 6 0 pbZ d;A 6 0 pbZ e
lemma pjt: Aug 3 3 32 0 6 26 6:=let a:=A 6 0 pbZ pjs;let b:=A 6 0 pbZ a;let c:=A 6 0 pbZ b;let d:=A 6 0 pbZ c;let e:=A 6 0 pbZ d;A 6 0 pbZ e
lemma pju: Aug 3 3 38 0 6 32 6:=let a:=A 6 0 pbZ pjt;let b:=A 6 0 pbZ a;let c:=A 6 0 pbZ b;let d:=A 6 0 pbZ c;let e:=A 6 0 pbZ d;A 6 0 pbZ e
lemma pjv: Aug 1 3 15 1 28 0 0:=matrix_leaf (by decide)
lemma pjw: Aug 1 3 12 1 22 0 0:=matrix_leaf (by decide)
lemma pjx: Aug 1 3 9 1 16 0 0:=matrix_leaf (by decide)
lemma pjy: Aug 1 3 6 1 10 0 0:=matrix_leaf (by decide)
lemma pjz: Aug 3 9 26 11 23 9 6:=let a:=A 4 0 pfN pjj;let b:=A 3 1 pfN a;let c:=A 2 2 pfN b;let d:=A 1 3 pfN c;let e:=A 0 4 pfN d;let f:=F 9 0 e pjr;let g:=A 5 5 pjy f;let h:=A 4 6 pjy g;let i:=A 3 7 pjy h;let j:=A 2 8 pjy i;let k:=A 1 9 pjy j;let l:=A 0 10 pjy k;Y 9 0 11 pjs l
lemma pjA: Aug 3 12 38 23 29 9 0:=let a:=A 5 11 pjx pjz;let b:=A 4 12 pjx a;let c:=A 3 13 pjx b;let d:=A 2 14 pjx c;let e:=A 1 15 pjx d;let f:=A 0 16 pjx e;let g:=Y 9 0 17 pjt f;let h:=A 5 17 pjw g;let i:=A 4 18 pjw h;let j:=A 3 19 pjw i;let k:=A 2 20 pjw j;let l:=A 1 21 pjw k;A 0 22 pjw l
lemma pjB: Aug 3 18 44 29 41 9 6:=let a:=A 6 0 pbZ pju;let b:=A 6 0 pbZ a;let c:=A 6 0 pbZ b;let d:=A 6 0 pbZ c;let e:=A 6 0 pbZ d;let f:=A 6 0 pbZ e;let g:=Y 9 0 23 pju pjA;let h:=A 5 23 pjv g;let i:=A 4 24 pjv h;let j:=A 3 25 pjv i;let k:=A 2 26 pjv j;let l:=A 1 27 pjv k;let m:=A 0 28 pjv l;Y 9 0 29 f m
lemma pjC: Aug 5 23 50 59 111 31 0:=let a:=F 27 19 piX pjg;let b:=A 1 3 pfN pjk;let c:=A 0 4 pfN b;let d:=A 5 29 pjl pjB;let e:=A 4 30 pjl d;let f:=A 3 31 pjl e;let g:=A 2 32 pjl f;let h:=A 1 33 pjl g;let i:=A 0 34 pjl h;let j:=Y 4 5 35 c i;let k:=F 4 40 pjh j;let l:=X 79 19 40 a k;F 31 59 piW l
lemma pjD: Aug 2 4 4 2 6 0 1:=F 0 2 pdw pge
lemma pjE: Aug 2 4 5 2 4 1 2:=Y 1 1 1 pdL pdL
lemma pjF: Aug 2 4 5 4 2 0 0:=Y 0 2 2 phO phO
lemma pjG: Aug 4 4 18 8 11 13 0:=let a:=X 0 2 4 pjE pjF;let b:=H 0 6 pjD a;let c:=A 0 8 pgI b;let d:=H 0 8 pgI c;let e:=A 0 8 pgI d;let f:=H 0 8 pgI e;let g:=A 0 8 pgI f;let h:=H 0 8 pgI g;let i:=A 0 8 pgI h;let j:=H 0 8 pgI i;let k:=A 0 8 pgI j;let l:=H 0 8 pgI k;A 0 8 pgI l
lemma pjH: Aug 4 4 28 8 21 23 0:=let a:=H 0 8 pgI pjG;let b:=A 0 8 pgI a;let c:=H 0 8 pgI b;let d:=A 0 8 pgI c;let e:=H 0 8 pgI d;let f:=A 0 8 pgI e;let g:=H 0 8 pgI f;let h:=A 0 8 pgI g;let i:=H 0 8 pgI h;A 0 8 pgI i
lemma pjI: Aug 4 4 32 8 25 27 0:=let a:=H 0 8 pgI pjH;let b:=A 0 8 pgI a;let c:=H 0 8 pgI b;A 0 8 pgI c
lemma pjJ: Aug 4 4 45 8 25 53 0:=let a:=A 0 8 pgI pjI;let b:=A 0 8 pgI a;let c:=A 0 8 pgI b;let d:=A 0 8 pgI c;let e:=A 0 8 pgI d;let f:=A 0 8 pgI e;let g:=A 0 8 pgI f;let h:=A 0 8 pgI g;let i:=A 0 8 pgI h;let j:=A 0 8 pgI i;let k:=A 0 8 pgI j;let l:=A 0 8 pgI k;A 0 8 pgI l
lemma pjK: Aug 4 4 50 8 25 63 0:=let a:=A 0 8 pgI pjJ;let b:=A 0 8 pgI a;let c:=A 0 8 pgI b;let d:=A 0 8 pgI c;A 0 8 pgI d
lemma pjL: Aug 4 4 41 8 21 49 0:=let a:=A 0 8 pgI pjH;let b:=A 0 8 pgI a;let c:=A 0 8 pgI b;let d:=A 0 8 pgI c;let e:=A 0 8 pgI d;let f:=A 0 8 pgI e;let g:=A 0 8 pgI f;let h:=A 0 8 pgI g;let i:=A 0 8 pgI h;let j:=A 0 8 pgI i;let k:=A 0 8 pgI j;let l:=A 0 8 pgI k;A 0 8 pgI l
lemma pjM: Aug 4 4 50 8 21 67 0:=let a:=A 0 8 pgI pjL;let b:=A 0 8 pgI a;let c:=A 0 8 pgI b;let d:=A 0 8 pgI c;let e:=A 0 8 pgI d;let f:=A 0 8 pgI e;let g:=A 0 8 pgI f;let h:=A 0 8 pgI g;A 0 8 pgI h
lemma pjN: Aug 2 2 43 1 18 24 1:=let a:=H 1 1 pa piR;let b:=A 1 1 pa a;let c:=H 1 1 pa b;let d:=A 1 1 pa c;let e:=H 1 1 pa d;let f:=A 1 1 pa e;let g:=H 1 1 pa f;let h:=A 1 1 pa g;let i:=A 1 1 pa h;let j:=A 1 1 pa i;let k:=A 1 1 pa j;let l:=A 1 1 pa k;A 1 1 pa l
lemma pjO: Aug 2 2 46 2 18 26 0:=let a:=H 0 2 pa phT;let b:=A 0 2 pa a;let c:=H 0 2 pa b;let d:=A 0 2 pa c;let e:=H 0 2 pa d;let f:=A 0 2 pa e;let g:=A 0 2 pa f;let h:=A 0 2 pa g;let i:=A 0 2 pa h;let j:=A 0 2 pa i;let k:=A 0 2 pa j;let l:=A 0 2 pa k;A 0 2 pa l
lemma pjP: Aug 1 2 48 0 42 27 0:=matrix_leaf (by decide)
lemma pjQ: Aug 2 3 23 3 9 14 0:=let a:=A 0 2 pbX piK;let b:=A 0 3 pac a;let c:=A 0 3 pac b;let d:=A 0 3 pac c;let e:=A 0 3 pac d;let f:=A 0 3 pac e;let g:=A 0 3 pac f;let h:=A 0 3 pac g;let i:=A 0 3 pac h;let j:=A 0 3 pac i;let k:=A 0 3 pac j;let l:=A 0 3 pac k;A 0 3 pac l
lemma pjR: Aug 2 3 36 3 9 27 0:=let a:=A 0 3 pac pjQ;let b:=A 0 3 pac a;let c:=A 0 3 pac b;let d:=A 0 3 pac c;let e:=A 0 3 pac d;let f:=A 0 3 pac e;let g:=A 0 3 pac f;let h:=A 0 3 pac g;let i:=A 0 3 pac h;let j:=A 0 3 pac i;let k:=A 0 3 pac j;let l:=A 0 3 pac k;A 0 3 pac l
lemma pjS: Aug 2 4 48 3 36 39 0:=let a:=A 0 3 pac pjR;let b:=A 0 3 pac a;let c:=A 0 3 pac b;let d:=A 0 3 pac c;let e:=A 0 3 pac d;let f:=A 0 3 pac e;let g:=A 0 3 pac f;let h:=A 0 3 pac g;let i:=A 0 3 pac h;let j:=A 0 3 pac i;let k:=A 0 3 pac j;let l:=A 0 3 pac k;F 39 3 pjP l
lemma pjT: Aug 4 4 50 7 34 68 0:=let a:=A 1 1 pa pjN;let b:=A 1 1 pa a;let c:=A 1 1 pa b;let d:=A 1 1 pa c;let e:=A 1 1 pa d;let f:=A 0 2 pa pjO;let g:=A 0 2 pa f;let h:=Y 27 1 2 e g;let i:=X 33 3 3 h pjS;A 0 6 peg i
lemma pjU: Aug 4 20 50 38 131 37 0:=let a:=Y 60 8 7 pjM pjT;let b:=Y 53 7 15 pjT a;let c:=Y 45 8 22 pjM b;Y 37 8 30 pjM c
lemma pjV: Aug 2 4 4 1 8 1 1:=F 1 1 pdw par
lemma pjW: Aug 4 4 8 0 5 9 9:=Z 9 0 0 (U pN) phr
lemma pjX: Aug 4 4 46 7 18 52 2:=let a:=Z 9 0 0 phr pjW;let b:=Z 9 0 0 phr a;let c:=Z 9 0 0 phr b;let d:=Z 9 0 0 phr c;let e:=Z 9 0 0 phr d;let f:=Z 9 0 0 phr e;let g:=A 8 0 pjV f;let h:=A 7 1 pjV g;let i:=A 6 2 pjV h;let j:=A 5 3 pjV i;let k:=A 4 4 pjV j;let l:=A 3 5 pjV k;A 2 6 pjV l
lemma pjY: Aug 4 4 50 9 20 54 0:=let a:=A 1 7 pjV pjX;A 0 8 pjV a
lemma pjZ: Aug 4 4 45 8 33 45 0:=let a:=H 0 8 pgI pjI;let b:=A 0 8 pgI a;let c:=H 0 8 pgI b;let d:=A 0 8 pgI c;let e:=H 0 8 pgI d;let f:=A 0 8 pgI e;let g:=H 0 8 pgI f;let h:=A 0 8 pgI g;let i:=A 0 8 pgI h;let j:=A 0 8 pgI i;let k:=A 0 8 pgI j;let l:=A 0 8 pgI k;A 0 8 pgI l
lemma pka: Aug 4 4 50 8 33 55 0:=let a:=A 0 8 pgI pjZ;let b:=A 0 8 pgI a;let c:=A 0 8 pgI b;let d:=A 0 8 pgI c;A 0 8 pgI d
lemma pkb: Aug 17 36 50 303 0 0 0:=let a:=E 0 71 piz piV;let b:=F 31 59 piW pjC;let c:=E 17 8 pjK pjK;let d:=F 9 16 pjK c;let e:=Y 46 9 8 pjY pka;let f:=Y 38 8 17 pka e;let g:=Y 29 9 25 pjY f;let h:=Y 20 9 34 pjY g;let i:=X 88 38 43 pjU h;let j:=X 50 38 81 pjU i;let k:=F 70 119 d j;let l:=X 0 59 143 b k;F 0 202 a l
lemma pkc: Aug 4 4 8 0 4 16 6:=D 6 0 pgu pgu
lemma pkd: Aug 4 4 6 1 4 11 4:=C 4 0 pW pR
lemma pke: Aug 4 4 6 1 2 7 8:=A 8 0 pjV phr
lemma pkf: Aug 4 4 6 0 4 8 8:=B 8 0 pe pe
lemma pkg: Aug 4 6 8 1 6 16 7:=D 7 0 pke pkf
lemma pkh: Aug 4 4 5 0 3 7 8:=B 8 0 pQ pe
lemma pki: Aug 3 5 5 2 1 3 7:=F 3 2 pch pbr
lemma pkj: Aug 3 5 5 0 10 2 7:=X 10 0 0 phb pdG
lemma pkk: Aug 5 5 5 0 3 10 12:=E 10 0 pdJ pkj
lemma pkl: Aug 5 8 9 3 30 3 14:=let a:=B 2 0 paT pkh;let b:=O 1 0 pki pkk;B 14 2 a b
lemma pkm: Aug 4 4 8 0 2 20 5:=D 5 0 pfu pfu
lemma pkn: Aug 2 4 4 0 0 4 4:=Y 4 0 0 pL pL
lemma pko: Aug 3 4 4 0 0 4 8:=E 4 0 pbt pbt
lemma pkp: Aug 4 4 5 0 8 12 0:=B 0 0 pkn pko
lemma pkq: Aug 4 5 8 1 21 1 7:=B 7 0 paP pkp
lemma pkr: Aug 4 4 6 0 2 7 10:=A 10 0 pdW pfu
lemma pks: Aug 2 4 6 0 2 5 4:=D 4 0 peP pd
lemma pkt: Aug 3 4 6 0 2 6 7:=D 7 0 pcA pcA
lemma pku: Aug 4 5 6 0 11 2 11:=E 2 0 pks pkt
lemma pkv: Aug 5 6 8 0 4 22 11:=B 11 0 pku pku
lemma pkw: Aug 4 5 5 2 4 3 9:=E 3 1 pdY pfg
lemma pkx: Aug 2 5 5 3 5 1 1:=Y 1 2 1 phO peq
lemma pky: Aug 2 4 5 1 8 0 3:=D 3 1 pgQ pah
lemma pkz: Aug 2 4 9 1 16 0 3:=Z 3 0 1 pdj pky
lemma pkA: Aug 1 3 9 0 3 8 0:=matrix_leaf (by decide)
lemma pkB: Aug 3 3 6 0 2 6 5:=Z 5 0 0 pbq pbq
lemma pkC: Aug 3 3 9 0 3 9 5:=Z 5 0 0 pbq pkB
lemma pkD: Aug 3 4 9 0 17 3 5:=E 3 0 pkA pkC
lemma pkE: Aug 5 5 5 0 2 10 13:=E 10 0 pdJ phc
lemma pkF: Aug 5 5 9 0 4 23 10:=C 10 0 phf pkE
lemma pkG: Aug 10 17 17 23 121 0 42:=let a:=Z 6 0 2 pgC pbJ;let b:=E 2 2 pkc a;let c:=D 10 1 pkd pgF;let d:=E 4 1 c pkg;let e:=B 24 3 b d;let f:=B 27 3 pkl pkl;let g:=D 23 6 e f;let h:=C 1 1 pkm pkq;let i:=D 7 0 pkr pkr;let j:=B 4 0 i pkv;let k:=B 41 0 h j;let l:=C 1 2 pgk pkw;let m:=X 3 3 2 pkx pdR;let n:=C 2 5 pfY m;let o:=E 2 6 l n;let p:=E 16 0 pkz pkD;let q:=E 3 0 p pkF;let r:=L 29 1 o q;let s:=C 19 11 k r;E 0 12 g s
lemma pkH: Aug 2 4 4 2 0 2 2:=Y 2 1 1 pgD pgD
lemma pkI: Aug 4 4 4 2 0 5 6:=X 0 0 2 paN pkH
lemma pkJ: Aug 4 4 8 2 1 12 6:=Z 6 0 2 pgC pkI
lemma pkK: Aug 2 4 6 0 3 6 3:=D 3 0 px paN
lemma pkL: Aug 2 4 6 0 0 6 4:=D 4 0 peP peP
lemma pkM: Aug 2 6 8 0 3 7 6:=D 6 0 pkK pkL
lemma pkN: Aug 1 3 3 0 0 0 3:=matrix_leaf (by decide)
lemma pkO: Aug 2 3 3 0 0 3 3:=F 3 0 pac pr
lemma pkP: Aug 3 3 3 0 0 3 6:=X 0 0 0 pkN pkO
lemma pkQ: Aug 3 3 6 0 1 5 6:=Z 6 0 0 pcb pkP
lemma pkR: Aug 3 3 6 0 1 11 3:=D 3 0 pbq pkP
lemma pkS: Aug 3 6 6 0 16 1 9:=E 1 0 pkQ pkR
lemma pkT: Aug 2 3 6 1 6 5 0:=D 0 0 pea pad
lemma pkU: Aug 3 3 6 0 7 9 1:=L 1 0 pbq pcb
lemma pkV: Aug 3 5 6 1 14 6 1:=E 6 0 pkT pkU
lemma pkW: Aug 3 3 5 0 0 5 6:=A 6 0 pde pkP
lemma pkX: Aug 3 3 5 0 0 10 3:=C 3 0 pbl pkP
lemma pkY: Aug 3 5 6 0 15 9 0:=B 0 0 pkW pkX
lemma pkZ: Aug 5 6 6 1 15 1 14:=B 14 0 pkV pkY
lemma pla: Aug 6 6 8 1 2 23 15:=B 15 1 pkS pkZ
lemma plb: Aug 6 8 8 1 30 2 21:=E 2 1 pkM pla
lemma plc: Aug 8 8 10 3 3 33 28:=let a:=D 6 0 pgu phr;let b:=E 1 2 a pkJ;B 28 1 b plb
lemma pld: Aug 4 4 5 0 1 9 8:=B 8 0 pdj pgJ
lemma ple: Aug 4 5 8 0 18 16 1:=B 1 0 pld pld
lemma plf: Aug 2 4 5 0 8 1 4:=D 4 0 pgQ pD
lemma plg: Aug 4 5 5 1 2 7 9:=E 7 1 plf pfh
lemma plh: Aug 5 5 8 2 16 16 1:=O 1 1 plg plg
lemma pli: Aug 5 8 9 2 32 2 16:=C 16 2 ple plh
lemma plj: Aug 4 5 8 1 4 13 8:=D 8 0 pbd pld
lemma plk: Aug 3 5 5 1 8 3 5:=E 3 1 pcH pdQ
lemma pll: Aug 3 5 5 0 15 1 5:=X 15 0 0 phI pfF
lemma plm: Aug 5 5 5 0 1 9 15:=B 15 0 pfI pll
lemma pln: Aug 5 5 8 1 4 20 8:=C 8 0 plk plm
lemma plo: Aug 5 8 9 2 33 16 3:=B 3 1 plj pln
lemma plp: Aug 4 4 5 0 2 8 8:=B 8 0 pQ pgJ
lemma plq: Aug 4 5 8 0 4 16 8:=D 8 0 plp plp
lemma plr: Aug 2 3 5 1 7 1 1:=A 1 1 paq pdO
lemma pls: Aug 2 5 5 1 10 1 3:=F 1 1 pce plr
lemma plt: Aug 2 2 5 0 5 5 0:=A 0 0 pk pB
lemma plu: Aug 2 4 5 0 10 5 0:=C 0 0 pL pav
lemma plv: Aug 2 5 6 0 15 0 5:=D 5 0 plt plu
lemma plw: Aug 3 3 5 0 6 9 0:=B 0 0 pkO pkP
lemma plx: Aug 2 3 3 0 2 2 3:=F 2 0 pcI pc
lemma ply: Aug 3 5 6 0 2 12 4:=D 4 0 pdf pdf
lemma plz: Aug 3 3 5 0 1 9 3:=C 3 0 pbl pbq
lemma plA: Aug 3 5 6 0 2 6 9:=D 9 0 plz plz
lemma plB: Aug 3 5 9 0 3 9 9:=G 9 0 plz plA
lemma plC: Aug 2 3 4 0 8 0 2:=B 2 0 paq paq
lemma plD: Aug 3 3 4 0 0 8 3:=B 3 0 pbl pbl
lemma plE: Aug 3 4 5 0 0 5 8:=C 8 0 plC plD
lemma plF: Aug 2 3 5 1 0 4 2:=G 2 1 pr pbV
lemma plG: Aug 2 5 5 1 0 4 4:=Y 4 0 1 pfG plF
lemma plH: Aug 2 5 9 2 0 7 3:=G 3 1 pfD plG
lemma plI: Aug 2 5 7 0 14 7 1:=D 1 0 pdI plf
lemma plJ: Aug 2 3 7 0 14 0 2:=Z 2 0 0 pde plC
lemma plK: Aug 2 4 7 0 14 0 4:=G 4 0 paR pdj
lemma plL: Aug 2 7 7 0 28 0 6:=Y 0 0 0 plJ plK
lemma plM: Aug 1 7 7 0 28 0 3:=matrix_leaf (by decide)
lemma plN: Aug 2 3 7 0 9 1 3:=Z 3 0 0 pad pav
lemma plO: Aug 2 3 4 0 9 2 0:=B 0 0 peX pr
lemma plP: Aug 2 7 7 0 28 1 5:=let a:=G 2 0 plO pdW;Y 1 0 0 plN a
lemma plQ: Aug 3 7 7 0 28 1 8:=X 28 0 0 plM plP
lemma plR: Aug 5 7 7 0 28 1 14:=X 28 0 0 plL plQ
lemma plS: Aug 9 10 17 7 7 72 30:=let a:=O 2 0 plx pdP;let b:=C 6 0 plw a;let c:=E 15 0 plv b;let d:=A 10 0 pls c;let e:=B 3 1 plq d;let f:=B 32 1 plo e;let g:=G 4 0 pdf ply;let h:=D 3 2 plE pki;let i:=E 1 2 plB h;let j:=F 1 2 g i;let k:=A 14 0 plI plR;let l:=F 0 0 plH k;let m:=B 40 2 j l;C 30 4 f m
lemma plT: Aug 17 17 20 37 0 101 107:=let a:=B 30 2 pli pli;let b:=D 29 4 plc a;let c:=E 0 7 b plS;B 107 14 pkG c
lemma plU: Aug 4 5 8 0 2 16 9:=D 9 0 pld pld
lemma plV: Aug 1 4 4 1 9 0 0:=matrix_leaf (by decide)
lemma plW: Aug 3 4 4 1 9 0 3:=X 9 1 0 plV pcS
lemma plX: Aug 4 4 5 1 0 6 9:=B 9 1 pcS plW
lemma plY: Aug 2 4 8 0 16 0 4:=Z 4 0 0 pdj pdj
lemma plZ: Aug 2 4 8 0 20 0 3:=Z 3 0 0 pcS pcS
lemma pma: Aug 2 8 8 0 36 0 7:=Y 0 0 0 plY plZ
lemma pmb: Aug 2 4 8 0 18 1 3:=Z 3 0 0 pQ pcS
lemma pmc: Aug 2 8 8 0 36 1 6:=Y 1 0 0 pmb pmb
lemma pmd: Aug 6 8 8 0 36 1 20:=let a:=X 36 0 0 pmc pma;X 36 0 0 pma a
lemma pme: Aug 4 5 8 1 15 17 0:=B 0 0 plX pld
lemma pmf: Aug 5 8 9 3 35 1 13:=let a:=B 1 1 plg plg;B 13 2 pme a
lemma pmg: Aug 3 4 4 0 0 6 6:=E 6 0 pav pav
lemma pmh: Aug 3 4 6 0 0 9 6:=A 6 0 pav pmg
lemma pmi: Aug 3 5 6 0 3 9 6:=C 6 0 pdI phe
lemma pmj: Aug 3 6 9 0 3 12 9:=D 9 0 pmh pmi
lemma pmk: Aug 2 3 5 0 0 5 3:=G 3 0 pr pkO
lemma pml: Aug 3 5 5 0 15 0 6:=E 0 0 pmk pkX
lemma pmm: Aug 5 5 6 0 1 11 15:=B 15 0 pll pml
lemma pmn: Aug 5 6 9 0 3 26 11:=C 11 0 pku pmm
lemma pmo: Aug 5 6 6 0 18 2 13:=E 2 0 plA ply
lemma pmp: Aug 2 3 6 0 9 2 2:=Z 2 0 0 pde paj
lemma pmq: Aug 3 4 6 0 2 9 5:=E 9 0 phW pmp
lemma pmr: Aug 3 6 6 0 2 8 9:=C 9 0 phW pmq
lemma pms: Aug 6 6 6 0 2 16 18:=X 2 0 0 pmr pmr
lemma pmt: Aug 4 5 9 1 21 16 0:=C 0 0 plX pfJ
lemma pmu: Aug 3 5 6 0 13 9 1:=B 1 0 pdf plz
lemma pmv: Aug 5 7 9 1 28 21 1:=let a:=A 1 0 plz pmu;E 21 1 a pmt
lemma pmw: Aug 3 3 4 0 6 6 0:=B 0 0 pkO pkO
lemma pmx: Aug 3 4 5 0 10 0 6:=C 6 0 paR pmw
lemma pmy: Aug 4 5 6 1 2 9 9:=B 9 0 pbh pmx
lemma pmz: Aug 3 3 5 1 5 7 0:=B 0 0 pbV pbq
lemma pmA: Aug 3 5 5 1 8 1 7:=C 7 1 pcZ pmz
lemma pmB: Aug 3 5 5 1 8 0 8:=E 0 0 plF pdf
lemma pmC: Aug 5 5 6 2 1 15 7:=B 7 1 pmA pmB
lemma pmD: Aug 3 4 6 0 12 0 6:=D 6 0 pmw pmw
lemma pmE: Aug 4 6 6 0 0 12 12:=E 12 0 pmD pmD
lemma pmF: Aug 4 4 5 0 10 10 0:=B 0 0 pkn pmg
lemma pmG: Aug 4 5 6 0 15 0 10:=C 10 0 plu pmF
lemma pmH: Aug 5 6 6 0 0 15 15:=E 15 0 plv pmG
lemma pmI: Aug 6 6 9 0 27 27 0:=B 0 0 pmE pmH
lemma pmJ: Aug 11 17 17 10 134 0 75:=let a:=D 5 1 plX plX;let b:=E 0 2 plU a;let c:=B 34 0 b pmd;let d:=E 3 0 pmj pmn;let e:=B 35 0 pmf d;let f:=D 31 3 c e;let g:=C 2 0 plA pmo;let h:=B 2 0 pmr pms;let i:=B 24 0 g h;let j:=C 20 1 pmt pmv;let k:=B 0 2 pmy pmC;let l:=C 24 0 k pmI;let m:=E 41 3 j l;let n:=A 44 5 i m;E 0 5 f n
lemma pmK: Aug 17 17 21 33 0 117 111:=B 111 10 pkG pmJ
lemma pmL: Aug 4 5 7 1 3 13 7:=C 7 0 pfh plp
lemma pmM: Aug 5 7 8 2 26 14 2:=B 2 1 pmL pmL
lemma pmN: Aug 3 5 8 1 17 11 0:=C 0 1 plz pmB
lemma pmO: Aug 5 7 8 1 27 17 1:=E 17 0 pmN ple
lemma pmP: Aug 4 5 8 2 3 14 6:=D 6 2 plp pdl
lemma pmQ: Aug 5 8 8 3 27 2 14:=E 2 1 pmP plj
lemma pmR: Aug 2 3 7 1 0 6 2:=Z 2 0 1 pkO pcz
lemma pmS: Aug 2 4 4 1 0 3 3:=Y 3 1 0 pgD pL
lemma pmT: Aug 2 4 7 1 0 6 3:=G 3 1 peP pmS
lemma pmU: Aug 2 7 7 2 0 5 5:=Y 5 1 1 pmR pmT
lemma pmV: Aug 1 7 7 0 21 0 4:=matrix_leaf (by decide)
lemma pmW: Aug 2 7 7 0 21 1 7:=let a:=G 4 0 paR paQ;Y 1 0 0 plN a
lemma pmX: Aug 3 7 7 0 21 1 11:=X 21 0 0 pmV pmW
lemma pmY: Aug 4 7 7 0 21 1 15:=let a:=G 6 0 pv pM;let b:=Y 0 0 0 plJ a;X 21 0 0 pmW b
lemma pmZ: Aug 7 7 7 0 2 21 26:=E 21 0 pmX pmY
lemma pna: Aug 2 3 5 1 5 4 0:=C 0 1 pc pea
lemma pnb: Aug 2 5 7 1 15 0 4:=D 4 0 pna plu
lemma pnc: Aug 3 5 7 0 16 3 6:=C 6 0 plw pfA
lemma pnd: Aug 5 5 7 1 3 15 10:=E 15 0 pnb pnc
lemma pne: Aug 5 7 8 1 28 14 3:=let a:=D 4 0 pdf pfm;B 3 1 a pnd
lemma pnf: Aug 2 4 6 0 14 5 0:=D 0 0 pav plC
lemma png: Aug 4 4 6 1 7 11 2:=B 2 0 py pR
lemma pnh: Aug 4 4 6 0 8 16 0:=B 0 0 pko pko
lemma pni: Aug 2 4 5 0 14 3 0:=C 0 0 pgU pav
lemma pnj: Aug 2 5 7 0 22 1 3:=D 3 0 pcZ pni
lemma pnk: Aug 1 3 7 0 3 6 0:=matrix_leaf (by decide)
lemma pnl: Aug 5 5 7 2 2 20 5:=let a:=A 2 1 pbg plW;let b:=F 1 2 pnk a;E 20 2 pnj b
lemma pnm: Aug 2 3 4 2 5 0 0:=B 0 2 paq pbn
lemma pnn: Aug 3 4 5 2 1 3 5:=C 5 0 pnm pcA
lemma pno: Aug 3 3 5 0 2 8 3:=C 3 0 pad pbq
lemma pnp: Aug 3 5 6 0 16 6 2:=B 2 0 pno pno
lemma pnq: Aug 2 4 6 0 10 7 0:=D 0 0 pbt pav
lemma pnr: Aug 3 4 6 0 10 9 1:=B 1 0 pdr pcA
lemma pns: Aug 4 5 6 0 16 10 1:=E 10 0 pnq pnr
lemma pnt: Aug 5 6 7 0 16 3 16:=B 16 0 pnp pns
lemma pnu: Aug 2 4 8 0 12 0 5:=Z 5 0 0 pcD pcD
lemma pnv: Aug 3 4 4 0 8 0 6:=E 0 0 peP peP
lemma pnw: Aug 3 4 8 0 12 3 6:=Z 6 0 0 pei pnv
lemma pnx: Aug 4 5 8 0 3 12 11:=E 12 0 pnu pnw
lemma pny: Aug 2 5 5 0 10 0 6:=F 0 0 pfG pch
lemma pnz: Aug 4 5 5 0 10 1 11:=X 10 0 0 pdJ pny
lemma pnA: Aug 2 4 5 0 5 5 2:=D 2 0 pf paJ
lemma pnB: Aug 2 4 5 0 0 5 4:=D 4 0 pL peP
lemma pnC: Aug 2 5 8 0 5 6 5:=D 5 0 pnA pnB
lemma pnD: Aug 3 3 4 2 0 4 2:=B 2 1 pea pea
lemma pnE: Aug 3 4 5 2 0 5 4:=C 4 2 pav pnD
lemma pnF: Aug 5 5 8 3 2 14 9:=let a:=D 4 1 pnE pgw;X 2 0 3 pnC a
lemma pnG: Aug 10 15 17 15 111 56 0:=let a:=B 27 1 pne pne;let b:=D 5 0 pfu pR;let c:=D 4 2 phr pbJ;let d:=E 2 2 b c;let e:=D 5 0 pnf pnf;let f:=B 7 0 png pnh;let g:=E 27 1 e f;let h:=E 2 1 pkM g;let i:=B 32 1 d h;let j:=C 25 3 a i;let k:=C 12 0 pdn pdz;let l:=B 1 2 k pnl;let m:=D 3 2 pkW pnn;let n:=C 1 0 m pnt;let o:=B 24 2 l n;let p:=B 10 0 phf pnz;let q:=B 3 0 pnx p;let r:=B 0 3 pmP pnF;let s:=B 28 5 q r;let t:=B 31 5 o s;B 0 10 j t
lemma pnH: Aug 2 4 5 0 13 1 2:=C 2 0 pap pdx
lemma pnI: Aug 4 5 8 1 20 13 0:=A 0 0 pfD pns
lemma pnJ: Aug 5 6 8 1 19 20 1:=let a:=D 1 0 pnH plf;E 20 1 a pnI
lemma pnK: Aug 5 8 10 1 31 3 20:=let a:=B 2 0 pdz plp;C 20 1 a pnJ
lemma pnL: Aug 4 5 6 0 3 12 8:=C 8 0 plf plp
lemma pnM: Aug 2 3 5 0 5 5 1:=C 1 0 pc pad
lemma pnN: Aug 3 3 5 1 4 8 0:=B 0 0 pbV pcb
lemma pnO: Aug 3 5 5 1 13 1 4:=B 4 1 pnM pnN
lemma pnP: Aug 3 5 5 1 13 0 5:=E 0 0 plF plz
lemma pnQ: Aug 5 5 6 2 1 9 12:=B 12 1 pnO pnP
lemma pnR: Aug 5 9 10 3 37 1 19:=let a:=B 1 2 pnL pnQ;C 19 2 pmt a
lemma pnS: Aug 2 4 5 0 7 4 2:=D 2 0 pf pdZ
lemma pnT: Aug 4 5 6 1 4 11 6:=C 6 1 pnS plX
lemma pnU: Aug 2 5 6 1 0 5 4:=D 4 0 plF pmk
lemma pnV: Aug 2 6 6 0 18 0 6:=Y 0 0 0 phW phW
lemma pnW: Aug 1 6 6 0 18 0 3:=matrix_leaf (by decide)
lemma pnX: Aug 2 2 6 0 1 5 2:=Z 2 0 0 pc pr
lemma pnY: Aug 2 4 6 0 13 1 3:=A 3 0 pP pQ
lemma pnZ: Aug 2 6 6 0 18 1 5:=F 1 0 pnX pnY
lemma poa: Aug 3 6 6 0 18 1 8:=X 18 0 0 pnW pnZ
lemma pob: Aug 5 6 6 0 18 1 14:=X 18 0 0 pnV poa
lemma poc: Aug 5 6 8 1 23 18 0:=C 0 0 pnU pob
lemma pod: Aug 3 4 5 1 1 8 3:=C 3 1 pbt pfO
lemma poe: Aug 4 5 5 1 12 1 7:=E 1 1 phd pod
lemma pof: Aug 4 5 6 1 1 11 8:=C 8 0 pky pld
lemma pog: Aug 5 5 6 0 2 10 15:=B 15 0 pll pll
lemma poh: Aug 5 5 9 1 17 21 2:=B 2 0 plg pkk
lemma poi: Aug 10 17 20 18 123 0 68:=let a:=E 30 1 pnK pnK;let b:=E 34 3 pnR pnR;let c:=B 0 6 a b;let d:=B 1 1 paT pfn;let e:=D 14 2 ple d;let f:=B 3 1 pnT pnT;let g:=B 21 1 f poc;let h:=E 28 3 e g;let i:=C 0 1 pcE poe;let j:=B 1 0 pof pog;let k:=C 21 1 i j;let l:=D 20 1 poh poh;let m:=E 31 2 k l;let n:=B 0 5 h m;D 68 10 c n
lemma poj: Aug 5 5 5 0 4 10 11:=E 10 0 pdG pkj
lemma pok: Aug 5 5 8 1 15 17 3:=B 3 0 phF poj
lemma pol: Aug 2 5 7 2 0 5 3:=D 3 1 plF pfD
lemma pom: Aug 5 7 7 0 21 2 18:=X 21 0 0 pmW pmX
lemma pon: Aug 2 5 5 1 10 0 4:=F 0 1 pdH pgv
lemma poo: Aug 3 5 6 0 11 9 2:=B 2 0 pin pno
lemma pop: Aug 5 5 9 1 18 20 2:=let a:=D 0 1 plf pon;let b:=A 2 0 pno poo;X 18 1 0 a b
lemma poq: Aug 4 4 4 0 2 7 7:=W 2 0 paN paN
lemma por: Aug 4 4 6 1 3 9 6:=A 6 0 peg poq
lemma pos: Aug 2 4 6 1 10 0 3:=D 3 0 pah paR
lemma pot: Aug 4 4 6 0 1 11 8:=B 8 0 pgJ pnv
lemma pou: Aug 4 6 6 1 1 10 11:=F 10 0 pos pot
lemma pov: Aug 5 5 5 0 3 7 15:=B 15 0 pfF phJ
lemma pow: Aug 5 5 9 1 16 22 2:=L 2 0 plg pov
lemma pox: Aug 5 9 10 2 32 4 21:=D 21 1 pow pow
lemma poy: Aug 10 17 20 22 119 0 61:=let a:=D 15 1 plh pok;let b:=C 19 1 pnI pnJ;let c:=E 29 2 a b;let d:=D 1 0 pfh phJ;let e:=C 0 0 pol pom;let f:=C 20 2 d e;let g:=D 19 1 pop pop;let h:=E 33 2 f g;let i:=B 0 5 c h;let j:=B 1 0 pcE plp;let k:=B 1 1 pfW pbd;let l:=D 10 3 j k;let m:=B 2 1 pfv por;let n:=L 0 1 pou pou;let o:=C 19 2 m n;let p:=E 27 4 l o;let q:=E 30 2 pox pox;let r:=B 0 4 p q;D 61 12 i r
lemma poz: Aug 17 20 35 71 0 224 70:=let a:=B 25 1 pmM pmO;let b:=B 24 3 pmQ pmQ;let c:=C 25 6 a b;let d:=A 2 0 pgL pgY;let e:=C 5 1 plw pbC;let f:=D 3 1 d e;let g:=B 0 0 pmU pmZ;let h:=C 30 2 f g;let i:=B 31 2 plo plo;let j:=B 29 4 h i;let k:=B 0 7 c j;let l:=B 95 15 k pnG;let m:=E 101 22 poi poy;C 70 40 l m
lemma poA: Aug 4 4 5 0 0 10 8:=B 8 0 pdj pnv
lemma poB: Aug 2 4 5 0 10 0 4:=D 4 0 pgQ paR
lemma poC: Aug 4 5 5 0 0 10 10:=E 10 0 poB pmx
lemma poD: Aug 4 8 10 0 2 19 16:=let a:=D 10 0 poA poA;D 16 0 a plU
lemma poE: Aug 4 5 5 0 10 0 12:=E 0 0 pnB plE
lemma poF: Aug 5 5 8 0 1 23 10:=B 10 0 pnz poE
lemma poG: Aug 5 8 10 0 2 20 23:=D 23 0 poF poF
lemma poH: Aug 5 5 9 2 3 19 9:=A 9 1 pon pnd
lemma poI: Aug 2 4 5 2 6 0 2:=D 2 1 peI pah
lemma poJ: Aug 4 5 5 3 1 5 7:=E 5 1 poI pfh
lemma poK: Aug 10 17 17 11 134 0 64:=let a:=B 0 0 poA poA;let b:=B 0 0 poC poC;let c:=C 20 0 a b;let d:=B 14 1 pme pok;let e:=B 34 2 c d;let f:=D 31 2 plc e;let g:=E 2 0 poD poG;let h:=D 7 1 plp plg;let i:=E 2 2 h poH;let j:=G 7 3 poA poJ;let k:=E 1 0 j pkF;let l:=B 33 3 i k;let m:=C 33 6 g l;E 0 6 f m
lemma poL: Aug 4 5 8 2 5 14 5:=D 5 1 pam plX
lemma poM: Aug 4 4 6 1 2 10 6:=C 6 0 peg pgC
lemma poN: Aug 4 6 8 1 17 14 3:=B 3 0 por pkf
lemma poO: Aug 5 5 6 2 0 10 12:=B 12 1 pnP pnP
lemma poP: Aug 6 8 9 3 35 3 15:=let a:=B 0 2 plA poO;B 15 2 poN a
lemma poQ: Aug 4 4 5 0 5 5 8:=B 8 0 pO pcr
lemma poR: Aug 2 3 4 0 0 8 0:=D 0 0 pu pu
lemma poS: Aug 3 4 4 0 12 0 3:=E 0 0 peP poR
lemma poT: Aug 4 4 5 0 0 5 12:=B 12 0 pgV poS
lemma poU: Aug 4 5 8 0 5 20 5:=D 5 0 poQ poT
lemma poV: Aug 2 4 4 1 8 0 2:=B 2 0 peI pP
lemma poW: Aug 4 4 6 1 1 8 8:=A 8 0 poV phr
lemma poX: Aug 1 4 4 0 0 0 4:=matrix_leaf (by decide)
lemma poY: Aug 4 4 4 0 0 6 10:=X 0 0 0 poX pmg
lemma poZ: Aug 4 4 6 0 0 9 10:=A 10 0 pcS poY
lemma ppa: Aug 4 6 8 1 1 18 8:=D 8 0 poW poZ
lemma ppb: Aug 2 5 8 0 20 0 5:=D 5 0 plu plu
lemma ppc: Aug 2 4 5 0 12 4 0:=C 0 0 pL plC
lemma ppd: Aug 4 5 8 1 19 1 8:=let a:=C 1 1 pF pC;let b:=D 3 0 a ppc;X 19 1 0 b ppb
lemma ppe: Aug 5 6 8 1 1 19 13:=E 19 1 ppb ppd
lemma ppf: Aug 8 9 11 2 36 5 37:=let a:=B 10 0 pdK phf;let b:=B 5 0 poU a;let c:=B 0 1 ppa ppe;B 37 2 b c
lemma ppg: Aug 4 5 5 3 6 0 8:=E 0 2 pdq pnn
lemma pph: Aug 5 5 5 0 5 9 11:=let a:=Y 4 0 0 pdH pcH;X 5 0 0 a pck
lemma ppi: Aug 5 5 9 3 5 19 6:=C 6 0 ppg pph
lemma ppj: Aug 4 5 6 1 10 5 7:=B 7 0 pfP pfi
lemma ppk: Aug 5 6 9 3 6 19 8:=C 8 2 ppj pnQ
lemma ppl: Aug 11 17 17 24 121 0 48:=let a:=D 7 0 pbU plp;let b:=E 4 1 poL a;let c:=C 6 0 paQ pef;let d:=D 10 0 poM c;let e:=E 5 1 d pkg;let f:=B 25 2 b e;let g:=B 32 3 pmf poP;let h:=D 23 6 f g;let i:=D 6 1 pbU plg;let j:=E 3 3 i ppi;let k:=C 7 1 pky pbd;let l:=D 7 2 por k;let m:=E 3 3 l ppk;let n:=B 27 6 j m;let o:=C 25 11 ppf n;E 0 13 h o
lemma ppm: Aug 3 5 5 1 3 3 8:=F 3 0 pbW pdf
lemma ppn: Aug 4 5 9 1 17 3 9:=G 9 1 pmF pfY
lemma ppo: Aug 4 4 6 0 1 8 10:=A 10 0 pcS pfu
lemma ppp: Aug 3 4 5 0 10 5 2:=B 2 0 pd pgL
lemma ppq: Aug 4 6 9 0 6 20 8:=let a:=B 10 0 ppp pmx;D 8 0 ppo a
lemma ppr: Aug 5 5 6 2 2 14 7:=B 7 1 pmA pmA
lemma pps: Aug 5 6 9 3 3 14 13:=C 13 2 pfS ppr
lemma ppt: Aug 6 9 9 3 34 3 21:=E 3 3 ppq pps
lemma ppu: Aug 9 10 17 10 60 65 0:=let a:=B 1 0 pcV plp;let b:=B 3 0 ppm poj;let c:=B 12 1 a b;let d:=B 33 2 pmf c;let e:=G 5 1 phr paT;let f:=F 2 1 e ppn;let g:=B 32 3 f ppt;B 0 5 d g
lemma ppv: Aug 3 5 5 1 3 4 7:=F 4 1 pch pdQ
lemma ppw: Aug 2 4 6 1 0 5 3:=D 3 0 pcz peP
lemma ppx: Aug 4 6 6 0 18 1 11:=X 18 0 0 pnZ pnV
lemma ppy: Aug 4 4 6 0 0 12 8:=B 8 0 pnv pnv
lemma ppz: Aug 9 11 17 11 66 64 0:=let a:=B 3 0 pbd pdv;let b:=B 3 0 ppv poj;let c:=B 13 1 a b;let d:=C 0 0 ppw ppx;let e:=B 0 1 pof pof;let f:=B 21 2 d e;let g:=B 28 3 c f;let h:=D 3 2 pcV pgt;let i:=E 2 3 h ppi;let j:=D 12 0 ppy pnL;let k:=E 3 0 j pmn;let l:=B 36 0 i k;B 0 6 g l
lemma ppA: Aug 4 4 7 1 1 15 5:=C 5 0 paS poY
lemma ppB: Aug 4 4 7 0 2 12 8:=A 8 0 pgJ pgC
lemma ppC: Aug 4 7 8 1 27 13 1:=B 1 0 ppA ppB
lemma ppD: Aug 2 4 8 0 14 1 4:=Z 4 0 0 paQ pdj
lemma ppE: Aug 2 8 8 0 32 1 7:=Y 1 0 0 ppD pmb
lemma ppF: Aug 4 8 8 0 32 1 15:=let a:=Y 0 0 0 plY plY;X 32 0 0 ppE a
lemma ppG: Aug 4 5 8 2 4 10 8:=D 8 1 paT paT
lemma ppH: Aug 4 5 7 1 4 15 5:=C 5 1 pgM pcV
lemma ppI: Aug 2 3 5 0 9 4 0:=C 0 0 pr pde
lemma ppJ: Aug 4 5 7 1 15 2 8:=let a:=D 4 0 ppI pnS;X 15 1 0 pnb a
lemma ppK: Aug 5 7 9 2 5 18 14:=C 14 1 ppJ pnd
lemma ppL: Aug 4 5 8 1 3 17 6:=D 6 0 plX pkh
lemma ppM: Aug 4 5 8 0 20 0 10:=D 10 0 pmF pmF
lemma ppN: Aug 5 5 8 1 5 19 8:=C 8 0 pmB pph
lemma ppO: Aug 9 15 17 13 117 49 0:=let a:=B 25 2 ppC pmM;let b:=D 3 1 pfn pfn;let c:=E 2 2 ppG b;let d:=B 28 4 ppF c;let e:=C 23 4 a d;let f:=D 14 1 ppA ppH;let g:=E 3 2 f ppK;let h:=D 6 0 phr phr;let i:=D 17 1 h ppL;let j:=C 19 1 ppM ppN;let k:=E 4 1 i j;let l:=B 26 2 g k;B 0 6 e l
lemma ppP: Aug 3 4 6 1 9 1 5:=D 5 0 pbg pmw
lemma ppQ: Aug 4 4 6 0 2 10 8:=B 8 0 pgJ pgJ
lemma ppR: Aug 4 6 7 1 3 13 9:=C 9 0 ppP ppQ
lemma ppS: Aug 6 7 8 2 26 18 2:=B 2 1 ppR ppR
lemma ppT: Aug 4 4 6 0 3 12 6:=C 6 0 paQ pgu
lemma ppU: Aug 4 6 8 0 3 14 12:=D 12 0 ppT ppy
lemma ppV: Aug 4 4 6 0 3 9 8:=B 8 0 pe pgJ
lemma ppW: Aug 4 6 8 2 4 16 6:=D 6 1 pke pke
lemma ppX: Aug 6 8 8 4 28 2 15:=let a:=D 9 1 poM poM;E 2 2 a ppW
lemma ppY: Aug 2 3 3 0 0 0 6:=F 0 0 pbk pu
lemma ppZ: Aug 3 3 4 0 3 9 0:=B 0 0 pkO ppY
lemma pqa: Aug 4 4 6 1 4 5 8:=A 8 0 pjV pN
lemma pqb: Aug 3 5 6 0 15 3 5:=C 5 0 pnM ppp
lemma pqc: Aug 4 5 6 2 13 0 7:=let a:=D 2 1 pcz pcz;E 0 0 a pmq
lemma pqd: Aug 5 6 7 2 3 12 13:=B 13 2 pqb pqc
lemma pqe: Aug 3 5 6 0 12 0 9:=D 9 0 plw plw
lemma pqf: Aug 2 4 5 0 9 3 2:=C 2 0 pF pdZ
lemma pqg: Aug 4 5 6 1 11 3 8:=C 8 1 pqf phw
lemma pqh: Aug 5 6 7 1 3 17 11:=B 11 1 pqe pqg
lemma pqi: Aug 4 5 6 1 12 1 9:=C 9 1 plu paP
lemma pqj: Aug 5 6 8 2 2 18 11:=B 11 1 pqi pqi
lemma pqk: Aug 12 15 17 17 113 66 0:=let a:=B 24 2 ppS ppS;let b:=D 9 0 ppV poZ;let c:=E 3 0 ppU b;let d:=B 28 4 c ppX;let e:=C 32 4 a d;let f:=D 9 0 ppZ ppZ;let g:=C 5 1 f pqa;let h:=B 2 2 g pqd;let i:=B 2 1 ppR pqh;let j:=B 27 2 h i;let k:=D 10 0 ppQ ppQ;let l:=B 4 0 k pkv;let m:=D 7 1 poW poW;let n:=B 0 2 m pqj;let o:=B 34 4 l n;let p:=B 34 4 j o;B 0 9 e p
lemma pql: Aug 4 4 6 0 1 14 6:=C 6 0 pcD phr
lemma pqm: Aug 5 5 6 0 2 16 10:=B 10 0 phc phc
lemma pqn: Aug 4 5 5 2 9 0 8:=E 0 2 phd pnE
lemma pqo: Aug 4 5 9 2 19 0 8:=G 8 2 pmF pqn
lemma pqp: Aug 2 5 5 5 0 0 0:=let a:=Z 0 1 1 pi pA;let b:=G 0 2 pA pbY;Y 0 2 3 a b
lemma pqq: Aug 3 3 5 0 4 6 3:=C 3 0 paj pdP
lemma pqr: Aug 5 5 5 5 0 6 6:=let a:=F 6 0 pdI pqq;X 0 5 0 pqp a
lemma pqs: Aug 9 9 17 9 56 64 0:=let a:=D 4 0 pcN pcN;let b:=C 2 0 pno pkj;let c:=D 10 0 a b;let d:=B 1 0 pql pql;let e:=B 2 0 ply pqm;let f:=B 28 0 d e;let g:=E 26 0 c f;let h:=Z 8 0 0 pgu plp;let i:=E 6 0 pfL pgM;let j:=G 10 0 poA i;let k:=Y 14 0 0 h j;let l:=A 4 5 pqn pqr;let m:=F 12 7 pqo l;let n:=X 0 0 9 k m;O 0 9 g n
lemma pqt: Aug 3 4 6 1 11 1 4:=A 4 0 pah pgJ
lemma pqu: Aug 2 3 4 2 0 2 1:=D 1 1 pA pA
lemma pqv: Aug 3 4 4 2 6 0 3:=E 0 2 pd pqu
lemma pqw: Aug 2 4 6 0 10 1 4:=D 4 0 pD paR
lemma pqx: Aug 4 6 6 0 3 10 12:=F 10 0 pqw ppQ
lemma pqy: Aug 3 3 9 0 1 8 6:=Z 6 0 0 pfQ pdf
lemma pqz: Aug 1 3 6 0 3 5 0:=matrix_leaf (by decide)
lemma pqA: Aug 2 3 6 0 3 6 2:=G 2 0 pc pd
lemma pqB: Aug 3 3 6 0 3 11 2:=X 3 0 0 pqz pqA
lemma pqC: Aug 3 6 6 0 4 5 11:=D 11 0 pkR pqB
lemma pqD: Aug 4 6 6 0 18 2 10:=E 2 0 pmq pmq
lemma pqE: Aug 9 9 17 6 59 72 0:=let a:=D 0 0 pnv pnv;let b:=D 11 1 a pmN;let c:=D 0 1 ppP pqt;let d:=B 6 2 pnv pqv;let e:=F 8 2 pos d;let f:=L 0 0 e pqx;let g:=B 17 3 c f;let h:=E 28 5 b g;let i:=G 11 0 pkR pqC;let j:=Y 8 0 0 pqy i;let k:=D 9 0 pnr pmu;let l:=B 18 0 pqD pmo;let m:=F 23 0 k l;let n:=X 6 0 0 j m;B 0 0 h n
lemma pqF: Aug 9 17 18 15 136 0 50:=B 50 6 pqs pqE
lemma pqG: Aug 4 5 6 0 14 2 9:=E 2 0 pks pmq
lemma pqH: Aug 5 5 6 3 1 11 8:=let a:=E 1 1 pdq pgw;B 8 2 pon a
lemma pqI: Aug 5 6 9 3 3 17 11:=C 11 3 pqG pqH
lemma pqJ: Aug 6 9 9 3 37 3 19:=E 3 3 ppq pqI
lemma pqK: Aug 4 5 6 1 4 5 11:=C 11 0 pas pej
lemma pqL: Aug 4 5 6 1 7 5 9:=B 9 0 pbh ppp
lemma pqM: Aug 4 6 9 2 11 17 4:=D 4 1 pqa pqL
lemma pqN: Aug 3 4 5 2 8 4 0:=B 0 2 pd pnD
lemma pqO: Aug 4 5 6 2 9 2 8:=B 8 2 ppp pqN
lemma pqP: Aug 3 3 5 3 2 4 0:=Z 0 0 3 (V (U pbl)) (U (V pes))
lemma pqQ: Aug 3 5 5 5 5 0 1:=E 0 3 pdM pqP
lemma pqR: Aug 3 3 5 0 3 7 3:=C 3 0 pad pdP
lemma pqS: Aug 3 5 5 0 10 3 6:=E 3 0 pcf pqR
lemma pqT: Aug 6 9 9 9 30 4 8:=let a:=L 5 0 pqQ pqS;let b:=C 4 5 pqO a;E 4 7 pqM b
lemma pqU: Aug 12 17 18 28 123 0 52:=let a:=B 32 3 poP poP;let b:=B 34 3 pqJ pqJ;let c:=B 0 6 a b;let d:=B 2 1 por por;let e:=B 1 1 pmy pmy;let f:=B 16 2 d e;let g:=B 3 1 pqK pnT;let h:=B 15 2 poN g;let i:=B 27 3 f h;let j:=C 16 0 pkS pms;let k:=E 3 0 pmj j;let l:=B 30 0 pqT k;let m:=B 0 9 i l;B 52 16 c m
lemma pqV: Aug 17 18 21 43 0 102 108:=B 108 28 pqF pqU
lemma pqW: Aug 4 4 4 2 1 5 5:=W 1 1 py py
lemma pqX: Aug 4 4 8 0 1 19 6:=D 6 0 phr poY
lemma pqY: Aug 4 4 4 0 0 8 8:=X 0 0 0 pkn pkn
lemma pqZ: Aug 4 4 8 0 1 15 8:=Z 8 0 0 pgC pqY
lemma pra: Aug 4 8 8 0 34 1 14:=E 1 0 pqX pqZ
lemma prb: Aug 4 6 8 1 1 14 11:=D 11 0 pgF ppy
lemma prc: Aug 3 3 8 0 1 15 3:=Z 3 0 0 pcA plD
lemma prd: Aug 3 4 6 0 12 9 0:=B 0 0 pfQ plD
lemma pre: Aug 3 6 8 0 22 1 9:=D 9 0 pnr prd
lemma prf: Aug 3 8 9 0 37 12 1:=C 1 0 prc pre
lemma prg: Aug 3 4 7 0 0 7 8:=G 8 0 plD pko
lemma prh: Aug 3 4 6 1 9 7 1:=B 1 0 pfO pgL
lemma pri: Aug 4 4 6 1 9 12 0:=B 0 0 pmS phr
lemma prj: Aug 4 6 7 2 19 1 8:=B 8 1 prh pri
lemma prk: Aug 4 4 6 0 12 12 0:=B 0 0 pmg pmg
lemma prl: Aug 4 6 7 0 21 0 12:=C 12 0 prd prk
lemma prm: Aug 6 7 8 2 1 20 19:=B 19 0 prj prl
lemma prn: Aug 7 8 9 3 34 25 0:=let a:=G 6 1 pcA pcW;let b:=D 6 0 a prg;B 0 2 b prm
lemma pro: Aug 3 4 8 0 20 3 3:=Z 3 0 0 pcr poS
lemma prp: Aug 5 5 5 0 1 10 14:=E 10 0 pny phc
lemma prq: Aug 5 5 8 1 2 14 13:=A 13 0 pnO prp
lemma prr: Aug 5 8 9 1 34 19 2:=let a:=E 20 0 plZ pro;B 2 1 a prq
lemma prs: Aug 4 6 8 1 4 16 8:=D 8 0 poW ppV
lemma prt: Aug 3 5 5 3 4 2 4:=F 2 2 peq pbr
lemma pru: Aug 3 4 5 0 12 6 0:=B 0 0 peP plD
lemma prv: Aug 4 5 6 0 12 0 12:=B 12 0 pru pru
lemma prw: Aug 11 16 17 19 118 56 0:=let a:=D 5 0 pcV pdv;let b:=E 3 1 ppG a;let c:=D 11 0 pgF ppT;let d:=E 3 1 c prs;let e:=B 25 2 b d;let f:=E 2 0 plU plU;let g:=B 28 4 f ppX;let h:=D 28 4 e g;let i:=D 5 1 pdl pbU;let j:=C 4 0 prt pov;let k:=B 2 3 i j;let l:=D 10 0 poM pot;let m:=B 11 0 pqg prv;let n:=B 2 1 l m;let o:=B 28 2 k n;let p:=B 28 8 ppf o;B 0 10 h p
lemma prx: Aug 17 33 42 135 0 160 146:=let a:=B 100 17 ppO pqk;let b:=C 72 43 a pqV;let c:=G 5 2 pgC pqW;let d:=E 2 2 pkc c;let e:=B 28 1 d plb;let f:=E 0 1 prb ppa;let g:=B 32 2 pra f;let h:=D 30 2 e g;let i:=B 34 3 prf prn;let j:=B 33 1 prr prr;let k:=B 35 2 i j;let l:=B 0 5 h k;let m:=B 108 19 l prw;let n:=C 88 33 m pmK;D 146 62 b n
lemma pry: Aug 2 4 5 0 11 2 2:=C 2 0 pF pdx
lemma prz: Aug 4 5 6 1 3 7 10:=C 10 1 pry pcE
lemma prA: Aug 5 6 9 2 3 23 9:=C 9 2 pku pnQ
lemma prB: Aug 4 5 6 1 9 1 11:=B 11 0 pat pru
lemma prC: Aug 5 6 9 1 3 26 9:=C 9 0 prB pog
lemma prD: Aug 4 5 6 2 4 6 8:=B 8 1 pbh pbh
lemma prE: Aug 12 17 18 22 129 0 63:=let a:=C 9 0 pqf pld;let b:=B 3 0 prz a;let c:=B 16 1 poN b;let d:=B 0 0 ppy ppy;let e:=B 23 1 d poc;let f:=B 32 1 c e;let g:=D 9 1 ppQ pmy;let h:=E 2 2 g prA;let i:=D 10 1 pgF pof;let j:=E 1 1 i prC;let k:=B 37 3 h j;let l:=B 0 6 f k;let m:=B 0 1 poW poW;let n:=B 3 1 prD pfj;let o:=B 13 3 m n;let p:=B 2 0 poM ppV;let q:=B 18 1 p pnJ;let r:=B 29 2 o q;let s:=D 8 1 por pmy;let t:=B 10 0 pqS pkj;let u:=C 12 0 pqi t;let v:=E 4 1 s u;let w:=B 31 3 v ppt;let x:=B 0 6 r w;B 63 13 l x
lemma prF: Aug 17 18 21 37 0 113 114:=B 114 22 pqF prE
lemma prG: Aug 17 69 83 583 0 0 0:=let a:=D 64 37 plT plT;let b:=D 84 33 pmK pmK;let c:=D 148 66 a b;let d:=B 110 24 poK ppl;let e:=B 50 10 ppu ppu;let f:=B 55 11 ppz ppz;let g:=B 108 22 e f;let h:=D 70 42 d g;let i:=D 147 77 poz h;let j:=D 0 148 c i;let k:=D 76 37 prF prF;let l:=D 59 43 pqV pqV;let m:=D 142 86 k l;let n:=D 0 160 prx m;D 0 295 j n
lemma prH: Aug 3 4 7 0 14 0 6:=G 6 0 pmw pnv
lemma prI: Aug 4 4 7 0 0 14 8:=A 8 0 pnv pqY
lemma prJ: Aug 4 7 7 0 0 14 14:=F 14 0 prH prI
lemma prK: Aug 7 7 8 0 28 28 0:=B 0 0 prJ prJ
lemma prL: Aug 4 4 8 0 2 14 8:=Z 8 0 0 pgC pgC
lemma prM: Aug 4 8 8 0 4 14 16:=Y 14 0 0 prL prL
lemma prN: Aug 2 7 7 1 0 6 6:=let a:=Z 3 0 0 pkO peP;Y 6 0 1 a pmT
lemma prO: Aug 3 7 7 0 21 3 9:=let a:=G 3 0 pbq pgL;let b:=G 6 0 pmw pei;F 3 0 a b
lemma prP: Aug 3 3 7 0 0 14 3:=G 3 0 pkP plD
lemma prQ: Aug 4 6 7 0 21 14 0:=B 0 0 pmh ppy
lemma prR: Aug 4 4 7 0 14 14 0:=B 0 0 pmg pqY
lemma prS: Aug 4 7 14 0 49 0 14:=let a:=D 14 0 prR prR;G 14 0 prQ a
lemma prT: Aug 4 8 8 0 2 15 16:=Y 15 0 0 pqZ pqZ
lemma prU: Aug 4 8 14 1 3 27 14:=D 14 0 prb prT
lemma prV: Aug 5 6 8 2 0 17 13:=B 13 2 pmG pqc
lemma prW: Aug 5 8 8 1 1 18 19:=B 19 0 ppd ppM
lemma prX: Aug 9 14 15 7 0 57 56:=let a:=Z 4 2 1 pmU prN;let b:=F 0 0 prP prH;let c:=Z 9 0 0 prO b;let d:=E 49 0 c prS;let e:=E 0 0 a d;let f:=D 16 1 prV prW;let g:=E 0 3 prU f;B 56 4 e g
lemma prY: Aug 3 3 7 0 1 13 3:=G 3 0 pkP pcA
lemma prZ: Aug 3 5 7 1 12 0 8:=D 8 1 plw pfz
lemma psa: Aug 4 4 7 0 1 13 8:=A 8 0 pnv pgC
lemma psb: Aug 4 7 8 0 26 16 1:=B 1 0 psa psa
lemma psc: Aug 4 7 8 0 2 16 13:=D 13 0 psa psa
lemma psd: Aug 7 8 8 0 32 2 26:=E 2 0 psc psc
lemma pse: Aug 3 5 7 0 20 2 5:=A 5 0 pnM pll
lemma psf: Aug 4 4 7 1 0 9 9:=A 9 0 plW poY
lemma psg: Aug 4 7 8 2 0 18 8:=D 8 1 psf psf
lemma psh: Aug 4 4 6 0 0 15 6:=C 6 0 pcD poY
lemma psi: Aug 4 6 8 0 0 12 15:=D 15 0 psh psh
lemma psj: Aug 5 5 6 0 0 12 15:=B 15 0 pml pml
lemma psk: Aug 5 6 10 0 0 30 12:=D 12 0 psj psj
lemma psl: Aug 5 6 10 0 2 30 11:=D 11 0 pmm pmm
lemma psm: Aug 9 15 15 6 2 58 61:=let a:=G 5 1 pmw paS;let b:=D 1 0 a pse;let c:=G 6 1 pmz pmA;let d:=D 1 2 pro c;let e:=D 8 2 b d;let f:=G 7 2 psf psg;let g:=D 12 0 psi psi;let h:=D 27 0 f g;let i:=Z 15 0 0 pmm psj;let j:=D 30 0 psk psl;let k:=D 23 0 i j;let l:=X 0 3 0 h k;C 61 3 e l
lemma psn: Aug 15 17 29 15 231 0 105:=let a:=D 28 0 prK prK;let b:=E 3 0 ppU ppU;let c:=X 4 0 0 prM prM;let d:=C 28 0 b c;let e:=C 56 0 a d;let f:=B 0 7 e prX;let g:=C 0 1 prY prZ;let h:=X 25 1 0 g psb;let i:=B 0 0 prI prI;let j:=B 27 0 ppC i;let k:=G 26 1 h j;let l:=X 2 0 0 prT prT;let m:=A 32 0 psd l;let n:=F 54 0 k m;let o:=B 0 6 n psm;B 105 8 f o
lemma pso: Aug 17 29 30 30 0 210 216:=B 216 15 psn psn
lemma psp: Aug 4 7 8 0 0 16 14:=D 14 0 prI prI
lemma psq: Aug 7 8 8 0 32 0 28:=E 0 0 psp psp
lemma psr: Aug 8 8 14 0 0 56 32:=B 32 0 psq psq
lemma pss: Aug 4 5 7 0 21 0 8:=B 8 0 pfR pkp
lemma pst: Aug 7 8 9 0 32 35 0:=let a:=B 21 0 pss pss;B 0 0 psp a
lemma psu: Aug 8 9 14 0 70 0 32:=B 32 0 pst pst
lemma psv: Aug 4 4 8 0 2 12 9:=Z 9 0 0 phr phr
lemma psw: Aug 8 8 15 4 4 49 28:=let a:=Z 8 0 0 pgu pgu;let b:=Y 12 0 0 psv a;let c:=Z 3 2 2 pqW (V pkI);let d:=Y 11 0 4 pqZ c;let e:=X 2 0 4 b d;A 28 4 psd e
lemma psx: Aug 4 5 7 1 18 1 7:=B 7 1 pfR paP
lemma psy: Aug 5 7 8 2 2 14 17:=B 17 1 psx psx
lemma psz: Aug 4 8 8 0 4 12 18:=Y 12 0 0 psv psv
lemma psA: Aug 4 5 8 1 17 1 9:=D 9 0 paP pmF
lemma psB: Aug 8 9 15 4 63 4 28:=let a:=D 12 0 ppB ppB;let b:=B 2 2 a psy;let c:=E 16 1 psA psA;let d:=O 2 2 psz c;B 28 2 b d
lemma psC: Aug 17 29 31 31 0 217 215:=let a:=D 56 0 psr psr;let b:=B 70 0 psu psu;let c:=B 0 0 a b;let d:=D 45 4 psw psw;let e:=B 59 4 psB psB;let f:=B 0 8 d e;let g:=B 112 16 c f;B 215 16 psn g
lemma psD: Aug 17 31 58 62 0 430 186:=D 186 31 psC psC
lemma psE: Aug 17 58 61 122 0 366 370:=let a:=D 180 30 pso pso;D 370 62 a psD
lemma psF: Aug 17 58 62 124 0 372 368:=D 368 62 psD psD
lemma psG: Aug 17 116 123 492 0 492 492:=let a:=D 244 122 psE psE;let b:=D 248 124 psF psF;D 492 248 a b
lemma psH: Aug 17 123 232 984 0 984 0:=D 0 492 psG psG
lemma psI: Aug 17 232 246 1968 0 0 0:=D 0 984 psH psH
lemma psJ: Aug 4 5 8 2 8 7 8:=D 8 1 paT pbB
lemma psK: Aug 3 3 5 3 0 6 0:=C 0 3 pbl pes
lemma psL: Aug 5 5 8 3 8 8 9:=let a:=E 0 3 pcf psK;S 9 0 a pcl
lemma psM: Aug 5 8 9 5 14 17 6:=C 6 3 paU psL
lemma psN: Aug 9 16 18 39 39 41 0:=let a:=D 5 2 paE psJ;let b:=E 10 5 a psM;let c:=L 21 9 pco b;D 0 19 pcp c
lemma psO: Aug 4 5 8 3 9 3 8:=D 8 1 phA pcX
lemma psP: Aug 2 4 5 3 2 1 1:=D 1 1 pcT pq
lemma psQ: Aug 4 5 5 4 8 1 3:=E 1 1 psP pfy
lemma psR: Aug 5 5 9 4 6 11 8:=S 8 0 psQ pkk
lemma psS: Aug 4 5 8 2 7 6 9:=D 9 1 pcX pcE
lemma psT: Aug 4 5 5 1 12 4 4:=E 4 1 pnA pfy
lemma psU: Aug 4 5 5 1 7 4 8:=E 4 1 pnA pfg
lemma psV: Aug 4 5 5 1 7 5 7:=E 5 1 pfL pbC
lemma psW: Aug 3 5 5 0 5 3 9:=F 3 0 pcf pin
lemma psX: Aug 5 5 5 0 5 6 14:=X 5 0 0 pcg psW
lemma psY: Aug 5 5 9 3 5 10 11:=let a:=D 1 2 pgD pqu;let b:=E 0 0 a pds;A 11 0 b psX
lemma psZ: Aug 9 9 9 9 11 15 30:=let a:=Z 6 0 2 pR pgk;let b:=G 7 1 pbd psU;let c:=Y 7 2 2 a b;let d:=G 6 1 pbU psV;let e:=F 8 3 d psY;X 11 4 5 c e
lemma pta: Aug 9 17 18 41 41 39 0:=let a:=D 4 2 pbO paU;let b:=C 5 4 psO pbE;let c:=E 7 7 a b;let d:=Z 9 0 1 pcQ pdX;let e:=G 9 1 phx pfY;let f:=Y 6 1 1 d e;let g:=G 6 2 phw pgS;let h:=F 8 4 g psR;let i:=X 10 2 7 f h;let j:=S 21 9 c i;let k:=B 11 1 psT pbw;let l:=B 5 2 psS k;let m:=E 7 4 pdm l;let n:=S 18 9 m psZ;T 0 21 j n
lemma ptb: Aug 18 18 33 160 0 0 0:=let a:=E 0 39 psN psN;let b:=E 0 41 pta pta;B 0 82 a b
lemma ptc: Aug 9 9 16 19 19 21 21:=let a:=D 5 2 paF psJ;let b:=D 8 1 paL paL;let c:=S 9 0 pcd pcl;let d:=C 7 3 b c;let e:=E 9 5 a d;L 21 9 pco e
lemma ptd: Aug 2 2 3 1 1 2 1:=A 1 1 pa paC
lemma pte: Aug 5 8 9 5 16 18 4:=B 4 3 psS pcm
lemma ptf: Aug 1 2 3 0 1 3 0:=matrix_leaf (by decide)
lemma ptg: Aug 2 3 3 0 5 1 2:=E 1 0 ptf pc
lemma pth: Aug 3 4 5 1 5 7 2:=let a:=E 1 1 pai ptd;let b:=B 4 0 a ptg;B 2 1 paJ b
lemma pti: Aug 9 10 16 21 21 19 24:=let a:=Z 1 1 0 paC pk;let b:=F 1 0 a pf;let c:=A 2 0 pa pel;let d:=D 2 0 ptd c;let e:=E 2 0 d paJ;let f:=B 4 1 b e;let g:=D 7 1 f paL;let h:=C 5 3 g psL;let i:=B 10 5 h pte;let j:=Z 2 0 0 pel pb;let k:=D 2 0 ptd paH;let l:=D 2 1 j k;let m:=E 4 1 l pth;let n:=B 10 1 m psT;let o:=C 6 3 paU n;let p:=B 9 5 o psM;B 24 10 i p
lemma ptj: Aug 4 4 5 2 5 7 2:=B 2 2 pg pgf
lemma ptk: Aug 4 5 8 3 8 7 6:=D 6 1 ptj pbd
lemma ptl: Aug 4 4 4 0 1 3 12:=B 12 0 pgX pgV
lemma ptm: Aug 4 4 5 0 2 3 12:=B 12 0 pgX pgY
lemma ptn: Aug 3 4 4 2 2 1 5:=B 5 2 pdx pnm
lemma pto: Aug 5 5 9 5 8 11 5:=H 5 5 peo pdS
lemma ptp: Aug 4 4 5 1 7 8 2:=L 2 0 py pbA
lemma ptq: Aug 9 9 18 22 18 19 21:=let a:=Z 12 0 0 ptl ptm;let b:=G 10 0 phx phf;let c:=Y 6 0 0 a b;let d:=B 0 2 pm ptn;let e:=G 7 0 d pnz;let f:=F 7 5 e pto;let g:=X 9 0 9 c f;let h:=B 7 1 pcU pw;let i:=Z 7 0 3 pfu h;let j:=G 6 2 ptp pgS;let k:=Y 4 3 3 i j;let l:=G 9 2 pax pek;let m:=S 8 0 psQ pcl;let n:=E 5 4 l m;let o:=X 6 6 7 k n;Z 21 9 13 g (U o)
lemma ptr: Aug 4 4 6 2 4 5 6:=O 6 2 pe pdk
lemma pts: Aug 4 4 6 1 6 6 6:=S 6 0 peg pU
lemma ptt: Aug 4 5 6 2 4 12 3:=B 3 1 pfg pfg
lemma ptu: Aug 2 3 4 3 0 1 0:=D 0 2 pA pbn
lemma ptv: Aug 5 5 9 3 7 8 11:=let a:=C 0 0 ptu pdr;let b:=E 2 3 pnA a;A 11 0 b psX
lemma ptw: Aug 3 4 5 2 5 5 1:=B 1 2 paJ peb
lemma ptx: Aug 3 5 5 0 10 4 5:=E 4 0 pcH pqq
lemma pty: Aug 5 5 5 0 6 9 10:=B 10 0 pdG ptx
lemma ptz: Aug 4 5 5 2 9 3 5:=E 3 1 pdY pfy
lemma ptA: Aug 5 5 9 2 7 15 9:=A 9 0 ptz poj
lemma ptB: Aug 5 9 10 5 17 15 12:=let a:=E 4 2 pgR ptw;let b:=C 6 0 a pty;D 12 2 b ptA
lemma ptC: Aug 2 5 5 1 15 1 1:=F 1 1 phG plr
lemma ptD: Aug 2 3 5 1 8 2 0:=A 0 0 pA pca
lemma ptE: Aug 2 5 5 1 15 0 2:=C 2 1 pfE ptD
lemma ptF: Aug 4 5 5 2 14 1 3:=X 14 1 1 ptC ptE
lemma ptG: Aug 5 5 5 0 4 5 16:=E 5 0 pdo pdg
lemma ptH: Aug 5 9 10 4 19 23 6:=let a:=A 9 0 pbD poj;let b:=A 14 0 ptF ptG;C 6 2 a b
lemma ptI: Aug 4 5 5 2 9 2 6:=E 2 2 pdB pgp
lemma ptJ: Aug 5 5 5 5 2 4 6:=X 2 2 3 per prt
lemma ptK: Aug 10 18 18 49 40 0 38:=let a:=E 6 2 ptk paU;let b:=B 8 5 a pcw;let c:=D 3 2 pR pX;let d:=D 4 1 ptr pts;let e:=D 10 3 c d;let f:=B 6 2 pgo pgo;let g:=B 3 1 ptt pfj;let h:=B 17 3 f g;let i:=E 9 7 e h;let j:=G 17 12 b i;let k:=B 4 3 ptv ptv;let l:=E 11 5 k ptB;let m:=A 4 5 ptI ptJ;let n:=D 5 7 pdT m;let o:=E 7 12 ptH n;let p:=O 21 16 l o;E 0 27 j p
lemma ptL: Aug 18 19 34 169 0 0 0:=let a:=B 0 19 ptc ptc;let b:=C 5 3 ptk psL;let c:=B 10 5 b pte;let d:=B 9 5 psM psM;let e:=B 23 10 c d;let f:=B 0 21 pti e;let g:=B 0 42 a f;let h:=Z 21 9 9 psZ psZ;let i:=E 0 22 h ptq;let j:=B 0 49 i ptK;C 0 89 g j
lemma ptM: Aug 5 5 7 3 2 10 10:=B 10 1 pbs poe
lemma ptN: Aug 3 4 6 1 3 4 6:=D 6 0 pba pcA
lemma ptO: Aug 4 4 6 1 3 6 8:=A 8 0 poV pN
lemma ptP: Aug 3 5 6 1 11 3 5:=T 5 0 phE plw
lemma ptQ: Aug 5 6 7 3 9 9 9:=let a:=B 4 1 pbC pbC;B 9 2 ptP a
lemma ptR: Aug 5 5 8 2 2 14 11:=B 11 1 poe poe
lemma ptS: Aug 4 4 6 1 5 7 6:=S 6 0 peg pef
lemma ptT: Aug 4 6 8 2 10 12 6:=D 6 1 ptS ptS
lemma ptU: Aug 5 6 8 2 10 18 6:=B 6 1 pqL pqL
lemma ptV: Aug 2 3 5 0 0 0 6:=G 6 0 peX ppY
lemma ptW: Aug 2 4 5 0 5 0 6:=D 6 0 pap pv
lemma ptX: Aug 5 5 7 2 3 19 5:=let a:=D 0 0 ptV ptW;let b:=D 5 2 pqR pnE;X 3 0 2 a b
lemma ptY: Aug 3 4 6 0 8 3 6:=D 6 0 pgL pmw
lemma ptZ: Aug 4 4 6 2 0 6 8:=B 8 1 plW plW
lemma pua: Aug 4 6 7 2 3 14 6:=C 6 2 ptY ptZ
lemma pub: Aug 3 3 5 2 4 5 0:=B 0 0 pbY pdP
lemma puc: Aug 3 5 6 2 7 3 5:=D 5 2 pqR pub
lemma pud: Aug 2 4 4 0 0 0 8:=Y 0 0 0 pK pK
lemma pue: Aug 4 4 5 0 6 14 0:=B 0 0 pud pmg
lemma puf: Aug 4 5 6 0 9 0 14:=C 14 0 pni pue
lemma pug: Aug 5 6 7 2 3 19 7:=B 7 0 puc puf
lemma puh: Aug 4 5 6 2 7 6 6:=B 6 1 pfP pfh
lemma pui: Aug 3 4 5 0 11 3 3:=B 3 0 pv pak
lemma puj: Aug 4 5 6 1 8 3 10:=B 10 0 pcB pui
lemma puk: Aug 5 6 8 3 9 16 6:=B 6 1 puh puj
lemma pul: Aug 6 8 9 5 28 12 7:=B 7 3 ptT puk
lemma pum: Aug 11 15 18 33 99 33 0:=let a:=C 5 1 pal plX;let b:=B 0 3 a ptM;let c:=B 2 1 ptN ptO;let d:=B 7 3 c ptQ;let e:=B 18 5 b d;let f:=B 1 2 ppL ptR;let g:=B 8 2 ptT ptU;let h:=B 27 4 f g;let i:=B 19 7 e h;let j:=B 2 2 ppH ptX;let k:=B 1 2 pua pug;let l:=B 30 4 j k;let m:=C 3 1 pbU pfn;let n:=B 6 1 psV psU;let o:=B 7 2 m n;let p:=B 24 5 o pul;let q:=B 14 9 l p;B 0 16 i q
lemma pun: Aug 3 4 6 1 5 4 5:=D 5 0 pbg pgL
lemma puo: Aug 3 5 6 1 6 6 5:=D 5 0 phE pqq
lemma pup: Aug 3 4 5 2 9 2 1:=B 1 1 pq pba
lemma puq: Aug 4 5 6 2 5 4 9:=B 9 2 pui pup
lemma pur: Aug 4 6 8 2 8 16 4:=D 4 1 pqa pqa
lemma pus: Aug 5 6 8 2 6 20 7:=B 7 1 puj puj
lemma put: Aug 8 9 12 9 27 9 27:=let a:=B 8 1 pqO ppj;let b:=B 5 3 pur a;let c:=D 8 1 por por;let d:=B 4 2 c pus;B 27 4 b d
lemma puu: Aug 9 12 15 18 18 48 18:=let a:=B 4 1 pun ptS;let b:=B 4 2 puo puq;let c:=B 8 3 a b;let d:=B 1 2 pua pqd;let e:=B 21 4 c d;B 18 9 e put
lemma puv: Aug 5 5 8 3 7 17 4:=C 4 0 prt pdh
lemma puw: Aug 4 5 6 2 8 4 7:=B 7 1 pbb pbb
lemma pux: Aug 4 5 6 0 10 4 10:=B 10 0 ppp ppp
lemma puy: Aug 5 5 8 2 8 16 6:=B 6 1 psU psU
lemma puz: Aug 4 5 5 1 7 1 11:=B 11 1 ppc pat
lemma puA: Aug 5 5 8 2 3 21 6:=B 6 1 phB puz
lemma puB: Aug 11 16 18 33 111 33 0:=let a:=D 4 1 pfW pam;let b:=B 4 3 a puv;let c:=D 3 2 ptr ptr;let d:=B 6 2 puw puw;let e:=B 4 4 c d;let f:=B 20 8 b e;let g:=B 4 1 poU pln;let h:=D 6 0 ptO pkr;let i:=B 9 0 prB pux;let j:=B 4 1 h i;let k:=B 38 2 g j;let l:=B 14 3 f k;let m:=B 6 2 pcv puy;let n:=B 9 1 ppj ppj;let o:=B 8 2 ptT n;let p:=B 22 4 m o;let q:=B 1 2 pmP puA;let r:=B 9 2 pku pqO;let s:=B 2 2 ppW r;let t:=B 31 4 q s;let u:=B 19 8 p t;B 0 16 l u
lemma puC: Aug 9 12 16 18 18 54 18:=B 18 9 put put
lemma puD: Aug 18 23 31 138 0 138 0:=let a:=B 0 18 puu puu;let b:=B 63 36 pum a;let c:=B 0 18 puC puC;let d:=B 75 36 puB c;B 0 69 b d
lemma puE: Aug 18 31 46 276 0 0 0:=D 0 138 puD puD
lemma puF: Aug 4 4 8 0 6 8 9:=Z 9 0 0 pN pN
lemma puG: Aug 4 8 8 0 12 8 18:=Y 8 0 0 puF puF
lemma puH: Aug 4 8 8 4 8 8 11:=let a:=Z 6 0 2 pgu pbJ;Y 8 2 2 a phv
lemma puI: Aug 4 4 8 0 5 11 8:=Z 8 0 0 pR pgu
lemma puJ: Aug 4 4 8 2 4 9 6:=Z 6 0 2 pgu pn
lemma puK: Aug 4 8 8 2 9 9 14:=Y 9 0 2 puI puJ
lemma puL: Aug 4 8 8 2 9 8 15:=let a:=Z 9 0 0 phr pN;Y 8 0 2 a pS
lemma puM: Aug 4 8 8 2 13 6 15:=Y 6 0 2 puF (U paF)
lemma puN: Aug 4 4 6 2 8 10 0:=B 0 1 paO paO
lemma puO: Aug 4 4 6 1 8 10 2:=L 2 0 py pR
lemma puP: Aug 8 8 10 7 21 33 4:=let a:=D 9 1 puN png;let b:=D 9 1 puO puO;let c:=E 13 2 a b;B 4 5 puL c
lemma puQ: Aug 4 5 8 4 13 0 6:=D 6 4 pmF phD
lemma puR: Aug 16 16 18 49 48 93 0:=let a:=X 8 0 4 puG puH;let b:=X 7 2 2 puK puL;let c:=Z 25 4 4 a b;let d:=X 7 2 2 puK puK;let e:=Z 3 2 2 pX pdi;let f:=Y 5 2 4 puJ e;let g:=X 7 2 6 puM f;let h:=Z 20 4 8 d g;let i:=Y 21 8 12 c h;let j:=D 26 7 puP puP;let k:=E 11 1 phy phy;let l:=E 11 4 pcY puQ;let m:=B 4 6 k l;let n:=Z 8 0 0 pR pR;let o:=Y 8 0 2 n pY;let p:=D 7 1 pgg peM;let q:=D 10 1 png png;let r:=E 11 2 p q;let s:=B 8 5 o r;let t:=D 22 7 m s;let u:=E 27 15 j t;B 0 29 i u
lemma puS: Aug 4 5 8 1 15 1 10:=A 10 0 pcB pnz
lemma puT: Aug 5 8 8 2 2 14 20:=E 14 1 puS puS
lemma puU: Aug 4 4 4 2 1 3 7:=B 7 1 pjV poV
lemma puV: Aug 4 4 8 2 4 7 7:=Z 7 0 2 phr (U puU)
lemma puW: Aug 4 4 8 2 4 11 5:=Z 5 0 2 poq pdi
lemma puX: Aug 4 5 8 1 14 5 8:=D 8 0 phw pcO
lemma puY: Aug 5 8 8 2 10 13 16:=E 13 1 puX puX
lemma puZ: Aug 5 8 8 2 10 10 19:=let a:=D 9 0 pcO pcO;E 10 2 a pdV
lemma pva: Aug 8 8 9 6 18 30 6:=B 6 2 puH puZ
lemma pvb: Aug 8 9 16 12 36 12 24:=D 24 6 pva pva
lemma pvc: Aug 16 16 18 48 49 95 0:=let a:=B 2 2 psz puT;let b:=Y 5 2 2 puV puV;let c:=E 6 3 psO psO;let d:=B 2 6 b c;let e:=D 28 10 a d;let f:=Y 9 2 2 puW puW;let g:=L 6 2 f puY;let h:=Y 6 2 2 pY (U pbI);let i:=E 8 1 pcP pcP;let j:=B 14 2 h i;let k:=D 19 6 g j;let l:=E 25 12 e k;let m:=E 24 12 pvb pvb;B 0 24 l m
lemma pvd: Aug 4 5 7 2 10 6 6:=C 6 1 pfP pbU
lemma pve: Aug 4 5 7 1 11 1 11:=C 11 1 pru pax
lemma pvf: Aug 5 7 8 3 7 17 9:=B 9 1 pvd pve
lemma pvg: Aug 3 4 4 3 3 1 2:=let a:=D 0 1 pp pp;E 1 1 a pC
lemma pvh: Aug 4 5 8 5 9 5 3:=let a:=O 3 3 paQ pvg;D 3 2 a pbT
lemma pvi: Aug 3 5 7 0 13 2 8:=A 8 0 pcZ phc
lemma pvj: Aug 5 5 7 0 1 13 15:=B 15 0 pml pfJ
lemma pvk: Aug 9 15 16 23 22 48 23:=let a:=D 11 1 pgK pgK;let b:=B 5 3 a pvf;let c:=E 3 2 pS pS;let d:=E 4 5 pvh pvh;let e:=B 6 10 c d;let f:=C 13 14 b e;let g:=A 6 2 pnv pkI;let h:=D 11 2 psa g;let i:=C 13 0 pvi pvj;let j:=B 1 0 h i;let k:=B 10 2 puG puZ;let l:=C 35 2 j k;B 23 4 f l
lemma pvl: Aug 4 4 7 1 2 7 9:=A 9 0 pw pfu
lemma pvm: Aug 4 5 7 0 9 4 12:=C 12 0 pru pej
lemma pvn: Aug 5 7 8 4 7 19 5:=let a:=C 7 2 pup phA;B 5 4 pvm a
lemma pvo: Aug 4 5 8 2 14 2 8:=D 8 1 paP paP
lemma pvp: Aug 8 8 9 5 20 32 5:=let a:=Y 9 0 0 pjW pjW;let b:=D 6 1 ptj phw;let c:=E 11 2 b pvo;B 5 5 a c
lemma pvq: Aug 9 15 16 22 23 50 23:=let a:=A 5 0 pE pbG;let b:=C 6 1 a pvl;let c:=C 8 0 pbb pcO;let d:=B 8 1 pcG c;let e:=B 8 3 b d;let f:=D 8 1 pbB paP;let g:=E 12 1 f puX;let h:=B 6 3 puK g;let i:=C 25 5 e h;let j:=A 6 2 pgJ pbJ;let k:=D 8 1 j pfl;let l:=B 4 4 k pvn;let m:=C 25 5 l pvp;B 23 12 i m
lemma pvr: Aug 4 5 7 1 7 7 9:=C 9 1 ppp paT
lemma pvs: Aug 5 7 8 3 12 18 5:=B 5 1 pcF pvr
lemma pvt: Aug 4 4 7 1 4 5 9:=S 9 0 pw pcQ
lemma pvu: Aug 9 15 16 17 29 59 23:=let a:=A 9 0 pw pcQ;let b:=C 5 1 pfl a;let c:=B 10 3 b pvs;let d:=C 27 5 c pvp;let e:=A 8 0 pcr pR;let f:=T 5 0 pvt e;let g:=B 7 2 pvm pbe;let h:=B 10 2 f g;let i:=Z 10 0 0 pcQ pfu;let j:=Y 9 0 0 i pjW;let k:=E 12 2 pvo pvo;let l:=B 4 4 j k;let m:=C 32 4 h l;B 23 7 d m
lemma pvv: Aug 3 4 5 1 10 4 1:=let a:=B 2 0 pcJ pbl;B 1 1 pd a
lemma pvw: Aug 4 4 5 0 7 8 4:=B 4 0 pJ pcN
lemma pvx: Aug 4 4 7 1 1 8 9:=A 9 0 plW pfu
lemma pvy: Aug 5 7 8 2 5 13 16:=let a:=C 3 1 pnN pbb;C 16 0 a phg
lemma pvz: Aug 9 15 16 29 17 37 22:=let a:=O 2 2 pei pdi;let b:=A 6 2 pnv pbJ;let c:=D 8 2 a b;let d:=C 8 2 pvv phA;let e:=B 5 2 d pcs;let f:=B 4 5 c e;let g:=Y 11 0 0 puI puI;let h:=C 7 0 paP pvw;let i:=E 12 1 puQ h;let j:=O 5 5 g i;let k:=C 19 5 f j;let l:=A 8 0 pe pR;let m:=D 8 0 pvx l;let n:=B 4 2 m pvy;let o:=A 7 3 pcB ppg;let p:=C 2 2 pbj pgk;let q:=E 7 4 o p;let r:=B 4 8 paW q;let s:=C 18 12 n r;B 22 15 k s
lemma pvA: Aug 18 32 47 285 0 0 0:=let a:=B 0 48 puR pvc;let b:=B 0 22 pvk pvq;let c:=C 50 48 b pvc;let d:=B 0 29 pvu pvz;let e:=C 47 49 d puR;let f:=B 0 95 c e;C 0 188 a f
lemma pvB: Aug 4 5 7 2 15 2 6:=B 6 1 pfP paP
lemma pvC: Aug 4 4 8 0 2 10 10:=Z 10 0 0 pfu pfu
lemma pvD: Aug 3 4 6 0 0 12 4:=D 4 0 pfQ pfQ
lemma pvE: Aug 3 6 9 0 2 8 12:=D 12 0 pvD ply
lemma pvF: Aug 6 6 9 0 2 25 18:=B 18 0 ppx pob
lemma pvG: Aug 6 9 9 0 33 2 30:=E 2 0 pvE pvF
lemma pvH: Aug 3 9 9 0 3 8 18:=Y 8 0 0 pqy pvE
lemma pvI: Aug 6 9 9 0 3 25 27:=let a:=D 9 0 prd pmu;F 25 0 a pvF
lemma pvJ: Aug 2 5 8 0 19 2 4:=D 4 0 ppc pnS
lemma pvK: Aug 3 5 5 1 8 2 6:=E 2 1 pcf phE
lemma pvL: Aug 5 5 6 2 3 13 7:=B 7 1 pvK pmA
lemma pvM: Aug 5 6 9 2 3 17 13:=C 13 2 pmG pvL
lemma pvN: Aug 4 5 9 0 20 2 10:=G 10 0 pmF phf
lemma pvO: Aug 4 9 9 0 36 2 18:=let a:=Z 8 0 0 pgC pld;F 2 0 a pvN
lemma pvP: Aug 5 6 9 0 27 3 13:=A 13 0 pmu pmo
lemma pvQ: Aug 5 9 9 0 36 3 22:=F 3 0 plB pvP
lemma pvR: Aug 15 17 18 17 119 117 0:=let a:=C 2 2 pdy pbN;let b:=D 13 1 a ppA;let c:=B 13 2 pvB pvB;let d:=B 1 4 b c;let e:=Y 10 0 0 pvC pvC;let f:=B 2 2 e puT;let g:=B 17 2 d f;let h:=X 3 0 0 pvH pvI;let i:=C 33 0 pvG h;let j:=C 66 0 g i;let k:=F 17 2 pvJ prV;let l:=B 2 2 psz k;let m:=C 32 2 prn l;let n:=D 7 1 ppo prz;let o:=E 2 2 n pvM;let p:=E 36 0 pvO pvQ;let q:=A 37 0 o p;let r:=C 51 3 m q;B 0 8 j r
lemma pvS: Aug 4 4 8 0 0 12 10:=Z 10 0 0 poY poY
lemma pvT: Aug 4 8 8 0 2 12 19:=Y 12 0 0 pvS psv
lemma pvU: Aug 8 8 9 1 30 38 1:=B 1 1 pvT prW
lemma pvV: Aug 4 5 8 0 17 4 9:=A 9 0 pqf pqG
lemma pvW: Aug 5 5 8 0 4 20 10:=B 10 0 phf phf
lemma pvX: Aug 5 8 9 0 4 20 20:=C 20 0 ppM pvW
lemma pvY: Aug 3 6 8 0 2 15 6:=let a:=D 8 0 plD plD;D 6 0 a pkt
lemma pvZ: Aug 3 8 9 0 3 9 15:=D 15 0 prc pvY
lemma pwa: Aug 6 6 8 0 2 22 18:=B 18 0 ppx ppx
lemma pwb: Aug 4 4 8 0 4 14 7:=Z 7 0 0 poq poq
lemma pwc: Aug 2 9 9 2 36 0 6:=let a:=Z 3 0 1 pdj pgR;let b:=G 3 1 ppc pls;Y 0 1 1 a b
lemma pwd: Aug 4 4 5 2 0 7 6:=B 6 2 pdj pqv
lemma pwe: Aug 4 5 10 0 25 0 10:=G 10 0 pmF pmG
lemma pwf: Aug 2 5 10 0 25 0 5:=G 5 0 plu plv
lemma pwg: Aug 3 5 10 0 25 3 6:=Z 6 0 0 pqS pml
lemma pwh: Aug 5 9 10 0 3 25 21:=let a:=E 25 0 pwf pwg;F 25 0 pwe a
lemma pwi: Aug 5 9 14 2 3 33 19:=A 19 0 pqo pwh
lemma pwj: Aug 16 17 18 17 119 127 0:=let a:=Z 5 0 2 poq pqW;let b:=Y 10 2 2 pkJ a;let c:=E 13 4 pvV puQ;let d:=B 0 4 b c;let e:=B 22 8 pvU d;let f:=D 7 0 pgC pgC;let g:=D 16 0 f plU;let h:=E 4 0 g pvX;let i:=C 22 0 pre pwa;let j:=E 3 0 pvZ i;let k:=B 36 0 h j;let l:=C 64 0 e k;let m:=Y 14 0 0 pwb pwb;let n:=E 17 0 pvV pvV;let o:=B 8 0 m n;let p:=B 30 0 pvU o;let q:=D 11 1 ppy pof;let r:=Z 8 0 0 pqY pqY;let s:=D 7 2 pld pwd;let t:=D 14 2 r s;let u:=D 14 2 q t;let v:=X 0 3 2 u pwi;let w:=A 31 5 pwc v;let x:=C 63 7 p w;B 0 8 l x
lemma pwk: Aug 17 18 31 34 244 0 102:=B 102 17 pvR pwj
lemma pwl: Aug 18 31 34 68 0 204 210:=B 210 34 pwk pwk
lemma pwm: Aug 3 3 6 0 0 6 6:=Z 6 0 0 pkP pkP
lemma pwn: Aug 3 6 7 0 2 13 6:=D 6 0 pwm pkt
lemma pwo: Aug 3 3 6 0 8 8 1:=O 1 0 pbq pbq
lemma pwp: Aug 3 4 6 1 11 7 0:=C 0 0 pcz pgJ
lemma pwq: Aug 3 6 7 1 19 1 7:=D 7 1 pwo pwp
lemma pwr: Aug 3 3 6 0 0 12 3:=D 3 0 pkP pkP
lemma pws: Aug 3 6 6 0 18 0 9:=E 0 0 pwm pwr
lemma pwt: Aug 6 6 7 0 1 20 18:=B 18 0 pws ppx
lemma pwu: Aug 5 5 8 2 4 20 6:=B 6 1 phB phB
lemma pwv: Aug 2 5 7 0 21 0 4:=D 4 0 ppI ppc
lemma pww: Aug 2 8 9 1 31 7 1:=let a:=Z 3 0 0 pQ pQ;let b:=D 4 0 pau plu;D 1 1 a b
lemma pwx: Aug 2 9 15 1 66 1 7:=let a:=D 0 0 plK pwv;D 7 1 a pww
lemma pwy: Aug 4 6 7 1 1 12 11:=C 11 1 pmD pgF
lemma pwz: Aug 4 7 10 1 2 19 12:=D 12 1 psa pwy
lemma pwA: Aug 5 7 10 0 3 25 16:=E 25 0 pwg pwe
lemma pwB: Aug 7 9 10 1 44 2 28:=E 2 0 pwz pwA
lemma pwC: Aug 9 15 18 9 9 63 58:=let a:=D 13 0 prY pwn;let b:=C 19 0 pwq pwt;let c:=E 2 1 a b;let d:=D 10 2 psv ppG;let e:=C 19 2 pkq pwu;let f:=E 3 3 d e;let g:=B 29 5 c f;let h:=A 27 1 pmv pwB;let i:=E 64 2 pwx h;D 58 3 g i
lemma pwD: Aug 4 5 8 1 23 1 6:=A 6 0 pfz pfJ
lemma pwE: Aug 8 9 9 4 33 0 32:=let a:=D 9 1 pcE pcE;let b:=D 10 2 pvS a;let c:=C 8 0 pmB plm;let d:=C 22 1 pwD c;E 0 2 b d
lemma pwF: Aug 9 9 16 8 0 64 29:=B 29 4 pwE pwE
lemma pwG: Aug 4 4 9 0 1 17 8:=Z 8 0 0 pqY pld
lemma pwH: Aug 4 7 9 0 4 17 13:=F 17 0 pkD pwG
lemma pwI: Aug 5 5 7 0 2 19 10:=B 10 0 phc pnz
lemma pwJ: Aug 5 7 9 1 3 17 18:=C 18 0 psx pwI
lemma pwK: Aug 4 5 6 0 12 12 2:=B 2 0 phe phe
lemma pwL: Aug 3 5 6 0 14 6 3:=B 3 0 pqR pqR
lemma pwM: Aug 9 16 18 9 9 63 63:=let a:=E 3 1 pwH pwJ;let b:=G 7 0 pcA pkt;let c:=Y 9 0 0 b plB;let d:=D 12 0 prk pwK;let e:=A 14 0 pwL pob;let f:=E 24 0 d e;let g:=X 6 0 0 c (V f);let h:=C 34 0 a g;D 63 1 pwF h
lemma pwN: Aug 18 31 35 70 0 210 208:=let a:=E 0 9 pwC pwC;let b:=E 0 9 pwM pwM;let c:=B 108 18 a b;C 208 36 pwk c
lemma pwO: Aug 18 35 62 140 0 416 140:=D 140 70 pwN pwN
lemma pwP: Aug 18 62 69 276 0 276 280:=let a:=D 136 68 pwl pwl;D 280 140 a pwO
lemma pwQ: Aug 18 62 70 280 0 280 276:=D 276 140 pwO pwO
lemma pwR: Aug 18 124 139 1112 0 0 0:=let a:=D 0 276 pwP pwP;let b:=D 0 280 pwQ pwQ;D 0 560 a b
lemma pwS: M 1 4 4 0 4 0 0 1 0 0 0:=P (by decide)
lemma pwT: M 2 1 2 0 0 2 0 1 1 0 0:=Q (by decide)
lemma pwU: M 2 1 2 0 0 2 0 1 1 1 0:=Q (by decide)
lemma pwV: M 2 2 1 0 0 0 2 1 3 0 0:=R (by decide)
lemma pwW: M 2 2 1 0 0 0 2 1 3 0 1:=R (by decide)
lemma pwX: M 2 2 2 0 0 0 2 1 3 0 0:=K 2 0 0 pwV pwW
lemma pwY: M 1 4 4 0 8 0 0 1 0 0 4:=P (by decide)
lemma pwZ: M 1 2 4 0 4 0 0 1 0 4 0:=P (by decide)
lemma pxa: M 2 1 2 0 0 0 1 1 0 6 0:=Q (by decide)
lemma pxb: M 1 2 2 0 0 0 0 1 0 7 0:=P (by decide)
lemma pxc: Aug 1 4 5 0 10 0 2:=matrix_leaf (by decide)
lemma pxd: M 5 9 8 4 25 5 9 1 0 0 0:=let a:=J 2 0 0 pwT pwU;let b:=K 0 0 0 a (N 1 1 0 2 (V (U pk)));let c:=J 4 0 0 b (N 1 1 2 0 pF);let d:=K 1 0 1 pwX (N 1 3 0 2 pi);let e:=J 0 1 1 d (N 1 3 2 0 (U pl));let f:=I 2 0 2 c e;let g:=I 2 0 2 pwS f;let h:=I 8 0 0 pwY (N 1 1 0 4 (U (V pR)));let i:=K 3 2 0 g h;let j:=I 4 0 0 pwZ (N 1 1 4 0 pit);let k:=I 0 0 0 pxb (N 1 1 7 0 pj);let l:=J 0 0 0 pxa k;let m:=K 3 0 0 l (N 1 0 6 2 (V pB));let n:=J 0 0 0 j m;let o:=I 6 0 1 n (N 1 2 4 0 (V pal));let p:=K 6 1 1 o (N 1 0 4 4 (U (V (U pfY))));J 5 2 2 i p
lemma pxe: M 3 2 1 0 0 0 3 1 5 0 0:=R (by decide)
lemma pxf: M 3 2 1 0 0 0 3 1 5 0 1:=R (by decide)
lemma pxg: M 3 2 1 0 0 0 3 1 8 0 0:=R (by decide)
lemma pxh: M 3 2 1 0 0 0 3 1 8 0 1:=R (by decide)
lemma pxi: Aug 1 3 5 0 6 3 0:=matrix_leaf (by decide)
lemma pxj: Aug 3 5 6 1 16 0 5:=A 5 1 pxi pnP
lemma pxk: Aug 1 2 5 0 5 0 1:=matrix_leaf (by decide)
lemma pxl: Aug 5 5 6 0 1 17 10:=C 10 0 phb prp
lemma pxm: Aug 5 6 8 1 1 15 16:=C 16 0 pxj pxl
lemma pxn: M 2 2 1 0 0 1 0 1 0 0 8:=R (by decide)
lemma pxo: M 1 2 2 0 0 0 0 1 0 0 9:=P (by decide)
lemma pxp: M 1 2 2 0 0 0 0 1 0 0 11:=P (by decide)
lemma pxq: M 1 4 4 0 8 0 0 1 0 0 13:=P (by decide)
lemma pxr: Aug 1 2 5 0 4 3 0:=matrix_leaf (by decide)
lemma pxs: Aug 1 2 5 1 4 0 0:=matrix_leaf (by decide)
lemma pxt: Aug 1 4 5 0 8 3 0:=matrix_leaf (by decide)
lemma pxu: Aug 5 5 7 1 4 14 10:=A 10 0 pon poj
lemma pxv: Aug 1 6 9 0 24 5 0:=matrix_leaf (by decide)
lemma pxw: Aug 1 6 8 0 8 0 5:=matrix_leaf (by decide)
lemma pxx: Aug 2 2 6 0 3 6 1:=G 1 0 pb pF
lemma pxy: Aug 2 2 6 0 4 5 1:=G 1 0 pb pI
lemma pxz: Aug 2 4 6 1 8 4 1:=A 1 1 pdw pau
lemma pxA: Aug 2 6 6 1 12 2 4:=D 4 1 pxy pxz
lemma pxB: Aug 1 2 6 0 6 0 1:=matrix_leaf (by decide)
lemma pxC: Aug 2 5 6 2 3 4 2:=D 2 1 pep pdq
lemma pxD: Aug 2 6 6 2 3 3 4:=C 4 2 pxB pxC
lemma pxE: Aug 1 5 6 0 10 4 0:=matrix_leaf (by decide)
lemma pxF: Aug 1 5 5 0 5 0 4:=matrix_leaf (by decide)
lemma pxG: Aug 5 5 5 0 5 10 10:=let a:=B 7 0 pnS pfA;B 10 0 phb a
lemma pxH: Aug 5 5 6 0 10 14 5:=B 5 0 pxF pxG
lemma pxI: M 11 9 9 7 27 8 35 1 0 0 8:=let a:=I 0 0 0 pxo (N 1 1 0 9 (V pj));let b:=K 0 0 0 pxn a;let c:=J 3 0 0 b (N 1 0 2 8 pB);let d:=I 2 0 1 c (N 1 2 0 8 (V pba));let e:=I 0 0 0 pxp (N 1 1 0 11 pj);let f:=J 0 0 0 e (N 1 0 2 11 (U (V pt)));let g:=I 3 0 1 f (N 1 2 0 11 (V (U pah)));let h:=I 8 0 0 pxq (N 1 1 0 13 (U (V pgC)));let i:=K 6 1 0 g h;let j:=K 5 1 1 d i;let k:=A 9 1 pls pxu;let l:=J 3 2 2 j (N 1 0 4 8 (U k));let m:=C 2 1 pxx pxA;let n:=B 10 0 pxE pxH;let o:=B 18 0 pnW n;let p:=L 3 0 pxD o;let q:=B 16 2 m p;let r:=C 5 3 pxw q;let s:=C 21 3 pxv r;I 27 4 3 l (N 1 5 0 8 s)
lemma pxJ: M 1 2 2 0 0 0 0 1 0 9 0:=P (by decide)
lemma pxK: M 1 2 4 0 4 0 0 1 0 11 0:=P (by decide)
lemma pxL: M 1 5 4 0 10 0 0 1 0 13 0:=P (by decide)
lemma pxM: Aug 2 5 6 0 3 6 4:=D 4 0 pdH phd
lemma pxN: Aug 2 6 6 0 3 5 6:=C 6 0 pxB pxM
lemma pxO: Aug 1 2 6 0 2 5 0:=matrix_leaf (by decide)
lemma pxP: Aug 2 2 6 0 5 7 0:=A 0 0 pj plt
lemma pxQ: Aug 2 6 6 1 15 1 4:=C 4 1 pxP pxz
lemma pxR: Aug 2 6 7 1 20 4 1:=C 1 1 pxO pxQ
lemma pxS: Aug 1 4 6 0 12 0 2:=matrix_leaf (by decide)
lemma pxT: Aug 6 6 7 1 18 20 1:=B 1 1 pmr pou
lemma pxU: M 11 9 8 6 26 4 37 1 0 9 0:=let a:=I 0 0 0 pxJ (N 1 1 9 0 pj);let b:=K 2 0 0 a (N 1 0 9 2 (U pk));let c:=I 4 0 0 pxK (N 1 1 11 0 pit);let d:=J 0 0 0 b c;let e:=I 5 0 1 d (N 1 2 9 0 paS);let f:=K 7 1 1 e (N 1 0 9 4 (U (V pbd)));let g:=I 9 0 1 pxL (N 1 1 13 0 (V (U paP)));let h:=K 6 1 1 g (N 1 0 13 4 (U (V (U pfY))));let i:=J 2 2 2 f h;let j:=D 5 0 pnX pxN;let k:=C 19 1 pxR pxT;let l:=C 2 2 j k;I 26 4 2 i (N 1 5 9 0 (V l))
lemma pxV: Aug 1 3 9 0 9 6 0:=matrix_leaf (by decide)
lemma pxW: Aug 1 3 8 0 8 0 2:=matrix_leaf (by decide)
lemma pxX: Aug 2 3 6 1 3 5 1:=G 1 1 pc pq
lemma pxY: Aug 1 3 6 0 6 4 0:=matrix_leaf (by decide)
lemma pxZ: Aug 1 2 8 0 4 6 0:=matrix_leaf (by decide)
lemma pya: Aug 2 2 8 0 5 7 1:=G 1 0 pb pxy
lemma pyb: Aug 1 2 6 0 4 4 0:=matrix_leaf (by decide)
lemma pyc: Aug 2 5 6 0 11 4 3:=C 3 0 pfE pdB
lemma pyd: Aug 2 2 7 0 1 6 2:=A 2 0 pa pnX
lemma pye: Aug 2 6 7 0 3 6 6:=A 6 0 pxB pxN
lemma pyf: Aug 2 7 8 0 4 8 6:=D 6 0 pyd pye
lemma pyg: Aug 1 3 6 0 9 3 0:=matrix_leaf (by decide)
lemma pyh: Aug 3 6 6 0 0 9 9:=C 9 0 phW pmh
lemma pyi: Aug 1 4 7 0 14 0 2:=matrix_leaf (by decide)
lemma pyj: Aug 9 9 11 7 9 36 27:=let a:=C 1 2 pbW pup;let b:=C 3 3 pxY a;let c:=C 0 3 pxX b;let d:=C 2 4 pjc c;let e:=A 2 6 pxW d;let f:=C 3 6 pxV e;let g:=C 4 0 pyb pyc;let h:=C 3 0 pxx g;let i:=C 5 0 pya h;let j:=C 4 0 pxZ i;let k:=A 9 0 pyg pyh;let l:=C 9 0 plN k;let m:=C 13 1 pyi ppR;let n:=A 13 1 pyi m;let o:=X 3 0 1 l n;let p:=B 3 1 pyf o;let q:=B 33 1 j p;B 27 1 f q
lemma pyk: M 11 18 17 26 103 0 59 1 0 0 0:=let a:=K 3 0 0 pxe pxf;let b:=K 3 0 0 a (N 1 5 0 2 (U (V pr)));let c:=J 0 0 0 b (N 1 5 2 0 (U peP));let d:=K 3 0 0 pxg pxh;let e:=K 3 0 0 d (N 1 8 0 2 (U (V pr)));let f:=J 0 0 0 e (N 1 8 2 0 (U peP));let g:=I 6 0 0 c f;let h:=K 11 0 1 g (N 1 5 0 4 (U (V pgF)));let i:=J 0 1 1 h (N 1 5 4 0 (U pxm));let j:=I 23 4 2 pxd i;let k:=K 29 6 7 j pxI;let l:=K 30 6 7 pxU (N 1 0 9 8 (U (V pyj)));J 0 13 13 k l
lemma pyl: M 2 2 1 0 0 0 2 1 13 0 0:=R (by decide)
lemma pym: M 2 2 1 0 0 0 2 1 13 0 1:=R (by decide)
lemma pyn: M 2 2 2 0 0 0 2 1 13 0 0:=K 2 0 0 pyl pym
lemma pyo: M 3 2 1 0 0 0 3 1 15 0 0:=R (by decide)
lemma pyp: M 3 2 1 0 0 0 3 1 15 0 1:=R (by decide)
lemma pyq: M 2 2 1 0 0 0 2 1 18 0 0:=R (by decide)
lemma pyr: M 2 2 1 0 0 0 2 1 18 0 1:=R (by decide)
lemma pys: M 3 2 1 0 0 0 3 1 20 0 0:=R (by decide)
lemma pyt: M 3 2 1 0 0 0 3 1 20 0 1:=R (by decide)
lemma pyu: M 8 4 8 0 14 2 15 1 15 0 0:=let a:=K 3 0 0 pyo pyp;let b:=K 3 0 0 a (N 1 15 0 2 (U (V pr)));let c:=J 0 0 0 b (N 1 15 2 0 (U peP));let d:=K 6 0 0 c (N 1 15 0 4 pnv);let e:=K 2 0 0 pyq pyr;let f:=K 2 0 0 e (N 1 18 0 2 pk);let g:=J 2 0 0 f (N 1 18 2 0 (U pF));let h:=K 3 0 0 g (N 1 18 0 4 pcS);let i:=K 3 0 0 pys pyt;let j:=K 3 0 0 i (N 1 20 0 2 (U (V pr)));let k:=J 0 0 0 j (N 1 20 2 0 (U peP));let l:=K 6 0 0 k (N 1 20 0 4 pnv);let m:=I 14 0 0 h l;I 14 0 0 d m
lemma pyv: Aug 2 2 7 0 7 7 0:=H 0 0 pj pxP
lemma pyw: Aug 2 2 8 0 7 9 0:=A 0 0 pj pyv
lemma pyx: Aug 2 2 9 0 7 11 0:=A 0 0 pj pyw
lemma pyy: Aug 2 2 6 0 3 9 0:=A 0 0 pj pfE
lemma pyz: Aug 2 2 7 0 3 11 0:=A 0 0 pj pyy
lemma pyA: Aug 1 2 7 1 6 0 0:=matrix_leaf (by decide)
lemma pyB: Aug 2 2 6 0 2 4 2:=A 2 0 pa pce
lemma pyC: Aug 2 5 6 1 10 1 4:=A 4 1 pxk pon
lemma pyD: Aug 2 6 7 1 14 6 1:=C 1 1 pyB pyC
lemma pyE: Aug 2 7 7 2 14 1 5:=C 5 1 pyA pyD
lemma pyF: Aug 2 2 9 0 9 9 0:=H 0 0 pj pyw
lemma pyG: Aug 1 2 8 0 0 8 0:=matrix_leaf (by decide)
lemma pyH: Aug 1 2 6 0 0 6 0:=matrix_leaf (by decide)
lemma pyI: Aug 2 4 6 0 6 9 0:=A 0 0 pcC paw
lemma pyJ: Aug 2 6 6 0 9 0 9:=D 9 0 pyy pyI
lemma pyK: Aug 2 6 8 0 21 9 0:=let a:=C 0 0 pyH pyJ;A 0 0 pyH a
lemma pyL: Aug 2 8 8 0 28 0 9:=D 9 0 pyw pyK
lemma pyM: Aug 2 8 9 0 36 9 0:=C 0 0 pyG pyL
lemma pyN: Aug 2 9 10 0 45 0 9:=D 9 0 pyF pyM
lemma pyO: Aug 3 5 6 0 13 3 6:=A 6 0 pxi pqS
lemma pyP: Aug 1 2 9 0 6 6 0:=matrix_leaf (by decide)
lemma pyQ: Aug 1 2 8 0 2 7 0:=matrix_leaf (by decide)
lemma pyR: Aug 1 2 8 0 6 5 0:=matrix_leaf (by decide)
lemma pyS: Aug 1 2 7 0 2 6 0:=matrix_leaf (by decide)
lemma pyT: Aug 1 2 7 0 6 4 0:=matrix_leaf (by decide)
lemma pyU: Aug 1 2 6 0 6 3 0:=matrix_leaf (by decide)
lemma pyV: Aug 2 5 6 1 9 5 1:=C 1 1 pce pgR
lemma pyW: Aug 2 6 6 1 12 1 5:=C 5 1 pyU pyV
lemma pyX: Aug 2 6 6 0 15 0 7:=D 7 0 pxP pnq
lemma pyY: Aug 2 6 7 0 21 7 0:=C 0 0 pyH pyX
lemma pyZ: Aug 2 6 8 0 27 7 0:=A 0 0 pyH pyY
lemma pza: Aug 2 6 9 0 33 7 0:=A 0 0 pyH pyZ
lemma pzb: Aug 3 5 6 0 18 6 1:=B 1 0 plz plz
lemma pzc: Aug 3 6 6 0 2 6 11:=D 11 0 pkR pkR
lemma pzd: Aug 3 4 6 1 13 1 3:=A 3 1 pD plW
lemma pze: Aug 2 2 7 0 5 9 0:=A 0 0 pj pxP
lemma pzf: Aug 2 2 8 0 5 11 0:=A 0 0 pj pze
lemma pzg: Aug 1 2 6 0 0 0 2:=matrix_leaf (by decide)
lemma pzh: Aug 2 6 7 0 9 11 0:=C 0 0 pzg pyJ
lemma pzi: Aug 2 8 8 0 20 0 11:=let a:=A 0 0 pyH pzh;D 11 0 pzf a
lemma pzj: Aug 2 8 9 0 28 11 0:=C 0 0 pyG pzi
lemma pzk: Aug 3 5 7 1 19 0 5:=A 5 1 pxi pxj
lemma pzl: Aug 3 5 8 1 22 0 5:=A 5 1 pxi pzk
lemma pzm: Aug 5 5 7 0 1 20 10:=A 10 0 phb pxl
lemma pzn: Aug 5 8 8 1 1 15 22:=C 22 0 pzl poF
lemma pzo: Aug 9 12 15 3 3 48 61:=let a:=C 6 0 pxY pzb;let b:=C 1 0 pkR a;let c:=X 33 0 0 pza b;let d:=E 33 0 pza c;let e:=A 10 0 pjy pzc;let f:=C 13 0 pzd pql;let g:=E 1 1 e f;let h:=C 1 2 pye g;let i:=B 21 2 d h;let j:=B 1 1 pvT pzn;let k:=B 27 1 pzj j;let l:=A 27 1 pzj k;B 61 1 i l
lemma pzp: M 12 18 17 8 121 0 108 1 11 0 0:=let a:=K 2 0 0 pyn (N 1 13 0 2 (U pk));let b:=J 0 0 0 a (N 1 13 2 0 (U pL));let c:=I 6 0 0 peW b;let d:=K 8 0 0 c (N 1 11 0 4 (U pqY));let e:=J 0 0 0 d (N 1 11 4 0 ppM);let f:=J 1 0 1 pyu (N 1 15 4 0 (U (V prW)));let g:=I 33 0 1 e f;let h:=C 1 2 pyz pyE;let i:=C 5 2 pyx h;let j:=E 44 1 pyN pwB;let k:=A 35 1 i j;let l:=K 48 1 3 g (N 1 11 0 8 (U (V k)));let m:=C 1 1 pxO pyW;let n:=C 5 1 pyT m;let o:=C 1 1 pyS n;let p:=C 5 1 pyR o;let q:=C 1 1 pyQ p;let r:=C 5 1 pyP q;let s:=A 5 1 pyP r;let t:=A 5 1 pyP s;let u:=A 5 1 pyP t;let v:=A 60 3 u pzo;J 0 4 4 l (N 1 11 9 0 (U v))
lemma pzq: M 2 2 1 0 0 0 2 1 0 0 17:=R (by decide)
lemma pzr: M 1 2 2 0 0 0 0 1 0 0 18:=P (by decide)
lemma pzs: M 2 2 2 0 0 0 2 1 0 0 18:=I 0 0 0 pzr (N 1 1 0 18 pj)
lemma pzt: M 1 2 2 0 0 0 0 1 0 0 20:=P (by decide)
lemma pzu: M 2 2 2 0 0 0 2 1 0 0 20:=I 0 0 0 pzt (N 1 1 0 20 pj)
lemma pzv: M 1 4 4 0 8 0 0 1 0 0 22:=P (by decide)
lemma pzw: Aug 1 3 6 0 6 0 2:=matrix_leaf (by decide)
lemma pzx: Aug 1 4 6 0 12 3 0:=matrix_leaf (by decide)
lemma pzy: Aug 4 5 6 1 13 11 0:=B 0 0 pfD pld
lemma pzz: Aug 4 6 6 1 16 0 11:=C 11 1 pzx pzy
lemma pzA: Aug 4 6 7 1 19 0 11:=A 11 1 pzx pzz
lemma pzB: Aug 7 9 9 4 28 2 29:=let a:=C 2 1 pfE pgr;let b:=C 4 1 pze a;let c:=C 2 1 pyz b;let d:=C 12 0 pil pwn;let e:=B 18 1 pwq pzA;let f:=B 0 2 d e;C 29 3 c f
lemma pzC: M 2 2 1 0 0 0 2 1 0 0 26:=R (by decide)
lemma pzD: M 1 2 2 0 0 0 0 1 0 0 27:=P (by decide)
lemma pzE: M 2 2 1 0 0 0 2 1 0 0 29:=R (by decide)
lemma pzF: M 1 2 2 0 0 0 0 1 0 0 30:=P (by decide)
lemma pzG: M 2 2 1 0 0 0 2 1 0 0 32:=R (by decide)
lemma pzH: M 1 2 2 0 0 0 0 1 0 0 33:=P (by decide)
lemma pzI: M 2 2 3 0 0 0 2 1 0 0 32:=let a:=I 0 0 0 pzH (N 1 1 0 33 pj);K 2 0 0 pzG a
lemma pzJ: Aug 4 5 5 0 15 0 8:=B 8 0 pxt pkp
lemma pzK: Aug 5 5 5 0 0 10 15:=B 15 0 phI pzJ
lemma pzL: Aug 5 5 7 0 0 14 15:=A 15 0 phI psj
lemma pzM: Aug 5 5 8 0 0 16 15:=A 15 0 phI pzL
lemma pzN: Aug 5 5 9 0 0 18 15:=A 15 0 phI pzM
lemma pzO: M 5 9 9 0 36 0 23 1 0 0 26:=let a:=I 0 0 0 pzD (N 1 1 0 27 pj);let b:=K 2 0 0 pzC a;let c:=J 0 0 0 b (N 1 0 2 26 (U peX));let d:=I 6 0 0 c (N 1 2 0 26 (V pmw));let e:=I 0 0 0 pzF (N 1 1 0 30 pj);let f:=K 2 0 0 pzE e;let g:=J 0 0 0 f (N 1 0 2 29 (U peX));let h:=I 6 0 0 g (N 1 2 0 29 (V pmw));let i:=J 0 0 0 pzI (N 1 0 2 32 (U peX));let j:=I 6 0 0 i (N 1 2 0 32 (V pmw));let k:=K 8 0 0 h j;let l:=K 8 0 0 d k;J 0 0 0 l (N 1 0 4 26 (U pzN))
lemma pzP: Aug 1 9 9 0 36 0 5:=matrix_leaf (by decide)
lemma pzQ: Aug 1 4 8 0 0 8 0:=matrix_leaf (by decide)
lemma pzR: Aug 2 4 8 0 18 7 0:=let a:=A 0 0 pcR pnq;A 0 0 pcR a
lemma pzS: Aug 1 4 6 0 0 6 0:=matrix_leaf (by decide)
lemma pzT: Aug 1 4 6 0 0 0 4:=matrix_leaf (by decide)
lemma pzU: Aug 4 4 6 0 10 14 0:=A 0 0 poX pmF
lemma pzV: Aug 4 6 6 0 15 0 14:=C 14 0 pnf pzU
lemma pzW: Aug 5 9 9 0 36 2 23:=X 36 0 0 pzP pvO
lemma pzX: Aug 6 9 9 0 36 2 28:=X 36 0 0 pzP pzW
lemma pzY: M 11 9 18 5 63 5 46 1 0 0 17:=let a:=K 2 0 0 pzq pzs;let b:=J 0 0 0 a (N 1 0 2 17 (U peX));let c:=I 6 0 0 b (N 1 2 0 17 (V paR));let d:=J 0 0 0 pzu (N 1 0 2 20 (U pk));let e:=I 2 0 0 d (N 1 2 0 20 (V pf));let f:=I 8 0 0 pzv (N 1 1 0 22 pnv);let g:=K 6 0 0 e f;let h:=K 6 0 0 c g;let i:=A 11 1 pao pve;let j:=A 11 1 pao i;let k:=J 1 0 1 h (N 1 0 4 17 j);let l:=I 27 1 4 k (N 1 4 0 17 pzB);let m:=I 36 0 0 pzO (N 1 5 0 26 pzX);K 46 5 0 l m
lemma pzZ: Aug 1 2 6 1 5 0 0:=matrix_leaf (by decide)
lemma pAa: Aug 2 6 6 3 3 2 3:=C 3 2 pzZ pxC
lemma pAb: Aug 2 6 7 3 3 3 3:=A 3 3 pxB pAa
lemma pAc: Aug 1 7 9 0 35 4 0:=matrix_leaf (by decide)
lemma pAd: Aug 1 2 7 0 7 0 1:=matrix_leaf (by decide)
lemma pAe: Aug 1 2 4 1 3 0 0:=matrix_leaf (by decide)
lemma pAf: Aug 2 4 5 2 0 3 2:=A 2 2 pit pkH
lemma pAg: Aug 2 5 5 2 0 3 3:=C 3 2 pxk pAf
lemma pAh: Aug 2 5 6 2 0 4 3:=A 3 2 pxk pAg
lemma pAi: Aug 2 6 6 2 0 4 4:=C 4 2 pxB pAh
lemma pAj: Aug 2 7 8 2 0 6 5:=A 5 2 pAd pmU
lemma pAk: Aug 2 4 7 0 10 9 0:=A 0 0 pcR pyI
lemma pAl: Aug 3 4 5 0 6 8 2:=C 2 0 pd pim
lemma pAm: Aug 4 5 5 0 15 2 6:=B 6 0 paw pAl
lemma pAn: Aug 4 7 7 0 28 2 10:=let a:=C 2 0 phd pAm;C 10 0 pAk a
lemma pAo: Aug 5 7 7 0 28 2 13:=X 28 0 0 plM pAn
lemma pAp: Aug 6 7 7 0 28 2 16:=X 28 0 0 plM pAo
lemma pAq: Aug 7 7 8 0 2 22 28:=let a:=B 28 0 plM pAp;A 28 0 plM a
lemma pAr: Aug 1 9 9 0 45 0 4:=matrix_leaf (by decide)
lemma pAs: Aug 2 4 8 0 10 11 0:=A 0 0 pcC pAk
lemma pAt: Aug 2 4 9 0 14 11 0:=A 0 0 pcR pAs
lemma pAu: Aug 2 4 7 0 2 6 4:=A 4 0 pit pks
lemma pAv: Aug 4 9 9 0 45 2 14:=let a:=C 2 0 pAu pAn;C 14 0 pAt a
lemma pAw: Aug 6 9 9 0 45 2 22:=let a:=X 45 0 0 pAr pAv;X 45 0 0 pAr a
lemma pAx: Aug 7 9 9 0 45 2 26:=X 45 0 0 pAr pAw
lemma pAy: Aug 9 9 9 0 2 34 45:=let a:=X 45 0 0 pAr pAx;B 45 0 pAr a
lemma pAz: Aug 9 9 10 0 2 38 45:=A 45 0 pAr pAy
lemma pAA: Aug 9 11 18 5 5 81 37:=let a:=C 3 3 pyT pAb;let b:=A 3 3 pyT a;let c:=C 3 3 pyR b;let d:=A 3 3 pyR c;let e:=C 3 3 pyP d;let f:=A 3 3 pyP e;let g:=A 3 3 pyP f;let h:=B 0 0 pAj pAq;let i:=C 33 2 pAc h;let j:=A 33 2 pAc i;let k:=A 33 2 pAc j;let l:=A 45 0 pAr pAz;let m:=C 40 0 k l;A 37 2 g m
lemma pAB: Aug 1 12 18 0 108 9 0:=matrix_leaf (by decide)
lemma pAC: Aug 1 2 12 0 12 0 1:=matrix_leaf (by decide)
lemma pAD: Aug 2 2 8 0 1 7 2:=A 2 0 pa pyd
lemma pAE: Aug 2 2 9 0 1 8 2:=A 2 0 pa pAD
lemma pAF: Aug 2 2 10 0 1 9 2:=A 2 0 pa pAE
lemma pAG: Aug 2 2 11 0 1 10 2:=A 2 0 pa pAF
lemma pAH: Aug 1 2 10 0 10 0 1:=matrix_leaf (by decide)
lemma pAI: Aug 1 2 8 0 8 0 1:=matrix_leaf (by decide)
lemma pAJ: Aug 2 8 9 0 4 8 8:=let a:=C 8 0 pAI pyf;A 8 0 pAI a
lemma pAK: Aug 2 10 11 0 5 10 10:=let a:=D 8 0 pAE pAJ;let b:=C 10 0 pAH a;A 10 0 pAH b
lemma pAL: Aug 2 12 13 0 6 12 12:=let a:=D 10 0 pAG pAK;let b:=C 12 0 pAC a;A 12 0 pAC b
lemma pAM: Aug 2 12 15 0 6 14 12:=let a:=A 12 0 pAC pAL;A 12 0 pAC a
lemma pAN: Aug 1 12 16 0 96 8 0:=matrix_leaf (by decide)
lemma pAO: Aug 1 12 14 0 84 7 0:=matrix_leaf (by decide)
lemma pAP: Aug 1 12 12 0 72 0 6:=matrix_leaf (by decide)
lemma pAQ: Aug 1 2 10 0 10 5 0:=matrix_leaf (by decide)
lemma pAR: Aug 1 2 8 0 8 4 0:=matrix_leaf (by decide)
lemma pAS: Aug 2 5 6 1 12 5 0:=C 0 1 pdH pky
lemma pAT: Aug 2 6 6 1 15 0 5:=C 5 1 pyU pAS
lemma pAU: Aug 2 7 8 1 24 7 0:=let a:=A 5 1 pyU pAT;C 0 1 pyd a
lemma pAV: Aug 2 8 8 1 28 0 7:=C 7 1 pAR pAU
lemma pAW: Aug 2 9 10 1 40 9 0:=let a:=A 7 1 pAR pAV;C 0 1 pAE a
lemma pAX: Aug 2 11 12 1 60 11 0:=let a:=C 9 1 pAQ pAW;let b:=A 9 1 pAQ a;C 0 1 pAG b
lemma pAY: Aug 1 10 10 0 50 0 5:=matrix_leaf (by decide)
lemma pAZ: Aug 1 8 8 0 32 0 4:=matrix_leaf (by decide)
lemma pBa: Aug 4 5 6 2 11 10 0:=B 0 2 phd pwd
lemma pBb: Aug 5 6 6 3 15 0 10:=B 10 2 pAS pBa
lemma pBc: Aug 12 12 12 6 0 61 66:=let a:=B 15 3 pnW pBb;let b:=A 15 3 pnW a;let c:=B 0 3 pye b;let d:=B 21 3 pAU c;let e:=B 28 4 pAZ d;let f:=A 28 4 pAZ e;let g:=B 0 4 pAJ f;let h:=B 36 4 pAW g;let i:=B 45 5 pAY h;let j:=A 45 5 pAY i;let k:=B 0 5 pAK j;let l:=B 55 5 pAX k;B 66 6 pAP l
lemma pBd: M 23 18 18 16 138 0 185 1 0 0 17:=let a:=J 0 5 5 pzY (N 1 0 9 17 (U pAA));let b:=A 12 0 pAC pAM;let c:=A 12 0 pAC b;let d:=A 66 6 pAP pBc;let e:=B 0 6 pAL d;let f:=C 78 6 pAO e;let g:=A 78 6 pAO f;let h:=C 0 6 pAM g;let i:=C 90 6 pAN h;let j:=A 90 6 pAN i;let k:=C 0 6 c j;let l:=C 102 6 pAB k;I 138 10 6 a (N 1 11 0 17 l)
lemma pBe: M 1 3 2 0 2 0 1 1 23 0 0:=P (by decide)
lemma pBf: M 2 1 2 0 1 0 0 1 24 0 0:=Q (by decide)
lemma pBg: M 1 2 2 0 1 0 1 1 24 1 0:=P (by decide)
lemma pBh: M 1 2 2 0 1 0 1 1 25 1 0:=P (by decide)
lemma pBi: M 1 3 2 0 2 0 1 1 26 0 0:=P (by decide)
lemma pBj: M 2 1 2 0 1 0 0 1 27 0 0:=Q (by decide)
lemma pBk: M 1 2 2 0 1 0 1 1 27 1 0:=P (by decide)
lemma pBl: M 1 2 2 0 1 0 1 1 28 1 0:=P (by decide)
lemma pBm: Aug 6 6 7 0 2 19 18:=A 18 0 pnW pms
lemma pBn: M 1 3 2 0 2 0 1 1 29 0 0:=P (by decide)
lemma pBo: M 2 1 2 0 1 0 0 1 30 0 0:=Q (by decide)
lemma pBp: M 1 2 2 0 1 0 1 1 30 1 0:=P (by decide)
lemma pBq: M 1 2 2 0 1 0 1 1 31 1 0:=P (by decide)
lemma pBr: M 1 3 2 0 2 0 1 1 32 0 0:=P (by decide)
lemma pBs: M 2 1 2 0 1 0 0 1 33 0 0:=Q (by decide)
lemma pBt: M 1 2 2 0 1 0 1 1 33 1 0:=P (by decide)
lemma pBu: M 1 2 2 0 1 0 1 1 34 1 0:=P (by decide)
lemma pBv: M 12 9 8 0 35 4 48 1 23 0 0:=let a:=I 1 0 0 pBg pBh;let b:=J 0 0 0 pBf a;let c:=I 2 0 0 pBe b;let d:=K 3 0 0 c (N 1 23 0 2 (U (V (U pbl))));let e:=I 1 0 0 pBk pBl;let f:=J 0 0 0 pBj e;let g:=I 2 0 0 pBi f;let h:=K 3 0 0 g (N 1 26 0 2 (U (V (U pbl))));let i:=I 6 0 0 d h;let j:=K 6 0 0 i (N 1 23 0 4 (U (V pkt)));let k:=J 2 0 0 j (N 1 23 3 0 (U pwa));let l:=I 1 0 0 pBp pBq;let m:=J 0 0 0 pBo l;let n:=I 2 0 0 pBn m;let o:=K 3 0 0 n (N 1 29 0 2 (U (V (U pbl))));let p:=I 1 0 0 pBt pBu;let q:=J 0 0 0 pBs p;let r:=I 2 0 0 pBr q;let s:=K 3 0 0 r (N 1 32 0 2 (U (V (U pbl))));let t:=I 6 0 0 o s;let u:=K 6 0 0 t (N 1 29 0 4 (U (V pkt)));let v:=J 2 0 0 u (N 1 29 3 0 (U pwa));I 35 0 0 k v
lemma pBw: Aug 1 5 9 0 20 5 0:=matrix_leaf (by decide)
lemma pBx: Aug 1 4 8 0 20 3 0:=matrix_leaf (by decide)
lemma pBy: Aug 5 9 9 1 39 2 19:=C 19 1 pBw prr
lemma pBz: Aug 1 7 9 0 28 5 0:=matrix_leaf (by decide)
lemma pBA: Aug 2 5 6 1 3 5 3:=D 3 1 pdH pdq
lemma pBB: Aug 2 6 6 1 3 4 5:=C 5 1 pxB pBA
lemma pBC: Aug 2 6 7 1 3 5 5:=A 5 1 pxB pBB
lemma pBD: Aug 2 7 8 1 4 7 5:=D 5 1 pyd pBC
lemma pBE: Aug 2 7 7 1 21 0 6:=C 6 0 pyA pyY
lemma pBF: Aug 3 3 6 0 2 10 3:=A 3 0 pbp pno
lemma pBG: Aug 9 9 12 6 2 42 34:=let a:=C 1 1 pBF ppP;let b:=C 0 2 pks pqc;let c:=B 17 2 a b;let d:=B 18 3 pBE c;let e:=B 0 4 pBD d;let f:=C 23 5 pBz e;B 34 5 pBy f
lemma pBH: Aug 1 9 12 0 60 0 4:=matrix_leaf (by decide)
lemma pBI: Aug 1 2 9 0 9 0 1:=matrix_leaf (by decide)
lemma pBJ: Aug 2 9 9 0 36 1 9:=C 9 0 pBI pyM
lemma pBK: Aug 2 2 9 0 5 13 0:=A 0 0 pj pzf
lemma pBL: Aug 2 2 8 1 4 7 0:=let a:=G 0 1 pb peI;G 0 1 pb a
lemma pBM: Aug 2 9 10 4 47 0 1:=let a:=A 1 1 peI peg;let b:=C 1 2 pyy a;let c:=A 0 2 piB b;let d:=C 1 3 pBL c;let e:=C 0 4 pxZ d;C 1 4 pBK e
lemma pBN: Aug 2 4 8 0 2 7 4:=A 4 0 pit pAu
lemma pBO: Aug 3 5 9 0 17 15 1:=A 1 0 pdf pmu
lemma pBP: Aug 9 11 12 6 6 54 30:=let a:=A 9 0 pBI pBJ;let b:=A 9 0 pBI a;let c:=B 5 1 paw pax;let d:=C 1 1 pks c;let e:=C 9 1 pAk d;let f:=C 1 1 pBN e;let g:=C 13 1 pAt f;let h:=C 0 0 plX pnz;let i:=E 16 1 pBO h;let j:=C 16 1 pBO i;let k:=E 49 1 g j;let l:=C 45 2 pBM k;C 30 6 b l
lemma pBQ: Aug 9 12 17 6 6 54 54:=let a:=C 54 6 pBH pBP;let b:=A 54 6 pBH a;let c:=A 54 6 pBH b;let d:=A 54 6 pBH c;let e:=A 54 6 pBH d;A 54 6 pBH e
lemma pBR: M 1 3 2 0 2 0 1 1 35 0 0:=P (by decide)
lemma pBS: M 2 1 2 0 1 0 0 1 36 0 0:=Q (by decide)
lemma pBT: M 1 2 2 0 1 0 1 1 36 1 0:=P (by decide)
lemma pBU: M 1 2 2 0 1 0 1 1 37 1 0:=P (by decide)
lemma pBV: M 1 3 2 0 2 0 1 1 38 0 0:=P (by decide)
lemma pBW: M 2 1 2 0 1 0 0 1 39 0 0:=Q (by decide)
lemma pBX: M 1 2 2 0 1 0 1 1 39 1 0:=P (by decide)
lemma pBY: M 1 2 2 0 1 0 1 1 40 1 0:=P (by decide)
lemma pBZ: M 1 3 2 0 2 0 1 1 41 0 0:=P (by decide)
lemma pCa: M 2 1 2 0 1 0 0 1 42 0 0:=Q (by decide)
lemma pCb: M 1 2 2 0 1 0 1 1 42 1 0:=P (by decide)
lemma pCc: M 1 2 2 0 1 0 1 1 43 1 0:=P (by decide)
lemma pCd: M 1 3 2 0 2 0 1 1 44 0 0:=P (by decide)
lemma pCe: M 2 1 2 0 1 0 0 1 45 0 0:=Q (by decide)
lemma pCf: M 1 2 2 0 1 0 1 1 45 1 0:=P (by decide)
lemma pCg: M 1 2 2 0 1 0 1 1 46 1 0:=P (by decide)
lemma pCh: M 12 9 8 0 35 4 48 1 35 0 0:=let a:=I 1 0 0 pBT pBU;let b:=J 0 0 0 pBS a;let c:=I 2 0 0 pBR b;let d:=K 3 0 0 c (N 1 35 0 2 (U (V (U pbl))));let e:=I 1 0 0 pBX pBY;let f:=J 0 0 0 pBW e;let g:=I 2 0 0 pBV f;let h:=K 3 0 0 g (N 1 38 0 2 (U (V (U pbl))));let i:=I 6 0 0 d h;let j:=K 6 0 0 i (N 1 35 0 4 (U (V pkt)));let k:=J 2 0 0 j (N 1 35 3 0 (U pwa));let l:=I 1 0 0 pCb pCc;let m:=J 0 0 0 pCa l;let n:=I 2 0 0 pBZ m;let o:=K 3 0 0 n (N 1 41 0 2 (U (V (U pbl))));let p:=I 1 0 0 pCf pCg;let q:=J 0 0 0 pCe p;let r:=I 2 0 0 pCd q;let s:=K 3 0 0 r (N 1 44 0 2 (U (V (U pbl))));let t:=I 6 0 0 o s;let u:=K 6 0 0 t (N 1 41 0 4 (U (V pkt)));let v:=J 2 0 0 u (N 1 41 3 0 (U pwa));I 35 0 0 k v
lemma pCi: Aug 1 2 18 0 16 10 0:=matrix_leaf (by decide)
lemma pCj: Aug 1 2 17 0 4 15 0:=matrix_leaf (by decide)
lemma pCk: Aug 1 2 17 0 16 9 0:=matrix_leaf (by decide)
lemma pCl: Aug 1 2 16 0 4 14 0:=matrix_leaf (by decide)
lemma pCm: Aug 1 2 16 0 16 8 0:=matrix_leaf (by decide)
lemma pCn: Aug 2 2 9 1 3 5 1:=A 1 1 pa piD
lemma pCo: Aug 2 2 10 1 3 6 1:=A 1 1 pa pCn
lemma pCp: Aug 2 2 11 1 3 7 1:=A 1 1 pa pCo
lemma pCq: Aug 2 2 12 1 3 8 1:=A 1 1 pa pCp
lemma pCr: Aug 2 2 13 1 3 9 1:=A 1 1 pa pCq
lemma pCs: Aug 1 2 14 0 14 7 0:=matrix_leaf (by decide)
lemma pCt: Aug 2 2 6 0 3 3 2:=S 2 0 pa pce
lemma pCu: Aug 2 2 7 0 3 4 2:=A 2 0 pa pCt
lemma pCv: Aug 2 2 8 0 4 4 2:=S 2 0 pa pCu
lemma pCw: Aug 2 2 9 0 4 5 2:=A 2 0 pa pCv
lemma pCx: Aug 2 2 10 0 4 6 2:=A 2 0 pa pCw
lemma pCy: Aug 2 2 12 0 4 8 2:=let a:=A 2 0 pa pCx;A 2 0 pa a
lemma pCz: Aug 2 2 13 0 4 9 2:=A 2 0 pa pCy
lemma pCA: Aug 1 2 12 0 12 6 0:=matrix_leaf (by decide)
lemma pCB: Aug 2 5 6 1 6 5 2:=D 2 1 pce pdY
lemma pCC: Aug 2 6 6 1 6 3 5:=C 5 1 pxB pCB
lemma pCD: Aug 2 6 7 1 9 3 5:=A 5 1 pyU pCC
lemma pCE: Aug 2 8 9 2 20 2 6:=let a:=D 2 1 piC pCD;let b:=C 6 2 pAR a;A 6 2 pAR b
lemma pCF: Aug 2 10 10 2 30 2 8:=let a:=C 2 2 pCw pCE;C 8 2 pAQ a
lemma pCG: Aug 2 12 12 3 48 1 9:=let a:=A 8 2 pAQ pCF;let b:=C 1 2 pCp a;C 9 3 pCA b
lemma pCH: Aug 2 12 13 3 54 1 9:=A 9 3 pCA pCG
lemma pCI: Aug 2 14 15 3 77 1 11:=let a:=C 1 3 pCz pCH;let b:=C 11 3 pCs a;A 11 3 pCs b
lemma pCJ: Aug 2 18 18 4 144 0 12:=let a:=A 1 1 pa pCr;let b:=A 1 1 pa a;let c:=C 0 3 b pCI;let d:=C 12 4 pCm c;let e:=C 0 4 pCl d;let f:=C 12 4 pCk e;let g:=C 0 4 pCj f;C 12 4 pCi g
lemma pCK: Aug 1 2 18 0 12 12 0:=matrix_leaf (by decide)
lemma pCL: Aug 1 2 17 0 6 14 0:=matrix_leaf (by decide)
lemma pCM: Aug 1 2 17 0 12 11 0:=matrix_leaf (by decide)
lemma pCN: Aug 1 2 16 0 6 13 0:=matrix_leaf (by decide)
lemma pCO: Aug 1 2 16 0 12 10 0:=matrix_leaf (by decide)
lemma pCP: Aug 1 2 15 0 6 12 0:=matrix_leaf (by decide)
lemma pCQ: Aug 1 2 15 0 12 9 0:=matrix_leaf (by decide)
lemma pCR: Aug 1 2 14 0 6 11 0:=matrix_leaf (by decide)
lemma pCS: Aug 1 2 14 0 12 8 0:=matrix_leaf (by decide)
lemma pCT: Aug 1 2 13 0 6 10 0:=matrix_leaf (by decide)
lemma pCU: Aug 1 2 13 0 12 7 0:=matrix_leaf (by decide)
lemma pCV: Aug 1 2 12 1 11 0 0:=matrix_leaf (by decide)
lemma pCW: Aug 2 2 11 1 4 6 1:=A 1 1 pa piF
lemma pCX: Aug 2 2 7 1 2 4 1:=A 1 1 pa piB
lemma pCY: Aug 2 6 7 2 6 3 4:=A 4 2 pyU pxD
lemma pCZ: Aug 2 7 8 3 8 5 2:=D 2 2 pCX pCY
lemma pDa: Aug 2 13 13 6 52 0 6:=let a:=C 5 3 pAR pCZ;let b:=A 5 3 pAR a;let c:=D 1 3 piE b;let d:=C 6 4 pAQ c;let e:=A 6 4 pAQ d;let f:=C 0 4 pCW e;let g:=C 6 5 pCV f;let h:=C 0 6 piA g;C 6 6 pCU h
lemma pDb: Aug 1 2 16 0 0 16 0:=matrix_leaf (by decide)
lemma pDc: Aug 2 2 10 0 9 11 0:=A 0 0 pj pyF
lemma pDd: Aug 2 2 12 0 11 13 0:=let a:=H 0 0 pj pDc;A 0 0 pj a
lemma pDe: Aug 2 2 14 0 13 15 0:=let a:=H 0 0 pj pDd;A 0 0 pj a
lemma pDf: Aug 2 2 15 0 13 17 0:=A 0 0 pj pDe
lemma pDg: Aug 2 2 16 0 13 19 0:=A 0 0 pj pDf
lemma pDh: Aug 1 2 14 0 0 14 0:=matrix_leaf (by decide)
lemma pDi: Aug 2 2 11 0 9 13 0:=A 0 0 pj pDc
lemma pDj: Aug 2 2 12 0 9 15 0:=A 0 0 pj pDi
lemma pDk: Aug 2 2 13 0 9 17 0:=A 0 0 pj pDj
lemma pDl: Aug 2 2 14 0 9 19 0:=A 0 0 pj pDk
lemma pDm: Aug 1 2 12 0 0 12 0:=matrix_leaf (by decide)
lemma pDn: Aug 2 2 10 0 5 15 0:=A 0 0 pj pBK
lemma pDo: Aug 2 2 12 0 5 19 0:=let a:=A 0 0 pj pDn;A 0 0 pj a
lemma pDp: Aug 1 2 10 0 0 0 2:=matrix_leaf (by decide)
lemma pDq: Aug 1 2 8 0 0 0 2:=matrix_leaf (by decide)
lemma pDr: Aug 2 2 8 0 3 13 0:=A 0 0 pj pyz
lemma pDs: Aug 2 8 8 0 12 0 13:=let a:=A 0 0 pzg pzh;D 13 0 pDr a
lemma pDt: Aug 2 8 9 0 20 13 0:=C 0 0 pyG pDs
lemma pDu: Aug 2 10 10 0 25 0 15:=let a:=A 0 0 pDq pDt;D 15 0 pDn a
lemma pDv: Aug 2 10 11 0 25 17 0:=C 0 0 pDp pDu
lemma pDw: Aug 2 12 14 0 54 19 0:=let a:=A 0 0 pDp pDv;let b:=D 19 0 pDo a;let c:=C 0 0 pDm b;A 0 0 pDm c
lemma pDx: Aug 2 16 17 0 120 19 0:=let a:=D 19 0 pDl pDw;let b:=C 0 0 pDh a;let c:=A 0 0 pDh b;let d:=D 19 0 pDg c;C 0 0 pDb d
lemma pDy: Aug 1 2 16 0 16 0 1:=matrix_leaf (by decide)
lemma pDz: Aug 1 2 15 0 15 0 1:=matrix_leaf (by decide)
lemma pDA: Aug 1 2 14 0 14 0 1:=matrix_leaf (by decide)
lemma pDB: Aug 1 2 13 0 13 0 1:=matrix_leaf (by decide)
lemma pDC: Aug 1 2 11 0 11 0 1:=matrix_leaf (by decide)
lemma pDD: Aug 2 6 7 3 0 4 3:=let a:=C 3 2 pzZ pAh;A 3 3 pxB a
lemma pDE: Aug 2 7 8 3 0 5 4:=let a:=C 4 3 pAd pDD;A 4 3 pAd a
lemma pDF: Aug 2 14 14 3 0 11 11:=let a:=C 5 3 pAI pDE;let b:=A 5 3 pAI a;let c:=C 6 3 pBI b;let d:=A 6 3 pBI c;let e:=C 7 3 pAH d;let f:=A 7 3 pAH e;let g:=C 8 3 pDC f;let h:=A 8 3 pDC g;let i:=C 9 3 pAC h;let j:=A 9 3 pAC i;let k:=C 10 3 pDB j;let l:=A 10 3 pDB k;C 11 3 pDA l
lemma pDG: Aug 2 14 15 3 0 12 11:=A 11 3 pDA pDF
lemma pDH: Aug 2 16 16 3 0 13 13:=let a:=C 12 3 pDz pDG;let b:=A 12 3 pDz a;C 13 3 pDy b
lemma pDI: Aug 2 2 15 0 15 15 0:=H 0 0 pj pDe
lemma pDJ: Aug 2 2 16 0 15 17 0:=A 0 0 pj pDI
lemma pDK: Aug 2 2 13 0 11 15 0:=A 0 0 pj pDd
lemma pDL: Aug 2 2 14 0 11 17 0:=A 0 0 pj pDK
lemma pDM: Aug 2 2 10 0 7 13 0:=A 0 0 pj pyx
lemma pDN: Aug 2 2 11 0 7 15 0:=A 0 0 pj pDM
lemma pDO: Aug 2 2 12 0 7 17 0:=A 0 0 pj pDN
lemma pDP: Aug 1 2 10 0 0 10 0:=matrix_leaf (by decide)
lemma pDQ: Aug 2 16 16 0 120 0 17:=let a:=A 0 0 pDP pDv;let b:=D 17 0 pDO a;let c:=C 0 0 pDm b;let d:=A 0 0 pDm c;let e:=D 17 0 pDL d;let f:=C 0 0 pDh e;let g:=A 0 0 pDh f;D 17 0 pDJ g
lemma pDR: Aug 2 2 12 0 1 11 2:=A 2 0 pa pAG
lemma pDS: Aug 2 2 13 0 1 12 2:=A 2 0 pa pDR
lemma pDT: Aug 2 2 14 0 1 13 2:=A 2 0 pa pDS
lemma pDU: Aug 2 2 15 0 1 14 2:=A 2 0 pa pDT
lemma pDV: Aug 2 5 6 0 12 6 1:=C 1 0 pdH plf
lemma pDW: Aug 2 6 6 0 15 1 6:=C 6 0 pyU pDV
lemma pDX: Aug 2 8 8 0 28 1 8:=let a:=A 6 0 pyU pDW;let b:=C 1 0 pyd a;C 8 0 pAR b
lemma pDY: Aug 2 10 10 0 45 1 10:=let a:=A 8 0 pAR pDX;let b:=C 1 0 pAE a;C 10 0 pAQ b
lemma pDZ: Aug 2 16 16 0 120 1 16:=let a:=A 10 0 pAQ pDY;let b:=C 1 0 pAG a;let c:=C 12 0 pCA b;let d:=A 12 0 pCA c;let e:=C 1 0 pDS d;let f:=C 14 0 pCs e;let g:=A 14 0 pCs f;let h:=C 1 0 pDU g;C 16 0 pCm h
lemma pEa: Aug 2 4 6 0 11 5 1:=C 1 0 px pQ
lemma pEb: Aug 5 8 8 0 32 1 19:=X 32 0 0 pAZ ppF
lemma pEc: Aug 6 8 8 0 32 1 23:=X 32 0 0 pAZ pEb
lemma pEd: Aug 7 8 8 0 32 1 27:=X 32 0 0 pAZ pEc
lemma pEe: Aug 8 8 8 0 1 31 32:=B 32 0 pAZ pEd
lemma pEf: Aug 8 8 10 0 1 39 32:=let a:=A 32 0 pAZ pEe;A 32 0 pAZ a
lemma pEg: Aug 6 8 8 0 28 1 26:=let a:=X 28 0 0 pyL pDX;X 28 0 0 pyL a
lemma pEh: Aug 8 8 10 0 1 44 28:=let a:=E 28 0 pyL pEg;C 28 0 pyL a
lemma pEi: Aug 8 10 16 0 83 60 1:=B 1 0 pEf pEh
lemma pEj: Aug 18 18 18 9 0 139 159:=let a:=C 0 6 pCT pDa;let b:=C 6 6 pCS a;let c:=C 0 6 pCR b;let d:=C 6 6 pCQ c;let e:=C 0 6 pCP d;let f:=C 6 6 pCO e;let g:=C 0 6 pCN f;let h:=C 6 6 pCM g;let i:=C 0 6 pCL h;let j:=C 6 6 pCK i;let k:=A 0 0 pDb pDx;let l:=B 83 0 pEi pEi;let m:=X 120 0 0 pDZ l;let n:=X 120 0 0 pDQ m;let o:=E 120 0 pDQ n;let p:=B 0 0 pDH o;let q:=B 133 3 k p;B 159 3 j q
lemma pEk: M 1 2 2 0 0 0 0 1 0 0 35:=P (by decide)
lemma pEl: M 1 2 2 0 0 0 0 1 0 0 37:=P (by decide)
lemma pEm: M 2 2 4 0 0 0 2 1 0 0 35:=let a:=I 0 0 0 pEk (N 1 1 0 35 pj);let b:=I 0 0 0 pEl (N 1 1 0 37 pj);K 2 0 0 a b
lemma pEn: M 1 2 2 0 0 0 0 1 0 0 39:=P (by decide)
lemma pEo: M 2 2 2 0 0 0 2 1 0 0 39:=I 0 0 0 pEn (N 1 1 0 39 pj)
lemma pEp: M 1 2 2 0 0 0 0 1 0 0 41:=P (by decide)
lemma pEq: Aug 5 5 6 0 6 12 10:=A 10 0 phb pty
lemma pEr: Aug 5 5 7 0 6 15 10:=A 10 0 phb pEq
lemma pEs: Aug 2 6 8 1 3 6 5:=A 5 1 pxB pBC
lemma pEt: Aug 1 2 5 0 2 4 0:=matrix_leaf (by decide)
lemma pEu: Aug 2 4 4 2 4 0 2:=C 2 1 pAe pah
lemma pEv: Aug 2 4 5 2 7 2 0:=C 0 2 pdw pEu
lemma pEw: Aug 2 5 5 2 10 0 2:=C 2 2 pxr pEv
lemma pEx: Aug 2 5 6 2 14 2 0:=C 0 2 pEt pEw
lemma pEy: M 11 9 8 4 22 6 47 1 0 0 35:=let a:=J 0 0 0 pEm (N 1 0 2 35 (U pL));let b:=I 4 0 0 a (N 1 2 0 35 pei);let c:=I 0 0 0 pEp (N 1 1 0 41 pj);let d:=K 2 0 0 pEo c;let e:=J 0 0 0 d (N 1 0 2 39 (U pL));let f:=I 4 0 0 e (N 1 2 0 39 pei);let g:=K 10 0 0 b f;let h:=A 10 0 phb pEr;let i:=J 6 0 0 g (N 1 0 4 35 (U h));let j:=C 2 2 pyb pEx;let k:=C 0 2 pxO j;let l:=A 2 1 pP poV;let m:=C 13 0 l pql;let n:=B 1 1 pzc m;let o:=C 22 1 k n;let p:=C 0 3 pEs o;I 22 0 4 i (N 1 5 0 35 (V p))
lemma pEz: M 1 2 2 0 0 0 0 1 0 0 43:=P (by decide)
lemma pEA: M 1 2 2 0 0 0 0 1 0 0 45:=P (by decide)
lemma pEB: M 1 2 2 0 0 0 0 1 0 0 47:=P (by decide)
lemma pEC: M 2 2 1 0 0 0 2 1 0 0 49:=R (by decide)
lemma pED: M 1 2 2 0 0 0 0 1 0 0 50:=P (by decide)
lemma pEE: M 4 4 9 0 7 2 10 1 0 0 43:=let a:=I 0 0 0 pEz (N 1 1 0 43 pj);let b:=J 0 0 0 a (N 1 0 2 43 pt);let c:=I 0 0 0 b (N 1 2 0 43 (V pL));let d:=I 0 0 0 pEA (N 1 1 0 45 pj);let e:=J 0 0 0 d (N 1 0 2 45 (U pk));let f:=I 2 0 0 e (N 1 2 0 45 (V pap));let g:=K 10 0 0 c f;let h:=I 0 0 0 pEB (N 1 1 0 47 pj);let i:=J 0 0 0 h (N 1 0 2 47 (U pk));let j:=I 2 0 0 i (N 1 2 0 47 (V pap));let k:=I 0 0 0 pED (N 1 1 0 50 pj);let l:=K 2 0 0 pEC k;let m:=J 0 0 0 l (N 1 0 2 49 (U pr));let n:=I 3 0 0 m (N 1 2 0 49 (V pv));let o:=K 10 0 0 j n;K 10 0 0 g o
lemma pEF: Aug 1 2 9 0 4 7 0:=matrix_leaf (by decide)
lemma pEG: Aug 1 2 9 0 8 5 0:=matrix_leaf (by decide)
lemma pEH: Aug 2 8 8 1 16 3 7:=let a:=D 3 1 pCu pCD;C 7 1 pAR a
lemma pEI: Aug 2 5 5 1 10 2 2:=C 2 1 pfE pbW
lemma pEJ: Aug 2 9 9 4 27 1 3:=let a:=G 1 1 pdL pEI;let b:=D 2 2 pCX a;let c:=G 1 3 pCX b;C 3 4 pyx c
lemma pEK: Aug 2 5 7 1 19 4 0:=C 0 1 pdH ptE
lemma pEL: Aug 2 5 9 1 23 6 0:=A 0 1 pdH pEK
lemma pEM: Aug 2 5 7 1 0 6 4:=A 4 1 pxk pnU
lemma pEN: Aug 5 7 7 0 21 1 19:=X 21 0 0 pmV pmY
lemma pEO: Aug 5 7 9 1 27 23 0:=C 0 0 pEM pEN
lemma pEP: Aug 1 8 9 0 40 4 0:=matrix_leaf (by decide)
lemma pEQ: Aug 2 4 6 0 15 0 3:=A 3 0 pP pcS
lemma pER: Aug 4 6 8 0 2 20 8:=D 8 0 ppo ppo
lemma pES: Aug 4 8 8 0 2 11 20:=C 20 0 plZ pER
lemma pET: Aug 9 11 17 9 9 66 33:=let a:=C 3 1 pxZ pEH;let b:=C 7 1 pEG a;let c:=C 3 1 pEF b;let d:=A 3 1 pEF c;let e:=A 3 4 pyx pEJ;let f:=C 22 1 pEL pEO;let g:=A 21 2 pEL f;let h:=B 1 1 pES prW;let i:=C 39 1 pEP h;let j:=A 39 1 pEP i;let k:=A 39 1 pEP j;let l:=B 38 1 g k;let m:=A 34 4 e l;A 33 8 d m
lemma pEU: Aug 2 2 8 1 2 5 1:=A 1 1 pa pCX
lemma pEV: Aug 2 2 9 1 2 6 1:=A 1 1 pa pEU
lemma pEW: Aug 2 2 10 1 2 7 1:=A 1 1 pa pEV
lemma pEX: Aug 2 2 11 1 2 8 1:=A 1 1 pa pEW
lemma pEY: Aug 2 2 7 0 2 5 2:=A 2 0 pa pyB
lemma pEZ: Aug 2 2 8 0 2 6 2:=A 2 0 pa pEY
lemma pFa: Aug 2 2 9 0 2 7 2:=A 2 0 pa pEZ
lemma pFb: Aug 2 6 7 1 6 4 5:=A 5 1 pxB pCC
lemma pFc: Aug 2 7 8 2 8 6 3:=D 3 1 pCX pFb
lemma pFd: Aug 2 8 8 2 8 4 6:=C 6 2 pAI pFc
lemma pFe: Aug 2 8 9 2 8 5 6:=A 6 2 pAI pFd
lemma pFf: Aug 2 10 10 2 10 6 8:=let a:=D 5 2 pFa pFe;C 8 2 pAH a
lemma pFg: Aug 2 10 11 2 10 7 8:=A 8 2 pAH pFf
lemma pFh: Aug 2 11 12 3 12 9 6:=D 6 2 pEX pFg
lemma pFi: Aug 2 12 12 3 12 7 9:=C 9 3 pAC pFh
lemma pFj: Aug 1 12 15 0 15 0 11:=matrix_leaf (by decide)
lemma pFk: Aug 1 2 12 0 8 8 0:=matrix_leaf (by decide)
lemma pFl: Aug 1 2 10 0 8 6 0:=matrix_leaf (by decide)
lemma pFm: Aug 1 2 8 1 7 0 0:=matrix_leaf (by decide)
lemma pFn: Aug 2 8 8 6 8 0 2:=let a:=D 1 1 pdL pdY;let b:=C 3 2 pzZ a;let c:=A 2 3 pzZ b;let d:=D 0 4 pCX c;C 2 5 pFm d
lemma pFo: Aug 2 8 8 1 4 6 7:=C 7 1 pAI pBD
lemma pFp: Aug 2 9 10 1 5 9 7:=let a:=A 7 1 pAI pFo;D 7 1 pAE a
lemma pFq: Aug 2 12 13 1 6 11 11:=let a:=C 9 1 pAH pFp;let b:=A 9 1 pAH a;let c:=D 9 1 pAG b;let d:=C 11 1 pAC c;A 11 1 pAC d
lemma pFr: Aug 1 2 12 0 2 11 0:=matrix_leaf (by decide)
lemma pFs: Aug 2 2 10 0 2 8 2:=A 2 0 pa pFa
lemma pFt: Aug 2 2 11 0 2 9 2:=A 2 0 pa pFs
lemma pFu: Aug 2 2 6 1 1 4 1:=A 1 1 pa pep
lemma pFv: Aug 2 2 7 1 1 5 1:=A 1 1 pa pFu
lemma pFw: Aug 2 6 7 1 15 1 5:=A 5 1 pyU pyW
lemma pFx: Aug 2 12 12 2 60 0 10:=let a:=C 0 1 pFv pFw;let b:=C 6 2 pAR a;let c:=A 6 2 pAR b;let d:=C 0 2 pFa c;let e:=C 8 2 pAQ d;let f:=A 8 2 pAQ e;let g:=C 0 2 pFt f;C 10 2 pCA g
lemma pFy: Aug 1 4 6 0 16 2 0:=matrix_leaf (by decide)
lemma pFz: Aug 1 6 8 1 35 0 0:=matrix_leaf (by decide)
lemma pFA: Aug 2 4 6 0 18 3 0:=A 0 0 pcR pni
lemma pFB: Aug 2 6 6 0 27 0 3:=C 3 0 pyy pFA
lemma pFC: Aug 2 6 8 0 36 0 3:=A 3 0 pyy pFB
lemma pFD: Aug 4 4 6 0 6 18 0:=A 0 0 poX pue
lemma pFE: Aug 4 6 6 0 27 0 6:=B 6 0 pyI pFD
lemma pFF: Aug 6 11 12 1 4 51 15:=let a:=C 4 0 pdB pgZ;let b:=C 16 0 pFy a;let c:=A 16 0 pFy b;let d:=A 16 0 pFy c;let e:=A 16 0 pFy d;let f:=A 16 0 pFy e;let g:=A 16 0 pFy f;let h:=B 27 0 pFB pFE;let i:=C 9 0 pyJ h;let j:=C 36 0 pFC i;let k:=A 36 0 pFC j;let l:=A 35 0 pFz k;C 15 1 g l
lemma pFG: Aug 1 7 11 0 55 0 2:=matrix_leaf (by decide)
lemma pFH: Aug 1 3 4 0 4 0 2:=matrix_leaf (by decide)
lemma pFI: Aug 12 13 13 4 79 3 69:=let a:=C 0 2 pFr pFx;let b:=B 1 0 pod pdz;let c:=E 21 1 pnj b;let d:=B 8 1 pzh c;let e:=A 8 1 pzh d;let f:=A 8 1 pzh e;let g:=E 54 1 pFG f;let h:=F 54 1 pFG g;let i:=F 54 1 pFG h;let j:=F 54 1 pFG i;let k:=C 54 1 pFG j;let l:=A 54 1 pFG k;let m:=B 3 1 pFF l;B 69 2 a m
lemma pFJ: Aug 12 16 16 12 98 3 84:=let a:=A 1 6 pFm pFn;let b:=C 0 7 pyx a;let c:=C 1 7 pFl b;let d:=A 1 7 pFl c;let e:=C 0 7 pDN d;let f:=C 1 7 pFk e;let g:=A 1 7 pFk f;let h:=A 1 7 pFk g;let i:=A 1 7 pFk h;let j:=C 2 4 pFq pFI;let k:=C 73 5 i j;let l:=C 3 12 pFj k;C 84 12 pAN l
lemma pFK: M 23 18 17 33 100 0 168 1 0 0 35:=let a:=A 7 1 pxt pkq;let b:=J 1 0 1 pEE (N 1 0 4 43 a);let c:=I 27 1 4 b (N 1 4 0 43 pzB);let d:=K 42 4 5 pEy c;let e:=J 0 9 9 d (N 1 0 9 35 (U pET));let f:=A 9 3 pAC pFi;let g:=A 9 3 pAC f;let h:=A 9 3 pAC g;let i:=A 9 3 pAC h;let j:=A 9 3 pAC i;let k:=A 84 12 pAN pFJ;let l:=C 0 12 j k;I 100 18 15 e (N 1 11 0 35 (V l))
lemma pFL: M 1 4 4 0 8 0 0 1 0 0 52:=P (by decide)
lemma pFM: M 1 2 2 0 0 0 0 1 0 0 56:=P (by decide)
lemma pFN: M 2 2 1 0 0 0 2 1 0 0 58:=R (by decide)
lemma pFO: M 1 2 2 0 0 0 0 1 0 0 59:=P (by decide)
lemma pFP: Aug 3 3 6 0 6 10 1:=B 1 0 pbq pbq
lemma pFQ: Aug 3 6 6 0 10 3 10:=let a:=T 2 0 pcb pdP;D 10 0 a pFP
lemma pFR: Aug 6 6 6 0 2 17 17:=W 2 0 pmr pmr
lemma pFS: M 11 9 9 0 36 5 48 1 0 0 52:=let a:=I 8 0 0 pFL (N 1 1 0 52 (U pqY));let b:=I 0 0 0 pFM (N 1 1 0 56 pj);let c:=J 0 0 0 b (N 1 0 2 56 (U (V pt)));let d:=I 0 0 0 pFO (N 1 1 0 59 pj);let e:=K 2 0 0 pFN d;let f:=J 0 0 0 e (N 1 0 2 58 (U peX));let g:=K 2 0 0 c f;let h:=I 10 0 0 g (N 1 2 0 56 pmx);let i:=K 8 0 0 a h;let j:=J 0 0 0 i (N 1 0 4 52 (U pzN));let k:=C 3 0 pqz pFQ;let l:=A 3 0 pqz k;let m:=A 3 0 pqz l;let n:=B 2 0 pmr pFR;let o:=B 25 0 m n;I 36 0 0 j (N 1 5 0 52 o)
lemma pFT: M 2 4 1 0 0 1 2 1 0 0 61:=R (by decide)
lemma pFU: M 2 2 1 0 0 0 2 1 0 0 62:=R (by decide)
lemma pFV: M 1 2 2 0 0 0 0 1 0 0 63:=P (by decide)
lemma pFW: M 1 2 2 0 0 0 0 1 0 0 65:=P (by decide)
lemma pFX: M 2 2 1 0 0 0 2 1 0 0 67:=R (by decide)
lemma pFY: M 1 2 2 0 0 0 0 1 0 0 68:=P (by decide)
lemma pFZ: M 2 2 2 0 0 0 2 1 0 0 68:=I 0 0 0 pFY (N 1 1 0 68 pj)
lemma pGa: Aug 1 3 5 0 3 4 0:=matrix_leaf (by decide)
lemma pGb: Aug 3 5 5 1 13 2 3:=F 2 1 pGa pbh
lemma pGc: Aug 5 5 6 2 3 7 12:=B 12 1 pnO pGb
lemma pGd: M 5 9 9 5 24 3 15 1 0 0 61:=let a:=I 0 0 0 pFV (N 1 1 0 63 pj);let b:=K 2 0 0 pFU a;let c:=J 0 0 0 b (N 1 0 2 62 (U peX));let d:=K 2 0 0 pFT c;let e:=I 5 0 1 d (N 1 2 0 61 pE);let f:=I 0 0 0 pFW (N 1 1 0 65 pj);let g:=J 0 0 0 f (N 1 0 2 65 (U (V pt)));let h:=K 2 0 0 pFX pFZ;let i:=J 0 0 0 h (N 1 0 2 67 (U peX));let j:=K 2 0 0 g i;let k:=I 9 0 1 j (N 1 2 0 65 pbh);let l:=K 4 1 1 e k;J 3 2 3 l (N 1 0 4 61 (U psY))
lemma pGe: Aug 3 4 6 0 2 12 3:=D 3 0 pdr pdr
lemma pGf: Aug 4 5 6 0 17 2 7:=E 2 0 pks pGe
lemma pGg: Aug 4 6 7 0 22 11 2:=C 2 0 pks pGf
lemma pGh: Aug 1 9 11 0 45 6 0:=matrix_leaf (by decide)
lemma pGi: Aug 2 9 11 0 45 1 9:=A 9 0 pBI pyN
lemma pGj: Aug 1 3 6 0 12 0 1:=matrix_leaf (by decide)
lemma pGk: Aug 3 6 6 0 2 5 12:=C 12 0 pGj ply
lemma pGl: Aug 3 6 9 0 3 18 5:=D 5 0 pkQ pGk
lemma pGm: Aug 3 6 9 3 0 10 6:=let a:=C 4 2 pgv pnE;let b:=C 6 3 phW a;A 6 3 phW b
lemma pGn: Aug 6 6 9 3 0 19 17:=let a:=G 11 0 pkR pzc;X 0 0 3 a pGm
lemma pGo: Aug 9 11 13 10 3 45 35:=let a:=D 0 3 pep psP;let b:=C 1 4 pzZ a;let c:=A 0 5 pzZ b;let d:=C 0 6 pyT c;let e:=A 0 6 pyT d;let f:=C 0 6 pyR e;let g:=A 0 6 pyR f;let h:=C 0 6 pyP g;let i:=A 0 6 pyP h;let j:=A 0 6 pyP i;let k:=E 0 3 pGl pGn;let l:=B 36 3 pBy k;let m:=F 41 4 pGi l;C 35 4 j m
lemma pGp: M 11 18 18 21 117 0 72 1 0 0 52:=let a:=C 0 4 pxr pjF;let b:=A 0 4 pxr a;let c:=C 0 4 pyb b;let d:=A 0 4 pyb c;let e:=A 0 4 pyb d;let f:=A 0 4 pyb e;let g:=C 1 1 pBF pqt;let h:=B 21 0 g pGg;let i:=C 2 1 pBC h;let j:=C 22 2 f i;let k:=I 18 5 6 pGd (N 1 5 0 61 j);let l:=K 37 0 11 pFS k;let m:=A 35 10 pGi pGo;let n:=A 35 10 pGi m;let o:=A 35 10 pGh n;J 0 11 10 l (N 1 0 9 52 (U o))
lemma pGq: Aug 2 2 12 0 2 10 2:=A 2 0 pa pFt
lemma pGr: Aug 2 5 6 1 5 3 4:=A 4 1 pxk pgr
lemma pGs: Aug 2 6 7 1 7 6 3:=D 3 1 pyB pGr
lemma pGt: Aug 2 7 7 1 7 4 6:=C 6 1 pAd pGs
lemma pGu: Aug 2 7 8 1 7 5 6:=A 6 1 pAd pGt
lemma pGv: Aug 2 12 17 1 17 16 9:=let a:=D 5 1 pEZ pGu;let b:=C 8 1 pBI a;let c:=A 8 1 pBI b;let d:=D 7 1 pFs c;let e:=C 10 1 pDC d;let f:=A 10 1 pDC e;let g:=D 9 1 pGq f;let h:=G 9 1 pGq g;G 9 1 pGq h
lemma pGw: Aug 1 2 12 0 4 10 0:=matrix_leaf (by decide)
lemma pGx: Aug 2 2 6 1 4 4 0:=Z 0 0 1 (V pb) (U peI)
lemma pGy: Aug 2 2 8 1 5 6 0:=G 0 1 pb pGx
lemma pGz: Aug 2 2 10 1 6 8 0:=G 0 1 pb pGy
lemma pGA: Aug 2 2 12 1 7 10 0:=G 0 1 pb pGz
lemma pGB: Aug 2 2 8 0 3 5 2:=A 2 0 pa pCu
lemma pGC: Aug 2 6 8 1 19 6 1:=A 1 1 pxO pyD
lemma pGD: Aug 2 8 10 2 29 7 1:=let a:=D 5 1 pGy pGC;C 1 2 pGB a
lemma pGE: Aug 2 10 10 2 40 1 7:=C 7 2 pDc pGD
lemma pGF: Aug 2 12 12 2 12 8 10:=let a:=D 7 2 pFt pFg;C 10 2 pAC a
lemma pGG: Aug 2 3 6 2 3 2 1:=A 1 2 pac pdM
lemma pGH: Aug 2 3 12 2 3 8 1:=let a:=A 1 2 pac pGG;let b:=A 1 2 pac a;let c:=A 1 2 pac b;let d:=A 1 2 pac c;let e:=A 1 2 pac d;A 1 2 pac e
lemma pGI: Aug 1 3 12 0 12 8 0:=matrix_leaf (by decide)
lemma pGJ: Aug 3 3 6 0 5 7 3:=A 3 0 pbp pcj
lemma pGK: Aug 3 3 8 0 5 11 3:=let a:=A 3 0 pbp pGJ;A 3 0 pbp a
lemma pGL: Aug 1 3 5 0 5 0 2:=matrix_leaf (by decide)
lemma pGM: Aug 3 5 6 0 10 6 5:=A 5 0 pGL ptx
lemma pGN: Aug 3 12 14 2 84 13 3:=let a:=A 3 0 pbp pGK;let b:=A 3 0 pbp a;let c:=A 3 0 pbp b;let d:=C 6 0 pxY pGM;let e:=A 6 0 pxY d;let f:=A 6 0 pxY e;let g:=C 5 0 pGK f;let h:=C 9 0 pxV g;let i:=A 9 0 pxV h;let j:=A 9 0 pxV i;let k:=C 5 0 c j;let l:=C 12 0 pGI k;C 3 0 pGH l
lemma pGO: Aug 2 2 8 1 1 6 1:=A 1 1 pa pFv
lemma pGP: Aug 2 2 9 1 1 7 1:=A 1 1 pa pGO
lemma pGQ: Aug 2 2 10 1 1 8 1:=A 1 1 pa pGP
lemma pGR: Aug 2 2 11 1 1 9 1:=A 1 1 pa pGQ
lemma pGS: Aug 2 7 8 2 4 6 4:=D 4 1 pFv pBC
lemma pGT: Aug 2 8 8 2 4 5 6:=C 6 2 pAI pGS
lemma pGU: Aug 2 8 9 2 4 6 6:=A 6 2 pAI pGT
lemma pGV: Aug 2 10 11 2 5 8 8:=let a:=D 6 2 pAE pGU;let b:=C 8 2 pAH a;A 8 2 pAH b
lemma pGW: Aug 2 12 12 3 6 8 9:=let a:=D 7 2 pGR pGV;C 9 3 pAC a
lemma pGX: Aug 1 2 11 0 4 9 0:=matrix_leaf (by decide)
lemma pGY: Aug 1 2 11 0 8 7 0:=matrix_leaf (by decide)
lemma pGZ: Aug 1 2 10 0 4 8 0:=matrix_leaf (by decide)
lemma pHa: Aug 2 6 6 2 6 2 4:=C 4 2 pyU pxC
lemma pHb: Aug 2 2 9 0 3 6 2:=A 2 0 pa pGB
lemma pHc: Aug 2 2 10 0 3 7 2:=A 2 0 pa pHb
lemma pHd: Aug 2 2 9 0 3 15 0:=A 0 0 pj pDr
lemma pHe: Aug 2 6 6 1 9 2 5:=C 5 1 pyU pCB
lemma pHf: Aug 2 6 7 1 12 2 5:=A 5 1 pyU pHe
lemma pHg: Aug 2 9 9 2 0 7 7:=let a:=C 6 2 pAI pAj;let b:=A 6 2 pAI a;C 7 2 pBI b
lemma pHh: Aug 2 9 10 2 0 8 7:=A 7 2 pBI pHg
lemma pHi: Aug 2 10 10 2 0 8 8:=C 8 2 pAH pHh
lemma pHj: Aug 2 10 10 0 55 0 9:=let a:=A 0 0 pyG pyM;C 9 0 pDc a
lemma pHk: Aug 2 5 10 0 25 2 4:=let a:=A 4 0 pxr pvJ;A 4 0 pxr a
lemma pHl: Aug 4 5 10 0 25 2 9:=X 25 0 0 pwf pHk
lemma pHm: Aug 5 6 10 0 2 25 14:=E 25 0 pwf pHl
lemma pHn: Aug 5 8 10 0 2 25 19:=F 25 0 pwf pHm
lemma pHo: Aug 5 5 8 0 1 15 15:=A 15 0 phI pvj
lemma pHp: Aug 12 12 12 6 3 55 69:=let a:=A 4 2 pyU pHa;let b:=D 1 2 piC a;let c:=C 5 3 pAR b;let d:=C 1 3 pxZ c;let e:=C 5 3 pEG d;let f:=C 1 3 pEF e;let g:=C 5 3 pFl f;let h:=C 1 3 pGZ g;let i:=C 5 3 pGY h;let j:=C 1 3 pGX i;let k:=C 5 3 pFk j;let l:=C 2 1 pCu pHf;let m:=C 7 1 pAR l;let n:=A 7 1 pAR m;let o:=C 2 1 pHd n;let p:=C 7 1 pFl o;let q:=C 2 1 pHc p;let r:=D 15 0 pHo pHo;let s:=E 2 0 pHn r;let t:=B 55 0 pHj s;let u:=B 0 0 pHi t;let v:=B 50 2 q u;B 69 3 k v
lemma pHq: Aug 12 16 17 17 95 1 81:=let a:=C 0 2 pEW pGE;let b:=D 7 3 pGA a;let c:=C 0 4 pGw b;let d:=A 0 4 pGw c;let e:=A 0 4 pGw d;let f:=A 0 4 pGw e;let g:=A 10 2 pAC pGF;let h:=A 10 2 pAC g;let i:=A 10 2 pAC h;let j:=L 0 6 pGW pHp;let k:=C 75 9 pGN j;let l:=C 1 11 i k;C 81 13 f l
lemma pHr: Aug 1 18 24 0 216 0 9:=matrix_leaf (by decide)
lemma pHs: Aug 2 3 8 2 4 6 0:=G 0 1 pp pxX
lemma pHt: Aug 2 3 18 2 21 8 0:=let a:=G 0 2 pc pHs;let b:=A 0 2 pai a;let c:=A 0 2 pai b;let d:=A 0 2 pai c;let e:=A 0 2 pai d;let f:=A 0 2 pai e;let g:=A 0 2 pai f;let h:=A 0 2 pai g;A 0 2 pai h
lemma pHu: Aug 2 3 6 1 9 3 0:=A 0 0 pA pdx
lemma pHv: Aug 2 3 16 1 19 13 0:=let a:=A 0 1 pc pHu;let b:=A 0 1 pc a;let c:=A 0 1 pc b;let d:=A 0 1 pc c;A 0 1 pc d
lemma pHw: Aug 2 3 11 1 6 6 2:=let a:=A 2 1 pac pjb;let b:=A 2 1 pac a;let c:=A 2 1 pac b;let d:=A 2 1 pac c;A 2 1 pac d
lemma pHx: Aug 2 3 13 1 6 8 2:=let a:=A 2 1 pac pHw;A 2 1 pac a
lemma pHy: Aug 2 3 15 1 6 10 2:=let a:=A 2 1 pac pHx;A 2 1 pac a
lemma pHz: Aug 2 3 9 1 6 7 1:=let a:=G 1 1 pc pxX;A 1 1 pai a
lemma pHA: Aug 2 3 13 2 3 9 1:=A 1 2 pac pGH
lemma pHB: Aug 2 3 6 1 3 3 2:=A 2 1 pac pbW
lemma pHC: Aug 2 3 10 1 3 7 2:=let a:=A 2 1 pac pHB;let b:=A 2 1 pac a;let c:=A 2 1 pac b;A 2 1 pac c
lemma pHD: Aug 3 3 8 0 2 14 3:=let a:=A 3 0 pbp pBF;A 3 0 pbp a
lemma pHE: Aug 3 4 7 0 15 8 1:=C 1 0 pcA pgJ
lemma pHF: Aug 3 14 15 4 91 3 13:=let a:=A 1 1 pai pHz;let b:=A 1 1 pai a;let c:=A 1 1 pai b;let d:=A 1 1 pai c;let e:=A 1 1 pai d;let f:=A 1 0 pbq pwo;let g:=A 1 0 pbq f;let h:=A 2 0 pai pqA;let i:=A 2 0 pai h;let j:=A 2 0 pai i;let k:=A 2 0 pai j;let l:=D 8 0 pHE pHE;let m:=C 2 0 pHD l;let n:=C 11 0 k m;let o:=C 3 0 pHC n;let p:=C 13 1 g o;let q:=C 2 1 pHA p;C 13 3 e q
lemma pHG: Aug 3 17 18 8 125 15 0:=let a:=A 1 2 pac pjc;let b:=A 1 2 pac a;let c:=A 1 2 pac b;let d:=A 1 2 pac c;let e:=A 1 2 pac d;let f:=A 1 2 pac e;let g:=A 1 2 pac f;let h:=A 1 2 pac g;let i:=A 1 2 pac h;let j:=C 2 4 pHy pHF;let k:=C 14 5 pHv j;C 0 6 i k
lemma pHH: Aug 3 18 19 10 133 0 13:=C 13 8 pHt pHG
lemma pHI: Aug 1 2 18 0 10 13 0:=matrix_leaf (by decide)
lemma pHJ: Aug 1 2 17 0 10 12 0:=matrix_leaf (by decide)
lemma pHK: Aug 1 2 16 0 10 11 0:=matrix_leaf (by decide)
lemma pHL: Aug 1 2 15 0 10 10 0:=matrix_leaf (by decide)
lemma pHM: Aug 1 2 14 0 10 9 0:=matrix_leaf (by decide)
lemma pHN: Aug 1 2 13 0 10 8 0:=matrix_leaf (by decide)
lemma pHO: Aug 1 2 12 0 10 7 0:=matrix_leaf (by decide)
lemma pHP: Aug 1 2 11 0 10 6 0:=matrix_leaf (by decide)
lemma pHQ: Aug 1 2 10 1 9 0 0:=matrix_leaf (by decide)
lemma pHR: Aug 2 12 12 10 24 0 0:=let a:=A 0 2 pa phO;let b:=A 0 2 pa a;let c:=A 0 2 pa b;let d:=A 0 2 pa c;let e:=D 2 3 pFv pAb;let f:=C 3 4 pFm e;let g:=A 2 5 pFm f;let h:=D 0 6 d g;let i:=C 1 8 pHQ h;let j:=A 0 9 pHQ i;let k:=C 0 10 pHP j;let l:=A 0 10 pHP k;C 0 10 pHO l
lemma pHS: Aug 2 18 19 10 157 0 0:=let a:=A 0 10 pHO pHR;let b:=C 0 10 pHN a;let c:=A 0 10 pHN b;let d:=C 0 10 pHM c;let e:=A 0 10 pHM d;let f:=C 0 10 pHL e;let g:=A 0 10 pHL f;let h:=C 0 10 pHK g;let i:=A 0 10 pHK h;let j:=C 0 10 pHJ i;let k:=A 0 10 pHJ j;let l:=C 0 10 pHI k;A 0 10 pHI l
lemma pHT: Aug 2 18 21 10 183 0 0:=let a:=A 0 10 pHI pHS;A 0 10 pHI a
lemma pHU: Aug 1 2 17 0 8 13 0:=matrix_leaf (by decide)
lemma pHV: Aug 1 2 16 0 8 12 0:=matrix_leaf (by decide)
lemma pHW: Aug 1 2 15 0 8 11 0:=matrix_leaf (by decide)
lemma pHX: Aug 1 2 14 0 8 10 0:=matrix_leaf (by decide)
lemma pHY: Aug 1 2 13 0 8 9 0:=matrix_leaf (by decide)
lemma pHZ: Aug 2 10 10 8 10 0 2:=let a:=A 3 3 pyU pAa;let b:=D 1 3 pCX a;let c:=C 3 4 pFm b;let d:=A 2 5 pFm c;let e:=D 0 6 pEV d;C 2 7 pHQ e
lemma pIa: Aug 2 16 17 8 124 2 0:=let a:=C 0 8 pFl pHZ;let b:=C 2 8 pHP a;let c:=C 0 8 pGY b;let d:=C 2 8 pHO c;let e:=C 0 8 pFk d;let f:=C 2 8 pHN e;let g:=C 0 8 pHY f;let h:=C 2 8 pHM g;let i:=C 0 8 pHX h;let j:=C 2 8 pHL i;let k:=C 0 8 pHW j;let l:=C 2 8 pHK k;C 0 8 pHV l
lemma pIb: Aug 2 9 10 4 0 6 5:=let a:=C 4 3 pFm pDE;let b:=A 4 4 pAI a;let c:=C 5 4 pBI b;A 5 4 pBI c
lemma pIc: Aug 2 11 12 5 0 7 6:=let a:=C 5 4 pHQ pIb;let b:=A 5 5 pAH a;let c:=C 6 5 pDC b;A 6 5 pDC c
lemma pId: Aug 4 6 6 0 15 1 13:=X 15 0 0 pyX pDW
lemma pIe: Aug 4 6 10 0 23 23 1:=C 1 0 ppo pId
lemma pIf: Aug 3 6 9 0 2 17 6:=A 6 0 pzw pvY
lemma pIg: Aug 1 11 11 0 66 0 5:=matrix_leaf (by decide)
lemma pIh: Aug 2 4 9 0 10 13 0:=A 0 0 pcC pAs
lemma pIi: Aug 2 4 10 0 14 13 0:=A 0 0 pcR pIh
lemma pIj: Aug 2 4 11 0 18 13 0:=A 0 0 pcR pIi
lemma pIk: Aug 2 4 9 0 2 8 4:=A 4 0 pit pBN
lemma pIl: Aug 4 11 11 0 66 2 18:=let a:=C 2 0 pIk pAv;C 18 0 pIj a
lemma pIm: Aug 6 11 11 0 66 2 28:=let a:=X 66 0 0 pIg pIl;X 66 0 0 pIg a
lemma pIn: Aug 6 15 16 0 132 40 3:=let a:=A 6 0 pxB pkM;let b:=A 6 0 pxB a;let c:=A 6 0 pxB b;let d:=A 6 0 pxB c;let e:=A 6 0 pxB d;let f:=A 6 0 pxB e;let g:=A 6 0 pxB f;let h:=A 1 0 pot pIe;let i:=A 6 0 pzw pIf;let j:=A 6 0 pzw i;let k:=C 2 0 j pIm;let l:=C 34 0 h k;C 3 0 g l
lemma pIo: Aug 5 5 9 0 1 17 15:=A 15 0 phI pHo
lemma pIp: Aug 1 5 10 0 30 0 2:=matrix_leaf (by decide)
lemma pIq: Aug 5 9 10 0 2 30 17:=D 17 0 pIo pIo
lemma pIr: Aug 1 11 11 0 55 0 6:=matrix_leaf (by decide)
lemma pIs: Aug 1 6 11 0 33 0 3:=matrix_leaf (by decide)
lemma pIt: Aug 1 6 10 0 0 10 0:=matrix_leaf (by decide)
lemma pIu: Aug 2 6 9 0 27 9 0:=A 0 0 pyH pyK
lemma pIv: Aug 1 6 8 0 0 8 0:=matrix_leaf (by decide)
lemma pIw: Aug 1 6 8 0 0 0 6:=matrix_leaf (by decide)
lemma pIx: Aug 1 6 6 0 0 0 6:=matrix_leaf (by decide)
lemma pIy: Aug 2 6 6 0 21 0 5:=C 5 0 pxP pnf
lemma pIz: Aug 4 6 6 0 21 0 10:=B 10 0 pnq pzU
lemma pIA: Aug 6 6 6 0 0 15 21:=B 21 0 pIy pIz
lemma pIB: Aug 6 8 10 0 36 33 0:=let a:=O 0 0 pIx pIA;let b:=A 0 0 pIx a;let c:=C 27 0 pyZ b;let d:=C 0 0 pIw c;A 0 0 pIv d
lemma pIC: Aug 6 10 11 0 55 33 0:=let a:=A 0 0 pyH pIu;let b:=C 33 0 a pIB;C 0 0 pIt b
lemma pID: Aug 7 11 11 0 55 3 39:=let a:=C 33 0 pIs pIC;X 55 0 0 pIr a
lemma pIE: Aug 11 15 16 0 132 76 3:=let a:=A 15 0 phI pIo;let b:=A 15 0 phI a;let c:=C 30 0 pIp pIq;let d:=A 30 0 pIp c;let e:=D 21 0 b d;let f:=X 55 0 0 pIr pID;let g:=X 55 0 0 pIr f;let h:=X 55 0 0 pIr g;let i:=E 55 0 pIr h;let j:=C 55 0 pIr i;let k:=A 55 0 pIr j;let l:=A 55 0 pIr k;let m:=A 55 0 pIr l;B 3 0 e m
lemma pIF: Aug 18 18 19 22 0 121 148:=let a:=C 2 8 pHJ pIa;let b:=C 0 8 pHU a;let c:=C 2 8 pHI b;let d:=C 6 5 pCV pIc;let e:=A 6 6 pAC d;let f:=C 7 6 pDB e;let g:=A 7 6 pDB f;let h:=C 8 6 pDA g;let i:=A 8 6 pDA h;let j:=C 9 6 pDz i;let k:=A 9 6 pDz j;let l:=A 9 6 pDz k;let m:=B 132 0 pIn pIE;let n:=C 0 0 l m;let o:=B 119 6 pHG n;B 148 14 c o
lemma pIG: Aug 18 24 30 66 0 160 150:=let a:=A 11 10 pHt pHH;let b:=A 9 12 pHt a;let c:=C 111 22 pHH pIF;let d:=C 151 32 pHT c;let e:=A 141 42 pHT d;let f:=C 97 52 b e;let g:=C 150 66 pHr f;let h:=A 150 66 pHr g;let i:=A 150 66 pHr h;let j:=A 150 66 pHr i;let k:=A 150 66 pHr j;let l:=A 150 66 pHr k;A 150 66 pHr l
lemma pIH: M 47 18 70 233 321 0 184 1 0 0 0:=let a:=I 95 26 8 pyk pzp;let b:=K 151 34 16 a pBd;let c:=K 42 0 6 pBv (N 1 23 0 8 (U (V pBG)));let d:=J 0 6 6 c (N 1 23 9 0 (U pBQ));let e:=K 42 0 6 pCh (N 1 35 0 8 (U (V pBG)));let f:=J 0 6 6 e (N 1 35 9 0 (U pBQ));let g:=I 111 12 12 d f;let h:=C 135 9 pCJ pEj;let i:=A 131 13 pCJ h;let j:=A 127 17 pCJ i;let k:=K 171 24 21 g (N 1 23 0 17 (U (V j)));let l:=I 188 50 45 b k;let m:=C 0 17 pGv pHq;let n:=C 90 18 pAB m;let o:=I 99 21 18 pGp (N 1 11 0 52 n);let p:=K 129 33 39 pFK o;let q:=A 150 66 pHr pIG;let r:=A 150 66 pHr q;let s:=A 150 66 pHr r;let t:=A 150 66 pHr s;let u:=A 150 66 pHr t;let v:=I 133 72 66 p (N 1 23 0 35 (U u));K 184 95 138 l v
lemma pII: M 2 2 1 0 0 0 2 1 47 0 0:=R (by decide)
lemma pIJ: M 2 2 1 0 0 0 2 1 47 0 1:=R (by decide)
lemma pIK: M 3 2 1 0 0 0 3 1 49 0 0:=R (by decide)
lemma pIL: M 3 2 1 0 0 0 3 1 49 0 1:=R (by decide)
lemma pIM: Aug 5 5 6 3 4 8 8:=B 8 2 pls ptz
lemma pIN: M 3 2 1 0 0 0 3 1 52 0 0:=R (by decide)
lemma pIO: M 3 2 1 0 0 0 3 1 52 0 1:=R (by decide)
lemma pIP: M 3 2 1 0 0 0 3 1 55 0 0:=R (by decide)
lemma pIQ: M 3 2 1 0 0 0 3 1 55 0 1:=R (by decide)
lemma pIR: M 11 9 8 5 22 6 43 1 47 0 0:=let a:=K 2 0 0 pII pIJ;let b:=K 2 0 0 a (N 1 47 0 2 (U pk));let c:=J 0 0 0 b (N 1 47 2 0 (U pL));let d:=K 3 0 0 pIK pIL;let e:=K 3 0 0 d (N 1 49 0 2 (U (V pB)));let f:=J 3 0 0 e (N 1 49 2 0 (U pv));let g:=I 6 0 0 c f;let h:=K 6 0 1 g (N 1 47 0 4 (U (V pam)));let i:=A 7 3 pls pIM;let j:=J 4 1 4 h (N 1 47 4 0 (U i));let k:=K 3 0 0 pIN pIO;let l:=J 0 0 0 k (N 1 52 2 0 (U (V pdd)));let m:=K 6 0 0 l (N 1 52 0 2 (U (V (U pde))));let n:=K 3 0 0 pIP pIQ;let o:=J 0 0 0 n (N 1 55 2 0 (U (V pdd)));let p:=K 6 0 0 o (N 1 55 0 2 (U (V (U pde))));let q:=I 2 0 0 m p;let r:=K 12 0 0 q (N 1 52 0 4 (U (V pGe)));let s:=J 2 0 0 r (N 1 52 3 0 (U pwa));I 22 5 0 j s
lemma pIS: Aug 2 4 6 0 9 0 5:=G 5 0 pP pcD
lemma pIT: Aug 4 7 8 0 3 12 16:=F 12 0 pnu pnx
lemma pIU: Aug 4 8 9 0 3 21 12:=C 12 0 pnu pIT
lemma pIV: Aug 2 7 7 1 14 2 6:=C 6 1 pAd pyD
lemma pIW: Aug 2 9 11 1 47 2 6:=let a:=C 2 1 pyz pIV;let b:=C 6 1 pyx a;A 6 1 pyx b
lemma pIX: Aug 3 6 9 0 27 12 1:=C 1 0 pkR pkS
lemma pIY: Aug 5 6 9 0 27 21 1:=X 27 0 0 pIu pIX
lemma pIZ: Aug 3 6 8 0 2 11 9:=A 9 0 phW pmr
lemma pJa: M 11 18 16 14 112 0 82 1 47 0 0:=let a:=A 12 0 pnu pIU;let b:=A 21 1 pzl pzn;let c:=E 1 2 a b;let d:=K 41 5 2 pIR (N 1 47 0 8 (U (V (U c))));let e:=A 6 2 pEG pwc;let f:=A 6 2 pEG e;let g:=A 0 2 pdq pgx;let h:=C 18 0 g pIY;let i:=B 2 0 pIZ pwa;let j:=C 27 0 pIu i;let k:=B 39 0 h j;let l:=C 44 3 pIW k;let m:=A 42 4 f l;let n:=A 41 6 pIW m;J 0 7 7 d (N 1 47 9 0 (U n))
lemma pJb: M 3 2 1 0 0 0 3 1 58 0 0:=R (by decide)
lemma pJc: M 3 2 1 0 0 0 3 1 58 0 1:=R (by decide)
lemma pJd: M 3 2 1 0 0 0 3 1 61 0 0:=R (by decide)
lemma pJe: M 3 2 1 0 0 0 3 1 61 0 1:=R (by decide)
lemma pJf: Aug 1 5 6 0 18 0 2:=matrix_leaf (by decide)
lemma pJg: Aug 5 5 6 0 0 18 10:=C 10 0 phb pzK
lemma pJh: Aug 5 6 6 0 0 12 18:=C 18 0 pJf pJg
lemma pJi: Aug 5 6 7 0 0 14 18:=A 18 0 pJf pJh
lemma pJj: Aug 5 6 8 0 0 16 18:=A 18 0 pJf pJi
lemma pJk: M 3 2 1 0 0 0 3 1 64 0 0:=R (by decide)
lemma pJl: M 3 2 1 0 0 0 3 1 64 0 1:=R (by decide)
lemma pJm: M 1 2 4 0 2 2 0 1 67 0 0:=P (by decide)
lemma pJn: M 2 2 1 0 0 0 2 1 68 0 0:=R (by decide)
lemma pJo: M 2 2 1 0 0 0 2 1 68 0 1:=R (by decide)
lemma pJp: Aug 1 5 6 0 15 3 0:=matrix_leaf (by decide)
lemma pJq: Aug 5 6 6 2 0 12 13:=B 13 2 plv pqc
lemma pJr: Aug 5 6 8 2 6 12 13:=A 13 2 pJp pqd
lemma pJs: M 12 9 8 4 26 4 48 1 58 0 0:=let a:=K 3 0 0 pJb pJc;let b:=K 3 0 0 a (N 1 58 0 2 (U (V pr)));let c:=J 0 0 0 b (N 1 58 2 0 (U peP));let d:=K 3 0 0 pJd pJe;let e:=K 3 0 0 d (N 1 61 0 2 (U (V pr)));let f:=J 0 0 0 e (N 1 61 2 0 (U peP));let g:=I 6 0 0 c f;let h:=K 12 0 0 g (N 1 58 0 4 (U (V ppy)));let i:=J 0 0 0 h (N 1 58 4 0 (U pJj));let j:=K 3 0 0 pJk pJl;let k:=K 3 0 0 j (N 1 64 0 2 (U (V pB)));let l:=J 3 0 0 k (N 1 64 2 0 (U pv));let m:=K 2 0 0 pJn pJo;let n:=K 2 0 0 m (N 1 68 0 2 (U pk));let o:=I 2 0 0 pJm n;let p:=J 2 0 0 o (N 1 67 2 0 (U pd));let q:=I 6 0 0 l p;let r:=A 8 1 plV pcV;let s:=K 5 0 2 q (N 1 64 0 4 (U (V r)));let t:=J 4 2 2 s (N 1 64 4 0 (U pJr));I 26 0 4 i t
lemma pJt: Aug 1 8 9 0 32 5 0:=matrix_leaf (by decide)
lemma pJu: Aug 1 8 8 0 8 0 7:=matrix_leaf (by decide)
lemma pJv: Aug 1 7 8 0 21 5 0:=matrix_leaf (by decide)
lemma pJw: Aug 2 6 7 1 19 2 3:=let a:=C 2 1 pfE pdY;let b:=C 3 1 pyb a;A 3 1 pyb b
lemma pJx: Aug 5 5 6 2 10 12 2:=B 2 1 phF phF
lemma pJy: Aug 5 6 7 2 18 3 10:=B 10 2 pDV pJx
lemma pJz: Aug 6 7 7 3 5 13 17:=B 17 2 pJw pJy
lemma pJA: Aug 8 9 10 4 38 4 28:=let a:=B 4 3 pGt pJz;let b:=B 17 4 pJv a;let c:=B 28 4 pAZ b;let d:=O 4 4 pJu c;let e:=C 28 4 pJt d;A 28 4 pJt e
lemma pJB: Aug 2 9 10 1 41 1 7:=let a:=C 7 1 pEG pww;A 7 1 pEG a
lemma pJC: Aug 2 9 12 1 51 1 7:=let a:=A 7 1 pEG pJB;A 7 1 pEG a
lemma pJD: Aug 1 9 10 0 40 0 5:=matrix_leaf (by decide)
lemma pJE: Aug 2 4 5 2 2 2 2:=A 2 2 pit pm
lemma pJF: Aug 2 4 6 3 2 2 1:=A 1 2 pAe pJE
lemma pJG: Aug 2 4 8 3 4 3 1:=let a:=A 1 3 pit pJF;A 1 3 piu a
lemma pJH: Aug 2 4 9 3 4 4 1:=A 1 3 pit pJG
lemma pJI: Aug 2 4 13 3 8 6 1:=let a:=A 1 3 pit pJH;let b:=A 1 3 piu a;let c:=A 1 3 pit b;A 1 3 piu c
lemma pJJ: Aug 2 4 16 3 10 8 1:=let a:=A 1 3 pit pJI;let b:=A 1 3 piu a;A 1 3 pit b
lemma pJK: Aug 1 4 16 0 20 11 0:=matrix_leaf (by decide)
lemma pJL: Aug 2 4 6 1 4 3 3:=A 3 1 pit pdY
lemma pJM: Aug 2 4 10 1 8 5 3:=let a:=A 3 1 piu pJL;let b:=A 3 1 pit a;let c:=A 3 1 piu b;A 3 1 pit c
lemma pJN: Aug 2 4 12 1 10 6 3:=let a:=A 3 1 piu pJM;A 3 1 pit a
lemma pJO: Aug 2 4 15 1 12 8 3:=let a:=A 3 1 piu pJN;let b:=A 3 1 pit a;A 3 1 pit b
lemma pJP: Aug 1 4 14 0 16 10 0:=matrix_leaf (by decide)
lemma pJQ: Aug 1 4 13 0 13 0 3:=matrix_leaf (by decide)
lemma pJR: Aug 2 4 6 1 5 4 2:=D 2 1 pI py
lemma pJS: Aug 2 4 10 0 10 15 0:=A 0 0 pcC pIh
lemma pJT: Aug 1 4 10 0 10 0 3:=matrix_leaf (by decide)
lemma pJU: Aug 1 4 6 0 4 5 0:=matrix_leaf (by decide)
lemma pJV: Aug 4 4 6 1 3 15 2:=C 2 0 py ptl
lemma pJW: Aug 4 12 13 9 80 4 1:=let a:=G 1 1 pl pJR;let b:=G 1 2 px a;let c:=G 1 2 px b;let d:=A 0 0 pcC pJS;let e:=D 1 1 pl py;let f:=G 0 2 pl e;let g:=E 3 1 pJU pJV;let h:=C 3 1 pJU g;let i:=C 2 1 pkK h;let j:=C 3 1 f i;let k:=A 0 4 pJG j;let l:=C 3 7 pJS k;let m:=A 3 7 pJT l;let n:=C 3 7 d m;C 1 7 c n
lemma pJX: Aug 8 8 14 0 1 55 32:=let a:=A 32 0 pAZ pEf;let b:=A 32 0 pAZ a;let c:=A 32 0 pAZ b;A 32 0 pAZ c
lemma pJY: Aug 7 7 8 0 1 31 21:=let a:=X 21 0 0 pmV pEN;let b:=E 21 0 pmV a;C 21 0 pmV b
lemma pJZ: Aug 7 7 9 0 1 35 21:=A 21 0 pmV pJY
lemma pKa: Aug 7 9 9 0 36 2 33:=X 36 0 0 pzP pzX
lemma pKb: Aug 9 9 10 0 2 48 36:=let a:=X 36 0 0 pzP pKa;let b:=E 36 0 pzP a;C 36 0 pzP b
lemma pKc: Aug 17 18 18 16 132 0 136:=let a:=A 1 3 pit pJJ;let b:=C 4 9 pJQ pJW;let c:=A 4 9 pJQ b;let d:=C 7 9 pJP c;let e:=A 7 9 pJP d;let f:=C 3 9 pJO e;let g:=C 10 10 pJK f;let h:=A 10 10 pJK g;let i:=C 0 10 a h;let j:=A 11 3 pDA pDG;let k:=A 11 3 pDA j;let l:=B 1 0 pJX pJX;let m:=D 35 0 pJZ pJZ;let n:=A 36 0 pzP pKb;let o:=A 36 0 pzP n;let p:=A 36 0 pzP o;let q:=A 36 0 pzP p;let r:=B 2 0 m q;let s:=B 110 0 l r;let t:=C 0 0 k s;B 136 3 i t
lemma pKd: M 23 18 34 58 216 0 142 1 47 0 0:=let a:=A 28 4 pJt pJA;let b:=A 28 4 pJt a;let c:=K 44 4 4 pJs (N 1 58 0 8 (U (V (U b))));let d:=B 37 4 pJB pJA;let e:=C 35 5 pJD d;let f:=A 35 5 pJD e;let g:=C 46 5 pJC f;let h:=A 45 6 pJC g;let i:=A 44 7 pJC h;let j:=J 0 8 8 c (N 1 58 9 0 (U i));let k:=I 96 14 16 pJa j;let l:=B 128 16 pCJ pKc;let m:=A 124 20 pCJ l;let n:=A 120 24 pCJ m;K 142 30 28 k (N 1 47 0 16 (U (V n)))
lemma pKe: M 2 2 1 0 0 0 2 1 70 0 0:=R (by decide)
lemma pKf: M 2 2 1 0 0 0 2 1 70 0 1:=R (by decide)
lemma pKg: M 2 2 1 0 0 0 2 1 72 0 0:=R (by decide)
lemma pKh: M 2 2 1 0 0 0 2 1 72 0 1:=R (by decide)
lemma pKi: M 2 2 1 0 0 0 2 1 74 0 0:=R (by decide)
lemma pKj: M 2 2 1 0 0 0 2 1 74 0 1:=R (by decide)
lemma pKk: M 2 2 1 0 0 0 2 1 76 0 0:=R (by decide)
lemma pKl: M 2 2 1 0 0 0 2 1 76 0 1:=R (by decide)
lemma pKm: M 2 2 1 0 0 0 2 1 78 0 0:=R (by decide)
lemma pKn: M 2 2 1 0 0 0 2 1 78 0 1:=R (by decide)
lemma pKo: M 2 2 1 0 0 0 2 1 80 0 0:=R (by decide)
lemma pKp: M 2 2 1 0 0 0 2 1 80 0 1:=R (by decide)
lemma pKq: M 8 8 8 0 28 2 32 1 74 0 0:=let a:=K 2 0 0 pKi pKj;let b:=K 2 0 0 a (N 1 74 0 2 (U pk));let c:=J 0 0 0 b (N 1 74 2 0 (U pL));let d:=K 2 0 0 pKk pKl;let e:=K 2 0 0 d (N 1 76 0 2 (U pk));let f:=J 0 0 0 e (N 1 76 2 0 (U pL));let g:=I 6 0 0 c f;let h:=K 8 0 0 g (N 1 74 0 4 (U pgC));let i:=J 1 0 0 h (N 1 74 4 0 (U pqZ));let j:=K 2 0 0 pKm pKn;let k:=K 2 0 0 j (N 1 78 0 2 (U pk));let l:=J 0 0 0 k (N 1 78 2 0 (U pL));let m:=K 2 0 0 pKo pKp;let n:=K 2 0 0 m (N 1 80 0 2 (U pk));let o:=J 0 0 0 n (N 1 80 2 0 (U pL));let p:=I 6 0 0 l o;let q:=K 8 0 0 p (N 1 78 0 4 (U pgC));let r:=J 1 0 0 q (N 1 78 4 0 (U pqZ));I 28 0 0 i r
lemma pKr: Aug 1 6 8 0 24 4 0:=matrix_leaf (by decide)
lemma pKs: Aug 2 6 6 1 0 5 5:=C 5 1 pxB pnU
lemma pKt: Aug 2 6 7 1 0 6 5:=A 5 1 pxB pKs
lemma pKu: Aug 6 6 6 0 1 17 18:=B 18 0 pnW pob
lemma pKv: Aug 6 8 8 1 30 0 23:=let a:=B 0 0 pKt pwt;C 23 1 pKr a
lemma pKw: Aug 1 2 9 0 2 8 0:=matrix_leaf (by decide)
lemma pKx: Aug 2 4 10 0 18 11 0:=A 0 0 pcR pAt
lemma pKy: Aug 2 4 8 1 0 7 3:=A 3 1 pit pmT
lemma pKz: Aug 4 6 8 0 25 14 1:=B 1 0 pot pql
lemma pKA: Aug 4 8 10 1 41 17 0:=C 0 0 pKy pra
lemma pKB: Aug 4 10 10 1 52 0 17:=C 17 1 pKx pKA
lemma pKC: Aug 2 10 10 0 45 0 11:=let a:=A 0 0 pyG pzj;D 11 0 pDc a
lemma pKD: Aug 10 10 10 0 2 45 53:=let a:=E 2 0 poG pHn;E 45 0 pKC a
lemma pKE: Aug 10 12 16 3 2 68 61:=let a:=C 0 2 pKw pwc;let b:=C 6 2 pFl a;let c:=A 6 2 pFl b;let d:=A 6 2 pFl c;let e:=A 17 1 pKx pKB;let f:=C 45 0 pKC pKD;let g:=C 63 0 e f;A 61 1 d g
lemma pKF: M 12 18 16 5 125 0 107 1 70 0 0:=let a:=K 2 0 0 pKe pKf;let b:=K 2 0 0 a (N 1 70 0 2 (U pk));let c:=J 0 0 0 b (N 1 70 2 0 (U pL));let d:=K 2 0 0 pKg pKh;let e:=K 2 0 0 d (N 1 72 0 2 (U pk));let f:=J 0 0 0 e (N 1 72 2 0 (U pL));let g:=I 6 0 0 c f;let h:=K 8 0 0 g (N 1 70 0 4 (U pgC));let i:=J 1 0 0 h (N 1 70 4 0 (U pqZ));let j:=I 28 0 0 i pKq;let k:=B 29 1 pKv pKv;let l:=K 46 0 2 j (N 1 70 0 8 (U (V k)));J 0 2 3 l (N 1 70 8 0 (U pKE))
lemma pKG: M 3 2 1 0 0 0 3 1 82 0 0:=R (by decide)
lemma pKH: M 3 2 1 0 0 0 3 1 82 0 1:=R (by decide)
lemma pKI: M 3 2 1 0 0 0 3 1 85 0 0:=R (by decide)
lemma pKJ: M 3 2 1 0 0 0 3 1 85 0 1:=R (by decide)
lemma pKK: Aug 4 6 8 0 0 16 12:=let a:=A 12 0 pxS pmE;A 12 0 pxS a
lemma pKL: M 3 2 1 0 0 0 3 1 88 0 0:=R (by decide)
lemma pKM: M 3 2 1 0 0 0 3 1 88 0 1:=R (by decide)
lemma pKN: M 3 2 1 0 0 0 3 1 91 0 0:=R (by decide)
lemma pKO: M 3 2 1 0 0 0 3 1 91 0 1:=R (by decide)
lemma pKP: M 12 8 8 0 30 0 48 1 82 0 0:=let a:=K 3 0 0 pKG pKH;let b:=K 3 0 0 a (N 1 82 0 2 (U (V pr)));let c:=J 0 0 0 b (N 1 82 2 0 (U peP));let d:=K 3 0 0 pKI pKJ;let e:=K 3 0 0 d (N 1 85 0 2 (U (V pr)));let f:=J 0 0 0 e (N 1 85 2 0 (U peP));let g:=I 6 0 0 c f;let h:=K 12 0 0 g (N 1 82 0 4 (U (V ppy)));let i:=J 0 0 0 h (N 1 82 4 0 (U pKK));let j:=K 3 0 0 pKL pKM;let k:=K 3 0 0 j (N 1 88 0 2 (U (V pr)));let l:=J 0 0 0 k (N 1 88 2 0 (U peP));let m:=K 3 0 0 pKN pKO;let n:=K 3 0 0 m (N 1 91 0 2 (U (V pr)));let o:=J 0 0 0 n (N 1 91 2 0 (U peP));let p:=I 6 0 0 l o;let q:=K 12 0 0 p (N 1 88 0 4 (U (V ppy)));let r:=J 0 0 0 q (N 1 88 4 0 (U pKK));I 30 0 0 i r
lemma pKQ: Aug 4 7 8 0 3 20 9:=let a:=C 15 0 pEQ psh;let b:=C 9 0 pIS a;F 20 0 pBx b
lemma pKR: Aug 1 18 18 0 144 0 10:=matrix_leaf (by decide)
lemma pKS: Aug 1 2 17 0 2 16 0:=matrix_leaf (by decide)
lemma pKT: Aug 1 2 16 0 2 15 0:=matrix_leaf (by decide)
lemma pKU: Aug 2 2 13 0 2 11 2:=A 2 0 pa pGq
lemma pKV: Aug 2 2 14 0 2 12 2:=A 2 0 pa pKU
lemma pKW: Aug 2 2 15 0 2 13 2:=A 2 0 pa pKV
lemma pKX: Aug 2 15 16 2 104 14 0:=let a:=A 10 2 pCA pFx;let b:=C 0 2 pKU a;let c:=C 12 2 pCs b;let d:=A 12 2 pCs c;C 0 2 pKW d
lemma pKY: Aug 1 16 18 0 128 10 0:=matrix_leaf (by decide)
lemma pKZ: Aug 1 16 17 0 16 16 0:=matrix_leaf (by decide)
lemma pLa: Aug 1 16 17 0 128 9 0:=matrix_leaf (by decide)
lemma pLb: Aug 1 16 16 0 16 0 15:=matrix_leaf (by decide)
lemma pLc: Aug 1 16 16 0 128 0 8:=matrix_leaf (by decide)
lemma pLd: Aug 1 14 15 0 14 14 0:=matrix_leaf (by decide)
lemma pLe: Aug 1 14 15 0 112 7 0:=matrix_leaf (by decide)
lemma pLf: Aug 1 14 14 0 14 0 13:=matrix_leaf (by decide)
lemma pLg: Aug 2 4 6 1 11 4 0:=C 0 1 px poV
lemma pLh: Aug 2 6 6 1 18 0 4:=C 4 1 pxP pLg
lemma pLi: Aug 2 14 14 1 98 0 12:=let a:=C 0 1 pnX pLh;let b:=C 6 1 pyw a;let c:=C 0 1 pAD b;let d:=C 8 1 pDc c;let e:=C 0 1 pAF d;let f:=C 10 1 pDd e;let g:=C 0 1 pDR f;C 12 1 pDe g
lemma pLj: Aug 1 12 14 0 72 8 0:=matrix_leaf (by decide)
lemma pLk: Aug 1 12 13 0 13 0 11:=matrix_leaf (by decide)
lemma pLl: Aug 1 3 12 0 3 11 0:=matrix_leaf (by decide)
lemma pLm: Aug 1 3 12 0 21 5 0:=matrix_leaf (by decide)
lemma pLn: Aug 1 3 11 0 3 10 0:=matrix_leaf (by decide)
lemma pLo: Aug 1 3 11 0 21 4 0:=matrix_leaf (by decide)
lemma pLp: Aug 2 3 5 2 0 3 1:=A 1 2 pac pqu
lemma pLq: Aug 2 3 10 3 0 7 0:=let a:=A 0 2 pbX pLp;let b:=A 0 3 pac a;let c:=A 0 3 pac b;let d:=A 0 3 pac c;A 0 3 pac d
lemma pLr: Aug 1 3 9 0 18 3 0:=matrix_leaf (by decide)
lemma pLs: Aug 3 3 8 0 3 5 6:=A 6 0 pbZ pjn
lemma pLt: Aug 1 3 6 0 12 2 0:=matrix_leaf (by decide)
lemma pLu: Aug 3 5 6 0 6 12 2:=B 2 0 pin pin
lemma pLv: Aug 3 9 10 0 21 3 18:=let a:=C 12 0 pGj pLu;let b:=A 12 0 pLt a;let c:=A 12 0 pLt b;let d:=C 3 0 pLs c;let e:=C 18 0 pLr d;A 18 0 pLr e
lemma pLw: Aug 3 11 11 3 32 0 18:=let a:=C 0 0 pLq pLv;C 18 3 pLo a
lemma pLx: Aug 1 10 12 0 10 11 0:=matrix_leaf (by decide)
lemma pLy: Aug 1 10 12 0 70 5 0:=matrix_leaf (by decide)
lemma pLz: Aug 1 10 11 0 10 10 0:=matrix_leaf (by decide)
lemma pLA: Aug 1 10 11 0 70 4 0:=matrix_leaf (by decide)
lemma pLB: Aug 1 10 10 0 10 0 9:=matrix_leaf (by decide)
lemma pLC: Aug 2 4 6 1 15 2 0:=A 0 0 pgD pgX
lemma pLD: Aug 2 10 10 1 60 0 6:=let a:=C 2 1 pyy pLC;let b:=C 0 1 pnX a;let c:=C 4 1 pzf b;let d:=C 0 1 pAD c;C 6 1 pDM d
lemma pLE: Aug 1 8 10 0 24 7 0:=matrix_leaf (by decide)
lemma pLF: Aug 1 8 9 0 9 0 7:=matrix_leaf (by decide)
lemma pLG: Aug 1 4 6 0 18 0 1:=matrix_leaf (by decide)
lemma pLH: Aug 4 5 6 0 6 18 1:=F 18 0 pLG pFD
lemma pLI: Aug 2 5 6 0 5 4 5:=A 5 0 pxk pcg
lemma pLJ: Aug 1 5 7 1 24 0 0:=matrix_leaf (by decide)
lemma pLK: Aug 2 5 6 3 0 3 2:=A 2 2 pxs pAg
lemma pLL: Aug 1 5 5 0 20 0 1:=matrix_leaf (by decide)
lemma pLM: Aug 2 5 5 0 20 1 1:=W 20 0 pLL pLL
lemma pLN: Aug 3 5 5 0 20 1 2:=X 20 0 0 pLL pLM
lemma pLO: Aug 5 5 6 0 3 3 20:=let a:=W 20 0 pLL pLN;let b:=B 20 0 pLL a;S 20 0 pLL b
lemma pLP: Aug 8 9 10 9 45 15 0:=let a:=E 1 2 pge pge;let b:=A 2 4 pav a;let c:=A 2 4 pav b;let d:=C 18 0 pLG pLH;let e:=A 18 0 pLG d;let f:=A 18 0 pLG e;let g:=C 0 0 c f;let h:=C 0 0 pLK pLO;let i:=C 21 3 pLJ h;let j:=A 20 4 pLJ i;let k:=C 0 5 pnC j;let l:=B 8 5 g k;C 0 9 pLF l
lemma pLQ: Aug 12 14 14 13 86 0 59:=let a:=C 0 3 pLn pLw;let b:=C 18 3 pLm a;let c:=C 0 3 pLl b;let d:=C 15 9 pLE pLP;let e:=B 51 9 pLD d;let f:=B 0 10 pLB e;let g:=C 60 10 pLA f;let h:=C 0 10 pLz g;let i:=C 60 10 pLy h;let j:=C 0 10 pLx i;let k:=B 48 10 c j;let l:=C 0 13 pLk k;C 59 13 pLj l
lemma pLR: Aug 18 18 18 18 0 126 146:=let a:=C 14 2 pCm pKX;let b:=C 0 2 pKT a;let c:=C 14 2 pCk b;let d:=C 0 2 pKS c;let e:=C 14 2 pCi d;let f:=B 85 13 pLi pLQ;let g:=B 0 14 pLf f;let h:=C 98 14 pLe g;let i:=C 0 14 pLd h;let j:=B 90 14 pKX i;let k:=B 112 16 pLc j;let l:=O 0 16 pLb k;let m:=B 112 16 pLa l;let n:=C 0 16 pKZ m;let o:=C 112 16 pKY n;B 146 16 e o
lemma pLS: M 24 18 34 28 246 0 196 1 70 0 0:=let a:=E 3 0 pIT pKQ;let b:=B 32 0 pAZ a;let c:=C 28 0 pAV b;let d:=A 27 1 pAV c;let e:=K 46 0 2 pKP (N 1 82 0 8 (U (V d)));let f:=J 0 2 3 e (N 1 82 8 0 (U pKE));let g:=I 120 5 5 pKF f;let h:=C 126 18 pKR pLR;let i:=A 126 18 pKR h;let j:=A 126 18 pKR i;let k:=A 126 18 pKR j;let l:=A 126 18 pKR k;let m:=A 126 18 pKR l;K 196 10 18 g (N 1 70 0 16 (U (V m)))
lemma pLT: Aug 1 2 16 1 15 0 0:=matrix_leaf (by decide)
lemma pLU: Aug 2 2 15 1 6 8 1:=A 1 1 pa piO
lemma pLV: Aug 1 2 14 1 13 0 0:=matrix_leaf (by decide)
lemma pLW: Aug 2 6 7 2 3 4 4:=A 4 2 pxB pxD
lemma pLX: Aug 2 7 8 3 4 5 3:=D 3 2 pFv pLW
lemma pLY: Aug 2 8 8 3 4 4 5:=C 5 3 pAI pLX
lemma pLZ: Aug 2 8 9 3 8 4 5:=A 5 3 pAR pLY
lemma pMa: Aug 2 9 10 4 10 6 3:=D 3 3 pEV pLZ
lemma pMb: Aug 2 11 12 5 24 7 2:=let a:=C 6 4 pAQ pMa;let b:=A 6 4 pAQ a;D 2 4 pCW b
lemma pMc: Aug 2 13 14 6 42 8 1:=let a:=C 7 5 pCA pMb;let b:=A 7 5 pCA a;D 1 5 piN b
lemma pMd: Aug 2 18 23 10 140 0 6:=let a:=C 7 6 pLV pMc;let b:=A 6 7 pLV a;let c:=D 0 8 pLU b;let d:=C 6 9 pLT c;let e:=C 0 10 pHK d;let f:=C 6 10 pCk e;let g:=C 0 10 pHJ f;let h:=C 6 10 pCi g;let i:=A 6 10 pCi h;let j:=A 6 10 pCi i;let k:=A 6 10 pCi j;let l:=A 6 10 pCi k;A 6 10 pCi l
lemma pMe: Aug 2 18 34 10 250 0 6:=let a:=A 6 10 pCi pMd;let b:=A 6 10 pCi a;let c:=A 6 10 pCi b;let d:=A 6 10 pCi c;let e:=A 6 10 pCi d;let f:=A 6 10 pCi e;let g:=A 6 10 pCi f;let h:=A 6 10 pCi g;let i:=A 6 10 pCi h;let j:=A 6 10 pCi i;A 6 10 pCi j
lemma pMf: Aug 2 18 36 10 270 0 6:=let a:=A 6 10 pCi pMe;A 6 10 pCi a
lemma pMg: Aug 1 4 18 0 24 12 0:=matrix_leaf (by decide)
lemma pMh: Aug 2 4 7 2 7 5 0:=A 0 1 pl pau
lemma pMi: Aug 2 4 13 2 13 11 0:=let a:=G 0 2 pf pMh;let b:=G 0 2 pf a;G 0 2 pf b
lemma pMj: Aug 2 4 6 1 6 5 1:=D 1 1 pf pW
lemma pMk: Aug 2 4 15 2 19 11 0:=let a:=A 0 2 pdw pMi;A 0 2 pdw a
lemma pMl: Aug 1 4 14 0 20 9 0:=matrix_leaf (by decide)
lemma pMm: Aug 2 4 10 2 13 4 1:=let a:=G 2 1 pI peg;let b:=G 1 1 pl a;G 1 2 pI b
lemma pMn: Aug 2 4 8 1 8 7 1:=G 1 1 pf pMj
lemma pMo: Aug 2 4 10 1 10 9 1:=G 1 1 pf pMn
lemma pMp: Aug 2 4 9 1 9 8 1:=let a:=G 1 1 pf pau;G 1 1 pf a
lemma pMq: Aug 2 4 12 1 18 8 1:=let a:=A 1 1 pdw pMp;let b:=A 1 1 pdw a;A 1 1 pdw b
lemma pMr: Aug 1 4 10 0 16 6 0:=matrix_leaf (by decide)
lemma pMs: Aug 1 4 8 0 12 5 0:=matrix_leaf (by decide)
lemma pMt: Aug 4 14 14 17 44 3 4:=let a:=G 1 2 pI pMm;let b:=G 1 2 pI a;let c:=A 1 1 pdw pMo;let d:=A 1 1 pdw c;let e:=A 1 2 pAe poI;let f:=A 1 3 piu e;let g:=A 1 3 piu f;let h:=A 1 3 piu g;let i:=C 4 8 h pdm;let j:=C 5 11 pMr i;let k:=C 2 11 pMm j;let l:=C 5 13 pMq k;let m:=C 2 14 d l;C 4 15 b m
lemma pMu: Aug 4 17 18 23 89 1 0:=let a:=G 0 2 pf pMi;let b:=A 0 2 pdw a;let c:=A 0 2 pdw b;let d:=A 0 1 pl pMj;let e:=G 0 2 pf d;let f:=G 0 2 pf e;let g:=G 0 2 pf f;let h:=A 0 2 pdw g;let i:=A 0 2 pdw h;let j:=C 3 17 pMl pMt;let k:=C 2 17 pMk j;let l:=C 1 19 i k;C 0 21 c l
lemma pMv: Aug 4 18 30 23 245 0 1:=let a:=C 1 23 pMg pMu;let b:=A 1 23 pMg a;let c:=A 1 23 pMg b;let d:=A 1 23 pMg c;let e:=A 1 23 pMg d;let f:=A 1 23 pMg e;let g:=A 1 23 pMg f;let h:=A 1 23 pMg g;let i:=A 1 23 pMg h;let j:=A 1 23 pMg i;let k:=A 1 23 pMg j;let l:=A 1 23 pMg k;A 1 23 pMg l
lemma pMw: Aug 1 18 32 0 256 0 10:=matrix_leaf (by decide)
lemma pMx: Aug 1 8 18 0 64 10 0:=matrix_leaf (by decide)
lemma pMy: Aug 2 8 13 3 8 8 5:=let a:=A 5 3 pAI pLZ;let b:=A 5 3 pAI a;let c:=A 5 3 pAI b;A 5 3 pAI c
lemma pMz: Aug 2 8 15 3 8 10 5:=let a:=A 5 3 pAI pMy;A 5 3 pAI a
lemma pMA: Aug 1 8 16 0 56 9 0:=matrix_leaf (by decide)
lemma pMB: Aug 1 8 14 0 48 8 0:=matrix_leaf (by decide)
lemma pMC: Aug 1 8 12 0 40 7 0:=matrix_leaf (by decide)
lemma pMD: Aug 1 8 11 0 11 0 7:=matrix_leaf (by decide)
lemma pME: Aug 1 8 11 0 33 0 5:=matrix_leaf (by decide)
lemma pMF: Aug 2 4 6 0 8 5 2:=A 2 0 pdw pnA
lemma pMG: Aug 1 5 8 0 24 0 2:=matrix_leaf (by decide)
lemma pMH: Aug 1 3 5 0 9 2 0:=matrix_leaf (by decide)
lemma pMI: Aug 3 5 6 1 10 0 8:=A 8 1 pMH pmB
lemma pMJ: Aug 5 7 8 1 1 23 12:=C 12 0 prZ pvj
lemma pMK: Aug 5 8 8 1 1 14 23:=C 23 1 pMG pMJ
lemma pML: Aug 8 13 14 5 81 43 6:=let a:=D 6 1 pAD pFo;let b:=D 5 0 pxy pMF;let c:=D 3 0 pCt b;let d:=D 7 0 pya c;let e:=C 4 0 pxZ d;let f:=B 1 1 pES pMK;let g:=B 25 1 e f;let h:=C 4 1 a g;let i:=C 31 2 pME h;let j:=C 9 2 pMD i;let k:=C 38 2 pMC j;let l:=A 38 2 pMC k;C 6 2 pMy l
lemma pMM: Aug 8 18 22 11 187 0 53:=let a:=A 5 3 pAI pMz;let b:=A 5 3 pAI a;let c:=C 43 5 pMB pML;let d:=A 43 5 pMB c;let e:=C 3 5 pMz d;let f:=C 48 8 pMA e;let g:=A 48 8 pMA f;let h:=C 0 8 b g;let i:=C 53 11 pMx h;let j:=A 53 11 pMx i;let k:=A 53 11 pMx j;let l:=A 53 11 pMx k;A 53 11 pMx l
lemma pMN: Aug 1 18 24 0 192 0 10:=matrix_leaf (by decide)
lemma pMO: Aug 4 4 18 1 30 36 0:=let a:=B 1 0 phr pgC;let b:=A 1 0 pgC a;let c:=A 1 0 pgC b;A 0 0 pmS c
lemma pMP: Aug 2 4 9 1 4 6 3:=let a:=A 3 1 pit pJL;let b:=A 3 1 pit a;A 3 1 pit b
lemma pMQ: Aug 2 4 16 1 4 13 3:=let a:=A 3 1 pit pMP;let b:=A 3 1 pit a;let c:=A 3 1 pit b;let d:=A 3 1 pit c;let e:=A 3 1 pit d;let f:=A 3 1 pit e;A 3 1 pit f
lemma pMR: Aug 1 4 14 0 4 13 0:=matrix_leaf (by decide)
lemma pMS: Aug 2 4 6 0 15 3 1:=A 1 0 px pgX
lemma pMT: Aug 2 4 6 1 2 4 3:=A 3 1 pit pdq
lemma pMU: Aug 2 4 12 1 2 10 3:=let a:=A 3 1 pit pMT;let b:=A 3 1 pit a;let c:=A 3 1 pit b;let d:=A 3 1 pit c;let e:=A 3 1 pit d;A 3 1 pit e
lemma pMV: Aug 2 4 12 1 22 9 0:=let a:=C 0 0 pgD pdW;let b:=A 0 1 px a;let c:=A 0 1 px b;A 0 1 px c
lemma pMW: Aug 2 4 10 0 2 9 4:=A 4 0 pit pIk
lemma pMX: Aug 2 4 6 0 13 4 1:=C 1 0 px pdW
lemma pMY: Aug 4 14 15 3 99 24 1:=let a:=A 1 0 px pMS;let b:=A 1 0 px a;let c:=A 1 0 px b;let d:=A 1 0 px c;let e:=A 1 0 px pMX;let f:=A 1 0 px e;let g:=C 0 0 pKy ppF;let h:=C 18 1 f g;let i:=C 1 1 pMW h;let j:=C 21 1 pMV i;let k:=C 0 2 pMU j;let l:=C 24 3 d k;C 1 3 pMR l
lemma pMZ: Aug 4 4 18 1 32 34 0:=let a:=L 1 0 pgC pgC;let b:=A 1 0 pgC a;let c:=A 1 0 pgC b;A 0 0 pmS c
lemma pNa: Aug 2 4 8 0 22 3 1:=G 1 0 pdW pgX
lemma pNb: Aug 2 3 6 0 12 2 1:=Z 1 0 0 pca pca
lemma pNc: Aug 2 4 6 0 17 2 1:=F 2 0 pxO pNb
lemma pNd: Aug 2 4 12 1 26 7 0:=let a:=A 0 0 pgD pNc;let b:=A 0 1 px a;A 0 1 px b
lemma pNe: Aug 4 16 16 4 110 1 27:=let a:=A 0 1 px pLC;let b:=A 0 1 px a;let c:=A 0 1 px b;let d:=A 0 1 px c;let e:=A 0 1 px d;let f:=A 1 0 px pNa;let g:=A 1 0 px f;let h:=A 1 0 px g;let i:=B 1 0 pfu phr;let j:=A 0 0 pmS i;let k:=D 22 0 j pIe;let l:=C 1 1 pMW k;let m:=C 25 1 pNd l;let n:=C 0 2 pMU m;let o:=C 28 3 h n;let p:=C 1 3 pMR o;let q:=A 1 3 pMR p;C 27 3 e q
lemma pNf: Aug 2 4 11 1 0 10 3:=let a:=A 3 1 pit pKy;let b:=A 3 1 pit a;A 3 1 pit b
lemma pNg: Aug 2 8 10 0 28 13 0:=A 0 0 pyG pDt
lemma pNh: Aug 2 10 10 0 35 0 13:=D 13 0 pDM pNg
lemma pNi: Aug 2 12 12 0 66 0 13:=let a:=C 0 0 pDP pNh;let b:=A 0 0 pDP a;D 13 0 pDd b
lemma pNj: Aug 2 12 13 0 78 13 0:=C 0 0 pDm pNi
lemma pNk: Aug 2 5 6 0 17 4 1:=C 1 0 pdH pnH
lemma pNl: Aug 2 6 6 0 21 1 4:=C 4 0 pyb pNk
lemma pNm: Aug 2 10 10 0 55 1 8:=let a:=A 6 0 pyR pmc;let b:=C 1 0 pAE a;C 8 0 pFl b
lemma pNn: Aug 4 14 16 1 118 28 0:=let a:=A 3 1 pit pNf;let b:=A 3 1 pit a;let c:=A 3 1 pit b;let d:=A 0 0 pDm pNj;let e:=C 13 0 pDe d;let f:=A 8 0 pFl pNm;let g:=C 1 0 pAG f;let h:=C 10 0 pHO g;let i:=A 10 0 pHO h;let j:=C 1 0 pDS i;let k:=C 12 0 pCS j;let l:=X 105 0 0 e k;C 0 0 c l
lemma pNo: Aug 1 16 17 0 17 0 15:=matrix_leaf (by decide)
lemma pNp: Aug 1 3 16 0 3 15 0:=matrix_leaf (by decide)
lemma pNq: Aug 1 3 16 0 27 7 0:=matrix_leaf (by decide)
lemma pNr: Aug 1 3 15 0 3 14 0:=matrix_leaf (by decide)
lemma pNs: Aug 1 3 15 0 27 6 0:=matrix_leaf (by decide)
lemma pNt: Aug 1 3 14 0 3 13 0:=matrix_leaf (by decide)
lemma pNu: Aug 1 3 14 0 27 5 0:=matrix_leaf (by decide)
lemma pNv: Aug 2 3 12 3 0 9 0:=let a:=A 0 3 pac pLq;A 0 3 pac a
lemma pNw: Aug 1 3 12 0 24 4 0:=matrix_leaf (by decide)
lemma pNx: Aug 3 3 9 0 3 6 6:=A 6 0 pbZ pLs
lemma pNy: Aug 3 14 14 3 55 0 24:=let a:=A 0 3 pac pNv;let b:=A 6 0 pbZ pNx;let c:=A 6 0 pbZ b;let d:=A 18 0 pLr pLv;let e:=C 3 0 c d;let f:=C 24 0 pNw e;let g:=A 24 0 pNw f;let h:=C 0 0 a g;C 24 3 pNu h
lemma pNz: Aug 1 14 16 0 14 15 0:=matrix_leaf (by decide)
lemma pNA: Aug 1 14 16 0 126 7 0:=matrix_leaf (by decide)
lemma pNB: Aug 1 14 15 0 126 6 0:=matrix_leaf (by decide)
lemma pNC: Aug 2 12 14 1 95 10 0:=let a:=C 0 1 pAF pLD;let b:=C 8 1 pDj a;C 0 1 pDR b
lemma pND: Aug 1 12 14 0 60 9 0:=matrix_leaf (by decide)
lemma pNE: Aug 2 3 6 0 3 4 3:=A 3 0 pac pcf
lemma pNF: Aug 2 3 7 0 3 5 3:=A 3 0 pac pNE
lemma pNG: Aug 2 3 10 0 3 8 3:=let a:=A 3 0 pac pNF;let b:=A 3 0 pac a;A 3 0 pac b
lemma pNH: Aug 2 3 12 0 3 10 3:=let a:=A 3 0 pac pNG;A 3 0 pac a
lemma pNI: Aug 1 10 12 0 80 4 0:=matrix_leaf (by decide)
lemma pNJ: Aug 1 10 11 0 80 3 0:=matrix_leaf (by decide)
lemma pNK: Aug 2 2 5 1 0 4 1:=A 1 1 pa pgD
lemma pNL: Aug 1 6 6 0 30 0 1:=matrix_leaf (by decide)
lemma pNM: Aug 1 8 10 0 16 8 0:=matrix_leaf (by decide)
lemma pNN: Aug 2 8 8 4 4 3 4:=C 4 3 pFm pLX
lemma pNO: Aug 2 8 9 5 4 3 3:=A 3 4 pFm pNN
lemma pNP: Aug 1 8 8 0 48 0 2:=matrix_leaf (by decide)
lemma pNQ: Aug 1 7 8 0 7 7 0:=matrix_leaf (by decide)
lemma pNR: Aug 2 6 7 0 29 2 2:=let a:=A 2 0 pEt phH;let b:=C 2 0 pxO a;A 2 0 pxO b
lemma pNS: Aug 1 5 8 0 5 7 0:=matrix_leaf (by decide)
lemma pNT: Aug 8 10 10 9 62 0 7:=let a:=C 2 0 pyS pNR;let b:=A 2 0 pyS a;let c:=C 1 2 pAe pqu;let d:=A 0 3 pAe c;let e:=C 0 0 d pgZ;let f:=B 2 4 pLH e;let g:=F 1 4 pNS f;let h:=E 37 4 b g;let i:=E 3 4 pNQ h;let j:=O 44 4 pNP i;let k:=B 4 4 pJu j;let l:=B 0 4 pNO k;C 7 9 pNM l
lemma pNU: Aug 12 13 13 13 91 0 36:=let a:=A 18 3 pLo pLw;let b:=C 0 3 pNH a;let c:=A 1 1 pa pNK;let d:=W 30 0 pNL pNL;let e:=A 0 0 c d;let f:=C 2 1 pDr e;let g:=C 0 1 pAD f;let h:=C 4 1 pDn g;let i:=B 61 9 h pNT;let j:=B 0 10 pLB i;let k:=C 70 10 pNJ j;let l:=C 0 10 pLz k;let m:=C 70 10 pNI l;let n:=C 0 10 pLx m;B 36 10 b n
lemma pNV: Aug 16 17 17 17 136 0 96:=let a:=C 0 3 pNt pNy;let b:=C 24 3 pNs a;let c:=C 0 3 pNr b;let d:=C 24 3 pNq c;let e:=C 0 3 pNp d;let f:=C 10 1 pDL pNC;let g:=C 0 13 pLk pNU;let h:=C 47 13 pND g;let i:=B 99 13 f h;let j:=B 0 14 pLf i;let k:=C 112 14 pNB j;let l:=C 0 14 pLd k;let m:=C 112 14 pNA l;let n:=C 0 14 pNz m;B 96 14 e n
lemma pNW: Aug 18 20 20 20 0 141 163:=let a:=A 4 0 pit pMW;let b:=A 4 0 pit a;let c:=A 4 0 pit b;let d:=A 4 0 pit c;let e:=A 4 0 pit d;let f:=A 4 0 pit e;let g:=A 0 1 px pMV;let h:=A 0 1 px g;let i:=C 27 1 h pNn;let j:=C 0 2 f i;let k:=C 30 2 pMZ j;let l:=C 0 17 pNo pNV;let m:=C 111 17 pKY l;let n:=A 111 17 pKY m;let o:=A 111 17 pKY n;B 163 17 k o
lemma pNX: Aug 18 24 24 33 0 159 185:=let a:=A 0 1 px pLg;let b:=A 0 1 px a;let c:=A 0 1 px b;let d:=A 0 1 px c;let e:=A 0 1 px d;let f:=A 1 3 pMR pMY;let g:=C 23 3 e f;let h:=C 0 4 pMQ g;let i:=C 25 5 pMO h;let j:=A 24 6 pMO i;let k:=C 0 4 pMQ pNe;let l:=D 29 5 pMZ k;let m:=C 135 20 l pNW;C 185 26 j m
lemma pNY: Aug 18 32 32 44 0 212 254:=let a:=A 53 11 pMx pMM;let b:=A 53 11 pMx a;let c:=A 53 11 pMx b;let d:=A 53 11 pMx c;let e:=A 53 11 pMx d;let f:=A 53 11 pMx e;let g:=A 53 11 pMx f;let h:=A 53 11 pMx g;let i:=A 53 11 pMx h;let j:=A 53 11 pMx i;let k:=C 159 33 pMN pNX;let l:=A 159 33 pMN k;let m:=A 159 33 pMN l;let n:=A 159 33 pMN m;let o:=A 159 33 pMN n;let p:=A 159 33 pMN o;let q:=A 159 33 pMN p;let r:=A 159 33 pMN q;C 254 33 j r
lemma pNZ: Aug 18 36 43 107 0 285 173:=let a:=A 1 23 pMg pMv;let b:=A 1 23 pMg a;let c:=A 1 23 pMg b;let d:=A 1 23 pMg c;let e:=A 1 23 pMg d;let f:=C 212 44 pMw pNY;let g:=A 212 44 pMw f;let h:=A 212 44 pMw g;let i:=C 261 44 e h;let j:=C 203 67 pMf i;let k:=A 193 77 pMf j;let l:=A 183 87 pMf k;A 173 97 pMf l
lemma pOa: M 1 2 2 0 0 0 0 1 0 0 70:=P (by decide)
lemma pOb: M 2 2 2 0 0 0 2 1 0 0 70:=I 0 0 0 pOa (N 1 1 0 70 pj)
lemma pOc: M 1 2 2 0 0 0 0 1 0 0 72:=P (by decide)
lemma pOd: M 2 2 2 0 0 0 2 1 0 0 72:=I 0 0 0 pOc (N 1 1 0 72 pj)
lemma pOe: M 1 4 4 0 8 0 0 1 0 0 74:=P (by decide)
lemma pOf: Aug 3 5 5 2 6 1 6:=C 6 1 plr pmz
lemma pOg: Aug 5 5 5 0 2 8 15:=B 15 0 phI pAm
lemma pOh: Aug 1 6 7 0 18 4 0:=matrix_leaf (by decide)
lemma pOi: Aug 5 6 6 1 3 11 14:=B 14 1 plv pfB
lemma pOj: M 1 4 4 0 8 0 0 1 0 0 78:=P (by decide)
lemma pOk: M 1 2 2 0 0 0 0 1 0 0 82:=P (by decide)
lemma pOl: M 1 2 2 0 0 0 0 1 0 0 84:=P (by decide)
lemma pOm: Aug 5 5 7 0 0 21 10:=A 10 0 phb pJg
lemma pOn: Aug 5 5 8 0 0 24 10:=A 10 0 phb pOm
lemma pOo: M 11 9 16 6 69 5 34 1 0 0 70:=let a:=K 2 0 0 pOb pOd;let b:=J 0 0 0 a (N 1 0 2 70 (U pL));let c:=I 4 0 0 b (N 1 2 0 70 (V pcN));let d:=I 8 0 0 pOe (N 1 1 0 74 (U pqY));let e:=K 8 0 0 c d;let f:=J 3 0 2 e (N 1 0 4 70 (U puA));let g:=L 2 1 pBB pOi;let h:=B 16 2 pOh g;let i:=A 16 2 pOh h;let j:=C 1 2 pEs i;let k:=I 30 2 3 f (N 1 5 0 70 (V j));let l:=I 8 0 0 pOj (N 1 1 0 78 (U pqY));let m:=I 0 0 0 pOk (N 1 1 0 82 pj);let n:=I 0 0 0 pOl (N 1 1 0 84 pj);let o:=K 2 0 0 m n;let p:=J 0 0 0 o (N 1 0 2 82 (U pgU));let q:=I 8 0 0 p (N 1 2 0 82 pnv);let r:=K 8 0 0 l q;let s:=J 0 0 0 r (N 1 0 4 78 (U pOn));let t:=B 1 1 pER ppe;let u:=I 39 0 1 s (N 1 5 0 78 (V t));K 34 5 1 k u
lemma pOp: Aug 2 9 11 1 56 0 6:=let a:=C 4 1 pze pEK;let b:=C 0 1 pyd a;let c:=C 6 1 pyx b;A 6 1 pyx c
lemma pOq: Aug 3 3 6 0 5 11 1:=B 1 0 pcb pbq
lemma pOr: Aug 3 6 6 0 10 2 11:=D 11 0 pOq pOq
lemma pOs: Aug 2 6 6 0 24 1 3:=C 3 0 pyy pMS
lemma pOt: Aug 2 6 8 0 29 5 1:=C 1 0 pnX pOs
lemma pOu: Aug 9 11 16 5 6 48 52:=let a:=A 1 0 pbq pkU;let b:=A 10 0 pjy pOr;let c:=C 2 1 pNF b;let d:=A 2 1 pnk c;let e:=D 13 1 a d;let f:=C 5 0 pya pOt;let g:=C 2 0 pyQ f;let h:=B 1 1 pvT pMK;let i:=C 42 1 g h;let j:=B 30 1 e i;let k:=C 54 2 pOp j;let l:=A 53 3 pOp k;A 52 4 pOp l
lemma pOv: Aug 1 2 11 0 6 8 0:=matrix_leaf (by decide)
lemma pOw: Aug 1 2 10 0 6 7 0:=matrix_leaf (by decide)
lemma pOx: Aug 4 4 11 0 1 21 8:=let a:=A 8 0 pgI pwG;A 8 0 pgI a
lemma pOy: Aug 1 4 8 0 16 0 2:=matrix_leaf (by decide)
lemma pOz: Aug 4 11 12 0 3 24 21:=let a:=A 16 0 pOy poD;D 21 0 pOx a
lemma pOA: Aug 4 6 7 0 23 1 10:=C 10 0 pnq pns
lemma pOB: Aug 4 6 9 0 30 1 10:=A 10 0 pnq pOA
lemma pOC: Aug 4 9 10 0 47 18 1:=C 1 0 pwG pOB
lemma pOD: Aug 4 7 7 0 28 1 11:=X 28 0 0 plM plQ
lemma pOE: Aug 6 7 7 0 28 1 17:=X 28 0 0 plM plR
lemma pOF: Aug 11 14 16 2 102 88 2:=let a:=A 3 1 piu pkz;let b:=A 3 1 piu a;let c:=A 20 0 b pOz;let d:=C 18 0 pKx pOC;let e:=C 0 0 pNf d;let f:=C 25 0 pwf pwh;let g:=A 15 0 pHE pmY;let h:=B 28 0 plM pOE;let i:=A 28 0 plM h;let j:=A 28 0 plM i;let k:=A 28 0 plM j;let l:=C 29 0 g k;let m:=B 3 0 f l;let n:=B 68 0 e m;C 2 1 c n
lemma pOG: Aug 11 16 18 10 118 90 0:=let a:=D 8 2 pAG pGV;let b:=G 8 2 pAG a;let c:=G 8 2 pAG b;let d:=C 0 6 pyR pFn;let e:=C 2 6 pEG d;let f:=C 0 6 pyP e;let g:=C 2 6 pFl f;let h:=C 0 6 pOw g;let i:=C 2 6 pGY h;let j:=C 0 6 pOv i;let k:=A 0 6 pOv j;let l:=A 0 6 pOv k;let m:=A 0 6 pOv l;let n:=A 0 6 pOv m;let o:=C 82 2 n pOF;C 0 8 c o
lemma pOH: M 1 2 2 0 0 0 0 1 0 0 86:=P (by decide)
lemma pOI: M 1 2 2 0 0 0 0 1 0 0 88:=P (by decide)
lemma pOJ: M 1 2 2 0 0 0 0 1 0 0 90:=P (by decide)
lemma pOK: M 2 2 1 0 0 0 2 1 0 0 92:=R (by decide)
lemma pOL: M 1 2 2 0 0 0 0 1 0 0 93:=P (by decide)
lemma pOM: M 4 4 9 0 14 4 6 1 0 0 86:=let a:=I 0 0 0 pOH (N 1 1 0 86 pj);let b:=I 0 0 0 pOI (N 1 1 0 88 pj);let c:=K 2 0 0 a b;let d:=J 0 0 0 c (N 1 0 2 86 (U pL));let e:=I 4 0 0 d (N 1 2 0 86 (V pg));let f:=I 0 0 0 pOJ (N 1 1 0 90 pj);let g:=J 0 0 0 f (N 1 0 2 90 (U (V pt)));let h:=I 4 0 0 g (N 1 2 0 90 (V pgQ));let i:=I 0 0 0 pOL (N 1 1 0 93 pj);let j:=K 2 0 0 pOK i;let k:=J 0 0 0 j (N 1 0 2 92 (U peX));let l:=I 6 0 0 k (N 1 2 0 92 (V paR));let m:=K 6 0 0 h l;K 6 0 0 e m
lemma pON: Aug 1 6 7 0 7 0 5:=matrix_leaf (by decide)
lemma pOO: Aug 1 5 6 0 5 5 0:=matrix_leaf (by decide)
lemma pOP: Aug 2 5 6 1 17 3 0:=C 0 0 pNK pnH
lemma pOQ: Aug 1 4 5 0 4 4 0:=matrix_leaf (by decide)
lemma pOR: Aug 3 4 5 3 3 4 1:=C 1 3 pFH pvg
lemma pOS: Aug 4 5 5 3 11 1 3:=B 3 3 paw pOR
lemma pOT: M 1 2 2 0 0 0 0 1 0 0 95:=P (by decide)
lemma pOU: M 1 2 2 0 0 0 0 1 0 0 97:=P (by decide)
lemma pOV: M 1 2 2 0 0 0 0 1 0 0 99:=P (by decide)
lemma pOW: M 2 2 1 0 0 0 2 1 0 0 101:=R (by decide)
lemma pOX: M 1 2 2 0 0 0 0 1 0 0 102:=P (by decide)
lemma pOY: M 2 2 2 0 0 0 2 1 0 0 102:=I 0 0 0 pOX (N 1 1 0 102 pj)
lemma pOZ: Aug 5 5 9 1 4 25 7:=C 7 0 phB pOg
lemma pPa: M 5 9 9 2 33 3 17 1 0 0 95:=let a:=I 0 0 0 pOT (N 1 1 0 95 pj);let b:=I 0 0 0 pOU (N 1 1 0 97 pj);let c:=K 2 0 0 a b;let d:=J 0 0 0 c (N 1 0 2 95 (U pL));let e:=I 4 0 0 d (N 1 2 0 95 pdy);let f:=I 0 0 0 pOV (N 1 1 0 99 pj);let g:=J 0 0 0 f (N 1 0 2 99 (U pk));let h:=K 2 0 0 pOW pOY;let i:=J 0 0 0 h (N 1 0 2 101 (U pr));let j:=K 4 0 0 g i;let k:=I 4 0 1 j (N 1 2 0 99 pfg);let l:=K 10 0 1 e k;J 3 1 1 l (N 1 0 4 95 (U pOZ))
lemma pPb: M 10 9 18 11 56 11 30 1 0 0 86:=let a:=J 3 0 1 pOM (N 1 0 4 86 ppn);let b:=A 1 1 pxO pGC;let c:=C 1 3 pOQ pOS;let d:=B 14 3 pOP c;let e:=C 1 4 pOO d;let f:=B 10 4 pyD e;let g:=C 2 5 pON f;let h:=A 2 5 pON g;let i:=C 19 5 b h;let j:=I 25 1 6 a (N 1 4 0 86 i);let k:=A 1 1 pEt pyV;let l:=A 1 1 pEt k;let m:=A 1 1 pEt l;let n:=C 20 1 m pmv;let o:=I 31 2 2 pPa (N 1 5 0 95 n);K 30 7 4 j o
lemma pPc: Aug 2 9 10 1 37 3 6:=let a:=D 2 1 pCt pxA;let b:=D 6 1 pya a;let c:=C 3 1 pxZ b;C 6 1 pyx c
lemma pPd: Aug 2 9 10 5 33 1 1:=let a:=D 1 2 pep pJE;let b:=C 2 3 pzZ a;let c:=A 1 4 pzZ b;let d:=C 1 5 pyT c;let e:=A 1 5 pyT d;let f:=C 1 5 pyR e;let g:=A 1 5 pyR f;let h:=C 1 5 pyP g;A 1 5 pyP h
lemma pPe: Aug 2 7 8 1 0 7 6:=A 6 1 pAd prN
lemma pPf: Aug 9 10 16 10 8 59 28:=let a:=A 0 1 pc pna;let b:=A 0 1 pc a;let c:=Z 5 0 0 pgJ pgJ;let d:=A 4 0 pnN pll;let e:=D 1 1 c d;let f:=C 8 1 b e;let g:=B 0 0 pPe pJY;let h:=C 27 1 pBz g;let i:=A 27 1 pBz h;let j:=B 46 1 f i;let k:=C 34 3 pPc j;let l:=A 33 4 pPc k;A 28 5 pPd l
lemma pPg: Aug 2 12 18 1 117 14 0:=let a:=A 0 1 pDR pNC;A 0 1 pDR a
lemma pPh: Aug 2 12 13 2 0 11 10:=let a:=A 8 2 pAH pHi;let b:=C 9 2 pDC a;let c:=A 9 2 pDC b;let d:=C 10 2 pAC c;A 10 2 pAC d
lemma pPi: Aug 8 8 12 0 1 53 28:=A 28 0 pyL pEh
lemma pPj: Aug 8 12 16 0 106 56 1:=B 1 0 pPi pPi
lemma pPk: Aug 2 2 17 0 15 19 0:=A 0 0 pj pDJ
lemma pPl: Aug 2 2 18 0 15 21 0:=A 0 0 pj pPk
lemma pPm: Aug 2 2 12 1 8 9 0:=let a:=Z 0 0 1 (V pb) (U pGy);G 0 1 pb a
lemma pPn: Aug 2 2 14 1 10 10 0:=Z 0 0 1 (V pb) (U pPm)
lemma pPo: Aug 2 2 16 1 11 12 0:=G 0 1 pb pPn
lemma pPp: Aug 2 2 18 1 12 14 0:=G 0 1 pb pPo
lemma pPq: Aug 2 2 14 1 8 12 0:=G 0 1 pb pGA
lemma pPr: Aug 2 2 16 1 9 14 0:=G 0 1 pb pPq
lemma pPs: Aug 2 2 11 0 3 8 2:=A 2 0 pa pHc
lemma pPt: Aug 2 2 12 0 3 9 2:=A 2 0 pa pPs
lemma pPu: Aug 2 2 14 0 3 11 2:=let a:=A 2 0 pa pPt;A 2 0 pa a
lemma pPv: Aug 1 2 10 0 2 9 0:=matrix_leaf (by decide)
lemma pPw: Aug 1 2 9 1 8 0 0:=matrix_leaf (by decide)
lemma pPx: Aug 2 9 9 1 36 0 8:=C 8 0 pPw pyM
lemma pPy: Aug 2 9 10 2 36 0 7:=A 7 1 pPw pPx
lemma pPz: Aug 2 12 14 3 69 10 0:=let a:=C 0 2 pFs pPy;let b:=A 0 2 pPv a;let c:=D 8 2 pGA b;C 0 3 pPt c
lemma pPA: Aug 2 14 14 3 84 0 10:=C 10 3 pDe pPz
lemma pPB: Aug 2 14 16 3 95 12 0:=C 0 3 pPu pPA
lemma pPC: Aug 2 16 18 4 132 11 0:=let a:=D 11 3 pPr pPB;let b:=C 0 4 pCl a;A 0 4 pCl b
lemma pPD: Aug 2 18 18 4 153 0 11:=C 11 4 pPl pPC
lemma pPE: Aug 2 18 24 5 207 0 10:=let a:=G 10 4 pPp pPD;let b:=A 10 5 pPl a;A 10 5 pPl b
lemma pPF: Aug 2 2 17 0 17 17 0:=H 0 0 pj pDJ
lemma pPG: Aug 2 2 18 0 17 19 0:=A 0 0 pj pPF
lemma pPH: Aug 1 2 15 1 14 0 0:=matrix_leaf (by decide)
lemma pPI: Aug 2 10 11 0 35 15 0:=C 0 0 pDP pDu
lemma pPJ: Aug 2 14 15 0 105 15 0:=let a:=A 0 0 pDP pPI;let b:=D 15 0 pDj a;let c:=C 0 0 pDm b;let d:=A 0 0 pDm c;let e:=D 15 0 pDe d;C 0 0 pDh e
lemma pPK: Aug 2 15 15 1 105 0 14:=C 14 0 pPH pPJ
lemma pPL: Aug 2 18 24 2 210 0 15:=let a:=A 2 0 pa pKW;let b:=A 13 1 pPH pPK;let c:=C 0 2 a b;let d:=A 0 2 pKT c;let e:=C 15 2 pPG d;let f:=A 15 2 pPG e;let g:=A 15 2 pPG f;A 15 2 pPG g
lemma pPM: Aug 2 2 14 0 4 10 2:=A 2 0 pa pCz
lemma pPN: Aug 2 2 16 0 4 12 2:=let a:=A 2 0 pa pPM;A 2 0 pa a
lemma pPO: Aug 1 2 13 1 12 0 0:=matrix_leaf (by decide)
lemma pPP: Aug 2 13 13 1 78 0 12:=C 12 0 pPO pNj
lemma pPQ: Aug 2 15 16 4 90 0 11:=let a:=A 11 1 pPO pPP;let b:=C 0 2 pKV a;let c:=C 12 2 pPH b;A 11 3 pPH c
lemma pPR: Aug 2 2 18 1 10 16 0:=G 0 1 pb pPr
lemma pPS: Aug 2 2 16 1 10 13 0:=let a:=G 0 1 pb pPm;G 0 1 pb a
lemma pPT: Aug 2 2 12 1 4 7 1:=A 1 1 pa pCW
lemma pPU: Aug 2 16 18 7 137 4 0:=let a:=A 0 0 pj pDO;let b:=A 0 0 pj a;let c:=A 0 0 pj b;let d:=A 0 0 pj c;let e:=D 6 2 pGz pGD;let f:=C 1 3 pGZ e;let g:=A 1 3 pGZ f;let h:=C 5 3 pPm g;let i:=C 0 4 pPT h;let j:=D 5 5 pPn i;let k:=C 0 6 pCR j;let l:=A 0 6 pCR k;let m:=C 4 6 pPS l;C 0 7 d m
lemma pPV: Aug 2 2 15 0 3 12 2:=A 2 0 pa pPu
lemma pPW: Aug 2 2 16 0 3 13 2:=A 2 0 pa pPV
lemma pPX: Aug 2 16 16 3 112 0 12:=C 12 3 pDJ pPB
lemma pPY: Aug 2 2 13 1 4 8 1:=A 1 1 pa pPT
lemma pPZ: Aug 2 2 14 1 4 9 1:=A 1 1 pa pPY
lemma pQa: Aug 2 2 10 0 3 17 0:=A 0 0 pj pHd
lemma pQb: Aug 2 2 12 0 3 21 0:=let a:=A 0 0 pj pQa;A 0 0 pj a
lemma pQc: Aug 2 2 13 0 3 23 0:=A 0 0 pj pQb
lemma pQd: Aug 2 2 14 0 3 25 0:=A 0 0 pj pQc
lemma pQe: Aug 2 2 16 0 1 15 2:=A 2 0 pa pDU
lemma pQf: Aug 2 12 12 5 0 7 7:=C 7 5 pAC pIc
lemma pQg: Aug 2 4 12 0 22 13 0:=A 0 0 pcR pIj
lemma pQh: Aug 1 4 8 0 16 4 0:=matrix_leaf (by decide)
lemma pQi: Aug 4 10 12 0 62 22 1:=let a:=A 6 0 pcD pqX;let b:=C 16 0 pQh psb;let c:=A 16 0 pQh b;let d:=A 16 0 pQh c;C 1 0 a d
lemma pQj: Aug 4 12 12 0 75 1 22:=C 22 0 pQg pQi
lemma pQk: Aug 1 4 12 0 24 0 2:=matrix_leaf (by decide)
lemma pQl: Aug 14 16 16 0 120 4 115:=let a:=A 8 0 pgI pOx;let b:=A 8 0 pgI a;let c:=A 8 0 pgI b;let d:=A 22 0 pQg pQj;let e:=C 1 0 c d;let f:=C 24 0 pQk pOz;let g:=A 24 0 pQk f;let h:=A 24 0 pQk g;let i:=A 0 0 pyG pNg;let j:=A 0 0 pyG i;let k:=B 34 0 pra pra;let l:=C 28 0 pyL k;let m:=B 2 0 poD l;let n:=C 44 0 j m;let o:=B 75 0 pQj n;let p:=C 66 0 pNi o;let q:=B 3 0 h p;B 115 0 e q
lemma pQm: Aug 16 18 18 6 159 0 130:=let a:=C 11 1 pCA pAX;let b:=A 11 1 pCA a;let c:=C 0 1 pDS b;let d:=C 13 1 pCs c;let e:=A 13 1 pCs d;let f:=C 0 1 pDU e;let g:=C 15 1 pCm f;let h:=C 0 1 pQe g;let i:=A 7 5 pAC pQf;let j:=C 8 5 pDB i;let k:=A 8 5 pDB j;let l:=C 9 5 pDA k;let m:=A 9 5 pDA l;let n:=C 10 5 pDz m;let o:=A 10 5 pDz n;let p:=C 11 5 pDy o;let q:=E 120 0 pDZ pQl;let r:=B 0 0 p q;B 130 5 h r
lemma pQn: Aug 18 18 20 16 0 162 135:=let a:=C 1 2 pHc pGE;let b:=D 8 2 pGA a;let c:=C 1 3 pGw b;let d:=A 1 3 pGw c;let e:=D 7 3 pPn d;let f:=C 0 4 pPZ e;let g:=D 7 5 pPo f;let h:=C 0 6 pCN g;let i:=A 0 6 pCN h;let j:=C 6 6 pPp i;let k:=A 0 0 pj pQd;let l:=A 0 0 pj k;let m:=C 0 3 l pPX;let n:=C 12 3 pPl m;let o:=B 156 6 n pQm;C 135 9 j o
lemma pQo: Aug 18 22 24 37 0 175 140:=let a:=C 0 4 pPN pPQ;let b:=A 0 4 pCl a;let c:=C 13 4 pPG b;let d:=A 13 4 pPG c;let e:=A 13 4 pPG d;let f:=C 3 7 pPR pPU;let g:=A 2 8 pPR f;let h:=A 1 9 pPR g;let i:=C 0 3 pPW pPX;let j:=C 14 3 pPG i;let k:=A 14 3 pPG j;let l:=A 11 4 pPl pPD;let m:=C 158 16 l pQn;let n:=C 143 20 k m;let o:=C 162 23 h n;C 140 33 e o
lemma pQp: M 46 18 34 107 164 0 302 1 0 0 70:=let a:=J 0 6 5 pOo (N 1 0 9 70 (U pOu));let b:=I 107 11 10 a (N 1 11 0 70 (V pOG));let c:=A 27 10 pPc pPf;let d:=J 0 11 11 pPb (N 1 0 9 86 (U c));let e:=A 10 2 pAC pPh;let f:=A 10 2 pAC e;let g:=A 10 2 pAC f;let h:=B 106 0 pPj pPj;let i:=C 0 0 g h;let j:=C 115 2 pPg i;let k:=I 118 22 3 d (N 1 10 0 86 j);let l:=K 151 21 25 b k;let m:=C 170 37 pPE pQo;let n:=A 168 42 pPL m;let o:=A 163 44 pPE n;let p:=A 161 49 pPL o;let q:=A 156 51 pPE p;let r:=A 151 56 pPE q;I 164 46 61 l (N 1 22 0 70 (U r))
lemma pQq: M 1 4 4 0 8 0 0 1 0 0 104:=P (by decide)
lemma pQr: M 1 2 2 0 0 0 0 1 0 0 108:=P (by decide)
lemma pQs: M 2 2 1 0 0 0 2 1 0 0 110:=R (by decide)
lemma pQt: M 1 2 2 0 0 0 0 1 0 0 111:=P (by decide)
lemma pQu: Aug 3 9 9 0 36 1 14:=X 36 0 0 pzP pBJ
lemma pQv: Aug 4 9 9 0 36 1 19:=X 36 0 0 pzP pQu
lemma pQw: Aug 5 9 9 0 36 1 24:=X 36 0 0 pzP pQv
lemma pQx: M 1 4 4 0 8 0 0 1 0 0 113:=P (by decide)
lemma pQy: M 1 2 2 0 0 0 0 1 0 0 117:=P (by decide)
lemma pQz: M 2 2 1 0 0 1 0 1 0 0 119:=R (by decide)
lemma pQA: M 1 2 2 0 0 0 0 1 0 0 120:=P (by decide)
lemma pQB: Aug 4 5 6 2 10 0 9:=B 9 1 pcB pcB
lemma pQC: Aug 4 6 6 0 21 1 9:=X 21 0 0 pIy pNl
lemma pQD: Aug 6 6 6 0 1 14 21:=B 21 0 pIy pQC
lemma pQE: Aug 6 6 8 0 2 18 21:=A 21 0 pNl pQD
lemma pQF: M 10 9 9 3 30 2 44 1 0 0 113:=let a:=I 8 0 0 pQx (N 1 1 0 113 pnv);let b:=I 0 0 0 pQy (N 1 1 0 117 pj);let c:=J 0 0 0 b (N 1 0 2 117 (U (V pt)));let d:=I 4 0 0 c (N 1 2 0 117 (V pgQ));let e:=I 0 0 0 pQA (N 1 1 0 120 (V pj));let f:=K 0 0 0 pQz e;let g:=J 3 0 0 f (N 1 0 2 119 pB);let h:=I 3 0 0 g (N 1 2 0 119 (V pv));let i:=K 6 0 0 d h;let j:=K 6 0 0 a i;let k:=A 8 2 pcB pQB;let l:=J 0 0 3 j (N 1 0 4 113 k);I 30 3 0 l (N 1 4 0 113 pvG)
lemma pQG: Aug 1 2 7 0 4 5 0:=matrix_leaf (by decide)
lemma pQH: Aug 2 7 7 2 14 2 4:=let a:=C 2 2 pyb pHa;C 4 2 pyT a
lemma pQI: Aug 2 8 8 2 24 2 4:=let a:=C 2 2 pQG pQH;C 4 2 pyR a
lemma pQJ: Aug 2 9 10 2 42 2 4:=let a:=C 2 2 pxZ pQI;let b:=C 4 2 pyP a;A 4 2 pyP b
lemma pQK: Aug 2 9 12 0 54 0 9:=G 9 0 pyF pyN
lemma pQL: Aug 2 9 14 0 63 0 9:=G 9 0 pyF pQK
lemma pQM: Aug 2 9 16 0 72 0 9:=G 9 0 pyF pQL
lemma pQN: M 10 18 18 6 141 0 85 1 0 0 104:=let a:=I 8 0 0 pQq (N 1 1 0 104 (U pqY));let b:=I 0 0 0 pQr (N 1 1 0 108 pj);let c:=J 0 0 0 b (N 1 0 2 108 (U (V pt)));let d:=I 0 0 0 pQt (N 1 1 0 111 pj);let e:=K 2 0 0 pQs d;let f:=J 0 0 0 e (N 1 0 2 110 (U peX));let g:=K 2 0 0 c f;let h:=I 10 0 0 g (N 1 2 0 108 pmx);let i:=K 8 0 0 a h;let j:=J 0 0 0 i (N 1 0 4 104 (U pzN));let k:=I 36 0 0 j (N 1 5 0 104 pQw);let l:=K 44 0 3 k pQF;let m:=A 7 1 pEG pwx;let n:=X 71 0 1 pQM m;let o:=X 71 0 1 pQM n;let p:=X 71 0 1 pQM o;let q:=E 71 1 pQM p;let r:=A 41 1 pQJ q;J 0 3 3 l (N 1 0 9 104 (U r))
lemma pQO: Aug 2 2 12 1 6 11 0:=let a:=G 0 1 pb pBL;G 0 1 pb a
lemma pQP: Aug 2 8 8 2 20 2 5:=D 5 1 pGO pGC
lemma pQQ: Aug 2 12 12 3 72 2 4:=let a:=C 2 2 pxZ pQP;let b:=A 2 2 pxZ a;let c:=C 5 2 pDM b;let d:=C 2 2 pGZ c;let e:=A 2 2 pGZ d;C 4 2 pQO e
lemma pQR: Aug 2 2 10 0 7 8 1:=let a:=Z 1 0 0 (U (V pb)) pxy;G 1 0 pb a
lemma pQS: Aug 2 2 10 0 6 9 1:=G 1 0 pb pya
lemma pQT: Aug 2 8 8 1 24 2 6:=D 6 1 pya pGC
lemma pQU: Aug 2 10 10 1 35 3 8:=let a:=C 2 1 pGB pQT;D 8 1 pQS a
lemma pQV: Aug 1 3 12 0 18 6 0:=matrix_leaf (by decide)
lemma pQW: Aug 3 3 7 0 1 6 6:=A 6 0 pbZ pkQ
lemma pQX: Aug 3 3 11 0 1 10 6:=let a:=A 6 0 pbZ pqy;A 6 0 pbZ a
lemma pQY: Aug 1 3 9 0 12 5 0:=matrix_leaf (by decide)
lemma pQZ: Aug 3 6 7 0 19 1 9:=A 9 0 pyg pkS
lemma pRa: Aug 3 9 9 0 42 1 12:=C 12 0 pQY prf
lemma pRb: Aug 3 3 9 0 1 17 3:=A 3 0 pbp prc
lemma pRc: Aug 3 9 9 0 3 9 17:=D 17 0 pRb pIf
lemma pRd: Aug 6 6 6 0 1 15 20:=E 15 0 pyX pId
lemma pRe: Aug 12 12 14 5 75 78 0:=let a:=A 12 0 pQY pRa;let b:=A 12 0 pQY a;let c:=C 1 0 pQX b;let d:=C 18 0 pQV c;let e:=C 1 0 pRb pQu;let f:=C 15 0 pDW pRd;let g:=B 2 0 pIZ f;let h:=C 24 0 pxv g;let i:=B 42 0 pRa h;let j:=O 3 0 pRc i;let k:=C 53 0 e j;let l:=E 68 0 d k;B 0 0 pQf l
lemma pRf: Aug 12 16 18 15 117 87 0:=let a:=D 4 1 pxy pMT;let b:=G 4 1 pnX a;let c:=D 6 1 pAD b;let d:=G 6 1 pAD c;let e:=D 8 1 pAF d;let f:=G 8 1 pAF e;let g:=D 10 1 pDR f;let h:=G 10 1 pDR g;let i:=G 10 1 pDR h;let j:=C 1 3 pPT pQQ;let k:=A 0 4 pPT j;let l:=D 8 3 pDR pGW;let m:=Z 1 0 0 (U (V pb)) pQR;let n:=C 3 1 pGZ pQU;let o:=A 3 1 pGZ n;let p:=D 8 1 m o;let q:=C 4 1 pDo p;let r:=B 74 5 q pRe;let s:=C 1 6 l r;let t:=C 77 9 k s;C 0 14 i t
lemma pRg: M 1 2 2 0 0 0 0 1 0 0 122:=P (by decide)
lemma pRh: M 1 2 2 0 0 0 0 1 0 0 124:=P (by decide)
lemma pRi: M 1 2 2 0 0 0 0 1 0 0 126:=P (by decide)
lemma pRj: M 2 2 1 0 0 0 2 1 0 0 128:=R (by decide)
lemma pRk: M 1 2 2 0 0 0 0 1 0 0 129:=P (by decide)
lemma pRl: M 2 2 2 0 0 0 2 1 0 0 129:=I 0 0 0 pRk (N 1 1 0 129 pj)
lemma pRm: M 5 8 9 2 30 1 16 1 0 0 122:=let a:=I 0 0 0 pRg (N 1 1 0 122 pj);let b:=I 0 0 0 pRh (N 1 1 0 124 pj);let c:=K 2 0 0 a b;let d:=J 0 0 0 c (N 1 0 2 122 (U pL));let e:=I 4 0 0 d (N 1 2 0 122 pei);let f:=J 1 0 2 e (N 1 0 4 122 (U (V pdl)));let g:=I 0 0 0 pRi (N 1 1 0 126 pj);let h:=J 0 0 0 g (N 1 0 2 126 (U (V pt)));let i:=K 2 0 0 pRj pRl;let j:=J 0 0 0 i (N 1 0 2 128 (U peX));let k:=K 2 0 0 h j;let l:=I 10 0 0 k (N 1 2 0 126 pmx);let m:=J 0 0 0 l (N 1 0 4 126 (U poC));K 16 2 0 f m
lemma pRn: M 2 1 3 0 0 0 1 1 0 0 131:=Q (by decide)
lemma pRo: M 2 2 1 0 1 0 1 1 0 1 131:=R (by decide)
lemma pRp: M 1 2 2 0 2 0 0 1 0 1 132:=P (by decide)
lemma pRq: M 2 1 3 0 0 0 1 1 0 0 134:=Q (by decide)
lemma pRr: M 2 2 1 0 1 0 1 1 0 1 134:=R (by decide)
lemma pRs: M 1 2 2 0 2 0 0 1 0 1 135:=P (by decide)
lemma pRt: M 2 1 3 0 0 0 1 1 0 0 137:=Q (by decide)
lemma pRu: M 2 2 1 0 1 0 1 1 0 1 137:=R (by decide)
lemma pRv: M 1 2 2 0 2 0 0 1 0 1 138:=P (by decide)
lemma pRw: M 5 8 9 0 33 3 17 1 0 0 131:=let a:=I 2 0 0 pRp (N 1 1 1 132 pa);let b:=K 1 0 0 pRo a;let c:=J 0 0 0 pRn b;let d:=I 3 0 0 c (N 1 2 0 131 (U pbq));let e:=J 1 0 0 d (N 1 0 3 131 (U (V (U phc))));let f:=I 2 0 0 pRs (N 1 1 1 135 pa);let g:=K 1 0 0 pRr f;let h:=J 0 0 0 pRq g;let i:=I 3 0 0 h (N 1 2 0 134 (U pbq));let j:=I 2 0 0 pRv (N 1 1 1 138 pa);let k:=K 1 0 0 pRu j;let l:=J 0 0 0 pRt k;let m:=I 3 0 0 l (N 1 2 0 137 (U pbq));let n:=K 7 0 0 i m;let o:=J 2 0 0 n (N 1 0 3 134 (U pqm));K 17 0 0 e o
lemma pRx: Aug 1 3 5 1 8 0 0:=matrix_leaf (by decide)
lemma pRy: Aug 3 4 5 2 4 7 0:=C 0 0 pqu pim
lemma pRz: Aug 3 5 5 3 4 0 6:=C 6 2 pRx pRy
lemma pRA: Aug 3 5 6 3 8 6 0:=C 0 3 pGa pRz
lemma pRB: Aug 3 5 7 3 12 6 0:=A 0 3 pGa pRA
lemma pRC: Aug 2 8 9 2 24 1 6:=let a:=C 1 1 pCX pHf;let b:=C 6 2 pAR a;A 6 2 pAR b
lemma pRD: Aug 2 10 10 2 45 1 6:=let a:=C 1 2 pHd pRC;C 6 2 pFl a
lemma pRE: Aug 10 10 14 4 5 62 43:=let a:=E 3 0 pwh pwh;let b:=B 50 0 pAY a;let c:=C 45 0 pRD b;A 43 2 pRD c
lemma pRF: Aug 1 2 11 1 10 0 0:=matrix_leaf (by decide)
lemma pRG: Aug 2 11 11 1 55 0 10:=let a:=C 0 0 pDP pKC;C 10 0 pRF a
lemma pRH: Aug 4 7 7 0 21 2 14:=C 14 0 pyi prQ
lemma pRI: Aug 6 7 7 0 21 2 22:=X 21 0 0 pmV pom
lemma pRJ: Aug 7 7 12 0 2 46 21:=let a:=C 21 0 pmV pmZ;let b:=A 21 0 pmV a;let c:=A 21 0 pmV b;let d:=A 21 0 pmV c;A 21 0 pmV d
lemma pRK: Aug 2 7 14 0 49 0 7:=let a:=D 7 0 pyv pyY;let b:=G 7 0 pyv a;let c:=G 7 0 pyv b;G 7 0 pyv c
lemma pRL: Aug 1 4 7 0 12 4 0:=matrix_leaf (by decide)
lemma pRM: Aug 4 5 5 0 5 4 12:=C 12 0 pao pej
lemma pRN: Aug 4 5 6 0 9 12 4:=C 4 0 pOQ pRM
lemma pRO: Aug 4 6 6 0 12 4 12:=C 12 0 pzx pRN
lemma pRP: Aug 7 8 14 0 4 49 26:=let a:=C 4 0 pJU pRO;let b:=C 12 0 pRL a;let c:=A 12 0 pRL b;let d:=A 12 0 pRL c;let e:=A 12 0 pRL d;let f:=A 12 0 pRL e;let g:=A 12 0 pRL f;let h:=A 12 0 pRL g;let i:=A 12 0 pRL h;let j:=X 49 0 0 pRK i;E 49 0 pRK j
lemma pRQ: Aug 7 10 14 0 4 49 33:=F 49 0 pRK pRP
lemma pRR: Aug 12 16 16 6 111 1 92:=let a:=C 1 2 pHb pRC;let b:=C 8 2 pAQ a;let c:=A 8 2 pAQ b;let d:=C 1 2 pPs c;let e:=C 10 2 pCA d;let f:=C 1 2 pQb e;let g:=A 1 2 pQb f;let h:=C 6 4 pAH pIb;let i:=A 6 4 pAH h;let j:=C 7 4 pDC i;let k:=A 7 4 pDC j;let l:=C 8 4 pAC k;let m:=A 8 4 pAC l;let n:=A 8 4 pAC m;let o:=D 46 0 pRJ pRJ;let p:=F 49 0 pRK pRQ;let q:=E 4 0 o p;let r:=C 0 0 n q;C 92 4 g r
lemma pRS: M 22 18 18 24 123 0 169 1 0 0 122:=let a:=A 3 0 pfE pyc;let b:=C 17 1 a pmO;let c:=I 29 2 1 pRm (N 1 5 0 122 b);let d:=A 0 3 pGa pRB;let e:=C 15 1 d poc;let f:=I 29 0 4 pRw (N 1 5 0 131 e);let g:=K 29 3 4 c f;let h:=A 41 4 pRD pRE;let i:=A 39 6 pRD h;let j:=J 0 7 8 g (N 1 0 8 122 (U i));let k:=A 9 1 pRF pRG;let l:=C 0 2 pGq k;let m:=A 0 2 pGq l;let n:=A 0 2 pFr m;let o:=A 0 2 pFr n;let p:=A 0 2 pFr o;let q:=A 11 1 pAC pFq;let r:=A 11 1 pAC q;let s:=A 11 1 pAC r;let t:=C 0 6 s pRR;let u:=C 101 7 p t;I 123 15 9 j (N 1 10 0 122 u)
lemma pRT: Aug 1 4 18 0 28 11 0:=matrix_leaf (by decide)
lemma pRU: Aug 1 4 16 0 24 10 0:=matrix_leaf (by decide)
lemma pRV: Aug 2 4 11 3 8 4 1:=let a:=A 1 3 piu pJH;A 1 3 piu a
lemma pRW: Aug 1 4 12 0 16 8 0:=matrix_leaf (by decide)
lemma pRX: Aug 2 4 6 1 8 1 3:=A 3 1 piu pgR
lemma pRY: Aug 4 10 12 9 26 10 5:=let a:=A 2 2 piu pJE;let b:=A 2 2 piu a;let c:=A 2 2 piu b;let d:=A 2 2 piu c;let e:=A 2 2 piu d;let f:=A 1 1 pdw pMn;let g:=A 1 1 pdw f;let h:=A 2 1 pP peg;let i:=G 2 1 pI h;let j:=C 2 2 pW pX;let k:=C 7 3 pos j;let l:=C 4 4 pRX k;let m:=C 9 5 i l;let n:=C 6 6 pMs m;let o:=A 6 6 pMs n;let p:=C 8 6 g o;C 5 7 e p
lemma pRZ: Aug 4 15 16 16 66 8 3:=let a:=A 1 3 piu pRV;let b:=A 1 3 piu a;let c:=A 1 3 piu b;let d:=A 1 3 piu c;let e:=A 1 3 piu pJF;let f:=A 1 3 piu e;let g:=A 1 3 piu f;let h:=A 1 3 piu g;let i:=A 1 3 piu h;let j:=A 1 3 piu i;let k:=A 1 3 piu j;let l:=C 9 9 pMq pRY;let m:=C 6 10 pRW l;let n:=C 6 10 k m;let o:=C 7 13 pMl n;let p:=A 7 13 pMl o;C 3 13 d p
lemma pSa: Aug 4 18 23 19 158 0 9:=let a:=A 1 3 piu pJI;let b:=A 1 3 piu a;let c:=A 1 3 piu b;let d:=A 1 3 piu c;let e:=C 8 16 pRU pRZ;let f:=A 8 16 pRU e;let g:=C 0 16 d f;let h:=C 9 19 pRT g;let i:=A 9 19 pRT h;let j:=A 9 19 pRT i;let k:=A 9 19 pRT j;let l:=A 9 19 pRT k;A 9 19 pRT l
lemma pSb: Aug 1 2 18 0 14 11 0:=matrix_leaf (by decide)
lemma pSc: Aug 1 2 17 0 14 10 0:=matrix_leaf (by decide)
lemma pSd: Aug 1 2 16 0 14 9 0:=matrix_leaf (by decide)
lemma pSe: Aug 1 2 15 0 4 13 0:=matrix_leaf (by decide)
lemma pSf: Aug 1 2 15 0 14 8 0:=matrix_leaf (by decide)
lemma pSg: Aug 1 2 14 0 4 12 0:=matrix_leaf (by decide)
lemma pSh: Aug 2 18 20 4 184 0 10:=let a:=C 0 3 pCr pCH;let b:=C 10 4 pCs a;let c:=C 0 4 pSg b;let d:=C 10 4 pSf c;let e:=C 0 4 pSe d;let f:=C 10 4 pSd e;let g:=C 0 4 pCl f;let h:=C 10 4 pSc g;let i:=C 0 4 pCj h;let j:=C 10 4 pSb i;let k:=A 10 4 pSb j;A 10 4 pSb k
lemma pSi: Aug 1 4 15 0 15 0 3:=matrix_leaf (by decide)
lemma pSj: Aug 1 4 11 0 11 0 3:=matrix_leaf (by decide)
lemma pSk: Aug 1 7 7 0 42 0 1:=matrix_leaf (by decide)
lemma pSl: Aug 3 7 7 0 42 1 2:=let a:=W 42 0 pSk pSk;X 42 0 0 pSk a
lemma pSm: Aug 4 16 16 12 94 3 12:=let a:=X 42 0 0 pSk pSl;let b:=C 0 0 pmT a;let c:=C 3 1 pJH b;let d:=C 0 4 pMP c;let e:=C 3 5 pRV d;let f:=A 3 8 pSj e;let g:=A 3 8 pSj f;let h:=C 5 8 pMi g;let i:=C 3 10 pJQ h;let j:=A 3 10 pJQ i;let k:=C 9 10 pMk j;let l:=C 3 12 pSi k;C 12 12 pRU l
lemma pSn: Aug 1 16 18 0 160 8 0:=matrix_leaf (by decide)
lemma pSo: Aug 1 16 16 0 144 0 7:=matrix_leaf (by decide)
lemma pSp: Aug 2 8 16 0 72 0 7:=let a:=A 7 0 pyw pma;let b:=A 7 0 pyw a;let c:=A 7 0 pyw b;A 7 0 pyw c
lemma pSq: Aug 1 3 8 0 9 5 0:=matrix_leaf (by decide)
lemma pSr: Aug 3 5 6 0 9 9 3:=C 3 0 pGa psW
lemma pSs: Aug 3 8 12 0 52 3 9:=let a:=C 3 0 pnk prO;let b:=C 9 0 pSq a;let c:=A 9 0 pSq b;let d:=A 9 0 pSq c;let e:=A 9 0 pSq d;A 9 0 pSq e
lemma pSt: Aug 8 15 16 0 3 72 51:=let a:=A 9 0 pSq pSs;let b:=A 9 0 pSq a;let c:=A 9 0 pSq b;let d:=A 9 0 pSq c;let e:=X 72 0 0 pSp d;let f:=X 72 0 0 pSp e;let g:=E 72 0 pSp f;let h:=F 72 0 pSp g;let i:=F 72 0 pSp h;F 72 0 pSp i
lemma pSu: Aug 18 19 20 18 0 170 131:=let a:=A 1 3 piu pJJ;let b:=A 12 12 pRU pSm;let c:=C 0 12 a b;let d:=C 13 15 pRT c;let e:=A 13 15 pRT d;let f:=A 13 3 pDy pDH;let g:=E 3 0 pSt pSt;let h:=B 144 0 pSo g;let i:=A 144 0 pSo h;let j:=B 0 0 f i;let k:=C 157 3 pSn j;let l:=A 157 3 pSn k;B 131 3 e l
lemma pSv: Aug 18 24 33 45 0 222 171:=let a:=C 166 18 pSh pSu;let b:=A 162 22 pSh a;let c:=C 132 26 pSa b;let d:=C 171 45 pHr c;let e:=A 171 45 pHr d;let f:=A 171 45 pHr e;let g:=A 171 45 pHr f;let h:=A 171 45 pHr g;let i:=A 171 45 pHr h;let j:=A 171 45 pHr i;let k:=A 171 45 pHr j;let l:=A 171 45 pHr k;A 171 45 pHr l
lemma pSw: Aug 1 18 48 0 432 0 9:=matrix_leaf (by decide)
lemma pSx: Aug 2 2 12 1 2 9 1:=A 1 1 pa pEX
lemma pSy: Aug 2 2 13 1 2 10 1:=A 1 1 pa pSx
lemma pSz: Aug 2 8 9 3 4 5 5:=A 5 3 pAI pLY
lemma pSA: Aug 2 15 16 13 16 3 0:=let a:=A 0 2 pa phP;let b:=A 0 2 pa a;let c:=A 0 2 pa b;let d:=A 0 2 pa c;let e:=A 0 2 pa d;let f:=A 0 2 pa e;let g:=A 0 2 pa f;let h:=A 0 2 pa g;let i:=D 4 3 pGP pSz;let j:=C 5 4 pHQ i;let k:=A 5 5 pAQ j;let l:=D 3 5 pEX k;let m:=C 5 6 pCV l;let n:=A 4 7 pCV m;let o:=D 2 8 pSy n;let p:=C 4 9 pLV o;let q:=A 3 10 pLV p;D 0 11 h q
lemma pSB: Aug 2 18 26 14 134 0 2:=let a:=C 2 13 pLT pSA;let b:=C 0 14 pSd a;let c:=C 2 14 pCk b;let d:=C 0 14 pSc c;let e:=C 2 14 pCi d;let f:=A 2 14 pCi e;let g:=A 2 14 pCi f;let h:=A 2 14 pCi g;let i:=A 2 14 pCi h;let j:=A 2 14 pCi i;let k:=A 2 14 pCi j;let l:=A 2 14 pCi k;A 2 14 pCi l
lemma pSC: Aug 2 18 39 14 264 0 2:=let a:=A 2 14 pCi pSB;let b:=A 2 14 pCi a;let c:=A 2 14 pCi b;let d:=A 2 14 pCi c;let e:=A 2 14 pCi d;let f:=A 2 14 pCi e;let g:=A 2 14 pCi f;let h:=A 2 14 pCi g;let i:=A 2 14 pCi h;let j:=A 2 14 pCi i;let k:=A 2 14 pCi j;let l:=A 2 14 pCi k;A 2 14 pCi l
lemma pSD: Aug 2 3 18 1 21 15 0:=A 0 1 pc pHv
lemma pSE: Aug 2 3 8 1 0 7 2:=A 2 1 pac pmR
lemma pSF: Aug 1 8 8 0 40 0 3:=matrix_leaf (by decide)
lemma pSG: Aug 3 8 8 0 40 1 8:=let a:=C 5 0 pzf pOt;X 40 0 0 pSF a
lemma pSH: Aug 3 3 14 0 1 13 6:=let a:=A 6 0 pbZ pQX;let b:=A 6 0 pbZ a;A 6 0 pbZ b
lemma pSI: Aug 1 9 14 1 104 0 0:=matrix_leaf (by decide)
lemma pSJ: Aug 3 9 14 1 104 0 3:=let a:=C 0 0 pyH pFB;let b:=A 0 0 pyH a;let c:=C 3 0 pDr b;let d:=C 0 0 pyG c;let e:=C 3 0 pHd d;let f:=A 3 0 pHd e;let g:=A 3 0 pHd f;X 104 1 0 pSI g
lemma pSK: Aug 3 14 18 1 143 21 0:=let a:=F 0 1 pSH pSJ;let b:=C 0 1 pSH a;A 0 1 pSH b
lemma pSL: Aug 3 18 40 11 357 0 11:=let a:=X 32 0 0 pAZ ppE;let b:=D 1 0 a pSG;let c:=A 0 0 pSE b;let d:=D 20 1 c pSK;let e:=A 19 2 pSD d;let f:=A 18 3 pSD e;let g:=A 17 4 pSD f;let h:=A 16 5 pSD g;let i:=A 15 6 pSD h;let j:=A 14 7 pSD i;let k:=A 13 8 pSD j;let l:=A 12 9 pSD k;A 11 10 pSD l
lemma pSM: Aug 2 2 17 0 13 21 0:=A 0 0 pj pDg
lemma pSN: Aug 2 2 15 1 4 10 1:=A 1 1 pa pPZ
lemma pSO: Aug 2 18 21 13 93 0 3:=let a:=C 6 5 pCV pMb;let b:=A 5 6 pCV a;let c:=D 1 7 pPY b;let d:=C 5 8 pLV c;let e:=A 4 9 pLV d;let f:=D 0 10 pSN e;let g:=C 4 11 pLT f;let h:=A 3 12 pLT g;let i:=C 0 13 pSM h;let j:=C 3 13 pCi i;let k:=A 3 13 pCi j;let l:=A 3 13 pCi k;A 3 13 pCi l
lemma pSP: Aug 2 18 34 13 223 0 3:=let a:=A 3 13 pCi pSO;let b:=A 3 13 pCi a;let c:=A 3 13 pCi b;let d:=A 3 13 pCi c;let e:=A 3 13 pCi d;let f:=A 3 13 pCi e;let g:=A 3 13 pCi f;let h:=A 3 13 pCi g;let i:=A 3 13 pCi h;let j:=A 3 13 pCi i;let k:=A 3 13 pCi j;let l:=A 3 13 pCi k;A 3 13 pCi l
lemma pSQ: Aug 2 2 16 1 4 11 1:=A 1 1 pa pSN
lemma pSR: Aug 2 2 17 1 4 12 1:=A 1 1 pa pSQ
lemma pSS: Aug 2 8 9 2 16 3 6:=let a:=C 6 2 pAR pFc;A 6 2 pAR a
lemma pST: Aug 2 10 11 2 30 3 8:=let a:=D 3 2 pCw pSS;let b:=C 8 2 pAQ a;A 8 2 pAQ b
lemma pSU: Aug 2 18 19 5 145 0 11:=let a:=A 0 0 pj pDo;let b:=C 2 2 pCW pST;let c:=C 9 3 pCA b;let d:=A 9 3 pCA c;let e:=C 2 3 a d;let f:=C 9 3 pCS e;let g:=A 9 3 pCS f;let h:=C 1 3 pSN g;let i:=C 10 4 pSd h;let j:=A 10 4 pSd i;let k:=C 0 4 pSR j;let l:=C 11 5 pCi k;A 11 5 pCi l
lemma pSV: Aug 2 18 32 5 275 0 11:=let a:=A 11 5 pCi pSU;let b:=A 11 5 pCi a;let c:=A 11 5 pCi b;let d:=A 11 5 pCi c;let e:=A 11 5 pCi d;let f:=A 11 5 pCi e;let g:=A 11 5 pCi f;let h:=A 11 5 pCi g;let i:=A 11 5 pCi h;let j:=A 11 5 pCi i;let k:=A 11 5 pCi j;let l:=A 11 5 pCi k;A 11 5 pCi l
lemma pSW: Aug 2 18 41 5 365 0 11:=let a:=A 11 5 pCi pSV;let b:=A 11 5 pCi a;let c:=A 11 5 pCi b;let d:=A 11 5 pCi c;let e:=A 11 5 pCi d;let f:=A 11 5 pCi e;let g:=A 11 5 pCi f;let h:=A 11 5 pCi g;A 11 5 pCi h
lemma pSX: Aug 1 3 18 0 30 8 0:=matrix_leaf (by decide)
lemma pSY: Aug 1 3 17 0 3 16 0:=matrix_leaf (by decide)
lemma pSZ: Aug 1 3 17 0 30 7 0:=matrix_leaf (by decide)
lemma pTa: Aug 1 3 16 0 30 6 0:=matrix_leaf (by decide)
lemma pTb: Aug 2 3 13 0 3 11 3:=A 3 0 pac pNH
lemma pTc: Aug 3 18 22 3 157 0 27:=let a:=A 3 0 pac pTb;let b:=A 3 0 pac a;let c:=A 24 3 pNu pNy;let d:=C 0 3 b c;let e:=C 27 3 pTa d;let f:=C 0 3 pNp e;let g:=C 27 3 pSZ f;let h:=C 0 3 pSY g;let i:=C 27 3 pSX h;let j:=A 27 3 pSX i;let k:=A 27 3 pSX j;let l:=A 27 3 pSX k;A 27 3 pSX l
lemma pTd: Aug 3 18 35 3 261 0 27:=let a:=A 27 3 pSX pTc;let b:=A 27 3 pSX a;let c:=A 27 3 pSX b;let d:=A 27 3 pSX c;let e:=A 27 3 pSX d;let f:=A 27 3 pSX e;let g:=A 27 3 pSX f;let h:=A 27 3 pSX g;let i:=A 27 3 pSX h;let j:=A 27 3 pSX i;let k:=A 27 3 pSX j;let l:=A 27 3 pSX k;A 27 3 pSX l
lemma pTe: Aug 1 2 18 0 18 9 0:=matrix_leaf (by decide)
lemma pTf: Aug 2 2 17 1 6 10 1:=let a:=A 1 1 pa pLU;A 1 1 pa a
lemma pTg: Aug 2 17 18 7 90 11 0:=let a:=D 4 2 pEV pFe;let b:=C 7 3 pAQ a;let c:=A 7 3 pAQ b;let d:=D 3 3 pCW c;let e:=C 8 4 pCA d;let f:=A 8 4 pCA e;let g:=D 2 4 piN f;let h:=C 9 5 pCs g;let i:=A 9 5 pCs h;let j:=C 1 5 pLU i;let k:=C 10 6 pCm j;let l:=A 10 6 pCm k;C 0 6 pTf l
lemma pTh: Aug 2 18 30 7 207 0 11:=let a:=C 11 7 pTe pTg;let b:=A 11 7 pTe a;let c:=A 11 7 pTe b;let d:=A 11 7 pTe c;let e:=A 11 7 pTe d;let f:=A 11 7 pTe e;let g:=A 11 7 pTe f;let h:=A 11 7 pTe g;let i:=A 11 7 pTe h;let j:=A 11 7 pTe i;let k:=A 11 7 pTe j;let l:=A 11 7 pTe k;A 11 7 pTe l
lemma pTi: Aug 3 5 18 1 47 21 0:=let a:=D 1 0 phc pll;let b:=A 1 0 plz a;let c:=A 1 0 plz b;A 0 0 plF c
lemma pTj: Aug 3 18 21 3 205 0 19:=let a:=D 20 1 pTi pSK;A 19 2 pSD a
lemma pTk: Aug 3 18 25 5 235 0 17:=let a:=A 18 3 pSD pTj;A 17 4 pSD a
lemma pTl: Aug 3 18 27 6 250 0 16:=A 16 5 pSD pTk
lemma pTm: Aug 3 18 31 8 280 0 14:=let a:=A 15 6 pSD pTl;A 14 7 pSD a
lemma pTn: Aug 3 18 33 9 295 0 13:=A 13 8 pSD pTm
lemma pTo: Aug 3 18 37 11 325 0 11:=let a:=A 12 9 pSD pTn;A 11 10 pSD a
lemma pTp: Aug 2 14 15 9 43 2 3:=let a:=C 5 4 pHQ pMa;let b:=A 4 5 pHQ a;let c:=D 2 6 pEX b;let d:=C 4 7 pCV c;let e:=A 3 8 pCV d;let f:=C 2 9 pDK e;let g:=C 3 9 pCS f;A 3 9 pCS g
lemma pTq: Aug 2 18 26 11 161 0 5:=let a:=D 1 9 pSN pTp;let b:=C 4 10 pSd a;let c:=A 4 10 pSd b;let d:=D 0 10 pTf c;let e:=C 5 11 pCi d;let f:=A 5 11 pCi e;let g:=A 5 11 pCi f;let h:=A 5 11 pCi g;let i:=A 5 11 pCi h;let j:=A 5 11 pCi i;let k:=A 5 11 pCi j;let l:=A 5 11 pCi k;A 5 11 pCi l
lemma pTr: Aug 2 7 7 3 7 2 4:=let a:=D 2 1 piB pGr;C 4 2 pyA a
lemma pTs: Aug 2 7 8 3 7 3 4:=A 4 3 pAd pTr
lemma pTt: Aug 2 16 17 8 81 1 6:=let a:=D 2 3 pEU pTs;let b:=A 2 4 pyR a;let c:=D 4 4 pGQ b;let d:=C 3 5 pFl c;let e:=D 3 5 pEX d;let f:=C 4 6 pHO e;let g:=A 4 6 pHO f;let h:=D 2 6 pPY g;let i:=C 5 7 pCS h;let j:=A 5 7 pCS i;let k:=D 1 7 pLU j;let l:=C 6 8 pSd k;A 6 8 pSd l
lemma pTu: Aug 2 18 29 9 209 0 7:=let a:=D 0 8 piQ pTt;let b:=C 7 9 pCi a;let c:=A 7 9 pCi b;let d:=A 7 9 pCi c;let e:=A 7 9 pCi d;let f:=A 7 9 pCi e;let g:=A 7 9 pCi f;let h:=A 7 9 pCi g;let i:=A 7 9 pCi h;let j:=A 7 9 pCi i;let k:=A 7 9 pCi j;let l:=A 7 9 pCi k;A 7 9 pCi l
lemma pTv: Aug 2 14 15 6 56 1 8:=let a:=C 8 6 pCs pMc;A 8 6 pCs a
lemma pTw: Aug 2 18 25 8 178 0 8:=let a:=C 0 6 pLU pTv;let b:=C 8 7 pLT a;let c:=C 0 8 pHV b;let d:=C 8 8 pCk c;let e:=C 0 8 pHU d;let f:=C 8 8 pCi e;let g:=A 8 8 pCi f;let h:=A 8 8 pCi g;let i:=A 8 8 pCi h;let j:=A 8 8 pCi i;let k:=A 8 8 pCi j;let l:=A 8 8 pCi k;A 8 8 pCi l
lemma pTx: Aug 2 18 28 8 208 0 8:=let a:=A 8 8 pCi pTw;let b:=A 8 8 pCi a;A 8 8 pCi b
lemma pTy: Aug 2 8 8 2 12 4 5:=let a:=A 3 1 pyb pGs;D 5 1 pGO a
lemma pTz: Aug 2 16 17 6 97 1 8:=let a:=C 4 2 pyR pTy;let b:=D 4 2 pEV a;let c:=C 5 3 pFl b;let d:=A 5 3 pFl c;let e:=D 3 3 pCW d;let f:=C 6 4 pHO e;let g:=A 6 4 pHO f;let h:=D 2 4 piN g;let i:=C 7 5 pCS h;let j:=A 7 5 pCS i;let k:=C 1 5 pLU j;let l:=C 8 6 pSd k;A 8 6 pSd l
lemma pTA: Aug 2 2 13 1 5 7 1:=A 1 1 pa piH
lemma pTB: Aug 2 8 9 2 12 4 6:=A 6 2 pAR pFd
lemma pTC: Aug 2 16 16 6 80 0 10:=let a:=A 1 1 pa pTA;let b:=A 1 1 pa a;let c:=D 3 2 pCn pTB;let d:=C 7 3 pAQ c;let e:=A 7 3 pAQ d;let f:=D 2 3 piG e;let g:=C 8 4 pCA f;let h:=A 8 4 pCA g;let i:=C 1 4 pTA h;let j:=C 9 5 pCs i;let k:=A 9 5 pCs j;let l:=C 0 5 b k;C 10 6 pCm l
lemma pTD: Aug 2 18 22 6 166 0 10:=let a:=C 0 6 pCN pTC;let b:=C 10 6 pCk a;let c:=C 0 6 pCL b;let d:=C 10 6 pCi c;let e:=A 10 6 pCi d;let f:=A 10 6 pCi e;let g:=A 10 6 pCi f;A 10 6 pCi g
lemma pTE: Aug 5 8 16 0 56 43 1:=let a:=B 1 0 ppo pot;let b:=C 18 0 pzR a;let c:=C 1 0 pqZ b;let d:=A 1 0 pqZ c;X 56 0 0 pMA d
lemma pTF: Aug 8 15 16 0 103 72 1:=let a:=X 40 0 0 pSF pSG;let b:=X 40 0 0 pSF a;let c:=X 40 0 0 pSF b;let d:=X 40 0 0 pSF c;let e:=B 40 0 pSF d;let f:=A 40 0 pSF e;let g:=A 40 0 pSF f;let h:=A 40 0 pSF g;let i:=A 40 0 pSF h;let j:=A 40 0 pSF i;let k:=A 40 0 pSF j;let l:=A 40 0 pSF k;let m:=A 32 0 pAZ pJX;B 1 0 l m
lemma pTG: Aug 16 18 18 2 140 0 158:=let a:=C 11 2 pDB pPh;let b:=A 11 2 pDB a;let c:=C 12 2 pDA b;let d:=A 12 2 pDA c;let e:=C 13 2 pDz d;let f:=A 13 2 pDz e;let g:=C 14 2 pDy f;let h:=A 14 2 pDy g;let i:=B 103 0 pTF pTF;let j:=B 144 0 pSo i;let k:=A 144 0 pSo j;let l:=B 0 0 h k;C 158 2 pSn l
lemma pTH: Aug 18 21 22 8 0 164 200:=let a:=A 3 2 pxk plH;let b:=A 3 2 pxk a;let c:=A 3 2 pxk b;let d:=A 3 2 pxk c;let e:=A 3 2 pxk d;let f:=A 3 2 pxk e;let g:=A 3 2 pxk f;let h:=D 43 0 pTE pTE;let i:=C 0 0 g h;let j:=C 45 2 pTi i;let k:=A 158 2 pSn pTG;let l:=B 145 2 j k;C 200 5 pTj l
lemma pTI: Aug 18 25 27 32 0 224 162:=let a:=C 0 6 pTf pTz;let b:=C 9 7 pCi a;let c:=A 9 7 pCi b;let d:=A 9 7 pCi c;let e:=A 9 7 pCi d;let f:=A 9 7 pCi e;let g:=A 9 7 pCi f;let h:=A 9 7 pCi g;let i:=A 9 7 pCi h;let j:=C 158 8 pTD pTH;let k:=A 152 14 pTD j;let l:=C 215 20 pTk k;C 162 25 i l
lemma pTJ: Aug 18 37 39 122 0 230 160:=let a:=A 5 11 pCi pTq;let b:=A 5 11 pCi a;let c:=A 5 11 pCi b;let d:=A 5 11 pCi c;let e:=A 5 11 pCi d;let f:=A 5 11 pCi e;let g:=A 5 11 pCi f;let h:=A 5 11 pCi g;let i:=A 5 11 pCi h;let j:=A 5 11 pCi i;let k:=A 5 11 pCi j;let l:=A 7 9 pCi pTu;let m:=A 7 9 pCi l;let n:=C 218 32 pTl pTI;let o:=C 170 38 pTx n;let p:=A 162 46 pTx o;let q:=C 226 54 pTm p;let r:=C 167 62 m q;let s:=C 224 71 pTn r;let t:=C 170 80 pMe s;let u:=A 160 90 pMe t;let v:=C 225 100 pTo u;C 160 111 k v
lemma pTK: Aug 18 40 41 141 0 229 163:=let a:=A 11 7 pTe pTh;let b:=A 11 7 pTe a;let c:=A 11 7 pTe b;let d:=A 11 7 pTe c;let e:=A 11 7 pTe d;let f:=A 11 7 pTe e;let g:=A 11 7 pTe f;let h:=A 11 7 pTe g;let i:=A 11 7 pTe h;let j:=A 11 7 pTe i;let k:=A 10 11 pSD pTo;let l:=C 218 122 k pTJ;C 163 134 j l
lemma pTL: Aug 18 44 44 154 0 182 246:=let a:=A 11 5 pCi pSW;let b:=A 11 5 pCi a;let c:=A 11 5 pCi b;let d:=A 27 3 pSX pTd;let e:=A 27 3 pSX d;let f:=A 27 3 pSX e;let g:=A 27 3 pSX f;let h:=A 27 3 pSX g;let i:=A 27 3 pSX h;let j:=A 27 3 pSX i;let k:=C 224 141 pSW pTK;let l:=C 171 146 j k;C 246 149 c l
lemma pTM: Aug 18 46 47 181 0 177 235:=let a:=A 10 11 pSD pSL;let b:=A 9 12 pSD a;let c:=A 8 13 pSD b;let d:=A 3 13 pCi pSP;let e:=A 3 13 pCi d;let f:=A 3 13 pCi e;let g:=A 3 13 pCi f;let h:=A 3 13 pCi g;let i:=A 3 13 pCi h;let j:=A 3 13 pCi i;let k:=A 3 13 pCi j;let l:=A 3 13 pCi k;let m:=A 3 13 pCi l;let n:=C 169 154 m pTL;C 235 167 c n
lemma pTN: Aug 18 48 51 195 0 199 237:=let a:=A 2 14 pCi pSC;let b:=A 2 14 pCi a;let c:=A 2 14 pCi b;let d:=A 2 14 pCi c;let e:=A 2 14 pCi d;let f:=A 2 14 pCi e;let g:=A 2 14 pCi f;let h:=A 2 14 pCi g;let i:=C 163 181 h pTM;let j:=C 237 195 pSw i;let k:=A 237 195 pSw j;let l:=A 237 195 pSw k;A 237 195 pSw l
lemma pTO: Aug 18 48 64 195 0 316 237:=let a:=A 237 195 pSw pTN;let b:=A 237 195 pSw a;let c:=A 237 195 pSw b;let d:=A 237 195 pSw c;let e:=A 237 195 pSw d;let f:=A 237 195 pSw e;let g:=A 237 195 pSw f;let h:=A 237 195 pSw g;let i:=A 237 195 pSw h;let j:=A 237 195 pSw i;let k:=A 237 195 pSw j;let l:=A 237 195 pSw k;A 237 195 pSw l
lemma pTP: M 94 18 70 395 170 0 446 1 0 0 70:=let a:=A 0 3 pPt pPz;let b:=A 0 3 pQb a;let c:=C 84 15 b pRf;let d:=I 123 6 18 pQN (N 1 10 0 104 c);let e:=K 145 24 24 d pRS;let f:=A 171 45 pHr pSv;let g:=A 171 45 pHr f;let h:=A 171 45 pHr g;let i:=I 201 48 45 e (N 1 22 0 104 (U h));let j:=K 209 107 93 pQp i;let k:=A 237 195 pSw pTO;let l:=A 237 195 pSw k;let m:=A 237 195 pSw l;let n:=A 237 195 pSw m;let o:=A 237 195 pSw n;let p:=A 237 195 pSw o;I 170 200 195 j (N 1 46 0 70 (U p))
lemma pTQ: M 1 2 2 0 0 0 0 0 0 0 0:=P (by decide)
lemma pTR: M 2 2 1 0 0 0 2 0 1 0 0:=R (by decide)
lemma pTS: M 2 2 1 0 0 0 2 0 1 0 1:=R (by decide)
lemma pTT: M 2 2 1 0 0 0 2 0 3 0 0:=R (by decide)
lemma pTU: M 2 2 1 0 0 0 2 0 3 0 1:=R (by decide)
lemma pTV: M 2 2 1 0 0 0 2 0 5 0 0:=R (by decide)
lemma pTW: M 2 2 1 0 0 0 2 0 5 0 1:=R (by decide)
lemma pTX: Aug 4 7 7 1 3 12 12:=let a:=A 4 0 pfN pkB;let b:=E 2 1 pnk a;C 12 0 b psa
lemma pTY: Aug 5 6 7 1 2 19 10:=C 10 0 pyC pmm
lemma pTZ: Aug 5 7 9 2 2 15 18:=C 18 1 pzk pTY
lemma pUa: M 2 2 1 0 0 0 2 0 7 0 0:=R (by decide)
lemma pUb: M 2 2 1 0 0 0 2 0 7 0 1:=R (by decide)
lemma pUc: M 2 2 1 0 0 0 2 0 9 0 0:=R (by decide)
lemma pUd: M 2 2 1 0 0 0 2 0 9 0 1:=R (by decide)
lemma pUe: M 2 2 1 0 0 0 2 0 11 0 0:=R (by decide)
lemma pUf: M 2 2 1 0 0 0 2 0 11 0 1:=R (by decide)
lemma pUg: M 2 2 1 0 0 0 2 0 13 0 0:=R (by decide)
lemma pUh: M 2 2 1 0 0 0 2 0 13 0 1:=R (by decide)
lemma pUi: M 8 4 4 0 6 0 16 0 7 0 0:=let a:=K 2 0 0 pUa pUb;let b:=K 2 0 0 a (N 0 7 0 2 (U pk));let c:=J 0 0 0 b (N 0 7 2 0 (U pL));let d:=K 2 0 0 pUc pUd;let e:=K 2 0 0 d (N 0 9 0 2 (U pk));let f:=J 0 0 0 e (N 0 9 2 0 (U pL));let g:=I 6 0 0 c f;let h:=K 2 0 0 pUe pUf;let i:=K 2 0 0 h (N 0 11 0 2 (U pk));let j:=J 0 0 0 i (N 0 11 2 0 (U pL));let k:=K 2 0 0 pUg pUh;let l:=K 2 0 0 k (N 0 13 0 2 (U pk));let m:=J 0 0 0 l (N 0 13 2 0 (U pL));let n:=I 6 0 0 j m;I 6 0 0 g n
lemma pUj: Aug 5 5 8 0 2 22 10:=A 10 0 phb pwI
lemma pUk: Aug 5 8 9 1 3 17 21:=C 21 0 pkq pUj
lemma pUl: M 15 9 9 4 28 4 67 0 0 0 0:=let a:=K 2 0 0 pTR pTS;let b:=I 0 0 0 pTQ a;let c:=J 0 0 0 b (N 0 0 2 0 (U (V pr)));let d:=K 2 0 0 pTT pTU;let e:=J 0 0 0 d (N 0 3 2 0 (U pk));let f:=K 2 0 0 pTV pTW;let g:=J 0 0 0 f (N 0 5 2 0 (U pk));let h:=I 2 0 0 e g;let i:=I 2 0 0 c h;let j:=K 12 0 1 i (N 0 0 0 2 (U pTX));let k:=J 1 1 2 j (N 0 0 4 0 (U pTZ));let l:=K 16 0 0 pUi (N 0 7 0 4 (U (V plq)));let m:=J 3 0 1 l (N 0 7 4 0 (U pUk));I 28 3 1 k m
lemma pUm: Aug 1 6 7 0 21 0 3:=matrix_leaf (by decide)
lemma pUn: Aug 2 9 15 0 63 1 9:=A 9 0 pBI pQL
lemma pUo: Aug 9 12 13 3 1 53 51:=let a:=A 12 0 pGj pGk;let b:=D 6 0 pQW a;let c:=G 6 0 pQW b;let d:=G 7 0 pxP pyX;let e:=A 2 3 pxk pLK;let f:=A 2 3 pxk e;let g:=E 0 0 f pnx;let h:=E 17 3 d g;let i:=A 20 3 pOA h;let j:=E 1 3 c i;let k:=E 51 3 pQK j;let l:=F 51 3 pQK k;C 51 3 pQK l
lemma pUp: M 15 18 18 16 128 0 118 0 0 0 0:=let a:=C 20 1 pUm pxT;let b:=C 2 1 pLW a;let c:=C 24 3 pIu b;let d:=X 3 0 0 pRc pvI;let e:=C 31 0 c d;let f:=K 64 4 3 pUl (N 0 0 0 9 (U (V e)));let g:=A 6 1 pyx pPc;let h:=A 6 1 pyx g;let i:=A 1 5 pyP pPd;let j:=A 1 5 pyP i;let k:=A 1 5 pyP j;let l:=C 48 3 k pUo;let m:=C 51 8 h l;let n:=C 54 9 pUn m;let o:=A 54 9 pUn n;J 0 7 9 f (N 0 0 9 0 (U o))
lemma pUq: M 2 2 1 0 0 0 2 0 15 0 0:=R (by decide)
lemma pUr: M 2 2 1 0 0 0 2 0 15 0 1:=R (by decide)
lemma pUs: M 2 2 1 0 0 0 2 0 17 0 0:=R (by decide)
lemma pUt: M 2 2 1 0 0 0 2 0 17 0 1:=R (by decide)
lemma pUu: M 2 2 1 0 0 0 2 0 19 0 0:=R (by decide)
lemma pUv: M 2 2 1 0 0 0 2 0 19 0 1:=R (by decide)
lemma pUw: M 2 2 1 0 0 0 2 0 21 0 0:=R (by decide)
lemma pUx: M 2 2 1 0 0 0 2 0 21 0 1:=R (by decide)
lemma pUy: M 8 4 4 0 2 0 24 0 15 0 0:=let a:=K 2 0 0 pUq pUr;let b:=K 2 0 0 a (N 0 15 0 2 (U pk));let c:=J 0 0 0 b (N 0 15 2 0 pK);let d:=K 2 0 0 pUs pUt;let e:=K 2 0 0 d (N 0 17 0 2 (U pk));let f:=J 0 0 0 e (N 0 17 2 0 pK);let g:=I 2 0 0 c f;let h:=K 2 0 0 pUu pUv;let i:=K 2 0 0 h (N 0 19 0 2 (U pk));let j:=J 0 0 0 i (N 0 19 2 0 pK);let k:=K 2 0 0 pUw pUx;let l:=K 2 0 0 k (N 0 21 0 2 (U pk));let m:=J 0 0 0 l (N 0 21 2 0 pK);let n:=I 2 0 0 j m;I 2 0 0 g n
lemma pUz: Aug 2 5 6 0 9 0 7:=D 7 0 pfE paw
lemma pUA: Aug 4 5 5 0 15 3 5:=let a:=C 3 0 pGa pui;X 15 0 0 phI a
lemma pUB: Aug 5 5 6 0 3 9 15:=A 15 0 phI pov
lemma pUC: M 1 2 2 0 2 0 0 0 23 0 0:=P (by decide)
lemma pUD: M 1 2 2 0 2 0 0 0 24 0 0:=P (by decide)
lemma pUE: M 1 2 2 0 2 0 0 0 25 0 0:=P (by decide)
lemma pUF: M 1 2 2 0 2 0 0 0 26 0 0:=P (by decide)
lemma pUG: M 1 2 2 0 2 0 0 0 27 0 0:=P (by decide)
lemma pUH: M 1 2 2 0 2 0 0 0 28 0 0:=P (by decide)
lemma pUI: M 1 2 2 0 2 0 0 0 29 0 0:=P (by decide)
lemma pUJ: M 1 2 2 0 2 0 0 0 30 0 0:=P (by decide)
lemma pUK: M 8 4 4 0 10 0 8 0 23 0 0:=let a:=I 2 0 0 pUC pUD;let b:=K 0 0 0 a (N 0 23 0 2 (U (V pt)));let c:=J 0 0 0 b (N 0 23 2 0 (U pL));let d:=I 2 0 0 pUE pUF;let e:=K 0 0 0 d (N 0 25 0 2 (U (V pt)));let f:=J 0 0 0 e (N 0 25 2 0 (U pL));let g:=I 10 0 0 c f;let h:=I 2 0 0 pUG pUH;let i:=K 0 0 0 h (N 0 27 0 2 (U (V pt)));let j:=J 0 0 0 i (N 0 27 2 0 (U pL));let k:=I 2 0 0 pUI pUJ;let l:=K 0 0 0 k (N 0 29 0 2 (U (V pt)));let m:=J 0 0 0 l (N 0 29 2 0 (U pL));let n:=I 10 0 0 j m;I 10 0 0 g n
lemma pUL: Aug 2 5 6 0 21 0 3:=C 3 0 pfE pni
lemma pUM: Aug 2 5 8 0 28 0 3:=A 3 0 pfE pUL
lemma pUN: M 16 9 9 0 34 8 72 0 15 0 0:=let a:=D 3 0 ptm ptm;let b:=K 24 0 0 pUy (N 0 15 0 4 (U (V a)));let c:=G 7 0 pfE pUz;let d:=C 9 0 pUz pUB;let e:=C 22 0 pnj d;let f:=C 12 0 c e;let g:=J 4 0 0 b (N 0 15 4 0 (U f));let h:=C 13 0 pnH pdz;let i:=A 13 0 pnH h;let j:=K 8 0 0 pUK (N 0 23 0 4 (U (V i)));let k:=C 5 0 pxF ptG;let l:=A 5 0 pxF k;let m:=A 5 0 pxF l;let n:=F 28 0 pUM m;let o:=C 28 0 pUM n;let p:=J 4 0 0 j (N 0 23 4 0 (U o));I 34 0 0 g p
lemma pUO: Aug 5 5 6 3 0 12 8:=B 8 2 pon pqn
lemma pUP: Aug 1 9 16 0 72 8 0:=matrix_leaf (by decide)
lemma pUQ: Aug 1 17 17 0 136 0 9:=matrix_leaf (by decide)
lemma pUR: Aug 1 12 13 0 24 11 0:=matrix_leaf (by decide)
lemma pUS: Aug 1 12 12 0 24 0 10:=matrix_leaf (by decide)
lemma pUT: Aug 2 3 6 0 6 2 3:=A 3 0 pac pdI
lemma pUU: Aug 1 3 8 1 14 0 0:=matrix_leaf (by decide)
lemma pUV: Aug 3 5 5 2 6 0 7:=C 7 2 pMH pRy
lemma pUW: Aug 3 5 6 3 6 0 6:=A 6 2 pRx pUV
lemma pUX: Aug 2 8 8 4 8 2 4:=C 4 3 pFm pCZ
lemma pUY: Aug 2 8 9 4 12 2 4:=A 4 4 pAR pUX
lemma pUZ: Aug 3 5 6 0 4 12 3:=D 3 0 pin pin
lemma pVa: Aug 2 3 5 3 3 0 0:=A 0 2 pbX pge
lemma pVb: Aug 3 5 5 2 11 0 4:=C 4 2 pxi pqN
lemma pVc: Aug 2 18 31 4 274 0 12:=let a:=A 12 4 pCi pCJ;let b:=A 12 4 pCi a;let c:=A 12 4 pCi b;let d:=A 12 4 pCi c;let e:=A 12 4 pCi d;let f:=A 12 4 pCi e;let g:=A 12 4 pCi f;let h:=A 12 4 pCi g;let i:=A 12 4 pCi h;let j:=A 12 4 pCi i;let k:=A 12 4 pCi j;let l:=A 12 4 pCi k;A 12 4 pCi l
lemma pVd: Aug 1 3 18 0 28 9 0:=matrix_leaf (by decide)
lemma pVe: Aug 3 8 16 0 56 25 1:=let a:=C 1 0 pAD pDX;let b:=A 1 0 pAD a;let c:=A 1 0 pAD b;let d:=A 1 0 pAD c;X 56 0 0 pMA d
lemma pVf: Aug 3 16 18 2 126 26 0:=let a:=A 1 2 pac pLp;let b:=A 1 2 pac a;let c:=A 1 2 pac b;let d:=A 1 2 pac c;let e:=A 1 2 pac d;let f:=A 1 2 pac e;let g:=A 1 2 pac f;let h:=A 1 2 pac g;let i:=A 1 2 pac h;let j:=A 1 2 pac i;let k:=A 1 2 pac j;let l:=D 25 0 pVe pVe;C 0 0 k l
lemma pVg: Aug 2 18 28 2 248 0 15:=let a:=A 15 2 pPG pPL;A 15 2 pPG a
lemma pVh: Aug 2 4 13 0 18 17 0:=let a:=A 0 0 pcC pIi;let b:=A 0 0 pcC a;A 0 0 pcR b
lemma pVi: Aug 2 4 18 0 38 17 0:=let a:=A 0 0 pcR pVh;let b:=A 0 0 pcR a;let c:=A 0 0 pcR b;let d:=A 0 0 pcR c;A 0 0 pcR d
lemma pVj: Aug 1 4 16 0 4 15 0:=matrix_leaf (by decide)
lemma pVk: Aug 1 4 12 1 33 0 0:=matrix_leaf (by decide)
lemma pVl: Aug 4 4 6 0 2 4 12:=A 12 0 pgW ptm
lemma pVm: Aug 1 4 8 1 21 0 0:=matrix_leaf (by decide)
lemma pVn: Aug 2 4 8 0 22 5 0:=let a:=A 0 0 pcR pnf;A 0 0 pcR a
lemma pVo: Aug 4 4 6 0 1 5 12:=A 12 0 pgW pgZ
lemma pVp: Aug 4 14 14 4 47 0 34:=let a:=Z 1 0 0 pgX pNa;let b:=A 0 0 pgD a;let c:=A 12 0 pgW pVl;let d:=A 12 0 pgW c;let e:=A 12 0 pgW d;let f:=A 12 0 pgW e;let g:=A 12 0 pgW f;let h:=B 1 0 pVo ppo;let i:=C 22 0 pVn h;let j:=A 22 0 pVn i;let k:=A 21 0 pVm j;let l:=C 1 1 g k;let m:=C 32 1 pVk l;let n:=C 0 2 pMU m;C 34 3 b n
lemma pVq: Aug 4 18 24 4 184 0 34:=let a:=A 0 0 pcR pQg;let b:=A 0 0 pcR a;let c:=A 0 0 pcR b;let d:=A 0 0 pcR c;let e:=C 0 4 pMR pVp;let f:=A 0 4 pMR e;let g:=C 34 4 d f;let h:=C 0 4 pVj g;let i:=A 0 4 pVj h;let j:=C 34 4 pVi i;let k:=A 34 4 pVi j;let l:=A 34 4 pVi k;A 34 4 pVi l
lemma pVr: Aug 2 18 20 6 156 0 9:=let a:=D 10 4 pPp pPC;G 9 5 pPp a
lemma pVs: Aug 2 2 15 0 9 21 0:=A 0 0 pj pDl
lemma pVt: Aug 2 16 18 9 119 2 0:=let a:=G 0 1 pb pQO;let b:=G 0 1 pb a;let c:=A 3 4 pFm pUX;let d:=D 1 5 pEV c;let e:=C 3 6 pHQ d;let f:=A 2 7 pHQ e;let g:=C 1 8 pDi f;let h:=C 2 8 pHO g;let i:=A 2 8 pHO h;let j:=C 1 8 pDk i;let k:=C 2 8 pHM j;let l:=A 2 8 pHM k;let m:=C 1 8 pVs l;let n:=C 2 8 pHK m;C 0 8 b n
lemma pVu: Aug 2 16 17 0 136 17 0:=C 0 0 pDb pDQ
lemma pVv: Aug 1 16 16 0 112 0 9:=matrix_leaf (by decide)
lemma pVw: Aug 2 6 6 1 21 0 3:=C 3 1 pyb pOP
lemma pVx: Aug 2 8 8 1 36 0 5:=let a:=A 3 1 pyb pVw;let b:=C 0 1 pyd a;C 5 1 pyR b
lemma pVy: Aug 2 10 10 1 55 0 7:=let a:=A 5 1 pyR pVx;let b:=C 0 1 pAE a;C 7 1 pFl b
lemma pVz: Aug 2 12 12 1 78 0 9:=let a:=A 7 1 pFl pVy;let b:=C 0 1 pAG a;C 9 1 pHO b
lemma pVA: Aug 1 12 12 0 60 0 7:=matrix_leaf (by decide)
lemma pVB: Aug 1 10 12 0 50 7 0:=matrix_leaf (by decide)
lemma pVC: Aug 1 10 10 0 40 0 6:=matrix_leaf (by decide)
lemma pVD: Aug 1 8 10 0 32 6 0:=matrix_leaf (by decide)
lemma pVE: Aug 1 8 8 0 24 0 5:=matrix_leaf (by decide)
lemma pVF: Aug 1 6 8 0 18 5 0:=matrix_leaf (by decide)
lemma pVG: Aug 1 6 6 0 12 0 4:=matrix_leaf (by decide)
lemma pVH: Aug 1 4 6 0 8 4 0:=matrix_leaf (by decide)
lemma pVI: Aug 10 11 12 5 67 45 0:=let a:=B 0 0 pAf pdz;let b:=C 6 2 pVH a;let c:=B 19 2 pVw b;let d:=C 9 3 pVG c;let e:=B 0 3 pye d;let f:=C 15 3 pVF e;let g:=B 33 3 pVx f;let h:=C 20 4 pVE g;let i:=B 0 4 pAJ h;let j:=C 28 4 pVD i;let k:=B 51 4 pVy j;let l:=C 35 5 pVC k;B 0 5 pAK l
lemma pVJ: Aug 14 16 16 8 128 1 89:=let a:=C 1 1 pEY pFw;let b:=C 7 1 pAR a;let c:=A 7 1 pAR b;let d:=C 1 1 pFa c;let e:=C 9 1 pAQ d;let f:=A 9 1 pAQ e;let g:=C 1 1 pFt f;let h:=C 11 1 pCA g;let i:=A 11 1 pCA h;let j:=C 1 1 pKU i;let k:=C 13 1 pCs j;let l:=C 1 1 pKV k;let m:=D 12 0 pDS pAL;let n:=C 14 0 pDA m;let o:=A 9 1 pHO pVz;let p:=C 0 1 pDS o;let q:=C 11 1 pCS p;let r:=C 45 5 pVB pVI;let s:=B 73 5 pVz r;let t:=C 54 6 pVA s;let u:=B 0 6 pAL t;let v:=C 66 6 pLj u;let w:=B 99 6 q v;let x:=B 0 7 n w;B 89 7 l x
lemma pVK: Aug 18 18 18 9 0 136 162:=let a:=A 0 0 pDb pVu;let b:=C 17 0 pPG a;let c:=D 11 1 pDS pFq;let d:=C 13 1 pDA c;let e:=A 13 1 pDA d;let f:=D 13 1 pDU e;let g:=C 15 1 pDy f;let h:=A 15 1 pDy g;let i:=A 0 0 pDh pPJ;let j:=C 15 0 pDJ i;let k:=B 128 8 j pVJ;let l:=C 104 8 pVv k;let m:=B 0 8 h l;let n:=C 119 9 pKY m;B 162 9 b n
lemma pVL: Aug 18 22 22 33 0 142 164:=let a:=C 0 3 pQd pPA;let b:=D 9 3 pPo a;let c:=C 0 4 pCl b;let d:=A 0 4 pCl c;let e:=C 8 4 pPp d;let f:=A 7 5 pPp e;let g:=A 6 6 pPp f;let h:=C 0 1 pDT pLi;let i:=C 14 1 pDJ h;let j:=C 0 1 pQe i;let k:=C 16 1 pPG j;let l:=A 16 1 pPG k;let m:=C 1 9 pPR pVt;let n:=C 126 9 m pVK;let o:=C 162 19 l n;let p:=C 136 20 pVr o;C 164 26 g p
lemma pVM: Aug 18 30 31 62 0 216 177:=let a:=D 1 0 phc phc;let b:=A 1 0 plz a;let c:=A 1 0 pdf b;let d:=A 0 0 plF c;let e:=A 0 0 pSE pVe;let f:=D 25 2 e pVf;let g:=G 24 3 d f;let h:=A 24 4 pVd g;let i:=A 34 4 pVi pVq;let j:=G 8 6 pPp pVr;let k:=C 135 33 j pVL;let l:=C 167 40 pPE k;let m:=A 162 45 pPE l;let n:=C 151 50 i m;let o:=C 194 54 pVg n;let p:=A 192 56 pVg o;C 177 58 h p
lemma pVN: Aug 18 31 56 114 0 333 164:=let a:=C 212 62 pVc pVM;let b:=A 208 66 pVc a;let c:=A 204 70 pVc b;let d:=A 200 74 pVc c;let e:=A 196 78 pVc d;let f:=A 192 82 pVc e;let g:=A 188 86 pVc f;let h:=A 184 90 pVc g;let i:=A 180 94 pVc h;let j:=A 176 98 pVc i;let k:=A 172 102 pVc j;let l:=A 168 106 pVc k;A 164 110 pVc l
lemma pVO: M 31 18 140 278 841 0 0 0 0 0 0:=let a:=K 64 0 8 pUN (N 0 15 0 9 (U (V pwF)));let b:=A 8 0 pPw pQL;let c:=C 56 7 b prX;let d:=C 64 8 pQM c;let e:=A 64 8 pUP d;let f:=J 0 8 8 a (N 0 15 9 0 (U e));let g:=I 112 16 16 pUp f;let h:=K 212 32 34 g (N 0 0 0 18 (U (V (U pwk))));let i:=K 142 66 70 h (N 0 0 0 35 (U pwN));let j:=A 160 114 pVc pVN;let k:=A 156 118 pVc j;let l:=A 152 122 pVc k;let m:=A 148 126 pVc l;let n:=A 144 130 pVc m;let o:=A 140 134 pVc n;let p:=A 136 138 pVc o;K 0 136 142 i (N 0 0 0 70 (U p))
lemma pVP: Aug 18 125 140 1121 0 0 0:=let a:=I 188 58 28 pKd pLS;let b:=A 163 107 pMf pNZ;let c:=A 153 117 pMf b;let d:=K 211 86 127 a (N 1 47 0 34 (U (V c)));let e:=I 108 233 213 pIH d;let f:=K 0 446 395 e pTP;(U (combine (by decide) f pVO))
lemma pVQ: Aug 1 4 5 1 12 0 0:=matrix_leaf (by decide)
lemma pVR: Aug 4 5 6 1 5 3 12:=A 12 0 pVQ pdp
lemma pVS: Aug 3 5 6 1 5 3 8:=D 8 0 pnN plz
lemma pVT: Aug 5 5 6 1 5 9 11:=X 5 0 1 pfT pVS
lemma pVU: Aug 5 6 9 4 9 18 5:=C 5 2 puh pGc
lemma pVV: Aug 4 5 6 3 3 3 9:=C 9 2 pas pct
lemma pVW: Aug 5 5 6 3 3 9 8:=B 8 2 pls ptI
lemma pVX: Aug 5 6 9 6 12 17 0:=B 0 3 pVV pVW
lemma pVY: Aug 3 5 6 0 7 3 9:=D 9 0 plz plw
lemma pVZ: Aug 5 5 6 1 6 8 11:=X 6 1 0 pCB pVY
lemma pWa: Aug 5 6 9 2 9 21 7:=C 7 1 puj pVZ
lemma pWb: Aug 3 5 6 1 4 6 6:=C 6 1 pdF pgw
lemma pWc: Aug 5 5 6 1 4 10 11:=X 4 0 1 pLI pWb
lemma pWd: Aug 5 5 6 2 2 8 12:=B 12 1 pnO pnO
lemma pWe: Aug 3 4 5 2 6 3 2:=B 2 1 pC pbg
lemma pWf: Aug 5 5 6 3 5 7 8:=B 8 2 pEI ptz
lemma pWg: Aug 5 6 10 6 10 16 4:=D 4 3 pWf pWf
lemma pWh: Aug 5 5 6 2 5 5 12:=L 12 1 pGb pGb
lemma pWi: Aug 6 10 10 9 39 7 8:=let a:=T 4 1 pWh pVZ;E 7 3 pWg a
lemma pWj: Aug 12 19 19 61 117 0 0:=let a:=B 6 2 pe pdk;let b:=D 4 2 a puh;let c:=B 4 1 pVR pVT;let d:=E 8 2 b c;let e:=E 7 4 pqM pVU;let f:=B 29 6 d e;let g:=B 6 6 pVX pVX;let h:=C 9 0 pqf pcO;let i:=C 9 0 h pUB;let j:=B 6 0 ppk i;let k:=B 31 3 g j;let l:=C 0 15 f k;let m:=C 9 1 ppj pWc;let n:=B 7 2 pWa m;let o:=B 1 2 prz pWd;let p:=B 4 2 pWe pWe;let q:=L 5 0 pqQ ptx;let r:=C 1 5 p q;let s:=B 6 9 o r;let t:=B 27 12 n s;let u:=B 30 9 pWi pWi;let v:=C 0 18 t u;E 0 34 l v
lemma pWk: Aug 5 5 9 5 10 18 0:=B 0 5 pRM pqr
lemma pWl: Aug 4 5 5 3 6 3 5:=E 3 2 pau pgs
lemma pWm: Aug 5 5 9 3 4 20 6:=C 6 0 pWl plm
lemma pWn: Aug 4 5 5 0 9 2 11:=let a:=B 2 0 paH paq;let b:=C 7 0 a pcA;E 2 0 phd b
lemma pWo: Aug 3 5 5 2 3 4 5:=let a:=G 2 1 pB pcJ;F 4 1 a phE
lemma pWp: Aug 2 3 3 0 2 1 4:=E 1 0 pab pc
lemma pWq: Aug 3 5 5 1 5 3 7:=let a:=G 4 0 paq pWp;E 3 1 a pdQ
lemma pWr: Aug 5 5 5 2 4 5 11:=X 4 1 1 pgr pWq
lemma pWs: Aug 5 5 6 2 4 6 12:=B 12 1 pGb pGb
lemma pWt: Aug 10 11 19 30 26 63 0:=let a:=X 3 0 2 pcg pWo;let b:=C 7 2 pWn a;let c:=B 2 2 pWm b;let d:=B 3 1 pqK pWc;let e:=B 2 3 puq pIM;let f:=B 10 5 d e;let g:=B 34 7 c f;let h:=Z 5 5 0 (U pdS) (V pkk);let i:=T 4 2 psX pWr;let j:=E 5 2 h i;let k:=C 3 2 pWf pWs;let l:=E 5 5 pWg k;let m:=O 29 11 j l;B 0 18 g m
lemma pWu: Aug 19 19 35 178 0 0 0:=let a:=D 3 1 pgZ pfY;let b:=E 6 2 a ptA;let c:=O 27 9 b pqT;let d:=B 5 5 pWk pWk;let e:=B 7 2 pWa pWa;let f:=B 32 4 d e;let g:=C 0 14 c f;let h:=E 0 30 g pWt;let i:=B 61 61 h pWj;A 0 117 pWj i
lemma pWv: Aug 3 3 4 1 2 5 2:=B 2 0 pcJ pad
lemma pWw: Aug 2 3 3 0 5 0 3:=C 3 0 phV pB
lemma pWx: Aug 3 3 5 0 3 4 5:=H 5 0 pWw pbq
lemma pWy: Aug 3 5 5 0 7 3 8:=E 3 0 pcf pWx
lemma pWz: Aug 5 5 5 2 5 5 10:=X 5 2 0 per pWy
lemma pWA: Aug 5 5 9 3 9 10 9:=let a:=C 3 1 pbz pfO;let b:=E 4 1 pnA a;A 9 2 b pWz
lemma pWB: Aug 5 5 9 3 8 9 10:=A 10 2 psT pWr
lemma pWC: Aug 9 10 18 22 25 22 23:=let a:=C 1 0 ptd pc;let b:=D 3 1 pF a;let c:=B 1 0 pc pbQ;let d:=C 5 1 c pWv;let e:=E 4 1 b d;let f:=G 7 2 paL e;let g:=F 7 3 f pWA;let h:=G 8 1 paT pfY;let i:=E 6 3 h pWB;let j:=B 11 5 g i;let k:=G 4 3 ptj ped;let l:=F 6 5 k pto;let m:=A 12 0 psT pkE;let n:=E 6 1 pdA m;let o:=B 11 1 l n;D 23 11 j o
lemma pWD: Aug 2 3 5 1 4 0 3:=let a:=E 0 1 pab pA;G 3 1 paq a
lemma pWE: Aug 3 5 5 2 3 3 6:=F 3 1 pWD pdQ
lemma pWF: Aug 10 10 18 25 22 25 24:=let a:=E 2 3 pau pOR;let b:=G 2 1 pr pcJ;let c:=Y 3 0 1 pdH b;let d:=X 2 1 1 c phF;let e:=A 6 2 a d;let f:=D 5 5 e pto;let g:=E 8 11 ptH f;let h:=X 3 0 2 pcg pWE;let i:=A 10 2 pbw h;let j:=S 9 0 ptz pph;let k:=D 9 2 i j;let l:=S 9 0 ptI pph;let m:=D 8 2 psY l;let n:=E 11 5 k m;L 24 10 g n
lemma pWG: Aug 10 18 19 47 47 47 0:=B 0 25 pWC pWF
lemma pWH: Aug 18 19 20 94 94 0 0:=B 0 47 pWG pWG
lemma pWI: Aug 19 20 36 188 0 0 0:=B 0 94 pWH pWH
lemma pWJ: Aug 5 5 7 2 7 15 5:=C 5 0 per pdh
lemma pWK: Aug 4 6 7 2 7 9 8:=let a:=C 3 0 pbg pem;C 8 1 a por
lemma pWL: Aug 3 5 6 1 7 3 7:=D 7 0 pmz pno
lemma pWM: Aug 4 5 6 1 9 7 6:=B 6 0 pal pfA
lemma pWN: Aug 6 8 9 4 33 12 6:=let a:=B 8 1 prB pWM;B 6 2 pur a
lemma pWO: Aug 3 4 5 4 2 1 2:=C 2 3 par pdC
lemma pWP: Aug 5 6 7 2 6 13 10:=B 10 1 ptP pqg
lemma pWQ: Aug 5 5 8 1 6 18 8:=C 8 0 pmA pph
lemma pWR: Aug 5 6 8 2 6 16 10:=B 10 1 pqg pqg
lemma pWS: Aug 6 8 10 4 36 17 4:=B 4 2 pWR pus
lemma pWT: Aug 11 15 19 35 102 34 0:=let a:=L 6 0 peg paY;let b:=C 5 1 pgM a;let c:=B 6 2 b pWJ;let d:=B 10 0 pvv pui;let e:=B 6 1 pWL d;let f:=B 5 2 pWK e;let g:=B 23 4 c f;let h:=B 3 2 poL phC;let i:=B 29 4 h pWN;let j:=B 16 8 g i;let k:=E 1 4 pau pWO;let l:=O 5 5 pqS k;let m:=B 0 3 ppm poJ;let n:=T 3 4 l m;let o:=B 4 2 pWP pWP;let p:=B 17 4 n o;let q:=B 4 1 phC pWQ;let r:=B 33 4 q pWS;let s:=B 18 7 p r;B 0 20 j s
lemma pWU: Aug 3 4 6 0 6 3 7:=A 7 0 pdx pdy
lemma pWV: Aug 4 5 6 3 10 1 6:=C 6 1 pEv phw
lemma pWW: Aug 5 6 7 3 4 12 10:=B 10 3 pyO pWV
lemma pWX: Aug 1 3 4 0 4 3 0:=matrix_leaf (by decide)
lemma pWY: Aug 3 3 4 0 4 7 1:=X 4 0 0 pWX pD
lemma pWZ: Aug 5 6 7 2 8 16 6:=B 6 1 pWL pqL
lemma pXa: Aug 5 6 7 2 7 18 5:=B 5 2 pVY puq
lemma pXb: Aug 3 5 6 1 12 6 2:=B 2 0 phE pqR
lemma pXc: Aug 5 6 7 2 7 11 11:=B 11 1 pXb pqi
lemma pXd: Aug 6 7 10 4 29 16 5:=B 5 2 pXa pXc
lemma pXe: Aug 3 5 6 2 5 3 6:=C 6 1 plr pfy
lemma pXf: Aug 5 6 7 4 7 15 3:=B 3 2 pXe puq
lemma pXg: Aug 5 6 7 3 8 11 8:=B 8 2 pMI pgj
lemma pXh: Aug 4 6 8 2 7 14 6:=D 6 1 ptS pke
lemma pXi: Aug 4 4 6 1 4 8 6:=A 6 0 peg pef
lemma pXj: Aug 4 6 6 2 11 3 9:=E 3 1 pJL pXi
lemma pXk: Aug 3 4 6 1 3 7 4:=C 4 1 pdZ paO
lemma pXl: Aug 4 6 6 2 11 2 10:=E 2 1 pXk ptN
lemma pXm: Aug 12 15 19 41 96 31 0:=let a:=B 8 1 pw pw;let b:=C 4 2 pWU a;let c:=B 2 3 b pWW;let d:=D 6 0 pba pWY;let e:=C 5 1 d pts;let f:=B 6 2 e pWZ;let g:=B 23 4 c f;let h:=B 23 5 pul pul;let i:=B 15 10 g h;let j:=B 4 3 pXf pXg;let k:=B 22 7 pXd j;let l:=B 9 2 pXj pXl;let m:=B 3 4 pXh l;let n:=B 7 2 puk ptU;let o:=B 28 5 m n;let p:=B 16 11 k o;B 0 22 i p
lemma pXn: Aug 5 5 7 3 3 16 5:=B 5 1 pOf phB
lemma pXo: Aug 5 6 7 4 10 9 6:=let a:=B 2 1 pdQ pdQ;B 6 2 a puw
lemma pXp: Aug 2 5 5 2 10 1 1:=F 1 2 pfE pdM
lemma pXq: Aug 5 5 7 2 4 11 10:=A 10 0 pXp pkk
lemma pXr: Aug 5 5 7 1 5 20 5:=let a:=C 1 1 pno pdn;E 20 1 pwv a
lemma pXs: Aug 5 6 7 2 12 15 4:=B 4 1 pVS pfj
lemma pXt: Aug 4 5 6 0 7 4 12:=C 12 0 ppc pej
lemma pXu: Aug 5 6 8 2 8 21 5:=B 5 2 pXt puq
lemma pXv: Aug 11 15 19 35 110 28 0:=let a:=E 0 0 ptu paJ;let b:=B 3 3 pcD a;let c:=C 8 3 pui b;let d:=B 0 3 c pXn;let e:=B 6 2 pgJ pdk;let f:=B 1 2 ptN e;let g:=B 7 4 f pXo;let h:=B 15 7 d g;let i:=B 2 2 plj puA;let j:=B 30 4 i pWN;let k:=B 13 7 h j;let l:=B 3 1 pXq pXr;let m:=B 10 2 pXs pXs;let n:=B 27 4 l m;let o:=B 1 2 puA puA;let p:=B 6 2 pXu pXu;let q:=B 38 4 o p;let r:=B 15 8 n q;B 0 15 k r
lemma pXw: Aug 3 5 6 1 9 3 6:=C 6 1 pdF pfP
lemma pXx: Aug 5 6 7 2 4 17 8:=B 8 1 pXw prB
lemma pXy: Aug 6 7 9 3 31 15 3:=let a:=C 7 1 ptY pke;B 3 2 a pXx
lemma pXz: Aug 19 23 30 141 0 141 0:=let a:=B 61 41 pWT pXm;let b:=B 28 3 pXy pXy;let c:=B 21 9 b put;let d:=B 1 2 pug pqd;let e:=F 3 0 pqz pWU;let f:=B 10 1 e ppj;let g:=B 6 1 pXa f;let h:=B 28 3 d g;let i:=B 32 4 pWS pWS;let j:=B 27 8 h i;let k:=B 0 15 c j;let l:=B 80 30 pXv k;B 0 65 a l
lemma pXA: Aug 19 30 46 282 0 0 0:=D 0 141 pXz pXz
lemma pXB: Aug 1 19 31 0 218 0 12:=matrix_leaf (by decide)
lemma pXC: Aug 1 2 19 1 18 0 0:=matrix_leaf (by decide)
lemma pXD: Aug 2 2 19 0 19 19 0:=H 0 0 pj pPG
lemma pXE: Aug 1 2 18 0 0 18 0:=matrix_leaf (by decide)
lemma pXF: Aug 2 2 15 0 11 19 0:=A 0 0 pj pDL
lemma pXG: Aug 2 19 20 0 190 0 19:=let a:=D 19 0 pPk pDx;let b:=F 0 0 pXE a;let c:=C 0 0 pXE b;D 19 0 pXD c
lemma pXH: Aug 2 19 22 0 209 0 19:=G 19 0 pXD pXG
lemma pXI: Aug 2 19 23 1 209 0 18:=A 18 0 pXC pXH
lemma pXJ: Aug 2 19 31 9 209 0 10:=let a:=A 17 1 pXC pXI;let b:=A 16 2 pXC a;let c:=A 15 3 pXC b;let d:=A 14 4 pXC c;let e:=A 13 5 pXC d;let f:=A 12 6 pXC e;let g:=A 11 7 pXC f;A 10 8 pXC g
lemma pXK: Aug 2 19 24 0 228 0 19:=G 19 0 pXD pXH
lemma pXL: Aug 2 19 26 0 247 0 19:=G 19 0 pXD pXK
lemma pXM: Aug 2 19 21 1 190 0 18:=A 18 0 pXC pXG
lemma pXN: Aug 2 2 17 0 1 16 2:=A 2 0 pa pQe
lemma pXO: Aug 1 2 17 1 16 0 0:=matrix_leaf (by decide)
lemma pXP: Aug 2 19 19 1 171 0 18:=let a:=A 2 0 pa pXN;let b:=A 2 0 pa a;let c:=D 17 0 pPF pVu;let d:=A 16 0 pXO c;F 0 1 b d
lemma pXQ: Aug 2 2 17 0 3 14 2:=A 2 0 pa pPW
lemma pXR: Aug 2 19 24 8 152 0 11:=let a:=A 2 0 pa pXQ;let b:=A 2 0 pa a;let c:=D 15 0 pDI pPJ;let d:=A 14 0 pPH c;let e:=F 0 1 pXN d;let f:=A 15 1 pXO e;let g:=A 14 2 pXO f;let h:=F 0 3 b g;let i:=A 15 3 pXC h;let j:=A 14 4 pXC i;let k:=A 13 5 pXC j;let l:=A 12 6 pXC k;A 11 7 pXC l
lemma pXS: Aug 2 2 11 0 5 6 2:=let a:=S 2 0 pa pCw;A 2 0 pa a
lemma pXT: Aug 2 2 12 0 5 7 2:=A 2 0 pa pXS
lemma pXU: Aug 2 2 17 0 5 12 2:=let a:=A 2 0 pa pXT;let b:=A 2 0 pa a;let c:=A 2 0 pa b;let d:=A 2 0 pa c;A 2 0 pa d
lemma pXV: Aug 2 17 18 5 102 1 12:=let a:=A 12 1 pDB pPP;let b:=A 11 1 pPO a;let c:=F 1 2 pPV b;let d:=A 12 2 pPH c;let e:=A 11 3 pPH d;let f:=F 1 4 pXU e;A 12 4 pXO f
lemma pXW: Aug 1 19 19 0 95 0 14:=matrix_leaf (by decide)
lemma pXX: Aug 1 3 18 0 9 15 0:=matrix_leaf (by decide)
lemma pXY: Aug 1 3 17 0 9 14 0:=matrix_leaf (by decide)
lemma pXZ: Aug 1 3 14 1 26 0 0:=matrix_leaf (by decide)
lemma pYa: Aug 1 3 11 1 20 0 0:=matrix_leaf (by decide)
lemma pYb: Aug 1 3 8 0 15 3 0:=matrix_leaf (by decide)
lemma pYc: Aug 3 11 12 6 24 0 15:=let a:=A 6 3 pMH pUW;let b:=A 5 3 pRx a;let c:=Y 0 0 4 pjo b;let d:=A 11 4 pYb c;let e:=A 10 4 pUU d;let f:=A 10 5 pYb e;let g:=F 0 5 pjp f;A 15 5 pYa g
lemma pYd: Aug 3 11 13 6 28 0 15:=A 15 6 pLo pYc
lemma pYe: Aug 3 16 16 9 45 0 21:=let a:=A 3 0 pac plN;let b:=A 3 0 pac a;let c:=A 3 0 pac b;let d:=A 3 0 pac c;let e:=A 3 0 pac d;let f:=A 3 0 pac e;let g:=A 3 0 pac f;let h:=A 3 0 pac g;let i:=A 3 0 pac h;let j:=S 6 0 pbZ pjq;let k:=A 14 6 pYa pYd;let l:=Y 0 0 7 j k;let m:=A 19 7 pXZ l;let n:=A 18 8 pXZ m;F 0 9 i n
lemma pYf: Aug 2 5 5 2 5 1 3:=Y 1 1 1 pdL pbW
lemma pYg: Aug 2 7 9 2 21 1 5:=let a:=A 6 1 pAd pBE;A 5 1 pyA a
lemma pYh: Aug 2 9 10 2 27 2 7:=let a:=F 1 2 pHb pYg;A 7 2 pBI a
lemma pYi: Aug 2 9 11 2 27 3 7:=A 7 2 pBI pYh
lemma pYj: Aug 2 11 11 3 33 2 8:=F 2 2 pCW pYi
lemma pYk: Aug 1 14 14 0 56 0 10:=matrix_leaf (by decide)
lemma pYl: Aug 1 3 13 0 21 6 0:=matrix_leaf (by decide)
lemma pYm: Aug 1 3 13 0 6 11 0:=matrix_leaf (by decide)
lemma pYn: Aug 1 3 12 0 6 10 0:=matrix_leaf (by decide)
lemma pYo: Aug 1 11 13 0 55 8 0:=matrix_leaf (by decide)
lemma pYp: Aug 2 11 12 5 39 1 5:=let a:=A 4 4 pAR pUY;let b:=Y 1 1 4 piF a;let c:=A 5 5 pAQ b;let d:=F 1 5 pOv c;A 5 5 pHP d
lemma pYq: Aug 1 3 7 0 6 5 0:=matrix_leaf (by decide)
lemma pYr: Aug 3 11 11 7 38 3 5:=let a:=A 2 1 pac piJ;let b:=A 2 1 pac a;let c:=A 2 1 pac b;let d:=F 1 4 pGL pWO;let e:=C 1 4 pGL d;let f:=C 5 4 pHu e;let g:=F 1 5 pYq f;let h:=C 1 5 pYq g;let i:=C 4 5 piJ h;let j:=F 3 6 pxV i;let k:=C 3 6 pxV j;let l:=A 3 6 pxV k;F 3 6 c l
lemma pYs: Aug 3 4 5 4 5 0 1:=let a:=Z 0 0 3 (V (U pbp)) (U (V pes));C 1 3 pah a
lemma pYt: Aug 8 9 9 25 6 0 0:=let a:=C 0 1 pl pC;let b:=A 0 2 pdw a;let c:=A 0 2 pdw b;let d:=A 2 2 piu poI;let e:=B 1 4 pYs pYs;let f:=C 0 8 d e;let g:=C 1 10 c f;let h:=F 0 12 pMs g;let i:=C 0 12 pMs h;let j:=A 1 1 pce pyV;let k:=B 1 3 pnN pqP;let l:=A 1 4 pGL k;let m:=X 2 2 3 pYf prt;let n:=C 0 5 pkx m;let o:=C 4 8 l n;let p:=C 0 12 j o;E 0 13 i p
lemma pYu: Aug 10 11 11 38 7 0 0:=let a:=A 4 2 pyA pyE;let b:=A 3 3 pyA a;let c:=Y 0 1 4 piE b;let d:=A 3 5 pPw c;let e:=F 0 6 pOw d;let f:=C 0 6 pOw e;let g:=F 3 1 pyb pGr;let h:=C 3 1 pyb g;let i:=A 3 1 pyb h;let j:=Y 3 1 1 piD i;let k:=A 4 2 pyR j;let l:=D 2 2 piE k;let m:=B 2 25 pEJ pYt;let n:=C 0 29 l m;E 0 32 f n
lemma pYv: Aug 14 14 16 58 7 11 28:=let a:=A 7 2 pDc pGE;let b:=F 1 2 pPt a;let c:=A 9 2 pDd b;let d:=F 1 2 pPu c;let e:=F 0 6 pYn pYc;let f:=A 15 6 pLm e;let g:=F 0 6 pYm f;let h:=A 15 6 pYl g;let i:=A 5 5 pHP pYp;let j:=B 0 38 pYr pYu;let k:=F 0 45 i j;let l:=A 5 50 pYo k;let m:=E 6 50 h l;let n:=X 0 0 56 pYk m;H 28 56 d n
lemma pYw: Aug 16 16 18 75 7 11 40:=let a:=F 1 3 pSe pCI;let b:=A 11 3 pSf a;let c:=F 1 3 pCl b;let d:=A 8 3 pDC pYj;let e:=A 7 3 pRF d;let f:=Y 2 1 4 piN e;let g:=A 7 5 pPO f;let h:=F 2 6 pHX g;let i:=G 6 6 pPq h;let j:=Y 1 1 7 piP i;let k:=A 8 6 pCs pTv;let l:=F 5 58 k pYv;let m:=X 0 8 64 j l;H 40 72 c m
lemma pYx: Aug 19 19 21 96 0 27 76:=let a:=A 21 9 pTa pYe;let b:=F 0 9 pXY a;let c:=A 21 9 pSZ b;let d:=F 0 9 pXX c;let e:=A 21 9 pSX d;let f:=A 3 9 pCS pTp;let g:=F 1 9 pPS f;let h:=G 2 10 pPo g;let i:=F 0 75 h pYw;let j:=A 42 86 pKY i;let k:=E 9 86 e j;let l:=X 0 0 95 pXW k;A 76 95 pXP l
lemma pYy: Aug 19 23 23 115 0 27 95:=let a:=A 1 1 pa pSR;let b:=A 1 1 pa a;let c:=A 14 1 pDz pPK;let d:=A 13 1 pPH c;let e:=F 1 2 pXQ d;let f:=A 14 2 pXO e;let g:=A 13 3 pXO f;let h:=F 0 4 b g;let i:=A 13 5 pXC h;let j:=A 12 6 pXC i;let k:=A 11 7 pXC j;let l:=A 10 8 pXC k;let m:=A 1 1 pa pTf;let n:=A 1 1 pa m;let o:=A 11 5 pXO pXV;let p:=F 0 6 n o;let q:=A 11 7 pXC p;let r:=A 10 8 pXC q;let s:=F 18 96 r pYx;let t:=A 85 105 pXM s;F 27 106 l t
lemma pYz: Aug 19 27 27 135 0 45 113:=let a:=A 17 1 pXC pXP;let b:=A 16 2 pXC a;let c:=A 15 3 pXC b;let d:=A 14 4 pXC c;let e:=A 13 5 pXC d;let f:=A 12 6 pXC e;let g:=A 11 7 pXC f;let h:=A 10 8 pXC g;let i:=A 18 0 pXC pXK;let j:=A 10 8 pXC pXR;let k:=A 94 115 pXI pYy;let l:=F 36 116 j k;let m:=A 103 125 i l;F 45 126 h m
lemma pYA: Aug 19 29 31 146 0 72 121:=let a:=G 19 0 pXD pXL;let b:=A 18 0 pXC a;let c:=A 17 1 pXC pXM;let d:=A 16 2 pXC c;let e:=A 15 3 pXC d;let f:=A 14 4 pXC e;let g:=A 13 5 pXC f;let h:=A 12 6 pXC g;let i:=A 11 7 pXC h;let j:=A 10 8 pXC i;let k:=A 18 0 pXC pXL;let l:=A 112 135 k pYz;let m:=F 54 136 j l;A 121 145 b m
lemma pYB: Aug 2 3 9 0 18 3 1:=Z 1 0 0 pca pNb
lemma pYC: Aug 2 3 19 1 28 12 0:=let a:=A 0 0 pA pYB;let b:=A 0 1 pc a;let c:=A 0 1 pc b;let d:=A 0 1 pc c;A 0 1 pc d
lemma pYD: Aug 1 3 18 0 6 16 0:=matrix_leaf (by decide)
lemma pYE: Aug 2 3 15 2 3 11 1:=let a:=A 1 2 pac pHA;A 1 2 pac a
lemma pYF: Aug 3 5 8 0 14 14 1:=C 1 0 pdf phc
lemma pYG: Aug 3 10 11 0 36 20 2:=let a:=D 14 0 pYF pYF;C 2 0 pip a
lemma pYH: Aug 3 15 15 3 69 2 23:=let a:=A 2 0 pai pmp;let b:=A 2 0 pai a;let c:=A 2 0 pai b;let d:=A 2 0 pai c;let e:=A 2 0 pai d;let f:=A 2 0 pai e;let g:=A 2 0 pai f;let h:=A 1 0 pcb pOq;let i:=A 0 0 pbV h;let j:=D 19 0 i pYG;let k:=F 2 1 pTb j;let l:=A 22 1 g k;F 2 1 pYE l
lemma pYI: Aug 3 19 20 7 140 0 22:=let a:=A 1 0 pbq pOq;let b:=A 1 0 pbq a;let c:=A 1 0 pbq b;let d:=A 0 0 pbV c;let e:=C 0 3 pYE pYH;let f:=D 23 5 d e;let g:=F 0 6 pYD f;let h:=C 0 6 pYD g;C 22 6 pYC h
lemma pYJ: Aug 3 19 22 8 152 0 21:=A 21 7 pYC pYI
lemma pYK: Aug 3 19 26 10 176 0 19:=let a:=A 20 8 pYC pYJ;A 19 9 pYC a
lemma pYL: Aug 3 19 28 11 188 0 18:=A 18 10 pYC pYK
lemma pYM: Aug 3 19 32 13 212 0 16:=let a:=A 17 11 pYC pYL;A 16 12 pYC a
lemma pYN: Aug 2 2 19 0 13 25 0:=let a:=A 0 0 pj pSM;A 0 0 pj a
lemma pYO: Aug 2 2 17 0 11 23 0:=let a:=A 0 0 pj pXF;A 0 0 pj a
lemma pYP: Aug 2 7 9 2 14 3 5:=let a:=A 5 2 pAd pyE;A 5 2 pAd a
lemma pYQ: Aug 2 11 13 8 22 1 3:=let a:=Y 2 1 2 piE pYP;let b:=A 5 3 pPw a;let c:=A 4 4 pPw b;let d:=Y 1 1 5 pCW c;let e:=A 4 6 pRF d;A 3 7 pRF e
lemma pYR: Aug 2 13 14 10 26 0 3:=let a:=Y 0 1 8 pPY pYQ;A 3 9 pPO a
lemma pYS: Aug 2 19 29 11 258 0 2:=let a:=A 0 0 pj pYO;let b:=A 0 0 pj a;let c:=A 2 10 pPO pYR;let d:=F 0 11 pXF c;let e:=A 2 11 pDf d;let f:=F 0 11 pYO e;let g:=A 2 11 pSM f;let h:=F 0 11 b g;let i:=A 2 11 pYN h;let j:=A 2 11 pYN i;let k:=A 2 11 pYN j;let l:=A 2 11 pYN k;A 2 11 pYN l
lemma pYT: Aug 2 2 17 0 9 25 0:=let a:=A 0 0 pj pVs;A 0 0 pj a
lemma pYU: Aug 2 19 23 9 202 0 4:=let a:=A 0 0 pj pYT;let b:=A 0 0 pj a;let c:=F 1 8 pDk pYQ;let d:=A 3 8 pDK c;let e:=Y 0 1 8 pLU d;let f:=A 4 9 pDf e;let g:=F 0 9 pYT f;let h:=A 4 9 pSM g;let i:=F 0 9 b h;let j:=A 4 9 pYN i;A 4 9 pYN j
lemma pYV: Aug 1 2 18 0 8 14 0:=matrix_leaf (by decide)
lemma pYW: Aug 2 18 18 8 135 0 5:=let a:=A 6 2 pPw pYh;let b:=F 1 3 pCW a;let c:=A 6 4 pRF b;let d:=A 5 5 pRF c;let e:=Y 0 1 6 piN d;let f:=A 5 7 pPO e;let g:=F 0 8 pHX f;let h:=C 0 8 pHX g;let i:=C 5 8 pDf h;let j:=F 0 8 pHV i;let k:=C 0 8 pHV j;let l:=C 5 8 pSM k;F 0 8 pYV l
lemma pYX: Aug 1 17 19 0 153 10 0:=matrix_leaf (by decide)
lemma pYY: Aug 1 2 17 0 17 0 1:=matrix_leaf (by decide)
lemma pYZ: Aug 2 2 13 0 6 7 2:=let a:=S 2 0 pa pXS;A 2 0 pa a
lemma pZa: Aug 2 2 15 0 6 9 2:=let a:=A 2 0 pa pYZ;A 2 0 pa a
lemma pZb: Aug 2 2 17 0 6 11 2:=let a:=A 2 0 pa pZa;A 2 0 pa a
lemma pZc: Aug 2 11 11 2 33 3 9:=F 3 2 pXS pYi
lemma pZd: Aug 2 17 17 2 51 9 15:=let a:=A 9 2 pDC pZc;let b:=A 9 2 pDC a;let c:=Y 5 0 2 pYZ b;let d:=A 11 2 pDB c;let e:=A 11 2 pDB d;let f:=Y 7 0 2 pZa e;let g:=A 13 2 pDz f;let h:=A 13 2 pDz g;Y 9 0 2 pZb h
lemma pZe: Aug 1 3 13 0 15 8 0:=matrix_leaf (by decide)
lemma pZf: Aug 1 3 11 0 12 7 0:=matrix_leaf (by decide)
lemma pZg: Aug 1 3 7 0 7 0 2:=matrix_leaf (by decide)
lemma pZh: Aug 3 13 15 5 88 2 10:=let a:=C 5 1 pkT pkV;let b:=F 1 2 pnk a;let c:=A 5 2 pZg b;let d:=A 5 2 pZg c;let e:=F 4 2 pHz d;let f:=A 6 3 pxV e;let g:=A 6 3 pxV f;let h:=F 3 3 pHw g;let i:=A 8 4 pZf h;let j:=A 8 4 pZf i;let k:=F 2 4 pHx j;let l:=A 10 5 pZe k;A 10 5 pZe l
lemma pZi: Aug 2 2 12 1 1 10 1:=A 1 1 pa pGR
lemma pZj: Aug 2 10 10 2 15 5 8:=let a:=A 6 2 pAI pTB;Y 5 0 2 pHc a
lemma pZk: Aug 2 10 12 2 20 6 8:=let a:=A 8 2 pAQ pZj;A 8 2 pAH a
lemma pZl: Aug 2 12 12 2 24 6 10:=Y 6 0 2 pCy pZk
lemma pZm: Aug 2 10 11 7 21 2 1:=let a:=A 3 3 pyA pTr;let b:=A 2 4 pyA a;let c:=Y 1 1 5 pEV b;let d:=A 2 6 pPw c;let e:=F 1 7 pFl d;C 1 7 pFl e
lemma pZn: Aug 2 9 10 3 23 3 5:=let a:=A 4 2 pxB pCY;let b:=Y 3 1 2 pEU a;let c:=A 5 3 pAR b;let d:=F 3 3 pyP c;A 5 3 pEG d
lemma pZo: Aug 2 7 8 4 18 0 2:=let a:=A 2 2 piu pjE;let b:=F 0 2 piB a;let c:=A 2 3 pzZ b;let d:=F 0 4 pQG c;A 2 4 pyT d
lemma pZp: Aug 2 9 9 4 36 0 2:=let a:=F 0 4 pxZ pZo;let b:=A 2 4 pyR a;F 0 4 pEF b
lemma pZq: Aug 1 8 9 0 16 7 0:=matrix_leaf (by decide)
lemma pZr: Aug 2 4 6 0 6 3 4:=A 4 0 pit pfL
lemma pZs: Aug 2 6 6 0 9 3 6:=Y 3 0 0 pCt pZr
lemma pZt: Aug 4 4 6 2 5 7 4:=A 4 2 pG pbH
lemma pZu: Aug 11 11 12 23 9 19 34:=let a:=F 2 2 pEF pCE;let b:=A 6 2 pEG a;let c:=F 2 2 pGZ b;let d:=A 6 2 pFl c;let e:=F 2 2 pGX d;let f:=F 5 1 pyT pBC;let g:=A 5 1 pyT f;let h:=F 6 2 pRX pZt;let i:=X 6 0 3 pZs h;let j:=C 9 3 pVG i;let k:=C 16 3 pJw j;let l:=E 7 4 g k;let m:=B 15 5 pQP l;let n:=E 9 7 pZq m;let o:=L 29 7 pZp n;let p:=C 12 11 pZn o;let q:=E 7 14 pZm p;B 34 21 e q
lemma pZv: Aug 14 15 15 38 66 3 39:=let a:=A 5 3 pAI pSz;let b:=Y 5 1 3 pGQ a;let c:=A 6 4 pAH b;let d:=A 6 4 pAH c;let e:=Y 6 1 4 pZi d;let f:=A 7 5 pAC e;let g:=F 7 5 pCU f;let h:=A 7 5 pCU g;let i:=F 7 5 pCS h;let j:=A 7 5 pCS i;let k:=A 6 6 pCU pDa;let l:=A 10 1 pDC pRG;let m:=A 9 1 pRF l;let n:=F 1 2 pQc m;let o:=A 10 2 pCA pZl;let p:=D 15 0 pDN pPI;let q:=C 19 23 p pZu;let r:=E 7 23 o q;let s:=B 53 25 n r;let t:=C 32 27 k s;E 3 33 j t
lemma pZw: Aug 19 20 22 68 0 92 114:=let a:=C 0 8 pYV pYW;let b:=C 5 8 pYN a;let c:=A 15 2 pYY pZd;let d:=A 15 2 pYY c;let e:=A 10 4 pPH pPQ;let f:=F 1 5 pHy pZh;let g:=B 60 38 f pZv;let h:=F 46 44 e g;let i:=X 2 2 49 pZd h;let j:=A 85 51 pUQ i;let k:=A 85 51 pUQ j;let l:=E 0 51 d k;let m:=A 100 53 pYX l;let n:=E 87 53 pYI m;A 114 60 b n
lemma pZx: Aug 19 26 28 114 0 85 126:=let a:=F 0 10 pHM pYR;let b:=C 0 10 pHM a;let c:=C 3 10 pDf b;let d:=F 0 10 pHK c;let e:=C 0 10 pHK d;let f:=C 3 10 pSM e;let g:=F 0 10 pHI f;let h:=C 0 10 pHI g;let i:=C 3 10 pYN h;let j:=A 3 10 pYN i;let k:=A 3 10 pYN j;let l:=A 3 10 pYN k;let m:=C 84 68 pYJ pZw;let n:=C 126 76 pYU m;let o:=A 117 85 pYU n;let p:=F 82 94 pYK o;A 126 104 l p
lemma pZy: Aug 19 47 63 443 0 0 0:=let a:=F 63 146 pXJ pYA;let b:=C 54 155 pXJ a;let c:=A 45 164 pXJ b;let d:=A 36 173 pXJ c;let e:=A 27 182 pXJ d;let f:=A 18 191 pXJ e;let g:=A 9 200 pXJ f;let h:=A 0 209 pXJ g;let i:=A 0 218 pXB h;let j:=A 0 218 pXB i;let k:=C 74 114 pYL pZx;let l:=C 133 125 pYS k;let m:=A 122 136 pYS l;let n:=F 65 147 pYM m;let o:=C 52 160 pYM n;let p:=A 39 173 pYM o;let q:=A 26 186 pYM p;let r:=A 13 199 pYM q;let s:=A 0 212 pYM r;D 0 225 j s
lemma pZz: Aug 5 6 6 0 12 2 18:=E 2 0 plA plA
lemma pZA: Aug 3 4 6 1 7 4 4:=A 4 1 pdZ pbc
lemma pZB: Aug 5 6 6 2 6 8 12:=E 8 1 pXw pXw
lemma pZC: Aug 5 5 6 0 3 15 10:=B 10 0 pkj phc
lemma pZD: Aug 5 6 6 1 3 12 13:=let a:=A 4 0 pxr pdG;E 12 1 a pqi
lemma pZE: Aug 6 6 10 2 24 26 2:=B 2 1 pZD pZD
lemma pZF: Aug 11 13 19 13 91 91 0:=let a:=C 2 0 plA pZz;let b:=E 7 0 pZA ptY;let c:=B 5 2 b pZB;let d:=B 15 3 a c;let e:=A 4 2 pxB pAi;let f:=C 0 0 e pRI;let g:=B 25 2 pEO f;let h:=B 46 3 d g;let i:=B 1 2 pZC pnQ;let j:=B 22 2 i pZE;let k:=B 2 1 pnd pnd;let l:=B 1 0 pwy pBm;let m:=B 29 1 k l;let n:=B 45 3 j m;B 0 7 h n
lemma pZG: Aug 13 19 22 26 182 0 78:=B 78 13 pZF pZF
lemma pZH: Aug 19 22 26 52 0 156 156:=B 156 26 pZG pZG
lemma pZI: Aug 19 26 44 104 0 312 104:=D 104 52 pZH pZH
lemma pZJ: Aug 19 44 52 208 0 208 208:=D 208 104 pZI pZI
lemma pZK: Aug 19 52 88 416 0 416 0:=D 0 208 pZJ pZJ
lemma pZL: Aug 19 88 104 832 0 0 0:=D 0 416 pZK pZK
lemma pZM: Aug 4 5 9 0 0 18 10:=G 10 0 poA poC
lemma pZN: Aug 3 4 5 0 0 10 4:=C 4 0 pbt pfQ
lemma pZO: Aug 3 5 5 0 0 5 10:=F 5 0 pch pkW
lemma pZP: Aug 5 9 9 0 0 18 27:=let a:=G 12 0 pkp poE;F 18 0 a pzN
lemma pZQ: Aug 9 9 9 0 0 36 45:=let a:=Z 8 0 0 pqY poA;let b:=Y 18 0 0 a pZM;X 0 0 0 b pZP
lemma pZR: Aug 5 5 9 0 0 27 10:=C 10 0 poE pzK
lemma pZS: Aug 5 9 9 0 45 0 20:=E 0 0 pZM pZR
lemma pZT: Aug 9 9 10 0 0 40 45:=B 45 0 pZS pZS
lemma pZU: Aug 9 9 10 0 45 45 0:=L 0 0 pZP pZP
lemma pZV: Aug 9 10 10 0 50 0 45:=let a:=D 27 0 pZR pZR;let b:=D 18 0 pzN pzN;E 0 0 a b
lemma pZW: Aug 2 9 9 0 45 1 7:=let a:=Z 2 0 0 pgV pnH;let b:=G 5 0 plu pdJ;Y 1 0 0 a b
lemma pZX: Aug 4 9 9 0 45 1 15:=let a:=Z 4 0 0 pdj poB;let b:=G 4 0 ppc pfI;let c:=Y 0 0 0 a b;X 45 0 0 pZW c
lemma pZY: Aug 4 5 9 0 18 18 2:=C 2 0 plp phf
lemma pZZ: Aug 5 6 9 0 27 18 3:=B 3 0 pnL pZC
lemma paaa: Aug 5 8 10 3 3 19 17:=C 17 2 ppd pqj
lemma paab: Aug 3 5 6 3 10 0 4:=let a:=A 1 2 pea pnD;E 0 3 pNE a
lemma paac: Aug 3 5 6 0 17 3 4:=E 3 0 pqA pqB
lemma paad: Aug 2 5 8 1 0 7 4:=D 4 0 pfD pnB
lemma paae: Aug 3 4 8 0 16 0 6:=Z 6 0 0 pnv pnv
lemma paaf: Aug 4 5 6 0 18 0 8:=B 8 0 pfR pfR
lemma paag: Aug 5 6 8 0 0 20 15:=B 15 0 pmG pmG
lemma paah: Aug 10 11 19 7 0 76 52:=let a:=D 0 0 pnP pll;let b:=D 0 0 paab paac;let c:=D 7 3 a b;let d:=A 3 2 pxk pol;let e:=Z 2 2 1 d paad;let f:=Z 9 0 0 pyL pyL;let g:=Y 3 0 0 pnw pnw;let h:=Y 0 0 0 paae paae;let i:=Z 12 0 0 g h;let j:=X 56 0 0 f i;let k:=F 0 0 e j;let l:=D 33 0 pIB pIB;let m:=E 69 0 k l;A 52 3 c m
lemma paai: Aug 19 19 19 19 0 152 154:=let a:=Z 45 0 0 pAy pAz;let b:=B 36 0 pvQ pzW;let c:=D 18 0 pZY pZY;let d:=B 27 0 pZZ pZZ;let e:=E 36 0 c d;let f:=G 45 0 b e;let g:=Y 72 0 0 a f;let h:=C 13 2 puS ptR;let i:=B 6 1 puz puz;let j:=C 21 2 pwD i;let k:=B 0 3 h j;let l:=E 0 3 paaa paaa;let m:=G 28 6 k l;let n:=F 64 7 m paah;X 0 0 19 g (V n)
lemma paaj: Aug 4 6 9 0 27 18 0:=C 0 0 ppy pmG
lemma paak: Aug 5 8 10 0 0 25 20:=C 20 0 ppM paag
lemma paal: Aug 5 6 10 0 0 25 15:=A 15 0 pmG pmH
lemma paam: Aug 5 5 10 0 0 20 15:=Z 15 0 0 pzK pzK
lemma paan: Aug 10 18 19 0 180 90 0:=let a:=C 0 0 pzT pzV;let b:=A 0 0 pzS a;let c:=C 18 0 pzR b;let d:=C 0 0 pzQ c;let e:=B 0 0 pKK paag;let f:=B 36 0 d e;let g:=A 0 0 pqY pmF;let h:=D 18 0 g paaj;let i:=C 27 0 paaj pmI;let j:=E 45 0 h i;let k:=A 45 0 f j;let l:=D 24 0 pOn pOn;let m:=E 0 0 paak l;let n:=F 25 0 pwe paal;let o:=Y 20 0 0 paam paam;let p:=X 0 0 0 n o;let q:=C 45 0 m p;B 0 0 k q
lemma paao: Aug 5 5 9 0 20 25 0:=B 0 0 poC pzK
lemma paap: Aug 5 5 9 0 1 26 10:=C 10 0 poE prp
lemma paaq: Aug 4 5 10 1 22 1 9:=G 9 1 pmF pqi
lemma paar: Aug 5 5 10 0 5 27 9:=let a:=G 4 0 phd pxM;let b:=D 5 0 pck pZO;X 5 0 0 a b
lemma paas: Aug 10 19 19 10 163 0 80:=let a:=B 38 1 pBy pBy;let b:=D 25 0 paao paao;let c:=E 37 0 pnR b;let d:=D 35 3 a c;let e:=D 26 0 paap paap;let f:=E 2 0 e pIq;let g:=C 10 2 pgP pJq;let h:=F 18 4 paaq g;let i:=D 10 0 pkE prp;let j:=D 27 0 i paar;let k:=W 3 0 h j;let l:=A 45 5 f k;E 0 5 d l
lemma paat: Aug 19 19 20 20 0 160 153:=B 153 10 paas paas
lemma paau: Aug 19 20 37 20 0 333 160:=let a:=B 180 0 paan paan;C 160 20 a paat
lemma paav: Aug 19 37 39 39 0 312 314:=let a:=D 36 0 pZQ pZQ;let b:=D 40 0 pZT pZT;let c:=D 90 0 a b;let d:=D 45 0 pZU pZU;let e:=B 50 0 pZV pZV;let f:=C 90 0 d e;let g:=E 0 0 c f;let h:=C 152 19 g paai;D 314 20 h paau
lemma paaw: Aug 19 39 74 78 0 628 273:=D 273 39 paav paav
lemma paax: Aug 19 74 78 156 0 546 550:=D 550 78 paaw paaw
lemma paay: Aug 19 78 148 312 0 1100 390:=D 390 156 paax paax
lemma paaz: Aug 19 20 38 40 0 306 140:=D 140 20 paat paat
lemma paaA: Aug 19 39 75 117 0 582 234:=let a:=D 133 19 paai paai;let b:=D 268 40 a paaz;D 234 78 paav b
lemma paaB: Aug 19 78 149 390 0 1015 312:=let a:=D 465 117 paaA paaA;D 312 234 paax a
lemma paaC: Aug 19 37 40 40 0 320 313:=D 313 20 paau paau
lemma paaD: Aug 19 74 79 158 0 553 548:=let a:=D 280 40 paaC paaC;D 548 80 paaw a
lemma paaE: Aug 19 297 313 2817 0 0 0:=let a:=D 788 312 paay paay;let b:=D 625 390 paaB paaB;let c:=D 0 780 a b;let d:=D 395 158 paaD paaD;let e:=D 784 316 paay d;let f:=D 266 40 paaz paaz;let g:=D 240 80 paaC f;let h:=D 462 120 paaA g;let i:=D 316 237 paaD h;let j:=D 620 395 paaB i;let k:=D 0 785 e j;D 0 1413 c k
lemma paaF: Aug 4 5 5 2 14 2 2:=E 2 2 pbu pgp
lemma paaG: Aug 5 5 9 2 6 7 14:=A 14 0 paaF ptG
lemma paaH: Aug 9 10 10 10 39 12 16:=let a:=A 11 0 pOS psX;let b:=X 3 0 2 pdo pWo;let c:=H 13 2 pUA b;let d:=B 4 2 a c;E 12 5 d ptB
lemma paaI: Aug 3 3 3 1 1 2 4:=E 2 1 pbp pcJ
lemma paaJ: Aug 3 3 5 1 3 3 4:=H 4 1 ptg paaI
lemma paaK: Aug 10 18 20 48 48 51 0:=let a:=B 3 2 psY paaG;let b:=E 12 5 ptB a;let c:=A 2 1 pdO pcK;let d:=F 2 2 pWD c;let e:=X 2 1 3 pgr d;let f:=A 8 4 pdt e;let g:=D 5 5 peu f;let h:=E 9 10 ptH g;let i:=O 26 14 b h;let j:=D 3 0 px peh;let k:=E 2 1 j pgw;let l:=F 2 1 pbW paaJ;let m:=X 3 2 2 per l;let n:=A 7 4 k m;let o:=D 6 5 pto n;let p:=E 9 10 ptH o;let q:=O 25 14 paaH p;T 0 24 i q
lemma paaL: Aug 5 9 10 6 18 19 6:=T 6 3 pWB pWA
lemma paaM: Aug 2 3 5 1 4 2 2:=G 2 1 paH pcJ
lemma paaN: Aug 2 5 5 1 6 2 4:=Y 2 0 1 pce paaM
lemma paaO: Aug 2 3 5 0 5 2 3:=G 3 0 paH pad
lemma paaP: Aug 3 5 5 1 5 4 6:=F 4 1 paaO pdQ
lemma paaQ: Aug 5 5 5 2 4 6 10:=X 4 1 1 pgr paaP
lemma paaR: Aug 5 5 5 1 5 7 11:=let a:=G 3 0 paH plx;let b:=Y 3 0 0 pce a;X 5 0 1 b paaP
lemma paaS: Aug 5 5 10 3 11 11 9:=Z 9 2 1 (U paaQ) paaR
lemma paaT: Aug 2 3 5 2 7 0 0:=A 0 2 paq pbo
lemma paaU: Aug 10 10 10 14 13 13 36:=let a:=X 1 0 0 paG pbP;let b:=C 1 0 paG a;let c:=G 4 0 b pWp;let d:=E 3 1 c pdQ;let e:=X 5 1 1 paaN d;let f:=Z 9 2 2 e pWr;let g:=Y 7 4 3 f paaS;let h:=C 5 2 paaT pcc;let i:=X 1 1 4 pgr h;let j:=Z 9 5 0 i psX;let k:=F 4 0 pcH pWx;let l:=X 5 2 0 per k;let m:=Z 9 0 2 pph (U l);let n:=Y 6 5 2 j (U m);X 13 7 7 g n
lemma paaV: Aug 3 4 5 0 5 5 5:=C 5 0 pdZ pak
lemma paaW: Aug 4 5 6 1 7 11 4:=B 4 0 pfg paaV
lemma paaX: Aug 4 10 10 5 20 6 15:=let a:=Z 6 0 2 pdv (U pgk);let b:=D 9 1 pgO paaW;Y 6 2 3 a b
lemma paaY: Aug 2 5 5 1 5 3 3:=Y 3 0 1 pdH peq
lemma paaZ: Aug 5 5 6 3 8 10 3:=B 3 2 paaY pgS
lemma paba: Aug 5 5 6 2 5 11 7:=B 7 1 plk pvK
lemma pabb: Aug 5 5 6 2 8 14 2:=B 2 1 ppv ppv
lemma pabc: Aug 10 19 20 51 51 48 0:=let a:=E 12 6 paaL paaL;let b:=A 24 14 a paaU;let c:=D 8 2 paaZ paba;let d:=B 3 2 pgr pkw;let e:=D 11 2 d pabb;let f:=E 8 5 c e;let g:=X 10 5 10 paaX f;let h:=H 24 15 paaH g;D 0 25 b h
lemma pabd: Aug 20 20 37 198 0 0 0:=let a:=E 0 48 paaK paaK;let b:=E 0 51 pabc pabc;B 0 102 a b
lemma pabe: Aug 1 2 3 0 2 2 1:=matrix_leaf (by decide)
lemma pabf: Aug 1 3 3 0 3 1 2:=matrix_leaf (by decide)
lemma pabg: Aug 3 3 3 1 2 2 4:=X 2 0 1 pabf pcJ
lemma pabh: Aug 5 5 10 4 9 11 8:=Z 8 2 2 pWz paaQ
lemma pabi: Aug 3 5 5 4 2 2 3:=F 2 1 pVa phE
lemma pabj: Aug 5 10 10 5 21 7 21:=let a:=X 1 1 4 pgr pabi;let b:=Z 7 5 0 (U a) pkk;let c:=Z 14 0 0 psX psX;F 7 0 b c
lemma pabk: Aug 5 5 10 5 8 12 6:=Z 6 5 0 (U ptJ) poj
lemma pabl: Aug 5 10 10 5 21 6 22:=let a:=C 0 3 pfE pVa;let b:=B 8 2 a pVb;let c:=Z 8 5 0 (U b) pkE;let d:=Z 14 0 0 (U psX) psX;F 6 0 c d
lemma pabm: Aug 10 19 20 50 54 49 0:=let a:=E 2 0 pabe paH;let b:=A 4 1 a pabg;let c:=F 4 1 paaO b;let d:=X 5 1 1 paaN c;let e:=A 10 2 psT d;let f:=D 7 3 e pWA;let g:=E 12 6 f paaL;let h:=Y 7 4 4 pabh pabh;let i:=X 13 8 5 h pabj;let j:=A 25 13 g i;let k:=Y 7 5 5 pabk pabk;let l:=X 11 10 5 k pabl;let m:=H 24 15 paaH l;B 0 25 j m
lemma pabn: Aug 5 5 6 3 6 11 4:=B 4 0 pet pWy
lemma pabo: Aug 4 4 6 1 6 12 2:=B 2 0 py pN
lemma pabp: Aug 3 5 6 2 6 6 3:=D 3 1 pdQ pdQ
lemma pabq: Aug 5 6 6 4 12 4 6:=E 4 2 pabp pabp
lemma pabr: Aug 3 5 6 0 7 9 4:=C 4 0 pqq pdf
lemma pabs: Aug 5 6 6 1 15 6 9:=E 6 0 puo pabr
lemma pabt: Aug 6 6 10 5 12 13 11:=L 11 1 pabq pabs
lemma pabu: Aug 6 10 10 8 18 9 21:=let a:=E 3 1 pJL pqa;let b:=G 10 2 pabo a;E 9 5 b pabt
lemma pabv: Aug 10 10 11 13 16 42 13:=B 13 8 pabj pabu
lemma pabw: Aug 2 3 3 1 5 0 1:=E 0 1 ptf pA
lemma pabx: Aug 3 3 4 1 1 2 5:=L 5 0 pabw pde
lemma paby: Aug 4 5 6 2 11 4 5:=B 5 1 pfz pal
lemma pabz: Aug 5 5 6 3 7 10 4:=L 4 0 prt pWy
lemma pabA: Aug 2 5 6 0 6 0 8:=D 8 0 pbm pbm
lemma pabB: Aug 5 5 6 5 1 3 10:=let a:=C 1 2 pge peb;let b:=C 2 4 pgv a;X 1 0 5 pabA b
lemma pabC: Aug 5 5 5 0 7 8 10:=let a:=F 3 0 pfE pcf;B 10 0 a ptx
lemma pabD: Aug 10 11 19 28 26 25 26:=let a:=A 9 0 ptI poj;let b:=B 4 2 a paaG;let c:=C 1 1 pq pabx;let d:=B 3 1 c pbC;let e:=C 8 3 d pabn;let f:=C 8 3 paby pabz;let g:=B 5 5 e f;let h:=B 12 11 b g;let i:=H 10 5 pfJ pabB;let j:=Z 10 0 0 pabC pty;let k:=Y 8 5 0 i (U j);let l:=B 13 8 k pabu;C 26 13 h l
lemma pabE: Aug 19 20 21 104 104 0 0:=let a:=C 5 2 ptA paaG;let b:=B 4 1 pbC pth;let c:=C 9 3 b pabn;let d:=C 10 2 pgP pJx;let e:=B 7 4 c d;let f:=B 12 9 a e;let g:=C 29 13 f pabv;let h:=B 0 28 g pabD;B 0 54 pabm h
lemma pabF: Aug 20 21 38 208 0 0 0:=B 0 104 pabE pabE
lemma pabG: Aug 3 5 6 1 13 3 4:=C 4 0 pnN pcj
lemma pabH: Aug 4 5 6 3 11 5 2:=B 2 1 pec pfy
lemma pabI: Aug 3 4 5 0 4 12 0:=B 0 0 peY pfQ
lemma pabJ: Aug 4 5 6 1 16 5 3:=B 3 0 pbv pabI
lemma pabK: Aug 5 6 7 1 6 11 14:=B 14 1 pqb pfB
lemma pabL: Aug 3 4 6 1 5 7 3:=D 3 0 pfO pem
lemma pabM: Aug 4 6 6 2 14 4 6:=E 4 1 pabL pabL
lemma pabN: Aug 4 6 6 2 14 3 7:=E 3 1 pJL pkd
lemma pabO: Aug 6 8 10 6 19 23 5:=let a:=D 11 1 pabo pfv;let b:=B 12 2 pabM pabN;B 5 4 a b
lemma pabP: Aug 3 5 6 1 15 3 3:=C 3 1 pcH pat
lemma pabQ: Aug 4 5 6 1 15 7 2:=B 2 0 pgw pds
lemma pabR: Aug 5 6 7 2 10 5 14:=B 14 1 pabP pabQ
lemma pabS: Aug 3 3 5 0 3 12 0:=B 0 0 ppY pkP
lemma pabT: Aug 3 4 6 2 4 8 1:=T 1 2 pdr peb
lemma pabU: Aug 4 5 6 1 13 5 5:=B 5 0 pbC pAl
lemma pabV: Aug 5 6 8 3 7 11 11:=B 11 1 pgP pabU
lemma pabW: Aug 6 8 10 5 20 25 5:=let a:=B 14 1 pfS pabQ;B 5 2 pabV a
lemma pabX: Aug 12 15 20 41 50 77 0:=let a:=B 10 3 pabG pabH;let b:=B 5 3 a ptQ;let c:=B 15 1 pxj pabJ;let d:=B 4 1 c pabK;let e:=B 12 3 b d;let f:=B 13 6 pabO pabO;let g:=B 36 12 e f;let h:=B 7 2 ptQ pabR;let i:=B 3 0 pqR pabS;let j:=E 4 2 pyI pabT;let k:=B 17 2 i j;let l:=B 5 2 pXc k;let m:=B 10 4 h l;let n:=B 15 5 pabW pabW;let o:=B 41 10 m n;B 0 19 g o
lemma pabY: Aug 4 7 7 2 6 8 12:=let a:=G 3 1 pem pE;F 8 1 a psf
lemma pabZ: Aug 3 4 6 1 7 7 2:=C 2 0 pba pdr
lemma paca: Aug 4 5 7 1 16 11 1:=B 1 1 phe pcE
lemma pacb: Aug 5 7 8 3 13 7 14:=B 14 1 pvB paca
lemma pacc: Aug 4 5 7 2 12 3 7:=C 7 1 pbb phw
lemma pacd: Aug 4 5 7 1 13 5 7:=C 7 1 pfR pbU
lemma pace: Aug 5 7 8 3 8 14 11:=B 11 1 pacc pacd
lemma pacf: Aug 7 8 10 7 33 16 4:=B 4 3 pvn pace
lemma pacg: Aug 3 4 6 0 8 9 2:=T 2 0 pim pgL
lemma pach: Aug 7 7 10 5 20 30 3:=let a:=D 9 0 pkU pacg;let b:=C 9 2 pwp pgn;let c:=E 12 3 a b;B 3 3 pabY c
lemma paci: Aug 4 5 7 2 13 5 5:=C 5 1 pfz pam
lemma pacj: Aug 4 5 7 1 14 7 5:=B 5 1 pAl pam
lemma pack: Aug 4 5 7 1 19 3 5:=B 5 1 pAl pax
lemma pacl: Aug 15 15 20 50 41 99 0:=let a:=B 3 3 pabY pJz;let b:=B 10 3 pacb pacb;let c:=D 23 6 a b;let d:=D 9 1 pgn png;let e:=D 9 1 puO pfd;let f:=E 10 2 d e;let g:=B 8 5 puM f;let h:=C 26 7 pacf g;let i:=E 21 14 c h;let j:=B 12 1 paci pacj;let k:=B 18 1 pack pfK;let l:=B 10 2 j k;let m:=D 25 5 pach l;let n:=B 8 4 paX paX;let o:=C 25 8 pacf n;let p:=E 20 15 m o;B 0 25 i p
lemma pacm: Aug 15 20 27 91 176 0 0:=B 0 50 pabX pacl
lemma pacn: Aug 5 6 7 3 7 6 13:=let a:=B 3 1 pfy pfy;B 13 2 pabP a
lemma paco: Aug 5 6 7 2 8 9 12:=B 12 1 pabG pabU
lemma pacp: Aug 5 7 7 3 8 7 15:=let a:=D 5 1 pqq pbC;E 7 2 a pay
lemma pacq: Aug 3 3 6 0 5 9 2:=Z 2 0 0 (U (V (U pdP))) (V pcb)
lemma pacr: Aug 3 4 6 1 13 4 1:=C 1 1 pd pw
lemma pacs: Aug 4 6 7 3 10 1 11:=let a:=B 0 1 pcW pcW;C 11 2 pacr a
lemma pact: Aug 6 7 7 3 5 10 20:=let a:=D 9 0 pacq pacg;E 10 3 a pacs
lemma pacu: Aug 3 5 6 1 17 3 2:=B 2 0 phE pabS
lemma pacv: Aug 4 5 6 1 17 3 4:=let a:=D 0 0 peY pbt;E 3 1 a pXk
lemma pacw: Aug 5 6 7 2 6 6 16:=B 16 1 pacu pacv
lemma pacx: Aug 5 7 7 3 8 8 14:=let a:=D 6 1 pqR pfP;E 8 2 a pcG
lemma pacy: Aug 7 7 10 6 16 28 5:=B 5 3 pacx pacx
lemma pacz: Aug 5 6 7 2 10 12 8:=B 8 1 pXw pWM
lemma pacA: Aug 13 14 20 39 46 92 0:=let a:=B 5 2 pacn paco;let b:=B 5 3 pacp pacp;let c:=B 9 6 a b;let d:=B 6 2 paco paco;let e:=G 4 1 pak pbc;let f:=F 7 1 e pvx;let g:=B 3 3 f pact;let h:=B 13 5 d g;let i:=B 46 9 c h;let j:=B 2 0 pWp pdP;let k:=B 3 0 pdQ j;let l:=B 11 1 k pqi;let m:=B 4 2 pacw l;let n:=B 12 6 m pacy;let o:=B 8 2 pacz pabR;let p:=G 5 1 pgL paS;let q:=F 6 1 p pvl;let r:=B 3 3 q pact;let s:=B 12 5 o r;let t:=B 46 9 n s;B 0 19 i t
lemma pacB: Aug 4 7 7 2 13 4 12:=let a:=G 3 1 pfQ pE;F 4 1 a pvt
lemma pacC: Aug 3 4 6 1 3 10 2:=F 10 0 pjy pqB
lemma pacD: Aug 3 6 7 1 8 3 10:=D 10 1 pOq pacC
lemma pacE: Aug 7 10 14 10 30 13 25:=let a:=E 6 2 pacD pWK;let b:=B 10 3 pacB a;D 25 5 b pach
lemma pacF: Aug 3 5 7 0 9 3 9:=D 9 0 plw pds
lemma pacG: Aug 7 10 14 13 32 10 20:=let a:=B 1 1 peh pfO;let b:=D 6 1 pmz a;let c:=B 4 2 pal ptj;let d:=E 8 3 b c;let e:=E 7 2 pacF pbe;let f:=B 5 2 d e;let g:=D 7 0 pmz pAl;let h:=E 9 2 g pvd;let i:=B 5 3 h pacx;D 20 6 f i
lemma pacH: Aug 20 27 44 267 0 0 0:=let a:=E 20 10 pacE pacE;let b:=E 19 13 pacG pacG;let c:=B 0 26 a b;let d:=B 0 46 pacA c;let e:=B 91 91 d pacm;A 0 176 pacm e
lemma pacI: Aug 5 5 7 1 7 18 5:=C 5 0 pgr psX
lemma pacJ: Aug 4 5 7 1 17 6 4:=B 4 0 pfy phx
lemma pacK: Aug 5 5 7 3 7 12 5:=B 5 1 pfX psU
lemma pacL: Aug 5 6 10 4 10 9 12:=D 12 2 ppr pabb
lemma pacM: Aug 5 5 8 2 6 18 6:=B 6 1 pfY pfY
lemma pacN: Aug 5 5 8 2 7 17 6:=B 6 1 psU pfY
lemma pacO: Aug 10 14 19 31 28 29 37:=let a:=C 17 1 psx pacI;let b:=C 17 0 pacJ phg;let c:=B 7 1 a b;let d:=C 10 3 paci pacK;let e:=B 6 5 pga d;let f:=B 15 11 c e;let g:=D 9 2 paba paba;let h:=E 6 4 pacL g;let i:=D 15 2 puv pacM;let j:=D 15 2 pacN pacN;let k:=E 9 4 i j;let l:=B 14 9 h k;C 37 17 f l
lemma pacP: Aug 5 5 7 2 8 14 5:=Z 5 2 0 (U (V (U pYf))) (V pdh)
lemma pacQ: Aug 5 5 7 2 6 16 5:=C 5 0 pYf pdh
lemma pacR: Aug 5 7 9 3 12 9 15:=C 15 2 pacJ pacQ
lemma pacS: Aug 5 7 9 3 10 13 13:=C 13 2 ppJ pacP
lemma pacT: Aug 1 3 4 0 1 0 3:=matrix_leaf (by decide)
lemma pacU: Aug 5 5 7 2 4 18 5:=C 5 0 pYf pov
lemma pacV: Aug 5 5 7 3 9 10 5:=L 5 1 pfX psV
lemma pacW: Aug 5 7 10 5 13 15 8:=D 8 2 pacV pXq
lemma pacX: Aug 5 5 7 1 6 19 5:=C 5 0 pgr phK
lemma pacY: Aug 5 5 7 0 4 17 10:=B 10 0 pkj phf
lemma pacZ: Aug 5 7 10 2 11 15 15:=D 15 2 pacY pWJ
lemma pada: Aug 10 14 19 28 31 29 42:=let a:=B 6 1 pfP ptp;let b:=C 12 2 a pacP;let c:=B 8 3 b pacR;let d:=E 1 0 pacT pdr;let e:=B 2 0 py d;let f:=B 3 1 pen e;let g:=C 17 2 f pacU;let h:=B 7 3 pacS g;let i:=B 14 6 c h;let j:=B 5 1 pOf puz;let k:=B 0 0 pAg pOg;let l:=D 15 2 j k;let m:=E 8 5 l pacW;let n:=D 17 1 pacU pacX;let o:=E 8 2 n pacZ;let p:=B 15 5 m o;C 42 15 i p
lemma padb: Aug 5 5 7 2 9 13 5:=B 5 0 pYf pabC
lemma padc: Aug 5 5 7 2 10 12 5:=B 5 0 per pabC
lemma padd: Aug 5 7 10 5 13 8 13:=let a:=B 3 2 pWq pgt;D 13 2 a pacQ
lemma pade: Aug 5 7 10 3 9 15 14:=D 14 0 pgy pacY
lemma padf: Aug 10 14 19 29 29 33 38:=let a:=C 5 1 pav pWv;let b:=E 1 1 pdq a;let c:=B 8 2 phc b;let d:=C 14 2 pha c;let e:=C 17 2 pack pacU;let f:=B 3 3 d e;let g:=C 11 2 paci padb;let h:=C 11 2 pacd padc;let i:=B 11 3 g h;let j:=B 15 7 f i;let k:=E 8 5 padd pacW;let l:=B 8 0 pmA pWn;let m:=D 17 1 l pacI;let n:=E 7 2 pade m;let o:=B 18 5 k n;C 38 15 j o
lemma padg: Aug 7 9 10 6 18 30 9:=B 9 3 pacR pacR
lemma padh: Aug 4 4 6 1 4 14 2:=Z 2 1 0 (U (V (U py))) (V ptl)
lemma padi: Aug 4 6 6 2 17 3 5:=E 3 1 pJL padh
lemma padj: Aug 3 4 6 2 4 5 3:=D 3 2 pak peb
lemma padk: Aug 3 6 6 3 5 4 5:=F 4 2 pjb padj
lemma padl: Aug 6 6 6 3 5 7 16:=let a:=D 11 0 pqB pOq;X 5 3 0 padk a
lemma padm: Aug 6 6 10 5 8 12 14:=A 14 3 padi padl
lemma padn: Aug 4 5 6 2 7 12 1:=B 1 2 pfm pnn
lemma pado: Aug 4 5 6 1 8 9 5:=B 5 0 pbC pgM
lemma padp: Aug 4 5 6 1 10 11 2:=B 2 0 pgw pfm
lemma padq: Aug 5 6 8 2 22 4 9:=B 9 1 padp padp
lemma padr: Aug 14 19 20 58 59 81 0:=let a:=B 12 6 padg padg;let b:=F 7 1 pRX pXi;let c:=G 8 2 pfd b;let d:=E 5 5 c padm;let e:=D 4 0 pfn poQ;let f:=D 3 1 pgk pcV;let g:=D 14 3 e f;let h:=B 6 1 padn pado;let i:=B 19 2 h padq;let j:=E 6 5 g i;let k:=B 14 9 d j;let l:=C 43 17 a k;B 0 29 padf l
lemma pads: Aug 5 6 7 3 7 13 7:=B 7 2 pXw puw
lemma padt: Aug 3 3 6 0 6 8 2:=B 2 0 pdP pdP
lemma padu: Aug 4 4 6 1 8 13 0:=B 0 0 pmS pfu
lemma padv: Aug 6 7 10 8 30 6 3:=B 3 4 pXf pXf
lemma padw: Aug 3 5 7 0 12 4 7:=A 7 0 pdF pkj
lemma padx: Aug 5 7 7 1 5 11 18:=E 11 1 padw pve
lemma pady: Aug 5 6 7 2 5 15 9:=B 9 1 pMI ppj
lemma padz: Aug 6 7 10 4 30 18 3:=B 3 2 pady pady
lemma padA: Aug 3 3 6 0 4 8 3:=D 3 0 pdP pdP
lemma padB: Aug 3 4 6 1 11 4 2:=B 2 0 pba pak
lemma padC: Aug 13 14 20 39 103 39 0:=let a:=B 5 2 pads pWZ;let b:=C 23 6 a pacy;let c:=B 6 2 pWZ pWZ;let d:=D 7 1 padt pabZ;let e:=C 12 1 pacr padu;let f:=E 11 2 d e;let g:=B 3 3 pabY f;let h:=C 27 5 c g;let i:=B 20 9 b h;let j:=B 4 1 padx padx;let k:=C 28 2 padv j;let l:=D 7 1 padA pabL;let m:=C 10 1 padB pkd;let n:=E 7 2 l m;let o:=B 10 3 pacB n;let p:=C 25 5 padz o;let q:=B 19 9 k p;B 0 19 i q
lemma padD: Aug 5 6 7 4 6 17 2:=B 2 3 pVS pVV
lemma padE: Aug 4 5 7 1 12 3 9:=C 9 1 ppp paP
lemma padF: Aug 10 13 14 18 18 53 23:=let a:=B 3 3 padD pads;let b:=E 12 1 pvi padE;let c:=B 4 1 b padx;let d:=C 28 2 a c;let e:=C 2 1 paj pcK;let f:=D 4 1 e pbC;let g:=E 7 2 f pcG;let h:=D 8 0 pno pAl;let i:=E 7 1 h pvr;let j:=B 8 1 g i;let k:=C 25 5 padz j;B 23 9 d k
lemma padG: Aug 2 5 6 0 10 2 5:=D 5 0 pnM pnM
lemma padH: Aug 5 6 7 0 4 20 10:=C 10 0 padG pog
lemma padI: Aug 5 6 7 3 9 16 3:=B 3 2 pVS prD
lemma padJ: Aug 3 5 6 1 8 6 4:=D 4 0 pdQ pcj
lemma padK: Aug 5 6 7 2 9 14 7:=B 7 1 padJ puj
lemma padL: Aug 7 10 12 9 33 9 23:=let a:=B 2 2 pWW pady;let b:=B 7 2 padK padK;B 23 4 a b
lemma padM: Aug 5 6 7 3 8 4 14:=let a:=B 2 2 pM ptn;let b:=B 0 2 pdq a;B 14 3 paac b
lemma padN: Aug 2 4 6 0 5 5 3:=G 3 0 px pJ
lemma padO: Aug 4 5 7 1 6 5 11:=C 11 0 pat pej
lemma padP: Aug 10 14 14 21 28 16 50:=let a:=E 4 1 padN pqa;let b:=D 4 1 pbg pbg;let c:=E 5 1 b pZA;let d:=X 6 0 3 pZs c;let e:=C 7 3 a d;let f:=B 12 1 pgq pfB;let g:=B 12 1 pabU pabU;let h:=B 7 2 f g;let i:=D 20 5 e h;let j:=C 0 2 pap pnm;let k:=A 11 0 j pdp;let l:=B 4 1 k padO;let m:=B 5 3 pace l;let n:=B 9 3 pvs pvs;let o:=B 30 6 m n;E 16 12 i o
lemma padQ: Aug 14 14 20 49 33 86 0:=let a:=B 5 3 pXg padM;let b:=B 12 2 pkV pqc;let c:=B 4 2 b pXc;let d:=D 17 5 a c;let e:=C 6 2 pbb ptj;let f:=B 7 2 e pvd;let g:=B 6 4 f paz;let h:=B 11 2 paci paci;let i:=B 4 2 pcF pcF;let j:=B 6 4 h i;let k:=B 19 8 g j;let l:=E 17 17 d k;B 0 21 l padP
lemma padR: Aug 20 28 45 277 0 0 0:=let a:=B 0 28 pacO pada;let b:=B 0 58 a padr;let c:=B 0 18 padF padF;let d:=B 67 36 padC c;let e:=B 3 0 pqh padH;let f:=B 29 1 padv e;let g:=B 7 2 padI pacz;let h:=B 24 4 g pXd;let i:=B 18 9 f h;let j:=B 24 9 padL padL;let k:=B 0 18 i j;let l:=C 50 49 k padQ;let m:=B 0 85 d l;C 0 160 b m
lemma padS: Aug 5 8 10 3 7 19 15:=C 15 2 psA pWR
lemma padT: Aug 5 8 10 2 8 16 19:=D 19 1 pln pln
lemma padU: Aug 8 10 10 5 35 5 34:=E 5 2 padS padT
lemma padV: Aug 9 10 10 5 35 5 40:=let a:=G 8 0 phw pdK;let b:=C 16 2 a pvM;let c:=D 24 1 pOZ pOZ;E 5 2 b c
lemma padW: Aug 10 10 17 10 10 74 30:=B 30 5 padU padV
lemma padX: Aug 5 5 8 1 2 22 8:=C 8 0 pmA plm
lemma padY: Aug 5 8 10 2 36 21 1:=B 1 1 prq padX
lemma padZ: Aug 3 4 6 0 4 6 6:=D 6 0 pgL pgL
lemma paea: Aug 4 6 6 1 13 3 10:=E 3 0 pXk padZ
lemma paeb: Aug 6 6 8 2 7 19 12:=let a:=E 4 1 padN pXi;B 12 1 a paea
lemma paec: Aug 6 9 10 0 46 26 3:=let a:=C 15 0 pmG pZC;B 3 0 pmn a
lemma paed: Aug 9 10 11 6 38 4 40:=let a:=B 1 3 pWm pWm;B 40 0 a paec
lemma paee: Aug 10 11 17 11 11 73 33:=let a:=B 8 0 pcr pe;let b:=D 6 0 ptO a;let c:=B 6 2 b paeb;let d:=B 33 3 padY c;B 33 6 d paed
lemma paef: Aug 11 17 20 22 146 66 0:=B 0 11 paee paee
lemma paeg: Aug 10 10 18 10 10 80 30:=B 30 5 padV padV
lemma paeh: Aug 5 5 9 1 8 21 7:=C 7 0 pfY pcl
lemma paei: Aug 5 6 9 3 0 15 14:=let a:=D 6 1 pmz pmz;let b:=E 10 2 pqe a;A 14 2 pxj b
lemma paej: Aug 6 9 10 3 41 25 0:=B 0 0 paei pmn
lemma paek: Aug 9 10 11 5 39 7 39:=let a:=B 7 1 paeh paeh;B 39 3 a paej
lemma pael: Aug 10 11 18 11 11 79 33:=B 33 5 paed paek
lemma paem: Aug 11 18 20 22 158 66 0:=B 0 11 pael pael
lemma paen: Aug 18 20 22 44 132 0 136:=B 136 22 paem paem
lemma paeo: Aug 20 22 35 88 0 260 88:=let a:=B 124 22 paef paef;B 88 44 a paen
lemma paep: Aug 20 35 43 172 0 172 176:=let a:=B 0 10 padW padW;let b:=B 126 22 a paef;let c:=B 0 10 paeg paeg;let d:=B 138 22 c paem;let e:=B 84 42 b d;D 176 88 e paeo
lemma paeq: Aug 20 35 44 176 0 176 172:=D 172 88 paeo paeo
lemma paer: Aug 20 70 87 696 0 0 0:=let a:=D 0 172 paep paep;let b:=D 0 176 paeq paeq;D 0 352 a b
lemma paes: Aug 5 5 8 2 4 12 11:=B 11 1 pdt pdt
lemma paet: Aug 4 6 6 0 15 3 11:=E 3 0 pkK ppV
lemma paeu: Aug 6 6 8 3 6 17 12:=let a:=E 3 1 padj pabL;B 12 0 a paet
lemma paev: Aug 4 6 6 1 13 2 11:=E 2 1 pkK pke
lemma paew: Aug 3 4 6 1 1 7 5:=A 5 1 pav paO
lemma paex: Aug 4 6 6 1 13 1 12:=E 1 0 paew pkt
lemma paey: Aug 6 6 8 2 3 23 12:=B 12 1 paev paex
lemma paez: Aug 5 9 10 3 41 11 8:=let a:=C 4 0 pgt psX;let b:=C 7 0 pfY pabC;B 8 1 a b
lemma paeA: Aug 11 17 20 27 139 57 0:=let a:=B 2 2 paes pwu;let b:=B 4 3 pXh paeu;let c:=B 27 5 a b;let d:=B 30 5 c paek;let e:=B 3 1 pwu ppN;let f:=B 2 2 prs paey;let g:=B 36 3 e f;let h:=B 1 2 prA pvM;let i:=B 37 4 paez h;let j:=B 27 7 g i;B 0 13 d j
lemma paeB: Aug 10 11 18 13 13 77 29:=let a:=E 2 2 pjE pgs;let b:=C 3 0 a pov;let c:=C 6 0 pdE pph;let d:=B 2 3 b c;let e:=B 39 0 d paec;let f:=B 38 3 paez paej;B 29 6 e f
lemma paeC: Aug 11 18 20 26 154 58 0:=B 0 13 paeB paeB
lemma paeD: Aug 4 4 6 1 10 11 0:=B 0 0 pmS pgC
lemma paeE: Aug 4 6 8 1 22 0 11:=D 11 0 paeD prk
lemma paeF: Aug 2 3 5 0 2 4 3:=G 3 0 pr plx
lemma paeG: Aug 3 5 5 0 7 2 9:=E 2 0 paeF pin
lemma paeH: Aug 1 5 6 1 20 0 0:=matrix_leaf (by decide)
lemma paeI: Aug 3 5 6 1 20 0 3:=X 20 1 0 paeH pUL
lemma paeJ: Aug 5 5 6 1 0 20 6:=E 20 1 pUL paeI
lemma paeK: Aug 6 9 10 2 43 24 2:=let a:=C 15 0 pfS pqm;B 2 1 prC a
lemma paeL: Aug 2 6 8 1 0 7 5:=D 5 0 ppw pkL
lemma paeM: Aug 6 8 10 1 39 28 0:=C 0 0 paeL pEc
lemma paeN: Aug 5 5 9 0 5 22 10:=C 10 0 phf pkk
lemma paeO: Aug 3 5 6 0 4 6 8:=D 8 0 pno pno
lemma paeP: Aug 5 5 6 1 3 11 11:=X 3 1 0 pBA paeO
lemma paeQ: Aug 5 5 6 1 3 17 6:=X 3 1 0 pBA pUZ
lemma paeR: Aug 5 6 9 1 3 14 17:=C 17 1 paaf paeQ
lemma paeS: Aug 11 17 20 11 155 90 0:=let a:=B 1 2 pKQ prm;let b:=B 39 2 pKA a;let c:=A 6 1 paeG paeJ;let d:=A 15 0 pfJ pOg;let e:=B 2 0 c d;let f:=B 42 2 e paeK;let g:=B 42 3 b f;let h:=C 0 0 paad pEb;let i:=B 38 1 h paeM;let j:=A 12 0 pdt pkE;let k:=B 4 0 j paeN;let l:=C 11 1 prv paeP;let m:=B 2 1 l paeR;let n:=B 36 2 k m;let o:=B 48 3 i n;B 0 5 g o
lemma paeT: Aug 10 11 18 9 9 81 37:=let a:=C 6 0 pdE plm;let b:=B 0 2 a poH;let c:=B 41 0 b paec;let d:=C 7 0 psU pOg;let e:=C 10 0 pdK poj;let f:=B 6 0 d e;let g:=B 40 3 f paej;B 37 4 c g
lemma paeU: Aug 5 5 10 0 23 25 1:=L 1 0 prp plm
lemma paeV: Aug 5 5 9 0 2 16 15:=A 15 0 pfJ plm
lemma paeW: Aug 5 5 9 0 2 25 10:=C 10 0 pnz prp
lemma paeX: Aug 5 6 9 3 6 16 10:=C 10 2 pqi paba
lemma paeY: Aug 5 6 9 0 3 29 9:=C 9 0 puf pUB
lemma paeZ: Aug 11 18 20 17 163 76 0:=let a:=A 0 1 pld pzy;let b:=E 22 0 a paeU;let c:=B 42 2 b paeK;let d:=B 2 0 paeV paeW;let e:=B 3 3 ppk paeX;let f:=B 35 6 d e;let g:=B 40 6 c f;let h:=B 2 0 paeW paeW;let i:=C 12 3 pmG pUO;let j:=B 0 0 i paeY;let k:=B 47 3 h j;let l:=B 36 5 k paek;B 0 8 g l
lemma pafa: Aug 5 6 9 0 6 22 12:=C 12 0 prv pEq
lemma pafb: Aug 3 4 6 0 14 6 1:=B 1 0 pcA pcA
lemma pafc: Aug 4 6 7 0 16 1 14:=C 14 0 pafb pzU
lemma pafd: Aug 6 7 9 0 4 30 16:=B 16 0 pafc pnt
lemma pafe: Aug 5 5 9 1 9 20 7:=C 7 0 psU pcl
lemma paff: Aug 3 4 4 0 0 0 12:=E 0 0 peY peY
lemma pafg: Aug 3 4 6 0 6 12 1:=B 1 0 pdr pdr
lemma pafh: Aug 4 5 7 2 11 1 9:=C 9 1 pcB pcX
lemma pafi: Aug 5 7 9 2 2 24 11:=C 11 0 pafh pvj
lemma pafj: Aug 11 18 20 21 159 68 0:=let a:=C 2 2 pah peb;let b:=E 3 3 pgR a;let c:=C 3 0 b pov;let d:=B 2 4 psR c;let e:=B 3 0 pps pafa;let f:=B 28 3 d e;let g:=B 4 0 pwH pafd;let h:=B 47 0 pOC g;let i:=B 36 0 f h;let j:=B 8 1 pafe pafe;let k:=B 3 0 pqI pafa;let l:=B 37 3 j k;let m:=Z 9 0 1 poY plX;let n:=E 6 0 pyI pafg;let o:=C 6 0 pFD n;let p:=C 0 0 m o;let q:=B 0 2 pafi pafi;let r:=B 47 4 p q;let s:=B 32 5 l r;B 0 10 i s
lemma pafk: Aug 18 20 22 43 134 0 137:=B 137 21 paem pafj
lemma pafl: Aug 20 44 71 353 0 353 0:=let a:=B 112 27 paeA paeA;let b:=B 128 26 paeC paeC;let c:=B 62 52 a b;let d:=B 128 27 paeS paeA;let e:=B 0 9 paeT paeT;let f:=B 145 17 e paeZ;let g:=B 112 35 d f;let h:=D 167 73 c g;let i:=B 91 43 pafk pafk;let j:=B 88 44 paen paen;let k:=D 186 88 i j;D 0 174 h k
lemma pafm: Aug 20 71 88 706 0 0 0:=D 0 353 pafl pafl
lemma pafn: Aug 5 7 9 4 13 12 10:=C 10 2 pacc padc
lemma pafo: Aug 4 5 5 3 1 2 10:=let a:=C 4 1 pnm pba;E 2 3 ptW a
lemma pafp: Aug 5 7 10 4 14 10 13:=D 13 2 pWJ pWJ
lemma pafq: Aug 7 9 11 9 17 29 8:=let a:=B 2 1 pacC pfv;let b:=B 3 2 pfU ptt;let c:=B 19 3 a b;B 8 5 pafn c
lemma pafr: Aug 7 19 21 35 71 38 0:=let a:=B 3 0 pds pej;let b:=B 0 3 ppv pafo;let c:=C 17 4 a b;let d:=B 9 4 pafn c;let e:=E 9 4 padd pafp;let f:=G 18 9 d e;let g:=B 6 2 padJ padn;let h:=C 3 1 pdB pdX;let i:=B 5 1 puo h;let j:=B 16 2 g i;let k:=B 9 5 pafp j;let l:=D 20 9 pafq k;D 0 18 f l
lemma pafs: Aug 5 5 7 3 8 11 5:=B 5 1 pfX psV
lemma paft: Aug 5 7 9 4 12 5 16:=let a:=B 0 1 pod pcE;C 16 2 a pacU
lemma pafu: Aug 7 9 10 9 17 25 7:=let a:=C 9 3 pacc pafs;B 7 4 a paft
lemma pafv: Aug 5 5 7 3 4 15 5:=B 5 1 pdR phB
lemma pafw: Aug 5 5 7 2 13 16 0:=B 0 0 pAg pkE
lemma pafx: Aug 5 7 10 3 14 10 15:=let a:=C 5 0 paaY psX;D 15 1 pacQ a
lemma pafy: Aug 3 5 6 1 10 6 3:=B 3 0 pdQ pqq
lemma pafz: Aug 5 6 7 2 17 5 9:=B 9 1 pafy padp
lemma pafA: Aug 5 5 7 2 5 17 5:=C 5 0 per pov
lemma pafB: Aug 4 5 6 1 8 15 0:=B 0 0 pfD pgZ
lemma pafC: Aug 5 6 7 2 21 4 7:=B 7 1 padJ pafB
lemma pafD: Aug 3 5 6 1 7 9 2:=C 2 0 phE pin
lemma pafE: Aug 4 5 6 2 6 8 5:=B 5 1 pal pal
lemma pafF: Aug 10 11 14 19 58 19 9:=let a:=B 3 2 pWq pkw;let b:=D 14 2 a pafA;let c:=C 7 0 pdx pWY;let d:=B 4 2 c pgs;let e:=B 3 2 pfU d;let f:=B 18 2 e pafC;let g:=B 6 5 b f;let h:=D 11 2 padb padb;let i:=B 5 2 pafD pafE;let j:=B 4 1 pfU pfj;let k:=B 15 2 i j;let l:=B 13 5 h k;B 9 9 g l
lemma pafG: Aug 14 19 21 71 35 74 0:=let a:=B 8 9 pafu pafu;let b:=D 8 3 pafs pafs;let c:=D 13 2 pafv pafw;let d:=E 11 5 b c;let e:=E 11 3 pafx pafx;let f:=B 9 6 d e;let g:=C 33 17 a f;let h:=B 4 1 pabL pfd;let i:=B 15 2 h pafz;let j:=B 8 4 paft i;let k:=B 9 8 pafq j;let l:=B 41 19 k pafF;B 0 36 g l
lemma pafH: Aug 3 5 6 2 5 9 1:=T 1 2 pin pbr
lemma pafI: Aug 5 6 6 3 15 4 6:=E 4 1 pafH puo
lemma pafJ: Aug 5 10 10 5 19 10 19:=let a:=X 1 1 4 pgr (V pabi);let b:=Z 6 5 0 (U a) pph;let c:=Z 13 0 0 (U pdh) pkE;Y 10 5 0 b c
lemma pafK: Aug 3 3 5 1 2 2 5:=let a:=O 5 1 pbZ pabw;A 5 1 pca a
lemma pafL: Aug 5 5 5 2 4 4 12:=let a:=F 2 1 pcf pafK;X 4 1 1 pgr a
lemma pafM: Aug 1 2 3 0 1 2 1:=matrix_leaf (by decide)
lemma pafN: Aug 5 5 6 2 4 12 7:=B 7 1 pvK pvK
lemma pafO: Aug 5 6 10 4 12 9 11:=let a:=B 2 1 phF ppv;D 11 2 pvL a
lemma pafP: Aug 10 20 21 54 58 49 0:=let a:=D 6 2 pgj pafE;let b:=D 4 1 phE phE;let c:=E 3 1 b pfU;let d:=B 12 3 pafI c;let e:=F 9 6 a d;let f:=X 10 5 10 paaX e;let g:=X 14 5 5 pafJ pafJ;let h:=Z 23 15 10 (U f) g;let i:=Z 10 2 2 pafL pafL;let j:=E 1 0 pafM pc;let k:=G 3 0 paH j;let l:=F 5 1 k phE;let m:=X 4 0 1 pcg l;let n:=Z 9 2 1 pWz m;let o:=Y 5 4 3 i (U n);let p:=D 9 2 pgT pafN;let q:=E 7 4 p pafO;let r:=B 12 9 o q;let s:=D 26 16 pabv r;C 0 29 h s
lemma pafQ: Aug 5 5 6 2 6 13 5:=let a:=F 3 1 paaM pdQ;B 5 2 pWy a
lemma pafR: Aug 5 6 10 4 12 10 11:=D 11 2 pafQ pafQ
lemma pafS: Aug 10 10 11 14 15 41 13:=let a:=Z 10 0 2 pcl (U paaQ);let b:=Z 9 2 2 (U pWr) pWr;let c:=F 7 4 a b;let d:=E 8 4 pafR pafO;B 13 8 c d
lemma pafT: Aug 5 5 5 5 2 2 8:=X 2 2 3 pYf pdc
lemma pafU: Aug 5 10 11 6 22 23 6:=let a:=Z 8 5 0 pafT pdh;let b:=B 5 0 pdg pdg;let c:=D 15 0 pfV b;C 6 1 a c
lemma pafV: Aug 3 3 6 3 2 4 1:=A 1 2 pdO peb
lemma pafW: Aug 3 6 6 3 7 4 4:=Y 4 3 0 pafV pGJ
lemma pafX: Aug 6 6 6 3 7 7 14:=X 7 3 0 pafW pFQ
lemma pafY: Aug 6 6 10 4 11 14 13:=let a:=E 4 1 padN pkd;A 13 3 a pafX
lemma pafZ: Aug 6 10 11 8 20 23 10:=let a:=D 10 2 pafN pJx;C 10 4 a pafY
lemma paga: Aug 10 11 11 14 46 14 16:=E 14 8 pafU pafZ
lemma pagb: Aug 5 5 10 4 8 10 9:=Z 9 2 2 pWr pWr
lemma pagc: Aug 5 5 6 2 9 12 3:=B 3 2 pck pWo
lemma pagd: Aug 5 6 10 4 13 10 10:=D 10 2 pagc pafN
lemma page: Aug 5 10 11 8 21 19 6:=D 6 4 pagb pagd
lemma pagf: Aug 5 6 6 2 16 5 7:=let a:=T 2 0 pafK pWx;E 5 1 puo a
lemma pagg: Aug 21 21 39 218 0 0 0:=let a:=E 0 71 pafr pafG;let b:=D 28 13 pafS pabv;let c:=L 13 2 pafI pagf;let d:=C 7 5 pafO c;let e:=E 12 9 page d;let f:=O 29 17 paga e;let g:=B 0 31 b f;let h:=E 0 58 pafP g;B 0 112 a h
lemma pagh: Aug 5 5 10 3 10 10 10:=let a:=G 4 0 pbQ pWp;let b:=F 2 0 pce a;let c:=X 5 0 1 b paaP;Z 10 2 1 (U pWr) c
lemma pagi: Aug 5 5 6 2 8 13 3:=B 3 2 pdg pWo
lemma pagj: Aug 5 6 10 4 11 10 11:=D 11 2 pagi pvL
lemma pagk: Aug 3 5 6 1 7 8 3:=C 3 0 pdQ pWx
lemma pagl: Aug 5 6 6 2 16 6 6:=E 6 1 pagk pagk
lemma pagm: Aug 6 6 10 4 12 12 14:=B 14 2 pagl pagl
lemma pagn: Aug 6 10 11 8 21 25 8:=C 8 4 pafO pagm
lemma pago: Aug 10 11 11 15 45 14 15:=let a:=D 7 4 paaS pagj;E 14 8 a pagn
lemma pagp: Aug 6 10 10 9 19 8 19:=let a:=D 8 2 pgo pgO;E 8 5 a pabt
lemma pagq: Aug 10 11 20 27 30 28 27:=let a:=B 13 2 ptC ptF;let b:=A 11 3 paaF a;let c:=Z 10 0 0 pty pxG;let d:=Y 6 5 0 b (U c);let e:=B 14 9 d pagp;let f:=X 0 5 0 pqp psW;let g:=Z 9 5 0 f psX;let h:=F 2 0 pce paaO;let i:=X 6 0 2 h (V pfX);let j:=Z 8 0 2 pty i;let k:=Y 7 5 2 g (U j);let l:=E 5 0 pun pWU;let m:=G 11 1 pabo l;let n:=E 9 4 m pafY;let o:=B 14 6 k n;D 27 13 e o
lemma pagr: Aug 5 10 11 7 22 21 6:=D 6 4 pagh pafO
lemma pags: Aug 5 6 6 3 15 5 5:=E 5 1 pabp pafD
lemma pagt: Aug 20 21 22 115 114 0 0:=let a:=Z 9 2 1 pWz paaR;let b:=Y 7 3 3 pagh (U a);let c:=E 8 4 pafR pafR;let d:=B 14 8 b c;let e:=D 27 14 d pafS;let f:=B 30 15 pago pago;let g:=B 0 30 e f;let h:=B 13 2 pags pagf;let i:=C 8 5 pagd h;let j:=E 13 9 pagr i;let k:=B 30 16 paga j;let l:=B 0 30 pagq k;B 0 57 g l
lemma pagu: Aug 10 10 11 13 14 44 13:=let a:=E 8 4 pafO pafO;B 13 8 pabl a
lemma pagv: Aug 5 5 10 5 4 12 8:=Z 8 5 0 pafT pkE
lemma pagw: Aug 5 10 11 6 21 18 11:=let a:=X 10 0 1 pyc pafy;let b:=B 10 0 ptx pqS;let c:=D 10 0 a b;D 11 1 pagv c
lemma pagx: Aug 5 6 6 2 18 5 5:=E 5 2 pabr pafH
lemma pagy: Aug 10 11 11 14 46 13 17:=let a:=B 16 2 pagx pagx;let b:=C 6 4 pacL a;E 13 8 pagw b
lemma pagz: Aug 5 5 6 2 7 13 4:=B 4 1 paaP pWq
lemma pagA: Aug 5 6 10 4 13 9 11:=D 11 2 pafQ pagz
lemma pagB: Aug 11 20 21 60 54 52 0:=let a:=H 10 5 pAm pabB;let b:=Z 10 0 0 pty pty;let c:=Y 7 5 0 a (U b);let d:=B 14 9 c pagp;let e:=X 4 1 1 paaY paaP;let f:=Z 9 0 2 pph (U e);let g:=F 8 4 f pagb;let h:=E 9 4 pagd pagA;let i:=B 13 8 g h;let j:=D 25 14 d i;let k:=Z 11 0 2 pdh (U pWr);let l:=D 7 4 k pafO;let m:=E 14 8 l pafZ;let n:=D 8 2 pabz paba;let o:=C 7 5 n padm;let p:=E 11 10 page o;let q:=O 27 18 m p;C 0 32 j q
lemma pagC: Aug 21 22 40 229 0 0 0:=let a:=D 31 13 pagu pagu;let b:=B 32 14 pagy pagy;let c:=B 0 28 a b;let d:=B 0 60 c pagB;B 0 114 pagt d
lemma pagD: Aug 3 5 5 1 8 4 4:=F 4 1 pnM pdQ
lemma pagE: Aug 5 6 6 3 9 6 9:=E 6 1 puc padJ
lemma pagF: Aug 3 5 6 1 6 5 6:=D 6 0 pcL pqR
lemma pagG: Aug 4 5 5 1 2 4 12:=E 4 1 ptW pfg
lemma pagH: Aug 5 5 6 2 7 15 2:=B 2 1 ppv ppm
lemma pagI: Aug 5 6 6 2 6 5 15:=E 5 2 pVY pXe
lemma pagJ: Aug 3 3 6 0 4 6 4:=Z 4 0 0 pdP pdP
lemma pagK: Aug 3 6 6 0 10 4 9:=Y 4 0 0 pji (U pagJ)
lemma pagL: Aug 6 6 6 3 7 8 13:=X 7 3 0 pafW pagK
lemma pagM: Aug 6 6 11 4 13 17 12:=A 12 3 pabs pagL
lemma pagN: Aug 6 11 11 8 24 9 25:=let a:=G 13 2 pagH pagI;E 9 4 a pagM
lemma pagO: Aug 3 5 6 1 3 9 4:=D 4 0 pdQ pkW
lemma pagP: Aug 3 6 6 3 11 2 4:=E 2 0 pafV pGJ
lemma pagQ: Aug 11 13 21 40 92 21 0:=let a:=B 7 1 pagD pagD;let b:=T 6 2 a pabb;let c:=E 5 1 pagF pagF;let d:=B 7 2 pagE c;let e:=C 17 5 b d;let f:=B 0 1 pki pagG;let g:=B 4 3 pacK f;let h:=B 4 1 pVS pVR;let i:=B 4 2 h pWP;let j:=B 27 4 g i;let k:=B 10 10 e j;let l:=B 11 1 pdn pdn;let m:=B 1 2 pagO l;let n:=D 12 3 pafv m;let o:=B 3 2 pfU prD;let p:=B 10 1 pagP paea;let q:=C 11 4 o p;let r:=E 10 7 n q;let s:=B 11 13 pagN r;B 0 21 k s
lemma pagR: Aug 5 5 6 1 6 14 6:=X 6 1 0 pCB pabr
lemma pagS: Aug 5 6 6 2 18 4 6:=E 4 1 pfU pfU
lemma pagT: Aug 3 3 6 0 3 9 3:=D 3 0 pdP pbq
lemma pagU: Aug 3 6 6 0 20 3 5:=E 3 0 pagT pqB
lemma pagV: Aug 3 6 6 0 20 2 6:=E 2 0 pBF pBF
lemma pagW: Aug 6 6 11 2 9 17 18:=let a:=B 20 0 pagU pagV;A 18 0 pagS a
lemma pagX: Aug 11 11 13 16 15 54 22:=let a:=G 13 1 pagR pOi;let b:=E 7 2 a pagW;let c:=D 11 3 pacP pads;let d:=B 4 2 puo pgO;let e:=B 10 1 pagP paev;let f:=C 12 4 d e;let g:=E 8 7 c f;B 22 12 b g
lemma pagY: Aug 5 5 6 2 7 14 3:=B 3 2 pdg pWE
lemma pagZ: Aug 3 5 6 0 9 3 8:=C 8 0 pcZ pAl
lemma paha: Aug 5 6 6 2 6 7 13:=E 7 2 pagZ puc
lemma pahb: Aug 2 3 5 0 12 2 0:=C 0 0 peX pde
lemma pahc: Aug 2 5 7 0 23 2 2:=D 2 0 pahb pry
lemma pahd: Aug 5 6 7 1 4 15 12:=B 12 1 pyO pqi
lemma pahe: Aug 10 11 13 15 16 53 16:=let a:=C 2 0 pce pfL;let b:=X 8 0 1 a padJ;let c:=B 6 1 pagY b;let d:=B 4 2 pZB paha;let e:=C 22 4 c d;let f:=B 0 3 ppm pafo;let g:=B 3 4 pWJ f;let h:=D 2 0 ptD pni;let i:=X 22 1 0 h pahc;let j:=E 22 1 pahc i;let k:=B 3 1 j pahd;let l:=B 31 2 g k;B 16 8 e l
lemma pahf: Aug 2 5 6 0 8 4 4:=D 4 0 pcH pcH
lemma pahg: Aug 5 5 6 1 7 13 6:=X 7 0 1 pahf pafD
lemma pahh: Aug 5 6 6 2 6 6 14:=E 6 1 pWL pWL
lemma pahi: Aug 3 5 6 0 6 6 7:=D 7 0 pqR pqR
lemma pahj: Aug 5 6 6 1 15 5 10:=E 5 0 pfU pahi
lemma pahk: Aug 3 6 6 0 8 5 9:=Y 5 0 0 pkQ (U pGJ)
lemma pahl: Aug 6 6 6 3 5 10 13:=W 5 0 padk pahk
lemma pahm: Aug 5 6 7 2 14 4 12:=B 12 1 pabG pzy
lemma pahn: Aug 3 4 6 2 6 5 2:=T 2 1 pfO pbg
lemma paho: Aug 4 6 6 3 9 5 6:=E 5 1 pahn pZA
lemma pahp: Aug 11 13 21 33 105 33 0:=let a:=B 2 1 ppm ppm;let b:=B 5 1 a pahg;let c:=B 4 2 pahh pahh;let d:=C 25 4 b c;let e:=B 4 1 pafA pacX;let f:=B 4 4 pWZ padD;let g:=B 30 6 e f;let h:=B 11 9 d g;let i:=G 13 2 pfV pahh;let j:=A 12 3 pahj pahl;let k:=E 7 4 i j;let l:=D 14 3 pafA padI;let m:=E 4 0 pagJ pagJ;let n:=O 9 3 m paho;let o:=C 11 3 pahm n;let p:=E 9 5 l o;let q:=B 22 10 k p;B 0 17 h q
lemma pahq: Aug 21 22 26 135 0 135 0:=let a:=B 4 1 paba pagR;let b:=B 4 2 pZB pZB;let c:=C 21 4 a b;let d:=B 5 2 pWJ pWJ;let e:=B 26 4 d padz;let f:=B 21 8 c e;let g:=B 0 16 f pagX;let h:=B 61 31 pagQ g;let i:=B 0 16 pahe pagX;let j:=B 74 33 i pahp;B 0 64 h j
lemma pahr: Aug 21 26 44 270 0 0 0:=D 0 135 pahq pahq
lemma pahs: Aug 4 5 7 3 12 3 5:=C 5 2 pfP pbT
lemma paht: Aug 5 5 5 0 3 5 17:=E 5 0 pdo psW
lemma pahu: Aug 5 5 6 1 7 7 11:=X 7 0 1 pahf pWL
lemma pahv: Aug 5 6 9 2 12 20 6:=C 6 1 pqL pahu
lemma pahw: Aug 5 5 7 0 4 10 15:=B 15 0 phJ pAm
lemma pahx: Aug 10 13 18 19 20 73 25:=let a:=C 9 2 pqg poO;let b:=C 10 0 pux pog;let c:=B 3 0 a b;let d:=C 11 1 pahs pxu;let e:=F 0 2 phG paaT;let f:=A 15 0 e paht;let g:=C 4 2 padO f;let h:=B 4 3 d g;let i:=B 38 7 c h;let j:=B 10 2 pahv pahv;let k:=B 4 1 ptw pcX;let l:=C 15 0 k phg;let m:=C 8 0 pay pahw;let n:=B 3 2 l m;let o:=B 35 5 j n;B 25 9 i o
lemma pahy: Aug 5 6 6 3 9 5 10:=E 5 1 pabp pWL
lemma pahz: Aug 5 5 7 2 3 12 10:=A 10 0 pEw pkk
lemma pahA: Aug 5 7 9 3 8 17 11:=C 11 2 pacd pahz
lemma pahB: Aug 4 5 6 0 17 8 2:=B 2 0 phd pdz
lemma pahC: Aug 5 6 7 2 11 3 15:=let a:=B 1 2 pabS pbr;B 15 0 a pahB
lemma pahD: Aug 4 6 6 0 18 0 12:=E 0 0 pmh pmh
lemma pahE: Aug 6 6 9 3 0 22 15:=B 15 3 pahD pBb
lemma pahF: Aug 6 9 11 3 51 24 0:=B 0 3 paeY pahE
lemma pahG: Aug 5 5 7 1 4 7 15:=A 15 0 ptE ptG
lemma pahH: Aug 5 7 9 2 11 24 6:=C 6 1 pvr pahG
lemma pahI: Aug 4 6 7 1 11 3 13:=let a:=C 2 0 py pft;C 13 1 pafb a
lemma pahJ: Aug 5 6 7 1 11 8 13:=B 13 1 pwL pabU
lemma pahK: Aug 4 5 7 1 9 4 10:=C 10 1 pui pcX
lemma pahL: Aug 4 5 7 0 15 2 10:=C 10 0 ppp pmF
lemma pahM: Aug 5 7 8 2 7 15 13:=B 13 2 pahL paci
lemma pahN: Aug 2 4 6 1 6 2 3:=D 3 0 pq pD
lemma pahO: Aug 3 4 6 0 4 9 4:=D 4 0 pfQ pem
lemma pahP: Aug 3 6 6 0 4 7 9:=C 9 0 phW pahO
lemma pahQ: Aug 3 6 6 0 4 6 10:=Y 6 0 0 pkB pkB
lemma pahR: Aug 6 6 6 0 4 13 19:=X 4 0 0 pahP pahQ
lemma pahS: Aug 5 5 8 2 6 10 11:=B 11 1 pbw pbw
lemma pahT: Aug 10 14 18 20 22 75 25:=let a:=B 8 1 pahK pahK;let b:=B 5 2 pvf a;let c:=D 8 1 plw pod;let d:=C 6 1 c pahG;let e:=B 5 2 pahM d;let f:=B 33 4 b e;let g:=F 6 0 pahN pkr;let h:=D 5 1 ptO g;let i:=C 11 0 pXj pahR;let j:=E 5 2 h i;let k:=D 9 2 pdu pdu;let l:=A 13 0 pnP psX;let m:=D 9 1 pahS l;let n:=E 7 3 k m;let o:=B 42 7 j n;C 25 11 f o
lemma pahU: Aug 5 5 7 1 7 11 10:=A 10 0 pEI pph
lemma pahV: Aug 4 6 7 1 14 1 13:=C 13 1 pafb padu
lemma pahW: Aug 4 5 6 1 12 7 4:=B 4 0 pfy paaV
lemma pahX: Aug 5 6 7 2 13 6 11:=B 11 1 pXb pahW
lemma pahY: Aug 9 11 14 11 42 10 39:=let a:=B 9 2 pahI pabR;let b:=B 5 3 pahA a;let c:=C 10 1 pve pahU;let d:=B 12 2 pahV pahX;let e:=B 5 3 c d;B 39 5 b e
lemma pahZ: Aug 14 18 21 42 153 56 0:=let a:=B 31 11 pahY pahY;B 0 22 pahT a
lemma paia: Aug 18 21 27 81 108 0 114:=let a:=C 5 2 pqL pWs;let b:=B 9 3 pRO pahy;let c:=B 6 3 a b;let d:=C 10 1 padB png;let e:=B 9 2 d pahC;let f:=B 4 4 pahA e;let g:=B 36 7 c f;let h:=B 10 1 pahI pahJ;let i:=B 9 2 pahH h;let j:=B 47 4 pahF i;let k:=B 27 7 g j;let l:=B 0 20 pahx k;B 114 42 l pahZ
lemma paib: Aug 5 5 7 0 3 11 15:=B 15 0 pll pAm
lemma paic: Aug 5 7 9 2 7 23 9:=C 9 0 pcG paib
lemma paid: Aug 5 6 10 3 9 18 9:=let a:=B 7 1 plk plk;D 9 1 a paeP
lemma paie: Aug 6 10 10 6 36 6 18:=E 6 3 paid paid
lemma paif: Aug 5 6 6 3 9 4 11:=E 4 1 pXe puo
lemma paig: Aug 5 5 7 1 5 6 15:=A 15 0 ptC ptG
lemma paih: Aug 5 6 6 0 12 4 16:=E 4 0 paeO paeO
lemma paii: Aug 5 5 7 2 6 9 10:=A 10 0 pXp pcl
lemma paij: Aug 5 5 7 1 8 10 10:=S 10 0 pls pph
lemma paik: Aug 5 6 7 1 9 5 17:=B 17 1 pzb pacv
lemma pail: Aug 11 13 19 22 30 85 20:=let a:=C 5 2 pXt pWh;let b:=B 9 3 pRO paif;let c:=B 6 3 a b;let d:=C 5 1 padO paig;let e:=C 9 1 pnr peM;let f:=B 13 2 e pahm;let g:=B 7 3 d f;let h:=B 42 5 c g;let i:=D 6 1 pGc pVZ;let j:=B 9 0 pahy paih;let k:=B 6 3 i j;let l:=D 8 1 paii paij;let m:=B 7 1 paco paik;let n:=B 11 3 l m;let o:=B 43 6 k n;B 20 12 h o
lemma paim: Aug 5 5 7 2 5 10 10:=A 10 0 pEw pcl
lemma pain: Aug 5 5 7 2 7 8 10:=S 10 0 pEw pcl
lemma paio: Aug 6 6 6 3 5 11 12:=let a:=B 2 1 pdO pdO;let b:=A 1 2 pdO a;let c:=Y 3 3 0 b pkB;W 5 0 c pahk
lemma paip: Aug 10 10 14 15 13 37 30:=let a:=C 8 1 pqf pbd;let b:=D 6 1 a prz;let c:=A 12 3 paet paio;let d:=E 6 3 b c;let e:=D 9 0 paT phx;let f:=D 7 1 pbj paT;let g:=D 6 3 e f;let h:=D 10 1 paeD png;let i:=F 5 1 pMj pts;let j:=E 4 1 pabL pun;let k:=B 9 2 i j;let l:=C 13 4 h k;let m:=E 7 6 g l;B 30 10 d m
lemma paiq: Aug 4 4 6 0 9 12 2:=B 2 0 paN pgu
lemma pair: Aug 4 6 7 0 18 2 12:=C 12 0 prd paiq
lemma pais: Aug 3 5 6 0 12 6 4:=B 4 0 pqq pqq
lemma pait: Aug 6 7 9 3 6 21 15:=let a:=B 0 1 pnn pgw;let b:=B 9 3 pais a;B 15 3 pair b
lemma paiu: Aug 1 5 6 0 20 2 0:=matrix_leaf (by decide)
lemma paiv: Aug 2 5 6 1 19 1 1:=D 1 0 plr pahb
lemma paiw: Aug 3 5 6 1 19 3 1:=X 19 0 1 paiu paiv
lemma paix: Aug 3 4 6 1 5 10 1:=C 1 0 pfO pim
lemma paiy: Aug 4 5 6 1 19 5 1:=E 5 1 pyI paix
lemma paiz: Aug 5 5 7 1 6 12 10:=A 10 0 pEI poj
lemma paiA: Aug 11 14 19 24 32 82 22:=let a:=B 5 2 pvr paii;let b:=C 4 0 pW pfu;let c:=C 13 1 pafb b;let d:=B 6 2 c pXc;let e:=B 13 3 a d;let f:=B 4 3 paic pait;let g:=B 38 5 e f;let h:=D 9 1 paim pahU;let i:=B 18 1 paiw paiy;let j:=B 6 2 paco i;let k:=B 8 4 h j;let l:=D 10 1 pXq paiz;let m:=B 17 0 paac pahB;let n:=B 8 0 padM m;let o:=B 7 3 l n;let p:=B 44 6 k o;B 22 13 g p
lemma paiB: Aug 14 19 21 56 134 42 0:=let a:=C 8 3 pafh pacV;let b:=C 8 2 pvd paim;let c:=B 6 4 a b;let d:=C 13 2 pvB pWJ;let e:=C 6 2 pay pain;let f:=B 5 4 d e;let g:=B 22 8 c f;let h:=C 20 15 g paip;B 0 24 h paiA
lemma paiC: Aug 21 27 37 189 0 196 0:=let a:=B 7 1 pagD plk;let b:=C 7 2 pqO a;let c:=B 5 4 pVU b;let d:=B 5 2 phh paic;let e:=B 29 4 c d;let f:=D 10 3 pfZ pfZ;let g:=D 3 3 pbx pbx;let h:=E 6 6 f g;let i:=B 24 12 paie h;let j:=C 19 18 e i;let k:=B 0 22 j pail;let l:=B 82 56 k paiB;B 0 108 paia l
lemma paiD: Aug 21 37 55 385 0 0 0:=let a:=B 111 42 pahZ pahZ;let b:=B 78 56 paiB paiB;let c:=B 0 112 a b;D 0 196 paiC c
lemma paiE: Aug 5 7 9 2 11 15 13:=C 13 1 pacj pxu
lemma paiF: Aug 5 6 8 1 3 24 8:=B 8 0 puj puf
lemma paiG: Aug 5 8 9 2 5 11 23:=let a:=A 3 1 pcH paeI;C 23 1 a paiF
lemma paiH: Aug 4 4 6 0 8 13 2:=L 2 0 paN pcQ
lemma paiI: Aug 4 6 8 1 24 4 7:=B 7 0 png paiH
lemma paiJ: Aug 4 4 6 0 10 11 2:=B 2 0 paN poq
lemma paiK: Aug 4 6 8 1 21 2 10:=C 10 0 paeD paiJ
lemma paiL: Aug 4 5 6 1 9 13 1:=B 1 1 phd pcV
lemma paiM: Aug 5 6 8 2 20 7 8:=B 8 1 pWM paiL
lemma paiN: Aug 5 5 7 1 5 13 10:=A 10 0 pls poj
lemma paiO: Aug 5 7 10 2 10 20 12:=D 12 1 paiN paiN
lemma paiP: Aug 5 6 7 1 19 6 9:=B 9 1 pGM paiL
lemma paiQ: Aug 15 19 21 43 109 109 0:=let a:=B 8 2 pacS paiE;let b:=D 4 0 pbb ppp;let c:=C 16 2 b prV;let d:=B 2 2 c paiG;let e:=B 23 5 a d;let f:=E 6 3 pade pade;let g:=D 14 2 plq poL;let h:=C 12 0 pyW pahR;let i:=C 23 1 paiI h;let j:=E 7 2 g i;let k:=B 26 4 f j;let l:=C 55 10 e k;let m:=C 16 2 psx pafA;let n:=B 3 3 m pait;let o:=C 15 2 psA puy;let p:=B 19 2 paiK paiM;let q:=B 6 3 o p;let r:=B 27 6 n q;let s:=B 17 1 pJy paiP;let t:=B 7 3 paiO s;let u:=C 22 2 paiI paey;let v:=B 4 3 padS u;let w:=B 33 6 t v;let x:=B 54 11 r w;B 0 23 l x
lemma paiR: Aug 5 7 10 4 11 15 11:=D 11 3 pxu pacK
lemma paiS: Aug 4 5 6 0 10 10 5:=B 5 0 paaV paaV
lemma paiT: Aug 5 6 8 1 23 6 9:=B 9 0 paiL paiS
lemma paiU: Aug 10 15 20 25 29 53 42:=let a:=E 7 4 paiR paiR;let b:=C 8 0 plk pph;let c:=D 13 3 b pnF;let d:=D 17 1 pacM ppN;let e:=E 7 3 c d;let f:=B 23 7 a e;let g:=E 7 2 pade paiO;let h:=D 10 0 phx poA;let i:=D 10 2 h phz;let j:=B 21 1 padq paiT;let k:=E 8 3 i j;let l:=B 30 5 g k;D 42 10 f l
lemma paiV: Aug 5 6 7 2 19 1 11:=B 11 2 pmu pBa
lemma paiW: Aug 5 6 7 1 20 4 10:=B 10 1 poo padp
lemma paiX: Aug 5 7 10 1 8 20 15:=let a:=B 10 0 pkj pdK;D 15 0 pnd a
lemma paiY: Aug 4 5 6 0 11 14 1:=E 14 0 pnf pafb
lemma paiZ: Aug 5 6 7 0 23 3 11:=B 11 0 poo paiY
lemma paja: Aug 6 7 10 2 7 18 21:=B 21 2 paiZ pafC
lemma pajb: Aug 1 3 3 0 4 0 2:=matrix_leaf (by decide)
lemma pajc: Aug 11 15 20 29 25 54 47:=let a:=D 16 0 pXn pwI;let b:=B 18 1 paiV paiW;let c:=B 2 3 a b;let d:=Z 8 1 0 (U (V (U plk))) (V pty);let e:=D 11 1 paes d;let f:=B 18 2 paiM paiM;let g:=B 11 4 e f;let h:=B 29 7 c g;let i:=B 6 2 paiX paja;let j:=A 4 0 pajb pdP;let k:=C 5 0 pdZ j;let l:=E 4 0 pdB k;let m:=L 6 0 pWl l;let n:=A 9 0 pcd pkk;let o:=D 9 3 m n;let p:=B 5 2 puh padn;let q:=B 8 1 pgj padp;let r:=B 15 3 p q;let s:=B 6 7 o r;let t:=B 25 13 i s;B 47 16 h t
lemma pajd: Aug 5 7 10 0 4 20 19:=D 19 0 pwI pwI
lemma paje: Aug 5 5 7 3 1 18 5:=B 5 1 pUV puz
lemma pajf: Aug 3 5 5 0 10 0 9:=E 0 0 pmk pkW
lemma pajg: Aug 5 7 10 3 1 15 18:=D 18 0 paje pOm
lemma pajh: Aug 3 6 6 0 14 2 9:=E 2 0 pio pBF
lemma paji: Aug 4 6 6 1 13 0 13:=E 0 0 ppw ppo
lemma pajj: Aug 6 6 7 1 2 22 13:=B 13 1 pajh paji
lemma pajk: Aug 6 7 10 1 3 23 22:=C 22 1 pOA pajj
lemma pajl: Aug 7 10 11 4 38 40 0:=B 0 1 pajg pajk
lemma pajm: Aug 4 4 6 1 9 9 2:=L 2 0 py pef
lemma pajn: Aug 6 6 7 1 5 19 13:=B 13 1 pajh paea
lemma pajo: Aug 6 7 10 2 5 24 18:=C 18 1 pzA pajn
lemma pajp: Aug 4 5 6 0 13 10 3:=B 3 0 pds pfm
lemma pajq: Aug 5 6 8 2 20 3 11:=B 11 2 pajp pBa
lemma pajr: Aug 11 15 20 20 15 65 64:=let a:=D 17 1 pWQ pWQ;let b:=T 9 0 pajm paiJ;let c:=C 18 2 b paeb;let d:=B 9 3 a c;let e:=B 33 5 pajl d;let f:=D 18 2 pzm pacU;let g:=B 3 2 f pajo;let h:=C 8 0 pvK plm;let i:=D 19 1 pwu h;let j:=B 18 2 pajq pajq;let k:=B 3 4 i j;let l:=B 32 7 g k;B 64 11 e l
lemma pajs: Aug 15 20 21 35 126 126 0:=let a:=D 18 1 ptX pXr;let b:=D 11 1 pahz paiN;let c:=E 5 3 a b;let d:=E 6 2 padT padT;let e:=B 26 4 c d;let f:=E 4 0 pajd pajd;let g:=B 35 5 f padU;let h:=D 62 5 e g;B 0 20 h pajr
lemma pajt: Aug 5 7 9 2 6 16 15:=C 15 0 pvB pacY
lemma paju: Aug 5 7 9 1 7 18 15:=let a:=C 8 0 pfR pvw;C 15 1 a pnd
lemma pajv: Aug 5 7 10 2 7 15 17:=D 17 2 pwI pafA
lemma pajw: Aug 4 6 7 1 18 3 9:=C 9 1 pnr pajm
lemma pajx: Aug 6 8 9 3 6 18 21:=let a:=B 9 0 pri paiJ;B 21 2 a padq
lemma pajy: Aug 5 5 6 1 12 14 1:=X 12 1 0 pAS pmu
lemma pajz: Aug 5 6 8 1 23 2 12:=B 12 1 pmu pajy
lemma pajA: Aug 11 15 19 18 16 57 70:=let a:=C 18 1 pack pacX;let b:=B 16 2 pajw pafz;let c:=B 6 3 a b;let d:=D 0 0 pud pM;let e:=A 5 0 pdZ pmq;let f:=E 4 0 d e;let g:=A 4 1 per paeJ;let h:=C 22 3 f g;let i:=B 3 3 h pajx;let j:=B 22 6 c i;let k:=D 19 0 ppN pvW;let l:=B 22 1 pajz paiT;let m:=B 7 2 k l;let n:=B 35 3 pajl m;B 70 7 j n
lemma pajB: Aug 15 19 21 34 118 127 0:=let a:=B 5 1 pajt paju;let b:=D 10 0 pmF phx;let c:=C 14 1 b prq;let d:=B 4 1 paiG c;let e:=B 31 3 a d;let f:=C 12 3 pahL pWW;let g:=E 4 2 f pajv;let h:=B 30 5 g padU;let i:=C 57 10 e h;B 0 18 i pajA
lemma pajC: Aug 21 39 60 313 0 313 0:=let a:=B 66 43 paiQ paiQ;let b:=B 0 29 paiU pajc;let c:=B 72 35 b pajs;let d:=B 129 89 a c;let e:=B 84 34 pajB pajB;let f:=B 91 35 pajs pajs;let g:=B 184 70 e f;D 0 138 d g
lemma pajD: Aug 21 60 78 626 0 0 0:=D 0 313 pajC pajC
lemma pajE: Aug 5 7 8 1 5 11 20:=let a:=B 3 1 pabI pbd;B 20 0 a pss
lemma pajF: Aug 4 5 7 0 14 0 12:=C 12 0 pru pkp
lemma pajG: Aug 8 10 13 4 65 4 28:=let a:=B 0 1 pxm pxm;let b:=B 13 0 pacd pajF;let c:=B 4 1 pajE b;B 28 2 a c
lemma pajH: Aug 5 6 8 1 3 16 14:=B 14 0 pfB pmG
lemma pajI: Aug 5 6 6 1 15 2 13:=E 2 1 pxM pmy
lemma pajJ: Aug 6 6 8 1 3 22 15:=B 15 1 pkS pajI
lemma pajK: Aug 6 8 11 2 38 29 2:=B 2 1 pajH pajJ
lemma pajL: Aug 5 7 8 0 4 20 15:=B 15 0 pahL pahL
lemma pajM: Aug 4 6 7 1 21 1 9:=B 9 1 pnr pri
lemma pajN: Aug 8 11 13 4 64 4 36:=let a:=B 20 1 pajM pajM;let b:=B 2 2 pajL a;B 36 2 pajK b
lemma pajO: Aug 7 8 10 2 34 32 2:=B 2 2 pajL psy
lemma pajP: Aug 8 10 14 4 64 4 32:=B 32 2 pajO pajO
lemma pajQ: Aug 5 7 8 1 1 15 19:=C 19 0 pzk pzm
lemma pajR: Aug 7 8 11 1 35 42 1:=let a:=B 23 0 pOA pOA;B 1 0 pajQ a
lemma pajS: Aug 4 6 7 1 16 2 11:=C 11 1 prd png
lemma pajT: Aug 8 11 14 4 77 4 32:=let a:=B 15 1 pajS pajS;let b:=B 3 2 pajE a;B 32 3 pajR b
lemma pajU: Aug 14 16 21 16 128 133 0:=let a:=B 60 4 pajP pajP;let b:=B 73 4 pajT pajT;B 0 8 a b
lemma pajV: Aug 16 21 27 32 254 0 112:=let a:=B 61 4 pajG pajG;let b:=B 60 4 pajN pajN;let c:=B 0 8 a b;B 112 16 c pajU
lemma pajW: Aug 16 21 28 32 266 0 112:=B 112 16 pajU pajU
lemma pajX: Aug 21 28 32 64 0 224 234:=B 234 32 pajW pajW
lemma pajY: Aug 21 32 55 128 0 456 160:=let a:=B 222 32 pajV pajV;D 160 64 a pajX
lemma pajZ: Aug 4 5 6 0 13 4 8:=B 8 0 pfR pfi
lemma paka: Aug 5 6 8 1 5 17 12:=B 12 0 pqi pajZ
lemma pakb: Aug 10 14 16 15 17 50 50:=let a:=A 3 2 pnA ptF;let b:=B 19 2 pss a;let c:=B 12 2 pajF pacc;let d:=B 1 2 b c;let e:=B 5 2 pahM pahM;let f:=B 26 4 d e;let g:=B 4 2 pAl pRy;let h:=B 15 2 pGf g;let i:=B 3 1 h paka;let j:=B 5 0 pam pcO;let k:=E 14 1 puS j;let l:=B 8 2 k puY;let m:=B 24 4 i l;B 50 7 f m
lemma pakc: Aug 3 4 6 0 12 6 2:=B 2 0 pgL pgL
lemma pakd: Aug 4 6 7 0 12 6 12:=let a:=B 4 0 pei pei;C 12 0 pakc a
lemma pake: Aug 11 14 16 17 15 62 48:=let a:=B 0 0 psg pAq;let b:=B 14 0 pacj pahL;let c:=B 11 0 pahI pakd;let d:=B 8 1 b c;let e:=B 38 2 a d;let f:=B 4 1 pbC pam;let g:=B 9 2 f pafh;let h:=B 4 1 pE pE;let i:=C 5 2 pabZ h;let j:=C 10 1 pwp png;let k:=B 11 2 i j;let l:=B 4 5 g k;let m:=C 8 1 prh pajm;let n:=B 16 2 pair m;let o:=B 3 2 pvy n;let p:=B 24 4 l o;B 48 13 e p
lemma pakf: Aug 16 21 28 48 231 0 96:=let a:=B 0 17 pakb pake;B 96 32 pajU a
lemma pakg: Aug 21 32 56 160 0 417 128:=let a:=B 183 48 pakf pakf;D 128 96 pajX a
lemma pakh: Aug 4 5 7 0 19 3 7:=A 7 0 pnS pfJ
lemma paki: Aug 4 5 7 0 12 3 11:=A 11 0 pry pnz
lemma pakj: Aug 5 6 7 3 0 6 18:=let a:=D 0 2 pahb paaT;let b:=X 19 0 2 pUL a;B 18 2 paeI b
lemma pakk: Aug 10 13 17 8 9 73 51:=let a:=B 2 1 ppU pla;let b:=B 18 0 psx pakh;let c:=B 11 0 pve paki;let d:=B 3 1 b c;let e:=B 35 2 a d;let f:=C 17 0 pGf pxl;let g:=B 3 0 pmn f;let h:=C 6 3 pacF pakj;let i:=B 6 0 pAl pue;let j:=C 20 2 i pnl;let k:=B 1 2 h j;let l:=B 38 5 g k;B 51 5 e l
lemma pakl: Aug 2 3 6 0 12 0 2:=Z 2 0 0 pde pde
lemma pakm: Aug 3 4 6 0 8 12 0:=B 0 0 pfQ pfQ
lemma pakn: Aug 4 6 7 1 23 2 7:=B 7 1 pakm png
lemma pako: Aug 7 9 11 2 36 41 2:=let a:=B 23 0 pOA paiZ;B 2 0 pTZ a
lemma pakp: Aug 4 5 6 1 14 9 1:=B 1 0 pod phe
lemma pakq: Aug 4 5 6 0 15 12 0:=B 0 0 pZN plE
lemma pakr: Aug 5 6 8 1 21 1 14:=B 14 0 pakp pakq
lemma paks: Aug 5 7 9 1 5 22 13:=C 13 1 pajF paiN
lemma pakt: Aug 7 9 10 2 35 33 4:=let a:=C 20 1 pss pXr;B 4 1 a paks
lemma paku: Aug 5 5 6 0 9 15 5:=B 5 0 pck pdg
lemma pakv: Aug 14 17 21 17 136 132 0:=let a:=B 1 0 prb pwa;let b:=Z 6 0 2 pqY pkI;let c:=Y 13 0 2 pqZ b;let d:=E 21 1 pre pakr;let e:=B 0 1 c d;let f:=B 33 3 a e;let g:=B 33 2 pakt pakt;let h:=B 62 4 f g;let i:=B 12 0 pahs pahL;let j:=B 7 1 pacg png;let k:=B 18 1 prj j;let l:=B 2 3 i k;let m:=B 29 1 l pajR;let n:=C 15 0 pakq paku;let o:=C 5 0 paeN n;let p:=B 0 0 pHg pAy;let q:=B 41 2 o p;let r:=B 70 2 m q;B 0 9 h r
lemma pakw: Aug 17 21 27 34 252 0 119:=let a:=B 1 0 pxm pQE;let b:=B 14 1 ppJ ppJ;let c:=B 22 1 pakn pakn;let d:=B 2 2 b c;let e:=B 29 4 a d;let f:=C 15 2 pGf pmC;let g:=E 3 0 pmi pmi;let h:=B 18 0 pqD g;let i:=B 3 0 f h;let j:=B 34 2 i pako;let k:=B 69 4 e j;let l:=B 0 9 pakk k;B 119 17 l pakv
lemma pakx: Aug 21 28 33 66 0 231 232:=let a:=B 119 17 pakv pakv;B 232 34 pajW a
lemma paky: Aug 5 6 8 1 7 18 10:=B 10 0 ppj pku
lemma pakz: Aug 6 8 10 3 34 20 5:=B 5 1 pWR paky
lemma pakA: Aug 7 8 11 5 28 32 4:=let a:=B 4 1 paix pfd;let b:=B 19 1 a pajM;B 4 3 pahM b
lemma pakB: Aug 7 9 11 4 36 33 4:=let a:=B 18 1 pzA paiP;B 4 2 pajt a
lemma pakC: Aug 14 17 21 34 119 96 0:=let a:=Z 8 0 0 pgu pgC;let b:=Y 11 0 2 a puW;let c:=D 8 1 pajm pajm;let d:=D 11 0 paeD paiq;let e:=E 17 1 c d;let f:=B 4 3 b e;let g:=C 29 5 pakz f;let h:=B 9 2 paiE pahH;let i:=B 0 2 pTZ pafi;let j:=B 35 4 h i;let k:=B 40 8 g j;let l:=B 23 5 pakA pakA;let m:=B 32 4 pakB pakB;let n:=B 56 8 l m;B 0 18 k n
lemma pakD: Aug 21 111 129 1161 0 0 0:=let a:=D 328 128 pajY pajY;let b:=D 257 160 pakg pakg;let c:=D 0 320 a b;let d:=B 220 34 pajV pakw;let e:=D 165 66 d pakx;let f:=D 324 132 pajY e;let g:=B 102 17 pakC pakv;let h:=B 180 51 pakf g;let i:=D 132 66 h pakx;let j:=D 252 165 pakg i;let k:=D 0 325 f j;D 0 585 c k
lemma pakE: Aug 5 6 10 0 30 25 0:=B 0 0 psj pJg
lemma pakF: Aug 6 6 10 0 30 30 0:=B 0 0 pmH pmH
lemma pakG: Aug 6 10 11 0 55 0 30:=C 30 0 pakE pakF
lemma pakH: Aug 5 6 6 0 18 0 15:=let a:=D 10 0 pkX pkX;let b:=D 5 0 pkW pkW;E 0 0 a b
lemma pakI: Aug 6 6 6 0 0 18 18:=X 0 0 0 pyh pyh
lemma pakJ: Aug 6 11 11 0 66 0 30:=let a:=D 12 0 psj pJh;let b:=A 18 0 pakH pakI;E 0 0 a b
lemma pakK: Aug 11 12 21 0 120 121 0:=let a:=B 55 0 pakG pakG;let b:=B 66 0 pakJ pakJ;B 0 0 a b
lemma pakL: Aug 6 6 10 0 27 33 0:=B 0 0 pmH pJh
lemma pakM: Aug 6 10 12 0 54 0 33:=D 33 0 pakL pakL
lemma pakN: Aug 6 6 11 0 33 33 0:=B 0 0 pmH pakI
lemma pakO: Aug 6 11 12 0 66 0 33:=D 33 0 pakN pakN
lemma pakP: Aug 12 12 21 0 120 132 0:=let a:=E 54 0 pakM pakM;let b:=E 66 0 pakO pakO;B 0 0 a b
lemma pakQ: Aug 12 21 23 0 253 0 120:=B 120 0 pakK pakP
lemma pakR: Aug 3 4 6 0 10 3 5:=A 5 0 pdZ pgJ
lemma pakS: Aug 4 6 6 1 4 9 10:=E 9 0 ppP pakR
lemma pakT: Aug 2 6 9 1 0 8 5:=D 5 1 pkL pnU
lemma pakU: Aug 3 4 9 0 18 0 6:=Z 6 0 0 pnv pmx
lemma pakV: Aug 3 9 9 0 36 0 15:=let a:=G 9 0 pfR pajf;Y 0 0 0 pakU a
lemma pakW: Aug 6 9 11 1 44 34 0:=let a:=X 36 0 0 pQu pakV;C 0 0 pakT a
lemma pakX: Aug 6 6 6 0 2 14 20:=X 2 0 0 pzc pmr
lemma pakY: Aug 6 6 11 2 26 33 0:=B 0 0 pJq pakX
lemma pakZ: Aug 3 6 6 0 8 6 8:=Y 6 0 0 pagJ pagJ
lemma pala: Aug 6 6 11 2 22 26 6:=let a:=E 10 1 ptP ptP;let b:=X 8 0 0 pakZ pakZ;B 6 0 a b
lemma palb: Aug 12 12 21 12 101 108 0:=let a:=C 0 1 pql pzz;let b:=B 0 1 pxm ppe;let c:=C 28 2 a b;let d:=Y 2 0 0 pUT pmp;let e:=E 15 0 d paet;let f:=L 4 0 pakS e;let g:=C 23 1 pZE f;let h:=E 48 3 c g;let i:=D 0 0 pxj poa;let j:=C 33 1 i pakW;let k:=C 24 2 pakY pala;let l:=E 53 4 j k;B 0 6 h l
lemma palc: Aug 12 21 23 12 222 0 108:=C 108 12 pakK palb
lemma pald: Aug 21 23 24 24 0 216 210:=B 210 12 palc palc
lemma pale: Aug 21 24 46 24 0 463 216:=let a:=B 253 0 pakQ pakQ;D 216 24 a pald
lemma palf: Aug 21 46 48 48 0 432 439:=D 439 24 pale pale
lemma palg: Aug 3 5 6 0 18 0 6:=B 6 0 plw plw
lemma palh: Aug 6 7 10 0 35 30 0:=let a:=B 12 0 pqe prv;B 0 0 a pJi
lemma pali: Aug 5 6 7 0 21 0 15:=B 15 0 pkY pakq
lemma palj: Aug 6 6 7 0 0 21 18:=B 18 0 pws pahD
lemma palk: Aug 7 11 11 0 66 0 35:=let a:=D 14 0 pzL pJi;let b:=C 21 0 pali palj;E 0 0 a b
lemma pall: Aug 11 13 21 0 130 121 0:=let a:=B 0 0 pzL pOm;let b:=B 35 0 a palh;let c:=B 55 0 pakG b;let d:=B 66 0 pakJ palk;B 0 0 c d
lemma palm: Aug 2 4 6 0 8 2 4:=D 4 0 pD pD
lemma paln: Aug 4 6 6 0 3 8 14:=F 8 0 palm ppo
lemma palo: Aug 4 4 4 2 0 4 7:=E 4 2 pcD pEu
lemma palp: Aug 4 6 6 3 0 6 11:=let a:=A 6 2 poV palo;F 6 3 pIS a
lemma palq: Aug 5 6 7 1 2 12 16:=B 16 0 pxj pGf
lemma palr: Aug 4 6 6 1 16 1 10:=E 1 0 paew pmq
lemma pals: Aug 4 6 8 0 2 16 11:=D 11 0 pot pot
lemma palt: Aug 6 6 7 1 3 14 19:=let a:=D 3 0 pfO pfQ;let b:=E 1 0 a pmq;B 19 1 pagV b
lemma palu: Aug 6 7 11 2 31 30 2:=B 2 1 pqh palt
lemma palv: Aug 6 6 7 2 3 17 14:=let a:=E 2 1 pXk pXk;B 14 2 pkS a
lemma palw: Aug 11 12 13 7 6 57 56:=let a:=D 1 1 pqG palr;let b:=E 2 0 pIZ pals;let c:=C 2 0 pals b;let d:=C 30 0 a c;let e:=B 1 2 pqd palv;let f:=B 27 4 palu e;B 56 6 d f
lemma palx: Aug 12 13 21 13 117 100 0:=let a:=W 0 3 pxN palp;let b:=B 0 3 paln a;let c:=D 30 0 b pakL;let d:=B 1 1 pTY palq;let e:=B 8 1 pagZ puj;let f:=B 13 0 pyO pajZ;let g:=B 6 0 e f;let h:=B 30 1 d g;let i:=B 44 3 c h;B 0 7 i palw
lemma paly: Aug 21 23 25 25 0 225 209:=let a:=B 117 13 pall palx;B 209 13 palc a
lemma palz: Aug 6 6 11 0 30 36 0:=B 0 0 pmH pIA
lemma palA: Aug 6 7 11 0 35 36 0:=B 0 0 pJi palj
lemma palB: Aug 11 12 13 0 0 65 72:=let a:=B 30 0 palz palz;let b:=B 35 0 palA palA;B 72 0 a b
lemma palC: Aug 12 13 21 0 130 132 0:=let a:=D 30 0 pakF pakF;let b:=B 35 0 palh palh;let c:=B 60 0 a b;B 0 0 c palB
lemma palD: Aug 21 46 49 49 0 441 438:=let a:=B 130 0 pall palC;let b:=B 253 0 pakQ a;let c:=D 225 0 paly b;D 438 25 pale c
lemma palE: Aug 21 24 47 48 0 431 192:=let a:=D 132 0 pakP pakP;let b:=B 89 12 palb palb;let c:=E 216 24 a b;D 192 24 pald c
lemma palF: Aug 21 97 185 485 0 1455 485:=let a:=D 384 48 palf palf;let b:=D 392 49 palD palD;let c:=D 780 98 a b;let d:=D 383 48 palE palE;let e:=D 336 96 palf d;let f:=C 108 12 pakP palb;let g:=B 117 0 palx palC;let h:=B 220 13 f g;let i:=D 200 25 paly h;let j:=D 381 50 palE i;let k:=D 343 98 palD j;let l:=D 675 147 e k;D 485 291 c l
lemma palG: Aug 21 185 194 970 0 970 970:=D 970 485 palF palF
lemma palH: Aug 21 194 370 1940 0 1940 0:=D 0 970 palG palG
lemma palI: Aug 21 370 388 3880 0 0 0:=D 0 1940 palH palH
lemma palJ: Aug 2 5 6 0 10 8 0:=D 0 0 pch pch
lemma palK: Aug 5 5 6 0 8 10 10:=B 10 0 ptx ptx
lemma palL: Aug 5 10 11 6 23 17 11:=let a:=X 9 0 1 palJ pXw;let b:=C 9 0 a palK;D 11 1 pagv b
lemma palM: Aug 6 6 10 4 8 12 16:=B 16 2 pagS pagS
lemma palN: Aug 6 10 11 8 21 29 4:=let a:=D 13 2 pmC pagH;B 4 4 a palM
lemma palO: Aug 4 6 6 0 15 4 10:=E 4 0 pahO padZ
lemma palP: Aug 3 3 6 3 1 3 2:=Z 2 0 3 pbq pes
lemma palQ: Aug 3 6 6 3 7 3 5:=let a:=Z 3 0 0 pci pci;Y 3 3 0 palP a
lemma palR: Aug 11 11 20 29 29 31 30:=let a:=Z 5 5 0 (U pdS) (V poj);let b:=B 4 2 pdR pdR;let c:=D 7 3 b pqH;let d:=D 7 7 a c;let e:=C 8 4 pafO palM;let f:=E 5 8 d e;let g:=Z 15 0 0 phK pov;let h:=D 9 4 g pafO;let i:=D 12 2 pxH pJx;let j:=W 7 0 palQ pagK;let k:=A 12 3 palO j;let l:=C 17 3 i k;let m:=E 14 5 h l;L 30 9 f m
lemma palS: Aug 5 5 6 2 6 15 3:=B 3 2 psW pWE
lemma palT: Aug 2 5 6 0 5 10 0:=D 0 0 pch ptV
lemma palU: Aug 5 5 6 1 4 16 6:=X 4 0 1 palT pWb
lemma palV: Aug 6 6 10 4 9 11 16:=B 16 2 pagx pagS
lemma palW: Aug 11 20 22 58 59 62 0:=let a:=B 4 0 pet paeG;let b:=D 10 2 a pagi;let c:=E 5 1 pabp pagk;let d:=D 3 0 paaJ pWx;let e:=E 5 1 d puo;let f:=L 12 2 c e;let g:=C 8 5 b f;let h:=E 12 10 pafU g;let i:=D 14 1 palS palU;let j:=B 6 4 i palV;let k:=E 14 7 pagw j;let l:=L 32 13 h k;C 0 29 palR l
lemma palX: Aug 5 6 11 5 14 12 8:=G 8 3 paba pahy
lemma palY: Aug 3 5 5 2 11 2 2:=E 2 2 pcH pcc
lemma palZ: Aug 11 21 22 61 62 59 0:=let a:=E 14 8 pagr pagn;let b:=Z 8 0 3 pph pWf;let c:=E 4 1 pVS pVS;let d:=G 15 2 paeQ c;let e:=F 7 3 b d;let f:=A 5 0 ptg pbq;let g:=D 4 0 pdQ f;let h:=E 4 1 g pfU;let i:=A 14 3 h padl;let j:=F 9 5 palX i;let k:=X 15 6 10 e j;let l:=A 30 16 a k;let m:=D 12 2 pagY ppr;let n:=B 5 4 m palV;let o:=E 15 8 palL n;let p:=B 9 2 palY pbs;let q:=Z 9 0 4 pdh p;let r:=O 3 2 pck pWo;let s:=E 9 1 pMI pafy;let t:=G 9 2 r s;let u:=Y 8 4 4 q t;let v:=X 16 8 8 u pagN;let w:=A 29 16 o v;T 0 30 l w
lemma pama: Aug 6 10 11 8 22 25 8:=C 8 4 pafR pagm
lemma pamb: Aug 11 11 11 16 16 16 44:=let a:=B 9 2 palY palY;let b:=Z 9 0 4 pdh a;let c:=G 10 2 pagc pZB;let d:=Y 7 4 4 b c;X 16 8 8 d pagN
lemma pamc: Aug 22 22 41 240 0 0 0:=let a:=E 15 8 palL palN;let b:=D 6 4 pagh pagA;let c:=A 4 1 ptg pabg;let d:=D 3 1 c pdQ;let e:=E 5 1 d pagk;let f:=L 13 2 e pagf;let g:=C 8 5 pagd f;let h:=E 14 9 b g;let i:=B 30 16 a h;let j:=L 31 14 pago paga;let k:=D 0 29 i j;let l:=E 0 58 k palW;let m:=D 7 4 paaS pafR;let n:=E 15 8 m pama;let o:=A 29 16 n pamb;let p:=A 29 16 pago pamb;let q:=D 0 31 o p;let r:=E 0 62 palZ q;B 0 123 l r
lemma pamd: Aug 3 3 6 1 4 5 3:=Z 3 1 0 pcK pdP
lemma pame: Aug 11 11 11 16 16 17 44:=let a:=E 2 0 paeF pno;let b:=L 9 0 pcd a;let c:=Z 9 0 3 pcl (U b);let d:=G 11 2 pagz paha;let e:=Y 8 3 4 c d;let f:=G 11 2 pagi paha;let g:=Y 4 1 1 pamd pamd;let h:=Z 4 1 0 pabg pbq;let i:=F 3 0 h pji;let j:=X 7 2 1 g i;let k:=A 13 3 pagl j;let l:=F 9 5 f k;X 16 7 9 e l
lemma pamf: Aug 11 11 21 30 30 33 30:=A 30 16 paga pame
lemma pamg: Aug 3 3 6 0 5 5 4:=Z 4 0 0 (U pdP) pdP
lemma pamh: Aug 3 6 6 1 8 4 8:=let a:=Z 4 1 0 (U paaI) pbq;Y 4 1 0 a pamg
lemma pami: Aug 11 12 21 33 33 30 33:=let a:=B 14 8 pama pama;let b:=B 4 1 paaP paaP;let c:=G 10 2 b pZB;let d:=F 4 2 pahN ptr;let e:=X 6 0 3 pZs d;let f:=H 13 3 pagf e;let g:=F 9 5 c f;let h:=B 4 1 pWq pWq;let i:=G 12 2 h pahh;let j:=X 7 1 1 pamh pamh;let k:=A 14 2 pagf j;let l:=E 8 4 i k;let m:=B 16 8 g l;C 33 17 a m
lemma pamj: Aug 5 6 6 2 12 7 8:=E 7 1 padJ padJ
lemma pamk: Aug 6 10 11 7 22 21 13:=let a:=D 11 1 pJx pahg;let b:=B 10 2 pamj pamj;C 13 4 a b
lemma paml: Aug 6 11 11 8 26 8 25:=let a:=G 13 2 palS pagI;let b:=A 12 3 pahj pagL;E 8 4 a b
lemma pamm: Aug 12 21 22 66 60 65 0:=let a:=B 14 7 palN pamk;let b:=D 5 1 pcL pcL;let c:=E 5 1 b pWL;let d:=G 10 3 pafQ c;let e:=E 2 0 pcI paH;let f:=A 4 0 e pdP;let g:=D 4 0 pdQ f;let h:=E 6 1 g pagk;let i:=A 12 3 h pafX;let j:=E 8 5 d i;let k:=B 16 10 paml j;let l:=C 32 18 a k;B 0 33 pami l
lemma pamn: Aug 6 10 11 8 24 24 7:=B 7 4 pagj pafY
lemma pamo: Aug 5 6 6 2 18 3 7:=let a:=D 5 0 pcj pkW;let b:=Z 0 0 2 pde pbo;let c:=F 9 0 b pqB;E 3 2 a c
lemma pamp: Aug 5 6 6 1 9 5 15:=E 5 0 pVS pahi
lemma pamq: Aug 3 6 6 0 6 4 11:=Y 4 0 0 pio pji
lemma pamr: Aug 11 12 21 29 36 30 38:=let a:=C 3 3 pdI pdD;let b:=X 2 0 3 palT a;let c:=E 0 0 ptV pkW;let d:=B 5 0 pck c;let e:=D 16 0 b d;let f:=B 16 2 pamo pamo;let g:=B 3 4 e f;let h:=B 15 7 g pamk;let i:=G 7 3 paaZ pahy;let j:=A 9 3 pabq pahl;let k:=F 10 7 i j;let l:=G 15 1 pqm pamp;let m:=E 5 0 pfU pLu;let n:=X 6 0 0 pamq pamq;let o:=A 21 0 m n;let p:=E 10 1 l o;let q:=B 15 2 k p;C 38 15 h q
lemma pams: Aug 22 23 42 251 0 0 0:=let a:=B 0 30 pamf pamf;let b:=B 0 66 a pamm;let c:=A 30 16 paga pamb;let d:=B 0 30 pamf c;let e:=B 16 8 pamn pamn;let f:=Z 3 1 1 paaI paaI;let g:=Y 3 2 1 f pamd;let h:=X 5 1 3 pamh g;let i:=A 11 4 pags h;let j:=F 7 7 palX i;let k:=B 14 12 paml j;let l:=C 28 20 e k;let m:=B 0 29 l pamr;let n:=B 0 65 d m;B 0 125 b n
lemma pamt: Aug 6 6 7 5 6 9 11:=let a:=E 2 0 pafV pacq;L 11 2 a pabN
lemma pamu: Aug 4 6 6 1 19 3 6:=E 3 0 pacC pahO
lemma pamv: Aug 3 5 6 2 13 3 2:=B 2 2 pqq pcc
lemma pamw: Aug 4 6 6 3 12 4 5:=E 4 2 pMj pZt
lemma pamx: Aug 11 12 14 26 19 20 35:=let a:=C 5 5 pXo pamt;let b:=B 19 1 pagU pamu;let c:=B 5 1 pabK b;let d:=B 13 2 a c;let e:=B 11 2 pamv pgq;let f:=D 5 0 pak pak;let g:=E 5 0 pabL f;let h:=L 10 1 pagP g;let i:=B 5 4 e h;let j:=E 3 1 pajb pdO;let k:=Z 3 1 0 j pdP;let l:=E 3 0 k padA;let m:=B 11 3 l pamw;let n:=B 4 4 padM m;let o:=B 7 7 i n;B 35 15 d o
lemma pamy: Aug 3 6 6 0 18 3 6:=E 3 0 pagT pagT
lemma pamz: Aug 4 6 6 3 15 2 5:=let a:=B 2 2 pdy ptn;E 2 2 pJL a
lemma pamA: Aug 6 6 7 3 8 8 15:=O 15 3 pamy pamz
lemma pamB: Aug 6 7 11 5 15 28 6:=let a:=B 13 1 pkV pfB;C 6 3 a pamA
lemma pamC: Aug 3 6 6 0 16 4 6:=E 4 0 padA padA
lemma pamD: Aug 7 11 12 9 57 14 10:=let a:=C 2 1 paJ pabx;let b:=B 3 0 a pen;let c:=B 14 1 pabP b;let d:=C 6 3 c pamA;let e:=O 14 2 pamC pabM;let f:=C 8 2 pabR e;B 10 4 d f
lemma pamE: Aug 4 6 6 3 15 3 4:=E 3 1 pabT pabL
lemma pamF: Aug 6 6 7 3 7 9 15:=O 15 3 pamy pamE
lemma pamG: Aug 6 7 11 5 18 27 5:=B 5 3 paco pamF
lemma pamH: Aug 7 11 12 10 54 10 13:=B 13 5 pamG pamG
lemma pamI: Aug 5 6 7 1 13 4 15:=B 15 1 pnp pabQ
lemma pamJ: Aug 3 6 6 0 16 3 7:=F 3 0 pqA pakR
lemma pamK: Aug 4 6 6 2 14 5 5:=E 5 1 pMj peM
lemma pamL: Aug 4 6 6 1 19 4 5:=E 4 1 padN padh
lemma pamM: Aug 1 6 6 0 24 0 2:=matrix_leaf (by decide)
lemma pamN: Aug 3 6 6 0 24 1 5:=X 24 0 0 pamM pOs
lemma pamO: Aug 2 3 3 0 9 0 0:=E 0 0 pdd peX
lemma pamP: Aug 11 12 14 20 20 19 50:=let a:=B 14 2 pamJ pamK;let b:=C 11 2 pamI a;let c:=O 19 1 pagU pamL;let d:=C 8 1 paik c;let e:=B 10 2 b d;let f:=B 3 1 pRy pbC;let g:=B 10 3 pamv f;let h:=B 1 5 g pamt;let i:=B 9 0 pamO pamO;let j:=T 0 0 i pfQ;let k:=C 2 1 pge paO;let l:=E 1 3 j k;let m:=B 21 3 pamN l;let n:=B 0 3 pqd m;let o:=B 9 5 h n;B 50 15 e o
lemma pamQ: Aug 6 7 11 5 12 29 7:=C 7 3 pabR pamF
lemma pamR: Aug 7 11 12 10 58 14 7:=B 7 5 pamQ pamQ
lemma pamS: Aug 11 12 14 19 19 24 49:=let a:=Y 3 3 0 palP (U pFP);let b:=B 10 1 a paea;let c:=B 3 4 pacn b;let d:=B 17 1 palg pacv;let e:=B 2 1 d palt;let f:=B 17 2 c e;B 49 9 pamR f
lemma pamT: Aug 6 6 8 4 6 10 15:=B 15 2 padi padi
lemma pamU: Aug 11 12 15 21 21 24 47:=let a:=B 18 1 pamu pamu;let b:=B 4 2 pJr a;let c:=B 3 4 pabV pamT;let d:=B 17 7 b c;B 47 11 pamR d
lemma pamV: Aug 11 12 13 26 17 18 33:=let a:=Z 1 1 0 pdO paj;let b:=Y 2 1 1 pHB a;let c:=G 3 0 pI pJ;let d:=F 6 1 c pts;let e:=W 8 1 b d;let f:=C 6 3 pagE e;let g:=Y 4 0 0 pji pji;let h:=X 5 3 0 padk g;let i:=B 3 3 paha h;let j:=B 9 5 f i;let k:=B 2 2 pRy pgs;let l:=B 8 4 pXb k;let m:=Y 3 3 0 palP (U padt);let n:=L 6 3 m paho;let o:=C 4 6 l n;let p:=B 14 2 pamJ pabN;let q:=B 4 2 pacw p;let r:=B 9 4 o q;B 33 15 j r
lemma pamW: Aug 6 6 11 4 12 29 6:=C 6 3 pamp pafX
lemma pamX: Aug 4 4 6 1 7 8 4:=C 4 0 pV pH
lemma pamY: Aug 6 6 8 4 9 11 12:=B 12 2 pamK pabM
lemma pamZ: Aug 10 12 16 27 26 20 28:=let a:=B 4 1 pbc paS;let b:=D 8 1 a pfd;let c:=E 4 1 paix pabL;let d:=B 15 2 c padi;let e:=B 4 4 b d;let f:=D 6 1 pZt pamX;let g:=C 8 4 f pamY;let h:=B 10 7 e g;let i:=B 1 1 pgw pgw;let j:=B 10 2 pgP i;let k:=B 10 1 paby pahW;let l:=B 7 3 j k;let m:=D 10 1 png pkd;let n:=B 7 4 m pamY;let o:=B 10 6 l n;B 28 13 h o
lemma pana: Aug 4 6 6 1 16 5 6:=let a:=T 3 0 pdr pak;E 5 0 pabL a
lemma panb: Aug 6 8 12 8 16 27 6:=let a:=B 12 2 pamK pamK;D 6 4 pamT a
lemma panc: Aug 12 16 22 53 44 72 0:=let a:=B 18 1 pamL pamu;let b:=L 15 1 pana pana;let c:=D 9 2 a b;let d:=E 3 0 pkK ppT;let e:=B 15 0 pamE d;let f:=C 6 0 pG pef;let g:=E 5 0 padN f;let h:=L 12 0 pamw g;let i:=D 10 3 e h;let j:=E 12 6 c i;let k:=E 8 8 panb panb;let l:=O 44 16 j k;C 0 26 pamZ l
lemma pand: Aug 22 24 43 261 0 0 0:=let a:=B 10 5 pamB pamB;let b:=B 47 9 a pamD;let c:=B 0 19 pamx b;let d:=B 44 10 pamH pamH;let e:=B 0 20 d pamP;let f:=B 0 40 c e;let g:=B 0 19 pamS pamS;let h:=B 0 21 pamU pamU;let i:=D 56 42 g h;let j:=B 8 4 pamW pamW;let k:=B 49 9 j pamD;let l:=B 0 17 pamV k;let m:=D 29 53 l panc;let n:=E 0 96 i m;A 0 176 f n
lemma pane: Aug 5 5 6 0 7 17 5:=B 5 0 pdg psW
lemma panf: Aug 11 12 22 33 33 35 32:=let a:=G 8 3 pgT paif;let b:=C 1 0 pdb pdf;let c:=E 4 2 b puc;let d:=Y 5 0 0 pamg pamg;let e:=W 7 0 palQ d;let f:=S 6 3 c e;let g:=F 8 8 a f;let h:=E 9 1 padG prB;let i:=G 16 1 pane h;let j:=E 8 2 i pagW;let k:=B 17 3 g j;let l:=G 12 2 pagY pahh;let m:=E 9 4 l pagM;let n:=B 18 8 m paml;D 32 16 k n
lemma pang: Aug 7 11 11 8 32 5 32:=let a:=D 15 2 pafA pXx;let b:=F 5 1 pahN pts;let c:=B 8 2 pFQ b;let d:=C 17 2 paiV c;E 5 4 a d
lemma panh: Aug 5 6 6 3 9 1 14:=let a:=D 6 3 plz psK;E 1 0 a paeO
lemma pani: Aug 2 4 6 1 7 3 2:=G 2 1 pI pV
lemma panj: Aug 11 13 22 35 35 33 36:=let a:=E 6 0 pUW pagZ;let b:=G 12 3 pagH a;let c:=E 5 1 puo puo;let d:=C 9 3 c paio;let e:=E 5 5 b d;let f:=B 22 8 e pang;let g:=G 14 3 pane panh;let h:=D 6 0 pqq pqq;let i:=E 7 0 pafD h;let j:=H 12 3 i pagL;let k:=F 12 4 g j;let l:=D 9 3 padc pXg;let m:=B 2 1 pagO pfM;let n:=F 5 2 pani ptZ;let o:=B 3 3 pamq n;let p:=C 19 3 m o;let q:=E 13 5 l p;let r:=B 11 10 k q;D 36 17 f r
lemma pank: Aug 22 22 25 136 0 136 0:=let a:=E 0 33 panf panf;let b:=E 0 35 panj panj;B 0 70 a b
lemma panl: Aug 22 25 44 272 0 0 0:=D 0 136 pank pank
lemma panm: Aug 4 6 6 1 16 3 8:=E 3 0 pXk pahO
lemma pann: Aug 4 6 6 1 19 0 9:=E 0 0 ppw pql
lemma pano: Aug 2 5 7 0 11 4 4:=D 4 0 pcH pnS
lemma panp: Aug 9 11 13 9 62 9 27:=let a:=D 3 0 pbr pkW;let b:=E 1 2 pmi a;let c:=B 17 2 pann b;let d:=B 0 3 paeR c;let e:=C 1 1 pin pfh;let f:=X 10 0 1 pano e;let g:=C 14 1 ppJ f;let h:=B 7 1 padJ pado;let i:=B 14 2 pajS h;let j:=B 9 3 g i;B 27 5 d j
lemma panq: Aug 11 13 17 17 17 51 54:=let a:=B 15 1 panm panm;let b:=B 4 2 pJr a;let c:=B 18 1 pack pack;let d:=B 17 1 pajw pajw;let e:=B 4 2 c d;let f:=B 24 4 b e;B 54 9 f panp
lemma panr: Aug 13 17 22 34 102 108 0:=B 0 17 panq panq
lemma pans: Aug 11 13 18 18 18 54 53:=B 53 9 panp panp
lemma pant: Aug 13 18 22 36 108 106 0:=B 0 18 pans pans
lemma panu: Aug 18 22 26 72 212 0 72:=B 72 36 pant pant
lemma panv: Aug 22 26 35 140 0 140 144:=let a:=B 68 34 panr panr;B 144 72 a panu
lemma panw: Aug 22 26 36 144 0 144 140:=B 140 72 panu panu
lemma panx: Aug 22 52 71 568 0 0 0:=let a:=D 0 140 panv panv;let b:=D 0 144 panw panw;D 0 288 a b
lemma pany: M 1 5 6 0 12 0 0 1 0 0 0:=P (by decide)
lemma panz: M 2 2 1 0 0 0 2 1 1 0 0:=R (by decide)
lemma panA: M 2 1 2 0 1 0 0 1 1 1 1:=Q (by decide)
lemma panB: M 2 1 2 0 1 0 0 1 3 1 1:=Q (by decide)
lemma panC: M 2 1 2 0 0 0 1 1 0 5 0:=Q (by decide)
lemma panD: M 1 2 2 0 0 0 0 1 0 6 0:=P (by decide)
lemma panE: M 1 3 6 0 12 0 0 1 0 8 0:=P (by decide)
lemma panF: M 5 11 6 0 30 2 20 1 0 0 0:=let a:=J 0 0 0 (N 1 1 0 1 (U pj)) panA;let b:=K 2 0 0 panz a;let c:=J 0 0 0 (N 1 3 0 1 (U pj)) panB;let d:=K 2 0 0 pwV c;let e:=I 1 0 0 b d;let f:=K 4 0 0 e (N 1 1 0 3 (U (V pd)));let g:=J 2 0 0 f (N 1 1 2 0 (U pmq));let h:=I 12 0 0 pany g;let i:=I 0 0 0 panD (N 1 1 6 0 pj);let j:=J 0 0 0 panC i;let k:=K 3 0 0 j (N 1 0 5 2 pav);let l:=I 6 0 0 k (N 1 2 5 0 (U pkB));let m:=I 12 0 0 panE (N 1 1 8 0 pGj);let n:=D 2 0 pcb pcb;let o:=I 12 0 0 m (N 1 2 8 0 (U n));let p:=J 2 0 0 l o;J 2 0 0 h p
lemma panG: M 2 2 1 0 0 0 2 1 5 0 0:=R (by decide)
lemma panH: M 2 2 1 0 0 0 2 1 5 0 1:=R (by decide)
lemma panI: M 2 2 2 0 0 0 2 1 5 0 0:=K 2 0 0 panG panH
lemma panJ: M 2 2 1 0 0 0 2 1 7 0 0:=R (by decide)
lemma panK: M 2 2 1 0 0 0 2 1 7 0 1:=R (by decide)
lemma panL: M 2 2 2 0 0 0 2 1 7 0 0:=K 2 0 0 panJ panK
lemma panM: Aug 1 6 6 0 6 0 5:=matrix_leaf (by decide)
lemma panN: Aug 1 5 6 0 12 0 3:=matrix_leaf (by decide)
lemma panO: Aug 5 6 6 3 3 9 11:=F 9 3 panN pVW
lemma panP: Aug 6 6 6 3 3 11 14:=X 3 0 3 panM (V panO)
lemma panQ: M 2 2 1 0 0 0 2 1 0 0 6:=R (by decide)
lemma panR: M 1 2 2 0 0 0 0 1 0 0 7:=P (by decide)
lemma panS: M 2 2 1 0 0 0 2 1 0 0 9:=R (by decide)
lemma panT: M 1 2 2 0 0 0 0 1 0 0 10:=P (by decide)
lemma panU: M 2 2 2 0 0 0 2 1 0 0 10:=I 0 0 0 panT (N 1 1 0 10 pj)
lemma panV: Aug 5 6 6 2 18 2 8:=E 2 1 pBA pfM
lemma panW: Aug 6 6 10 3 21 24 3:=let a:=O 3 3 panM panP;let b:=H 3 3 panM a;let c:=H 3 3 panM b;H 3 3 panM c
lemma panX: M 11 11 12 9 53 9 35 1 0 0 0:=let a:=J 0 0 0 panI (N 1 5 2 0 (V pB));let b:=K 5 0 0 a (N 1 5 0 2 (V plu));let c:=I 0 0 0 panL peS;let d:=J 2 0 0 c (N 1 7 2 0 (U (V (U paJ))));let e:=K 5 0 0 d (N 1 7 0 2 (V (U phx)));let f:=I 13 0 0 b e;let g:=J 3 0 3 f (N 1 5 5 0 (U (V panP)));let h:=I 27 0 3 panF g;let i:=I 0 0 0 panR (N 1 1 0 7 pj);let j:=K 2 0 0 panQ i;let k:=J 0 0 0 j (N 1 0 2 6 pde);let l:=K 2 0 0 panS panU;let m:=J 0 0 0 l (N 1 0 2 9 pde);let n:=K 4 0 0 k m;let o:=I 11 0 1 n (N 1 2 0 6 ptP);let p:=J 1 1 2 o (N 1 0 5 6 panV);let q:=A 3 3 panM panW;let r:=I 26 3 3 p (N 1 5 0 6 (V (U q)));K 35 3 6 h r
lemma panY: M 1 2 2 0 0 0 0 1 0 11 0:=P (by decide)
lemma panZ: M 2 1 2 0 0 2 0 1 0 13 0:=Q (by decide)
lemma paoa: M 1 2 2 0 0 0 0 1 0 14 0:=P (by decide)
lemma paob: M 1 3 5 0 6 1 0 1 0 16 0:=P (by decide)
lemma paoc: M 2 1 2 0 0 2 0 1 0 19 0:=Q (by decide)
lemma paod: M 1 2 2 0 0 0 0 1 0 20 0:=P (by decide)
lemma paoe: M 5 11 5 0 30 3 14 1 0 11 0:=let a:=I 0 0 0 panY (N 1 1 11 0 (V pj));let b:=K 0 0 0 a (N 1 0 11 2 (U peX));let c:=I 0 0 0 paoa (N 1 1 14 0 (V pj));let d:=J 2 0 0 panZ c;let e:=K 0 0 0 d (N 1 0 13 2 pamO);let f:=J 2 0 0 b e;let g:=I 15 0 0 f (N 1 2 11 0 pll);let h:=I 6 0 0 paob (N 1 1 16 0 (U phe));let i:=I 0 0 0 paod (N 1 1 20 0 (V pj));let j:=J 2 0 0 paoc i;let k:=K 0 0 0 j (N 1 0 19 2 pamO);let l:=I 9 0 0 k (N 1 2 19 0 (U plz));let m:=J 3 0 0 h l;J 3 0 0 g m
lemma paof: M 2 1 2 0 0 2 0 1 15 0 0:=Q (by decide)
lemma paog: M 2 1 2 0 0 2 0 1 15 1 0:=Q (by decide)
lemma paoh: M 6 11 12 5 60 3 21 1 11 0 0:=let a:=J 0 0 0 peV (N 1 11 2 0 (V pB));let b:=K 5 0 0 a (N 1 11 0 2 (V plu));let c:=J 2 0 0 paof paog;let d:=I 0 0 0 pyn c;let e:=J 2 0 0 d (N 1 13 2 0 (U (V (U paJ))));let f:=K 5 0 0 e (N 1 13 0 2 (V (U phx)));let g:=I 13 0 0 b f;let h:=E 8 2 pyC pqO;let i:=X 3 0 3 panM (V h);let j:=J 3 0 3 g (N 1 11 5 0 (U i));let k:=B 2 0 pzc pakX;let l:=A 0 0 pAi k;K 21 3 2 j (N 1 11 0 6 (V (U l)))
lemma paoi: M 3 2 1 0 0 0 3 1 17 0 0:=R (by decide)
lemma paoj: M 3 1 2 0 1 0 0 1 17 1 1:=Q (by decide)
lemma paok: M 3 1 2 0 1 0 0 1 20 1 1:=Q (by decide)
lemma paol: Aug 6 6 6 0 2 12 22:=X 2 0 0 pzc pzc
lemma paom: Aug 2 2 10 0 5 10 1:=let a:=G 1 0 pb pxx;G 1 0 pb a
lemma paon: Aug 2 10 10 4 50 0 2:=let a:=A 2 4 pyP pZp;F 0 4 pGZ a
lemma paoo: Aug 1 3 10 0 10 0 2:=matrix_leaf (by decide)
lemma paop: Aug 2 8 10 1 33 2 6:=A 6 1 pyw pQT
lemma paoq: Aug 11 12 12 9 9 41 58:=let a:=G 5 2 pya pQP;let b:=F 3 2 paom a;let c:=A 6 2 pFl b;let d:=C 2 2 pCW c;let e:=C 0 4 pGZ paon;let f:=A 16 0 pjx pRc;let g:=F 9 1 paoo f;let h:=B 36 0 pma pmd;let i:=A 36 0 pma h;let j:=F 33 0 paop i;let k:=B 2 1 g j;let l:=C 56 2 e k;E 41 6 d l
lemma paor: M 12 22 12 18 114 0 82 1 11 0 0:=let a:=J 0 0 0 (N 1 17 0 1 (U (V pdd))) paoj;let b:=K 3 0 0 paoi a;let c:=J 0 0 0 b (N 1 17 2 0 (U (V pkP)));let d:=K 5 0 1 c (N 1 17 0 3 (V (U pmz)));let e:=J 0 0 0 (N 1 20 0 1 (U (V pdd))) paok;let f:=K 3 0 0 pys e;let g:=J 0 0 0 f (N 1 20 2 0 (U (V pkP)));let h:=K 5 0 1 g (N 1 20 0 3 (V (U pmz)));let i:=I 13 1 1 d h;let j:=J 0 2 0 i (N 1 17 5 0 (U (V paol)));let k:=K 20 2 2 j (N 1 17 0 6 (V (U pala)));let l:=I 56 5 4 paoh k;J 0 9 9 l (N 1 11 11 0 (U (V paoq)))
lemma paos: M 1 2 2 0 0 0 0 1 0 0 12:=P (by decide)
lemma paot: M 2 2 2 0 0 0 2 1 0 0 12:=I 0 0 0 paos (N 1 1 0 12 pj)
lemma paou: M 1 2 2 0 0 0 0 1 0 0 14:=P (by decide)
lemma paov: M 1 2 2 0 0 0 0 1 0 0 16:=P (by decide)
lemma paow: M 2 2 4 0 0 0 2 1 0 0 14:=let a:=I 0 0 0 paou (N 1 1 0 14 pj);let b:=I 0 0 0 paov (N 1 1 0 16 pj);K 2 0 0 a b
lemma paox: M 2 2 1 0 0 0 2 1 0 0 22:=R (by decide)
lemma paoy: M 1 2 2 0 0 0 0 1 0 0 23:=P (by decide)
lemma paoz: Aug 2 7 7 1 35 1 1:=let a:=F 1 1 pxO paiv;let b:=A 1 1 pxO a;F 1 1 pyS b
lemma paoA: M 11 11 7 5 31 7 40 1 0 0 18:=let a:=J 0 0 0 pzs (N 1 0 2 18 (V pB));let b:=I 2 0 1 a (N 1 2 0 18 (V (U ptD)));let c:=I 0 0 0 paoy (N 1 1 0 23 pj);let d:=K 2 0 0 paox c;let e:=K 2 0 0 pzu d;let f:=J 0 0 0 e (N 1 0 2 20 pch);let g:=I 5 0 0 f (N 1 2 0 20 pdg);let h:=K 13 1 0 b g;let i:=C 2 0 pdq ptm;let j:=B 5 1 pLu i;let k:=J 3 1 1 h (N 1 0 5 18 j);let l:=A 0 0 pNK pLM;let m:=C 2 1 pyz l;let n:=X 34 1 1 paoz m;let o:=X 33 1 2 paoz n;let p:=A 4 3 pON o;let q:=A 4 3 pON p;let r:=A 4 3 pON q;let s:=A 4 3 pON r;I 31 2 3 k (N 1 5 0 18 (V s))
lemma paoB: Aug 1 11 11 0 22 0 9:=matrix_leaf (by decide)
lemma paoC: Aug 2 7 7 0 21 2 6:=let a:=F 2 0 pyB palm;let b:=A 6 0 pyU a;F 2 0 pyS b
lemma paoD: Aug 2 9 9 0 45 2 6:=let a:=A 6 0 pyT paoC;let b:=F 2 0 pyQ a;let c:=A 6 0 pyR b;F 2 0 pKw c
lemma paoE: Aug 1 9 9 0 9 0 8:=matrix_leaf (by decide)
lemma paoF: Aug 9 10 11 9 26 2 44:=let a:=C 2 0 pKw paoD;let b:=A 0 0 pbY padt;let c:=C 0 3 pqA pUW;let d:=A 0 3 pqz c;let e:=D 6 3 b d;let f:=C 0 1 pkQ paeI;let g:=X 0 0 3 pxN palp;let h:=B 0 3 pxN g;let i:=C 22 3 f h;let j:=E 20 4 e i;let k:=X 0 0 9 paoE j;let l:=B 0 9 paoE k;C 44 9 a l
lemma paoG: M 11 22 13 27 113 0 53 1 0 0 12:=let a:=J 0 0 0 paot (N 1 0 2 12 (V pB));let b:=I 2 0 1 a (N 1 2 0 12 (V (U pbW)));let c:=J 0 0 0 paow (N 1 0 2 14 pav);let d:=I 4 0 2 c (N 1 2 0 14 (V pgs));let e:=K 6 1 2 b d;let f:=J 3 3 3 e (N 1 0 5 12 (V pafI));let g:=H 3 3 panM panW;let h:=I 18 6 3 f (N 1 5 0 12 (V g));let i:=K 31 9 5 h paoA;let j:=C 2 2 pCx pYh;let k:=E 24 9 j paoF;let l:=X 11 0 11 paoB k;let m:=C 22 11 pZc l;J 0 14 13 i (N 1 0 11 12 (U m))
lemma paoH: Aug 2 10 12 2 15 7 8:=let a:=A 8 2 pAH pZj;A 8 2 pAH a
lemma paoI: Aug 2 12 13 2 18 8 10:=let a:=Y 7 0 2 pPt paoH;A 10 2 pAC a
lemma paoJ: Aug 2 8 10 2 20 3 6:=A 6 2 pAR pSS
lemma paoK: Aug 2 5 6 0 16 2 3:=C 3 0 pfE pqf
lemma paoL: Aug 1 8 8 0 16 0 6:=matrix_leaf (by decide)
lemma paoM: Aug 2 6 6 0 27 1 2:=let a:=F 2 0 pxO pNc;C 2 0 pxO a
lemma paoN: Aug 6 6 6 0 2 7 27:=let a:=X 27 0 0 paoM pFB;B 27 0 paoM a
lemma paoO: Aug 10 10 11 4 7 65 24:=let a:=F 2 2 piF paoJ;let b:=F 2 0 pxO paoK;let c:=C 2 0 pxO b;let d:=C 3 0 pyz c;let e:=F 2 0 pyQ d;let f:=C 2 0 pyQ e;let g:=A 27 0 paoM paoN;let h:=E 3 0 pkM g;let i:=X 16 0 0 paoL h;let j:=E 16 0 paoL i;let k:=C 16 0 paoL j;let l:=C 51 0 f k;let m:=E 5 0 pFp l;B 24 1 a m
lemma paoP: Aug 11 12 12 8 36 7 70:=let a:=A 3 1 pxr paaY;let b:=F 3 1 pyb a;let c:=A 3 1 pyb b;let d:=F 3 1 pQG c;let e:=A 3 1 pQG d;let f:=F 3 1 pxZ e;let g:=A 3 1 pxZ f;let h:=F 3 1 pEF g;let i:=A 3 1 pEF h;let j:=F 3 1 pGZ i;let k:=A 3 1 pGZ j;let l:=C 64 4 k paoO;E 7 5 pFh l
lemma paoQ: M 23 22 25 83 189 0 101 1 0 0 0:=let a:=A 1 1 plA pnJ;let b:=I 29 0 1 paoe (N 1 5 11 0 (V (U a)));let c:=K 31 1 8 b (N 1 0 11 5 (U (V (U pang))));let d:=J 0 9 9 panX c;let e:=I 96 18 18 d paor;let f:=A 8 2 pAQ pST;let g:=F 3 2 pXT f;let h:=B 34 8 g paoP;let i:=B 8 10 paoI h;let j:=A 6 12 paoI i;let k:=A 4 14 paoI j;let l:=A 2 16 paoI k;let m:=A 0 18 paoI l;let n:=I 93 27 20 paoG (N 1 11 0 12 (V m));K 101 36 47 e n
lemma paoR: M 2 1 2 0 0 2 0 1 23 0 0:=Q (by decide)
lemma paoS: M 2 1 2 0 0 2 0 1 23 1 0:=Q (by decide)
lemma paoT: M 3 2 1 0 0 0 3 1 25 0 0:=R (by decide)
lemma paoU: M 3 1 2 0 1 0 0 1 25 1 1:=Q (by decide)
lemma paoV: M 2 1 2 0 0 2 0 1 28 0 0:=Q (by decide)
lemma paoW: M 2 1 2 0 0 2 0 1 28 1 0:=Q (by decide)
lemma paoX: M 3 2 1 0 0 0 3 1 30 0 0:=R (by decide)
lemma paoY: M 3 1 2 0 1 0 0 1 30 1 1:=Q (by decide)
lemma paoZ: M 10 5 6 2 13 8 12 1 23 0 0:=let a:=J 2 0 0 paoR paoS;let b:=J 2 0 0 a (N 1 23 2 0 (V (U pc)));let c:=K 1 0 0 b (N 1 23 0 2 (V pnH));let d:=J 0 0 0 (N 1 25 0 1 (U (V pdd))) paoU;let e:=K 3 0 0 paoT d;let f:=J 0 0 0 e (N 1 25 2 0 (U (V pkP)));let g:=K 5 0 1 f (N 1 25 0 3 (V (U pmz)));let h:=I 14 0 1 c g;let i:=J 2 0 0 paoV paoW;let j:=J 2 0 0 i (N 1 28 2 0 (V (U pc)));let k:=K 1 0 0 j (N 1 28 0 2 (V pnH));let l:=J 0 0 0 (N 1 30 0 1 (U (V pdd))) paoY;let m:=K 3 0 0 paoX l;let n:=J 0 0 0 m (N 1 30 2 0 (U (V pkP)));let o:=K 5 0 1 n (N 1 30 0 3 (V (U pmz)));let p:=I 14 0 1 k o;I 13 1 1 h p
lemma papa: Aug 2 6 8 0 7 7 5:=let a:=Y 5 0 0 pnX padN;G 5 0 pnX a
lemma papb: Aug 1 6 8 0 6 7 0:=matrix_leaf (by decide)
lemma papc: Aug 6 10 11 4 36 30 4:=let a:=G 5 0 pnX papa;let b:=F 0 1 pFu pRX;let c:=C 0 2 pxO b;let d:=A 0 2 pxO c;let e:=A 0 2 pxO d;let f:=A 4 2 pbf pnE;let g:=C 2 0 f pVl;let h:=X 7 0 2 pzh g;let i:=C 27 2 pNR h;let j:=F 4 2 papb i;let k:=C 4 2 papb j;let l:=C 25 2 e k;C 4 4 a l
lemma papd: Aug 1 10 11 0 40 7 0:=matrix_leaf (by decide)
lemma pape: Aug 2 6 7 0 12 3 6:=A 6 0 pyU pZs
lemma papf: Aug 2 7 7 5 14 0 0:=let a:=A 1 3 pxs pdN;let b:=A 0 4 pxs a;F 0 5 pze b
lemma papg: Aug 1 4 6 0 6 0 3:=matrix_leaf (by decide)
lemma paph: Aug 4 5 6 0 21 0 6:=B 6 0 paw pue
lemma papi: Aug 4 6 7 0 27 3 6:=A 6 0 papg pFE
lemma papj: Aug 9 10 11 7 11 42 25:=let a:=A 6 0 pxB pape;let b:=Y 4 0 0 pCv a;let c:=A 8 0 pAR b;let d:=F 4 0 pEF c;let e:=A 8 0 pEG d;let f:=A 0 5 pze papf;let g:=F 0 5 pBK f;let h:=A 6 0 pyU pape;let i:=F 3 0 pGB h;let j:=B 27 0 papi papi;let k:=E 4 0 pGS j;let l:=B 18 2 i k;let m:=E 7 2 pLF l;let n:=B 34 2 g m;C 25 7 e n
lemma papk: Aug 1 10 13 0 20 11 0:=matrix_leaf (by decide)
lemma papl: Aug 1 10 10 0 70 0 3:=matrix_leaf (by decide)
lemma papm: Aug 2 6 6 1 21 1 2:=let a:=C 1 1 pdw peg;let b:=C 2 1 pfE a;F 1 1 pxO b
lemma papn: Aug 4 4 8 0 1 7 12:=let a:=A 12 0 pgW pVo;A 12 0 pgW a
lemma papo: Aug 8 10 10 10 5 7 43:=let a:=A 3 4 pFm pUY;let b:=C 1 1 pxO papm;let c:=C 2 1 pyz b;let d:=F 1 1 pyQ c;let e:=E 1 0 papn papn;let f:=S 12 0 pgW ptm;let g:=A 12 0 pgW f;let h:=A 12 0 pgW g;let i:=A 6 2 poV puU;let j:=A 5 3 poV i;let k:=Y 1 0 4 h (U j);let l:=E 10 4 e k;let m:=A 40 4 d l;F 7 5 a m
lemma papp: Aug 10 13 15 20 45 60 0:=let a:=A 1 8 pHQ pHZ;let b:=A 0 9 pHQ a;let c:=C 0 0 pDq pDs;let d:=D 15 0 pHd c;let e:=F 0 0 pDp d;let f:=X 5 0 10 e papo;let g:=H 60 10 papl f;let h:=H 60 10 papl g;let i:=F 0 10 b h;let j:=A 60 20 pNI i;let k:=F 0 20 papk j;let l:=C 0 20 papk k;A 0 20 papk l
lemma papq: M 10 22 25 38 234 0 42 1 23 0 0:=let a:=A 12 3 pDW paeu;let b:=J 5 2 3 paoZ (N 1 23 5 0 (U (V a)));let c:=K 31 5 4 b (N 1 23 0 6 (V (U papc)));let d:=C 6 2 pFl pFf;let e:=E 9 7 d papj;let f:=A 31 9 papd e;let g:=J 0 9 9 c (N 1 23 11 0 f);let h:=A 0 20 papk papp;let i:=A 0 20 papk h;let j:=A 0 20 papk i;let k:=A 0 20 papk j;let l:=A 0 20 papk k;let m:=A 0 20 papk l;let n:=A 0 20 papk m;K 42 18 20 g (N 1 23 0 12 (V n))
lemma papr: M 1 2 3 0 4 0 0 1 33 0 0:=P (by decide)
lemma paps: M 2 2 1 0 1 0 0 1 34 0 0:=R (by decide)
lemma papt: M 1 2 2 0 3 0 0 1 34 0 1:=P (by decide)
lemma papu: M 1 2 2 0 3 0 0 1 35 0 1:=P (by decide)
lemma papv: M 2 2 1 0 1 0 0 1 36 0 0:=R (by decide)
lemma papw: M 1 2 2 0 3 0 0 1 36 0 1:=P (by decide)
lemma papx: M 1 2 2 0 3 0 0 1 37 0 1:=P (by decide)
lemma papy: M 2 2 1 0 1 0 0 1 38 0 0:=R (by decide)
lemma papz: M 1 2 2 0 3 0 0 1 38 0 1:=P (by decide)
lemma papA: M 1 2 2 0 3 0 0 1 39 0 1:=P (by decide)
lemma papB: M 7 5 6 1 15 3 10 1 33 0 0:=let a:=I 3 0 0 papt papu;let b:=K 0 0 0 paps a;let c:=I 4 0 0 papr b;let d:=J 0 0 0 c (N 1 33 2 0 (U (V pkP)));let e:=K 2 0 1 d (N 1 33 0 3 (V (U phE)));let f:=I 3 0 0 papw papx;let g:=K 0 0 0 papv f;let h:=I 3 0 0 papz papA;let i:=K 0 0 0 papy h;let j:=I 4 0 0 g i;let k:=J 0 0 0 j (N 1 36 2 0 (U (V plD)));let l:=K 8 0 0 k (N 1 36 0 3 (V (U pfR)));I 15 1 0 e l
lemma papC: Aug 6 6 7 2 2 18 14:=B 14 1 pxQ pkZ
lemma papD: Aug 4 5 5 0 20 1 3:=X 20 0 0 pLL pLN
lemma papE: M 2 2 1 0 0 0 2 1 40 0 0:=R (by decide)
lemma papF: M 2 1 2 0 1 0 0 1 40 1 1:=Q (by decide)
lemma papG: M 2 2 1 0 0 0 2 1 42 0 0:=R (by decide)
lemma papH: M 2 1 2 0 1 0 0 1 42 1 1:=Q (by decide)
lemma papI: M 2 2 1 0 0 0 2 1 44 0 0:=R (by decide)
lemma papJ: M 2 1 2 0 1 0 0 1 44 1 1:=Q (by decide)
lemma papK: M 2 2 1 0 0 0 2 1 46 0 0:=R (by decide)
lemma papL: M 2 1 2 0 1 0 0 1 46 1 1:=Q (by decide)
lemma papM: M 8 5 6 0 12 4 18 1 40 0 0:=let a:=J 0 0 0 (N 1 40 0 1 (U pj)) papF;let b:=K 2 0 0 papE a;let c:=J 0 0 0 (N 1 42 0 1 (U pj)) papH;let d:=K 2 0 0 papG c;let e:=I 1 0 0 b d;let f:=K 4 0 0 e (N 1 40 0 3 (U (V pd)));let g:=J 2 0 0 f (N 1 40 2 0 (U pmq));let h:=J 0 0 0 (N 1 44 0 1 (U pj)) papJ;let i:=K 2 0 0 papI h;let j:=J 0 0 0 (N 1 46 0 1 (U pj)) papL;let k:=K 2 0 0 papK j;let l:=I 1 0 0 i k;let m:=K 4 0 0 l (N 1 44 0 3 (U (V pd)));let n:=J 2 0 0 m (N 1 44 2 0 (U pmq));I 12 0 0 g n
lemma papN: Aug 1 6 8 0 12 6 0:=matrix_leaf (by decide)
lemma papO: Aug 3 5 6 4 4 0 5:=A 5 3 pRx pRz
lemma papP: M 15 11 12 15 46 12 49 1 33 0 0:=let a:=J 1 1 2 papB (N 1 33 5 0 (U (V papC)));let b:=D 4 0 pyB pLI;let c:=B 20 0 pLL papD;let d:=A 20 0 pLL c;let e:=C 3 0 pxC d;let f:=E 5 2 b e;let g:=C 5 2 pON f;let h:=A 5 2 pON g;let i:=A 5 2 pON h;let j:=A 5 2 pON i;let k:=K 26 3 2 a (N 1 33 0 6 (V (U j)));let l:=A 21 0 papm paol;let m:=J 3 0 1 papM (N 1 40 5 0 (U (V l)));let n:=G 9 0 pyy pyJ;let o:=E 0 4 papO papO;let p:=A 9 8 pOP o;let q:=E 3 9 n p;let r:=F 3 9 papN q;let s:=C 3 9 papN r;let t:=A 3 9 papN s;let u:=A 3 9 papN t;let v:=K 23 1 9 m (N 1 40 0 6 (V (U u)));I 46 5 10 k v
lemma papQ: Aug 2 11 12 2 67 0 7:=let a:=F 0 2 pPv pPy;let b:=C 0 2 pPv a;C 7 2 pDi b
lemma papR: Aug 2 10 11 0 15 8 10:=let a:=A 6 0 pxB pZs;let b:=A 6 0 pxB a;let c:=Y 5 0 0 pGB b;let d:=A 8 0 pAI c;let e:=A 8 0 pAI d;let f:=Y 7 0 0 pHc e;A 10 0 pAH f
lemma papS: Aug 1 7 7 0 7 0 6:=matrix_leaf (by decide)
lemma papT: Aug 1 6 7 0 12 5 0:=matrix_leaf (by decide)
lemma papU: Aug 9 10 11 3 12 27 48:=let a:=A 6 0 pyP paoD;let b:=G 11 0 pOq pOr;let c:=F 3 0 pkC b;let d:=D 4 1 pEY pGt;let e:=A 1 2 pfE pXp;let f:=F 1 2 pyz e;let g:=X 2 0 0 pGk pGk;let h:=A 24 0 pamM g;let i:=F 12 0 papT h;let j:=X 7 0 0 papS i;let k:=A 28 0 f j;let l:=E 7 2 d k;let m:=B 21 3 c l;C 48 3 a m
lemma papV: Aug 1 13 15 0 30 0 11:=matrix_leaf (by decide)
lemma papW: Aug 1 12 12 0 96 0 4:=matrix_leaf (by decide)
lemma papX: Aug 3 3 6 3 1 7 0:=A 0 3 pbp pdb
lemma papY: Aug 1 7 8 0 42 2 0:=matrix_leaf (by decide)
lemma papZ: Aug 2 7 9 2 7 5 5:=let a:=A 4 1 pxk pGr;let b:=Y 3 1 1 pCX a;let c:=A 5 2 pAd b;A 5 2 pAd c
lemma paqa: Aug 9 9 11 12 9 54 0:=let a:=Y 4 1 2 pEV papZ;let b:=F 5 3 pEG pSz;let c:=F 3 3 pyA pDD;let d:=A 2 4 pyA c;let e:=A 1 5 pyA d;let f:=W 42 0 pSk pSl;let g:=X 42 0 0 pSk f;let h:=W 42 0 pSk g;let i:=B 42 0 pSk h;let j:=A 42 0 pSk i;let k:=A 42 0 pSk j;let l:=F 0 0 e k;let m:=X 3 3 6 b l;B 0 9 a m
lemma paqb: Aug 11 12 12 24 0 4 62:=let a:=G 2 0 pcb pqB;let b:=A 0 0 pbY a;let c:=A 0 2 pbX pGG;let d:=A 0 3 pac c;let e:=A 0 3 pac d;let f:=A 9 1 pjy pacD;let g:=A 8 2 pjy f;let h:=Y 3 0 3 pNx g;let i:=C 0 3 e h;let j:=D 12 6 b i;let k:=A 0 3 pbp papX;let l:=A 0 3 pbp k;let m:=A 0 3 pbp l;let n:=G 2 0 pc pqA;let o:=A 1 1 pyS paoz;let p:=X 41 0 1 papY o;let q:=C 3 1 n p;let r:=C 0 1 m q;let s:=C 50 12 r paqa;E 4 16 j s
lemma paqc: Aug 13 14 15 30 90 0 24:=let a:=A 3 0 pac pUT;let b:=A 3 0 pac a;let c:=A 3 0 pac b;let d:=A 3 0 pac c;let e:=A 3 0 pac d;let f:=A 3 0 pac e;let g:=A 3 0 pac f;let h:=F 0 6 g pYd;let i:=C 0 6 pYm h;let j:=X 0 0 24 pUS paqb;let k:=A 72 24 papW j;let l:=E 0 24 pUR k;let m:=C 0 24 pUR l;B 24 24 i m
lemma paqd: M 15 22 25 57 215 0 63 1 33 0 0:=let a:=F 3 5 pEG pNO;let b:=A 3 5 pEG a;let c:=F 3 5 pFl b;let d:=A 3 5 pFl c;let e:=F 3 5 pGY d;let f:=E 12 3 papR papU;let g:=B 30 3 e f;let h:=C 59 8 papQ g;let i:=A 57 10 papQ h;let j:=J 0 15 12 papP (N 1 33 11 0 (U (V i)));let k:=F 0 30 papV paqc;let l:=C 0 30 papV k;let m:=A 0 30 papV l;let n:=A 0 30 papV m;let o:=A 0 30 papV n;let p:=A 0 30 papV o;let q:=A 0 30 papV p;let r:=A 0 30 papV q;K 63 27 30 j (N 1 33 0 12 (V (U r)))
lemma paqe: M 1 2 3 0 0 0 0 1 0 0 25:=P (by decide)
lemma paqf: M 1 2 3 0 0 0 0 1 0 0 28:=P (by decide)
lemma paqg: Aug 3 3 3 0 0 0 9:=X 0 0 0 pkN ppY
lemma paqh: Aug 6 6 6 3 3 9 16:=X 3 0 3 panM panO
lemma paqi: M 1 2 3 0 0 0 0 1 0 0 31:=P (by decide)
lemma paqj: M 1 2 3 0 0 0 0 1 0 0 34:=P (by decide)
lemma paqk: M 6 11 12 6 58 6 16 1 0 0 25:=let a:=I 0 0 0 paqe (N 1 1 0 25 pr);let b:=J 3 0 0 a (N 1 0 2 25 (U (V (U pdP))));let c:=I 0 0 0 paqf (N 1 1 0 28 pu);let d:=J 0 0 0 c (N 1 0 2 28 (U (V paqg)));let e:=K 4 0 0 b d;let f:=I 13 0 0 e (N 1 3 0 25 pyO);let g:=J 3 0 3 f (N 1 0 5 25 (U (V paqh)));let h:=I 0 0 0 paqi (N 1 1 0 31 pr);let i:=J 3 0 0 h (N 1 0 2 31 (U (V (U pdP))));let j:=I 0 0 0 paqj (N 1 1 0 34 pu);let k:=J 0 0 0 j (N 1 0 2 34 (U (V paqg)));let l:=K 4 0 0 i k;let m:=I 13 0 0 l (N 1 3 0 31 pyO);let n:=J 3 0 3 m (N 1 0 5 31 (U (V paqh)));K 16 3 3 g n
lemma paql: Aug 1 6 11 0 24 7 0:=matrix_leaf (by decide)
lemma paqm: Aug 1 6 11 0 12 9 0:=matrix_leaf (by decide)
lemma paqn: Aug 1 6 10 0 24 6 0:=matrix_leaf (by decide)
lemma paqo: Aug 2 11 12 2 44 2 9:=let a:=A 8 1 pBI pPx;let b:=A 7 1 pPw a;let c:=F 1 2 pPs b;A 9 2 pDC c
lemma paqp: Aug 1 10 11 0 55 0 5:=matrix_leaf (by decide)
lemma paqq: Aug 1 9 10 0 45 5 0:=matrix_leaf (by decide)
lemma paqr: Aug 11 12 12 12 12 34 54:=let a:=F 0 3 pqz paab;let b:=C 0 3 pqz a;let c:=B 0 0 pnU pxl;let d:=B 19 1 b c;let e:=E 14 4 pZo d;let f:=X 0 0 8 pJu (V e);let g:=B 0 8 pJu f;let h:=C 28 8 pyM g;let i:=E 28 8 pPy h;let j:=A 35 10 paqq i;let k:=E 5 10 papR j;let l:=A 45 10 paqp k;E 34 10 paqo l
lemma paqs: Aug 2 11 12 3 11 7 8:=let a:=Y 5 0 2 pFa papZ;let b:=A 7 2 pBI a;let c:=A 7 2 pBI b;let d:=Y 6 1 2 pEX c;A 8 3 pDC d
lemma paqt: Aug 2 12 12 3 18 7 8:=F 7 3 pHO paqs
lemma paqu: Aug 1 5 10 0 5 9 0:=matrix_leaf (by decide)
lemma paqv: Aug 2 5 7 0 24 3 1:=A 1 0 pdH pLM
lemma paqw: Aug 10 10 12 2 11 37 55:=let a:=D 3 1 pCX pxR;let b:=F 2 2 pxZ a;let c:=C 2 2 pxZ b;let d:=C 3 2 pBK c;let e:=F 2 2 pGZ d;let f:=A 1 0 pdH paqv;let g:=G 4 0 pdH pxM;let h:=C 3 0 pxM pLO;let i:=C 24 0 paqv h;let j:=C 4 0 g i;let k:=C 28 0 f j;let l:=F 5 0 paqu k;let m:=B 1 0 prp plm;let n:=B 3 0 pkk paht;let o:=D 29 0 m n;let p:=E 34 0 l o;A 55 0 e p
lemma paqx: M 24 22 12 45 85 0 146 1 0 0 25:=let a:=A 18 6 paqn paie;let b:=F 6 6 paqm a;let c:=A 18 6 paql b;let d:=I 52 6 6 paqk (N 1 6 0 25 c);let e:=J 0 12 12 d (N 1 0 11 25 (U (V paqr)));let f:=F 5 1 pyR pGu;let g:=C 5 1 pyR f;let h:=A 5 1 pyR g;let i:=F 6 1 pQR h;let j:=A 6 1 pQR i;let k:=F 36 2 j paqw;let l:=X 15 3 3 paqt k;let m:=B 12 6 paqt l;let n:=A 9 9 paqt m;let o:=A 6 12 paqt n;let p:=A 3 15 paqt o;let q:=A 0 18 paqt p;I 85 24 21 e (N 1 12 0 25 (V (U q)))
lemma paqy: Aug 3 3 4 0 0 12 0:=C 0 0 pkN paqg
lemma paqz: M 12 10 8 6 31 10 38 1 0 0 37:=let a:=I 0 0 0 pEl (N 1 1 0 37 pt);let b:=I 0 0 0 pEn (N 1 1 0 39 pt);let c:=K 4 0 0 a b;let d:=J 0 0 0 c (N 1 0 2 37 (U paqy));let e:=I 12 0 0 d (N 1 3 0 37 (V pru));let f:=I 0 0 0 pEp (N 1 1 0 41 pk);let g:=I 0 0 0 pEz (N 1 1 0 43 pk);let h:=K 2 0 0 f g;let i:=J 3 0 1 h (N 1 0 2 41 (U pbg));let j:=I 4 1 1 i (N 1 3 0 41 (V pbC));let k:=K 8 0 2 e j;let l:=J 5 2 1 k (N 1 0 5 37 (U paky));I 31 3 3 l (N 1 6 0 37 (V pakz))
lemma paqA: M 1 2 2 0 0 0 0 1 0 0 49:=P (by decide)
lemma paqB: M 1 2 2 0 0 0 0 1 0 0 51:=P (by decide)
lemma paqC: M 12 10 8 5 36 6 39 1 0 0 45:=let a:=I 0 0 0 pEA (N 1 1 0 45 pt);let b:=I 0 0 0 pEB (N 1 1 0 47 pt);let c:=K 4 0 0 a b;let d:=J 0 0 0 c (N 1 0 2 45 (U plD));let e:=I 7 0 1 d (N 1 3 0 45 (V pfP));let f:=I 0 0 0 paqA (N 1 1 0 49 pt);let g:=I 0 0 0 paqB (N 1 1 0 51 pt);let h:=K 4 0 0 f g;let i:=J 0 0 0 h (N 1 0 2 49 (U plD));let j:=I 7 0 1 i (N 1 3 0 49 (V pfP));let k:=K 12 1 1 e j;let l:=J 1 2 1 k (N 1 0 5 45 (U paiF));let m:=A 5 1 pxB pFb;let n:=X 4 0 0 pqC pqC;let o:=C 9 0 pHe n;let p:=E 5 1 m o;let q:=C 5 2 papa p;I 36 3 2 l (N 1 6 0 45 (V q))
lemma paqD: Aug 2 12 12 5 48 1 5:=F 1 5 piA pYp
lemma paqE: Aug 1 5 9 0 27 0 2:=matrix_leaf (by decide)
lemma paqF: Aug 5 5 7 0 2 12 15:=A 15 0 phI pog
lemma paqG: Aug 5 5 8 0 2 14 15:=A 15 0 phI paqF
lemma paqH: Aug 5 5 10 0 2 18 15:=A 15 0 phI paeV
lemma paqI: Aug 10 12 12 3 12 39 63:=let a:=G 8 1 pQS pQU;let b:=A 3 1 pyb pJw;let c:=F 1 1 pEU b;let d:=A 4 2 pyR c;let e:=A 4 2 pyR d;let f:=F 1 2 pQa e;let g:=A 18 0 pzb pZz;let h:=F 3 0 plB g;let i:=A 27 0 paqE h;let j:=F 5 0 paqu i;let k:=E 2 0 paqH paqH;let l:=E 36 0 j k;let m:=A 55 0 f l;F 39 2 a m
lemma paqJ: Aug 2 12 16 3 28 11 7:=let a:=D 7 3 pGq pFi;let b:=A 7 3 pHO a;A 7 3 pHO b
lemma paqK: Aug 2 10 10 1 20 5 9:=let a:=A 5 1 pxB pCD;let b:=Y 4 0 1 pGB a;let c:=A 7 1 pAR b;let d:=A 7 1 pAI c;Y 5 0 1 pCx d
lemma paqL: Aug 4 4 8 0 5 17 5:=D 5 0 pU pfu
lemma paqM: Aug 1 4 8 0 4 7 0:=matrix_leaf (by decide)
lemma paqN: Aug 8 10 10 2 11 23 43:=let a:=G 11 0 pzf pzi;let b:=A 2 2 pxr per;let c:=F 2 2 pyb b;let d:=A 2 2 pyb c;let e:=F 2 2 pQG d;let f:=A 2 2 pQG e;let g:=F 2 2 pxZ f;let h:=E 5 0 paqL paqL;let i:=A 2 0 pdw pMF;let j:=C 11 0 i pGg;let k:=F 4 0 paqM j;let l:=B 34 0 h k;let m:=A 32 0 g l;F 23 2 a m
lemma paqO: Aug 12 12 14 16 15 70 30:=let a:=A 7 3 pRF pYj;let b:=F 2 4 piA a;let c:=A 9 1 pAH paqK;let d:=A 9 1 pAH c;let e:=Y 7 0 1 pCy d;let f:=F 3 2 paom paoJ;let g:=G 7 2 pQS f;let h:=D 5 2 pya pGT;let i:=Y 6 1 2 pGQ h;let j:=X 8 3 2 i paqN;let k:=S 45 5 paon j;let l:=F 27 9 g k;let m:=X 13 1 11 e l;C 30 12 b m
lemma paqP: M 24 22 16 58 117 0 133 1 0 0 37:=let a:=K 33 6 5 paqz paqC;let b:=A 6 2 pAI pGU;let c:=Y 7 0 2 pQS b;let d:=G 7 2 pAF c;let e:=Y 8 1 2 pZi d;let f:=X 9 3 3 e paqI;let g:=C 42 6 paqD f;let h:=A 37 11 paqD g;let i:=J 0 11 16 a (N 1 0 10 37 (U h));let j:=Y 5 1 2 pPT pZk;let k:=D 5 3 pCy j;let l:=E 12 16 k paqO;let m:=A 35 19 pDw l;let n:=F 9 19 paqJ m;let o:=C 6 22 paqJ n;let p:=A 3 25 paqJ o;let q:=A 0 28 paqJ p;I 117 27 31 i (N 1 12 0 37 (V q))
lemma paqQ: Aug 4 4 6 2 7 11 0:=B 0 2 paN palo
lemma paqR: Aug 2 4 14 1 10 8 3:=let a:=A 3 1 pit pJN;A 3 1 pit a
lemma paqS: Aug 2 4 20 1 10 14 3:=let a:=A 3 1 pit paqR;let b:=A 3 1 pit a;let c:=A 3 1 pit b;let d:=A 3 1 pit c;let e:=A 3 1 pit d;A 3 1 pit e
lemma paqT: Aug 1 4 16 0 8 14 0:=matrix_leaf (by decide)
lemma paqU: Aug 1 4 12 0 4 11 0:=matrix_leaf (by decide)
lemma paqV: Aug 2 4 5 2 9 1 0:=C 0 2 pdw pjD
lemma paqW: Aug 4 11 12 2 33 2 27:=let a:=A 0 2 pdw paqV;let b:=A 0 2 pdw a;let c:=A 0 2 pdw b;let d:=A 0 2 pdw c;let e:=A 0 2 pdw d;let f:=A 0 2 pdw e;let g:=Z 11 0 0 pnz pnz;let h:=F 0 0 pzT puf;let i:=A 18 0 pFA h;let j:=A 18 0 pLG i;let k:=A 18 0 pLG j;let l:=D 2 0 g k;C 27 0 f l
lemma paqX: Aug 4 14 15 4 70 29 2:=let a:=A 4 0 pit pZr;let b:=A 4 0 pit a;let c:=A 4 0 pit b;let d:=A 4 0 pit c;let e:=A 4 0 pit d;let f:=A 4 0 pit e;let g:=A 4 0 pit f;let h:=A 4 0 pit g;let i:=C 0 1 pl pW;let j:=A 0 2 pdw i;let k:=A 0 2 pdw j;let l:=A 0 2 pdw k;let m:=A 0 2 pdw l;let n:=A 0 2 pdw m;let o:=A 0 2 pdw n;let p:=A 0 2 pdw o;let q:=F 2 2 paqU paqW;let r:=C 2 2 paqU q;let s:=C 25 2 p r;C 2 4 h s
lemma paqY: Aug 4 16 18 7 100 2 26:=let a:=A 0 1 px pNd;let b:=A 0 1 px a;let c:=A 0 2 pdw pMh;let d:=A 0 2 pdw c;let e:=A 0 2 pdw d;let f:=A 0 2 pdw e;let g:=A 0 2 pdw f;let h:=A 0 2 pdw g;let i:=A 0 2 pdw h;let j:=A 0 2 pdw i;let k:=C 27 4 j paqX;let l:=F 2 6 paqT k;A 26 6 b l
lemma paqZ: Aug 4 18 20 9 121 2 28:=let a:=A 1 1 pdw pMq;let b:=A 1 1 pdw a;let c:=A 1 1 pdw b;let d:=A 1 1 pdw c;let e:=A 1 1 pdw d;let f:=A 1 1 pdw e;let g:=A 3 1 pit pJM;let h:=A 3 1 pit g;let i:=A 3 1 pit h;let j:=A 3 1 pit i;let k:=A 3 1 pit j;let l:=A 3 1 pit k;let m:=A 3 1 pit l;let n:=A 3 1 pit m;let o:=F 1 7 n paqY;A 28 8 f o
lemma para: Aug 4 22 24 13 180 0 32:=let a:=A 0 2 paN paqQ;let b:=A 0 2 paN a;let c:=A 0 2 paN b;let d:=A 0 2 paN c;let e:=A 0 2 paN d;let f:=A 0 2 paN e;let g:=A 0 2 paN f;let h:=A 0 2 paN g;let i:=F 1 9 paqS paqZ;let j:=C 0 10 paqS i;D 32 11 h j
lemma parb: Aug 2 4 8 1 6 6 2:=G 2 1 px pJR
lemma parc: Aug 2 4 12 1 8 10 2:=let a:=G 2 1 px parb;G 2 1 px a
lemma pard: Aug 2 4 20 1 12 18 2:=let a:=G 2 1 px parc;let b:=G 2 1 px a;let c:=G 2 1 px b;G 2 1 px c
lemma pare: Aug 2 4 16 0 22 21 0:=let a:=A 0 0 pcC pVh;let b:=A 0 0 pcC a;A 0 0 pcR b
lemma parf: Aug 1 4 10 0 12 7 0:=matrix_leaf (by decide)
lemma parg: Aug 1 4 8 0 8 6 0:=matrix_leaf (by decide)
lemma parh: Aug 4 6 6 3 15 1 6:=F 1 3 pJU pWV
lemma pari: Aug 4 12 14 7 79 4 8:=let a:=G 1 1 pf pMp;let b:=A 1 1 pdw a;let c:=A 3 1 piu pahN;let d:=C 1 3 pJU parh;let e:=C 5 3 c d;let f:=F 4 4 parg e;let g:=C 4 4 parg f;let h:=A 4 4 parg g;let i:=F 4 4 pJM h;let j:=A 7 5 parf i;let k:=A 7 5 parf j;let l:=F 3 5 parc k;A 8 6 b l
lemma parj: Aug 4 18 18 11 143 2 15:=let a:=A 3 1 pit pJO;let b:=A 3 1 pit a;let c:=A 3 1 pit b;let d:=G 2 1 pI parb;let e:=G 2 1 px d;let f:=G 2 1 px e;let g:=G 2 1 px f;let h:=G 1 1 pf pMo;let i:=A 1 1 pdw h;let j:=A 1 1 pdw i;let k:=F 3 7 paqR pari;let l:=A 10 8 j k;let m:=F 3 9 g l;let n:=A 12 10 pare m;F 2 10 c n
lemma park: Aug 1 2 18 0 18 0 1:=matrix_leaf (by decide)
lemma parl: Aug 2 14 16 3 28 9 11:=let a:=Y 6 1 2 pCq paoH;let b:=A 9 3 pCA a;let c:=A 9 3 pAC b;let d:=Y 7 0 3 pPM c;let e:=A 11 3 pDA d;A 11 3 pDA e
lemma parm: Aug 2 20 20 4 60 10 16:=let a:=A 2 0 pa pZb;let b:=A 2 0 pa a;let c:=A 2 0 pa b;let d:=A 2 0 pa pXU;let e:=Y 8 1 3 pSQ parl;let f:=A 12 4 pCm e;let g:=A 12 4 pDy f;let h:=Y 9 0 4 d g;let i:=A 14 4 pTe h;let j:=A 14 4 park i;Y 10 0 4 c j
lemma parn: Aug 1 2 18 0 6 15 0:=matrix_leaf (by decide)
lemma paro: Aug 2 17 17 6 34 7 11:=let a:=Y 3 0 2 pCw pYP;let b:=A 7 2 pBI a;let c:=A 7 2 pBI b;let d:=Y 4 1 2 pCW c;let e:=A 8 3 pDC d;let f:=A 8 3 pDC e;let g:=Y 5 1 3 pPY f;let h:=A 9 4 pDB g;let i:=A 9 4 pDB h;let j:=Y 6 1 4 pSN i;let k:=A 10 5 pDz j;let l:=A 10 5 pDz k;Y 7 1 5 pSR l
lemma parp: Aug 2 16 16 8 80 0 6:=let a:=A 4 4 pAR pNN;let b:=A 4 4 pAR a;let c:=Y 2 1 4 pCo b;let d:=A 5 5 pAQ c;let e:=A 5 5 pAQ d;let f:=Y 1 1 5 piH e;let g:=A 6 6 pCA f;let h:=A 6 6 pCA g;let i:=F 0 6 piO h;let j:=A 6 7 pLV i;let k:=F 0 8 pHW j;let l:=A 6 8 pSf k;F 0 8 pHV l
lemma parq: Aug 5 10 10 0 12 18 26:=let a:=Z 11 0 0 pph pph;Y 18 0 0 paqH a
lemma parr: Aug 12 14 14 10 15 51 77:=let a:=A 7 1 pAR pEH;let b:=A 7 1 pAR a;let c:=F 3 1 pCx b;let d:=A 9 1 pAQ c;let e:=A 9 1 pAQ d;let f:=F 3 1 pCy e;let g:=A 11 1 pCA f;let h:=A 11 1 pCA g;let i:=A 6 2 pAI pFe;let j:=Y 5 1 2 pEW i;let k:=A 7 3 pAH j;let l:=A 7 3 pAH k;let m:=Y 6 1 3 pSx l;let n:=G 13 0 pDM pNh;let o:=F 2 2 pGZ pQJ;let p:=X 12 0 0 parq parq;let q:=A 50 0 o p;let r:=F 40 2 n q;let s:=W 10 2 m r;let t:=A 66 6 pQQ s;F 51 9 h t
lemma pars: Aug 14 16 16 21 14 64 90:=let a:=F 3 3 pyR pTs;let b:=C 3 3 pyR a;let c:=A 3 3 pyR b;let d:=Y 3 1 3 pCo c;let e:=A 4 4 pFl d;let f:=A 4 4 pFl e;let g:=Y 2 1 4 piH f;let h:=A 5 5 pHO g;let i:=A 5 5 pHO h;let j:=F 1 5 piO i;let k:=A 6 6 pCS j;let l:=A 6 6 pCS k;let m:=F 2 1 pHc paop;let n:=A 8 1 pDc m;let o:=F 2 1 pPt n;let p:=A 10 1 pDd o;let q:=F 2 1 pQd p;let r:=A 8 3 pDC paqs;let s:=Y 7 1 3 pSy r;let t:=A 9 4 pDB s;let u:=F 8 4 pCS t;let v:=W 11 10 u parr;let w:=A 84 14 q v;F 64 15 l w
lemma part: Aug 16 18 18 39 12 67 102:=let a:=A 6 8 pSd parp;let b:=A 6 8 pSd a;let c:=C 2 7 pDi pZm;let d:=F 1 7 pFk c;let e:=C 1 7 pFk d;let f:=C 2 7 pDk e;let g:=F 1 7 pHX f;let h:=C 1 7 pHX g;let i:=C 2 7 pVs h;let j:=F 1 7 pHV i;let k:=Y 9 0 3 pPN parl;let l:=X 11 3 21 k pars;let m:=A 96 24 j l;F 67 31 b m
lemma paru: Aug 18 18 20 50 7 83 108:=let a:=A 8 2 pRF paqo;let b:=F 1 3 pPY a;let c:=A 8 4 pPO b;let d:=F 1 5 pCR c;let e:=C 1 5 pCR d;let f:=C 8 5 pDf e;let g:=F 1 5 pCN f;let h:=C 1 5 pCN g;let i:=C 8 5 pSM h;let j:=F 1 5 parn i;let k:=A 11 6 pYY paro;let l:=F 8 6 pSb k;let m:=X 6 6 39 l part;A 108 45 j m
lemma parv: Aug 22 24 24 90 0 103 170:=let a:=A 0 0 pcC pare;let b:=A 0 0 pcR a;let c:=A 15 11 b parj;let d:=F 1 11 pard c;let e:=C 0 12 pard d;let f:=F 1 5 parn pXV;let g:=G 11 5 pPR f;let h:=F 77 50 g paru;let i:=X 4 4 56 parm h;let j:=B 0 60 parm i;let k:=C 138 64 e j;E 103 77 para k
lemma parw: M 1 2 3 0 0 1 0 0 0 0 0:=P (by decide)
lemma parx: M 3 2 1 0 0 0 3 0 3 0 0:=R (by decide)
lemma pary: M 3 1 2 0 1 0 0 0 3 1 1:=Q (by decide)
lemma parz: M 6 11 7 6 29 4 14 0 0 0 0:=let a:=K 2 0 0 pTS (N 0 1 0 2 (V (U pa)));let b:=K 2 0 0 pTR a;let c:=I 0 0 0 parw b;let d:=J 2 0 0 c (N 0 0 2 0 (U (V pdP)));let e:=J 0 0 0 (N 0 3 0 1 (U (V pdd))) pary;let f:=K 3 0 0 parx e;let g:=J 0 0 0 f (N 0 3 2 0 (U pkP));let h:=I 4 0 0 d g;let i:=K 11 0 3 h (N 0 0 0 3 (U (V (U pabH))));let j:=C 8 1 paqV pcX;let k:=E 7 3 padG j;let l:=X 3 0 3 panM k;let m:=B 3 3 panM l;J 4 3 3 i (N 0 0 5 0 (U m))
lemma parA: M 1 2 3 0 2 1 0 0 6 0 0:=P (by decide)
lemma parB: M 2 2 1 0 1 0 0 0 7 0 0:=R (by decide)
lemma parC: M 1 2 2 0 1 1 0 0 7 0 1:=P (by decide)
lemma parD: M 1 2 2 0 1 1 0 0 8 0 1:=P (by decide)
lemma parE: M 3 2 1 0 0 0 3 0 9 0 0:=R (by decide)
lemma parF: M 3 1 2 0 1 0 0 0 9 1 1:=Q (by decide)
lemma parG: Aug 6 6 7 1 4 20 13:=B 13 1 pajh paev
lemma parH: Aug 2 7 9 1 14 4 6:=let a:=A 6 1 pAd pIV;A 6 1 pAd a
lemma parI: Aug 2 7 7 1 14 3 5:=F 3 1 pQG pCD
lemma parJ: Aug 1 6 7 0 6 6 0:=matrix_leaf (by decide)
lemma parK: Aug 6 6 7 1 5 12 19:=B 19 1 pagV pamu
lemma parL: Aug 7 11 12 10 37 11 22:=let a:=A 4 2 pyT pQH;let b:=A 4 2 pyT a;let c:=A 4 2 pyT b;let d:=A 4 2 pyT c;let e:=A 6 1 pAd parH;let f:=C 3 1 pQG parI;let g:=A 3 1 pQG f;let h:=F 6 0 pyT pye;let i:=A 6 0 pyT h;let j:=E 5 1 parJ parK;let k:=B 13 1 papf j;let l:=B 5 6 i k;let m:=C 18 6 g l;let n:=C 7 7 e m;C 22 8 d n
lemma parM: Aug 1 11 12 0 48 0 7:=matrix_leaf (by decide)
lemma parN: Aug 1 10 11 0 30 8 0:=matrix_leaf (by decide)
lemma parO: Aug 1 10 10 0 30 0 7:=matrix_leaf (by decide)
lemma parP: Aug 2 6 7 3 16 1 1:=let a:=A 1 3 pxr pkx;let b:=F 1 3 pyb a;A 1 3 pyb b
lemma parQ: Aug 9 10 10 15 15 18 18:=let a:=C 0 2 pEV pRC;let b:=A 2 2 pxs pYf;let c:=F 1 3 pyb b;let d:=G 1 3 pGx c;let e:=F 0 4 pBL d;let f:=A 1 5 pyR e;let g:=F 1 3 pQG parP;let h:=C 11 0 pyc pmm;let i:=E 3 0 pLW h;let j:=B 19 2 g i;let k:=F 16 5 pJv j;let l:=L 7 5 pTy k;let m:=C 18 7 f l;E 18 12 a m
lemma parR: M 12 22 14 36 99 0 59 0 0 0 0:=let a:=I 1 0 0 parC parD;let b:=K 0 0 0 parB a;let c:=I 2 0 0 parA b;let d:=J 3 0 0 c (N 0 6 2 0 pdP);let e:=J 0 0 0 (N 0 9 0 1 (U (V pdd))) parF;let f:=K 3 0 0 parE e;let g:=J 0 0 0 f (N 0 9 2 0 (U pkP));let h:=I 4 0 0 d g;let i:=K 12 0 1 h (N 0 6 0 3 (U (V (U pqi))));let j:=J 3 1 1 i (N 0 6 5 0 (U parG));let k:=I 27 6 2 parz j;let l:=K 29 8 10 k (N 0 0 0 7 (U (V (U parL))));let m:=F 3 3 pOw pZn;let n:=A 5 3 pFl m;let o:=F 3 3 pOv n;let p:=X 15 0 15 parO parQ;let q:=A 25 15 pVC p;let r:=E 15 15 parN q;let s:=B 29 15 o r;let t:=F 30 18 parM s;let u:=C 30 18 parM t;let v:=A 30 18 parM u;J 0 18 18 l (N 0 0 11 0 (U v))
lemma parS: M 1 2 3 0 2 1 0 0 12 0 0:=P (by decide)
lemma parT: M 2 2 1 0 1 0 0 0 13 0 0:=R (by decide)
lemma parU: M 1 2 2 0 1 1 0 0 13 0 1:=P (by decide)
lemma parV: M 1 2 2 0 1 1 0 0 14 0 1:=P (by decide)
lemma parW: M 3 2 1 0 0 0 3 0 15 0 0:=R (by decide)
lemma parX: M 3 1 2 0 1 0 0 0 15 1 1:=Q (by decide)
lemma parY: M 1 2 3 0 2 1 0 0 18 0 0:=P (by decide)
lemma parZ: M 2 2 1 0 1 0 0 0 19 0 0:=R (by decide)
lemma pasa: M 1 2 2 0 1 1 0 0 19 0 1:=P (by decide)
lemma pasb: M 1 2 2 0 1 1 0 0 20 0 1:=P (by decide)
lemma pasc: M 3 2 1 0 0 0 3 0 21 0 0:=R (by decide)
lemma pasd: M 3 1 2 0 1 0 0 0 21 1 1:=Q (by decide)
lemma pase: M 3 2 3 0 1 0 3 0 21 0 0:=let a:=J 0 0 0 (N 0 21 0 1 (U (V pdd))) pasd;K 3 0 0 pasc a
lemma pasf: M 12 11 7 8 27 4 44 0 12 0 0:=let a:=I 1 0 0 parU parV;let b:=K 0 0 0 parT a;let c:=I 2 0 0 parS b;let d:=J 3 0 0 c (N 0 12 2 0 pdP);let e:=J 0 0 0 (N 0 15 0 1 (U (V pdd))) parX;let f:=K 3 0 0 parW e;let g:=J 0 0 0 f (N 0 15 2 0 (U pkP));let h:=I 4 0 0 d g;let i:=K 12 0 1 h (N 0 12 0 3 (U (V (U pqi))));let j:=J 3 1 1 i (N 0 12 5 0 (U parG));let k:=I 1 0 0 pasa pasb;let l:=K 0 0 0 parZ k;let m:=I 2 0 0 parY l;let n:=J 3 0 0 m (N 0 18 2 0 pdP);let o:=J 0 0 0 pase (N 0 21 2 0 (U pkP));let p:=I 4 0 0 n o;let q:=K 10 0 3 p (N 0 18 0 3 (U (V (U pWV))));let r:=F 6 1 pani pke;let s:=X 4 1 2 pCC r;let t:=C 9 3 pVG s;let u:=J 1 3 3 q (N 0 18 5 0 (U t));I 27 2 6 j u
lemma pasg: Aug 1 7 11 0 28 7 0:=matrix_leaf (by decide)
lemma pash: Aug 1 7 11 0 22 0 5:=matrix_leaf (by decide)
lemma pasi: Aug 1 7 8 0 16 0 5:=matrix_leaf (by decide)
lemma pasj: Aug 6 6 7 3 1 8 21:=let a:=D 0 2 pl pm;let b:=X 3 3 0 a pyI;let c:=C 12 3 pMS b;let d:=E 6 3 pyJ c;A 21 3 pamM d
lemma pask: Aug 1 10 11 0 50 6 0:=matrix_leaf (by decide)
lemma pasl: Aug 10 11 11 13 27 13 37:=let a:=A 9 1 pAQ paqK;let b:=A 4 2 pyR pQI;let c:=A 5 1 pyT parI;let d:=Y 3 1 1 pFu pJR;let e:=B 4 2 d pZB;let f:=C 12 4 parP e;let g:=E 11 7 c f;let h:=X 8 0 8 paoL (V g);let i:=B 8 8 paoL h;let j:=C 21 8 b i;let k:=E 17 10 pYh j;let l:=A 28 12 pJD k;E 13 12 a l
lemma pasm: M 12 22 14 34 101 0 64 0 12 0 0:=let a:=A 5 2 pAd pYg;let b:=C 3 1 pyb pCC;let c:=C 7 3 b pasj;let d:=E 4 4 pFc c;let e:=A 10 6 pasi d;let f:=C 8 6 parH e;let g:=C 14 7 a f;let h:=F 13 9 pash g;let i:=A 19 9 pasg h;let j:=K 35 8 9 pasf (N 0 12 0 7 (U (V (U i))));let k:=A 37 13 pask pasl;let l:=E 31 13 paqo k;let m:=C 29 15 paqo l;J 0 17 17 j (N 0 12 11 0 (U m))
lemma pasn: Aug 1 12 16 0 108 7 0:=matrix_leaf (by decide)
lemma paso: Aug 1 12 14 0 98 0 5:=matrix_leaf (by decide)
lemma pasp: Aug 1 3 11 0 11 0 2:=matrix_leaf (by decide)
lemma pasq: Aug 1 10 12 0 36 0 7:=matrix_leaf (by decide)
lemma pasr: Aug 1 3 8 0 12 4 0:=matrix_leaf (by decide)
lemma pass: Aug 1 7 9 0 45 0 2:=matrix_leaf (by decide)
lemma past: Aug 9 10 10 4 28 1 53:=let a:=A 3 0 pac phX;let b:=A 9 0 phW pyh;let c:=F 12 0 phX b;let d:=A 12 0 pasr c;let e:=C 12 0 a d;let f:=A 7 2 pMH pki;let g:=C 1 2 pGG f;let h:=X 5 0 4 pzh g;let i:=B 5 4 pzh h;let j:=A 5 4 pzh i;let k:=E 41 4 pass j;let l:=F 41 4 pass k;let m:=C 41 4 pass l;let n:=A 41 4 pass m;E 1 4 e n
lemma pasu: Aug 12 14 15 17 50 3 81:=let a:=A 2 1 pac pHC;let b:=A 0 2 pai pHs;let c:=A 3 0 pbp pHD;let d:=A 5 0 pOq pamN;let e:=F 2 0 c d;let f:=A 6 0 b e;let g:=F 1 2 a f;let h:=A 8 3 pasp g;let i:=F 3 3 pYn h;let j:=C 3 3 pYn i;let k:=A 3 3 pYn j;let l:=F 0 4 pGZ pBM;let m:=C 0 4 pGZ l;let n:=B 26 4 pCF past;let o:=C 57 6 m n;let p:=F 26 10 pasq o;let q:=X 2 2 10 pGF p;let r:=B 0 12 pGF q;C 81 14 k r
lemma pasv: Aug 12 19 20 25 110 105 1:=let a:=A 10 2 pAC pZl;let b:=A 10 2 pAC a;let c:=A 10 2 pAC b;let d:=A 10 2 pAC c;let e:=A 10 2 pAC d;let f:=A 10 2 pAC e;let g:=A 10 2 pAC f;let h:=D 8 2 pGq pGF;let i:=G 8 2 pGq h;let j:=A 8 2 pHO i;let k:=D 7 3 pGq paqs;let l:=G 7 3 pGq k;let m:=A 7 3 pHO l;let n:=A 81 17 paso pasu;let o:=F 5 17 m n;let p:=A 88 20 pasn o;let q:=C 3 20 j p;let r:=C 95 22 pPg q;C 1 23 g r
lemma pasw: Aug 12 22 22 29 150 0 111:=let a:=G 9 1 pGq pGv;let b:=G 9 1 pGq a;let c:=A 9 1 pHO b;let d:=A 1 0 pc pYB;let e:=C 20 0 d pYG;let f:=C 0 0 pNv e;let g:=A 0 3 pLl f;let h:=A 0 3 pLl g;let i:=A 0 3 pLl h;let j:=A 0 3 pLl i;let k:=A 0 3 pLl j;let l:=A 0 3 pLl k;let m:=A 0 3 pLl l;let n:=C 102 25 m pasv;F 0 28 c n
lemma pasx: Aug 1 22 24 0 193 0 14:=matrix_leaf (by decide)
lemma pasy: M 24 22 53 193 384 0 0 0 0 0 0:=let a:=I 65 36 34 parR pasm;let b:=C 0 3 pCq pCG;let c:=A 0 4 pGw b;let d:=A 0 4 pGw c;let e:=A 0 4 pGw d;let f:=A 0 4 pGw e;let g:=A 0 4 pGw f;let h:=A 0 4 pGw g;let i:=A 0 4 pGw h;let j:=A 0 4 pGw i;let k:=A 107 29 j pasw;let l:=K 90 70 33 a (N 0 0 0 14 (U (V (U k))));let m:=C 103 90 pasx parv;let n:=A 103 90 pasx m;let o:=A 103 90 pasx n;K 0 103 90 l (N 0 0 0 26 (U o))
lemma pasz: Aug 22 53 72 579 0 0 0:=let a:=I 177 38 57 papq paqd;let b:=I 94 83 95 paoQ a;let c:=K 88 45 58 paqx paqP;let d:=C 90 90 para parv;let e:=I 99 103 103 c (N 1 24 0 25 (U d));let f:=K 0 178 206 b e;(V (U (combine (by decide) f pasy)))
lemma pasA: Aug 6 7 11 1 33 33 1:=C 1 0 pwy pRI
lemma pasB: Aug 3 6 6 0 16 2 8:=E 2 0 pBF pkB
lemma pasC: Aug 12 13 22 13 117 111 0:=let a:=D 2 0 pqG pqD;let b:=B 1 0 ppe pwa;let c:=C 31 1 a b;let d:=B 14 2 pasB pabN;let e:=B 3 2 pady d;let f:=B 29 4 pasA e;let g:=B 55 5 c f;B 0 6 palw g
lemma pasD: Aug 12 13 22 0 130 144 0:=B 0 0 palB palB
lemma pasE: Aug 13 22 24 13 255 0 117:=B 117 0 pasC pasD
lemma pasF: Aug 22 24 26 26 0 234 242:=B 242 13 pasE pasE
lemma pasG: Aug 5 7 10 0 33 25 1:=B 1 0 pvj pzm
lemma pasH: Aug 3 6 6 0 12 0 12:=E 0 0 pwm pwm
lemma pasI: Aug 6 6 7 0 2 26 12:=let a:=E 2 0 pkt pkt;B 12 0 pasH a
lemma pasJ: Aug 3 4 6 0 16 6 0:=B 0 0 plD plD
lemma pasK: Aug 3 6 8 1 35 0 3:=X 35 1 0 pFz pFC
lemma pasL: Aug 6 7 8 1 0 35 9:=let a:=B 6 0 pFD pFD;E 35 0 pasK a
lemma pasM: Aug 6 7 8 0 2 28 16:=B 16 0 pafc pafc
lemma pasN: Aug 6 7 12 0 3 42 16:=A 16 0 pafc pasM
lemma pasO: Aug 6 6 7 2 1 19 14:=let a:=E 0 1 paew paew;B 14 2 pkS a
lemma pasP: Aug 12 14 22 7 133 127 0:=let a:=D 1 0 psx pahL;let b:=C 0 0 pPe pEd;let c:=C 32 1 a b;let d:=D 2 0 pvi pse;let e:=C 0 1 psa pzA;let f:=X 32 0 1 d e;let g:=C 32 1 pasG f;let h:=B 55 1 c g;let i:=D 26 0 pasI pasI;let j:=C 15 1 pasJ pJV;let k:=A 8 1 j pasL;let l:=E 2 2 i k;let m:=D 19 0 pasO palj;let n:=E 1 2 pasN m;let o:=B 72 2 l n;B 0 4 h o
lemma pasQ: Aug 22 24 27 27 0 243 241:=let a:=B 126 7 pasP pasP;B 241 14 pasE a
lemma pasR: Aug 3 6 6 0 14 3 8:=F 3 0 pqB pjm
lemma pasS: Aug 6 6 10 1 27 28 1:=L 1 0 pou pms
lemma pasT: Aug 6 6 6 3 1 13 14:=let a:=Z 1 1 1 pea pea;let b:=F 5 1 a paew;W 1 0 b pahP
lemma pasU: Aug 6 6 6 3 2 12 14:=let a:=F 8 1 pIS pXi;W 2 1 pxD a
lemma pasV: Aug 12 12 22 9 111 120 0:=let a:=E 14 0 pasR pajh;let b:=B 4 0 pakS a;let c:=T 26 1 b pasS;let d:=C 1 0 pql ppx;let e:=C 0 0 paeL pEg;let f:=C 31 1 d e;let g:=E 50 1 c f;let h:=Z 14 3 0 pasT (V pKu);let i:=Z 17 0 0 pFR pFR;let j:=Y 31 3 0 h i;let k:=Z 14 3 0 pasU (V pKu);let l:=Z 18 0 0 pms pKu;let m:=Y 30 3 0 k l;let n:=X 3 3 3 j m;B 0 6 g n
lemma pasW: Aug 6 6 7 1 2 15 19:=B 19 1 pagV pann
lemma pasX: Aug 6 7 11 2 34 29 1:=B 1 1 pTY pasW
lemma pasY: Aug 5 6 7 1 5 13 13:=B 13 0 pabG pqG
lemma pasZ: Aug 6 7 11 2 32 26 4:=B 4 1 pasY pajn
lemma pata: Aug 11 12 14 7 7 63 55:=let a:=B 32 2 pasX pasX;let b:=B 31 1 pasZ pasA;B 55 3 a b
lemma patb: Aug 12 14 22 14 126 110 0:=B 0 7 pata pata
lemma patc: Aug 22 24 26 39 0 221 219:=let a:=B 102 9 pasV pasV;let b:=B 119 7 patb pasP;B 219 21 a b
lemma patd: Aug 5 6 7 0 3 15 15:=B 15 0 pqb pmG
lemma pate: Aug 6 6 7 0 3 18 18:=B 18 0 poa pqD
lemma patf: Aug 12 13 22 9 119 123 0:=let a:=C 1 0 pmm pob;let b:=B 2 1 patd pajj;let c:=C 28 1 a b;let d:=B 0 2 palq pasO;let e:=B 30 3 pasA d;let f:=B 62 4 c e;let g:=Z 13 0 2 pmH pJq;let h:=D 17 0 pKu pKu;let i:=E 0 0 g h;let j:=B 3 0 patd pate;let k:=B 31 2 j palu;let l:=B 61 2 i k;B 0 4 f l
lemma patg: Aug 6 6 7 3 3 13 15:=B 15 3 poa pamz
lemma path: Aug 6 7 11 6 27 24 0:=let a:=B 9 2 ptP pQB;B 0 3 a patg
lemma pati: Aug 2 7 9 1 0 8 6:=let a:=G 4 0 peP pkn;D 6 1 a pEM
lemma patj: Aug 5 6 7 0 19 4 13:=B 13 0 pmu pajp
lemma patk: Aug 13 13 22 13 115 125 0:=let a:=O 0 3 pZD pasT;let b:=D 20 6 a path;let c:=D 0 1 psx pajM;let d:=X 36 0 0 pakV pQv;let e:=C 0 0 pati d;let f:=C 38 1 c e;let g:=E 50 3 b f;let h:=C 2 0 pog pmo;let i:=C 4 0 pahw patj;let j:=D 28 0 h i;let k:=E 2 0 pvY pals;let l:=C 2 0 pals k;let m:=F 20 0 pro pkm;let n:=X 21 0 0 paoC pmW;let o:=B 21 0 n pRH;let p:=B 5 0 m o;let q:=B 47 0 l p;let r:=E 57 0 j q;L 0 0 g r
lemma patl: Aug 7 11 12 1 65 3 34:=let a:=B 3 1 padH palt;B 34 0 a palA
lemma patm: Aug 9 11 12 2 68 0 43:=B 43 1 pakW pakW
lemma patn: Aug 6 6 6 0 2 15 19:=W 2 0 pmr pzc
lemma pato: Aug 6 6 11 2 28 31 0:=L 0 0 pJq patn
lemma patp: Aug 2 7 9 2 0 7 5:=D 5 1 pmT pEM
lemma patq: Aug 5 5 6 0 4 14 10:=B 10 0 pkj pkj
lemma patr: Aug 5 6 6 0 18 4 11:=E 4 0 paeO pUZ
lemma pats: Aug 5 6 8 0 4 18 14:=B 14 0 pqG pqG
lemma patt: Aug 6 6 8 0 4 20 18:=B 18 0 pqD pqD
lemma patu: Aug 13 13 22 13 119 121 0:=let a:=B 15 3 poa parh;let b:=B 0 3 pqd a;let c:=D 26 5 pato b;let d:=B 2 2 pei pgf;let e:=B 6 2 pakm d;let f:=D 0 2 pvB e;let g:=C 0 0 patp pKa;let h:=C 34 2 f g;let i:=E 48 6 c h;let j:=C 4 0 patq patr;let k:=B 4 0 pats patt;let l:=C 32 0 j k;let m:=C 3 0 phg paiZ;let n:=B 2 0 psc pAq;let o:=C 41 0 m n;let p:=E 59 0 l o;L 0 0 i p
lemma patv: Aug 5 6 7 2 0 11 16:=let a:=B 5 1 pfz pfz;B 16 2 palg a
lemma patw: Aug 5 6 7 2 2 14 12:=E 14 1 pnb ppJ
lemma patx: Aug 3 3 6 0 9 9 0:=L 0 0 pkP pkP
lemma paty: Aug 6 7 7 7 0 10 14:=let a:=B 0 0 pda pbl;let b:=C 0 0 a pdr;let c:=D 6 3 patx b;let d:=B 0 2 pgL pnD;let e:=C 8 2 d puN;E 10 4 c e
lemma patz: Aug 5 6 11 0 35 24 1:=C 1 0 pxl pob
lemma patA: Aug 4 6 7 0 20 3 10:=B 10 0 pnr paiJ
lemma patB: Aug 5 7 9 0 5 17 19:=C 19 0 pakh pwI
lemma patC: Aug 13 13 22 13 117 123 0:=let a:=B 0 0 patv pBm;let b:=D 34 2 palz a;let c:=B 0 2 patw papC;let d:=F 11 0 pano paib;let e:=O 0 7 d paty;let f:=C 25 7 c e;let g:=E 49 11 b f;let h:=B 17 0 pGf pGf;let i:=B 4 0 h patt;let j:=C 35 0 patz i;let k:=D 3 0 pakh patA;let l:=C 6 0 padt pakc;let m:=C 20 0 l pwt;let n:=B 5 0 patB m;let o:=C 39 0 k n;let p:=E 58 0 j o;L 0 0 g p
lemma patD: Aug 6 6 6 0 4 15 17:=W 4 0 pahP pahQ
lemma patE: Aug 6 6 11 1 28 29 3:=L 3 0 pZD patD
lemma patF: Aug 5 6 7 2 0 18 10:=B 10 2 pqe pQB
lemma patG: Aug 11 13 14 7 7 63 61:=let a:=B 0 0 patF pBm;let b:=D 27 2 patE a;B 61 4 b pajN
lemma patH: Aug 22 49 53 159 0 371 369:=let a:=B 106 13 patf patk;let b:=B 65 1 pakO patl;let c:=G 0 1 pfJ pzy;let d:=C 1 0 psa pOD;let e:=D 18 0 c d;let f:=B 67 2 e patm;let g:=B 0 3 b f;let h:=B 115 13 g patu;let i:=B 231 17 a h;let j:=D 182 39 patc i;let k:=B 104 13 pasC patC;let l:=B 0 7 patG patG;let m:=B 112 14 patb l;let n:=B 206 28 k m;let o:=D 189 54 pasQ n;D 369 81 j o
lemma patI: Aug 11 12 12 3 3 57 64:=let a:=L 0 0 pJq pms;let b:=B 3 0 pZD patD;let c:=C 28 1 a b;let d:=D 36 0 palz palz;E 57 0 c d
lemma patJ: Aug 6 6 8 0 0 20 21:=B 21 0 pIz pIz
lemma patK: Aug 6 8 11 0 40 36 0:=B 0 0 paag patJ
lemma patL: Aug 8 11 12 2 65 2 38:=B 38 2 patK pajK
lemma patM: Aug 11 12 16 4 4 76 63:=B 63 2 patL patL
lemma patN: Aug 6 7 8 0 23 2 23:=let a:=D 14 0 pql pql;E 2 0 pIZ a
lemma patO: Aug 6 8 11 0 39 34 2:=C 2 0 pals patN
lemma patP: Aug 8 11 12 3 63 3 36:=let a:=B 15 1 palr palr;let b:=B 1 2 pajH a;B 36 0 b patO
lemma patQ: Aug 6 8 11 2 39 31 0:=B 0 0 prV pwa
lemma patR: Aug 8 11 12 3 60 3 38:=let a:=B 3 1 pats pajJ;B 38 1 patQ a
lemma patS: Aug 22 24 28 35 0 245 228:=let a:=B 0 3 patI patI;let b:=B 105 6 pasV a;let c:=B 0 4 patM patM;let d:=B 60 3 patP patP;let e:=B 57 3 patR patR;let f:=B 0 6 d e;let g:=B 140 12 c f;B 228 20 b g
lemma patT: Aug 6 6 11 2 27 32 0:=B 0 0 pJq patn
lemma patU: Aug 6 7 11 2 25 32 4:=B 4 1 pasY parK
lemma patV: Aug 12 13 22 3 122 141 0:=let a:=B 27 0 pakL pakL;let b:=C 1 0 psa pafc;let c:=B 2 0 psc pasM;let d:=C 29 0 b c;let e:=B 66 0 a d;let f:=Z 18 0 0 pakI pakI;let g:=D 15 0 pIA pIA;let h:=E 0 0 f g;let i:=B 18 1 pzA pzA;let j:=A 17 2 pzA i;let k:=E 0 0 j pasN;let l:=B 75 3 h k;B 0 3 e l
lemma patW: Aug 3 4 6 0 18 0 3:=B 3 0 ppZ ppZ
lemma patX: Aug 7 9 11 2 52 31 0:=C 0 0 patp pAx
lemma patY: Aug 6 7 11 1 30 34 2:=B 2 1 patd pasW
lemma patZ: Aug 12 14 22 10 125 124 0:=let a:=B 1 3 pXx patg;let b:=B 30 0 a palA;let c:=D 13 0 pwn pwn;let d:=B 0 0 psh ppy;let e:=D 14 0 pKz d;let f:=X 52 0 0 pSs e;let g:=F 4 0 c f;let h:=B 59 0 b g;let i:=D 1 1 pvi pwq;let j:=C 30 2 i patX;let k:=B 29 1 patY patY;let l:=B 65 2 j k;B 0 5 h l
lemma paua: Aug 11 12 13 7 7 55 57:=let a:=B 26 1 patT patE;let b:=B 29 2 palu palu;B 57 4 a b
lemma paub: Aug 4 7 11 0 33 22 2:=D 2 0 pahL pair
lemma pauc: Aug 13 13 22 13 111 129 0:=let a:=D 36 0 palz palA;let b:=E 12 0 padw paki;let c:=O 0 7 b paty;let d:=B 20 7 path c;let e:=E 52 13 a d;let f:=D 4 0 pux pRO;let g:=D 22 0 f paub;let h:=G 5 0 ppp pll;let i:=D 6 0 pafb pnp;let j:=D 3 0 h i;let k:=D 25 0 paeW paeW;let l:=C 14 0 pajh pQD;let m:=C 30 0 pOB l;let n:=B 4 0 k m;let o:=C 55 0 j n;let p:=E 55 0 g o;L 0 0 e p
lemma paud: Aug 6 7 10 3 28 27 0:=let a:=B 3 1 pub pmz;let b:=B 12 0 a pmG;B 0 0 b patd
lemma paue: Aug 6 7 10 2 28 30 0:=let a:=D 0 1 pnY pLh;let b:=B 0 0 paeJ pmm;E 30 1 a b
lemma pauf: Aug 6 6 7 1 3 21 13:=B 13 1 pajh paex
lemma paug: Aug 6 7 12 2 5 32 17:=D 17 2 pBm palv
lemma pauh: Aug 12 14 22 15 121 111 0:=let a:=C 16 0 paoK pqm;let b:=B 3 0 pqh a;let c:=B 27 3 b paud;let d:=B 7 0 pfA pfA;let e:=B 12 0 pqe d;let f:=B 5 0 pasY e;let g:=B 27 1 paue f;let h:=B 51 3 c g;let i:=D 20 1 pauf pauf;let j:=D 13 1 palt palt;let k:=E 4 2 i j;let l:=E 3 2 paug paug;let m:=B 60 4 k l;B 0 8 h m
lemma paui: Aug 5 6 7 1 18 1 14:=B 14 1 pkY pakp
lemma pauj: Aug 13 14 22 11 125 133 0:=let a:=B 1 2 pqh papC;let b:=C 23 3 pakY a;let c:=C 20 0 pse pzm;let d:=B 18 1 pQZ paui;let e:=B 2 1 c d;let f:=B 38 1 patO e;let g:=B 67 1 b f;let h:=C 8 0 pqN pmF;let i:=E 14 2 pnc h;let j:=E 18 1 pQZ pajw;let k:=B 2 1 i j;let l:=C 32 3 palA k;let m:=X 21 0 0 pmV paoC;let n:=E 21 0 m pRH;let o:=B 3 0 pTX n;let p:=B 32 1 pasA o;let q:=B 66 2 l p;B 0 5 g q
lemma pauk: Aug 22 27 49 92 0 446 168:=let a:=D 31 2 pakY pakY;let b:=B 30 2 pasZ pasZ;let c:=B 48 4 a b;let d:=B 25 2 patT patT;let e:=B 23 2 patU patU;let f:=B 60 4 d e;let g:=B 0 8 c f;let h:=B 106 3 g patV;let i:=B 115 10 patZ patZ;let j:=B 229 20 h i;let k:=B 0 7 paua paua;let l:=B 97 13 k pauc;let m:=B 110 11 pauh pauj;let n:=B 217 26 l m;D 168 53 j n
lemma paul: Aug 6 10 11 1 49 33 1:=let a:=A 19 0 pann pRd;B 1 1 pHm a
lemma paum: Aug 6 7 10 1 1 29 19:=C 19 0 pzA pwt
lemma paun: Aug 6 6 10 1 1 29 16:=C 16 0 pzz pKu
lemma pauo: Aug 6 10 11 1 59 27 1:=B 1 1 psl paun
lemma paup: Aug 7 10 11 1 59 32 1:=let a:=D 13 0 pvj pvj;B 1 1 a paum
lemma pauq: Aug 10 11 13 2 59 2 58:=B 58 1 pauo paup
lemma paur: Aug 5 7 7 0 0 14 21:=let a:=D 9 0 plw pfR;E 14 0 a pajF
lemma paus: Aug 5 6 7 1 0 9 20:=B 20 0 paeI paph
lemma paut: Aug 6 6 8 0 0 24 18:=B 18 0 pahD pahD
lemma pauu: Aug 6 6 8 0 0 28 15:=B 15 0 pzV pzV
lemma pauv: Aug 4 6 8 0 28 0 10:=B 10 0 pzU pzU
lemma pauw: Aug 4 6 8 0 24 0 12:=D 12 0 prk prk
lemma paux: Aug 13 14 22 3 155 132 0:=let a:=B 0 1 pajQ pMJ;let b:=C 31 2 pasG a;let c:=L 0 0 paur paur;let d:=C 35 0 palh c;let e:=B 63 0 b d;let f:=B 1 0 pRd pKu;let g:=C 0 0 paus pOE;let h:=D 37 1 f g;let i:=B 0 0 paut pauu;let j:=D 6 0 pafb pasJ;let k:=D 1 0 pre j;let l:=D 0 0 pauv pauw;let m:=X 52 0 0 k l;let n:=B 52 0 i m;let o:=B 69 0 h n;B 0 1 e o
lemma pauy: Aug 4 5 11 0 26 21 1:=G 1 0 pnz pns
lemma pauz: Aug 4 7 11 1 37 20 0:=C 0 0 psf pOD
lemma pauA: Aug 6 10 11 1 54 30 1:=B 1 1 pHm paun
lemma pauB: Aug 6 6 10 0 0 30 18:=B 18 0 pakH pakH
lemma pauC: Aug 12 14 22 4 141 130 0:=let a:=D 20 1 pauy pauz;let b:=B 54 0 pauA pIC;let c:=B 62 1 a b;let d:=D 24 0 patz patz;let e:=B 68 2 d patm;B 0 2 c e
lemma pauD: Aug 5 6 6 1 15 3 12:=E 3 0 pagO paeO
lemma pauE: Aug 5 6 8 0 20 2 16:=B 16 0 pns pns
lemma pauF: Aug 6 6 8 1 2 19 18:=A 18 0 pLh patn
lemma pauG: Aug 11 13 22 11 125 99 0:=let a:=G 7 2 plm pvL;let b:=A 11 1 pajy pauD;let c:=F 2 2 a b;let d:=A 6 0 pxi pnc;let e:=C 18 1 d prW;let f:=C 19 1 pauE pauF;let g:=E 3 1 e f;let h:=B 55 2 c g;let i:=A 11 1 pqi pahd;let j:=X 3 0 0 pxN paln;let k:=A 18 0 panV j;let l:=E 3 2 i k;let m:=C 10 0 pmx poA;let n:=D 13 1 m ppR;let o:=B 28 0 pAo pAp;let p:=E 3 0 n o;let q:=B 44 1 l p;B 0 5 h q
lemma pauH: Aug 3 4 6 0 0 0 12:=D 12 0 paqy paqy
lemma pauI: Aug 3 4 4 0 16 0 0:=E 0 0 poR poR
lemma pauJ: Aug 4 4 6 0 0 0 16:=B 16 0 pauI pauI
lemma pauK: Aug 4 4 4 0 0 0 16:=X 0 0 0 pud pud
lemma pauL: Aug 9 13 14 1 0 104 18:=let a:=E 0 0 pauH pauH;let b:=E 9 0 pUz puf;let c:=B 0 0 a b;let d:=D 0 0 pauJ pauJ;let e:=B 9 0 puf puf;let f:=B 0 0 d e;let g:=C 9 0 c f;let h:=B 0 0 paff paff;let i:=C 0 0 h paph;let j:=D 0 0 pauK pauK;let k:=B 6 0 pue pue;let l:=C 0 0 j k;let m:=D 6 0 i l;let n:=X 104 1 0 pSJ m;E 104 1 g n
lemma pauM: Aug 3 6 6 0 24 0 6:=E 0 0 pwr pwr
lemma pauN: Aug 3 3 6 0 6 12 0:=B 0 0 pkP pkP
lemma pauO: Aug 2 6 6 0 24 0 4:=Y 0 0 0 pakl pakl
lemma pauP: Aug 4 13 13 0 117 1 15:=let a:=Z 0 0 0 pamO pamO;let b:=Y 0 0 0 a pakl;let c:=Z 0 0 0 pamO (V pde);let d:=D 2 0 c pNc;let e:=Z 2 0 0 b d;let f:=D 0 0 pakl pEQ;let g:=G 5 0 f plP;let h:=Y 1 0 0 e g;let i:=D 0 0 pde pde;let j:=D 0 0 plC plC;let k:=D 4 0 i j;let l:=Z 4 0 0 pauO k;let m:=D 2 0 plO plO;let n:=D 0 0 pakl m;let o:=G 2 0 plO pgV;let p:=Y 0 0 0 plJ o;let q:=G 4 0 n p;let r:=Y 0 0 0 l q;X 117 0 0 h r
lemma pauQ: Aug 4 6 6 0 24 0 8:=E 0 0 pvD pvD
lemma pauR: Aug 4 4 4 0 0 4 12:=X 0 0 0 pud pkn
lemma pauS: Aug 7 13 13 0 117 0 28:=let a:=B 24 0 pauM pauQ;let b:=D 12 0 pauN pakm;let c:=C 16 0 pasJ pnh;let d:=E 14 0 b c;let e:=D 14 0 a d;let f:=D 12 0 pwr pvD;let g:=B 4 0 peZ peZ;let h:=C 18 0 patW g;let i:=E 0 0 f h;let j:=Z 6 0 0 pkP pfQ;let k:=Y 7 0 0 j prg;let l:=G 9 0 ppZ peZ;let m:=A 12 0 poS pauR;let n:=F 7 0 l m;let o:=X 0 0 0 k n;let p:=C 14 0 i o;E 0 0 e p
lemma pauT: Aug 6 7 11 1 36 32 0:=let a:=E 27 0 pIX paaj;A 0 0 pKt a
lemma pauU: Aug 11 12 14 3 3 69 63:=let a:=B 35 1 pauT pauT;B 63 1 a patl
lemma pauV: Aug 6 8 11 0 44 33 0:=B 0 0 paag paut
lemma pauW: Aug 7 8 11 1 43 35 1:=B 1 0 pajQ pasM
lemma pauX: Aug 11 13 14 5 5 67 64:=let a:=C 24 2 pakY pasZ;let b:=B 43 1 pauV pauW;B 64 1 a b
lemma pauY: Aug 22 25 27 28 0 252 242:=let a:=C 6 0 pauN pasJ;let b:=Z 6 0 0 pauM a;let c:=C 0 0 pwr patW;let d:=A 3 0 ppZ poS;let e:=F 0 0 prP d;let f:=G 6 0 c e;let g:=Y 0 0 0 b f;let h:=X 117 0 0 g pauP;let i:=B 117 0 h pauS;let j:=B 0 0 pauL i;let k:=C 124 1 pauG j;let l:=B 0 3 pauU pauU;let m:=B 0 5 pauX pauX;let n:=B 128 10 l m;B 242 16 k n
lemma pauZ: Aug 22 49 54 135 0 405 403:=let a:=D 20 0 pzm pzm;let b:=B 1 1 a paum;let c:=B 48 1 paul b;let d:=D 0 2 c pauq;let e:=C 128 3 d paux;let f:=B 137 4 pauC pauC;let g:=B 253 8 e f;let h:=D 237 28 g pauY;D 403 43 pauk h
lemma pava: Aug 13 22 25 13 267 0 117:=B 117 13 pasD patC
lemma pavb: Aug 3 5 9 0 27 0 6:=G 6 0 pru pml
lemma pavc: Aug 3 9 9 0 45 0 12:=Y 0 0 0 pakU pavb
lemma pavd: Aug 7 9 11 1 53 33 0:=let a:=X 45 0 0 pavc pZX;C 0 0 pati a
lemma pave: Aug 14 22 25 14 266 0 126:=let a:=D 0 1 psx pahV;let b:=C 31 1 a pavd;let c:=C 31 2 paub patX;let d:=B 71 2 b c;let e:=D 32 1 pakN pauT;let f:=B 12 0 paki paki;let g:=B 8 0 pacg paiH;let h:=B 21 0 pajM g;let i:=B 5 1 f h;let j:=B 39 1 patK i;let k:=B 68 1 e j;let l:=B 0 2 d k;B 126 7 pasP l
lemma pavf: Aug 22 107 195 1070 0 1070 0:=let a:=D 208 26 pasF pasF;let b:=D 216 27 pasQ pasQ;let c:=D 430 54 a b;let d:=D 265 159 c patH;let e:=D 195 26 patc pasF;let f:=D 210 35 patS patS;let g:=D 391 70 e f;let h:=D 270 135 g pauZ;let i:=D 529 270 d h;let j:=B 254 13 pava pava;let k:=D 208 26 pasF j;let l:=B 253 14 pava pave;let m:=D 216 27 pasQ l;let n:=D 442 54 k m;let o:=D 265 106 patH n;let p:=D 270 135 pauZ pauZ;let q:=D 541 270 o p;D 0 535 i q
lemma pavg: Aug 22 195 214 2140 0 0 0:=D 0 1070 pavf pavf
lemma pavh: M 1 5 8 0 18 0 0 1 0 0 0:=P (by decide)
lemma pavi: M 2 2 1 0 0 0 2 1 1 0 1:=R (by decide)
lemma pavj: M 9 5 8 0 18 0 20 1 0 0 0:=let a:=K 2 0 0 panz pavi;let b:=K 2 0 0 a (N 1 1 0 2 (U pk));let c:=K 2 0 0 pwX (N 1 3 0 2 (U pk));let d:=I 2 0 0 b c;let e:=J 0 0 0 d (N 1 1 2 0 (U pmg));let f:=K 10 0 0 e (N 1 1 0 4 (V pmF));let g:=K 2 0 0 panI (N 1 5 0 2 (U pk));let h:=K 2 0 0 panL (N 1 7 0 2 (U pk));let i:=I 2 0 0 g h;let j:=J 0 0 0 i (N 1 5 2 0 (U pmg));let k:=K 10 0 0 j (N 1 5 0 4 (V pmF));let l:=I 18 0 0 f k;I 18 0 0 pavh l
lemma pavk: M 1 3 2 0 0 0 0 1 0 5 0:=P (by decide)
lemma pavl: M 1 3 2 0 0 0 0 1 0 8 0:=P (by decide)
lemma pavm: M 1 2 2 0 0 0 0 1 0 0 8:=P (by decide)
lemma pavn: M 9 11 12 3 36 4 56 1 0 0 0:=let a:=I 0 0 0 pavk (N 1 1 5 0 (V peX));let b:=K 6 0 0 a (N 1 0 5 2 (U (V (U pde))));let c:=I 0 0 0 pavl (N 1 1 8 0 (V peX));let d:=K 6 0 0 c (N 1 0 8 2 (U (V (U pde))));let e:=J 0 0 0 b d;let f:=K 12 0 0 e (N 1 0 5 4 (V pakm));let g:=B 27 0 pFE pFE;let h:=I 12 0 0 f (N 1 3 5 0 (U g));let i:=J 0 0 0 pavj h;let j:=I 0 0 0 pavm (N 1 1 0 8 pj);let k:=K 2 0 0 j panU;let l:=I 0 0 0 k (N 1 2 0 8 pL);let m:=J 4 0 0 l (N 1 0 2 8 (U (V pcN)));let n:=I 5 0 0 m (N 1 4 0 8 (U (V (U pUA))));let o:=A 2 2 pOQ paaF;let p:=C 1 2 pJV o;let q:=J 4 0 3 n (N 1 0 5 8 (U (V (U p))));K 56 0 3 i q
lemma pavo: M 2 2 1 0 0 0 2 1 9 0 0:=R (by decide)
lemma pavp: M 2 1 2 0 1 0 0 1 9 1 1:=Q (by decide)
lemma pavq: M 3 2 1 0 0 0 3 1 11 0 0:=R (by decide)
lemma pavr: M 3 1 2 0 1 0 0 1 11 1 1:=Q (by decide)
lemma pavs: M 2 2 1 0 0 0 2 1 14 0 0:=R (by decide)
lemma pavt: M 2 1 2 0 1 0 0 1 14 1 1:=Q (by decide)
lemma pavu: M 3 2 1 0 0 0 3 1 16 0 0:=R (by decide)
lemma pavv: M 3 1 2 0 1 0 0 1 16 1 1:=Q (by decide)
lemma pavw: M 10 5 6 0 8 4 30 1 9 0 0:=let a:=J 0 0 0 (N 1 9 0 1 (U pj)) pavp;let b:=K 2 0 0 pavo a;let c:=J 0 0 0 b (N 1 9 2 0 pbl);let d:=J 0 0 0 (N 1 11 0 1 (U (V pdd))) pavr;let e:=K 3 0 0 pavq d;let f:=J 0 0 0 e (N 1 11 2 0 (U pkP));let g:=I 4 0 0 c f;let h:=K 15 0 0 g (N 1 9 0 3 (U (V (U phJ))));let i:=J 0 0 0 (N 1 14 0 1 (U pj)) pavt;let j:=K 2 0 0 pavs i;let k:=J 0 0 0 j (N 1 14 2 0 pbl);let l:=J 0 0 0 (N 1 16 0 1 (U (V pdd))) pavv;let m:=K 3 0 0 pavu l;let n:=J 0 0 0 m (N 1 16 2 0 (U pkP));let o:=I 4 0 0 k n;let p:=K 15 0 0 o (N 1 14 0 3 (U (V (U phJ))));I 8 0 0 h p
lemma pavx: Aug 6 6 10 0 4 36 12:=B 12 0 pZz pZz
lemma pavy: Aug 5 5 6 0 4 8 15:=B 15 0 phJ phJ
lemma pavz: Aug 5 6 10 3 5 28 5:=let a:=B 13 2 ptE ptF;D 5 3 pavy a
lemma pavA: Aug 4 4 6 1 6 15 0:=B 0 0 pmS ptl
lemma pavB: M 2 2 1 0 0 0 2 1 0 11 0:=R (by decide)
lemma pavC: M 2 2 1 0 0 0 2 1 0 11 1:=R (by decide)
lemma pavD: M 2 1 3 0 1 2 0 1 0 13 0:=Q (by decide)
lemma pavE: M 2 2 1 0 0 1 0 1 0 14 0:=R (by decide)
lemma pavF: M 1 2 2 0 2 0 0 1 0 14 1:=P (by decide)
lemma pavG: Aug 2 3 5 0 6 6 0:=C 0 0 pr pbl
lemma pavH: M 1 3 3 0 3 0 0 1 0 16 0:=P (by decide)
lemma pavI: M 1 3 3 0 3 0 0 1 0 19 0:=P (by decide)
lemma pavJ: M 9 11 6 2 27 7 34 1 0 11 0:=let a:=K 2 0 0 pavC (N 1 0 11 2 (U (V (U pa))));let b:=K 2 0 0 pavB a;let c:=I 1 0 0 b (N 1 2 11 0 pc);let d:=I 2 0 0 pavF (N 1 1 14 1 (V pa));let e:=K 0 0 0 pavE d;let f:=J 2 0 0 pavD e;let g:=I 3 0 0 f (N 1 2 13 0 pbl);let h:=J 2 0 0 c g;let i:=K 8 0 0 h (N 1 0 11 3 (V (U pfR)));let j:=I 11 0 2 i (N 1 4 11 0 (U paba));let k:=I 3 0 0 pavH (N 1 1 16 0 pad);let l:=K 3 0 0 k (N 1 0 16 3 (U (V pbq)));let m:=I 3 0 0 pavI (N 1 1 19 0 pad);let n:=K 3 0 0 m (N 1 0 19 3 (U (V pbq)));let o:=J 2 0 0 l n;let p:=B 16 0 pamJ pamC;let q:=I 16 0 0 o (N 1 3 16 0 (U (V p)));J 7 2 0 j q
lemma pavK: Aug 2 6 9 2 0 7 4:=D 4 1 ppw pnU
lemma pavL: Aug 5 5 6 0 15 15 0:=L 0 0 pZO pZO
lemma pavM: Aug 5 6 10 1 27 1 14:=D 14 1 pavL pajy
lemma pavN: Aug 5 7 10 2 4 30 8:=C 8 1 pahK paus
lemma pavO: Aug 4 6 7 1 28 1 5:=B 5 0 paix pFD
lemma pavP: M 19 11 12 9 60 10 73 1 0 11 0:=let a:=C 0 0 pL pbt;let b:=G 0 0 pM a;let c:=D 0 0 poB pdo;let d:=D 12 0 b c;let e:=A 0 0 poY pkp;let f:=C 2 0 ptm phf;let g:=D 22 0 e f;let h:=X 27 0 0 d g;let i:=C 0 0 pavK h;let j:=K 32 2 2 pavJ (N 1 0 11 6 (V (U i)));let k:=C 1 1 paqH pavM;let l:=E 28 1 pNR pavO;let m:=C 27 1 pavO l;let n:=B 2 2 pavN m;let o:=B 41 4 k n;I 60 4 5 j (N 1 9 11 0 o)
lemma pavQ: M 1 2 2 0 0 0 0 1 0 0 22:=P (by decide)
lemma pavR: M 1 2 2 0 0 0 0 1 0 0 24:=P (by decide)
lemma pavS: M 9 11 8 5 21 3 53 1 0 0 18:=let a:=K 2 0 0 pzs pzu;let b:=I 0 0 0 a (N 1 2 0 18 pK);let c:=J 0 0 0 b (N 1 0 2 18 (U pmg));let d:=I 0 0 0 pavQ (N 1 1 0 22 pj);let e:=I 0 0 0 pavR (N 1 1 0 24 pj);let f:=K 2 0 0 d e;let g:=I 0 0 0 f (N 1 2 0 22 pK);let h:=J 0 0 0 g (N 1 0 2 22 (U pmg));let i:=K 12 0 0 c h;let j:=I 10 0 2 i (N 1 4 0 18 (U pahS));let k:=D 14 1 pavA pavA;let l:=B 16 1 pahB pabJ;let m:=B 11 1 k l;J 3 2 3 j (N 1 0 5 18 (U (V m)))
lemma pavT: Aug 4 6 6 0 9 2 16:=let a:=A 2 0 pd pgY;B 16 0 a pasJ
lemma pavU: Aug 5 5 8 1 1 15 13:=A 13 0 pnP prp
lemma pavV: Aug 5 8 10 1 1 28 15:=D 15 1 pzM pavU
lemma pavW: Aug 4 6 6 0 24 1 7:=X 24 0 0 pauO pOs
lemma pavX: M 19 11 14 10 39 9 117 1 0 0 12:=let a:=I 0 0 0 paot (N 1 2 0 12 pt);let b:=J 0 0 0 a (N 1 0 2 12 (U (V (U pav))));let c:=I 0 0 0 paow (N 1 2 0 14 pK);let d:=J 0 0 0 c (N 1 0 2 14 (U pmg));let e:=K 12 0 0 b d;let f:=I 9 0 0 e (N 1 4 0 12 (U pUB));let g:=X 0 0 3 pGl pGm;let h:=J 0 0 3 f (N 1 0 5 12 (U (V g)));let i:=K 50 3 5 h pavS;let j:=D 9 0 pUB pUB;let k:=B 3 0 pak ppZ;let l:=B 14 0 k pafb;let m:=E 9 0 pyJ l;let n:=C 9 0 pavT m;let o:=B 6 0 j n;let p:=D 15 1 pnh pavA;let q:=B 24 0 pauQ pavW;let r:=C 14 0 p q;let s:=B 0 1 pavV r;let t:=B 67 2 o s;I 39 8 2 i (N 1 9 0 12 t)
lemma pavY: Aug 6 7 9 3 2 18 20:=let a:=B 8 0 pRA paiY;B 20 3 pOA a
lemma pavZ: Aug 5 7 10 0 6 20 18:=D 18 0 phg phg
lemma pawa: Aug 11 14 19 9 10 71 76:=let a:=B 2 3 patB pavY;let b:=B 33 3 pako a;let c:=B 23 0 paiZ paiZ;let d:=B 6 0 pavZ c;let e:=B 38 4 d pajl;B 76 4 b e
lemma pawb: M 2 2 1 0 0 0 2 1 19 0 0:=R (by decide)
lemma pawc: M 2 1 2 0 1 0 0 1 19 1 1:=Q (by decide)
lemma pawd: M 3 2 1 0 0 0 3 1 21 0 0:=R (by decide)
lemma pawe: M 3 1 2 0 1 0 0 1 21 1 1:=Q (by decide)
lemma pawf: M 2 2 1 0 0 0 2 1 24 0 0:=R (by decide)
lemma pawg: M 2 1 2 0 1 0 0 1 24 1 1:=Q (by decide)
lemma pawh: M 3 2 1 0 0 0 3 1 26 0 0:=R (by decide)
lemma pawi: M 3 1 2 0 1 0 0 1 26 1 1:=Q (by decide)
lemma pawj: M 10 5 6 0 9 2 30 1 19 0 0:=let a:=J 0 0 0 (N 1 19 0 1 (U pj)) pawc;let b:=K 2 0 0 pawb a;let c:=J 0 0 0 b (N 1 19 2 0 pbl);let d:=J 0 0 0 (N 1 21 0 1 (U (V pdd))) pawe;let e:=K 3 0 0 pawd d;let f:=J 0 0 0 e (N 1 21 2 0 (U pkP));let g:=I 4 0 0 c f;let h:=K 15 0 0 g (N 1 19 0 3 (U (V (U pll))));let i:=J 0 0 0 (N 1 24 0 1 (U pj)) pawg;let j:=K 2 0 0 pawf i;let k:=J 0 0 0 j (N 1 24 2 0 pbl);let l:=J 0 0 0 (N 1 26 0 1 (U (V pdd))) pawi;let m:=K 3 0 0 pawh l;let n:=J 0 0 0 m (N 1 26 2 0 (U pkP));let o:=I 4 0 0 k n;let p:=K 15 0 0 o (N 1 24 0 3 (U (V (U pll))));I 9 0 0 h p
lemma pawk: Aug 5 6 7 1 17 3 13:=B 13 1 pwL pzy
lemma pawl: Aug 6 7 10 2 6 26 16:=B 16 1 pawk pawk
lemma pawm: M 2 2 1 0 0 0 2 1 29 0 0:=R (by decide)
lemma pawn: M 2 1 2 0 1 0 0 1 29 1 1:=Q (by decide)
lemma pawo: M 3 2 1 0 0 0 3 1 31 0 0:=R (by decide)
lemma pawp: M 3 1 2 0 1 0 0 1 31 1 1:=Q (by decide)
lemma pawq: M 2 2 1 0 0 0 2 1 34 0 0:=R (by decide)
lemma pawr: M 2 1 2 0 1 0 0 1 34 1 1:=Q (by decide)
lemma paws: M 1 2 3 0 2 1 0 1 36 0 0:=P (by decide)
lemma pawt: M 2 2 1 0 1 0 0 1 37 0 0:=R (by decide)
lemma pawu: M 1 2 2 0 1 1 0 1 37 0 1:=P (by decide)
lemma pawv: M 1 2 2 0 1 1 0 1 38 0 1:=P (by decide)
lemma paww: M 10 5 6 0 10 6 25 1 29 0 0:=let a:=J 0 0 0 (N 1 29 0 1 (U pj)) pawn;let b:=K 2 0 0 pawm a;let c:=J 0 0 0 b (N 1 29 2 0 pbl);let d:=J 0 0 0 (N 1 31 0 1 (U (V pdd))) pawp;let e:=K 3 0 0 pawo d;let f:=J 0 0 0 e (N 1 31 2 0 (U pkP));let g:=I 4 0 0 c f;let h:=K 15 0 0 g (N 1 29 0 3 (U (V (U pml))));let i:=J 0 0 0 (N 1 34 0 1 (U pj)) pawr;let j:=K 2 0 0 pawq i;let k:=J 0 0 0 j (N 1 34 2 0 pbl);let l:=I 1 0 0 pawu pawv;let m:=K 0 0 0 pawt l;let n:=I 2 0 0 paws m;let o:=J 3 0 0 n (N 1 36 2 0 pdP);let p:=I 4 0 0 k o;let q:=K 10 0 0 p (N 1 34 0 3 (U (V (U pqS))));I 10 0 0 h q
lemma pawx: Aug 5 7 10 0 4 30 12:=D 12 0 paqF paqF
lemma pawy: Aug 6 7 10 2 2 28 17:=B 17 1 paui paui
lemma pawz: Aug 7 10 11 2 58 29 2:=B 2 2 pawx pawy
lemma pawA: Aug 5 6 10 1 3 21 14:=A 14 1 pmG pOi
lemma pawB: Aug 6 6 10 1 3 27 16:=A 16 0 palr pFR
lemma pawC: Aug 6 10 11 2 48 30 2:=B 2 1 pawA pawB
lemma pawD: Aug 5 7 10 1 5 25 13:=D 13 1 pzL paiN
lemma pawE: Aug 6 7 10 2 4 22 20:=C 20 1 pajM pauf
lemma pawF: Aug 7 10 11 3 47 33 3:=B 3 2 pawD pawE
lemma pawG: Aug 10 11 13 5 63 5 45:=B 45 3 pawC pawF
lemma pawH: M 20 22 13 20 101 0 200 1 19 0 0:=let a:=J 1 0 1 pawj (N 1 19 5 0 (U (V paun)));let b:=C 3 0 pabS pui;let c:=B 4 0 pRy pue;let d:=B 21 2 b c;let e:=C 7 2 pacF d;let f:=B 4 2 e pawl;let g:=K 55 1 4 a (N 1 19 0 6 (V (U f)));let h:=B 9 3 pZz panh;let i:=J 3 0 3 paww (N 1 29 5 0 (U (V h)));let j:=K 55 3 2 i (N 1 29 0 6 (V (U pawz)));let k:=I 43 5 5 g j;let l:=B 58 5 pawG pawG;J 0 10 10 k (N 1 19 11 0 (U (V l)))
lemma pawI: Aug 5 7 10 2 3 25 12:=D 12 2 pzL pahz
lemma pawJ: Aug 6 7 10 3 2 25 17:=let a:=B 7 2 prh puN;C 17 0 a pwt
lemma pawK: Aug 7 10 11 5 50 29 0:=B 0 3 pawI pawJ
lemma pawL: Aug 5 6 10 1 5 21 13:=A 13 1 pqG pZD
lemma pawM: Aug 6 6 10 2 4 21 17:=let a:=B 6 2 pakm pahn;A 17 0 a patn
lemma pawN: Aug 6 10 11 3 42 30 3:=B 3 2 pawL pawM
lemma pawO: Aug 5 7 10 1 10 20 14:=D 14 1 pEr pxu
lemma pawP: Aug 11 13 20 11 11 89 56:=let a:=B 50 5 pIC pawK;let b:=B 8 1 pSr pado;let c:=B 17 1 paui b;let d:=B 8 2 pawO c;let e:=B 39 3 pawN d;B 56 6 a e
lemma pawQ: Aug 6 6 10 0 0 35 15:=C 15 0 pzV pIA
lemma pawR: Aug 6 10 11 0 65 27 0:=B 0 0 psk pawQ
lemma pawS: Aug 6 6 7 0 1 13 24:=B 24 0 pauM pavW
lemma pawT: Aug 7 10 11 5 60 22 0:=let a:=C 10 0 pacs pawS;B 0 3 pawI a
lemma pawU: Aug 5 6 10 1 5 26 10:=D 10 1 pmm pWc
lemma pawV: Aug 6 6 10 2 4 26 14:=B 14 1 pajI pajI
lemma pawW: Aug 6 10 11 3 52 24 3:=B 3 2 pawU pawV
lemma pawX: Aug 5 6 7 1 11 1 19:=let a:=B 0 0 pkX pkX;B 19 1 a paiy
lemma pawY: Aug 13 20 22 22 198 99 0:=let a:=B 60 5 pawR pawT;let b:=B 10 1 pawX pahJ;let c:=B 8 2 pawO b;let d:=B 49 3 pawW c;let e:=B 43 6 a d;B 0 11 pawP e
lemma pawZ: M 39 22 26 80 162 0 347 1 0 0 0:=let a:=J 4 0 0 pavw (N 1 9 5 0 (U (V pavx)));let b:=B 13 1 pafb pacr;let c:=G 1 1 pl pV;let d:=B 4 1 c pavA;let e:=B 18 3 pNl d;let f:=C 7 3 b e;let g:=B 1 4 pavz f;let h:=K 59 0 7 a (N 1 9 0 6 (V (U g)));let i:=I 29 3 7 pavn h;let j:=J 0 10 9 i pavP;let k:=J 0 10 9 pavX (N 1 0 11 12 (U (V pawa)));let l:=K 169 19 19 j k;let m:=K 178 20 22 pawH (N 1 19 0 13 (V (U pawY)));I 162 38 42 l m
lemma paxa: M 1 2 3 0 0 0 0 1 0 0 26:=P (by decide)
lemma paxb: M 1 2 3 0 0 0 0 1 0 0 29:=P (by decide)
lemma paxc: Aug 6 6 9 0 0 27 18:=B 18 0 pahD pakH
lemma paxd: Aug 6 7 9 0 0 27 21:=B 21 0 prl pali
lemma paxe: M 9 11 13 0 78 0 43 1 0 0 26:=let a:=I 0 0 0 paxa (N 1 1 0 26 pu);let b:=J 0 0 0 a (N 1 0 2 26 (U (V paqg)));let c:=I 0 0 0 paxb (N 1 1 0 29 pu);let d:=J 0 0 0 c (N 1 0 2 29 (U (V paqg)));let e:=K 4 0 0 b d;let f:=I 18 0 0 e (N 1 3 0 26 (U (V pJh)));let g:=J 0 0 0 f (N 1 0 5 26 (U (V paxc)));let h:=J 0 0 0 pzI (N 1 0 2 32 pamO);let i:=I 9 0 0 h (N 1 2 0 32 (V (U plw)));let j:=B 0 0 peX peX;let k:=J 0 0 0 pEm (N 1 0 2 35 j);let l:=I 12 0 0 k (N 1 2 0 35 (V pru));let m:=K 8 0 0 i l;let n:=I 21 0 0 m (N 1 5 0 32 pss);let o:=J 0 0 0 n (N 1 0 5 32 (U (V paxd)));K 43 0 0 g o
lemma paxf: Aug 6 6 10 0 0 25 21:=A 21 0 pIz pIA
lemma paxg: Aug 6 7 10 0 0 30 21:=B 21 0 pali pali
lemma paxh: Aug 7 10 11 0 50 42 0:=let a:=D 21 0 pOm pOm;B 0 0 a paxg
lemma paxi: Aug 10 11 13 0 78 0 50:=let a:=B 0 0 paal paxf;B 50 0 a paxh
lemma paxj: Aug 7 9 11 0 54 35 0:=let a:=C 14 0 pajF pzL;B 0 0 a paxd
lemma paxk: Aug 6 10 11 0 60 30 0:=B 0 0 paal pawQ
lemma paxl: Aug 7 10 11 0 60 35 0:=let a:=D 14 0 pzL pzL;B 0 0 a paxg
lemma paxm: Aug 10 11 13 0 65 0 60:=B 60 0 paxk paxl
lemma paxn: Aug 11 13 19 0 0 114 65:=let a:=C 12 0 prv psj;let b:=B 0 0 a paxc;let c:=B 54 0 b paxj;B 65 0 c paxm
lemma paxo: M 2 2 1 0 0 0 2 1 0 0 41:=R (by decide)
lemma paxp: M 1 2 2 0 0 0 0 1 0 0 42:=P (by decide)
lemma paxq: M 1 2 2 0 0 0 0 1 0 0 44:=P (by decide)
lemma paxr: M 1 2 2 0 0 0 0 1 0 0 46:=P (by decide)
lemma paxs: M 1 2 2 0 0 0 0 1 0 0 48:=P (by decide)
lemma paxt: M 1 2 3 0 0 0 0 1 0 0 50:=P (by decide)
lemma paxu: M 9 11 14 4 45 5 55 1 0 0 39:=let a:=I 0 0 0 pEo (N 1 2 0 39 pt);let b:=I 0 0 0 paxp (N 1 1 0 42 pj);let c:=K 2 0 0 paxo b;let d:=I 0 0 0 c (N 1 2 0 41 pu);let e:=K 6 0 0 a d;let f:=J 0 0 0 e (N 1 0 2 39 (U plE));let g:=I 5 0 0 f (N 1 4 0 39 psX);let h:=B 8 0 pafB paku;let i:=J 5 0 1 g (N 1 0 5 39 (U (V (U h))));let j:=I 0 0 0 paxq (N 1 1 0 44 pt);let k:=I 0 0 0 paxr (N 1 1 0 46 pt);let l:=K 4 0 0 j k;let m:=J 0 0 0 l (N 1 0 2 44 (U plD));let n:=I 0 0 0 paxs (N 1 1 0 48 pt);let o:=I 0 0 0 paxt (N 1 1 0 50 pu);let p:=K 4 0 0 n o;let q:=J 0 0 0 p (N 1 0 2 48 (U pkX));let r:=K 7 0 0 m q;let s:=I 15 0 3 r (N 1 3 0 44 (U paei));let t:=X 3 0 0 pvH pRc;let u:=J 0 3 0 s (N 1 0 5 44 (U t));K 55 1 3 i u
lemma paxv: Aug 4 6 7 0 13 3 14:=let a:=B 2 0 paN pcQ;C 14 0 pafb a
lemma paxw: M 19 22 27 19 258 0 188 1 0 0 26:=let a:=I 78 0 0 paxe (N 1 9 0 26 paxi);let b:=J 0 0 0 a (N 1 0 11 26 (U (V paxn)));let c:=C 13 0 paxv pawS;let d:=B 4 0 pawx c;let e:=D 10 3 pvj ptM;let f:=L 12 0 pgW pgY;let g:=C 2 0 paN f;let h:=C 16 0 pasJ g;let i:=C 8 3 h pasj;let j:=B 0 3 e i;let k:=B 62 6 d j;let l:=I 39 4 6 paxu (N 1 9 0 39 k);let m:=J 0 10 9 l (N 1 0 11 39 (U (V pawa)));K 188 0 19 b m
lemma paxx: Aug 6 9 11 2 43 32 0:=C 0 0 pavK pzX
lemma paxy: Aug 6 7 9 0 3 27 19:=C 19 0 pQZ pBm
lemma paxz: Aug 2 11 11 0 55 1 11:=let a:=G 1 0 pdJ pDV;let b:=D 0 0 plv pnV;D 11 0 a b
lemma paxA: Aug 3 11 11 0 55 1 17:=X 55 0 0 pIr paxz
lemma paxB: Aug 7 9 11 3 51 29 0:=let a:=C 10 2 prZ patv;B 0 0 a paxy
lemma paxC: Aug 2 11 11 0 66 1 9:=let a:=G 1 0 pfF pDV;let b:=D 4 0 ppI ppI;let c:=D 0 0 b pIy;D 9 0 a c
lemma paxD: Aug 3 11 11 0 66 1 14:=X 66 0 0 pIg paxC
lemma paxE: Aug 13 20 22 10 210 123 0:=let a:=C 17 2 pzk patF;let b:=B 0 0 a paxy;let c:=B 40 3 paxx b;let d:=X 55 0 0 paxA paxA;let e:=B 55 0 d pID;let f:=C 68 0 c e;let g:=C 0 0 pavK pAw;let h:=B 49 3 g paxB;let i:=X 66 0 0 paxD pIl;let j:=B 66 0 pIm i;let k:=C 55 0 h j;B 0 5 f k
lemma paxF: Aug 11 14 20 5 5 105 67:=let a:=B 42 1 pauW pauW;C 67 3 a pauU
lemma paxG: Aug 20 22 27 20 257 0 200:=let a:=B 0 5 paxF paxF;B 200 10 paxE a
lemma paxH: M 2 2 1 0 0 0 2 1 39 0 0:=R (by decide)
lemma paxI: M 2 1 2 0 1 0 0 1 39 1 1:=Q (by decide)
lemma paxJ: M 2 2 1 0 0 0 2 1 41 0 0:=R (by decide)
lemma paxK: M 2 1 2 0 1 0 0 1 41 1 1:=Q (by decide)
lemma paxL: M 2 2 1 0 0 0 2 1 43 0 0:=R (by decide)
lemma paxM: M 2 1 2 0 1 0 0 1 43 1 1:=Q (by decide)
lemma paxN: M 1 2 3 0 2 1 0 1 45 0 0:=P (by decide)
lemma paxO: M 2 2 1 0 1 0 0 1 46 0 0:=R (by decide)
lemma paxP: M 1 2 2 0 1 1 0 1 46 0 1:=P (by decide)
lemma paxQ: M 1 2 2 0 1 1 0 1 47 0 1:=P (by decide)
lemma paxR: M 9 5 6 0 10 6 22 1 39 0 0:=let a:=J 0 0 0 (N 1 39 0 1 (U pj)) paxI;let b:=K 2 0 0 paxH a;let c:=J 0 0 0 (N 1 41 0 1 (U pj)) paxK;let d:=K 2 0 0 paxJ c;let e:=I 1 0 0 b d;let f:=J 0 0 0 e (N 1 39 2 0 (U (V plD)));let g:=K 12 0 0 f (N 1 39 0 3 (V (U pru)));let h:=J 0 0 0 (N 1 43 0 1 (U pj)) paxM;let i:=K 2 0 0 paxL h;let j:=J 0 0 0 i (N 1 43 2 0 pbl);let k:=I 1 0 0 paxP paxQ;let l:=K 0 0 0 paxO k;let m:=I 2 0 0 paxN l;let n:=J 3 0 0 m (N 1 45 2 0 pdP);let o:=I 4 0 0 j n;let p:=K 10 0 0 o (N 1 43 0 3 (U (V (U pqS))));I 10 0 0 g p
lemma paxS: Aug 5 6 6 2 12 2 13:=B 13 1 pkV pkV
lemma paxT: Aug 6 6 9 3 3 25 11:=B 11 2 paex paxS
lemma paxU: Aug 6 6 6 0 3 16 17:=E 16 0 pkS pasB
lemma paxV: Aug 6 9 11 2 48 25 3:=let a:=C 16 0 pasB paxU;B 3 0 prA a
lemma paxW: M 2 2 1 0 0 0 2 1 48 0 0:=R (by decide)
lemma paxX: M 2 1 2 0 1 0 0 1 48 1 1:=Q (by decide)
lemma paxY: M 3 2 1 0 0 0 3 1 50 0 0:=R (by decide)
lemma paxZ: M 3 1 2 0 1 0 0 1 50 1 1:=Q (by decide)
lemma paya: M 2 2 1 0 0 0 2 1 53 0 0:=R (by decide)
lemma payb: M 2 1 2 0 1 0 0 1 53 1 1:=Q (by decide)
lemma payc: M 3 1 2 0 1 0 0 1 55 1 1:=Q (by decide)
lemma payd: M 10 5 6 0 14 4 20 1 48 0 0:=let a:=J 0 0 0 (N 1 48 0 1 (U pj)) paxX;let b:=K 2 0 0 paxW a;let c:=J 0 0 0 b (N 1 48 2 0 pde);let d:=J 0 0 0 (N 1 50 0 1 (U (V pdd))) paxZ;let e:=K 3 0 0 paxY d;let f:=J 0 0 0 e (N 1 50 2 0 (U (V pkP)));let g:=I 7 0 0 c f;let h:=K 10 0 0 g (N 1 48 0 3 (U (V (U pkj))));let i:=J 0 0 0 (N 1 53 0 1 (U pj)) payb;let j:=K 2 0 0 paya i;let k:=J 0 0 0 j (N 1 53 2 0 pde);let l:=J 0 0 0 (N 1 55 0 1 (U (V pdd))) payc;let m:=K 3 0 0 pIP l;let n:=J 0 0 0 m (N 1 55 2 0 (U (V pkP)));let o:=I 7 0 0 k n;let p:=K 10 0 0 o (N 1 53 0 3 (U (V (U pkj))));I 14 0 0 h p
lemma paye: Aug 6 6 10 4 4 26 10:=B 10 2 paxS paxS
lemma payf: Aug 5 6 9 0 21 26 1:=let a:=D 6 0 pavG pavG;let b:=D 0 0 pIS a;let c:=C 1 0 pkQ pkS;X 21 0 0 b c
lemma payg: Aug 6 6 9 3 1 27 11:=let a:=B 14 0 pEx pns;B 11 2 paji a
lemma payh: Aug 5 6 10 1 13 21 9:=D 9 1 palK pVT
lemma payi: Aug 5 6 6 1 9 6 14:=B 14 1 pqb pkV
lemma payj: Aug 6 6 10 2 2 28 14:=B 14 1 pkZ pkZ
lemma payk: Aug 6 10 11 3 49 28 1:=B 1 2 pawA payj
lemma payl: M 19 22 12 23 79 0 192 1 39 0 0:=let a:=J 3 0 3 paxR (N 1 39 5 0 (U (V paxT)));let b:=K 45 3 2 a (N 1 39 0 6 (V (U paxV)));let c:=J 4 0 0 payd (N 1 48 5 0 (U (V pavx)));let d:=D 8 2 pWc pnQ;let e:=B 1 4 d paye;let f:=K 49 0 7 c (N 1 48 0 6 (V (U e)));let g:=I 39 5 7 b f;let h:=C 0 0 poZ prv;let i:=B 21 0 h payf;let j:=C 0 0 pakT i;let k:=B 0 3 prC payg;let l:=B 52 4 j k;let m:=B 8 1 payi payi;let n:=B 11 2 payh m;let o:=B 46 3 n payk;let p:=B 40 6 l o;J 0 12 11 g (N 1 39 11 0 (U (V p)))
lemma paym: Aug 7 9 11 2 45 34 2:=B 2 0 pTZ pafd
lemma payn: Aug 6 8 10 1 1 29 22:=let a:=B 18 0 pahD ppx;C 22 0 paeE a
lemma payo: Aug 4 5 9 0 25 16 0:=C 0 0 poA pzJ
lemma payp: Aug 14 19 22 11 204 127 0:=let a:=D 9 0 pkU pnr;let b:=D 2 0 pse a;let c:=E 36 1 b pauT;let d:=B 44 2 c paym;let e:=B 1 1 pHn payn;let f:=B 53 1 pauA e;let g:=B 68 2 d f;let h:=B 49 3 patX paxB;let i:=A 11 0 paiY patr;let j:=C 5 0 paar i;let k:=Y 5 0 0 pfG pmk;let l:=G 5 0 pnB k;let m:=G 4 1 pnB plG;let n:=D 8 1 l m;let o:=C 25 0 payo paao;let p:=B 36 0 o pQw;let q:=B 0 0 n p;let r:=B 58 1 j q;let s:=B 59 1 h r;B 0 6 g s
lemma payq: M 2 2 1 0 0 0 2 1 58 0 0:=R (by decide)
lemma payr: M 2 1 2 0 1 0 0 1 58 1 1:=Q (by decide)
lemma pays: M 3 2 1 0 0 0 3 1 60 0 0:=R (by decide)
lemma payt: M 3 1 2 0 1 0 0 1 60 1 1:=Q (by decide)
lemma payu: M 2 2 1 0 0 0 2 1 63 0 0:=R (by decide)
lemma payv: M 2 2 1 0 0 0 2 1 63 0 1:=R (by decide)
lemma payw: M 1 2 3 0 2 1 0 1 65 0 0:=P (by decide)
lemma payx: M 2 2 1 0 1 0 0 1 66 0 0:=R (by decide)
lemma payy: M 1 2 2 0 1 1 0 1 66 0 1:=P (by decide)
lemma payz: M 1 2 2 0 1 1 0 1 67 0 1:=P (by decide)
lemma payA: M 10 5 6 2 14 6 12 1 58 0 0:=let a:=J 0 0 0 (N 1 58 0 1 (U pj)) payr;let b:=K 2 0 0 payq a;let c:=J 0 0 0 b (N 1 58 2 0 pde);let d:=J 0 0 0 (N 1 60 0 1 (U (V pdd))) payt;let e:=K 3 0 0 pays d;let f:=J 0 0 0 e (N 1 60 2 0 (U (V pkP)));let g:=I 7 0 0 c f;let h:=K 10 0 0 g (N 1 58 0 3 (U (V (U pajf))));let i:=K 1 0 1 payv (N 1 63 0 2 (V (U ph)));let j:=K 1 0 1 payu i;let k:=J 0 1 0 j (N 1 63 2 0 pca);let l:=I 1 0 0 payy payz;let m:=K 0 0 0 payx l;let n:=I 2 0 0 payw m;let o:=J 3 0 0 n (N 1 65 2 0 (U (V (U pbq))));let p:=I 6 1 0 k o;let q:=K 2 1 1 p (N 1 63 0 3 (U (V (U ppm))));I 14 0 2 h q
lemma payB: M 2 1 2 0 1 0 0 1 68 1 1:=Q (by decide)
lemma payC: M 3 2 1 0 0 0 3 1 70 0 0:=R (by decide)
lemma payD: M 3 1 2 0 1 0 0 1 70 1 1:=Q (by decide)
lemma payE: M 2 2 1 0 0 0 2 1 73 0 0:=R (by decide)
lemma payF: M 2 1 2 0 1 0 0 1 73 1 1:=Q (by decide)
lemma payG: M 3 2 1 0 0 0 3 1 75 0 0:=R (by decide)
lemma payH: M 3 1 2 0 1 0 0 1 75 1 1:=Q (by decide)
lemma payI: M 10 5 6 0 10 0 30 1 68 0 0:=let a:=J 0 0 0 (N 1 68 0 1 (U pj)) payB;let b:=K 2 0 0 pJn a;let c:=J 0 0 0 b (N 1 68 2 0 pbl);let d:=J 0 0 0 (N 1 70 0 1 (U (V pdd))) payD;let e:=K 3 0 0 payC d;let f:=J 0 0 0 e (N 1 70 2 0 (U pkP));let g:=I 4 0 0 c f;let h:=K 15 0 0 g (N 1 68 0 3 (U (V (U pml))));let i:=J 0 0 0 (N 1 73 0 1 (U pj)) payF;let j:=K 2 0 0 payE i;let k:=J 0 0 0 j (N 1 73 2 0 pbl);let l:=J 0 0 0 (N 1 75 0 1 (U (V pdd))) payH;let m:=K 3 0 0 payG l;let n:=J 0 0 0 m (N 1 75 2 0 (U pkP));let o:=I 4 0 0 k n;let p:=K 15 0 0 o (N 1 73 0 3 (U (V (U pml))));I 10 0 0 h p
lemma payJ: M 39 22 26 78 162 0 357 1 39 0 0:=let a:=K 181 23 11 payl (N 1 39 0 12 (V (U payp)));let b:=B 12 1 pzd pacr;let c:=C 5 0 b paoN;let d:=J 4 2 2 payA (N 1 58 5 0 (U (V c)));let e:=C 12 1 paxv parK;let f:=B 7 1 paiX e;let g:=K 49 4 2 d (N 1 58 0 6 (V (U f)));let h:=J 0 0 0 payI (N 1 68 5 0 (U (V pawQ)));let i:=K 60 0 5 h (N 1 68 0 6 (V (U pawT)));let j:=I 41 6 5 g i;let k:=J 0 11 11 j (N 1 58 11 0 (U (V pawP)));let l:=K 176 22 22 k (N 1 58 0 13 (V (U pawY)));I 162 34 44 a l
lemma payK: Aug 9 11 12 1 65 3 45:=let a:=G 4 1 plu pon;let b:=A 20 0 a pwh;let c:=D 25 0 pvF pvF;E 3 0 b c
lemma payL: Aug 10 11 12 0 66 0 55:=B 55 0 pIC pIC
lemma payM: Aug 6 9 11 1 53 28 0:=let a:=X 45 0 0 pAr pZW;let b:=X 45 0 0 pavc a;C 0 0 pakT b
lemma payN: Aug 10 11 12 1 57 1 59:=B 59 1 paxk pauo
lemma payO: Aug 6 9 11 1 47 32 0:=let a:=B 27 0 paaj pIY;C 0 0 pakT a
lemma payP: Aug 6 11 19 1 102 0 32:=D 32 0 payO pIC
lemma payQ: Aug 2 4 8 0 0 8 4:=Z 4 0 0 pkn pkn
lemma payR: Aug 6 6 10 0 2 33 15:=C 15 0 pId pRd
lemma payS: Aug 9 10 11 2 56 43 0:=B 0 0 pHh pKb
lemma payT: Aug 15 19 22 5 210 150 0:=let a:=D 9 0 prd pkY;let b:=D 0 0 pavb a;let c:=D 9 0 poo pmu;let d:=D 3 0 pwg c;let e:=D 15 0 b d;let f:=X 102 0 1 e payP;let g:=E 101 1 payP f;let h:=D 7 1 payQ paad;let i:=A 0 0 poY pmF;let j:=C 16 0 i payo;let k:=X 45 0 0 j pZX;let l:=C 0 0 h k;let m:=B 53 1 paxj l;let n:=B 2 0 pHm payR;let o:=B 56 2 n payS;let p:=B 71 2 m o;B 0 3 g p
lemma payU: Aug 6 6 10 1 5 30 13:=let a:=C 6 0 paQ phr;let b:=C 13 0 pnY a;let c:=X 3 0 0 pxN b;C 13 0 paev c
lemma payV: Aug 6 10 11 2 51 26 4:=B 4 1 pawL payU
lemma payW: Aug 6 7 10 2 1 26 19:=B 19 2 pali paiV
lemma payX: Aug 7 10 11 2 51 35 1:=B 1 2 pwA payW
lemma payY: Aug 10 11 13 4 61 5 49:=B 49 2 payV payX
lemma payZ: Aug 6 6 10 0 2 28 18:=B 18 0 pob pob
lemma paza: Aug 5 6 11 1 32 25 0:=A 0 0 pnU pIY
lemma pazb: Aug 5 10 11 1 53 25 1:=F 25 1 pauy paza
lemma pazc: Aug 5 8 10 1 1 23 19:=C 19 1 ppM ppe
lemma pazd: Aug 10 14 20 4 5 93 64:=let a:=L 0 0 pzK pzK;let b:=D 25 0 paeU a;let c:=B 1 0 pIo paap;let d:=G 9 1 poA plg;let e:=C 2 0 d pvP;let f:=B 42 1 c e;let g:=B 47 1 b f;let h:=D 0 1 pnY pAT;let i:=C 27 1 h paeM;let j:=D 5 0 pEa pnf;let k:=D 1 0 ppD j;let l:=D 7 1 payQ pKy;let m:=B 0 0 l pEe;let n:=B 38 1 k m;let o:=B 46 1 i n;D 64 3 g o
lemma paze: Aug 5 6 8 0 24 0 15:=B 15 0 pakq pakq
lemma pazf: Aug 12 14 20 5 4 118 72:=let a:=B 2 0 payZ payR;let b:=B 23 1 paze pajz;let c:=D 14 0 pzU pzU;let d:=C 19 1 c pauF;let e:=B 1 1 b d;let f:=B 59 2 a e;let g:=Z 10 0 0 poC poC;let h:=G 8 1 pld pof;let i:=D 19 1 g h;let j:=B 0 0 poY pqY;let k:=C 14 0 j pKz;let l:=C 0 0 ppw pId;let m:=B 0 0 pKs pRd;let n:=B 19 1 l m;let o:=B 41 2 k n;let p:=L 0 2 i o;let q:=C 59 3 pQi p;B 72 3 f q
lemma pazg: Aug 22 27 39 27 0 408 252:=let a:=B 65 0 payK payL;let b:=B 52 1 payM payM;let c:=B 55 1 b payN;let d:=B 0 3 a c;let e:=B 206 5 d payT;let f:=B 61 4 paxm payY;let g:=B 2 0 pHm payZ;let h:=B 51 2 g payX;let i:=B 0 1 pazc payn;let j:=B 51 2 pazb i;let k:=B 64 3 h j;let l:=B 0 5 f k;let m:=B 0 5 pazd pazf;let n:=B 202 9 l m;B 252 18 e n
lemma pazh: M 1 2 3 0 0 0 0 1 0 0 53:=P (by decide)
lemma pazi: M 1 2 3 0 0 0 0 1 0 0 56:=P (by decide)
lemma pazj: Aug 5 6 6 1 9 3 17:=B 17 1 pzb pacu
lemma pazk: M 1 2 3 0 0 0 0 1 0 0 59:=P (by decide)
lemma pazl: M 1 2 2 0 0 0 0 1 0 0 62:=P (by decide)
lemma pazm: M 1 2 2 0 0 0 0 1 0 0 64:=P (by decide)
lemma pazn: Aug 6 7 8 0 0 24 21:=B 21 0 prl prl
lemma pazo: M 8 11 13 1 56 5 45 1 0 0 53:=let a:=I 0 0 0 pazh (N 1 1 0 53 pu);let b:=J 0 0 0 a (N 1 0 2 53 (U (V pkP)));let c:=I 0 0 0 pazi (N 1 1 0 56 pu);let d:=J 0 0 0 c (N 1 0 2 56 (U (V pkP)));let e:=K 7 0 0 b d;let f:=I 12 0 0 e (N 1 3 0 53 (U pEq));let g:=B 9 1 pOr pazj;let h:=J 5 0 1 f (N 1 0 5 53 (U (V g)));let i:=I 0 0 0 pazk (N 1 1 0 59 pu);let j:=J 0 0 0 i (N 1 0 2 59 (U (V pkP)));let k:=I 0 0 0 pazl (N 1 1 0 62 pt);let l:=I 0 0 0 pazm (N 1 1 0 64 pt);let m:=K 4 0 0 k l;let n:=J 0 0 0 m (N 1 0 2 62 (U plD));let o:=K 7 0 0 j n;let p:=I 14 0 0 o (N 1 3 0 59 (U pzL));let q:=J 0 0 0 p (N 1 0 5 59 (U (V pazn)));K 45 1 0 h q
lemma pazp: Aug 3 3 6 0 4 12 1:=B 1 0 pcb pcb
lemma pazq: Aug 8 11 11 1 57 1 43:=let a:=C 1 1 pUj pakr;B 43 0 a pauV
lemma pazr: M 19 22 13 10 117 0 205 1 0 0 53:=let a:=A 0 0 pnU payf;let b:=B 0 0 pJh pIA;let c:=B 26 0 a b;let d:=D 18 2 pzm patF;let e:=D 12 0 pazp pafg;let f:=A 9 1 e pasL;let g:=E 0 1 d f;let h:=B 66 3 c g;let i:=I 52 1 4 pazo (N 1 8 0 53 (U h));let j:=B 21 0 pmY pRH;let k:=B 3 0 pIT j;let l:=B 39 0 patQ k;let m:=H 1 1 pkE pajy;let n:=D 24 1 m paza;let o:=B 55 1 n pazq;let p:=C 65 3 l o;J 0 5 5 i (N 1 0 11 53 (U (V p)))
lemma pazs: M 1 2 2 0 0 0 0 1 0 0 66:=P (by decide)
lemma pazt: M 1 2 2 0 0 0 0 1 0 0 74:=P (by decide)
lemma pazu: M 2 2 1 0 0 0 2 1 0 0 76:=R (by decide)
lemma pazv: M 1 2 2 0 0 0 0 1 0 0 77:=P (by decide)
lemma pazw: Aug 5 5 7 0 7 14 10:=B 10 0 pqS peo
lemma pazx: Aug 5 6 7 0 15 5 15:=let a:=B 5 0 pnA phx;B 15 0 pkY a
lemma pazy: Aug 6 7 9 1 6 28 14:=B 14 0 pahV pazx
lemma pazz: M 9 11 13 4 54 6 45 1 0 0 66:=let a:=I 0 0 0 pazs (N 1 1 0 66 pj);let b:=I 0 0 0 a (N 1 2 0 66 pt);let c:=J 0 0 0 b (N 1 0 2 66 (U (V (U pav))));let d:=K 2 0 0 pFZ pOb;let e:=I 0 0 0 d (N 1 2 0 68 pK);let f:=J 0 0 0 e (N 1 0 2 68 (U pmg));let g:=K 12 0 0 c f;let h:=I 9 0 0 g (N 1 4 0 66 (U pUB));let i:=J 0 0 3 h (N 1 0 5 66 (U (V pGn)));let j:=I 0 0 0 pazt (N 1 1 0 74 pj);let k:=K 2 0 0 pOd j;let l:=I 0 0 0 k (N 1 2 0 72 pK);let m:=J 0 0 0 l (N 1 0 2 72 (U (V pko)));let n:=I 0 0 0 pazv (N 1 1 0 77 pj);let o:=K 2 0 0 pazu n;let p:=I 0 0 0 o (N 1 2 0 76 pu);let q:=J 0 0 0 p (N 1 0 2 76 (U (V pfQ)));let r:=K 10 0 0 m q;let s:=I 14 0 0 r (N 1 4 0 72 (U pazw));let t:=J 6 0 1 s (N 1 0 5 72 (U (V pazy)));K 45 3 1 i t
lemma pazA: Aug 4 5 10 0 25 4 8:=Z 8 0 0 peo pzJ
lemma pazB: Aug 5 6 10 0 4 25 13:=E 25 0 pwf pazA
lemma pazC: Aug 6 10 11 0 51 31 4:=let a:=B 18 0 pmo pmo;B 4 0 pazB a
lemma pazD: Aug 3 5 6 3 13 3 0:=B 0 3 pqR psK
lemma pazE: Aug 5 6 7 3 13 1 13:=B 13 0 pazD pns
lemma pazF: Aug 3 5 6 1 9 9 1:=F 9 0 pHu pFP
lemma pazG: Aug 4 6 7 1 12 0 15:=C 15 1 pasJ pavA
lemma pazH: Aug 6 7 9 3 3 30 10:=B 10 2 pazG pahC
lemma pazI: Aug 3 6 10 2 30 1 5:=let a:=Z 2 1 1 plW pzd;F 1 2 pNG a
lemma pazJ: Aug 6 7 10 2 3 30 15:=let a:=D 10 0 pns pns;E 30 0 pazI a
lemma pazK: Aug 7 10 11 4 55 27 1:=B 1 2 pawI pazJ
lemma pazL: M 19 22 13 29 78 0 186 1 0 0 66:=let a:=B 10 1 palY pdt;let b:=D 6 3 paii a;let c:=B 7 2 pazF puw;let d:=B 10 3 pazE c;let e:=B 4 6 b d;let f:=B 40 11 pazC e;let g:=I 43 4 11 pazz (N 1 9 0 66 f);let h:=D 8 0 poR poR;let i:=D 0 0 h pabA;let j:=D 8 0 padA pmr;let k:=X 6 0 0 i j;let l:=B 3 3 k paxT;let m:=B 2 3 paks pazH;let n:=B 49 4 l m;let o:=D 7 1 pavy pahu;let p:=B 8 1 pamp pamp;let q:=B 9 2 o p;let r:=B 52 4 q pazK;let s:=B 35 7 n r;J 0 15 14 g (N 1 0 11 66 (U (V s)))
lemma pazM: Aug 6 7 10 3 4 29 13:=B 13 3 pnt pazE
lemma pazN: Aug 6 7 10 2 11 26 13:=B 13 2 pazx pahX
lemma pazO: Aug 10 11 13 7 58 12 38:=let a:=B 9 2 pacZ pazN;B 38 4 pawN a
lemma pazP: Aug 10 11 13 7 45 12 48:=let a:=D 8 2 pahw pain;let b:=B 9 2 a pazN;B 48 4 pawW b
lemma pazQ: Aug 13 20 22 26 194 91 0:=let a:=C 13 2 ppJ patw;let b:=B 1 3 a pazM;let c:=B 49 6 pIC b;let d:=B 52 7 c pazO;let e:=C 6 3 pvm pakj;let f:=B 1 3 e pazM;let g:=B 59 6 pawR f;let h:=B 39 7 g pazP;B 0 13 d h
lemma pazR: M 2 2 1 0 0 0 2 1 0 0 79:=R (by decide)
lemma pazS: M 1 2 2 0 0 0 0 1 0 0 80:=P (by decide)
lemma pazT: M 2 2 1 0 0 0 2 1 0 0 82:=R (by decide)
lemma pazU: M 1 2 2 0 0 0 0 1 0 0 83:=P (by decide)
lemma pazV: M 1 2 2 0 0 0 0 1 0 0 85:=P (by decide)
lemma pazW: M 1 2 2 0 0 0 0 1 0 0 87:=P (by decide)
lemma pazX: M 1 2 2 0 0 0 0 1 0 0 89:=P (by decide)
lemma pazY: M 1 2 2 0 0 0 0 1 0 0 91:=P (by decide)
lemma pazZ: Aug 5 8 8 0 0 20 20:=B 20 0 ppM ppM
lemma paAa: M 8 10 14 0 63 0 42 1 0 0 79:=let a:=I 0 0 0 pazS (N 1 1 0 80 pj);let b:=K 2 0 0 pazR a;let c:=I 0 0 0 b (N 1 2 0 79 pu);let d:=J 0 0 0 c (N 1 0 2 79 (U (V pfQ)));let e:=I 0 0 0 pazU (N 1 1 0 83 pj);let f:=K 2 0 0 pazT e;let g:=I 0 0 0 f (N 1 2 0 82 pu);let h:=J 0 0 0 g (N 1 0 2 82 (U (V pfQ)));let i:=K 10 0 0 d h;let j:=I 12 0 0 i (N 1 4 0 79 prv);let k:=J 0 0 0 j (N 1 0 5 79 (U (V paag)));let l:=I 0 0 0 pazV (N 1 1 0 85 pt);let m:=I 0 0 0 pazW (N 1 1 0 87 pt);let n:=K 4 0 0 l m;let o:=J 0 0 0 n (N 1 0 2 85 (U plD));let p:=I 0 0 0 pazX (N 1 1 0 89 pt);let q:=I 0 0 0 pazY (N 1 1 0 91 pt);let r:=K 4 0 0 p q;let s:=J 0 0 0 r (N 1 0 2 89 (U plD));let t:=K 7 0 0 o s;let u:=I 16 0 0 t (N 1 3 0 85 (U pzM));let v:=J 0 0 0 u (N 1 0 5 85 (U pazZ));K 42 0 0 k v
lemma paAb: Aug 2 5 10 0 25 10 0:=D 0 0 pny pfI
lemma paAc: Aug 10 10 14 1 2 62 52:=A 52 0 pKB pKD
lemma paAd: Aug 4 5 10 0 25 20 0:=D 0 0 poE pzJ
lemma paAe: Aug 2 10 10 0 50 1 9:=let a:=Z 0 0 0 plu ppc;let b:=D 1 0 pqw pnZ;D 9 0 a b
lemma paAf: Aug 4 10 10 0 50 1 19:=let a:=D 10 0 paAb paAb;X 50 0 0 a paAe
lemma paAg: Aug 7 10 12 0 60 42 0:=B 0 0 paxg paxg
lemma paAh: Aug 3 5 10 0 25 15 0:=D 0 0 pajf pml
lemma paAi: Aug 3 10 10 0 50 0 15:=D 15 0 paAh paAh
lemma paAj: Aug 7 10 10 0 50 1 34:=X 50 0 0 paAi paAf
lemma paAk: Aug 12 14 18 2 1 105 81:=let a:=C 1 0 pqZ ppF;let b:=D 5 0 pnB pnB;let c:=D 7 1 b paad;let d:=D 20 0 paAd paAd;let e:=X 50 0 0 d paAf;let f:=C 0 0 c e;let g:=C 46 1 a f;let h:=D 5 0 pmk pnB;let i:=D 6 1 h pEM;let j:=C 0 0 i paAj;let k:=B 59 1 paAg j;B 81 1 g k
lemma paAl: M 1 2 3 0 0 0 0 1 0 0 99:=P (by decide)
lemma paAm: M 2 2 1 0 0 0 2 1 0 0 104:=R (by decide)
lemma paAn: M 1 2 2 0 0 0 0 1 0 0 105:=P (by decide)
lemma paAo: M 8 5 10 0 20 0 22 1 0 0 97:=let a:=I 0 0 0 pOU (N 1 1 0 97 pt);let b:=I 0 0 0 paAl (N 1 1 0 99 pu);let c:=K 4 0 0 a b;let d:=J 0 0 0 c (N 1 0 2 97 (U pkX));let e:=I 10 0 0 d (N 1 3 0 97 (U pzK));let f:=I 0 0 0 pOY (N 1 2 0 102 pt);let g:=I 0 0 0 paAn (N 1 1 0 105 pj);let h:=K 2 0 0 paAm g;let i:=I 0 0 0 h (N 1 2 0 104 pu);let j:=K 6 0 0 f i;let k:=J 0 0 0 j (N 1 0 2 102 (U pZN));let l:=I 10 0 0 k (N 1 4 0 102 poE);K 22 0 0 e l
lemma paAp: M 18 22 28 6 286 0 196 1 0 0 79:=let a:=I 62 0 1 paAa (N 1 8 0 79 (U paAc));let b:=J 0 1 2 a (N 1 0 10 79 (U (V paAk)));let c:=I 0 0 0 pOL (N 1 1 0 93 pt);let d:=I 0 0 0 pOT (N 1 1 0 95 pt);let e:=K 4 0 0 c d;let f:=J 0 0 0 e (N 1 0 2 93 (U plD));let g:=I 8 0 0 f (N 1 3 0 93 (U (V (U pzJ))));let h:=J 0 0 0 g (N 1 0 5 93 (U (V (U ppM))));let i:=J 0 0 0 paAo (N 1 0 5 97 (U paak));let j:=K 42 0 0 h i;let k:=I 62 0 1 j (N 1 8 0 93 (U paAc));let l:=J 0 1 2 k (N 1 0 10 93 (U (V paAk)));K 196 3 3 b l
lemma paAq: Aug 5 11 11 0 55 2 28:=X 55 0 0 paxz paxA
lemma paAr: Aug 4 11 11 0 66 1 19:=let a:=D 0 0 pch pfH;let b:=G 0 0 pfI a;let c:=D 0 0 plv pIy;let d:=D 10 0 b c;X 66 0 0 d paxC
lemma paAs: Aug 7 11 11 0 66 1 34:=let a:=G 0 0 pml pkY;let b:=D 0 0 palg pws;let c:=D 15 0 a b;X 66 0 0 c paAr
lemma paAt: Aug 10 11 14 0 77 0 55:=let a:=B 24 0 paze paze;let b:=B 0 0 paak a;B 55 0 pIC b
lemma paAu: Aug 5 6 8 2 26 2 8:=B 8 1 paiL paiL
lemma paAv: Aug 14 21 22 7 226 139 0:=let a:=Z 5 0 0 pll pll;let b:=D 9 0 pmu pmu;let c:=D 2 0 a b;let d:=X 55 0 0 paAq paAq;let e:=A 56 0 c d;let f:=B 66 0 palk paAs;let g:=C 69 0 e f;let h:=C 30 2 paza pato;let i:=C 0 2 ptR paAu;let j:=B 40 0 i pauV;let k:=B 49 4 h j;let l:=C 70 7 paAt k;B 0 7 g l
lemma paAw: Aug 5 6 9 1 0 12 20:=C 20 1 paph paeJ
lemma paAx: Aug 9 9 11 4 42 45 0:=let a:=G 9 0 pfR psW;let b:=F 12 1 a paAw;let c:=B 0 0 pZN pZN;let d:=C 8 0 pnh c;let e:=B 0 0 pAf ptm;let f:=D 0 0 pfH pfH;let g:=E 19 1 f paiw;let h:=B 5 1 e g;let i:=B 33 3 d h;L 0 3 b i
lemma paAy: Aug 4 6 9 1 28 1 9:=C 9 1 pzU pakp
lemma paAz: Aug 4 5 7 1 14 14 0:=C 0 0 pfD pnz
lemma paAA: Aug 13 19 22 26 181 91 0:=let a:=A 6 0 pcX pfJ;let b:=D 11 1 prk padp;let c:=D 1 1 a b;let d:=C 43 4 c paAx;let e:=B 52 7 d pazO;let f:=A 6 0 pue pAm;let g:=D 1 1 f paAy;let h:=G 4 0 pauR pdz;let i:=D 4 1 poT pagG;let j:=D 24 1 h i;let k:=B 0 0 pko pqY;let l:=C 11 1 k paca;let m:=B 12 2 paAz pafw;let n:=B 29 3 l m;let o:=B 0 4 j n;let p:=C 52 5 g o;let q:=B 39 7 p pazP;B 0 13 e q
lemma paAB: Aug 5 6 9 2 0 24 10:=C 10 2 prv poO
lemma paAC: Aug 6 9 11 2 49 28 0:=B 0 0 paAB pvF
lemma paAD: Aug 5 5 10 0 2 28 10:=D 10 0 prp prp
lemma paAE: Aug 5 6 10 1 29 1 13:=A 13 0 pzy pob
lemma paAF: Aug 5 10 11 1 57 23 1:=C 1 1 paAD paAE
lemma paAG: Aug 14 19 22 9 198 137 0:=let a:=B 23 1 pauw pajz;let b:=D 24 1 pvF a;let c:=E 2 1 pwi b;let d:=A 10 0 pxc poC;let e:=D 11 1 d pof;let f:=D 18 0 e poD;let g:=E 3 0 f pRQ;let h:=B 73 1 c g;let i:=X 3 0 0 pvZ pIU;let j:=B 3 0 pIU i;let k:=B 49 0 paAC j;let l:=B 55 2 paAF payS;let m:=B 64 3 k l;B 0 5 h m
lemma paAH: Aug 10 11 13 4 66 4 46:=let a:=B 2 2 pajd pawy;B 46 2 pawC a
lemma paAI: Aug 5 6 10 1 3 26 11:=D 11 1 psj paeP
lemma paAJ: Aug 10 11 13 4 53 4 56:=let a:=C 13 0 paex pakX;let b:=B 2 1 paAI a;B 56 2 b pawz
lemma paAK: Aug 7 10 11 1 53 34 3:=B 3 1 pawx pajk
lemma paAL: Aug 6 7 10 1 5 27 18:=B 18 1 patj paui
lemma paAM: Aug 7 10 11 2 52 31 4:=B 4 1 pawD paAL
lemma paAN: Aug 5 5 7 3 1 11 10:=B 10 1 pVb poe
lemma paAO: Aug 7 10 11 3 53 31 1:=let a:=D 11 3 pzL paAN;let b:=C 20 0 patA pwt;B 1 0 a b
lemma paAP: Aug 11 14 20 9 9 101 59:=let a:=B 51 2 paAK paAM;let b:=B 50 3 paAO paAO;B 59 6 a b
lemma paAQ: Aug 14 20 22 18 202 118 0:=B 0 9 paAP paAP
lemma paAR: Aug 22 27 39 69 0 358 194:=let a:=B 172 9 paAA paAG;let b:=B 62 4 paAH paAH;let c:=B 49 4 paAJ paAJ;let d:=B 0 8 b c;let e:=B 186 18 d paAQ;B 194 34 a e
lemma paAS: M 78 22 107 473 572 0 389 1 0 0 0:=let a:=I 238 19 20 paxw (N 1 19 0 26 paxG);let b:=K 308 80 39 pawZ a;let c:=K 330 78 27 payJ (N 1 39 0 26 (U (V pazg)));let d:=I 295 119 105 b c;let e:=K 176 10 29 pazr pazL;let f:=B 168 26 pazQ pazQ;let g:=I 143 39 52 e (N 1 19 0 53 f);let h:=B 219 7 paAv paAv;let i:=I 272 6 14 paAp (N 1 18 0 79 h);let j:=K 324 91 20 g i;let k:=D 289 69 paAR paAR;let l:=I 277 111 138 j (N 1 39 0 53 (U k));K 389 224 249 d l
lemma paAT: M 2 2 1 0 1 0 0 1 78 0 0:=R (by decide)
lemma paAU: M 1 2 2 0 3 0 0 1 78 0 1:=P (by decide)
lemma paAV: M 1 2 2 0 3 0 0 1 79 0 1:=P (by decide)
lemma paAW: M 2 2 1 0 1 0 0 1 80 0 0:=R (by decide)
lemma paAX: M 1 2 2 0 3 0 0 1 80 0 1:=P (by decide)
lemma paAY: M 1 2 2 0 3 0 0 1 81 0 1:=P (by decide)
lemma paAZ: M 2 2 1 0 0 0 2 1 82 0 0:=R (by decide)
lemma paBa: M 2 1 2 0 1 0 0 1 82 1 1:=Q (by decide)
lemma paBb: M 3 2 1 0 0 0 3 1 84 0 0:=R (by decide)
lemma paBc: M 3 1 2 0 1 0 0 1 84 1 1:=Q (by decide)
lemma paBd: M 9 5 6 0 16 0 18 1 78 0 0:=let a:=I 3 0 0 paAU paAV;let b:=K 0 0 0 paAT a;let c:=I 3 0 0 paAX paAY;let d:=K 0 0 0 paAW c;let e:=I 4 0 0 b d;let f:=J 0 0 0 e (N 1 78 2 0 (U (V plD)));let g:=K 8 0 0 f (N 1 78 0 3 (V (U pfR)));let h:=J 0 0 0 (N 1 82 0 1 (U pj)) paBa;let i:=K 2 0 0 paAZ h;let j:=J 0 0 0 i (N 1 82 2 0 pde);let k:=J 0 0 0 (N 1 84 0 1 (U (V pdd))) paBc;let l:=K 3 0 0 paBb k;let m:=J 0 0 0 l (N 1 84 2 0 (U (V pkP)));let n:=I 7 0 0 j m;let o:=K 10 0 0 n (N 1 82 0 3 (U (V (U pajf))));I 16 0 0 g o
lemma paBe: Aug 7 9 11 0 45 42 0:=let a:=C 21 0 pss pOm;B 0 0 a paxd
lemma paBf: M 2 2 1 0 0 0 2 1 87 0 0:=R (by decide)
lemma paBg: M 2 1 2 0 1 0 0 1 87 1 1:=Q (by decide)
lemma paBh: M 3 2 1 0 0 0 3 1 89 0 0:=R (by decide)
lemma paBi: M 3 1 2 0 1 0 0 1 89 1 1:=Q (by decide)
lemma paBj: M 2 2 1 0 0 0 2 1 92 0 0:=R (by decide)
lemma paBk: M 2 1 2 0 1 0 0 1 92 1 1:=Q (by decide)
lemma paBl: M 3 2 1 0 0 0 3 1 94 0 0:=R (by decide)
lemma paBm: M 3 1 2 0 1 0 0 1 94 1 1:=Q (by decide)
lemma paBn: M 10 5 6 0 16 0 20 1 87 0 0:=let a:=J 0 0 0 (N 1 87 0 1 (U pj)) paBg;let b:=K 2 0 0 paBf a;let c:=J 0 0 0 b (N 1 87 2 0 pde);let d:=J 0 0 0 (N 1 89 0 1 (U (V pdd))) paBi;let e:=K 3 0 0 paBh d;let f:=J 0 0 0 e (N 1 89 2 0 (U (V pkP)));let g:=I 7 0 0 c f;let h:=K 10 0 0 g (N 1 87 0 3 (U (V (U pajf))));let i:=J 0 0 0 (N 1 92 0 1 (U pj)) paBk;let j:=K 2 0 0 paBj i;let k:=J 0 0 0 j (N 1 92 2 0 pde);let l:=J 0 0 0 (N 1 94 0 1 (U (V pdd))) paBm;let m:=K 3 0 0 paBl l;let n:=J 0 0 0 m (N 1 94 2 0 (U (V pkP)));let o:=I 7 0 0 k n;let p:=K 10 0 0 o (N 1 92 0 3 (U (V (U pajf))));I 16 0 0 h p
lemma paBo: Aug 4 5 6 1 11 9 3:=B 3 1 pen pbv
lemma paBp: Aug 5 7 10 0 5 25 15:=C 15 0 pahL patd
lemma paBq: Aug 6 7 10 0 5 30 18:=C 18 0 pair pate
lemma paBr: Aug 10 11 13 0 66 5 55:=let a:=B 5 0 paBp paBq;B 55 0 pIC a
lemma paBs: Aug 13 19 22 19 190 104 0:=let a:=C 14 1 pahL pxu;let b:=B 5 1 a pazy;let c:=B 46 2 paxV b;let d:=Z 4 0 1 pll pnO;let e:=D 0 2 d pazI;let f:=D 28 0 paAD paAD;let g:=A 8 1 pri pann;let h:=C 31 0 g payR;let i:=B 2 2 f h;let j:=C 56 2 e i;let k:=B 48 5 c j;let l:=A 6 1 pvw pdt;let m:=D 8 1 pajm paBo;let n:=D 4 2 l m;let o:=C 17 2 pqo poH;let p:=G 8 0 pwo pasR;let q:=F 19 3 p pGn;let r:=B 0 3 o q;let s:=B 33 7 n r;let t:=B 56 0 s paBr;B 0 10 k t
lemma paBt: M 2 2 1 0 0 0 2 1 97 0 0:=R (by decide)
lemma paBu: M 2 2 1 0 0 0 2 1 97 0 1:=R (by decide)
lemma paBv: M 2 2 1 0 0 0 2 1 99 0 0:=R (by decide)
lemma paBw: M 2 2 1 0 0 0 2 1 99 0 1:=R (by decide)
lemma paBx: M 2 2 1 0 0 0 2 1 101 0 0:=R (by decide)
lemma paBy: M 2 2 1 0 0 0 2 1 101 0 1:=R (by decide)
lemma paBz: M 2 2 1 0 0 0 2 1 103 0 0:=R (by decide)
lemma paBA: M 2 2 1 0 0 0 2 1 103 0 1:=R (by decide)
lemma paBB: M 2 2 1 0 0 0 2 1 105 0 0:=R (by decide)
lemma paBC: M 2 2 1 0 0 0 2 1 105 0 1:=R (by decide)
lemma paBD: M 10 5 6 0 13 0 25 1 97 0 0:=let a:=K 2 0 0 paBt paBu;let b:=K 2 0 0 a (N 1 97 0 2 (U pk));let c:=K 2 0 0 paBv paBw;let d:=K 2 0 0 c (N 1 99 0 2 (U pk));let e:=I 2 0 0 b d;let f:=J 0 0 0 e (N 1 97 2 0 (U pmg));let g:=K 10 0 0 f (N 1 97 0 4 (V (U plu)));let h:=K 2 0 0 paBx paBy;let i:=J 0 0 0 h (N 1 101 2 0 (V pB));let j:=K 5 0 0 i (N 1 101 0 2 (V plu));let k:=K 2 0 0 paBz paBA;let l:=K 2 0 0 k (N 1 103 0 2 (U pk));let m:=K 2 0 0 paBB paBC;let n:=K 2 0 0 m (N 1 105 0 2 (U pk));let o:=I 2 0 0 l n;let p:=J 0 0 0 o (N 1 103 2 0 (U pmg));let q:=K 10 0 0 p (N 1 103 0 4 (V (U plu)));let r:=I 13 0 0 j q;I 13 0 0 g r
lemma paBE: Aug 6 10 11 2 53 27 2:=B 2 1 paAI pawB
lemma paBF: M 2 2 1 0 0 0 2 1 107 0 0:=R (by decide)
lemma paBG: M 2 1 2 0 1 0 0 1 107 1 1:=Q (by decide)
lemma paBH: M 3 2 1 0 0 0 3 1 109 0 0:=R (by decide)
lemma paBI: M 3 1 2 0 1 0 0 1 109 1 1:=Q (by decide)
lemma paBJ: M 2 2 1 0 0 0 2 1 112 0 0:=R (by decide)
lemma paBK: M 2 2 1 0 0 0 2 1 112 0 1:=R (by decide)
lemma paBL: M 1 2 3 0 2 1 0 1 114 0 0:=P (by decide)
lemma paBM: M 2 2 1 0 1 0 0 1 115 0 0:=R (by decide)
lemma paBN: M 1 2 2 0 1 1 0 1 115 0 1:=P (by decide)
lemma paBO: M 1 2 2 0 1 1 0 1 116 0 1:=P (by decide)
lemma paBP: M 10 5 6 2 14 6 12 1 107 0 0:=let a:=J 0 0 0 (N 1 107 0 1 (U pj)) paBG;let b:=K 2 0 0 paBF a;let c:=J 0 0 0 b (N 1 107 2 0 pde);let d:=J 0 0 0 (N 1 109 0 1 (U (V pdd))) paBI;let e:=K 3 0 0 paBH d;let f:=J 0 0 0 e (N 1 109 2 0 (U (V pkP)));let g:=I 7 0 0 c f;let h:=K 10 0 0 g (N 1 107 0 3 (U (V (U pajf))));let i:=K 1 0 1 paBK (N 1 112 0 2 (V (U ph)));let j:=K 1 0 1 paBJ i;let k:=J 0 1 0 j (N 1 112 2 0 pca);let l:=I 1 0 0 paBN paBO;let m:=K 0 0 0 paBM l;let n:=I 2 0 0 paBL m;let o:=J 3 0 0 n (N 1 114 2 0 (U (V (U pbq))));let p:=I 6 1 0 k o;let q:=K 2 1 1 p (N 1 112 0 3 (U (V (U ppm))));I 14 0 2 h q
lemma paBQ: Aug 6 10 11 3 47 27 3:=B 3 2 pawL pawV
lemma paBR: Aug 4 6 10 0 29 19 1:=C 1 0 pot ppx
lemma paBS: Aug 5 8 10 1 37 23 1:=B 1 1 pUj pavU
lemma paBT: Aug 4 5 8 0 19 4 8:=T 8 0 pvw pkp
lemma paBU: Aug 6 7 10 0 6 32 16:=B 16 0 pnt pnt
lemma paBV: Aug 10 12 14 3 72 5 57:=let a:=B 5 1 paBU paAL;let b:=B 0 1 paum paum;B 57 2 a b
lemma paBW: Aug 6 7 10 1 4 25 20:=B 20 1 pali paiW
lemma paBX: Aug 6 7 10 2 4 32 13:=C 13 1 pahV palt
lemma paBY: Aug 14 20 22 19 191 123 0:=let a:=C 28 1 paBR pasS;let b:=B 35 2 paBS padY;let c:=B 43 3 a b;let d:=B 3 0 pZC pZC;let e:=B 30 0 d pakE;let f:=D 7 1 phw phw;let g:=D 2 2 paBT f;let h:=B 1 2 pajH pqj;let i:=B 32 3 g h;let j:=B 40 5 e i;let k:=D 58 5 c j;let l:=B 2 2 paBW pazJ;let m:=B 2 2 pawE paBX;let n:=B 51 4 l m;let o:=B 65 7 paBV n;B 0 10 k o
lemma paBZ: M 39 22 26 52 212 0 367 1 78 0 0:=let a:=J 0 0 0 paBd (N 1 78 5 0 (U (V paxc)));let b:=K 45 0 0 a (N 1 78 0 6 (V (U paBe)));let c:=J 0 0 0 paBn (N 1 87 5 0 (U (V pauB)));let d:=K 50 0 0 c (N 1 87 0 6 (V (U paxh)));let e:=I 76 0 0 b d;let f:=J 0 0 0 e (N 1 78 11 0 (U (V paxn)));let g:=K 190 0 19 f (N 1 78 0 13 (V (U paBs)));let h:=J 0 0 0 paBD (N 1 97 5 0 (U (V pauB)));let i:=K 53 0 2 h (N 1 97 0 6 (V (U paBE)));let j:=B 8 1 pazj pazj;let k:=J 4 2 2 paBP (N 1 107 5 0 (U (V j)));let l:=K 45 4 1 k (N 1 107 0 6 (V (U paul)));let m:=I 53 2 5 i l;let n:=B 53 1 pauA pauA;let o:=B 45 3 pawC paBQ;let p:=B 55 5 n o;let q:=J 0 7 7 m (N 1 97 11 0 (U (V p)));let r:=K 177 14 19 q (N 1 97 0 12 (V (U paBY)));I 212 19 33 g r
lemma paCa: Aug 5 6 7 1 12 6 14:=B 14 1 pqb pakp
lemma paCb: Aug 11 13 19 17 18 89 35:=let a:=C 7 0 pqL pavy;let b:=B 11 1 pXb pXb;let c:=B 11 2 paea b;let d:=B 6 3 a c;let e:=B 11 1 pazG paCa;let f:=B 4 2 pajt e;let g:=B 41 4 d f;let h:=D 7 2 pVT pWd;let i:=B 12 2 pkV pamv;let j:=B 9 3 paih i;let k:=B 4 3 h j;let l:=C 10 0 ppp phx;let m:=C 9 1 l paus;let n:=B 4 2 m pajo;let o:=B 48 3 k n;B 35 9 g o
lemma paCc: Aug 6 10 11 2 50 31 0:=let a:=A 13 2 pmG pJq;B 0 0 a payZ
lemma paCd: Aug 5 6 7 1 16 5 12:=B 12 1 pmu pahW
lemma paCe: Aug 11 13 19 18 17 75 43:=let a:=B 13 1 pabN pauD;let b:=B 3 3 paeX a;let c:=C 12 3 pahL pacK;let d:=B 6 1 pabZ pamX;let e:=B 13 1 pkV pakp;let f:=B 13 2 d e;let g:=B 5 4 c f;let h:=B 28 7 b g;let i:=D 10 1 paib paij;let j:=B 15 1 paCd paCd;let k:=B 9 2 i j;let l:=B 47 3 paCc k;B 43 5 h l
lemma paCf: Aug 7 9 11 3 43 34 1:=let a:=C 18 3 pss paje;B 1 0 a pafd
lemma paCg: Aug 5 7 10 2 8 20 13:=D 13 1 pxu pxu
lemma paCh: Aug 7 9 11 3 52 27 1:=let a:=C 11 3 pajF paAN;B 1 0 a pafd
lemma paCi: Aug 14 19 22 26 173 108 0:=let a:=B 40 3 paCf paCf;let b:=D 19 1 pzm pacX;let c:=B 5 2 b pawl;let d:=B 19 1 paiW paiW;let e:=B 6 2 paCg d;let f:=B 37 4 c e;let g:=B 61 7 a f;let h:=B 49 3 paCh paCh;let i:=D 12 1 pvj paiz;let j:=B 5 2 i pawl;let k:=B 12 1 pamI pamI;let l:=B 6 2 paCg k;let m:=B 47 4 j l;let n:=B 47 7 h m;B 0 13 g n
lemma paCj: Aug 10 11 13 6 60 6 44:=B 44 3 paBQ pawF
lemma paCk: Aug 6 6 10 2 4 31 11:=let a:=B 21 0 pNl pQC;C 11 0 pXl a
lemma paCl: Aug 10 11 13 6 47 6 54:=let a:=B 3 2 pawU paCk;let b:=B 3 2 pawD paBX;B 54 3 a b
lemma paCm: Aug 6 7 10 2 7 28 14:=B 14 2 pnt pahm
lemma paCn: Aug 7 10 11 3 48 29 6:=B 6 2 paiX paCm
lemma paCo: Aug 3 5 7 0 20 9 0:=C 0 0 pkX pmx
lemma paCp: Aug 11 14 20 13 13 97 51:=let a:=B 45 3 paCn paCn;let b:=B 19 1 paCo pfK;let c:=C 1 0 pdH pfF;let d:=B 0 0 plG prp;let e:=C 18 1 c d;let f:=B 18 1 b e;let g:=B 0 2 pwz f;let h:=B 52 4 g pazK;B 51 7 a h
lemma paCq: M 2 2 1 0 0 0 2 1 117 0 0:=R (by decide)
lemma paCr: M 2 1 2 0 1 0 0 1 117 1 1:=Q (by decide)
lemma paCs: M 3 2 1 0 0 0 3 1 119 0 0:=R (by decide)
lemma paCt: M 3 1 2 0 1 0 0 1 119 1 1:=Q (by decide)
lemma paCu: M 2 2 1 0 0 0 2 1 122 0 0:=R (by decide)
lemma paCv: M 2 1 2 0 1 0 0 1 122 1 1:=Q (by decide)
lemma paCw: M 1 2 3 0 2 1 0 1 124 0 0:=P (by decide)
lemma paCx: M 2 2 1 0 1 0 0 1 125 0 0:=R (by decide)
lemma paCy: M 1 2 2 0 1 1 0 1 125 0 1:=P (by decide)
lemma paCz: M 1 2 2 0 1 1 0 1 126 0 1:=P (by decide)
lemma paCA: M 10 5 6 0 10 6 25 1 117 0 0:=let a:=J 0 0 0 (N 1 117 0 1 (U pj)) paCr;let b:=K 2 0 0 paCq a;let c:=J 0 0 0 b (N 1 117 2 0 pbl);let d:=J 0 0 0 (N 1 119 0 1 (U (V pdd))) paCt;let e:=K 3 0 0 paCs d;let f:=J 0 0 0 e (N 1 119 2 0 (U pkP));let g:=I 4 0 0 c f;let h:=K 15 0 0 g (N 1 117 0 3 (U (V (U pml))));let i:=J 0 0 0 (N 1 122 0 1 (U pj)) paCv;let j:=K 2 0 0 paCu i;let k:=J 0 0 0 j (N 1 122 2 0 pbl);let l:=I 1 0 0 paCy paCz;let m:=K 0 0 0 paCx l;let n:=I 2 0 0 paCw m;let o:=J 3 0 0 n (N 1 124 2 0 pdP);let p:=I 4 0 0 k o;let q:=K 10 0 0 p (N 1 122 0 3 (U (V (U pqS))));I 10 0 0 h q
lemma paCB: Aug 6 6 10 3 3 27 12:=C 12 3 pId pasU
lemma paCC: M 2 2 1 0 0 0 2 1 127 0 0:=R (by decide)
lemma paCD: M 2 2 1 0 0 0 2 1 127 0 1:=R (by decide)
lemma paCE: M 3 2 1 0 0 0 3 1 129 0 0:=R (by decide)
lemma paCF: M 3 2 1 0 0 0 3 1 129 0 1:=R (by decide)
lemma paCG: M 2 2 1 0 0 0 2 1 132 0 0:=R (by decide)
lemma paCH: M 2 2 1 0 0 0 2 1 132 0 1:=R (by decide)
lemma paCI: M 3 2 1 0 0 0 3 1 134 0 0:=R (by decide)
lemma paCJ: M 3 2 1 0 0 0 3 1 134 0 1:=R (by decide)
lemma paCK: M 10 5 5 0 8 0 30 1 127 0 0:=let a:=K 2 0 0 paCC paCD;let b:=K 2 0 0 a (N 1 127 0 2 (U pr));let c:=J 0 0 0 b (N 1 127 2 0 pch);let d:=K 3 0 0 paCE paCF;let e:=K 3 0 0 d (N 1 129 0 2 (U pkO));let f:=J 0 0 0 e (N 1 129 2 0 (U pkW));let g:=I 8 0 0 c f;let h:=K 2 0 0 paCG paCH;let i:=K 2 0 0 h (N 1 132 0 2 (U pr));let j:=J 0 0 0 i (N 1 132 2 0 pch);let k:=K 3 0 0 paCI paCJ;let l:=K 3 0 0 k (N 1 134 0 2 (U pkO));let m:=J 0 0 0 l (N 1 134 2 0 (U pkW));let n:=I 8 0 0 j m;I 8 0 0 g n
lemma paCL: Aug 5 6 10 0 30 0 15:=D 15 0 pavL pavL
lemma paCM: Aug 10 11 12 4 54 4 51:=B 51 2 paBE paBE
lemma paCN: Aug 5 8 10 0 4 25 18:=E 25 0 pHl pHl
lemma paCO: Aug 6 8 10 2 2 28 20:=B 20 1 pakr pakr
lemma paCP: Aug 10 11 14 3 68 3 52:=let a:=B 2 2 paCN paCO;B 52 2 pauA a
lemma paCQ: Aug 10 11 14 3 61 3 57:=B 57 2 paup pawz
lemma paCR: M 2 2 1 0 0 0 2 1 137 0 0:=R (by decide)
lemma paCS: M 2 1 2 0 1 0 0 1 137 1 1:=Q (by decide)
lemma paCT: M 3 2 1 0 0 0 3 1 139 0 0:=R (by decide)
lemma paCU: M 3 1 2 0 1 0 0 1 139 1 1:=Q (by decide)
lemma paCV: M 2 2 1 0 0 0 2 1 142 0 0:=R (by decide)
lemma paCW: M 2 1 2 0 1 0 0 1 142 1 1:=Q (by decide)
lemma paCX: M 3 2 1 0 0 0 3 1 144 0 0:=R (by decide)
lemma paCY: M 3 1 2 0 1 0 0 1 144 1 1:=Q (by decide)
lemma paCZ: M 10 5 6 0 15 2 20 1 137 0 0:=let a:=J 0 0 0 (N 1 137 0 1 (U pj)) paCS;let b:=K 2 0 0 paCR a;let c:=J 0 0 0 b (N 1 137 2 0 pde);let d:=J 0 0 0 (N 1 139 0 1 (U (V pdd))) paCU;let e:=K 3 0 0 paCT d;let f:=J 0 0 0 e (N 1 139 2 0 (U (V pkP)));let g:=I 7 0 0 c f;let h:=K 10 0 0 g (N 1 137 0 3 (U (V (U phc))));let i:=J 0 0 0 (N 1 142 0 1 (U pj)) paCW;let j:=K 2 0 0 paCV i;let k:=J 0 0 0 j (N 1 142 2 0 pde);let l:=J 0 0 0 (N 1 144 0 1 (U (V pdd))) paCY;let m:=K 3 0 0 paCX l;let n:=J 0 0 0 m (N 1 144 2 0 (U (V pkP)));let o:=I 7 0 0 k n;let p:=K 10 0 0 o (N 1 142 0 3 (U (V (U phc))));I 15 0 0 h p
lemma paDa: M 2 2 1 0 0 0 2 1 147 0 0:=R (by decide)
lemma paDb: M 2 1 2 0 1 0 0 1 147 1 1:=Q (by decide)
lemma paDc: M 3 2 1 0 0 0 3 1 149 0 0:=R (by decide)
lemma paDd: M 3 1 2 0 1 0 0 1 149 1 1:=Q (by decide)
lemma paDe: M 2 2 1 0 0 0 2 1 152 0 0:=R (by decide)
lemma paDf: M 2 2 1 0 0 0 2 1 152 0 1:=R (by decide)
lemma paDg: M 1 2 3 0 2 1 0 1 154 0 0:=P (by decide)
lemma paDh: M 2 2 1 0 1 0 0 1 155 0 0:=R (by decide)
lemma paDi: M 1 2 2 0 1 1 0 1 155 0 1:=P (by decide)
lemma paDj: M 1 2 2 0 1 1 0 1 156 0 1:=P (by decide)
lemma paDk: M 10 5 6 2 14 6 12 1 147 0 0:=let a:=J 0 0 0 (N 1 147 0 1 (U pj)) paDb;let b:=K 2 0 0 paDa a;let c:=J 0 0 0 b (N 1 147 2 0 pde);let d:=J 0 0 0 (N 1 149 0 1 (U (V pdd))) paDd;let e:=K 3 0 0 paDc d;let f:=J 0 0 0 e (N 1 149 2 0 (U (V pkP)));let g:=I 7 0 0 c f;let h:=K 10 0 0 g (N 1 147 0 3 (U (V (U pajf))));let i:=K 1 0 1 paDf (N 1 152 0 2 (V (U ph)));let j:=K 1 0 1 paDe i;let k:=J 0 1 0 j (N 1 152 2 0 pca);let l:=I 1 0 0 paDi paDj;let m:=K 0 0 0 paDh l;let n:=I 2 0 0 paDg m;let o:=J 3 0 0 n (N 1 154 2 0 (U (V (U pbq))));let p:=I 6 1 0 k o;let q:=K 2 1 1 p (N 1 152 0 3 (U (V (U ppm))));I 14 0 2 h q
lemma paDl: Aug 10 11 12 6 48 6 49:=B 49 3 pawW pawW
lemma paDm: M 20 22 12 24 88 0 186 1 137 0 0:=let a:=J 2 0 0 paCZ (N 1 137 5 0 (U (V payZ)));let b:=D 8 1 pVT pVT;let c:=A 12 3 palO paio;let d:=B 7 3 b c;let e:=K 43 0 5 a (N 1 137 0 6 (V (U d)));let f:=B 5 0 pOq pOq;let g:=B 1 3 pazp papX;let h:=B 19 3 f g;let i:=C 6 3 pavT h;let j:=J 3 2 3 paDk (N 1 147 5 0 (U (V i)));let k:=K 45 5 2 j (N 1 147 0 6 (V (U paCc)));let l:=I 46 5 7 e k;let m:=B 42 6 paDl paDl;J 0 12 12 l (N 1 137 11 0 (U (V m)))
lemma paDn: Aug 10 11 14 6 66 6 44:=B 44 3 pawF pawF
lemma paDo: Aug 5 7 10 0 7 25 14:=D 14 0 pzL pazw
lemma paDp: Aug 10 11 14 6 59 6 49:=let a:=B 7 0 pkU pkU;let b:=B 18 0 a pqD;let c:=C 16 0 pajS b;let d:=B 6 1 paDo c;B 49 5 d pawK
lemma paDq: M 40 22 26 70 179 0 370 1 117 0 0:=let a:=J 3 0 3 paCA (N 1 117 5 0 (U (V paCB)));let b:=K 51 3 1 a (N 1 117 0 6 (V (U pauA)));let c:=J 0 0 0 paCK (N 1 127 5 0 (U (V (U paCL))));let d:=K 59 0 1 c (N 1 127 0 5 (V (U paup)));let e:=I 51 4 1 b d;let f:=B 53 4 payN paCM;let g:=J 0 5 5 e (N 1 117 11 0 (U (V f)));let h:=B 65 3 paCP paCP;let i:=B 58 3 paCQ paCQ;let j:=B 0 6 h i;let k:=K 208 10 12 g (N 1 117 0 12 (V (U j)));let l:=B 60 6 paDn paDn;let m:=B 53 6 paDp paDp;let n:=B 0 12 l m;let o:=K 162 24 24 paDm (N 1 137 0 12 (V (U n)));I 179 22 48 k o
lemma paDr: Aug 7 10 11 3 50 32 2:=B 2 3 paBp pawJ
lemma paDs: Aug 20 22 27 35 227 0 185:=let a:=D 9 1 pog pVT;let b:=B 14 1 pauD pauD;let c:=B 5 2 a b;let d:=B 47 3 c paDr;let e:=B 53 6 pauq d;let f:=C 12 2 pqG pJq;let g:=B 0 2 f payj;let h:=B 49 1 g paAK;let i:=B 56 5 payY h;let j:=B 0 9 e i;B 185 18 j paAQ
lemma paDt: Aug 6 7 10 1 3 33 15:=C 15 1 pafc pasW
lemma paDu: Aug 7 10 11 4 48 33 0:=B 0 1 pajg paDt
lemma paDv: Aug 5 6 10 0 6 25 12:=D 12 0 psj pEq
lemma paDw: Aug 5 6 6 0 12 3 17:=B 17 0 pNk pahB
lemma paDx: Aug 14 19 22 19 190 115 0:=let a:=C 12 0 paki paqF;let b:=B 2 3 a pavY;let c:=B 42 3 paym b;let d:=B 6 0 pavZ paBU;let e:=B 48 4 d paDu;let f:=B 62 4 c e;let g:=B 0 3 pmn pahE;let h:=D 14 0 pue pue;let i:=C 10 2 h pahS;let j:=B 19 2 paiK pajq;let k:=B 3 3 i j;let l:=B 43 5 g k;let m:=B 12 0 paDw paDw;let n:=B 6 0 paDv m;let o:=B 0 1 pavV payn;let p:=B 57 2 n o;let q:=B 53 2 l p;B 0 10 f q
lemma paDy: Aug 7 10 11 1 56 33 2:=let a:=B 21 0 pEN pom;B 2 0 pwz a
lemma paDz: Aug 5 10 11 1 55 24 1:=C 1 1 paAD pavM
lemma paDA: Aug 5 8 10 1 3 23 18:=C 18 1 pvJ prW
lemma paDB: Aug 6 8 10 0 4 32 20:=B 20 0 pauE pauE
lemma paDC: Aug 13 20 22 19 201 105 0:=let a:=B 5 1 paDv payU;let b:=B 52 3 a paAO;let c:=C 11 1 pqi pZD;let d:=B 2 2 c paCk;let e:=B 52 1 d paDy;let f:=B 51 5 b e;let g:=B 3 0 paDA paDB;let h:=B 54 1 paDz g;let i:=D 11 3 patq pqH;let j:=B 1 4 i paye;let k:=B 4 1 paBp paBW;let l:=B 43 1 j k;let m:=B 54 8 h l;B 0 10 f m
lemma paDD: Aug 7 10 10 5 45 1 25:=let a:=D 1 2 padE pvB;B 25 2 a paue
lemma paDE: Aug 6 10 10 0 45 4 29:=let a:=B 3 0 pqx paxU;C 29 0 paBR a
lemma paDF: Aug 10 14 20 10 11 85 54:=let a:=B 45 5 paAj paDD;let b:=D 2 2 paBT pvo;let c:=B 12 2 pqG pgP;let d:=B 3 2 paka c;let e:=B 30 3 b d;let f:=B 40 5 paDE e;D 54 5 a f
lemma paDG: Aug 2 6 10 1 0 9 5:=let a:=D 5 0 pmk pmk;D 5 1 a pnU
lemma paDH: Aug 4 6 8 0 19 2 13:=A 13 0 pMX pId
lemma paDI: Aug 12 14 20 11 10 114 58:=let a:=X 55 0 0 pHj pNm;let b:=X 55 0 0 pHj a;let c:=C 0 0 paDG b;let d:=D 12 0 paiq paiq;let e:=C 18 0 d pQE;let f:=G 1 0 pad pca;let g:=D 3 1 f pHu;let h:=A 18 0 g patn;let i:=C 18 1 paDH h;let j:=B 5 1 e i;let k:=B 63 1 c j;let l:=B 5 2 paCm paCm;let m:=B 0 3 pazJ pawJ;let n:=B 51 5 l m;B 58 9 k n
lemma paDJ: Aug 5 6 8 1 35 0 6:=X 35 0 1 pFC pasK
lemma paDK: Aug 5 8 11 1 42 26 0:=let a:=B 4 0 pbu pabI;let b:=B 20 0 a papD;C 0 1 b paDJ
lemma paDL: Aug 13 20 22 14 206 115 0:=let a:=B 7 1 pmB pmB;let b:=C 16 2 paaf a;let c:=B 0 0 b pvF;let d:=B 4 0 pcN pcN;let e:=B 8 0 pacg d;let f:=B 18 1 e paui;let g:=B 6 1 paju f;let h:=B 38 2 c g;let i:=G 0 0 pnP pmu;let j:=C 25 1 i paDK;let k:=B 55 1 j pazq;let l:=C 64 3 h k;let m:=B 11 1 pakd pawX;let n:=B 6 1 paju m;let o:=B 47 2 paAC n;let p:=G 0 0 pmB pmu;let q:=C 0 1 pHo paDJ;let r:=C 20 1 p q;let s:=C 1 1 paqG pakr;let t:=B 0 0 pJj patJ;let u:=B 35 0 s t;let v:=B 66 1 r u;let w:=C 51 3 o v;B 0 7 l w
lemma paDM: Aug 4 6 6 0 15 2 12:=B 12 0 pakc prd
lemma paDN: Aug 13 20 22 15 205 113 0:=let a:=C 15 0 paDM patn;let b:=B 4 0 pazB a;let c:=B 53 3 b paAO;let d:=B 1 2 paAI payj;let e:=B 53 1 d paDy;let f:=B 55 4 c e;let g:=B 8 0 pakm paiH;let h:=D 1 1 pdx par;let i:=C 10 2 h paqQ;let j:=B 9 3 pasH i;let k:=C 22 3 g j;let l:=B 1 3 pavN k;let m:=B 44 5 payk l;let n:=B 58 8 paBr m;B 0 8 f n
lemma paDO: Aug 6 10 10 2 47 1 26:=let a:=B 1 0 pmm pxl;let b:=B 0 2 pqm poO;B 26 2 a b
lemma paDP: Aug 6 6 10 0 6 29 15:=C 15 0 paDM patD
lemma paDQ: Aug 6 10 12 4 52 28 2:=B 2 2 pawV pawV
lemma paDR: Aug 12 20 22 19 191 100 0:=let a:=D 1 1 pqG pqi;let b:=B 1 0 pou pms;let c:=B 25 1 a b;let d:=B 45 2 paDO c;let e:=B 2 0 pog pqm;let f:=B 1 3 pafN pVW;let g:=B 21 5 e f;let h:=B 40 5 paDE g;let i:=D 46 5 d h;let j:=B 5 1 paDP payU;let k:=X 50 0 0 pAY paAe;let l:=X 50 0 0 paAi k;let m:=C 0 0 paDG l;let n:=B 58 1 j m;let o:=B 48 4 paDQ paDQ;let p:=B 54 8 n o;B 0 10 i p
lemma paDS: Aug 7 10 10 0 50 2 33:=B 33 0 pasG pasG
lemma paDT: Aug 14 20 22 23 187 115 0:=let a:=B 45 5 paDS paDD;let b:=S 13 0 pGb prp;let c:=B 3 1 b pln;let d:=B 3 2 ppN paes;let e:=B 29 3 c d;let f:=B 40 5 paDE e;let g:=D 53 5 a f;let h:=C 0 1 px pgE;let i:=B 8 1 h pri;let j:=A 17 0 i patn;let k:=B 0 2 j payj;let l:=B 11 1 pwK paBo;let m:=B 19 2 l pajq;let n:=B 15 1 pns pabQ;let o:=B 12 1 pabU pzy;let p:=B 15 2 n o;let q:=B 5 3 m p;let r:=B 45 6 k q;let s:=B 62 10 paBV r;B 0 13 g s
lemma paDU: Aug 5 6 8 0 22 3 14:=let a:=D 2 0 pdF pdF;A 14 0 a pob
lemma paDV: Aug 6 8 10 0 6 28 22:=B 22 0 paDU paDU
lemma paDW: Aug 8 10 11 4 49 38 0:=let a:=C 18 1 ppd ppe;B 0 2 a paCO
lemma paDX: Aug 5 6 8 0 24 4 12:=B 12 0 pwK pwK
lemma paDY: Aug 6 8 10 0 4 27 24:=B 24 0 paze paDX
lemma paDZ: Aug 5 6 8 2 18 2 13:=B 13 1 pakp pakp
lemma paEa: Aug 11 16 20 11 11 99 66:=let a:=G 12 0 pkp pRM;let b:=C 12 1 a paAw;let c:=C 27 3 pOB payg;let d:=B 1 3 b c;let e:=B 52 4 paDy d;let f:=B 10 0 peo peo;let g:=D 15 1 f pavU;let h:=B 11 1 pDV paBo;let i:=B 15 1 pamJ h;let j:=C 18 1 paDH i;let k:=B 8 1 g j;let l:=B 47 4 k paDW;B 66 6 e l
lemma paEb: Aug 20 22 28 38 239 0 177:=let a:=B 52 1 pazb paAK;let b:=D 12 3 pZC pUO;let c:=B 0 3 b paCB;let d:=B 45 6 pazC c;let e:=B 53 6 a d;let f:=B 50 4 paCM paCM;let g:=B 0 8 e f;let h:=E 25 0 pHl pazA;let i:=B 6 0 h paDV;let j:=B 49 4 i paDW;let k:=B 4 0 paCN paDY;let l:=B 6 1 pvw pcX;let m:=C 16 2 l prV;let n:=B 16 2 paDZ paDZ;let o:=B 1 4 m n;let p:=B 45 7 k o;let q:=B 70 7 j p;let r:=B 0 11 q paEa;B 177 22 g r
lemma paEc: Aug 22 54 79 264 0 595 270:=let a:=C 18 0 paaf pJg;let b:=B 0 0 a paxc;let c:=B 45 0 b paBe;let d:=B 78 0 c paxi;let e:=B 0 0 d paxn;let f:=B 190 19 e paDx;let g:=B 238 20 f paxG;let h:=B 171 19 paBs paDx;let i:=B 0 11 paDF paDI;let j:=B 180 21 paDC i;let k:=B 179 40 h j;let l:=D 312 78 g k;let m:=B 191 15 paDL paDN;let n:=B 168 23 paDR paDT;let o:=B 186 42 m n;let p:=B 201 38 paEb paEb;let q:=D 283 76 o p;D 270 147 l q
lemma paEd: M 79 22 107 567 478 0 292 1 78 0 0:=let a:=B 0 18 paCb paCe;let b:=B 138 26 a paCi;let c:=B 54 6 paCj paCj;let d:=B 41 6 paCl paCl;let e:=B 0 12 c d;let f:=B 0 13 paCp paCp;let g:=B 170 26 e f;let h:=B 136 50 b g;let i:=K 256 52 111 paBZ (N 1 78 0 26 (U (V h)));let j:=B 192 35 paDs paDs;let k:=K 300 70 70 paDq (N 1 117 0 26 (U (V j)));let l:=I 208 163 140 i k;K 292 303 264 l (N 1 78 0 53 (U (V paEc)))
lemma paEe: M 1 2 2 0 0 0 0 1 0 0 107:=P (by decide)
lemma paEf: M 1 2 3 0 0 0 0 1 0 0 109:=P (by decide)
lemma paEg: M 1 2 3 0 0 0 0 1 0 0 112:=P (by decide)
lemma paEh: M 1 2 2 0 0 0 0 1 0 0 115:=P (by decide)
lemma paEi: M 8 11 12 0 60 0 46 1 0 0 107:=let a:=I 0 0 0 paEe (N 1 1 0 107 pt);let b:=I 0 0 0 paEf (N 1 1 0 109 pu);let c:=K 4 0 0 a b;let d:=J 0 0 0 c (N 1 0 2 107 (U pkX));let e:=I 10 0 0 d (N 1 3 0 107 (U pzK));let f:=J 0 0 0 e (N 1 0 5 107 (U (V (U paze))));let g:=I 0 0 0 paEg (N 1 1 0 112 pu);let h:=J 0 0 0 g (N 1 0 2 112 (U (V pkP)));let i:=I 0 0 0 paEh (N 1 1 0 115 pt);let j:=I 0 0 0 pQy (N 1 1 0 117 pt);let k:=K 4 0 0 i j;let l:=J 0 0 0 k (N 1 0 2 115 (U plD));let m:=K 7 0 0 h l;let n:=I 14 0 0 m (N 1 3 0 112 (U pzL));let o:=J 0 0 0 n (N 1 0 5 112 (U (V pazn)));K 46 0 0 f o
lemma paEj: Aug 10 11 12 0 60 0 60:=B 60 0 paxk paxk
lemma paEk: Aug 11 12 18 0 0 99 66:=let a:=B 44 0 pauV pauV;B 66 0 a payL
lemma paEl: M 2 2 1 0 0 0 2 1 0 0 119:=R (by decide)
lemma paEm: M 2 2 1 0 0 0 2 1 0 0 122:=R (by decide)
lemma paEn: M 1 2 2 0 0 0 0 1 0 0 123:=P (by decide)
lemma paEo: M 1 2 2 0 0 0 0 1 0 0 125:=P (by decide)
lemma paEp: M 1 2 2 0 0 0 0 1 0 0 127:=P (by decide)
lemma paEq: M 1 2 2 0 0 0 0 1 0 0 131:=P (by decide)
lemma paEr: Aug 6 8 10 0 0 25 28:=C 28 0 pauv pauu
lemma paEs: M 10 11 14 0 77 0 53 1 0 0 119:=let a:=I 0 0 0 pQA (N 1 1 0 120 pj);let b:=K 2 0 0 paEl a;let c:=J 0 0 0 b (N 1 0 2 119 pde);let d:=I 6 0 0 c (N 1 2 0 119 (V plw));let e:=I 0 0 0 paEn (N 1 1 0 123 pj);let f:=K 2 0 0 paEm e;let g:=J 0 0 0 f (N 1 0 2 122 pde);let h:=I 6 0 0 g (N 1 2 0 122 (V plw));let i:=K 13 0 0 d h;let j:=I 12 0 0 i (N 1 5 0 119 (U psj));let k:=J 0 0 0 j (N 1 0 5 119 (U (V paxf)));let l:=I 0 0 0 paEo (N 1 1 0 125 pj);let m:=I 0 0 0 paEp (N 1 1 0 127 pj);let n:=K 2 0 0 l m;let o:=J 0 0 0 n (N 1 0 2 125 plC);let p:=I 8 0 0 o (N 1 2 0 125 (V pfR));let q:=I 0 0 0 paEq (N 1 1 0 131 pj);let r:=K 2 0 0 pRl q;let s:=J 0 0 0 r (N 1 0 2 129 plC);let t:=I 8 0 0 s (N 1 2 0 129 (V pfR));let u:=K 13 0 0 p t;let v:=I 16 0 0 u (N 1 5 0 125 (U pzM));let w:=J 0 0 0 v (N 1 0 5 125 (U (V paEr)));K 53 0 0 k w
lemma paEt: Aug 8 11 14 0 77 0 44:=let a:=B 24 0 pauw pauw;let b:=B 0 0 pazZ a;C 44 0 pauV b
lemma paEu: Aug 9 11 14 0 70 0 54:=B 54 0 paxj paxj
lemma paEv: Aug 11 14 18 0 0 108 70:=B 70 0 paEu paEu
lemma paEw: Aug 11 12 20 6 6 99 57:=let a:=G 5 0 pEa pnZ;let b:=D 2 0 pHk a;let c:=C 25 0 pwe pHm;let d:=B 29 1 paCL paAE;let e:=O 1 1 c d;let f:=C 53 1 b e;let g:=Z 6 1 1 poe poe;let h:=D 10 1 padp pzy;let i:=D 0 2 g h;let j:=B 3 0 paDA paDY;let k:=B 46 1 i j;B 57 5 f k
lemma paEx: Aug 10 11 14 5 65 1 51:=let a:=A 12 0 poe pkE;let b:=D 17 1 pzN a;let c:=C 15 0 pakq pavL;let d:=B 10 1 pBa pajy;let e:=B 24 3 c d;let f:=B 0 3 b e;B 51 4 paDz f
lemma paEy: Aug 11 14 20 7 7 103 63:=let a:=B 52 1 paAK paAK;B 63 5 a paEx
lemma paEz: Aug 14 20 22 14 196 133 0:=let a:=D 15 0 pZC pZC;let b:=B 6 0 a paDP;let c:=B 9 1 pzU pri;let d:=B 15 0 pzV pId;let e:=C 26 0 c d;let f:=B 0 1 pazc e;let g:=B 47 2 b f;let h:=C 25 0 pHl pHm;let i:=C 22 0 paaq h;let j:=D 24 2 payW payW;let k:=E 1 4 i j;let l:=B 70 5 g k;B 0 7 l paEy
lemma paEA: M 1 2 2 0 0 0 0 1 0 0 133:=P (by decide)
lemma paEB: M 1 2 2 0 0 0 0 1 0 0 135:=P (by decide)
lemma paEC: M 1 2 2 0 0 0 0 1 0 0 137:=P (by decide)
lemma paED: M 1 2 2 0 0 0 0 1 0 0 139:=P (by decide)
lemma paEE: M 1 2 2 0 0 0 0 1 0 0 141:=P (by decide)
lemma paEF: M 1 2 2 0 0 0 0 1 0 0 143:=P (by decide)
lemma paEG: M 1 2 2 0 0 0 0 1 0 0 145:=P (by decide)
lemma paEH: Aug 6 8 9 0 0 27 24:=B 24 0 pauw paze
lemma paEI: M 9 11 14 3 64 0 49 1 0 0 133:=let a:=I 0 0 0 paEA (N 1 1 0 133 pj);let b:=I 0 0 0 a (N 1 2 0 133 pt);let c:=J 0 0 0 b (N 1 0 2 133 (U (V (U pav))));let d:=I 0 0 0 paEB (N 1 1 0 135 pj);let e:=I 0 0 0 paEC (N 1 1 0 137 pj);let f:=K 2 0 0 d e;let g:=I 0 0 0 f (N 1 2 0 135 pK);let h:=J 0 0 0 g (N 1 0 2 135 (U pmg));let i:=K 12 0 0 c h;let j:=I 9 0 0 i (N 1 4 0 133 (U pUB));let k:=J 0 0 3 j (N 1 0 5 133 (U (V pahE)));let l:=I 0 0 0 paED (N 1 1 0 139 pt);let m:=I 0 0 0 paEE (N 1 1 0 141 pt);let n:=K 4 0 0 l m;let o:=J 0 0 0 n (N 1 0 2 139 (U plD));let p:=I 0 0 0 paEF (N 1 1 0 143 pt);let q:=I 0 0 0 paEG (N 1 1 0 145 pt);let r:=K 4 0 0 p q;let s:=J 0 0 0 r (N 1 0 2 143 (U plD));let t:=K 7 0 0 o s;let u:=I 16 0 0 t (N 1 3 0 139 (U pJj));let v:=J 0 0 0 u (N 1 0 5 139 (U (V paEH)));K 49 3 0 k v
lemma paEJ: Aug 11 14 19 8 9 87 67:=let a:=C 1 1 pwI paui;let b:=E 36 1 pauz a;let c:=B 41 3 b paCf;let d:=B 9 0 pSr pRN;let e:=B 21 0 pali d;let f:=B 7 0 paDo e;let g:=C 0 0 pkW pmx;let h:=B 14 1 g paAz;let i:=B 0 0 plG plm;let j:=B 13 1 plI i;let k:=B 25 1 h j;let l:=B 0 2 pwz k;let m:=B 46 3 f l;B 67 3 c m
lemma paEK: M 2 2 1 0 0 0 2 1 0 0 147:=R (by decide)
lemma paEL: M 1 2 2 0 0 0 0 1 0 0 148:=P (by decide)
lemma paEM: M 1 2 2 0 0 0 0 1 0 0 150:=P (by decide)
lemma paEN: M 1 2 2 0 0 0 0 1 0 0 152:=P (by decide)
lemma paEO: M 2 2 1 0 0 0 2 1 0 0 154:=R (by decide)
lemma paEP: M 1 2 2 0 0 0 0 1 0 0 155:=P (by decide)
lemma paEQ: M 1 2 2 0 0 0 0 1 0 0 157:=P (by decide)
lemma paER: M 1 2 2 0 0 0 0 1 0 0 159:=P (by decide)
lemma paES: M 9 11 14 8 32 4 55 1 0 0 147:=let a:=I 0 0 0 paEL (N 1 1 0 148 pj);let b:=K 2 0 0 paEK a;let c:=I 0 0 0 b (N 1 2 0 147 pu);let d:=J 0 0 0 c (N 1 0 2 147 (U (V plD)));let e:=I 0 0 0 paEM (N 1 1 0 150 pj);let f:=I 0 0 0 paEN (N 1 1 0 152 pj);let g:=K 2 0 0 e f;let h:=I 0 0 0 g (N 1 2 0 150 pK);let i:=J 0 0 0 h (N 1 0 2 150 (U pko));let j:=K 14 0 0 d i;let k:=I 6 0 1 j (N 1 4 0 147 (U paig));let l:=J 2 1 3 k (N 1 0 5 147 (U (V pazH)));let m:=I 0 0 0 paEP (N 1 1 0 155 pj);let n:=K 2 0 0 paEO m;let o:=I 0 0 0 n (N 1 2 0 154 pu);let p:=J 0 0 0 o (N 1 0 2 154 (U (V plD)));let q:=I 0 0 0 paEQ (N 1 1 0 157 pj);let r:=I 0 0 0 paER (N 1 1 0 159 pj);let s:=K 2 0 0 q r;let t:=I 0 0 0 s (N 1 2 0 157 pK);let u:=J 0 0 0 t (N 1 0 2 157 (U pko));let v:=K 14 0 0 p u;let w:=I 6 0 1 v (N 1 4 0 154 (U paig));let x:=J 2 1 3 w (N 1 0 5 154 (U (V pazH)));K 55 4 4 l x
lemma paET: Aug 7 10 11 5 59 15 7:=let a:=D 5 1 paig paig;let b:=B 10 2 paCa pahC;B 7 3 a b
lemma paEU: Aug 3 5 6 0 10 12 0:=B 0 0 pkW pkW
lemma paEV: Aug 5 6 7 3 19 3 7:=B 7 2 pazF pgo
lemma paEW: Aug 11 14 19 18 18 54 64:=let a:=C 16 1 pGf palU;let b:=B 8 3 poo pRA;let c:=B 15 3 pqD b;let d:=B 3 3 a c;let e:=A 4 0 pfy pUA;let f:=C 21 1 e padX;let g:=B 4 3 f pajx;let h:=B 26 5 d g;let i:=B 5 2 pajv paja;let j:=D 16 2 phg pacQ;let k:=B 10 0 paEU paiS;let l:=B 19 3 k paEV;let m:=B 6 3 j l;let n:=B 28 5 i m;B 64 9 h n
lemma paEX: Aug 11 14 19 8 8 100 58:=let a:=B 50 2 patX patX;let b:=B 50 2 paAM paAM;B 58 4 a b
lemma paEY: Aug 14 19 22 16 200 116 0:=B 0 8 paEX paEX
lemma paEZ: M 38 22 28 85 179 0 330 1 0 0 133:=let a:=D 11 1 paqF pahU;let b:=B 12 0 pais pwK;let c:=B 17 1 b pawk;let d:=B 8 1 a c;let e:=B 46 4 d paDu;let f:=I 58 3 6 paEI (N 1 9 0 133 e);let g:=J 0 9 8 f (N 1 0 11 133 (U (V paEJ)));let h:=B 54 5 paET paET;let i:=I 22 8 10 paES (N 1 9 0 147 h);let j:=J 0 18 18 i (N 1 0 11 147 (U (V paEW)));let k:=K 146 17 36 g j;let l:=B 184 16 paEY paEY;I 179 53 32 k (N 1 19 0 133 l)
lemma paFa: Aug 10 11 13 3 64 4 50:=let a:=B 3 1 pazB pawB;B 50 2 a payX
lemma paFb: Aug 13 20 22 13 207 117 0:=let a:=B 59 1 paxk paup;let b:=B 48 3 payV paDr;let c:=B 57 5 a b;let d:=B 1 2 paDA paCO;let e:=B 50 3 pazb d;let f:=B 60 4 paFa e;B 0 7 c f
lemma paFc: Aug 12 14 20 8 7 116 65:=let a:=B 1 1 payR paun;let b:=C 14 1 pHE paAz;let c:=B 22 0 b patN;let d:=B 3 1 paCN c;let e:=B 61 1 a d;let f:=C 13 0 paev pakX;let g:=B 14 1 pkZ pajI;let h:=B 2 2 f g;let i:=B 15 1 pzz palr;let j:=C 20 2 paeE i;let k:=B 1 3 paDB j;let l:=B 55 3 h k;B 65 6 e l
lemma paFd: Aug 14 20 22 15 205 124 0:=let a:=B 1 0 pHo poF;let b:=B 37 1 a paBS;let c:=B 46 1 paDO b;let d:=D 59 4 c pRE;B 0 8 d paFc
lemma paFe: Aug 20 22 27 28 241 0 192:=B 192 15 paFb paFd
lemma paFf: Aug 20 22 27 29 239 0 191:=B 191 15 paDL paFd
lemma paFg: M 78 22 54 225 312 0 630 1 0 0 107:=let a:=I 60 0 0 paEi (N 1 8 0 107 paEj);let b:=J 0 0 0 a (N 1 0 11 107 (U (V paEk)));let c:=I 77 0 0 paEs (N 1 10 0 119 paEt);let d:=J 0 0 0 c (N 1 0 11 119 (U (V paEv)));let e:=K 205 0 0 b d;let f:=B 0 6 paEw paEw;let g:=B 184 14 f paEz;let h:=I 247 0 26 e (N 1 18 0 107 g);let i:=K 304 26 85 h paEZ;let j:=B 213 28 paFe paFe;let k:=B 210 29 paFf paFf;let l:=D 326 58 j k;I 312 111 114 i (N 1 38 0 107 (U l))
lemma paFh: M 1 2 2 0 0 0 0 1 0 0 161:=P (by decide)
lemma paFi: M 1 2 3 0 0 0 0 1 0 0 163:=P (by decide)
lemma paFj: M 1 2 3 0 0 0 0 1 0 0 166:=P (by decide)
lemma paFk: M 1 2 2 0 0 0 0 1 0 0 169:=P (by decide)
lemma paFl: M 1 2 2 0 0 0 0 1 0 0 171:=P (by decide)
lemma paFm: M 8 11 12 0 60 0 46 1 0 0 161:=let a:=I 0 0 0 paFh (N 1 1 0 161 pt);let b:=I 0 0 0 paFi (N 1 1 0 163 pu);let c:=K 4 0 0 a b;let d:=J 0 0 0 c (N 1 0 2 161 (U pkX));let e:=I 10 0 0 d (N 1 3 0 161 (U pzK));let f:=J 0 0 0 e (N 1 0 5 161 (U (V (U paze))));let g:=I 0 0 0 paFj (N 1 1 0 166 pu);let h:=J 0 0 0 g (N 1 0 2 166 (U (V pkP)));let i:=I 0 0 0 paFk (N 1 1 0 169 pt);let j:=I 0 0 0 paFl (N 1 1 0 171 pt);let k:=K 4 0 0 i j;let l:=J 0 0 0 k (N 1 0 2 169 (U plD));let m:=K 7 0 0 h l;let n:=I 14 0 0 m (N 1 3 0 166 (U pzL));let o:=J 0 0 0 n (N 1 0 5 166 (U (V pazn)));K 46 0 0 f o
lemma paFn: M 2 2 1 0 0 0 2 1 0 0 173:=R (by decide)
lemma paFo: M 1 2 2 0 0 0 0 1 0 0 174:=P (by decide)
lemma paFp: M 2 2 1 0 0 0 2 1 0 0 176:=R (by decide)
lemma paFq: M 1 2 2 0 0 0 0 1 0 0 177:=P (by decide)
lemma paFr: M 1 2 2 0 0 0 0 1 0 0 179:=P (by decide)
lemma paFs: M 1 2 2 0 0 0 0 1 0 0 181:=P (by decide)
lemma paFt: M 1 2 2 0 0 0 0 1 0 0 183:=P (by decide)
lemma paFu: M 1 2 2 0 0 0 0 1 0 0 185:=P (by decide)
lemma paFv: M 10 11 8 0 44 0 53 1 0 0 179:=let a:=I 0 0 0 paFr (N 1 1 0 179 pj);let b:=I 0 0 0 paFs (N 1 1 0 181 pj);let c:=K 2 0 0 a b;let d:=J 0 0 0 c (N 1 0 2 179 plC);let e:=I 8 0 0 d (N 1 2 0 179 (V pfR));let f:=I 0 0 0 paFt (N 1 1 0 183 pj);let g:=I 0 0 0 paFu (N 1 1 0 185 pj);let h:=K 2 0 0 f g;let i:=J 0 0 0 h (N 1 0 2 183 plC);let j:=I 8 0 0 i (N 1 2 0 183 (V pfR));let k:=K 13 0 0 e j;let l:=I 16 0 0 k (N 1 5 0 179 (U pzM));J 0 0 0 l (N 1 0 5 179 (U (V paEr)))
lemma paFw: M 18 11 14 0 77 0 97 1 0 0 173:=let a:=I 0 0 0 paFo (N 1 1 0 174 pj);let b:=K 2 0 0 paFn a;let c:=J 0 0 0 b (N 1 0 2 173 pde);let d:=I 6 0 0 c (N 1 2 0 173 (V plw));let e:=I 0 0 0 paFq (N 1 1 0 177 pj);let f:=K 2 0 0 paFp e;let g:=J 0 0 0 f (N 1 0 2 176 pde);let h:=I 6 0 0 g (N 1 2 0 176 (V plw));let i:=K 13 0 0 d h;let j:=I 12 0 0 i (N 1 5 0 173 (U psj));let k:=J 0 0 0 j (N 1 0 5 173 (U (V paxf)));let l:=K 53 0 0 k paFv;I 77 0 0 l (N 1 10 0 173 paEt)
lemma paFx: Aug 5 6 6 1 21 1 9:=B 9 1 paEU pazF
lemma paFy: Aug 11 12 20 12 12 83 51:=let a:=A 10 0 paeD ppx;let b:=D 0 1 paaq a;let c:=B 47 4 b paDW;let d:=B 14 1 pabs pabs;let e:=B 11 2 payh d;let f:=B 20 1 paFx paFx;let g:=B 1 2 pawA f;let h:=B 36 3 e g;B 51 6 c h
lemma paFz: Aug 10 11 14 7 70 7 38:=let a:=C 19 1 patA pajn;let b:=B 7 1 paiX a;let c:=D 19 2 pOm ptX;let d:=B 0 3 c pawJ;B 38 5 b d
lemma paFA: Aug 10 11 14 7 63 7 43:=let a:=D 14 1 pnd pnd;let b:=B 4 2 a pawl;B 43 4 pawF b
lemma paFB: M 1 2 3 0 0 0 0 1 0 0 187:=P (by decide)
lemma paFC: M 1 2 3 0 0 0 0 1 0 0 190:=P (by decide)
lemma paFD: M 1 2 3 0 0 0 0 1 0 0 193:=P (by decide)
lemma paFE: M 1 2 3 0 0 0 0 1 0 0 196:=P (by decide)
lemma paFF: M 8 11 12 0 60 0 46 1 0 0 187:=let a:=I 0 0 0 paFB (N 1 1 0 187 pu);let b:=J 0 0 0 a (N 1 0 2 187 (U (V pkP)));let c:=I 0 0 0 paFC (N 1 1 0 190 pu);let d:=J 0 0 0 c (N 1 0 2 190 (U (V pkP)));let e:=K 7 0 0 b d;let f:=I 12 0 0 e (N 1 3 0 187 (U psj));let g:=J 0 0 0 f (N 1 0 5 187 (U (V paut)));let h:=I 0 0 0 paFD (N 1 1 0 193 pu);let i:=J 0 0 0 h (N 1 0 2 193 (U (V pkP)));let j:=I 0 0 0 paFE (N 1 1 0 196 pu);let k:=J 0 0 0 j (N 1 0 2 196 (U (V pkP)));let l:=K 7 0 0 i k;let m:=I 12 0 0 l (N 1 3 0 193 (U psj));let n:=J 0 0 0 m (N 1 0 5 193 (U (V paut)));K 46 0 0 g n
lemma paFG: Aug 10 11 12 3 57 3 52:=B 52 2 pauA paBE
lemma paFH: M 1 2 2 0 0 0 0 1 0 0 199:=P (by decide)
lemma paFI: M 1 2 2 0 0 0 0 1 0 0 201:=P (by decide)
lemma paFJ: M 1 2 2 0 0 0 0 1 0 0 203:=P (by decide)
lemma paFK: M 1 2 2 0 0 0 0 1 0 0 205:=P (by decide)
lemma paFL: Aug 6 8 8 0 0 20 28:=B 28 0 pauv pauv
lemma paFM: M 1 2 2 0 0 0 0 1 0 0 207:=P (by decide)
lemma paFN: M 1 2 2 0 0 0 0 1 0 0 209:=P (by decide)
lemma paFO: M 1 2 2 0 0 0 0 1 0 0 211:=P (by decide)
lemma paFP: M 1 2 2 0 0 0 0 1 0 0 213:=P (by decide)
lemma paFQ: Aug 4 4 5 0 4 16 0:=B 0 0 pud pko
lemma paFR: M 8 5 8 0 8 0 30 1 0 0 207:=let a:=I 0 0 0 paFM (N 1 1 0 207 pj);let b:=I 0 0 0 paFN (N 1 1 0 209 pj);let c:=K 2 0 0 a b;let d:=I 0 0 0 c (N 1 2 0 207 pK);let e:=J 0 0 0 d (N 1 0 2 207 (U pko));let f:=I 0 0 0 paFO (N 1 1 0 211 pj);let g:=I 0 0 0 paFP (N 1 1 0 213 pj);let h:=K 2 0 0 f g;let i:=I 0 0 0 h (N 1 2 0 211 pK);let j:=J 0 0 0 i (N 1 0 2 211 (U pko));let k:=K 14 0 0 e j;let l:=D 16 0 paFQ paFQ;I 8 0 0 k (N 1 4 0 207 l)
lemma paFS: M 8 11 16 0 72 0 50 1 0 0 199:=let a:=I 0 0 0 paFH (N 1 1 0 199 pt);let b:=I 0 0 0 paFI (N 1 1 0 201 pt);let c:=K 4 0 0 a b;let d:=J 0 0 0 c (N 1 0 2 199 (U plD));let e:=I 0 0 0 paFJ (N 1 1 0 203 pt);let f:=I 0 0 0 paFK (N 1 1 0 205 pt);let g:=K 4 0 0 e f;let h:=J 0 0 0 g (N 1 0 2 203 (U plD));let i:=K 7 0 0 d h;let j:=I 16 0 0 i (N 1 3 0 199 (U pzM));let k:=J 0 0 0 j (N 1 0 5 199 (U paFL));let l:=J 0 0 0 paFR (N 1 0 5 207 (U (V paFL)));K 50 0 0 k l
lemma paFT: Aug 8 10 11 2 58 34 2:=let a:=D 14 0 paqG paqG;B 2 2 a paCO
lemma paFU: Aug 8 9 11 0 45 48 0:=let a:=B 8 0 pkp pkp;let b:=C 24 0 a pOn;B 0 0 b paEH
lemma paFV: Aug 8 9 11 2 38 46 2:=let a:=B 26 2 pauv paAu;B 2 2 pvX a
lemma paFW: Aug 12 14 20 11 10 94 72:=let a:=X 45 0 0 pKC pDY;let b:=X 45 0 0 pKC a;let c:=C 0 0 paDG b;let d:=A 11 0 pEa ppx;let e:=C 22 1 d pajJ;let f:=B 5 1 paDV e;let g:=B 53 1 c f;let h:=B 5 2 paja paCm;let i:=Z 0 0 3 (V pkP) (U (V pes));let j:=D 6 3 patx i;let k:=B 10 1 j paji;let l:=C 19 4 pOA k;let m:=B 0 4 paBW l;let n:=B 41 5 h m;B 72 9 g n
lemma paFX: Aug 14 20 22 21 179 126 0:=B 0 11 paDF paFW
lemma paFY: M 38 22 28 56 238 0 339 1 0 0 187:=let a:=I 57 0 3 paFF (N 1 8 0 187 paFG);let b:=B 46 1 payO payO;let c:=B 63 2 payK b;let d:=J 0 3 3 a (N 1 0 11 187 (U (V c)));let e:=B 56 2 paFT paFT;let f:=I 68 0 4 paFS (N 1 8 0 199 e);let g:=B 45 0 paFU paFU;let h:=B 36 2 paFV paFV;let i:=B 92 4 g h;let j:=J 0 4 4 f (N 1 0 11 199 (U (V i)));let k:=K 181 6 8 d j;let l:=B 158 21 paFX paFX;I 238 14 42 k (N 1 18 0 187 l)
lemma paFZ: Aug 10 11 14 0 70 0 60:=B 60 0 paxl paxl
lemma paGa: Aug 14 20 22 0 230 147 0:=let a:=B 77 0 paAt paAt;let b:=B 70 0 paFZ paFZ;B 0 0 a b
lemma paGb: Aug 20 22 26 0 273 0 230:=let a:=B 66 0 payL payL;let b:=B 60 0 paEj paEj;let c:=B 0 0 a b;B 230 0 c paGa
lemma paGc: Aug 20 22 28 0 294 0 230:=B 230 0 paGa paGa
lemma paGd: M 78 22 54 108 459 0 747 1 0 0 161:=let a:=I 60 0 0 paFm (N 1 8 0 161 paEj);let b:=J 0 0 0 a (N 1 0 11 161 (U (V paEk)));let c:=J 0 0 0 paFw (N 1 0 11 173 (U (V paEv)));let d:=K 205 0 0 b c;let e:=B 0 12 paFy paFy;let f:=B 63 7 paFz paFz;let g:=B 56 7 paFA paFA;let h:=B 0 14 f g;let i:=B 138 28 e h;let j:=I 221 0 52 d (N 1 18 0 161 i);let k:=K 287 52 56 j paFY;let l:=B 273 0 paGb paGb;let m:=B 294 0 paGc paGc;let n:=D 460 0 l m;I 459 108 0 k (N 1 38 0 161 (U n))
lemma paGe: Aug 6 7 9 2 10 23 13:=let a:=B 10 1 poo ppj;B 13 1 pahV a
lemma paGf: Aug 11 13 19 10 10 93 52:=let a:=A 9 0 pqf pdK;let b:=C 12 1 a paiz;let c:=B 9 2 b paGe;let d:=B 40 3 paxx c;let e:=D 14 1 pavU pavU;let f:=B 0 2 e paCO;let g:=B 53 4 paAF f;B 52 5 d g
lemma paGg: Aug 11 14 19 2 2 101 74:=let a:=D 16 0 psp psc;let b:=Z 6 0 0 paoC plL;let c:=X 49 0 0 pRK b;let d:=E 49 0 prS c;let e:=E 2 0 a d;let f:=A 42 0 paDK e;E 101 1 payP f
lemma paGh: Aug 7 10 12 3 57 36 0:=let a:=D 6 3 paCo pRB;let b:=D 14 0 prR prQ;let c:=E 32 0 a b;B 0 3 pwA c
lemma paGi: Aug 20 22 27 21 255 0 199:=let a:=E 3 0 pwA pwA;let b:=B 50 0 paDS a;let c:=D 0 1 pve psx;let d:=B 26 3 c paud;let e:=B 45 5 paAj d;let f:=D 60 5 b e;let g:=B 5 0 paBq paBq;let h:=B 60 0 g paAg;let i:=B 54 3 paGh paGh;let j:=B 72 6 h i;let k:=B 0 6 f j;B 199 11 paxE k
lemma paGj: Aug 22 27 39 45 0 381 231:=let a:=B 0 10 paGf paGf;let b:=B 0 2 paGg paGg;let c:=B 182 4 a b;B 231 21 c paGi
lemma paGk: Aug 22 27 40 42 0 398 234:=B 234 21 paGi paGi
lemma paGl: Aug 22 54 79 174 0 692 378:=let a:=D 336 45 paGj paGj;let b:=D 356 42 paGk paGk;D 378 84 a b
lemma paGm: M 2 1 2 0 0 1 0 0 0 0 0:=Q (by decide)
lemma paGn: M 2 1 2 0 0 1 0 0 0 1 0:=Q (by decide)
lemma paGo: M 2 1 2 0 0 2 0 0 2 0 0:=Q (by decide)
lemma paGp: M 2 1 2 0 0 2 0 0 2 1 0:=Q (by decide)
lemma paGq: M 2 2 1 0 0 0 2 0 4 0 1:=R (by decide)
lemma paGr: M 3 2 1 0 0 0 3 0 6 0 0:=R (by decide)
lemma paGs: M 3 2 1 0 0 0 3 0 6 0 1:=R (by decide)
lemma paGt: M 9 5 5 1 12 2 14 0 0 0 0:=let a:=J 1 0 0 paGm paGn;let b:=J 2 0 0 paGo paGp;let c:=I 0 0 0 a b;let d:=K 0 0 0 c (N 0 0 0 2 (U (V peY)));let e:=J 2 0 1 d (N 0 0 2 0 (U pgw));let f:=K 2 0 0 phm paGq;let g:=K 2 0 0 f (N 0 4 0 2 (U pr));let h:=J 0 0 0 g (N 0 4 2 0 pfH);let i:=K 3 0 0 paGr paGs;let j:=K 3 0 0 i (N 0 6 0 2 (U pkO));let k:=J 0 0 0 j (N 0 6 2 0 (U pkX));let l:=I 13 0 0 h k;I 12 1 0 e l
lemma paGu: M 2 1 2 0 1 0 0 0 9 1 1:=Q (by decide)
lemma paGv: M 3 2 1 0 0 0 3 0 11 0 0:=R (by decide)
lemma paGw: M 3 1 2 0 1 0 0 0 11 1 1:=Q (by decide)
lemma paGx: M 2 2 1 0 0 0 2 0 14 0 0:=R (by decide)
lemma paGy: M 2 1 2 0 1 0 0 0 14 1 1:=Q (by decide)
lemma paGz: M 1 2 3 0 2 1 0 0 16 0 0:=P (by decide)
lemma paGA: M 2 2 1 0 1 0 0 0 17 0 0:=R (by decide)
lemma paGB: M 1 2 2 0 1 1 0 0 17 0 1:=P (by decide)
lemma paGC: M 1 2 2 0 1 1 0 0 18 0 1:=P (by decide)
lemma paGD: M 10 5 6 0 16 6 15 0 9 0 0:=let a:=J 0 0 0 (N 0 9 0 1 (U pj)) paGu;let b:=K 2 0 0 pUc a;let c:=J 0 0 0 b (N 0 9 2 0 pde);let d:=J 0 0 0 (N 0 11 0 1 (U (V pdd))) paGw;let e:=K 3 0 0 paGv d;let f:=J 0 0 0 e (N 0 11 2 0 (U (V pkP)));let g:=I 7 0 0 c f;let h:=K 10 0 0 g (N 0 9 0 3 (U (V (U pajf))));let i:=J 0 0 0 (N 0 14 0 1 (U pj)) paGy;let j:=K 2 0 0 paGx i;let k:=J 0 0 0 j (N 0 14 2 0 pde);let l:=I 1 0 0 paGB paGC;let m:=K 0 0 0 paGA l;let n:=I 2 0 0 paGz m;let o:=J 3 0 0 n (N 0 16 2 0 (U (V (U pbq))));let p:=I 7 0 0 k o;let q:=K 5 0 0 p (N 0 14 0 3 (U (V (U psW))));I 16 0 0 h q
lemma paGE: M 19 22 13 27 93 0 171 0 0 0 0:=let a:=J 2 1 0 paGt (N 0 0 5 0 (U (V (U pvP))));let b:=B 24 0 pauw paDX;let c:=B 3 0 pUk b;let d:=K 40 1 1 a (N 0 0 0 5 (V (U c)));let e:=J 4 0 2 paGD (N 0 9 5 0 (U (V pawM)));let f:=B 5 3 pvK pWl;let g:=D 10 4 pxu f;let h:=B 6 1 pafD paaW;let i:=B 17 3 h paEV;let j:=B 4 5 g i;let k:=K 26 2 10 e (N 0 9 0 6 (V (U j)));let l:=I 58 2 12 d k;let m:=A 13 0 pnH pdp;let n:=B 5 1 m paig;let o:=B 9 2 n paGe;let p:=B 48 3 pahF o;let q:=B 13 3 pnp pazD;let r:=B 9 3 paDw q;let s:=B 2 3 pavz r;let t:=B 3 1 pawx paDt;let u:=B 57 1 s t;let v:=B 35 7 p u;J 0 14 13 l (N 0 0 11 0 (U (V v)))
lemma paGF: Aug 11 13 19 6 5 88 67:=let a:=G 10 0 pcX pnz;let b:=C 10 0 pzU pajp;let c:=D 2 0 a b;let d:=G 5 1 pru pnP;let e:=C 23 2 d paAB;let f:=G 8 0 pwo poa;let g:=B 18 0 pahD pob;let h:=C 26 0 f g;let i:=B 0 0 e h;let j:=B 40 3 c i;let k:=B 4 0 pfN pWw;let l:=O 0 1 pbq k;let m:=D 8 1 pkU l;let n:=B 14 0 m pzV;let o:=C 22 1 pOA n;let p:=B 2 1 pwA o;let q:=B 48 1 paul p;B 67 2 j q
lemma paGG: M 2 1 2 0 1 0 0 0 19 1 1:=Q (by decide)
lemma paGH: M 2 2 1 0 0 0 2 0 24 0 0:=R (by decide)
lemma paGI: M 2 1 2 0 1 0 0 0 24 1 1:=Q (by decide)
lemma paGJ: M 3 2 1 0 0 0 3 0 26 0 0:=R (by decide)
lemma paGK: M 3 1 2 0 1 0 0 0 26 1 1:=Q (by decide)
lemma paGL: M 10 5 6 0 16 0 20 0 19 0 0:=let a:=J 0 0 0 (N 0 19 0 1 (U pj)) paGG;let b:=K 2 0 0 pUu a;let c:=J 0 0 0 b (N 0 19 2 0 pde);let d:=J 0 0 0 pase (N 0 21 2 0 (U (V pkP)));let e:=I 7 0 0 c d;let f:=K 10 0 0 e (N 0 19 0 3 (U (V (U pajf))));let g:=J 0 0 0 (N 0 24 0 1 (U pj)) paGI;let h:=K 2 0 0 paGH g;let i:=J 0 0 0 h (N 0 24 2 0 pde);let j:=J 0 0 0 (N 0 26 0 1 (U (V pdd))) paGK;let k:=K 3 0 0 paGJ j;let l:=J 0 0 0 k (N 0 26 2 0 (U (V pkP)));let m:=I 7 0 0 i l;let n:=K 10 0 0 m (N 0 24 0 3 (U (V (U pajf))));I 16 0 0 f n
lemma paGM: M 2 2 1 0 0 0 2 0 29 0 0:=R (by decide)
lemma paGN: M 2 1 2 0 1 0 0 0 29 1 1:=Q (by decide)
lemma paGO: M 3 2 1 0 0 0 3 0 31 0 0:=R (by decide)
lemma paGP: M 3 1 2 0 1 0 0 0 31 1 1:=Q (by decide)
lemma paGQ: M 2 2 1 0 0 0 2 0 34 0 0:=R (by decide)
lemma paGR: M 2 1 2 0 1 0 0 0 34 1 1:=Q (by decide)
lemma paGS: M 3 2 1 0 0 0 3 0 36 0 0:=R (by decide)
lemma paGT: M 3 1 2 0 1 0 0 0 36 1 1:=Q (by decide)
lemma paGU: M 10 5 7 0 12 0 30 0 29 0 0:=let a:=J 0 0 0 (N 0 29 0 1 (U pj)) paGN;let b:=K 2 0 0 paGM a;let c:=J 0 0 0 b (N 0 29 2 0 pbl);let d:=J 0 0 0 (N 0 31 0 1 (U (V pdd))) paGP;let e:=K 3 0 0 paGO d;let f:=J 0 0 0 e (N 0 31 2 0 (U pkP));let g:=I 4 0 0 c f;let h:=K 15 0 0 g (N 0 29 0 3 (U (V (U pzJ))));let i:=J 0 0 0 (N 0 34 0 1 (U pj)) paGR;let j:=K 2 0 0 paGQ i;let k:=J 0 0 0 j (N 0 34 2 0 pbl);let l:=J 0 0 0 (N 0 36 0 1 (U (V pdd))) paGT;let m:=K 3 0 0 paGS l;let n:=J 0 0 0 m (N 0 36 2 0 (U pkP));let o:=I 4 0 0 k n;let p:=K 15 0 0 o (N 0 34 0 3 (U (V (U pzJ))));I 12 0 0 h p
lemma paGV: M 20 22 26 12 247 0 218 0 19 0 0:=let a:=J 0 0 0 paGL (N 0 19 5 0 (U (V pawQ)));let b:=K 52 0 3 a (N 0 19 0 6 (V (U pawW)));let c:=J 0 0 0 paGU (N 0 29 5 0 (U (V paxg)));let d:=D 10 0 pzK pzK;let e:=C 0 0 d paCL;let f:=K 60 0 0 c (N 0 29 0 7 (V (U e)));let g:=I 55 3 0 b f;let h:=B 57 3 paEj paFG;let i:=J 0 3 3 g (N 0 19 11 0 (U (V h)));let j:=D 31 1 pauT pauT;let k:=D 33 0 pakN pauV;let l:=E 3 0 prU pRP;let m:=B 76 1 k l;let n:=C 71 1 j m;let o:=B 51 2 pavd patX;let p:=X 66 0 0 paxD paAr;let q:=B 66 0 paAs p;let r:=C 64 0 o q;let s:=B 0 3 n r;K 218 6 6 i (N 0 19 0 12 (V (U s)))
lemma paGW: Aug 11 13 19 7 6 100 56:=let a:=B 0 3 pmn pGn;let b:=B 14 2 pafc pahm;let c:=B 3 2 ppK b;let d:=B 41 4 a c;let e:=D 4 0 pNk pNk;let f:=D 2 0 pHk e;let g:=A 0 0 pzK pavL;let h:=C 0 0 psj pakH;let i:=D 30 0 g h;let j:=G 0 0 pfI palJ;let k:=D 0 0 plv pyX;let l:=D 12 0 j k;let m:=X 55 0 0 l paxA;let n:=X 55 0 0 i m;let o:=A 59 0 f n;B 56 0 d o
lemma paGX: Aug 7 9 11 1 47 34 3:=B 3 0 pwJ pafd
lemma paGY: Aug 11 14 19 7 7 97 63:=let a:=B 46 1 paGX paGX;B 63 5 a paEx
lemma paGZ: Aug 22 27 39 54 0 374 216:=let a:=C 12 0 padE pvj;let b:=B 20 1 prl paiW;let c:=B 3 1 a b;let d:=B 45 2 payO c;let e:=B 61 3 d paFa;let f:=B 0 7 e paGW;let g:=B 0 7 paGY paGY;let h:=B 181 14 f g;let i:=B 0 7 paEy paEy;let j:=B 193 14 paFb i;B 216 27 h j
lemma paHa: Aug 22 39 54 108 0 432 320:=D 320 54 paGZ paGZ
lemma paHb: Aug 22 196 215 2151 0 0 0:=let a:=I 5 473 567 paAS paEd;let b:=K 522 225 108 paFg paGd;let c:=D 518 174 paGl paGl;let d:=I 423 333 348 b (N 1 78 0 107 (U c));let e:=K 0 1040 681 a d;let f:=D 1 1 pvN paAy;let g:=C 44 4 f paAx;let h:=B 61 0 g paBr;let i:=B 0 6 h paGF;let j:=K 160 27 11 paGE (N 0 0 0 13 (V (U i)));let k:=I 209 38 12 j paGV;let l:=K 324 50 54 k (N 0 0 0 26 (U (V paGZ)));let m:=K 216 104 108 l (N 0 0 0 53 (U paHa));let n:=Z 212 108 108 paHa paHa;let o:=K 0 212 216 m (N 0 0 0 107 (U n));(U (combine (by decide) e o))
end GapMore.Trees
namespace GapMore
theorem span_17_17 : CriticalTensor.Spans 17 17 31 143 := CriticalAugmented.zero_iff_spans.mp Trees.pcq
theorem span_17_18 : CriticalTensor.Spans 17 18 32 151 := CriticalAugmented.zero_iff_spans.mp Trees.pew
theorem span_17_21 : CriticalTensor.Spans 17 21 35 176 := CriticalAugmented.zero_iff_spans.mp Trees.phN
theorem span_17_36 : CriticalTensor.Spans 17 36 50 303 := CriticalAugmented.zero_iff_spans.mp Trees.pkb
theorem span_17_69 : CriticalTensor.Spans 17 69 83 583 := CriticalAugmented.zero_iff_spans.mp Trees.prG
theorem span_17_232 : CriticalTensor.Spans 17 232 246 1968 := CriticalAugmented.zero_iff_spans.mp Trees.psI
theorem span_18_18 : CriticalTensor.Spans 18 18 33 160 := CriticalAugmented.zero_iff_spans.mp Trees.ptb
theorem span_18_19 : CriticalTensor.Spans 18 19 34 169 := CriticalAugmented.zero_iff_spans.mp Trees.ptL
theorem span_18_31 : CriticalTensor.Spans 18 31 46 276 := CriticalAugmented.zero_iff_spans.mp Trees.puE
theorem span_18_32 : CriticalTensor.Spans 18 32 47 285 := CriticalAugmented.zero_iff_spans.mp Trees.pvA
theorem span_18_124 : CriticalTensor.Spans 18 124 139 1112 := CriticalAugmented.zero_iff_spans.mp Trees.pwR
theorem span_18_125 : CriticalTensor.Spans 18 125 140 1121 := CriticalAugmented.zero_iff_spans.mp Trees.pVP
theorem span_19_19 : CriticalTensor.Spans 19 19 35 178 := CriticalAugmented.zero_iff_spans.mp Trees.pWu
theorem span_19_20 : CriticalTensor.Spans 19 20 36 188 := CriticalAugmented.zero_iff_spans.mp Trees.pWI
theorem span_19_30 : CriticalTensor.Spans 19 30 46 282 := CriticalAugmented.zero_iff_spans.mp Trees.pXA
theorem span_19_47 : CriticalTensor.Spans 19 47 63 443 := CriticalAugmented.zero_iff_spans.mp Trees.pZy
theorem span_19_88 : CriticalTensor.Spans 19 88 104 832 := CriticalAugmented.zero_iff_spans.mp Trees.pZL
theorem span_19_297 : CriticalTensor.Spans 19 297 313 2817 := CriticalAugmented.zero_iff_spans.mp Trees.paaE
theorem span_20_20 : CriticalTensor.Spans 20 20 37 198 := CriticalAugmented.zero_iff_spans.mp Trees.pabd
theorem span_20_21 : CriticalTensor.Spans 20 21 38 208 := CriticalAugmented.zero_iff_spans.mp Trees.pabF
theorem span_20_27 : CriticalTensor.Spans 20 27 44 267 := CriticalAugmented.zero_iff_spans.mp Trees.pacH
theorem span_20_28 : CriticalTensor.Spans 20 28 45 277 := CriticalAugmented.zero_iff_spans.mp Trees.padR
theorem span_20_70 : CriticalTensor.Spans 20 70 87 696 := CriticalAugmented.zero_iff_spans.mp Trees.paer
theorem span_20_71 : CriticalTensor.Spans 20 71 88 706 := CriticalAugmented.zero_iff_spans.mp Trees.pafm
theorem span_21_21 : CriticalTensor.Spans 21 21 39 218 := CriticalAugmented.zero_iff_spans.mp Trees.pagg
theorem span_21_22 : CriticalTensor.Spans 21 22 40 229 := CriticalAugmented.zero_iff_spans.mp Trees.pagC
theorem span_21_26 : CriticalTensor.Spans 21 26 44 270 := CriticalAugmented.zero_iff_spans.mp Trees.pahr
theorem span_21_37 : CriticalTensor.Spans 21 37 55 385 := CriticalAugmented.zero_iff_spans.mp Trees.paiD
theorem span_21_60 : CriticalTensor.Spans 21 60 78 626 := CriticalAugmented.zero_iff_spans.mp Trees.pajD
theorem span_21_111 : CriticalTensor.Spans 21 111 129 1161 := CriticalAugmented.zero_iff_spans.mp Trees.pakD
theorem span_21_370 : CriticalTensor.Spans 21 370 388 3880 := CriticalAugmented.zero_iff_spans.mp Trees.palI
theorem span_22_22 : CriticalTensor.Spans 22 22 41 240 := CriticalAugmented.zero_iff_spans.mp Trees.pamc
theorem span_22_23 : CriticalTensor.Spans 22 23 42 251 := CriticalAugmented.zero_iff_spans.mp Trees.pams
theorem span_22_24 : CriticalTensor.Spans 22 24 43 261 := CriticalAugmented.zero_iff_spans.mp Trees.pand
theorem span_22_25 : CriticalTensor.Spans 22 25 44 272 := CriticalAugmented.zero_iff_spans.mp Trees.panl
theorem span_22_52 : CriticalTensor.Spans 22 52 71 568 := CriticalAugmented.zero_iff_spans.mp Trees.panx
theorem span_22_53 : CriticalTensor.Spans 22 53 72 579 := CriticalAugmented.zero_iff_spans.mp Trees.pasz
theorem span_22_195 : CriticalTensor.Spans 22 195 214 2140 := CriticalAugmented.zero_iff_spans.mp Trees.pavg
theorem span_22_196 : CriticalTensor.Spans 22 196 215 2151 := CriticalAugmented.zero_iff_spans.mp Trees.paHb
private structure Entry where
  a : ℕ
  b : ℕ
  r : ℕ
  span : CriticalTensor.Spans a b (b+a-3) r

private def entries : List Entry := [
  ⟨17,17,143,span_17_17⟩,
  ⟨17,18,151,span_17_18⟩,
  ⟨17,21,176,span_17_21⟩,
  ⟨17,36,303,span_17_36⟩,
  ⟨17,69,583,span_17_69⟩,
  ⟨17,232,1968,span_17_232⟩,
  ⟨18,18,160,span_18_18⟩,
  ⟨18,19,169,span_18_19⟩,
  ⟨18,31,276,span_18_31⟩,
  ⟨18,32,285,span_18_32⟩,
  ⟨18,124,1112,span_18_124⟩,
  ⟨18,125,1121,span_18_125⟩,
  ⟨19,19,178,span_19_19⟩,
  ⟨19,20,188,span_19_20⟩,
  ⟨19,30,282,span_19_30⟩,
  ⟨19,47,443,span_19_47⟩,
  ⟨19,88,832,span_19_88⟩,
  ⟨19,297,2817,span_19_297⟩,
  ⟨20,20,198,span_20_20⟩,
  ⟨20,21,208,span_20_21⟩,
  ⟨20,27,267,span_20_27⟩,
  ⟨20,28,277,span_20_28⟩,
  ⟨20,70,696,span_20_70⟩,
  ⟨20,71,706,span_20_71⟩,
  ⟨21,21,218,span_21_21⟩,
  ⟨21,22,229,span_21_22⟩,
  ⟨21,26,270,span_21_26⟩,
  ⟨21,37,385,span_21_37⟩,
  ⟨21,60,626,span_21_60⟩,
  ⟨21,111,1161,span_21_111⟩,
  ⟨21,370,3880,span_21_370⟩,
  ⟨22,22,240,span_22_22⟩,
  ⟨22,23,251,span_22_23⟩,
  ⟨22,24,261,span_22_24⟩,
  ⟨22,25,272,span_22_25⟩,
  ⟨22,52,568,span_22_52⟩,
  ⟨22,53,579,span_22_53⟩,
  ⟨22,195,2140,span_22_195⟩,
  ⟨22,196,2151,span_22_196⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem listed : (entries.map fun e => (e.a,e.b,e.r)) =
    CriticalTensor.RectTail.gapCensus 17 22 := by decide +kernel

theorem spans_all (a b r : ℕ) (h : (a,b,r) ∈ CriticalTensor.RectTail.gapCensus 17 22) :
    CriticalTensor.Spans a b (b+a-3) r := by
  rw [← listed] at h
  obtain ⟨⟨a',b',r',s⟩,_,eq⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact s

end GapMore

open CriticalTensor.RectTail

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R1.H3 := by
  intro a d ha hi ad g R first
  have hit := GapMore.spans_all a d _ ((gapCensus_mem (lo:=17) (hi:=22) (by decide) a d _).mpr ⟨ha,hi,ad,first,rfl⟩)
  rw [show d+a-3=d+(a-3) by omega] at hit
  exact hit
